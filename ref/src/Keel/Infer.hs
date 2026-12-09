-- | Type inference for the surface language (roadmap M1). Keel Core is explicitly typed; the
-- surface lets you leave out what can be inferred:
--
-- * λ parameter types (holes, @TMeta (-1)@) when the λ is checked against a known type or
--   its parameter is used at a known type;
-- * integer literal widths (default i64);
-- * type arguments of constructors, cocases and polymorphic definitions, and effect
--   arguments of polymorphic definitions;
-- * whether a λ is linear (λ°): it is when it captures a linear value;
-- * operations are written like calls, @read(4)@, and become @Perform@;
-- * @bitdata@ types: distinct types while checking, plain integers in the output; @s.field@
--   reads a bit field, @s.raw@ the whole value, @Status(x)@ and @Status { f = e, … }@ build one.
--
-- Binders may shadow: they are renamed apart (@x~1@), since the core forbids shadowing.
--
-- Inference only fills in annotations; the result is then checked by the core pipeline
-- ("Keel.Mono".compile), which gives the authoritative errors. Types are solved by
-- unification; an effect variable is solved by the union of the effects flowing into it.
module Keel.Infer (inferProgram, freeVars) where

import Control.Monad (forM, forM_, unless, when, zipWithM, zipWithM_)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT (..), evalStateT, get, gets, modify, put)
import Data.Bits ((.&.))
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Keel.Check (ErrKind (..), TypeError (..), atPos, recursiveGroups)
import Keel.Syntax
import Keel.Termination (terminatingGroups)

data Sig = Sig
  { sData :: M.Map String (Bool, [String], [(String, [Ty])])
  , sCons :: M.Map String (String, [Ty]) -- ^ constructor ↦ (data name, field types)
  , sCodata :: M.Map String ([String], [(String, Ty)])
  , sDefs :: M.Map String Ty
  , sOps :: M.Map String (String, Ty, Ty) -- ^ operation ↦ (label, argument, result)
  , sBits :: BitsInfo
  , sCells :: M.Map String (Integer, IntTy, Maybe Integer) -- ^ 'cellSlots'
  , sQueues :: M.Map String (Integer, String, [(String, [IntTy])]) -- ^ queue ↦ (capacity, message type, its constructors)
  }

-- | bitdata name ↦ (underlying integer, fields with low bit and width).
type BitsInfo = M.Map String (IntTy, [(String, Int, Int)])

data St = St
  { stNext :: Int
  , stTy :: M.Map Int Ty             -- ^ solved type variables
  , stEff :: M.Map Int (S.Set String) -- ^ effect variables: what flows into them so far
  , stUsed :: S.Set String           -- ^ names taken in the current definition
  , stBinders :: M.Map String Ty     -- ^ types of the binders of the current definition
  , stLits :: [Int]                  -- ^ type variables of width-inferred literals
  , stBits :: BitsInfo
  }

type I = StateT St (Either TypeError)

data Env = Env
  { eSig :: Sig
  , eLocals :: M.Map String (String, Ty) -- ^ source name ↦ (core name, type)
  , eRec :: S.Set String                 -- ^ recursive group of the current definition
  , eTv :: M.Map String Kind
  }

failWith :: ErrKind -> String -> I a
failWith k msg = lift (Left (TypeError k msg Nothing))

-- | Run an inference step, attaching this position to its error if it has none.
located :: Pos -> I a -> I a
located p m = StateT $ \s -> atPos p (runStateT m s)

-- | Infer a surface program; the result is a λK₃ program for "Keel.Mono".compile.
inferProgram :: Program -> Either TypeError Program
inferProgram = inferCore . implicitAlloc

inferCore :: Program -> Either TypeError Program
inferCore (Program queueDecls main) = do
  queues <- M.fromList <$> sequence [(,) q <$> queueInfo q d n | Queue q d n <- queueDecls]
  queueSides queues queueDecls main
  let userDecls = concat [maybe [d] (\(n, _, cs) -> queueCells q n (maximum (0 : map (length . snd) cs))) (M.lookup q queues) | d <- queueDecls, let q = case d of Queue n _ _ -> n; _ -> ""]
  inferDecls queues userDecls main
  where
    queueInfo q d n = case [(lin, ps, cs) | Data lin d' ps cs <- queueDecls, d' == d] of
      [] -> qErr ("queue " ++ q ++ ": " ++ d ++ " is not a data type")
      (lin, ps, cs) : _
        | lin -> qErr ("queue " ++ q ++ ": a message is copied out of the queue, so " ++ d ++ " can't be linear")
        | not (null ps) -> qErr ("queue " ++ q ++ ": " ++ d ++ " can't have type parameters")
        | n < 1 || n > 2 ^ (31 :: Int) || n .&. (n - 1) /= 0 -> qErr ("queue " ++ q ++ ": the capacity " ++ show n ++ " must be a power of two, up to 2^31")
        | c : _ <- [c | (c, _) <- cs, c `elem` ["Lost", "Empty"]] -> qErr ("queue " ++ q ++ ": " ++ c ++ " is an alternative of every receive, so a message can't be called " ++ c)
        | otherwise -> (n,d,) <$> mapM (\(c, fs) -> (c,) <$> mapM (field c) fs) cs
    field c f = case f of
      TInt it | bits it <= 32 -> Right it
      _ -> qErr ("queue message " ++ c ++ ": a field is an integer of up to 32 bits, or a usize, not " ++ prettyTy f)
    qErr msg = Left (TypeError Mismatch msg Nothing)

-- | Only def interrupt, and what it calls, posts to a queue; only main's side (what main
-- calls, without going through def interrupt) receives. Then each cell has one writer.
queueSides :: M.Map String a -> [Decl] -> Term -> Either TypeError ()
queueSides queues decls main = case [msg | (f, e) <- ("main", main) : M.toList defs, msg <- wrong f e] of
  msg : _ -> Left (TypeError Mismatch msg Nothing)
  [] -> Right ()
  where
    defs = M.fromList [(f, e) | Def f _ e <- decls]
    calls e = S.toList (freeVars e `S.intersection` M.keysSet defs)
    reach seen [] = seen
    reach seen (f : fs)
      | f `S.member` seen = reach seen fs
      | otherwise = reach (S.insert f seen) (calls (defs M.! f) ++ fs)
    fromMain = reach (S.singleton interruptDef) (calls main)
    fromIrq = reach S.empty [interruptDef | M.member interruptDef defs]
    wrong f e =
      [ "post(" ++ q ++ ", …) is in " ++ (if f == "main" then "main" else f ++ ", which main calls") ++ ": only def interrupt, and what it calls, posts to a queue"
      | f == "main" || (f /= interruptDef && f `S.member` fromMain)
      , App (Var "post") a <- universe e
      , Just (q, _) <- [spread a]
      , M.member q queues
      ]
        ++ [ "receive(" ++ q ++ ") is in " ++ (if f == interruptDef then f else f ++ ", which def interrupt calls") ++ ": only main's side receives from a queue"
           | f `S.member` fromIrq
           , Case s _ <- universe e
           , App (Var "receive") a <- [unAt s]
           , Var q <- [unAt a]
           , M.member q queues
           ]

-- | A term without the positions around it (but keeping those inside).
unAt :: Term -> Term
unAt (At _ e) = unAt e
unAt e = e

inferDecls :: M.Map String (Integer, String, [(String, [IntTy])]) -> [Decl] -> Term -> Either TypeError Program
inferDecls queues userDecls main = evalStateT go (St 0 M.empty M.empty S.empty M.empty [] bitsInfo)
  where
    decls = optionDecl : arrayDecl : userDecls
    bitsInfo = M.fromList [(b, (it, fs)) | Bitdata b it fs <- userDecls]
    sig =
      Sig
        { sData = M.fromList [(d, (lin, ps, cs)) | Data lin d ps cs <- decls]
        , sCons = M.fromList [(c, (d, fs)) | Data _ d _ cs <- decls, (c, fs) <- cs]
        , sCodata = M.fromList [(d, (ps, os)) | Codata d ps os <- decls]
        , sDefs = M.fromList [(f, t) | Def f t _ <- userDecls]
        , sOps = M.fromList [(op, (l, a, r)) | (l, ops) <- builtinEffects ++ [(l, os) | Effect l os <- decls], (op, a, r) <- ops]
        , sBits = bitsInfo
        , sCells = cellSlots userDecls
        , sQueues = queues
        }
    groups = terminatingGroups userDecls (recursiveGroups userDecls)
    go = do
      decls' <- forM userDecls $ \d -> case d of
        Def f t e -> do
          let (vs, _, body) = case t of
                TForall vs' es' b -> (vs', es', b)
                _ -> ([], [], t)
              env = Env sig M.empty (M.findWithDefault S.empty f groups) (M.fromList vs)
          startDef
          (e', _) <- check env e body
          Just . Def f (resolveBits bitsInfo t) <$> finish env e'
        Bitdata {} -> pure Nothing
        Queue {} -> pure Nothing -- made into cells above
        -- ponytail: a cell element is one word slot, so at most 32 bits (or usize) to fit on
        -- RV32 too; i64 cells need two slots there.
        Cell n it@(IntTy _ b) len v
          | b > 32 -> failWith Mismatch ("cell " ++ n ++ " : " ++ prettyTy (TInt it) ++ ": a cell holds an integer of up to 32 bits, or a usize")
          | v > snd (intRange it) -> failWith Mismatch ("cell " ++ n ++ ": " ++ show v ++ " does not fit in " ++ prettyTy (TInt it))
          | len == Just 0 -> failWith Mismatch ("cell " ++ n ++ ": an array cell needs at least one element")
          | otherwise -> pure (Just d)
        Data lin n ps cs -> pure (Just (Data lin n ps [(c, map (resolveBits bitsInfo) fs) | (c, fs) <- cs]))
        Codata n ps os -> pure (Just (Codata n ps [(o, resolveBits bitsInfo ot) | (o, ot) <- os]))
        Effect l ops -> pure (Just (Effect l [(op, resolveBits bitsInfo a, resolveBits bitsInfo r) | (op, a, r) <- ops]))
      startDef
      let env = Env sig M.empty S.empty M.empty
      (m, _, _) <- infer env main
      Program [d | Just d <- decls'] <$> finish env m
    startDef = modify (\s -> s {stUsed = M.keysSet (sDefs sig), stBinders = M.empty})

-- | How a cell is used, for errors.
cellUse :: String -> Maybe Integer -> String
cellUse c len = case len of
  Nothing -> "cell " ++ c ++ " is read with get(" ++ c ++ ") and written with set(" ++ c ++ ", v)"
  Just _ -> "cell " ++ c ++ " is an array: read it with getAt(" ++ c ++ ", i) and write it with setAt(" ++ c ++ ", i, v)"

-- | An access written like a call, c, (c, x) or (c, x, y): the cell's name and the rest.
spread :: Term -> Maybe (String, [Term])
spread a = case stripAt a of
  Var c -> Just (c, [])
  Pair c x | Var n <- stripAt c -> Just (n, case stripAt x of Pair i v -> [i, v]; _ -> [x])
  _ -> Nothing

-- | @receive(q)@ as a case's scrutinee: the queue.
receiveOf :: Env -> Term -> Maybe String
receiveOf env s = case unAt s of
  App (Var "receive") a
    | Nothing <- M.lookup "receive" (eLocals env)
    , not (M.member "receive" (sDefs (eSig env)))
    , Var q <- unAt a
    , M.member q (sQueues (eSig env)) -> Just q
  _ -> Nothing

-- | @case receive(q) of { C(x, …) -> e | … | Lost(n) -> e | Empty -> e }@ as cell accesses:
-- first the messages lost since the last Lost (n of them, a u32), then Empty, then the
-- message at tail, whose fields are read before tail moves on.
receiveTerm :: Env -> String -> [(String, [String], Term)] -> I Term
receiveTerm env q alts = do
  let (n, d, cs) = sQueues (eSig env) M.! q
      want = [(c, length fs) | (c, fs) <- cs] ++ [("Lost", 1), ("Empty", 0)]
      names = [c | (c, _, _) <- alts]
  forM_ alts $ \(c, xs, _) -> case lookup c want of
    Nothing -> failWith Mismatch ("receive(" ++ q ++ "): " ++ (if c == "_" then "_ would hide a message" else c ++ " is not a " ++ d ++ " message") ++ "; list each of " ++ unwords (map fst want))
    Just k -> when (length xs /= k) $ failWith Mismatch ("receive(" ++ q ++ "): " ++ c ++ " has " ++ show k ++ " fields, given " ++ show (length xs))
  case [c | (c, _) <- want, c `notElem` names] ++ [c | (c : rest) <- tails' names, c `elem` rest] of
    [] -> pure ()
    c : _ -> failWith NonExhaustive ("receive(" ++ q ++ ") lists " ++ c ++ (if c `elem` names then " twice" else " nowhere") ++ ": each of " ++ unwords (map fst want) ++ " once")
  let arm c = case [(xs, b) | (c', xs, b) <- alts, c' == c] of
        a : _ -> a
        [] -> ([], UnitLit) -- unreachable: checked above
      v = Var
      cell c = Var (q ++ "%" ++ c)
      get' c = App (Var "get") (cell c)
      set' c e = App (Var "set") (Pair (cell c) e)
      getAt' c i = App (Var "getAt") (Pair (cell c) i)
      bind x e b = if x == "_" then b else Let x e b
      eq a b = Prim Eq a b
      msg (j, (c, fs)) =
        let (xs, b) = arm c
         in (eq (v "rcv%k") (NumLit Nothing j), foldr (\(i, (x, f)) r -> bind x (Convert f (getAt' ("f" ++ show i) (v "rcv%i"))) r) (Seq (set' "tail" (Prim (Arith Wrap Add) (v "rcv%t") (NumLit Nothing 1))) b) (zip [0 :: Int ..] (zip xs fs)))
      chain = case reverse (map msg (zip [0 ..] cs)) of
        (_, lastArm) : rest -> foldl (\r (t, a) -> If t a r) lastArm rest
        [] -> snd (arm "Empty")
      (lostX, lostB) = case arm "Lost" of
        (x : _, b) -> (x, b)
        ([], b) -> ("_", b)
  pure $
    Let "rcv%l" (get' "lost") $
      Let "rcv%d" (Prim (Arith Wrap Sub) (v "rcv%l") (get' "seen")) $
        If
          (eq (v "rcv%d") (NumLit Nothing 0))
          ( Let "rcv%t" (get' "tail") $
              If (eq (get' "head") (v "rcv%t")) (snd (arm "Empty")) $
                Let "rcv%i" (Prim (Bits And) (v "rcv%t") (NumLit Nothing (n - 1))) $
                  Let "rcv%k" (getAt' "tag" (v "rcv%i")) chain
          )
          (Seq (set' "seen" (v "rcv%l")) (bind lostX (v "rcv%d") lostB))
  where
    tails' xs = case xs of
      [] -> []
      _ : rest -> xs : tails' rest

-- Variables ---------------------------------------------------------------------------------

freshTy :: I Ty
freshTy = do
  s <- get
  put s {stNext = stNext s + 1}
  pure (TMeta (stNext s))

freshEff :: I String
freshEff = do
  s <- get
  put s {stNext = stNext s + 1}
  pure ("?" ++ show (stNext s))

isEffMeta :: String -> Bool
isEffMeta = ("?" `isPrefixOf`)

effId :: String -> Int
effId = read . drop 1

-- | Replace holes with fresh type variables.
fill :: Ty -> I Ty
fill t = case t of
  TMeta (-1) -> freshTy
  TFun a e b -> TFun <$> fill a <*> pure e <*> fill b
  TLFun a e b -> TLFun <$> fill a <*> pure e <*> fill b
  TData d as -> TData d <$> mapM fill as
  TBox a -> TBox <$> fill a
  TPair a b -> TPair <$> fill a <*> fill b
  TRef a -> TRef <$> fill a
  TMut a -> TMut <$> fill a
  _ -> pure t

-- | Follow solved variables at the top.
shallow :: Ty -> I Ty
shallow t@(TMeta n) = do
  sol <- gets stTy
  maybe (pure t) shallow (M.lookup n sol)
shallow t = pure t

zonk :: Ty -> I Ty
zonk t = do
  t' <- shallow t
  case t' of
    TFun a e b -> TFun <$> zonk a <*> pure e <*> zonk b
    TLFun a e b -> TLFun <$> zonk a <*> pure e <*> zonk b
    TData d as -> TData d <$> mapM zonk as
    TBox a -> TBox <$> zonk a
    TPair a b -> TPair <$> zonk a <*> zonk b
    TRef a -> TRef <$> zonk a
    TMut a -> TMut <$> zonk a
    _ -> pure t'

-- | The concrete labels an effect stands for so far (effect variables expanded).
expand :: Eff -> I Eff
expand e0 = do
  sols <- gets stEff
  let go seen e = S.unions [lbl seen l | l <- S.toList e]
      lbl seen l
        | isEffMeta l, l `S.notMember` seen = go (S.insert l seen) (M.findWithDefault S.empty (effId l) sols)
        | isEffMeta l = S.empty
        | otherwise = S.singleton l
  pure (go S.empty e0)

-- | @actual ⊆ expected@: labels not already in @expected@ flow into its first effect variable.
-- With no variable to absorb them, the core checker reports the missing effect.
effLE :: Eff -> Eff -> I ()
effLE actual expected = do
  a <- expand actual
  e <- expand expected
  let extra = a S.\\ e
  case filter isEffMeta (S.toList expected) of
    v : _ | not (S.null extra) -> modify (\s -> s {stEff = M.insertWith S.union (effId v) extra (stEff s)})
    _ -> pure ()

bindMeta :: Int -> Ty -> I ()
bindMeta n t = do
  t' <- zonk t
  when (occurs t') $ failWith Mismatch ("infinite type: ?" ++ show n ++ " = " ++ prettyTy t')
  -- The type of an integer literal can only become an integer type: say so where it happens.
  lits <- gets stLits
  when (n `elem` lits) $ case t' of
    TInt _ -> pure ()
    TMeta m -> modify (\s -> s {stLits = m : stLits s})
    _ -> failWith Mismatch ("expected " ++ prettyTy t' ++ ", got an integer")
  modify (\s -> s {stTy = M.insert n t' (stTy s)})
  where
    occurs u = case u of
      TMeta m -> m == n
      TFun a _ b -> occurs a || occurs b
      TLFun a _ b -> occurs a || occurs b
      TData _ as -> any occurs as
      TBox a -> occurs a
      TPair a b -> occurs a || occurs b
      TRef a -> occurs a
      TMut a -> occurs a
      _ -> False

-- | Relate an actual type to an expected one: unification, except that with @sub@ a function
-- may have fewer effects than expected and a free function may stand for a linear one.
rel :: Bool -> Ty -> Ty -> I ()
rel sub a b = do
  a' <- shallow a
  b' <- shallow b
  case (a', b') of
    (TMeta m, TMeta n) | m == n -> pure ()
    (TMeta m, t) -> bindMeta m t
    (t, TMeta m) -> bindMeta m t
    (TFun p e r, TFun p' e' r') -> fun p e r p' e' r'
    (TFun p e r, TLFun p' e' r') | sub -> fun p e r p' e' r'
    (TLFun p e r, TLFun p' e' r') -> fun p e r p' e' r'
    (TData d as, TData d' bs) | d == d', length as == length bs -> zipWithM_ (rel False) as bs
    (TBox x, TBox y) -> rel sub x y
    (TPair x y, TPair x' y') -> rel sub x x' >> rel sub y y'
    (TRef x, TRef y) -> rel False x y
    (TMut x, TMut y) -> rel False x y
    _
      | a' == b' -> pure ()
      | otherwise -> do
          za <- zonk a'
          zb <- zonk b'
          failWith Mismatch ("expected " ++ prettyTy zb ++ ", got " ++ prettyTy za)
  where
    fun p e r p' e' r' = do
      rel sub p' p
      effLE e e'
      unless sub (effLE e' e)
      rel sub r r'

-- Binders ---------------------------------------------------------------------------------

-- | Bring a binder into scope under a name not yet taken in this definition.
binder :: Env -> String -> Ty -> I (String, Env)
binder env x t = do
  s <- get
  let x' = case dropWhile (`S.member` stUsed s) (x : [x ++ "~" ++ show i | i <- [1 :: Int ..]]) of
        n : _ -> n
        [] -> x -- unreachable: the candidates are infinite
  put s {stUsed = S.insert x' (stUsed s), stBinders = M.insert x' t (stBinders s)}
  pure (x', env {eLocals = M.insert x (x', t) (eLocals env)})

local :: Env -> String -> I (String, Ty)
local env x = maybe (failWith NotAPlace (x ++ " is not a local variable")) pure (M.lookup x (eLocals env))

-- Inference -------------------------------------------------------------------------------

check :: Env -> Term -> Ty -> I (Term, Eff)
check env (At p e) expected = located p $ do
  (e', eff) <- check env e expected
  pure (At p e', eff)
check env tm expected = do
  ex <- shallow expected
  case (tm, ex) of
    (Lam x t b, TFun p e r) -> lamAgainst Lam x t b p e r
    (Lam x t b, TLFun p e r) -> lamAgainst Lam x t b p e r
    (NumLit Nothing n, TInt _) -> pure (NumLit (Just ex) n, S.empty)
    (If c (BoolLit False) (BoolLit True), _) | Just _ <- notLess c -> do
      (tm', t, eff) <- infer env tm
      rel True t ex
      pure (tm', eff)
    (Con c [] args, TData d tys) | Just (d', _) <- M.lookup c (sCons sig), d == d' -> conTerm c tys args
    (Cocase d [] bs, TData d' tys) | d == d' -> cocaseTerm d tys bs
    (If c a b, _) -> do
      (c', ec) <- check env c TBool
      (a', ea) <- check env a ex
      (b', eb) <- check env b ex
      pure (If c' a' b', S.unions [ec, ea, eb])
    (Let x e b, _) -> do
      (e', te, ee) <- infer env e
      (x', env') <- binder env x te
      (b', eb) <- check env' b ex
      pure (Let x' e' b', ee <> eb)
    (Seq a b, _) -> do
      (a', ea) <- check env a TUnit
      (b', eb) <- check env b ex
      pure (Seq a' b', ea <> eb)
    (Case e alts, _)
      | Just q <- receiveOf env e -> receiveTerm env q alts >>= \r -> check env r ex
      | otherwise -> caseTerm e alts (Just ex)
    _ -> do
      (tm', t, eff) <- infer env tm
      rel True t ex
      pure (tm', eff)
  where
    sig = eSig env
    lamAgainst mk x t b p e r = do
      t' <- fill t
      rel False t' p
      zt <- zonk t'
      (x', env') <- binder env x (content zt)
      (b', eb) <- check env' b r
      effLE eb e
      pure (mk x' t' b', S.empty)
    conTerm c tys args = do
      (_, fields, tys') <- conInfo env c tys
      noFields c fields args
      rs <- zipWithM (check env) args (map (inst env c tys') fields)
      pure (Con c tys' (map fst rs), S.unions (map snd rs))
    cocaseTerm d tys bs = do
      (ps, obs) <- codataInfo env d
      bs' <- forM bs $ \(o, b) -> do
        ot <- maybe (failWith NonExhaustive (d ++ " has no observation " ++ o)) pure (lookup o obs)
        (b', _) <- check env b (substTy (M.fromList (zip ps tys)) M.empty ot)
        pure (o, b')
      pure (Cocase d tys bs', S.empty)
    caseTerm e alts mex = do
      (_, c', eff) <- caseOf env e alts mex
      pure (c', eff)

-- | The type a binder has: a reference parameter binds its contents.
content :: Ty -> Ty
content (TMut c) = c
content (TRef c) = c
content t = t

conInfo :: Env -> String -> [Ty] -> I (String, [Ty], [Ty])
conInfo env c tys = do
  (d, fields) <- maybe (failWith Unbound ("constructor " ++ c)) pure (M.lookup c (sCons (eSig env)))
  let ps = maybe [] (\(_, p, _) -> p) (M.lookup d (sData (eSig env)))
  tys' <- if null tys then mapM (const freshTy) ps else mapM fill tys
  pure (d, fields, tys')

inst :: Env -> String -> [Ty] -> Ty -> Ty
inst env c tys =
  let d = maybe "" fst (M.lookup c (sCons (eSig env)))
      ps = maybe [] (\(_, p, _) -> p) (M.lookup d (sData (eSig env)))
   in substTy (M.fromList (zip ps tys)) M.empty

-- | A constructor with fields written without them: usually C (x) for C(x), which applies C
-- to x (the fields follow the name with no space).
noFields :: String -> [Ty] -> [Term] -> I ()
noFields c fields args = when (null args && not (null fields)) $
  failWith Mismatch (c ++ " has " ++ show (length fields) ++ " field" ++ (if length fields == 1 then "" else "s") ++ ": write " ++ c ++ "(…), with no space before the parenthesis")

codataInfo :: Env -> String -> I ([String], [(String, Ty)])
codataInfo env d = maybe (failWith Unbound ("codata " ++ d)) pure (M.lookup d (sCodata (eSig env)))

-- | Infer a case expression; with an expected type, branches are checked against it.
caseOf :: Env -> Term -> [(String, [String], Term)] -> Maybe Ty -> I (Ty, Term, Eff)
caseOf env e alts mex = do
  (e0, te0, ee) <- infer env e
  -- A case on a box is a case on its contents (how nested patterns look inside Box fields).
  (e', te) <- shallow te0 >>= \t -> pure (case t of { TBox c -> (Unbox e0, c); _ -> (e0, te0) })
  (c0, _, _) <- case alts of
    a : _ -> pure a
    [] -> failWith NonExhaustive "empty case"
  (d, _, tys) <- conInfo env c0 []
  rel False te (TData d tys)
  resTy <- maybe freshTy pure mex
  -- A last alternative _ -> e stands for every constructor not listed before it: it stays one
  -- default alternative (spec/core.md §1.4), or is the alternative of the one constructor it
  -- covers (which keeps that branch's fields, for reuse).
  let cons = maybe [] (\(_, _, cs) -> cs) (M.lookup d (sData (eSig env)))
      rest' = [(c', fs) | (c', fs) <- cons, c' `notElem` [k | (k, _, _) <- alts]]
      unlisted (c, xs, b)
        | c == "_", [(c', fs)] <- rest' = [(c', map (const "_") fs, b)]
        | c == "_", null rest' = []
        | otherwise = [(c, xs, b)]
  rs <- forM (concatMap unlisted alts) $ \(c, xs, b) -> case c of
    "_" -> (\(b', eb) -> (("_", [], b'), eb)) <$> check env b resTy
    _ -> do
     (_, fields, _) <- conInfo env c []
     when (length xs /= length fields) $ failWith Mismatch (c ++ ": wrong number of pattern variables")
     (xs', env') <- binders env (zip xs (map (inst env c tys) fields))
     (b', eb) <- check env' b resTy
     pure ((c, xs', b'), eb)
  pure (resTy, Case e' (map fst rs), S.unions (ee : map snd rs))

binders :: Env -> [(String, Ty)] -> I ([String], Env)
binders env [] = pure ([], env)
binders env ((x, t) : rest) = do
  (x', env') <- binder env x t
  (xs', env'') <- binders env' rest
  pure (x' : xs', env'')

infer :: Env -> Term -> I (Term, Ty, Eff)
infer env tm = case tm of
  At p e -> located p $ do
    (e', t, eff) <- infer env e
    pure (At p e', t, eff)
  Var x
    | Just (x', t) <- M.lookup x (eLocals env) -> pure (Var x', t, S.empty)
    | Just t <- M.lookup x (sDefs sig) -> case t of
        TForall vs es body -> do
          tys <- mapM (const freshTy) vs
          effs <- mapM (const freshEff) es
          let ty = substTy (M.fromList (zip (map fst vs) tys)) (M.fromList (zip es (map S.singleton effs))) body
          pure (TyApp x tys (map S.singleton effs), ty, diverge x)
        _ -> pure (Var x, t, diverge x)
    | M.member x (sOps sig) -> failWith Mismatch ("operation " ++ x ++ " must be applied: " ++ x ++ "(…)")
    | Just (_, _, len) <- M.lookup x (sCells sig) -> failWith Mismatch (cellUse x len)
    | Just AEmpty <- lookup x arrayOps -> do
        elemTy <- freshTy
        pure (ArrayPrim AEmpty elemTy [], TData "Array" [elemTy], S.empty)
    | Just op <- lookup x arrayOps -> arrayArity op >>= \n -> failWith Mismatch (x ++ " must be applied to its " ++ show n ++ " arguments (std.array has it as a function)")
    | Just op <- lookup x floatOps -> failWith Mismatch (x ++ " must be applied to its " ++ show (length (fst (floatOpType op))) ++ " arguments (std.float has it as a function)")
    | otherwise -> failWith Unbound x
  TyApp f tys effs -> case M.lookup f (sDefs sig) of
    Just (TForall vs es body) | length tys == length vs -> do
      tys' <- mapM fill tys
      effs' <- if null effs then mapM (fmap S.singleton . const freshEff) es else pure effs
      let ty = substTy (M.fromList (zip (map fst vs) tys')) (M.fromList (zip es effs')) body
      pure (TyApp f tys' effs', ty, diverge f)
    _ -> failWith Mismatch (f ++ ": wrong type arguments")
  UnitLit -> pure (tm, TUnit, S.empty)
  BoolLit _ -> pure (tm, TBool, S.empty)
  IntLit t _ -> pure (tm, TInt t, S.empty)
  NumLit Nothing n -> do
    m <- freshTy
    case m of
      TMeta k -> modify (\s -> s {stLits = k : stLits s})
      _ -> pure ()
    pure (NumLit (Just m) n, m, S.empty)
  NumLit (Just t) _ -> pure (tm, t, S.empty)
  FloatLit _ _ -> pure (tm, TFloat, S.empty)
  Convert to e -> do
    (e', te, ee) <- infer env e
    zt <- zonk te
    case zt of
      TInt _ -> pure (Convert to e', TInt to, ee)
      TMeta _ -> pure (Convert to e', TInt to, ee) -- a literal: defaults to i64
      TFloat -> pure (FloatPrim (FToInt to) [e'], TInt to, ee)
      _ -> failWith Mismatch ("conversion of non-integer " ++ prettyTy zt)
  FloatPrim FOfInt [e] -> do
    (e', te, ee) <- infer env e
    zt <- zonk te
    case zt of
      TInt _ -> pure (FloatPrim FOfInt [e'], TFloat, ee)
      TMeta _ -> pure (FloatPrim FOfInt [e'], TFloat, ee)
      TFloat -> failWith Mismatch "e as f64: e is already f64"
      _ -> failWith Mismatch ("conversion of non-integer " ++ prettyTy zt)
  -- a >= b and a <= b, which the parser wrote as not (a < b): at f64, IEEE's >=.
  FloatPrim FGe [a, b] -> do
    (a', ta, ea) <- infer env a
    (b', eb) <- check env b ta
    za <- zonk ta
    pure (if za == TFloat then FloatPrim FGe [a', b'] else If (Prim Lt a' b') (BoolLit False) (BoolLit True), TBool, S.union ea eb)
  If c (BoolLit False) (BoolLit True) | Just ge <- notLess c -> infer env ge
  FloatPrim op args -> infer env (foldl App (Var (concat [n | (n, o) <- floatOps, o == op])) args)
  Prim op a b -> do
    (a', ta, ea) <- infer env a
    (b', eb) <- check env b ta
    za <- zonk ta
    let (t, extra) = case op of
          Eq -> (TBool, S.empty)
          Lt -> (TBool, S.empty)
          Arith Checked _ | za == TFloat -> (ta, S.empty) -- IEEE: inf and NaN, no panics
          Arith Checked _ -> (ta, S.singleton panicE)
          Arith Optional _ -> (TData "Option" [ta], S.empty)
          Arith _ _ -> (ta, S.empty)
          Bits _ -> (ta, S.empty)
    pure (Prim op a' b', t, S.unions [ea, eb, extra])
  If c a b -> do
    (c', ec) <- check env c TBool
    (a', ta, ea) <- infer env a
    (b', eb) <- check env b ta
    pure (If c' a' b', ta, S.unions [ec, ea, eb])
  Lam x t b -> lam Lam TFun x t b
  LLam x t b -> lam LLam TLFun x t b
  -- Cells: get(c), set(c, v), getAt(c, i), setAt(c, i, v) read and write word slots; an
  -- index past the end panics (the checked subtraction that computes the slot).
  App (Var acc) a
    | acc `elem` ["get", "set", "getAt", "setAt"]
    , Nothing <- M.lookup acc (eLocals env)
    , not (M.member acc (sDefs sig))
    , Just (c, args) <- spread a
    , Nothing <- M.lookup c (eLocals env)
    , Just (off, it, len) <- M.lookup c (sCells sig) -> do
        let load s = Convert it (Perform "%cellLoad" s)
            store s v = Perform "%cellStore" (Pair s (Convert usize v))
            slot n i = Prim (Arith Checked Sub) (IntLit usize (off + n - 1)) (Prim (Arith Checked Sub) (IntLit usize (n - 1)) i)
            index i = case stripAt i of
              NumLit Nothing _ -> check env i (TInt usize)
              _ -> do
                (i', ti, ei) <- infer env i
                ti' <- zonk ti
                case ti' of
                  TInt _ -> pure (Convert usize i', ei)
                  _ -> failWith Mismatch ("the index of " ++ acc ++ "(" ++ c ++ ", …) is a " ++ prettyTy ti' ++ ", not an integer")
            shared = S.singleton sharedE
        case (acc, len, args) of
          ("get", Nothing, []) -> pure (load (IntLit usize off), TInt it, shared)
          ("set", Nothing, [v]) -> do
            (v', ev) <- check env v (TInt it)
            pure (store (IntLit usize off) v', TUnit, shared <> ev)
          ("getAt", Just n, [i]) -> do
            (i', ei) <- index i
            pure (load (slot n i'), TInt it, S.insert panicE (shared <> ei))
          ("setAt", Just n, [i, v]) -> do
            (i', ei) <- index i
            (v', ev) <- check env v (TInt it)
            pure (store (slot n i') v', TUnit, S.insert panicE (shared <> ei <> ev))
          _ -> failWith Mismatch (cellUse c len)
  -- post(q, C(e, …)) (spec/surface.md, "Queues"): the arguments, then the tag and fields
  -- in the slot at head, then head moves on; a full queue counts the message as lost.
  App (Var "post") a
    | Nothing <- M.lookup "post" (eLocals env)
    , not (M.member "post" (sDefs sig))
    , Just (q, args) <- spread a
    , Just (n, d, cs) <- M.lookup q (sQueues sig) -> case map unAt args of
        [Con c [] es] | Just (j, fs) <- lookup c [(c', (j, fs)) | (j, (c', fs)) <- zip [0 ..] cs] -> do
          when (length es /= length fs) $
            failWith Mismatch (c ++ " has " ++ show (length fs) ++ " fields, given " ++ show (length es))
          rs <- zipWithM (check env) es (map TInt fs)
          (xs, _) <- binders env [("post%" ++ show i, TInt f) | (i, f) <- zip [0 :: Int ..] fs]
          (h, _) <- binder env "post%h" (TInt u32)
          let off c' = case M.lookup (q ++ "%" ++ c') (sCells sig) of
                Just (o, _, _) -> o
                Nothing -> error ("queue cell " ++ q ++ "%" ++ c')
              load c' = Convert u32 (Perform "%cellLoad" (IntLit usize (off c')))
              store k v = Perform "%cellStore" (Pair k (Convert usize v))
              at c' = Prim (Arith Wrap Add) (IntLit usize (off c')) (Convert usize (Prim (Bits And) (Var h) (IntLit u32 (n - 1))))
              wrapAdd x = Prim (Arith Wrap Add) x (IntLit u32 1)
              full = Prim Eq (Prim (Arith Wrap Sub) (Var h) (load "tail")) (IntLit u32 n)
              put' =
                foldr1 Seq $
                  store (at "tag") (IntLit u32 j)
                    : [store (at ("f" ++ show i)) (Var x) | (i, x) <- zip [0 :: Int ..] xs]
                    ++ [store (IntLit usize (off "head")) (wrapAdd (Var h))]
              body = Let h (load "head") (If full (store (IntLit usize (off "lost")) (wrapAdd (load "lost"))) put')
          pure (foldr (\(x, (e', _)) b -> Let x e' b) body (zip xs rs), TUnit, S.insert sharedE (S.unions (map snd rs)))
        _ -> failWith Mismatch ("post(" ++ q ++ ", m): m is a " ++ d ++ " constructor written out there, as in post(" ++ q ++ ", " ++ concat (take 1 (map fst cs)) ++ "(…))")
  App (Var "receive") a
    | Nothing <- M.lookup "receive" (eLocals env)
    , not (M.member "receive" (sDefs sig))
    , Var q <- unAt a
    , M.member q (sQueues sig) -> failWith Mismatch ("receive(" ++ q ++ ") is only the scrutinee of a case with one alternative per message and no _: case receive(" ++ q ++ ") of { C(x, …) -> … | Lost(n) -> … | Empty -> … }")
  App (Var op) a
    | Nothing <- M.lookup op (eLocals env)
    , not (M.member op (sDefs sig))
    , Just (l, ta, tr) <- M.lookup op (sOps sig) -> do
        (a', ea) <- check env a ta
        pure (Perform op a', tr, S.insert l ea)
  Perform op a -> infer env (App (Var op) a)
  ArrayPrim op _ args -> infer env (foldl App (Var (concat [n | (n, o) <- arrayOps, o == op])) args)
  ArrayLit t args -> do
    rs <- mapM (\a -> check env a t) args
    pure (ArrayLit t (map fst rs), TData "Array" [t], S.unions (map snd rs))
  -- arena f is typed as f (); Lower checks that nothing allocated inside can escape.
  App (Var x) f
    | Nothing <- M.lookup x (eLocals env)
    , not (M.member x (sDefs sig))
    , Just AArena <- lookup x arrayOps -> do
        (call, r, eff) <- infer env (App f UnitLit)
        case call of
          App f' _ -> pure (ArrayPrim AArena r [f'], r, eff)
          _ -> failWith Mismatch "arena takes a function of Unit: arena (\\u. e)"
  App _ _
    | (Var x, args) <- appSpine tm
    , Nothing <- M.lookup x (eLocals env)
    , not (M.member x (sDefs sig))
    , Just op <- lookup x floatOps -> do
        let (tys, r) = floatOpType op
        when (length args /= length tys) $
          failWith Mismatch (x ++ " takes " ++ show (length tys) ++ " arguments, given " ++ show (length args))
        rs <- zipWithM (check env) args tys
        pure (FloatPrim op (map fst rs), r, S.unions (map snd rs))
  App _ _
    | (Var x, args) <- appSpine tm
    , Nothing <- M.lookup x (eLocals env)
    , not (M.member x (sDefs sig))
    , Just op <- lookup x arrayOps -> do
        elemTy <- if op == ACompare then pure (TInt u8) else freshTy
        let (tys, r, eff) = arrayOpType op elemTy
        when (length args /= length tys) $
          failWith Mismatch (x ++ " takes " ++ show (length tys) ++ " arguments, given " ++ show (length args))
        rs <- zipWithM (check env) args tys
        pure (ArrayPrim op elemTy (map fst rs), r, S.unions (eff : map snd rs))
  App f a -> do
    (f', tf, ef) <- infer env f
    tf' <- shallow tf
    (p, latent, r) <- case tf' of
      TFun p e r -> pure (p, e, r)
      TLFun p e r -> pure (p, e, r)
      TMeta _ -> do
        p <- freshTy
        r <- freshTy
        v <- freshEff
        rel False tf' (TFun p (S.singleton v) r)
        pure (p, S.singleton v, r)
      _ -> do
        z <- zonk tf'
        failWith Mismatch ("applying a non-function of type " ++ prettyTy z)
    (a', ea) <- case a of
      Borrow x -> borrow TRef Borrow x p
      BorrowMut x -> borrow TMut BorrowMut x p
      _ -> check env a p
    pure (App f' a', r, S.unions [ef, ea, latent])
  Let x e b -> do
    (e', te, ee) <- infer env e
    (x', env') <- binder env x te
    (b', tb, eb) <- infer env' b
    pure (Let x' e' b', tb, ee <> eb)
  LetVar x e b -> do
    (e', te, ee) <- infer env e
    (x', env') <- binder env x te
    (b', tb, eb) <- infer env' b
    pure (LetVar x' e' b', tb, ee <> eb)
  Assign x e -> do
    (x', t) <- local env x
    (e', ee) <- check env e t
    pure (Assign x' e', TUnit, ee)
  Seq a b -> do
    (a', ea) <- check env a TUnit
    (b', tb, eb) <- infer env b
    pure (Seq a' b', tb, ea <> eb)
  -- Status(x): a bitdata value from its raw integer.
  Con c [] [x] | Just (it, _) <- M.lookup c (sBits sig) -> do
    (x', ex) <- check env x (TInt it)
    pure (x', TData c [], ex)
  BitsLit b fs -> case M.lookup b (sBits sig) of
    Nothing -> failWith Unbound ("bitdata " ++ b)
    Just (it, fields) -> do
      parts <- forM fs $ \(f, e) -> case [(lo, w) | (f', lo, w) <- fields, f' == f] of
        (lo, w) : _ -> do
          (e', ee) <- check env e (TInt it)
          pure (Prim (Bits Shl) (Prim (Bits And) e' (IntLit it (mask w))) (IntLit it (toInteger lo)), ee)
        [] -> failWith Unbound (b ++ " has no field " ++ f)
      pure (foldl (Prim (Bits Or)) (IntLit it 0) (map fst parts), TData b [], S.unions (map snd parts))
  Con c tys args -> do
    (d, fields, tys') <- conInfo env c tys
    noFields c fields args
    rs <- zipWithM (check env) args (map (inst env c tys') fields)
    pure (Con c tys' (map fst rs), TData d tys', S.unions (map snd rs))
  Case e alts | Just q <- receiveOf env e -> receiveTerm env q alts >>= infer env
  Case e alts -> do
    (t, c', eff) <- caseOf env e alts Nothing
    pure (c', t, eff)
  Box e -> do
    (e', t, eff) <- infer env e
    pure (Box e', TBox t, eff)
  Unbox e -> do
    (e', t, eff) <- infer env e
    m <- freshTy
    rel False t (TBox m)
    pure (Unbox e', m, eff)
  Pair a b -> do
    (a', ta, ea) <- infer env a
    (b', tb, eb) <- infer env b
    pure (Pair a' b', TPair ta tb, ea <> eb)
  LetPair x y e b -> do
    (e', te, ee) <- infer env e
    m1 <- freshTy
    m2 <- freshTy
    rel False te (TPair m1 m2)
    (x', env1) <- binder env x m1
    (y', env') <- binder env1 y m2
    (b', tb, eb) <- infer env' b
    pure (LetPair x' y' e' b', tb, ee <> eb)
  Handle l body cs -> do
    (b', tb, eb) <- infer env body
    cs' <- forM cs $ \(op, x, e) -> do
      (_, ta, tr) <- maybe (failWith Unbound ("operation " ++ op)) pure (M.lookup op (sOps sig))
      (x', env') <- binder env x ta
      (e', ee) <- check env' e tr
      pure ((op, x', e'), ee)
    eb' <- expand eb
    pure (Handle l b' (map fst cs'), tb, S.unions (S.delete l eb' : map snd cs'))
  Cocase d tys bs -> do
    (ps, _) <- codataInfo env d
    tys' <- if null tys then mapM (const freshTy) ps else mapM fill tys
    (tm', _) <- check env (Cocase d [] bs) (TData d tys')
    pure (tm', TData d tys', S.empty)
  Proj e o -> do
    (e', te, ee) <- infer env e
    zt <- zonk te
    case zt of
      TData b []
        | Just (it, fields) <- M.lookup b (sBits sig) -> case [(lo, w) | (f, lo, w) <- fields, f == o] of
            _ | o == "raw" -> pure (e', TInt it, ee)
            (lo, w) : _ -> pure (Prim (Bits And) (Prim (Bits Shr) e' (IntLit it (toInteger lo))) (IntLit it (mask w)), TInt it, ee)
            [] -> failWith Unbound (b ++ " has no field " ++ o)
      TData d tys
        | Just (ps, obs) <- M.lookup d (sCodata sig)
        , Just t <- lookup o obs ->
            pure (Proj e' o, substTy (M.fromList (zip ps tys)) M.empty t, ee)
      _ -> failWith Mismatch ("can't tell the type before ." ++ o ++ " (got " ++ prettyTy zt ++ "); add a type annotation")
  Borrow x -> do
    (x', t) <- local env x
    pure (Borrow x', t, S.empty) -- outside an argument: rejected later (RefEscape)
  BorrowMut x -> do
    (x', t) <- local env x
    pure (BorrowMut x', t, S.empty)
  where
    sig = eSig env
    diverge x = if x `S.member` eRec env then S.singleton divergeE else S.empty

    lam mk arrow x t b = do
      t' <- fill t
      (x', env') <- binder env x (content t')
      (b', tb, eb) <- infer env' b
      -- An arrow nobody wrote allows Alloc, as a written one does (implicitAlloc).
      pure (mk x' t' b', arrow t' (S.insert allocE eb) tb, S.empty)

    -- A borrow argument: the parameter must be a reference to the variable's type.
    borrow refTy ctor x p = do
      (x', t) <- local env x
      rel False p (refTy t)
      pure (ctor x', S.empty)

-- | The parser's @a >= b@ and @a <= b@: @not (a < b)@ (its branches are bare literals, which
-- no written @if@ has), possibly with the operands bound first. 'FGe' in place of the
-- comparison; inference turns it back for integers.
notLess :: Term -> Maybe Term
notLess c = case c of
  At p e -> At p <$> notLess e
  Let x e b -> Let x e <$> notLess b
  Prim Lt a b -> Just (FloatPrim FGe [a, b])
  _ -> Nothing

-- Finishing -------------------------------------------------------------------------------

-- | Replace solved variables, default the rest (literals to i64, other types to Unit,
-- effects to nothing), and choose λ or λ° by what each λ captures.
finish :: Env -> Term -> I Term
finish env tm = do
  -- Literals nothing constrained are i64, along with everything unified with them.
  lits <- gets stLits
  forM_ lits $ \k -> do
    z <- shallow (TMeta k)
    case z of
      TMeta k' -> bindMeta k' (TInt i64)
      _ -> pure ()
  tm' <- zonkTerm tm
  bs <- gets stBinders
  bs' <- traverse finalTy bs
  pure (linearize env bs' tm')

finalTy :: Ty -> I Ty
finalTy t = do
  z <- zonk t
  bits <- gets stBits
  resolveBits bits <$> deflt z
  where
    deflt u = case u of
      TMeta _ -> pure TUnit
      TFun a e b -> TFun <$> deflt a <*> finalEff e <*> deflt b
      TLFun a e b -> TLFun <$> deflt a <*> finalEff e <*> deflt b
      TData d as -> TData d <$> mapM deflt as
      TBox a -> TBox <$> deflt a
      TPair a b -> TPair <$> deflt a <*> deflt b
      TRef a -> TRef <$> deflt a
      TMut a -> TMut <$> deflt a
      _ -> pure u

finalEff :: Eff -> I Eff
finalEff e = do
  e' <- expand e
  pure (S.filter (not . isEffMeta) (e' <> S.filter (not . isEffMeta) e))

zonkTerm :: Term -> I Term
zonkTerm tm = do
  here <- case tm of
    Lam x t b -> (\t' -> Lam x t' b) <$> finalTy t
    LLam x t b -> (\t' -> LLam x t' b) <$> finalTy t
    Con c tys as -> (\tys' -> Con c tys' as) <$> mapM finalTy tys
    ArrayPrim op t as -> (\t' -> ArrayPrim op t' as) <$> finalTy t
    ArrayLit t as -> (\t' -> ArrayLit t' as) <$> finalTy t
    TyApp f tys effs -> TyApp f <$> mapM finalTy tys <*> mapM finalEff effs
    Cocase d tys bs -> (\tys' -> Cocase d tys' bs) <$> mapM finalTy tys
    NumLit (Just t) n -> do
      z <- zonk t
      case z of
        TInt it -> pure (IntLit it n)
        TMeta _ -> pure (IntLit i64 n)
        _ -> failWith Mismatch ("integer literal " ++ show n ++ " used as " ++ prettyTy z)
    NumLit Nothing n -> pure (IntLit i64 n)
    _ -> pure tm
  descendM zonkTerm here

-- | A field of @w@ bits, as a mask.
mask :: Int -> Integer
mask w = 2 ^ w - 1

-- | bitdata types are their underlying integers in the output.
resolveBits :: BitsInfo -> Ty -> Ty
resolveBits bits t = case t of
  TData b [] | Just (it, _) <- M.lookup b bits -> TInt it
  TFun a e r -> TFun (go a) e (go r)
  TLFun a e r -> TLFun (go a) e (go r)
  TData d as -> TData d (map go as)
  TBox a -> TBox (go a)
  TPair a b -> TPair (go a) (go b)
  TRef a -> TRef (go a)
  TMut a -> TMut (go a)
  TForall vs es b -> TForall vs es (go b)
  _ -> t
  where
    go = resolveBits bits

-- | λ captures a linear value ⇒ λ°.
linearize :: Env -> M.Map String Ty -> Term -> Term
linearize env bs = go
  where
    go tm = case descend go tm of
      Lam x t b | capturesLin x b -> LLam x t b
      t -> t
    capturesLin x b = any linVar (S.toList (S.delete x (freeVars b)))
    linVar v = maybe False ((== Lin) . kindOf) (M.lookup v bs)
    kindOf t = case t of
      TLFun {} -> Lin
      TBox a -> kindOf a
      TPair a b | Lin `elem` [kindOf a, kindOf b] -> Lin
      TVar a -> M.findWithDefault Lin a (eTv env)
      TData d as
        | Just (lin, _, _) <- M.lookup d (sData (eSig env)), lin || any ((== Lin) . kindOf) as -> Lin
      _ -> Free

-- | The head of an application and its arguments in order.
appSpine :: Term -> (Term, [Term])
appSpine (App f a) = let (h, as) = appSpine f in (h, as ++ [a])
appSpine t = (t, [])

arrayArity :: ArrayOp -> I Int
arrayArity op = (\(ts, _, _) -> length ts) . arrayOpType op <$> freshTy

freeVars :: Term -> S.Set String
freeVars tm = case tm of
  Var x -> S.singleton x
  Lam x _ b -> S.delete x (freeVars b)
  LLam x _ b -> S.delete x (freeVars b)
  Let x e b -> freeVars e <> S.delete x (freeVars b)
  LetVar x e b -> freeVars e <> S.delete x (freeVars b)
  LetPair x y e b -> freeVars e <> (freeVars b S.\\ S.fromList [x, y])
  Case e alts -> freeVars e <> S.unions [freeVars b S.\\ S.fromList xs | (_, xs, b) <- alts]
  Handle _ e cs -> freeVars e <> S.unions [S.delete x (freeVars b) | (_, x, b) <- cs]
  Assign x e -> S.insert x (freeVars e)
  Borrow x -> S.singleton x
  BorrowMut x -> S.singleton x
  _ -> S.unions (map freeVars (children tm))
