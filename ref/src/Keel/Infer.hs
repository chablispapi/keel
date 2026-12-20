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

import Control.Applicative ((<|>))
import Control.Monad (forM, forM_, unless, when, zipWithM, zipWithM_)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT (..), evalStateT, get, gets, modify, put)
import Data.Bits ((.&.))
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as M
import Data.Maybe (fromMaybe)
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
  , sRanges :: RangeInfo
  , sCells :: M.Map String (Integer, IntTy, Maybe Integer) -- ^ 'cellSlots'
  , sQueues :: M.Map String (Integer, String, [(String, [IntTy])]) -- ^ queue ↦ (capacity, message type, its constructors)
  , sRecords :: M.Map String [(String, Ty)] -- ^ record ↦ its fields as declared ('recordData')
  }

-- | bitdata name ↦ (underlying integer, fields with low bit and width).
type BitsInfo = M.Map String (IntTy, [(String, Int, Int)])

-- | range type name ↦ (base integer, lo, hi).
type RangeInfo = M.Map String (IntTy, Integer, Integer)

-- | A closed integer interval [lo, hi]; ivRange is True when narrowed by a range type.
data Iv = Iv {ivLo :: Integer, ivHi :: Integer, ivRange :: Bool}
  deriving (Eq, Show)

data St = St
  { stNext :: Int
  , stTy :: M.Map Int Ty             -- ^ solved type variables
  , stEff :: M.Map Int (S.Set String) -- ^ effect variables: what flows into them so far
  , stUsed :: S.Set String           -- ^ names taken in the current definition
  , stBinders :: M.Map String Ty     -- ^ types of the binders of the current definition
  , stLits :: [Int]                  -- ^ type variables of width-inferred literals
  , stBits :: BitsInfo
  , stRanges :: RangeInfo
  , stPos :: Maybe Pos               -- ^ innermost source position
  , stOverflows :: [(Maybe Pos, String)] -- ^ range-involved Panic causes in the current arrow
  }

type I = StateT St (Either TypeError)

data Env = Env
  { eSig :: Sig
  , eLocals :: M.Map String (String, Ty) -- ^ source name ↦ (core name, type)
  , eIvs :: M.Map String Iv              -- ^ source name ↦ known interval (when integer-typed)
  , eRec :: S.Set String                 -- ^ recursive group of the current definition
  , eTv :: M.Map String Kind
  }

failWith :: ErrKind -> String -> I a
failWith k msg = lift (Left (TypeError k msg Nothing))

-- | Run an inference step, attaching this position to its error if it has none.
located :: Pos -> I a -> I a
located p m = do
  old <- gets stPos
  modify (\s -> s {stPos = Just p})
  r <- StateT $ \s -> atPos p (runStateT m s)
  modify (\s -> s {stPos = old})
  pure r

-- | Infer a surface program; the result is a λK₃ program for "Keel.Mono".compile.
inferProgram :: Program -> Either TypeError Program
inferProgram = inferCore . implicitAlloc . implicitBox . recordData

inferCore :: Program -> Either TypeError Program
inferCore (Program decls0 main0) = do
  (queueDecls, main) <- taskPass decls0 main0
  queues <- M.fromList <$> sequence [(,) q <$> queueInfo q d n | Queue q d n <- queueDecls]
  queueSides queues queueDecls main
  let userDecls = concat [maybe [d] (\(n, _, cs) -> queueCells q n (maximum (0 : map (length . snd) cs))) (M.lookup q queues) | d <- queueDecls, let q = case d of Queue n _ _ -> n; _ -> ""]
  inferDecls queues userDecls main
  where
    queueInfo q d n = case [(lin, ps, cs) | Data lin d' ps cs <- decls0, d' == d] of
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

-- | Tasks (spec/surface.md): check each one, give every cell its ceiling (the highest priority
-- of the tasks that use it, through what they call), reject a use of a cell at a priority
-- below its ceiling outside @lock c in …@ (main runs at 0), then make each lock a raise and
-- restore of the PLIC threshold, and each task a 'taskDef'. Cells no task uses have no
-- ceiling: def interrupt and main share them one writer per word, as before.
taskPass :: [Decl] -> Term -> Either TypeError ([Decl], Term)
taskPass decls main = do
  mapM_ checkTask tasks
  case [m | (m, n) <- M.toList (M.fromListWith (+) [(m, 1 :: Int) | (_, _, m) <- tasks]), n > 1] of
    m : _ -> qErr ("two tasks are on irq " ++ show m)
    [] -> pure ()
  case lockErrs of
    msg : _ -> qErr msg
    [] -> pure ()
  pure (concatMap out decls, lower main)
  where
    tasks = [(f, p, m) | Task f p m <- decls]
    defs = M.fromList [(f, (t, e)) | Def f t e <- decls]
    cells = S.fromList [c | Cell c _ _ _ <- decls]
    qErr msg = Left (TypeError Mismatch msg Nothing)
    checkTask (f, p, m) = case M.lookup f defs of
      Nothing -> qErr ("task " ++ f ++ ": there is no def " ++ f)
      Just (t, _)
        | f == interruptDef -> qErr "task interrupt: def interrupt is the trap handler, not a task"
        | p < 1 || p > 7 -> qErr ("task " ++ f ++ ": the priority " ++ show p ++ " must be 1 to 7")
        | m < 1 || m > 1023 -> qErr ("task " ++ f ++ ": the interrupt source " ++ show m ++ " must be 1 to 1023")
        | TFun TUnit e TUnit <- t, all (`S.notMember` e) [allocE, recurseE, divergeE] -> Right ()
        | otherwise -> qErr ("task " ++ f ++ ": its type must be Unit ->{…, !Alloc, !Recurse} Unit, without Diverge; it is " ++ prettyTy t)
    -- Cell uses (operation, cell, locks held) and definitions referred to (with the locks
    -- held there) in a term. ponytail: a local that shadows a definition counts as a call.
    walk ls tm = case tm of
      Lock c e -> walk (S.insert c ls) e
      App (Var op) a
        | op `elem` ["get", "set", "getAt", "setAt"]
        , Just c <- cellOf (unAt a)
        , c `S.member` cells ->
            ([(op, c, ls)], []) <> walk ls a
      Var x | M.member x defs -> ([], [(x, ls)])
      _ -> foldMap (walk ls) (children tm)
    cellOf a = case a of
      Var c -> Just c
      Pair x _ | Var c <- unAt x -> Just c
      _ -> Nothing
    -- Every cell use reachable from a root, with the locks held and where it is.
    usesFrom root =
      let (direct, refs) = walk S.empty root
          go seen [] = seen
          go seen ((f, ls) : rest)
            | (f, ls) `S.member` seen = go seen rest
            | otherwise = go (S.insert (f, ls) seen) ([(g, ls <> l) | (g, l) <- snd (body f)] ++ rest)
          body f = walk S.empty (snd (defs M.! f))
       in [(op, c, ls, "it") | (op, c, ls) <- direct]
            ++ [(op, c, ls <> l, f) | (f, ls) <- S.toList (go S.empty refs), (op, c, l) <- fst (body f)]
    ctxs = ("main", 0, main) : [("task " ++ f, p, Var f) | (f, p, _) <- tasks]
    ceilings = M.fromListWith max [(c, (p, who)) | (who, p, root) <- drop 1 ctxs, (_, c, _, _) <- usesFrom root]
    lockErrs =
      [ op ++ "(" ++ c ++ (if op == "get" then ")" else ", …)") ++ " in " ++ (if at == "it" then who else at ++ ", which " ++ who ++ " calls,")
          ++ " runs at priority " ++ show p ++ ", but " ++ owner ++ " (priority " ++ show k ++ ") uses " ++ c
          ++ " too: write lock " ++ c ++ " in …"
      | (who, p, root) <- ctxs
      , (op, c, ls, at) <- usesFrom root
      , Just (k, owner) <- [M.lookup c ceilings]
      , p < k
      , c `S.notMember` ls
      ]
    out d = case d of
      Task f p m | Just (t, _) <- M.lookup f defs -> [Def (taskDef f p m) t (Lam "u" TUnit (App (Var f) (Var "u")))]
      Def f t e -> [Def f t (lower e)]
      _ -> [d]
    -- lock c in e: raise the PLIC threshold (hart 0, M mode) to c's ceiling, unless it is
    -- higher already, run e, and put the threshold back.
    lower tm = case tm of
      Lock c e0 -> let e = lower e0 in case M.lookup c ceilings of
        Nothing -> e
        Just (k, _) ->
          let thr = NumLit Nothing plicThreshold
              old = "lock%old"
              r = "lock%r"
           in Let old (App (Var "read32") thr) $
                Seq (If (Prim Lt (Var old) (NumLit Nothing k)) (App (Var "write32") (Pair thr (NumLit Nothing k))) UnitLit) $
                  Let r e (Seq (App (Var "write32") (Pair thr (Var old))) (Var r))
      _ -> descend lower tm

-- | QEMU virt's PLIC: the threshold of hart 0's M-mode context.
plicThreshold :: Integer
plicThreshold = 0x0C20_0000

-- | A term without the positions around it (but keeping those inside).
unAt :: Term -> Term
unAt (At _ e) = unAt e
unAt e = e

inferDecls :: M.Map String (Integer, String, [(String, [IntTy])]) -> [Decl] -> Term -> Either TypeError Program
inferDecls queues userDecls main = evalStateT go (St 0 M.empty M.empty S.empty M.empty [] bitsInfo rangeInfo Nothing [])
  where
    decls = builtinDataDecls ++ userDecls
    bitsInfo = M.fromList [(b, (it, fs)) | Bitdata b it fs <- userDecls]
    rangeInfo = M.fromList [(r, (it, lo, hi)) | RangeType r it lo hi <- userDecls]
    dataMap = M.fromList [(d, (lin, ps, cs)) | Data lin d ps cs <- decls]
    -- Multi-parameter definitions with a linear leading parameter: upgrade subsequent leading
    -- arrows from -> to -o so users don't have to write -o on normal multi-arg defs, while
    -- partial application still produces a linear one-shot closure (100% sound).
    defTys = M.fromList [(f, linearizeDefTy dataMap t e) | Def f t e <- userDecls]
    sig =
      Sig
        { sData = dataMap
        , sCons = M.fromList [(c, (d, fs)) | Data _ d _ cs <- decls, (c, fs) <- cs]
        , sCodata = M.fromList [(d, (ps, os)) | Codata d ps os <- decls]
        , sDefs = defTys
        , sOps = M.fromList [(op, (l, a, r)) | (l, ops) <- builtinEffects ++ [(l, os) | Effect l os <- decls], (op, a, r) <- ops]
        , sBits = bitsInfo
        , sRanges = rangeInfo
        , sCells = cellSlots userDecls
        , sQueues = queues
        , sRecords = M.fromList [(r, fs) | Record _ r _ fs <- userDecls]
        }
    groups = terminatingGroups userDecls (recursiveGroups userDecls)
    resolve = resolveSurface bitsInfo rangeInfo
    go = do
      forM_ [(n, it, lo, hi) | RangeType n it lo hi <- userDecls] $ \(n, it, lo, hi) -> do
        let (tlo, thi) = intRange it
        when (lo > hi) $
          failWith Mismatch ("type " ++ n ++ ": lower bound " ++ show lo ++ " is greater than upper bound " ++ show hi)
        when (lo < tlo || hi > thi) $
          failWith Mismatch ("type " ++ n ++ ": " ++ show lo ++ ".." ++ show hi ++ " does not fit in " ++ prettyTy (TInt it))
      decls' <- forM userDecls $ \d -> case d of
        Def f t0 e -> do
          let t = M.findWithDefault t0 f defTys
              (vs, _, body) = case t of
                TForall vs' es' b -> (vs', es', b)
                _ -> ([], [], t)
              env = Env sig M.empty M.empty (M.findWithDefault S.empty f groups) (M.fromList vs)
          startDef
          (e', eff, _) <- check env e body
          when (panicE `S.member` eff) checkOverflows
          Just . Def f (resolve t) <$> finish env e'
        Bitdata {} -> pure Nothing
        Record {} -> pure Nothing
        RangeType {} -> pure Nothing
        Queue {} -> pure Nothing -- made into cells above
        -- ponytail: a cell element is one word slot, so at most 32 bits (or usize) to fit on
        -- RV32 too; i64 cells need two slots there.
        Cell n it@(IntTy _ b) len v
          | b > 32 -> failWith Mismatch ("cell " ++ n ++ " : " ++ prettyTy (TInt it) ++ ": a cell holds an integer of up to 32 bits, or a usize")
          | v > snd (intRange it) -> failWith Mismatch ("cell " ++ n ++ ": " ++ show v ++ " does not fit in " ++ prettyTy (TInt it))
          | len == Just 0 -> failWith Mismatch ("cell " ++ n ++ ": an array cell needs at least one element")
          | otherwise -> pure (Just d)
        Data lin n ps cs -> pure (Just (Data lin n ps [(c, map resolve fs) | (c, fs) <- cs]))
        Codata n ps os -> pure (Just (Codata n ps [(o, resolve ot) | (o, ot) <- os]))
        Effect l ops -> pure (Just (Effect l [(op, resolve a, resolve r) | (op, a, r) <- ops]))
      startDef
      let env = Env sig M.empty M.empty S.empty M.empty
      (m, _, _, _) <- infer env main
      Program [d | Just d <- decls'] <$> finish env m
    startDef = modify (\s -> s {stUsed = M.keysSet (sDefs sig), stBinders = M.empty, stOverflows = []})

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
-- With no variable to absorb them, the core checker reports the missing effect — except when a
-- range-typed operation caused an unexpected Panic, where inference has the intervals to explain it.
effLE :: Eff -> Eff -> I ()
effLE actual expected = do
  a <- expand actual
  e <- expand expected
  let extra = a S.\\ e
  case filter isEffMeta (S.toList expected) of
    v : _ | not (S.null extra) -> modify (\s -> s {stEff = M.insertWith S.union (effId v) extra (stEff s)})
    [] | panicE `S.member` extra -> checkOverflows
    _ -> pure ()

checkOverflows :: I ()
checkOverflows = do
  ovs <- gets stOverflows
  case reverse ovs of
    (p, msg) : _ -> lift (Left (TypeError EffectMismatch msg p))
    [] -> pure ()

recordOverflow :: String -> I ()
recordOverflow msg = do
  p <- gets stPos
  modify (\s -> s {stOverflows = (p, msg) : stOverflows s})

bindMeta :: Int -> Ty -> I ()
bindMeta n t = do
  t' <- zonk t
  when (occurs t') $ failWith Mismatch ("infinite type: ?" ++ show n ++ " = " ++ prettyTy t')
  -- The type of an integer literal can only become an integer or range type: say so where it happens.
  lits <- gets stLits
  ranges <- gets stRanges
  when (n `elem` lits) $ case t' of
    TInt _ -> pure ()
    TData r [] | M.member r ranges -> pure ()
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
  zt <- zonk t
  binderIv env x t (tyIv (sRanges (eSig env)) zt)

-- | Like 'binder', with a known interval for an immutable local.
binderIv :: Env -> String -> Ty -> Maybe Iv -> I (String, Env)
binderIv env x t miv = do
  s <- get
  let x' = case dropWhile (`S.member` stUsed s) (x : [x ++ "~" ++ show i | i <- [1 :: Int ..]]) of
        n : _ -> n
        [] -> x -- unreachable: the candidates are infinite
      ivs' = maybe (M.delete x) (M.insert x) miv (eIvs env)
  put s {stUsed = S.insert x' (stUsed s), stBinders = M.insert x' t (stBinders s)}
  pure (x', env {eLocals = M.insert x (x', t) (eLocals env), eIvs = ivs'})

local :: Env -> String -> I (String, Ty)
local env x = maybe (failWith NotAPlace (x ++ " is not a local variable")) pure (M.lookup x (eLocals env))

-- Inference -------------------------------------------------------------------------------

check :: Env -> Term -> Ty -> I (Term, Eff, Maybe Iv)
check env (At p e) expected = located p $ do
  (e', eff, iv) <- check env e expected
  pure (At p e', eff, iv)
check env tm expected = do
  ex <- shallow expected
  case (tm, ex) of
    (Lam x t b, TFun p e r) -> lamAgainst Lam x t b p e r
    (Lam x t b, TLFun p e r) -> lamAgainst Lam x t b p e r
    (NumLit Nothing n, TInt _) -> pure (NumLit (Just ex) n, S.empty, Just (Iv n n False))
    (NumLit Nothing n, TData r []) | Just (it, lo, hi) <- M.lookup r (sRanges sig) ->
      if lo <= n && n <= hi
        then pure (IntLit it n, S.empty, Just (Iv n n True))
        else failWith Mismatch ("literal " ++ show n ++ " is out of range for " ++ r ++ " (" ++ show lo ++ ".." ++ show hi ++ ")")
    (Prim op a b, TInt it) | isArithOrBit op -> do
      (tm', t, eff, iv) <- inferPrim env (Just it) op a b
      rel True t ex
      pure (tm', eff, iv)
    (If c (BoolLit False) (BoolLit True), _) | Just _ <- notLess c -> do
      (tm', t, eff, iv) <- infer env tm
      rel True t ex
      pure (tm', eff, iv)
    (Con c [] args, TData d tys) | Just (d', _) <- M.lookup c (sCons sig), d == d' -> conTerm c tys args
    (Cocase d [] bs, TData d' tys) | d == d' -> cocaseTerm d tys bs
    (If c a b, _) -> do
      (c', ec, _) <- check env c TBool
      (a', ea, iva) <- check env a ex
      (b', eb, ivb) <- check env b ex
      pure (If c' a' b', S.unions [ec, ea, eb], joinIv iva ivb)
    (Let x e b, _) -> do
      (e', te, ee, ive) <- infer env e
      (x', env') <- binderIv env x te (ive <|> tyIv (sRanges sig) te)
      (b', eb, ivb) <- check env' b ex
      pure (Let x' e' b', ee <> eb, ivb)
    (Seq a b, _) -> do
      (a', ea, _) <- check env a TUnit
      (b', eb, ivb) <- check env b ex
      pure (Seq a' b', ea <> eb, ivb)
    (Case e alts, _)
      | Just q <- receiveOf env e -> receiveTerm env q alts >>= \r -> check env r ex
      | otherwise -> caseTerm e alts (Just ex)
    _ -> do
      (tm', t, eff, iv) <- infer env tm
      rel True t ex
      pure (tm', eff, iv)
  where
    sig = eSig env
    lamAgainst mk x t b p e r = do
      t' <- fill t
      rel False t' p
      zt <- zonk t'
      (x', env') <- binder env x (content zt)
      oldOv <- gets stOverflows
      modify (\s -> s {stOverflows = []})
      (b', eb, _) <- check env' b r
      effLE eb e
      modify (\s -> s {stOverflows = oldOv})
      pure (mk x' t' b', S.empty, Nothing)
    conTerm c tys args = do
      (_, fields, tys') <- conInfo env c tys
      noFields c fields args
      rs <- zipWithM (check env) args (map (inst env c tys') fields)
      pure (Con c tys' [e | (e, _, _) <- rs], S.unions [ef | (_, ef, _) <- rs], Nothing)
    cocaseTerm d tys bs = do
      (ps, obs) <- codataInfo env d
      bs' <- forM bs $ \(o, b) -> do
        ot <- maybe (failWith NonExhaustive (d ++ " has no observation " ++ o)) pure (lookup o obs)
        (b', _, _) <- check env b (substTy (M.fromList (zip ps tys)) M.empty ot)
        pure (o, b')
      pure (Cocase d tys bs', S.empty, Nothing)
    caseTerm e alts mex = do
      (_, c', eff, iv) <- caseOf env e alts mex
      pure (c', eff, iv)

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
caseOf :: Env -> Term -> [(String, [String], Term)] -> Maybe Ty -> I (Ty, Term, Eff, Maybe Iv)
caseOf env e alts mex = do
  (e0, te0, ee, _) <- infer env e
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
    "_" -> (\(b', eb, iv) -> (("_", [], b'), eb, iv)) <$> check env b resTy
    _ -> do
     (_, fields, _) <- conInfo env c []
     when (length xs /= length fields) $ failWith Mismatch (c ++ ": wrong number of pattern variables")
     (xs', env') <- binders env (zip xs (map (inst env c tys) fields))
     (b', eb, iv) <- check env' b resTy
     pure ((c, xs', b'), eb, iv)
  let iv = case [i | (_, _, i) <- rs] of
        [] -> Nothing
        is -> foldr1 joinIv is
  pure (resTy, Case e' [a | (a, _, _) <- rs], S.unions (ee : [ef | (_, ef, _) <- rs]), iv)

binders :: Env -> [(String, Ty)] -> I ([String], Env)
binders env [] = pure ([], env)
binders env ((x, t) : rest) = do
  (x', env') <- binder env x t
  (xs', env'') <- binders env' rest
  pure (x' : xs', env'')

infer :: Env -> Term -> I (Term, Ty, Eff, Maybe Iv)
infer env tm = case tm of
  At p e -> located p $ do
    (e', t, eff, iv) <- infer env e
    pure (At p e', t, eff, iv)
  Var x
    | Just (x', t) <- M.lookup x (eLocals env) -> do
        zt <- zonk t
        pure (Var x', t, S.empty, M.lookup x (eIvs env) <|> tyIv ranges zt)
    | Just t <- M.lookup x (sDefs sig) -> case t of
        TForall vs es body -> do
          tys <- mapM (const freshTy) vs
          effs <- mapM (const freshEff) es
          let ty = substTy (M.fromList (zip (map fst vs) tys)) (M.fromList (zip es (map S.singleton effs))) body
          pure (TyApp x tys (map S.singleton effs), ty, diverge x, tyIv ranges ty)
        _ -> pure (Var x, t, diverge x, tyIv ranges t)
    | M.member x (sOps sig) -> failWith Mismatch ("operation " ++ x ++ " must be applied: " ++ x ++ "(…)")
    | Just (_, _, len) <- M.lookup x (sCells sig) -> failWith Mismatch (cellUse x len)
    | Just AEmpty <- lookup x arrayOps -> do
        elemTy <- freshTy
        pure (ArrayPrim AEmpty elemTy [], TData "Array" [elemTy], S.empty, Nothing)
    | Just op <- lookup x arrayOps -> arrayArity op >>= \n -> failWith Mismatch (x ++ " must be applied to its " ++ show n ++ " arguments (std.array has it as a function)")
    | Just op <- lookup x floatOps -> failWith Mismatch (x ++ " must be applied to its " ++ show (length (fst (floatOpType op))) ++ " arguments (std.float has it as a function)")
    | otherwise -> failWith Unbound x
  TyApp f tys effs -> case M.lookup f (sDefs sig) of
    Just (TForall vs es body) | length tys == length vs -> do
      tys' <- mapM fill tys
      effs' <- if null effs then mapM (fmap S.singleton . const freshEff) es else pure effs
      let ty = substTy (M.fromList (zip (map fst vs) tys')) (M.fromList (zip es effs')) body
      pure (TyApp f tys' effs', ty, diverge f, tyIv ranges ty)
    _ -> failWith Mismatch (f ++ ": wrong type arguments")
  UnitLit -> pure (tm, TUnit, S.empty, Nothing)
  BoolLit _ -> pure (tm, TBool, S.empty, Nothing)
  IntLit t n -> pure (tm, TInt t, S.empty, Just (Iv n n False))
  NumLit Nothing n -> do
    m <- freshTy
    case m of
      TMeta k -> modify (\s -> s {stLits = k : stLits s})
      _ -> pure ()
    pure (NumLit (Just m) n, m, S.empty, Just (Iv n n False))
  NumLit (Just t) n -> pure (tm, t, S.empty, Just (Iv n n False))
  FloatLit _ _ -> pure (tm, TFloat, S.empty, Nothing)
  Convert to e -> do
    (e', te, ee, ive) <- infer env e
    zt <- zonk te
    case zt of
      _ | Just base <- intBase ranges zt ->
        let iv = case ive <|> tyIv ranges zt of
              Just r | fitsIv r (intRange to) -> Just r
              _ -> Just (fullIv to)
         in pure (if base == to then e' else Convert to e', TInt to, ee, iv)
      TMeta _ ->
        let iv = case ive of
              Just r | fitsIv r (intRange to) -> Just r
              _ -> Just (fullIv to)
         in pure (Convert to e', TInt to, ee, iv) -- a literal: defaults to i64
      TFloat -> pure (FloatPrim (FToInt to) [e'], TInt to, ee, Just (fullIv to))
      _ -> failWith Mismatch ("conversion of non-integer " ++ prettyTy zt)
  ConvertRange r e -> case M.lookup r ranges of
    Nothing -> failWith Unbound ("range type " ++ r)
    Just (it, lo, hi) -> do
      (e', te, ee, ive) <- infer env e
      zt <- zonk te
      (srcTerm, srcIt, srcIv) <- case zt of
        _ | Just base <- intBase ranges zt ->
          pure (e', base, fromMaybe (fullIv base) (ive <|> tyIv ranges zt))
        TMeta _ -> case ive of
          Just iv@(Iv n n' _) | n == n' ->
            let target = if fitsIv iv (lo, hi) then it else i64
             in rel False zt (TInt target) >> pure (e', target, iv)
          _ -> rel False zt (TInt it) >> pure (e', it, fullIv it)
        TFloat -> pure (FloatPrim (FToInt it) [e'], it, fullIv it)
        _ -> failWith Mismatch ("conversion of non-integer " ++ prettyTy zt)
      if fitsIv srcIv (lo, hi)
        then
          let res = if srcIt == it then srcTerm else Convert it srcTerm
           in pure (res, TData r [], ee, Just (srcIv {ivRange = True}))
        else do
          recordOverflow (descTerm e ++ " as " ++ r ++ " can fail: " ++ showIv srcIv ++ " does not fit " ++ show lo ++ ".." ++ show hi ++ "; this makes the function Panic")
          (tmp, _) <- binder env "rng%" (TInt srcIt)
          let (slo, shi) = intRange srcIt
              panicVal = Convert it (Prim (Arith Checked Sub) (IntLit u8 0) (IntLit u8 1))
              checked =
                if hi < slo || lo > shi
                  then Let tmp srcTerm panicVal
                  else
                    let lo' = max lo slo
                        hi' = min hi shi
                        okVal = if srcIt == it then Var tmp else Convert it (Var tmp)
                        hiCheck = if hi' < shi then If (Prim Lt (IntLit srcIt hi') (Var tmp)) panicVal okVal else okVal
                        loCheck = if lo' > slo then If (Prim Lt (Var tmp) (IntLit srcIt lo')) panicVal hiCheck else hiCheck
                     in Let tmp srcTerm loCheck
          pure (checked, TData r [], S.insert panicE ee, Just (Iv lo hi True))
  FloatPrim FOfInt [e] -> do
    (e', te, ee, _) <- infer env e
    zt <- zonk te
    case zt of
      _ | Just _ <- intBase ranges zt -> pure (FloatPrim FOfInt [e'], TFloat, ee, Nothing)
      TMeta _ -> pure (FloatPrim FOfInt [e'], TFloat, ee, Nothing)
      TFloat -> failWith Mismatch "e as f64: e is already f64"
      _ -> failWith Mismatch ("conversion of non-integer " ++ prettyTy zt)
  -- a >= b and a <= b, which the parser wrote as not (a < b): at f64, IEEE's >=.
  FloatPrim FGe [a, b] -> do
    (a', ta, ea, _) <- infer env a
    (b', eb, _) <- checkCompat env a' ta b
    za <- zonk ta
    pure (if za == TFloat then FloatPrim FGe [a', b'] else If (Prim Lt a' b') (BoolLit False) (BoolLit True), TBool, S.union ea eb, Nothing)
  If c (BoolLit False) (BoolLit True) | Just ge <- notLess c -> infer env ge
  FloatPrim op args -> infer env (foldl App (Var (concat [n | (n, o) <- floatOps, o == op])) args)
  Prim op a b -> inferPrim env Nothing op a b
  If c a b -> do
    (c', ec, _) <- check env c TBool
    (a', ta, ea, iva) <- infer env a
    (b', eb, ivb) <- check env b ta
    pure (If c' a' b', ta, S.unions [ec, ea, eb], joinIv iva ivb)
  Lam x t b -> lam Lam TFun x t b
  LLam x t b -> lam LLam TLFun x t b
  -- Cells: get(c), set(c, v), getAt(c, i), setAt(c, i, v) read and write word slots; an
  -- index past the end panics unless its interval proves it fits 0..n-1.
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
            safeSlot i = Prim (Arith Wrap Add) (IntLit usize off) i
            index i = case stripAt i of
              NumLit Nothing _ -> check env i (TInt usize)
              _ -> do
                (i', ti, ei, ivi) <- infer env i
                ti' <- zonk ti
                case intBase ranges ti' of
                  Just base -> pure (if base == usize then i' else Convert usize i', ei, ivi <|> tyIv ranges ti')
                  Nothing -> failWith Mismatch ("the index of " ++ acc ++ "(" ++ c ++ ", …) is a " ++ prettyTy ti' ++ ", not an integer")
            shared = S.singleton sharedE
            indexed n i = do
              (i', ei, ivi) <- index i
              let safe = maybe False (\iv -> fitsIv iv (0, n - 1)) ivi
              unless safe $ case ivi of
                Just iv | ivRange iv ->
                  recordOverflow (acc ++ "(" ++ c ++ ", " ++ descTerm i ++ ") can be out of bounds: " ++ showIv iv ++ " does not fit 0.." ++ show (n - 1) ++ "; this makes the function Panic")
                _ -> pure ()
              pure (if safe then safeSlot i' else slot n i', if safe then shared <> ei else S.insert panicE (shared <> ei))
        case (acc, len, args) of
          ("get", Nothing, []) -> pure (load (IntLit usize off), TInt it, shared, Just (fullIv it))
          ("set", Nothing, [v]) -> do
            (v', ev, _) <- check env v (TInt it)
            pure (store (IntLit usize off) v', TUnit, shared <> ev, Nothing)
          ("getAt", Just n, [i]) -> do
            (s, ef) <- indexed n i
            pure (load s, TInt it, ef, Just (fullIv it))
          ("setAt", Just n, [i, v]) -> do
            (s, ef) <- indexed n i
            (v', ev, _) <- check env v (TInt it)
            pure (store s v', TUnit, ef <> ev, Nothing)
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
          pure (foldr (\(x, (e', _, _)) b -> Let x e' b) body (zip xs rs), TUnit, S.insert sharedE (S.unions [ef | (_, ef, _) <- rs]), Nothing)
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
        (a', ea, _) <- check env a ta
        pure (Perform op a', tr, S.insert l ea, tyIv ranges tr)
  Perform op a -> infer env (App (Var op) a)
  ArrayPrim op _ args -> infer env (foldl App (Var (concat [n | (n, o) <- arrayOps, o == op])) args)
  ArrayLit t args -> do
    rs <- mapM (\a -> check env a t) args
    pure (ArrayLit t [e | (e, _, _) <- rs], TData "Array" [t], S.unions [ef | (_, ef, _) <- rs], Nothing)
  -- arena f is typed as f (); Lower checks that nothing allocated inside can escape.
  App (Var x) f
    | Nothing <- M.lookup x (eLocals env)
    , not (M.member x (sDefs sig))
    , Just AArena <- lookup x arrayOps -> do
        (call, r, eff, iv) <- infer env (App f UnitLit)
        case call of
          App f' _ -> pure (ArrayPrim AArena r [f'], r, eff, iv)
          _ -> failWith Mismatch "arena takes a function of Unit: arena (\\u. e)"
  -- par f g is typed as (f (), g ()); Check restricts both branches to pure computational effects.
  App _ _
    | (Var x, [f, g]) <- appSpine tm
    , Nothing <- M.lookup x (eLocals env)
    , not (M.member x (sDefs sig))
    , Just APar <- lookup x arrayOps -> do
        (cf, ta, ef, _) <- infer env (App f UnitLit)
        (cg, tb, eg, _) <- infer env (App g UnitLit)
        case (cf, cg) of
          (App f' _, App g' _) ->
            pure (ArrayPrim APar (TPair ta tb) [f', g'], TPair ta tb, S.unions [S.singleton allocE, ef, eg], Nothing)
          _ -> failWith Mismatch "par takes two functions of Unit: par (\\u. e1) (\\u. e2)"
  -- threadSpawn f: f is Unit ->{e} a or Unit -o{e} a; propagates e and adds Thread.
  App (Var x) f
    | Nothing <- M.lookup x (eLocals env)
    , not (M.member x (sDefs sig))
    , Just AThreadSpawn <- lookup x arrayOps -> do
        (cf, ta, ef, _) <- infer env (App f UnitLit)
        case cf of
          App f' _ ->
            pure (ArrayPrim AThreadSpawn ta [f'], TData "Task" [ta], S.unions [S.singleton allocE, S.singleton threadE, ef], Nothing)
          _ -> failWith Mismatch "threadSpawn takes a function of Unit: threadSpawn (\\u. e)"
  -- parMap f xs: check xs first so element type a flows into f's lambda parameter.
  App _ _
    | (Var x, [f, xs]) <- appSpine tm
    , Nothing <- M.lookup x (eLocals env)
    , not (M.member x (sDefs sig))
    , Just AParMap <- lookup x arrayOps -> do
        a <- freshTy
        b <- freshTy
        ef <- freshEff
        (xs', e2, _) <- check env xs (TData "Array" [a])
        (f', e1, _) <- check env f (TFun a (S.singleton ef) b)
        pure (ArrayPrim AParMap (TPair a b) [f', xs'], TData "Array" [b], S.unions [S.singleton allocE, S.singleton ef, e1, e2], Nothing)
  App _ _
    | (Var x, args) <- appSpine tm
    , Nothing <- M.lookup x (eLocals env)
    , not (M.member x (sDefs sig))
    , Just op <- lookup x floatOps -> do
        let (tys, r) = floatOpType op
        when (length args /= length tys) $
          failWith Mismatch (x ++ " takes " ++ show (length tys) ++ " arguments, given " ++ show (length args))
        rs <- zipWithM (check env) args tys
        pure (FloatPrim op [e | (e, _, _) <- rs], r, S.unions [ef | (_, ef, _) <- rs], tyIv ranges r)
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
        zr <- zonk r
        pure (ArrayPrim op elemTy [e | (e, _, _) <- rs], r, S.unions (eff : [ef | (_, ef, _) <- rs]), tyIv ranges zr)
  App f a -> do
    (f', tf, ef, _) <- infer env f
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
      _ -> (\(e', eff, _) -> (e', eff)) <$> check env a p
    zr <- zonk r
    pure (App f' a', r, S.unions [ef, ea, latent], tyIv ranges zr)
  Let x e b -> do
    (e', te, ee, ive) <- infer env e
    (x', env') <- binderIv env x te (ive <|> tyIv ranges te)
    (b', tb, eb, ivb) <- infer env' b
    pure (Let x' e' b', tb, ee <> eb, ivb)
  LetVar x e b -> do
    (e', te, ee, _) <- infer env e
    (x', env') <- binder env x te
    (b', tb, eb, ivb) <- infer env' b
    pure (LetVar x' e' b', tb, ee <> eb, ivb)
  Assign x e -> do
    (x', t) <- local env x
    (e', ee, _) <- check env e t
    pure (Assign x' e', TUnit, ee, Nothing)
  Seq a b -> do
    (a', ea, _) <- check env a TUnit
    (b', tb, eb, ivb) <- infer env b
    pure (Seq a' b', tb, ea <> eb, ivb)
  -- Status(x): a bitdata value from its raw integer.
  Con c [] [x] | Just (it, _) <- M.lookup c (sBits sig) -> do
    (x', ex, _) <- check env x (TInt it)
    pure (x', TData c [], ex, Nothing)
  BitsLit b ((_, e) : fs) | b == recordUpdate -> recordUpd e fs
  BitsLit b fs | Just rfs <- M.lookup b (sRecords sig) -> recordLit b rfs fs
  BitsLit b fs -> case M.lookup b (sBits sig) of
    Nothing -> failWith Unbound ("bitdata " ++ b)
    Just (it, fields) -> do
      parts <- forM fs $ \(f, e) -> case [(lo, w) | (f', lo, w) <- fields, f' == f] of
        (lo, w) : _ -> do
          (e', ee, _) <- check env e (TInt it)
          pure (Prim (Bits Shl) (Prim (Bits And) e' (IntLit it (mask w))) (IntLit it (toInteger lo)), ee)
        [] -> failWith Unbound (b ++ " has no field " ++ f)
      pure (foldl (Prim (Bits Or)) (IntLit it 0) (map fst parts), TData b [], S.unions (map snd parts), Nothing)
  Con c tys args -> do
    (d, fields, tys') <- conInfo env c tys
    noFields c fields args
    rs <- zipWithM (check env) args (map (inst env c tys') fields)
    pure (Con c tys' [e | (e, _, _) <- rs], TData d tys', S.unions [ef | (_, ef, _) <- rs], Nothing)
  Case e alts | Just q <- receiveOf env e -> receiveTerm env q alts >>= infer env
  Case e alts -> do
    (t, c', eff, iv) <- caseOf env e alts Nothing
    pure (c', t, eff, iv)
  Box e -> do
    (e', t, eff, _) <- infer env e
    pure (Box e', TBox t, eff, Nothing)
  Unbox e -> do
    (e', t, eff, _) <- infer env e
    m <- freshTy
    rel False t (TBox m)
    zm <- zonk m
    pure (Unbox e', m, eff, tyIv ranges zm)
  Pair a b -> do
    (a', ta, ea, _) <- infer env a
    (b', tb, eb, _) <- infer env b
    pure (Pair a' b', TPair ta tb, ea <> eb, Nothing)
  LetPair x y e b -> do
    (e', te, ee, _) <- infer env e
    m1 <- freshTy
    m2 <- freshTy
    rel False te (TPair m1 m2)
    (x', env1) <- binder env x m1
    (y', env') <- binder env1 y m2
    (b', tb, eb, ivb) <- infer env' b
    pure (LetPair x' y' e' b', tb, ee <> eb, ivb)
  Handle l body cs -> do
    (b', tb, eb, ivb) <- infer env body
    cs' <- forM cs $ \(op, x, e) -> do
      (_, ta, tr) <- maybe (failWith Unbound ("operation " ++ op)) pure (M.lookup op (sOps sig))
      (x', env') <- binder env x ta
      (e', ee, _) <- check env' e tr
      pure ((op, x', e'), ee)
    eb' <- expand eb
    pure (Handle l b' (map fst cs'), tb, S.unions (S.delete l eb' : map snd cs'), ivb)
  Cocase d tys bs -> do
    (ps, _) <- codataInfo env d
    tys' <- if null tys then mapM (const freshTy) ps else mapM fill tys
    (tm', _, _) <- check env (Cocase d [] bs) (TData d tys')
    pure (tm', TData d tys', S.empty, Nothing)
  Proj e o -> do
    (e', te, ee, _) <- infer env e
    zt <- zonk te
    case zt of
      TData b []
        | Just (it, fields) <- M.lookup b (sBits sig) -> case [(lo, w) | (f, lo, w) <- fields, f == o] of
            _ | o == "raw" -> pure (e', TInt it, ee, Just (fullIv it))
            (lo, w) : _ -> pure (Prim (Bits And) (Prim (Bits Shr) e' (IntLit it (toInteger lo))) (IntLit it (mask w)), TInt it, ee, Just (Iv 0 (mask w) False))
            [] -> failWith Unbound (b ++ " has no field " ++ o)
      TData d tys
        | Just rfs <- M.lookup d (sRecords sig)
        , Just j <- lookup o (zip (map fst rfs) [0 :: Int ..]) -> do
            fts <- recordFields d tys
            let (ft, unb) = fts !! j
            xs <- forM (zip [0 ..] fts) $ \(i, (t, _)) -> fst <$> binder env (if i == j then '%' : o else "_") t
            let rt = if unb then unboxed ft else ft
            pure (Case e' [(d, xs, (if unb then Unbox else id) (Var (xs !! j)))], rt, ee, tyIv ranges rt)
      TData d tys
        | Just (ps, obs) <- M.lookup d (sCodata sig)
        , Just t <- lookup o obs ->
            let rt = substTy (M.fromList (zip ps tys)) M.empty t
             in pure (Proj e' o, rt, ee, tyIv ranges rt)
      _ -> failWith Mismatch ("can't tell the type before ." ++ o ++ " (got " ++ prettyTy zt ++ "); add a type annotation")
  Borrow x -> do
    (x', t) <- local env x
    pure (Borrow x', t, S.empty, M.lookup x (eIvs env)) -- outside an argument: rejected later (RefEscape)
  BorrowMut x -> do
    (x', t) <- local env x
    pure (BorrowMut x', t, S.empty, M.lookup x (eIvs env))
  where
    sig = eSig env
    ranges = sRanges sig
    diverge x = if x `S.member` eRec env then S.singleton divergeE else S.empty

    lam mk arrow x t b = do
      t' <- fill t
      (x', env') <- binder env x (content t')
      (b', tb, eb, _) <- infer env' b
      -- An arrow nobody wrote allows Alloc, as a written one does (implicitAlloc).
      pure (mk x' t' b', arrow t' (S.insert recurseE (S.insert allocE eb)) tb, S.empty, Nothing)

    -- A record's field types at the given type arguments, each with whether implicitBox put
    -- it in a Box the record's declaration doesn't show.
    recordFields r tys = do
      (_, fields, _) <- conInfo env r tys
      let declared = maybe [] (map snd) (M.lookup r (sRecords sig))
      pure [(inst env r tys f, isBox f && not (isBox t)) | (f, t) <- zip fields declared]
    isBox t = case t of TBox _ -> True; _ -> False
    unboxed t = case t of TBox a -> a; _ -> t

    -- Every field written once, and only fields of the record.
    fieldNames r rfs fs complete = do
      let names = map fst fs
          known = map fst rfs
      forM_ names $ \f -> unless (f `elem` known) $ failWith Unbound (r ++ " has no field " ++ f)
      forM_ (zip [0 :: Int ..] names) $ \(i, f) -> when (f `elem` take i names) $ failWith Mismatch (r ++ ": field " ++ f ++ " is written twice")
      when complete $ forM_ known $ \f -> unless (f `elem` names) $ failWith Mismatch (r ++ " { … } has no field " ++ f ++ "; write every field")

    -- Field values in the order written, each let-bound to a fresh name: (binding, field index, name).
    fieldValues rfs fts fs = forM fs $ \(f, v) -> do
      let j = length (takeWhile ((/= f) . fst) rfs)
          (ft, unb) = fts !! j
      (v', ev, _) <- check env v (if unb then unboxed ft else ft)
      (x', _) <- binder env ('%' : f) ft
      pure ((x', v'), j, (if unb then Box else id) (Var x'), ev)

    -- R { f = e, … }: the constructor R, with the values evaluated in the order written.
    recordLit r rfs fs = do
      fieldNames r rfs fs True
      (_, _, tys) <- conInfo env r []
      fts <- recordFields r tys
      vs <- fieldValues rfs fts fs
      let args = [a | j <- [0 .. length fts - 1], (_, j', a, _) <- vs, j' == j]
      pure (foldr (\((x, v), _, _, _) b -> Let x v b) (Con r tys args) vs, TData r tys, S.unions [ev | (_, _, _, ev) <- vs], Nothing)

    -- e { f = v, … }: take e apart and build it again, so a unique e is updated in place.
    recordUpd e fs = do
      (e', te, ee, _) <- infer env e
      zt <- zonk te
      case zt of
        TData r tys | Just rfs <- M.lookup r (sRecords sig) -> do
          fieldNames r rfs fs False
          fts <- recordFields r tys
          vs <- fieldValues rfs fts fs
          olds <- forM (zip3 [0 :: Int ..] rfs fts) $ \(j, (f, _), (ft, _)) ->
            fst <$> binder env (if j `elem` [j' | (_, j', _, _) <- vs] then "_" else '%' : f) ft
          tmp <- fst <$> binder env "%rec" zt
          -- e, then the values, then take e apart: values that read e (p { x = p.x + 1 }) are done
          -- with it by then, so a unique e is reused in place.
          let args = [fromMaybe (Var x) (lookup j [(j', a) | (_, j', a, _) <- vs]) | (j, x) <- zip [0 ..] olds]
              body = foldr (\((x, v), _, _, _) k -> Let x v k) (Case (Var tmp) [(r, olds, Con r tys args)]) vs
          pure (Let tmp e' body, TData r tys, S.unions (ee : [ev | (_, _, _, ev) <- vs]), Nothing)
        _ -> failWith Mismatch ("can't tell the type before { " ++ unwords (map fst fs) ++ " = … } (got " ++ prettyTy zt ++ "); add a type annotation")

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
  ranges <- gets stRanges
  resolveSurface bits ranges <$> deflt z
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
  ranges <- gets stRanges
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
        TData r [] | Just (it, lo, hi) <- M.lookup r ranges ->
          if lo <= n && n <= hi
            then pure (IntLit it n)
            else failWith Mismatch ("literal " ++ show n ++ " is out of range for " ++ r ++ " (" ++ show lo ++ ".." ++ show hi ++ ")")
        TMeta _ -> pure (IntLit i64 n)
        _ -> failWith Mismatch ("integer literal " ++ show n ++ " used as " ++ prettyTy z)
    NumLit Nothing n -> pure (IntLit i64 n)
    _ -> pure tm
  descendM zonkTerm here

-- | A field of @w@ bits, as a mask.
mask :: Int -> Integer
mask w = 2 ^ w - 1

-- | bitdata and range types are their underlying integers in the output.
resolveSurface :: BitsInfo -> RangeInfo -> Ty -> Ty
resolveSurface bits ranges t = case t of
  TData b [] | Just (it, _) <- M.lookup b bits -> TInt it
  TData r [] | Just (it, _, _) <- M.lookup r ranges -> TInt it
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
    go = resolveSurface bits ranges

-- Range intervals -------------------------------------------------------------------------

-- | Smallest and largest values an integer type fits portably (usize must fit u32 too, for RV32).
safeRange :: IntTy -> (Integer, Integer)
safeRange (IntTy False 0) = intRange u32
safeRange it = intRange it

fullIv :: IntTy -> Iv
fullIv it = let (lo, hi) = intRange it in Iv lo hi False

fitsIv :: Iv -> (Integer, Integer) -> Bool
fitsIv (Iv lo hi _) (tlo, thi) = tlo <= lo && hi <= thi

joinIv :: Maybe Iv -> Maybe Iv -> Maybe Iv
joinIv (Just (Iv a b r1)) (Just (Iv c d r2)) = Just (Iv (min a c) (max b d) (r1 || r2))
joinIv _ _ = Nothing

clampIv :: Iv -> (Integer, Integer) -> Iv
clampIv (Iv lo hi r) (tlo, thi) = Iv (max tlo (min thi lo)) (max tlo (min thi hi)) r

tyIv :: RangeInfo -> Ty -> Maybe Iv
tyIv ranges t = case t of
  TInt it -> Just (fullIv it)
  TData r [] | Just (_, lo, hi) <- M.lookup r ranges -> Just (Iv lo hi True)
  _ -> Nothing

intBase :: RangeInfo -> Ty -> Maybe IntTy
intBase ranges t = case t of
  TInt it -> Just it
  TData r [] | Just (it, _, _) <- M.lookup r ranges -> Just it
  _ -> Nothing

isArithOrBit :: Prim -> Bool
isArithOrBit (Arith ov _) = ov /= Optional
isArithOrBit (Bits _) = True
isArithOrBit _ = False

arithIv :: ArithOp -> Iv -> Iv -> Iv
arithIv op (Iv alo ahi r1) (Iv blo bhi r2) = case op of
  Add -> Iv (alo + blo) (ahi + bhi) r
  Sub -> Iv (alo - bhi) (ahi - blo) r
  Mul -> let ps = [alo * blo, alo * bhi, ahi * blo, ahi * bhi] in Iv (minimum ps) (maximum ps) r
  _ -> Iv alo ahi r
  where
    r = r1 || r2

bitIv :: BitOp -> IntTy -> Maybe Iv -> Maybe Iv -> Maybe Iv
bitIv bop it (Just (Iv alo ahi ar)) (Just (Iv blo bhi br)) = case bop of
  And | blo == bhi, blo >= 0 -> Just (Iv 0 (if alo >= 0 then min ahi blo else blo) r)
  And | alo == ahi, alo >= 0 -> Just (Iv 0 (if blo >= 0 then min bhi alo else alo) r)
  Shr | blo == bhi, blo >= 0, blo < toInteger w ->
    let d = 2 ^ blo
     in Just (Iv (alo `div` d) (ahi `div` d) r)
  Shl | blo == bhi, blo >= 0, blo < toInteger w, alo >= 0 ->
    let m = 2 ^ blo
        res = Iv (alo * m) (ahi * m) r
     in if fitsIv res (safeRange it) then Just res else Just (fullIv it)
  _ -> Just (fullIv it)
  where
    w = if bits it == 0 then 32 else bits it
    r = ar || br
bitIv _ it _ _ = Just (fullIv it)

arithSym :: ArithOp -> String
arithSym op = case op of Add -> "+"; Sub -> "-"; Mul -> "*"; Div -> "/"; Rem -> "%"

showIv :: Iv -> String
showIv (Iv lo hi _) = show lo ++ ".." ++ show hi

descTerm :: Term -> String
descTerm tm = case stripAt tm of
  Var x -> x
  NumLit _ n -> show n
  IntLit _ n -> show n
  Convert it e -> descTerm e ++ " as " ++ prettyTy (TInt it)
  ConvertRange r e -> descTerm e ++ " as " ++ r
  Prim (Arith _ op) a b -> descTerm a ++ " " ++ arithSym op ++ " " ++ descTerm b
  _ -> "expression"

-- | Check the right operand of a binary primitive against the left's type, allowing two range
-- types (or a range type and a plain integer / literal) with the same base integer type.
checkCompat :: Env -> Term -> Ty -> Term -> I (Term, Eff, Maybe Iv)
checkCompat env a' ta (At p b) = located p $ do
  (b', eb, ivb) <- checkCompat env a' ta b
  pure (At p b', eb, ivb)
checkCompat env _ ta b = do
  let ranges = sRanges (eSig env)
  za <- zonk ta
  case za of
    _ | Just it <- intBase ranges za -> case stripAt b of
      NumLit Nothing _ -> check env b (TInt it)
      _ -> do
        (b', tb, eb, ivb) <- infer env b
        zb <- zonk tb
        case zb of
          _ | Just it' <- intBase ranges zb ->
            if it' == it
              then pure (b', eb, ivb <|> tyIv ranges zb)
              else failWith Mismatch ("expected " ++ prettyTy (TInt it) ++ ", got " ++ prettyTy zb)
          TMeta _ -> rel False tb (TInt it) >> pure (b', eb, ivb <|> Just (fullIv it))
          _ -> rel False tb za >> pure (b', eb, ivb)
    TMeta _ -> do
      (b', tb, eb, ivb) <- infer env b
      zb <- zonk tb
      case intBase ranges zb of
        Just it -> rel False ta (TInt it) >> pure (b', eb, ivb <|> tyIv ranges zb)
        Nothing -> rel False tb ta >> pure (b', eb, ivb)
    _ -> check env b ta

-- | Infer a binary primitive, proving checked + - * overflow-free when the operands' intervals fit.
inferPrim :: Env -> Maybe IntTy -> Prim -> Term -> Term -> I (Term, Ty, Eff, Maybe Iv)
inferPrim env hint op a b = do
  let ranges = sRanges (eSig env)
  (a', ta, ea, iva) <- case (hint, stripAt a) of
    (Just it, NumLit Nothing _) -> do
      (a1, ea1, iva1) <- check env a (TInt it)
      pure (a1, TInt it, ea1, iva1)
    _ -> infer env a
  (b', eb, ivb) <- checkCompat env a' ta b
  za <- zonk ta
  case intBase ranges za of
    Just it -> do
      let aIv = iva <|> tyIv ranges za
          bIv = ivb <|> Just (fullIv it)
          baseEff = ea <> eb
      case op of
        Eq -> pure (Prim op a' b', TBool, baseEff, Nothing)
        Lt -> pure (Prim op a' b', TBool, baseEff, Nothing)
        Arith Checked aop | aop `elem` [Add, Sub, Mul] -> case (aIv, bIv) of
          (Just ia, Just ib) ->
            let r = arithIv aop ia ib
             in if fitsIv r (safeRange it)
                  then pure (Prim (Arith Wrap aop) a' b', TInt it, baseEff, Just r)
                  else do
                    when (ivRange r) $ do
                      let (_, thi) = safeRange it
                          extreme = if ivHi r > thi then ivHi r else ivLo r
                      recordOverflow (descTerm a ++ " " ++ arithSym aop ++ " " ++ descTerm b ++ " can overflow " ++ prettyTy (TInt it) ++ ": " ++ showIv ia ++ " " ++ arithSym aop ++ " " ++ showIv ib ++ " reaches " ++ show extreme ++ "; this makes the function Panic")
                    pure (Prim op a' b', TInt it, S.insert panicE baseEff, Just (fullIv it))
          _ -> pure (Prim op a' b', TInt it, S.insert panicE baseEff, Just (fullIv it))
        Arith Checked _ -> pure (Prim op a' b', TInt it, S.insert panicE baseEff, Just (fullIv it))
        Arith Wrap aop ->
          let iv = case arithIv aop <$> aIv <*> bIv of
                Just r | fitsIv r (intRange it) -> Just r
                _ -> Just (fullIv it)
           in pure (Prim op a' b', TInt it, baseEff, iv)
        Arith Saturate aop ->
          let iv = case arithIv aop <$> aIv <*> bIv of
                Just r -> Just (clampIv r (intRange it))
                _ -> Just (fullIv it)
           in pure (Prim op a' b', TInt it, baseEff, iv)
        Arith Optional _ -> pure (Prim op a' b', TData "Option" [TInt it], baseEff, Nothing)
        Bits bop -> pure (Prim op a' b', TInt it, baseEff, bitIv bop it aIv bIv)
    Nothing -> do
      let (t, extra) = case op of
            Eq -> (TBool, S.empty)
            Lt -> (TBool, S.empty)
            Arith Checked _ | za == TFloat -> (ta, S.empty) -- IEEE: inf and NaN, no panics
            Arith Checked _ -> (ta, S.singleton panicE)
            Arith Optional _ -> (TData "Option" [ta], S.empty)
            Arith _ _ -> (ta, S.empty)
            Bits _ -> (ta, S.empty)
      pure (Prim op a' b', t, S.unions [ea, eb, extra], Nothing)

-- | Upgrade leading arrows after a linear parameter in a top-level multi-arg def from -> to -o.
linearizeDefTy :: M.Map String (Bool, [String], [(String, [Ty])]) -> Ty -> Term -> Ty
linearizeDefTy dataMap t e = case t of
  TForall vs es b -> TForall vs es (go (M.fromList vs) False b e)
  _ -> go M.empty False t e
  where
    go tv seenLin ty tm = case (ty, unAt tm) of
      (TFun p eff r, Lam _ _ b) ->
        let mk = if seenLin then TLFun else TFun
            seen' = seenLin || kindOfTy tv (content p) == Lin
         in mk p eff (go tv seen' r b)
      (TFun p eff r, LLam _ _ b) ->
        let seen' = seenLin || kindOfTy tv (content p) == Lin
         in TLFun p eff (go tv seen' r b)
      (TLFun p eff r, Lam _ _ b) ->
        let seen' = seenLin || kindOfTy tv (content p) == Lin
         in TLFun p eff (go tv seen' r b)
      (TLFun p eff r, LLam _ _ b) ->
        let seen' = seenLin || kindOfTy tv (content p) == Lin
         in TLFun p eff (go tv seen' r b)
      _ -> ty
    kindOfTy tv ty = case ty of
      TLFun {} -> Lin
      TBox a -> kindOfTy tv a
      TPair a b | Lin `elem` [kindOfTy tv a, kindOfTy tv b] -> Lin
      TVar a -> M.findWithDefault Lin a tv
      TData d as
        | Just (lin, _, _) <- M.lookup d dataMap
        , lin || any ((== Lin) . kindOfTy tv) as -> Lin
      _ -> Free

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
