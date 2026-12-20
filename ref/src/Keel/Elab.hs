-- | λK₃ → λK₂ (spec/core.md §3): check the second-class reference rules (including Hylo's law
-- of exclusivity for multi-argument calls), then translate @&@ / @&mut@ parameters, @var@
-- locals and assignment into pure state passing with join points on mutating branches.
--
-- A function with reference parameters @p₁ → … → pₙ →ε σ@ (where k ≥ 1 of the pᵢ are @&τ@ or
-- @&mut τ@) becomes @p₁' → … → pₙ' →ε (σ ⊗ (τ₁ ⊗ … ⊗ τₖ))@: it returns its result paired with
-- the final values of its reference parameters, and every call site rebinds each borrowed place.
-- Assignment @x := e@ binds a fresh version of @x@. The result is checked by the λK₂ checker,
-- so linearity of places is enforced on the elaborated program.
module Keel.Elab (checkRefs, elaborate, checkSurface) where

import Control.Monad (forM_, when)
import Control.Monad.Trans.State.Strict (State, evalState, get, put)
import Data.Map.Strict qualified as M
import Data.Maybe (isJust)
import Data.Set qualified as S
import Keel.Check (ErrKind (..), TypeError (..), atPos, checkProgram)
import Keel.Syntax

-- | Place-check, elaborate and type-check a λK₃ program.
checkSurface :: Program -> Either TypeError (Ty, Eff)
checkSurface p = checkRefs p >> checkProgram (elaborate p)

-- Helpers ---------------------------------------------------------------------------------

unAt :: Term -> Term
unAt (At _ e) = unAt e
unAt e = e

withAt :: Term -> TC a -> TC a
withAt (At p _) m = atPos p m
withAt _ m = m

appSpine :: Term -> (Term, [Term])
appSpine tm = case tm of
  At _ e -> appSpine e
  App f a -> let (h, as) = appSpine f in (h, as ++ [a])
  _ -> (tm, [])

peelLams :: Term -> ([(Bool, String, Ty)], Term)
peelLams tm = case tm of
  At _ e -> case peelLams e of
    ([], _) -> ([], tm)
    r -> r
  Lam x t b -> let (ps, body) = peelLams b in ((False, x, t) : ps, body)
  LLam x t b -> let (ps, body) = peelLams b in ((True, x, t) : ps, body)
  _ -> ([], tm)

borrowMutName :: Term -> Maybe String
borrowMutName tm = case unAt tm of
  BorrowMut x -> Just x
  _ -> Nothing

anyBorrowName :: Term -> Maybe String
anyBorrowName tm = case unAt tm of
  Borrow x -> Just x
  BorrowMut x -> Just x
  _ -> Nothing

isRef :: Ty -> Bool
isRef (TRef _) = True
isRef (TMut _) = True
isRef _ = False

refInner :: Ty -> Ty
refInner (TRef a) = a
refInner (TMut a) = a
refInner a = a

-- | If a function type's leading arrows include at least one reference parameter, split it
-- into those arrows and its final return type.
splitRefArrows :: Ty -> Maybe ([(Bool, Ty, Eff)], Ty)
splitRefArrows ty =
  let (as, r) = peel ty
   in if any (\(_, p, _) -> isRef p) as then Just (as, r) else Nothing
  where
    peel (TFun a e b) = let (as, r) = peel b in ((False, a, e) : as, r)
    peel (TLFun a e b) = let (as, r) = peel b in ((True, a, e) : as, r)
    peel x = ([], x)

unForall :: Ty -> Ty
unForall (TForall _ _ b) = b
unForall t = t

termFreeVars :: Term -> S.Set String
termFreeVars tm = case tm of
  Var x -> S.singleton x
  Lam x _ b -> S.delete x (termFreeVars b)
  LLam x _ b -> S.delete x (termFreeVars b)
  Let x e b -> termFreeVars e <> S.delete x (termFreeVars b)
  LetVar x e b -> termFreeVars e <> S.delete x (termFreeVars b)
  LetPair x y e b -> termFreeVars e <> (termFreeVars b S.\\ S.fromList [x, y])
  Case e alts -> termFreeVars e <> S.unions [termFreeVars b S.\\ S.fromList xs | (_, xs, b) <- alts]
  Handle _ e cs -> termFreeVars e <> S.unions [S.delete x (termFreeVars b) | (_, x, b) <- cs]
  Assign x e -> S.insert x (termFreeVars e)
  Borrow x -> S.singleton x
  BorrowMut x -> S.singleton x
  _ -> S.unions (map termFreeVars (children tm))

-- | Outer places assigned or mutably/rebindably borrowed inside a term (not crossing closures).
mutatedPlaces :: Term -> S.Set String
mutatedPlaces tm = case tm of
  Assign x e -> S.insert x (mutatedPlaces e)
  Borrow x -> S.singleton x
  BorrowMut x -> S.singleton x
  LetVar x e b -> mutatedPlaces e <> S.delete x (mutatedPlaces b)
  Let x e b -> mutatedPlaces e <> S.delete x (mutatedPlaces b)
  LetPair x y e b -> mutatedPlaces e <> (mutatedPlaces b S.\\ S.fromList [x, y])
  Lam {} -> S.empty
  LLam {} -> S.empty
  Cocase {} -> S.empty
  Handle _ b _ -> mutatedPlaces b
  Case e alts -> mutatedPlaces e <> S.unions [mutatedPlaces b S.\\ S.fromList xs | (_, xs, b) <- alts]
  _ -> S.unions (map mutatedPlaces (children tm))

-- Place checking (§3.2) -------------------------------------------------------------------

data Access
  = Mutable   -- ^ @&mut@ parameter or @var@
  | ReadOnly  -- ^ @&@ parameter
  | Frozen    -- ^ outer place inside a handled expression: readable only
  | Captured  -- ^ outer place inside a closure or handler clause: inaccessible
  deriving (Eq)

type TC = Either TypeError

err :: ErrKind -> String -> TC a
err k msg = Left (TypeError k msg Nothing)

checkRefs :: Program -> TC ()
checkRefs (Program decls main) = do
  forM_ decls $ \d -> case d of
    Data _ _ _ cs -> mapM_ tyOk (concatMap snd cs)
    Codata _ _ os -> mapM_ (tyOk . snd) os
    Effect _ ops -> forM_ ops $ \(_, a, r) -> tyOk a >> tyOk r
    Def _ t e -> tyOk t >> places defRefArities M.empty e
    Bitdata {} -> pure () -- removed by inference
    Record {} -> pure () -- removed by inference
    RangeType {} -> pure () -- removed by inference
    Cell {} -> pure ()
    Queue {} -> pure () -- removed by inference
    Task {} -> pure () -- removed by inference
  places defRefArities M.empty main
  where
    defRefArities =
      M.fromList
        [ (f, length as)
        | Def f t _ <- decls
        , Just (as, _) <- [splitRefArrows (unForall t)]
        ]

-- | References may appear only as the parameter type of an arrow.
tyOk :: Ty -> TC ()
tyOk t = case t of
  TRef _ -> err RefEscape ("reference type outside a parameter: " ++ show t)
  TMut _ -> err RefEscape ("reference type outside a parameter: " ++ show t)
  TFun a _ b -> paramOk a >> tyOk b
  TLFun a _ b -> paramOk a >> tyOk b
  TBox a -> tyOk a
  TPair a b -> tyOk a >> tyOk b
  TData _ as -> mapM_ tyOk as
  TForall _ _ b -> tyOk b
  _ -> pure ()

paramOk :: Ty -> TC ()
paramOk t = case t of
  TRef a -> tyOk a
  TMut a -> tyOk a
  _ -> tyOk t

places :: M.Map String Int -> M.Map String Access -> Term -> TC ()
places refDefs env tm = case tm of
  At p e -> atPos p (places refDefs env e)
  Var x -> readable x
  Assign x e -> writable x >> places refDefs env e
  App {} -> do
    let (h, args) = appSpine tm
    places refDefs env h
    case unAt h of
      Var f | Just n <- M.lookup f refDefs, length args < n ->
        err RefEscape ("partial application of " ++ f ++ ", which takes reference parameters")
      TyApp f _ _ | Just n <- M.lookup f refDefs, length args < n ->
        err RefEscape ("partial application of " ++ f ++ ", which takes reference parameters")
      _ -> pure ()
    forM_ args $ \a -> case unAt a of
      Borrow x -> withAt a (readable x >> rebindable x)
      BorrowMut x -> withAt a (writable x)
      _ -> places refDefs env a
    -- Hylo's law of exclusivity: a place mutably borrowed in a call cannot be borrowed or read
    -- anywhere else in the same call.
    let indexed = zip [0 :: Int ..] args
        hFree = termFreeVars h
    forM_ indexed $ \(i, a) -> case borrowMutName a of
      Nothing -> pure ()
      Just x -> do
        when (x `S.member` hFree) $
          withAt a (err AliasConflict (x ++ " cannot be read while mutably borrowed in the same call"))
        forM_ indexed $ \(j, b) -> when (j /= i) $ case unAt b of
          BorrowMut y | y == x ->
            withAt b (err AliasConflict (x ++ " cannot be borrowed mutably twice in the same call"))
          Borrow y | y == x ->
            withAt b (err AliasConflict (x ++ " cannot be borrowed both mutably and immutably in the same call"))
          _ | x `S.member` termFreeVars b ->
            withAt b (err AliasConflict (x ++ " cannot be read while mutably borrowed in the same call"))
          _ -> pure ()
  Borrow x -> err RefEscape ("&" ++ x ++ " is only allowed as a function argument")
  BorrowMut x -> err RefEscape ("&mut " ++ x ++ " is only allowed as a function argument")
  Lam {} -> checkLam
  LLam {} -> checkLam
  LetVar x e b -> places refDefs env e >> places refDefs (M.insert x Mutable env) b
  Handle _ b cs -> do
    places refDefs (M.map freeze env) b
    forM_ cs $ \(_, _, c) -> places refDefs (M.map (const Captured) env) c
  Cocase _ _ bs -> forM_ bs $ \(_, b) -> places refDefs (M.map (const Captured) env) b
  _ -> mapM_ (places refDefs env) (children tm)
  where
    checkLam = do
      let (ps, body) = peelLams tm
      mapM_ (\(_, _, t) -> paramOk t) ps
      let enter m (_, x, t) = case t of
            TMut _ -> M.insert x Mutable m
            TRef _ -> M.insert x ReadOnly m
            _ -> M.delete x m
          env' = foldl enter (M.map (const Captured) env) ps
      places refDefs env' body
    freeze a = if a == Captured then Captured else Frozen
    readable x = when (M.lookup x env == Just Captured) $ err PlaceCapture (x ++ " is a place from outside this closure")
    writable x = case M.lookup x env of
      Nothing -> err NotAPlace (x ++ " is not a &mut parameter or var")
      Just Captured -> err PlaceCapture (x ++ " is a place from outside this closure")
      Just Frozen -> err PlaceCapture (x ++ " can't be changed inside a handled expression")
      Just ReadOnly -> err NotMutable (x ++ " is a read-only (&) parameter")
      Just Mutable -> pure ()
    -- &x passes x and gets it back (§3.3), so x must be a place this code may rebind.
    rebindable x = case M.lookup x env of
      Nothing -> err NotAPlace (x ++ " is not a parameter or var")
      Just Frozen -> err PlaceCapture (x ++ " can't be borrowed inside a handled expression")
      _ -> pure ()

-- Elaboration (§3.3) ----------------------------------------------------------------------

type M = State Int

-- | Fresh names contain @#@, which source names never do.
fresh :: String -> M String
fresh base = do
  n <- get
  put (n + 1)
  pure (base ++ "#" ++ show n)

-- | Current name of each place in scope.
type Places = M.Map String String

-- | Continuation: the rest of the computation, given the updated places and a term for the
-- value. The value term is consumed before any further code is emitted.
type K = Places -> Term -> M Term

elaborate :: Program -> Program
elaborate (Program decls main) = evalState (Program <$> mapM decl decls <*> top main) 0
  where
    decl d = case d of
      Data l n ps cs -> pure (Data l n ps [(c, map elabTy fs) | (c, fs) <- cs])
      Codata n ps os -> pure (Codata n ps [(o, elabTy ty) | (o, ty) <- os])
      Effect l ops -> pure (Effect l [(op, elabTy a, elabTy r) | (op, a, r) <- ops])
      Def f t e -> Def f (elabTy t) <$> top e
      Bitdata {} -> pure d
      Record {} -> pure d
      RangeType {} -> pure d
      Cell {} -> pure d
      Queue {} -> pure d
      Task {} -> pure d
    top e = expr M.empty e (\_ v -> pure v)

-- | Multi-ref arrow translation: @p₁ → … → pₙ →ε σ@ with reference parameters @τ₁, …, τₖ@
-- becomes @p₁' → … → pₙ' →ε (σ ⊗ (τ₁ ⊗ … ⊗ τₖ))@. For a single ref parameter this is
-- identical to @τ →ε σ ⊗ τ@.
elabTy :: Ty -> Ty
elabTy t = case t of
  TForall vs es b -> TForall vs es (elabTy b)
  _ | Just (arrows, ret) <- splitRefArrows t ->
        let refs = [elabTy (refInner p) | (_, p, _) <- arrows, isRef p]
            ret' = TPair (elabTy ret) (foldr1 TPair refs)
         in foldr (\(lin, p, e) acc -> (if lin then TLFun else TFun) (elabTy p) e acc) ret' arrows
  TFun a e b -> TFun (elabTy a) e (elabTy b)
  TLFun a e b -> TLFun (elabTy a) e (elabTy b)
  TBox a -> TBox (elabTy a)
  TPair a b -> TPair (elabTy a) (elabTy b)
  TData d as -> TData d (map elabTy as)
  TRef a -> elabTy a
  TMut a -> elabTy a
  _ -> t

hasRef :: Ty -> Bool
hasRef t = case t of
  TRef _ -> True
  TMut _ -> True
  TFun a _ b -> hasRef a || hasRef b
  TLFun a _ b -> hasRef a || hasRef b
  TBox a -> hasRef a
  TPair a b -> hasRef a || hasRef b
  TData _ as -> any hasRef as
  TForall _ _ b -> hasRef b
  _ -> False

-- | Does the term need elaboration? Terms that don't are core already (up to renaming places).
usesRefs :: Term -> Bool
usesRefs tm = case tm of
  Assign {} -> True
  Seq {} -> True
  LetVar {} -> True
  Borrow _ -> True
  BorrowMut _ -> True
  Lam _ t b -> hasRef t || usesRefs b
  LLam _ t b -> hasRef t || usesRefs b
  _ -> any usesRefs (children tm)

-- | Replace reads of places with their current names.
rename :: Places -> Term -> Term
rename ps (Var x) = Var (M.findWithDefault x x ps)
rename ps tm = descend (rename ps) tm

packVars :: [String] -> Term
packVars [v] = Var v
packVars (v : vs) = Pair (Var v) (packVars vs)
packVars [] = UnitLit

unpackVars :: Term -> [(String, String)] -> Places -> (Places -> M Term) -> M Term
unpackVars _ [] ps k = k ps
unpackVars src [(orig, newName)] ps k = Let newName src <$> k (M.insert orig newName ps)
unpackVars src ((orig, newName) : rest) ps k = case rest of
  [(o2, n2)] -> LetPair newName n2 src <$> k (M.insert o2 n2 (M.insert orig newName ps))
  _ -> do
    tl <- fresh "p"
    LetPair newName tl src <$> unpackVars (Var tl) rest (M.insert orig newName ps) k

expr :: Places -> Term -> K -> M Term
expr ps tm k
  | not (usesRefs tm) = k ps (rename ps tm)
  | otherwise = case tm of
      At _ e -> expr ps e k -- positions are kept only where no references are elaborated
      Assign x e -> expr ps e $ \ps1 v -> do
        x' <- fresh x
        Let x' v <$> k (M.insert x x' ps1) UnitLit
      -- Statement if/case that mutates exactly one outer place: return the updated place
      -- directly with no pair allocation (O(N) join point, compatible with !Alloc).
      Seq a b -> case unAt a of
        If c t f -> expr ps c $ \ps1 vc ->
          case [p | p <- M.keys ps1, p `S.member` (mutatedPlaces t <> mutatedPlaces f)] of
            [p] -> do
              let br x = expr ps1 x (\psB v -> fresh "seq" >>= \u -> pure (Let u v (Var (M.findWithDefault p p psB))))
              t' <- br t
              f' <- br f
              p' <- fresh p
              Let p' (If vc t' f') <$> expr (M.insert p p' ps1) b k
            _ -> joinIf ps1 vc t f $ \ps2 v -> do
              u <- fresh "seq"
              Let u v <$> expr ps2 b k
        Case e alts -> expr ps e $ \ps1 ve ->
          case [p | p <- M.keys ps1, p `S.member` S.unions [mutatedPlaces br S.\\ S.fromList xs | (_, xs, br) <- alts]] of
            [p] -> do
              alts' <- mapM (\(c, xs, br) -> (c,xs,) <$> expr ps1 br (\psB v -> fresh "seq" >>= \u -> pure (Let u v (Var (M.findWithDefault p p psB))))) alts
              p' <- fresh p
              Let p' (Case ve alts') <$> expr (M.insert p p' ps1) b k
            _ -> joinCase ps1 ve alts $ \ps2 v -> do
              u <- fresh "seq"
              Let u v <$> expr ps2 b k
        _ -> expr ps a $ \ps1 v -> do
          u <- fresh "seq"
          Let u v <$> expr ps1 b k
      LetVar x e b -> expr ps e $ \ps1 v -> do
        x' <- fresh x
        Let x' v <$> expr (M.insert x x' ps1) b (\ps2 -> k (M.delete x ps2))
      Let x e b -> expr ps e $ \ps1 v -> Let x v <$> expr ps1 b k
      App {} ->
        let (h, args) = appSpine tm
            borrows = [x | a <- args, Just x <- [anyBorrowName a]]
         in if null borrows
              then exprs ps (h : args) $ \ps1 vs -> case vs of
                vh : vArgs -> k ps1 (foldl App vh vArgs)
                [] -> error "unreachable"
              else expr ps h $ \ps1 vh ->
                let hasLater = any usesRefs args
                 in (if hasLater
                      then \go -> fresh "a" >>= \fnV -> Let fnV vh <$> go (Var fnV)
                      else \go -> go vh) $ \vh' ->
                  elabArgs ps1 args $ \ps2 vArgs -> do
                    let callTerm = foldl App vh' vArgs
                    r <- fresh "r"
                    xs' <- mapM fresh borrows
                    case (borrows, xs') of
                      ([x1], [x1']) -> LetPair r x1' callTerm <$> k (M.insert x1 x1' ps2) (Var r)
                      _ -> do
                        tup <- fresh "p"
                        LetPair r tup callTerm <$> unpackVars (Var tup) (zip borrows xs') ps2 (\ps3 -> k ps3 (Var r))
      Lam {} -> elabLam
      LLam {} -> elabLam
      Prim op a b -> exprs ps [a, b] $ \ps1 vs -> case vs of
        [va, vb] -> k ps1 (Prim op va vb)
        _ -> error "unreachable"
      Con c tys as -> exprs ps as $ \ps1 vs -> k ps1 (Con c (map elabTy tys) vs)
      ArrayPrim op t as -> exprs ps as $ \ps1 vs -> k ps1 (ArrayPrim op (elabTy t) vs)
      FloatPrim op as -> exprs ps as $ \ps1 vs -> k ps1 (FloatPrim op vs)
      -- Like closures: branches see no outer places.
      Cocase d tys bs -> do
        bs' <- mapM (\(o, b) -> (o,) <$> expr M.empty b (\_ v -> pure v)) bs
        k ps (Cocase d (map elabTy tys) bs')
      Proj e o -> expr ps e $ \ps1 v -> k ps1 (Proj v o)
      Pair a b -> exprs ps [a, b] $ \ps1 vs -> case vs of
        [va, vb] -> k ps1 (Pair va vb)
        _ -> error "unreachable"
      Box e -> expr ps e $ \ps1 v -> k ps1 (Box v)
      Unbox e -> expr ps e $ \ps1 v -> k ps1 (Unbox v)
      Perform op e -> expr ps e $ \ps1 v -> k ps1 (Perform op v)
      LetPair x y e b -> expr ps e $ \ps1 v -> LetPair x y v <$> expr ps1 b k
      If c a b -> expr ps c $ \ps1 vc -> joinIf ps1 vc a b k
      Case e alts -> expr ps e $ \ps1 ve -> joinCase ps1 ve alts k
      -- The handled expression only reads outer places (§3.2), so their names don't change.
      Handle l b cs -> do
        b' <- expr ps b (\_ v -> pure v)
        cs' <- mapM (\(op, x, c) -> (op,x,) <$> expr M.empty c (\_ v -> pure v)) cs
        k ps (Handle l b' cs')
      _ -> k ps (rename ps tm)
  where
    -- Peel consecutive leading lambdas together so multiple reference parameters stay in scope.
    elabLam = do
      let (psL, body) = peelLams tm
          refs = [x | (_, x, t) <- psL, isRef t]
      body' <-
        if null refs
          then expr M.empty body (\_ v -> pure v)
          else expr (M.fromList [(x, x) | x <- refs]) body (\ps1 v -> pure (Pair v (packVars [M.findWithDefault x x ps1 | x <- refs])))
      let wrapped = foldr (\(lin, x, t) acc -> (if lin then LLam else Lam) x (elabTy t) acc) body' psL
      k ps wrapped

    -- Join-point elaboration for If: O(N) size instead of duplicating k into both branches.
    joinIf ps1 vc a b k' =
      let mut = [p | p <- M.keys ps1, p `S.member` (mutatedPlaces a <> mutatedPlaces b)]
       in if null mut
            then do
              a' <- expr ps1 a (\_ v -> pure v)
              b' <- expr ps1 b (\_ v -> pure v)
              r <- fresh "j"
              Let r (If vc a' b') <$> k' ps1 (Var r)
            else do
              let br x = expr ps1 x (\psB v -> pure (Pair v (packVars [M.findWithDefault p p psB | p <- mut])))
              a' <- br a
              b' <- br b
              unpackJoin (If vc a' b') mut ps1 k'

    joinCase ps1 ve alts k' =
      let mutSet = S.unions [mutatedPlaces br S.\\ S.fromList xs | (_, xs, br) <- alts]
          mut = [p | p <- M.keys ps1, p `S.member` mutSet]
       in if null mut
            then do
              alts' <- mapM (\(c, xs, br) -> (c,xs,) <$> expr ps1 br (\_ v -> pure v)) alts
              r <- fresh "j"
              Let r (Case ve alts') <$> k' ps1 (Var r)
            else do
              alts' <- mapM (\(c, xs, br) -> (c,xs,) <$> expr ps1 br (\psB v -> pure (Pair v (packVars [M.findWithDefault p p psB | p <- mut])))) alts
              unpackJoin (Case ve alts') mut ps1 k'

    unpackJoin term mut ps1 k' = do
      r <- fresh "j"
      xs' <- mapM fresh mut
      case (mut, xs') of
        ([p1], [p1']) -> LetPair r p1' term <$> k' (M.insert p1 p1' ps1) (Var r)
        _ -> do
          tup <- fresh "p"
          LetPair r tup term <$> unpackVars (Var tup) (zip mut xs') ps1 (\ps2 -> k' ps2 (Var r))

    -- Elaborate arguments of a borrowing call left to right.
    elabArgs ps0 [] k' = k' ps0 []
    elabArgs ps0 (a : rest) k' = case anyBorrowName a of
      Just x -> elabArgs ps0 rest (\ps1 vs -> k' ps1 (Var (M.findWithDefault x x ps0) : vs))
      Nothing -> expr ps0 a $ \ps1 v ->
        if any (\t -> isJust (anyBorrowName t) || usesRefs t) rest
          then do
            tmp <- fresh "a"
            Let tmp v <$> elabArgs ps1 rest (\ps2 vs -> k' ps2 (Var tmp : vs))
          else elabArgs ps1 rest (\ps2 vs -> k' ps2 (v : vs))

-- | Elaborate terms left to right. A value is let-bound when a later term needs elaboration,
-- so it is evaluated before that term's emitted code (call-by-value order).
exprs :: Places -> [Term] -> (Places -> [Term] -> M Term) -> M Term
exprs ps [] k = k ps []
exprs ps (t : ts) k = expr ps t $ \ps1 v ->
  if any usesRefs ts
    then do
      a <- fresh "a"
      Let a v <$> exprs ps1 ts (\ps2 vs -> k ps2 (Var a : vs))
    else exprs ps1 ts (\ps2 vs -> k ps2 (v : vs))
