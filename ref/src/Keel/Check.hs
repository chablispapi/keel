-- | Algorithmic type checker for Keel Core, stages 1–4 (spec/core.md §1.2–1.3, §2.2–2.4,
-- §3.2, §4.2–4.3). It checks the core; λK₃ programs are first place-checked and elaborated by
-- "Keel.Elab".
--
-- @infer@ implements Γ ⊢ e ⇒ τ ! ε ▷ U: it synthesizes a type, the effect of evaluating the
-- term, and the set U of linear local variables the term uses.
module Keel.Check (ErrKind (..), TypeError (..), Sig, atPos, buildSig, checkProgram, localTypes, localTypesIn, recursiveGroups, typeOfClosed, typeOfClosedIn) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Control.Applicative ((<|>))
import Data.List (isPrefixOf, nub, sort, (\\))
import Data.Map.Strict qualified as M
import Data.Maybe (fromMaybe)
import Data.Set qualified as S
import Keel.Syntax
import Keel.Termination (terminatingGroups)

data ErrKind
  = Mismatch
  | EffectMismatch
  | Unbound
  | Shadowing
  | Duplicate
  | Dropped
  | BranchMismatch
  | LinearCapture
  | LinearField
  | InfiniteSize
  | NonPositive
  | NonExhaustive
  | Unhandled
  | BadDecl
  | RefEscape     -- ^ a reference outside a parameter type or function argument (§3)
  | NotAPlace     -- ^ assigning to or borrowing something that isn't a place
  | NotMutable    -- ^ assigning to or &mut-borrowing a read-only place
  | PlaceCapture  -- ^ a closure or handler reaching a place from outside
  | AliasConflict -- ^ a place mutably borrowed and also used in the same call (§3.2)
  | KindMismatch  -- ^ a linear type given for a Free type variable (§4)
  | HigherRank    -- ^ ∀ anywhere but the top of a def's type
  | PolyRecursion -- ^ a recursive group calling itself at different types (§4.4)
  deriving (Eq, Show)

-- | An error, with the position of the innermost source term around it (when known).
data TypeError = TypeError {errKind :: ErrKind, errMsg :: String, errPos :: Maybe Pos}
  deriving (Eq, Show)

-- | Attach a position to an error that has none yet (the innermost position wins).
atPos :: Pos -> Either TypeError a -> Either TypeError a
atPos p (Left (TypeError k m Nothing)) = Left (TypeError k m (Just p))
atPos _ r = r

type TC = Either TypeError

err :: ErrKind -> String -> TC a
err k msg = Left (TypeError k msg Nothing)

-- | The signature Σ, plus the type and effect variables in scope.
data Sig = Sig
  { sigData :: M.Map String (Bool, [String], [(String, [Ty])]) -- ^ data ↦ (linear?, params, constructors)
  , sigCons :: M.Map String ([Ty], String)                     -- ^ constructor ↦ (field types, data name)
  , sigCodata :: M.Map String ([String], [(String, Ty)])       -- ^ codata ↦ (params, observations)
  , sigDefs :: M.Map String Ty
  , sigEffs :: M.Map String [(String, Ty, Ty)]                 -- ^ handleable effect ↦ operations
  , sigOps :: M.Map String (String, Ty, Ty)                    -- ^ operation ↦ (label, argument, result)
  , sigTv :: M.Map String Kind                                 -- ^ type variables in scope
  , sigEv :: S.Set String                                      -- ^ effect variables in scope
  , sigArity :: M.Map String Int                               -- ^ λ definitions ↦ leading parameters
  , sigGroup :: S.Set String                                   -- ^ references that are Recurse (§5)
  }

-- | Effects @main@ may leave unhandled: the machine provides them (MMIO and Hart only on
-- freestanding targets; elsewhere their unhandled operations panic at run time).
topLevelEffects :: Eff
topLevelEffects = S.fromList [ioE, inputE, mmioE, hartE, sharedE, filesE, netE, threadE, panicE, divergeE, allocE, recurseE]

pureParEffects :: Eff
pureParEffects = S.fromList [allocE, recurseE, panicE, divergeE]

threadAllowedEffects :: Eff
threadAllowedEffects = S.fromList [allocE, recurseE, panicE, divergeE, threadE, ioE, inputE, filesE, netE]

-- | Whether values of a type live in heap blocks that are reference counted (§2.5): data with
-- a constructor that has fields, pairs, closures, codata. A type variable might be one. Data
-- whose constructors have no fields is a shared static block, which dup and drop leave alone.
heapTy :: Sig -> Ty -> Bool
heapTy s t = case t of
  TData d _ | Just (_, _, cs) <- M.lookup d (sigData s) -> any (not . null . snd) cs
  TData d _ -> M.member d (sigCodata s)
  TFun {} -> True
  TLFun {} -> True
  TPair {} -> True
  TBox a -> heapTy s a
  TVar _ -> True
  _ -> False

-- | The leading λs of a definition: a call with that many arguments is one direct call, with no
-- closures in between (as "Keel.Lower" compiles it, which takes at most 7).
arity :: Term -> Int
arity = min 7 . go
  where
    go tm = case tm of
      At _ e -> go e
      Lam _ _ b -> 1 + go b
      LLam _ _ b -> 1 + go b
      _ -> 0

-- | §1.2 and §4.2: a data type is linear if declared so or if any type argument is linear;
-- codata is always Free; a type variable has its declared kind.
kindOf :: Sig -> Ty -> Kind
kindOf s t = case t of
  TLFun {} -> Lin
  TBox a -> kindOf s a
  TPair a b | Lin `elem` [kindOf s a, kindOf s b] -> Lin
  TVar a -> M.findWithDefault Lin a (sigTv s)
  TData d as
    | Just (lin, _, _) <- M.lookup d (sigData s), lin || any ((== Lin) . kindOf s) as -> Lin
  _ -> Free

-- | Subtyping (§2.3): fewer effects is better, and a free function is also a linear one.
-- Type arguments of data and codata are invariant.
sub :: Ty -> Ty -> Bool
sub a b = case (a, b) of
  (TFun p e r, TFun p' e' r') -> fn p e r p' e' r'
  (TFun p e r, TLFun p' e' r') -> fn p e r p' e' r'
  (TLFun p e r, TLFun p' e' r') -> fn p e r p' e' r'
  (TBox x, TBox y) -> sub x y
  (TPair x y, TPair x' y') -> sub x x' && sub y y'
  _ -> a == b
  where
    fn p e r p' e' r' = sub p' p && e `S.isSubsetOf` e' && sub r r'

eraseEff :: Ty -> Ty
eraseEff t = case t of
  TFun p _ r -> TFun (eraseEff p) S.empty (eraseEff r)
  TLFun p _ r -> TLFun (eraseEff p) S.empty (eraseEff r)
  TBox a -> TBox (eraseEff a)
  TPair a b -> TPair (eraseEff a) (eraseEff b)
  TData d as -> TData d (map eraseEff as)
  _ -> t

-- | Report @got@ not fitting @expected@, separating effect-only differences.
mismatch :: Ty -> Ty -> TC a
mismatch expected got
  | sub (eraseEff got) (eraseEff expected) = err EffectMismatch msg
  | otherwise = err Mismatch msg
  where
    msg = "expected " ++ prettyTy expected ++ ", got " ++ prettyTy got

type Ctx = M.Map String Ty

type Usage = S.Set String

-- | Check a whole program; returns the type and effect of @main@.
checkProgram :: Program -> TC (Ty, Eff)
checkProgram (Program decls main) = do
  sig <- buildSig decls
  -- §2.4: a group that recurses only on smaller arguments terminates: no Diverge.
  let raw = recursiveGroups decls
      groups = terminatingGroups decls raw
  forM_ [(f, t, e) | Def f t e <- decls] $ \(f, t, e) -> do
    let (vs, es, body) = case t of
          TForall vs' es' b -> (vs', es', b)
          _ -> ([], [], t)
        grp = M.findWithDefault S.empty f raw
        -- §5: a reference to the group is Recurse, unless all of them are self tail calls.
        sig' = sig {sigTv = M.fromList vs, sigEv = S.fromList es, sigGroup = if selfTailOnly f grp e then S.empty else grp}
    wfTy sig' body
    -- Errors about the definition as a whole point at its body.
    atPos' e $ do
      (t', eff0, _) <- infer sig' (M.findWithDefault S.empty f groups) M.empty e
      -- A definition's own value is built once, before main: its Alloc is no one's effect.
      let eff = S.delete allocE eff0
      unless (S.null eff) $ err Unhandled ("def " ++ f ++ " has effects " ++ prettyEff eff)
      when (not (sub t' body) && sub (eraseAlloc t') (eraseAlloc body)) $
        allocError sig' f e body
      when (not (sub t' body) && sub (eraseRecurse (eraseAlloc t')) (eraseRecurse (eraseAlloc body))) $
        err EffectMismatch $ case S.toList (sigGroup sig') of
          g : _ -> "def " ++ f ++ " is !Recurse, but it refers to " ++ g ++ ", in its own recursive group, other than as a self tail call"
          [] -> "def " ++ f ++ " is !Recurse, but it calls a function that may recurse"
      unless (sub t' body) $ case mismatch body t' of
        Left (TypeError k msg p) -> Left (TypeError k ("def " ++ f ++ ": " ++ msg) p)
        r -> r
  (t, eff, _) <- infer sig S.empty M.empty main
  let extra = eff S.\\ topLevelEffects
  unless (S.null extra) $ err Unhandled ("main performs " ++ prettyEff extra)
  -- The trap handler: the RISC-V runtime calls it with mcause for each interrupt, between any
  -- two instructions, so it may not allocate. It runs inside main (main must turn interrupts
  -- on), so main's effects include its own.
  forM_ [(ty, body) | Def f ty body <- decls, f == interruptDef] $ \(ty, body) -> atPos' body $ case ty of
    TFun (TInt it) e TUnit | it == usize, allocE `S.notMember` e, recurseE `S.notMember` e -> do
      let missing = e S.\\ eff
      unless (S.null missing) $
        err Unhandled ("def " ++ interruptDef ++ " has effects " ++ prettyEff missing ++ " that main doesn't: an interrupt runs inside main, so main must have them too")
    _ -> err Mismatch ("def " ++ interruptDef ++ " is the interrupt handler: its type must be usize ->{…, !Alloc, !Recurse} Unit; it is " ++ prettyTy ty)
  -- A task runs inside main too (Keel.Infer.taskPass checked its type).
  forM_ [(t, ty) | Def f ty _ <- decls, Just (_, _, t) <- [taskOf f]] $ \(t, ty) -> case ty of
    TFun _ e _ | missing <- e S.\\ eff, not (S.null missing) ->
      err Unhandled ("task " ++ t ++ " has effects " ++ prettyEff missing ++ " that main doesn't: a task runs inside main, so main must have them too")
    _ -> pure ()
  pure (t, eff)

-- | The type of a closed term (no free locals) in a program's signature; used by the optimizer
-- to give lifted λs their declared types.
typeOfClosed :: [Decl] -> Term -> TC Ty
typeOfClosed decls tm = buildSig decls >>= (`typeOfClosedIn` tm)

-- | The same with the signature built once (it costs a pass over every declaration).
typeOfClosedIn :: Sig -> Term -> TC Ty
typeOfClosedIn sig tm = do
  (t, _, _) <- infer sig S.empty M.empty tm
  pure t

-- | The type of every local binder in a checked term (binders are unique), so the optimizer
-- can give a lifted λ parameters for the locals it captures.
localTypes :: [Decl] -> Term -> M.Map String Ty
localTypes decls tm = either (const M.empty) (`localTypesIn` tm) (buildSig decls)

localTypesIn :: Sig -> Term -> M.Map String Ty
localTypesIn s0 = go s0 M.empty
  where
    go s ctx e = case e of
      Lam x t b -> under [(x, t)] b
      LLam x t b -> under [(x, t)] b
      Let x a b -> go s ctx a <> either (const M.empty) (\t -> under [(x, t)] b) (ty a)
      LetPair x y a b -> go s ctx a <> case ty a of
        Right (TPair ta tb) -> under [(x, ta), (y, tb)] b
        _ -> M.empty
      Case a alts -> go s ctx a <> case ty a of
        Right (TData d tys) | Just (_, ps, cs) <- M.lookup d (sigData s) ->
          let inst = substTy (M.fromList (zip ps tys)) M.empty
           in M.unions [under (zip xs (map inst (fromMaybe [] (lookup c cs)))) b | (c, xs, b) <- alts]
        _ -> M.empty
      Handle l b cs -> go s ctx b <> M.unions [under [(x, a) | (op', a, _) <- M.findWithDefault [] l (sigEffs s), op' == op] b' | (op, x, b') <- cs]
      _ -> M.unions (map (go s ctx) (children e))
      where
        ty a = (\(t, _, _) -> t) <$> infer s S.empty ctx a
        under xts b = M.fromList xts <> go s (M.union (M.fromList xts) ctx) b

-- | A definition whose type says @!Alloc@ but whose body allocates: point at the first place
-- that does (in evaluation order), or at an arrow that can't be @!Alloc@.
allocError :: Sig -> String -> Term -> Ty -> TC a
allocError s f e declared
  | (_ : _) <- [() | (i, row) <- zip [1 ..] (rows declared), i < n, allocE `S.notMember` row] =
      err EffectMismatch ("def " ++ f ++ ": only its last parameter's arrow can be !Alloc, since giving it fewer arguments builds a closure; write " ++ prettyTy (allowEarly declared))
  | otherwise = case culprit Nothing (bodyOf n e) of
      Just (p, why) -> maybe id atPos p (err EffectMismatch ("def " ++ f ++ " is !Alloc, but " ++ why))
      Nothing -> err EffectMismatch ("def " ++ f ++ " is !Alloc, but its body allocates")
  where
    n = arity e
    tys = localTypesIn s e
    rows t = case t of
      TFun _ r b -> r : rows b
      TLFun _ r b -> r : rows b
      _ -> []
    allowEarly = go 1
      where
        go i t = case t of
          TFun a r b -> TFun a (if i < n then S.insert allocE r else r) (go (i + 1 :: Int) b)
          TLFun a r b -> TLFun a (if i < n then S.insert allocE r else r) (go (i + 1) b)
          _ -> t
    bodyOf k tm = case tm of
      At _ b -> bodyOf k b
      Lam _ _ b | k > 0 -> bodyOf (k - 1) b
      LLam _ _ b | k > 0 -> bodyOf (k - 1) b
      _ -> tm
    typeOf tm = either (const Nothing) (\(t, _, _) -> Just t) (infer s S.empty tys tm)
    heap tm = maybe True (heapTy s) (typeOf tm)
    first p = foldr (\tm r -> culprit p tm <|> r) Nothing
    culprit p tm = case tm of
      At q b -> culprit (Just q) b
      Var x | M.member x tys, heap tm -> Just (p, "it uses " ++ x ++ ", which holds a heap block (" ++ maybe "?" prettyTy (typeOf tm) ++ ")")
      Var x | heap tm -> Just (p, "it uses " ++ x ++ " as a value, a closure")
      TyApp x _ _ -> Just (p, "it uses " ++ x ++ " as a value, a closure")
      Lam {} -> Just (p, "it builds a closure")
      LLam {} -> Just (p, "it builds a closure")
      Pair {} -> Just (p, "it builds a pair")
      Con c _ (_ : _) -> Just (p, "it builds " ++ c ++ "(…), a heap block")
      Cocase d _ _ -> Just (p, "it builds a " ++ d ++ " value, a heap block")
      ArrayPrim APar _ _ -> Just (p, "it uses par")
      ArrayPrim AParMap _ _ -> Just (p, "it uses parMap")
      ArrayPrim op _ _ | op `elem` [AThreadSpawn, AThreadJoin, AChanNew, AChanSend, AChanClose, AChanRecv] -> Just (p, "it uses threads or channels")
      ArrayPrim {} -> Just (p, "it uses an array")
      ArrayLit {} -> Just (p, "it uses an array")
      App {} -> first p (args ++ [h | not (knownHead h)]) <|> call
        where
          (h, args) = spine tm
          call
            | knownHead h, length args < arityOf h' = Just (p, "it gives " ++ name h' ++ " fewer arguments than its " ++ show (arityOf h') ++ " parameters, which builds a closure")
            | knownHead h, Just t <- typeOf (unAt h) = case h' of
                _ | any (allocE `S.member`) (drop (arityOf h' - 1) (take (length args) (rows t))) ->
                      Just (p, "it calls " ++ name h' ++ ", which may allocate (its type has no !Alloc)")
                _ -> result
            | otherwise = case typeOf (unAt h) of
                Just t | any (allocE `S.member`) (take 1 (rows t)) -> Just (p, "it calls a function that may allocate")
                _ -> result
            where
              h' = unAt h
          result = if heap tm then Just (p, "its call returns a heap value (" ++ maybe "?" prettyTy (typeOf tm) ++ ")") else Nothing
      Perform op (Pair a b) | op `elem` registerPairOps -> first p [a, b]
      Perform op _ | heap tm -> Just (p, op ++ " returns a heap value")
      Handle {} -> Just (p, "it installs a handler, a heap block")
      _ -> first p (children tm)
    unAt (At _ b) = unAt b
    unAt b = b
    knownHead h = case unAt h of
      Var g -> not (M.member g tys) && M.member g (sigArity s)
      TyApp g _ _ -> M.member g (sigArity s)
      _ -> False
    arityOf h = case h of
      Var g -> M.findWithDefault 1 g (sigArity s)
      TyApp g _ _ -> M.findWithDefault 1 g (sigArity s)
      _ -> 1
    name h = case h of
      Var g -> g
      TyApp g _ _ -> g
      _ -> "a function"
    spine tm = case tm of
      App g a -> let (h, as) = spine g in (h, as ++ [a])
      At _ b -> spine b
      _ -> (tm, [])

-- | A type with Alloc removed from every row.
eraseAlloc :: Ty -> Ty
eraseAlloc t = case t of
  TFun p e r -> TFun (eraseAlloc p) (S.delete allocE e) (eraseAlloc r)
  TLFun p e r -> TLFun (eraseAlloc p) (S.delete allocE e) (eraseAlloc r)
  TBox a -> TBox (eraseAlloc a)
  TPair a b -> TPair (eraseAlloc a) (eraseAlloc b)
  TData d as -> TData d (map eraseAlloc as)
  _ -> t

eraseRecurse :: Ty -> Ty
eraseRecurse t = case t of
  TFun p e r -> TFun (eraseRecurse p) (S.delete recurseE e) (eraseRecurse r)
  TLFun p e r -> TLFun (eraseRecurse p) (S.delete recurseE e) (eraseRecurse r)
  _ -> t

-- | §5: the only references to f's recursive group in its body are calls of f itself with all
-- its parameters, in tail position. The back ends compile those as jumps, so they use no stack.
selfTailOnly :: String -> S.Set String -> Term -> Bool
selfTailOnly f grp e0 = top e0
  where
    n = arity e0
    top tm = case tm of
      At _ x -> top x
      Lam _ _ b -> top b
      LLam _ _ b -> top b
      _ -> tailOk tm
    tailOk tm = case tm of
      At _ x -> tailOk x
      If c a b -> clean c && tailOk a && tailOk b
      Case x alts -> clean x && all (\(_, _, b) -> tailOk b) alts
      Let _ a b -> clean a && tailOk b
      LetPair _ _ a b -> clean a && tailOk b
      Seq a b -> clean a && tailOk b
      _ | (Var g, args) <- spine tm, g == f, length args == n -> all clean args
      _ -> clean tm
    clean tm = S.null (globalsIn grp tm `S.intersection` grp)
    spine tm = case tm of
      App a b -> let (h, as) = spine a in (h, as ++ [b])
      At _ x -> spine x
      _ -> (tm, [])

-- | Attach the position of a term's outermost source location, if it has one.
atPos' :: Term -> TC a -> TC a
atPos' (At p _) = atPos p
atPos' _ = id

-- | For each definition, its recursive group: the definitions it reaches that reach it back.
recursiveGroups :: [Decl] -> M.Map String (S.Set String)
recursiveGroups decls = M.fromList [(f, S.filter (\g -> f `S.member` (reach M.! g)) (reach M.! f)) | f <- names]
  where
    names = [f | Def f _ _ <- decls]
    defs = S.fromList names
    refs = M.fromList [(f, globalsIn defs e) | Def f _ e <- decls]
    reach = M.fromList [(f, reachable refs f) | f <- names]

-- | Global names referenced by a term. Locals never share names with globals (no shadowing).
globalsIn :: S.Set String -> Term -> S.Set String
globalsIn defs = go
  where
    go (Var x) = if x `S.member` defs then S.singleton x else S.empty
    go (TyApp f _ _) = S.singleton f
    go tm = foldMap go (children tm)

-- | Names reachable in one or more steps.
reachable :: M.Map String (S.Set String) -> String -> S.Set String
reachable refs f0 = go S.empty (next f0)
  where
    next f = S.toList (M.findWithDefault S.empty f refs)
    go seen [] = seen
    go seen (f : fs)
      | f `S.member` seen = go seen fs
      | otherwise = go (S.insert f seen) (next f ++ fs)

buildSig :: [Decl] -> TC Sig
buildSig userDecls = do
  let decls = builtinDataDecls ++ userDecls
      datas = [(d, (lin, ps, cs)) | Data lin d ps cs <- decls]
      codatas = [(d, (ps, os)) | Codata d ps os <- decls]
      cons = [(c, (fs, d)) | (d, (_, _, cs)) <- datas, (c, fs) <- cs]
      defs = [(f, t) | Def f t _ <- decls]
      effs = builtinEffects ++ [(l, os) | Effect l os <- decls]
      ops = [(op, (l, a, r)) | (l, os) <- effs, (op, a, r) <- os]
      labels = map fst effs ++ [threadE, panicE, divergeE, allocE, recurseE]
      names xs = map fst xs
      unique what ns = when (length ns /= S.size (S.fromList ns)) $ err BadDecl ("duplicate " ++ what ++ " name")
  unique "type" (names datas ++ names codatas)
  unique "constructor" (names cons)
  unique "def" (names defs)
  unique "effect" labels
  unique "operation" (names ops)
  forM_ codatas $ \(_, (_, os)) -> unique "observation" (names os)
  forM_ (map snd datas) $ \(_, ps, _) -> unique "type parameter" ps
  forM_ (map snd codatas) $ \(ps, _) -> unique "type parameter" ps
  let sig = Sig (M.fromList datas) (M.fromList cons) (M.fromList codatas) (M.fromList defs) (M.fromList effs) (M.fromList ops) M.empty S.empty (M.fromList [(f, arity e) | Def f _ e <- decls, arity e > 0]) S.empty
      -- Parameters count as Free inside their declaration: an argument's linearity
      -- propagates to the whole type instead (kindOf).
      inDecl ps = sig {sigTv = M.fromList [(p, Free) | p <- ps]}
  forM_ ops $ \(_, (_, a, r)) -> wfTy sig a >> wfTy sig r
  forM_ datas $ \(d, (lin, ps, cs)) -> forM_ cs $ \(c, fs) -> forM_ fs $ \f -> do
    wfTy (inDecl ps) f
    when (not lin && kindOf (inDecl ps) f == Lin) $
      err LinearField (d ++ "." ++ c ++ " has a linear field but " ++ d ++ " is not linear")
  forM_ codatas $ \(_, (ps, os)) -> forM_ os $ \(_, t) -> wfTy (inDecl ps) t
  let vm = variances sig
  forM_ (names datas) $ \d ->
    when (d `S.member` reachUnboxed sig d) $ err InfiniteSize (d ++ " contains itself without Box")
  forM_ (names datas ++ names codatas) $ \d ->
    when (occursNegatively sig vm d) $ err NonPositive (d ++ " occurs to the left of an arrow in its own definition")
  let refs = effectRefs sig
  forM_ (names effs) $ \l ->
    when (('!' : l) `S.member` reachable refs ('!' : l)) $ err NonPositive (l ++ "'s operations pass a function that may perform " ++ l)
  pure sig

-- | Field types of a data type, or observation types of a codata type, mentioning its parameters.
fieldsOf :: Sig -> String -> [Ty]
fieldsOf s d = case (M.lookup d (sigData s), M.lookup d (sigCodata s)) of
  (Just (_, _, cs), _) -> concatMap snd cs
  (_, Just (_, os)) -> map snd os
  _ -> []

paramsOf :: Sig -> String -> [String]
paramsOf s d = case (M.lookup d (sigData s), M.lookup d (sigCodata s)) of
  (Just (_, ps, _), _) -> ps
  (_, Just (ps, _)) -> ps
  _ -> []

-- | Data types stored inline (not behind Box, a function or codata) in a type. Type arguments
-- count as inline: conservative, since a parameter may be stored unboxed.
unboxedData :: Sig -> Ty -> [String]
unboxedData s t = case t of
  TData d as | M.member d (sigData s) -> d : concatMap (unboxedData s) as
  TPair a b -> unboxedData s a ++ unboxedData s b
  _ -> []

-- | Data types reachable from @d@ through unboxed fields (well-formedness rule 2).
reachUnboxed :: Sig -> String -> S.Set String
reachUnboxed s d0 = go S.empty (direct d0)
  where
    direct d = concatMap (unboxedData s) (fieldsOf s d)
    go seen [] = seen
    go seen (d : ds)
      | d `S.member` seen = go seen ds
      | otherwise = go (S.insert d seen) (direct d ++ ds)

-- | For every data and codata type, the polarities (True = positive) at which each of its
-- parameters occurs, as a least fixpoint over all declarations (§4.3).
variances :: Sig -> M.Map String [S.Set Bool]
variances s = fixp (M.fromList [(d, map (const S.empty) (paramsOf s d)) | d <- types])
  where
    types = M.keys (sigData s) ++ M.keys (sigCodata s)
    fixp vm = let vm' = step vm in if vm' == vm then vm else fixp vm'
    step vm =
      M.fromList
        [ (d, [S.fromList [pol | (p', pol) <- concatMap (occ vm True) (fieldsOf s d), p' == p] | p <- paramsOf s d])
        | d <- types
        ]
    occ vm pos t = case t of
      TVar a -> [(a, pos)]
      TFun a _ b -> occ vm (not pos) a ++ occ vm pos b
      TLFun a _ b -> occ vm (not pos) a ++ occ vm pos b
      TBox a -> occ vm pos a
      TPair a b -> occ vm pos a ++ occ vm pos b
      TData d as -> concat [occ vm (if q then pos else not pos) a | (a, qs) <- zip as (M.findWithDefault [] d vm), q <- S.toList qs]
      _ -> []

-- | Strict positivity (well-formedness rule 4): @d@ never appears left of an arrow in its own
-- definition, also through the parameters of other types.
occursNegatively :: Sig -> M.Map String [S.Set Bool] -> String -> Bool
occursNegatively s vm d = any (neg True) (fieldsOf s d)
  where
    neg pos t = case t of
      TFun a _ b -> neg (not pos) a || neg pos b
      TLFun a _ b -> neg (not pos) a || neg pos b
      TBox a -> neg pos a
      TPair a b -> neg pos a || neg pos b
      TData d' as ->
        (d' == d && not pos)
          || or [neg (if q then pos else not pos) a | (a, qs) <- zip as (M.findWithDefault [] d' vm), q <- S.toList qs]
      _ -> False

-- | What each effect's operations and each type's fields mention: types by name, effects as
-- @!l@. An effect that reaches itself could loop with no recursive definition, by handing a
-- function that performs it back to itself (well-formedness rule 5, §2.4).
effectRefs :: Sig -> M.Map String (S.Set String)
effectRefs s =
  M.fromList $
    [('!' : l, S.fromList (concat [mentions a ++ mentions r | (_, a, r) <- os])) | (l, os) <- M.toList (sigEffs s)]
      ++ [(d, S.fromList (concatMap mentions (fieldsOf s d))) | d <- M.keys (sigData s) ++ M.keys (sigCodata s)]
  where
    mentions t = case t of
      TFun a e b -> map ('!' :) (S.toList e) ++ mentions a ++ mentions b
      TLFun a e b -> map ('!' :) (S.toList e) ++ mentions a ++ mentions b
      TBox a -> mentions a
      TPair a b -> mentions a ++ mentions b
      TData d as -> d : concatMap mentions as
      _ -> []

wfTy :: Sig -> Ty -> TC ()
wfTy s t = case t of
  TFun a e b -> wfEff s e >> wfTy s a >> wfTy s b
  TLFun a e b -> wfEff s e >> wfTy s a >> wfTy s b
  TBox a -> wfTy s a
  TPair a b -> wfTy s a >> wfTy s b
  TVar a -> unless (M.member a (sigTv s)) $ err Unbound ("type variable " ++ a)
  TData d as -> do
    unless (M.member d (sigData s) || M.member d (sigCodata s)) $ err Unbound ("type " ++ d)
    when (length as /= length (paramsOf s d)) $ err Mismatch (d ++ ": wrong number of type arguments")
    mapM_ (wfTy s) as
  TForall {} -> err HigherRank ("∀ is only allowed at the top of a definition's type: " ++ prettyTy t)
  TRef _ -> err RefEscape "reference type in core (elaborate first)"
  TMut _ -> err RefEscape "reference type in core (elaborate first)"
  _ -> pure ()

wfEff :: Sig -> Eff -> TC ()
wfEff s e = forM_ e $ \l ->
  unless (M.member l (sigEffs s) || l `elem` [threadE, panicE, divergeE, allocE, recurseE] || l `S.member` sigEv s) $
    err Unbound ("effect " ++ l)

-- | @rec@ is the recursive group of the definition being checked: referencing one of its
-- members has the effect Diverge (§2.4).
infer :: Sig -> S.Set String -> Ctx -> Term -> TC (Ty, Eff, Usage)
infer s rec ctx tm = case tm of
  At p e -> atPos p (infer s rec ctx e)
  Var x -> case M.lookup x ctx of
    Just t -> pure (t, alloc t, if kindOf s t == Lin then S.singleton x else S.empty)
    Nothing -> case M.lookup x (sigDefs s) of
      Just TForall {} -> err Mismatch (x ++ " is polymorphic: apply it to types, " ++ x ++ "[…]")
      Just t -> pure (t, divergeIf x <> recurseIf x <> alloc t, S.empty)
      Nothing -> err Unbound x
  TyApp f tys effs -> do
    (vs, es, body) <- case M.lookup f (sigDefs s) of
      Just (TForall vs es body) -> pure (vs, es, body)
      Just _ -> err Mismatch (f ++ " is not polymorphic")
      Nothing -> err Unbound f
    when (length tys /= length vs || length effs /= length es) $
      err Mismatch (f ++ ": wrong number of type or effect arguments")
    forM_ (zip vs tys) $ \((v, k), ty) -> do
      wfTy s ty
      when (k == Free && kindOf s ty == Lin) $
        err KindMismatch (f ++ ": " ++ v ++ " must be Free, got linear " ++ prettyTy ty)
    mapM_ (wfEff s) effs
    let t = substTy (M.fromList (zip (map fst vs) tys)) (M.fromList (zip es effs)) body
    pure (t, divergeIf f <> recurseIf f <> alloc t, S.empty)
  UnitLit -> pure (TUnit, S.empty, S.empty)
  IntLit it n -> do
    let (lo, hi) = intRange it
    unless (n >= lo && n <= hi) $ err Mismatch (show n ++ " does not fit " ++ prettyTy (TInt it))
    pure (TInt it, S.empty, S.empty)
  BoolLit _ -> pure (TBool, S.empty, S.empty)
  FloatLit _ _ -> pure (TFloat, S.empty, S.empty)
  FloatPrim op args -> do
    let (tys, r) = floatOpType op
    when (length tys /= length args) $ err Mismatch "float operation: wrong number of arguments"
    rs <- case (op, args) of
      (FOfInt, [e]) -> do
        (te, ee, ue) <- infer s rec ctx e
        case te of
          TInt _ -> pure [(ee, ue)]
          _ -> err Mismatch ("conversion of non-integer " ++ prettyTy te)
      _ -> mapM (uncurry expect) (zip tys args)
    u <- foldM join2 S.empty (map snd rs)
    pure (r, S.unions (map fst rs), u)
  Prim op a b -> do
    (ta, ea, ua) <- infer s rec ctx a
    case ta of
      TInt _ -> pure ()
      TFloat -> pure ()
      TBool | op == Eq -> pure () -- Bool has == (and so !=), nothing else
      _ -> err Mismatch ("arithmetic on " ++ prettyTy ta)
    -- f64 has + - * / (IEEE: inf and NaN, never a panic), == and <.
    when (ta == TFloat) $ case op of
      Arith Checked aop | aop /= Rem -> pure ()
      Eq -> pure ()
      Lt -> pure ()
      _ -> err Mismatch "f64 has only + - * / and comparisons (no %, +% +| +? or bit operations)"
    let float = ta == TFloat
    (eb, ub) <- expect ta b
    u <- join2 ua ub
    case op of
      Arith ov aop | aop `elem` [Div, Rem], ov /= Checked -> err Mismatch "division has only the checked forms / and %"
      _ -> pure ()
    let (t, extra) = case op of
          Eq -> (TBool, S.empty)
          Lt -> (TBool, S.empty)
          Arith Checked _ | float -> (ta, S.empty)
          Arith Checked _ -> (ta, S.singleton panicE)
          Arith _ aop | aop `elem` [Div, Rem] -> (ta, S.singleton panicE) -- rejected above
          Arith Optional _ -> (TData "Option" [ta], S.empty)
          Arith _ _ -> (ta, S.empty)
          Bits _ -> (ta, S.empty)
    pure (t, S.unions [ea, eb, extra], u)
  ArrayPrim AArena _ [f] -> infer s rec ctx (App f UnitLit)
  ArrayPrim APar _ [f, g] -> do
    (ta, ef, uf) <- infer s rec ctx (App f UnitLit)
    (tb, eg, ug) <- infer s rec ctx (App g UnitLit)
    let bad = (ef <> eg) S.\\ pureParEffects
    unless (S.null bad) $
      err EffectMismatch ("par: branch performs " ++ unwords (S.toList bad) ++ "; only pure effects (Alloc, Panic, Diverge) are allowed")
    u <- join2 uf ug
    pure (TPair ta tb, S.unions [S.singleton allocE, ef, eg], u)
  ArrayPrim AParMap (TPair a b) [f, xs] -> do
    wfTy s a
    wfTy s b
    when (kindOf s a == Lin) $ err KindMismatch ("parMap elements must be Free, got linear " ++ prettyTy a)
    when (kindOf s b == Lin) $ err KindMismatch ("parMap elements must be Free, got linear " ++ prettyTy b)
    (tf, ef, uf) <- infer s rec ctx f
    (exs, uxs) <- expect (TData "Array" [a]) xs
    latent <- case tf of
      TFun p e r -> do
        when (p /= a) $ err Mismatch ("parMap: expected function taking " ++ prettyTy a ++ ", got " ++ prettyTy p)
        when (r /= b) $ err Mismatch ("parMap: expected function returning " ++ prettyTy b ++ ", got " ++ prettyTy r)
        pure e
      TLFun {} -> err KindMismatch "parMap: function must be Free (not linear -o)"
      _ -> err Mismatch ("parMap: expected a function, got " ++ prettyTy tf)
    let bad = latent S.\\ pureParEffects
    unless (S.null bad) $
      err EffectMismatch ("parMap: function performs " ++ unwords (S.toList bad) ++ "; only pure effects (Alloc, Panic, Diverge) are allowed")
    u <- join2 uf uxs
    pure (TData "Array" [b], S.unions [S.singleton allocE, ef, exs, latent], u)
  ArrayPrim AThreadSpawn _ [f] -> do
    (ta, ef, uf) <- infer s rec ctx (App f UnitLit)
    let bad = ef S.\\ threadAllowedEffects
    unless (S.null bad) $
      err EffectMismatch ("threadSpawn: spawned thread performs " ++ unwords (S.toList bad) ++ "; user effects and Shared/MMIO/Hart are not allowed across threads")
    pure (TData "Task" [ta], S.unions [S.singleton allocE, S.singleton threadE, ef], uf)
  ArrayPrim op a args | op `elem` [AThreadJoin, AChanNew, AChanSend, AChanClose, AChanRecv] -> do
    wfTy s a
    let (tys, r, eff) = arrayOpType op a
    when (length tys /= length args) $ err Mismatch "thread/channel operation: wrong number of arguments"
    rs <- mapM (uncurry expect) (zip tys args)
    u <- foldM join2 S.empty (map snd rs)
    pure (r, S.unions (S.singleton allocE : eff : map fst rs), u)
  ArrayPrim op a args -> do
    wfTy s a
    when (kindOf s a == Lin) $ err KindMismatch ("array elements must be Free, got linear " ++ prettyTy a)
    let (tys, r, eff) = arrayOpType op a
    when (length tys /= length args) $ err Mismatch "array operation: wrong number of arguments"
    rs <- mapM (uncurry expect) (zip tys args)
    u <- foldM join2 S.empty (map snd rs)
    pure (r, S.unions (S.singleton allocE : eff : map fst rs), u)
  ArrayLit a args -> do
    wfTy s a
    when (kindOf s a == Lin) $ err KindMismatch ("array elements must be Free, got linear " ++ prettyTy a)
    rs <- mapM (expect a) args
    u <- foldM join2 S.empty (map snd rs)
    pure (TData "Array" [a], S.unions (S.singleton allocE : map fst rs), u)
  Convert to e -> do
    (te, ee, ue) <- infer s rec ctx e
    case te of
      TInt _ -> pure (TInt to, ee, ue)
      _ -> err Mismatch ("conversion of non-integer " ++ prettyTy te)
  If c a b -> do
    (ec, uc) <- expect TBool c
    (ta, ea, ua) <- infer s rec ctx a
    (eb, ub) <- expect ta b
    unless (ua == ub) $ err BranchMismatch (branches ua ub)
    (ta,S.unions [ec, ea, eb],) <$> join2 uc ua
  Lam x t body -> do
    wfTy s t
    (tb, eb, u) <- bind [(x, t)] body
    unless (S.null u) $ err LinearCapture ("free λ" ++ x ++ " captures " ++ show (S.toList u))
    pure (TFun t (eb <> alloc t) tb, S.singleton allocE, u)
  LLam x t body -> do
    wfTy s t
    (tb, eb, u) <- bind [(x, t)] body
    pure (TLFun t (eb <> alloc t) tb, S.singleton allocE, u)
  -- A definition given all its leading parameters is one direct call: the closures in between
  -- are never built, so only the arrows from the last of them on count (and the head, a
  -- static block, is not reference counted).
  App _ _
    | (h, args) <- spine tm
    , Just n <- known h
    , length args >= n -> do
        (th, eh, _) <- infer s rec ctx h
        let step (t, effs, us, i) a = do
              (p, latent, r) <- case t of
                TFun p e r -> pure (p, e, r)
                TLFun p e r -> pure (p, e, r)
                _ -> err Mismatch ("applying a non-function of type " ++ prettyTy t)
              (ea, ua) <- expect p a
              u <- join2 us ua
              pure (r, S.unions [effs, ea, if i >= n then latent else S.empty], u, i + 1)
        (r, effs, u, _) <- foldM step (th, S.delete allocE eh, S.empty, 1 :: Int) args
        pure (r, effs <> alloc r, u)
  App f a -> do
    (tf, ef, uf) <- infer s rec ctx f
    (p, latent, r) <- case tf of
      TFun p e r -> pure (p, e, r)
      TLFun p e r -> pure (p, e, r)
      _ -> err Mismatch ("applying a non-function of type " ++ prettyTy tf)
    (ea, ua) <- expect p a
    (r,S.unions [ef, ea, latent, alloc r],) <$> join2 uf ua
  Let x e body -> do
    (te, ee, ue) <- infer s rec ctx e
    (tb, eb, ub) <- bind [(x, te)] body
    (tb,ee <> eb,) <$> join2 ue ub
  Con c tys args -> do
    (fields, d) <- maybe (err Unbound ("constructor " ++ c)) pure (M.lookup c (sigCons s))
    let ps = paramsOf s d
    when (length tys /= length ps) $ err Mismatch (c ++ ": wrong number of type arguments")
    mapM_ (wfTy s) tys
    when (length fields /= length args) $ err Mismatch (c ++ ": wrong number of fields")
    let inst = substTy (M.fromList (zip ps tys)) M.empty
    rs <- mapM (uncurry expect) (zip (map inst fields) args)
    u <- foldM join2 S.empty (map snd rs)
    pure (TData d tys, S.unions ((if null args then S.empty else S.singleton allocE) : map fst rs), u)
  Case e alts -> do
    (te, ee, ue) <- infer s rec ctx e
    (ctors, inst) <- case te of
      TData d tys | Just (_, ps, cs) <- M.lookup d (sigData s) ->
        pure (cs, substTy (M.fromList (zip ps tys)) M.empty)
      _ -> err Mismatch ("case on non-data type " ++ prettyTy te)
    -- Each constructor exactly once, or some of them and then a default _ (with no fields)
    -- for the others.
    let listed = [c | (c, _, _) <- alts, c /= "_"]
        defaults = [xs | (c, xs, _) <- alts, c == "_"]
        exact = sort listed == sort (map fst ctors)
        covered = length (nub listed) == length listed && all (`elem` map fst ctors) listed && length listed < length ctors
    case defaults of
      [] | not exact, letPattern e, c : _ <- map fst ctors \\ listed ->
        err NonExhaustive ("this let pattern doesn't cover " ++ c ++ "; use case")
      [] -> unless exact $ err NonExhaustive ("case must match each of " ++ show (map fst ctors) ++ " exactly once")
      [[]] | covered, [c | (c, _, _) <- alts] == listed ++ ["_"] -> pure ()
      _ -> err NonExhaustive ("case must match some of " ++ show (map fst ctors) ++ " once each, then one default _ for the rest")
    -- The default binds nothing, so every constructor it covers must have only free fields.
    unless (null defaults) $
      forM_ [(c, t) | (c, fs) <- ctors, c `notElem` listed, t <- map inst fs, kindOf s t == Lin] $ \(c, t) ->
        err Dropped ("_ drops " ++ c ++ "'s linear field of type " ++ prettyTy t ++ "; list " ++ c ++ " to use it")
    rs <-forM alts $ \(c, xs, body) -> do
      let fields = fromMaybe [] (lookup c ctors) -- present: checked against ctors above
      when (length xs /= length fields) $ err Mismatch (c ++ ": wrong number of pattern variables")
      bind (zip xs (map inst fields)) body
    case rs of
      [] -> err NonExhaustive "empty case"
      (t, _, u) : rest -> do
        forM_ rest $ \(t', _, u') -> do
          unless (t' == t) $ err Mismatch ("case branches have types " ++ prettyTy t ++ " and " ++ prettyTy t')
          unless (u' == u) $ err BranchMismatch (branches u u')
        (t,S.unions (ee : [e' | (_, e', _) <- rs]),) <$> join2 ue u
  Box e -> do
    (t, eff, u) <- infer s rec ctx e
    pure (TBox t, eff, u)
  Unbox e -> do
    (t, eff, u) <- infer s rec ctx e
    case t of
      TBox a -> pure (a, eff, u)
      _ -> err Mismatch ("unbox of non-Box type " ++ prettyTy t)
  -- write8(a, v) passes its pair in registers: no block (a handler that takes it builds one,
  -- charged where it is installed).
  Perform op (Pair a b) | op `elem` registerPairOps, Just (l, TPair ta tb, tres) <- M.lookup op (sigOps s) -> do
    (ea, ua) <- expect ta a
    (eb, ub) <- expect tb b
    (tres,S.insert l (ea <> eb),) <$> join2 ua ub
  Perform op a -> do
    (l, targ, tres) <- maybe (err Unbound ("operation " ++ op)) pure (M.lookup op (sigOps s))
    (ea, ua) <- expect targ a
    pure (tres, S.insert l ea <> alloc tres, ua)
  Handle l body clauses -> do
    ops <- maybe (err Unbound ("effect " ++ l ++ " cannot be handled")) pure (M.lookup l (sigEffs s))
    unless (sort [op | (op, _, _) <- clauses] == sort [op | (op, _, _) <- ops]) $
      err NonExhaustive ("handler for " ++ l ++ " must handle each operation exactly once")
    (tb, eb, ub) <- infer s rec ctx body
    ecs <- forM clauses $ \(op, x, e) -> do
      -- present: clause names checked against ops above
      let (targ, tres) = fromMaybe (TUnit, TUnit) (lookup op [(op', (a, r)) | (op', a, r) <- ops])
      (tc, ec, uc) <- bind [(x, targ)] e
      unless (S.null uc) $ err LinearCapture ("handler clause " ++ op ++ " captures " ++ show (S.toList uc))
      unless (sub tc tres) $ mismatch tres tc
      pure ec
    pure (tb, S.unions (S.delete l eb : S.singleton allocE : ecs), ub) -- the frame and its closures
  Pair a b -> do
    (ta, ea, ua) <- infer s rec ctx a
    (tb, eb, ub) <- infer s rec ctx b
    (TPair ta tb,S.unions [ea, eb, S.singleton allocE],) <$> join2 ua ub
  LetPair x y e body -> do
    (te, ee, ue) <- infer s rec ctx e
    (ta, tb) <- case te of
      TPair ta tb -> pure (ta, tb)
      _ -> err Mismatch ("let-pair of non-pair type " ++ prettyTy te)
    (tr, eb, ub) <- bind [(x, ta), (y, tb)] body
    (tr,ee <> eb,) <$> join2 ue ub
  Cocase d tys bs -> do
    (ps, obs) <- maybe (err Unbound ("codata " ++ d)) pure (M.lookup d (sigCodata s))
    when (length tys /= length ps) $ err Mismatch (d ++ ": wrong number of type arguments")
    mapM_ (wfTy s) tys
    unless (sort (map fst bs) == sort (map fst obs)) $
      err NonExhaustive ("cocase must define each of " ++ show (map fst obs) ++ " exactly once")
    let inst = substTy (M.fromList (zip ps tys)) M.empty
    forM_ bs $ \(o, e) -> do
      let want = inst (fromMaybe TUnit (lookup o obs)) -- present: checked against obs above
      (te, ee0, ue) <- infer s rec ctx e
      unless (S.null ue) $ err LinearCapture ("cocase branch " ++ o ++ " captures " ++ show (S.toList ue))
      -- A branch runs when it is observed, and projecting holds the codata value: that Alloc
      -- is charged at the projection.
      let ee = S.delete allocE ee0
      unless (S.null ee) $ err EffectMismatch ("cocase branch " ++ o ++ " has effects " ++ prettyEff ee)
      unless (sub te want) $ mismatch want te
    pure (TData d tys, S.singleton allocE, S.empty)
  Proj e o -> do
    (te, ee, ue) <- infer s rec ctx e
    case te of
      TData d tys
        | Just (ps, obs) <- M.lookup d (sigCodata s)
        , Just t <- lookup o obs ->
            let t' = substTy (M.fromList (zip ps tys)) M.empty t in pure (t', ee <> alloc t', ue)
      _ -> err Mismatch ("no observation " ++ o ++ " on " ++ prettyTy te)
  _ -> err RefEscape ("surface construct in core (elaborate first): " ++ show tm)
  where
    divergeIf x = if x `S.member` rec then S.singleton divergeE else S.empty
    recurseIf x = if x `S.member` sigGroup s then S.singleton recurseE else S.empty

    -- §2.5: building or holding a heap block (which may be dup'd or dropped) is Alloc.
    alloc t = if heapTy s t then S.singleton allocE else S.empty

    -- The head of a known call: a λ definition, not shadowed by a local.
    known h = case h of
      Var g | not (M.member g ctx) -> M.lookup g (sigArity s)
      TyApp g _ _ -> M.lookup g (sigArity s)
      _ -> Nothing

    spine e = case e of
      App f a -> let (h, as) = spine f in (h, as ++ [a])
      At _ e' -> spine e'
      _ -> (e, [])

    expect t e = do
      (t', eff, u) <- infer s rec ctx e
      unless (sub t' t) $ mismatch t t'
      pure (eff, u)

    -- Binders: no shadowing, and every linear binder must be used in the body.
    bind xts body = do
      forM_ xts $ \(x, _) ->
        when (M.member x ctx || M.member x (sigDefs s)) $ err Shadowing x
      when (length xts /= length (nub (map fst xts))) $ err Shadowing "repeated pattern variable"
      (tb, eff, u) <- infer s rec (M.union (M.fromList xts) ctx) body
      forM_ xts $ \(x, t) ->
        when (kindOf s t == Lin && not (x `S.member` u)) $ err Dropped (x ++ " is linear but unused")
      pure (tb, eff, u `S.difference` S.fromList (map fst xts))

    -- Two subterms evaluated together: their linear usage must be disjoint.
    join2 a b =
      let both = S.intersection a b
       in if S.null both then pure (S.union a b) else err Duplicate $ if any ("m%" `isPrefixOf`) (S.toList both) then "a guard can't use a linear value: an alternative still needs it" else (show (S.toList both) ++ " used twice")

    -- let% and its fields are what a let pattern takes apart ("Keel.Parser"'s letE).
    letPattern e = case stripAt e of
      Unbox b -> letPattern b
      Var x -> "let%" `isPrefixOf` x
      _ -> False

    branches a b
      -- m% and its fields are a nested case's scrutinee ("Keel.Parser"'s match).
      | any ("m%" `isPrefixOf`) (S.toList (S.union a b)) =
          "a nested pattern that fails falls through to the next alternative, which matches the value again; a linear value can't be matched twice, so cover each constructor at every level"
      | otherwise = "branches use " ++ show (S.toList a) ++ " and " ++ show (S.toList b)
