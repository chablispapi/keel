-- | Monomorphization (spec/core.md §4.4): specialize every polymorphic definition at the
-- types and effects it is used with, starting from @main@ (the worklist of notes.md §4).
--
-- The output has no ∀, no type application, and no type variables outside data and codata
-- declarations, which stay as layout templates instantiated at closed types.
module Keel.Mono (monomorphize, isClosed, typecheck, typecheckWithInfo, typecheckWithOpts, compile, compileWith, compileFromMono, compileFromMonoWith) where

import Control.Monad (forM_, unless)
import Data.List (intercalate)
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Keel.Check (ErrKind (..), TypeError (..), checkProgram, localTypes, recursiveGroups)
import Keel.Elab (checkRefs, elaborate)
import Keel.Opt (optimizeFast, optimizeWith)
import Keel.Syntax

-- | Every error a program can have: place rules, elaboration, type checking and
-- monomorphization (which rejects polymorphic recursion and accidental handling).
-- When @verifyIR@ is @True@, also re-checks the monomorphic program as a compiler self-check.
typecheckWithOpts :: Bool -> Program -> Either TypeError (Program, Ty, Eff)
typecheckWithOpts verifyIR p = do
  checkRefs p
  let core = elaborate p
  (t0, eff0) <- checkProgram core
  mono <- monomorphize core
  if verifyIR
    then do
      (t, eff) <- checkProgram mono
      pure (mono, t, eff)
    else pure (mono, t0, eff0)

-- | Full verification variant used by the test suite.
typecheckWithInfo :: Program -> Either TypeError (Program, Ty, Eff)
typecheckWithInfo = typecheckWithOpts True

typecheck :: Program -> Either TypeError Program
typecheck p = (\(mono, _, _) -> mono) <$> typecheckWithInfo p

-- | Optimize an already-typechecked monomorphic program. When @opt@ is @False@ (@-O0@), only
-- minimal lowering-required cleanup runs. When @verifyIR@ is @True@, re-checks the optimized
-- program as a compiler self-check.
compileFromMonoWith :: Bool -> Bool -> Bool -> Program -> Ty -> Eff -> Either TypeError (Program, Ty, Eff)
compileFromMonoWith debug opt verifyIR mono t0 eff0 = do
  let out = if opt then optimizeWith debug mono else optimizeFast debug mono
  if verifyIR
    then do
      (t, eff) <- checkProgram out
      pure (out, t, eff)
    else pure (out, t0, eff0)

-- | Optimize an already-typechecked monomorphic program and check the result once, returning
-- it together with @main@'s type and effects.
compileFromMono :: Bool -> Program -> Either TypeError (Program, Ty, Eff)
compileFromMono debug mono = do
  -- Optimize (spec/perf.md) and check again: an optimizer bug shows up as a type error.
  let opt = optimizeWith debug mono
  (t, eff) <- checkProgram opt
  pure (opt, t, eff)

-- | The whole pipeline: typecheck, then optimization and a final check of the result.
compile :: Program -> Either TypeError Program
compile = compileWith False

-- | With @debug@, positions survive optimization (for the line table).
compileWith :: Bool -> Program -> Either TypeError Program
compileWith debug p = do
  mono <- typecheck p
  (\(opt, _, _) -> opt) <$> compileFromMono debug mono

monomorphize :: Program -> Either TypeError Program
monomorphize (Program decls main) = do
  noPolyRecursion decls
  let poly = M.fromList [(f, (vs, es, b, e)) | Def f (TForall vs es b) e <- decls]
      monoDefs = [(f, t, e) | Def f t e <- decls, not (M.member f poly)]
      others = [d | d <- decls, not (isDef d)]
      seeds = concatMap (\(_, _, e) -> instancesIn e) monoDefs ++ instancesIn main
      instances = specialize poly M.empty seeds
  noAccidentalHandling decls (concatMap requestsAt (main : [e | (_, _, e) <- monoDefs] ++ [e | (_, e) <- M.elems instances]))
  pure $
    Program
      ( others
          ++ [Def f t (rewrite e) | (f, t, e) <- monoDefs]
          ++ [Def name t (rewrite e) | (name, (t, e)) <- M.toList instances]
      )
      (rewrite main)
  where
    isDef Def {} = True
    isDef _ = False

-- | Worklist: each instance is specialized once; its body may request more instances.
specialize ::
  M.Map String ([(String, Kind)], [String], Ty, Term) ->
  M.Map String (Ty, Term) ->
  [(String, [Ty], [Eff])] ->
  M.Map String (Ty, Term)
specialize _ done [] = done
specialize poly done ((f, tys, effs) : rest)
  | M.member name done = specialize poly done rest
  | otherwise = case M.lookup f poly of
      Nothing -> specialize poly done rest
      Just (vs, es, body, e) ->
        let tv = M.fromList (zip (map fst vs) tys)
            ev = M.fromList (zip es effs)
            e' = substTerm tv ev e
         in specialize poly (M.insert name (substTy tv ev body, e') done) (instancesIn e' ++ rest)
  where
    name = mangle f tys effs

-- | A polymorphic definition that handles l around code whose effects mention its effect
-- variable 'e can't be instantiated with l in 'e: that code's l operations, which are the
-- caller's, would reach the definition's own handler instead of the caller's. Keel has no
-- lift to make them skip it (spec/core.md §4.4, "Accidental handling"), so this is an error.
-- 'e counts as mentioned when a variable, λ or instantiation in the handled code has it in
-- its type: a little more than the code's effect, never less.
noAccidentalHandling :: [Decl] -> [(String, [Eff], Maybe Pos)] -> Either TypeError ()
noAccidentalHandling decls requests = case [(msg, maybe mp Just p) | (f, effs, p) <- requests, (msg, mp) <- clashes f effs] of
  (msg, p) : _ -> Left (TypeError Unhandled msg p)
  [] -> Right ()
  where
    handled = M.fromList [(f, (es, handlers e)) | Def f (TForall _ es@(_ : _) _) e <- decls]
    -- Each handler's label, and each effect variable its handled code mentions, with where.
    handlers e =
      let lt = localTypes decls e
          mentions tm = case tm of
            Var x -> maybe S.empty effVars (M.lookup x lt)
            Lam _ t _ -> effVars t
            LLam _ t _ -> effVars t
            TyApp _ _ es' -> S.unions [S.filter isEffVar e' | e' <- es']
            _ -> S.empty
       in [ (l, M.toList (M.fromListWith (\_ first -> first) [(v, p) | (tm, p) <- positioned Nothing b, v <- S.toList (mentions tm)]))
          | Handle l b _ <- universe e
          ]
    positioned p tm = (tm, p) : case tm of
      At q e -> positioned (Just q) e
      _ -> concatMap (positioned p) (children tm)
    clashes f effs = case M.lookup f handled of
      Nothing -> []
      Just (es, hs) ->
        let ev = M.fromList (zip es effs)
         in [ (f ++ " handles " ++ l ++ " around code with effect " ++ v ++ ", and here " ++ v ++ " has " ++ l ++ ": that code's " ++ l ++ " operations would reach " ++ f ++ "'s handler, not the caller's. Handle them before passing the code to " ++ f, mp)
            | (l, vs) <- hs
            , (v, mp) <- vs
            , l `S.member` M.findWithDefault S.empty v ev
            ]
    effVars t = case t of
      TFun a e b -> S.filter isEffVar e <> effVars a <> effVars b
      TLFun a e b -> S.filter isEffVar e <> effVars a <> effVars b
      TData _ as -> S.unions (map effVars as)
      TBox a -> effVars a
      TPair a b -> effVars a <> effVars b
      TForall _ _ b -> effVars b
      _ -> S.empty

-- | Instantiations requested by a term, with where (the innermost position around each).
requestsAt :: Term -> [(String, [Eff], Maybe Pos)]
requestsAt = go Nothing
  where
    go p tm = case tm of
      At q e -> go (Just q) e
      TyApp f _ effs -> [(f, effs, p)]
      _ -> concatMap (go p) (children tm)

-- | Instantiations requested by a term.
instancesIn :: Term -> [(String, [Ty], [Eff])]
instancesIn e = [(f, tys, effs) | TyApp f tys effs <- universe e]

rewrite :: Term -> Term
rewrite (TyApp f tys effs) = Var (mangle f tys effs)
rewrite tm = descend rewrite tm

-- | Instance names contain @[@, which source names never do.
mangle :: String -> [Ty] -> [Eff] -> String
mangle f tys effs = f ++ "[" ++ intercalate "; " (map prettyTy tys ++ map showEff effs) ++ "]"
  where
    showEff e = "{" ++ intercalate ", " (S.toList e) ++ "}"

-- | §4.4: inside a recursive group, members may only be instantiated at the caller's own type
-- variables. Then every instance reachable from a closed one uses only types that already
-- occur in it, so the worklist terminates. Effect arguments are unrestricted: effect sets over
-- finitely many labels can't grow forever.
noPolyRecursion :: [Decl] -> Either TypeError ()
noPolyRecursion decls = forM_ [(f, vs, e) | Def f (TForall vs _ _) e <- decls] $ \(f, vs, e) -> do
  let group = M.findWithDefault S.empty f groups
      own = map fst vs
  forM_ [(g, tys) | TyApp g tys _ <- universe e, g `S.member` group] $ \(g, tys) ->
    unless (all (`elem` map TVar own) tys) $
      Left
        ( TypeError
            PolyRecursion
            (f ++ " calls " ++ g ++ " at [" ++ intercalate ", " (map prettyTy tys) ++ "]: recursion must keep the same type variables")
            Nothing
        )
  where
    groups = recursiveGroups decls

-- | No ∀, type application or type variable in any definition or in @main@.
isClosed :: Program -> Bool
isClosed (Program decls main) = all closedDecl decls && closedTerm main
  where
    closedDecl (Def _ t e) = closedTy t && closedTerm e
    closedDecl _ = True
    closedTerm e = all here (universe e)
    here tm = case tm of
      TyApp {} -> False
      Lam _ t _ -> closedTy t
      LLam _ t _ -> closedTy t
      Con _ tys _ -> all closedTy tys
      Cocase _ tys _ -> all closedTy tys
      _ -> True
    closedTy t = case t of
      TVar _ -> False
      TForall {} -> False
      TFun a e b -> closedTy a && closedTy b && not (any isEffVar e)
      TLFun a e b -> closedTy a && closedTy b && not (any isEffVar e)
      TData _ as -> all closedTy as
      TBox a -> closedTy a
      TPair a b -> closedTy a && closedTy b
      _ -> True
