-- | Lowering (notes.md §5, §17): monomorphic Keel Core → A-normal form → closure conversion →
-- a first-order IR that maps one-to-one onto assembly, then reference counting (M2, spec/memory.md).
--
-- Covered: all integer widths, Bool, Unit, arithmetic in every overflow mode, if, let,
-- λ / λ°, application, recursive top-level definitions, data and case, Box, pairs, codata,
-- effect handlers and operations (M3).
--
-- Representation: every value is one machine word (64 or 32 bits: 'lower' takes the word
-- size). Integers are sign- or zero-extended to the word by their type, and on 32-bit targets
-- an i64 or u64 takes two ('lWide'); Bool and Unit are 0/1 and 0. Data values, pairs, closures and codata
-- values are pointers to heap blocks: @[fields…]@, @[code, captured…]@ and
-- @[code₁, …, codeₙ, captured…]@, each preceded by a header word: the reference count and the
-- block's layout (which constructor, how many words, which are pointers) in its low half, and
-- a data block's first narrow field (an integer of at most 32 bits, or a Bool) in its high
-- half (spec/memory.md). @Box@ is the identity, since data is already behind a pointer.
module Keel.Lower (Atom (..), Rhs (..), Expr (..), Fun (..), LProg (..), lower, isPtr, enumsOf, enumTy, wideAt, physical, packedBit, packedFrom, reachableFuns, closureRefs, subExprs, usesParallel, arrayLayout, fieldLayouts, optionLayouts, conNumbers, dataLayoutKey, Elem (..), elemKind, elemOf) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, forM, forM_, unless, when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (State, StateT, evalState, get, gets, modify, put, runStateT)
import Data.Bits (popCount, setBit, shiftL, testBit, (.&.), (.|.))
import Data.List (delete, elemIndex, nub, sortOn)
import Data.Map.Strict qualified as M
import Data.Maybe (fromMaybe, isJust, isNothing)
import Data.Set qualified as S
import GHC.Float (castDoubleToWord64)
import Keel.Syntax

data Atom
  = AInt Integer -- ^ integers (canonical 64-bit form), and Bool / Unit as 0 or 1
  | AVar String  -- ^ a local variable (stack slot)
  | AGlobal Int  -- ^ the static block of top-level definition i (immortal)
  | ANullary Integer -- ^ a constructor without fields: the shared static block of its layout
  | AStatic Int  -- ^ constant block i ('lConsts'): built from constants, immortal
  deriving (Eq, Ord, Show)

-- | How an array holds its elements: 4 bytes each (an integer of at most 32 bits, or a Bool;
-- whether signed), a word each, a pointer word each, or a byte each (u8 and i8; whether signed).
data Elem = ENarrow Bool | EWord | EPtr | EByte Bool
  deriving (Eq, Show)

elemOf :: Ty -> Elem
elemOf t = case (t, narrowTy t) of
  (TInt it, _) | bits it == 8 -> EByte (signed it)
  (_, Just sgn) -> ENarrow sgn
  _ -> if isPtr t then EPtr else EWord

-- | The runtime's number for it: an array's layout is 'arrayLayout' plus this.
elemKind :: Elem -> Integer
elemKind e = case e of
  ENarrow _ -> 0
  EWord -> 1
  EPtr -> 2
  EByte _ -> 3

-- | Narrow values (an integer of at most 32 bits, or a Bool) fit in 4 bytes: whether signed.
narrowTy :: Ty -> Maybe Bool
narrowTy t = case t of
  TInt it | bits it <= 32 -> Just (signed it)
  TBool -> Just False
  _ -> Nothing

-- | Whether a value of this type takes two words at this word size: a 64-bit integer on a
-- 32-bit target.
wideAt :: Int -> Ty -> Bool
wideAt word t = word == 32 && case t of
  TInt it -> bits it == 64
  _ -> False

-- | The types of a block's words holding values of these types, in order: a 64-bit integer
-- takes two on a 32-bit target, its low half first.
physical :: Int -> [Ty] -> [Ty]
physical word = concatMap (\t -> if wideAt word t then [TInt u32, TInt u32] else [t])

-- | Bitmaps mark which payload words hold pointers (bit i = word i); the runtime uses them to
-- drop children when a block is freed.
data Rhs
  = RAtom Atom
  | RPrim Prim IntTy Atom Atom          -- ^ arithmetic or comparison at an integer type
  | RCall Atom Atom                     -- ^ call an unknown closure (consumes both)
  | RCallKnown Int [Atom]               -- ^ direct call to function i with all its arguments
  | RClosure Int [String] Integer       -- ^ allocate a closure for function i (of this layout)
  | RCodata [Int] [String] Integer      -- ^ allocate a codata value: one function per observation
  | RProj Atom Int                      -- ^ observe: call the i-th function of a codata value
  | RAlloc Integer (Maybe Atom) [Atom]  -- ^ allocate a block: layout, the header's field, the words
  | RAllocAt String Integer (Maybe Atom) [Atom] -- ^ the same, reusing a token's block if it has one
  | RField Atom Int                     -- ^ read word i of a block (borrowed)
  | RRel Atom Int                       -- ^ read the pointer in 4-byte slot i of a packed block (borrowed)
  | RHeader Atom Bool                   -- ^ read the field in a block's header (signed or not)
  | RPushHandler [(Int, Atom)] Integer  -- ^ push a handler frame (of this layout): (operation number, clause closure)
  | RPopHandler Atom                    -- ^ pop (and drop) the frame
  | RPerform Int Atom                   -- ^ perform operation n: innermost handler, else the machine
  | RPerform2 Int Integer Atom Atom     -- ^ the same with a pair of words (of this layout), built only for a handler
  | RCell Atom (Maybe Atom)             -- ^ read word slot k of the cells, or write a word there (giving 0)
  | RConv IntTy Atom                    -- ^ wrap a canonical integer into another integer type
  | RFPrim Prim Atom Atom               -- ^ + - * / == < on f64 (as its bits in a word)
  | RFOfInt IntTy Atom                  -- ^ an integer of this type as f64, rounded to nearest
  | RFloat FloatOp [Atom]               -- ^ FToInt, FSqrt or a libm call ('FToBits' and 'FFromBits' are copies)
  | RArray ArrayOp Elem [Atom]          -- ^ an array operation, by how the array holds its elements
  | RArena Bool                         -- ^ open (True) or close the innermost arena
  | RPar Atom Atom Integer              -- ^ par f g: pair layout id (64-bit targets)
  | RParMap Atom Atom Elem Elem         -- ^ parMap f xs: input elem kind, output elem kind
  | RThreadSpawn Atom Bool              -- ^ threadSpawn f: closure, result is pointer?
  | RThreadJoin Atom                    -- ^ threadJoin h -> a
  | RChanNew Integer                    -- ^ chanNew () -> (Tx a, Rx a) pair layout id
  | RChanSend Atom Atom Bool            -- ^ chanSend tx v: value is pointer? -> tx
  | RChanClose Atom                     -- ^ chanClose tx -> Unit
  | RChanRecv Atom Integer Integer Integer -- ^ chanRecv rx: None, Some, Pair layout ids -> Option (a, Rx a)
  | RIndex Atom Atom Elem               -- ^ element i of an array, known to be in bounds ("Keel.Range")
  | RJoin Atom Atom                     -- ^ a 64-bit integer from its low and high halves (32-bit targets)
  deriving (Show)

data Expr
  = Ret Atom                                  -- ^ the value of this expression
  | Bind String Rhs Expr                      -- ^ let x = rhs in e
  | BindIf String Atom Expr Expr Expr         -- ^ let x = (if a then e₁ else e₂) in e
  | BindCase String Atom [(Integer, Int, Expr)] Expr -- ^ case on the layout; each branch knows its block's words
  | Dup String Expr                           -- ^ increment a reference count
  | Drop String Integer Expr                  -- ^ decrement it, freeing at zero; fields in the mask
                                              -- (by word or packed slot) are taken over
  | DropReuse String Integer String Expr      -- ^ drop, keeping the block as a reuse token if unique;
                                              -- the fields in the mask (by word) are taken over
  deriving (Show)

-- | A closure-converted function, called with its block in x0 and its arguments (owned) in
-- x1, x2, …: one for closures, several for the uncurried entry points of top-level
-- definitions. A function with @funDropsSelf@ owns its block and drops it after taking the
-- captured values, which start at word @funEnvBase@; @funEnvPtrs@ are the captured pointers,
-- duplicated on entry.
data Fun = Fun
  { funName :: String
  , funParams :: [String]
  , funEnvBase :: Int
  , funEnv :: [String]
  , funEnvPtrs :: [String]
  , funDropsSelf :: Bool
  , funBody :: Expr
  }
  deriving (Show)

-- | Functions are numbered: top-level λ definitions keep their definition's index, lifted
-- functions follow. Every top-level definition i also has a static block @_kc_i@, listed in
-- @lStatics@ with the functions it points to. @main@ is a separate function.
--
-- @lLocs@ is the source position of each bound variable's computation, where the program
-- still had one (only debug builds keep positions through optimization). @lLayouts@ numbers
-- the block layouts, (constructor or -1, words, pointer map) ↦ id. @lConsts@ are the blocks
-- whose fields are all constants (string literals, say), numbered for 'AStatic': layout,
-- header field and words, as for 'RAlloc'; their pointers are other constant blocks.
-- @lWide@ are the variables holding a 64-bit integer, which take two words on 32-bit targets.
data LProg = LProg {lFuns :: M.Map Int Fun, lStatics :: [(Int, String, [Int])], lMain :: Fun, lLocs :: M.Map String Pos, lLayouts :: M.Map (Integer, Int, Integer) Integer, lConsts :: [(Integer, Maybe Atom, [Atom])], lWide :: S.Set String}
  deriving (Show)

-- | What lowering needs to know about declarations.
data Info = Info
  { iGlobals :: M.Map String (Int, Ty)
  , iKnown :: S.Set String                        -- ^ top-level λs: callable directly
  , iUncurried :: M.Map String (Int, Int)         -- ^ multi-parameter definitions: (function, arity)
  , iCons :: M.Map String (Integer, String, [Ty]) -- ^ constructor ↦ (number in the program, data name, field types)
  , iParams :: M.Map String [String]              -- ^ data / codata name ↦ parameters
  , iObs :: M.Map String [(String, Ty)]           -- ^ codata name ↦ observations in order
  , iOps :: M.Map String (Int, Ty, Ty)            -- ^ operation ↦ (number, argument, result)
  , iWord :: Int                                  -- ^ the word size in bits: 64 or 32
  , iEnums :: S.Set String                        -- ^ data types lowered to integers ('enumsOf')
  , iParDefs :: S.Set String                      -- ^ top-level defs that directly or transitively use par/parMap
  }

-- | Data types whose constructors all have no fields (enums, such as Ordering): their values
-- are the constructor's number, a u32, so they are never allocated or reference counted.
enumsOf :: [Decl] -> S.Set String
enumsOf decls = S.fromList [d | Data _ d _ cs@(_ : _) <- decls, all (null . snd) cs]

-- | A type with the enums' representation: u32 for each of them.
enumTy :: S.Set String -> Ty -> Ty
enumTy es = everyTy $ \t -> case t of
  TData d _ | d `S.member` es -> TInt u32
  _ -> t

-- | Values that live on the heap and are reference counted.
isPtr :: Ty -> Bool
isPtr t = case t of
  TData d _ -> d `notElem` ["Task", "Sender", "Receiver"]
  TFun {} -> True
  TLFun {} -> True
  TPair _ _ -> True
  TBox a -> isPtr a
  _ -> False

-- | lsPos is the innermost source position around the term being lowered.
data LS = LS {lsNext :: Int, lsFuns :: M.Map Int Fun, lsPtrs :: S.Set String, lsWide :: S.Set String, lsPos :: Maybe Pos, lsLocs :: M.Map String Pos, lsLayouts :: M.Map (Integer, Int, Integer) Integer, lsConsts :: M.Map (Integer, Maybe Atom, [Atom]) Int}

type M = StateT LS (Either String)

unsupported :: String -> M a
unsupported what = lift (Left ("not supported yet: " ++ what))

-- | A fresh name, recorded as a pointer or a 64-bit integer if its type is one. Every IR
-- variable is unique, so a name has one type across the program.
newVar :: String -> Ty -> M String
newVar base t = do
  s <- get
  let x = base ++ "%" ++ show (lsNext s)
      add yes set = if yes then S.insert x set else set
  put s {lsNext = lsNext s + 1, lsPtrs = add (isPtr t) (lsPtrs s), lsWide = add (case t of TInt it -> bits it == 64; _ -> False) (lsWide s)}
  pure x

-- | Register a lifted function and return its index (after all definition indices).
liftFun :: Info -> Fun -> M Int
liftFun info f = do
  s <- get
  let ng = M.size (iGlobals info)
      i = case M.lookupMax (lsFuns s) of
        Just (k, _) | k >= ng -> k + 1
        _ -> ng
  put s {lsFuns = M.insert i f (lsFuns s)}
  pure i

-- | Pointer map: bit (offset + i) for each pointer among the given types.
bitmap :: Int -> [Bool] -> M Integer
bitmap offset ptrs = do
  let bits = [offset + i | (i, True) <- zip [0 ..] ptrs]
  if any (>= 16) bits
    then unsupported "a heap block with a pointer beyond word 16"
    else pure (foldl setBit 0 bits)

-- | A block's layout id, for its constructor (-1 for blocks that aren't data), words and
-- pointer map. Layouts whose blocks keep a field in the header get ids from 'fieldLayouts'
-- up (the runtime finds their words and pointer map in a table); the others below
-- 'arrayLayout' (their header holds them).
layoutId :: Bool -> Integer -> Int -> Integer -> M Integer
layoutId field tag n bm = do
  s <- get
  case M.lookup (tag, n, bm) (lsLayouts s) of
    Just i -> pure i
    Nothing -> do
      let (base, limit) = if field then (fieldLayouts, 1024) else (0, arrayLayout)
          i = base + toInteger (length (filter (\j -> (j >= fieldLayouts) == field) (M.elems (lsLayouts s))))
      if i >= limit
        then unsupported "too many block layouts"
        else put s {lsLayouts = M.insert (tag, n, bm) i (lsLayouts s)} >> pure i

-- | The constant block of this layout, header field and words (shared with an equal one).
-- Its constructors without fields become constant blocks too, so that all of its pointers
-- are in the constants' section, where a packed slot's offset is known when assembling.
constBlock :: Integer -> Maybe Atom -> [Atom] -> M Atom
constBlock lid h ws = do
  ws' <- mapM (\a -> case a of ANullary t -> constBlock t Nothing []; _ -> pure a) ws
  s <- get
  let key = (lid, h, ws')
  case M.lookup key (lsConsts s) of
    Just i -> pure (AStatic i)
    Nothing -> do
      let i = M.size (lsConsts s)
      put s {lsConsts = M.insert key i (lsConsts s)}
      pure (AStatic i)

-- | Arrays' layouts: this one plus 'elemKind'. From 'fieldLayouts' on, layouts whose header
-- holds a field.
arrayLayout, fieldLayouts :: Integer
arrayLayout = 508
fieldLayouts = 512

-- | Where a constructor's fields go: the first narrow one (an integer of at most 32 bits, or a
-- Bool) in the header word's upper half, the others one word each, in order.
fieldSlots :: [Ty] -> (Maybe Int, [Int])
fieldSlots ts = case [i | (i, t) <- zip [0 ..] ts, isJust (narrowTy t)] of
  h : _ -> (Just h, filter (/= h) [0 .. length ts - 1])
  [] -> (Nothing, [0 .. length ts - 1])

-- | A data block's layout at these (instantiated) field types: its id, its header field and
-- its fields in payload order.
dataLayout :: Info -> Integer -> [Ty] -> M (Integer, Maybe Int, [Int])
dataLayout info tag fts0 = do
  let fts = physical (iWord info) fts0
      ((_, n, bm), h, ws) = dataLayoutKey (iWord info) tag fts
  -- Unpacked, rejects maps beyond 16 words (so bit 16 marks only packed layouts).
  unless (packable (iWord info) fts) $ () <$ bitmap 0 [isPtr (fts !! i) | i <- ws]
  lid <- layoutId (isJust h) tag n bm
  pure (lid, h, ws)

-- | Pointer map bit marking a packed layout: its pointer fields are 4-byte slots after its
-- word fields, each holding (child - block) / 8, and the map's bits are 4-byte slots.
packedBit :: Int
packedBit = 16

-- | A packed layout's number of word fields (its pointer slots follow them), from its map
-- and the number of fields in its payload.
packedFrom :: Integer -> Int -> Maybe Int
packedFrom bm nfields
  | bm `testBit` packedBit = Just (nfields - popCount (bm .&. 0xffff))
  | otherwise = Nothing

-- | The key of a constructor's layout ('lLayouts') at these field types, its header field and
-- its fields in payload order. A constructor with two or more pointer fields (all within 16
-- slots) is packed: its word fields first, then its pointers in 4-byte slots. At this word size,
-- with its fields' words ('physical'): the indices are those of the words.
dataLayoutKey :: Int -> Integer -> [Ty] -> ((Integer, Int, Integer), Maybe Int, [Int])
dataLayoutKey word tag fts0
  | packable word fts =
      ((tag, nw + (length ptrs + 1) `div` 2, foldl setBit 0 (packedBit : [2 * nw + k | k <- [0 .. length ptrs - 1]])), h, wordFields ++ ptrs)
  | otherwise = ((tag, length ws, foldl setBit 0 [j | (j, i) <- zip [0 ..] ws, isPtr (fts !! i)]), h, ws)
  where
    fts = physical word fts0
    (h, ws) = fieldSlots fts
    ptrs = filter (isPtr . (fts !!)) ws
    wordFields = filter (not . isPtr . (fts !!)) ws
    nw = length wordFields

-- | Whether a constructor at these field types gets a packed layout: only with 64-bit words,
-- since a 32-bit pointer is already a 4-byte slot.
packable :: Int -> [Ty] -> Bool
packable word fts = word == 64 && length ptrs >= 2 && 2 * (length ws - length ptrs) + length ptrs <= 16
  where
    (_, ws) = fieldSlots fts
    ptrs = filter (isPtr . (fts !!)) ws

-- | Every constructor's number in the program: in declaration order, across data types.
conNumbers :: [Decl] -> M.Map String Integer
conNumbers decls = M.fromList (zip [c | Data _ _ _ cs <- decls, (c, _) <- cs] [0 ..])

-- | None's and Some's layouts at an integer type (@+?@ builds them in the back ends). Option is
-- the first data type, so None is constructor 0 and Some 1.
optionLayouts :: M.Map (Integer, Int, Integer) Integer -> IntTy -> (Integer, Integer)
optionLayouts layouts it = (look 0 0, look 1 (if bits it <= 32 then 0 else 1))
  where
    look tag n = M.findWithDefault (-1) (tag, n, 0) layouts

-- | Lower a monomorphic core program (the output of "Keel.Mono".compile, 'resolveWord'
-- applied) for a word size in bits.
lower :: Int -> Program -> Either String LProg
lower word (Program userDecls0 main0) = do
  let enums = enumsOf userDecls0
      Program userDecls main = mapTys (enumTy enums) (Program userDecls0 main0)
      decls = builtinDataDecls ++ userDecls
      defs = [(f, t, e) | Def f t e <- decls]
      info =
        Info
          { iGlobals = M.fromList [(f, (i, t)) | (i, (f, t, _)) <- zip [0 ..] defs]
          , iKnown = S.fromList [f | (f, _, e) <- defs, isLam e]
          , iUncurried = M.fromList [(f, (i, length ps)) | (i, (f, ps, _)) <- uncurried]
          , iCons = M.fromList [(c, (conNumbers decls M.! c, d, fs)) | Data _ d _ cs <- decls, (c, fs) <- cs]
          , iParams = M.fromList ([(d, ps) | Data _ d ps _ <- decls] ++ [(d, ps) | Codata d ps _ <- decls])
          , iObs = M.fromList [(d, os) | Codata d _ os <- decls]
          , iOps = M.fromList [(op, (n, a, r)) | (n, (op, a, r)) <- zip [0 ..] allOps]
          , iWord = word
          , iEnums = enums
          , iParDefs = parDefs
          }
      parDefs = fixPar (S.fromList [f | (f, _, e) <- defs, hasDirectPar e])
        where
          hasDirectPar tm = case tm of
            ArrayPrim op _ _ | op `elem` [APar, AParMap, AThreadSpawn, AThreadJoin, AChanNew, AChanSend, AChanClose, AChanRecv] -> True
            _ -> any hasDirectPar (children tm)
          fixPar s =
            let s' = S.fromList [f | (f, _, e) <- defs, f `S.member` s || any (`S.member` s) (mentions e)]
             in if s' == s then s else fixPar s'
          mentions tm = case tm of
            Var x -> [x]
            _ -> concatMap mentions (children tm)
      allOps = [(o, resolveTyWord word a, resolveTyWord word r) | (_, os) <- builtinEffects, (o, a, r) <- os] ++ [o | Effect _ os <- decls, o <- os]
      -- Definitions taking several parameters (λx y. …) also get an uncurried entry point,
      -- numbered right after the definitions, so full applications need no closures.
      uncurried =
        zip [length defs ..] [(f, ps, b) | (f, _, e) <- defs, let (ps, b) = lams e, length ps >= 2]
  ((statics, mainF), s) <-
    runStateT
      ( do
          -- Reserve the uncurried functions' numbers before anything is lifted.
          modify (\st -> st {lsFuns = M.fromList [(i, Fun f [] 1 [] [] False (Ret (AInt 0))) | (i, (f, _, _)) <- uncurried]})
          forM_ uncurried $ \(i, (f, ps, b)) -> do
            ps' <- mapM (uncurry newVar) ps
            body <- expr info (M.fromList (zip (map fst ps) (zip ps' (map snd ps)))) b (pure . Ret)
            modify (\st -> st {lsFuns = M.insert i (Fun (f ++ "/" ++ show (length ps)) ps' 1 [] [] False body) (lsFuns st)})
          statics <- forM (zip [0 ..] defs) $ \(i, (f, _, e)) -> case e of
            Lam x t b -> topLam info i f x t b
            LLam x t b -> topLam info i f x t b
            -- A closed cocase is a static block of observation functions.
            Cocase d _ bs -> do
              let obs = M.findWithDefault [] d (iObs info)
              is <- forM obs $ \(o, _) -> do
                body <- expr info M.empty (fromMaybe UnitLit (lookup o bs)) (pure . Ret)
                liftFun info (Fun (f ++ "." ++ o) ["%self"] (length obs) [] [] True body)
              pure (i, f, is)
            _ -> unsupported ("top-level definition " ++ f ++ " that is neither a λ nor a cocase")
          m <- expr info M.empty main (pure . Ret)
          pure (statics, Fun "main" [] 1 [] [] False m)
      )
      (LS 0 M.empty S.empty S.empty Nothing M.empty M.empty M.empty)
  let ptrs = lsPtrs s
      -- A block's words, by its layout (packed layouts have fewer than fields).
      wordsOf = M.fromList [(lid, n) | ((_, n, _), lid) <- M.toList (lsLayouts s)]
      blockWords lid as = M.findWithDefault (length as) lid wordsOf
      sigs = borrowSigs blockWords ptrs (lsFuns s) statics mainF
  let counted sig f = let f' = refcount blockWords ptrs sigs sig f in f' {funBody = fuseFields (funBody f')}
  pure (LProg (M.mapWithKey (\i -> counted (M.lookup i sigs)) (lsFuns s)) statics (counted Nothing mainF) (lsLocs s) (lsLayouts s) (map fst (sortOn snd (M.toList (lsConsts s)))) (lsWide s))
  where
    isLam e = case e of
      Lam {} -> True
      LLam {} -> True
      _ -> False

-- | The leading parameters of a definition (at most 7: they are passed in registers).
lams :: Term -> ([(String, Ty)], Term)
lams = go []
  where
    go ps tm | length ps == 7 = (reverse ps, tm)
    go ps (Lam x t b) = go ((x, t) : ps) b
    go ps (LLam x t b) = go ((x, t) : ps) b
    go ps tm = (reverse ps, tm)

-- | The head of an application and its arguments in order.
spine :: Term -> (Term, [Term])
spine (App f a) = let (h, as) = spine f in (h, as ++ [a])
spine t = (t, [])

-- | A top-level λ keeps its definition's index; its static block is its closure.
topLam :: Info -> Int -> String -> String -> Ty -> Term -> M (Int, String, [Int])
topLam info i f x t b = do
  x' <- newVar x t
  body <- expr info (M.singleton x (x', t)) b (pure . Ret)
  -- Its block is static, so it never drops it.
  modify (\s -> s {lsFuns = M.insert i (Fun f [x'] 1 [] [] False body) (lsFuns s)})
  pure (i, f, [i])

-- | Locals in scope: source name ↦ (IR name, type).
type Env = M.Map String (String, Ty)

-- | CPS-style ANF conversion: @k@ receives an atom for the value of the term.
expr :: Info -> Env -> Term -> (Atom -> M Expr) -> M Expr
expr info env tm k = case tm of
  -- The position holds while the term is lowered; the continuation gets the outer one back.
  At p e -> do
    outer <- gets lsPos
    modify (\s -> s {lsPos = Just p})
    expr info env e $ \v -> modify (\s -> s {lsPos = outer}) >> k v
  Var x
    | Just (x', _) <- M.lookup x env -> k (AVar x')
    | otherwise -> k (maybe (AVar x) (AGlobal . fst) (M.lookup x (iGlobals info)))
  UnitLit -> k (AInt 0)
  BoolLit b -> k (AInt (if b then 1 else 0))
  IntLit _ n -> k (AInt n)
  -- f64 is a word of IEEE bits; 64-bit targets only.
  FloatLit m e -> noFloat32 >> k (AInt (toInteger (castDoubleToWord64 (floatValue m e))))
  FloatPrim op args -> noFloat32 >> subs args (\vs -> case (op, vs) of
    (FToBits, [v]) -> k v
    (FFromBits, [v]) -> k v
    (FOfInt, [v]) | [a] <- args -> case typeOf info env a of
      TInt it -> bindRhs (RFOfInt it v)
      t -> lift (Left ("conversion of " ++ prettyTy t))
    _ -> bindRhs (RFloat op vs))
  Prim op a b | TFloat <- typeOf info env a -> noFloat32 >> sub a (\va -> sub b $ \vb -> bindRhs (RFPrim op va vb))
  Prim op a b -> case typeOf info env a of
    TInt it -> do
      -- @+?@'s None and Some, which the back ends build
      case op of
        Arith Optional _ -> mapM_ (\(tag, fts) -> dataLayout info tag fts) [(0, []), (1, [TInt it])]
        _ -> pure ()
      sub a $ \va -> sub b $ \vb -> bindRhs (RPrim op it va vb)
    -- Bool is 0 or 1: == compares it as a u8, one word on every target.
    TBool -> sub a $ \va -> sub b $ \vb -> bindRhs (RPrim op (IntTy False 8) va vb)
    t -> lift (Left ("arithmetic on " ++ prettyTy t))
  -- A u32 widened on a 32-bit target: the back end extends a narrow word by its sign, so the
  -- high half is given (the other narrow types are sign-extended in their word, or positive).
  Convert to e
    | wideAt (iWord info) (TInt to), TInt (IntTy False 32) <- typeOf info env e -> sub e $ \v -> bindRhs (RJoin v (AInt 0))
    | otherwise -> sub e $ \v -> bindRhs (RConv to v)
  -- arena f: f () between opening and closing an arena, which frees everything allocated in
  -- between at once. So nothing allocated inside may escape: the result and every local f
  -- captures are not pointers, and f performs only built-in effects (a handler's clause could
  -- otherwise hand a pointer in or out).
  ArrayPrim AArena t [f]
    | isPtr t -> lift (Left ("arena: the result is a pointer (" ++ prettyTy t ++ "), which would outlive the arena"))
    | (v, vt) : _ <- filter (isPtr . snd) captured ->
        lift (Left ("arena: it uses " ++ v ++ " : " ++ prettyTy vt ++ " from outside; only values that are not pointers can go in"))
    | not (S.null userEffects) -> lift (Left ("arena: it performs " ++ unwords (S.toList userEffects) ++ "; only built-in effects are allowed inside"))
    | usesParTerm (iParDefs info) f -> lift (Left "arena: par/parMap cannot run inside an arena")
    | otherwise -> do
        open <- newVar "arena" TUnit
        rest <- expr info env body $ \v -> do
          close <- newVar "arena" TUnit
          Bind close (RArena False) <$> k v
        pure (Bind open (RArena True) rest)
    where
      body = case stripAt f of
        Lam u _ b -> Let u UnitLit b
        _ -> App f UnitLit
      captured = [(v, vt) | v <- S.toList (freeVars f), Just (_, vt) <- [M.lookup v env]]
      userEffects = case typeOf info env f of
        TFun _ e _ -> e S.\\ S.fromList (panicE : divergeE : map fst builtinEffects)
        _ -> S.empty
      usesParTerm pds t0 = case t0 of
        ArrayPrim op _ _ | op `elem` [APar, AParMap, AThreadSpawn, AThreadJoin, AChanNew, AChanSend, AChanClose, AChanRecv] -> True
        Var x -> x `S.member` pds
        _ -> any (usesParTerm pds) (children t0)
  ArrayPrim APar (TPair ta tb) [f, g]
    | iWord info == 32 -> expr info env (Pair (App f UnitLit) (App g UnitLit)) k
    | otherwise -> do
        bm <- bitmap 0 [isPtr ta, isPtr tb]
        lid <- layoutId False (-1) 2 bm
        sub f $ \vf -> sub g $ \vg -> bindRhs (RPar vf vg lid)
  ArrayPrim AParMap (TPair ta tb) [f, xs] ->
    sub f $ \vf -> sub xs $ \vxs -> bindRhs (RParMap vf vxs (elemOf ta) (elemOf tb))
  ArrayPrim AThreadSpawn ta [f] ->
    sub f $ \vf -> bindRhs (RThreadSpawn vf (isPtr ta))
  ArrayPrim AThreadJoin _ [h] ->
    sub h $ \vh -> bindRhs (RThreadJoin vh)
  ArrayPrim AChanNew _ [u] -> do
    pairLid <- layoutId False (-1) 2 0
    sub u $ \_ -> bindRhs (RChanNew pairLid)
  ArrayPrim AChanSend a [tx, val] ->
    sub tx $ \vtx -> sub val $ \vval -> bindRhs (RChanSend vtx vval (isPtr a))
  ArrayPrim AChanClose _ [tx] ->
    sub tx $ \vtx -> bindRhs (RChanClose vtx)
  ArrayPrim AChanRecv a [rx] -> do
    noneLid <- layoutId False 0 0 0
    pbm <- bitmap 0 [isPtr a, False]
    pairLid <- layoutId False (-1) 2 pbm
    (someLid, _, _) <- dataLayout info 1 [TPair a (TData "Receiver" [a])]
    sub rx $ \vrx -> bindRhs (RChanRecv vrx noneLid someLid pairLid)
  ArrayPrim op t args -> subs args $ \vs -> bindRhs (RArray op (elemOf t) vs)
  ArrayLit t args -> subs args $ \vs0 ->
    if not (all constant vs0)
      then unsupported "non-constant array literal"
      else
        let el = elemOf t
            lid = arrayLayout + elemKind el
            n = toInteger (length args)
            wb = iWord info `div` 8
            build ws =
              let payload = AInt n : AInt n : ws
               in constBlock lid (Just (AInt (min 255 (toInteger (length payload))))) payload >>= k
         in case el of
              EByte _ -> build (packWords 1 wb vs0)
              ENarrow _ -> build (packWords 4 wb vs0)
              EPtr -> build vs0
              EWord -> halves (zip (repeat t) vs0) build
  -- let x = y: x is another name for y, not a second reference (which would cost a dup and a
  -- drop around every use, e.g. an inlined array.length xs).
  Let x e b | Var y <- stripAt e, Just y' <- M.lookup y env -> expr info (M.insert x y' env) b k
  Let x e b -> sub e $ \v -> do
    let t = typeOf info env e
    x' <- newVar x t
    Bind x' (RAtom v) <$> expr info (M.insert x (x', t) env) b k
  If c a b -> sub c $ \vc -> do
    x <- newVar "if" ty
    ea <- branch env a
    eb <- branch env b
    BindIf x vc ea eb <$> k (AVar x)
  Lam x t b -> closure x t b k
  LLam x t b -> closure x t b k
  -- f a₁ … aₙ with all of a multi-parameter definition's arguments: one direct call.
  App _ _
    | (Var g, args) <- spine tm
    , not (M.member g env)
    , Just (i, n) <- M.lookup g (iUncurried info)
    , length args == n ->
        subs args $ \vs -> bindRhs (RCallKnown i vs)
  App (Var g) a
    | Just (i, _) <- M.lookup g (iGlobals info)
    , g `S.member` iKnown info
    , not (M.member g env) ->
        sub a $ \va -> bindRhs (RCallKnown i [va])
  App f a -> sub f $ \vf -> sub a $ \va -> bindRhs (RCall vf va)
  Con c _ [] -> con c >>= \(tag, d, _) ->
    if d `S.member` iEnums info then k (AInt tag) else layoutId False tag 0 0 >>= k . ANullary
  -- On an enum: a chain of comparisons with the scrutinee bound once.
  Case e alts
    | TInt _ <- typeOf info env e -> expr info env (Let "%enum" e (tests alts)) k
    where
      -- ponytail: a linear chain of tests; a jump table if large enums show up in profiles.
      tests as = case as of
        [(_, _, b)] -> b
        ("_", _, b) : _ -> b
        (c, _, b) : rest ->
          let tag = maybe 0 (\(t, _, _) -> t) (M.lookup c (iCons info))
           in If (Prim Eq (Var "%enum") (IntLit u32 tag)) b (tests rest)
        [] -> UnitLit
  Con c _ args -> do
    (tag, _, _) <- con c
    let fts = map (typeOf info env) args
    (lid, h, ws) <- dataLayout info tag fts
    subs args $ \vs0 -> halves (zip fts vs0) $ \vs ->
      let (h', ws') = ((vs !!) <$> h, map (vs !!) ws)
       in if all constant vs then constBlock lid h' ws' >>= k else bindRhs (RAlloc lid h' ws')
  Case e alts -> sub e $ \ve -> do
    x <- newVar "case" ty
    let tys = case typeOf info env e of
          TData _ as -> as
          _ -> []
    bs <- forM alts $ \(c, xs, b) -> if c == "_" then defaultAlt b else do
      (tag, d, fields) <- con c
      let ps = M.findWithDefault [] d (iParams info)
          inst = substTy (M.fromList (zip ps tys)) M.empty
          fts = map inst fields
      when (length ps /= length tys) $ unsupported ("case on " ++ prettyTy (typeOf info env e))
      (lid, h, ws) <- dataLayout info tag fts
      let ((_, n, bm), _, _) = dataLayoutKey (iWord info) tag fts
          pfts = physical (iWord info) fts
      xs' <- mapM (uncurry newVar) (zip xs fts)
      let env' = M.union (M.fromList (zip xs (zip xs' fts))) env
          read' i = case (h, elemIndex i ws) of
            (Just j, _) | j == i -> RHeader ve (case pfts !! i of TInt it -> signed it; _ -> False)
            (_, Just w) | Just nw <- packedFrom bm (length ws), w >= nw -> RRel ve (nw + w)
            (_, Just w) -> RField ve w
            _ -> RField ve i
      body <- expr info env' b (pure . Ret)
      (lid,n,) <$> fieldReads info read' (zip xs' fts) body
    BindCase x ve (sortOn (\(t, _, _) -> t) bs) <$> k (AVar x)
    where
      -- The default: last (no layout id is this high), so it is the branch that falls through
      -- without a test; its blocks have different sizes, so no reuse (-1 words).
      defaultAlt b = (1024,-1,) <$> expr info env b (pure . Ret)
  Box e -> expr info env e k
  Unbox e -> expr info env e k
  Pair a b -> do
    let ts = map (typeOf info env) [a, b]
        pts = physical (iWord info) ts
    bm <- bitmap 0 (map isPtr pts)
    lid <- layoutId False (-1) (length pts) bm
    subs [a, b] $ \vs0 -> halves (zip ts vs0) $ \vs ->
      if all constant vs then constBlock lid Nothing vs >>= k else bindRhs (RAlloc lid Nothing vs)
  LetPair x y e b -> sub e $ \ve -> do
    let (tx, tyy) = case typeOf info env e of
          TPair p q -> (p, q)
          _ -> (TUnit, TUnit)
    x' <- newVar x tx
    y' <- newVar y tyy
    rest <- expr info (M.insert x (x', tx) (M.insert y (y', tyy) env)) b k
    fieldReads info (RField ve) [(x', tx), (y', tyy)] rest
  Cocase d _ bs -> do
    let obs = M.findWithDefault [] d (iObs info)
        ordered = [fromMaybe UnitLit (lookup o bs) | (o, _) <- obs]
        captured = [(v, ir, t) | v <- S.toList (S.unions (map freeVars ordered)), Just (ir, t) <- [M.lookup v env]]
        fvs = [ir | (_, ir, _) <- captured]
        base = length obs
        envB = M.fromList [(v, (ir, t)) | (v, ir, t) <- captured]
    is <- forM (zip obs ordered) $ \((o, _), e) -> do
      body <- expr info envB e (pure . Ret)
      liftFun info (Fun (d ++ "." ++ o) ["%self"] base fvs (ptrsOf captured) True body)
    let envTs = physical (iWord info) [t | (_, _, t) <- captured]
    lid <- bitmap base (map isPtr envTs) >>= layoutId False (-1) (base + length envTs)
    bindRhs (RCodata is fvs lid)
  Proj e o -> sub e $ \ve -> case typeOf info env e of
    TData d _ | Just i <- elemIndex o (map fst (M.findWithDefault [] d (iObs info))) -> bindRhs (RProj ve i)
    t -> lift (Left ("observation " ++ o ++ " on " ++ prettyTy t))
  -- Cells can't be handled: a load or a store, with no call.
  Perform "%cellLoad" a -> sub a $ \va -> bindRhs (RCell va Nothing)
  Perform "%cellStore" (Pair a b) -> subs [a, b] $ \vs -> case vs of
    [va, vb] -> bindRhs (RCell va (Just vb))
    _ -> lift (Left "a cell store: two words expected")
  Perform op (Pair a b) | op `elem` registerPairOps, Just (n, _, _) <- M.lookup op (iOps info) -> do
    lid <- bitmap 0 [False, False] >>= layoutId False (-1) 2
    subs [a, b] $ \vs -> case vs of
      [va, vb] -> bindRhs (RPerform2 n lid va vb)
      _ -> lift (Left ("operation " ++ op ++ ": two arguments expected"))
  Perform op a -> case M.lookup op (iOps info) of
    Just (n, _, _) -> sub a $ \va -> bindRhs (RPerform n va)
    Nothing -> lift (Left ("unknown operation " ++ op))
  -- Clauses become closures in a frame pushed for the body and popped after it.
  Handle _ body cs -> clauses cs []
    where
      clauses [] acc = do
        lid <- bitmap 0 (False : False : concat [[False, True] | _ <- acc]) >>= layoutId False (-1) (2 + 2 * length acc)
        fr <- newVar "frame" (TData "%frame" [])
        rest <- expr info env body $ \v -> do
          u <- newVar "pop" TUnit
          Bind u (RPopHandler (AVar fr)) <$> k v
        pure (Bind fr (RPushHandler (reverse acc) lid) rest)
      clauses ((op, x, e) : more) acc = case M.lookup op (iOps info) of
        Just (n, ta, _) -> closure x ta e $ \cv -> clauses more ((n, cv) : acc)
        Nothing -> lift (Left ("unknown operation " ++ op))
  _ -> unsupported (takeWhile (/= ' ') (show tm))
  where
    ty = typeOf info env tm
    sub e = expr info env e
    subs es kk = go es []
      where
        go [] acc = kk (reverse acc)
        go (e : rest) acc = sub e $ \v -> go rest (v : acc)

    branch env' e = expr info env' e (pure . Ret)

    -- ponytail: f64 on 32-bit targets would take two words like i64; add it when one needs floats.
    noFloat32 = when (iWord info == 32) (unsupported "f64 on a 32-bit target")

    bindRhs rhs = do
      x <- newVar "t" ty
      modify (\s -> s {lsLocs = maybe id (M.insert x) (lsPos s) (lsLocs s)})
      Bind x rhs <$> k (AVar x)

    -- A block's words for these typed values (continuation-passing, like subs): on a 32-bit
    -- target a 64-bit integer splits into its low and high halves.
    halves tvs kk = go tvs []
      where
        go [] acc = kk (concat (reverse acc))
        go ((t, v) : more) acc = case (t, v) of
          (TInt it, _) | wideAt (iWord info) t -> case v of
            AInt n -> let u = n `mod` (2 ^ (64 :: Int)) in go more ([AInt (u `mod` (2 ^ (32 :: Int))), AInt (u `div` (2 ^ (32 :: Int)))] : acc)
            _ -> do
              lo <- newVar "lo" (TInt u32)
              sh <- newVar "hi" t
              hi <- newVar "hi" (TInt u32)
              rest <- go more ([AVar lo, AVar hi] : acc)
              pure (Bind lo (RConv u32 v) (Bind sh (RPrim (Bits Shr) it v (AInt 32)) (Bind hi (RConv u32 (AVar sh)) rest)))
          _ -> go more ([v] : acc)

    constant a = case a of
      AInt _ -> True
      ANullary _ -> True
      AStatic _ -> True
      _ -> False

    -- Pack constant 1- or 4-byte integers little-endian into machine words (padded with 0).
    packWords :: Int -> Int -> [Atom] -> [Atom]
    packWords eb wb = go
      where
        per = wb `div` eb
        mask = (1 `shiftL` (8 * eb)) - 1
        go [] = []
        go xs =
          let (chunk, rest) = splitAt per xs
              w = foldl (\acc (j, a) -> acc .|. ((intVal a .&. mask) `shiftL` (8 * eb * j))) 0 (zip [0 ..] chunk)
           in AInt w : go rest
        intVal (AInt n) = n
        intVal _ = 0

    con c = maybe (lift (Left ("unknown constructor " ++ c))) pure (M.lookup c (iCons info))

    ptrsOf captured = [ir | (_, ir, t) <- captured, isPtr t]

    -- Lift the λ to a numbered function capturing its free locals; @kk@ gets the closure.
    closure x t b kk = do
      let captured = [(v, ir, vt) | v <- S.toList (S.delete x (freeVars b)), Just (ir, vt) <- [M.lookup v env]]
          fvs = [ir | (_, ir, _) <- captured]
      x' <- newVar x t
      let env' = M.insert x (x', t) (M.fromList [(v, (ir, vt)) | (v, ir, vt) <- captured])
      body <- expr info env' b (pure . Ret)
      i <- liftFun info (Fun ("λ" ++ x) [x'] 1 fvs (ptrsOf captured) True body)
      let envTs = physical (iWord info) [vt | (_, _, vt) <- captured]
      lid <- bitmap 1 (map isPtr envTs) >>= layoutId False (-1) (1 + length envTs)
      c <- newVar "clo" (TFun t S.empty TUnit)
      Bind c (RClosure i fvs lid) <$> kk (AVar c)

-- | Bind each variable to its field, given how to read word i: in order, a word each, except
-- that on a 32-bit target a 64-bit integer is two (its halves, joined). Fields unused in
-- @rest@ are skipped (avoiding dead loads and redundant dup/drop pairs).
fieldReads :: Info -> (Int -> Rhs) -> [(String, Ty)] -> Expr -> M Expr
fieldReads info read' vts rest = go 0 vts
  where
    used = allVars rest
    go _ [] = pure rest
    go p ((y, t) : more)
      | wideAt (iWord info) t =
          if y `S.notMember` used
            then go (p + 2) more
            else do
              lo <- newVar "lo" (TInt u32)
              hi <- newVar "hi" (TInt u32)
              e <- go (p + 2) more
              pure (Bind lo (read' p) (Bind hi (read' (p + 1)) (Bind y (RJoin (AVar lo) (AVar hi)) e)))
      | y `S.notMember` used = go (p + 1) more
      | otherwise = Bind y (read' p) <$> go (p + 1) more

-- | The type of a well-typed term (effects omitted: lowering doesn't need them).
typeOf :: Info -> Env -> Term -> Ty
typeOf info env tm = case tm of
  At _ e -> go e
  Var x -> fromMaybe TUnit ((snd <$> M.lookup x env) <|> (snd <$> M.lookup x (iGlobals info)))
  UnitLit -> TUnit
  BoolLit _ -> TBool
  IntLit t _ -> TInt t
  Prim Eq _ _ -> TBool
  Prim Lt _ _ -> TBool
  Prim (Arith Optional _) a _ -> TData "Option" [go a]
  Prim _ a _ -> go a
  ArrayPrim APar t _ -> t
  ArrayPrim AParMap (TPair _ b) _ -> TData "Array" [b]
  ArrayPrim op t _ -> let (_, r, _) = arrayOpType op t in r
  ArrayLit t _ -> TData "Array" [t]
  Convert to _ -> TInt to
  FloatLit _ _ -> TFloat
  FloatPrim op _ -> snd (floatOpType op)
  If _ a _ -> go a
  Lam x t b -> TFun t S.empty (typeOf info (M.insert x (x, t) env) b)
  LLam x t b -> TLFun t S.empty (typeOf info (M.insert x (x, t) env) b)
  App f _ -> case go f of
    TFun _ _ r -> r
    TLFun _ _ r -> r
    _ -> TUnit
  Let x e b -> typeOf info (M.insert x (x, go e) env) b
  Con c tys _ -> case M.lookup c (iCons info) of
    Just (_, d, _) | d `S.member` iEnums info -> TInt u32
    Just (_, d, _) -> TData d tys
    Nothing -> TUnit
  Case _ (("_", _, b) : _) -> typeOf info env b
  Case e ((c, xs, b) : _) -> case (go e, M.lookup c (iCons info)) of
    (TInt _, Just _) -> go b -- an enum's: no fields
    (TData _ tys, Just (_, d, fields)) ->
      let inst = substTy (M.fromList (zip (M.findWithDefault [] d (iParams info)) tys)) M.empty
       in typeOf info (M.union (M.fromList [(x, (x, inst f)) | (x, f) <- zip xs fields]) env) b
    _ -> TUnit
  Box e -> TBox (go e)
  Unbox e -> case go e of
    TBox t -> t
    t -> t
  Pair a b -> TPair (go a) (go b)
  LetPair x y e b -> case go e of
    TPair p q -> typeOf info (M.insert x (x, p) (M.insert y (y, q) env)) b
    _ -> TUnit
  Cocase d tys _ -> TData d tys
  Proj e o -> case go e of
    TData d tys
      | Just t <- lookup o (M.findWithDefault [] d (iObs info)) ->
          substTy (M.fromList (zip (M.findWithDefault [] d (iParams info)) tys)) M.empty t
    _ -> TUnit
  Perform op _ -> maybe TUnit (\(_, _, r) -> r) (M.lookup op (iOps info))
  Handle _ e _ -> go e
  _ -> TUnit
  where
    go = typeOf info env

-- | Free variables of a term (locals and globals alike; callers keep the locals).
freeVars :: Term -> S.Set String
freeVars tm = case tm of
  Var x -> S.singleton x
  Lam x _ b -> S.delete x (freeVars b)
  LLam x _ b -> S.delete x (freeVars b)
  Let x e b -> freeVars e <> S.delete x (freeVars b)
  LetPair x y e b -> freeVars e <> (freeVars b S.\\ S.fromList [x, y])
  Case e alts -> freeVars e <> S.unions [freeVars b S.\\ S.fromList xs | (_, xs, b) <- alts]
  Handle _ e cs -> freeVars e <> S.unions [S.delete x (freeVars b) | (_, x, b) <- cs]
  _ -> S.unions (map freeVars (children tm))

-- Reference counting (spec/memory.md) ------------------------------------------------------

-- | Insert dup/drop so every pointer is owned exactly once: a variable is duplicated before
-- each use that consumes it except the last, and dropped right after its last use. A case
-- scrutinee that dies in a branch which then allocates a block of the same size becomes a
-- reuse token: if it was unique, that allocation happens in place.
--
-- A function in @sigs@ borrows the parameters marked True: its caller keeps them alive across
-- the call, and inside it they are like variables live after a branch (@keep@): never dropped,
-- duplicated if consumed. A field read from such a variable is borrowed the same way.
refcount :: (Integer -> [Atom] -> Int) -> S.Set String -> Sigs -> Maybe [Bool] -> Fun -> Fun
refcount blockWords ptrs sigs sig f = f {funBody = evalState (go owned0 keep0 M.empty (funBody f)) 0}
  where
    isP v = v `S.member` ptrs
    borrowedPs = [p | (p, True) <- zip (funParams f) (fromMaybe [] sig)]
    owned0 = S.fromList (filter isP (funParams f ++ funEnvPtrs f)) S.\\ S.fromList borrowedPs
    keep0 = S.fromList borrowedPs
    consumed = consumedIn sigs
    borrowed = borrowedIn sigs

    go :: S.Set String -> S.Set String -> M.Map String Int -> Expr -> State Int Expr
    go scope keep reuse e = case e of
      Ret a -> do
        let used = filter isP (atomVars a)
            drops = [v | v <- S.toList scope, v `S.notMember` keep, v `notElem` used]
            dups = [v | v <- used, v `S.member` keep]
        pure (foldr (`Drop` 0) (foldr Dup (Ret a) dups) drops)
      Bind x rhs rest -> do
        let cons = filter isP (consumed rhs)
            bor = filter isP (borrowed rhs)
            live = S.filter isP (fv rest) <> keep
            -- Also borrowed by the same right-hand side: the callee must not free it.
            needed v = v `S.member` live || v `elem` bor
            count v = length (filter (== v) cons)
            dups = concat [replicate (count v - 1 + fromEnum (needed v)) v | v <- nub cons]
            dyingUnused = [v | v <- S.toList scope, count v == 0, v `notElem` bor, v `S.notMember` live]
            dyingBorrowed = [v | v <- nub bor, v `S.member` scope, v `S.notMember` live]
            consumedDead = [v | v <- nub cons, not (needed v)]
            gone = S.fromList (dyingUnused ++ dyingBorrowed ++ consumedDead)
            -- A field of a kept variable is kept too: it can't die before its block.
            fieldOfKept = case rhs of
              RField (AVar a) _ -> isP x && a `S.member` keep
              RRel (AVar a) _ -> isP x && a `S.member` keep
              _ -> False
            scope' = (scope S.\\ gone) <> (if fieldOfKept then S.empty else pointer x)
            keep' = if fieldOfKept then S.insert x keep else keep
        rest' <- go scope' keep' reuse rest
        afterDrops <- foldM (flip (dropOrReuse reuse)) rest' (reverse dyingBorrowed)
        let after = case rhs of
              RField _ _ | isP x, not fieldOfKept -> Dup x afterDrops -- a field read is borrowed: own it
              RRel _ _ | not fieldOfKept -> Dup x afterDrops
              RArray AGet _ _ | isP x -> Dup x afterDrops
              _ -> afterDrops
        stmt <- foldM (flip (dropOrReuse reuse)) (Bind x rhs after) (reverse dyingUnused)
        pure (foldr Dup stmt dups)
      BindIf x c a b rest -> do
        let keepBr = S.filter isP (fv rest) <> keep
        a' <- go scope keepBr reuse a
        b' <- go scope keepBr reuse b
        rest' <- go (S.intersection scope keepBr <> pointer x) keep reuse rest
        pure (BindIf x c a' b' rest')
      BindCase x s brs rest -> do
        let keepBr = S.filter isP (fv rest) <> keep
            reusable w = case s of
              AVar v | isP v, v `S.notMember` keepBr -> M.insert v w reuse
              _ -> reuse
        brs' <- forM brs $ \(tag, w, body) -> (tag,w,) <$> go scope keepBr (reusable w) body
        rest' <- go (S.intersection scope keepBr <> pointer x) keep reuse rest
        pure (BindCase x s brs' rest')
      _ -> pure e -- Dup/Drop only appear after this pass

    pointer x = if isP x then S.singleton x else S.empty

    -- Drop v before @e@, or turn it into a reuse token for the first same-size allocation on
    -- every path through @e@ (see useToken).
    dropOrReuse reuse v e = case M.lookup v reuse of
      Just w -> do
        n <- get
        put (n + 1)
        let tok = "%tok" ++ show n
        pure $ case useToken blockWords tok w e of
          Just e' -> DropReuse v 0 tok e'
          Nothing -> Drop v 0 e
      Nothing -> pure (Drop v 0 e)

-- | Fields read from a block and duplicated just before the block is dropped (with or without
-- reuse): when the block turns out to be unique, its references to them become ours, so the
-- duplicate and the drop of those children cancel (Perceus' drop specialization). The fields'
-- duplicates move into the Drop or DropReuse as a mask of their words/slots; the runtime
-- duplicates them only when the block is shared or immortal. Only across field reads, header
-- reads, 32-bit word joins and duplicates, which the moved duplicates can pass.
fuseFields :: Expr -> Expr
fuseFields = go M.empty []
  where
    -- fs: variables holding a field (block, word/slot) in this straight-line run; dups: the
    -- duplicates of such fields not yet emitted, in order.
    go fs dups e = case e of
      Bind x rhs@(RField (AVar v) i) rest -> Bind x rhs (go (M.insert x (v, i) fs) dups rest)
      Bind x rhs@(RRel (AVar v) i) rest -> Bind x rhs (go (M.insert x (v, i) fs) dups rest)
      Bind x rhs@(RHeader _ _) rest -> Bind x rhs (go fs dups rest)
      Bind x rhs@(RJoin _ _) rest -> Bind x rhs (go fs dups rest)
      Dup f rest | f `M.member` fs -> go fs (dups ++ [f]) rest
      Drop v m rest ->
        let (others, mask) = takeFields fs dups v m
         in foldr Dup (Drop v mask (go M.empty [] rest)) others
      DropReuse v m tok rest ->
        let (others, mask) = takeFields fs dups v m
         in foldr Dup (DropReuse v mask tok (go M.empty [] rest)) others
      _ -> foldr Dup (inside e) dups
    takeFields fs dups v m =
      let own = nub [f | f <- dups, Just (v', _) <- [M.lookup f fs], v' == v]
          others = foldl (flip delete) dups own
          mask = foldl setBit m [i | f <- own, Just (_, i) <- [M.lookup f fs]]
       in (others, mask)
    inside e = case e of
      Ret _ -> e
      Bind x rhs rest -> Bind x rhs (go M.empty [] rest)
      BindIf x c a b rest -> BindIf x c (go M.empty [] a) (go M.empty [] b) (go M.empty [] rest)
      BindCase x s bs rest -> BindCase x s [(t, n, go M.empty [] b) | (t, n, b) <- bs] (go M.empty [] rest)
      Dup v rest -> Dup v (go M.empty [] rest)
      Drop v m rest -> Drop v m (go M.empty [] rest)
      DropReuse v m t rest -> DropReuse v m t (go M.empty [] rest)

-- | Rewrite the first allocation of @w@ words on every path through an expression to use the
-- token: into an if's or a case's branches when each of them has one (so no path is left
-- holding an unused token), or else past them.
useToken :: (Integer -> [Atom] -> Int) -> String -> Int -> Expr -> Maybe Expr
useToken blockWords tok w e = case e of
  Bind x (RAlloc lid h as) rest | blockWords lid as == w -> Just (Bind x (RAllocAt tok lid h as) rest)
  Bind x rhs rest -> Bind x rhs <$> useToken blockWords tok w rest
  BindIf x c a b rest -> case (useToken blockWords tok w a, useToken blockWords tok w b) of
    (Just a', Just b') -> Just (BindIf x c a' b' rest)
    (Nothing, Nothing) -> BindIf x c a b <$> useToken blockWords tok w rest
    _ -> Nothing
  BindCase x s bs rest -> case [(t, n,) <$> useToken blockWords tok w b | (t, n, b) <- bs] of
    used | Just bs' <- sequence used -> Just (BindCase x s bs' rest)
         | all isNothing used -> BindCase x s bs <$> useToken blockWords tok w rest
         | otherwise -> Nothing
  Dup v rest -> Dup v <$> useToken blockWords tok w rest
  Drop v m rest -> Drop v m <$> useToken blockWords tok w rest
  DropReuse v m t rest -> DropReuse v m t <$> useToken blockWords tok w rest
  _ -> Nothing

atomVars :: Atom -> [String]
atomVars (AVar v) = [v]
atomVars _ = []

-- | Which parameters each directly called function borrows (True) rather than owns.
type Sigs = M.Map Int [Bool]

-- | Choose borrowed parameters (as Lean does): a pointer parameter is borrowed unless the
-- function consumes it, could reuse its block (it is a case scrutinee and a branch allocates),
-- or some caller passes an owned value for it in a tail call (borrowing would put a drop after
-- the call and turn the jump into a call). Only functions that are never closure code, so
-- every call to them is a direct one, and only callers the program can reach (every
-- definition's curried closures exist, used or not). Starts from all-borrowed and marks owned
-- to a fixpoint.
borrowSigs :: (Integer -> [Atom] -> Int) -> S.Set String -> M.Map Int Fun -> [(Int, String, [Int])] -> Fun -> Sigs
borrowSigs blockWords ptrs funs statics mainF = fixpoint start
  where
    referenced = S.fromList (concatMap (closureRefs . funBody) (mainF : M.elems funs))
    reachable = reachableFuns funs statics mainF
    start =
      M.fromList
        [ (i, map (`S.member` ptrs) (funParams f))
        | (i, f) <- M.toList funs
        , i `S.notMember` referenced
        , null (funEnv f)
        , not (funDropsSelf f)
        ]
    fixpoint sigs = let sigs' = step sigs in if sigs' == sigs then sigs else fixpoint sigs'
    step sigs = M.mapWithKey (\i bs -> [b && (i, k) `S.notMember` owned | (k, b) <- zip [0 :: Int ..] bs]) sigs
      where
        owned = S.fromList (concat [ownedHere i f | (i, f) <- M.toList funs, M.member i sigs] ++ tailOwned Nothing mainF ++ concat [tailOwned (Just i) f | (i, f) <- M.toList funs, i `S.member` reachable])
        ownedHere i f =
          let body = funBody f
              used = S.fromList (concatMap (consumedIn sigs) (rhss body) ++ rets body) <> reusedScrutinees blockWords body
           in [(i, k) | (k, p) <- zip [0 ..] (funParams f), p `S.member` used]
        -- The caller's own borrowed parameters may be passed on in a tail call, and so may the
        -- pointer fields read from them (refcount keeps those too: nothing to drop after the
        -- call); owned values not.
        tailOwned i f =
          let bor0 = S.fromList [p | Just bs <- [i >>= (`M.lookup` sigs)], (p, True) <- zip (funParams f) bs]
              -- Names are unique and subExprs lists bindings before their uses: one pass.
              bor = foldl fieldOf bor0 (subExprs (funBody f))
           in [(j, k) | (j, as) <- tailCalls (funBody f), (k, AVar v) <- zip [0 ..] as, v `S.member` ptrs, v `S.notMember` bor]
        fieldOf s ex = case ex of
          Bind x (RField (AVar a) _) _ | a `S.member` s, x `S.member` ptrs -> S.insert x s
          Bind x (RRel (AVar a) _) _ | a `S.member` s, x `S.member` ptrs -> S.insert x s
          _ -> s

-- | The functions main can reach, by calls or through closures and static blocks.
reachableFuns :: M.Map Int Fun -> [(Int, String, [Int])] -> Fun -> S.Set Int
reachableFuns funs statics mainF = go S.empty (calls mainF)
  where
    staticFuns = M.fromList [(i, fs) | (i, _, fs) <- statics]
    go seen [] = seen
    go seen (i : is)
      | i `S.member` seen = go seen is
      | otherwise = go (S.insert i seen) (maybe [] calls (M.lookup i funs) ++ is)
    calls f =
      [j | RCallKnown j _ <- rhss (funBody f)]
        ++ concat [[j] ++ M.findWithDefault [] j staticFuns | j <- closureRefs (funBody f)]

-- | Function indices used as values (closure code or static blocks), not only called directly.
closureRefs :: Expr -> [Int]
closureRefs e = concatMap fromRhs (rhss e) ++ [i | AGlobal i <- exprAtoms e]
  where
    fromRhs rhs = case rhs of
      RClosure i _ _ -> [i]
      RCodata is _ _ -> is
      _ -> []

-- | Every right-hand side in an expression.
rhss :: Expr -> [Rhs]
rhss e = case e of
  Ret _ -> []
  Bind _ rhs rest -> rhs : rhss rest
  BindIf _ _ a b rest -> rhss a ++ rhss b ++ rhss rest
  BindCase _ _ bs rest -> concat [rhss b | (_, _, b) <- bs] ++ rhss rest
  Dup _ rest -> rhss rest
  Drop _ _ rest -> rhss rest
  DropReuse _ _ _ rest -> rhss rest

-- | Every atom in an expression.
exprAtoms :: Expr -> [Atom]
exprAtoms e = case e of
  Ret a -> [a]
  Bind _ rhs rest -> rhsAtoms rhs ++ exprAtoms rest
  BindIf _ c a b rest -> c : exprAtoms a ++ exprAtoms b ++ exprAtoms rest
  BindCase _ s bs rest -> s : concat [exprAtoms b | (_, _, b) <- bs] ++ exprAtoms rest
  Dup _ rest -> exprAtoms rest
  Drop _ _ rest -> exprAtoms rest
  DropReuse _ _ _ rest -> exprAtoms rest

rhsAtoms :: Rhs -> [Atom]
rhsAtoms rhs = case rhs of
  RAtom a -> [a]
  RPrim _ _ a b -> [a, b]
  RCall f a -> [f, a]
  RCallKnown _ as -> as
  RProj a _ -> [a]
  RAlloc _ h as -> maybe [] pure h ++ as
  RAllocAt _ _ h as -> maybe [] pure h ++ as
  RField a _ -> [a]
  RRel a _ -> [a]
  RHeader a _ -> [a]
  RPushHandler cs _ -> map snd cs
  RPopHandler a -> [a]
  RPerform _ a -> [a]
  RPerform2 _ _ a b -> [a, b]
  RCell k v -> k : maybe [] pure v
  RConv _ a -> [a]
  RFPrim _ a b -> [a, b]
  RFOfInt _ a -> [a]
  RFloat _ as -> as
  RArray _ _ as -> as
  RPar f g _ -> [f, g]
  RParMap f xs _ _ -> [f, xs]
  RThreadSpawn f _ -> [f]
  RThreadJoin h -> [h]
  RChanNew _ -> []
  RChanSend tx v _ -> [tx, v]
  RChanClose tx -> [tx]
  RChanRecv rx _ _ _ -> [rx]
  RIndex a i _ -> [a, i]
  RJoin a b -> [a, b]
  _ -> []

-- | Every variable referenced anywhere in an expression (pointers and non-pointers alike).
allVars :: Expr -> S.Set String
allVars e = case e of
  Ret a -> S.fromList (atomVars a)
  Bind _ rhs rest -> S.fromList (rhsVars rhs) <> allVars rest
  BindIf _ c a b rest -> S.fromList (atomVars c) <> allVars a <> allVars b <> allVars rest
  BindCase _ s bs rest -> S.fromList (atomVars s) <> S.unions [allVars b | (_, _, b) <- bs] <> allVars rest
  Dup v rest -> S.insert v (allVars rest)
  Drop v _ rest -> S.insert v (allVars rest)
  DropReuse v _ _ rest -> S.insert v (allVars rest)
  where
    rhsVars rhs = case rhs of
      RClosure _ fvs _ -> fvs
      RCodata _ fvs _ -> fvs
      RAllocAt tok _ h as -> tok : concatMap atomVars (maybe [] pure h ++ as)
      _ -> concatMap atomVars (rhsAtoms rhs)

-- | Variables returned (Ret consumes its atom).
rets :: Expr -> [String]
rets e = case e of
  Ret a -> atomVars a
  Bind _ _ rest -> rets rest
  BindIf _ _ a b rest -> rets a ++ rets b ++ rets rest
  BindCase _ _ bs rest -> concat [rets b | (_, _, b) <- bs] ++ rets rest
  Dup _ rest -> rets rest
  Drop _ _ rest -> rets rest
  DropReuse _ _ _ rest -> rets rest

-- | Case scrutinees whose block a branch could actually reuse (a reuse token reaches a
-- same-size allocation on every path through the branch, matching 'useToken').
reusedScrutinees :: (Integer -> [Atom] -> Int) -> Expr -> S.Set String
reusedScrutinees blockWords e =
  S.fromList [v | BindCase _ (AVar v) bs _ <- subExprs e, any (\(_, w, b) -> w >= 0 && isJust (useToken blockWords "" w b)) bs]

subExprs :: Expr -> [Expr]
subExprs e = e : case e of
  Ret _ -> []
  Bind _ _ rest -> subExprs rest
  BindIf _ _ a b rest -> subExprs a ++ subExprs b ++ subExprs rest
  BindCase _ _ bs rest -> concat [subExprs b | (_, _, b) <- bs] ++ subExprs rest
  Dup _ rest -> subExprs rest
  Drop _ _ rest -> subExprs rest
  DropReuse _ _ _ rest -> subExprs rest

-- | Direct calls in true tail position (matching the back ends' tail-call rule: a branch of
-- BindIf or BindCase is in tail position only when the join returns its result directly).
tailCalls :: Expr -> [(Int, [Atom])]
tailCalls = go
  where
    go e = case e of
      Bind x (RCallKnown j as) (Ret (AVar y)) | x == y -> [(j, as)]
      Bind _ _ rest -> go rest
      BindIf x _ a b (Ret (AVar y)) | x == y -> go a ++ go b
      BindIf _ _ _ _ rest -> go rest
      BindCase x _ bs (Ret (AVar y)) | x == y -> concat [go b | (_, _, b) <- bs]
      BindCase _ _ _ rest -> go rest
      Dup _ rest -> go rest
      Drop _ _ rest -> go rest
      DropReuse _ _ _ rest -> go rest
      Ret _ -> []

-- | Variables whose reference a right-hand side takes over.
consumedIn :: Sigs -> Rhs -> [String]
consumedIn sigs rhs = case rhs of
  RAtom a -> atomVars a
  RCall f a -> atomVars f ++ atomVars a
  RCallKnown i as -> concat [atomVars a | (a, False) <- zip as (M.findWithDefault [] i sigs ++ repeat False)]
  RClosure _ fvs _ -> fvs
  RCodata _ fvs _ -> fvs
  RProj a _ -> atomVars a
  RAlloc _ h as -> concatMap atomVars (maybe [] pure h ++ as)
  RAllocAt _ _ h as -> concatMap atomVars (maybe [] pure h ++ as)
  RPushHandler cs _ -> concatMap (atomVars . snd) cs
  RPopHandler a -> atomVars a
  RPerform _ a -> atomVars a
  RPerform2 _ _ a b -> atomVars a ++ atomVars b
  RCell k v -> atomVars k ++ maybe [] atomVars v
  RArray op _ as -> concatMap atomVars (if op == ACompare then [] else if op `elem` [ALength, AGet] then drop 1 as else as)
  RPar f g _ -> atomVars f ++ atomVars g
  RParMap f _ _ _ -> atomVars f
  RThreadSpawn f _ -> atomVars f
  RThreadJoin h -> atomVars h
  RChanSend tx v _ -> atomVars tx ++ atomVars v
  RChanClose tx -> atomVars tx
  RChanRecv rx _ _ _ -> atomVars rx
  _ -> []

-- | Variables a right-hand side only reads.
borrowedIn :: Sigs -> Rhs -> [String]
borrowedIn _ (RField a _) = atomVars a
borrowedIn _ (RRel a _) = atomVars a
borrowedIn _ (RHeader a _) = atomVars a
borrowedIn _ (RArray ACompare _ as) = concatMap atomVars as
borrowedIn _ (RArray op _ (a : _)) | op `elem` [ALength, AGet] = atomVars a
borrowedIn _ (RParMap _ xs _ _) = atomVars xs
borrowedIn sigs (RCallKnown i as) = concat [atomVars a | (a, True) <- zip as (M.findWithDefault [] i sigs)]
borrowedIn _ _ = []

-- | Whether a lowered program uses any parallel or threading primitive (controls whether
-- native back ends emit thread-local runtime state and MT reference counting).
usesParallel :: LProg -> Bool
usesParallel lp = any funUsesPar (lMain lp : M.elems (lFuns lp))
  where
    funUsesPar = any rhsPar . subExprs . funBody
    rhsPar (Bind _ (RPar {}) _) = True
    rhsPar (Bind _ (RParMap {}) _) = True
    rhsPar (Bind _ (RThreadSpawn {}) _) = True
    rhsPar (Bind _ (RThreadJoin {}) _) = True
    rhsPar (Bind _ (RChanNew {}) _) = True
    rhsPar (Bind _ (RChanSend {}) _) = True
    rhsPar (Bind _ (RChanClose {}) _) = True
    rhsPar (Bind _ (RChanRecv {}) _) = True
    rhsPar _ = False

-- | Variables used anywhere in an expression (names are unique, so no shadowing to track).
fv :: Expr -> S.Set String
fv e = case e of
  Ret a -> S.fromList (atomVars a)
  Bind _ rhs rest -> S.fromList (consumedIn M.empty rhs ++ borrowedIn M.empty rhs) <> fv rest
  BindIf _ c a b rest -> S.fromList (atomVars c) <> fv a <> fv b <> fv rest
  BindCase _ s brs rest -> S.fromList (atomVars s) <> S.unions [fv b | (_, _, b) <- brs] <> fv rest
  Dup v rest -> S.insert v (fv rest)
  Drop v _ rest -> S.insert v (fv rest)
  DropReuse v _ _ rest -> S.insert v (fv rest)
