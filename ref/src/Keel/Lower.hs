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
module Keel.Lower (Atom (..), Rhs (..), Expr (..), Fun (..), LProg (..), lower, isPtr, enumsOf, enumTy, wideAt, physical, packedBit, packedFrom, reachableFuns, closureRefs, subExprs, usesParallel, layoutBits, layoutMask, countShift, countUnit, countMaskMT, countMaskST, countBitsMT, countBitsST, immortalShifted, arrayLayout, fieldLayouts, maxLayouts, numLargeBins, optionLayouts, conNumbers, allVars, dataLayoutKey, Elem (..), elemKind, elemOf) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, forM, forM_, unless, when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (State, StateT, evalState, get, gets, modify', put, runStateT)
import Data.Bits (popCount, setBit, shiftL, testBit, (.&.), (.|.))
import Data.IntMap.Strict qualified as IM
import Data.List (delete, elemIndex, nub, sortOn)
import Data.Map.Strict qualified as M
import Data.Maybe (fromMaybe, isJust, isNothing)
import Data.Set qualified as S
import GHC.Float (castDoubleToWord64)
import Keel.Par (parMapChunks)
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
  | RSetField Atom Int Atom             -- ^ fill word i of a block 'holes' left open (borrows it), giving 0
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
data LS = LS
  { lsNext :: !Int
  , lsFuns :: !(M.Map Int Fun)
  , lsPtrs :: !(S.Set String)
  , lsWide :: !(S.Set String)
  , lsPos :: !(Maybe Pos)
  , lsLocs :: !(M.Map String Pos)
  , lsLayouts :: !(M.Map (Integer, Int, Integer) Integer)
  , lsPlainN :: !Int
  , lsFieldN :: !Int
  , lsConsts :: !(M.Map (Integer, Maybe Atom, [Atom]) Int)
  }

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
      let (base, limit, cnt) = if field then (fieldLayouts, maxLayouts, lsFieldN s) else (0, arrayLayout, lsPlainN s)
          i = base + toInteger cnt
      if i >= limit
        then unsupported "too many block layouts"
        else do
          let s' =
                if field
                  then s {lsLayouts = M.insert (tag, n, bm) i (lsLayouts s), lsFieldN = cnt + 1}
                  else s {lsLayouts = M.insert (tag, n, bm) i (lsLayouts s), lsPlainN = cnt + 1}
          put s'
          pure i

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

-- | Header low-word bit layout (spec/memory.md):
--   bits 0..11  (12 bits): layout id (0..2043 plain, 2044..2047 arrays, 2048..4095 header-field)
--   bits 12..29 (18 bits): reference count (MT mode; bits 12..30 = 19 bits in ST mode)
--   bit  30:               MT (multi-threaded) flag
--   bit  31:               immortal flag
layoutBits, countShift, countBitsMT, countBitsST :: Int
layoutBits = 12
countShift = 12
countBitsMT = 18
countBitsST = 19

layoutMask, countUnit, countMaskMT, countMaskST, immortalShifted :: Integer
layoutMask = 0xfff
countUnit = 4096
countMaskMT = 0x3ffff000
countMaskST = 0x7ffff000
immortalShifted = 0x80000 -- 0x80000 << 12 == 0x80000000

-- | Arrays' layouts: this one plus 'elemKind'. From 'fieldLayouts' on, layouts whose header
-- holds a field. 'maxLayouts' is the exclusive upper bound on layout ids.
arrayLayout, fieldLayouts, maxLayouts :: Integer
arrayLayout = 2044
fieldLayouts = 2048
maxLayouts = 4096

-- | Number of power-of-two large-block free-list bins (payload sizes 2^7 .. 2^25 words),
-- stored immediately after the 0..maxSmall small free lists in _keel_freelists / KeelCtx.
numLargeBins :: Int
numLargeBins = 19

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
      -- Definitions taking several parameters (λx y. …) get an uncurried entry point,
      -- numbered right after the definitions, so full applications need no closures.
      -- Their curried entry points are generated only when referenced as values, as tiny
      -- delegation wrappers calling the uncurried function.
      uncurried =
        zip [length defs ..] [(f, ps, b) | (f, _, e) <- defs, let (ps, b) = lams e, length ps >= 2]
      uncurriedByDef =
        M.fromList [(f, (iUnc, ps)) | (iUnc, (f, ps, _)) <- uncurried]
  ((statics0, mainF0), s) <-
    runStateT
      ( do
          -- Reserve the uncurried functions' numbers before anything is lifted.
          modify' (\st -> st {lsFuns = M.fromList [(i, Fun f [] 1 [] [] False (Ret (AInt 0))) | (i, (f, _, _)) <- uncurried]})
          forM_ uncurried $ \(i, (f, ps, b)) -> do
            ps' <- mapM (uncurry newVar) ps
            (body, _) <- expr info (M.fromList (zip (map fst ps) (zip ps' (map snd ps)))) b (\a _ -> pure (Ret a, ()))
            modify' (\st -> st {lsFuns = M.insert i (Fun (f ++ "/" ++ show (length ps)) ps' 1 [] [] False body) (lsFuns st)})
          -- Lower 1-arg lambdas and cocases; defer multi-arg curried wrappers until we know
          -- which definitions are actually referenced as values (AGlobal).
          baseStatics <- fmap concat . forM (zip [0 ..] defs) $ \(i, (f, _, e)) -> case e of
            Lam x t b
              | M.member f uncurriedByDef -> pure []
              | otherwise -> (: []) <$> topLam info i f x t b
            LLam x t b
              | M.member f uncurriedByDef -> pure []
              | otherwise -> (: []) <$> topLam info i f x t b
            -- A closed cocase is a static block of observation functions.
            Cocase d _ bs -> do
              let obs = M.findWithDefault [] d (iObs info)
              is <- forM obs $ \(o, _) -> do
                (body, _) <- expr info M.empty (fromMaybe UnitLit (lookup o bs)) (\a _ -> pure (Ret a, ()))
                liftFun info (Fun (f ++ "." ++ o) ["%self"] (length obs) [] [] True body)
              pure [(i, f, is)]
            _ -> unsupported ("top-level definition " ++ f ++ " that is neither a λ nor a cocase")
          (m, _) <- expr info M.empty main (\a _ -> pure (Ret a, ()))
          let mainF' = Fun "main" [] 1 [] [] False m
          funsSoFar <- gets lsFuns
          let usedGlobals =
                S.fromList
                  ( [g | fn <- mainF' : M.elems funsSoFar, AGlobal g <- exprAtoms (funBody fn)]
                      ++ [j | fn <- mainF' : M.elems funsSoFar, RCallKnown j _ <- rhss (funBody fn)]
                  )
          curriedStatics <- fmap concat . forM (zip [0 ..] defs) $ \(i, (f, t, _)) ->
            case M.lookup f uncurriedByDef of
              Just (iUnc, ps) | i `S.member` usedGlobals ->
                (: []) <$> topCurried info i f iUnc ps (peelArrows (length ps) t)
              _ -> pure []
          pure (baseStatics ++ curriedStatics, mainF')
      )
      (LS 0 M.empty S.empty S.empty Nothing M.empty M.empty 0 0 M.empty)
  let rawConsts = map fst (sortOn snd (M.toList (lsConsts s)))
      (funs1, statics1, mainF1, consts1) = pruneIR (lsFuns s) statics0 mainF0 rawConsts
      ptrs = lsPtrs s
      -- A block's words, by its layout (packed layouts have fewer than fields).
      wordsOf = M.fromList [(lid, n) | ((_, n, _), lid) <- M.toList (lsLayouts s)]
      blockWords lid as = M.findWithDefault (length as) lid wordsOf
      sigs = borrowSigs blockWords ptrs funs1 statics1 mainF1
  let counted sig f = let f' = refcount blockWords ptrs sigs sig f in f' {funBody = fuseFields (funBody f')}
      funs2 = M.fromAscList (parMapChunks (\(_, f) -> funBody f `seq` ()) (\(i, f) -> let f' = counted (M.lookup i sigs) f in funBody f' `seq` (i, f')) (M.toAscList funs1))
  pure (LProg (holes (lsLayouts s) funs2) statics1 (counted Nothing mainF1) (lsLocs s) (lsLayouts s) consts1 (lsWide s))
  where
    isLam e = case e of
      Lam {} -> True
      LLam {} -> True
      _ -> False

peelArrows :: Int -> Ty -> Ty
peelArrows 0 t = t
peelArrows n (TFun _ _ r) = peelArrows (n - 1) r
peelArrows n (TLFun _ _ r) = peelArrows (n - 1) r
peelArrows _ t = t

-- | Curried wrapper chain for a multi-parameter definition that is referenced as a value:
-- each step captures its arguments and the innermost closure delegates to the uncurried
-- entry point @iUnc@, avoiding duplicating the function body.
topCurried :: Info -> Int -> String -> Int -> [(String, Ty)] -> Ty -> M (Int, String, [Int])
topCurried info i f iUnc ps0 retTy = case ps0 of
  (x0, t0) : rest -> do
    x0' <- newVar x0 t0
    body <- chain [(x0', t0)] rest
    modify' (\s -> s {lsFuns = M.insert i (Fun f [x0'] 1 [] [] False body) (lsFuns s)})
    pure (i, f, [i])
  [] -> unsupported "empty curried wrapper"
  where
    chain captured [(xn, tn)] = do
      xn' <- newVar xn tn
      res <- newVar "r" retTy
      let args = [AVar v | (v, _) <- captured] ++ [AVar xn']
          innerBody = Bind res (RCallKnown iUnc args) (Ret (AVar res))
      emitStep captured xn xn' tn innerBody
    chain captured ((xj, tj) : more) = do
      xj' <- newVar xj tj
      innerBody <- chain (captured ++ [(xj', tj)]) more
      emitStep captured xj xj' tj innerBody
    chain _ [] = error "topCurried: impossible"
    emitStep captured xj xj' tj innerBody = do
      let fvs = [v | (v, _) <- captured]
          envPtrs = [v | (v, vt) <- captured, isPtr vt]
          envTs = physical (iWord info) [vt | (_, vt) <- captured]
      fnIdx <- liftFun info (Fun ("λ" ++ xj) [xj'] 1 fvs envPtrs True innerBody)
      lid <- bitmap 1 (map isPtr envTs) >>= layoutId False (-1) (1 + length envTs)
      c <- newVar "clo" (TFun tj S.empty TUnit)
      pure (Bind c (RClosure fnIdx fvs lid) (Ret (AVar c)))

-- | Prune functions, static closure blocks, and constant blocks unreachable from @main@
-- (and @interrupt@ on freestanding targets), compacting constant indices densely.
pruneIR ::
  M.Map Int Fun ->
  [(Int, String, [Int])] ->
  Fun ->
  [(Integer, Maybe Atom, [Atom])] ->
  (M.Map Int Fun, [(Int, String, [Int])], Fun, [(Integer, Maybe Atom, [Atom])])
pruneIR funs statics mainF consts = (funs', statics', mainF', consts')
  where
    staticMap = M.fromList [(i, fs) | (i, _, fs) <- statics]
    irqRoots = [i | (i, fn) <- M.toList funs, isHandler (funName fn)]
    (liveFuns, liveStatics) = walkFuns S.empty S.empty (irqRoots ++ directOf mainF) (globalsOf mainF)
    directOf fn =
      [j | RCallKnown j _ <- rhss (funBody fn)]
        ++ concatMap cloFns (rhss (funBody fn))
    cloFns rhs = case rhs of
      RClosure j _ _ -> [j]
      RCodata js _ _ -> js
      _ -> []
    globalsOf fn = [g | AGlobal g <- exprAtoms (funBody fn)]
    walkFuns seenF seenS [] [] = (seenF, seenS)
    walkFuns seenF seenS (f : fs) gs
      | f `S.member` seenF = walkFuns seenF seenS fs gs
      | otherwise = case M.lookup f funs of
          Nothing -> walkFuns (S.insert f seenF) seenS fs gs
          Just fn -> walkFuns (S.insert f seenF) seenS (directOf fn ++ fs) (globalsOf fn ++ gs)
    walkFuns seenF seenS [] (g : gs)
      | g `S.member` seenS = walkFuns seenF seenS [] gs
      | otherwise = walkFuns seenF (S.insert g seenS) (M.findWithDefault [] g staticMap) gs

    keptFuns = M.filterWithKey (\i _ -> i `S.member` liveFuns) funs
    statics' = [st | st@(i, _, _) <- statics, i `S.member` liveStatics]

    constsArr = IM.fromList (zip [0 :: Int ..] consts)
    rootConsts = [c | fn <- mainF : M.elems keptFuns, AStatic c <- exprAtoms (funBody fn)]
    liveConsts = walkConsts S.empty rootConsts
    walkConsts seen [] = seen
    walkConsts seen (c : cs)
      | c `S.member` seen = walkConsts seen cs
      | otherwise =
          let extra = case IM.lookup c constsArr of
                Just (_, mh, as) -> [j | AStatic j <- maybe [] pure mh ++ as]
                Nothing -> []
           in walkConsts (S.insert c seen) (extra ++ cs)

    liveConstList = S.toAscList liveConsts
    remap = IM.fromList (zip liveConstList [0 :: Int ..])
    remapAtom a = case a of
      AStatic c -> AStatic (IM.findWithDefault c c remap)
      _ -> a
    remapRhs r = case r of
      RAtom a -> RAtom (remapAtom a)
      RPrim op it a b -> RPrim op it (remapAtom a) (remapAtom b)
      RCall f a -> RCall (remapAtom f) (remapAtom a)
      RCallKnown i as -> RCallKnown i (map remapAtom as)
      RProj a i -> RProj (remapAtom a) i
      RAlloc lid mh as -> RAlloc lid (fmap remapAtom mh) (map remapAtom as)
      RAllocAt tok lid mh as -> RAllocAt tok lid (fmap remapAtom mh) (map remapAtom as)
      RField a i -> RField (remapAtom a) i
      RRel a i -> RRel (remapAtom a) i
      RHeader a s -> RHeader (remapAtom a) s
      RSetField a i b -> RSetField (remapAtom a) i (remapAtom b)
      RPushHandler cs lid -> RPushHandler [(o, remapAtom a) | (o, a) <- cs] lid
      RPopHandler a -> RPopHandler (remapAtom a)
      RPerform op a -> RPerform op (remapAtom a)
      RPerform2 op lid a b -> RPerform2 op lid (remapAtom a) (remapAtom b)
      RCell k mv -> RCell (remapAtom k) (fmap remapAtom mv)
      RConv it a -> RConv it (remapAtom a)
      RFPrim op a b -> RFPrim op (remapAtom a) (remapAtom b)
      RFOfInt it a -> RFOfInt it (remapAtom a)
      RFloat op as -> RFloat op (map remapAtom as)
      RArray op el as -> RArray op el (map remapAtom as)
      RPar f g lid -> RPar (remapAtom f) (remapAtom g) lid
      RParMap f xs eIn eOut -> RParMap (remapAtom f) (remapAtom xs) eIn eOut
      RThreadSpawn f p -> RThreadSpawn (remapAtom f) p
      RThreadJoin h -> RThreadJoin (remapAtom h)
      RChanSend tx v p -> RChanSend (remapAtom tx) (remapAtom v) p
      RChanClose tx -> RChanClose (remapAtom tx)
      RChanRecv rx a b c -> RChanRecv (remapAtom rx) a b c
      RIndex a i el -> RIndex (remapAtom a) (remapAtom i) el
      RJoin a b -> RJoin (remapAtom a) (remapAtom b)
      _ -> r
    remapExpr e = case e of
      Ret a -> Ret (remapAtom a)
      Bind x rhs rest -> Bind x (remapRhs rhs) (remapExpr rest)
      BindIf x c a b rest -> BindIf x (remapAtom c) (remapExpr a) (remapExpr b) (remapExpr rest)
      BindCase x s bs rest -> BindCase x (remapAtom s) [(t, n, remapExpr b) | (t, n, b) <- bs] (remapExpr rest)
      Dup v rest -> Dup v (remapExpr rest)
      Drop v m rest -> Drop v m (remapExpr rest)
      DropReuse v m tok rest -> DropReuse v m tok (remapExpr rest)

    needRemap = S.size liveConsts /= length consts
    funs' = if needRemap then M.map (\fn -> fn {funBody = remapExpr (funBody fn)}) keptFuns else keptFuns
    mainF' = if needRemap then mainF {funBody = remapExpr (funBody mainF)} else mainF
    consts' =
      if needRemap
        then [let (lid, mh, as) = constsArr IM.! c in (lid, fmap remapAtom mh, map remapAtom as) | c <- liveConstList]
        else consts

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
  (body, _) <- expr info (M.singleton x (x', t)) b (\a _ -> pure (Ret a, ()))
  -- Its block is static, so it never drops it.
  modify' (\s -> s {lsFuns = M.insert i (Fun f [x'] 1 [] [] False body) (lsFuns s)})
  pure (i, f, [i])

-- | Locals in scope: source name ↦ (IR name, type).
type Env = M.Map String (String, Ty)

-- | CPS-style ANF conversion: @k@ receives an atom and its type for the value of the term,
-- avoiding repeated @typeOf@ traversals over nested subterms.
expr :: Info -> Env -> Term -> (Atom -> Ty -> M (Expr, a)) -> M (Expr, a)
expr info env tm k = case tm of
  -- The position holds while the term is lowered; the continuation gets the outer one back.
  At p e -> do
    outer <- gets lsPos
    modify' (\s -> s {lsPos = Just p})
    expr info env e $ \v tv -> modify' (\s -> s {lsPos = outer}) >> k v tv
  Var x
    | Just (x', t) <- M.lookup x env -> k (AVar x') t
    | Just (i, t) <- M.lookup x (iGlobals info) -> k (AGlobal i) t
    | otherwise -> k (AVar x) TUnit
  UnitLit -> k (AInt 0) TUnit
  BoolLit b -> k (AInt (if b then 1 else 0)) TBool
  IntLit t n -> k (AInt n) (TInt t)
  -- f64 is a word of IEEE bits; 64-bit targets only.
  FloatLit m e -> noFloat32 >> k (AInt (toInteger (castDoubleToWord64 (floatValue m e)))) TFloat
  FloatPrim op args -> noFloat32 >> subs args (\vts ->
    let (vs, ts) = unzip vts
        resTy = snd (floatOpType op)
     in case (op, vs, ts) of
          (FToBits, [v], _) -> k v resTy
          (FFromBits, [v], _) -> k v resTy
          (FOfInt, [v], [TInt it]) -> bindRhs resTy (RFOfInt it v)
          (FOfInt, [_], [t]) -> lift (Left ("conversion of " ++ prettyTy t))
          _ -> bindRhs resTy (RFloat op vs))
  Prim op a b -> sub a $ \va ta -> case ta of
    TFloat -> noFloat32 >> sub b (\vb _ -> bindRhs (primResTy op TFloat) (RFPrim op va vb))
    TInt it -> do
      -- @+?@'s None and Some, which the back ends build
      case op of
        Arith Optional _ -> mapM_ (\(tag, fts) -> dataLayout info tag fts) [(0, []), (1, [TInt it])]
        _ -> pure ()
      sub b $ \vb _ -> bindRhs (primResTy op ta) (RPrim op it va vb)
    -- Bool is 0 or 1: == compares it as a u8, one word on every target.
    TBool -> sub b $ \vb _ -> bindRhs (primResTy op TBool) (RPrim op (IntTy False 8) va vb)
    t -> lift (Left ("arithmetic on " ++ prettyTy t))
  -- A u32 widened on a 32-bit target: the back end extends a narrow word by its sign, so the
  -- high half is given (the other narrow types are sign-extended in their word, or positive).
  Convert to e -> sub e $ \v te -> case te of
    TInt (IntTy False 32) | wideAt (iWord info) (TInt to) -> bindRhs (TInt to) (RJoin v (AInt 0))
    _ -> bindRhs (TInt to) (RConv to v)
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
        mapE (Bind open (RArena True)) $ expr info env body $ \v _ -> do
          close <- newVar "arena" TUnit
          mapE (Bind close (RArena False)) $ k v t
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
        sub f $ \vf _ -> sub g $ \vg _ -> bindRhs (TPair ta tb) (RPar vf vg lid)
  ArrayPrim AParMap (TPair ta tb) [f, xs] ->
    sub f $ \vf _ -> sub xs $ \vxs _ -> bindRhs (TData "Array" [tb]) (RParMap vf vxs (elemOf ta) (elemOf tb))
  ArrayPrim AThreadSpawn ta [f] ->
    let (_, r, _) = arrayOpType AThreadSpawn ta
     in sub f $ \vf _ -> bindRhs r (RThreadSpawn vf (isPtr ta))
  ArrayPrim AThreadJoin ta [h] ->
    let (_, r, _) = arrayOpType AThreadJoin ta
     in sub h $ \vh _ -> bindRhs r (RThreadJoin vh)
  ArrayPrim AChanNew ta [u] -> do
    let (_, r, _) = arrayOpType AChanNew ta
    pairLid <- layoutId False (-1) 2 0
    sub u $ \_ _ -> bindRhs r (RChanNew pairLid)
  ArrayPrim AChanSend a [tx, val] ->
    let (_, r, _) = arrayOpType AChanSend a
     in sub tx $ \vtx _ -> sub val $ \vval _ -> bindRhs r (RChanSend vtx vval (isPtr a))
  ArrayPrim AChanClose ta [tx] ->
    let (_, r, _) = arrayOpType AChanClose ta
     in sub tx $ \vtx _ -> bindRhs r (RChanClose vtx)
  ArrayPrim AChanRecv a [rx] -> do
    let (_, r, _) = arrayOpType AChanRecv a
    noneLid <- layoutId False 0 0 0
    pbm <- bitmap 0 [isPtr a, False]
    pairLid <- layoutId False (-1) 2 pbm
    (someLid, _, _) <- dataLayout info 1 [TPair a (TData "Receiver" [a])]
    sub rx $ \vrx _ -> bindRhs r (RChanRecv vrx noneLid someLid pairLid)
  ArrayPrim op t args ->
    let (_, r, _) = arrayOpType op t
     in subs args $ \vts -> bindRhs r (RArray op (elemOf t) (map fst vts))
  ArrayLit t args -> subs args $ \vts ->
    let vs0 = map fst vts
     in if not (all constant vs0)
          then unsupported "non-constant array literal"
          else
            let el = elemOf t
                lid = arrayLayout + elemKind el
                n = toInteger (length args)
                wb = iWord info `div` 8
                arrTy = TData "Array" [t]
                build ws =
                  let payload = AInt n : AInt n : ws
                   in constBlock lid (Just (AInt (min 255 (toInteger (length payload))))) payload >>= \a -> k a arrTy
             in case el of
                  EByte _ -> build (packWords 1 wb vs0)
                  ENarrow _ -> build (packWords 4 wb vs0)
                  EPtr -> build vs0
                  EWord -> halves (zip (repeat t) vs0) build
  -- let x = y: x is another name for y, not a second reference (which would cost a dup and a
  -- drop around every use, e.g. an inlined array.length xs).
  Let x e b | Var y <- stripAt e, Just y' <- M.lookup y env -> expr info (M.insert x y' env) b k
  Let x e b -> sub e $ \v t -> do
    x' <- newVar x t
    mapE (Bind x' (RAtom v)) $ expr info (M.insert x (x', t) env) b k
  If c a b -> sub c $ \vc _ -> do
    (ea, ta) <- branch env a
    (eb, _) <- branch env b
    x <- newVar "if" ta
    mapE (BindIf x vc ea eb) $ k (AVar x) ta
  Lam x t b -> closure False x t b k
  LLam x t b -> closure True x t b k
  -- f a₁ … aₙ with all of a multi-parameter definition's arguments: one direct call.
  App _ _
    | (Var g, args) <- spine tm
    , not (M.member g env)
    , Just (i, n) <- M.lookup g (iUncurried info)
    , length args == n ->
        let retTy = maybe TUnit (peelArrows n . snd) (M.lookup g (iGlobals info))
         in subs args $ \vts -> bindRhs retTy (RCallKnown i (map fst vts))
  App (Var g) a
    | Just (i, gt) <- M.lookup g (iGlobals info)
    , g `S.member` iKnown info
    , not (M.member g env) ->
        sub a $ \va _ -> bindRhs (peelArrows 1 gt) (RCallKnown i [va])
  App f a -> sub f $ \vf tf -> sub a $ \va _ -> bindRhs (peelArrows 1 tf) (RCall vf va)
  Con c tys [] -> con c >>= \(tag, d, _) ->
    if d `S.member` iEnums info then k (AInt tag) (TInt u32) else layoutId False tag 0 0 >>= \lid -> k (ANullary lid) (TData d tys)
  Con c tys args -> do
    (tag, d, _) <- con c
    subs args $ \vts -> do
      let (vs0, fts) = unzip vts
      (lid, h, ws) <- dataLayout info tag fts
      halves (zip fts vs0) $ \vs ->
        let (h', ws') = ((vs !!) <$> h, map (vs !!) ws)
         in if all constant vs then constBlock lid h' ws' >>= \a -> k a (TData d tys) else bindRhs (TData d tys) (RAlloc lid h' ws')
  Case e alts -> sub e $ \ve te -> case te of
    -- On an enum: a chain of comparisons with the scrutinee bound once.
    TInt _ -> do
      en <- newVar "%enum" te
      mapE (Bind en (RAtom ve)) $ expr info (M.insert "%enum" (en, te) env) (tests alts) k
    _ -> do
      let tys = case te of
            TData _ as -> as
            _ -> []
      bsWithTy <- forM alts $ \(c, xs, b) -> if c == "_" then defaultAlt b else do
        (tag, d, fields) <- con c
        let ps = M.findWithDefault [] d (iParams info)
            inst = substTy (M.fromList (zip ps tys)) M.empty
            fts = map inst fields
        when (length ps /= length tys) $ unsupported ("case on " ++ prettyTy te)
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
        (body, brTy) <- branch env' b
        body' <- fieldReads info read' (zip xs' fts) body
        pure ((lid, n, body'), brTy)
      let caseTy = case bsWithTy of (_, t) : _ -> t; [] -> TUnit
          bs = map fst bsWithTy
      x <- newVar "case" caseTy
      mapE (BindCase x ve (sortOn (\(t, _, _) -> t) bs)) $ k (AVar x) caseTy
    where
      -- ponytail: a linear chain of tests; a jump table if large enums show up in profiles.
      tests as = case as of
        [(_, _, b)] -> b
        ("_", _, b) : _ -> b
        (c, _, b) : rest ->
          let tag = maybe 0 (\(t, _, _) -> t) (M.lookup c (iCons info))
           in If (Prim Eq (Var "%enum") (IntLit u32 tag)) b (tests rest)
        [] -> UnitLit
      -- The default: last (no layout id is this high), so it is the branch that falls through
      -- without a test; its blocks have different sizes, so no reuse (-1 words).
      defaultAlt b = do
        (body, brTy) <- branch env b
        pure ((maxLayouts, -1, body), brTy)
  Box e -> sub e $ \v te -> k v (TBox te)
  Unbox e -> sub e $ \v te -> k v (case te of TBox t -> t; t -> t)
  Pair a b -> sub a $ \va ta -> sub b $ \vb tb -> do
    let ts = [ta, tb]
        pts = physical (iWord info) ts
    bm <- bitmap 0 (map isPtr pts)
    lid <- layoutId False (-1) (length pts) bm
    halves (zip ts [va, vb]) $ \vs ->
      if all constant vs then constBlock lid Nothing vs >>= \p -> k p (TPair ta tb) else bindRhs (TPair ta tb) (RAlloc lid Nothing vs)
  LetPair x y e b -> sub e $ \ve te -> do
    let (tx, tyy) = case te of
          TPair p q -> (p, q)
          _ -> (TUnit, TUnit)
    x' <- newVar x tx
    y' <- newVar y tyy
    (rest, r) <- expr info (M.insert x (x', tx) (M.insert y (y', tyy) env)) b k
    rest' <- fieldReads info (RField ve) [(x', tx), (y', tyy)] rest
    pure (rest', r)
  Cocase d tys bs -> do
    let obs = M.findWithDefault [] d (iObs info)
        ordered = [fromMaybe UnitLit (lookup o bs) | (o, _) <- obs]
        captured = [(v, ir, t) | v <- S.toList (S.unions (map freeVars ordered)), Just (ir, t) <- [M.lookup v env]]
        fvs = [ir | (_, ir, _) <- captured]
        base = length obs
        envB = M.fromList [(v, (ir, t)) | (v, ir, t) <- captured]
    is <- forM (zip obs ordered) $ \((o, _), e) -> do
      (body, _) <- branch envB e
      liftFun info (Fun (d ++ "." ++ o) ["%self"] base fvs (ptrsOf captured) True body)
    let envTs = physical (iWord info) [t | (_, _, t) <- captured]
    lid <- bitmap base (map isPtr envTs) >>= layoutId False (-1) (base + length envTs)
    bindRhs (TData d tys) (RCodata is fvs lid)
  Proj e o -> sub e $ \ve te -> case te of
    TData d tys
      | Just i <- elemIndex o (map fst (M.findWithDefault [] d (iObs info))) ->
          let resTy = case lookup o (M.findWithDefault [] d (iObs info)) of
                Just t -> substTy (M.fromList (zip (M.findWithDefault [] d (iParams info)) tys)) M.empty t
                Nothing -> TUnit
           in bindRhs resTy (RProj ve i)
    t -> lift (Left ("observation " ++ o ++ " on " ++ prettyTy t))
  -- Cells can't be handled: a load or a store, with no call.
  Perform "%cellLoad" a ->
    let r = maybe TUnit (\(_, _, rt) -> rt) (M.lookup "%cellLoad" (iOps info))
     in sub a $ \va _ -> bindRhs r (RCell va Nothing)
  Perform "%cellStore" (Pair a b) -> subs [a, b] $ \vts -> case map fst vts of
    [va, vb] -> bindRhs TUnit (RCell va (Just vb))
    _ -> lift (Left "a cell store: two words expected")
  Perform op (Pair a b) | op `elem` registerPairOps, Just (n, _, r) <- M.lookup op (iOps info) -> do
    lid <- bitmap 0 [False, False] >>= layoutId False (-1) 2
    subs [a, b] $ \vts -> case map fst vts of
      [va, vb] -> bindRhs r (RPerform2 n lid va vb)
      _ -> lift (Left ("operation " ++ op ++ ": two arguments expected"))
  Perform op a -> case M.lookup op (iOps info) of
    Just (n, _, r) -> sub a $ \va _ -> bindRhs r (RPerform n va)
    Nothing -> lift (Left ("unknown operation " ++ op))
  -- Clauses become closures in a frame pushed for the body and popped after it.
  Handle _ body cs -> clauses cs []
    where
      clauses [] acc = do
        lid <- bitmap 0 (False : False : concat [[False, True] | _ <- acc]) >>= layoutId False (-1) (2 + 2 * length acc)
        fr <- newVar "frame" (TData "%frame" [])
        mapE (Bind fr (RPushHandler (reverse acc) lid)) $ expr info env body $ \v tv -> do
          u <- newVar "pop" TUnit
          mapE (Bind u (RPopHandler (AVar fr))) $ k v tv
      clauses ((op, x, e) : more) acc = case M.lookup op (iOps info) of
        Just (n, ta, _) -> closure False x ta e $ \cv _ -> clauses more ((n, cv) : acc)
        Nothing -> lift (Left ("unknown operation " ++ op))
  _ -> unsupported (takeWhile (/= ' ') (show tm))
  where
    mapE f = fmap (\(e', r) -> (f e', r))
    sub e = expr info env e
    subs es kk = go es []
      where
        go [] acc = kk (reverse acc)
        go (e : rest) acc = sub e $ \v t -> go rest ((v, t) : acc)

    branch env' e = expr info env' e (\a t -> pure (Ret a, t))

    primResTy Eq _ = TBool
    primResTy Lt _ = TBool
    primResTy (Arith Optional _) t = TData "Option" [t]
    primResTy _ t = t

    -- ponytail: f64 on 32-bit targets would take two words like i64; add it when one needs floats.
    noFloat32 = when (iWord info == 32) (unsupported "f64 on a 32-bit target")

    bindRhs rty rhs = do
      x <- newVar "t" rty
      modify' (\s -> s {lsLocs = maybe id (M.insert x) (lsPos s) (lsLocs s)})
      mapE (Bind x rhs) $ k (AVar x) rty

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
              mapE (\rest -> Bind lo (RConv u32 v) (Bind sh (RPrim (Bits Shr) it v (AInt 32)) (Bind hi (RConv u32 (AVar sh)) rest))) $
                go more ([AVar lo, AVar hi] : acc)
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
    closure lin x t b kk = do
      let captured = [(v, ir, vt) | v <- S.toList (S.delete x (freeVars b)), Just (ir, vt) <- [M.lookup v env]]
          fvs = [ir | (_, ir, _) <- captured]
      x' <- newVar x t
      let env' = M.insert x (x', t) (M.fromList [(v, (ir, vt)) | (v, ir, vt) <- captured])
      (body, retTy) <- branch env' b
      i <- liftFun info (Fun ("λ" ++ x) [x'] 1 fvs (ptrsOf captured) True body)
      let envTs = physical (iWord info) [vt | (_, _, vt) <- captured]
      lid <- bitmap 1 (map isPtr envTs) >>= layoutId False (-1) (1 + length envTs)
      let fnTy = (if lin then TLFun else TFun) t S.empty retTy
      c <- newVar "clo" fnTy
      mapE (Bind c (RClosure i fvs lid)) $ kk (AVar c) fnTy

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
-- | Pointer-free-variable annotated expression for O(N) refcounting.
-- | Tail recursion modulo cons: a function that puts its own call's result straight into the
-- block it returns, @x :: f rest@, becomes a loop. The block is allocated first, with that
-- word open, and a copy of the function, @f/into@, takes it as one more parameter: it stores
-- its result there and returns nothing, so its own such calls are tail calls. The function
-- itself does the first step and returns the block. Runs after reference counting: the open
-- word is never read before it is filled, and a panic ends the program.
--
-- Only when nothing comes between the call and the allocation, and all of the function's open
-- words have the same index (the callee fills word k of whatever block it gets).
-- ponytail: not for packed layouts (two or more pointers, so trees), whose words are offsets.
holes :: M.Map (Integer, Int, Integer) Integer -> M.Map Int Fun -> M.Map Int Fun
holes layouts funs = M.union (M.fromList (concat [[(i, f'), (n, g)] | (n, (i, f, k)) <- zip [next ..] able, let (f', g) = divide n i f k])) funs
  where
    next = maybe 0 ((+ 1) . fst) (M.lookupMax funs)
    able =
      [ (i, f, k)
      | (i, f) <- M.toList funs
      , null (funEnv f)
      , not (funDropsSelf f)
      , length (funParams f) <= 6 -- the registers for arguments are seven
      , k : ks <- [sites i (funBody f)]
      , all (== k) ks
      ]
    packed = S.fromList [lid | ((_, n, bm), lid) <- M.toList layouts, isJust (packedFrom bm n)]
    -- The arguments of the call, the open word and the allocation with it open.
    site i e = case e of
      Bind t (RCallKnown j as) (Bind c rhs (Ret (AVar c')))
        | i == j, c == c', Just (lid, ws, make) <- allocation rhs, lid `S.notMember` packed
        , [k] <- [n | (n, a) <- zip [0 :: Int ..] ws, a == AVar t] ->
            Just (as, k, c, make [if a == AVar t then AInt 0 else a | a <- ws])
      _ -> Nothing
    allocation rhs = case rhs of
      RAlloc lid h ws -> Just (lid, ws, RAlloc lid h)
      RAllocAt tok lid h ws -> Just (lid, ws, RAllocAt tok lid h)
      _ -> Nothing
    sites i e | Just (_, k, _, _) <- site i e = [k]
    sites i e = case e of
      Ret _ -> []
      Bind _ _ rest -> sites i rest
      BindIf x _ a b (Ret (AVar y)) | x == y -> sites i a ++ sites i b
      BindIf _ _ _ _ rest -> sites i rest
      BindCase x _ bs (Ret (AVar y)) | x == y -> concat [sites i b | (_, _, b) <- bs]
      BindCase _ _ _ rest -> sites i rest
      Dup _ rest -> sites i rest
      Drop _ _ rest -> sites i rest
      DropReuse _ _ _ rest -> sites i rest
    divide n i f k =
      ( f {funBody = inTail first (funBody f)}
      , f {funName = funName f ++ "/into", funParams = funParams f ++ [dst], funBody = inTail next' (funBody f)}
      )
      where
        dst = "%dst"
        first e = (\(as, _, c, alloc) -> Bind c alloc (Bind "%filled" (RCallKnown n (as ++ [AVar c])) (Ret (AVar c)))) <$> site i e
        next' e = case (site i e, e) of
          (Just (as, _, c, alloc), _) -> Just (Bind c alloc (fill (AVar c) (loop (as ++ [AVar c]))))
          (_, Bind x (RCallKnown j as) (Ret (AVar y))) | x == y, i == j -> Just (loop (as ++ [AVar dst]))
          (_, Ret a) -> Just (fill a (Ret (AInt 0)))
          _ -> Nothing
        loop as = Bind "%filled" (RCallKnown n as) (Ret (AVar "%filled"))
        fill a = Bind "%stored" (RSetField (AVar dst) k a)
    -- Rewrite the expressions in tail position that @f@ knows.
    inTail f = go
      where
        go e | Just e' <- f e = e'
        go e = case e of
          Ret _ -> e
          Bind x rhs rest -> Bind x rhs (go rest)
          BindIf x c a b (Ret (AVar y)) | x == y -> BindIf x c (go a) (go b) (Ret (AVar y))
          BindIf x c a b rest -> BindIf x c a b (go rest)
          BindCase x s bs (Ret (AVar y)) | x == y -> BindCase x s [(t, w, go b) | (t, w, b) <- bs] (Ret (AVar y))
          BindCase x s bs rest -> BindCase x s bs (go rest)
          Dup v rest -> Dup v (go rest)
          Drop v m rest -> Drop v m (go rest)
          DropReuse v m t rest -> DropReuse v m t (go rest)

data AExpr
  = ARet !Atom !(S.Set String)
  | ABind !String !Rhs AExpr !(S.Set String)
  | ABindIf !String !Atom AExpr AExpr AExpr !(S.Set String)
  | ABindCase !String !Atom [(Integer, Int, AExpr)] AExpr !(S.Set String)
  | AOther !Expr !(S.Set String)

afv :: AExpr -> S.Set String
afv e = case e of
  ARet _ s -> s
  ABind _ _ _ s -> s
  ABindIf _ _ _ _ _ s -> s
  ABindCase _ _ _ _ s -> s
  AOther _ s -> s

refcount :: (Integer -> [Atom] -> Int) -> S.Set String -> Sigs -> Maybe [Bool] -> Fun -> Fun
refcount blockWords ptrs sigs sig f = f {funBody = evalState (go owned0 keep0 M.empty (annotate (funBody f))) 0}
  where
    isP v = v `S.member` ptrs
    borrowedPs = [p | (p, True) <- zip (funParams f) (fromMaybe [] sig)]
    owned0 = S.fromList (filter isP (funParams f ++ funEnvPtrs f)) S.\\ S.fromList borrowedPs
    keep0 = S.fromList borrowedPs
    consumed = consumedIn sigs
    borrowed = borrowedIn sigs

    ptrSet vs = S.fromList (filter isP vs)

    -- Single bottom-up O(N) pass computing pointer variables referenced in each subtree.
    annotate :: Expr -> AExpr
    annotate e = case e of
      Ret a -> ARet a (ptrSet (atomVars a))
      Bind x rhs rest ->
        let rest' = annotate rest
            here = ptrSet (consumedIn M.empty rhs ++ borrowedIn M.empty rhs)
         in ABind x rhs rest' (here <> afv rest')
      BindIf x c a b rest ->
        let a' = annotate a
            b' = annotate b
            rest' = annotate rest
         in ABindIf x c a' b' rest' (ptrSet (atomVars c) <> afv a' <> afv b' <> afv rest')
      BindCase x s brs rest ->
        let brs' = [(t, w, annotate b) | (t, w, b) <- brs]
            rest' = annotate rest
         in ABindCase x s brs' rest' (ptrSet (atomVars s) <> S.unions [afv b | (_, _, b) <- brs'] <> afv rest')
      Dup v rest -> AOther e (S.insert v (afv (annotate rest)))
      Drop v _ rest -> AOther e (S.insert v (afv (annotate rest)))
      DropReuse v _ _ rest -> AOther e (S.insert v (afv (annotate rest)))

    go :: S.Set String -> S.Set String -> M.Map String Int -> AExpr -> State Int Expr
    go scope keep reuse ae = case ae of
      ARet a _ -> do
        let used = filter isP (atomVars a)
            drops = [v | v <- S.toList scope, v `S.notMember` keep, v `notElem` used]
            dups = [v | v <- used, v `S.member` keep]
        pure (foldr (`Drop` 0) (foldr Dup (Ret a) dups) drops)
      ABind x rhs rest _ -> do
        let cons = filter isP (consumed rhs)
            bor = filter isP (borrowed rhs)
            live = afv rest <> keep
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
      ABindIf x c a b rest _ -> do
        let keepBr = afv rest <> keep
        a' <- go scope keepBr reuse a
        b' <- go scope keepBr reuse b
        rest' <- go (S.intersection scope keepBr <> pointer x) keep reuse rest
        pure (BindIf x c a' b' rest')
      ABindCase x s brs rest _ -> do
        let keepBr = afv rest <> keep
            reusable w = case s of
              AVar v | isP v, v `S.notMember` keepBr -> M.insert v w reuse
              _ -> reuse
        brs' <- forM brs $ \(tag, w, body) -> (tag,w,) <$> go scope keepBr (reusable w) body
        rest' <- go (S.intersection scope keepBr <> pointer x) keep reuse rest
        pure (BindCase x s brs' rest')
      AOther e _ -> pure e -- Dup/Drop only appear after this pass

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
    -- Precompute per-function invariant facts once outside the fixpoint loop.
    candInfo =
      [ (i, funParams f, baseOwned f, knownCallsOf (funBody f))
      | (i, f) <- M.toList funs
      , M.member i start
      ]
    baseOwned f =
      let body = funBody f
          rs = rhss body
          directConsumed = S.fromList (concat [consumedIn M.empty r | r <- rs, not (isCallKnown r)] ++ rets body)
          used = directConsumed <> reusedScrutinees blockWords body
       in S.fromList [k | (k, p) <- zip [0 :: Int ..] (funParams f), p `S.member` used]
    isCallKnown RCallKnown {} = True
    isCallKnown _ = False
    knownCallsOf body = [(j, as) | RCallKnown j as <- rhss body]

    tailCallers =
      [ (mi, funParams f, fieldEdges (funBody f), tcs)
      | (mi, f) <- (Nothing, mainF) : [(Just i, f) | (i, f) <- M.toList funs, i `S.member` reachable]
      , let tcs = tailCalls (funBody f)
      , not (null tcs)
      ]
    -- Names are unique and subExprs lists bindings before their uses: one ordered pass.
    fieldEdges body =
      [ (x, a)
      | ex <- subExprs body
      , (x, a) <- case ex of
          Bind x (RField (AVar a) _) _ | x `S.member` ptrs -> [(x, a)]
          Bind x (RRel (AVar a) _) _ | x `S.member` ptrs -> [(x, a)]
          _ -> []
      ]

    fixpoint sigs = let sigs' = step sigs in if sigs' == sigs then sigs else fixpoint sigs'
    step sigs = M.mapWithKey (\i bs -> [b && (i, k) `S.notMember` owned | (k, b) <- zip [0 :: Int ..] bs]) sigs
      where
        owned = S.fromList (concatMap ownedHere candInfo ++ concatMap tailOwned tailCallers)
        ownedHere (i, ps, base, kcalls) =
          let callCons = S.fromList [v | (j, as) <- kcalls, (AVar v, False) <- zip as (M.findWithDefault [] j sigs ++ repeat False)]
           in [(i, k) | (k, p) <- zip [0 :: Int ..] ps, k `S.member` base || p `S.member` callCons]
        -- The caller's own borrowed parameters may be passed on in a tail call, and so may the
        -- pointer fields read from them (refcount keeps those too: nothing to drop after the
        -- call); owned values not.
        tailOwned (mi, ps, edges, tcs) =
          let bor0 = S.fromList [p | Just bs <- [mi >>= (`M.lookup` sigs)], (p, True) <- zip ps bs]
              bor = foldl (\s (x, a) -> if a `S.member` s then S.insert x s else s) bor0 edges
           in [(j, k) | (j, as) <- tcs, (k, AVar v) <- zip [0 :: Int ..] as, v `S.member` ptrs, v `S.notMember` bor]

-- | The functions main (or an interrupt handler) can reach, by calls or through closures and static blocks.
reachableFuns :: M.Map Int Fun -> [(Int, String, [Int])] -> Fun -> S.Set Int
reachableFuns funs statics mainF = go S.empty ([i | (i, fn) <- M.toList funs, isHandler (funName fn)] ++ calls mainF)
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
  RSetField a _ b -> [a, b]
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
