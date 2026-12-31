-- | Code generator: the lowered IR ("Keel.Lower") → Apple ARM64 assembly (Mach-O), assembled
-- and linked with the system @cc@ (notes.md §12, §17).
--
-- Deliberately simple: every variable lives in a stack slot and values pass through scratch
-- registers x9–x17, so nothing needs saving across calls.
-- A call in tail position reuses the frame, and a function calling itself there jumps back
-- to where it stores its arguments, so loops written as tail recursion are loops.
--
-- Conventions: every function is called with its closure (or codata block) in x0 and its
-- argument in x1, both owned, and returns an owned result in x0. Heap blocks carry a header
-- word at offset -8 (reference count, size, tag, pointer map) and are recycled through free lists
-- (spec/memory.md). Panics exit with status 101 after flushing stdout.
module Keel.AArch64 (compileNative, constData, compileNativeWith, compileNativeWithReuse, compileNativeMonoWith, compileNativeMonoOpts, compileNativeMonoObjOpts, emitProgram, emitProgramLines, emitProgramItems, prepare, prepareAt, prepareMonoAt, prepareMonoOpts, LayoutIndex, layoutIndex, keyOf, keyOfIdx, performedOps, pruneRuntime, runtimeBegin, runtimeEnd, bound, uses, printerTypes, dataOf, header, heapSize, maxSmall, Loc (..), allocate, template, templateIdx, tailRetCount, Reduction (..), reduction) where

import Control.Monad (forM_, unless, when)
import Control.Monad.Trans.State.Strict (State, execState, gets, modify')
import Data.Bits (shiftL, shiftR, xor, (.&.), (.|.))
import Data.Char (isAlphaNum)
import Data.Int (Int32)
import Data.IntMap.Strict qualified as IM
import Data.List (elemIndex, isPrefixOf, isSuffixOf, nub, sortOn)
import Data.ByteString qualified as B
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Maybe (fromMaybe, isNothing, listToMaybe)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Word (Word16, Word64, Word8)
import Numeric (showOct)
import Keel.AArch64.Encode (AInst (..), AsmItem (..), Reg, Sec (..), cCS, cEQ, cGE, cGT, cHI, cHS, cLO, cLT, cMI, cNE, cVS, forceAsmItem, itemKeelRef, renderAsmItem)
import Keel.Asm qualified as K
import Keel.Fold (fold)
import Keel.Lower
import Keel.MachO (assembleMachOItems)
import Keel.Par (parMapChunks)
import Keel.ParRuntime (ParAsm (..), ctxSize, emitParRuntime, maxWorkers)
import Keel.Runtime qualified as R
import Keel.Range (ranges, stepLast)
import Keel.Mono (compileFromMono, typecheck)
import Keel.Opt (foldConstants)
import Keel.Syntax

-- | The whole pipeline: check, elaborate, monomorphize, lower, emit.
compileNative :: Program -> Either String String
compileNative = compileNativeWith False

-- | With @debug@, the assembly carries a line table (.file/.loc) for @cc -g@.
compileNativeWith :: Bool -> Program -> Either String String
compileNativeWith debug = compileNativeWithReuse debug True

-- | Test/benchmark control: debug information, then inline full-field reuse. Disabling
-- reuse specialization retains the same lowering, ownership decisions and runtime helper.
compileNativeWithReuse :: Bool -> Bool -> Program -> Either String String
compileNativeWithReuse debug reuse p = do
  (decls, t, lp) <- prepareWith debug p
  pure (emitProgramWithReuse reuse decls t lp)

-- | Emit native assembly from an already-optimized, checked monomorphic program and @main@'s type.
compileNativeMonoWith :: Bool -> Bool -> Program -> Ty -> Either String String
compileNativeMonoWith debug reuse = compileNativeMonoOpts debug True reuse

-- | Same as 'compileNativeMonoWith', with an explicit @opt@ flag (@False@ for @-O0@).
compileNativeMonoOpts :: Bool -> Bool -> Bool -> Program -> Ty -> Either String String
compileNativeMonoOpts debug opt reuse checked t = do
  (decls, t', lp) <- prepareMonoOpts 64 debug opt checked t
  pure (emitProgramWithReuse reuse decls t' lp)

-- | Directly assemble a monomorphic program to a 64-bit ARM64 Mach-O @.o@ 'B.ByteString'.
compileNativeMonoObjOpts :: Bool -> Bool -> Bool -> Program -> Ty -> Either String B.ByteString
compileNativeMonoObjOpts debug opt reuse checked t = do
  (decls, t', lp) <- prepareMonoOpts 64 debug opt checked t
  assembleMachOItems (emitProgramItems reuse decls t' lp)

-- | The target-independent part of every back end: the core pipeline and lowering. Returns
-- the declarations (with built-ins), @main@'s type, and the lowered program.
prepare :: Program -> Either String ([Decl], Ty, LProg)
prepare = prepareAt 64 False

prepareWith :: Bool -> Program -> Either String ([Decl], Ty, LProg)
prepareWith = prepareAt 64

-- | For a word size in bits (64, or 32 for the 32-bit targets), with debug information or not.
prepareAt :: Int -> Bool -> Program -> Either String ([Decl], Ty, LProg)
prepareAt word debug p = do
  (checked, t, _) <- either (Left . show) Right (typecheck p >>= compileFromMono debug)
  prepareMonoAt word debug checked t

-- | Target-independent lowering from an already-optimized, checked monomorphic program.
prepareMonoAt :: Int -> Bool -> Program -> Ty -> Either String ([Decl], Ty, LProg)
prepareMonoAt word debug = prepareMonoOpts word debug True

-- | Target-independent lowering with explicit @opt@ control (@-O0@ skips constant folding,
-- range analysis and what builds on it, and identical code folding).
prepareMonoOpts :: Int -> Bool -> Bool -> Program -> Ty -> Either String ([Decl], Ty, LProg)
prepareMonoOpts word debug opt checked t = do
  let mono = (if opt then foldConstants else id) (resolveWord word checked)
  lp <- (if not opt then id else (if debug then id else fold) . stepLast . ranges) <$> lower word mono
  let Program decls _ = mono
  pure (optionDecl : decls, resolveTyWord word t, lp)

heapSize :: Integer
heapSize = 64 * 1024 * 1024

-- | The native heap: address space only (zero-fill pages are mapped when first touched), so
-- it can be far larger than heapSize, which sizes the freestanding targets' RAM. Under 16 GB:
-- a packed slot ((child - block) / 8 in 32 bits) reaches ±16 GB, from any heap block to any
-- other and to the static blocks just below the heap.
nativeHeapSize :: Integer
nativeHeapSize = 15 * 1024 * 1024 * 1024

-- | Blocks of up to this many payload words are recycled through free lists.
maxSmall :: Int
maxSmall = 64

-- | gsLocs: the line-table row (file number, line, column) for variables bound by a
-- positioned computation; empty unless the program kept positions (debug builds).
data GS = GS
  { gsLabel :: !Int
  , gsPrefix :: !String
  , gsItems :: [AsmItem]
  , gsStrings :: !(M.Map String String)
  , gsLocs :: !(M.Map String (Int, Int, Int))
  , gsNullary :: !(S.Set Integer)
  , gsLayouts :: !(M.Map (Integer, Int, Integer) Integer)
  , gsLayoutIdx :: !LayoutIndex
  , gsStubs :: !(M.Map String String)
  , gsCold :: [G ()] -- ^ rarely taken paths, emitted after the function (last first)
  , gsPar :: !Bool
  }

type G = State GS

emitItem :: AsmItem -> G ()
emitItem it = modify' (\s -> s {gsItems = it : gsItems s})

inst :: AInst -> G ()
inst = emitItem . AInst

emitLabel :: String -> G ()
emitLabel = emitItem . ALabel

line :: String -> G ()
line = emitItem . ARaw

ins :: String -> G ()
ins i = line ("\t" ++ i)

parseXReg :: String -> Reg
parseXReg "xzr" = 31
parseXReg "sp" = 31
parseXReg ('x' : ds) = read ds
parseXReg r = error ("parseXReg: " ++ r)

newLabel :: G String
newLabel = do
  n <- gets gsLabel
  pfx <- gets gsPrefix
  modify' (\s -> s {gsLabel = n + 1})
  pure (pfx ++ show n)

-- | Intern a C string and return its label.
str :: String -> G String
str s = do
  m <- gets gsStrings
  case M.lookup s m of
    Just l -> pure l
    Nothing -> do
      let l = "_keel_s" ++ show (M.size m)
      modify' (\st -> st {gsStrings = M.insert s l m})
      pure l

-- | printf a constant string (no arguments).
printStr :: String -> G ()
printStr s = do
  l <- str (concatMap (\c -> if c == '%' then "%%" else [c]) s)
  addressR 0 l
  inst (ABl "_printf")

-- | Emit a program whose @main@ has type @mainTy@.
emitProgram :: [Decl] -> Ty -> LProg -> String
emitProgram = emitProgramWithReuse True

emitProgramWithReuse :: Bool -> [Decl] -> Ty -> LProg -> String
emitProgramWithReuse reuse decls mainTy lp = unlines (emitProgramLines reuse decls mainTy lp)

emitProgramLines :: Bool -> [Decl] -> Ty -> LProg -> [String]
emitProgramLines reuse decls mainTy lp = map renderAsmItem (emitProgramItems reuse decls mainTy lp)

emitProgramItems :: Bool -> [Decl] -> Ty -> LProg -> [AsmItem]
emitProgramItems reuse decls mainTy lp@(LProg funs statics mainF locs layouts consts _) =
  pruneRuntimeItems (reverse (gsItems (execState gen (GS 0 "Lk" [] M.empty rows funNullary layouts lIdx M.empty [] par))))
  where
    lIdx = layoutIndex layouts
    par = usesParallel lp
    printers = printerTypes decls mainTy
    files = dedup [f | (f, _, _) <- M.elems locs]
    rows = M.map (\(f, l, c) -> (maybe 0 (+ 1) (elemIndex f files), l, c)) locs
    -- Compile every function in parallel (register allocation + instruction selection).
    forceItems [] = ()
    forceItems (x : xs) = forceAsmItem x `seq` forceItems xs
    funEmitted =
      parMapChunks
        (\(its, ns) -> forceItems its `seq` S.size ns `seq` ())
        (\(i, f) ->
          let st = execState (withStubs (emitFun reuse ("_kf_" ++ show i) f)) (GS 0 ("Lk" ++ show i ++ "_") [] M.empty rows S.empty layouts lIdx M.empty [] par)
           in (gsItems st, gsNullary st))
        (M.toAscList funs)
    funNullary = S.unions (map snd funEmitted)
    gen = do
      emitItem (ASec SecText)
      forM_ (zip [1 :: Int ..] files) $ \(n, f) -> ins (".file " ++ show n ++ " " ++ show f)
      forM_ funEmitted $ \(its, _) -> modify' (\s -> s {gsItems = its ++ gsItems s})
      withStubs (emitFun reuse "_kf_main" mainF)
      -- The runtime has no Keel source: line 0.
      unless (null files) $ ins ".loc 1 0 0"
      withStubs (emitEntry (enumsOf decls) printers mainTy)
      forM_ (M.toList printers) $ \(_, (t, lbl)) -> withStubs (emitPrinter decls printers lbl t)
      line runtimeBegin
      emitRuntime (performedOps (mainF : M.elems funs))
      line runtimeEnd
      emitItem (ASec SecData)
      emitItem (AAlign 3)
      forM_ statics $ \(i, name, fs) -> do
        emitItem (AQuadComment 0x80000000 "header: immortal")
        emitItem (ALabelComment ("_kc_" ++ show i) ("static block of " ++ name))
        forM_ fs $ \f -> emitItem (AQuadSym ("_kf_" ++ show f) 0)
      tags <- gets gsNullary
      forM_ (S.toList tags) $ \t -> do
        emitItem (AQuadComment (fromIntegral ((countUnit .|. templateIdx lIdx t) .|. 0x80000000)) ("header: immortal, layout " ++ show t))
        emitItem (ALabelComment ("_kn_" ++ show t) "every constructor without fields with this layout")
      mapM_ emitItem (constDataItems layouts consts)
      layoutTable layouts
      emitLabel "_keel_heap_ptr"
      emitItem (AQuadSym "_keel_heap" 0)
      emitItem (AQuadSym "_keel_heap" (fromIntegral nativeHeapSize))
      -- The lowest open arena's start; all ones while none is open. And the innermost one.
      emitLabel "_keel_arena_base"
      emitItem (AQuad (fromIntegral (-1 :: Int)))
      emitLabel "_keel_arena_top"
      emitItem (AQuad 0)
      emitLabel "_keel_fl"
      emitItem (AQuadSym "_keel_freelists" 0)
      emitLabel "_keel_cells" -- one word per cell element (Keel.Syntax.cellSlots)
      mapM_ (\v -> emitItem (AQuad (fromIntegral v))) (cellInits decls)
      line ("\t.zerofill __DATA,__bss,_keel_freelists," ++ show (8 * (maxSmall + 1 + numLargeBins)) ++ ",3")
      line ("\t.zerofill __DATA,__bss,_keel_nofree," ++ show (8 * (maxSmall + 1 + numLargeBins)) ++ ",3")
      line "\t.zerofill __DATA,__bss,_keel_stats,32,3"
      line "\t.zerofill __DATA,__bss,_keel_handlers,8,3"
      when par $ do
        emitLabel "_keel_global_heap_ptr"
        emitItem (AQuadSym "_keel_heap" 0)
        emitLabel "_keel_global_heap_end"
        emitItem (AQuadSym "_keel_heap" (fromIntegral nativeHeapSize))
        emitItem (AAlign 4)
        emitLabel "_keel_main_ctx"
        emitItem (AQuad 0)
        emitItem (AQuad 0)
        emitItem (AQuad (fromIntegral (-1 :: Int)))
        emitItem (AQuad 0)
        emitItem (AQuadSym "_keel_main_ctx" 80)
        emitItem (AQuad 0)
        ins (".zero " ++ show (ctxSize - 48))
        line "\t.zerofill __DATA,__bss,_keel_pool_mu,64,3"
        line "\t.zerofill __DATA,__bss,_keel_pool_cv,64,3"
        line "\t.zerofill __DATA,__bss,_keel_pool_done_cv,64,3"
        line "\t.zerofill __DATA,__bss,_keel_pool_head,8,3"
        line "\t.zerofill __DATA,__bss,_keel_pool_stop,8,3"
        line "\t.zerofill __DATA,__bss,_keel_pool_nworkers,8,3"
        line ("\t.zerofill __DATA,__bss,_keel_pool_tids," ++ show (8 * (maxWorkers + 1)) ++ ",3")
        line ("\t.zerofill __DATA,__bss,_keel_worker_ctxs," ++ show (ctxSize * (maxWorkers + 1)) ++ ",4")
      -- Last, so the runtime's other data stays within adrp's ±4 GB of the code.
      line ("\t.zerofill __DATA,__bss,_keel_heap," ++ show nativeHeapSize ++ ",4")
      emitItem (ASec SecCstring)
      strs <- gets gsStrings
      forM_ (M.toList strs) $ \(s, l) -> line (l ++ ":\t.asciz " ++ show s)
      case files of
        f : _ -> debugInfo f ([("_kf_" ++ show i, funName fn) | (i, fn) <- M.toList funs] ++ [("_kf_main", "main")])
        [] -> pure ()

-- | The built-in operations a program performs (the runtime leaves out the others).
performedOps :: [Fun] -> S.Set Int
performedOps fs = S.fromList (concat [op r | f <- fs, Bind _ r _ <- subExprs (funBody f)])
  where
    op r = case r of
      RPerform n _ -> [n]
      RPerform2 n _ _ _ -> [n]
      _ -> []

-- | The lines between these hold the runtime; 'pruneRuntime' takes them out.
runtimeBegin, runtimeEnd :: String
runtimeBegin = "@runtime"
runtimeEnd = "@end runtime"

-- | Keep only the runtime functions the program can reach: a function starts at an alignment
-- line followed by its @_keel_…:@ label, and is kept if a kept line names it (the code outside
-- the runtime, its data, the functions kept). One that doesn't end in a jump, return or exit
-- falls through into the next, which is kept with it. All three back ends lay out their
-- runtime this way.
pruneRuntime :: [String] -> [String]
pruneRuntime ls = case break (== runtimeBegin) ls of
  (before, _ : rest) | (rtBody, _ : after) <- break (== runtimeEnd) rest ->
    let (prefix, fs) = upToFunction rtBody
        blocks = functions fs
        blockMap = M.fromList blocks
        nextBlock = M.fromList (zip (map fst blocks) (drop 1 (map fst blocks)))
        roots = refs (before ++ prefix ++ after)
        keep = grow roots
        grow seen =
          let seen' = seen <> S.unions [refs b <> fallsInto n | (n, b) <- blocks, n `S.member` seen]
           in if seen' == seen then seen else grow seen'
        fallsInto n = case (M.lookup n nextBlock, M.lookup n blockMap) of
          (Just m, Just b) | not (ends b) -> S.singleton m
          _ -> S.empty
     in before ++ prefix ++ concat [b | (n, b) <- blocks, n `S.member` keep] ++ after
  _ -> ls
  where
    functions xs = case xs of
      a : l : more | Just n <- label l -> let (b, rest) = upToFunction more in (n, a : l : b) : functions rest
      _ -> []
    upToFunction xs = case xs of
      a : l : _ | isAlign a, Just _ <- label l -> ([], xs)
      l : _ | l == runtimeEnd -> ([], [])
      x : more -> let (b, rest) = upToFunction more in (x : b, rest)
      [] -> ([], [])
    isAlign l = "\t.p2align" `isPrefixOf` l
    label l = case break (== ':') l of
      (n, ':' : _) | "_keel_" `isPrefixOf` n -> Just n
      _ -> Nothing
    refs = S.fromList . concatMap symbols
    symbols l = case dropWhile (/= '_') l of
      [] -> []
      s | "_keel_" `isPrefixOf` s -> let (n, rest) = span (\c -> isAlphaNum c || c == '_') s in n : symbols rest
        | otherwise -> symbols (drop 1 s)
    -- The last instruction (not a label or a directive; comments cut) leaves the function.
    ends b = case reverse [w | x <- b, w@(op : _) <- [words (takeWhile (/= '/') (takeWhile (/= '#') x))], not (":" `isSuffixOf` op), not ("." `isPrefixOf` op)] of
      (op : args) : _ -> op `elem` ["ret", "b", "br", "jmp", "j", "jr", "tail"] || (op `elem` ["bl", "call"] && any (`elem` ["_exit", "exit", "_keel_exit"]) args)
      _ -> False

-- | Fast 'pruneRuntime' over typed 'AsmItem's: inspects symbol fields of 'AInst'/'AQuadSym'
-- in O(1) without scanning strings for every instruction in the program.
pruneRuntimeItems :: [AsmItem] -> [AsmItem]
pruneRuntimeItems its = case break (== ARaw runtimeBegin) its of
  (before, _ : rest) | (rtBody, _ : after) <- break (== ARaw runtimeEnd) rest ->
    let (prefix, fs) = upToFunction rtBody
        blocks = functions fs
        blockMap = M.fromList blocks
        nextBlock = M.fromList (zip (map fst blocks) (drop 1 (map fst blocks)))
        roots = refsItems before <> refsItems prefix <> refsItems after
        keep = grow roots
        grow seen =
          let seen' = seen <> S.unions [refsItems b <> fallsInto n | (n, b) <- blocks, n `S.member` seen]
           in if seen' == seen then seen else grow seen'
        fallsInto n = case (M.lookup n nextBlock, M.lookup n blockMap) of
          (Just m, Just b) | not (endsItems b) -> S.singleton m
          _ -> S.empty
     in before ++ prefix ++ concat [b | (n, b) <- blocks, n `S.member` keep] ++ after
  _ -> its
  where
    functions xs = case xs of
      a : l : more | isAlign a, Just n <- label l -> let (b, rest) = upToFunction more in (n, a : l : b) : functions rest
      _ -> []
    upToFunction xs = case xs of
      a : l : _ | isAlign a, Just _ <- label l -> ([], xs)
      ARaw l : _ | l == runtimeEnd -> ([], [])
      x : more -> let (b, rest) = upToFunction more in (x : b, rest)
      [] -> ([], [])
    isAlign (AAlign _) = True
    isAlign (ARaw l) = "\t.p2align" `isPrefixOf` l
    isAlign _ = False
    label (ALabel n) | "_keel_" `isPrefixOf` n = Just n
    label (ALabelComment n _) | "_keel_" `isPrefixOf` n = Just n
    label (ARaw l) = case break (== ':') l of
      (n, ':' : _) | "_keel_" `isPrefixOf` n -> Just n
      _ -> Nothing
    label _ = Nothing
    refsItems = foldl' addRef S.empty
    addRef !acc it = case it of
      ARaw s -> foldl' (flip S.insert) acc (symbols s)
      _ -> case itemKeelRef it of
        Just sym -> S.insert sym acc
        Nothing -> acc
    symbols l = case dropWhile (/= '_') l of
      [] -> []
      s | "_keel_" `isPrefixOf` s -> let (n, rest) = span (\c -> isAlphaNum c || c == '_') s in n : symbols rest
        | otherwise -> symbols (drop 1 s)
    endsItems b = go (reverse b)
      where
        go [] = False
        go (x : xs) = case x of
          AInst i -> case i of
            ARet -> True
            AB _ -> True
            ABr False _ -> True
            ABl s -> s `elem` ["_exit", "exit", "_keel_exit"]
            _ -> False
          ARaw s -> case words (takeWhile (/= '/') (takeWhile (/= '#') s)) of
            op : args | not (":" `isSuffixOf` op), not ("." `isPrefixOf` op) ->
              op `elem` ["ret", "b", "br", "jmp", "j", "jr", "tail"]
                || (op `elem` ["bl", "call"] && any (`elem` ["_exit", "exit", "_keel_exit"]) args)
            _ -> go xs
          _ -> go xs

-- | Order-preserving O(N log N) deduplication.
dedup :: (Ord a) => [a] -> [a]
dedup = go S.empty
  where
    go _ [] = []
    go seen (x : xs)
      | x `S.member` seen = go seen xs
      | otherwise = x : go (S.insert x seen) xs

-- Functions -------------------------------------------------------------------------------

-- | Register allocation (M4): callee-saved registers, by graph colouring. Variables that are
-- live at the same time get different registers; most-used first, and a variable passed to a
-- self tail call prefers its parameter's register, so the back edge moves nothing. The rest
-- live in 8-byte stack slots. Every callee preserves these registers (Keel functions save what
-- they use; the runtime and the C library never touch them), so values survive calls.
-- Returns the locations, the (register, save offset) pairs and the frame size; the save area
-- follows the slots.
--
-- A register is written only after the instructions computing its value have read their
-- operands, or a variable could share one with an operand that dies there.
allocate :: [String] -> Fun -> [String] -> (M.Map String Loc, [(String, Int)], Int)
allocate calleeSaved (Fun _ params _ env _ _ body) vars0 =
  (M.fromList ([(v, InReg r) | (v, r) <- M.toList colours] ++ zip spilled (map InSlot [0 ..])), saved, frame)
  where
    vars = dedup vars0
    counts = M.fromListWith (+) [(v, 1 :: Int) | v <- uses body ++ params ++ env]
    conflicts = interference (params ++ env) body
    -- Arguments of self tail calls: the parameter each would like to share a register with.
    prefs = M.fromListWith (++) (concat [[(a, [p]), (p, [a])] | Bind x (RCallKnown _ as) (Ret (AVar y)) <- subExprs body, x == y, length as == length params, (p, AVar a) <- zip params as])
    colours = foldl colour M.empty (sortOn (\v -> negate (M.findWithDefault 0 v counts)) vars)
    colour done v =
      let taken = S.fromList [r | w <- S.toList (M.findWithDefault S.empty v conflicts), Just r <- [M.lookup w done]]
          wanted = [r | p <- M.findWithDefault [] v prefs, Just r <- [M.lookup p done]]
       in case filter (`S.notMember` taken) (wanted ++ calleeSaved) of
            r : _ -> M.insert v r done
            [] -> done
    spilled = [v | v <- vars, v `M.notMember` colours]
    used = dedup (M.elems colours)
    saved = [(r, 8 * (length spilled + i)) | (i, r) <- zip [0 ..] used]
    frame = 16 * ((8 * (length spilled + length used) + 15) `div` 16)

-- | Which variables are live at the same time: each variable defined, with the variables live
-- just after; the parameters and captured values all with each other.
interference :: [String] -> Expr -> M.Map String (S.Set String)
interference entry body = M.fromListWith S.union (concat [(x, ys) : [(y, S.singleton x) | y <- S.toList ys] | (x, ys) <- edges])
  where
    edges = [(p, S.fromList (filter (/= p) entry)) | p <- entry] ++ execState (live Nothing body) []
    def x after = modify' ((x, S.delete x after) :) >> pure (S.delete x after)
    -- The variables live before an expression; join: the variable a branch's result goes to
    -- and what is live after the join.
    live :: Maybe (String, S.Set String) -> Expr -> State [(String, S.Set String)] (S.Set String)
    live join e = case e of
      Ret a -> case join of
        Nothing -> pure (atomSet a)
        Just (x, after) -> (<> atomSet a) <$> def x after
      Bind x rhs rest -> live join rest >>= def x >>= \s -> pure (s <> S.fromList (rhsVars rhs))
      BindIf x c a b rest -> do
        after <- live join rest
        la <- live (Just (x, after)) a
        lb <- live (Just (x, after)) b
        _ <- def x after
        pure (atomSet c <> la <> lb)
      BindCase x sc bs rest -> do
        after <- live join rest
        ls <- mapM (\(_, _, b) -> live (Just (x, after)) b) bs
        _ <- def x after
        pure (atomSet sc <> mconcat ls)
      Dup v rest -> S.insert v <$> live join rest
      Drop v _ rest -> S.insert v <$> live join rest
      DropReuse v _ t rest -> live join rest >>= def t . S.insert v >>= pure . S.insert v
    atomSet a = S.fromList [v | AVar v <- [a]]

data Loc = InReg String | InSlot Int
  deriving (Eq)

data ALoc = AReg !Reg | ASlot !Int
  deriving (Eq)

toALoc :: Loc -> ALoc
toALoc (InReg r) = AReg (parseXReg r)
toALoc (InSlot i) = ASlot i

-- | A function's frame: where each variable lives and which registers to restore.
-- fLoop: the function's own label, when a call to itself in tail position can jump back to
-- where the arguments are stored instead of leaving and re-entering the frame.
-- fRetLabel: shared return epilogue label when the function has multiple tail returns.
-- fAgain: the loop's test, to repeat at a jump back ('loopTest'), given whether the jump is in
-- the test's first branch (fInThen).
-- fUses: how often each variable occurs (a comparison used once, by an if, becomes a branch).
data Slots = Slots {fLocs :: !(M.Map String ALoc), fSaved :: ![(Reg, Int)], fLoop :: !(Maybe String), fRetLabel :: !(Maybe String), fUses :: !(M.Map String Int), fParams :: ![String], fFullReuse :: !(S.Set String), fAgain :: !(Maybe (Bool -> G ())), fInThen :: !Bool}

-- | Count non-tail-call return sites in tail position of an expression (for shared epilogues).
tailRetCount :: Expr -> Int
tailRetCount e = case e of
  Ret _ -> 1
  Bind x rhs (Ret (AVar y)) | x == y, isTailRhs rhs -> 0
  Bind _ _ rest -> tailRetCount rest
  BindIf x _ a b (Ret (AVar y)) | x == y -> tailRetCount a + tailRetCount b
  BindIf _ _ _ _ rest -> tailRetCount rest
  BindCase x _ bs (Ret (AVar y)) | x == y -> sum [tailRetCount b | (_, _, b) <- bs]
  BindCase _ _ _ rest -> tailRetCount rest
  Dup _ rest -> tailRetCount rest
  Drop _ _ rest -> tailRetCount rest
  DropReuse _ _ _ rest -> tailRetCount rest
  where
    isTailRhs RCall {} = True
    isTailRhs RCallKnown {} = True
    isTailRhs RProj {} = True
    isTailRhs _ = False

-- | Tokens whose case branch proves that all pointer fields are taken over. Facts are
-- local to a branch, and die when the parent is consumed. No uniqueness is assumed here:
-- the emitter still checks its count, including the immortal bit, at the point of reuse.
fullFieldReuse :: M.Map (Integer, Int, Integer) Integer -> Expr -> S.Set String
fullFieldReuse layouts = go M.empty
  where
    maps = M.fromList [(lid, pointers .&. 0xffff) | ((_, _, pointers), lid) <- M.toList layouts]
    go known e = case e of
      Bind _ _ rest -> go known rest
      BindIf _ _ a b rest -> go known a <> go known b <> go known rest
      BindCase _ s bs rest ->
        S.unions [go (inBranch known s tag) b | (tag, _, b) <- bs] <> go known rest
      Dup _ rest -> go known rest
      Drop v _ rest -> go (M.delete v known) rest
      DropReuse v mask tok rest ->
        (if M.lookup v known == Just mask then S.singleton tok else S.empty) <> go (M.delete v known) rest
      Ret _ -> S.empty
    inBranch known (AVar v) tag = case M.lookup tag maps of
      Just pointers -> M.insert v pointers known
      Nothing -> M.delete v known
    inBranch known _ _ = known

emitFun :: Bool -> String -> Fun -> G ()
emitFun reuse lbl f@(Fun name params base env envPtrs dropsSelf body) = do
  when (length params > 7) $ error "more than 7 parameters"
  layouts <- gets gsLayouts
  par <- gets gsPar
  rows <- gets gsLocs
  let regs = ["x" ++ show r | r <- [19 .. (if par then 27 else 28 :: Int)]]
      (locs0, saved0, frame) = allocate regs f (params ++ env ++ bound body)
      locs = M.map toALoc locs0
      saved = [(parseXReg r, o) | (r, o) <- saved0]
      loopLbl = if null env && not dropsSelf then Just lbl else Nothing
      hasSelfLoop = any isSelfLoop (subExprs body)
        where
          isSelfLoop (Bind x (RCallKnown i _) (Ret (AVar y))) = x == y && loopLbl == Just ("_kf_" ++ show i)
          isSelfLoop _ = False
      retLbl = if tailRetCount body >= 2 then Just ("L" ++ lbl ++ "_ret") else Nothing
      slots = Slots locs saved loopLbl retLbl (M.fromListWith (+) [(v, 1) | v <- uses body]) params (if reuse then fullFieldReuse layouts body else S.empty) Nothing True
      needBounds = not (M.null rows) || lbl == "_kf_main"
  emitItem (AAlign 2)
  emitItem (ALabelComment lbl name)
  when needBounds $ emitLabel ("L" ++ lbl ++ "_begin")
  -- The prologue belongs to the function's first line, so a breakpoint on it stops there.
  case [r | v <- bound body, Just r <- [M.lookup v rows]] of
    r : _ -> lineRow r
    [] -> unless (M.null rows) $ ins ".loc 1 0 0"
  inst (ALdpStp False 1 29 30 31 (-16))
  inst (AMovSp 29 31)
  when (frame > 0) $ subSp frame
  saveRegs False saved
  forM_ (zip [base ..] env) $ \(j, v) -> do
    inst (ALdrImm 0 9 0 (fromIntegral (8 * j)))
    storeR slots 9 v
  forM_ (zip [1 :: Reg ..] params) $ \(r, p) -> storeR slots r p
  forM_ (fLoop slots >> reduction lbl f) (vectorLoop slots)
  rotated <- if hasSelfLoop then loopTest slots body else pure Nothing
  when (hasSelfLoop && isNothing rotated) $ emitLabel ("L" ++ lbl ++ "_loop")
  -- Own the captured pointers, then release the block (x0 is still the block: dup uses x16/x17).
  forM_ envPtrs $ \v -> dup slots v
  when dropsSelf $ inst (ABl "_keel_drop")
  fromMaybe (expr slots Nothing body) rotated
  forM_ retLbl $ \rl -> do
    emitLabel rl
    leave slots
    inst ARet
  when needBounds $ emitLabel ("L" ++ lbl ++ "_end")

subSp :: Int -> G ()
subSp n
  | n < 4096 = inst (AAddSubImm True True False 31 31 (fromIntegral n))
  | otherwise = movImmR 9 (toInteger n) >> inst (ASubSpReg 9)

epilogue :: G ()
epilogue = inst (AMovSp 31 29) >> inst (ALdpStp True 2 29 30 31 16)

-- | Leave a Keel function: restore its callee-saved registers, then the frame.
leave :: Slots -> G ()
leave slots = do
  saveRegs True (fSaved slots)
  epilogue

-- | Store or load callee-saved registers at their save offsets, two at a time where adjacent.
saveRegs :: Bool -> [(Reg, Int)] -> G ()
saveRegs isLoad rs = case rs of
  (r1, o1) : (r2, o2) : more | o2 == o1 + 8, o1 <= 504 -> do
    inst (ALdpStp isLoad 0 r1 r2 31 (fromIntegral o1))
    saveRegs isLoad more
  (r, o) : more -> do
    inst (if isLoad then ALdrImm 0 r 31 (fromIntegral o) else AStrImm 0 r 31 (fromIntegral o))
    saveRegs isLoad more
  [] -> pure ()

-- | Every occurrence of a variable in a body (for ranking variables by use).
uses :: Expr -> [String]
uses e = case e of
  Ret a -> av a
  Bind x rhs rest -> x : rhsVars rhs ++ uses rest
  BindIf x c a b rest -> x : av c ++ uses a ++ uses b ++ uses rest
  BindCase x s bs rest -> x : av s ++ concat [uses b | (_, _, b) <- bs] ++ uses rest
  Dup v rest -> v : uses rest
  Drop v _ rest -> v : uses rest
  DropReuse v _ t rest -> v : t : uses rest
  where
    av (AVar v) = [v]
    av _ = []

rhsVars :: Rhs -> [String]
rhsVars rhs = case rhs of
  RAtom a -> av a
  RPrim _ _ a b -> av a ++ av b
  RCall f a -> av f ++ av a
  RCallKnown _ as -> concatMap av as
  RClosure _ fvs _ -> fvs
  RCodata _ fvs _ -> fvs
  RProj a _ -> av a
  RAlloc _ h as -> concatMap av (maybe [] pure h ++ as)
  RAllocAt t _ h as -> t : concatMap av (maybe [] pure h ++ as)
  RField a _ -> av a
  RRel a _ -> av a
  RHeader a _ -> av a
  RSetField a _ b -> av a ++ av b
  RPushHandler cs _ -> concatMap (av . snd) cs
  RPopHandler a -> av a
  RPerform _ a -> av a
  RPerform2 _ _ a b -> av a ++ av b
  RCell k v -> av k ++ maybe [] av v
  RConv _ a -> av a
  RFPrim _ a b -> av a ++ av b
  RFOfInt _ a -> av a
  RFloat _ as -> concatMap av as
  RArray _ _ as -> concatMap av as
  RPar f g _ -> av f ++ av g
  RParMap f xs _ _ -> av f ++ av xs
  RThreadSpawn f _ -> av f
  RThreadJoin h -> av h
  RChanNew _ -> []
  RChanSend tx v _ -> av tx ++ av v
  RChanClose tx -> av tx
  RChanRecv rx _ _ _ -> av rx
  RIndex a i _ -> av a ++ av i
  RJoin a b -> av a ++ av b
  RArena _ -> []
  where
    av (AVar v) = [v]
    av _ = []

-- | Variables bound in a body.
bound :: Expr -> [String]
bound e = case e of
  Ret _ -> []
  Bind x _ rest -> x : bound rest
  BindIf x _ a b rest -> x : bound a ++ bound b ++ bound rest
  BindCase x _ bs rest -> x : concat [bound b | (_, _, b) <- bs] ++ bound rest
  Dup _ rest -> bound rest
  Drop _ _ rest -> bound rest
  DropReuse _ _ tok rest -> tok : bound rest

storeR, loadR :: Slots -> Reg -> String -> G ()
storeR slots r v = case fLocs slots M.! v of
  AReg x -> unless (x == r) $ inst (AMov True x r)
  ASlot i -> inst (AStrImm 0 r 31 (fromIntegral (8 * i)))
loadR slots r v = case fLocs slots M.! v of
  AReg x -> unless (x == r) $ inst (AMov True r x)
  ASlot i -> inst (ALdrImm 0 r 31 (fromIntegral (8 * i)))

store :: Slots -> String -> String -> G ()
store slots r = storeR slots (parseXReg r)

atomR :: Slots -> Reg -> Atom -> G ()
atomR slots r a = case a of
  AInt n -> movImmR r n
  AVar v -> loadR slots r v
  AGlobal i -> addressR r ("_kc_" ++ show i)
  ANullary t -> modify' (\s -> s {gsNullary = S.insert t (gsNullary s)}) >> addressR r ("_kn_" ++ show t)
  AStatic i -> addressR r ("L_ks_" ++ show i)

atom :: Slots -> String -> Atom -> G ()
atom slots r = atomR slots (parseXReg r)

-- | The register holding an atom: its own, if it lives in one; otherwise it is loaded into @r@.
operandR :: Slots -> Reg -> Atom -> G Reg
operandR slots r a = case a of
  AVar v | AReg x <- fLocs slots M.! v -> pure x
  AInt 0 -> pure 31
  _ -> atomR slots r a >> pure r

data Op2 = OpReg !Reg | OpImm !Int32

-- | The two operands of add, sub or cmp: the second may be a 12-bit immediate, and then the
-- first can't be xzr (that encoding means sp there).
operandsR :: Slots -> Atom -> Atom -> G (Reg, Op2)
operandsR slots a b = case b of
  AInt n | n >= 0, n < 4096 -> do
    ra <- operandR slots 9 a
    ra' <- if ra == 31 then inst (AMovImm True 9 0) >> pure 9 else pure ra
    pure (ra', OpImm (fromIntegral n))
  _ -> (,) <$> operandR slots 9 a <*> (OpReg <$> operandR slots 10 b)

-- | Where a variable is computed: its own register, or x0 when it lives in a slot.
destOfR :: Slots -> String -> Reg
destOfR slots x = case fLocs slots M.! x of
  AReg r -> r
  ASlot _ -> 0

addressR :: Reg -> String -> G ()
addressR r sym = do
  inst (AAdrp r sym)
  inst (AAddPageOff r r sym)

address :: String -> String -> G ()
address r = addressR (parseXReg r)

-- | Load any 64-bit constant (two's complement) with movz/movn/movk.
movImmR :: Reg -> Integer -> G ()
movImmR r n =
  let u = fromIntegral n :: Word64
      c0 = fromIntegral (u .&. 0xffff) :: Word16
      c1 = fromIntegral ((u `shiftR` 16) .&. 0xffff) :: Word16
      c2 = fromIntegral ((u `shiftR` 32) .&. 0xffff) :: Word16
      c3 = fromIntegral ((u `shiftR` 48) .&. 0xffff) :: Word16
      chunks = [(0 :: Word8, c0), (1, c1), (2, c2), (3, c3)]
      posChunks = [(k, c) | (k, c) <- chunks, c /= 0]
      negChunks = [(k, c) | (k, c) <- chunks, c /= 0xffff]
   in case () of
        _ | null posChunks -> inst (AMovImm True r 0)
          | length negChunks < length posChunks -> case negChunks of
              [] -> inst (AMovN r 0 0)
              (k0, v0) : rest -> do
                inst (AMovN r (0xffff - v0) k0)
                forM_ rest $ \(k, v) -> inst (AMovK r v k)
          | otherwise -> case posChunks of
              (k0, v0) : rest -> do
                inst (AMovZ r v0 k0)
                forM_ rest $ \(k, v) -> inst (AMovK r v k)
              [] -> inst (AMovImm True r 0)

movImm :: String -> Integer -> G ()
movImm r = movImmR (parseXReg r)

-- | DWARF for debug builds: a compile unit pointing at the line table the assembler builds
-- from the .loc directives, and a subprogram per Keel function, so lldb can break on .kl
-- lines and name functions in backtraces. Paths are absolute (keelc makes them so).
--
-- ponytail: lines and function names only; no variable locations or types, so lldb can't
-- print Keel values yet.
debugInfo :: FilePath -> [(String, String)] -> G ()
debugInfo file fns = do
  line "\t.section __DWARF,__debug_abbrev,regular,debug"
  mapM_ (ins . (".byte " ++) . show)
    ( [1, 0x11, 1, 0x03, 0x08, 0x13, 0x05, 0x10, 0x17, 0x1b, 0x08, 0x11, 0x01, 0x12, 0x06, 0, 0] -- compile unit
        ++ [2, 0x2e, 0, 0x03, 0x08, 0x11, 0x01, 0x12, 0x06, 0, 0] -- subprogram
        ++ [0 :: Int]
    )
  line "\t.section __DWARF,__debug_info,regular,debug"
  line "Ldebug_info:"
  diff "Ldebug_info_end" "Ldebug_info_start"
  line "Ldebug_info_start:"
  ins ".short 4"
  ins ".long 0"
  ins ".byte 8"
  ins ".byte 1"
  cstring file
  -- No DWARF language for Keel; lldb ignores subprograms in assembler units, so say C.
  ins ".short 0x0c"
  diff "Lline_table_start" "Lsection_line"
  cstring "/"
  -- The functions are emitted in this order, main last.
  let first = maybe "_kf_main" fst (listToMaybe fns)
  ins (".quad L" ++ first ++ "_begin")
  diff "L_kf_main_end" ("L" ++ first ++ "_begin")
  forM_ fns $ \(lbl, name) -> do
    ins ".byte 2"
    cstring name
    ins (".quad L" ++ lbl ++ "_begin")
    diff ("L" ++ lbl ++ "_end") ("L" ++ lbl ++ "_begin")
  ins ".byte 0"
  line "Ldebug_info_end:"
  line "\t.section __DWARF,__debug_line,regular,debug"
  line "Lsection_line:"
  line "Lline_table_start:"
  where
    -- A 4-byte difference of local labels, through a .set symbol so the assembler computes it:
    -- written directly, it becomes a relocation pair, which debug sections can't have.
    diff a b = do
      n <- newLabel
      line (n ++ "_set = " ++ a ++ "-" ++ b)
      ins (".long " ++ n ++ "_set")
    -- UTF-8, with octal escapes outside printable ASCII (names like λx).
    cstring s = ins (".asciz \"" ++ concatMap esc (B.unpack (TE.encodeUtf8 (T.pack s))) ++ "\"")
    esc b
      | b >= 32 && b < 127 && b /= 34 && b /= 92 = [toEnum (fromIntegral b)]
      | otherwise = '\\' : pad (showOct b "")
    pad o = replicate (3 - length o) '0' ++ o

-- | A line-table row for the code computing @x@, if it has a position.
loc :: String -> G ()
loc x = gets (M.lookup x . gsLocs) >>= mapM_ lineRow

lineRow :: (Int, Int, Int) -> G ()
lineRow (f, l, c) = ins (".loc " ++ show f ++ " " ++ show l ++ " " ++ show c)

-- | Branch to a label when a condition holds. A shared panic routine can be past a
-- conditional branch's reach (±1 MiB; the program's code comes first), so the branch goes to a
-- stub after the current function, @b _keel_panic_…@ (±128 MiB): the fast path stays one
-- untaken branch. ponytail: a single function over 1 MiB would still be out of reach.
stubTarget :: String -> G String
stubTarget target =
  if "_keel_panic" `isPrefixOf` target
    then do
      stubs <- gets gsStubs
      case M.lookup target stubs of
        Just l -> pure l
        Nothing -> do
          l <- newLabel
          modify' (\st -> st {gsStubs = M.insert target l stubs})
          pure l
    else pure target

jumpIfCond :: Word8 -> String -> G ()
jumpIfCond cc target = stubTarget target >>= inst . ABCond cc

jumpIfCbz :: Bool -> Reg -> String -> G ()
jumpIfCbz isNz r target = stubTarget target >>= inst . ACbz True isNz r

jumpIf :: String -> [String] -> String -> G ()
jumpIf cond regs target = do
  l <- stubTarget target
  ins (cond ++ " " ++ concatMap (++ ", ") regs ++ l)

-- | Emit code, then its cold paths and the panic stubs its branches use (see jumpIf).
withStubs :: G () -> G ()
withStubs g = do
  g
  cold <- gets gsCold
  modify' (\st -> st {gsCold = []})
  sequence_ (reverse cold)
  stubs <- gets gsStubs
  forM_ (M.toList stubs) $ \(target, l) -> emitLabel l >> inst (AB target)
  modify' (\st -> st {gsStubs = M.empty})

-- | Increment the reference count of a variable's block (inline; uses x17 and x16 if spilled/MT).
-- Immortal blocks (bit 31) are skipped; a count of zero means a freed block, which is a bug.
dup :: Slots -> String -> G ()
dup slots v = do
  par <- gets gsPar
  lSkip <- newLabel
  r <- operandR slots 16 (AVar v)
  inst (ALdrImm 1 17 r (-8))
  inst (ATbz True 17 31 lSkip)
  if par
    then do
      lMt <- newLabel
      inst (ATbz True 17 30 lMt)
      inst (ATstImm False 17 (fromIntegral countMaskMT))
      jumpIfCond cEQ "_keel_panic_rc"
      inst (AAddSubImm False False False 17 17 (fromIntegral countUnit))
      inst (AStrImm 1 17 r (-8))
      inst (AB lSkip)
      emitLabel lMt
      unless (r == 16) $ inst (AMov True 16 r)
      inst (ABl "_keel_dup_mt")
    else do
      inst (ATstImm False 17 (fromIntegral countMaskST))
      jumpIfCond cEQ "_keel_panic_rc"
      inst (AAddSubImm False False False 17 17 (fromIntegral countUnit))
      inst (AStrImm 1 17 r (-8))
  emitLabel lSkip

-- | Leave the function and return, jumping to the shared epilogue when present.
emitReturn :: Slots -> G ()
emitReturn slots = case fRetLabel slots of
  Just rl -> inst (AB rl)
  Nothing -> leave slots >> inst ARet

-- | A loop whose body starts with a test, @if@ or a two-way @case@ after at most four cheap
-- bindings: the test is repeated at each jump back, which then goes straight to the branch it
-- chooses, so a step takes one jump instead of two (the one back to the test, and the test's
-- own). Gives the code for the body.
loopTest :: Slots -> Expr -> G (Maybe (G ()))
loopTest slots body = case split (4 :: Int) body of
  Just (binds, Bind _ (RPrim op it a b) (BindIf _ _ e1 e2 _)) -> do
    let test = compareAtoms slots a b
        yes = if op == Eq then cEQ else if signed it then cLT else cLO
    Just <$> rotate binds test yes e1 e2
  Just (binds, BindCase _ s [(tag, _, e1), (_, _, e2)] _) -> do
    let test = do
          rs <- operandR slots 9 s
          inst (ALdrImm 1 9 rs (-8))
          inst (ALogicImm False 0 9 9 (fromIntegral layoutMask))
          inst (ACmpImm True False 9 (fromIntegral tag))
    Just <$> rotate binds test cEQ e1 e2
  _ -> pure Nothing
  where
    split n e = case e of
      Bind c (RPrim op _ _ _) (BindIf x (AVar c') _ _ (Ret (AVar y)))
        | c == c', x == y, op `elem` [Eq, Lt], M.lookup c (fUses slots) == Just 2 -> Just ([], e)
      BindCase x _ [_, _] (Ret (AVar y)) | x == y -> Just ([], e)
      Bind x rhs rest | n > 0, cheap rhs -> (\(bs, t) -> ((x, rhs) : bs, t)) <$> split (n - 1) rest
      _ -> Nothing
    cheap rhs = case rhs of
      RAtom _ -> True
      RField _ _ -> True
      RHeader _ _ -> True
      RConv _ _ -> True
      RIndex {} -> True
      RArray ALength _ _ -> True
      RPrim (Bits _) _ _ _ -> True
      RPrim (Arith Wrap _) _ _ _ -> True
      _ -> False
    rotate binds test yes e1 e2 = do
      l1 <- newLabel
      l2 <- newLabel
      let run :: G ()
          run = forM_ binds (\(x, rhs) -> bindTo slots x rhs) >> test
          no = yes `xor` 1 -- the opposite condition
          again inThen
            | inThen = run >> inst (ABCond yes l1) >> inst (AB l2)
            | otherwise = run >> inst (ABCond no l2) >> inst (AB l1)
      pure $ do
        run
        inst (ABCond no l2)
        emitLabel l1
        expr slots {fAgain = Just again, fInThen = True} Nothing e1
        emitLabel l2
        expr slots {fAgain = Just again, fInThen = False} Nothing e2

-- | Set the flags to a compared with b.
compareAtoms :: Slots -> Atom -> Atom -> G ()
compareAtoms slots a b = do
  (ra, rb) <- operandsR slots a b
  case rb of
    OpImm v -> inst (ACmpImm True False ra v)
    OpReg r -> inst (ACmpReg True ra r 0 0)

-- | Compute a right-hand side into the variable's place.
bindTo :: Slots -> String -> Rhs -> G ()
bindTo slots x rhs = do
  loc x
  let d = destOfR slots x
  direct <- rhsInto slots d rhs
  unless direct (rhsCode slots rhs)
  when (not direct || d == 0) $ storeR slots 0 x

-- | @join@ is Nothing in tail position (return), or the slot and label a branch delivers to.
expr :: Slots -> Maybe (String, String) -> Expr -> G ()
expr slots join e = case e of
  Ret a -> case join of
    Nothing -> atomR slots 0 a >> emitReturn slots
    Just (v, lbl) -> do
      case fLocs slots M.! v of
        AReg r -> atomR slots r a
        ASlot _ -> atomR slots 0 a >> storeR slots 0 v
      inst (AB lbl)
  Bind x rhs (Ret (AVar y)) | x == y, Nothing <- join -> case tailCall rhs of
    Just tc -> loc x >> tc
    Nothing -> do
      loc x
      direct <- rhsInto slots 0 rhs
      unless direct (rhsCode slots rhs)
      emitReturn slots
  Bind x rhs (Ret (AVar y)) | x == y, Just (v, lbl) <- join -> do
    loc x
    let d = destOfR slots v
    direct <- rhsInto slots d rhs
    unless direct (rhsCode slots rhs)
    when (not direct || d == 0) $ storeR slots 0 v
    inst (AB lbl)
  -- A comparison used only by the if after it: compare and branch, no 0/1 value.
  Bind c (RPrim op it a b) (BindIf x (AVar c') ea eb rest)
    | c == c', op `elem` [Eq, Lt], M.lookup c (fUses slots) == Just 2 -> do
        compareAtoms slots a b
        let otherwise' = if op == Eq then cNE else if signed it then cGE else cHS
        ifThen x (inst . ABCond otherwise') ea eb rest
  Bind x rhs rest -> bindTo slots x rhs >> expr slots join rest
  BindIf x c a b rest -> do
    rc <- operandR slots 9 c
    ifThen x (inst . ACbz True False rc) a b rest
  BindCase x s bs rest -> do
    let tailPos = isNothingJ && returns x rest
    lJoin <- newLabel
    labels <- mapM (const newLabel) bs
    rs <- operandR slots 9 s
    inst (ALdrImm 1 9 rs (-8))
    inst (ALogicImm False 0 9 9 (fromIntegral layoutMask)) -- the layout, in the header
    -- Compare against every layout but the last, whose branch comes first and falls through.
    forM_ (zip (init bs) labels) $ \((tag, _, _), l) -> do
      inst (ACmpImm True False 9 (fromIntegral tag))
      inst (ABCond cEQ l)
    forM_ (zip (last bs : init bs) (last labels : init labels)) $ \((_, _, body), l) -> do
      emitLabel l
      expr slots (target tailPos x lJoin) body
    unless tailPos $ do
      emitLabel lJoin
      expr slots join rest
  Dup v rest -> dup slots v >> expr slots join rest
  Drop v 0 rest -> do
    loadR slots 0 v
    inst (ABl "_keel_drop")
    expr slots join rest
  Drop v mask rest -> do
    loadR slots 0 v
    movImmR 1 mask
    inst (ABl "_keel_drop_fields")
    expr slots join rest
  DropReuse v mask tok rest -> do
    loadR slots 0 v
    if tok `S.member` fFullReuse slots then do
      lSlow <- newLabel
      lDone <- newLabel
      inst (ALdrImm 1 9 0 (-8))
      inst (AShiftImm False 1 10 9 (fromIntegral countShift)) -- count plus immortal bit: exactly 1 is unique
      inst (ACmpImm False False 10 1)
      inst (ABCond cNE lSlow)
      -- Same freed counter and count-zero token as the helper. All child references move
      -- to the caller, so there is no child walk (also inside an arena).
      par <- gets gsPar
      if par
        then do
          inst (ALdrImm 0 13 28 72)
          inst (AAddSubImm True False False 13 13 1)
          inst (AStrImm 0 13 28 72)
        else do
          addressR 12 "_keel_stats"
          inst (ALdrImm 0 13 12 24)
          inst (AAddSubImm True False False 13 13 1)
          inst (AStrImm 0 13 12 24)
      inst (ALogicImm False 0 9 9 (fromIntegral layoutMask))
      inst (AStrImm 1 9 0 (-8)) -- leave the narrow field in the upper half untouched
      inst (AB lDone)
      emitLabel lSlow
      genericReuse
      emitLabel lDone
    else genericReuse
    storeR slots 0 tok
    expr slots join rest
    where
      genericReuse = movImmR 1 mask >> inst (ABl "_keel_drop_reuse")
  where
    isNothingJ = case join of
      Nothing -> True
      Just _ -> False
    returns x (Ret (AVar y)) = x == y
    returns _ _ = False
    target tailPos x lJoin = if tailPos then Nothing else Just (x, lJoin)

    -- let x = (if … then a else b) in rest, with @jumpElse l@ branching to the else part.
    ifThen :: String -> (String -> G ()) -> Expr -> Expr -> Expr -> G ()
    ifThen x jumpElse a b rest = do
      let tailPos = isNothingJ && returns x rest
      lElse <- newLabel
      lJoin <- newLabel
      jumpElse lElse
      expr slots (target tailPos x lJoin) a
      emitLabel lElse
      expr slots (target tailPos x lJoin) b
      unless tailPos $ do
        emitLabel lJoin
        expr slots join rest

    -- A call in tail position: load the arguments, drop the frame, jump.
    tailCall rhs = case rhs of
      RCall f a -> Just $ do
        atomR slots 0 f
        atomR slots 1 a
        inst (ALdrImm 0 16 0 0)
        leave slots
        inst (ABr False 16)
      RCallKnown i as
        | fLoop slots == Just ("_kf_" ++ show i) -> Just $ do
            moves slots [(fLocs slots M.! p, a) | (p, a) <- zip (fParams slots) as]
            case fAgain slots of
              Just again -> again (fInThen slots)
              Nothing -> inst (AB ("L_kf_" ++ show i ++ "_loop"))
        | otherwise -> Just $ do
            args as
            leave slots
            inst (AB ("_kf_" ++ show i))
      RProj a i -> Just $ do
        atomR slots 0 a
        inst (AMovImm True 1 0)
        inst (ALdrImm 0 16 0 (fromIntegral (8 * i)))
        leave slots
        inst (ABr False 16)
      _ -> Nothing

    args as = forM_ (zip [1 :: Reg ..] as) $ \(r, a) -> atomR slots r a

-- | A reduction over an array, the shape of @scan@ in bench/goose/sum.kl:
--
-- > f … xs … i … acc … = if i == length xs then acc else f … xs … (i + 1) … (acc + e) …
--
-- (or @if i < length xs then f … else acc@), where e is computed from @get xs i@ (unchecked: "Keel.Range" proved the index in bounds), the
-- parameters passed on unchanged, and constants, by 64-bit @land lor lxor +% -%@ and
-- conversions to 64 bits (an @i32@ element's @as i64@).
data Reduction = Reduction
  { rXs, rI, rAcc, rE :: String
  , rChecked :: Bool                  -- ^ acc + e panics on overflow (else it wraps)
  , rNodes :: [(String, Prim, Atom, Atom)] -- ^ e's computation, in order
  , rElems :: [String]                -- ^ variables holding get xs i (or it converted)
  , rElem :: Elem                     -- ^ how xs holds its elements
  }

reduction :: String -> Fun -> Maybe Reduction
reduction lbl (Fun _ params _ [] _ False body) = case body of
  Bind l (RArray ALength _ [AVar xs]) (Bind c (RPrim op0 _ x y) (BindIf r (AVar c') thn els (Ret (AVar r'))))
    | c == c', r == r', Just (i, step) <- counter -> do
        (binds, args) <- straight step
        i1 <- listToMaybe [t | (t, RPrim (Arith ov Add) it (AVar i') (AInt 1)) <- binds, i' == i, ov /= Saturate, ov /= Optional, bits it == 64]
        -- acc: the parameter added to (the branch that ends the loop doesn't matter here)
        (acc, acc1, checked, e) <- listToMaybe [(a, t, ov == Checked, e) | (t, RPrim (Arith ov Add) it (AVar a) (AVar e)) <- binds, a `elem` params, ov `elem` [Checked, Wrap], bits it == 64, ov == Wrap || signed it]
        -- ponytail: byte arrays aren't vectorized; widen them like ENarrow if their sums show up.
        let loads = [(t, k) | (t, RIndex (AVar xs') (AVar i') k) <- binds, xs' == xs, i' == i, k `notElem` [EByte False, EByte True]]
            -- A conversion to 64 bits doesn't change a canonical value: another name for it.
            convs = [(t, v) | (t, RConv to (AVar v)) <- binds, bits to == 64]
            name v = maybe v name (lookup v convs)
            nm a = case a of
              AVar v -> AVar (name v)
              _ -> a
            elems = map fst loads
            nodes = [(t, op, nm a, nm b) | (t, RPrim op it a b) <- binds, t `notElem` [i1, acc1], bits it == 64, op `elem` vectorOps]
            invariant = [p | (p, AVar a) <- zip params args, a == p]
            known v = v `elem` elems || v `elem` invariant || v `elem` [t | (t, _, _, _) <- nodes]
            operandOk a = case a of
              AVar v -> v `notElem` [i, acc] && known v
              AInt _ -> True
              _ -> False
        k <- listToMaybe (map snd loads)
        if args == [if p == i then AVar i1 else if p == acc then AVar acc1 else AVar p | p <- params]
          && xs `elem` invariant
          && all ((== k) . snd) loads
          && length binds == 2 + length elems + length nodes + length convs
          && all (\(_, _, a, b) -> operandOk a && operandOk b) nodes
          && known (name e)
          then Just (Reduction xs i acc (name e) checked nodes elems k)
          else Nothing
    where
      -- The counter, and the branch taken while it is in the array.
      counter = case (op0, x, y) of
        (Eq, AVar v, AVar w) | w == l -> Just (v, els)
        (Eq, AVar v, AVar w) | v == l -> Just (w, els)
        (Lt, AVar v, AVar w) | w == l -> Just (v, thn)
        _ -> Nothing
  _ -> Nothing
  where
    -- The step: plain bindings, then the call to this function in tail position.
    straight e = case e of
      Bind t (RCallKnown j as) (Ret (AVar t')) | t == t', "_kf_" ++ show j == lbl -> Just ([], as)
      Bind t rhs rest -> (\(bs, as) -> ((t, rhs) : bs, as)) <$> straight rest
      _ -> Nothing
reduction _ _ = Nothing

vectorOps :: [Prim]
vectorOps = [Bits And, Bits Or, Bits Xor, Arith Wrap Add, Arith Wrap Sub]

-- | The reduction several elements at a time, from the current i to the last multiple of a
-- step before the end; the scalar loop does the rest. Each iteration loads two NEON registers:
-- four 8-byte elements, or eight 4-byte ones widened to 64 bits (four registers of two lanes).
-- With a checked acc + e, the result is kept only if every e was ≥ 0 and no lane's sum
-- overflowed: then the running sum only grows, so adding the lanes to acc with checked adds
-- panics exactly when some step of the scalar loop would. Otherwise nothing was stored, and
-- the scalar loop starts over from the same i (the loop is pure, so running it again shows no
-- difference).
--
-- Registers, with u = 2 or 4 registers per value: v0… the lane sums, v4–v7 the invariants and
-- constants, v16… the elements, v20–v27 the other values, v30 and v31 the sign bits seen (two
-- chains, one OR each per iteration), v28 and v29 the ORs feeding them; v8–v15 are
-- callee-saved in C.
-- ponytail: one loop shape, recognised by pattern; a loop IR when more loops need it.
vectorLoop :: Slots -> Reduction -> G ()
vectorLoop slots red = when (length scalars <= 4 && u * length (rNodes red) <= 8) $ do
  lSkip <- newLabel
  lLoop <- newLabel
  atom slots "x9" (AVar (rXs red))
  atom slots "x10" (AVar (rI red))
  ins "ldr x11, [x9]"
  ins "sub x12, x11, x10"
  ins ("cmp x12, #" ++ show step)
  ins ("b.lt " ++ lSkip)
  ins ("and x12, x12, #-" ++ show step)
  ins "add x13, x9, #16"
  ins ("add x13, x13, x10, lsl #" ++ show sh)
  ins ("add x14, x13, x12, lsl #" ++ show sh)
  forM_ (map sum' halves ++ ["v30", "v31"]) $ \v -> ins ("movi " ++ v ++ ".2d, #0")
  forM_ (zip scalars [4 :: Int ..]) $ \(a, k) -> atom slots "x15" a >> ins ("dup v" ++ show k ++ ".2d, x15")
  line (lLoop ++ ":")
  ins "ldp q16, q17, [x13], #32"
  case rElem red of
    -- Widen in place, last first: v18, v19 from v17, then v16, v17 from v16.
    ENarrow sgn -> do
      let xtl = if sgn then "sxtl" else "uxtl"
      ins (xtl ++ "2 v19.2d, v17.4s")
      ins (xtl ++ " v18.2d, v17.2s")
      ins (xtl ++ "2 v17.2d, v16.4s")
      ins (xtl ++ " v16.2d, v16.2s")
    _ -> pure ()
  forM_ (rNodes red) $ \(t, op, a, b) -> forM_ halves $ \h ->
    ins (opName op ++ " " ++ vreg (AVar t) h ++ arr op ++ ", " ++ vreg a h ++ arr op ++ ", " ++ vreg b h ++ arr op)
  let e = AVar (rE red)
  forM_ halves $ \h -> ins ("add " ++ sum' h ++ ".2d, " ++ sum' h ++ ".2d, " ++ vreg e h ++ ".2d")
  when (rChecked red) $ do
    orAll "v28" [vreg e h | h <- halves]
    orAll "v29" (map sum' halves)
    ins "orr v30.16b, v30.16b, v28.16b"
    ins "orr v31.16b, v31.16b, v29.16b"
  ins "cmp x13, x14"
  ins ("b.ne " ++ lLoop)
  when (rChecked red) $ do
    ins "orr v30.16b, v30.16b, v31.16b"
    ins "mov x15, v30.d[0]"
    ins "mov x16, v30.d[1]"
    ins "orr x15, x15, x16"
    ins ("tbnz x15, #63, " ++ lSkip)
  atom slots "x15" (AVar (rAcc red))
  forM_ [sum' h ++ ".d[" ++ show lane ++ "]" | h <- halves, lane <- [0, 1 :: Int]] $ \l -> do
    ins ("mov x16, " ++ l)
    if rChecked red
      then ins "adds x15, x15, x16" >> jumpIf "b.vs" [] "_keel_panic_overflow"
      else ins "add x15, x15, x16"
  ins "add x10, x10, x12"
  store slots "x10" (rI red)
  store slots "x15" (rAcc red)
  line (lSkip ++ ":")
  where
    (u, sh) = case rElem red of
      ENarrow _ -> (4, 2 :: Int)
      _ -> (2, 3)
    halves = [0 .. u - 1] :: [Int]
    step = 2 * u
    sum' h = "v" ++ show h
    temps = rElems red ++ [t | (t, _, _, _) <- rNodes red]
    scalars = nub [o | (_, _, a, b) <- rNodes red, o <- [a, b], case o of AVar v -> v `notElem` temps; _ -> True]
    vreg a h = case a of
      AVar v | v `elem` rElems red -> "v" ++ show (16 + h)
      AVar v | Just k <- elemIndex v [t | (t, _, _, _) <- rNodes red] -> "v" ++ show (20 + u * k + h)
      _ -> "v" ++ show (4 + fromMaybe 0 (elemIndex a scalars))
    orAll d (v : w : vs) = do
      ins ("orr " ++ d ++ ".16b, " ++ v ++ ".16b, " ++ w ++ ".16b")
      forM_ vs $ \x -> ins ("orr " ++ d ++ ".16b, " ++ d ++ ".16b, " ++ x ++ ".16b")
    orAll _ _ = pure ()
    opName op = case op of
      Bits And -> "and"
      Bits Or -> "orr"
      Bits Xor -> "eor"
      Arith _ Sub -> "sub"
      _ -> "add"
    arr op = case op of
      Bits _ -> ".16b"
      _ -> ".2d"

-- | Move atoms into locations all at once (a self tail call's arguments into its parameters):
-- a move waits while its destination is still to be read; a cycle goes through a scratch
-- register (x10–x15: at most three cycles among seven parameters).
moves :: Slots -> [(ALoc, Atom)] -> G ()
moves slots ms0 = go [(d, src a) | (d, a) <- ms0, src a /= Left d] [10, 11, 12, 13, 14, 15]
  where
    src a = case a of
      AVar v -> Left (fLocs slots M.! v)
      _ -> Right a
    go [] _ = pure ()
    go ms scratch = case [m | m@(d, _) <- ms, Left d `notElem` map snd ms] of
      m : _ -> move m >> go (filter (/= m) ms) scratch
      [] -> case (ms, scratch) of
        ((d, _) : _, r : rs) -> do
          move (AReg r, Left d)
          go [(d', if s' == Left d then Left (AReg r) else s') | (d', s') <- ms] rs
        _ -> error "moves: out of scratch registers"
    move (d, s) = case (d, s) of
      (AReg r, Left l) -> load r l
      (AReg r, Right a) -> atomR slots r a
      (ASlot i, Left (AReg r)) -> inst (AStrImm 0 r 31 (fromIntegral (8 * i)))
      (ASlot i, Left l) -> load 9 l >> inst (AStrImm 0 9 31 (fromIntegral (8 * i)))
      (ASlot i, Right a) -> atomR slots 9 a >> inst (AStrImm 0 9 31 (fromIntegral (8 * i)))
    load r l = case l of
      AReg x -> unless (x == r) $ inst (AMov True r x)
      ASlot i -> inst (ALdrImm 0 r 31 (fromIntegral (8 * i)))

-- | Inverse layout index for O(1) lookup by layout id.
type LayoutIndex = IM.IntMap (Integer, Int, Integer)

layoutIndex :: M.Map (Integer, Int, Integer) Integer -> LayoutIndex
layoutIndex layouts = IM.fromList [(fromIntegral lid, k) | (k, lid) <- M.toList layouts]

keyOfIdx :: LayoutIndex -> Integer -> Maybe (Integer, Int, Integer)
keyOfIdx idx lid = IM.lookup (fromIntegral lid) idx

templateIdx :: LayoutIndex -> Integer -> Integer
templateIdx idx lid
  | lid < fieldLayouts, Just (_, n, bm) <- IM.lookup (fromIntegral lid) idx =
      lid .|. (toInteger n `shiftL` 32) .|. (bm `shiftL` 40)
  | otherwise = lid

-- | A layout's key: (constructor, words, pointer map).
keyOf :: M.Map (Integer, Int, Integer) Integer -> Integer -> Maybe (Integer, Int, Integer)
keyOf layouts lid = listToMaybe [k | (k, i) <- M.toList layouts, i == lid]

-- | Allocate a block of @n@ payload words of a layout into x0 (header written).
-- The runtime allocator clobbers only x0, x1 and x13–x16.
alloc :: Int -> Integer -> G ()
alloc fields lid = do
  idx <- gets gsLayoutIdx
  let t = templateIdx idx lid
      -- A packed layout has fewer words than fields.
      n = maybe fields (\(_, w, _) -> w) (keyOfIdx idx lid)
  movImmR 0 (toInteger n)
  movImmR 1 t
  inst (ABl "_keel_alloc")

-- | The words (bits 0–7) and pointer map (8–23) of each layout whose header holds a field,
-- from fieldLayouts on: what the runtime needs to free such a block.
layoutTable :: M.Map (Integer, Int, Integer) Integer -> G ()
layoutTable layouts = do
  emitItem (AAlign 2)
  emitLabel "_keel_layouts"
  let byId = M.fromList [(i, (n, bm)) | ((_, n, bm), i) <- M.toList layouts]
  forM_ [fieldLayouts .. maybe (fieldLayouts - 1) fst (M.lookupMax byId)] $ \i ->
    emitItem (AWord32 (fromIntegral (maybe 0 (\(n, bm) -> toInteger n .|. (bm `shiftL` 8)) (M.lookup i byId))))
  emitItem (AAlign 3)

-- | Header word of a fresh block: count 1 and its layout.
-- The low half: the layout in bits 0–9, the count in bits 10–30 (so it moves by 1024), bit 31
-- immortal. A count that overflows carries into bit 31: the block becomes immortal (it leaks).
-- The high half is the block's field, for layouts from fieldLayouts on (the runtime finds their
-- words and pointer map in _keel_layouts); otherwise their words (bits 32–39) and pointer map
-- (40–55). A free block of no words keeps its free-list link there.
header :: M.Map (Integer, Int, Integer) Integer -> Integer -> Integer
header layouts lid = countUnit .|. template layouts lid

-- | The constant blocks ('lConsts'), immortal, as data lines: given the directives for the
-- 8-byte header, a word and 4 bytes, and the prefix of local labels (a packed slot is the difference of two labels, which
-- assemblers resolve only between local ones). A block's words are written as 'fields' would.
constData :: (String, String, String, String) -> M.Map (Integer, Int, Integer) Integer -> [(Integer, Maybe Atom, [Atom])] -> [String]
constData (quad, wordD, long, local) layouts consts = concat (zipWith block [0 :: Int ..] consts)
  where
    idx = layoutIndex layouts
    lbl i = local ++ "_ks_" ++ show i
    block i (lid, h, as) =
      ["\t" ++ quad ++ " " ++ show ((countUnit .|. templateIdx idx lid) .|. 0x80000000 .|. (maybe 0 (\a -> (value a .&. 0xffffffff) `shiftL` 32) h)), lbl i ++ ":"]
        ++ ["\t" ++ wordD ++ " " ++ word a | a <- take nw as]
        ++ ["\t" ++ long ++ " " ++ slot a | a <- drop nw as]
        ++ ["\t" ++ long ++ " 0" | odd (length as - nw)]
      where
        nw = fromMaybe (length as) (packedFrom (maybe 0 (\(_, _, m) -> m) (keyOfIdx idx lid)) (length as))
        slot a = case a of
          AStatic j -> "(" ++ lbl j ++ " - " ++ lbl i ++ ")/8"
          _ -> error "constData: a packed slot that is not a constant block"
    word a = case a of
      AStatic j -> lbl j
      _ -> show (value a)
    value a = case a of
      AInt n -> n
      _ -> error ("constData: not a constant word: " ++ show a)

-- | Typed 'AsmItem' variant of 'constData' for Apple ARM64 Mach-O (zero string formatting/parsing).
constDataItems :: M.Map (Integer, Int, Integer) Integer -> [(Integer, Maybe Atom, [Atom])] -> [AsmItem]
constDataItems layouts consts = concat (zipWith block [0 :: Int ..] consts)
  where
    idx = layoutIndex layouts
    lbl i = "L_ks_" ++ show i
    block i (lid, h, as) =
      let hdr = fromIntegral ((countUnit .|. templateIdx idx lid) .|. 0x80000000 .|. maybe 0 (\a -> (value a .&. 0xffffffff) `shiftL` 32) h) :: Word64
          li = lbl i
          nw = fromMaybe (length as) (packedFrom (maybe 0 (\(_, _, m) -> m) (keyOfIdx idx lid)) (length as))
       in AQuad hdr
            : ALabel li
            : [word a | a <- take nw as]
            ++ [slot li a | a <- drop nw as]
            ++ [AWord32 0 | odd (length as - nw)]
    slot li a = case a of
      AStatic j -> ALongDiffDiv8 (lbl j) li
      _ -> error "constDataItems: a packed slot that is not a constant block"
    word a = case a of
      AStatic j -> AQuadSym (lbl j) 0
      _ -> AQuad (fromIntegral (value a))
    value a = case a of
      AInt n -> n
      _ -> error ("constDataItems: not a constant word: " ++ show a)

-- | A header without its count.
template :: M.Map (Integer, Int, Integer) Integer -> Integer -> Integer
template layouts lid = case [(n, bm) | ((_, n, bm), i) <- M.toList layouts, i == lid, lid < fieldLayouts] of
  (n, bm) : _ -> lid .|. (toInteger n `shiftL` 32) .|. (bm `shiftL` 40)
  [] -> lid

-- | The common right-hand sides, computed straight into register @d@ from their operands'
-- registers; False for the rest (rhsCode computes those into x0).
rhsInto :: Slots -> Reg -> Rhs -> G Bool
rhsInto slots d rhs = case rhs of
  RAtom a -> atomR slots d a >> pure True
  RPrim Eq _ a b -> compare' a b cEQ
  RPrim Lt it a b -> compare' a b (if signed it then cLT else cLO)
  RPrim (Arith ov aop) (IntTy sgn 64) a b
    | ov `elem` [Wrap, Checked], aop `elem` [Add, Sub] -> do
        (ra, rb) <- operandsR slots a b
        let isSub = aop == Sub
            isS = ov == Checked
        case rb of
          OpImm v -> inst (AAddSubImm True isSub isS d ra v)
          OpReg r -> inst (AAddSubReg True isSub isS d ra r 0 0)
        when isS $
          jumpIfCond (if sgn then cVS else if aop == Add then cCS else cLO) "_keel_panic_overflow"
        pure True
    | ov `elem` [Wrap, Checked], aop == Mul -> do
        ra <- operandR slots 9 a
        rb <- operandR slots 10 b
        when (ov == Checked) $ -- the high half first: d may share a register with an operand
          inst (AMulH sgn 11 ra rb)
        inst (AMul d ra rb)
        when (ov == Checked) $
          if sgn
            then inst (ACmpReg True 11 d 2 63) >> jumpIfCond cNE "_keel_panic_overflow"
            else jumpIfCbz True 11 "_keel_panic_overflow"
        pure True
  -- Canonical (sign- or zero-extended) operands give a canonical result: any width.
  RPrim (Bits bop) _ a b | bop `elem` [And, Or, Xor] -> do
    ra <- operandR slots 9 a
    rb <- operandR slots 10 b
    let opc = case bop of And -> 0; Or -> 1; _ -> 2
    inst (ALogicReg True opc d ra rb)
    pure True
  RField a i -> do
    ra <- operandR slots 9 a
    inst (ALdrImm 0 d ra (fromIntegral (8 * i)))
    pure True
  RRel a i -> do
    ra <- operandR slots 9 a
    inst (ALdrImm 2 10 ra (fromIntegral (4 * i)))
    inst (AAddSubReg True False False d ra 10 0 3)
    pure True
  RHeader a sgn -> do
    ra <- operandR slots 9 a
    inst (headerLoadInst sgn d ra (-4))
    pure True
  -- To a 64-bit type the canonical form doesn't change: a move. Narrower: re-extend.
  RConv to a | bits to == 64 -> atomR slots d a >> pure True
  RConv to@(IntTy sgn n) a -> do
    ra <- operandR slots 9 a
    inst $ case () of
      _ | sgn -> ASxt (case n of 8 -> 7; 16 -> 15; _ -> 31) d ra
        | n == 32 -> AMov False d ra
        | otherwise -> ALogicImm True 0 d ra (fromIntegral (snd (intRange to)))
    pure True
  -- A shift by a constant in range: one instruction. A right shift of a canonical value stays
  -- canonical; a left shift only at 64 bits, where nothing needs re-extending.
  RPrim (Bits bop) (IntTy sgn n) a (AInt k)
    | k >= 0, k < 64, bop == Shr || (bop == Shl && n == 64) -> do
        ra <- operandR slots 9 a
        let kind = if bop == Shl then 0 else if sgn then 2 else 1
        inst (AShiftImm True kind d ra (fromIntegral k))
        pure True
  -- Division by a constant that is neither 0 nor -1 can't panic.
  RPrim (Arith Checked aop) (IntTy sgn _) a (AInt k)
    | aop `elem` [Div, Rem], k /= 0, k /= -1 || not sgn -> do
        ra <- operandR slots 9 a
        movImmR 10 k
        inst (ADiv sgn 11 ra 10)
        inst (if aop == Div then AMov True d 11 else AMsub d 11 10 ra)
        pure True
  RArray ALength _ [a] -> do
    ra <- operandR slots 9 a
    inst (ALdrImm 0 d ra 0)
    pure True
  RArray AGet e [a, i] -> do
    ra <- operandR slots 9 a
    ri <- operandR slots 10 i
    inst (ALdrImm 0 11 ra 0)
    inst (ACmpReg True ri 11 0 0)
    jumpIfCond cHS "_keel_panic_bounds" -- unsigned: a negative index is out of bounds too
    elementR e d ra ri
    pure True
  RIndex a i e -> do
    ra <- operandR slots 9 a
    ri <- operandR slots 10 i
    elementR e d ra ri
    pure True
  -- A unique array: store in place. A shared one is copied by the runtime, off the main path.
  -- ponytail: pointer elements always go to the runtime, which drops the one replaced.
  RArray ASet e [a, i, v] | e /= EPtr -> do
    lSlow <- newLabel
    lDone <- newLabel
    ra <- operandR slots 9 a
    ri <- operandR slots 10 i
    rv <- operandR slots 12 v
    inst (ALdrImm 0 11 ra 0)
    inst (ACmpReg True ri 11 0 0)
    jumpIfCond cHS "_keel_panic_bounds"
    inst (ALdrImm 1 11 ra (-8))
    inst (AShiftImm False 1 11 11 (fromIntegral countShift)) -- count plus flags: exactly 1 is unique
    inst (ACmpImm False False 11 1)
    inst (ABCond cNE lSlow)
    let (kind, sh) = case e of
          ENarrow _ -> (1, 2)
          EByte _ -> (3, 0)
          _ -> (0, 3)
    inst (AAddSubReg True False False 11 ra ri 0 sh)
    inst (AStrImm kind rv 11 16)
    unless (d == ra) $ inst (AMov True d ra)
    emitLabel lDone
    let slow = do
          emitLabel lSlow
          forM_ (zip [0 ..] [a, i, v]) $ \(r, x) -> atomR slots r x
          inst (ABl "_keel_array_set")
          unless (d == 0) $ inst (AMov True d 0)
          inst (AB lDone)
    modify' (\st -> st {gsCold = slow : gsCold st})
    pure True
  _ -> pure False
  where
    compare' a b cond = do
      compareAtoms slots a b
      inst (ACset d cond)
      pure True

-- | Load element ri of array ra into d (uses x11).
elementR :: Elem -> Reg -> Reg -> Reg -> G ()
elementR e d ra ri = case e of
  EByte sgn -> do
    inst (AAddSubReg True False False 11 ra ri 0 0)
    inst (ALdrImm (if sgn then 4 else 3) d 11 16)
  ENarrow sgn -> do
    inst (AAddSubReg True False False 11 ra ri 0 2)
    inst (headerLoadInst sgn d 11 16)
  _ -> do
    inst (AAddSubReg True False False 11 ra ri 0 3)
    inst (ALdrImm 0 d 11 16)

element :: Elem -> String -> String -> String -> G ()
element e d ra ri = elementR e (parseXReg d) (parseXReg ra) (parseXReg ri)

-- | Load the header field into register x…: sign- or zero-extended to the canonical form.
headerLoadInst :: Bool -> Reg -> Reg -> Int32 -> AInst
headerLoadInst sgn d ra off = ALdrImm (if sgn then 2 else 1) d ra off

headerRead :: Bool -> String -> String
headerRead sgn d = if sgn then "ldrsw " ++ d else "ldr w" ++ drop 1 d

-- | Compute a right-hand side into x0.
rhsCode :: Slots -> Rhs -> G ()
rhsCode slots rhs = case rhs of
  RJoin {} -> error "RJoin: only 32-bit targets lower to it"
  RAtom a -> atomR slots 0 a
  RPrim op it a b -> do
    atomR slots 9 a
    atomR slots 10 b
    case op of
      Eq -> inst (ACmpReg True 9 10 0 0) >> inst (ACset 0 cEQ)
      Lt -> inst (ACmpReg True 9 10 0 0) >> inst (ACset 0 (if signed it then cLT else cLO))
      Arith _ aop | aop `elem` [Div, Rem] -> divide it aop
      Arith ov aop -> arith it ov aop
      Bits bop -> bitwise it bop
  RCall f a -> do
    atomR slots 0 f
    atomR slots 1 a
    inst (ALdrImm 0 16 0 0)
    inst (ABr True 16)
  RCallKnown i as -> do
    forM_ (zip [1 :: Reg ..] as) $ \(r, a) -> atomR slots r a
    inst (ABl ("_kf_" ++ show i))
  RClosure i fvs lid -> do
    alloc (1 + length fvs) lid
    addressR 11 ("_kf_" ++ show i)
    inst (AStrImm 0 11 0 0)
    storeAll 1 fvs
  RCodata is fvs lid -> do
    alloc (length is + length fvs) lid
    forM_ (zip [0 :: Int ..] is) $ \(j, i) -> do
      addressR 11 ("_kf_" ++ show i)
      inst (AStrImm 0 11 0 (fromIntegral (8 * j)))
    storeAll (length is) fvs
  RProj a i -> do
    atomR slots 0 a
    inst (AMovImm True 1 0)
    inst (ALdrImm 0 16 0 (fromIntegral (8 * i)))
    inst (ABr True 16)
  RAlloc lid h as -> do
    alloc (length as) lid
    fields lid h as
  RAllocAt tok lid h as -> do
    -- In place if the token holds a block (it was unique); otherwise allocate.
    lFresh <- newLabel
    lDone <- newLabel
    loadR slots 0 tok
    inst (ACbz True False 0 lFresh)
    gets (\st -> countUnit .|. templateIdx (gsLayoutIdx st) lid) >>= movImmR 15
    inst (AStrImm 0 15 0 (-8))
    par <- gets gsPar
    if par
      then do
        inst (ALdrImm 0 14 28 64)
        inst (AAddSubImm True False False 14 14 1)
        inst (AStrImm 0 14 28 64)
      else do
        addressR 13 "_keel_stats"
        inst (ALdrImm 0 14 13 16)
        inst (AAddSubImm True False False 14 14 1)
        inst (AStrImm 0 14 13 16)
    inst (AB lDone)
    emitLabel lFresh
    alloc (length as) lid
    emitLabel lDone
    fields lid h as
  RField a i -> do
    atomR slots 9 a
    inst (ALdrImm 0 0 9 (fromIntegral (8 * i)))
  RCell k v -> do
    atomR slots 9 k
    mapM_ (atomR slots 11) v
    addressR 10 "_keel_cells"
    case v of
      Nothing -> inst (ALdStReg True 0 10 9 True)
      Just _ -> inst (ALdStReg False 11 10 9 True) >> inst (AMovImm True 0 0)
  RRel a i -> do
    atomR slots 9 a
    inst (ALdrImm 2 10 9 (fromIntegral (4 * i)))
    inst (AAddSubReg True False False 0 9 10 0 3)
  RHeader a sgn -> atomR slots 9 a >> inst (headerLoadInst sgn 0 9 (-4))
  RSetField a i b -> do
    ra <- operandR slots 9 a
    rb <- operandR slots 10 b
    inst (AStrImm 0 rb ra (fromIntegral (8 * i)))
    inst (AMovImm True 0 0)
  RPushHandler cs lid -> do
    alloc (2 + 2 * length cs) lid
    par <- gets gsPar
    if par then inst (ALdrImm 0 11 28 40) else addressR 12 "_keel_handlers" >> inst (ALdrImm 0 11 12 0)
    inst (AStrImm 0 11 0 0) -- the enclosing frame
    movImmR 11 (toInteger (length cs))
    inst (AStrImm 0 11 0 8)
    forM_ (zip [0 :: Int ..] cs) $ \(i, (n, a)) -> do
      movImmR 11 (toInteger n)
      inst (AStrImm 0 11 0 (fromIntegral (8 * (2 + 2 * i))))
      atomR slots 11 a
      inst (AStrImm 0 11 0 (fromIntegral (8 * (3 + 2 * i))))
    if par then inst (AStrImm 0 0 28 40) else inst (AStrImm 0 0 12 0)
  RPopHandler a -> do
    atomR slots 0 a
    inst (ALdrImm 0 9 0 0)
    par <- gets gsPar
    if par then inst (AStrImm 0 9 28 40) else addressR 10 "_keel_handlers" >> inst (AStrImm 0 9 10 0)
    inst (ABl "_keel_drop")
    inst (AMovImm True 0 0)
  RConv to a -> do
    -- Canonical values already have the right 64-bit pattern; narrow targets re-extend.
    atomR slots 0 a
    canonical to
  -- f64 lives in general registers as its bits; d0 and d1 hold it for the operation.
  RFPrim op a b -> do
    atomR slots 9 a
    atomR slots 10 b
    inst (AFmovToD 0 9)
    inst (AFmovToD 1 10)
    case op of
      Eq -> inst (AFcmp 0 1) >> inst (ACset 0 cEQ)
      Lt -> inst (AFcmp 0 1) >> inst (ACset 0 cMI) -- mi: less and ordered (NaN gives false)
      Arith _ aop -> do
        let fpOp = case aop of Add -> 0; Sub -> 1; Mul -> 2; _ -> 3
        inst (AFpBin fpOp 0 0 1)
        inst (AFmovFromD 0 0)
      _ -> error "float primitive"
  RFOfInt it a -> do
    atomR slots 9 a
    inst (ACvtToFp (signed it) 0 9)
    inst (AFmovFromD 0 0)
  RFloat op as -> do
    forM_ (zip [9, 10 :: Reg] as) $ \(r, a) -> atomR slots r a
    inst (AFmovToD 0 9)
    when (length as > 1) (inst (AFmovToD 1 10))
    case op of
      -- fcvtz saturates to 64 bits with NaN giving 0; narrower types clamp on.
      FToInt it@(IntTy sgn n) -> do
        inst (ACvtFromFp sgn 0 0)
        when (n < 64) $ do
          let (lo, hi) = intRange it
          movImmR 9 hi
          inst (ACmpReg True 0 9 0 0)
          inst (ACsel 0 0 9 (if sgn then cLT else cLO))
          when sgn $ do
            movImmR 9 lo
            inst (ACmpReg True 0 9 0 0)
            inst (ACsel 0 0 9 cGT)
      FGe -> inst (AFcmp 0 1) >> inst (ACset 0 cGE) -- ge: false when unordered
      FSqrt -> inst (AFsqrt 0 0) >> inst (AFmovFromD 0 0)
      FLibm f -> inst (ABl ('_' : f)) >> inst (AFmovFromD 0 0)
      _ -> error ("float operation " ++ show op ++ " is a copy")
  RPerform n a -> do
    atomR slots 1 a
    movImmR 0 (toInteger n)
    inst (ABl "_keel_perform")
  -- ponytail: hosted targets have no MMIO or Hart, so only a handler takes these: build the pair.
  RPerform2 n lid a b -> do
    rhsCode slots (RAlloc lid Nothing [a, b])
    inst (AMov True 1 0)
    movImmR 0 (toInteger n)
    inst (ABl "_keel_perform")
  RArena True -> inst (ABl "_keel_arena_open")
  RArena False -> inst (ABl "_keel_arena_close")
  RPar f g lid -> do
    atomR slots 0 f
    atomR slots 1 g
    t <- gets (\st -> templateIdx (gsLayoutIdx st) lid)
    movImmR 2 t
    inst (ABl "_keel_par")
  RParMap f xs eIn eOut -> do
    atomR slots 0 f
    atomR slots 1 xs
    let eInCode = elemKind eIn + case eIn of ENarrow True -> 4; EByte True -> 4; _ -> 0
    movImmR 2 (eInCode .|. (elemKind eOut `shiftL` 4))
    inst (ABl "_keel_par_map")
  RThreadSpawn f _ -> atomR slots 0 f >> inst (ABl "_keel_spawn")
  RThreadJoin h -> atomR slots 0 h >> inst (ABl "_keel_join")
  RChanNew lid -> gets (\st -> templateIdx (gsLayoutIdx st) lid) >>= movImmR 0 >> inst (ABl "_keel_chan_new")
  RChanSend tx v ptr -> do
    atomR slots 0 tx
    atomR slots 1 v
    movImmR 2 (if ptr then 1 else 0)
    inst (ABl "_keel_chan_send")
  RChanClose tx -> atomR slots 0 tx >> inst (ABl "_keel_chan_close")
  RChanRecv rx noneLid someLid pairLid -> do
    atomR slots 0 rx
    gets (\st -> templateIdx (gsLayoutIdx st) noneLid) >>= movImmR 1
    gets (\st -> templateIdx (gsLayoutIdx st) someLid) >>= movImmR 2
    gets (\st -> templateIdx (gsLayoutIdx st) pairLid) >>= movImmR 9
    inst (ABl "_keel_chan_recv")
  -- Arrays (spec/memory.md): length and get read the block; the rest are runtime routines.
  RArray ALength _ [a] -> atomR slots 9 a >> inst (ALdrImm 0 0 9 0)
  RArray AGet e [a, i] -> do
    atomR slots 9 a
    atomR slots 10 i
    inst (ALdrImm 0 11 9 0)
    inst (ACmpReg True 10 11 0 0)
    jumpIfCond cHS "_keel_panic_bounds" -- unsigned: a negative index is out of bounds too
    elementR e 0 9 10
  RIndex a i e -> atomR slots 9 a >> atomR slots 10 i >> elementR e 0 9 10
  RArray op e as -> do
    forM_ (zip [0 :: Reg ..] as) $ \(r, a) -> atomR slots r a
    case op of
      AEmpty -> inst (AMovImm True 0 0) >> inst (AMovImm True 1 (fromIntegral (elemKind e))) >> inst (ABl "_keel_array_alloc")
      ANew -> inst (AMovImm True 2 (fromIntegral (elemKind e))) >> inst (ABl "_keel_array_new")
      ASet -> inst (ABl "_keel_array_set")
      ACompare -> inst (ABl "_keel_bytes_compare")
      -- A unique array with room: store and count, without calling the runtime.
      APush -> do
        lSlow <- newLabel
        lDone <- newLabel
        inst (ALdpStp True 0 9 10 0 0)
        inst (ACmpReg True 9 10 0 0)
        inst (ABCond cHS lSlow)
        inst (ALdrImm 1 11 0 (-8))
        inst (AShiftImm False 1 11 11 (fromIntegral countShift))
        inst (ACmpImm False False 11 1)
        inst (ABCond cNE lSlow)
        case e of
          ENarrow _ -> inst (AAddSubReg True False False 11 0 9 0 2) >> inst (AStrImm 1 1 11 16)
          EByte _ -> inst (AAddSubReg True False False 11 0 9 0 0) >> inst (AStrImm 3 1 11 16)
          _ -> inst (AAddSubReg True False False 11 0 9 0 3) >> inst (AStrImm 0 1 11 16)
        inst (AAddSubImm True False False 9 9 1)
        inst (AStrImm 0 9 0 0)
        inst (AB lDone)
        emitLabel lSlow
        inst (ABl "_keel_array_push")
        emitLabel lDone
      _ -> inst (ABl "_keel_array_pop")
  where
    storeAll :: Int -> [String] -> G ()
    storeAll from vs = storeWords from (map AVar vs)
    storeWords :: Int -> [Atom] -> G ()
    storeWords j as = case as of
      a1 : a2 : more | 8 * j <= 504 -> do
        r1 <- operandR slots 11 a1
        r2 <- operandR slots 12 a2
        inst (ALdpStp False 0 r1 r2 0 (fromIntegral (8 * j)))
        storeWords (j + 2) more
      a : more -> do
        r <- operandR slots 11 a
        inst (AStrImm 0 r 0 (fromIntegral (8 * j)))
        storeWords (j + 1) more
      [] -> pure ()
    fields :: Integer -> Maybe Atom -> [Atom] -> G ()
    -- A packed layout's pointers go in 4-byte slots after its words, relative to the block.
    fields lid h as = do
      bm <- gets (\st -> maybe 0 (\(_, _, m) -> m) (keyOfIdx (gsLayoutIdx st) lid))
      let nw = fromMaybe (length as) (packedFrom bm (length as))
      forM_ h $ \a -> do
        r <- operandR slots 11 a
        inst (AStrImm 1 r 0 (-4))
      storeWords 0 (take nw as)
      forM_ (zip [nw ..] (drop nw as)) $ \(j, a) -> do
        r <- operandR slots 11 a
        inst (AAddSubReg True True False 11 r 0 0 0)
        inst (AShiftImm True 2 11 11 3)
        inst (AStrImm 1 11 0 (fromIntegral (4 * (nw + j))))

-- | Integer arithmetic (spec §2.5) with x9, x10 as operands and the result in x0. Values are
-- canonical: sign- or zero-extended to 64 bits by their type.
arith :: IntTy -> Overflow -> ArithOp -> G ()
arith it@(IntTy sgn n) ov aop
  | ov == Wrap = do
      plain
      when narrow extend
  | otherwise = do
      lOvf <- if ov == Checked then pure "_keel_panic_overflow" else newLabel
      detect lOvf
      case ov of
        Saturate -> do
          lDone <- newLabel
          inst (AB lDone)
          emitLabel lOvf
          saturate
          emitLabel lDone
        Optional -> do
          lDone <- newLabel
          (none, some) <- gets (\st -> optionLayouts (gsLayouts st) it)
          inst (AMov True 12 0) -- the allocator leaves x9–x12 alone
          if narrow
            then alloc 0 some >> inst (AStrImm 1 12 0 (-4))
            else alloc 1 some >> inst (AStrImm 0 12 0 0)
          inst (AB lDone)
          emitLabel lOvf
          atomR (Slots M.empty [] Nothing Nothing M.empty [] S.empty Nothing True) 0 (ANullary none)
          emitLabel lDone
        _ -> pure ()
  where
    narrow = n < 64
    (lo, hi) = intRange it
    plain = inst $ case aop of
      Add -> AAddSubReg True False False 0 9 10 0 0
      Sub -> AAddSubReg True True False 0 9 10 0 0
      _ -> AMul 0 9 10
    extend
      | sgn = inst (ASxt (case n of 8 -> 7; 16 -> 15; _ -> 31) 0 0)
      | otherwise = inst (ALogicImm True 0 0 0 (fromIntegral hi))
    -- Branch to lOvf when the exact result doesn't fit.
    detect lOvf
      | narrow && sgn = do
          plain -- exact: narrow operands can't overflow 64 bits
          movImmR 11 lo
          inst (ACmpReg True 0 11 0 0)
          jumpIfCond cLT lOvf
          movImmR 11 hi
          inst (ACmpReg True 0 11 0 0)
          jumpIfCond cGT lOvf
      | narrow = do
          plain -- unsigned: a negative result is also above hi when compared unsigned
          movImmR 11 hi
          inst (ACmpReg True 0 11 0 0)
          jumpIfCond cHI lOvf
      | otherwise = case (aop, sgn) of
          (Add, True) -> inst (AAddSubReg True False True 0 9 10 0 0) >> jumpIfCond cVS lOvf
          (Sub, True) -> inst (AAddSubReg True True True 0 9 10 0 0) >> jumpIfCond cVS lOvf
          (_, True) -> do -- Mul (division never reaches here: see divide)
            inst (AMul 0 9 10)
            inst (AMulH True 11 9 10)
            inst (ACmpReg True 11 0 2 63)
            jumpIfCond cNE lOvf
          (Add, False) -> inst (AAddSubReg True False True 0 9 10 0 0) >> jumpIfCond cCS lOvf
          (Sub, False) -> inst (AAddSubReg True True True 0 9 10 0 0) >> jumpIfCond cLO lOvf
          (_, False) -> do -- Mul
            inst (AMul 0 9 10)
            inst (AMulH False 11 9 10)
            jumpIfCbz True 11 lOvf
    -- The bound in the direction of the overflow.
    saturate
      | narrow && sgn = do
          movImmR 11 lo
          movImmR 12 hi
          inst (ACmpReg True 0 11 0 0)
          inst (ACsel 0 11 12 cLT)
      | not sgn = if aop == Sub then inst (AMovImm True 0 0) else movImmR 0 hi
      | otherwise = do
          movImmR 11 lo
          movImmR 12 hi
          -- add/sub overflow toward the sign of a; mul toward the sign of a·b
          if aop == Mul then inst (ALogicReg True 2 13 9 10) >> inst (ACmpImm True False 13 0) else inst (ACmpImm True False 9 0)
          inst (ACsel 0 11 12 cLT)

-- | Checked division with x9, x10 as operands and the result in x0. Canonical values divide
-- exactly in 64 bits; the only overflow is min / -1, caught by a range check for narrow types
-- and explicitly for i64 (the hardware returns min without trapping).
divide :: IntTy -> ArithOp -> G ()
divide it@(IntTy sgn n) aop = do
  jumpIfCbz False 10 "_keel_panic_div"
  when (sgn && n == 64 && aop == Div) $ do
    lOk <- newLabel
    inst (ACmpImm True True 10 1)
    inst (ABCond cNE lOk)
    movImmR 11 (fst (intRange it))
    inst (ACmpReg True 9 11 0 0)
    jumpIfCond cEQ "_keel_panic_overflow"
    emitLabel lOk
  case aop of
    Div -> inst (ADiv sgn 0 9 10)
    _ -> inst (ADiv sgn 11 9 10) >> inst (AMsub 0 11 10 9)
  when (sgn && n < 64 && aop == Div) $ do
    movImmR 11 (snd (intRange it))
    inst (ACmpReg True 0 11 0 0)
    jumpIfCond cGT "_keel_panic_overflow"

-- | Re-extend x0 to the canonical form of an integer type (no-op for 64-bit types).
canonical :: IntTy -> G ()
canonical it@(IntTy sgn n)
  | n == 64 = pure ()
  | sgn = inst (ASxt (case n of 8 -> 7; 16 -> 15; _ -> 31) 0 0)
  | otherwise = inst (ALogicImm True 0 0 0 (fromIntegral (snd (intRange it))))

-- | Bitwise operations with x9, x10 as operands and the result in x0, matching the evaluator:
-- a shift by a negative amount is a shift by 0, and by 64 or more shifts everything out.
bitwise :: IntTy -> BitOp -> G ()
bitwise it@(IntTy sgn n) bop = case bop of
  And -> inst (ALogicReg True 0 0 9 10)
  Or -> inst (ALogicReg True 1 0 9 10)
  Xor -> inst (ALogicReg True 2 0 9 10)
  Shl -> shift 0 >> when (n < 64) extend
  Shr -> shift (if sgn then 2 else 1)
  where
    (_, hi) = intRange it
    extend
      | sgn = inst (ASxt (case n of 8 -> 7; 16 -> 15; _ -> 31) 0 0)
      | otherwise = inst (ALogicImm True 0 0 0 (fromIntegral hi))
    shift kind = do
      lBig <- newLabel
      lDone <- newLabel
      when sgn $ inst (ACmpImm True False 10 0) >> inst (ACsel 10 31 10 cLT)
      inst (ACmpImm True False 10 63)
      inst (ABCond cHI lBig)
      inst (AShiftReg True kind 0 9 10)
      inst (AB lDone)
      emitLabel lBig
      if kind == 2 then inst (AShiftImm True 2 0 9 63) else inst (AMovImm True 0 0)
      emitLabel lDone

-- Results ---------------------------------------------------------------------------------

-- | Closed types whose values may need printing, starting from @main@'s type, with labels.
printerTypes :: [Decl] -> Ty -> M.Map String (Ty, String)
printerTypes decls t0 = go M.empty [t0]
  where
    go acc [] = acc
    go acc (t : ts)
      | M.member (prettyTy t) acc || M.size acc >= 500 = go acc ts
      | otherwise = go (M.insert (prettyTy t) (t, "_kp_" ++ show (M.size acc)) acc) (deps t ++ ts)
    deps t = case t of
      TData "Array" [a] -> [a]
      TBox a -> [a]
      TPair a b -> [a, b]
      TData d tys | Just (ps, cs) <- dataOf decls d -> concatMap (map (substTy (M.fromList (zip ps tys)) M.empty) . (if listData decls == Just d then take 1 else id) . snd) cs
      _ -> []

dataOf :: [Decl] -> String -> Maybe ([String], [(String, [Ty])])
dataOf decls d = case [(ps, cs) | Data _ d' ps cs <- decls, d' == d] of
  r : _ -> Just r
  [] -> Nothing

-- | A printer: value in x0 (borrowed), prints it in the reference evaluator's format.
emitPrinter :: [Decl] -> M.Map String (Ty, String) -> String -> Ty -> G ()
emitPrinter decls printers lbl t = do
  let enums = enumsOf decls
      rep = enumTy enums
  line "\t.p2align 2"
  line (lbl ++ ":\t\t\t// print " ++ prettyTy t)
  ins "stp x29, x30, [sp, #-16]!"
  ins "mov x29, sp"
  ins "sub sp, sp, #32"
  ins "str x0, [sp, #16]" -- the value; [sp] is printf's argument area
  case t of
    TInt (IntTy sgn _) -> do
      ins "str x0, [sp]"
      l <- str (if sgn then "%lld" else "%llu")
      address "x0" l
      ins "bl _printf"
    TFloat -> do
      -- its IEEE bits, as the evaluator shows it
      ins "str x0, [sp]"
      l <- str "0x%llx"
      address "x0" l
      ins "bl _printf"
    TBool -> do
      lFalse <- newLabel
      lDone <- newLabel
      ins ("cbz x0, " ++ lFalse)
      printStr "true"
      ins ("b " ++ lDone)
      line (lFalse ++ ":")
      printStr "false"
      line (lDone ++ ":")
    TUnit -> printStr "()"
    TBox a -> printStr "box " >> field (Right (-1, False)) a
    TPair a b -> do
      printStr "("
      field (Right (0, False)) a
      printStr ", "
      field (Right (1, False)) b
      printStr ")"
    -- An enum is its constructor's number.
    TData d _ | Just (_, cs) <- dataOf decls d, d `S.member` enums -> do
      lDone <- newLabel
      forM_ cs $ \(c, _) -> do
        lNext <- newLabel
        ins "ldr x9, [sp, #16]"
        movImm "x10" (conNumbers decls M.! c)
        ins "cmp x9, x10"
        ins ("b.ne " ++ lNext)
        printStr c
        ins ("b " ++ lDone)
        line (lNext ++ ":")
      line (lDone ++ ":")
    TData d tys | Just (ps, cs) <- dataOf decls d -> do
      let subst = substTy (M.fromList (zip ps tys)) M.empty
      layouts <- gets gsLayouts
      lIdx <- gets gsLayoutIdx
      -- Constructors never built at this type have no layout, and no block to print.
      let built = [(c, fts, lid, h, ws) | (c, fs) <- cs, let fts = map subst fs, let (key, h, ws) = dataLayoutKey 64 (conNumbers decls M.! c) (map rep fts), Just lid <- [M.lookup key layouts]]
          place (lid, h, ws) i ft =
            let w = fromMaybe i (elemIndex i ws)
                rel = case keyOfIdx lIdx lid of
                  Just (_, _, bm) | Just nw <- packedFrom bm (length ws), w >= nw -> Just (nw + w)
                  _ -> Nothing
             in if h == Just i then Left (case ft of TInt it -> signed it; _ -> False) else Right (maybe (w, False) (,True) rel)
      -- A list: from Cons to Cons, each in the value's slot in turn, until Nil.
      if listData decls == Just d
        then do
          printStr "["
          forM_ [(fts, (lid, h, ws)) | ("Cons", fts, lid, h, ws) <- built] $ \(fts, l@(lid, _, _)) -> do
            lItem <- newLabel
            lNil <- newLabel
            let toNil = ins "ldr x9, [sp, #16]" >> ins "ldr w9, [x9, #-8]" >> ins ("and w9, w9, #" ++ show layoutMask) >> movImm "x10" lid >> ins "cmp x9, x10" >> ins ("b.ne " ++ lNil)
                item k = load (place l k (fts !! k))
            toNil
            line (lItem ++ ":")
            item 0 >> callPrinter (head fts)
            item 1 >> ins "str x0, [sp, #16]"
            toNil
            printStr ", "
            ins ("b " ++ lItem)
            line (lNil ++ ":")
          printStr "]"
        else do
          lDone <- newLabel
          labels <- mapM (const newLabel) built
          ins "ldr x9, [sp, #16]"
          ins "ldr w9, [x9, #-8]"
          ins ("and w9, w9, #" ++ show layoutMask)
          forM_ (zip built labels) $ \((_, _, lid, _, _), l) -> do
            movImm "x10" lid
            ins "cmp x9, x10"
            ins ("b.eq " ++ l)
          ins ("b " ++ lDone)
          forM_ (zip built labels) $ \((c, fts, lid, h, ws), l) -> do
            line (l ++ ":")
            printStr c
            unless (null fts) $ do
              printStr "("
              forM_ (zip [0 :: Int ..] fts) $ \(i, ft) -> do
                when (i > 0) $ printStr ", "
                field (place (lid, h, ws) i ft) ft
              printStr ")"
            ins ("b " ++ lDone)
          line (lDone ++ ":")
    TData "Array" [a] -> do
      lLoop <- newLabel
      lFirst <- newLabel
      lDone <- newLabel
      printStr "["
      ins "str xzr, [sp, #24]" -- the index
      line (lLoop ++ ":")
      ins "ldp x9, x11, [sp, #16]"
      ins "ldr x10, [x9]"
      ins "cmp x11, x10"
      ins ("b.hs " ++ lDone)
      ins ("cbz x11, " ++ lFirst)
      printStr ", "
      line (lFirst ++ ":")
      ins "ldp x9, x11, [sp, #16]"
      element (elemOf (rep a)) "x0" "x9" "x11"
      maybe (printStr "...") (\(_, l) -> ins ("bl " ++ l)) (M.lookup (prettyTy a) printers)
      ins "ldr x11, [sp, #24]"
      ins "add x11, x11, #1"
      ins "str x11, [sp, #24]"
      ins ("b " ++ lLoop)
      line (lDone ++ ":")
      printStr "]"
    TData _ _ -> printStr "<codata>"
    _ -> printStr "<closure>"
  epilogue
  ins "ret"
  where
    -- Print word i of the block (-1: the value itself; with True, packed pointer slot i), or
    -- its header field (Left: whether signed), with its type's printer.
    field :: Either Bool (Int, Bool) -> Ty -> G ()
    field place ft = load place >> callPrinter ft
    load place = do
      ins "ldr x0, [sp, #16]"
      case place of
        Left sgn -> ins (headerRead sgn "x0" ++ ", [x0, #-4]")
        Right (i, True) -> ins ("ldrsw x9, [x0, #" ++ show (4 * i) ++ "]") >> ins "add x0, x0, x9, lsl #3"
        Right (i, _) -> when (i >= 0) $ ins ("ldr x0, [x0, #" ++ show (8 * i) ++ "]")
    callPrinter ft =
      case M.lookup (prettyTy ft) printers of
        Just (_, l) -> ins ("bl " ++ l)
        Nothing -> printStr "..."

-- | @_main@ runs the Keel main, prints its result as a last line, drops it, and with
-- KEEL_STATS set reports the allocator counters on stderr.
emitEntry :: S.Set String -> M.Map String (Ty, String) -> Ty -> G ()
emitEntry enums printers t = do
  par <- gets gsPar
  line "\t.globl _main"
  line "\t.p2align 2"
  line "_main:"
  ins "stp x29, x30, [sp, #-16]!"
  ins "mov x29, sp"
  ins "sub sp, sp, #64"
  when par $ do
    ins "str x28, [sp, #56]"
    address "x28" "_keel_main_ctx"
    ins "bl _keel_pool_init"
  ins "mov x0, #0"
  ins "bl _kf_main"
  ins "str x0, [sp, #48]"
  printStr "result: "
  ins "ldr x0, [sp, #48]"
  forM_ (M.lookup (prettyTy t) printers) $ \(_, l) -> ins ("bl " ++ l)
  printStr "\n"
  when (isPtr (enumTy enums t)) $ ins "ldr x0, [sp, #48]" >> ins "bl _keel_drop"
  when par $ ins "bl _keel_pool_shutdown"
  lNoStats <- newLabel
  name <- str "KEEL_STATS"
  address "x0" name
  ins "bl _getenv"
  ins ("cbz x0, " ++ lNoStats)
  -- dprintf(2, fmt, allocs, recycled, in-place, freed, live): variadic arguments on the stack
  address "x13" "_keel_stats"
  ins "ldp x9, x10, [x13]"
  ins "ldp x11, x12, [x13, #16]"
  ins "stp x9, x10, [sp]"
  ins "stp x11, x12, [sp, #16]"
  ins "add x14, x9, x10"
  ins "add x14, x14, x11"
  ins "sub x14, x14, x12"
  ins "str x14, [sp, #32]"
  fmt <- str "keel-stats: allocs=%lld recycled=%lld inplace=%lld freed=%lld live=%lld\n"
  ins "mov x0, #2"
  address "x1" fmt
  ins "bl _dprintf"
  line (lNoStats ++ ":")
  when par $ ins "ldr x28, [sp, #56]"
  ins "mov x0, #0"
  epilogue
  ins "ret"

-- Runtime ---------------------------------------------------------------------------------

-- | Allocation, reference counting and panics. Header word: bits 0–31 reference count (bit 31
-- marks an immortal static block, 0 a freed one), 32–47 payload size in words, 48–63 pointer
-- map. Statistics at @_keel_stats@: fresh allocations, recycled, in place, freed.
-- | The portable assembler ("Keel.Asm") for the shared runtime: A = x0–x2, T = x13–x16 (what
-- the allocator may clobber), then x9–x12.
asmArm :: Bool -> K.Asm G
asmArm par =
  K.Asm
    { K.wordBytes = 8
    , K.usesPar = par
    , K.mov = \d o -> case o of
        K.R s -> ins ("mov " ++ x d ++ ", " ++ x s)
        K.I n -> movImm (x d) n
    , K.op = \o d a b -> ins (opName o ++ " " ++ x d ++ ", " ++ x a ++ ", " ++ opnd b)
    , K.load = \wd d b off -> ins (loadName wd ++ " " ++ sized wd d ++ ", " ++ at b off)
    , K.store = \wd v b off -> ins (storeName wd ++ " " ++ (if wd == K.Word then x v else 'w' : drop 1 (x v)) ++ ", " ++ at b off)
    , K.loadIx = \d b i k -> ins ("ldr " ++ x d ++ ", [" ++ x b ++ ", " ++ x i ++ ", lsl #" ++ show k ++ "]")
    , K.storeIx = \v b i k _ -> ins ("str " ++ x v ++ ", [" ++ x b ++ ", " ++ x i ++ ", lsl #" ++ show k ++ "]")
    , K.addScaled = \d a b k -> ins ("add " ++ x d ++ ", " ++ x a ++ ", " ++ x b ++ ", lsl #" ++ show k)
    , K.branch = \c r o l -> case (c, o) of
        (K.Eq, K.I 0) -> ins ("cbz " ++ x r ++ ", " ++ l)
        (K.Ne, K.I 0) -> ins ("cbnz " ++ x r ++ ", " ++ l)
        (K.Lts, K.I 0) -> ins ("tbnz " ++ x r ++ ", #63, " ++ l)
        (K.Ges, K.I 0) -> ins ("tbz " ++ x r ++ ", #63, " ++ l)
        _ -> ins ("cmp " ++ x r ++ ", " ++ opnd o) >> ins ("b." ++ cond c ++ " " ++ l)
    , K.branchBit = \set n r _ l -> ins ((if set then "tbnz " else "tbz ") ++ x r ++ ", #" ++ show n ++ ", " ++ l)
    , K.lowBit = \d s _ -> ins ("rbit " ++ x d ++ ", " ++ x s) >> ins ("clz " ++ x d ++ ", " ++ x d)
    , K.jump = \l -> ins ("b " ++ l)
    , K.call = \l -> ins ("bl " ++ l)
    , K.callReg = \r -> ins ("blr " ++ x r)
    , K.ret = ins "ret"
    , K.addr = address . x
    , K.loadSym = \d sym -> ins ("adrp " ++ x d ++ ", " ++ sym ++ "@PAGE") >> ins ("ldr " ++ x d ++ ", [" ++ x d ++ ", " ++ sym ++ "@PAGEOFF]")
    , K.rtAddr = \f d ->
        if par
          then case rtOff f of
            0 -> ins ("mov " ++ x d ++ ", x28")
            off -> ins ("add " ++ x d ++ ", x28, #" ++ show off)
          else address (x d) (rtSym f)
    , K.rtLoad = \f d ->
        if par
          then ins ("ldr " ++ x d ++ ", [x28, #" ++ show (rtOff f) ++ "]")
          else ins ("adrp " ++ x d ++ ", " ++ rtSym f ++ "@PAGE") >> ins ("ldr " ++ x d ++ ", [" ++ x d ++ ", " ++ rtSym f ++ "@PAGEOFF]")
    , K.rtStore = \f v tmp ->
        if par
          then ins ("str " ++ x v ++ ", [x28, #" ++ show (rtOff f) ++ "]")
          else address (x tmp) (rtSym f) >> ins ("str " ++ x v ++ ", [" ++ x tmp ++ "]")
    , K.atomicAdd32 = \d base delta t1 t2 -> do
        lRetry <- newLabel
        ins ("sub x17, " ++ x base ++ ", #8")
        line (lRetry ++ ":")
        ins ("ldaxr " ++ w d ++ ", [x17]")
        case delta of
          K.I n | n >= 0 -> ins ("add " ++ w t1 ++ ", " ++ w d ++ ", #" ++ show n)
          K.I n -> ins ("sub " ++ w t1 ++ ", " ++ w d ++ ", #" ++ show (negate n))
          K.R r -> ins ("add " ++ w t1 ++ ", " ++ w d ++ ", " ++ w r)
        ins ("stlxr " ++ w t2 ++ ", " ++ w t1 ++ ", [x17]")
        ins ("cbnz " ++ w t2 ++ ", " ++ lRetry)
    , K.atomicOr32 = \base imm t1 t2 -> do
        lRetry <- newLabel
        ins ("sub x17, " ++ x base ++ ", #8")
        line (lRetry ++ ":")
        ins ("ldaxr " ++ w t1 ++ ", [x17]")
        ins ("orr " ++ w t1 ++ ", " ++ w t1 ++ ", #" ++ show imm)
        ins ("stlxr " ++ w t2 ++ ", " ++ w t1 ++ ", [x17]")
        ins ("cbnz " ++ w t2 ++ ", " ++ lRetry)
    , K.atomicAdd64 = \d base delta t1 t2 -> do
        lRetry <- newLabel
        line (lRetry ++ ":")
        ins ("ldaxr " ++ x d ++ ", [" ++ x base ++ "]")
        ins ("add " ++ x t1 ++ ", " ++ x d ++ ", " ++ x delta)
        ins ("stlxr " ++ w t2 ++ ", " ++ x t1 ++ ", [" ++ x base ++ "]")
        ins ("cbnz " ++ w t2 ++ ", " ++ lRetry)
    , K.stat = \off t1 t2 ->
        if par
          then do
            ins ("ldr " ++ x t2 ++ ", [x28, #" ++ show (48 + off) ++ "]")
            ins ("add " ++ x t2 ++ ", " ++ x t2 ++ ", #1")
            ins ("str " ++ x t2 ++ ", [x28, #" ++ show (48 + off) ++ "]")
          else do
            address (x t1) "_keel_stats"
            ins ("ldr " ++ x t2 ++ ", [" ++ x t1 ++ ", #" ++ show off ++ "]")
            ins ("add " ++ x t2 ++ ", " ++ x t2 ++ ", #1")
            ins ("str " ++ x t2 ++ ", [" ++ x t1 ++ ", #" ++ show off ++ "]")
    , K.frame = \n ->
        let fs = frameSize n
         in if fs <= 512
              then ins ("stp x29, x30, [sp, #-" ++ show fs ++ "]!") >> ins "mov x29, sp"
              else ins ("sub sp, sp, #" ++ show fs) >> ins "stp x29, x30, [sp]" >> ins "mov x29, sp"
    , K.unframe = \n ->
        let fs = frameSize n
         in if fs <= 512
              then ins ("ldp x29, x30, [sp], #" ++ show fs)
              else ins "ldp x29, x30, [sp]" >> ins ("add sp, sp, #" ++ show fs)
    , K.slot = \i -> 16 + 8 * i
    , K.fn = \l -> line "\t.p2align 2" >> line (l ++ ":")
    , K.label = \l -> line (l ++ ":")
    , K.local = ("L_" ++)
    , K.newLabel = newLabel
    }
  where
    x r = case r of
      K.A i -> "x" ++ show i
      K.T i -> ["x13", "x14", "x15", "x16", "x9", "x10", "x11", "x12"] !! i
      K.Sp -> "sp"
    w r = 'w' : drop 1 (x r)
    rtOff f = case f of
      K.RtHeapPtr -> 0 :: Int
      K.RtHeapEnd -> 8
      K.RtArenaBase -> 16
      K.RtArenaTop -> 24
      K.RtFl -> 32
      K.RtStats -> 48
      K.RtFreelists -> 80
    rtSym f = case f of
      K.RtHeapPtr -> "_keel_heap_ptr"
      K.RtHeapEnd -> "_keel_heap_ptr+8"
      K.RtArenaBase -> "_keel_arena_base"
      K.RtArenaTop -> "_keel_arena_top"
      K.RtFl -> "_keel_fl"
      K.RtStats -> "_keel_stats"
      K.RtFreelists -> "_keel_freelists"
    at b off = "[" ++ x b ++ (if off == 0 then "" else ", #" ++ show off) ++ "]"
    sized w' r = case w' of
      K.Word -> x r
      K.Half32 True -> x r
      _ -> 'w' : drop 1 (x r)
    loadName w' = case w' of
      K.Byte -> "ldrb"
      K.Half32 True -> "ldrsw"
      _ -> "ldr"
    storeName w' = if w' == K.Byte then "strb" else "str"
    opnd o = case o of
      K.R r -> x r
      K.I n -> "#" ++ show n
    opName o = case o of
      K.Add -> "add"
      K.Sub -> "sub"
      K.And -> "and"
      K.Or -> "orr"
      K.Xor -> "eor"
      K.Shl -> "lsl"
      K.Shr -> "lsr"
      K.Sar -> "asr"
    cond c = case c of
      K.Eq -> "eq"
      K.Ne -> "ne"
      K.Ltu -> "lo"
      K.Geu -> "hs"
      K.Gtu -> "hi"
      K.Leu -> "ls"
      K.Lts -> "lt"
      K.Ges -> "ge"
    frameSize n = 16 * ((16 + 8 * n + 15) `div` 16)

parArm :: ParAsm G
parArm =
  ParAsm
    { cCall = \name args -> do
        unless (null args) $ do
          ins "sub sp, sp, #32"
          forM_ (zip [0 :: Int ..] args) $ \(i, o) -> case o of
            K.R r -> ins ("str " ++ x r ++ ", [sp, #" ++ show (8 * i) ++ "]")
            K.I n -> movImm "x17" n >> ins ("str x17, [sp, #" ++ show (8 * i) ++ "]")
          forM_ [0 .. length args - 1] $ \i ->
            ins ("ldr x" ++ show i ++ ", [sp, #" ++ show (8 * i) ++ "]")
          ins "add sp, sp, #32"
        ins ("bl _" ++ name)
    , cStr = str
    , divU = \d a b -> ins ("udiv " ++ x d ++ ", " ++ x a ++ ", " ++ x b)
    }
  where
    x r = case r of
      K.A i -> "x" ++ show i
      K.T i -> ["x13", "x14", "x15", "x16", "x9", "x10", "x11", "x12"] !! i
      K.Sp -> "sp"

-- | The runtime; @used@: the built-in operations the program performs (no code for the rest).
emitRuntime :: S.Set Int -> G ()
emitRuntime used = do
  par <- gets gsPar
  let a = asmArm par
  R.alloc a (toInteger maxSmall)
  R.arenaOpen a
  R.arenaClose a

  R.dropBlock a
  R.dropFields a
  R.freeBlock a (toInteger maxSmall)

  R.dropReuse a

  R.arrays a (toInteger maxSmall)

  when par $ do
    R.dupMt a
    R.markMt a
    R.refillSlab a
    fn "_keel_worker_entry"
    ins "stp x29, x30, [sp, #-32]!"
    ins "mov x29, sp"
    ins "str x28, [sp, #16]"
    ins "mov x28, x0"
    ins "bl _keel_worker_loop"
    ins "mov x0, #0"
    ins "ldr x28, [sp, #16]"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
    fn "_keel_spawn_entry"
    ins "stp x29, x30, [sp, #-32]!"
    ins "mov x29, sp"
    ins "str x28, [sp, #16]"
    ins "mov x28, x0"
    ins "bl _keel_spawn_body"
    ins "mov x0, #0"
    ins "ldr x28, [sp, #16]"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
    emitParRuntime a parArm

  -- _keel_perform: x0 = operation number, x1 = argument (owned) → x0 = result. Finds the
  -- innermost frame handling the operation and calls its clause with the frames outside it
  -- installed; unhandled operations go to the machine.
  fn "_keel_perform"
  ins "stp x29, x30, [sp, #-32]!"
  ins "mov x29, sp"
  if par
    then ins "ldr x10, [x28, #40]"
    else address "x9" "_keel_handlers" >> ins "ldr x10, [x9]"
  ins "str x10, [sp, #16]" -- restored afterwards
  line "L_perform_frame:"
  ins "cbz x10, L_perform_machine"
  ins "ldr x11, [x10, #8]" -- clauses in this frame
  ins "add x12, x10, #16"
  line "L_perform_scan:"
  ins "cbz x11, L_perform_next"
  ins "ldr x13, [x12]"
  ins "cmp x13, x0"
  ins "b.eq L_perform_found"
  ins "add x12, x12, #16"
  ins "sub x11, x11, #1"
  ins "b L_perform_scan"
  line "L_perform_next:"
  ins "ldr x10, [x10]"
  ins "b L_perform_frame"
  line "L_perform_found:"
  ins "ldr x14, [x10]"
  if par
    then ins "str x14, [x28, #40]"
    else ins "str x14, [x9]" -- the clause runs under the enclosing frames
  ins "ldr x0, [x12, #8]"
  -- the call consumes the closure, but the frame keeps it: duplicate first
  ins "ldr w15, [x0, #-8]"
  ins "tbnz w15, #31, L_perform_call"
  when par $ do
    ins "tbnz w15, #30, L_perform_mt"
  ins ("add w15, w15, #" ++ show countUnit)
  ins "str w15, [x0, #-8]"
  when par $ do
    ins "b L_perform_call"
    line "L_perform_mt:"
    ins "mov x16, x0"
    ins "bl _keel_dup_mt"
  line "L_perform_call:"
  ins "ldr x16, [x0]"
  ins "blr x16"
  ins "ldr x10, [sp, #16]"
  if par
    then ins "str x10, [x28, #40]"
    else address "x9" "_keel_handlers" >> ins "str x10, [x9]"
  ins "ldp x29, x30, [sp], #32"
  ins "ret"
  line "L_perform_machine:"
  forM_ [("putc", "putc"), ("putBytes", "putbytes"), ("getc", "getc"), ("openFile", "open"), ("createFile", "create"), ("appendFile", "append"), ("readByte", "read"), ("readAllBytes", "readAll"), ("closeFile", "close"), ("writeBytes", "write")] $ \(op, l) ->
    when (performs op) $ ins ("cmp x0, #" ++ show (opNumber op)) >> ins ("b.eq L_perform_" ++ l)
  when (any performs netOpNames) $ do
    ins ("cmp x0, #" ++ show (opNumber "tcpListen")) -- the Net operations, the last ones
    ins "b.hs L_perform_net"
  ins "cbnz x0, _keel_panic_unhandled" -- operation 0 is out; MMIO and Hart need a freestanding target
  ins "sub sp, sp, #16"
  ins "str x1, [sp]" -- printf's variadic argument
  fmt <- str "%lld\n"
  address "x0" fmt
  ins "bl _printf"
  ins "add sp, sp, #16"
  ins "mov x0, #0"
  ins "ldp x29, x30, [sp], #32"
  ins "ret"
  when (performs "putc") $ do
    line "L_perform_putc:"
    ins "mov x0, x1"
    ins "bl _putchar_unlocked"
    ins "mov x0, #0"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
  when (performs "putBytes") $ do
    -- putBytes: x1 = an Array u8 (owned). putchar each byte, then drop it. The array at
    -- x29 + 16, the index at x29 + 24.
    line "L_perform_putbytes:"
    ins "str x1, [x29, #16]"
    ins "str xzr, [x29, #24]"
    line "L_putbytes_loop:"
    ins "ldp x10, x11, [x29, #16]"
    ins "ldr x12, [x10]"
    ins "cmp x11, x12"
    ins "b.hs L_putbytes_done"
    ins "add x13, x10, x11"
    ins "ldrb w0, [x13, #16]"
    ins "add x11, x11, #1"
    ins "str x11, [x29, #24]"
    ins "bl _putchar_unlocked"
    ins "b L_putbytes_loop"
    line "L_putbytes_done:"
    ins "mov x0, x10"
    ins "bl _keel_drop"
    ins "mov x0, #0"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
  when (performs "getc") $ do
    line "L_perform_getc:"
    ins "bl _getchar_unlocked" -- a byte, or EOF (-1)
    ins "sxtw x0, w0"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
  when (any performs ["openFile", "createFile", "appendFile"]) $ do
    -- openFile, createFile, appendFile: x1 = the path, an Array u8 (owned). Copy it to the stack
    -- with a NUL, fopen it to read, write (emptied) or append, and drop the array. The handle is
    -- the FILE pointer, or -1.
    forM_ [("open", "rb"), ("create", "wb"), ("append", "ab")] $ \(l, m) -> do
      line ("L_perform_" ++ l ++ ":")
      mode <- str m
      address "x15" mode
      ins "b L_open_path"
    line "L_open_path:"
    ins "str x1, [x29, #16]"
    ins "ldr x9, [x1]"
    ins "add x10, x9, #16"
    ins "and x10, x10, #-16"
    ins "sub sp, sp, x10"
    ins "mov x11, #0"
    line "L_open_copy:"
    ins "cmp x11, x9"
    ins "b.hs L_open_copied"
    ins "add x12, x1, x11"
    ins "ldrb w12, [x12, #16]"
    ins "strb w12, [sp, x11]"
    ins "add x11, x11, #1"
    ins "b L_open_copy"
    line "L_open_copied:"
    ins "strb wzr, [sp, x9]"
    ins "mov x0, sp"
    ins "mov x1, x15"
    ins "bl _fopen"
    ins "mov sp, x29"
    ins "cmp x0, #0"
    ins "csinv x0, x0, xzr, ne" -- NULL becomes -1
    ins "str x0, [x29, #24]"
    ins "ldr x0, [x29, #16]"
    ins "bl _keel_drop"
    ins "ldr x0, [x29, #24]"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
  when (performs "readByte") $ do
    line "L_perform_read:"
    ins "mov x0, x1"
    ins "bl _getc_unlocked" -- a byte, or EOF (-1)
    ins "sxtw x0, w0"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
  when (performs "readAllBytes") $ do
    -- readAllBytes(fp): read all remaining bytes into one byte-packed Array u8 via fseek/ftell/fread.
    line "L_perform_readAll:"
    ins "sub sp, sp, #16"
    ins "str x1, [sp, #0]" -- fp
    ins "mov x0, x1"
    ins "bl _ftell"
    ins "str x0, [x29, #16]" -- cur pos
    ins "ldr x0, [sp, #0]"
    ins "mov x1, #0"
    ins "mov x2, #2" -- SEEK_END
    ins "bl _fseek"
    ins "ldr x0, [sp, #0]"
    ins "bl _ftell" -- end pos
    ins "ldr x9, [x29, #16]" -- cur pos
    ins "subs x0, x0, x9" -- remaining = end - cur
    ins "csel x0, xzr, x0, lt"
    ins "str x0, [sp, #8]" -- remaining
    ins "ldr x0, [sp, #0]"
    ins "ldr x1, [x29, #16]"
    ins "mov x2, #0" -- SEEK_SET
    ins "bl _fseek"
    ins "ldr x0, [sp, #8]" -- capacity = remaining
    ins "mov x1, #3" -- elemKind EByte
    ins "bl _keel_array_alloc"
    ins "str x0, [x29, #16]" -- arr
    ins "ldr x2, [sp, #8]" -- remaining
    ins "cbz x2, L_readAll_done"
    ins "add x0, x0, #16" -- dst = arr + 16
    ins "mov x1, #1" -- size = 1
    ins "ldr x3, [sp, #0]" -- fp
    ins "bl _fread"
    ins "ldr x9, [x29, #16]" -- arr
    ins "str x0, [x9, #0]" -- arr->len = bytes read
    line "L_readAll_done:"
    ins "ldr x0, [x29, #16]"
    ins "add sp, sp, #16"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
  when (performs "closeFile") $ do
    line "L_perform_close:"
    ins "mov x0, x1"
    ins "bl _fclose"
    ins "mov x0, #0"
    ins "ldp x29, x30, [sp], #32"
    ins "ret"
  when (any performs ("writeBytes" : netOpNames)) netOps

  panic "_keel_panic_unhandled" "panic: unhandled operation (MMIO and Hart need a freestanding target)\n"
  panic "_keel_panic_div" "panic: division by zero\n"
  panic "_keel_panic_bounds" "panic: array index out of bounds\n"
  panic "_keel_panic_overflow" "panic: arithmetic overflow\n"
  panic "_keel_panic_oom" "panic: out of memory\n"
  panic "_keel_panic_rc" "panic: reference count error\n"
  where
    performs op = opNumber op `S.member` used
    fn lbl = line "\t.p2align 2" >> line (lbl ++ ":")
    -- The Net operations (Keel.Syntax builtinEffects): x0 = operation, x1 = argument (owned).
    -- Locals at x29 - 8 … - 64; a sockaddr_in at x29 - 32. A pair or array argument is dropped
    -- at the end (L_net_drop, result in x0).
    netOps = do
      line "L_perform_net:"
      ins "sub sp, sp, #64"
      ins "str x1, [x29, #16]"
      forM_ (zip netOpNames ["listen", "port", "accept", "connect", "send", "recv", "close", "poll", "clock"]) $ \(op, l) ->
        ins ("cmp x0, #" ++ show (opNumber op)) >> ins ("b.eq L_net_" ++ l)
      ins "b _keel_panic_unhandled"
      -- tcpListen (address, port) and tcpConnect (address, port): a TCP socket bound and
      -- listening (non-blocking, for accept), or connected; -1 if any step fails.
      forM_ [("listen", True), ("connect", False)] $ \(l, listening) -> do
        line ("L_net_" ++ l ++ ":")
        ins "ldr x9, [x1]"
        ins "str x9, [x29, #-40]"
        ins "ldr x9, [x1, #8]"
        ins "str x9, [x29, #-48]"
        ins "mov x0, #13" -- SIGPIPE: a send to a closed peer returns -1 instead
        ins "mov x1, #1" -- SIG_IGN
        ins "bl _signal"
        ins "mov x0, #2" -- AF_INET
        ins "mov x1, #1" -- SOCK_STREAM
        ins "mov x2, #0"
        ins "bl _socket"
        ins "sxtw x0, w0"
        ins "str x0, [x29, #-8]"
        ins "tbnz x0, #63, L_net_fail"
        -- sockaddr_in: length 16, family AF_INET, port and address in network byte order
        ins "mov w9, #0x0210"
        ins "strh w9, [x29, #-32]"
        ins "ldr x9, [x29, #-48]"
        ins "rev16 w9, w9"
        ins "strh w9, [x29, #-30]"
        ins "ldr x9, [x29, #-40]"
        ins "rev w9, w9"
        ins "str w9, [x29, #-28]"
        ins "stur xzr, [x29, #-24]"
        if listening
          then do
            ins "mov w9, #1"
            ins "str w9, [x29, #-56]"
            ins "ldr x0, [x29, #-8]"
            movImm "x1" 0xffff -- SOL_SOCKET
            ins "mov x2, #4" -- SO_REUSEADDR
            ins "sub x3, x29, #56"
            ins "mov x4, #4"
            ins "bl _setsockopt"
            ins "ldr x0, [x29, #-8]"
            ins "sub x1, x29, #32"
            ins "mov x2, #16"
            ins "bl _bind"
            ins "cbnz w0, L_net_close_fail"
            ins "ldr x0, [x29, #-8]"
            ins "mov x1, #128"
            ins "bl _listen"
            ins "cbnz w0, L_net_close_fail"
            ins "mov x9, #4" -- O_NONBLOCK, fcntl's variadic argument (on the stack)
            ins "str x9, [sp]"
            ins "ldr x0, [x29, #-8]"
            ins "mov x1, #4" -- F_SETFL
            ins "bl _fcntl"
          else do
            ins "ldr x0, [x29, #-8]"
            ins "sub x1, x29, #32"
            ins "mov x2, #16"
            ins "bl _connect"
            ins "cbnz w0, L_net_close_fail"
        ins "ldr x0, [x29, #-8]"
        ins "b L_net_drop"
      line "L_net_close_fail:"
      ins "ldr x0, [x29, #-8]"
      ins "bl _close"
      line "L_net_fail:"
      ins "mov x0, #-1"
      ins "b L_net_drop"
      -- sockPort fd: the port getsockname reports, or -1.
      line "L_net_port:"
      ins "mov w9, #16"
      ins "str w9, [x29, #-40]"
      ins "mov x0, x1"
      ins "sub x1, x29, #32"
      ins "sub x2, x29, #40"
      ins "bl _getsockname"
      ins "mov x9, #-1"
      ins "cbnz w0, L_net_port_done"
      ins "ldrh w9, [x29, #-30]"
      ins "rev16 w9, w9"
      line "L_net_port_done:"
      ins "mov x0, x9"
      ins "b L_net_ret"
      -- tcpAccept fd: a waiting connection, or -1.
      line "L_net_accept:"
      ins "mov x0, x1"
      ins "mov x1, #0"
      ins "mov x2, #0"
      ins "bl _accept"
      ins "sxtw x0, w0"
      ins "b L_net_ret"
      -- sockSend (fd, (bytes, from)): send from byte `from` on, without waiting, 64 KiB at a
      -- time through a stack buffer; how many bytes the socket took, or -1 if it failed before
      -- taking any. Locals: fd -8, array -16, length -24, position -40, this chunk -48, taken -56.
      line "L_net_send:"
      ins "ldr x9, [x1]"
      ins "str x9, [x29, #-8]"
      ins "ldr x9, [x1, #8]"
      ins "ldr x10, [x9]"
      ins "str x10, [x29, #-16]"
      ins "ldr x11, [x10]"
      ins "str x11, [x29, #-24]"
      ins "ldr x9, [x9, #8]"
      ins "stur x9, [x29, #-40]"
      ins "stur xzr, [x29, #-56]"
      -- Non-blocking for these sends (macOS's send can wait despite MSG_DONTWAIT): fcntl's
      -- variadic argument goes on the stack, before the buffer is there.
      nonblocking True
      ins "sub sp, sp, #16, lsl #12"
      line "L_send_chunk:"
      ins "ldur x9, [x29, #-40]"
      ins "ldr x11, [x29, #-24]"
      ins "subs x12, x11, x9"
      ins "b.le L_send_done"
      ins "mov x13, #65536"
      ins "cmp x12, x13"
      ins "csel x12, x12, x13, lo"
      ins "stur x12, [x29, #-48]"
      ins "ldr x10, [x29, #-16]"
      ins "add x10, x10, #16"
      ins "add x10, x10, x9"
      ins "mov x14, #0"
      line "L_send_copy:"
      ins "cmp x14, x12"
      ins "b.hs L_send_copied"
      ins "ldrb w15, [x10, x14]"
      ins "strb w15, [sp, x14]"
      ins "add x14, x14, #1"
      ins "b L_send_copy"
      line "L_send_copied:"
      ins "ldr x0, [x29, #-8]"
      ins "mov x1, sp"
      ins "mov x2, x12"
      ins "mov x3, #0"
      ins "bl _send"
      ins "tbnz x0, #63, L_send_error"
      ins "ldur x9, [x29, #-56]"
      ins "add x9, x9, x0"
      ins "stur x9, [x29, #-56]"
      ins "ldur x9, [x29, #-40]"
      ins "add x9, x9, x0"
      ins "stur x9, [x29, #-40]"
      ins "ldur x12, [x29, #-48]"
      ins "cmp x0, x12"
      ins "b.eq L_send_chunk" -- all of it: try the next chunk
      ins "b L_send_done"
      line "L_send_error:"
      ins "bl ___error"
      ins "ldr w9, [x0]"
      ins "cmp w9, #35" -- EAGAIN: it takes nothing more now
      ins "b.eq L_send_done"
      ins "ldur x9, [x29, #-56]"
      ins "cbnz x9, L_send_done"
      ins "mov x9, #-1"
      ins "stur x9, [x29, #-56]"
      line "L_send_done:"
      ins "sub sp, x29, #64" -- the buffer is done with
      nonblocking False
      ins "ldur x0, [x29, #-56]"
      ins "b L_net_drop"
      -- sockRecv fd: up to 64 KiB into a stack buffer, then into a new Array u8 (empty at the
      -- end of the stream or on an error).
      line "L_net_recv:"
      ins "str x1, [x29, #-8]"
      ins "sub sp, sp, #16, lsl #12"
      ins "mov x0, x1"
      ins "mov x1, sp"
      ins "mov x2, #65536"
      ins "mov x3, #0"
      ins "bl _recv"
      ins "cmp x0, #0"
      ins "csel x0, x0, xzr, gt"
      ins "str x0, [x29, #-16]"
      ins "mov x1, #3" -- bytes
      ins "bl _keel_array_alloc"
      ins "ldr x9, [x29, #-16]"
      ins "str x9, [x0]"
      ins "mov x10, #0"
      line "L_recv_copy:"
      ins "cmp x10, x9"
      ins "b.hs L_net_ret"
      ins "ldrb w11, [sp, x10]"
      ins "add x12, x0, x10"
      ins "strb w11, [x12, #16]"
      ins "add x10, x10, #1"
      ins "b L_recv_copy"
      line "L_net_close:"
      ins "mov x0, x1"
      ins "bl _close"
      ins "mov x0, #0"
      ins "b L_net_ret"
      -- pollWait (fds, timeout): poll(2) on each; the first one ready, as index · 4 +
      -- readable + 2 · writable, or -1 (timed out) or -2. Locals: the array -8, its length -16.
      line "L_net_poll:"
      ins "ldr x9, [x1]"
      ins "str x9, [x29, #-8]"
      ins "ldr x2, [x1, #8]"
      ins "ldr x10, [x9]"
      ins "str x10, [x29, #-16]"
      ins "lsl x11, x10, #3"
      ins "add x11, x11, #15"
      ins "and x11, x11, #-16"
      ins "sub sp, sp, x11"
      ins "mov x12, sp"
      ins "mov x13, #0"
      line "L_poll_fill:" -- each element: fd · 4 + 1 (read) + 2 (write)
      ins "cmp x13, x10"
      ins "b.hs L_poll_filled"
      ins "add x14, x9, x13, lsl #2"
      ins "ldr w15, [x14, #16]"
      ins "add x14, x12, x13, lsl #3"
      ins "asr w16, w15, #2"
      ins "str w16, [x14]" -- fd
      ins "and w16, w15, #1" -- POLLIN
      ins "and w15, w15, #2"
      ins "orr w15, w16, w15, lsl #1" -- POLLOUT; revents 0
      ins "str w15, [x14, #4]"
      ins "add x13, x13, #1"
      ins "b L_poll_fill"
      line "L_poll_filled:"
      ins "mov x0, sp"
      ins "mov x1, x10"
      ins "bl _poll"
      ins "cmp w0, #0"
      ins "b.eq L_net_fail" -- timed out
      ins "mov x0, #-2" -- can't wait
      ins "b.lt L_net_drop"
      ins "ldr x10, [x29, #-16]"
      ins "mov x12, sp"
      ins "mov x13, #0"
      line "L_poll_scan:"
      ins "cmp x13, x10"
      ins "b.hs L_net_fail"
      ins "add x14, x12, x13, lsl #3"
      ins "ldrh w15, [x14, #6]"
      ins "cbnz w15, L_poll_found"
      ins "add x13, x13, #1"
      ins "b L_poll_scan"
      line "L_poll_found:" -- index · 4 + readable (in, error, hangup, not open) + 2 · writable
      ins "mov w9, #0x39"
      ins "tst w15, w9"
      ins "cset x0, ne"
      ins "tst w15, #4"
      ins "cset x9, ne"
      ins "add x0, x0, x9, lsl #1"
      ins "add x0, x0, x13, lsl #2"
      ins "b L_net_drop"
      -- clockMs: CLOCK_MONOTONIC in milliseconds.
      line "L_net_clock:"
      ins "mov x0, #6" -- CLOCK_MONOTONIC
      ins "sub x1, x29, #32"
      ins "bl _clock_gettime"
      ins "ldur x9, [x29, #-32]"
      ins "ldur x10, [x29, #-24]"
      ins "mov x11, #1000"
      ins "mul x9, x9, x11"
      movImm "x11" 1000000
      ins "udiv x10, x10, x11"
      ins "add x0, x9, x10"
      ins "b L_net_ret"
      -- writeBytes (handle, bytes): fputc each byte; how many, or -1. Locals: the handle -8,
      -- the array -16, the index -24.
      line "L_perform_write:"
      ins "sub sp, sp, #64"
      ins "str x1, [x29, #16]"
      ins "ldr x9, [x1]"
      ins "str x9, [x29, #-8]"
      ins "ldr x9, [x1, #8]"
      ins "str x9, [x29, #-16]"
      ins "str xzr, [x29, #-24]"
      line "L_write_loop:"
      ins "ldr x11, [x29, #-24]"
      ins "ldr x10, [x29, #-16]"
      ins "ldr x12, [x10]"
      ins "cmp x11, x12"
      ins "b.hs L_write_done"
      ins "add x13, x10, x11"
      ins "ldrb w0, [x13, #16]"
      ins "ldr x1, [x29, #-8]"
      ins "bl _fputc"
      ins "cmn w0, #1" -- EOF: it failed
      ins "b.eq L_net_fail"
      ins "ldr x11, [x29, #-24]"
      ins "add x11, x11, #1"
      ins "str x11, [x29, #-24]"
      ins "b L_write_loop"
      line "L_write_done:"
      ins "ldr x0, [x29, #-24]"
      ins "b L_net_drop"
      line "L_net_drop:" -- the result in x0; drop the argument
      ins "str x0, [x29, #24]"
      ins "ldr x0, [x29, #16]"
      ins "bl _keel_drop"
      ins "ldr x0, [x29, #24]"
      line "L_net_ret:"
      ins "mov sp, x29"
      ins "ldp x29, x30, [sp], #32"
      ins "ret"
    -- fcntl(fd at x29 - 8, F_SETFL, O_NONBLOCK or 0), its variadic argument at [sp].
    nonblocking on = do
      ins (if on then "mov x9, #4" else "mov x9, #0")
      ins "str x9, [sp]"
      ins "ldr x0, [x29, #-8]"
      ins "mov x1, #4"
      ins "bl _fcntl"
    panic lbl msg = do
      l <- str msg
      fn lbl
      ins "mov x0, #2"
      address "x1" l
      ins ("mov x2, #" ++ show (length msg))
      ins "bl _write"
      ins "mov x0, #101"
      ins "bl _exit"
