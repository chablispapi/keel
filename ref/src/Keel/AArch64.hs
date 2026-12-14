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
module Keel.AArch64 (compileNative, constData, compileNativeWith, compileNativeWithReuse, compileNativeMonoWith, compileNativeMonoOpts, compileNativeMonoObjOpts, emitProgram, emitProgramLines, prepare, prepareAt, prepareMonoAt, prepareMonoOpts, LayoutIndex, layoutIndex, keyOf, keyOfIdx, performedOps, pruneRuntime, runtimeBegin, runtimeEnd, bound, uses, printerTypes, dataOf, header, heapSize, maxSmall, Loc (..), allocate, template, templateIdx, tailRetCount, Reduction (..), reduction) where

import Control.Monad (forM_, unless, when)
import Control.Monad.Trans.State.Strict (State, execState, gets, modify')
import Data.Bits (shiftL, shiftR, (.&.), (.|.))
import Data.Char (isAlphaNum)
import Data.IntMap.Strict qualified as IM
import Data.List (elemIndex, isPrefixOf, isSuffixOf, nub, sortOn)
import Data.ByteString qualified as B
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Maybe (fromMaybe, listToMaybe)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Numeric (showOct)
import Keel.Asm qualified as K
import Keel.Fold (fold)
import Keel.Lower
import Keel.MachO (assembleMachO)
import Keel.Par (parMapChunks)
import Keel.ParRuntime (ParAsm (..), ctxSize, emitParRuntime, maxWorkers)
import Keel.Runtime qualified as R
import Keel.Range (ranges)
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
  assembleMachO (emitProgramLines reuse decls t' lp)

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
-- range analysis, and identical code folding).
prepareMonoOpts :: Int -> Bool -> Bool -> Program -> Ty -> Either String ([Decl], Ty, LProg)
prepareMonoOpts word debug opt checked t = do
  let mono = (if opt then foldConstants else id) (resolveWord word checked)
  lp <- (if not opt then id else (if debug then id else fold) . ranges) <$> lower word mono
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
  , gsLines :: [String]
  , gsStrings :: !(M.Map String String)
  , gsLocs :: !(M.Map String (Int, Int, Int))
  , gsNullary :: !(S.Set Integer)
  , gsLayouts :: !(M.Map (Integer, Int, Integer) Integer)
  , gsLayoutIdx :: !LayoutIndex
  , gsStubs :: !(M.Map String String)
  , gsPar :: !Bool
  }

type G = State GS

line :: String -> G ()
line l = modify' (\s -> s {gsLines = l : gsLines s})

ins :: String -> G ()
ins i = line ("\t" ++ i)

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
  address "x0" l
  ins "bl _printf"

-- | Emit a program whose @main@ has type @mainTy@.
emitProgram :: [Decl] -> Ty -> LProg -> String
emitProgram = emitProgramWithReuse True

emitProgramWithReuse :: Bool -> [Decl] -> Ty -> LProg -> String
emitProgramWithReuse reuse decls mainTy lp = unlines (emitProgramLines reuse decls mainTy lp)

emitProgramLines :: Bool -> [Decl] -> Ty -> LProg -> [String]
emitProgramLines reuse decls mainTy lp@(LProg funs statics mainF locs layouts consts _) =
  pruneRuntime (reverse (gsLines (execState gen (GS 0 "Lk" [] M.empty rows funNullary layouts lIdx M.empty par))))
  where
    lIdx = layoutIndex layouts
    par = usesParallel lp
    printers = printerTypes decls mainTy
    files = dedup [f | (f, _, _) <- M.elems locs]
    rows = M.map (\(f, l, c) -> (maybe 0 (+ 1) (elemIndex f files), l, c)) locs
    -- Compile every function in parallel (register allocation + instruction selection).
    forceLines [] = ()
    forceLines (x : xs) = forceStr x `seq` forceLines xs
    forceStr [] = ()
    forceStr (c : cs) = c `seq` forceStr cs
    funEmitted =
      parMapChunks
        (\(ls, ns) -> forceLines ls `seq` S.size ns `seq` ())
        (\(i, f) ->
          let st = execState (withStubs (emitFun reuse ("_kf_" ++ show i) f)) (GS 0 ("Lk" ++ show i ++ "_") [] M.empty rows S.empty layouts lIdx M.empty par)
           in (gsLines st, gsNullary st))
        (M.toAscList funs)
    funNullary = S.unions (map snd funEmitted)
    gen = do
      line "\t.section __TEXT,__text,regular,pure_instructions"
      forM_ (zip [1 :: Int ..] files) $ \(n, f) -> ins (".file " ++ show n ++ " " ++ show f)
      forM_ funEmitted $ \(ls, _) -> modify' (\s -> s {gsLines = ls ++ gsLines s})
      withStubs (emitFun reuse "_kf_main" mainF)
      -- The runtime has no Keel source: line 0.
      unless (null files) $ ins ".loc 1 0 0"
      withStubs (emitEntry (enumsOf decls) printers mainTy)
      forM_ (M.toList printers) $ \(_, (t, lbl)) -> withStubs (emitPrinter decls printers lbl t)
      line runtimeBegin
      emitRuntime (performedOps (mainF : M.elems funs))
      line runtimeEnd
      line "\t.section __DATA,__data"
      line "\t.p2align 3"
      forM_ statics $ \(i, name, fs) -> do
        ins ".quad 0x80000000\t\t// header: immortal"
        line ("_kc_" ++ show i ++ ":\t\t\t// static block of " ++ name)
        forM_ fs $ \f -> ins (".quad _kf_" ++ show f)
      tags <- gets gsNullary
      forM_ (S.toList tags) $ \t -> do
        ins (".quad " ++ show ((1024 .|. templateIdx lIdx t) .|. 0x80000000) ++ "\t\t// header: immortal, layout " ++ show t)
        line ("_kn_" ++ show t ++ ":\t\t\t// every constructor without fields with this layout")
      mapM_ line (constData (".quad", ".quad", ".long", "L") layouts consts)
      layoutTable layouts
      line "_keel_heap_ptr:"
      ins ".quad _keel_heap"
      ins (".quad _keel_heap+" ++ show nativeHeapSize)
      -- The lowest open arena's start; all ones while none is open. And the innermost one.
      line "_keel_arena_base:"
      ins ".quad -1"
      line "_keel_arena_top:"
      ins ".quad 0"
      line "_keel_fl:"
      ins ".quad _keel_freelists"
      line "_keel_cells:" -- one word per cell element (Keel.Syntax.cellSlots)
      mapM_ (\v -> ins (".quad " ++ show v)) (cellInits decls)
      line ("\t.zerofill __DATA,__bss,_keel_freelists," ++ show (8 * (maxSmall + 1)) ++ ",3")
      line ("\t.zerofill __DATA,__bss,_keel_nofree," ++ show (8 * (maxSmall + 1)) ++ ",3")
      line "\t.zerofill __DATA,__bss,_keel_stats,32,3"
      line "\t.zerofill __DATA,__bss,_keel_handlers,8,3"
      when par $ do
        line "_keel_global_heap_ptr:"
        ins ".quad _keel_heap"
        line "_keel_global_heap_end:"
        ins (".quad _keel_heap+" ++ show nativeHeapSize)
        line "\t.p2align 4"
        line "_keel_main_ctx:"
        ins ".quad 0, 0"
        ins ".quad -1"
        ins ".quad 0"
        ins ".quad _keel_main_ctx+80"
        ins ".quad 0"
        ins ".zero 560"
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
      line "\t.section __TEXT,__cstring,cstring_literals"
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

-- | A function's frame: where each variable lives and which registers to restore.
-- fLoop: the function's own label, when a call to itself in tail position can jump back to
-- where the arguments are stored instead of leaving and re-entering the frame.
-- fRetLabel: shared return epilogue label when the function has multiple tail returns.
-- fUses: how often each variable occurs (a comparison used once, by an if, becomes a branch).
data Slots = Slots {fLocs :: M.Map String Loc, fSaved :: [(String, Int)], fLoop :: Maybe String, fRetLabel :: Maybe String, fUses :: M.Map String Int, fParams :: [String], fFullReuse :: S.Set String}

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
      (locs, saved, frame) = allocate regs f (params ++ env ++ bound body)
      loopLbl = if null env && not dropsSelf then Just lbl else Nothing
      hasSelfLoop = any isSelfLoop (subExprs body)
        where
          isSelfLoop (Bind x (RCallKnown i _) (Ret (AVar y))) = x == y && loopLbl == Just ("_kf_" ++ show i)
          isSelfLoop _ = False
      retLbl = if tailRetCount body >= 2 then Just ("L" ++ lbl ++ "_ret") else Nothing
      slots = Slots locs saved loopLbl retLbl (M.fromListWith (+) [(v, 1) | v <- uses body]) params (if reuse then fullFieldReuse layouts body else S.empty)
      needBounds = not (M.null rows) || lbl == "_kf_main"
  line "\t.p2align 2"
  line (lbl ++ ":\t\t\t// " ++ name)
  when needBounds $ line ("L" ++ lbl ++ "_begin:")
  -- The prologue belongs to the function's first line, so a breakpoint on it stops there.
  case [r | v <- bound body, Just r <- [M.lookup v rows]] of
    r : _ -> lineRow r
    [] -> unless (M.null rows) $ ins ".loc 1 0 0"
  ins "stp x29, x30, [sp, #-16]!"
  ins "mov x29, sp"
  when (frame > 0) $ subSp frame
  saveRegs ("str", "stp") saved
  forM_ (zip [base ..] env) $ \(j, v) -> do
    ins ("ldr x9, [x0, #" ++ show (8 * j) ++ "]")
    store slots "x9" v
  forM_ (zip [1 :: Int ..] params) $ \(r, p) -> store slots ("x" ++ show r) p
  forM_ (fLoop slots >> reduction lbl f) (vectorLoop slots)
  when hasSelfLoop $ line ("L" ++ lbl ++ "_loop:")
  -- Own the captured pointers, then release the block (x0 is still the block: dup uses x16/x17).
  forM_ envPtrs $ \v -> dup slots v
  when dropsSelf $ ins "bl _keel_drop"
  expr slots Nothing body
  forM_ retLbl $ \rl -> do
    line (rl ++ ":")
    leave slots
    ins "ret"
  when needBounds $ line ("L" ++ lbl ++ "_end:")

subSp :: Int -> G ()
subSp n
  | n < 4096 = ins ("sub sp, sp, #" ++ show n)
  | otherwise = movImm "x9" (toInteger n) >> ins "sub sp, sp, x9"

epilogue :: G ()
epilogue = ins "mov sp, x29" >> ins "ldp x29, x30, [sp], #16"

-- | Leave a Keel function: restore its callee-saved registers, then the frame.
leave :: Slots -> G ()
leave slots = do
  saveRegs ("ldr", "ldp") (fSaved slots)
  epilogue

-- | Store or load callee-saved registers at their save offsets, two at a time where adjacent.
saveRegs :: (String, String) -> [(String, Int)] -> G ()
saveRegs (one, two) rs = case rs of
  (r1, o1) : (r2, o2) : more | o2 == o1 + 8, o1 <= 504 -> do
    ins (two ++ " " ++ r1 ++ ", " ++ r2 ++ ", [sp, #" ++ show o1 ++ "]")
    saveRegs (one, two) more
  (r, o) : more -> ins (one ++ " " ++ r ++ ", [sp, #" ++ show o ++ "]") >> saveRegs (one, two) more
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

store, load' :: Slots -> String -> String -> G ()
store slots r v = case fLocs slots M.! v of
  InReg x -> unless (x == r) $ ins ("mov " ++ x ++ ", " ++ r)
  InSlot i -> ins ("str " ++ r ++ ", [sp, #" ++ show (8 * i) ++ "]")
load' slots r v = case fLocs slots M.! v of
  InReg x -> unless (x == r) $ ins ("mov " ++ r ++ ", " ++ x)
  InSlot i -> ins ("ldr " ++ r ++ ", [sp, #" ++ show (8 * i) ++ "]")

atom :: Slots -> String -> Atom -> G ()
atom slots r a = case a of
  AInt n -> movImm r n
  AVar v -> load' slots r v
  AGlobal i -> address r ("_kc_" ++ show i)
  ANullary t -> modify' (\s -> s {gsNullary = S.insert t (gsNullary s)}) >> address r ("_kn_" ++ show t)
  AStatic i -> address r ("L_ks_" ++ show i)

-- | The register holding an atom: its own, if it lives in one; otherwise it is loaded into @r@.
operand :: Slots -> String -> Atom -> G String
operand slots r a = case a of
  AVar v | InReg x <- fLocs slots M.! v -> pure x
  AInt 0 -> pure "xzr"
  _ -> atom slots r a >> pure r

-- | The two operands of add, sub or cmp: the second may be a 12-bit immediate, and then the
-- first can't be xzr (that encoding means sp there).
operands :: Slots -> Atom -> Atom -> G (String, String)
operands slots a b = case b of
  AInt n | n >= 0, n < 4096 -> do
    ra <- operand slots "x9" a
    ra' <- if ra == "xzr" then ins "mov x9, #0" >> pure "x9" else pure ra
    pure (ra', "#" ++ show n)
  _ -> (,) <$> operand slots "x9" a <*> operand slots "x10" b

-- | Where a variable is computed: its own register, or x0 when it lives in a slot.
destOf :: Slots -> String -> String
destOf slots x = case fLocs slots M.! x of
  InReg r -> r
  InSlot _ -> "x0"

address :: String -> String -> G ()
address r sym = do
  ins ("adrp " ++ r ++ ", " ++ sym ++ "@PAGE")
  ins ("add " ++ r ++ ", " ++ r ++ ", " ++ sym ++ "@PAGEOFF")

-- | Load any 64-bit constant (two's complement) with movz/movn/movk.
movImm :: String -> Integer -> G ()
movImm r n
  | null posChunks = ins ("mov " ++ r ++ ", #0")
  | length negChunks < length posChunks = case negChunks of
      [] -> ins ("movn " ++ r ++ ", #0")
      (k0, c0) : rest -> do
        ins ("movn " ++ r ++ ", #" ++ show (0xffff - c0) ++ shift k0)
        forM_ rest $ \(k, c) -> ins ("movk " ++ r ++ ", #" ++ show c ++ shift k)
  | otherwise = case posChunks of
      (k0, c0) : rest -> do
        ins ("movz " ++ r ++ ", #" ++ show c0 ++ shift k0)
        forM_ rest $ \(k, c) -> ins ("movk " ++ r ++ ", #" ++ show c ++ shift k)
      [] -> ins ("mov " ++ r ++ ", #0")
  where
    u = n `mod` (2 ^ (64 :: Int))
    chunks = [(k, (u `shiftR` (16 * k)) .&. 0xffff) | k <- [0 .. 3 :: Int]]
    posChunks = [(k, c) | (k, c) <- chunks, c /= 0]
    negChunks = [(k, c) | (k, c) <- chunks, c /= 0xffff]
    shift k = if k == 0 then "" else ", lsl #" ++ show (16 * k)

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
jumpIf :: String -> [String] -> String -> G ()
jumpIf cond regs target = do
  l <-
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
  ins (cond ++ " " ++ concatMap (++ ", ") regs ++ l)

-- | Emit code, then the panic stubs its branches use (see jumpIf).
withStubs :: G () -> G ()
withStubs g = do
  g
  stubs <- gets gsStubs
  forM_ (M.toList stubs) $ \(target, l) -> line (l ++ ":") >> ins ("b " ++ target)
  modify' (\st -> st {gsStubs = M.empty})

-- | Increment the reference count of a variable's block (inline; uses x17 and x16 if spilled/MT).
-- Immortal blocks (bit 31) are skipped; a count of zero means a freed block, which is a bug.
dup :: Slots -> String -> G ()
dup slots v = do
  par <- gets gsPar
  lSkip <- newLabel
  r <- operand slots "x16" (AVar v)
  ins ("ldr w17, [" ++ r ++ ", #-8]")
  ins ("tbnz w17, #31, " ++ lSkip)
  if par
    then do
      lMt <- newLabel
      ins ("tbnz w17, #30, " ++ lMt)
      ins "tst w17, #0x3ffffc00"
      jumpIf "b.eq" [] "_keel_panic_rc"
      ins "add w17, w17, #1024"
      ins ("str w17, [" ++ r ++ ", #-8]")
      ins ("b " ++ lSkip)
      line (lMt ++ ":")
      unless (r == "x16") $ ins ("mov x16, " ++ r)
      ins "bl _keel_dup_mt"
    else do
      ins "tst w17, #0x7ffffc00"
      jumpIf "b.eq" [] "_keel_panic_rc"
      ins "add w17, w17, #1024"
      ins ("str w17, [" ++ r ++ ", #-8]")
  line (lSkip ++ ":")

-- | Leave the function and return, jumping to the shared epilogue when present.
emitReturn :: Slots -> G ()
emitReturn slots = case fRetLabel slots of
  Just rl -> ins ("b " ++ rl)
  Nothing -> leave slots >> ins "ret"

-- | @join@ is Nothing in tail position (return), or the slot and label a branch delivers to.
expr :: Slots -> Maybe (String, String) -> Expr -> G ()
expr slots join e = case e of
  Ret a -> case join of
    Nothing -> atom slots "x0" a >> emitReturn slots
    Just (v, lbl) -> do
      case fLocs slots M.! v of
        InReg r -> atom slots r a
        InSlot _ -> atom slots "x0" a >> store slots "x0" v
      ins ("b " ++ lbl)
  Bind x rhs (Ret (AVar y)) | x == y, Nothing <- join -> case tailCall rhs of
    Just tc -> loc x >> tc
    Nothing -> do
      loc x
      direct <- rhsInto slots "x0" rhs
      unless direct (rhsCode slots rhs)
      emitReturn slots
  Bind x rhs (Ret (AVar y)) | x == y, Just (v, lbl) <- join -> do
    loc x
    let d = destOf slots v
    direct <- rhsInto slots d rhs
    unless direct (rhsCode slots rhs)
    when (not direct || d == "x0") $ store slots "x0" v
    ins ("b " ++ lbl)
  -- A comparison used only by the if after it: compare and branch, no 0/1 value.
  Bind c (RPrim op it a b) (BindIf x (AVar c') ea eb rest)
    | c == c', op `elem` [Eq, Lt], M.lookup c (fUses slots) == Just 2 -> do
        (ra, rb) <- operands slots a b
        ins ("cmp " ++ ra ++ ", " ++ rb)
        let otherwise' = if op == Eq then "ne" else if signed it then "ge" else "hs"
        ifThen x (\l -> ins ("b." ++ otherwise' ++ " " ++ l)) ea eb rest
  Bind x rhs rest -> do
    loc x
    let d = destOf slots x
    direct <- rhsInto slots d rhs
    unless direct (rhsCode slots rhs)
    when (not direct || d == "x0") $ store slots "x0" x
    expr slots join rest
  BindIf x c a b rest -> do
    rc <- operand slots "x9" c
    ifThen x (\l -> ins ("cbz " ++ rc ++ ", " ++ l)) a b rest
  BindCase x s bs rest -> do
    let tailPos = isNothingJ && returns x rest
    lJoin <- newLabel
    labels <- mapM (const newLabel) bs
    rs <- operand slots "x9" s
    ins ("ldr w9, [" ++ rs ++ ", #-8]")
    ins "and w9, w9, #0x3ff" -- the layout, in the header
    -- Compare against every layout but the last, whose branch comes first and falls through.
    forM_ (zip (init bs) labels) $ \((tag, _, _), l) -> do
      ins ("cmp x9, #" ++ show tag)
      ins ("b.eq " ++ l)
    forM_ (zip (last bs : init bs) (last labels : init labels)) $ \((_, _, body), l) -> do
      line (l ++ ":")
      expr slots (target tailPos x lJoin) body
    unless tailPos $ do
      line (lJoin ++ ":")
      expr slots join rest
  Dup v rest -> dup slots v >> expr slots join rest
  Drop v 0 rest -> do
    load' slots "x0" v
    ins "bl _keel_drop"
    expr slots join rest
  Drop v mask rest -> do
    load' slots "x0" v
    movImm "x1" mask
    ins "bl _keel_drop_fields"
    expr slots join rest
  DropReuse v mask tok rest -> do
    load' slots "x0" v
    if tok `S.member` fFullReuse slots then do
      lSlow <- newLabel
      lDone <- newLabel
      ins "ldr w9, [x0, #-8]"
      ins "lsr w10, w9, #10" -- count plus immortal bit: exactly 1 is unique
      ins "cmp w10, #1"
      ins ("b.ne " ++ lSlow)
      -- Same freed counter and count-zero token as the helper. All child references move
      -- to the caller, so there is no child walk (also inside an arena).
      par <- gets gsPar
      if par
        then do
          ins "ldr x13, [x28, #72]"
          ins "add x13, x13, #1"
          ins "str x13, [x28, #72]"
        else do
          address "x12" "_keel_stats"
          ins "ldr x13, [x12, #24]"
          ins "add x13, x13, #1"
          ins "str x13, [x12, #24]"
      ins "and w9, w9, #0x3ff"
      ins "str w9, [x0, #-8]" -- leave the narrow field in the upper half untouched
      ins ("b " ++ lDone)
      line (lSlow ++ ":")
      genericReuse
      line (lDone ++ ":")
    else genericReuse
    store slots "x0" tok
    expr slots join rest
    where
      genericReuse = movImm "x1" mask >> ins "bl _keel_drop_reuse"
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
      line (lElse ++ ":")
      expr slots (target tailPos x lJoin) b
      unless tailPos $ do
        line (lJoin ++ ":")
        expr slots join rest

    -- A call in tail position: load the arguments, drop the frame, jump.
    tailCall rhs = case rhs of
      RCall f a -> Just $ do
        atom slots "x0" f
        atom slots "x1" a
        ins "ldr x16, [x0]"
        leave slots
        ins "br x16"
      RCallKnown i as
        | fLoop slots == Just ("_kf_" ++ show i) -> Just $ do
            moves slots [(fLocs slots M.! p, a) | (p, a) <- zip (fParams slots) as]
            ins ("b L_kf_" ++ show i ++ "_loop")
        | otherwise -> Just $ do
            args as
            leave slots
            ins ("b _kf_" ++ show i)
      RProj a i -> Just $ do
        atom slots "x0" a
        ins "mov x1, #0"
        ins ("ldr x16, [x0, #" ++ show (8 * i) ++ "]")
        leave slots
        ins "br x16"
      _ -> Nothing

    args as = forM_ (zip [1 :: Int ..] as) $ \(r, a) -> atom slots ("x" ++ show r) a

-- | A reduction over an array, the shape of @scan@ in bench/goose/sum.kl:
--
-- > f … xs … i … acc … = if i == length xs then acc else f … xs … (i + 1) … (acc + e) …
--
-- where e is computed from @get xs i@ (unchecked: "Keel.Range" proved the index in bounds), the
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
  Bind l (RArray ALength _ [AVar xs]) (Bind c (RPrim Eq _ x y) (BindIf r (AVar c') _ els (Ret (AVar r'))))
    | c == c', r == r', Just i <- counter -> do
        (binds, args) <- straight els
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
      counter = case (x, y) of
        (AVar v, AVar w) | w == l -> Just v
        (AVar v, AVar w) | v == l -> Just w
        _ -> Nothing
  _ -> Nothing
  where
    -- The else branch: plain bindings, then the call to this function in tail position.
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
moves :: Slots -> [(Loc, Atom)] -> G ()
moves slots ms0 = go [(d, src a) | (d, a) <- ms0, src a /= Left d] ["x10", "x11", "x12", "x13", "x14", "x15"]
  where
    src a = case a of
      AVar v -> Left (fLocs slots M.! v)
      _ -> Right a
    go [] _ = pure ()
    go ms scratch = case [m | m@(d, _) <- ms, Left d `notElem` map snd ms] of
      m : _ -> move m >> go (filter (/= m) ms) scratch
      [] -> case (ms, scratch) of
        ((d, _) : _, r : rs) -> do
          move (InReg r, Left d)
          go [(d', if s' == Left d then Left (InReg r) else s') | (d', s') <- ms] rs
        _ -> error "moves: out of scratch registers"
    move (d, s) = case (d, s) of
      (InReg r, Left l) -> load r l
      (InReg r, Right a) -> atom slots r a
      (InSlot i, Left (InReg r)) -> ins ("str " ++ r ++ ", [sp, #" ++ show (8 * i) ++ "]")
      (InSlot i, Left l) -> load "x9" l >> ins ("str x9, [sp, #" ++ show (8 * i) ++ "]")
      (InSlot i, Right a) -> atom slots "x9" a >> ins ("str x9, [sp, #" ++ show (8 * i) ++ "]")
    load r l = case l of
      InReg x -> unless (x == r) $ ins ("mov " ++ r ++ ", " ++ x)
      InSlot i -> ins ("ldr " ++ r ++ ", [sp, #" ++ show (8 * i) ++ "]")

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
  movImm "x0" (toInteger n)
  movImm "x1" t
  ins "bl _keel_alloc"

-- | The words (bits 0–7) and pointer map (8–23) of each layout whose header holds a field,
-- from fieldLayouts on: what the runtime needs to free such a block.
layoutTable :: M.Map (Integer, Int, Integer) Integer -> G ()
layoutTable layouts = do
  line "\t.p2align 2"
  line "_keel_layouts:"
  let byId = M.fromList [(i, (n, bm)) | ((_, n, bm), i) <- M.toList layouts]
  forM_ [fieldLayouts .. maybe (fieldLayouts - 1) fst (M.lookupMax byId)] $ \i ->
    ins (".word " ++ show (maybe 0 (\(n, bm) -> toInteger n .|. (bm `shiftL` 8)) (M.lookup i byId)))
  line "\t.p2align 3"

-- | Header word of a fresh block: count 1 and its layout.
-- The low half: the layout in bits 0–9, the count in bits 10–30 (so it moves by 1024), bit 31
-- immortal. A count that overflows carries into bit 31: the block becomes immortal (it leaks).
-- The high half is the block's field, for layouts from fieldLayouts on (the runtime finds their
-- words and pointer map in _keel_layouts); otherwise their words (bits 32–39) and pointer map
-- (40–55). A free block of no words keeps its free-list link there.
header :: M.Map (Integer, Int, Integer) Integer -> Integer -> Integer
header layouts lid = 1024 .|. template layouts lid

-- | The constant blocks ('lConsts'), immortal, as data lines: given the directives for the
-- 8-byte header, a word and 4 bytes, and the prefix of local labels (a packed slot is the difference of two labels, which
-- assemblers resolve only between local ones). A block's words are written as 'fields' would.
constData :: (String, String, String, String) -> M.Map (Integer, Int, Integer) Integer -> [(Integer, Maybe Atom, [Atom])] -> [String]
constData (quad, wordD, long, local) layouts consts = concat (zipWith block [0 :: Int ..] consts)
  where
    idx = layoutIndex layouts
    lbl i = local ++ "_ks_" ++ show i
    block i (lid, h, as) =
      ["\t" ++ quad ++ " " ++ show ((1024 .|. templateIdx idx lid) .|. 0x80000000 .|. (maybe 0 (\a -> (value a .&. 0xffffffff) `shiftL` 32) h)), lbl i ++ ":"]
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

-- | A header without its count.
template :: M.Map (Integer, Int, Integer) Integer -> Integer -> Integer
template layouts lid = case [(n, bm) | ((_, n, bm), i) <- M.toList layouts, i == lid, lid < fieldLayouts] of
  (n, bm) : _ -> lid .|. (toInteger n `shiftL` 32) .|. (bm `shiftL` 40)
  [] -> lid

-- | The common right-hand sides, computed straight into register @d@ from their operands'
-- registers; False for the rest (rhsCode computes those into x0).
rhsInto :: Slots -> String -> Rhs -> G Bool
rhsInto slots d rhs = case rhs of
  RAtom a -> atom slots d a >> pure True
  RPrim Eq _ a b -> compare' a b "eq"
  RPrim Lt it a b -> compare' a b (if signed it then "lt" else "lo")
  RPrim (Arith ov aop) (IntTy sgn 64) a b
    | ov `elem` [Wrap, Checked], aop `elem` [Add, Sub] -> do
        (ra, rb) <- operands slots a b
        let op = (if aop == Add then "add" else "sub") ++ (if ov == Checked then "s" else "")
        ins (op ++ " " ++ d ++ ", " ++ ra ++ ", " ++ rb)
        when (ov == Checked) $
          jumpIf ("b." ++ (if sgn then "vs" else if aop == Add then "cs" else "lo")) [] "_keel_panic_overflow"
        pure True
    | ov `elem` [Wrap, Checked], aop == Mul -> do
        ra <- operand slots "x9" a
        rb <- operand slots "x10" b
        when (ov == Checked) $ -- the high half first: d may share a register with an operand
          ins ((if sgn then "smulh" else "umulh") ++ " x11, " ++ ra ++ ", " ++ rb)
        ins ("mul " ++ d ++ ", " ++ ra ++ ", " ++ rb)
        when (ov == Checked) $
          if sgn
            then ins ("cmp x11, " ++ d ++ ", asr #63") >> jumpIf "b.ne" [] "_keel_panic_overflow"
            else jumpIf "cbnz" ["x11"] "_keel_panic_overflow"
        pure True
  -- Canonical (sign- or zero-extended) operands give a canonical result: any width.
  RPrim (Bits bop) _ a b | bop `elem` [And, Or, Xor] -> do
    ra <- operand slots "x9" a
    rb <- operand slots "x10" b
    ins ((case bop of And -> "and"; Or -> "orr"; _ -> "eor") ++ " " ++ d ++ ", " ++ ra ++ ", " ++ rb)
    pure True
  RField a i -> do
    ra <- operand slots "x9" a
    ins ("ldr " ++ d ++ ", [" ++ ra ++ ", #" ++ show (8 * i) ++ "]")
    pure True
  RRel a i -> do
    ra <- operand slots "x9" a
    ins ("ldrsw x10, [" ++ ra ++ ", #" ++ show (4 * i) ++ "]")
    ins ("add " ++ d ++ ", " ++ ra ++ ", x10, lsl #3")
    pure True
  RHeader a sgn -> do
    ra <- operand slots "x9" a
    ins (headerRead sgn d ++ ", [" ++ ra ++ ", #-4]")
    pure True
  -- To a 64-bit type the canonical form doesn't change: a move. Narrower: re-extend.
  RConv to a | bits to == 64 -> atom slots d a >> pure True
  RConv to@(IntTy sgn n) a -> do
    ra <- operand slots "x9" a
    let w r = 'w' : drop 1 r
    ins $ case () of
      _ | sgn -> (case n of 8 -> "sxtb "; 16 -> "sxth "; _ -> "sxtw ") ++ d ++ ", " ++ w ra
        | n == 32 -> "mov " ++ w d ++ ", " ++ w ra
        | otherwise -> "and " ++ d ++ ", " ++ ra ++ ", #" ++ show (snd (intRange to))
    pure True
  -- A shift by a constant in range: one instruction. A right shift of a canonical value stays
  -- canonical; a left shift only at 64 bits, where nothing needs re-extending.
  RPrim (Bits bop) (IntTy sgn n) a (AInt k)
    | k >= 0, k < 64, bop == Shr || (bop == Shl && n == 64) -> do
        ra <- operand slots "x9" a
        ins ((if bop == Shl then "lsl " else if sgn then "asr " else "lsr ") ++ d ++ ", " ++ ra ++ ", #" ++ show k)
        pure True
  -- Division by a constant that is neither 0 nor -1 can't panic.
  RPrim (Arith Checked aop) (IntTy sgn _) a (AInt k)
    | aop `elem` [Div, Rem], k /= 0, k /= -1 || not sgn -> do
        ra <- operand slots "x9" a
        movImm "x10" k
        ins ((if sgn then "sdiv" else "udiv") ++ " x11, " ++ ra ++ ", x10")
        ins (if aop == Div then "mov " ++ d ++ ", x11" else "msub " ++ d ++ ", x11, x10, " ++ ra)
        pure True
  RArray ALength _ [a] -> do
    ra <- operand slots "x9" a
    ins ("ldr " ++ d ++ ", [" ++ ra ++ "]")
    pure True
  RArray AGet e [a, i] -> do
    ra <- operand slots "x9" a
    ri <- operand slots "x10" i
    ins ("ldr x11, [" ++ ra ++ "]")
    ins ("cmp " ++ ri ++ ", x11")
    jumpIf "b.hs" [] "_keel_panic_bounds" -- unsigned: a negative index is out of bounds too
    element e d ra ri
    pure True
  RIndex a i e -> do
    ra <- operand slots "x9" a
    ri <- operand slots "x10" i
    element e d ra ri
    pure True
  _ -> pure False
  where
    compare' a b cond = do
      (ra, rb) <- operands slots a b
      ins ("cmp " ++ ra ++ ", " ++ rb)
      ins ("cset " ++ d ++ ", " ++ cond)
      pure True

-- | Load element ri of array ra into d (uses x11).
element :: Elem -> String -> String -> String -> G ()
element e d ra ri = case e of
  EByte sgn -> do
    ins ("add x11, " ++ ra ++ ", " ++ ri)
    ins ((if sgn then "ldrsb " ++ d else "ldrb w" ++ drop 1 d) ++ ", [x11, #16]")
  _ -> do
    ins ("add x11, " ++ ra ++ ", " ++ ri ++ ", lsl #" ++ (case e of ENarrow _ -> "2"; _ -> "3"))
    ins ((case e of ENarrow sgn -> headerRead sgn d; _ -> "ldr " ++ d) ++ ", [x11, #16]")

-- | Load the header field into register x…: sign- or zero-extended to the canonical form.
headerRead :: Bool -> String -> String
headerRead sgn d = if sgn then "ldrsw " ++ d else "ldr w" ++ drop 1 d

-- | Compute a right-hand side into x0.
rhsCode :: Slots -> Rhs -> G ()
rhsCode slots rhs = case rhs of
  RJoin {} -> error "RJoin: only 32-bit targets lower to it"
  RAtom a -> atom slots "x0" a
  RPrim op it a b -> do
    atom slots "x9" a
    atom slots "x10" b
    case op of
      Eq -> ins "cmp x9, x10" >> ins "cset x0, eq"
      Lt -> ins "cmp x9, x10" >> ins ("cset x0, " ++ if signed it then "lt" else "lo")
      Arith _ aop | aop `elem` [Div, Rem] -> divide it aop
      Arith ov aop -> arith it ov aop
      Bits bop -> bitwise it bop
  RCall f a -> do
    atom slots "x0" f
    atom slots "x1" a
    ins "ldr x16, [x0]"
    ins "blr x16"
  RCallKnown i as -> do
    forM_ (zip [1 :: Int ..] as) $ \(r, a) -> atom slots ("x" ++ show r) a
    ins ("bl _kf_" ++ show i)
  RClosure i fvs lid -> do
    alloc (1 + length fvs) lid
    address "x11" ("_kf_" ++ show i)
    ins "str x11, [x0]"
    storeAll 1 fvs
  RCodata is fvs lid -> do
    alloc (length is + length fvs) lid
    forM_ (zip [0 :: Int ..] is) $ \(j, i) -> do
      address "x11" ("_kf_" ++ show i)
      ins ("str x11, [x0, #" ++ show (8 * j) ++ "]")
    storeAll (length is) fvs
  RProj a i -> do
    atom slots "x0" a
    ins "mov x1, #0"
    ins ("ldr x16, [x0, #" ++ show (8 * i) ++ "]")
    ins "blr x16"
  RAlloc lid h as -> do
    alloc (length as) lid
    fields lid h as
  RAllocAt tok lid h as -> do
    -- In place if the token holds a block (it was unique); otherwise allocate.
    lFresh <- newLabel
    lDone <- newLabel
    load' slots "x0" tok
    ins ("cbz x0, " ++ lFresh)
    gets (\st -> 1024 .|. templateIdx (gsLayoutIdx st) lid) >>= movImm "x15"
    ins "str x15, [x0, #-8]"
    par <- gets gsPar
    if par
      then do
        ins "ldr x14, [x28, #64]"
        ins "add x14, x14, #1"
        ins "str x14, [x28, #64]"
      else do
        address "x13" "_keel_stats"
        ins "ldr x14, [x13, #16]"
        ins "add x14, x14, #1"
        ins "str x14, [x13, #16]"
    ins ("b " ++ lDone)
    line (lFresh ++ ":")
    alloc (length as) lid
    line (lDone ++ ":")
    fields lid h as
  RField a i -> do
    atom slots "x9" a
    ins ("ldr x0, [x9, #" ++ show (8 * i) ++ "]")
  RCell k v -> do
    atom slots "x9" k
    mapM_ (atom slots "x11") v
    address "x10" "_keel_cells"
    case v of
      Nothing -> ins "ldr x0, [x10, x9, lsl #3]"
      Just _ -> ins "str x11, [x10, x9, lsl #3]" >> ins "mov x0, #0"
  RRel a i -> do
    atom slots "x9" a
    ins ("ldrsw x10, [x9, #" ++ show (4 * i) ++ "]")
    ins "add x0, x9, x10, lsl #3"
  RHeader a sgn -> atom slots "x9" a >> ins (headerRead sgn "x0" ++ ", [x9, #-4]")
  RPushHandler cs lid -> do
    alloc (2 + 2 * length cs) lid
    par <- gets gsPar
    if par then ins "ldr x11, [x28, #40]" else address "x12" "_keel_handlers" >> ins "ldr x11, [x12]"
    ins "str x11, [x0]" -- the enclosing frame
    movImm "x11" (toInteger (length cs))
    ins "str x11, [x0, #8]"
    forM_ (zip [0 :: Int ..] cs) $ \(i, (n, a)) -> do
      movImm "x11" (toInteger n)
      ins ("str x11, [x0, #" ++ show (8 * (2 + 2 * i)) ++ "]")
      atom slots "x11" a
      ins ("str x11, [x0, #" ++ show (8 * (3 + 2 * i)) ++ "]")
    if par then ins "str x0, [x28, #40]" else ins "str x0, [x12]"
  RPopHandler a -> do
    atom slots "x0" a
    ins "ldr x9, [x0]"
    par <- gets gsPar
    if par then ins "str x9, [x28, #40]" else address "x10" "_keel_handlers" >> ins "str x9, [x10]"
    ins "bl _keel_drop"
    ins "mov x0, #0"
  RConv to a -> do
    -- Canonical values already have the right 64-bit pattern; narrow targets re-extend.
    atom slots "x0" a
    canonical to
  -- f64 lives in general registers as its bits; d0 and d1 hold it for the operation.
  RFPrim op a b -> do
    atom slots "x9" a
    atom slots "x10" b
    ins "fmov d0, x9"
    ins "fmov d1, x10"
    case op of
      Eq -> ins "fcmp d0, d1" >> ins "cset x0, eq"
      Lt -> ins "fcmp d0, d1" >> ins "cset x0, mi" -- mi: less and ordered (NaN gives false)
      Arith _ aop -> do
        ins ((case aop of Add -> "fadd"; Sub -> "fsub"; Mul -> "fmul"; _ -> "fdiv") ++ " d0, d0, d1")
        ins "fmov x0, d0"
      _ -> error "float primitive"
  RFOfInt it a -> do
    atom slots "x9" a
    ins ((if signed it then "scvtf" else "ucvtf") ++ " d0, x9")
    ins "fmov x0, d0"
  RFloat op as -> do
    forM_ (zip ["x9", "x10"] as) $ \(r, a) -> atom slots r a
    ins "fmov d0, x9"
    when (length as > 1) (ins "fmov d1, x10")
    case op of
      -- fcvtz saturates to 64 bits with NaN giving 0; narrower types clamp on.
      FToInt it@(IntTy sgn n) -> do
        ins ((if sgn then "fcvtzs" else "fcvtzu") ++ " x0, d0")
        when (n < 64) $ do
          let (lo, hi) = intRange it
          movImm "x9" hi
          ins "cmp x0, x9"
          ins ("csel x0, x0, x9, " ++ if sgn then "lt" else "lo")
          when sgn $ do
            movImm "x9" lo
            ins "cmp x0, x9"
            ins "csel x0, x0, x9, gt"
      FGe -> ins "fcmp d0, d1" >> ins "cset x0, ge" -- ge: false when unordered
      FSqrt -> ins "fsqrt d0, d0" >> ins "fmov x0, d0"
      FLibm f -> ins ("bl _" ++ f) >> ins "fmov x0, d0"
      _ -> error ("float operation " ++ show op ++ " is a copy")
  RPerform n a -> do
    atom slots "x1" a
    movImm "x0" (toInteger n)
    ins "bl _keel_perform"
  -- ponytail: hosted targets have no MMIO or Hart, so only a handler takes these: build the pair.
  RPerform2 n lid a b -> do
    rhsCode slots (RAlloc lid Nothing [a, b])
    ins "mov x1, x0"
    movImm "x0" (toInteger n)
    ins "bl _keel_perform"
  RArena True -> ins "bl _keel_arena_open"
  RArena False -> ins "bl _keel_arena_close"
  RPar f g lid -> do
    atom slots "x0" f
    atom slots "x1" g
    t <- gets (\st -> templateIdx (gsLayoutIdx st) lid)
    movImm "x2" t
    ins "bl _keel_par"
  RParMap f xs eIn eOut -> do
    atom slots "x0" f
    atom slots "x1" xs
    let eInCode = elemKind eIn + case eIn of ENarrow True -> 4; EByte True -> 4; _ -> 0
    movImm "x2" (eInCode .|. (elemKind eOut `shiftL` 4))
    ins "bl _keel_par_map"
  RThreadSpawn f _ -> atom slots "x0" f >> ins "bl _keel_spawn"
  RThreadJoin h -> atom slots "x0" h >> ins "bl _keel_join"
  RChanNew lid -> gets (\st -> templateIdx (gsLayoutIdx st) lid) >>= movImm "x0" >> ins "bl _keel_chan_new"
  RChanSend tx v ptr -> do
    atom slots "x0" tx
    atom slots "x1" v
    movImm "x2" (if ptr then 1 else 0)
    ins "bl _keel_chan_send"
  RChanClose tx -> atom slots "x0" tx >> ins "bl _keel_chan_close"
  RChanRecv rx noneLid someLid pairLid -> do
    atom slots "x0" rx
    gets (\st -> templateIdx (gsLayoutIdx st) noneLid) >>= movImm "x1"
    gets (\st -> templateIdx (gsLayoutIdx st) someLid) >>= movImm "x2"
    gets (\st -> templateIdx (gsLayoutIdx st) pairLid) >>= movImm "x9"
    ins "bl _keel_chan_recv"
  -- Arrays (spec/memory.md): length and get read the block; the rest are runtime routines.
  RArray ALength _ [a] -> atom slots "x9" a >> ins "ldr x0, [x9]"
  RArray AGet e [a, i] -> do
    atom slots "x9" a
    atom slots "x10" i
    ins "ldr x11, [x9]"
    ins "cmp x10, x11"
    jumpIf "b.hs" [] "_keel_panic_bounds" -- unsigned: a negative index is out of bounds too
    element e "x0" "x9" "x10"
  RIndex a i e -> atom slots "x9" a >> atom slots "x10" i >> element e "x0" "x9" "x10"
  RArray op e as -> do
    forM_ (zip [0 :: Int ..] as) $ \(r, a) -> atom slots ("x" ++ show r) a
    case op of
      AEmpty -> ins "mov x0, #0" >> ins ("mov x1, #" ++ kind) >> ins "bl _keel_array_alloc"
      ANew -> ins ("mov x2, #" ++ kind) >> ins "bl _keel_array_new"
      ASet -> ins "bl _keel_array_set"
      ACompare -> ins "bl _keel_bytes_compare"
      -- A unique array with room: store and count, without calling the runtime.
      APush -> do
        lSlow <- newLabel
        lDone <- newLabel
        ins "ldp x9, x10, [x0]"
        ins "cmp x9, x10"
        ins ("b.hs " ++ lSlow)
        ins "ldr w11, [x0, #-8]"
        ins "lsr w11, w11, #10"
        ins "cmp w11, #1"
        ins ("b.ne " ++ lSlow)
        case e of
          ENarrow _ -> ins "add x11, x0, x9, lsl #2" >> ins "str w1, [x11, #16]"
          EByte _ -> ins "add x11, x0, x9" >> ins "strb w1, [x11, #16]"
          _ -> ins "add x11, x0, x9, lsl #3" >> ins "str x1, [x11, #16]"
        ins "add x9, x9, #1"
        ins "str x9, [x0]"
        ins ("b " ++ lDone)
        line (lSlow ++ ":")
        ins "bl _keel_array_push"
        line (lDone ++ ":")
      _ -> ins "bl _keel_array_pop"
    where
      kind = show (elemKind e)
  where
    storeAll :: Int -> [String] -> G ()
    storeAll from vs = storeWords from (map AVar vs)
    storeWords :: Int -> [Atom] -> G ()
    storeWords j as = case as of
      a1 : a2 : more | 8 * j <= 504 -> do
        r1 <- operand slots "x11" a1
        r2 <- operand slots "x12" a2
        ins ("stp " ++ r1 ++ ", " ++ r2 ++ ", [x0, #" ++ show (8 * j) ++ "]")
        storeWords (j + 2) more
      a : more -> do
        r <- operand slots "x11" a
        ins ("str " ++ r ++ ", [x0, #" ++ show (8 * j) ++ "]")
        storeWords (j + 1) more
      [] -> pure ()
    fields :: Integer -> Maybe Atom -> [Atom] -> G ()
    -- A packed layout's pointers go in 4-byte slots after its words, relative to the block.
    fields lid h as = do
      bm <- gets (\st -> maybe 0 (\(_, _, m) -> m) (keyOfIdx (gsLayoutIdx st) lid))
      let nw = fromMaybe (length as) (packedFrom bm (length as))
      forM_ h $ \a -> do
        r <- operand slots "x11" a
        ins ("str w" ++ drop 1 r ++ ", [x0, #-4]")
      storeWords 0 (take nw as)
      forM_ (zip [nw ..] (drop nw as)) $ \(j, a) -> do
        r <- operand slots "x11" a
        ins ("sub x11, " ++ r ++ ", x0")
        ins "asr x11, x11, #3"
        ins ("str w11, [x0, #" ++ show (4 * (nw + j)) ++ "]")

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
          ins ("b " ++ lDone)
          line (lOvf ++ ":")
          saturate
          line (lDone ++ ":")
        Optional -> do
          lDone <- newLabel
          (none, some) <- gets (\st -> optionLayouts (gsLayouts st) it)
          ins "mov x12, x0" -- the allocator leaves x9–x12 alone
          if narrow
            then alloc 0 some >> ins "str w12, [x0, #-4]"
            else alloc 1 some >> ins "str x12, [x0]"
          ins ("b " ++ lDone)
          line (lOvf ++ ":")
          atom (Slots M.empty [] Nothing Nothing M.empty [] S.empty) "x0" (ANullary none)
          line (lDone ++ ":")
        _ -> pure ()
  where
    narrow = n < 64
    (lo, hi) = intRange it
    opName = case aop of
      Add -> "add"
      Sub -> "sub"
      _ -> "mul"
    plain = ins (opName ++ " x0, x9, x10")
    extend
      | sgn = ins ((case n of 8 -> "sxtb"; 16 -> "sxth"; _ -> "sxtw") ++ " x0, w0")
      | otherwise = ins ("and x0, x0, #" ++ show hi)
    -- Branch to lOvf when the exact result doesn't fit.
    detect lOvf
      | narrow && sgn = do
          plain -- exact: narrow operands can't overflow 64 bits
          movImm "x11" lo
          ins "cmp x0, x11"
          jumpIf "b.lt" [] lOvf
          movImm "x11" hi
          ins "cmp x0, x11"
          jumpIf "b.gt" [] lOvf
      | narrow = do
          plain -- unsigned: a negative result is also above hi when compared unsigned
          movImm "x11" hi
          ins "cmp x0, x11"
          jumpIf "b.hi" [] lOvf
      | otherwise = case (aop, sgn) of
          (Add, True) -> ins "adds x0, x9, x10" >> jumpIf "b.vs" [] lOvf
          (Sub, True) -> ins "subs x0, x9, x10" >> jumpIf "b.vs" [] lOvf
          (_, True) -> do -- Mul (division never reaches here: see divide)
            ins "mul x0, x9, x10"
            ins "smulh x11, x9, x10"
            ins "cmp x11, x0, asr #63"
            jumpIf "b.ne" [] lOvf
          (Add, False) -> ins "adds x0, x9, x10" >> jumpIf "b.cs" [] lOvf
          (Sub, False) -> ins "subs x0, x9, x10" >> jumpIf "b.lo" [] lOvf
          (_, False) -> do -- Mul
            ins "mul x0, x9, x10"
            ins "umulh x11, x9, x10"
            jumpIf "cbnz" ["x11"] lOvf
    -- The bound in the direction of the overflow.
    saturate
      | narrow && sgn = do
          movImm "x11" lo
          movImm "x12" hi
          ins "cmp x0, x11"
          ins "csel x0, x11, x12, lt"
      | not sgn = if aop == Sub then ins "mov x0, #0" else movImm "x0" hi
      | otherwise = do
          movImm "x11" lo
          movImm "x12" hi
          -- add/sub overflow toward the sign of a; mul toward the sign of a·b
          if aop == Mul then ins "eor x13, x9, x10" >> ins "cmp x13, #0" else ins "cmp x9, #0"
          ins "csel x0, x11, x12, lt"

-- | Checked division with x9, x10 as operands and the result in x0. Canonical values divide
-- exactly in 64 bits; the only overflow is min / -1, caught by a range check for narrow types
-- and explicitly for i64 (the hardware returns min without trapping).
divide :: IntTy -> ArithOp -> G ()
divide it@(IntTy sgn n) aop = do
  jumpIf "cbz" ["x10"] "_keel_panic_div"
  when (sgn && n == 64 && aop == Div) $ do
    lOk <- newLabel
    ins "cmn x10, #1"
    ins ("b.ne " ++ lOk)
    movImm "x11" (fst (intRange it))
    ins "cmp x9, x11"
    jumpIf "b.eq" [] "_keel_panic_overflow"
    line (lOk ++ ":")
  let d = if sgn then "sdiv" else "udiv"
  case aop of
    Div -> ins (d ++ " x0, x9, x10")
    _ -> ins (d ++ " x11, x9, x10") >> ins "msub x0, x11, x10, x9"
  when (sgn && n < 64 && aop == Div) $ do
    movImm "x11" (snd (intRange it))
    ins "cmp x0, x11"
    jumpIf "b.gt" [] "_keel_panic_overflow"

-- | Re-extend x0 to the canonical form of an integer type (no-op for 64-bit types).
canonical :: IntTy -> G ()
canonical it@(IntTy sgn n)
  | n == 64 = pure ()
  | sgn = ins ((case n of 8 -> "sxtb"; 16 -> "sxth"; _ -> "sxtw") ++ " x0, w0")
  | otherwise = ins ("and x0, x0, #" ++ show (snd (intRange it)))

-- | Bitwise operations with x9, x10 as operands and the result in x0, matching the evaluator:
-- a shift by a negative amount is a shift by 0, and by 64 or more shifts everything out.
bitwise :: IntTy -> BitOp -> G ()
bitwise it@(IntTy sgn n) bop = case bop of
  And -> ins "and x0, x9, x10"
  Or -> ins "orr x0, x9, x10"
  Xor -> ins "eor x0, x9, x10"
  Shl -> shift "lsl" >> when (n < 64) extend
  Shr -> shift (if sgn then "asr" else "lsr")
  where
    (_, hi) = intRange it
    extend
      | sgn = ins ((case n of 8 -> "sxtb"; 16 -> "sxth"; _ -> "sxtw") ++ " x0, w0")
      | otherwise = ins ("and x0, x0, #" ++ show hi)
    shift instr = do
      lBig <- newLabel
      lDone <- newLabel
      when sgn $ ins "cmp x10, #0" >> ins "csel x10, xzr, x10, lt"
      ins "cmp x10, #63"
      ins ("b.hi " ++ lBig)
      ins (instr ++ " x0, x9, x10")
      ins ("b " ++ lDone)
      line (lBig ++ ":")
      if instr == "asr" then ins "asr x0, x9, #63" else ins "mov x0, #0"
      line (lDone ++ ":")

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
      TData d tys | Just (ps, cs) <- dataOf decls d -> concatMap (map (substTy (M.fromList (zip ps tys)) M.empty) . snd) cs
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
      let inst = substTy (M.fromList (zip ps tys)) M.empty
      layouts <- gets gsLayouts
      lIdx <- gets gsLayoutIdx
      -- Constructors never built at this type have no layout, and no block to print.
      let built = [(c, fts, lid, h, ws) | (c, fs) <- cs, let fts = map inst fs, let (key, h, ws) = dataLayoutKey 64 (conNumbers decls M.! c) (map rep fts), Just lid <- [M.lookup key layouts]]
      lDone <- newLabel
      labels <- mapM (const newLabel) built
      ins "ldr x9, [sp, #16]"
      ins "ldr w9, [x9, #-8]"
      ins "and w9, w9, #0x3ff"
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
            let w = fromMaybe i (elemIndex i ws)
                rel = case keyOfIdx lIdx lid of
                  Just (_, _, bm) | Just nw <- packedFrom bm (length ws), w >= nw -> Just (nw + w)
                  _ -> Nothing
            field (if h == Just i then Left (case ft of TInt it -> signed it; _ -> False) else Right (maybe (w, False) (,True) rel)) ft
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
    field place ft = do
      ins "ldr x0, [sp, #16]"
      case place of
        Left sgn -> ins (headerRead sgn "x0" ++ ", [x0, #-4]")
        Right (i, True) -> ins ("ldrsw x9, [x0, #" ++ show (4 * i) ++ "]") >> ins "add x0, x0, x9, lsl #3"
        Right (i, _) -> when (i >= 0) $ ins ("ldr x0, [x0, #" ++ show (8 * i) ++ "]")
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

  R.arrays a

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
  ins "add w15, w15, #1024"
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
  forM_ [("putc", "putc"), ("getc", "getc"), ("openFile", "open"), ("createFile", "create"), ("appendFile", "append"), ("readByte", "read"), ("readAllBytes", "readAll"), ("closeFile", "close"), ("writeBytes", "write")] $ \(op, l) ->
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
