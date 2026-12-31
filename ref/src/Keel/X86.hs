-- | x86-64 back end: the lowered IR ("Keel.Lower") → x86-64 assembly for Linux (GNU as, Intel
-- syntax), linked with the C library by @gcc -no-pie@. The code generation follows
-- "Keel.AArch64": the common right-hand sides are computed straight into their variable's
-- register from their operands' registers, a comparison only an if uses becomes a branch, a
-- self tail call moves its arguments into the parameters at once, and a reduction over an
-- array runs in SSE registers. The rest is computed into rax and stored, as in "Keel.RiscV".
-- The hosted runtime (printf, files, KEEL_STATS) follows "Keel.AArch64".
--
-- Keel's own calling convention: rax = block / result, arguments in rdi, rsi, rdx, rcx, r8, r9,
-- r10. Variables live in rbx, r12–r15 (callee-saved, as for C) or in stack slots; rbp is the
-- frame pointer. Scratch: r11 and r10 hold operands, r9 and r8 temporaries (the allocator
-- leaves r8, r9 and rsi alone); rdx and rcx for division, shifts and inline reference counting. Calls
-- into the C library follow the System V ABI, with the stack 16-byte aligned at every call.
--
-- The heap is 14 GB of address space reserved with mmap (MAP_NORESERVE) at startup, at 1 GB:
-- pages are only backed when touched. There, a packed slot ((child - block) / 8 in 32 bits,
-- spec/memory.md) reaches from any heap block to any other and to the static blocks of the
-- binary, which -no-pie puts at 4 MB.
module Keel.X86 (compileX86, compileX86Mono, linkCommand) where

import Control.Monad (forM_, unless, when)
import Control.Monad.Trans.State.Strict (State, execState, gets, modify')
import Data.Bits ((.|.), shiftL)
import Data.ByteString qualified as B
import Data.Char (isAscii, isPrint)
import Data.List (elemIndex, nub)
import Data.Map.Strict qualified as M
import Data.Maybe (fromMaybe)
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Keel.AArch64 (LayoutIndex, Loc (..), constData, Reduction (..), allocate, bound, dataOf, keyOfIdx, layoutIndex, maxSmall, performedOps, prepare, prepareMonoAt, printerTypes, pruneRuntime, reduction, runtimeBegin, runtimeEnd, tailRetCount, templateIdx, uses)
import Keel.Asm qualified as K
import Keel.Lower
import Keel.ParRuntime (ParAsm (..), ctxSize, emitParRuntime, maxWorkers)
import Keel.Runtime qualified as R
import Keel.Syntax
import Numeric (showOct)

compileX86 :: Program -> Either String String
compileX86 p = do
  (decls, t, lp) <- prepare p
  pure (emitProgram decls t lp)

-- | Compile an already-optimized, checked monomorphic program for x86-64 Linux.
compileX86Mono :: Program -> Ty -> Either String String
compileX86Mono checked t = do
  (decls, t', lp) <- prepareMonoAt 64 False checked t
  pure (emitProgram decls t' lp)

-- | How to turn the assembly into a program on x86-64 Linux.
linkCommand :: FilePath -> FilePath -> (String, [String])
linkCommand s out = ("gcc", ["-no-pie", "-pthread", "-Wl,-x", "-o", out, s, "-lm"])

heapReserve :: Integer
heapReserve = 14 * 1024 * 1024 * 1024

data GS = GS
  { gsLabel :: !Int
  , gsLines :: [String]
  , gsStrings :: !(M.Map String String)
  , gsNullary :: !(S.Set Integer)
  , gsLayouts :: !(M.Map (Integer, Int, Integer) Integer)
  , gsLayoutIdx :: !LayoutIndex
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
  modify' (\s -> s {gsLabel = n + 1})
  pure (".Lk" ++ show n)

str :: String -> G String
str s = do
  m <- gets gsStrings
  case M.lookup s m of
    Just l -> pure l
    Nothing -> do
      let l = ".Lstr" ++ show (M.size m)
      modify' (\st -> st {gsStrings = M.insert s l m})
      pure l

-- | A string for .asciz: printable ASCII as is, the rest as octal escapes of its UTF-8 bytes.
asciz :: String -> String
asciz s = "\"" ++ concatMap esc s ++ "\""
  where
    esc c
      | c == '"' || c == '\\' = ['\\', c]
      | isAscii c && isPrint c = [c]
      | otherwise = concat ["\\" ++ pad (showOct b "") | b <- B.unpack (TE.encodeUtf8 (T.singleton c))]
    pad o = replicate (3 - length o) '0' ++ o

printStr :: String -> G ()
printStr s = do
  l <- str s
  ins ("lea rax, [rip + " ++ l ++ "]")
  ins "call _keel_print_str"

-- | Load a constant (any 64-bit pattern, given as a mathematical integer).
li :: String -> Integer -> G ()
li r n
  | v >= -(2 ^ (31 :: Int)) && v < 2 ^ (31 :: Int) = ins ("mov " ++ r ++ ", " ++ show v)
  | otherwise = ins ("movabs " ++ r ++ ", " ++ show v)
  where
    u = n `mod` (2 ^ (64 :: Int))
    v = if u >= 2 ^ (63 :: Int) then u - 2 ^ (64 :: Int) else u

-- | A memory operand: qword (or dword) ptr [base + off].
mem, mem32 :: String -> Int -> String
mem b off = "qword ptr [" ++ b ++ disp off ++ "]"
mem32 b off = "dword ptr [" ++ b ++ disp off ++ "]"

disp :: Int -> String
disp off
  | off == 0 = ""
  | off > 0 = " + " ++ show off
  | otherwise = " - " ++ show (negate off)

-- | A 64-bit register's low 32 bits.
w32 :: String -> String
w32 r = case r of
  'r' : n@(d : _) | d `elem` ['0' .. '9'] -> 'r' : n ++ "d"
  'r' : rest -> 'e' : rest
  _ -> r

-- | Keel's argument registers: 0 is the block / result.
argReg :: Int -> String
argReg i = ["rax", "rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10"] !! i

address :: String -> String -> G ()
address r sym = ins ("lea " ++ r ++ ", [rip + " ++ sym ++ "]")

emitProgram :: [Decl] -> Ty -> LProg -> String
emitProgram decls mainTy lp@(LProg funs statics mainF _ layouts consts _) = unlines (pruneRuntime (reverse (gsLines final)))
  where
    lIdx = layoutIndex layouts
    par = usesParallel lp
    final = execState gen (GS 0 [] M.empty S.empty layouts lIdx par)
    printers = printerTypes decls mainTy
    gen = do
      line "\t.intel_syntax noprefix"
      line "\t.text"
      emitEntry (enumsOf decls) printers mainTy
      forM_ (M.toList funs) $ \(i, f) -> emitFun ("_kf_" ++ show i) f
      emitFun "_kf_main" mainF
      forM_ (M.toList printers) $ \(_, (t, lbl)) -> emitPrinter decls printers lbl t
      line runtimeBegin
      emitRuntime (performedOps (mainF : M.elems funs))
      line runtimeEnd
      line "\t.data"
      line "\t.p2align 3"
      forM_ statics $ \(i, name, fs) -> do
        ins ".quad 0x80000000\t\t# header: immortal"
        line ("_kc_" ++ show i ++ ":\t\t\t# static block of " ++ name)
        forM_ fs $ \f -> ins (".quad _kf_" ++ show f)
      tags <- gets gsNullary
      forM_ (S.toList tags) $ \t -> do
        ins (".quad " ++ show ((countUnit .|. templateIdx lIdx t) .|. 0x80000000) ++ "\t\t# header: immortal, layout " ++ show t)
        line ("_kn_" ++ show t ++ ":\t\t\t# every constructor without fields with this layout")
      mapM_ line (constData (".quad", ".quad", ".long", ".L") layouts consts)
      -- The words and pointer map of each layout whose header holds a field (spec/memory.md).
      line "\t.p2align 2"
      line "_keel_layouts:"
      let byId = M.fromList [(i, (n, bm)) | ((_, n, bm), i) <- M.toList layouts]
      forM_ [fieldLayouts .. maybe (fieldLayouts - 1) fst (M.lookupMax byId)] $ \i ->
        ins (".long " ++ show (maybe 0 (\(n, bm) -> toInteger n .|. (bm `shiftL` 8)) (M.lookup i byId)))
      line "\t.p2align 3"
      line "_keel_heap_ptr:" -- set by main: the heap's next free byte, and its end
      ins ".quad 0, 0"
      line "_keel_arena_base:" -- as in "Keel.AArch64"
      ins ".quad -1"
      line "_keel_arena_top:"
      ins ".quad 0"
      line "_keel_fl:"
      ins ".quad _keel_freelists"
      line "_keel_cells:" -- one word per cell element (Keel.Syntax.cellSlots)
      mapM_ (\v -> ins (".quad " ++ show v)) (cellInits decls)
      line "\t.bss"
      line "\t.p2align 3"
      line "_keel_freelists:"
      ins (".zero " ++ show (8 * (maxSmall + 1 + numLargeBins)))
      line "_keel_nofree:"
      ins (".zero " ++ show (8 * (maxSmall + 1 + numLargeBins)))
      line "_keel_stats:"
      ins ".zero 32"
      line "_keel_handlers:"
      ins ".zero 8"
      when par $ do
        line "\t.data"
        line "\t.p2align 4"
        line "_keel_main_ctx:"
        ins ".quad 0, 0"
        ins ".quad -1"
        ins ".quad 0"
        ins ".quad _keel_main_ctx+80"
        ins ".quad 0"
        ins (".zero " ++ show (ctxSize - 48))
        line "\t.bss"
        line "\t.p2align 3"
        line "_keel_global_heap_ptr:"
        ins ".zero 8"
        line "_keel_global_heap_end:"
        ins ".zero 8"
        line "_keel_pool_mu:"
        ins ".zero 64"
        line "_keel_pool_cv:"
        ins ".zero 64"
        line "_keel_pool_done_cv:"
        ins ".zero 64"
        line "_keel_pool_head:"
        ins ".zero 8"
        line "_keel_pool_stop:"
        ins ".zero 8"
        line "_keel_pool_nworkers:"
        ins ".zero 8"
        line "_keel_pool_tids:"
        ins (".zero " ++ show (8 * (maxWorkers + 1)))
        line "\t.p2align 4"
        line "_keel_worker_ctxs:"
        ins (".zero " ++ show (ctxSize * (maxWorkers + 1)))
      line "\t.section .rodata"
      strs <- gets gsStrings
      forM_ (M.toList strs) $ \(s, l) -> line (l ++ ":\t.asciz " ++ asciz s)
      line "\t.section .note.GNU-stack,\"\",@progbits"

-- Functions -------------------------------------------------------------------------------

-- | A function's frame: where each variable lives and which registers to restore (allocation
-- as in "Keel.AArch64", with rbx and r12–r15). fLoop: the function's own label, when a call to
-- itself in tail position can move its arguments into the parameters and jump back. fUses: how
-- often each variable occurs (a comparison used once, by an if, becomes a branch).
data Slots = Slots {fLocs :: M.Map String Loc, fSaved :: [(String, Int)], fLoop :: Maybe String, fRetLabel :: Maybe String, fUses :: M.Map String Int, fParams :: [String]}

emitFun :: String -> Fun -> G ()
emitFun lbl f@(Fun name params base env envPtrs dropsSelf body) = do
  when (length params > 7) $ error "more than 7 parameters"
  par <- gets gsPar
  let regs = if par then ["rbx", "r12", "r13", "r14"] else ["rbx", "r12", "r13", "r14", "r15"]
      (locs, saved, frame) = allocate regs f (params ++ env ++ bound body)
      retLbl = if tailRetCount body >= 2 then Just (".L" ++ lbl ++ "_ret") else Nothing
      slots = Slots locs saved (if null env && not dropsSelf then Just lbl else Nothing) retLbl (M.fromListWith (+) [(v, 1) | v <- uses body]) params
  line "\t.p2align 4"
  line (lbl ++ ":\t\t\t# " ++ name)
  ins "push rbp"
  ins "mov rbp, rsp"
  when (frame > 0) $ ins ("sub rsp, " ++ show frame)
  forM_ saved $ \(r, off) -> ins ("mov " ++ mem "rsp" off ++ ", " ++ r)
  forM_ (zip [base ..] env) $ \(j, v) -> do
    ins ("mov r11, " ++ mem "rax" (8 * j))
    store slots "r11" v
  forM_ (zip [1 ..] params) $ \(r, p) -> store slots (argReg r) p
  forM_ (fLoop slots >> reduction lbl f) (vectorLoop slots)
  line (".L" ++ lbl ++ "_loop:")
  forM_ envPtrs $ \v -> dup slots v
  when dropsSelf $ ins "call _keel_drop" -- rax is still the block
  expr slots Nothing body
  forM_ retLbl $ \rl -> do
    line (rl ++ ":")
    leave slots
    ins "ret"

-- | Leave a Keel function: restore its callee-saved registers, then the frame.
leave :: Slots -> G ()
leave slots = do
  forM_ (fSaved slots) $ \(r, off) -> ins ("mov " ++ r ++ ", " ++ mem "rsp" off)
  ins "mov rsp, rbp"
  ins "pop rbp"

store, load' :: Slots -> String -> String -> G ()
store slots r v = case fLocs slots M.! v of
  InReg x -> unless (x == r) $ ins ("mov " ++ x ++ ", " ++ r)
  InSlot i -> ins ("mov " ++ mem "rsp" (8 * i) ++ ", " ++ r)
load' slots r v = case fLocs slots M.! v of
  InReg x -> unless (x == r) $ ins ("mov " ++ r ++ ", " ++ x)
  InSlot i -> ins ("mov " ++ r ++ ", " ++ mem "rsp" (8 * i))

atom :: Slots -> String -> Atom -> G ()
atom slots r a = case a of
  AInt n -> li r n
  AVar v -> load' slots r v
  AGlobal i -> address r ("_kc_" ++ show i)
  ANullary t -> modify' (\s -> s {gsNullary = S.insert t (gsNullary s)}) >> address r ("_kn_" ++ show t)
  AStatic i -> address r (".L_ks_" ++ show i)

-- | Increment a reference count inline (r11, edx). The header's low half (spec/memory.md): the
-- count moves by 1024, an immortal block is negative, and a count of 0 is a freed block.
dup :: Slots -> String -> G ()
dup slots v = do
  par <- gets gsPar
  lSkip <- newLabel
  load' slots "r11" v
  ins ("mov edx, " ++ mem32 "r11" (-8))
  ins "test edx, edx"
  ins ("js " ++ lSkip)
  if par
    then do
      lMt <- newLabel
      ins "test edx, 0x40000000"
      ins ("jnz " ++ lMt)
      ins ("sub edx, " ++ show countUnit)
      ins "js _keel_panic_rc"
      ins ("add edx, " ++ show (2 * countUnit))
      ins ("mov " ++ mem32 "r11" (-8) ++ ", edx")
      ins ("jmp " ++ lSkip)
      line (lMt ++ ":")
      ins "call _keel_dup_mt"
    else do
      ins ("sub edx, " ++ show countUnit)
      ins "js _keel_panic_rc"
      ins ("add edx, " ++ show (2 * countUnit))
      ins ("mov " ++ mem32 "r11" (-8) ++ ", edx")
  line (lSkip ++ ":")

emitReturn :: Slots -> G ()
emitReturn slots = case fRetLabel slots of
  Just rl -> ins ("jmp " ++ rl)
  Nothing -> leave slots >> ins "ret"

expr :: Slots -> Maybe (String, String) -> Expr -> G ()
expr slots join e = case e of
  Ret a -> case join of
    Nothing -> atom slots "rax" a >> emitReturn slots
    Just (v, lbl) -> do
      case fLocs slots M.! v of
        InReg r -> atom slots r a
        InSlot _ -> atom slots "rax" a >> store slots "rax" v
      ins ("jmp " ++ lbl)
  Bind x rhs (Ret (AVar y)) | x == y, Nothing <- join -> case tailCall rhs of
    Just tc -> tc
    Nothing -> do
      direct <- rhsInto slots "rax" rhs
      unless direct (rhsCode slots rhs)
      emitReturn slots
  Bind x rhs (Ret (AVar y)) | x == y, Just (v, lbl) <- join -> do
    let d = destOf slots v
    direct <- rhsInto slots d rhs
    unless direct (rhsCode slots rhs)
    when (not direct || d == "rax") $ store slots "rax" v
    ins ("jmp " ++ lbl)
  -- A comparison used only by the if after it: compare and branch, no 0/1 value.
  Bind c (RPrim op it a b) (BindIf x (AVar c') ea eb rest)
    | c == c', op `elem` [Eq, Lt], M.lookup c (fUses slots) == Just 2 -> do
        ra <- operand slots "r11" a
        rb <- operandI slots "r10" b
        ins ("cmp " ++ ra ++ ", " ++ rb)
        let jElse = if op == Eq then "jne" else if signed it then "jge" else "jae"
        ifThen x (\l -> ins (jElse ++ " " ++ l)) ea eb rest
  Bind x rhs rest -> do
    let d = destOf slots x
    direct <- rhsInto slots d rhs
    unless direct (rhsCode slots rhs)
    when (not direct || d == "rax") $ store slots "rax" x
    expr slots join rest
  BindIf x c a b rest -> do
    rc <- operand slots "r11" c
    ins ("test " ++ rc ++ ", " ++ rc)
    ifThen x (\l -> ins ("jz " ++ l)) a b rest
  BindCase x s bs rest -> do
    let tailPos = isNothingJ && returns x rest
    lJoin <- newLabel
    labels <- mapM (const newLabel) bs
    atom slots "r11" s
    ins ("mov r11d, " ++ mem32 "r11" (-8))
    ins ("and r11d, " ++ show layoutMask) -- the layout, in the header
    -- Compare against every layout but the last, whose branch comes first and falls through.
    forM_ (zip (init bs) labels) $ \((tag, _, _), l) -> do
      ins ("cmp r11d, " ++ show tag)
      ins ("je " ++ l)
    forM_ (zip (last bs : init bs) (last labels : init labels)) $ \((_, _, body), l) -> do
      line (l ++ ":")
      expr slots (target tailPos x lJoin) body
    unless tailPos $ do
      line (lJoin ++ ":")
      expr slots join rest
  Dup v rest -> dup slots v >> expr slots join rest
  Drop v 0 rest -> do
    load' slots "rax" v
    ins "call _keel_drop"
    expr slots join rest
  Drop v mask rest -> do
    load' slots "rax" v
    li "rdi" mask
    ins "call _keel_drop_fields"
    expr slots join rest
  DropReuse v mask tok rest -> do
    load' slots "rax" v
    li "rdi" mask
    ins "call _keel_drop_reuse"
    store slots "rax" tok
    expr slots join rest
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

    tailCall rhs = case rhs of
      RCall f a -> Just $ do
        atom slots "rax" f
        atom slots "rdi" a
        ins ("mov r11, " ++ mem "rax" 0)
        leave slots
        ins "jmp r11"
      RCallKnown i as
        | fLoop slots == Just ("_kf_" ++ show i) -> Just $ do
            moves slots [(fLocs slots M.! p, a) | (p, a) <- zip (fParams slots) as]
            ins ("jmp .L_kf_" ++ show i ++ "_loop")
        | otherwise -> Just $ do
            forM_ (zip [1 ..] as) $ \(r, a) -> atom slots (argReg r) a
            leave slots
            ins ("jmp _kf_" ++ show i)
      RProj a i -> Just $ do
        atom slots "rax" a
        ins "xor edi, edi"
        ins ("mov r11, " ++ mem "rax" (8 * i))
        leave slots
        ins "jmp r11"
      _ -> Nothing

-- | The register holding an atom: its own, if it lives in one; otherwise it is loaded into r.
operand :: Slots -> String -> Atom -> G String
operand slots r a = case a of
  AVar v | InReg x <- fLocs slots M.! v -> pure x
  _ -> atom slots r a >> pure r

-- | An instruction's second operand: a 32-bit immediate, or a register.
operandI :: Slots -> String -> Atom -> G String
operandI slots r a = case a of
  AInt n | n >= -(2 ^ (31 :: Int)), n < 2 ^ (31 :: Int) -> pure (show n)
  _ -> operand slots r a

-- | Where a variable is computed: its own register, or rax when it lives in a slot.
destOf :: Slots -> String -> String
destOf slots x = case fLocs slots M.! x of
  InReg r -> r
  InSlot _ -> "rax"

-- | The common right-hand sides, computed straight into register d from their operands'
-- registers; False for the rest (rhsCode computes those into rax). d is written only after
-- the operands are read, or through r11, since it may share a register with an operand that
-- dies here.
rhsInto :: Slots -> String -> Rhs -> G Bool
rhsInto slots d rhs = case rhs of
  RAtom a -> atom slots d a >> pure True
  RPrim Eq _ a b -> compare' a b "sete"
  RPrim Lt it a b -> compare' a b (if signed it then "setl" else "setb")
  RPrim (Arith ov aop) (IntTy sgn 64) a b
    | ov `elem` [Wrap, Checked], aop `elem` [Add, Sub] || (aop == Mul && (sgn || ov == Wrap)) -> do
        binop (case aop of Add -> "add"; Sub -> "sub"; _ -> "imul") (aop /= Sub) (aop /= Mul) a b
        when (ov == Checked) $ ins ((if sgn then "jo" else "jc") ++ " _keel_panic_overflow")
        pure True
  -- Canonical (sign- or zero-extended) operands give a canonical result: any width.
  RPrim (Bits bop) _ a b | bop `elem` [And, Or, Xor] -> do
    binop (case bop of And -> "and"; Or -> "or"; _ -> "xor") True True a b
    pure True
  -- A shift by a constant in range: one instruction. A right shift of a canonical value stays
  -- canonical; a left shift only at 64 bits, where nothing needs re-extending.
  RPrim (Bits bop) (IntTy sgn n) a (AInt k)
    | k >= 0, k < 64, bop == Shr || (bop == Shl && n == 64) -> do
        ra <- operand slots "r11" a
        unless (ra == d) $ ins ("mov " ++ d ++ ", " ++ ra)
        ins ((if bop == Shl then "shl " else if sgn then "sar " else "shr ") ++ d ++ ", " ++ show k)
        pure True
  -- Division by a constant that is neither 0 nor -1 can't panic.
  RPrim (Arith Checked aop) (IntTy sgn _) a (AInt k)
    | aop `elem` [Div, Rem], k /= 0, k /= -1 || not sgn -> do
        atom slots "rax" a
        li "r10" k
        if sgn then ins "cqo" >> ins "idiv r10" else ins "xor edx, edx" >> ins "div r10"
        let r = if aop == Div then "rax" else "rdx"
        unless (r == d) $ ins ("mov " ++ d ++ ", " ++ r)
        pure True
  RField a i -> do
    ra <- operand slots "r11" a
    ins ("mov " ++ d ++ ", " ++ mem ra (8 * i))
    pure True
  RRel a i -> do
    ra <- operand slots "r11" a
    ins ("movsxd r10, " ++ mem32 ra (4 * i))
    ins ("lea " ++ d ++ ", [" ++ ra ++ " + r10*8]")
    pure True
  RHeader a sgn -> do
    ra <- operand slots "r11" a
    ins (narrowLoad sgn d ++ mem32 ra (-4))
    pure True
  -- To a 64-bit type the canonical form doesn't change: a move.
  RConv to a | bits to == 64 -> atom slots d a >> pure True
  RArray ALength _ [a] -> do
    ra <- operand slots "r11" a
    ins ("mov " ++ d ++ ", " ++ mem ra 0)
    pure True
  RArray AGet e [a, i] -> do
    ra <- operand slots "r11" a
    ri <- operand slots "r10" i
    ins ("cmp " ++ ri ++ ", " ++ mem ra 0)
    ins "jae _keel_panic_bounds" -- unsigned: a negative index is out of bounds too
    elementInto e d ra ri
    pure True
  RIndex a i e -> do
    ra <- operand slots "r11" a
    ri <- operand slots "r10" i
    elementInto e d ra ri
    pure True
  _ -> pure False
  where
    compare' a b set = do
      ra <- operand slots "r11" a
      rb <- operandI slots "r10" b
      ins ("cmp " ++ ra ++ ", " ++ rb)
      ins (set ++ " al")
      ins ("movzx " ++ w32 d ++ ", al")
      pure True
    -- d = a op b, in x86's two-operand form; b may be an immediate (not for imul's).
    binop op commutative immOk a b = do
      ra <- operand slots "r11" a
      rb <- (if immOk then operandI else operand) slots "r10" b
      case () of
        _
          | ra == d -> ins (op ++ " " ++ d ++ ", " ++ rb)
          | rb == d && commutative -> ins (op ++ " " ++ d ++ ", " ++ ra)
          | rb == d -> do
              unless (ra == "r11") $ ins ("mov r11, " ++ ra)
              ins (op ++ " r11, " ++ rb)
              ins ("mov " ++ d ++ ", r11")
          | otherwise -> ins ("mov " ++ d ++ ", " ++ ra) >> ins (op ++ " " ++ d ++ ", " ++ rb)

-- | Load element ri of array ra into d.
elementInto :: Elem -> String -> String -> String -> G ()
elementInto e d ra ri = case e of
  ENarrow sgn -> ins (narrowLoad sgn d ++ "dword ptr [" ++ ra ++ " + " ++ ri ++ "*4 + 16]")
  EByte sgn -> ins (byteLoad sgn d ++ "byte ptr [" ++ ra ++ " + " ++ ri ++ " + 16]")
  _ -> ins ("mov " ++ d ++ ", qword ptr [" ++ ra ++ " + " ++ ri ++ "*8 + 16]")

-- | Move atoms into locations all at once (a self tail call's arguments into its parameters):
-- a move waits while its destination is still to be read; a cycle goes through a scratch
-- register (at most three cycles among seven parameters). r11 carries slot-to-slot moves.
moves :: Slots -> [(Loc, Atom)] -> G ()
moves slots ms0 = go [(d, src a) | (d, a) <- ms0, src a /= Left d] ["r8", "r9", "r10", "rdx", "rcx", "rsi"]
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
      (InSlot i, Left (InReg r)) -> ins ("mov " ++ mem "rsp" (8 * i) ++ ", " ++ r)
      (InSlot i, Left l) -> load "r11" l >> ins ("mov " ++ mem "rsp" (8 * i) ++ ", r11")
      (InSlot i, Right a) -> atom slots "r11" a >> ins ("mov " ++ mem "rsp" (8 * i) ++ ", r11")
    load r l = case l of
      InReg x -> unless (x == r) $ ins ("mov " ++ r ++ ", " ++ x)
      InSlot i -> ins ("mov " ++ r ++ ", " ++ mem "rsp" (8 * i))

-- | A reduction over an array ("Keel.AArch64".reduction) four elements at a time in SSE
-- registers, two 64-bit lanes each: from the current i to the last multiple of four before
-- the end, then the scalar loop does the rest. 4-byte elements are widened as they are loaded
-- (pmovsxdq / pmovzxdq, SSE4.1). With a checked acc + e the result is kept only if every e was
-- ≥ 0 and no lane's sum overflowed, as on ARM: then the checked adds of the lanes panic
-- exactly when the scalar loop would; otherwise the scalar loop redoes those elements (the
-- loop is pure).
--
-- Registers: xmm0, xmm1 the lane sums, xmm2, xmm3 the sign bits seen (two chains), xmm4 the
-- ORs feeding them, xmm5–xmm7 the invariants and constants, xmm8, xmm9 the elements,
-- xmm10–xmm15 the other values (two each).
vectorLoop :: Slots -> Reduction -> G ()
vectorLoop slots red = when (length scalars <= 3 && length (rNodes red) <= 3) $ do
  lSkip <- newLabel
  lLoop <- newLabel
  atom slots "r11" (AVar (rXs red))
  atom slots "r10" (AVar (rI red))
  ins "mov rcx, qword ptr [r11]"
  ins "sub rcx, r10"
  ins "cmp rcx, 4"
  ins ("jl " ++ lSkip)
  ins "and rcx, -4"
  ins ("lea r8, [r11 + r10*" ++ show size ++ " + 16]")
  ins ("lea r9, [r8 + rcx*" ++ show size ++ "]")
  forM_ ["xmm0", "xmm1", "xmm2", "xmm3"] $ \x -> ins ("pxor " ++ x ++ ", " ++ x)
  forM_ (zip scalars [5 :: Int ..]) $ \(a, k) -> do
    atom slots "rdx" a
    ins ("movq xmm" ++ show k ++ ", rdx")
    ins ("punpcklqdq xmm" ++ show k ++ ", xmm" ++ show k)
  line (lLoop ++ ":")
  case rElem red of
    ENarrow sgn -> do
      let x = if sgn then "pmovsxdq" else "pmovzxdq"
      ins (x ++ " xmm8, qword ptr [r8]")
      ins (x ++ " xmm9, qword ptr [r8 + 8]")
    _ -> ins "movdqu xmm8, xmmword ptr [r8]" >> ins "movdqu xmm9, xmmword ptr [r8 + 16]"
  ins ("add r8, " ++ show (4 * size))
  forM_ (rNodes red) $ \(t, op, a, b) -> forM_ [0, 1] $ \h -> do
    ins ("movdqa " ++ vreg (AVar t) h ++ ", " ++ vreg a h)
    ins (opName op ++ " " ++ vreg (AVar t) h ++ ", " ++ vreg b h)
  let e = AVar (rE red)
  forM_ [0, 1] $ \h -> ins ("paddq xmm" ++ show h ++ ", " ++ vreg e h)
  when (rChecked red) $ do
    ins ("movdqa xmm4, " ++ vreg e 0)
    ins ("por xmm4, " ++ vreg e 1)
    ins "por xmm2, xmm4"
    ins "movdqa xmm4, xmm0"
    ins "por xmm4, xmm1"
    ins "por xmm3, xmm4"
  ins "cmp r8, r9"
  ins ("jne " ++ lLoop)
  when (rChecked red) $ do
    ins "por xmm2, xmm3"
    ins "movmskpd edx, xmm2" -- the lanes' sign bits
    ins "test edx, edx"
    ins ("jnz " ++ lSkip)
  atom slots "rsi" (AVar (rAcc red))
  forM_ [(x, lane) | x <- ["xmm0", "xmm1"], lane <- [0, 1 :: Int]] $ \(x, lane) -> do
    ins (if lane == 0 then "movq rdx, " ++ x else "pextrq rdx, " ++ x ++ ", 1")
    ins "add rsi, rdx"
    when (rChecked red) $ ins "jo _keel_panic_overflow"
  ins "add r10, rcx"
  store slots "r10" (rI red)
  store slots "rsi" (rAcc red)
  line (lSkip ++ ":")
  where
    size = case rElem red of
      ENarrow _ -> 4 :: Int
      _ -> 8
    temps = rElems red ++ [t | (t, _, _, _) <- rNodes red]
    scalars = nub [o | (_, _, a, b) <- rNodes red, o <- [a, b], case o of AVar v -> v `notElem` temps; _ -> True]
    vreg a h = case a of
      AVar v | v `elem` rElems red -> "xmm" ++ show (8 + h :: Int)
      AVar v | Just k <- elemIndex v [t | (t, _, _, _) <- rNodes red] -> "xmm" ++ show (10 + 2 * k + h)
      _ -> "xmm" ++ show (5 + fromMaybe 0 (elemIndex a scalars))
    opName op = case op of
      Bits And -> "pand"
      Bits Or -> "por"
      Bits Xor -> "pxor"
      Arith _ Sub -> "psubq"
      _ -> "paddq"

-- | Allocate a block into rax (header written). Clobbers rax, rdi, rcx, rdx, r10, r11 only.
alloc :: Int -> Integer -> G ()
alloc fields lid = do
  idx <- gets gsLayoutIdx
  let t = templateIdx idx lid
      -- A packed layout has fewer words than fields.
      n = maybe fields (\(_, w, _) -> w) (keyOfIdx idx lid)
  li "rax" (toInteger n)
  li "rdi" t
  ins "call _keel_alloc"

rhsCode :: Slots -> Rhs -> G ()
rhsCode slots rhs = case rhs of
  RJoin {} -> error "RJoin: only 32-bit targets lower to it"
  RAtom a -> atom slots "rax" a
  RPrim op it a b -> do
    atom slots "r11" a
    atom slots "r10" b
    case op of
      Eq -> ins "cmp r11, r10" >> ins "sete al" >> ins "movzx eax, al"
      Lt -> ins "cmp r11, r10" >> ins ((if signed it then "setl" else "setb") ++ " al") >> ins "movzx eax, al"
      Arith _ aop | aop `elem` [Div, Rem] -> divide it aop
      Arith ov aop -> arith it ov aop
      Bits bop -> bitwise it bop
  RCell k v -> do
    atom slots "r10" k
    mapM_ (atom slots "rax") v
    ins "lea r11, [rip + _keel_cells]"
    case v of
      Nothing -> ins "mov rax, qword ptr [r11 + 8*r10]"
      Just _ -> ins "mov qword ptr [r11 + 8*r10], rax" >> ins "xor eax, eax"
  RCall f a -> do
    atom slots "rax" f
    atom slots "rdi" a
    ins ("call " ++ mem "rax" 0)
  RCallKnown i as -> do
    forM_ (zip [1 ..] as) $ \(r, a) -> atom slots (argReg r) a
    ins ("call _kf_" ++ show i)
  RClosure i fvs lid -> do
    alloc (1 + length fvs) lid
    address "r9" ("_kf_" ++ show i)
    ins ("mov " ++ mem "rax" 0 ++ ", r9")
    storeAll 1 fvs
  RCodata is fvs lid -> do
    alloc (length is + length fvs) lid
    forM_ (zip [0 ..] is) $ \(j, i) -> do
      address "r9" ("_kf_" ++ show i)
      ins ("mov " ++ mem "rax" (8 * j) ++ ", r9")
    storeAll (length is) fvs
  RProj a i -> do
    atom slots "rax" a
    ins "xor edi, edi"
    ins ("call " ++ mem "rax" (8 * i))
  RAlloc lid h as -> do
    alloc (length as) lid
    fields lid h as
  RAllocAt tok lid h as -> do
    lFresh <- newLabel
    lDone <- newLabel
    load' slots "rax" tok
    ins "test rax, rax"
    ins ("jz " ++ lFresh)
    gets (\st -> countUnit .|. templateIdx (gsLayoutIdx st) lid) >>= li "r9"
    ins ("mov " ++ mem "rax" (-8) ++ ", r9")
    par <- gets gsPar
    ins (if par then "inc qword ptr [r15 + 64]" else "inc qword ptr [rip + _keel_stats + 16]")
    ins ("jmp " ++ lDone)
    line (lFresh ++ ":")
    alloc (length as) lid
    line (lDone ++ ":")
    fields lid h as
  RField a i -> atom slots "r11" a >> ins ("mov rax, " ++ mem "r11" (8 * i))
  RRel a i -> do
    atom slots "r11" a
    ins ("movsxd r10, " ++ mem32 "r11" (4 * i))
    ins "lea rax, [r11 + r10*8]"
  RHeader a sgn -> atom slots "r11" a >> ins (narrowLoad sgn "rax" ++ mem32 "r11" (-4))
  RSetField a i b -> do
    atom slots "r11" a
    atom slots "r10" b
    ins ("mov " ++ mem "r11" (8 * i) ++ ", r10")
    li "rax" 0
  RPushHandler cs lid -> do
    alloc (2 + 2 * length cs) lid
    par <- gets gsPar
    ins (if par then "mov r9, qword ptr [r15 + 40]" else "mov r9, qword ptr [rip + _keel_handlers]")
    ins ("mov " ++ mem "rax" 0 ++ ", r9") -- the enclosing frame
    li "r9" (toInteger (length cs))
    ins ("mov " ++ mem "rax" 8 ++ ", r9")
    forM_ (zip [0 ..] cs) $ \(i, (n, a)) -> do
      li "r9" (toInteger n)
      ins ("mov " ++ mem "rax" (8 * (2 + 2 * i)) ++ ", r9")
      atom slots "r9" a
      ins ("mov " ++ mem "rax" (8 * (3 + 2 * i)) ++ ", r9")
    ins (if par then "mov qword ptr [r15 + 40], rax" else "mov qword ptr [rip + _keel_handlers], rax")
  RPopHandler a -> do
    atom slots "rax" a
    ins ("mov r11, " ++ mem "rax" 0)
    par <- gets gsPar
    ins (if par then "mov qword ptr [r15 + 40], r11" else "mov qword ptr [rip + _keel_handlers], r11")
    ins "call _keel_drop"
    ins "xor eax, eax"
  RPerform n a -> do
    atom slots "rdi" a
    li "rax" (toInteger n)
    ins "call _keel_perform"
  -- ponytail: hosted targets have no MMIO or Hart, so only a handler takes these: build the pair.
  RPerform2 n lid a b -> do
    rhsCode slots (RAlloc lid Nothing [a, b])
    ins "mov rdi, rax"
    li "rax" (toInteger n)
    ins "call _keel_perform"
  RConv to a -> atom slots "rax" a >> canonical to
  -- f64 lives in general registers as its bits; xmm0 and xmm1 hold it for the operation.
  RFPrim op a b -> do
    atom slots "r11" a
    atom slots "r10" b
    ins "movq xmm0, r11"
    ins "movq xmm1, r10"
    case op of
      -- ucomisd: unordered (NaN) sets ZF, PF and CF, so == also needs PF clear.
      Eq -> ins "ucomisd xmm0, xmm1" >> ins "sete al" >> ins "setnp r9b" >> ins "and al, r9b" >> ins "movzx eax, al"
      Lt -> ins "ucomisd xmm1, xmm0" >> ins "seta al" >> ins "movzx eax, al"
      Arith _ aop -> do
        ins ((case aop of Add -> "addsd"; Sub -> "subsd"; Mul -> "mulsd"; _ -> "divsd") ++ " xmm0, xmm1")
        ins "movq rax, xmm0"
      _ -> error "float primitive"
  RFOfInt it a -> do
    atom slots "r11" a
    if bits it == 64 && not (signed it)
      then do
        -- A u64 with the top bit set: halve it (keeping the low bit, so it rounds the same),
        -- convert, double.
        lBig <- newLabel
        lDone <- newLabel
        ins "test r11, r11"
        ins ("js " ++ lBig)
        ins "cvtsi2sd xmm0, r11"
        ins ("jmp " ++ lDone)
        line (lBig ++ ":")
        ins "mov r9, r11"
        ins "shr r9, 1"
        ins "and r11d, 1"
        ins "or r9, r11"
        ins "cvtsi2sd xmm0, r9"
        ins "addsd xmm0, xmm0"
        line (lDone ++ ":")
      else ins "cvtsi2sd xmm0, r11"
    ins "movq rax, xmm0"
  RFloat op as -> do
    forM_ (zip ["r11", "r10"] as) $ \(r, a) -> atom slots r a
    ins "movq xmm0, r11"
    when (length as > 1) (ins "movq xmm1, r10")
    case op of
      FToInt it -> floatToInt it
      FGe -> ins "ucomisd xmm0, xmm1" >> ins "setae al" >> ins "movzx eax, al" -- CF is set when unordered
      FSqrt -> ins "sqrtsd xmm0, xmm0" >> ins "movq rax, xmm0"
      FLibm f -> ins ("call " ++ f) >> ins "movq rax, xmm0"
      _ -> error ("float operation " ++ show op ++ " is a copy")
  RArena True -> ins "call _keel_arena_open"
  RArena False -> ins "call _keel_arena_close"
  RPar f g lid -> do
    atom slots "rax" f
    atom slots "rdi" g
    t <- gets (\st -> templateIdx (gsLayoutIdx st) lid)
    li "rsi" t
    ins "call _keel_par"
  RParMap f xs eIn eOut -> do
    atom slots "rax" f
    atom slots "rdi" xs
    let eInCode = elemKind eIn + case eIn of ENarrow True -> 4; EByte True -> 4; _ -> 0
    li "rsi" (eInCode .|. (elemKind eOut `shiftL` 4))
    ins "call _keel_par_map"
  RThreadSpawn f _ -> atom slots "rax" f >> ins "call _keel_spawn"
  RThreadJoin h -> atom slots "rax" h >> ins "call _keel_join"
  RChanNew lid -> gets (\st -> templateIdx (gsLayoutIdx st) lid) >>= li "rax" >> ins "call _keel_chan_new"
  RChanSend tx v ptr -> do
    atom slots "rax" tx
    atom slots "rdi" v
    li "rsi" (if ptr then 1 else 0)
    ins "call _keel_chan_send"
  RChanClose tx -> atom slots "rax" tx >> ins "call _keel_chan_close"
  RChanRecv rx noneLid someLid pairLid -> do
    atom slots "rax" rx
    gets (\st -> templateIdx (gsLayoutIdx st) noneLid) >>= li "rdi"
    gets (\st -> templateIdx (gsLayoutIdx st) someLid) >>= li "rsi"
    gets (\st -> templateIdx (gsLayoutIdx st) pairLid) >>= li "r8"
    ins "call _keel_chan_recv"
  RArray ALength _ [a] -> atom slots "r11" a >> ins ("mov rax, " ++ mem "r11" 0)
  RArray AGet e [a, i] -> do
    atom slots "r11" a
    atom slots "r10" i
    ins ("cmp r10, " ++ mem "r11" 0)
    ins "jae _keel_panic_bounds" -- unsigned: a negative index is out of bounds too
    element e
  RIndex a i e -> atom slots "r11" a >> atom slots "r10" i >> element e
  RArray op e as -> do
    forM_ (zip [0 ..] as) $ \(r, a) -> atom slots (argReg r) a
    case op of
      AEmpty -> ins "xor eax, eax" >> li "rdi" (elemKind e) >> ins "call _keel_array_alloc"
      ANew -> li "rsi" (elemKind e) >> ins "call _keel_array_new"
      ASet -> ins "call _keel_array_set"
      ACompare -> ins "call _keel_bytes_compare"
      -- A unique array with room: store and count, without calling the runtime.
      APush -> do
        lSlow <- newLabel
        lDone <- newLabel
        ins "mov rcx, qword ptr [rax]"
        ins "cmp rcx, qword ptr [rax + 8]"
        ins ("jae " ++ lSlow)
        ins "mov edx, dword ptr [rax - 8]"
        ins ("shr edx, " ++ show countShift)
        ins "cmp edx, 1"
        ins ("jne " ++ lSlow)
        ins $ case e of
          ENarrow _ -> "mov dword ptr [rax + rcx*4 + 16], edi"
          EByte _ -> "mov byte ptr [rax + rcx + 16], dil"
          _ -> "mov qword ptr [rax + rcx*8 + 16], rdi"
        ins "inc rcx"
        ins "mov qword ptr [rax], rcx"
        ins ("jmp " ++ lDone)
        line (lSlow ++ ":")
        ins "call _keel_array_push"
        line (lDone ++ ":")
      _ -> ins "call _keel_array_pop"
  where
    storeAll :: Int -> [String] -> G ()
    storeAll from vs = forM_ (zip [from ..] vs) $ \(j, v) -> do
      load' slots "r9" v
      ins ("mov " ++ mem "rax" (8 * j) ++ ", r9")
    -- A packed layout's pointers go in 4-byte slots after its words, relative to the block.
    fields :: Integer -> Maybe Atom -> [Atom] -> G ()
    fields lid h as = do
      bm <- gets (\st -> maybe 0 (\(_, _, m) -> m) (keyOfIdx (gsLayoutIdx st) lid))
      let nw = fromMaybe (length as) (packedFrom bm (length as))
      forM_ h $ \a -> atom slots "r9" a >> ins ("mov " ++ mem32 "rax" (-4) ++ ", r9d")
      forM_ (zip [0 ..] as) $ \(j, a) -> do
        atom slots "r9" a
        if j < nw
          then ins ("mov " ++ mem "rax" (8 * j) ++ ", r9")
          else do
            ins "sub r9, rax"
            ins "sar r9, 3"
            ins ("mov " ++ mem32 "rax" (4 * (nw + j)) ++ ", r9d")

-- | The instruction that loads a 32-bit field into a 64-bit register, sign- or zero-extended:
-- followed by its memory operand.
narrowLoad :: Bool -> String -> String
narrowLoad sgn r = if sgn then "movsxd " ++ r ++ ", " else "mov " ++ w32 r ++ ", "

-- | The same for a byte.
byteLoad :: Bool -> String -> String
byteLoad sgn r = if sgn then "movsx " ++ r ++ ", " else "movzx " ++ w32 r ++ ", "

-- | Load element r10 of array r11 into rax.
element :: Elem -> G ()
element e = case e of
  ENarrow sgn -> ins (narrowLoad sgn "rax" ++ "dword ptr [r11 + r10*4 + 16]")
  EByte sgn -> ins (byteLoad sgn "rax" ++ "byte ptr [r11 + r10 + 16]")
  _ -> ins "mov rax, qword ptr [r11 + r10*8 + 16]"

-- | Checked division (r11 / r10 into rax), as in "Keel.AArch64". x86 traps on min / -1 even for
-- the remainder, so a divisor of -1 is handled without dividing.
divide :: IntTy -> ArithOp -> G ()
divide it@(IntTy sgn n) aop = do
  lDone <- newLabel
  ins "test r10, r10"
  ins "jz _keel_panic_div"
  when sgn $ do
    lDivide <- newLabel
    ins "cmp r10, -1"
    ins ("jne " ++ lDivide)
    case aop of
      Div -> do
        li "r9" (fst (intRange it))
        ins "cmp r11, r9"
        ins "je _keel_panic_overflow"
        ins "mov rax, r11"
        ins "neg rax"
      _ -> ins "xor eax, eax"
    ins ("jmp " ++ lDone)
    line (lDivide ++ ":")
  ins "mov rax, r11"
  if sgn then ins "cqo" >> ins "idiv r10" else ins "xor edx, edx" >> ins "div r10"
  when (aop /= Div) $ ins "mov rax, rdx"
  line (lDone ++ ":")
  when (sgn && n < 64 && aop == Div) $ do
    li "r9" (snd (intRange it))
    ins "cmp rax, r9"
    ins "jg _keel_panic_overflow"

-- | xmm0 truncated to an integer type in rax: saturating, NaN giving 0, as on AArch64.
-- cvttsd2si gives 0x8000… for NaN and out of range, so that value is checked.
floatToInt :: IntTy -> G ()
floatToInt it@(IntTy sgn n) = do
  lDone <- newLabel
  if not sgn && n == 64
    then do
      -- From 2^63 up: subtract 2^63, convert, set the top bit back (all ones past 2^64).
      lSmall <- newLabel
      li "r9" 0x43e0000000000000
      ins "movq xmm1, r9"
      ins "ucomisd xmm0, xmm1"
      ins ("jb " ++ lSmall) -- NaN too
      ins "subsd xmm0, xmm1"
      ins "cvttsd2si rax, xmm0"
      li "r9" (2 ^ (63 :: Int))
      ins "cmp rax, r9"
      ins "mov r10, -1"
      ins "cmove rax, r10"
      ins "or rax, r9"
      ins ("jmp " ++ lDone)
      line (lSmall ++ ":")
      signed64
      ins "xor r9d, r9d"
      ins "test rax, rax"
      ins "cmovs rax, r9"
    else do
      signed64
      when (n < 64) $ do
        let (lo, hi) = intRange it
        li "r9" hi
        ins "cmp rax, r9"
        ins "cmovg rax, r9"
        li "r9" lo
        ins "cmp rax, r9"
        ins "cmovl rax, r9"
  line (lDone ++ ":")
  where
    signed64 = do
      lOk <- newLabel
      lNaN <- newLabel
      ins "cvttsd2si rax, xmm0"
      li "r9" (2 ^ (63 :: Int))
      ins "cmp rax, r9"
      ins ("jne " ++ lOk)
      ins "ucomisd xmm0, xmm0"
      ins ("jp " ++ lNaN)
      ins "xorpd xmm1, xmm1"
      ins "ucomisd xmm0, xmm1"
      ins ("jbe " ++ lOk) -- negative: 0x8000… is the minimum
      li "rax" (2 ^ (63 :: Int) - 1)
      ins ("jmp " ++ lOk)
      line (lNaN ++ ":")
      ins "xor eax, eax"
      line (lOk ++ ":")

-- | Re-extend rax to the canonical form of an integer type.
canonical :: IntTy -> G ()
canonical (IntTy sgn n)
  | n == 64 = pure ()
  | sgn = ins (case n of 8 -> "movsx rax, al"; 16 -> "movsx rax, ax"; _ -> "movsxd rax, eax")
  | otherwise = ins (case n of 8 -> "movzx eax, al"; 16 -> "movzx eax, ax"; _ -> "mov eax, eax")

-- | Arithmetic with r11, r10 as operands and the result in rax (spec §2.5).
arith :: IntTy -> Overflow -> ArithOp -> G ()
arith it@(IntTy sgn n) ov aop
  | ov == Wrap = plain >> when narrow (canonical it)
  | otherwise = do
      lOvf <- if ov == Checked then pure "_keel_panic_overflow" else newLabel
      detect lOvf
      case ov of
        Saturate -> do
          lDone <- newLabel
          ins ("jmp " ++ lDone)
          line (lOvf ++ ":")
          saturate
          line (lDone ++ ":")
        Optional -> do
          lDone <- newLabel
          (none, some) <- gets (\st -> optionLayouts (gsLayouts st) it)
          ins "mov r8, rax" -- the allocator leaves r8 and r9 alone
          if n <= 32
            then alloc 0 some >> ins ("mov " ++ mem32 "rax" (-4) ++ ", r8d")
            else alloc 1 some >> ins ("mov " ++ mem "rax" 0 ++ ", r8")
          ins ("jmp " ++ lDone)
          line (lOvf ++ ":")
          atom (Slots M.empty [] Nothing Nothing M.empty []) "rax" (ANullary none)
          line (lDone ++ ":")
        _ -> pure ()
  where
    narrow = n < 64
    (lo, hi) = intRange it
    plain = do
      ins "mov rax, r11"
      ins ((case aop of Add -> "add"; Sub -> "sub"; _ -> "imul") ++ " rax, r10")
    detect lOvf
      | narrow && sgn = do
          plain -- exact: narrow operands can't overflow 64 bits
          li "r9" lo
          ins "cmp rax, r9"
          ins ("jl " ++ lOvf)
          li "r9" hi
          ins "cmp rax, r9"
          ins ("jg " ++ lOvf)
      | narrow = do
          plain
          li "r9" hi
          ins "cmp rax, r9"
          ins ("ja " ++ lOvf)
      | sgn = plain >> ins ("jo " ++ lOvf)
      | aop == Mul = ins "mov rax, r11" >> ins "mul r10" >> ins ("jc " ++ lOvf)
      | otherwise = plain >> ins ("jc " ++ lOvf)
    saturate
      | narrow && sgn = do
          lLow <- newLabel
          lEnd <- newLabel
          li "r9" lo
          ins "cmp rax, r9"
          ins ("jl " ++ lLow)
          li "rax" hi
          ins ("jmp " ++ lEnd)
          line (lLow ++ ":")
          ins "mov rax, r9"
          line (lEnd ++ ":")
      | not sgn = if aop == Sub then ins "xor eax, eax" else li "rax" hi
      | otherwise = do
          -- The direction: the sign of the first operand (of the product, for a product).
          lEnd <- newLabel
          ins "mov rcx, r11"
          when (aop == Mul) $ ins "xor rcx, r10"
          li "rax" hi
          ins "test rcx, rcx"
          ins ("jns " ++ lEnd)
          li "rax" lo
          line (lEnd ++ ":")

-- | Bitwise operations with r11, r10 as operands and the result in rax, matching the
-- evaluator: a shift by a negative amount is a shift by 0, and by 64 or more shifts everything
-- out.
bitwise :: IntTy -> BitOp -> G ()
bitwise it@(IntTy sgn n) bop = case bop of
  And -> ins "mov rax, r11" >> ins "and rax, r10"
  Or -> ins "mov rax, r11" >> ins "or rax, r10"
  Xor -> ins "mov rax, r11" >> ins "xor rax, r10"
  Shl -> shift "shl" >> when (n < 64) (canonical it)
  Shr -> shift (if sgn then "sar" else "shr")
  where
    shift instr = do
      lPos <- newLabel
      lBig <- newLabel
      lDone <- newLabel
      ins "mov rcx, r10"
      when sgn $ do
        ins "test rcx, rcx"
        ins ("jns " ++ lPos)
        ins "xor ecx, ecx"
      line (lPos ++ ":")
      ins "cmp rcx, 63"
      ins ("ja " ++ lBig)
      ins "mov rax, r11"
      ins (instr ++ " rax, cl")
      ins ("jmp " ++ lDone)
      line (lBig ++ ":")
      if instr == "sar" then ins "mov rax, r11" >> ins "sar rax, 63" else ins "xor eax, eax"
      line (lDone ++ ":")

-- Results ---------------------------------------------------------------------------------

-- | A printer: value in rax (borrowed), prints it in the reference evaluator's format.
emitPrinter :: [Decl] -> M.Map String (Ty, String) -> String -> Ty -> G ()
emitPrinter decls printers lbl t = do
  let enums = enumsOf decls
      rep = enumTy enums
  line "\t.p2align 4"
  line (lbl ++ ":\t\t\t# print " ++ prettyTy t)
  ins "push rbp"
  ins "mov rbp, rsp"
  ins "sub rsp, 16"
  ins ("mov " ++ mem "rsp" 0 ++ ", rax") -- the value; [rsp + 8] an array's index
  case t of
    TInt (IntTy sgn _) -> ins (if sgn then "call _keel_print_i64" else "call _keel_print_u64")
    TFloat -> ins "call _keel_print_x64" -- its IEEE bits, as the evaluator shows it
    TBool -> do
      lFalse <- newLabel
      lDone <- newLabel
      ins "test rax, rax"
      ins ("jz " ++ lFalse)
      printStr "true"
      ins ("jmp " ++ lDone)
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
        ins ("mov r11, " ++ mem "rsp" 0)
        ins ("cmp r11, " ++ show (conNumbers decls M.! c))
        ins ("jne " ++ lNext)
        printStr c
        ins ("jmp " ++ lDone)
        line (lNext ++ ":")
      line (lDone ++ ":")
    TData d tys | Just (ps, cs) <- dataOf decls d -> do
      let inst = substTy (M.fromList (zip ps tys)) M.empty
      layouts <- gets gsLayouts
      lIdx <- gets gsLayoutIdx
      -- As in "Keel.AArch64": constructors never built at this type have no block to print.
      let built = [(c, fts, lid, h, ws) | (c, fs) <- cs, let fts = map inst fs, let (key, h, ws) = dataLayoutKey 64 (conNumbers decls M.! c) (map rep fts), Just lid <- [M.lookup key layouts]]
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
            let toNil = ins ("mov r11, " ++ mem "rsp" 0) >> ins ("mov r11d, " ++ mem32 "r11" (-8)) >> ins ("and r11d, " ++ show layoutMask) >> ins ("cmp r11d, " ++ show lid) >> ins ("jne " ++ lNil)
                item k = load (place l k (fts !! k))
            toNil
            line (lItem ++ ":")
            item 0 >> callPrinter (head fts)
            item 1 >> ins ("mov " ++ mem "rsp" 0 ++ ", rax")
            toNil
            printStr ", "
            ins ("jmp " ++ lItem)
            line (lNil ++ ":")
          printStr "]"
        else do
          lDone <- newLabel
          labels <- mapM (const newLabel) built
          ins ("mov r11, " ++ mem "rsp" 0)
          ins ("mov r11d, " ++ mem32 "r11" (-8))
          ins ("and r11d, " ++ show layoutMask)
          forM_ (zip built labels) $ \((_, _, lid, _, _), l) -> do
            ins ("cmp r11d, " ++ show lid)
            ins ("je " ++ l)
          ins ("jmp " ++ lDone)
          forM_ (zip built labels) $ \((c, fts, lid, h, ws), l) -> do
            line (l ++ ":")
            printStr c
            unless (null fts) $ do
              printStr "("
              forM_ (zip [0 :: Int ..] fts) $ \(i, ft) -> do
                when (i > 0) $ printStr ", "
                field (place (lid, h, ws) i ft) ft
              printStr ")"
            ins ("jmp " ++ lDone)
          line (lDone ++ ":")
    TData "Array" [a] -> do
      lLoop <- newLabel
      lFirst <- newLabel
      lDone <- newLabel
      printStr "["
      ins ("mov " ++ mem "rsp" 8 ++ ", 0")
      line (lLoop ++ ":")
      ins ("mov r11, " ++ mem "rsp" 0)
      ins ("mov r10, " ++ mem "rsp" 8)
      ins ("cmp r10, " ++ mem "r11" 0)
      ins ("jae " ++ lDone)
      ins "test r10, r10"
      ins ("jz " ++ lFirst)
      printStr ", "
      line (lFirst ++ ":")
      ins ("mov r11, " ++ mem "rsp" 0)
      ins ("mov r10, " ++ mem "rsp" 8)
      element (elemOf (rep a))
      maybe (printStr "...") (\(_, l) -> ins ("call " ++ l)) (M.lookup (prettyTy a) printers)
      ins ("inc " ++ mem "rsp" 8)
      ins ("jmp " ++ lLoop)
      line (lDone ++ ":")
      printStr "]"
    TData _ _ -> printStr "<codata>"
    _ -> printStr "<closure>"
  ins "mov rsp, rbp"
  ins "pop rbp"
  ins "ret"
  where
    -- Print word i of the block (-1: the value itself; with True, packed pointer slot i), or
    -- its header field (Left: whether signed), with its type's printer.
    field :: Either Bool (Int, Bool) -> Ty -> G ()
    field place ft = load place >> callPrinter ft
    load place = do
      ins ("mov rax, " ++ mem "rsp" 0)
      case place of
        Left sgn -> ins (narrowLoad sgn "rax" ++ mem32 "rax" (-4))
        Right (i, True) -> ins ("movsxd r10, " ++ mem32 "rax" (4 * i)) >> ins "lea rax, [rax + r10*8]"
        Right (i, _) -> when (i >= 0) $ ins ("mov rax, " ++ mem "rax" (8 * i))
    callPrinter ft =
      case M.lookup (prettyTy ft) printers of
        Just (_, l) -> ins ("call " ++ l)
        Nothing -> printStr "..."

-- | C's main: reserve the heap, run the Keel main, print its result as a last line, drop it,
-- and with KEEL_STATS set report the allocator counters on stderr.
emitEntry :: S.Set String -> M.Map String (Ty, String) -> Ty -> G ()
emitEntry enums printers t = do
  par <- gets gsPar
  line "\t.globl main"
  line "\t.p2align 4"
  line "main:"
  ins "push rbp"
  ins "mov rbp, rsp"
  ins "sub rsp, 64"
  when par $ ins ("mov " ++ mem "rsp" 56 ++ ", r15")
  -- mmap(1 GB, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE |
  -- MAP_FIXED_NOREPLACE, -1, 0); a kernel without MAP_FIXED_NOREPLACE takes it as a hint.
  ins "mov edi, 0x40000000"
  li "rsi" heapReserve
  ins "mov edx, 3"
  ins "mov ecx, 0x104022"
  ins "mov r8, -1"
  ins "xor r9d, r9d"
  ins "call mmap"
  ins "cmp rax, 0x40000000"
  ins "jne _keel_panic_oom"
  if par
    then do
      ins "mov qword ptr [rip + _keel_global_heap_ptr], rax"
      li "r11" heapReserve
      ins "add rax, r11"
      ins "mov qword ptr [rip + _keel_global_heap_end], rax"
      address "r15" "_keel_main_ctx"
      ins "call _keel_pool_init"
    else do
      ins "mov qword ptr [rip + _keel_heap_ptr], rax"
      li "r11" heapReserve
      ins "add rax, r11"
      ins "mov qword ptr [rip + _keel_heap_ptr + 8], rax"
  ins "xor eax, eax"
  ins "call _kf_main"
  ins ("mov " ++ mem "rsp" 48 ++ ", rax")
  printStr "result: "
  ins ("mov rax, " ++ mem "rsp" 48)
  forM_ (M.lookup (prettyTy t) printers) $ \(_, l) -> ins ("call " ++ l)
  printStr "\n"
  when (isPtr (enumTy enums t)) $ ins ("mov rax, " ++ mem "rsp" 48) >> ins "call _keel_drop"
  when par $ ins "call _keel_pool_shutdown"
  lNoStats <- newLabel
  name <- str "KEEL_STATS"
  address "rdi" name
  ins "call getenv"
  ins "test rax, rax"
  ins ("jz " ++ lNoStats)
  -- dprintf(2, fmt, allocs, recycled, in-place, freed, live): live is the 7th argument, on the stack
  ins "mov rdx, qword ptr [rip + _keel_stats]"
  ins "mov rcx, qword ptr [rip + _keel_stats + 8]"
  ins "mov r8, qword ptr [rip + _keel_stats + 16]"
  ins "mov r9, qword ptr [rip + _keel_stats + 24]"
  ins "mov rax, rdx"
  ins "add rax, rcx"
  ins "add rax, r8"
  ins "sub rax, r9"
  ins ("mov " ++ mem "rsp" 0 ++ ", rax")
  ins "mov edi, 2"
  fmt <- str "keel-stats: allocs=%lld recycled=%lld inplace=%lld freed=%lld live=%lld\n"
  address "rsi" fmt
  ins "xor eax, eax"
  ins "call dprintf"
  line (lNoStats ++ ":")
  when par $ ins ("mov r15, " ++ mem "rsp" 56)
  ins "xor eax, eax"
  ins "mov rsp, rbp"
  ins "pop rbp"
  ins "ret"

-- Runtime ---------------------------------------------------------------------------------

-- | The runtime, as in "Keel.AArch64" (spec/memory.md). Its routines take rax, rdi, rsi (Keel's
-- convention) and keep the stack 16-byte aligned at their calls.
-- | The portable assembler ("Keel.Asm") for the shared runtime: A = rax, rdi, rsi; T = rcx,
-- rdx, r10, r11 (what the allocator may clobber), then r8, r9.
asmX86 :: Bool -> K.Asm G
asmX86 par =
  K.Asm
    { K.wordBytes = 8
    , K.usesPar = par
    , K.mov = \d o -> case o of
        K.R s -> ins ("mov " ++ q d ++ ", " ++ q s)
        K.I n -> li (q d) n
    , K.op = \o d a b -> do
        when (d /= a) $ do
          when (b == K.R d) $ error ("asmX86: " ++ show o ++ " into its second operand")
          ins ("mov " ++ q d ++ ", " ++ q a)
        case (o, b) of
          (_, K.I n) -> ins (opName o ++ " " ++ q d ++ ", " ++ show n)
          (_, K.R r) | o `notElem` [K.Shl, K.Shr, K.Sar] -> ins (opName o ++ " " ++ q d ++ ", " ++ q r)
          (_, K.R (K.T 0)) -> ins (opName o ++ " " ++ q d ++ ", cl")
          _ -> error "asmX86: a shift by a register other than T 0 (rcx)"
    , K.load = \w d b off -> case w of
        K.Byte -> ins ("movzx " ++ w32 (q d) ++ ", byte ptr [" ++ q b ++ disp off ++ "]")
        K.Half32 False -> ins ("mov " ++ w32 (q d) ++ ", " ++ mem32 (q b) off)
        K.Half32 True -> ins ("movsxd " ++ q d ++ ", " ++ mem32 (q b) off)
        K.Word -> ins ("mov " ++ q d ++ ", " ++ mem (q b) off)
    , K.store = \w v b off -> case w of
        K.Byte -> ins ("mov byte ptr [" ++ q b ++ disp off ++ "], " ++ low8 (q v))
        K.Half32 _ -> ins ("mov " ++ mem32 (q b) off ++ ", " ++ w32 (q v))
        K.Word -> ins ("mov " ++ mem (q b) off ++ ", " ++ q v)
    , K.loadIx = \d b i k -> ins ("mov " ++ q d ++ ", qword ptr [" ++ q b ++ " + " ++ q i ++ "*" ++ show (2 ^ k :: Int) ++ "]")
    , K.storeIx = \v b i k _ -> ins ("mov qword ptr [" ++ q b ++ " + " ++ q i ++ "*" ++ show (2 ^ k :: Int) ++ "], " ++ q v)
    , K.addScaled = \d a b k -> ins ("lea " ++ q d ++ ", [" ++ q a ++ " + " ++ q b ++ "*" ++ show (2 ^ k :: Int) ++ "]")
    , K.branch = \c r o l -> case (c, o) of
        (_, K.I 0) | c `elem` [K.Eq, K.Ne, K.Lts, K.Ges] -> do
          ins ("test " ++ q r ++ ", " ++ q r)
          ins (jcc (if c == K.Lts then "js" else if c == K.Ges then "jns" else cond c) ++ " " ++ l)
        _ -> do
          ins ("cmp " ++ q r ++ ", " ++ either id show (opnd o))
          ins (jcc (cond c) ++ " " ++ l)
    , K.branchBit = \set n r _ l -> ins ("bt " ++ q r ++ ", " ++ show n) >> ins ((if set then "jc " else "jnc ") ++ l)
    , K.lowBit = \d s _ -> ins ("bsf " ++ q d ++ ", " ++ q s)
    , K.jump = \l -> ins ("jmp " ++ l)
    , K.call = \l -> ins ("call " ++ l)
    , K.callReg = \r -> ins ("call " ++ q r)
    , K.ret = ins "ret"
    , K.addr = address . q
    , K.loadSym = \d sym -> ins ("mov " ++ q d ++ ", qword ptr [rip + " ++ sym ++ "]")
    , K.rtAddr = \f d ->
        if par
          then case rtOff f of
            0 -> ins ("mov " ++ q d ++ ", r15")
            off -> ins ("lea " ++ q d ++ ", [r15 + " ++ show off ++ "]")
          else address (q d) (rtSym f)
    , K.rtLoad = \f d ->
        if par
          then ins ("mov " ++ q d ++ ", " ++ mem "r15" (rtOff f))
          else ins ("mov " ++ q d ++ ", qword ptr [rip + " ++ rtSym f ++ "]")
    , K.rtStore = \f v _ ->
        if par
          then ins ("mov " ++ mem "r15" (rtOff f) ++ ", " ++ q v)
          else ins ("mov qword ptr [rip + " ++ rtSym f ++ "], " ++ q v)
    , K.atomicAdd32 = \d base delta _ _ -> do
        case delta of
          K.I n -> ins ("mov " ++ w32 (q d) ++ ", " ++ show n)
          K.R r -> unless (d == r) $ ins ("mov " ++ w32 (q d) ++ ", " ++ w32 (q r))
        ins ("lock xadd " ++ mem32 (q base) (-8) ++ ", " ++ w32 (q d))
    , K.atomicOr32 = \base imm _ _ ->
        ins ("lock or " ++ mem32 (q base) (-8) ++ ", " ++ show imm)
    , K.atomicAdd64 = \d base delta _ _ -> do
        unless (d == delta) $ ins ("mov " ++ q d ++ ", " ++ q delta)
        ins ("lock xadd " ++ mem (q base) 0 ++ ", " ++ q d)
    , K.stat = \off _ _ ->
        ins (if par then "inc " ++ mem "r15" (48 + off) else "inc qword ptr [rip + _keel_stats" ++ disp off ++ "]")
    , -- On entry rsp is 8 past a 16-byte boundary (the return address): keep calls aligned.
      K.frame = \n -> ins ("sub rsp, " ++ show (frameSize n))
    , K.unframe = \n -> ins ("add rsp, " ++ show (frameSize n))
    , K.slot = (8 *)
    , K.fn = \l -> line "\t.p2align 4" >> line (l ++ ":")
    , K.label = \l -> line (l ++ ":")
    , K.local = (".L_" ++)
    , K.newLabel = newLabel
    }
  where
    q r = case r of
      K.A i -> ["rax", "rdi", "rsi"] !! i
      K.T i -> ["rcx", "rdx", "r10", "r11", "r8", "r9"] !! i
      K.Sp -> "rsp"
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
      K.RtHeapEnd -> "_keel_heap_ptr + 8"
      K.RtArenaBase -> "_keel_arena_base"
      K.RtArenaTop -> "_keel_arena_top"
      K.RtFl -> "_keel_fl"
      K.RtStats -> "_keel_stats"
      K.RtFreelists -> "_keel_freelists"
    low8 r = case r of
      'r' : n@(d : _) | d `elem` ['0' .. '9'] -> 'r' : n ++ "b"
      ['r', a, 'x'] -> [a, 'l']
      ['r', a, b] -> [a, b, 'l']
      _ -> error ("asmX86: no byte register for " ++ r)
    opnd o = case o of
      K.R r -> Left (q r)
      K.I n -> Right n
    jcc j = if take 1 j == "j" then j else 'j' : j
    cond c = case c of
      K.Eq -> "e"
      K.Ne -> "ne"
      K.Ltu -> "b"
      K.Geu -> "ae"
      K.Gtu -> "a"
      K.Leu -> "be"
      K.Lts -> "l"
      K.Ges -> "ge"
    opName o = case o of
      K.Add -> "add"
      K.Sub -> "sub"
      K.And -> "and"
      K.Or -> "or"
      K.Xor -> "xor"
      K.Shl -> "shl"
      K.Shr -> "shr"
      K.Sar -> "sar"
    frameSize n = 8 * (if even n then n + 1 else n)

parX86 :: ParAsm G
parX86 =
  ParAsm
    { cCall = \name args -> do
        unless (null args) $ do
          ins "sub rsp, 32"
          -- Store register args first so immediates using rax never clobber A 0.
          forM_ (zip [0 :: Int ..] args) $ \(i, o) -> case o of
            K.R r -> ins ("mov " ++ mem "rsp" (8 * i) ++ ", " ++ q r)
            _ -> pure ()
          forM_ (zip [0 :: Int ..] args) $ \(i, o) -> case o of
            K.I n -> li "rax" n >> ins ("mov " ++ mem "rsp" (8 * i) ++ ", rax")
            _ -> pure ()
          forM_ (zip ["rdi", "rsi", "rdx", "rcx"] [0 .. length args - 1]) $ \(reg, i) ->
            ins ("mov " ++ reg ++ ", " ++ mem "rsp" (8 * i))
          ins "add rsp, 32"
        ins ("call " ++ name)
    , cStr = str
    , divU = \d a b -> do
        ins ("mov rax, " ++ q a)
        ins "xor edx, edx"
        ins ("div " ++ q b)
        ins ("mov " ++ q d ++ ", rax")
    }
  where
    q r = case r of
      K.A i -> ["rax", "rdi", "rsi"] !! i
      K.T i -> ["rcx", "rdx", "r10", "r11", "r8", "r9"] !! i
      K.Sp -> "rsp"

-- | The runtime; @used@: the built-in operations the program performs (no code for the rest).
emitRuntime :: S.Set Int -> G ()
emitRuntime used = do
  par <- gets gsPar
  let a = asmX86 par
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
    ins "push r15"
    ins "mov r15, rdi"
    ins "call _keel_worker_loop"
    ins "xor eax, eax"
    ins "pop r15"
    ins "ret"
    fn "_keel_spawn_entry"
    ins "push r15"
    ins "mov r15, rdi"
    ins "call _keel_spawn_body"
    ins "xor eax, eax"
    ins "pop r15"
    ins "ret"
    emitParRuntime a parX86

  -- _keel_perform: rax = operation number, rdi = argument (owned) → rax = result. Finds the
  -- innermost frame handling the operation and calls its clause with the frames outside it
  -- installed; unhandled operations go to the machine.
  fn "_keel_perform"
  ins "push rbx"
  ins "push r12"
  ins "push r13"
  ins (if par then "mov r12, qword ptr [r15 + 40]" else "mov r12, qword ptr [rip + _keel_handlers]") -- restored afterwards
  ins "mov rcx, r12"
  line ".L_perform_frame:"
  ins "test rcx, rcx"
  ins "jz .L_perform_machine"
  ins "mov rdx, qword ptr [rcx + 8]" -- clauses in this frame
  ins "lea rsi, [rcx + 16]"
  line ".L_perform_scan:"
  ins "test rdx, rdx"
  ins "jz .L_perform_next"
  ins "cmp qword ptr [rsi], rax"
  ins "je .L_perform_found"
  ins "add rsi, 16"
  ins "dec rdx"
  ins "jmp .L_perform_scan"
  line ".L_perform_next:"
  ins "mov rcx, qword ptr [rcx]"
  ins "jmp .L_perform_frame"
  line ".L_perform_found:"
  ins "mov rdx, qword ptr [rcx]"
  ins (if par then "mov qword ptr [r15 + 40], rdx" else "mov qword ptr [rip + _keel_handlers], rdx") -- the clause runs under the enclosing frames
  ins "mov rax, qword ptr [rsi + 8]"
  -- the call consumes the closure, but the frame keeps it: duplicate first
  ins "mov edx, dword ptr [rax - 8]"
  ins "test edx, edx"
  ins "js .L_perform_call"
  when par $ do
    ins "test edx, 0x40000000"
    ins "jnz .L_perform_mt"
  ins ("add edx, " ++ show countUnit)
  ins "mov dword ptr [rax - 8], edx"
  when par $ do
    ins "jmp .L_perform_call"
    line ".L_perform_mt:"
    ins "mov r11, rax"
    ins "call _keel_dup_mt"
  line ".L_perform_call:"
  ins "call qword ptr [rax]"
  ins (if par then "mov qword ptr [r15 + 40], r12" else "mov qword ptr [rip + _keel_handlers], r12")
  ins "jmp .L_perform_ret"
  -- The machine, through the C library: out, putc and putBytes print, getc reads stdin,
  -- files; MMIO and Hart need a freestanding target.
  line ".L_perform_machine:"
  forM_ [("putc", "putc"), ("putBytes", "putbytes"), ("getc", "getc"), ("openFile", "open"), ("createFile", "create"), ("appendFile", "append"), ("readByte", "read"), ("readAllBytes", "readAll"), ("closeFile", "close"), ("writeBytes", "write")] $ \(op, l) ->
    when (performs op) $ ins ("cmp rax, " ++ show (opNumber op)) >> ins ("je .L_perform_" ++ l)
  when (any performs netOpNames) $ do
    ins ("cmp rax, " ++ show (opNumber "tcpListen")) -- the Net operations, the last ones
    ins "jae .L_perform_net"
  ins "test rax, rax"
  ins "jnz _keel_panic_unhandled"
  ins "mov rsi, rdi"
  fmt <- str "%lld\n"
  address "rdi" fmt
  ins "xor eax, eax"
  ins "call printf"
  ins "xor eax, eax"
  ins "jmp .L_perform_ret"
  when (performs "putc") $ do
    line ".L_perform_putc:"
    ins "call putchar_unlocked"
    ins "xor eax, eax"
    ins "jmp .L_perform_ret"
  when (performs "putBytes") $ do
    -- putBytes: rdi = an Array u8 (owned). putchar each byte (rbx = the array, r12 = the
    -- index: the handlers aren't needed on this path), then drop it.
    line ".L_perform_putbytes:"
    ins "mov rbx, rdi"
    ins "xor r12d, r12d"
    line ".L_putbytes_loop:"
    ins "cmp r12, qword ptr [rbx]"
    ins "jae .L_putbytes_done"
    ins "movzx edi, byte ptr [rbx + r12 + 16]"
    ins "inc r12"
    ins "call putchar_unlocked"
    ins "jmp .L_putbytes_loop"
    line ".L_putbytes_done:"
    ins "mov rax, rbx"
    ins "call _keel_drop"
    ins "xor eax, eax"
    ins "jmp .L_perform_ret"
  when (performs "getc") $ do
    line ".L_perform_getc:"
    ins "call getchar_unlocked" -- a byte, or EOF (-1)
    ins "cdqe"
    ins "jmp .L_perform_ret"
  when (any performs ["openFile", "createFile", "appendFile"]) $ do
    -- openFile, createFile, appendFile: rdi = the path, an Array u8 (owned). Copy it to the stack
    -- with a NUL, fopen it to read, write (emptied) or append, and drop the array. The handle is
    -- the FILE pointer, or -1. r12 holds the mode until then (the handlers were not touched: r12
    -- is free here).
    forM_ [("open", "rb"), ("create", "wb"), ("append", "ab")] $ \(l, m) -> do
      line (".L_perform_" ++ l ++ ":")
      mode <- str m
      address "r12" mode
      ins "jmp .L_open_path"
    line ".L_open_path:"
    ins "mov rbx, rdi"
    ins "mov rcx, qword ptr [rdi]"
    ins "mov r13, rsp"
    ins "lea rdx, [rcx + 16]"
    ins "and rdx, -16"
    ins "sub rsp, rdx"
    ins "xor edx, edx"
    line ".L_open_copy:"
    ins "cmp rdx, rcx"
    ins "jae .L_open_copied"
    ins "movzx esi, byte ptr [rbx + rdx + 16]"
    ins "mov byte ptr [rsp + rdx], sil"
    ins "inc rdx"
    ins "jmp .L_open_copy"
    line ".L_open_copied:"
    ins "mov byte ptr [rsp + rcx], 0"
    ins "mov rdi, rsp"
    ins "mov rsi, r12"
    ins "call fopen"
    ins "mov rsp, r13"
    ins "test rax, rax"
    ins "jnz .L_open_ok"
    ins "mov rax, -1"
    line ".L_open_ok:"
    ins "mov r12, rax"
    ins "mov rax, rbx"
    ins "call _keel_drop"
    ins "mov rax, r12"
    ins "jmp .L_perform_ret"
  when (performs "readByte") $ do
    line ".L_perform_read:"
    ins "call getc_unlocked" -- a byte, or EOF (-1)
    ins "cdqe"
    ins "jmp .L_perform_ret"
  when (performs "readAllBytes") $ do
    line ".L_perform_readAll:"
    ins "mov rbx, rdi" -- fp
    ins "call ftell"
    ins "mov r12, rax" -- cur pos
    ins "mov rdi, rbx"
    ins "xor esi, esi"
    ins "mov edx, 2" -- SEEK_END
    ins "call fseek"
    ins "mov rdi, rbx"
    ins "call ftell"
    ins "sub rax, r12"
    ins "jge .L_readAll_pos"
    ins "xor eax, eax"
    line ".L_readAll_pos:"
    ins "mov r13, rax" -- remaining
    ins "mov rdi, rbx"
    ins "mov rsi, r12"
    ins "xor edx, edx" -- SEEK_SET
    ins "call fseek"
    ins "mov rax, r13"
    ins "mov rdi, 3" -- elemKind EByte
    ins "call _keel_array_alloc"
    ins "mov r12, rax" -- arr
    ins "test r13, r13"
    ins "jz .L_readAll_done"
    ins "lea rdi, [r12 + 16]"
    ins "mov esi, 1"
    ins "mov rdx, r13"
    ins "mov rcx, rbx"
    ins "call fread"
    ins "mov qword ptr [r12], rax"
    line ".L_readAll_done:"
    ins "mov rax, r12"
    ins "jmp .L_perform_ret"
  when (performs "closeFile") $ do
    line ".L_perform_close:"
    ins "call fclose"
    ins "xor eax, eax"
    ins "jmp .L_perform_ret"
  when (any performs ("writeBytes" : netOpNames)) netOps
  line ".L_perform_ret:"
  ins "pop r13"
  ins "pop r12"
  ins "pop rbx"
  ins "ret"

  -- Output through printf, so it shares stdout's buffer with the rest.
  printer "_keel_print_str" "%s" -- rax = NUL-terminated string
  printer "_keel_print_i64" "%lld"
  printer "_keel_print_u64" "%llu"
  printer "_keel_print_x64" "0x%llx"

  panic "_keel_panic_unhandled" "panic: unhandled operation (MMIO and Hart need a freestanding target)\n"
  panic "_keel_panic_div" "panic: division by zero\n"
  panic "_keel_panic_bounds" "panic: array index out of bounds\n"
  panic "_keel_panic_overflow" "panic: arithmetic overflow\n"
  panic "_keel_panic_oom" "panic: out of memory\n"
  panic "_keel_panic_rc" "panic: reference count error\n"
  where
    performs op = opNumber op `S.member` used
    -- The Net operations (Keel.Syntax builtinEffects): rax = operation, rdi = argument (owned,
    -- kept in rbx; rbx, r12 and r13 survive calls). Locals at rbp - 8 … - 72; a sockaddr_in at
    -- rbp - 32. A pair or array argument is dropped at the end (.L_net_drop, result in rax).
    netOps = do
      line ".L_perform_net:"
      ins "push rbp"
      ins "mov rbp, rsp"
      ins "sub rsp, 72"
      ins "mov rbx, rdi"
      forM_ (zip netOpNames ["listen", "port", "accept", "connect", "send", "recv", "close", "poll", "clock"]) $ \(op, l) ->
        ins ("cmp rax, " ++ show (opNumber op)) >> ins ("je .L_net_" ++ l)
      ins "jmp _keel_panic_unhandled"
      -- tcpListen (address, port) and tcpConnect (address, port): a TCP socket bound and
      -- listening (non-blocking, for accept), or connected; -1 if any step fails.
      forM_ [("listen", True), ("connect", False)] $ \(l, listening) -> do
        line (".L_net_" ++ l ++ ":")
        ins "mov edi, 13" -- SIGPIPE: a send to a closed peer returns -1 instead
        ins "mov esi, 1" -- SIG_IGN
        ins "call signal"
        ins "mov edi, 2" -- AF_INET
        ins "mov esi, 1" -- SOCK_STREAM
        ins "xor edx, edx"
        ins "call socket"
        ins "movsxd r12, eax"
        ins "test r12, r12"
        ins "js .L_net_fail"
        -- sockaddr_in: family AF_INET, port and address in network byte order
        ins "mov word ptr [rbp - 32], 2"
        ins "mov rax, qword ptr [rbx + 8]"
        ins "rol ax, 8"
        ins "mov word ptr [rbp - 30], ax"
        ins "mov rax, qword ptr [rbx]"
        ins "bswap eax"
        ins "mov dword ptr [rbp - 28], eax"
        ins "mov qword ptr [rbp - 24], 0"
        if listening
          then do
            ins "mov dword ptr [rbp - 40], 1"
            ins "mov edi, r12d"
            ins "mov esi, 1" -- SOL_SOCKET
            ins "mov edx, 2" -- SO_REUSEADDR
            ins "lea rcx, [rbp - 40]"
            ins "mov r8d, 4"
            ins "call setsockopt"
            ins "mov edi, r12d"
            ins "lea rsi, [rbp - 32]"
            ins "mov edx, 16"
            ins "call bind"
            ins "test eax, eax"
            ins "jnz .L_net_close_fail"
            ins "mov edi, r12d"
            ins "mov esi, 128"
            ins "call listen"
            ins "test eax, eax"
            ins "jnz .L_net_close_fail"
            ins "mov edi, r12d"
            ins "mov esi, 4" -- F_SETFL
            ins "mov edx, 0x800" -- O_NONBLOCK
            ins "xor eax, eax"
            ins "call fcntl"
          else do
            ins "mov edi, r12d"
            ins "lea rsi, [rbp - 32]"
            ins "mov edx, 16"
            ins "call connect"
            ins "test eax, eax"
            ins "jnz .L_net_close_fail"
        ins "mov rax, r12"
        ins "jmp .L_net_drop"
      line ".L_net_close_fail:"
      ins "mov edi, r12d"
      ins "call close"
      line ".L_net_fail:"
      ins "mov rax, -1"
      ins "jmp .L_net_drop"
      -- sockPort fd: the port getsockname reports, or -1.
      line ".L_net_port:"
      ins "mov dword ptr [rbp - 40], 16"
      ins "lea rsi, [rbp - 32]"
      ins "lea rdx, [rbp - 40]"
      ins "call getsockname"
      ins "test eax, eax"
      ins "mov rax, -1"
      ins "jnz .L_net_ret"
      ins "movzx eax, word ptr [rbp - 30]"
      ins "rol ax, 8"
      ins "movzx eax, ax"
      ins "jmp .L_net_ret"
      -- tcpAccept fd: a waiting connection, or -1.
      line ".L_net_accept:"
      ins "xor esi, esi"
      ins "xor edx, edx"
      ins "call accept"
      ins "cdqe"
      ins "jmp .L_net_ret"
      -- sockSend (fd, (bytes, from)): send from byte `from` on, without waiting (the socket is
      -- non-blocking meanwhile), 64 KiB at a time through a stack buffer; how many bytes the
      -- socket took, or -1 if it failed before taking any. r12 = fd, r13 = the array; locals:
      -- position -16, this chunk -24, taken -40.
      line ".L_net_send:"
      ins "mov r12, qword ptr [rbx]"
      ins "mov rax, qword ptr [rbx + 8]"
      ins "mov r13, qword ptr [rax]"
      ins "mov rax, qword ptr [rax + 8]"
      ins "mov qword ptr [rbp - 16], rax"
      ins "mov qword ptr [rbp - 40], 0"
      nonblocking True
      ins "sub rsp, 65536"
      line ".L_send_chunk:"
      ins "mov rcx, qword ptr [r13]"
      ins "sub rcx, qword ptr [rbp - 16]"
      ins "jle .L_send_done"
      ins "cmp rcx, 65536"
      ins "jbe .L_send_sized"
      ins "mov ecx, 65536"
      line ".L_send_sized:"
      ins "mov qword ptr [rbp - 24], rcx"
      ins "mov rax, qword ptr [rbp - 16]"
      ins "lea rsi, [r13 + rax + 16]"
      ins "xor edx, edx"
      line ".L_send_copy:"
      ins "cmp rdx, rcx"
      ins "jae .L_send_copied"
      ins "movzx eax, byte ptr [rsi + rdx]"
      ins "mov byte ptr [rsp + rdx], al"
      ins "inc rdx"
      ins "jmp .L_send_copy"
      line ".L_send_copied:"
      ins "mov edi, r12d"
      ins "mov rsi, rsp"
      ins "mov rdx, qword ptr [rbp - 24]"
      ins "mov ecx, 0x4000" -- MSG_NOSIGNAL
      ins "call send"
      ins "test rax, rax"
      ins "js .L_send_error"
      ins "add qword ptr [rbp - 40], rax"
      ins "add qword ptr [rbp - 16], rax"
      ins "cmp rax, qword ptr [rbp - 24]"
      ins "je .L_send_chunk" -- all of it: try the next chunk
      ins "jmp .L_send_done"
      line ".L_send_error:"
      ins "call __errno_location"
      ins "cmp dword ptr [rax], 11" -- EAGAIN: it takes nothing more now
      ins "je .L_send_done"
      ins "cmp qword ptr [rbp - 40], 0"
      ins "jne .L_send_done"
      ins "mov qword ptr [rbp - 40], -1"
      line ".L_send_done:"
      ins "lea rsp, [rbp - 72]" -- the buffer is done with
      nonblocking False
      ins "mov rax, qword ptr [rbp - 40]"
      ins "jmp .L_net_drop"
      -- sockRecv fd: up to 64 KiB into a stack buffer, then into a new Array u8 (empty at the
      -- end of the stream or on an error).
      line ".L_net_recv:"
      ins "sub rsp, 65536"
      ins "mov rsi, rsp"
      ins "mov edx, 65536"
      ins "xor ecx, ecx"
      ins "call recv"
      ins "test rax, rax"
      ins "jg .L_recv_got"
      ins "xor eax, eax"
      line ".L_recv_got:"
      ins "mov r13, rax"
      ins "mov edi, 3" -- bytes
      ins "call _keel_array_alloc"
      ins "mov qword ptr [rax], r13"
      ins "xor ecx, ecx"
      line ".L_recv_copy:"
      ins "cmp rcx, r13"
      ins "jae .L_net_ret"
      ins "movzx edx, byte ptr [rsp + rcx]"
      ins "mov byte ptr [rax + rcx + 16], dl"
      ins "inc rcx"
      ins "jmp .L_recv_copy"
      line ".L_net_close:"
      ins "call close"
      ins "xor eax, eax"
      ins "jmp .L_net_ret"
      -- pollWait (fds, timeout): poll(2) on each; the first one ready, as index · 4 +
      -- readable + 2 · writable, or -1 (timed out) or -2. r12 = the array, r13 = its length.
      line ".L_net_poll:"
      ins "mov r12, qword ptr [rbx]"
      ins "mov r13, qword ptr [r12]"
      ins "lea rcx, [r13*8 + 15]"
      ins "and rcx, -16"
      ins "sub rsp, rcx"
      ins "xor ecx, ecx"
      line ".L_poll_fill:"
      ins "cmp rcx, r13"
      ins "jae .L_poll_filled"
      ins "mov eax, dword ptr [r12 + rcx*4 + 16]" -- fd · 4 + 1 (read) + 2 (write)
      ins "mov edx, eax"
      ins "sar eax, 2"
      ins "mov dword ptr [rsp + rcx*8], eax" -- fd
      ins "mov r8d, edx"
      ins "and edx, 1" -- POLLIN
      ins "and r8d, 2"
      ins "lea edx, [rdx + r8*2]" -- POLLOUT; revents 0
      ins "mov dword ptr [rsp + rcx*8 + 4], edx"
      ins "inc rcx"
      ins "jmp .L_poll_fill"
      line ".L_poll_filled:"
      ins "mov rdi, rsp"
      ins "mov rsi, r13"
      ins "mov rdx, qword ptr [rbx + 8]"
      ins "call poll"
      ins "test eax, eax"
      ins "jz .L_net_fail" -- timed out
      ins "mov rax, -2" -- can't wait
      ins "js .L_net_drop"
      ins "xor ecx, ecx"
      line ".L_poll_scan:"
      ins "cmp rcx, r13"
      ins "jae .L_net_fail"
      ins "movzx edx, word ptr [rsp + rcx*8 + 6]"
      ins "test edx, edx"
      ins "jnz .L_poll_found"
      ins "inc rcx"
      ins "jmp .L_poll_scan"
      line ".L_poll_found:" -- index · 4 + readable (in, error, hangup, not open) + 2 · writable
      ins "xor eax, eax"
      ins "test edx, 0x39"
      ins "setnz al"
      ins "test edx, 4"
      ins "setnz r8b"
      ins "movzx r8d, r8b"
      ins "lea rax, [rax + r8*2]"
      ins "lea rax, [rax + rcx*4]"
      ins "jmp .L_net_drop"
      -- clockMs: CLOCK_MONOTONIC in milliseconds.
      line ".L_net_clock:"
      ins "mov edi, 1" -- CLOCK_MONOTONIC
      ins "lea rsi, [rbp - 32]"
      ins "call clock_gettime"
      ins "imul rcx, qword ptr [rbp - 32], 1000"
      ins "mov rax, qword ptr [rbp - 24]"
      ins "xor edx, edx"
      ins "mov r8d, 1000000"
      ins "div r8"
      ins "add rax, rcx"
      ins "jmp .L_net_ret"
      -- writeBytes (handle, bytes): fputc each byte; how many, or -1. rbx = the pair, r12 =
      -- the handle, r13 = the array; the index at rbp - 16.
      line ".L_perform_write:"
      ins "push rbp"
      ins "mov rbp, rsp"
      ins "sub rsp, 72"
      ins "mov rbx, rdi"
      ins "mov r12, qword ptr [rbx]"
      ins "mov r13, qword ptr [rbx + 8]"
      ins "mov qword ptr [rbp - 16], 0"
      line ".L_write_loop:"
      ins "mov rcx, qword ptr [rbp - 16]"
      ins "cmp rcx, qword ptr [r13]"
      ins "jae .L_write_done"
      ins "movzx edi, byte ptr [r13 + rcx + 16]"
      ins "mov rsi, r12"
      ins "call fputc"
      ins "cmp eax, -1" -- EOF: it failed
      ins "je .L_net_fail"
      ins "inc qword ptr [rbp - 16]"
      ins "jmp .L_write_loop"
      line ".L_write_done:"
      ins "mov rax, qword ptr [rbp - 16]"
      ins "jmp .L_net_drop"
      line ".L_net_drop:" -- the result in rax; drop the argument
      ins "mov r12, rax"
      ins "mov rax, rbx"
      ins "call _keel_drop"
      ins "mov rax, r12"
      line ".L_net_ret:"
      ins "mov rsp, rbp"
      ins "pop rbp"
      ins "jmp .L_perform_ret"
    -- fcntl(r12, F_SETFL, O_NONBLOCK or 0).
    nonblocking on = do
      ins "mov edi, r12d"
      ins "mov esi, 4"
      ins (if on then "mov edx, 0x800" else "xor edx, edx")
      ins "xor eax, eax"
      ins "call fcntl"
    fn lbl = line "\t.p2align 4" >> line (lbl ++ ":")
    printer lbl fmtText = do
      fn lbl
      ins "sub rsp, 8"
      ins "mov rsi, rax"
      l <- str fmtText
      address "rdi" l
      ins "xor eax, eax"
      ins "call printf"
      ins "add rsp, 8"
      ins "ret"
    panic lbl msg = do
      l <- str msg
      fn lbl
      ins "and rsp, -16"
      ins "mov edi, 2"
      address "rsi" l
      ins ("mov edx, " ++ show (length msg))
      ins "call write"
      ins "mov edi, 101"
      ins "call exit"
