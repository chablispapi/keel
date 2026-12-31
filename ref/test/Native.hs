{-# LANGUAGE LambdaCase #-}

-- | Native differential tests: each program is compiled to ARM64 assembly, linked with the
-- system @cc@ and run. Its output must match the reference evaluator: the same output text,
-- then the same result (@result: …@, printed like the evaluator) or a panic (exit 101).
-- Every run also reports its allocator counters (KEEL_STATS): a program that finishes must
-- end with no live heap blocks, so a missing drop (a leak) fails the test.
--
-- Programs: every accepted example of spec/core.md (test/Cases.hs), back-end tests below, and
-- the example files (examples/*.kl), which also have hand-written expected output.
--
-- When Homebrew's llvm, lld and qemu are installed, every program also runs on the RISC-V back
-- end, freestanding on QEMU's virt board, with the same checks; so does examples/firmware.
module Main (main) where

import Cases (Expect (..))
import Cases qualified
import Control.Concurrent (MVar, QSem, forkIO, newEmptyMVar, newMVar, newQSem, putMVar, signalQSem, takeMVar, waitQSem, withMVar)
import Control.Exception (SomeException, bracket_, evaluate, throwIO, try)
import Control.Monad (forM, unless, (<=<))
import Data.Char (isAlphaNum)
import Data.List (isInfixOf, isPrefixOf, isSuffixOf, sort, stripPrefix, tails)
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import GHC.Clock (getMonotonicTime)
import Keel.AArch64 (compileNative, compileNativeMonoWith, compileNativeWith, compileNativeWithReuse, emitProgram)
import Keel.Check (TypeError (..))
import Keel.Elab (elaborate)
import Keel.Eval (Machine (..), Outcome (..), evalProgramOn, runProgramAt, showValue)
import Keel.Fold qualified as F
import Keel.Infer (inferProgram)
import Keel.Lsp (Diag (..), definition, diagnose, hover, parseJson, renderJson)
import Keel.Modules (Tests (..), loadModules, loadTests)
import Keel.Lower qualified as L
import Keel.Parser (parseModule)
import Keel.Prelude (preludeSource)
import Keel.RiscV (Board (..), compileRiscVFor, compileRiscVMonoFor)
import Keel.Stack (Bound (..), stackBounds)
import Keel.X86 (compileX86Mono)
import Keel.Toolchain (RiscVTools, buildNativeAsm, buildRiscV, findRiscVTools, runQemu)
import Keel.Mono (compileFromMono, typecheck, typecheckWithInfo)
import Keel.Syntax
import Numeric (showFFloat)
import Sexp (sexpModule)
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, doesFileExist, getTemporaryDirectory, listDirectory, removePathForcibly)
import System.Environment (getEnvironment, lookupEnv)
import System.Exit (ExitCode (..), exitFailure)
import System.FilePath (replaceExtension, (</>))
import System.IO (readFile')
import System.IO.Unsafe (unsafePerformIO)
import System.Process (env, proc, readCreateProcessWithExitCode, readProcessWithExitCode)
import System.Timeout (timeout)

-- Running cases at the same time ----------------------------------------------------------

-- | At most this many pieces of local work run at once, whatever stage they belong to.
-- ponytail: fixed at 4 (as -N4 in the .cabal file); more would eat into the 30 s timeouts.
slots :: QSem
slots = unsafePerformIO (newQSem 4)
{-# NOINLINE slots #-}

-- | Do a piece of work in a slot, its result fully evaluated there (laziness would leave the
-- work to whoever prints it). Never nest these: the outer one would hold a slot while waiting.
slot :: Show a => IO a -> IO a
slot act = bracket_ (waitQSem slots) (signalQSem slots) $ do
  r <- act
  _ <- evaluate (length (show r))
  pure r

-- | Start a stage; the result waits for it, and rethrows its exception.
spawn :: IO a -> IO (IO a)
spawn act = do
  done <- newEmptyMVar
  _ <- forkIO (try @SomeException act >>= putMVar done)
  pure (takeMVar done >>= either throwIO pure)

together :: [IO a] -> IO [a]
together acts = mapM spawn acts >>= sequence

-- | forM with each element in a slot; results stay in order.
pooled :: Show b => [a] -> (a -> IO b) -> IO [b]
pooled xs f = together [slot (f x) | x <- xs]

-- | putStrLn for stages that run at the same time: whole lines.
say :: String -> IO ()
say s = withMVar sayLock (\_ -> putStrLn s)

sayLock :: MVar ()
sayLock = unsafePerformIO (newMVar ())
{-# NOINLINE sayLock #-}

-- | Build one of the self-hosted programs natively.
buildSelfhost :: FilePath -> FilePath -> IO (Either String ())
buildSelfhost src exe = slot $ do
  loaded <- loadModules src
  case loaded >>= either (Left . show) Right . inferProgram . fst >>= compileNative of
    Left e -> pure (Left e)
    Right asm -> buildNativeAsm False asm exe

tI :: Ty
tI = TInt i64

int :: Integer -> Term
int = IntLit i64

-- | An ordinary arrow: in Keel Core, Alloc is written out (the surface implies it).
fn :: Ty -> Ty -> Ty
fn a = TFun a (S.fromList [allocE, recurseE])

fnE :: [String] -> Ty -> Ty -> Ty
fnE es a = TFun a (S.fromList (allocE : recurseE : es))

add, sub, mul, lt, eq :: Term -> Term -> Term
add = Prim (Arith Checked Add)
sub = Prim (Arith Checked Sub)
mul = Prim (Arith Checked Mul)
lt = Prim Lt
eq = Prim Eq

out :: Term -> Term
out = Perform "out"

-- def fact : i64 →{Panic, Diverge} i64 = λn. if n < 1 then 1 else n * fact (n - 1)
factDef :: Decl
factDef =
  Def "fact" (fnE [panicE, divergeE] tI tI) $
    Lam "n" tI (If (lt (Var "n") (int 1)) (int 1) (mul (Var "n") (App (Var "fact") (sub (Var "n") (int 1)))))

-- def fib : i64 →{Panic, Diverge} i64
fibDef :: Decl
fibDef =
  Def "fib" (fnE [panicE, divergeE] tI tI) $
    Lam "k" tI (If (lt (Var "k") (int 2)) (Var "k") (add (App (Var "fib") (sub (Var "k") (int 1))) (App (Var "fib") (sub (Var "k") (int 2)))))

-- def twice : (i64 →{Panic} i64) → i64 →{Panic} i64 = λf. λx. f (f x)
twiceDef :: Decl
twiceDef =
  Def "twice" (fn (fnE [panicE] tI tI) (fnE [panicE] tI tI)) $
    Lam "f" (fnE [panicE] tI tI) (Lam "x" tI (App (Var "f") (App (Var "f") (Var "x"))))

-- Mutual recursion with wrapping subtraction (no Panic).
evenOdd :: [Decl]
evenOdd =
  [ Def "isEven" (fnE [divergeE] tI TBool) (Lam "a" tI (If (eq (Var "a") (int 0)) (BoolLit True) (App (Var "isOdd") (Prim (Arith Wrap Sub) (Var "a") (int 1)))))
  , Def "isOdd" (fnE [divergeE] tI TBool) (Lam "b" tI (If (eq (Var "b") (int 0)) (BoolLit False) (App (Var "isEven") (Prim (Arith Wrap Sub) (Var "b") (int 1)))))
  ]

-- Polymorphic definitions, specialized by monomorphization before code generation.
polyDefs :: [Decl]
polyDefs =
  [ Def "id" (TForall [("a", Lin)] [] (fn (TVar "a") (TVar "a"))) (Lam "x" (TVar "a") (Var "x"))
  , Def "twice2" (TForall [("b", Lin)] [] (fn (TVar "b") (TVar "b"))) $
      Lam "y" (TVar "b") (App (TyApp "id" [TVar "b"] []) (App (TyApp "id" [TVar "b"] []) (Var "y")))
  ]

-- def loop : i64 → i64 →{Panic, Diverge} i64, tail recursive with an accumulator
loopDef :: Decl
loopDef =
  Def "loop" (fn tI (fnE [panicE, divergeE] tI tI)) $
    Lam "i" tI $
      Lam "acc" tI (If (lt (Var "i") (int 1)) (Var "acc") (App (App (Var "loop") (sub (Var "i") (int 1))) (add (Var "acc") (Var "i"))))

u64Max :: Integer
u64Max = 18446744073709551615

sumToDef :: Decl
sumToDef =
  Def "sumTo" (fnE [panicE, divergeE] tI tI) $
    Lam "m" tI (If (lt (Var "m") (int 1)) (int 0) (add (Var "m") (App (Var "sumTo") (sub (Var "m") (int 1)))))

adderDef :: Decl
adderDef = Def "adder" (fn tI (fnE [panicE] tI tI)) (Lam "p" tI (Lam "q" tI (add (Var "p") (Var "q"))))

cases :: [(String, Program)]
cases =
  [ ( "integer widths and arithmetic"
    , Program [] $
        foldr1 Pair
          [ Let "x" (int 6) (mul (Var "x") (int 7))
          , add (int (-5000000000)) (int 1)
          , Prim (Arith Wrap Add) (int 9223372036854775807) (int 1)
          , Prim (Arith Wrap Add) (IntLit u64 u64Max) (IntLit u64 2)
          , Prim (Arith Saturate Sub) (IntLit u64 3) (IntLit u64 5)
          , Prim (Arith Saturate Mul) (IntLit u64 u64Max) (IntLit u64 2)
          , Prim Lt (IntLit u64 1) (IntLit u64 u64Max)
          , Prim (Arith Saturate Mul) (int (-4611686018427387904)) (int 3)
          , Prim (Arith Saturate Mul) (IntLit u32 4000000000) (IntLit u32 4000000000)
          , Prim (Arith Optional Add) (IntLit u16 65535) (IntLit u16 1)
          , Prim (Arith Wrap Sub) (IntLit i16 (-32768)) (IntLit i16 1)
          , Pair (divide (int (-7)) (int 2)) (remainder (int (-7)) (int 2))
          , Prim (Arith Checked Div) (IntLit u64 u64Max) (IntLit u64 10)
          , remainder (int (-9223372036854775808)) (int (-1))
          , Prim (Arith Checked Rem) (IntLit u8 250) (IntLit u8 7)
          ]
    )
  , ( "closures, higher-order and if"
    , Program [twiceDef, adderDef] $
        foldr1 Pair
          [ If (lt (int 3) (int 5)) (int 1) (int 2)
          , Let "addc" (Lam "a" tI (Lam "b" tI (add (Var "a") (Var "b")))) (Let "add5" (App (Var "addc") (int 5)) (App (Var "add5") (int 10)))
          , App (App (Var "twice") (Lam "n" tI (mul (Var "n") (int 3)))) (int 2)
          , Let "k" (LLam "n" tI (add (Var "n") (int 1))) (App (Var "k") (int 41))
          , Let "a" (int 1) . Let "b" (int 2) . Let "c" (int 3) $
              Let "g" (Lam "z" tI (add (add (add (mul (Var "a") (int 100)) (mul (Var "b") (int 10))) (Var "c")) (Var "z"))) (App (Var "g") (int 0))
          , App (App (Var "adder") (int 40)) (int 2)
          ]
    )
  , ("recursion: fact 20", Program [factDef] (App (Var "fact") (int 20)))
  , ("recursion: fib 20", Program [fibDef] (App (Var "fib") (int 20)))
  , ("out trace", Program [] (Seq (out (int 1)) (Seq (out (int 2)) (int 3))))
  , ("overflow panics after output", Program [factDef] (Seq (out (int 7)) (App (Var "fact") (int 21))))
  , ( "polymorphism through monomorphization"
    , Program polyDefs (If (App (TyApp "twice2" [TBool] []) (BoolLit True)) (App (TyApp "twice2" [tI] []) (int 1)) (int 0))
    )
  , ("Bool result", Program [] (eq (int 2) (int 2)))
  , ("mutual recursion", Program evenOdd (App (Var "isEven") (int 10)))
  , ("Unit result", Program [] (out (int 5)))
  , ("deep recursion", Program [sumToDef] (App (Var "sumTo") (int 10000)))
  , ("tail calls run in constant stack", Program [loopDef] (App (App (Var "loop") (int 300000)) (int 0)))
  , ("u64 checked add overflows", Program [] (Prim (Arith Checked Add) (IntLit u64 u64Max) (IntLit u64 1)))
  , ("i32 checked mul overflows", Program [] (Prim (Arith Checked Mul) (IntLit i32 65536) (IntLit i32 65536)))
  , ("memory is freed: heap recycling", Program heapChurnDecls (App (App (Var "churnLists") (int 200)) (int 0)))
  , ("division by zero panics", Program [] (Seq (out (int 3)) (divide (int 1) (int 0))))
  , ("i64 min / -1 panics", Program [] (divide (int (-9223372036854775808)) (int (-1))))
  , ("i8 min / -1 panics", Program [] (Prim (Arith Checked Div) (IntLit i8 (-128)) (IntLit i8 (-1))))
  ]

divide, remainder :: Term -> Term -> Term
divide = Prim (Arith Checked Div)
remainder = Prim (Arith Checked Rem)

-- Non-eliminable recursive list allocation and freeing: 200 rounds of 50-element lists
-- (10,000 Cons blocks allocated, summed and freed), proving blocks are actually freed and
-- recycled through free lists with live=0.
heapChurnDecls :: [Decl]
heapChurnDecls =
  [ Data False "NList" [] [("NNil", []), ("NCons", [tI, TBox tNL])]
  , Def "mkList" (fn tI (fnE [panicE, divergeE] tNL tNL)) $
      Lam "n" tI $
        Lam "acc" tNL $
          If (lt (Var "n") (int 1)) (Var "acc") (App (App (Var "mkList") (sub (Var "n") (int 1))) (Con "NCons" [] [Var "n", Box (Var "acc")]))
  , Def "sumList" (fnE [panicE, divergeE] tNL tI) $
      Lam "xs" tNL $
        Case (Var "xs") [("NNil", [], int 0), ("NCons", ["x", "rest"], add (Var "x") (App (Var "sumList") (Unbox (Var "rest"))))]
  , Def "churnLists" (fn tI (fnE [ioE, panicE, divergeE] tI tI)) $
      Lam "k" tI $
        Lam "acc" tI $
          If
            (lt (Var "k") (int 1))
            (Seq (out (Var "acc")) (Var "acc"))
            (App (App (Var "churnLists") (sub (Var "k") (int 1))) (add (Var "acc") (App (Var "sumList") (App (App (Var "mkList") (int 50)) (Con "NCons" [] [Var "k", Box (Con "NNil" [] [])])))))
  ]
  where
    tNL = TData "NList" []

-- | Programs that must be refused cleanly.
unsupportedCases :: [(String, Program)]
unsupportedCases =
  [("a block with a pointer beyond word 16", Program [Data False "Big" [] [("Big", replicate 16 tI ++ [TData "Big2" []])], Data False "Big2" [] [("B2", [tI])]] (Con "Big" [] (replicate 16 (int 0) ++ [Con "B2" [] [int 0]])))]

-- | Accepted spec examples: non-panicking cases are batched into two combined programs (so
-- every case still runs on every back end and the evaluator without 34 separate build + QEMU
-- boot cycles); panicking cases stay individual.
specCases :: [(String, Program)]
specCases =
  let gives = [(name, p) | (name, p, Cases.Gives _ _) <- Cases.cases]
      panics = [("spec: " ++ name, p) | (name, p, Cases.Panics _) <- Cases.cases]
      (g1, g2) = splitAt (length gives `div` 2) gives
   in [batchPrograms ("spec: batch 1 (" ++ show (length g1) ++ " cases)") (map snd g1)]
        ++ [batchPrograms ("spec: batch 2 (" ++ show (length g2) ++ " cases)") (map snd g2)]
        ++ panics

-- | Merge independent Core programs into one program returning a nested pair of their results,
-- prefixing each program's declared names to keep them disjoint.
batchPrograms :: String -> [Program] -> (String, Program)
batchPrograms title progs =
  let renamed = zipWith renameProg [0 :: Int ..] progs
   in (title, Program (concatMap (\(Program ds _) -> ds) renamed) (foldr1 Pair [m | Program _ m <- renamed]))
  where
    renameProg i (Program ds m) = Program (map rDecl ds) (rTerm S.empty m)
      where
        tag s x = if x `S.member` s then "s" ++ show i ++ "_" ++ x else x
        tyNames = S.fromList ([d | Data _ d _ _ <- ds] ++ [d | Codata d _ _ <- ds])
        conNames = S.fromList [c | Data _ _ _ cs <- ds, (c, _) <- cs]
        effNames = S.fromList [l | Effect l _ <- ds]
        opNames = S.fromList [o | Effect _ os <- ds, (o, _, _) <- os]
        defNames = S.fromList [f | Def f _ _ <- ds]
        rEff = S.map (tag effNames)
        rTy t = case t of
          TData d as -> TData (tag tyNames d) (map rTy as)
          TFun a e b -> TFun (rTy a) (rEff e) (rTy b)
          TLFun a e b -> TLFun (rTy a) (rEff e) (rTy b)
          TBox a -> TBox (rTy a)
          TPair a b -> TPair (rTy a) (rTy b)
          TRef a -> TRef (rTy a)
          TMut a -> TMut (rTy a)
          TForall vs es b -> TForall vs es (rTy b)
          _ -> t
        rDecl d = case d of
          Data lin n ps cs -> Data lin (tag tyNames n) ps [(tag conNames c, map rTy fs) | (c, fs) <- cs]
          Codata n ps os -> Codata (tag tyNames n) ps [(o, rTy t) | (o, t) <- os]
          Effect l os -> Effect (tag effNames l) [(tag opNames o, rTy a, rTy b) | (o, a, b) <- os]
          Def f t e -> Def (tag defNames f) (rTy t) (rTerm S.empty e)
          other -> other
        rTerm bnd tm = case tm of
          Var x | x `S.notMember` bnd -> Var (tag defNames x)
          Lam x t b -> Lam x (rTy t) (rTerm (S.insert x bnd) b)
          LLam x t b -> LLam x (rTy t) (rTerm (S.insert x bnd) b)
          Let x e b -> Let x (rTerm bnd e) (rTerm (S.insert x bnd) b)
          LetVar x e b -> LetVar x (rTerm bnd e) (rTerm (S.insert x bnd) b)
          LetPair x y e b -> LetPair x y (rTerm bnd e) (rTerm (S.insert x (S.insert y bnd)) b)
          Con c ts as -> Con (tag conNames c) (map rTy ts) (map (rTerm bnd) as)
          Case e alts ->
            Case
              (rTerm bnd e)
              [(if c == "_" then c else tag conNames c, xs, rTerm (bnd <> S.fromList xs) b) | (c, xs, b) <- alts]
          Cocase d ts bs -> Cocase (tag tyNames d) (map rTy ts) [(o, rTerm bnd b) | (o, b) <- bs]
          TyApp f ts es -> TyApp (tag defNames f) (map rTy ts) (map rEff es)
          Perform o e -> Perform (tag opNames o) (rTerm bnd e)
          Handle l e cs -> Handle (tag effNames l) (rTerm bnd e) [(tag opNames o, x, rTerm (S.insert x bnd) b) | (o, x, b) <- cs]
          ArrayPrim op t as -> ArrayPrim op (rTy t) (map (rTerm bnd) as)
          ArrayLit t as -> ArrayLit (rTy t) (map (rTerm bnd) as)
          _ -> descend (rTerm bnd) tm

-- | Example files and what they must print: (result, or Nothing for a panic; output text).
exampleFiles :: [(FilePath, Run)]
exampleFiles =
  [ ("examples/hello.kl", (Just "25", "9\n16\n"))
  , ("examples/fact.kl", (Just "500000500000", "2432902008176640000\n"))
  , ("examples/lists.kl", (Just "60", ""))
  , ("examples/sort.kl", (Just "[3, 2, 1]", ""))
  , ("examples/counter.kl", (Just "44", ""))
  , ("examples/uart.kl", (Just "()", "72\n105\n"))
  , ("examples/overflow.kl", (Nothing, "1\n2\n"))
  , ("examples/widths.kl", (Just "(4, (255, (None, Some(3))))", ""))
  , ("examples/reuse.kl", (Just "1500500", ""))
  , ("examples/strings.kl", (Just "3", "Hello from Keel!\n-9223372036854775808\nhello!\nlength of abc: \n"))
  , ("examples/project/src/main.kl", (Just "100", "console ready\nled ready\nhello, modules\n42\n"))
  , ("test/modules/qual/main.kl", (Just "48", ""))
  , ("test/modules/qual/prelude.kl", (Just "(2, 3)", ""))
  , ("examples/files.kl", (Just "0", "examples/fact.kl: 9 lines\nexamples/no-such-file.kl: can't open\n"))
  , ("test/std/read-bytes.kl", (Just "1", ""))
  , ("examples/write.kl", (Just "(true, (true, 23))", "first line\nsecond line\n"))
  , ("examples/echo.kl", (Just "18", "hello, event loop\n"))
  , ("examples/timers.kl", (Just "(123, 21)", ""))
  , ("examples/bulk.kl", (Just "(1048576, true)", ""))
  , ("test/std/map.kl", (Just "4976", "100\n8\n2\n99\n8\n"))
  , ("test/std/bytes.kl", (Just "([104, 101, 108, 108, 111], 1)", "-91\n-1\n1\n0\n0\n12\n7246644365750423465\nworld\nhello, world\n"))
  , ("test/std/bytes-compare.kl", (Just "(0, 171)", ""))
  , ("test/memory/borrow-params.kl", (Just "3032400003", ""))
  , ("test/memory/curried-multi.kl", (Just "1722", ""))
  , ("test/memory/drop-transfer.kl", (Just "1390", "695\n695\n"))
  , ("test/memory/reuse-branches.kl", (Just "89829149613", ""))
  , ("test/memory/reuse-fast.kl", (Just "374", ""))
  , ("test/opt/capture.kl", (Just "10354", "10\n20\n30\n"))
  , ("test/opt/loops.kl", (Just "([1, 2, 3, 4, 5, 6], ([0, 1, 2, 3, 4, 5], ([0, 2, 4, 6], ([0, 1, 2, 3, 4, 5], ([7, 0], ([[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [], []], ([0], ((1, 6), ([7, 255, 7], ([7, 7, -9], ([0, 6, 6], ([[6], [6, 6]], ([6, 5, 6], [6, 6, 6])))))))))))))", "4501500\n15\n30\n111\n70\n21\n759\n-756\n1\n-27\n"))
  , ("test/opt/set-bounds.kl", (Nothing, "1\n"))
  , ("test/opt/handlers.kl", (Just "5", "70\n108\n101\n"))
  , ("test/opt/constant-calls.kl", (Just "60000", "1\n0\n1\n0\nhello\n1\n"))
  , ("test/opt/epilogue-sharing.kl", (Just "113", "5\n5\n"))
  , ("test/syntax/termination.kl", (Just "1", "2\n11\n3\n4\n9\n15\n"))
  , ("test/memory/packed.kl", (Just "(13144, Node(1, box Leaf, box Node(2, box Leaf, box Leaf)))", ""))
  , ("test/memory/reuse-fast-panic.kl", (Nothing, "1\n2147483647\n"))
  , ("test/memory/array-grow.kl", (Just "4485076", ""))
  , ("test/memory/large-recycle.kl", (Just "17060", ""))
  , ("test/memory/many-layouts.kl", (Just "151525", ""))
  , ("test/memory/narrow.kl", (Just "6148567732", ""))
  , ("test/memory/bytes.kl", (Just "([250, 250, 250, 250, 255], ([1, 250, 250, 250], [-128, 127, -1]))", "37522\n300\n2006\n-2\n"))
  , ("test/memory/enums.kl", (Just "(Cell(Red, 42, Green, box [Red, Blue, Blue]), ([Green, Blue], Greater))", "127\n"))
  , ("test/memory/noalloc.kl", (Just "1208", ""))
  , ("test/memory/wide.kl", (Just "-446744079709551416", "8589934591\n-4294980180901883\n9223372036854775807\n-9223372036854775808\n9223372036854775807\n9223372036854775807\n-1\n21474836480\n-7692307692\n-11\n-7692307692\n11\n2635249153387078802\n-1311768467463790471\n1\n1\n0\n3320009719690\n9223372036854775000\n5\n4294967305\n17179869186\n-1\n4000000000\n-3\n"))
  -- The Keel skill's examples (editors/claude-code/skills/keel): what agents are told must compile.
  , ("../editors/claude-code/skills/keel/examples/basics.kl", (Just "3", "24\n1,2\n"))
  , ("../editors/claude-code/skills/keel/examples/state.kl", (Just "44", ""))
  , ("../editors/claude-code/skills/keel/examples/collections.kl", (Just "2047", "3\n110\n"))
  , ("../editors/claude-code/skills/keel/examples/effects.kl", (Just "2", "25\n"))
  , ("test/syntax/nested.kl", (Just "9", "45\n7\n-1\n3\n103\n100\n3\n10\n2\n"))
  , ("test/syntax/nested-runs.kl", (Just "51", "3\n1000\n105\n11\n12\n7\n8\n999\n1\n50\n"))
  , ("test/syntax/nested-size.kl", (Just "999", "9\n59\n50\n"))
  , ("test/syntax/guards.kl", (Just "12", concatMap (\n -> show n ++ "\n") [1, 2, 3, 4, 3, 100, 12, 9, 0, -1, 0, 1, 80, 10, 42, 1, 2, 6, 7, 100, 200, 5, 5, 6, 10, 11 :: Int]))
  , ("test/memory/list-print.kl", (Just "([], ([1, 2, 3, 4], ([[1], [], [2, 3]], ([-1, 2], ([-5000000000, 6], ([(true, [7]), (false, [])], ([Some([97]), None], Two([104, 105], [70000]))))))))", ""))
  , ("test/memory/list-other.kl", (Just "(Cons(1, box Cons(2, box End)), Nil)", ""))
  , ("test/syntax/list-literals.kl", (Just "3", concatMap (\n -> show n ++ "\n") [10, 0, 7, 2, 3, 17, 156, 1, 3, 3, 8, 3, 3 :: Int]))
  , ("test/syntax/guard-size.kl", (Just "999", "9\n59\n"))
  , ("test/syntax/known-con.kl", (Just "12057", "1234"))
  , ("test/syntax/known-con-panic.kl", (Nothing, "78"))
  , ("test/syntax/tuples.kl", (Just "14", ""))
  , ("test/syntax/records.kl", (Just "13", "17\n1\n2\n3\n12\n907\n3\n20\n"))
  , ("test/syntax/implicit-box.kl", (Just "0", "3\n30\n3\n1\n6\n2\n4\n"))
  , ("test/syntax/let-tuples.kl", (Just "55", "30\n6\n150\n10\n"))
  , ("test/syntax/let-patterns.kl", (Just "324", "321\n10\n15\n6\n"))
  , ("test/syntax/if-unit.kl", (Just "9", "3\n5\n-3\n100\n200\n5\n0\n10\n7\n12\n"))
  , ("test/syntax/decl-commas.kl", (Just "34", "23\n10\n2\n"))
  , ("test/syntax/multi-arg.kl", (Just "48818", "15\n6\n5010\n97\n43690\n"))
  , ("test/syntax/con-space.kl", (Just "6", ""))
  , ("test/syntax/bool-eq.kl", (Just "(true, (false, (true, (false, true))))", ""))
  , ("test/cells/cells.kl", (Just "301", "12\n-3\n1\n"))
  , ("test/cells/bounds.kl", (Nothing, "9\n"))
  , ("test/cells/queue.kl", (Just "0", "314\n-1\n10\n100\n"))
  , ("test/assurance/ranges.kl", (Just "56809", "625\n358\n-8191\n1250\n62767\n"))
  , ("test/assurance/range-panic.kl", (Nothing, "4095\n"))
  , ("test/par/par-basic.kl", (Just "507265", ""))
  , ("test/par/par-shared.kl", (Just "4798480", ""))
  , ("test/par/par-map.kl", (Just "45454", ""))
  , ("test/par/par-linear.kl", (Just "100", ""))
  , ("test/par/thread-chan.kl", (Just "2970", ""))
  , ("test/par/thread-stress.kl", (Just "421824", ""))
  , ("test/syntax/const-ops.kl", (Just "930031494736259442", ""))
  , ("test/memory/array32.kl", (Just "142081499369", ""))
  , ("test/memory/array32-print.kl", (Just "[-5, -5, 2147483647, -2147483648]", ""))
  , ("test/memory/narrow-print.kl", (Just "[R(-12, -5000000000, true, 65535), E]", ""))
  , ("test/memory/arena.kl", (Just "13840", "1031\n"))
  , ("test/memory/static-strings.kl", (Just "[69, 78, 68]", "keel\nKEEL\nkeel\n6\nTWICE\n"))
  , ("test/memory/static-arrays.kl", (Just "([97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107], ([-128, -1, 127, -5, 10], ([-1, -1000000, 42], ([-1, 5000000000, -5000000000], [[], [107, 101, 101, 108], [98, 121, 116, 101, 115]]))))", "283\n1\n0\n0\n155\n-9\n1012\n12\n3\n-999959\n541\n2\n-1\n6\nkeel\nok\n!\n"))
  , ("test/std/borrow.kl", (Just "745", ""))
  , ("test/std/ranges.kl", (Just "285070", ""))
  , ("test/std/ranges-skip.kl", (Nothing, ""))
  , ("test/std/ranges-down.kl", (Nothing, ""))
  , ("test/std/vector.kl", (Just "637559961", ""))
  , ("test/std/vector-overflow.kl", (Nothing, ""))
  , ("test/std/vector-order.kl", (Nothing, ""))
  , ("test/std/array.kl", (Just "([[110, 105, 108], [111, 110, 101]], 20000)", "199990000\n2262\nzero\nnil\n"))
  , ("selfhost/lex.kl", (Just "27", "1:1 keyword def\n1:5 ident f\n1:7 sym :\n1:9 ident i64\n1:13 sym ->\n1:15 sym {\n1:16 effvar e\n1:18 sym }\n1:20 ident i64\n1:24 sym =\n1:26 sym \\\n1:27 ident x\n1:28 sym .\n1:30 ident x\n1:32 sym +?\n1:35 num 7936\n1:42 sym ;\n2:1 str \"a\\\"bA\\n\"\n2:14 char 97\n2:18 char 10\n2:23 char 65\n2:47 num 250u8\n2:53 sym ..\n2:56 ident q\n2:57 sym .\n2:58 upper Name\n3:3 error unexpected letter after a number\n"))
  , ("selfhost/parse.kl", (Just "4", "(import a.b q)\n(data T (a) (A) (B a (Box (T a))))\n(def f (-> i64 (Panic) i64) (\\ x _ (let case% x (if (== case% 0) 1 (let n case% (* n 2))))))\n(main (if (let l% (app f 2) (let r% 3 (< r% l%))) (if (== (string 104 105) (con Nil ())) false true) false))\n"))
  , ("test/syntax/ops.kl", (Just "72", "1\n0\n1\n2\n8\n3\n4\n9\n321\n"))
  , ("test/syntax/wildcard.kl", (Just "2405", ""))
  , ("test/syntax/prelude-names.kl", (Just "42", "42\n"))
  , ("test/numeric/float.kl", (Just "0x3fd5555555555555", "0.30000000000000004\n1.5\n-0.25\n100\n0.001\n1.2345e-7\n6.02214076e23\n0.33333333333333332\ninf\n-inf\nnan\n0\n0\n1.2345678901234568e17\n4.9406564584124664e-324\n1.797693134862316e308\n0\n1\n0\n0\n1\n1\n1\n1\n2\n-2\n9223372036854775807\n-9223372036854775808\n0\n-1\n0\n10000000000000000\n255\n-128\n32767\n0\n4294967295\n-2147483648\n9007199254740992\n1.8446744073709552e19\n-9.223372036854776e18\n255\n4607182418800017408\n3.1415926535897932\n1.4142135623730952\nnan\n3.5\n-7\nnan\n5\n0.875\n9.75\n"))
  , ("test/numeric/float-libm.kl", (Just "3000000", "2718282\n2302585\n841471\n540302\n1414214\n-3\n"))
  , ("examples/words.kl", (Just "-1234", "cat 2\ndog 1\non 1\nsat 1\nthe 3\n-9223372036854775808\n"))
  ]

-- | What an example reads on stdin (none for the rest). QEMU gives it none: there, and in the
-- evaluator run it is compared with, getc returns -1 straight away.
exampleInput :: String -> String
exampleInput name =
  maybe "" id $
    lookup
      name
      [ ("examples/words.kl", "the cat\nthe dog\nsat on the cat\n")
      , ("selfhost/parse.kl", "import a.b as q\ndata T a = A | B(a, Box (T a))\ndef f : i64 ->{Panic} i64 = \\x. case x of { 0 -> 1 | n -> n * 2 }\nmain = f 2 > 3 && \"hi\" != Nil\n")
      , ("selfhost/lex.kl", "def f : i64 ->{'e} i64 = \\x. x +? 0x1F_00;\n\"a\\\"b\\x41\\n\" 'a' '\\n' '\\65' {- a {- b -} c -} 250u8 .. q.Name -- done\n12ab\n")
      ]

-- | The evaluator's view of the world for a program: its stdin, and the files on disk that the
-- examples read (the native binaries open them for real).
machineFor :: String -> IO Machine
machineFor name = do
  fact <- readFile' "examples/fact.kl"
  pure (Machine (exampleInput name) (`lookup` [("examples/fact.kl", fact)]) True)

-- | Multi-file programs the module loader must refuse, and part of the message.
moduleErrors :: [(FilePath, String)]
moduleErrors =
  [ ("test/modules/cycle/a.kl", "import cycle: a → b → a")
  , ("test/modules/dup/main.kl", "main.kl:3:8: shared is ambiguous: it is declared in x and y; write x.shared or y.shared")
  , ("test/modules/scope/hidden.kl", "hidden.kl:3:8: hidden is declared in module b; import b to use it")
  , ("test/modules/scope/private.kl", "private.kl:3:8: secret is private to module a")
  , ("test/modules/qual/ambiguous.kl", "ambiguous.kl:3:8: Ready is ambiguous: it is declared in x and y; write x.Ready or y.Ready")
  , ("test/modules/qual/prelude-ambiguous.kl", "prelude-ambiguous.kl:3:8: length is ambiguous: it is declared in std.array and in the prelude; write array.length or prelude.length")
  , ("test/modules/missing/main.kl", "test/modules/missing/main.kl:1:1: module nowhere not found")
  , ("test/syntax/nodefault.kl", "nodefault.kl:1:36: parse error")
  , ("test/syntax/then-semi.kl", "then-semi.kl:1:36: parse error")
  , ("test/syntax/guard-all.kl", "Some is only matched with a guard; add Some(…) -> …")
  , ("test/syntax/guard-last.kl", "the last alternatives all have guards, and those can be false; add _ -> …")
  ]

-- | The language server's checks on the example project, with an unsaved edit to util.kl.
lspChecks :: IO [String]
lspChecks = do
  let util = "examples/project/src/util.kl"
  src <- readFile util
  let edit from to = M.singleton util (replaceOnce from to src)
      replaceOnce from to s = case stripPrefix from s of
        Just rest -> to ++ rest
        Nothing -> case s of c : rest -> c : replaceOnce from to rest; [] -> []
  clean <- diagnose M.empty util
  typeErr <- diagnose (edit "a + b" "a + true") util
  parseErr <- diagnose (edit "def double" "def double double") util
  h <- hover M.empty "examples/project/src/main.kl" 8 60
  hc <- hover M.empty "test/syntax/nested.kl" 5 17
  lib <- diagnose M.empty "selfhost/ints.kl"
  hl <- hover M.empty "selfhost/ints.kl" 14 5
  let dir = "examples/project/src/"
  defs <- sequence [definition M.empty (dir ++ f) l c | (f, l, c) <- [("main.kl", 8, 32), ("main.kl", 8, 67), ("util.kl", 4, 40), ("main.kl", 6, 3)]]
  let json = "{\"a\":[1,-2.5,true,null,\"x\\n\\u00e9\"],\"b\":{}}"
  pure $
    [ "FAIL lsp: " ++ what ++ ": got " ++ got
    | (ok, what, got) <-
        [ (null clean, "clean project", show clean)
        , (typeErr == [Diag util 2 59 "expected i64, got Bool [Mismatch]"], "type error", show typeErr)
        , (case parseErr of [Diag f 4 _ _] -> f == util; _ -> False, "parse error", show parseErr)
        , (defs == map Just [(dir ++ "drivers/led.kl", 1, 5), (dir ++ "util.kl", 4, 5), (dir ++ "util.kl", 2, 13), (dir ++ "drivers/led.kl", 1, 1)], "definition", show defs)
        , (h == Just "printInt : i64 →{Diverge, IO, Panic} Unit", "hover", show h)
        , (hc == Just "Node(Box T, i64, Box T) : T", "hover on a constructor", show hc)
        , (null lib, "a module without main, checked on its own", show lib)
        , (hl == Just "widthOf : Array[u8] →{Panic} W", "hover in a module without main", show hl)
        , (fmap renderJson (parseJson json) == Just "{\"a\":[1,-2.5,true,null,\"x\\n\233\"],\"b\":{}}", "json", show (parseJson json))
        ]
    , not ok
    ]

-- | The self-hosted parser (selfhost/parse.kl), built natively, must print the same syntax
-- tree as keelc's parser for every .kl file in the repo, and stop at the same place on an error.
selfhostChecks :: FilePath -> IO [String]
selfhostChecks dir = do
  let exe = dir </> "selfhost-parse"
  buildSelfhost "selfhost/parse.kl" exe >>= \case
    Left e -> pure ["FAIL selfhost/parse.kl: " ++ e]
    Right () -> do
      files <- concat <$> mapM klFiles ["examples", "std", "test", "selfhost"]
      fmap concat $ pooled files $ \f -> do
        text <- readFile' f
        (_, printed, _) <- readCreateProcessWithExitCode (proc exe []) text
        let got = unlines (init (lines printed)) -- without the "result:" line
            same = case parseModule f text of
              Right m -> got == sexpModule m
              Left e -> fmap (takeWhile (/= ' ')) (stripPrefix (f ++ ":") e) == Just (takeWhile (/= ' ') printed)
        pure ["FAIL selfhost/parse.kl disagrees with keelc on " ++ f ++ ":\n" ++ printed | not same]
  where
    klFiles d = do
      entries <- map (d </>) <$> listDirectory d
      fmap concat $ forM entries $ \e -> do
        isDir <- doesDirectoryExist e
        if isDir then klFiles e else pure [e | ".kl" `isSuffixOf` e]

-- | keelc test's exact report and exit code (test/testing), and two tests with one name.
testCommandChecks :: FilePath -> IO [String]
testCommandChecks dir = do
  reports <- pooled cases' $ \(args, code, want) -> do
    (c, out, err) <- readProcessWithExitCode "keelc" ("test" : args) ""
    pure ["FAIL keelc test " ++ unwords args ++ ": " ++ show c ++ "\n" ++ out ++ err | (c, lines out) /= (code, want)]
  let twice = dir </> "twice.kl"
  writeFile twice "test \"a\" = true\ntest \"b\" = true\ntest \"a\" = false\n"
  dup <- loadTests twice
  pure $ concat reports ++ ["FAIL a duplicate test name: " ++ either id (const "accepted") dup | either (/= (twice ++ ":3:1: there is already a test \"a\"")) (const True) dup]
  where
    cases' =
      [ ( ["test/testing/pass.kl"]
        , ExitSuccess
        , ["length of append: ok", "waits while the device is busy: ok", "cells start afresh: ok", "output is fine — and so is UTF-8: ok", "4 tests passed"]
        )
      , ( ["test/testing/fail.kl"]
        , ExitFailure 1
        , [ "false: FAIL: false"
          , "  | seen"
          , "overflow: FAIL: panic: arithmetic overflow: 9223372036854775807 + 1 in i64"
          , "no mock: FAIL: panic: unhandled operation read8 (no device memory in the evaluator)"
          , "passes: ok"
          , "3 of 4 tests failed"
          ]
        )
      , (["test/testing/fail.kl", "-k", "pass"], ExitSuccess, ["passes: ok", "1 test passed"])
      , (["test/testing/interrupt.kl"], ExitSuccess, ["each interrupt counts: ok", "1 test passed"])
      , -- Trials, shrinking to the simplest case, and replay, which prints the draws even if the test passes.
        ( ["test/testing/property.kl", "--seed", "1"]
        , ExitFailure 1
        , [ "at most two busy polls: FAIL: false (trial 6, shrunk)"
          , "  | drew 3"
          , "  | drew 3"
          , "  | drew 3"
          , "  replay: keelc test test/testing/property.kl -k 'at most two busy polls' --replay c0000000c0000000c0000000"
          , "fourth power: FAIL: panic: arithmetic overflow: 16777216 * 256 in u32 (trial 2, shrunk)"
          , "  | drew 256"
          , "  replay: keelc test test/testing/property.kl -k 'fourth power' --replay 4189374c"
          , "reverse keeps the length: ok (100 trials)"
          , "no byte above 199: FAIL: false (trial 2, shrunk)"
          , "  replay: keelc test test/testing/property.kl -k 'no byte above 199' --replay c8"
          , "not a property: ok"
          , "3 of 5 tests failed (seed 1)"
          ]
        )
      , ( ["test/testing/property.kl", "-k", "fourth power", "--replay", "4189374c"]
        , ExitFailure 1
        , ["fourth power: FAIL: panic: arithmetic overflow: 16777216 * 256 in u32", "  | drew 256", "1 of 1 test failed"]
        )
      , (["test/testing/property.kl", "-k", "busy", "--replay", "80000000"], ExitSuccess, ["at most two busy polls: ok", "  | drew 2", "1 test passed"])
      , (["../editors/claude-code/skills/keel/examples/effects.kl"], ExitSuccess, ["average of the samples: ok", "1 test passed"])
      ]

-- | The self-hosted checker (selfhost/check.kl), built natively, must reach keelc's verdict
-- on every .kl file keelc can load: the same `ok: main : …` line, or the same `error [Kind]`
-- (no position yet). Its copy of the prelude must be keelc's. `unsupported: …` is a skip, counted so coverage shows.
selfhostCheckChecks :: FilePath -> IO [String]
selfhostCheckChecks dir = do
  let exe = dir </> "selfhost-check"
  buildSelfhost "selfhost/check.kl" exe >>= \case
    Left e -> pure ["FAIL selfhost/check.kl: " ++ e]
    Right () -> do
      files <- concat <$> mapM klFiles ["examples", "std", "test", "selfhost"]
      results <- fmap concat $ pooled files $ \f ->
        keelcVerdict f >>= \case
          Nothing -> pure []
          Just want -> do
            (_, printed, _) <- readCreateProcessWithExitCode (proc exe []) (f ++ "\n")
            -- Up to the kind: the messages are the checker's own.
            let line1 = takeWhile (/= '\n') printed
                got = case breakOn "error [" line1 of
                  Just (pre, rest) -> pre ++ takeWhile (/= ']') rest ++ "]"
                  Nothing -> line1
            pure [if "unsupported:" `isPrefixOf` got then Nothing else Just (f, want, got)]
      let compared = [r | Just r <- results]
          bad = [(f, w, g) | (f, w, g) <- compared, w /= g]
      prelude <- readFile "selfhost/prelude.kl"
      say ("selfhost checker: " ++ show (length compared - length bad) ++ " agree, " ++ show (length results - length compared) ++ " unsupported")
      pure $
        ["FAIL selfhost/prelude.kl is not keelc's prelude (Keel.Prelude.preludeSource)" | prelude /= preludeSource]
          ++ ["FAIL selfhost/check.kl disagrees with keelc on " ++ f ++ ": keelc says " ++ w ++ ", the checker " ++ g | (f, w, g) <- bad]
  where
    breakOn pat s = case [(take i s, drop i s) | i <- [0 .. length s - length pat], pat `isPrefixOf` drop i s] of
      r : _ -> Just r
      [] -> Nothing
    -- The type system's verdict, with the error's position but not its message; Nothing when the file doesn't
    -- load. Errors come from typecheckWithInfo (before optimization, matching keelc check).
    keelcVerdict f = do
      tests <- loadTests f
      program <- loadModules f
      let mainSays = verdict . fst <$> program
          testsSay = verdict . testsProgram <$> tests
      pure $ case tests of
        Right ts | n <- length (testsNames ts), n > 0 ->
          let first = if testsMain ts then mainSays else Right ("ok: " ++ show n ++ (if n == 1 then " test" else " tests"))
           in either (const Nothing) Just $ do
                a <- first
                b <- testsSay
                pure (if "ok:" `isPrefixOf` a && not ("ok:" `isPrefixOf` b) then b else a)
        _ -> either (const Nothing) Just mainSays
    verdict p = case inferProgram p >>= typecheckWithInfo of
      Left (TypeError k _ p') -> maybe "" (\(pf, l, c) -> pf ++ ":" ++ show l ++ ":" ++ show c ++ ": ") p' ++ "error [" ++ show k ++ "]"
      Right (_, t, eff) -> "ok: main : " ++ prettyTy t ++ (if null (prettyEff eff) then "" else " ! " ++ prettyEff eff)
    klFiles d = do
      entries <- map (d </>) <$> listDirectory d
      fmap concat $ forM entries $ \e -> do
        isDir <- doesDirectoryExist e
        if isDir then klFiles e else pure [e | ".kl" `isSuffixOf` e]

-- | Heavy native-stress files skipped in the self-hosted interpreter (covered natively).
selfhostEvalSkips :: S.Set FilePath
selfhostEvalSkips =
  S.fromList
    [ "examples/reuse.kl"
    , "examples/fact.kl"
    , "examples/bulk.kl"
    , "test/std/array.kl"
    , "test/memory/borrow-params.kl"
    , "test/opt/constant-calls.kl"
    ]

-- | The self-hosted evaluator (selfhost/run.kl), built natively, must match keelc run on
-- every .kl file keelc accepts: stdout, then @result: …@ or @panic: …@, then any written files.
-- @unsupported: …@ is a skip, counted so coverage shows.
selfhostEvalChecks :: FilePath -> M.Map FilePath PreparedCase -> IO [String]
selfhostEvalChecks dir precompiled = do
  t0 <- getMonotonicTime
  let exe = dir </> "selfhost-run"
  buildSelfhost "selfhost/run.kl" exe >>= \case
    Left e -> pure ["FAIL selfhost/run.kl: " ++ e]
    Right () -> do
      t1 <- getMonotonicTime
      say ("selfhost evaluator: built run.kl in " ++ showFFloat (Just 1) (t1 - t0) " s")
      files <- filter (`S.notMember` selfhostEvalSkips) . concat <$> mapM klFiles ["examples", "std", "test", "selfhost"]
      results <- fmap concat $ pooled files $ \f -> do
        mprog <- case M.lookup f precompiled of
          Just pc -> pure (Right (pcMono pc))
          Nothing -> do
            progRes <- loadModules f
            pure (progRes >>= either (Left . show) Right . inferProgram . fst >>= either (Left . show) Right . (\c -> typecheck c >>= compileFromMono False) >>= \(opt, _, _) -> Right opt)
        case mprog of
          Left _ -> pure []
          Right prog -> do
            m <- machineFor f
            let (outcome, out', written) = runProgramAt 64 m prog
                expected =
                  out'
                    ++ (case outcome of Done v -> "result: " ++ showValue (let Program ds _ = prog in ds) v ++ "\n"; Panicked msg -> "panic: " ++ msg ++ "\n")
                    ++ concat ["file " ++ path ++ " " ++ show (length s) ++ "\n" ++ s ++ "\n" | (path, s) <- M.toAscList written]
            res <- timeout (30 * 1000000) (readCreateProcessWithExitCode (proc exe []) (f ++ "\n" ++ exampleInput f))
            pure . pure $ case res of
              Nothing ->
                Right (Just ("FAIL selfhost/run.kl disagrees with keelc run on " ++ f ++ ": timed out after 30 s"))
              Just (ExitFailure c, printed, err) ->
                let note = "exited with " ++ show c ++ (if null err then "" else " (" ++ takeWhile (/= '\n') err ++ ")")
                 in Right (Just ("FAIL selfhost/run.kl disagrees with keelc run on " ++ f ++ ": " ++ note ++ "\n" ++ firstDiff expected (dropResult printed)))
              Just (ExitSuccess, printed, _) ->
                let got = dropResult printed
                 in if "unsupported:" `isPrefixOf` got
                      then Left ()
                      else
                        if got == expected
                          then Right Nothing
                          else Right (Just ("FAIL selfhost/run.kl disagrees with keelc run on " ++ f ++ ":\n" ++ firstDiff expected got))
      let agrees = length [() | Right Nothing <- results]
          unsup = length [() | Left () <- results]
          fails = [msg | Right (Just msg) <- results]
      say ("selfhost evaluator: " ++ show agrees ++ " agree, " ++ show unsup ++ " unsupported, " ++ show (S.size selfhostEvalSkips) ++ " heavy skipped")
      pure fails
  where
    klFiles d = do
      entries <- map (d </>) <$> listDirectory d
      fmap concat $ forM entries $ \e -> do
        isDir <- doesDirectoryExist e
        if isDir then klFiles e else pure [e | ".kl" `isSuffixOf` e]

-- | Drop the trailing @result: …@ line printed by the native runtime.
dropResult :: String -> String
dropResult s = case reverse (lines s) of
  l : ls | "result: " `isPrefixOf` l -> unlines (reverse ls)
  _ -> s

-- | Report the first differing line between expected and actual output.
firstDiff :: String -> String -> String
firstDiff expStr gotStr = go (lines expStr) (lines gotStr)
  where
    go (e : es) (g : gs)
      | e == g = go es gs
      | otherwise = fmt e g
    go (e : _) [] = fmt e "<EOF>"
    go [] (g : _) = fmt "<EOF>" g
    go [] [] = fmt (show expStr) (show gotStr)
    fmt e g = "  expected: " ++ e ++ "\n  got:      " ++ g

-- | The self-hosted REPL (selfhost/repl.kl), built natively, must match each golden script
-- @test/repl/NAME.in@ against @test/repl/NAME.out@ (without the native runtime's trailing
-- @result: …@ line).
selfhostReplChecks :: FilePath -> IO [String]
selfhostReplChecks dir = do
  t0 <- getMonotonicTime
  let exe = dir </> "selfhost-repl"
  buildSelfhost "selfhost/repl.kl" exe >>= \case
    Left e -> pure ["FAIL selfhost/repl.kl: " ++ e]
    Right () -> do
      t1 <- getMonotonicTime
      say ("selfhost repl: built repl.kl in " ++ showFFloat (Just 1) (t1 - t0) " s")
      names <- sort . filter (".in" `isSuffixOf`) <$> listDirectory "test/repl"
      results <- pooled names $ \name -> do
        let inPath = "test/repl" </> name
            outPath = "test/repl" </> replaceExtension name "out"
        hasOut <- doesFileExist outPath
        if not hasOut
          then pure (Just ("FAIL selfhost/repl.kl: " ++ inPath ++ ": missing " ++ outPath))
          else do
            input <- readFile' inPath
            expected <- readFile' outPath
            res <- timeout (30 * 1000000) (readCreateProcessWithExitCode (proc exe []) input)
            pure $ case res of
              Nothing ->
                Just ("FAIL selfhost/repl.kl: " ++ inPath ++ ": timed out after 30 s")
              Just (ExitFailure c, printed, err) ->
                let note = "exited with " ++ show c ++ (if null err then "" else " (" ++ takeWhile (/= '\n') err ++ ")")
                 in Just ("FAIL selfhost/repl.kl: " ++ inPath ++ ": " ++ note ++ "\n" ++ firstDiff expected (dropResult printed))
              Just (ExitSuccess, printed, _) ->
                let got = dropResult printed
                 in if got == expected
                      then Nothing
                      else Just ("FAIL selfhost/repl.kl: " ++ inPath ++ ":\n" ++ firstDiff expected got)
      let fails = [msg | Just msg <- results]
          totalScripts = length names
          passed = totalScripts - length fails
      say ("selfhost repl: " ++ show passed ++ " of " ++ show totalScripts ++ " scripts pass")
      pure fails

-- | Programs that type-check but that keelc must refuse to compile, with this message.
compileErrors :: [(FilePath, String)]
compileErrors =
  [ ("test/memory/arena-escape.kl", "arena: the result is a pointer (Tree)")
  , ("test/memory/arena-capture.kl", "arena: it uses t : Tree from outside")
  , ("test/par/par-arena.kl", "arena: par/parMap cannot run inside an arena")
  , ("test/syntax/nested-missing.kl", "case must match each of")
  , ("test/syntax/nested-linear.kl", "a linear value can't be matched twice")
  , ("test/syntax/let-refutable.kl", "this let pattern doesn't cover None; use case")
  , ("test/syntax/list-let.kl", "this let pattern doesn't cover Nil; use case")
  , ("test/syntax/list-typearg.kl", "i64")
  , ("test/syntax/let-linear.kl", "t is linear but unused")
  , ("test/syntax/if-not-unit.kl", "expected Unit, got an integer")
  , ("test/syntax/guard-type.kl", "expected Bool, got an integer")
  , ("test/syntax/guard-linear.kl", "a guard can't use a linear value: an alternative still needs it")
  , ("test/syntax/guard-effect.kl", "EffectMismatch")
  ]

checkCompileError :: (FilePath, String) -> IO [String]
checkCompileError (path, expected) = do
  loaded <- loadModules path
  pure $ case loaded >>= either (Left . show) Right . inferProgram . fst >>= compileNative of
    Left e | expected `isInfixOf` e -> []
    r -> ["FAIL " ++ path ++ ": " ++ either id (const "compiled") r]

-- | The last alternative of these, 999, is in the parsed program at most twice.
nestedSizeCheck :: IO [String]
nestedSizeCheck = fmap concat $ forM ["test/syntax/nested-size.kl", "test/syntax/guard-size.kl"] $ \path ->
  loadModules path >>= \case
    Left e -> pure ["FAIL " ++ path ++ ": " ++ show e]
    Right (p, _) -> pure ["FAIL " ++ path ++ ": the last alternative is copied " ++ show n ++ " times" | let n = copies (show p), n > 2]
  where
    copies s = length (filter ("999" `isPrefixOf`) (tails s))

checkModuleError :: (FilePath, String) -> IO [String]
checkModuleError (path, expected) =
  loadModules path >>= \case
    Left e | expected `isInfixOf` e -> pure []
    Left e -> pure ["FAIL " ++ path ++ ": got " ++ show e]
    Right _ -> pure ["FAIL " ++ path ++ ": loaded"]

-- | A test program compiled and evaluated once, shared across native, RISC-V and x86 runners.
data PreparedCase = PreparedCase
  { pcName :: String
  , pcCore :: Program
  , pcMono :: Program
  , pcTy :: Ty
  , pcRef64 :: Run
  }

-- | Just the name, for 'slot': comparing the evaluators has already forced the rest.
instance Show PreparedCase where
  show = pcName

-- | Compile a program once and verify optimized Core agrees with unoptimized elaborated Core.
prepareCase :: String -> Program -> Maybe Run -> IO ([String], [PreparedCase])
prepareCase name core mExpected = case typecheck core >>= compileFromMono False of
  Left e -> pure (["FAIL " ++ name ++ ": does not type-check: " ++ show e], [])
  Right (mono, ty, _) -> do
    machine <- machineFor name
    let reference = reduce core (evalProgramOn machine (elaborate core))
        optimized = reduce mono (evalProgramOn machine mono)
        fails =
          ["FAIL " ++ name ++ ": optimized evaluator " ++ show optimized ++ ", reference " ++ show reference | optimized /= reference]
            ++ [ "FAIL " ++ name ++ ": evaluator gave " ++ show optimized ++ ", expected " ++ show expRun
               | Just expRun <- [mExpected]
               , optimized /= expRun
               ]
    pure (fails, [PreparedCase name core mono ty reference])

-- | Parse and infer an example; check the evaluator against the expected output, and return
-- the prepared case for the native and cross-target comparisons.
loadExample :: (FilePath, Run) -> IO ([String], [PreparedCase])
loadExample (path, expected) = do
  loaded <- loadModules path
  case loaded >>= either (Left . show) Right . inferProgram . fst of
    Left e -> pure (["FAIL " ++ path ++ ": " ++ e], [])
    Right core -> prepareCase path core (Just expected)

-- | Representative files built with debug info (-g) to exercise line tables, DWARF and dsymutil.
debugExamplePaths :: S.Set FilePath
debugExamplePaths =
  S.fromList
    [ "examples/hello.kl"
    , "examples/project/src/main.kl"
    , "examples/counter.kl"
    , "examples/overflow.kl"
    , "test/syntax/nested.kl"
    , "test/std/map.kl"
    ]

-- | Hosted-only or heavy stress programs skipped on freestanding QEMU (covered natively on ARM64).
qemuSkips :: S.Set String
qemuSkips =
  S.fromList
    [ "examples/bulk.kl"
    , "examples/echo.kl"
    , "examples/timers.kl"
    , "examples/files.kl"
    , "test/std/read-bytes.kl"
    , "examples/write.kl"
    , "examples/words.kl"
    , "selfhost/lex.kl"
    , "selfhost/parse.kl"
    , "examples/reuse.kl"
    , "examples/fact.kl"
    , "test/std/array.kl"
    , "test/memory/borrow-params.kl"
    , "test/opt/constant-calls.kl"
    , "tail calls run in constant stack"
    ]

-- | Codegen and binary-size invariants: dead-function pruning, shared epilogues, compact
-- negative immediates, direct-operand inline dup, and interrupt handler preservation.
codegenInvariantChecks :: IO [String]
codegenInvariantChecks = do
  curriedRes <- loadModules "test/memory/curried-multi.kl"
  epilogueRes <- loadModules "test/opt/epilogue-sharing.kl"
  irqRes <- loadModules "test/firmware/interrupt.kl"
  loopsRes <- loadModules "test/opt/loops.kl"
  let curriedFails = case curriedRes >>= either (Left . show) Right . inferProgram . fst >>= compileNative of
        Left e -> ["FAIL codegen invariants (curried-multi): " ++ e]
        Right asm ->
          let dead = unreachableKfs asm
              ls = lines asm
              badDup = any (\(a, b) -> "\tmov x16, x" `isPrefixOf` a && b == "\tldr w17, [x16, #-8]") (zip ls (drop 1 ls))
           in ["FAIL codegen invariants: unreachable _kf_ emitted: " ++ show dead | not (null dead)]
                ++ ["FAIL codegen invariants: redundant mov x16 before dup ldr" | badDup]
      epilogueFails = case epilogueRes >>= either (Left . show) Right . inferProgram . fst >>= compileNative of
        Left e -> ["FAIL codegen invariants (epilogue-sharing): " ++ e]
        Right asm ->
          ["FAIL codegen invariants: expected shared epilogue L_kf_..._ret in epilogue-sharing.kl" | not ("_ret:" `isInfixOf` asm)]
      movnFails = case compileNative (Program [] (int (-1))) of
        Left e -> ["FAIL codegen invariants (movn): " ++ e]
        Right asm ->
          ["FAIL codegen invariants: expected movn for -1" | not ("\tmovn " `isInfixOf` asm)]
      irqFails = case irqRes >>= either (Left . show) Right . inferProgram . fst >>= compileRiscVFor (Virt 64) of
        Left e -> ["FAIL codegen invariants (interrupt): " ++ e]
        Right asm ->
          ["FAIL codegen invariants: def interrupt was pruned" | not ("# interrupt\n" `isInfixOf` asm)]
      loopFails = case loopsRes >>= either (Left . show) Right . inferProgram . fst >>= compileNative of
        Left e -> ["FAIL codegen invariants (loops): " ++ e]
        Right asm ->
          ["FAIL codegen invariants: " ++ f ++ " isn't a loop filling its list in place" | f <- ["inc", "bytesUp", "evens/2", "upto/2"], not (("// " ++ f ++ "/into\n") `isInfixOf` asm)]
            ++ ["FAIL codegen invariants: expected both sums with < to be vectorized" | length (filter (== "\tldp q16, q17, [x13], #32") (lines asm)) /= 2]
  pure (curriedFails ++ epilogueFails ++ movnFails ++ irqFails ++ loopFails)
  where
    unreachableKfs asm =
      let ls = lines asm
          (textLs, dataLs) = break (".section __DATA" `isPrefixOf`) ls
          fns = groupFns textLs M.empty Nothing
          kcs = groupKcs dataLs M.empty Nothing
          seen = bfs S.empty S.empty ["_kf_main"] [] fns kcs
          allKfs = S.fromList [k | k <- M.keys fns, "_kf_" `isPrefixOf` k]
       in S.toList (allKfs S.\\ seen)
    groupFns [] acc _ = acc
    groupFns (l : rest) acc cur
      | ("_kf_" `isPrefixOf` l || "_keel_" `isPrefixOf` l || "_kp_" `isPrefixOf` l) && ':' `elem` l =
          let name = takeWhile (/= ':') l in groupFns rest (M.insertWith (++) name [] acc) (Just name)
      | Just name <- cur = groupFns rest (M.insertWith (++) name [l] acc) cur
      | otherwise = groupFns rest acc cur
    groupKcs [] acc _ = acc
    groupKcs (l : rest) acc cur
      | "_kc_" `isPrefixOf` l && ':' `elem` l =
          let name = takeWhile (/= ':') l in groupKcs rest (M.insertWith (++) name [] acc) (Just name)
      | Just name <- cur, Just target <- stripPrefix "\t.quad " l, "_kf_" `isPrefixOf` target =
          groupKcs rest (M.insertWith (++) name [takeWhile isIdent target] acc) cur
      | ':' `elem` l = groupKcs rest acc Nothing
      | otherwise = groupKcs rest acc cur
    isIdent c = isAlphaNum c || c == '_'
    refsWith pref txt = go txt
      where
        go [] = []
        go s = case dropWhile (/= '_') s of
          [] -> []
          u | pref `isPrefixOf` u -> let (n, r) = span isIdent u in n : go r
            | otherwise -> go (drop 1 u)
    bfs seenF _ [] [] _ _ = seenF
    bfs seenF seenS (f : fs) gs fns kcs
      | f `S.member` seenF = bfs seenF seenS fs gs fns kcs
      | otherwise =
          let body = unlines (M.findWithDefault [] f fns)
           in bfs (S.insert f seenF) seenS (refsWith "_kf_" body ++ fs) (refsWith "_kc_" body ++ gs) fns kcs
    bfs seenF seenS [] (g : gs) fns kcs
      | g `S.member` seenS = bfs seenF seenS [] gs fns kcs
      | otherwise = bfs seenF (S.insert g seenS) (M.findWithDefault [] g kcs) gs fns kcs

main :: IO ()
main = do
  tStart <- getMonotonicTime
  dir <- (</> "keel-native-tests") <$> getTemporaryDirectory
  createDirectoryIfMissing True dir
  loaded <- pooled exampleFiles loadExample
  let loadedCases = concatMap snd loaded
      loadedMap = M.fromList [(pcName pc, pc) | pc <- loadedCases]
  corePrepared <- pooled (cases ++ specCases) (\(n, p) -> prepareCase n p Nothing)
  let programs = concatMap snd corePrepared ++ loadedCases
      prepFails = concatMap fst corePrepared ++ concatMap fst loaded
  tPrep <- getMonotonicTime
  x86 <- spawn (x86Failures dir programs) -- beside the local stages: mostly the other machine's work
  modErrs <- concat <$> together [concat <$> pooled moduleErrors checkModuleError, concat <$> pooled compileErrors checkCompileError, slot nestedSizeCheck, slot lspChecks, testCommandChecks dir, selfhostChecks dir, selfhostCheckChecks dir, selfhostEvalChecks dir loadedMap, selfhostReplChecks dir, slot (reuseChecks dir), slot codegenInvariantChecks]
  tSelf <- getMonotonicTime
  failures <- (\fs -> prepFails ++ modErrs ++ fs) . concat <$> pooled (zip [0 :: Int ..] programs) (uncurry (runCase dir False))
  -- Representative examples with source positions: build them again with debug info (-g).
  let debugPrograms = [pc | pc <- loadedCases, pcName pc `S.member` debugExamplePaths]
  debugFailures <- concat <$> pooled (zip [0 :: Int ..] debugPrograms) (uncurry (runCase dir True))
  let refused =
        [ "FAIL " ++ name ++ ": expected 'not supported yet', got " ++ either id (const "assembly") r
        | (name, p) <- unsupportedCases
        , let r = compileNative p
        , either (not . ("not supported yet" `isInfixOf`)) (const True) r
        ]
      allFailures = failures ++ debugFailures ++ refused
      total = length programs + length debugPrograms + length unsupportedCases + length exampleFiles + length moduleErrors + length compileErrors + 8
  tNative <- getMonotonicTime
  mapM_ say allFailures
  say (show (total - length allFailures) ++ "/" ++ show total ++ " native cases passed (prep " ++ fmtSec (tPrep - tStart) ++ ", selfhost+checks " ++ fmtSec (tSelf - tPrep) ++ ", arm64 " ++ fmtSec (tNative - tSelf) ++ ")")
  let rvPrograms = [pc | pc <- programs, pcName pc `S.notMember` qemuSkips]
      rvSkipped = length programs - length rvPrograms
  rvFailures <-
    findRiscVTools >>= \case
      Nothing -> say "RISC-V: llvm, lld or qemu not found; skipped" >> pure []
      Just tools -> do
        tRv0 <- getMonotonicTime
        fs <- concat <$> pooled (zip [0 :: Int ..] rvPrograms) (uncurry (runRiscV tools 64 dir))
        fw <- firmware tools dir
        tRv64 <- getMonotonicTime
        let n = length rvPrograms + length firmwareExamples
            bad = fs ++ fw
        mapM_ say bad
        say (show (n - length bad) ++ "/" ++ show n ++ " RISC-V cases passed (QEMU virt; " ++ show rvSkipped ++ " hosted/stress skipped; " ++ fmtSec (tRv64 - tRv0) ++ ")")
        -- RV32: the same cases, with 64-bit integers in register pairs.
        bad32 <- concat <$> pooled (zip [0 :: Int ..] rvPrograms) (uncurry (runRiscV tools 32 dir))
        tRv32 <- getMonotonicTime
        mapM_ say bad32
        say (show (length rvPrograms - length bad32) ++ "/" ++ show (length rvPrograms) ++ " RV32 cases passed (QEMU virt; " ++ show rvSkipped ++ " hosted/stress skipped; " ++ fmtSec (tRv32 - tRv64) ++ ")")
        pure (bad ++ bad32)
  x86Fails <- x86
  unless (null allFailures && null rvFailures && null x86Fails) exitFailure

fmtSec :: Double -> String
fmtSec s = showFFloat (Just 1) s " s"

-- | With KEEL_X86_HOST set (an ssh destination: x86-64 Linux with gcc and coreutils), every
-- program also runs on the x86 back end there, with the same checks: all of them are copied
-- over, built and run in one go (60 s each at most), and the results copied back.
x86Failures :: FilePath -> [PreparedCase] -> IO [String]
x86Failures dir programs =
  lookupEnv "KEEL_X86_HOST" >>= \case
    Nothing -> say "x86-64: KEEL_X86_HOST not set; skipped" >> pure []
    Just host -> do
      t0 <- getMonotonicTime
      let local = dir </> "x86"
          remote = "/tmp/keel-x86-tests"
      removePathForcibly local
      createDirectoryIfMissing True (local </> "examples")
      readFile' "examples/fact.kl" >>= writeFile (local </> "examples" </> "fact.kl") -- files.kl reads it
      writeFile (local </> "run.sh") $ unlines
        [ "cd \"$(dirname \"$0\")\""
        , "for s in x*.s; do"
        , "  b=${s%.s}"
        , "  if gcc -no-pie -pthread -Wl,-x -o $b $s -lm 2> $b.ccerr; then"
        , "    KEEL_STATS=1 timeout 60 ./$b < $b.in > $b.out 2> $b.err; echo $? > $b.code; rm -f $b"
        , "  else echo cc > $b.code; fi"
        , "done"
        ]
      codegen <- pooled (zip [0 :: Int ..] programs) $ \(i, pc) -> case compileX86Mono (pcMono pc) (pcTy pc) of
        Left e -> pure (Just ("FAIL [x86] " ++ pcName pc ++ ": " ++ e))
        Right asm -> do
          writeFile (local </> ("x" ++ show i ++ ".s")) asm
          writeFile (local </> ("x" ++ show i ++ ".in")) (exampleInput (pcName pc))
          pure Nothing
      t1 <- getMonotonicTime
      -- One connection and two tar streams: scp takes 50 s over this many small files.
      (c, _, e) <- readProcessWithExitCode "bash" ["-c", unlines
        [ "set -o pipefail"
        , "export COPYFILE_DISABLE=1"
        , "tar czf - -C \"$1\" . |"
        , "  ssh \"$2\" \"bash -c 'set -e; rm -rf $3; mkdir $3; cd $3; tar xzf - 2> /dev/null; bash run.sh; tar czf - --exclude=\\\"*.s\\\" .'\" |"
        , "  tar xzf - -C \"$1\""
        ], "bash", local, host, remote] ""
      t2 <- getMonotonicTime
      fails <-
        if c /= ExitSuccess
          then pure ["FAIL [x86] copying or running on " ++ host ++ ":\n" ++ e]
          else concat <$> forM (zip3 [0 :: Int ..] programs codegen) (\(i, pc, bad) -> maybe (check local (i, pc)) (pure . pure) bad)
      mapM_ say fails
      let n = length programs
      say (show (n - length fails) ++ "/" ++ show n ++ " x86-64 cases passed (" ++ host ++ "; codegen " ++ fmtSec (t1 - t0) ++ ", copy and run " ++ fmtSec (t2 - t1) ++ ")")
      pure fails
  where
    check local (i, pc) = do
      let name = pcName pc
          file ext = readFile' (local </> ("x" ++ show i ++ ext))
      codeText <- file ".code"
      case reads codeText :: [(Int, String)] of
        [(c, _)] -> do
          outText <- file ".out"
          err <- file ".err"
          let code = if c == 0 then ExitSuccess else ExitFailure c
              got = parseRun code outText
              reference = pcRef64 pc
              stats = parseStats err
          pure $
            ["FAIL [x86] " ++ name ++ ": x86 " ++ show got ++ ", reference " ++ show reference | got /= Just reference]
              ++ ["FAIL [x86] " ++ name ++ ": leak: " ++ show stats | code == ExitSuccess, fmap live stats /= Just 0]
        _ -> (\e -> ["FAIL [x86] " ++ name ++ ": gcc failed:\n" ++ take 2000 e]) <$> file ".ccerr"

-- | Compile for RISC-V, boot in QEMU, and compare with the reference evaluator.
runRiscV :: RiscVTools -> Int -> FilePath -> Int -> PreparedCase -> IO [String]
runRiscV tools xlen dir i pc = case compileRiscVMonoFor (Virt xlen) (pcMono pc) (pcTy pc) of
  r | Just why <- lookup (name, xlen) riscvRefusals -> pure [failMsg ("compiled, but " ++ why) | either (not . ("not supported" `isInfixOf`)) (const True) r]
  Left e -> pure [failMsg e]
  Right asm ->
    buildRiscV tools (Virt xlen) (dir </> ("rv" ++ show xlen ++ "-" ++ show i)) asm >>= \case
      Left e -> pure [failMsg e]
      Right elf -> do
        (code, uart) <- runQemu tools xlen elf ""
        -- The UART carries everything: the program's output, then a panic message or the
        -- result and statistics lines.
        let (body, stats) = case breakLast "keel-stats:" uart of
              Just (before, after) -> (before, parseStats ("keel-stats:" ++ after))
              Nothing -> (maybe uart fst (breakLast "panic: " uart), Nothing)
            native = parseRun code body
            reference =
              if xlen == 64
                then pcRef64 pc
                else reduce (pcMono pc) (let (o, outStr, _) = runProgramAt 32 (Machine "" (const Nothing) False) (pcMono pc) in (o, outStr))
        pure $
          [failMsg ("RISC-V " ++ show native ++ ", reference " ++ show reference) | native /= Just reference]
            ++ [failMsg ("leak: " ++ show stats) | code == ExitSuccess, fmap live stats /= Just 0]
  where
    name = pcName pc
    failMsg msg = "FAIL [riscv" ++ (if xlen == 32 then "32" else "") ++ "] " ++ name ++ ": " ++ msg

-- | Examples that RISC-V must refuse to compile (with "not supported"), by register width.
riscvRefusals :: [((String, Int), String)]
riscvRefusals =
  [ (("test/numeric/float.kl", 32), "RV32 has no f64")
  , (("test/numeric/float-libm.kl", 32), "RV32 has no f64")
  , (("test/numeric/float-libm.kl", 64), "freestanding targets have no libm")
  , (("test/par/thread-chan.kl", 32), "freestanding targets have no Thread")
  , (("test/par/thread-chan.kl", 64), "freestanding targets have no Thread")
  , (("test/par/thread-stress.kl", 32), "freestanding targets have no Thread")
  , (("test/par/thread-stress.kl", 64), "freestanding targets have no Thread")
  ]

-- | The firmware examples drive the board themselves: (file, board, what is typed into the
-- UART, the start of what it must print; a panic's exits with 101). The Pico 2's are only
-- built: QEMU has no RP2350.
firmware :: RiscVTools -> FilePath -> IO [String]
firmware tools dir = fmap concat $ pooled (zip [0 :: Int ..] firmwareExamples) $ \(i, (path, board, input, expected)) -> do
  loaded <- loadModules path
  case loaded >>= either (Left . show) Right . inferProgram . fst >>= compileRiscVFor board of
    Left e -> pure [failMsg path e]
    Right asm ->
      buildRiscV tools board (dir </> ("firmware" ++ show i)) asm >>= \case
        Left e -> pure [failMsg path e]
        Right elf -> case board of
          Virt xlen -> do
            (code, uart) <- runQemu tools xlen elf input
            let want = if "panic: " `isPrefixOf` expected then ExitFailure 101 else ExitSuccess
                -- Keel.Stack's bound for main plus an interrupt must cover the high-water mark
                -- the runtime measured (spec/assurance.md, step 2).
                -- Without Alloc, main never runs the allocator (Keel.Stack); the handler never does.
                mainAlloc = either (const True) (\(_, _, eff) -> allocE `S.member` eff) (loaded >>= either (Left . show) Right . (typecheckWithInfo <=< inferProgram) . fst)
                bounds = stackBounds (not mainAlloc) asm
                levels = length (S.fromList [p | l <- lines asm, Just (p, _, _) <- [taskOf (drop 2 (dropWhile (/= '#') l))], "_kf_" `isPrefixOf` l]) + (if "# interrupt\n" `isInfixOf` asm then 1 else 0)
                irq = if levels > 0 then (\b -> case b of Bytes n p -> Bytes (n * levels) p; u -> u) <$> M.lookup "_keel_trap" (stackBounds True asm) else Just (Bytes 0 [])
                measured = [read (drop 6 w) :: Int | w <- words uart, "stack=" `isPrefixOf` w]
                stack = case (measured, M.lookup "_kf_main" bounds, irq) of
                  ([m], Just (Bytes a _), Just (Bytes b _))
                    | m > a + b -> [failMsg path ("RV" ++ show xlen ++ ": the stack reached " ++ show m ++ " bytes, above the bound of " ++ show (a + b))]
                    | otherwise -> []
                  _ | path == "test/firmware/interrupt.kl" -> [failMsg path ("RV" ++ show xlen ++ ": no stack bound to check: " ++ show (measured, M.lookup "_kf_main" bounds, irq))]
                  _ -> []
            pure ([failMsg path ("RV" ++ show xlen ++ " got " ++ show (code, uart)) | code /= want || not (expected `isPrefixOf` uart)] ++ stack)
          Pico2 -> pure []
  where
    failMsg path e = "FAIL [riscv] " ++ path ++ ": " ++ e

firmwareExamples :: [(FilePath, Board, String, String)]
firmwareExamples =
  [ ("examples/firmware/hello.kl", Virt 64, "", "Hi!\nresult: ()\n")
  , ("examples/firmware/hello.kl", Virt 32, "", "Hi!\nresult: ()\n")
  , ("examples/firmware/echo.kl", Virt 64, "hiq", "hiqresult: 3\n")
  , ("examples/firmware/echo.kl", Virt 32, "hiq", "hiqresult: 3\n")
  , ("test/firmware/trap.kl", Virt 64, "", "panic: trap mcause=0x8000000000000007 mepc=")
  , ("test/firmware/trap.kl", Virt 32, "", "panic: trap mcause=0x80000007 mepc=")
  , ("test/firmware/fault.kl", Virt 64, "", "panic: trap mcause=0x5 mepc=")
  , ("test/firmware/fault.kl", Virt 32, "", "panic: trap mcause=0x5 mepc=")
  , ("test/firmware/noalloc.kl", Virt 64, "", "OK\nresult: 0\n")
  , ("test/firmware/noalloc.kl", Virt 32, "", "OK\nresult: 0\n")
  , ("test/firmware/interrupt.kl", Virt 64, "", "1\nresult: 2000001000000\n")
  , ("test/firmware/interrupt.kl", Virt 32, "", "1\nresult: 2000001000000\n")
  , ("test/firmware/cells.kl", Virt 64, "", "result: 190\n")
  , ("test/firmware/cells.kl", Virt 32, "", "result: 190\n")
  , ("test/firmware/queue.kl", Virt 64, "", "result: 190\n")
  , ("test/firmware/queue.kl", Virt 32, "", "result: 190\n")
  , ("test/firmware/tasks.kl", Virt 64, "x", "result: 111\n")
  , ("test/firmware/tasks.kl", Virt 32, "x", "result: 111\n")
  , ("examples/firmware/pico/blink.kl", Pico2, "", "")
  ]

-- | Focused instruction-selection checks, plus native comparisons with the optimization
-- disabled. The latter require identical output, exit status and every allocator counter.
reuseChecks :: FilePath -> IO [String]
reuseChecks dir = do
  comparisons <- fmap concat $ forM paths $ \path -> do
    loaded <- loadModules path
    case loaded >>= either (Left . show) Right . inferProgram . fst of
      Left e -> pure ["FAIL reuse baseline: " ++ path ++ ": " ++ e]
      Right p -> do
        runs <- forM [False, True] $ \enabled -> case compileNativeWithReuse False enabled p of
          Left e -> pure (Left e)
          Right asm -> do
            let base = dir </> ("reuse-" ++ if enabled then "on" else "off")
            fmap (\(code, out', stderr) -> (code, out', parseStats stderr)) <$> runAsm base asm
        pure $ case runs of
          [Right off, Right on] -> ["FAIL reuse baseline: " ++ path ++ ": " ++ show off ++ " /= " ++ show on | off /= on]
          _ -> ["FAIL reuse baseline: " ++ path ++ ": " ++ show runs]
  headers <- fmap concat $ forM [("zero", "and w9, w9, #" ++ show L.layoutMask, ExitFailure 101, Nothing), ("immortal", "orr w9, w9, #0x80000000", ExitSuccess, Just 1)] $ \(name, change, expectedCode, expectedLive) -> do
    -- Malformed zero counts and saturated immortal counts cannot be constructed by normal
    -- small source programs. Inject just the header change right after _kf_0's prologue
    -- (while x1 still holds p).
    let injectFirst _ [] = []
        injectFirst done (l : rest)
          | not done && l == "\tmov x29, sp" =
              (l ++ "\n\tldr w9, [x1, #-8]\n\t" ++ change ++ "\n\tstr w9, [x1, #-8]") : injectFirst True rest
          | otherwise = l : injectFirst done rest
        asm = unlines (injectFirst False (lines headerProbe))
    result <- runAsm (dir </> ("reuse-header-" ++ name)) asm
    pure $ case result of
      Left e -> ["FAIL reuse header " ++ name ++ ": " ++ e]
      Right (code, output, stderr) ->
        [ "FAIL reuse header " ++ name ++ ": " ++ show (code, output, stderr)
        | code /= expectedCode
            || (name == "zero" && not ("panic: reference count error" `isInfixOf` stderr))
            || (name == "immortal" && (output /= "result: 42\n" || fmap live (parseStats stderr) /= expectedLive))
        ]
  pure (assemblyFailures ++ dropTransferFailures ++ comparisons ++ headers)
  where
    runAsm base asm = do
      built <- buildNativeAsm False asm base
      case built of
        Left err -> pure (Left err)
        Right () -> do
          environment <- getEnvironment
          Right <$> readCreateProcessWithExitCode ((proc base []) {env = Just (("KEEL_STATS", "1") : environment)}) ""
    paths = ["test/memory/reuse-fast.kl", "test/memory/reuse-fast-panic.kl", "test/memory/reuse-branches.kl", "test/memory/narrow.kl"]
    layouts = M.fromList [((0, 2, 3), 1), ((1, 2, 3), L.fieldLayouts)]
    reuse mask = L.DropReuse "p" mask "token" (L.Ret (L.AInt 0))
    branch tag b = L.BindCase "r" (L.AVar "p") [(tag, 2, b)] (L.Ret (L.AInt 0))
    body e = unlines . takeWhile (not . isPrefixOf "\t.globl _main") . lines $
      emitProgram [] TUnit (L.LProg M.empty [] (L.Fun "probe" ["p"] 1 [] [] False e) M.empty layouts [] S.empty)
    headerProbe = emitProgram [] tI $ L.LProg (M.singleton 0 probe) [] mainF M.empty (M.singleton (0, 1, 0) 1) [] S.empty
      where
        probe = L.Fun "probe" ["p"] 1 [] [] False $
          L.BindCase "r" (L.AVar "p") [(1, 1, L.DropReuse "p" 0 "tok" $
            L.Bind "q" (L.RAllocAt "tok" 1 Nothing [L.AInt 42]) (L.Ret (L.AVar "q")))] (L.Ret (L.AVar "r"))
        mainF = L.Fun "main" [] 1 [] [] False $
          L.Bind "p" (L.RAlloc 1 Nothing [L.AInt 7]) $
            L.Bind "q" (L.RCallKnown 0 [L.AVar "p"]) $
              L.Bind "x" (L.RField (L.AVar "q") 0) (L.Drop "q" 0 (L.Ret (L.AVar "x")))
    callFreeFastPath asm = case dropWhile (/= "\tcmp w10, #1") (lines asm) of
      _ : guard : rest | Just slow <- stripPrefix "\tb.ne " guard ->
        let fast = takeWhile (/= slow ++ ":") rest
         in "\tstr w9, [x0, #-8]" `elem` fast && not (any (isPrefixOf "\tbl ") fast)
      _ -> False
    assemblyFailures =
      [ "FAIL reuse assembly: " ++ name
      | (name, e, expected) <-
          [ ("full transfer", branch 1 (reuse 3), True)
          , ("narrow-header full transfer", branch L.fieldLayouts (reuse 3), True)
          , ("partial transfer", branch 1 (reuse 1), False)
          , ("unknown layout", branch 7 (reuse 3), False)
          , ("no case fact", reuse 3, False)
          , ("branch fact does not escape", L.BindCase "r" (L.AVar "p") [(1, 2, L.Ret (L.AInt 0))] (reuse 3), False)
          , ("consumed parent loses fact", branch 1 (L.Drop "p" 0 (reuse 3)), False)
          ]
      , let asm = body e
      , (("\tlsr w10, w9, #" ++ show L.countShift) `isInfixOf` asm) /= expected
          || not ("\tbl _keel_drop_reuse" `isInfixOf` asm)
          || (expected && not (callFreeFastPath asm))
      ]
    dropTransferFailures =
      [ "FAIL drop-transfer assembly: mask=3" | not ("\tbl _keel_drop_fields" `isInfixOf` body (L.Drop "p" 3 (L.Ret (L.AInt 0)))) ]
        ++ [ "FAIL drop-transfer assembly: mask=0" | not ("\tbl _keel_drop\n" `isInfixOf` body (L.Drop "p" 0 (L.Ret (L.AInt 0)))) ]
        ++ [ "FAIL fold distinct drop masks"
           | let mk m = L.Fun ("f" ++ show m) ["p"] 1 [] [] False (L.Drop "p" m (L.Ret (L.AInt 0)))
                 lp = L.LProg (M.fromList [(0, mk 1), (1, mk 2), (2, mk 1)]) [] (L.Fun "main" [] 1 [] [] False (L.Ret (L.AInt 0))) M.empty M.empty [] S.empty
              in M.size (L.lFuns (F.fold lp)) /= 2
           ]

-- | Whether main's code calls anything.
mainCalls :: String -> Bool
mainCalls = any ("\tbl " `isPrefixOf`) . takeWhile (not . ("L_kf_main_end:" `isPrefixOf`)) . dropWhile (not . ("_kf_main:" `isPrefixOf`)) . lines

-- | Build and run a program natively, and compare with the evaluator. With @debug@, it is built
-- as keelc build -g does: positions kept through optimization and a line table, which must
-- change nothing but the debug info.
runCase :: FilePath -> Bool -> Int -> PreparedCase -> IO [String]
runCase dir debug i pc = case compiled of
  Left e -> pure [failMsg e]
  -- A main that is one constant block has no code to give lines to.
  Right asm | debug, mainCalls asm, not (".loc " `isInfixOf` asm) -> pure [failMsg "no line table"]
  Right asm -> do
    let base = (if debug then "dcase" else "case") ++ show i
        exe = dir </> base
    built <- buildNativeAsm debug asm exe
    case built of
      Left ccErr -> pure [failMsg ("assembling or linking failed:\n" ++ ccErr)]
      Right () -> do
        environment <- getEnvironment
        (code, stdout, stderr) <- readCreateProcessWithExitCode ((proc exe []) {env = Just (("KEEL_STATS", "1") : environment)}) (exampleInput name)
        let native = parseRun code stdout
            reference = pcRef64 pc
            stats = parseStats stderr
        pure $
          [failMsg ("native " ++ show native ++ ", reference " ++ show reference) | native /= Just reference]
            ++ [failMsg ("leak: " ++ show stats) | code == ExitSuccess, fmap live stats /= Just 0]
            ++ [failMsg ("expected a loop, but " ++ f ++ " calls itself") | name == "tail calls run in constant stack", f <- selfCalls asm]
            ++ [ failMsg ("expected real heap allocation and recycling: " ++ show stats)
               | name == "memory is freed: heap recycling"
               , maybe True (\s -> allocs s == 0 || recycled s == 0 || freed s == 0) stats
               ]
            ++ [ failMsg ("expected most cells to be reused in place: " ++ show stats)
               | name == "examples/reuse.kl"
               , maybe True (\s -> inplace s < 990000 || allocs s > 5000) stats
               ]
            -- 20,000 pushes and 20,000 updates: arrays not shared are updated in place.
            ++ [failMsg ("expected arrays to be updated in place: " ++ show stats) | name == "test/std/array.kl", maybe True ((> 100) . allocs) stats]
            -- Pairs and constructors taken apart where they are built are never allocated.
            ++ [failMsg ("expected no allocation: " ++ show stats) | name == "test/syntax/known-con.kl", maybe True ((/= 0) . allocs) stats]
            -- Handlers whose operations are all in sight become their clauses: no frames.
            ++ [failMsg ("expected the handlers to be eliminated: " ++ show stats) | name == "test/opt/handlers.kl", maybe True ((/= 0) . allocs) stats]
            -- Constant calls returning data become static blocks at build time.
            ++ [failMsg ("expected the constant calls to be folded: " ++ show stats) | name == "test/opt/constant-calls.kl", maybe True ((/= 0) . allocs) stats]
            -- High-assurance PID controller over range types: zero allocation.
            ++ [failMsg ("expected no allocation in ranges.kl: " ++ show stats) | name == "test/assurance/ranges.kl", maybe True ((/= 0) . allocs) stats]
  where
    name = pcName pc
    compiled = if debug then compileNativeWith True (pcCore pc) else compileNativeMonoWith False True (pcMono pc) (pcTy pc)
    failMsg msg = "FAIL " ++ name ++ (if debug then " (-g)" else "") ++ ": " ++ msg

data Stats = Stats {allocs, recycled, inplace, freed, live :: Integer}
  deriving (Eq, Show)

-- | Parse @keel-stats: allocs=… recycled=… inplace=… freed=… live=…@ from stderr.
parseStats :: String -> Maybe Stats
parseStats err = case [l | l <- lines err, "keel-stats:" `isInfixOf` l] of
  l : _ -> case mapM (readNum . drop 1 . dropWhile (/= '=')) (take 5 (drop 1 (words l))) of
    Just [a, r, i, f, v] -> Just (Stats a r i f v)
    _ -> Nothing
  [] -> Nothing
  where
    readNum s = case reads s of
      [(n, "")] -> Just n
      _ -> Nothing

-- | Functions in ARM64 assembly that call or jump to their own entry.
selfCalls :: String -> [String]
selfCalls = go "" . lines
  where
    go _ [] = []
    go f (l : ls)
      | "_" `isPrefixOf` l = go (takeWhile (/= ':') l) ls
      | not (null f), l `elem` ["\tbl " ++ f, "\tb " ++ f] = f : go f ls
      | otherwise = go f ls

-- | (result line or Nothing for a panic, output text)
type Run = (Maybe String, String)

reduce :: Program -> (Outcome, String) -> Run
reduce (Program decls _) (Done v, out') = (Just (showValue decls v), out')
reduce _ (Panicked _, out') = (Nothing, out')

-- | Split at the last occurrence of a marker: (before, after it).
breakLast :: String -> String -> Maybe (String, String)
breakLast needle hay = case [i | i <- [0 .. length hay - length needle], needle `isPrefixOf` drop i hay] of
  [] -> Nothing
  is -> let i = last is in Just (take i hay, drop (i + length needle) hay)

-- | A finished run prints its output, then @result: …@ and a newline; a panic (exit 101)
-- leaves just the output.
parseRun :: ExitCode -> String -> Maybe Run
parseRun code text = case code of
  ExitSuccess
    | Just (before, after) <- breakLast "result: " text
    , Just r <- stripSuffix' "\n" after ->
        Just (Just r, before)
  ExitFailure 101 -> Just (Nothing, text)
  _ -> Nothing
  where
    stripSuffix' suf s = reverse <$> stripPrefix (reverse suf) (reverse s)
