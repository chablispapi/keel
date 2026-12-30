-- | keelc: the Keel compiler driver and build tool.
--
-- > keelc new NAME                 create a project: NAME/keel.project, NAME/src/main.kl
-- > keelc check [FILE.kl]          type-check, print main's type and effects
-- > keelc test  [FILE.kl] [-k TEXT]
-- >                                run the file's tests (those whose name contains TEXT) with
-- >                                the reference evaluator and natively
-- > keelc run   [FILE.kl]          run with the reference evaluator
-- > keelc asm   [FILE.kl] [-g]     print the ARM64 assembly
-- > keelc build [FILE.kl] [-o OUT] [--target native|riscv64|riscv32|x86_64] [-g]
-- >                                compile (native: via the system cc; riscv64, riscv32: a
-- >                                freestanding image for QEMU's virt board; x86_64: OUT.s for
-- >                                x86-64 Linux, linked there by gcc); -g adds debug info (native)
-- > keelc qemu  [FILE.kl] [--target riscv32]
-- >                                build for RISC-V (RV64 unless riscv32) and boot it in QEMU
-- > keelc flash [FILE.kl]          build for the Raspberry Pi Pico 2 (--target rp2350: its
-- >                                RISC-V cores) and load it with picotool; the board must be
-- >                                in BOOTSEL mode
--
-- > keelc stack [FILE.kl] [--target riscv32|rp2350]
-- >                                worst-case stack use of main, def interrupt and every
-- >                                !Recurse definition, on RISC-V ("Keel.Stack"); fails if
-- >                                main and an interrupt together may overflow the stack
--
-- @run@ takes --target too: usize is u32 for riscv32 and rp2350, u64 otherwise.
-- > keelc lsp                      the language server, over stdin/stdout ("Keel.Lsp")
--
-- Without a file, the commands use the project in the current directory (keel.project): its
-- entry file, its target, and build/NAME as the output. A file's imports are loaded relative
-- to its directory ("Keel.Modules").
module Main (main) where

import Control.Monad (forM, forM_, when)
import Data.Char (isSpace)
import Data.List (isInfixOf, stripPrefix)
import Data.Map.Strict qualified as M
import Keel.AArch64 (compileNativeMonoObjOpts, compileNativeMonoOpts)
import Keel.Check (TypeError (..))
import Control.Exception (IOException, evaluate, try)
import Data.ByteString qualified as B
import Data.ByteString.Char8 qualified as BC
import Keel.Eval (Machine (..), Outcome (..), runProgramAt)
import System.IO.Unsafe (unsafePerformIO)
import Keel.Infer (inferProgram)
import Keel.Lsp (serve)
import Keel.Modules (Tests (..), loadModules, loadTests, testsError)
import Keel.Mono (compileFromMonoWith, typecheckWithOpts)
import Keel.X86 (compileX86Mono, linkCommand)
import System.Info qualified as Info
import Keel.RiscV (Board (..), compileRiscVMonoFor, stackBytes)
import Keel.Stack (Bound (..), labelNames, stackBounds)
import Keel.Syntax (Decl (..), Eff, Program (..), Ty (..), allocE, interruptDef, prettyEff, prettyTy, recurseE, taskOf)
import Data.Set qualified as S
import Keel.Toolchain (buildNative, buildNativeObj, buildRiscV, findRiscVTools, qemuArgs, qemuFor, RiscVTools)
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, doesFileExist, findExecutable, getTemporaryDirectory, makeAbsolute, removePathForcibly)
import System.Environment (getArgs, getEnvironment)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath (dropExtension, takeDirectory, takeFileName, (<.>), (</>))
import System.IO (IOMode (..), hFlush, withFile, hPutStr, hPutStrLn, hSetBinaryMode, stderr, stdin, stdout)
import System.Posix.Temp (mkdtemp)
import System.Process (CreateProcess (..), StdStream (..), proc, rawSystem, readProcessWithExitCode, waitForProcess, withCreateProcess)
import Control.Exception (bracket)

usage :: String
usage =
  unlines
    [ "usage: keelc new NAME"
    , "       keelc (check | run | asm | qemu | flash | stack) [FILE.kl] [-O0] [--verify-ir]"
    , "       keelc test [FILE.kl] [-k TEXT] [-O0] [--verify-ir]"
    , "       keelc build [FILE.kl] [-o OUT] [--target native|riscv64|riscv32|rp2350|x86_64] [-g] [-O0] [--verify-ir]"
    , "       keelc lsp"
    , "Without FILE.kl, keelc uses keel.project in the current directory."
    ]

data Target = Native | RiscV64 | RiscV32 | RP2350 | X86_64
  deriving (Eq)

-- | What to build: entry file, target, output path, debug info, optimize (@-O0@ disables), IR self-check.
data Job = Job {jobEntry :: FilePath, jobTarget :: Target, jobOut :: FilePath, jobDebug :: Bool, jobOpt :: Bool, jobVerify :: Bool}

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["new", name] -> newProject name
    ["lsp"] -> serve stdin stdout
    "test" : rest -> do
      let (only, rest') = case break (== "-k") rest of
            (before, _ : text : after) -> (text, before ++ after)
            _ -> ("", rest)
      when ("-k" `elem` rest') $ die "-k needs a text: keelc test [FILE.kl] -k TEXT"
      runTests only =<< jobFor rest'
    cmd : rest | cmd `elem` ["check", "run", "asm", "qemu", "flash", "build", "stack"] -> do
      job <- jobFor rest
      case cmd of
        "check" -> do
          tests <- orDie =<< loadTests (jobEntry job)
          let names = testsNames tests
          verdict <-
            if null names || testsMain tests
              then do
                (_, _, t, eff) <- loadChecked (jobVerify job) (jobEntry job)
                pure ("main : " ++ prettyTy t ++ (if null (prettyEff eff) then "" else " ! " ++ prettyEff eff))
              else pure (count (length names) "test")
          when (not (null names)) $ () <$ checkTests (jobVerify job) tests
          putStrLn ("ok: " ++ verdict)
        "run" -> do
          (sources, mono, t0, eff0) <- loadChecked (jobVerify job) (jobEntry job)
          (opt, _, _) <- orDie (showErr sources (compileFromMonoWith False (jobOpt job) (jobVerify job) mono t0 eff0))
          -- getc reads stdin's bytes, lazily: a program that reads nothing doesn't wait for input.
          -- putc writes bytes.
          hSetBinaryMode stdin True
          hSetBinaryMode stdout True
          input <- getContents
          let (outcome, output, written) = runProgramAt (wordOf (jobTarget job)) (Machine input readBytes True) opt
          putStr output
          -- The evaluator keeps written files to itself until the end (pure): save them now.
          forM_ (M.toList written) $ \(path, bytes) -> B.writeFile path (BC.pack bytes)
          case outcome of
            Done v -> putStrLn ("result: " ++ show v)
            Panicked msg -> hPutStrLn stderr ("panic: " ++ msg) >> exitWith (ExitFailure 101)
        "asm" -> do
          (opt, t) <- loadOptimized (jobDebug job) (jobOpt job) (jobVerify job) (jobEntry job)
          putStr =<< orDie (compileNativeMonoOpts (jobDebug job) (jobOpt job) True opt t)
        "qemu" -> do
          let xlen = if jobTarget job == RiscV32 then 32 else 64
          (tools, elf) <- buildRv (Virt xlen) (jobOpt job) (jobVerify job) (jobEntry job) (jobOut job)
          -- The terminal is the UART, both ways: firmware can read what you type (Ctrl-A x quits).
          exitWith =<< rawSystem (qemuFor tools xlen) (qemuArgs elf)
        "stack" -> stackReport job
        "flash" -> do
          (_, elf) <- buildRv Pico2 (jobOpt job) (jobVerify job) (jobEntry job) (jobOut job)
          picotool <- maybe (die "flashing needs picotool: brew install picotool") pure =<< findExecutable "picotool"
          -- -x: run it once loaded.
          exitWith =<< rawSystem picotool ["load", "-x", "-t", "elf", elf]
        _ -> case jobTarget job of
          Native -> build job
          RiscV64 -> () <$ buildRv (Virt 64) (jobOpt job) (jobVerify job) (jobEntry job) (jobOut job)
          RiscV32 -> () <$ buildRv (Virt 32) (jobOpt job) (jobVerify job) (jobEntry job) (jobOut job)
          RP2350 -> () <$ buildRv Pico2 (jobOpt job) (jobVerify job) (jobEntry job) (jobOut job)
          X86_64 -> buildX86 job
    _ -> die usage

-- | Arguments after the command: an optional file, -o OUT, --target T. Without a file, the
-- project in the current directory provides the defaults.
jobFor :: [String] -> IO Job
jobFor args = do
  let flags = ["-g", "-O0", "--verify-ir"]
      (file, out, target) = parseArgs (filter (`notElem` flags) args) (Nothing, Nothing, Nothing)
      debug = "-g" `elem` args
      opt = "-O0" `notElem` args
      verify = "--verify-ir" `elem` args
  base <- case file of
    Just f -> pure (Job f Native (dropExtension f) debug opt verify)
    Nothing -> do
      hasProject <- doesFileExist "keel.project"
      if not hasProject
        then die ("no FILE.kl given and no keel.project here\n" ++ usage)
        else do
          m <- readManifest "keel.project"
          let name = M.findWithDefault "main" "name" m
              target' = case M.lookup "target" m of
                Just "riscv64" -> RiscV64
                Just "riscv32" -> RiscV32
                Just "rp2350" -> RP2350
                Just "x86_64" -> X86_64
                _ -> Native
          pure (Job (M.findWithDefault "src/main.kl" "main" m) target' ("build" </> name) debug opt verify)
  t <- case target of
    Nothing -> pure (jobTarget base)
    Just "native" -> pure Native
    Just "riscv64" -> pure RiscV64
    Just "riscv32" -> pure RiscV32
    Just "rp2350" -> pure RP2350
    Just "x86_64" -> pure X86_64
    Just other -> die ("unknown target " ++ other ++ " (native, riscv64, riscv32, rp2350 or x86_64)")
  let job = base {jobTarget = t, jobOut = maybe (jobOut base) id out}
  createDirectoryIfMissing True (takeDirectory (jobOut job))
  pure job
  where
    parseArgs as acc@(f, o, t) = case as of
      [] -> acc
      "-o" : x : rest -> parseArgs rest (f, Just x, t)
      "--target" : x : rest -> parseArgs rest (f, o, Just x)
      x : rest -> parseArgs rest (Just x, o, t)

-- | keel.project: @key = value@ lines; @#@ starts a comment.
readManifest :: FilePath -> IO (M.Map String String)
readManifest path = do
  src <- readFile path
  pure $
    M.fromList
      [ (trim k, trim (drop 1 v))
      | l <- lines src
      , let l' = takeWhile (/= '#') l
      , let (k, v) = break (== '=') l'
      , not (null v)
      ]
  where
    trim = dropWhile isSpace . reverse . dropWhile isSpace . reverse

newProject :: String -> IO ()
newProject name = do
  exists <- doesDirectoryExist name
  if exists
    then die (name ++ " already exists")
    else do
      createDirectoryIfMissing True (name </> "src")
      writeFile (name </> "keel.project") (unlines ["name = " ++ name, "main = src/main.kl", "# native, or riscv64 or riscv32 for QEMU's virt board", "target = native"])
      writeFile (name </> "src" </> "main.kl") (unlines ["-- " ++ name, "", "main = println \"Hello from " ++ name ++ "!\""])
      writeFile (name </> ".gitignore") "build/\n"
      putStrLn ("created " ++ name ++ "/ (keel.project, src/main.kl); cd " ++ name ++ " && keelc run")

-- | Load the entry file with its imports, infer, and typecheck once (returning sources for
-- error messages, the checked monomorphic program, and @main@'s type and effects).
loadChecked :: Bool -> FilePath -> IO (M.Map FilePath String, Program, Ty, Eff)
loadChecked verify f = do
  (surface, sources) <- orDie =<< loadModules f
  core <- orDie (showErr sources (inferProgram surface))
  (mono, t, eff) <- orDie (showErr sources (typecheckWithOpts verify core))
  pure (sources, mono, t, eff)

-- | Load, typecheck, and optimize once, returning the checked optimized program and @main@'s type.
loadOptimized :: Bool -> Bool -> Bool -> FilePath -> IO (Program, Ty)
loadOptimized debug opt verify f = do
  (sources, mono, t0, eff0) <- loadChecked verify f
  (out, t, _) <- orDie (showErr sources (compileFromMonoWith debug opt verify mono t0 eff0))
  pure (out, t)

count :: Int -> String -> String
count n what = show n ++ " " ++ what ++ (if n == 1 then "" else "s")

-- | Infer and typecheck a file's tests, as 'loadChecked' does its main.
checkTests :: Bool -> Tests -> IO (Program, Ty, Eff)
checkTests verify tests = orDie (showErr (testsSources tests) (either (Left . testsError tests) Right (inferProgram (testsProgram tests) >>= typecheckWithOpts verify)))

-- | keelc test: one build, and one process per test, so a panic ends only its own test and
-- cells start afresh. A test passes when it is true in the evaluator and natively, with the
-- same output and no leak.
-- ponytail: no time limit, so a test that loops hangs the run; its name is the last printed.
runTests :: String -> Job -> IO ()
runTests only job = do
  when (jobTarget job `notElem` [Native]) $ die "keelc test runs natively: leave out --target"
  tests <- orDie =<< loadTests (jobEntry job)
  when (null (testsNames tests)) $ die (jobEntry job ++ " has no tests: test \"name\" = expression")
  let chosen = [(i, n) | (i, n) <- zip [0 ..] (testsNames tests), only `isInfixOf` n]
  when (null chosen) $ die ("no test's name contains " ++ show only)
  (mono, t0, eff0) <- checkTests (jobVerify job) tests
  (opt, t, _) <- orDie (showErr (testsSources tests) (compileFromMonoWith False (jobOpt job) (jobVerify job) mono t0 eff0))
  obj <- orDie (compileNativeMonoObjOpts False (jobOpt job) True opt t)
  tmp <- getTemporaryDirectory
  failed <- bracket (mkdtemp (tmp </> "keelc-test-")) removePathForcibly $ \dir -> do
    let exe = dir </> "tests"
    built <- buildNativeObj False obj exe
    either (\err -> hPutStr stderr err >> die "assembling or linking failed") pure built
    env' <- (("KEEL_STATS", "1") :) . filter ((/= "KEEL_STATS") . fst) <$> getEnvironment
    results <- forM chosen $ \(i, name) -> do
      putStr name >> hFlush stdout
      why <- runTest opt exe env' dir i
      putStrLn (maybe ": ok" (": FAIL: " ++) (fst <$> why))
      forM_ why $ \(_, output) -> forM_ (lines output) $ \l -> putStrLn ("  | " ++ l)
      pure (maybe 0 (const 1) why)
    pure (sum results :: Int)
  if failed == 0
    then putStrLn (count (length chosen) "test" ++ " passed")
    else putStrLn (show failed ++ " of " ++ count (length chosen) "test" ++ " failed") >> exitWith (ExitFailure 1)

-- | Why test @i@ fails, with its output; Nothing if it passes. The evaluator goes first: it
-- reads the files a test opens as they are before the native run writes any.
runTest :: Program -> FilePath -> [(String, String)] -> FilePath -> Int -> IO (Maybe (String, String))
runTest opt exe environment dir i = do
  let input = map toEnum [i `div` 256, i `mod` 256]
      (outcome, evalOut, _) = runProgramAt 64 (Machine input readBytes True) opt
      evalSays = case outcome of
        Done v -> show v
        Panicked msg -> "panic: " ++ msg
  _ <- evaluate (length evalSays + length evalOut)
  B.writeFile (dir </> "in") (BC.pack input)
  (code, out, err) <- capture
  let (nativeOut, nativeSays) = case code of
        ExitSuccess | (o, l) <- lastLine out, Just v <- stripPrefix "result: " l -> (o, v)
        ExitFailure 101 -> (out, "panic: " ++ concat (take 1 [m | l <- lines err, Just m <- [stripPrefix "panic: " l]]))
        ExitFailure n -> (out, "exit code " ++ show n)
        _ -> (out, "no result")
      panics s = take 7 s == "panic: "
      agree = evalOut == nativeOut && (evalSays == nativeSays || panics evalSays && panics nativeSays)
      leaked = code == ExitSuccess && not (" live=0" `isInfixOf` err)
  pure $
    if not agree
      then Just ("the evaluator and the native build differ, which is a keelc bug unless the test depends on timing or the network", "evaluator: " ++ evalSays ++ "\n" ++ evalOut ++ "native: " ++ nativeSays ++ "\n" ++ nativeOut)
      else if evalSays /= "true" then Just (evalSays, evalOut)
        else if leaked then Just ("memory leaked, which is a keelc bug", err) else Nothing
  where
    -- Bytes both ways, through files: no pipe to fill up, no encoding.
    capture = do
      let file n = dir </> n
      code <- withFile (file "in") ReadMode $ \hin -> withFile (file "out") WriteMode $ \hout -> withFile (file "err") WriteMode $ \herr ->
        withCreateProcess (proc exe []) {env = Just environment, std_in = UseHandle hin, std_out = UseHandle hout, std_err = UseHandle herr} (\_ _ _ p -> waitForProcess p)
      (,,) code <$> (BC.unpack <$> B.readFile (file "out")) <*> (BC.unpack <$> B.readFile (file "err"))
    -- Everything up to the last line, and that line.
    lastLine s = let (l, o) = break (== '\n') (drop 1 (reverse s)) in (reverse o, reverse l)

-- | With -g, cc turns the line table into DWARF and runs dsymutil (OUT.dSYM), so lldb can
-- break on and step through .kl lines.
build :: Job -> IO ()
build job = do
  let out = jobOut job
  -- Debug info names files by absolute path, so lldb finds them from anywhere.
  entry <- if jobDebug job then makeAbsolute (jobEntry job) else pure (jobEntry job)
  (opt, t) <- loadOptimized (jobDebug job) (jobOpt job) (jobVerify job) entry
  built <-
    if jobDebug job
      then do
        asm <- orDie (compileNativeMonoOpts True (jobOpt job) True opt t)
        let s = out <.> "s"
        writeFile s asm
        buildNative True s out
      else do
        obj <- orDie (compileNativeMonoObjOpts False (jobOpt job) True opt t)
        buildNativeObj False obj out
  case built of
    Right () -> putStrLn ("built " ++ out)
    Left err -> hPutStr stderr err >> die "assembling or linking failed"

-- | x86-64 Linux: write OUT.s; on such a machine, link it with gcc as well.
buildX86 :: Job -> IO ()
buildX86 job = do
  (opt, t) <- loadOptimized False (jobOpt job) (jobVerify job) (jobEntry job)
  asm <- orDie (compileX86Mono opt t)
  let out = jobOut job
      s = out <.> "s"
      (gcc, gccArgs) = linkCommand s out
  writeFile s asm
  if Info.os == "linux" && Info.arch == "x86_64"
    then do
      (code, _, err) <- readProcessWithExitCode gcc gccArgs ""
      case code of
        ExitSuccess -> putStrLn ("built " ++ out)
        ExitFailure _ -> hPutStr stderr err >> die "gcc failed"
    else putStrLn ("wrote " ++ s ++ "; on x86-64 Linux: " ++ unwords (uncurry (:) (linkCommand (takeFileName s) (takeFileName out))))

-- | The word size in bits that a target's usize has.
wordOf :: Target -> Int
wordOf t = if t `elem` [RiscV32, RP2350] then 32 else 64

buildRv :: Board -> Bool -> Bool -> FilePath -> FilePath -> IO (RiscVTools, FilePath)
buildRv board opt verify f out = do
  (optProg, t) <- loadOptimized False opt verify f
  asm <- orDie (compileRiscVMonoFor board optProg t)
  tools <- maybe (die "RISC-V needs Homebrew's llvm, lld and qemu: brew install llvm lld qemu") pure =<< findRiscVTools
  elf <- orDie =<< buildRiscV tools board out asm
  hPutStrLn stderr ("built " ++ elf ++ (case board of Virt n -> " (RV" ++ show n ++ ", QEMU virt)"; Pico2 -> " (RP2350, RISC-V)"))
  pure (tools, elf)

-- | keelc stack: bounds from the RISC-V assembly ("Keel.Stack"), for main, def interrupt (with
-- the trap entry's frame) and every !Recurse definition the optimizer kept as a function.
stackReport :: Job -> IO ()
stackReport job = do
  let board = case jobTarget job of
        RiscV32 -> Virt 32
        RP2350 -> Pico2
        _ -> Virt 64
  (sources, mono, t0, eff0) <- loadChecked (jobVerify job) (jobEntry job)
  (optProg@(Program decls _), t, _) <- orDie (showErr sources (compileFromMonoWith False (jobOpt job) (jobVerify job) mono t0 eff0))
  asm <- orDie (compileRiscVMonoFor board optProg t)
  -- Code without Alloc never runs the allocator or _keel_drop ("Keel.Stack").
  let withAlloc = stackBounds False asm
      noAlloc = stackBounds True asm
      boundsFor e = if allocE `S.member` e then withAlloc else noAlloc
      labels = labelNames asm
      byLabel = M.fromList [(l, n) | (n, l) <- M.toList labels]
      named l = M.findWithDefault l l byLabel
      noRecurse = [(f, lastRow ty) | Def f ty _ <- decls, f /= interruptDef, taskOf f == Nothing, recurseE `S.notMember` lastRow ty]
      shown b = case b of
        Bytes n p -> show n ++ "  " ++ foldr1 (\a c -> a ++ " → " ++ c) (map named p)
        Unbounded why -> "unbounded: " ++ why
      at' bs l = M.findWithDefault (Unbounded (l ++ " is missing")) l bs
      stack = stackBytes board
  putStrLn ("stack bounds in bytes, " ++ (case board of Virt n -> "RV" ++ show n; Pico2 -> "RP2350") ++ " (a handler's clauses count where its handle is):")
  forM_ noRecurse $ \(f, e) -> forM_ (M.lookup f labels) $ \l -> putStrLn ("  " ++ f ++ ": " ++ shown (at' (boundsFor e) l))
  let mainB = at' (boundsFor eff0) "_kf_main"
  putStrLn ("  main: " ++ shown mainB)
  -- Each task priority, and def interrupt, can nest once on the stack: a task is preempted
  -- only by a higher priority (or the interrupt), and the interrupt by nothing.
  let levels = length (S.fromList [p | Def f _ _ <- decls, Just (p, _, _) <- [taskOf f]]) + (if M.member interruptDef labels then 1 else 0)
  irq <-
    if levels == 0
      then pure (Just 0)
      else do
        let b = at' noAlloc "_keel_trap"
        putStrLn ("  a trap, with the handler it calls: " ++ shown b ++ (if levels > 1 then "; nested " ++ show levels ++ " deep" else ""))
        pure (case b of Bytes n _ -> Just (n * levels); _ -> Nothing)
  case (mainB, irq) of
    (_, Nothing) -> die "an interrupt or a task has no stack bound"
    (Bytes m _, Just i)
      | toInteger (m + i) > stack -> die ("main and an interrupt may use " ++ show (m + i) ++ " bytes, more than the " ++ show stack ++ "-byte stack")
      | otherwise -> putStrLn ("main and an interrupt: " ++ show (m + i) ++ " of " ++ show stack ++ " bytes")
    (Unbounded _, Just i)
      | toInteger i > stack -> die ("an interrupt may use " ++ show i ++ " bytes, more than the " ++ show stack ++ "-byte stack")
      | otherwise -> putStrLn ("main has no bound, so only the interrupt is checked: " ++ show i ++ " of " ++ show stack ++ " bytes")
  where
    lastRow ty = case ty of
      TForall _ _ b -> lastRow b
      TFun _ e r -> if isArrow r then lastRow r else e
      TLFun _ e r -> if isArrow r then lastRow r else e
      _ -> S.singleton recurseE
    isArrow ty = case ty of
      TFun {} -> True
      TLFun {} -> True
      _ -> False

-- | @file:line:col: error [Kind]: message@, then the source line with a caret under the column.
showErr :: M.Map FilePath String -> Either TypeError a -> Either String a
showErr sources = either (Left . render) Right
  where
    render (TypeError k msg pos) = case pos of
      Nothing -> "error [" ++ show k ++ "]: " ++ msg
      Just (f, l, c) ->
        let srcLine = case drop (l - 1) (lines (M.findWithDefault "" f sources)) of
              s : _ -> s
              [] -> ""
            gutter = show l ++ " | "
         in f ++ ":" ++ show l ++ ":" ++ show c ++ ": error [" ++ show k ++ "]: " ++ msg ++ "\n"
              ++ gutter ++ srcLine ++ "\n"
              ++ replicate (length gutter + c - 1) ' ' ++ "^"

-- | The files keelc run's programs can open, read when they open them.
-- ponytail: unsafePerformIO keeps the evaluator pure; a file changed while the program runs is
-- read as it is when opened, which is what fopen gives too.
readBytes :: FilePath -> Maybe String
readBytes path = unsafePerformIO $ do
  r <- try (B.readFile path)
  pure (either (\(_ :: IOException) -> Nothing) (Just . BC.unpack) r)
{-# NOINLINE readBytes #-}

orDie :: Either String a -> IO a
orDie = either die pure

die :: String -> IO a
die msg = hPutStrLn stderr msg >> exitWith (ExitFailure 1)
