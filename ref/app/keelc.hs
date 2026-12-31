-- | keelc: the Keel compiler driver and build tool.
--
-- > keelc new NAME                 create a project: NAME/keel.project, NAME/src/main.kl
-- > keelc check [FILE.kl]          type-check, print main's type and effects
-- > keelc test  [FILE.kl] [-k TEXT] [--trials N] [--seed N] [--replay HEX]
-- >                                run the file's tests (those whose name contains TEXT) with
-- >                                the reference evaluator and natively; a test that reads
-- >                                input (a property, std.test) runs on N random inputs, or
-- >                                on the one given to --replay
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

import Control.Monad (foldM, forM, forM_, when)
import Data.Bits (shiftR, xor)
import Data.Char (digitToInt, intToDigit, isAlphaNum, isAscii, isDigit, isHexDigit, isSpace)
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.List (isInfixOf, isPrefixOf, stripPrefix)
import Data.Map.Strict qualified as M
import Data.Maybe (fromMaybe)
import Data.Word (Word64, Word8)
import GHC.Clock (getMonotonicTime, getMonotonicTimeNSec)
import Keel.AArch64 (compileNativeMonoObjOpts, compileNativeMonoOpts)
import Keel.Check (TypeError (..))
import Control.Exception (IOException, evaluate, try)
import Data.ByteString qualified as B
import Data.ByteString.Char8 qualified as BC
import Keel.Eval (Machine (..), Outcome (..), runProgramAt, showValue)
import System.IO.Unsafe (unsafeInterleaveIO, unsafePerformIO)
import System.Timeout (timeout)
import Text.Read (readMaybe)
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
    , "       keelc test [FILE.kl] [-k TEXT] [--trials N] [--seed N] [--replay HEX] [-O0] [--verify-ir]"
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
      (only, rest1) <- option "-k" "a text" Just rest
      (trials, rest2) <- option "--trials" "a number from 1" (\t -> readMaybe t >>= \n -> if n >= 1 then Just n else Nothing) rest1
      (seed, rest3) <- option "--seed" "a number" (\t -> if all isDigit t then fromInteger <$> readMaybe t else Nothing) rest2
      (replay, rest4) <- option "--replay" "the hex digits keelc test printed" fromHex rest3
      -- A small seed is easier to type back.
      fresh <- (`mod` 1000000) . (`div` 1000) <$> getMonotonicTimeNSec
      job <- jobFor rest4
      runTests (Plan (fromMaybe "" only) (fromMaybe 100 trials) (fromMaybe fresh seed) replay) job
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
            Done v -> putStrLn ("result: " ++ showValue (let Program ds _ = opt in ds) v)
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

-- | An option's value, if it is given, and the other arguments.
option :: String -> String -> (String -> Maybe a) -> [String] -> IO (Maybe a, [String])
option name what parse args = case break (== name) args of
  (_, []) -> pure (Nothing, args)
  (before, _ : v : after) | Just x <- parse v -> pure (Just x, before ++ after)
  _ -> die (name ++ " needs " ++ what)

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

-- | What @keelc test@ was asked: the text in the tests' names, how many trials, the seed, and
-- the input to replay.
data Plan = Plan {planOnly :: String, planTrials :: Int, planSeed :: Word64, planReplay :: Maybe [Word8]}

-- | keelc test: one build, and one process per run, so a panic ends only its own run and
-- cells start afresh. A test passes when it is true in the evaluator and natively, with the
-- same output and no leak.
runTests :: Plan -> Job -> IO ()
runTests plan job = do
  when (jobTarget job `notElem` [Native]) $ die "keelc test runs natively: leave out --target"
  tests <- orDie =<< loadTests (jobEntry job)
  when (null (testsNames tests)) $ die (jobEntry job ++ " has no tests: test \"name\" = expression")
  let only = planOnly plan
      named = [(i, n) | (i, n) <- zip [0 ..] (testsNames tests), only `isInfixOf` n]
      -- The command a failure prints has the test's whole name, which another's may contain.
      chosen = case planReplay plan of
        Just _ | whole@(_ : _) <- filter ((== only) . snd) named -> whole
        _ -> named
  when (null chosen) $ die ("no test's name contains " ++ show only)
  when (planReplay plan /= Nothing && length chosen > 1) $ die ("--replay runs one test, and " ++ show (length chosen) ++ " match: name it with -k")
  (mono, t0, eff0) <- checkTests (jobVerify job) tests
  (opt, t, _) <- orDie (showErr (testsSources tests) (compileFromMonoWith False (jobOpt job) (jobVerify job) mono t0 eff0))
  obj <- orDie (compileNativeMonoObjOpts False (jobOpt job) True opt t)
  tmp <- getTemporaryDirectory
  reports <- bracket (mkdtemp (tmp </> "keelc-test-")) removePathForcibly $ \dir -> do
    let exe = dir </> "tests"
    built <- buildNativeObj False obj exe
    either (\err -> hPutStr stderr err >> die "assembling or linking failed") pure built
    env' <- (("KEEL_STATS", "1") :) . filter ((/= "KEEL_STATS") . fst) <$> getEnvironment
    forM chosen $ \(i, name) -> do
      putStr name >> hFlush stdout
      r <- runTest plan (Engines opt exe env' dir i)
      putStrLn (maybe ": ok" (": FAIL: " ++) (failure r) ++ (if null (note r) then "" else " (" ++ note r ++ ")"))
      when (failure r /= Nothing || planReplay plan /= Nothing) $ forM_ (lines (output r)) $ \l -> putStrLn ("  | " ++ l)
      forM_ (if planReplay plan == Nothing && failure r /= Nothing then tape r else Nothing) $ \bytes ->
        putStrLn ("  replay: keelc test " ++ quoted (jobEntry job) ++ " -k " ++ quoted name ++ " --replay " ++ quoted (toHex bytes) ++ (if jobOpt job then "" else " -O0"))
      pure r
  let failed = length [() | r <- reports, failure r /= Nothing]
      total = count (length chosen) "test"
  putStrLn $
    (if failed == 0 then total ++ " passed" else show failed ++ " of " ++ total ++ " failed")
      ++ (if planReplay plan == Nothing && any ((/= Nothing) . tape) reports then " (seed " ++ show (planSeed plan) ++ ")" else "")
  when (failed /= 0) $ exitWith (ExitFailure 1)
  where
    -- For the shell: in single quotes unless it is plain.
    quoted s
      | not (null s), all (\c -> isAscii c && isAlphaNum c || c `elem` "/._-") s = s
      | otherwise = "'" ++ concatMap (\c -> if c == '\'' then "'\\''" else [c]) s ++ "'"

-- | How a test went: why it fails (Nothing: it passed), what it printed, how many trials that
-- took, and the input it read, if it read any.
data Report = Report {failure :: Maybe String, output :: String, note :: String, tape :: Maybe [Word8]}

-- | A test, ready to run: the program for the evaluator, its executable, the environment and
-- the directory for that, and the test's number.
data Engines = Engines Program FilePath [(String, String)] FilePath Int

-- | One test. What it reads after its number is the tape: random bytes, from which a property
-- (std.test) takes its draws. The first trial's tape is empty, so every draw is 0, the
-- simplest case. If that run doesn't look at the tape, no other tape can change it, and the
-- test runs once. Later trials run natively, for speed; the evaluator sees the last one too, or
-- the one that failed, once it is shrunk.
runTest :: Plan -> Engines -> IO Report
runTest plan engines@(Engines _ _ _ _ i) = case planReplay plan of
  Just bytes -> fst <$> runBoth engines bytes
  Nothing -> do
    (first, looked) <- runBoth engines []
    if not looked
      then pure first
      else if failure first /= Nothing
        then pure first {note = "trial 1, on empty input: every draw is 0", tape = Just []}
        else trials 2
  where
    -- Longer tapes later, so small cases come first.
    -- ponytail: at most 1 KiB, and draws past that are 0; lengthen it if a property needs more.
    tapeOf n
      | n == 1 = []
      | otherwise = take (min 1024 (4 * n) - fromIntegral (sum (take 1 rs) `mod` 4)) (concatMap bytesOf rs)
      where
        rs = randoms (planSeed plan + 1000003 * fromIntegral i + 7919 * fromIntegral n)
        bytesOf w = [fromIntegral (w `shiftR` s) | s <- [0, 8 .. 56]]
    trials n
      | n > planTrials plan = do
          (r, _) <- runBoth engines (tapeOf (n - 1))
          pure r {note = if failure r == Nothing then count (n - 1) "trial" else "trial " ++ show (n - 1), tape = Just (tapeOf (n - 1))}
      | otherwise = do
          r <- runNative timeLimit engines (tapeOf n)
          case nativeFailure r of
            Nothing -> trials (n + 1)
            -- Shrinking a run that hangs would wait for every shorter one that does.
            Just why | why == noResult -> pure (Report (Just why) (ranOut r) ("trial " ++ show n) (Just (tapeOf n)))
            Just why -> do
              -- property prints each draw.
              let piece = if any (isPrefixOf "drew ") (lines (ranOut r)) then 4 else 1
              small <- shrink engines piece (tapeOf n)
              (again, _) <- runBoth engines small
              let trial = "trial " ++ show n
              pure $ case failure again of
                Just _ -> again {note = trial ++ ", shrunk" ++ (if null small then " to empty input: every draw is 0" else ""), tape = Just small}
                Nothing -> Report (Just why) (ranOut r) (trial ++ "; it passed when run again") (Just (tapeOf n))

-- | A simpler tape on which the test still fails: the shortest prefix, without the pieces it
-- doesn't need, and the others as small as they go, until nothing changes. A piece is a draw's
-- four bytes, or one byte for a test that reads input itself. A run slower than a second counts as
-- passing, and after half a minute the simplest so far will do.
shrink :: Engines -> Int -> [Word8] -> IO [Word8]
shrink engines w start = do
  begun <- getMonotonicTime
  let fails t = do
        now <- getMonotonicTime
        if now - begun > 30 then pure False else do
          r <- runNative 1 engines t
          pure (maybe False (/= noResult) (nativeFailure r))
      firstOf t [] = pure t
      firstOf t (c : cs) = fails c >>= \f -> if f then pure c else firstOf t cs
      go t = do
        t1 <- remove 0 =<< firstOf t (map (`take` t) [0, w .. length t - 1])
        t' <- foldM lower t1 [0, w .. length t1 - 1]
        if t' == t then pure t else go t'
      remove at t
        | at >= length t = pure t
        | otherwise = do
            let shorter = take at t ++ drop (at + w) t
            f <- fails shorter
            if f then remove at shorter else remove (at + w) t
      lower t at = do
        let (before, rest) = splitAt at t
            (word, after) = splitAt w rest
            v = foldl (\a b -> a * 256 + toInteger b) 0 word
            with x = before ++ [fromInteger (x `div` 256 ^ k) | k <- reverse [0 .. length word - 1]] ++ after
            -- with hi fails; with lo doesn't.
            search lo hi
              | hi - lo <= 1 = pure (with hi)
              | otherwise = let m = (lo + hi) `div` 2 in fails (with m) >>= \f -> if f then search lo m else search m hi
        if v == 0 then pure t else do
          zero <- fails (with 0)
          -- v - 1 first: when v is already the least, that is all it takes to see it.
          below <- if zero then pure True else fails (with (v - 1))
          if zero then pure (with 0) else if below then search 0 (v - 1) else pure t
  go start

-- | A run's result (@true@, @panic: …@) and what it printed. ranStats is what the runtime
-- reported of a native one, or Nothing if it leaked nothing.
data Ran = Ran {ranSays, ranOut :: String, ranLeak :: Maybe String}

nativeFailure :: Ran -> Maybe String
nativeFailure r
  | ranSays r /= "true" = Just (ranSays r)
  | otherwise = "memory leaked, which is a keelc bug" <$ ranLeak r

-- | How long one run may take, in seconds.
timeLimit :: Int
timeLimit = 10

noResult :: String
noResult = "no result after " ++ show timeLimit ++ " s"

-- | Run a test on a tape in both engines, and say whether it looked at the tape. The evaluator
-- goes first: it reads the files a test opens as they are before the native run writes any.
runBoth :: Engines -> [Word8] -> IO (Report, Bool)
runBoth engines@(Engines opt _ _ _ i) bytes = do
  looked <- newIORef False
  rest <- unsafeInterleaveIO (writeIORef looked True >> pure (map (toEnum . fromIntegral) bytes))
  let (outcome, out, _) = runProgramAt 64 (Machine (map (toEnum . fromIntegral) (numberBytes i) ++ rest) readBytes True) opt
      says = case outcome of
        Done v -> showValue (let Program ds _ = opt in ds) v
        Panicked msg -> "panic: " ++ msg
  finished <- timeout (timeLimit * 1000000) (evaluate (length says + length out))
  native <- runNative timeLimit engines bytes
  let (evalSays, evalOut) = maybe (noResult, "") (const (says, out)) finished
      panics s = take 7 s == "panic: "
      hung = evalSays == noResult && ranSays native == noResult
      agree = hung || evalOut == ranOut native && (evalSays == ranSays native || panics evalSays && panics (ranSays native))
      report
        | hung = Report (Just noResult) (ranOut native) "" Nothing
        | not agree =
            Report
              (Just "the evaluator and the native build differ, which is a keelc bug unless the test depends on timing or the network")
              ("evaluator: " ++ evalSays ++ "\n" ++ evalOut ++ "native: " ++ ranSays native ++ "\n" ++ ranOut native)
              ""
              Nothing
        | evalSays /= "true" = Report (Just evalSays) evalOut "" Nothing
        | otherwise = Report (nativeFailure native) (fromMaybe evalOut (ranLeak native)) "" Nothing
  (,) report <$> readIORef looked

-- | The test's number, as the runner reads it (Keel.Modules).
numberBytes :: Int -> [Word8]
numberBytes i = [fromIntegral (i `div` 256), fromIntegral i]

-- | Run a test natively on a tape, for at most so many seconds.
runNative :: Int -> Engines -> [Word8] -> IO Ran
runNative limit (Engines _ exe environment dir i) bytes = do
  B.writeFile (file "in") (B.pack (numberBytes i ++ bytes))
  -- Bytes both ways, through files: no pipe to fill up, no encoding.
  code <- timeout (limit * 1000000) $
    withFile (file "in") ReadMode $ \hin -> withFile (file "out") WriteMode $ \hout -> withFile (file "err") WriteMode $ \herr ->
      withCreateProcess (proc exe []) {env = Just environment, std_in = UseHandle hin, std_out = UseHandle hout, std_err = UseHandle herr} (\_ _ _ p -> waitForProcess p)
  -- What a run that hangs printed may be huge: the start will do.
  out <- BC.unpack <$> (if code == Nothing then withFile (file "out") ReadMode (`B.hGet` 2000) else B.readFile (file "out"))
  err <- BC.unpack <$> B.readFile (file "err")
  pure $ case code of
    Nothing -> Ran noResult out Nothing
    Just ExitSuccess | (o, l) <- lastLine out, Just v <- stripPrefix "result: " l -> Ran v o (if " live=0" `isInfixOf` err then Nothing else Just err)
    Just (ExitFailure 101) -> Ran ("panic: " ++ concat (take 1 [m | l <- lines err, Just m <- [stripPrefix "panic: " l]])) out Nothing
    Just (ExitFailure n) -> Ran ("exit code " ++ show n) out Nothing
    Just ExitSuccess -> Ran "no result" out Nothing
  where
    file n = dir </> n
    -- Everything up to the last line, and that line.
    lastLine s = let (l, o) = break (== '\n') (drop 1 (reverse s)) in (reverse o, reverse l)

-- | An endless sequence from a seed (splitmix64).
randoms :: Word64 -> [Word64]
randoms = map mix . drop 1 . iterate (+ 0x9e3779b97f4a7c15)
  where
    mix a =
      let b = (a `xor` (a `shiftR` 30)) * 0xbf58476d1ce4e5b9
          c = (b `xor` (b `shiftR` 27)) * 0x94d049bb133111eb
       in c `xor` (c `shiftR` 31)

toHex :: [Word8] -> String
toHex = concatMap (\b -> [intToDigit (fromIntegral (b `div` 16)), intToDigit (fromIntegral (b `mod` 16))])

fromHex :: String -> Maybe [Word8]
fromHex s = case s of
  [] -> Just []
  a : b : rest | isHexDigit a, isHexDigit b -> (fromIntegral (digitToInt a * 16 + digitToInt b) :) <$> fromHex rest
  _ -> Nothing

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
