-- | Runs the examples of spec/core.md (test/Cases.hs) through the reference pipeline.
module Main (main) where

import Cases
import Control.Monad (unless)
import Keel.Check
import Keel.Elab
import Keel.Eval
import Keel.Infer (inferProgram)
import Keel.Mono
import Keel.Parser (parseProgram)
import System.Exit (exitFailure)

-- Runner --------------------------------------------------------------------------------

main :: IO ()
main = do
  let failures = concatMap run cases ++ concatMap located positionCases
      total = length cases + length positionCases
  mapM_ putStrLn failures
  putStrLn (show (total - length failures) ++ "/" ++ show total ++ " passed")
  unless (null failures) exitFailure
  where
    -- Source programs whose error must be reported with this kind at this line and column.
    located (name, src, k, pos) = case parseProgram name src of
      Left e -> [failMsg name ("parse error: " ++ e)]
      Right surface -> case inferProgram surface >>= compile of
        Left (TypeError k' _ pos')
          | k' == k && fmap (\(_, l, c) -> (l, c)) pos' == Just pos -> []
          | otherwise -> [failMsg name ("got " ++ show k' ++ " at " ++ show pos' ++ ", expected " ++ show k ++ " at " ++ show pos)]
        Right _ -> [failMsg name "accepted"]
    run (name, prog, expect) = case (compile prog, expect) of
      (Left (TypeError k _ _), Rejects k') -> [failMsg name ("expected " ++ show k' ++ ", got " ++ show k) | k /= k']
      (Left e, _) -> [failMsg name ("unexpected rejection: " ++ show e)]
      (Right t, Rejects k) -> [failMsg name ("expected " ++ show k ++ ", but accepted at " ++ show t)]
      (Right mono, _) ->
        let got = evalProgram (elaborate prog)
         in [failMsg name "monomorphized program still has type variables" | not (isClosed mono)]
              ++ [failMsg name ("monomorphization changed the result: " ++ show (evalProgram mono)) | evalProgram mono /= got]
              ++ case (got, expect) of
                ((Done v, tr), Gives v' tr') | v == v' && tr == render tr' -> []
                ((Panicked _, tr), Panics tr') | tr == render tr' -> []
                _ -> [failMsg name ("got " ++ show got)]
    failMsg name msg = "FAIL " ++ name ++ ": " ++ msg

-- | The output text of a list of @out@ values.
render :: [Integer] -> String
render = concatMap (\n -> show n ++ "\n")

positionCases :: [(String, String, ErrKind, (Int, Int))]
positionCases =
  [ ( "position: linear value used twice"
    , unlines
        [ "linear data Token = Token"
        , "def consume : Token -> i64 = \\t. case t of { Token -> 1 }"
        , "def twice : Token -> i64 ="
        , "  \\t. consume t + consume t"
        , "main = twice Token"
        ]
    , Duplicate
    , (4, 7)
    )
  , ("position: effect missing from a signature", "def inc : i64 -> i64 = \\n. n + 1\nmain = inc 41\n", EffectMismatch, (1, 24))
  , ("position: !Alloc and a pair", "def f : i64 ->{!Alloc} (i64, i64) = \\n. (n, n)\nmain = f 1\n", EffectMismatch, (1, 37))
  , ("position: !Alloc calling an allocating function", "def g : i64 -> i64 = \\n. n\ndef f : i64 ->{!Alloc} i64 = \\n. g n\nmain = f 1\n", EffectMismatch, (2, 30))
  , ("position: !Alloc and a partial application", "def add : i64 -> i64 ->{Panic, !Alloc} i64 = \\a b. a + b\ndef f : i64 ->{Panic, !Alloc} i64 = \\n. let h = add n in h 1\nmain = f 1\n", EffectMismatch, (2, 49))
  , ("position: an interrupt handler that may allocate", "def interrupt : usize -> Unit = \\c. ()\nmain = 0\n", Mismatch, (1, 33))
  , ("position: an interrupt handler with effects main lacks", "def interrupt : usize ->{IO, !Alloc, !Recurse} Unit = \\c. out(1)\nmain = 0\n", Unhandled, (1, 55))
  , ( "position: a handler that would catch its caller's operations"
    , unlines
        [ "effect Log { log : i64 => Unit }"
        , "def quiet : forall 'e. (Unit ->{'e} i64) ->{'e} i64 ="
        , "  \\f. handle (log(100); f ()) with Log { log x -> () }"
        , "main = handle quiet (\\u. log(7); 1) with Log { log x -> out(x) }"
        ]
    , Unhandled
    , (3, 25)
    )
  , ("position: recursion on the same argument", "data L = N | C(i64, Box L)\ndef f : L -> i64 = \\xs. f xs\nmain = 0\n", EffectMismatch, (2, 20))
  , ("position: a cell used as a value", "cell n : u32\nmain = n + 1\n", Mismatch, (2, 8))
  , ("position: !Alloc on an early arrow", "def add : i64 ->{!Alloc} i64 ->{Panic} i64 = \\a b. a + b\nmain = add 1 2\n", EffectMismatch, (1, 46))
  , ( "position: alias conflict mut/mut"
    , "def swap : &mut i64 -> &mut i64 -> Unit = \\&mut a &mut b. let t = a in a := b; b := t\nmain = var x = 1 in swap (&mut x) (&mut x); x\n"
    , AliasConflict
    , (2, 21)
    )
  , ( "position: alias conflict mut/read"
    , "def addMut : &mut i64 -> &i64 ->{Panic} Unit = \\&mut a &b. a := a + b\nmain = var x = 1 in addMut (&mut x) (&x); x\n"
    , AliasConflict
    , (2, 21)
    )
  , ( "position: alias conflict mut/val"
    , "def addVal : &mut i64 -> i64 ->{Panic} Unit = \\&mut a b. a := a + b\nmain = var x = 1 in addVal (&mut x) x; x\n"
    , AliasConflict
    , (2, 21)
    )
  , ( "position: partial application of ref def"
    , "def swap : &mut i64 -> &mut i64 -> Unit = \\&mut a &mut b. let t = a in a := b; b := t\nmain = var x = 1 in let g = swap (&mut x) in x\n"
    , RefEscape
    , (2, 29)
    )
  , ("position: % on f64", "def f : f64 -> f64 = \\x. x % 2.0\nmain = 0\n", Mismatch, (1, 26))
  , ("position: +% on f64", "def f : f64 -> f64 = \\x. x +% 1.0\nmain = 0\n", Mismatch, (1, 26))
  , ("position: a bit operation on f64", "def f : f64 -> f64 = \\x. x land 1.0\nmain = 0\n", Mismatch, (1, 26))
  , ("position: an integer literal as f64", "def f : f64 -> f64 = \\x. x + 1\nmain = 0\n", Mismatch, (1, 30))
  , ("position: f64 converted to f64", "def f : f64 -> f64 = \\x. x as f64\nmain = 0\n", Mismatch, (1, 26))
  , ("position: integer used as a condition", "main =\n  let x = 5 in\n  if x then 1 else 2\n", Mismatch, (3, 6))
  , ( "position: reference captured by a closure"
    , "main = var x = 1 in let g = \\u. x in g ()\n"
    , PlaceCapture
    , (1, 33)
    )
  , ( "position: range overflow in addition"
    , "type Altitude = u16 in 0 .. 50000\ndef bad : Altitude -> Altitude ->{!Alloc} u16 = \\a b. a + b\nmain = bad 1 2\n"
    , EffectMismatch
    , (2, 55)
    )
  , ( "position: range conversion can fail"
    , "type Altitude = u16 in 0 .. 50000\ndef bad : u16 ->{!Alloc} Altitude = \\x. x as Altitude\nmain = (bad 1) as u16\n"
    , EffectMismatch
    , (2, 41)
    )
  , ( "position: range literal out of bounds"
    , "type Altitude = u16 in 0 .. 50000\ndef use : Altitude ->{!Alloc} u16 = \\a. a as u16\nmain = use 50001\n"
    , Mismatch
    , (3, 8)
    )
  , ( "position: range cell index out of bounds"
    , "type BadIdx = usize in 0 .. 4\ncell buf : [u8; 4]\ndef bad : BadIdx ->{Shared, !Alloc} u8 = \\i. getAt(buf, i)\nmain = bad 0\n"
    , EffectMismatch
    , (3, 46)
    )
  ]
