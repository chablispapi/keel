-- | Static stack bounds (spec/assurance.md, step 2), read off the RISC-V assembly the back end
-- emits, so the frames are the ones that run: every label starting with @_@ is a function; its
-- frame is the sum of its @sp@ decrements (an over-estimate when two paths each push); its
-- callees are the functions it calls or jumps to, by name or through a label inside one. A
-- function's bound is its frame plus its deepest callee's. Recursion, an @sp@ decrement inside
-- a loop (@_keel_drop@ descends into nested blocks that way) or an indirect call (a closure)
-- leaves no bound.
--
-- With @noAlloc@, for code whose type lacks @Alloc@ (spec/core.md §5): such code never holds a
-- heap block, so the allocator and @_keel_drop@ never run under it, and they count as nothing.
--
-- @_keel_perform@'s indirect call runs a clause of an enclosing @handle@. It isn't counted: the
-- clause runs on top of the stack where its @handle@ is, and the trap entry clears the handler
-- list, so inside @def interrupt@ it never runs.
module Keel.Stack (Bound (..), stackBounds, labelNames) where

import Data.Char (isDigit, isSpace)
import Data.List (isPrefixOf, maximumBy)
import Data.Map.Strict qualified as M
import Data.Ord (comparing)

-- | Bytes and the deepest path (labels), or why there is no bound.
data Bound = Bytes Int [String] | Unbounded String
  deriving (Eq, Show)

-- | A function: its frame in bytes, the functions it calls, and an indirect call if it has one.
data Fn = Fn {fnFrame :: Int, fnCalls :: [String], fnIndirect :: Bool, fnLoopPush :: Bool}

-- | Every function's bound, by label.
stackBounds :: Bool -> String -> M.Map String Bound
stackBounds noAlloc asm = memo
  where
    fns = M.fromList (functions asm)
    memo = M.mapWithKey (\l _ -> bound [l] l) fns
    bound path l = case M.lookup l fns of
      Nothing -> Bytes 0 [l] -- not in this file (none are, for a whole program)
      Just _ | noAlloc, l `elem` allocator -> Bytes 0 []
      Just f
        | fnIndirect f -> Unbounded (l ++ " makes an indirect call (a closure)")
        | fnLoopPush f -> Unbounded (l ++ " grows the stack in a loop")
        | otherwise ->
            let subs = [if c `elem` path then Unbounded (cycleMsg (reverse (c : path))) else bound (c : path) c | c <- fnCalls f]
             in case [u | u@Unbounded {} <- subs] of
                  u : _ -> u
                  [] ->
                    let deepest = if null subs then Bytes 0 [] else maximumBy (comparing bytes) subs
                     in case deepest of
                          Bytes n p -> Bytes (fnFrame f + n) (l : p)
                          u -> u
    allocator = ["_keel_alloc", "_keel_array_alloc", "_keel_drop", "_keel_free_block"]
    bytes (Bytes n _) = n
    bytes _ = 0
    cycleMsg cyc = "recursion: " ++ arrows cyc
    arrows = foldr1 (\a b -> a ++ " → " ++ b)

-- | Keel functions' labels by definition name, from the comment the back end puts after each
-- (@_kf_3:  # sumTo/3@).
labelNames :: String -> M.Map String String
labelNames asm =
  M.fromList
    [ (takeWhile (/= '/') (dropWhile isSpace (drop 1 c)), l)
    | ln <- lines asm
    , "_kf_" `isPrefixOf` ln
    , let (l, rest) = break (== ':') ln
    , let c = dropWhile (/= '#') rest
    , not (null c)
    ]

functions :: String -> [(String, Fn)]
functions asm = [(name, scan name body) | (name, body) <- regions]
  where
    regions = go (lines asm)
    go ls = case dropWhile (not . isGlobal) ls of
      [] -> []
      l : rest ->
        let (body, more) = break isGlobal rest
         in (labelOf l, body) : go more
    isGlobal l = "_" `isPrefixOf` l && isLabel l
    isLabel l = case l of
      c : _ -> not (isSpace c) && ':' `elem` takeWhile (not . isSpace) l
      [] -> False
    labelOf = takeWhile (/= ':')
    -- Local labels (.L…, L_kf_3_loop) by the function they sit in.
    owner = M.fromList [(labelOf l, name) | (name, body) <- regions, l <- body, isLabel l]
    scan name body =
      let -- Labels and instructions in order, instructions as words.
          items = [if isLabel l then Left (labelOf l) else Right (words (map (\c -> if c == ',' then ' ' else c) (takeWhile (/= '#') l))) | l <- body, isLabel l || "\t" `isPrefixOf` l]
          ins = [i | Right i <- items]
          at = M.fromList [(lb, k) | (k, Left lb) <- zip [0 :: Int ..] items]
          decs = [(k, n) | (k, prev, Right i) <- zip3 [0 ..] (Left "" : items) items, n <- dec (either (const []) id prev) i]
          -- A jump back to a label at or before a decrement, from at or after it: a loop that pushes.
          backs = [(t, k) | (k, Right i) <- zip [0 ..] items, lb <- jumpTarget i, not (global lb), Just t <- [M.lookup lb at], t <= k]
          loopPush = or [t <= d && d <= k | (t, k) <- backs, (d, _) <- decs]
          targets = [t | i <- ins, lb <- jumpTarget i, t <- callee lb]
       in Fn (sum (map snd decs)) (dedup targets) (name /= "_keel_perform" && any isIndirect ins) loopPush
      where
        callee lb
          | global lb = [lb]
          | Just o <- M.lookup lb owner, o /= name = [o]
          | otherwise = []
    dec prev i = case i of
      ["addi", "sp", "sp", '-' : n] | all isDigit n -> [read n]
      ["sub", "sp", "sp", r] | ["li", r', n] <- prev, r == r', all isDigit n -> [read n]
      _ -> []
    jumpTarget i = case i of
      [op, t] | op `elem` ["call", "tail", "j", "jal"] -> [t]
      ["jal", "ra", t] -> [t]
      op : args@(_ : _) | "b" `isPrefixOf` op -> [last args]
      _ -> []
    isIndirect i = case i of
      "jalr" : _ -> True
      _ -> False
    global t = "_" `isPrefixOf` t
    dedup = M.keys . M.fromList . map (\x -> (x, ()))
