# Testing Keel programs: proposal (draft, 2026-12-30)

Status: nothing in the compiler yet. The property-test design was prototyped by hand
([Prototype](#prototype)).

## The problem

`cabal test all` checks the compiler. Someone writing Keel has nothing like it: to test a
function they write a `main` that prints, and compare the output by eye. Yet Keel already has
the hard parts of a good test tool:

- **Mocks:** a driver performs `MMIO`, and `handle … with MMIO` decides what the device does.
- **A second opinion:** the evaluator and the native build must agree.
- **Leak checks:** `KEEL_STATS=1` reports `live=0` when every heap block was freed.

This proposal adds a `test` declaration, `keelc test`, and property tests with replay and
shrinking. Keel Core doesn't change, so neither do the Lean proofs.

## Step 1: `test` and `keelc test`

```
test "length of append" =
  length (append (Cons(1, box Nil)) (Cons(2, box Nil))) == 2
```

- **Syntax:** `test`, a string, `=`, an expression of type `Bool`. `test` is a keyword only at the
  start of a declaration, like `record` and `queue`. Names are unique within a file.
- **Effects:** a test may leave unhandled what `main` may on a hosted target. An unhandled `MMIO`
  operation panics there, so a forgotten mock fails the test.
- **Result:** `true` passes. `false` or a panic fails.
- **Other commands:** `check` checks tests too, so they can't go stale. `run`, `build` and the
  rest leave them out, so they cost a firmware image nothing.
- **Which tests run:** those of the file named, or of the project's `main`; not those of its
  imports. The file needs no `main`, so `keelc test std/map.kl` can test a library.

`keelc test [FILE.kl] [-k TEXT]` runs each test (`-k`: only those whose name contains TEXT) and
exits 1 if any fails:

```
ok    length of append
FAIL  checksum of an empty packet: false
FAIL  baud divisor: panic: arithmetic overflow
2 of 3 failed
```

**How it runs.** keelc replaces `main` with one that reads a test's number from the first four
bytes of input and evaluates that test. That gives one build for the whole file, and one process
per test, so a panic ends only its own test and cells start from their initial values each time.
Each test runs in the evaluator and natively. It passes when both say `true`, their output is the
same, and the native run ends with `live=0`. A disagreement is reported as a keelc bug, not a
failed test.

Programs using `Files`, `Net` or `Thread` can differ between the two for good reasons (timing,
ports), so a test with one of those effects runs only natively.

## Step 2: property tests

`std.test`, an ordinary Keel module:

```
effect Gen { draw : u32 => u32 }     -- draw(n): below n; draw(0): any u32

def property : forall 'e. (Unit ->{Gen, 'e} Bool) -> Unit ->{Input, Panic, 'e} Bool
```

```
import std.test

test "wait survives a slow device" = property (\u.
  (handle wait 0 with MMIO
    { read8 addr -> if draw(4) == 3 then 0 else 32    -- busy one time in four
    | read32 addr -> 0
    | write8 w -> ()
    | write32 w -> () }) < 3) ()
```

The mock draws its answers, so one test covers a device that is busy, slow or returns garbage.
Bigger generators (a list, one of several values) are functions that perform `Gen`.

**Random draws are input.** `property` handles `draw` by reading four bytes with `getc`; past the
end of input they are 0. The program is therefore a function of its input bytes, the *tape*, and
keelc does the rest from outside:

- **Repeating:** a test whose effects include `Input` runs on 100 random tapes (`--trials N`).
  Any other test runs once. Nothing in the compiler knows about `Gen`.
- **Shrinking:** after a failure, keelc looks for a simpler tape that still fails: first the
  shortest prefix, then each word made smaller by binary search, until nothing changes.
- **Replay:** a failure prints its tape, and `--replay TAPE` with `-k` runs exactly that case.

```
FAIL  wait survives a slow device: false (trial 56, shrunk)
      replay: keelc test uart.kl -k "wait survives" --replay c0000000c0000000c0000000
```

Trials and shrinking run natively, for speed; the evaluator then checks the shrunk case, or the
last trial if all passed. The seed is random and printed, and `--seed N` fixes it.

**Two rules for generators,** both learned from the prototype:

- **`draw` scales, it doesn't take a remainder.** `draw(n)` is `word * n / 2³²`, so a smaller word
  always gives a smaller draw. With `word % n`, halving a word gives an unrelated draw, and binary
  search gets lost.
- **0 is the simplest case.** Shrinking moves toward 0, so 0 should mean "nothing went wrong":
  write `if draw(4) == 3 then busy`, not `== 0`. This goes in the skill.

## Why not a runner written in Keel

It would call the property in a loop, keep the draws in cells, and shrink them there. But `Panic`
can't be handled (`core.md` §2.1), so the first overflow would end the runner, and overflow is
one of the failures most worth shrinking. Making `Panic` handleable would change Keel Core and
its proofs, and lose any linear values live at the panic. A process per trial needs neither.

## Prototype

`property` and two failing tests were written by hand in today's Keel, with a small script in
keelc's place, and run natively on the development Mac with three seeds each:

| Test | The bug | Found at trial | Shrunk to | Shrinking runs |
|---|---|---|---|---|
| driver under a mock drawing its answers | gives a wrong answer after 3 busy polls | 56, 1, 6 | `[3, 3, 3]` | about 200 |
| `x * x * x * x` on a `u32` below 1000 | overflows, so it panics | 4, 1, 2 | `[256]` | about 68 |

Both results are minimal: three busy polls, and the first `x` that overflows. Finding and
shrinking took at most 1.5 s, about 5 ms per run. Every run that didn't panic ended with
`live=0`.

The type of `property` above was accepted as written. The `test` syntax, the generated `main`,
running both engines and reading the tape from `--replay` were not prototyped.

## What changes

1. **Both parsers** (`Keel/Parser.hs`, `selfhost/parser.kl`), the tree both print, and the
   tree-sitter grammar.
2. **Checking:** `selfhost/check.kl` must reach the same verdict on tests as keelc.
3. **`app/keelc.hs`:** the `test` command: the generated `main`, tapes, shrinking, the report.
4. **`std/test.kl`:** `Gen` and `property`.
5. **Docs:** `surface.md` (syntax, command, `std.test`), and the skill, which should tell agents to
   write tests.

Step 1 is useful alone, so it lands first.

## Deferred

- **State local to a handler.** A mock keeps state in a `cell` today. That works, but a cell is
  global and holds only integers of up to 32 bits or a `usize`. Revisit if real tests outgrow it
  (`core.md` §3.7).
- **Tests on QEMU:** hosted runs come first; firmware logic is already testable with mocks.
- **Tests that expect a panic,** and showing both sides of a failed `==`.
- **Exhaustive model checking** of small state machines (queues, ceiling locks): a library later.
- **Coverage-guided generation:** the tape is bytes on stdin, which fuzzers already accept.

## Open questions

- **Tests that read input themselves** get random bytes and are repeated. That is right for a
  parser and wrong for a test that wants one fixed input. Is a pure function over an `Array u8`
  enough for the second kind?
- **Values in reports.** A tape replays a failure but doesn't show the values drawn. Should
  `property` print each draw when replaying, or is `out` in the test enough?

## Verification

- `test/testing/`: passing, false and panicking tests, a file without `main`, and a
  duplicate name, each with keelc's exact report.
- The two prototype tests, with fixed seeds, must shrink to `[3, 3, 3]` and `[256]`.
- A replayed tape gives the same outcome in the evaluator and natively.
- A program builds to the same assembly with its tests and without them.
- `cabal test all` passes, including the comparison of the two parsers.
