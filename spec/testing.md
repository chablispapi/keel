# Testing Keel programs: proposal (draft, 2026-12-30)

Status: step 1 done (2026-12-30; `surface.md`, Tests). Step 2 is a proposal, prototyped by hand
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

## Step 1: `test` and `keelc test` (done)

`surface.md` describes the syntax and the command. How it works:

- **One build, one process per test.** The loader replaces `main` with one that reads a test's
  number from the first two bytes of input and evaluates that test (`Modules.finalizeTests`).
- **The file's own `main` stays as the last branch,** never taken. The checks on interrupts, tasks
  and queues look at what `main` performs and calls, so they see the program as it is.
- **Both engines run every test,** those that use files, the network or threads too, as keelc's own
  suite does. (The draft ran those only natively.) A disagreement is reported as a keelc bug,
  unless the test depends on timing or the network.
- **No time limit yet:** a test that loops hangs the run. Its name is the last one printed.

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

- **Repeating:** a test whose own effects include `Input` runs on 100 random tapes (`--trials N`).
  Any other test runs once. Nothing in the compiler knows about `Gen`.
- **Shrinking:** after a failure, keelc looks for a simpler tape that still fails: first the
  shortest prefix, then each word made smaller by binary search, until nothing changes.
- **Replay:** a failure prints its tape, and `--replay TAPE` with `-k` runs exactly that case.

```
wait survives a slow device: FAIL: false (trial 56, shrunk)
      drew: 3 3 3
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

The type of `property` above was accepted as written. Reading the tape from `--replay` was not
prototyped.

## What step 2 changes

1. **`app/keelc.hs`:** tapes, shrinking, `--trials`, `--seed` and `--replay`. A tape follows the
   test's number on input.
2. **`std/test.kl`:** `Gen` and `property`.
3. **Docs:** `surface.md` and the skill.

## Deferred

- **State local to a handler.** A mock keeps state in a `cell` today. That works, but a cell is
  global and holds only integers of up to 32 bits or a `usize`. Revisit if real tests outgrow it
  (`core.md` §3.7).
- **Tests on QEMU:** hosted runs come first; firmware logic is already testable with mocks.
- **Tests that expect a panic,** and showing both sides of a failed `==`.
- **Exhaustive model checking** of small state machines (queues, ceiling locks): a library later.
- **Coverage-guided generation:** the tape is bytes on stdin, which fuzzers already accept.

## Decided (2026-12-30)

- **Tests that read input themselves** get random bytes and run many times, like any test with
  `Input`. That suits a parser. To test one fixed input, call a pure function over an `Array u8`.
- **Replaying prints the values drawn,** in order, since a tape alone is unreadable. The report of
  a shrunk failure includes them too.

## Verification

- Step 1: `test/testing/`, with keelc's exact reports (`testCommandChecks` in `test/Native.hs`);
  `selfhost/reject/test-*.kl`, on which both checkers agree; and the parser comparison.
- Step 2: the two prototype tests, with fixed seeds, must shrink to `[3, 3, 3]` and `[256]`, and a
  replayed tape must give the same outcome in the evaluator and natively.
