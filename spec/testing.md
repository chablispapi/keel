# Testing Keel programs (2026-12-30)

Status: both steps done (2026-12-30; `surface.md`, Tests). The [prototype](#prototype) came first.

## The problem

`cabal test all` checks the compiler. Someone writing Keel has nothing like it: to test a
function they write a `main` that prints, and compare the output by eye. Yet Keel already has
the hard parts of a good test tool:

- **Mocks:** a driver performs `MMIO`, and `handle … with MMIO` decides what the device does.
- **A second opinion:** the evaluator and the native build must agree.
- **Leak checks:** `KEEL_STATS=1` reports `live=0` when every heap block was freed.

This adds a `test` declaration, `keelc test`, and property tests with replay and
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
- **A run may take 10 s** in each engine. A longer one is reported as a failure, and isn't shrunk.

## Step 2: property tests (done)

`surface.md` describes `std.test`, an ordinary Keel module, and the options. How it works:

```
effect Gen { draw : u32 => u32 }     -- draw(n): below n; draw(0): any u32

def property : forall 'e. (Unit ->{Gen, 'e} Bool) -> Unit ->{Input, IO, Diverge, Panic, 'e} Bool
```

**Random draws are input.** `property` handles `draw` by reading four bytes with `getc`; past the
end of input they are 0. The program is therefore a function of its input bytes, the *tape*, and
keelc does the rest from outside (`runTest` in `app/keelc.hs`):

- **Repeating:** the first tape is empty, so every draw is 0. If that run doesn't look at the tape,
  no other tape can change it, and the test runs once. Otherwise it runs on random tapes, trial n's
  about n draws long. (The draft decided from the test's effects; this needs no compiler support.)
- **Showing the draws:** `property` prints each one, `drew 3`, and a test's output is shown only when
  it fails or is replayed. That is why its type has `IO` and `Diverge`. It also makes the comparison
  of the two engines cover the draws. Draws past the end of the tape aren't printed, so a loop that
  draws for ever can't fill the disk.
- **Shrinking:** after a failure, keelc looks for a simpler tape that still fails: the shortest
  prefix, then without each draw, then each draw made smaller by binary search, until nothing
  changes or 30 s have passed. A test that prints no `drew` read the input itself, and shrinks byte
  by byte. Shrinking a property's bytes one at a time gave 257 where 256 is the least that fails.
- **Replay:** a failure prints the command that runs exactly that case.

The evaluator runs the first trial, and the shrunk failure or the last trial. The others run
natively, for speed.

**Two rules for generators,** both learned from the prototype:

- **`draw` scales, it doesn't take a remainder.** `draw(n)` is `word * n / 2³²`, so a smaller word
  always gives a smaller draw. With `word % n`, halving a word gives an unrelated draw, and binary
  search gets lost.
- **0 is the simplest case.** Shrinking moves toward 0, so 0 should mean "nothing went wrong":
  write `if draw(4) == 3 then busy`, not `== 0`.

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

## Deferred

- **State local to a handler.** A mock keeps state in a `cell` today. That works, but a cell is
  global and holds only integers of up to 32 bits or a `usize`. Revisit if real tests outgrow it
  (`core.md` §3.7).
- **Tests on QEMU:** hosted runs come first; firmware logic is already testable with mocks.
- **Tests that expect a panic,** and showing both sides of a failed `==`.
- **Exhaustive model checking** of small state machines (queues, ceiling locks): a library later.
- **Coverage-guided generation:** the tape is bytes on stdin, which fuzzers already accept.

## Haskell tests and Keel tests

The Haskell suites (`cabal test all`) stay; Keel tests are added beside them, not in their place.

- **The Haskell suites test the compiler.** They check that bad programs are rejected with the
  right error, compare the evaluator with every target (RISC-V under QEMU and x86-64 too), and
  compare the self-hosted front end with keelc. A `test` can do none of that: it has to compile
  first, and runs only in the evaluator and natively. It is also compiled by the compiler under
  test, so a miscompiled `==` could make a broken test pass.
- **Keel tests are for code written in Keel:** the standard library, and the self-hosted compiler's
  own functions.
- **When the self-hosted compiler is the stable one,** the test programs and their expected results
  carry over; only the harness might need porting. The Haskell compiler is worth keeping even then,
  as an independent reference that must agree.

Next, not started: property tests for `std.map` ("after inserting a key, looking it up finds it")
and `std.string`, run by `cabal test all`. The existing `.kl` programs stay, since they also run on
RISC-V and x86-64.

## Decided (2026-12-30)

- **Tests that read input themselves** get random bytes and run many times, like any test with
  `Input`. That suits a parser. To test one fixed input, call a pure function over an `Array u8`.
- **Replaying prints the values drawn,** in order, since a tape alone is unreadable. The report of
  a shrunk failure includes them too.

## Verification

- Step 1: `test/testing/`, with keelc's exact reports (`testCommandChecks` in `test/Native.hs`);
  `selfhost/reject/test-*.kl`, on which both checkers agree; and the parser comparison.
- Step 2: `test/testing/property.kl` with a fixed seed: the two prototype tests must shrink to
  `[3, 3, 3]` and `[256]`, and replaying gives the same outcome in both engines.
