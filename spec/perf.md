# Keel native performance (M4)

Benchmarks are in `ref/bench/` and run with `ref/bench/run.sh`. It builds each program for ARM64
with `keelc` and reports the best of 5 wall-clock runs on the development Mac (Apple Silicon).
Every number is a full process run: startup, the computation, and freeing the heap.

For a fresh comparison against strict Haskell ports of these five workloads and the
larger sum/tree/binary-trees workloads, see [Keel vs Haskell](../ref/bench/haskell/results.md)
(runner, compiler flags, raw samples, and allocation caveats included).

| Benchmark | What it stresses | M3 | + known-arity calls | + register allocation | + specialization on dictionaries | + on functions | Speedup |
|---|---|---|---|---|---|---|---|
| `loop` | 200M iterations of a two-parameter tail-recursive loop | 1566 ms | 635 ms | 354 ms | 355 ms | 355 ms | 4.4× |
| `sort` | two insertion sorts of 3,000 elements, dictionary passing | 507 ms | 206 ms | 218 ms | 151 ms | 153 ms | 3.3× |
| `churn` | 10M pair allocations and frees | 113 ms | 77 ms | 66 ms | 66 ms | 66 ms | 1.7× |
| `map` | 1,000 in-place maps over 1,000 elements | 24 ms | 18 ms | 18 ms | 18 ms | 16 ms | 1.5× |
| `fib` | fib 32: about 7M non-tail calls | 20.7 ms | 19.1 ms | 16.7 ms | 17.3 ms | 16.2 ms | 1.3× |

These are historical measurements. Constructor elimination now removes the pair in `churn`
entirely: its current generated loop allocates no blocks.

## Full-field constructor reuse (AArch64, 2026-10-22)

When a `case` proves a constructor's layout and `DropReuse` transfers every pointer field,
the AArch64 emitter now tests the reference count inline. A unique parent becomes a reuse
token without calling `_keel_drop_reuse` or walking its children. Shared and immortal parents,
zero counts, unknown layouts and partial transfers retain the existing helper path. Header
fields, arena behavior and all allocator counters are preserved. This is instruction selection
only; Core optimizations, ownership inference, calling conventions and other targets are unchanged.

Paired baseline/candidate runs use the same compiler with only this specialization disabled
or enabled. After warmups, the runner alternates execution order for 15 repetitions, checks
every output and exit status, and compares allocator counters in separate untimed runs.
Numbers below are median full-process wall times, including `/usr/bin/time -l` launch overhead;
compilation and linking are excluded. Timing runs have `KEEL_STATS` unset, although both runtimes
still maintain their usual counters. Tests were finished before timing began.

| Workload | Helper baseline (ms) | Inline reuse (ms) | Baseline / candidate |
|---|---:|---:|---:|
| `loop` | 141.73 | 141.17 | 1.004× |
| `sort` | 93.97 | 84.20 | 1.116× |
| `churn` | 11.61 | 11.94 | 0.973× |
| `map` | 14.80 | 14.60 | 1.013× |
| `fib` | 26.45 | 25.82 | 1.024× |
| `sum-medium` | 86.66 | 85.28 | 1.016× |
| `tree-medium` | 48.55 | 48.99 | 0.991× |
| `bintrees-medium` | 105.34 | 105.39 | 1.000× |
| `sum-large` | 668.42 | 639.63 | 1.045× |
| `tree-large` | 704.07 | 724.45 | 0.972× |
| `bintrees-large` | 510.67 | 495.22 | 1.031× |

An independent 25-repetition run confirmed `sort` at 97.25 → 88.76 ms (1.096×), and `map`
at 15.14 → 14.76 ms (1.026×). The sort improvement repeats; the small map improvement is
less conclusive. All other workloads have no eligible reuse sites, so their timing differences
should not be attributed to this optimization. No measured slowdown exceeded 3%.

Every workload retained exactly the same allocation/recycle/reuse/free counts and ended with
`live=0`. Peak RSS was effectively unchanged (raw samples below). Sort's text section grew
from 5,480 to 5,672 bytes; map's grew from 3,860 to 3,908 bytes. Slow-path helper calls remain
in the assembly, guarded by the inline uniqueness check; the unique path contains no call.

Reproduce from the repository root on an AArch64 Mac:

```sh
cd ref
cabal build keelc
cd ..
python3 ref/bench/reuse.py --output /tmp/keel-reuse.json
python3 ref/bench/reuse.py --reps 25 --only sort,map --output /tmp/keel-reuse-confirmation.json
```

[Full raw results](../ref/bench/reuse-results.json) and
[confirmation results](../ref/bench/reuse-confirmation.json) include source revision/diff identity,
toolchain, all samples, peak RSS, code sizes and allocator counters. The Haskell entrypoint
`compileNativeWithReuse debug enabled` provides the comparison switch without a new CLI flag.
Native differential tests compare both emitted code and optimized Core against the original
elaborated program; focused tests also check helper equivalence and zero/immortal headers.
Validation: `cabal test core native --test-show-details=direct` passed 84 core, 209 native
and 115 RISC-V cases. Native coverage includes debug builds. The focused `x86Failures`
harness subsequently passed all 114 x86-64 cases with `KEEL_X86_HOST=chablis@192.168.0.167`,
checking outputs, panic results and zero live blocks on successful runs.

## What changed

**Known-arity calls (uncurrying).** A top-level definition `def f = \x y. …` gets a second entry
point that takes all its parameters in registers (`x1`–`x7`, `a1`–`a7` on RISC-V). A call that
supplies all of them, `f a b`, goes straight there. Before, `f a` built a closure on the heap,
the call consumed it, and reference counting freed it, on every iteration of `loop`. The curried
entry point remains for partial applications and for `f` passed as a value. Evaluation order is
unchanged: applying only some arguments has no effect besides building a closure.

**Register allocation.** Callee-saved registers (`x19`–`x28`, `s1`–`s11`), saved in the
prologue and restored before each return or tail call, assigned by colouring the interference
graph: variables live at the same time get different registers, so two that never are can
share one. Most-used variables are coloured first, and an argument of a self tail call prefers
its parameter's register; the jump back then moves the arguments into the parameters as one
parallel move, usually none at all. The rest stay in stack slots. Every callee
preserves these registers (Keel functions save what they use; the runtime and the C library
never touch them), so values survive calls without spilling around each one.

**Specialization and inlining** (`ref/src/Keel/Opt.hs`, after monomorphization). A call that
passes a top-level `cocase` constant, such as `sort ascending xs`, uses a copy of the function
with that parameter replaced by the constant; recursive calls pass it along and reach the same
copy. Then an observation of a known constant (`ascending.lt`) is replaced by its branch, small
non-recursive definitions are inlined, `(λx. b) a` becomes `let x = a in b`, and unreachable
definitions are removed. Top-level functions are constants too, and a closed λ argument is
first lifted to a top-level definition, so `map (\x. x + 1) xs` becomes a copy of `map` with the
addition inlined: `map[i64; i64; {Panic}]{0=lam'0}`, with no closure call per element. For
`sort` this leaves `sort[i64]{0=ascending}` and
`insert[i64]{0=ascending}` comparing with a plain `<`: the dictionary is gone at run time, which
is what notes.md §16 promised for explicit dictionaries + monomorphization. The optimized program
is type-checked again, and the test runner checks it computes the same result as the
unoptimized one on every test.

**Handler elimination** (`unhandle` in `ref/src/Keel/Opt.hs`). After inlining, a `handle`
whose operations are all in sight is replaced by its clauses: it goes through `let`, `if`,
`case` and the arguments of strict operations to each operation it handles, which becomes a
copy of its clause (at most 8), and is dropped around code that can't perform its label.
These are the rules (handle.let), (handle.do) and (handle.v) of Sieczkowski, Pyzik and
Biernacki (JFP 2026), proven to preserve observational equivalence; Keel's clauses resume in
tail position, so the return clause is the identity. It is all or nothing: a handler still
needed anywhere (an operation reached through a call it can't see into) stays as it was, so a
clause never has to skip the handler it came from. A handler costs a frame and a closure per
clause, so `test/opt/handlers.kl` goes from 4 allocations to none. Handlers around recursive
functions, such as `handle average 4 0 with Sensor`, stay: that needs a copy of the function
specialized on the handler.

**Specialization on capturing λs** (`liftClosed` and `specialize` in `ref/src/Keel/Opt.hs`).
A λ argument that captures locals, `map (\x. x + k) xs`, is lifted to `lam'n = \k. \x. x + k`
and passed as the partial application `lam'n k`; the call then uses
`map{0=lam'n/1}`, a copy that takes `k` as a parameter in place of `f` and calls `lam'n k x`
directly, which the inliner removes. This happens only when the copy's parameter is only called
or passed along to the same position of a recursive call, so the copy never builds the closure
it replaces. A function the elaborator names before effectful arguments (`let a = map in a …`)
is now seen through, which also lets closed effectful λs specialize. `closure` (`map.kl` adding
each iteration's `k`): 12.8 → 10.9 ms (1.17×, median of 15 alternating runs), and one closure
per map fewer. The other benchmarks compile to identical assembly.

**Packed child references** (all back ends, `dataLayoutKey` in `ref/src/Keel/Lower.hs`). A
constructor with two or more pointer fields stores them as 4-byte offsets from its block
(spec/memory.md), read with `ldrsw` + `add`. `tree` at depth 24: 514 → 386 MB, Goose's
footprint, and 652 → 606 ms (median of 15 alternating runs); `bintrees` at 19: 26 → 18 MB,
same time. Making nodes 8 bytes larger had cost `tree` 19%, so the decoding takes back part
of the gain. The microbenchmarks have one pointer per cell and are unchanged. On x86-64 (the
Celeron N4020): `tree` 3353 → 3125 ms and 514 → 388 MB, `bintrees` 1411 → 1349 ms and
26 → 20 MB (median of 7).

**Range analysis** (`ref/src/Keel/Range.hs`, on the lowered IR, both back ends). It tracks
intervals of integers and the relations `≤`, `<`, `≠` between variables, constants and array
lengths, from arithmetic and from the branches of comparisons. A function called only directly
gets parameter invariants: candidates (`0 ≤ p`, `p ≤ k` or `k ≤ p` for a constant it compares
`p` with, `p ≤ length q`) that every call proves, found by dropping the ones some call can't
prove until the rest hold. A checked `+ - *` whose result fits its type becomes a plain one,
and `array.get xs i` with `0 ≤ i < length xs` reads without the bounds check. In the `sum`
benchmark's loop this removes `i + 1`'s check and the bounds check; `acc + x` stays checked,
since nothing bounds the elements. No measurable speedup (the checks were never-taken branches
next to `adds`); fewer checks matter once loops are vectorized.

**Vectorized reductions** (AArch64 only, `vectorLoop` in `ref/src/Keel/AArch64.hs`). A loop of
the shape `f … xs i acc = if i == length xs then … else f … xs (i + 1) (acc + e)`, where `e` is
computed from `get xs i` (unchecked, by range analysis), unchanged parameters and constants with
64-bit `land lor lxor +% -%`, first runs four elements at a time in NEON registers, then the
scalar loop does the rest. For a checked `acc + e`, the vector result is kept only if every `e`
was ≥ 0 and no lane overflowed; the sum then only grows, so adding the lanes to `acc` with
checked adds panics exactly when the scalar loop would. Otherwise the scalar loop redoes those
elements, which is unobservable because the loop is pure. `sum` 0.64×; on an array that fits
in cache, the scan is 3.4× faster.

**Array growth** (AArch64). `array.push` on a full array that is unique and ends at the bump
pointer (nothing allocated after it) extends the block where it is instead of copying it into
one twice the size, which also leaves no old copy behind; a push with room in a unique array
stores without calling the runtime. `sum` 0.73× and half the memory; at 128M elements 4× faster.
RISC-V still copies.

**Narrow fields in the header** (both back ends, `spec/memory.md`). The header keeps the count and
a layout id in its low half; a data block's first field of at most 32 bits goes in the high
half, so `Leaf(i32)` is 8 bytes and `Node(i32, Box T, Box T)` 24 (was 16 and 32). `tree` at
depth 24 needs 513 MB instead of 768. That alone didn't change its time: the time was in calls
and in freeing 32M blocks one by one. Saving callee-saved registers in pairs (`stp`/`ldp`),
widening conversions as moves and letting a `case`'s last branch fall through gave 0.91×; the
port now keeps its tree in an `arena` (as Goose keeps its in one pool), 0.79× more. Reading the
layout costs one instruction more per `case` than the old tag byte (`map` 1.03×).

**4-byte array elements** (both back ends). `Array i32` (and `u32`, `u8`, `Bool`, …) stores
4 bytes per element, read sign- or zero-extended; the vectorized reduction loads eight such
elements per iteration and widens them to 64-bit lanes (`sxtl`/`uxtl`). `sum` ported to `i32`
elements: peak memory equal to Goose's (63 MB at 16M), 0.96× the time: what is left is
building the array (each push stores the length that the next one loads). Also: shifts by a
constant, division by a constant other than 0 and -1, and narrowing conversions are one or
two instructions with no checks.

Both back ends (ARM64 and RISC-V) share the allocation (`allocate` in `ref/src/Keel/AArch64.hs`),
and the full test suite passes on both after each step.

## Where the time still goes

- **Arguments that aren't constants**: specialization fires for top-level cocases and
  functions, closed λs, and λs that capture locals (below). A dictionary built at run time, a
  closure stored in data or returned, and one rebuilt by each recursive call (`twice (\x. f (f x))`)
  are still called through a closure; so is a capturing λ passed to an already specialized
  copy, whose recursive calls go to the original name.
- **Register allocation has no live-range splitting**: a variable that doesn't get a register
  stays in its stack slot everywhere, and values live across calls compete for the same 10.
- **Inlining is limited** to calls of small non-recursive top-level definitions and known
  observations (including lifted λs after specialization).
- **Reference counting has more opportunities**: borrowed parameters, borrowed fields and
  field-dup fusion with reuse are implemented, along with the AArch64 full-field fast path
  above. Ordinary parent drops still do not transfer field ownership, and partial transfers
  still use the generic reuse helper (`spec/memory.md`).

## Build time

`keelc build` spends most of its time in the assembler: `selfhost/parse.kl` (about 1,000
lines of Keel) is 89,000 lines of assembly, and Apple's clang 21 assembles about 27 µs per
line against about 8 µs for Homebrew's LLVM 23 (same output). So native builds assemble with
LLVM's clang when it is installed and link with `cc`: that build went from 4.4 to 1.3 s
(0.53 s in keelc). Before that, `_ -> e` defaults stopped being copied into each constructor
(139,000 → 89,000 lines).

Profiled again on 2026-11-17, with `selfhost/repl.kl` (≈5,500 lines with its imports; 558,000
lines of assembly). `keelc check` took 13.5 s and `keelc build` 20 s. The time went to the
compiler, not the assembler:

- **The optimizer ran twice per command, and `check` ran it too.** `load`, which every
  command runs first, called the whole of `compile` to report errors. The command then
  compiled again. `Keel.Mono.typecheck` is now the pipeline up to the checked monomorphic
  program. `load`, `check` and the language server stop there.
- **`liftClosed` rebuilt the signature for every definition and every candidate λ**
  (`localTypes`, `typeOfClosed`), and `buildSig`'s duplicate check used `nub`, which is
  quadratic. That was half of all time. The signature is now built once, and duplicates are
  found with a set.
- **Termination recomputed a member's assigned variables for every choice of parameter
  positions** (up to 4,096 per group). It now computes them once per member.

The emitted assembly is byte-identical. Medians of 3 runs:

| File | `check` | `build` | `asm` | Assembly lines |
|---|---|---|---|---|
| `selfhost/repl.kl` | 13.5 → 0.76 s | 20 → 6.97 s | 3.43 s | 558,190 |
| `selfhost/check.kl` | 9.1 → 0.59 s | 5.98 s | 2.82 s | 492,239 |
| `examples/fact.kl` | 0.02 s | 0.19 s | 0.02 s | 504 |

Of `repl.kl`'s build, keelc now takes about 3.4 s and LLVM's clang 3.7 s, both proportional to
the size of the assembly. Of the 479,000 instructions, the inlined reference-count increment
(6 instructions, 15,401 copies) is 19%. Monomorphization duplicates generic code per type:
36 copies of `std.map`'s `balance`. `build` still type-checks twice (in `load` and in the
back end's `prepareAt`), about 0.4 s.

**Identical code folding** (`Keel.Fold`, 2026-11-17), after range analysis in `prepareAt`, so
every back end gets it (debug builds skip it, to keep one function per definition in the line
table). Lowered functions that are equal up to local names and up to the folding of the
functions they reference are emitted once, using the partition refinement of linkers' ICF.
The interrupt handler is never folded. On `selfhost/repl.kl`, 787 of 3,043 functions fold.
The assembly shrinks by 16.6%, to 465,672 lines, and the build drops from 7.0 to 6.4 s. 14
copies of `std.map`'s `balance` become one. So do optimizer specializations that came out
identical, which merging by memory layout would have missed.

**Rejected: the reference-count increment out of line** (2026-11-17). Replacing the inline
6-instruction increment with `bl _keel_dup` shrank `repl.kl`'s assembly a further 16.6% and its
build by 0.3 s (6.3 → 6.0 s). Measured A/B, interleaved, median of 7: the `bench/` programs
and the larger Haskell-comparison workloads stayed within ±2%, because the optimizer already
keeps refcounting out of their hot loops. Real programs got slower: the self-hosted checker on
its own source by 15% (665 → 762 ms) and the self-hosted interpreter by 24%
(1410 → 1752 ms). The increment stays inline.

**Borrowed parameters through recursive tail calls** (2026-11-17, `spec/m4.md` Phase 0).
`borrowSigs` made a parameter owned when a tail call passed it anything but one of the caller's
own borrowed parameters. That included fields read from them, which `refcount` already keeps
without owning. So `std.string.compare`, whose tail call passes `unbox xs` and `unbox ys`,
owned both strings, and paid two increments and two calls to `_keel_drop` per character.
Fields of borrowed variables now count as borrowed there too, and `compare` does no
refcounting. A/B, interleaved, median of 7: the self-hosted interpreter −24%, the checker
−19%, the REPL −20%, the parser −9%. The `bench/` programs are unchanged.

**A frameless fast path in `_keel_drop`** (same day): it decrements before setting up its
frame, and returns at once when the count stays above zero. That gave 1–2.5% on the
self-hosted programs and left the microbenchmarks unchanged.

**Calls with constant arguments evaluated at build time** (same day, `Keel.Opt.foldConstants`).
The self-hosted front end tests keywords with `member w (string.split ' ' "data def let …")`,
which built and freed the whole word list on every call (the lexer does it for every
identifier). The back ends now evaluate any call of a top-level function whose arguments are
all constants, possibly through `let`s left by inlining, with the reference evaluator. It runs
after `resolveWord`, with a budget of 100,000 applications and no machine. If the result is
plain data (integers, Bool, Unit, constructors, boxes, pairs; at most 10,000 terms) and has the
call's type, it replaces the call, and lowering makes it a static block. A call that panics,
runs out of fuel, or performs an operation it doesn't handle stays a call. A/B, interleaved,
median of 7, sources unchanged: parser −66%, REPL −35%, checker −24%, interpreter and `bench/`
unchanged. Build time is within noise. `test/opt/constant-calls.kl` checks that the program
makes no allocation.

**Plain-drop field transfer and borrowing fixes** (2026-11-20, `spec/m4.md` Track B item 2).
Two conservative checks in `Lower.borrowSigs` had kept `std.map.lookup`, `lookupEnv` and `plain`
from borrowing their inputs: `tailCalls` used `subExprs`, treating non-tail `if`/`case` branches
ending in `Ret` as tail calls (poisoning `map.lookup` through inlined `global`), and
`reusedScrutinees` checked `any (allocs w)` instead of `useToken` (poisoning `lookupEnv` because
packed 1-word `Cons` matched 1-word `Some` in one branch of an `if` that never reuses). In
addition, `Lower.fieldReads` now skips unused pattern fields, `Lower.fuseFields` passes through
`RHeader` and `RJoin` and fuses field `Dup`s into plain `Drop`s (covering `case` without reuse
and every `LetPair` / `&mut` return), and `Keel.Runtime.dropFields` (`_keel_drop_fields`, shared
by all back ends) handles all-transferred unique drops and shared/immortal dup-masks framelessly,
tail-calling `_keel_free_block` or `_keel_drop`. `Keel.Fold` includes the drop mask in `KDrop`.
A/B, interleaved, median (best) of 7:

- Borrowing fixes + dead field reads alone: interp −22.6%, selfcheck −10.8%, repl −8.0%, parse −0.6%.
- Adding `_keel_drop_fields` on top: interp −8.5% more, repl −6.9%, selfcheck −5.0%, parse −3.1%.
- Combined vs pre-change: interp 1,057 → 747 ms (−29.4%, best −29.0%), selfcheck 381 → 321 ms
  (−15.6%, best −16.0%), repl 431 → 368 ms (−14.8%, best −14.7%), parse 34.9 → 33.6 ms (−3.7%,
  best −3.2%); `bench/` microbenchmarks unchanged within noise.
- Assembly lines shrink 14–15%: `repl.s` 460,066 → 395,121 (−14.1%), `selfcheck.s` 402,319 →
  343,444 (−14.6%), `interp.s` 450,892 → 386,547 (−14.3%), `parse.s` 88,249 → 74,764 (−15.3%).
  Tested in `test/memory/drop-transfer.kl`.

**Enums as integers** (2026-11-25, `spec/m4.md` re-profile item 1). A data type whose
constructors all have no fields is a `u32` natively (`Lower.enumsOf`/`enumTy`, `memory.md`):
no static block, no `Dup`/`Drop`, no header load to match it; `case` on it is a chain of `==`
tests. `compare`'s `Ordering` result in `map.lookup` and `lookupEnv` was the target. A/B against
the HEAD build, best of 5, three interleaved runs (machine slower than the 2026-11-20 numbers):
interp 1,204 → 1,122 ms (−6.8%), repl 596 → 580 ms (−2.6%), selfcheck 532 → 520 ms (−2%),
parse 54 → 53 ms (−2%); `bench/` microbenchmarks unchanged within noise. Tested in
`test/memory/enums.kl`.

**Unlocked stdio on hosted targets** (2026-12-09, `spec/m4.md` re-profile item 4). Hosted
`getc`, `readByte` and `putc` now call `getchar_unlocked`, `getc_unlocked` and
`putchar_unlocked` on AArch64 and x86-64 (hosted Keel is single-threaded, and the unlocked
variants share stdio's buffers with `printf`/`fopen`). A/B, interleaved, median (best) of 7:
parse 32.8 → 23.3 ms (−29.0%, best 32.6 → 23.1 ms −29.1%), selfcheck 313.4 → 298.4 ms (−4.8%,
best 309.5 → 294.5 ms −4.8%), repl 355.4 → 348.0 ms (−2.1%, best −1.8%), interp unchanged
(+0.4%); `bench/` microbenchmarks unchanged within noise.

**Static immortal array blocks** (2026-12-09, `spec/packed-strings.md` step 3).
`Opt.foldConstants` now runs bottom-up, recognizes `arrayEmpty` and `ArrayLit` as constants,
and folds constant calls returning arrays (such as `bytes.fromList "…"` and
`map bytes.fromList (string.split …)`) into `ArrayLit`; `Lower` emits them (and constant pairs)
as immortal static blocks in `lConsts` for every element kind (`EByte`, `ENarrow`, `EWord`,
`EPtr`) on 64- and 32-bit targets. `_keel_array_clone` now skips decrementing immortal headers
so updating a static array clones cleanly without touching static memory. Tested in
`test/opt/constant-calls.kl` (`allocs=0`) and `test/memory/static-arrays.kl` (AArch64, RV64,
RV32; `live=0`).

**Compile time, binary size, and test suite improvements** (2026-12-10).
- **Pipeline deduplication (`Mono.typecheckWithInfo`, `compileFromMono`, `prepareMonoAt`)**: `keelc` and the test runner no longer re-run `typecheck` or double-call `checkProgram` on already-checked optimized programs.
- **Curried wrapper delegation & unreachable IR pruning (`Keel.Lower`)**: multi-parameter definitions no longer re-lower their entire body inside curried closures; curried wrappers are emitted only when referenced as values (`AGlobal`) and delegate to the uncurried entry point. Unreachable functions, static `_kc_*` blocks, and constant `L_ks_*` blocks (keeping `main` and `interrupt` as roots) are pruned before `borrowSigs`, `refcount`, `Range`, `Fold`, and codegen (removing 1,512 unreachable `_kf_*` functions and 950 unused `_kc_*` blocks in `selfhost/repl.kl`).
- **Algorithmic pass fixes**: O(N) bottom-up pointer-FV annotation in `Lower.refcount`, single-pass CPS typing in `Lower.expr`, precomputed invariants in `Lower.borrowSigs`, O(1) `layoutId` counters, `IntMap`-grouped call obligations in `Range.houdini`, O(1) inverse layout lookup (`LayoutIndex`) across all three back ends, O(V log V) `allocate` deduplication, and faster `pruneRuntime` symbol scanning.
- **Compact codegen & linker stripping**: shared function epilogues (`L_kf_N_ret` / `.L_kf_N_ret`) across AArch64, RISC-V, and x86-64; direct-destination `Bind x rhs (Ret (AVar y))` and branch joins; direct operands & `stp` pairing in AArch64 `storeAll`/`fields`; direct-operand inline `dup`; `movn` for negative immediates; omitting unused `_begin`/`_end`/`_loop` labels in non-debug builds; `-Wl,-x -Wl,-dead_strip` on non-debug native links (`-Wl,-x` on x86-64).

Medians of 3 runs on Apple Silicon:

| File | `check` | `build` | Binary size | Assembly lines |
|---|---|---|---|---|
| `selfhost/repl.kl` | 0.93 → 0.78 s | 7.04 → 3.28 s (2.15×) | 1.8 MB → 857 KB (−53.5%) | 468,547 → 220,412 (−53.0%) |
| `selfhost/check.kl` | 0.62 s | 2.76 s | 744 KB | 191,818 |
| `selfhost/parse.kl` | 0.15 s | 1.14 → 0.71 s (1.61×) | 322 → 194 KB (−39.7%) | 74,439 → 43,941 (−41.0%) |
| `examples/hello.kl` | 0.02 s | 0.19 s | 49 → 48 KB | 178 → 176 |

On `selfhost/repl.kl`, `__text` shrank from 1,591,900 to 706,860 bytes (−55.6%), `__data` from 133,792 to 118,592 bytes (−11.4%), and `__LINKEDIT` from 114,688 to 16,384 bytes (−85.7%; 3,465 → 18 symbols). Runtime sanity checks (median of 3): `bench/loop.kl` 128.7 ms, `bench/sort.kl` 78.4 ms, `bench/map.kl` 14.0 ms, `parse(checker.kl)` 29.9 ms.

**Parallel self-hosted frontend, direct ARM64 Mach-O object writer, `-O0` mode, and bulk `readAllBytes`** (2026-12-14).
- **Self-hosted frontend (`ref/selfhost/{checker,load,lexer}.kl`, `ParRuntime.hs`):** Configured 8 MiB pthread stacks in `ParRuntime.hs` (fixing macOS's 512 KiB worker stack default), added `parMapList` (work-stealing recursive `par`) over `inferAll`, `checkCore`, `checkRefs`, `elabDecl`, `polyRecursionWith`, `recursiveGroups`, `terminatingGroups`, and `load.resolve`, precomputed `std.map` lookup tables (`plainMap`, `dupPubs`, `freeDefs`, `reachMaps`, `dup`), skipped `sidesErr` when a program declares no queues and redundant `buildSig` validation in pass 1, and added bulk `readAllBytes` + `Array u8`-native `lexer.lexBytes`. On `selfhost/core.kl` (median of 7, 4 P-cores): `selfcheck` **628.1 → 228.8 ms (2.75×)**, `check` **616.8 → 213.9 ms (2.88×)**, total heap frees **15.77M → 7.60M (−52%, `live=0`)**.
- **Direct ARM64 Mach-O `.o` writer (`Keel.AArch64.Encode`, `Keel.MachO`) & parallel Haskell backend (`Keel.Par`, `-O0`, `--verify-ir`):** Encodes all AArch64 instructions directly in-process in parallel and writes a relocatable 64-bit ARM64 Mach-O `.o` directly (skipping the 2.15 s `clang -c` subprocess on non-debug native builds), enables GHC `-threaded -N4`, parallelizes `Lower.refcount`, `Range.ranges`, and `AArch64.emitFun`, gates the redundant 2nd/3rd `checkProgram` passes in CLI builds behind `--verify-ir` (always on in `cabal test`), and adds `-O0` fast builds. On `selfhost/repl.kl` (median of 3): `keelc check` **1,297 → 900 ms (1.44×)**, `keelc build` **5,483 → 2,979 ms (1.84×)**, `keelc build -O0` **2,192 ms (2.50×)**; `cabal test native` arm64 suite **57.6 → 32.8 s (−43%)**.
- **Byte-packed `Array u8` self-hosted names & Kosaraju SCCs (`spec/packed-strings.md` step 4, `ref/selfhost/`, `std/bytes.kl`, `Keel.Runtime.bytesCompare`):** Migrated all identifier, type, constructor, effect, operator, and module names across `lexer`, `lex`, `parser`, `sexp`, `load`, `checker`, `ints`, `eval`, and `repl` onto byte-packed `Array u8` via `selfhost/name.kl` (constant literals fold into immortal static arrays), pre-allocated `bytes.slice` via `arrayNew`, added a pointer-equality fast path to `_keel_bytes_compare`, eliminated per-op `nTail` allocations in `eval.arith`/`checker.arith`, used single-pass `nFindByte` in `load.name`, and replaced O(V² log V) `reachMaps` in `checker.recursiveGroups` with O(V + E) Kosaraju SCCs on `Array`-backed integer indices. Interleaved A/B (median of 7, `live=0`, byte-identical output): `parse` **47.6 → 42.9 ms (1.11×)**, `check` **226.8 → 180.8 ms (1.25×, −859K freed blocks)**, `selfcheck` **239.2 → 192.3 ms (1.24×, −858K freed blocks)**, `interp` **1,378.3 → 1,193.8 ms (1.15×)**, `repl` **496.9 → 419.3 ms (1.19×, −683K freed blocks)**. Time Profiler on `selfcheck` shows `_keel_bytes_compare` at 10.1% (down from `string.compare`'s 24%) and RC/alloc/MT helpers at 49.3% of CPU.
- **ByteString parser & typed ARM64 `AsmItem` Mach-O pipeline (Phase 3b, `Keel.Parser`, `Keel.Modules`, `Keel.AArch64.Encode`, `Keel.MachO`, `Keel.AArch64`):** Replaced `parsec` over `[Char]` in `Keel.Parser` with a strict `ByteString` lexer + recursive-descent parser (reading files via `B.readFile` in `Keel.Modules` with lazy UTF-8 decoding for error maps only; verified differential AST + error-position equivalence on all 197 `.kl` files against `selfhost/parse.kl`; `loadModules selfhost/repl.kl` 246.7 → 40.9 ms, `parseModule checker.kl` 144.4 → 6.7 ms). Added typed `AInst` + `AsmItem` (`encodeAInst`, `renderAsmItem`, `itemKeelRef`) so `Keel.AArch64` emits typed instructions, labels, and constant data directly into `Keel.MachO.assembleMachOItems` (bit-for-bit identical 1,176,520-byte `.o` vs text rendering; O(1) runtime reference extraction in `pruneRuntimeItems`; `assembleMachO` 468.9 → 139.2 ms). Interleaved A/B (median [min] of 5 vs `2e708a3`): `keelc check selfhost/repl.kl` **651.9 → 438.2 ms [434.1 ms] (1.49×)**, `keelc build -O0 selfhost/repl.kl` **1,585.4 → 979.0 ms [973.7 ms] (1.62×)**, `keelc build selfhost/repl.kl` (`-O1`) **2,125.1 → 1,499.4 ms [1,489.9 ms] (1.42×)**, `keelc build selfhost/check.kl` (`-O1`) **1,779.0 → 1,242.8 ms [1,240.5 ms] (1.43×)**; `cabal test native` ARM64 suite **9.9 s** (220/220 native, 111/111 RV64, 94/94 RV32, 109/109 x86-64).
- **`u32` symbol interning in the self-hosted frontend and evaluator (Phase 1c, `ref/selfhost/{sym,ast,load,checker,eval,check,run,repl,core}.kl`):** Added bit-tagged `u32` symbols (`0..127` pre-interned built-in widths, operators, effects, types, and ops; bit 29 = effect vars, bits 31..30 = `01` meta/unification vars, `10` fresh binders, `11` elaborated temps; `0x30000000` synthetic queue cells) and `ast.kl` (`u32`-named IR shared by `checker`, `eval`, and the upcoming self-hosted backend). Eliminated `bytes_compare`, `string.fromInt` meta/binder allocations, and RC/MT traffic on names across `checker.kl` and `eval.kl` (`freezeSymTab` drops the reverse map before parallel checking). Interleaved A/B (median [min] of 7 vs `f9c337c`, `live=0`, byte-identical stdout): `check parse.kl` **36.8 → 27.8 ms [27.6 ms] (1.33×)**, `selfcheck core.kl` **124.0 → 112.1 ms [111.8 ms] (1.11×, checking +2 modules)**, `interp fact.kl` **724.1 → 654.0 ms [647.5 ms] (1.11×)**, `repl` **262.8 → 249.5 ms [248.0 ms] (1.05×)**; full suite passes (108/108 core, 159/159 selfhost checker, 91/91 evaluator, 10/10 REPL, 220/220 native, 111/111 RV64, 94/94 RV32, 109/109 x86-64).
- **Self-hosted native ARM64 Mach-O compiler (`keelc2`, Phase 5, `ref/selfhost/{mono,lower,encode,macho,runtime,codegen,keelc2}.kl`):** Full self-hosted native compiler emitting relocatable 64-bit ARM64 Mach-O `.o` files directly from Keel (monomorphization + `usize`→`u64`, direct-style ANF + closure conversion + unreachable pruning + borrow inference + Perceus RC + drop reuse + field fusion, uniform 8-byte word layouts with `arrayLayout = 1020`, `O(V × L)` array-backed graph-coloring register allocator with bitmask coloring and strictly linear `EmitSt`, full hosted ARM64 runtime including `ParRuntime`/pthreads/channels, `IO`/`Input`/`Files` with bulk `readAllBytes`/`fwrite`, and `Net` TCP/`poll`/`clock_gettime`, plus direct in-memory `MachO` `.o` assembly). **3-stage self-hosting bootstrap verified bit-for-bit identical** (`stage2.o == stage3.o` at 1,542,968 bytes, `live=0`), and 18/18 example + benchmark programs match `keelc` output with `live=0`. Medians of 5 runs on Apple Silicon (`.o` + `cc -Wl,-x -Wl,-dead_strip` link):
  - `selfhost/parse.kl`: `keelc -O1` 263.6 ms, `keelc -O0` 189.2 ms, **`keelc2-stage1` 97.1 ms (52.9 ms `.o`, 2.71× / 1.95×)**, **`keelc2-stage2` 133.9 ms (91.2 ms `.o`, 1.97× / 1.41×)**
  - `selfhost/check.kl`: `keelc -O1` 1,419.8 ms, `keelc -O0` 850.2 ms, **`keelc2-stage1` 314.6 ms (272.5 ms `.o`, 4.51× / 2.70×)**, **`keelc2-stage2` 509.5 ms (464.2 ms `.o`, 2.79× / 1.67×)**
  - `selfhost/repl.kl`: `keelc -O1` 1,654.6 ms, `keelc -O0` 1,017.9 ms, **`keelc2-stage1` 365.5 ms (320.1 ms `.o`, 4.53× / 2.78×)**, **`keelc2-stage2` 593.1 ms (548.5 ms `.o`, 2.79× / 1.72×)**
  - `selfhost/keelc2.kl`: `keelc -O1` 2,938.3 ms, `keelc -O0` 1,470.2 ms, **`keelc2-stage1` 561.8 ms (521.7 ms `.o`, 5.23× / 2.62×)**, **`keelc2-stage2` 958.7 ms (916.0 ms `.o`, 3.06× / 1.53×)** (stage breakdown for stage-1 on `keelc2.kl`: load 93 ms, check 130 ms, mono 17 ms, lower 137 ms, codegen 96 ms, macho 33 ms).

**Loops** (2026-12-31), after comparing the machine code with rustc's on six small programs:
- **`x :: f rest` is a loop** (`Lower.holes`, every back end; `memory.md`): no call or stack per
  element.
- **A loop's test is repeated at its end** (`loopTest`, AArch64), so a step takes one jump instead
  of two, for `if` and two-way `case`.
- **The next counter is computed last** (`Range.stepLast`, every back end), when the step can't
  overflow, so it shares the counter's register instead of being copied into it.
- **`arraySet` is inline** (AArch64) for a unique array whose elements aren't pointers; it called
  the runtime for each write.
- **Reductions with `i < arrayLength xs`** are vectorized as those with `i == arrayLength xs` were
  (AArch64 and x86-64).

Apple M1, A/B interleaved, median of 9, ms: `loop` 210 → 108, `sort` 127 → 35, `map` 17.2 → 7.6,
`closure` 17.3 → 8.1, `churn` 14.3 → 9.3, `fib` unchanged. The self-hosted checker gains 4%; the
parser, interpreter and REPL are within 1%, and their binaries at most 3.5% larger. The self-hosted
compiler (`selfhost/codegen.kl`) doesn't have these yet.

## Not done from the M4 roadmap

SSA form and direct ELF writers for RISC-V/x86-64 (`clang` and `ld.lld` still assemble and link those targets; macOS AArch64 non-debug builds now use `Keel.MachO` + `cc` linking).
