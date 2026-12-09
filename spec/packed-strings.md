# Packed strings: proposal (draft, 2026-11-25)

Status: option A, steps 1–3 done: `Array u8` is byte-packed, `std.bytes` has `compare` and
`equal` through the `arrayCompare` built-in, a word at a time (2026-11-25), and build-time
evaluation now folds constant calls returning arrays (such as `bytes.fromList "…"` and
`map bytes.fromList (string.split …)`) into immortal static array blocks (2026-12-09). On 2,000
identifier-like keys looked up 500 times each in a `std.map`, `bytes.compare` takes 0.09 s
against `string.compare`'s 0.21 s. A byte-at-a-time loop in Keel was slower than the list walk
(0.46 s against 0.33 s): packing pays only with word compares. Next: moving the self-hosted
front end's names onto `Array u8` (step 4).

## The problem

`std.string.compare` is the hottest Keel function in three of the four self-hosted benchmarks
(`m4.md`, re-profile of 2026-11-20): 24% of selfcheck, 19% of interp, 18% of repl. A string is a
`List u8`, so comparing two walks two chains of 16-byte heap cells, one load and one branch per
byte. Refcounting is no longer the cost: `compare` borrows both arguments. The walk is.

Where `compare`'s time goes in interp (Time Profiler on a `-g` build, 1 ms samples, 2026-11-25:
`compare/2` is 19.5% of all samples; shares below are of `compare`):

| Caller | Share | What it does |
|---|---|---|
| `map.lookup` on the definitions (`global`, `isGlobal`) | 42% | O(log n) comparisons per lookup |
| comparisons with literals (`prim`'s `if op == "=="` chain, `widthOf`/`bitsOf`) | 31% | dispatch on a name, one literal after another |
| `lookupEnv` | 27% | linear scan of the locals, `string.equal` on each |

Most comparisons stop within a few bytes. The cost is the number of comparisons times the
pointer chasing, not long strings.

## What can't change

`"abc"` is a `List u8` (`surface.md`), and programs take strings apart with
`case s of { Cons(c, rest) -> … }`. Making `List u8` secretly packed would break that matching,
or need a second representation behind every `Cons` cell, checked on every match. That's
rejected: it slows down all list code to speed up strings.

## Options

### A. Byte-packed `Array u8`, and `std.bytes` over it (recommended)

No new type. `Array u8` already exists (files and sockets use it), but holds 4 bytes per element,
like every narrow array. Changes:

1. **Representation:** a new element kind, one byte per element, for `Array u8` and
   `Array i8`. That touches `Lower.Elem`, the array routines in `Keel.Runtime`, and the
   element loads and stores in the three back ends. The evaluator is unaffected.
2. **`std.bytes`:** `compare`, `equal`, `fromList`, `toList`, `append`, `slice`, `hash`.
   `compare` and `equal` compare a word (8 bytes) at a time, as runtime routines.
3. **Literals (done 2026-12-09):** `Opt.foldConstants` now folds constant calls returning arrays
   into `ArrayLit` (bottom-up, with `arrayEmpty` constant), and `Lower` emits them as immortal
   static array blocks (`lConsts`) across all back ends; `_keel_array_clone` leaves immortal
   headers untouched so mutating a static array clones cleanly without modifying static memory.
   Tested in `test/opt/constant-calls.kl` (`allocs=0`) and `test/memory/static-arrays.kl`.
4. **Using it:** opt-in. The self-hosted front end would keep names as `Array u8` from the
   parser on: a mechanical but large edit (`eval.kl` alone calls a string comparison 64 times),
   and the parser's printed tree must not change.

Expected: an identifier compare becomes one or two word compares. Cost: about a week. Risk:
moderate, because the byte element kind runs through every back end and the array routines.

### B. Intern names in the self-hosted interpreter

No compiler or language change. The parser maps each identifier to an `i64` once, and
`lookupEnv`/`global` compare integers. This is likely the largest speedup for interp and repl,
but it only speeds up these benchmark programs, not Keel code in general. It's the right fix for
the interpreter, and the wrong measure of the compiler.

### C. A faster `compare` over `List u8`

A runtime routine for `List u8` comparison, recognized by the compiler. `compare` is already a
tight loop compiled to a jump, so a hand-written version saves little: the loads are dependent,
one cell at a time. Not worth a special case.

## Recommendation

A, then the self-hosted front end moved onto it. By the profile above, A speeds up all three
callers: the map lookups and the literal chains (73% of `compare`) directly, and `lookupEnv`'s
per-entry test too, though its scan stays linear. If all of `compare` became 3–4× cheaper, interp
would gain about 14%; selfcheck and repl, where `compare` is 24% and 18%, about the same.
B would gain more on these three programs, and nothing anywhere else.

## Open questions

- Is a packed byte array the string type Keel wants long-term (and then should `"…"` become
  `Array u8` some day, a breaking change), or only a performance type next to `List u8`?
- `Array i8` packed as well, for symmetry, or only `u8`?
