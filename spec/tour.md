# A tour of keelc

How the compiler in `ref/` is built: which modules exist, the data they pass to each other, and
why it's shaped this way. Read it in Helix, started from the repository root, with
`editors/helix/keel-explore.scm` installed (editors/helix/README.md):

- `space x o` on a `` `name` (path:line) `` link opens that line in the other split. Without
  the plugin, `:open path:line` does the same.
- From there, `gd` follows a name, `gr` lists its uses, `space k` shows its type, and `C-o`
  comes back. These need HLS, which has to start in `ref/` (the README says how).
- `space x m` shows the module map, and `space x t` the commits as feature traces.

Line numbers drift as the compiler changes. This prints every link that no longer points at
its name (run it from the repository root, in bash or zsh):

```sh
perl -0ne 'while(/`(?:data )?([^`\s]+)[^`]*`\s*\((ref[^:)\s]+):(\d+)\)/g){print "$1 $2 $3\n"}' spec/tour.md |
  while read -r sym file n; do sed -n "${n}p" "$file" | grep -qw -- "$sym" || echo "stale: $sym $file:$n"; done
```

## 1. The shape

About 13,000 lines of Haskell in `ref/src/Keel/`, in four layers, and a driver:

```
front end   Parser → Modules (+ Prelude) → Infer (+ Termination)     text → explicit core
core        Elab → Check → Mono → Opt → Check                        core → smaller core
            Eval runs core (keelc run, and Opt's constant folding)
lowering    Lower → Range → Fold                                     core → first-order IR
back ends   AArch64 | X86 | RiscV, sharing Runtime through Asm        IR → assembly text
            Toolchain calls cc / clang / ld.lld / qemu
tools       app/keelc.hs (the driver), Lsp (the language server)
```

There is no pass manager and no shared state. Each stage is a function, usually
`Program -> Either TypeError Program`, and the driver chains them in `Either`. Syntax is
imported by everything; nothing below the front end imports the front end.

## 2. The spine: four data types

Read these first. Every module is a function from one of them to another.

**Keel Core terms**: `data Term` (ref/src/Keel/Syntax.hs:145), with `data Decl`
(ref/src/Keel/Syntax.hs:415) and `data Program` (ref/src/Keel/Syntax.hs:425): a list of
declarations and `main`. The same type serves four languages, and the comments on each
constructor say which:

- the surface (λK₃ plus inference): `NumLit`, `TMeta` holes, `Assign`, `Seq`, `LetVar`,
  `Borrow`, `BitsLit`, `At` positions, `Bitdata`, `Queue`;
- λK₃, after Infer: `&`/`&mut` parameters, `var`, `:=`;
- λK₂ to λK₄, after Elab: pure, explicitly typed, linear core with effects, codata and
  rank-1 `TForall`;
- monomorphic core, after Mono: no `TForall`, no `TyApp`.

One type for all of them means a stage can't state its output's invariant in the types. The
re-checks do it instead (§4). The generic traversals are `descend`
(ref/src/Keel/Syntax.hs:224) and `stripAt` (ref/src/Keel/Syntax.hs:191).

**Types and effects**: `Ty` is just above `Term`. An effect is a `Set String` of labels; an
effect variable is a label starting with `'`. `data Kind` (ref/src/Keel/Syntax.hs:64) is
`Free | Lin`, the linearity of a type variable.

**Errors**: `data TypeError` (ref/src/Keel/Check.hs:43) is one `ErrKind`
(ref/src/Keel/Check.hs:18), a message and an optional position. Every stage up to Mono fails
with it. `atPos` attaches the innermost `At` position on the way out, and the driver's
`showErr` (ref/app/keelc.hs:242) prints it with the source line.

**The lowered IR**: `data LProg` (ref/src/Keel/Lower.hs:144). It is first-order and in
A-normal form:

- an `Expr` (ref/src/Keel/Lower.hs:106) is a chain of `Bind x rhs`, `BindIf`, `BindCase`,
  `Dup`, `Drop` and `DropReuse`, ending in `Ret`;
- an `Rhs` (ref/src/Keel/Lower.hs:78) is one machine-level operation (allocate, read a
  field, call, perform);
- an `Atom` (ref/src/Keel/Lower.hs:30) is a variable, an integer or a static block;
- functions are numbered `Fun` records (ref/src/Keel/Lower.hs:123), with closures
  converted.

Every value is one machine word, and reference counting is explicit in the IR. The comment
above `Atom` describes how blocks are laid out in memory.

**The portable assembler**: `data Asm m` (ref/src/Keel/Asm.hs:34). This record of instruction
emitters is the only thing the three back ends share by interface. It isn't an IR, just
functions each back end fills in (spec/backends.md).

## 3. The driver

`main` (ref/app/keelc.hs:67) dispatches on the command. Three paths share one front:
`loadChecked` (ref/app/keelc.hs:188) = `loadModules` → `inferProgram` → `typecheck`.

- `check` stops at the monomorphic program and runs `checkProgram` for main's type.
- `run` calls `compile` (typecheck + optimize) and hands the result to the evaluator.
- `build`/`asm` call a back end, and each back end calls `prepareAt`
  (ref/src/Keel/AArch64.hs:61), the target-independent tail of the pipeline:
  `compileWith` → `checkProgram` → `resolveWord` → `foldConstants` → `lower` → `ranges` →
  `fold`.

The Lsp (§7) reuses the same front, up to `typecheck`.

## 4. Front end: text to explicit core

**Parser.** `parseModule` (ref/src/Keel/Parser.hs:34) runs Parsec over `moduleP`
(ref/src/Keel/Parser.hs:155): `decl` (ref/src/Keel/Parser.hs:168) for declarations and
`expr` (ref/src/Keel/Parser.hs:374) for terms. A lot of desugaring happens here, not later:

- string literals become lists;
- `&& || != > <= >=` become `if` and `<`;
- literal patterns in `case` become `if` chains;
- multi-argument `\x y.` becomes nested λs.

So later stages never see these forms. `At` nodes record source positions.

**Modules and the prelude.** `loadModulesWith` (ref/src/Keel/Modules.hs:38) loads imports
depth-first and resolves names in `resolveModule` (ref/src/Keel/Modules.hs:118). The output is
one flat `Program`: private names and clashing names are renamed to `name@module`, so no later
stage knows modules exist. The prelude is Keel source, `preludeSource`
(ref/src/Keel/Prelude.hs:12), merged in by `withPrelude` (ref/src/Keel/Prelude.hs:81). It
leaves out any prelude declaration the program redeclares, and anything that depends on one.
Built-in effects and the `Option`/`Array` declarations live in Syntax: `builtinEffects`
(ref/src/Keel/Syntax.hs:491), `optionDecl` (ref/src/Keel/Syntax.hs:576).

**Inference.** `inferProgram` (ref/src/Keel/Infer.hs:73) first makes `Alloc` explicit with
`implicitAlloc` (ref/src/Keel/Syntax.hs:448), then runs bidirectional inference, `check`
(ref/src/Keel/Infer.hs:394) and `infer` (ref/src/Keel/Infer.hs:523), in a `StateT` over
`Either`:

- unification over `TMeta` with `bindMeta` (ref/src/Keel/Infer.hs:323), and `rel`
  (ref/src/Keel/Infer.hs:348) for subtyping and effect rows;
- binders are renamed apart (`x~1`), because the core forbids shadowing;
- operations written as calls become `Perform`;
- a λ becomes linear (`LLam`) when it captures a linear value;
- queues and bitdata are compiled away into cells and integers.

`finish` (ref/src/Keel/Infer.hs:859) and `zonkTerm` (ref/src/Keel/Infer.hs:895) substitute the
solved metas. The output is λK₃ with every type written out.

**Termination.** `terminatingGroups` (ref/src/Keel/Termination.hs:21) finds the recursive
groups that only recurse on structurally smaller arguments. Those don't get the `Diverge`
effect (spec/core.md §2.4). Infer and Check both use it.

## 5. Core: checking is the backbone

**Elab.** `checkRefs` (ref/src/Keel/Elab.hs:34) enforces the second-class reference rules
(spec/core.md §3.2). `elaborate` (ref/src/Keel/Elab.hs:121) then removes places entirely: a
`&mut τ` parameter becomes a function returning `σ ⊗ τ`, every call site rebinds the variable,
and `x := e` binds a new version. After this the core is pure, and linearity of places is just
linearity (spec/core.md §3).

**Check.** `checkProgram` (ref/src/Keel/Check.hs:146) is the algorithmic checker of
spec/core.md §1–4. The Agda development in `proofs/` proves Theorems 1–3 of §1.5 for the
declarative rules of λK₁ (§1), not for this code, which is tested against them. `infer`
(ref/src/Keel/Check.hs:467) returns a type, an effect and the set of linear variables used.
Linearity is checked by comparing those sets: a linear variable used twice is `Duplicate`, one
never used is `Dropped`. `buildSig` (ref/src/Keel/Check.hs:340) checks declarations: kinds,
strict positivity, and infinite-size data.

**Mono.** `typecheck` (ref/src/Keel/Mono.hs:21) is the whole core front:
`checkRefs` → `elaborate` → `checkProgram` → `monomorphize` → `checkProgram` again.
`monomorphize` (ref/src/Keel/Mono.hs:43) works through a worklist (`specialize`,
ref/src/Keel/Mono.hs:64). Starting from main, each instantiation `f[τ̄; ε̄]` becomes a copy named
by `mangle` (ref/src/Keel/Mono.hs:145), and its body adds more instances to the list. It
rejects polymorphic recursion and accidental handling, `noAccidentalHandling`
(ref/src/Keel/Mono.hs:88). Keel has no `lift`, so a polymorphic handler must not capture the
caller's operations.

**The design decision.** Every transformation is followed by `checkProgram`.
`compileWith` (ref/src/Keel/Mono.hs:35) runs it after Opt too: "an optimizer bug shows up as
a type error". Because the checker is the one thing that is formalized, running it after each
pass means the stages don't each need to be trusted.

**Opt.** `optimizeWith` (ref/src/Keel/Opt.hs:47) is
`removeDead . simplify . specialize . liftClosed . positions`. Read its header comment; it is
the best overview. The point is that explicit dictionaries (codata values) cost nothing at
runtime:

- `liftClosed` (ref/src/Keel/Opt.hs:89) lifts closed λ arguments to top-level definitions;
- `specialize` (ref/src/Keel/Opt.hs:175) copies a function for each constant dictionary or
  function argument it is called with;
- `simplify` (ref/src/Keel/Opt.hs:288) inlines, β-reduces, takes apart known constructors and
  eliminates handlers;
- `removeDead` (ref/src/Keel/Opt.hs:480) drops definitions main can't reach.

`foldConstants` (ref/src/Keel/Opt.hs:501) runs later, per word size, and calls the evaluator.

**Eval.** `eval` (ref/src/Keel/Eval.hs:140) is a call-by-value environment interpreter. It is
the reference semantics: the native tests compare every compiled program's output with it.
Effects reach the outside world through `machine` (ref/src/Keel/Eval.hs:237), a pure model of
stdin/stdout, files and sockets, so `keelc run` is deterministic and testable. `evalClosed`
(ref/src/Keel/Eval.hs:133) runs with a fuel budget and is what `foldConstants` uses: the
optimizer depends on the interpreter.

## 6. Lowering: core to machine words

`lower` (ref/src/Keel/Lower.hs:322) needs a monomorphic, optimized program with no top-level
values other than λs and cocases. It does four things in one pass:

1. **Representation**:
   - `enumsOf` (ref/src/Keel/Lower.hs:162): fieldless data types become integers;
   - `dataLayout` (ref/src/Keel/Lower.hs:264): constructors become numbered layouts (words,
     pointer bitmap, and narrow fields packed into the header);
   - 64-bit values take two words on 32-bit targets (`lWide`).
2. **ANF and closure conversion** in `expr` (ref/src/Keel/Lower.hs:409), written in CPS: the
   continuation `Atom -> M Expr` receives the atom that holds a subterm's value. λs are lifted
   with `liftFun` (ref/src/Keel/Lower.hs:200) into numbered `Fun`s with explicit environments.
   Top-level λs get static blocks through `topLam` (ref/src/Keel/Lower.hs:397), and
   multi-parameter definitions get an uncurried entry point. Lower recomputes the types it
   needs with `typeOf` (ref/src/Keel/Lower.hs:684), because Core terms carry types only on
   binders.
3. **Ownership** (Perceus, spec/memory.md):
   - `borrowSigs` (ref/src/Keel/Lower.hs:907) decides which parameters a function only
     borrows;
   - `refcount` (ref/src/Keel/Lower.hs:760) inserts `Dup` before every consuming use but the
     last, and `Drop` after the last;
   - a scrutinee that dies in a branch allocating a block of the same size becomes a
     `DropReuse` token, so the allocation reuses its block;
   - `fuseFields` (ref/src/Keel/Lower.hs:841) merges a field's dup with its parent's drop.
4. **Effects**: handlers become frames pushed and popped at runtime (`RPushHandler`,
   `RPerform`). Opt has already removed the handlers it could.

Then two IR passes:

- `ranges` (ref/src/Keel/Range.hs:41) proves arithmetic can't overflow and array indexes are
  in bounds, using interval facts and Houdini-style parameter invariants. A proof turns a
  checked operation into an unchecked one, or `AGet` into `RIndex`.
- `fold` (ref/src/Keel/Fold.hs:217) merges functions that are identical up to renaming
  (`normFun`, ref/src/Keel/Fold.hs:130), which monomorphization creates in quantity.

## 7. Back ends: IR to assembly

All three have the same shape: `emitProgram`, then `emitFun` per function, then `expr` over
the IR, then `emitRuntime`, all inside a `State` monad `G` that collects text lines.

- **AArch64**, the reference back end. `emitProgramWithReuse`
  (ref/src/Keel/AArch64.hs:124) lays out functions, the entry point, result printers, the
  runtime, static blocks and the heap. In `emitFun` (ref/src/Keel/AArch64.hs:333), each
  function gets registers from `allocate` (ref/src/Keel/AArch64.hs:249), which colours an
  interference graph with the callee-saved registers, most-used variables first, and puts
  the rest in stack slots. Tail calls reuse the frame, and
  self tail calls are loops. Its helpers (`allocate`, `printerTypes`, `pruneRuntime`
  (ref/src/Keel/AArch64.hs:198), …) are imported by the other two.
- **X86** for Linux, linked by gcc: `compileX86` (ref/src/Keel/X86.hs:39), `emitFun`
  (ref/src/Keel/X86.hs:193).
- **RiscV**, freestanding for QEMU's virt board and the RP2350, RV64 and RV32:
  `compileRiscVFor` (ref/src/Keel/RiscV.hs:58). RV32 splits 64-bit integers by hand
  (`primWide`/`arithWide`).

**Runtime.** Allocation, free lists, drops, reuse, arenas and arrays are written once in
`Keel.Runtime` against `Asm`: `alloc` (ref/src/Keel/Runtime.hs:518), `dropBlock`
(ref/src/Keel/Runtime.hs:564), `dropReuse` (ref/src/Keel/Runtime.hs:755), `freeBlock`
(ref/src/Keel/Runtime.hs:883). Each back end's `emitRuntime` instantiates them with its own
record, for example `asmArm` (ref/src/Keel/AArch64.hs:1628) in `emitRuntime`
(ref/src/Keel/AArch64.hs:1707). Code only one target needs (host I/O, traps) stays in that
back end. `pruneRuntime` removes routines the program never calls.

**Toolchain.** `buildNative` (ref/src/Keel/Toolchain.hs:45) runs `cc` on the `.s` file. Keel
has no assembler or linker of its own yet (spec/perf.md, "Not done").

## 8. Cross-cutting concerns

- **Positions.**
  - Parser: wraps terms in `At`.
  - Infer and Check: `atPos` gives each error the innermost position.
  - Opt: strips positions, or with `-g` keeps them on computations only (`thinPositions`).
  - Lower: records them in `lLocs`, which the back ends turn into `.loc` lines and DWARF.
- **Word size.** `usize` is width 0 until `resolveWord` (ref/src/Keel/Syntax.hs:323) gives it
  32 or 64. That happens in `prepareAt` for each target, and in `runProgramAt`
  (ref/src/Keel/Eval.hs:108) for `run`.
- **Effects at runtime.** Built-in operations are numbered (`opNumber` in Syntax). Native code
  performs them through `_keel_perform`, which looks for a handler frame and otherwise falls
  back to the machine. Eval's `perform` (ref/src/Keel/Eval.hs:224) is the reference for this.
- **The language server.** `serve` (ref/src/Keel/Lsp.hs:284) is a small hand-written JSON-RPC
  loop. `diagnose` (ref/src/Keel/Lsp.hs:148) runs `loadModulesWith` with unsaved buffers, then
  `inferProgram >>= typecheck`. It stops before Opt, because a correct optimizer finds no
  errors.
- **The self-hosted mirror.** `ref/selfhost/` reimplements the parser (`parser.kl`), the
  checker (`checker.kl`: Infer plus Check) and the evaluator (`eval.kl`) in Keel. The test
  suite requires the same tree, the same verdict and the same output as the Haskell versions.
  So a syntax change lands in two parsers, and a semantic change in two evaluators.
- **Tests.**
  - `ref/test/Main.hs` runs spec/core.md's examples through the reference pipeline.
  - `ref/test/Native.hs` compiles every case, compares it with Eval, and checks that `live=0`
    (no leaks).
  - `ref/test/memory/` and `ref/test/opt/` hold the programs that pin a lowering or
    optimization down.

## 9. Feature traces

A commit that adds one feature shows which layers it had to touch. In Helix, `space x t`
lists the commits; Enter shows one, and Enter on a hunk jumps to that line in today's source.
Read these four in this order:

1. `4c0f727` *evaluate calls with constant arguments at build time*: Opt + Eval only. The
   optimizer calls the interpreter with fuel, and AArch64 needs a single line to call it per
   word size.
2. `38dcb6f` *fieldless data types are u32 integers natively*: Lower rewrites the types up
   front (`enumTy`), so the IR is unchanged, and only the back ends' result printers needed
   the source type. This shows how much can be decided at the representation boundary.
3. `4bc52f2` *Array u8 holds a byte per element*: a new `Elem` kind. Lower picks it, the
   runtime routines handle it once through `Asm`, and each back end loads bytes its own way.
4. `24ddbf6` *transfer field ownership on plain drops*: the ownership analysis in Lower plus a
   new runtime routine. Read it with spec/memory.md open.

## 10. Exercises

Do these on a scratch branch and throw it away.

1. **Add a bit rotation.** Add `Rotl` to `BitOp` (Syntax) and `lrol` to the parser's `bitOp`
   table, then build. GHC's incomplete-pattern warnings (`-Wall` is on) list the Haskell
   modules that care: Eval, Fold and the three back ends. The self-hosted lexer, parser and
   evaluator need the same change, and the selfhost tests will tell you.

   Infer and Check never come up, because they treat `Bits` as one case. That shows where
   types live and where operations live.
2. **Find where a `Dup` comes from.** Write a function that uses a list twice and run
   `keelc asm`. A dup is inline: `add w17, w17, #1024` on the block header, emitted by
   AArch64's `dup`. Trace it back to `refcount`, using `gr` on `Dup`.
3. **Break the optimizer.** In `simplify`, make one rewrite drop a `Box`, or use a bound
   variable twice. Run `keelc run` on an example and see Mono's re-check turn it into a type
   error, not a wrong answer. Then try a bug the checker can't see, such as swapping two
   `let`s with effects: the native tests catch that one by comparing output with Eval.
4. **Follow a type error.** Make a linear variable go unused. Find which `infer` case raises
   `Dropped`, and how `atPos` gives it its position.
