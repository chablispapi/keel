# Keel surface syntax

The language you write in `.kl` files. `keelc` parses it (`ref/src/Keel/Parser.hs`), infers what
Keel Core needs explicitly (`ref/src/Keel/Infer.hs`), then runs the core pipeline of
`spec/core.md`. Examples are in `ref/examples/`.

```
keelc new NAME                 create a project: NAME/keel.project, NAME/src/main.kl
keelc check [FILE.kl]          type-check; print main's type and effects
keelc run   [FILE.kl]          run with the reference evaluator
keelc asm   [FILE.kl] [-g]     print the ARM64 assembly
keelc build [FILE.kl] [-o OUT] [--target native|riscv64|riscv32|rp2350|x86_64] [-g]
                               native executable (assembled by Homebrew's LLVM clang if
                               installed, else the system cc; linked by cc), a freestanding
                               RISC-V image for QEMU's virt board (RV64 or RV32) or for the
                               Raspberry Pi Pico 2's RISC-V cores, or x86-64 Linux assembly;
                               -g adds debug info
keelc qemu  [FILE.kl]          build for RISC-V (--target riscv32 for RV32) and boot it in QEMU
keelc flash [FILE.kl]          build for the Pico 2 and load it with picotool (BOOTSEL mode)
keelc lsp                      the language server, over stdin/stdout
```

Without a file, the commands use the project in the current directory (see "Projects and
modules" below).

The RISC-V target needs Homebrew's `llvm`, `lld` and `qemu`. It is freestanding: no operating
system and no C library. Output goes through the board's 16550 UART, and the program exits
through its test device (status 101 on a panic).

`riscv32` and `rp2350` are 32-bit: `usize` is `u32` there (and in `keelc run --target …`).
`i64` and `u64` mean the same as everywhere, overflow included; they take two registers, so
they cost more there than `i32`, `u32` and `usize`. The Pico 2 has no console
yet: output goes nowhere, and when `main` returns or the program panics, the core sleeps.
`ref/examples/firmware/pico/blink.kl` blinks its LED.

## Programs

A file is a list of declarations followed by `main = expression`. Comments are `-- …` and `{- … -}`.

```
[linear] data List a = Nil | Cons(a, List a)
[linear] data Tree a = Leaf | Node(Tree a, a, Tree a)  -- recursive fields are boxed for you
[linear] record Point a { x : a, y : a }               -- one constructor, named fields
codata Ord a { lt : a -> a -> Bool }
bitdata LineStatus : u8 { thr_empty @ 5, parity @ 1..2 }
type Altitude = u16 in 0 .. 50000   -- range type over an integer base type
effect MMIO { read : i64 => i64, write : W => Unit }
cell head : u32 = 0                 -- static state: one integer, or [u8; 64] for an array
queue rx : [Rx; 16]                 -- messages from def interrupt to main (below)
def name : type = expression        -- top-level definitions need a type
test "name" = expression            -- a Bool, run by keelc test (below)
main = expression
```

Capitalized names are types, constructors and effect labels; lowercase names are variables,
type variables, operations and observations. `record`, `queue` and `test` are keywords only at
the start of a declaration. The fields of a `record`, `codata`, `effect` or `bitdata` declaration
are separated by `,` or `;`, and one may follow the last.

**Recursive fields need no `Box`.** A data field that would store its own type inline (well-
formedness rule 2, `InfiniteSize`) is put in a `Box` for you: `Node(Tree a, a, Tree a)` above
is `Node(Box (Tree a), a, Box (Tree a))` in Core. `Node(l, v, r)` boxes the trees when it
builds one, and a pattern `Node(l, v, r)` binds `l` and `r` to the trees, not boxes. This also
covers mutual recursion and recursion through a type argument (`Link(i64, Option Chain)` boxes
the whole `Option Chain`). A field that says `Box` is left alone: code
written with explicit boxes builds and matches them with `box` and `unbox`, and compiles to the
same thing. Box is free at run time (`spec/memory.md`).

**Records.** `record R a { f : τ, … }` declares `data R a = R(τ, …)` and names its fields.
`R { f = e, … }` builds one, with every field written once in any order and evaluated in the
order written. `e.f` reads a field, and `e { f = v, … }` copies `e` with some fields replaced:
`e` is evaluated first, then the values, then `e` is taken apart, so `p { x = p.x + 1 }` on a
unique `p` updates it in place. `case p of { R(a, b) -> … }` still matches by position. A record
with a linear field is linear (`linear record`), as for data: `e.f` would drop the other fields
(`Dropped`), so take it apart with `case`, while `e { f = v }` works when the replaced fields
aren't linear. `e.f` and `e { … }` need `e`'s type to be known at that point, as for codata.
Termination sees `e.f` as a part of `e`, so recursing on `n.next` needs no `Diverge`.

## Types

| Syntax | Meaning |
|---|---|
| `i8` … `i64`, `u8` … `u64`, `usize`, `f64`, `Bool`, `Unit` | base types; `usize` is as wide as an address on the target (32 or 64 bits); `f64` is an IEEE 754 double (below) |
| `a -> b`, `a ->{Panic, 'e} b` | function, with effects |
| `a ->{MMIO, !Alloc} b` | a function that never allocates (below) |
| `a -o b`, `a -o{IO} b` | linear (one-shot) function. In a `def`'s leading parameters, every arrow after a linear parameter is `-o` already: `Sender a -> a ->{Thread} Sender a` |
| `&a -> b`, `&mut a -> b` | reference parameters (only as a parameter) |
| `List a`, `Box a`, `(a, b)` | data / codata types, boxes, pairs |
| `Array a` | built-in growable array of `Free` elements (see the standard library) |
| `Task a`, `Sender a`, `Receiver a` | built-in linear thread handles and channel endpoints (see "Threads and channels" below) |
| `forall a (b : Free) 'e. type` | polymorphic definition type; kind defaults to `Lin` |

Arrows associate to the right. Effect variables start with `'`.

**`Alloc` is implied.** Building a heap block (a pair, a constructor with fields, a closure, an
array) or holding one, which reference counting may copy or free, has the effect `Alloc`
(`spec/core.md` §5). Every arrow allows it without saying so, and `!Alloc` in a row forbids it:

```
def turn : Dir ->{!Alloc} Dir = \d. case d of { Up -> Down | Down -> Up }
def step : Dir -> i64 -> i64 ->{Panic, !Alloc} i64 = \d n k. …
```

The body of a `!Alloc` function, and everything it calls, uses only integers, `Bool`, `Unit`,
data whose constructors have no fields, bitdata and operations, and calls other `!Alloc`
functions with all their parameters (a call with fewer builds a closure). `write8(a, v)`,
`write32` and `csrSet` take their two arguments in registers, not as a pair; a `handle`
allocates (`test/firmware/noalloc.kl`). A definition says `!Alloc` on the arrow of its last
λ parameter, and may also say it on the earlier ones (`i64 ->{!Alloc} i64 ->{!Alloc} i64`):
a full call builds no closure, and a partial one is charged `Alloc` (`!Alloc` on an early
arrow alone is an error). That's what an
interrupt handler needs, since it may run in the middle of an allocation. `keelc` names the
first thing in the body that allocates (`def f is !Alloc, but it builds a pair`).
`test/memory/noalloc.kl` is an example. `Alloc` may also be written out, as `keelc check`
prints it, and means the same as leaving it out.

**`Recurse` is implied** the same way (`spec/core.md` §5). A function that refers to its own
recursive group has it, except through calls of itself with all its parameters in tail
position, which compile to jumps; `!Recurse` forbids it. A `!Recurse` function, and everything
it calls, has a call graph without cycles, so its stack use has a bound:

```
def sumTo : i64 -> i64 ->{Panic, Diverge, !Recurse} i64 =
  \i acc. if i < 1 then acc else sumTo (i - 1) (acc + i)      -- a loop
```

`keelc stack FILE` prints the bounds, in bytes on RISC-V (`--target riscv32` for RV32): for
`main`, `def interrupt` with the trap entry's frame, and each `!Recurse` definition the
optimizer kept as a function, with its deepest path. It fails when `main` and an interrupt
together may overflow the stack. Recursion, a loop that grows the stack (`_keel_drop` freeing nested
blocks, so code with `Alloc` has no bound; without it the allocator never runs) or a call of a
closure leaves a bound out, and says why. A
handler's clauses count where its `handle` is.

**Range types.** `type Altitude = u16 in 0 .. 50000` declares a new `Free` type stored as its
base integer (`u16`), constrained to a closed interval inside that integer's range (`type` is a
keyword only at the start of a declaration). Values enter a range type through a literal that
fits or through `e as Altitude`, which checks the bounds at `e`'s width (with `Panic`) unless
inference already knows `e`'s interval fits `0 .. 50000`, in which case it has no `Panic`.
Conversions out (`e as u16`, `e as i32`) work as for plain integers and preserve intervals that
fit the target type.

Inference tracks intervals alongside types from range types, literals, `let` bindings,
bit-masks/shifts (`land`, `lsr`, `lsl`), wrapping/saturating arithmetic, and `if`/`case` joins
(deliberately not from branch conditions like `if x < 10`, keeping types predictable; mutable
`var`s keep their type's interval). For `+ - *`, when the operands share a base integer type and
the result's interval fits it (for `usize`, `u32` so proofs hold on 32-bit targets too), the
operation has no `Panic` and elaborates to `+% -% *%`; otherwise it stays checked and reports
both intervals when a range-typed operand can overflow. Range types are erased to their base
integer before Keel Core (`test/assurance/ranges.kl`).

## Expressions

| Syntax | Core |
|---|---|
| `\x y. e`, `\(x : i64). e`, `\&mut x. e` | λ (parameter types are inferred when possible) |
| `f x y`, `f(&mut x)`, `f &x`, `swap (&mut a) (&mut b)` | application, borrows (several per call; a place borrowed `&mut` can't appear elsewhere in the same call) |
| `let x = e in e`, `let (x, y) = e in e`, `let (x, y, z) = e in e` | let, tuple destructuring (`(a, b, c)` is `(a, (b, c))`) |
| `let ((a, _), P(b, c)) = e in e'` | any pattern `case` takes except a literal, nested: `case e of { ((a, _), P(b, c)) -> e' }`. It must always match (`this let pattern doesn't cover None; use case`) |
| `var x = e in e`, `x := e`, `e; e` | mutable local, assignment, sequencing |
| `if c then a else b` | conditional. Both branches end at `;`: write `if c then (a; b) else d` |
| `if c then a` | `if c then a else ()`, so `a` is a `Unit`; an `else` belongs to the nearest `if` |
| `case e of { Nil -> a \| Cons(x, rest) -> b }` | pattern matching (a case on a `Box` is a case on its contents) |
| `case t of { Node(l, x, r) -> x \| _ -> 0 }` | a last `_ -> e` (or `y -> e`, `y` being the scrutinee) covers the constructors not listed (one default branch in Keel Core; a body covering a single constructor becomes that constructor's branch) |
| `case xs of { Cons(a, Cons(b, _)) -> a + b \| Cons(a, Nil) -> a \| _ -> 0 }`, `case (p, q) of { (Some(x), Some(y)) -> … \| _ -> 0 }` | nested patterns (constructors, pairs, variables and `_` inside each other): flat cases, each alternative falling through to the next when an inner pattern fails. Each value is matched by one case, whose branches hold the alternatives that can still match. A field pattern looks inside a `Box` field; a variable still binds the box. The scrutinee is tested again on fallthrough, so a fallthrough needs a non-linear value. Literal patterns stay at the top level |
| `case c of { '(' -> 1 \| 42 -> 2 \| -1 -> 3 \| _ -> 0 }` | literal patterns: an `if` chain on `==`, which needs a last `_ -> e` or `y -> e` |
| `case n of { x if x < 0 -> -1 \| 0 -> 0 \| _ -> 1 }`, `Cons(c, rest) if c == '+' -> e` | guards, on any alternative: when the `Bool` is false, matching goes on with the next one. Guards run in order and see the pattern's names, but can't use a linear one; their effects are the `case`'s. Some alternative without a guard must cover each constructor. A `let`, `if`, `handle` or λ in a guard needs parentheses |
| `cocase Ord { lt -> \p q. p < q }`, `e.lt` | codata value, observation |
| `handle e with MMIO { read a -> e \| write w -> e }` | handler |
| `read8(4)`, `out(x)`, `putc(c)` | performing an operation (`out` prints a number and a newline, `putc` one byte, `putBytes(s)` an `Array u8`) |
| `getc ()` | read one byte of input (effect `Input`): `0`–`255`, or `-1` at the end |
| `[1, 2]`, `[]`, `x :: xs` | lists: `Cons(1, Cons(2, Nil))`, `Nil`, `Cons(x, xs)`, in patterns too (`case xs of { [] -> … \| [a, b] -> … \| x :: rest -> … }`). They use the `Cons` and `Nil` in scope |
| `Cons(1, Nil)`, `box e`, `unbox e`, `(a, b)` | constructors, boxes, pairs; `(a, b, c)` is `(a, (b, c))`, in types and `case` patterns too |
| `g None (Some(4))`, `Nil[i64]` | a constructor's fields `(…)` and type arguments `[…]` follow its name (or the `]`) with no space. With a space, a parenthesis is the next argument, as after any name: `g None (Some(4))` passes `g` two arguments, and `Some (4)` is an error. In a pattern, `Some (x)` is a parse error |
| `42`, `250u8`, `0x1000_0000`, `-5`, `true`, `()` | literals (width inferred unless suffixed; `_` separates digits) |
| `1.5`, `2.0`, `1e-30`, `-6.5e3` | `f64` literals: a point or an exponent (an integer literal is never an `f64`) |
| `"Hi!\n"` | an `Array u8` of the string's UTF-8 bytes (Haskell-style escapes), a byte per element: a static block, built once at compile time and never freed. `bytes.toList` gives a `List u8` to take apart with `case` |
| `'a'`, `'\n'` | an ASCII character as a `u8` (in expressions only; in types `'a` is an effect variable) |
| `/`, `%` | division truncating toward zero, remainder; panic on division by zero and `min / -1` |
| `x land y`, `lor`, `lxor`, `lsl`, `lsr` | bitwise and, or, xor, shifts (logical for unsigned types, arithmetic for signed) |
| `e as u8` | wrapping conversion between integer types |
| `e as Altitude` | conversion to a range type: unchecked when `e`'s interval fits, otherwise checked with `Panic` |
| `n as f64`, `x as i32` | integer to `f64` (rounded to nearest); `f64` to integer (toward zero, saturating, NaN gives 0) |
| `s.thr_empty`, `s.raw`, `LineStatus(x)`, `LineStatus { thr_empty = 1 }` | bitdata field, raw value, from raw, from fields |
| `Point { x = 1, y = 2 }`, `p.x`, `p { x = 3 }` | record value, field, copy with fields replaced (`case` on `Point`, then `Point(…)`) |
| `+ - *`, `+% -% *%`, `+\| -\| *\|`, `+? -? *?` | checked, wrapping, saturating, Option arithmetic |
| `==`, `<`, `!=`, `>`, `<=`, `>=` | comparisons (the last four are written with `==`, `<` and `if`; operands still evaluate left to right). On `Bool`, only `==` and `!=` |
| `a && b`, `a \|\| b`, `not a` | `if a then b else false`, `if a then true else b`, and a prelude function |
| `f[i64]`, `Nil[i64]` | explicit type arguments (usually inferred), with no space before the `[`: `f [x]` passes a list |

Precedence, loosest first: `;`, then `λ` / `let` / `var` / `if` / `handle` / `:=` (their bodies
extend as far as possible), then `||`, then `&&` (both associate to the right), then the
comparisons, then `::` (to the right), then `+ -` (all variants), then `*` and the bitwise
operators, then `as`, then application, then `.obs` and `[types]`. A `-` directly before a number at the start of an
operand is a negative literal; `n -1` still means `n - 1`.

## Projects and modules

**Modules.** One file is one module. A file starts with its imports:

```
import util                  -- util.kl
import drivers.console       -- drivers/console.kl, known as console
import drivers.led as light  -- drivers/led.kl, known as light
```

Paths are relative to the entry file's directory, and imports load transitively. Only the entry
file may define `main`.

**Names.** A module sees its own declarations, the public declarations of the modules it
imports, and the prelude. An imported name can be used plain (`greet`) or qualified by its
module (`console.greet`, `light.init`). Two imported modules may declare the same name; a plain
use is then ambiguous, and the qualified form picks one:

```
main.kl:8:8: init is ambiguous: it is declared in drivers.console and drivers.led; write console.init or light.init
```

An imported name the prelude also has is ambiguous the same way: after `import std.array`, a
plain `length` is an error, and `array.length` or `prelude.length` picks one. Importing a
module never changes what a prelude name means; only the entry file can replace a prelude
definition, by declaring the name itself.

A declaration marked `private` is visible only in its own file, so two modules can each have a
`private def helper`. A qualifier wins over a projection only when no local variable has that
name: with a local `console`, `console.greet` observes it. Types, constructors and effects are
qualified the same way, in types, expressions and patterns:

```
def code : uart.Status -> i64 = \s. case s of { uart.Ready -> 0 | uart.Busy(n) -> n }
main = handle poll () with uart.Port { get u -> 1 }
```

The operations in a handler's clauses are written plain; an operation name two imported
effects share can't be handled yet.

The loader reports import cycles (`import cycle: a → b → a`), missing modules (at the
`import`), names from a module that isn't imported (`hidden is declared in module b; import b
to use it`), and qualified uses of private or missing names.

**Projects.** `keelc new NAME` creates a directory with a manifest, a `src/main.kl` and a
`.gitignore`. The manifest, `keel.project`, has `key = value` lines:

```
name = modules           # output: build/modules
main = src/main.kl       # the entry file
target = native          # or riscv64, riscv32, rp2350
```

In a project directory, `keelc run`, `keelc check`, `keelc build` and `keelc qemu` need no file
argument. `ref/examples/project/` is an example with nested modules and private helpers.

## Tests

```
test "length of append" =
  length (append (Cons(1, Nil)) (Cons(2, Nil))) == 2
```

A test is a name and a `Bool`. `keelc test [FILE.kl] [-k TEXT]` runs the tests of that file (or of
the project's `main`), not those of its imports; with `-k`, only those whose name contains TEXT.
A file with tests needs no `main`, and its `main` isn't run. `keelc check` checks tests too; the
other commands leave them out.

Each test runs in the evaluator and natively, in a process of its own, so a panic ends only that
test and cells start from their initial values. It passes if it is `true` in both, prints the same
in both, and leaks nothing (`live=0`). The exit code is 1 if any test failed:

```
length of append: ok
baud divisor: FAIL: panic: arithmetic overflow: 4294967295 + 1 in u32
1 of 2 tests failed
```

What a failed test printed follows it, after `  | `. A test may leave unhandled what `main` may
(`spec/core.md` §2.2), but device operations panic when nothing handles them, so give the test a
mock (`ref/test/testing/pass.kl`). Two tests in a file can't share a name, and a program with
tests can't declare its own `getc`, which the test runner uses. A run that takes more than 10 s in
either engine fails.

### Property tests

```
import std.test

test "at most two busy polls" = property (\u.
  (handle wait 0 with MMIO
    { read8 addr -> if draw(4) == 3 then 0 else 32    -- busy one time in four
    | read32 addr -> 0
    | write8 w -> ()
    | write32 w -> () }) < 3) ()
```

`std.test` has `effect Gen { draw : u32 => u32 }`, where `draw(n)` is below `n` and `draw(0)` is any
`u32`, and `property`, which handles it. A generator of anything bigger is a function that performs
`Gen`. keelc runs a property 100 times (`--trials N`), shrinks the first failure to a simpler one,
and prints the values drawn and the command that repeats it:

```
at most two busy polls: FAIL: false (trial 6, shrunk)
  | drew 3
  | drew 3
  | drew 3
  replay: keelc test uart.kl -k 'at most two busy polls' --replay c0000000c0000000c0000000
1 of 1 test failed (seed 1)
```

Shrinking moves draws toward 0, and in the first trial every draw is 0, so let 0 mean the simplest
case: `if draw(4) == 3 then busy`, not `== 0`, which here would poll for ever. The seed is new each
time unless `--seed N` gives it.

A draw is four bytes of input, and past the end of input (at most 1 KiB) draws are 0 and aren't
printed. So a test that reads input itself, such as a parser with `getc`, gets random bytes in the
same way, and `--replay HEX` gives it those bytes. A test whose first run reads no input runs once.

## The prelude

Every program starts with the declarations in `ref/src/Keel/Prelude.hs`, written in Keel:

| Name | What it is |
|---|---|
| `List a` | `Nil \| Cons(a, List a)` |
| `map`, `foldl` | the usual, effect-polymorphic in the function argument |
| `length`, `append`, `reverse` | list utilities |
| `print`, `println` | print an `Array u8`, such as a string literal (`println` adds a newline) |
| `printInt`, `printU64` | print a number in decimal, without a newline |
| `readAll` | every byte of input, as an `Array u8` (effects `Input`, `Diverge`) |
| `Ordering`, `compareInt` | `Less \| Equal \| Greater`, and comparing `i64`s |
| `not` | Boolean negation |

A program may declare any of these names itself. The prelude's version is then left out, along
with every prelude definition that mentions a left-out or redeclared name. A program that defines
its own `List`, or its own `putc` or `putBytes` UART driver, gets none of the prelude's list or
printing functions built on them instead of ones silently built on its definitions. Unused prelude definitions cost
nothing: the optimizer removes them.

## The standard library

Modules under `std` ship with keelc (`ref/std/`, installed with it) and are imported like any
other: `import std.map`, then `map.insert`.

| Module | What it has |
|---|---|
| `std.map` | `Map k v`: ordered maps (AVL trees). `Tip` is the empty map; `insert`, `lookup`, `member`, `delete` take a comparison (`compareInt`, `string.compare`); `size`, `height`, `toList` (in key order) |
| `std.array` | `Array a`: growable arrays with constant-time indexing. `empty`, `make n x`, `length`, `get`, `set`, `push`, `pop`, `fromList`, `toList`, `foldl` |
| `std.bytes` | for `Array u8`, the type of strings: `fromList`, `toList`, `length`, `compare` and `equal` (a word at a time natively), `append`, `slice`, `hash` (FNV-1a) |
| `std.file` | paths and contents are `Array u8`. `read path`: `Option (Array u8)`, in one bulk read (`None` if it can't be opened); `write path bytes` and `appendTo path bytes` (`false` if it can't be written); `open`, `getByte`, `getBytes`, `create`, `openAppend`, `put`, `close` to stream (effect `Files`) |
| `std.loop` | an event loop: `run init step` drives a pure `step : s -> Event -> (s, List Command)`. Events: `Start`, `Listening`, `Accepted`, `Connected`, `Failed`, `Received`, `Closed`, `Timer`; commands: `Listen`, `Connect`, `Send`, `Close`, `After`, `Stop`; `ipv4 127 0 0 1` (effect `Net`; `examples/echo.kl`, `examples/timers.kl`) |
| `std.string` | for `Array u8`: `compare`, `equal`, `concat`, `fromInt`, `fromFloat`, `parseInt` (`Option i64`), `split`, `lines`, `join`, `isDigit`, `isSpace`, `isAlpha`. The ones that walk the bytes have `Diverge` and `Panic` |
| `std.float` | `f64`: `sqrt`, `abs`, `min`, `max`, `isNaN`, `infinity`, `nan`, `toBits`, `fromBits`; `exp`, `log`, `pow`, `sin`, `cos`, `floor` (hosted targets) |
| `std.test` | property tests: `property`, and `draw` (effect `Gen`); see [Property tests](#property-tests) |
| `std.par` | pure structured parallelism: `both` (fork-join pair), `map` (parallel `Array` map), `reduce` (parallel associative fold over an `Array`) |
| `std.thread` | OS threads and linear channels (effect `Thread`, hosted targets): `spawn`, `join`, `channel`, `send`, `close`, `recv` |

```
import std.map
import std.string

def count : List (Array u8) -> map.Map (Array u8) i64 ->{Diverge, Panic} map.Map (Array u8) i64 =
  \ws m. case ws of
    { Nil -> m
    | Cons(w, rest) ->
        let n = case map.lookup string.compare w m of { None -> 0 | Some(k) -> k } in
        count rest (map.insert string.compare w (n + 1) m) }
```

`examples/words.kl` counts the words on stdin this way. Keys and values are `Free`
(copyable).

**Results.** `keelc run` and compiled programs print `main`'s value as constructors, pairs and
numbers, and a list as `[3, 2]` (arrays print the same way). A list is a type with just the
constructors `Nil` and `Cons(a, itself)`, the prelude's or your own. Other recursive data shows
its boxes: `Node(box Leaf, 1, box Leaf)`.

**Floats.** `f64` has `+ - * /` and the six comparisons, with IEEE 754 semantics: they never
panic (`1.0 / 0.0` is infinity, `0.0 / 0.0` NaN), and NaN is unordered, so every comparison
with it is false except `!=`. There are no `%`, `+% +| +?` forms or bit operations on `f64`.
`std.float` has `sqrt`, `abs`, `min`, `max`, `isNaN`, `infinity`, `nan`, `toBits` and
`fromBits` (the IEEE bit pattern as `u64`), and, on hosted targets only, `exp`, `log`, `pow`,
`sin`, `cos` and `floor` from the C library. `string.fromFloat` writes 17 significant digits
without trailing zeros (`0.30000000000000004`, `1.5`, `6.02214076e23`). A program whose result is
an `f64` prints its bit pattern (`result: 0x3ff8000000000000`), which is exact on every target.
RISC-V runs `f64` on RV64 with the D extension; RV32 and the Pico 2 reject it for now.
`-0.0` written as a literal is `0.0` (`float.fromBits 0x8000_0000_0000_0000` is negative zero).

**Arrays** are values: `array.set xs 0 x` returns an array and leaves `xs` as it was. Under the
hood an array nothing else references is updated in place, so a loop that threads one array
through `set` and `push` runs as fast as mutation (spec/memory.md). The built-in operations are
`arrayEmpty`, `arrayNew`, `arrayLength`, `arrayGet`, `arraySet`, `arrayPush` and `arrayPop`,
always applied to all their arguments; `std.array` has them as functions. `arrayCompare a b`
compares two `Array u8` in byte order, giving -1, 0 or 1 (`std.bytes.compare` wraps it). An index out of range
panics.

**Arenas:** `arena (\u. e)` is `e`, but everything `e` allocates is freed at once when it returns
instead of block by block (spec/memory.md, "Arenas"). keelc only accepts it when nothing
allocated inside can escape: the result and every local `e` uses must not be pointers (data,
pairs, closures, arrays), and `e` may perform only built-in effects. For example, building a
tree, measuring it and dropping it: `arena (\u. size (build 20))`. `par`, `parMap`, and
`Thread` operations cannot run inside an arena (each worker may allocate on its own slab,
outside the arena's bump mark), though a parallel worker may open its own arena.

**Parallelism:** `par f g` runs two thunks `Unit -o{…} a` and `Unit -o{…} b` concurrently and
returns `(a, b)`; `parMap f xs` maps a `Free` function `a ->{…} b` over an `Array a` in
parallel, returning `Array b` (`std.par` wraps these as `par.both`, `par.map`, and `par.reduce`).
Branches may only have pure effects (`Alloc`, `Panic`, `Diverge`) — no `IO`, `Shared`, `Thread`,
or user effects — so parallelism is deterministic and requires no `Thread` effect. Because
closures are linear (`-o`), disjoint linear values can be split between the two branches of
`par` without copying. On macOS AArch64 and x86-64 Linux, work runs on a caller-helps worker
pool (sized from CPU count or `KEEL_THREADS`); `keelc run` and freestanding RISC-V execute them
sequentially with the same semantics (`test/par/par-basic.kl`, `test/par/par-map.kl`).

**Threads and channels:** For concurrent I/O, actor pipelines, and long-lived workers, the
built-in `Thread` effect provides OS threads and linear unbounded MPSC-style channels via three
built-in `linear` opaque types: `Task a`, `Sender a`, and `Receiver a` (`std.thread` wraps the
primitives):

- `threadSpawn : (Unit -o{'e} a) ->{Thread, 'e} Task a` spawns an OS thread. The thunk may use
  built-in hosted effects (`Alloc`, `Panic`, `Diverge`, `IO`, `Input`, `Files`, `Net`, `Thread`),
  which propagate into the caller's effect row; user effects and `Shared`/`MMIO`/`Hart` are
  rejected (handlers and static cells stay thread-local).
- `threadJoin : Task a ->{Thread} a` blocks until the thread finishes and returns its result,
  consuming the linear handle (forgetting to join is a linearity error).
- `chanNew : Unit ->{Thread} (Sender a, Receiver a)` creates a channel carrying values of any
  type `a` (including linear values, whose ownership transfers across the channel).
- `chanSend : Sender a -> a -o{Thread} Sender a` enqueues a value and returns the sender for the
  next send; `chanClose : Sender a ->{Thread} Unit` closes the channel and consumes the sender.
- `chanRecv : Receiver a ->{Thread} Option (a, Receiver a)` blocks until a message arrives
  (`Some((v, rx))`) or the channel is closed and drained (`None`, consuming the receiver).

On macOS AArch64 and x86-64 Linux these map directly to `pthread` threads, mutexes, and
condition variables. `keelc run` simulates threads and channels cooperatively in order so
programs can be tested deterministically. Freestanding RISC-V rejects `Thread` operations at
compile time (`test/par/thread-chan.kl`, `test/par/thread-stress.kl`).

## Error messages

Errors name the file, line and column of the innermost expression involved, and show the line:

```
twice.kl:5:7: error [Duplicate]: ["t"] used twice
5 |   \t. consume t + consume t
          ^
```

This covers errors from inference and from the core checker (linearity, effects, references).
Parts elaborated from `&`/`&mut`/`var` code keep the position of the nearest enclosing
expression without references.

## Editor support

`keelc lsp` is a language server (LSP over stdin/stdout):

- **Diagnostics** while you type: parse, module and type errors, from unsaved buffers too. A
  file in a project (a `keel.project` in its directory or above) is checked as part of the
  project, from the project's entry file.
- **Hover** shows the declared type of a top-level name: definitions, constructors and effect
  operations, from the program, the prelude or the built-in effects.
- **Go to definition** jumps to where a top-level name is declared, in this file or an
  imported module (`uart.putc` looks in the module imported as `uart`); on an `import` line,
  to the imported file. Helix: `gd`. It matches by name, so a local variable that shadows a
  top-level name jumps to the top-level one, and prelude names go nowhere.

Put `keelc` on your `PATH` (`cabal install exe:keelc` in `ref/`), then point the editor at it.
To keep it current, enable the repository's hooks once per clone (`git config core.hooksPath
.githooks`): after a commit that changes `ref/src`, `ref/app`, `ref/std` or the `.cabal` file,
`.githooks/post-commit` reinstalls `keelc` in the background (about a minute; log in
`.git/keelc-install.log`).
For Neovim:

```lua
vim.filetype.add({ extension = { kl = "keel" } })
vim.api.nvim_create_autocmd("FileType", { pattern = "keel", callback = function()
  vim.lsp.start({ name = "keel", cmd = { "keelc", "lsp" },
    root_dir = vim.fs.root(0, { "keel.project" }) or vim.fn.getcwd() })
end })
```

For Helix (`languages.toml`):

```toml
[language-server.keel]
command = "keelc"
args = ["lsp"]

[[language]]
name = "keel"
scope = "source.keel"
file-types = ["kl"]
roots = ["keel.project"]
language-servers = ["keel"]
```

For Claude Code, `editors/claude-code/` is a plugin with the language server and a skill for
writing Keel (the workflow, common mistakes, and examples the test suite runs). The repository
is its marketplace. Install it once for every project:

```
claude plugin marketplace add ~/playground/fp     # the repository root
claude plugin install keel@keel
```

It loads in place from the repository, so edits to the skill apply in the next session.

Codex reads the same skill from `~/.agents/skills/`. Link it there once:
`ln -s ~/playground/fp/editors/claude-code/skills/keel ~/.agents/skills/keel`. Inside the
repository, Codex also reads `AGENTS.md`. Codex has no language-server support, so the skill
tells it to run `keelc check` after each edit instead.

Syntax highlighting is a tree-sitter grammar in `editors/tree-sitter-keel/` (`grammar.js`,
`queries/highlights.scm`). For Helix, build it into the runtime directory and link the queries:

```
cd editors/tree-sitter-keel
tree-sitter generate              # after editing grammar.js
tree-sitter build -o ~/.config/helix/runtime/grammars/keel.so .
ln -sf keel.so ~/.config/helix/runtime/grammars/keel.dylib   # newer Helix builds look for .dylib on macOS
ln -sfn "$PWD/queries" ~/.config/helix/runtime/queries/keel
```

The queries are linked but the grammar is copied. With the repository's hooks enabled
(`git config core.hooksPath .githooks`), a commit or pull that changes `src/` rebuilds it
(logged in `.git/keelc-install.log`). A grammar left behind makes Helix show no highlighting at
all, and its log (`hx --health` gives the path) says
`Failed to compile highlights for 'keel': invalid node type …`.

Not yet: types of local variables on hover, completion.

## Debugging

`keelc build -g` adds DWARF debug info to a native build (`OUT.dSYM` next to the executable),
so lldb can break on `.kl` lines, show the source, and name Keel functions in backtraces:

```
$ keelc build -g examples/fact.kl && lldb examples/fact
(lldb) b fact.kl:4
(lldb) run
-> 4     \n. if n < 1 then 1 else n * fact (n - 1)
                ^
(lldb) bt
  * frame #0: fact`fact at fact.kl:4:10
    frame #1: fact`fact at fact.kl:4:32
    frame #2: fact`main at fact.kl:9:12
```

The program is optimized as usual. Inlined code keeps its own lines, so a breakpoint on a
small inlined function stops in its caller. A line with no code of its own left after
inlining (`\n. helper n n`, once `helper` is inlined) takes no breakpoint. Stepping and
breakpoints work; lldb can't print Keel values yet (no variable locations or types), and the
RISC-V target has no debug info yet.

## Hardware access

**Input** has one operation, `getc : Unit => i64`: stdin on the Mac and in the evaluator
(`keelc run` passes its stdin through); on RISC-V, the UART's receive register, with `-1` when no
byte is waiting.

**Files** reads and writes files by name: `openFile : Array u8 => i64` (a handle to read, or
-1), `readByte : i64 => i64` (a byte, or -1 at the end), `readAllBytes : i64 => Array u8` (all
remaining bytes in one bulk read), `createFile` and `appendFile : Array u8
=> i64` (a handle to write: the file emptied, or written after its end), `writeBytes : (i64,
Array u8) => i64` (how many bytes, or -1), `closeFile : i64 => Unit`. On the Mac and on x86-64
Linux they are `fopen`, `fgetc`/`fread`, `fputc` and `fclose`, with paths relative to the current
directory. `keelc run` reads the same files; what a program writes it reads back as written,
and the files are saved when it ends. RISC-V has no file system, so every open there gives -1.
Use `std.file` rather than the handles: `examples/files.kl`, `examples/write.kl`.

**Net** is IPv4 TCP and a clock, as thin socket calls: `tcpListen (address, port)`,
`sockPort`, `tcpAccept`, `tcpConnect (address, port)`, `sockSend (fd, (bytes, from))` (how
many bytes from `from` on the socket took without waiting), `sockRecv fd` (an `Array u8`,
empty when the peer has closed), `sockClose`, `pollWait (fds, timeout)` (each entry `fd · 4 +
1 to read + 2 to write`; the first ready one as `index · 4 + readable + 2 · writable`, -1 on timeout,
-2 when it can't wait) and `clockMs`. On the Mac and on x86-64 Linux they are the C library's
sockets and `poll`; `keelc run` simulates a loopback network inside the program (connections
only to its own listeners, 64 KiB of buffer per socket, and a clock that moves only when it
waits); on RISC-V every listen and connect fails. Use `std.loop` rather than the operations:
its `Send` queues what a connection can't take yet (`examples/bulk.kl`).

**MMIO** is a built-in effect, like `IO`:

| Operation | Type |
|---|---|
| `read8(addr)`, `read32(addr)` | `usize => u8`, `usize => u32` |
| `write8(addr, v)`, `write32(addr, v)` | `(usize, u8) => Unit`, `(usize, u32) => Unit` |

Unhandled, the machine performs them as real (volatile) memory accesses: only on the
freestanding RISC-V target; on the Mac and in the evaluator an unhandled MMIO operation panics.
Handled, they are an ordinary effect, so a driver can be tested against a mock device:
`examples/uart.kl` and `examples/firmware/hello.kl` are the same driver, mocked and on QEMU.

**Hart** is a built-in effect for the processor itself, separate from `MMIO` so that existing
MMIO mocks stay exhaustive:

| Operation | Type |
|---|---|
| `csrRead(csr)` | `usize => usize` |
| `csrSet(csr, bits)` | `(usize, usize) => Unit`: sets the given bits |
| `wfi()` | `Unit => Unit`: sleeps until an interrupt enabled in `mie` is pending |

Unhandled, they are the instructions `csrr`, `csrs` and `wfi`, on the freestanding RISC-V
target only (elsewhere they panic, as MMIO does). A CSR's number is part of the instruction,
so only `mstatus` (0x300), `mie` (0x304), `mcause` (0x342) and `mip` (0x344) can be named;
any other panics. Interrupts can be taken without a trap handler: leave `mstatus.MIE` off,
enable the sources in `mie`, sleep in `wfi` and read `mip` on waking.
`examples/firmware/echo.kl` echoes UART input that way, with timer ticks from the CLINT.
**Interrupt handlers.** `def interrupt : usize ->{…, !Alloc, !Recurse} Unit` is the trap handler: on the
freestanding RISC-V target, an interrupt calls it with `mcause`, and it returns to the
interrupted code with `mret`. It can't have `Alloc`, since it can run in the middle of an
allocation, nor `Recurse`, so its stack has a bound (`keelc stack`), and `main` must have its other effects: an interrupt runs inside `main`, which
turns interrupts on. A function `main` calls may still be interrupted by a handler with
effects that function lacks, such as `Panic`: interrupts are asynchronous. It runs with
interrupts off (until `mret`), on the interrupted stack, and its operations reach the machine
even when the interrupted code is inside a `handle`. Set `mstatus.MIE` (bit 3) to take interrupts through it
(`test/firmware/interrupt.kl`). Everything else panics: an exception (a fault, such as an
access to an address with no device, an illegal instruction or `ecall`), or an interrupt
in a program without `def interrupt`. The runtime prints `panic: trap mcause=… mepc=… mtval=…`
(hex) and exits with 101 (on the Pico 2 the core sleeps). Elsewhere `interrupt` is an ordinary
definition.

**Cells** are static state, on every target: `cell head : u32 = 0` is one integer (0 when no
value is given), `cell ring : [u8; 64]` an array of them, all zero. An element is an integer of
up to 32 bits, or a `usize`. They are reached only through four accesses, with the built-in
effect `Shared`:

| Access | Type |
|---|---|
| `get(c)`, `set(c, v)` | `τ ! Shared`, `Unit ! Shared` |
| `getAt(c, i)`, `setAt(c, i, v)` | the same, `! Shared, Panic`: an index of any integer type, panicking past the end (`arithmetic overflow: … in u64`, from computing the slot); drops the bounds check and `Panic` when `i`'s interval fits `0 .. n-1` |

A cell isn't a value: `n + 1` with `n` a cell is an error that names the accesses. Accesses
don't allocate, so they work in `!Alloc` code, and a function that reads a cell says
`Shared`, so pure code never sees one change. `Shared` can't be handled. Each access is one
load or store of a word, so an interrupt never splits it: a handler and `main` can share a ring
buffer with no lock when only the handler writes `head` and only `main` writes `tail`
(`test/firmware/cells.kl`). Anything that updates several cells at once is the program's
job (turn interrupts off in `mstatus` around it).

**Queues** carry messages from `def interrupt` to `main`, in cells. `queue rx : [Rx; 16]`
holds up to 16 messages of the data type `Rx`, whose constructors are the messages:

```
data Rx = Byte(u8) | Overrun
queue rx : [Rx; 16]

def interrupt : usize ->{MMIO, Shared, !Alloc, !Recurse} Unit = \c. post(rx, Byte(read8(uart)))

def next : Unit ->{Shared, Panic} i64 = \u.
  case receive(rx) of
    { Byte(b) -> b as i64 | Overrun -> -1
    | Lost(n) -> 0 - n as i64      -- n messages were dropped since the last Lost
    | Empty -> 0 }
```

- `Rx` has no type parameters, isn't `linear`, and each field is an integer of up to 32 bits
  or a `usize`. The capacity is a power of two, up to 2^31. `queue` is a keyword only at the
  start of a declaration.
- `post(rx, C(e, …))` is `Unit ! Shared` and never allocates: the constructor is written out
  there and never built. When the queue is full, the message is dropped and counted.
- `case receive(rx) of { … }` has one alternative per message, plus `Lost(n)` and `Empty`,
  each once, with variables for fields and no `_`: nothing can be missed or dropped unseen.
  `Lost(n)` (`n : u32`) comes first whenever messages were dropped since the last one;
  `Empty` when there's nothing. A message's fields are read and its slot freed before its
  alternative runs, so the alternative may receive again. It is `! Shared, Panic`.
- Only `def interrupt`, and what it calls, may `post`; only what `main` calls without going
  through `def interrupt` may `receive`. Each of the queue's words then has one writer, and
  each access is one load or store, so neither side needs a lock (hosted, `main` may call
  `interrupt` itself, which is how `test/cells/queue.kl` tests one).
- `receive` doesn't wait. Waiting is `Empty -> wfi(); …`, but an interrupt that comes between
  the check and the `wfi` is taken then, and `wfi` sleeps until the next one
  (`test/firmware/queue.kl`, where the timer always comes again). Waiting without that gap
  needs interrupts off around the check, and Hart has no `csrClear` yet.

**Tasks** (QEMU's virt board) are handlers at priorities, on the PLIC's interrupt sources:

```
cell count : u32

def rx : Unit ->{MMIO, Shared, Panic, !Alloc, !Recurse} Unit =
  \u. let c = read8(uart) in lock count in set(count, get(count) + 1)

task rx priority 1 on irq 10      -- the UART
task alarm priority 2 on irq 11   -- the RTC
```

- A task names a def of type `Unit ->{…, !Alloc, !Recurse} Unit` without `Diverge`, whose
  effects `main` has too. Priorities are 1 to 7, sources 1 to 1023, one task per source;
  `task` is a keyword only at the start of a declaration.
- The runtime sets each source's priority and enable bit, and turns machine external
  interrupts on in `mie`; `main` still sets `mstatus.MIE`. On an interrupt it claims the
  source, raises the PLIC threshold to the task's priority and runs the task with interrupts
  on, so only a higher priority preempts it; then it puts the threshold back and completes the
  source. `def interrupt` takes every other interrupt, with interrupts off.
- A cell's **ceiling** is the highest priority of the tasks that use it, through what they
  call. Code that runs at a lower priority (`main` runs at 0) may use the cell only inside
  `lock c in e`, which raises the threshold to the ceiling while `e` runs (it is `MMIO`).
  Otherwise: `get(count) in main runs at priority 0, but task high (priority 2) uses count too:
  write lock count in …`. This is the Stack Resource Policy: no data race on a cell, and no
  deadlock. Cells no task uses have no ceiling.
- `test/firmware/tasks.kl` shows preemption and a shared counter; `keelc stack` counts one trap
  per priority level.

**bitdata** declares a register layout over an integer type: fields are a bit (`@ 5`) or an
inclusive range (`@ 1..2`). A bitdata type is distinct from its integer while type checking
(a `LineStatus` can't be passed where a `u8` is expected) and is the plain integer at run time:
field reads compile to a shift and a mask.

## What inference fills in

Keel Core is explicitly typed (`spec/core.md` §4.1). Inference supplies:

- **λ parameter types**, from the type the λ is checked against or from how the parameter is
  used. Top-level definitions always have a declared type, so their λs are checked.
- **Literal widths**: from context, otherwise `i64`.
- **Type arguments** of constructors, cocases and polymorphic definitions, by unification.
- **Effect arguments** of polymorphic definitions: an effect variable gets the union of the
  effects that flow into it. `map (\n. n * 10) xs` instantiates `'e := {Panic}`.
- **λ vs λ°**: a λ that captures a linear value is linear.
- **`Alloc`** in every arrow that doesn't say `!Alloc`, written or inferred; **`Recurse`** likewise.
- **Operations**: `read(4)` is `Perform read 4` when `read` is an operation, not a variable.
- **Shadowing**: allowed; binders are renamed apart (`x~1`), since the core forbids it.

Inference only fills in annotations. The result goes through the full core checker, which has
the final word on linearity, effects and references.

## Limits

- `e.obs`, `e.f` and `e { f = v }` need `e`'s codata or record type to be known at that point;
  add an annotation if it isn't.
- Strings are lists of bytes: simple and uniform, but each character is a heap cell.
