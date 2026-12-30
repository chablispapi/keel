---
name: keel
description: "Write, fix or review Keel code (.kl files), a linear, effect-typed language with its own compiler, keelc. Use whenever a task touches a .kl file, the Keel std library, or asks for a program in Keel, even a small one: Keel is not in your training data, and guessing from Haskell or OCaml produces code that almost parses."
---

# Writing Keel

Keel is new, and it changes from week to week. Trust `keelc` over your memory and over this
page; when they disagree, the compiler is right (and this page needs fixing).

## The loop: check after every definition

1. Write **one** definition, then run `keelc check FILE.kl`. It takes well under a second and
   gives precise errors with a position (`file:line:col: error [Kind]: …`). Fix those before
   writing the next definition: Keel's errors pile up quickly, and the first one is usually
   the real one.
2. `keelc run FILE.kl` runs the reference evaluator and prints `result: …` (main's value).
3. `keelc build FILE.kl -o OUT && KEEL_STATS=1 ./OUT` runs it natively. The output must be
   the same as `run`, and the stats line must say `live=0` (no leaks). A difference between the
   two is a compiler bug: report it, don't work around it.
4. `keelc test FILE.kl` runs the file's tests, `test "name" = <Bool expression>`, both ways and
   checks for leaks. Write one for each function worth checking, instead of a `main` that
   prints: `test "area" = area (Rect(3, 4)) == 12`. A file with tests needs no `main`. `-k TEXT`
   runs those whose name contains TEXT. To try many random cases, `import std.test` and write
   `test "name" = property (\u. let n = draw(100) in <Bool>) ()`: `draw(n)` is a `u32` below `n`,
   and keelc shrinks a failure and prints a `--replay` command for it.

`keelc` is the one on `PATH`, which is also what the language server runs. Its source is the
Keel repository, called **the repo** below: this file lives at
`<repo>/editors/claude-code/skills/keel/SKILL.md`, so the repo is four directories up from its
real path. Resolve symlinks first (`realpath`), because this file is often reached through a
link. The installed binary can be older than the repo. A git hook in the repo reinstalls it in
the background (about a minute) after every commit that changes the compiler, so first look at the end of
`<repo>/.git/keelc-install.log`. If an install is running (the directory
`.git/keelc-install.lock` exists next to the log), wait for it. Don't start a second one: the
two would share a build directory. Reinstall it yourself only when the log is missing, is
older than the compiler change, or ends in `install FAILED`:
`cd <repo>/ref && cabal install exe:keelc --overwrite-policy=always`. When
you're working on the compiler itself, inside the repo, use
`cd ref && cabal run -v0 exe:keelc -- check FILE.kl` to test the uncommitted compiler.

In Claude Code with the keel plugin, the language server reports errors in a `.kl` file right
after each edit. Fix them before moving on, the same as for `keelc check`. Other agents don't
get these diagnostics, so run `keelc check` yourself after each edit.

## Where to look

- `examples/*.kl`, next to this file: tested idioms (basics, state threading,
  collections, effects). The repo's test suite compiles and runs them, so they're correct for
  the current compiler. Copy their shapes.
- In the repo, `spec/surface.md`: the full syntax table, the prelude, the std library and the
  modules.
- In the repo, `ref/std/*.kl`: the std library's source, and the most idiomatic Keel there is.
- In the repo, `ref/examples/` and `ref/test/`: more programs. `ref/test/syntax/grammar.kl` has
  every construct.
- In the repo, `spec/core.md`: what linearity, effects and references mean, when an error
  message isn't enough.

## Shape of a program

```
import std.string                         -- imports first; std.map, std.array, std.file, std.loop

data Shape = Circle(i64) | Rect(i64, i64) -- `linear data` for resources that can't be copied

def area : Shape ->{Panic} i64 =          -- every top-level def has a type
  \s. case s of { Circle(r) -> 3 * r * r | Rect(w, h) -> w * h }

main = printInt (area (Rect(3, 4))); putc('\n'); 0
```

- **Functions:** `\x y. e` is a λ, `f x y` an application, `let x = e in e` a binding,
  and `e1; e2` is sequencing. `let` takes tuples and single constructors apart, nested:
  `let ((a, b), P(c, _)) = t in e`. `if c then e` needs no `else` when `e` is a `Unit`.
- **Effects:** they go in the arrow, `a ->{IO, Panic, Diverge} b`. The ones you'll use most:
  - `Panic`: checked arithmetic (`+ - *` panic on overflow), `/`, array indexing.
  - `Diverge`: recursion that isn't on a part of a parameter (a variable a `case` bound from
    it), such as counting an integer down or reading until end of input. Recursion on a list
    or tree (`length rest`), and calling `map`, `length` or `foldl`, needs none.
  - `IO`: output. `Input`: reading stdin. `Files` and `Net`: files and sockets.
  - `Thread`: OS threads and linear channels (`import std.thread` for `thread.spawn`,
    `thread.join`, `thread.channel`, `thread.send`, `thread.close`, `thread.recv`; linear
    types `Task a`, `Sender a`, `Receiver a`). Hosted targets only (macOS AArch64, x86-64 Linux).
  - **Pure parallelism (`std.par`):** `par.both (\u. e1) (\u. e2)`, `par.map f xs`, and
    `par.reduce f combine z xs` run in parallel on hosted targets with no `Thread` effect —
    branches may only use `{Alloc, Panic, Diverge}` (no `IO`, `Shared`, or user effects).
  - `Alloc`: building or holding a heap block. Every arrow allows it without saying so;
    `->{!Alloc}` forbids it, for code that must not touch the allocator. On RISC-V firmware,
    `def interrupt : usize ->{MMIO, !Alloc, !Recurse} Unit` is the interrupt handler (`test/firmware/interrupt.kl`).
  - `Recurse`: recursion, other than a function calling itself in tail position (a loop). Implied
    like `Alloc`; `->{!Recurse}` forbids it, and so the stack has a bound: `keelc stack FILE`
    prints it. The interrupt handler and every helper it calls need `!Alloc, !Recurse`.
  - Tasks (QEMU virt): `task rx priority 1 on irq 10` after `def rx : Unit ->{…, !Alloc,
    !Recurse} Unit`. A cell a higher-priority task uses is read and written only inside
    `lock c in …` at lower priorities, `main` included (`test/firmware/tasks.kl`).
  - `Shared`: cells, the only mutable state outside functions. `cell n : u32 = 0` or
    `cell buf : [u8; 64]`, read with `get(n)` / `getAt(buf, i)`, written with `set(n, v)` /
    `setAt(buf, i, v)` (`test/cells/cells.kl`). They don't allocate, so an interrupt
    handler and `main` can share them. For messages from the handler to `main`, use a
    queue: `queue rx : [Rx; 16]`, `post(rx, Byte(b))` in the handler and
    `case receive(rx) of { Byte(b) -> … | Lost(n) -> … | Empty -> … }` in `main`
    (`test/cells/queue.kl`).
  - User effects: `effect E { op : A => B }`.
  `keelc check` prints the effects a definition actually has, so copy them from the error.
- **Lists:** `[1, 2]`, `[]` and `x :: rest` build one, and `case xs of { [] -> … | x :: rest -> … }`
  takes it apart. They are short for the constructors `Cons(x, rest)` and `Nil`. `'a'` is a `u8`.
- **Strings** are `Array u8`: a literal `"text"` is a static byte array. `string.concat a b`,
  `string.equal`, `string.compare`, `string.split`; `bytes.length s` or `arrayGet s i` to read
  one; `bytes.toList s` gives a `List u8` to take apart with `case` (`bytes.fromList` back).
- **Recursive data needs no `Box`:** `data Tree = Leaf | Node(Tree, i64, Tree)` builds
  with `Node(l, v, r)` and matches with `Node(l, v, r) -> sum l + v + sum r`; keelc adds the
  boxes. Only fields written with `Box` need `box`/`unbox`.
- **Records:** `record Point { x : i64, y : i64 }`, built with
  `Point { x = 1, y = 2 }`, read with `p.x`, copied with `p { x = 3 }`, and still
  matched by position: `case p of { Point(a, b) -> … }`. `linear record` for resources.
- **Printing:** `println "text"` and `print s` take an `Array u8`; `printInt n` (no newline),
  `putc('\n')`, `out(n)` (number plus newline). Numbers become text with `string.fromInt n`.
- **Integers:** widths are inferred from context, otherwise `i64`. Convert with `e as u8`, which
  wraps. Use `+%` to wrap, `+|` to saturate, `+?` to get an `Option`.
- **Range types:** `type Altitude = u16 in 0 .. 50000` declares a bounded integer stored like
  `u16`. Enter via a fitting literal or `e as Altitude` (unchecked when `e`'s interval already
  fits, otherwise checked with `Panic`). `+ - *` drop `Panic` when the operands' intervals fit
  the base type, and `getAt`/`setAt` on `cell buf : [τ; n]` drop `Panic` when the index's
  interval fits `0 .. n-1` (`test/assurance/ranges.kl`).
- **Floats:** `f64` only, with literals `1.5`, `2.0`, `1e-9`. `+ - * /` and comparisons never
  panic (IEEE: `inf`, `NaN`). Convert with `n as f64` and `x as i64` (truncates, saturates).
  `import std.float` for `float.sqrt`, `abs`, `min`, `max`, `isNaN`, and on hosted targets
  `exp`, `log`, `pow`, `sin`, `cos`, `floor`. Print with `string.fromFloat x`. Not on RV32.

## Mistakes you will make

Each of these has tripped up someone who had the spec open:

| You write | What happens | Write instead |
|---|---|---|
| a def recursing on an integer (`f (n - 1)`) or a rebuilt value, typed `i64 -> i64` | `EffectMismatch … got i64 →{Diverge, Panic} i64` | the effects from the error: `i64 ->{Panic, Diverge} i64`. Recursion on a `case`-bound part of a parameter needs no `Diverge` |
| `f (unbox rest)` or `Cons(x, box ys)` on a `List` | `expected Box …, got List[…]`, or `expected List[…], got Box List[…]` | `f rest`, `Cons(x, ys)`: only fields declared with `Box` hold boxes |
| `box f x` | `applying a non-function of type Box (…)` | `box (f x)` |
| a variable named `as`, `main`, `linear`, `in`, `of`, `with`, `mut`, `land` or another keyword | `parse error … unexpected reserved word "as"` | another name: `ts`, `prog`, `isLin` |
| `def n : i64 = twice 3`, or any top-level value that isn't a λ (a list, a call) | `keelc check` accepts it, but `keelc run` can end in `<<loop>>` and `keelc build` says `not supported yet: top-level definition n that is neither a λ nor a cocase` | a function of Unit, `def n : Unit -> i64 = \u. twice 3`, called as `n ()` |
| `Some (4)` or `Cons (x, rest)`, with a space | `Some has 1 field: write Some(…), with no space before the parenthesis`; in a pattern, a parse error | `Some(4)`: a constructor's fields follow its name with no space. With a space, `g None (Some(4))` passes `g` two arguments |
| `'+' :: rest` or `Cons('+', rest)` in a pattern | parse error: literals only work as the top-level alternatives | a guard: `c :: rest if c == '+' -> …` |
| `f [i64] x`, a type argument after a space | `Unbound: i64`: `[` after a space starts a list | `f[i64] x` |
| `map.insert k v m` | type error: no type classes | pass the comparison: `map.insert compareInt k v m`, `string.compare` for strings |
| an unused linear value | `Dropped: x is linear but unused` | consume it (pass it on, or match it to the end) |
| `_ -> …` covering constructors with linear fields | `Dropped: _ drops Full's linear field of type Tok; list Full to use it` | list those constructors and consume their fields |
| `arena (\u. buildList 10)` | `arena: the result is a pointer` | return a number from it: `arena (\u. length (buildList 10))` |
| a fallthrough nested pattern on `linear data` | `a linear value can't be matched twice` | cover every constructor at each level |
| `if c then a else b; e` meaning `else (b; e)` | `;` binds looser than `if`, so `e` runs after either branch; often `expected Unit, got …` on the `then` branch | parenthesize the branch: `else (b; e)` |
| `if c then a; b else d` | `parse error: unexpected KwElse`: a `then` branch ends at `;` too | `if c then (a; b) else d` |
| `if c then 5; e`, an `if` without `else` whose branch has a value | `expected Unit, got an integer` | give it an `else`, or make the branch a `Unit` |
| `case o of { Some(n) if n == 1 -> … \| None -> … }` | `Some is only matched with a guard; add Some(…) -> …` | an alternative without a guard for each constructor, or a last `_ -> …` |
| a guard that uses a linear variable: `(t, n) if spend t == 1 -> …` | `a guard can't use a linear value: an alternative still needs it` | test it in the alternative's body, where it can be consumed |
| `let Some(x) = e in …` | `this let pattern doesn't cover None; use case` | `case e of { Some(x) -> … \| None -> … }` |
| `!Alloc` on an early arrow but not the last, as in `i64 ->{!Alloc} i64 -> i64` | `only its last parameter's arrow can be !Alloc` | put it on the last arrow too: `i64 ->{!Alloc} i64 ->{!Alloc} i64`, or only the last |
| `swap (&mut x) (&mut x)`, `f (&mut x) (&x)` or `f (&mut x) x` | `[AliasConflict] x cannot be borrowed mutably twice in the same call` (or `… read while mutably borrowed …`) | borrow distinct places, or copy first: `let v = x in f (&mut x) v` |
| `let g = swap (&mut x) in …` (fewer arguments than a borrowing def takes) | `[RefEscape] partial application of swap, which takes reference parameters` | give every argument in one call |
| `x + 1` or `x * 2` with `x : f64` | `expected f64, got an integer` | `x + 1.0`: an integer literal is never a float |
| `x % 2.0`, `x +% y` or `x land y` on `f64` | `f64 has only + - * / and comparisons` | `x - float.floor (x / 2.0) * 2.0` for a remainder (hosted) |
| `printInt x` or `out(x)` with `x : f64` | `expected i64, got f64` | `println (string.fromFloat x)`, or `out(x as i64)` |
| `n + 1` with `cell n : u32` | `cell n is read with get(n) and written with set(n, v)` | `get(n) + 1`: a cell isn't a value |
| `cell total : i64` | `a cell holds an integer of up to 32 bits, or a usize` | `u32`, `i32` or `usize` |
| `def interrupt` doing `out(…)` when `main` never prints | `def interrupt has effects {IO} that main doesn't` | `main` must have the handler's effects: give it the operation too, or drop it from the handler |
| `case receive(rx) of { Byte(b) -> … \| _ -> … }` | `receive(rx): _ would hide a message` | an alternative for each message, plus `Lost(n)` and `Empty` |
| `post(rx, m)` with `m` a variable, or `post` in a function `main` calls | `m is a Rx constructor written out there`, or `only def interrupt, and what it calls, posts to a queue` | `post(rx, Byte(b))`, in the handler's side only |
| a `forall 'e` function that handles `Log` around a `'e` argument, called with a `Log`-performing function | `quiet handles Log around code with effect 'e, and here 'e has Log` | handle the argument's `Log` before passing it: `quiet (\u. handle … with Log { … })` |
| `test "reads" = sample(1) == 2` with `effect Sensor { sample : … }` | `test "reads" performs {Sensor}` | handle it in the test: `(handle … with Sensor { sample i -> … }) == 2` |
| a mock in a `property` that retries on 0: `if draw(4) == 0 then busy else ready` | `no result after 10 s (trial 1, on empty input: every draw is 0)` | let 0 be the simplest case: `if draw(4) == 3 then busy else ready` |
| `effect E { op : Unit => (Unit ->{E} i64) }`, or the same through data or another effect | `E's operations pass a function that may perform E` | pass plain data through the operation, or a function that performs only other effects |
| a helper called from `def interrupt` without `!Recurse` | `def interrupt is !Recurse, but it calls a function that may recurse` | give the helper `!Recurse` too: `Unit ->{MMIO, !Alloc, !Recurse} Unit` |
| `n * fact (n - 1)` in a `!Recurse` def | `def fact is !Recurse, but it refers to fact, in its own recursive group, other than as a self tail call` | an accumulator, so the call is the last thing: `go (n - 1) (acc * n)` |
| `get(count)` in `main` or a lower-priority task when a task of priority 2 uses `count` | `get(count) in main runs at priority 0, but task high (priority 2) uses count too: write lock count in …` | `lock count in get(count)`; parenthesize it before `;`: `(lock count in set(count, 1)); …` |
| `lock c (\u. …)` | `parse error: expecting keyword KwIn` | `lock c in …`: no λ, since tasks are `!Alloc` |
| `write8 p` with `p` a pair variable, in a `!Alloc` function | `… is !Alloc, but it uses p, which holds a heap block` | write the pair at the call, `write8(a, v)`: then the two words go in registers |
| `p.x` on data | `can't tell the type before .x (got P); add a type annotation`. Ignore the hint: `.f` is for records, codata and bitdata, not data | declare it as a `record`, or match: `case p of { P(x, _) -> x }` |
| `s.uses` on a `linear record` (or one with a linear field) | `Dropped: _ is linear but unused`: reading one field drops the others | take it apart: `case s of { Slot(t, n) -> … }`; `s { uses = 0 }` is fine when the replaced field isn't linear |
| `Point { x = 1 ; y = 2 }` | `parse error: expecting }` | a record value separates fields with `,`: `Point { x = 1, y = 2 }` (only a declaration also takes `;`) |
| `Point { x = 1 }` for a record with more fields | `Point { … } has no field y; write every field` | write every field; to change some, update an existing one: `p { x = 1 }` |
| `case "abc" of { Cons(c, rest) -> … }`, `append "a" "b"` or `length "abc"` | `expected List[?53], got Array[u8]`: a string is an `Array u8`, not a list | `bytes.toList "abc"` to match it, `string.concat "a" "b"`, `bytes.length "abc"` |
| your own `def putBytes` (or `putc`) | `Unbound: println`: the prelude's printing is built on those names, so it leaves its versions out | name yours something else |
| `a + b` on range types that can overflow their base type, without `Panic` | `a + b can overflow u16: 0..50000 + 0..50000 reaches 100000; this makes the function Panic` | widen first (`(a as u32) + (b as u32)`), tighten the range, or add `Panic` |
| `x as Altitude` from a wider integer, without `Panic` | `x as Altitude can fail: 0..65535 does not fit 0..50000; this makes the function Panic` | add `Panic` at the input boundary, or narrow `x`'s type or interval first |
| `50001` where `Altitude` (`0 .. 50000`) is expected | `literal 50001 is out of range for Altitude (0..50000)` | use a literal inside the declared interval |
| `getAt(buf, i)` on `cell buf : [u8; 4]` with `i : usize in 0 .. 4`, without `Panic` | `getAt(buf, i) can be out of bounds: 0..4 does not fit 0..3; this makes the function Panic` | use `0 .. 3` (the upper bound is inclusive) |
| `par (\u. out(1)) (\u. 2)` (or `parMap` with `IO`/`Shared`/user effects) | `par: branch performs IO; only pure effects (Alloc, Panic, Diverge) are allowed` | keep `par`/`parMap` pure, or use `thread.spawn` + `thread.channel` (`Thread` effect) for effectful concurrency |
| `arena (\u. par …)` | `arena: par/parMap cannot run inside an arena` | put `arena` inside a `par` branch instead of putting `par` inside `arena` |
| forgetting `thread.join h` or `thread.close tx` | `Dropped: h is linear but unused` | always `thread.join` every `Task`, `thread.close` every `Sender`, and drain every `Receiver` to `None` |
| `thread.spawn (\u. userOp ())` (or reading a `cell` inside `thread.spawn`) | `threadSpawn: spawned thread performs …; user effects and Shared/MMIO/Hart are not allowed across threads` | handle user effects inside the spawned thunk, and communicate across threads via channels instead of `cell`s |

## Idioms

- **Nested patterns** are fine and preferred: `case xs of { a :: b :: _ -> … | _ -> … }`
  and `case (a, b) of { (Some(x), Some(y)) -> … | _ -> … }`. A pattern inside a `Box` field
  looks through the box, and a `case` on a boxed value matches its contents.
- **Guards** test what a pattern bound: `c :: rest if isDigit c -> …`. When the test is false,
  matching goes on with the next alternative, so prefer them to an `if` that repeats a later one.
- **State is threaded:** a parser takes the input and returns `(result, rest)`. A counter or an
  environment is an extra parameter, returned with the result. Write this out; don't reach for
  a monad.
- **Loops are tail-recursive helpers** with an accumulator (`sumTo i acc`), and they run in
  constant stack. A `var x = e in …` with `x := e` is a local mutable variable, and a `&mut x`
  parameter lets a callee update it.
- **Collections:** `std.map` for lookup tables, `std.array` for indexing (`array.push`,
  `array.get`, `array.set`). Arrays are values, and threading one through updates updates it in
  place. After `import std.array`, write `array.length`: a plain `length` is ambiguous with
  the prelude's.
- **Interfaces** are codata: `codata Order a { lt : a -> a -> Bool }`, built with `cocase` and
  used as `o.lt x y`.
- **Devices and mocks** are effects. Code performs `sample(n)`, and
  `handle e with Sensor { sample i -> … }` decides what that means; the clause's value is the
  operation's result. A mock that must remember something keeps it in a `cell`; each test
  starts with cells at their initial values.
- **Text building:** `string.concat acc piece` (in place when `acc` is used only there) or
  `arrayPush acc byte`; `string.join`, `string.split` and `string.lines` handle the common cases.

## When you're done

- `keelc check` is clean, and `run` and the native build print the same output with `live=0`.
- If you learned something that would have saved you time, and it's true of the current
  compiler, add it to the table above (in this file, at its real path in the repo). If it needs
  an example, add one to
  `examples/` next to it, and register it in the repo's `ref/test/Native.hs` next to the other
  skill examples, so it stays true.
