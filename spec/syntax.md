# Lighter syntax: proposal (draft, 2026-12-30)

Status: steps 1 and 3, and `List` without `Box`, are in the compiler and in `surface.md`;
`[a, b]` and `::` are not. The grammar was prototyped in a scratch copy of `keelc` first
([Prototype](#prototype)).

## The problem

Keel reads well but is noisy to write. In `ref/selfhost` and `ref/std` (about 12,300 lines
without blanks and comments):

- `box` and `unbox` appear 3,552 times. Your own recursive data needs neither, but the prelude's
  `List`, the type used most, does: `Cons(1, box Cons(2, box Nil))`.
- A `let` pattern is one flat tuple, so nested results take two steps. About 250 places read like
  `let (dt, ts) = declsP ts in let (ds, tests) = dt in …`.
- `else` is mandatory, so imperative code is full of `(if c then e else ());`.
- A condition on what a pattern bound has to go inside the alternative, as an `if`, and can't fall
  through to the next one.
- Declarations separate fields with `;` and values with `,`. The skill lists both mix-ups.

This proposal changes only the front end. Everything below becomes terms the parser already
builds, so Keel Core and the Lean proofs don't change.

## Step 1: `let`, `if` and separators

### Patterns in `let`

```
let ((ds, tests), ts) = declsP ts in …
let Drv(next, socks, timers, rot) = d in …
```

- **Syntax:** `let p = e in b`, where `p` is any pattern `case` accepts: names, `_`, tuples and
  constructors, nested.
- **Meaning:** `case e of { p -> b }`. A name or a flat tuple still gives today's `Let` and
  `LetPair`.
- **The pattern must always match.** `let Some(x) = e in …` is an error, `NonExhaustive`. For
  `let`, the message should say so directly: `this let pattern doesn't cover None; use case`.
- **Linearity:** as in `case`. A linear part that is bound and not used is `Dropped`.

### `if` without `else`

```
if n == 1 then out(1);
out(2)
```

- **Meaning:** `if c then a` is `if c then a else ()`, so `a` must be `Unit`.
- **Nesting:** an `else` belongs to the nearest `if`.
- **A `then` branch now ends at `;`,** as an `else` branch already does. Today
  `if c then a; b else d` puts `a; b` in the `then` branch. Without this change,
  `if c then a; b` would run `b` only when `c` holds. The old form becomes a parse error at
  `else`, never a silent change of meaning, and is written `if c then (a; b) else d`. No file in
  the repository uses it.

### `,` in declarations

```
record Point { x : i64, y : i64 }
bitdata LineStatus : u8 { data_ready @ 0, thr_empty @ 5 }
effect Sensor { sample : i64 => i64, reset : Unit => Unit }
```

`record`, `codata`, `effect` and `bitdata` accept `,` as well as `;`. The documentation uses `,`.

Values keep `,` only. In `Point { x = 1; y = 2 }` the `;` is sequencing, so `1; y` is already an
expression.

## Step 2: lists

### `List` without `Box`

The prelude's declaration becomes

```
data List a = Nil | Cons(a, List a)
```

and `keelc` adds the box, as it does for any recursive data (`surface.md`). The
type in Core is the one it is today, with the same layout and the same in-place reuse.

```
def length : forall (a : Free). List a ->{Panic} i64 =
  \xs. case xs of { Nil -> 0 | Cons(x, rest) -> 1 + length rest }
```

**This breaks existing code:** `rest` is now a list, not a `Box`, so `unbox rest` and
`Cons(x, box ys)` are type errors. See [Migration](#migration).

### `[a, b]` and `::`

| Syntax | Meaning |
|---|---|
| `[]`, `[a, b]` | `Nil`, `Cons(a, Cons(b, Nil))` |
| `x :: xs` | `Cons(x, xs)` |

Both work in expressions and patterns:

```
def append : forall a. List a -> List a -o List a =
  \xs ys. case xs of { [] -> ys | x :: rest -> x :: append rest ys }

case xs of { [a, b] -> a + b | a :: _ -> a | [] -> 0 }
```

- **Precedence:** `::` associates to the right. It binds looser than `+` and tighter than the
  comparisons, so `x + 1 :: f rest` is `(x + 1) :: (f rest)`.
- **Names:** they stand for the `Cons` and `Nil` in scope, so a program with its own `List` can
  use them too, if its tail has no written `Box`.
- **`[…]` is a `List`,** not an `Array`. String literals stay `Array u8`.
- **Type arguments need no space before `[`:** `id[i64] 3`. This is already the rule for
  constructors. After a space, `[` starts a list, so `f [1, 2]` passes one. Today `id [i64] 3` is
  accepted too; no file in the repository writes it.

They come after the `List` change because, with today's `List`, `x :: rest` would need `rest` to
be a box in a pattern and a list in an expression.

## Step 3: guards

It doesn't depend on step 2 and can land before it (the examples use `::`).

```
case ts of
  { c :: rest if c == '+' -> plus rest
  | c :: _ if isDigit c -> number ts
  | _ :: _ -> other ts
  | [] -> done }

case n of { x if x < 0 -> -1 | 0 -> 0 | _ -> 1 }
```

- **Syntax:** `p if g -> e`, on any alternative of a `case`, literals included. `g` is a `Bool`
  expression that sees the names `p` binds. A `let`, `if`, `handle` or λ in a guard needs
  parentheses.
- **Meaning:** if `p` matches and `g` is false, matching goes on with the next alternative. Guards
  run in the order written, each at most once. They become `If` in Core.
- **Effects:** a guard may have effects, and they count as the `case`'s.
- **Every alternative can't be guarded.** A guarded one doesn't count towards covering its
  constructor. `case Some(1) of { Some(n) if n == 1 -> 1 | None -> 0 }` is an error:
  `Some is only matched with a guard; add Some(…) -> …`.
- **Linear values:** a guard can't use one, since the alternative or a later one still needs it. It
  can use the fields that aren't linear. Guards on the same constructor match the value once, so
  they work on linear data:

```
linear data T = T(i64) | U(i64)

def use : T -> i64 =
  \t. case t of { T(n) if n == 0 -> 100 | T(n) -> n | U(n) -> n +% 1 }
```

  After a guard, a final `_` or a name can't cover a linear value, as with nested patterns today.

### The matcher has to change first

This is done. `match` in `Parser.hs` used to split the alternatives into runs of the same kind
(constructors, then variables, and so on) and copy what follows a run into each place that can
fall through to it. Nested patterns alone could already double the code with each run, and guards
make alternating runs natural:

| `A(n) if … -> …` then `_ if … -> …`, repeated | 2 times | 4 | 6 | 8 | 10 |
|---|---|---|---|---|---|
| copies of the last alternative, runs | 4 | 16 | 64 | 256 | 1024 |
| copies, one `case` for all alternatives | 2 | 2 | 2 | 2 | 2 |

So `match` now keeps the alternatives together: one `case` per value, where each constructor's
branch gets, in order, the alternatives that name it and those that start with a variable or `_`.
An alternative that starts with `_` is still copied once per constructor named, as before.

This also accepts complete matches that the runs rejected as `NonExhaustive`, such as
`{ (Some(x), Some(_)) -> … | (_, None) -> … | (None, _) -> … }`.

## What this doesn't fix

The `List` change removes fewer boxes than the total suggests. A count by script finds 628
`Cons(…, box …)` and 430 `unbox` of a list's tail: about 1,060 of the 3,552, or 30%. The script
misses tails that were renamed or passed on, so the real share is somewhat higher.

Many of the others come from types in the self-hosted compiler that write `Box` themselves, such
as `EApp(Box Term, Box Term)`. Where a type is recursive, those boxes can go today, with no
language change. That is a separate cleanup.

## Migration

Step 1 needed none. For step 2, everything moved in one commit, since the prelude has one `List`:

1. A throwaway build of `keelc` listed every `box` and `unbox` whose contents are a `List`, by
   type, and a script removed them (2,282) and wrote `List t` for `Box (List t)` in types.
2. Eleven files declare their own `List` with a `Box`. They stay valid and as they were.

`keelc check` says the same about every file as before, effects included. The generated code needed
a fix first: a box that `keelc` added was unwrapped where its branch starts, which held a second
reference, while `unbox` in the source stands where the value is used. The optimizer now moves the
first to the second, so written and added boxes compile to the same code.

A program outside the repository gets a `Mismatch` between `Box …` and `List …` at each place to
fix.

## Prototype

About 120 lines changed in `Parser.hs`, covering all the syntax above and the new `match`.
`List` was tested as a program's own `data List a = Nil | Cons(a, List a)`, not by changing the
prelude.

| Checked | Result |
|---|---|
| `keelc check` on all 244 `.kl` files, old against new | identical output for every file |
| lists: `length`, `append`, `sum`, nested `[a, b]` and `a :: b :: _` patterns | the evaluator and the native build agree, `live=0` |
| nested `let`, with data and with linear parts | the same |
| `if` without `else`, and `if` with `else` after it | the same |
| `let Some(x) = …`; an unused linear part; `if true then 5; 0` | rejected: `NonExhaustive`, `Dropped`, `Mismatch` |
| guards: on lists, data, pairs, integers and linear data; fallthrough; a pattern name that shadows an outer one | the evaluator and the native build agree, `live=0` |
| all alternatives of a constructor guarded; a non-`Bool` guard; a linear value used in a guard | rejected |
| `keelc asm` on the 100 example and test programs that build, old against new | identical |
| `,` in `record`, `codata`, `effect` and `bitdata` | accepted; evaluator only |

Using a linear value in a guard said `["m%_0"] used twice` in the prototype. The compiler now says
that a guard can't use one.

Not prototyped: the self-hosted parser, the new messages, the prelude's `List`, and the migration.
`cabal test all` was not run on the prototype.

## What changes

1. **Both parsers** (`Keel/Parser.hs`; `selfhost/lexer.kl` and `selfhost/parser.kl`). The tree
   they print has no new nodes, but the new `match` gives a different tree for some nested
   patterns, so both change together.
2. **`NonExhaustive` and `Mismatch` messages** in `Keel/Infer.hs`, and `selfhost/checker.kl` where
   it must reach the same verdict.
3. **The prelude:** `Keel/Prelude.hs` and `selfhost/prelude.kl` (step 2).
4. **Every `.kl` file that uses `List`** (step 2).
5. **The tree-sitter grammar.**
6. **Docs:** `surface.md`, `tour.md`, and the skill: its examples, its advice on `box`, and the
   rows of its mistakes table that no longer apply.

Step 1 is useful alone and breaks nothing in the repository, so it lands first. In step 3, the new
`match` is a commit of its own, checked by the unchanged assembly.

## Deferred

- **Patterns in λ parameters,** `\(a, b). e`. Useful with `map` and `foldl`, and the same
  translation as `let`, but `\(x : i64). e` already uses those parentheses. Do it after step 1.
- **Names for effect rows,** such as `effects Parse = {Panic, Diverge}`. About half the
  definitions counted above mention `Panic` or `Diverge`. This touches types and error messages,
  so it needs its own proposal.
- **Literals inside patterns,** `'+' :: rest`. They need `match` to mix literals and constructors.
  With step 3, `c :: rest if c == '+'` says the same.
- **Array literals.**

## Open questions

- **Should `;` in declarations go away?** Accepting both is painless, but leaves two ways to write
  one thing. The proposal keeps both; a formatter could settle it.
- **Should `Nil` and `Cons` stay in the documentation?** They remain valid. I'd teach `[]` and
  `::` first, and mention the constructors once.

## Verification

- `test/syntax/`: each new form, with the exact message for each rejected one: a `let` pattern that
  can fail, `if` without `else` on a non-`Unit` branch, `if c then a; b else d`, and `id [i64] 3`.
- Guards: each rejected case above with its exact message, and a test that ten alternating guards
  don't multiply the code.
- Both parsers print the same tree for all of them.
- Step 2: the same assembly before and after for each example.
- `cabal test all` passes after each step.
