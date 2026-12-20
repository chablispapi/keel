# Keel Core in Lean

λK₁ from `spec/core.md` §1: syntax, declarative typing, big-step semantics, and proofs of the
three theorems of §1.5. λK₂ from §2: effects, and Theorems 1 and 4 of §2.6. No `sorry` and no
axioms of its own.

Check everything with `lake build` (Lean 4.37.1, pinned in `lean-toolchain`; no dependencies).
The build ends by printing the axioms each theorem rests on: Lean's standard `propext`,
`Classical.choice` and `Quot.sound`, which `simp` and `omega` bring in, and nothing else.

### λK₁ (`Keel/`)

| Module | Spec |
|---|---|
| `Keel/Syntax.lean` | §1.1 syntax, §1.2 kinds |
| `Keel/Typing.lean` | §1.2 rule 1, §1.3 declarative rules |
| `Keel/Semantics.lean` | §1.4 |
| `Keel/Theorems.lean` | Theorem 1: `preservation`; the fuel-indexed evaluator never gets stuck (`noStuck`) and agrees with `⇓` (`typeSoundness`) |
| `Keel/Linearity.lean` | Theorem 2: `⇓` with identities, the ownership ledger, and `linearity` for programs |
| `Keel/Layout.lean` | Theorem 3: rule 2 as a ranking, and `finiteLayout` |

### λK₂ (`Keel/K2/`)

| Module | Spec |
|---|---|
| `K2/Syntax.lean` | §2.1: effect sets, `op(e)`, `handle`, `Unit`; `Panic` has no operations and `IO`'s return `Unit` |
| `K2/Typing.lean` | §2.2–2.3: `Typed Γ e τ ε`, with (Sub) and subtyping |
| `K2/Semantics.lean` | §2.5 as a fuel-indexed evaluator under a handler stack, recording a trace |
| `K2/Soundness.lean` | Theorem 4 (`effectSoundness`) and Theorem 1 extended (`typeSoundness₂`) |
| `K2/Examples.lean` | small programs the evaluator runs (`#guard`), so the theorems aren't vacuous |

A trace's top-level events are what escaped the term: operations caught by a frame outside
it, unhandled `out`s, panics. A `caught` event holds what its clause did, since the clause
runs under the frames below. A handler takes its operations out of its body's trace and lets
its clauses' events out instead (`promote`).

Left out of λK₂: integer widths and the wrapping and saturating operators (one integer type,
checked against the i64 range), `Diverge` and recursive groups (Theorem 5), `==` on `Bool`,
and §2.5's big-step rules (the theorems are about the evaluator). All of a handler's clauses
share one effect, which (Sub) makes the same as the spec's union. Theorem 2 for λK₂ (linearity
without panics) isn't proved yet.

### Representation

Variables are de Bruijn indices. A context keeps its length under a split, and a linear
binding owned by the other side shows up as a hole.

Typing and evaluation are relations in `Type`, not `Prop`, because sizes and ownership are
computed from their derivations. Terms are a mutual family (`Tm`, `Tms`, `Br`): Lean rejects
nested `Vec`/`Option` occurrences under a changing index. A binder adds variables at the end of
the index (`Tm (n + k)`), so that appending to an environment computes.
