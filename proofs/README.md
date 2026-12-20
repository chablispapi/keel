# Keel Core in Lean

λK₁ from `spec/core.md` §1: syntax, declarative typing, big-step semantics, and proofs of the
three theorems of §1.5, with no `sorry` and no axioms of its own.

Check everything with `lake build` (Lean 4.37.1, pinned in `lean-toolchain`; no dependencies).
The build ends by printing the axioms each theorem rests on: Lean's standard `propext`,
`Classical.choice` and `Quot.sound`, which `simp` and `omega` bring in, and nothing else.

| Module | Spec |
|---|---|
| `Keel/Syntax.lean` | §1.1 syntax, §1.2 kinds |
| `Keel/Typing.lean` | §1.2 rule 1, §1.3 declarative rules |
| `Keel/Semantics.lean` | §1.4 |
| `Keel/Theorems.lean` | Theorem 1: `preservation`; the fuel-indexed evaluator never gets stuck (`noStuck`) and agrees with `⇓` (`typeSoundness`) |
| `Keel/Linearity.lean` | Theorem 2: `⇓` with identities, the ownership ledger, and `linearity` for programs |
| `Keel/Layout.lean` | Theorem 3: rule 2 as a ranking, and `finiteLayout` |

Variables are de Bruijn indices. A context keeps its length under a split, and a linear
binding owned by the other side shows up as a hole.

Typing and evaluation are relations in `Type`, not `Prop`, because sizes and ownership are
computed from their derivations. Terms are a mutual family (`Tm`, `Tms`, `Br`): Lean rejects
nested `Vec`/`Option` occurrences under a changing index. A binder adds variables at the end of
the index (`Tm (n + k)`), so that appending to an environment computes.
