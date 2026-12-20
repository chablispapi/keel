# Keel Core in Agda

λK₁ from `spec/core.md` §1: syntax, declarative typing, big-step semantics, and proofs of the
three theorems of §1.5, with no postulates.

Check everything with `agda Everything.agda` (Agda 2.8, standard-library 2.4).

| Module | Spec |
|---|---|
| `Keel/Syntax.agda` | §1.1 syntax, §1.2 kinds |
| `Keel/Typing.agda` | §1.2 rule 1, §1.3 declarative rules |
| `Keel/Semantics.agda` | §1.4 |
| `Keel/Theorems.agda` | Theorem 1: preservation; the fuel-indexed evaluator never gets stuck and agrees with `⇓` |
| `Keel/Linearity.agda` | Theorem 2: `⇓` with identities, the ownership ledger, and `linearity` for programs |
| `Keel/Layout.agda` | Theorem 3: rule 2 as a ranking, and `finite-layout` |

Variables are de Bruijn indices. A context keeps its length under a split, and a linear
binding owned by the other side shows up as a hole.
