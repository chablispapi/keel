import Keel.Syntax

/-! λK₂ syntax (spec/core.md §2.1): λK₁ with effects, `op(e)`, `handle`, `Unit`, and checked
arithmetic that panics.

Left out of the formalization: integer widths and the wrapping and saturating operators (there
is one integer type, checked against the i64 range), `Diverge` and recursive groups (Theorem 5),
and `==` on `Bool`. -/

namespace Keel.K2

/-- Types over data-type names `D` and effect labels `L`. An effect is a finite set of labels,
kept as a list. -/
inductive Ty (D L : Type) where
  | unit | int | bool
  | fn  : Ty D L → List L → Ty D L → Ty D L   -- τ →ε σ
  | lfn : Ty D L → List L → Ty D L → Ty D L   -- τ ⊸ε σ
  | dat : D → Ty D L
  | box : Ty D L → Ty D L

/-- Σ for λK₂: λK₁'s declarations plus effect declarations. -/
structure Sig where
  Data   : Type
  linear : Data → Bool
  ncon   : Data → Nat
  arity  : (d : Data) → Idx (ncon d) → Nat
  [deq   : DecidableEq Data]
  Label  : Type
  [leq   : DecidableEq Label]
  fields : (d : Data) → (c : Idx (ncon d)) → Vec (Ty Data Label) (arity d c)
  Glob   : Type
  gty    : Glob → Ty Data Label
  /-- `effect l { op₁ : τ ⇒ σ ; … }`: operations are numbered. -/
  nops   : Label → Nat
  opArg  : (l : Label) → Idx (nops l) → Ty Data Label
  opRes  : (l : Label) → Idx (nops l) → Ty Data Label
  /-- The built-in labels: `Panic` has no operations, and `IO`'s return `Unit`. -/
  panic  : Label
  io     : Label
  panic_nops : nops panic = 0
  io_unit : ∀ o, opRes io o = .unit

attribute [instance] Sig.deq Sig.leq

variable (S : Sig)

abbrev Ty' := Ty S.Data S.Label
abbrev Eff := List S.Label

def kind : Ty' S → Kind
  | .unit | .int | .bool | .fn _ _ _ => .free
  | .lfn _ _ _ => .lin
  | .dat d => if S.linear d then .lin else .free
  | .box τ => kind τ

inductive Op where
  | add | sub | mul | eq | lt

mutual
inductive Tm : Nat → Type where
  | var     {n} : Idx n → Tm n
  | glob    {n} : S.Glob → Tm n
  | unit    {n} : Tm n
  | lit     {n} : Int → Tm n
  | tt      {n} : Tm n
  | ff      {n} : Tm n
  | op      {n} : Op → Tm n → Tm n → Tm n
  | if'     {n} : Tm n → Tm n → Tm n → Tm n
  | lam     {n} : Ty' S → Tm (n + 1) → Tm n
  | llam    {n} : Ty' S → Tm (n + 1) → Tm n
  | app     {n} : Tm n → Tm n → Tm n
  | let'    {n} : Tm n → Tm (n + 1) → Tm n
  | con     {n} : (d : S.Data) → (c : Idx (S.ncon d)) → Tms n (S.arity d c) → Tm n
  | case    {n} : Tm n → (d : S.Data) → ((c : Idx (S.ncon d)) → Br (n + S.arity d c)) → Br n
                → Tm n
  | box     {n} : Tm n → Tm n
  | unbox   {n} : Tm n → Tm n
  /-- `op(e)`: operation `o` of label `l`. -/
  | perform {n} : (l : S.Label) → Idx (S.nops l) → Tm n → Tm n
  /-- `handle e with l { opₒ x → clause o }`: one clause per operation, by construction. -/
  | handle  {n} : Tm n → (l : S.Label) → ((o : Idx (S.nops l)) → Tm (n + 1)) → Tm n
inductive Tms : Nat → Nat → Type where
  | nil  {n} : Tms n 0
  | cons {n k} : Tm n → Tms n k → Tms n (k + 1)
inductive Br : Nat → Type where
  | none {n} : Br n
  | some {n} : Tm n → Br n
end

end Keel.K2
