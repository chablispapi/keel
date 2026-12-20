/-! λK₁ syntax (spec/core.md §1.1–1.2). Variables are de Bruijn indices; the spec's
no-shadowing convention makes the two presentations equivalent. -/

namespace Keel

/-- An index below `n` (a de Bruijn variable, or a constructor of a data type). -/
inductive Idx : Nat → Type where
  | zero {n} : Idx (n + 1)
  | succ {n} : Idx n → Idx (n + 1)
  deriving DecidableEq

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n} : α → Vec α n → Vec α (n + 1)

infixr:67 " ∷ " => Vec.cons

namespace Vec

def lookup : Vec α n → Idx n → α
  | x ∷ _, .zero => x
  | _ ∷ xs, .succ i => lookup xs i

/-- `Γ [ i ]≔ y` -/
def set : Vec α n → Idx n → α → Vec α n
  | _ ∷ xs, .zero, y => y ∷ xs
  | x ∷ xs, .succ i, y => x ∷ set xs i y

/-- `xs ++ ys`, with `xs` in front. The index is `n + k` so that it computes. -/
def append : Vec α k → Vec α n → Vec α (n + k)
  | .nil, ys => ys
  | x ∷ xs, ys => x ∷ append xs ys

def map (f : α → β) : Vec α n → Vec β n
  | .nil => .nil
  | x ∷ xs => f x ∷ map f xs

end Vec

inductive All (P : α → Prop) : Vec α n → Prop where
  | nil : All P .nil
  | cons : P x → All P xs → All P (x ∷ xs)

theorem All.head : All P (x ∷ xs) → P x
  | .cons h _ => h

theorem All.tail : All P (x ∷ xs) → All P xs
  | .cons _ h => h

inductive Mem (a : α) : Vec α n → Prop where
  | here : Mem a (a ∷ xs)
  | there : Mem a xs → Mem a (x ∷ xs)

/-- Types over a set `D` of data-type names. -/
inductive Ty (D : Type) where
  | int | bool
  | fn  : Ty D → Ty D → Ty D   -- free function, τ ⇒ σ
  | lfn : Ty D → Ty D → Ty D   -- linear function, τ ⊸ σ
  | dat : D → Ty D
  | box : Ty D → Ty D

inductive Kind where
  | free | lin
  deriving DecidableEq

/-- Σ: data declarations, constructor field types, and the types of top-level definitions. -/
structure Sig where
  Data   : Type
  linear : Data → Bool
  ncon   : Data → Nat
  arity  : (d : Data) → Idx (ncon d) → Nat
  fields : (d : Data) → (c : Idx (ncon d)) → Vec (Ty Data) (arity d c)
  [deq   : DecidableEq Data]   -- data types have names
  Glob   : Type
  gty    : Glob → Ty Data

attribute [instance] Sig.deq

variable (S : Sig)

def kind : Ty S.Data → Kind
  | .int => .free
  | .bool => .free
  | .fn _ _ => .free
  | .lfn _ _ => .lin
  | .dat d => if S.linear d then .lin else .free
  | .box τ => kind τ

inductive Op where
  | add | sub | mul | eq | lt

mutual
inductive Tm : Nat → Type where
  | var   {n} : Idx n → Tm n
  | glob  {n} : S.Glob → Tm n
  | lit   {n} : Int → Tm n
  | tt    {n} : Tm n
  | ff    {n} : Tm n
  | op    {n} : Op → Tm n → Tm n → Tm n
  | if'   {n} : Tm n → Tm n → Tm n → Tm n
  | lam   {n} : Ty S.Data → Tm (n + 1) → Tm n    -- λ(x:τ). e
  | llam  {n} : Ty S.Data → Tm (n + 1) → Tm n    -- λ°(x:τ). e
  | app   {n} : Tm n → Tm n → Tm n
  | let'  {n} : Tm n → Tm (n + 1) → Tm n
  | con   {n} : (d : S.Data) → (c : Idx (S.ncon d)) → Tms n (S.arity d c) → Tm n
  /-- Case on data type `d`: per constructor, a branch binding its fields, or `none` when the
  default covers it; then the optional default, which binds nothing. -/
  | case  {n} : Tm n → (d : S.Data) → ((c : Idx (S.ncon d)) → Br (n + S.arity d c)) → Br n
              → Tm n
  | box   {n} : Tm n → Tm n
  | unbox {n} : Tm n → Tm n
/-- Constructor arguments. -/
inductive Tms : Nat → Nat → Type where
  | nil  {n} : Tms n 0
  | cons {n k} : Tm n → Tms n k → Tms n (k + 1)
/-- An optional term (a case branch, or the default). -/
inductive Br : Nat → Type where
  | none {n} : Br n
  | some {n} : Tm n → Br n
end

end Keel
