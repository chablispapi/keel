import Keel.Syntax

/-! λK₁ declarative typing (spec/core.md §1.2–1.3).

A context keeps its length under splits so de Bruijn indices mean the same thing in every
subterm: a linear binding sent to the other side of a split becomes a hole (`none`). -/

namespace Keel

variable {S : Sig}

abbrev Ctx (S : Sig) (n : Nat) := Vec (Option (Ty S.Data)) n

def Free (τ : Ty S.Data) : Prop := kind S τ = .free

/-- Well-formedness rule 1 (no hidden resources). Rules 2 and 3 come with Theorem 3. -/
def NoHiddenResources (S : Sig) : Prop :=
  ∀ d c, S.linear d = false → All (Free (S := S)) (S.fields d c)

def FreeEntry : Option (Ty S.Data) → Prop
  | none => True
  | some τ => Free τ

abbrev FreeCtx (Γ : Ctx S n) : Prop := All FreeEntry Γ

/-- Extend Γ with a constructor's fields (field 0 is variable 0). -/
def bind (ts : Vec (Ty S.Data) k) (Γ : Ctx S n) : Ctx S (n + k) := (ts.map some).append Γ

/-- `Split Γ Γ₁ Γ₂` is Γ ≔ Γ₁ ⋈ Γ₂: each linear binding goes to exactly one side, free
bindings to both. -/
inductive Split : Ctx S n → Ctx S n → Ctx S n → Type where
  | nil   : Split .nil .nil .nil
  | hole  : Split Γ Γ₁ Γ₂ → Split (none ∷ Γ) (none ∷ Γ₁) (none ∷ Γ₂)
  | share : Free τ → Split Γ Γ₁ Γ₂ → Split (some τ ∷ Γ) (some τ ∷ Γ₁) (some τ ∷ Γ₂)
  | left  : kind S τ = .lin → Split Γ Γ₁ Γ₂ → Split (some τ ∷ Γ) (some τ ∷ Γ₁) (none ∷ Γ₂)
  | right : kind S τ = .lin → Split Γ Γ₁ Γ₂ → Split (some τ ∷ Γ) (none ∷ Γ₁) (some τ ∷ Γ₂)

def opTy : Op → Ty S.Data
  | .add => .int
  | .sub => .int
  | .mul => .int
  | .eq  => .bool
  | .lt  => .bool

variable (S) in
mutual
/-- `Typed Γ e τ` is Γ ⊢ e ∶ τ. -/
inductive Typed : Ctx S n → Tm S n → Ty S.Data → Type where
  | var   : Γ.lookup i = some τ → FreeCtx (Γ.set i none) → Typed Γ (.var i) τ
  | glob  : FreeCtx Γ → S.gty f = τ → Typed Γ (.glob f) τ
  | lit   : FreeCtx Γ → Typed Γ (.lit m) .int
  | tt    : FreeCtx Γ → Typed Γ .tt .bool
  | ff    : FreeCtx Γ → Typed Γ .ff .bool
  | op    : Split Γ Γ₁ Γ₂ → Typed Γ₁ e₁ .int → Typed Γ₂ e₂ .int → Typed Γ (.op o e₁ e₂) (opTy o)
  | if'   : Split Γ Γ₁ Γ₂ → Typed Γ₁ e .bool → Typed Γ₂ e₁ τ → Typed Γ₂ e₂ τ
          → Typed Γ (.if' e e₁ e₂) τ
  | lam   : FreeCtx Γ → Typed (some τ ∷ Γ) e σ → Typed Γ (.lam τ e) (.fn τ σ)
  | llam  : Typed (some τ ∷ Γ) e σ → Typed Γ (.llam τ e) (.lfn τ σ)
  | app   : Split Γ Γ₁ Γ₂ → Typed Γ₁ e₁ (.fn τ σ) → Typed Γ₂ e₂ τ → Typed Γ (.app e₁ e₂) σ
  | lapp  : Split Γ Γ₁ Γ₂ → Typed Γ₁ e₁ (.lfn τ σ) → Typed Γ₂ e₂ τ → Typed Γ (.app e₁ e₂) σ
  | let'  : Split Γ Γ₁ Γ₂ → Typed Γ₁ e₁ τ → Typed (some τ ∷ Γ₂) e₂ σ → Typed Γ (.let' e₁ e₂) σ
  | con   {es : Tms S n (S.arity d c)} : Typeds Γ es (S.fields d c) → Typed Γ (.con d c es) (.dat d)
  | case  : Split Γ Γ₁ Γ₂ → Typed Γ₁ e (.dat d)
          → (∀ c, Alt Γ₂ σ d dflt c (alts c)) → Default Γ₂ σ d alts dflt
          → Typed Γ (.case e d alts dflt) σ
  | box   : Typed Γ e τ → Typed Γ (.box e) (.box τ)
  | unbox : Typed Γ e (.box τ) → Typed Γ (.unbox e) τ
/-- Constructor arguments: Γ₁ ⋈ … ⋈ Γₙ, and Free Γ when there are none. -/
inductive Typeds : Ctx S n → Tms S n k → Vec (Ty S.Data) k → Type where
  | nil  : FreeCtx Γ → Typeds Γ .nil .nil
  | cons : Split Γ Γ₁ Γ₂ → Typed Γ₁ e τ → Typeds Γ₂ es ts → Typeds Γ (.cons e es) (τ ∷ ts)
/-- One constructor's alternative: its branch, or the default covers it. -/
inductive Alt : (Γ : Ctx S n) → Ty S.Data → (d : S.Data) → Br S n → (c : Idx (S.ncon d))
              → Br S (n + S.arity d c) → Type where
  | branch  : Typed (bind (S.fields d c) Γ) b σ → Alt Γ σ d dflt c (.some b)
  /-- The default binds nothing, so the fields it drops must be free. -/
  | covered : dflt = .some e₀ → All Free (S.fields d c) → Alt Γ σ d dflt c .none
/-- The default is typed like a branch, and at least one constructor must be left for it. -/
inductive Default : (Γ : Ctx S n) → Ty S.Data → (d : S.Data)
                  → ((c : Idx (S.ncon d)) → Br S (n + S.arity d c)) → Br S n → Type where
  | none {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)} : Default Γ σ d alts .none
  | some {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)} : Typed Γ e₀ σ → (∃ c, alts c = .none) → Default Γ σ d alts (.some e₀)
end

/-- A program's definitions. -/
abbrev Bodies (S : Sig) := S.Glob → Tm S 0

/-- Every definition checked in the empty context. -/
def WellTyped (body : Bodies S) : Type := ∀ f, Typed S .nil (body f) (S.gty f)

end Keel
