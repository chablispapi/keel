import Keel.K2.Syntax

/-! λK₂ declarative typing (spec/core.md §2.2–2.3): `Typed Γ e τ ε` is Γ ⊢ e : τ ! ε.

Contexts, holes and splits are λK₁'s. Compound terms take the union (`++`) of their parts'
effects. Handler clauses share one effect `εc`; with (Sub) this is the spec's union of the
clauses' effects. -/

namespace Keel.K2

variable {S : Sig}

abbrev Ctx (S : Sig) (n : Nat) := Vec (Option (Ty' S)) n

def Free (τ : Ty' S) : Prop := kind S τ = .free

def FreeEntry : Option (Ty' S) → Prop
  | none => True
  | some τ => Free τ

abbrev FreeCtx (Γ : Ctx S n) : Prop := All FreeEntry Γ

def bind (ts : Vec (Ty' S) k) (Γ : Ctx S n) : Ctx S (n + k) := (ts.map some).append Γ

inductive Split : Ctx S n → Ctx S n → Ctx S n → Type where
  | nil   : Split .nil .nil .nil
  | hole  : Split Γ Γ₁ Γ₂ → Split (none ∷ Γ) (none ∷ Γ₁) (none ∷ Γ₂)
  | share : Free τ → Split Γ Γ₁ Γ₂ → Split (some τ ∷ Γ) (some τ ∷ Γ₁) (some τ ∷ Γ₂)
  | left  : kind S τ = .lin → Split Γ Γ₁ Γ₂ → Split (some τ ∷ Γ) (some τ ∷ Γ₁) (none ∷ Γ₂)
  | right : kind S τ = .lin → Split Γ Γ₁ Γ₂ → Split (some τ ∷ Γ) (none ∷ Γ₁) (some τ ∷ Γ₂)

def opTy : Op → Ty' S
  | .add | .sub | .mul => .int
  | .eq | .lt => .bool

/-- π: checked arithmetic may panic; comparisons don't. -/
def opEff : Op → Eff S
  | .add | .sub | .mul => [S.panic]
  | .eq | .lt => []

/-- Subtyping (§2.3): fewer effects, and free functions where linear ones are expected. -/
inductive SubTy : Ty' S → Ty' S → Type where
  | refl : SubTy τ τ
  | fn   : SubTy τ' τ → ε ⊆ ε' → SubTy σ σ' → SubTy (.fn τ ε σ) (.fn τ' ε' σ')
  | fnl  : SubTy τ' τ → ε ⊆ ε' → SubTy σ σ' → SubTy (.fn τ ε σ) (.lfn τ' ε' σ')
  | lfn  : SubTy τ' τ → ε ⊆ ε' → SubTy σ σ' → SubTy (.lfn τ ε σ) (.lfn τ' ε' σ')
  | box  : SubTy τ σ → SubTy (.box τ) (.box σ)

variable (S) in
mutual
inductive Typed : Ctx S n → Tm S n → Ty' S → Eff S → Type where
  | var   : Γ.lookup i = some τ → FreeCtx (Γ.set i none) → Typed Γ (.var i) τ []
  | glob  : FreeCtx Γ → S.gty f = τ → Typed Γ (.glob f) τ []
  | unit  : FreeCtx Γ → Typed Γ .unit .unit []
  | lit   : FreeCtx Γ → Typed Γ (.lit m) .int []
  | tt    : FreeCtx Γ → Typed Γ .tt .bool []
  | ff    : FreeCtx Γ → Typed Γ .ff .bool []
  | op    : Split Γ Γ₁ Γ₂ → Typed Γ₁ e₁ .int ε₁ → Typed Γ₂ e₂ .int ε₂
          → Typed Γ (.op o e₁ e₂) (opTy o) (ε₁ ++ ε₂ ++ opEff o)
  | if'   : Split Γ Γ₁ Γ₂ → Typed Γ₁ e .bool ε₁ → Typed Γ₂ e₁ τ ε₂ → Typed Γ₂ e₂ τ ε₂
          → Typed Γ (.if' e e₁ e₂) τ (ε₁ ++ ε₂)
  | lam   : FreeCtx Γ → Typed (some τ ∷ Γ) e σ ε → Typed Γ (.lam τ e) (.fn τ ε σ) []
  | llam  : Typed (some τ ∷ Γ) e σ ε → Typed Γ (.llam τ e) (.lfn τ ε σ) []
  | app   : Split Γ Γ₁ Γ₂ → Typed Γ₁ e₁ (.fn τ ε σ) ε₁ → Typed Γ₂ e₂ τ ε₂
          → Typed Γ (.app e₁ e₂) σ (ε₁ ++ ε₂ ++ ε)
  | lapp  : Split Γ Γ₁ Γ₂ → Typed Γ₁ e₁ (.lfn τ ε σ) ε₁ → Typed Γ₂ e₂ τ ε₂
          → Typed Γ (.app e₁ e₂) σ (ε₁ ++ ε₂ ++ ε)
  | let'  : Split Γ Γ₁ Γ₂ → Typed Γ₁ e₁ τ ε₁ → Typed (some τ ∷ Γ₂) e₂ σ ε₂
          → Typed Γ (.let' e₁ e₂) σ (ε₁ ++ ε₂)
  | con   {es : Tms S n (S.arity d c)} : Typeds Γ es (S.fields d c) ε
          → Typed Γ (.con d c es) (.dat d) ε
  | case  : Split Γ Γ₁ Γ₂ → Typed Γ₁ e (.dat d) ε₁
          → (∀ c, Alt Γ₂ σ ε₂ d dflt c (alts c)) → Default Γ₂ σ ε₂ d alts dflt
          → Typed Γ (.case e d alts dflt) σ (ε₁ ++ ε₂)
  | box   : Typed Γ e τ ε → Typed Γ (.box e) (.box τ) ε
  | unbox : Typed Γ e (.box τ) ε → Typed Γ (.unbox e) τ ε
  | perform : Typed Γ e (S.opArg l o) ε → Typed Γ (.perform l o e) (S.opRes l o) (ε ++ [l])
  /-- The clauses may run any number of times, so their part of the context is free. They run
  under the enclosing handlers, which their effect `εc` goes to. `Panic` can't be handled. -/
  | handle {cls : (o : Idx (S.nops l)) → Tm S (n + 1)}
          : Split Γ Γ₁ Γ₂ → Typed Γ₁ e τ ε → l ≠ S.panic → FreeCtx Γ₂
          → (∀ o, Typed (some (S.opArg l o) ∷ Γ₂) (cls o) (S.opRes l o) εc)
          → Typed Γ (.handle e l cls) τ (ε.filter (· ≠ l) ++ εc)
  | sub   : Typed Γ e τ ε → SubTy τ τ' → ε ⊆ ε' → Typed Γ e τ' ε'
inductive Typeds : Ctx S n → Tms S n k → Vec (Ty' S) k → Eff S → Type where
  | nil  : FreeCtx Γ → Typeds Γ .nil .nil []
  | cons : Split Γ Γ₁ Γ₂ → Typed Γ₁ e τ ε₁ → Typeds Γ₂ es ts ε₂
         → Typeds Γ (.cons e es) (τ ∷ ts) (ε₁ ++ ε₂)
inductive Alt : (Γ : Ctx S n) → Ty' S → Eff S → (d : S.Data) → Br S n → (c : Idx (S.ncon d))
              → Br S (n + S.arity d c) → Type where
  | branch  : Typed (bind (S.fields d c) Γ) b σ ε → Alt Γ σ ε d dflt c (.some b)
  | covered : dflt = .some e₀ → All Free (S.fields d c) → Alt Γ σ ε d dflt c .none
inductive Default : (Γ : Ctx S n) → Ty' S → Eff S → (d : S.Data)
                  → ((c : Idx (S.ncon d)) → Br S (n + S.arity d c)) → Br S n → Type where
  | none {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)} : Default Γ σ ε d alts .none
  | some {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)}
         : Typed Γ e₀ σ ε → (∃ c, alts c = .none) → Default Γ σ ε d alts (.some e₀)
end

abbrev Bodies (S : Sig) := S.Glob → Tm S 0

/-- A definition is evaluated once at program start, so its body has no effect. -/
def WellTyped (body : Bodies S) : Type := ∀ f, Typed S .nil (body f) (S.gty f) []

end Keel.K2
