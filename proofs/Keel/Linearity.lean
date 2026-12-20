import Keel.Theorems

/-! Theorem 2 (linearity: no duplication, no loss; spec/core.md §1.5).

The semantics of Keel.Semantics, instrumented: every value of a Lin type gets an identity when
it is made (a λ° closure, or a constructor of a linear data type), and evaluation records the
identities it creates and the ones it consumes (calling a λ° closure, or matching a linear
constructor in case). Erasing the identities gives Keel.Semantics' run.

The theorem is a ledger, for each identity x: what the environment owns, plus what evaluation
creates, is what it consumes plus what the result owns. Ownership follows the typing: a hole
owns nothing, a free value owns nothing (rule 1, and a λ captures only free bindings), and a
split gives each linear binding to one side. So a closed program of a free type consumes every
identity exactly as many times as it creates it: with fresh identities, each linear value is
consumed once, never copied and never dropped. -/

namespace Keel

/-! Values with identities -/

variable (S) in
inductive LVal : Type where
  | int  : Int → LVal
  | bool : Bool → LVal
  | clo  {n} : Option Nat → Vec LVal n → Tm S (n + 1) → LVal   -- some j: a λ° closure
  | con  : Option Nat → (d : S.Data) → (c : Idx (S.ncon d)) → Vec LVal (S.arity d c) → LVal
  | box  : LVal → LVal

variable {S : Sig}

abbrev LEnv (S : Sig) (n : Nat) := Vec (LVal S) n

def tags : Option Nat → List Nat
  | none => []
  | some j => [j]

def δL : Op → Int → Int → LVal S
  | .add, a, b => .int (a + b)
  | .sub, a, b => .int (a - b)
  | .mul, a, b => .int (a * b)
  | .eq,  a, b => .bool (decide (a = b))
  | .lt,  a, b => .bool (decide (a < b))

variable (body : Bodies S) in
mutual
/-- `LEval body ρ e v cr cs` is ρ ⊢ e ⇓ v ⟨ cr , cs ⟩: e evaluates to v, creating the
identities cr and consuming cs. A new identity may be any number: the theorem holds for every
choice. -/
inductive LEval : LEnv S n → Tm S n → LVal S → List Nat → List Nat → Type where
  | var   : LEval ρ (.var i) (ρ.lookup i) [] []
  | glob  : LEval .nil (body f) v cr cs → LEval ρ (.glob f) v cr cs
  | lit   : LEval ρ (.lit m) (.int m) [] []
  | tt    : LEval ρ .tt (.bool true) [] []
  | ff    : LEval ρ .ff (.bool false) [] []
  | op    : LEval ρ e₁ (.int a) cr₁ cs₁ → LEval ρ e₂ (.int b) cr₂ cs₂
          → LEval ρ (.op o e₁ e₂) (δL o a b) (cr₁ ++ cr₂) (cs₁ ++ cs₂)
  | ifT   : LEval ρ e (.bool true) cr₁ cs₁ → LEval ρ e₁ v cr₂ cs₂
          → LEval ρ (.if' e e₁ e₂) v (cr₁ ++ cr₂) (cs₁ ++ cs₂)
  | ifF   : LEval ρ e (.bool false) cr₁ cs₁ → LEval ρ e₂ v cr₂ cs₂
          → LEval ρ (.if' e e₁ e₂) v (cr₁ ++ cr₂) (cs₁ ++ cs₂)
  | lam   : LEval ρ (.lam τ e) (.clo none ρ e) [] []
  | llam  : LEval ρ (.llam τ e) (.clo (some j) ρ e) [j] []
  /-- calling a λ° closure consumes it -/
  | app   {ρ' : LEnv S m} : LEval ρ e₁ (.clo t ρ' e) cr₁ cs₁ → LEval ρ e₂ v₂ cr₂ cs₂
          → LEval (v₂ ∷ ρ') e v cr₃ cs₃
          → LEval ρ (.app e₁ e₂) v (cr₁ ++ cr₂ ++ cr₃) (cs₁ ++ cs₂ ++ tags t ++ cs₃)
  | let'  : LEval ρ e₁ v₁ cr₁ cs₁ → LEval (v₁ ∷ ρ) e₂ v cr₂ cs₂
          → LEval ρ (.let' e₁ e₂) v (cr₁ ++ cr₂) (cs₁ ++ cs₂)
  | conF  {es : Tms S n (S.arity d c)} : S.linear d = false → LEvals ρ es vs cr cs
          → LEval ρ (.con d c es) (.con none d c vs) cr cs
  | conL  {es : Tms S n (S.arity d c)} : S.linear d = true → LEvals ρ es vs cr cs
          → LEval ρ (.con d c es) (.con (some j) d c vs) (j :: cr) cs
  /-- matching a linear constructor consumes it; its fields move into the branch -/
  | case  {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)}
          : LEval ρ e (.con t d c vs) cr₁ cs₁ → alts c = .some b
          → LEval (vs.append ρ) b v cr₂ cs₂
          → LEval ρ (.case e d alts dflt) v (cr₁ ++ cr₂) (cs₁ ++ tags t ++ cs₂)
  | case₀ {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)}
          : LEval ρ e (.con t d c vs) cr₁ cs₁ → alts c = .none → dflt = .some e₀
          → LEval ρ e₀ v cr₂ cs₂
          → LEval ρ (.case e d alts dflt) v (cr₁ ++ cr₂) (cs₁ ++ tags t ++ cs₂)
  | box   : LEval ρ e v cr cs → LEval ρ (.box e) (.box v) cr cs
  | unbox : LEval ρ e (.box v) cr cs → LEval ρ (.unbox e) v cr cs
inductive LEvals : LEnv S n → Tms S n k → Vec (LVal S) k → List Nat → List Nat → Type where
  | nil  : LEvals ρ .nil .nil [] []
  | cons : LEval ρ e v cr₁ cs₁ → LEvals ρ es vs cr₂ cs₂
         → LEvals ρ (.cons e es) (v ∷ vs) (cr₁ ++ cr₂) (cs₁ ++ cs₂)
end

/-! Erasing identities gives Keel.Semantics' evaluation -/

mutual
def erase : LVal S → Val S
  | .int m => .int m
  | .bool b => .bool b
  | .clo _ ρ e => .clo (eraseV ρ) e
  | .con _ d c vs => .con d c (eraseV vs)
  | .box v => .box (erase v)
def eraseV : Vec (LVal S) n → Vec (Val S) n
  | .nil => .nil
  | v ∷ vs => erase v ∷ eraseV vs
end

theorem eraseLookup : ∀ (ρ : LEnv S n) i, (eraseV ρ).lookup i = erase (ρ.lookup i)
  | _ ∷ _, .zero => rfl
  | _ ∷ ρ, .succ i => eraseLookup ρ i

theorem eraseAppend : ∀ (vs : Vec (LVal S) m) (ρ : LEnv S n),
    eraseV (vs.append ρ) = (eraseV vs).append (eraseV ρ)
  | .nil, _ => rfl
  | v ∷ vs, ρ => congrArg (erase v ∷ ·) (eraseAppend vs ρ)

theorem eraseδ : ∀ o a b, erase (δL (S := S) o a b) = δ o a b
  | .add, _, _ | .sub, _, _ | .mul, _, _ | .eq, _, _ | .lt, _, _ => rfl

section
variable {body : Bodies S}

mutual
def erases (E : LEval body ρ e v cr cs) : Eval body (eraseV ρ) e (erase v) :=
  match E with
  | .var (ρ := ρ) (i := i) => eraseLookup ρ i ▸ .var
  | .glob E => .glob (erases E)
  | .lit => .lit
  | .tt => .tt
  | .ff => .ff
  | .op (o := o) (a := a) (b := b) E₁ E₂ => (eraseδ o a b).symm ▸ .op (erases E₁) (erases E₂)
  | .ifT E E₁ => .ifT (erases E) (erases E₁)
  | .ifF E E₂ => .ifF (erases E) (erases E₂)
  | .lam => .lam
  | .llam => .llam
  | .app E₁ E₂ E => .app (erases E₁) (erases E₂) (erases E)
  | .let' E₁ E₂ => .let' (erases E₁) (erases E₂)
  | .conF _ Es => .con (erases' Es)
  | .conL _ Es => .con (erases' Es)
  | .case (ρ := ρ) (vs := vs) E p Eb => .case (erases E) p (eraseAppend vs ρ ▸ erases Eb)
  | .case₀ E p q E₀ => .case₀ (erases E) p q (erases E₀)
  | .box E => .box (erases E)
  | .unbox E => .unbox (erases E)
  termination_by structural E
def erases' (Es : LEvals body ρ es vs cr cs) : Evals body (eraseV ρ) es (eraseV vs) :=
  match Es with
  | .nil => .nil
  | .cons E Es => .cons (erases E) (erases' Es)
  termination_by structural Es
end

end

/-! Typing of values with identities -/

mutual
inductive LVTy : LVal S → Ty S.Data → Type where
  | int  : LVTy (.int m) .int
  | bool : LVTy (.bool b) .bool
  | cloF {ρ : LEnv S n} {Γ : Ctx S n} {e : Tm S (n + 1)}
         : LETy ρ Γ → FreeCtx Γ → Typed S (some τ ∷ Γ) e σ → LVTy (.clo none ρ e) (.fn τ σ)
  | cloL {ρ : LEnv S n} {Γ : Ctx S n} {e : Tm S (n + 1)}
         : LETy ρ Γ → Typed S (some τ ∷ Γ) e σ → LVTy (.clo (some j) ρ e) (.lfn τ σ)
  | conF {vs : Vec (LVal S) (S.arity d c)} : S.linear d = false → LFTy vs (S.fields d c)
         → LVTy (.con none d c vs) (.dat d)
  | conL {vs : Vec (LVal S) (S.arity d c)} : S.linear d = true → LFTy vs (S.fields d c)
         → LVTy (.con (some j) d c vs) (.dat d)
  | box  : LVTy v τ → LVTy (.box v) (.box τ)
inductive LETy : LEnv S n → Ctx S n → Type where
  | nil   : LETy .nil .nil
  | hole  : LETy ρ Γ → LETy (v ∷ ρ) (none ∷ Γ)
  | bound : LVTy v τ → LETy ρ Γ → LETy (v ∷ ρ) (some τ ∷ Γ)
inductive LFTy : Vec (LVal S) k → Vec (Ty S.Data) k → Type where
  | nil  : LFTy .nil .nil
  | cons : LVTy v τ → LFTy vs ts → LFTy (v ∷ vs) (τ ∷ ts)
end

theorem altFree : Alt S Γ σ d dflt c .none → All Free (S.fields d c)
  | .covered _ a => a

/-! The ledger, for one identity x -/

section
variable (x : Nat)

-- How many times a value, environment or field list owns x.
mutual
def own : LVTy (S := S) v τ → Nat
  | .int | .bool | .cloF _ _ _ => 0
  | .cloL (j := j) R _ => [j].count x + ownE R
  | .conF _ F => ownF F
  | .conL (j := j) _ F => [j].count x + ownF F
  | .box V => own V
def ownE : LETy (S := S) ρ Γ → Nat
  | .nil => 0
  | .hole R => ownE R
  | .bound V R => own V + ownE R
def ownF : LFTy (S := S) vs ts → Nat
  | .nil => 0
  | .cons V F => own V + ownF F
end

/-- a + created = consumed + b -/
def Led (a : Nat) (cr cs : List Nat) (b : Nat) : Prop := a + cr.count x = cs.count x + b

/-- Unfold a ledger to counts and ownership, and solve it by linear arithmetic. -/
local macro "led_omega" : tactic =>
  `(tactic| (simp only [Led, List.count_append, List.count_cons, List.count_nil, tags,
      own, ownE, ownF] at *; omega))

def bindL : (F : LFTy vs ts) → (R : LETy (S := S) ρ Γ)
    → (R' : LETy (vs.append ρ) (bind ts Γ)) ×' ownE x R' = ownF x F + ownE x R
  | .nil, R => ⟨R, (Nat.zero_add _).symm⟩
  | .cons V F, R =>
    let ⟨R', o⟩ := bindL F R
    ⟨.bound V R', by show own x V + ownE x R' = own x V + ownF x F + ownE x R; omega⟩

def δLT : ∀ o a b, (V : LVTy (S := S) (δL o a b) (opTy o)) ×' own x V = 0
  | .add, _, _ | .sub, _, _ | .mul, _, _ => ⟨.int, rfl⟩
  | .eq, _, _ | .lt, _, _ => ⟨.bool, rfl⟩

variable (nhr : NoHiddenResources S)
include nhr

-- A free value owns nothing: rule 1, and a λ captures free bindings only.
set_option linter.unusedSectionVars false in
mutual
theorem freeOwn (V : LVTy (S := S) v τ) (fr : Free τ) : own x V = 0 :=
  match V with
  | .int | .bool | .cloF _ _ _ => rfl
  | .cloL _ _ => nomatch fr
  | .conF (d := d) (c := c) lf F => by simp only [own]; exact freeOwnF F (nhr d c lf)
  | .conL l _ => by simp [Free, kind, l] at fr
  | .box V => by simp only [own]; exact freeOwn V fr
theorem freeOwnF (F : LFTy (S := S) vs ts) (frs : All Free ts) : ownF x F = 0 :=
  match F, frs with
  | .nil, _ => rfl
  | .cons V F, .cons fr frs => by simp only [ownF, freeOwn V fr, freeOwnF F frs]
theorem freeOwnE (R : LETy (S := S) ρ Γ) (fc : FreeCtx Γ) : ownE x R = 0 :=
  match R, fc with
  | .nil, _ => rfl
  | .hole R, .cons _ fc => by simp only [ownE]; exact freeOwnE R fc
  | .bound V R, .cons fr fc => by simp only [ownE, freeOwn V fr, freeOwnE R fc]
end

/-- A variable takes what the environment owns: everything else in it is free. -/
def lookupL : {Γ : Ctx S n} → {ρ : LEnv S n} → {i : Idx n} → (R : LETy ρ Γ)
    → Γ.lookup i = some τ → FreeCtx (Γ.set i none)
    → (V : LVTy (ρ.lookup i) τ) ×' ownE x R = own x V
  | _, _, .zero, .bound V R, h, fc => by
    cases h
    exact ⟨V, (congrArg (own x V + ·) (freeOwnE x nhr R (All.tail fc))).trans (Nat.add_zero _)⟩
  | _, _, .zero, .hole _, h, _ => nomatch h
  | _, _, .succ i, .bound V R, h, fc =>
    let ⟨V', o⟩ := lookupL (i := i) R h (All.tail fc)
    ⟨V', (congrArg (· + ownE x R) (freeOwn x nhr V (All.head (P := FreeEntry) fc))).trans
           ((Nat.zero_add _).trans o)⟩
  | _, _, .succ i, .hole R, h, fc => lookupL (i := i) R h (All.tail fc)

/-- A split gives each linear binding to one side, and a free one owns nothing. -/
def splitL : Split Γ Γ₁ Γ₂ → (R : LETy (S := S) ρ Γ)
    → (R₁ : LETy ρ Γ₁) ×' (R₂ : LETy ρ Γ₂) ×' ownE x R = ownE x R₁ + ownE x R₂
  | .nil, .nil => ⟨.nil, .nil, rfl⟩
  | .hole s, .hole R =>
    let ⟨R₁, R₂, o⟩ := splitL s R
    ⟨.hole R₁, .hole R₂, by simp only [ownE]; omega⟩
  | .share fr s, .bound V R =>
    let ⟨R₁, R₂, o⟩ := splitL s R
    ⟨.bound V R₁, .bound V R₂, by have := freeOwn x nhr V fr; simp only [ownE]; omega⟩
  | .left _ s, .bound V R =>
    let ⟨R₁, R₂, o⟩ := splitL s R
    ⟨.bound V R₁, .hole R₂, by simp only [ownE]; omega⟩
  | .right _ s, .bound V R =>
    let ⟨R₁, R₂, o⟩ := splitL s R
    ⟨.hole R₁, .bound V R₂, by simp only [ownE]; omega⟩

/-! Inversions: what a closure or constructor of a given type holds, and what it owns. -/

def cloFInv : LVTy (S := S) (.clo t ρ' e) (.fn τ σ)
    → (Γ' : Ctx S _) ×' LETy ρ' Γ' ×' FreeCtx Γ' ×' Typed S (some τ ∷ Γ') e σ
      ×' (tags t).count x = 0
  | .cloF R fc B => ⟨_, R, fc, B, rfl⟩

def cloLInv : (V : LVTy (S := S) (.clo t ρ' e) (.lfn τ σ))
    → (Γ' : Ctx S _) ×' (R' : LETy ρ' Γ') ×' Typed S (some τ ∷ Γ') e σ
      ×' own x V = (tags t).count x + ownE x R'
  | .cloL R B => ⟨_, R, B, rfl⟩

def conInv : (V : LVTy (S := S) (.con t d c vs) (.dat d))
    → (F : LFTy vs (S.fields d c)) ×' own x V = (tags t).count x + ownF x F
  | .conF _ F => ⟨F, (Nat.zero_add _).symm⟩
  | .conL _ F => ⟨F, rfl⟩

section
variable {body : Bodies S} (wt : WellTyped body)
include wt

mutual
def ledger (D : Typed S Γ e τ) (R : LETy ρ Γ) (E : LEval body ρ e v cr cs)
    : (V : LVTy v τ) ×' Led x (ownE x R) cr cs (own x V) :=
  match D, R, E with
  | .var l fc, R, .var => let ⟨V, o⟩ := lookupL x nhr R l fc; ⟨V, by led_omega⟩
  | .glob fc rfl, R, .glob E =>
    let ⟨V, h⟩ := ledger (wt _) .nil E
    ⟨V, by have := freeOwnE x nhr R fc; led_omega⟩
  | .lit fc, R, .lit => ⟨.int, by have := freeOwnE x nhr R fc; led_omega⟩
  | .tt fc, R, .tt => ⟨.bool, by have := freeOwnE x nhr R fc; led_omega⟩
  | .ff fc, R, .ff => ⟨.bool, by have := freeOwnE x nhr R fc; led_omega⟩
  | .op s D₁ D₂, R, .op (o := o) (a := a) (b := b) E₁ E₂ =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    match ledger D₁ R₁ E₁, ledger D₂ R₂ E₂ with
    | ⟨.int, h₁⟩, ⟨.int, h₂⟩ => let ⟨V, z⟩ := δLT x o a b; ⟨V, by led_omega⟩
  | .if' s D D₁ _, R, .ifT E E₁ =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    match ledger D R₁ E with
    | ⟨.bool, h⟩ => let ⟨V, h₁⟩ := ledger D₁ R₂ E₁; ⟨V, by led_omega⟩
  | .if' s D _ D₂, R, .ifF E E₂ =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    match ledger D R₁ E with
    | ⟨.bool, h⟩ => let ⟨V, h₂⟩ := ledger D₂ R₂ E₂; ⟨V, by led_omega⟩
  | .lam fc D, R, .lam => ⟨.cloF R fc D, by have := freeOwnE x nhr R fc; led_omega⟩
  | .llam D, R, .llam => ⟨.cloL R D, by led_omega⟩
  | .app s D₁ D₂, R, .app E₁ E₂ E =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    let ⟨V₁, h₁⟩ := ledger D₁ R₁ E₁
    let ⟨_, R', fc, B, ht⟩ := cloFInv x V₁
    let ⟨V₂, h₂⟩ := ledger D₂ R₂ E₂
    let ⟨V, h⟩ := ledger B (.bound V₂ R') E
    ⟨V, by have := freeOwnE x nhr R' fc; have := freeOwn x nhr V₁ rfl; led_omega⟩
  | .lapp s D₁ D₂, R, .app E₁ E₂ E =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    let ⟨V₁, h₁⟩ := ledger D₁ R₁ E₁
    let ⟨_, R', B, hV⟩ := cloLInv x V₁
    let ⟨V₂, h₂⟩ := ledger D₂ R₂ E₂
    let ⟨V, h⟩ := ledger B (.bound V₂ R') E
    ⟨V, by led_omega⟩
  | .let' s D₁ D₂, R, .let' E₁ E₂ =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    let ⟨V₁, h₁⟩ := ledger D₁ R₁ E₁
    let ⟨V, h₂⟩ := ledger D₂ (.bound V₁ R₂) E₂
    ⟨V, by led_omega⟩
  | .con Ds, R, .conF lf Es => let ⟨F, h⟩ := ledger' Ds R Es; ⟨.conF lf F, by led_omega⟩
  | .con Ds, R, .conL l Es => let ⟨F, h⟩ := ledger' Ds R Es; ⟨.conL l F, by led_omega⟩
  | .case s D A _, R, .case (c := c) E p Eb =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    let ⟨V₀, h₀⟩ := ledger D R₁ E
    let ⟨F, hF⟩ := conInv x V₀
    let ⟨R', ob⟩ := bindL x F R₂
    let ⟨V, h⟩ := ledger (altBranch (p ▸ A c)) R' Eb
    ⟨V, by led_omega⟩
  | .case s D A dd, R, .case₀ (c := c) E p q E₀ =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    let ⟨V₀, h₀⟩ := ledger D R₁ E
    let ⟨F, hF⟩ := conInv x V₀
    let ⟨V, h⟩ := ledger (defaultTm (q ▸ dd)) R₂ E₀
    ⟨V, by have := freeOwnF x nhr F (altFree (p ▸ A c)); led_omega⟩
  | .box D, R, .box E => let ⟨V, h⟩ := ledger D R E; ⟨.box V, by led_omega⟩
  | .unbox D, R, .unbox E =>
    match ledger D R E with
    | ⟨.box V, h⟩ => ⟨V, by led_omega⟩
  termination_by structural E

def ledger' (Ds : Typeds S Γ es ts) (R : LETy ρ Γ) (Es : LEvals body ρ es vs cr cs)
    : (F : LFTy vs ts) ×' Led x (ownE x R) cr cs (ownF x F) :=
  match Ds, R, Es with
  | .nil fc, R, .nil => ⟨.nil, by have := freeOwnE x nhr R fc; led_omega⟩
  | .cons s D Ds, R, .cons E Es =>
    let ⟨R₁, R₂, hs⟩ := splitL x nhr s R
    let ⟨V, h₁⟩ := ledger D R₁ E
    let ⟨F, h₂⟩ := ledger' Ds R₂ Es
    ⟨.cons V F, by led_omega⟩
  termination_by structural Es
end

end

end

/-- Theorem 2 for a program: main, closed and of a free type, consumes each identity exactly
as many times as it creates it. An allocator hands out each identity once, so every linear
value made is consumed exactly once: none is copied, none is dropped. -/
theorem linearity {body : Bodies S} (nhr : NoHiddenResources S) (wt : WellTyped body)
    (D : Typed S .nil main τ) (fr : Free τ) (E : LEval body .nil main v cr cs) (x : Nat)
    : cr.count x = cs.count x := by
  have ⟨V, h⟩ := ledger x nhr wt D .nil E
  have := freeOwn x nhr V fr
  simp only [Led, ownE] at h
  omega

end Keel
