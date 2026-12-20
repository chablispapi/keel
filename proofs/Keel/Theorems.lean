import Keel.Semantics

/-! The λK₁ metatheory (spec/core.md §1.5), Theorem 1: type soundness. Theorem 2 (linearity)
is in Keel.Linearity, Theorem 3 (finite layout) in Keel.Layout. -/

namespace Keel

variable {S : Sig}

/-! Value and environment typing (the "extend typing to values" of Theorem 1's sketch). -/

mutual
/-- `VTy v τ` is ⊨ v ∶ τ. -/
inductive VTy : Val S → Ty S.Data → Type where
  | int  : VTy (.int m) .int
  | bool : VTy (.bool b) .bool
  | cloF {ρ : Env S n} {Γ : Ctx S n} {e : Tm S (n + 1)}
         : ETy ρ Γ → FreeCtx Γ → Typed S (some τ ∷ Γ) e σ → VTy (.clo ρ e) (.fn τ σ)
  | cloL {ρ : Env S n} {Γ : Ctx S n} {e : Tm S (n + 1)}
         : ETy ρ Γ → Typed S (some τ ∷ Γ) e σ → VTy (.clo ρ e) (.lfn τ σ)
  | con  {vs : Vec (Val S) (S.arity d c)} : FTy vs (S.fields d c) → VTy (.con d c vs) (.dat d)
  | box  : VTy v τ → VTy (.box v) (.box τ)
/-- `ETy ρ Γ` is ρ ⊨* Γ. A hole may hold any value: it is a linear binding the other side of a
split owns. -/
inductive ETy : Env S n → Ctx S n → Type where
  | nil   : ETy .nil .nil
  | hole  : ETy ρ Γ → ETy (v ∷ ρ) (none ∷ Γ)
  | bound : VTy v τ → ETy ρ Γ → ETy (v ∷ ρ) (some τ ∷ Γ)
/-- Constructor fields. -/
inductive FTy : Vec (Val S) k → Vec (Ty S.Data) k → Type where
  | nil  : FTy .nil .nil
  | cons : VTy v τ → FTy vs ts → FTy (v ∷ vs) (τ ∷ ts)
end

/-! Lemmas -/

def lookupT : {Γ : Ctx S n} → {ρ : Env S n} → {i : Idx n} → ETy ρ Γ → Γ.lookup i = some τ
    → VTy (ρ.lookup i) τ
  | _, _, .zero, .bound V _, h => by cases h; exact V
  | _, _, .zero, .hole _, h => nomatch h
  | _, _, .succ i, .bound _ R, h => lookupT (i := i) R h
  | _, _, .succ i, .hole R, h => lookupT (i := i) R h

def splitT : Split Γ Γ₁ Γ₂ → ETy ρ Γ → ETy ρ Γ₁ × ETy ρ Γ₂
  | .nil, .nil => (.nil, .nil)
  | .hole s, .hole R => let (R₁, R₂) := splitT s R; (.hole R₁, .hole R₂)
  | .share _ s, .bound V R => let (R₁, R₂) := splitT s R; (.bound V R₁, .bound V R₂)
  | .left _ s, .bound V R => let (R₁, R₂) := splitT s R; (.bound V R₁, .hole R₂)
  | .right _ s, .bound V R => let (R₁, R₂) := splitT s R; (.hole R₁, .bound V R₂)

def bindT : FTy vs ts → ETy ρ Γ → ETy (vs.append ρ) (bind ts Γ)
  | .nil, R => R
  | .cons V F, R => .bound V (bindT F R)

def δT : ∀ o a b, VTy (S := S) (δ o a b) (opTy o)
  | .add, _, _ => .int
  | .sub, _, _ => .int
  | .mul, _, _ => .int
  | .eq,  _, _ => .bool
  | .lt,  _, _ => .bool

def altBranch : Alt S Γ σ d dflt c (.some b) → Typed S (bind (S.fields d c) Γ) b σ
  | .branch D => D

def defaultTm : Default S Γ σ d alts (.some e₀) → Typed S Γ e₀ σ
  | .some D _ => D

/-! Theorem 1, preservation: evaluation keeps types -/

section
variable {body : Bodies S} (wt : WellTyped body)

mutual
def pres (D : Typed S Γ e τ) (R : ETy ρ Γ) (E : Eval body ρ e v) : VTy v τ :=
  match D, R, E with
  | .var l _, R, .var => lookupT R l
  | .glob _ rfl, _, .glob E => pres (wt _) .nil E
  | .lit _, _, .lit => .int
  | .tt _, _, .tt => .bool
  | .ff _, _, .ff => .bool
  | .op _ _ _, _, .op _ _ => δT _ _ _
  | .if' s _ D₁ _, R, .ifT _ E => pres D₁ (splitT s R).2 E
  | .if' s _ _ D₂, R, .ifF _ E => pres D₂ (splitT s R).2 E
  | .lam fc D, R, .lam => .cloF R fc D
  | .llam D, R, .llam => .cloL R D
  | .app s D₁ D₂, R, .app E₁ E₂ E =>
    match pres D₁ (splitT s R).1 E₁ with
    | .cloF R' _ B => pres B (.bound (pres D₂ (splitT s R).2 E₂) R') E
  | .lapp s D₁ D₂, R, .app E₁ E₂ E =>
    match pres D₁ (splitT s R).1 E₁ with
    | .cloL R' B => pres B (.bound (pres D₂ (splitT s R).2 E₂) R') E
  | .let' s D₁ D₂, R, .let' E₁ E₂ => pres D₂ (.bound (pres D₁ (splitT s R).1 E₁) (splitT s R).2) E₂
  | .con Ds, R, .con Es => .con (pres' Ds R Es)
  | .case s D A _, R, .case E p Eb =>
    match pres D (splitT s R).1 E with
    | .con F => pres (altBranch (p ▸ A _)) (bindT F (splitT s R).2) Eb
  | .case s _ _ dd, R, .case₀ _ _ q Eb => pres (defaultTm (q ▸ dd)) (splitT s R).2 Eb
  | .box D, R, .box E => .box (pres D R E)
  | .unbox D, R, .unbox E =>
    match pres D R E with
    | .box V => V
  termination_by structural E

def pres' (Ds : Typeds S Γ es ts) (R : ETy ρ Γ) (Es : Evals body ρ es vs) : FTy vs ts :=
  match Ds, R, Es with
  | .nil _, _, .nil => .nil
  | .cons s D Ds, R, .cons E Es => .cons (pres D (splitT s R).1 E) (pres' Ds (splitT s R).2 Es)
  termination_by structural Es
end

end

def preservation {body : Bodies S} (_ : NoHiddenResources S) (wt : WellTyped body)
    (D : Typed S Γ e τ) (R : ETy ρ Γ) (E : Eval body ρ e v) : VTy v τ :=
  pres wt D R E

/-! Theorem 1, progress: the fuel evaluator never gets stuck -/

def Safe (P : A → Type) : Res A → Type
  | .timeout => PUnit
  | .stuck => Empty
  | .done a => P a

def safeBind {P : A → Type} {Q : B → Type} (r : Res A) {f : A → Res B}
    (p : Safe P r) (k : ∀ {a}, P a → Safe Q (f a)) : Safe Q (r >>= f) :=
  match r, p with
  | .timeout, _ => PUnit.unit
  | .stuck, p => nomatch (p : Empty)
  | .done _, p => k p

section Safety
variable {body : Bodies S} (wt : WellTyped body)

/-- Theorem 1's progress at fuel `k`, which the step to `k + 1` uses. -/
abbrev SafeAt (body : Bodies S) (k : Nat) :=
  ∀ {n} {Γ : Ctx S n} {ρ : Env S n} {e τ}, Typed S Γ e τ → ETy ρ Γ
    → Safe (VTy · τ) (eval body k ρ e)

def arithT : VTy v₁ .int → VTy v₂ .int → Safe (VTy · (opTy o)) (arith (S := S) o v₁ v₂)
  | .int, .int => δT _ _ _

def unboxT : VTy v (.box τ) → Safe (VTy · τ) (unbox' (S := S) v)
  | .box V => V

def branchT (ih : SafeAt body k) (D₁ : Typed S Γ e₁ τ) (D₂ : Typed S Γ e₂ τ) (R : ETy ρ Γ)
    : VTy v .bool → Safe (VTy · τ) (choose (eval body k) ρ e₁ e₂ v)
  | @VTy.bool _ true => ih D₁ R
  | @VTy.bool _ false => ih D₂ R

def applyT (ih : SafeAt body k) : VTy f (.fn τ σ) → VTy v τ
    → Safe (VTy · σ) (apply (eval body k) f v)
  | .cloF R _ B, V => ih B (.bound V R)

def lapplyT (ih : SafeAt body k) : VTy f (.lfn τ σ) → VTy v τ
    → Safe (VTy · σ) (apply (eval body k) f v)
  | .cloL R B, V => ih B (.bound V R)

def matchT (ih : SafeAt body k) {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)}
    (A : ∀ c, Alt S Γ σ d dflt c (alts c)) (dd : Default S Γ σ d alts dflt) (R : ETy ρ Γ)
    : VTy v (.dat d) → Safe (VTy · σ) (matchAlts (eval body k) ρ d alts dflt v)
  | .con (c := c) F => by
    simp only [matchAlts, eq_self, dite_true]
    unfold matchCon
    match h : alts c, A c with
    | .some _, .branch Db => exact ih Db (bindT F R)
    | .none, .covered hd _ => rw [hd]; exact ih (defaultTm (hd ▸ dd)) R

def safes (ih : SafeAt body k) : Typeds S Γ es ts → ETy ρ Γ
    → Safe (FTy · ts) (evals (eval body k) ρ es)
  | .nil _, _ => .nil
  | .cons s D Ds, R =>
    safeBind _ (ih D (splitT s R).1) fun V =>
    safeBind _ (safes ih Ds (splitT s R).2) fun F => .cons V F

def safeStep (ih : SafeAt body k) : Typed S Γ e τ → ETy ρ Γ
    → Safe (VTy · τ) (eval body (k + 1) ρ e)
  | .var l _, R => lookupT R l
  | .glob _ rfl, _ => ih (wt _) .nil
  | .lit _, _ => .int
  | .tt _, _ => .bool
  | .ff _, _ => .bool
  | .op s D₁ D₂, R =>
    safeBind _ (ih D₁ (splitT s R).1) fun V₁ =>
    safeBind _ (ih D₂ (splitT s R).2) fun V₂ => arithT V₁ V₂
  | .if' s D D₁ D₂, R => safeBind _ (ih D (splitT s R).1) (branchT ih D₁ D₂ (splitT s R).2)
  | .lam fc D, R => .cloF R fc D
  | .llam D, R => .cloL R D
  | .app s D₁ D₂, R =>
    safeBind _ (ih D₁ (splitT s R).1) fun Vf =>
    safeBind _ (ih D₂ (splitT s R).2) (applyT ih Vf)
  | .lapp s D₁ D₂, R =>
    safeBind _ (ih D₁ (splitT s R).1) fun Vf =>
    safeBind _ (ih D₂ (splitT s R).2) (lapplyT ih Vf)
  | .let' s D₁ D₂, R =>
    safeBind _ (ih D₁ (splitT s R).1) fun V => ih D₂ (.bound V (splitT s R).2)
  | .con Ds, R => safeBind _ (safes ih Ds R) fun F => .con F
  | .case s D A dd, R => safeBind _ (ih D (splitT s R).1) (matchT ih A dd (splitT s R).2)
  | .box D, R => safeBind _ (ih D R) fun V => .box V
  | .unbox D, R => safeBind _ (ih D R) unboxT

def safe : ∀ k, SafeAt body k
  | 0 => fun _ _ => PUnit.unit
  | k + 1 => safeStep wt (safe k)

end Safety

theorem noStuck {body : Bodies S} (wt : WellTyped body) (D : Typed S Γ e τ) (R : ETy ρ Γ)
    (k : Nat) : eval body k ρ e ≠ .stuck := by
  intro h
  have V := safe wt k D R
  rw [h] at V
  exact Empty.elim V

/-! The fuel evaluator agrees with the big-step relation -/

def bindInv : (r : Res A) → {f : A → Res B} → (r >>= f) = .done b
    → (a : A) ×' (r = .done a) ×' (f a = .done b)
  | .done a, _, h => ⟨a, rfl, h⟩
  | .timeout, _, h => nomatch h
  | .stuck, _, h => nomatch h

section Adequacy
variable (body : Bodies S)

abbrev SoundAt (k : Nat) :=
  ∀ {n} {ρ : Env S n} {e v}, eval body k ρ e = .done v → Eval body ρ e v

variable {body}

def soundOp (E₁ : Eval body ρ e₁ v₁) (E₂ : Eval body ρ e₂ v₂) (h : arith o v₁ v₂ = .done v)
    : Eval body ρ (.op o e₁ e₂) v := by
  cases v₁ <;> cases v₂ <;> simp [arith] at h
  subst h; exact .op E₁ E₂

def soundIf (ih : SoundAt body k) (E : Eval body ρ e c)
    (h : choose (eval body k) ρ e₁ e₂ c = .done v) : Eval body ρ (.if' e e₁ e₂) v := by
  match c, E, h with
  | .bool true, E, h => exact .ifT E (ih h)
  | .bool false, E, h => exact .ifF E (ih h)
  | .int _, _, h | .clo _ _, _, h | .con _ _ _, _, h | .box _, _, h => simp [choose] at h

def soundApp (ih : SoundAt body k) (E₁ : Eval body ρ e₁ f) (E₂ : Eval body ρ e₂ a)
    (h : apply (eval body k) f a = .done v) : Eval body ρ (.app e₁ e₂) v := by
  match f, E₁, h with
  | .clo _ _, E₁, h => exact .app E₁ E₂ (ih h)
  | .int _, _, h | .bool _, _, h | .con _ _ _, _, h | .box _, _, h => simp [apply] at h

def soundCase (ih : SoundAt body k) {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)}
    (E : Eval body ρ e s) (h : matchAlts (eval body k) ρ d alts dflt s = .done v)
    : Eval body ρ (.case e d alts dflt) v := by
  match s, E, h with
  | .con d' c vs, E, h =>
    if hd : d' = d then
      subst hd
      simp only [matchAlts, eq_self, dite_true] at h
      unfold matchCon at h
      revert h
      match hb : alts c with
      | .some _ => intro h; exact .case E hb (ih h)
      | .none =>
        match dflt with
        | .some _ => intro h; exact .case₀ E hb rfl (ih h)
        | .none => intro h; nomatch h
    else
      simp [matchAlts, hd] at h
  | .int _, _, h | .bool _, _, h | .clo _ _, _, h | .box _, _, h => simp [matchAlts] at h

def soundUnbox (E : Eval body ρ e b) (h : unbox' b = .done v) : Eval body ρ (.unbox e) v := by
  match b, E, h with
  | .box _, E, h => cases h; exact .unbox E
  | .int _, _, h | .bool _, _, h | .clo _ _, _, h | .con _ _ _, _, h => simp [unbox'] at h

def sounds (ih : SoundAt body k) : {es : Tms S n m} → evals (eval body k) ρ es = .done vs
    → Evals body ρ es vs
  | .nil, h => by cases h; exact .nil
  | .cons e es, h =>
    let ⟨_, h₁, h'⟩ := bindInv _ h
    let ⟨_, h₂, h₃⟩ := bindInv _ h'
    by cases h₃; exact .cons (ih h₁) (sounds ih h₂)

def soundStep (ih : SoundAt body k) : {e : Tm S n} → eval body (k + 1) ρ e = .done v
    → Eval body ρ e v
  | .var _, h => by cases h; exact .var
  | .glob _, h => .glob (ih h)
  | .lit _, h => by cases h; exact .lit
  | .tt, h => by cases h; exact .tt
  | .ff, h => by cases h; exact .ff
  | .op _ _ _, h =>
    let ⟨_, h₁, h'⟩ := bindInv _ h
    let ⟨_, h₂, h₃⟩ := bindInv _ h'
    soundOp (ih h₁) (ih h₂) h₃
  | .if' _ _ _, h => let ⟨_, h₁, h₂⟩ := bindInv _ h; soundIf ih (ih h₁) h₂
  | .lam _ _, h => by cases h; exact .lam
  | .llam _ _, h => by cases h; exact .llam
  | .app _ _, h =>
    let ⟨_, h₁, h'⟩ := bindInv _ h
    let ⟨_, h₂, h₃⟩ := bindInv _ h'
    soundApp ih (ih h₁) (ih h₂) h₃
  | .let' _ _, h => let ⟨_, h₁, h₂⟩ := bindInv _ h; .let' (ih h₁) (ih h₂)
  | .con _ _ _, h => let ⟨_, h₁, h₂⟩ := bindInv _ h; by cases h₂; exact .con (sounds ih h₁)
  | .case _ _ _ _, h => let ⟨_, h₁, h₂⟩ := bindInv _ h; soundCase ih (ih h₁) h₂
  | .box _, h => let ⟨_, h₁, h₂⟩ := bindInv _ h; by cases h₂; exact .box (ih h₁)
  | .unbox _, h => let ⟨_, h₁, h₂⟩ := bindInv _ h; soundUnbox (ih h₁) h₂

variable (body) in
def sound : ∀ k, SoundAt body k
  | 0 => fun h => nomatch h
  | k + 1 => soundStep (sound k)

end Adequacy

/-- Theorem 1 for a program: with any fuel, main runs out of fuel or ends in a value of its
type that the big-step semantics also reaches. It never gets stuck. -/
def typeSoundness {body : Bodies S} (wt : WellTyped body) (D : Typed S .nil main τ) (k : Nat)
    : PSum (eval body k .nil main = .timeout)
        ((v : Val S) ×' (eval body k .nil main = .done v) ×' Eval body .nil main v ×' VTy v τ) :=
  match h : eval body k .nil main, safe wt k D .nil with
  | .timeout, _ => .inl rfl
  | .done v, V => .inr ⟨v, rfl, sound body k h, V⟩
  | .stuck, V => nomatch (V : Empty)

end Keel
