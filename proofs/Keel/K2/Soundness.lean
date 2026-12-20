import Keel.K2.Semantics

/-! λK₂ metatheory (spec/core.md §2.6): Theorem 1 (type soundness, extended) and Theorem 4
(effect soundness), proved together by one induction on fuel. -/

namespace Keel.K2

variable {S : Sig}

/-! Subtyping -/

def SubTy.trans : (b : Ty' S) → SubTy a b → SubTy b c → SubTy a c
  | _, .refl, s => s
  | _, s, .refl => s
  | .fn τ _ σ, .fn g₁ g₂ g₃, .fn h₁ h₂ h₃ =>
    .fn (SubTy.trans τ h₁ g₁) (List.Subset.trans g₂ h₂) (SubTy.trans σ g₃ h₃)
  | .fn τ _ σ, .fn g₁ g₂ g₃, .fnl h₁ h₂ h₃ =>
    .fnl (SubTy.trans τ h₁ g₁) (List.Subset.trans g₂ h₂) (SubTy.trans σ g₃ h₃)
  | .lfn τ _ σ, .fnl g₁ g₂ g₃, .lfn h₁ h₂ h₃ =>
    .fnl (SubTy.trans τ h₁ g₁) (List.Subset.trans g₂ h₂) (SubTy.trans σ g₃ h₃)
  | .lfn τ _ σ, .lfn g₁ g₂ g₃, .lfn h₁ h₂ h₃ =>
    .lfn (SubTy.trans τ h₁ g₁) (List.Subset.trans g₂ h₂) (SubTy.trans σ g₃ h₃)
  | .box τ, .box g, .box h => .box (SubTy.trans τ g h)

/-- What a function type's subtype gives a caller: a wider argument, a latent effect within
the caller's, and a narrower result. -/
abbrev ArrowSub (τ₀ : Ty' S) (ε₀ : Eff S) (σ₀ τ : Ty' S) (ε : Eff S) (σ : Ty' S) :=
  SubTy τ τ₀ ×' ε₀ ⊆ ε ×' SubTy σ₀ σ

def SubTy.fnFn : SubTy (S := S) (.fn τ₀ ε₀ σ₀) (.fn τ ε σ) → ArrowSub τ₀ ε₀ σ₀ τ ε σ
  | .refl => ⟨.refl, fun _ h => h, .refl⟩
  | .fn h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩

def SubTy.fnLfn : SubTy (S := S) (.fn τ₀ ε₀ σ₀) (.lfn τ ε σ) → ArrowSub τ₀ ε₀ σ₀ τ ε σ
  | .fnl h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩

def SubTy.lfnLfn : SubTy (S := S) (.lfn τ₀ ε₀ σ₀) (.lfn τ ε σ) → ArrowSub τ₀ ε₀ σ₀ τ ε σ
  | .refl => ⟨.refl, fun _ h => h, .refl⟩
  | .lfn h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩

/-! Value and environment typing. A closure records its body's typing and how its arrow type
widens to the one it is used at. -/

mutual
inductive VTy : Val S → Ty' S → Type where
  | unit : VTy .unit .unit
  | int  : VTy (.int m) .int
  | bool : VTy (.bool b) .bool
  | cloF {ρ : Env S n} {Γ : Ctx S n} {e : Tm S (n + 1)}
         : ETy ρ Γ → Typed S (some τ ∷ Γ) e σ ε → SubTy (.fn τ ε σ) T → VTy (.clo ρ e) T
  | cloL {ρ : Env S n} {Γ : Ctx S n} {e : Tm S (n + 1)}
         : ETy ρ Γ → Typed S (some τ ∷ Γ) e σ ε → SubTy (.lfn τ ε σ) T → VTy (.clo ρ e) T
  | con  {vs : Vec (Val S) (S.arity d c)} : FTy vs (S.fields d c) → VTy (.con d c vs) (.dat d)
  | box  : VTy v τ → VTy (.box v) (.box τ)
inductive ETy : Env S n → Ctx S n → Type where
  | nil   : ETy .nil .nil
  | hole  : ETy ρ Γ → ETy (v ∷ ρ) (none ∷ Γ)
  | bound : VTy v τ → ETy ρ Γ → ETy (v ∷ ρ) (some τ ∷ Γ)
inductive FTy : Vec (Val S) k → Vec (Ty' S) k → Type where
  | nil  : FTy .nil .nil
  | cons : VTy v τ → FTy vs ts → FTy (v ∷ vs) (τ ∷ ts)
end

def upcast : VTy v τ → SubTy τ τ' → VTy v τ'
  | V, .refl => V
  | .cloF R B s, s' => .cloF R B (SubTy.trans _ s s')
  | .cloL R B s, s' => .cloL R B (SubTy.trans _ s s')
  | .box V, .box s => .box (upcast V s)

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

def opValT : ∀ o a b, VTy (S := S) (opVal o a b) (opTy o)
  | .add, _, _ | .sub, _, _ | .mul, _, _ => .int
  | .eq, _, _ | .lt, _, _ => .bool

theorem opPanicsEff : ∀ o a b, opPanics o a b = true → S.panic ∈ opEff (S := S) o
  | .add, _, _, _ | .sub, _, _, _ | .mul, _, _, _ => List.mem_singleton_self _

def altBranch : Alt S Γ σ ε d dflt c (.some b) → Typed S (bind (S.fields d c) Γ) b σ ε
  | .branch D => D

def defaultTm : Default S Γ σ ε d alts (.some e₀) → Typed S Γ e₀ σ ε
  | .some D _ => D

/-! Traces. `Δ` lists the stack's frames bottom first, each with its label and its clauses'
effect; a frame's depth is its index. A trace is `Good` when each caught operation names the
innermost frame for its label, and the clause it ran stays within that frame's effect. -/

abbrev HCtx (S : Sig) := List (S.Label × Eff S)

inductive Good : HCtx S → List (Event S) → Prop where
  | nil    : Good Δ []
  | caught : Δ[d]? = some (l, εc) → tops inner ⊆ εc → (∀ d' p, d < d' → Δ[d']? = some p → p.1 ≠ l)
           → Good (Δ.take d) inner → Good Δ t → Good Δ (.caught l d inner :: t)
  | out    : (∀ p ∈ Δ, p.1 ≠ l) → Good Δ t → Good Δ (.out l :: t)
  | panic  : Good Δ t → Good Δ (.panic :: t)

theorem Good.append : Good Δ a → Good Δ b → Good (S := S) Δ (a ++ b)
  | .nil, hb => hb
  | .caught h₁ h₂ h₃ h₄ ht, hb => .caught h₁ h₂ h₃ h₄ (Good.append ht hb)
  | .out h₁ ht, hb => .out h₁ (Good.append ht hb)
  | .panic ht, hb => .panic (Good.append ht hb)

theorem hasPanic_append : ∀ a b : List (Event S), hasPanic (a ++ b) = (hasPanic a || hasPanic b)
  | [], _ => by simp [hasPanic]
  | .caught _ _ inner :: t, b => by
    simp only [List.cons_append, hasPanic, hasPanic_append t b, Bool.or_assoc]
  | .out _ :: t, b => by simp only [List.cons_append, hasPanic, hasPanic_append t b]
  | .panic :: _, _ => by simp [hasPanic]

theorem tops_cons (ev : Event S) (t : List (Event S)) : tops (ev :: t) = ev.label :: tops t := rfl

theorem tops_append (a b : List (Event S)) : tops (a ++ b) = tops a ++ tops b := List.map_append

/-- Under no handlers, nothing is caught. -/
theorem Good.nil_caught : Good (S := S) [] T → .caught l d inner ∉ T
  | .nil => List.not_mem_nil
  | .caught h _ _ _ _ => by simp at h
  | .out _ ht => by
    intro hm; rcases List.mem_cons.1 hm with h | h
    · cases h
    · exact Good.nil_caught ht h
  | .panic ht => by
    intro hm; rcases List.mem_cons.1 hm with h | h
    · cases h
    · exact Good.nil_caught ht h

theorem Good.nil_panic : Good (S := S) [] T → hasPanic T = true → S.panic ∈ tops T
  | .nil, h => by simp [hasPanic] at h
  | .caught h _ _ _ _, _ => by simp at h
  | .out _ ht, h => List.mem_cons_of_mem _ (Good.nil_panic ht (by simpa [hasPanic] using h))
  | .panic _, _ => List.mem_cons_self

/-- The handler at depth `N` takes out exactly the operations of `l` (every one of them, since
it is the innermost frame for `l`), and lets out its clauses' events instead. -/
theorem promote_spec (hne : l ≠ S.panic) (hN : Δ.length = N) :
    ∀ T : List (Event S), Good (Δ ++ [(l, εc)]) T → tops T ⊆ ε →
      Good Δ (promote N T) ∧ tops (promote N T) ⊆ ε.filter (· ≠ l) ++ εc
      ∧ (hasPanic T = true → hasPanic (promote N T) = true)
  | [], _, _ => ⟨by simp [promote]; exact .nil, by simp [promote, tops], id⟩
  | .caught l' d inner :: t, .caught (εc := εc') hd hin hfr hgi hgt, ht => by
    have ih := promote_spec hne hN t hgt (fun x hx => ht (List.mem_cons_of_mem _ hx))
    have hl' : l' ∈ ε := ht List.mem_cons_self
    by_cases hdN : d = N
    · subst hN; subst hdN
      have : (Δ ++ [(l, εc)])[Δ.length]? = some (l, εc) := by simp
      rw [this] at hd
      cases hd
      have htake : (Δ ++ [(l, εc)]).take Δ.length = Δ := by simp
      rw [htake] at hgi
      simp only [promote, ↓reduceIte, hasPanic, tops_append]
      refine ⟨Good.append hgi ih.1, List.append_subset.2 ⟨fun x hx => ?_, ih.2.1⟩, ?_⟩
      · exact List.mem_append_right _ (hin hx)
      · intro h; rw [hasPanic_append]; cases hi : hasPanic inner <;> simp_all
    · have hdlt : d < Δ.length := by
        have := (List.getElem?_eq_some_iff.1 hd).1; simp at this; omega
      have hdΔ : Δ[d]? = some (l', εc') := by rwa [List.getElem?_append_left hdlt] at hd
      have hll' : l ≠ l' := hfr N (l, εc) (by omega) (by simp [← hN])
      simp only [promote, hdN, ↓reduceIte, hasPanic, tops_cons, Event.label]
      refine ⟨.caught hdΔ hin (fun d' p hlt hp => ?_) ?_ ih.1, ?_, ?_⟩
      · have : d' < Δ.length := (List.getElem?_eq_some_iff.1 hp).1
        exact hfr d' p hlt (by rw [List.getElem?_append_left this]; exact hp)
      · rwa [List.take_append_of_le_length (by omega)] at hgi
      · exact List.cons_subset.2 ⟨List.mem_append_left _ (List.mem_filter.2 ⟨hl', by simp [Ne.symm hll']⟩), ih.2.1⟩
      · intro h; cases hi : hasPanic inner <;> simp_all
  | .out l' :: t, .out hfr hgt, ht => by
    have ih := promote_spec hne hN t hgt (fun x hx => ht (List.mem_cons_of_mem _ hx))
    have hll' : l ≠ l' := hfr (l, εc) (by simp)
    simp only [promote, hasPanic, tops_cons, Event.label]
    refine ⟨.out (fun p hp => hfr p (List.mem_append_left _ hp)) ih.1, ?_, ih.2.2⟩
    exact List.cons_subset.2 ⟨List.mem_append_left _ (List.mem_filter.2
      ⟨ht List.mem_cons_self, by simp [Ne.symm hll']⟩), ih.2.1⟩
  | .panic :: t, .panic hgt, ht => by
    have ih := promote_spec hne hN t hgt (fun x hx => ht (List.mem_cons_of_mem _ hx))
    simp only [promote, hasPanic, tops_cons, Event.label]
    refine ⟨.panic ih.1, ?_, by simp⟩
    exact List.cons_subset.2 ⟨List.mem_append_left _ (List.mem_filter.2
      ⟨ht List.mem_cons_self, by simp [Ne.symm hne]⟩), ih.2.1⟩

/-! Handler stacks -/

/-- Every label of `ε` is handled by a frame of `H`, or reaches the machine. -/
def Covers (H : Stack S) (ε : Eff S) : Prop :=
  ∀ x ∈ ε, x = S.io ∨ x = S.panic ∨ (findFrame x H).isSome

theorem Covers.mono (h : ε' ⊆ ε) (c : Covers H ε) : Covers H ε' := fun x hx => c x (h hx)

/-- A typed stack: each frame's clauses are typed, under a free context its environment
matches, with an effect that the frames below cover. -/
inductive HTy : Stack S → HCtx S → Type where
  | nil  : HTy [] []
  | cons {Γc : Ctx S m} {ρ : Env S m} {cls : (o : Idx (S.nops l)) → Tm S (m + 1)}
         : ETy ρ Γc → (∀ o, Typed S (some (S.opArg l o) ∷ Γc) (cls o) (S.opRes l o) εc)
         → Covers H εc → HTy H Δ → HTy (⟨l, m, cls, ρ⟩ :: H) (Δ ++ [(l, εc)])

theorem HTy.length : HTy (S := S) H Δ → Δ.length = H.length
  | .nil => rfl
  | .cons _ _ _ h => by simp [h.length]

/-- What the innermost frame for `l` provides: typed clauses, and its place in `Δ`. -/
structure Found (H₂ : Stack S) (Δ : HCtx S) (l : S.Label)
    (cls : (o : Idx (S.nops l)) → Tm S (m + 1)) (ρc : Env S m) : Type where
  Γc   : Ctx S m
  Rc   : ETy ρc Γc
  εc   : Eff S
  cl   : ∀ o, Typed S (some (S.opArg l o) ∷ Γc) (cls o) (S.opRes l o) εc
  hH   : HTy H₂ (Δ.take H₂.length)
  cov  : Covers H₂ εc
  at_  : Δ[H₂.length]? = some (l, εc)
  fresh : ∀ d' p, H₂.length < d' → Δ[d']? = some p → p.1 ≠ l

def findT : HTy H Δ → findFrame l H = some ⟨m, cls, ρc, H₂⟩ → Found H₂ Δ l cls ρc
  | .nil, h => by simp [findFrame] at h
  | .cons (l := l') (Δ := Δ) (εc := εc) Rc Cl cov hH, h => by
    have hlen := hH.length
    simp only [findFrame] at h
    split at h
    · rename_i hl
      subst hl
      cases h
      exact { Γc := _, Rc := Rc, εc := εc, cl := Cl, cov := cov
              hH := by rw [← hlen]; simpa using hH
              at_ := by rw [← hlen]; simp
              fresh := fun d' p hd' hp => by
                have := (List.getElem?_eq_some_iff.1 hp).1; simp at this; omega }
    · rename_i hl
      let f := findT hH h
      have hd : H₂.length < Δ.length := (List.getElem?_eq_some_iff.1 f.at_).1
      exact { Γc := f.Γc, Rc := f.Rc, εc := f.εc, cl := f.cl, cov := f.cov
              hH := by rw [List.take_append_of_le_length (by omega)]; exact f.hH
              at_ := by rw [List.getElem?_append_left hd]; exact f.at_
              fresh := fun d' p hd' hp => by
                rw [List.getElem?_append] at hp
                split at hp
                · exact f.fresh d' p hd' hp
                · rename_i hlt
                  have : d' - Δ.length = 0 := by
                    have := (List.getElem?_eq_some_iff.1 hp).1; simp at this; omega
                  rw [this] at hp; simp at hp; subst hp; exact hl }

theorem notFoundT : HTy H Δ → findFrame l H = none → ∀ p ∈ Δ, p.1 ≠ l
  | .nil, _ => by simp
  | .cons (l := l') hH₀ _ _ hH, h => by
    simp only [findFrame] at h
    split at h
    · cases h
    · rename_i hl
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact notFoundT hH h p hp
      · simp at hp; subst hp; exact hl

theorem coversPush {cls : (o : Idx (S.nops l)) → Tm S (m + 1)} {ρ : Env S m}
    (cov : Covers H (ε.filter (· ≠ l) ++ εc)) : Covers (⟨l, m, cls, ρ⟩ :: H) ε := by
  intro x hx
  by_cases h : x = l
  · subst h; right; right; simp [findFrame]
  · rcases cov x (List.mem_append_left _ (List.mem_filter.2 ⟨hx, by simp [h]⟩)) with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · right; right; simp [findFrame, Ne.symm h, h']

/-! Safety of a computation: what escapes stays within `ε` and is `Good`, a panic shows in the
trace, it doesn't get stuck, and a value has the expected property. -/

def ResOk (P : A → Type) : Res A → Type
  | .timeout | .panic => PUnit
  | .stuck => Empty
  | .done a => P a

theorem ResOk.ne_stuck {r : Res A} (x : ResOk P r) : r ≠ .stuck := by
  intro h; subst h; exact Empty.elim x

theorem ResOk.done {r : Res A} (x : ResOk P r) (h : r = .done a) : Nonempty (P a) := by
  subst h; exact ⟨x⟩

def ResOk.map {P Q : A → Type} (f : ∀ {a}, P a → Q a) : {r : Res A} → ResOk P r → ResOk Q r
  | .timeout, x | .panic, x | .stuck, x => x
  | .done _, x => f x

structure Safe (Δ : HCtx S) (ε : Eff S) (P : A → Type) (m : M S A) : Type where
  esc  : tops m.1 ⊆ ε
  good : Good Δ m.1
  pan  : m.2 = .panic → hasPanic m.1 = true
  res  : ResOk P m.2

def Safe.mono (h : ε ⊆ ε') (q : Safe Δ ε P m) : Safe Δ ε' P m :=
  ⟨List.Subset.trans q.esc h, q.good, q.pan, q.res⟩

def Safe.map (f : ∀ {a}, P a → Q a) (q : Safe Δ ε P m) : Safe Δ ε Q m :=
  ⟨q.esc, q.good, q.pan, q.res.map f⟩

def safeRet (p : P a) : Safe (S := S) Δ ε P (ret a) :=
  ⟨List.nil_subset _, .nil, (fun h => nomatch h), p⟩

def safeBind {m : M S A} {f : A → M S B} (p : Safe Δ ε P m) (k : ∀ {a}, P a → Safe Δ ε Q (f a))
    : Safe Δ ε Q (bindM m f) :=
  match m, p with
  | (t, .done _), p =>
    let q := k p.res
    ⟨by rw [bindM, tops_append]; exact List.append_subset.2 ⟨p.esc, q.esc⟩,
     Good.append p.good q.good,
     fun h => by rw [bindM, hasPanic_append, q.pan h, Bool.or_true],
     q.res⟩
  | (_, .timeout), p => ⟨p.esc, p.good, (fun h => nomatch h), PUnit.unit⟩
  | (_, .stuck), p => nomatch p.res
  | (_, .panic), p => ⟨p.esc, p.good, fun _ => by simpa [bindM] using p.pan rfl, PUnit.unit⟩

/-- Membership in a union, for the effect side conditions. -/
local macro "sub" : term => `(fun _ hx => by simp_all)

section Safety
variable {body : Bodies S} (wt : WellTyped body)

/-- Theorems 1 and 4 at fuel `k`, which the step to `k + 1` uses. -/
abbrev SafeAt (body : Bodies S) (k : Nat) :=
  ∀ {n} {Γ : Ctx S n} {ρ : Env S n} {e τ ε} {H : Stack S} {Δ : HCtx S},
    Typed S Γ e τ ε → ETy ρ Γ → HTy H Δ → Covers H ε → Safe Δ ε (VTy · τ) (eval body k H ρ e)

def arithT (V₁ : VTy v₁ .int) (V₂ : VTy v₂ .int) (h : opEff o ⊆ ε)
    : Safe (S := S) Δ ε (VTy · (opTy o)) (arith o v₁ v₂) :=
  match v₁, v₂, V₁, V₂ with
  | .int a, .int b, _, _ => by
    dsimp only [arith]
    split
    · next hp =>
      exact ⟨List.cons_subset.2 ⟨h (opPanicsEff o a b hp), List.nil_subset _⟩, .panic .nil,
             fun _ => by simp [hasPanic], PUnit.unit⟩
    · exact safeRet (opValT o a b)
  | _, _, .cloF _ _ s, _ | _, _, .cloL _ _ s, _ | _, _, _, .cloF _ _ s | _, _, _, .cloL _ _ s =>
    nomatch s

def unboxT : VTy v (.box τ) → Safe (S := S) Δ ε (VTy · τ) (unbox' v)
  | .box V => safeRet V
  | .cloF _ _ s | .cloL _ _ s => nomatch s

def branchT (ih : SafeAt body k) (D₁ : Typed S Γ e₁ τ ε) (D₂ : Typed S Γ e₂ τ ε) (R : ETy ρ Γ)
    (hH : HTy H Δ) (cov : Covers H ε) : VTy v .bool
    → Safe Δ ε (VTy · τ) (choose (eval body k) H ρ e₁ e₂ v)
  | @VTy.bool _ true => ih D₁ R hH cov
  | @VTy.bool _ false => ih D₂ R hH cov
  | .cloF _ _ s | .cloL _ _ s => nomatch s

def callT (ih : SafeAt body k) (hH : HTy H Δ) (cov : Covers H ε) {Γ : Ctx S m} {ρ : Env S m}
    (R : ETy ρ Γ) (B : Typed S (some τ₀ ∷ Γ) e σ₀ ε₀) (a : ArrowSub τ₀ ε₀ σ₀ τ ε σ) (V : VTy v τ)
    : Safe Δ ε (VTy · σ) (eval body k H (v ∷ ρ) e) :=
  ((ih B (.bound (upcast V a.1) R) hH (cov.mono a.2.1)).mono a.2.1).map (upcast · a.2.2)

def applyT (ih : SafeAt body k) (hH : HTy H Δ) (cov : Covers H ε)
    : VTy f (.fn τ ε σ) → VTy v τ → Safe Δ ε (VTy · σ) (apply (eval body k) H f v)
  | .cloF R B s, V => callT ih hH cov R B s.fnFn V
  | .cloL _ _ s, _ => nomatch s

def lapplyT (ih : SafeAt body k) (hH : HTy H Δ) (cov : Covers H ε)
    : VTy f (.lfn τ ε σ) → VTy v τ → Safe Δ ε (VTy · σ) (apply (eval body k) H f v)
  | .cloF R B s, V => callT ih hH cov R B s.fnLfn V
  | .cloL R B s, V => callT ih hH cov R B s.lfnLfn V

def matchT (ih : SafeAt body k) {alts : (c : Idx (S.ncon d)) → Br S (n + S.arity d c)}
    (A : ∀ c, Alt S Γ σ ε d dflt c (alts c)) (dd : Default S Γ σ ε d alts dflt) (R : ETy ρ Γ)
    (hH : HTy H Δ) (cov : Covers H ε)
    : VTy v (.dat d) → Safe Δ ε (VTy · σ) (matchAlts (eval body k) H ρ d alts dflt v)
  | .con (c := c) F => by
    simp only [matchAlts, eq_self, dite_true]
    unfold matchCon
    match h : alts c, A c with
    | .some _, .branch Db => exact ih Db (bindT F R) hH cov
    | .none, .covered hd _ => rw [hd]; exact ih (defaultTm (hd ▸ dd)) R hH cov
  | .cloF _ _ s | .cloL _ _ s => nomatch s

/-- (Perform): the innermost frame for `l` runs its clause under the frames below it; with no
frame, `l` is `IO`, since `Panic` has no operations. -/
def performT (ih : SafeAt body k) (hH : HTy H Δ) (hl : l ∈ ε) (cov : Covers H ε)
    (V : VTy v (S.opArg l o)) : Safe Δ ε (VTy · (S.opRes l o)) (doPerform (eval body k) H l o v) := by
  unfold doPerform
  match hf : findFrame l H with
  | some ⟨m, cls, ρc, H₂⟩ =>
    let f := findT hH hf
    let q := ih (f.cl o) (.bound V f.Rc) f.hH f.cov
    exact ⟨List.cons_subset.2 ⟨hl, List.nil_subset _⟩, .caught f.at_ q.esc f.fresh q.good .nil,
           fun h => by simp [hasPanic, q.pan h], q.res⟩
  | none =>
    by_cases hio : l = S.io
    · subst hio
      simp only [eq_self, ↓reduceIte]
      exact ⟨List.cons_subset.2 ⟨hl, List.nil_subset _⟩, .out (notFoundT hH hf) .nil, (fun h => nomatch h),
             (S.io_unit o).symm ▸ VTy.unit⟩
    · exfalso
      rcases cov l hl with h | h | h
      · exact hio h
      · subst h; have : Idx 0 := S.panic_nops ▸ o; nomatch this
      · simp [hf] at h

def safes (ih : SafeAt body k) : Typeds S Γ es ts ε → ETy ρ Γ → HTy H Δ → Covers H ε
    → Safe Δ ε (FTy · ts) (evals (eval body k) H ρ es)
  | .nil _, _, _, _ => safeRet .nil
  | .cons s D Ds, R, hH, cov =>
    safeBind ((ih D (splitT s R).1 hH (cov.mono sub)).mono sub) fun V =>
    safeBind ((safes ih Ds (splitT s R).2 hH (cov.mono sub)).mono sub) fun F =>
    safeRet (.cons V F)

def safeStep (ih : SafeAt body k) : Typed S Γ e τ ε → ETy ρ Γ → HTy H Δ → Covers H ε
    → Safe Δ ε (VTy · τ) (eval body (k + 1) H ρ e)
  | .var l _, R, _, _ => safeRet (lookupT R l)
  | .glob _ rfl, _, hH, _ => ih (wt _) .nil hH (fun _ h => nomatch h)
  | .unit _, _, _, _ => safeRet .unit
  | .lit _, _, _, _ => safeRet .int
  | .tt _, _, _, _ => safeRet .bool
  | .ff _, _, _, _ => safeRet .bool
  | .op s D₁ D₂, R, hH, cov =>
    safeBind ((ih D₁ (splitT s R).1 hH (cov.mono sub)).mono sub) fun V₁ =>
    safeBind ((ih D₂ (splitT s R).2 hH (cov.mono sub)).mono sub) fun V₂ =>
    arithT V₁ V₂ sub
  | .if' s D D₁ D₂, R, hH, cov =>
    safeBind ((ih D (splitT s R).1 hH (cov.mono sub)).mono sub)
      fun V => (branchT ih D₁ D₂ (splitT s R).2 hH (cov.mono sub) V).mono sub
  | .lam _ D, R, _, _ => safeRet (.cloF R D .refl)
  | .llam D, R, _, _ => safeRet (.cloL R D .refl)
  | .app s D₁ D₂, R, hH, cov =>
    safeBind ((ih D₁ (splitT s R).1 hH (cov.mono sub)).mono sub) fun Vf =>
    safeBind ((ih D₂ (splitT s R).2 hH (cov.mono sub)).mono sub) fun V =>
    (applyT ih hH (cov.mono sub) Vf V).mono sub
  | .lapp s D₁ D₂, R, hH, cov =>
    safeBind ((ih D₁ (splitT s R).1 hH (cov.mono sub)).mono sub) fun Vf =>
    safeBind ((ih D₂ (splitT s R).2 hH (cov.mono sub)).mono sub) fun V =>
    (lapplyT ih hH (cov.mono sub) Vf V).mono sub
  | .let' s D₁ D₂, R, hH, cov =>
    safeBind ((ih D₁ (splitT s R).1 hH (cov.mono sub)).mono sub) fun V =>
    (ih D₂ (.bound V (splitT s R).2) hH (cov.mono sub)).mono sub
  | .con Ds, R, hH, cov => safeBind (safes ih Ds R hH cov) fun F => safeRet (.con F)
  | .case s D A dd, R, hH, cov =>
    safeBind ((ih D (splitT s R).1 hH (cov.mono sub)).mono sub)
      fun V => (matchT ih A dd (splitT s R).2 hH (cov.mono sub) V).mono sub
  | .box D, R, hH, cov => safeBind (ih D R hH cov) fun V => safeRet (.box V)
  | .unbox D, R, hH, cov => safeBind (ih D R hH cov) unboxT
  | .perform D, R, hH, cov =>
    safeBind ((ih D R hH (cov.mono sub)).mono sub) fun V =>
    performT ih hH (by simp) cov V
  | .handle s D hne _ Cl, R, hH, cov =>
    let q := ih D (splitT s R).1 (.cons (splitT s R).2 Cl (cov.mono sub) hH) (coversPush cov)
    let ps := promote_spec hne hH.length _ q.good q.esc
    ⟨ps.2.1, ps.1, fun h => ps.2.2 (q.pan h), q.res⟩
  | .sub D st se, R, hH, cov => ((safeStep ih D R hH (cov.mono se)).map (upcast · st)).mono se

def safe : ∀ k, SafeAt body k
  | 0 => fun _ _ _ _ => ⟨List.nil_subset _, .nil, (fun h => nomatch h), PUnit.unit⟩
  | k + 1 => safeStep wt (safe k)

end Safety

/-- **Theorem 4 (effect soundness).** Under handlers that cover its effect, everything a
well-typed `e` lets escape (an operation no handler inside `e` catches, an unhandled `out`, a
panic) has its label in `ε`. -/
theorem effectSoundness {body : Bodies S} (wt : WellTyped body) (D : Typed S Γ e τ ε)
    (R : ETy ρ Γ) (hH : HTy H Δ) (cov : Covers H ε) (k : Nat)
    : tops (eval body k H ρ e).1 ⊆ ε :=
  (safe wt k D R hH cov).esc

/-- **Theorem 1 (type soundness, extended).** A well-typed `main` that leaves only `IO` and
`Panic` unhandled never gets stuck; it ends in a value of its type, or panics with `Panic ∈ ε`,
or runs out of fuel; and every operation it performs is handled inside it or is an `out`. -/
theorem typeSoundness₂ {body : Bodies S} (wt : WellTyped body) (D : Typed S .nil main τ ε)
    (hε : ε ⊆ [S.io, S.panic]) (k : Nat) :
    (eval body k [] .nil main).2 ≠ .stuck
    ∧ (∀ v, (eval body k [] .nil main).2 = .done v → Nonempty (VTy v τ))
    ∧ ((eval body k [] .nil main).2 = .panic → S.panic ∈ ε)
    ∧ tops (eval body k [] .nil main).1 ⊆ ε
    ∧ (∀ l d inner, .caught l d inner ∉ (eval body k [] .nil main).1) := by
  have cov : Covers [] ε := fun x hx => by
    rcases List.mem_cons.1 (hε hx) with h | h
    · exact .inl h
    · exact .inr (.inl (List.mem_singleton.1 h))
  let q := safe wt k D .nil .nil cov
  exact ⟨q.res.ne_stuck, fun _ h => q.res.done h, fun h => q.esc (q.good.nil_panic (q.pan h)),
         q.esc, fun _ _ _ => q.good.nil_caught⟩

end Keel.K2
