-- The λK₁ metatheory (spec/core.md §1.5), Theorem 1: type soundness. Theorem 2 (linearity)
-- is in Keel.Linearity, Theorem 3 (finite layout) in Keel.Layout.
open import Keel.Syntax

module Keel.Theorems (Σ : Sig) where

open Sig Σ

open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (just; nothing)
open import Data.Product using (∃; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Vec using (Vec; []; _∷_; _++_; lookup)
open import Data.Fin using (zero; suc)
open import Data.Nat using (zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst)
open import Relation.Nullary.Decidable using (yes; no)

open import Keel.Typing Σ
open import Keel.Semantics Σ

infix 4 ⊨_∶_ _⊨*_

-- Value and environment typing (the "extend typing to values" of Theorem 1's sketch).
data ⊨_∶_ : Val → Ty′ → Set
data _⊨*_ : ∀ {n} → Vec Val n → Ctx n → Set
data ⊨fields : ∀ {k} → Vec Val k → Vec Ty′ k → Set

data ⊨_∶_ where
  int  : ∀ {m} → ⊨ int m ∶ int
  bool : ∀ {b} → ⊨ bool b ∶ bool
  clo⇒ : ∀ {n τ σ} {ρ : Env n} {Γ e} → ρ ⊨* Γ → FreeCtx Γ → (just τ ∷ Γ) ⊢ e ∶ σ
       → ⊨ clo ρ e ∶ τ ⇒ σ
  clo⊸ : ∀ {n τ σ} {ρ : Env n} {Γ e} → ρ ⊨* Γ → (just τ ∷ Γ) ⊢ e ∶ σ → ⊨ clo ρ e ∶ τ ⊸ σ
  con  : ∀ {d c vs} → ⊨fields vs (fields d c) → ⊨ con d c vs ∶ dat d
  box  : ∀ {v τ} → ⊨ v ∶ τ → ⊨ box v ∶ box τ

-- A hole may hold any value: it is a linear binding the other side of a split owns.
data _⊨*_ where
  []   : [] ⊨* []
  hole : ∀ {n v} {ρ : Env n} {Γ} → ρ ⊨* Γ → (v ∷ ρ) ⊨* (nothing ∷ Γ)
  bound : ∀ {n v τ} {ρ : Env n} {Γ} → ⊨ v ∶ τ → ρ ⊨* Γ → (v ∷ ρ) ⊨* (just τ ∷ Γ)

data ⊨fields where
  []  : ⊨fields [] []
  _∷_ : ∀ {k v τ} {vs : Vec Val k} {ts} → ⊨ v ∶ τ → ⊨fields vs ts → ⊨fields (v ∷ vs) (τ ∷ ts)

-- Lemmas -----------------------------------------------------------------------------------

lookupT : ∀ {n} {Γ : Ctx n} {ρ : Env n} {i τ} → ρ ⊨* Γ → lookup Γ i ≡ just τ → ⊨ lookup ρ i ∶ τ
lookupT {i = zero}  (bound V R) refl = V
lookupT {i = zero}  (hole R) ()
lookupT {i = suc i} (bound V R) p≡ = lookupT R p≡
lookupT {i = suc i} (hole R) p≡ = lookupT R p≡

splitT : ∀ {n} {Γ Γ₁ Γ₂ : Ctx n} {ρ} → Γ ≔ Γ₁ ⋈ Γ₂ → ρ ⊨* Γ → ρ ⊨* Γ₁ × ρ ⊨* Γ₂
splitT [] [] = [] , []
splitT (hole s) (hole R) = let (R₁ , R₂) = splitT s R in hole R₁ , hole R₂
splitT (share _ s) (bound V R) = let (R₁ , R₂) = splitT s R in bound V R₁ , bound V R₂
splitT (left _ s) (bound V R) = let (R₁ , R₂) = splitT s R in bound V R₁ , hole R₂
splitT (right _ s) (bound V R) = let (R₁ , R₂) = splitT s R in hole R₁ , bound V R₂

bindT : ∀ {n k} {Γ : Ctx n} {ρ} {vs : Vec Val k} {ts} → ⊨fields vs ts → ρ ⊨* Γ
      → (vs ++ ρ) ⊨* bind ts Γ
bindT [] R = R
bindT (V ∷ F) R = bound V (bindT F R)

δT : ∀ o a b → ⊨ δ o a b ∶ opTy o
δT add a b = int
δT sub a b = int
δT mul a b = int
δT eq  a b = bool
δT lt  a b = bool

altBranch : ∀ {n} {Γ : Ctx n} {σ d def c b} → Alt Γ σ d def c (just b) → bind (fields d c) Γ ⊢ b ∶ σ
altBranch (branch D) = D

defaultTm : ∀ {n} {Γ : Ctx n} {σ d alts e₀} → Default Γ σ d alts (just e₀) → Γ ⊢ e₀ ∶ σ
defaultTm (some D _) = D

-- Theorem 1, preservation: evaluation keeps types ------------------------------------------

module _ {body : Bodies} (wt : WellTyped body) where
  pres  : ∀ {n} {Γ : Ctx n} {ρ e τ v} → Γ ⊢ e ∶ τ → ρ ⊨* Γ → _⊢_⇓_ body ρ e v → ⊨ v ∶ τ
  pres* : ∀ {n k} {Γ : Ctx n} {ρ} {es : Vec _ k} {ts vs}
        → Γ ⊢* es ∶ ts → ρ ⊨* Γ → _⊢_⇓*_ body ρ es vs → ⊨fields vs ts

  pres (var l _) R var = lookupT R l
  pres (glob {f = f} _ refl) R (glob E) = pres (wt f) [] E
  pres (lit _) R lit = int
  pres (tt _) R tt = bool
  pres (ff _) R ff = bool
  pres (op {o = o} _ _ _) R (op {a = a} {b} _ _) = δT o a b
  pres (if′ s _ D₁ _) R (if-t _ E) = pres D₁ (splitT s R .Data.Product.proj₂) E
  pres (if′ s _ _ D₂) R (if-f _ E) = pres D₂ (splitT s R .Data.Product.proj₂) E
  pres (lam fc D) R lam = clo⇒ R fc D
  pres (llam D) R llam = clo⊸ R D
  pres (app s D₁ D₂) R (app E₁ E₂ E) with splitT s R
  ... | R₁ , R₂ with pres D₁ R₁ E₁
  ...   | clo⇒ R′ _ B = pres B (bound (pres D₂ R₂ E₂) R′) E
  pres (lapp s D₁ D₂) R (app E₁ E₂ E) with splitT s R
  ... | R₁ , R₂ with pres D₁ R₁ E₁
  ...   | clo⊸ R′ B = pres B (bound (pres D₂ R₂ E₂) R′) E
  pres (let′ s D₁ D₂) R (let′ E₁ E₂) with splitT s R
  ... | R₁ , R₂ = pres D₂ (bound (pres D₁ R₁ E₁) R₂) E₂
  pres (con Ds) R (con Es) = con (pres* Ds R Es)
  pres (case s D A _) R (case E p≡ Eb) with splitT s R
  ... | R₁ , R₂ with pres D R₁ E
  ...   | con F = pres (altBranch (subst (Alt _ _ _ _ _) p≡ (A _))) (bindT F R₂) Eb
  pres (case s D _ dflt) R (case₀ E _ p≡ Eb) with splitT s R
  ... | R₁ , R₂ = pres (defaultTm (subst (Default _ _ _ _) p≡ dflt)) R₂ Eb
  pres (box′ D) R (box′ E) = box (pres D R E)
  pres (unbox D) R (unbox E) with pres D R E
  ... | box V = V

  pres* ([] _) R [] = []
  pres* (arg s D Ds) R (arg E Es) with splitT s R
  ... | R₁ , R₂ = pres D R₁ E ∷ pres* Ds R₂ Es

preservation : ∀ {n} {body : Bodies} {Γ : Ctx n} {ρ : Env n} {e τ v}
  → NoHiddenResources → WellTyped body
  → Γ ⊢ e ∶ τ → ρ ⊨* Γ → _⊢_⇓_ body ρ e v → ⊨ v ∶ τ
preservation _ wt = pres wt

-- Theorem 1, progress: the fuel evaluator never gets stuck --------------------------------

Safe : ∀ {A : Set} → (A → Set) → Res A → Set
Safe P timeout  = ⊤
Safe P stuck    = ⊥
Safe P (done a) = P a

safe-bind : ∀ {A B : Set} {P : A → Set} {Q : B → Set} (r : Res A) {f : A → Res B}
          → Safe P r → (∀ {a} → P a → Safe Q (f a)) → Safe Q (r >>= f)
safe-bind timeout _ _ = tt
safe-bind (done a) p k = k p

module Safety {body : Bodies} (wt : WellTyped body) where
  open Fuel body

  safe   : ∀ {n} {Γ : Ctx n} {ρ e τ} k → Γ ⊢ e ∶ τ → ρ ⊨* Γ → Safe (⊨_∶ τ) (eval k ρ e)
  safes  : ∀ {n m} {Γ : Ctx n} {ρ} {es : Vec _ m} {ts} k → Γ ⊢* es ∶ ts → ρ ⊨* Γ
         → Safe (λ vs → ⊨fields vs ts) (evals k ρ es)
  arithT : ∀ {o v₁ v₂} → ⊨ v₁ ∶ int → ⊨ v₂ ∶ int → Safe (⊨_∶ opTy o) (arith o v₁ v₂)
  branchT : ∀ {n} {Γ : Ctx n} {ρ e₁ e₂ τ v} k → Γ ⊢ e₁ ∶ τ → Γ ⊢ e₂ ∶ τ → ρ ⊨* Γ → ⊨ v ∶ bool
          → Safe (⊨_∶ τ) (choose k ρ e₁ e₂ v)
  applyT  : ∀ {τ σ f v} k → ⊨ f ∶ τ ⇒ σ → ⊨ v ∶ τ → Safe (⊨_∶ σ) (apply k f v)
  lapplyT : ∀ {τ σ f v} k → ⊨ f ∶ τ ⊸ σ → ⊨ v ∶ τ → Safe (⊨_∶ σ) (apply k f v)
  matchT  : ∀ {n} {Γ : Ctx n} {ρ σ d alts def v} k → (∀ c → Alt Γ σ d def c (alts c))
          → Default Γ σ d alts def → ρ ⊨* Γ → ⊨ v ∶ dat d → Safe (⊨_∶ σ) (match k ρ d alts def v)
  unboxT  : ∀ {τ v} → ⊨ v ∶ box τ → Safe (⊨_∶ τ) (unbox′ v)

  safe zero D R = tt
  safe (suc k) (var l _) R = lookupT R l
  safe (suc k) (glob {f = f} _ refl) R = safe k (wt f) []
  safe (suc k) (lit _) R = int
  safe (suc k) (tt _) R = bool
  safe (suc k) (ff _) R = bool
  safe {ρ = ρ} (suc k) (op {e₁ = e₁} {e₂ = e₂} s D₁ D₂) R with splitT s R
  ... | R₁ , R₂ = safe-bind (eval k ρ e₁) (safe k D₁ R₁) λ V₁ →
                  safe-bind (eval k ρ e₂) (safe k D₂ R₂) λ V₂ → arithT V₁ V₂
  safe {ρ = ρ} (suc k) (if′ {e = e} s D D₁ D₂) R with splitT s R
  ... | R₁ , R₂ = safe-bind (eval k ρ e) (safe k D R₁) (branchT k D₁ D₂ R₂)
  safe (suc k) (lam fc D) R = clo⇒ R fc D
  safe (suc k) (llam D) R = clo⊸ R D
  safe {ρ = ρ} (suc k) (app {e₁ = e₁} {e₂ = e₂} s D₁ D₂) R with splitT s R
  ... | R₁ , R₂ = safe-bind (eval k ρ e₁) (safe k D₁ R₁) λ Vf →
                  safe-bind (eval k ρ e₂) (safe k D₂ R₂) (applyT k Vf)
  safe {ρ = ρ} (suc k) (lapp {e₁ = e₁} {e₂ = e₂} s D₁ D₂) R with splitT s R
  ... | R₁ , R₂ = safe-bind (eval k ρ e₁) (safe k D₁ R₁) λ Vf →
                  safe-bind (eval k ρ e₂) (safe k D₂ R₂) (lapplyT k Vf)
  safe {ρ = ρ} (suc k) (let′ {e₁ = e₁} s D₁ D₂) R with splitT s R
  ... | R₁ , R₂ = safe-bind (eval k ρ e₁) (safe k D₁ R₁) λ V → safe k D₂ (bound V R₂)
  safe {ρ = ρ} (suc k) (con {es = es} Ds) R = safe-bind (evals k ρ es) (safes k Ds R) con
  safe {ρ = ρ} (suc k) (case {e = e} s D A dflt) R with splitT s R
  ... | R₁ , R₂ = safe-bind (eval k ρ e) (safe k D R₁) (matchT k A dflt R₂)
  safe {ρ = ρ} (suc k) (box′ {e = e} D) R = safe-bind (eval k ρ e) (safe k D R) box
  safe {ρ = ρ} (suc k) (unbox {e = e} D) R = safe-bind (eval k ρ e) (safe k D R) unboxT

  safes k ([] _) R = []
  safes {ρ = ρ} k (arg {e = e} {es = es} s D Ds) R with splitT s R
  ... | R₁ , R₂ = safe-bind (eval k ρ e) (safe k D R₁) λ V →
                  safe-bind (evals k ρ es) (safes k Ds R₂) λ F → V ∷ F

  arithT {o} {int a} {int b} int int = δT o a b

  branchT k D₁ D₂ R (bool {true}) = safe k D₁ R
  branchT k D₁ D₂ R (bool {false}) = safe k D₂ R

  applyT k (clo⇒ R _ B) V = safe k B (bound V R)
  lapplyT k (clo⊸ R B) V = safe k B (bound V R)

  matchT {d = d} {alts} k A dflt R (con {c = c} F) with d ≟ᴰ d
  ... | no ¬p = ⊥-elim (¬p refl)
  ... | yes refl with alts c | A c
  ...   | just b  | branch Db = safe k Db (bindT F R)
  ...   | nothing | covered refl _ = safe k (defaultTm dflt) R

  unboxT (box V) = V

no-stuck : ∀ {n} {body : Bodies} {Γ : Ctx n} {ρ e τ} → WellTyped body → Γ ⊢ e ∶ τ → ρ ⊨* Γ
         → ∀ k → Fuel.eval body k ρ e ≢ stuck
no-stuck wt D R k p≡ = subst (Safe _) p≡ (Safety.safe wt k D R)

-- The fuel evaluator agrees with the big-step relation ------------------------------------

bind-inv : ∀ {A B : Set} (r : Res A) {f : A → Res B} {b} → (r >>= f) ≡ done b
         → ∃ λ a → r ≡ done a × f a ≡ done b
bind-inv (done a) p≡ = a , refl , p≡
bind-inv timeout ()
bind-inv stuck ()

stuck≢done : ∀ {A : Set} {a : A} → stuck ≡ done a → ⊥
stuck≢done ()

module Adequacy (body : Bodies) where
  open Fuel body

  sound  : ∀ {n} {ρ : Env n} {e v} k → eval k ρ e ≡ done v → _⊢_⇓_ body ρ e v
  sounds : ∀ {n m} {ρ : Env n} {es : Vec _ m} {vs} k → evals k ρ es ≡ done vs → _⊢_⇓*_ body ρ es vs
  soundOp : ∀ {n} {ρ : Env n} {o e₁ e₂ v₁ v₂ v} → _⊢_⇓_ body ρ e₁ v₁ → _⊢_⇓_ body ρ e₂ v₂
          → arith o v₁ v₂ ≡ done v → _⊢_⇓_ body ρ (op o e₁ e₂) v
  soundIf : ∀ {n} {ρ : Env n} {e e₁ e₂ c v} k → _⊢_⇓_ body ρ e c → choose k ρ e₁ e₂ c ≡ done v
          → _⊢_⇓_ body ρ (if′ e e₁ e₂) v
  soundApp : ∀ {n} {ρ : Env n} {e₁ e₂ f a v} k → _⊢_⇓_ body ρ e₁ f → _⊢_⇓_ body ρ e₂ a
           → apply k f a ≡ done v → _⊢_⇓_ body ρ (app e₁ e₂) v
  soundCase : ∀ {n} {ρ : Env n} {e d alts def s v} k → _⊢_⇓_ body ρ e s
            → match k ρ d alts def s ≡ done v → _⊢_⇓_ body ρ (case e d alts def) v
  soundUnbox : ∀ {n} {ρ : Env n} {e b v} → _⊢_⇓_ body ρ e b → unbox′ b ≡ done v
             → _⊢_⇓_ body ρ (unbox e) v

  sound zero ()
  sound {e = var i} (suc k) refl = var
  sound {e = glob f} (suc k) p≡ = glob (sound k p≡)
  sound {e = lit m} (suc k) refl = lit
  sound {e = tt} (suc k) refl = tt
  sound {e = ff} (suc k) refl = ff
  sound {ρ = ρ} {e = op o e₁ e₂} (suc k) p≡ with bind-inv (eval k ρ e₁) p≡
  ... | v₁ , eq₁ , eq′ with bind-inv (eval k ρ e₂) eq′
  ...   | v₂ , eq₂ , eq₃ = soundOp (sound k eq₁) (sound k eq₂) eq₃
  sound {ρ = ρ} {e = if′ e e₁ e₂} (suc k) p≡ with bind-inv (eval k ρ e) p≡
  ... | c , eq₁ , eq₂ = soundIf k (sound k eq₁) eq₂
  sound {e = lam τ e} (suc k) refl = lam
  sound {e = llam τ e} (suc k) refl = llam
  sound {ρ = ρ} {e = app e₁ e₂} (suc k) p≡ with bind-inv (eval k ρ e₁) p≡
  ... | f , eq₁ , eq′ with bind-inv (eval k ρ e₂) eq′
  ...   | a , eq₂ , eq₃ = soundApp k (sound k eq₁) (sound k eq₂) eq₃
  sound {ρ = ρ} {e = let′ e₁ e₂} (suc k) p≡ with bind-inv (eval k ρ e₁) p≡
  ... | v₁ , eq₁ , eq₂ = let′ (sound k eq₁) (sound k eq₂)
  sound {ρ = ρ} {e = con d c es} (suc k) p≡ with bind-inv (evals k ρ es) p≡
  ... | vs , eq₁ , refl = con (sounds k eq₁)
  sound {ρ = ρ} {e = case e d alts def} (suc k) p≡ with bind-inv (eval k ρ e) p≡
  ... | s , eq₁ , eq₂ = soundCase k (sound k eq₁) eq₂
  sound {ρ = ρ} {e = box′ e} (suc k) p≡ with bind-inv (eval k ρ e) p≡
  ... | v , eq₁ , refl = box′ (sound k eq₁)
  sound {ρ = ρ} {e = unbox e} (suc k) p≡ with bind-inv (eval k ρ e) p≡
  ... | b , eq₁ , eq₂ = soundUnbox (sound k eq₁) eq₂

  sounds {es = []} k refl = []
  sounds {ρ = ρ} {es = e ∷ es} k p≡ with bind-inv (eval k ρ e) p≡
  ... | v , eq₁ , eq′ with bind-inv (evals k ρ es) eq′
  ...   | vs , eq₂ , refl = arg (sound k eq₁) (sounds k eq₂)

  soundOp {v₁ = int a} {int b} E₁ E₂ refl = op E₁ E₂
  soundOp {v₁ = int a} {bool _} _ _ ()
  soundOp {v₁ = int a} {clo _ _} _ _ ()
  soundOp {v₁ = int a} {con _ _ _} _ _ ()
  soundOp {v₁ = int a} {box _} _ _ ()
  soundOp {v₁ = bool _} _ _ ()
  soundOp {v₁ = clo _ _} _ _ ()
  soundOp {v₁ = con _ _ _} _ _ ()
  soundOp {v₁ = box _} _ _ ()

  soundIf {c = bool true} k E p≡ = if-t E (sound k p≡)
  soundIf {c = bool false} k E p≡ = if-f E (sound k p≡)
  soundIf {c = int _} k E ()
  soundIf {c = clo _ _} k E ()
  soundIf {c = con _ _ _} k E ()
  soundIf {c = box _} k E ()

  soundApp {f = clo ρ′ b} k E₁ E₂ p≡ = app E₁ E₂ (sound k p≡)
  soundApp {f = int _} k _ _ ()
  soundApp {f = bool _} k _ _ ()
  soundApp {f = con _ _ _} k _ _ ()
  soundApp {f = box _} k _ _ ()

  soundCase {d = d} {alts} {def} {s = con d′ c vs} k E p≡ with d′ ≟ᴰ d
  ... | no _ = ⊥-elim (stuck≢done p≡)
  ... | yes refl with alts c in eqa
  ...   | just b = case E eqa (sound k p≡)
  ...   | nothing with def
  ...     | just e₀ = case₀ E eqa refl (sound k p≡)
  ...     | nothing = ⊥-elim (stuck≢done p≡)
  soundCase {s = int _} k E ()
  soundCase {s = bool _} k E ()
  soundCase {s = clo _ _} k E ()
  soundCase {s = box _} k E ()

  soundUnbox {b = box v} E refl = unbox E
  soundUnbox {b = int _} E ()
  soundUnbox {b = bool _} E ()
  soundUnbox {b = clo _ _} E ()
  soundUnbox {b = con _ _ _} E ()

-- Theorem 1 for a program: with any fuel, main runs out of fuel or ends in a value of its type
-- that the big-step semantics also reaches. It never gets stuck.
type-soundness : ∀ {body : Bodies} {main τ} → WellTyped body → [] ⊢ main ∶ τ → ∀ k
  → Fuel.eval body k [] main ≡ timeout
    ⊎ ∃ λ v → Fuel.eval body k [] main ≡ done v × _⊢_⇓_ body [] main v × ⊨ v ∶ τ
type-soundness {body} {main} wt D k with Fuel.eval body k [] main in p≡ | Safety.safe wt k D []
... | timeout | _ = inj₁ refl
... | done v  | V = inj₂ (v , refl , Adequacy.sound body k p≡ , V)
