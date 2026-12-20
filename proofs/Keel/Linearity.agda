-- Theorem 2 (linearity: no duplication, no loss; spec/core.md §1.5).
--
-- The semantics of Keel.Semantics, instrumented: every value of a Lin type gets an identity
-- when it is made (a λ° closure, or a constructor of a linear data type), and evaluation
-- records the identities it creates and the ones it consumes (calling a λ° closure, or
-- matching a linear constructor in case). Erasing the identities gives Keel.Semantics' run.
--
-- The theorem is a ledger, for each identity i: what the environment owns, plus what
-- evaluation creates, is what it consumes plus what the result owns. Ownership follows the
-- typing: a hole owns nothing, a free value owns nothing (rule 1, and a λ captures only free
-- bindings), and a split gives each linear binding to one side. So a closed program of a free
-- type consumes every identity exactly as many times as it creates it: with fresh identities,
-- each linear value is consumed once, never copied and never dropped.
open import Keel.Syntax

module Keel.Linearity (Σ : Sig) where

open Sig Σ

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Fin using (Fin; zero; suc)
open import Data.Integer using (ℤ)
import Data.Integer as ℤ
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≟_)
import Data.Nat as ℕ
open import Data.Nat.Properties using (+-assoc; +-comm; +-identityʳ)
open import Data.Product using (Σ-syntax; ∃₂; _,_)
open import Data.Vec using (Vec; []; _∷_; lookup)
import Data.Vec as Vec
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable using (does)
open import Function using (_$_)

open import Keel.Typing Σ
import Keel.Semantics Σ as S

-- Values with identities ------------------------------------------------------------------

data LVal : Set where
  int  : ℤ → LVal
  bool : Bool → LVal
  clo  : ∀ {n} → Maybe ℕ → Vec LVal n → Tm′ (suc n) → LVal   -- just j: a λ° closure
  con  : Maybe ℕ → (d : Data) (c : Fin (ncon d)) → Vec LVal (arity d c) → LVal
  box  : LVal → LVal

LEnv : ℕ → Set
LEnv = Vec LVal

tags : Maybe ℕ → List ℕ
tags nothing  = []
tags (just j) = j ∷ []

δL : Op Σ → ℤ → ℤ → LVal
δL add a b = int (a ℤ.+ b)
δL sub a b = int (a ℤ.- b)
δL mul a b = int (a ℤ.* b)
δL eq  a b = bool (does (a ℤ.≟ b))
δL lt  a b = bool (does (a ℤ.<? b))

module Instrumented (body : Bodies) where

  infix 4 _⊢_⇓_⟨_,_⟩ _⊢_⇓*_⟨_,_⟩

  -- ρ ⊢ e ⇓ v ⟨ cr , cs ⟩: e evaluates to v, creating the identities cr and consuming cs.
  -- A new identity may be any number: the theorem holds for every choice.
  data _⊢_⇓_⟨_,_⟩ {n} (ρ : LEnv n) : Tm′ n → LVal → List ℕ → List ℕ → Set
  data _⊢_⇓*_⟨_,_⟩ {n} (ρ : LEnv n) : ∀ {k} → Vec (Tm′ n) k → Vec LVal k → List ℕ → List ℕ → Set

  data _⊢_⇓_⟨_,_⟩ {n} ρ where
    var   : ∀ {i} → ρ ⊢ var i ⇓ lookup ρ i ⟨ [] , [] ⟩
    glob  : ∀ {f v cr cs} → [] ⊢ body f ⇓ v ⟨ cr , cs ⟩ → ρ ⊢ glob f ⇓ v ⟨ cr , cs ⟩
    lit   : ∀ {m} → ρ ⊢ lit m ⇓ int m ⟨ [] , [] ⟩
    tt    : ρ ⊢ tt ⇓ bool true ⟨ [] , [] ⟩
    ff    : ρ ⊢ ff ⇓ bool false ⟨ [] , [] ⟩
    op    : ∀ {o e₁ e₂ a b cr₁ cs₁ cr₂ cs₂} → ρ ⊢ e₁ ⇓ int a ⟨ cr₁ , cs₁ ⟩
          → ρ ⊢ e₂ ⇓ int b ⟨ cr₂ , cs₂ ⟩ → ρ ⊢ op o e₁ e₂ ⇓ δL o a b ⟨ cr₁ ++ cr₂ , cs₁ ++ cs₂ ⟩
    if-t  : ∀ {e e₁ e₂ v cr₁ cs₁ cr₂ cs₂} → ρ ⊢ e ⇓ bool true ⟨ cr₁ , cs₁ ⟩
          → ρ ⊢ e₁ ⇓ v ⟨ cr₂ , cs₂ ⟩ → ρ ⊢ if′ e e₁ e₂ ⇓ v ⟨ cr₁ ++ cr₂ , cs₁ ++ cs₂ ⟩
    if-f  : ∀ {e e₁ e₂ v cr₁ cs₁ cr₂ cs₂} → ρ ⊢ e ⇓ bool false ⟨ cr₁ , cs₁ ⟩
          → ρ ⊢ e₂ ⇓ v ⟨ cr₂ , cs₂ ⟩ → ρ ⊢ if′ e e₁ e₂ ⇓ v ⟨ cr₁ ++ cr₂ , cs₁ ++ cs₂ ⟩
    lam   : ∀ {τ e} → ρ ⊢ lam τ e ⇓ clo nothing ρ e ⟨ [] , [] ⟩
    llam  : ∀ {τ e j} → ρ ⊢ llam τ e ⇓ clo (just j) ρ e ⟨ j ∷ [] , [] ⟩
    -- calling a λ° closure consumes it
    app   : ∀ {m e₁ e₂ t v₂ v cr₁ cs₁ cr₂ cs₂ cr₃ cs₃} {ρ′ : LEnv m} {e}
          → ρ ⊢ e₁ ⇓ clo t ρ′ e ⟨ cr₁ , cs₁ ⟩ → ρ ⊢ e₂ ⇓ v₂ ⟨ cr₂ , cs₂ ⟩
          → (v₂ ∷ ρ′) ⊢ e ⇓ v ⟨ cr₃ , cs₃ ⟩
          → ρ ⊢ app e₁ e₂ ⇓ v ⟨ cr₁ ++ cr₂ ++ cr₃ , cs₁ ++ cs₂ ++ tags t ++ cs₃ ⟩
    let′  : ∀ {e₁ e₂ v₁ v cr₁ cs₁ cr₂ cs₂} → ρ ⊢ e₁ ⇓ v₁ ⟨ cr₁ , cs₁ ⟩
          → (v₁ ∷ ρ) ⊢ e₂ ⇓ v ⟨ cr₂ , cs₂ ⟩ → ρ ⊢ let′ e₁ e₂ ⇓ v ⟨ cr₁ ++ cr₂ , cs₁ ++ cs₂ ⟩
    con-free : ∀ {d c es vs cr cs} → linear d ≡ false → ρ ⊢ es ⇓* vs ⟨ cr , cs ⟩
             → ρ ⊢ con d c es ⇓ con nothing d c vs ⟨ cr , cs ⟩
    con-lin  : ∀ {d c es vs cr cs j} → linear d ≡ true → ρ ⊢ es ⇓* vs ⟨ cr , cs ⟩
             → ρ ⊢ con d c es ⇓ con (just j) d c vs ⟨ j ∷ cr , cs ⟩
    -- matching a linear constructor consumes it; its fields move into the branch
    case  : ∀ {e d alts def t c vs b v cr₁ cs₁ cr₂ cs₂} → ρ ⊢ e ⇓ con t d c vs ⟨ cr₁ , cs₁ ⟩
          → alts c ≡ just b → (vs Vec.++ ρ) ⊢ b ⇓ v ⟨ cr₂ , cs₂ ⟩
          → ρ ⊢ case e d alts def ⇓ v ⟨ cr₁ ++ cr₂ , cs₁ ++ tags t ++ cs₂ ⟩
    case₀ : ∀ {e d alts def t c vs e₀ v cr₁ cs₁ cr₂ cs₂} → ρ ⊢ e ⇓ con t d c vs ⟨ cr₁ , cs₁ ⟩
          → alts c ≡ nothing → def ≡ just e₀ → ρ ⊢ e₀ ⇓ v ⟨ cr₂ , cs₂ ⟩
          → ρ ⊢ case e d alts def ⇓ v ⟨ cr₁ ++ cr₂ , cs₁ ++ tags t ++ cs₂ ⟩
    box′  : ∀ {e v cr cs} → ρ ⊢ e ⇓ v ⟨ cr , cs ⟩ → ρ ⊢ box′ e ⇓ box v ⟨ cr , cs ⟩
    unbox : ∀ {e v cr cs} → ρ ⊢ e ⇓ box v ⟨ cr , cs ⟩ → ρ ⊢ unbox e ⇓ v ⟨ cr , cs ⟩

  data _⊢_⇓*_⟨_,_⟩ {n} ρ where
    []  : ρ ⊢ [] ⇓* [] ⟨ [] , [] ⟩
    arg : ∀ {k e v cr₁ cs₁ cr₂ cs₂} {es : Vec _ k} {vs} → ρ ⊢ e ⇓ v ⟨ cr₁ , cs₁ ⟩
        → ρ ⊢ es ⇓* vs ⟨ cr₂ , cs₂ ⟩ → ρ ⊢ (e ∷ es) ⇓* (v ∷ vs) ⟨ cr₁ ++ cr₂ , cs₁ ++ cs₂ ⟩

-- Erasing identities gives Keel.Semantics' evaluation -----------------------------------

erase  : LVal → S.Val
eraseV : ∀ {n} → Vec LVal n → Vec S.Val n
erase (int m) = S.int m
erase (bool b) = S.bool b
erase (clo t ρ e) = S.clo (eraseV ρ) e
erase (con t d c vs) = S.con d c (eraseV vs)
erase (box v) = S.box (erase v)
eraseV [] = []
eraseV (v ∷ vs) = erase v ∷ eraseV vs

erase-lookup : ∀ {n} (ρ : LEnv n) i → lookup (eraseV ρ) i ≡ erase (lookup ρ i)
erase-lookup (v ∷ ρ) zero = refl
erase-lookup (v ∷ ρ) (suc i) = erase-lookup ρ i

erase-++ : ∀ {m n} (vs : Vec LVal m) (ρ : LEnv n) → eraseV (vs Vec.++ ρ) ≡ eraseV vs Vec.++ eraseV ρ
erase-++ [] ρ = refl
erase-++ (v ∷ vs) ρ = cong (erase v ∷_) (erase-++ vs ρ)

erase-δ : ∀ o a b → erase (δL o a b) ≡ S.δ o a b
erase-δ add a b = refl
erase-δ sub a b = refl
erase-δ mul a b = refl
erase-δ eq  a b = refl
erase-δ lt  a b = refl

module _ (body : Bodies) where
  open Instrumented body

  erases  : ∀ {n} {ρ : LEnv n} {e v cr cs} → ρ ⊢ e ⇓ v ⟨ cr , cs ⟩ → S._⊢_⇓_ body (eraseV ρ) e (erase v)
  erases* : ∀ {n k} {ρ : LEnv n} {es : Vec _ k} {vs cr cs} → ρ ⊢ es ⇓* vs ⟨ cr , cs ⟩
          → S._⊢_⇓*_ body (eraseV ρ) es (eraseV vs)
  erases {ρ = ρ} (var {i}) = subst (S._⊢_⇓_ body (eraseV ρ) (var i)) (erase-lookup ρ i) S.var
  erases (glob E) = S.glob (erases E)
  erases lit = S.lit
  erases tt = S.tt
  erases ff = S.ff
  erases {ρ = ρ} (op {o} {e₁} {e₂} {a} {b} E₁ E₂) =
    subst (S._⊢_⇓_ body (eraseV ρ) (op o e₁ e₂)) (sym (erase-δ o a b)) (S.op (erases E₁) (erases E₂))
  erases (if-t E E₁) = S.if-t (erases E) (erases E₁)
  erases (if-f E E₂) = S.if-f (erases E) (erases E₂)
  erases lam = S.lam
  erases llam = S.llam
  erases (app E₁ E₂ E) = S.app (erases E₁) (erases E₂) (erases E)
  erases (let′ E₁ E₂) = S.let′ (erases E₁) (erases E₂)
  erases (con-free _ Es) = S.con (erases* Es)
  erases (con-lin _ Es) = S.con (erases* Es)
  erases {ρ = ρ} (case {vs = vs} E p≡ Eb) =
    S.case (erases E) p≡ (subst (λ ρ′ → S._⊢_⇓_ body ρ′ _ _) (erase-++ vs ρ) (erases Eb))
  erases (case₀ E p≡ q≡ E₀) = S.case₀ (erases E) p≡ q≡ (erases E₀)
  erases (box′ E) = S.box′ (erases E)
  erases (unbox E) = S.unbox (erases E)
  erases* [] = S.[]
  erases* (arg E Es) = S.arg (erases E) (erases* Es)

-- Typing of values with identities --------------------------------------------------------

infix 4 ⊨_∶_ _⊨*_

data ⊨_∶_ : LVal → Ty′ → Set
data _⊨*_ : ∀ {n} → LEnv n → Ctx n → Set
data ⊨fields : ∀ {k} → Vec LVal k → Vec Ty′ k → Set

data ⊨_∶_ where
  int  : ∀ {m} → ⊨ int m ∶ int
  bool : ∀ {b} → ⊨ bool b ∶ bool
  clo⇒ : ∀ {n τ σ} {ρ : LEnv n} {Γ e} → ρ ⊨* Γ → FreeCtx Γ → (just τ ∷ Γ) ⊢ e ∶ σ
       → ⊨ clo nothing ρ e ∶ τ ⇒ σ
  clo⊸ : ∀ {n τ σ j} {ρ : LEnv n} {Γ e} → ρ ⊨* Γ → (just τ ∷ Γ) ⊢ e ∶ σ
       → ⊨ clo (just j) ρ e ∶ τ ⊸ σ
  con-free : ∀ {d c vs} → linear d ≡ false → ⊨fields vs (fields d c) → ⊨ con nothing d c vs ∶ dat d
  con-lin  : ∀ {d c vs j} → linear d ≡ true → ⊨fields vs (fields d c) → ⊨ con (just j) d c vs ∶ dat d
  box  : ∀ {v τ} → ⊨ v ∶ τ → ⊨ box v ∶ box τ

data _⊨*_ where
  []    : [] ⊨* []
  hole  : ∀ {n v} {ρ : LEnv n} {Γ} → ρ ⊨* Γ → (v ∷ ρ) ⊨* (nothing ∷ Γ)
  bound : ∀ {n v τ} {ρ : LEnv n} {Γ} → ⊨ v ∶ τ → ρ ⊨* Γ → (v ∷ ρ) ⊨* (just τ ∷ Γ)

data ⊨fields where
  []  : ⊨fields [] []
  _∷_ : ∀ {k v τ} {vs : Vec LVal k} {ts} → ⊨ v ∶ τ → ⊨fields vs ts → ⊨fields (v ∷ vs) (τ ∷ ts)

altBranch : ∀ {n} {Γ : Ctx n} {σ d def c b} → Alt Γ σ d def c (just b) → bind (fields d c) Γ ⊢ b ∶ σ
altBranch (branch D) = D

altFree : ∀ {n} {Γ : Ctx n} {σ d def c} → Alt Γ σ d def c nothing → All Free (fields d c)
altFree (covered _ a) = a

defaultTm : ∀ {n} {Γ : Ctx n} {σ d alts e₀} → Default Γ σ d alts (just e₀) → Γ ⊢ e₀ ∶ σ
defaultTm (some D _) = D

-- The ledger, for one identity i ----------------------------------------------------------

module Ledger (i : ℕ) where

  -- How many times i occurs.
  # : List ℕ → ℕ
  # [] = 0
  # (j ∷ js) = (if does (i ≟ j) then 1 else 0) + # js

  #-++ : ∀ xs ys → # (xs ++ ys) ≡ # xs + # ys
  #-++ [] ys = refl
  #-++ (j ∷ xs) ys = trans (cong (_ +_) (#-++ xs ys)) (sym (+-assoc (if does (i ≟ j) then 1 else 0) _ _))

  -- How many times a value, environment or field list owns i.
  own  : ∀ {v τ} → ⊨ v ∶ τ → ℕ
  ownE : ∀ {n} {ρ : LEnv n} {Γ} → ρ ⊨* Γ → ℕ
  ownF : ∀ {k} {vs : Vec LVal k} {ts} → ⊨fields vs ts → ℕ
  own int = 0
  own bool = 0
  own (clo⇒ _ _ _) = 0
  own (clo⊸ {j = j} R _) = # (j ∷ []) + ownE R
  own (con-free _ F) = ownF F
  own (con-lin {j = j} _ F) = # (j ∷ []) + ownF F
  own (box V) = own V
  ownE [] = 0
  ownE (hole R) = ownE R
  ownE (bound V R) = own V + ownE R
  ownF [] = 0
  ownF (V ∷ F) = own V + ownF F

  -- a + created = consumed + b
  record Led (a : ℕ) (cr cs : List ℕ) (b : ℕ) : Set where
    constructor led
    field balance : a + # cr ≡ # cs + b

  open ≡-Reasoning

  seqL : ∀ {a b c cr₁ cs₁ cr₂ cs₂} → Led a cr₁ cs₁ b → Led b cr₂ cs₂ c → Led a (cr₁ ++ cr₂) (cs₁ ++ cs₂) c
  seqL {a} {b} {c} {cr₁} {cs₁} {cr₂} {cs₂} (led h₁) (led h₂) = led $ begin
    a + # (cr₁ ++ cr₂)          ≡⟨ cong (a +_) (#-++ cr₁ cr₂) ⟩
    a + (# cr₁ + # cr₂)         ≡⟨ sym (+-assoc a _ _) ⟩
    (a + # cr₁) + # cr₂         ≡⟨ cong (_+ # cr₂) h₁ ⟩
    (# cs₁ + b) + # cr₂         ≡⟨ +-assoc (# cs₁) b _ ⟩
    # cs₁ + (b + # cr₂)         ≡⟨ cong (# cs₁ +_) h₂ ⟩
    # cs₁ + (# cs₂ + c)         ≡⟨ sym (+-assoc (# cs₁) _ c) ⟩
    (# cs₁ + # cs₂) + c         ≡⟨ cong (_+ c) (sym (#-++ cs₁ cs₂)) ⟩
    # (cs₁ ++ cs₂) + c          ∎

  -- what the rest of the evaluation holds on to stays put
  frameR : ∀ {a b cr cs} f → Led a cr cs b → Led (a + f) cr cs (b + f)
  frameR {a} {b} {cr} {cs} f (led h) = led $ begin
    (a + f) + # cr   ≡⟨ +-assoc a f _ ⟩
    a + (f + # cr)   ≡⟨ cong (a +_) (+-comm f _) ⟩
    a + (# cr + f)   ≡⟨ sym (+-assoc a _ f) ⟩
    (a + # cr) + f   ≡⟨ cong (_+ f) h ⟩
    (# cs + b) + f   ≡⟨ +-assoc (# cs) b f ⟩
    # cs + (b + f)   ∎

  frameL : ∀ {a b cr cs} f → Led a cr cs b → Led (f + a) cr cs (f + b)
  frameL {a} {b} f h = subst₂′ (+-comm a f) (+-comm b f) (frameR f h)
    where
    subst₂′ : ∀ {x x′ y y′ cr cs} → x ≡ x′ → y ≡ y′ → Led x cr cs y → Led x′ cr cs y′
    subst₂′ refl refl h = h

  eqL : ∀ {a a′ b cr cs} → a′ ≡ a → Led a cr cs b → Led a′ cr cs b
  eqL refl h = h

  eqR : ∀ {a b b′ cr cs} → b ≡ b′ → Led a cr cs b → Led a cr cs b′
  eqR refl h = h

  nothing-happens : ∀ {a} → Led a [] [] a
  nothing-happens {a} = led (+-identityʳ a)

  consume : ∀ t {a} → Led (# (tags t) + a) [] (tags t) a
  consume t {a} = led (+-identityʳ _)

  create : ∀ j {a} → Led a (j ∷ []) [] (# (j ∷ []) + a)
  create j {a} = led (+-comm a _)

  module _ (nhr : NoHiddenResources) where

    -- A free value owns nothing: rule 1, and a λ captures free bindings only.
    free-own : ∀ {v τ} (V : ⊨ v ∶ τ) → Free τ → own V ≡ 0
    free-ownF : ∀ {k} {vs : Vec LVal k} {ts} (F : ⊨fields vs ts) → All Free ts → ownF F ≡ 0
    free-ownE : ∀ {n} {ρ : LEnv n} {Γ} (R : ρ ⊨* Γ) → FreeCtx Γ → ownE R ≡ 0
    lin-not-free : ∀ {d} → linear d ≡ true → κ Σ (dat d) ≡ free → 0 ≡ 1
    free-own int _ = refl
    free-own bool _ = refl
    free-own (clo⇒ _ _ _) _ = refl
    free-own (clo⊸ _ _) ()
    free-own (con-free {d} {c} lf F) _ = free-ownF F (nhr d c lf)
    free-own (con-lin l≡ F) fr with lin-not-free l≡ fr
    ... | ()
    free-own (box V) fr = free-own V fr
    free-ownF [] _ = refl
    free-ownF (V ∷ F) (fr ∷ frs) = cong₂ _+_ (free-own V fr) (free-ownF F frs)
    free-ownE [] _ = refl
    free-ownE (hole R) (_ ∷ fc) = free-ownE R fc
    free-ownE (bound V R) (fr ∷ fc) = cong₂ _+_ (free-own V fr) (free-ownE R fc)
    lin-not-free {d} l≡ fr with linear d
    lin-not-free {d} l≡ () | true
    lin-not-free {d} () fr | false

    -- A variable takes what the environment owns: everything else in it is free.
    lookupL : ∀ {n} {Γ : Ctx n} {ρ : LEnv n} {i τ} (R : ρ ⊨* Γ) → Vec.lookup Γ i ≡ just τ
            → FreeCtx (Γ Vec.[ i ]≔ nothing) → Σ[ V ∈ ⊨ lookup ρ i ∶ τ ] ownE R ≡ own V
    lookupL {i = zero} (bound V R) refl (_ ∷ fc) = V , trans (cong (own V +_) (free-ownE R fc)) (+-identityʳ _)
    lookupL {i = zero} (hole R) ()
    lookupL {i = suc i} (bound V R) p≡ (fr ∷ fc) with lookupL R p≡ fc
    ... | V′ , o = V′ , trans (cong (_+ ownE R) (free-own V fr)) o
    lookupL {i = suc i} (hole R) p≡ (_ ∷ fc) = lookupL R p≡ fc

    -- A split gives each linear binding to one side, and a free one owns nothing.
    splitL : ∀ {n} {Γ Γ₁ Γ₂ : Ctx n} {ρ} → Γ ≔ Γ₁ ⋈ Γ₂ → (R : ρ ⊨* Γ)
           → ∃₂ λ (R₁ : ρ ⊨* Γ₁) (R₂ : ρ ⊨* Γ₂) → ownE R ≡ ownE R₁ + ownE R₂
    splitL [] [] = [] , [] , refl
    splitL (hole s) (hole R) with splitL s R
    ... | R₁ , R₂ , o = hole R₁ , hole R₂ , o
    splitL (share fr s) (bound V R) with splitL s R
    ... | R₁ , R₂ , o = bound V R₁ , bound V R₂ , (begin
      own V + ownE R                       ≡⟨ cong (_+ ownE R) (free-own V fr) ⟩
      ownE R                               ≡⟨ o ⟩
      ownE R₁ + ownE R₂                    ≡⟨ sym (cong₂ (λ x y → (x + ownE R₁) + (y + ownE R₂)) (free-own V fr) (free-own V fr)) ⟩
      (own V + ownE R₁) + (own V + ownE R₂) ∎)
    splitL (left _ s) (bound V R) with splitL s R
    ... | R₁ , R₂ , o = bound V R₁ , hole R₂ , trans (cong (own V +_) o) (sym (+-assoc (own V) _ _))
    splitL (right _ s) (bound V R) with splitL s R
    ... | R₁ , R₂ , o = hole R₁ , bound V R₂ , (begin
      own V + ownE R                   ≡⟨ cong (own V +_) o ⟩
      own V + (ownE R₁ + ownE R₂)      ≡⟨ sym (+-assoc (own V) _ _) ⟩
      (own V + ownE R₁) + ownE R₂      ≡⟨ cong (_+ ownE R₂) (+-comm (own V) _) ⟩
      (ownE R₁ + own V) + ownE R₂      ≡⟨ +-assoc (ownE R₁) _ _ ⟩
      ownE R₁ + (own V + ownE R₂)      ∎)

    bindL : ∀ {n k} {Γ : Ctx n} {ρ} {vs : Vec LVal k} {ts} (F : ⊨fields vs ts) (R : ρ ⊨* Γ)
          → Σ[ R′ ∈ (vs Vec.++ ρ) ⊨* bind ts Γ ] ownE R′ ≡ ownF F + ownE R
    bindL [] R = R , refl
    bindL (V ∷ F) R with bindL F R
    ... | R′ , o = bound V R′ , trans (cong (own V +_) o) (sym (+-assoc (own V) _ _))

    δLT : ∀ o a b → Σ[ V ∈ ⊨ δL o a b ∶ opTy o ] own V ≡ 0
    δLT add a b = int , refl
    δLT sub a b = int , refl
    δLT mul a b = int , refl
    δLT eq  a b = bool , refl
    δLT lt  a b = bool , refl

    module _ {body : Bodies} (wt : WellTyped body) where
      open Instrumented body

      ledger  : ∀ {n} {Γ : Ctx n} {ρ e τ v cr cs} → Γ ⊢ e ∶ τ → (R : ρ ⊨* Γ) → ρ ⊢ e ⇓ v ⟨ cr , cs ⟩
              → Σ[ V ∈ ⊨ v ∶ τ ] Led (ownE R) cr cs (own V)
      ledger* : ∀ {n k} {Γ : Ctx n} {ρ} {es : Vec _ k} {ts vs cr cs} → Γ ⊢* es ∶ ts → (R : ρ ⊨* Γ)
              → ρ ⊢ es ⇓* vs ⟨ cr , cs ⟩ → Σ[ F ∈ ⊨fields vs ts ] Led (ownE R) cr cs (ownF F)

      ledger (var l fc) R var with lookupL R l fc
      ... | V , o = V , eqR o nothing-happens
      ledger (glob {f = f} fc refl) R (glob E) with ledger (wt f) [] E
      ... | V , h = V , eqL (free-ownE R fc) h
      ledger (lit fc) R lit = int , eqL (free-ownE R fc) nothing-happens
      ledger (tt fc) R tt = bool , eqL (free-ownE R fc) nothing-happens
      ledger (ff fc) R ff = bool , eqL (free-ownE R fc) nothing-happens
      ledger (op s D₁ D₂) R (op {o} {a = a} {b} E₁ E₂) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D₁ R₁ E₁ | ledger D₂ R₂ E₂ | δLT o a b
      ...   | int , h₁ | int , h₂ | V , z =
        V , eqL o≡ (seqL (frameR (ownE R₂) h₁) (eqR (sym z) h₂))
      ledger (if′ s D D₁ D₂) R (if-t E E₁) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D R₁ E
      ...   | bool , h with ledger D₁ R₂ E₁
      ...     | V , h₁ = V , eqL o≡ (seqL (frameR (ownE R₂) h) h₁)
      ledger (if′ s D D₁ D₂) R (if-f E E₂) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D R₁ E
      ...   | bool , h with ledger D₂ R₂ E₂
      ...     | V , h₂ = V , eqL o≡ (seqL (frameR (ownE R₂) h) h₂)
      ledger (lam fc D) R lam = clo⇒ R fc D , eqL (free-ownE R fc) nothing-happens
      ledger (llam D) R (llam {j = j}) = clo⊸ R D , create j
      ledger (app s D₁ D₂) R (app E₁ E₂ E) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D₁ R₁ E₁
      ...   | clo⇒ R′ fc B , h₁ with ledger D₂ R₂ E₂
      ...     | V₂ , h₂ with ledger B (bound V₂ R′) E
      ...       | V , h =
        V , eqL o≡ (seqL (frameR (ownE R₂) h₁)
                   (seqL h₂ (seqL (eqR (sym (trans (cong (own V₂ +_) (free-ownE R′ fc)) (+-identityʳ _)))
                                       nothing-happens) h)))
      ledger (lapp s D₁ D₂) R (app E₁ E₂ E) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D₁ R₁ E₁
      ...   | clo⊸ {j = j} R′ B , h₁ with ledger D₂ R₂ E₂
      ...     | V₂ , h₂ with ledger B (bound V₂ R′) E
      ...       | V , h =
        V , eqL o≡ (seqL (frameR (ownE R₂) h₁)
                   (seqL (frameL (# (j ∷ []) + ownE R′) h₂)
                   (seqL (eqL (+-assoc (# (j ∷ [])) (ownE R′) (own V₂)) (eqR (+-comm (ownE R′) (own V₂)) (consume (just j))))
                   h)))
      ledger (let′ s D₁ D₂) R (let′ E₁ E₂) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D₁ R₁ E₁
      ...   | V₁ , h₁ with ledger D₂ (bound V₁ R₂) E₂
      ...     | V , h₂ = V , eqL o≡ (seqL (frameR (ownE R₂) h₁) h₂)
      ledger (con Ds) R (con-free lf Es) with ledger* Ds R Es
      ... | F , h = con-free lf F , h
      ledger (con Ds) R (con-lin {j = j} l≡ Es) with ledger* Ds R Es
      ... | F , h = con-lin l≡ F , seqL (create j) (frameL (# (j ∷ [])) h)
      ledger (case s D A dflt) R (case {c = c} E p≡ Eb) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D R₁ E
      ...   | con-free lf F , h₀ with bindL F R₂
      ...     | R′ , ob with ledger (altBranch (subst (Alt _ _ _ _ c) p≡ (A c))) R′ Eb
      ...       | V , h = V , eqL o≡ (seqL (frameR (ownE R₂) h₀) (seqL (eqR (sym ob) nothing-happens) h))
      ledger (case s D A dflt) R (case {c = c} E p≡ Eb) | R₁ , R₂ , o≡ | con-lin {j = j} l≡ F , h₀ with bindL F R₂
      ...     | R′ , ob with ledger (altBranch (subst (Alt _ _ _ _ c) p≡ (A c))) R′ Eb
      ...       | V , h = V , eqL o≡ (seqL (frameR (ownE R₂) h₀)
                            (seqL (eqL (+-assoc (# (j ∷ [])) (ownF F) (ownE R₂)) (eqR (sym ob) (consume (just j)))) h))
      ledger (case s D A dflt) R (case₀ {c = c} E p≡ q≡ E₀) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D R₁ E
      ...   | con-free lf F , h₀ with ledger (defaultTm (subst (Default _ _ _ _) q≡ dflt)) R₂ E₀
      ...     | V , h = V , eqL o≡ (seqL (frameR (ownE R₂) h₀)
                          (seqL (eqR (cong (_+ ownE R₂) (free-ownF F (altFree (subst (Alt _ _ _ _ c) p≡ (A c))))) nothing-happens) h))
      ledger (case s D A dflt) R (case₀ {c = c} E p≡ q≡ E₀) | R₁ , R₂ , o≡ | con-lin {j = j} l≡ F , h₀
        with ledger (defaultTm (subst (Default _ _ _ _) q≡ dflt)) R₂ E₀
      ...     | V , h = V , eqL o≡ (seqL (frameR (ownE R₂) h₀)
                          (seqL (eqL (+-assoc (# (j ∷ [])) (ownF F) (ownE R₂))
                                  (eqR (cong (_+ ownE R₂) (free-ownF F (altFree (subst (Alt _ _ _ _ c) p≡ (A c))))) (consume (just j)))) h))
      ledger (box′ D) R (box′ E) with ledger D R E
      ... | V , h = box V , h
      ledger (unbox D) R (unbox E) with ledger D R E
      ... | box V , h = V , h

      ledger* ([] fc) R [] = [] , eqL (free-ownE R fc) nothing-happens
      ledger* (arg s D Ds) R (arg E Es) with splitL s R
      ... | R₁ , R₂ , o≡ with ledger D R₁ E
      ...   | V , h₁ with ledger* Ds R₂ Es
      ...     | F , h₂ = V ∷ F , eqL o≡ (seqL (frameR (ownE R₂) h₁) (frameL (own V) h₂))

-- Theorem 2 for a program: main, closed and of a free type, consumes each identity exactly as
-- many times as it creates it. An allocator hands out each identity once, so every linear
-- value made is consumed exactly once: none is copied, none is dropped.
linearity : ∀ {body : Bodies} {main τ v cr cs} → NoHiddenResources → WellTyped body
  → [] ⊢ main ∶ τ → Free τ → Instrumented._⊢_⇓_⟨_,_⟩ body [] main v cr cs
  → ∀ i → Ledger.# i cr ≡ Ledger.# i cs
linearity nhr wt D fr E i with Ledger.ledger i nhr wt D [] E
... | V , Ledger.led h = trans h (trans (cong (_ +_) (Ledger.free-own i nhr V fr)) (+-identityʳ _))
