-- Theorem 3 (finite layout, spec/core.md §1.5): with well-formedness rule 2, every value of a
-- data type D fits in layoutSize D words, which depends on D only.
open import Keel.Syntax

module Keel.Layout (Σ : Sig) where

open Sig Σ

open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _≤_; _<_; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; +-mono-≤; m≤m⊔n; m≤n⊔m)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Vec.Membership.Propositional using (_∈_)
open import Data.Vec.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Keel.Typing Σ
open import Keel.Semantics Σ
open import Keel.Theorems Σ

-- Rule 2 (finite size): data types can be ranked so that a data type held unboxed in a field
-- ranks below the one holding it. With finitely many declarations this is the same as having
-- no cycle of unboxed fields; a Box field is a pointer and breaks a cycle.
record FiniteSize : Set where
  field
    rank  : Data → ℕ
    below : ∀ d c {d′} → dat d′ ∈ fields d c → rank d′ < rank d

-- Words a value takes unboxed: an integer, a boolean, a closure (a pointer) and a Box (a
-- pointer) take one; a constructor takes its fields.
vsize  : ∀ {v τ} → ⊨ v ∶ τ → ℕ
vsizes : ∀ {k} {vs : Vec Val k} {ts} → ⊨fields vs ts → ℕ
vsize (con F) = vsizes F
vsize _ = 1
vsizes [] = 0
vsizes (V ∷ F) = vsize V + vsizes F

maxFin : ∀ {m} → (Fin m → ℕ) → ℕ
maxFin {zero}  f = 0
maxFin {suc m} f = f zero ⊔ maxFin (λ c → f (suc c))

≤maxFin : ∀ {m} (f : Fin m → ℕ) c → f c ≤ maxFin f
≤maxFin f zero = m≤m⊔n _ _
≤maxFin f (suc c) = ≤-trans (≤maxFin (λ c → f (suc c)) c) (m≤n⊔m _ _)

-- The layout of a data type: its largest constructor's fields, each Box one pointer. n bounds
-- the nesting of unboxed data types.
tsize  : ℕ → Ty′ → ℕ
tsizes : ∀ {k} → ℕ → Vec Ty′ k → ℕ
layout : ℕ → Data → ℕ
tsize n (dat d) = layout n d
tsize n _ = 1
tsizes n [] = 0
tsizes n (τ ∷ ts) = tsize n τ + tsizes n ts
layout zero    d = 0
layout (suc n) d = maxFin λ c → tsizes n (fields d c)

module _ (fs : FiniteSize) where
  open FiniteSize fs

  layoutSize : Data → ℕ
  layoutSize d = layout (suc (rank d)) d

  fits   : ∀ {n v τ} (V : ⊨ v ∶ τ) → (∀ {d} → τ ≡ dat d → rank d < n) → vsize V ≤ tsize n τ
  fitss : ∀ {n k} {vs : Vec Val k} {ts} (F : ⊨fields vs ts) → (∀ {d} → dat d ∈ ts → rank d < n)
         → vsizes F ≤ tsizes n ts

  fits int _ = ≤-refl
  fits bool _ = ≤-refl
  fits (clo⇒ _ _ _) _ = ≤-refl
  fits (clo⊸ _ _) _ = ≤-refl
  fits (box _) _ = ≤-refl
  fits {zero} (con F) r with r refl
  ... | ()
  fits {suc n} (con {d} {c} F) r =
    ≤-trans (fitss F (λ m → ≤-trans (below d c m) (≤-pred (r refl))))
            (≤maxFin (λ c → tsizes n (fields d c)) c)

  fitss [] _ = z≤n
  fitss (V ∷ F) h = +-mono-≤ (fits V λ { refl → h (here refl) }) (fitss F λ m → h (there m))

  finite-layout : ∀ {v d} (V : ⊨ v ∶ dat d) → vsize V ≤ layoutSize d
  finite-layout V = fits V λ { refl → ≤-refl }
