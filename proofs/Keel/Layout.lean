import Keel.Theorems

/-! Theorem 3 (finite layout, spec/core.md §1.5): with well-formedness rule 2, every value of a
data type D fits in `layoutSize D` words, which depends on D only. -/

namespace Keel

variable {S : Sig}

/-- Rule 2 (finite size): data types can be ranked so that a data type held unboxed in a field
ranks below the one holding it. With finitely many declarations this is the same as having no
cycle of unboxed fields; a Box field is a pointer and breaks a cycle. -/
structure FiniteSize (S : Sig) where
  rank  : S.Data → Nat
  below : ∀ d c {d'}, Mem (Ty.dat d') (S.fields d c) → rank d' < rank d

/-! Words a value takes unboxed: an integer, a boolean, a closure (a pointer) and a Box (a
pointer) take one; a constructor takes its fields. -/

mutual
def vsize : VTy (S := S) v τ → Nat
  | .con F => vsizes F
  | .int | .bool | .cloF _ _ _ | .cloL _ _ | .box _ => 1
def vsizes : FTy (S := S) vs ts → Nat
  | .nil => 0
  | .cons V F => vsize V + vsizes F
end

def maxIdx : {m : Nat} → (Idx m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f .zero) (maxIdx fun c => f (.succ c))

theorem le_maxIdx : ∀ {m} (f : Idx m → Nat) c, f c ≤ maxIdx f
  | _ + 1, _, .zero => Nat.le_max_left _ _
  | _ + 1, f, .succ c => Nat.le_trans (le_maxIdx (fun c => f (.succ c)) c) (Nat.le_max_right _ _)

/-! The layout of a data type: its largest constructor's fields, each Box one pointer. `n` bounds
the nesting of unboxed data types. -/

def tsizeWith (L : S.Data → Nat) : Ty S.Data → Nat
  | .dat d => L d
  | _ => 1

def tsizesWith (L : S.Data → Nat) : Vec (Ty S.Data) k → Nat
  | .nil => 0
  | τ ∷ ts => tsizeWith L τ + tsizesWith L ts

def layout : Nat → S.Data → Nat
  | 0, _ => 0
  | n + 1, d => maxIdx fun c => tsizesWith (layout n) (S.fields d c)

def tsize (n : Nat) : Ty S.Data → Nat := tsizeWith (layout n)
def tsizes (n : Nat) : Vec (Ty S.Data) k → Nat := tsizesWith (layout n)

section
variable (fs : FiniteSize S)

def layoutSize (d : S.Data) : Nat := layout (fs.rank d + 1) d

mutual
theorem fits {n : Nat} (V : VTy v τ) (r : ∀ {d}, τ = .dat d → fs.rank d < n)
    : vsize V ≤ tsize n τ :=
  match n, V with
  | _, .int | _, .bool | _, .cloF _ _ _ | _, .cloL _ _ | _, .box _ => Nat.le_refl _
  | 0, .con _ => absurd (r rfl) (Nat.not_lt_zero _)
  | n + 1, .con (d := d) (c := c) F =>
    Nat.le_trans
      (fitss F fun m => Nat.lt_of_lt_of_le (fs.below d c m) (Nat.le_of_lt_succ (r rfl)))
      (le_maxIdx (fun c => tsizesWith (layout n) (S.fields d c)) c)

theorem fitss {n : Nat} (F : FTy vs ts) (r : ∀ {d}, Mem (Ty.dat d) ts → fs.rank d < n)
    : vsizes F ≤ tsizes n ts :=
  match F with
  | .nil => Nat.zero_le _
  | .cons V F =>
    Nat.add_le_add (fits V fun h => r (h ▸ .here)) (fitss F fun m => r (.there m))
end

theorem finiteLayout (V : VTy v (.dat d)) : vsize V ≤ layoutSize fs d :=
  fits fs (n := fs.rank d + 1) V fun h => by cases h; exact Nat.lt_succ_self _

end

end Keel
