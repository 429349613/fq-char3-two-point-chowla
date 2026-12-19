module

public import OddTwin.Track3.KloostermanCRT

/-! Finite Fourier recentering on a chosen unit domain; no unproved link to D₃. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanCRT
noncomputable section

variable {S : Type*} [Fintype S]

def finiteUnitMean (f : S → ℂ) : ℂ :=
  (∑ x : S, f x) / (Fintype.card S : ℂ)

def finiteUnitCentered (f : S → ℂ) (x : S) : ℂ := f x - finiteUnitMean f

theorem finiteUnitCentered_sum_zero [Nonempty S] (f : S → ℂ) :
    (∑ x : S, finiteUnitCentered f x) = 0 := by
  have h : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [finiteUnitCentered, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  unfold finiteUnitMean
  field_simp
  ring

theorem finiteUnit_transform_add_mean (e f : S → ℂ) :
    (∑ x : S, e x * f x) =
      (∑ x : S, e x * finiteUnitCentered f x) + finiteUnitMean f * (∑ x : S, e x) := by
  unfold finiteUnitCentered
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, mul_comm (∑ x : S, e x), sub_add_cancel]

theorem finiteUnit_threeFactor_corrections (x y z a b c : ℂ) :
    (x+a)*(y+b)*(z+c) =
      x*y*z + a*y*z + x*b*z + x*y*c + a*b*z + a*y*c + x*b*c + a*b*c := by
  ring

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Removing the zero residue transfers a full-residue centered sum to an exact
unit-domain constant correction. -/
theorem unitDomain_sum_of_full_centered (f : F → ℂ) (hf : (∑ x : F, f x) = 0) :
    (∑ x ∈ Finset.univ.erase (0:F), f x) = -f 0 := by
  have h := Finset.sum_erase_add (a := (0:F)) (s := (Finset.univ : Finset F))
    f (Finset.mem_univ (0:F))
  rw [hf] at h
  linear_combination h

end
end
#print axioms finiteUnitCentered_sum_zero
#print axioms finiteUnit_transform_add_mean
#print axioms finiteUnit_threeFactor_corrections
#print axioms unitDomain_sum_of_full_centered
end OddTwin.KloostermanCRT
