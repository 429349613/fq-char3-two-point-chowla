module

public import OddTwin.Track3.KloostermanCRT

/-! Quantified finite summation terminal for a global CRT budget. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanCRT
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Counted global spectral budget with exact non-uniform row masses. -/
theorem crtSpectral_sum_le (A H : I → J → ℂ) (B : I → ℝ)
    (h : ∀ i j, ‖H i j‖ ≤ B i) :
    ‖∑ i : I, ∑ j : J, A i j * H i j‖ ≤
      ∑ i : I, B i * (∑ j : J, ‖A i j‖) := by
  calc
    _ ≤ ∑ i : I, ‖∑ j : J, A i j * H i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : I, B i * (∑ j : J, ‖A i j‖) := by
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, mul_comm (B i)]
      exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)

/-- Non-uniform local ledger versus actual chart count and per-chart mass. -/
theorem crtSpectral_counted_le (A H : I → J → ℂ) (B : I → ℝ) (L M : ℝ)
    (h : ∀ i j, ‖H i j‖ ≤ B i)
    (hB : ∀ i, B i ≤ L) (hM : ∀ i, (∑ j : J, ‖A i j‖) ≤ M)
    (hL : 0 ≤ L) :
    ‖∑ i : I, ∑ j : J, A i j * H i j‖ ≤
      (Fintype.card I : ℝ) * (L*M) := by
  calc
    _ ≤ ∑ i : I, B i * (∑ j : J, ‖A i j‖) := crtSpectral_sum_le A H B h
    _ ≤ ∑ _i : I, L*M := by
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_right (hB i)
        (sum_nonneg fun j _ => norm_nonneg (A i j))).trans
        (mul_le_mul_of_nonneg_left (hM i) hL)
    _ = _ := by simp [nsmul_eq_mul]

/-- The two exponents have explicit linear margins in the narrow chart bridge. -/
theorem crtBridge_margin (u v z d : ℝ)
    (hD : d ≤ z - (u+v)/3) (hZ : z ≤ (1-v)/2) :
    3*(1-v)+z-2+2*d ≤ -5*(5*u+23*v-12)/24-3*(v-u)/8 ∧
    2*(1-v)-1-z/2+d ≤ -5*(5*u+23*v-12)/48-3*(v-u)/16 := by
  constructor <;> linarith only [hD, hZ]

end
#print axioms crtSpectral_sum_le
#print axioms crtSpectral_counted_le
#print axioms crtBridge_margin
end OddTwin.KloostermanCRT
