module

public import OddTwin.Core.TwoCopyCollisionCount

import Mathlib.Tactic

/-!
# Common invariant shift rigidity

Two distinct monic separable smoothing multipliers cannot be combined by
a single nonzero translation which preserves both moving Wronskians.
This is a finite obstruction to combining independently chosen primes.
-/

open Polynomial
open OddTwin.TwoCopyCollisionCount (movingWronskian movingWronskian_eq cofactorDifferential
  cofactorDifferential_add kernel_iff_dvd_derivative)

namespace OddTwin.CommonSmoothingShift

@[expose] public section

variable {F : Type*} [Field F]

theorem moving_shift_invariant_iff {D G C x u : F[X]} (hG : G ≠ 0) :
    movingWronskian D G C (x + u) = movingWronskian D G C x ↔
      cofactorDifferential D u = 0 := by
  simp only [movingWronskian_eq, cofactorDifferential_add]
  constructor
  · intro h
    have hu : G ^ 2 * cofactorDifferential D u = 0 := by linear_combination h
    exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hG)
  · intro h
    rw [h, add_zero]

/-- Even among general monic separable multipliers, a common nonzero
invariant shift forces the two multipliers to be the same. -/
theorem common_invariant_shift_forces_same_multiplier
    {D₁ D₂ G₁ G₂ C₁ C₂ x y u : F[X]}
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) (hs₁ : D₁.Separable) (hs₂ : D₂.Separable)
    (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0) (hu : u ≠ 0)
    (h₁ : movingWronskian D₁ G₁ C₁ (x + u) = movingWronskian D₁ G₁ C₁ x)
    (h₂ : movingWronskian D₂ G₂ C₂ (y + u) = movingWronskian D₂ G₂ C₂ y) :
    D₁ = D₂ := by
  have hk₁ := (moving_shift_invariant_iff hG₁).mp h₁
  have hk₂ := (moving_shift_invariant_iff hG₂).mp h₂
  have hp : u * cofactorDifferential D₁ D₂ = 0 := by
    unfold cofactorDifferential at hk₁ hk₂ ⊢
    linear_combination D₂ * hk₁ - D₁ * hk₂
  have h₁₂ := (mul_eq_zero.mp hp).resolve_left hu
  have h₂₁ : cofactorDifferential D₂ D₁ = 0 := by
    unfold cofactorDifferential at h₁₂ ⊢
    linear_combination -h₁₂
  obtain ⟨v, hv, _⟩ := (kernel_iff_dvd_derivative D₁ D₂ hs₁).mp h₁₂
  obtain ⟨w, hw, _⟩ := (kernel_iff_dvd_derivative D₂ D₁ hs₂).mp h₂₁
  exact eq_of_monic_of_associated hD₁ hD₂ (associated_of_dvd_dvd ⟨v, hv⟩ ⟨w, hw⟩)

theorem distinct_multipliers_common_invariant_shift_zero {D₁ D₂ G₁ G₂ C₁ C₂ x y u : F[X]}
    (hNe : D₁ ≠ D₂) (hD₁ : D₁.Monic) (hD₂ : D₂.Monic)
    (hs₁ : D₁.Separable) (hs₂ : D₂.Separable)
    (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0)
    (h₁ : movingWronskian D₁ G₁ C₁ (x + u) = movingWronskian D₁ G₁ C₁ x)
    (h₂ : movingWronskian D₂ G₂ C₂ (y + u) = movingWronskian D₂ G₂ C₂ y) :
    u = 0 := by
  by_contra hu
  exact hNe (common_invariant_shift_forces_same_multiplier hD₁ hD₂ hs₁ hs₂ hG₁ hG₂ hu h₁ h₂)

end
end OddTwin.CommonSmoothingShift
