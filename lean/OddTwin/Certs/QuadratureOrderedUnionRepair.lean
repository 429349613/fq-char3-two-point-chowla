module

public import OddTwin.Certs.QuadratureOrderedUnion
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Pair-specific cutoffs and the safe continuum fallback

The pair-specific cutoff satisfies the geometric deletion criterion,
but the new pair mask is not a nonnegative square. The failure occurs
for the actual two-layer sieve ramp and a three-slot marked type.
The conservative cutoff is safe and its optimal layer height yields
the original two-orientation constant, not the sharpened coefficient.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion

open MeasureTheory Filter
open scoped BigOperators Matrix

/-- The strongest pair-specific cutoff allowed by the stated union-size test. -/
def pairCutoff (d ε h j : ℝ) : ℝ := d - ε - 2 * (h + j)

/-- The pair-specific cutoff satisfies the normalized geometric test. -/
theorem pairCutoff_margin (u ε h j : ℝ) :
    pairCutoff (1 - 2 * u) ε h j + 2 * (u + h + j) = 1 - ε := by
  unfold pairCutoff
  ring

/-- Mask arising from a pair-specific truncation at a fixed minimum mass. -/
noncomputable def pairCutoffMask (d ε m : ℝ) (h : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if pairCutoff d ε (h i) (h j) ≤ m then 1 else 0

/-- Two different heights allow the earlier diagonal to be zero while
the mixed entry and the later diagonal are one. -/
theorem pairCutoffMask_bad_entries (d ε m : ℝ) (h : Fin 2 → ℝ)
    (hh : h 0 < h 1)
    (hm₁ : pairCutoff d ε (h 0) (h 1) ≤ m)
    (hm₂ : m < pairCutoff d ε (h 0) (h 0)) :
    pairCutoffMask d ε m h 0 0 = 0 ∧ pairCutoffMask d ε m h 0 1 = 1 ∧
      pairCutoffMask d ε m h 1 0 = 1 ∧ pairCutoffMask d ε m h 1 1 = 1 := by
  have h₁₀ : pairCutoff d ε (h 1) (h 0) ≤ m := by
    simpa only [pairCutoff, add_comm (h 1) (h 0)] using hm₁
  have h₁₁ : pairCutoff d ε (h 1) (h 1) ≤ m := by
    unfold pairCutoff at hm₁ ⊢
    linarith
  simp only [pairCutoffMask, ite_eq_right (not_le_of_gt hm₂), ite_eq_left hm₁,
    ite_eq_left h₁₀, ite_eq_left h₁₁, and_self]

/-- The quadratic form with the bad mask is exactly `2xy + y²`. -/
theorem pairCutoffMask_bad_quadratic (d ε m : ℝ) (h : Fin 2 → ℝ)
    (hh : h 0 < h 1)
    (hm₁ : pairCutoff d ε (h 0) (h 1) ≤ m)
    (hm₂ : m < pairCutoff d ε (h 0) (h 0)) (x y : ℝ) :
    ![x, y] ⬝ᵥ ((pairCutoffMask d ε m h) *ᵥ ![x, y]) = 2 * x * y + y^2 := by
  obtain ⟨h00, h01, h10, h11⟩ := pairCutoffMask_bad_entries d ε m h hh hm₁ hm₂
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, h00, h01, h10, h11, zero_mul, one_mul, zero_add]
  ring

/-- The geometric repair does not preserve positive semidefiniteness. -/
theorem pairCutoffMask_not_posSemidef (d ε m : ℝ) (h : Fin 2 → ℝ)
    (hh : h 0 < h 1)
    (hm₁ : pairCutoff d ε (h 0) (h 1) ≤ m)
    (hm₂ : m < pairCutoff d ε (h 0) (h 0)) :
    ¬ (pairCutoffMask d ε m h).PosSemidef := by
  intro hp
  have hn := hp.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
  have he : star (![1, -1] : Fin 2 → ℝ) = (![1, -1] : Fin 2 → ℝ) := by ext; simp
  rw [he, pairCutoffMask_bad_quadratic d ε m h hh hm₁ hm₂] at hn
  norm_num at hn

/-- The piecewise-linear sieve ramp `F_i` in Proposition 4.4. -/
noncomputable def sieveRamp (height Δ t : ℝ) : ℝ := min 1 (max 0 (height - t) / Δ)

/-- The signed subset sum `P_i` for three labeled slots of equal mass.
Labels allow distinct factors to have the same degree. -/
noncomputable def threeSlotSieve (height Δ r : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset,
    (-1 : ℝ) ^ S.card * sieveRamp height Δ (r * (S.card : ℝ))

private theorem threeSlotSieve_eq_sum (h Δ r : ℝ) :
    threeSlotSieve h Δ r =
      ∑ j ∈ Finset.range 4, ((Nat.choose 3 j : ℕ) : ℝ) *
        ((-1 : ℝ) ^ j * sieveRamp h Δ (r * (j : ℝ))) := by
  rw [threeSlotSieve, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_powersetCard j (Finset.univ : Finset (Fin 3))
      (fun t : ℕ => (-1 : ℝ) ^ t * sieveRamp h Δ (r * (t : ℝ))))

/-- Grouping the true subset sum by subset cardinality gives the source
ramp values for the two-layer example, with opposite signs. -/
theorem threeSlotSieve_opposite_signs :
    threeSlotSieve (1 / 50) (1 / 50) (1 / 125) = -1 / 5 ∧
      threeSlotSieve (1 / 25) (1 / 50) (1 / 125) = 1 / 5 := by
  norm_num [threeSlotSieve_eq_sum, sieveRamp, Finset.sum_range_succ, Nat.choose, min_def, max_def]

/-- The pair-specific quadratic fails even for the actual sieve ramp,
including the decreasing positive weight choice of the cutoff allocation. -/
theorem pairCutoff_actual_sieve_neg (α β : ℝ) (hβ : 0 < β) (hα : β ≤ α) :
    let p := ![α * threeSlotSieve (1 / 50) (1 / 50) (1 / 125),
      β * threeSlotSieve (1 / 25) (1 / 50) (1 / 125)]
    p ⬝ᵥ ((pairCutoffMask (1 / 5) (1 / 100) (9 / 100) ![1 / 50, 1 / 25]) *ᵥ p) < 0 := by
  obtain ⟨hp, hq⟩ := threeSlotSieve_opposite_signs
  dsimp only
  rw [hp, hq, pairCutoffMask_bad_quadratic]
  · nlinarith only [mul_pos hβ (show 0 < 2 * α - β by linarith)]
  all_goals norm_num [pairCutoff]

/-- The old conservative cutoff with maximum height H. -/
def safeCutoff (d ε H h : ℝ) : ℝ := d - ε - 2 * H - 2 * h

/-- The conservative cutoff works for an entire pairwise square. -/
theorem safeCutoff_pairwise (u ε H h j : ℝ) (hh : h ≤ H) (hj : j ≤ H) :
    max (safeCutoff (1 - 2 * u) ε H h) (safeCutoff (1 - 2 * u) ε H j) +
      2 * (u + h + j) ≤ 1 - ε :=
  conservative_cross_cutoff_margin u ε H h j hh hj

/-- The real layer mass from the old safe rule. -/
noncomputable def safeLayerMass (d ε H : ℝ) : ℝ :=
  ∫ h in (0 : ℝ)..H, safeCutoff d ε H h

theorem safeLayerMass_eq (d ε H : ℝ) :
    safeLayerMass d ε H = (d - ε) * H - 3 * H^2 := by
  unfold safeLayerMass safeCutoff
  have ha : IntervalIntegrable (fun _ : ℝ => d - ε - 2 * H) volume 0 H :=
    continuous_const.intervalIntegrable _ _
  have hb : IntervalIntegrable (fun h : ℝ => 2 * h) volume 0 H :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ha hb, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- In the conservative family H=d/6 is exactly optimal at ε=0. -/
theorem safeLayerMass_optimal (d H : ℝ) :
    safeLayerMass d 0 H ≤ safeLayerMass d 0 (d / 6) := by
  rw [safeLayerMass_eq, safeLayerMass_eq]
  nlinarith only [sq_nonneg (H - d / 6)]

/-- The safe family gives the source's original two-orientation
coefficient at its optimized height. -/
theorem conservative_prefactor (d : ℝ) :
    2 * (buchstabEnvelopeConstant : ℝ) / safeLayerMass d 0 (d / 6) =
      24 * (buchstabEnvelopeConstant : ℝ) / d^2 := by
  rw [safeLayerMass_eq, show (d - 0) * (d / 6) - 3 * (d / 6)^2 = d^2 / 12 by ring]
  ring

/-- The exact increase in coefficient if the rest of the density is unchanged. -/
theorem same_density_prefactor_scale (d : ℝ) :
    24 * (buchstabEnvelopeConstant : ℝ) / d^2 = (36 / 25) * (142 / (15 * d^2)) := by
  norm_num [buchstabEnvelopeConstant]
  ring

/-- The continuum mass yielding the proposed sharper coefficient is
larger than any mass from the conservative cutoff family. -/
theorem safeLayerMass_lt_ordered {d : ℝ} (hd : d ≠ 0) (H : ℝ) :
    safeLayerMass d 0 H < continuumLayerMass d 0 := by
  apply (safeLayerMass_optimal d H).trans_lt
  rw [safeLayerMass_eq, continuumLayerMass_eq]
  nlinarith only [sq_pos_of_ne_zero hd]

end OddTwin.Certs.Quadrature.OrderedUnion
