module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Elementary assembly of the factor 2 in Sawin, Acta Math. 233 (2024), Thm. 7.2
(Thm. 1.7 in the introduction). This module intentionally does not supply the
two compact-support Betti estimates in Proposition 7.1 or the trace identity.
-/

@[expose] public section

open scoped BigOperators

namespace OddTwin.SawinProgressionAssembly

variable {α β ι : Type*}

/-- A uniform bound relative to any fixed center yields a bound relative to
the mean. In the geometrically constant case take the actual center and B = 0. -/
theorem norm_sub_average_le_twice [Fintype β] [Nonempty β]
    (z : β → ℂ) (c : ℂ) (B : ℝ) (hz : ∀ b, ‖z b - c‖ ≤ B) (a : β) :
    ‖z a - (∑ b, z b) / (Fintype.card β : ℂ)‖ ≤ 2 * B := by
  classical
  let d := Fintype.card β
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (∑ b, (z b - c)) / (d : ℂ) = (∑ b, z b) / (d : ℂ) - c := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ((∑ b, z b) - (d : ℂ) * c) / (d : ℂ) = _
    field_simp
  have hb : ‖(∑ b, (z b - c)) / (d : ℂ)‖ ≤ B := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd]
    calc
      _ ≤ ∑ b, ‖z b - c‖ := norm_sum_le _ _
      _ ≤ ∑ _b : β, B := Finset.sum_le_sum (fun i _ => hz i)
      _ = B * d := by simp [d, nsmul_eq_mul, mul_comm]
  change ‖z a - (∑ b, z b) / (d : ℂ)‖ ≤ 2 * B
  calc
    _ = ‖(z a - c) - ((∑ b, (z b - c)) / (d : ℂ))‖ := by rw [hs]; ring_nf
    _ ≤ ‖z a - c‖ + ‖(∑ b, (z b - c)) / (d : ℂ)‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hz a) hb
    _ = 2 * B := by ring

/-- Applied to the residue map on the coprime monic polynomials, this is the
conversion from the per-residue bound to the comparison over all unit classes. -/
theorem fiber_exponential_discrepancy [Fintype β] [Nonempty β] [DecidableEq β]
    (s : Finset α) (residue : α → β) (f : α → ℂ) (c : ℂ)
    {q : ℝ} (hq : 0 < q) (n m : ℕ) (C₁ C₂ : ℝ)
    (hraw : ∀ b,
      ‖(∑ x ∈ s with residue x = b, f x) - c‖ ≤
        C₁ * q ^ (((n : ℝ) - m) / 2) + C₂ * q ^ (((n : ℝ) + 1 - m) / 2))
    (a : β) :
    ‖(∑ x ∈ s with residue x = a, f x) -
      (∑ x ∈ s, f x) / (Fintype.card β : ℂ)‖ ≤
      2 * (C₁ + C₂ * Real.sqrt q) * q ^ (((n : ℝ) - m) / 2) := by
  have h := norm_sub_average_le_twice
    (fun b => ∑ x ∈ s with residue x = b, f x) c _ hraw a
  rw [Finset.sum_fiberwise] at h
  have he : (n + 1 - (m : ℝ)) / 2 = ((n : ℝ) - m) / 2 + 1 / 2 := by ring
  rw [he, Real.rpow_add hq, ← Real.sqrt_eq_rpow] at h
  convert h using 1; ring

/-- The finite linear-combination step used for virtual characters in Cor. 7.3. -/
theorem norm_weighted_discrepancy_le (s : Finset ι)
    (coeff atResidue avg : ι → ℂ) (B : ι → ℝ)
    (h : ∀ i ∈ s, ‖atResidue i - avg i‖ ≤ B i) :
    ‖(∑ i ∈ s, coeff i * atResidue i) - (∑ i ∈ s, coeff i * avg i)‖
      ≤ ∑ i ∈ s, ‖coeff i‖ * B i := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖coeff i * atResidue i - coeff i * avg i‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)

#print axioms norm_sub_average_le_twice
#print axioms fiber_exponential_discrepancy
#print axioms norm_weighted_discrepancy_le

end OddTwin.SawinProgressionAssembly
