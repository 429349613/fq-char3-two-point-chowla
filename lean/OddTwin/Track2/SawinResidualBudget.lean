module

public import OddTwin.Core.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial Filter
open scoped BigOperators ENNReal

namespace OddTwin.SawinResidualBudget

/-- Degree shifts caused by dividing out short sieve factors and adding a small
modulus. This gives coordinate control before using an entropy margin on a
thickened region. The real formulation also allows upper bounds to be cast
from natural degrees. -/
theorem coordinate_perturbation {n m d n' m' d' τ : ℝ}
    (hn : 0 < n) (hn' : n / 2 ≤ n') (hτ : 0 ≤ τ)
    (hd : |d| ≤ n) (hm : |m| ≤ n)
    (hnshift : |n' - n| ≤ τ * n)
    (hmshift : |m' - m| ≤ τ * n)
    (hdshift : |d' - d| ≤ τ * n) :
    |d' / n' - d / n| ≤ 4 * τ ∧
    |(1 - m' / n') - (1 - m / n)| ≤ 4 * τ := by
  have hn'pos : 0 < n' := by linarith
  have hs : 0 < n' * n := mul_pos hn'pos hn
  have haux (x x' : ℝ) (hx : |x| ≤ n) (hxs : |x' - x| ≤ τ * n) :
      |x' / n' - x / n| ≤ 4 * τ := by
    have he : x' / n' - x / n = ((x' - x) * n - x * (n' - n)) / (n' * n) := by
      field_simp; ring
    rw [he, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc
      _ ≤ |(x' - x) * n| + |x * (n' - n)| := abs_sub _ _
      _ ≤ (τ * n) * n + n * (τ * n) := by
        simp only [abs_mul, abs_of_pos hn]
        exact add_le_add (mul_le_mul_of_nonneg_right hxs hn.le)
          (mul_le_mul hx hnshift (abs_nonneg _) hn.le)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hn' (show 0 ≤ 4 * τ * n by positivity)
        nlinarith
  refine ⟨haux d d' hd hdshift, ?_⟩
  have he : (1 - m' / n') - (1 - m / n) = -(m' / n' - m / n) := by ring
  rw [he, abs_neg]
  exact haux m m' hm hmshift

/-- A pointwise exponential saving survives the summation over subexponentially
many short sieve/deconvolution tuples, with the loss sigma made explicit. -/
theorem sum_norm_le_exponential {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (z : ι → E) {q σ δ D K : ℝ} (hq : 0 < q)
    (hD : 0 ≤ D) (a b n : ℕ)
    (hcard : (s.card : ℝ) ≤ K * ((n : ℝ) + 1) ^ b * q ^ (σ * (n : ℝ)))
    (hz : ∀ i ∈ s, ‖z i‖ ≤ D * ((n : ℝ) + 1) ^ a * q ^ (-δ * (n : ℝ))) :
    ‖∑ i ∈ s, z i‖ ≤
      (K * D) * ((n : ℝ) + 1) ^ (a + b) * q ^ (-(δ - σ) * (n : ℝ)) := by
  let P := ((n : ℝ) + 1)
  let T := D * P ^ a * q ^ (-δ * (n : ℝ))
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hD (by dsimp [P]; positivity))
    (Real.rpow_nonneg hq.le _)
  calc
    _ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, T := Finset.sum_le_sum hz
    _ = (s.card : ℝ) * T := by simp [nsmul_eq_mul]
    _ ≤ (K * P ^ b * q ^ (σ * (n : ℝ))) * T := mul_le_mul_of_nonneg_right hcard hT
    _ = _ := by
      change (K * P ^ b * q ^ (σ * (n : ℝ))) * (D * P ^ a * q ^ (-δ * (n : ℝ))) =
        (K * D) * P ^ (a + b) * q ^ (-(δ - σ) * (n : ℝ))
      rw [pow_add, show -(δ - σ) * (n : ℝ) = σ * (n : ℝ) + -δ * (n : ℝ) by ring,
        Real.rpow_add hq]
      ring

/-- The large-odd corner (11/32, 3/8) immediately leaves the exact residual
region when a positive degree-one sieve factor is appended to the modulus.
A statement starting there needs a thickening, not invariance of the exact R. -/
theorem lower_edge_crossed (L : ℕ) (hL : 0 < L) :
    (1 : ℝ) - (20 * (L : ℝ)) / (32 * (L : ℝ)) = 3 / 8 ∧
    1 - (20 * (L : ℝ) + 1) / (32 * (L : ℝ)) < 3 / 8 := by
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hd : (0 : ℝ) < 32 * (L : ℝ) := by positivity
  constructor
  · field_simp; ring
  · have hinc : (20 * (L : ℝ)) / (32 * (L : ℝ)) <
        (20 * (L : ℝ) + 1) / (32 * (L : ℝ)) :=
      (div_lt_div_iff_of_pos_right hd).mpr (by linarith)
    have he : (1 : ℝ) - (20 * (L : ℝ)) / (32 * (L : ℝ)) = 3 / 8 := by
      field_simp; ring
    linarith

variable (F : Type*) [Field F] [Fintype F]

/-- Abstract final step with a thickened-region budget. There is no need to
reindex the post-deconvolution degree cells into the exact residual sum. -/
theorem E_eq_zero_of_eventual_budget
    (H : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ → ℝ, Tendsto B atTop (nhds 0) ∧
      ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ ε + B n) :
    E F = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  have hη' : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
  obtain ⟨B, hB, hb⟩ := H ((η : ℝ) / 2) (by positivity)
  have hsmall : ∀ᶠ n : ℕ in atTop, B n < (η : ℝ) / 2 :=
    hB.eventually (gt_mem_nhds (by positivity))
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hb, hsmall] with n hn hnsmall
  unfold uniformRelativeError
  refine iSup_le fun slope => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
  have hpoint := hn slope h h.property
  linarith

/-- The usual polynomial-times-exponential normalized residual tends to zero. -/
theorem tendsto_poly_exponential {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ)
    (A : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => A * ((n : ℝ) + 1) ^ k * q ^ (-γ * (n : ℝ))) atTop (nhds 0) := by
  let c := γ * Real.log q
  have hc : 0 < c := mul_pos hγ (Real.log_pos hq)
  have hcomp : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hcomp
  have hscale : Tendsto
      (fun n : ℕ => (A * Real.exp c / c ^ k) *
        ((c * ((n : ℝ) + 1)) ^ k * Real.exp (-(c * ((n : ℝ) + 1)))))
      atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using h.const_mul (A * Real.exp c / c ^ k)
  refine hscale.congr fun n => ?_
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have he : c + -(c * ((n : ℝ) + 1)) = Real.log q * (-γ * (n : ℝ)) := by
    dsimp [c]
    ring
  rw [Real.rpow_def_of_pos hq0, ← he, Real.exp_add, mul_pow c ((n : ℝ) + 1) k]
  have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
  rw [div_eq_mul_inv]
  calc
    _ = (A * Real.exp c) * ((c ^ k)⁻¹ * c ^ k) *
        (((n : ℝ) + 1) ^ k * Real.exp (-(c * ((n : ℝ) + 1)))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hck]; ring

/-- Concrete sufficient interface for the downstream closure once the
arithmetic transport provides a uniform budget. Constants may depend on
epsilon and the field but not on slopes, shifts, or the degree. -/
theorem E_eq_zero_of_exponential_budget
    (H : ∀ ε : ℝ, 0 < ε → ∃ (A γ : ℝ) (k : ℕ), 0 < γ ∧
      ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ ε + A * ((n : ℝ) + 1) ^ k *
          (Fintype.card F : ℝ) ^ (-γ * (n : ℝ))) :
    E F = 0 := by
  refine E_eq_zero_of_eventual_budget F fun ε hε => ?_
  obtain ⟨A, γ, k, hγ, h⟩ := H ε hε
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  exact ⟨_, tendsto_poly_exponential hq hγ A k, h⟩

#print axioms coordinate_perturbation
#print axioms sum_norm_le_exponential
#print axioms lower_edge_crossed
#print axioms E_eq_zero_of_eventual_budget
#print axioms tendsto_poly_exponential
#print axioms E_eq_zero_of_exponential_budget

end OddTwin.SawinResidualBudget
