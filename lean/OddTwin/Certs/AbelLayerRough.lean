module

public import OddTwin.Certs.AbelLayerModel
import Mathlib.Tactic

/-! Positive-degree density from the rough comparison-model recurrence.
The recurrence, not any prime-pair asymptotic, is the analytic input. -/

@[expose] public section

namespace OddTwin.Certs.ModelLayers

open scoped BigOperators
noncomputable section

/-- The elementary coefficient recurrence of the rough-list exponential. -/
structure RoughModelRecurrence (y : ℕ) (p : ℕ → ℝ) : Prop where
  initial : p 0 = 1
  recurrence : ∀ t : ℕ, 0 < t →
    (t : ℝ) * p t = ∑ j ∈ Finset.range (t - y), p j

/-- All coefficients are nonnegative, and the atom p₀ is the sole
exception to the uniform upper density 1/(y+1). -/
theorem rough_model_coeff_bounds (y : ℕ) (p : ℕ → ℝ) (hp : RoughModelRecurrence y p) :
    ∀ t : ℕ, 0 ≤ p t ∧ (t ≠ 0 → p t ≤ 1 / ((y : ℝ) + 1)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t = 0
    · subst t
      simp [hp.initial]
    · have htN : 0 < t := Nat.pos_of_ne_zero ht
      have htR : 0 < (t : ℝ) := by exact_mod_cast htN
      have hRec := hp.recurrence t htN
      have hPos : 0 ≤ (t : ℝ) * p t := by
        rw [hRec]
        exact Finset.sum_nonneg (fun j hj =>
          (ih j ((Finset.mem_range.1 hj).trans_le (Nat.sub_le _ _))).1)
      refine ⟨nonneg_of_mul_nonneg_right hPos htR, fun _ => ?_⟩
      by_cases hty : t ≤ y
      · have hZ : (t : ℝ) * p t = 0 := by
          simpa only [Nat.sub_eq_zero_of_le hty, Finset.range_zero, Finset.sum_empty] using hRec
        rw [(mul_eq_zero.1 hZ).resolve_left htR.ne']
        positivity
      · let m := t - y - 1
        have hm : t - y = m + 1 := by dsimp [m]; omega
        rw [hm, Finset.sum_range_succ', hp.initial] at hRec
        have hd : 0 < (y : ℝ) + 1 := by positivity
        have hcast : (m : ℝ) + (y : ℝ) + 1 = t := by
          exact_mod_cast (show m + y + 1 = t by dsimp [m]; omega)
        have hSum : (∑ j ∈ Finset.range m, p (j + 1)) ≤ (m : ℝ) * (1 / ((y : ℝ) + 1)) := by
          calc
            _ ≤ ∑ _j ∈ Finset.range m, (1 / ((y : ℝ) + 1)) := by
              apply Finset.sum_le_sum
              intro j hj
              have hJ := Finset.mem_range.1 hj
              exact (ih (j+1) (by omega)).2 (by omega)
            _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hB : (t : ℝ) * p t ≤ (t : ℝ) / ((y : ℝ) + 1) := by
          rw [hRec]
          calc
            _ ≤ (m : ℝ) * (1 / ((y : ℝ) + 1)) + 1 := add_le_add hSum le_rfl
            _ = ((m : ℝ) + (y : ℝ) + 1) / ((y : ℝ) + 1) := by field_simp [hd.ne']; ring
            _ = _ := by rw [hcast]
        apply (mul_le_mul_iff_right₀ htR).1
        simpa only [mul_one_div] using hB

/-- Normalized model bound specialized to the rough-list upper density.
A masked mixed term may have either sign; the comparison-model error
is bounded in absolute value, without a square-positivity assertion. -/
theorem normalized_rough_model_off_diagonal (times vs : Finset ℕ) (k r y : ℕ)
    (C p : ℕ → ℝ) (n Δ Q M : ℝ) (w : ℕ → ℕ → ℕ → ℝ)
    (hn : 0 < n) (hΔ : 0 < Δ) (hQ : 0 < Q) (hr : 0 < r)
    (hrδ : (r : ℝ) < n * Δ) (hM : 0 ≤ M) (hp : RoughModelRecurrence y p)
    (hC : ∀ v ∈ vs, 0 ≤ C v) (hMass : (∑ v ∈ vs, C v) ≤ Q)
    (hMoment : firstMoment vs C ≤ (y : ℝ) * Q)
    (hw : ∀ t ∈ times, ∀ i < k, ∀ j < k, i ≠ j → |w t i j| ≤ M) :
    n / Q * |∑ t ∈ times, p t * modelMixedWeighted k vs C (n * Δ) w t| ≤
      M * (Q / (n * Δ^2)) *
        ((1 / ((y : ℝ) + 1)) * (((k - 1) * r : ℕ) : ℝ) +
          (2 * (y : ℝ) / (r : ℝ)) * (1 + (1 / ((y : ℝ) + 1)) * (times.card : ℝ))) :=
  normalized_mixed_model_bound times vs k r C p n Δ Q (y : ℝ) (1 / ((y : ℝ) + 1)) 1 M w
    hn hΔ hQ (Nat.cast_nonneg _) hr hrδ (by positivity) zero_le_one hp.initial.le hM
    hC hMass hMoment (fun t _ => (rough_model_coeff_bounds y p hp t).1)
    (fun t _ ht => (rough_model_coeff_bounds y p hp t).2 ht) hw

/-- Beyond the last layer's right endpoint there is no convolution
term, so the finite time range need only extend to the endpoint. -/
theorem smoothed_layer_zero_after_last (vs : Finset ℕ) (C : ℕ → ℝ)
    (k i t : ℕ) (δ : ℝ) (hδ : 0 < δ) (hi : i < k) (ht : (k : ℝ) * δ ≤ (t : ℝ)) :
    smooth vs C (rampDiff δ) i t = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  have h₁ : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show i + 1 ≤ k by omega)
  have h₂ : (t : ℝ) ≤ ((t + v : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right t v)
  have hu := (mul_le_mul_of_nonneg_right h₁ hδ.le).trans (ht.trans h₂)
  have hz : rampDiff δ i (t + v) = 0 := by
    by_contra hn
    exact (not_lt_of_ge hu) (ramp_diff_support δ hδ i (t+v) hn).1
  rw [hz, mul_zero]

/-- Uniform small-parameter scaling of the finite rough-model estimate.
This does not assume any asymptotic statement about the empirical measure. -/
theorem rough_budget_le_small_parameter (k r y T : ℕ) (n Δ Q K η H : ℝ)
    (hn : 0 < n) (hΔ : 0 < Δ) (hr : 0 < r) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hQ : Q ≤ K * ((y : ℝ) + 1)) (hRn : (r : ℝ) ≤ η * n)
    (hyR : (y : ℝ) ≤ η * (r : ℝ)) (hyN : (y : ℝ) + 1 ≤ n)
    (hTN : (T : ℝ) ≤ H * n) :
    Q / (n * Δ^2) *
        ((1 / ((y : ℝ) + 1)) * (((k - 1) * r : ℕ) : ℝ) +
          (2 * (y : ℝ) / (r : ℝ)) * (1 + (1 / ((y : ℝ) + 1)) * (T : ℝ)))
      ≤ (K / Δ^2) * η * (((k - 1 : ℕ) : ℝ) + 2 * (1 + H)) := by
  let Y := (y : ℝ) + 1
  let k' := ((k-1 : ℕ) : ℝ)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hK' : 0 ≤ K / Δ^2 := by positivity
  have h₁ := (div_le_iff₀ hn).2 hRn
  have h₂ := (div_le_iff₀ hr').2 hyR
  have h₃ : Y / n ≤ 1 := (div_le_iff₀ hn).2 (by simpa only [one_mul] using hyN)
  have h₄ := (div_le_iff₀ hn).2 hTN
  push_cast only [Nat.cast_mul]
  change Q / (n * Δ^2) * (1 / Y * (k' * (r : ℝ)) +
    (2 * (y : ℝ) / (r : ℝ)) * (1 + 1 / Y * (T : ℝ))) ≤
      (K / Δ^2) * η * (k' + 2 * (1 + H))
  calc
    _ ≤ (K * Y) / (n * Δ^2) * (1 / Y * (k' * (r : ℝ)) +
        (2 * (y : ℝ) / (r : ℝ)) * (1 + 1 / Y * (T : ℝ))) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQ (by positivity))
        (by dsimp [k']; positivity)
    _ = (K / Δ^2) * (k' * ((r : ℝ) / n) +
        (2 * ((y : ℝ) / (r : ℝ))) * (Y / n + (T : ℝ) / n)) := by
      field_simp [hY.ne', hr'.ne', hn.ne', hΔ.ne']
    _ ≤ (K / Δ^2) * (k' * η + (2 * η) * (1 + H)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) ?_) hK'
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        (add_le_add h₃ h₄) (by positivity) (by positivity)
    _ = _ := by ring

end
end OddTwin.Certs.ModelLayers
