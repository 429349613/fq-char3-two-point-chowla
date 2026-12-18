module

public import OddTwin.Certs.AbelLayerRamps
import Mathlib.Tactic

/-!
# Weighted model-layer off-diagonal bound

The 0-degree atom is separated from the upper density for positive
degrees. Any bounded signed pair multiplier is allowed, but this module
does not compare the model with the empirical prime-pair measure.
-/

@[expose] public section

namespace OddTwin.Certs.ModelLayers

open scoped BigOperators
noncomputable section

def modelMixed (k : ℕ) (vs : Finset ℕ) (C : ℕ → ℝ) (δ : ℝ) (t : ℕ) : ℝ :=
  offDiagonal (Finset.range k) (fun i => smooth vs C (rampDiff δ) i t)

private theorem weighted_split_bound (times bad : Finset ℕ) (p f : ℕ → ℝ) (A B : ℝ)
    (hp : ∀ t ∈ times, 0 ≤ p t)
    (hA : ∀ t ∈ times, t ∈ bad → f t ≤ A)
    (hB : ∀ t ∈ times, t ∉ bad → f t ≤ B) :
    (∑ t ∈ times, p t * f t) ≤
      A * (∑ t ∈ times with t ∈ bad, p t) + B * (∑ t ∈ times with t ∉ bad, p t) := by
  rw [← Finset.sum_filter_add_sum_filter_not times (fun t : ℕ => t ∈ bad)
    (fun t => p t * f t)]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro t ht
    obtain ⟨ht, hb⟩ := Finset.mem_filter.1 ht
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA t ht hb) (hp t ht)
  · apply Finset.sum_le_sum
    intro t ht
    obtain ⟨ht, hb⟩ := Finset.mem_filter.1 ht
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB t ht hb) (hp t ht)

/-- A mass-sensitive integration bound valid for any nonnegative
model time weights, including atoms. -/
theorem model_mixed_sum_le_weighted_mass (times vs : Finset ℕ) (k r : ℕ) (C p : ℕ → ℝ)
    (δ Q y : ℝ) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hr : 0 < r)
    (hC : ∀ v ∈ vs, 0 ≤ C v) (hMass : (∑ v ∈ vs, C v) ≤ Q)
    (hMoment : firstMoment vs C ≤ y * Q) (hp : ∀ t ∈ times, 0 ≤ p t) :
    (∑ t ∈ times, p t * modelMixed k vs C δ t) ≤
      (Q / δ)^2 * ((∑ t ∈ boundaryTimes times k δ r, p t) +
        (2 * y / (r : ℝ)) * (∑ t ∈ times with t ∉ boundaryTimes times k δ r, p t)) := by
  let bad := boundaryTimes times k δ r
  have hA (t : ℕ) (_ : t ∈ times) (_ : t ∈ bad) : modelMixed k vs C δ t ≤ (Q / δ)^2 := by
    rw [show Q / δ = (1 / δ) * Q by ring]
    exact smooth_off_diagonal_full (Finset.range k) vs C (rampDiff δ) (1 / δ) Q
      (by positivity) hC (fun i _ => ramp_diff_nonneg δ hδ i) hMass
      (sum_ramp_diff_le k δ hδ) t
  have hB (t : ℕ) (ht : t ∈ times) (hc : t ∉ bad) :
      modelMixed k vs C δ t ≤ (2 * y / (r : ℝ)) * (Q / δ)^2 := by
    rw [show Q / δ = (1 / δ) * Q by ring]
    exact smooth_off_diagonal_separated (Finset.range k) vs C (rampDiff δ) (1 / δ) Q y
      (by positivity) hQ hC (fun i _ => ramp_diff_nonneg δ hδ i) hMass hMoment
      (sum_ramp_diff_le k δ hδ) t r hr (ramp_early_separated times k t r δ hδ ht hc)
  have he : times.filter (fun t => t ∈ bad) = bad := by
    ext t
    rw [Finset.mem_filter]
    exact ⟨And.right, fun ht => ⟨boundary_times_subset times k δ r ht, ht⟩⟩
  have h := weighted_split_bound times bad p (modelMixed k vs C δ) _ _ hp hA hB
  rw [he] at h
  exact h.trans_eq (by ring)

private theorem weighted_mass_le_const (s : Finset ℕ) (p : ℕ → ℝ) (ρ : ℝ)
    (hp : ∀ t ∈ s, p t ≤ ρ) :
    ∑ t ∈ s, p t ≤ ρ * (s.card : ℝ) := by
  calc
    _ ≤ ∑ _t ∈ s, ρ := Finset.sum_le_sum hp
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem weighted_mass_le_const_add_atom (s : Finset ℕ) (p : ℕ → ℝ) (ρ a : ℝ)
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (h0 : p 0 ≤ a)
    (hp : ∀ t ∈ s, t ≠ 0 → p t ≤ ρ) :
    ∑ t ∈ s, p t ≤ a + ρ * (s.card : ℝ) := by
  have hAtom : (∑ t ∈ s, if t = 0 then a else 0) ≤ a := by
    by_cases h : 0 ∈ s
    · simp [h]
    · simp [h, ha]
  calc
    _ ≤ ∑ t ∈ s, (ρ + if t = 0 then a else 0) := by
      apply Finset.sum_le_sum
      intro t ht
      by_cases he : t = 0
      · subst t
        simpa only [ite_true] using h0.trans (le_add_of_nonneg_left hρ)
      · simpa only [ite_eq_right he, add_zero] using hp t ht he
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm ρ, add_comm a]
      exact add_le_add le_rfl hAtom

/-- Explicit integrated bound with a positive-degree upper density
and a separate atom at zero. The latter is clean when r<δ. -/
theorem model_mixed_sum_le_density_atom (times vs : Finset ℕ) (k r : ℕ) (C p : ℕ → ℝ)
    (δ Q y ρ a : ℝ) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hy : 0 ≤ y) (hr : 0 < r)
    (hrδ : (r : ℝ) < δ) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (h0 : p 0 ≤ a)
    (hC : ∀ v ∈ vs, 0 ≤ C v) (hMass : (∑ v ∈ vs, C v) ≤ Q)
    (hMoment : firstMoment vs C ≤ y * Q)
    (hp : ∀ t ∈ times, 0 ≤ p t)
    (hdensity : ∀ t ∈ times, t ≠ 0 → p t ≤ ρ) :
    (∑ t ∈ times, p t * modelMixed k vs C δ t) ≤
      (Q / δ)^2 * (ρ * (((k - 1) * r : ℕ) : ℝ) +
        (2 * y / (r : ℝ)) * (a + ρ * (times.card : ℝ))) := by
  let bad := boundaryTimes times k δ r
  let good := times.filter (fun t => t ∉ bad)
  have h₀bad : 0 ∉ bad := zero_not_mem_boundary_times times k r δ hδ hrδ
  have hBad : (∑ t ∈ bad, p t) ≤ ρ * (((k - 1) * r : ℕ) : ℝ) := by
    have h := weighted_mass_le_const bad p ρ (fun t ht =>
      hdensity t (boundary_times_subset times k δ r ht) (fun hz => h₀bad (hz ▸ ht)))
    exact h.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast boundary_times_card_le times k δ r) hρ)
  have hGood : (∑ t ∈ good, p t) ≤ a + ρ * (times.card : ℝ) := by
    have h := weighted_mass_le_const_add_atom good p ρ a hρ ha h0
      (fun t ht hz => hdensity t (Finset.mem_filter.1 ht).1 hz)
    have hCardNat : good.card ≤ times.card :=
      Finset.card_le_card (Finset.filter_subset (fun t => t ∉ bad) times)
    have hCard : (good.card : ℝ) ≤ (times.card : ℝ) := by exact_mod_cast hCardNat
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCard hρ))
  refine (model_mixed_sum_le_weighted_mass times vs k r C p δ Q y hδ hQ hr hC hMass hMoment hp).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add hBad (mul_le_mul_of_nonneg_left hGood (by positivity))) (sq_nonneg _)

def modelMixedWeighted (k : ℕ) (vs : Finset ℕ) (C : ℕ → ℝ) (δ : ℝ)
    (w : ℕ → ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ∑ j ∈ (Finset.range k).erase i,
    w t i j * (smooth vs C (rampDiff δ) i t * smooth vs C (rampDiff δ) j t)

/-- Signed pair weights are controlled in absolute value by the
nonnegative mixed mass after the model transformation. -/
theorem abs_model_mixed_weighted_sum_le (times vs : Finset ℕ) (k : ℕ) (C p : ℕ → ℝ)
    (δ M : ℝ) (w : ℕ → ℕ → ℕ → ℝ) (hδ : 0 < δ)
    (hC : ∀ v ∈ vs, 0 ≤ C v) (hp : ∀ t ∈ times, 0 ≤ p t)
    (hw : ∀ t ∈ times, ∀ i < k, ∀ j < k, i ≠ j → |w t i j| ≤ M) :
    |∑ t ∈ times, p t * modelMixedWeighted k vs C δ w t| ≤
      M * (∑ t ∈ times, p t * modelMixed k vs C δ t) := by
  calc
    _ ≤ ∑ t ∈ times, |p t * modelMixedWeighted k vs C δ w t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ times, p t * (M * modelMixed k vs C δ t) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [abs_mul, abs_of_nonneg (hp t ht)]
      apply mul_le_mul_of_nonneg_left _ (hp t ht)
      exact abs_weighted_off_diagonal_le (Finset.range k) (fun i => smooth vs C (rampDiff δ) i t)
        (w t) M (fun i _ => smooth_nonneg vs C (rampDiff δ) hC i (ramp_diff_nonneg δ hδ i) t)
        (fun i hi j hj hne => hw t ht i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hne)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by ring)

/-- The usual n/Q normalization, with the width δ=nΔ in degree units. -/
theorem normalized_mixed_model_bound (times vs : Finset ℕ) (k r : ℕ) (C p : ℕ → ℝ)
    (n Δ Q y ρ a M : ℝ) (w : ℕ → ℕ → ℕ → ℝ)
    (hn : 0 < n) (hΔ : 0 < Δ) (hQ : 0 < Q) (hy : 0 ≤ y) (hr : 0 < r)
    (hrδ : (r : ℝ) < n * Δ) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (h0 : p 0 ≤ a) (hM : 0 ≤ M)
    (hC : ∀ v ∈ vs, 0 ≤ C v) (hMass : (∑ v ∈ vs, C v) ≤ Q)
    (hMoment : firstMoment vs C ≤ y * Q) (hp : ∀ t ∈ times, 0 ≤ p t)
    (hdensity : ∀ t ∈ times, t ≠ 0 → p t ≤ ρ)
    (hw : ∀ t ∈ times, ∀ i < k, ∀ j < k, i ≠ j → |w t i j| ≤ M) :
    n / Q * |∑ t ∈ times, p t * modelMixedWeighted k vs C (n * Δ) w t| ≤
      M * (Q / (n * Δ^2)) * (ρ * (((k - 1) * r : ℕ) : ℝ) +
        (2 * y / (r : ℝ)) * (a + ρ * (times.card : ℝ))) := by
  let T := ρ * (((k - 1) * r : ℕ) : ℝ) + (2 * y / (r : ℝ)) * (a + ρ * (times.card : ℝ))
  have hδ := mul_pos hn hΔ
  have h₁ := abs_model_mixed_weighted_sum_le times vs k C p (n*Δ) M w hδ hC hp hw
  have h₂ := model_mixed_sum_le_density_atom times vs k r C p (n*Δ) Q y ρ a hδ hQ.le hy
    hr hrδ hρ ha h0 hC hMass hMoment hp hdensity
  have h := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ hM))
    (div_nonneg hn.le hQ.le)
  refine h.trans_eq ?_
  change n / Q * (M * ((Q / (n * Δ))^2 * T)) = M * (Q / (n * Δ^2)) * T
  field_simp [hn.ne', hΔ.ne', hQ.ne']

end
end OddTwin.Certs.ModelLayers
