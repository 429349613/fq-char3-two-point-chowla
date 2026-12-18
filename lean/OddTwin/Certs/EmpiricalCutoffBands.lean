module

public import OddTwin.Certs.EmpiricalCutoffCS
import Mathlib.Tactic

/-! Exact ordered-band sums, accumulation losses, and a normalized
weight budget. No statement in this module asserts the arithmetic
upper bounds on the empirical band norms. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical

open scoped BigOperators
noncomputable section

def orderedPairs {ι : Type*} [LinearOrder ι] (t : Finset ι) : Finset (ι × ι) :=
  (t ×ˢ t).filter (fun p => p.1 < p.2)

theorem ordered_pairs_count {ι : Type*} [LinearOrder ι] (t : Finset ι) :
    (orderedPairs t).card = t.card.choose 2 :=
  Finset.card_product_filter_lt

theorem mixed_remainder_eq_ordered {ι : Type*} [LinearOrder ι] (t : Finset ι)
    (d ε m : ℝ) (height a : ι → ℝ) (hheight : Monotone height) :
    mixedRemainder t d ε m height a =
      2 * ∑ p ∈ orderedPairs t, bandProduct d ε m (height p.1) (height p.2) (a p.1) (a p.2) := by
  unfold mixedRemainder
  rw [← Finset.sum_product' t t (fun i j => bandProduct d ε m (height i) (height j) (a i) (a j))]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hnot
  have hnb : ¬ orderedBand d ε m (height p.1) (height p.2) := by
    intro hb
    have hi : p.1 < p.2 := by
      by_contra! he
      exact (not_le_of_gt (ordered_band_strict_height hb)) (hheight he)
    exact hnot (Finset.mem_filter.2 ⟨hp, hi⟩)
  simp only [bandProduct, ite_eq_right hnb]

/-- The signed correlation in exactly one ordered height band. -/
def empiricalBandCorr {ι Ω : Type*} (s : Finset Ω) (d ε : ℝ)
    (m W σ : Ω → ℝ) (height : ι → ℝ) (a : Ω → ι → ℝ) (i j : ι) : ℝ :=
  ∑ z ∈ s, W z * (σ z * bandProduct d ε (m z) (height i) (height j) (a z i) (a z j))

/-- The norm of an amplitude on one ordered cutoff band, with the sign
removed from the sampling weight, not passed through comparison. -/
def empiricalBandEnergy {ι Ω : Type*} (s : Finset Ω) (d ε : ℝ)
    (m W : Ω → ℝ) (height : ι → ℝ) (a : Ω → ℝ) (i j : ι) : ℝ :=
  weightedEnergy s W (fun z => if orderedBand d ε (m z) (height i) (height j) then a z else 0)

theorem empirical_signed_mixed_eq_ordered_sum {ι Ω : Type*} [LinearOrder ι]
    (s : Finset Ω) (t : Finset ι) (d ε : ℝ) (m W σ : Ω → ℝ)
    (height : ι → ℝ) (a : Ω → ι → ℝ) (hheight : Monotone height) :
    (∑ z ∈ s, W z * (σ z * mixedRemainder t d ε (m z) height (a z))) =
      2 * ∑ p ∈ orderedPairs t, empiricalBandCorr s d ε m W σ height a p.1 p.2 := by
  have he (z : Ω) :
      W z * (σ z * mixedRemainder t d ε (m z) height (a z)) =
      2 * ∑ p ∈ orderedPairs t,
        W z * (σ z * bandProduct d ε (m z) (height p.1) (height p.2) (a z p.1) (a z p.2)) := by
    rw [mixed_remainder_eq_ordered _ _ _ _ _ _ hheight]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  unfold empiricalBandCorr
  simp_rw [he, Finset.mul_sum]
  exact Finset.sum_comm

theorem abs_empirical_band_corr_le_cs {ι Ω : Type*} (s : Finset Ω) (d ε : ℝ)
    (m W σ : Ω → ℝ) (height : ι → ℝ) (a : Ω → ι → ℝ) (i j : ι)
    (hW : ∀ z ∈ s, 0 ≤ W z) (hσ : ∀ z ∈ s, |σ z| ≤ 1) :
    |empiricalBandCorr s d ε m W σ height a i j| ≤
      Real.sqrt (empiricalBandEnergy s d ε m W height (fun z => a z i) i j) *
      Real.sqrt (empiricalBandEnergy s d ε m W height (fun z => a z j) i j) := by
  let A (z : Ω) := if orderedBand d ε (m z) (height i) (height j) then a z i else 0
  let B (z : Ω) := if orderedBand d ε (m z) (height i) (height j) then a z j else 0
  have he (z : Ω) : A z * B z = bandProduct d ε (m z) (height i) (height j) (a z i) (a z j) := by
    by_cases h : orderedBand d ε (m z) (height i) (height j)
    · simp only [A, B, bandProduct, ite_eq_left h]
    · simp only [A, B, bandProduct, ite_eq_right h, mul_zero]
  simpa only [he, empiricalBandCorr, empiricalBandEnergy] using
    abs_weighted_correlation_le_cs s W σ A B hW hσ

/-- The exact ordered sum shows explicitly which band-square estimates
must be summed, before using any uniform asymptotic. -/
theorem empirical_mixed_le_ordered_band_cs {ι Ω : Type*} [LinearOrder ι]
    (s : Finset Ω) (t : Finset ι) (d ε : ℝ) (m W σ : Ω → ℝ)
    (height : ι → ℝ) (a : Ω → ι → ℝ) (hheight : Monotone height)
    (hW : ∀ z ∈ s, 0 ≤ W z) (hσ : ∀ z ∈ s, |σ z| ≤ 1) :
    |∑ z ∈ s, W z * (σ z * mixedRemainder t d ε (m z) height (a z))| ≤
      2 * ∑ p ∈ orderedPairs t,
        Real.sqrt (empiricalBandEnergy s d ε m W height (fun z => a z p.1) p.1 p.2) *
        Real.sqrt (empiricalBandEnergy s d ε m W height (fun z => a z p.2) p.1 p.2) := by
  rw [empirical_signed_mixed_eq_ordered_sum _ _ _ _ _ _ _ _ _ hheight,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun p _ => abs_empirical_band_corr_le_cs s d ε m W σ height a p.1 p.2 hW hσ))

/-- A second Cauchy-Schwarz in the band index gives the geometric mean
of the two total band-square budgets. -/
theorem empirical_mixed_le_total_band_cs {ι Ω : Type*} [LinearOrder ι]
    (s : Finset Ω) (t : Finset ι) (d ε : ℝ) (m W σ : Ω → ℝ)
    (height : ι → ℝ) (a : Ω → ι → ℝ) (hheight : Monotone height)
    (hW : ∀ z ∈ s, 0 ≤ W z) (hσ : ∀ z ∈ s, |σ z| ≤ 1) :
    |∑ z ∈ s, W z * (σ z * mixedRemainder t d ε (m z) height (a z))| ≤
      2 * (Real.sqrt (∑ p ∈ orderedPairs t,
        empiricalBandEnergy s d ε m W height (fun z => a z p.1) p.1 p.2) *
      Real.sqrt (∑ p ∈ orderedPairs t,
        empiricalBandEnergy s d ε m W height (fun z => a z p.2) p.1 p.2)) := by
  refine (empirical_mixed_le_ordered_band_cs s t d ε m W σ height a hheight hW hσ).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => weighted_energy_nonneg _ _ _ hW)
    (fun _ => weighted_energy_nonneg _ _ _ hW)

/-- A uniform bound on *unweighted* band correlations pays exactly
two times the ordered pair count. In particular, no fixed-size
termwise error can be summed without accounting for the layer count. -/
theorem empirical_mixed_le_uniform_band_cost {ι Ω : Type*} [LinearOrder ι]
    (s : Finset Ω) (t : Finset ι) (d ε δ : ℝ) (m W σ : Ω → ℝ)
    (height : ι → ℝ) (a : Ω → ι → ℝ) (hheight : Monotone height)
    (hδ : ∀ p ∈ orderedPairs t, |empiricalBandCorr s d ε m W σ height a p.1 p.2| ≤ δ) :
    |∑ z ∈ s, W z * (σ z * mixedRemainder t d ε (m z) height (a z))| ≤
      2 * ((t.card.choose 2 : ℕ) : ℝ) * δ := by
  rw [empirical_signed_mixed_eq_ordered_sum _ _ _ _ _ _ _ _ _ hheight,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ∑ _p ∈ orderedPairs t, δ :=
      mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hδ)) (by norm_num)
    _ = _ := by rw [Finset.sum_const, ordered_pairs_count, nsmul_eq_mul]; ring

private theorem doubled_order_weight_le {ι : Type*} [LinearOrder ι] (t : Finset ι)
    (g : ι → ℝ) (hg : ∀ i ∈ t, 0 ≤ g i) :
    2 * (∑ p ∈ orderedPairs t, g p.1 * g p.2) ≤ (∑ i ∈ t, g i)^2 := by
  let A (i j : ι) := if i < j then g i * g j else 0
  let B (i j : ι) := if j < i then g i * g j else 0
  have he : (∑ p ∈ orderedPairs t, g p.1 * g p.2) = ∑ i ∈ t, ∑ j ∈ t, A i j := by
    unfold orderedPairs
    rw [Finset.sum_filter, Finset.sum_product]
  have hs : (∑ i ∈ t, ∑ j ∈ t, B i j) = ∑ i ∈ t, ∑ j ∈ t, A i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [A, B, mul_comm]
  calc
    _ = (∑ i ∈ t, ∑ j ∈ t, A i j) + (∑ i ∈ t, ∑ j ∈ t, B i j) := by rw [he, hs, two_mul]
    _ = ∑ i ∈ t, ∑ j ∈ t, (A i j + B i j) := by simp only [Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ t, ∑ j ∈ t, g i * g j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rcases lt_trichotomy i j with h | h | h
      · simp [A, B, h, not_lt_of_ge h.le]
      · subst j
        simp [A, B, mul_nonneg (hg i hi) (hg i hi)]
      · simp [A, B, h, not_lt_of_ge h.le]
    _ = _ := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- If each band energy already carries the squared layer allocation,
the exact band sum loses no extra factor of the pair count. -/
theorem empirical_mixed_le_weighted_energy_budget {ι Ω : Type*} [LinearOrder ι]
    (s : Finset Ω) (t : Finset ι) (d ε δ : ℝ) (m W σ : Ω → ℝ)
    (height α : ι → ℝ) (a : Ω → ι → ℝ) (hheight : Monotone height)
    (hW : ∀ z ∈ s, 0 ≤ W z) (hσ : ∀ z ∈ s, |σ z| ≤ 1)
    (hδ : 0 ≤ δ) (hα : ∀ i ∈ t, 0 ≤ α i)
    (hbudget : ∀ p ∈ orderedPairs t,
      empiricalBandEnergy s d ε m W height (fun z => a z p.1) p.1 p.2 ≤ δ * (α p.1)^2 ∧
      empiricalBandEnergy s d ε m W height (fun z => a z p.2) p.1 p.2 ≤ δ * (α p.2)^2) :
    |∑ z ∈ s, W z * (σ z * mixedRemainder t d ε (m z) height (a z))| ≤
      δ * (∑ i ∈ t, α i)^2 := by
  have hroot {r b : ℝ} (hb : 0 ≤ b) (h : r ≤ δ * b^2) :
      Real.sqrt r ≤ Real.sqrt δ * b :=
    (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul hδ, Real.sqrt_sq hb])
  refine (empirical_mixed_le_ordered_band_cs s t d ε m W σ height a hheight hW hσ).trans ?_
  calc
    _ ≤ 2 * ∑ p ∈ orderedPairs t, δ * (α p.1 * α p.2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro p hp
      have hmem := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
      obtain ⟨h₁,h₂⟩ := hbudget p hp
      exact (mul_le_mul (hroot (hα _ hmem.1) h₁) (hroot (hα _ hmem.2) h₂)
        (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hα _ hmem.1))).trans_eq
        (by
          calc
            _ = (Real.sqrt δ)^2 * (α p.1 * α p.2) := by ring
            _ = _ := by rw [Real.sq_sqrt hδ])
    _ = δ * (2 * ∑ p ∈ orderedPairs t, α p.1 * α p.2) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (doubled_order_weight_le t α hα) hδ

/-- Under the source layer normalization the relevant budget is γ/Δ,
not γ. Thus for Δ=H/k one needs kγ small. This is only a precise
requirement on empirical moment estimates, not such an estimate. -/
theorem empirical_mixed_normalized_budget {ι Ω : Type*} [LinearOrder ι]
    (s : Finset Ω) (t : Finset ι) (d ε γ Δ : ℝ) (m W σ : Ω → ℝ)
    (height α : ι → ℝ) (a : Ω → ι → ℝ) (hheight : Monotone height)
    (hW : ∀ z ∈ s, 0 ≤ W z) (hσ : ∀ z ∈ s, |σ z| ≤ 1)
    (hγ : 0 ≤ γ) (hΔ : 0 < Δ) (hα : ∀ i ∈ t, 0 ≤ α i) (hsum : (∑ i ∈ t, α i) = 1)
    (hbudget : ∀ p ∈ orderedPairs t,
      empiricalBandEnergy s d ε m W height (fun z => a z p.1) p.1 p.2 ≤ (γ/Δ) * (α p.1)^2 ∧
      empiricalBandEnergy s d ε m W height (fun z => a z p.2) p.1 p.2 ≤ (γ/Δ) * (α p.2)^2) :
    |∑ z ∈ s, W z * (σ z * mixedRemainder t d ε (m z) height (a z))| ≤ γ / Δ := by
  simpa only [hsum, one_pow, mul_one] using
    empirical_mixed_le_weighted_energy_budget s t d ε (γ/Δ) m W σ height α a hheight
      hW hσ (div_nonneg hγ hΔ.le) hα hbudget

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical
