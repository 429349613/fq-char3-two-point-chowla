module

public import OddTwin.Certs.QuadratureOrderedUnionRepair
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Empirical cutoff bands and finite Cauchy-Schwarz

The pair-specific mask is not treated as a positive square. It is split
into the genuine diagonally truncated square and a signed mixed remainder.
The latter is bounded by explicit nonnegative square norms. This is
a deterministic comparison on a finite empirical sample, not an
arithmetic cancellation assertion.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical

open scoped BigOperators
noncomputable section

/-- The diagonal cutoff of the earlier height fails, but the pair-specific
cutoff passes. The endpoint convention is a closed lower and open upper
end of the mass band. -/
abbrev orderedBand (d ε m h j : ℝ) : Prop :=
  pairCutoff d ε h j ≤ m ∧ ¬ layerCutoff d ε h ≤ m

theorem pair_cutoff_twice (d ε h j : ℝ) :
    2 * pairCutoff d ε h j = layerCutoff d ε h + layerCutoff d ε j := by
  unfold pairCutoff layerCutoff
  ring

theorem pair_cutoff_swap (d ε h j : ℝ) :
    pairCutoff d ε h j = pairCutoff d ε j h := by
  unfold pairCutoff
  ring

theorem ordered_band_active_right {d ε m h j : ℝ} (hb : orderedBand d ε m h j) :
    layerCutoff d ε j < m := by
  linarith only [pair_cutoff_twice d ε h j, hb.1, lt_of_not_ge hb.2]

theorem ordered_band_strict_height {d ε m h j : ℝ} (hb : orderedBand d ε m h j) :
    h < j := by
  have hj := ordered_band_active_right hb
  have hh := lt_of_not_ge hb.2
  unfold layerCutoff at hh hj
  linarith

theorem ordered_band_width (d ε h j : ℝ) :
    layerCutoff d ε h - pairCutoff d ε h j = 2 * (j - h) := by
  unfold layerCutoff pairCutoff
  ring

/-- If only a small height separation is retained, the two norm terms
need only one-sided strips at their respective diagonal cutoffs. -/
theorem nearby_band_in_strips {d ε m h j η : ℝ} (hb : orderedBand d ε m h j)
    (hgap : j - h ≤ η) :
    layerCutoff d ε h - 2 * η ≤ m ∧ m < layerCutoff d ε h ∧
      layerCutoff d ε j ≤ m ∧ m < layerCutoff d ε j + 4 * η := by
  have hh := lt_of_not_ge hb.2
  have hj := ordered_band_active_right hb
  have hd : layerCutoff d ε h - layerCutoff d ε j = 4 * (j - h) := by unfold layerCutoff; ring
  exact ⟨by linarith only [hb.1, ordered_band_width d ε h j, hgap], hh, hj.le,
    by linarith only [hh, hd, hgap]⟩

/-- The separately truncated amplitude, rather than the pair-mask entry. -/
def active (d ε m h x : ℝ) : ℝ :=
  if layerCutoff d ε h ≤ m then x else 0

/-- The one-sided residual summand; its opposite orientation is equal. -/
def bandProduct (d ε m h j x y : ℝ) : ℝ :=
  if orderedBand d ε m h j then x * y else 0

/-- Both row indices appear in the full pair-masked quadratic. -/
def pairQuadratic {ι : Type*} (s : Finset ι) (d ε m : ℝ) (height a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if pairCutoff d ε (height i) (height j) ≤ m then a i * a j else 0

def activeSquare {ι : Type*} (s : Finset ι) (d ε m : ℝ) (height a : ι → ℝ) : ℝ :=
  (∑ i ∈ s, active d ε m (height i) (a i))^2

/-- Each strict earlier-to-later band is counted twice in the real
quadratic. One-sided bands already eliminate equal-height pairs. -/
def mixedRemainder {ι : Type*} (s : Finset ι) (d ε m : ℝ) (height a : ι → ℝ) : ℝ :=
  2 * ∑ i ∈ s, ∑ j ∈ s, bandProduct d ε m (height i) (height j) (a i) (a j)

private theorem pair_entry_split (D E P m x y : ℝ) (hav : 2 * P = D + E) :
    (if P ≤ m then x * y else 0) =
      (if D ≤ m then x else 0) * (if E ≤ m then y else 0) +
      (if P ≤ m ∧ ¬ D ≤ m then x * y else 0) +
      (if P ≤ m ∧ ¬ E ≤ m then x * y else 0) := by
  by_cases hp : P ≤ m <;> by_cases hd : D ≤ m <;> by_cases he : E ≤ m <;>
    simp [hp, hd, he] <;> linarith

/-- Exact empirical splitting. The positive square uses the individually
sharp diagonal layers; the signed residual is not discarded. -/
theorem pair_quadratic_eq_square_add_mixed {ι : Type*} (s : Finset ι) (d ε m : ℝ)
    (height a : ι → ℝ) :
    pairQuadratic s d ε m height a =
      activeSquare s d ε m height a + mixedRemainder s d ε m height a := by
  have hSym :
      (∑ i ∈ s, ∑ j ∈ s, bandProduct d ε m (height j) (height i) (a j) (a i)) =
        ∑ i ∈ s, ∑ j ∈ s, bandProduct d ε m (height i) (height j) (a i) (a j) :=
    Finset.sum_comm
  have hSquare :
      (∑ i ∈ s, ∑ j ∈ s, active d ε m (height i) (a i) * active d ε m (height j) (a j)) =
        activeSquare s d ε m height a := by
    unfold activeSquare
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  unfold pairQuadratic
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        (active d ε m (height i) (a i) * active d ε m (height j) (a j) +
          bandProduct d ε m (height i) (height j) (a i) (a j) +
          bandProduct d ε m (height j) (height i) (a j) (a i)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold active bandProduct orderedBand
      rw [pair_cutoff_swap d ε (height j) (height i), mul_comm (a j) (a i)]
      exact pair_entry_split _ _ _ _ _ _ (pair_cutoff_twice _ _ _ _)
    _ = _ := by
      simp only [Finset.sum_add_distrib, hSym, hSquare, mixedRemainder]
      ring

/-- The partial layer sum on the inactive side of an eligible band. Its
coefficients depend on the degree cutoff and the layer, not on a sign
of the unselected cofactor. -/
def inactiveBandSum {ι : Type*} (s : Finset ι) (d ε m : ℝ) (height a : ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ s, if orderedBand d ε m (height i) (height j) then a i else 0

/-- Grouping the mixed summands by the later, active layer permits
Cauchy-Schwarz across both the sample and this band index. -/
theorem mixed_remainder_eq_grouped {ι : Type*} (s : Finset ι) (d ε m : ℝ) (height a : ι → ℝ) :
    mixedRemainder s d ε m height a =
      2 * ∑ j ∈ s, active d ε m (height j) (a j) * inactiveBandSum s d ε m height a j := by
  unfold mixedRemainder
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold inactiveBandSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : orderedBand d ε m (height i) (height j)
  · simp only [bandProduct, ite_eq_left h, active, ite_eq_left (ordered_band_active_right h).le]
    exact mul_comm _ _
  · simp [bandProduct, h]

def weightedEnergy {Ω : Type*} (s : Finset Ω) (W a : Ω → ℝ) : ℝ :=
  ∑ z ∈ s, W z * (a z)^2

theorem weighted_energy_nonneg {Ω : Type*} (s : Finset Ω) (W a : Ω → ℝ)
    (hW : ∀ z ∈ s, 0 ≤ W z) : 0 ≤ weightedEnergy s W a :=
  Finset.sum_nonneg (fun z hz => mul_nonneg (hW z hz) (sq_nonneg _))

/-- Cauchy-Schwarz for a finite positive weight and an arbitrary bounded
sign, with no independence or positivity assumption on the correlation. -/
theorem abs_weighted_correlation_le_cs {Ω : Type*} (s : Finset Ω)
    (W σ a b : Ω → ℝ) (hW : ∀ z ∈ s, 0 ≤ W z) (hσ : ∀ z ∈ s, |σ z| ≤ 1) :
    |∑ z ∈ s, W z * (σ z * (a z * b z))| ≤
      Real.sqrt (weightedEnergy s W a) * Real.sqrt (weightedEnergy s W b) := by
  let x (z : Ω) := Real.sqrt (W z) * |a z|
  let y (z : Ω) := Real.sqrt (W z) * |b z|
  have hx : (∑ z ∈ s, (x z)^2) = weightedEnergy s W a := by
    apply Finset.sum_congr rfl
    intro z hz
    simp only [x, mul_pow, Real.sq_sqrt (hW z hz), sq_abs]
  have hy : (∑ z ∈ s, (y z)^2) = weightedEnergy s W b := by
    apply Finset.sum_congr rfl
    intro z hz
    simp only [y, mul_pow, Real.sq_sqrt (hW z hz), sq_abs]
  calc
    _ ≤ ∑ z ∈ s, |W z * (σ z * (a z * b z))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ s, W z * (|a z| * |b z|) := by
      apply Finset.sum_le_sum
      intro z hz
      simp only [abs_mul, abs_of_nonneg (hW z hz)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (hσ z hz) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (one_mul _))
        (hW z hz)
    _ = ∑ z ∈ s, x z * y z := by
      apply Finset.sum_congr rfl
      intro z hz
      calc
        _ = (Real.sqrt (W z))^2 * (|a z| * |b z|) := by rw [Real.sq_sqrt (hW z hz)]
        _ = _ := by dsimp only [x, y]; ring
    _ ≤ _ := by
      rw [← hx, ← hy]
      exact Real.sum_mul_le_sqrt_mul_sqrt s x y

/-- The active energy sums one square for each active layer and sample. -/
def activeEnergy {ι Ω : Type*} (s : Finset Ω) (t : Finset ι) (d ε : ℝ) (m W : Ω → ℝ)
    (height : ι → ℝ) (a : Ω → ι → ℝ) : ℝ :=
  weightedEnergy (s ×ˢ t) (fun z => W z.1)
    (fun z => active d ε (m z.1) (height z.2) (a z.1 z.2))

/-- The grouped inactive energy includes all cutoffs and their multiplicities.
It is not the unsigned cross covariance, and may remain large even when
that covariance vanishes. -/
def groupedBandEnergy {ι Ω : Type*} (s : Finset Ω) (t : Finset ι) (d ε : ℝ) (m W : Ω → ℝ)
    (height : ι → ℝ) (a : Ω → ι → ℝ) : ℝ :=
  weightedEnergy (s ×ˢ t) (fun z => W z.1)
    (fun z => inactiveBandSum t d ε (m z.1) height (a z.1) z.2)

/-- Total budget, rather than a termwise assertion: an O(1) active
energy and o(1) grouped inactive energy would make the residual small. -/
theorem empirical_mixed_le_grouped_cs {ι Ω : Type*} (s : Finset Ω) (t : Finset ι)
    (d ε : ℝ) (m W σ : Ω → ℝ) (height : ι → ℝ) (a : Ω → ι → ℝ)
    (hW : ∀ z ∈ s, 0 ≤ W z) (hσ : ∀ z ∈ s, |σ z| ≤ 1) :
    |∑ z ∈ s, W z * (σ z * mixedRemainder t d ε (m z) height (a z))| ≤
      2 * (Real.sqrt (activeEnergy s t d ε m W height a) *
        Real.sqrt (groupedBandEnergy s t d ε m W height a)) := by
  let A (q : Ω × ι) := active d ε (m q.1) (height q.2) (a q.1 q.2)
  let B (q : Ω × ι) := inactiveBandSum t d ε (m q.1) height (a q.1) q.2
  have hc := abs_weighted_correlation_le_cs (s ×ˢ t) (fun q => W q.1) (fun q => σ q.1) A B
    (fun q hq => hW _ (Finset.mem_product.1 hq).1)
    (fun q hq => hσ _ (Finset.mem_product.1 hq).1)
  have he :
      (∑ z ∈ s, W z * (σ z * mixedRemainder t d ε (m z) height (a z))) =
        2 * ∑ q ∈ s ×ˢ t, W q.1 * (σ q.1 * (A q * B q)) := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [mixed_remainder_eq_grouped, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [A, B]
    ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

/-- A positive sharp-cutoff square plus an explicit signed empirical
remainder. No positivity of the pair mask has been assumed. -/
theorem empirical_pair_quadratic_le_square_add_cs {ι Ω : Type*} (s : Finset Ω) (t : Finset ι)
    (d ε : ℝ) (m W σ : Ω → ℝ) (height : ι → ℝ) (a : Ω → ι → ℝ)
    (hW : ∀ z ∈ s, 0 ≤ W z) (hσ : ∀ z ∈ s, |σ z| ≤ 1) :
    |∑ z ∈ s, W z * (σ z * pairQuadratic t d ε (m z) height (a z))| ≤
      (∑ z ∈ s, W z * activeSquare t d ε (m z) height (a z)) +
      2 * (Real.sqrt (activeEnergy s t d ε m W height a) *
        Real.sqrt (groupedBandEnergy s t d ε m W height a)) := by
  simp_rw [pair_quadratic_eq_square_add_mixed, mul_add, Finset.sum_add_distrib]
  refine (abs_add_le ..).trans (add_le_add ?_
    (empirical_mixed_le_grouped_cs s t d ε m W σ height a hW hσ))
  calc
    _ ≤ ∑ z ∈ s, |W z * (σ z * activeSquare t d ε (m z) height (a z))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      have hs : 0 ≤ activeSquare t d ε (m z) height (a z) := sq_nonneg _
      simp only [abs_mul, abs_of_nonneg hs, abs_of_nonneg (hW z hz)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (hσ z hz) hs).trans_eq (one_mul _)) (hW z hz)

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical
