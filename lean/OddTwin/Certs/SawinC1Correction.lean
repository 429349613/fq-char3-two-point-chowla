module

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring

/-!
# Finite dimension correction in Sawin's C1 coefficient

The candidate restricted dimensions here are explicit finite sums. The
module proves their weighted alternating correction, not their
identification with restricted representation dimensions.
-/

public section

namespace OddTwin.Certs.SawinC1

open Finset

/-- The dimension of a symmetric degree-k coefficient block with m
letters, expressed as a binomial coefficient. -/
def symmetricBlockSize (m k : ℕ) : ℤ := (m - 1 + k).choose (m - 1)

theorem symmetricBlockSize_eq (m k : ℕ) :
    symmetricBlockSize m k = ((m - 1 + k).choose (m - 1) : ℤ) := by rfl

/-- The dimension contribution for which a positions from the first
block are removed. The sign block can contribute zero or one removed
position, because a larger removed sign permutation group has no fixed
vectors. -/
def removedDimSummand (m d k r a : ℕ) : ℤ :=
  (if r = a then (m.choose (d - a) : ℤ) * symmetricBlockSize m k else 0) +
    (if r = a + 1 ∧ 0 < k then (m.choose (d - a) : ℤ) * symmetricBlockSize m (k - 1) else 0)

/-- The candidate dimension for the restriction with r removed slots. -/
def removedDimensionModel (m d k r : ℕ) : ℤ :=
  ∑ a ∈ range (d + 1), removedDimSummand m d k r a

/-- The same candidate dimension written with the overlap index a
and its forced removed sign-slot count r−a. -/
theorem removedDimensionModel_piecewise (m d k r : ℕ) :
    removedDimensionModel m d k r =
      ∑ a ∈ range (d + 1), if a ≤ r ∧ r - a ≤ k ∧ r - a ≤ 1 then
        (m.choose (d - a) : ℤ) * symmetricBlockSize m (k - (r - a)) else 0 := by
  unfold removedDimensionModel
  apply sum_congr rfl
  intro a _
  by_cases h0 : r = a
  · subst r
    simp [removedDimSummand]
  · by_cases h1 : r = a + 1
    · subst r
      by_cases hk : 0 < k
      · have hk' : 1 ≤ k := by omega
        simp [removedDimSummand, hk, hk']
      · have hk0 : k = 0 := by omega
        subst k
        simp [removedDimSummand]
    · have hn : ¬ (a ≤ r ∧ r - a ≤ k ∧ r - a ≤ 1) := by
        intro hh
        have he : r = a ∨ r = a + 1 := by omega
        exact he.elim h0 h1
      rw [ite_eq_right hn]
      simp [removedDimSummand, h0, h1]

/-- Sawin's separate dimension subtraction, with its coefficient set to
zero when r is below m. -/
@[expose] def sawinDimensionCorrection (m n : ℕ) (dim : ℕ → ℤ) : ℤ :=
  ∑ r ∈ range (n + 1), (-1 : ℤ) ^ (r - m) * (r.choose m : ℤ) * dim r

private theorem coeff_one_add_series_X_pow (m j : ℕ) :
    PowerSeries.coeff j ((1 + PowerSeries.X : PowerSeries ℤ) ^ m) = (m.choose j : ℤ) := by
  rw [show (1 + PowerSeries.X : PowerSeries ℤ) ^ m =
    ((1 + Polynomial.X : Polynomial ℤ) ^ m : Polynomial ℤ) by simp,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- The finite convolution of the positive binomial coefficients and
the signed coefficients of a negative binomial series. -/
theorem negativeBinomialConvolution (m t : ℕ) :
    (∑ i ∈ range (t + 1), (-1 : ℤ)^i * ((m + i).choose m : ℤ) * (m.choose (t - i) : ℤ)) =
      (-1 : ℤ)^t := by
  have hz :
      (1 - PowerSeries.X : PowerSeries ℤ) ^ m *
        PowerSeries.mk (fun i => ((m + i).choose m : ℤ)) = PowerSeries.mk (fun _ => 1) := by
    have h := PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ 1 m
    rw [Nat.add_comm 1 m] at h
    change (1 - PowerSeries.X : PowerSeries ℤ) ^ m *
      (PowerSeries.invOneSubPow ℤ (m + 1)).val = (PowerSeries.invOneSubPow ℤ (0 + 1)).val at h
    simpa only [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      Nat.zero_add, Nat.choose_zero_right, Int.natCast_one] using h
  have hr := congrArg (PowerSeries.rescale (-1 : ℤ)) hz
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_neg_one_X, sub_neg_eq_add,
    PowerSeries.rescale_mk, mul_one] at hr
  have h := congrArg (PowerSeries.coeff t) hr
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [PowerSeries.coeff_mk, coeff_one_add_series_X_pow] using h

/-- The weighted correction for one choice of the number c of removed
signed-block slots, after factoring out the symmetric-block dimension. -/
def dimensionWeightConvolution (m d c : ℕ) : ℤ :=
  ∑ a ∈ range (d + 1),
    (-1 : ℤ) ^ (a + c - m) * ((a + c).choose m : ℤ) * (m.choose (d - a) : ℤ)

/-- The weighted correction is zero until the removed-block size can
reach m; from that point its coefficients are alternating signs. -/
theorem dimensionWeightConvolution_eq (m d c : ℕ) (hcm : c ≤ m) :
    dimensionWeightConvolution m d c =
      if m - c ≤ d then (-1 : ℤ) ^ (d - (m - c)) else 0 := by
  let l := m - c
  have hl : l + c = m := by dsimp [l]; omega
  change dimensionWeightConvolution m d c = if l ≤ d then (-1 : ℤ) ^ (d - l) else 0
  by_cases h : l ≤ d
  · rw [ite_eq_left h]
    unfold dimensionWeightConvolution
    have hsub : Ico l (d + 1) ⊆ range (d + 1) := by
      intro a ha
      exact mem_range.mpr (mem_Ico.mp ha).2
    have hzero (a : ℕ) (ha : a ∈ range (d + 1)) (hn : a ∉ Ico l (d + 1)) :
        (-1 : ℤ) ^ (a + c - m) * ((a + c).choose m : ℤ) * (m.choose (d - a) : ℤ) = 0 := by
      have hh := mem_range.mp ha
      have hl' : a < l := by
        by_contra! hla
        exact hn (mem_Ico.mpr ⟨hla, hh⟩)
      simp [Nat.choose_eq_zero_of_lt (show a + c < m by omega)]
    rw [← sum_subset hsub hzero, sum_Ico_eq_sum_range,
      show d + 1 - l = d - l + 1 by omega, ← negativeBinomialConvolution m (d - l)]
    apply sum_congr rfl
    intro i _
    rw [show l + i + c - m = i by omega, show l + i + c = m + i by omega,
      show d - (l + i) = d - l - i by omega]
  · rw [ite_eq_right h]
    unfold dimensionWeightConvolution
    apply sum_eq_zero
    intro a ha
    have ha' := mem_range.mp ha
    simp [Nat.choose_eq_zero_of_lt (show a + c < m by omega)]

/-- Switch the two finite sums in the dimension correction and isolate
the only two possible removed sign-slot counts. -/
theorem modelDimensionCorrection_factor (m d k : ℕ) :
    sawinDimensionCorrection m (d + k) (removedDimensionModel m d k) =
      dimensionWeightConvolution m d 0 * symmetricBlockSize m k +
        if 0 < k then dimensionWeightConvolution m d 1 * symmetricBlockSize m (k - 1) else 0 := by
  classical
  unfold sawinDimensionCorrection removedDimensionModel
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold removedDimSummand dimensionWeightConvolution
  rw [sum_mul]
  split_ifs with hk
  · rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have had : a ≤ d := by have := mem_range.mp ha; omega
    have h₀ : a ∈ range (d + k + 1) := mem_range.mpr (by omega)
    have h₁ : a + 1 ∈ range (d + k + 1) := mem_range.mpr (by omega)
    simp [hk, mul_add, sum_add_distrib, mul_ite, h₀, h₁, mul_assoc]
  · rw [add_zero]
    apply sum_congr rfl
    intro a ha
    have had : a ≤ d := by have := mem_range.mp ha; omega
    have h₀ : a ∈ range (d + k + 1) := mem_range.mpr (by omega)
    simp [hk, mul_ite, h₀, mul_assoc]

/-- The complete dimension correction for the explicit two-block
dimension model. -/
theorem modelDimensionCorrection_eq (m d k : ℕ) (hm : 1 ≤ m) :
    sawinDimensionCorrection m (d + k) (removedDimensionModel m d k) =
      (if m ≤ d then (-1 : ℤ) ^ (d - m) * symmetricBlockSize m k else 0) +
      (if m - 1 ≤ d ∧ 0 < k then
        (-1 : ℤ) ^ (d - (m - 1)) * symmetricBlockSize m (k - 1) else 0) := by
  rw [modelDimensionCorrection_factor,
    dimensionWeightConvolution_eq m d 0 (Nat.zero_le m),
    dimensionWeightConvolution_eq m d 1 hm]
  by_cases a : m ≤ d <;> by_cases b : m - 1 ≤ d <;> by_cases c : 0 < k <;> simp [a, b, c]

/-- In the manuscript's range d<m, the dimension correction is solely
the r=m term at d=m−1, not an r=n boundary term. -/
theorem modelDimensionCorrection_small (m n d : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m) :
    sawinDimensionCorrection m n (removedDimensionModel m d (n - d)) =
      if d = m - 1 then ((n - 1).choose (m - 1) : ℤ) else 0 := by
  have hmod := modelDimensionCorrection_eq m d (n - d) (by omega)
  rw [show d + (n - d) = n by omega] at hmod
  rw [hmod]
  have hdn : 0 < n - d := by omega
  have hnle : ¬ m ≤ d := by omega
  by_cases h : d = m - 1
  · have hl : m - 1 ≤ d := h.ge
    rw [ite_eq_right hnle, ite_eq_left ⟨hl, hdn⟩, ite_eq_left h, h,
      Nat.sub_self, pow_zero, one_mul, zero_add, symmetricBlockSize]
    rw [show m - 1 + (n - (m - 1) - 1) = n - 1 by omega]
  · have hl : ¬ m - 1 ≤ d := by omega
    simp [h, hl, hdn, hnle]

end OddTwin.Certs.SawinC1
