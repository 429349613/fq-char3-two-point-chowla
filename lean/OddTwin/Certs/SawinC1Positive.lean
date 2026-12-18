module

public import OddTwin.Certs.SawinC1Correction
public import Mathlib.Algebra.Ring.GeomSum

/-!
# A positive factorization of the corrected C1 coefficient series

The finite bivariate coefficient problem is represented by polynomials
in x over the formal power series in y. The dimension input is still
the explicit finite-sum model of the preceding module.
-/

public section

namespace OddTwin.Certs.SawinC1

open Finset

noncomputable section

abbrev YSeries := PowerSeries ℤ
abbrev XYPoly := Polynomial YSeries
local notation "XP" => (Polynomial.X : XYPoly)
local notation "YS" => (PowerSeries.X : YSeries)
local notation "YP" => (Polynomial.C YS : XYPoly)

private def geomY (q : ℕ) : YSeries :=
  (PowerSeries.invOneSubPow ℤ q).val

private def invGeom (q : ℕ) : XYPoly := Polynomial.C (geomY q)

private theorem invGeom_shift (j q : ℕ) :
    (1 - YP) ^ j * invGeom (q + j) = invGeom q := by
  have h := congrArg (Polynomial.C : YSeries →+* XYPoly)
    (PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ q j)
  simpa only [map_mul, map_pow, map_sub, map_one, invGeom, geomY] using h

/-- Numerator of the alternating mixed trace, before the factor
(1+x)⁻¹ from the number of removed unsigned slots. -/
def leadingPolynomial (m : ℕ) : XYPoly :=
  (XP + YP) ^ m * invGeom (2 * m - 1)

/-- Numerator of the dimension correction, over the same formal
denominator (1+x). -/
def dimensionCorrectionPolynomial (m : ℕ) : XYPoly :=
  XP ^ (m - 1) * (XP + YP) * invGeom m

/-- The finite positive expression for the corrected C1 series. -/
def positiveC1Polynomial (m : ℕ) : XYPoly :=
  YP * ∑ j ∈ range (m - 1), XP ^ j * (XP + YP) ^ (m - 1 - j) * invGeom (2 * m - 1 - j)

/-- Clearing (1+x) proves the positive factorization of the corrected
C1 generating function. -/
theorem positiveC1Polynomial_identity (m : ℕ) (hm : 2 ≤ m) :
    (1 + XP) * positiveC1Polynomial m =
      leadingPolynomial m - dimensionCorrectionPolynomial m := by
  let l := m - 1
  let q := 2 * m - 1
  let a : XYPoly := XP + YP
  let b : XYPoly := XP * (1 - YP)
  let g : XYPoly := ∑ j ∈ range l, b ^ j * a ^ (l - 1 - j)
  have hma : m = l + 1 := by dsimp [l]; omega
  have hmq : m + l = q := by dsimp [l, q]; omega
  have hlin : (1 + XP) * YP = a - b := by dsimp [a, b]; ring
  have hgeom : g * (a - b) = a ^ l - b ^ l := by
    calc
      _ = -(g * (b - a)) := by ring
      _ = _ := by rw [show g * (b - a) = b ^ l - a ^ l from geom_sum₂_mul b a l, neg_sub]
  have hrows :
      (∑ j ∈ range l, XP ^ j * a ^ (l - j) * invGeom (q - j)) =
        g * (a * invGeom q) := by
    rw [show g = ∑ j ∈ range l, b ^ j * a ^ (l - 1 - j) from rfl, sum_mul]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hqj : j ≤ q := by dsimp [q, l] at *; omega
    have hi := invGeom_shift j (q - j)
    rw [Nat.sub_add_cancel hqj] at hi
    rw [← hi, show l - j = l - 1 - j + 1 by omega, pow_succ]
    dsimp only [b]
    rw [mul_pow]
    ring
  have hcorr : XP ^ l * a * invGeom m = a * b ^ l * invGeom q := by
    have hi := invGeom_shift l m
    rw [hmq] at hi
    rw [← hi]
    dsimp only [b]
    rw [mul_pow]
    ring
  have hapow : a ^ m = a ^ l * a := by
    exact (congrArg (a ^ ·) hma).trans (pow_succ a l)
  change (1 + XP) * (YP * ∑ j ∈ range l, XP ^ j * a ^ (l - j) * invGeom (q - j)) =
    a ^ m * invGeom q - XP ^ l * a * invGeom m
  rw [hrows, hcorr, hapow]
  calc
    _ = (g * (a - b)) * (a * invGeom q) := by rw [← hlin]; ring
    _ = _ := by rw [hgeom]; ring


/-- Extraction of the coefficient of x^d y^k. -/
def bicoeff (d k : ℕ) (p : XYPoly) : ℤ :=
  PowerSeries.coeff k (p.coeff d)

private theorem bicoeff_add (d k : ℕ) (p q : XYPoly) :
    bicoeff d k (p + q) = bicoeff d k p + bicoeff d k q := by
  simp [bicoeff]

private theorem bicoeff_sub (d k : ℕ) (p q : XYPoly) :
    bicoeff d k (p - q) = bicoeff d k p - bicoeff d k q := by
  simp [bicoeff]

private theorem bicoeff_sum {ι : Type*} (d k : ℕ) (s : Finset ι) (f : ι → XYPoly) :
    bicoeff d k (∑ a ∈ s, f a) = ∑ a ∈ s, bicoeff d k (f a) := by
  simp only [bicoeff, ← Polynomial.lcoeff_apply, map_sum]

private theorem bicoeff_X_mul_zero (k : ℕ) (p : XYPoly) :
    bicoeff 0 k (XP * p) = 0 := by simp [bicoeff]

private theorem bicoeff_X_mul_succ (d k : ℕ) (p : XYPoly) :
    bicoeff (d + 1) k (XP * p) = bicoeff d k p := by simp [bicoeff]

private theorem coeff_shift_geom (q e k : ℕ) (hq : 0 < q) :
    PowerSeries.coeff k (YS ^ e * geomY q) =
      if e ≤ k then ((q - 1 + (k - e)).choose (q - 1) : ℤ) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs
  · simp only [geomY, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ q hq,
      PowerSeries.coeff_mk]
  · rfl

/-- The unsigned coefficient before alternation in the remaining
exterior degree. -/
@[expose] def leadingC1Count (m d k : ℕ) : ℤ :=
  (m.choose d : ℤ) * ((d + k + m - 2).choose (2 * m - 2) : ℤ)

theorem leadingPolynomial_coeff (m d k : ℕ) (hm : 2 ≤ m) :
    bicoeff d k (leadingPolynomial m) = leadingC1Count m d k := by
  unfold bicoeff leadingPolynomial invGeom leadingC1Count
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow, mul_right_comm,
    PowerSeries.coeff_mul_natCast, coeff_shift_geom _ _ _ (by omega)]
  by_cases hd : d ≤ m
  · by_cases hk : m - d ≤ k
    · rw [ite_eq_left hk, show 2 * m - 1 - 1 = 2 * m - 2 by omega,
        show 2 * m - 2 + (k - (m - d)) = d + k + m - 2 by omega, mul_comm]
    · simp only [ite_eq_right hk, zero_mul,
        Nat.choose_eq_zero_of_lt (show d + k + m - 2 < 2 * m - 2 by omega),
        Int.natCast_zero, mul_zero]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hd)]

/-- A finite sum of nonnegative binomial products for the corrected
two-block C1 coefficient. -/
def positiveC1Count (m d k : ℕ) : ℤ :=
  ∑ j ∈ range (m - 1), if j ≤ d ∧ d < m ∧ m - d ≤ k then
    ((m - 1 - j).choose (d - j) : ℤ) *
      ((2 * m - 2 - j + (k - (m - d))).choose (2 * m - 2 - j) : ℤ)
    else 0

private theorem positiveC1Term_coeff (m d k j : ℕ) (hm : 2 ≤ m) (hj : j < m - 1) :
    bicoeff d k (YP * (XP ^ j * (XP + YP) ^ (m - 1 - j) * invGeom (2 * m - 1 - j))) =
      if j ≤ d ∧ d < m ∧ m - d ≤ k then
        ((m - 1 - j).choose (d - j) : ℤ) *
          ((2 * m - 2 - j + (k - (m - d))).choose (2 * m - 2 - j) : ℤ) else 0 := by
  unfold bicoeff invGeom
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_mul']
  by_cases hdj : j ≤ d
  · rw [ite_eq_left hdj, Polynomial.coeff_X_add_C_pow]
    by_cases hd : d < m
    · let c := (m - 1 - j).choose (d - j)
      have hp : m - d = (m - 1 - j - (d - j)) + 1 := by omega
      calc
        _ = PowerSeries.coeff k ((YS ^ (m - d) * geomY (2 * m - 1 - j)) * (c : YSeries)) := by
          apply congrArg (PowerSeries.coeff k)
          rw [hp, pow_succ]
          dsimp only [c]
          ring
        _ = _ := by
          rw [PowerSeries.coeff_mul_natCast, coeff_shift_geom _ _ _ (by omega)]
          by_cases hk : m - d ≤ k
          · rw [ite_eq_left hk, ite_eq_left ⟨hdj, hd, hk⟩,
              show 2 * m - 1 - j - 1 = 2 * m - 2 - j by omega, mul_comm]
          · simp [hk]
    · simp [hd, Nat.choose_eq_zero_of_lt (show m - 1 - j < d - j by omega)]
  · simp [hdj]

theorem positiveC1Polynomial_coeff (m d k : ℕ) (hm : 2 ≤ m) :
    bicoeff d k (positiveC1Polynomial m) = positiveC1Count m d k := by
  unfold positiveC1Polynomial positiveC1Count
  rw [Finset.mul_sum, bicoeff_sum]
  apply sum_congr rfl
  intro j hj
  exact positiveC1Term_coeff m d k j hm (mem_range.mp hj)


private theorem bicoeff_X_pow_C (d k j : ℕ) (s : YSeries) :
    bicoeff d k (XP ^ j * Polynomial.C s) =
      if d = j then PowerSeries.coeff k s else 0 := by
  unfold bicoeff
  rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp

/-- The two monomials in the numerator of the dimension correction. -/
theorem dimensionCorrectionPolynomial_coeff (m d k : ℕ) (hm : 1 ≤ m) :
    bicoeff d k (dimensionCorrectionPolynomial m) =
      (if d = m then symmetricBlockSize m k else 0) +
      (if d = m - 1 ∧ 0 < k then symmetricBlockSize m (k - 1) else 0) := by
  have hpow : XP ^ (m - 1) * XP = XP ^ m := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have h :
      dimensionCorrectionPolynomial m =
        XP ^ m * Polynomial.C (geomY m) + XP ^ (m - 1) * Polynomial.C (YS * geomY m) := by
    unfold dimensionCorrectionPolynomial invGeom
    rw [map_mul, ← hpow]
    ring
  have h0 : PowerSeries.coeff k (geomY m) = symmetricBlockSize m k := by
    simp only [geomY, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ m hm,
      PowerSeries.coeff_mk, symmetricBlockSize_eq]
  have h1 : PowerSeries.coeff k (YS * geomY m) =
      if 0 < k then symmetricBlockSize m (k - 1) else 0 := by
    have hshift := coeff_shift_geom m 1 k hm
    rw [pow_one] at hshift
    have hk : 1 ≤ k ↔ 0 < k := by omega
    simpa only [symmetricBlockSize_eq, hk] using hshift
  rw [h, bicoeff_add, bicoeff_X_pow_C, bicoeff_X_pow_C, h0, h1]
  by_cases hd : d = m - 1 <;> by_cases hk : 0 < k <;> simp [hd, hk]

/-- The finite alternating convolution by the coefficients of (1+x)⁻¹. -/
@[expose] def alternateInFirst (c : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * c j

private theorem alternateInFirst_add_prev (c : ℕ → ℤ) (d : ℕ) :
    alternateInFirst c (d + 1) + alternateInFirst c d = c (d + 1) := by
  unfold alternateInFirst
  rw [sum_range_succ]
  have hs : (∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d + 1 - j) * c j) =
      -(∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * c j) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [show d + 1 - j = d - j + 1 by omega, pow_succ]
    ring
  rw [hs, Nat.sub_self, pow_zero, one_mul]
  ring

private theorem alternateInFirst_add (f g : ℕ → ℤ) (d : ℕ) :
    alternateInFirst (fun j => f j + g j) d =
      alternateInFirst f d + alternateInFirst g d := by
  unfold alternateInFirst
  simp only [mul_add, sum_add_distrib]

private theorem alternateInFirst_sub (f g : ℕ → ℤ) (d : ℕ) :
    alternateInFirst (fun j => f j - g j) d =
      alternateInFirst f d - alternateInFirst g d := by
  unfold alternateInFirst
  simp only [mul_sub, sum_sub_distrib]

private theorem alternateInFirst_single (d a : ℕ) (c : ℤ) :
    alternateInFirst (fun j => if j = a then c else 0) d =
      if a ≤ d then (-1 : ℤ) ^ (d - a) * c else 0 := by
  simp [alternateInFirst, mul_ite]

/-- The numerator of the dimension correction gives exactly the
weighted finite dimension sum after the (1+x)⁻¹ convolution. -/
theorem modelDimensionCorrection_as_alt (m d k : ℕ) (hm : 1 ≤ m) :
    sawinDimensionCorrection m (d + k) (removedDimensionModel m d k) =
      alternateInFirst (fun j => bicoeff j k (dimensionCorrectionPolynomial m)) d := by
  rw [modelDimensionCorrection_eq m d k hm]
  simp_rw [dimensionCorrectionPolynomial_coeff _ _ _ hm]
  rw [alternateInFirst_add, alternateInFirst_single]
  by_cases hk : 0 < k
  · simp_rw [hk, and_true, alternateInFirst_single]
  · simp [hk, alternateInFirst]

/-- The finite alternating coefficient of the two-block model, minus
Sawin's separate dimension correction. -/
@[expose] def correctedC1Count (m d k : ℕ) : ℤ :=
  alternateInFirst (fun j => leadingC1Count m j k) d -
    sawinDimensionCorrection m (d + k) (removedDimensionModel m d k)

private theorem alternatingLeadingMinusCorrection_eq_coeff (m d k : ℕ) (hm : 2 ≤ m) :
    alternateInFirst (fun j => leadingC1Count m j k -
      bicoeff j k (dimensionCorrectionPolynomial m)) d =
      bicoeff d k (positiveC1Polynomial m) := by
  let c (j : ℕ) := leadingC1Count m j k - bicoeff j k (dimensionCorrectionPolynomial m)
  change alternateInFirst c d = bicoeff d k (positiveC1Polynomial m)
  induction d with
  | zero =>
    have h := congrArg (bicoeff 0 k) (positiveC1Polynomial_identity m hm)
    simp only [add_mul, one_mul, bicoeff_add, bicoeff_X_mul_zero, add_zero, bicoeff_sub,
      leadingPolynomial_coeff m 0 k hm] at h
    have hc0 : alternateInFirst c 0 = c 0 := by simp [alternateInFirst]
    rw [hc0]
    exact h.symm
  | succ d ih =>
    have h := congrArg (bicoeff (d + 1) k) (positiveC1Polynomial_identity m hm)
    simp only [add_mul, one_mul, bicoeff_add, bicoeff_X_mul_succ, bicoeff_sub,
      leadingPolynomial_coeff m (d + 1) k hm] at h
    change bicoeff (d + 1) k (positiveC1Polynomial m) +
      bicoeff d k (positiveC1Polynomial m) = c (d + 1) at h
    have h' := alternateInFirst_add_prev c d
    rw [ih] at h'
    omega

/-- The explicit finite positive sum equals the corrected alternating
coefficient computed from the candidate dimensions. -/
theorem correctedC1Count_eq_positive (m d k : ℕ) (hm : 2 ≤ m) :
    correctedC1Count m d k = positiveC1Count m d k := by
  rw [correctedC1Count, modelDimensionCorrection_as_alt _ _ _ (by omega),
    ← alternateInFirst_sub, alternatingLeadingMinusCorrection_eq_coeff _ _ _ hm,
    positiveC1Polynomial_coeff _ _ _ hm]

/-- Nonnegativity of the corrected two-block coefficient model. -/
theorem correctedC1Count_nonnegative (m d k : ℕ) (hm : 2 ≤ m) :
    0 ≤ correctedC1Count m d k := by
  rw [correctedC1Count_eq_positive _ _ _ hm, positiveC1Count]
  apply sum_nonneg
  intro j _
  split <;> positivity

/-- The corrected coefficient model vanishes in exterior degrees at
least m. -/
theorem correctedC1Count_zero (m d k : ℕ) (hm : 2 ≤ m) (hd : m ≤ d) :
    correctedC1Count m d k = 0 := by
  rw [correctedC1Count_eq_positive _ _ _ hm, positiveC1Count]
  simp [show ¬ d < m from Nat.not_lt_of_ge hd]

/-- The manuscript's closed C1 coefficient, including the d=m−1
exceptional dimension correction. -/
@[expose] def manuscriptC1Count (m n d : ℕ) : ℤ :=
  if d < m then
    (∑ j ∈ range (d + 1),
      (-1 : ℤ) ^ (d - j) * (m.choose j : ℤ) * ((n - d + j + m - 2).choose (2 * m - 2) : ℤ)) -
      (if d = m - 1 then ((n - 1).choose (m - 1) : ℤ) else 0)
  else 0

/-- The corrected explicit dimension model recovers exactly the
published closed coefficient. This result does not prove that the
model dimensions are the dimensions of Sawin's restricted spaces. -/
theorem correctedC1Count_eq_manuscript (m n d : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    correctedC1Count m d (n - d) = manuscriptC1Count m n d := by
  unfold manuscriptC1Count
  by_cases hd : d < m
  · rw [ite_eq_left hd, correctedC1Count, show d + (n - d) = n by omega,
      modelDimensionCorrection_small m n d hm hn hd]
    congr 1
    unfold alternateInFirst
    apply sum_congr rfl
    intro j _
    simp only [leadingC1Count]
    rw [Nat.add_comm j (n - d)]
    ring
  · rw [ite_eq_right hd]
    exact correctedC1Count_zero m d (n - d) hm (Nat.le_of_not_gt hd)

end
end OddTwin.Certs.SawinC1
