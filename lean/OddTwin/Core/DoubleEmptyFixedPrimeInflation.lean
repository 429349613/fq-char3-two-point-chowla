module

public import OddTwin.Core.PrimeJetFixedRelativeDensity
public import OddTwin.Core.DoubleEmptyHankelSpan

import Mathlib.Tactic

/-! The source's fine/coarse density inflation is at most two in
the fixed refinement range. Only new prime factors outside the
base modulus can change the inverse unit factor. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.PrimeJetFixedRelativeDensity OddTwin.PrimeJetSquareRootRange
open OddTwin.DoubleEmptyHankelSpan OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.OrthogonalPrimeSieve OddTwin.DiagonalPrimeSieveMass

namespace OddTwin.DoubleEmptyFixedPrimeInflation

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (h₀ : ∀ a ∈ S, 0≤w a) (h₁ : ∀ a ∈ S, w a≤1) :
    1-(∑ a ∈ S, w a)≤∏ a ∈ S, (1-w a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have hAssert := ih (fun x hx => h₀ x (mem_insert_of_mem hx))
      (fun x hx => h₁ x (mem_insert_of_mem hx))
    have hW := h₀ a (mem_insert_self _ _)
    have hw := sub_nonneg.mpr (h₁ a (mem_insert_self _ _))
    have hSum : 0≤∑ x ∈ S, w x := sum_nonneg (fun x hx => h₀ x (mem_insert_of_mem hx))
    calc
      _ ≤ (1-w a)*(1-∑ x ∈ S, w x) := by nlinarith only [mul_nonneg hW hSum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hAssert hw

/-- If the sum of reciprocal norms of genuinely new primes is at
most one quarter, the new local factors raise the prime density
main term by at most 4/3. -/
theorem inverse_unit_ratio_le_of_new_prime_sum {M I : F[X]}
    (hM : M.Monic) (hI : I.Monic) (hMI : M∣I)
    (hSum : (∑ P ∈ labelledFactors I hI.ne_zero \ labelledFactors M hM.ne_zero,
      reciprocalPrimeWeight P) ≤ 1/4) :
    inverseUnitFactor I hI.ne_zero/inverseUnitFactor M hM.ne_zero≤4/3 := by
  let S := labelledFactors I hI.ne_zero \ labelledFactors M hM.ne_zero
  have hSub : labelledFactors M hM.ne_zero⊆labelledFactors I hI.ne_zero := by
    intro P hP
    have hPM := ((Polynomial.mem_normalizedFactors_iff hM.ne_zero).mp
      ((mem_labelledFactors hM.ne_zero P).mp hP)).2.2
    exact (mem_labelledFactors hI.ne_zero P).mpr
      ((Polynomial.mem_normalizedFactors_iff hI.ne_zero).mpr ⟨P.2.2,P.2.1,hPM.trans hMI⟩)
  have hp := one_sub_sum_le_prod_one_sub S reciprocalPrimeWeight
    (fun P _ => (reciprocalPrimeWeight_pos P).le) (fun P _ => (reciprocalPrimeWeight_lt_one P).le)
  have hSum' : (∑ P ∈ S, reciprocalPrimeWeight P)≤1/4 := hSum
  have hLower : (3/4 : ℝ)≤∏ P ∈ S, (1-reciprocalPrimeWeight P) := by
    exact (by linarith only [hSum'] : (3/4 : ℝ)≤1-∑ P ∈ S, reciprocalPrimeWeight P).trans hp
  have hEq : inverseUnitFactor I hI.ne_zero/inverseUnitFactor M hM.ne_zero =
      ∏ P ∈ S, 1/(1-reciprocalPrimeWeight P) := by
    apply (div_eq_iff (inverseUnitFactor_pos M hM.ne_zero).ne').mpr
    exact (prod_sdiff (f := fun P : MonicPrime F => (1 : ℝ)/(1-reciprocalPrimeWeight P)) hSub).symm
  rw [hEq,prod_div_distrib,prod_const_one]
  have hInv := div_le_div_of_nonneg_left (zero_le_one : (0 : ℝ)≤1)
    (by norm_num : (0 : ℝ)<3/4) hLower
  exact hInv.trans_eq (by norm_num)

private theorem new_prime_sum_le_recipient_degree {M I : F[X]} (hM : M.Monic) (hI : I.Monic)
    {j : ℕ} (hNew : ∀ P ∈ labelledFactors I hI.ne_zero \ labelledFactors M hM.ne_zero,
      j<P.1.natDegree)
    (hBudget : 4*I.natDegree≤(j+1)*Fintype.card F^(j+1)) :
    ∑ P ∈ labelledFactors I hI.ne_zero \ labelledFactors M hM.ne_zero,
      reciprocalPrimeWeight P≤(1/4 : ℝ) := by
  let S := labelledFactors I hI.ne_zero \ labelledFactors M hM.ne_zero
  let q := (Fintype.card F : ℝ)
  have hq : 1≤q := by dsimp only [q]; exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)))
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  have hProd : productLabel S ∣ I := (primeSubset_prod_dvd_iff S I).mpr fun P hP =>
    ((Polynomial.mem_normalizedFactors_iff hI.ne_zero).mp
      ((mem_labelledFactors hI.ne_zero P).mp ((mem_sdiff.mp hP).1))).2.2
  have hDeg := natDegree_le_of_dvd hProd hI.ne_zero
  rw [productLabel_natDegree] at hDeg
  have hCount : S.card*(j+1)≤I.natDegree := by
    calc
      _ = ∑ _P ∈ S, (j+1) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ P ∈ S, P.1.natDegree := sum_le_sum (fun P hP => hNew P hP)
      _ ≤ _ := hDeg
  have hReal : (S.card : ℝ)*((j : ℝ)+1)≤I.natDegree := by exact_mod_cast hCount
  have hBudgetR : 4*(I.natDegree : ℝ)≤((j : ℝ)+1)*q^(j+1) := by
    dsimp only [q]
    exact_mod_cast hBudget
  have hj : 0<(j : ℝ)+1 := by positivity
  have hCountR : 4*(S.card : ℝ)≤q^(j+1) := (mul_le_mul_iff_right₀ hj).mp (by
    linarith only [hReal,hBudgetR])
  calc
    _ ≤ ∑ _P ∈ S, 1/q^(j+1) := by
      apply sum_le_sum
      intro P hP
      change 1/q^P.1.natDegree≤1/q^(j+1)
      exact one_div_le_one_div_of_le (pow_pos hq₀ _) (pow_le_pow_right₀ hq (hNew P hP))
    _ = (S.card : ℝ)/q^(j+1) := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ 1/4 := (div_le_div_iff₀ (pow_pos hq₀ _) (by norm_num)).mpr (by linarith only [hCountR])

/-- Literal source base M contains the lcm of all small monic
polynomials to the p-th power. If the fine degree is at most
C q^j and j is large relative to C, the local ratio is at most 4/3. -/
theorem source_inverse_unit_ratio_le {M I : F[X]} (hM : M.Monic) (hI : I.Monic)
    (hMI : M∣I) {p j C : ℕ} (hp : 0<p) (hSmall : sourceShortModulus (F := F) p j ∣ M)
    (hDegree : I.natDegree≤C*Fintype.card F^j) (hBudget : 4*C≤Fintype.card F*(j+1)) :
    inverseUnitFactor I hI.ne_zero/inverseUnitFactor M hM.ne_zero≤4/3 := by
  apply inverse_unit_ratio_le_of_new_prime_sum hM hI hMI
  apply new_prime_sum_le_recipient_degree hM hI (j := j)
  · intro P hP
    by_contra! hdeg
    have hPM : P.1∣M :=
      ((dvd_pow_self P.1 hp.ne').trans (dvd_sourceShortModulus (p := p) P.2.1.ne_zero hdeg)).trans hSmall
    exact (mem_sdiff.mp hP).2 ((mem_labelledFactors hM.ne_zero P).mpr
      ((Polynomial.mem_normalizedFactors_iff hM.ne_zero).mpr ⟨P.2.2,P.2.1,hPM⟩))
  · calc
      _ ≤ 4*(C*Fintype.card F^j) := Nat.mul_le_mul_left _ hDegree
      _ = (4*C)*Fintype.card F^j := by ring
      _ ≤ (Fintype.card F*(j+1))*Fintype.card F^j := Nat.mul_le_mul_right _ hBudget
      _ = _ := by rw [pow_succ]; ring

/-- The 2-bound on the fine/coarse prime density multiplier for
all reduced chart centres in a fixed budget. The source local
factor hypothesis is supplied by source_inverse_unit_ratio_le. -/
theorem eventually_bounded_chart_prime_inflation_le_two (B : ℕ) :
    ∃ N : ℕ, ∀ (I J : F[X]) (hI : I.Monic) (hJ : J.Monic) (h k : ℕ),
      I.natDegree+h≤B → J.natDegree+k≤B →
      inverseUnitFactor I hI.ne_zero/inverseUnitFactor J hJ.ne_zero≤4/3 →
      ∀ s≥N, ∀ (P₀ D₀ : M F s), IsCoprime I P₀.1 → IsCoprime J D₀.1 →
        (𝔼 x : V F (s-(I.natDegree+h)), primeChartIndicator P₀.1 I x) /
        (𝔼 y : V F (s-(J.natDegree+k)), primeChartIndicator D₀.1 J y) ≤ 2 := by
  obtain ⟨N,hN⟩ := eventually_bounded_jet_chart_relative_density (F := F) B
    (by norm_num : 0<(1/10 : ℝ))
  refine ⟨N+1,fun I J hI hJ h k hbi hbj hFactor s hs P₀ D₀ hP hD => ?_⟩
  let A := 𝔼 x : V F (s-(I.natDegree+h)), primeChartIndicator P₀.1 I x
  let D := 𝔼 y : V F (s-(J.natDegree+k)), primeChartIndicator D₀.1 J y
  let ΦI := inverseUnitFactor I hI.ne_zero
  let ΦJ := inverseUnitFactor J hJ.ne_zero
  let x := (s : ℝ)*A/ΦI
  let y := (s : ℝ)*D/ΦJ
  have hx : |x-1|≤1/10 := hN I hI h hbi s (by omega) P₀ hP
  have hy : |y-1|≤1/10 := hN J hJ k hbj s (by omega) D₀ hD
  obtain ⟨hy₀,hh⟩ := normalized_ratio_error hx hy (by norm_num)
  have hD₀ : D≠0 := by
    intro hz
    simp only [y,hz,mul_zero,zero_div,lt_self_iff_false] at hy₀
  have hs₀ : (s : ℝ)≠0 := by exact_mod_cast (show s≠0 by omega)
  have hΦI : 0<ΦI := inverseUnitFactor_pos I hI.ne_zero
  have hΦJ : 0<ΦJ := inverseUnitFactor_pos J hJ.ne_zero
  have hRatio : x/y=(A/D)/(ΦI/ΦJ) := by
    dsimp only [x,y]
    field_simp [hΦI.ne',hΦJ.ne']
  rw [hRatio] at hh
  have hUpper : (A/D)/(ΦI/ΦJ)≤11/9 := by linarith only [(abs_le.mp hh).2]
  have hFinite := (div_le_iff₀ (div_pos hΦI hΦJ)).mp hUpper
  change A/D≤2
  exact (hFinite.trans (mul_le_mul_of_nonneg_left hFactor (by norm_num))).trans (by norm_num)

end

end OddTwin.DoubleEmptyFixedPrimeInflation
