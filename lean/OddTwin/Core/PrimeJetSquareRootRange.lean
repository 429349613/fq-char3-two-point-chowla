module

public import OddTwin.Core.PrimeJetRangeLower

import Mathlib.Tactic

/-! Explicit half-degree margin and ratio bounds under a supplied
square-root radius. No assertion of the radius theorem is made. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetProgressionLower OddTwin.PrimeJetRangeLower
open OddTwin.DoubleEmptyScaledPrimeSieve

namespace OddTwin.PrimeJetSquareRootRange

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

theorem card_rayGroup_le_full_jet_power {I : F[X]} (hI : I.Monic) (h : ℕ) :
    Nat.card (RayGroup I h) ≤ Fintype.card F^(I.natDegree+h) := by
  have hU : Nat.card (ReducedRemainders I) ≤ Nat.card (V F I.natDegree) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := V F I.natDegree),card_V] at hU
  rw [card_rayGroup_eq_unit_remainders hI h,pow_add]
  exact Nat.mul_le_mul_right _ hU

private theorem sqrt_pow_le_roundup_half {q : ℝ} (hq : 1≤q) (n : ℕ) :
    (Real.sqrt q)^n≤q^(n-n/2) := by
  have h₀ : 0≤q := zero_le_one.trans hq
  have h₁ : 1≤Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq
  calc
    _ ≤ (Real.sqrt q)^(2*(n-n/2)) := pow_le_pow_right₀ h₁ (by omega)
    _ = _ := by rw [pow_mul,Real.sq_sqrt h₀]

/-- Exact logarithmic-scale margin. With L = deg I + h, the error at
the square-root radius is at most (2L+q) / q^(floor(n/2)-L), whenever
L fits before the half-degree cutoff. -/
theorem sqrt_relative_defect_le {I : F[X]} (hI : I.Monic) {h n : ℕ}
    (hFit : I.natDegree+h≤n/2) :
    primeRelativeDefect I h n (Real.sqrt (Fintype.card F : ℝ)) ≤
      (2*((I.natDegree+h : ℕ) : ℝ)+(Fintype.card F : ℝ)) /
        (Fintype.card F : ℝ)^(n/2-(I.natDegree+h)) := by
  let q := (Fintype.card F : ℝ)
  let L := I.natDegree+h
  let C := (Nat.card (RayGroup I h) : ℝ)
  let u := n-n/2
  let v := n/2-L
  have hq : 1≤q := by
    dsimp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)))
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have hC : C≤q^L := by
    dsimp only [C,q,L]
    exact_mod_cast card_rayGroup_le_full_jet_power hI h
  have hRoot := sqrt_pow_le_roundup_half hq n
  have hProper : q^(n/2+1)≤q*q^u := by
    rw [pow_succ,mul_comm (q^(n/2))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by dsimp [u]; omega)) hq0.le
  have hTerm : (L : ℝ)*(Real.sqrt q)^n+q^(n/2+1)≤((L : ℝ)+q)*q^u := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hRoot (Nat.cast_nonneg _)) hProper
  have hI₀ : (I.natDegree : ℝ) ≤ (L : ℝ)*q^(L+u) := by
    have hL : (I.natDegree : ℝ)≤L := by
      dsimp only [L]
      exact_mod_cast (show I.natDegree ≤ I.natDegree+h by omega)
    exact hL.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hq))
  have hTerm₀ : 0≤(L : ℝ)*(Real.sqrt q)^n+q^(n/2+1) := by positivity
  have hSum : L+u+v=n := by dsimp only [L,u,v]; omega
  change ((I.natDegree : ℝ)+C*((L : ℝ)*(Real.sqrt q)^n+q^(n/2+1)))/q^n ≤
    (2*(L : ℝ)+q)/q^v
  apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _)).mpr
  calc
    _ ≤ ((L : ℝ)*q^(L+u)+q^L*(((L : ℝ)+q)*q^u))*q^v :=
      mul_le_mul_of_nonneg_right
        (add_le_add hI₀ (mul_le_mul hC hTerm hTerm₀ (pow_nonneg hq0.le _))) (pow_nonneg hq0.le _)
    _ = (2*(L : ℝ)+q)*q^n := by rw [← hSum,pow_add,pow_add]; ring

/-- A verified explicit cutoff. A margin of a digits below degree
n/2 gives relative error at most 1/K if q^a ≥ K(2L+q). -/
theorem sqrt_relative_defect_le_inv_of_margin {I : F[X]} (hI : I.Monic) {h n a : ℕ}
    (hFit : I.natDegree+h+a≤n/2) {K : ℝ} (hK : 0<K)
    (hCut : K*(2*((I.natDegree+h : ℕ) : ℝ)+(Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ)^a) :
    primeRelativeDefect I h n (Real.sqrt (Fintype.card F : ℝ)) ≤ 1/K := by
  have hL : I.natDegree+h≤n/2 := by omega
  apply (sqrt_relative_defect_le hI hL).trans
  let q := (Fintype.card F : ℝ)
  have hq : 1≤q := by
    dsimp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)))
  have hq0 : 0<q := zero_lt_one.trans_le hq
  apply (div_le_div_iff₀ (pow_pos hq0 _) hK).mpr
  rw [one_mul,mul_comm]
  exact hCut.trans (pow_le_pow_right₀ hq (by omega))

/-- With the explicit half-main-term margin, the literal prime
density in the indicated chart is at least the required half of
the progression's own main term. -/
theorem prime_chart_density_half_of_sqrt_margin {I : F[X]} (hI : I.Monic) {n h a : ℕ}
    (hn : 0<n) (D₀ : M F n) (hD : IsCoprime I D₀.1)
    (hR : RayRadius I h (Real.sqrt (Fintype.card F : ℝ)))
    (hFit : I.natDegree+h+a≤n/2)
    (hCut : 2*(2*((I.natDegree+h : ℕ) : ℝ)+(Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ)^a) :
    inverseUnitFactor I hI.ne_zero/(2*(n : ℝ)) ≤
      𝔼 x : V F (n-(I.natDegree+h)), primeChartIndicator D₀.1 I x := by
  have hFit' : I.natDegree+h≤n := by omega
  have hAbs := abs_prime_chart_relative_error_le_of_radius hI hn hFit' D₀ hD
    (Real.sqrt_nonneg _) hR
  have hE := sqrt_relative_defect_le_inv_of_margin hI hFit (by norm_num : 0<(2 : ℝ)) hCut
  let Φ := inverseUnitFactor I hI.ne_zero
  let P := 𝔼 x : V F (n-(I.natDegree+h)), primeChartIndicator D₀.1 I x
  have hΦ : 0<Φ := inverseUnitFactor_pos I hI.ne_zero
  have hnR : 0<(n : ℝ) := by exact_mod_cast hn
  have hA : |(n : ℝ)*P/Φ-1|≤1/2 := hAbs.trans hE
  have hB : (1 : ℝ)/2≤(n : ℝ)*P/Φ := by
    have hNeg := (abs_le.mp hA).1
    linarith only [hNeg]
  have hC := (le_div_iff₀ hΦ).mp hB
  apply (div_le_iff₀ (show 0<(2 : ℝ)*n by positivity)).mpr
  change Φ≤P*(2*(n : ℝ))
  linarith only [hC]

/-- Algebraic relative ratio bound, allowing different errors in
the fine chart and in its coarse prime denominator. -/
theorem normalized_ratio_error {x y e d : ℝ}
    (hx : |x-1|≤e) (hy : |y-1|≤d) (hd : d<1) :
    0<y ∧ |x/y-1|≤(e+d)/(1-d) := by
  have hyLower : 1-d≤y := by linarith only [(abs_le.mp hy).1]
  have hdy : 0<1-d := sub_pos.mpr hd
  have hy₀ : 0<y := hdy.trans_le hyLower
  refine ⟨hy₀,?_⟩
  rw [show x/y-1=(x-y)/y by field_simp,abs_div,abs_of_pos hy₀]
  have h : |x-y|≤e+d := by
    rw [show x-y=(x-1)-(y-1) by ring]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  exact (div_le_div_of_nonneg_right h hy₀.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) hdy hyLower)

/-- Ratio of the actual fine and coarse prime densities. This
normalizes by their unit-density ratio, not by ambient primes. -/
theorem prime_chart_density_ratio_error {I J : F[X]} (hI : I.Monic) (hJ : J.Monic)
    {n h k : ℕ} (hn : 0<n) (hFitI : I.natDegree+h≤n) (hFitJ : J.natDegree+k≤n)
    (D₀ D₁ : M F n) (hD₀ : IsCoprime I D₀.1) (hD₁ : IsCoprime J D₁.1)
    {rI rJ : ℝ} (hrI : 0≤rI) (hrJ : 0≤rJ)
    (hRI : RayRadius I h rI) (hRJ : RayRadius J k rJ)
    (hCut : primeRelativeDefect J k n rJ<1) :
    |((𝔼 x : V F (n-(I.natDegree+h)), primeChartIndicator D₀.1 I x) /
       (𝔼 y : V F (n-(J.natDegree+k)), primeChartIndicator D₁.1 J y)) /
      (inverseUnitFactor I hI.ne_zero/inverseUnitFactor J hJ.ne_zero)-1| ≤
      (primeRelativeDefect I h n rI+primeRelativeDefect J k n rJ) /
        (1-primeRelativeDefect J k n rJ) := by
  let A := 𝔼 x : V F (n-(I.natDegree+h)), primeChartIndicator D₀.1 I x
  let B := 𝔼 y : V F (n-(J.natDegree+k)), primeChartIndicator D₁.1 J y
  let ΦI := inverseUnitFactor I hI.ne_zero
  let ΦJ := inverseUnitFactor J hJ.ne_zero
  let x := (n : ℝ)*A/ΦI
  let y := (n : ℝ)*B/ΦJ
  have hx : |x-1|≤primeRelativeDefect I h n rI :=
    abs_prime_chart_relative_error_le_of_radius hI hn hFitI D₀ hD₀ hrI hRI
  have hy : |y-1|≤primeRelativeDefect J k n rJ :=
    abs_prime_chart_relative_error_le_of_radius hJ hn hFitJ D₁ hD₁ hrJ hRJ
  obtain ⟨hy₀,hEq⟩ := normalized_ratio_error hx hy hCut
  have hB : B≠0 := by
    intro hb
    simp only [y,hb,mul_zero,zero_div,lt_self_iff_false] at hy₀
  have hnR : (n : ℝ)≠0 := by exact_mod_cast hn.ne'
  have hΦI : ΦI≠0 := (inverseUnitFactor_pos I hI.ne_zero).ne'
  have hΦJ : ΦJ≠0 := (inverseUnitFactor_pos J hJ.ne_zero).ne'
  have he : x/y = (A/B)/(ΦI/ΦJ) := by
    dsimp only [x,y]
    field_simp
  rw [he] at hEq
  exact hEq

end

end OddTwin.PrimeJetSquareRootRange
