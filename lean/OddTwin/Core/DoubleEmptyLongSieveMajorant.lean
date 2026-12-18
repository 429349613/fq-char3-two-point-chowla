module

public import OddTwin.Core.DoubleEmptyDyadicRoughSieve

import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The linear short-product sieve supplies genuinely admissible
long-prime majorants for the weighted Hankel orthogonality step. -/

@[expose] public section

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyUnsharedPrime
open OddTwin.DoubleEmptyBoundedRoughCRT OddTwin.DoubleEmptyRoughCutoffGrowth
open OddTwin.DoubleEmptyShortProductSieve OddTwin.DoubleEmptyShortBlockProfile
open OddTwin.DoubleEmptyDyadicRoughSieve OddTwin.DoubleEmptyLiteralRoughDeweight
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.SignedFourierProjection
open OddTwin.MinimalPrimeStrip

namespace OddTwin.DoubleEmptyLongSieveMajorant

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

/-- The worst-target product on all small primes is a floor for
the actual target's product on every subset. No CRT margin is used. -/
theorem modelAvoid_ge_cutoffFloor (G : F[X]) (S : Finset F[X]) (z : ℕ)
    (hS : S⊆primeBand (F := F) 1 z) :
    cutoffDensityFloor F z≤modelAvoid G S := by
  unfold cutoffDensityFloor modelAvoid
  calc
    _ ≤ ∏ π ∈ S, localSurvival π 1 :=
      prod_le_prod_of_subset_of_le_one₀ hS (fun π _ => localSurvival_nonneg π 1)
        (fun π _ _ => localSurvival_le_one π 1)
    _ ≤ _ := prod_le_prod₀ (fun π _ => localSurvival_nonneg π 1)
      (fun _ hπ => localSurvival_one_le (mem_primeBand_iff.mp (hS hπ)).2.1 G)

/-- A uniform polynomial rough density floor at a linear cutoff. -/
theorem pairRoughSet_density_poly_lower_linear (C : Chart F p) (y : ℕ) (hI : C.I.Monic)
    (hSupp : supportedEndpointResidues C) (hq : 3≤Fintype.card F) (hWidth : 46*y≤C.nx) :
    ((1:ℝ)/((y:ℝ)+1)^12)/2≤((pairRoughSet C y).dens : ℝ) :=
  (div_le_div_of_nonneg_right ((cutoffDensityFloor_inv_poly_le hq y).trans
    (modelAvoid_ge_cutoffFloor C.target (offChartPrimes C y) y (filter_subset _ _))) (by norm_num)).trans
      (pairRoughSet_density_linear C y hI hSupp hq hWidth).1

def longChartPrimes (C : Chart F p) (y z : ℕ) : Finset F[X] :=
  (offChartPrimes C y).filter (fun π => z<π.natDegree)

def longRoughMajorant (C : Chart F p) (y z : ℕ) (x : C.XBox) : ℝ :=
  dyadicUpper C (longChartPrimes C y z) y 10 x

theorem longRoughMajorant_eq_one (C : Chart F p) (y z : ℕ) (hz : y≤z) (x : C.XBox) :
    longRoughMajorant C y z x=1 := by
  have he : longChartPrimes C y z=∅ := by
    apply filter_eq_empty_iff.mpr
    intro π hπ hdeg
    exact (not_lt_of_ge ((mem_primeBand_iff.mp (mem_filter.mp hπ).1).2.2.2.trans hz)) hdeg
  unfold longRoughMajorant dyadicUpper blockUpper rowUpper
  rw [he]
  simp [dyadicBlock,OddTwin.Bonferroni.upper_zero]

/-- The long-prime weighted mean is at most a fixed polynomial in
the omitted low threshold times the actual full pair survival. -/
theorem longRoughMajorant_bounds (C : Chart F p) (y z : ℕ) (hI : C.I.Monic)
    (hSupp : supportedEndpointResidues C) (hq : 3≤Fintype.card F) (hWidth : 46*y≤C.nx) :
    (∀ x, roughMask (pairRoughSet C y) x≤longRoughMajorant C y z x) ∧
      (𝔼 x, longRoughMajorant C y z x)≤
        6*((pairRoughSet C y).dens : ℝ)*((z:ℝ)+1)^12 := by
  let T := offChartPrimes C y
  let L := longChartPrimes C y z
  let S := T.filter (fun π => ¬z<π.natDegree)
  have hsL : L⊆T := filter_subset _ _
  have hT (π : F[X]) (hπ : π∈T) : π.Monic ∧ Irreducible π ∧ IsCoprime C.I π ∧ π.natDegree≤y := by
    obtain ⟨hm,hi,_,hd⟩ := mem_primeBand_iff.mp (mem_filter.mp hπ).1
    exact ⟨hm,hi,(mem_filter.mp hπ).2,hd⟩
  have hs : S⊆primeBand (F := F) 1 z := by
    intro π hπ
    obtain ⟨hm,hi,_,_⟩ := hT π (mem_filter.mp hπ).1
    exact mem_primeBand_iff.mpr ⟨hm,hi,hi.natDegree_pos,not_lt.mp (mem_filter.mp hπ).2⟩
  obtain ⟨hUpper,hMean,_⟩ := dyadic_short_sieve C L y 10 hI (fun π hπ => hT π (hsL hπ)) hq hWidth
  constructor
  · intro x
    refine le_trans ?_ (hUpper x)
    by_cases hx : x∈pairRoughSet C y
    · have ha := (mem_pairRoughSet_iff_off C y hSupp x).mp hx
      have haL : ∀ π ∈ L, ¬π∣C.P x*C.Q x := fun π hπ => ha π (hsL hπ)
      rw [avoidMask,ite_eq_left haL]
      simp [roughMask,hx]
    · simp only [roughMask,Set.indicator,Finset.mem_coe,hx,ite_false,avoidMask]
      split <;> norm_num
  · have hExp : Real.exp (relativeBlockTail 10)≤3 :=
      (Real.exp_le_exp.mpr (by norm_num [relativeBlockTail])).trans Real.exp_one_lt_three.le
    have hvL : 0≤modelAvoid C.target L := prod_nonneg (fun π _ => localSurvival_nonneg π C.target)
    have hvS : (1:ℝ)/((z:ℝ)+1)^12≤modelAvoid C.target S :=
      (cutoffDensityFloor_inv_poly_le hq z).trans (modelAvoid_ge_cutoffFloor C.target S z hs)
    have hVS : modelAvoid C.target L*modelAvoid C.target S=modelAvoid C.target T :=
      prod_filter_mul_prod_filter_not T (fun π => z<π.natDegree) _
    have hCut := mul_le_mul_of_nonneg_left hvS hvL
    rw [hVS,mul_one_div] at hCut
    have hVL : modelAvoid C.target L≤modelAvoid C.target T*((z:ℝ)+1)^12 :=
      (div_le_iff₀ (by positivity)).mp hCut
    have hFull := (pairRoughSet_density_linear C y hI hSupp hq hWidth).1
    have hVρ : modelAvoid C.target T≤2*((pairRoughSet C y).dens : ℝ) := by linarith
    change (𝔼 x, dyadicUpper C L y 10 x)≤_
    calc
      _ ≤ modelAvoid C.target L*Real.exp (relativeBlockTail 10) := hMean
      _ ≤ modelAvoid C.target L*3 := mul_le_mul_of_nonneg_left hExp hvL
      _ ≤ (modelAvoid C.target T*((z:ℝ)+1)^12)*3 := mul_le_mul_of_nonneg_right hVL (by norm_num)
      _ ≤ ((2*((pairRoughSet C y).dens : ℝ))*((z:ℝ)+1)^12)*3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVρ (by positivity)) (by norm_num)
      _ = _ := by ring

/-- Explicit choices of one even Bonferroni test in each block. -/
abbrev LongChoice (F : Type*) [Field F] (y : ℕ) := (i : ℕ) → i∈range (y+1) → Finset F[X]

def longChoices (C : Chart F p) (y z : ℕ) : Finset (LongChoice F y) :=
  (range (y+1)).pi (fun i => upperTests (dyadicBlock (longChartPrimes C y z) natDegree y i) (10+i))

def longModulusFactors {y : ℕ} (l : LongChoice F y) : Finset F[X] :=
  (range (y+1)).attach.biUnion (fun i => l i.1 i.2)

def longCoeff {y : ℕ} (l : LongChoice F y) : ℝ :=
  ∏ i ∈ (range (y+1)).attach, (-1:ℝ)^(l i.1 i.2).card

def longResidueTest {y : ℕ} (l : LongChoice F y) (A B : F[X]) : ℝ :=
  if ∀ π ∈ longModulusFactors l, π∣A*B then 1 else 0

omit [Fintype F] in
private theorem residue_pair_hit (C : Chart F p) {y : ℕ} (l : LongChoice F y) (x : C.XBox) :
    endpointResidueTest C (longModulusFactors l) (longResidueTest l) x=
      hitMask C (longModulusFactors l) x := by
  let M := ∏ π ∈ longModulusFactors l, π
  have h (π : F[X]) (hπ : π∈longModulusFactors l) :
      π∣(C.P x%ₘM)*(C.Q x%ₘM) ↔ π∣C.P x*C.Q x := by
    have hM : π∣M := dvd_prod_of_mem id hπ
    apply dvd_iff_dvd_of_dvd_sub
    have hP : π∣C.P x%ₘM-C.P x := hM.trans (dvd_modByMonic_sub _ _)
    have hQ : π∣C.Q x%ₘM-C.Q x := hM.trans (dvd_modByMonic_sub _ _)
    rw [show (C.P x%ₘM)*(C.Q x%ₘM)-C.P x*C.Q x =
      (C.P x%ₘM-C.P x)*(C.Q x%ₘM)+C.P x*(C.Q x%ₘM-C.Q x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right hQ _)
  unfold endpointResidueTest longResidueTest hitMask
  apply if_congr _ rfl rfl
  exact ⟨fun H π hπ => (h π hπ).mp (H π hπ),fun H π hπ => (h π hπ).mpr (H π hπ)⟩

/-- The majority weight is an explicit signed sum of actual
two-endpoint residue tests, not only a numerical majorant. -/
theorem longRoughMajorant_expansion (C : Chart F p) (y z : ℕ) (x : C.XBox) :
    longRoughMajorant C y z x =
      ∑ l ∈ longChoices C y z,
        longCoeff l*endpointResidueTest C (longModulusFactors l) (longResidueTest l) x := by
  unfold longRoughMajorant dyadicUpper blockUpper
  simp only [rowUpper,row_upper_eq_tests]
  rw [prod_sum]
  apply sum_congr rfl
  intro l hl
  let J := range (y+1)
  let B := dyadicBlock (longChartPrimes C y z) natDegree y
  let L (i : ↥J) := l i.1 i.2
  have he (i : ↥J) : L i⊆B i.1 := (mem_upperTests.mp (mem_pi.mp hl i.1 i.2)).1
  have hD : (↑J.attach : Set ↥J).PairwiseDisjoint L := by
    intro i _ j _ hne
    exact (dyadicBlock_disjoint (longChartPrimes C y z) natDegree y
      (fun h => hne (Subtype.ext h))).mono (he i) (he j)
  rw [residue_pair_hit,prod_mul_distrib,longCoeff]
  congr 1
  rw [hitMask_eq_prod C (longModulusFactors l),longModulusFactors,prod_biUnion hD]
  exact prod_congr rfl (fun _ _ => hitMask_eq_prod C _ x)

/-- The test has only primes strictly above the threshold, and
its single squarefree selected modulus uses at most 46*y degrees. -/
theorem longChoice_support (C : Chart F p) (y z : ℕ) {l : LongChoice F y}
    (hl : l ∈ longChoices C y z) :
    (∀ π ∈ longModulusFactors l,
      π.Monic ∧ Irreducible π ∧ z<π.natDegree ∧ IsCoprime π (C.I^p)) ∧
    (∏ π ∈ longModulusFactors l, π).natDegree≤46*y := by
  let J := range (y+1)
  let B := dyadicBlock (longChartPrimes C y z) natDegree y
  let L (i : ↥J) := l i.1 i.2
  have he (i : ↥J) : L i⊆B i.1 ∧ (L i).card≤2*(10+i.1) :=
    mem_upperTests.mp (mem_pi.mp hl i.1 i.2)
  have hT (π : F[X]) (hπ : π ∈ longModulusFactors l) :
      π.Monic ∧ Irreducible π ∧ z<π.natDegree ∧ IsCoprime π (C.I^p) := by
    obtain ⟨i,_,hπi⟩ := mem_biUnion.mp hπ
    obtain ⟨hLong,_⟩ := mem_filter.mp ((he i).1 hπi)
    obtain ⟨hOff,hz⟩ := mem_filter.mp hLong
    obtain ⟨hBand,hRel⟩ := mem_filter.mp hOff
    obtain ⟨hM,hI,_,_⟩ := mem_primeBand_iff.mp hBand
    exact ⟨hM,hI,hz,hRel.symm.pow_right⟩
  refine ⟨hT,?_⟩
  have hD : (↑J.attach : Set ↥J).PairwiseDisjoint L := by
    intro i _ j _ hne
    exact (dyadicBlock_disjoint (longChartPrimes C y z) natDegree y
      (fun h => hne (Subtype.ext h))).mono (he i).1 (he j).1
  rw [natDegree_prod_of_monic _ (fun π : F[X] => π) (fun π hπ => (hT π hπ).1),longModulusFactors,
    sum_biUnion hD]
  calc
    _ ≤ ∑ i ∈ J.attach, (2*(10+i.1)+1)*dyadicCap y i.1 := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _π ∈ L i, dyadicCap y i.1 := sum_le_sum (fun π hπ => (mem_filter.mp ((he i).1 hπ)).2.2)
        _ = (L i).card*dyadicCap y i.1 := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ((he i).2.trans (by omega))
    _ = ∑ i ∈ J, (2*(10+i)+1)*dyadicCap y i :=
      sum_attach J (fun i : ℕ => (2*(10+i)+1)*dyadicCap y i)
    _ ≤ _ := dyadic_degree_cost y 10 (y+1)

end

end OddTwin.DoubleEmptyLongSieveMajorant
