module

public import OddTwin.Core.DoubleEmptyShortProductSieve

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The effective finite Bonferroni profile for the literal
two-endpoint chart. Its exact comparisons use short products only. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.DoubleEmptyShortProductSieve OddTwin.MinimalPrimeStrip

namespace OddTwin.DoubleEmptyShortBlockProfile

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

def rowUpper (C : Chart F p) (B : Finset F[X]) (k : ℕ) (x : C.XBox) : ℝ :=
  OddTwin.Bonferroni.upper (B.filter fun π => π∣C.P x*C.Q x).card k

def rowTail (C : Chart F p) (B : Finset F[X]) (k : ℕ) (x : C.XBox) : ℝ :=
  ((B.filter fun π => π∣C.P x*C.Q x).card.choose (2*k+1) : ℝ)

def modelUpper (G : F[X]) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ L ∈ upperTests B k, (-1:ℝ)^L.card * ∏ π ∈ L, hitWeight π G

def modelTail (G : F[X]) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ L ∈ B.powersetCard (2*k+1), ∏ π ∈ L, hitWeight π G

def modelAvoid (G : F[X]) (B : Finset F[X]) : ℝ :=
  ∏ π ∈ B, localSurvival π G

omit [Fintype F] in
theorem local_avoid_eq (C : Chart F p) (B : Finset F[X]) (x : C.XBox) :
    OddTwin.Bonferroni.avoid (B.filter fun π => π∣C.P x*C.Q x).card = avoidMask C B x := by
  have he : (B.filter fun π => π∣C.P x*C.Q x).card=0 ↔ ∀ π ∈ B, ¬π∣C.P x*C.Q x := by
    rw [card_eq_zero,filter_eq_empty_iff]
  unfold OddTwin.Bonferroni.avoid avoidMask
  exact if_congr he rfl rfl

omit [Fintype F] in
private def wideChart (G : F[X]) (m : ℕ) : Chart F 0 where
  n := m+1
  s := m+1
  c := 0
  h := 0
  I := 1
  hI := one_ne_zero
  hs0 := Nat.succ_pos _
  Dₐ := ⟨X^(m+1), monic_X_pow _, by simp⟩
  Pₐ := ⟨X^(m+1), monic_X_pow _, by simp⟩
  target := G
  balance := by simp
  shortD := by simp
  shortY := by simp

/-- The purely local block model satisfies the Bonferroni interval.
An auxiliary roomy chart evaluates the finite independent model;
no full product fit is asserted for the original chart. -/
theorem modelBlock_bounds (G : F[X]) (B : Finset F[X]) (k : ℕ)
    (hB : ∀ π ∈ B, π.Monic ∧ Irreducible π) :
    modelAvoid G B≤modelUpper G B k ∧
      modelUpper G B k-modelAvoid G B≤modelTail G B k := by
  let m := (∏ π ∈ B, π).natDegree
  let C := wideChart G m
  have hFit : m≤C.nx := by change m≤m+1-(natDegree (1:F[X])+0); simp
  have hI : C.I.Monic := monic_one
  have hP (L : Finset F[X]) (hL : L⊆B) :
      (𝔼 x, hitMask C L x)=∏ π ∈ L, hitWeight π G := by
    apply expect_hitMask C L hI
    · intro π hπ
      exact ⟨(hB π (hL hπ)).1,(hB π (hL hπ)).2,isCoprime_one_left⟩
    · exact (Polynomial.natDegree_le_of_dvd (prod_dvd_prod_of_subset L B id hL)
        (monic_prod_of_monic B id (fun π hπ => (hB π hπ).1)).ne_zero).trans hFit
  have hV : (𝔼 x, avoidMask C B x)=modelAvoid G B :=
    expect_off_endpoint_avoid C B hI
      (fun π hπ => ⟨(hB π hπ).1,(hB π hπ).2,isCoprime_one_left⟩) hFit
  have hU : (𝔼 x, rowUpper C B k x)=modelUpper G B k := by
    simp only [rowUpper,row_upper_eq_tests,modelUpper,expect_sum_comm]
    exact sum_congr rfl (fun L hL => by rw [← mul_expect,hP L (mem_upperTests.mp hL).1])
  have hE : (𝔼 x, rowTail C B k x)=modelTail G B k := by
    simp only [rowTail,row_tail_eq_tests,modelTail,expect_sum_comm]
    exact sum_congr rfl (fun L hL => hP L (mem_powersetCard.mp hL).1)
  have hLocal (x : C.XBox) :
      avoidMask C B x≤rowUpper C B k x ∧
        rowUpper C B k x-avoidMask C B x≤rowTail C B k x := by
    simpa only [local_avoid_eq,rowUpper,rowTail] using
      (OddTwin.Bonferroni.block_bounds (B.filter fun π => π∣C.P x*C.Q x).card k).2
  rw [← hV,← hU,← hE,← expect_sub_distrib]
  exact ⟨expect_le_expect (fun x _ => (hLocal x).1),expect_le_expect (fun x _ => (hLocal x).2)⟩

def blockUpper {ι : Type*} (C : Chart F p) (J : Finset ι)
    (B : ι → Finset F[X]) (k : ι → ℕ) (x : C.XBox) : ℝ :=
  ∏ i ∈ J, rowUpper C (B i) (k i) x

def blockTail {ι : Type*} [DecidableEq ι] (C : Chart F p) (J : Finset ι)
    (B : ι → Finset F[X]) (k : ι → ℕ) (x : C.XBox) : ℝ :=
  ∑ i ∈ J, rowTail C (B i) (k i) x * ∏ j ∈ J.erase i, rowUpper C (B j) (k j) x

omit [Fintype F] in
theorem block_bounds {ι : Type*} [DecidableEq ι] (C : Chart F p) (J : Finset ι)
    (B : ι → Finset F[X]) (k : ι → ℕ) (x : C.XBox)
    (hDisj : (↑J : Set ι).PairwiseDisjoint B) :
    avoidMask C (J.biUnion B) x ≤ blockUpper C J B k x ∧
      blockUpper C J B k x-avoidMask C (J.biUnion B) x≤blockTail C J B k x := by
  have hEq : avoidMask C (J.biUnion B) x=∏ i ∈ J, avoidMask C (B i) x := by
    rw [avoidMask_eq_prod,prod_biUnion hDisj]
    exact prod_congr rfl (fun i _ => (avoidMask_eq_prod C (B i) x).symm)
  have hh := OddTwin.Bonferroni.block_product_error J
    (fun i => (B i |>.filter (fun π => π∣C.P x*C.Q x)).card) k
  simp only [local_avoid_eq,← hEq] at hh
  exact ⟨sub_nonneg.mp hh.1,hh.2⟩

theorem expect_blockUpper {ι : Type*} (C : Chart F p) (J : Finset ι)
    (B : ι → Finset F[X]) (k D : ι → ℕ) (hI : C.I.Monic)
    (hDisj : (↑J : Set ι).PairwiseDisjoint B)
    (hPrime : ∀ i ∈ J, ∀ π ∈ B i, π.Monic ∧ Irreducible π ∧ IsCoprime C.I π)
    (hDeg : ∀ i ∈ J, ∀ π ∈ B i, π.natDegree≤D i)
    (hWidth : (∑ i ∈ J, (2*k i+1)*D i)≤C.nx) :
    (𝔼 x, blockUpper C J B k x)=∏ i ∈ J, modelUpper C.target (B i) (k i) := by
  unfold blockUpper modelUpper
  simp only [rowUpper,row_upper_eq_tests]
  exact expect_block_tests C J B (fun i => upperTests (B i) (k i))
    (fun _ L => (-1:ℝ)^L.card) (fun i => 2*k i+1) D hI hDisj hPrime hDeg
    (fun i _ L hL => ⟨(mem_upperTests.mp hL).1,(mem_upperTests.mp hL).2.trans (by omega)⟩) hWidth

theorem expect_blockTail {ι : Type*} [DecidableEq ι] (C : Chart F p) (J : Finset ι)
    (B : ι → Finset F[X]) (k D : ι → ℕ) (hI : C.I.Monic)
    (hDisj : (↑J : Set ι).PairwiseDisjoint B)
    (hPrime : ∀ i ∈ J, ∀ π ∈ B i, π.Monic ∧ Irreducible π ∧ IsCoprime C.I π)
    (hDeg : ∀ i ∈ J, ∀ π ∈ B i, π.natDegree≤D i)
    (hWidth : (∑ i ∈ J, (2*k i+1)*D i)≤C.nx) :
    (𝔼 x, blockTail C J B k x)=
      ∑ i ∈ J, modelTail C.target (B i) (k i)*∏ j ∈ J.erase i, modelUpper C.target (B j) (k j) := by
  simp only [blockTail,expect_sum_comm]
  apply sum_congr rfl
  intro i hi
  let T (j : ι) := if j=i then (B j).powersetCard (2*k j+1) else upperTests (B j) (k j)
  let c (j : ι) (L : Finset F[X]) := if j=i then (1:ℝ) else (-1:ℝ)^L.card
  have hT : ∀ j ∈ J, ∀ L ∈ T j, L⊆B j ∧ L.card≤2*k j+1 := by
    intro j _ L hL
    by_cases h : j=i
    · simp only [T,ite_eq_left h] at hL
      exact ⟨(mem_powersetCard.mp hL).1,(mem_powersetCard.mp hL).2.le⟩
    · simp only [T,ite_eq_right h] at hL
      exact ⟨(mem_upperTests.mp hL).1,(mem_upperTests.mp hL).2.trans (by omega)⟩
  have hLocal (x : C.XBox) :
      rowTail C (B i) (k i) x*(∏ j ∈ J.erase i, rowUpper C (B j) (k j) x)=
        ∏ j ∈ J, ∑ L ∈ T j, c j L*hitMask C L x := by
    rw [← mul_prod_erase J (fun j => ∑ L ∈ T j, c j L*hitMask C L x) hi]
    congr 1
    · simp only [T,c,ite_eq_left rfl,one_mul,rowTail,row_tail_eq_tests]
    · apply prod_congr rfl
      intro j hj
      have hn := (mem_erase.mp hj).1
      simp only [T,c,ite_eq_right hn,rowUpper,row_upper_eq_tests]
  simp only [hLocal]
  rw [expect_block_tests C J B T c (fun j => 2*k j+1) D hI hDisj hPrime hDeg hT hWidth,
    ← mul_prod_erase J (fun j => ∑ L ∈ T j, c j L*∏ π ∈ L, hitWeight π C.target) hi]
  congr 1
  · simp only [T,c,ite_eq_left rfl,one_mul,modelTail]
  · apply prod_congr rfl
    intro j hj
    have hn := (mem_erase.mp hj).1
    simp only [T,c,ite_eq_right hn,modelUpper]

/-- Actual rough survival differs from its full local model by at
most the checked short-product block tail. -/
theorem abs_avoid_sub_model_le {ι : Type*} [DecidableEq ι] (C : Chart F p) (J : Finset ι)
    (B : ι → Finset F[X]) (k D : ι → ℕ) (hI : C.I.Monic)
    (hDisj : (↑J : Set ι).PairwiseDisjoint B)
    (hPrime : ∀ i ∈ J, ∀ π ∈ B i, π.Monic ∧ Irreducible π ∧ IsCoprime C.I π)
    (hDeg : ∀ i ∈ J, ∀ π ∈ B i, π.natDegree≤D i)
    (hWidth : (∑ i ∈ J, (2*k i+1)*D i)≤C.nx) :
    |(𝔼 x, avoidMask C (J.biUnion B) x)-modelAvoid C.target (J.biUnion B)|≤
      ∑ i ∈ J, modelTail C.target (B i) (k i)*∏ j ∈ J.erase i, modelUpper C.target (B j) (k j) := by
  let v (i : ι) := modelAvoid C.target (B i)
  let u (i : ι) := modelUpper C.target (B i) (k i)
  let e (i : ι) := modelTail C.target (B i) (k i)
  let ρ := 𝔼 x, avoidMask C (J.biUnion B) x
  let U := ∏ i ∈ J, u i
  let V := ∏ i ∈ J, v i
  let E := ∑ i ∈ J, e i*∏ j ∈ J.erase i, u j
  have hV : modelAvoid C.target (J.biUnion B)=V := by
    exact prod_biUnion hDisj
  have hU : (𝔼 x, blockUpper C J B k x)=U :=
    expect_blockUpper C J B k D hI hDisj hPrime hDeg hWidth
  have hE : (𝔼 x, blockTail C J B k x)=E :=
    expect_blockTail C J B k D hI hDisj hPrime hDeg hWidth
  have h₁ : ρ≤U := by
    rw [← hU]
    exact expect_le_expect fun x _ => (block_bounds C J B k x hDisj).1
  have h₂ : U-ρ≤E := by
    rw [← hU,← hE,show ρ=𝔼 x, avoidMask C (J.biUnion B) x from rfl,← expect_sub_distrib]
    exact expect_le_expect fun x _ => (block_bounds C J B k x hDisj).2
  have hModel (i : ι) (hi : i ∈ J) : v i≤u i ∧ u i-v i≤e i :=
    modelBlock_bounds C.target (B i) (k i) (fun π hπ =>
      ⟨(hPrime i hi π hπ).1,(hPrime i hi π hπ).2.1⟩)
  have h₃ : 0≤U-V ∧ U-V≤E :=
    OddTwin.Bonferroni.product_bounds J v u e
      (fun i _ => prod_nonneg fun π _ => localSurvival_nonneg π C.target)
      (fun i hi => (hModel i hi).1) (fun i hi => (hModel i hi).2)
  rw [hV]
  change |ρ-V|≤E
  exact abs_le.mpr ⟨by linarith only [h₂,h₃.1],by linarith only [h₁,h₃.2]⟩

end

end OddTwin.DoubleEmptyShortBlockProfile
