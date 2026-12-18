module

public import OddTwin.Core.DoubleEmptyBoundedRoughCRT
public import OddTwin.Core.Bonferroni

import Mathlib.Tactic

/-! Exact transfer of short selected-product tests from the
uniform actual P chart to the independent one-prime model. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.MinimalPrimeStrip

namespace OddTwin.DoubleEmptyShortProductSieve

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

/-- Both endpoints enter each bad-prime event only once, even
when the prime divides the target. -/
def hitMask (C : Chart F p) (L : Finset F[X]) (x : C.XBox) : ℝ :=
  if ∀ π ∈ L, π∣C.P x*C.Q x then 1 else 0

def avoidMask (C : Chart F p) (L : Finset F[X]) (x : C.XBox) : ℝ :=
  if ∀ π ∈ L, ¬π∣C.P x*C.Q x then 1 else 0

def hitWeight (π G : F[X]) : ℝ := 1-localSurvival π G

omit [Fintype F] in
theorem hitMask_eq_prod (C : Chart F p) (L : Finset F[X]) (x : C.XBox) :
    hitMask C L x=∏ π ∈ L, hitMask C {π} x := by
  simp only [hitMask,mem_singleton,forall_eq]
  rw [prod_ite_zero,prod_const_one]

omit [Fintype F] in
theorem avoidMask_eq_prod (C : Chart F p) (L : Finset F[X]) (x : C.XBox) :
    avoidMask C L x=∏ π ∈ L, avoidMask C {π} x := by
  simp only [avoidMask,mem_singleton,forall_eq]
  rw [prod_ite_zero,prod_const_one]

omit [Fintype F] in
theorem hit_singleton_eq_one_sub (C : Chart F p) (π : F[X]) (x : C.XBox) :
    hitMask C {π} x=1-avoidMask C {π} x := by
  by_cases h : π∣C.P x*C.Q x <;> simp [hitMask,avoidMask,h]

/-- All selected primes hit the literal endpoint product with the
independent joint probability as soon as their one short product fits.
The full cutoff product is not used. -/
theorem expect_hitMask (C : Chart F p) (L : Finset F[X]) (hI : C.I.Monic)
    (hL : ∀ π ∈ L, π.Monic ∧ Irreducible π ∧ IsCoprime C.I π)
    (hFit : (∏ π ∈ L, π).natDegree≤C.nx) :
    (𝔼 x, hitMask C L x)=∏ π ∈ L, hitWeight π C.target := by
  have hp (S : Finset F[X]) (hS : S⊆L) :
      (𝔼 x, avoidMask C S x)=∏ π ∈ S, localSurvival π C.target :=
    expect_off_endpoint_avoid C S hI (fun π hπ => hL π (hS hπ))
      ((Polynomial.natDegree_le_of_dvd (prod_dvd_prod_of_subset S L id hS)
        (monic_prod_of_monic L id (fun π hπ => (hL π hπ).1)).ne_zero).trans hFit)
  have hE (x : C.XBox) : hitMask C L x =
      ∑ S ∈ L.powerset, (-1:ℝ)^S.card * avoidMask C S x := by
    rw [hitMask_eq_prod]
    simp only [hit_singleton_eq_one_sub]
    rw [prod_sub]
    apply sum_congr rfl
    intro S hS
    rw [prod_const_one,mul_one,avoidMask_eq_prod]
  simp only [hE,expect_sum_comm]
  unfold hitWeight
  rw [prod_sub]
  apply sum_congr rfl
  intro S hS
  rw [← mul_expect,hp S (mem_powerset.mp hS),prod_const_one,mul_one]

/-- A product of finite block tests has exactly the product of its
individual model means, if each possible selected union is short.
Each block can have its own finite family and signed coefficients. -/
theorem expect_block_tests (C : Chart F p) {ι : Type*} (J : Finset ι)
    (B : ι → Finset F[X]) (T : ι → Finset (Finset F[X]))
    (c : ι → Finset F[X] → ℝ) (r D : ι → ℕ)
    (hI : C.I.Monic) (hDisj : (↑J : Set ι).PairwiseDisjoint B)
    (hPrime : ∀ i ∈ J, ∀ π ∈ B i, π.Monic ∧ Irreducible π ∧ IsCoprime C.I π)
    (hDeg : ∀ i ∈ J, ∀ π ∈ B i, π.natDegree≤D i)
    (hT : ∀ i ∈ J, ∀ L ∈ T i, L⊆B i ∧ L.card≤r i)
    (hWidth : (∑ i ∈ J, r i*D i)≤C.nx) :
    (𝔼 x, ∏ i ∈ J, ∑ L ∈ T i, c i L*hitMask C L x) =
      ∏ i ∈ J, ∑ L ∈ T i, c i L*∏ π ∈ L, hitWeight π C.target := by
  calc
    _ = 𝔼 x, ∑ l ∈ J.pi T,
        ∏ i ∈ J.attach, c i.1 (l i.1 i.2)*hitMask C (l i.1 i.2) x := by
      exact expect_congr rfl (fun x _ => prod_sum J T (fun i L => c i L*hitMask C L x))
    _ = ∑ l ∈ J.pi T,
        𝔼 x, ∏ i ∈ J.attach, c i.1 (l i.1 i.2)*hitMask C (l i.1 i.2) x := expect_sum_comm _ _ _
    _ = _ := by
      rw [prod_sum]
      apply sum_congr rfl
      intro l hl
      let L (i : ↥J) := l i.1 i.2
      let W := J.attach.biUnion L
      have hL (i : ↥J) : L i ⊆ B i.1 ∧ (L i).card≤r i.1 :=
        hT i.1 i.2 _ (mem_pi.mp hl i.1 i.2)
      have hd : (↑J.attach : Set ↥J).PairwiseDisjoint L := by
        intro i _ j _ hne
        exact (hDisj i.2 j.2 (fun he => hne (Subtype.ext he))).mono (hL i).1 (hL j).1
      have hW (π : F[X]) (hπ : π∈W) :
          π.Monic ∧ Irreducible π ∧ IsCoprime C.I π := by
        obtain ⟨i,_,hπi⟩ := mem_biUnion.mp hπ
        exact hPrime i.1 i.2 π ((hL i).1 hπi)
      have hCap : (∏ π ∈ W, π).natDegree≤C.nx := by
        rw [natDegree_prod_of_monic W (fun π : F[X] => π) (fun π hπ => (hW π hπ).1)]
        change (∑ π ∈ J.attach.biUnion L, π.natDegree)≤_
        rw [sum_biUnion hd]
        calc
          _ ≤ ∑ i ∈ J.attach, r i.1*D i.1 := by
            apply sum_le_sum
            intro i _
            calc
              _ ≤ ∑ _π ∈ L i, D i.1 := sum_le_sum (fun π hπ => hDeg i.1 i.2 π ((hL i).1 hπ))
              _ = (L i).card*D i.1 := by simp
              _ ≤ r i.1*D i.1 := Nat.mul_le_mul_right _ (hL i).2
          _ = ∑ i ∈ J, r i*D i := sum_attach J (fun i => r i*D i)
          _ ≤ _ := hWidth
      have hMask (x : C.XBox) :
          (∏ i ∈ J.attach, hitMask C (L i) x)=hitMask C W x := by
        rw [hitMask_eq_prod C W,show W=J.attach.biUnion L from rfl,prod_biUnion hd]
        exact prod_congr rfl (fun i _ => hitMask_eq_prod C (L i) x)
      calc
        _ = 𝔼 x, (∏ i ∈ J.attach, c i.1 (L i))*hitMask C W x := by
          apply expect_congr rfl
          intro x _
          rw [prod_mul_distrib,hMask]
        _ = (∏ i ∈ J.attach, c i.1 (L i))*(∏ π ∈ W, hitWeight π C.target) := by
          rw [← mul_expect,expect_hitMask C W hI hW hCap]
        _ = _ := by
          rw [show W=J.attach.biUnion L from rfl,prod_biUnion hd,← prod_mul_distrib]

/-- The finite family of the actual even Bonferroni tests. -/
def upperTests {α : Type*} [DecidableEq α] (B : Finset α) (k : ℕ) : Finset (Finset α) :=
  B.powerset.filter (fun L => L.card≤2*k)

theorem mem_upperTests {α : Type*} [DecidableEq α] {B L : Finset α} {k : ℕ} :
    L∈upperTests B k ↔ L⊆B ∧ L.card≤2*k := by
  simp [upperTests]

private theorem upperTests_eq_biUnion {α : Type*} [DecidableEq α] (B : Finset α) (k : ℕ) :
    upperTests B k=(range (2*k+1)).biUnion B.powersetCard := by
  ext L
  rw [mem_upperTests,mem_biUnion]
  constructor
  · rintro ⟨hL,hk⟩
    exact ⟨L.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨hL,rfl⟩⟩
  · rintro ⟨n,hn,hL⟩
    obtain ⟨hS,he⟩ := mem_powersetCard.mp hL
    exact ⟨hS,by have := mem_range.mp hn; omega⟩

omit [Fintype F] in
theorem row_upper_eq_tests (C : Chart F p) (B : Finset F[X]) (k : ℕ) (x : C.XBox) :
    OddTwin.Bonferroni.upper (B.filter fun π => π∣C.P x*C.Q x).card k =
      ∑ L ∈ upperTests B k, (-1:ℝ)^L.card * hitMask C L x := by
  have hD : (↑(range (2*k+1)) : Set ℕ).PairwiseDisjoint B.powersetCard := by
    intro a _ b _ h
    exact disjoint_left.mpr (fun _ ha hb => h
      ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2))
  rw [upperTests_eq_biUnion,sum_biUnion hD,OddTwin.Bonferroni.upper_eq_subset_sum]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro L hL
  rw [(mem_powersetCard.mp hL).2]
  by_cases hx : ∀ π ∈ L, π∣C.P x*C.Q x <;> simp [hitMask,hx]

omit [Fintype F] in
theorem row_tail_eq_tests (C : Chart F p) (B : Finset F[X]) (k : ℕ) (x : C.XBox) :
    ((B.filter fun π => π∣C.P x*C.Q x).card.choose (2*k+1) : ℝ) =
      ∑ L ∈ B.powersetCard (2*k+1), hitMask C L x :=
  OddTwin.Bonferroni.choose_eq_subset_witness B (fun π => π∣C.P x*C.Q x) (2*k+1)

end

end OddTwin.DoubleEmptyShortProductSieve
