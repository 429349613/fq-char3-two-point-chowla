module

public import OddTwin.Core.Char3ConcreteUnsigned
public import OddTwin.Core.HayesWeilRHAll
public import OddTwin.Core.PolynomialPrimeLower
public import OddTwin.Core.PrimeJetRangeLower

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Unconditional Characteristic-Three Field #8 (`unsigned_vanish`) Closure and Peeling Obstruction Analysis

This module delivers the unconditional, zero-hypothesis closure of Field #8
(`ConcreteChar3AnalyticCore.unsigned_vanish`) directly on `RoughDiscrepancy.directedRoughDiscrepancy`
(`tagDDir F`) for EVERY finite field `F` with `3 ≤ |F|` (in particular every characteristic-3 finite
field `𝔽_{3^a}`), together with formal non-span counterexamples diagnosing the exact wrapper
obstructions in `Char3ConcreteUnsigned.ConcretePeelingCert`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs.Char3
open OddTwin.Char3ClosureAssembly OddTwin.RoughDiscrepancy
open OddTwin.Char3UnsignedAndGrid OddTwin.Char3SingleRowAndReflection
open OddTwin.Char3ConcreteUnsigned OddTwin.PolynomialPrimeLower
open OddTwin.ExactIdentities (factorProduct)
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments
open OddTwin.PrimeJetFixedClass OddTwin.PrimeJetProgressionLower
open OddTwin.PrimeJetRangeLower OddTwin.HayesWeilRHAll
open OddTwin.DoubleEmptyDyadicRoughSieve OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptyShortProductSieve
open OddTwin.DoubleEmptyShortBlockProfile

namespace OddTwin.Char3UnsignedClosure

noncomputable section

/-! ## Section 1: Partition-Weight Recurrence, `Λ_n` Bounds & Elementary Prime/Singular Tail Bounds -/

section PartitionWeightBounds

/-- Cycle-index partition weight `w(m) = ∏_{j ∈ m} 1 / (j^{m_j} * m_j!)` without the leading `n`. -/
def partitionWeight (m : Multiset ℕ) : ℝ :=
  ∏ j ∈ m.toFinset, ((j : ℝ) ^ (m.count j) * (Nat.factorial (m.count j) : ℝ))⁻¹

theorem lambdaWeight_eq_mul_partitionWeight (n : ℕ) (m : Nat.Partition n) :
    lambdaWeight n m = (n : ℝ) * partitionWeight m.parts := rfl

theorem partitionWeight_nonneg (m : Multiset ℕ) : 0 ≤ partitionWeight m :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem partitionWeight_zero : partitionWeight (0 : Multiset ℕ) = 1 := by
  simp [partitionWeight]

/-- Total `y`-rough cycle-index mass `R(k, y) = ∑_{m ∈ roughPartitions k y} w(m)`. -/
def roughMass (k y : ℕ) : ℝ :=
  ∑ m ∈ roughPartitions k y, partitionWeight m.parts

theorem roughMass_nonneg (k y : ℕ) : 0 ≤ roughMass k y :=
  Finset.sum_nonneg fun m _ => partitionWeight_nonneg m.parts

theorem roughMass_zero (y : ℕ) : roughMass 0 y = 1 := by
  unfold roughMass
  have hpart : roughPartitions 0 y = {⟨0, fun hi => by simp at hi, by simp⟩} := by
    ext m
    simp only [mem_roughPartitions, mem_singleton]
    constructor
    · intro _
      have hsum : m.parts.sum = 0 := m.parts_sum
      have h0 : m.parts = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < j := m.parts_pos hj
        have hle : j ≤ m.parts.sum := Multiset.le_sum_of_mem hj
        omega
      exact Nat.Partition.ext h0
    · rintro rfl j hj
      simp at hj
  rw [hpart, Finset.sum_singleton]
  exact partitionWeight_zero

theorem roughMass_eq_zero_of_pos_le {k y : ℕ} (hk0 : 0 < k) (hky : k ≤ y) :
    roughMass k y = 0 := by
  unfold roughMass
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  have hne : m.parts ≠ 0 := by
    intro h0
    have hs := m.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hne
  have hgt : y < j := mem_roughPartitions.mp hm j hj
  have hle : j ≤ k := m.parts_sum ▸ Multiset.le_sum_of_mem hj
  omega

/-- Removing one copy of `j ∈ m` multiplies `partitionWeight m` by `j * m.count j`. -/
theorem mul_partitionWeight_eq_erase {m : Multiset ℕ} {j : ℕ} (hj : j ∈ m) (hj0 : 0 < j) :
    (j : ℝ) * (m.count j : ℝ) * partitionWeight m = partitionWeight (m.erase j) := by
  have hcpos : 0 < m.count j := Multiset.count_pos.mpr hj
  have hjmem : j ∈ m.toFinset := Multiset.mem_toFinset.mpr hj
  have hne_count : ∀ i, i ≠ j → (m.erase j).count i = m.count i :=
    fun i hi => Multiset.count_erase_of_ne hi m
  have hj_count : (m.erase j).count j = m.count j - 1 := Multiset.count_erase_self j m
  have hsplit : partitionWeight m =
      ((j : ℝ) ^ (m.count j) * (Nat.factorial (m.count j) : ℝ))⁻¹ *
        ∏ i ∈ m.toFinset.erase j, ((i : ℝ) ^ (m.count i) * (Nat.factorial (m.count i) : ℝ))⁻¹ := by
    unfold partitionWeight
    rw [← Finset.mul_prod_erase _ _ hjmem]
  have hfac : (j : ℝ) * (m.count j : ℝ) *
      ((j : ℝ) ^ (m.count j) * (Nat.factorial (m.count j) : ℝ))⁻¹ =
      ((j : ℝ) ^ (m.count j - 1) * (Nat.factorial (m.count j - 1) : ℝ))⁻¹ := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hcpos.ne'
    rw [hc, Nat.succ_sub_one, pow_succ, Nat.factorial_succ]
    have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0.ne'
    have hcR : ((c + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
    have hfacR : (Nat.factorial c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    push_cast
    field_simp
  rw [hsplit, ← mul_assoc, hfac]
  by_cases h1 : m.count j = 1
  · have hnot : j ∉ m.erase j := by
      rw [← Multiset.count_pos, hj_count, h1]
      omega
    have htf : (m.erase j).toFinset = m.toFinset.erase j := by
      ext i
      simp only [Multiset.mem_toFinset, mem_erase]
      by_cases hij : i = j
      · subst hij; simp [hnot]
      · simp [hij, Multiset.mem_erase_of_ne hij]
    rw [h1]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul]
    unfold partitionWeight
    rw [htf]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hne_count i (mem_erase.mp hi).1]
  · have hgt1 : 1 < m.count j := by omega
    have hmem' : j ∈ m.erase j := by
      rw [← Multiset.count_pos, hj_count]
      omega
    have htf : (m.erase j).toFinset = m.toFinset := by
      ext i
      simp only [Multiset.mem_toFinset]
      by_cases hij : i = j
      · subst hij; simp [hj, hmem']
      · exact ⟨fun h => Multiset.mem_of_mem_erase h, fun h => (Multiset.mem_erase_of_ne hij).mpr h⟩
    unfold partitionWeight
    rw [htf, ← Finset.mul_prod_erase _ _ hjmem, hj_count]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hne_count i (mem_erase.mp hi).1]

/-- Exact Buchstab-style recurrence for `y`-rough partition weights:
`k * R(k, y) = ∑_{d < k - y} R(d, y)` for every `y < k`. -/
theorem mul_roughMass_eq_sum {k y : ℕ} (hyk : y < k) :
    (k : ℝ) * roughMass k y = ∑ d ∈ range (k - y), roughMass d y := by
  unfold roughMass
  rw [Finset.mul_sum]
  have hLHS :
      (∑ m ∈ roughPartitions k y, (k : ℝ) * partitionWeight m.parts) =
        ∑ m ∈ roughPartitions k y,
          ∑ j ∈ m.parts.toFinset, partitionWeight (m.parts.erase j) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsum : (k : ℝ) = ∑ j ∈ m.parts.toFinset, (j : ℝ) * (m.parts.count j : ℝ) := by
      have hn : k = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
        calc
          k = m.parts.sum := m.parts_sum.symm
          _ = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
              simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts)
      calc
        (k : ℝ) = ((∑ j ∈ m.parts.toFinset, m.parts.count j * j : ℕ) : ℝ) := by exact_mod_cast hn
        _ = ∑ j ∈ m.parts.toFinset, (j : ℝ) * (m.parts.count j : ℝ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∈ m.parts := Multiset.mem_toFinset.mp hj
    exact mul_partitionWeight_eq_erase hj' (m.parts_pos hj')
  rw [hLHS]
  let S₁ : Finset (Σ _ : Nat.Partition k, ℕ) :=
    (roughPartitions k y).sigma (fun m => m.parts.toFinset)
  let S₂ : Finset (Σ d : ℕ, Nat.Partition d) :=
    (range (k - y)).sigma (fun d => roughPartitions d y)
  have h1 : (∑ m ∈ roughPartitions k y, ∑ j ∈ m.parts.toFinset, partitionWeight (m.parts.erase j)) =
      ∑ z ∈ S₁, partitionWeight (z.1.parts.erase z.2) := by
    rw [Finset.sum_sigma]
  have h2 : (∑ d ∈ range (k - y), ∑ m ∈ roughPartitions d y, partitionWeight m.parts) =
      ∑ z ∈ S₂, partitionWeight z.2.parts := by
    rw [Finset.sum_sigma]
  rw [h1, h2]
  let toFun (z : Σ _ : Nat.Partition k, ℕ) : Σ d : ℕ, Nat.Partition d :=
    if hmem : z.2 ∈ z.1.parts then
      ⟨k - z.2, ⟨z.1.parts.erase z.2,
        fun hi => z.1.parts_pos (Multiset.mem_of_mem_erase hi),
        by
          have hadd := congrArg Multiset.sum (Multiset.cons_erase hmem)
          rw [Multiset.sum_cons, z.1.parts_sum] at hadd
          omega⟩⟩
    else ⟨0, ⟨0, fun hi => by simp at hi, by simp⟩⟩
  let invFun (z : Σ d : ℕ, Nat.Partition d) : Σ _ : Nat.Partition k, ℕ :=
    if hd : z.1 < k then
      ⟨⟨(k - z.1) ::ₘ z.2.parts,
        fun {i} hi => by
          rcases Multiset.mem_cons.mp hi with rfl | hi'
          · omega
          · exact z.2.parts_pos hi',
        by
          rw [Multiset.sum_cons, z.2.parts_sum]
          omega⟩, k - z.1⟩
    else ⟨Nat.Partition.indiscrete k, k⟩
  refine Finset.sum_nbij' toFun invFun
    (fun z hz => by
      obtain ⟨hm, hj⟩ := Finset.mem_sigma.mp hz
      have hmem : z.2 ∈ z.1.parts := Multiset.mem_toFinset.mp hj
      have hgt : y < z.2 := mem_roughPartitions.mp hm z.2 hmem
      have hle : z.2 ≤ k := (Multiset.le_sum_of_mem hmem).trans_eq z.1.parts_sum
      dsimp only [toFun]
      rw [dite_eq_left hmem]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show k - z.2 < k - y by omega), ?_⟩
      rw [mem_roughPartitions]
      intro i hi
      exact mem_roughPartitions.mp hm i (Multiset.mem_of_mem_erase hi))
    (fun z hz => by
      obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hz
      have hdlt : z.1 < k - y := Finset.mem_range.mp hd
      have hdk : z.1 < k := by omega
      dsimp only [invFun]
      rw [dite_eq_left hdk]
      refine Finset.mem_sigma.mpr ⟨?_, Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _)⟩
      rw [mem_roughPartitions]
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi'
      · omega
      · exact mem_roughPartitions.mp hm i hi')
    (fun z hz => by
      obtain ⟨hm, hj⟩ := Finset.mem_sigma.mp hz
      have hmem : z.2 ∈ z.1.parts := Multiset.mem_toFinset.mp hj
      have hpos : 0 < z.2 := z.1.parts_pos hmem
      have hle : z.2 ≤ k := (Multiset.le_sum_of_mem hmem).trans_eq z.1.parts_sum
      have hklt : k - z.2 < k := by omega
      have hksub : k - (k - z.2) = z.2 := Nat.sub_sub_self hle
      dsimp only [toFun, invFun]
      rw [dite_eq_left hmem, dite_eq_left hklt]
      refine Sigma.ext ?_ (heq_of_eq hksub)
      ext
      simp only [hksub, Multiset.cons_erase hmem])
    (fun z hz => by
      obtain ⟨hd, _⟩ := Finset.mem_sigma.mp hz
      have hdlt : z.1 < k - y := Finset.mem_range.mp hd
      have hdk : z.1 < k := by omega
      have hmem : k - z.1 ∈ (k - z.1) ::ₘ z.2.parts := Multiset.mem_cons_self _ _
      have hksub : k - (k - z.1) = z.1 := by omega
      dsimp only [toFun, invFun]
      rw [dite_eq_left hdk, dite_eq_left hmem]
      rcases z with ⟨d, m⟩
      dsimp only at hksub ⊢
      refine Sigma.ext hksub ?_
      have hpart : ∀ (a b : ℕ) (h : a = b) (p : Nat.Partition a) (q : Nat.Partition b),
          p.parts = q.parts → HEq p q := by
        rintro a _ rfl p q hpq
        exact heq_of_eq (Nat.Partition.ext hpq)
      exact hpart (k - (k - d)) d hksub _ m (Multiset.erase_cons_head _ _))
    (fun z hz => by
      obtain ⟨_, hj⟩ := Finset.mem_sigma.mp hz
      have hmem : z.2 ∈ z.1.parts := Multiset.mem_toFinset.mp hj
      dsimp only [toFun]
      rw [dite_eq_left hmem])

/-- **Uniform Elementary Bound on `y`-Rough Partition Mass**:
For EVERY `k ≥ 1` and EVERY `y : ℕ`, `roughMass k y ≤ 1 / (y + 1)`. -/
theorem roughMass_le_inv_succ (y : ℕ) :
    ∀ k : ℕ, 1 ≤ k → roughMass k y ≤ ((y : ℝ) + 1)⁻¹ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1
    by_cases hky : k ≤ y
    · rw [roughMass_eq_zero_of_pos_le (by omega) hky]
      positivity
    · have hyk : y < k := by omega
      have hrec := mul_roughMass_eq_sum hyk
      have hsum_le : (∑ d ∈ range (k - y), roughMass d y) ≤ (k : ℝ) * ((y : ℝ) + 1)⁻¹ := by
        have h0mem : 0 ∈ range (k - y) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0mem, roughMass_zero]
        have hrest :
            (∑ d ∈ (range (k - y)).erase 0, roughMass d y) ≤
              (((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ)) * ((y : ℝ) + 1)⁻¹ := by
          have hsub :
              (∑ d ∈ (range (k - y)).erase 0, roughMass d y) =
                ∑ d ∈ Finset.Ico (y + 1) (k - y), roughMass d y := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro d hd
              have h1 := (Finset.mem_Ico.mp hd).1
              have h2 := (Finset.mem_Ico.mp hd).2
              exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr h2⟩
            · intro d hd hnot
              have hne0 := (Finset.mem_erase.mp hd).1
              have hlt := Finset.mem_range.mp (Finset.mem_erase.mp hd).2
              have hle : d ≤ y := by
                by_contra hgt
                exact hnot (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
              exact roughMass_eq_zero_of_pos_le (by omega) hle
          rw [hsub]
          calc
            (∑ d ∈ Finset.Ico (y + 1) (k - y), roughMass d y)
              ≤ ∑ _d ∈ Finset.Ico (y + 1) (k - y), ((y : ℝ) + 1)⁻¹ := by
                refine Finset.sum_le_sum fun d hd => ?_
                have h1 := (Finset.mem_Ico.mp hd).1
                have h2 := (Finset.mem_Ico.mp hd).2
                exact ih d (by omega) (by omega)
            _ = ((Finset.Ico (y + 1) (k - y)).card : ℝ) * ((y : ℝ) + 1)⁻¹ := by simp
            _ = (((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ)) * ((y : ℝ) + 1)⁻¹ := by
                congr 2
                rw [Nat.card_Ico]
                omega
        have hcard_le : (1 : ℝ) + ((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ) * ((y : ℝ) + 1)⁻¹ ≤
            (k : ℝ) * ((y : ℝ) + 1)⁻¹ := by
          have hy1 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
          rw [← mul_le_mul_iff_right₀ hy1]
          have heq1 : ((y : ℝ) + 1) * (1 + ((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ) * ((y : ℝ) + 1)⁻¹) =
              ((y : ℝ) + 1) + ((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ) := by
            field_simp
          have heq2 : ((y : ℝ) + 1) * ((k : ℝ) * ((y : ℝ) + 1)⁻¹) = (k : ℝ) := by
            field_simp
          rw [heq1, heq2]
          have hnat : y + 1 + (k - y - 1 - min y (k - y - 1)) ≤ k := by omega
          exact_mod_cast hnat
        linarith
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith

/-- Product of binomial coefficients `∏_{j ∈ m} C(m_j, e_j)` for a sub-multiset `e ≤ m`. -/
def multisetChoose (m e : Multiset ℕ) : ℕ :=
  ∏ j ∈ m.toFinset, (m.count j).choose (e.count j)

/-- Exact identity `C(m, e) * partitionWeight m = partitionWeight e * partitionWeight (m - e)`
for every sub-multiset `e ≤ m`. -/
theorem multisetChoose_mul_partitionWeight {m e : Multiset ℕ} (he : e ≤ m) :
    (multisetChoose m e : ℝ) * partitionWeight m =
      partitionWeight e * partitionWeight (m - e) := by
  have hcount : ∀ j, e.count j + (m - e).count j = m.count j := fun j => by
    rw [Multiset.count_sub]
    have hle := Multiset.count_le_of_le j he
    omega
  have hsubE : e.toFinset ⊆ m.toFinset := fun j hj =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le he (Multiset.mem_toFinset.mp hj))
  have hsubF : (m - e).toFinset ⊆ m.toFinset := fun j hj =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self m e) (Multiset.mem_toFinset.mp hj))
  have hpe : partitionWeight e =
      ∏ j ∈ m.toFinset, ((j : ℝ) ^ (e.count j) * (Nat.factorial (e.count j) : ℝ))⁻¹ := by
    unfold partitionWeight
    refine Finset.prod_subset hsubE fun j _ hnot => ?_
    have hc : e.count j = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hnot)
    simp [hc]
  have hpf : partitionWeight (m - e) =
      ∏ j ∈ m.toFinset, ((j : ℝ) ^ ((m - e).count j) * (Nat.factorial ((m - e).count j) : ℝ))⁻¹ := by
    unfold partitionWeight
    refine Finset.prod_subset hsubF fun j _ hnot => ?_
    have hc : (m - e).count j = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hnot)
    simp [hc]
  rw [hpe, hpf, ← Finset.prod_mul_distrib]
  unfold multisetChoose partitionWeight
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hcj := hcount j
  have hle := Multiset.count_le_of_le j he
  have hbin : ((m.count j).choose (e.count j) : ℝ) * (Nat.factorial (e.count j) : ℝ) *
      (Nat.factorial ((m - e).count j) : ℝ) = (Nat.factorial (m.count j) : ℝ) := by
    have hN := Nat.choose_mul_factorial_mul_factorial hle
    rw [Multiset.count_sub]
    exact_mod_cast hN
  have hf1 : (Nat.factorial (e.count j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (Nat.factorial ((m - e).count j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm : (Nat.factorial (m.count j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases hj0 : (j : ℝ) = 0
  · rw [hj0]
    rcases Nat.eq_zero_or_pos (m.count j) with hm0 | hmpos
    · have he0 : e.count j = 0 := by omega
      have hf0 : (m - e).count j = 0 := by omega
      simp [hm0, he0, hf0]
    · rw [zero_pow hmpos.ne']
      rcases Nat.eq_zero_or_pos (e.count j) with he0 | hepos
      · have hfpos : 0 < (m - e).count j := by omega
        rw [zero_pow hfpos.ne']
        simp [he0]
      · rw [zero_pow hepos.ne']
        simp
  · have hpow_eq : (j : ℝ) ^ (m.count j) = (j : ℝ) ^ (e.count j) * (j : ℝ) ^ ((m - e).count j) := by
      rw [← hcj, pow_add]
    have hpow1 : (j : ℝ) ^ e.count j ≠ 0 := pow_ne_zero _ hj0
    have hpow2 : (j : ℝ) ^ (m - e).count j ≠ 0 := pow_ne_zero _ hj0
    have hch_ne : ((m.count j).choose (e.count j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    rw [hpow_eq, ← hbin]
    field_simp

/-- Number of subsets of `partLabels m` having degree multiset `e` equals `multisetChoose m e`. -/
theorem card_subsets_with_multiset (m e : Multiset ℕ) (he : e ≤ m) :
    ((Finset.univ : Finset (Finset ↥(partLabels m))).filter
      fun s => (s.val.map fun x => x.1.1) = e).card = multisetChoose m e := by
  let S (j : ℕ) := (partLabels m).filter fun x => x.1 = j
  have hcardS (j : ℕ) : (S j).card = m.count j := card_partLabels_degree_eq_count m j
  let Φ (s : Finset ↥(partLabels m)) : ∀ j : ↥m.toFinset, Finset (ℕ × ℕ) :=
    fun j => (s.map ⟨Subtype.val, Subtype.val_injective⟩).filter fun x => x.1 = j.1
  let Target := ∀ j : ↥m.toFinset, ↥((S j.1).powersetCard (e.count j.1))
  let Fset := (Finset.univ : Finset (Finset ↥(partLabels m))).filter
    fun s => (s.val.map fun x => x.1.1) = e
  have hUsub_aux : ∀ (f : Target),
      (Finset.univ.biUnion fun j : ↥m.toFinset => (f j).1) ⊆ partLabels m := by
    intro f x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).2).1 hxj)).1
  have hEquiv : ↥Fset ≃ Target := {
    toFun := fun ⟨s, hs⟩ j => ⟨Φ s j, by
      have hmap : (s.val.map fun x => x.1.1) = e := (Finset.mem_filter.mp hs).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx1
        exact Finset.mem_filter.mpr ⟨y.2, hx2⟩
      · have hcnt : (Φ s j).card = (s.val.map fun x => x.1.1).count j.1 := by
          rw [Multiset.count_map]
          change (Φ s j).val.card = _
          dsimp only [Φ]
          rw [Finset.filter_val, Finset.map_val, Multiset.filter_map, Multiset.card_map]
          congr 1
          exact Multiset.filter_congr fun _ _ => eq_comm
        rw [hcnt, hmap]⟩
    invFun := fun f =>
      let U : Finset (ℕ × ℕ) := Finset.univ.biUnion fun j : ↥m.toFinset => (f j).1
      let s : Finset ↥(partLabels m) := U.attach.map
        ⟨fun (x : ↥U) => (⟨x.1, hUsub_aux f x.2⟩ : ↥(partLabels m)),
          fun a b h => Subtype.ext (congrArg (fun z : ↥(partLabels m) => z.1) h)⟩
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext d
        rw [Multiset.count_map]
        have hs_val : s.val.map (fun x : ↥(partLabels m) => x.1) = U.val := by
          dsimp only [s]
          rw [Finset.map_val, Multiset.map_map]
          change (U.attach.val.map Subtype.val) = U.val
          rw [Finset.attach_val, Multiset.attach_map_val]
        have hstep : (Multiset.filter (fun a : ↥(partLabels m) => d = a.1.1) s.val).card =
            (U.filter fun x => x.1 = d).card := by
          have h1 : (Multiset.filter (fun a : ↥(partLabels m) => d = a.1.1) s.val).card =
              (Multiset.filter (fun x : ℕ × ℕ => x.1 = d) (s.val.map Subtype.val)).card := by
            rw [Multiset.filter_map, Multiset.card_map]
            congr 1
            exact Multiset.filter_congr fun _ _ => eq_comm
          rw [h1, hs_val]
          rfl
        rw [hstep]
        by_cases hd : d ∈ m.toFinset
        · have hUf : U.filter (fun x => x.1 = d) = (f ⟨d, hd⟩).1 := by
            ext x
            simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨j, hxj⟩, hxd⟩
              have hj : x.1 = j.1 :=
                (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).2).1 hxj)).2
              have hjeq : j = ⟨d, hd⟩ := Subtype.ext (hj.symm.trans hxd)
              exact hjeq ▸ hxj
            · intro hxd
              exact ⟨⟨⟨d, hd⟩, hxd⟩,
                (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f ⟨d, hd⟩).2).1 hxd)).2⟩
          rw [hUf, (Finset.mem_powersetCard.mp (f ⟨d, hd⟩).2).2]
        · have hUf : U.filter (fun x => x.1 = d) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx hxd
            obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
            have hj := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).2).1 hxj)).2
            exact hd (hxd ▸ hj.symm ▸ j.2)
          have hnot_e : d ∉ e := fun h => hd (Multiset.mem_toFinset.mpr (Multiset.mem_of_le he h))
          rw [hUf, Finset.card_empty, Multiset.count_eq_zero_of_notMem hnot_e]⟩⟩
    left_inv := fun ⟨s, _⟩ => by
      apply Subtype.ext
      ext ⟨x, hx⟩
      constructor
      · intro hmem
        obtain ⟨⟨z, hzU⟩, _, hzx⟩ := Finset.mem_map.mp hmem
        have hzx' : z = x := congrArg Subtype.val hzx
        subst hzx'
        obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hzU
        have hz1 := (Finset.mem_filter.mp hzj).1
        obtain ⟨y, hy, hyz⟩ := Finset.mem_map.mp hz1
        have hyx : y = ⟨z, hx⟩ := Subtype.ext hyz
        exact hyx ▸ hy
      · intro hxs
        have hj : x.1 ∈ m.toFinset := Multiset.mem_toFinset.mpr (mem_partLabels.mp hx).1
        have hxU : x ∈ Finset.univ.biUnion (fun j : ↥m.toFinset => Φ s j) :=
          Finset.mem_biUnion.mpr ⟨⟨x.1, hj⟩, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨⟨x, hx⟩, hxs, rfl⟩, rfl⟩⟩
        exact Finset.mem_map.mpr ⟨⟨x, hxU⟩, Finset.mem_attach _ _, rfl⟩
    right_inv := fun f => by
      funext j
      apply Subtype.ext
      ext x
      constructor
      · intro hmem
        obtain ⟨hmap, hxj⟩ := Finset.mem_filter.mp hmem
        obtain ⟨⟨y, hy⟩, hy_mem, hxy⟩ := Finset.mem_map.mp hmap
        subst hxy
        obtain ⟨⟨z, hzU⟩, _, hzy⟩ := Finset.mem_map.mp hy_mem
        have hzy' : z = y := congrArg Subtype.val hzy
        subst hzy'
        obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hzU
        have hk : z.1 = k.1 :=
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f k).2).1 hzk)).2
        have hkj : k = j := Subtype.ext (hk.symm.trans hxj)
        exact hkj ▸ hzk
      · intro hxj
        have hxm := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).2).1 hxj)
        have hxU : x ∈ Finset.univ.biUnion (fun k : ↥m.toFinset => (f k).1) :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨⟨x, hxm.1⟩, ?_, rfl⟩, hxm.2⟩
        exact Finset.mem_map.mpr ⟨⟨x, hxU⟩, Finset.mem_attach _ _, rfl⟩ }
  rw [← Fintype.card_coe, Fintype.card_congr hEquiv]
  change Fintype.card (∀ j : ↥m.toFinset, ↥((S j.1).powersetCard (e.count j.1))) = _
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_powersetCard, hcardS]
  unfold multisetChoose
  rw [← Finset.prod_attach m.toFinset (fun j => (m.count j).choose (e.count j))]
  rfl

/-- Exact convolution identity for `2^{m.card}` under the `y`-rough partition weight:
`∑_{m ∈ roughPartitions n y} w(m) * 2^{m.parts.card} = ∑_{k=0}^n R(k, y) * R(n - k, y)`. -/
theorem sum_partitionWeight_mul_two_pow (n y : ℕ) :
    (∑ m ∈ roughPartitions n y, partitionWeight m.parts * (2 : ℝ) ^ m.parts.card) =
      ∑ k ∈ range (n + 1), roughMass k y * roughMass (n - k) y := by
  let S : Finset (Σ k : ℕ, Nat.Partition k × Nat.Partition (n - k)) :=
    (range (n + 1)).sigma fun k => roughPartitions k y ×ˢ roughPartitions (n - k) y
  have hRHS : (∑ k ∈ range (n + 1), roughMass k y * roughMass (n - k) y) =
      ∑ z ∈ S, partitionWeight z.2.1.parts * partitionWeight z.2.2.parts := by
    unfold roughMass
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hRHS]
  have hLHS :
      (∑ m ∈ roughPartitions n y, partitionWeight m.parts * (2 : ℝ) ^ m.parts.card) =
        ∑ m ∈ roughPartitions n y,
          ∑ s : Finset ↥(partLabels m.parts), partitionWeight m.parts := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
      card_partLabels, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  rw [hLHS]
  let mkPart (z : Σ k : ℕ, Nat.Partition k × Nat.Partition (n - k)) (hk : z.1 ≤ n) :
      Nat.Partition n :=
    ⟨z.2.1.parts + z.2.2.parts,
      fun hi => by
        rcases Multiset.mem_add.mp hi with h1 | h2
        · exact z.2.1.parts_pos h1
        · exact z.2.2.parts_pos h2,
      by rw [Multiset.sum_add, z.2.1.parts_sum, z.2.2.parts_sum]; omega⟩
  let fiber (z : Σ k : ℕ, Nat.Partition k × Nat.Partition (n - k)) :
      Finset (Σ m : Nat.Partition n, Finset ↥(partLabels m.parts)) :=
    if hk : z.1 ≤ n then
      let m := mkPart z hk
      ((Finset.univ : Finset (Finset ↥(partLabels m.parts))).filter
        fun s => (s.val.map fun x => x.1.1) = z.2.1.parts).map
        (Function.Embedding.sigmaMk m)
    else ∅
  have hstep :
      (∑ z ∈ S, partitionWeight z.2.1.parts * partitionWeight z.2.2.parts) =
        ∑ z ∈ S, ∑ p ∈ fiber z, partitionWeight p.1.parts := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hk : z.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hz).1)
    dsimp only [fiber]
    rw [dite_eq_left hk, Finset.sum_map]
    simp only [Function.Embedding.sigmaMk_apply, Finset.sum_const, nsmul_eq_mul]
    let m := mkPart z hk
    have hle : z.2.1.parts ≤ m.parts := Multiset.le_add_right _ _
    have hsub : m.parts - z.2.1.parts = z.2.2.parts := by
      ext a
      change (z.2.1.parts + z.2.2.parts - z.2.1.parts).count a = z.2.2.parts.count a
      rw [Multiset.count_sub, Multiset.count_add]
      omega
    rw [card_subsets_with_multiset m.parts z.2.1.parts hle,
      multisetChoose_mul_partitionWeight hle, hsub]
  rw [hstep, ← Finset.sum_biUnion]
  · have hLHS2 :
        (∑ m ∈ roughPartitions n y, ∑ s : Finset ↥(partLabels m.parts), partitionWeight m.parts) =
          ∑ p ∈ (roughPartitions n y).sigma
              (fun m => (Finset.univ : Finset (Finset ↥(partLabels m.parts)))),
            partitionWeight p.1.parts := by
      rw [Finset.sum_sigma]
    rw [hLHS2]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨m, s⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_biUnion, S, Finset.mem_product]
    constructor
    · intro hm
      let e : Multiset ℕ := s.val.map fun x => x.1.1
      have he_le : e ≤ m.parts := by
        rw [Multiset.le_iff_count]
        intro d
        have hcnt : e.count d = (s.filter fun x => x.1.1 = d).card := by
          dsimp only [e]
          rw [Multiset.count_map]
          change _ = (s.filter fun x => x.1.1 = d).val.card
          rw [Finset.filter_val]
          congr 1
          exact Multiset.filter_congr fun _ _ => eq_comm
        rw [hcnt]
        calc
          (s.filter fun x => x.1.1 = d).card
            ≤ ((partLabels m.parts).filter fun x => x.1 = d).card := by
              let f : ↥(partLabels m.parts) → ℕ × ℕ := Subtype.val
              have hsub : (s.filter fun x => x.1.1 = d).map ⟨f, Subtype.val_injective⟩ ⊆
                  (partLabels m.parts).filter fun x => x.1 = d := by
                intro x hx
                obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
                exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
              simpa [Finset.card_map] using Finset.card_le_card hsub
          _ = m.parts.count d := card_partLabels_degree_eq_count m.parts d
      let k := e.sum
      have hadd_e : e + (m.parts - e) = m.parts := by
        rw [add_comm, Multiset.sub_add_cancel he_le]
      have hk : k ≤ n := by
        have hs := congrArg Multiset.sum hadd_e
        rw [Multiset.sum_add, m.parts_sum] at hs
        dsimp only [k]; omega
      let p1 : Nat.Partition k := ⟨e, fun hi => m.parts_pos (Multiset.mem_of_le he_le hi), rfl⟩
      let p2 : Nat.Partition (n - k) :=
        ⟨m.parts - e,
          fun hi => m.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
          by
            have hs := congrArg Multiset.sum hadd_e
            rw [Multiset.sum_add, m.parts_sum] at hs
            dsimp only [k]
            omega⟩
      refine ⟨⟨k, p1, p2⟩, ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_, ?_⟩, ?_⟩
      · rw [mem_roughPartitions]
        intro i hi
        exact mem_roughPartitions.mp hm i (Multiset.mem_of_le he_le hi)
      · rw [mem_roughPartitions]
        intro i hi
        exact mem_roughPartitions.mp hm i (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
      · dsimp only [fiber]
        rw [dite_eq_left hk]
        have hmEq : mkPart ⟨k, p1, p2⟩ hk = m := Nat.Partition.ext hadd_e
        have hmem_cast : ∀ (m' : Nat.Partition n) (heq : m' = m)
            (t : Finset ↥(partLabels m.parts)),
            (t.val.map fun x => x.1.1) = p1.parts →
            (⟨m, t⟩ : Σ q : Nat.Partition n, Finset ↥(partLabels q.parts)) ∈
              ((Finset.univ : Finset (Finset ↥(partLabels m'.parts))).filter
                fun s => (s.val.map fun x => x.1.1) = p1.parts).map
                (Function.Embedding.sigmaMk m') := by
          rintro _ rfl t ht
          exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
        exact hmem_cast (mkPart ⟨k, p1, p2⟩ hk) hmEq s rfl
    · rintro ⟨⟨k, p1, p2⟩, ⟨hk, hp1, hp2⟩, hmem⟩
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [fiber] at hmem
      rw [dite_eq_left hkle] at hmem
      obtain ⟨s', _, hEq⟩ := Finset.mem_map.mp hmem
      have hmEq : m = mkPart ⟨k, p1, p2⟩ hkle := (Sigma.mk.inj hEq).1.symm
      rw [mem_roughPartitions, hmEq]
      intro i hi
      rcases Multiset.mem_add.mp hi with h1 | h2
      · exact mem_roughPartitions.mp hp1 i h1
      · exact mem_roughPartitions.mp hp2 i h2
  · intro z₁ hz₁ z₂ hz₂ hne
    change Disjoint (fiber z₁) (fiber z₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hk₁ : z₁.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hz₁).1)
    have hk₂ : z₂.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hz₂).1)
    dsimp only [fiber] at hp₁ hp₂
    rw [dite_eq_left hk₁] at hp₁
    rw [dite_eq_left hk₂] at hp₂
    obtain ⟨s₁, hs₁, hEq₁⟩ := Finset.mem_map.mp hp₁
    obtain ⟨s₂, hs₂, hEq₂⟩ := Finset.mem_map.mp hp₂
    have hEq := hEq₁.trans hEq₂.symm
    have hmEq := (Sigma.mk.inj hEq).1
    have hsEq := (Sigma.mk.inj hEq).2
    have hparts_sum : z₁.2.1.parts + z₁.2.2.parts = z₂.2.1.parts + z₂.2.2.parts :=
      congrArg Nat.Partition.parts hmEq
    have hmap₁ := (Finset.mem_filter.mp hs₁).2
    have hmap₂ := (Finset.mem_filter.mp hs₂).2
    have hp1Eq : z₁.2.1.parts = z₂.2.1.parts := by
      have hm_eq_parts : ∀ {m₁ m₂ : Nat.Partition n} (hm : m₁ = m₂)
          {t₁ : Finset ↥(partLabels m₁.parts)} {t₂ : Finset ↥(partLabels m₂.parts)},
          HEq t₁ t₂ → (t₁.val.map fun x => x.1.1) = (t₂.val.map fun x => x.1.1) := by
        rintro m₁ _ rfl t₁ t₂ ht
        rw [eq_of_heq ht]
      rw [← hmap₁, ← hmap₂]
      exact hm_eq_parts hmEq hsEq
    have hkEq : z₁.1 = z₂.1 := by
      rw [← z₁.2.1.parts_sum, ← z₂.2.1.parts_sum, hp1Eq]
    have hp2Eq : z₁.2.2.parts = z₂.2.2.parts := by
      rw [hp1Eq] at hparts_sum
      exact add_left_cancel hparts_sum
    apply hne
    rcases z₁ with ⟨k₁, a₁, b₁⟩
    rcases z₂ with ⟨k₂, a₂, b₂⟩
    dsimp only at hkEq hp1Eq hp2Eq
    subst hkEq
    congr 1
    exact Prod.ext (Nat.Partition.ext hp1Eq) (Nat.Partition.ext hp2Eq)

/-- **Polynomial-in-`1/κ` Upper Bound on `modelMeasure κ n (fun m => 2 ^ m.card)`**:
For `0 < κ < 1` and `n > 0`, `modelMeasure κ n (fun m => 2 ^ m.card) ≤ 2 / κ + 1 / κ ^ 2`. -/
theorem modelMeasure_two_pow_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) ≤ 2 / κ + 1 / κ ^ 2 := by
  set y := roughCutoff κ n
  have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
  have hy1_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by
    rw [hy_eq]; exact Nat.lt_floor_add_one _
  have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hn_div : (n : ℝ) * ((y : ℝ) + 1)⁻¹ ≤ 1 / κ := by
    rw [le_div_iff₀ hκ0]
    have h1 : (n : ℝ) * ((y : ℝ) + 1)⁻¹ * κ = (κ * (n : ℝ)) / ((y : ℝ) + 1) := by
      rw [div_eq_mul_inv]; ring
    rw [h1, div_le_one hy1_pos]
    exact hy1_gt.le
  unfold modelMeasure
  simp_rw [lambdaWeight_eq_mul_partitionWeight, mul_assoc]
  rw [← Finset.mul_sum, sum_partitionWeight_mul_two_pow n y]
  have hsum_le : (∑ k ∈ range (n + 1), roughMass k y * roughMass (n - k) y) ≤
      2 * ((y : ℝ) + 1)⁻¹ + (n : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2 := by
    have h0mem : 0 ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
    have hnmem : n ∈ (range (n + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hn.ne', Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hnmem]
    simp only [Nat.sub_zero, Nat.sub_self, roughMass_zero, one_mul, mul_one]
    have hrn : roughMass n y ≤ ((y : ℝ) + 1)⁻¹ := roughMass_le_inv_succ y n hn
    have hmid :
        (∑ k ∈ ((range (n + 1)).erase 0).erase n, roughMass k y * roughMass (n - k) y) ≤
          (n : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2 := by
      calc
        (∑ k ∈ ((range (n + 1)).erase 0).erase n, roughMass k y * roughMass (n - k) y)
          ≤ ∑ _k ∈ ((range (n + 1)).erase 0).erase n, (((y : ℝ) + 1)⁻¹) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hne_n := (Finset.mem_erase.mp hk).1
            have hk' := Finset.mem_erase.mp (Finset.mem_erase.mp hk).2
            have hne_0 := hk'.1
            have hlt := Finset.mem_range.mp hk'.2
            rw [sq]
            exact mul_le_mul (roughMass_le_inv_succ y k (by omega))
              (roughMass_le_inv_succ y (n - k) (by omega))
              (roughMass_nonneg _ _) (by positivity)
        _ = ((((range (n + 1)).erase 0).erase n).card : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2 := by simp
        _ ≤ (n : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hcard : (((range (n + 1)).erase 0).erase n).card ≤ n := by
              rw [Finset.card_erase_of_mem hnmem, Finset.card_erase_of_mem h0mem, Finset.card_range]
              omega
            exact_mod_cast hcard
    linarith
  calc
    (n : ℝ) * ∑ k ∈ range (n + 1), roughMass k y * roughMass (n - k) y
      ≤ (n : ℝ) * (2 * ((y : ℝ) + 1)⁻¹ + (n : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)
    _ = 2 * ((n : ℝ) * ((y : ℝ) + 1)⁻¹) + ((n : ℝ) * ((y : ℝ) + 1)⁻¹) ^ 2 := by ring
    _ ≤ 2 * (1 / κ) + (1 / κ) ^ 2 := by
        have hsq : ((n : ℝ) * ((y : ℝ) + 1)⁻¹) ^ 2 ≤ (1 / κ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hn_div 2
        linarith
    _ = 2 / κ + 1 / κ ^ 2 := by ring

/-- Uniform bound `modelMeasure κ n (fun _ => 1) ≤ 1 / κ` for `0 < κ < 1`, `n > 0`. -/
theorem modelMeasure_one_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    modelMeasure κ n (fun _ => 1) ≤ 1 / κ := by
  set y := roughCutoff κ n
  have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
  have hy1_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by
    rw [hy_eq]; exact Nat.lt_floor_add_one _
  have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  unfold modelMeasure
  simp_rw [lambdaWeight_eq_mul_partitionWeight, mul_one]
  rw [← Finset.mul_sum]
  change (n : ℝ) * roughMass n y ≤ 1 / κ
  calc
    (n : ℝ) * roughMass n y ≤ (n : ℝ) * ((y : ℝ) + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left (roughMass_le_inv_succ y n hn) (Nat.cast_nonneg n)
    _ ≤ 1 / κ := by
      rw [le_div_iff₀ hκ0]
      have h1 : (n : ℝ) * ((y : ℝ) + 1)⁻¹ * κ = (κ * (n : ℝ)) / ((y : ℝ) + 1) := by
        rw [div_eq_mul_inv]; ring
      rw [h1, div_le_one hy1_pos]
      exact hy1_gt.le

/-- Pointwise bound `|tagWeight n g m| ≤ 12 + 2 * 2 ^ m.card` valid for ALL 14 tags
`g : ConcreteChar3MarkTag` on any multiset `m` with positive parts summing to `n`. -/
theorem abs_tagWeight_le_two_pow {n : ℕ} (hn : 0 < n) (g : ConcreteChar3MarkTag)
    {m : Multiset ℕ} (hsum : m.sum = n) (hpos : ∀ d ∈ m, 0 < d) :
    |tagWeight n g m| ≤ 12 + 2 * (2 : ℝ) ^ m.card := by
  have hcard : Fintype.card (Finset ↥(partLabels m)) = 2 ^ m.card := by
    rw [Fintype.card_finset, Fintype.card_coe, card_partLabels]
  have hmass_bounds : ∀ s : Finset ↥(partLabels m),
      0 ≤ mass (partWeight n m) s ∧ mass (partWeight n m) s ≤ 1 := by
    intro s
    refine ⟨Finset.sum_nonneg fun x _ => (partWeight_pos hn hpos x).le, ?_⟩
    calc
      mass (partWeight n m) s ≤ ∑ x : ↥(partLabels m), partWeight n m x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => (partWeight_pos hn hpos x).le
      _ = 1 := sum_partWeight hn hsum
  have hmob : ∀ s : Finset ↥(partLabels m), |mobiusSign s| = 1 := fun s => by
    unfold mobiusSign; rw [abs_pow, abs_neg, abs_one, one_pow]
  have htot : |totalSign ↥(partLabels m)| = 1 := hmob Finset.univ
  have hp1 : |OddTwin.Mark.p1 ↥(partLabels m)| ≤ 1 := by
    unfold OddTwin.Mark.p1; split_ifs <;> norm_num
  have hsum_le : ∀ F : Finset ↥(partLabels m) → ℝ,
      (∀ s, |F s| ≤ 1) → |∑ s : Finset ↥(partLabels m), F s| ≤ (2 : ℝ) ^ m.card := by
    intro F hF
    calc
      |∑ s : Finset ↥(partLabels m), F s| ≤ ∑ s : Finset ↥(partLabels m), |F s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Finset ↥(partLabels m), (1 : ℝ) := Finset.sum_le_sum fun s _ => hF s
      _ = (2 : ℝ) ^ m.card := by simp [hcard]
  have hZRaw : ∀ (I : Set ℝ) (f : ℝ → ℝ), (∀ t ∈ I, |f t| ≤ 1) →
      |ZRawType n I f m| ≤ (2 : ℝ) ^ m.card := by
    intro I f hf
    refine hsum_le _ fun s => ?_
    by_cases hmem : mass (partWeight n m) s ∈ I
    · rw [ite_eq_left hmem, abs_mul, hmob, mul_one]; exact hf _ hmem
    · rw [ite_eq_right hmem, abs_zero]; exact zero_le_one
  have hcut : |OddTwin.Mark.cutoffSigned (partWeight n m) (79 / 200)| ≤ (2 : ℝ) ^ m.card := by
    refine hsum_le _ fun s => ?_
    split_ifs
    · rw [hmob]
    · simp
  have hT : |OddTwin.Mark.T (partWeight n m)| ≤ (2 : ℝ) ^ m.card := by
    refine hsum_le _ fun s => ?_
    rw [abs_mul, hmob, mul_one]
    unfold lowerWeight tieWeight
    split_ifs <;> norm_num
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ m.card := by positivity
  cases g with
  | primeIndicator =>
    change |OddTwin.Mark.p1 ↥(partLabels m)| ≤ _
    linarith
  | unsignedU0 =>
    have h := hsum_le (fun s => if mass (partWeight n m) s ≤ 9 / 20 then
        mobiusSign s * (1 - mass (partWeight n m) s) else 0) fun s => by
      split_ifs
      · rw [abs_mul, hmob, one_mul, abs_le]
        have hm := hmass_bounds s
        constructor <;> linarith
      · simp
    change |∑ s : Finset ↥(partLabels m), if mass (partWeight n m) s ≤ 9 / 20 then
        mobiusSign s * (1 - mass (partWeight n m) s) else 0| ≤ _
    linarith
  | unsignedTLow =>
    have h := hsum_le (fun s => if mass (partWeight n m) s ≤ 9 / 20 then mobiusSign s else 0) fun s => by
      split_ifs
      · rw [hmob]
      · simp
    change |∑ s : Finset ↥(partLabels m), if mass (partWeight n m) s ≤ 9 / 20 then mobiusSign s else 0| ≤ _
    linarith
  | unsignedConstOne =>
    change |(1 : ℝ)| ≤ _
    norm_num; linarith
  | unsignedCutoff79 =>
    change |OddTwin.Mark.cutoffSigned (partWeight n m) (79 / 200)| ≤ _
    linarith
  | signedZL =>
    have h := hZRaw (Set.Ioc 0 (10 / 27)) id fun t ht => by
      rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    change |ZRawType n (Set.Ioc 0 (10 / 27)) id m| ≤ _
    linarith
  | signedZH =>
    have h := hZRaw (Set.Ioo (10 / 27) (11 / 20)) id fun t ht => by
      rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    change |ZRawType n (Set.Ioo (10 / 27) (11 / 20)) id m| ≤ _
    linarith
  | signedZL1a =>
    have h := hZRaw (Set.Ioc 0 (17 / 50)) id fun t ht => by
      rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    change |ZRawType n (Set.Ioc 0 (17 / 50)) id m| ≤ _
    linarith
  | signedZL1b =>
    have h := hZRaw (Set.Ioc (17 / 50) (10 / 27)) id fun t ht => by
      rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    change |ZRawType n (Set.Ioc (17 / 50) (10 / 27)) id m| ≤ _
    linarith
  | signedCutoff79 =>
    change |-totalSign ↥(partLabels m) * OddTwin.Mark.cutoffSigned (partWeight n m) (79 / 200)| ≤ _
    rw [abs_mul, abs_neg, htot, one_mul]
    linarith
  | signedTHigh =>
    change |char3THighType n m| ≤ _
    rw [char3THighType_eq_ZRawType]
    have h := hZRaw (Set.Ico (1 / 2) (11 / 20)) tieWeight fun t _ => by
      unfold tieWeight; split_ifs <;> norm_num
    linarith
  | minDeleted1a =>
    change |minDeleted1aType n m| ≤ _
    unfold minDeleted1aType
    split_ifs
    · have h1m : |1 - totalSign ↥(partLabels m)| ≤ 2 := by
        have := abs_sub (1 : ℝ) (totalSign ↥(partLabels m))
        rw [abs_one, htot] at this; linarith
      have h3c : |3 + OddTwin.Mark.cutoffSigned (partWeight n m) (79 / 200)| ≤ 3 + (2 : ℝ) ^ m.card := by
        have := abs_add_le (3 : ℝ) (OddTwin.Mark.cutoffSigned (partWeight n m) (79 / 200))
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this; linarith
      have hprod : |(1 - totalSign ↥(partLabels m)) *
          (3 + OddTwin.Mark.cutoffSigned (partWeight n m) (79 / 200))| ≤ 2 * (3 + (2 : ℝ) ^ m.card) := by
        rw [abs_mul]
        exact mul_le_mul h1m h3c (abs_nonneg _) (by norm_num)
      have htri := abs_sub (6 * OddTwin.Mark.p1 ↥(partLabels m))
        ((1 - totalSign ↥(partLabels m)) * (3 + OddTwin.Mark.cutoffSigned (partWeight n m) (79 / 200)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
      linarith
    · rw [abs_zero]; linarith
  | minDeleted1b =>
    change |minDeleted1bType n m| ≤ _
    unfold minDeleted1bType
    split_ifs
    · have h1 : |OddTwin.Mark.T (partWeight n m) + 1 - totalSign ↥(partLabels m)| ≤ (2 : ℝ) ^ m.card + 2 := by
        have htri1 := abs_sub (OddTwin.Mark.T (partWeight n m) + 1) (totalSign ↥(partLabels m))
        have htri2 := abs_add_le (OddTwin.Mark.T (partWeight n m)) (1 : ℝ)
        rw [abs_one] at htri2
        rw [htot] at htri1
        linarith
      have htri := abs_sub (3 * OddTwin.Mark.p1 ↥(partLabels m))
        (OddTwin.Mark.T (partWeight n m) + 1 - totalSign ↥(partLabels m))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
      linarith
    · rw [abs_zero]; linarith
  | zeroSign =>
    change |-totalSign ↥(partLabels m)| ≤ _
    rw [abs_neg, htot]
    linarith

/-- Uniform polynomial-in-`1/κ` bound on `modelMeasure κ n (fun m => |tagWeight n g m|)`
for ALL 14 tags `g : ConcreteChar3MarkTag` (`≤ 20 / κ^2` for `0 < κ < 1`, `n > 0`). -/
theorem modelMeasure_abs_tagWeight_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    (g : ConcreteChar3MarkTag) :
    modelMeasure κ n (fun m => |tagWeight n g m|) ≤ 20 / κ ^ 2 := by
  have h1 : modelMeasure κ n (fun m => |tagWeight n g m|) ≤
      12 * modelMeasure κ n (fun _ => 1) + 2 * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) := by
    rw [← modelMeasure_const_mul, ← modelMeasure_const_mul, ← modelMeasure_add]
    unfold modelMeasure
    refine Finset.sum_le_sum fun m hm => ?_
    have hlw : 0 ≤ lambdaWeight n m :=
      mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)
    refine mul_le_mul_of_nonneg_left ?_ hlw
    have hgt := mem_roughPartitions.mp hm
    simpa only [mul_one] using abs_tagWeight_le_two_pow hn g m.parts_sum (fun d hd => by have := hgt d hd; omega)
  have hb1 := modelMeasure_one_le hκ0 hκ1 hn
  have hb2 := modelMeasure_two_pow_le hκ0 hκ1 hn
  have hinv_le : 1 / κ ≤ 1 / κ ^ 2 := by
    rw [div_le_div_iff₀ hκ0 (sq_pos_of_pos hκ0)]
    nlinarith
  have h20 : (12 : ℝ) * (1 / κ) + 2 * (2 / κ + 1 / κ ^ 2) ≤ 20 / κ ^ 2 := by
    have hpos : 0 ≤ 1 / κ ^ 2 := by positivity
    calc
      (12 : ℝ) * (1 / κ) + 2 * (2 / κ + 1 / κ ^ 2)
        = 16 * (1 / κ) + 2 * (1 / κ ^ 2) := by ring
      _ ≤ 16 * (1 / κ ^ 2) + 2 * (1 / κ ^ 2) := by linarith
      _ = 18 * (1 / κ ^ 2) := by ring
      _ ≤ 20 * (1 / κ ^ 2) := by linarith
      _ = 20 / κ ^ 2 := by ring
  linarith

/-- Polynomial-in-`n` cardinality bound `(roughPartitions n y).card ≤ (n + 1) ^ ⌊1 / κ⌋`
for `0 < κ < 1`, `n > 0`, `y = roughCutoff κ n`. -/
theorem card_roughPartitions_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    (roughPartitions n (roughCutoff κ n)).card ≤ (n + 1) ^ (Nat.floor (1 / κ)) := by
  set y := roughCutoff κ n
  set R := Nat.floor (1 / κ)
  have hcard_le : ∀ m ∈ roughPartitions n y, m.parts.card ≤ R := by
    intro m hm
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hmul : m.parts.card * (y + 1) ≤ n := by
      have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
      have hle : ∀ d ∈ m.parts, y + 1 ≤ d := fun d hd => by
        have := mem_roughPartitions.mp hm d hd; omega
      have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          intro h
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
          exact Nat.add_le_add (h a (Multiset.mem_cons_self _ _))
            (ih fun d hd => h d (Multiset.mem_cons_of_mem hd))
      exact h1.le.trans ((h2 m.parts hle).trans_eq m.parts_sum)
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by
      rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
      rw [le_div_iff₀ hκ0]
      have h0 : (0 : ℝ) ≤ (m.parts.card : ℝ) := Nat.cast_nonneg _
      have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hlt.le h0).trans hmulR
      nlinarith
    exact (Nat.le_floor_iff (by positivity)).mpr hc
  let encode (m : ↥(roughPartitions n y)) : Fin R → Fin (n + 1) :=
    let L := m.1.parts.sort (· ≤ ·)
    fun i =>
      if hi : i.val < L.length then
        ⟨L[i.val], by
          have hmem : L[i.val] ∈ m.1.parts := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
          have hle : L[i.val] ≤ n := m.1.parts_sum ▸ Multiset.le_sum_of_mem hmem
          omega⟩
      else ⟨0, Nat.succ_pos n⟩
  have hinj : Function.Injective encode := by
    intro m₁ m₂ hEq
    apply Subtype.ext
    ext
    let L₁ := m₁.1.parts.sort (· ≤ ·)
    let L₂ := m₂.1.parts.sort (· ≤ ·)
    have hlen₁ : L₁.length ≤ R := by
      rw [Multiset.length_sort]; exact hcard_le m₁.1 m₁.2
    have hlen₂ : L₂.length ≤ R := by
      rw [Multiset.length_sort]; exact hcard_le m₂.1 m₂.2
    have hpos₁ : ∀ x ∈ L₁, x ≠ 0 := fun x hx =>
      (m₁.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)).ne'
    have hpos₂ : ∀ x ∈ L₂, x ≠ 0 := fun x hx =>
      (m₂.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)).ne'
    have hlen : L₁.length = L₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let i : Fin R := ⟨L₁.length, lt_of_lt_of_le hlt hlen₂⟩
        have h := congrArg Fin.val (congrFun hEq i)
        dsimp only [encode, L₁, L₂] at h
        rw [dite_eq_right (lt_irrefl _), dite_eq_left hlt] at h
        exact hpos₂ L₂[L₁.length] (List.getElem_mem hlt) h.symm
      · let i : Fin R := ⟨L₂.length, lt_of_lt_of_le hgt hlen₁⟩
        have h := congrArg Fin.val (congrFun hEq i)
        dsimp only [encode, L₁, L₂] at h
        rw [dite_eq_left hgt, dite_eq_right (lt_irrefl _)] at h
        exact hpos₁ L₁[L₂.length] (List.getElem_mem hgt) h
    have hLeq : L₁ = L₂ := List.ext_getElem hlen fun j hj₁ hj₂ => by
      let i : Fin R := ⟨j, lt_of_lt_of_le hj₁ hlen₁⟩
      have h := congrArg Fin.val (congrFun hEq i)
      dsimp only [encode, L₁, L₂] at h
      rw [dite_eq_left hj₁, dite_eq_left hj₂] at h
      exact h
    have hs1 : (L₁ : Multiset ℕ) = m₁.1.parts := Multiset.sort_eq (r := (· ≤ ·)) m₁.1.parts
    have hs2 : (L₂ : Multiset ℕ) = m₂.1.parts := Multiset.sort_eq (r := (· ≤ ·)) m₂.1.parts
    rw [← hs1, ← hs2, hLeq]
  have hcard := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hcard

end PartitionWeightBounds

section ElementaryPrimeAndSingularBounds

variable {F : Type*} [Field F] [Fintype F]

private theorem twice_geom_sum_le (q m : ℕ) (hq : 3 ≤ q) :
    2 * ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ q ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hI, Finset.sum_insert (show m + 1 ∉ Finset.Icc 1 m by simp)]
    calc
      2 * (q ^ (m + 1) + ∑ d ∈ Finset.Icc 1 m, q ^ d) ≤ 3 * q ^ (m + 1) := by omega
      _ ≤ q ^ (m + 1 + 1) := by
        rw [pow_succ, mul_comm 3]
        exact Nat.mul_le_mul_left _ hq

/-- Exact two-sided prime-polynomial counting bound for `q ≥ 3` and `d ≥ 1`:
`d * π_q(d) ≤ q^d ≤ d * π_q(d) + q^(d/2 + 1)`. -/
theorem card_P_mul_deg_bounds (hq : 3 ≤ Fintype.card F) {d : ℕ} (hd : 0 < d) :
    d * Nat.card (P F d) ≤ Fintype.card F ^ d ∧
      Fintype.card F ^ d ≤ d * Nat.card (P F d) + Fintype.card F ^ (d / 2 + 1) := by
  refine ⟨by rw [mul_comm]; exact OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le d hd, ?_⟩
  let q := Fintype.card F
  let S := d.divisors.erase d
  have hsub : S ⊆ Finset.Icc 1 (d / 2) := by
    intro k hk
    obtain ⟨hne, hkd⟩ := mem_erase.mp hk
    have hdv := Nat.dvd_of_mem_divisors hkd
    have hpos := Nat.pos_of_mem_divisors hkd
    obtain ⟨m, hm⟩ := hdv
    have hm2 : 2 ≤ m := by
      by_contra h
      have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hd.ne' hm
      have hm1 : m = 1 := by omega
      rw [hm1, mul_one] at hm
      exact hne hm.symm
    have hle : k * 2 ≤ d := (Nat.mul_le_mul_left k hm2).trans_eq hm.symm
    exact mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hle⟩
  have he := prime_divisor_degree_count (F := F) hd
  have hdmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hd.ne'⟩
  rw [← Finset.sum_erase_add d.divisors (fun k => k * Nat.card (P F k)) hdmem] at he
  have hS : (∑ k ∈ S, k * Nat.card (P F k)) ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := by
    calc
      ∑ k ∈ S, k * Nat.card (P F k)
        ≤ ∑ k ∈ S, q ^ k := Finset.sum_le_sum fun k hk => by
            rw [mul_comm]
            exact OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le k
              (Nat.pos_of_mem_divisors (mem_of_mem_erase hk))
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := Finset.sum_le_sum_of_subset hsub
  have hg := twice_geom_sum_le q (d / 2) hq
  change q ^ d = (∑ k ∈ S, k * Nat.card (P F k)) + d * Nat.card (P F d) at he
  change q ^ d ≤ d * Nat.card (P F d) + q ^ (d / 2 + 1)
  omega

/-- Cardinality of `primesAtDegree F d` equals `Nat.card (P F d)`. -/
theorem card_primesAtDegree_eq_card_P (d : ℕ) :
    (primesAtDegree (F := F) d).card = Nat.card (P F d) := by
  let e : ↥(primesAtDegree (F := F) d) ≃ P F d :=
    { toFun := fun p =>
        let h := mem_primesAtDegree_iff.mp p.2
        ⟨p.1, ⟨h.1, h.2.1⟩, h.2.2⟩
      invFun := fun p => ⟨p.1, mem_primesAtDegree_iff.mpr ⟨p.2.1.1, p.2.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]

private theorem harmonic_sum_ge_log_succ (y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤ ∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹ := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hI : Finset.Icc 1 (y + 1) = insert (y + 1) (Finset.Icc 1 y) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hI, Finset.sum_insert (show y + 1 ∉ Finset.Icc 1 y by simp)]
    have hy1 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have hy2 : (0 : ℝ) < (y : ℝ) + 2 := by positivity
    have hstep : Real.log ((y : ℝ) + 2) - Real.log ((y : ℝ) + 1) ≤ ((y + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.log_div hy2.ne' hy1.ne']
      have hdiv : ((y : ℝ) + 2) / ((y : ℝ) + 1) = 1 + ((y : ℝ) + 1)⁻¹ := by
        field_simp; ring
      rw [hdiv]
      push_cast
      have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((y : ℝ) + 1)⁻¹)
      linarith
    have h2eq : ((y + 1 : ℕ) : ℝ) + 1 = (y : ℝ) + 2 := by push_cast; ring
    rw [h2eq]
    push_cast at hstep ⊢
    linarith

private theorem harmonic_tail_le_one_add_log {y n : ℕ} (hy : y < n) :
    (∑ d ∈ Finset.Ioc y n, ((d : ℝ))⁻¹) ≤ 1 + Real.log ((n : ℝ) / ((y : ℝ) + 1)) := by
  have hmem : y + 1 ∈ Finset.Ioc y n := Finset.mem_Ioc.mpr ⟨by omega, hy⟩
  have hsplit : Finset.Ioc y n = insert (y + 1) (Finset.Ioc (y + 1) n) := by
    ext d; simp only [mem_Ioc, mem_insert]; omega
  rw [hsplit, Finset.sum_insert (show y + 1 ∉ Finset.Ioc (y + 1) n by simp)]
  have h1 : (((y + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ y + 1 by omega))
  have hrest : (∑ d ∈ Finset.Ioc (y + 1) n, ((d : ℝ))⁻¹) ≤ Real.log ((n : ℝ) / ((y : ℝ) + 1)) := by
    have htele : ∀ m : ℕ, y + 1 ≤ m →
        (∑ d ∈ Finset.Ioc (y + 1) m, ((d : ℝ))⁻¹) ≤ Real.log (m : ℝ) - Real.log ((y : ℝ) + 1) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm
        by_cases hbase : m < y + 1
        · have hemp : Finset.Ioc (y + 1) (m + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
          have heq : m + 1 = y + 1 := by omega
          rw [hemp, Finset.sum_empty, heq]
          push_cast; linarith
        · have hm' : y + 1 ≤ m := by omega
          have hI : Finset.Ioc (y + 1) (m + 1) = insert (m + 1) (Finset.Ioc (y + 1) m) := by
            ext d; simp only [mem_Ioc, mem_insert]; omega
          rw [hI, Finset.sum_insert (show m + 1 ∉ Finset.Ioc (y + 1) m by simp)]
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
            have hneg : 1 - (((m + 1 : ℕ) : ℝ))⁻¹ = (m : ℝ) / ((m : ℝ) + 1) := by
              push_cast; field_simp; ring
            have hexp := Real.add_one_le_exp (-(((m + 1 : ℕ) : ℝ))⁻¹)
            have hpos_div : 0 < (m : ℝ) / ((m : ℝ) + 1) := div_pos hmpos hm1pos
            have hlog := Real.log_le_log hpos_div (by linarith [hexp, hneg])
            rw [Real.log_exp, Real.log_div hmpos.ne' hm1pos.ne'] at hlog
            push_cast at hlog ⊢
            linarith
          linarith [ih hm']
    have h := htele n hy
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hy1pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    rw [Real.log_div hnpos.ne' hy1pos.ne']
    exact h
  linarith

/-- Mertens-free elementary upper bound on the one-sided rough product over `smallMonicPrimes F y`:
`∏_{π ≤ y} (1 - |π|⁻¹) ≤ exp(2 q) / (y + 1)` for every `q ≥ 3` and `y : ℕ`. -/
theorem prod_one_sub_inv_le (hq : 3 ≤ Fintype.card F) (y : ℕ) :
    (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ≤
      Real.exp (2 * (Fintype.card F : ℝ)) / ((y : ℝ) + 1) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hterm : ∀ π ∈ smallMonicPrimes F y,
      0 ≤ 1 - (polyNorm F π.1 : ℝ)⁻¹ ∧
      1 - (polyNorm F π.1 : ℝ)⁻¹ ≤ Real.exp (-(polyNorm F π.1 : ℝ)⁻¹) := by
    intro π _
    have hN : (1 : ℝ) < (polyNorm F π.1 : ℝ) := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
      have hq1 : (1 : ℝ) < q := by linarith
      exact hq1.trans_le (le_self_pow₀ hq1.le π.2.2.natDegree_pos.ne')
    refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hN.le), ?_⟩
    linarith [Real.add_one_le_exp (-(polyNorm F π.1 : ℝ)⁻¹)]
  have hprod_le :
      (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ≤
        Real.exp (-(∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹)) := by
    calc
      (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹))
        ≤ ∏ π ∈ smallMonicPrimes F y, Real.exp (-(polyNorm F π.1 : ℝ)⁻¹) :=
          Finset.prod_le_prod₀ (fun π hπ => (hterm π hπ).1) (fun π hπ => (hterm π hπ).2)
      _ = Real.exp (∑ π ∈ smallMonicPrimes F y, -(polyNorm F π.1 : ℝ)⁻¹) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹)) := by
          rw [Finset.sum_neg_distrib]
  -- Group `∑_{π ∈ smallMonicPrimes F y} |π|⁻¹` by degree `d ∈ Icc 1 y`.
  have hsum_eq :
      (∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹) =
        ∑ d ∈ Finset.Icc 1 y, (Nat.card (P F d) : ℝ) / q ^ d := by
    unfold smallMonicPrimes
    rw [Finset.sum_image]
    · rw [Finset.sum_attach (smallPrimes (F := F) y) (fun p => (polyNorm F p : ℝ)⁻¹)]
      have hpart : smallPrimes (F := F) y = (Finset.Icc 1 y).biUnion (primesAtDegree (F := F)) := by
        ext p
        simp only [mem_smallPrimes, mem_biUnion, mem_Icc, mem_primesAtDegree_iff]
        constructor
        · rintro ⟨hm, hi, hle⟩
          exact ⟨p.natDegree, ⟨hi.natDegree_pos, hle⟩, hm, rfl, hi⟩
        · rintro ⟨d, ⟨_, hle⟩, hm, rfl, hi⟩
          exact ⟨hm, hi, hle⟩
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hcongr : ∀ p ∈ primesAtDegree (F := F) d, (polyNorm F p : ℝ)⁻¹ = (q ^ d)⁻¹ := by
          intro p hp
          obtain ⟨hm, hd, _⟩ := mem_primesAtDegree_iff.mp hp
          rw [polyNorm, ite_eq_right hm.ne_zero, hd, Nat.cast_pow]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          card_primesAtDegree_eq_card_P, div_eq_mul_inv]
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
    · intro a _ b _ h
      exact Subtype.ext (congrArg (fun π : MonicPrime F => π.1) h)
  -- Lower bound each degree `d` via `card_P_mul_deg_bounds`.
  let r : ℝ := (Real.sqrt q)⁻¹
  have hsqrt_ge : (3 / 2 : ℝ) ≤ Real.sqrt q := by
    have h1 : ((3 / 2 : ℝ) ^ 2) ≤ q := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_le : r ≤ 2 / 3 := by
    dsimp only [r]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hgeom : (∑ d ∈ Finset.Icc 1 y, r ^ d) ≤ 2 := by
    have h1 : (∑ d ∈ Finset.Icc 1 y, r ^ d) ≤ (∑ d ∈ Finset.range (y + 1), r ^ d) - 1 := by
      have h0 : 0 ∈ Finset.range (y + 1) := Finset.mem_range.mpr (Nat.succ_pos y)
      have heq : (Finset.range (y + 1)).erase 0 = Finset.Icc 1 y := by
        ext d; simp only [mem_erase, mem_range, mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0, heq, pow_zero]
      linarith
    have h2 : (∑ d ∈ Finset.range (y + 1), r ^ d) ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have hden : 0 < 1 - r := by linarith
      rw [show (r ^ (y + 1) - 1) / (r - 1) = (1 - r ^ (y + 1)) / (1 - r) by
        have : r - 1 ≠ 0 := by linarith
        have : 1 - r ≠ 0 := by linarith
        field_simp; ring]
      rw [div_eq_mul_inv]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (by linarith [pow_nonneg hr_pos.le (y + 1)]))
    have h3 : (1 - r)⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hsum_ge : Real.log ((y : ℝ) + 1) - 2 * q ≤ ∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹ := by
    rw [hsum_eq]
    have hdeg_ge : ∀ d ∈ Finset.Icc 1 y,
        ((d : ℝ))⁻¹ - q * r ^ d ≤ (Nat.card (P F d) : ℝ) / q ^ d := by
      intro d hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
      have hbd := (card_P_mul_deg_bounds (F := F) hq hdpos).2
      have hbdR : q ^ d ≤ (d : ℝ) * (Nat.card (P F d) : ℝ) + q ^ (d / 2 + 1) := by
        dsimp only [q]; exact_mod_cast hbd
      have hpow_le : q ^ (d / 2 + 1) / q ^ d ≤ q * r ^ d := by
        have h1 : q ^ (d / 2 + 1) / q ^ d = q * (q ^ (d / 2) / q ^ d) := by
          rw [pow_succ]; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ hqpos.le
        have hsqrt_sq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
        have hqd : q ^ d = (Real.sqrt q) ^ (2 * d) := by rw [pow_mul, hsqrt_sq]
        have hqd2 : q ^ (d / 2) = (Real.sqrt q) ^ (2 * (d / 2)) := by rw [pow_mul, hsqrt_sq]
        rw [hqd, hqd2]
        have hexp : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
        have hnum : (Real.sqrt q) ^ (2 * (d / 2)) ≤ (Real.sqrt q) ^ d :=
          pow_le_pow_right₀ (by linarith) hexp
        have hden : (Real.sqrt q) ^ (2 * d) = (Real.sqrt q) ^ d * (Real.sqrt q) ^ d := by
          rw [← pow_add, two_mul]
        rw [hden, show r ^ d = ((Real.sqrt q) ^ d)⁻¹ by simp [r, inv_pow]]
        have hsp : 0 < (Real.sqrt q) ^ d := pow_pos (by linarith) d
        calc
          (Real.sqrt q) ^ (2 * (d / 2)) / ((Real.sqrt q) ^ d * (Real.sqrt q) ^ d)
            ≤ (Real.sqrt q) ^ d / ((Real.sqrt q) ^ d * (Real.sqrt q) ^ d) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = ((Real.sqrt q) ^ d)⁻¹ := by field_simp
      have hdiv := div_le_div_of_nonneg_right hbdR (by positivity : (0 : ℝ) ≤ (d : ℝ) * q ^ d)
      have hL : q ^ d / ((d : ℝ) * q ^ d) = ((d : ℝ))⁻¹ := by
        have hqn : q ^ d ≠ 0 := by positivity
        field_simp
      have hR : ((d : ℝ) * (Nat.card (P F d) : ℝ) + q ^ (d / 2 + 1)) / ((d : ℝ) * q ^ d) =
          (Nat.card (P F d) : ℝ) / q ^ d + (q ^ (d / 2 + 1) / q ^ d) / (d : ℝ) := by
        field_simp
      rw [hL, hR] at hdiv
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      have hdiv_d : (q ^ (d / 2 + 1) / q ^ d) / (d : ℝ) ≤ q ^ (d / 2 + 1) / q ^ d :=
        div_le_self (by positivity) hd1
      linarith
    calc
      Real.log ((y : ℝ) + 1) - 2 * q
        ≤ (∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹) - q * (∑ d ∈ Finset.Icc 1 y, r ^ d) := by
          have h1 := harmonic_sum_ge_log_succ y
          have h2 : q * (∑ d ∈ Finset.Icc 1 y, r ^ d) ≤ 2 * q := by nlinarith
          linarith
      _ = ∑ d ∈ Finset.Icc 1 y, (((d : ℝ))⁻¹ - q * r ^ d) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ d ∈ Finset.Icc 1 y, (Nat.card (P F d) : ℝ) / q ^ d :=
          Finset.sum_le_sum hdeg_ge
  calc
    (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹))
      ≤ Real.exp (-(∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹)) := hprod_le
    _ ≤ Real.exp (-(Real.log ((y : ℝ) + 1) - 2 * q)) := Real.exp_le_exp.mpr (neg_le_neg hsum_ge)
    _ = Real.exp (2 * q) / ((y : ℝ) + 1) := by
        rw [show -(Real.log ((y : ℝ) + 1) - 2 * q) = 2 * q + -Real.log ((y : ℝ) + 1) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), div_eq_mul_inv]

/-- Uniform upper bound on the reciprocal-norm sum over `squarefreeRoughDivisors F (roughCutoff κ n) D`:
`∑_{E} q^{-deg E} ≤ 3 / κ` for `0 < κ < 1`, `n > 0`, `D ≤ n`. -/
theorem sum_squarefreeRoughDivisors_inv_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n D : ℕ} (hn : 0 < n) (hDn : D ≤ n) :
    (∑ E ∈ squarefreeRoughDivisors F (roughCutoff κ n) D, ((Fintype.card F : ℝ) ^ E.natDegree)⁻¹) ≤
      3 / κ := by
  set y := roughCutoff κ n
  have hyn : y < n := roughCutoff_lt hn
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let Pband : Finset F[X] := (Finset.Ioc y n).biUnion (primesAtDegree (F := F))
  have hsub : squarefreeRoughDivisors F y D ⊆ Pband.powerset.image factorProduct := by
    intro E hE
    obtain ⟨hEm, hEsq, hEd, hErough⟩ := mem_squarefreeRoughDivisors.mp hE
    refine Finset.mem_image.mpr ⟨AsymmetricRough.factorSet E, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hpf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hp
      have hpgt : y < p.natDegree := hErough p hp
      have hple : p.natDegree ≤ n := (natDegree_le_of_dvd hpf.2.2 hEm.ne_zero).trans (hEd.trans hDn)
      exact Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_Ioc.mpr ⟨hpgt, hple⟩,
        mem_primesAtDegree_iff.mpr ⟨hpf.2.1, rfl, hpf.1⟩⟩
    · exact prod_factorSet_eq hEm hEsq
  have hsum_le_prod :
      (∑ E ∈ squarefreeRoughDivisors F y D, (q ^ E.natDegree)⁻¹) ≤
        ∏ p ∈ Pband, (1 + (q ^ p.natDegree)⁻¹) := by
    have hstep1 :
        (∑ E ∈ squarefreeRoughDivisors F y D, (q ^ E.natDegree)⁻¹) ≤
          ∑ E ∈ Pband.powerset.image factorProduct, (q ^ E.natDegree)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hstep2 :
        (∑ E ∈ Pband.powerset.image factorProduct, (q ^ E.natDegree)⁻¹) ≤
          ∑ S ∈ Pband.powerset, (q ^ (factorProduct S).natDegree)⁻¹ :=
      Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    have hstep3 :
        (∑ S ∈ Pband.powerset, (q ^ (factorProduct S).natDegree)⁻¹) =
          ∑ S ∈ Pband.powerset, ∏ p ∈ S, (q ^ p.natDegree)⁻¹ := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSm : ∀ p ∈ S, p.Monic := fun p hp => by
        obtain ⟨_, _, hpm⟩ := Finset.mem_biUnion.mp (Finset.mem_powerset.mp hS hp)
        exact (mem_primesAtDegree_iff.mp hpm).1
      rw [show (factorProduct S).natDegree = ∑ p ∈ S, p.natDegree from
        natDegree_prod_of_monic S id hSm, ← Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib]
    have hstep4 :
        (∑ S ∈ Pband.powerset, ∏ p ∈ S, (q ^ p.natDegree)⁻¹) =
          ∏ p ∈ Pband, (1 + (q ^ p.natDegree)⁻¹) := by
      have hpa := (Finset.prod_add (fun p : F[X] => (q ^ p.natDegree)⁻¹) (fun _ => (1 : ℝ)) Pband).symm
      simp only [Finset.prod_const_one, mul_one] at hpa
      rw [hpa]
      exact Finset.prod_congr rfl fun _ _ => add_comm _ _
    exact (hstep1.trans hstep2).trans_eq (hstep3.trans hstep4)
  have hprod_le_exp :
      (∏ p ∈ Pband, (1 + (q ^ p.natDegree)⁻¹)) ≤ Real.exp (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := by
    calc
      (∏ p ∈ Pband, (1 + (q ^ p.natDegree)⁻¹))
        ≤ ∏ p ∈ Pband, Real.exp ((q ^ p.natDegree)⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p _ => by linarith [Real.add_one_le_exp ((q ^ p.natDegree)⁻¹)])
      _ = Real.exp (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := (Real.exp_sum _ _).symm
  have hPband_sum : (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) ≤ ∑ d ∈ Finset.Ioc y n, ((d : ℝ))⁻¹ := by
    dsimp only [Pband]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun d hd => ?_
      have hdpos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hcongr : ∀ p ∈ primesAtDegree (F := F) d, (q ^ p.natDegree)⁻¹ = (q ^ d)⁻¹ := fun p hp => by
        rw [(mem_primesAtDegree_iff.mp hp).2.1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_primesAtDegree_eq_card_P]
      have hN : (Nat.card (P F d) : ℝ) * (d : ℝ) ≤ q ^ d := by
        dsimp only [q]
        exact_mod_cast OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d hdpos
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hqpos d)]
      calc
        (Nat.card (P F d) : ℝ) ≤ q ^ d / (d : ℝ) := (le_div_iff₀ hdR).mpr hN
        _ = (d : ℝ)⁻¹ * q ^ d := by rw [div_eq_mul_inv, mul_comm]
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
  have hhy : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hy1_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hy1_pos hκ0]
    nlinarith
  calc
    (∑ E ∈ squarefreeRoughDivisors F y D, (q ^ E.natDegree)⁻¹)
      ≤ Real.exp (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := hsum_le_prod.trans hprod_le_exp
    _ ≤ Real.exp (1 + Real.log ((n : ℝ) / ((y : ℝ) + 1))) :=
        Real.exp_le_exp.mpr (hPband_sum.trans (harmonic_tail_le_one_add_log hyn))
    _ = Real.exp 1 * ((n : ℝ) / ((y : ℝ) + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ 3 * (1 / κ) := mul_le_mul Real.exp_one_lt_three.le hhy (by positivity) (by norm_num)
    _ = 3 / κ := by ring

/-- Exact comparison between `Nat.card (RayGroup Q 0)` and `q^{deg Q}` for `y`-rough `Q`:
`1 / φ(Q) = (1 / q^{deg Q}) * ∏_{π ∣ Q} (1 - |π|⁻¹)⁻¹`. -/
theorem card_rayGroup_zero_eq_mul_prod (Q : F[X]) (hQ : Q.Monic) :
    (Nat.card (RayGroup Q 0) : ℝ) =
      (Fintype.card F : ℝ) ^ Q.natDegree *
        ∏ P ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
          (1 - OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight P) := by
  have h1 := ray_card_mul_inverseUnitFactor hQ 0
  rw [add_zero] at h1
  unfold OddTwin.DoubleEmptyScaledPrimeSieve.inverseUnitFactor at h1
  have hWpos : 0 < ∏ P ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
      (1 - OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight P) :=
    Finset.prod_pos fun P _ => sub_pos.mpr
      (OddTwin.DoubleEmptyScaledPrimeSieve.reciprocalPrimeWeight_lt_one P)
  have h1' : (Nat.card (RayGroup Q 0) : ℝ) *
      (∏ P ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
        (1 - OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight P))⁻¹ =
      (Fintype.card F : ℝ) ^ Q.natDegree := by
    simpa [one_div] using h1
  have hne : (∏ P ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
      (1 - OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight P)) ≠ 0 := hWpos.ne'
  calc
    (Nat.card (RayGroup Q 0) : ℝ)
      = ((Nat.card (RayGroup Q 0) : ℝ) *
          (∏ P ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
            (1 - OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight P))⁻¹) *
          (∏ P ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
            (1 - OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight P)) := by
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    _ = _ := by rw [h1']

/-- Multiplicativity of `Nat.card (RayGroup (A * B) 0)` for coprime monic polynomials `A, B`. -/
theorem card_rayGroup_zero_mul {A B : F[X]} (hA : A.Monic) (hB : B.Monic) (hAB : IsCoprime A B) :
    (Nat.card (RayGroup (A * B) 0) : ℝ) =
      (Nat.card (RayGroup A 0) : ℝ) * (Nat.card (RayGroup B 0) : ℝ) := by
  rw [card_rayGroup_zero_eq_mul_prod (A * B) (hA.mul hB),
    card_rayGroup_zero_eq_mul_prod A hA,
    card_rayGroup_zero_eq_mul_prod B hB,
    hA.natDegree_mul hB, pow_add]
  have hdisj : Disjoint (OddTwin.DiagonalPrimeSieveMass.labelledFactors A hA.ne_zero)
      (OddTwin.DiagonalPrimeSieveMass.labelledFactors B hB.ne_zero) := by
    rw [Finset.disjoint_left]
    intro P hPA hPB
    have hdA := ((Polynomial.mem_normalizedFactors_iff hA.ne_zero).mp
      ((OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors hA.ne_zero P).mp hPA)).2.2
    have hdB := ((Polynomial.mem_normalizedFactors_iff hB.ne_zero).mp
      ((OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors hB.ne_zero P).mp hPB)).2.2
    obtain ⟨u, v, huv⟩ := hAB
    have hd1 : P.1 ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hdA u) (dvd_mul_of_dvd_right hdB v)
    exact P.2.2.not_isUnit (isUnit_of_dvd_one hd1)
  have hunion : OddTwin.DiagonalPrimeSieveMass.labelledFactors (A * B) (hA.mul hB).ne_zero =
      OddTwin.DiagonalPrimeSieveMass.labelledFactors A hA.ne_zero ∪
      OddTwin.DiagonalPrimeSieveMass.labelledFactors B hB.ne_zero := by
    ext P
    simp only [OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors, Finset.mem_union,
      Polynomial.mem_normalizedFactors_iff (hA.mul hB).ne_zero,
      Polynomial.mem_normalizedFactors_iff hA.ne_zero,
      Polynomial.mem_normalizedFactors_iff hB.ne_zero]
    constructor
    · rintro ⟨hi, hm, hABd⟩
      rcases hi.prime.dvd_mul.mp hABd with h1 | h2
      · exact Or.inl ⟨hi, hm, h1⟩
      · exact Or.inr ⟨hi, hm, h2⟩
    · rintro (⟨hi, hm, h1⟩ | ⟨hi, hm, h2⟩)
      · exact ⟨hi, hm, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hi, hm, dvd_mul_of_dvd_right h2 A⟩
  rw [hunion, Finset.prod_union hdisj]
  ring

/-- Exact Euler-totient value on a single monic prime `π`: `Nat.card (RayGroup π 0) = q^{deg π} - 1`. -/
theorem card_rayGroup_zero_prime {π : F[X]} (hπm : π.Monic) (hπi : Irreducible π) :
    (Nat.card (RayGroup π 0) : ℝ) = (Fintype.card F : ℝ) ^ π.natDegree - 1 := by
  rw [card_rayGroup_zero_eq_mul_prod π hπm]
  have hfac : OddTwin.DiagonalPrimeSieveMass.labelledFactors π hπm.ne_zero = {⟨π, hπm, hπi⟩} := by
    ext P
    rw [OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors hπm.ne_zero P,
      Finset.mem_singleton, normalizedFactors_irreducible hπi, hπm.normalize_eq_self,
      Multiset.mem_singleton]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hfac, Finset.prod_singleton]
  unfold OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ π.natDegree := by positivity
  field_simp

/-- Uniform singular-series truncation ratio bound: for `q ≥ 3`, `0 < κ < 1`, `n > 0`,
`h ∈ admissibleShift F n slope`, `y = roughCutoff κ n`, if `(16 + 2 / κ) / q^(y + 1) ≤ 1`,
then `|(∏_{π ≤ y} singularLocalFactor F h π) / singularSeries F h - 1| ≤ 2 * (16 + 2 / κ) / q^(y + 1)`. -/
theorem singularSeries_trunc_ratio_sub_one_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope)
    (hsmall : (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1) :
    |(∏ π ∈ smallMonicPrimes F (roughCutoff κ n), singularLocalFactor F h π) /
        singularSeries F h - 1| ≤
      2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) := by
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 < Fintype.card F := by omega
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hSh_pos : 0 < singularSeries F h := singularSeries_pos F hq2 hh.1
  have hsum_log : Summable (fun π : MonicPrime F => Real.log (singularLocalFactor F h π)) := by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_singular_local_sub_one F hh.1)
  have htprod : singularSeries F h = Real.exp (∑' π : MonicPrime F, Real.log (singularLocalFactor F h π)) := by
    unfold singularSeries
    exact (Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq2 h) hsum_log).symm
  have hfin : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) =
      Real.exp (∑ π ∈ smallMonicPrimes F y, Real.log (singularLocalFactor F h π)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun π _ =>
      (Real.exp_log (singularLocalFactor_pos F hq2 h π)).symm
  let L : ℝ := ∑ π ∈ smallMonicPrimes F y, Real.log (singularLocalFactor F h π)
  let T : ℝ := ∑' π : MonicPrime F, Real.log (singularLocalFactor F h π)
  have hratio : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h =
      Real.exp (L - T) := by
    rw [hfin, htprod, ← Real.exp_sub]
  -- Bound `|T - L| = |∑'_{π ∉ smallMonicPrimes F y} log(singularLocalFactor F h π)|`.
  have htail_eq : T - L = ∑' π : MonicPrime F,
      if π ∈ smallMonicPrimes F y then 0 else Real.log (singularLocalFactor F h π) := by
    have hsplit := hsum_log.sum_add_tsum_compl (s := smallMonicPrimes F y)
    have h1 : (∑' π : MonicPrime F, if π ∈ smallMonicPrimes F y then 0
        else Real.log (singularLocalFactor F h π)) =
        ∑' π : ↥((smallMonicPrimes F y : Set (MonicPrime F))ᶜ),
          Real.log (singularLocalFactor F h π.1) := by
      rw [tsum_subtype ((smallMonicPrimes F y : Set (MonicPrime F))ᶜ)
        (fun π => Real.log (singularLocalFactor F h π))]
      congr 1; ext π
      simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe]
      by_cases hπ : π ∈ smallMonicPrimes F y <;> simp [hπ]
    rw [h1]
    linarith
  -- Split tail into `π ∣ h` (`≤ (2/κ) / q^(y+1)`) and `π ∤ h` (`≤ 16 / q^(y+1)`).
  have hlog_dvd : ∀ π : MonicPrime F, y < π.1.natDegree → π.1 ∣ h →
      |Real.log (singularLocalFactor F h π)| ≤ 2 / q ^ (y + 1) := by
    intro π hgt hdvd
    rw [singularLocalFactor, ite_eq_left hdvd, Real.log_inv, abs_neg]
    have hqd : 3 ≤ q ^ π.1.natDegree := by
      calc (3 : ℝ) ≤ q := hq3
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ π.1.natDegree := pow_le_pow_right₀ (by linarith) π.2.2.natDegree_pos
    have hN : (polyNorm F π.1 : ℝ) = q ^ π.1.natDegree := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
    rw [hN]
    have h1m : 0 < 1 - (q ^ π.1.natDegree)⁻¹ := by
      have : (q ^ π.1.natDegree)⁻¹ ≤ 1 / 3 := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hqd
      linarith
    have hle0 : Real.log (1 - (q ^ π.1.natDegree)⁻¹) ≤ 0 :=
      Real.log_nonpos h1m.le (by linarith [inv_nonneg.mpr (by linarith : 0 ≤ q ^ π.1.natDegree)])
    rw [abs_of_nonpos hle0]
    have hlow := Real.one_sub_inv_le_log_of_pos h1m
    have hbound : (1 - (q ^ π.1.natDegree)⁻¹)⁻¹ - 1 ≤ 2 * (q ^ π.1.natDegree)⁻¹ := by
      have hne : q ^ π.1.natDegree ≠ 0 := by linarith
      have hne2 : 1 - (q ^ π.1.natDegree)⁻¹ ≠ 0 := h1m.ne'
      have hqd1 : q ^ π.1.natDegree - 1 ≠ 0 := by linarith
      have hEq : (1 - (q ^ π.1.natDegree)⁻¹)⁻¹ - 1 = (q ^ π.1.natDegree - 1)⁻¹ := by
        field_simp; ring
      rw [hEq]
      have : (q ^ π.1.natDegree - 1)⁻¹ ≤ 2 * (q ^ π.1.natDegree)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact this
    have hpow : (q ^ π.1.natDegree)⁻¹ ≤ (q ^ (y + 1))⁻¹ :=
      inv_anti₀ (pow_pos hqpos _) (pow_le_pow_right₀ (by linarith) hgt)
    rw [div_eq_mul_inv]
    linarith
  have hlog_ndvd : ∀ π : MonicPrime F, y < π.1.natDegree → ¬ π.1 ∣ h →
      |Real.log (singularLocalFactor F h π)| ≤ 8 * (q ^ (2 * π.1.natDegree))⁻¹ := by
    intro π hgt hndvd
    rw [singularLocalFactor, ite_eq_right hndvd]
    have hN : (polyNorm F π.1 : ℝ) = q ^ π.1.natDegree := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
    rw [hN]
    have hqd : 3 ≤ q ^ π.1.natDegree := by
      calc (3 : ℝ) ≤ q := hq3
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ π.1.natDegree := pow_le_pow_right₀ (by linarith) π.2.2.natDegree_pos
    let u : ℝ := ((q ^ π.1.natDegree - 1)⁻¹) ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu_le : u ≤ 1 / 4 := by
      have h1 : (q ^ π.1.natDegree - 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h1 2
      norm_num at h2; dsimp only [u]; rw [inv_pow]; exact h2
    have h1mu : 0 < 1 - u := by linarith
    rw [abs_of_nonpos (Real.log_nonpos h1mu.le (by linarith))]
    have hlow := Real.one_sub_inv_le_log_of_pos h1mu
    have hb1 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      have hEq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
      rw [hEq, div_le_iff₀ h1mu]
      nlinarith
    have hb2 : u ≤ 4 * (q ^ (2 * π.1.natDegree))⁻¹ := by
      have h1 : (q ^ π.1.natDegree - 1)⁻¹ ≤ 2 * (q ^ π.1.natDegree)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h1 2
      have h3 : (2 * (q ^ π.1.natDegree)⁻¹) ^ 2 = 4 * (q ^ (2 * π.1.natDegree))⁻¹ := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm π.1.natDegree 2]; norm_num
      linarith
    linarith
  -- Construct dominating summable bound `g1 + g2` on `MonicPrime F`.
  let Hbig : Finset (MonicPrime F) :=
    (OddTwin.DiagonalPrimeSieveMass.labelledFactors h hh.1).filter fun π => y < π.1.natDegree
  have hHbig_card : (Hbig.card : ℝ) ≤ 1 / κ := by
    have hmul : Hbig.card * (y + 1) ≤ n := by
      have hprod_dvd : (∏ π ∈ Hbig, π.1) ∣ h := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro π _ ρ _ hne
          exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            π.2.1 π.2.2 ρ.2.1 ρ.2.2 (fun hEq => hne (Subtype.ext hEq))
        · intro π hπ
          exact ((Polynomial.mem_normalizedFactors_iff hh.1).mp
            ((OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors hh.1 π).mp
              (Finset.mem_filter.mp hπ).1)).2.2
      have hdeg_le : (∑ π ∈ Hbig, π.1.natDegree) ≤ n := by
        rw [← natDegree_prod_of_monic Hbig (fun π => π.1) (fun π _ => π.2.1)]
        exact (natDegree_le_of_dvd hprod_dvd hh.1).trans (natDegree_le_of_admissibleShift hh)
      calc
        Hbig.card * (y + 1) = ∑ _π ∈ Hbig, (y + 1) := by simp
        _ ≤ ∑ π ∈ Hbig, π.1.natDegree := Finset.sum_le_sum fun π hπ => (Finset.mem_filter.mp hπ).2
        _ ≤ n := hdeg_le
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hmulR : (Hbig.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hκ0]
    have h1 : (Hbig.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
    nlinarith
  let g1 (π : MonicPrime F) : ℝ := if π ∈ Hbig then 2 / q ^ (y + 1) else 0
  let g2 (π : MonicPrime F) : ℝ :=
    if y < π.1.natDegree then 8 * (q ^ (2 * π.1.natDegree))⁻¹ else 0
  have hg1_sum : HasSum g1 ((Hbig.card : ℝ) * (2 / q ^ (y + 1))) := by
    have h1 : HasSum g1 (∑ π ∈ Hbig, g1 π) :=
      hasSum_sum_of_ne_finset_zero fun π hπ => by dsimp only [g1]; rw [ite_eq_right hπ]
    have h2 : (∑ π ∈ Hbig, g1 π) = (Hbig.card : ℝ) * (2 / q ^ (y + 1)) := by
      have hc : ∀ π ∈ Hbig, g1 π = 2 / q ^ (y + 1) := fun π hπ => by
        dsimp only [g1]; rw [ite_eq_left hπ]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rwa [h2] at h1
  have hg2_fin_le : ∀ s : Finset (MonicPrime F), ∑ π ∈ s, g2 π ≤ 16 / q ^ (y + 1) := by
    intro s
    let D := s.sup (fun π => π.1.natDegree)
    let U : Finset (MonicPrime F) :=
      ((Finset.Ioc y D).biUnion (primesAtDegree (F := F))).attach.image fun p =>
        let h := mem_primesAtDegree_iff.mp (Finset.mem_biUnion.mp p.2).choose_spec.2
        ⟨p.1, h.1, h.2.2⟩
    have hs_sub : (s.filter fun π => y < π.1.natDegree) ⊆ U := by
      intro π hπ
      obtain ⟨hπs, hπgt⟩ := Finset.mem_filter.mp hπ
      have hle : π.1.natDegree ≤ D := Finset.le_sup (f := fun π : MonicPrime F => π.1.natDegree) hπs
      have hmem : π.1 ∈ (Finset.Ioc y D).biUnion (primesAtDegree (F := F)) :=
        Finset.mem_biUnion.mpr ⟨π.1.natDegree, Finset.mem_Ioc.mpr ⟨hπgt, hle⟩,
          mem_primesAtDegree_iff.mpr ⟨π.2.1, rfl, π.2.2⟩⟩
      exact Finset.mem_image.mpr ⟨⟨π.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hsum_eq : (∑ π ∈ s, g2 π) = ∑ π ∈ s.filter (fun π => y < π.1.natDegree),
        8 * (q ^ (2 * π.1.natDegree))⁻¹ := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    calc
      (∑ π ∈ s.filter (fun π => y < π.1.natDegree), 8 * (q ^ (2 * π.1.natDegree))⁻¹)
        ≤ ∑ π ∈ U, 8 * (q ^ (2 * π.1.natDegree))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => by positivity
      _ = ∑ p ∈ (Finset.Ioc y D).biUnion (primesAtDegree (F := F)), 8 * (q ^ (2 * p.natDegree))⁻¹ := by
          dsimp only [U]
          rw [Finset.sum_image (by
            intro a _ b _ h
            exact Subtype.ext (congrArg (fun π : MonicPrime F => π.1) h))]
          exact Finset.sum_attach ((Finset.Ioc y D).biUnion (primesAtDegree (F := F)))
            (fun p => 8 * (q ^ (2 * p.natDegree))⁻¹)
      _ = ∑ d ∈ Finset.Ioc y D, ∑ p ∈ primesAtDegree (F := F) d, 8 * (q ^ (2 * p.natDegree))⁻¹ := by
          rw [Finset.sum_biUnion]
          intro d₁ _ d₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
      _ ≤ ∑ d ∈ Finset.Ioc y D, 8 * (q ^ d)⁻¹ := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdpos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
          have hcongr : ∀ p ∈ primesAtDegree (F := F) d,
              8 * (q ^ (2 * p.natDegree))⁻¹ = 8 * (q ^ (2 * d))⁻¹ := fun p hp => by
            rw [(mem_primesAtDegree_iff.mp hp).2.1]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_primesAtDegree_eq_card_P]
          have hN : (Nat.card (P F d) : ℝ) ≤ q ^ d := by
            have h1 := OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d hdpos
            have h2 : Nat.card (P F d) ≤ Fintype.card F ^ d :=
              (Nat.le_mul_of_pos_right _ hdpos).trans h1
            dsimp only [q]; exact_mod_cast h2
          calc
            (Nat.card (P F d) : ℝ) * (8 * (q ^ (2 * d))⁻¹)
              ≤ q ^ d * (8 * (q ^ (2 * d))⁻¹) := mul_le_mul_of_nonneg_right hN (by positivity)
            _ = 8 * (q ^ d)⁻¹ := by
                rw [two_mul, pow_add]; field_simp
      _ ≤ 16 / q ^ (y + 1) := by
          have hgeom : (∑ d ∈ Finset.Ioc y D, (q ^ d)⁻¹) ≤ 2 / q ^ (y + 1) := by
            have hshift : (∑ d ∈ Finset.Ioc y D, (q ^ d)⁻¹) ≤
                (q ^ (y + 1))⁻¹ * ∑ k ∈ Finset.range (D + 1), (q⁻¹) ^ k := by
              rw [Finset.mul_sum]
              have hsub : Finset.Ioc y D ⊆ (Finset.range (D + 1)).image (fun k => k + (y + 1)) := by
                intro d hd
                obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hd
                exact Finset.mem_image.mpr ⟨d - (y + 1), Finset.mem_range.mpr (by omega), by omega⟩
              calc
                (∑ d ∈ Finset.Ioc y D, (q ^ d)⁻¹)
                  ≤ ∑ d ∈ (Finset.range (D + 1)).image (fun k => k + (y + 1)), (q ^ d)⁻¹ :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
                _ = ∑ k ∈ Finset.range (D + 1), (q ^ (k + (y + 1)))⁻¹ := by
                    rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
                _ = ∑ k ∈ Finset.range (D + 1), (q ^ (y + 1))⁻¹ * (q⁻¹) ^ k := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [pow_add, mul_inv, inv_pow, mul_comm]
            have hsum_le : (∑ k ∈ Finset.range (D + 1), (q⁻¹) ^ k) ≤ 2 := by
              rw [geom_sum_eq (by exact (inv_lt_one_of_one_lt₀ (by linarith)).ne)]
              have hden : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
              have hEq : ((q⁻¹) ^ (D + 1) - 1) / (q⁻¹ - 1) = (1 - (q⁻¹) ^ (D + 1)) / (1 - q⁻¹) := by
                rw [← neg_div_neg_eq]
                congr 1 <;> ring
              rw [hEq, div_le_iff₀ hden]
              have hqinv : q⁻¹ ≤ 1 / 3 := by
                rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hq3
              linarith [pow_nonneg (inv_nonneg.mpr hqpos.le) (D + 1)]
            rw [div_eq_mul_inv, mul_comm]
            exact hshift.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          rw [← Finset.mul_sum]
          calc
            8 * ∑ d ∈ Finset.Ioc y D, (q ^ d)⁻¹
              ≤ 8 * (2 / q ^ (y + 1)) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
            _ = 16 / q ^ (y + 1) := by ring
  have hg2_summable : Summable g2 :=
    summable_of_sum_le (fun π => by dsimp only [g2]; split_ifs <;> positivity) hg2_fin_le
  have hg2_tsum_le : ∑' π : MonicPrime F, g2 π ≤ 16 / q ^ (y + 1) :=
    hg2_summable.tsum_le_of_sum_le hg2_fin_le
  have hTL_le : |T - L| ≤ (16 + 2 / κ) / q ^ (y + 1) := by
    rw [htail_eq]
    have hpt : ∀ π : MonicPrime F,
        ‖if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)‖ ≤
          g1 π + g2 π := by
      intro π
      rw [Real.norm_eq_abs]
      by_cases hmem : π ∈ smallMonicPrimes F y
      · rw [ite_eq_left hmem, abs_zero]
        exact add_nonneg (by dsimp only [g1]; split_ifs <;> positivity)
          (by dsimp only [g2]; split_ifs <;> positivity)
      · rw [ite_eq_right hmem]
        have hgt : y < π.1.natDegree := by
          by_contra hle
          apply hmem
          unfold smallMonicPrimes
          exact Finset.mem_image.mpr ⟨⟨π.1, mem_smallPrimes.mpr ⟨π.2.1, π.2.2, by omega⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩
        by_cases hdvd : π.1 ∣ h
        · have hπH : π ∈ Hbig := Finset.mem_filter.mpr
            ⟨(OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors hh.1 π).mpr
              ((Polynomial.mem_normalizedFactors_iff hh.1).mpr ⟨π.2.2, π.2.1, hdvd⟩), hgt⟩
          have h1 := hlog_dvd π hgt hdvd
          have h2 : 0 ≤ g2 π := by dsimp only [g2]; rw [ite_eq_left hgt]; positivity
          dsimp only [g1]; rw [ite_eq_left hπH]; linarith
        · have h1 := hlog_ndvd π hgt hdvd
          have h2 : 0 ≤ g1 π := by dsimp only [g1]; split_ifs <;> positivity
          dsimp only [g2]; rw [ite_eq_left hgt]; linarith
    have hdom_sum : Summable (fun π => g1 π + g2 π) := hg1_sum.summable.add hg2_summable
    have hf_sum : Summable (fun π : MonicPrime F =>
        if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)) :=
      hdom_sum.of_norm_bounded hpt
    have habs : |∑' π : MonicPrime F, if π ∈ smallMonicPrimes F y then (0 : ℝ)
        else Real.log (singularLocalFactor F h π)| ≤ ∑' π : MonicPrime F, (g1 π + g2 π) := by
      calc
        |∑' π, if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)|
          = ‖∑' π, if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' π, ‖if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)‖ :=
            norm_tsum_le_tsum_norm hf_sum.norm
        _ ≤ ∑' π, (g1 π + g2 π) := hf_sum.norm.tsum_le_tsum hpt hdom_sum
    have hsum_val : ∑' π : MonicPrime F, (g1 π + g2 π) ≤ (16 + 2 / κ) / q ^ (y + 1) := by
      rw [hg1_sum.summable.tsum_add hg2_summable, hg1_sum.tsum_eq]
      have h1 : (Hbig.card : ℝ) * (2 / q ^ (y + 1)) ≤ (2 / κ) / q ^ (y + 1) := by
        calc
          (Hbig.card : ℝ) * (2 / q ^ (y + 1))
            ≤ (1 / κ) * (2 / q ^ (y + 1)) := mul_le_mul_of_nonneg_right hHbig_card (by positivity)
          _ = (2 / κ) / q ^ (y + 1) := by ring
      have h2 := hg2_tsum_le
      have hadd : (2 / κ) / q ^ (y + 1) + 16 / q ^ (y + 1) = (16 + 2 / κ) / q ^ (y + 1) := by ring
      linarith
    exact habs.trans hsum_val
  -- Convert `|L - T| ≤ x ≤ 1` to `|exp(L - T) - 1| ≤ 2 * x`.
  rw [hratio]
  have hLT : |L - T| ≤ (16 + 2 / κ) / q ^ (y + 1) := by rw [abs_sub_comm]; exact hTL_le
  have hLT1 : |L - T| ≤ 1 := hLT.trans hsmall
  have hexp_bound : |Real.exp (L - T) - 1| ≤ 2 * |L - T| := by
    have h := Real.abs_exp_sub_one_le hLT1
    exact h
  calc
    |Real.exp (L - T) - 1| ≤ 2 * |L - T| := hexp_bound
    _ ≤ 2 * ((16 + 2 / κ) / q ^ (y + 1)) := by linarith
    _ = 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) := by dsimp only [q]; ring

end ElementaryPrimeAndSingularBounds

/-! ## Section 2: Rough-Fiber Factorization, Newton's Identities & AP Equidistribution via `HayesWeilRHAll` -/

section RoughFiberAndAPEquidistribution

variable {F : Type*} [Field F] [Fintype F]

/-- Monic irreducibles of exact degree `j` coprime to `Q`. -/
def reducedPrimesAt (Q : F[X]) (j : ℕ) : Finset F[X] :=
  (primesAtDegree (F := F) j).filter fun p => IsCoprime Q p

theorem mem_reducedPrimesAt {Q p : F[X]} {j : ℕ} :
    p ∈ reducedPrimesAt Q j ↔ p.Monic ∧ p.natDegree = j ∧ Irreducible p ∧ IsCoprime Q p := by
  simp [reducedPrimesAt, mem_primesAtDegree_iff, and_assoc]

/-- The finite set of `A ∈ M F n` that are `y`-rough, have factor-degree multiset `m.parts`,
and are coprime to `Q`. -/
def roughFiber (Q : F[X]) (n y : ℕ) (m : Nat.Partition n) : Finset (M F n) :=
  Finset.univ.filter fun A =>
    A.1 ∈ Rough F n y ∧ AsymmetricRough.factorDegreeType A.1 = m.parts ∧ IsCoprime Q A.1

/-- **Master Rough-Fiber Factorization Identity**:
For ANY multiplicative function `f : F[X] → A` on `reducedMonics Q`, summing `f` over
`roughFiber Q n y m` factors over distinct degrees `j ∈ m.parts.toFinset` into sums over
`m.parts.count j`-element subsets of `reducedPrimesAt Q j`. -/
theorem sum_roughFiber_mul_hom {A : Type*} [CommRing A]
    (Q : F[X]) (n y : ℕ) (m : Nat.Partition n) (hm : m ∈ roughPartitions n y)
    (f : F[X] → A) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : F[X], a.Monic → b.Monic → IsCoprime Q a → IsCoprime Q b →
      f (a * b) = f a * f b) :
    (∑ X ∈ roughFiber Q n y m, f X.1) =
      ∏ j ∈ m.parts.toFinset,
        ∑ S ∈ (reducedPrimesAt Q j).powersetCard (m.parts.count j), ∏ p ∈ S, f p := by
  have hfprod : ∀ (s : Finset F[X]),
      (∀ p ∈ s, p.Monic ∧ IsCoprime Q p) →
      f (∏ p ∈ s, p) = ∏ p ∈ s, f p := by
    intro s hg
    induction s using Finset.induction_on with
    | empty => simp [hf1]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha' := hg a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, p.Monic ∧ IsCoprime Q p :=
        fun p hp => hg p (Finset.mem_insert_of_mem hp)
      have hsm : (∏ p ∈ s, p).Monic := monic_prod_of_monic s id fun p hp => (hs' p hp).1
      have hsc : IsCoprime Q (∏ p ∈ s, p) := IsCoprime.prod_right fun p hp => (hs' p hp).2
      rw [hfmul _ _ ha'.1 hsm ha'.2 hsc, ih hs']
  -- Expand the RHS product of sums via `Fintype.prod_sum` over `Choice := ∀ j : ↥m.parts.toFinset, ...`.
  let Choice := ∀ j : ↥m.parts.toFinset, ↥((reducedPrimesAt Q j.1).powersetCard (m.parts.count j.1))
  have hRHS :
      (∏ j ∈ m.parts.toFinset,
        ∑ S ∈ (reducedPrimesAt Q j).powersetCard (m.parts.count j), ∏ p ∈ S, f p) =
      ∑ c : Choice, ∏ j : ↥m.parts.toFinset, ∏ p ∈ (c j).1, f p := by
    rw [← Finset.prod_coe_sort m.parts.toFinset]
    have hinner : ∀ j : ↥m.parts.toFinset,
        (∑ S ∈ (reducedPrimesAt Q j.1).powersetCard (m.parts.count j.1), ∏ p ∈ S, f p) =
        ∑ S : ↥((reducedPrimesAt Q j.1).powersetCard (m.parts.count j.1)), ∏ p ∈ S.1, f p :=
      fun j => (Finset.sum_coe_sort _ _).symm
    rw [Finset.prod_congr rfl (fun j _ => hinner j), Fintype.prod_sum]
  rw [hRHS]
  -- Construct an explicit bijection `e : Choice ≃ ↥(roughFiber Q n y m)`.
  let prodOf (c : Choice) : F[X] := ∏ j : ↥m.parts.toFinset, ∏ p ∈ (c j).1, p
  have hdisj_c : ∀ (c : Choice) (j₁ j₂ : ↥m.parts.toFinset), j₁ ≠ j₂ →
      Disjoint (c j₁).1 (c j₂).1 := by
    intro c j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j₁).2).1 hp₁)).2.1
    have h2 := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j₂).2).1 hp₂)).2.1
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hprod_eq_biUnion : ∀ c : Choice,
      prodOf c = ∏ p ∈ (Finset.univ.biUnion fun j : ↥m.parts.toFinset => (c j).1), p := by
    intro c
    rw [Finset.prod_biUnion (fun j₁ _ j₂ _ hne => hdisj_c c j₁ j₂ hne)]
  have hU_props : ∀ (c : Choice),
      let U := Finset.univ.biUnion fun j : ↥m.parts.toFinset => (c j).1
      (∀ p ∈ U, p.Monic ∧ Irreducible p ∧ IsCoprime Q p ∧ y < p.natDegree) ∧
      (prodOf c).Monic ∧ Squarefree (prodOf c) ∧ (prodOf c).natDegree = n ∧
      AsymmetricRough.factorSet (prodOf c) = U ∧
      AsymmetricRough.factorDegreeType (prodOf c) = m.parts ∧
      IsCoprime Q (prodOf c) := by
    intro c
    let U := Finset.univ.biUnion fun j : ↥m.parts.toFinset => (c j).1
    have hUp : ∀ p ∈ U, p.Monic ∧ Irreducible p ∧ IsCoprime Q p ∧ y < p.natDegree := by
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      have hr := mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j).2).1 hpj)
      have hjgt : y < j.1 := mem_roughPartitions.mp hm j.1 (Multiset.mem_toFinset.mp j.2)
      exact ⟨hr.1, hr.2.2.1, hr.2.2.2, hr.2.1.symm ▸ hjgt⟩
    have hPm : (prodOf c).Monic := by
      rw [hprod_eq_biUnion c]
      exact monic_prod_of_monic U id fun p hp => (hUp p hp).1
    have hnorm : normalizedFactors (prodOf c) = U.val := by
      rw [hprod_eq_biUnion c, show (∏ p ∈ U, p) = U.val.prod by simp [Finset.prod_val],
        normalizedFactors_prod_eq _ fun p hp => (hUp p hp).2.1]
      calc
        U.val.map normalize = U.val.map id :=
          Multiset.map_congr rfl fun p hp => (hUp p hp).1.normalize_eq_self
        _ = U.val := Multiset.map_id _
    have hsq : Squarefree (prodOf c) :=
      (squarefree_iff_nodup_normalizedFactors hPm.ne_zero).mpr (hnorm.symm ▸ U.nodup)
    have hfs : AsymmetricRough.factorSet (prodOf c) = U := by
      unfold AsymmetricRough.factorSet
      rw [hnorm, Finset.val_toFinset]
    have hcop : IsCoprime Q (prodOf c) := by
      rw [hprod_eq_biUnion c]
      exact IsCoprime.prod_right fun p hp => (hUp p hp).2.2.1
    have hfdt : AsymmetricRough.factorDegreeType (prodOf c) = m.parts := by
      unfold AsymmetricRough.factorDegreeType
      rw [hnorm]
      ext d
      rw [Multiset.count_map]
      change (U.filter fun p => d = p.natDegree).card = m.parts.count d
      by_cases hd : d ∈ m.parts.toFinset
      · have hfilt : (U.filter fun p => d = p.natDegree) = (c ⟨d, hd⟩).1 := by
          ext p
          simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, hpj⟩, hpd⟩
            have hj := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j).2).1 hpj)).2.1
            have hjeq : j = ⟨d, hd⟩ := Subtype.ext (hj.symm.trans hpd.symm)
            exact hjeq ▸ hpj
          · intro hpd
            have h1 := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c ⟨d, hd⟩).2).1 hpd)).2.1
            exact ⟨⟨⟨d, hd⟩, hpd⟩, h1.symm⟩
        rw [hfilt, (Finset.mem_powersetCard.mp (c ⟨d, hd⟩).2).2]
      · have hfilt : (U.filter fun p => d = p.natDegree) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp hpd
          obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
          have hj := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j).2).1 hpj)).2.1
          exact hd (hpd ▸ hj ▸ j.2)
        rw [hfilt, Finset.card_empty, Multiset.count_eq_zero_of_notMem (by simpa using hd)]
    have hdeg : (prodOf c).natDegree = n := by
      rw [hprod_eq_biUnion c]
      have hd1 : (∏ p ∈ U, p).natDegree = ∑ p ∈ U, p.natDegree :=
        natDegree_prod_of_monic U id fun p hp => (hUp p hp).1
      rw [hd1]
      change (U.val.map Polynomial.natDegree).sum = n
      rw [← hnorm]
      exact (congrArg Multiset.sum hfdt).trans m.parts_sum
    exact ⟨hUp, hPm, hsq, hdeg, hfs, hfdt, hcop⟩
  let hEquiv : Choice ≃ ↥(roughFiber Q n y m) := {
    toFun := fun c =>
      let H := hU_props c
      ⟨⟨prodOf c, H.2.1, H.2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (AsymmetricRough.mem_rough_iff_factors n y).mpr
            ⟨⟨H.2.1, H.2.2.2.1⟩, H.2.2.1, fun p hp => (H.1 p (H.2.2.2.2.1 ▸ hp)).2.2.2⟩,
          H.2.2.2.2.2.1, H.2.2.2.2.2.2⟩⟩
    invFun := fun ⟨X, hX⟩ =>
      let H := (Finset.mem_filter.mp hX).2
      fun j => ⟨(AsymmetricRough.factorSet X.1).filter fun p => p.natDegree = j.1,
        Finset.mem_powersetCard.mpr ⟨fun p hp => by
          obtain ⟨hpf, hpd⟩ := Finset.mem_filter.mp hp
          have hmf := (AsymmetricRough.mem_factorSet X.2.1.ne_zero).mp hpf
          exact mem_reducedPrimesAt.mpr ⟨hmf.2.1, hpd, hmf.1, IsCoprime.mono dvd_rfl hmf.2.2 H.2.2⟩,
          by rw [card_factorSet_degree_eq_count X.2.1 H.1.2.1 j.1, H.2.1]⟩⟩
    left_inv := fun c => by
      funext j
      apply Subtype.ext
      ext p
      have H := hU_props c
      simp only [Finset.mem_filter, H.2.2.2.2.1, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k, hpk⟩, hpd⟩
        have hk := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c k).2).1 hpk)).2.1
        have hkj : k = j := Subtype.ext (hk.symm.trans hpd)
        exact hkj ▸ hpk
      · intro hpj
        have hj := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j).2).1 hpj)).2.1
        exact ⟨⟨j, hpj⟩, hj⟩
    right_inv := fun ⟨X, hX⟩ => by
      have H := (Finset.mem_filter.mp hX).2
      apply Subtype.ext; apply Subtype.ext
      change prodOf _ = X.1
      rw [hprod_eq_biUnion]
      have hUeq : (Finset.univ.biUnion fun j : ↥m.parts.toFinset =>
          (AsymmetricRough.factorSet X.1).filter fun p => p.natDegree = j.1) =
          AsymmetricRough.factorSet X.1 := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hp, _⟩; exact hp
        · intro hp
          have hdeg_mem : p.natDegree ∈ m.parts.toFinset := by
            rw [Multiset.mem_toFinset, ← H.2.1]
            unfold AsymmetricRough.factorDegreeType
            exact Multiset.mem_map.mpr ⟨p, Multiset.mem_toFinset.mp hp, rfl⟩
          exact ⟨⟨p.natDegree, hdeg_mem⟩, hp, rfl⟩
      rw [hUeq]
      exact prod_factorSet_eq X.2.1 H.1.2.1 }
  rw [← Finset.sum_coe_sort (roughFiber Q n y m) (fun X => f X.1),
    ← Equiv.sum_comp hEquiv (fun X : ↥(roughFiber Q n y m) => f X.1.1)]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only [hEquiv, Equiv.coe_fn_mk]
  rw [hprod_eq_biUnion c, hfprod _ (fun p hp => let H := (hU_props c).1 p hp; ⟨H.1, H.2.2.1⟩),
    Finset.prod_biUnion (fun j₁ _ j₂ _ hne => hdisj_c c j₁ j₂ hne)]

/-- Exact cardinality of `roughFiber Q n y m` as a product of binomial coefficients. -/
theorem card_roughFiber_eq_prod_choose (Q : F[X]) (n y : ℕ) (m : Nat.Partition n)
    (hm : m ∈ roughPartitions n y) :
    ((roughFiber Q n y m).card : ℝ) =
      ∏ j ∈ m.parts.toFinset, (((reducedPrimesAt Q j).card).choose (m.parts.count j) : ℝ) := by
  have h := sum_roughFiber_mul_hom (F := F) Q n y m hm (fun _ => (1 : ℝ)) rfl (fun _ _ _ _ _ _ => by ring)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_const_one,
    Finset.card_powersetCard] at h
  exact h

/-- Quantitative comparison between `(roughFiber Q n y m).card` and `(q^n / n) * lambdaWeight n m`. -/
theorem roughFiber_card_bounds (hq : 3 ≤ Fintype.card F) {Q : F[X]} (hQm : Q.Monic)
    {n y : ℕ} (hn : 0 < n) (hQdeg : Q.natDegree ≤ n) (m : Nat.Partition n)
    (hm : m ∈ roughPartitions n y)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (y + 1) ≤ 1) :
    let q : ℝ := (Fintype.card F : ℝ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    ((roughFiber Q n y m).card : ℝ) ≤ (q ^ n / (n : ℝ)) * lambdaWeight n m ∧
    (q ^ n / (n : ℝ)) * lambdaWeight n m - ((roughFiber Q n y m).card : ℝ) ≤
      (m.parts.card : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m) := by
  dsimp only
  let q : ℝ := (Fintype.card F : ℝ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hsq_ge1 : 1 ≤ Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 ≤ q := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hδ0_nonneg : 0 ≤ δ₀ := by positivity
  have hMain_eq : (q ^ n / (n : ℝ)) * lambdaWeight n m =
      ∏ j ∈ m.parts.toFinset,
        ((q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ)) := by
    rw [lambdaWeight_eq_mul_partitionWeight]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : (q ^ n / (n : ℝ)) * ((n : ℝ) * partitionWeight m.parts) = q ^ n * partitionWeight m.parts := by
      field_simp
    rw [h1]
    have hqn : q ^ n = ∏ j ∈ m.parts.toFinset, (q ^ j) ^ (m.parts.count j) := by
      have hsum : n = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
        calc
          n = m.parts.sum := m.parts_sum.symm
          _ = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
              simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts)
      calc
        q ^ n = q ^ (∑ j ∈ m.parts.toFinset, m.parts.count j * j) := congrArg (q ^ ·) hsum
        _ = ∏ j ∈ m.parts.toFinset, q ^ (m.parts.count j * j) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ = ∏ j ∈ m.parts.toFinset, (q ^ j) ^ (m.parts.count j) :=
            Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
    rw [hqn, partitionWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  rw [card_roughFiber_eq_prod_choose Q n y m hm, hMain_eq]
  -- Compare each factor `C(N_j, a_j)` with `(q^j / j)^{a_j} / a_j!`.
  have hfactor : ∀ j ∈ m.parts.toFinset,
      ((1 - δ₀) ^ (m.parts.count j)) *
          ((q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ)) ≤
        (((reducedPrimesAt Q j).card).choose (m.parts.count j) : ℝ) ∧
      (((reducedPrimesAt Q j).card).choose (m.parts.count j) : ℝ) ≤
        (q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ) := by
    intro j hj
    have hjmem : j ∈ m.parts := Multiset.mem_toFinset.mp hj
    have hjpos : 0 < j := m.parts_pos hjmem
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hjpos
    have hjgt : y + 1 ≤ j := mem_roughPartitions.mp hm j hjmem
    have hjle : j ≤ n := (Multiset.le_sum_of_mem hjmem).trans_eq m.parts_sum
    let N := (reducedPrimesAt Q j).card
    let a := m.parts.count j
    have ha_le_n : a ≤ n := by
      have h1 : a ≤ m.parts.sum := by
        calc a = a * 1 := (Nat.mul_one a).symm
          _ ≤ a * j := Nat.mul_le_mul_left a hjpos
          _ ≤ ∑ i ∈ m.parts.toFinset, m.parts.count i * i :=
              Finset.single_le_sum (f := fun i => m.parts.count i * i) (fun _ _ => Nat.zero_le _) hj
          _ = m.parts.sum := by simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts).symm
      exact h1.trans_eq m.parts_sum
    have hP_bd := card_P_mul_deg_bounds (F := F) hq hjpos
    have hN_le_P : N ≤ Nat.card (P F j) := by
      rw [← card_primesAtDegree_eq_card_P (F := F) j]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hN_le_M : (N : ℝ) ≤ q ^ j / (j : ℝ) := by
      rw [le_div_iff₀ hjR]
      have h1 : N * j ≤ Fintype.card F ^ j :=
        (Nat.mul_le_mul_right j hN_le_P).trans (by rw [mul_comm]; exact hP_bd.1)
      dsimp only [q]; exact_mod_cast h1
    -- Lower bound `N ≥ Nat.card (P F j) - Q.natDegree`.
    have hbad_le : ((primesAtDegree (F := F) j).filter fun p => ¬ IsCoprime Q p).card ≤ Q.natDegree := by
      let B := (primesAtDegree (F := F) j).filter fun p => ¬ IsCoprime Q p
      have hprod_dvd : (∏ p ∈ B, p) ∣ Q := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro p hp r hr hne
          have hp' := mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hp).1
          have hr' := mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hr).1
          exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            hp'.1 hp'.2.2 hr'.1 hr'.2.2 hne
        · intro p hp
          have hp' := mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hp).1
          have hnc := (Finset.mem_filter.mp hp).2
          exact hp'.2.2.dvd_iff_not_isCoprime.mpr fun h => hnc h.symm
      have hmon : ∀ p ∈ B, p.Monic := fun p hp => (mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hp).1).1
      calc
        B.card = ∑ _p ∈ B, 1 := by simp
        _ ≤ ∑ p ∈ B, p.natDegree := Finset.sum_le_sum fun p hp =>
            (mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hp).1).2.2.natDegree_pos
        _ = (∏ p ∈ B, p).natDegree := (natDegree_prod_of_monic B id hmon).symm
        _ ≤ Q.natDegree := natDegree_le_of_dvd hprod_dvd hQm.ne_zero
    have hN_ge : q ^ j / (j : ℝ) - q ^ (j / 2 + 1) / (j : ℝ) - (n : ℝ) ≤ (N : ℝ) := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := primesAtDegree (F := F) j) (p := fun p => IsCoprime Q p)
      rw [card_primesAtDegree_eq_card_P] at hsplit
      have hsplit' : N + ((primesAtDegree (F := F) j).filter fun p => ¬ IsCoprime Q p).card = Nat.card (P F j) :=
        hsplit
      have h1 : (Nat.card (P F j) : ℝ) - (n : ℝ) ≤ (N : ℝ) := by
        have hnat : Nat.card (P F j) ≤ N + n := by omega
        have hR : (Nat.card (P F j) : ℝ) ≤ (N : ℝ) + (n : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : q ^ j / (j : ℝ) - q ^ (j / 2 + 1) / (j : ℝ) ≤ (Nat.card (P F j) : ℝ) := by
        have hR : q ^ j ≤ (j : ℝ) * (Nat.card (P F j) : ℝ) + q ^ (j / 2 + 1) := by
          dsimp only [q]; exact_mod_cast hP_bd.2
        have hdiv := div_le_div_of_nonneg_right hR hjR.le
        rw [add_div, mul_div_cancel_left₀ _ hjR.ne'] at hdiv
        linarith
      linarith
    -- Descending factorial identity `C(N, a) = (∏_{i < a} (N - i)) / a!`.
    have hchoose_eq : (N.choose a : ℝ) =
        (∏ i ∈ Finset.range a, ((N - i : ℕ) : ℝ)) / (Nat.factorial a : ℝ) := by
      have hnat : N.choose a * Nat.factorial a = N.descFactorial a := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose N a).symm
      have hdesc : (N.descFactorial a : ℝ) = ∏ i ∈ Finset.range a, ((N - i : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hfne : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      rw [eq_div_iff hfne, ← hdesc]
      exact_mod_cast hnat
    have hfa_pos : (0 : ℝ) < (Nat.factorial a : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
    constructor
    · -- Lower bound: for every `i < a`, `(1 - δ₀) * (q^j / j) ≤ N - i`.
      have hterm_lo : ∀ i ∈ Finset.range a,
          (1 - δ₀) * (q ^ j / (j : ℝ)) ≤ ((N - i : ℕ) : ℝ) := by
        intro i hi
        have hilt : i < a := Finset.mem_range.mp hi
        have hdiff : (1 - δ₀) * (q ^ j / (j : ℝ)) ≤ (N : ℝ) - (i : ℝ) := by
          have h1 : q ^ (j / 2 + 1) / (j : ℝ) + (n : ℝ) + (i : ℝ) ≤ δ₀ * (q ^ j / (j : ℝ)) := by
            have hpow1 : q ^ (j / 2 + 1) / q ^ j ≤ q / (Real.sqrt q) ^ (y + 1) := by
              have hsq2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
              have hqd : q ^ j = (Real.sqrt q) ^ (2 * j) := by rw [pow_mul, hsq2]
              have hqd2 : q ^ (j / 2) = (Real.sqrt q) ^ (2 * (j / 2)) := by rw [pow_mul, hsq2]
              rw [pow_succ, mul_div_assoc, hqd, hqd2,
                show (Real.sqrt q) ^ (2 * j) = (Real.sqrt q) ^ j * (Real.sqrt q) ^ j by
                  rw [← pow_add, two_mul]]
              have hnum : (Real.sqrt q) ^ (2 * (j / 2)) ≤ (Real.sqrt q) ^ j :=
                pow_le_pow_right₀ hsq_ge1 (Nat.mul_div_le j 2)
              have hsp : 0 < (Real.sqrt q) ^ j := pow_pos hsq_pos j
              have hstep1 : (Real.sqrt q) ^ (2 * (j / 2)) / ((Real.sqrt q) ^ j * (Real.sqrt q) ^ j) ≤
                  ((Real.sqrt q) ^ j)⁻¹ := by
                calc
                  _ ≤ (Real.sqrt q) ^ j / ((Real.sqrt q) ^ j * (Real.sqrt q) ^ j) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
                  _ = ((Real.sqrt q) ^ j)⁻¹ := by field_simp
              have hstep2 : ((Real.sqrt q) ^ j)⁻¹ ≤ ((Real.sqrt q) ^ (y + 1))⁻¹ :=
                inv_anti₀ (pow_pos hsq_pos _) (pow_le_pow_right₀ hsq_ge1 hjgt)
              calc
                (Real.sqrt q) ^ (2 * (j / 2)) * (q / ((Real.sqrt q) ^ j * (Real.sqrt q) ^ j))
                  = ((Real.sqrt q) ^ (2 * (j / 2)) / ((Real.sqrt q) ^ j * (Real.sqrt q) ^ j)) * q := by ring
                _ ≤ ((Real.sqrt q) ^ (y + 1))⁻¹ * q :=
                    mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hqpos.le
                _ = q / (Real.sqrt q) ^ (y + 1) := by rw [div_eq_mul_inv, mul_comm]
            have hpow2 : (j : ℝ) * ((n : ℝ) + (i : ℝ)) / q ^ j ≤ 2 * (n : ℝ) ^ 2 / (Real.sqrt q) ^ (y + 1) := by
              have hni : (j : ℝ) * ((n : ℝ) + (i : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
                have hjR' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjle
                have hiR' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hilt.le.trans ha_le_n)
                nlinarith
              have hqj_ge : (Real.sqrt q) ^ (y + 1) ≤ q ^ j := by
                have hsq2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
                rw [show q ^ j = (Real.sqrt q) ^ (2 * j) by rw [pow_mul, hsq2]]
                exact pow_le_pow_right₀ hsq_ge1 (by omega)
              exact div_le_div₀ (by positivity) hni (pow_pos hsq_pos _) hqj_ge
            have htot : q ^ (j / 2 + 1) / q ^ j + (j : ℝ) * ((n : ℝ) + (i : ℝ)) / q ^ j ≤ δ₀ := by
              dsimp only [δ₀]; rw [add_div]; linarith
            have hmul := mul_le_mul_of_nonneg_right htot (by positivity : (0 : ℝ) ≤ q ^ j / (j : ℝ))
            have hEqL : (q ^ (j / 2 + 1) / q ^ j + (j : ℝ) * ((n : ℝ) + (i : ℝ)) / q ^ j) *
                (q ^ j / (j : ℝ)) = q ^ (j / 2 + 1) / (j : ℝ) + (n : ℝ) + (i : ℝ) := by
              have hqn : q ^ j ≠ 0 := by positivity
              field_simp; ring
            linarith
          linarith
        have hnonneg : 0 ≤ (1 - δ₀) * (q ^ j / (j : ℝ)) :=
          mul_nonneg (sub_nonneg.mpr hδ1) (by positivity)
        have hi_le_N : i ≤ N := by
          have : (i : ℝ) ≤ (N : ℝ) := by linarith
          exact_mod_cast this
        rw [Nat.cast_sub hi_le_N]
        exact hdiff
      rw [hchoose_eq, ← mul_div_assoc, ← mul_pow]
      refine div_le_div_of_nonneg_right ?_ hfa_pos.le
      calc
        ((1 - δ₀) * (q ^ j / (j : ℝ))) ^ a
          = ∏ _i ∈ Finset.range a, ((1 - δ₀) * (q ^ j / (j : ℝ))) := by simp
        _ ≤ ∏ i ∈ Finset.range a, ((N - i : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (sub_nonneg.mpr hδ1) (by positivity)) hterm_lo
    · -- Upper bound: for every `i < a`, `N - i ≤ q^j / j`.
      rw [hchoose_eq]
      refine div_le_div_of_nonneg_right ?_ hfa_pos.le
      calc
        (∏ i ∈ Finset.range a, ((N - i : ℕ) : ℝ))
          ≤ ∏ _i ∈ Finset.range a, (q ^ j / (j : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
              (Nat.cast_le.mpr (Nat.sub_le N i)).trans hN_le_M
        _ = (q ^ j / (j : ℝ)) ^ a := by rw [Finset.prod_const, Finset.card_range]
  constructor
  · exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j hj => (hfactor j hj).2
  · have hprod_lo :
        (1 - δ₀) ^ m.parts.card *
          (∏ j ∈ m.parts.toFinset,
            ((q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ))) ≤
          ∏ j ∈ m.parts.toFinset, (((reducedPrimesAt Q j).card).choose (m.parts.count j) : ℝ) := by
      have hpow_card : (1 - δ₀) ^ m.parts.card =
          ∏ j ∈ m.parts.toFinset, (1 - δ₀) ^ (m.parts.count j) := by
        rw [← Multiset.toFinset_sum_count_eq m.parts, ← Finset.prod_pow_eq_pow_sum]
      rw [hpow_card, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀
        (fun j _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr hδ1) _) (by positivity))
        fun j hj => (hfactor j hj).1
    have hbern : 1 - (m.parts.card : ℝ) * δ₀ ≤ (1 - δ₀) ^ m.parts.card := by
      have h := one_add_mul_le_pow (a := -δ₀) (by linarith : (-2 : ℝ) ≤ -δ₀) m.parts.card
      have h1 : 1 - (m.parts.card : ℝ) * δ₀ = 1 + (m.parts.card : ℝ) * (-δ₀) := by ring
      have h2 : 1 - δ₀ = 1 + (-δ₀) := by ring
      rw [h1, h2]
      exact h
    have hP0 : 0 ≤ ∏ j ∈ m.parts.toFinset,
        ((q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hstep := mul_le_mul_of_nonneg_right hbern hP0
    linarith

/-! ### Newton's Elementary Symmetric Polynomial Identities -/

/-- `k`-th elementary symmetric sum `e_k(S, f) = ∑_{T ⊆ S, |T| = k} ∏_{x ∈ T} f(x)`. -/
def elemSymm {α : Type*} [DecidableEq α] (k : ℕ) (S : Finset α) (f : α → ℂ) : ℂ :=
  ∑ T ∈ S.powersetCard k, ∏ x ∈ T, f x

/-- `k`-th power sum `p_k(S, f) = ∑_{x ∈ S} f(x)^k`. -/
def powerSum {α : Type*} (k : ℕ) (S : Finset α) (f : α → ℂ) : ℂ :=
  ∑ x ∈ S, f x ^ k

theorem elemSymm_zero {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ) :
    elemSymm 0 S f = 1 := by
  simp [elemSymm]

theorem elemSymm_empty_succ {α : Type*} [DecidableEq α] (k : ℕ) (f : α → ℂ) :
    elemSymm (k + 1) (∅ : Finset α) f = 0 := by
  unfold elemSymm
  refine Finset.sum_eq_zero fun T hT => ?_
  have h1 := Finset.subset_empty.mp (Finset.mem_powersetCard.mp hT).1
  have h2 := (Finset.mem_powersetCard.mp hT).2
  subst h1
  simp at h2

theorem elemSymm_insert_succ {α : Type*} [DecidableEq α] {a : α} {S : Finset α}
    (ha : a ∉ S) (k : ℕ) (f : α → ℂ) :
    elemSymm (k + 1) (insert a S) f = elemSymm (k + 1) S f + f a * elemSymm k S f := by
  unfold elemSymm
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.prod_insert haT]
    · intro T₁ hT₁ T₂ hT₂ hEq
      have ha₁ : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
      have ha₂ : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
      have := congrArg (fun U => U.erase a) hEq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
  · rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT₂
    exact ha ((Finset.mem_powersetCard.mp hT₁).1 (Finset.mem_insert_self a U))

/-- **Newton's Identity** on an arbitrary finite set `S` and `f : α → ℂ`:
`m * e_m(S, f) = ∑_{k=1}^m (-1)^{k-1} p_k(S, f) * e_{m - k}(S, f)`. -/
theorem newton_elemSymm {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ) :
    ∀ m : ℕ, (m : ℂ) * elemSymm m S f =
      ∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m - k) S f := by
  induction S using Finset.induction_on with
  | empty =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [elemSymm_empty_succ, mul_zero]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [powerSum]
  | @insert a S ha ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      let c : ℂ := f a
      have hP : ∀ k, powerSum k (insert a S) f = powerSum k S f + c ^ k := fun k => by
        unfold powerSum; rw [Finset.sum_insert ha, add_comm]
      have hE : ∀ r, elemSymm r (insert a S) f =
          elemSymm r S f + if r = 0 then 0 else c * elemSymm (r - 1) S f := fun r => by
        cases r with
        | zero => simp [elemSymm_zero]
        | succ r => simp [elemSymm_insert_succ ha, c]
      have hIcc_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot_mem : m + 1 ∉ Finset.Icc 1 m := by simp
      -- Expand the RHS on `insert a S`.
      have hRHS_expand :
          (∑ k ∈ Finset.Icc 1 (m + 1),
              (-1 : ℂ) ^ (k - 1) * powerSum k (insert a S) f * elemSymm (m + 1 - k) (insert a S) f) =
          (∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m + 1 - k) S f) +
          c * (∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m - k) S f) +
          ((∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℂ) ^ (k - 1) * c ^ k * elemSymm (m + 1 - k) S f) +
            ∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * c ^ (k + 1) * elemSymm (m - k) S f) := by
        rw [hIcc_split, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem]
        simp only [Nat.sub_self, elemSymm_zero, hP, mul_one]
        have hbody :
            (∑ k ∈ Finset.Icc 1 m,
                (-1 : ℂ) ^ (k - 1) * (powerSum k S f + c ^ k) * elemSymm (m + 1 - k) (insert a S) f) =
            ∑ k ∈ Finset.Icc 1 m,
              ((-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m + 1 - k) S f +
                c * ((-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m - k) S f) +
                ((-1 : ℂ) ^ (k - 1) * c ^ k * elemSymm (m + 1 - k) S f +
                  (-1 : ℂ) ^ (k - 1) * c ^ (k + 1) * elemSymm (m - k) S f)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkle : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hsub_ne : m + 1 - k ≠ 0 := by omega
          have hsub_pred : m + 1 - k - 1 = m - k := by omega
          rw [hE (m + 1 - k), ite_eq_right hsub_ne, hsub_pred, pow_succ]
          ring
        rw [hbody, Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
        ring
      -- Telescope the `c ^ k` sums to `c * elemSymm m S f`.
      have htele :
          (∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℂ) ^ (k - 1) * c ^ k * elemSymm (m + 1 - k) S f) +
            (∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * c ^ (k + 1) * elemSymm (m - k) S f) =
          c * elemSymm m S f := by
        have hI1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hI1, Finset.sum_insert (show 1 ∉ Finset.Icc 2 (m + 1) by simp)]
        have hshift :
            (∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * c ^ (k + 1) * elemSymm (m - k) S f) =
            -(∑ j ∈ Finset.Icc 2 (m + 1), (-1 : ℂ) ^ (j - 1) * c ^ j * elemSymm (m + 1 - j) S f) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_nbij' (fun k => k + 1) (fun j => j - 1)
            (fun k hk => by
              have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun j hj => by
              have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ => by omega)
            (fun j hj => by have := Finset.mem_Icc.mp hj; omega)
            (fun k hk => by
              have h1 := (Finset.mem_Icc.mp hk).1
              have hsub1 : k + 1 - 1 = (k - 1) + 1 := by omega
              have hsub2 : m + 1 - (k + 1) = m - k := by omega
              rw [hsub1, hsub2, pow_succ]
              ring)
        rw [hshift]
        simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.add_sub_cancel]
        ring
      rw [hRHS_expand, htele, ← ih (m + 1), ← ih m, elemSymm_insert_succ ha]
      push_cast
      ring

/-- Inductive norm bound on elementary symmetric sums from power-sum bounds:
if `1 ≤ M`, `0 ≤ B`, and `∀ k ∈ Icc 1 a, ‖p_k‖ ≤ M * B^k`, then `‖e_a‖ ≤ M^a * B^a`. -/
theorem norm_elemSymm_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ)
    {M B : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) :
    ∀ a : ℕ, (∀ k ∈ Finset.Icc 1 a, ‖powerSum k S f‖ ≤ M * B ^ k) →
      ‖elemSymm a S f‖ ≤ M ^ a * B ^ a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro hp
    cases a with
    | zero => simp [elemSymm_zero]
    | succ a =>
      have hnew := newton_elemSymm S f (a + 1)
      have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos a)
      have hnorm_lhs : ((a + 1 : ℕ) : ℝ) * ‖elemSymm (a + 1) S f‖ =
          ‖((a + 1 : ℕ) : ℂ) * elemSymm (a + 1) S f‖ := by
        rw [norm_mul, Complex.norm_natCast]
      have hbound : ‖((a + 1 : ℕ) : ℂ) * elemSymm (a + 1) S f‖ ≤
          ((a + 1 : ℕ) : ℝ) * (M ^ (a + 1) * B ^ (a + 1)) := by
        rw [hnew]
        calc
          ‖∑ k ∈ Finset.Icc 1 (a + 1),
              (-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (a + 1 - k) S f‖
            ≤ ∑ k ∈ Finset.Icc 1 (a + 1),
                ‖(-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (a + 1 - k) S f‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 (a + 1), (M ^ (a + 1) * B ^ (a + 1)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 := (Finset.mem_Icc.mp hk).1
              have hka := (Finset.mem_Icc.mp hk).2
              rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              have hpk := hp k hk
              have hek : ‖elemSymm (a + 1 - k) S f‖ ≤ M ^ (a + 1 - k) * B ^ (a + 1 - k) :=
                ih (a + 1 - k) (by omega) fun j hj => hp j (Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by omega)⟩)
              calc
                ‖powerSum k S f‖ * ‖elemSymm (a + 1 - k) S f‖
                  ≤ (M * B ^ k) * (M ^ (a + 1 - k) * B ^ (a + 1 - k)) :=
                    mul_le_mul hpk hek (norm_nonneg _) (by positivity)
                _ = (M ^ (1 + (a + 1 - k))) * (B ^ (k + (a + 1 - k))) := by
                    rw [pow_add, pow_add, pow_one]; ring
                _ = M ^ (1 + (a + 1 - k)) * B ^ (a + 1) := by
                    rw [show k + (a + 1 - k) = a + 1 by omega]
                _ ≤ M ^ (a + 1) * B ^ (a + 1) :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega)) (pow_nonneg hB _)
          _ = ((Finset.Icc 1 (a + 1)).card : ℝ) * (M ^ (a + 1) * B ^ (a + 1)) := by simp
          _ = ((a + 1 : ℕ) : ℝ) * (M ^ (a + 1) * B ^ (a + 1)) := by
              rw [Nat.card_Icc]; simp
      rw [← hnorm_lhs] at hbound
      exact le_of_mul_le_mul_left hbound ha_pos

/-! ### `TopGroup F 0` Triviality and Non-Principal Character Bounds via `HayesWeilRHAll` -/

omit [Fintype F] in
theorem topGroup_zero_eq_one (u : TopGroup F 0) : u = 1 := by
  apply Subtype.ext; apply Units.ext
  obtain ⟨p, hp⟩ := residue_surjective ((X : F[X]) ^ (0 + 1)) (u.1 : ResidueRing ((X : F[X]) ^ (0 + 1)))
  have hconst : topConstant (F := F) 0 (u.1 : ResidueRing ((X : F[X]) ^ (0 + 1))) = 1 :=
    congrArg Units.val u.2
  rw [← hp, topConstant_residue] at hconst
  have hdvd : (X : F[X]) ^ (0 + 1) ∣ p - 1 := by
    simp [X_dvd_iff, hconst]
  have hres : residue ((X : F[X]) ^ (0 + 1)) p = 1 := by
    rw [← map_one (residue ((X : F[X]) ^ (0 + 1)))]
    exact residue_eq_iff.mpr hdvd
  exact hp.symm.trans hres

omit [Fintype F] in
/-- At `h = 0`, `labelOfDegree Q 0 n Y = ⟨bottomLabel hQh, 1⟩ ↔ Q ∣ Y - h`. -/
theorem labelOfDegree_zero_eq_iff {Q h : F[X]} {n : ℕ} (hQh : IsCoprime Q h) (Y : ReducedAt Q n) :
    labelOfDegree Q 0 n Y = ⟨bottomLabel hQh, 1⟩ ↔ Q ∣ Y.1.1 - h := by
  constructor
  · intro heq
    have hbot := congrArg (fun z : RayGroup Q 0 => (z.1 : ResidueRing Q)) heq
    simp only [labelOfDegree_bottom, bottomLabel_val] at hbot
    exact residue_eq_iff.mp hbot
  · intro hdvd
    apply Prod.ext
    · apply Units.ext
      simp only [labelOfDegree_bottom, bottomLabel_val]
      exact residue_eq_iff.mpr hdvd
    · exact topGroup_zero_eq_one _

/-- Non-principal Dirichlet character sum over `roughFiber Q n y m` via `HayesWeilRHAll`
and Newton's identities: `‖∑_{Y ∈ roughFiber Q n y m} χ(Y)‖ ≤ (deg Q + q)^{m.parts.card} * √q ^ n`. -/
theorem norm_sum_roughFiber_char_le (hq : 3 ≤ Fintype.card F) {Q : F[X]} (hQm : Q.Monic)
    {n y : ℕ} (m : Nat.Partition n) (hm : m ∈ roughPartitions n y)
    {ψ : AddChar (Additive (RayGroup Q 0)) ℂ} (hψ : ψ ≠ 0) :
    let χ : RayGroup Q 0 →* ℂ := rayCharOfAddChar (G := RayGroup Q 0) ψ
    ‖∑ X ∈ roughFiber Q n y m, rayPrimeValue Q χ X.1‖ ≤
      ((Q.natDegree : ℝ) + (Fintype.card F : ℝ)) ^ m.parts.card *
        (Real.sqrt (Fintype.card F : ℝ)) ^ n := by
  dsimp only
  have : Fintype (RayGroup Q 0) := rayGroupFintype hQm 0
  let χ : RayGroup Q 0 →* ℂ := rayCharOfAddChar (G := RayGroup Q 0) ψ
  have hχne : χ ≠ 1 := mt (rayCharOfAddChar_eq_one_iff (G := RayGroup Q 0) ψ).mp hψ
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hsq_ge1 : 1 ≤ Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 ≤ q := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hχ_norm : ∀ P : F[X], ‖rayPrimeValue Q χ P‖ ≤ 1 := fun P => by
    unfold rayPrimeValue
    split_ifs
    · change ‖ψ _‖ ≤ 1
      rw [ψ.norm_apply]
    · simp
  have hmult : ∀ a b : F[X], a.Monic → b.Monic → IsCoprime Q a → IsCoprime Q b →
      rayPrimeValue Q χ (a * b) = rayPrimeValue Q χ a * rayPrimeValue Q χ b := by
    intro a b ham hbm hac hbc
    unfold rayPrimeValue
    rw [dite_eq_left ⟨ham.mul hbm, hac.mul_right hbc⟩, dite_eq_left ⟨ham, hac⟩, dite_eq_left ⟨hbm, hbc⟩]
    change χ (rayLabel Q 0 (⟨a, ham, hac⟩ * ⟨b, hbm, hbc⟩)) = _
    rw [map_mul, map_mul]
  have hone : rayPrimeValue Q χ 1 = 1 := by
    unfold rayPrimeValue
    rw [dite_eq_left ⟨monic_one, isCoprime_one_right⟩]
    change χ (rayLabel Q 0 1) = 1
    rw [map_one, map_one]
  rw [sum_roughFiber_mul_hom Q n y m hm (rayPrimeValue Q χ) hone hmult]
  have hM1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) + q := by linarith [Nat.cast_nonneg (α := ℝ) Q.natDegree]
  -- Bound each degree factor `j ∈ m.parts.toFinset` using Newton's identity.
  have hdeg_bd : ∀ j ∈ m.parts.toFinset,
      ‖elemSymm (m.parts.count j) (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ ≤
        ((Q.natDegree : ℝ) + q) ^ (m.parts.count j) *
          ((Real.sqrt q) ^ j) ^ (m.parts.count j) := by
    intro j hj
    have hjpos : 0 < j := m.parts_pos (Multiset.mem_toFinset.mp hj)
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hjpos
    refine norm_elemSymm_le (reducedPrimesAt Q j) (rayPrimeValue Q χ) hM1 (pow_nonneg hsq_pos.le j)
      (m.parts.count j) fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · -- `k = 1`: use `HayesWeilRHAll.classicalHayesWeilRH_all` on `rayPrimeMoment Q χ j`.
      rw [pow_one]
      have hRH := (classicalHayesWeilRH_all F).rayRadius_sqrt Q hQm 0
      have hmom := norm_rayPrimeMoment_le_of_radius hQm hχne hjpos hsq_pos.le hRH
      rw [add_zero] at hmom
      -- Split `rayPrimeMoment Q χ j` into `k = 0` (`j * powerSum 1`) and proper prime powers (`k ≥ 1`).
      have hsplit : rayPrimeMoment Q χ j =
          (j : ℂ) * powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ) +
            ∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
              if (r + 1) * P.natDegree = j then (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1) else 0 := by
        unfold rayPrimeMoment
        have h0mem : 0 ∈ Finset.range j := Finset.mem_range.mpr hjpos
        have hinner : ∀ P ∈ reducedPrimesThrough Q j,
            (∑ r ∈ Finset.range j,
              if (r + 1) * P.natDegree = j then (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1) else 0) =
            (if P.natDegree = j then (j : ℂ) * rayPrimeValue Q χ P else 0) +
            (∑ r ∈ (Finset.range j).erase 0,
              if (r + 1) * P.natDegree = j then (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1) else 0) := by
          intro P _
          rw [← Finset.add_sum_erase _ _ h0mem]
          congr 1
          simp only [zero_add, one_mul, pow_one]
          split_ifs with hdeg
          · rw [hdeg]
          · rfl
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        congr 1
        unfold powerSum
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (reducedPrimesThrough Q j).filter (fun P => P.natDegree = j) = reducedPrimesAt Q j := by
          ext P
          simp only [Finset.mem_filter, mem_reducedPrimesThrough, mem_reducedPrimesAt]
          constructor
          · rintro ⟨⟨hm, hi, _, hc⟩, rfl⟩; exact ⟨hm, rfl, hi, hc⟩
          · rintro ⟨hm, rfl, hi, hc⟩; exact ⟨⟨hm, hi, le_rfl, hc⟩, rfl⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun _ _ => by rw [pow_one]
      -- Bound the proper prime-power tail by `q^(j/2 + 1) ≤ q * (Real.sqrt q)^j`.
      have htail :
          ‖∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
              if (r + 1) * P.natDegree = j then
                (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
              else 0‖ ≤ q * (Real.sqrt q) ^ j := by
        have hnorm_le :
            ‖∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
                if (r + 1) * P.natDegree = j then
                  (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
                else 0‖ ≤
              ∑ P ∈ (smallPrimes (F := F) (j / 2)), (P.natDegree : ℝ) := by
          calc
            _ ≤ ∑ P ∈ reducedPrimesThrough Q j,
                  ‖∑ r ∈ (Finset.range j).erase 0,
                    if (r + 1) * P.natDegree = j then
                      (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
                    else 0‖ := norm_sum_le _ _
            _ ≤ ∑ P ∈ reducedPrimesThrough Q j,
                  if P.natDegree ≤ j / 2 then (P.natDegree : ℝ) else 0 := by
                refine Finset.sum_le_sum fun P hP => ?_
                have hPpos : 0 < P.natDegree := (mem_reducedPrimesThrough.mp hP).2.1.natDegree_pos
                by_cases hle : P.natDegree ≤ j / 2
                · rw [ite_eq_left hle]
                  by_cases hdvd : P.natDegree ∣ j
                  · let r₀ := j / P.natDegree - 1
                    have hr0_eq : (r₀ + 1) * P.natDegree = j := by
                      have hq_ge : 2 ≤ j / P.natDegree :=
                        (Nat.le_div_iff_mul_le hPpos).mpr (by omega)
                      rw [show r₀ + 1 = j / P.natDegree by dsimp only [r₀]; omega]
                      exact Nat.div_mul_cancel hdvd
                    have hsum_eq :
                        (∑ r ∈ (Finset.range j).erase 0,
                          if (r + 1) * P.natDegree = j then
                            (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
                          else 0) =
                        if r₀ ∈ (Finset.range j).erase 0 then
                          (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r₀ + 1)
                        else 0 := by
                      by_cases hr0 : r₀ ∈ (Finset.range j).erase 0
                      · rw [ite_eq_left hr0, Finset.sum_eq_single r₀]
                        · rw [ite_eq_left hr0_eq]
                        · intro r _ hne
                          rw [ite_eq_right]
                          intro heq
                          apply hne
                          have : r + 1 = r₀ + 1 := Nat.eq_of_mul_eq_mul_right hPpos (heq.trans hr0_eq.symm)
                          omega
                        · intro h; exact absurd hr0 h
                      · rw [ite_eq_right hr0]
                        refine Finset.sum_eq_zero fun r hr => ?_
                        rw [ite_eq_right]
                        intro heq
                        have : r + 1 = r₀ + 1 := Nat.eq_of_mul_eq_mul_right hPpos (heq.trans hr0_eq.symm)
                        exact hr0 (show r = r₀ by omega ▸ hr)
                    rw [hsum_eq]
                    split_ifs
                    · rw [norm_mul, Complex.norm_natCast, norm_pow]
                      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
                        (pow_le_one₀ (norm_nonneg _) (hχ_norm P))
                    · simp
                  · rw [Finset.sum_eq_zero]
                    · simp
                    · intro r _
                      rw [ite_eq_right]
                      intro heq
                      exact hdvd ⟨r + 1, by linarith⟩
                · rw [ite_eq_right hle, Finset.sum_eq_zero]
                  · simp
                  · intro r hr
                    have hr1 : 1 ≤ r := by
                      have := (Finset.mem_erase.mp hr).1; omega
                    rw [ite_eq_right]
                    intro heq
                    have : 2 * P.natDegree ≤ (r + 1) * P.natDegree :=
                      Nat.mul_le_mul_right _ (by omega)
                    omega
            _ = ∑ P ∈ (reducedPrimesThrough Q j).filter (fun P => P.natDegree ≤ j / 2), (P.natDegree : ℝ) := by
                rw [Finset.sum_filter]
            _ ≤ ∑ P ∈ smallPrimes (F := F) (j / 2), (P.natDegree : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun _ _ _ => Nat.cast_nonneg _
                obtain ⟨hP1, hP2⟩ := Finset.mem_filter.mp hP
                obtain ⟨hPm, hPi, _, _⟩ := mem_reducedPrimesThrough.mp hP1
                exact mem_smallPrimes.mpr ⟨hPm, hPi, hP2⟩
        have hsmall_le : (∑ P ∈ smallPrimes (F := F) (j / 2), (P.natDegree : ℝ)) ≤ q ^ (j / 2 + 1) := by
          have hpart : smallPrimes (F := F) (j / 2) =
              (Finset.Icc 1 (j / 2)).biUnion (primesAtDegree (F := F)) := by
            ext p
            simp only [mem_smallPrimes, mem_biUnion, mem_Icc, mem_primesAtDegree_iff]
            constructor
            · rintro ⟨hm, hi, hle⟩; exact ⟨p.natDegree, ⟨hi.natDegree_pos, hle⟩, hm, rfl, hi⟩
            · rintro ⟨d, ⟨_, hle⟩, hm, rfl, hi⟩; exact ⟨hm, hi, hle⟩
          rw [hpart, Finset.sum_biUnion]
          · have hnat : (∑ d ∈ Finset.Icc 1 (j / 2), ∑ P ∈ primesAtDegree (F := F) d, P.natDegree) ≤
                Fintype.card F ^ (j / 2 + 1) := by
              calc
                (∑ d ∈ Finset.Icc 1 (j / 2), ∑ P ∈ primesAtDegree (F := F) d, P.natDegree)
                  = ∑ d ∈ Finset.Icc 1 (j / 2), Nat.card (P F d) * d := by
                    refine Finset.sum_congr rfl fun d _ => ?_
                    have hc : ∀ P ∈ primesAtDegree (F := F) d, P.natDegree = d := fun P hP =>
                      (mem_primesAtDegree_iff.mp hP).2.1
                    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
                      card_primesAtDegree_eq_card_P]
                _ ≤ ∑ d ∈ Finset.Icc 1 (j / 2), Fintype.card F ^ d :=
                    Finset.sum_le_sum fun d hd =>
                      OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le d (Finset.mem_Icc.mp hd).1
                _ ≤ Fintype.card F ^ (j / 2 + 1) := by
                    have hg := twice_geom_sum_le (Fintype.card F) (j / 2) hq
                    omega
            dsimp only [q]
            exact_mod_cast hnat
          · intro d₁ _ d₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro p hp₁ hp₂
            exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
        have hpow_le : q ^ (j / 2 + 1) ≤ q * (Real.sqrt q) ^ j := by
          rw [pow_succ, mul_comm _ q]
          refine mul_le_mul_of_nonneg_left ?_ hqpos.le
          have hsq2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
          rw [show q ^ (j / 2) = (Real.sqrt q) ^ (2 * (j / 2)) by rw [pow_mul, hsq2]]
          exact pow_le_pow_right₀ hsq_ge1 (Nat.mul_div_le j 2)
        exact hnorm_le.trans (hsmall_le.trans hpow_le)
      have hmul_bd : (j : ℝ) * ‖powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ ≤
          ((Q.natDegree : ℝ) + q) * (Real.sqrt q) ^ j := by
        have h1 : (j : ℂ) * powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ) =
            rayPrimeMoment Q χ j -
              ∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
                if (r + 1) * P.natDegree = j then
                  (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
                else 0 := by
          linear_combination -hsplit
        have h2 : (j : ℝ) * ‖powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ =
            ‖(j : ℂ) * powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ := by
          rw [norm_mul, Complex.norm_natCast]
        rw [h2, h1]
        have htri := norm_sub_le (rayPrimeMoment Q χ j)
          (∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
            if (r + 1) * P.natDegree = j then
              (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
            else 0)
        linarith
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
      have hge : ‖powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ ≤
          (j : ℝ) * ‖powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hj1
      exact hge.trans hmul_bd
    · -- `k ≥ 2`: trivial bound `‖p_k‖ ≤ |reducedPrimesAt Q j| ≤ q^j = (√q)^{2j} ≤ (deg Q + q) * (√q)^{kj}`.
      unfold powerSum
      have hcard_le : ((reducedPrimesAt Q j).card : ℝ) ≤ q ^ j := by
        have h1 : (reducedPrimesAt Q j).card ≤ Nat.card (P F j) := by
          rw [← card_primesAtDegree_eq_card_P (F := F) j]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : Nat.card (P F j) ≤ Fintype.card F ^ j :=
          (Nat.le_mul_of_pos_right _ hjpos).trans
            (OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le j hjpos)
        dsimp only [q]; exact_mod_cast h1.trans h2
      have hpow_le : q ^ j ≤ ((Real.sqrt q) ^ j) ^ k := by
        have hsq2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
        rw [show q ^ j = (Real.sqrt q) ^ (2 * j) by rw [pow_mul, hsq2], ← pow_mul, mul_comm j k]
        exact pow_le_pow_right₀ hsq_ge1 (Nat.mul_le_mul_right j hk2)
      calc
        ‖∑ x ∈ reducedPrimesAt Q j, rayPrimeValue Q χ x ^ k‖
          ≤ ∑ x ∈ reducedPrimesAt Q j, ‖rayPrimeValue Q χ x ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ reducedPrimesAt Q j, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (hχ_norm x)
        _ = ((reducedPrimesAt Q j).card : ℝ) := by simp
        _ ≤ q ^ j := hcard_le
        _ ≤ ((Real.sqrt q) ^ j) ^ k := hpow_le
        _ ≤ ((Q.natDegree : ℝ) + q) * ((Real.sqrt q) ^ j) ^ k :=
            le_mul_of_one_le_left (by positivity) hM1
  -- Multiply the degree-by-degree bounds over `j ∈ m.parts.toFinset`.
  calc
    ‖∏ j ∈ m.parts.toFinset,
        ∑ S ∈ (reducedPrimesAt Q j).powersetCard (m.parts.count j), ∏ p ∈ S, rayPrimeValue Q χ p‖
      = ∏ j ∈ m.parts.toFinset,
          ‖elemSymm (m.parts.count j) (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ := by
        rw [norm_prod]; rfl
    _ ≤ ∏ j ∈ m.parts.toFinset,
          (((Q.natDegree : ℝ) + q) ^ (m.parts.count j) * ((Real.sqrt q) ^ j) ^ (m.parts.count j)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hdeg_bd
    _ = (∏ j ∈ m.parts.toFinset, ((Q.natDegree : ℝ) + q) ^ (m.parts.count j)) *
          (∏ j ∈ m.parts.toFinset, ((Real.sqrt q) ^ j) ^ (m.parts.count j)) :=
        Finset.prod_mul_distrib
    _ = ((Q.natDegree : ℝ) + q) ^ m.parts.card * (Real.sqrt q) ^ n := by
        congr 1
        · rw [Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]
        · have h1 : (∏ j ∈ m.parts.toFinset, ((Real.sqrt q) ^ j) ^ (m.parts.count j)) =
              ∏ j ∈ m.parts.toFinset, (Real.sqrt q) ^ (m.parts.count j * j) := by
            refine Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
          rw [h1, Finset.prod_pow_eq_pow_sum]
          congr 1
          calc
            ∑ j ∈ m.parts.toFinset, m.parts.count j * j = m.parts.sum := by
              simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts).symm
            _ = n := m.parts_sum

/-- **Unconditional AP Equidistribution of Arbitrary Bounded `y`-Rough Type Functions**
(powered by `HayesWeilRHAll.classicalHayesWeilRH_all` + Newton's identities):
For `q ≥ 3`, `0 < κ < 1`, `n > 0`, `y = roughCutoff κ n`, any monic `Q` with `deg Q ≤ n` and
`IsCoprime Q h`, and any degree-type function `g : Multiset ℕ → ℝ` bounded by `M_g` on
`roughPartitions n y`, the AP sum `∑_{Y ∈ Rough F n y, Q ∣ Y - h} g(factorDegreeType Y)`
matches `(1 / φ(Q)) * (q^n / n) * modelMeasure κ n g` up to the explicit fiber-count error
plus `M_g * (n + 1)^R * (n + q)^R * √q^n` (where `R = ⌊1/κ⌋`). -/
theorem abs_ap_roughType_sum_sub_main_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {Q h : F[X]} (hQm : Q.Monic) (hQdeg : Q.natDegree ≤ n) (hQh : IsCoprime Q h)
    (g : Multiset ℕ → ℝ) {M_g : ℝ} (hMg0 : 0 ≤ M_g)
    (hgB : ∀ m ∈ roughPartitions n (roughCutoff κ n), |g m.parts| ≤ M_g)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (roughCutoff κ n + 1) ≤ 1) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ Q ∣ A.1 - h then g (AsymmetricRough.factorDegreeType A.1) else 0) -
      (Nat.card (RayGroup Q 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * modelMeasure κ n g)| ≤
      (Nat.card (RayGroup Q 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * modelMeasure κ n (fun m => |g m|)) *
          ((R : ℝ) * δ₀) +
        M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  let G := RayGroup Q 0
  have : Fintype G := rayGroupFintype hQm 0
  have : Fintype (AddChar (Additive G) ℂ) := AddChar.instFintype (Additive G) ℂ
  have hGcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hGcard_R : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hGcard_pos
  have hGcard_eq : (Nat.card G : ℝ) = (Fintype.card G : ℝ) := by
    rw [Nat.card_eq_fintype_card]
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  -- Step 1: Partition the outer sum over `m ∈ roughPartitions n y`.
  have hpart_sum :
      (∑ A : M F n, if A.1 ∈ Rough F n y ∧ Q ∣ A.1 - h then g (AsymmetricRough.factorDegreeType A.1) else 0) =
        ∑ m ∈ roughPartitions n y,
          g m.parts * ((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card := by
    have hdisj : (roughPartitions n y : Set (Nat.Partition n)).PairwiseDisjoint
        (fun m => (roughFiber Q n y m).filter fun A => Q ∣ A.1 - h) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro A h1 h2
      have hf1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.1
      have hf2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.1
      exact hne (Nat.Partition.ext (hf1.symm.trans hf2))
    have hbiU : (roughPartitions n y).biUnion (fun m => (roughFiber Q n y m).filter fun A => Q ∣ A.1 - h) =
        Finset.univ.filter fun A : M F n => A.1 ∈ Rough F n y ∧ Q ∣ A.1 - h := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, roughFiber]
      constructor
      · rintro ⟨m, _, ⟨hR, _, _⟩, hdvd⟩; exact ⟨hR, hdvd⟩
      · rintro ⟨hR, hdvd⟩
        have hcopA : IsCoprime Q A.1 := by
          obtain ⟨u, v, huv⟩ := hQh
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨u - v * k, v, ?_⟩
          linear_combination huv + v * hk
        let m : Nat.Partition n :=
          ⟨AsymmetricRough.factorDegreeType A.1,
            fun hi => factorDegreeType_pos_of_rough hR _ hi,
            factorDegreeType_sum_of_rough hR⟩
        refine ⟨m, mem_roughPartitions.mpr (factorDegreeType_gt_of_rough hR), ⟨hR, rfl, hcopA⟩, hdvd⟩
    rw [← Finset.sum_filter, ← hbiU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcongr : ∀ A ∈ (roughFiber Q n y m).filter (fun A => Q ∣ A.1 - h),
        g (AsymmetricRough.factorDegreeType A.1) = g m.parts := fun A hA => by
      rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.2.1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 2: For each `m ∈ roughPartitions n y`, evaluate `((roughFiber Q n y m).filter (Q ∣ · - h)).card`
  -- via character orthogonality on `G = RayGroup Q 0`.
  have hfiber_ap : ∀ m ∈ roughPartitions n y,
      |(((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
        (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)| ≤
      ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n := by
    intro m hm
    let g₀ : G := ⟨bottomLabel hQh, 1⟩
    have horth : ((Fintype.card G : ℂ) *
        (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℂ)) =
        ∑ ψ : AddChar (Additive G) ℂ,
          rayCharOfAddChar (G := G) ψ g₀⁻¹ *
            ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1 := by
      have h1 :
          (∑ ψ : AddChar (Additive G) ℂ,
            rayCharOfAddChar (G := G) ψ g₀⁻¹ *
              ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1) =
          ∑ A ∈ roughFiber Q n y m,
            ∑ ψ : AddChar (Additive G) ℂ,
              rayCharOfAddChar (G := G) ψ g₀⁻¹ * rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [h1]
      have hpt : ∀ A ∈ roughFiber Q n y m,
          (∑ ψ : AddChar (Additive G) ℂ,
              rayCharOfAddChar (G := G) ψ g₀⁻¹ * rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1) =
            if Q ∣ A.1 - h then (Fintype.card G : ℂ) else 0 := by
        intro A hA
        have hcopA : IsCoprime Q A.1 := (Finset.mem_filter.mp hA).2.2.2
        have hterm : ∀ ψ : AddChar (Additive G) ℂ,
            rayCharOfAddChar (G := G) ψ g₀⁻¹ * rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1 =
              rayCharOfAddChar (G := G) ψ (labelOfDegree Q 0 n ⟨A, hcopA⟩ * g₀⁻¹) := by
          intro ψ
          rw [rayPrimeValue, dite_eq_left ⟨A.2.1, hcopA⟩, map_mul, mul_comm]
          rfl
        rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ), ← labelOfDegree_zero_eq_iff hQh ⟨A, hcopA⟩]
        convert sum_rayChars_eq_ite (G := G) (labelOfDegree Q 0 n ⟨A, hcopA⟩) g₀
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Peel off `ψ = 0` (`χ = 1`).
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar (Additive G) ℂ))] at horth
    have hzero_term :
        rayCharOfAddChar (G := G) (0 : AddChar (Additive G) ℂ) g₀⁻¹ *
          ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) (0 : AddChar (Additive G) ℂ)) A.1 =
        ((roughFiber Q n y m).card : ℂ) := by
      simp only [rayCharOfAddChar_zero, MonoidHom.one_apply, one_mul]
      have h1 : ∀ A ∈ roughFiber Q n y m, rayPrimeValue Q (1 : G →* ℂ) A.1 = 1 := fun A hA => by
        rw [rayPrimeValue, dite_eq_left ⟨A.2.1, (Finset.mem_filter.mp hA).2.2.2⟩, MonoidHom.one_apply]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hzero_term] at horth
    have hdiffC :
        (Fintype.card G : ℂ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℂ) -
          ((roughFiber Q n y m).card : ℂ) =
        ∑ ψ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
          rayCharOfAddChar (G := G) ψ g₀⁻¹ *
            ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1 := by
      linear_combination horth
    have hcard_m_le : m.parts.card ≤ R := by
      have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
      have hmul : m.parts.card * (y + 1) ≤ n := by
        have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
        have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            intro h'
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
              (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
        exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
      have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
      have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
        rw [le_div_iff₀ hκ0]
        have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
        nlinarith
      exact (Nat.le_floor_iff (by positivity)).mpr hc
    have hS_card : ((Finset.univ.erase (0 : AddChar (Additive G) ℂ)).card : ℝ) ≤ (Fintype.card G : ℝ) := by
      have hdual_card : Fintype.card (AddChar (Additive G) ℂ) = Fintype.card G := by
        have h1 := sum_rayChars_eq_ite (G := G) 1 1
        simp only [inv_one, mul_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ite_true] at h1
        have h2 : @Fintype.card (AddChar (Additive G) ℂ) (AddChar.instFintype (Additive G) ℂ) =
            Fintype.card G := by exact_mod_cast h1
        convert h2
      have h1 : (Finset.univ.erase (0 : AddChar (Additive G) ℂ)).card ≤ Fintype.card G :=
        (Finset.card_le_univ _).trans_eq hdual_card
      exact_mod_cast h1
    have hnorm_sum :
        |(Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          ((roughFiber Q n y m).card : ℝ)| ≤
        (Fintype.card G : ℝ) * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rw [hdiffC]
      calc
        ‖∑ ψ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
            rayCharOfAddChar (G := G) ψ g₀⁻¹ *
              ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1‖
          ≤ ∑ ψ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
              ‖rayCharOfAddChar (G := G) ψ g₀⁻¹ *
                ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ψ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
              (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
            refine Finset.sum_le_sum fun ψ hψ => ?_
            have hψ0 : ψ ≠ 0 := (Finset.mem_erase.mp hψ).1
            rw [norm_mul, show ‖rayCharOfAddChar (G := G) ψ g₀⁻¹‖ = 1 from ψ.norm_apply _, one_mul]
            refine (norm_sum_roughFiber_char_le hq hQm m hm hψ0).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hsq_pos.le n)
            calc
              ((Q.natDegree : ℝ) + q) ^ m.parts.card
                ≤ ((n : ℝ) + q) ^ m.parts.card :=
                  pow_le_pow_left₀ (by positivity)
                    (by
                      have hQ : (Q.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hQdeg
                      linarith) _
              _ ≤ ((n : ℝ) + q) ^ R :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hcard_m_le
        _ = ((Finset.univ.erase (0 : AddChar (Additive G) ℂ)).card : ℝ) * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by simp
        _ ≤ (Fintype.card G : ℝ) * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) :=
            mul_le_mul_of_nonneg_right hS_card (by positivity)
    have hdiv := mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hGcard_R.le)
    have hL : (Fintype.card G : ℝ)⁻¹ *
        |(Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          ((roughFiber Q n y m).card : ℝ)| =
        |(((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)| := by
      calc
        (Fintype.card G : ℝ)⁻¹ *
            |(Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
              ((roughFiber Q n y m).card : ℝ)|
          = |(Fintype.card G : ℝ)⁻¹| *
              |(Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
                ((roughFiber Q n y m).card : ℝ)| := by
            rw [abs_of_pos (inv_pos.mpr hGcard_R)]
        _ = |(Fintype.card G : ℝ)⁻¹ *
              ((Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
                ((roughFiber Q n y m).card : ℝ))| := (abs_mul _ _).symm
        _ = |(((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
              (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)| := by
            congr 1; rw [mul_sub, inv_mul_cancel_left₀ hGcard_R.ne']
    have hR : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)) =
        ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n := by
      field_simp
    linarith
  -- Step 3: Combine Step 1, Step 2, and `roughFiber_card_bounds` over `m ∈ roughPartitions n y`.
  rw [hpart_sum, hGcard_eq]
  unfold modelMeasure
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have hterm_le : ∀ m ∈ roughPartitions n y,
      |g m.parts * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
        (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * g m.parts))| ≤
      (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀) +
        M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
    intro m hm
    have hcard_m_le : (m.parts.card : ℝ) ≤ (R : ℝ) := by
      have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
      have hmul : m.parts.card * (y + 1) ≤ n := by
        have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
        have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            intro h'
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
              (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
        exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
      have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
      have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
        rw [le_div_iff₀ hκ0]
        have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
        nlinarith
      exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr hc
    have hsplit :
        g m.parts * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * g m.parts)) =
        g m.parts * ((((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)) +
        g m.parts * ((Fintype.card G : ℝ)⁻¹ *
          (((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m)) := by
      ring
    rw [hsplit]
    have h1 := hfiber_ap m hm
    have h2 := roughFiber_card_bounds hq hQm hn hQdeg m hm hδ1
    have habs2 : |((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m| ≤
        (R : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2.1)]
      have hlw : 0 ≤ (q ^ n / (n : ℝ)) * lambdaWeight n m :=
        mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts))
      exact h2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard_m_le (by positivity)) hlw)
    have htri := abs_add_le
      (g m.parts * ((((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
        (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)))
      (g m.parts * ((Fintype.card G : ℝ)⁻¹ *
        (((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m)))
    have ha1 : |g m.parts * ((((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
        (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ))| ≤
        M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
      rw [abs_mul]
      exact mul_le_mul (hgB m hm) h1 (abs_nonneg _) hMg0
    have ha2 : |g m.parts * ((Fintype.card G : ℝ)⁻¹ *
        (((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m))| ≤
        (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hGcard_R)]
      calc
        |g m.parts| * ((Fintype.card G : ℝ)⁻¹ * |((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m|)
          ≤ |g m.parts| * ((Fintype.card G : ℝ)⁻¹ * ((R : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs2 (inv_nonneg.mpr hGcard_R.le)) (abs_nonneg _)
        _ = (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀) := by ring
    linarith
  calc
    |∑ m ∈ roughPartitions n y,
        (g m.parts * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * g m.parts)))|
      ≤ ∑ m ∈ roughPartitions n y,
          |g m.parts * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
            (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * g m.parts))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ roughPartitions n y,
          ((Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀) +
            M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ m ∈ roughPartitions n y,
          (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀)) +
        ((roughPartitions n y).card : ℝ) * (M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ m ∈ roughPartitions n y,
          (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀)) +
        M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
        refine add_le_add le_rfl ?_
        have hc : ((roughPartitions n y).card : ℝ) ≤ (n + 1 : ℝ) ^ R := by
          have := card_roughPartitions_le hκ0 hκ1 hn
          exact_mod_cast this
        calc
          ((roughPartitions n y).card : ℝ) * (M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n))
            ≤ (n + 1 : ℝ) ^ R * (M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by ring

end RoughFiberAndAPEquidistribution

/-! ## Section 3: Generic One-Sided Dyadic Bonferroni Sieve & Buchstab-Free Model Bridge -/

section GenericDyadicBonferroniSieve

variable {F : Type*} [Field F] [Fintype F]

/-- Local survival product `∏_{π ∈ B} (1 - u π)`. -/
def sieveAvoid (u : F[X] → ℝ) (B : Finset F[X]) : ℝ :=
  ∏ π ∈ B, (1 - u π)

/-- Even-order Bonferroni upper model `∑_{r ≤ 2k} (-1)^r ∑_{L ⊆ B, |L| = r} ∏_{π ∈ L} u π`. -/
def sieveUpper (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ r * ∑ L ∈ B.powersetCard r, ∏ π ∈ L, u π

/-- Odd-order Bonferroni tail model `∑_{L ⊆ B, |L| = 2k+1} ∏_{π ∈ L} u π`. -/
def sieveTail (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ L ∈ B.powersetCard (2 * k + 1), ∏ π ∈ L, u π

omit [Fintype F] in
/-- Equivalent filtered-powerset form of `sieveUpper`. -/
theorem sieveUpper_eq_filter_powerset (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ) :
    sieveUpper u B k =
      ∑ L ∈ B.powerset.filter (fun L => L.card ≤ 2 * k), (-1 : ℝ) ^ L.card * ∏ π ∈ L, u π := by
  unfold sieveUpper
  have hpart : B.powerset.filter (fun L => L.card ≤ 2 * k) =
      (Finset.range (2 * k + 1)).biUnion (fun r => B.powersetCard r) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hLB, hcard⟩; exact ⟨L.card, by omega, hLB, rfl⟩
    · rintro ⟨r, hr, hLB, rfl⟩; exact ⟨hLB, by omega⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [(Finset.mem_powersetCard.mp hL).2]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro L h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- Equivalent filtered-powerset form of `Bonferroni.upper ((B.filter P).card) k`. -/
theorem bonferroni_upper_eq_filter_powerset {α : Type*} [DecidableEq α]
    (B : Finset α) (P : α → Prop) [DecidablePred P] (k : ℕ) :
    OddTwin.Bonferroni.upper (B.filter P).card k =
      ∑ L ∈ B.powerset.filter (fun L => L.card ≤ 2 * k),
        if ∀ p ∈ L, P p then (-1 : ℝ) ^ L.card else 0 := by
  rw [OddTwin.Bonferroni.upper_eq_subset_sum]
  have hpart : B.powerset.filter (fun L => L.card ≤ 2 * k) =
      (Finset.range (2 * k + 1)).biUnion (fun r => B.powersetCard r) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hLB, hcard⟩; exact ⟨L.card, by omega, hLB, rfl⟩
    · rintro ⟨r, hr, hLB, rfl⟩; exact ⟨hLB, by omega⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [(Finset.mem_powersetCard.mp hL).2]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro L h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

omit [Fintype F] in
/-- Bernoulli-mixture proof of the blockwise model Bonferroni bounds for arbitrary `u : F[X] → [0, 1]`. -/
theorem sieveBlock_bounds (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ)
    (hu0 : ∀ π ∈ B, 0 ≤ u π) (hu1 : ∀ π ∈ B, u π ≤ 1) :
    sieveAvoid u B ≤ sieveUpper u B k ∧
      sieveUpper u B k - sieveAvoid u B ≤ sieveTail u B k := by
  let w (S : Finset F[X]) : ℝ := (∏ π ∈ S, u π) * (∏ π ∈ B \ S, (1 - u π))
  have hw0 : ∀ S ∈ B.powerset, 0 ≤ w S := fun S hS =>
    mul_nonneg (Finset.prod_nonneg fun π hπ => hu0 π (Finset.mem_powerset.mp hS hπ))
      (Finset.prod_nonneg fun π hπ => sub_nonneg.mpr (hu1 π (Finset.mem_sdiff.mp hπ).1))
  -- Marginal identity: for every `L ⊆ B`, `∑_{S ⊆ B, L ⊆ S} w S = ∏_{π ∈ L} u π`.
  have hmarg : ∀ L ∈ B.powerset,
      (∑ S ∈ B.powerset, if L ⊆ S then w S else 0) = ∏ π ∈ L, u π := by
    intro L hL
    have hLB : L ⊆ B := Finset.mem_powerset.mp hL
    rw [← Finset.sum_filter]
    have hbij :
        (∑ S ∈ B.powerset.filter (fun S => L ⊆ S), w S) =
        ∑ T ∈ (B \ L).powerset, (∏ π ∈ L, u π) * ((∏ π ∈ T, u π) * (∏ π ∈ (B \ L) \ T, (1 - u π))) := by
      refine Finset.sum_nbij' (fun S => S \ L) (fun T => L ∪ T)
        (fun S hS => by
          obtain ⟨hSB, _⟩ := Finset.mem_filter.mp hS
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSB) subset_rfl))
        (fun T hT => by
          have hT' := Finset.mem_powerset.mp hT
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.union_subset hLB (hT'.trans Finset.sdiff_subset)),
              Finset.subset_union_left⟩)
        (fun S hS => by
          have hLS := (Finset.mem_filter.mp hS).2
          exact Finset.union_sdiff_of_subset hLS)
        (fun T hT => by
          have hdisj : Disjoint T L :=
            Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hx)).2
          rw [Finset.union_sdiff_cancel_left hdisj.symm])
        (fun S hS => by
          obtain ⟨hSB, hLS⟩ := Finset.mem_filter.mp hS
          have hdisj : Disjoint L (S \ L) := Finset.disjoint_sdiff
          have hS_eq : S = L ∪ (S \ L) := (Finset.union_sdiff_of_subset hLS).symm
          have hsdiff_eq : B \ S = (B \ L) \ (S \ L) := by
            ext x
            simp only [Finset.mem_sdiff]
            tauto
          dsimp only [w]
          conv_lhs => rw [hS_eq, Finset.prod_union hdisj, ← hS_eq, hsdiff_eq]
          ring)
    rw [hbij, ← Finset.mul_sum]
    have hprod_one :
        (∑ T ∈ (B \ L).powerset, (∏ π ∈ T, u π) * (∏ π ∈ (B \ L) \ T, (1 - u π))) = 1 := by
      rw [← Finset.prod_add (s := B \ L) (f := u) (g := fun π => 1 - u π)]
      exact Finset.prod_eq_one fun π _ => by ring
    rw [hprod_one, mul_one]
  -- Evaluate the Bernoulli expectation of `avoid`, `upper`, and `choose (2k+1)`.
  have hAvoid_eq : sieveAvoid u B = ∑ S ∈ B.powerset, w S * OddTwin.Bonferroni.avoid S.card := by
    rw [Finset.sum_eq_single (∅ : Finset F[X])]
    · simp [w, sieveAvoid, OddTwin.Bonferroni.avoid]
    · intro S _ hne
      have hc : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      simp [OddTwin.Bonferroni.avoid, hc]
    · intro h; exact absurd (Finset.empty_mem_powerset B) h
  have hChoose_eq : ∀ r : ℕ,
      (∑ L ∈ B.powersetCard r, ∏ π ∈ L, u π) =
        ∑ S ∈ B.powerset, w S * (S.card.choose r : ℝ) := by
    intro r
    calc
      (∑ L ∈ B.powersetCard r, ∏ π ∈ L, u π)
        = ∑ L ∈ B.powersetCard r, ∑ S ∈ B.powerset, if L ⊆ S then w S else 0 :=
            Finset.sum_congr rfl fun L hL =>
              (hmarg L (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hL).1)).symm
      _ = ∑ S ∈ B.powerset, ∑ L ∈ B.powersetCard r, if L ⊆ S then w S else 0 := Finset.sum_comm
      _ = ∑ S ∈ B.powerset, w S * (S.card.choose r : ℝ) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hfilt : (B.powersetCard r).filter (fun L => L ⊆ S) = S.powersetCard r := by
              ext L
              simp only [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨fun ⟨⟨_, hr⟩, hLS⟩ => ⟨hLS, hr⟩,
                fun ⟨hLS, hr⟩ => ⟨⟨hLS.trans (Finset.mem_powerset.mp hS), hr⟩, hLS⟩⟩
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_powersetCard,
              nsmul_eq_mul, mul_comm]
  have hUpper_eq : sieveUpper u B k = ∑ S ∈ B.powerset, w S * OddTwin.Bonferroni.upper S.card k := by
    unfold sieveUpper OddTwin.Bonferroni.upper
    simp_rw [hChoose_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine Finset.sum_congr rfl fun r _ => by ring
  have hTail_eq : sieveTail u B k = ∑ S ∈ B.powerset, w S * (S.card.choose (2 * k + 1) : ℝ) :=
    hChoose_eq (2 * k + 1)
  rw [hAvoid_eq, hUpper_eq, hTail_eq, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_left (OddTwin.Bonferroni.block_bounds S.card k).2.1 (hw0 S hS)
  · refine Finset.sum_le_sum fun S hS => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (OddTwin.Bonferroni.block_bounds S.card k).2.2 (hw0 S hS)

omit [Fintype F] in
/-- Block survival lower bound `exp (-6) ≤ sieveAvoid u B` whenever `0 ≤ u ≤ 2/3` and `∑_B u ≤ 2`. -/
theorem sieveAvoid_ge_exp_neg_six (u : F[X] → ℝ) (B : Finset F[X])
    (hu0 : ∀ π ∈ B, 0 ≤ u π) (hu23 : ∀ π ∈ B, u π ≤ 2 / 3)
    (hMass : (∑ π ∈ B, u π) ≤ 2) :
    Real.exp (-6) ≤ sieveAvoid u B := by
  have hv_pos : ∀ π ∈ B, 0 < 1 - u π := fun π hπ => by linarith [hu23 π hπ]
  have hprod_pos : 0 < sieveAvoid u B := Finset.prod_pos hv_pos
  apply (Real.log_le_log_iff (Real.exp_pos _) hprod_pos).mp
  rw [Real.log_exp, sieveAvoid, Real.log_prod fun π hπ => (hv_pos π hπ).ne']
  have hS : (∑ π ∈ B, -3 * u π) ≤ ∑ π ∈ B, Real.log (1 - u π) := by
    refine Finset.sum_le_sum fun π hπ => ?_
    have hp : 0 < 1 - u π := hv_pos π hπ
    have hq : u π / (1 - u π) ≤ 3 * u π :=
      (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg (hu0 π hπ) (show 0 ≤ 2 - 3 * u π by linarith [hu23 π hπ])])
    calc
      -3 * u π ≤ -(u π / (1 - u π)) := by linarith
      _ = 1 - (1 - u π)⁻¹ := by field_simp [hp.ne']; ring
      _ ≤ Real.log (1 - u π) := Real.one_sub_inv_le_log_of_pos hp
  rw [← Finset.mul_sum] at hS
  linarith

omit [Fintype F] in
/-- Relative block tail bound `sieveTail u B k ≤ localRelativeTail k * sieveAvoid u B`. -/
theorem sieveTail_le_relative (u : F[X] → ℝ) (B : Finset F[X]) (k : ℕ)
    (hu0 : ∀ π ∈ B, 0 ≤ u π) (hu23 : ∀ π ∈ B, u π ≤ 2 / 3)
    (hMass : (∑ π ∈ B, u π) ≤ 2) :
    sieveTail u B k ≤ OddTwin.DoubleEmptyDyadicRoughSieve.localRelativeTail k * sieveAvoid u B := by
  let r := 2 * k + 1
  have htail_exp : sieveTail u B k ≤ Real.exp 4 / (2 : ℝ) ^ r := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)).2
    calc
      sieveTail u B k * (2 : ℝ) ^ r
        = ∑ L ∈ B.powersetCard r, ∏ π ∈ L, (2 * u π) := by
            unfold sieveTail
            rw [mul_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hL).2]
      _ ≤ ∑ L ∈ B.powerset, ∏ π ∈ L, (2 * u π) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun L hL => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hL).1)
              (fun L hL _ => Finset.prod_nonneg fun π hπ =>
                mul_nonneg (by norm_num) (hu0 π (Finset.mem_powerset.mp hL hπ)))
      _ = ∏ π ∈ B, (2 * u π + 1) := by
            rw [Finset.prod_add]; simp only [Finset.prod_const_one, mul_one]
      _ ≤ ∏ π ∈ B, Real.exp (2 * u π) :=
            Finset.prod_le_prod₀ (fun π hπ => by linarith [hu0 π hπ])
              (fun π _ => Real.add_one_le_exp _)
      _ = Real.exp (2 * ∑ π ∈ B, u π) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith)
  have h10 : Real.exp 10 ≤ (3 : ℝ) ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    sieveTail u B k ≤ Real.exp 4 / (2 : ℝ) ^ r := htail_exp
    _ = (Real.exp 10 / (2 : ℝ) ^ r) * Real.exp (-6) := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
    _ ≤ OddTwin.DoubleEmptyDyadicRoughSieve.localRelativeTail k * Real.exp (-6) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h10 (by positivity)) (Real.exp_pos _).le
    _ ≤ OddTwin.DoubleEmptyDyadicRoughSieve.localRelativeTail k * sieveAvoid u B :=
          mul_le_mul_of_nonneg_left (sieveAvoid_ge_exp_neg_six u B hu0 hu23 hMass)
            (by unfold OddTwin.DoubleEmptyDyadicRoughSieve.localRelativeTail; positivity)

/-- Dyadic block hit mass is at most `2` for ANY `u π ≤ 2 / q^{deg π}` on monic primes. -/
theorem dyadicBlock_u_hitMass_le (u : F[X] → ℝ) (T : Finset F[X]) (y i : ℕ)
    (hT : ∀ π ∈ T, π.Monic ∧ Irreducible π)
    (hu : ∀ π ∈ T, u π ≤ 2 / (Fintype.card F : ℝ) ^ π.natDegree) :
    (∑ π ∈ dyadicBlock T natDegree y i, u π) ≤ 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  let b := dyadicCap y i
  let a := b / 2 + 1
  let S := dyadicBlock T natDegree y i
  let PB : Finset F[X] := (Finset.Ico a (b + 1)).biUnion (primesAtDegree (F := F))
  have hS : S ⊆ PB := by
    intro π hπ
    obtain ⟨hπT, hlo, hhi⟩ := Finset.mem_filter.mp hπ
    rw [dyadicCap_succ] at hlo
    exact Finset.mem_biUnion.mpr ⟨π.natDegree, Finset.mem_Ico.mpr ⟨by dsimp only [a]; omega, by omega⟩,
      mem_primesAtDegree_iff.mpr ⟨(hT π hπT).1, rfl, (hT π hπT).2⟩⟩
  have ha : (0 : ℝ) < (a : ℝ) := by dsimp only [a]; positivity
  have hCard : (Finset.Ico a (b + 1)).card ≤ a := by rw [Nat.card_Ico]; dsimp only [a]; omega
  have hpb_sum :
      (∑ π ∈ PB, (2 : ℝ) / q ^ π.natDegree) =
      ∑ d ∈ Finset.Ico a (b + 1), ((primesAtDegree (F := F) d).card : ℝ) * ((2 : ℝ) / q ^ d) := by
    have hd : ((Finset.Ico a (b + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (primesAtDegree (F := F)) := by
      intro d _ e _ h
      exact Finset.disjoint_left.mpr fun _ hd' he' =>
        h ((mem_primesAtDegree_iff.mp hd').2.1.symm.trans (mem_primesAtDegree_iff.mp he').2.1)
    rw [Finset.sum_biUnion hd]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hπ => congrArg (fun k => (2 : ℝ) / q ^ k) (mem_primesAtDegree_iff.mp hπ).2.1
  calc
    (∑ π ∈ S, u π) ≤ ∑ π ∈ S, (2 : ℝ) / q ^ π.natDegree :=
      Finset.sum_le_sum fun π hπ => hu π (Finset.mem_filter.mp hπ).1
    _ ≤ ∑ π ∈ PB, (2 : ℝ) / q ^ π.natDegree :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
    _ = ∑ d ∈ Finset.Ico a (b + 1), ((primesAtDegree (F := F) d).card : ℝ) * ((2 : ℝ) / q ^ d) := hpb_sum
    _ ≤ ∑ _d ∈ Finset.Ico a (b + 1), (2 : ℝ) / (a : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have haD : a ≤ d := (Finset.mem_Ico.mp hd).1
      have hD : (0 : ℝ) < (d : ℝ) := ha.trans_le (by exact_mod_cast haD)
      have hN : ((primesAtDegree (F := F) d).card : ℝ) * (d : ℝ) ≤ q ^ d := by
        rw [card_primesAtDegree_eq_card_P]
        dsimp only [q]
        exact_mod_cast OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d
          (by dsimp only [a] at haD; omega)
      calc
        ((primesAtDegree (F := F) d).card : ℝ) * ((2 : ℝ) / q ^ d)
          ≤ (2 : ℝ) / (d : ℝ) := by
            rw [← mul_div_assoc]
            exact (div_le_div_iff₀ (by positivity) hD).2 (by nlinarith)
        _ ≤ (2 : ℝ) / (a : ℝ) := div_le_div_of_nonneg_left (by norm_num) ha (by exact_mod_cast haD)
    _ = (((Finset.Ico a (b + 1)).card : ℕ) : ℝ) * ((2 : ℝ) / (a : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ 2 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ ha).2
        (by nlinarith [show ((Finset.Ico a (b + 1)).card : ℝ) ≤ (a : ℝ) by exact_mod_cast hCard])

/-- Polynomial upper bound `∏_{π ∈ smallPrimes F y} (1 + u π) ≤ 9 * (y + 1)^2` for any
`0 ≤ u π ≤ 2 / q^{deg π}` on `smallPrimes F y`. -/
theorem prod_one_add_smallPrimes_le (u : F[X] → ℝ) (y : ℕ)
    (hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u π)
    (hu : ∀ π ∈ smallPrimes (F := F) y, u π ≤ 2 / (Fintype.card F : ℝ) ^ π.natDegree) :
    (∏ π ∈ smallPrimes (F := F) y, (1 + u π)) ≤ 9 * ((y : ℝ) + 1) ^ 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hsum_le : (∑ π ∈ smallPrimes (F := F) y, u π) ≤ 2 * (1 + Real.log ((y : ℝ) + 1)) := by
    have hpart : smallPrimes (F := F) y = (Finset.Icc 1 y).biUnion (primesAtDegree (F := F)) := by
      ext p
      simp only [mem_smallPrimes, Finset.mem_biUnion, Finset.mem_Icc, mem_primesAtDegree_iff]
      constructor
      · rintro ⟨hm, hi, hle⟩; exact ⟨p.natDegree, ⟨hi.natDegree_pos, hle⟩, hm, rfl, hi⟩
      · rintro ⟨d, ⟨_, hle⟩, hm, rfl, hi⟩; exact ⟨hm, hi, hle⟩
    calc
      (∑ π ∈ smallPrimes (F := F) y, u π)
        ≤ ∑ π ∈ smallPrimes (F := F) y, (2 : ℝ) / q ^ π.natDegree := Finset.sum_le_sum hu
      _ = ∑ d ∈ Finset.Icc 1 y, ∑ π ∈ primesAtDegree (F := F) d, (2 : ℝ) / q ^ π.natDegree := by
          rw [hpart, Finset.sum_biUnion]
          intro d₁ _ d₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
      _ ≤ ∑ d ∈ Finset.Icc 1 y, (2 : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
          have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
          have hc : ∀ π ∈ primesAtDegree (F := F) d, (2 : ℝ) / q ^ π.natDegree = (2 : ℝ) / q ^ d :=
            fun π hπ => by rw [(mem_primesAtDegree_iff.mp hπ).2.1]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
          have hN : ((primesAtDegree (F := F) d).card : ℝ) * (d : ℝ) ≤ q ^ d := by
            rw [card_primesAtDegree_eq_card_P]
            dsimp only [q]
            exact_mod_cast OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d hdpos
          exact (div_le_div_iff₀ (by positivity) hdR).2 (by nlinarith)
      _ = 2 * ∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [div_eq_mul_inv]
      _ ≤ 2 * (1 + Real.log ((y : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hI : Finset.Icc 1 y = Finset.Ioc 0 y := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
          rw [hI]
          cases y with
          | zero => simp
          | succ y' =>
            have ht := harmonic_tail_le_one_add_log (show 0 < y' + 1 by omega)
            have hdiv : ((y' + 1 : ℕ) : ℝ) / (((0 : ℕ) : ℝ) + 1) = ((y' + 1 : ℕ) : ℝ) := by simp
            rw [hdiv] at ht
            have hlog_le : Real.log ((y' + 1 : ℕ) : ℝ) ≤ Real.log (((y' + 1 : ℕ) : ℝ) + 1) :=
              Real.log_le_log (by positivity) (by linarith)
            linarith
  have h1 : (∏ π ∈ smallPrimes (F := F) y, (1 + u π)) ≤ Real.exp (∑ π ∈ smallPrimes (F := F) y, u π) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun π hπ => by linarith [hu0 π hπ]) fun π _ => ?_
    linarith [Real.add_one_le_exp (u π)]
  calc
    (∏ π ∈ smallPrimes (F := F) y, (1 + u π))
      ≤ Real.exp (2 * (1 + Real.log ((y : ℝ) + 1))) := h1.trans (Real.exp_le_exp.mpr hsum_le)
    _ = Real.exp 2 * (Real.exp (Real.log ((y : ℝ) + 1))) ^ 2 := by
        rw [show (2 : ℝ) * (1 + Real.log ((y : ℝ) + 1)) = 2 + (2 : ℕ) * Real.log ((y : ℝ) + 1) by push_cast; ring,
          Real.exp_add, Real.exp_nat_mul]
    _ = Real.exp 2 * ((y : ℝ) + 1) ^ 2 := by rw [Real.exp_log (by positivity)]
    _ ≤ 9 * ((y : ℝ) + 1) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        rw [he2]
        nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

/-- Exponential relative bounds for the dyadic product of `sieveUpper` and `sieveTail` over
`J = range (y + 1)` with ranks `k i = K + i` (`K ≥ 8`). -/
theorem sieve_dyadic_exp_bounds (hq : 3 ≤ Fintype.card F) (u : F[X] → ℝ) (y K : ℕ) (hK : 8 ≤ K)
    (hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u π)
    (hu : ∀ π ∈ smallPrimes (F := F) y, u π ≤ 2 / (Fintype.card F : ℝ) ^ π.natDegree) :
    let J := Finset.range (y + 1)
    let B := dyadicBlock (smallPrimes (F := F) y) natDegree y
    let V := ∏ π ∈ smallPrimes (F := F) y, (1 - u π)
    V ≤ (∏ i ∈ J, sieveUpper u (B i) (K + i)) ∧
    (∏ i ∈ J, sieveUpper u (B i) (K + i)) - V ≤ V * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ∧
    (∑ i ∈ J, sieveTail u (B i) (K + i) * ∏ j ∈ J.erase i, sieveUpper u (B j) (K + j)) ≤
      V * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
  dsimp only
  let J := Finset.range (y + 1)
  let B := dyadicBlock (smallPrimes (F := F) y) natDegree y
  let v (i : ℕ) := sieveAvoid u (B i)
  let U (i : ℕ) := sieveUpper u (B i) (K + i)
  let E (i : ℕ) := sieveTail u (B i) (K + i)
  let δ (i : ℕ) := OddTwin.DoubleEmptyDyadicRoughSieve.localRelativeTail (K + i)
  let σ := ∑ i ∈ J, δ i
  have hT_props : ∀ π ∈ smallPrimes (F := F) y, π.Monic ∧ Irreducible π := fun π hπ =>
    let h := mem_smallPrimes.mp hπ; ⟨h.1, h.2.1⟩
  have hB_sub : ∀ i, B i ⊆ smallPrimes (F := F) y := fun i => Finset.filter_subset _ _
  have hu23 : ∀ π ∈ smallPrimes (F := F) y, u π ≤ 2 / 3 := fun π hπ => by
    have hq3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ π.natDegree := by
      have h1 : 3 ≤ Fintype.card F ^ π.natDegree :=
        hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) (hT_props π hπ).2.natDegree_pos)
      exact_mod_cast h1
    exact (hu π hπ).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq3)
  have hV_eq : (∏ π ∈ smallPrimes (F := F) y, (1 - u π)) = ∏ i ∈ J, v i := by
    have hcov := dyadicBlock_cover (smallPrimes (F := F) y) natDegree y fun π hπ =>
      ⟨(mem_smallPrimes.mp hπ).2.1.natDegree_pos, (mem_smallPrimes.mp hπ).2.2⟩
    have hdisj : (J : Set ℕ).PairwiseDisjoint B := fun i _ j _ hne =>
      dyadicBlock_disjoint (smallPrimes (F := F) y) natDegree y hne
    conv_lhs => rw [← hcov, Finset.prod_biUnion hdisj]
    rfl
  have hv0 : ∀ i ∈ J, 0 ≤ v i := fun i _ =>
    Finset.prod_nonneg fun π hπ => by linarith [hu23 π (hB_sub i hπ)]
  have hMass : ∀ i ∈ J, (∑ π ∈ B i, u π) ≤ 2 := fun i _ =>
    dyadicBlock_u_hitMass_le u (smallPrimes (F := F) y) y i hT_props hu
  have hblk : ∀ i ∈ J, v i ≤ U i ∧ U i - v i ≤ E i := fun i _ =>
    sieveBlock_bounds u (B i) (K + i) (fun π hπ => hu0 π (hB_sub i hπ))
      (fun π hπ => by linarith [hu23 π (hB_sub i hπ)])
  have hU0 : ∀ i ∈ J, 0 ≤ U i := fun i hi => (hv0 i hi).trans (hblk i hi).1
  have hrel : ∀ i ∈ J, E i ≤ δ i * v i := fun i hi =>
    sieveTail_le_relative u (B i) (K + i) (fun π hπ => hu0 π (hB_sub i hπ))
      (fun π hπ => hu23 π (hB_sub i hπ)) (hMass i hi)
  have hU_exp : ∀ i ∈ J, U i ≤ v i * Real.exp (δ i) := fun i hi => by
    calc
      U i ≤ v i + E i := by linarith [(hblk i hi).2]
      _ ≤ v i + δ i * v i := by linarith [hrel i hi]
      _ = v i * (δ i + 1) := by ring
      _ ≤ v i * Real.exp (δ i) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hv0 i hi)
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by
    dsimp only [δ, OddTwin.DoubleEmptyDyadicRoughSieve.localRelativeTail]; positivity
  -- Bound `σ = ∑_{i ≤ y} 3^10 / 2^(2(K+i)+1) ≤ 3^10 / 4^K ≤ 1` (since `K ≥ 8`).
  have hσ_le : σ ≤ (3 : ℝ) ^ 10 / (4 : ℝ) ^ K := by
    have hgeom : (∑ i ∈ J, ((1 / 4 : ℝ) ^ i)) ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num)]
      have h1 : 0 ≤ (1 / 4 : ℝ) ^ (y + 1) := by positivity
      have h2 : ((1 / 4 : ℝ) ^ (y + 1) - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (y + 1)) := by
        ring
      linarith
    calc
      σ = ∑ i ∈ J, ((3 : ℝ) ^ 10 / (2 * (4 : ℝ) ^ K)) * (1 / 4 : ℝ) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [δ, OddTwin.DoubleEmptyDyadicRoughSieve.localRelativeTail]
            have hden : (2 : ℝ) ^ (2 * (K + i) + 1) = 2 * (4 : ℝ) ^ K * (4 : ℝ) ^ i := by
              rw [show 2 * (K + i) + 1 = (2 * K + 2 * i) + 1 by omega, pow_succ, pow_add,
                show (2 : ℝ) ^ (2 * K) = (4 : ℝ) ^ K by rw [pow_mul]; norm_num,
                show (2 : ℝ) ^ (2 * i) = (4 : ℝ) ^ i by rw [pow_mul]; norm_num]
              ring
            rw [hden, one_div, inv_pow]
            ring
      _ = ((3 : ℝ) ^ 10 / (2 * (4 : ℝ) ^ K)) * ∑ i ∈ J, (1 / 4 : ℝ) ^ i := (Finset.mul_sum ..).symm
      _ ≤ ((3 : ℝ) ^ 10 / (2 * (4 : ℝ) ^ K)) * (4 / 3) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (3 : ℝ) ^ 10 / (4 : ℝ) ^ K := by
            have h4K : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h4K]
            nlinarith
  have hσ_le1 : σ ≤ 1 := by
    refine hσ_le.trans ?_
    rw [div_le_one (by positivity)]
    have h1 : (3 : ℝ) ^ 10 ≤ (4 : ℝ) ^ 8 := by norm_num
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hK)
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => hδ0 i
  have hexp_σ_le3 : Real.exp σ ≤ 3 :=
    (Real.exp_le_exp.mpr hσ_le1).trans Real.exp_one_lt_three.le
  have hexp_sub_le : Real.exp σ - 1 ≤ 3 * σ := by
    have h1 := Real.abs_exp_sub_one_le (show |σ| ≤ 1 by rw [abs_of_nonneg hσ0]; exact hσ_le1)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hσ0)), abs_of_nonneg hσ0] at h1
    linarith
  have hV0 : 0 ≤ ∏ i ∈ J, v i := Finset.prod_nonneg hv0
  rw [hV_eq]
  refine ⟨Finset.prod_le_prod₀ hv0 (fun i hi => (hblk i hi).1), ?_, ?_⟩
  · have hprod_le : (∏ i ∈ J, U i) ≤ (∏ i ∈ J, v i) * Real.exp σ := by
      calc
        (∏ i ∈ J, U i) ≤ ∏ i ∈ J, (v i * Real.exp (δ i)) := Finset.prod_le_prod₀ hU0 hU_exp
        _ = (∏ i ∈ J, v i) * Real.exp σ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    calc
      (∏ i ∈ J, U i) - (∏ i ∈ J, v i)
        ≤ (∏ i ∈ J, v i) * (Real.exp σ - 1) := by linarith
      _ ≤ (∏ i ∈ J, v i) * (3 * σ) := mul_le_mul_of_nonneg_left hexp_sub_le hV0
      _ ≤ (∏ i ∈ J, v i) * (3 * ((3 : ℝ) ^ 10 / (4 : ℝ) ^ K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ_le (by norm_num)) hV0
      _ = (∏ i ∈ J, v i) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring
  · have hterm_le : ∀ i ∈ J,
        E i * ∏ j ∈ J.erase i, U j ≤ (∏ l ∈ J, v l) * δ i * Real.exp σ := fun i hi => by
      have hSub : J.erase i ⊆ J := Finset.erase_subset i J
      have hExp : (∑ j ∈ J.erase i, δ j) ≤ σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => hδ0 j
      have hPart : (∏ j ∈ J.erase i, U j) ≤ (∏ j ∈ J.erase i, v j) * Real.exp σ := by
        calc
          (∏ j ∈ J.erase i, U j)
            ≤ ∏ j ∈ J.erase i, (v j * Real.exp (δ j)) :=
              Finset.prod_le_prod₀ (fun j hj => hU0 j (hSub hj)) (fun j hj => hU_exp j (hSub hj))
          _ = (∏ j ∈ J.erase i, v j) * Real.exp (∑ j ∈ J.erase i, δ j) := by
              rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          _ ≤ (∏ j ∈ J.erase i, v j) * Real.exp σ :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
                (Finset.prod_nonneg fun j hj => hv0 j (hSub hj))
      have hE0 : 0 ≤ E i := Finset.sum_nonneg fun L hL =>
        Finset.prod_nonneg fun π hπ =>
          hu0 π (hB_sub i ((Finset.mem_powersetCard.mp hL).1 hπ))
      calc
        E i * ∏ j ∈ J.erase i, U j
          ≤ (δ i * v i) * ((∏ j ∈ J.erase i, v j) * Real.exp σ) :=
            mul_le_mul (hrel i hi) hPart (Finset.prod_nonneg fun j hj => hU0 j (hSub hj))
              (mul_nonneg (hδ0 i) (hv0 i hi))
        _ = (v i * ∏ j ∈ J.erase i, v j) * δ i * Real.exp σ := by ring
        _ = (∏ l ∈ J, v l) * δ i * Real.exp σ := by rw [Finset.mul_prod_erase J v hi]
    calc
      (∑ i ∈ J, E i * ∏ j ∈ J.erase i, U j)
        ≤ ∑ i ∈ J, (∏ l ∈ J, v l) * δ i * Real.exp σ := Finset.sum_le_sum hterm_le
      _ = (∏ l ∈ J, v l) * σ * Real.exp σ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (∏ l ∈ J, v l) * ((3 : ℝ) ^ 10 / (4 : ℝ) ^ K) * 3 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hσ_le hV0) hexp_σ_le3
            (Real.exp_pos _).le (mul_nonneg hV0 (by positivity))
      _ = (∏ l ∈ J, v l) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring

/-- Count of monic polynomials of degree `≤ D` is at most `2 * q^D` (for `q ≥ 3`). -/
theorem card_monic_deg_le (hq : 3 ≤ Fintype.card F) (D : ℕ) :
    (((Finset.range (D + 1)).biUnion fun d =>
        (Finset.univ : Finset (M F d)).image Subtype.val).card : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ D := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hnat : ((Finset.range (D + 1)).biUnion fun d =>
      (Finset.univ : Finset (M F d)).image Subtype.val).card ≤
      ∑ d ∈ Finset.range (D + 1), Fintype.card F ^ d := by
    calc
      _ ≤ ∑ d ∈ Finset.range (D + 1), ((Finset.univ : Finset (M F d)).image Subtype.val).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.range (D + 1), (Finset.univ : Finset (M F d)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ d ∈ Finset.range (D + 1), Fintype.card F ^ d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.card_univ, card_M F d]
  have hR : (((Finset.range (D + 1)).biUnion fun d =>
      (Finset.univ : Finset (M F d)).image Subtype.val).card : ℝ) ≤
      ∑ d ∈ Finset.range (D + 1), q ^ d := by
    dsimp only [q]; exact_mod_cast hnat
  have hgeom : (∑ d ∈ Finset.range (D + 1), q ^ d) ≤ 2 * q ^ D := by
    rw [geom_sum_eq (by linarith)]
    have hq1 : 0 < q - 1 := by linarith
    rw [div_le_iff₀ hq1, pow_succ]
    have hqD : 0 ≤ q ^ D := by positivity
    nlinarith
  exact hR.trans hgeom

/-- **Master One-Sided Dyadic Bonferroni Sieve Theorem** for ANY nonnegative weight `W : M F n → ℝ`,
any local hit weight `0 ≤ u π ≤ 2 / q^{deg π}` on `smallPrimes F y`, and any truncation rank `K ≥ 8`
with `(4 * K + 6) * y ≤ D_max`:
if every squarefree product `D = ∏_{π ∈ S} π` (`S ⊆ smallPrimes F y`, `deg D ≤ D_max`) satisfies
`|(∑ A, if D ∣ A.1 then W A else 0) - M_W * ∏_{π ∈ S} u π| ≤ ε_rel * M_W * (∏_{π ∈ S} u π) + ε_abs`,
then the rough sum `∑_{A : ∀ π ∈ smallPrimes F y, ¬ π ∣ A.1} W A` matches
`M_W * ∏_{π ∈ smallPrimes F y} (1 - u π)` up to the exponential Fundamental-Lemma tail plus the
relative and absolute AP errors. -/
theorem dyadic_sieve_weighted_bound (hq : 3 ≤ Fintype.card F)
    {n y K D_max : ℕ} (hK : 8 ≤ K) (hDmax : (4 * K + 6) * y ≤ D_max)
    (W : M F n → ℝ) (hW0 : ∀ A : M F n, 0 ≤ W A)
    (u : F[X] → ℝ) (hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u π)
    (hu : ∀ π ∈ smallPrimes (F := F) y, u π ≤ 2 / (Fintype.card F : ℝ) ^ π.natDegree)
    {M_W ε_rel ε_abs : ℝ} (hMW0 : 0 ≤ M_W) (hεr0 : 0 ≤ ε_rel) (hεa0 : 0 ≤ ε_abs)
    (hAP : ∀ S : Finset F[X], S ⊆ smallPrimes (F := F) y → (∏ π ∈ S, π).natDegree ≤ D_max →
      |(∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) - M_W * (∏ π ∈ S, u π)| ≤
        ε_rel * M_W * (∏ π ∈ S, u π) + ε_abs) :
    |(∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) then W A else 0) -
      M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u π))| ≤
      M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      ε_rel * M_W * (18 * ((y : ℝ) + 1) ^ 2) +
      4 * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
  let T := smallPrimes (F := F) y
  let J := Finset.range (y + 1)
  let B := dyadicBlock T natDegree y
  let k (i : ℕ) := K + i
  have hT_props : ∀ π ∈ T, π.Monic ∧ Irreducible π := fun π hπ =>
    let h := mem_smallPrimes.mp hπ; ⟨h.1, h.2.1⟩
  have hB_sub : ∀ i, B i ⊆ T := fun i => Finset.filter_subset _ _
  have hB_disj : Pairwise (Function.onFun Disjoint B) := dyadicBlock_disjoint T natDegree y
  have hB_cov : J.biUnion B = T := dyadicBlock_cover T natDegree y fun π hπ =>
    ⟨(mem_smallPrimes.mp hπ).2.1.natDegree_pos, (mem_smallPrimes.mp hπ).2.2⟩
  -- Define actual and model upper / tail sums.
  let F_act : ℝ := ∑ A : M F n, if (∀ π ∈ T, ¬ π ∣ A.1) then W A else 0
  let U_act : ℝ := ∑ A : M F n, W A * ∏ i ∈ J, OddTwin.Bonferroni.upper ((B i).filter (· ∣ A.1)).card (k i)
  let E_act : ℝ := ∑ A : M F n, W A * ∑ i ∈ J,
      (∑ L ∈ (B i).powersetCard (2 * k i + 1), if ∀ p ∈ L, p ∣ A.1 then (1 : ℝ) else 0) *
      ∏ j ∈ J.erase i, OddTwin.Bonferroni.upper ((B j).filter (· ∣ A.1)).card (k j)
  let V_mod : ℝ := M_W * ∏ π ∈ T, (1 - u π)
  let U_mod : ℝ := M_W * ∏ i ∈ J, sieveUpper u (B i) (k i)
  let E_mod : ℝ := M_W * ∑ i ∈ J, sieveTail u (B i) (k i) * ∏ j ∈ J.erase i, sieveUpper u (B j) (k j)
  -- Step 1: Pointwise Bonferroni inequality `0 ≤ U_act - F_act ≤ E_act`.
  have hBonf_sum : 0 ≤ U_act - F_act ∧ U_act - F_act ≤ E_act := by
    have hF_eq : F_act = ∑ A : M F n, W A * ∏ i ∈ J, OddTwin.Bonferroni.avoid ((B i).filter (· ∣ A.1)).card := by
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hav : ∀ π ∈ T, ¬ π ∣ A.1
      · rw [ite_eq_left hav]
        have hp1 : (∏ i ∈ J, OddTwin.Bonferroni.avoid ((B i).filter (· ∣ A.1)).card) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          have hemp : (B i).filter (· ∣ A.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun π hπ => hav π (hB_sub i hπ)
          simp [hemp, OddTwin.Bonferroni.avoid]
        rw [hp1, mul_one]
      · rw [ite_eq_right hav]
        push Not at hav
        obtain ⟨π, hπT, hπA⟩ := hav
        rw [← hB_cov] at hπT
        obtain ⟨i, hiJ, hπB⟩ := Finset.mem_biUnion.mp hπT
        have hne : ((B i).filter (· ∣ A.1)).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨π, Finset.mem_filter.mpr ⟨hπB, hπA⟩⟩
        have hp0 : (∏ j ∈ J, OddTwin.Bonferroni.avoid ((B j).filter (· ∣ A.1)).card) = 0 :=
          Finset.prod_eq_zero hiJ (by simp [OddTwin.Bonferroni.avoid, hne])
        rw [hp0, mul_zero]
    rw [hF_eq]
    dsimp only [U_act, E_act]
    rw [← Finset.sum_sub_distrib]
    constructor
    · refine Finset.sum_nonneg fun A _ => ?_
      rw [← mul_sub]
      exact mul_nonneg (hW0 A) (OddTwin.Bonferroni.event_block_error J B (· ∣ A.1) k).1
    · refine Finset.sum_le_sum fun A _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (OddTwin.Bonferroni.event_block_error J B (· ∣ A.1) k).2 (hW0 A)
  -- Helper: for any `S ⊆ T`, `(∀ p ∈ S, p ∣ A.1) ↔ (∏ p ∈ S, p) ∣ A.1`, and `S ↦ ∏ p ∈ S, p` is injective.
  have hdvd_prod_iff : ∀ (S : Finset F[X]), S ⊆ T → ∀ (A : F[X]),
      (∀ p ∈ S, p ∣ A) ↔ (∏ p ∈ S, p) ∣ A := fun S hST A => by
    constructor
    · intro h
      refine Finset.prod_dvd_of_coprime ?_ h
      intro p hp r hr hne
      exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
        (hT_props p (hST hp)).1 (hT_props p (hST hp)).2
        (hT_props r (hST hr)).1 (hT_props r (hST hr)).2 hne
    · intro h p hp
      exact (Finset.dvd_prod_of_mem _ hp).trans h
  have hprod_inj : ∀ S₁ S₂ : Finset F[X], S₁ ⊆ T → S₂ ⊆ T →
      (∏ p ∈ S₁, p) = (∏ p ∈ S₂, p) → S₁ = S₂ := fun S₁ S₂ h₁ h₂ hEq => by
    have hnorm : ∀ S : Finset F[X], S ⊆ T → normalizedFactors (∏ p ∈ S, p) = S.val := fun S hS => by
      rw [show (∏ p ∈ S, p) = S.val.prod by simp [Finset.prod_val],
        normalizedFactors_prod_eq _ fun p hp => (hT_props p (hS hp)).2]
      calc
        S.val.map normalize = S.val.map id :=
          Multiset.map_congr rfl fun p hp => (hT_props p (hS hp)).1.normalize_eq_self
        _ = S.val := Multiset.map_id _
    apply Finset.val_injective
    rw [← hnorm S₁ h₁, ← hnorm S₂ h₂, hEq]
  let Monics : Finset F[X] :=
    (Finset.range (D_max + 1)).biUnion fun d => (Finset.univ : Finset (M F d)).image Subtype.val
  have hprod_mem_Monics : ∀ S : Finset F[X], S ⊆ T → (∏ p ∈ S, p).natDegree ≤ D_max →
      (∏ p ∈ S, p) ∈ Monics := fun S hST hdeg => by
    have hmon : (∏ p ∈ S, p).Monic := monic_prod_of_monic S id fun p hp => (hT_props p (hST hp)).1
    exact Finset.mem_biUnion.mpr ⟨(∏ p ∈ S, p).natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨⟨∏ p ∈ S, p, hmon, rfl⟩, Finset.mem_univ _, rfl⟩⟩
  -- Helper: bound sums over any finite index `ι` injecting into `S ⊆ T` with `deg(∏ S) ≤ D_max`.
  have hsum_inj_bound : ∀ (ι : Type _) [Fintype ι] (SOf : ι → Finset F[X]),
      Function.Injective SOf →
      (∀ x : ι, SOf x ⊆ T ∧ (∏ p ∈ SOf x, p).natDegree ≤ D_max) →
      (∑ x : ι, (ε_rel * M_W * (∏ p ∈ SOf x, u p) + ε_abs)) ≤
        ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
    intro ι _ SOf hinj hprop
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (∑ x : ι, ∏ p ∈ SOf x, u p) ≤ 9 * ((y : ℝ) + 1) ^ 2 := by
      have himg : (∑ x : ι, ∏ p ∈ SOf x, u p) =
          ∑ S ∈ Finset.univ.image SOf, ∏ p ∈ S, u p := by
        rw [Finset.sum_image fun a _ b _ h => hinj h]
      rw [himg]
      calc
        (∑ S ∈ Finset.univ.image SOf, ∏ p ∈ S, u p)
          ≤ ∑ S ∈ T.powerset, ∏ p ∈ S, u p :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun S hS => by
                obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
                exact Finset.mem_powerset.mpr (hprop x).1)
              (fun S hS _ => Finset.prod_nonneg fun π hπ => hu0 π (Finset.mem_powerset.mp hS hπ))
        _ = ∏ π ∈ T, (u π + 1) := by
            rw [Finset.prod_add]; simp only [Finset.prod_const_one, mul_one]
        _ = ∏ π ∈ T, (1 + u π) := Finset.prod_congr rfl fun _ _ => add_comm _ _
        _ ≤ 9 * ((y : ℝ) + 1) ^ 2 := prod_one_add_smallPrimes_le u y hu0 hu
    have h2 : (Fintype.card ι : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ D_max := by
      have hcard_le : Fintype.card ι ≤ Monics.card := by
        have h1' : (Finset.univ.image (fun x : ι => ∏ p ∈ SOf x, p)).card = Fintype.card ι := by
          rw [Finset.card_image_of_injective _ fun a b h =>
            hinj (hprod_inj _ _ (hprop a).1 (hprop b).1 h), Finset.card_univ]
        rw [← h1']
        exact Finset.card_le_card fun D hD => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
          exact hprod_mem_Monics (SOf x) (hprop x).1 (hprop x).2
      exact (Nat.cast_le.mpr hcard_le).trans (card_monic_deg_le hq D_max)
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hεr0 hMW0))
      (mul_le_mul_of_nonneg_right h2 hεa0)
  -- Step 2: Expand `U_act - U_mod` over upper-tuple index `UIdx`.
  let UIdx := ∀ i : ↥J, ↥((B i.1).powerset.filter fun L => L.card ≤ 2 * k i.1)
  let SU (c : UIdx) : Finset F[X] := Finset.univ.biUnion fun i : ↥J => (c i).1
  have hSU_disj : ∀ (c : UIdx) (i₁ i₂ : ↥J), i₁ ≠ i₂ → Disjoint (c i₁).1 (c i₂).1 := by
    intro c i₁ i₂ hne
    exact (hB_disj (fun h => hne (Subtype.ext h))).mono
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (c i₁).2).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (c i₂).2).1)
  have hSU_sub : ∀ c : UIdx, SU c ⊆ T := fun c p hp => by
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact hB_sub i.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp (c i).2).1 hpi)
  have hSU_deg : ∀ c : UIdx, (∏ p ∈ SU c, p).natDegree ≤ D_max := fun c => by
    have hd : (∏ p ∈ SU c, p).natDegree = ∑ p ∈ SU c, p.natDegree :=
      natDegree_prod_of_monic (SU c) id fun p hp => (hT_props p (hSU_sub c hp)).1
    rw [hd, Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hSU_disj c i₁ i₂ hne)]
    calc
      (∑ i : ↥J, ∑ p ∈ (c i).1, p.natDegree)
        = ∑ i ∈ J, ∑ p ∈ (if h : i ∈ J then (c ⟨i, h⟩).1 else ∅), p.natDegree := by
            rw [← Finset.sum_coe_sort J]
            refine Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
      _ ≤ ∑ i ∈ J, (2 * k i + 1) * dyadicCap y i := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [dite_eq_left hi]
            have hc := Finset.mem_filter.mp (c ⟨i, hi⟩).2
            have hcard : (c ⟨i, hi⟩).1.card ≤ 2 * k i := hc.2
            calc
              (∑ p ∈ (c ⟨i, hi⟩).1, p.natDegree)
                ≤ ∑ _p ∈ (c ⟨i, hi⟩).1, dyadicCap y i :=
                  Finset.sum_le_sum fun p hp =>
                    (Finset.mem_filter.mp (Finset.mem_powerset.mp hc.1 hp)).2.2
              _ = (c ⟨i, hi⟩).1.card * dyadicCap y i := by simp
              _ ≤ (2 * k i + 1) * dyadicCap y i := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (4 * K + 6) * y := dyadic_degree_cost y K (y + 1)
      _ ≤ D_max := hDmax
  have hSU_inj : Function.Injective SU := fun c₁ c₂ hEq => by
    funext i
    apply Subtype.ext
    ext p
    have hrec : ∀ c : UIdx, p ∈ (c i).1 ↔ p ∈ SU c ∧ p ∈ B i.1 := fun c => by
      constructor
      · intro hp
        exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩,
          Finset.mem_powerset.mp (Finset.mem_filter.mp (c i).2).1 hp⟩
      · rintro ⟨hpU, hpB⟩
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hpU
        by_cases hij : j = i
        · exact hij ▸ hpj
        · exfalso
          exact Finset.disjoint_left.mp (hB_disj (fun h => hij (Subtype.ext h)))
            (Finset.mem_powerset.mp (Finset.mem_filter.mp (c j).2).1 hpj) hpB
    rw [hrec c₁, hrec c₂, hEq]
  have hU_diff : |U_act - U_mod| ≤
      ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
    have hUact_exp : U_act = ∑ c : UIdx, (-1 : ℝ) ^ (SU c).card *
        (∑ A : M F n, if (∏ p ∈ SU c, p) ∣ A.1 then W A else 0) := by
      have hpt : ∀ A : M F n,
          (∏ i ∈ J, OddTwin.Bonferroni.upper ((B i).filter (· ∣ A.1)).card (k i)) =
          ∑ c : UIdx, if (∏ p ∈ SU c, p) ∣ A.1 then (-1 : ℝ) ^ (SU c).card else 0 := fun A => by
        rw [← Finset.prod_coe_sort J]
        have hin : ∀ i : ↥J,
            OddTwin.Bonferroni.upper ((B i.1).filter (· ∣ A.1)).card (k i.1) =
            ∑ L : ↥((B i.1).powerset.filter fun L => L.card ≤ 2 * k i.1),
              if ∀ p ∈ L.1, p ∣ A.1 then (-1 : ℝ) ^ L.1.card else 0 := fun i => by
          rw [bonferroni_upper_eq_filter_powerset, ← Finset.sum_coe_sort]
        rw [Finset.prod_congr rfl (fun i _ => hin i), Fintype.prod_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcard : (SU c).card = ∑ i : ↥J, (c i).1.card :=
          Finset.card_biUnion fun i₁ _ i₂ _ hne => hSU_disj c i₁ i₂ hne
        by_cases hdiv : (∏ p ∈ SU c, p) ∣ A.1
        · rw [ite_eq_left hdiv, hcard, ← Finset.prod_pow_eq_pow_sum]
          have hall := (hdvd_prod_iff (SU c) (hSU_sub c) A.1).mpr hdiv
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [ite_eq_left fun p hp => hall p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)]
        · rw [ite_eq_right hdiv]
          have hnot : ¬ ∀ p ∈ SU c, p ∣ A.1 := mt (hdvd_prod_iff (SU c) (hSU_sub c) A.1).mp hdiv
          push Not at hnot
          obtain ⟨p, hpU, hnd⟩ := hnot
          obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hpU
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun h => hnd (h p hpi))
      dsimp only [U_act]
      simp_rw [hpt, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    have hUmod_exp : U_mod = ∑ c : UIdx, (-1 : ℝ) ^ (SU c).card * (M_W * ∏ p ∈ SU c, u p) := by
      dsimp only [U_mod]
      rw [← Finset.prod_coe_sort J]
      have hin : ∀ i : ↥J, sieveUpper u (B i.1) (k i.1) =
          ∑ L : ↥((B i.1).powerset.filter fun L => L.card ≤ 2 * k i.1),
            (-1 : ℝ) ^ L.1.card * ∏ p ∈ L.1, u p := fun i => by
        rw [sieveUpper_eq_filter_powerset, ← Finset.sum_coe_sort]
      rw [Finset.prod_congr rfl (fun i _ => hin i), Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcard : (SU c).card = ∑ i : ↥J, (c i).1.card :=
        Finset.card_biUnion fun i₁ _ i₂ _ hne => hSU_disj c i₁ i₂ hne
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hcard,
        ← Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hSU_disj c i₁ i₂ hne)]
      ring
    rw [hUact_exp, hUmod_exp, ← Finset.sum_sub_distrib]
    calc
      |∑ c : UIdx, ((-1 : ℝ) ^ (SU c).card * (∑ A : M F n, if (∏ p ∈ SU c, p) ∣ A.1 then W A else 0) -
          (-1 : ℝ) ^ (SU c).card * (M_W * ∏ p ∈ SU c, u p))|
        ≤ ∑ c : UIdx, |(-1 : ℝ) ^ (SU c).card * ((∑ A : M F n, if (∏ p ∈ SU c, p) ∣ A.1 then W A else 0) -
            M_W * ∏ p ∈ SU c, u p)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun c _ => by ring_nf
      _ ≤ ∑ c : UIdx, (ε_rel * M_W * (∏ p ∈ SU c, u p) + ε_abs) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hAP (SU c) (hSU_sub c) (hSU_deg c)
      _ ≤ ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs :=
          hsum_inj_bound UIdx SU hSU_inj fun c => ⟨hSU_sub c, hSU_deg c⟩
  -- Step 3: Expand `E_act - E_mod` over tail-tuple index `EIdx`.
  let EIdx := Σ i : ↥J,
    ↥((B i.1).powersetCard (2 * k i.1 + 1)) ×
    (∀ j : ↥(J.erase i.1), ↥((B j.1).powerset.filter fun L => L.card ≤ 2 * k j.1))
  let SE (e : EIdx) : Finset F[X] :=
    e.2.1.1 ∪ Finset.univ.biUnion fun j : ↥(J.erase e.1.1) => (e.2.2 j).1
  have hSE_disj_tail : ∀ (e : EIdx) (j : ↥(J.erase e.1.1)), Disjoint e.2.1.1 (e.2.2 j).1 := by
    intro e j
    exact (hB_disj (Ne.symm (Finset.mem_erase.mp j.2).1)).mono
      (Finset.mem_powersetCard.mp e.2.1.2).1
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j).2).1)
  have hSE_disj_rest : ∀ (e : EIdx) (j₁ j₂ : ↥(J.erase e.1.1)), j₁ ≠ j₂ →
      Disjoint (e.2.2 j₁).1 (e.2.2 j₂).1 := by
    intro e j₁ j₂ hne
    exact (hB_disj (fun h => hne (Subtype.ext h))).mono
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j₁).2).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j₂).2).1)
  have hSE_disj_union : ∀ e : EIdx,
      Disjoint e.2.1.1 (Finset.univ.biUnion fun j : ↥(J.erase e.1.1) => (e.2.2 j).1) := fun e =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp2
      exact Finset.disjoint_left.mp (hSE_disj_tail e j) hp1 hpj
  have hSE_sub : ∀ e : EIdx, SE e ⊆ T := fun e p hp => by
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact hB_sub e.1.1 ((Finset.mem_powersetCard.mp e.2.1.2).1 hp1)
    · obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp2
      exact hB_sub j.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j).2).1 hpj)
  have hSE_deg : ∀ e : EIdx, (∏ p ∈ SE e, p).natDegree ≤ D_max := fun e => by
    have hd : (∏ p ∈ SE e, p).natDegree = ∑ p ∈ SE e, p.natDegree :=
      natDegree_prod_of_monic (SE e) id fun p hp => (hT_props p (hSE_sub e hp)).1
    rw [hd, Finset.sum_union (hSE_disj_union e),
      Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hSE_disj_rest e j₁ j₂ hne)]
    let f_deg (l : ℕ) : ℕ :=
      if h1 : l = e.1.1 then ∑ p ∈ e.2.1.1, p.natDegree
      else if h2 : l ∈ J.erase e.1.1 then ∑ p ∈ (e.2.2 ⟨l, h2⟩).1, p.natDegree
      else 0
    have hsum_eq : (∑ p ∈ e.2.1.1, p.natDegree) + (∑ j : ↥(J.erase e.1.1), ∑ p ∈ (e.2.2 j).1, p.natDegree) =
        ∑ l ∈ J, f_deg l := by
      rw [← Finset.add_sum_erase J f_deg e.1.2]
      congr 1
      · dsimp only [f_deg]; rw [dite_eq_left rfl]
      · rw [← Finset.sum_coe_sort (J.erase e.1.1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f_deg]
        rw [dite_eq_right (Finset.mem_erase.mp j.2).1, dite_eq_left j.2]
    rw [hsum_eq]
    calc
      (∑ l ∈ J, f_deg l) ≤ ∑ l ∈ J, (2 * k l + 1) * dyadicCap y l := by
        refine Finset.sum_le_sum fun l hl => ?_
        dsimp only [f_deg]
        by_cases h1 : l = e.1.1
        · rw [dite_eq_left h1, h1]
          have hc := Finset.mem_powersetCard.mp e.2.1.2
          calc
            (∑ p ∈ e.2.1.1, p.natDegree) ≤ ∑ _p ∈ e.2.1.1, dyadicCap y e.1.1 :=
              Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (hc.1 hp)).2.2
            _ = e.2.1.1.card * dyadicCap y e.1.1 := by simp
            _ = (2 * k e.1.1 + 1) * dyadicCap y e.1.1 := by rw [hc.2]
        · have h2 : l ∈ J.erase e.1.1 := Finset.mem_erase.mpr ⟨h1, hl⟩
          rw [dite_eq_right h1, dite_eq_left h2]
          have hc := Finset.mem_filter.mp (e.2.2 ⟨l, h2⟩).2
          have hcard : (e.2.2 ⟨l, h2⟩).1.card ≤ 2 * k l := hc.2
          calc
            (∑ p ∈ (e.2.2 ⟨l, h2⟩).1, p.natDegree) ≤ ∑ _p ∈ (e.2.2 ⟨l, h2⟩).1, dyadicCap y l :=
              Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hc.1 hp)).2.2
            _ = (e.2.2 ⟨l, h2⟩).1.card * dyadicCap y l := by simp
            _ ≤ (2 * k l + 1) * dyadicCap y l := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (4 * K + 6) * y := dyadic_degree_cost y K (y + 1)
      _ ≤ D_max := hDmax
  have hSE_inj : Function.Injective SE := by
    have hslice : ∀ (e : EIdx) (l : ℕ), l ∈ J →
        (SE e).filter (· ∈ B l) =
          if h1 : l = e.1.1 then e.2.1.1
          else if h2 : l ∈ J.erase e.1.1 then (e.2.2 ⟨l, h2⟩).1
          else ∅ := by
      intro e l hl
      by_cases h1 : l = e.1.1
      · rw [dite_eq_left h1]; subst h1
        ext p; simp only [SE, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp1 | ⟨j, hpj⟩, hpB⟩
          · exact hp1
          · exfalso
            exact Finset.disjoint_left.mp (hB_disj (Finset.mem_erase.mp j.2).1)
              (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j).2).1 hpj) hpB
        · intro hp
          exact ⟨Or.inl hp, (Finset.mem_powersetCard.mp e.2.1.2).1 hp⟩
      · have h2 : l ∈ J.erase e.1.1 := Finset.mem_erase.mpr ⟨h1, hl⟩
        rw [dite_eq_right h1, dite_eq_left h2]
        ext p; simp only [SE, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp1 | ⟨j, hpj⟩, hpB⟩
          · exfalso
            exact Finset.disjoint_left.mp (hB_disj (Ne.symm h1))
              ((Finset.mem_powersetCard.mp e.2.1.2).1 hp1) hpB
          · by_cases hjl : j.1 = l
            · exact (show j = ⟨l, h2⟩ from Subtype.ext hjl) ▸ hpj
            · exfalso
              exact Finset.disjoint_left.mp (hB_disj hjl)
                (Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 j).2).1 hpj) hpB
        · intro hp
          exact ⟨Or.inr ⟨⟨l, h2⟩, hp⟩,
            Finset.mem_powerset.mp (Finset.mem_filter.mp (e.2.2 ⟨l, h2⟩).2).1 hp⟩
    intro e₁ e₂ hEq
    have hidx : e₁.1.1 = e₂.1.1 := by
      refine OddTwin.Bonferroni.tail_block_unique J (fun l => 2 * k l)
        (fun l => ((SE e₁).filter (· ∈ B l)).card) ?_ ?_
      · refine ⟨e₁.1.2, ?_, fun l hl => ?_⟩
        · rw [hslice e₁ e₁.1.1 e₁.1.2, dite_eq_left rfl]
          exact (Finset.mem_powersetCard.mp e₁.2.1.2).2
        · rw [hslice e₁ l (Finset.mem_of_mem_erase hl), dite_eq_right (Finset.mem_erase.mp hl).1,
            dite_eq_left hl]
          exact (Finset.mem_filter.mp (e₁.2.2 ⟨l, hl⟩).2).2
      · refine ⟨e₂.1.2, ?_, fun l hl => ?_⟩
        · rw [hEq, hslice e₂ e₂.1.1 e₂.1.2, dite_eq_left rfl]
          exact (Finset.mem_powersetCard.mp e₂.2.1.2).2
        · rw [hEq, hslice e₂ l (Finset.mem_of_mem_erase hl), dite_eq_right (Finset.mem_erase.mp hl).1,
            dite_eq_left hl]
          exact (Finset.mem_filter.mp (e₂.2.2 ⟨l, hl⟩).2).2
    rcases e₁ with ⟨i₁, L₁, c₁⟩
    rcases e₂ with ⟨i₂, L₂, c₂⟩
    dsimp only at hidx
    have hi : i₁ = i₂ := Subtype.ext hidx
    subst hi
    congr 1
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      have h1 := hslice ⟨i₁, L₁, c₁⟩ i₁.1 i₁.2
      have h2 := hslice ⟨i₁, L₂, c₂⟩ i₁.1 i₁.2
      rw [dite_eq_left rfl] at h1 h2
      exact h1.symm.trans (by rw [hEq]; exact h2)
    · funext j
      apply Subtype.ext
      have h1 := hslice ⟨i₁, L₁, c₁⟩ j.1 (Finset.mem_of_mem_erase j.2)
      have h2 := hslice ⟨i₁, L₂, c₂⟩ j.1 (Finset.mem_of_mem_erase j.2)
      rw [dite_eq_right (Finset.mem_erase.mp j.2).1, dite_eq_left j.2] at h1 h2
      rw [← h1, hEq, h2]
  have hE_diff : |E_act - E_mod| ≤
      ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs := by
    let sgnE (e : EIdx) : ℝ := (-1 : ℝ) ^ (∑ j : ↥(J.erase e.1.1), (e.2.2 j).1.card)
    have hEact_exp : E_act = ∑ e : EIdx, sgnE e *
        (∑ A : M F n, if (∏ p ∈ SE e, p) ∣ A.1 then W A else 0) := by
      have hpt : ∀ A : M F n,
          (∑ i ∈ J,
            (∑ L ∈ (B i).powersetCard (2 * k i + 1), if ∀ p ∈ L, p ∣ A.1 then (1 : ℝ) else 0) *
            ∏ j ∈ J.erase i, OddTwin.Bonferroni.upper ((B j).filter (· ∣ A.1)).card (k j)) =
          ∑ e : EIdx, if (∏ p ∈ SE e, p) ∣ A.1 then sgnE e else 0 := fun A => by
        rw [← Finset.sum_coe_sort J, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort ((B i.1).powersetCard (2 * k i.1 + 1)),
          ← Finset.prod_coe_sort (J.erase i.1)]
        have hin : ∀ j : ↥(J.erase i.1),
            OddTwin.Bonferroni.upper ((B j.1).filter (· ∣ A.1)).card (k j.1) =
            ∑ L : ↥((B j.1).powerset.filter fun L => L.card ≤ 2 * k j.1),
              if ∀ p ∈ L.1, p ∣ A.1 then (-1 : ℝ) ^ L.1.card else 0 := fun j => by
          rw [bonferroni_upper_eq_filter_powerset, ← Finset.sum_coe_sort]
        rw [Finset.prod_congr rfl (fun j _ => hin j), Fintype.prod_sum, Finset.sum_mul_sum,
          ← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ => ?_
        rcases p with ⟨L, c⟩
        let e : EIdx := ⟨i, L, c⟩
        by_cases hdiv : (∏ r ∈ SE e, r) ∣ A.1
        · rw [ite_eq_left hdiv]
          have hall := (hdvd_prod_iff (SE e) (hSE_sub e) A.1).mpr hdiv
          have hL : ∀ r ∈ L.1, r ∣ A.1 := fun r hr => hall r (Finset.mem_union_left _ hr)
          rw [ite_eq_left hL, one_mul]
          calc
            (∏ j : ↥(J.erase i.1), if ∀ r ∈ (c j).1, r ∣ A.1 then (-1 : ℝ) ^ (c j).1.card else 0)
              = ∏ j : ↥(J.erase i.1), (-1 : ℝ) ^ (c j).1.card :=
                Finset.prod_congr rfl fun j _ =>
                  ite_eq_left fun r hr => hall r (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hr⟩))
            _ = sgnE e := Finset.prod_pow_eq_pow_sum _ _ _
        · rw [ite_eq_right hdiv]
          have hnot : ¬ ∀ r ∈ SE e, r ∣ A.1 := mt (hdvd_prod_iff (SE e) (hSE_sub e) A.1).mp hdiv
          push Not at hnot
          obtain ⟨r, hrU, hnd⟩ := hnot
          rcases Finset.mem_union.mp hrU with hr1 | hr2
          · rw [ite_eq_right fun h => hnd (h r hr1), zero_mul]
          · obtain ⟨j, _, hrj⟩ := Finset.mem_biUnion.mp hr2
            rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun h => hnd (h r hrj)), mul_zero]
      dsimp only [E_act]
      simp_rw [hpt, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    have hEmod_exp : E_mod = ∑ e : EIdx, sgnE e * (M_W * ∏ p ∈ SE e, u p) := by
      dsimp only [E_mod]
      rw [← Finset.sum_coe_sort J, Finset.mul_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sieveTail, ← Finset.sum_coe_sort ((B i.1).powersetCard (2 * k i.1 + 1)),
        ← Finset.prod_coe_sort (J.erase i.1)]
      have hin : ∀ j : ↥(J.erase i.1), sieveUpper u (B j.1) (k j.1) =
          ∑ L : ↥((B j.1).powerset.filter fun L => L.card ≤ 2 * k j.1),
            (-1 : ℝ) ^ L.1.card * ∏ p ∈ L.1, u p := fun j => by
        rw [sieveUpper_eq_filter_powerset, ← Finset.sum_coe_sort]
      rw [Finset.prod_congr rfl (fun j _ => hin j), Fintype.prod_sum, Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨L, c⟩
      let e : EIdx := ⟨i, L, c⟩
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_biUnion (fun j₁ _ j₂ _ hne => hSE_disj_rest e j₁ j₂ hne)]
      have hprodU : (∏ r ∈ SE e, u r) = (∏ r ∈ L.1, u r) *
          ∏ r ∈ (Finset.univ.biUnion fun j : ↥(J.erase i.1) => (c j).1), u r :=
        Finset.prod_union (hSE_disj_union e)
      rw [hprodU]
      dsimp only [sgnE, e]
      ring
    rw [hEact_exp, hEmod_exp, ← Finset.sum_sub_distrib]
    calc
      |∑ e : EIdx, (sgnE e * (∑ A : M F n, if (∏ p ∈ SE e, p) ∣ A.1 then W A else 0) -
          sgnE e * (M_W * ∏ p ∈ SE e, u p))|
        ≤ ∑ e : EIdx, |sgnE e * ((∑ A : M F n, if (∏ p ∈ SE e, p) ∣ A.1 then W A else 0) -
            M_W * ∏ p ∈ SE e, u p)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun e _ => by ring_nf
      _ ≤ ∑ e : EIdx, (ε_rel * M_W * (∏ p ∈ SE e, u p) + ε_abs) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul]
          have hsgn : |sgnE e| = 1 := by dsimp only [sgnE]; rw [abs_pow, abs_neg, abs_one, one_pow]
          rw [hsgn, one_mul]
          exact hAP (SE e) (hSE_sub e) (hSE_deg e)
      _ ≤ ε_rel * M_W * (9 * ((y : ℝ) + 1) ^ 2) + 2 * (Fintype.card F : ℝ) ^ D_max * ε_abs :=
          hsum_inj_bound EIdx SE hSE_inj fun e => ⟨hSE_sub e, hSE_deg e⟩
  -- Step 4: Combine Bonferroni bracket `U_act - E_act ≤ F_act ≤ U_act` with model bounds.
  have hmod := sieve_dyadic_exp_bounds hq u y K hK hu0 hu
  have hV_le_U : V_mod ≤ U_mod := mul_le_mul_of_nonneg_left hmod.1 hMW0
  have hU_sub_V : U_mod - V_mod ≤ V_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
    calc
      U_mod - V_mod = M_W * ((∏ i ∈ J, sieveUpper u (B i) (k i)) - ∏ π ∈ T, (1 - u π)) := by ring
      _ ≤ M_W * ((∏ π ∈ T, (1 - u π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) :=
          mul_le_mul_of_nonneg_left hmod.2.1 hMW0
      _ = V_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring
  have hE_mod_le : E_mod ≤ V_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
    calc
      E_mod ≤ M_W * ((∏ π ∈ T, (1 - u π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) :=
        mul_le_mul_of_nonneg_left hmod.2.2 hMW0
      _ = V_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring
  change |F_act - V_mod| ≤ _
  rw [abs_le]
  have hUabs := abs_le.mp hU_diff
  have hEabs := abs_le.mp hE_diff
  constructor <;> linarith

end GenericDyadicBonferroniSieve

/-! ## Section 3B: Buchstab-Free 1-Variable Model Comparison & 2-Variable Shifted Rough-Pair Bridge -/

section UnsignedModelBridgeAndShiftedSieve

variable {F : Type*} [Field F] [Fintype F]

/-- Divisor-sieve main model `M₁(κ, n, c, φ)` for an unsigned mark `unsignedMarkType n c φ`:
`n * (∏_{π ≤ y} (1 - |π|⁻¹)) * ∑_{E ∈ squarefreeRoughDivisors F y ⌊c n⌋} μ(E) φ(deg E / n) q^{-deg E}`. -/
def unsignedMarkM1 (F : Type*) [Field F] [Fintype F] (κ : ℝ) (n : ℕ) (c : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (n : ℝ) *
    (∏ π ∈ smallPrimes (F := F) (roughCutoff κ n), (1 - ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹)) *
    ∑ E ∈ squarefreeRoughDivisors F (roughCutoff κ n) (Nat.floor (c * (n : ℝ))),
      (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ)) *
        ((Fintype.card F : ℝ) ^ E.natDegree)⁻¹

/-- Pointwise bound `|unsignedMarkType n c φ m| ≤ M_φ * 2^{m.card}` whenever `|φ| ≤ M_φ`. -/
theorem abs_unsignedMarkType_le {n : ℕ} {c : ℝ} {φ : ℝ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ)
    (hφ : ∀ t, |φ t| ≤ M_φ) (m : Multiset ℕ) :
    |unsignedMarkType n c φ m| ≤ M_φ * (2 : ℝ) ^ m.card := by
  unfold unsignedMarkType
  calc
    |∑ s : Finset ↥(partLabels m),
        if mass (partWeight n m) s ≤ c then mobiusSign s * φ (mass (partWeight n m) s) else 0|
      ≤ ∑ s : Finset ↥(partLabels m),
          |if mass (partWeight n m) s ≤ c then mobiusSign s * φ (mass (partWeight n m) s) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Finset ↥(partLabels m), M_φ := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · rw [abs_mul, mobiusSign, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hφ _
        · rw [abs_zero]; exact hM
    _ = (Fintype.card (Finset ↥(partLabels m)) : ℝ) * M_φ := by simp
    _ = M_φ * (2 : ℝ) ^ m.card := by
        rw [Fintype.card_finset, Fintype.card_coe, card_partLabels, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- Uniform bound on `n * ∏_{π ≤ y} (1 - |π|⁻¹) ≤ exp(2q) / κ`. -/
theorem mul_prod_one_sub_inv_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (∏ π ∈ smallPrimes (F := F) (roughCutoff κ n), (1 - ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹)) ≤
      Real.exp (2 * (Fintype.card F : ℝ)) / κ := by
  set y := roughCutoff κ n
  have hbij : (∏ π ∈ smallPrimes (F := F) y, (1 - ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹)) =
      ∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹) := by
    symm
    unfold smallMonicPrimes
    rw [Finset.prod_image (by
      intro a _ b _ h
      exact Subtype.ext (congrArg (fun π : MonicPrime F => π.1) h))]
    rw [Finset.prod_attach (smallPrimes (F := F) y) (fun p => 1 - (polyNorm F p : ℝ)⁻¹)]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [polyNorm, ite_eq_right (mem_smallPrimes.mp hp).1.ne_zero, Nat.cast_pow]
  rw [hbij]
  have h1 := prod_one_sub_inv_le (F := F) hq y
  have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
  have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_div : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ0]; nlinarith
  calc
    (n : ℝ) * (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹))
      ≤ (n : ℝ) * (Real.exp (2 * (Fintype.card F : ℝ)) / ((y : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 hnpos.le
    _ = Real.exp (2 * (Fintype.card F : ℝ)) * ((n : ℝ) / ((y : ℝ) + 1)) := by ring
    _ ≤ Real.exp (2 * (Fintype.card F : ℝ)) * (1 / κ) :=
        mul_le_mul_of_nonneg_left hn_div (Real.exp_pos _).le
    _ = Real.exp (2 * (Fintype.card F : ℝ)) / κ := by ring

/-- Uniform bound `|unsignedMarkM1 F κ n c φ| ≤ (3 * exp(2q) / κ^2) * M_φ`. -/
theorem abs_unsignedMarkM1_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) {φ : ℝ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ)
    (hφ : ∀ t, |φ t| ≤ M_φ) :
    |unsignedMarkM1 F κ n c φ| ≤ (3 * Real.exp (2 * (Fintype.card F : ℝ)) / κ ^ 2) * M_φ := by
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hprod0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹) :=
    Finset.prod_nonneg fun π hπ => by
      have h1 : (1 : ℝ) ≤ q ^ π.natDegree := one_le_pow₀ (by linarith)
      have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
  have hD_le : Nat.floor (c * (n : ℝ)) ≤ n :=
    Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
  unfold unsignedMarkM1
  rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hprod0)]
  have hsum_abs :
      |∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
          (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ)) * (q ^ E.natDegree)⁻¹| ≤
        M_φ * (3 / κ) := by
    calc
      _ ≤ ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
            |(moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ)) * (q ^ E.natDegree)⁻¹| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))), M_φ * (q ^ E.natDegree)⁻¹ := by
          refine Finset.sum_le_sum fun E hE => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hqpos.le _))]
          have hmob1 : |(moebius F E : ℝ)| ≤ 1 := by
            have hsq := (mem_squarefreeRoughDivisors.mp hE).2.1
            unfold moebius; rw [hsq.moebius_eq]; push_cast
            rw [abs_pow, abs_neg, abs_one, one_pow]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul hmob1 (hφ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul M_φ))
            (inv_nonneg.mpr (pow_nonneg hqpos.le _))
      _ = M_φ * ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))), (q ^ E.natDegree)⁻¹ :=
          (Finset.mul_sum ..).symm
      _ ≤ M_φ * (3 / κ) := mul_le_mul_of_nonneg_left hsumE hM
  have hpre := mul_prod_one_sub_inv_le (F := F) hq hκ0 hκ1 hn
  calc
    (n : ℝ) * (∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)) *
        |∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
          (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ)) * (q ^ E.natDegree)⁻¹|
      ≤ (Real.exp (2 * q) / κ) * (M_φ * (3 / κ)) :=
        mul_le_mul hpre hsum_abs (abs_nonneg _) (by positivity)
    _ = (3 * Real.exp (2 * q) / κ ^ 2) * M_φ := by ring

/-- **Instantiation 1 — Buchstab-Free / Mertens-Free Model Comparison**:
Compares `modelMeasure κ n (unsignedMarkType n c φ)` directly to `unsignedMarkM1 F κ n c φ`
by evaluating the 1-variable empirical rough sum two ways (`roughFiber_card_bounds` at `Q = 1`
versus `dyadic_sieve_weighted_bound` with exact CRT `card_monic_dvd_eq`). -/
theorem abs_modelMeasure_unsignedMark_sub_M1_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n K : ℕ} (hn : 0 < n) (hK : 8 ≤ K)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {φ : ℝ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ) (hφ : ∀ t, |φ t| ≤ M_φ)
    (hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (roughCutoff κ n + 1) ≤ 1) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    |modelMeasure κ n (unsignedMarkType n c φ) - unsignedMarkM1 F κ n c φ| ≤
      (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) +
      M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hylt : y < n := roughCutoff_lt hn
  let Emp₁ : ℝ := ((n : ℝ) / q ^ n) *
    ∑ A : M F n, if A.1 ∈ Rough F n y then unsignedMarkType n c φ (AsymmetricRough.factorDegreeType A.1) else 0
  -- Side A: Compare `Emp₁` to `modelMeasure κ n (unsignedMarkType n c φ)` via `roughFiber_card_bounds` at `Q = 1`.
  have hSideA : |Emp₁ - modelMeasure κ n (unsignedMarkType n c φ)| ≤ (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) := by
    have hpart :
        (∑ A : M F n, if A.1 ∈ Rough F n y then unsignedMarkType n c φ (AsymmetricRough.factorDegreeType A.1) else 0) =
        ∑ m ∈ roughPartitions n y, unsignedMarkType n c φ m.parts * ((roughFiber (1 : F[X]) n y m).card : ℝ) := by
      have hdisj : (roughPartitions n y : Set (Nat.Partition n)).PairwiseDisjoint (roughFiber (1 : F[X]) n y) := by
        intro m₁ _ m₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro A h1 h2
        exact hne (Nat.Partition.ext
          ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1))
      have hbiU : (roughPartitions n y).biUnion (roughFiber (1 : F[X]) n y) =
          Finset.univ.filter fun A : M F n => A.1 ∈ Rough F n y := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, roughFiber,
          isCoprime_one_left, and_true]
        constructor
        · rintro ⟨_, _, hR, _⟩; exact hR
        · intro hR
          let m : Nat.Partition n :=
            ⟨AsymmetricRough.factorDegreeType A.1,
              fun hi => factorDegreeType_pos_of_rough hR _ hi,
              factorDegreeType_sum_of_rough hR⟩
          exact ⟨m, mem_roughPartitions.mpr (factorDegreeType_gt_of_rough hR), hR, rfl⟩
      rw [← Finset.sum_filter, ← hbiU, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc : ∀ A ∈ roughFiber (1 : F[X]) n y m,
          unsignedMarkType n c φ (AsymmetricRough.factorDegreeType A.1) = unsignedMarkType n c φ m.parts :=
        fun A hA => by rw [(Finset.mem_filter.mp hA).2.2.1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hEmp_diff :
        Emp₁ - modelMeasure κ n (unsignedMarkType n c φ) =
        ∑ m ∈ roughPartitions n y,
          unsignedMarkType n c φ m.parts *
            (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m) := by
      dsimp only [Emp₁]
      rw [hpart, modelMeasure, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hEmp_diff]
    have hterm : ∀ m ∈ roughPartitions n y,
        |unsignedMarkType n c φ m.parts *
            (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m)| ≤
          lambdaWeight n m * (M_φ * (2 : ℝ) ^ m.parts.card) * ((R : ℝ) * δ₀) := by
      intro m hm
      have hcard_m : (m.parts.card : ℝ) ≤ (R : ℝ) := by
        have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
        have hmul : m.parts.card * (y + 1) ≤ n := by
          have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
          have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
            intro s
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              intro h'
              rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
              exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
                (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
          exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
        have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
        have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
        have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
          rw [le_div_iff₀ hκ0]
          have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
          nlinarith
        exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr hc
      have hfib := roughFiber_card_bounds (F := F) hq monic_one hn (by simp) m hm hδ1
      have hscale : |((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m| ≤
          lambdaWeight n m * ((R : ℝ) * δ₀) := by
        have hle : ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) ≤ lambdaWeight n m := by
          calc
            ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ)
              ≤ ((n : ℝ) / q ^ n) * ((q ^ n / (n : ℝ)) * lambdaWeight n m) :=
                mul_le_mul_of_nonneg_left hfib.1 (by positivity)
            _ = lambdaWeight n m := by field_simp [hnpos.ne', (pow_pos hqpos n).ne']
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hlw0 : 0 ≤ lambdaWeight n m :=
          mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)
        calc
          lambdaWeight n m - ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ)
            = ((n : ℝ) / q ^ n) * ((q ^ n / (n : ℝ)) * lambdaWeight n m - ((roughFiber (1 : F[X]) n y m).card : ℝ)) := by
                field_simp [hnpos.ne', (pow_pos hqpos n).ne']
          _ ≤ ((n : ℝ) / q ^ n) * ((m.parts.card : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m)) :=
                mul_le_mul_of_nonneg_left hfib.2 (by positivity)
          _ = lambdaWeight n m * ((m.parts.card : ℝ) * δ₀) := by
                field_simp [hnpos.ne', (pow_pos hqpos n).ne']
          _ ≤ lambdaWeight n m * ((R : ℝ) * δ₀) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_m (by positivity)) hlw0
      rw [abs_mul]
      calc
        |unsignedMarkType n c φ m.parts| *
            |((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m|
          ≤ (M_φ * (2 : ℝ) ^ m.parts.card) * (lambdaWeight n m * ((R : ℝ) * δ₀)) :=
            mul_le_mul (abs_unsignedMarkType_le hM hφ m.parts) hscale (abs_nonneg _) (by positivity)
        _ = lambdaWeight n m * (M_φ * (2 : ℝ) ^ m.parts.card) * ((R : ℝ) * δ₀) := by ring
    have hM2 := modelMeasure_two_pow_le hκ0 hκ1 hn
    have hκ_bd : 2 / κ + 1 / κ ^ 2 ≤ 3 / κ ^ 2 := by
      have h1 : 1 / κ ≤ 1 / κ ^ 2 := by
        rw [div_le_div_iff₀ hκ0 (pow_pos hκ0 2)]; nlinarith
      have h2 : 2 / κ = 2 * (1 / κ) := by ring
      have h3 : 3 / κ ^ 2 = 2 * (1 / κ ^ 2) + 1 / κ ^ 2 := by ring
      linarith
    calc
      |∑ m ∈ roughPartitions n y,
          unsignedMarkType n c φ m.parts *
            (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m)|
        ≤ ∑ m ∈ roughPartitions n y,
            |unsignedMarkType n c φ m.parts *
              (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ roughPartitions n y, lambdaWeight n m * (M_φ * (2 : ℝ) ^ m.parts.card) * ((R : ℝ) * δ₀) :=
          Finset.sum_le_sum hterm
      _ = M_φ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) * ((R : ℝ) * δ₀) := by
          unfold modelMeasure
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ M_φ * (3 / κ ^ 2) * ((R : ℝ) * δ₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM2.trans hκ_bd) hM) (by positivity)
      _ = (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) := by ring
  -- Side B: Compare `Emp₁` to `unsignedMarkM1 F κ n c φ` via `unsignedMarkType_eq_divisor_sum`
  -- + `dyadic_sieve_weighted_bound` with exact CRT `card_monic_dvd_eq`.
  have hSideB : |Emp₁ - unsignedMarkM1 F κ n c φ| ≤
      (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
    let D₀ := Nat.floor (c * (n : ℝ))
    let ESet := squarefreeRoughDivisors F y D₀
    let coeffE (E : F[X]) : ℝ := (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ))
    have hcoeff_abs : ∀ E ∈ ESet, |coeffE E| ≤ M_φ := fun E hE => by
      dsimp only [coeffE]
      rw [abs_mul]
      have hsq := (mem_squarefreeRoughDivisors.mp hE).2.1
      have hmob1 : |(moebius F E : ℝ)| = 1 := by
        unfold moebius; rw [hsq.moebius_eq]; push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [hmob1, one_mul]; exact hφ _
    -- Expand `Emp₁` over `E ∈ ESet`.
    have hEmp_exp :
        (∑ A : M F n, if A.1 ∈ Rough F n y then unsignedMarkType n c φ (AsymmetricRough.factorDegreeType A.1) else 0) =
        ∑ E ∈ ESet, coeffE E * ∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
      calc
        _ = ∑ A : M F n, ∑ E ∈ ESet,
              if A.1 ∈ Rough F n y then (if E ∣ A.1 then coeffE E else 0) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hR : A.1 ∈ Rough F n y
            · rw [ite_eq_left hR, unsignedMarkType_eq_divisor_sum hn hc0 φ hR]
              refine Finset.sum_congr rfl fun E _ => by rw [ite_eq_left hR]
            · rw [ite_eq_right hR]; simp [hR]
        _ = ∑ E ∈ ESet, ∑ A : M F n,
              if A.1 ∈ Rough F n y then (if E ∣ A.1 then coeffE E else 0) else 0 := Finset.sum_comm
        _ = ∑ E ∈ ESet, coeffE E * ∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun E _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by
              by_cases h1 : A.1 ∈ Rough F n y <;> by_cases h2 : E ∣ A.1 <;> simp [h1, h2]
    -- Define the non-squarefree-relaxed sum `Emp₁'` (avoiding `smallPrimes F y` without `Squarefree A.1`).
    let Emp₁' : ℝ := ((n : ℝ) / q ^ n) *
      ∑ E ∈ ESet, coeffE E *
        ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0
    -- Bound `|Emp₁ - Emp₁'| ≤ M_φ * 2^R * n^2 / q^(y+1)`.
    have hnsq_err : |Emp₁ - Emp₁'| ≤ M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
      have hdiff : Emp₁ - Emp₁' = ((n : ℝ) / q ^ n) *
          ∑ E ∈ ESet, coeffE E *
            ((∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0)) := by
        dsimp only [Emp₁, Emp₁']
        rw [hEmp_exp, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun E _ => by ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / q ^ n)]
      have hinner : ∀ E ∈ ESet,
          |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
            (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0)| =
          ∑ A : M F n,
            if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
        intro E _
        rw [abs_sub_comm, ← Finset.sum_sub_distrib]
        have hpt : ∀ A : M F n,
            (if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) =
            if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
          intro A
          have hR_iff : A.1 ∈ Rough F n y ↔ Squarefree A.1 ∧ ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 := by
            rw [AsymmetricRough.mem_rough_iff_factors]
            constructor
            · rintro ⟨_, hsq, hgt⟩
              refine ⟨hsq, fun π hπ hdvd => ?_⟩
              have hπ' := mem_smallPrimes.mp hπ
              have hmem := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩
              have := hgt π hmem; omega
            · rintro ⟨hsq, hav⟩
              refine ⟨A.2, hsq, fun p hp => ?_⟩
              have hf := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hp
              by_contra hle
              exact hav p (mem_smallPrimes.mpr ⟨hf.2.1, hf.1, by omega⟩) hf.2.2
          rw [hR_iff]
          by_cases h1 : ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 <;>
            by_cases h2 : Squarefree A.1 <;>
            by_cases h3 : E ∣ A.1 <;>
            simp [h1, h2, h3]
        rw [Finset.sum_congr rfl fun A _ => hpt A, abs_of_nonneg (Finset.sum_nonneg fun A _ => by split_ifs <;> norm_num)]
      have hbad_sum :
          (∑ E ∈ ESet, |coeffE E| *
            ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0) ≤
          M_φ * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1)) := by
        calc
          _ ≤ ∑ E ∈ ESet, M_φ *
                ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun E hE =>
                mul_le_mul_of_nonneg_right (hcoeff_abs E hE)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          _ = M_φ * ∑ A : M F n, ∑ E ∈ ESet,
                if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ M_φ * ∑ A : M F n,
                if (∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1) then (2 : ℝ) ^ R else 0 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) hM
              by_cases hcond : (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1
              · have hex : ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1 := by
                  have hnotnd : ¬ (normalizedFactors A.1).Nodup :=
                    mt (squarefree_iff_nodup_normalizedFactors A.2.1.ne_zero).mpr hcond.2
                  rw [Multiset.nodup_iff_count_le_one] at hnotnd
                  push Not at hnotnd
                  obtain ⟨P, hPcnt⟩ := hnotnd
                  have hPmem : P ∈ normalizedFactors A.1 := Multiset.count_pos.mp (by omega)
                  have hP' := (Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp hPmem
                  have hPgt : y < P.natDegree := by
                    by_contra hle
                    exact hcond.1 P (mem_smallPrimes.mpr ⟨hP'.2.1, hP'.1, by omega⟩) hP'.2.2
                  have hP2 : P ^ 2 ∣ A.1 := by
                    have hle : Multiset.replicate 2 P ≤ normalizedFactors A.1 :=
                      Multiset.le_iff_count.mpr fun x => by
                        by_cases hx : x = P
                        · subst hx; simp; omega
                        · simp [hx]
                    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
                    have hprod := congrArg Multiset.prod ht
                    rw [prod_normalizedFactors_eq A.2.1.ne_zero, A.2.1.normalize_eq_self,
                      Multiset.prod_add, Multiset.prod_replicate] at hprod
                    exact ⟨t.prod, hprod⟩
                  exact ⟨P, hP'.2.1, hP'.1, hPgt, hP2⟩
                rw [ite_eq_left hex]
                have hfilt : (∑ E ∈ ESet,
                    if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0) =
                    ((ESet.filter fun E => E ∣ A.1).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hfeq : (ESet.filter fun E => (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1) =
                      ESet.filter fun E => E ∣ A.1 := by
                    ext E; simp only [Finset.mem_filter]
                    exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hcond.1, hcond.2, h2⟩⟩
                  rw [hfeq]
                rw [hfilt]
                have hc1 := card_squarefreeRoughDivisors_dvd_le (F := F) (y := y) (D := D₀) A.2
                have hc2 := card_factorSet_le_floor_inv (F := F) hκ0 hκ1 hn A.2 hcond.1
                have hnat : (ESet.filter fun E => E ∣ A.1).card ≤ 2 ^ R :=
                  hc1.trans (Nat.pow_le_pow_right (by omega) hc2)
                exact_mod_cast hnat
              · have hzero : (∑ E ∈ ESet,
                    if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0) = 0 :=
                  Finset.sum_eq_zero fun E _ => ite_eq_right fun h => hcond ⟨h.1, h.2.1⟩
                rw [hzero]
                split_ifs <;> positivity
          _ = M_φ * (((Finset.univ.filter fun A : M F n =>
                ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1).card : ℝ) * (2 : ℝ) ^ R) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ M_φ * (((n : ℝ) * q ^ (n - y - 1)) * (2 : ℝ) ^ R) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hM
              have hcard := card_large_prime_sq_dvd_le (F := F) n y
              dsimp only [q]; exact_mod_cast hcard
          _ = M_φ * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1)) := by ring
      have hq_cancel : ((n : ℝ) / q ^ n) * ((n : ℝ) * q ^ (n - y - 1)) = (n : ℝ) ^ 2 / q ^ (y + 1) := by
        have hsplit : q ^ n = q ^ (n - y - 1) * q ^ (y + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit]
        field_simp [(pow_pos hqpos _).ne']
      calc
        ((n : ℝ) / q ^ n) * |∑ E ∈ ESet, coeffE E *
            ((∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0))|
          ≤ ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, |coeffE E| *
              |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
                (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0)| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun E _ => abs_mul _ _
        _ = ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, |coeffE E| *
              ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
            congr 1; refine Finset.sum_congr rfl fun E hE => by rw [hinner E hE]
        _ ≤ ((n : ℝ) / q ^ n) * (M_φ * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1))) :=
            mul_le_mul_of_nonneg_left hbad_sum (by positivity)
        _ = M_φ * (2 : ℝ) ^ R * (((n : ℝ) / q ^ n) * ((n : ℝ) * q ^ (n - y - 1))) := by ring
        _ = M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by rw [hq_cancel]; ring
    -- Bound `|Emp₁' - unsignedMarkM1 F κ n c φ|` via `dyadic_sieve_weighted_bound` on each `E ∈ ESet`.
    have hsieve_err : |Emp₁' - unsignedMarkM1 F κ n c φ| ≤
        (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
      let u₀ (π : F[X]) : ℝ := (q ^ π.natDegree)⁻¹
      have hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u₀ π := fun _ _ => by dsimp only [u₀]; positivity
      have hu_bd : ∀ π ∈ smallPrimes (F := F) y, u₀ π ≤ 2 / q ^ π.natDegree := fun π _ => by
        dsimp only [u₀]; rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hE_sieve : ∀ E ∈ ESet,
          |(∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
            (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))| ≤
          (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π)) *
            ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
        intro E hE
        obtain ⟨hEm, _, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hE
        let W (A : M F n) : ℝ := if E ∣ A.1 then 1 else 0
        have hsum_eq :
            (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) =
            ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) then W A else 0 := by
          refine Finset.sum_congr rfl fun A _ => by dsimp only [W]; split_ifs <;> simp_all
        rw [hsum_eq]
        have hAP : ∀ S : Finset F[X], S ⊆ smallPrimes (F := F) y →
            (∏ π ∈ S, π).natDegree ≤ (4 * K + 6) * y →
            |(∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) -
              (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ S, u₀ π)| ≤
            0 * (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ S, u₀ π) + 0 := by
          intro S hST hSdeg
          have hSm : (∏ π ∈ S, π).Monic :=
            monic_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
          have hcop : IsCoprime E (∏ π ∈ S, π) := by
            refine IsCoprime.prod_right fun π hπ => ?_
            have hπ' := mem_smallPrimes.mp (hST hπ)
            by_contra hnc
            have hdvd : π ∣ E := hπ'.2.1.dvd_iff_not_isCoprime.mpr fun h => hnc h.symm
            have hmem := (AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩
            have := hErough π hmem; omega
          have hEDm : (E * ∏ π ∈ S, π).Monic := hEm.mul hSm
          have hEDdeg : (E * ∏ π ∈ S, π).natDegree ≤ n := by
            rw [hEm.natDegree_mul hSm]; omega
          have hsum_card :
              (∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) =
              ((Finset.univ.filter fun A : M F n => E * (∏ π ∈ S, π) ∣ A.1).card : ℝ) := by
            have h1 : (∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) =
                ∑ A : M F n, if E * (∏ π ∈ S, π) ∣ A.1 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun A _ => ?_
              have hiff : ((∏ π ∈ S, π) ∣ A.1 ∧ E ∣ A.1) ↔ E * (∏ π ∈ S, π) ∣ A.1 :=
                ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd h2 h1,
                 fun h => ⟨(dvd_mul_left _ _).trans h, (dvd_mul_right _ _).trans h⟩⟩
              dsimp only [W]
              by_cases hD : (∏ π ∈ S, π) ∣ A.1 <;> by_cases hEd : E ∣ A.1 <;> simp_all
            rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_card, card_monic_dvd_eq n hEDm hEDdeg, Nat.cast_pow]
          have hprod_u : (∏ π ∈ S, u₀ π) = (q ^ (∏ π ∈ S, π).natDegree)⁻¹ := by
            have hd : (∏ π ∈ S, π).natDegree = ∑ π ∈ S, π.natDegree :=
              natDegree_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
            dsimp only [u₀]
            rw [hd, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
          rw [hprod_u]
          have hEq : q ^ (n - (E * ∏ π ∈ S, π).natDegree) =
              q ^ n * (q ^ E.natDegree)⁻¹ * (q ^ (∏ π ∈ S, π).natDegree)⁻¹ := by
            have hsplit : q ^ n = q ^ (n - (E * ∏ π ∈ S, π).natDegree) *
                q ^ E.natDegree * q ^ (∏ π ∈ S, π).natDegree := by
              rw [← pow_add, ← pow_add]; congr 1
              rw [hEm.natDegree_mul hSm]; omega
            rw [hsplit]
            field_simp [(pow_pos hqpos _).ne']
          change |q ^ (n - (E * ∏ π ∈ S, π).natDegree) - _| ≤ _
          rw [hEq, sub_self, abs_zero]
          norm_num
        have hds := dyadic_sieve_weighted_bound hq hK le_rfl W
          (fun A => by dsimp only [W]; split_ifs <;> norm_num)
          u₀ hu0 hu_bd (by positivity) le_rfl le_rfl hAP
        simpa only [zero_mul, add_zero, mul_zero] using hds
      have hdiff : Emp₁' - unsignedMarkM1 F κ n c φ =
          ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, coeffE E *
            ((∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))) := by
        dsimp only [Emp₁', unsignedMarkM1, ESet, D₀, coeffE, u₀]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun E _ => ?_
        field_simp [(pow_pos hqpos n).ne']
        ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / q ^ n)]
      have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
      have hpre := mul_prod_one_sub_inv_le (F := F) hq hκ0 hκ1 hn
      have hprod0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π) :=
        Finset.prod_nonneg fun π _ => by
          have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
          dsimp only [u₀]; linarith
      calc
        ((n : ℝ) / q ^ n) * |∑ E ∈ ESet, coeffE E * _|
          ≤ ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, |coeffE E| *
              ((q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π)) *
                ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hE_sieve E hE) (abs_nonneg _)
        _ ≤ ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, M_φ *
              ((q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π)) *
                ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E hE => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (hcoeff_abs E hE) (by positivity)
        _ = ((n : ℝ) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))) *
              (∑ E ∈ ESet, (q ^ E.natDegree)⁻¹) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun E _ => ?_
            field_simp [(pow_pos hqpos n).ne']
        _ ≤ (Real.exp (2 * q) / κ) * (3 / κ) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hpre hsumE (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hM)
              (by positivity)
        _ = (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by ring
    have htri := abs_sub_le Emp₁ Emp₁' (unsignedMarkM1 F κ n c φ)
    linarith
  have htri := abs_sub_le (modelMeasure κ n (unsignedMarkType n c φ)) Emp₁ (unsignedMarkM1 F κ n c φ)
  rw [abs_sub_comm (modelMeasure κ n (unsignedMarkType n c φ)) Emp₁] at htri
  linarith

/-- Uniform positive lower bound `singularSeries F 1 ≤ singularSeries F h` for every `h ≠ 0`
(for `3 ≤ |F|`). -/
theorem singularSeries_one_le (hq : 3 ≤ Fintype.card F) {h : F[X]} (hh : h ≠ 0) :
    0 < singularSeries F 1 ∧ singularSeries F 1 ≤ singularSeries F h := by
  have hq2 : 2 < Fintype.card F := by omega
  have h1pos : 0 < singularSeries F 1 := singularSeries_pos F hq2 one_ne_zero
  have hhpos : 0 < singularSeries F h := singularSeries_pos F hq2 hh
  refine ⟨h1pos, ?_⟩
  have hsum1 : Summable (fun π : MonicPrime F => Real.log (singularLocalFactor F 1 π)) := by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_singular_local_sub_one F one_ne_zero)
  have hsumh : Summable (fun π : MonicPrime F => Real.log (singularLocalFactor F h π)) := by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_singular_local_sub_one F hh)
  rw [show singularSeries F 1 = Real.exp (∑' π : MonicPrime F, Real.log (singularLocalFactor F 1 π)) from
      (Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq2 1) hsum1).symm,
    show singularSeries F h = Real.exp (∑' π : MonicPrime F, Real.log (singularLocalFactor F h π)) from
      (Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq2 h) hsumh).symm]
  refine Real.exp_le_exp.mpr (hsum1.tsum_le_tsum (fun π => ?_) hsumh)
  refine Real.log_le_log (singularLocalFactor_pos F hq2 1 π) ?_
  unfold singularLocalFactor
  have hnd1 : ¬ π.1 ∣ (1 : F[X]) := fun hd => π.2.2.not_isUnit (isUnit_of_dvd_one hd)
  rw [ite_eq_right hnd1]
  split_ifs with hdvd
  · have hN3 : (3 : ℝ) ≤ (polyNorm F π.1 : ℝ) := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero]
      have h1 : 3 ≤ Fintype.card F ^ π.1.natDegree :=
        hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) π.2.2.natDegree_pos)
      exact_mod_cast h1
    have hlo : 1 - ((polyNorm F π.1 : ℝ) - 1)⁻¹ ^ 2 ≤ 1 := by
      have : 0 ≤ ((polyNorm F π.1 : ℝ) - 1)⁻¹ ^ 2 := sq_nonneg _
      linarith
    have hhi : 1 ≤ (1 - (polyNorm F π.1 : ℝ)⁻¹)⁻¹ := by
      have hp : 0 < 1 - (polyNorm F π.1 : ℝ)⁻¹ := by
        have : (polyNorm F π.1 : ℝ)⁻¹ ≤ 1 / 3 := by
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hN3
        linarith
      exact (one_le_inv₀ hp).mpr (by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ (polyNorm F π.1 : ℝ))])
    linarith
  · exact le_rfl

/-- Exact algebraic factorization of the shifted local avoidance factor:
for every monic irreducible `π` and every `h`,
`1 - (if π ∣ h then 0 else (q^{deg π} - 1)⁻¹) = singularLocalFactor F h ⟨π, ...⟩ * (1 - (q^{deg π})⁻¹)`. -/
theorem shifted_local_avoid_eq_singular_mul (hq : 3 ≤ Fintype.card F)
    (h : F[X]) (π : MonicPrime F) :
    1 - (if π.1 ∣ h then (0 : ℝ) else ((Fintype.card F : ℝ) ^ π.1.natDegree - 1)⁻¹) =
      singularLocalFactor F h π * (1 - ((Fintype.card F : ℝ) ^ π.1.natDegree)⁻¹) := by
  let N : ℝ := (Fintype.card F : ℝ) ^ π.1.natDegree
  have hN3 : 3 ≤ N := by
    have h1 : 3 ≤ Fintype.card F ^ π.1.natDegree :=
      hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) π.2.2.natDegree_pos)
    dsimp only [N]; exact_mod_cast h1
  have hpoly : (polyNorm F π.1 : ℝ) = N := by
    rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
  unfold singularLocalFactor
  rw [hpoly]
  by_cases hdvd : π.1 ∣ h
  · rw [ite_eq_left hdvd, ite_eq_left hdvd, sub_zero]
    have hne : 1 - N⁻¹ ≠ 0 := by
      have : N⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hN3
      linarith
    exact (inv_mul_cancel₀ hne).symm
  · rw [ite_eq_right hdvd, ite_eq_right hdvd]
    change 1 - (N - 1)⁻¹ = (1 - (N - 1)⁻¹ ^ 2) * (1 - N⁻¹)
    have hN0 : N ≠ 0 := by linarith
    have hNm1 : N - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- Comparison of `(Nat.card (RayGroup E 0) : ℝ)⁻¹` with `(q^{deg E})⁻¹` for `y`-rough `E`
with `deg E ≤ n` (`0 < κ < 1`, `n > 0`):
`0 ≤ φ(E)⁻¹ - q^{-deg E} ≤ q^{-deg E} * (2 * R / q^{y+1})` when `R / q^{y+1} ≤ 1/2`. -/
theorem rayGroup_inv_sub_pow_inv_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {E : F[X]} (hE : E ∈ squarefreeRoughDivisors F (roughCutoff κ n) n)
    (hR_small : ((Nat.floor (1 / κ) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1 / 2) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    0 ≤ (Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹ ∧
    (Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹ ≤
      (q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1)) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  obtain ⟨hEm, hEsq, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hE
  let L := OddTwin.DiagonalPrimeSieveMass.labelledFactors E hEm.ne_zero
  let P : ℝ := ∏ π ∈ L, (1 - OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight π)
  have hphi_eq : (Nat.card (RayGroup E 0) : ℝ) = q ^ E.natDegree * P :=
    card_rayGroup_zero_eq_mul_prod E hEm
  have hP_le1 : P ≤ 1 := by
    calc
      P ≤ ∏ _π ∈ L, (1 : ℝ) := Finset.prod_le_prod₀
          (fun π _ => sub_nonneg.mpr (OddTwin.DoubleEmptyScaledPrimeSieve.reciprocalPrimeWeight_lt_one π).le)
          (fun π _ => by
            unfold OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight
            have : 0 ≤ (1 : ℝ) / q ^ π.1.natDegree := by positivity
            linarith)
      _ = 1 := Finset.prod_const_one
  have hL_card : (L.card : ℝ) ≤ (R : ℝ) := by
    have hmul : L.card * (y + 1) ≤ n := by
      have hprod_dvd : (∏ π ∈ L, π.1) ∣ E := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro π _ ρ _ hne
          exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            π.2.1 π.2.2 ρ.2.1 ρ.2.2 (fun h => hne (Subtype.ext h))
        · intro π hπ
          exact ((Polynomial.mem_normalizedFactors_iff hEm.ne_zero).mp
            ((OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors hEm.ne_zero π).mp hπ)).2.2
      have hdeg_le : (∑ π ∈ L, π.1.natDegree) ≤ n := by
        rw [← natDegree_prod_of_monic L (fun π => π.1) (fun π _ => π.2.1)]
        exact (natDegree_le_of_dvd hprod_dvd hEm.ne_zero).trans hEdeg
      calc
        L.card * (y + 1) = ∑ _π ∈ L, (y + 1) := by simp
        _ ≤ ∑ π ∈ L, π.1.natDegree := Finset.sum_le_sum fun π hπ => by
            have hmf := (Polynomial.mem_normalizedFactors_iff hEm.ne_zero).mp
              ((OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors hEm.ne_zero π).mp hπ)
            exact hErough π.1 ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hmf.1, hmf.2.1, hmf.2.2⟩)
        _ ≤ n := hdeg_le
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hmulR : (L.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc : (L.card : ℝ) ≤ 1 / κ := by
      rw [le_div_iff₀ hκ0]
      have h1 : (L.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
      nlinarith
    exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr hc
  have hP_ge : 1 - (R : ℝ) / q ^ (y + 1) ≤ P := by
    have hterm : ∀ π ∈ L, 1 - (q ^ (y + 1))⁻¹ ≤ 1 - OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight π := by
      intro π hπ
      unfold OddTwin.OrthogonalPrimeSieve.reciprocalPrimeWeight
      rw [one_div]
      have hmf := (Polynomial.mem_normalizedFactors_iff hEm.ne_zero).mp
        ((OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors hEm.ne_zero π).mp hπ)
      have hgt : y + 1 ≤ π.1.natDegree :=
        hErough π.1 ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hmf.1, hmf.2.1, hmf.2.2⟩)
      have hinv : (q ^ π.1.natDegree)⁻¹ ≤ (q ^ (y + 1))⁻¹ :=
        inv_anti₀ (pow_pos hqpos _) (pow_le_pow_right₀ (by linarith) hgt)
      linarith
    have hbase0 : 0 ≤ 1 - (q ^ (y + 1))⁻¹ := by
      have : (q ^ (y + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      linarith
    have hbern : 1 - (L.card : ℝ) * (q ^ (y + 1))⁻¹ ≤ (1 - (q ^ (y + 1))⁻¹) ^ L.card := by
      have h := one_add_mul_le_pow (a := -(q ^ (y + 1))⁻¹) (by linarith : (-2 : ℝ) ≤ -(q ^ (y + 1))⁻¹) L.card
      have h1 : 1 - (L.card : ℝ) * (q ^ (y + 1))⁻¹ = 1 + (L.card : ℝ) * (-(q ^ (y + 1))⁻¹) := by ring
      have h2 : 1 - (q ^ (y + 1))⁻¹ = 1 + (-(q ^ (y + 1))⁻¹) := by ring
      rw [h1, h2]; exact h
    calc
      1 - (R : ℝ) / q ^ (y + 1)
        = 1 - (R : ℝ) * (q ^ (y + 1))⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 1 - (L.card : ℝ) * (q ^ (y + 1))⁻¹ := by
          have := mul_le_mul_of_nonneg_right hL_card (inv_nonneg.mpr (pow_nonneg hqpos.le (y + 1)))
          linarith
      _ ≤ (1 - (q ^ (y + 1))⁻¹) ^ L.card := hbern
      _ = ∏ _π ∈ L, (1 - (q ^ (y + 1))⁻¹) := by simp
      _ ≤ P := Finset.prod_le_prod₀ (fun _ _ => hbase0) hterm
  have hP_pos : 1 / 2 ≤ P := by linarith
  rw [hphi_eq, mul_inv]
  constructor
  · have h1 : 1 ≤ P⁻¹ := (one_le_inv₀ (by linarith)).mpr hP_le1
    have h2 : (q ^ E.natDegree)⁻¹ * 1 ≤ (q ^ E.natDegree)⁻¹ * P⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  · have hinv : P⁻¹ - 1 ≤ 2 * (R : ℝ) / q ^ (y + 1) := by
      have hEq : P⁻¹ - 1 = (1 - P) / P := by field_simp [(by linarith : P ≠ 0)]
      rw [hEq, div_le_iff₀ (by linarith : 0 < P)]
      have h1mP : 1 - P ≤ (R : ℝ) / q ^ (y + 1) := by linarith
      have h2 : (R : ℝ) / q ^ (y + 1) ≤ 2 * (R : ℝ) / q ^ (y + 1) * P := by
        have hR0 : 0 ≤ (R : ℝ) / q ^ (y + 1) := by positivity
        have hEq2 : 2 * (R : ℝ) / q ^ (y + 1) * P = ((R : ℝ) / q ^ (y + 1)) * (2 * P) := by ring
        rw [hEq2]
        exact le_mul_of_one_le_right hR0 (by linarith)
      linarith
    calc
      (q ^ E.natDegree)⁻¹ * P⁻¹ - (q ^ E.natDegree)⁻¹
        = (q ^ E.natDegree)⁻¹ * (P⁻¹ - 1) := by ring
      _ ≤ (q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)

/-- Dropping non-coprime-to-`h` divisors from `squarefreeRoughDivisors F y D` (`D ≤ n`)
costs at most `3 / (κ^2 * q^(y+1))`. -/
theorem sum_squarefreeRoughDivisors_not_coprime_inv_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n D : ℕ} (hn : 0 < n) (hDn : D ≤ n)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope) :
    (∑ E ∈ (squarefreeRoughDivisors F (roughCutoff κ n) D).filter (fun E => ¬ IsCoprime E h),
        ((Fintype.card F : ℝ) ^ E.natDegree)⁻¹) ≤
      3 / (κ ^ 2 * (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1)) := by
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  let Hbig : Finset F[X] := (AsymmetricRough.factorSet h).filter fun P => y < P.natDegree
  have hHcard : (Hbig.card : ℝ) ≤ 1 / κ := by
    have hmul : Hbig.card * (y + 1) ≤ n := by
      have hprod_dvd : (∏ P ∈ Hbig, P) ∣ h := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro P hP R hR hne
          have hP' := (AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hP).1
          have hR' := (AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hR).1
          exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            hP'.2.1 hP'.1 hR'.2.1 hR'.1 hne
        · intro P hP
          exact ((AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hP).1).2.2
      have hdeg_le : (∑ P ∈ Hbig, P.natDegree) ≤ n := by
        have hmon : ∀ P ∈ Hbig, P.Monic := fun P hP =>
          ((AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hP).1).2.1
        have hd : (∏ P ∈ Hbig, P).natDegree = ∑ P ∈ Hbig, P.natDegree :=
          natDegree_prod_of_monic Hbig id hmon
        rw [← hd]
        exact (natDegree_le_of_dvd hprod_dvd hh.1).trans (natDegree_le_of_admissibleShift hh)
      calc
        Hbig.card * (y + 1) = ∑ _P ∈ Hbig, (y + 1) := by simp
        _ ≤ ∑ P ∈ Hbig, P.natDegree := Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2
        _ ≤ n := hdeg_le
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hmulR : (Hbig.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hκ0]
    have h1 : (Hbig.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
    nlinarith
  -- Every non-coprime `E` factors as `P * E'` for some `P ∈ Hbig` and `E' ∈ squarefreeRoughDivisors F y D`.
  have hcov : ((squarefreeRoughDivisors F y D).filter fun E => ¬ IsCoprime E h) ⊆
      Hbig.biUnion fun P => (squarefreeRoughDivisors F y D).image fun E' => P * E' := by
    intro E hE
    obtain ⟨hEmem, hnc⟩ := Finset.mem_filter.mp hE
    obtain ⟨hEm, hEsq, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hEmem
    have hexP : ∃ P ∈ AsymmetricRough.factorSet E, P ∣ h := by
      by_contra hall
      push Not at hall
      apply hnc
      rw [← prod_factorSet_eq hEm hEsq]
      refine IsCoprime.prod_left fun P hP => ?_
      have hPf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hP
      by_contra hnc
      exact hall P hP (hPf.1.dvd_iff_not_isCoprime.mpr hnc)
    obtain ⟨P, hPE, hPh⟩ := hexP
    have hPf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hPE
    have hPgt : y < P.natDegree := hErough P hPE
    have hPH : P ∈ Hbig := Finset.mem_filter.mpr
      ⟨(AsymmetricRough.mem_factorSet hh.1).mpr ⟨hPf.1, hPf.2.1, hPh⟩, hPgt⟩
    obtain ⟨E', hEE'⟩ := hPf.2.2
    have hE'm : E'.Monic := by
      have h1 := congrArg Polynomial.leadingCoeff hEE'
      rw [hEm.leadingCoeff, Polynomial.leadingCoeff_mul, hPf.2.1.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hE'sq : Squarefree E' := hEsq.squarefree_of_dvd ⟨P, by rw [hEE', mul_comm]⟩
    have hE'deg : E'.natDegree ≤ D := by
      have hd : E.natDegree = P.natDegree + E'.natDegree := by
        rw [hEE', hPf.2.1.natDegree_mul hE'm]
      omega
    have hE'rough : ∀ π ∈ AsymmetricRough.factorSet E', y < π.natDegree := fun π hπ => by
      have hπf := (AsymmetricRough.mem_factorSet hE'm.ne_zero).mp hπ
      exact hErough π ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr
        ⟨hπf.1, hπf.2.1, hπf.2.2.trans ⟨P, by rw [hEE', mul_comm]⟩⟩)
    exact Finset.mem_biUnion.mpr ⟨P, hPH, Finset.mem_image.mpr
      ⟨E', mem_squarefreeRoughDivisors.mpr ⟨hE'm, hE'sq, hE'deg, hE'rough⟩, hEE'.symm⟩⟩
  have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hDn
  have hbiU_le : ∀ (s : Finset F[X]) (g : F[X] → Finset F[X]),
      (∑ E ∈ s.biUnion g, (q ^ E.natDegree)⁻¹) ≤ ∑ P ∈ s, ∑ E ∈ g P, (q ^ E.natDegree)⁻¹ := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g)
        (f := fun E : F[X] => (q ^ E.natDegree)⁻¹)
      have h2 : 0 ≤ ∑ E ∈ g a ∩ s.biUnion g, (q ^ E.natDegree)⁻¹ :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
  calc
    (∑ E ∈ (squarefreeRoughDivisors F y D).filter (fun E => ¬ IsCoprime E h), (q ^ E.natDegree)⁻¹)
      ≤ ∑ E ∈ Hbig.biUnion (fun P => (squarefreeRoughDivisors F y D).image fun E' => P * E'), (q ^ E.natDegree)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ P ∈ Hbig, ∑ E ∈ (squarefreeRoughDivisors F y D).image (fun E' => P * E'), (q ^ E.natDegree)⁻¹ :=
        hbiU_le Hbig (fun P => (squarefreeRoughDivisors F y D).image fun E' => P * E')
    _ ≤ ∑ P ∈ Hbig, ∑ E' ∈ squarefreeRoughDivisors F y D, (q ^ (P * E').natDegree)⁻¹ :=
        Finset.sum_le_sum fun P _ => Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    _ ≤ ∑ _P ∈ Hbig, ((q ^ (y + 1))⁻¹ * (3 / κ)) := by
        refine Finset.sum_le_sum fun P hP => ?_
        have hPf := (AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hP).1
        have hPgt : y + 1 ≤ P.natDegree := (Finset.mem_filter.mp hP).2
        calc
          (∑ E' ∈ squarefreeRoughDivisors F y D, (q ^ (P * E').natDegree)⁻¹)
            = (q ^ P.natDegree)⁻¹ * ∑ E' ∈ squarefreeRoughDivisors F y D, (q ^ E'.natDegree)⁻¹ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun E' hE' => ?_
                rw [hPf.2.1.natDegree_mul (mem_squarefreeRoughDivisors.mp hE').1, pow_add, mul_inv]
          _ ≤ (q ^ (y + 1))⁻¹ * (3 / κ) :=
                mul_le_mul (inv_anti₀ (pow_pos hqpos _) (pow_le_pow_right₀ (by linarith) hPgt))
                  hsumE (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (Hbig.card : ℝ) * ((q ^ (y + 1))⁻¹ * (3 / κ)) := by simp
    _ ≤ (1 / κ) * ((q ^ (y + 1))⁻¹ * (3 / κ)) :=
        mul_le_mul_of_nonneg_right hHcard (by positivity)
    _ = 3 / (κ ^ 2 * q ^ (y + 1)) := by ring

set_option maxHeartbeats 800000 in
/-- **Instantiation 2 — Quantitative Bound on `directedRoughDiscrepancy` for ANY Unsigned Mark
Paired Against ANY Nonnegative Degree-Type Functional `g ≥ 0`**. -/
theorem abs_directedRoughDiscrepancy_unsignedMark_nonneg_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n K : ℕ} (hn : 0 < n) (hK : 8 ≤ K)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {φ : ℝ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ) (hφ : ∀ t, |φ t| ≤ M_φ)
    {g : Multiset ℕ → ℝ} (hg0 : ∀ m, 0 ≤ g m)
    {M_g : ℝ} (hMg0 : 0 ≤ M_g) (hgB : ∀ m ∈ roughPartitions n (roughCutoff κ n), g m.parts ≤ M_g)
    (hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (roughCutoff κ n + 1) ≤ 1)
    (hS_small : (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1)
    (hR_small : ((Nat.floor (1 / κ) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1 / 2) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    let D₀ : ℕ := Nat.floor (c * (n : ℝ))
    let D_max : ℕ := (4 * K + 6) * y
    let M_g_mod : ℝ := modelMeasure κ n g
    |directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) g| ≤
      -- (1) Fundamental Lemma exponential tail (2-var `18` + 1-var `3` = `21`)
      (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      -- (2) AP fiber-count + 1-var fiber-count `δ₀` error
      M_φ * M_g_mod *
        ((108 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) * ((R : ℝ) * δ₀)) +
      -- (3) Non-squarefree / shared-factor + singular truncation + Euler-totient + non-coprime `q^{-(y+1)}` tail
      (M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) +
        M_φ * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) +
        M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) / q ^ (y + 1))) +
      -- (4) Hayes Weil-RH character-sum error
      (8 * M_φ * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  set D₀ := Nat.floor (c * (n : ℝ))
  set D_max := (4 * K + 6) * y
  let M_g_mod : ℝ := modelMeasure κ n g
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hylt : y < n := roughCutoff_lt hn
  have hS1 := singularSeries_one_le hq hh.1
  have hSh_pos : 0 < singularSeries F h := hS1.1.trans_le hS1.2
  have hMg_mod0 : 0 ≤ M_g_mod :=
    Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)) (hg0 m.parts)
  let ESet := squarefreeRoughDivisors F y D₀
  let E_cop := ESet.filter fun E => IsCoprime E h
  let coeffE (E : F[X]) : ℝ := (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ))
  have hcoeff_abs : ∀ E ∈ ESet, |coeffE E| ≤ M_φ := fun E hE => by
    dsimp only [coeffE]
    rw [abs_mul]
    have hsq := (mem_squarefreeRoughDivisors.mp hE).2.1
    have hmob1 : |(moebius F E : ℝ)| = 1 := by
      unfold moebius; rw [hsq.moebius_eq]; push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hmob1, one_mul]; exact hφ _
  -- Exact factor identity on `smallPrimes F y`.
  let u₁ (π : F[X]) : ℝ := if π ∣ h then 0 else (q ^ π.natDegree - 1)⁻¹
  have hu1_0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u₁ π := fun π hπ => by
    dsimp only [u₁]; split_ifs
    · exact le_rfl
    · have h3 : 3 ≤ Fintype.card F ^ π.natDegree :=
        hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) (mem_smallPrimes.mp hπ).2.1.natDegree_pos)
      have h3R : (3 : ℝ) ≤ q ^ π.natDegree := by dsimp only [q]; exact_mod_cast h3
      exact inv_nonneg.mpr (by linarith)
  have hu1_bd : ∀ π ∈ smallPrimes (F := F) y, u₁ π ≤ 2 / q ^ π.natDegree := fun π hπ => by
    dsimp only [u₁]; split_ifs
    · positivity
    · have h3 : 3 ≤ Fintype.card F ^ π.natDegree :=
        hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) (mem_smallPrimes.mp hπ).2.1.natDegree_pos)
      have h3R : (3 : ℝ) ≤ q ^ π.natDegree := by dsimp only [q]; exact_mod_cast h3
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
  have hprod_u1_eq :
      (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) =
      (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) *
        (∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)) := by
    have hSmp_eq : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) =
        ∏ π ∈ smallPrimes (F := F) y,
          if hp : π.Monic ∧ Irreducible π then singularLocalFactor F h ⟨π, hp⟩ else 1 := by
      unfold smallMonicPrimes
      rw [Finset.prod_image (by
        intro a _ b _ h
        exact Subtype.ext (congrArg (fun π : MonicPrime F => π.1) h))]
      rw [← Finset.prod_attach (smallPrimes (F := F) y)
        (fun p => if hp : p.Monic ∧ Irreducible p then singularLocalFactor F h ⟨p, hp⟩ else 1)]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp' := mem_smallPrimes.mp p.2
      rw [dite_eq_left ⟨hp'.1, hp'.2.1⟩]
    rw [hSmp_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun π hπ => ?_
    have hp := mem_smallPrimes.mp hπ
    rw [dite_eq_left ⟨hp.1, hp.2.1⟩]
    exact shifted_local_avoid_eq_singular_mul hq h ⟨π, hp.1, hp.2.1⟩
  have htrunc_ratio := singularSeries_trunc_ratio_sub_one_le hq hκ0 hκ1 hn hh hS_small
  have htrunc_le3 : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h ≤ 3 := by
    have h1 := (abs_le.mp htrunc_ratio).2
    have h2 : 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) ≤ 2 := by
      have : 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) =
          2 * ((16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1)) := by ring
      linarith
    change (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h - 1 ≤
      2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) at h1
    linarith
  have htrunc_nonneg : 0 ≤ (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h :=
    div_nonneg (Finset.prod_nonneg fun π _ => (singularLocalFactor_pos F (by omega) h π).le) hSh_pos.le
  -- Define intermediate approximations:
  -- `Emp := empiricalPairMeasure F κ n slope h (unsignedMarkType n c φ) g`
  -- `EmpRelax` (drops `Squarefree A.1` & `Squarefree (A.1 * Y)` after expanding on `E_cop`)
  -- `ModCop` (replaces each `E ∈ E_cop` sum by its dyadic sieve main term)
  -- `ModFull := unsignedMarkM1 F κ n c φ * M_g_mod`
  let normC : ℝ := (n : ℝ) ^ 2 / (q ^ n * singularSeries F h)
  have hnormC0 : 0 ≤ normC := by positivity
  let Emp : ℝ := empiricalPairMeasure F κ n slope h (unsignedMarkType n c φ) g
  let EmpRelax : ℝ := normC * ∑ E ∈ E_cop, coeffE E *
    ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
      then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0
  let ModCop : ℝ := normC * ∑ E ∈ E_cop, coeffE E *
    ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod) *
      (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)))
  let ModFull : ℝ := unsignedMarkM1 F κ n c φ * M_g_mod
  -- STEP A: `|Emp - EmpRelax| ≤ M_φ * M_g * 2^R * (2 * n^3) / (singularSeries F 1 * q^(y+1))`.
  have hStepA : |Emp - EmpRelax| ≤
      M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) := by
    -- Expand `Emp` over `E ∈ E_cop` (exact because `Squarefree (A.1 * Y)` forces `IsCoprime E h`).
    have hEmp_eq : Emp = normC * ∑ E ∈ E_cop, coeffE E *
        ∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
            Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
      dsimp only [Emp, normC, empiricalPairMeasure, AsymmetricRough.pairSum]
      congr 1
      calc
        _ = ∑ A : M F n, ∑ E ∈ E_cop,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then coeffE E * g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hc : A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                Squarefree (A.1 * affine F slope h A.1)
            · rw [ite_eq_left hc, unsignedMarkType_eq_divisor_sum hn hc0 φ hc.1, Finset.sum_mul]
              rw [show E_cop = ESet.filter (fun E => IsCoprime E h) from rfl, Finset.sum_filter]
              refine Finset.sum_congr rfl fun E hE => ?_
              by_cases hEA : E ∣ A.1
              · have hEh : IsCoprime E h := by
                  have hcopXY : IsCoprime A.1 (affine F slope h A.1) :=
                    isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hc.2.2).1
                  have hcopEY : IsCoprime E (affine F slope h A.1) :=
                    IsCoprime.mono hEA dvd_rfl hcopXY
                  obtain ⟨a, b, hab⟩ := hcopEY
                  obtain ⟨k, hk⟩ := hEA
                  refine ⟨a + b * C (slope : F) * k, b, ?_⟩
                  have haff : affine F slope h A.1 = C (slope : F) * A.1 + h := rfl
                  rw [haff, hk] at hab
                  linear_combination hab
                dsimp only [coeffE]
                simp [hc.1, hc.2.1, hc.2.2, hEA, hEh]
              · simp [hEA]
            · rw [ite_eq_right hc]
              symm
              refine Finset.sum_eq_zero fun E _ => ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
        _ = ∑ E ∈ E_cop, ∑ A : M F n,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then coeffE E * g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := Finset.sum_comm
        _ = ∑ E ∈ E_cop, coeffE E * ∑ A : M F n,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
            refine Finset.sum_congr rfl fun E _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by
              by_cases h1 : A.1 ∈ Rough F n y <;> by_cases h2 : E ∣ A.1 <;> simp [h1, h2]
    rw [hEmp_eq]
    dsimp only [EmpRelax]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hnormC0]
    -- Bound the sum over `E ∈ E_cop` by swapping to `A : M F n` and counting bad `A`.
    have hinner : ∀ E ∈ E_cop,
        |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
            Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
         (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0)| =
        ∑ A : M F n,
          if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
              ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
      intro E _
      rw [abs_sub_comm, ← Finset.sum_sub_distrib]
      have hpt : ∀ A : M F n,
          (if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          (if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
          if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
              ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
        intro A
        have hR_iff : A.1 ∈ Rough F n y ↔ Squarefree A.1 ∧ ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 := by
          rw [AsymmetricRough.mem_rough_iff_factors]
          constructor
          · rintro ⟨_, hsq, hgt⟩
            refine ⟨hsq, fun π hπ hdvd => ?_⟩
            have hπ' := mem_smallPrimes.mp hπ
            have hmem := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩
            have := hgt π hmem; omega
          · rintro ⟨hsq, hav⟩
            refine ⟨A.2, hsq, fun p hp => ?_⟩
            have hf := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hp
            by_contra hle
            exact hav p (mem_smallPrimes.mpr ⟨hf.2.1, hf.1, by omega⟩) hf.2.2
        rw [hR_iff]
        by_cases h1 : ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 <;>
          by_cases h2 : affine F slope h A.1 ∈ Rough F n y <;>
          by_cases h3 : Squarefree A.1 <;>
          by_cases h4 : Squarefree (A.1 * affine F slope h A.1) <;>
          by_cases h5 : E ∣ A.1 <;>
          simp [h1, h2, h3, h4, h5]
      rw [Finset.sum_congr rfl fun A _ => hpt A,
        abs_of_nonneg (Finset.sum_nonneg fun A _ => by split_ifs; exact hg0 _; exact le_rfl)]
    let Bad1 : Finset (M F n) := Finset.univ.filter fun A : M F n =>
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1
    let Bad2 : Finset (M F n) := Finset.univ.filter fun A : M F n =>
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ∣ A.1 ∧ P ∣ affine F slope h A.1
    have hbad_sum :
        (∑ E ∈ E_cop, |coeffE E| *
          ∑ A : M F n,
            if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) ≤
        M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1)) := by
      calc
        _ ≤ ∑ E ∈ E_cop, M_φ *
              ∑ A : M F n,
                if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 :=
            Finset.sum_le_sum fun E hE =>
              mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1)
                (Finset.sum_nonneg fun _ _ => by split_ifs; exact hg0 _; exact le_rfl)
        _ = M_φ * ∑ A : M F n, ∑ E ∈ E_cop,
              if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ M_φ * ∑ A : M F n, if A ∈ Bad1 ∪ Bad2 then M_g * (2 : ℝ) ^ R else 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) hM
            by_cases hcond : (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧
                affine F slope h A.1 ∈ Rough F n y ∧
                ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1))
            · have hmemB : A ∈ Bad1 ∪ Bad2 := by
                by_cases hsqA : Squarefree A.1
                · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  have hnot_sq : ¬ Squarefree (A.1 * affine F slope h A.1) := fun h => hcond.2.2 ⟨hsqA, h⟩
                  have hnot_cop : ¬ IsCoprime A.1 (affine F slope h A.1) := fun hcop =>
                    hnot_sq (squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr hcop, hsqA, hcond.2.1.2.1⟩)
                  have hex : ∃ P ∈ AsymmetricRough.factorSet A.1, P ∣ affine F slope h A.1 := by
                    by_contra hall; push Not at hall; apply hnot_cop
                    conv_lhs => rw [← prod_factorSet_eq A.2.1 hsqA]
                    refine IsCoprime.prod_left fun P hP => ?_
                    by_contra hnc
                    exact hall P hP (((AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hP).1.dvd_iff_not_isCoprime.mpr hnc)
                  obtain ⟨P, hPA, hPY⟩ := hex
                  have hPf := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hPA
                  have hPgt : y < P.natDegree := by
                    by_contra hle
                    exact hcond.1 P (mem_smallPrimes.mpr ⟨hPf.2.1, hPf.1, by omega⟩) hPf.2.2
                  exact ⟨P, hPf.2.1, hPf.1, hPgt, hPf.2.2, hPY⟩
                · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  have hnotnd : ¬ (normalizedFactors A.1).Nodup :=
                    mt (squarefree_iff_nodup_normalizedFactors A.2.1.ne_zero).mpr hsqA
                  rw [Multiset.nodup_iff_count_le_one] at hnotnd
                  push Not at hnotnd
                  obtain ⟨P, hPcnt⟩ := hnotnd
                  have hPmem : P ∈ normalizedFactors A.1 := Multiset.count_pos.mp (by omega)
                  have hP' := (Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp hPmem
                  have hPgt : y < P.natDegree := by
                    by_contra hle
                    exact hcond.1 P (mem_smallPrimes.mpr ⟨hP'.2.1, hP'.1, by omega⟩) hP'.2.2
                  have hP2 : P ^ 2 ∣ A.1 := by
                    have hle : Multiset.replicate 2 P ≤ normalizedFactors A.1 :=
                      Multiset.le_iff_count.mpr fun x => by
                        by_cases hx : x = P
                        · subst hx; simp; omega
                        · simp [hx]
                    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
                    have hprod := congrArg Multiset.prod ht
                    rw [prod_normalizedFactors_eq A.2.1.ne_zero, A.2.1.normalize_eq_self,
                      Multiset.prod_add, Multiset.prod_replicate] at hprod
                    exact ⟨t.prod, hprod⟩
                  exact ⟨P, hP'.2.1, hP'.1, hPgt, hP2⟩
              rw [ite_eq_left hmemB]
              have hgY : g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) ≤ M_g := by
                let mY : Nat.Partition n :=
                  ⟨AsymmetricRough.factorDegreeType (affine F slope h A.1),
                    fun hi => factorDegreeType_pos_of_rough hcond.2.1 _ hi,
                    factorDegreeType_sum_of_rough hcond.2.1⟩
                exact hgB mY (mem_roughPartitions.mpr (factorDegreeType_gt_of_rough hcond.2.1))
              have hcardE : ((E_cop.filter fun E => E ∣ A.1).card : ℝ) ≤ (2 : ℝ) ^ R := by
                have hc0' : (E_cop.filter fun E => E ∣ A.1).card ≤ (ESet.filter fun E => E ∣ A.1).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
                have hc1 := card_squarefreeRoughDivisors_dvd_le (F := F) (y := y) (D := D₀) A.2
                have hc2 := card_factorSet_le_floor_inv (F := F) hκ0 hκ1 hn A.2 hcond.1
                exact_mod_cast hc0'.trans (hc1.trans (Nat.pow_le_pow_right (by omega) hc2))
              have hEqSum :
                  (∑ E ∈ E_cop,
                    if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                        ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                    then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
                  ((E_cop.filter fun E => E ∣ A.1).card : ℝ) *
                    g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hfeq : (E_cop.filter fun E => (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧
                    affine F slope h A.1 ∈ Rough F n y ∧
                    ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1) =
                    E_cop.filter fun E => E ∣ A.1 := by
                  ext E; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨h1, _, _, _, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨h1, hcond.1, hcond.2.1, hcond.2.2, h2⟩⟩
                rw [hfeq]
              rw [hEqSum, mul_comm M_g]
              exact mul_le_mul hcardE hgY (hg0 _) (by positivity)
            · have hzero : (∑ E ∈ E_cop,
                  if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                      ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                  then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) = 0 :=
                Finset.sum_eq_zero fun E _ => ite_eq_right fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
              rw [hzero]
              split_ifs <;> positivity
        _ = M_φ * (((Bad1 ∪ Bad2).card : ℝ) * (M_g * (2 : ℝ) ^ R)) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ M_φ * ((2 * (n : ℝ) * q ^ (n - y - 1)) * (M_g * (2 : ℝ) ^ R)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hM
            have h1 : Bad1.card ≤ n * Fintype.card F ^ (n - y - 1) := card_large_prime_sq_dvd_le (F := F) n y
            have h2 : Bad2.card ≤ n * Fintype.card F ^ (n - y - 1) := card_large_shared_prime_le (F := F) (y := y) hh
            have hU : (Bad1 ∪ Bad2).card ≤ 2 * n * Fintype.card F ^ (n - y - 1) := by
              have h3 := Finset.card_union_le Bad1 Bad2
              calc
                (Bad1 ∪ Bad2).card ≤ Bad1.card + Bad2.card := h3
                _ ≤ n * Fintype.card F ^ (n - y - 1) + n * Fintype.card F ^ (n - y - 1) := Nat.add_le_add h1 h2
                _ = 2 * n * Fintype.card F ^ (n - y - 1) := by ring
            dsimp only [q]; exact_mod_cast hU
        _ = M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1)) := by ring
    have hq_cancel : normC * (2 * (n : ℝ) * q ^ (n - y - 1)) ≤
        2 * (n : ℝ) ^ 3 / (singularSeries F 1 * q ^ (y + 1)) := by
      have hsplit : q ^ n = q ^ (n - y - 1) * q ^ (y + 1) := by rw [← pow_add]; congr 1; omega
      have hEq : normC * (2 * (n : ℝ) * q ^ (n - y - 1)) =
          2 * (n : ℝ) ^ 3 / (singularSeries F h * q ^ (y + 1)) := by
        dsimp only [normC]; rw [hsplit]; field_simp [(pow_pos hqpos _).ne', hSh_pos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hS1.1 (pow_pos hqpos _))
        (mul_le_mul_of_nonneg_right hS1.2 (pow_nonneg hqpos.le _))
    have hfactor_sub :
        (∑ E ∈ E_cop,
          (coeffE E * (∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
           coeffE E * (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0))) =
        ∑ E ∈ E_cop, coeffE E *
          ((∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
           (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0)) :=
      Finset.sum_congr rfl fun _ _ => (mul_sub ..).symm
    rw [hfactor_sub]
    calc
      normC * |∑ E ∈ E_cop, coeffE E * _|
        ≤ normC * ∑ E ∈ E_cop, |coeffE E| *
            |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
             (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0)| := by
          refine mul_le_mul_of_nonneg_left ?_ hnormC0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun E _ => abs_mul _ _
      _ = normC * ∑ E ∈ E_cop, |coeffE E| *
            ∑ A : M F n,
              if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
          congr 1; refine Finset.sum_congr rfl fun E hE => by rw [hinner E hE]
      _ ≤ normC * (M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1))) :=
          mul_le_mul_of_nonneg_left hbad_sum hnormC0
      _ = M_φ * M_g * (2 : ℝ) ^ R * (normC * (2 * (n : ℝ) * q ^ (n - y - 1))) := by ring
      _ ≤ M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3 / (singularSeries F 1 * q ^ (y + 1))) :=
          mul_le_mul_of_nonneg_left hq_cancel (by positivity)
      _ = M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) := by ring
  -- STEP B: `|EmpRelax - ModCop|` via `dyadic_sieve_weighted_bound` + `abs_ap_roughType_sum_sub_main_le` on each `E ∈ E_cop`.
  have hStepB : |EmpRelax - ModCop| ≤
      (18 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_φ * M_g_mod * ((108 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / (κ * singularSeries F 1)) * ((R : ℝ) * δ₀)) +
      (8 * M_φ * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
    let ε_rel : ℝ := (R : ℝ) * δ₀
    let ε_abs : ℝ := M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)
    have hE_sieve : ∀ E ∈ E_cop,
        let M_W : ℝ := (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)
        |(∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π))| ≤
        M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
        ε_rel * M_W * (18 * ((y : ℝ) + 1) ^ 2) +
        4 * q ^ D_max * ε_abs := by
      intro E hE
      dsimp only
      obtain ⟨hEmem, hEh⟩ := Finset.mem_filter.mp hE
      obtain ⟨hEm, _, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hEmem
      let W (A : M F n) : ℝ :=
        if E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
        then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0
      let M_W : ℝ := (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)
      have hsum_eq :
          (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
          ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) then W A else 0 := by
        refine Finset.sum_congr rfl fun A _ => by dsimp only [W]; split_ifs <;> simp_all
      rw [hsum_eq]
      refine dyadic_sieve_weighted_bound hq hK le_rfl W
        (fun A => by dsimp only [W]; split_ifs; exact hg0 _; exact le_rfl)
        u₁ hu1_0 hu1_bd (by positivity) (by positivity) (by positivity) ?_
      intro S hST hSdeg
      let D : F[X] := ∏ π ∈ S, π
      by_cases hbad : ∃ π ∈ S, π ∣ h
      · obtain ⟨π, hπS, hπh⟩ := hbad
        have hprod0 : (∏ p ∈ S, u₁ p) = 0 :=
          Finset.prod_eq_zero hπS (by dsimp only [u₁]; rw [ite_eq_left hπh])
        have hsum0 : (∑ A : M F n, if D ∣ A.1 then W A else 0) = 0 := by
          refine Finset.sum_eq_zero fun A _ => ?_
          by_cases hDA : D ∣ A.1
          · rw [ite_eq_left hDA]; dsimp only [W]
            refine ite_eq_right fun ⟨_, hYR⟩ => ?_
            have hπA : π ∣ A.1 := (Finset.dvd_prod_of_mem _ hπS).trans hDA
            have hπY : π ∣ affine F slope h A.1 :=
              (dvd_affine_iff_dvd_shift slope hπA).mpr hπh
            have hπ' := mem_smallPrimes.mp (hST hπS)
            have hgt := (AsymmetricRough.mem_rough_iff_factors n y).mp hYR |>.2.2 π
              ((AsymmetricRough.mem_factorSet hYR.1.1.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hπY⟩)
            omega
          · exact ite_eq_right hDA
        rw [hsum0, hprod0, mul_zero, sub_zero, abs_zero, mul_zero, zero_add]
        positivity
      · push Not at hbad
        have hDm : D.Monic := monic_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
        have hDh : IsCoprime D h := IsCoprime.prod_left fun π hπ => by
          by_contra hnc
          exact hbad π hπ ((mem_smallPrimes.mp (hST hπ)).2.1.dvd_iff_not_isCoprime.mpr hnc)
        have hEDcop : IsCoprime E D := IsCoprime.prod_right fun π hπ => by
          have hπ' := mem_smallPrimes.mp (hST hπ)
          by_contra hnc
          have hdvd : π ∣ E := hπ'.2.1.dvd_iff_not_isCoprime.mpr fun h => hnc h.symm
          have hgt := hErough π ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩)
          omega
        let Q : F[X] := E * D
        have hQm : Q.Monic := hEm.mul hDm
        have hDdeg : D.natDegree ≤ (4 * K + 6) * y := hSdeg
        have hQdeg : Q.natDegree ≤ n := by
          dsimp only [Q]; rw [hEm.natDegree_mul hDm]; omega
        have hQh : IsCoprime Q h := hEh.mul_left hDh
        -- Transfer sum over `A : M F n` to `Y : M F n` via `affineMonicEquiv F hh`.
        have hsum_Y :
            (∑ A : M F n, if D ∣ A.1 then W A else 0) =
            ∑ Y : M F n, if Y.1 ∈ Rough F n y ∧ Q ∣ Y.1 - h then g (AsymmetricRough.factorDegreeType Y.1) else 0 := by
          let e := affineMonicEquiv F hh
          conv_rhs => rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun A _ => ?_
          have heA : (e A).1 = affine F slope h A.1 := rfl
          have hdiv_iff : (D ∣ A.1 ∧ E ∣ A.1) ↔ Q ∣ (e A).1 - h := by
            have h1 : (D ∣ A.1 ∧ E ∣ A.1) ↔ Q ∣ A.1 :=
              ⟨fun ⟨h1', h2'⟩ => hEDcop.mul_dvd h2' h1',
               fun h' => ⟨(dvd_mul_left _ _).trans h', (dvd_mul_right _ _).trans h'⟩⟩
            have h2 : Q ∣ A.1 ↔ Q ∣ (e A).1 - h := by
              rw [heA, show affine F slope h A.1 - h = C (slope : F) * A.1 by unfold affine; ring]
              constructor
              · intro hd; exact hd.mul_left _
              · intro hd
                have hinv := hd.mul_left (C ((slope⁻¹ : Fˣ) : F))
                rw [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul] at hinv
                exact hinv
            exact h1.trans h2
          rw [heA]
          dsimp only [W]
          by_cases hD : D ∣ A.1
          · by_cases hEa : E ∣ A.1
            · have hQ : Q ∣ affine F slope h A.1 - h := hdiv_iff.mp ⟨hD, hEa⟩
              by_cases hY : affine F slope h A.1 ∈ Rough F n y
              · rw [ite_eq_left hD, ite_eq_left ⟨hEa, hY⟩, ite_eq_left ⟨hY, hQ⟩]
              · rw [ite_eq_left hD, ite_eq_right (fun h' => hY h'.2), ite_eq_right (fun h' => hY h'.1)]
            · have hQ : ¬ Q ∣ affine F slope h A.1 - h := fun h' => hEa (hdiv_iff.mpr h').2
              rw [ite_eq_left hD, ite_eq_right (fun h' => hEa h'.1), ite_eq_right (fun h' => hQ h'.2)]
          · have hQ : ¬ Q ∣ affine F slope h A.1 - h := fun h' => hD (hdiv_iff.mpr h').1
            rw [ite_eq_right hD, ite_eq_right (fun h' => hQ h'.2)]
        -- Multiplicative RayGroup cardinality: `φ(E * D)⁻¹ = φ(E)⁻¹ * ∏_{π ∈ S} u₁ π`.
        have hphi_prod : (Nat.card (RayGroup Q 0) : ℝ)⁻¹ =
            (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ∏ π ∈ S, u₁ π := by
          have hDcard : (Nat.card (RayGroup D 0) : ℝ) = ∏ π ∈ S, (q ^ π.natDegree - 1) := by
            have hind : ∀ U : Finset F[X], U ⊆ smallPrimes (F := F) y →
                (Nat.card (RayGroup (∏ π ∈ U, π) 0) : ℝ) = ∏ π ∈ U, (q ^ π.natDegree - 1) := by
              intro U
              induction U using Finset.induction_on with
              | empty =>
                intro _
                simp only [Finset.prod_empty]
                have h1 := card_rayGroup_zero_eq_mul_prod (F := F) 1 monic_one
                have hemp : OddTwin.DiagonalPrimeSieveMass.labelledFactors (1 : F[X]) one_ne_zero = ∅ := by
                  ext P
                  simp [OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors]
                rw [hemp, Finset.prod_empty, natDegree_one, pow_zero, mul_one] at h1
                exact h1
              | @insert a U ha ih =>
                intro hU
                have ha' := mem_smallPrimes.mp (hU (Finset.mem_insert_self a U))
                have hU' : U ⊆ smallPrimes (F := F) y := fun x hx => hU (Finset.mem_insert_of_mem hx)
                have hUm : (∏ π ∈ U, π).Monic :=
                  monic_prod_of_monic U id fun π hπ => (mem_smallPrimes.mp (hU' hπ)).1
                have hcopU : IsCoprime a (∏ π ∈ U, π) := IsCoprime.prod_right fun π hπ =>
                  OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
                    ha'.1 ha'.2.1 (mem_smallPrimes.mp (hU' hπ)).1 (mem_smallPrimes.mp (hU' hπ)).2.1
                    (fun hEq => ha (hEq ▸ hπ))
                rw [Finset.prod_insert ha, Finset.prod_insert ha,
                  card_rayGroup_zero_mul ha'.1 hUm hcopU,
                  card_rayGroup_zero_prime ha'.1 ha'.2.1, ih hU']
            exact hind S hST
          have hprod_u : (∏ π ∈ S, u₁ π) = (∏ π ∈ S, (q ^ π.natDegree - 1))⁻¹ := by
            rw [← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun π hπ => ?_
            dsimp only [u₁]; rw [ite_eq_right (hbad π hπ)]
          dsimp only [Q]
          rw [card_rayGroup_zero_mul hEm hDm hEDcop, mul_inv, hDcard, hprod_u]
        have hg_abs_eq : modelMeasure κ n (fun m => |g m|) = M_g_mod := by
          unfold modelMeasure M_g_mod
          refine Finset.sum_congr rfl fun m _ => by dsimp only; rw [abs_of_nonneg (hg0 m.parts)]
        have hgB_abs : ∀ m ∈ roughPartitions n y, |g m.parts| ≤ M_g := fun m hm => by
          rw [abs_of_nonneg (hg0 m.parts)]; exact hgB m hm
        have hAP_Q := abs_ap_roughType_sum_sub_main_le hq hκ0 hκ1 hn hQm hQdeg hQh g hMg0 hgB_abs hδ1
        rw [hsum_Y]
        dsimp only [M_W, ε_rel, ε_abs, δ₀, M_g_mod]
        have hAP_Q' :
            |(∑ Y : M F n, if Y.1 ∈ Rough F n y ∧ Q ∣ Y.1 - h then g (AsymmetricRough.factorDegreeType Y.1) else 0) -
              (Nat.card (RayGroup E 0) : ℝ)⁻¹ * (∏ π ∈ S, u₁ π) * ((q ^ n / (n : ℝ)) * modelMeasure κ n g)| ≤
            (Nat.card (RayGroup E 0) : ℝ)⁻¹ * (∏ π ∈ S, u₁ π) * ((q ^ n / (n : ℝ)) * modelMeasure κ n g) *
                ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1))) +
              M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
          dsimp only at hAP_Q
          rw [hphi_prod, hg_abs_eq] at hAP_Q
          exact hAP_Q
        refine (le_of_eq ?_).trans (hAP_Q'.trans (le_of_eq ?_))
        · congr 1; ring
        · ring
    -- Sum `hE_sieve` over `E ∈ E_cop` and bound the 3 error sums.
    have hdiff : EmpRelax - ModCop = normC * ∑ E ∈ E_cop, coeffE E *
        ((∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod) *
            (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)))) := by
      dsimp only [EmpRelax, ModCop]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun E _ => by ring
    rw [hdiff, abs_mul, abs_of_nonneg hnormC0]
    have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    -- Bound `∑_{E ∈ E_cop} φ(E)⁻¹ ≤ 2 * (3 / κ) = 6 / κ`.
    have hsum_phi_inv : (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 6 / κ := by
      have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
      calc
        (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹)
          ≤ ∑ E ∈ ESet, (Nat.card (RayGroup E 0) : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ ∑ E ∈ ESet, 2 * (q ^ E.natDegree)⁻¹ := by
            refine Finset.sum_le_sum fun E hE => ?_
            have hEn : E ∈ squarefreeRoughDivisors F y n := by
              obtain ⟨h1, h2, h3, h4⟩ := mem_squarefreeRoughDivisors.mp hE
              exact mem_squarefreeRoughDivisors.mpr ⟨h1, h2, h3.trans hD_le, h4⟩
            have hr := (rayGroup_inv_sub_pow_inv_le hq hκ0 hκ1 hn hEn hR_small).2
            have h1 : 2 * (R : ℝ) / q ^ (y + 1) ≤ 1 := by
              have hRs : (R : ℝ) / q ^ (y + 1) ≤ 1 / 2 := hR_small
              have hEq2 : 2 * (R : ℝ) / q ^ (y + 1) = 2 * ((R : ℝ) / q ^ (y + 1)) := by ring
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hqpos.le E.natDegree))
            have hr' : (Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹ ≤
                (q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1)) := hr
            linarith
        _ = 2 * ∑ E ∈ ESet, (q ^ E.natDegree)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ 2 * (3 / κ) := mul_le_mul_of_nonneg_left hsumE (by norm_num)
        _ = 6 / κ := by ring
    -- Bound `E_cop.card ≤ 2 * q ^ D₀`.
    have hEcop_card : (E_cop.card : ℝ) ≤ 2 * q ^ D₀ := by
      let MonD : Finset F[X] :=
        (Finset.range (D₀ + 1)).biUnion fun d => (Finset.univ : Finset (M F d)).image Subtype.val
      have hsub : E_cop ⊆ MonD := fun E hE => by
        obtain ⟨hEm, _, hEdeg, _⟩ := mem_squarefreeRoughDivisors.mp (Finset.mem_filter.mp hE).1
        exact Finset.mem_biUnion.mpr ⟨E.natDegree, Finset.mem_range.mpr (by omega),
          Finset.mem_image.mpr ⟨⟨E, hEm, rfl⟩, Finset.mem_univ _, rfl⟩⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_monic_deg_le hq D₀)
    -- Bound `n * ∏_{π ≤ y} (1 - u₁ π) / singularSeries F h ≤ 3 * exp(2q) / κ`.
    have hprod_norm_le :
        ((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h ≤
        3 * Real.exp (2 * q) / κ := by
      rw [hprod_u1_eq]
      have hpre := mul_prod_one_sub_inv_le (F := F) hq hκ0 hκ1 hn
      have hprod0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹) :=
        Finset.prod_nonneg fun π _ => by
          have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
          linarith
      calc
        ((n : ℝ) * ((∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) *
            ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹))) / singularSeries F h
          = ((∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h) *
              ((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)) := by ring
        _ ≤ 3 * (Real.exp (2 * q) / κ) :=
            mul_le_mul htrunc_le3 hpre (mul_nonneg hnpos.le hprod0) (by norm_num)
        _ = 3 * Real.exp (2 * q) / κ := by ring
    -- Bound the 3 summed terms cleanly.
    have hT1 : normC * ∑ E ∈ E_cop, M_φ *
        (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
          (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) ≤
        (18 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
      have hEq : normC * ∑ E ∈ E_cop, M_φ *
          (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
            (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) =
          (((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h) *
            (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
        dsimp only [normC]
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ => ?_
        field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
      rw [hEq]
      have h12 : (((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h) *
          (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 18 * Real.exp (2 * q) / κ ^ 2 := by
        calc
          _ ≤ (3 * Real.exp (2 * q) / κ) * (6 / κ) :=
              mul_le_mul hprod_norm_le hsum_phi_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 18 * Real.exp (2 * q) / κ ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hM) hMg_mod0) (by positivity)
    have hT2 : normC * ∑ E ∈ E_cop, M_φ *
        (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2)) ≤
        M_φ * M_g_mod * ((108 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / (κ * singularSeries F 1)) * ((R : ℝ) * δ₀)) := by
      have hEq : normC * ∑ E ∈ E_cop, M_φ *
          (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2)) =
          ((n : ℝ) / singularSeries F h) * (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) *
            M_φ * M_g_mod * (18 * ((y : ℝ) + 1) ^ 2 * ε_rel) := by
        dsimp only [normC]
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ => ?_
        field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
      rw [hEq]
      have hnS : (n : ℝ) / singularSeries F h ≤ (n : ℝ) / singularSeries F 1 :=
        div_le_div_of_nonneg_left hnpos.le hS1.1 hS1.2
      have h12 : ((n : ℝ) / singularSeries F h) * (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤
          6 * (n : ℝ) / (κ * singularSeries F 1) := by
        calc
          _ ≤ ((n : ℝ) / singularSeries F 1) * (6 / κ) :=
              mul_le_mul hnS hsum_phi_inv (Finset.sum_nonneg fun _ _ => by positivity)
                (div_nonneg hnpos.le hS1.1.le)
          _ = 6 * (n : ℝ) / (κ * singularSeries F 1) := by ring
      calc
        _ ≤ (6 * (n : ℝ) / (κ * singularSeries F 1)) * M_φ * M_g_mod * (18 * ((y : ℝ) + 1) ^ 2 * ε_rel) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hM) hMg_mod0) (by positivity)
        _ = M_φ * M_g_mod * ((108 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / (κ * singularSeries F 1)) * ((R : ℝ) * δ₀)) := by
            dsimp only [ε_rel]; ring
    have hT3 : normC * ∑ _E ∈ E_cop, M_φ * (4 * q ^ D_max * ε_abs) ≤
        (8 * M_φ * M_g / singularSeries F 1) *
          ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hnormS : normC ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F 1) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hqpos n) hS1.1)
          (mul_le_mul_of_nonneg_left hS1.2 (pow_nonneg hqpos.le n))
      calc
        normC * ((E_cop.card : ℝ) * (M_φ * (4 * q ^ D_max * ε_abs)))
          ≤ ((n : ℝ) ^ 2 / (q ^ n * singularSeries F 1)) * ((2 * q ^ D₀) * (M_φ * (4 * q ^ D_max * ε_abs))) :=
            mul_le_mul hnormS (mul_le_mul_of_nonneg_right hEcop_card (by positivity))
              (by positivity) (div_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hqpos.le n) hS1.1.le))
        _ = (8 * M_φ * M_g / singularSeries F 1) *
              ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
            dsimp only [ε_abs]; ring
    calc
      normC * |∑ E ∈ E_cop, coeffE E * _|
        ≤ normC * ∑ E ∈ E_cop, |coeffE E| *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
             ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2) +
             4 * q ^ D_max * ε_abs) := by
          refine mul_le_mul_of_nonneg_left ?_ hnormC0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hE_sieve E hE) (abs_nonneg _)
      _ ≤ normC * ∑ E ∈ E_cop, M_φ *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
             ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2) +
             4 * q ^ D_max * ε_abs) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E hE => ?_) hnormC0
          have hpos : 0 ≤ ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
             ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2) +
             4 * q ^ D_max * ε_abs := by
            have hp0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π) :=
              Finset.prod_nonneg fun π hπ => by
                have h1 := hu1_bd π hπ
                have h3 : (3 : ℝ) ≤ q ^ π.natDegree := by
                  have hnat : 3 ≤ Fintype.card F ^ π.natDegree :=
                    hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) (mem_smallPrimes.mp hπ).2.1.natDegree_pos)
                  dsimp only [q]; exact_mod_cast hnat
                have h23 : u₁ π ≤ 2 / 3 := h1.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3)
                linarith
            positivity
          exact mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1) hpos
      _ = normC * (∑ E ∈ E_cop, M_φ *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K))) +
          normC * (∑ E ∈ E_cop, M_φ *
            (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) * (18 * ((y : ℝ) + 1) ^ 2))) +
          normC * (∑ _E ∈ E_cop, M_φ * (4 * q ^ D_max * ε_abs)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      _ ≤ _ := by linarith
  -- STEP C: `|ModCop - ModFull| ≤ M_φ * M_g_mod * ((12 * exp(2q) / κ^2) * ((16 + 2/κ) + R + 1/κ) / q^(y+1))`.
  have hStepC : |ModCop - ModFull| ≤
      M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) / q ^ (y + 1)) := by
    have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    let P_sieve : ℝ := (n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)
    have hP_sieve0 : 0 ≤ P_sieve := mul_nonneg hnpos.le (Finset.prod_nonneg fun π _ => by
      have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      linarith)
    have hP_sieve_le : P_sieve ≤ Real.exp (2 * q) / κ := mul_prod_one_sub_inv_le hq hκ0 hκ1 hn
    let S_ratio : ℝ := (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h
    have hModCop_eq : ModCop = S_ratio * P_sieve * M_g_mod *
        ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹ := by
      dsimp only [ModCop, normC, S_ratio, P_sieve]
      rw [hprod_u1_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun E _ => ?_
      field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
    let ModCop1 : ℝ := P_sieve * M_g_mod * ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹
    let ModCop2 : ℝ := P_sieve * M_g_mod * ∑ E ∈ E_cop, coeffE E * (q ^ E.natDegree)⁻¹
    have hModFull_eq : ModFull = P_sieve * M_g_mod * ∑ E ∈ ESet, coeffE E * (q ^ E.natDegree)⁻¹ := by
      dsimp only [ModFull, unsignedMarkM1, P_sieve, ESet, D₀, coeffE]; ring
    have hsum_phi_inv : (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 6 / κ := by
      have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
      calc
        (∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹)
          ≤ ∑ E ∈ ESet, (Nat.card (RayGroup E 0) : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ ∑ E ∈ ESet, 2 * (q ^ E.natDegree)⁻¹ := by
            refine Finset.sum_le_sum fun E hE => ?_
            have hEn : E ∈ squarefreeRoughDivisors F y n := by
              obtain ⟨h1, h2, h3, h4⟩ := mem_squarefreeRoughDivisors.mp hE
              exact mem_squarefreeRoughDivisors.mpr ⟨h1, h2, h3.trans hD_le, h4⟩
            have hr := (rayGroup_inv_sub_pow_inv_le hq hκ0 hκ1 hn hEn hR_small).2
            have h1 : 2 * (R : ℝ) / q ^ (y + 1) ≤ 1 := by
              have hRs : (R : ℝ) / q ^ (y + 1) ≤ 1 / 2 := hR_small
              have hEq2 : 2 * (R : ℝ) / q ^ (y + 1) = 2 * ((R : ℝ) / q ^ (y + 1)) := by ring
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hqpos.le E.natDegree))
            have hr' : (Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹ ≤
                (q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1)) := hr
            linarith
        _ = 2 * ∑ E ∈ ESet, (q ^ E.natDegree)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ 2 * (3 / κ) := mul_le_mul_of_nonneg_left hsumE (by norm_num)
        _ = 6 / κ := by ring
    -- C1: `|ModCop - ModCop1| ≤ (12 * exp(2q) / κ^2) * M_φ * M_g_mod * (16 + 2/κ) / q^(y+1)`.
    have hC1 : |ModCop - ModCop1| ≤
        M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * (16 + 2 / κ) / q ^ (y + 1)) := by
      have hdiff : ModCop - ModCop1 =
          (S_ratio - 1) * (P_sieve * M_g_mod * ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹) := by
        rw [hModCop_eq]; dsimp only [ModCop1]; ring
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hS_bd : |∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹| ≤ M_φ * (6 / κ) := by
        calc
          _ ≤ ∑ E ∈ E_cop, |coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ E ∈ E_cop, M_φ * (Nat.card (RayGroup E 0) : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun E hE => ?_
              rw [abs_mul, abs_of_nonneg (a := (Nat.card (RayGroup E 0) : ℝ)⁻¹)
                (inv_nonneg.mpr (Nat.cast_nonneg _))]
              exact mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = M_φ * ∑ E ∈ E_cop, (Nat.card (RayGroup E 0) : ℝ)⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ M_φ * (6 / κ) := mul_le_mul_of_nonneg_left hsum_phi_inv hM
      calc
        |S_ratio - 1| * (P_sieve * M_g_mod * |∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹|)
          ≤ (2 * (16 + 2 / κ) / q ^ (y + 1)) * ((Real.exp (2 * q) / κ) * M_g_mod * (M_φ * (6 / κ))) :=
            mul_le_mul htrunc_ratio
              (mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * (16 + 2 / κ) / q ^ (y + 1)) := by ring
    -- C2: `|ModCop1 - ModCop2| ≤ (6 * exp(2q) / κ^2) * M_φ * M_g_mod * R / q^(y+1)`.
    have hC2 : |ModCop1 - ModCop2| ≤
        M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) := by
      have hdiff : ModCop1 - ModCop2 = P_sieve * M_g_mod *
          ∑ E ∈ E_cop, coeffE E * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹) := by
        dsimp only [ModCop1, ModCop2]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun E _ => by ring
      rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hsumE := sum_squarefreeRoughDivisors_inv_le (F := F) hκ0 hκ1 hn hD_le
      have hS_bd : |∑ E ∈ E_cop, coeffE E * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹)| ≤
          M_φ * (3 / κ) * (2 * (R : ℝ) / q ^ (y + 1)) := by
        calc
          _ ≤ ∑ E ∈ E_cop, |coeffE E * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ E ∈ E_cop, M_φ * ((q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1))) := by
              refine Finset.sum_le_sum fun E hE => ?_
              have hEn : E ∈ squarefreeRoughDivisors F y n := by
                obtain ⟨h1, h2, h3, h4⟩ := mem_squarefreeRoughDivisors.mp (Finset.mem_filter.mp hE).1
                exact mem_squarefreeRoughDivisors.mpr ⟨h1, h2, h3.trans hD_le, h4⟩
              have hr := rayGroup_inv_sub_pow_inv_le hq hκ0 hκ1 hn hEn hR_small
              rw [abs_mul, abs_of_nonneg hr.1]
              exact mul_le_mul (hcoeff_abs E (Finset.mem_filter.mp hE).1) hr.2 hr.1 hM
          _ ≤ ∑ E ∈ ESet, M_φ * ((q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ = M_φ * (∑ E ∈ ESet, (q ^ E.natDegree)⁻¹) * (2 * (R : ℝ) / q ^ (y + 1)) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ M_φ * (3 / κ) * (2 * (R : ℝ) / q ^ (y + 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumE hM) (by positivity)
      calc
        P_sieve * M_g_mod * |∑ E ∈ E_cop, coeffE E * _|
          ≤ (Real.exp (2 * q) / κ) * M_g_mod * (M_φ * (3 / κ) * (2 * (R : ℝ) / q ^ (y + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd (abs_nonneg _) (by positivity)
        _ = M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) := by ring
    -- C3: `|ModCop2 - ModFull| ≤ (3 * exp(2q) / κ^2) * M_φ * M_g_mod * (1 / κ) / q^(y+1)`.
    have hC3 : |ModCop2 - ModFull| ≤
        M_φ * M_g_mod * ((3 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) := by
      have hsplit_E : (∑ E ∈ ESet, coeffE E * (q ^ E.natDegree)⁻¹) -
          (∑ E ∈ E_cop, coeffE E * (q ^ E.natDegree)⁻¹) =
          ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹ := by
        have hpart := Finset.sum_filter_add_sum_filter_not ESet (fun E => IsCoprime E h)
          (fun E => coeffE E * (q ^ E.natDegree)⁻¹)
        change (∑ E ∈ E_cop, _) + _ = _ at hpart
        linarith
      have hdiff : ModFull - ModCop2 = P_sieve * M_g_mod *
          ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹ := by
        rw [hModFull_eq]; dsimp only [ModCop2]; rw [← mul_sub, hsplit_E]
      rw [abs_sub_comm, hdiff, abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hnc := sum_squarefreeRoughDivisors_not_coprime_inv_le (F := F) hq hκ0 hκ1 hn hD_le hh
      have hS_bd : |∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹| ≤
          M_φ * (3 / (κ ^ 2 * q ^ (y + 1))) := by
        calc
          _ ≤ ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), |coeffE E * (q ^ E.natDegree)⁻¹| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), M_φ * (q ^ E.natDegree)⁻¹ := by
              refine Finset.sum_le_sum fun E hE => ?_
              rw [abs_mul, abs_of_nonneg (a := (q ^ E.natDegree)⁻¹) (inv_nonneg.mpr (pow_nonneg hqpos.le _))]
              exact mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1)
                (inv_nonneg.mpr (pow_nonneg hqpos.le _))
          _ = M_φ * ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), (q ^ E.natDegree)⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ M_φ * (3 / (κ ^ 2 * q ^ (y + 1))) := mul_le_mul_of_nonneg_left hnc hM
      calc
        P_sieve * M_g_mod * |∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), _|
          ≤ (Real.exp (2 * q) / κ) * M_g_mod * (M_φ * (3 / (κ ^ 2 * q ^ (y + 1)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd (abs_nonneg _) (by positivity)
        _ = M_φ * M_g_mod * ((3 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) := by ring
    have htri1 := abs_sub_le ModCop ModCop1 ModFull
    have htri2 := abs_sub_le ModCop1 ModCop2 ModFull
    have hnon1 : 0 ≤ M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) := by positivity
    have hnon2 : 0 ≤ M_φ * M_g_mod * ((9 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) := by positivity
    have halg :
        M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * (16 + 2 / κ) / q ^ (y + 1)) +
        M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) +
        M_φ * M_g_mod * ((3 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) +
        M_φ * M_g_mod * ((6 * Real.exp (2 * q) / κ ^ 2) * (R : ℝ) / q ^ (y + 1)) +
        M_φ * M_g_mod * ((9 * Real.exp (2 * q) / κ ^ 2) * (1 / κ) / q ^ (y + 1)) =
        M_φ * M_g_mod * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) / q ^ (y + 1)) := by
      ring
    linarith
  -- STEP D: `|ModFull - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod|` via `abs_modelMeasure_unsignedMark_sub_M1_le`.
  have hStepD : |ModFull - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod| ≤
      (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_φ * M_g_mod * ((3 / κ ^ 2) * ((R : ℝ) * δ₀)) +
      M_φ * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) := by
    dsimp only [ModFull]
    rw [← sub_mul, abs_mul, abs_of_nonneg hMg_mod0, abs_sub_comm]
    have hM1 := abs_modelMeasure_unsignedMark_sub_M1_le hq hκ0 hκ1 hn hK hc0 hc1 hM hφ hdeg_room hδ1
    calc
      |modelMeasure κ n (unsignedMarkType n c φ) - unsignedMarkM1 F κ n c φ| * M_g_mod
        ≤ ((3 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
            (3 * M_φ / κ ^ 2) * ((R : ℝ) * δ₀) +
            M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) * M_g_mod :=
          mul_le_mul_of_nonneg_right hM1 hMg_mod0
      _ = (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
          M_φ * M_g_mod * ((3 / κ ^ 2) * ((R : ℝ) * δ₀)) +
          M_φ * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) := by ring
  -- Combine Steps A + B + C + D by triangle inequality!
  change |Emp - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod| ≤ _
  have h1 := abs_sub_le Emp EmpRelax (modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod)
  have h2 := abs_sub_le EmpRelax ModCop (modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod)
  have h3 := abs_sub_le ModCop ModFull (modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod)
  have htri : |Emp - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod| ≤
      |Emp - EmpRelax| + |EmpRelax - ModCop| + |ModCop - ModFull| +
        |ModFull - modelMeasure κ n (unsignedMarkType n c φ) * M_g_mod| := by linarith
  have hsum := add_le_add (add_le_add (add_le_add hStepA hStepB) hStepC) hStepD
  refine htri.trans (hsum.trans (le_of_eq ?_))
  dsimp only [q, R, δ₀, M_g_mod]
  ring

end UnsignedModelBridgeAndShiftedSieve

/-! ## Section 4: Unconditional Field #8 Closure, Peeling Obstructions & Reduced Closure Assembly -/

section UnconditionalField8AndPeelingObstructions

variable {F : Type*} [Field F] [Fintype F]

/-- Elementary exponential-crushing-polynomial decay: for any `a > 1`, `r > 0`, `C ≥ 0`, `m : ℕ`,
and `ε > 0`, eventually `C * (n : ℝ)^m / a^(r * n) ≤ ε`. -/
theorem eventually_poly_div_rpow_le {a r C ε : ℝ} (ha : 1 < a) (hr : 0 < r)
    (_hC : 0 ≤ C) (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) ^ m / a ^ (r * (n : ℝ))) ≤ ε := by
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hb : 0 < r * Real.log a := mul_pos hr hlog
  have h1 : Tendsto (fun x : ℝ => x ^ m * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h2 : Tendsto (fun n : ℕ => (r * Real.log a) * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => ((r * Real.log a) * (n : ℝ)) ^ m * Real.exp (-((r * Real.log a) * (n : ℝ))))
      atTop (nhds 0) := h1.comp h2
  have h4 : Tendsto (fun n : ℕ => (C / (r * Real.log a) ^ m) *
      (((r * Real.log a) * (n : ℝ)) ^ m * Real.exp (-((r * Real.log a) * (n : ℝ)))))
      atTop (nhds 0) := by
    simpa only [mul_zero] using h3.const_mul (C / (r * Real.log a) ^ m)
  filter_upwards [(tendsto_order.mp h4).2 ε hε] with n hn
  have hEq : (C / (r * Real.log a) ^ m) *
      (((r * Real.log a) * (n : ℝ)) ^ m * Real.exp (-((r * Real.log a) * (n : ℝ)))) =
      C * ((n : ℝ) ^ m / a ^ (r * (n : ℝ))) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < a), Real.exp_neg, mul_pow]
    have hbm : (r * Real.log a) ^ m ≠ 0 := (pow_pos hb m).ne'
    have hexp : Real.exp (Real.log a * (r * (n : ℝ))) = Real.exp ((r * Real.log a) * (n : ℝ)) := by
      congr 1; ring
    rw [hexp, div_eq_mul_inv]
    field_simp [hbm]
    rw [mul_pow]; ring
  linarith

/-- Elementary `κ → 0⁺` decay of `C * κ⁻⁴ * (3^11 / 4^⌊r / κ⌋)`. -/
theorem exists_kappa_inv_pow_mul_four_pow_le {C r ε : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      C / κ ^ 4 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ)) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => x ^ 4 * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  have h2 : Tendsto (fun x : ℝ => (C * 4 * (3 : ℝ) ^ 11 / r ^ 4) * (x ^ 4 * Real.exp (-x)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using h1.const_mul (C * 4 * (3 : ℝ) ^ 11 / r ^ 4)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h2).2 ε hε)
  let M' : ℝ := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨r / M', div_pos hr hM'pos, fun κ hκ0 hκle => ?_⟩
  have hgeM : M ≤ r / κ := by
    have h1' : M' ≤ r / κ := (le_div_iff₀ hκ0).mpr (by
      have := (le_div_iff₀ hM'pos).mp hκle; linarith)
    exact (le_max_left M 1).trans h1'
  have hboundM := hM (r / κ) hgeM
  -- Show `1 / 4^⌊r/κ⌋ ≤ 4 * exp(-(r/κ))` via `exp 1 ≤ 3 < 4`.
  have hfour_inv : ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹ ≤ 4 * Real.exp (-(r / κ)) := by
    have hlt : r / κ - 1 < (Nat.floor (r / κ) : ℝ) := by
      have := Nat.lt_floor_add_one (r / κ); linarith
    have hexp_le : Real.exp (r / κ) ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) := by
      calc
        Real.exp (r / κ) = Real.exp 1 * Real.exp (r / κ - 1) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ 4 * Real.exp ((Nat.floor (r / κ) : ℕ) : ℝ) :=
            mul_le_mul (by linarith [Real.exp_one_lt_three])
              (Real.exp_le_exp.mpr hlt.le) (Real.exp_pos _).le (by norm_num)
        _ = 4 * (Real.exp 1) ^ Nat.floor (r / κ) := by
            rw [← Real.exp_nat_mul, mul_one]
        _ ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) _) (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith
  have hEq : (C * 4 * (3 : ℝ) ^ 11 / r ^ 4) * ((r / κ) ^ 4 * Real.exp (-(r / κ))) =
      C / κ ^ 4 * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) := by
    rw [div_pow]; field_simp [hr.ne', hκ0.ne']
  calc
    C / κ ^ 4 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ))
      = C / κ ^ 4 * ((3 : ℝ) ^ 11 * ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹) := by ring
    _ ≤ C / κ ^ 4 * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfour_inv (by positivity)) (by positivity)
    _ = (C * 4 * (3 : ℝ) ^ 11 / r ^ 4) * ((r / κ) ^ 4 * Real.exp (-(r / κ))) := hEq.symm
    _ ≤ ε := hboundM.le

set_option maxHeartbeats 800000 in
/-- **Master Unconditional Unsigned Vanishing Theorem**:
For EVERY finite field `F` with `3 ≤ |F|`, ANY unsigned mark `unsignedMarkType n c φ` with
`0 ≤ c < 1 / 2` and globally bounded `|φ t| ≤ M_φ`, and ANY family of degree-type functionals
`g : ℕ → Multiset ℕ → ℝ` with `|g n m| ≤ C₁ + C₂ * 2^{m.card}` (for `0 < n`), the concrete
directed rough-pair discrepancy `directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n)`
vanishes uniformly (`VanishesUniformly`). -/
theorem vanishesUniformly_unsignedMark_of_bounded (hq : 3 ≤ Fintype.card F)
    {c M_φ C₁ C₂ : ℝ} (hc0 : 0 ≤ c) (hc_half : c < 1 / 2)
    (hMφ : 0 ≤ M_φ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (φ : ℝ → ℝ) (hφ : ∀ t, |φ t| ≤ M_φ)
    (g : ℕ → Multiset ℕ → ℝ)
    (hg : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |g n m| ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_gt1 : 1 < Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 < q := by norm_num; linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hS1pos : 0 < singularSeries F 1 := singularSeries_pos F (by omega) one_ne_zero
  intro ε hε
  let γ : ℝ := 1 / 2 - c
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  let C_lead : ℝ := 42 * Real.exp (2 * q) * M_φ * (C₁ + 3 * C₂)
  obtain ⟨κ_lead, hκ_lead_pos, hκ_lead⟩ :=
    exists_kappa_inv_pow_mul_four_pow_le (show 0 ≤ C_lead by positivity)
      (show 0 < γ / 16 by positivity) (show 0 < ε / 2 by linarith)
  let κ₀ : ℝ := min (min (1 / 2) (γ / 144)) κ_lead
  have hκ₀ : 0 < κ₀ := lt_min (lt_min (by norm_num) (by positivity)) hκ_lead_pos
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ1 : κ < 1 := by linarith
  have hκ_γ : κ ≤ γ / 144 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_ld : κ ≤ κ_lead := hκle.trans (min_le_right _ _)
  set K : ℕ := Nat.floor (γ / (16 * κ))
  set R : ℕ := Nat.floor (1 / κ)
  have hK8 : 8 ≤ K := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have h4K6_le : ((4 * K + 6 : ℕ) : ℝ) * κ ≤ (7 / 24 : ℝ) * γ := by
    have hKle : (K : ℝ) ≤ γ / (16 * κ) := Nat.floor_le (by positivity)
    have h1 : (4 * (K : ℝ)) * κ ≤ γ / 4 := by
      have := mul_le_mul_of_nonneg_right hKle (show 0 ≤ 4 * κ by positivity)
      calc
        4 * (K : ℝ) * κ = (K : ℝ) * (4 * κ) := by ring
        _ ≤ (γ / (16 * κ)) * (4 * κ) := this
        _ = γ / 4 := by field_simp [hκ0.ne']; ring
    push_cast
    nlinarith
  -- Bound the leading Fundamental-Lemma term by `ε / 2` (summed over `g⁺` and `g⁻`).
  have hlead_bd : 2 * ((21 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((C₁ + 3 * C₂) / κ ^ 2) *
      ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) ≤ ε / 2 := by
    have hKeq : K = Nat.floor ((γ / 16) / κ) := by
      dsimp only [K]; congr 1; ring
    rw [hKeq]
    have h := hκ_lead κ hκ0 hκ_ld
    calc
      2 * ((21 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((C₁ + 3 * C₂) / κ ^ 2) *
          ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor ((γ / 16) / κ)))
        = C_lead / κ ^ 4 * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor ((γ / 16) / κ)) := by
            dsimp only [C_lead]; ring
      _ ≤ ε / 2 := h
  -- Prepare the `n → ∞` decay thresholds at fixed `κ`.
  let M_g : ℝ := C₁ + C₂ * (2 : ℝ) ^ R
  have hMg0 : 0 ≤ M_g := by positivity
  let M_mod_bd : ℝ := (C₁ + 3 * C₂) / κ ^ 2
  have hMmod0 : 0 ≤ M_mod_bd := by positivity
  -- Thresholds for `hδ1`, `hS_small`, `hR_small`, and each of the 3 vanishing error buckets.
  have hev_n1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hev_δ1 : ∀ᶠ n : ℕ in atTop,
      (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hd := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ q + 2 by positivity)
      zero_lt_one 2
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt.le)
    have hn2 : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      nlinarith
    calc
      (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)
        ≤ (q + 2) * (n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ)) :=
          div_le_div₀ (by positivity) hn2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow
      _ = (q + 2) * ((n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ))) := by ring
      _ ≤ 1 := hdn
  have hev_S_small : ∀ᶠ n : ℕ in atTop,
      (16 + 2 / κ) / q ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (show 0 ≤ 16 + 2 / κ by positivity) zero_lt_one 0
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    calc
      (16 + 2 / κ) / q ^ (roughCutoff κ n + 1)
        ≤ (16 + 2 / κ) / q ^ (κ * (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hqpos _) hpow
      _ = (16 + 2 / κ) * ((n : ℝ) ^ 0 / q ^ (κ * (n : ℝ))) := by simp [div_eq_mul_inv]
      _ ≤ 1 := hdn
  have hev_R_small : ∀ᶠ n : ℕ in atTop,
      (R : ℝ) / q ^ (roughCutoff κ n + 1) ≤ 1 / 2 := by
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (Nat.cast_nonneg R) (by norm_num : (0 : ℝ) < 1 / 2) 0
    filter_upwards [hev_n1, hd] with n hn hdn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    calc
      (R : ℝ) / q ^ (roughCutoff κ n + 1)
        ≤ (R : ℝ) / q ^ (κ * (n : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg R) (Real.rpow_pos_of_pos hqpos _) hpow
      _ = (R : ℝ) * ((n : ℝ) ^ 0 / q ^ (κ * (n : ℝ))) := by simp [div_eq_mul_inv]
      _ ≤ 1 / 2 := hdn
  -- Vanishing bucket (2): `δ₀` error ≤ `ε / 12` (each of `g⁺, g⁻`, so `2 * (ε/12) = ε/6`).
  have hev_err2 : ∀ᶠ n : ℕ in atTop,
      M_φ * M_mod_bd *
        ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
          ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)))) ≤ ε / 12 := by
    let C_b2 : ℝ := M_φ * M_mod_bd * (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (R : ℝ) * (q + 2)
    have hd := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ C_b2 by positivity)
      (show 0 < ε / 12 by linarith) 5
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hy_le : (roughCutoff κ n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (roughCutoff κ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (roughCutoff_lt hn).le
      linarith
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt.le)
    have h1 : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2 ≤
        (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3 := by
      have hsq : ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      have hA : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) ≤
          (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 := by
        have hnum : 108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 108 * 4 * (n : ℝ) ^ 3 := by nlinarith
        calc
          _ ≤ (108 * 4 * (n : ℝ) ^ 3) / (κ * singularSeries F 1) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 := by ring
      have hB : 3 / κ ^ 2 ≤ (3 / κ ^ 2) * (n : ℝ) ^ 3 := by
        have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
        nlinarith [show 0 ≤ 3 / κ ^ 2 by positivity]
      calc
        108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2
          ≤ (108 * 4 / (κ * singularSeries F 1)) * (n : ℝ) ^ 3 + (3 / κ ^ 2) * (n : ℝ) ^ 3 := add_le_add hA hB
        _ = (108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3 := by ring
    have h2 : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc
      M_φ * M_mod_bd *
          ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
            ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1))))
        ≤ M_φ * M_mod_bd *
            (((108 * 4 / (κ * singularSeries F 1) + 3 / κ ^ 2) * (n : ℝ) ^ 3) *
              ((R : ℝ) * (((q + 2) * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (κ * (n : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 (mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) h2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow)
            (Nat.cast_nonneg R)) (by positivity) (by positivity)) (by positivity)
      _ = C_b2 * ((n : ℝ) ^ 5 / (Real.sqrt q) ^ (κ * (n : ℝ))) := by dsimp only [C_b2]; ring
      _ ≤ ε / 12 := hdn
  -- Vanishing bucket (3): `q^{-(y+1)}` error ≤ `ε / 12`.
  have hev_err3 : ∀ᶠ n : ℕ in atTop,
      M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
      M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
      M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
        q ^ (roughCutoff κ n + 1)) ≤ ε / 12 := by
    let C_b3 : ℝ :=
      M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1 +
      M_φ * M_mod_bd * (2 : ℝ) ^ R +
      M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (show 0 ≤ C_b3 by positivity) (show 0 < ε / 12 by linarith) 3
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have hnum_le :
        (M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1) * (n : ℝ) ^ 3 +
        (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 +
        (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1 ≤
        C_b3 * (n : ℝ) ^ 3 := by
      have ha : (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 ≤
          (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hb : (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1 ≤
          (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      dsimp only [C_b3]; linarith
    calc
      M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1))
        = ((M_φ * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1) * (n : ℝ) ^ 3 +
            (M_φ * M_mod_bd * (2 : ℝ) ^ R) * (n : ℝ) ^ 2 +
            (M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ))) * 1) /
          q ^ (roughCutoff κ n + 1) := by ring
      _ ≤ (C_b3 * (n : ℝ) ^ 3) / q ^ (κ * (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos hqpos _) hpow
      _ = C_b3 * ((n : ℝ) ^ 3 / q ^ (κ * (n : ℝ))) := by ring
      _ ≤ ε / 12 := hdn
  -- Vanishing bucket (4): Hayes Weil-RH character-sum error ≤ `ε / 12`.
  have hev_err4 : ∀ᶠ n : ℕ in atTop,
      (8 * M_φ * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
          q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n) ≤
        ε / 12 := by
    let C_b4 : ℝ := (8 * M_φ * M_g / singularSeries F 1) * (2 : ℝ) ^ R * (1 + q) ^ R
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith)
      (show 0 < (17 / 24 : ℝ) * γ by positivity) (show 0 ≤ C_b4 by positivity)
      (show 0 < ε / 12 by linarith) (2 * R + 2)
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hD0_le : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hy_le : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
    have hDmax_le : (((4 * K + 6) * roughCutoff κ n : ℕ) : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
      push_cast
      calc
        ((4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ))
          ≤ (4 * (K : ℝ) + 6) * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = ((4 * K + 6 : ℕ) : ℝ) * κ * (n : ℝ) := by push_cast; ring
        _ ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := mul_le_mul_of_nonneg_right h4K6_le (Nat.cast_nonneg n)
    have hq_ratio :
        q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n ≤
        (q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ)))⁻¹ := by
      have hsq_rpow : (Real.sqrt q) ^ n = q ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
      rw [hsq_rpow, ← Real.rpow_natCast q (Nat.floor (c * (n : ℝ))),
        ← Real.rpow_natCast q ((4 * K + 6) * roughCutoff κ n), ← Real.rpow_natCast q n,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_sub hqpos, ← Real.rpow_neg hqpos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      dsimp only [γ] at hDmax_le ⊢
      linarith
    have hpoly_le : (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R ≤
        (2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2) := by
      have h1 : (n + 1 : ℝ) ^ R ≤ (2 * (n : ℝ)) ^ R := pow_le_pow_left₀ (by positivity) (by linarith) R
      have h2 : ((n : ℝ) + q) ^ R ≤ ((1 + q) * (n : ℝ)) ^ R :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) R
      calc
        (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R
          ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ)) ^ R * ((1 + q) * (n : ℝ)) ^ R :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ R * (1 + q) ^ R * ((n : ℝ) ^ 2 * (n : ℝ) ^ R * (n : ℝ) ^ R) := by
            rw [mul_pow, mul_pow]; ring
        _ = (2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2) := by
            congr 1; rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      (8 * M_φ * M_g / singularSeries F 1) *
          ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
            q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n)
        = (8 * M_φ * M_g / singularSeries F 1) *
            (((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R) *
              (q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n)) := by ring
      _ ≤ (8 * M_φ * M_g / singularSeries F 1) *
            (((2 : ℝ) ^ R * (1 + q) ^ R * (n : ℝ) ^ (2 * R + 2)) *
              (q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ)))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpoly_le hq_ratio (by positivity) (by positivity)) (by positivity)
      _ = C_b4 * ((n : ℝ) ^ (2 * R + 2) / q ^ (((17 / 24 : ℝ) * γ) * (n : ℝ))) := by
          dsimp only [C_b4]; rw [div_eq_mul_inv]; ring
      _ ≤ ε / 12 := hdn
  -- Combine all eventually-holds conditions and split `g n = g⁺ - g⁻`!
  filter_upwards [hev_n1, hev_δ1, hev_S_small, hev_R_small, hev_err2, hev_err3, hev_err4] with
    n hn hδ1 hS_small hR_small herr2 herr3 herr4 slope h hh
  have hn_pos : 0 < n := by omega
  have hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n := by
    have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn_pos
    have hD0_le : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hy_le : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
    have hR : ((Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h1 : (4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
        calc
          (4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ)
            ≤ (4 * (K : ℝ) + 6) * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_left hy_le (by positivity)
          _ = ((4 * K + 6 : ℕ) : ℝ) * κ * (n : ℝ) := by push_cast; ring
          _ ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := mul_le_mul_of_nonneg_right h4K6_le (Nat.cast_nonneg n)
      dsimp only [γ] at h1
      nlinarith
    exact_mod_cast hR
  -- Split `g n = gPos - gNeg` on `m.sum = n ∧ ∀ d ∈ m, 0 < d` with `0 ≤ gPos, gNeg ≤ C₁ + C₂ * 2^{m.card}`.
  let gPos (m : Multiset ℕ) : ℝ := if m.sum = n ∧ ∀ d ∈ m, 0 < d then max (g n m) 0 else 0
  let gNeg (m : Multiset ℕ) : ℝ := if m.sum = n ∧ ∀ d ∈ m, 0 < d then max (-g n m) 0 else 0
  have hsplit_g : ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) → g n m = gPos m + (-1) * gNeg m :=
    fun m hsum hpos => by
    dsimp only [gPos, gNeg]
    rw [ite_eq_left ⟨hsum, hpos⟩, ite_eq_left ⟨hsum, hpos⟩]
    rcases le_total 0 (g n m) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  have hdisc_split :
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n) =
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gPos -
      directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gNeg := by
    have hcongr : directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (g n) =
        directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) (fun m => gPos m + (-1) * gNeg m) :=
      directedRoughDiscrepancy_congr_right F fun _ m hsum hgt =>
        hsplit_g m hsum fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)
    rw [hcongr, directedRoughDiscrepancy_add_right, directedRoughDiscrepancy_const_mul_right]
    ring
  -- Helper: bound `|directedRoughDiscrepancy ... (unsignedMarkType n c φ) hfun| ≤ ε / 2` for `hfun ∈ {gPos, gNeg}`.
  have hhalf_bd : ∀ hfun : Multiset ℕ → ℝ,
      (∀ m, 0 ≤ hfun m) → (∀ m, hfun m ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) →
      |directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) hfun| ≤ ε / 2 := by
    intro hfun hf0 hf_ub
    have hfB : ∀ m ∈ roughPartitions n (roughCutoff κ n), hfun m.parts ≤ M_g := fun m hm => by
      have hcard_m : m.parts.card ≤ R := by
        have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn_pos
        have hmul : m.parts.card * (roughCutoff κ n + 1) ≤ n := by
          have h1 : m.parts.card * (roughCutoff κ n + 1) = (m.parts.map fun _ => roughCutoff κ n + 1).sum := by simp
          have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, roughCutoff κ n + 1 ≤ d) →
              (s.map fun _ => roughCutoff κ n + 1).sum ≤ s.sum := by
            intro s
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              intro h'
              rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
              exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
                (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
          exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
        have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
        have hmulR : (m.parts.card : ℝ) * ((roughCutoff κ n : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
          rw [le_div_iff₀ hκ0]
          have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
          nlinarith
        exact (Nat.le_floor_iff (by positivity)).mpr hc
      refine (hf_ub m.parts).trans ?_
      dsimp only [M_g]
      have hpow : (2 : ℝ) ^ m.parts.card ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hcard_m
      linarith [mul_le_mul_of_nonneg_left hpow hC₂]
    have hmod_le : modelMeasure κ n hfun ≤ M_mod_bd := by
      have h1 : modelMeasure κ n hfun ≤ C₁ * modelMeasure κ n (fun _ => 1) +
          C₂ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) := by
        unfold modelMeasure
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have hlw : 0 ≤ lambdaWeight n m :=
          mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)
        have h2 := mul_le_mul_of_nonneg_left (hf_ub m.parts) hlw
        linarith
      have hm1 := modelMeasure_one_le hκ0 hκ1 hn_pos
      have hm2 := modelMeasure_two_pow_le hκ0 hκ1 hn_pos
      have hκ_inv : 1 / κ ≤ 1 / κ ^ 2 := by
        rw [div_le_div_iff₀ hκ0 (pow_pos hκ0 2)]; nlinarith
      have h2κ : 2 / κ + 1 / κ ^ 2 ≤ 3 / κ ^ 2 := by
        have hA : 2 / κ = 2 * (1 / κ) := by ring
        have hB : 3 / κ ^ 2 = 2 * (1 / κ ^ 2) + 1 / κ ^ 2 := by ring
        linarith
      have hC1_bd : C₁ * modelMeasure κ n (fun _ => 1) ≤ C₁ * (1 / κ ^ 2) :=
        mul_le_mul_of_nonneg_left (hm1.trans hκ_inv) hC₁
      have hC2_bd : C₂ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) ≤ C₂ * (3 / κ ^ 2) :=
        mul_le_mul_of_nonneg_left (hm2.trans h2κ) hC₂
      have hEq : C₁ * (1 / κ ^ 2) + C₂ * (3 / κ ^ 2) = (C₁ + 3 * C₂) / κ ^ 2 := by ring
      dsimp only [M_mod_bd]; linarith
    have hmain := abs_directedRoughDiscrepancy_unsignedMark_nonneg_le hq hκ0 hκ1 hn_pos hK8 hh
      hc0 (by linarith) hMφ hφ hf0 hMg0 hfB hdeg_room hδ1 hS_small hR_small
    -- Replace `modelMeasure κ n hfun` by `M_mod_bd` in each nonnegative coefficient!
    have hB1 : (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * modelMeasure κ n hfun * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ≤
        ε / 4 := by
      have h1 : (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * modelMeasure κ n hfun * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ≤
          (21 * Real.exp (2 * q) / κ ^ 2) * M_φ * M_mod_bd * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le (by positivity)) (by positivity)
      linarith
    have hB2 : M_φ * modelMeasure κ n hfun *
        ((108 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / (κ * singularSeries F 1) + 3 / κ ^ 2) *
          ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)))) ≤ ε / 12 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)).trans herr2
    have hB3 :
        M_φ * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_φ * modelMeasure κ n hfun * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_φ * modelMeasure κ n hfun * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) ≤ ε / 12 := by
      have ha : M_φ * modelMeasure κ n hfun * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) ≤
          M_φ * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)
      have hb : M_φ * modelMeasure κ n hfun * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) ≤
          M_φ * M_mod_bd * ((12 * Real.exp (2 * q) / κ ^ 2) * ((16 + 2 / κ) + (R : ℝ) + 1 / κ) /
          q ^ (roughCutoff κ n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_le hMφ) (by positivity)
      linarith
    linarith
  have hP := hhalf_bd gPos (fun m => by dsimp only [gPos]; split_ifs; exact le_max_right _ _; exact le_rfl)
    fun m => by
      dsimp only [gPos]; split_ifs with hsp
      · exact max_le ((le_abs_self _).trans (hg n hn_pos m hsp.1 hsp.2)) (by positivity)
      · positivity
  have hN := hhalf_bd gNeg (fun m => by dsimp only [gNeg]; split_ifs; exact le_max_right _ _; exact le_rfl)
    fun m => by
      dsimp only [gNeg]; split_ifs with hsp
      · exact max_le ((neg_le_abs _).trans (hg n hn_pos m hsp.1 hsp.2)) (by positivity)
      · positivity
  rw [hdisc_split]
  have htri := abs_sub (directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gPos)
    (directedRoughDiscrepancy F κ n slope h (unsignedMarkType n c φ) gNeg)
  linarith

/-- **UNCONDITIONAL 0-HYPOTHESIS DISCHARGE OF FIELD #8 (`ConcreteChar3AnalyticCore.unsigned_vanish`)**:
For EVERY finite field `F` with `3 ≤ |F|` (in particular every finite field of characteristic 3),
every unsigned tag `t ∈ {.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79}`, and
EVERY concrete tag `g : ConcreteChar3MarkTag` (all 14 tags, including `.primeIndicator`, `.signedZL`,
`.signedZH`, `.signedZL1a`, `.signedZL1b`, `.signedCutoff79`, `.signedTHigh`, `.minDeleted1a`,
`.minDeleted1b`, `.zeroSign`, and all unsigned tags), `tagDDir F κ n slope h t g` vanishes uniformly! -/
theorem concrete_unsigned_vanish_unconditional (hq : 3 ≤ Fintype.card F) :
    ∀ t ∈ ({.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79} :
        Finset ConcreteChar3MarkTag),
      ∀ g : ConcreteChar3MarkTag,
        VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h t g) := by
  intro t ht g
  have hgB : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |tagWeight n g m| ≤ (12 : ℝ) + 2 * (2 : ℝ) ^ m.card := fun n hn m hsum hpos =>
    abs_tagWeight_le_two_pow hn g hsum hpos
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · -- `.unsignedU0`: `c = 9/20`, clamped `φ t = if 0 ≤ t ∧ t ≤ 9/20 then 1 - t else 0`.
    let φU0 : ℝ → ℝ := fun t => if 0 ≤ t ∧ t ≤ (9 / 20 : ℝ) then 1 - t else 0
    have hφU0 : ∀ x, |φU0 x| ≤ 1 := fun x => by
      dsimp only [φU0]; split_ifs with h
      · rw [abs_le]; constructor <;> linarith [h.1, h.2]
      · simp
    have hbase := vanishesUniformly_unsignedMark_of_bounded (F := F) hq (c := 9 / 20)
      (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num) φU0 hφU0
      (fun n => tagWeight n g) hgB
    refine vanishes_congr' (fun κ n slope h => ?_) hbase
    refine directedRoughDiscrepancy_congr_left F fun hn m _ hgt => ?_
    change char3U0Type n m = unsignedMarkType n (9 / 20) φU0 m
    rw [char3U0Type_eq_unsignedMarkType]
    unfold unsignedMarkType
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hle : mass (partWeight n m) s ≤ (9 / 20 : ℝ)
    · have h0 : 0 ≤ mass (partWeight n m) s :=
        Finset.sum_nonneg fun x _ => (partWeight_pos hn (fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)) x).le
      rw [ite_eq_left hle, ite_eq_left hle]
      dsimp only [φU0]; rw [ite_eq_left ⟨h0, hle⟩]
    · rw [ite_eq_right hle, ite_eq_right hle]
  · -- `.unsignedTLow`: `c = 9/20`, `φ = 1`.
    have hbase := vanishesUniformly_unsignedMark_of_bounded (F := F) hq (c := 9 / 20)
      (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num) (fun _ => 1)
      (fun _ => by norm_num) (fun n => tagWeight n g) hgB
    refine vanishes_congr' (fun κ n slope h => ?_) hbase
    change directedRoughDiscrepancy F κ n slope h (char3TLowType n) (tagWeight n g) = _
    exact directedRoughDiscrepancy_congr_left F fun _ m _ _ => char3TLowType_eq_unsignedMarkType n m
  · -- `.unsignedConstOne`: `c = 0`, `φ = 1`.
    have hbase := vanishesUniformly_unsignedMark_of_bounded (F := F) hq (c := 0)
      le_rfl (by norm_num) zero_le_one (by norm_num) (by norm_num) (fun _ => 1)
      (fun _ => by norm_num) (fun n => tagWeight n g) hgB
    refine vanishes_congr' (fun κ n slope h => ?_) hbase
    refine directedRoughDiscrepancy_congr_left F fun hn m _ hgt => ?_
    exact constOneType_eq_unsignedMarkType hn fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd)
  · -- `.unsignedCutoff79`: `c = 79/200`, `φ t = if 0 < t then 1 else 0`.
    have hbase := vanishesUniformly_unsignedMark_of_bounded (F := F) hq (c := 79 / 200)
      (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num)
      (fun t => if 0 < t then 1 else 0)
      (fun t => by split_ifs <;> norm_num) (fun n => tagWeight n g) hgB
    refine vanishes_congr' (fun κ n slope h => ?_) hbase
    change directedRoughDiscrepancy F κ n slope h (cutoffSignedType n (79 / 200)) (tagWeight n g) = _
    exact directedRoughDiscrepancy_congr_left F fun _ m _ _ => cutoffSignedType_eq_unsignedMarkType n (79 / 200) m

/-! ### Exact Finite-Partition Obstructions to `ConcretePeelingCert` -/

/-- **Formal Obstruction to `ConcretePeelingCert` (Subrange 1b, `d₂ = 41/162`)**:
Explicit 3-point witness `w₁ = (20/100, 29/100, 51/100)`, `w₂ = (20/100, 31/100, 49/100)`,
`w₃ = (20/100, 33/100, 47/100)` on `Fin 3` (all positive, sum `1`, all having a part `20/100 < 41/162`)
such that the linear combination `v = (1, -2, 1)` annihilates `constOne`, `char3U0`, `char3TLow`,
`cutoffSigned (79/200)`, AND every `ZRaw J f` with `J ⊆ [0, 41/162]`, while taking the nonzero
value `-2` on the `minDeleted1b` residual! Hence `minDeleted1b` does NOT lie in the linear span
of unsigned marks plus `[0, d₂]`-supported `ZRaw` marks. -/
theorem minDeleted1b_not_in_peeling_span :
    let w₁ : Fin 3 → ℝ := ![20 / 100, 29 / 100, 51 / 100]
    let w₂ : Fin 3 → ℝ := ![20 / 100, 31 / 100, 49 / 100]
    let w₃ : Fin 3 → ℝ := ![20 / 100, 33 / 100, 47 / 100]
    let min1b (w : Fin 3 → ℝ) : ℝ :=
      if ∃ i, w i < (41 / 162 : ℝ) then
        3 * OddTwin.Mark.p1 (Fin 3) - (OddTwin.Mark.T w + 1 - OddTwin.Mark.totalSign (Fin 3))
      else 0
    (∀ w ∈ ({w₁, w₂, w₃} : Finset (Fin 3 → ℝ)), (∀ i, 0 < w i) ∧ (∑ i, w i = 1)) ∧
    -- `v = (1, -2, 1)` annihilates all 4 unsigned marks:
    (1 - 2 * 1 + 1 : ℝ) = 0 ∧
    (Char3ClosureAssembly.char3U0 w₁ - 2 * Char3ClosureAssembly.char3U0 w₂ + Char3ClosureAssembly.char3U0 w₃ = 0) ∧
    (Char3ClosureAssembly.char3TLow w₁ - 2 * Char3ClosureAssembly.char3TLow w₂ + Char3ClosureAssembly.char3TLow w₃ = 0) ∧
    (OddTwin.Mark.cutoffSigned w₁ (79 / 200) - 2 * OddTwin.Mark.cutoffSigned w₂ (79 / 200) +
      OddTwin.Mark.cutoffSigned w₃ (79 / 200) = 0) ∧
    -- `v = (1, -2, 1)` annihilates EVERY `ZRaw J f` with `J ⊆ [0, 41/162]`:
    (∀ (J : Set ℝ) (f : ℝ → ℝ), (∀ t ∈ J, t ≤ (41 / 162 : ℝ)) →
      Char3ClosureAssembly.ZRaw w₁ J f - 2 * Char3ClosureAssembly.ZRaw w₂ J f +
        Char3ClosureAssembly.ZRaw w₃ J f = 0) ∧
    -- Yet `v = (1, -2, 1)` evaluates to `-2 ≠ 0` on `minDeleted1b`:
    (min1b w₁ - 2 * min1b w₂ + min1b w₃ = -2) := by
  intro w₁ w₂ w₃ min1b
  have hall : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hsum : ∀ w ∈ ({w₁, w₂, w₃} : Finset (Fin 3 → ℝ)), (∀ i, 0 < w i) ∧ (∑ i, w i = 1) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;>
      refine ⟨fun i => by fin_cases i <;> norm_num [w₁, w₂, w₃], by
        rw [Fin.sum_univ_three]; norm_num [w₁, w₂, w₃]⟩
  have hU0 : Char3ClosureAssembly.char3U0 w₁ - 2 * Char3ClosureAssembly.char3U0 w₂ +
      Char3ClosureAssembly.char3U0 w₃ = 0 := by
    unfold Char3ClosureAssembly.char3U0
    rw [hall]
    norm_num (config := { decide := true }) [w₁, w₂, w₃, mass, mobiusSign, Finset.sum_insert]
  have hTLow : Char3ClosureAssembly.char3TLow w₁ - 2 * Char3ClosureAssembly.char3TLow w₂ +
      Char3ClosureAssembly.char3TLow w₃ = 0 := by
    unfold Char3ClosureAssembly.char3TLow
    rw [hall]
    norm_num (config := { decide := true }) [w₁, w₂, w₃, mass, mobiusSign, Finset.sum_insert]
  have hCut : OddTwin.Mark.cutoffSigned w₁ (79 / 200) - 2 * OddTwin.Mark.cutoffSigned w₂ (79 / 200) +
      OddTwin.Mark.cutoffSigned w₃ (79 / 200) = 0 := by
    unfold OddTwin.Mark.cutoffSigned
    rw [hall]
    norm_num (config := { decide := true }) [w₁, w₂, w₃, mass, mobiusSign, Finset.sum_insert]
  have hZRaw : ∀ (J : Set ℝ) (f : ℝ → ℝ), (∀ t ∈ J, t ≤ (41 / 162 : ℝ)) →
      Char3ClosureAssembly.ZRaw w₁ J f - 2 * Char3ClosureAssembly.ZRaw w₂ J f +
        Char3ClosureAssembly.ZRaw w₃ J f = 0 := by
    intro J f hJ
    have hZ_eq : ∀ w : Fin 3 → ℝ, w 0 = 20 / 100 → (41 / 162 : ℝ) < w 1 → (41 / 162 : ℝ) < w 2 →
        Char3ClosureAssembly.ZRaw w J f =
          (if (0 : ℝ) ∈ J then (-1 : ℝ) * f 0 else 0) +
          (if (20 / 100 : ℝ) ∈ J then (1 : ℝ) * f (20 / 100) else 0) := by
      intro w h0 h1 h2
      unfold Char3ClosureAssembly.ZRaw
      rw [hall]
      have hnot : ∀ t : ℝ, (41 / 162 : ℝ) < t → t ∉ J := fun t ht hmem => not_le_of_gt ht (hJ t hmem)
      have hm1 : mass w ({1} : Finset (Fin 3)) ∉ J := hnot _ (by simp [mass]; exact h1)
      have hm2 : mass w ({2} : Finset (Fin 3)) ∉ J := hnot _ (by simp [mass]; exact h2)
      have hm01 : mass w ({0, 1} : Finset (Fin 3)) ∉ J := hnot _ (by
        simp [mass, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; linarith)
      have hm02 : mass w ({0, 2} : Finset (Fin 3)) ∉ J := hnot _ (by
        simp [mass, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]; linarith)
      have hm12 : mass w ({1, 2} : Finset (Fin 3)) ∉ J := hnot _ (by
        simp [mass, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; linarith)
      have hm012 : mass w ({0, 1, 2} : Finset (Fin 3)) ∉ J := hnot _ (by
        simp [mass, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
          Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; linarith)
      have hc0 : mobiusSign (∅ : Finset (Fin 3))ᶜ = -1 := by
        unfold mobiusSign; norm_num
      have hc1 : mobiusSign ({0} : Finset (Fin 3))ᶜ = 1 := by
        unfold mobiusSign
        have : ({0} : Finset (Fin 3))ᶜ.card = 2 := by decide
        rw [this]; norm_num
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [hm1, hm2, hm01, hm02, hm12, hm012, ite_false, add_zero]
      have hm0 : mass w (∅ : Finset (Fin 3)) = 0 := by simp [mass]
      have hms0 : mass w ({0} : Finset (Fin 3)) = 20 / 100 := by simp [mass, h0]
      rw [hm0, hms0, hc0, hc1]
      simp only [mul_comm]
    rw [hZ_eq w₁ (by norm_num [w₁]) (by norm_num [w₁]) (by norm_num [w₁]),
      hZ_eq w₂ (by norm_num [w₂]) (by norm_num [w₂]) (by norm_num [w₂]),
      hZ_eq w₃ (by norm_num [w₃]) (by norm_num [w₃]) (by norm_num [w₃])]
    ring
  have hmin : min1b w₁ - 2 * min1b w₂ + min1b w₃ = -2 := by
    have hT1 : OddTwin.Mark.T w₁ = 0 := by
      unfold OddTwin.Mark.T; rw [hall]
      norm_num (config := { decide := true }) [w₁, mass, mobiusSign, OddTwin.Mark.lowerWeight,
        OddTwin.Mark.tieWeight, Finset.sum_insert]
    have hT2 : OddTwin.Mark.T w₂ = -2 := by
      unfold OddTwin.Mark.T; rw [hall]
      norm_num (config := { decide := true }) [w₂, mass, mobiusSign, OddTwin.Mark.lowerWeight,
        OddTwin.Mark.tieWeight, Finset.sum_insert]
    have hT3 : OddTwin.Mark.T w₃ = -2 := by
      unfold OddTwin.Mark.T; rw [hall]
      norm_num (config := { decide := true }) [w₃, mass, mobiusSign, OddTwin.Mark.lowerWeight,
        OddTwin.Mark.tieWeight, Finset.sum_insert]
    have hp1 : OddTwin.Mark.p1 (Fin 3) = 0 := by unfold OddTwin.Mark.p1; simp
    have hts : OddTwin.Mark.totalSign (Fin 3) = -1 := by
      unfold OddTwin.Mark.totalSign OddTwin.Mark.mobiusSign; norm_num
    have hex1 : ∃ i, w₁ i < (41 / 162 : ℝ) := ⟨0, by norm_num [w₁]⟩
    have hex2 : ∃ i, w₂ i < (41 / 162 : ℝ) := ⟨0, by norm_num [w₂]⟩
    have hex3 : ∃ i, w₃ i < (41 / 162 : ℝ) := ⟨0, by norm_num [w₃]⟩
    dsimp only [min1b]
    rw [ite_eq_left hex1, ite_eq_left hex2, ite_eq_left hex3, hT1, hT2, hT3, hp1, hts]
    norm_num
  exact ⟨hsum, by norm_num, hU0, hTLow, hCut, hZRaw, hmin⟩

/-- **Formal Obstruction to `ConcretePeelingCert` (Subrange 1a, `d₁ = 61/200`)**:
Explicit 4-point witness `w₁ = (290/1000, 310/1000, 400/1000)`, `w₂ = (290/1000, 350/1000, 360/1000)`
on `Fin 3` and `v₁ = (100/1000, 100/1000, 390/1000, 410/1000)`, `v₂ = (100/1000, 100/1000, 399/1000, 401/1000)`
on `Fin 4` (all positive, sum `1`, all having a part `< 61/200`) such that the linear combination
`(·(w₁) - ·(w₂)) + (·(v₁) - ·(v₂))` annihilates `constOne`, `char3U0`, `char3TLow`,
`cutoffSigned (79/200)`, AND every `ZRaw J f` with `J ⊆ [0, 61/200]`, while evaluating to `-2 ≠ 0`
on the `minDeleted1a` residual! -/
theorem minDeleted1a_not_in_peeling_span :
    let w₁ : Fin 3 → ℝ := ![290 / 1000, 310 / 1000, 400 / 1000]
    let w₂ : Fin 3 → ℝ := ![290 / 1000, 350 / 1000, 360 / 1000]
    let v₁ : Fin 4 → ℝ := ![100 / 1000, 100 / 1000, 390 / 1000, 410 / 1000]
    let v₂ : Fin 4 → ℝ := ![100 / 1000, 100 / 1000, 399 / 1000, 401 / 1000]
    let min1a {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) : ℝ :=
      if ∃ i, w i < (61 / 200 : ℝ) then
        6 * OddTwin.Mark.p1 ι -
          (1 - OddTwin.Mark.totalSign ι) * (3 + OddTwin.Mark.cutoffSigned w (79 / 200))
      else 0
    -- All four partitions are positive and sum to 1:
    ((∀ i, 0 < w₁ i) ∧ (∑ i, w₁ i = 1) ∧ (∀ i, 0 < w₂ i) ∧ (∑ i, w₂ i = 1) ∧
     (∀ i, 0 < v₁ i) ∧ (∑ i, v₁ i = 1) ∧ (∀ i, 0 < v₂ i) ∧ (∑ i, v₂ i = 1)) ∧
    -- `(w₁ - w₂) + (v₁ - v₂)` annihilates all 4 unsigned marks:
    ((1 - 1) + (1 - 1) : ℝ) = 0 ∧
    ((Char3ClosureAssembly.char3U0 w₁ - Char3ClosureAssembly.char3U0 w₂) +
      (Char3ClosureAssembly.char3U0 v₁ - Char3ClosureAssembly.char3U0 v₂) = 0) ∧
    ((Char3ClosureAssembly.char3TLow w₁ - Char3ClosureAssembly.char3TLow w₂) +
      (Char3ClosureAssembly.char3TLow v₁ - Char3ClosureAssembly.char3TLow v₂) = 0) ∧
    ((OddTwin.Mark.cutoffSigned w₁ (79 / 200) - OddTwin.Mark.cutoffSigned w₂ (79 / 200)) +
      (OddTwin.Mark.cutoffSigned v₁ (79 / 200) - OddTwin.Mark.cutoffSigned v₂ (79 / 200)) = 0) ∧
    -- `(w₁ - w₂) + (v₁ - v₂)` annihilates EVERY `ZRaw J f` with `J ⊆ [0, 61/200]`:
    (∀ (J : Set ℝ) (f : ℝ → ℝ), (∀ t ∈ J, t ≤ (61 / 200 : ℝ)) →
      (Char3ClosureAssembly.ZRaw w₁ J f - Char3ClosureAssembly.ZRaw w₂ J f) +
        (Char3ClosureAssembly.ZRaw v₁ J f - Char3ClosureAssembly.ZRaw v₂ J f) = 0) ∧
    -- Yet `(w₁ - w₂) + (v₁ - v₂)` evaluates to `-2 ≠ 0` on `minDeleted1a`:
    ((min1a w₁ - min1a w₂) + (min1a v₁ - min1a v₂) = -2) := by
  intro w₁ w₂ v₁ v₂ min1a
  have hall3 : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hall4 : (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
  have hpos : (∀ i, 0 < w₁ i) ∧ (∑ i, w₁ i = 1) ∧ (∀ i, 0 < w₂ i) ∧ (∑ i, w₂ i = 1) ∧
      (∀ i, 0 < v₁ i) ∧ (∑ i, v₁ i = 1) ∧ (∀ i, 0 < v₂ i) ∧ (∑ i, v₂ i = 1) := by
    refine ⟨fun i => by fin_cases i <;> norm_num [w₁], by rw [Fin.sum_univ_three]; norm_num [w₁],
      fun i => by fin_cases i <;> norm_num [w₂], by rw [Fin.sum_univ_three]; norm_num [w₂],
      fun i => by fin_cases i <;> norm_num [v₁], by rw [Fin.sum_univ_four]; norm_num [v₁],
      fun i => by fin_cases i <;> norm_num [v₂], by rw [Fin.sum_univ_four]; norm_num [v₂]⟩
  have hU0 : (Char3ClosureAssembly.char3U0 w₁ - Char3ClosureAssembly.char3U0 w₂) +
      (Char3ClosureAssembly.char3U0 v₁ - Char3ClosureAssembly.char3U0 v₂) = 0 := by
    have h1 : Char3ClosureAssembly.char3U0 w₁ = -1 := by
      unfold Char3ClosureAssembly.char3U0; rw [hall3]
      norm_num (config := { decide := true }) [w₁, mass, mobiusSign, Finset.sum_insert]
    have h2 : Char3ClosureAssembly.char3U0 w₂ = -1 := by
      unfold Char3ClosureAssembly.char3U0; rw [hall3]
      norm_num (config := { decide := true }) [w₂, mass, mobiusSign, Finset.sum_insert]
    have h3 : Char3ClosureAssembly.char3U0 v₁ = -12 / 10 := by
      unfold Char3ClosureAssembly.char3U0; rw [hall4]
      norm_num (config := { decide := true }) [v₁, mass, mobiusSign, Finset.sum_insert]
    have h4 : Char3ClosureAssembly.char3U0 v₂ = -12 / 10 := by
      unfold Char3ClosureAssembly.char3U0; rw [hall4]
      norm_num (config := { decide := true }) [v₂, mass, mobiusSign, Finset.sum_insert]
    linarith
  have hTLow : (Char3ClosureAssembly.char3TLow w₁ - Char3ClosureAssembly.char3TLow w₂) +
      (Char3ClosureAssembly.char3TLow v₁ - Char3ClosureAssembly.char3TLow v₂) = 0 := by
    have h1 : Char3ClosureAssembly.char3TLow w₁ = -2 := by
      unfold Char3ClosureAssembly.char3TLow; rw [hall3]
      norm_num (config := { decide := true }) [w₁, mass, mobiusSign, Finset.sum_insert]
    have h2 : Char3ClosureAssembly.char3TLow w₂ = -2 := by
      unfold Char3ClosureAssembly.char3TLow; rw [hall3]
      norm_num (config := { decide := true }) [w₂, mass, mobiusSign, Finset.sum_insert]
    have h3 : Char3ClosureAssembly.char3TLow v₁ = -2 := by
      unfold Char3ClosureAssembly.char3TLow; rw [hall4]
      norm_num (config := { decide := true }) [v₁, mass, mobiusSign, Finset.sum_insert]
    have h4 : Char3ClosureAssembly.char3TLow v₂ = -2 := by
      unfold Char3ClosureAssembly.char3TLow; rw [hall4]
      norm_num (config := { decide := true }) [v₂, mass, mobiusSign, Finset.sum_insert]
    linarith
  have hCut_w1 : OddTwin.Mark.cutoffSigned w₁ (79 / 200) = -2 := by
    unfold OddTwin.Mark.cutoffSigned; rw [hall3]
    norm_num (config := { decide := true }) [w₁, mass, mobiusSign, Finset.sum_insert]
  have hCut_w2 : OddTwin.Mark.cutoffSigned w₂ (79 / 200) = -3 := by
    unfold OddTwin.Mark.cutoffSigned; rw [hall3]
    norm_num (config := { decide := true }) [w₂, mass, mobiusSign, Finset.sum_insert]
  have hCut_v1 : OddTwin.Mark.cutoffSigned v₁ (79 / 200) = -2 := by
    unfold OddTwin.Mark.cutoffSigned; rw [hall4]
    norm_num (config := { decide := true }) [v₁, mass, mobiusSign, Finset.sum_insert]
  have hCut_v2 : OddTwin.Mark.cutoffSigned v₂ (79 / 200) = -1 := by
    unfold OddTwin.Mark.cutoffSigned; rw [hall4]
    norm_num (config := { decide := true }) [v₂, mass, mobiusSign, Finset.sum_insert]
  have hZRaw : ∀ (J : Set ℝ) (f : ℝ → ℝ), (∀ t ∈ J, t ≤ (61 / 200 : ℝ)) →
      (Char3ClosureAssembly.ZRaw w₁ J f - Char3ClosureAssembly.ZRaw w₂ J f) +
        (Char3ClosureAssembly.ZRaw v₁ J f - Char3ClosureAssembly.ZRaw v₂ J f) = 0 := by
    intro J f hJ
    have hZw : Char3ClosureAssembly.ZRaw w₁ J f = Char3ClosureAssembly.ZRaw w₂ J f := by
      unfold Char3ClosureAssembly.ZRaw
      refine Finset.sum_congr rfl fun s _ => ?_
      have hmem : s ∈ ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
        rw [← hall3]; exact Finset.mem_univ s
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [mass]
      · simp [mass, w₁, w₂]
      · have h1 : mass w₁ ({1} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num [mass, w₁] : (61 / 200 : ℝ) < mass w₁ {1}) (hJ _ hm)
        have h2 : mass w₂ ({1} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num [mass, w₂] : (61 / 200 : ℝ) < mass w₂ {1}) (hJ _ hm)
        simp [h1, h2]
      · have h1 : mass w₁ ({2} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num [mass, w₁] : (61 / 200 : ℝ) < mass w₁ {2}) (hJ _ hm)
        have h2 : mass w₂ ({2} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num [mass, w₂] : (61 / 200 : ℝ) < mass w₂ {2}) (hJ _ hm)
        simp [h1, h2]
      · have h1 : mass w₁ ({0, 1} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num (config := { decide := true }) [mass, w₁, Finset.sum_insert] :
            (61 / 200 : ℝ) < mass w₁ {0, 1}) (hJ _ hm)
        have h2 : mass w₂ ({0, 1} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num (config := { decide := true }) [mass, w₂, Finset.sum_insert] :
            (61 / 200 : ℝ) < mass w₂ {0, 1}) (hJ _ hm)
        simp [h1, h2]
      · have h1 : mass w₁ ({0, 2} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num (config := { decide := true }) [mass, w₁, Finset.sum_insert] :
            (61 / 200 : ℝ) < mass w₁ {0, 2}) (hJ _ hm)
        have h2 : mass w₂ ({0, 2} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num (config := { decide := true }) [mass, w₂, Finset.sum_insert] :
            (61 / 200 : ℝ) < mass w₂ {0, 2}) (hJ _ hm)
        simp [h1, h2]
      · have h1 : mass w₁ ({1, 2} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num (config := { decide := true }) [mass, w₁, Finset.sum_insert] :
            (61 / 200 : ℝ) < mass w₁ {1, 2}) (hJ _ hm)
        have h2 : mass w₂ ({1, 2} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num (config := { decide := true }) [mass, w₂, Finset.sum_insert] :
            (61 / 200 : ℝ) < mass w₂ {1, 2}) (hJ _ hm)
        simp [h1, h2]
      · have h1 : mass w₁ ({0, 1, 2} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num (config := { decide := true }) [mass, w₁, Finset.sum_insert] :
            (61 / 200 : ℝ) < mass w₁ {0, 1, 2}) (hJ _ hm)
        have h2 : mass w₂ ({0, 1, 2} : Finset (Fin 3)) ∉ J := fun hm =>
          not_le_of_gt (by norm_num (config := { decide := true }) [mass, w₂, Finset.sum_insert] :
            (61 / 200 : ℝ) < mass w₂ {0, 1, 2}) (hJ _ hm)
        simp [h1, h2]
    have hZv : Char3ClosureAssembly.ZRaw v₁ J f = Char3ClosureAssembly.ZRaw v₂ J f := by
      unfold Char3ClosureAssembly.ZRaw
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hsub : s ⊆ ({0, 1} : Finset (Fin 4))
      · have hmeq : mass v₁ s = mass v₂ s := by
          unfold mass
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := hsub hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
          rcases hi' with rfl | rfl <;> norm_num [v₁, v₂]
        rw [hmeq]
      · have hex : (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := by
          by_contra hnot
          push Not at hnot
          apply hsub
          intro i hi
          fin_cases i <;> simp_all
        have hgt1 : (61 / 200 : ℝ) < mass v₁ s := by
          rcases hex with h2 | h3
          · calc (61 / 200 : ℝ) < v₁ 2 := by norm_num [v₁]
              _ ≤ mass v₁ s := Finset.single_le_sum (fun i _ => (hpos.2.2.2.2.1 i).le) h2
          · calc (61 / 200 : ℝ) < v₁ 3 := by norm_num [v₁]
              _ ≤ mass v₁ s := Finset.single_le_sum (fun i _ => (hpos.2.2.2.2.1 i).le) h3
        have hgt2 : (61 / 200 : ℝ) < mass v₂ s := by
          rcases hex with h2 | h3
          · calc (61 / 200 : ℝ) < v₂ 2 := by norm_num [v₂]
              _ ≤ mass v₂ s := Finset.single_le_sum (fun i _ => (hpos.2.2.2.2.2.2.1 i).le) h2
          · calc (61 / 200 : ℝ) < v₂ 3 := by norm_num [v₂]
              _ ≤ mass v₂ s := Finset.single_le_sum (fun i _ => (hpos.2.2.2.2.2.2.1 i).le) h3
        have hn1 : mass v₁ s ∉ J := fun hm => not_le_of_gt hgt1 (hJ _ hm)
        have hn2 : mass v₂ s ∉ J := fun hm => not_le_of_gt hgt2 (hJ _ hm)
        simp [hn1, hn2]
    linarith
  have hmin : (min1a w₁ - min1a w₂) + (min1a v₁ - min1a v₂) = -2 := by
    have hp3 : OddTwin.Mark.p1 (Fin 3) = 0 := by unfold OddTwin.Mark.p1; simp
    have hp4 : OddTwin.Mark.p1 (Fin 4) = 0 := by unfold OddTwin.Mark.p1; simp
    have hs3 : OddTwin.Mark.totalSign (Fin 3) = -1 := by
      unfold OddTwin.Mark.totalSign OddTwin.Mark.mobiusSign; norm_num
    have hs4 : OddTwin.Mark.totalSign (Fin 4) = 1 := by
      unfold OddTwin.Mark.totalSign OddTwin.Mark.mobiusSign; norm_num
    have hex_w1 : ∃ i, w₁ i < (61 / 200 : ℝ) := ⟨0, by norm_num [w₁]⟩
    have hex_w2 : ∃ i, w₂ i < (61 / 200 : ℝ) := ⟨0, by norm_num [w₂]⟩
    have hex_v1 : ∃ i, v₁ i < (61 / 200 : ℝ) := ⟨0, by norm_num [v₁]⟩
    have hex_v2 : ∃ i, v₂ i < (61 / 200 : ℝ) := ⟨0, by norm_num [v₂]⟩
    dsimp only [min1a]
    rw [ite_eq_left hex_w1, ite_eq_left hex_w2, ite_eq_left hex_v1, ite_eq_left hex_v2,
      hp3, hp4, hs3, hs4, hCut_w1, hCut_w2, hCut_v1, hCut_v2]
    norm_num
  exact ⟨hpos, by norm_num, hU0, hTLow, by linarith, hZRaw, hmin⟩

/-! ### Unconditional Reduced Closure Bundle (Field #8 Discharged with 0 Hypotheses!) -/

/-- **Reduced Characteristic-3 Closure Core (`ConcreteChar3ReducedClosureCore F`)**:
Directly replaces `Char3ConcreteUnsigned.ConcreteChar3TwoEngineCore F` with Field #8
(`unsigned_vanish`) **COMPLETELY DISCHARGED UNCONDITIONALLY** (bypassing the unprovable
`HasConcreteUnsignedDivisorExpansion` and `ConcretePeelingCert` wrapper interfaces).
All Group-I fields (#1–#7), Field #8 (`unsigned_vanish`), Field #10 (`zero_sign`), and
Field #13 (`high_triangle`) are unconditionally proved; ONLY the three genuine signed/peeling
analytic engines remain:
- **#9 (Concrete Proposition 3.3)** on `ZRawType n I f ⊗ ZRawType n J g`
- **#12 (Concrete Proposition 2.6)** on `ZRawType n J g ⊗ ZRawType n I f`
- **#11 (Concrete Corollary 2.3(1) + Prop 3.3 minimal-prime deletion)** for `minDeleted1a` and `minDeleted1b`. -/
structure ConcreteChar3ReducedClosureCore (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  concrete_prop33_single_row :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g))
  concrete_prop26_reflection :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f))
  char3_min_prime_deletion :
    VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h .minDeleted1a .signedZL1a) ∧
    VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h .minDeleted1b .signedZL1b)

/-- Unconditional upgrade from `ConcreteChar3ReducedClosureCore F` to `ConcreteChar3AnalyticCore F`,
using `concrete_unsigned_vanish_unconditional` for Field #8! -/
theorem ConcreteChar3ReducedClosureCore.toConcreteChar3AnalyticCore
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3ReducedClosureCore F) : ConcreteChar3AnalyticCore F := by
  have hq3 : 3 ≤ Fintype.card F := char3_two_lt_card F
  refine ⟨concrete_unsigned_vanish_unconditional hq3, ?_, ?_, ?_, ?_, ?_⟩
  · -- Field #9
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      have h := H.concrete_prop33_single_row 0 (79 / 200) 0 (17 / 50) δ
        (Set.Ioc 0 (79 / 200)) (Set.Ioc 0 (17 / 50)) (fun _ => -1) id hδ
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun _ _ => by norm_num)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
      refine vanishes_congr' (fun κ n slope h => ?_) h
      change directedRoughDiscrepancy F κ n slope h (signedCutoffType n (79 / 200)) (char3ZL1aType n) = _
      rw [signedCutoffType_eq_ZRawType, char3ZL1aType_eq_ZRawType]
    · intro δ hδ hM
      exact H.concrete_prop33_single_row 0 (10 / 27) 0 (10 / 27) δ
        (Set.Ioc 0 (10 / 27)) (Set.Ioc 0 (10 / 27)) id id hδ
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
  · -- Field #10
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      exact concrete_zero_sign_vanish H.concrete_prop33_single_row hδ
        (Set.Ioc 0 (17 / 50)) id
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
    · intro δ hδ hM
      exact concrete_zero_sign_vanish H.concrete_prop33_single_row hδ
        (Set.Ioc (17 / 50) (10 / 27)) id
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
  · -- Field #11
    exact ⟨fun _ _ _ => H.char3_min_prime_deletion.1, fun _ _ _ => H.char3_min_prime_deletion.2⟩
  · -- Field #12
    intro δ hδ hM
    have h := H.concrete_prop26_reflection (17 / 50) (10 / 27) (1 / 2) (11 / 20) δ
      (Set.Ioc (17 / 50) (10 / 27)) (Set.Ico (1 / 2) (11 / 20)) id tieWeight hδ
      (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
      (fun t ht => by norm_num; exact ⟨ht.1, ht.2.le⟩)
      (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
      (fun t _ => by unfold tieWeight; split_ifs <;> norm_num) hM
    refine vanishes_congr' (fun κ n slope h => ?_) h
    change directedRoughDiscrepancy F κ n slope h (char3THighType n) (char3ZL1bType n) = _
    rw [char3THighType_eq_ZRawType, char3ZL1bType_eq_ZRawType]
  · -- Field #13
    intro _ _ _ _ _ _
    exact concrete_high_triangle_vanish H.concrete_prop33_single_row H.concrete_prop26_reflection

/-- **Global Closure `OddTwin.E F = 0` from `ConcreteChar3ReducedClosureCore F`**
(with Field #8 unconditionally closed in this module!). -/
theorem concrete_char3_E_eq_zero_of_reduced_core (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3ReducedClosureCore F) : OddTwin.E F = 0 :=
  concrete_char3_E_eq_zero F H.toConcreteChar3AnalyticCore

end UnconditionalField8AndPeelingObstructions

end

end OddTwin.Char3UnsignedClosure
