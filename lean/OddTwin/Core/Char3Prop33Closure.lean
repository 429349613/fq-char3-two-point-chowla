module

public import OddTwin.Core.Char3ConcreteUnsigned
public import OddTwin.Core.Char3SingleRowEngine
public import OddTwin.Core.PolynomialPrimeLower

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Characteristic-Three Proposition 3.3 Closure on Concrete `directedRoughDiscrepancy`

This module advances `ConcreteChar3TwoEngineCore.concrete_prop33_single_row` (Field #9,
Proposition 3.3 on `5v - u < 2`) directly on the concrete discrepancy functional
`OddTwin.RoughDiscrepancy.directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)`
over EVERY finite field `F` of characteristic 3 (`[Field F] [Fintype F] [CharP F 3]`).
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs.Char3
open OddTwin.Char3ClosureAssembly OddTwin.RoughDiscrepancy
open OddTwin.Char3UnsignedAndGrid OddTwin.Char3SingleRowAndReflection
open OddTwin.Char3ConcreteUnsigned OddTwin.Char3SingleRowEngine
open OddTwin.ExactIdentities OddTwin.MinimalPrimeStrip OddTwin.PolynomialPrimeLower
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.DoubleEmptyShortBlockProfile
open OddTwin.SignedFourierProjection OddTwin.CartierWronskian

namespace OddTwin.Char3Prop33Closure

noncomputable section

/-! ## Section 1: Unconditional Model-Measure Dickman–Buchstab Decay -/

section ModelMeasureDecay

/-- Raw cycle-index weight `∏_{j ∈ m} 1 / (j^{m_j} * m_j!)` of a degree multiset `m : Multiset ℕ`. -/
def partWeightRaw (m : Multiset ℕ) : ℝ :=
  ∏ j ∈ m.toFinset, ((j : ℝ) ^ (m.count j) * (Nat.factorial (m.count j) : ℝ))⁻¹

theorem lambdaWeight_eq_mul_partWeightRaw (n : ℕ) (m : Nat.Partition n) :
    lambdaWeight n m = (n : ℝ) * partWeightRaw m.parts := rfl

theorem partWeightRaw_zero : partWeightRaw 0 = 1 := by
  simp [partWeightRaw]

theorem partWeightRaw_nonneg (m : Multiset ℕ) : 0 ≤ partWeightRaw m :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem partWeightRaw_eq_prod_superset {m : Multiset ℕ} {S : Finset ℕ}
    (hS : m.toFinset ⊆ S) :
    partWeightRaw m =
      ∏ j ∈ S, ((j : ℝ) ^ (m.count j) * (Nat.factorial (m.count j) : ℝ))⁻¹ := by
  unfold partWeightRaw
  refine Finset.prod_subset hS fun j _ hj => ?_
  have h0 : m.count j = 0 := Multiset.count_eq_zero.mpr (by simpa using hj)
  simp [h0]

/-- Key factorial-binomial identity for splitting a multiset `m = m₁ + m₂`. -/
theorem partWeightRaw_add_mul_choose (m₁ m₂ : Multiset ℕ) :
    partWeightRaw (m₁ + m₂) *
        (∏ j ∈ (m₁ + m₂).toFinset, (Nat.choose ((m₁ + m₂).count j) (m₁.count j) : ℝ)) =
      partWeightRaw m₁ * partWeightRaw m₂ := by
  let S := (m₁ + m₂).toFinset
  have h1 : m₁.toFinset ⊆ S := fun j hj =>
    Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hj)))
  have h2 : m₂.toFinset ⊆ S := fun j hj =>
    Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp hj)))
  rw [partWeightRaw_eq_prod_superset h1, partWeightRaw_eq_prod_superset h2]
  unfold partWeightRaw
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  set a := m₁.count j
  set b := m₂.count j
  have hcnt : (m₁ + m₂).count j = a + b := Multiset.count_add j m₁ m₂
  rw [hcnt]
  have hch : (Nat.choose (a + b) a : ℝ) * ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) =
      (Nat.factorial (a + b) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left, mul_assoc] at hnat
    exact_mod_cast hnat
  have hfa : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hfb : (Nat.factorial b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hfab : (Nat.factorial (a + b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b))
  by_cases hj0 : (j : ℝ) = 0
  · rcases eq_or_ne a 0 with ha0 | ha0 <;> rcases eq_or_ne b 0 with hb0 | hb0
    · simp [ha0, hb0]
    · simp [ha0, hb0, hj0]
    · simp [ha0, hb0, hj0]
    · simp [ha0, hb0, hj0]
  · have hjpow : (j : ℝ) ^ (a + b) = (j : ℝ) ^ a * (j : ℝ) ^ b := pow_add _ _ _
    have hpowA : (j : ℝ) ^ a ≠ 0 := pow_ne_zero a hj0
    have hpowB : (j : ℝ) ^ b ≠ 0 := pow_ne_zero b hj0
    rw [hjpow]
    have hch' : (Nat.choose (a + b) a : ℝ) =
        (Nat.factorial (a + b) : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hfa hfb)]
      exact hch
    rw [hch']
    field_simp [hpowA, hpowB, hfa, hfb, hfab]

/-- Multiplicativity of `partWeightRaw` on disjoint-support multisets. -/
theorem partWeightRaw_add_of_disjoint {m₁ m₂ : Multiset ℕ}
    (hdisj : Disjoint m₁.toFinset m₂.toFinset) :
    partWeightRaw (m₁ + m₂) = partWeightRaw m₁ * partWeightRaw m₂ := by
  have hch : (∏ j ∈ (m₁ + m₂).toFinset, (Nat.choose ((m₁ + m₂).count j) (m₁.count j) : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases h1 : j ∈ m₁
    · have h2 : j ∉ m₂ := fun h =>
        Finset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mpr h1) (Multiset.mem_toFinset.mpr h)
      have hc2 : m₂.count j = 0 := Multiset.count_eq_zero.mpr h2
      rw [Multiset.count_add, hc2, add_zero, Nat.choose_self, Nat.cast_one]
    · have hc1 : m₁.count j = 0 := Multiset.count_eq_zero.mpr h1
      rw [hc1, Nat.choose_zero_right, Nat.cast_one]
  have hmain := partWeightRaw_add_mul_choose m₁ m₂
  rw [hch, mul_one] at hmain
  exact hmain

/-- Erasing one copy of `j ∈ m` multiplies `partWeightRaw m` by `m.count j * j` to give
`partWeightRaw (m.erase j)`. -/
theorem partWeightRaw_mul_count_mul_eq_erase {m : Multiset ℕ} {j : ℕ} (hj : j ∈ m) (hjpos : 0 < j) :
    (m.count j : ℝ) * (j : ℝ) * partWeightRaw m = partWeightRaw (m.erase j) := by
  have hS : (m.erase j).toFinset ⊆ m.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.mp hx))
  rw [partWeightRaw_eq_prod_superset hS]
  unfold partWeightRaw
  have hjmem : j ∈ m.toFinset := Multiset.mem_toFinset.mpr hj
  rw [← Finset.mul_prod_erase m.toFinset _ hjmem, ← Finset.mul_prod_erase m.toFinset _ hjmem]
  have hrest :
      ∏ x ∈ m.toFinset.erase j, ((x : ℝ) ^ (m.count x) * (Nat.factorial (m.count x) : ℝ))⁻¹ =
        ∏ x ∈ m.toFinset.erase j,
          ((x : ℝ) ^ ((m.erase j).count x) * (Nat.factorial ((m.erase j).count x) : ℝ))⁻¹ := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x ≠ j := (Finset.mem_erase.mp hx).1
    rw [Multiset.count_erase_of_ne hne]
  rw [← mul_assoc, hrest]
  congr 1
  have hcpos : 1 ≤ m.count j := Multiset.count_pos.mpr hj
  set c := m.count j
  have herase : (m.erase j).count j = c - 1 := Multiset.count_erase_self j m
  rw [herase]
  have hc_eq : c = (c - 1) + 1 := (Nat.sub_add_cancel hcpos).symm
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hjpos.ne'
  have hpow : (j : ℝ) ^ c = (j : ℝ) ^ (c - 1) * (j : ℝ) := by
    conv_lhs => rw [hc_eq, pow_succ]
  have hfac : (Nat.factorial c : ℝ) = (c : ℝ) * (Nat.factorial (c - 1) : ℝ) := by
    have hn : Nat.factorial c = c * Nat.factorial (c - 1) := by
      conv_lhs => rw [hc_eq]
      rw [Nat.factorial_succ, ← hc_eq]
    exact_mod_cast hn
  have hcne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfne : (Nat.factorial (c - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpowne : (j : ℝ) ^ (c - 1) ≠ 0 := pow_ne_zero _ hjne
  rw [hpow, hfac]
  field_simp [hjne, hcne, hfne, hpowne]

/-- Cycle-index mass of partitions of `d` whose parts all satisfy predicate `Q`. -/
def partMass (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ) : ℝ :=
  ∑ m ∈ Nat.Partition.restricted d Q, partWeightRaw m.parts

/-- Signed cycle-index mass `∑ (-1)^|m| * partWeightRaw m` of `Q`-restricted partitions of `d`. -/
def signedPartMass (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ) : ℝ :=
  ∑ m ∈ Nat.Partition.restricted d Q, (-1 : ℝ) ^ m.parts.card * partWeightRaw m.parts

/-- Rough partition cycle-index mass `P_y(d)` (parts `> y`). -/
def roughPartMass (y d : ℕ) : ℝ := partMass (fun j => y < j) d

/-- Signed rough partition cycle-index mass `S_y(d)` (parts `> y`). -/
def signedRoughPartMass (y d : ℕ) : ℝ := signedPartMass (fun j => y < j) d

/-- Smooth partition cycle-index mass `A_y(d)` (parts `≤ y`). -/
def smoothPartMass (y d : ℕ) : ℝ := partMass (fun j => j ≤ y) d

theorem partMass_nonneg (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ) : 0 ≤ partMass Q d :=
  Finset.sum_nonneg fun m _ => partWeightRaw_nonneg m.parts

private theorem partition_zero_parts (m : Nat.Partition 0) : m.parts = 0 :=
  Multiset.eq_zero_iff_forall_notMem.mpr fun x hx =>
    (m.parts_pos hx).ne' (Multiset.sum_eq_zero_iff.mp m.parts_sum x hx)

private theorem restricted_zero_eq_singleton (Q : ℕ → Prop) [DecidablePred Q] :
    Nat.Partition.restricted 0 Q = {Nat.Partition.indiscrete 0} := by
  ext m
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro _; ext; rw [partition_zero_parts m, partition_zero_parts (Nat.Partition.indiscrete 0)]
  · rintro rfl; intro x hx; rw [partition_zero_parts] at hx; exact absurd hx (Multiset.notMem_zero x)

theorem partMass_zero (Q : ℕ → Prop) [DecidablePred Q] : partMass Q 0 = 1 := by
  unfold partMass
  rw [restricted_zero_eq_singleton, Finset.sum_singleton, partition_zero_parts, partWeightRaw_zero]

theorem signedPartMass_zero (Q : ℕ → Prop) [DecidablePred Q] : signedPartMass Q 0 = 1 := by
  unfold signedPartMass
  rw [restricted_zero_eq_singleton, Finset.sum_singleton, partition_zero_parts,
    Multiset.card_zero, pow_zero, one_mul, partWeightRaw_zero]

/-- **Unified Partition-Mass Recurrence**:
For every predicate `Q : ℕ → Prop` and every `d : ℕ`,
`d * partMass Q d = ∑_{j=1}^d 1_{Q j} * partMass Q (d - j)`. -/
theorem mul_partMass_eq_sum (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ) :
    (d : ℝ) * partMass Q d = ∑ j ∈ Finset.Icc 1 d, if Q j then partMass Q (d - j) else 0 := by
  unfold partMass
  rw [Finset.mul_sum]
  have hexpand :
      (∑ m ∈ Nat.Partition.restricted d Q, (d : ℝ) * partWeightRaw m.parts) =
        ∑ m ∈ Nat.Partition.restricted d Q,
          ∑ j ∈ Finset.Icc 1 d,
            if j ∈ m.parts then partWeightRaw (m.parts.erase j) else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsum_d : (d : ℝ) = ∑ j ∈ m.parts.toFinset, (m.parts.count j : ℝ) * (j : ℝ) := by
      have hn : d = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
        calc
          d = m.parts.sum := m.parts_sum.symm
          _ = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
                simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts)
      exact_mod_cast hn
    rw [hsum_d, Finset.sum_mul]
    have hsub : m.parts.toFinset ⊆ Finset.Icc 1 d := by
      intro j hj
      have hjm := Multiset.mem_toFinset.mp hj
      have hjpos : 1 ≤ j := m.parts_pos hjm
      have hjle : j ≤ d := m.parts_sum ▸ Multiset.le_sum_of_mem hjm
      exact Finset.mem_Icc.mpr ⟨hjpos, hjle⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j hj => ?_
    · ext j
      simp only [Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨fun h => ⟨hsub (Multiset.mem_toFinset.mpr h), h⟩, fun h => h.2⟩
    · have hjm : j ∈ m.parts := (Finset.mem_filter.mp hj).2
      exact partWeightRaw_mul_count_mul_eq_erase hjm (m.parts_pos hjm)
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
  by_cases hQj : Q j
  · rw [ite_eq_left hQj, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun m hm => ⟨m.parts.erase j,
        fun hi => m.parts_pos (Multiset.mem_of_mem_erase hi),
        by
          have hjm : j ∈ m.parts := (Finset.mem_filter.mp hm).2
          have h1 : (m.parts.erase j).sum + j = d := by
            rw [add_comm, ← Multiset.sum_cons, Multiset.cons_erase hjm, m.parts_sum]
          omega⟩)
      ?_ ?_ ?_ ?_
    · intro m hm
      have hQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hQ x (Multiset.mem_of_mem_erase hx)⟩
    · intro m₁ hm₁ m₂ hm₂ hEq
      have hj1m : j ∈ m₁.parts := (Finset.mem_filter.mp hm₁).2
      have hj2m : j ∈ m₂.parts := (Finset.mem_filter.mp hm₂).2
      have hparts : m₁.parts.erase j = m₂.parts.erase j := congrArg Nat.Partition.parts hEq
      ext
      rw [← Multiset.cons_erase hj1m, ← Multiset.cons_erase hj2m, hparts]
    · intro m' hm'
      have hQ' := (Finset.mem_filter.mp hm').2
      let m : Nat.Partition d := ⟨j ::ₘ m'.parts,
        fun hi => by
          rcases Multiset.mem_cons.mp hi with rfl | h
          · omega
          · exact m'.parts_pos h,
        by rw [Multiset.sum_cons, m'.parts_sum]; omega⟩
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩,
        Multiset.mem_cons_self j m'.parts⟩, ?_⟩
      · rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact hQj
        · exact hQ' x hx'
      · exact Nat.Partition.ext (Multiset.erase_cons_head j m'.parts)
    · intro _ _; rfl
  · rw [ite_eq_right hQj]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hQ := (Finset.mem_filter.mp hm).2
    rw [ite_eq_right (fun hjm => hQj (hQ j hjm))]

/-- Total unrestricted partition cycle-index mass equals `1` for every `d : ℕ`. -/
theorem partMass_true_eq_one (d : ℕ) : partMass (fun _ => True) d = 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact partMass_zero _
    · have hrec := mul_partMass_eq_sum (fun _ => True) d
      have hsum : (∑ j ∈ Finset.Icc 1 d, if True then partMass (fun _ => True) (d - j) else 0) = (d : ℝ) := by
        have h1 : ∀ j ∈ Finset.Icc 1 d, (if True then partMass (fun _ => True) (d - j) else 0) = 1 := by
          intro j hj
          rw [ite_eq_left trivial]
          exact ih (d - j) (by have := (Finset.mem_Icc.mp hj).1; omega)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact_mod_cast (show d + 1 - 1 = d by omega)
      rw [hsum] at hrec
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      exact mul_left_cancel₀ hd0 (by rw [hrec, mul_one])

/-- `roughPartMass y d = 0` for `1 ≤ d ≤ y`. -/
theorem roughPartMass_eq_zero_of_le {y d : ℕ} (hd1 : 1 ≤ d) (hdy : d ≤ y) :
    roughPartMass y d = 0 := by
  have hrec := mul_partMass_eq_sum (fun j => y < j) d
  have hsum : (∑ j ∈ Finset.Icc 1 d, if y < j then partMass (fun j => y < j) (d - j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjd := (Finset.mem_Icc.mp hj).2
    rw [ite_eq_right (by omega)]
  rw [hsum] at hrec
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hrec).resolve_left hd0

/-- **Sharp Rough Partition Mass Bound**: `P_y(d) ≤ 1 / (y + 1)` for every `d ≥ 1`. -/
theorem roughPartMass_le_inv_succ (y d : ℕ) (hd : 1 ≤ d) :
    roughPartMass y d ≤ 1 / ((y : ℝ) + 1) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hdy : d ≤ y
    · rw [roughPartMass_eq_zero_of_le hd hdy]
      positivity
    · have hyd : y + 1 ≤ d := by omega
      have hrec := mul_partMass_eq_sum (fun j => y < j) d
      change (d : ℝ) * roughPartMass y d =
        ∑ j ∈ Finset.Icc 1 d, if y < j then roughPartMass y (d - j) else 0 at hrec
      have hfilt : (Finset.Icc 1 d).filter (fun j => y < j) = Finset.Icc (y + 1) d := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.sum_filter, hfilt] at hrec
      have hsplit : Finset.Icc (y + 1) d = insert d (Finset.Icc (y + 1) (d - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : d ∉ Finset.Icc (y + 1) (d - 1) := by simp; omega
      rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self,
        show roughPartMass y 0 = 1 from partMass_zero _] at hrec
      have hrest :
          (∑ j ∈ Finset.Icc (y + 1) (d - 1), roughPartMass y (d - j)) ≤
            ((d - 1 - y : ℕ) : ℝ) * (1 / ((y : ℝ) + 1)) := by
        calc
          (∑ j ∈ Finset.Icc (y + 1) (d - 1), roughPartMass y (d - j))
              ≤ ∑ _j ∈ Finset.Icc (y + 1) (d - 1), (1 / ((y : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have h1 := (Finset.mem_Icc.mp hj).1
                have h2 := (Finset.mem_Icc.mp hj).2
                exact ih (d - j) (by omega) (by omega)
          _ = ((Finset.Icc (y + 1) (d - 1)).card : ℝ) * (1 / ((y : ℝ) + 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d - 1 - y : ℕ) : ℝ) * (1 / ((y : ℝ) + 1)) := by
                congr 1; rw [Nat.card_Icc]; congr 1; omega
      have hypos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((d - 1 - y : ℕ) : ℝ) = (d : ℝ) - 1 - (y : ℝ) := by
        have h1 : y + 1 ≤ d := hyd
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      have hbound : (d : ℝ) * roughPartMass y d ≤ (d : ℝ) / ((y : ℝ) + 1) := by
        rw [hrec]
        calc
          1 + ∑ j ∈ Finset.Icc (y + 1) (d - 1), roughPartMass y (d - j)
              ≤ 1 + ((d - 1 - y : ℕ) : ℝ) * (1 / ((y : ℝ) + 1)) := by linarith
          _ = (d : ℝ) / ((y : ℝ) + 1) := by
                rw [hsub]; field_simp [hypos.ne']; ring
      have hstep : roughPartMass y d ≤ ((d : ℝ) / ((y : ℝ) + 1)) / (d : ℝ) :=
        (le_div_iff₀ hdpos).mpr (by linarith)
      rw [div_div, mul_comm ((y : ℝ) + 1) (d : ℝ), ← div_div, div_self hdpos.ne'] at hstep
      exact hstep

/-- Cumulative rough partition mass bound: `∑_{d=0}^n P_y(d) ≤ 1 + n / (y + 1)`. -/
theorem sum_roughPartMass_le (y n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), roughPartMass y d) ≤ 1 + (n : ℝ) / ((y : ℝ) + 1) := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hsplit, Finset.sum_insert h0not, show roughPartMass y 0 = 1 from partMass_zero _]
  calc
    1 + ∑ d ∈ Finset.Icc 1 n, roughPartMass y d
        ≤ 1 + ∑ _d ∈ Finset.Icc 1 n, (1 / ((y : ℝ) + 1)) := by
          gcongr with d hd
          exact roughPartMass_le_inv_succ y d (Finset.mem_Icc.mp hd).1
    _ = 1 + (n : ℝ) / ((y : ℝ) + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
          ring

/-- Discrete Cauchy convolution of smooth and rough partition masses equals `1`. -/
theorem conv_smooth_rough_eq_one (y n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), smoothPartMass y k * roughPartMass y (n - k)) = 1 := by
  rw [← partMass_true_eq_one n]
  unfold smoothPartMass roughPartMass partMass
  simp_rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma' (s := Finset.range (n + 1))
    (t := fun k => Nat.Partition.restricted k (fun j => j ≤ y) ×ˢ
      Nat.Partition.restricted (n - k) (fun j => y < j))
    (f := fun _ p => partWeightRaw p.1.parts * partWeightRaw p.2.parts)]
  refine Finset.sum_bij
    (fun z hz =>
      let m₁ := z.2.1
      let m₂ := z.2.2
      ⟨m₁.parts + m₂.parts,
        fun hi => by
          rcases Multiset.mem_add.mp hi with h | h
          · exact m₁.parts_pos h
          · exact m₂.parts_pos h,
        by
          have hk : z.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hz).1)
          rw [Multiset.sum_add, m₁.parts_sum, m₂.parts_sum]; omega⟩)
    ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => trivial⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hparts : z₁.2.1.parts + z₁.2.2.parts = z₂.2.1.parts + z₂.2.2.parts :=
      congrArg Nat.Partition.parts hEq
    have hz1m := (Finset.mem_product.mp (Finset.mem_sigma.mp hz₁).2)
    have hz2m := (Finset.mem_product.mp (Finset.mem_sigma.mp hz₂).2)
    have h1s := (Finset.mem_filter.mp hz1m.1).2
    have h1r := (Finset.mem_filter.mp hz1m.2).2
    have h2s := (Finset.mem_filter.mp hz2m.1).2
    have h2r := (Finset.mem_filter.mp hz2m.2).2
    have hflt_s : z₁.2.1.parts = z₂.2.1.parts := by
      have hf1 : (z₁.2.1.parts + z₁.2.2.parts).filter (fun j => j ≤ y) = z₁.2.1.parts := by
        rw [Multiset.filter_add, Multiset.filter_eq_self.mpr h1s,
          Multiset.filter_eq_nil.mpr (fun j hj => not_le.mpr (h1r j hj)), add_zero]
      have hf2 : (z₂.2.1.parts + z₂.2.2.parts).filter (fun j => j ≤ y) = z₂.2.1.parts := by
        rw [Multiset.filter_add, Multiset.filter_eq_self.mpr h2s,
          Multiset.filter_eq_nil.mpr (fun j hj => not_le.mpr (h2r j hj)), add_zero]
      rw [← hf1, hparts, hf2]
    have hflt_r : z₁.2.2.parts = z₂.2.2.parts := by
      have hf1 : (z₁.2.1.parts + z₁.2.2.parts).filter (fun j => y < j) = z₁.2.2.parts := by
        rw [Multiset.filter_add,
          Multiset.filter_eq_nil.mpr (fun j hj => not_lt.mpr (h1s j hj)),
          Multiset.filter_eq_self.mpr h1r, zero_add]
      have hf2 : (z₂.2.1.parts + z₂.2.2.parts).filter (fun j => y < j) = z₂.2.2.parts := by
        rw [Multiset.filter_add,
          Multiset.filter_eq_nil.mpr (fun j hj => not_lt.mpr (h2s j hj)),
          Multiset.filter_eq_self.mpr h2r, zero_add]
      rw [← hf1, hparts, hf2]
    have hkEq : z₁.1 = z₂.1 := by
      rw [← z₁.2.1.parts_sum, ← z₂.2.1.parts_sum, hflt_s]
    rcases z₁ with ⟨k₁, m₁a, m₁b⟩
    rcases z₂ with ⟨k₂, m₂a, m₂b⟩
    dsimp only at hkEq hflt_s hflt_r
    subst hkEq
    congr 1
    exact Prod.ext (Nat.Partition.ext hflt_s) (Nat.Partition.ext hflt_r)
  · intro m _
    let ms := m.parts.filter (fun j => j ≤ y)
    let mr := m.parts.filter (fun j => y < j)
    have hadd : ms + mr = m.parts := by
      simpa only [ms, mr, not_le] using Multiset.filter_add_not (fun j => j ≤ y) m.parts
    have hsum : ms.sum + mr.sum = n := by
      rw [← Multiset.sum_add, hadd, m.parts_sum]
    let p₁ : Nat.Partition ms.sum :=
      ⟨ms, fun hi => m.parts_pos (Multiset.mem_of_mem_filter hi), rfl⟩
    let p₂ : Nat.Partition (n - ms.sum) :=
      ⟨mr, fun hi => m.parts_pos (Multiset.mem_of_mem_filter hi), by omega⟩
    have hms_le : ms.sum ≤ n := by omega
    refine ⟨⟨ms.sum, p₁, p₂⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hms_le),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
          (Multiset.mem_filter.mp hj).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
          (Multiset.mem_filter.mp hj).2⟩⟩⟩, ?_⟩
    exact Nat.Partition.ext hadd
  · intro z hz
    have hzm := Finset.mem_product.mp (Finset.mem_sigma.mp hz).2
    have h1s := (Finset.mem_filter.mp hzm.1).2
    have h1r := (Finset.mem_filter.mp hzm.2).2
    have hdisj : Disjoint z.2.1.parts.toFinset z.2.2.parts.toFinset := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact not_lt.mpr (h1s j (Multiset.mem_toFinset.mp hj1)) (h1r j (Multiset.mem_toFinset.mp hj2))
    exact (partWeightRaw_add_of_disjoint hdisj).symm

/-- Exact count of subsets `s ⊆ partLabels m` whose degree multiset equals `m₁ ≤ m`:
`∏ j ∈ m.toFinset, Nat.choose (m.count j) (m₁.count j)`. -/
theorem card_partLabels_subsets_with_multiset (m m₁ : Multiset ℕ) (hle : m₁ ≤ m) :
    ((Finset.univ : Finset (Finset ↥(partLabels m))).filter fun s =>
        s.val.map (fun x => x.1.1) = m₁).card =
      ∏ j ∈ m.toFinset, Nat.choose (m.count j) (m₁.count j) := by
  let Fiber := (Finset.univ : Finset (Finset ↥(partLabels m))).filter fun s =>
    s.val.map (fun x => x.1.1) = m₁
  let ProdSet := Fintype.piFinset fun j : ↥m.toFinset =>
    Finset.powersetCard (m₁.count j.1) (Finset.range (m.count j.1))
  have hcardP : ProdSet.card = ∏ j ∈ m.toFinset, Nat.choose (m.count j) (m₁.count j) := by
    rw [Fintype.card_piFinset]
    calc
      ∏ j : ↥m.toFinset, (Finset.powersetCard (m₁.count j.1) (Finset.range (m.count j.1))).card
          = ∏ j : ↥m.toFinset, Nat.choose (m.count j.1) (m₁.count j.1) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [Finset.card_powersetCard, Finset.card_range]
      _ = ∏ j ∈ m.toFinset, Nat.choose (m.count j) (m₁.count j) :=
            Finset.prod_coe_sort m.toFinset (fun j => Nat.choose (m.count j) (m₁.count j))
  rw [← hcardP]
  refine Finset.card_bij
    (fun s _ j => (s.filter fun x => x.1.1 = j.1).image fun x => x.1.2)
    ?_ ?_ ?_
  · intro s hs
    have hmap : s.val.map (fun x => x.1.1) = m₁ := (Finset.mem_filter.mp hs).2
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_powersetCard]
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
      have hx1 := (Finset.mem_filter.mp hx).2
      have hmem := mem_partLabels.mp x.2
      rw [Finset.mem_range, ← hx1]
      exact hmem.2
    · rw [Finset.card_image_of_injOn]
      · have hcnt : (s.filter fun x => x.1.1 = j.1).card = (s.val.map fun x => x.1.1).count j.1 := by
          rw [Multiset.count_map]
          change (s.filter fun x => x.1.1 = j.1).val.card = _
          rw [Finset.filter_val]
          congr 1
          ext x
          simp [eq_comm]
        rw [hcnt, hmap]
      · intro x hx y hy hEq
        have hx1 := (Finset.mem_filter.mp hx).2
        have hy1 := (Finset.mem_filter.mp hy).2
        exact Subtype.ext (Prod.ext (hx1.trans hy1.symm) hEq)
  · intro s₁ _ s₂ _ hEq
    ext ⟨⟨d, i⟩, hmem⟩
    have hd : d ∈ m.toFinset := Multiset.mem_toFinset.mpr (mem_partLabels.mp hmem).1
    have hfun := congrFun hEq ⟨d, hd⟩
    have him : ∀ s : Finset ↥(partLabels m),
        (⟨(d, i), hmem⟩ : ↥(partLabels m)) ∈ s ↔
          i ∈ (s.filter fun x => x.1.1 = d).image fun x => x.1.2 := fun s => by
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hs; exact ⟨⟨(d, i), hmem⟩, ⟨hs, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨d', i'⟩, hm'⟩, ⟨hs, rfl⟩, rfl⟩; exact hs
    rw [him s₁, him s₂, hfun]
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    let s : Finset ↥(partLabels m) := Finset.univ.filter fun x =>
      x.1.2 ∈ f ⟨x.1.1, Multiset.mem_toFinset.mpr (mem_partLabels.mp x.2).1⟩
    have hmap : s.val.map (fun x => x.1.1) = m₁ := by
      ext d
      rw [Multiset.count_map]
      by_cases hd : d ∈ m
      · have hdf : d ∈ m.toFinset := Multiset.mem_toFinset.mpr hd
        have hf_d := Finset.mem_powersetCard.mp (hf ⟨d, hdf⟩)
        have hflt : (Multiset.filter (fun x : ↥(partLabels m) => d = x.1.1) s.val).card =
            (f ⟨d, hdf⟩).card := by
          change (s.filter fun x => d = x.1.1).card = (f ⟨d, hdf⟩).card
          refine Finset.card_bij (fun x _ => x.1.2) ?_ ?_ ?_
          · intro x hx
            obtain ⟨hxs, hxd⟩ := Finset.mem_filter.mp hx
            have hxf := (Finset.mem_filter.mp hxs).2
            subst hxd; exact hxf
          · intro x hx y hy hEq
            have hx1 := (Finset.mem_filter.mp hx).2
            have hy1 := (Finset.mem_filter.mp hy).2
            exact Subtype.ext (Prod.ext (hx1.symm.trans hy1) hEq)
          · intro i hi
            have hir : i < m.count d := Finset.mem_range.mp (hf_d.1 hi)
            let x : ↥(partLabels m) := ⟨(d, i), mem_partLabels.mpr ⟨hd, hir⟩⟩
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩, rfl⟩
        rw [hflt, hf_d.2]
      · have h0 : m₁.count d = 0 := by
          have := Multiset.count_le_of_le d hle
          rw [Multiset.count_eq_zero.mpr hd] at this
          omega
        rw [h0]
        change (s.filter fun x => d = x.1.1).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hxd
        exact hd (hxd ▸ (mem_partLabels.mp x.2).1)
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap⟩, ?_⟩
    funext ⟨d, hd⟩
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, s, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨d', i'⟩, hm'⟩, ⟨hi, rfl⟩, rfl⟩; exact hi
    · intro hi
      have hir : i < m.count d :=
        Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hf ⟨d, hd⟩)).1 hi)
      exact ⟨⟨(d, i), mem_partLabels.mpr ⟨Multiset.mem_toFinset.mp hd, hir⟩⟩, ⟨hi, rfl⟩, rfl⟩

private theorem partLabels_subset_add_compl_map (m : Multiset ℕ) (s : Finset ↥(partLabels m)) :
    (s.val.map fun x => x.1.1) + (sᶜ.val.map fun x => x.1.1) = m := by
  have hu : s.val + sᶜ.val = (Finset.univ : Finset ↥(partLabels m)).val := by
    have hdu : s.disjUnion sᶜ disjoint_compl_right = Finset.univ := by
      ext x; simp
    rw [← hdu, Finset.disjUnion_val]
  rw [← Multiset.map_add, hu]
  ext j
  rw [Multiset.count_map]
  change ((Finset.univ : Finset ↥(partLabels m)).filter fun x => j = x.1.1).card = m.count j
  have hEq : ((Finset.univ : Finset ↥(partLabels m)).filter fun x => j = x.1.1).card =
      ((partLabels m).filter fun x => x.1 = j).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro x hx
      exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.symm⟩, rfl⟩
  rw [hEq, card_partLabels_degree_eq_count]

/-- **Master Partition-Subset Cauchy-Product Identity**:
For every `n y : ℕ` and any weight `g : ℕ → ℝ`, summing `partWeightRaw m.parts * g(sum s) * mobiusSign sᶜ`
over `m ∈ roughPartitions n y` and `s ⊆ partLabels m` factors EXACTLY as the Cauchy product
`∑_{d=0}^n g d * roughPartMass y d * signedRoughPartMass y (n - d)`. -/
theorem roughPartitions_subset_cauchy_product (n y : ℕ) (g : ℕ → ℝ) :
    (∑ m ∈ roughPartitions n y, partWeightRaw m.parts *
        ∑ s : Finset ↥(partLabels m.parts),
          g (∑ x ∈ s, x.1.1) * mobiusSign sᶜ) =
      ∑ d ∈ Finset.range (n + 1), g d * roughPartMass y d * signedRoughPartMass y (n - d) := by
  have hRHS :
      (∑ d ∈ Finset.range (n + 1), g d * roughPartMass y d * signedRoughPartMass y (n - d)) =
        ∑ d ∈ Finset.range (n + 1),
          ∑ p ∈ roughPartitions d y ×ˢ roughPartitions (n - d) y,
            g d * ((-1 : ℝ) ^ p.2.parts.card * (partWeightRaw p.1.parts * partWeightRaw p.2.parts)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold roughPartMass signedRoughPartMass partMass signedPartMass roughPartitions
    rw [mul_assoc, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hRHS, Finset.sum_sigma' (s := Finset.range (n + 1))
    (t := fun d => roughPartitions d y ×ˢ roughPartitions (n - d) y)
    (f := fun d p => g d * ((-1 : ℝ) ^ p.2.parts.card * (partWeightRaw p.1.parts * partWeightRaw p.2.parts)))]
  -- Group each `(m, s)` on the LHS by its split `(d, m₁, m₂)`.
  have hLHS :
      (∑ m ∈ roughPartitions n y, partWeightRaw m.parts *
          ∑ s : Finset ↥(partLabels m.parts), g (∑ x ∈ s, x.1.1) * mobiusSign sᶜ) =
        ∑ m ∈ roughPartitions n y,
          ∑ s : Finset ↥(partLabels m.parts),
            partWeightRaw m.parts * (g (∑ x ∈ s, x.1.1) * mobiusSign sᶜ) := by
    refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
  rw [hLHS, Finset.sum_sigma' (s := roughPartitions n y)
    (t := fun m => (Finset.univ : Finset (Finset ↥(partLabels m.parts))))
    (f := fun m s => partWeightRaw m.parts * (g (∑ x ∈ s, x.1.1) * mobiusSign sᶜ))]
  let S_L := (roughPartitions n y).sigma fun m => (Finset.univ : Finset (Finset ↥(partLabels m.parts)))
  let S_R := (Finset.range (n + 1)).sigma fun d => roughPartitions d y ×ˢ roughPartitions (n - d) y
  let proj (z : Σ m : Nat.Partition n, Finset ↥(partLabels m.parts)) :
      Σ d : ℕ, Nat.Partition d × Nat.Partition (n - d) := by
    let m := z.1
    let s := z.2
    let m₁ : Multiset ℕ := s.val.map (fun x => x.1.1)
    let m₂ : Multiset ℕ := sᶜ.val.map (fun x => x.1.1)
    have hsum_all : m₁ + m₂ = m.parts := partLabels_subset_add_compl_map m.parts s
    have hsum_d : m₁.sum + m₂.sum = n := by rw [← Multiset.sum_add, hsum_all, m.parts_sum]
    have hpos1 : ∀ {x}, x ∈ m₁ → 0 < x := fun hx =>
      m.parts_pos (hsum_all ▸ Multiset.mem_add.mpr (Or.inl hx))
    have hpos2 : ∀ {x}, x ∈ m₂ → 0 < x := fun hx =>
      m.parts_pos (hsum_all ▸ Multiset.mem_add.mpr (Or.inr hx))
    exact ⟨m₁.sum, ⟨m₁, hpos1, rfl⟩, ⟨m₂, hpos2, by omega⟩⟩
  have hmaps : ∀ z ∈ S_L, proj z ∈ S_R := by
    intro z hz
    have hm := mem_roughPartitions.mp (Finset.mem_sigma.mp hz).1
    let m := z.1
    let s := z.2
    let m₁ : Multiset ℕ := s.val.map (fun x => x.1.1)
    let m₂ : Multiset ℕ := sᶜ.val.map (fun x => x.1.1)
    have hle1 : ∀ j ∈ m₁, j ∈ m.parts := fun j hj => by
      rcases Multiset.mem_map.mp hj with ⟨x, _, rfl⟩
      exact (mem_partLabels.mp x.2).1
    have hle2 : ∀ j ∈ m₂, j ∈ m.parts := fun j hj => by
      rcases Multiset.mem_map.mp hj with ⟨x, _, rfl⟩
      exact (mem_partLabels.mp x.2).1
    have hsum_all : m₁ + m₂ = m.parts := partLabels_subset_add_compl_map m.parts s
    have hsum_le : m₁.sum ≤ n := by
      have : m₁.sum + m₂.sum = n := by rw [← Multiset.sum_add, hsum_all, m.parts_sum]
      omega
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsum_le),
      Finset.mem_product.mpr ⟨mem_roughPartitions.mpr fun j hj => hm j (hle1 j hj),
        mem_roughPartitions.mpr fun j hj => hm j (hle2 j hj)⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun w hw => ?_
  rcases w with ⟨d, p₁, p₂⟩
  have hd_le : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hw).1)
  have hp1 := mem_roughPartitions.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hw).2).1
  have hp2 := mem_roughPartitions.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hw).2).2
  let mTot : Nat.Partition n := ⟨p₁.parts + p₂.parts,
    fun hi => by
      rcases Multiset.mem_add.mp hi with h | h
      · exact p₁.parts_pos h
      · exact p₂.parts_pos h,
    by rw [Multiset.sum_add, p₁.parts_sum, p₂.parts_sum]; omega⟩
  have hmTot_mem : mTot ∈ roughPartitions n y :=
    mem_roughPartitions.mpr fun j hj => by
      rcases Multiset.mem_add.mp hj with h | h
      · exact hp1 j h
      · exact hp2 j h
  have hproj_fst_eq : ∀ z : Σ m : Nat.Partition n, Finset ↥(partLabels m.parts),
      proj z = ⟨d, p₁, p₂⟩ → z.1 = mTot := fun z hpr => by
    have hp_eq : (proj z).2.1.parts + (proj z).2.2.parts = p₁.parts + p₂.parts := by
      cases hpr; rfl
    have hsum_all : (proj z).2.1.parts + (proj z).2.2.parts = z.1.parts :=
      partLabels_subset_add_compl_map z.1.parts z.2
    exact Nat.Partition.ext (hsum_all.symm.trans hp_eq)
  have hfib_card :
      (S_L.filter fun z => proj z = ⟨d, p₁, p₂⟩).card =
        ∏ j ∈ mTot.parts.toFinset, Nat.choose (mTot.parts.count j) (p₁.parts.count j) := by
    rw [← card_partLabels_subsets_with_multiset mTot.parts p₁.parts (Multiset.le_add_right _ _)]
    refine Finset.card_bij
      (fun z hz =>
        cast (congrArg (fun m : Nat.Partition n => Finset ↥(partLabels m.parts))
          (hproj_fst_eq z (Finset.mem_filter.mp hz).2)) z.2)
      ?_ ?_ ?_
    · intro z hz
      have hpr := (Finset.mem_filter.mp hz).2
      have hmEq := hproj_fst_eq z hpr
      rcases z with ⟨m, s⟩
      dsimp only at hmEq hpr ⊢
      subst hmEq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (proj ⟨mTot, s⟩).2.1.parts = p₁.parts
      have hparts : ∀ {a b : Σ k : ℕ, Nat.Partition k × Nat.Partition (n - k)},
          a = b → a.2.1.parts = b.2.1.parts := by
        rintro a _ rfl; rfl
      exact hparts hpr
    · intro z₁ hz₁ z₂ hz₂ hEq
      have hm1 := hproj_fst_eq z₁ (Finset.mem_filter.mp hz₁).2
      have hm2 := hproj_fst_eq z₂ (Finset.mem_filter.mp hz₂).2
      rcases z₁ with ⟨m₁, s₁⟩
      rcases z₂ with ⟨m₂, s₂⟩
      dsimp only at hm1 hm2 hEq
      subst hm1; subst hm2
      simpa using hEq
    · intro s hs
      have hmap : s.val.map (fun x => x.1.1) = p₁.parts := (Finset.mem_filter.mp hs).2
      have hpr : proj ⟨mTot, s⟩ = ⟨d, p₁, p₂⟩ := by
        have hd_eq : (s.val.map fun x => x.1.1).sum = d := by rw [hmap, p₁.parts_sum]
        have hsum_all : (s.val.map fun x => x.1.1) + (sᶜ.val.map fun x => x.1.1) = p₁.parts + p₂.parts :=
          partLabels_subset_add_compl_map mTot.parts s
        have hmap2 : sᶜ.val.map (fun x => x.1.1) = p₂.parts := by
          rw [hmap] at hsum_all
          exact add_left_cancel hsum_all
        have hSigma : ∀ (d' : ℕ) (hd' : d' = d) (q₁ : Nat.Partition d') (q₂ : Nat.Partition (n - d')),
            q₁.parts = p₁.parts → q₂.parts = p₂.parts →
            (⟨d', q₁, q₂⟩ : Σ k : ℕ, Nat.Partition k × Nat.Partition (n - k)) = ⟨d, p₁, p₂⟩ := by
          rintro d' rfl q₁ q₂ hq1 hq2
          congr 1; exact Prod.ext (Nat.Partition.ext hq1) (Nat.Partition.ext hq2)
        exact hSigma _ hd_eq _ _ hmap hmap2
      exact ⟨⟨mTot, s⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hmTot_mem, Finset.mem_univ _⟩, hpr⟩,
        by simp⟩
  have hconst : ∀ z ∈ S_L.filter (fun z => proj z = ⟨d, p₁, p₂⟩),
      partWeightRaw z.1.parts * (g (∑ x ∈ z.2, x.1.1) * mobiusSign z.2ᶜ) =
        partWeightRaw mTot.parts * (g d * (-1 : ℝ) ^ p₂.parts.card) := by
    intro z hz
    have hpr := (Finset.mem_filter.mp hz).2
    have hmEq : z.1.parts = mTot.parts := congrArg Nat.Partition.parts (hproj_fst_eq z hpr)
    have hpw : partWeightRaw z.1.parts = partWeightRaw mTot.parts := congrArg partWeightRaw hmEq
    have hd_eq : (∑ x ∈ z.2, x.1.1) = d := by
      change (z.2.val.map fun x => x.1.1).sum = d
      exact congrArg Sigma.fst hpr
    have hc_eq : z.2ᶜ.card = p₂.parts.card := by
      have h2 : (proj z).2.2.parts = p₂.parts := by cases hpr; rfl
      have hcard : (z.2ᶜ.val.map fun x => x.1.1).card = z.2ᶜ.card := Multiset.card_map _ _
      rw [← hcard]; exact congrArg Multiset.card h2
    rw [hpw, hd_eq, mobiusSign, hc_eq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card, Nat.cast_prod]
  have hmul := partWeightRaw_add_mul_choose p₁.parts p₂.parts
  change partWeightRaw mTot.parts *
      (∏ j ∈ mTot.parts.toFinset, (Nat.choose (mTot.parts.count j) (p₁.parts.count j) : ℝ)) =
    partWeightRaw p₁.parts * partWeightRaw p₂.parts at hmul
  calc
    (∏ j ∈ mTot.parts.toFinset, (Nat.choose (mTot.parts.count j) (p₁.parts.count j) : ℝ)) *
        (partWeightRaw mTot.parts * (g d * (-1 : ℝ) ^ p₂.parts.card))
        = (partWeightRaw mTot.parts *
            ∏ j ∈ mTot.parts.toFinset, (Nat.choose (mTot.parts.count j) (p₁.parts.count j) : ℝ)) *
          (g d * (-1 : ℝ) ^ p₂.parts.card) := by ring
    _ = (partWeightRaw p₁.parts * partWeightRaw p₂.parts) * (g d * (-1 : ℝ) ^ p₂.parts.card) := by
          rw [hmul]
    _ = g d * ((-1 : ℝ) ^ p₂.parts.card * (partWeightRaw p₁.parts * partWeightRaw p₂.parts)) := by
          ring

/-- **Exact Model-Measure Cauchy-Product Formula for `ZRawType n I f`**:
For every `κ : ℝ`, `n : ℕ`, `I : Set ℝ`, and `f : ℝ → ℝ`,
`modelMeasure κ n (ZRawType n I f)` equals the exact Cauchy product of `roughPartMass` and
`signedRoughPartMass` over `d ∈ [0, n]` with `(d : ℝ) / n ∈ I`. -/
theorem modelMeasure_ZRawType_eq_cauchy_product (κ : ℝ) (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) :
    modelMeasure κ n (ZRawType n I f) =
      (n : ℝ) * ∑ d ∈ Finset.range (n + 1),
        (if (d : ℝ) / (n : ℝ) ∈ I then f ((d : ℝ) / (n : ℝ)) else 0) *
          roughPartMass (roughCutoff κ n) d * signedRoughPartMass (roughCutoff κ n) (n - d) := by
  unfold modelMeasure ZRawType Char3ClosureAssembly.ZRaw
  simp_rw [lambdaWeight_eq_mul_partWeightRaw, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have hcongr :
      (∑ m ∈ roughPartitions n (roughCutoff κ n), partWeightRaw m.parts *
          ∑ s : Finset ↥(partLabels m.parts),
            if mass (partWeight n m.parts) s ∈ I then
              f (mass (partWeight n m.parts) s) * mobiusSign sᶜ
            else 0) =
      (∑ m ∈ roughPartitions n (roughCutoff κ n), partWeightRaw m.parts *
          ∑ s : Finset ↥(partLabels m.parts),
            (if ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∈ I then
              f (((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ)) else 0) * mobiusSign sᶜ) := by
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    have hmass : mass (partWeight n m.parts) s = ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass partWeight
      rw [← Finset.sum_div, Nat.cast_sum]
    rw [hmass]
    split_ifs <;> ring
  rw [hcongr]
  have hcp := roughPartitions_subset_cauchy_product n (roughCutoff κ n)
    (fun d => if (d : ℝ) / (n : ℝ) ∈ I then f ((d : ℝ) / (n : ℝ)) else 0)
  rw [hcp]
  refine Finset.sum_congr rfl fun d _ => by ring

/-- Exact discrete inverse convolution `P_y * S_y = δ₀`. -/
theorem conv_rough_signedRough_eq_delta (y n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), roughPartMass y d * signedRoughPartMass y (n - d)) =
      if n = 0 then 1 else 0 := by
  have h := roughPartitions_subset_cauchy_product n y (fun _ => 1)
  simp only [one_mul] at h
  rw [← h]
  have hinner : ∀ m ∈ roughPartitions n y,
      (∑ s : Finset ↥(partLabels m.parts), mobiusSign sᶜ) = if n = 0 then 1 else 0 := by
    intro m _
    let e : Finset ↥(partLabels m.parts) ≃ Finset ↥(partLabels m.parts) :=
      ⟨compl, compl, compl_compl, compl_compl⟩
    rw [← e.sum_comp]
    have hcompl : (∑ i : Finset ↥(partLabels m.parts), mobiusSign (e i)ᶜ) =
        ∑ t : Finset ↥(partLabels m.parts), (-1 : ℝ) ^ t.card :=
      Finset.sum_congr rfl fun t _ => by simp [e, mobiusSign]
    rw [hcompl]
    have hsum : (∑ t : Finset ↥(partLabels m.parts), (-1 : ℝ) ^ t.card) =
        if (Finset.univ : Finset ↥(partLabels m.parts)) = ∅ then 1 else 0 := by
      by_cases hemp : (Finset.univ : Finset ↥(partLabels m.parts)) = ∅
      · rw [ite_eq_left hemp]
        have hsub : (Finset.univ : Finset (Finset ↥(partLabels m.parts))) = {∅} := by
          ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Finset.subset_empty.mp (hemp ▸ Finset.subset_univ t)
        rw [hsub, Finset.sum_singleton]; simp
      · rw [ite_eq_right hemp]
        obtain ⟨a, _⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have h1 : (∑ t : Finset ↥(partLabels m.parts), (-1 : ℝ) ^ t.card) =
            (∑ t ∈ (Finset.univ : Finset (Finset ↥(partLabels m.parts))).filter (fun t => a ∈ t),
              (-1 : ℝ) ^ t.card) +
            (∑ t ∈ (Finset.univ : Finset (Finset ↥(partLabels m.parts))).filter (fun t => a ∉ t),
              (-1 : ℝ) ^ t.card) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [h1]
        have hneg :
            (∑ t ∈ (Finset.univ : Finset (Finset ↥(partLabels m.parts))).filter (fun t => a ∈ t),
              (-1 : ℝ) ^ t.card) =
            -(∑ t ∈ (Finset.univ : Finset (Finset ↥(partLabels m.parts))).filter (fun t => a ∉ t),
              (-1 : ℝ) ^ t.card) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun t _ => t.erase a) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase a t⟩
          · intro t₁ ht₁ t₂ ht₂ hEq
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
          · intro t ht
            have ha := (Finset.mem_filter.mp ht).2
            exact ⟨insert a t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self a t⟩,
              Finset.erase_insert ha⟩
          · intro t ht
            have ha := (Finset.mem_filter.mp ht).2
            have hc : t.card = (t.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
            rw [hc, pow_succ]; ring
        linarith
    have hemp_iff : (Finset.univ : Finset ↥(partLabels m.parts)) = ∅ ↔ n = 0 := by
      rw [← Finset.card_eq_zero, Finset.card_univ, Fintype.card_coe, card_partLabels,
        Multiset.card_eq_zero]
      constructor
      · intro h0; rw [← m.parts_sum, h0, Multiset.sum_zero]
      · rintro rfl; exact partition_zero_parts m
    rw [hsum]
    exact if_congr hemp_iff rfl rfl
  have hsumEq : (∑ m ∈ roughPartitions n y, partWeightRaw m.parts * ∑ s : Finset ↥(partLabels m.parts), mobiusSign sᶜ) =
      ∑ m ∈ roughPartitions n y, partWeightRaw m.parts * (if n = 0 then 1 else 0) :=
    Finset.sum_congr rfl fun m hm => by rw [hinner m hm]
  rw [hsumEq]
  by_cases hn : n = 0
  · subst hn
    simp only [ite_true, mul_one]
    exact partMass_zero (fun j => y < j)
  · simp [hn]

/-- Exact discrete cumulative identity `A_y(n) = ∑_{k=0}^n S_y(k)`. -/
theorem smoothPartMass_eq_sum_signedRoughPartMass (y n : ℕ) :
    smoothPartMass y n = ∑ k ∈ Finset.range (n + 1), signedRoughPartMass y k := by
  calc
    smoothPartMass y n
        = ∑ k ∈ Finset.range (n + 1), smoothPartMass y k * (if n - k = 0 then 1 else 0) := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro k hk hne
            have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [ite_eq_right (by omega), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
    _ = ∑ k ∈ Finset.range (n + 1),
          smoothPartMass y k *
            ∑ j ∈ Finset.range (n - k + 1), roughPartMass y j * signedRoughPartMass y (n - k - j) := by
          refine Finset.sum_congr rfl fun k _ => congrArg _ (conv_rough_signedRough_eq_delta y (n - k)).symm
    _ = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
          smoothPartMass y k * roughPartMass y j * signedRoughPartMass y (n - k - j) := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ r ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (r + 1), smoothPartMass y k * roughPartMass y (r - k)) *
            signedRoughPartMass y (n - r) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_sigma' (s := Finset.range (n + 1))
                (t := fun k => Finset.range (n - k + 1))
                (f := fun k j => smoothPartMass y k * roughPartMass y j * signedRoughPartMass y (n - k - j)),
              Finset.sum_sigma' (s := Finset.range (n + 1))
                (t := fun r => Finset.range (r + 1))
                (f := fun r k => smoothPartMass y k * roughPartMass y (r - k) * signedRoughPartMass y (n - r))]
          refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro p hp
            have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
            have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
            exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_range.mpr (by dsimp only; omega)⟩
          · intro p₁ _ p₂ _ hEq
            have ha : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst hEq
            have hb : p₁.1 = p₂.1 := by
              have := congrArg Sigma.snd hEq; exact this
            exact Sigma.ext hb (by
              have : p₁.2 = p₂.2 := by omega
              exact heq_of_eq this)
          · intro q hq
            rcases q with ⟨r, k⟩
            have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hq).1)
            have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hq).2)
            dsimp only at hr hk
            refine ⟨⟨k, r - k⟩,
              Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
            exact Sigma.ext (by dsimp only; omega) (by simp)
          · intro p _
            congr 1
            · rw [Nat.add_sub_cancel_left]
            · rw [Nat.sub_sub]
    _ = ∑ r ∈ Finset.range (n + 1), signedRoughPartMass y (n - r) := by
          refine Finset.sum_congr rfl fun r _ => by rw [conv_smooth_rough_eq_one, one_mul]
    _ = ∑ k ∈ Finset.range (n + 1), signedRoughPartMass y k := by
          refine Finset.sum_bij (fun r _ => n - r) ?_ ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
          · intro r₁ hr₁ r₂ hr₂ hEq
            have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂; omega
          · intro k hk
            have hk' := Finset.mem_range.mp hk
            exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl

/-- Exact difference relation `S_y(l) = A_y(l) - A_y(l - 1)` for every `l ≥ 1`. -/
theorem signedRoughPartMass_eq_sub_smoothPartMass {y l : ℕ} (hl : 1 ≤ l) :
    signedRoughPartMass y l = smoothPartMass y l - smoothPartMass y (l - 1) := by
  have h1 := smoothPartMass_eq_sum_signedRoughPartMass y l
  have h2 := smoothPartMass_eq_sum_signedRoughPartMass y (l - 1)
  have hsucc : l - 1 + 1 = l := Nat.sub_add_cancel hl
  rw [Finset.sum_range_succ, ← hsucc, ← h2] at h1
  rw [hsucc] at h1
  linarith

/-- Exact Dickman–Buchstab recurrence `l * (A_y(l) - A_y(l - 1)) = -A_y(l - y - 1)` for `l > y`. -/
theorem smoothPartMass_dickman_recurrence {y l : ℕ} (hl : y < l) :
    (l : ℝ) * (smoothPartMass y l - smoothPartMass y (l - 1)) =
      -smoothPartMass y (l - y - 1) := by
  have h1 := mul_partMass_eq_sum (fun j => j ≤ y) l
  have h2 := mul_partMass_eq_sum (fun j => j ≤ y) (l - 1)
  change (l : ℝ) * smoothPartMass y l =
    ∑ j ∈ Finset.Icc 1 l, if j ≤ y then smoothPartMass y (l - j) else 0 at h1
  change ((l - 1 : ℕ) : ℝ) * smoothPartMass y (l - 1) =
    ∑ j ∈ Finset.Icc 1 (l - 1), if j ≤ y then smoothPartMass y (l - 1 - j) else 0 at h2
  have hf1 : (Finset.Icc 1 l).filter (fun j => j ≤ y) = Finset.Icc 1 y := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hf2 : (Finset.Icc 1 (l - 1)).filter (fun j => j ≤ y) = Finset.Icc 1 y := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hf1] at h1
  rw [← Finset.sum_filter, hf2] at h2
  have htel :
      (∑ j ∈ Finset.Icc 1 y, smoothPartMass y (l - j)) -
        (∑ j ∈ Finset.Icc 1 y, smoothPartMass y (l - 1 - j)) =
      smoothPartMass y (l - 1) - smoothPartMass y (l - y - 1) := by
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp
    · have hS1 : Finset.Icc 1 y = insert 1 (Finset.Icc 2 y) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hS2 : Finset.Icc 1 y = insert y (Finset.Icc 1 (y - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hL : (∑ j ∈ Finset.Icc 1 y, smoothPartMass y (l - j)) =
          smoothPartMass y (l - 1) + ∑ j ∈ Finset.Icc 2 y, smoothPartMass y (l - j) := by
        rw [hS1, Finset.sum_insert (by simp)]
      have hR : (∑ j ∈ Finset.Icc 1 y, smoothPartMass y (l - 1 - j)) =
          smoothPartMass y (l - 1 - y) + ∑ j ∈ Finset.Icc 1 (y - 1), smoothPartMass y (l - 1 - j) := by
        rw [hS2, Finset.sum_insert (by simp; omega)]
      rw [hL, hR]
      have hshift :
          (∑ j ∈ Finset.Icc 2 y, smoothPartMass y (l - j)) =
            ∑ j ∈ Finset.Icc 1 (y - 1), smoothPartMass y (l - 1 - j) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega)
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂; omega
        · intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj; congr 1; have := Finset.mem_Icc.mp hj; omega
      rw [hshift, show l - 1 - y = l - y - 1 by omega]
      ring
  have hlcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hlcast] at h2
  linarith

/-- For `l ≤ y`, `A_y(l) = 1`. -/
theorem smoothPartMass_eq_one_of_le {y l : ℕ} (hle : l ≤ y) :
    smoothPartMass y l = 1 := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact partMass_zero _
    · have hrec := mul_partMass_eq_sum (fun j => j ≤ y) l
      change (l : ℝ) * smoothPartMass y l =
        ∑ j ∈ Finset.Icc 1 l, if j ≤ y then smoothPartMass y (l - j) else 0 at hrec
      have hsum : (∑ j ∈ Finset.Icc 1 l, if j ≤ y then smoothPartMass y (l - j) else 0) = (l : ℝ) := by
        have h1 : ∀ j ∈ Finset.Icc 1 l,
            (if j ≤ y then smoothPartMass y (l - j) else 0) = 1 := fun j hj => by
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hjl := (Finset.mem_Icc.mp hj).2
          rw [ite_eq_left (by omega)]
          exact ih (l - j) (by omega) (by omega)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact_mod_cast (show l + 1 - 1 = l by omega)
      rw [hsum] at hrec
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hl.ne') (by rw [hrec, mul_one])

/-- `smoothPartMass y` is antitone (`A_y(l₂) ≤ A_y(l₁)` for `l₁ ≤ l₂`). -/
theorem smoothPartMass_antitone (y : ℕ) : Antitone (smoothPartMass y) := by
  refine antitone_nat_of_succ_le fun l => ?_
  by_cases hl : l + 1 ≤ y
  · rw [smoothPartMass_eq_one_of_le hl, smoothPartMass_eq_one_of_le (by omega)]
  · have hrec := smoothPartMass_dickman_recurrence (y := y) (l := l + 1) (by omega)
    have hnonneg : 0 ≤ smoothPartMass y (l + 1 - y - 1) := partMass_nonneg _ _
    have hpos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    simp only [Nat.add_sub_cancel] at hrec
    nlinarith

/-- **Super-Exponential Dickman Factorial Decay**:
For `1 ≤ y` and every `k, l : ℕ` with `k * y ≤ l`, `(k! : ℝ) * A_y(l) ≤ 1`. -/
theorem factorial_mul_smoothPartMass_le_one {y : ℕ} (hy : 1 ≤ y) (k : ℕ) :
    ∀ l : ℕ, k * y ≤ l → (Nat.factorial k : ℝ) * smoothPartMass y l ≤ 1 := by
  induction k with
  | zero =>
    intro l _
    have h0 : smoothPartMass y 0 = 1 := partMass_zero _
    simpa [h0] using smoothPartMass_antitone y (Nat.zero_le l)
  | succ k ih =>
    intro l hl
    have hyl : y ≤ l := by nlinarith
    have hrec := mul_partMass_eq_sum (fun j => j ≤ y) l
    change (l : ℝ) * smoothPartMass y l =
      ∑ j ∈ Finset.Icc 1 l, if j ≤ y then smoothPartMass y (l - j) else 0 at hrec
    have hf : (Finset.Icc 1 l).filter (fun j => j ≤ y) = Finset.Icc 1 y := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hf] at hrec
    have hstep : (l : ℝ) * smoothPartMass y l ≤ (y : ℝ) * smoothPartMass y (l - y) := by
      rw [hrec]
      calc
        (∑ j ∈ Finset.Icc 1 y, smoothPartMass y (l - j))
            ≤ ∑ _j ∈ Finset.Icc 1 y, smoothPartMass y (l - y) := by
              refine Finset.sum_le_sum fun j hj => ?_
              exact smoothPartMass_antitone y (by have := (Finset.mem_Icc.mp hj).2; omega)
        _ = (y : ℝ) * smoothPartMass y (l - y) := by
              rw [Finset.sum_const, Nat.card_Icc, show y + 1 - 1 = y by omega, nsmul_eq_mul]
    have hky : (k + 1 : ℝ) * (y : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hA0 : 0 ≤ smoothPartMass y l := partMass_nonneg _ _
    have h1 : (k + 1 : ℝ) * (y : ℝ) * smoothPartMass y l ≤ (y : ℝ) * smoothPartMass y (l - y) :=
      (mul_le_mul_of_nonneg_right hky hA0).trans hstep
    have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
    have h2 : ((k + 1 : ℕ) : ℝ) * smoothPartMass y l ≤ smoothPartMass y (l - y) := by
      push_cast; nlinarith
    have hih := ih (l - y) (by
      have : (k + 1) * y = k * y + y := by ring
      omega)
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hfac]
    calc
      ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) * smoothPartMass y l
          = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * smoothPartMass y l) := by ring
      _ ≤ (Nat.factorial k : ℝ) * smoothPartMass y (l - y) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 := hih

/-- Sharp upper bound on `|S_y(l)|` for all `l ≥ 1` and `1 ≤ y`:
`|S_y(l)| = 0` for `l ≤ y`, and `(l : ℝ) * (k! : ℝ) * |S_y(l)| ≤ 1` whenever `k * y + y + 1 ≤ l`. -/
theorem abs_signedRoughPartMass_le {y l k : ℕ} (hy : 1 ≤ y) (hl : 1 ≤ l)
    (hk : k * y + y + 1 ≤ l) :
    |signedRoughPartMass y l| ≤ 1 / ((l : ℝ) * (Nat.factorial k : ℝ)) := by
  have hyl : y < l := by omega
  rw [signedRoughPartMass_eq_sub_smoothPartMass hl]
  have hrec := smoothPartMass_dickman_recurrence hyl
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hA0 : 0 ≤ smoothPartMass y (l - y - 1) := partMass_nonneg _ _
  have hsub_eq : smoothPartMass y l - smoothPartMass y (l - 1) =
      -smoothPartMass y (l - y - 1) / (l : ℝ) := by
    rw [eq_div_iff hlpos.ne', mul_comm]; exact hrec
  rw [hsub_eq, neg_div, abs_neg, abs_of_nonneg (div_nonneg hA0 hlpos.le)]
  have hfac := factorial_mul_smoothPartMass_le_one hy k (l - y - 1) (by omega)
  have hfpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_div_iff₀ hlpos (mul_pos hlpos hfpos)]
  nlinarith

/-- **Unconditional Uniform Vanishing of `modelMeasure κ n (ZRawType n I f)`**:
Whenever `I ⊆ [uLo, uHi]` with `uHi ≤ 1 - δ` (`δ > 0`) and `|f| ≤ 1` on `I`,
`modelMeasure κ n (ZRawType n I f)` vanishes uniformly as `κ → 0`, `n → ∞`. -/
theorem modelMeasure_ZRawType_vanishes {F : Type*} [Field F] [Fintype F]
    {uLo uHi δ : ℚ} (hδ : 0 < δ) (huHi : uHi ≤ 1 - δ) (I : Set ℝ) (f : ℝ → ℝ)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hf : ∀ t ∈ I, |f t| ≤ 1) :
    VanishesUniformly (F := F) (fun κ n _ _ => modelMeasure κ n (ZRawType n I f)) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have huHiR : (uHi : ℝ) ≤ 1 - (δ : ℝ) := by exact_mod_cast huHi
  intro ε hε
  -- For `0 < κ ≤ min (δ / 16) (δ^2 * ε / 64)`, take `k = ⌊δ / (2 κ)⌋ - 2 ≥ 3`,
  -- giving `|modelMeasure| ≤ (2 / (δ * κ)) / (k * (k - 1)) ≤ 32 * κ / δ^2 ≤ ε`.
  let κ₀ : ℝ := min (min (1 / 2) ((δ : ℝ) / 16)) ((δ : ℝ) ^ 3 * ε / 64)
  have hκ₀ : 0 < κ₀ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_d16 : κ ≤ (δ : ℝ) / 16 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_eps : κ ≤ (δ : ℝ) ^ 3 * ε / 64 := hκle.trans (min_le_right _ _)
  let N₀ : ℕ := max 4 (Nat.ceil (4 / κ))
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn _ _ _ => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < n := by omega
  have hn_ge : 4 / κ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 (Nat.ceil (4 / κ))).trans hn)
  have hκn_ge4 : 4 ≤ κ * (n : ℝ) := by
    have := (div_le_iff₀ hκpos).mp hn_ge; linarith
  have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) :=
    roughCutoff_eq_floor (by linarith) hn_pos
  set y := roughCutoff κ n
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := by
    rw [hy_eq]; exact Nat.floor_le (by positivity)
  have hy_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by
    rw [hy_eq]; exact Nat.lt_floor_add_one _
  have hy_ge3 : 3 ≤ y := by
    have h4 : (3 : ℝ) < (y : ℝ) := by linarith
    exact_mod_cast h4.le
  have hy1 : 1 ≤ y := by omega
  -- Define `k := Nat.floor ((δ : ℝ) / (2 * κ)) - 2`.
  let k : ℕ := Nat.floor ((δ : ℝ) / (2 * κ)) - 2
  have hfl_ge8 : 8 ≤ Nat.floor ((δ : ℝ) / (2 * κ)) := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast; linarith
  have hk_ge6 : 6 ≤ k := by dsimp only [k]; omega
  have hk_le : (k : ℝ) ≤ (δ : ℝ) / (2 * κ) - 2 := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : 2 ≤ Nat.floor ((δ : ℝ) / (2 * κ)))]
    have := Nat.floor_le (show 0 ≤ (δ : ℝ) / (2 * κ) by positivity)
    push_cast; linarith
  have hk_ge : (δ : ℝ) / (4 * κ) ≤ (k : ℝ) := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : 2 ≤ Nat.floor ((δ : ℝ) / (2 * κ)))]
    have hlt := Nat.sub_one_lt_floor ((δ : ℝ) / (2 * κ))
    have h3 : (3 : ℝ) ≤ (δ : ℝ) / (4 * κ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hsplit : (δ : ℝ) / (2 * κ) = (δ : ℝ) / (4 * κ) + (δ : ℝ) / (4 * κ) := by field_simp; ring
    push_cast; linarith
  have hfac_ge : (k : ℝ) * ((k : ℝ) - 1) ≤ (Nat.factorial k : ℝ) := by
    have hnat : k * (k - 1) ≤ Nat.factorial k := by
      have hk2 : 2 ≤ k := by omega
      have h1 : Nat.factorial k = k * Nat.factorial (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel (by omega)]
      have h2 : Nat.factorial (k - 1) = (k - 1) * Nat.factorial (k - 2) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]
        rw [show k - 2 + 1 = k - 1 by omega]
      have h3 : 1 ≤ Nat.factorial (k - 2) := Nat.factorial_pos _
      rw [h1, h2, ← mul_assoc]
      exact Nat.le_mul_of_pos_right _ h3
    have hcast : ((k * (k - 1) : ℕ) : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
    exact hcast
  -- Bound every surviving term in `modelMeasure_ZRawType_eq_cauchy_product`.
  change |modelMeasure κ n (ZRawType n I f)| ≤ ε
  rw [modelMeasure_ZRawType_eq_cauchy_product]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hterm : ∀ d ∈ Finset.range (n + 1),
      |(if (d : ℝ) / (n : ℝ) ∈ I then f ((d : ℝ) / (n : ℝ)) else 0) *
          roughPartMass y d * signedRoughPartMass y (n - d)| ≤
        roughPartMass y d / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ)) := by
    intro d hd
    have hd_le : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    by_cases hmem : (d : ℝ) / (n : ℝ) ∈ I
    · rw [ite_eq_left hmem, abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ roughPartMass y d from partMass_nonneg _ d)]
      have hdu : (d : ℝ) / (n : ℝ) ≤ 1 - (δ : ℝ) := (hI _ hmem).2.trans huHiR
      have hdn : (δ : ℝ) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
        have h1 : (d : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) := (div_le_iff₀ hnR).mp hdu
        rw [Nat.cast_sub hd_le]
        nlinarith
      have hl_ge1 : 1 ≤ n - d := by
        have h1 : (0 : ℝ) < ((n - d : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hδR hnR) hdn
        exact_mod_cast h1
      have hky_le : k * y + y + 1 ≤ n - d := by
        have hR : ((k * y + y + 1 : ℕ) : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
          push_cast
          have h1 : ((k : ℝ) + 1) * (y : ℝ) ≤ ((δ : ℝ) / (2 * κ) - 1) * (κ * (n : ℝ)) :=
            mul_le_mul (by linarith) hy_le (Nat.cast_nonneg y) (by
              have : (1 : ℝ) ≤ (δ : ℝ) / (2 * κ) := by rw [le_div_iff₀ (by positivity)]; linarith
              linarith)
          have h2 : ((δ : ℝ) / (2 * κ) - 1) * (κ * (n : ℝ)) =
              ((δ : ℝ) / 2 - κ) * (n : ℝ) := by field_simp [hκpos.ne']
          have h3 : (1 : ℝ) ≤ ((δ : ℝ) / 2) * (n : ℝ) := by
            have : 4 ≤ κ * (n : ℝ) := hκn_ge4
            nlinarith
          nlinarith
        exact_mod_cast hR
      have hS := abs_signedRoughPartMass_le hy1 hl_ge1 hky_le
      have hf1 : |f ((d : ℝ) / (n : ℝ))| ≤ 1 := hf _ hmem
      have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hP0 : 0 ≤ roughPartMass y d := partMass_nonneg _ d
      have hS' : |signedRoughPartMass y (n - d)| ≤ 1 / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ)) :=
        hS.trans (div_le_div_of_nonneg_left zero_le_one (mul_pos (mul_pos hδR hnR) hfacpos)
          (mul_le_mul_of_nonneg_right hdn hfacpos.le))
      calc
        |f ((d : ℝ) / (n : ℝ))| * roughPartMass y d * |signedRoughPartMass y (n - d)|
            ≤ 1 * roughPartMass y d * (1 / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ))) := by
              gcongr
        _ = roughPartMass y d / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ)) := by ring
    · rw [ite_eq_right hmem, zero_mul, zero_mul, abs_zero]
      have : 0 ≤ roughPartMass y d := partMass_nonneg _ d
      positivity
  have hsum_P := sum_roughPartMass_le y n
  have hP_le : 1 + (n : ℝ) / ((y : ℝ) + 1) ≤ 2 / κ := by
    have hdiv : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
      rw [div_le_div_iff₀ (by positivity) hκpos]
      nlinarith
    have h1 : (1 : ℝ) ≤ 1 / κ := by rw [le_div_iff₀ hκpos]; linarith
    have h2 : 1 / κ + 1 / κ = 2 / κ := by ring
    linarith
  have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge6
    linarith
  have hfac_ge2 : (δ : ℝ) ^ 2 / (32 * κ ^ 2) ≤ (Nat.factorial k : ℝ) := by
    have hk_sq : (δ : ℝ) ^ 2 / (16 * κ ^ 2) ≤ (k : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hk_ge 2
      rw [div_pow, mul_pow] at this
      linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
    calc
      (δ : ℝ) ^ 2 / (32 * κ ^ 2) = ((δ : ℝ) ^ 2 / (16 * κ ^ 2)) / 2 := by ring
      _ ≤ (k : ℝ) ^ 2 / 2 := by linarith
      _ = (k : ℝ) * ((k : ℝ) / 2) := by ring
      _ ≤ (k : ℝ) * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_left hk_half (Nat.cast_nonneg k)
      _ ≤ (Nat.factorial k : ℝ) := hfac_ge
  rw [abs_mul, abs_of_pos hnR]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc
    (n : ℝ) * |∑ d ∈ Finset.range (n + 1),
        (if (d : ℝ) / (n : ℝ) ∈ I then f ((d : ℝ) / (n : ℝ)) else 0) *
          roughPartMass y d * signedRoughPartMass y (n - d)|
        ≤ (n : ℝ) * ∑ d ∈ Finset.range (n + 1),
            roughPartMass y d / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hnR.le
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = (∑ d ∈ Finset.range (n + 1), roughPartMass y d) / ((δ : ℝ) * (Nat.factorial k : ℝ)) := by
          rw [← Finset.sum_div]
          field_simp [hnR.ne', hδR.ne', hfacpos.ne']
    _ ≤ (2 / κ) / ((δ : ℝ) * ((δ : ℝ) ^ 2 / (32 * κ ^ 2))) := by
          refine div_le_div₀ (by positivity) (hsum_P.trans hP_le) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hfac_ge2 hδR.le
    _ = 64 * κ / (δ : ℝ) ^ 3 := by field_simp [hκpos.ne', hδR.ne']; ring
    _ ≤ ε := by
          rw [div_le_iff₀ (pow_pos hδR 3)]
          linarith

/-- Product of two `ZRawType` model expectations vanishes uniformly whenever both upper cutoffs
satisfy `uHi ≤ 1 - δ` and `vHi ≤ 1 - δ` (or either set `I, J` is empty). -/
theorem modelMeasure_ZRawType_prod_vanishes {F : Type*} [Field F] [Fintype F]
    {uLo uHi vLo vHi δ : ℚ} (hδ : 0 < δ) (I J : Set ℝ) (f g : ℝ → ℝ)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hJ : ∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ))
    (hf : ∀ t ∈ I, |f t| ≤ 1) (hg : ∀ t ∈ J, |g t| ≤ 1)
    (hM : ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
      0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 1 - u - v) :
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (ZRawType n I f) * modelMeasure κ n (ZRawType n J g)) := by
  by_cases hIne : I.Nonempty
  · by_cases hJne : J.Nonempty
    · obtain ⟨tI, htI⟩ := hIne
      obtain ⟨tJ, htJ⟩ := hJne
      have huLoLe : uLo ≤ uHi := by
        have h := (hI tI htI).1.trans (hI tI htI).2
        exact_mod_cast h
      have hvLoLe : vLo ≤ vHi := by
        have h := (hJ tJ htJ).1.trans (hJ tJ htJ).2
        exact_mod_cast h
      have hM_hi := hM uHi vHi huLoLe le_rfl hvLoLe le_rfl
      have h1 := modelMeasure_ZRawType_vanishes (F := F) hδ (by linarith : uHi ≤ 1 - δ) I f hI hf
      have h2 := modelMeasure_ZRawType_vanishes (F := F) hδ (by linarith : vHi ≤ 1 - δ) J g hJ hg
      intro ε hε
      obtain ⟨κ₁, hκ₁, H₁⟩ := h1 (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
      obtain ⟨κ₂, hκ₂, H₂⟩ := h2 (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
      refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκpos hκle => ?_⟩
      filter_upwards [H₁ κ hκpos (hκle.trans (min_le_left _ _)),
        H₂ κ hκpos (hκle.trans (min_le_right _ _))] with n h1n h2n slope h hh
      rw [abs_mul]
      calc
        |modelMeasure κ n (ZRawType n I f)| * |modelMeasure κ n (ZRawType n J g)|
            ≤ Real.sqrt ε * Real.sqrt ε :=
              mul_le_mul (h1n slope h hh) (h2n slope h hh) (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = ε := Real.mul_self_sqrt hε.le
    · rw [Set.not_nonempty_iff_eq_empty] at hJne
      subst hJne
      intro ε hε
      refine ⟨1, zero_lt_one, fun κ _ _ => Filter.Eventually.of_forall fun n _ _ _ => ?_⟩
      have hz : modelMeasure κ n (ZRawType n ∅ g) = 0 := by
        unfold modelMeasure ZRawType Char3ClosureAssembly.ZRaw
        simp
      change |modelMeasure κ n (ZRawType n I f) * modelMeasure κ n (ZRawType n ∅ g)| ≤ ε
      rw [hz, mul_zero, abs_zero]
      exact hε.le
  · rw [Set.not_nonempty_iff_eq_empty] at hIne
    subst hIne
    intro ε hε
    refine ⟨1, zero_lt_one, fun κ _ _ => Filter.Eventually.of_forall fun n _ _ _ => ?_⟩
    have hz : modelMeasure κ n (ZRawType n ∅ f) = 0 := by
      unfold modelMeasure ZRawType Char3ClosureAssembly.ZRaw
      simp
    change |modelMeasure κ n (ZRawType n ∅ f) * modelMeasure κ n (ZRawType n J g)| ≤ ε
    rw [hz, zero_mul, abs_zero]
    exact hε.le

end ModelMeasureDecay

/-! ## Section 2: Concrete Divisor-Row Expansion, Mertens Upper Bound, Non-Squarefree Tail,
Affine Swap, and Unconditional Near-Diagonal Elimination -/

section ConcreteDivisorRowReduction

variable {F : Type*} [Field F] [Fintype F]

/-! ### 2.1 Exact divisor-sum representation of `ZRawType` on `Rough F n y` -/

/-- Exact subset-complement transfer for `ZRaw` across a weight-preserving bijection `α ≃ β`. -/
theorem sum_ZRaw_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w₁ : α → ℝ) (w₂ : β → ℝ) (hw : ∀ a, w₁ a = w₂ (e a))
    (I : Set ℝ) (f : ℝ → ℝ) :
    (∑ s : Finset α, if mass w₁ s ∈ I then f (mass w₁ s) * mobiusSign sᶜ else 0) =
      ∑ t : Finset β, if mass w₂ t ∈ I then f (mass w₂ t) * mobiusSign tᶜ else 0 := by
  let E : Finset α ≃ Finset β := Equiv.finsetCongr e
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmass : mass w₂ (E s) = mass w₁ s := by
    unfold mass
    change (∑ b ∈ s.map e.toEmbedding, w₂ b) = ∑ a ∈ s, w₁ a
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => (hw a).symm
  have hcard : (E s)ᶜ.card = sᶜ.card := by
    have h1 : (E s).card = s.card := Finset.card_map _
    have h2 : Fintype.card β = Fintype.card α := (Fintype.card_congr e).symm
    rw [Finset.card_compl, Finset.card_compl, h1, h2]
  have hmob : mobiusSign (E s)ᶜ = mobiusSign sᶜ := by
    unfold mobiusSign; rw [hcard]
  rw [hmass, hmob]

/-- **Exact Divisor-Sum Representation of `ZRawType n I f` on `Rough F n y`**:
For every `n > 0` and every `X ∈ Rough F n y`, `ZRawType n I f (factorDegreeType X)` equals
`∑ E ∈ squarefreeRoughDivisors F y n, if E ∣ X ∧ deg(E)/n ∈ I then f(deg(E)/n) * μ(X / E) else 0`. -/
theorem ZRawType_eq_divisor_sum {n y : ℕ} (_hn : 0 < n) (I : Set ℝ) (f : ℝ → ℝ)
    {X : F[X]} (hX : X ∈ Rough F n y) :
    ZRawType n I f (AsymmetricRough.factorDegreeType X) =
      ∑ E ∈ squarefreeRoughDivisors F y n,
        if E ∣ X ∧ (E.natDegree : ℝ) / (n : ℝ) ∈ I then
          f ((E.natDegree : ℝ) / (n : ℝ)) * (moebius F (X / E) : ℝ)
        else 0 := by
  have hm := hX.1.1
  have hdegX : X.natDegree = n := hX.1.2
  have hsq := hX.2.1
  have hrough := ((AsymmetricRough.mem_rough_iff_factors n y).mp hX).2.2
  let wF : ↥(AsymmetricRough.factorSet X) → ℝ := fun p => (p.1.natDegree : ℝ) / (n : ℝ)
  have hstep1 :
      ZRawType n I f (AsymmetricRough.factorDegreeType X) =
        ∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ∈ I then f (mass wF s) * mobiusSign sᶜ else 0 := by
    unfold ZRawType Char3ClosureAssembly.ZRaw
    symm
    refine sum_ZRaw_equiv (factorSetEquivPartLabels hm hsq) wF
      (partWeight n (AsymmetricRough.factorDegreeType X)) (fun p => ?_) I f
    unfold wF partWeight
    rw [factorSetEquivPartLabels_degree hm hsq p]
  let liftSet : Finset ↥(AsymmetricRough.factorSet X) → Finset F[X] :=
    fun s => s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hstep2 :
      (∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ∈ I then f (mass wF s) * mobiusSign sᶜ else 0) =
        ∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ∈ I then
            f (((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ)) *
              (-1 : ℝ) ^ ((AsymmetricRough.factorSet X \ S).card)
          else 0 := by
    refine Finset.sum_nbij' liftSet
      (fun S => (AsymmetricRough.factorSet X).attach.filter fun p => p.1 ∈ S)
      (fun s _ => Finset.mem_powerset.mpr fun p hp => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
      (fun _ _ => Finset.mem_univ _)
      (fun s _ => by ext ⟨p, hp⟩; simp [liftSet])
      (fun S hS => by
        ext p
        simp only [liftSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨q, hq, hEq⟩ => hEq ▸ hq, fun hp => ⟨⟨p, Finset.mem_powerset.mp hS hp⟩, hp, rfl⟩⟩)
      (fun s _ => ?_)
    have hmass : mass wF s = ((∑ p ∈ liftSet s, p.natDegree : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass wF liftSet
      rw [Finset.sum_map, Nat.cast_sum, Finset.sum_div]; rfl
    have hcard : sᶜ.card = (AsymmetricRough.factorSet X \ liftSet s).card := by
      have hsub : liftSet s ⊆ AsymmetricRough.factorSet X := fun p hp => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2
      have hdu := Finset.card_union_of_disjoint
        (s := AsymmetricRough.factorSet X \ liftSet s) (t := liftSet s) disjoint_sdiff_self_left
      rw [Finset.sdiff_union_of_subset hsub, Finset.card_map] at hdu
      rw [Finset.card_compl, Fintype.card_coe]
      omega
    rw [hmass, mobiusSign, hcard]
  have hfs_prop : ∀ p ∈ AsymmetricRough.factorSet X, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hm.ne_zero).mp hp; ⟨h.1, h.2.1⟩
  have hnorm_sub : ∀ U : Finset F[X], U ⊆ AsymmetricRough.factorSet X →
      normalizedFactors (factorProduct U) = U.val := fun U hU => by
    have hU' : ∀ p ∈ U, Irreducible p ∧ p.Monic := fun p hp => hfs_prop p (hU hp)
    rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
      normalizedFactors_prod_eq _ (fun p hp => (hU' p hp).1)]
    calc
      U.val.map normalize = U.val.map id :=
        Multiset.map_congr rfl fun p hp => (hU' p hp).2.normalize_eq_self
      _ = U.val := Multiset.map_id _
  have hfp_inj : Set.InjOn factorProduct ((AsymmetricRough.factorSet X).powerset : Set (Finset F[X])) := by
    intro S hS T hT hEq
    apply Finset.val_injective
    rw [← hnorm_sub S (Finset.mem_powerset.mp hS), ← hnorm_sub T (Finset.mem_powerset.mp hT), hEq]
  have hstep3 :
      (∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ∈ I then
            f (((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ)) *
              (-1 : ℝ) ^ ((AsymmetricRough.factorSet X \ S).card)
          else 0) =
        ∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ∈ I then
            f ((E.natDegree : ℝ) / (n : ℝ)) * (moebius F (X / E) : ℝ)
          else 0 := by
    have himg : squarefreeMonicDivisors X =
        (AsymmetricRough.factorSet X).powerset.image factorProduct := rfl
    rw [himg, Finset.sum_image hfp_inj]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' := Finset.mem_powerset.mp hS
    have hSm : ∀ p ∈ S, p.Monic := fun p hp => (hfs_prop p (hS' hp)).2
    have hCm : ∀ p ∈ AsymmetricRough.factorSet X \ S, p.Monic :=
      fun p hp => (hfs_prop p (Finset.sdiff_subset hp)).2
    have hdeg : (factorProduct S).natDegree = ∑ p ∈ S, p.natDegree :=
      natDegree_prod_of_monic S id hSm
    have hprod_split : factorProduct S * factorProduct (AsymmetricRough.factorSet X \ S) = X := by
      unfold factorProduct
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS']
      exact prod_factorSet_eq hm hsq
    have hEne : factorProduct S ≠ 0 := (monic_prod_of_monic S id hSm).ne_zero
    have hdiv_eq : X / factorProduct S = factorProduct (AsymmetricRough.factorSet X \ S) := by
      apply mul_left_cancel₀ hEne
      have hdvd : factorProduct S ∣ X := ⟨factorProduct (AsymmetricRough.factorSet X \ S), hprod_split.symm⟩
      rw [EuclideanDomain.mul_div_cancel' hEne hdvd, hprod_split]
    have hCnorm := hnorm_sub (AsymmetricRough.factorSet X \ S) Finset.sdiff_subset
    have hCsq : Squarefree (factorProduct (AsymmetricRough.factorSet X \ S)) :=
      (squarefree_iff_nodup_normalizedFactors (monic_prod_of_monic _ id hCm).ne_zero).mpr
        (hCnorm.symm ▸ (AsymmetricRough.factorSet X \ S).nodup)
    have hmobC : (moebius F (X / factorProduct S) : ℝ) =
        (-1 : ℝ) ^ (AsymmetricRough.factorSet X \ S).card := by
      rw [hdiv_eq]
      unfold moebius
      rw [hCsq.moebius_eq]
      have hcard : (UniqueFactorizationMonoid.factors (factorProduct (AsymmetricRough.factorSet X \ S))).card =
          (AsymmetricRough.factorSet X \ S).card := by
        simpa only [normalizedFactors, Multiset.card_map, Finset.card_def] using congrArg Multiset.card hCnorm
      rw [hcard]; push_cast; rfl
    rw [hdeg, hmobC]
  have hstep4 :
      (∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ∈ I then
            f ((E.natDegree : ℝ) / (n : ℝ)) * (moebius F (X / E) : ℝ)
          else 0) =
        ∑ E ∈ squarefreeRoughDivisors F y n,
          if E ∣ X ∧ (E.natDegree : ℝ) / (n : ℝ) ∈ I then
            f ((E.natDegree : ℝ) / (n : ℝ)) * (moebius F (X / E) : ℝ)
          else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext E
    simp only [Finset.mem_filter, mem_squarefreeMonicDivisors hsq, mem_squarefreeRoughDivisors]
    constructor
    · rintro ⟨⟨hEm, hEX⟩, hmemI⟩
      refine ⟨⟨hEm, hsq.squarefree_of_dvd hEX,
        hdegX ▸ natDegree_le_of_dvd hEX hm.ne_zero, fun π hπ => ?_⟩, hEX, hmemI⟩
      have hπf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hπ
      exact hrough π ((AsymmetricRough.mem_factorSet hm.ne_zero).mpr
        ⟨hπf.1, hπf.2.1, hπf.2.2.trans hEX⟩)
    · rintro ⟨⟨hEm, _, _, _⟩, hEX, hmemI⟩
      exact ⟨⟨hEm, hEX⟩, hmemI⟩
  rw [hstep1, hstep2, hstep3, hstep4]

/-! ### 2.2 Rough polynomial count bound `|Rough F d y| ≤ q^d / (y + 1)` and Mertens upper bound -/

/-- The finite set of `y`-rough squarefree monic polynomials of exact degree `d`. -/
def roughAtDeg (F : Type*) [Field F] [Fintype F] (d y : ℕ) : Finset F[X] :=
  (squarefreeRoughDivisors F y d).filter fun E => E.natDegree = d

theorem mem_roughAtDeg {d y : ℕ} {E : F[X]} :
    E ∈ roughAtDeg F d y ↔ E ∈ Rough F d y := by
  unfold roughAtDeg
  rw [Finset.mem_filter, mem_squarefreeRoughDivisors, AsymmetricRough.mem_rough_iff_factors]
  constructor
  · rintro ⟨⟨hm, hsq, _, hr⟩, hd⟩; exact ⟨⟨hm, hd⟩, hsq, hr⟩
  · rintro ⟨⟨hm, hd⟩, hsq, hr⟩; exact ⟨⟨hm, hsq, hd.le, hr⟩, hd⟩

theorem card_roughAtDeg_zero (y : ℕ) : (roughAtDeg F 0 y).card = 1 := by
  have hEq : roughAtDeg F 0 y = {1} := by
    ext E
    rw [mem_roughAtDeg, Finset.mem_singleton]
    constructor
    · intro hE; exact Polynomial.eq_one_of_monic_natDegree_zero hE.1.1 hE.1.2
    · rintro rfl
      refine ⟨⟨monic_one, natDegree_one⟩, squarefree_one, fun π hπ hdvd => ?_⟩
      exact absurd (isUnit_of_dvd_one hdvd) hπ.2.not_isUnit
  rw [hEq, Finset.card_singleton]

theorem card_roughAtDeg_eq_zero_of_le {d y : ℕ} (hd1 : 1 ≤ d) (hdy : d ≤ y) :
    (roughAtDeg F d y).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro E hE
  have hR := mem_roughAtDeg.mp hE
  have hnu : ¬ IsUnit E := fun hu => by
    have h0 : E.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have := hR.1.2; omega
  obtain ⟨π, hπi, hπE⟩ := WfDvdMonoid.exists_irreducible_factor hnu hR.1.1.ne_zero
  let π₀ := normalize π
  have hπ₀m : π₀.Monic := Polynomial.monic_normalize hπi.ne_zero
  have hπ₀i : Irreducible π₀ := (associated_normalize π).irreducible hπi
  have hπ₀E : π₀ ∣ E := (associated_normalize π).symm.dvd.trans hπE
  have hgt : y < π₀.natDegree := hR.2.2 π₀ ⟨hπ₀m, hπ₀i⟩ hπ₀E
  have hle : π₀.natDegree ≤ d := hR.1.2 ▸ natDegree_le_of_dvd hπ₀E hR.1.1.ne_zero
  omega

/-- **Exact Polynomial Rough-Density Upper Bound**:
For every `d ≥ 1` and `y : ℕ`, `|Rough F d y| ≤ q^d / (y + 1)`. -/
theorem card_roughAtDeg_le_div_succ (d y : ℕ) (hd : 1 ≤ d) :
    ((roughAtDeg F d y).card : ℝ) ≤ (Fintype.card F : ℝ) ^ d / ((y : ℝ) + 1) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hdy : d ≤ y
    · rw [card_roughAtDeg_eq_zero_of_le hd hdy, Nat.cast_zero]; positivity
    · have hyd : y + 1 ≤ d := by omega
      have hcount_nat :
          d * (roughAtDeg F d y).card ≤
            ∑ j ∈ Finset.Icc (y + 1) d, (Fintype.card F) ^ j * (roughAtDeg F (d - j) y).card := by
        have hLHS : d * (roughAtDeg F d y).card =
            ∑ E ∈ roughAtDeg F d y, ∑ π ∈ AsymmetricRough.factorSet E, π.natDegree := by
          have heach : ∀ E ∈ roughAtDeg F d y,
              (∑ π ∈ AsymmetricRough.factorSet E, π.natDegree) = d := fun E hE => by
            have hR := mem_roughAtDeg.mp hE
            have hmon : ∀ π ∈ AsymmetricRough.factorSet E, π.Monic := fun π hπ =>
              ((AsymmetricRough.mem_factorSet hR.1.1.ne_zero).mp hπ).2.1
            rw [← natDegree_prod_of_monic _ _ hmon, prod_factorSet_eq hR.1.1 hR.2.1, hR.1.2]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hLHS]
        have hswap :
            (∑ E ∈ roughAtDeg F d y, ∑ π ∈ AsymmetricRough.factorSet E, π.natDegree) =
              ∑ j ∈ Finset.Icc (y + 1) d,
                ∑ π ∈ primesAtDegree (F := F) j,
                  ∑ E ∈ (roughAtDeg F d y).filter (fun E => π ∣ E), j := by
          have h1 :
              (∑ E ∈ roughAtDeg F d y, ∑ π ∈ AsymmetricRough.factorSet E, π.natDegree) =
                ∑ E ∈ roughAtDeg F d y,
                  ∑ j ∈ Finset.Icc (y + 1) d,
                    ∑ π ∈ primesAtDegree (F := F) j, if π ∣ E then j else 0 := by
            refine Finset.sum_congr rfl fun E hE => ?_
            have hR := mem_roughAtDeg.mp hE
            have hdisj : (Finset.Icc (y + 1) d : Set ℕ).PairwiseDisjoint (primesAtDegree (F := F)) := by
              intro a _ b _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro π ha hb
              exact hne ((mem_primesAtDegree_iff.mp ha).2.1.symm.trans (mem_primesAtDegree_iff.mp hb).2.1)
            have hinner : ∀ j ∈ Finset.Icc (y + 1) d,
                (∑ π ∈ primesAtDegree (F := F) j, if π ∣ E then j else 0) =
                  ∑ π ∈ primesAtDegree (F := F) j, if π ∣ E then π.natDegree else 0 := fun j _ =>
              Finset.sum_congr rfl fun π hπ => by
                rw [(mem_primesAtDegree_iff.mp hπ).2.1]
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion hdisj, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext π
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, mem_primesAtDegree_iff,
              AsymmetricRough.mem_factorSet hR.1.1.ne_zero]
            constructor
            · rintro ⟨hπi, hπm, hπE⟩
              have hgt : y < π.natDegree := hR.2.2 π ⟨hπm, hπi⟩ hπE
              have hle : π.natDegree ≤ d := hR.1.2 ▸ natDegree_le_of_dvd hπE hR.1.1.ne_zero
              exact ⟨⟨π.natDegree, ⟨by omega, hle⟩, hπm, rfl, hπi⟩, hπE⟩
            · rintro ⟨⟨_, _, hπm, _, hπi⟩, hπE⟩
              exact ⟨hπi, hπm, hπE⟩
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π _ => by rw [Finset.sum_filter]
        rw [hswap]
        refine Finset.sum_le_sum fun j hj => ?_
        have hdiv_card : ∀ π ∈ primesAtDegree (F := F) j,
            ((roughAtDeg F d y).filter fun E => π ∣ E).card ≤ (roughAtDeg F (d - j) y).card := by
          intro π hπ
          obtain ⟨hπm, hπd, hπi⟩ := mem_primesAtDegree_iff.mp hπ
          refine Finset.card_le_card_of_injOn (fun E => E / π) ?_ ?_
          · intro E hE
            obtain ⟨hER, hπE⟩ := Finset.mem_filter.mp hE
            have hR := mem_roughAtDeg.mp hER
            have hmul : π * (E / π) = E := EuclideanDomain.mul_div_cancel' hπm.ne_zero hπE
            have hQm : (E / π).Monic := hπm.of_mul_monic_left (hmul.symm ▸ hR.1.1)
            have hQsq : Squarefree (E / π) := (hmul.symm ▸ hR.2.1).of_mul_right
            have hQdeg : (E / π).natDegree = d - j := by
              have hdEq := congrArg Polynomial.natDegree hmul
              rw [hπm.natDegree_mul hQm, hπd, hR.1.2] at hdEq; omega
            rw [Finset.mem_coe, mem_roughAtDeg]
            exact ⟨⟨hQm, hQdeg⟩, hQsq, fun ρ hρ hρQ =>
              hR.2.2 ρ hρ (hmul ▸ dvd_mul_of_dvd_right hρQ π)⟩
          · intro E₁ hE₁ E₂ hE₂ hEq
            dsimp only at hEq
            have h1 := (Finset.mem_filter.mp hE₁).2
            have h2 := (Finset.mem_filter.mp hE₂).2
            rw [← EuclideanDomain.mul_div_cancel' hπm.ne_zero h1,
              ← EuclideanDomain.mul_div_cancel' hπm.ne_zero h2, hEq]
        have hpcard : (primesAtDegree (F := F) j).card * j ≤ (Fintype.card F) ^ j := by
          have he : (primesAtDegree (F := F) j).card = Nat.card (P F j) := by
            let e : ↥(primesAtDegree (F := F) j) ≃ P F j :=
              { toFun := fun ⟨π, hπ⟩ =>
                  let h := mem_primesAtDegree_iff.mp hπ
                  ⟨π, ⟨h.1, h.2.1⟩, h.2.2⟩
                invFun := fun ⟨π, ⟨h1, h2⟩, h3⟩ => ⟨π, mem_primesAtDegree_iff.mpr ⟨h1, h2, h3⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            simpa only [Nat.card_eq_fintype_card (α := ↥(primesAtDegree (F := F) j)),
              Fintype.card_coe] using Nat.card_congr e
          rw [he]
          exact card_monic_primes_mul_degree_le (F := F) j (by have := (Finset.mem_Icc.mp hj).1; omega)
        calc
          (∑ π ∈ primesAtDegree (F := F) j,
              ∑ _E ∈ (roughAtDeg F d y).filter (fun E => π ∣ E), j)
              = ∑ π ∈ primesAtDegree (F := F) j,
                  ((roughAtDeg F d y).filter (fun E => π ∣ E)).card * j := by
                refine Finset.sum_congr rfl fun π _ => by simp
          _ ≤ ∑ _π ∈ primesAtDegree (F := F) j, (roughAtDeg F (d - j) y).card * j :=
                Finset.sum_le_sum fun π hπ => Nat.mul_le_mul_right j (hdiv_card π hπ)
          _ = ((primesAtDegree (F := F) j).card * j) * (roughAtDeg F (d - j) y).card := by
                rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ (Fintype.card F) ^ j * (roughAtDeg F (d - j) y).card :=
                Nat.mul_le_mul_right _ hpcard
      have hcountR : (d : ℝ) * ((roughAtDeg F d y).card : ℝ) ≤
          ∑ j ∈ Finset.Icc (y + 1) d, q ^ j * ((roughAtDeg F (d - j) y).card : ℝ) := by
        dsimp only [q]; exact_mod_cast hcount_nat
      have hsplit : Finset.Icc (y + 1) d = insert d (Finset.Icc (y + 1) (d - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Nat.sub_self, card_roughAtDeg_zero,
        Nat.cast_one, mul_one] at hcountR
      have hrest :
          (∑ j ∈ Finset.Icc (y + 1) (d - 1), q ^ j * ((roughAtDeg F (d - j) y).card : ℝ)) ≤
            ((d - 1 - y : ℕ) : ℝ) * (q ^ d / ((y : ℝ) + 1)) := by
        calc
          (∑ j ∈ Finset.Icc (y + 1) (d - 1), q ^ j * ((roughAtDeg F (d - j) y).card : ℝ))
              ≤ ∑ j ∈ Finset.Icc (y + 1) (d - 1), q ^ j * (q ^ (d - j) / ((y : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have h1 := (Finset.mem_Icc.mp hj).1; have h2 := (Finset.mem_Icc.mp hj).2
                exact mul_le_mul_of_nonneg_left (ih (d - j) (by omega) (by omega)) (by positivity)
          _ = ∑ _j ∈ Finset.Icc (y + 1) (d - 1), (q ^ d / ((y : ℝ) + 1)) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have h2 := (Finset.mem_Icc.mp hj).2
                rw [mul_div_assoc', ← pow_add, show j + (d - j) = d by omega]
          _ = ((d - 1 - y : ℕ) : ℝ) * (q ^ d / ((y : ℝ) + 1)) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                congr 1; exact_mod_cast (show d - 1 + 1 - (y + 1) = d - 1 - y by omega)
      have hsub : ((d - 1 - y : ℕ) : ℝ) = (d : ℝ) - 1 - (y : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hypos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
      have hbound : (d : ℝ) * ((roughAtDeg F d y).card : ℝ) ≤ (d : ℝ) * (q ^ d / ((y : ℝ) + 1)) := by
        calc
          (d : ℝ) * ((roughAtDeg F d y).card : ℝ)
              ≤ q ^ d + ((d - 1 - y : ℕ) : ℝ) * (q ^ d / ((y : ℝ) + 1)) := by linarith
          _ = (d : ℝ) * (q ^ d / ((y : ℝ) + 1)) := by
                rw [hsub]; field_simp [hypos.ne']; ring
      exact le_of_mul_le_mul_left hbound hdpos

private theorem twice_geom_Icc_le_local (q m : ℕ) (hq : 3 ≤ q) :
    2 * ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ q ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    have h3 : 3 * q ^ (m + 1) ≤ q ^ (m + 1 + 1) := by
      rw [pow_succ, mul_comm 3]; exact Nat.mul_le_mul_left _ hq
    omega

/-- Explicit prime-polynomial density lower bound for `q ≥ 3`:
`|P F d| / q^d ≥ 1 / d - q / (2 * (√q)^d)` for every `d ≥ 1`. -/
theorem prime_density_lower_sqrt (hq : 3 ≤ Fintype.card F) {d : ℕ} (hd : 1 ≤ d) :
    1 / (d : ℝ) - (Fintype.card F : ℝ) / (2 * (Real.sqrt (Fintype.card F : ℝ)) ^ d) ≤
      (Nat.card (P F d) : ℝ) / (Fintype.card F : ℝ) ^ d := by
  let q := Fintype.card F
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsqpos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
  have he := prime_divisor_degree_count (F := F) (by omega : 0 < d)
  let S := d.divisors.erase d
  have hsub : S ⊆ Finset.Icc 1 (d / 2) := by
    intro k hk
    obtain ⟨hne, hkd⟩ := Finset.mem_erase.mp hk
    have hdv := Nat.dvd_of_mem_divisors hkd
    have hpos := Nat.pos_of_mem_divisors hkd
    obtain ⟨m, hm⟩ := hdv
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm0 : m ≠ 0 := fun hz => (by omega : d ≠ 0) (by rw [hm, hz, mul_zero])
      have hm1 : m = 1 := by omega
      rw [hm1, mul_one] at hm; exact hne hm.symm
    exact Finset.mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      ((Nat.mul_le_mul_left k hm2).trans_eq hm.symm)⟩
  have hdmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩
  rw [← Finset.sum_erase_add d.divisors (fun k => k * Nat.card (P F k)) hdmem] at he
  have htail_nat : 2 * (∑ k ∈ S, k * Nat.card (P F k)) ≤ q ^ (d / 2 + 1) := by
    have h1 : (∑ k ∈ S, k * Nat.card (P F k)) ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := by
      calc
        (∑ k ∈ S, k * Nat.card (P F k))
            ≤ ∑ k ∈ S, q ^ k := Finset.sum_le_sum fun k hk => by
              rw [mul_comm]
              exact card_monic_primes_mul_degree_le (F := F) k
                (Nat.pos_of_mem_divisors (Finset.mem_erase.mp hk).2)
        _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    exact (Nat.mul_le_mul_left 2 h1).trans (twice_geom_Icc_le_local q (d / 2) hq)
  change q ^ d = (∑ k ∈ S, k * Nat.card (P F k)) + d * Nat.card (P F d) at he
  have hnat : 2 * q ^ d ≤ 2 * (d * Nat.card (P F d)) + q ^ (d / 2 + 1) := by omega
  have hreal : 2 * (q : ℝ) ^ d ≤ 2 * ((d : ℝ) * (Nat.card (P F d) : ℝ)) + (q : ℝ) ^ (d / 2 + 1) := by
    exact_mod_cast hnat
  have hpow_le : (q : ℝ) ^ (d / 2 + 1) / (q : ℝ) ^ d ≤ (q : ℝ) / (Real.sqrt (q : ℝ)) ^ d := by
    have hsq_pow : (Real.sqrt (q : ℝ)) ^ (2 * (d / 2)) = (q : ℝ) ^ (d / 2) := by
      rw [pow_mul, Real.sq_sqrt hqpos.le]
    have hsq_d : (Real.sqrt (q : ℝ)) ^ (2 * d) = (q : ℝ) ^ d := by
      rw [pow_mul, Real.sq_sqrt hqpos.le]
    have hge : (Real.sqrt (q : ℝ)) ^ (2 * (d / 2) + d) ≤ (Real.sqrt (q : ℝ)) ^ (2 * d) :=
      pow_le_pow_right₀ (by
        have h1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
        simpa [Real.sqrt_one] using Real.sqrt_le_sqrt h1) (by omega)
    rw [pow_add, hsq_pow, hsq_d] at hge
    rw [div_le_div_iff₀ (pow_pos hqpos d) (pow_pos hsqpos d), pow_succ]
    nlinarith
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hqdpos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hqpos d
  have hdiv : 1 / (d : ℝ) - (q : ℝ) ^ (d / 2 + 1) / (2 * (d : ℝ) * (q : ℝ) ^ d) ≤
      (Nat.card (P F d) : ℝ) / (q : ℝ) ^ d := by
    rw [sub_le_iff_le_add]
    have hmul : 1 / (d : ℝ) ≤ (Nat.card (P F d) : ℝ) / (q : ℝ) ^ d +
        (q : ℝ) ^ (d / 2 + 1) / (2 * (d : ℝ) * (q : ℝ) ^ d) := by
      rw [div_le_iff₀ hdpos]
      have h1 : (q : ℝ) ^ d ≤ (d : ℝ) * (Nat.card (P F d) : ℝ) + (q : ℝ) ^ (d / 2 + 1) / 2 := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hqdpos.le
      rw [div_self hqdpos.ne', add_div] at h2
      have h3 : (d : ℝ) * (Nat.card (P F d) : ℝ) / (q : ℝ) ^ d =
          (Nat.card (P F d) : ℝ) / (q : ℝ) ^ d * (d : ℝ) := by ring
      have h4 : (q : ℝ) ^ (d / 2 + 1) / 2 / (q : ℝ) ^ d =
          (q : ℝ) ^ (d / 2 + 1) / (2 * (d : ℝ) * (q : ℝ) ^ d) * (d : ℝ) := by
        field_simp [hdpos.ne', hqdpos.ne']
      rw [h3, h4, ← add_mul] at h2
      exact h2
    exact hmul
  have h1d : (q : ℝ) ^ (d / 2 + 1) / (2 * (d : ℝ) * (q : ℝ) ^ d) ≤
      (q : ℝ) / (2 * (Real.sqrt (q : ℝ)) ^ d) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    calc
      (q : ℝ) ^ (d / 2 + 1) / (2 * (d : ℝ) * (q : ℝ) ^ d)
          ≤ (q : ℝ) ^ (d / 2 + 1) / (2 * 1 * (q : ℝ) ^ d) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            nlinarith
      _ = ((q : ℝ) ^ (d / 2 + 1) / (q : ℝ) ^ d) / 2 := by ring
      _ ≤ ((q : ℝ) / (Real.sqrt (q : ℝ)) ^ d) / 2 := by linarith
      _ = (q : ℝ) / (2 * (Real.sqrt (q : ℝ)) ^ d) := by ring
  linarith

/-- Explicit Mertens constant `C_M(F) = exp(q / (√q - 1))` for one-sided prime products over `F`. -/
def mertensOneSideConst (F : Type*) [Field F] [Fintype F] : ℝ :=
  Real.exp ((Fintype.card F : ℝ) / (2 * (Real.sqrt (Fintype.card F : ℝ) - 1)))

/-- Explicit Mertens-singular constant `C_V(F) = C_M(F)^2 / singularSeries F 1` bounding
`modelAvoid h (smallPrimes F y) ≤ C_V(F) * singularSeries F h / (y + 1)^2`. -/
def mertensModelConst (F : Type*) [Field F] [Fintype F] : ℝ :=
  (mertensOneSideConst F) ^ 2 / singularSeries F 1

theorem mertensModelConst_pos (hq : 3 ≤ Fintype.card F) : 0 < mertensModelConst F := by
  unfold mertensModelConst mertensOneSideConst
  exact div_pos (sq_pos_of_pos (Real.exp_pos _)) (singularSeries_pos F (by omega) one_ne_zero)

/-- **Unconditional One-Sided Mertens Upper Bound over `𝔽_q[T]` (`q ≥ 3`)**:
`∏_{deg π ≤ y} (1 - |π|⁻¹) ≤ mertensOneSideConst F / (y + 1)`. -/
theorem mertens_oneSide_upper_bound (hq : 3 ≤ Fintype.card F) (y : ℕ) :
    (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ≤
      mertensOneSideConst F / ((y : ℝ) + 1) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hsq1 : (1 : ℝ) < Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hfac_pos : ∀ π ∈ smallMonicPrimes F y, 0 < 1 - (polyNorm F π.1 : ℝ)⁻¹ := by
    intro π _
    have hgt : (1 : ℝ) < (polyNorm F π.1 : ℝ) := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
      have h1 : (1 : ℝ) < q := by linarith
      exact h1.trans_le (le_self_pow₀ h1.le π.2.2.natDegree_pos.ne')
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)
  have hprod_pos : 0 < ∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹) :=
    Finset.prod_pos hfac_pos
  have hRHS_pos : 0 < mertensOneSideConst F / ((y : ℝ) + 1) :=
    div_pos (Real.exp_pos _) (by positivity)
  rw [← Real.log_le_log_iff hprod_pos hRHS_pos, mertensOneSideConst,
    Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_prod (fun π hπ => (hfac_pos π hπ).ne')]
  -- Step 1: `log(1 - |π|⁻¹) ≤ -|π|⁻¹`.
  have hlog_le : (∑ π ∈ smallMonicPrimes F y, Real.log (1 - (polyNorm F π.1 : ℝ)⁻¹)) ≤
      -(∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun π hπ => ?_
    have h := Real.log_le_sub_one_of_pos (hfac_pos π hπ)
    linarith
  -- Step 2: Group `∑_{deg π ≤ y} |π|⁻¹ = ∑_{d=1}^y |P F d| / q^d`.
  have hgroup : (∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹) =
      ∑ d ∈ Finset.Icc 1 y, (Nat.card (P F d) : ℝ) / q ^ d := by
    have hmaps : ∀ π ∈ smallMonicPrimes F y, π.1.natDegree ∈ Finset.Icc 1 y := by
      intro π hπ
      unfold smallMonicPrimes at hπ
      rcases Finset.mem_image.mp hπ with ⟨p, _, rfl⟩
      have hp := mem_smallPrimes.mp p.2
      exact Finset.mem_Icc.mpr ⟨hp.2.1.natDegree_pos, hp.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdy := (Finset.mem_Icc.mp hd).2
    have hconst : ∀ π ∈ (smallMonicPrimes F y).filter (fun π => π.1.natDegree = d),
        (polyNorm F π.1 : ℝ)⁻¹ = (q ^ d)⁻¹ := fun π hπ => by
      have hdeg := (Finset.mem_filter.mp hπ).2
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, hdeg, Nat.cast_pow]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    congr 1
    have hcard : ((smallMonicPrimes F y).filter fun π => π.1.natDegree = d).card = Nat.card (P F d) := by
      let e : ↥((smallMonicPrimes F y).filter fun π => π.1.natDegree = d) ≃ P F d :=
        { toFun := fun ⟨π, hπ⟩ => ⟨π.1, ⟨π.2.1, (Finset.mem_filter.mp hπ).2⟩, π.2.2⟩
          invFun := fun ⟨f, ⟨hm, hdeg⟩, hi⟩ =>
            ⟨⟨f, hm, hi⟩, Finset.mem_filter.mpr ⟨by
              unfold smallMonicPrimes
              exact Finset.mem_image.mpr
                ⟨⟨f, mem_smallPrimes.mpr ⟨hm, hi, hdeg.le.trans hdy⟩⟩, Finset.mem_attach _ _, rfl⟩,
              hdeg⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simpa only [Nat.card_eq_fintype_card
        (α := ↥((smallMonicPrimes F y).filter fun π => π.1.natDegree = d)),
        Fintype.card_coe] using Nat.card_congr e
    exact_mod_cast hcard
  -- Step 3: Harmonic sum `log(y + 1) ≤ ∑_{d=1}^y 1/d` and geometric tail `≤ q / (2 (√q - 1))`.
  have hharm_all : ∀ m : ℕ, Real.log ((m : ℝ) + 1) ≤ ∑ d ∈ Finset.Icc 1 m, 1 / (d : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hstep : Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hm2.ne' hm1.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
        have heq : (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1.ne']; ring
        linarith
      linarith
  have hharm : Real.log ((y : ℝ) + 1) ≤ ∑ d ∈ Finset.Icc 1 y, 1 / (d : ℝ) := hharm_all y
  have hgeom : (∑ d ∈ Finset.Icc 1 y, q / (2 * (Real.sqrt q) ^ d)) ≤ q / (2 * (Real.sqrt q - 1)) := by
    let r : ℝ := (Real.sqrt q)⁻¹
    have hr0 : 0 < r := inv_pos.mpr (by linarith)
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsq1
    have hsum : (∑ d ∈ Finset.Icc 1 y, r ^ d) ≤ r / (1 - r) := by
      have h1 : (∑ d ∈ Finset.Icc 1 y, r ^ d) = r * ∑ k ∈ Finset.range y, r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
        · intro d hd; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega)
        · intro d₁ hd₁ d₂ hd₂ hEq
          have h1 := Finset.mem_Icc.mp hd₁; have h2 := Finset.mem_Icc.mp hd₂; omega
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro d hd
          have h1 := (Finset.mem_Icc.mp hd).1
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [h1, geom_sum_eq hr1.ne]
      have hnum : r ^ y - 1 ≤ 0 := by
        have : r ^ y ≤ 1 := pow_le_one₀ hr0.le hr1.le
        linarith
      have hdiv : (r ^ y - 1) / (r - 1) ≤ 1 / (1 - r) := by
        rw [show (r ^ y - 1) / (r - 1) = (1 - r ^ y) / (1 - r) by
          field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne.symm]; ring]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have : 0 ≤ r ^ y := pow_nonneg hr0.le y
        linarith
      calc
        r * ((r ^ y - 1) / (r - 1)) ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hdiv hr0.le
        _ = r / (1 - r) := by ring
    have heq : (∑ d ∈ Finset.Icc 1 y, q / (2 * (Real.sqrt q) ^ d)) =
        (q / 2) * ∑ d ∈ Finset.Icc 1 y, r ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by
        dsimp only [r]; rw [inv_pow]; ring
    have hr_simp : (q / 2) * (r / (1 - r)) = q / (2 * (Real.sqrt q - 1)) := by
      dsimp only [r]
      have hne1 : Real.sqrt q ≠ 0 := by linarith
      have hne2 : Real.sqrt q - 1 ≠ 0 := by linarith
      have hne3 : 1 - (Real.sqrt q)⁻¹ ≠ 0 := by
        intro hz; have : (Real.sqrt q)⁻¹ = 1 := by linarith
        exact hsq1.ne' (inv_eq_one.mp this)
      field_simp [hne1, hne2, hne3]
    rw [heq, ← hr_simp]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hlower : Real.log ((y : ℝ) + 1) - q / (2 * (Real.sqrt q - 1)) ≤
      ∑ d ∈ Finset.Icc 1 y, (Nat.card (P F d) : ℝ) / q ^ d := by
    calc
      Real.log ((y : ℝ) + 1) - q / (2 * (Real.sqrt q - 1))
          ≤ (∑ d ∈ Finset.Icc 1 y, 1 / (d : ℝ)) -
              ∑ d ∈ Finset.Icc 1 y, q / (2 * (Real.sqrt q) ^ d) := by linarith
      _ = ∑ d ∈ Finset.Icc 1 y, (1 / (d : ℝ) - q / (2 * (Real.sqrt q) ^ d)) :=
            (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ d ∈ Finset.Icc 1 y, (Nat.card (P F d) : ℝ) / q ^ d :=
            Finset.sum_le_sum fun d hd => prime_density_lower_sqrt hq (Finset.mem_Icc.mp hd).1
  linarith [hlog_le, hgroup, hlower]

/-- Truncated singular Euler product is uniformly bounded by `singularSeries F h / singularSeries F 1`. -/
theorem prod_singularLocalFactor_le (hq : 3 ≤ Fintype.card F) {h : F[X]} (hh : h ≠ 0)
    (T : Finset (MonicPrime F)) :
    (∏ π ∈ T, singularLocalFactor F h π) ≤ singularSeries F h / singularSeries F 1 := by
  have hq2 : 2 < Fintype.card F := by omega
  have hS1 : 0 < singularSeries F 1 := singularSeries_pos F hq2 one_ne_zero
  have hSh : 0 < singularSeries F h := singularSeries_pos F hq2 hh
  have hTpos : 0 < ∏ π ∈ T, singularLocalFactor F h π :=
    Finset.prod_pos fun π _ => singularLocalFactor_pos F hq2 h π
  rw [← Real.log_le_log_iff hTpos (div_pos hSh hS1),
    Real.log_prod fun π _ => (singularLocalFactor_pos F hq2 h π).ne',
    Real.log_div hSh.ne' hS1.ne']
  have hsum_h : Summable (fun π : MonicPrime F => Real.log (singularLocalFactor F h π)) := by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_singular_local_sub_one F hh)
  have hsum_1 : Summable (fun π : MonicPrime F => Real.log (singularLocalFactor F 1 π)) := by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_singular_local_sub_one F one_ne_zero)
  have hlog_h : Real.log (singularSeries F h) = ∑' π, Real.log (singularLocalFactor F h π) := by
    rw [singularSeries, ← Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq2 h) hsum_h, Real.log_exp]
  have hlog_1 : Real.log (singularSeries F 1) = ∑' π, Real.log (singularLocalFactor F 1 π) := by
    rw [singularSeries, ← Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq2 1) hsum_1, Real.log_exp]
  rw [hlog_h, hlog_1]
  have hle_pt : ∀ π : MonicPrime F,
      Real.log (singularLocalFactor F 1 π) ≤ Real.log (singularLocalFactor F h π) := by
    intro π
    apply Real.log_le_log (singularLocalFactor_pos F hq2 1 π)
    have hnot : ¬ π.1 ∣ (1 : F[X]) := fun hd => π.2.2.not_isUnit (isUnit_of_dvd_one hd)
    have ha : (2 : ℝ) < (polyNorm F π.1 : ℝ) := by
      have hq' : (2 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq2
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
      exact hq'.trans_le (le_self_pow₀ (by linarith) π.2.2.natDegree_pos.ne')
    simp only [singularLocalFactor, hnot, ite_false]
    split_ifs
    · have hb := inv_lt_one_of_one_lt₀ (show 1 < (polyNorm F π.1 : ℝ) by linarith)
      have hc : 0 ≤ (polyNorm F π.1 : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
      exact (sub_le_self _ (sq_nonneg _)).trans ((one_le_inv₀ (by linarith)).mpr (sub_le_self _ hc))
    · exact le_rfl
  have h1_nonpos : ∀ π : MonicPrime F, Real.log (singularLocalFactor F 1 π) ≤ 0 := by
    intro π
    apply Real.log_nonpos (singularLocalFactor_pos F hq2 1 π).le
    have hnot : ¬ π.1 ∣ (1 : F[X]) := fun hd => π.2.2.not_isUnit (isUnit_of_dvd_one hd)
    simp only [singularLocalFactor, hnot, ite_false]
    exact sub_le_self _ (sq_nonneg _)
  -- Rewrite via `∑_{π ∈ T} a_π + ∑'_{π ∉ T} a_π = ∑' a_π`.
  have hsplit_h : (∑ π ∈ T, Real.log (singularLocalFactor F h π)) +
      (∑' π : {π : MonicPrime F // π ∉ T}, Real.log (singularLocalFactor F h π.1)) =
      ∑' π : MonicPrime F, Real.log (singularLocalFactor F h π) :=
    Summable.sum_add_tsum_subtype_compl hsum_h T
  have hsplit_1 : (∑ π ∈ T, Real.log (singularLocalFactor F 1 π)) +
      (∑' π : {π : MonicPrime F // π ∉ T}, Real.log (singularLocalFactor F 1 π.1)) =
      ∑' π : MonicPrime F, Real.log (singularLocalFactor F 1 π) :=
    Summable.sum_add_tsum_subtype_compl hsum_1 T
  have hcomp_le :
      (∑' π : {π : MonicPrime F // π ∉ T}, Real.log (singularLocalFactor F 1 π.1)) ≤
      (∑' π : {π : MonicPrime F // π ∉ T}, Real.log (singularLocalFactor F h π.1)) :=
    (hsum_1.subtype _).tsum_le_tsum (fun π => hle_pt π.1) (hsum_h.subtype _)
  have hT1_nonpos : (∑ π ∈ T, Real.log (singularLocalFactor F 1 π)) ≤ 0 :=
    Finset.sum_nonpos fun π _ => h1_nonpos π
  linarith

/-- **Unconditional Mertens–Singular Upper Bound on `modelAvoid h (smallPrimes F y)`**:
For every `q ≥ 3`, every `y : ℕ`, and every `h ≠ 0`,
`modelAvoid h (smallPrimes F y) ≤ mertensModelConst F * singularSeries F h / (y + 1)^2`. -/
theorem modelAvoid_smallPrimes_le (hq : 3 ≤ Fintype.card F) (y : ℕ) {h : F[X]} (hh : h ≠ 0) :
    modelAvoid h (smallPrimes (F := F) y) ≤
      mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2 := by
  have hfac := anchoredRoughModel_singular_factorization hq 0 y h 1 1
  unfold anchoredRoughModel at hfac
  simp only [mul_one, natDegree_one, Nat.sub_zero, pow_zero, one_mul] at hfac
  rw [hfac]
  have h1 := mertens_oneSide_upper_bound (F := F) hq y
  have h1sq : (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹) ^ 2) ≤
      (mertensOneSideConst F) ^ 2 / ((y : ℝ) + 1) ^ 2 := by
    rw [Finset.prod_pow, ← div_pow]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun π _ => ?_) h1 2
    have hgt : (1 : ℝ) < (polyNorm F π.1 : ℝ) := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
      have h1' : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (show 1 < Fintype.card F by omega)
      exact h1'.trans_le (le_self_pow₀ h1'.le π.2.2.natDegree_pos.ne')
    exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hgt).le
  have h2 := prod_singularLocalFactor_le hq hh (smallMonicPrimes F y)
  have h2_nonneg : 0 ≤ ∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π :=
    Finset.prod_nonneg fun π _ => (singularLocalFactor_pos F (by omega) h π).le
  calc
    (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹) ^ 2) *
        (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π)
        ≤ ((mertensOneSideConst F) ^ 2 / ((y : ℝ) + 1) ^ 2) *
            (singularSeries F h / singularSeries F 1) :=
          mul_le_mul h1sq h2 h2_nonneg (by positivity)
    _ = mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2 := by
          unfold mertensModelConst; ring

/-! ### 2.3 Exact affine row parametrization `rowParamEquiv` -/

/-- Canonical base solution `A₀ ∈ M F (n - E.natDegree)` satisfying `J ∣ affine F slope h (E * A₀)`
whenever `E, J` are monic, coprime, and `E.natDegree + J.natDegree < n`. -/
def rowBaseA (F : Type*) [Field F] (n : ℕ) (slope : Fˣ) (h E J : F[X]) : F[X] :=
  if hcop : IsCoprime E J then
    let a := Classical.choose hcop
    let r := (-(C ((slope⁻¹ : Fˣ) : F) * a * h)) %ₘ J
    X ^ (n - E.natDegree) - (X ^ (n - E.natDegree) %ₘ J) + r
  else 0

/-- Canonical base partner `C₀ = affine F slope h (E * A₀) / J`. -/
def rowBaseC (F : Type*) [Field F] (n : ℕ) (slope : Fˣ) (h E J : F[X]) : F[X] :=
  affine F slope h (E * rowBaseA F n slope h E J) / J

/-- Parametrized left cofactor `A(x) = A₀ + J * x`. -/
def rowA (F : Type*) [Field F] (n : ℕ) (slope : Fˣ) (h E J : F[X]) {m : ℕ} (x : V F m) : F[X] :=
  rowBaseA F n slope h E J + J * x.1

/-- Parametrized right cofactor `C(x) = C₀ + slope * E * x`. -/
def rowC (F : Type*) [Field F] (n : ℕ) (slope : Fˣ) (h E J : F[X]) {m : ℕ} (x : V F m) : F[X] :=
  rowBaseC F n slope h E J + C (slope : F) * E * x.1

omit [Fintype F] in
theorem rowBaseA_spec {n : ℕ} {slope : Fˣ} {h E J : F[X]}
    (hh : h ∈ admissibleShift F n slope) (hEm : E.Monic) (hJm : J.Monic)
    (hcop : IsCoprime E J) (hdeg : E.natDegree + J.natDegree < n) :
    rowBaseA F n slope h E J ∈ M F (n - E.natDegree) ∧
    J ∣ affine F slope h (E * rowBaseA F n slope h E J) ∧
    rowBaseC F n slope h E J ∈ M F (n - J.natDegree) ∧
    affine F slope h (E * rowBaseA F n slope h E J) = J * rowBaseC F n slope h E J := by
  have hbez := Classical.choose_spec hcop
  set a := Classical.choose hcop
  obtain ⟨b, hab⟩ := hbez
  set r := (-(C ((slope⁻¹ : Fˣ) : F) * a * h)) %ₘ J
  have hAeq : rowBaseA F n slope h E J = X ^ (n - E.natDegree) - (X ^ (n - E.natDegree) %ₘ J) + r := by
    unfold rowBaseA; rw [dite_eq_left hcop]
  have hdeg_rem1 : (X ^ (n - E.natDegree) %ₘ J).degree < ((n - E.natDegree : ℕ) : WithBot ℕ) :=
    (degree_modByMonic_lt _ hJm).trans (by
      rw [degree_eq_natDegree hJm.ne_zero]; exact_mod_cast (show J.natDegree < n - E.natDegree by omega))
  have hdeg_rem2 : r.degree < ((n - E.natDegree : ℕ) : WithBot ℕ) :=
    (degree_modByMonic_lt _ hJm).trans (by
      rw [degree_eq_natDegree hJm.ne_zero]; exact_mod_cast (show J.natDegree < n - E.natDegree by omega))
  have hA_M : rowBaseA F n slope h E J ∈ M F (n - E.natDegree) := by
    rw [mem_M_iff_sub_X_pow_mem_V, hAeq]
    have hrew : X ^ (n - E.natDegree) - X ^ (n - E.natDegree) %ₘ J + r - X ^ (n - E.natDegree) =
        r - X ^ (n - E.natDegree) %ₘ J := by ring
    rw [hrew]
    exact (V F (n - E.natDegree)).sub_mem (Polynomial.mem_degreeLT.mpr hdeg_rem2)
      (Polynomial.mem_degreeLT.mpr hdeg_rem1)
  have hJ_dvd : J ∣ affine F slope h (E * rowBaseA F n slope h E J) := by
    have h1 : J ∣ rowBaseA F n slope h E J - (-(C ((slope⁻¹ : Fˣ) : F) * a * h)) := by
      have hd1 : J ∣ X ^ (n - E.natDegree) - X ^ (n - E.natDegree) %ₘ J := by
        simpa using dvd_neg.mpr (dvd_modByMonic_sub (X ^ (n - E.natDegree)) J)
      have hd2 : J ∣ r - (-(C ((slope⁻¹ : Fˣ) : F) * a * h)) := dvd_modByMonic_sub _ J
      rw [hAeq]
      convert dvd_add hd1 hd2 using 1; ring
    have h2 : J ∣ C (slope : F) * E * (rowBaseA F n slope h E J + C ((slope⁻¹ : Fˣ) : F) * a * h) :=
      dvd_mul_of_dvd_right (by simpa [sub_neg_eq_add] using h1) _
    have h3 : J ∣ b * J * h := dvd_mul_of_dvd_left (dvd_mul_left J b) h
    have hs : C (slope : F) * C ((slope⁻¹ : Fˣ) : F) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hEq : affine F slope h (E * rowBaseA F n slope h E J) =
        C (slope : F) * E * (rowBaseA F n slope h E J + C ((slope⁻¹ : Fˣ) : F) * a * h) + b * J * h := by
      unfold affine
      calc
        C (slope : F) * (E * rowBaseA F n slope h E J) + h
            = C (slope : F) * E * rowBaseA F n slope h E J + (a * E + b * J) * h := by
              rw [hab, one_mul]; ring
        _ = C (slope : F) * E * rowBaseA F n slope h E J +
              (C (slope : F) * C ((slope⁻¹ : Fˣ) : F)) * a * E * h + b * J * h := by
              rw [hs, one_mul]; ring
        _ = _ := by ring
    rw [hEq]
    exact dvd_add h2 h3
  have hEA_M : E * rowBaseA F n slope h E J ∈ M F n :=
    ⟨hEm.mul hA_M.1, by rw [hEm.natDegree_mul hA_M.1, hA_M.2]; omega⟩
  have hY_M : affine F slope h (E * rowBaseA F n slope h E J) ∈ M F n :=
    (affine_mem_M_iff F hh).mpr hEA_M
  have hmul : J * rowBaseC F n slope h E J = affine F slope h (E * rowBaseA F n slope h E J) :=
    EuclideanDomain.mul_div_cancel' hJm.ne_zero hJ_dvd
  have hCm : (rowBaseC F n slope h E J).Monic := hJm.of_mul_monic_left (hmul.symm ▸ hY_M.1)
  have hCdeg : (rowBaseC F n slope h E J).natDegree = n - J.natDegree := by
    have hd := congrArg Polynomial.natDegree hmul
    rw [hJm.natDegree_mul hCm, hY_M.2] at hd; omega
  exact ⟨hA_M, hJ_dvd, ⟨hCm, hCdeg⟩, hmul.symm⟩

omit [Fintype F] in
/-- **Exact Affine Row Parametrization Bijection**:
`V F (n - E.natDegree - J.natDegree) ≃ {X : M F n // E ∣ X.1 ∧ J ∣ affine F slope h X.1}`
via `x ↦ E * (A₀ + J * x)`. -/
def rowParamEquiv {n : ℕ} {slope : Fˣ} {h E J : F[X]}
    (hh : h ∈ admissibleShift F n slope) (hEm : E.Monic) (hJm : J.Monic)
    (hcop : IsCoprime E J) (hdeg : E.natDegree + J.natDegree < n) :
    V F (n - E.natDegree - J.natDegree) ≃ {X : M F n // E ∣ X.1 ∧ J ∣ affine F slope h X.1} := by
  have hbase := rowBaseA_spec hh hEm hJm hcop hdeg
  let m := n - E.natDegree - J.natDegree
  have hX_M : ∀ x : V F m, E * rowA F n slope h E J x ∈ M F n := by
    intro x
    have hA_M : rowA F n slope h E J x ∈ M F (n - E.natDegree) := by
      rw [mem_M_iff_sub_X_pow_mem_V]
      unfold rowA
      have hrew : rowBaseA F n slope h E J + J * x.1 - X ^ (n - E.natDegree) =
          (rowBaseA F n slope h E J - X ^ (n - E.natDegree)) + J * x.1 := by ring
      rw [hrew]
      refine (V F (n - E.natDegree)).add_mem ((mem_M_iff_sub_X_pow_mem_V F).mp hbase.1) ?_
      rw [Polynomial.mem_degreeLT]
      by_cases hx0 : x.1 = 0
      · simp [hx0]
      · have hxlt : x.1.natDegree < m := (natDegree_lt_iff_degree_lt hx0).mpr (Polynomial.mem_degreeLT.mp x.2)
        have hmul_lt : (J * x.1).natDegree < n - E.natDegree := by
          rw [natDegree_mul hJm.ne_zero hx0]; omega
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul_lt)
    exact ⟨hEm.mul hA_M.1, by rw [hEm.natDegree_mul hA_M.1, hA_M.2]; omega⟩
  have hY_eq : ∀ x : V F m,
      affine F slope h (E * rowA F n slope h E J x) = J * rowC F n slope h E J x := by
    intro x
    unfold affine rowA rowC
    have hb := hbase.2.2.2
    unfold affine at hb
    calc
      C (slope : F) * (E * (rowBaseA F n slope h E J + J * x.1)) + h
          = (C (slope : F) * (E * rowBaseA F n slope h E J) + h) +
              J * (C (slope : F) * E * x.1) := by ring
      _ = J * rowBaseC F n slope h E J + J * (C (slope : F) * E * x.1) := by rw [hb]
      _ = J * (rowBaseC F n slope h E J + C (slope : F) * E * x.1) := by ring
  refine Equiv.ofBijective
    (fun x => ⟨⟨E * rowA F n slope h E J x, hX_M x⟩,
      dvd_mul_right E _, ⟨rowC F n slope h E J x, hY_eq x⟩⟩)
    ⟨?_, ?_⟩
  · intro x₁ x₂ hEq
    have hval : E * rowA F n slope h E J x₁ = E * rowA F n slope h E J x₂ :=
      congrArg (fun z => z.1.1) hEq
    have hA := mul_left_cancel₀ hEm.ne_zero hval
    unfold rowA at hA
    exact Subtype.ext (mul_left_cancel₀ hJm.ne_zero (add_left_cancel hA))
  · rintro ⟨⟨fX, hXM⟩, hEX, hJY⟩
    have hdiff_E : E ∣ fX - E * rowBaseA F n slope h E J :=
      dvd_sub hEX (dvd_mul_right E _)
    have hdiff_J : J ∣ fX - E * rowBaseA F n slope h E J := by
      have hYsub : J ∣ C (slope : F) * (fX - E * rowBaseA F n slope h E J) := by
        have hEq : C (slope : F) * (fX - E * rowBaseA F n slope h E J) =
            affine F slope h fX - affine F slope h (E * rowBaseA F n slope h E J) := by
          unfold affine; ring
        rw [hEq]; exact dvd_sub hJY hbase.2.1
      have hu : IsUnit (C (slope : F)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Units.ne_zero slope))
      exact (hu.dvd_mul_left).mp hYsub
    have hEJ_dvd : E * J ∣ fX - E * rowBaseA F n slope h E J := hcop.mul_dvd hdiff_E hdiff_J
    obtain ⟨x, hx⟩ := hEJ_dvd
    have hx_mem : x ∈ V F m := by
      rw [Polynomial.mem_degreeLT]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hEA_M : E * rowBaseA F n slope h E J ∈ M F n :=
          ⟨hEm.mul hbase.1.1, by rw [hEm.natDegree_mul hbase.1.1, hbase.1.2]; omega⟩
        have hsub_V : fX - E * rowBaseA F n slope h E J ∈ V F n := by
          have hrew : fX - E * rowBaseA F n slope h E J =
              (fX - X ^ n) - (E * rowBaseA F n slope h E J - X ^ n) := by ring
          rw [hrew]
          exact (V F n).sub_mem ((mem_M_iff_sub_X_pow_mem_V F).mp hXM)
            ((mem_M_iff_sub_X_pow_mem_V F).mp hEA_M)
        have hEJx_ne : E * J * x ≠ 0 := mul_ne_zero (hEm.mul hJm).ne_zero hx0
        have hlt : (E * J * x).natDegree < n := by
          rw [← hx] at hEJx_ne ⊢
          exact (natDegree_lt_iff_degree_lt hEJx_ne).mpr (Polynomial.mem_degreeLT.mp hsub_V)
        rw [natDegree_mul (hEm.mul hJm).ne_zero hx0, hEm.natDegree_mul hJm] at hlt
        exact degree_le_natDegree.trans_lt (by exact_mod_cast (show x.natDegree < m by omega))
    refine ⟨⟨x, hx_mem⟩, Subtype.ext (Subtype.ext ?_)⟩
    change E * (rowBaseA F n slope h E J + J * x) = fX
    linear_combination -hx

omit [Fintype F] in
theorem rowParamEquiv_div_eq {n : ℕ} {slope : Fˣ} {h E J : F[X]}
    (hh : h ∈ admissibleShift F n slope) (hEm : E.Monic) (hJm : J.Monic)
    (hcop : IsCoprime E J) (hdeg : E.natDegree + J.natDegree < n)
    (x : V F (n - E.natDegree - J.natDegree)) :
    (rowParamEquiv hh hEm hJm hcop hdeg x).1.1 / E = rowA F n slope h E J x ∧
    affine F slope h (rowParamEquiv hh hEm hJm hcop hdeg x).1.1 / J = rowC F n slope h E J x := by
  have hbase := rowBaseA_spec hh hEm hJm hcop hdeg
  have hX : (rowParamEquiv hh hEm hJm hcop hdeg x).1.1 = E * rowA F n slope h E J x := rfl
  have hY : affine F slope h (E * rowA F n slope h E J x) = J * rowC F n slope h E J x := by
    unfold affine rowA rowC
    have hb := hbase.2.2.2; unfold affine at hb
    calc
      C (slope : F) * (E * (rowBaseA F n slope h E J + J * x.1)) + h
          = (C (slope : F) * (E * rowBaseA F n slope h E J) + h) +
              J * (C (slope : F) * E * x.1) := by ring
      _ = J * rowBaseC F n slope h E J + J * (C (slope : F) * E * x.1) := by rw [hb]
      _ = _ := by ring
  constructor
  · rw [hX]
    exact mul_left_cancel₀ hEm.ne_zero (EuclideanDomain.mul_div_cancel' hEm.ne_zero (dvd_mul_right E _))
  · rw [hX, hY]
    exact mul_left_cancel₀ hJm.ne_zero (EuclideanDomain.mul_div_cancel' hJm.ne_zero (dvd_mul_right J _))

/-! ### 2.4 Admissible row pairs, single-row bilinear sum (eq. 2.10), and near-diagonal vanishing -/

/-- Admissible `y`-rough coprime squarefree row pairs `(E, J)` of exact degrees `(u₀, v₀)`
both coprime to `h`. -/
def admissibleRowPairs (F : Type*) [Field F] [Fintype F] (y : ℕ) (h : F[X]) (u₀ v₀ : ℕ) :
    Finset (F[X] × F[X]) :=
  (roughAtDeg F u₀ y ×ˢ roughAtDeg F v₀ y).filter fun p =>
    IsCoprime p.1 p.2 ∧ IsCoprime p.1 h ∧ IsCoprime p.2 h

/-- Normalized single-row bilinear sum (equation (2.10) / (2.11) of `main.tex`) at degree pair
`(u₀, v₀)` with `u₀ + v₀ < n`. -/
def singleRowSum (F : Type*) [Field F] [Fintype F] (n y : ℕ) (slope : Fˣ) (h : F[X])
    (u₀ v₀ : ℕ) : ℝ :=
  ((Fintype.card F : ℝ) ^ (u₀ + v₀))⁻¹ *
    ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
      |𝔼 x : V F (n - u₀ - v₀),
        if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
            rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
            Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
          (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
            (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
        else 0|

theorem singleRowSum_nonneg (n y : ℕ) (slope : Fˣ) (h : F[X]) (u₀ v₀ : ℕ) :
    0 ≤ singleRowSum F n y slope h u₀ v₀ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem sum_le_sum_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β) (hg : Function.Injective g) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ a : α, f (g a) ≤ ∑ b : β, f b := by
  have h := Finset.sum_map (Finset.univ : Finset α) ⟨g, hg⟩ f
  dsimp only [Function.Embedding.coeFn_mk] at h
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hf b

/-- **Pointwise Upper Sieve Bound on `singleRowSum` at any Degree Pair `(u₀, v₀)`**:
Whenever `q ≥ 3`, `u₀ + v₀ ≤ (1 - δ) n` (`0 < δ ≤ 1`), `0 < κ ≤ δ / 56`, `y ≤ κ n`, and
`1 ≤ u₀, 1 ≤ v₀`, the unconditional dyadic Fundamental Lemma + Mertens upper bound gives
`singleRowSum F n y slope h u₀ v₀ ≤ (1 + 3^11) * mertensModelConst F * singularSeries F h / (y + 1)^4`. -/
theorem singleRowSum_upper_sieve_le (hq : 3 ≤ Fintype.card F)
    {δ κ : ℝ} (_hδ : 0 < δ) (_hδ1 : δ ≤ 1) (hκ0 : 0 < κ) (hκ56 : κ ≤ δ / 56)
    {n y u₀ v₀ : ℕ} (hy : (y : ℝ) ≤ κ * (n : ℝ))
    (hsum_deg : (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - δ) * (n : ℝ)) (huv_lt : u₀ + v₀ < n)
    (hu₀ : 1 ≤ u₀) (hv₀ : 1 ≤ v₀)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope) :
    singleRowSum F n y slope h u₀ v₀ ≤
      (1 + (3 : ℝ) ^ 11) * mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 4 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let c : ℝ := (1 - δ) / 2
  have hc : c < 1 / 2 := by dsimp only [c]; linarith
  have h12c : 1 - 2 * c = δ := by dsimp only [c]; ring
  have hκc : κ ≤ (1 - 2 * c) / 56 := by rw [h12c]; exact hκ56
  have h2c : (u₀ : ℝ) + (v₀ : ℝ) ≤ 2 * c * (n : ℝ) := by
    have : 2 * c = 1 - δ := by dsimp only [c]; ring
    rw [this]; exact hsum_deg
  have hrow_le : ∀ p ∈ admissibleRowPairs F y h u₀ v₀,
      |𝔼 x : V F (n - u₀ - v₀),
        if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
            rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
            Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
          (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
            (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
        else 0| ≤
      (1 + (3 : ℝ) ^ 11) * mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2 := by
    intro p hp
    obtain ⟨hpr, hcop, _, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
    have hR1 := mem_roughAtDeg.mp hp1
    have hR2 := mem_roughAtDeg.mp hp2
    have hdeg_lt : p.1.natDegree + p.2.natDegree < n := by rw [hR1.1.2, hR2.1.2]; exact huv_lt
    let e := rowParamEquiv hh hR1.1.1 hR2.1.1 hcop hdeg_lt
    have hm_eq : n - u₀ - v₀ = n - p.1.natDegree - p.2.natDegree := by rw [hR1.1.2, hR2.1.2]
    -- Bound the expectation by `anchoredAvoidCount / q^(n - u₀ - v₀)`.
    have hexp_le :
        |𝔼 x : V F (n - u₀ - v₀),
          if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
              rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
              Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0| ≤
        anchoredAvoidCount n slope h p.1 p.2 (offMarkPrimes F p.1 p.2 y) / q ^ (n - u₀ - v₀) := by
      rw [Fintype.expect_eq_sum_div_card, abs_div,
        abs_of_pos (show (0 : ℝ) < (Fintype.card (V F (n - u₀ - v₀)) : ℝ) by exact_mod_cast Fintype.card_pos),
        card_V, Nat.cast_pow]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hqpos.le _)
      have habs :
          |∑ x : V F (n - u₀ - v₀),
            if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
              (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
            else 0| ≤
          ∑ x : V F (n - u₀ - v₀),
            if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y then (1 : ℝ) else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        split_ifs with h1 h2 h2
        · rw [abs_mul]
          have hm1 : |(moebius F (rowA F n slope h p.1 p.2 x) : ℝ)| ≤ 1 := by
            unfold moebius
            by_cases hs : Squarefree (rowA F n slope h p.1 p.2 x)
            · rw [hs.moebius_eq]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
            · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hs]; simp
          have hm2 : |(moebius F (rowC F n slope h p.1 p.2 x) : ℝ)| ≤ 1 := by
            unfold moebius
            by_cases hs : Squarefree (rowC F n slope h p.1 p.2 x)
            · rw [hs.moebius_eq]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
            · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hs]; simp
          nlinarith [abs_nonneg (moebius F (rowA F n slope h p.1 p.2 x) : ℝ),
            abs_nonneg (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)]
        · exact absurd ⟨h1.1, h1.2.1⟩ h2
        · simp
        · simp
      refine habs.trans ?_
      unfold anchoredAvoidCount
      let inj : V F (n - u₀ - v₀) → M F n := fun x =>
        (e ⟨x.1, hm_eq ▸ x.2⟩).1
      have hinj : Function.Injective inj := fun x₁ x₂ hEq => by
        have hsub : e ⟨x₁.1, hm_eq ▸ x₁.2⟩ = e ⟨x₂.1, hm_eq ▸ x₂.2⟩ := Subtype.ext hEq
        have hv := e.injective hsub
        exact Subtype.ext (congrArg (fun z : V F (n - p.1.natDegree - p.2.natDegree) => z.1) hv)
      calc
        (∑ x : V F (n - u₀ - v₀),
            if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y then (1 : ℝ) else 0)
            ≤ ∑ x : V F (n - u₀ - v₀),
                anchoredInd slope h p.1 p.2 (inj x) *
                  anchoredAvoidMask slope h (offMarkPrimes F p.1 p.2 y) (inj x) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hdiv_x := (e ⟨x.1, hm_eq ▸ x.2⟩).2
              unfold anchoredInd anchoredAvoidMask
              rw [ite_eq_left hdiv_x, one_mul]
              by_cases hrc : rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                  rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y
              · rw [ite_eq_left hrc]
                have hav : ∀ π ∈ offMarkPrimes F p.1 p.2 y,
                    ¬ (π ∣ (inj x).1 ∨ π ∣ affine F slope h (inj x).1) := by
                  intro π hπ
                  have hπs := mem_offMarkPrimes_iff.mp hπ
                  have hprime : Prime π := irreducible_iff_prime.mp hπs.2.1
                  have hnot1 : ¬ π ∣ p.1 := fun hd =>
                    (not_lt_of_ge hπs.2.2.2) (hR1.2.2 π ⟨hπs.1, hπs.2.1⟩ hd)
                  have hnot2 : ¬ π ∣ p.2 := fun hd =>
                    (not_lt_of_ge hπs.2.2.2) (hR2.2.2 π ⟨hπs.1, hπs.2.1⟩ hd)
                  have hnotA : ¬ π ∣ rowA F n slope h p.1 p.2 x := fun hd =>
                    (not_lt_of_ge hπs.2.2.2) (hrc.1.2.2 π ⟨hπs.1, hπs.2.1⟩ hd)
                  have hnotC : ¬ π ∣ rowC F n slope h p.1 p.2 x := fun hd =>
                    (not_lt_of_ge hπs.2.2.2) (hrc.2.2.2 π ⟨hπs.1, hπs.2.1⟩ hd)
                  have hXeq : (inj x).1 = p.1 * rowA F n slope h p.1 p.2 x := rfl
                  have hYeq : affine F slope h (inj x).1 = p.2 * rowC F n slope h p.1 p.2 x := by
                    have hd := (rowParamEquiv_div_eq hh hR1.1.1 hR2.1.1 hcop hdeg_lt
                      ⟨x.1, hm_eq ▸ x.2⟩).2
                    have hmul := EuclideanDomain.mul_div_cancel' hR2.1.1.ne_zero hdiv_x.2
                    rw [← hmul, hd]; rfl
                  rintro (hX | hY)
                  · rw [hXeq] at hX; exact (hprime.dvd_mul.mp hX).elim hnot1 hnotA
                  · rw [hYeq] at hY; exact (hprime.dvd_mul.mp hY).elim hnot2 hnotC
                rw [ite_eq_left hav]
              · rw [ite_eq_right hrc]; split_ifs <;> norm_num
        _ ≤ ∑ A : M F n,
              anchoredInd slope h p.1 p.2 A *
                anchoredAvoidMask slope h (offMarkPrimes F p.1 p.2 y) A :=
              sum_le_sum_of_injective inj hinj
                (fun A => anchoredInd slope h p.1 p.2 A *
                  anchoredAvoidMask slope h (offMarkPrimes F p.1 p.2 y) A)
                (fun _ => by unfold anchoredInd anchoredAvoidMask; split_ifs <;> positivity)
    have hcomp := anchored_fixed_degree_exp_comparison hq hc hκ0 hκc n y u₀ v₀ h2c hy
      slope h p.1 p.2 hR1.1.1 hR2.1.1 hcop hR1.1.2 hR2.1.2
    have hoff : offMarkPrimes F p.1 p.2 y = smallPrimes (F := F) y :=
      offMarkPrimes_eq_smallPrimes_of_rough (Finset.mem_filter.mp hp1).1 (Finset.mem_filter.mp hp2).1
    rw [hoff] at hcomp
    have hmod_eq : anchoredRoughModel n h p.1 p.2 (smallPrimes (F := F) y) =
        q ^ (n - u₀ - v₀) * modelAvoid h (smallPrimes (F := F) y) := by
      unfold anchoredRoughModel
      rw [hR1.1.1.natDegree_mul hR2.1.1, hR1.1.2, hR2.1.2, Nat.sub_sub]
    have hmod0 : 0 ≤ modelAvoid h (smallPrimes (F := F) y) :=
      Finset.prod_nonneg fun π _ => localSurvival_nonneg π h
    have hexp1 : Real.exp (-((1 - 2 * c) / 8) / κ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [h12c]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hκ0.le)
    have hav_le : anchoredAvoidCount n slope h p.1 p.2 (offMarkPrimes F p.1 p.2 y) ≤
        (1 + (3 : ℝ) ^ 11) * (q ^ (n - u₀ - v₀) * modelAvoid h (smallPrimes (F := F) y)) := by
      rw [hoff]
      have h1 := (abs_le.mp hcomp).2
      rw [hmod_eq] at h1
      have h2 : (3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * c) / 8) / κ) ≤ (3 : ℝ) ^ 11 := by
        have := mul_le_mul_of_nonneg_left hexp1 (show (0 : ℝ) ≤ (3 : ℝ) ^ 11 by positivity)
        simpa using this
      nlinarith [mul_nonneg (pow_nonneg hqpos.le (n - u₀ - v₀)) hmod0]
    calc
      |𝔼 x : V F (n - u₀ - v₀), _|
          ≤ anchoredAvoidCount n slope h p.1 p.2 (offMarkPrimes F p.1 p.2 y) / q ^ (n - u₀ - v₀) := hexp_le
      _ ≤ ((1 + (3 : ℝ) ^ 11) * (q ^ (n - u₀ - v₀) * modelAvoid h (smallPrimes (F := F) y))) /
            q ^ (n - u₀ - v₀) := div_le_div_of_nonneg_right hav_le (pow_nonneg hqpos.le _)
      _ = (1 + (3 : ℝ) ^ 11) * modelAvoid h (smallPrimes (F := F) y) := by
            field_simp [(pow_pos hqpos (n - u₀ - v₀)).ne']
      _ ≤ (1 + (3 : ℝ) ^ 11) * (mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (modelAvoid_smallPrimes_le hq y hh.1) (by positivity)
      _ = (1 + (3 : ℝ) ^ 11) * mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2 := by ring
  -- Bound `#admissibleRowPairs ≤ q^(u₀ + v₀) / (y + 1)^2`.
  have hcard_pairs : ((admissibleRowPairs F y h u₀ v₀).card : ℝ) ≤
      q ^ (u₀ + v₀) / ((y : ℝ) + 1) ^ 2 := by
    have hsub : (admissibleRowPairs F y h u₀ v₀).card ≤
        (roughAtDeg F u₀ y).card * (roughAtDeg F v₀ y).card := by
      calc
        (admissibleRowPairs F y h u₀ v₀).card
            ≤ (roughAtDeg F u₀ y ×ˢ roughAtDeg F v₀ y).card := Finset.card_filter_le _ _
        _ = (roughAtDeg F u₀ y).card * (roughAtDeg F v₀ y).card := Finset.card_product _ _
    have hR : ((admissibleRowPairs F y h u₀ v₀).card : ℝ) ≤
        ((roughAtDeg F u₀ y).card : ℝ) * ((roughAtDeg F v₀ y).card : ℝ) := by exact_mod_cast hsub
    have h1 := card_roughAtDeg_le_div_succ (F := F) u₀ y hu₀
    have h2 := card_roughAtDeg_le_div_succ (F := F) v₀ y hv₀
    calc
      ((admissibleRowPairs F y h u₀ v₀).card : ℝ)
          ≤ (q ^ u₀ / ((y : ℝ) + 1)) * (q ^ v₀ / ((y : ℝ) + 1)) :=
            hR.trans (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity))
      _ = q ^ (u₀ + v₀) / ((y : ℝ) + 1) ^ 2 := by rw [pow_add, div_mul_div_comm, ← sq]
  unfold singleRowSum
  have hSpos : 0 < singularSeries F h := singularSeries_pos F (by omega) hh.1
  have hMpos : 0 < mertensModelConst F := mertensModelConst_pos hq
  calc
    (q ^ (u₀ + v₀))⁻¹ * ∑ p ∈ admissibleRowPairs F y h u₀ v₀, |𝔼 x : V F (n - u₀ - v₀), _|
        ≤ (q ^ (u₀ + v₀))⁻¹ * ∑ _p ∈ admissibleRowPairs F y h u₀ v₀,
            ((1 + (3 : ℝ) ^ 11) * mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow_le) (by positivity)
    _ = (q ^ (u₀ + v₀))⁻¹ * ((admissibleRowPairs F y h u₀ v₀).card : ℝ) *
          ((1 + (3 : ℝ) ^ 11) * mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (q ^ (u₀ + v₀))⁻¹ * (q ^ (u₀ + v₀) / ((y : ℝ) + 1) ^ 2) *
          ((1 + (3 : ℝ) ^ 11) * mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2) := by
          gcongr
    _ = (1 + (3 : ℝ) ^ 11) * mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 4 := by
          have hqne : q ^ (u₀ + v₀) ≠ 0 := (pow_pos hqpos _).ne'
          field_simp [hqne]

/-- **Unconditional Near-Diagonal Band Vanishing (`0 ≤ v₀ - u₀ < √n`, `u₀ + v₀ > 0`)**:
Summing `singleRowSum F n (roughCutoff κ n) slope h u₀ v₀` over all near-diagonal degree pairs
with `u₀ ≤ v₀`, `u₀ + v₀ > 0`, `v₀ - u₀ < √n`, and `u₀ + v₀ ≤ (1 - δ) n`, normalized by
`n^2 / singularSeries F h`, vanishes uniformly (`≤ O_F(1 / (κ^4 √n)) → 0`)! -/
theorem near_diagonal_singleRow_vanishes (hq : 3 ≤ Fintype.card F) {δ : ℚ} (hδ : 0 < δ) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      (n : ℝ) ^ 2 / singularSeries F h *
        ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if u₀ ≤ v₀ ∧ 0 < u₀ + v₀ ∧ ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) then
            singleRowSum F n (roughCutoff κ n) slope h u₀ v₀
          else 0) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  let δ' : ℝ := min (δ : ℝ) 1
  have hδ'pos : 0 < δ' := lt_min hδR zero_lt_one
  have hδ'le1 : δ' ≤ 1 := min_le_right _ _
  have hδ'le : δ' ≤ (δ : ℝ) := min_le_left _ _
  intro ε hε
  let κ₀ : ℝ := min (1 / 2) (δ' / 56)
  have hκ₀ : 0 < κ₀ := lt_min (by norm_num) (by positivity)
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  have hκ1 : κ < 1 := lt_of_le_of_lt (hκle.trans (min_le_left _ _)) (by norm_num)
  have hκ56 : κ ≤ δ' / 56 := hκle.trans (min_le_right _ _)
  let C : ℝ := (1 + (3 : ℝ) ^ 11) * mertensModelConst F
  have hC0 : 0 ≤ C := by dsimp only [C]; have := mertensModelConst_pos hq; positivity
  -- Take `N` large enough that `√n ≤ κ n` (so `u₀ = 0, 1 ≤ v₀ < √n` is empty) and `4 C / (κ^4 √n) ≤ ε`.
  let M : ℝ := max (max 4 (4 / κ ^ 2)) ((4 * C / (κ ^ 4 * ε) + 1) ^ 2)
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil M + 1, fun n hn slope h hh => ?_⟩
  have hnR_ge : M ≤ (n : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast (show Nat.ceil M ≤ n by omega))
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hnR_ge
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn_pos
  set y := roughCutoff κ n
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
  have hy_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
  -- Check `Real.sqrt n ≤ y`: since `4 / κ^2 ≤ n`, `2 / κ ≤ √n`, so `√n + 1 ≤ κ n`, hence `√n ≤ ⌊κ n⌋ = y`.
  have hsq_le_y : Real.sqrt (n : ℝ) ≤ (y : ℝ) := by
    have h4κ : 4 / κ ^ 2 ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hnR_ge
    have h2κ : 2 / κ ≤ Real.sqrt (n : ℝ) := by
      have hsq : (2 / κ) ^ 2 ≤ (n : ℝ) := by rw [div_pow]; norm_num; linarith
      exact Real.le_sqrt_of_sq_le hsq
    have hmul : 2 * Real.sqrt (n : ℝ) ≤ κ * (n : ℝ) := by
      have h1 : 2 ≤ Real.sqrt (n : ℝ) * κ := (div_le_iff₀ hκpos).mp h2κ
      have h2 := mul_le_mul_of_nonneg_right h1 hsqn_pos.le
      have h3 : Real.sqrt (n : ℝ) * κ * Real.sqrt (n : ℝ) = κ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      rw [h3, Real.mul_self_sqrt (Nat.cast_nonneg n)] at h2
      linarith
    have hsq1 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
      exact Real.le_sqrt_of_sq_le this
    linarith
  have hSpos : 0 < singularSeries F h := singularSeries_pos F (by omega) hh.1
  have hterm_nonneg : 0 ≤ (n : ℝ) ^ 2 / singularSeries F h *
      ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if u₀ ≤ v₀ ∧ 0 < u₀ + v₀ ∧ ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
            (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) then
          singleRowSum F n y slope h u₀ v₀
        else 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact singleRowSum_nonneg n y slope h _ _
      · exact le_rfl)
  change |(n : ℝ) ^ 2 / singularSeries F h * _| ≤ ε
  rw [abs_of_nonneg hterm_nonneg]
  -- Bound each inner sum over `v₀` for fixed `u₀`.
  have hinner : ∀ u₀ ∈ Finset.range (n + 1),
      (∑ v₀ ∈ Finset.range (n + 1),
        if u₀ ≤ v₀ ∧ 0 < u₀ + v₀ ∧ ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
            (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) then
          singleRowSum F n y slope h u₀ v₀
        else 0) ≤
      (Real.sqrt (n : ℝ) + 1) * (C * singularSeries F h / ((y : ℝ) + 1) ^ 4) := by
    intro u₀ _
    let S_v := (Finset.range (n + 1)).filter fun v₀ =>
      u₀ ≤ v₀ ∧ 0 < u₀ + v₀ ∧ ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
        (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ)
    rw [← Finset.sum_filter]
    have hSv_card : (S_v.card : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
      have hsub : S_v ⊆ Finset.Icc u₀ (u₀ + Nat.floor (Real.sqrt (n : ℝ))) := by
        intro v₀ hv₀
        obtain ⟨_, huv, _, hdiff, _⟩ := Finset.mem_filter.mp hv₀
        have hfl : v₀ - u₀ ≤ Nat.floor (Real.sqrt (n : ℝ)) :=
          Nat.le_floor hdiff.le
        exact Finset.mem_Icc.mpr ⟨huv, by omega⟩
      have hc : S_v.card ≤ Nat.floor (Real.sqrt (n : ℝ)) + 1 :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hcR : (S_v.card : ℝ) ≤ (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) + 1 := by exact_mod_cast hc
      linarith [Nat.floor_le hsqn_pos.le]
    have heach : ∀ v₀ ∈ S_v,
        singleRowSum F n y slope h u₀ v₀ ≤ C * singularSeries F h / ((y : ℝ) + 1) ^ 4 := by
      intro v₀ hv₀
      obtain ⟨_, huv, hpos, hdiff, hsum⟩ := Finset.mem_filter.mp hv₀
      have hv1 : 1 ≤ v₀ := by omega
      rcases Nat.eq_zero_or_pos u₀ with rfl | hu1
      · -- `u₀ = 0, 1 ≤ v₀ < √n ≤ y`: `roughAtDeg F v₀ y = ∅`, so `singleRowSum = 0`!
        have hv_le_y : v₀ ≤ y := by
          have : (v₀ : ℝ) ≤ (y : ℝ) := by simp at hdiff; linarith
          exact_mod_cast this
        have hemp : admissibleRowPairs F y h 0 v₀ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          have hc0 := card_roughAtDeg_eq_zero_of_le (F := F) hv1 hv_le_y
          rw [Finset.card_eq_zero] at hc0
          rw [hc0] at hp2; exact Finset.notMem_empty _ hp2
        unfold singleRowSum
        rw [hemp, Finset.sum_empty, mul_zero]; positivity
      · have hsum' : (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - δ') * (n : ℝ) :=
          hsum.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
        have huv_lt : u₀ + v₀ < n := by
          have h1 : ((u₀ + v₀ : ℕ) : ℝ) < (n : ℝ) := by
            push_cast; nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr hn_pos]
          exact_mod_cast h1
        exact singleRowSum_upper_sieve_le hq hδ'pos hδ'le1 hκpos hκ56 hy_le hsum' huv_lt
          hu1 hv1 hh
    calc
      (∑ v₀ ∈ S_v, singleRowSum F n y slope h u₀ v₀)
          ≤ ∑ _v₀ ∈ S_v, (C * singularSeries F h / ((y : ℝ) + 1) ^ 4) := Finset.sum_le_sum heach
      _ = (S_v.card : ℝ) * (C * singularSeries F h / ((y : ℝ) + 1) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt (n : ℝ) + 1) * (C * singularSeries F h / ((y : ℝ) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_right hSv_card (by positivity)
  have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
    exact Real.le_sqrt_of_sq_le this
  have hsq_big : 4 * C / (κ ^ 4 * ε) + 1 ≤ Real.sqrt (n : ℝ) := by
    have h1 : (4 * C / (κ ^ 4 * ε) + 1) ^ 2 ≤ (n : ℝ) := (le_max_right _ _).trans hnR_ge
    exact Real.le_sqrt_of_sq_le h1
  have hy4 : (κ * (n : ℝ)) ^ 4 ≤ ((y : ℝ) + 1) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hy_gt.le 4
  have htot :
      (n : ℝ) ^ 2 / singularSeries F h *
        ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          (if u₀ ≤ v₀ ∧ 0 < u₀ + v₀ ∧ ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) then
            singleRowSum F n y slope h u₀ v₀
          else 0) ≤ 4 * C / (κ ^ 4 * Real.sqrt (n : ℝ)) := by
    have hsum_u :
        (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if u₀ ≤ v₀ ∧ 0 < u₀ + v₀ ∧ ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) then
            singleRowSum F n y slope h u₀ v₀
          else 0) ≤
        ((n : ℝ) + 1) * ((Real.sqrt (n : ℝ) + 1) * (C * singularSeries F h / ((y : ℝ) + 1) ^ 4)) := by
      calc
        _ ≤ ∑ _u₀ ∈ Finset.range (n + 1),
              ((Real.sqrt (n : ℝ) + 1) * (C * singularSeries F h / ((y : ℝ) + 1) ^ 4)) :=
            Finset.sum_le_sum hinner
        _ = ((n + 1 : ℕ) : ℝ) * ((Real.sqrt (n : ℝ) + 1) *
              (C * singularSeries F h / ((y : ℝ) + 1) ^ 4)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((n : ℝ) + 1) * _ := by push_cast; rfl
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hsq1_le : Real.sqrt (n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    calc
      (n : ℝ) ^ 2 / singularSeries F h * _
          ≤ (n : ℝ) ^ 2 / singularSeries F h *
              (((n : ℝ) + 1) * ((Real.sqrt (n : ℝ) + 1) *
                (C * singularSeries F h / ((y : ℝ) + 1) ^ 4))) :=
            mul_le_mul_of_nonneg_left hsum_u (by positivity)
      _ ≤ (n : ℝ) ^ 2 / singularSeries F h *
              ((2 * (n : ℝ)) * ((2 * Real.sqrt (n : ℝ)) *
                (C * singularSeries F h / (κ * (n : ℝ)) ^ 4))) := by
            gcongr
      _ = 4 * C * Real.sqrt (n : ℝ) / (κ ^ 4 * (n : ℝ)) := by
            have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
            field_simp [hSpos.ne', hκpos.ne', hn0]; ring
      _ = 4 * C / (κ ^ 4 * Real.sqrt (n : ℝ)) := by
            have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
            rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 hκpos.ne') hn0)
              (mul_ne_zero (pow_ne_zero 4 hκpos.ne') hsqn_pos.ne')]
            calc
              4 * C * Real.sqrt (n : ℝ) * (κ ^ 4 * Real.sqrt (n : ℝ))
                  = 4 * C * (κ ^ 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by ring
              _ = 4 * C * (κ ^ 4 * (n : ℝ)) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  refine htot.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h1 : 4 * C / (κ ^ 4 * ε) ≤ Real.sqrt (n : ℝ) := by linarith
  have h2 := (div_le_iff₀ (show 0 < κ ^ 4 * ε by positivity)).mp h1
  linarith

/-! ### 2.5 Exact Polynomial Single-Row Bridge & Unconditional Reduction of Field #9 -/

/-- **Narrowly-Typed Polynomial-Level Single-Row Cancellation Bridge (Equations (2.10)–(2.11))**:
Captures ONLY the pure polynomial single-row cancellation bound `singleRowSum F n y slope h u₀ v₀`
on `u₀ ≤ v₀` with `(u₀ = 0 ∧ v₀ = 0) ∨ (√n ≤ v₀ - u₀)` in the Prop 3.3 wedge
`5 v₀ - u₀ ≤ (2 - δ) n`, `u₀ + v₀ ≤ (1 - δ) n` (at `L = 5`).
All discrepancy machinery, `modelMeasure` Dickman–Buchstab decay, `ZRawType` divisor expansion,
non-squarefree/shared-prime tail, affine swap, Mertens upper bound, and near-diagonal band
elimination are proved 100% unconditionally above and below! -/
structure Prop33PolynomialSingleRowBridge (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  single_row_bound :
    ∀ δ : ℚ, 0 < δ →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧
        ∀ κ > 0, ∃ (C₂ c : ℝ), 0 ≤ C₂ ∧ 0 < c ∧
          ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            ∀ u₀ v₀ : ℕ,
              u₀ ≤ v₀ →
              ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) →
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) →
              5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) →
              singleRowSum F n (roughCutoff κ n) slope h u₀ v₀ ≤
                C₁ * κ ^ 5 *
                  (((admissibleRowPairs F (roughCutoff κ n) h u₀ v₀).card : ℝ) /
                    (Fintype.card F : ℝ) ^ (u₀ + v₀)) *
                  modelAvoid h (smallPrimes (F := F) (roughCutoff κ n)) +
                C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))

omit [Fintype F] in
private theorem abs_moebius_le_one (f : F[X]) : |(moebius F f : ℝ)| ≤ 1 := by
  unfold moebius
  by_cases hs : Squarefree f
  · rw [hs.moebius_eq]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hs]; simp

omit [Fintype F] in
private def V_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) : V F m₁ ≃ V F m₂ := by
  cases h; exact Equiv.refl _

omit [Fintype F] in
private theorem V_cast_val {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : V F m₁) :
    (V_cast h x).1 = x.1 := by
  cases h; rfl

private theorem rat_le_of_cast_real {a b : ℚ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := by
  exact_mod_cast h

/-- Helper: bound the `u₀ ≤ v₀` (or arbitrary predicate `P : ℕ → ℕ → Prop`) half of the empirical
`ZRawType × ZRawType` divisor-row sum by `q^n * ∑ singleRowSum + 4^⌊1/κ⌋ * (3 n q^(n - y - 1))`. -/
theorem abs_pairSum_ZRaw_filtered_le
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    (I J : Set ℝ) (f g : ℝ → ℝ)
    (hf : ∀ t ∈ I, |f t| ≤ 1) (hg : ∀ t ∈ J, |g t| ≤ 1)
    (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hlt : ∀ u₀ v₀ : ℕ, (u₀ : ℝ) / (n : ℝ) ∈ I → (v₀ : ℝ) / (n : ℝ) ∈ J → P u₀ v₀ → u₀ + v₀ < n)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope) :
    let y := roughCutoff κ n
    |∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ P u₀ v₀ then
          f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
            ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
              ∑ A : M F n,
                if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    Squarefree (A.1 * affine F slope h A.1) ∧
                    p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                  (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
                else 0
        else 0| ≤
      (Fintype.card F : ℝ) ^ n *
        (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ P u₀ v₀ then
            singleRowSum F n y slope h u₀ v₀
          else 0) +
      (4 : ℝ) ^ (Nat.floor (1 / κ)) * (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - y - 1)) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let Bad : Finset (M F n) := Finset.univ.filter fun A : M F n =>
    (∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)) ∧
      ¬ Squarefree (A.1 * affine F slope h A.1)
  -- For each `(u₀, v₀)` and `p = (E, J) ∈ admissibleRowPairs`, compare the exact sum over `M F n`
  -- against the `rowParamEquiv` sum over `V F (n - u₀ - v₀)`.
  have hrow_diff : ∀ u₀ v₀ : ℕ, u₀ + v₀ < n → ∀ p ∈ admissibleRowPairs F y h u₀ v₀,
      |∑ A : M F n,
          if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
            (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
          else 0| ≤
      q ^ (n - u₀ - v₀) *
        |𝔼 x : V F (n - u₀ - v₀),
          if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
              rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
              Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0| +
      ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 := by
    intro u₀ v₀ huv_lt p hp
    obtain ⟨hpr, hcop, _, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
    have hR1 := mem_roughAtDeg.mp hp1
    have hR2 := mem_roughAtDeg.mp hp2
    have hdeg_lt : p.1.natDegree + p.2.natDegree < n := by rw [hR1.1.2, hR2.1.2]; exact huv_lt
    have hm_eq : n - u₀ - v₀ = n - p.1.natDegree - p.2.natDegree := by rw [hR1.1.2, hR2.1.2]
    let e := rowParamEquiv hh hR1.1.1 hR2.1.1 hcop hdeg_lt
    let eBox : V F (n - u₀ - v₀) ≃ {A : M F n // p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1} :=
      (V_cast hm_eq).trans e
    -- Rewrite the exact sum over `{A : M F n // p.1 ∣ A.1 ∧ p.2 ∣ Y}` via `eBox`.
    have hexact_eq :
        (∑ A : M F n,
          if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
            (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
          else 0) =
        ∑ x : V F (n - u₀ - v₀),
          let X := (eBox x).1.1
          let Y := affine F slope h X
          if X ∈ Rough F n y ∧ Y ∈ Rough F n y ∧ Squarefree (X * Y) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0 := by
      have h1 : (∑ A : M F n,
          if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
            (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
          else 0) =
          ∑ z : {A : M F n // p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1},
            if z.1.1 ∈ Rough F n y ∧ affine F slope h z.1.1 ∈ Rough F n y ∧
                Squarefree (z.1.1 * affine F slope h z.1.1) then
              (moebius F (z.1.1 / p.1) : ℝ) * (moebius F (affine F slope h z.1.1 / p.2) : ℝ)
            else 0 := by
        have hflt :
            (∑ A : M F n,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧ p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
              else 0) =
            ∑ A ∈ (Finset.univ : Finset (M F n)).filter (fun A => p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1),
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) then
                (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
              else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hd : p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1
          · by_cases hr : A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                Squarefree (A.1 * affine F slope h A.1)
            · simp [hd, hr]
            · simp [hd, hr]
          · simp [hd]
        rw [hflt]
        symm
        refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
        · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩
        · intro z₁ _ z₂ _ hEq; exact Subtype.ext hEq
        · intro A hA; exact ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1, ← eBox.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hdiv := rowParamEquiv_div_eq hh hR1.1.1 hR2.1.1 hcop hdeg_lt (V_cast hm_eq x)
      have hAeq : rowA F n slope h p.1 p.2 (V_cast hm_eq x) = rowA F n slope h p.1 p.2 x := by
        unfold rowA; rw [V_cast_val]
      have hCeq : rowC F n slope h p.1 p.2 (V_cast hm_eq x) = rowC F n slope h p.1 p.2 x := by
        unfold rowC; rw [V_cast_val]
      change (if (eBox x).1.1 ∈ Rough F n y ∧ affine F slope h (eBox x).1.1 ∈ Rough F n y ∧
            Squarefree ((eBox x).1.1 * affine F slope h (eBox x).1.1) then
          (moebius F ((eBox x).1.1 / p.1) : ℝ) * (moebius F (affine F slope h (eBox x).1.1 / p.2) : ℝ)
        else 0) = _
      rw [show (eBox x).1.1 / p.1 = rowA F n slope h p.1 p.2 x from hdiv.1.trans hAeq,
        show affine F slope h (eBox x).1.1 / p.2 = rowC F n slope h p.1 p.2 x from hdiv.2.trans hCeq]
    -- Rewrite the `rowParam` expectation multiplied by `q^(n - u₀ - v₀)`.
    have hrow_eq :
        q ^ (n - u₀ - v₀) *
          (𝔼 x : V F (n - u₀ - v₀),
            if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
              (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
            else 0) =
        ∑ x : V F (n - u₀ - v₀),
          if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
              rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
              Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0 := by
      rw [Fintype.expect_eq_sum_div_card, card_V, Nat.cast_pow]
      exact mul_div_cancel₀ _ (pow_pos hqpos _).ne'
    -- Bound the difference pointwise by the indicator of `(eBox x).1 ∈ Bad`.
    have hdiff_pt : ∀ x : V F (n - u₀ - v₀),
        |(let X := (eBox x).1.1
          let Y := affine F slope h X
          if X ∈ Rough F n y ∧ Y ∈ Rough F n y ∧ Squarefree (X * Y) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0) -
         (if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
              rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
              Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0)| ≤
        if (eBox x).1 ∈ Bad then (1 : ℝ) else 0 := by
      intro x
      dsimp only
      set X := (eBox x).1.1
      set Y := affine F slope h X
      set Ax := rowA F n slope h p.1 p.2 x
      set Cx := rowC F n slope h p.1 p.2 x
      have hXeq : X = p.1 * Ax := by
        change p.1 * rowA F n slope h p.1 p.2 (V_cast hm_eq x) = p.1 * rowA F n slope h p.1 p.2 x
        unfold rowA; rw [V_cast_val]
      have hYeq : Y = p.2 * Cx := by
        have hdiv := (rowParamEquiv_div_eq hh hR1.1.1 hR2.1.1 hcop hdeg_lt (V_cast hm_eq x)).2
        have hCeq : rowC F n slope h p.1 p.2 (V_cast hm_eq x) = rowC F n slope h p.1 p.2 x := by
          unfold rowC; rw [V_cast_val]
        have hmul := EuclideanDomain.mul_div_cancel' hR2.1.1.ne_zero (eBox x).2.2
        change affine F slope h (eBox x).1.1 = p.2 * rowC F n slope h p.1 p.2 x
        rw [← hmul, show affine F slope h (eBox x).1.1 / p.2 = rowC F n slope h p.1 p.2 x from hdiv.trans hCeq]
      have hX_M : X ∈ M F n := (eBox x).1.2
      have hY_M : Y ∈ M F n := (affine_mem_M_iff F hh).mpr hX_M
      have hAx_M : Ax ∈ M F (n - u₀) := by
        have hAm : Ax.Monic := hR1.1.1.of_mul_monic_left (hXeq.symm ▸ hX_M.1)
        have hAd : Ax.natDegree = n - u₀ := by
          have hd := congrArg Polynomial.natDegree hXeq
          rw [hX_M.2, hR1.1.1.natDegree_mul hAm, hR1.1.2] at hd; omega
        exact ⟨hAm, hAd⟩
      have hCx_M : Cx ∈ M F (n - v₀) := by
        have hCm : Cx.Monic := hR2.1.1.of_mul_monic_left (hYeq.symm ▸ hY_M.1)
        have hCd : Cx.natDegree = n - v₀ := by
          have hd := congrArg Polynomial.natDegree hYeq
          rw [hY_M.2, hR2.1.1.natDegree_mul hCm, hR2.1.2] at hd; omega
        exact ⟨hCm, hCd⟩
      by_cases h1 : X ∈ Rough F n y ∧ Y ∈ Rough F n y ∧ Squarefree (X * Y)
      · have h2 : Ax ∈ Rough F (n - u₀) y ∧ Cx ∈ Rough F (n - v₀) y ∧ Squarefree (Ax * Cx) := by
          have hsqAC : Squarefree (Ax * Cx) := by
            have hmul : X * Y = (p.1 * p.2) * (Ax * Cx) := by rw [hXeq, hYeq]; ring
            exact (hmul ▸ h1.2.2).of_mul_right
          refine ⟨⟨hAx_M, hsqAC.of_mul_left, fun π hπ hd =>
              h1.1.2.2 π hπ (hXeq ▸ dvd_mul_of_dvd_right hd p.1)⟩,
            ⟨hCx_M, hsqAC.of_mul_right, fun π hπ hd =>
              h1.2.1.2.2 π hπ (hYeq ▸ dvd_mul_of_dvd_right hd p.2)⟩, hsqAC⟩
        rw [ite_eq_left h1, ite_eq_left h2, sub_self, abs_zero]
        split_ifs <;> norm_num
      · by_cases h2 : Ax ∈ Rough F (n - u₀) y ∧ Cx ∈ Rough F (n - v₀) y ∧ Squarefree (Ax * Cx)
        · -- `h2` holds and `h1` fails ⇒ `(eBox x).1 ∈ Bad`!
          have hav : ∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ X ∨ π ∣ Y) := by
            intro π hπ
            obtain ⟨hπm, hπi, hπd⟩ := mem_smallPrimes.mp hπ
            have hprime : Prime π := irreducible_iff_prime.mp hπi
            have hn1 : ¬ π ∣ p.1 := fun hd => (not_lt_of_ge hπd) (hR1.2.2 π ⟨hπm, hπi⟩ hd)
            have hn2 : ¬ π ∣ p.2 := fun hd => (not_lt_of_ge hπd) (hR2.2.2 π ⟨hπm, hπi⟩ hd)
            have hnA : ¬ π ∣ Ax := fun hd => (not_lt_of_ge hπd) (h2.1.2.2 π ⟨hπm, hπi⟩ hd)
            have hnC : ¬ π ∣ Cx := fun hd => (not_lt_of_ge hπd) (h2.2.1.2.2 π ⟨hπm, hπi⟩ hd)
            rintro (hd | hd)
            · rw [hXeq] at hd; exact (hprime.dvd_mul.mp hd).elim hn1 hnA
            · rw [hYeq] at hd; exact (hprime.dvd_mul.mp hd).elim hn2 hnC
          have hnsq : ¬ Squarefree (X * Y) := by
            intro hsq
            apply h1
            refine ⟨(rough_iff_no_smallPrime n y X).mpr ⟨hX_M, hsq.of_mul_left,
                fun π hπ hd => hav π hπ (Or.inl hd)⟩,
              (rough_iff_no_smallPrime n y Y).mpr ⟨hY_M, hsq.of_mul_right,
                fun π hπ hd => hav π hπ (Or.inr hd)⟩, hsq⟩
          have hbad : (eBox x).1 ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, hnsq⟩
          rw [ite_eq_right h1, ite_eq_left h2, zero_sub, abs_neg, abs_mul, ite_eq_left hbad]
          have hm1 := abs_moebius_le_one Ax
          have hm2 := abs_moebius_le_one Cx
          nlinarith [abs_nonneg (moebius F Ax : ℝ), abs_nonneg (moebius F Cx : ℝ)]
        · rw [ite_eq_right h1, ite_eq_right h2, sub_self, abs_zero]
          split_ifs <;> norm_num
    have hbad_sum :
        (∑ x : V F (n - u₀ - v₀), if (eBox x).1 ∈ Bad then (1 : ℝ) else 0) ≤
          ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 := by
      have hinj : Function.Injective (fun x : V F (n - u₀ - v₀) => (eBox x).1) :=
        fun x₁ x₂ hEq => eBox.injective (Subtype.ext hEq)
      calc
        (∑ x : V F (n - u₀ - v₀), if (eBox x).1 ∈ Bad then (1 : ℝ) else 0)
            = ∑ x : V F (n - u₀ - v₀),
                if (eBox x).1 ∈ Bad ∧ p.1 ∣ (eBox x).1.1 ∧ p.2 ∣ affine F slope h (eBox x).1.1 then
                  (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun x _ => by simp [(eBox x).2]
        _ ≤ ∑ A : M F n,
              if A ∈ Bad ∧ p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 :=
              sum_le_sum_of_injective (fun x : V F (n - u₀ - v₀) => (eBox x).1) hinj
                (fun A => if A ∈ Bad ∧ p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0)
                (fun _ => by split_ifs <;> norm_num)
        _ = ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 := by
              have hbf : (Finset.univ.filter fun A : M F n => A ∈ Bad) = Bad := by ext A; simp
              rw [← hbf, Finset.sum_filter]
              refine Finset.sum_congr rfl fun A _ => by
                by_cases hA : A ∈ Bad <;> simp [hA]
    -- Combine triangle inequality on `S_exact = S_row + (S_exact - S_row)`.
    rw [hexact_eq]
    have htri :
        |∑ x : V F (n - u₀ - v₀),
          let X := (eBox x).1.1
          let Y := affine F slope h X
          if X ∈ Rough F n y ∧ Y ∈ Rough F n y ∧ Squarefree (X * Y) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0| ≤
        |∑ x : V F (n - u₀ - v₀),
          if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
              rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
              Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0| +
        ∑ x : V F (n - u₀ - v₀), if (eBox x).1 ∈ Bad then (1 : ℝ) else 0 := by
      have hsub := abs_sub_abs_le_abs_sub
        (∑ x : V F (n - u₀ - v₀),
          let X := (eBox x).1.1
          let Y := affine F slope h X
          if X ∈ Rough F n y ∧ Y ∈ Rough F n y ∧ Squarefree (X * Y) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0)
        (∑ x : V F (n - u₀ - v₀),
          if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
              rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
              Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0)
      rw [← Finset.sum_sub_distrib] at hsub
      have hdiff_le :
          |∑ x : V F (n - u₀ - v₀),
            ((let X := (eBox x).1.1
              let Y := affine F slope h X
              if X ∈ Rough F n y ∧ Y ∈ Rough F n y ∧ Squarefree (X * Y) then
                (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                  (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
              else 0) -
             (if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                  rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                  Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                  (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
              else 0))| ≤
          ∑ x : V F (n - u₀ - v₀), if (eBox x).1 ∈ Bad then (1 : ℝ) else 0 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hdiff_pt x)
      linarith
    have hrow_abs :
        |∑ x : V F (n - u₀ - v₀),
          if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
              rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
              Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0| =
        q ^ (n - u₀ - v₀) *
          |𝔼 x : V F (n - u₀ - v₀),
            if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
              (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
            else 0| := by
      rw [← hrow_eq, abs_mul, abs_of_pos (pow_pos hqpos _)]
    linarith
  -- Sum over `(u₀, v₀)` and `p ∈ admissibleRowPairs`, bounding the total `Bad` count by `4^⌊1/κ⌋ * |Bad|`.
  have hBad_tot :
      (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
          ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0) ≤
      (4 : ℝ) ^ (Nat.floor (1 / κ)) * (3 * (n : ℝ) * q ^ (n - y - 1)) := by
    have hswap :
        (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
            ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0) =
        ∑ A ∈ Bad,
          ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
            ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
              if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 := by
      calc
        _ = ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
              ∑ A ∈ Bad, ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun v₀ _ => Finset.sum_comm
        _ = ∑ u₀ ∈ Finset.range (n + 1), ∑ A ∈ Bad, ∑ v₀ ∈ Finset.range (n + 1),
              ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun u₀ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    have heach_bad : ∀ A ∈ Bad,
        (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
            if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0) ≤
        (4 : ℝ) ^ (Nat.floor (1 / κ)) := by
      intro A hA
      obtain ⟨_, hav, _⟩ := Finset.mem_filter.mp hA
      have hYmem : affine F slope h A.1 ∈ M F n := (affine_mem_M_iff F hh).mpr A.2
      have hcX := card_factorSet_le_floor_inv hκ0 hκ1 hn A.2 fun π hπ hd => hav π hπ (Or.inl hd)
      have hcY := card_factorSet_le_floor_inv hκ0 hκ1 hn hYmem fun π hπ hd => hav π hπ (Or.inr hd)
      have hle_prod :
          (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
            ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
              if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0) ≤
          ∑ p ∈ ((squarefreeRoughDivisors F y n).filter fun E => E ∣ A.1) ×ˢ
                ((squarefreeRoughDivisors F y n).filter fun J => J ∣ affine F slope h A.1), (1 : ℝ) := by
        have hdisj : (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
            (fun uv => admissibleRowPairs F y h uv.1 uv.2) := by
          intro uv₁ _ uv₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
          have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
          have hd1 := (mem_roughAtDeg.mp h1.1).1.2.symm.trans (mem_roughAtDeg.mp h2.1).1.2
          have hd2 := (mem_roughAtDeg.mp h1.2).1.2.symm.trans (mem_roughAtDeg.mp h2.2).1.2
          exact hne (Prod.ext hd1 hd2)
        have hEq1 :
            (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
              ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0) =
            ∑ p ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).biUnion
              fun uv => admissibleRowPairs F y h uv.1 uv.2).filter (fun p => p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1),
              (1 : ℝ) := by
          rw [Finset.sum_filter, Finset.sum_biUnion hdisj, Finset.sum_product]
        rw [hEq1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => zero_le_one)
        obtain ⟨hpU, h1, h2⟩ := Finset.mem_filter.mp hp
        obtain ⟨⟨u₀, v₀⟩, huv, hpuv⟩ := Finset.mem_biUnion.mp hpU
        obtain ⟨hu₀, hv₀⟩ := Finset.mem_product.mp huv
        have hu_le : u₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₀)
        have hv_le : v₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv₀)
        have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hpuv).1
        have hR1 := mem_roughAtDeg.mp hpr.1
        have hR2 := mem_roughAtDeg.mp hpr.2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_squarefreeRoughDivisors.mpr
            ⟨hR1.1.1, hR1.2.1, hR1.1.2.le.trans hu_le,
              ((AsymmetricRough.mem_rough_iff_factors u₀ y).mp hR1).2.2⟩, h1⟩,
          Finset.mem_filter.mpr ⟨mem_squarefreeRoughDivisors.mpr
            ⟨hR2.1.1, hR2.2.1, hR2.1.2.le.trans hv_le,
              ((AsymmetricRough.mem_rough_iff_factors v₀ y).mp hR2).2.2⟩, h2⟩⟩
      refine hle_prod.trans ?_
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul]
      have h1 : (((squarefreeRoughDivisors F y n).filter fun E => E ∣ A.1).card : ℝ) ≤
          (2 : ℝ) ^ (Nat.floor (1 / κ)) := by
        have hnat := (card_squarefreeRoughDivisors_dvd_le (y := y) (D := n) A.2).trans
          (Nat.pow_le_pow_right (by decide) hcX)
        exact_mod_cast hnat
      have h2 : (((squarefreeRoughDivisors F y n).filter fun J => J ∣ affine F slope h A.1).card : ℝ) ≤
          (2 : ℝ) ^ (Nat.floor (1 / κ)) := by
        have hnat := (card_squarefreeRoughDivisors_dvd_le (y := y) (D := n) hYmem).trans
          (Nat.pow_le_pow_right (by decide) hcY)
        exact_mod_cast hnat
      calc
        _ ≤ (2 : ℝ) ^ (Nat.floor (1 / κ)) * (2 : ℝ) ^ (Nat.floor (1 / κ)) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = (4 : ℝ) ^ (Nat.floor (1 / κ)) := by rw [← mul_pow]; norm_num
    have hBadCard : (Bad.card : ℝ) ≤ 3 * (n : ℝ) * q ^ (n - y - 1) := by
      have hnat := card_noSmallPrimes_not_squarefree_mul_le (F := F) (y := y) hh
      dsimp only [Bad, q]
      exact_mod_cast hnat
    calc
      (∑ A ∈ Bad, _) ≤ ∑ _A ∈ Bad, (4 : ℝ) ^ (Nat.floor (1 / κ)) := Finset.sum_le_sum heach_bad
      _ = (Bad.card : ℝ) * (4 : ℝ) ^ (Nat.floor (1 / κ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (n : ℝ) * q ^ (n - y - 1)) * (4 : ℝ) ^ (Nat.floor (1 / κ)) :=
            mul_le_mul_of_nonneg_right hBadCard (by positivity)
      _ = (4 : ℝ) ^ (Nat.floor (1 / κ)) * (3 * (n : ℝ) * q ^ (n - y - 1)) := by ring
  -- Combine via triangle inequality over `(u₀, v₀)`.
  have hmain :
      |∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ P u₀ v₀ then
          f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
            ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
              ∑ A : M F n,
                if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    Squarefree (A.1 * affine F slope h A.1) ∧
                    p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                  (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
                else 0
        else 0| ≤
      ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        ((if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ P u₀ v₀ then
            q ^ n * singleRowSum F n y slope h u₀ v₀
          else 0) +
         ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
           ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u₀ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v₀ _ => ?_))
    by_cases hcond : (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ P u₀ v₀
    · rw [ite_eq_left hcond, ite_eq_left hcond, abs_mul, abs_mul]
      have hf1 := hf _ hcond.1
      have hg1 := hg _ hcond.2.1
      have huv_lt := hlt u₀ v₀ hcond.1 hcond.2.1 hcond.2.2
      have hfg : |f ((u₀ : ℝ) / (n : ℝ))| * |g ((v₀ : ℝ) / (n : ℝ))| ≤ 1 := by
        nlinarith [abs_nonneg (f ((u₀ : ℝ) / (n : ℝ))), abs_nonneg (g ((v₀ : ℝ) / (n : ℝ)))]
      have hsum_le :
          |∑ p ∈ admissibleRowPairs F y h u₀ v₀,
            ∑ A : M F n,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧
                  p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
              else 0| ≤
            q ^ n * singleRowSum F n y slope h u₀ v₀ +
              ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          (∑ p ∈ admissibleRowPairs F y h u₀ v₀,
              |∑ A : M F n,
                if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    Squarefree (A.1 * affine F slope h A.1) ∧
                    p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                  (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
                else 0|)
              ≤ ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                  (q ^ (n - u₀ - v₀) *
                    |𝔼 x : V F (n - u₀ - v₀),
                      if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                          rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                          Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                        (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                          (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
                      else 0| +
                    ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun p hp => hrow_diff u₀ v₀ huv_lt p hp
          _ = q ^ (n - u₀ - v₀) * (∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                |𝔼 x : V F (n - u₀ - v₀),
                  if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                      rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                      Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                    (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                      (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
                  else 0|) +
                ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                  ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = q ^ n * singleRowSum F n y slope h u₀ v₀ +
                ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                  ∑ A ∈ Bad, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then (1 : ℝ) else 0 := by
                unfold singleRowSum
                have hpow : q ^ n * (q ^ (u₀ + v₀))⁻¹ = q ^ (n - u₀ - v₀) := by
                  have hadd : (n - u₀ - v₀) + (u₀ + v₀) = n := by omega
                  have hne : q ^ (u₀ + v₀) ≠ 0 := (pow_pos hqpos _).ne'
                  conv_lhs => rw [← hadd, pow_add]
                  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
                rw [← mul_assoc, hpow]
      calc
        |f ((u₀ : ℝ) / (n : ℝ))| * |g ((v₀ : ℝ) / (n : ℝ))| * |∑ p ∈ admissibleRowPairs F y h u₀ v₀, _|
            ≤ 1 * |∑ p ∈ admissibleRowPairs F y h u₀ v₀, _| :=
              mul_le_mul_of_nonneg_right hfg (abs_nonneg _)
        _ = |∑ p ∈ admissibleRowPairs F y h u₀ v₀, _| := one_mul _
        _ ≤ _ := hsum_le
    · rw [ite_eq_right hcond, ite_eq_right hcond, abs_zero, zero_add]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  refine hmain.trans ?_
  simp_rw [Finset.sum_add_distrib]
  have hfactor :
      (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ P u₀ v₀ then
          q ^ n * singleRowSum F n y slope h u₀ v₀
        else 0) =
      q ^ n * ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ P u₀ v₀ then
          singleRowSum F n y slope h u₀ v₀
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₀ _ => by split_ifs <;> ring
  rw [hfactor]
  exact add_le_add le_rfl hBad_tot

/-- **Exact Empirical-Measure Single-Row Domination (`|M_κ(ZRaw I f, ZRaw J g)|`)**:
Expands `empiricalPairMeasure F κ n slope h (ZRawType n I f) (ZRawType n J g)` into:
1. the `u₀ ≤ v₀` single-row sums for `(slope, h)`,
2. the swapped `v₀ < u₀` single-row sums for `(slope⁻¹, invShift F slope h)`, PLUS
3. the explicit non-squarefree / shared-prime tail `2 * 4^⌊1/κ⌋ * (3 n q^(n - y - 1))`. -/
theorem abs_empiricalPairMeasure_ZRaw_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {uLo uHi vLo vHi δ : ℚ} (hδ : 0 < δ)
    (I J : Set ℝ) (f g : ℝ → ℝ)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hJ : ∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ))
    (hf : ∀ t ∈ I, |f t| ≤ 1) (hg : ∀ t ∈ J, |g t| ≤ 1)
    (hM : ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
      0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope) :
    let y := roughCutoff κ n
    |empiricalPairMeasure F κ n slope h (ZRawType n I f) (ZRawType n J g)| ≤
      (n : ℝ) ^ 2 / singularSeries F h *
        ((∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
            if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ u₀ ≤ v₀ then
              singleRowSum F n y slope h u₀ v₀
            else 0) +
         (∑ v₀ ∈ Finset.range (n + 1), ∑ u₀ ∈ Finset.range (n + 1),
            if (v₀ : ℝ) / (n : ℝ) ∈ J ∧ (u₀ : ℝ) / (n : ℝ) ∈ I ∧ v₀ < u₀ then
              singleRowSum F n y slope⁻¹ (invShift F slope h) v₀ u₀
            else 0)) +
      (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h) *
        (2 * (4 : ℝ) ^ (Nat.floor (1 / κ)) * (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - y - 1))) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hSpos : 0 < singularSeries F h := singularSeries_pos F (by omega) hh.1
  -- Exact expansion of `AsymmetricRough.pairSum` into degree pairs `(u₀, v₀)`.
  have hpair_expand :
      AsymmetricRough.pairSum n y y slope h
        (fun X Y => ZRawType n I f (AsymmetricRough.factorDegreeType X) *
          ZRawType n J g (AsymmetricRough.factorDegreeType Y)) =
      ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J then
          f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
            ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
              ∑ A : M F n,
                if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    Squarefree (A.1 * affine F slope h A.1) ∧
                    p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                  (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
                else 0
        else 0 := by
    unfold AsymmetricRough.pairSum
    have hpt : ∀ A : M F n,
        (if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
            Squarefree (A.1 * affine F slope h A.1) then
          ZRawType n I f (AsymmetricRough.factorDegreeType A.1) *
            ZRawType n J g (AsymmetricRough.factorDegreeType (affine F slope h A.1))
        else 0) =
        ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J then
            f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
              ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    Squarefree (A.1 * affine F slope h A.1) ∧
                    p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                  (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
                else 0
          else 0 := by
      intro A
      by_cases hcond : A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
          Squarefree (A.1 * affine F slope h A.1)
      · rw [ite_eq_left hcond, ZRawType_eq_divisor_sum hn I f hcond.1,
          ZRawType_eq_divisor_sum hn J g hcond.2.1, Finset.sum_mul_sum, ← Finset.sum_product']
        have hcopXY : IsCoprime A.1 (affine F slope h A.1) :=
          isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hcond.2.2).1
        have hmaps : ∀ p ∈ squarefreeRoughDivisors F y n ×ˢ squarefreeRoughDivisors F y n,
            (p.1.natDegree, p.2.natDegree) ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
          intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          exact Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_squarefreeRoughDivisors.mp h1).2.2.1),
             Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_squarefreeRoughDivisors.mp h2).2.2.1)⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
        refine Finset.sum_congr rfl fun u₀ hu₀ => Finset.sum_congr rfl fun v₀ hv₀ => ?_
        have hu_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₀)
        have hv_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv₀)
        by_cases hIJ : (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J
        · rw [ite_eq_left hIJ, Finset.mul_sum]
          have hLrew :
              (∑ p ∈ (squarefreeRoughDivisors F y n ×ˢ squarefreeRoughDivisors F y n).filter
                  (fun p => (p.1.natDegree, p.2.natDegree) = (u₀, v₀)),
                (if p.1 ∣ A.1 ∧ (p.1.natDegree : ℝ) / (n : ℝ) ∈ I then
                    f ((p.1.natDegree : ℝ) / (n : ℝ)) * (moebius F (A.1 / p.1) : ℝ) else 0) *
                (if p.2 ∣ affine F slope h A.1 ∧ (p.2.natDegree : ℝ) / (n : ℝ) ∈ J then
                    g ((p.2.natDegree : ℝ) / (n : ℝ)) * (moebius F (affine F slope h A.1 / p.2) : ℝ) else 0)) =
              ∑ p ∈ ((squarefreeRoughDivisors F y n ×ˢ squarefreeRoughDivisors F y n).filter
                  (fun p => (p.1.natDegree, p.2.natDegree) = (u₀, v₀))).filter
                  (fun p => p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1),
                f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
                  ((moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)) := by
            symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hdegEq := (Finset.mem_filter.mp hp).2
            have h1deg : p.1.natDegree = u₀ := (Prod.mk.inj hdegEq).1
            have h2deg : p.2.natDegree = v₀ := (Prod.mk.inj hdegEq).2
            rw [h1deg, h2deg]
            by_cases hd1 : p.1 ∣ A.1
            · by_cases hd2 : p.2 ∣ affine F slope h A.1
              · simp [hd1, hd2, hIJ.1, hIJ.2]; ring
              · simp [hd1, hd2]
            · simp [hd1]
          have hRrew :
              (∑ p ∈ admissibleRowPairs F y h u₀ v₀,
                f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
                  if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                      Squarefree (A.1 * affine F slope h A.1) ∧
                      p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                    (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
                  else 0) =
              ∑ p ∈ (admissibleRowPairs F y h u₀ v₀).filter
                  (fun p => p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1),
                f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
                  ((moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)) := by
            symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hd : p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1
            · simp [hd, hcond.1, hcond.2.1, hcond.2.2]
            · simp [hd]
          rw [hLrew, hRrew]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, mem_squarefreeRoughDivisors,
            admissibleRowPairs, mem_roughAtDeg, AsymmetricRough.mem_rough_iff_factors]
          constructor
          · rintro ⟨⟨⟨⟨h1m, h1sq, _, h1r⟩, ⟨h2m, h2sq, _, h2r⟩⟩, hdegEq⟩, h1d, h2d⟩
            have h1deg : p.1.natDegree = u₀ := (Prod.mk.inj hdegEq).1
            have h2deg : p.2.natDegree = v₀ := (Prod.mk.inj hdegEq).2
            have hcop12 : IsCoprime p.1 p.2 := by
              obtain ⟨a, b, hab⟩ := hcopXY
              obtain ⟨c, hc⟩ := h1d; obtain ⟨d, hd⟩ := h2d
              exact ⟨a * c, b * d, by
                have h1 : a * A.1 + b * affine F slope h A.1 = 1 := hab
                rw [hd, hc] at h1; linear_combination h1⟩
            have hcop1h : IsCoprime p.1 h := by
              obtain ⟨a, b, hab⟩ := hcopXY
              obtain ⟨c, hc⟩ := h1d
              refine ⟨a * c + b * C (slope : F) * c, b, ?_⟩
              have h1 : a * A.1 + b * (C (slope : F) * A.1 + h) = 1 := hab
              rw [hc] at h1; linear_combination h1
            have hcop2h : IsCoprime p.2 h := by
              obtain ⟨a, b, hab⟩ := hcopXY
              obtain ⟨d, hd⟩ := h2d
              have hs : C ((slope⁻¹ : Fˣ) : F) * C (slope : F) = 1 := by
                rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
              refine ⟨b * d + a * C ((slope⁻¹ : Fˣ) : F) * d, -a * C ((slope⁻¹ : Fˣ) : F), ?_⟩
              have h1 : a * A.1 + b * affine F slope h A.1 = 1 := hab
              have hX : A.1 = C ((slope⁻¹ : Fˣ) : F) * (p.2 * d - h) := by
                have hY : C (slope : F) * A.1 = p.2 * d - h := by
                  exact eq_sub_of_add_eq (by
                    have hY' : C (slope : F) * A.1 + h = affine F slope h A.1 := rfl
                    rw [hY', hd])
                rw [← hY, ← mul_assoc, hs, one_mul]
              rw [hd, hX] at h1; linear_combination h1
            exact ⟨⟨⟨⟨⟨h1m, h1deg⟩, h1sq, h1r⟩, ⟨⟨h2m, h2deg⟩, h2sq, h2r⟩⟩, hcop12, hcop1h, hcop2h⟩,
              h1d, h2d⟩
          · rintro ⟨⟨⟨⟨⟨h1m, h1deg⟩, h1sq, h1r⟩, ⟨⟨h2m, h2deg⟩, h2sq, h2r⟩⟩, _, _, _⟩, h1d, h2d⟩
            exact ⟨⟨⟨⟨h1m, h1sq, h1deg.le.trans hu_le, h1r⟩,
              ⟨h2m, h2sq, h2deg.le.trans hv_le, h2r⟩⟩, Prod.ext h1deg h2deg⟩, h1d, h2d⟩
        · rw [ite_eq_right hIJ]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hdegEq := (Finset.mem_filter.mp hp).2
          have h1deg : p.1.natDegree = u₀ := (Prod.mk.inj hdegEq).1
          have h2deg : p.2.natDegree = v₀ := (Prod.mk.inj hdegEq).2
          rw [h1deg, h2deg]
          by_cases h1 : (u₀ : ℝ) / (n : ℝ) ∈ I
          · have h2 : (v₀ : ℝ) / (n : ℝ) ∉ J := fun h2 => hIJ ⟨h1, h2⟩
            simp [h2]
          · simp [h1]
      · rw [ite_eq_right hcond]
        symm
        refine Finset.sum_eq_zero fun u₀ _ => Finset.sum_eq_zero fun v₀ _ => ?_
        split_ifs
        · rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun p _ => ?_
          rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]
        · rfl
    rw [Finset.sum_congr rfl fun A _ => hpt A, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    by_cases hIJ : (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J
    · simp only [ite_eq_left hIJ, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    · simp [hIJ]
  -- Split into `u₀ ≤ v₀` and `v₀ < u₀`.
  have hsplit :
      (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J then
          f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
            ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
              ∑ A : M F n,
                if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    Squarefree (A.1 * affine F slope h A.1) ∧
                    p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                  (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
                else 0
        else 0) =
      (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ u₀ ≤ v₀ then
          f ((u₀ : ℝ) / (n : ℝ)) * g ((v₀ : ℝ) / (n : ℝ)) *
            ∑ p ∈ admissibleRowPairs F y h u₀ v₀,
              ∑ A : M F n,
                if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                    Squarefree (A.1 * affine F slope h A.1) ∧
                    p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
                  (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
                else 0
        else 0) +
      (∑ v₀ ∈ Finset.range (n + 1), ∑ u₀ ∈ Finset.range (n + 1),
        if (v₀ : ℝ) / (n : ℝ) ∈ J ∧ (u₀ : ℝ) / (n : ℝ) ∈ I ∧ v₀ < u₀ then
          g ((v₀ : ℝ) / (n : ℝ)) * f ((u₀ : ℝ) / (n : ℝ)) *
            ∑ p ∈ admissibleRowPairs F y (invShift F slope h) v₀ u₀,
              ∑ B : M F n,
                if B.1 ∈ Rough F n y ∧ affine F slope⁻¹ (invShift F slope h) B.1 ∈ Rough F n y ∧
                    Squarefree (B.1 * affine F slope⁻¹ (invShift F slope h) B.1) ∧
                    p.1 ∣ B.1 ∧ p.2 ∣ affine F slope⁻¹ (invShift F slope h) B.1 then
                  (moebius F (B.1 / p.1) : ℝ) *
                    (moebius F (affine F slope⁻¹ (invShift F slope h) B.1 / p.2) : ℝ)
                else 0
        else 0) := by
    have hsw : ∀ u₀ v₀ : ℕ,
        (∑ p ∈ admissibleRowPairs F y h u₀ v₀,
          ∑ A : M F n,
            if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                Squarefree (A.1 * affine F slope h A.1) ∧
                p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then
              (moebius F (A.1 / p.1) : ℝ) * (moebius F (affine F slope h A.1 / p.2) : ℝ)
            else 0) =
        ∑ p ∈ admissibleRowPairs F y (invShift F slope h) v₀ u₀,
          ∑ B : M F n,
            if B.1 ∈ Rough F n y ∧ affine F slope⁻¹ (invShift F slope h) B.1 ∈ Rough F n y ∧
                Squarefree (B.1 * affine F slope⁻¹ (invShift F slope h) B.1) ∧
                p.1 ∣ B.1 ∧ p.2 ∣ affine F slope⁻¹ (invShift F slope h) B.1 then
              (moebius F (B.1 / p.1) : ℝ) *
                (moebius F (affine F slope⁻¹ (invShift F slope h) B.1 / p.2) : ℝ)
            else 0 := by
      intro u₀ v₀
      have hcop_inv : ∀ E : F[X], IsCoprime E (invShift F slope h) ↔ IsCoprime E h := fun E => by
        unfold invShift
        have hu : IsUnit (-C ((slope⁻¹ : Fˣ) : F)) := by
          rw [← map_neg]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (Units.ne_zero _)))
        obtain ⟨u, huEq⟩ := hu
        rw [← huEq]
        constructor
        · rintro ⟨a, b, hab⟩
          exact ⟨a, b * (u : F[X]), by linear_combination hab⟩
        · rintro ⟨a, b, hab⟩
          exact ⟨a, b * (u⁻¹ : F[X]ˣ), by
            have : (u⁻¹ : F[X]ˣ) * (u : F[X]) = 1 := by exact_mod_cast Units.inv_mul u
            calc a * E + b * (u⁻¹ : F[X]ˣ) * ((u : F[X]) * h)
                = a * E + b * (((u⁻¹ : F[X]ˣ) * (u : F[X])) * h) := by ring
              _ = a * E + b * h := by rw [this, one_mul]
              _ = 1 := hab⟩
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpr, h12, h1h, h2h⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩,
          h12.symm, (hcop_inv _).mpr h2h, (hcop_inv _).mpr h1h⟩
      · intro p₁ _ p₂ _ hEq
        exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
      · intro q hq
        obtain ⟨hpr, h12, h1h, h2h⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hpr
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩,
          h12.symm, (hcop_inv _).mp h2h, (hcop_inv _).mp h1h⟩, rfl⟩
      · intro p _
        let eA : M F n ≃ M F n := affineMonicEquiv F hh
        symm
        rw [← eA.sum_comp]
        refine Finset.sum_congr rfl fun A _ => ?_
        have heA : (eA A).1 = affine F slope h A.1 := rfl
        have hback : affine F slope⁻¹ (invShift F slope h) (eA A).1 = A.1 := by
          rw [heA, affine_invShift_cancel]
        dsimp only
        rw [hback, heA]
        have hiff :
            (affine F slope h A.1 ∈ Rough F n y ∧ A.1 ∈ Rough F n y ∧
              Squarefree (affine F slope h A.1 * A.1) ∧ p.2 ∣ affine F slope h A.1 ∧ p.1 ∣ A.1) ↔
            (A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1) := by
          constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h2, h1, mul_comm (affine F slope h A.1) _ ▸ h3, h5, h4⟩
          · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h2, h1, mul_comm A.1 _ ▸ h3, h5, h4⟩
        by_cases hc : affine F slope h A.1 ∈ Rough F n y ∧ A.1 ∈ Rough F n y ∧
            Squarefree (affine F slope h A.1 * A.1) ∧ p.2 ∣ affine F slope h A.1 ∧ p.1 ∣ A.1
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]; ring
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
    rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := Finset.range (n + 1))
      (f := fun v₀ u₀ => if (v₀ : ℝ) / (n : ℝ) ∈ J ∧ (u₀ : ℝ) / (n : ℝ) ∈ I ∧ v₀ < u₀ then _ else 0)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u₀ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v₀ _ => ?_
    rw [hsw u₀ v₀]
    by_cases hIJ : (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J
    · by_cases huv : u₀ ≤ v₀
      · have hnot : ¬ (v₀ < u₀) := by omega
        simp [hIJ.1, hIJ.2, huv, hnot]
      · have hlt : v₀ < u₀ := by omega
        rw [ite_eq_left hIJ, ite_eq_right (fun h => huv h.2.2),
          ite_eq_left ⟨hIJ.2, hIJ.1, hlt⟩, zero_add]
        ring
    · by_cases h1 : (u₀ : ℝ) / (n : ℝ) ∈ I
      · have h2 : (v₀ : ℝ) / (n : ℝ) ∉ J := fun h2 => hIJ ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  have hlt1 : ∀ u₀ v₀ : ℕ, (u₀ : ℝ) / (n : ℝ) ∈ I → (v₀ : ℝ) / (n : ℝ) ∈ J → u₀ ≤ v₀ → u₀ + v₀ < n := by
    intro u₀ v₀ hu hv _
    have h1 := hI _ hu; have h2 := hJ _ hv
    have huq : uLo ≤ (u₀ : ℚ) / (n : ℚ) ∧ (u₀ : ℚ) / (n : ℚ) ≤ uHi :=
      ⟨rat_le_of_cast_real (by push_cast; exact h1.1), rat_le_of_cast_real (by push_cast; exact h1.2)⟩
    have hvq : vLo ≤ (v₀ : ℚ) / (n : ℚ) ∧ (v₀ : ℚ) / (n : ℚ) ≤ vHi :=
      ⟨rat_le_of_cast_real (by push_cast; exact h2.1), rat_le_of_cast_real (by push_cast; exact h2.2)⟩
    have hMuv := (hM _ _ huq.1 huq.2 hvq.1 hvq.2).2.2.2
    have hR : (δ : ℝ) ≤ 1 - (u₀ : ℝ) / (n : ℝ) - (v₀ : ℝ) / (n : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hMuv
    have hsumR : ((u₀ + v₀ : ℕ) : ℝ) < (n : ℝ) := by
      push_cast; have := (div_le_iff₀ hnR).mp (show ((u₀ : ℝ) + (v₀ : ℝ)) / (n : ℝ) ≤ 1 - (δ : ℝ) by
        rw [add_div]; linarith)
      nlinarith
    exact_mod_cast hsumR
  have hlt2 : ∀ v₀ u₀ : ℕ, (v₀ : ℝ) / (n : ℝ) ∈ J → (u₀ : ℝ) / (n : ℝ) ∈ I → v₀ < u₀ → v₀ + u₀ < n := by
    intro v₀ u₀ hv hu _
    have h1 := hI _ hu; have h2 := hJ _ hv
    have huq : uLo ≤ (u₀ : ℚ) / (n : ℚ) ∧ (u₀ : ℚ) / (n : ℚ) ≤ uHi :=
      ⟨rat_le_of_cast_real (by push_cast; exact h1.1), rat_le_of_cast_real (by push_cast; exact h1.2)⟩
    have hvq : vLo ≤ (v₀ : ℚ) / (n : ℚ) ∧ (v₀ : ℚ) / (n : ℚ) ≤ vHi :=
      ⟨rat_le_of_cast_real (by push_cast; exact h2.1), rat_le_of_cast_real (by push_cast; exact h2.2)⟩
    have hMuv := (hM _ _ huq.1 huq.2 hvq.1 hvq.2).2.2.2
    have hR : (δ : ℝ) ≤ 1 - (u₀ : ℝ) / (n : ℝ) - (v₀ : ℝ) / (n : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hMuv
    have hsumR : ((v₀ + u₀ : ℕ) : ℝ) < (n : ℝ) := by
      push_cast; have := (div_le_iff₀ hnR).mp (show ((u₀ : ℝ) + (v₀ : ℝ)) / (n : ℝ) ≤ 1 - (δ : ℝ) by
        rw [add_div]; linarith)
      nlinarith
    exact_mod_cast hsumR
  have hb1 := abs_pairSum_ZRaw_filtered_le (F := F) hκ0 hκ1 hn I J f g hf hg (· ≤ ·) hlt1 hh
  have hb2 := abs_pairSum_ZRaw_filtered_le (F := F) hκ0 hκ1 hn J I g f hg hf (· < ·) hlt2
    (invShift_admissible F hh)
  unfold empiricalPairMeasure
  rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hnR) (mul_pos (pow_pos hqpos n) hSpos)),
    hpair_expand, hsplit]
  have hnorm_pos : 0 ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F h) := by positivity
  calc
    (n : ℝ) ^ 2 / (q ^ n * singularSeries F h) * |_ + _|
        ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F h) *
            ((q ^ n * (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
                if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ u₀ ≤ v₀ then
                  singleRowSum F n y slope h u₀ v₀ else 0) +
              (4 : ℝ) ^ (Nat.floor (1 / κ)) * (3 * (n : ℝ) * q ^ (n - y - 1))) +
             (q ^ n * (∑ v₀ ∈ Finset.range (n + 1), ∑ u₀ ∈ Finset.range (n + 1),
                if (v₀ : ℝ) / (n : ℝ) ∈ J ∧ (u₀ : ℝ) / (n : ℝ) ∈ I ∧ v₀ < u₀ then
                  singleRowSum F n y slope⁻¹ (invShift F slope h) v₀ u₀ else 0) +
              (4 : ℝ) ^ (Nat.floor (1 / κ)) * (3 * (n : ℝ) * q ^ (n - y - 1)))) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hnorm_pos
    _ = (n : ℝ) ^ 2 / singularSeries F h *
          ((∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
              if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ u₀ ≤ v₀ then
                singleRowSum F n y slope h u₀ v₀ else 0) +
           (∑ v₀ ∈ Finset.range (n + 1), ∑ u₀ ∈ Finset.range (n + 1),
              if (v₀ : ℝ) / (n : ℝ) ∈ J ∧ (u₀ : ℝ) / (n : ℝ) ∈ I ∧ v₀ < u₀ then
                singleRowSum F n y slope⁻¹ (invShift F slope h) v₀ u₀ else 0)) +
        (n : ℝ) ^ 2 / (q ^ n * singularSeries F h) *
          (2 * (4 : ℝ) ^ (Nat.floor (1 / κ)) * (3 * (n : ℝ) * q ^ (n - y - 1))) := by
          have hqne : q ^ n ≠ 0 := (pow_pos hqpos n).ne'
          field_simp [hqne, hSpos.ne']
          ring

/-- Helper: summing `Prop33PolynomialSingleRowBridge` over all off-diagonal/double-empty pairs
`u₀ ≤ v₀` gives a uniformly vanishing contribution. -/
theorem off_diagonal_singleRow_vanishes_of_bridge
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Prop33PolynomialSingleRowBridge F)
    {δ : ℚ} (hδ : 0 < δ) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      (n : ℝ) ^ 2 / singularSeries F h *
        ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if u₀ ≤ v₀ ∧
              ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) ∧
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
              5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) then
            singleRowSum F n (roughCutoff κ n) slope h u₀ v₀
          else 0) := by
  have hq3 : 3 ≤ Fintype.card F := char3_two_lt_card F
  have hS1_pos : 0 < singularSeries F 1 := singularSeries_pos F (char3_two_lt_card F) one_ne_zero
  have hqR1 : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card F by omega)
  obtain ⟨C₁, hC₁, hEnv⟩ := H.single_row_bound δ hδ
  -- Bound the main term by `4 * C₁ * mertensModelConst F * κ` for `0 < κ ≤ 1/2`, `n ≥ 1 / κ`.
  let M_main : ℝ := 4 * C₁ * mertensModelConst F + 1
  have hM_pos : 0 < M_main := by
    have := mertensModelConst_pos hq3; dsimp only [M_main]; positivity
  intro ε hε
  let κ₀ : ℝ := min (1 / 2) ((ε / 2) / M_main)
  have hκ₀ : 0 < κ₀ := lt_min (by norm_num) (div_pos (by linarith) hM_pos)
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  have hκ_half : κ ≤ 1 / 2 := hκle.trans (min_le_left _ _)
  have hκ_eps : M_main * κ ≤ ε / 2 := by
    have h1 : κ ≤ (ε / 2) / M_main := hκle.trans (min_le_right _ _)
    have := (le_div_iff₀ hM_pos).mp h1; linarith
  obtain ⟨C₂, c, hC₂, hc, hEv⟩ := hEnv κ hκpos
  -- Show `(n + 1)^4 * C₂ / singularSeries F 1 * q^(-c * n^(1/10)) → 0` as `n → ∞`.
  have hrem_tend : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 2 / singularSeries F 1 * (((n : ℝ) + 1) ^ 2 *
        (C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))))) atTop (nhds 0) := by
    -- Use `(c / 2) * n^(1/10)` to absorb `n^4` and `prop33_power_saving_tendsto_zero` for the rest!
    have hlog : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hqR1
    have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
    have ht0 : Tendsto (fun x : ℝ => x ^ 40 * Real.exp (-(c * Real.log (Fintype.card F : ℝ)) * x))
        atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 40
      set α : ℝ := c * Real.log (Fintype.card F : ℝ)
      have hα : 0 < α := mul_pos hc hlog
      have hcomp := h.comp (Tendsto.const_mul_atTop hα tendsto_id)
      have hscaled := hcomp.const_mul (α ^ 40)⁻¹
      simp only [mul_zero] at hscaled
      refine hscaled.congr fun x => ?_
      dsimp only [Function.comp_def, id_eq]
      rw [mul_pow α x 40, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 40 hα.ne'),
        one_mul, neg_mul]
    have hcomp_n : Tendsto (fun n : ℕ =>
        ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 40 *
          Real.exp (-(c * Real.log (Fintype.card F : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 10)))
        atTop (nhds 0) :=
      ht0.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    have hconst := hcomp_n.const_mul (4 * C₂ / singularSeries F 1)
    simp only [mul_zero] at hconst
    refine squeeze_zero_norm' ?_ hconst
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow40 : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 40 = (n : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hrpow : (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10)) =
        Real.exp (-(c * Real.log (Fintype.card F : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 10)) := by
      rw [Real.rpow_def_of_pos hq0]; congr 1; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow40, hrpow]
    have hn1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have h1 : (n : ℝ) ^ 2 / singularSeries F 1 * (((n : ℝ) + 1) ^ 2 *
        (C₂ * Real.exp (-(c * Real.log (Fintype.card F : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 10)))) ≤
      (n : ℝ) ^ 2 / singularSeries F 1 * ((4 * (n : ℝ) ^ 2) *
        (C₂ * Real.exp (-(c * Real.log (Fintype.card F : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 10)))) := by
      gcongr
    refine h1.trans_eq ?_
    ring
  have hrem_small : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 / singularSeries F 1 * (((n : ℝ) + 1) ^ 2 *
        (C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10)))) ≤ ε / 2 := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hrem_tend (ε / 2) (by linarith))] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans hn.le
  filter_upwards [hEv, hrem_small, eventually_ge_atTop (max 2 (Nat.ceil (2 / κ)))] with
    n hEv_n hrem_n hn slope h hh
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < n := by omega
  have hSpos : 0 < singularSeries F h := singularSeries_pos F (char3_two_lt_card F) hh.1
  have hS1_le : singularSeries F 1 ≤ singularSeries F h := singularSeries_one_le F (char3_two_lt_card F) hh.1
  have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) :=
    roughCutoff_eq_floor (by linarith) hn_pos
  set y := roughCutoff κ n
  have hy_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
  have hnonneg : 0 ≤ (n : ℝ) ^ 2 / singularSeries F h *
      ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if u₀ ≤ v₀ ∧ ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) ∧
            (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
            5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) then
          singleRowSum F n y slope h u₀ v₀ else 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact singleRowSum_nonneg n y slope h _ _
      · exact le_rfl)
  change |(n : ℝ) ^ 2 / singularSeries F h * _| ≤ ε
  rw [abs_of_nonneg hnonneg]
  -- Bound the main term using `card_roughAtDeg_le_div_succ` and `modelAvoid_smallPrimes_le`.
  have hV_le := modelAvoid_smallPrimes_le hq3 y hh.1
  have hV0 : 0 ≤ modelAvoid h (smallPrimes (F := F) y) :=
    Finset.prod_nonneg fun π _ => localSurvival_nonneg π h
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hpair_dens : ∀ u₀ v₀ : ℕ,
      ((admissibleRowPairs F y h u₀ v₀).card : ℝ) / (Fintype.card F : ℝ) ^ (u₀ + v₀) ≤
        (if u₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) *
        (if v₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) := by
    intro u₀ v₀
    have hsub : (admissibleRowPairs F y h u₀ v₀).card ≤
        (roughAtDeg F u₀ y).card * (roughAtDeg F v₀ y).card :=
      (Finset.card_filter_le _ _).trans (Finset.card_product _ _).le
    have hR : ((admissibleRowPairs F y h u₀ v₀).card : ℝ) ≤
        ((roughAtDeg F u₀ y).card : ℝ) * ((roughAtDeg F v₀ y).card : ℝ) := by exact_mod_cast hsub
    have h1 : ((roughAtDeg F u₀ y).card : ℝ) / (Fintype.card F : ℝ) ^ u₀ ≤
        if u₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos u₀ with rfl | hu
      · simp [card_roughAtDeg_zero]
      · rw [ite_eq_right hu.ne', div_le_iff₀ (pow_pos hqpos u₀)]
        have := card_roughAtDeg_le_div_succ (F := F) u₀ y hu
        linarith [show (1 / ((y : ℝ) + 1)) * (Fintype.card F : ℝ) ^ u₀ =
          (Fintype.card F : ℝ) ^ u₀ / ((y : ℝ) + 1) by ring]
    have h2 : ((roughAtDeg F v₀ y).card : ℝ) / (Fintype.card F : ℝ) ^ v₀ ≤
        if v₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos v₀ with rfl | hv
      · simp [card_roughAtDeg_zero]
      · rw [ite_eq_right hv.ne', div_le_iff₀ (pow_pos hqpos v₀)]
        have := card_roughAtDeg_le_div_succ (F := F) v₀ y hv
        linarith [show (1 / ((y : ℝ) + 1)) * (Fintype.card F : ℝ) ^ v₀ =
          (Fintype.card F : ℝ) ^ v₀ / ((y : ℝ) + 1) by ring]
    calc
      ((admissibleRowPairs F y h u₀ v₀).card : ℝ) / (Fintype.card F : ℝ) ^ (u₀ + v₀)
          ≤ (((roughAtDeg F u₀ y).card : ℝ) * ((roughAtDeg F v₀ y).card : ℝ)) /
              ((Fintype.card F : ℝ) ^ u₀ * (Fintype.card F : ℝ) ^ v₀) := by
            rw [← pow_add]; exact div_le_div_of_nonneg_right hR (by positivity)
      _ = (((roughAtDeg F u₀ y).card : ℝ) / (Fintype.card F : ℝ) ^ u₀) *
            (((roughAtDeg F v₀ y).card : ℝ) / (Fintype.card F : ℝ) ^ v₀) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by split_ifs <;> positivity)
  -- Sum the density product over `u₀, v₀ ∈ range (n + 1)`: equals `(1 + n / (y + 1))^2 ≤ (2 / κ)^2 = 4 / κ^2`!
  have hsum_dens :
      (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        (if u₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) *
        (if v₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1))) ≤ 4 / κ ^ 2 := by
    rw [← Finset.sum_mul_sum]
    have h1d : (∑ u₀ ∈ Finset.range (n + 1), if u₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) ≤ 2 / κ := by
      have hsp : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp), ite_eq_left rfl]
      have hrest : (∑ k ∈ Finset.Icc 1 n, if k = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) =
          (n : ℝ) / ((y : ℝ) + 1) := by
        have hc : ∀ k ∈ Finset.Icc 1 n, (if k = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) =
            1 / ((y : ℝ) + 1) := fun k hk => ite_eq_right (by have := (Finset.mem_Icc.mp hk).1; omega)
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Icc,
          show n + 1 - 1 = n by omega, nsmul_eq_mul]; ring
      rw [hrest]
      have hdiv : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
        rw [div_le_div_iff₀ (by positivity) hκpos]; nlinarith
      have h1 : (1 : ℝ) ≤ 1 / κ := by rw [le_div_iff₀ hκpos]; linarith
      have h2 : 1 / κ + 1 / κ = 2 / κ := by ring
      linarith
    have hnn : 0 ≤ ∑ u₀ ∈ Finset.range (n + 1), if u₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc
      (∑ u₀ ∈ Finset.range (n + 1), _) * (∑ v₀ ∈ Finset.range (n + 1), _)
          ≤ (2 / κ) * (2 / κ) := mul_le_mul h1d h1d hnn (by positivity)
      _ = 4 / κ ^ 2 := by ring
  have hbound_sum :
      (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
        if u₀ ≤ v₀ ∧ ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) ∧
            (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
            5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) then
          singleRowSum F n y slope h u₀ v₀ else 0) ≤
      (C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) * (4 / κ ^ 2) +
        ((n : ℝ) + 1) ^ 2 * (C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))) := by
    calc
      _ ≤ ∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
            ((C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) *
              ((if u₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) *
               (if v₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1))) +
             C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))) := by
          refine Finset.sum_le_sum fun u₀ _ => Finset.sum_le_sum fun v₀ _ => ?_
          by_cases hcnd : u₀ ≤ v₀ ∧ ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) ∧
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
              5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ)
          · rw [ite_eq_left hcnd]
            have hsr := hEv_n slope h hh u₀ v₀ hcnd.1 hcnd.2.1 hcnd.2.2.1 hcnd.2.2.2
            have hd := hpair_dens u₀ v₀
            refine hsr.trans (add_le_add ?_ le_rfl)
            have h1 : C₁ * κ ^ 5 *
                (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / (Fintype.card F : ℝ) ^ (u₀ + v₀)) *
                modelAvoid h (smallPrimes (F := F) y) =
                (C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) *
                (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / (Fintype.card F : ℝ) ^ (u₀ + v₀)) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left hd (by positivity)
          · rw [ite_eq_right hcnd]
            have : 0 ≤ (if u₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) *
                (if v₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) := by
              apply mul_nonneg <;> split_ifs <;> positivity
            positivity
      _ = (C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) *
            (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
              (if u₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) *
              (if v₀ = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1))) +
          ((n : ℝ) + 1) ^ 2 * (C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          push_cast; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum_dens (by positivity)) le_rfl
  have hmain_part :
      (n : ℝ) ^ 2 / singularSeries F h *
        ((C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) * (4 / κ ^ 2)) ≤ ε / 2 := by
    have hy2 : (κ * (n : ℝ)) ^ 2 ≤ ((y : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy_gt.le 2
    have hM0 : 0 ≤ mertensModelConst F := (mertensModelConst_pos hq3).le
    calc
      (n : ℝ) ^ 2 / singularSeries F h *
          ((C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) * (4 / κ ^ 2))
          ≤ (n : ℝ) ^ 2 / singularSeries F h *
              ((C₁ * κ ^ 5 * (mertensModelConst F * singularSeries F h / ((y : ℝ) + 1) ^ 2)) *
                (4 / κ ^ 2)) := by gcongr
      _ ≤ (n : ℝ) ^ 2 / singularSeries F h *
              ((C₁ * κ ^ 5 * (mertensModelConst F * singularSeries F h / (κ * (n : ℝ)) ^ 2)) *
                (4 / κ ^ 2)) := by gcongr
      _ = 4 * C₁ * mertensModelConst F * κ := by
            have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
            field_simp [hSpos.ne', hκpos.ne', hn0]
      _ ≤ M_main * κ := by dsimp only [M_main]; nlinarith
      _ ≤ ε / 2 := hκ_eps
  have hrem_part :
      (n : ℝ) ^ 2 / singularSeries F h *
        (((n : ℝ) + 1) ^ 2 * (C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10)))) ≤ ε / 2 := by
    have hdiv : (n : ℝ) ^ 2 / singularSeries F h ≤ (n : ℝ) ^ 2 / singularSeries F 1 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hS1_pos hS1_le
    exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans hrem_n
  calc
    (n : ℝ) ^ 2 / singularSeries F h * _
        ≤ (n : ℝ) ^ 2 / singularSeries F h *
            ((C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) * (4 / κ ^ 2) +
              ((n : ℝ) + 1) ^ 2 * (C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10)))) :=
          mul_le_mul_of_nonneg_left hbound_sum (by positivity)
    _ = (n : ℝ) ^ 2 / singularSeries F h *
          ((C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) * (4 / κ ^ 2)) +
        (n : ℝ) ^ 2 / singularSeries F h *
          (((n : ℝ) + 1) ^ 2 * (C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10)))) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hmain_part hrem_part
    _ = ε := by ring

/-- **Master Unconditional Reduction of Concrete Field #9 (`concrete_prop33_single_row`) to the
Polynomial Single-Row Bridge**:
Given `Prop33PolynomialSingleRowBridge F`, discharges the EXACT signature of
`ConcreteChar3TwoEngineCore.concrete_prop33_single_row` on
`directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)` across EVERY finite
field `F` of characteristic 3! -/
theorem concrete_prop33_single_row_of_polynomial_bridge
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Prop33PolynomialSingleRowBridge F) :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)) := by
  intro uLo uHi vLo vHi δ I J f g hδ hI hJ hf hg hM
  have hq3 : 3 ≤ Fintype.card F := char3_two_lt_card F
  have hS1_pos : 0 < singularSeries F 1 := singularSeries_pos F (char3_two_lt_card F) one_ne_zero
  -- Piece 1: Unconditional model-measure decay (`modelMeasure_ZRawType_prod_vanishes`).
  have hModel : VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (ZRawType n I f) * modelMeasure κ n (ZRawType n J g)) :=
    modelMeasure_ZRawType_prod_vanishes hδ I J f g hI hJ hf hg fun u v hu0 hu1 hv0 hv1 =>
      let h := hM u v hu0 hu1 hv0 hv1; ⟨h.1, h.2.1, h.2.2.2⟩
  -- Piece 2: Unconditional near-diagonal vanishing (`near_diagonal_singleRow_vanishes`).
  have hNear := near_diagonal_singleRow_vanishes (F := F) hq3 hδ
  -- Piece 3: Off-diagonal / double-empty vanishing from `H`.
  have hOff := off_diagonal_singleRow_vanishes_of_bridge H hδ
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := hModel (ε / 6) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := hNear (ε / 6) (by linarith)
  obtain ⟨κ₃, hκ₃, H₃⟩ := hOff (ε / 6) (by linarith)
  let κ₀ : ℝ := min (min (1 / 2) κ₁) (min κ₂ κ₃)
  have hκ₀ : 0 < κ₀ := lt_min (lt_min (by norm_num) hκ₁) (lt_min hκ₂ hκ₃)
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  have hκ1 : κ < 1 := lt_of_le_of_lt (hκle.trans ((min_le_left _ _).trans (min_le_left _ _))) (by norm_num)
  -- Piece 4: Unconditional exponential vanishing of the non-squarefree / shared-prime tail.
  have hTailTend := normalized_nonSquarefreeTail_tendsto_zero (F := F) hq3 hκpos hκ1
    (2 * (4 : ℝ) ^ (Nat.floor (1 / κ)))
  have hTailEv : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1) *
        (2 * (4 : ℝ) ^ (Nat.floor (1 / κ)) *
          (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1))) ≤ ε / 6 := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hTailTend (ε / 6) (by linarith))] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans hn.le
  filter_upwards [eventually_ge_atTop 1,
    H₁ κ hκpos (hκle.trans ((min_le_left _ _).trans (min_le_right _ _))),
    H₂ κ hκpos (hκle.trans ((min_le_right _ _).trans (min_le_left _ _))),
    H₃ κ hκpos (hκle.trans ((min_le_right _ _).trans (min_le_right _ _))),
    hTailEv] with n hn1 hm1 hn2 ho3 ht4 slope h hh
  have hn_pos : 0 < n := by omega
  have hSpos : 0 < singularSeries F h := singularSeries_pos F (char3_two_lt_card F) hh.1
  have hS1_le : singularSeries F 1 ≤ singularSeries F h := singularSeries_one_le F (char3_two_lt_card F) hh.1
  -- Direct empirical bound from `abs_empiricalPairMeasure_ZRaw_le`.
  have hemp := abs_empiricalPairMeasure_ZRaw_le hq3 hκpos hκ1 hn_pos hδ I J f g hI hJ hf hg hM hh
  dsimp only at hemp
  -- Every `(u₀, v₀)` with `u₀/n ∈ I, v₀/n ∈ J, u₀ ≤ v₀` satisfies the Prop 3.3 margins and splits
  -- into near-diagonal vs off-diagonal/double-empty!
  have hmargin_dir : ∀ u₀ v₀ : ℕ, (u₀ : ℝ) / (n : ℝ) ∈ I → (v₀ : ℝ) / (n : ℝ) ∈ J → u₀ ≤ v₀ →
      (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
      5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) := by
    intro u₀ v₀ hu hv huv
    have h1 := hI _ hu; have h2 := hJ _ hv
    have huq : uLo ≤ (u₀ : ℚ) / (n : ℚ) ∧ (u₀ : ℚ) / (n : ℚ) ≤ uHi :=
      ⟨rat_le_of_cast_real (by push_cast; exact h1.1), rat_le_of_cast_real (by push_cast; exact h1.2)⟩
    have hvq : vLo ≤ (v₀ : ℚ) / (n : ℚ) ∧ (v₀ : ℚ) / (n : ℚ) ≤ vHi :=
      ⟨rat_le_of_cast_real (by push_cast; exact h2.1), rat_le_of_cast_real (by push_cast; exact h2.2)⟩
    have hm := hM _ _ huq.1 huq.2 hvq.1 hvq.2
    have hleQ : (u₀ : ℚ) / (n : ℚ) ≤ (v₀ : ℚ) / (n : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast huv) (by positivity)
    have h5Q : δ ≤ 2 - 5 * ((v₀ : ℚ) / (n : ℚ)) + (u₀ : ℚ) / (n : ℚ) := by
      have := hm.2.2.1; rw [max_eq_right hleQ, min_eq_left hleQ] at this; exact this
    have h1R : (δ : ℝ) ≤ 1 - (u₀ : ℝ) / (n : ℝ) - (v₀ : ℝ) / (n : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hm.2.2.2
    have h5R : (δ : ℝ) ≤ 2 - 5 * ((v₀ : ℝ) / (n : ℝ)) + (u₀ : ℝ) / (n : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr h5Q
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    constructor
    · have := (div_le_iff₀ hnR).mp (show ((u₀ : ℝ) + (v₀ : ℝ)) / (n : ℝ) ≤ 1 - (δ : ℝ) by
        rw [add_div]; linarith)
      linarith
    · have := (div_le_iff₀ hnR).mp (show (5 * (v₀ : ℝ) - (u₀ : ℝ)) / (n : ℝ) ≤ 2 - (δ : ℝ) by
        rw [sub_div, mul_div_assoc]; linarith)
      linarith
  have hmargin_swap : ∀ v₀ u₀ : ℕ, (v₀ : ℝ) / (n : ℝ) ∈ J → (u₀ : ℝ) / (n : ℝ) ∈ I → v₀ < u₀ →
      (v₀ : ℝ) + (u₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
      5 * (u₀ : ℝ) - (v₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) := by
    intro v₀ u₀ hv hu hvu
    have h1 := hI _ hu; have h2 := hJ _ hv
    have huq : uLo ≤ (u₀ : ℚ) / (n : ℚ) ∧ (u₀ : ℚ) / (n : ℚ) ≤ uHi :=
      ⟨rat_le_of_cast_real (by push_cast; exact h1.1), rat_le_of_cast_real (by push_cast; exact h1.2)⟩
    have hvq : vLo ≤ (v₀ : ℚ) / (n : ℚ) ∧ (v₀ : ℚ) / (n : ℚ) ≤ vHi :=
      ⟨rat_le_of_cast_real (by push_cast; exact h2.1), rat_le_of_cast_real (by push_cast; exact h2.2)⟩
    have hm := hM _ _ huq.1 huq.2 hvq.1 hvq.2
    have hleQ : (v₀ : ℚ) / (n : ℚ) ≤ (u₀ : ℚ) / (n : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hvu.le) (by positivity)
    have h5Q : δ ≤ 2 - 5 * ((u₀ : ℚ) / (n : ℚ)) + (v₀ : ℚ) / (n : ℚ) := by
      have := hm.2.2.1; rw [max_eq_left hleQ, min_eq_right hleQ] at this; exact this
    have h1R : (δ : ℝ) ≤ 1 - (u₀ : ℝ) / (n : ℝ) - (v₀ : ℝ) / (n : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hm.2.2.2
    have h5R : (δ : ℝ) ≤ 2 - 5 * ((u₀ : ℝ) / (n : ℝ)) + (v₀ : ℝ) / (n : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr h5Q
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    constructor
    · have := (div_le_iff₀ hnR).mp (show ((v₀ : ℝ) + (u₀ : ℝ)) / (n : ℝ) ≤ 1 - (δ : ℝ) by
        rw [add_div]; linarith)
      linarith
    · have := (div_le_iff₀ hnR).mp (show (5 * (u₀ : ℝ) - (v₀ : ℝ)) / (n : ℝ) ≤ 2 - (δ : ℝ) by
        rw [sub_div, mul_div_assoc]; linarith)
      linarith
  have hsum_dir_le :
      (n : ℝ) ^ 2 / singularSeries F h *
        (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ u₀ ≤ v₀ then
            singleRowSum F n (roughCutoff κ n) slope h u₀ v₀ else 0) ≤ ε / 6 + ε / 6 := by
    have h1 := hn2 slope h hh
    have h2 := ho3 slope h hh
    have h1' := (le_abs_self _).trans h1
    have h2' := (le_abs_self _).trans h2
    have hpt :
        (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ u₀ ≤ v₀ then
            singleRowSum F n (roughCutoff κ n) slope h u₀ v₀ else 0) ≤
        (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if u₀ ≤ v₀ ∧ 0 < u₀ + v₀ ∧ ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) then
            singleRowSum F n (roughCutoff κ n) slope h u₀ v₀ else 0) +
        (∑ u₀ ∈ Finset.range (n + 1), ∑ v₀ ∈ Finset.range (n + 1),
          if u₀ ≤ v₀ ∧ ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) ∧
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
              5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) then
            singleRowSum F n (roughCutoff κ n) slope h u₀ v₀ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u₀ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v₀ _ => ?_
      have hsr0 := singleRowSum_nonneg (F := F) n (roughCutoff κ n) slope h u₀ v₀
      by_cases hc : (u₀ : ℝ) / (n : ℝ) ∈ I ∧ (v₀ : ℝ) / (n : ℝ) ∈ J ∧ u₀ ≤ v₀
      · rw [ite_eq_left hc]
        have hm := hmargin_dir u₀ v₀ hc.1 hc.2.1 hc.2.2
        by_cases h0 : u₀ = 0 ∧ v₀ = 0
        · have hR : u₀ ≤ v₀ ∧ ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) ∧
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
              5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) :=
            ⟨hc.2.2, Or.inl h0, hm.1, hm.2⟩
          rw [ite_eq_left hR]; split_ifs <;> linarith
        · have hpos : 0 < u₀ + v₀ := by omega
          by_cases hlt : ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ)
          · have hL : u₀ ≤ v₀ ∧ 0 < u₀ + v₀ ∧ ((v₀ - u₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
                (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) :=
              ⟨hc.2.2, hpos, hlt, hm.1⟩
            rw [ite_eq_left hL]; split_ifs <;> linarith
          · have hR : u₀ ≤ v₀ ∧ ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) ∧
                (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
                5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) :=
              ⟨hc.2.2, Or.inr (not_lt.mp hlt), hm.1, hm.2⟩
            rw [ite_eq_left hR]; split_ifs <;> linarith
      · rw [ite_eq_right hc]; split_ifs <;> linarith
    have hmul := mul_le_mul_of_nonneg_left hpt (show 0 ≤ (n : ℝ) ^ 2 / singularSeries F h by positivity)
    rw [mul_add] at hmul
    linarith
  have hsum_swap_le :
      (n : ℝ) ^ 2 / singularSeries F h *
        (∑ v₀ ∈ Finset.range (n + 1), ∑ u₀ ∈ Finset.range (n + 1),
          if (v₀ : ℝ) / (n : ℝ) ∈ J ∧ (u₀ : ℝ) / (n : ℝ) ∈ I ∧ v₀ < u₀ then
            singleRowSum F n (roughCutoff κ n) slope⁻¹ (invShift F slope h) v₀ u₀ else 0) ≤
        ε / 6 + ε / 6 := by
    have hh' := invShift_admissible F hh
    have h1 := hn2 slope⁻¹ (invShift F slope h) hh'
    have h2 := ho3 slope⁻¹ (invShift F slope h) hh'
    have h1' := (le_abs_self _).trans h1
    have h2' := (le_abs_self _).trans h2
    rw [singularSeries_invShift] at h1' h2'
    have hpt :
        (∑ v₀ ∈ Finset.range (n + 1), ∑ u₀ ∈ Finset.range (n + 1),
          if (v₀ : ℝ) / (n : ℝ) ∈ J ∧ (u₀ : ℝ) / (n : ℝ) ∈ I ∧ v₀ < u₀ then
            singleRowSum F n (roughCutoff κ n) slope⁻¹ (invShift F slope h) v₀ u₀ else 0) ≤
        (∑ v₀ ∈ Finset.range (n + 1), ∑ u₀ ∈ Finset.range (n + 1),
          if v₀ ≤ u₀ ∧ 0 < v₀ + u₀ ∧ ((u₀ - v₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
              (v₀ : ℝ) + (u₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) then
            singleRowSum F n (roughCutoff κ n) slope⁻¹ (invShift F slope h) v₀ u₀ else 0) +
        (∑ v₀ ∈ Finset.range (n + 1), ∑ u₀ ∈ Finset.range (n + 1),
          if v₀ ≤ u₀ ∧ ((v₀ = 0 ∧ u₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((u₀ - v₀ : ℕ) : ℝ)) ∧
              (v₀ : ℝ) + (u₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
              5 * (u₀ : ℝ) - (v₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) then
            singleRowSum F n (roughCutoff κ n) slope⁻¹ (invShift F slope h) v₀ u₀ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v₀ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u₀ _ => ?_
      have hsr0 := singleRowSum_nonneg (F := F) n (roughCutoff κ n) slope⁻¹ (invShift F slope h) v₀ u₀
      by_cases hc : (v₀ : ℝ) / (n : ℝ) ∈ J ∧ (u₀ : ℝ) / (n : ℝ) ∈ I ∧ v₀ < u₀
      · rw [ite_eq_left hc]
        have hm := hmargin_swap v₀ u₀ hc.1 hc.2.1 hc.2.2
        have hpos : 0 < v₀ + u₀ := by omega
        by_cases hlt : ((u₀ - v₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ)
        · have hL : v₀ ≤ u₀ ∧ 0 < v₀ + u₀ ∧ ((u₀ - v₀ : ℕ) : ℝ) < Real.sqrt (n : ℝ) ∧
              (v₀ : ℝ) + (u₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) :=
            ⟨hc.2.2.le, hpos, hlt, hm.1⟩
          rw [ite_eq_left hL]; split_ifs <;> linarith
        · have hR : v₀ ≤ u₀ ∧ ((v₀ = 0 ∧ u₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((u₀ - v₀ : ℕ) : ℝ)) ∧
              (v₀ : ℝ) + (u₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) ∧
              5 * (u₀ : ℝ) - (v₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) :=
            ⟨hc.2.2.le, Or.inr (not_lt.mp hlt), hm.1, hm.2⟩
          rw [ite_eq_left hR]; split_ifs <;> linarith
      · rw [ite_eq_right hc]; split_ifs <;> linarith
    have hmul := mul_le_mul_of_nonneg_left hpt (show 0 ≤ (n : ℝ) ^ 2 / singularSeries F h by positivity)
    rw [mul_add] at hmul
    linarith
  have htail_le :
      (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h) *
        (2 * (4 : ℝ) ^ (Nat.floor (1 / κ)) *
          (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1))) ≤ ε / 6 := by
    have hdiv : (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h) ≤
        (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1) := by
      refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by positivity) hS1_pos) ?_
      exact mul_le_mul_of_nonneg_left hS1_le (by positivity)
    exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans ht4
  have hmod_le := hm1 slope h hh
  change |directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)| ≤ ε
  unfold directedRoughDiscrepancy
  have htri := abs_sub (empiricalPairMeasure F κ n slope h (ZRawType n I f) (ZRawType n J g))
    (modelMeasure κ n (ZRawType n I f) * modelMeasure κ n (ZRawType n J g))
  rw [mul_add] at hemp
  linarith

end ConcreteDivisorRowReduction

/-! ## Section 3: Unconditional Proposition 3.3 Steps (i), (ii), (iii) Analytic Engines & Atomic Bridge -/

section Prop33ThreeStepEngines

/-! ### 3.1 Step (i): Multiplicative Parseval, target-residue injectivity, and good-row prevalence -/

section StepI

/-- **Exact Additive Convolution Variance Bound on any Finite Abelian Group**:
For a probability-normalized kernel `ν : A → ℂ` (`∑ t, ν t = 1`) whose nontrivial Fourier
coefficients satisfy `‖∑ t, ν t * ψ t‖ ≤ M`, the mean-square deviation of the convolution
`(ν ⋆ f)(u) = ∑ t, ν t * f (u + t)` from `𝔼 f` is at most `M^2 * 𝔼 ‖f‖^2`. -/
theorem stepI_additive_convolution_variance_le {A : Type*} [AddCommGroup A] [Fintype A]
    (ν f : A → ℂ) (hν : ∑ t : A, ν t = 1) {M : ℝ} (_hM0 : 0 ≤ M)
    (hhat : ∀ ψ : AddChar A ℂ, ψ ≠ 0 → ‖∑ t : A, ν t * ψ t‖ ≤ M) :
    (𝔼 u : A, ‖(∑ t : A, ν t * f (u + t)) - (𝔼 z : A, f z)‖ ^ 2) ≤
      M ^ 2 * (𝔼 z : A, ‖f z‖ ^ 2) := by
  let g : A → ℂ := fun u => (∑ t : A, ν t * f (u + t)) - (𝔼 z : A, f z)
  have hconv_fourier : ∀ ψ : AddChar A ℂ,
      SignedFourierProjection.fourier (fun u => ∑ t : A, ν t * f (u + t)) ψ =
        (∑ t : A, ν t * ψ t) * SignedFourierProjection.fourier f ψ := by
    intro ψ
    unfold SignedFourierProjection.fourier
    have h1 : (𝔼 u : A, (∑ t : A, ν t * f (u + t)) * (starRingEnd ℂ) (ψ u)) =
        ∑ t : A, ν t * SignedFourierProjection.fourier (fun u => f (u + t)) ψ := by
      calc
        (𝔼 u : A, (∑ t : A, ν t * f (u + t)) * (starRingEnd ℂ) (ψ u))
            = 𝔼 u : A, ∑ t : A, ν t * (f (u + t) * (starRingEnd ℂ) (ψ u)) := by
              refine Finset.expect_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : A, 𝔼 u : A, ν t * (f (u + t) * (starRingEnd ℂ) (ψ u)) :=
              Finset.expect_sum_comm _ _ _
        _ = ∑ t : A, ν t * SignedFourierProjection.fourier (fun u => f (u + t)) ψ := by
              refine Finset.sum_congr rfl fun t _ => ?_
              unfold SignedFourierProjection.fourier
              exact (Finset.mul_expect _ _ _).symm
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [fourier_translate t f ψ]
    unfold SignedFourierProjection.fourier
    ring
  have hconst_fourier : ∀ (c : ℂ) (ψ : AddChar A ℂ),
      SignedFourierProjection.fourier (fun _ : A => c) ψ = if ψ = 0 then c else 0 := by
    intro c ψ
    by_cases hψ : ψ = 0
    · subst hψ
      rw [ite_eq_left rfl]
      unfold SignedFourierProjection.fourier
      simp
    · rw [ite_eq_right hψ]
      have hex : ∃ a : A, ψ a ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hψ
        ext a
        exact hall a
      obtain ⟨a, ha⟩ := hex
      exact fourier_eq_zero_of_period a (fun _ => c) ψ (fun _ => rfl) ha
  have hg_fourier : ∀ ψ : AddChar A ℂ,
      SignedFourierProjection.fourier g ψ =
        if ψ = 0 then 0 else (∑ t : A, ν t * ψ t) * SignedFourierProjection.fourier f ψ := by
    intro ψ
    change SignedFourierProjection.fourier (fun u => (∑ t : A, ν t * f (u + t)) - (𝔼 z : A, f z)) ψ = _
    rw [fourier_sub, hconv_fourier, hconst_fourier]
    by_cases hψ : ψ = 0
    · subst hψ
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hf0 : SignedFourierProjection.fourier f 0 = 𝔼 z : A, f z := by
        unfold SignedFourierProjection.fourier; simp
      have hsum0 : (∑ t : A, ν t * (0 : AddChar A ℂ) t) = 1 := by simpa using hν
      rw [hsum0, one_mul, hf0, sub_self]
    · rw [ite_eq_right hψ, ite_eq_right hψ, sub_zero]
  rw [← fourier_parseval g, ← fourier_parseval f, Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ => ?_
  rw [hg_fourier ψ]
  by_cases hψ : ψ = 0
  · rw [ite_eq_left hψ, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · rw [ite_eq_right hψ, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hhat ψ hψ) 2) (sq_nonneg _)

/-- **Exact Multiplicative Parseval Variance Bound on any Finite Abelian Group `G`**:
Instantiates `stepI_additive_convolution_variance_le` on `Additive G` (in particular on the unit
group `G_E = (F[X] ⧸ Ideal.span {E})ˣ` of Proposition 3.3 Step (i)). -/
theorem stepI_multiplicative_parseval {G : Type*} [CommGroup G] [Fintype G]
    (ν f : G → ℂ) (hν : ∑ t : G, ν t = 1) {M : ℝ} (hM0 : 0 ≤ M)
    (hhat : ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 0 → ‖∑ t : G, ν t * ψ (Additive.ofMul t)‖ ≤ M) :
    (𝔼 u : G, ‖(∑ t : G, ν t * f (u * t)) - (𝔼 z : G, f z)‖ ^ 2) ≤
      M ^ 2 * (𝔼 z : G, ‖f z‖ ^ 2) := by
  let _ : Fintype (Additive G) := Fintype.ofEquiv G Additive.ofMul
  let νA : Additive G → ℂ := fun t => ν (Additive.toMul t)
  let fA : Additive G → ℂ := fun z => f (Additive.toMul z)
  have hνA : ∑ t : Additive G, νA t = 1 := by
    rw [← Additive.ofMul.sum_comp]; exact hν
  have hhatA : ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 0 → ‖∑ t : Additive G, νA t * ψ t‖ ≤ M := by
    intro ψ hψ
    rw [← Additive.ofMul.sum_comp]
    exact hhat ψ hψ
  have hmain := stepI_additive_convolution_variance_le νA fA hνA hM0 hhatA
  have hEqMean : (𝔼 z : Additive G, fA z) = 𝔼 z : G, f z :=
    (Fintype.expect_equiv Additive.ofMul _ _ fun _ => rfl).symm
  have hEqL2 : (𝔼 z : Additive G, ‖fA z‖ ^ 2) = 𝔼 z : G, ‖f z‖ ^ 2 :=
    (Fintype.expect_equiv Additive.ofMul _ _ fun _ => rfl).symm
  have hEqLHS :
      (𝔼 u : Additive G, ‖(∑ t : Additive G, νA t * fA (u + t)) - (𝔼 z : Additive G, fA z)‖ ^ 2) =
      𝔼 u : G, ‖(∑ t : G, ν t * f (u * t)) - (𝔼 z : G, f z)‖ ^ 2 := by
    rw [hEqMean]
    refine (Fintype.expect_equiv Additive.ofMul _ _ fun u => ?_).symm
    congr 2
    rw [← Additive.ofMul.sum_comp]
    rfl
  rw [hEqLHS, hEqL2] at hmain
  exact hmain

/-- **Exact Injectivity of the Target-Residue Map `J ↦ (F_tgt / J) mod E`** (Prop 3.3 Step (i)):
Whenever `E` is monic with `u₀ < E.natDegree`, `IsCoprime F_tgt E`, and `J₁, J₂ ∈ M F u₀` satisfy
`u₁ * J₁ ≡ F_tgt (mod E)` and `u₂ * J₂ ≡ F_tgt (mod E)` for units `u₁, u₂ ∈ (F[X]/(E))ˣ`,
equality of target residues `u₁ = u₂` forces `J₁ = J₂`! -/
theorem stepI_target_residue_injective {F : Type*} [Field F]
    {E F_tgt J₁ J₂ : F[X]} {u₀ : ℕ}
    (hEm : E.Monic) (hlt : u₀ < E.natDegree) (hcopF : IsCoprime F_tgt E)
    (hJ1 : J₁ ∈ M F u₀) (hJ2 : J₂ ∈ M F u₀)
    {u₁ u₂ : (F[X] ⧸ Ideal.span ({E} : Set F[X]))ˣ}
    (h1 : (u₁ : F[X] ⧸ Ideal.span ({E} : Set F[X])) * Ideal.Quotient.mk _ J₁ = Ideal.Quotient.mk _ F_tgt)
    (h2 : (u₂ : F[X] ⧸ Ideal.span ({E} : Set F[X])) * Ideal.Quotient.mk _ J₂ = Ideal.Quotient.mk _ F_tgt)
    (huEq : u₁ = u₂) : J₁ = J₂ := by
  subst huEq
  have hmk : Ideal.Quotient.mk (Ideal.span ({E} : Set F[X])) J₁ =
      Ideal.Quotient.mk (Ideal.span ({E} : Set F[X])) J₂ := by
    have hmul : (u₁ : F[X] ⧸ Ideal.span ({E} : Set F[X])) * Ideal.Quotient.mk _ J₁ =
        (u₁ : F[X] ⧸ Ideal.span ({E} : Set F[X])) * Ideal.Quotient.mk _ J₂ := h1.trans h2.symm
    have h := congrArg (fun x => ((u₁⁻¹ : (F[X] ⧸ Ideal.span ({E} : Set F[X]))ˣ) :
        F[X] ⧸ Ideal.span ({E} : Set F[X])) * x) hmul
    simpa [← mul_assoc] using h
  have hdvd : E ∣ J₁ - J₂ := by
    have hsub : Ideal.Quotient.mk (Ideal.span ({E} : Set F[X])) (J₁ - J₂) = 0 := by
      rw [map_sub, hmk, sub_self]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
  by_contra hne
  have hsub_ne : J₁ - J₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_V : J₁ - J₂ ∈ V F u₀ := by
    have hrew : J₁ - J₂ = (J₁ - X ^ u₀) - (J₂ - X ^ u₀) := by ring
    rw [hrew]
    exact (V F u₀).sub_mem ((mem_M_iff_sub_X_pow_mem_V F).mp hJ1)
      ((mem_M_iff_sub_X_pow_mem_V F).mp hJ2)
  have hdeg_lt : (J₁ - J₂).natDegree < u₀ :=
    (natDegree_lt_iff_degree_lt hsub_ne).mpr (Polynomial.mem_degreeLT.mp hsub_V)
  have hdeg_ge : E.natDegree ≤ (J₁ - J₂).natDegree := natDegree_le_of_dvd hdvd hsub_ne
  have _ := hcopF; have _ := hEm
  omega

/-- **Exact Good-Row Chebyshev Prevalence Bound (Prop 3.3 Step (i))**:
For a `[0, 1]`-valued function `f : G → ℝ` with positive mean `μ = 𝔼 f > 0`, a real kernel
`ν : G → ℝ` (`∑ ν = 1`) whose nontrivial Fourier coefficients are bounded by `M ≥ 0`, and any
subset `S ⊆ G`, the number of bad residues `u ∈ S` where `(∑ t, ν t * f (u * t)) < μ / 2` is at
most `4 * M^2 * |G| / μ`. -/
theorem stepI_good_row_prevalence {G : Type*} [CommGroup G] [Fintype G]
    (ν f : G → ℝ) (hν : ∑ t : G, ν t = 1)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hhat : ∀ ψ : AddChar (Additive G) ℂ, ψ ≠ 0 → ‖∑ t : G, (ν t : ℂ) * ψ (Additive.ofMul t)‖ ≤ M)
    (hμpos : 0 < 𝔼 z : G, f z) (S : Finset G) :
    ((S.filter fun u => (∑ t : G, ν t * f (u * t)) < (𝔼 z : G, f z) / 2).card : ℝ) ≤
      4 * M ^ 2 * (Fintype.card G : ℝ) / (𝔼 z : G, f z) := by
  let μ : ℝ := 𝔼 z : G, f z
  have hνC : ∑ t : G, (ν t : ℂ) = 1 := by exact_mod_cast hν
  have hvarC := stepI_multiplicative_parseval (fun t => (ν t : ℂ)) (fun z => (f z : ℂ)) hνC hM0 hhat
  have hmeanC : (𝔼 z : G, (f z : ℂ)) = (μ : ℂ) := by
    unfold μ
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    push_cast; rfl
  have hL2_le : (𝔼 z : G, ‖(f z : ℂ)‖ ^ 2) ≤ μ := by
    refine Finset.expect_le_expect fun z _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hf0 z)]
    nlinarith [hf0 z, hf1 z]
  have hvarR : (𝔼 u : G, ((∑ t : G, ν t * f (u * t)) - μ) ^ 2) ≤ M ^ 2 * μ := by
    have hLHS : (𝔼 u : G, ((∑ t : G, ν t * f (u * t)) - μ) ^ 2) =
        𝔼 u : G, ‖(∑ t : G, (ν t : ℂ) * (f (u * t) : ℂ)) - (𝔼 z : G, (f z : ℂ))‖ ^ 2 := by
      refine Finset.expect_congr rfl fun u _ => ?_
      rw [hmeanC]
      have hsumC : (∑ t : G, (ν t : ℂ) * (f (u * t) : ℂ)) = ((∑ t : G, ν t * f (u * t) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsumC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hLHS]
    exact hvarC.trans (mul_le_mul_of_nonneg_left hL2_le (sq_nonneg M))
  have hsum_var : (∑ u : G, ((∑ t : G, ν t * f (u * t)) - μ) ^ 2) ≤
      (Fintype.card G : ℝ) * (M ^ 2 * μ) := by
    rw [Fintype.expect_eq_sum_div_card] at hvarR
    have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
    have h := (div_le_iff₀ hcard_pos).mp hvarR
    linarith
  let Bad := S.filter fun u => (∑ t : G, ν t * f (u * t)) < μ / 2
  have hbad_lb : (Bad.card : ℝ) * (μ / 2) ^ 2 ≤ (Fintype.card G : ℝ) * (M ^ 2 * μ) := by
    calc
      (Bad.card : ℝ) * (μ / 2) ^ 2
          = ∑ _u ∈ Bad, (μ / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Bad, ((∑ t : G, ν t * f (u * t)) - μ) ^ 2 := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hlt := (Finset.mem_filter.mp hu).2
            nlinarith [hμpos]
      _ ≤ ∑ u : G, ((∑ t : G, ν t * f (u * t)) - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ (Fintype.card G : ℝ) * (M ^ 2 * μ) := hsum_var
  have hμsq : 0 < (μ / 2) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ hμpos]
  nlinarith

end StepI

/-! ### 3.2 Step (ii): Exact `w_Q`-weighted unit-cutoff bound with ZERO `q^{2ℓ}` loss -/

section StepII

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

/-- **Exact `w_Q`-Weighted Prime-Divisibility Identity (Zero `q^{2ℓ}` Loss!)**:
For any monic `Q : F[X]` with `3 * Q.natDegree ≤ m`, coprime to `E, D, P`, and ANY monic
irreducible `π ∣ Q`, the `w_Q`-weighted expectation of `1_{π ∣ C₀ - E * x}` equals **EXACTLY**
`q^{-deg π}` (with ZERO `q^{2ℓ}` blowup)! -/
theorem stepII_expect_cubicDivWeight_dvd_prime_eq {m : ℕ}
    {Q E D P C₀ π : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m)
    (hπm : π.Monic) (hπi : Irreducible π) (hπQ : π ∣ Q) :
    (𝔼 x : V F m,
      cubicDivWeight Q (fun t : V F m => CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)) x *
        if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0) =
      ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹ := by
  classical
  let ℓ := Q.natDegree
  let B := E * D
  have hBQ : IsCoprime B Q := hEQ.mul_left hDQ
  have hEPQ : IsCoprime (E * P) Q := hEQ.mul_left hPQ
  have hEPQ3 : IsCoprime (E * P) (Q ^ 3) := hEPQ.pow_right
  have hQ3m : (Q ^ 3).Monic := hQ.pow 3
  have hQ3deg : (Q ^ 3).natDegree = 3 * ℓ := by rw [natDegree_pow]
  obtain ⟨EPinv, s, hEPbez⟩ := hEPQ3
  let K (x : V F m) : F[X] := CartierWronskian.wronskian B ((C₀ - E * x.1) * P)
  let Goodπ := {x : V F m // Q ^ 3 ∣ K x ∧ π ∣ C₀ - E * x.1}
  let Target (a : V F ℓ) := {x : V F m // Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a.1 ^ 3)}
  let Baseπ := {a : V F ℓ // π ∣ a.1}
  have hprime : Prime π := irreducible_iff_prime.mp hπi
  have hnotπP : ¬ π ∣ P := fun hd => hπi.not_isUnit (isUnit_of_dvd_one (by
    obtain ⟨u, v, huv⟩ := hPQ
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_right hπQ v)))
  have hnotπB : ¬ π ∣ B := fun hd => hπi.not_isUnit (isUnit_of_dvd_one (by
    obtain ⟨u, v, huv⟩ := hBQ
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_right hπQ v)))
  have hcong_char : ∀ (a : V F ℓ) (x : V F m),
      Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a.1 ^ 3) →
      (Q ^ 3 ∣ (C₀ - E * x.1) * P - B * a.1 ^ 3) := by
    intro a x ha
    have h1 : Q ^ 3 ∣ (E * P) * (x.1 - EPinv * (C₀ * P - B * a.1 ^ 3)) :=
      dvd_mul_of_dvd_right ha (E * P)
    have h2 : Q ^ 3 ∣ (EPinv * (E * P) - 1) * (C₀ * P - B * a.1 ^ 3) :=
      dvd_mul_of_dvd_left ⟨-s, by linear_combination hEPbez⟩ _
    convert dvd_neg.mpr (dvd_add h1 h2) using 1; ring
  have hπ_iff : ∀ (a : V F ℓ) (x : V F m),
      Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a.1 ^ 3) →
      (π ∣ C₀ - E * x.1 ↔ π ∣ a.1) := by
    intro a x ha
    have hsub : π ∣ (C₀ - E * x.1) * P - B * a.1 ^ 3 :=
      (hπQ.trans (dvd_pow_self Q (by decide : 3 ≠ 0))).trans (hcong_char a x ha)
    constructor
    · intro hπC
      have h1 : π ∣ (C₀ - E * x.1) * P := dvd_mul_of_dvd_left hπC P
      have h2 : π ∣ B * a.1 ^ 3 := by
        have := dvd_sub h1 hsub
        simpa using this
      have h3 : π ∣ a.1 ^ 3 := (hprime.dvd_mul.mp h2).resolve_left hnotπB
      exact hprime.dvd_of_dvd_pow h3
    · intro hπa
      have h1 : π ∣ B * a.1 ^ 3 := dvd_mul_of_dvd_right (hπa.trans (dvd_pow_self a.1 (by decide : 3 ≠ 0))) B
      have h2 : π ∣ (C₀ - E * x.1) * P := by
        have := dvd_add hsub h1
        simpa using this
      exact (hprime.dvd_mul.mp h2).resolve_right hnotπP
  have hiff : ∀ x : V F m,
      (Q ^ 3 ∣ K x ∧ π ∣ C₀ - E * x.1) ↔
        ∃ a : Baseπ, Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a.1.1 ^ 3) := by
    intro x
    constructor
    · rintro ⟨hK, hπC⟩
      rw [show K x = CartierWronskian.wronskian B ((C₀ - E * x.1) * P) from rfl,
        dvd_cube_wronskian_iff hQ hBQ] at hK
      obtain ⟨A_Q, L, hEq⟩ := hK
      let a₀ : F[X] := A_Q %ₘ Q
      have ha₀_mem : a₀ ∈ V F ℓ := Polynomial.mem_degreeLT.mpr
        ((degree_modByMonic_lt A_Q hQ).trans_eq (by rw [degree_eq_natDegree hQ.ne_zero]))
      have ha₀_dvd : Q ^ 3 ∣ A_Q ^ 3 - a₀ ^ 3 := by
        have h1 : Q ∣ A_Q - a₀ := by simpa using dvd_neg.mpr (dvd_modByMonic_sub A_Q Q)
        have h3 : (A_Q - a₀) ^ 3 = A_Q ^ 3 - a₀ ^ 3 := by rw [sub_eq_add_neg, add_pow_char]; ring
        rw [← h3]; exact pow_dvd_pow_of_dvd h1 3
      have hxt : Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a₀ ^ 3) := by
        have hEPx : Q ^ 3 ∣ (E * P) * x.1 - (C₀ * P - B * a₀ ^ 3) := by
          have h2 : Q ^ 3 ∣ (E * P) * x.1 - (C₀ * P - B * A_Q ^ 3) := ⟨-L, by linear_combination -hEq⟩
          have h3 : Q ^ 3 ∣ B * (A_Q ^ 3 - a₀ ^ 3) := dvd_mul_of_dvd_right ha₀_dvd B
          convert dvd_sub h2 h3 using 1; ring
        have hmul : Q ^ 3 ∣ EPinv * ((E * P) * x.1 - (C₀ * P - B * a₀ ^ 3)) :=
          dvd_mul_of_dvd_right hEPx EPinv
        have hbez' : Q ^ 3 ∣ (EPinv * (E * P) - 1) * x.1 :=
          dvd_mul_of_dvd_left ⟨-s, by linear_combination hEPbez⟩ x.1
        convert dvd_sub hmul hbez' using 1; ring
      have hπa : π ∣ a₀ := (hπ_iff ⟨a₀, ha₀_mem⟩ x hxt).mp hπC
      exact ⟨⟨⟨a₀, ha₀_mem⟩, hπa⟩, hxt⟩
    · rintro ⟨a, ha⟩
      refine ⟨?_, (hπ_iff a.1 x ha).mpr a.2⟩
      rw [show K x = CartierWronskian.wronskian B ((C₀ - E * x.1) * P) from rfl,
        dvd_cube_wronskian_iff hQ hBQ]
      obtain ⟨L, hL⟩ := hcong_char a.1 x ha
      exact ⟨a.1.1, L, by linear_combination hL⟩
  have huniq : ∀ (a₁ a₂ : Baseπ) (x : V F m),
      Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a₁.1.1 ^ 3) →
      Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a₂.1.1 ^ 3) → a₁ = a₂ := by
    intro a₁ a₂ x h1 h2
    have hdiff : Q ^ 3 ∣ EPinv * B * (a₁.1.1 ^ 3 - a₂.1.1 ^ 3) := by
      convert dvd_sub h1 h2 using 1; ring
    have hcop_EPinv : IsCoprime EPinv (Q ^ 3) := ⟨E * P, s, by linear_combination hEPbez⟩
    have hcop_prod : IsCoprime (EPinv * B) (Q ^ 3) := hcop_EPinv.mul_left hBQ.pow_right
    have hcube : Q ^ 3 ∣ (a₁.1.1 - a₂.1.1) ^ 3 := by
      have h3 : (a₁.1.1 - a₂.1.1) ^ 3 = a₁.1.1 ^ 3 - a₂.1.1 ^ 3 := by
        rw [sub_eq_add_neg, add_pow_char]; ring
      rw [h3]; exact hcop_prod.symm.dvd_of_dvd_mul_left hdiff
    apply Subtype.ext; apply Subtype.ext
    by_contra hne
    have hne' : a₁.1.1 - a₂.1.1 ≠ 0 := sub_ne_zero.mpr hne
    have hlt : (a₁.1.1 - a₂.1.1).natDegree < ℓ :=
      (natDegree_lt_iff_degree_lt hne').mpr (Polynomial.mem_degreeLT.mp ((V F ℓ).sub_mem a₁.1.2 a₂.1.2))
    have hle : (Q ^ 3).natDegree ≤ ((a₁.1.1 - a₂.1.1) ^ 3).natDegree :=
      natDegree_le_of_dvd hcube (pow_ne_zero 3 hne')
    rw [hQ3deg, natDegree_pow] at hle; omega
  let e : (Σ a : Baseπ, Target a.1) ≃ Goodπ :=
    Equiv.ofBijective (fun p => ⟨p.2.1, (hiff p.2.1).mpr ⟨p.1, p.2.2⟩⟩)
      ⟨fun ⟨a₁, x₁, hx₁⟩ ⟨a₂, x₂, hx₂⟩ he => by
          have hx : x₁ = x₂ := congrArg Subtype.val he
          subst hx
          have ha : a₁ = a₂ := huniq a₁ a₂ x₁ hx₁ hx₂
          subst ha; rfl,
       fun ⟨x, hx⟩ => by
          obtain ⟨a, ha⟩ := (hiff x).mp hx
          exact ⟨⟨a, x, ha⟩, rfl⟩⟩
  have hπdeg_le : π.natDegree ≤ ℓ := natDegree_le_of_dvd hπQ hQ.ne_zero
  have hBase_card : Fintype.card Baseπ = (Fintype.card F) ^ (ℓ - π.natDegree) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_box_dvd_eq π hπm.ne_zero hπdeg_le
  have hGood_card : Nat.card Goodπ = (Fintype.card F) ^ (m - 2 * ℓ - π.natDegree) := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : (∑ a : Baseπ, Fintype.card (Target a.1)) =
        ∑ _a : Baseπ, (Fintype.card F) ^ (m - 3 * ℓ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Nat.card_eq_fintype_card, card_box_congr_eq (Q ^ 3) _ hQ3m.ne_zero (hQ3deg.symm ▸ hfit),
        hQ3deg]
    rw [hsum, Finset.sum_const, Finset.card_univ, hBase_card, smul_eq_mul, ← pow_add]
    congr 1; omega
  rw [Fintype.expect_eq_sum_div_card]
  have hsum :
      (∑ x : V F m, cubicDivWeight Q K x * if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0) =
        (Nat.card Goodπ : ℝ) * (Fintype.card F : ℝ) ^ (2 * ℓ) := by
    have hrew :
        (∑ x : V F m, cubicDivWeight Q K x * if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0) =
          ∑ x ∈ (Finset.univ : Finset (V F m)).filter (fun x => Q ^ 3 ∣ K x ∧ π ∣ C₀ - E * x.1),
            (Fintype.card F : ℝ) ^ (2 * ℓ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold cubicDivWeight
      by_cases h1 : Q ^ 3 ∣ K x <;> by_cases h2 : π ∣ C₀ - E * x.1 <;> simp [h1, h2, ℓ]
    rw [hrew, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (∑ x : V F m, cubicDivWeight Q K x * if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0) /
    (Fintype.card (V F m) : ℝ) = ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹
  rw [hsum, hGood_card, card_V, Nat.cast_pow, Nat.cast_pow, ← pow_add]
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hexp : π.natDegree + (m - 2 * ℓ - π.natDegree + 2 * ℓ) = m := by omega
  rw [div_eq_iff (pow_pos hqpos m).ne', eq_inv_mul_iff_mul_eq₀ (pow_pos hqpos π.natDegree).ne',
    ← pow_add, hexp]

/-- **Exact `w_Q`-Weighted Unit-Cutoff Union Bound (`𝔼[w_Q · 1_{¬IsCoprime(C, Q)}] ≤ ∑_{π ∣ Q} q^{-deg π}`)**:
Sum of `stepII_expect_cubicDivWeight_dvd_prime_eq` over all prime factors of `Q`, with ZERO `q^{2ℓ}` loss! -/
theorem stepII_expect_cubicDivWeight_not_coprime_le {m : ℕ}
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m) :
    (𝔼 x : V F m,
      cubicDivWeight Q (fun t : V F m => CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)) x *
        if ¬ IsCoprime (C₀ - E * x.1) Q then (1 : ℝ) else 0) ≤
      ∑ π ∈ AsymmetricRough.factorSet Q, ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹ := by
  let K (t : V F m) := CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)
  have hpt : ∀ x : V F m,
      cubicDivWeight Q K x * (if ¬ IsCoprime (C₀ - E * x.1) Q then (1 : ℝ) else 0) ≤
        ∑ π ∈ AsymmetricRough.factorSet Q,
          cubicDivWeight Q K x * (if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0) := by
    intro x
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (cubicDivWeight_nonneg Q K x)
    by_cases hnc : ¬ IsCoprime (C₀ - E * x.1) Q
    · rw [ite_eq_left hnc]
      have hex : ∃ π ∈ AsymmetricRough.factorSet Q, π ∣ C₀ - E * x.1 := by
        let g := EuclideanDomain.gcd (C₀ - E * x.1) Q
        have hnu : ¬ IsUnit g := fun hu => hnc (by
          obtain ⟨u, huEq⟩ := hu
          refine ⟨EuclideanDomain.gcdA (C₀ - E * x.1) Q * (u⁻¹ : F[X]ˣ),
            EuclideanDomain.gcdB (C₀ - E * x.1) Q * (u⁻¹ : F[X]ˣ), ?_⟩
          have hbez := EuclideanDomain.gcd_eq_gcd_ab (C₀ - E * x.1) Q
          have h1 : (C₀ - E * x.1) * EuclideanDomain.gcdA (C₀ - E * x.1) Q +
              Q * EuclideanDomain.gcdB (C₀ - E * x.1) Q = (u : F[X]) :=
            hbez.symm.trans huEq.symm
          have h2 : (u : F[X]) * (u⁻¹ : F[X]ˣ) = 1 := by exact_mod_cast Units.mul_inv u
          calc
            EuclideanDomain.gcdA (C₀ - E * x.1) Q * (u⁻¹ : F[X]ˣ) * (C₀ - E * x.1) +
                EuclideanDomain.gcdB (C₀ - E * x.1) Q * (u⁻¹ : F[X]ˣ) * Q
                = ((C₀ - E * x.1) * EuclideanDomain.gcdA (C₀ - E * x.1) Q +
                    Q * EuclideanDomain.gcdB (C₀ - E * x.1) Q) * (u⁻¹ : F[X]ˣ) := by ring
            _ = (u : F[X]) * (u⁻¹ : F[X]ˣ) := by rw [h1]
            _ = 1 := h2)
        have hgne : g ≠ 0 := fun hz => hQ.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right _ _))
        obtain ⟨π₀, hπ₀i, hπ₀g⟩ := WfDvdMonoid.exists_irreducible_factor hnu hgne
        let π := normalize π₀
        have hπm : π.Monic := Polynomial.monic_normalize hπ₀i.ne_zero
        have hπi : Irreducible π := (associated_normalize π₀).irreducible hπ₀i
        have hπg : π ∣ g := (associated_normalize π₀).symm.dvd.trans hπ₀g
        exact ⟨π, (AsymmetricRough.mem_factorSet hQ.ne_zero).mpr
          ⟨hπi, hπm, hπg.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
          hπg.trans (EuclideanDomain.gcd_dvd_left _ _)⟩
      obtain ⟨π₀, hπ₀, hπ₀d⟩ := hex
      have hle : (if π₀ ∣ C₀ - E * x.1 then (1 : ℝ) else 0) ≤
          ∑ π ∈ AsymmetricRough.factorSet Q, if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun π => if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hπ₀
      simpa [hπ₀d] using hle
    · rw [ite_eq_right hnc]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc
    (𝔼 x : V F m, cubicDivWeight Q K x * if ¬ IsCoprime (C₀ - E * x.1) Q then (1 : ℝ) else 0)
        ≤ 𝔼 x : V F m, ∑ π ∈ AsymmetricRough.factorSet Q,
            cubicDivWeight Q K x * if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0 :=
          Finset.expect_le_expect fun x _ => hpt x
    _ = ∑ π ∈ AsymmetricRough.factorSet Q,
          𝔼 x : V F m, cubicDivWeight Q K x * if π ∣ C₀ - E * x.1 then (1 : ℝ) else 0 :=
          Finset.expect_sum_comm _ _ _
    _ = ∑ π ∈ AsymmetricRough.factorSet Q, ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹ := by
          refine Finset.sum_congr rfl fun π hπ => ?_
          obtain ⟨hπi, hπm, hπQ⟩ := (AsymmetricRough.mem_factorSet hQ.ne_zero).mp hπ
          exact stepII_expect_cubicDivWeight_dvd_prime_eq hQ hEQ hDQ hPQ hfit hπm hπi hπQ

end StepII

/-! ### 3.3 Step (iii): Quantifier-safe deweighting, greedy collision-divisor accumulation, & atomic 3-step bridge -/

section StepIII

/-- **Exact Quantifier-Safe Deweighting + Bonferroni/Regularity Replacement Inequality (Prop 3.3 Step (iii))**:
For any `1`-bounded signed function `s`, indicator `0 ≤ indR ≤ W₀`, nonnegative weight `g`,
positive coarse projection `g_j ≥ μ₀ > 0`, and regularized weight `0 ≤ g_reg ≤ g`, setting
`a(x) := (g_j x)⁻¹` (so `1 = a g + a (g_j - g)`), the Fourier norm of `a` NEVER multiplies the
deweighting, Bonferroni, or regularity error terms:
`|𝔼 (s * indR)| ≤ |𝔼 (s * a * W₀ * g_reg)| + μ₀⁻¹ * (𝔼 (indR * |g - g_j|) + 𝔼 ((W₀ - indR) * g) + 𝔼 (W₀ * (g - g_reg)))`. -/
theorem stepIII_quantifier_safe_deweight_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (s indR W₀ g g_j g_reg : Ω → ℝ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hs : ∀ x, |s x| ≤ 1)
    (hind0 : ∀ x, 0 ≤ indR x) (hindW : ∀ x, indR x ≤ W₀ x)
    (hg0 : ∀ x, 0 ≤ g x) (hgj : ∀ x, μ₀ ≤ g_j x)
    (hreg0 : ∀ x, 0 ≤ g_reg x) (hreg_le : ∀ x, g_reg x ≤ g x) :
    |𝔼 x : Ω, s x * indR x| ≤
      |𝔼 x : Ω, s x * (g_j x)⁻¹ * W₀ x * g_reg x| +
      μ₀⁻¹ * ((𝔼 x : Ω, indR x * |g x - g_j x|) +
              (𝔼 x : Ω, (W₀ x - indR x) * g x) +
              (𝔼 x : Ω, W₀ x * (g x - g_reg x))) := by
  have hpt : ∀ x : Ω,
      s x * indR x - s x * (g_j x)⁻¹ * W₀ x * g_reg x =
        s x * (g_j x)⁻¹ * indR x * (g_j x - g x) -
        s x * (g_j x)⁻¹ * (W₀ x - indR x) * g x +
        s x * (g_j x)⁻¹ * W₀ x * (g x - g_reg x) := by
    intro x
    have hgj_ne : g_j x ≠ 0 := (hμ₀.trans_le (hgj x)).ne'
    have h1 : (g_j x)⁻¹ * g_j x = 1 := inv_mul_cancel₀ hgj_ne
    calc
      s x * indR x - s x * (g_j x)⁻¹ * W₀ x * g_reg x
          = s x * ((g_j x)⁻¹ * g_j x) * indR x - s x * (g_j x)⁻¹ * W₀ x * g_reg x := by
            rw [h1, mul_one]
      _ = _ := by ring
  have hdiff_abs : ∀ x : Ω,
      |s x * indR x - s x * (g_j x)⁻¹ * W₀ x * g_reg x| ≤
        μ₀⁻¹ * (indR x * |g x - g_j x| + (W₀ x - indR x) * g x + W₀ x * (g x - g_reg x)) := by
    intro x
    have hgj_pos : 0 < g_j x := hμ₀.trans_le (hgj x)
    have hinv_le : (g_j x)⁻¹ ≤ μ₀⁻¹ := inv_anti₀ hμ₀ (hgj x)
    have hW0 : 0 ≤ W₀ x := (hind0 x).trans (hindW x)
    have h1 : |s x * (g_j x)⁻¹ * indR x * (g_j x - g x)| ≤ μ₀⁻¹ * (indR x * |g x - g_j x|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hgj_pos), abs_of_nonneg (hind0 x),
        abs_sub_comm]
      have hsa : |s x| * (g_j x)⁻¹ ≤ 1 * μ₀⁻¹ :=
        mul_le_mul (hs x) hinv_le (inv_nonneg.mpr hgj_pos.le) zero_le_one
      rw [one_mul] at hsa
      calc
        |s x| * (g_j x)⁻¹ * indR x * |g x - g_j x|
            = (|s x| * (g_j x)⁻¹) * (indR x * |g x - g_j x|) := by ring
        _ ≤ μ₀⁻¹ * (indR x * |g x - g_j x|) :=
              mul_le_mul_of_nonneg_right hsa (mul_nonneg (hind0 x) (abs_nonneg _))
    have h2 : |s x * (g_j x)⁻¹ * (W₀ x - indR x) * g x| ≤ μ₀⁻¹ * ((W₀ x - indR x) * g x) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hgj_pos),
        abs_of_nonneg (sub_nonneg.mpr (hindW x)), abs_of_nonneg (hg0 x)]
      have hsa : |s x| * (g_j x)⁻¹ ≤ 1 * μ₀⁻¹ :=
        mul_le_mul (hs x) hinv_le (inv_nonneg.mpr hgj_pos.le) zero_le_one
      rw [one_mul] at hsa
      calc
        |s x| * (g_j x)⁻¹ * (W₀ x - indR x) * g x
            = (|s x| * (g_j x)⁻¹) * ((W₀ x - indR x) * g x) := by ring
        _ ≤ μ₀⁻¹ * ((W₀ x - indR x) * g x) :=
              mul_le_mul_of_nonneg_right hsa (mul_nonneg (sub_nonneg.mpr (hindW x)) (hg0 x))
    have h3 : |s x * (g_j x)⁻¹ * W₀ x * (g x - g_reg x)| ≤ μ₀⁻¹ * (W₀ x * (g x - g_reg x)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hgj_pos),
        abs_of_nonneg hW0, abs_of_nonneg (sub_nonneg.mpr (hreg_le x))]
      have hsa : |s x| * (g_j x)⁻¹ ≤ 1 * μ₀⁻¹ :=
        mul_le_mul (hs x) hinv_le (inv_nonneg.mpr hgj_pos.le) zero_le_one
      rw [one_mul] at hsa
      calc
        |s x| * (g_j x)⁻¹ * W₀ x * (g x - g_reg x)
            = (|s x| * (g_j x)⁻¹) * (W₀ x * (g x - g_reg x)) := by ring
        _ ≤ μ₀⁻¹ * (W₀ x * (g x - g_reg x)) :=
              mul_le_mul_of_nonneg_right hsa (mul_nonneg hW0 (sub_nonneg.mpr (hreg_le x)))
    rw [hpt x]
    have htri1 := abs_add_le (s x * (g_j x)⁻¹ * indR x * (g_j x - g x) -
        s x * (g_j x)⁻¹ * (W₀ x - indR x) * g x) (s x * (g_j x)⁻¹ * W₀ x * (g x - g_reg x))
    have htri2 := abs_sub (s x * (g_j x)⁻¹ * indR x * (g_j x - g x))
      (s x * (g_j x)⁻¹ * (W₀ x - indR x) * g x)
    have _ := hreg0 x
    linarith
  have hsub := abs_sub_abs_le_abs_sub (𝔼 x : Ω, s x * indR x) (𝔼 x : Ω, s x * (g_j x)⁻¹ * W₀ x * g_reg x)
  rw [← Finset.expect_sub_distrib] at hsub
  have habs_exp : ∀ f : Ω → ℝ, |𝔼 x : Ω, f x| ≤ 𝔼 x : Ω, |f x| := fun f => by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
      abs_of_pos (show (0 : ℝ) < (Fintype.card Ω : ℝ) by exact_mod_cast Fintype.card_pos)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hexp_le :
      |𝔼 x : Ω, (s x * indR x - s x * (g_j x)⁻¹ * W₀ x * g_reg x)| ≤
        μ₀⁻¹ * ((𝔼 x : Ω, indR x * |g x - g_j x|) +
                (𝔼 x : Ω, (W₀ x - indR x) * g x) +
                (𝔼 x : Ω, W₀ x * (g x - g_reg x))) := by
    calc
      |𝔼 x : Ω, (s x * indR x - s x * (g_j x)⁻¹ * W₀ x * g_reg x)|
          ≤ 𝔼 x : Ω, |s x * indR x - s x * (g_j x)⁻¹ * W₀ x * g_reg x| := habs_exp _
      _ ≤ 𝔼 x : Ω, μ₀⁻¹ * (indR x * |g x - g_j x| + (W₀ x - indR x) * g x + W₀ x * (g x - g_reg x)) :=
            Finset.expect_le_expect fun x _ => hdiff_abs x
      _ = μ₀⁻¹ * 𝔼 x : Ω, (indR x * |g x - g_j x| + (W₀ x - indR x) * g x + W₀ x * (g x - g_reg x)) :=
            (Finset.mul_expect _ _ _).symm
      _ = μ₀⁻¹ * ((𝔼 x : Ω, indR x * |g x - g_j x|) +
                  (𝔼 x : Ω, (W₀ x - indR x) * g x) +
                  (𝔼 x : Ω, W₀ x * (g x - g_reg x))) := by
            rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
  linarith

/-- **Greedy Smooth-Divisor Accumulation in Any Band `[L_lo, L_hi]` with `L_hi - L_lo ≥ B`
(Prop 3.3 Step (iii))**:
Whenever a nonzero polynomial `K₁ : F[X]` is `B`-smooth (every irreducible factor has degree `≤ B`)
and the degree sum of its distinct monic prime factors is at least `L_lo`, and `L_lo + B ≤ L_hi`,
there exists a monic squarefree divisor `L ∣ K₁` with `L_lo ≤ L.natDegree ∧ L.natDegree ≤ L_hi`! -/
theorem stepIII_exists_collision_divisor_in_band {F : Type*} [Field F]
    {K₁ : F[X]} (hK₁ : K₁ ≠ 0) {B L_lo L_hi : ℕ}
    (hsmooth : ∀ π ∈ AsymmetricRough.factorSet K₁, π.natDegree ≤ B)
    (hdeg_ge : L_lo ≤ ∑ π ∈ AsymmetricRough.factorSet K₁, π.natDegree)
    (hgap : L_lo + B ≤ L_hi) :
    ∃ L : F[X], L.Monic ∧ Squarefree L ∧ L ∣ K₁ ∧ L_lo ≤ L.natDegree ∧ L.natDegree ≤ L_hi := by
  -- First greedily extract a subset `T ⊆ factorSet K₁` with `∑_{π ∈ T} deg π ∈ [L_lo, L_lo + B]`.
  have hsubset : ∀ S : Finset F[X],
      (∀ π ∈ S, π.natDegree ≤ B) →
      L_lo ≤ ∑ π ∈ S, π.natDegree →
      ∃ T ⊆ S, L_lo ≤ ∑ π ∈ T, π.natDegree ∧ ∑ π ∈ T, π.natDegree ≤ L_lo + B := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ hge
      simp only [Finset.sum_empty] at hge
      exact ⟨∅, Finset.Subset.refl _, hge, by simp⟩
    | @insert a S ha ih =>
      intro hsm hge
      by_cases hS : L_lo ≤ ∑ π ∈ S, π.natDegree
      · obtain ⟨T, hTS, h1, h2⟩ := ih (fun π hπ => hsm π (Finset.mem_insert_of_mem hπ)) hS
        exact ⟨T, hTS.trans (Finset.subset_insert a S), h1, h2⟩
      · refine ⟨insert a S, Finset.Subset.refl _, hge, ?_⟩
        rw [Finset.sum_insert ha]
        have haB : a.natDegree ≤ B := hsm a (Finset.mem_insert_self a S)
        omega
  obtain ⟨T, hTsub, hTlo, hThi⟩ := hsubset (AsymmetricRough.factorSet K₁) hsmooth hdeg_ge
  have hTprop : ∀ π ∈ T, Irreducible π ∧ π.Monic ∧ π ∣ K₁ := fun π hπ =>
    (AsymmetricRough.mem_factorSet hK₁).mp (hTsub hπ)
  let L : F[X] := ∏ π ∈ T, π
  have hLm : L.Monic := monic_prod_of_monic T id fun π hπ => (hTprop π hπ).2.1
  have hLdeg : L.natDegree = ∑ π ∈ T, π.natDegree :=
    natDegree_prod_of_monic T id fun π hπ => (hTprop π hπ).2.1
  have hLsq_dvd : Squarefree L ∧ L ∣ K₁ := by
    have haux : ∀ U : Finset F[X], (∀ π ∈ U, Irreducible π ∧ π.Monic ∧ π ∣ K₁) →
        Squarefree (∏ π ∈ U, π) ∧ (∏ π ∈ U, π) ∣ K₁ := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; exact ⟨squarefree_one, one_dvd K₁⟩
      | @insert a U ha ih =>
        intro hU
        have haP := hU a (Finset.mem_insert_self a U)
        obtain ⟨hUsq, hUdvd⟩ := ih (fun π hπ => hU π (Finset.mem_insert_of_mem hπ))
        have hcop : IsCoprime a (∏ π ∈ U, π) := by
          refine IsCoprime.prod_right fun π hπ => ?_
          have hπP := hU π (Finset.mem_insert_of_mem hπ)
          have hprimeA : Prime a := irreducible_iff_prime.mp haP.1
          have hnot : ¬ a ∣ π := fun hd => by
            obtain ⟨u, hu⟩ := hd
            have huU : IsUnit u := (hπP.1.isUnit_or_isUnit hu).resolve_left haP.1.not_isUnit
            have hass : Associated a π := ⟨huU.unit, hu.symm⟩
            have heq : a = π := by
              rw [← haP.2.1.normalize_eq_self, ← hπP.2.1.normalize_eq_self]
              exact normalize_eq_normalize_iff.mpr hass.dvd_dvd
            exact ha (heq ▸ hπ)
          exact (hprimeA.coprime_iff_not_dvd).mpr hnot
        rw [Finset.prod_insert ha]
        exact ⟨squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr hcop,
          haP.1.squarefree, hUsq⟩, hcop.mul_dvd haP.2.2 hUdvd⟩
    exact haux T hTprop
  exact ⟨L, hLm, hLsq_dvd.1, hLsq_dvd.2, hLdeg ▸ hTlo, (hLdeg ▸ hThi).trans hgap⟩

/-! ### 3.4 Minimal 3-Step Atomic Bridge (`Prop33ThreeStepAtomicBridge`) → Field #9 Closure -/

/-- Row-level data for Proposition 3.3 Steps (i)–(iii) on a fixed good row `p = (E, J)`. -/
structure Prop33RowStepData (F : Type*) [Field F] [Fintype F]
    (n y : ℕ) (slope : Fˣ) (h : F[X]) (u₀ v₀ : ℕ) (p : F[X] × F[X]) where
  g : V F (n - u₀ - v₀) → ℝ
  g_j : V F (n - u₀ - v₀) → ℝ
  W₀ : V F (n - u₀ - v₀) → ℝ
  g_reg : V F (n - u₀ - v₀) → ℝ
  g_nonneg : ∀ x, 0 ≤ g x
  g_reg_nonneg : ∀ x, 0 ≤ g_reg x
  g_reg_le : ∀ x, g_reg x ≤ g x
  W₀_ge_ind : ∀ x,
    (if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
        rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
        Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
      (1 : ℝ) else 0) ≤ W₀ x

/-- **Minimal 3-Step Atomic Analytic Bridge for Proposition 3.3 (`Prop33ThreeStepAtomicBridge`)**:
Isolates ONLY the 3 remaining unformalized analytic primitives of `main.tex` Proposition 3.3
Steps (i), (ii), (iii), after all discrepancy machinery, `modelMeasure` Dickman–Buchstab decay,
`ZRawType` divisor expansion, non-squarefree/shared-prime tail, affine swap, Mertens upper bound,
near-diagonal elimination, Step (i) multiplicative Parseval & prevalence, Step (ii) zero-loss
`w_Q` unit-cutoff, and Step (iii) quantifier-safe deweighting & greedy collision accumulation have
been proved 100% unconditionally above:
1. **Step (i)**: Smooth Cartier prevalence & Hayes equidistribution yielding `GoodRows` (with
   exponentially few bad rows) and short-class lower bound `g_j ≥ c_μ κ²`.
2. **Step (ii)**: Weighted `𝔽_q`-rank projection & coarse deweighting bound on `𝔼 [1_R |g - g_j|]`.
3. **Step (iii)**: Bonferroni upper-sieve + `K₁`-regularity replacement AND non-colliding doubled
   row Pellet–Stepanov cancellation on `|𝔼 [μ(A) μ(C) · g_j⁻¹ · W₀ · g_reg]|`. -/
structure Prop33ThreeStepAtomicBridge (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  three_step_atomic :
    ∀ δ : ℚ, 0 < δ →
      ∃ (c_μ C_II C_III : ℝ), 0 < c_μ ∧ 0 ≤ C_II ∧ 0 ≤ C_III ∧
        ∀ κ > 0, ∃ (C_rem c_exp : ℝ), 0 ≤ C_rem ∧ 0 < c_exp ∧
          ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            ∀ u₀ v₀ : ℕ,
              u₀ ≤ v₀ →
              ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) →
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) →
              5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) →
              let y := roughCutoff κ n
              ∃ GoodRows : Finset (F[X] × F[X]),
                GoodRows ⊆ admissibleRowPairs F y h u₀ v₀ ∧
                -- Step (i) bad-row sparsity
                (((admissibleRowPairs F y h u₀ v₀ \ GoodRows).card : ℝ) /
                    (Fintype.card F : ℝ) ^ (u₀ + v₀) ≤
                  C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))) ∧
                ∀ p ∈ GoodRows, ∃ D : Prop33RowStepData F n y slope h u₀ v₀ p,
                  -- Step (i) short-class lower bound
                  (∀ x, c_μ * κ ^ 2 ≤ D.g_j x) ∧
                  -- Step (ii) coarse `w_Q`-weighted deweighting bound
                  (𝔼 x : V F (n - u₀ - v₀),
                    (if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                        rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                        Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                      (1 : ℝ) else 0) * |D.g x - D.g_j x| ≤
                    (c_μ * κ ^ 2) *
                      (C_II * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) +
                        C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10)))) ∧
                  -- Step (iii-a) Bonferroni upper-sieve + `K₁`-regularity replacement
                  ((𝔼 x : V F (n - u₀ - v₀),
                    (D.W₀ x -
                      if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                          rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                          Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                        (1 : ℝ) else 0) * D.g x) +
                   (𝔼 x : V F (n - u₀ - v₀), D.W₀ x * (D.g x - D.g_reg x)) ≤
                    (c_μ * κ ^ 2) *
                      (C_III * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) +
                        C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10)))) ∧
                  -- Step (iii-b) Doubled non-colliding Pellet–Stepanov cancellation
                  |𝔼 x : V F (n - u₀ - v₀),
                    ((moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                      (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)) *
                    (D.g_j x)⁻¹ * D.W₀ x * D.g_reg x| ≤
                      C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))

/-- **Assembly Theorem**: `Prop33ThreeStepAtomicBridge F` implies `Prop33PolynomialSingleRowBridge F`
by applying `stepIII_quantifier_safe_deweight_le` on every `p ∈ GoodRows` and bounding exceptional
rows trivially by `1`. -/
theorem Prop33ThreeStepAtomicBridge.toPolynomialSingleRowBridge
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Prop33ThreeStepAtomicBridge F) :
    Prop33PolynomialSingleRowBridge F := by
  refine ⟨fun δ hδ => ?_⟩
  obtain ⟨c_μ, C_II, C_III, hc_μ, hC_II, hC_III, hRest⟩ := H.three_step_atomic δ hδ
  refine ⟨C_II + C_III, add_nonneg hC_II hC_III, fun κ hκ => ?_⟩
  obtain ⟨C_rem, c_exp, hC_rem, hc_exp, hEv⟩ := hRest κ hκ
  refine ⟨4 * C_rem, c_exp, by positivity, hc_exp, ?_⟩
  filter_upwards [hEv] with n hEv_n slope h hh u₀ v₀ huv hgap hsum h5
  set y := roughCutoff κ n
  obtain ⟨GoodRows, hGsub, hBadDens, hGoodSpec⟩ := hEv_n slope h hh u₀ v₀ huv hgap hsum h5
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let Rrem : ℝ := C_rem * q ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))
  have hRrem0 : 0 ≤ Rrem := by dsimp only [Rrem]; positivity
  have hμ0 : 0 < c_μ * κ ^ 2 := by positivity
  -- Bound every good row via `stepIII_quantifier_safe_deweight_le`.
  have hgood_row : ∀ p ∈ GoodRows,
      |𝔼 x : V F (n - u₀ - v₀),
        if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
            rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
            Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
          (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
            (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
        else 0| ≤
      (C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 3 * Rrem := by
    intro p hp
    obtain ⟨D, hgj, hII, hIIIa, hIIIb⟩ := hGoodSpec p hp
    let s : V F (n - u₀ - v₀) → ℝ := fun x =>
      (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
        (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
    let indR : V F (n - u₀ - v₀) → ℝ := fun x =>
      if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
          rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
          Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
        (1 : ℝ) else 0
    have hs1 : ∀ x, |s x| ≤ 1 := fun x => by
      dsimp only [s]; rw [abs_mul]
      have h1 := abs_moebius_le_one (rowA F n slope h p.1 p.2 x)
      have h2 := abs_moebius_le_one (rowC F n slope h p.1 p.2 x)
      nlinarith [abs_nonneg (moebius F (rowA F n slope h p.1 p.2 x) : ℝ),
        abs_nonneg (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)]
    have hind0 : ∀ x, 0 ≤ indR x := fun x => by dsimp only [indR]; split_ifs <;> norm_num
    have hEq :
        (𝔼 x : V F (n - u₀ - v₀),
          if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
              rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
              Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
            (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
              (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
          else 0) = 𝔼 x : V F (n - u₀ - v₀), s x * indR x := by
      refine Finset.expect_congr rfl fun x _ => by
        dsimp only [s, indR]; split_ifs <;> ring
    rw [hEq]
    have hdw := stepIII_quantifier_safe_deweight_le s indR D.W₀ D.g D.g_j D.g_reg hμ0
      hs1 hind0 D.W₀_ge_ind D.g_nonneg hgj D.g_reg_nonneg D.g_reg_le
    have herr_sum :
        (𝔼 x : V F (n - u₀ - v₀), indR x * |D.g x - D.g_j x|) +
        (𝔼 x : V F (n - u₀ - v₀), (D.W₀ x - indR x) * D.g x) +
        (𝔼 x : V F (n - u₀ - v₀), D.W₀ x * (D.g x - D.g_reg x)) ≤
        (c_μ * κ ^ 2) * ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 2 * Rrem) := by
      have h1 : (𝔼 x : V F (n - u₀ - v₀), indR x * |D.g x - D.g_j x|) ≤
          (c_μ * κ ^ 2) * (C_II * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + Rrem) := hII
      have h2 : (𝔼 x : V F (n - u₀ - v₀), (D.W₀ x - indR x) * D.g x) +
          (𝔼 x : V F (n - u₀ - v₀), D.W₀ x * (D.g x - D.g_reg x)) ≤
          (c_μ * κ ^ 2) * (C_III * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + Rrem) := hIIIa
      linarith
    have hscaled :
        (c_μ * κ ^ 2)⁻¹ *
          ((𝔼 x : V F (n - u₀ - v₀), indR x * |D.g x - D.g_j x|) +
           (𝔼 x : V F (n - u₀ - v₀), (D.W₀ x - indR x) * D.g x) +
           (𝔼 x : V F (n - u₀ - v₀), D.W₀ x * (D.g x - D.g_reg x))) ≤
        (C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 2 * Rrem := by
      have hm := mul_le_mul_of_nonneg_left herr_sum (inv_nonneg.mpr hμ0.le)
      rw [← mul_assoc, inv_mul_cancel₀ hμ0.ne', one_mul] at hm
      exact hm
    have hmain_b : |𝔼 x : V F (n - u₀ - v₀), s x * (D.g_j x)⁻¹ * D.W₀ x * D.g_reg x| ≤ Rrem := hIIIb
    linarith
  let rowVal : F[X] × F[X] → ℝ := fun p =>
    |𝔼 x : V F (n - u₀ - v₀),
      if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
          rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
          Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
        (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
          (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
      else 0|
  -- Bound every bad row trivially by `1`.
  have hbad_row : ∀ p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, rowVal p ≤ 1 := by
    intro p _
    dsimp only [rowVal]
    have habs_exp : ∀ f : V F (n - u₀ - v₀) → ℝ,
        |𝔼 x : V F (n - u₀ - v₀), f x| ≤ 𝔼 x : V F (n - u₀ - v₀), |f x| := fun f => by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
        abs_of_pos (show (0 : ℝ) < (Fintype.card (V F (n - u₀ - v₀)) : ℝ) by exact_mod_cast Fintype.card_pos)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    refine (habs_exp _).trans ?_
    refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans (by simp)
    split_ifs
    · rw [abs_mul]
      have h1 := abs_moebius_le_one (rowA F n slope h p.1 p.2 x)
      have h2 := abs_moebius_le_one (rowC F n slope h p.1 p.2 x)
      nlinarith [abs_nonneg (moebius F (rowA F n slope h p.1 p.2 x) : ℝ),
        abs_nonneg (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)]
    · simp
  -- Split `admissibleRowPairs = GoodRows ∪ (admissibleRowPairs \ GoodRows)`.
  have hsplit_rows :
      (∑ p ∈ admissibleRowPairs F y h u₀ v₀, rowVal p) =
      (∑ p ∈ GoodRows, rowVal p) +
      (∑ p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, rowVal p) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hGsub]
  have hGcard_le : (GoodRows.card : ℝ) ≤ ((admissibleRowPairs F y h u₀ v₀).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hGsub
  have hAcard_le : ((admissibleRowPairs F y h u₀ v₀).card : ℝ) ≤ q ^ (u₀ + v₀) := by
    have h1 : (admissibleRowPairs F y h u₀ v₀).card ≤ Fintype.card (M F u₀) * Fintype.card (M F v₀) := by
      have hsub1 : roughAtDeg F u₀ y ⊆ Finset.univ.image (fun x : M F u₀ => x.1) := by
        intro E hE
        exact Finset.mem_image.mpr ⟨⟨E, (mem_roughAtDeg.mp hE).1⟩, Finset.mem_univ _, rfl⟩
      have hsub2 : roughAtDeg F v₀ y ⊆ Finset.univ.image (fun x : M F v₀ => x.1) := by
        intro J hJ
        exact Finset.mem_image.mpr ⟨⟨J, (mem_roughAtDeg.mp hJ).1⟩, Finset.mem_univ _, rfl⟩
      have hc1 : (roughAtDeg F u₀ y).card ≤ Fintype.card (M F u₀) :=
        (Finset.card_le_card hsub1).trans (Finset.card_image_le.trans (by simp))
      have hc2 : (roughAtDeg F v₀ y).card ≤ Fintype.card (M F v₀) :=
        (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans (by simp))
      have hpr : (admissibleRowPairs F y h u₀ v₀).card ≤ (roughAtDeg F u₀ y).card * (roughAtDeg F v₀ y).card := by
        unfold admissibleRowPairs
        exact (Finset.card_filter_le _ _).trans (Finset.card_product _ _).le
      exact hpr.trans (Nat.mul_le_mul hc1 hc2)
    have hM1 : Fintype.card (M F u₀) = (Fintype.card F) ^ u₀ := card_M F u₀
    have hM2 : Fintype.card (M F v₀) = (Fintype.card F) ^ v₀ := card_M F v₀
    rw [hM1, hM2, ← pow_add] at h1
    dsimp only [q]
    exact_mod_cast h1
  have hV0 : 0 ≤ modelAvoid h (smallPrimes (F := F) y) :=
    Finset.prod_nonneg fun π _ => localSurvival_nonneg π h
  change (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ admissibleRowPairs F y h u₀ v₀, rowVal p) ≤ _
  rw [hsplit_rows, mul_add]
  have hpart1 :
      (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ GoodRows, rowVal p) ≤
        (C_II + C_III) * κ ^ 5 *
          (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀)) *
          modelAvoid h (smallPrimes (F := F) y) + 3 * Rrem := by
    calc
      (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ GoodRows, rowVal p)
          ≤ (q ^ (u₀ + v₀))⁻¹ * (∑ _p ∈ GoodRows,
              ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 3 * Rrem)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgood_row) (by positivity)
      _ = ((GoodRows.card : ℝ) / q ^ (u₀ + v₀)) *
            ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 3 * Rrem) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀)) *
            ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) +
          (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀)) * (3 * Rrem) := by
            rw [mul_add]
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hGcard_le (pow_nonneg hqpos.le _)) (by positivity)
            · exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hGcard_le (pow_nonneg hqpos.le _)) (by positivity)
      _ ≤ (C_II + C_III) * κ ^ 5 *
            (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀)) *
            modelAvoid h (smallPrimes (F := F) y) + 1 * (3 * Rrem) := by
            refine add_le_add (le_of_eq (by ring)) ?_
            exact mul_le_mul_of_nonneg_right
              ((div_le_one (pow_pos hqpos _)).mpr hAcard_le) (by positivity)
      _ = _ := by ring
  have hpart2 :
      (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, rowVal p) ≤ Rrem := by
    calc
      (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, rowVal p)
          ≤ (q ^ (u₀ + v₀))⁻¹ * (∑ _p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, (1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbad_row) (by positivity)
      _ = ((admissibleRowPairs F y h u₀ v₀ \ GoodRows).card : ℝ) / q ^ (u₀ + v₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
      _ ≤ Rrem := hBadDens
  calc
    (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ GoodRows, rowVal p) +
        (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, rowVal p)
        ≤ ((C_II + C_III) * κ ^ 5 *
            (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀)) *
            modelAvoid h (smallPrimes (F := F) y) + 3 * Rrem) + Rrem := add_le_add hpart1 hpart2
    _ = (C_II + C_III) * κ ^ 5 *
          (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀)) *
          modelAvoid h (smallPrimes (F := F) y) +
        4 * C_rem * q ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10)) := by
          dsimp only [Rrem]; ring

/-- **Master End-to-End Field #9 Reduction from `Prop33ThreeStepAtomicBridge F`**:
Matches the EXACT signature of `ConcreteChar3TwoEngineCore.concrete_prop33_single_row` over
EVERY finite field `F` of characteristic 3! -/
theorem concrete_prop33_single_row_of_three_step_bridge
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Prop33ThreeStepAtomicBridge F) :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)) :=
  concrete_prop33_single_row_of_polynomial_bridge H.toPolynomialSingleRowBridge

end StepIII

end Prop33ThreeStepEngines

end

/-! ## Section 4: Axiom Audit (`#print axioms`) -/

#print axioms modelMeasure_ZRawType_eq_cauchy_product
#print axioms factorial_mul_smoothPartMass_le_one
#print axioms modelMeasure_ZRawType_vanishes
#print axioms modelMeasure_ZRawType_prod_vanishes
#print axioms ZRawType_eq_divisor_sum
#print axioms card_roughAtDeg_le_div_succ
#print axioms mertens_oneSide_upper_bound
#print axioms modelAvoid_smallPrimes_le
#print axioms rowParamEquiv
#print axioms singleRowSum_upper_sieve_le
#print axioms near_diagonal_singleRow_vanishes
#print axioms abs_empiricalPairMeasure_ZRaw_le
#print axioms concrete_prop33_single_row_of_polynomial_bridge
#print axioms stepI_additive_convolution_variance_le
#print axioms stepI_multiplicative_parseval
#print axioms stepI_target_residue_injective
#print axioms stepI_good_row_prevalence
#print axioms stepII_expect_cubicDivWeight_dvd_prime_eq
#print axioms stepII_expect_cubicDivWeight_not_coprime_le
#print axioms stepIII_quantifier_safe_deweight_le
#print axioms stepIII_exists_collision_divisor_in_band
#print axioms Prop33ThreeStepAtomicBridge.toPolynomialSingleRowBridge
#print axioms concrete_prop33_single_row_of_three_step_bridge

end OddTwin.Char3Prop33Closure
