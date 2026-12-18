module

public import OddTwin.Core.MarkedWronskianSharedBudget

import Mathlib.Tactic

/-!
# Degree-budget obstruction to completing a regular Wronskian in two groups

Every genuinely short period can cover only its own degree of distinct
prime support. This records exactly when a small number of period
groups cannot possibly cover a regular long Wronskian.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.MarkedWronskianSharedBudget (total_distinct_prime_degree_le_of_dvd largeSimplePrimes
  repeatedHalfDegree smallDistinctDegree normalized_simple_large_degree_budget)
open OddTwin.TwoCopyDerivativeExceptional (numFrobSlots lt_numFrobSlots_iff_mul_lt)

namespace OddTwin.MarkedPeriodCapacity

@[expose] public section

noncomputable section

variable {F : Type*} [Field F]

open scoped Classical in
theorem distinct_prime_degree_le_cover {ι : Type*} (I : Finset ι) (M : ι → F[X])
    (S : Finset F[X]) (hM : ∀ i ∈ I, M i ≠ 0)
    (hm : ∀ P ∈ S, P.Monic) (hi : ∀ P ∈ S, Irreducible P)
    (hc : ∀ P ∈ S, ∃ i ∈ I, P ∣ M i) :
    ∑ P ∈ S, P.natDegree ≤ ∑ i ∈ I, (M i).natDegree := by
  classical
  calc
    _ ≤ ∑ P ∈ S, ∑ i ∈ I, if P ∣ M i then P.natDegree else 0 := by
      apply sum_le_sum
      intro P hP
      obtain ⟨i,hiI,hd⟩ := hc P hP
      have hb := single_le_sum (f := fun j => if P∣M j then P.natDegree else 0)
        (fun _ _ => Nat.zero_le _) hiI
      rwa [ite_eq_left hd] at hb
    _ = ∑ i ∈ I, ∑ P ∈ S.filter (fun P => P ∣ M i), P.natDegree := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hiI
      exact total_distinct_prime_degree_le_of_dvd (hM i hiI)
        (fun P hp => hm P (mem_filter.mp hp).1) (fun P hp => hi P (mem_filter.mp hp).1)
        (fun P hp => (mem_filter.mp hp).2)

open scoped Classical in
theorem distinct_prime_degree_le_short_periods_add_active {ι : Type*}
    (I : Finset ι) (M : ι → F[X]) (S : Finset F[X]) (P : F[X]) (g : ℕ)
    (hM : ∀ i ∈ I, ¬ P ∣ M i)
    (hg : ∀ i ∈ I, (M i).natDegree+P.natDegree ≤ g)
    (hm : ∀ Q ∈ S, Q.Monic) (hi : ∀ Q ∈ S, Irreducible Q)
    (hc : ∀ Q ∈ S, Q ≠ P → ∃ i ∈ I, Q ∣ M i) :
    ∑ Q ∈ S, Q.natDegree ≤ I.card*(g-P.natDegree)+P.natDegree := by
  classical
  have hD : ∑ Q ∈ S.erase P, Q.natDegree ≤ ∑ i ∈ I, (M i).natDegree :=
    distinct_prime_degree_le_cover I M (S.erase P)
      (fun i hiI hzero => hM i hiI (hzero ▸ dvd_zero _))
      (fun Q hQ => hm Q (mem_erase.mp hQ).2)
      (fun Q hQ => hi Q (mem_erase.mp hQ).2)
      (fun Q hQ => hc Q (mem_erase.mp hQ).2 (mem_erase.mp hQ).1)
  have hI : ∑ i ∈ I, (M i).natDegree ≤ I.card*(g-P.natDegree) := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum fun i hiI => (show (M i).natDegree ≤ g-P.natDegree by have := hg i hiI; omega))
  have hS : ∑ Q ∈ S, Q.natDegree ≤ (∑ Q ∈ S.erase P, Q.natDegree)+P.natDegree := by
    by_cases hp : P ∈ S
    · rw [sum_erase_add _ _ hp]
    · rw [erase_eq_of_notMem hp]
      exact Nat.le_add_right _ _
  exact hS.trans (Nat.add_le_add_right (hD.trans hI) _)

open scoped Classical in
theorem regular_wronskian_requires_period_capacity {ι : Type*}
    (I : Finset ι) (M : ι → F[X]) (L P : F[X]) (g T : ℕ) (hL : L ≠ 0)
    (hM : ∀ i ∈ I, ¬ P ∣ M i)
    (hg : ∀ i ∈ I, (M i).natDegree+P.natDegree ≤ g)
    (hc : ∀ Q ∈ largeSimplePrimes L T, Q ≠ P → ∃ i ∈ I, Q ∣ M i) :
    L.natDegree ≤ I.card*(g-P.natDegree)+P.natDegree+
      3*repeatedHalfDegree L+smallDistinctDegree L T := by
  classical
  have hs (Q : F[X]) (hQ : Q ∈ largeSimplePrimes L T) : Q.Monic ∧ Irreducible Q := by
    have hq := (mem_normalizedFactors_iff' hL).mp
      (Multiset.mem_toFinset.mp (mem_filter.mp hQ).1)
    exact ⟨(normalize_eq_self_iff_monic hq.1.ne_zero).mp hq.2.1,hq.1⟩
  have hcap := distinct_prime_degree_le_short_periods_add_active I M (largeSimplePrimes L T) P g
    hM hg (fun Q hQ => (hs Q hQ).1) (fun Q hQ => (hs Q hQ).2) hc
  have hD : L.natDegree ≤ (∑ Q ∈ largeSimplePrimes L T, Q.natDegree)+
      3*repeatedHalfDegree L+smallDistinctDegree L T :=
    normalized_simple_large_degree_budget L T
  omega

theorem source_frobenius_length_le_three {p m : ℕ} (hp : 3 ≤ p) :
    3*numFrobSlots p m ≤ m+2 := by
  by_cases hz : numFrobSlots p m = 0
  · rw [hz,mul_zero]
    exact Nat.zero_le _
  · have hg : numFrobSlots p m-1 < numFrobSlots p m := by omega
    have h := (lt_numFrobSlots_iff_mul_lt (p := p) (by omega)).mp hg
    have h3 := Nat.mul_le_mul_left (numFrobSlots p m-1) hp
    omega

open scoped Classical in
/-- In the near-full-degree, low-defect range, the elementary two-period
bound cannot apply: more groups or a different completion are needed.
This conclusion is independent of the smoothness of the factors. -/
theorem no_two_period_cover_in_long_regular_row
    (L P M₁ M₂ : F[X]) {p m T : ℕ} (hp : 3 ≤ p) (hL : L ≠ 0)
    (hM₁ : ¬ P ∣ M₁) (hM₂ : ¬ P ∣ M₂)
    (hg₁ : M₁.natDegree+P.natDegree ≤ numFrobSlots p m)
    (hg₂ : M₂.natDegree+P.natDegree ≤ numFrobSlots p m)
    (hLong : 2*m+4+3*(3*repeatedHalfDegree L+smallDistinctDegree L T) < 3*L.natDegree) :
    ¬ ∀ Q ∈ largeSimplePrimes L T, Q ≠ P → Q ∣ M₁ ∨ Q ∣ M₂ := by
  classical
  intro h
  let M : Fin 2 → F[X] := ![M₁,M₂]
  have hM (i : Fin 2) (_ : i ∈ (univ : Finset (Fin 2))) : ¬ P ∣ M i := by
    fin_cases i
    · exact hM₁
    · exact hM₂
  have hg (i : Fin 2) (_ : i ∈ (univ : Finset (Fin 2))) :
      (M i).natDegree+P.natDegree ≤ numFrobSlots p m := by
    fin_cases i
    · exact hg₁
    · exact hg₂
  have hc (Q : F[X]) (hQ : Q ∈ largeSimplePrimes L T) (hne : Q ≠ P) :
      ∃ i ∈ (univ : Finset (Fin 2)), Q ∣ M i := by
    rcases h Q hQ hne with h | h
    · exact ⟨0,mem_univ _,h⟩
    · exact ⟨1,mem_univ _,h⟩
  have hb := regular_wronskian_requires_period_capacity univ M L P (numFrobSlots p m) T
    hL hM hg hc
  have hlen := source_frobenius_length_le_three (m := m) hp
  rw [card_univ,Fintype.card_fin] at hb
  omega

end
end
end OddTwin.MarkedPeriodCapacity
