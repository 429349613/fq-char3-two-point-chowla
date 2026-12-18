module

public import OddTwin.Core.MinimalPrimeStrip
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Tactic

/-!
# Finite lower bound on the monic-prime normalizer

Use the exact Frobenius divisor identity and the degree bound on proper
divisors. No prime-polynomial asymptotic or distribution in progressions
is used.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.MinimalPrimeStrip (card_monic_primes_mul_degree_le)

namespace OddTwin.PolynomialPrimeLower

@[expose] public section

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local instance : DecidableEq F := Classical.decEq _

noncomputable def frobeniusPolynomial (n : ℕ) : F[X] :=
  X ^ (Fintype.card F ^ n) - X

theorem frobeniusPolynomial_monic {n : ℕ} (hn : 0 < n) :
    (frobeniusPolynomial (F := F) n).Monic := by
  apply monic_X_pow_sub
  rw [degree_X]
  exact_mod_cast (Nat.one_lt_pow hn.ne' (Fintype.one_lt_card (α := F)))

theorem frobeniusPolynomial_squarefree {n : ℕ} (hn : 0 < n) :
    Squarefree (frobeniusPolynomial (F := F) n) := by
  apply Polynomial.Separable.squarefree
  have hpow : ((Fintype.card F ^ n : ℕ) : F) = 0 := by
    rw [Nat.cast_pow, FiniteField.cast_card_eq_zero F, zero_pow hn.ne']
  rw [Polynomial.separable_def, frobeniusPolynomial, derivative_sub, derivative_X_pow,
    derivative_X, hpow, C_0, zero_mul, zero_sub]
  exact isCoprime_one_right.neg_right

/-- Exact divisor identity q^n=Σ_{d∣n} d π_q(d). -/
theorem prime_divisor_degree_count {n : ℕ} (hn : 0 < n) :
    Fintype.card F ^ n = ∑ d ∈ n.divisors, d * Nat.card (P F d) := by
  classical
  let f := frobeniusPolynomial (F := F) n
  let S := (normalizedFactors f).toFinset
  have hfm : f.Monic := frobeniusPolynomial_monic hn
  have hSQ := frobeniusPolynomial_squarefree (F := F) hn
  have hfp : ∀ P ∈ S, Irreducible P ∧ P.Monic ∧ P ∣ f := fun P hp =>
    (Polynomial.mem_normalizedFactors_iff hfm.ne_zero).mp (Multiset.mem_toFinset.mp hp)
  have hnd := (squarefree_iff_nodup_normalizedFactors hfm.ne_zero).mp hSQ
  have hprod : (∏ P ∈ S, P) = f := by
    rw [show (∏ P ∈ S, P) = S.val.prod by simp [Finset.prod_val]]
    dsimp only [S]
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd, prod_normalizedFactors_eq hfm.ne_zero,
      hfm.normalize_eq_self]
  have hdeg : f.natDegree = Fintype.card F ^ n :=
    natDegree_X_pow_sub_X (Nat.one_lt_pow hn.ne' Fintype.one_lt_card)
  have hmap (A : F[X]) (ha : A ∈ S) : A.natDegree ∈ n.divisors := by
    have h := hfp A ha
    apply Nat.mem_divisors.mpr
    exact ⟨(h.1.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).mpr
      (by simpa only [f, frobeniusPolynomial, Nat.card_eq_fintype_card] using h.2.2), hn.ne'⟩
  have hCard (d : ℕ) (hd : d ∈ n.divisors) :
      (S.filter (fun A => A.natDegree = d)).card = Nat.card (P F d) := by
    let E : ↥(S.filter (fun A => A.natDegree = d)) ≃ P F d := {
      toFun := fun A => ⟨A.1, ⟨(hfp A.1 (mem_filter.mp A.2).1).2.1, (mem_filter.mp A.2).2⟩,
        (hfp A.1 (mem_filter.mp A.2).1).1⟩
      invFun := fun A => ⟨A.1, by
        have hdv : A.1 ∣ f := by
          have hdn : A.1.natDegree ∣ n := by rw [A.2.1.2]; exact Nat.dvd_of_mem_divisors hd
          simpa only [f, frobeniusPolynomial, Nat.card_eq_fintype_card] using
            (A.2.2.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).mp hdn
        exact mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hfm.ne_zero).mpr
          ⟨A.2.2, A.2.1.1, hdv⟩), A.2.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    simpa only [Nat.card_eq_fintype_card (α := ↥(S.filter (fun A => A.natDegree = d))),
      Fintype.card_coe] using Nat.card_congr E
  calc
    _ = (∏ A ∈ S, A).natDegree := by rw [hprod, hdeg]
    _ = ∑ A ∈ S, A.natDegree := natDegree_prod_of_monic _ _ fun A ha => (hfp A ha).2.1
    _ = ∑ d ∈ n.divisors, ∑ A ∈ S.filter (fun A => A.natDegree = d), A.natDegree :=
      (sum_fiberwise_of_maps_to hmap (fun A : F[X] => A.natDegree)).symm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have he : ∑ A ∈ S.filter (fun A => A.natDegree = d), A.natDegree =
          ∑ _A ∈ S.filter (fun A => A.natDegree = d), d :=
        sum_congr rfl fun A hA => (mem_filter.mp hA).2
      rw [he, sum_const, nsmul_eq_mul, Nat.cast_id, hCard d hd, mul_comm]

private theorem twice_geom_Icc_le (q m : ℕ) (hq : 3 ≤ q) :
    2 * ∑ d ∈ Icc 1 m, q ^ d ≤ q ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (show m + 1 ∉ Icc 1 m by simp)]
    calc
      _ ≤ 3 * q ^ (m+1) := by omega
      _ ≤ q ^ (m+1+1) := by
        rw [pow_succ, mul_comm 3]
        exact Nat.mul_le_mul_left _ hq

/-- For q≥3 and positive degree, q^n/(2n) is a lower bound for π_q(n). -/
theorem monicPrime_card_mul_two_degree_lower {n : ℕ} (hn : 0 < n)
    (hq : 3 ≤ Fintype.card F) :
    Fintype.card F ^ n ≤ 2 * (n * Nat.card (P F n)) := by
  classical
  let q := Fintype.card F
  let S := n.divisors.erase n
  have hsubset : S ⊆ Icc 1 (n / 2) := by
    intro d hd
    obtain ⟨hneq, hdd⟩ := mem_erase.mp hd
    have hdv := Nat.dvd_of_mem_divisors hdd
    have hpos := Nat.pos_of_mem_divisors hdd
    obtain ⟨k,hk⟩ := hdv
    have hk₂ : 2 ≤ k := by
      by_contra h
      have hk₀ : k ≠ 0 := by
        intro he
        rw [he, mul_zero] at hk
        exact hn.ne' hk
      have hk₁ : k = 1 := by omega
      rw [hk₁, mul_one] at hk
      exact hneq hk.symm
    have hk' : d * 2 ≤ n := (Nat.mul_le_mul_left d hk₂).trans_eq hk.symm
    exact mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hk'⟩
  have he := prime_divisor_degree_count (F := F) hn
  have hnD : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩
  rw [← sum_erase_add n.divisors (fun d => d * Nat.card (P F d)) hnD] at he
  have hBudget :
      (∑ d ∈ S, d * Nat.card (P F d)) ≤ ∑ d ∈ Icc 1 (n / 2), q ^ d := by
    calc
      _ ≤ ∑ d ∈ S, q ^ d := by
        apply sum_le_sum
        intro d hd
        rw [mul_comm]
        exact card_monic_primes_mul_degree_le d (Nat.pos_of_mem_divisors (mem_of_mem_erase hd))
      _ ≤ _ := sum_le_sum_of_subset hsubset
  have hGeom := (twice_geom_Icc_le q (n / 2) hq).trans
    (Nat.pow_le_pow_right (show 0 < q by exact Fintype.card_pos) (show n / 2 + 1 ≤ n by omega))
  change q ^ n = (∑ d ∈ S, d * Nat.card (P F d)) + n * Nat.card (P F n) at he
  change q ^ n ≤ _
  omega

end

end
end OddTwin.PolynomialPrimeLower
