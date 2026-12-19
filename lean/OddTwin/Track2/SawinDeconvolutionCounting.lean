module

public import OddTwin.Track2.SawinDivisorChart
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

@[expose] public section

open Polynomial UniqueFactorizationMonoid OddTwin.SawinDivisorChart
open scoped BigOperators Classical

namespace OddTwin.SawinDeconvolutionCounting

variable {F : Type*} [Field F]

theorem card_exponent_box (f T : F[X]) :
    (sieveExponentBox f T).card = ∏ i ∈ supportSelected f T, (exp f i + 1) := by
  calc
    _ = ∏ i : PrimeIndex f, if i ∈ supportSelected f T then exp f i + 1 else 1 := by
      unfold sieveExponentBox
      rw [Fintype.card_piFinset]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ supportSelected f T <;> simp [hi]
    _ = ∏ i ∈ (Finset.univ : Finset (PrimeIndex f)).filter (fun i => i ∈ supportSelected f T),
        (exp f i + 1) := (Finset.prod_filter _ _).symm
    _ = _ := by rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem card_selected_monic_divisors {f : F[X]} (hf : f.Monic) (T : F[X]) :
    Nat.card (RestrictedMonicDivisors f T) = ∏ i ∈ supportSelected f T, (exp f i + 1) := by
  rw [← Nat.card_congr (monicDivisorChart hf T), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_exponent_box f T

theorem multiset_length_le_degree {f : F[X]} (hf : f.Monic) :
    (normalizedFactors f).card ≤ f.natDegree := by
  have hp : ∀ p ∈ normalizedFactors f, 1 ≤ (p : F[X]).natDegree := by
    intro p hp
    obtain ⟨hirr, hm, -⟩ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hp
    by_contra h
    have heq := Polynomial.eq_one_of_monic_natDegree_zero hm (by omega)
    exact hirr.not_isUnit (by simpa only [heq] using (isUnit_one : IsUnit (1 : F[X])))
  rw [← sum_natDegree_normalizedFactors]
  generalize normalizedFactors f = s at hp ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    simpa only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.add_comm] using
      Nat.add_le_add (hp p (Multiset.mem_cons_self _ _))
        (ih (fun a ha => hp a (Multiset.mem_cons_of_mem ha)))

theorem sum_selected_multiplicities_le_degree {f : F[X]} (hf : f.Monic) (T : F[X]) :
    (∑ i ∈ supportSelected f T, exp f i) ≤ f.natDegree := by
  have htotal : (∑ i : PrimeIndex f, exp f i) = (normalizedFactors f).card := by
    unfold exp
    rw [Finset.sum_coe_sort (normalizedFactors f).toFinset
      (fun p : F[X] => (normalizedFactors f).count p)]
    exact Multiset.toFinset_sum_count_eq (normalizedFactors f)
  calc
    _ ≤ ∑ i : PrimeIndex f, exp f i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := htotal
    _ ≤ _ := multiset_length_le_degree hf

/-- Sharp enough for the subexponential K count: if the number of selected
prime slots is o(n) and deg f = O(n), optimize fixed delta, then take n to infinity. -/
theorem log_exponent_box_card_le {f : F[X]} (hf : f.Monic) (T : F[X])
    {δ : ℝ} (hδ : 0 < δ) :
    Real.log (sieveExponentBox f T).card ≤ δ * f.natDegree +
      (δ - 1 - Real.log δ) * (supportSelected f T).card := by
  rw [card_exponent_box, Nat.cast_prod, Real.log_prod (fun i _ =>
    by exact_mod_cast Nat.succ_ne_zero (exp f i))]
  have hpoint (i : PrimeIndex f) :
      Real.log ((↑(exp f i + 1) : ℝ)) ≤ δ * (exp f i : ℝ) + (δ - 1 - Real.log δ) := by
    have hp : (0 : ℝ) < ((exp f i + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hδ hp)
    rw [Real.log_mul hδ.ne' hp.ne', Nat.cast_add, Nat.cast_one] at hlog
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  calc
    _ ≤ ∑ i ∈ supportSelected f T, (δ * (exp f i : ℝ) + (δ - 1 - Real.log δ)) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = δ * (∑ i ∈ supportSelected f T, (exp f i : ℝ)) +
      (δ - 1 - Real.log δ) * (supportSelected f T).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp [nsmul_eq_mul, mul_comm]
        ring
    _ ≤ _ := by
      have hcast : (∑ i ∈ supportSelected f T, (exp f i : ℝ)) ≤ f.natDegree := by
        exact_mod_cast sum_selected_multiplicities_le_degree hf T
      exact add_le_add (mul_le_mul_of_nonneg_left hcast hδ.le) le_rfl

#print axioms card_exponent_box
#print axioms card_selected_monic_divisors
#print axioms sum_selected_multiplicities_le_degree
#print axioms log_exponent_box_card_le

end OddTwin.SawinDeconvolutionCounting
