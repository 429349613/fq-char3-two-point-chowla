module

public import OddTwin.Track2.SawinPowerMoebius
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open scoped BigOperators Classical
open UniqueFactorizationMonoid
open OddTwin.SawinPowerMoebius

namespace OddTwin.SawinDeconvolutionFactors

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [UniqueFactorizationMonoid R] [DecidableEq ι] in
/-- Divisor and quotient exponents reconstruct the original factored value. -/
theorem product_exponents_split (p : ι → R) (e k : ι → ℕ) (h : ∀ i, k i ≤ e i) :
    (∏ i, p i ^ k i) * (∏ i, p i ^ (e i - k i)) = ∏ i, p i ^ e i := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add, Nat.add_sub_of_le (h i)]

/-- The prime-exponent coprimality cutoff exactly says that no selected prime
divides the original product. -/
theorem product_selected_relPrime_iff (removed : Finset ι) (p : ι → R) (e : ι → ℕ)
    (hp : ∀ i, Irreducible (p i)) (hr : ∀ i j, i ≠ j → IsRelPrime (p i) (p j)) :
    IsRelPrime (∏ i, p i ^ e i) (∏ i ∈ removed, p i) ↔
      ∀ i ∈ removed, e i = 0 := by
  constructor
  · intro h i hi
    by_contra he
    have hp₁ : p i ∣ ∏ j, p j ^ e j :=
      (dvd_pow_self _ he).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hp₂ : p i ∣ ∏ j ∈ removed, p j := Finset.dvd_prod_of_mem _ hi
    exact (hp i).not_isUnit (h hp₁ hp₂)
  · intro h
    apply IsRelPrime.prod_left
    intro i _
    apply IsRelPrime.prod_right
    intro j hj
    by_cases hij : i = j
    · subst j
      rw [h i hj, pow_zero]
      exact isRelPrime_one_left
    · exact (hr i j hij).pow_left

/-- Deconvolution with the genuine Möbius function and an actual coprimality
predicate, after representing the polynomial divisors by their exponent vectors. -/
theorem genuine_chart_coprime_cutoff (removed : Finset ι) (p : ι → R) (e : ι → ℕ)
    (hp : ∀ i, Irreducible (p i)) (hr : ∀ i j, i ≠ j → IsRelPrime (p i) (p j)) :
    (∑ k ∈ Fintype.piFinset
      (fun i => if i ∈ removed then Finset.range (e i + 1) else {0}),
      moebius (∏ i, p i ^ (e i - k i))) =
      if IsRelPrime (∏ i, p i ^ e i) (∏ i ∈ removed, p i) then
        moebius (∏ i, p i ^ e i) else 0 := by
  rw [product_selected_relPrime_iff removed p e hp hr]
  by_cases he : ∀ i ∈ removed, e i = 0
  · simpa only [ite_eq_left he] using genuine_chart_deconvolution removed e p hp hr
  · simpa only [ite_eq_right he] using genuine_chart_deconvolution removed e p hp hr

#print axioms product_exponents_split
#print axioms product_selected_relPrime_iff
#print axioms genuine_chart_coprime_cutoff

end OddTwin.SawinDeconvolutionFactors
