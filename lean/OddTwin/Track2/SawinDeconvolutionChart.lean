module

public import OddTwin.Track2.SawinDeconvolutionLocal
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators Classical
open OddTwin.SawinDeconvolutionLocal

namespace OddTwin.SawinDeconvolutionChart

/-- Changing from the removed factor exponent to the quotient exponent is a
bijection on the whole interval, not a truncation. -/
theorem sum_mu_quotientExponent (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), muOnPower (e - j)) = if e = 0 then 1 else 0 := by
  rw [← sum_muOnPower]
  refine Finset.sum_bij (fun j _ => e - j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  · intro j hj k hk he
    have h1 := Finset.mem_range.mp hj
    have h2 := Finset.mem_range.mp hk
    omega
  · intro k hk
    have h := Finset.mem_range.mp hk
    exact ⟨e - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

/-- All allowed removed-factor exponent vectors, including repeated powers.
The chart sum with the quotient Möbius weight is exactly the primewise
coprimality cutoff in the Section 5 deconvolution. -/
theorem exact_moebius_deconvolution_chart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (removed : Finset ι) (e : ι → ℕ) :
    (∑ k ∈ Fintype.piFinset
      (fun i => if i ∈ removed then Finset.range (e i + 1) else {0}),
      ∏ i, muOnPower (e i - k i)) =
      if ∀ i, i ∈ removed → e i = 0 then ∏ i, muOnPower (e i) else 0 := by
  classical
  rw [← Finset.prod_univ_sum
    (fun i : ι => if i ∈ removed then Finset.range (e i + 1) else {0})
    (fun i (j : ℕ) => muOnPower (e i - j))]
  trans (∏ i, if i ∈ removed then ∑ j ∈ Finset.range (e i + 1), muOnPower j
    else muOnPower (e i))
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ removed
    · simp only [hi, ite_true, sum_mu_quotientExponent, sum_muOnPower]
    · simp [hi]
  · simpa only [Finset.mem_univ, true_implies] using
      remove_selected_prime_powers (Finset.univ : Finset ι) removed e

#print axioms exact_moebius_deconvolution_chart

end OddTwin.SawinDeconvolutionChart
