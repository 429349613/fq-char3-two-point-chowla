module

public import OddTwin.Track2.SawinDeconvolutionChart
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius

@[expose] public section

open scoped BigOperators
open OddTwin.SawinDeconvolutionLocal
open UniqueFactorizationMonoid

namespace OddTwin.SawinPowerMoebius

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]

/-- Identification of the local exponent coefficient with genuine Möbius. -/
theorem genuine_muOnPower {p : R} (hp : Irreducible p) (e : ℕ) :
    moebius (p ^ e) = muOnPower e := by
  cases e with
  | zero => simp [muOnPower]
  | succ e =>
    cases e with
    | zero => simpa [muOnPower] using hp.moebius_eq
    | succ e =>
      apply moebius_of_not_squarefree
      intro hs
      have h := hs.eq_zero_or_one_of_pow_of_not_isUnit hp.not_isUnit
      omega

/-- The prime-exponent model evaluates the actual Möbius weight of a
factorization by pairwise relatively prime irreducibles. -/
theorem genuine_muOfProduct {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → R) (e : ι → ℕ)
    (hp : ∀ i ∈ s, Irreducible (p i))
    (hr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsRelPrime (p i) (p j)) :
    moebius (∏ i ∈ s, p i ^ e i) = ∏ i ∈ s, muOnPower (e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hc : IsRelPrime (p i ^ e i) (∏ j ∈ s, p j ^ e j) := by
      apply IsRelPrime.prod_right
      intro j hj
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact (hr i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hne).pow_left.pow_right
    rw [hc.moebius_mul, genuine_muOnPower (hp i (Finset.mem_insert_self _ _)), ih]
    · exact fun j hj => hp j (Finset.mem_insert_of_mem hj)
    · exact fun j hj k hk hne => hr j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne

/-- Exact deconvolution of actual Möbius on products in the prime-exponent
chart. Indexing the chart by all monic divisor polynomials remains a separate
factorization bookkeeping step. -/
theorem genuine_chart_deconvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (removed : Finset ι) (e : ι → ℕ) (p : ι → R)
    (hp : ∀ i, Irreducible (p i)) (hr : ∀ i j, i ≠ j → IsRelPrime (p i) (p j)) :
    (∑ k ∈ Fintype.piFinset
      (fun i => if i ∈ removed then Finset.range (e i + 1) else {0}),
      moebius (∏ i, p i ^ (e i - k i))) =
      if ∀ i, i ∈ removed → e i = 0 then moebius (∏ i, p i ^ e i) else 0 := by
  classical
  calc
    _ = ∑ k ∈ Fintype.piFinset
        (fun i => if i ∈ removed then Finset.range (e i + 1) else {0}),
        ∏ i, muOnPower (e i - k i) := by
      exact Finset.sum_congr rfl fun k _ =>
        genuine_muOfProduct Finset.univ p _ (fun i _ => hp i) (fun i _ j _ => hr i j)
    _ = _ := by
      rw [genuine_muOfProduct Finset.univ p e (fun i _ => hp i) (fun i _ j _ => hr i j)]
      exact OddTwin.SawinDeconvolutionChart.exact_moebius_deconvolution_chart removed e

#print axioms genuine_muOnPower
#print axioms genuine_muOfProduct
#print axioms genuine_chart_deconvolution

end OddTwin.SawinPowerMoebius
