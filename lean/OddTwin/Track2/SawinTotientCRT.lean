module

public import OddTwin.Track2.SawinUnitDensityBudget
public import OddTwin.Core.PrimeJetProgressionLower

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open OddTwin.DiagonalPrimeSieveMass OddTwin.OrthogonalPrimeSieve OddTwin.PrimeJetProgressionLower
open OddTwin.SawinPackedMarkInput OddTwin.SawinUnitDensityBudget OddTwin.SawinDivisorChart
open scoped BigOperators Classical

namespace OddTwin.SawinTotientCRT

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private noncomputable def primeLabelsEquiv {g : F[X]} (hg : g.Monic) :
    PrimeIndex g ≃ labelledFactors g hg.ne_zero where
  toFun p := by
    have hp := (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp
      (Multiset.mem_toFinset.mp p.2)
    let P : OddTwin.MonicPrime F := ⟨p.1, hp.2.1, hp.1⟩
    exact ⟨P, (mem_labelledFactors hg.ne_zero P).mpr (Multiset.mem_toFinset.mp p.2)⟩
  invFun P := ⟨P.1.1, Multiset.mem_toFinset.mpr
    ((mem_labelledFactors hg.ne_zero P.1).mp P.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Reuse the repository's exact CRT expectation, converting its labelled
prime product and relative-primality convention to the new totient interface. -/
theorem actual_totient_euler {g : F[X]} (hg : g.Monic) :
    (totient F g.natDegree g : ℝ) =
      (Fintype.card F : ℝ) ^ g.natDegree * unitEulerDensity g := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqpow : q ^ g.natDegree ≠ 0 := pow_ne_zero _ hq.ne'
  have h := expect_coprime_remainder (F := F) hg
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, OddTwin.card_V, Nat.cast_pow] at h
  have hc : ((Finset.univ.filter
      (fun x : OddTwin.V F g.natDegree => IsCoprime g (x : F[X]))).card : ℝ) =
      (totient F g.natDegree g : ℝ) := by
    unfold totient
    have hset : (Finset.univ.filter (fun x : OddTwin.V F g.natDegree =>
        IsCoprime g (x : F[X]))) = (Finset.univ.filter
          (fun x : OddTwin.V F g.natDegree => IsCoprime (x : F[X]) g)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isCoprime_comm
    rw [hset]
  rw [hc] at h
  have hp : (∏ P ∈ labelledFactors g hg.ne_zero, (1 - reciprocalPrimeWeight P)) =
      unitEulerDensity g := by
    unfold unitEulerDensity
    rw [← Finset.prod_coe_sort (labelledFactors g hg.ne_zero)
      (fun P : OddTwin.MonicPrime F => 1 - reciprocalPrimeWeight P)]
    symm
    refine Fintype.prod_equiv (primeLabelsEquiv hg) _ _ fun i => ?_
    change 1 - q ^ (-(i.1.natDegree : ℝ)) = 1 - 1 / q ^ i.1.natDegree
    rw [Real.rpow_neg hq.le, Real.rpow_natCast, one_div]
  rw [hp] at h
  have he := (div_eq_iff hqpow).mp h
  simpa only [mul_comm] using he

theorem inv_totient_subexp (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (g : F[X]), g.Monic → g.natDegree ≤ n →
      (totient F g.natDegree g : ℝ)⁻¹ ≤
        B * (Fintype.card F : ℝ) ^ (-(g.natDegree : ℝ) + ε * (n : ℝ)) :=
  inv_totient_subexp_of_CRT (fun _ hg => actual_totient_euler hg) ε hε

#print axioms actual_totient_euler
#print axioms inv_totient_subexp

end OddTwin.SawinTotientCRT
