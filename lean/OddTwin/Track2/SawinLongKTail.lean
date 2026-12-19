module

public import OddTwin.Track2.SawinDeconvolutionBudget

@[expose] public section

open Polynomial OddTwin.SawinDivisorChart OddTwin.SawinDeconvolutionBudget
open scoped BigOperators Classical

namespace OddTwin.SawinLongKTail

variable {F : Type*} [Field F] [Fintype F]

/-- The geometric degree cost of long deconvolution factors beats their actual
subexponential cardinality. This is the normalized arithmetic factor used for
the high-K tail; the outer shifted divisor parametrization is separate. -/
theorem long_divisor_tail_exponential (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (f T : F[X]) (hf : f.Monic), T ≠ 0 →
      f.natDegree ≤ n → T.natDegree ≤ n →
      letI := restrictedMonicDivisorsFintype hf T
      (∑ K ∈ (Finset.univ.filter (fun K : RestrictedMonicDivisors f T =>
          η * (n : ℝ) ≤ (K.1.natDegree : ℝ))),
          (Fintype.card F : ℝ) ^ (-(K.1.natDegree : ℝ))) ≤
        B * (Fintype.card F : ℝ) ^ (-(η / 2) * (n : ℝ)) := by
  obtain ⟨B, hB, hcard⟩ := monic_divisors_subexponential (F := F) (η / 2) (by positivity)
  refine ⟨B, hB, ?_⟩
  intro n f T hf hT hfn hTn
  let _ := restrictedMonicDivisorsFintype hf T
  let q : ℝ := Fintype.card F
  let s := Finset.univ.filter (fun K : RestrictedMonicDivisors f T =>
          η * (n : ℝ) ≤ (K.1.natDegree : ℝ))
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  have hs : (s.card : ℝ) ≤ B * q ^ ((η / 2) * (n : ℝ)) := by
    have hle : (s.card : ℝ) ≤ Nat.card (RestrictedMonicDivisors f T) := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast Finset.card_le_univ s
    exact hle.trans (hcard n f T hf hT hfn hTn)
  change (∑ K ∈ s, q ^ (-(K.1.natDegree : ℝ))) ≤ _
  calc
    _ ≤ ∑ _K ∈ s, q ^ (-η * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro K hK
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      have h := (Finset.mem_filter.mp hK).2
      linarith
    _ = (s.card : ℝ) * q ^ (-η * (n : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (B * q ^ ((η / 2) * (n : ℝ))) * q ^ (-η * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hq0.le _)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hq0]
      congr 2
      ring

#print axioms long_divisor_tail_exponential

end OddTwin.SawinLongKTail
