module

public import OddTwin.Track2.SawinGlobalKTally

@[expose] public section

open Polynomial OddTwin.SawinDivisorChart OddTwin.SawinGlobalKTally
open scoped BigOperators Classical

namespace OddTwin.SawinGlobalLongKTail

variable {F : Type*} [Field F] [Fintype F]

/-- The geometric degree cost of long deconvolution factors beats the global
subexponential count, without assuming that K divides any preselected f. This is the normalized arithmetic factor used for
the high-K tail; the outer shifted divisor parametrization is separate. -/
theorem global_long_K_tail_exponential (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (T : F[X]), T.Monic → T.natDegree ≤ n →
      (∑ K ∈ (Finset.univ.filter (fun K : GlobalK T n =>
          η * (n : ℝ) ≤ (K.1.natDegree : ℝ))),
          (Fintype.card F : ℝ) ^ (-(K.1.natDegree : ℝ))) ≤
        B * (Fintype.card F : ℝ) ^ (-(η / 2) * (n : ℝ)) := by
  obtain ⟨B, hB, hcard⟩ := global_K_card_le_subexponential (F := F) (η / 2) (by positivity)
  refine ⟨B, hB, ?_⟩
  intro n T hT hTn
  let q : ℝ := Fintype.card F
  let s := Finset.univ.filter (fun K : GlobalK T n =>
          η * (n : ℝ) ≤ (K.1.natDegree : ℝ))
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  have hs : (s.card : ℝ) ≤ B * q ^ ((η / 2) * (n : ℝ)) := by
    have hle : (s.card : ℝ) ≤ Fintype.card (GlobalK T n) := by
      exact_mod_cast Finset.card_le_univ s
    exact hle.trans (hcard n T hT hTn)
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

#print axioms global_long_K_tail_exponential

end OddTwin.SawinGlobalLongKTail
