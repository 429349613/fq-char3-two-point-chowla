module

public import OddTwin.Track2.SawinShiftedLongKTail

@[expose] public section

open Polynomial
open OddTwin.SawinGlobalKTally OddTwin.SawinShiftedLongKTail
open scoped BigOperators Classical

namespace OddTwin.SawinShellTally

variable {F : Type*} [Field F] [Fintype F]

/-- Both auxiliary moduli are actual monic polynomials, in a dependent
degree shell. The total-degree restriction is tested before any bound. -/
abbrev DegreePair (F : Type*) [Field F] (b : ℕ) := Fin (b+1) × Fin (b+1)

theorem short_moduli_pair_count (b : ℕ) :
    (∑ ij : DegreePair F b, if ij.1.val + ij.2.val ≤ b then
      (Fintype.card (OddTwin.M F ij.1.val) : ℝ) *
      (Fintype.card (OddTwin.M F ij.2.val) : ℝ) else 0) ≤
      ((b : ℝ) + 1)^2 * (Fintype.card F : ℝ)^b := by
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  calc
    _ ≤ ∑ _ij : DegreePair F b, q^b := by
      apply Finset.sum_le_sum
      intro ij _
      split_ifs with hij
      · rw [OddTwin.card_M, OddTwin.card_M, Nat.cast_pow, Nat.cast_pow, ← pow_add]
        exact pow_le_pow_right₀ hq hij
      · positivity
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_two, q]

/-- For each T the genuine D|T choices and global K choices cost only two
uniform subexponential factors. D′=T/D introduces no additional count. -/
theorem support_split_and_K_count (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (T : F[X]), T.Monic → T.natDegree ≤ n →
      (Nat.card (MonicDivisor T) : ℝ) * (Fintype.card (GlobalK T n) : ℝ) ≤
        B * (Fintype.card F : ℝ) ^ (2 * ε * (n : ℝ)) := by
  obtain ⟨A,hA,hdiv⟩ := monic_divisor_card_bound (F := F) ε hε
  obtain ⟨C,hC,hK⟩ := global_K_card_le_subexponential (F := F) ε hε
  refine ⟨A*C, mul_pos hA hC, ?_⟩
  intro n T hTm hTn
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ (A * q^(ε*(n:ℝ))) * (C * q^(ε*(n:ℝ))) :=
      mul_le_mul (hdiv n T hTm.ne_zero hTn) (hK n T hTm hTn) (by positivity) (by positivity)
    _ = _ := by
      rw [show 2*ε*(n:ℝ) = ε*(n:ℝ)+ε*(n:ℝ) by ring, Real.rpow_add hq]
      ring

#print axioms short_moduli_pair_count
#print axioms support_split_and_K_count

end OddTwin.SawinShellTally
