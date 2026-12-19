module

public import OddTwin.Track2.SawinLongMark
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Polynomial
open OddTwin.SawinPackedMarkInput OddTwin.SawinLongMark
open scoped BigOperators Classical

namespace OddTwin.SawinCoprimeMainFactor

variable (F : Type*) [Field F] [Fintype F]

noncomputable def unitMonicCount (d : ℕ) (g : F[X]) : ℝ :=
  ∑ J : OddTwin.M F d, if IsCoprime (J : F[X]) g then (1 : ℝ) else 0

noncomputable def coprimeMoebiusSum (k : ℕ) (g : F[X]) : ℝ :=
  ∑ C : OddTwin.M F k, if IsCoprime (C : F[X]) g then (OddTwin.moebius F C : ℝ) else 0

/-- The coprime main term in Sawin's progression estimate factors into the
ordinary marked divisor count and a one-variable coprime Möbius sum. -/
theorem sumCoprime_factor (n d : ℕ) (hd : d ≤ n) (g : F[X]) :
    sumCoprime F n d g = unitMonicCount F d g * coprimeMoebiusSum F (n - d) g := by
  classical
  let w (Y : F[X]) : ℝ := if IsCoprime Y g then 1 else 0
  have h := gamma_expand_pairs F n d hd w
  unfold sumCoprime
  simp only [w, ite_mul, one_mul, zero_mul] at h
  rw [h]
  unfold coprimeMoebiusSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  rw [unitMonicCount, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J _
  rw [IsCoprime.mul_left_iff]
  by_cases hJ : IsCoprime (J : F[X]) g <;> by_cases hC : IsCoprime (C : F[X]) g <;>
    simp [hJ, hC]

theorem unitMonicCount_bounds (d : ℕ) (g : F[X]) :
    0 ≤ unitMonicCount F d g ∧ unitMonicCount F d g ≤ (Fintype.card F : ℝ) ^ d := by
  unfold unitMonicCount
  refine ⟨Finset.sum_nonneg (fun J _ => by split_ifs <;> norm_num), ?_⟩
  calc
    _ ≤ ∑ _J : OddTwin.M F d, (1 : ℝ) :=
      Finset.sum_le_sum fun J _ => by split_ifs <;> norm_num
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, OddTwin.card_M]
      simp [nsmul_eq_mul]

/-- Explicit analytic main-term budget when the two one-variable quantities
have subexponential losses. This leaves each to its own independently checked
arithmetic lemma, rather than assuming the whole relative-error reduction. -/
theorem normalized_coprime_main_bound
    (n m d : ℕ) (hd : d ≤ n) (g : F[X]) {B C ε σ : ℝ}
    (hB : 0 ≤ B)
    (hμ : |coprimeMoebiusSum F (n - d) g| ≤ B * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)))
    (hφ : (totient F m g : ℝ)⁻¹ ≤ C * (Fintype.card F : ℝ) ^ (-(m : ℝ) + σ * (n : ℝ))) :
    |sumCoprime F n d g / (totient F m g : ℝ)| ≤
      (B * C) * (Fintype.card F : ℝ) ^ ((d : ℝ) - m + (ε + σ) * (n : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [sumCoprime_factor F n d hd g, abs_div, abs_mul,
    abs_of_nonneg (unitMonicCount_bounds F d g).1,
    abs_of_nonneg (Nat.cast_nonneg (totient F m g) : 0 ≤ (totient F m g : ℝ)), div_eq_mul_inv]
  calc
    _ ≤ (q ^ d * (B * q ^ (ε * (n : ℝ)))) *
        (C * q ^ (-(m : ℝ) + σ * (n : ℝ))) := by
      have h₀ : 0 ≤ (totient F m g : ℝ)⁻¹ := by positivity
      have h₁ : 0 ≤ q ^ d * (B * q ^ (ε * (n : ℝ))) :=
        mul_nonneg (pow_nonneg hq.le _) (mul_nonneg hB (Real.rpow_nonneg hq.le _))
      apply mul_le_mul _ hφ h₀ h₁
      exact mul_le_mul (unitMonicCount_bounds F d g).2 hμ (abs_nonneg _)
        (pow_nonneg hq.le _)
    _ = _ := by
      have he : (d : ℝ) - m + (ε + σ) * (n : ℝ) =
          ((d : ℝ) + ε * (n : ℝ)) + (-(m : ℝ) + σ * (n : ℝ)) := by ring
      have hpow :
          q ^ ((d : ℝ) - m + (ε + σ) * (n : ℝ)) =
            q ^ d * q ^ (ε * (n : ℝ)) * q ^ (-(m : ℝ) + σ * (n : ℝ)) := by
        rw [he, Real.rpow_add hq ((d : ℝ) + ε * (n : ℝ)) (-(m : ℝ) + σ * (n : ℝ)),
          Real.rpow_add hq (d : ℝ) (ε * (n : ℝ)), Real.rpow_natCast]
      rw [hpow]
      ring

#print axioms sumCoprime_factor
#print axioms unitMonicCount_bounds
#print axioms normalized_coprime_main_bound

end OddTwin.SawinCoprimeMainFactor
