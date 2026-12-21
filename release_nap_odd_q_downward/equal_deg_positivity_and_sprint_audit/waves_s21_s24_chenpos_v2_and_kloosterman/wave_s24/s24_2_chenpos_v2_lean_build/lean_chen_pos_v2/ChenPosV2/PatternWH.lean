import ChenPosV2.PatternCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Chen §19.1 Exact Identities & §19.3 `W_H` Square (Author: nap)
- `p_eq_one_sub_mu_mul`: `p = (1 - μ) · ∑'_{s ≤ 1/2} μ(S) (1/2 - s)`
- `mu_mul_T_eq_neg_T`: `μ · T = -T`
- `p_sub_Z_eq`: `p - Z = ∑'_{s ≤ 1/2} μ(S) (c - s) + (1 - 2c) · T`
- `WH_nonneg`, `WH_eq_one_of_min_ge`: §19.3 square `W_H(Y) ≥ 0` and `= 1` when `min ≥ H`.
-/

open scoped BigOperators
open Finset

namespace ChenPos

variable {ι : Type*} [DecidableEq ι]

/-- Exact Chen §19.1 identity: `p = (1 - μ) ∑'_{s ≤ 1/2} μ(S) (1/2 - s)`. -/
theorem p_eq_one_sub_mu_mul {X : Finset ι} {w : ι → ℚ}
    (hX : X.Nonempty) (hsum : mass w X = 1) :
    (1 - muFin X) * sPrime X w (fun s => 1 / 2 - s) = pInd X := by
  by_cases heven : Even X.card
  · have hmu : muFin X = 1 := heven.neg_one_pow
    have hne1 : X.card ≠ 1 := by rintro h; exact (by decide : ¬Even 1) (h ▸ heven)
    simp [hmu, pInd, hne1]
  · have hmu : muFin X = -1 := (Nat.not_even_iff_odd.mp heven).neg_one_pow
    have h2 : 2 * sPrime X w (fun s => 1 / 2 - s) =
        ∑ S ∈ X.powerset, muFin S * (1 / 2 - mass w S) := by
      have hc := sum_powerset_sdiff X
        (fun S => halfWeight (mass w S) * muFin S * (1 / 2 - mass w S))
      rw [two_mul]; unfold sPrime
      conv_lhs => arg 2; rw [← hc]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      have hsub := mem_powerset.mp hS
      rw [mass_sdiff hsub hsum, muFin_sdiff hsub, hmu]
      have hhw := halfWeight_add_compl (mass w S)
      linear_combination muFin S * (1 / 2 - mass w S) * hhw
    have hrhs : ∑ S ∈ X.powerset, muFin S * (1 / 2 - mass w S) = pInd X := by
      have hexp : ∑ S ∈ X.powerset, muFin S * (1 / 2 - mass w S) =
          (1 / 2 : ℚ) * (∑ S ∈ X.powerset, muFin S) - ∑ S ∈ X.powerset, muFin S * mass w S := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [hexp, sum_powerset_muFin hX, sum_powerset_muFin_mass hsum]
      unfold pInd; split_ifs <;> norm_num
    rw [hmu]; linarith

/-- Exact Chen §19.1 identity: `μ · T = -T`. -/
theorem mu_mul_T_eq_neg_T {X : Finset ι} {w : ι → ℚ}
    (hX : X.Nonempty) (hsum : mass w X = 1) :
    muFin X * Tval X w = -Tval X w := by
  by_cases heven : Even X.card
  · have hmu : muFin X = 1 := heven.neg_one_pow
    have h2T : 2 * Tval X w = 0 := by
      unfold Tval sPrime
      have hc := sum_powerset_sdiff X (fun S => halfWeight (mass w S) * muFin S * 1)
      rw [two_mul]; conv_lhs => arg 2; rw [← hc]
      rw [← sum_add_distrib]
      have : ∀ S ∈ X.powerset,
          halfWeight (mass w S) * muFin S * 1 +
            halfWeight (mass w (X \ S)) * muFin (X \ S) * 1 = muFin S := by
        intro S hS
        have hsub := mem_powerset.mp hS
        rw [mass_sdiff hsub hsum, muFin_sdiff hsub, hmu, one_mul]
        linear_combination muFin S * halfWeight_add_compl (mass w S)
      rw [sum_congr rfl this, sum_powerset_muFin hX]
    rw [hmu]; linarith
  · have hmu : muFin X = -1 := (Nat.not_even_iff_odd.mp heven).neg_one_pow
    rw [hmu]; ring

/-- Exact Chen §19.1 split: `p - Z = ∑'_{s ≤ 1/2} μ(S)(c - s) + (1 - 2c) · T`. -/
theorem p_sub_Z_eq {c : ℚ} {X : Finset ι} {w : ι → ℚ}
    (hX : X.Nonempty) (hsum : mass w X = 1) :
    pInd X - Zval c X w = sPrime X w (fun s => c - s) + (1 - 2 * c) * Tval X w := by
  have h1 := p_eq_one_sub_mu_mul hX hsum
  have h2 := mu_mul_T_eq_neg_T hX hsum
  have hlin : sPrime X w (fun s => 1 / 2 - s) =
      sPrime X w (fun s => c - s) + (1 / 2 - c) * Tval X w := by
    unfold sPrime Tval; dsimp only
    calc ∑ S ∈ X.powerset, halfWeight (mass w S) * muFin S * (1 / 2 - mass w S)
        = ∑ S ∈ X.powerset, (halfWeight (mass w S) * muFin S * (c - mass w S) +
            (1 / 2 - c) * (halfWeight (mass w S) * muFin S * 1)) :=
          sum_congr rfl fun _ _ => by ring
      _ = ∑ S ∈ X.powerset, halfWeight (mass w S) * muFin S * (c - mass w S) +
            ∑ S ∈ X.powerset, (1 / 2 - c) * (halfWeight (mass w S) * muFin S * 1) :=
          sum_add_distrib
      _ = _ := by rw [← Finset.mul_sum]; unfold sPrime; rfl
  rw [← h1, hlin]; unfold Zval
  linear_combination -(1 / 2 - c) * h2

/-- Chen §19.3 square `W_H(Y) = (∑_{T ⊆ Y} μ(T) max(0, 1 - m(T)/H))^2`. -/
def WHfun (H : ℚ) (Y : Finset ι) (w : ι → ℚ) : ℚ :=
  (∑ T ∈ Y.powerset, muFin T * max 0 (1 - mass w T / H)) ^ 2

omit [DecidableEq ι] in
theorem WH_nonneg (H : ℚ) (Y : Finset ι) (w : ι → ℚ) : 0 ≤ WHfun H Y w := sq_nonneg _

theorem WH_eq_one_of_min_ge {H : ℚ} {Y : Finset ι} {w : ι → ℚ}
    (hH : 0 < H) (hmin : ∀ i ∈ Y, H ≤ w i) : WHfun H Y w = 1 := by
  unfold WHfun
  have hsum : ∑ T ∈ Y.powerset, muFin T * max 0 (1 - mass w T / H) = 1 := by
    rw [sum_eq_single ∅]
    · simp [muFin, mass]
    · intro T hT hne
      obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
      have hsub := mem_powerset.mp hT
      have hge : H ≤ mass w T := by
        unfold mass
        have hrest : 0 ≤ ∑ i ∈ T.erase a, w i :=
          sum_nonneg fun i hi => le_trans hH.le (hmin i (hsub (mem_of_mem_erase hi)))
        linarith [add_sum_erase T w ha, hmin a (hsub ha)]
      have hle : 1 - mass w T / H ≤ 0 := by
        have : 1 ≤ mass w T / H := (le_div_iff₀ hH).mpr (by linarith)
        linarith
      rw [max_eq_left hle, mul_zero]
    · intro h; exact absurd (empty_mem_powerset Y) h
  rw [hsum]; norm_num

end ChenPos
