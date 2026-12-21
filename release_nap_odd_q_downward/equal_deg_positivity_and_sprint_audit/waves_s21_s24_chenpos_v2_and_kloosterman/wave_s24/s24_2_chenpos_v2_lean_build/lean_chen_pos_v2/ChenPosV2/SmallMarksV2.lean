import ChenPosV2.LogAux
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Chen §19.2 Small Marks Rational & Real Bounds — V2 (Author: nap)
Upgrades `b₀ = 2495/10000` (`5 * b₀ > 1 ⇒ D₅ = ∅`) and parametrizes `c ∈ [0, 492/1000]`.
Proves `D₄ < 2/10^8`, `2 · D₄ · W(c) < 1/10^6` (with true `Real.exp 1`), and safety inequalities.
-/

namespace ChenPosV2

open ChenPos

/-- V2 §19.2 parameters. -/
def b0Cut : ℚ := 2495 / 10000
def lSm : ℚ := 24 / 1000
def HSm : ℚ := 80 / 1000
def omegaCap : ℚ := 568 / 1000
def eHi : ℚ := 2718282 / 1000000

/-- §19.2 `D₄` upper bound expression. -/
def D4ub : ℚ := (1 - 4 * b0Cut) ^ 3 / (6 * 24 * b0Cut ^ 4)

/-- §19.2 `W(c)` rational upper bound expression (using `eHi > exp 1`). -/
def WubQ (c : ℚ) : ℚ := (c + lSm) * omegaCap ^ 2 * eHi ^ 2 / (HSm - lSm)

/-- §19.2 `W(c)` real upper bound expression (using true `Real.exp 1`). -/
noncomputable def WubReal (c : ℚ) : ℝ :=
  ((c + lSm) : ℝ) * (omegaCap : ℝ) ^ 2 * (Real.exp 1) ^ 2 / ((HSm - lSm) : ℝ)

theorem D4ub_2495_lt : D4ub < 2 / 100000000 := by
  norm_num [D4ub, b0Cut]

theorem WubQ_le_max {c : ℚ} (hc1 : c ≤ 492 / 1000) : WubQ c ≤ WubQ (492 / 1000) := by
  unfold WubQ
  have h1 : c + lSm ≤ 492 / 1000 + lSm := by linarith
  have h2 : 0 ≤ omegaCap ^ 2 * eHi ^ 2 := by norm_num [omegaCap, eHi]
  have h3 : 0 < HSm - lSm := by norm_num [HSm, lSm]
  exact div_le_div_of_nonneg_right (by nlinarith) h3.le

theorem WubQ_492_lt : WubQ (492 / 1000) < 22 / 1 := by
  norm_num [WubQ, lSm, HSm, omegaCap, eHi]

theorem low_ub_q_lt {c : ℚ} (hc1 : c ≤ 492 / 1000) : 2 * D4ub * WubQ c < 1 / 1000000 := by
  have hW : WubQ c ≤ WubQ (492 / 1000) := WubQ_le_max hc1
  have hD : 0 ≤ 2 * D4ub := by norm_num [D4ub, b0Cut]
  have hmax : 2 * D4ub * WubQ (492 / 1000) < 1 / 1000000 := by
    norm_num [D4ub, WubQ, b0Cut, lSm, HSm, omegaCap, eHi]
  nlinarith

theorem WubReal_le_WubQ {c : ℚ} (hc0 : 0 ≤ c) : WubReal c ≤ (WubQ c : ℝ) := by
  unfold WubReal WubQ
  have he_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have he_lt : Real.exp 1 < (eHi : ℝ) := by
    have : (eHi : ℝ) = (2718282 : ℝ) / 1000000 := by norm_num [eHi]
    linarith [exp_one_lt]
  have hsq : (Real.exp 1) ^ 2 ≤ (eHi : ℝ) ^ 2 := by nlinarith
  have hcoef : (0 : ℝ) ≤ ((c + lSm) : ℝ) * (omegaCap : ℝ) ^ 2 := by
    have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
    have hl' : (0 : ℝ) ≤ (lSm : ℝ) := by norm_num [lSm]
    have ho' : (0 : ℝ) ≤ (omegaCap : ℝ) ^ 2 := by norm_num [omegaCap]
    exact mul_nonneg (by linarith) ho'
  have hden : (0 : ℝ) < ((HSm - lSm) : ℝ) := by norm_num [HSm, lSm]
  push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hcoef) hden.le

theorem low_ub_real_lt {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 492 / 1000) :
    2 * (D4ub : ℝ) * WubReal c < (1 : ℝ) / 1000000 := by
  have hd : (0 : ℝ) ≤ 2 * (D4ub : ℝ) := by norm_num [D4ub, b0Cut]
  have h1 := mul_le_mul_of_nonneg_left (WubReal_le_WubQ hc0) hd
  have h2 : ((2 * D4ub * WubQ c : ℚ) : ℝ) < ((1 / 1000000 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr (low_ub_q_lt hc1)
  push_cast at h2; linarith

/-- All V2 §19.2 deletion safety inequalities (including `b₀ > 1/5`, `5 * b₀ > 1` so `D₅ = ∅`). -/
theorem small_marks_safety :
    (1 / 5 : ℚ) < b0Cut ∧
    b0Cut < 1 / 4 ∧
    1 < 5 * b0Cut ∧
    b0Cut + 2 * (24 / 100) < 1 ∧
    (1 / 4 : ℚ) < (1 + lSm) / 4 ∧
    (1 / 4 : ℚ) + 2 * (24 / 100) < 1 ∧
    2 * HSm + lSm = 184 / 1000 := by
  norm_num [b0Cut, lSm, HSm]

end ChenPosV2
