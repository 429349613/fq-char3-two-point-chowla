import ChenPos.LogAux
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Chen §19.2 Small Marks Rational & Real Bounds (Author: nap)
Proves `D₄ < 24/100000`, `W < 2061/100` (with real `Real.exp 1`!),
`2 · D₄ · W < 11/1000`, and all deletion safety inequalities.
-/

namespace ChenPos

/-- §19.2 parameters. -/
def cCut : ℚ := 46 / 100
def b0Cut : ℚ := 238 / 1000
def lSm : ℚ := 24 / 1000
def HSm : ℚ := 80 / 1000
def omegaCap : ℚ := 568 / 1000
def eHi : ℚ := 2718282 / 1000000

/-- §19.2 `D₄` upper bound expression. -/
def D4ub : ℚ := (1 - 4 * b0Cut) ^ 3 / (6 * 24 * b0Cut ^ 4)

/-- §19.2 `W` rational upper bound expression (using `eHi > exp 1`). -/
def WubQ : ℚ := (cCut + lSm) * omegaCap ^ 2 * eHi ^ 2 / (HSm - lSm)

/-- §19.2 `W` real upper bound expression (using true `Real.exp 1`). -/
noncomputable def WubReal : ℝ :=
  ((cCut + lSm) : ℝ) * (omegaCap : ℝ) ^ 2 * (Real.exp 1) ^ 2 / ((HSm - lSm) : ℝ)

theorem D4ub_lt : D4ub < 24 / 100000 := by
  norm_num [D4ub, b0Cut]

theorem WubQ_lt : WubQ < 2061 / 100 := by
  norm_num [WubQ, cCut, lSm, HSm, omegaCap, eHi]

theorem low_ub_lt : 2 * D4ub * WubQ < 11 / 1000 := by
  norm_num [D4ub, WubQ, cCut, b0Cut, lSm, HSm, omegaCap, eHi]

theorem WubReal_le_WubQ : WubReal ≤ (WubQ : ℝ) := by
  unfold WubReal WubQ
  have he_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have he_lt : Real.exp 1 < (eHi : ℝ) := by
    have : (eHi : ℝ) = (2718282 : ℝ) / 1000000 := by norm_num [eHi]
    linarith [exp_one_lt]
  have hsq : (Real.exp 1) ^ 2 ≤ (eHi : ℝ) ^ 2 := by nlinarith
  have hcoef : (0 : ℝ) ≤ ((cCut + lSm) : ℝ) * (omegaCap : ℝ) ^ 2 := by
    norm_num [cCut, lSm, omegaCap]
  have hden : (0 : ℝ) < ((HSm - lSm) : ℝ) := by norm_num [HSm, lSm]
  push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hcoef) hden.le

theorem low_ub_real_lt : 2 * (D4ub : ℝ) * WubReal < (11 : ℝ) / 1000 := by
  have hd : (0 : ℝ) ≤ 2 * (D4ub : ℝ) := by norm_num [D4ub, b0Cut]
  have h1 := mul_le_mul_of_nonneg_left WubReal_le_WubQ hd
  have h2 : ((2 * D4ub * WubQ : ℚ) : ℝ) < ((11 / 1000 : ℚ) : ℝ) := Rat.cast_lt.mpr low_ub_lt
  push_cast at h2; linarith

/-- All §19.2 deletion safety inequalities (including `b₀ > 1/5`, `2H + l = 0.184`). -/
theorem small_marks_safety :
    (1 / 5 : ℚ) < b0Cut ∧
    b0Cut < 1 / 4 ∧
    b0Cut + 2 * (24 / 100) < 1 ∧
    (1 / 4 : ℚ) < (1 + lSm) / 4 ∧
    (1 / 4 : ℚ) + 2 * (24 / 100) < 1 ∧
    2 * HSm + lSm = 184 / 1000 := by
  norm_num [b0Cut, lSm, HSm]

end ChenPos
