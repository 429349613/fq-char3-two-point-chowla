import ChenPos.SmallMarks
import ChenPos.MidTotal
import ChenPos.AppStripI3

/-!
# Master Positivity Closure: `22/125 > 1/6` (Author: nap)
Combines exact certified bounds from:
- `SmallMarks` (§19.2): `< 11/1000` (with real `exp 1`)
- `MidTotal` (§19.3): `257` retained rectangles, total `< 251/1000`
- `AppStripI3` (§19.4 & App A): `I₀* + I₁* + I₂* + I₃* < 18`, strip `< 15/100`
Yields `1 - 2 * (11/1000 + 251/1000 + 15/100) = 22/125 > 1/6`!
-/

namespace ChenPos

/-- Exact arithmetic identity `1 - 2 (11/1000 + 251/1000 + 15/100) = 22/125`. -/
theorem master_closure_eq :
    (1 : ℚ) - 2 * (11 / 1000 + 251 / 1000 + 15 / 100) = 22 / 125 := by
  norm_num

/-- Strict positivity margin above `1/6`: `22/125 = 0.176 > 1/6`. -/
theorem master_closure_gt_one_sixth : (1 / 6 : ℚ) < 22 / 125 := by
  norm_num

/-- Combined real closure: any `x` with `x ≥ 1 - 2 (low + mid + strip)` exceeds `22/125 > 1/6`. -/
theorem master_positivity_core :
    (22 : ℝ) / 125 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal + (midTotalQ : ℝ) + stripBoundReal) ∧
    (1 : ℝ) / 6 < 1 - 2 * (2 * (D4ub : ℝ) * WubReal + (midTotalQ : ℝ) + stripBoundReal) := by
  have h1 := low_ub_real_lt
  have h2 : (midTotalQ : ℝ) < (251 : ℝ) / 1000 := by
    have h := Rat.cast_lt (K := ℝ).mpr midTotalQ_lt; push_cast at h; exact h
  have h3 := stripBoundReal_lt
  have hge : (22 : ℝ) / 125 ≤
      1 - 2 * (2 * (D4ub : ℝ) * WubReal + (midTotalQ : ℝ) + stripBoundReal) := by linarith
  exact ⟨hge, by linarith⟩

/-- Parameterized conditional wrapper: assuming Part II analytical error budgets
`lowErr ≤ 2·D₄·W`, `midErr ≤ midTotalQ`, `stripErr ≤ stripBoundReal`,
`1 - 2(lowErr + midErr + stripErr) ≥ 22/125 > 1/6`. -/
theorem master_positivity_of_budgets {lowErr midErr stripErr : ℝ}
    (hL : lowErr ≤ 2 * (D4ub : ℝ) * WubReal)
    (hM : midErr ≤ (midTotalQ : ℝ))
    (hS : stripErr ≤ stripBoundReal) :
    (22 : ℝ) / 125 ≤ 1 - 2 * (lowErr + midErr + stripErr) ∧
    (1 : ℝ) / 6 < 1 - 2 * (lowErr + midErr + stripErr) := by
  have ⟨hge, hgt⟩ := master_positivity_core
  exact ⟨by linarith, by linarith⟩

end ChenPos
