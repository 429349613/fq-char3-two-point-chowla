import ChenPosV2.SmallMarksV2
import ChenPosV2.MidV2P3Total
import ChenPosV2.MidV2P5Total
import ChenPosV2.MidV2P7Total
import ChenPosV2.MidV2AllOddTotal
import ChenPosV2.AppStripV2P3
import ChenPosV2.AppStripV2P5
import ChenPosV2.AppStripV2P7
import ChenPosV2.AppStripV2AllOdd
import ChenPosV2.RampV2Integral
import ChenPosV2.L3810Lemma

/-!
# Master Positivity Closure — ChenPosV2 (`M = 1000`, `L6674`, `h₀ = 0.496`, `b₀ = 0.2495`) (Author: nap)
Upgrades `ChenPos` (`22/125 = 0.176`) by `4.0x–5.2x` in pure Lean 4.36.0:
- `p = 3`: `>= 9201/10000` (`1756` retained, `7959` L6674-deleted)
- `p = 5`: `>= 8284/10000` (`4058` retained, `14265` L6674-deleted)
- `p = 7`: `>= 7906/10000` (`5231` retained, `16010` L6674-deleted)
- `all odd p >= 3`: `>= 7023/10000` (`8800` retained, `16097` L6674-deleted)
Plus `master_v2_of_budgets` keeping Part II analytic error budgets explicit (`[T]` vs `[T*]`).
-/

namespace ChenPosV2

private lemma closure_of_bounds (pChar : Option ℕ) (p : RampParams) (nSub : ℕ) (cNum : ℕ) (target midUb stripUb : ℚ)
    (_hc_eq : p.c = (cNum : ℚ) / 1000) (hc0 : 0 ≤ p.c) (hc1 : p.c ≤ 492 / 1000)
    (hM : midSumQ pChar cNum < midUb) (hS : stripBoundReal p nSub < (stripUb : ℝ))
    (htgt : target ≤ 1 - 2 * (1 / 1000000 + midUb + stripUb)) :
    (target : ℝ) ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p.c + (midSumQ pChar cNum : ℝ) + stripBoundReal p nSub) := by
  have hL := low_ub_real_lt hc0 hc1
  have hMr : (midSumQ pChar cNum : ℝ) < (midUb : ℝ) := Rat.cast_lt.mpr hM
  have htr : (target : ℝ) ≤ 1 - 2 * (1 / 1000000 + (midUb : ℝ) + (stripUb : ℝ)) := by
    have := Rat.cast_le (K := ℝ).mpr htgt; push_cast at this; exact this
  linarith

/-- Certified `p = 3` positivity core: `≥ 9201/10000` (`> 0.92`). -/
theorem master_v2_p3 :
    (9201 : ℝ) / 10000 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p3Params.c + (midSumQ (some 3) 492 : ℝ) + stripBoundReal p3Params 20) := by
  have h := closure_of_bounds (some 3) p3Params 20 492 (9201 / 10000)
    (28661 / 1000000) (11245 / 1000000)
    (by norm_num [p3Params]) (by norm_num [p3Params]) (by norm_num [p3Params])
    midSumQ_P3_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using stripBoundReal_P3_lt) (by norm_num)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified `p = 5` positivity core: `≥ 8284/10000` (`> 0.82`). -/
theorem master_v2_p5 :
    (8284 : ℝ) / 10000 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p5Params.c + (midSumQ (some 5) 482 : ℝ) + stripBoundReal p5Params 20) := by
  have h := closure_of_bounds (some 5) p5Params 20 482 (8284 / 10000)
    (59094 / 1000000) (26670 / 1000000)
    (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params]) (by norm_num [p5Params, p3Params])
    midSumQ_P5_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using stripBoundReal_P5_lt) (by norm_num)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified `p = 7` positivity core: `≥ 7906/10000` (`> 0.79`). -/
theorem master_v2_p7 :
    (7906 : ℝ) / 10000 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p7Params.c + (midSumQ (some 7) 476 : ℝ) + stripBoundReal p7Params 20) := by
  have h := closure_of_bounds (some 7) p7Params 20 476 (7906 / 10000)
    (70740 / 1000000) (33946 / 1000000)
    (by norm_num [p7Params, p3Params]) (by norm_num [p7Params, p3Params]) (by norm_num [p7Params, p3Params])
    midSumQ_P7_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using stripBoundReal_P7_lt) (by norm_num)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified uniform all-odd `p ≥ 3` positivity core: `≥ 7023/10000` (`> 0.70`). -/
theorem master_v2_all_odd :
    (7023 : ℝ) / 10000 ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal allOddParams.c + (midSumQ none 460 : ℝ) + stripBoundReal allOddParams 20) := by
  have h := closure_of_bounds none allOddParams 20 460 (7023 / 10000)
    (102784 / 1000000) (46038 / 1000000)
    (by norm_num [allOddParams]) (by norm_num [allOddParams]) (by norm_num [allOddParams])
    midSumQ_AllOdd_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using stripBoundReal_AllOdd_lt) (by norm_num)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Explicit conditional wrapper separating `[T]` Lean certificates from `[T*]` Part II analytic error budgets. -/
theorem master_v2_of_budgets {pChar : Option ℕ} {p : RampParams} {nSub cNum : ℕ} {target : ℝ}
    {lowErr midErr stripErr : ℝ}
    (hCore : target ≤ 1 - 2 * (2 * (D4ub : ℝ) * WubReal p.c + (midSumQ pChar cNum : ℝ) + stripBoundReal p nSub))
    (hL : lowErr ≤ 2 * (D4ub : ℝ) * WubReal p.c)
    (hM : midErr ≤ (midSumQ pChar cNum : ℝ))
    (hS : stripErr ≤ stripBoundReal p nSub) :
    target ≤ 1 - 2 * (lowErr + midErr + stripErr) := by
  linarith

/-- Exact gain over `ChenPos` v1 baseline (`22/125 = 0.176`). -/
theorem master_v2_gains_over_v1 :
    (5 : ℚ) * (22 / 125) < 9201 / 10000 ∧
    (47 / 10 : ℚ) * (22 / 125) < 8284 / 10000 ∧
    (449 / 100 : ℚ) * (22 / 125) < 7906 / 10000 ∧
    (398 / 100 : ℚ) * (22 / 125) < 7023 / 10000 := by
  norm_num

end ChenPosV2
