import ChenPosV2.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Constants & `ω₀` Bound (Author: nap)
- `exp_one_lt`: `Real.exp 1 < 2718282/1000000`
- `agm_const_lt`: `16 (1 - Real.log 2)^2 < 151/100`
- `log_scaled_bounds`: dyadic reduction `log(x) = m log 2 + log(x / 2^m)`
- `omega0_ind_step`: `1 + Real.log 2 < 3 * (568/1000)`
- `omega0_aux_lt`: `∀ u : ℝ, 2 ≤ u → (1 + Real.log (u - 1)) / u < 568 / 1000`
-/

open Real

namespace ChenPos

/-- Exact rational bound `exp(1) < 2718282/1000000`. -/
theorem exp_one_lt : Real.exp 1 < (2718282 : ℝ) / 1000000 := by
  linarith [Real.exp_one_lt_d9]

/-- Exact rational bound `16 (1 - log 2)^2 < 151/100` (Appendix A). -/
theorem agm_const_lt : 16 * (1 - Real.log 2) ^ 2 < (151 : ℝ) / 100 := by
  have h1 := ln2_lo_gt; have h2 := ln2_hi_lt
  push_cast at h1 h2; nlinarith

/-- Induction endpoint for `ω₀ < 0.568`: `1 + log 2 < 3 · 0.568`. -/
theorem omega0_ind_step : 1 + Real.log 2 < 3 * ((568 : ℝ) / 1000) := by
  have h := ln2_hi_lt; push_cast at h; linarith

/-- Dyadic range reduction for `Real.log x` with `x = 2^m · y`, `1 ≤ y ≤ 2`. -/
theorem log_scaled_bounds (N : ℕ) {m : ℤ} {x y : ℚ}
    (_hx : 0 < x) (hy1 : 1 ≤ y) (hy2 : y ≤ 2)
    (heq : (x : ℝ) = (2 : ℝ) ^ m * (y : ℝ)) :
    (m : ℝ) * Real.log 2 + (log12LoQ N y : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ (m : ℝ) * Real.log 2 + (log12HiQ N y : ℝ) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) < y)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hlog : Real.log (x : ℝ) = (m : ℝ) * Real.log 2 + Real.log (y : ℝ) := by
    rw [heq, Real.log_mul h2m_pos.ne' hy_pos.ne', Real.log_zpow]
  have hb := log_1_2_bounds N hy1 hy2
  rw [hlog]; exact ⟨by linarith, by linarith⟩

/-- Key rational upper bound `log(v) ≤ lo + hi` helper for `m = 0` or `m = 1`. -/
lemma log_rat_hi_of_div2 (N : ℕ) {x : ℚ} (h1 : 2 ≤ x) (h2 : x ≤ 4) :
    Real.log (x : ℝ) ≤ ((693148 : ℚ) / 1000000 + log12HiQ N (x / 2) : ℚ) := by
  have hb := (log_scaled_bounds N (m := 1) (x := x) (y := x / 2)
    (by linarith) (by linarith) (by linarith) (by push_cast; ring)).2
  have h2 := ln2_hi_lt; push_cast at h2 ⊢; linarith

lemma log_rat_lo_of_div2 (N : ℕ) {x : ℚ} (h1 : 2 ≤ x) (h2 : x ≤ 4) :
    (((693147 : ℚ) / 1000000 + log12LoQ N (x / 2) : ℚ) : ℝ) ≤ Real.log (x : ℝ) := by
  have hb := (log_scaled_bounds N (m := 1) (x := x) (y := x / 2)
    (by linarith) (by linarith) (by linarith) (by push_cast; ring)).1
  have h2 := ln2_lo_gt; push_cast at h2 ⊢; linarith

/-- Key inequality `(1000/568) · log(1000/568) < 1`, placing the peak of `(1+log(u-1))/u` past `1/.568 + 1`. -/
theorem omega0_vtest_lt_one :
    ((1000 : ℝ) / 568) * Real.log ((1000 : ℝ) / 568) < 1 := by
  have hb := (log_1_2_bounds 4 (v := 1000 / 568) (by norm_num) (by norm_num)).2
  have hq : (1000 / 568 : ℚ) * log12HiQ 4 (1000 / 568) < 1 := by
    norm_num [log12HiQ, log12LoQ, Finset.sum_range_succ]
  have hqr : ((1000 / 568 : ℚ) : ℝ) * (log12HiQ 4 (1000 / 568) : ℝ) < 1 := by exact_mod_cast hq
  push_cast at hb hqr; nlinarith

/-- Full real proof: for EVERY `u ≥ 2`, `(1 + log(u - 1)) / u < 568 / 1000`. -/
theorem omega0_aux_lt {u : ℝ} (hu : 2 ≤ u) :
    (1 + Real.log (u - 1)) / u < (568 : ℝ) / 1000 := by
  have hv1 : 1 ≤ u - 1 := by linarith
  have hv0 : 0 < u - 1 := by linarith
  have hu0 : 0 < u := by linarith
  let v₀ : ℝ := 1000 / 568
  have hlog_v0 : Real.log v₀ < 1 / v₀ := by
    have hv : v₀ * Real.log v₀ < 1 := omega0_vtest_lt_one
    exact (lt_div_iff₀ (by positivity : 0 < v₀)).mpr (by linarith)
  -- Tangent inequality at v₀: log(v) ≤ log(v₀) + (v - v₀)/v₀ = log(v₀) - 1 + v/v₀!
  have htan : Real.log (u - 1) ≤ Real.log v₀ - 1 + (u - 1) / v₀ := by
    have hpos : 0 < (u - 1) / v₀ := div_pos hv0 (by positivity)
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div hv0.ne' (by positivity : (0 : ℝ) < v₀).ne'] at hle
    linarith
  have hbound : 1 + Real.log (u - 1) ≤ (Real.log v₀ - 1 / v₀) + u / v₀ := by
    have : (u - 1) / v₀ = u / v₀ - 1 / v₀ := by ring
    linarith
  have hlt : 1 + Real.log (u - 1) < u / v₀ := by linarith
  rw [div_lt_iff₀ hu0]
  have : u / v₀ = ((568 : ℝ) / 1000) * u := by dsimp [v₀]; ring
  linarith

end ChenPos
