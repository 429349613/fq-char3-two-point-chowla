module

public import OddTwin.Certs.EightBoxAndQuadratureCert
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact 512-grid logarithm upper bounds

This file verifies the logarithmic enclosure used by the outer-sum engines
in `verify_merged_clean_bounds.py`. The grid anchor is selected by integer
floor division. Binary range reduction gives a normalized argument in
`[1, 2)`; its atanh series admits a rational geometric tail. Both rounding
steps and the scaled tangent correction round upward.

This certifies the numerical ingredient, not the entire outer sums or
their application to discrepancy bounds.
-/

@[expose] public section

namespace OddTwin.Certs

/-- The number of binary shifts used for a grid anchor `idx / 512 ≥ 1`. -/
def logGridShift (idx : ℕ) : ℕ := idx.log2 - 9

/-- The reduced grid anchor after dividing by its largest power of two. -/
def logGridReduced (idx : ℕ) : ℚ := (idx : ℚ) / (512 * 2 ^ logGridShift idx)

/-- The anchor is reduced to the exact range on which the atanh interval is computed. -/
theorem log_grid_reduced_interval (idx : ℕ) (hidx : 512 ≤ idx) :
    1 ≤ logGridReduced idx ∧ logGridReduced idx < 2 := by
  have hi : idx ≠ 0 := by omega
  have hlog : 9 ≤ idx.log2 := (Nat.le_log2 hi).2 (by norm_num; exact hidx)
  have hden : 512 * (2 : ℕ) ^ logGridShift idx = 2 ^ idx.log2 := by
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_add]
    congr 1
    unfold logGridShift
    omega
  have hdenq : (512 : ℚ) * 2 ^ logGridShift idx = 2 ^ idx.log2 := by
    exact_mod_cast hden
  have hle : (2 : ℚ) ^ idx.log2 ≤ idx := by exact_mod_cast Nat.log2_self_le hi
  have hlt : (idx : ℚ) < (2 : ℚ) ^ (idx.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
  have hp : (0 : ℚ) < 2 ^ idx.log2 := by positivity
  unfold logGridReduced
  rw [hdenq]
  constructor
  · apply (le_div_iff₀ hp).2
    simpa using hle
  · apply (div_lt_iff₀ hp).2
    rw [pow_succ] at hlt
    simpa [mul_comm] using hlt

/-- The exact atanh enclosure at the anchor, before any rounding. -/
def logGridRawUpper (idx : ℕ) : ℚ :=
  atanhLogUpper (logGridReduced idx) + (logGridShift idx : ℚ) * atanhLogUpper 2

private theorem round_up_le (x S : ℚ) (hS : 0 < S) :
    x ≤ (⌈S * x⌉ : ℚ) / S := by
  exact (le_div_iff₀ hS).2 (by simpa [mul_comm] using Int.le_ceil (S * x))

/-- The outer, 38-decimal rational ceiling in `log_box`. -/
def logGridBoxUpper (idx : ℕ) : ℚ :=
  (⌈(10 ^ 38 : ℚ) * logGridRawUpper idx⌉ : ℚ) / (10 ^ 38 : ℚ)

/-- The grid anchor upper bound as an integer in units of `10⁻¹²`. -/
def logGridUpperUnits (idx : ℕ) : ℤ :=
  ⌈(10 ^ 12 : ℚ) * logGridBoxUpper idx⌉

/-- The integer grid anchor, after both rounding steps, upper-bounds its actual logarithm. -/
theorem log_le_grid_upper_units (idx : ℕ) (hidx : 512 ≤ idx) :
    Real.log ((idx : ℝ) / 512) ≤ (logGridUpperUnits idx : ℝ) / 10 ^ 12 := by
  let k := logGridShift idx
  let r := logGridReduced idx
  have hr : 1 ≤ r := (log_grid_reduced_interval idx hidx).1
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast zero_lt_one.trans_le hr
  have hsplit : (idx : ℝ) / 512 = (2 : ℝ)^k * r := by
    dsimp [r, k, logGridReduced]
    push_cast
    field_simp
  have ha : Real.log ((idx : ℝ) / 512) ≤ (logGridRawUpper idx : ℝ) := by
    rw [hsplit, Real.log_mul (by positivity) hr'.ne', Real.log_pow]
    have h₁ := mul_le_mul_of_nonneg_left
      (log_le_atanh_upper 2 (by norm_num)) (show 0 ≤ (k : ℝ) by positivity)
    have h₂ := log_le_atanh_upper r hr
    simpa [logGridRawUpper, k, r, add_comm] using add_le_add h₁ h₂
  have hb : logGridRawUpper idx ≤ logGridBoxUpper idx := by
    exact round_up_le (logGridRawUpper idx) (10 ^ 38) (by positivity)
  have hc : logGridBoxUpper idx ≤ (logGridUpperUnits idx : ℚ) / 10 ^ 12 := by
    exact round_up_le (logGridBoxUpper idx) (10 ^ 12) (by positivity)
  exact ha.trans (by exact_mod_cast hb.trans hc)

/-- Floor the ratio onto the grid of denominator 512. -/
def logRatioGridIndex (num den : ℕ) : ℕ := (512 * num) / den

/-- Integer-valued upward rounding of the tangent correction at the anchor. -/
def logRatioTangentUnits (num den : ℕ) : ℤ :=
  let idx := logRatioGridIndex num den
  let scaled : ℤ := ((512 : ℤ) * num - (idx : ℤ) * den) * (10 ^ 12 : ℤ)
  Int.neg ((-scaled) / ((idx : ℤ) * den))

/-- The two integer terms of `log_hi_ratio_1e12` in the verifier. -/
def logRatioUpperUnits (num den : ℕ) : ℤ :=
  logGridUpperUnits (logRatioGridIndex num den) + logRatioTangentUnits num den

/-- The anchor is at least 1 for ratios at least 1. -/
theorem log_ratio_grid_index_lower (num den : ℕ) (hden : 0 < den) (h : den ≤ num) :
    512 ≤ logRatioGridIndex num den := by
  unfold logRatioGridIndex
  exact (Nat.le_div_iff_mul_le hden).2 (Nat.mul_le_mul_left 512 h)

/-- The anchor never exceeds the queried ratio, even on a grid boundary. -/
theorem log_ratio_grid_index_floor (num den : ℕ) (hden : 0 < den) :
    (logRatioGridIndex num den : ℚ) / 512 ≤ (num : ℚ) / den ∧
      (num : ℚ) / den < ((logRatioGridIndex num den : ℚ) + 1) / 512 := by
  have hdenq : (0 : ℚ) < den := by exact_mod_cast hden
  have h₁ : logRatioGridIndex num den * den ≤ 512 * num := Nat.div_mul_le_self _ _
  have h₂ : 512 * num < (logRatioGridIndex num den + 1) * den := by
    exact (Nat.div_lt_iff_lt_mul hden).1 (Nat.lt_succ_self _)
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hdenq]
    exact_mod_cast (show logRatioGridIndex num den * den ≤ num * 512 from by simpa [Nat.mul_comm] using h₁)
  · rw [div_lt_div_iff₀ hdenq (by norm_num)]
    simpa [mul_comm] using (show (512 : ℚ) * num < ((logRatioGridIndex num den : ℚ) + 1) * den
      by exact_mod_cast h₂)

/-- The integer-only formula for the correction is precisely the ceiling of the scaled rational. -/
theorem log_ratio_tangent_units_eq_ceil (num den : ℕ) :
    logRatioTangentUnits num den =
      let i := logRatioGridIndex num den
      ⌈(10 ^ 12 : ℚ) * ((512 : ℚ) * num - (i : ℚ) * den) / ((i : ℚ) * den)⌉ := by
  unfold logRatioTangentUnits
  dsimp
  rw [show (10 ^ 12 : ℚ) * ((512 : ℚ) * num - (logRatioGridIndex num den : ℚ) * den) =
    (((512 : ℤ) * num - (logRatioGridIndex num den : ℤ) * den) * (10 ^ 12 : ℤ) : ℤ) by
      push_cast; ring]
  rw [show ((logRatioGridIndex num den : ℚ) * (den : ℚ)) =
    ((logRatioGridIndex num den * den : ℕ) : ℚ) by push_cast; rfl]
  rw [Rat.ceil_intCast_div_natCast]
  push_cast
  rfl

/-- The verifier's rounded base-plus-tangent expression is an upper bound for each query. -/
theorem log_le_ratio_upper_units (num den : ℕ) (hden : 0 < den) (h : den ≤ num) :
    Real.log ((num : ℝ) / den) ≤ (logRatioUpperUnits num den : ℝ) / 10 ^ 12 := by
  let i := logRatioGridIndex num den
  have hi : 512 ≤ i := log_ratio_grid_index_lower num den hden h
  have hi' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hd' : (0 : ℝ) < den := by exact_mod_cast hden
  have hn' : (0 : ℝ) < num := by exact_mod_cast hden.trans_le h
  have hlog := log_upper_tangent ((i : ℝ) / 512) ((num : ℝ) / den)
    ((logGridUpperUnits i : ℝ) / 10 ^ 12) (by positivity) (by positivity)
    (log_le_grid_upper_units i hi)
  have hsplit :
      ((num : ℝ) / den - (i : ℝ) / 512) / ((i : ℝ) / 512) =
        ((512 : ℝ) * num - (i : ℝ) * den) / ((i : ℝ) * den) := by
    field_simp
  rw [hsplit] at hlog
  have hR : ((512 : ℚ) * num - (i : ℚ) * den) / ((i : ℚ) * den) ≤
      (logRatioTangentUnits num den : ℚ) / 10 ^ 12 := by
    rw [log_ratio_tangent_units_eq_ceil]
    change _ ≤ (⌈(10 ^ 12 : ℚ) * ((512 : ℚ) * num - (i : ℚ) * den) / ((i : ℚ) * den)⌉ : ℚ) / 10 ^ 12
    rw [mul_div_assoc]
    exact round_up_le (((512 : ℚ) * num - (i : ℚ) * den) / ((i : ℚ) * den))
      (10 ^ 12) (by positivity)
  have hR' :
      ((512 : ℝ) * num - (i : ℝ) * den) / ((i : ℝ) * den) ≤
        (logRatioTangentUnits num den : ℝ) / 10 ^ 12 := by exact_mod_cast hR
  apply hlog.trans
  simp only [logRatioUpperUnits, Int.cast_add, add_div]
  exact add_le_add le_rfl hR'

/-- The twenty-term atanh lower approximation, before the geometric tail. -/
def atanhLogLower (x : ℚ) : ℚ :=
  let w := (x - 1) / (x + 1)
  2 * ∑ i ∈ Finset.range 20, w ^ (2 * i + 1) / (2 * i + 1)

/-- Summing the first twenty nonnegative terms gives a lower bound. -/
theorem atanh_lower_le_log (x : ℚ) (hx : 1 ≤ x) :
    (atanhLogLower x : ℝ) ≤ Real.log (x : ℝ) := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  let w : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hp : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hx') hp.le
  have hw₁ : w < 1 := (div_lt_one hp).2 (by linarith)
  have ha : (1 + w) / (1 - w) = (x : ℝ) := by
    have hd : 1 - w ≠ 0 := by linarith
    rw [div_eq_iff hd]
    dsimp [w]
    field_simp
    ring
  have hh := Real.sum_range_le_log_div hw hw₁ 20
  rw [ha] at hh
  unfold atanhLogLower
  push_cast
  linarith

/-- Exact width bound for the unrounded twenty-term interval on `[1, 2]`. -/
theorem atanh_log_width (x : ℚ) (hx : 1 ≤ x) (h₂ : x ≤ 2) :
    0 ≤ atanhLogUpper x - atanhLogLower x ∧
      atanhLogUpper x - atanhLogLower x < 1 / 10^20 := by
  let w := (x - 1) / (x + 1)
  have hp : 0 < x + 1 := by positivity
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hx) hp.le
  have hw₂ : w ≤ 1 / 3 := (div_le_iff₀ hp).2 (by linarith)
  have hsq : w ^ 2 ≤ (1 / 3 : ℚ) ^ 2 := pow_le_pow_left₀ hw hw₂ 2
  have hd : 0 < 41 * (1 - w ^ 2) := by linarith
  have hpw : 2 * w ^ 41 ≤ 2 * (1 / 3 : ℚ) ^ 41 := by gcongr
  have hi : atanhLogUpper x - atanhLogLower x = 2 * w ^ 41 / (41 * (1 - w ^ 2)) := by
    unfold atanhLogUpper atanhLogLower
    dsimp
    rw [Finset.mul_sum]
    simp only [mul_div_assoc]
    ring
  rw [hi]
  constructor
  · positivity
  · apply lt_of_le_of_lt
      (div_le_div₀ (by positivity) hpw (by norm_num : (0 : ℚ) < 41 * (1 - (1/3)^2))
        (by linarith : (41 : ℚ) * (1 - (1/3)^2) ≤ 41 * (1 - w^2)))
    norm_num

/-- The exact lower endpoint before rounding to 38 decimal places. -/
def logGridRawLower (idx : ℕ) : ℚ :=
  atanhLogLower (logGridReduced idx) + (logGridShift idx : ℚ) * atanhLogLower 2

/-- The downward-rounded, 38-decimal lower endpoint in `log_box`. -/
def logGridBoxLower (idx : ℕ) : ℚ :=
  (⌊(10 ^ 38 : ℚ) * logGridRawLower idx⌋ : ℚ) / (10 ^ 38 : ℚ)

private theorem floor_round_le (x S : ℚ) (hS : 0 < S) :
    (⌊S * x⌋ : ℚ) / S ≤ x := by
  exact (div_le_iff₀ hS).2 (by simpa [mul_comm] using Int.floor_le (S * x))

private theorem ceil_round_error (x S : ℚ) (hS : 0 < S) :
    (⌈S * x⌉ : ℚ) / S < x + 1 / S := by
  apply (div_lt_iff₀ hS).2
  calc
    _ < S * x + 1 := Int.ceil_lt_add_one _
    _ = (x + 1 / S) * S := by field_simp [hS.ne']

private theorem floor_round_error (x S : ℚ) (hS : 0 < S) :
    x - 1 / S < (⌊S * x⌋ : ℚ) / S := by
  apply (lt_div_iff₀ hS).2
  calc
    _ = S * x - 1 := by field_simp [hS.ne']
    _ < _ := Int.sub_one_lt_floor _

/-- The two rounded rational endpoints enclose the real logarithm of a grid anchor. -/
theorem log_grid_rounded_interval (idx : ℕ) (hidx : 512 ≤ idx) :
    (logGridBoxLower idx : ℝ) ≤ Real.log ((idx : ℝ) / 512) ∧
      Real.log ((idx : ℝ) / 512) ≤ (logGridBoxUpper idx : ℝ) := by
  let k := logGridShift idx
  let r := logGridReduced idx
  have hr : 1 ≤ r := (log_grid_reduced_interval idx hidx).1
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast zero_lt_one.trans_le hr
  have hsplit : (idx : ℝ) / 512 = (2 : ℝ)^k * r := by
    dsimp [r, k, logGridReduced]
    push_cast
    field_simp
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hL : (logGridRawLower idx : ℝ) ≤ Real.log ((idx : ℝ) / 512) := by
    rw [hsplit, Real.log_mul (by positivity) hr'.ne', Real.log_pow]
    simpa [logGridRawLower, k, r, add_comm] using add_le_add
      (mul_le_mul_of_nonneg_left (atanh_lower_le_log 2 (by norm_num)) hk)
      (atanh_lower_le_log r hr)
  have hU : Real.log ((idx : ℝ) / 512) ≤ (logGridRawUpper idx : ℝ) := by
    rw [hsplit, Real.log_mul (by positivity) hr'.ne', Real.log_pow]
    simpa [logGridRawUpper, k, r, add_comm] using add_le_add
      (mul_le_mul_of_nonneg_left (log_le_atanh_upper 2 (by norm_num)) hk)
      (log_le_atanh_upper r hr)
  refine ⟨le_trans ?_ hL, le_trans hU ?_⟩
  · exact Rat.cast_le.mpr (show logGridBoxLower idx ≤ logGridRawLower idx from
      floor_round_le (logGridRawLower idx) (10^38) (by positivity))
  · exact Rat.cast_le.mpr (show logGridRawUpper idx ≤ logGridBoxUpper idx from
      round_up_le (logGridRawUpper idx) (10^38) (by positivity))

/-- The 38-decimal interval stays narrower than `10⁻¹⁸` for all anchors in `[1, 4)`. -/
theorem log_grid_rounded_width (idx : ℕ) (hidx : 512 ≤ idx) (h₂ : idx < 2048) :
    0 ≤ logGridBoxUpper idx - logGridBoxLower idx ∧
      logGridBoxUpper idx - logGridBoxLower idx < 1 / 10^18 := by
  have hr := log_grid_reduced_interval idx hidx
  have htail := atanh_log_width (logGridReduced idx) hr.1 hr.2.le
  have htail₂ := atanh_log_width 2 (by norm_num) le_rfl
  have hk : logGridShift idx ≤ 1 := by
    have hi : idx ≠ 0 := by omega
    have hh : idx.log2 < 11 := (Nat.log2_lt hi).2 (by norm_num; exact h₂)
    unfold logGridShift
    omega
  have hk' : (logGridShift idx : ℚ) ≤ 1 := by exact_mod_cast hk
  have hu : logGridBoxUpper idx < logGridRawUpper idx + 1 / 10 ^ 38 :=
    ceil_round_error (logGridRawUpper idx) (10 ^ 38) (by positivity)
  have hl : logGridRawLower idx - 1 / 10 ^ 38 < logGridBoxLower idx :=
    floor_round_error (logGridRawLower idx) (10 ^ 38) (by positivity)
  have hm : (logGridShift idx : ℚ) * (atanhLogUpper 2 - atanhLogLower 2) < 1 / 10 ^ 20 := by
    exact (mul_le_of_le_one_left htail₂.1 hk').trans_lt htail₂.2
  constructor
  · have H := log_grid_rounded_interval idx hidx
    exact sub_nonneg.mpr (Rat.cast_le.mp (H.1.trans H.2))
  · unfold logGridRawUpper at hu
    unfold logGridRawLower at hl
    linarith only [hu, hl, htail.2, hm]

private theorem int_ceil_div_int_mul (x : ℚ) (m : ℤ) (hm : 0 < m) :
    ⌈(⌈(m : ℚ) * x⌉ : ℚ) / m⌉ = ⌈x⌉ := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  apply le_antisymm
  · apply Int.ceil_le.2
    apply (div_le_iff₀ hm').2
    have h : ⌈(m : ℚ) * x⌉ ≤ m * ⌈x⌉ := Int.ceil_le.2 (by
      push_cast
      exact mul_le_mul_of_nonneg_left (Int.le_ceil x) hm'.le)
    simpa only [mul_comm] using (show (⌈(m : ℚ) * x⌉ : ℚ) ≤ (m : ℚ) * (⌈x⌉ : ℚ) by exact_mod_cast h)
  · exact Int.ceil_mono (round_up_le x (m : ℚ) hm')

/-- The two upward decimal roundings coincide with a single rounding to units of `10⁻¹²`. -/
theorem log_grid_upper_units_single_round (idx : ℕ) :
    logGridUpperUnits idx = ⌈(10 ^ 12 : ℚ) * logGridRawUpper idx⌉ := by
  unfold logGridUpperUnits logGridBoxUpper
  rw [show (10 ^ 38 : ℚ) = ((10 ^ 26 : ℤ) : ℚ) * 10 ^ 12 by norm_num]
  rw [mul_assoc]
  have he (z : ℚ) : (10 ^ 12 : ℚ) * (z / (((10 ^ 26 : ℤ) : ℚ) * 10 ^ 12)) =
      z / ((10 ^ 26 : ℤ) : ℚ) := by norm_num; ring
  rw [he]
  exact int_ceil_div_int_mul _ (10 ^ 26) (by positivity)

/-- The factorial common multiple of the first twenty denominators and the tail denominator. -/
def atanhCommonMultiple : ℕ := Nat.factorial 41

/-- The integer weight associated with the denominator of one series term. -/
def atanhWeight (j : ℕ) : ℕ := atanhCommonMultiple / j

private theorem atanhWeight_cancel (j : ℕ) (hj : 0 < j) (hJ : j ≤ 41) :
    (atanhWeight j : ℚ) * (j : ℚ) = atanhCommonMultiple := by
  exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_factorial hj hJ) :
    Nat.factorial 41 / j * j = Nat.factorial 41)

/-- Common denominator of the exact twenty-term atanh bound at `a / b`. -/
def atanhFastDenominator (a b : ℕ) : ℕ :=
  atanhCommonMultiple * b^41 * (b^2 - a^2)

/-- The numerator of one finite term over the common integer denominator. -/
def atanhFastTerm (a b j : ℕ) : ℕ :=
  2 * a^j * b^(41 - j) * (b^2 - a^2) * atanhWeight j

/-- The numerator of the final geometric tail over the common integer denominator. -/
def atanhFastTail (a b : ℕ) : ℕ :=
  2 * a^41 * b^2 * atanhWeight 41

/-- Recursion on a finite initial sum provides a transparent integer evaluator. -/
def atanhNatPartialSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => atanhNatPartialSum f n + f n

private theorem atanhNatPartialSum_eq_finset (f : ℕ → ℕ) (n : ℕ) :
    atanhNatPartialSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [atanhNatPartialSum]
  | succ n ih => rw [atanhNatPartialSum, Finset.sum_range_succ, ih]

/-- Common numerator of the twenty-term bound, evaluated by integer arithmetic only. -/
def atanhFastNumerator (a b : ℕ) : ℕ :=
  atanhNatPartialSum (fun i ↦ atanhFastTerm a b (2 * i + 1)) 20 + atanhFastTail a b

private theorem atanhFast_den_nonzero (a b : ℕ) (hab : a < b) :
    atanhFastDenominator a b ≠ 0 := by
  have hb : 0 < b := Nat.zero_le a |>.trans_lt hab
  have hp : a^2 < b^2 := by gcongr
  unfold atanhFastDenominator atanhCommonMultiple
  exact (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (pow_pos hb _)) (Nat.sub_pos_of_lt hp)).ne'

private theorem atanhFast_term_scale (a b j : ℕ) (hab : a < b) (hj : 0 < j) (hJ : j ≤ 41) :
    (2 * ((a : ℚ) / b)^j / (j : ℚ)) * (atanhFastDenominator a b : ℚ) =
      (atanhFastTerm a b j : ℚ) := by
  have hb : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (Nat.zero_le a |>.trans_lt hab)
  have hj' : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hj
  have hp : a^2 ≤ b^2 := by gcongr
  have hh : (b : ℚ)^41 = (b : ℚ)^j * (b : ℚ)^(41 - j) := by rw [← pow_add, Nat.add_sub_of_le hJ]
  unfold atanhFastDenominator atanhFastTerm
  push_cast [Nat.cast_sub hp]
  rw [div_pow, hh, ← atanhWeight_cancel j hj hJ]
  field_simp

private theorem atanhFast_tail_scale (a b : ℕ) (hab : a < b) :
    (2 * ((a : ℚ) / b)^41 / (41 * (1 - ((a : ℚ) / b)^2))) *
      (atanhFastDenominator a b : ℚ) = (atanhFastTail a b : ℚ) := by
  have hb : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (Nat.zero_le a |>.trans_lt hab)
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  have hp : a^2 ≤ b^2 := by gcongr
  have hq : (a : ℚ)^2 < (b : ℚ)^2 := by gcongr
  have hdiff : (b : ℚ)^2 - (a : ℚ)^2 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hpart : 1 - ((a : ℚ) / b)^2 = ((b : ℚ)^2 - (a : ℚ)^2) / (b : ℚ)^2 := by
    rw [div_pow]
    field_simp
  unfold atanhFastDenominator atanhFastTail
  push_cast [Nat.cast_sub hp]
  rw [hpart, div_pow, ← atanhWeight_cancel 41 (by decide) le_rfl]
  field_simp
  ring

private theorem atanhFast_scaled (a b : ℕ) (hab : a < b) :
    ((∑ i ∈ Finset.range 20, 2 * ((a : ℚ) / b)^(2 * i + 1) / (2 * i + 1)) +
      2 * ((a : ℚ) / b)^41 / (41 * (1 - ((a : ℚ) / b)^2))) =
      (atanhFastNumerator a b : ℚ) / (atanhFastDenominator a b : ℚ) := by
  apply (eq_div_iff (by exact_mod_cast atanhFast_den_nonzero a b hab)).2
  unfold atanhFastNumerator
  rw [atanhNatPartialSum_eq_finset]
  push_cast
  rw [add_mul, Finset.sum_mul, atanhFast_tail_scale a b hab]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    atanhFast_term_scale a b (2 * i + 1) hab (by omega) (by omega)

/-- The integer-only numerator and denominator give exactly the rational atanh upper enclosure. -/
theorem atanh_log_upper_as_integer_fraction (n d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    atanhLogUpper ((n : ℚ) / d) =
      (atanhFastNumerator (n - d) (n + d) : ℚ) / (atanhFastDenominator (n - d) (n + d) : ℚ) := by
  have hd' : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hsum : (0 : ℚ) < (n : ℚ) + (d : ℚ) := by positivity
  have hratio : ((n : ℚ) / d - 1) / ((n : ℚ) / d + 1) =
      ((n - d : ℕ) : ℚ) / ((n + d : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hn]
    field_simp
  unfold atanhLogUpper
  dsimp only
  rw [hratio]
  exact atanhFast_scaled (n - d) (n + d) (by omega)

/-- The integer denominator of the range-reduced grid point. -/
def logGridDyadicDen (idx : ℕ) : ℕ := 512 * 2 ^ logGridShift idx

/-- The same grid table entry, computed with one integer Euclidean division at the end. -/
def logGridFastUpperUnits (idx : ℕ) : ℤ :=
  let d := logGridDyadicDen idx
  let a := idx - d
  let b := idx + d
  let u := atanhFastNumerator a b
  let v := atanhFastDenominator a b
  let u₂ := atanhFastNumerator 1 3
  let v₂ := atanhFastDenominator 1 3
  let num : ℕ := 10^12 * (u * v₂ + logGridShift idx * u₂ * v)
  let den : ℕ := v * v₂
  Int.neg ((-(num : ℤ)) / (den : ℤ))

/-- The fast integer evaluator gives the exact same upward-rounded anchor as the rational recipe. -/
theorem log_grid_fast_upper_units_eq (idx : ℕ) (hidx : 512 ≤ idx) :
    logGridFastUpperUnits idx = logGridUpperUnits idx := by
  let d := logGridDyadicDen idx
  let a := idx - d
  let b := idx + d
  let u := atanhFastNumerator a b
  let v := atanhFastDenominator a b
  let u₂ := atanhFastNumerator 1 3
  let v₂ := atanhFastDenominator 1 3
  let k := logGridShift idx
  have hr : logGridReduced idx = (idx : ℚ) / d := by
    simp [d, logGridReduced, logGridDyadicDen]
  have hd : 0 < d := by dsimp [d, logGridDyadicDen]; positivity
  have hD : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hdi : d ≤ idx := by
    have h := (log_grid_reduced_interval idx hidx).1
    rw [hr, le_div_iff₀ hD, one_mul] at h
    exact_mod_cast h
  have hv : (v : ℚ) ≠ 0 := by
    have huv : v ≠ 0 := atanhFast_den_nonzero a b (by dsimp [a,b]; omega)
    exact_mod_cast huv
  have hv₂ : (v₂ : ℚ) ≠ 0 := by exact_mod_cast atanhFast_den_nonzero 1 3 (by decide)
  rw [log_grid_upper_units_single_round]
  have h₂ : atanhLogUpper 2 = (u₂ : ℚ) / v₂ := by
    simpa only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, div_one] using
      (atanh_log_upper_as_integer_fraction 2 1 (by decide) (by decide))
  have he : logGridRawUpper idx = (u : ℚ) / v + (k : ℚ) * ((u₂ : ℚ) / v₂) := by
    unfold logGridRawUpper
    rw [hr, atanh_log_upper_as_integer_fraction idx d hd hdi, h₂]
  rw [he]
  have H : (10^12 : ℚ) * ((u : ℚ) / v + (k : ℚ) * ((u₂ : ℚ) / v₂)) =
      (((10^12 * (u * v₂ + k * u₂ * v) : ℕ) : ℤ) : ℚ) / ((v * v₂ : ℕ) : ℚ) := by
    push_cast
    field_simp [hv, hv₂]; ring
  rw [H, Rat.ceil_intCast_div_natCast]
  rfl

end OddTwin.Certs
