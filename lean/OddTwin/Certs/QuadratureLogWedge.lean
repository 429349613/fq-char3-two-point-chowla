module

public import OddTwin.Certs.QuadratureLogNet

/-!
# Pointwise logarithmic wedge arithmetic

This connects the rounded log net to the two nonnegative logarithmic terms
in the quadrature integrand (4.3). Real cell coordinates are bounded by
their enclosing integer grid coordinates; one common grid scale cancels
in every ratio.
-/

@[expose] public section

namespace OddTwin.Certs

/-- The branch on one `[log(t/d - 1)]₊` term in the exact integer verifier. -/
def quadraturePositiveLogUnits (upper lower : ℕ) : ℤ :=
  if 2 * lower < upper then logRatioUpperUnits (upper - lower) lower else 0

/-- The returned logarithmic correction is nonnegative when the denominator is positive. -/
theorem quadrature_positive_log_nonnegative (upper lower : ℕ) (hd : 0 < lower) :
    0 ≤ quadraturePositiveLogUnits upper lower := by
  unfold quadraturePositiveLogUnits
  split
  next h =>
    have hL : lower ≤ upper - lower := by omega
    have hd' : (0 : ℝ) < lower := by exact_mod_cast hd
    have h₁ : (1 : ℝ) ≤ ((upper - lower : ℕ) : ℝ) / lower := by
      apply (le_div_iff₀ hd').2
      rw [one_mul]
      exact_mod_cast hL
    have hh := (Real.log_nonneg h₁).trans (log_le_ratio_upper_units (upper - lower) lower hd hL)
    have hh' : (0 : ℝ) ≤ (logRatioUpperUnits (upper - lower) lower : ℝ) :=
      by simpa only [zero_mul] using (le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 12)).1 hh
    exact_mod_cast hh'
  next => rfl

/-- The integer log branch bounds each pointwise positive log on a cell. -/
theorem quadrature_positive_log_cell_upper (v d : ℝ) (V D : ℕ) (hD : 0 < D)
    (hDV : (D : ℝ) ≤ d) (hV : v ≤ V) (hdom : d ≤ v) :
    max 0 (Real.log (v / d - 1)) ≤ (quadraturePositiveLogUnits V D : ℝ) / 10 ^ 12 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hd : 0 < d := hD'.trans_le hDV
  have h₀ : 0 ≤ v / d - 1 := sub_nonneg.mpr ((le_div_iff₀ hd).2 (by simpa using hdom))
  have hdiv : v / d ≤ (V : ℝ) / D := div_le_div₀ (by positivity) hV hD' hDV
  by_cases hr : v / d - 1 ≤ 1
  · rw [max_eq_left (Real.log_nonpos h₀ hr)]
    exact div_nonneg (by exact_mod_cast quadrature_positive_log_nonnegative V D hD) (by positivity)
  · have hlt : 1 < v / d - 1 := lt_of_not_ge hr
    have hcut : 2 * D < V := by
      have hdiv' : (2 : ℝ) < (V : ℝ) / D := (by linarith : (2 : ℝ) < v / d).trans_le hdiv
      have h' := (lt_div_iff₀ hD').1 hdiv'
      exact_mod_cast h'
    have hsub : D ≤ V := by omega
    have hle : v / d - 1 ≤ ((V - D : ℕ) : ℝ) / D := by
      rw [Nat.cast_sub hsub, sub_div, div_self hD'.ne']
      linarith
    have hh := Real.log_le_log (zero_lt_one.trans hlt) hle
    rw [max_eq_right (Real.log_nonneg hlt.le), quadraturePositiveLogUnits, ite_eq_left hcut]
    exact hh.trans (log_le_ratio_upper_units (V - D) D hD (by omega))

/-- The exact fixed-point upper bound for the sum of both logarithmic wedge terms in (4.3). -/
theorem quadrature_log_density_upper
    (u v d d' : ℝ) (U V D D' : ℕ) (hD : 0 < D) (hD' : 0 < D')
    (hDd : (D : ℝ) ≤ d) (hDd' : (D' : ℝ) ≤ d') (hU : u ≤ U) (hV : v ≤ V)
    (hvd : d ≤ v) (hud' : d' ≤ u) :
    1 + max 0 (Real.log (v / d - 1)) + max 0 (Real.log (u / d' - 1)) ≤
      ((10^12 + quadraturePositiveLogUnits V D + quadraturePositiveLogUnits U D' : ℤ) : ℝ) /
        (10^12 : ℝ) := by
  have hv := quadrature_positive_log_cell_upper v d V D hD hDd hV hvd
  have hu := quadrature_positive_log_cell_upper u d' U D' hD' hDd' hU hud'
  have he :
      ((10^12 + quadraturePositiveLogUnits V D + quadraturePositiveLogUnits U D' : ℤ) : ℝ) /
        (10^12 : ℝ) =
      1 + (quadraturePositiveLogUnits V D : ℝ) / 10^12 +
        (quadraturePositiveLogUnits U D' : ℝ) / 10^12 := by
    push_cast
    ring
  rw [he]
  exact add_le_add (add_le_add le_rfl hv) hu

/-- The positive polynomial wedge used in (4.3) majorizes the positive logarithmic wedge. -/
theorem quadrature_positive_log_le_polynomial (x : ℝ) (hx : 0 ≤ x) :
    max 0 (Real.log x) ≤ max 0 (x - 1) := by
  by_cases h : 0 < x
  · exact max_le_max le_rfl (Real.log_le_sub_one_of_pos h)
  · have hh : x = 0 := le_antisymm (le_of_not_gt h) hx
    simp [hh]

/-- The positive wedge query has an anchor in 512--2047 whenever its numerator
coordinate is less than five times its denominator coordinate. -/
theorem quadrature_positive_log_anchor_range (upper lower : ℕ) (hD : 0 < lower)
    (h₂ : 2 * lower < upper) (h₅ : upper < 5 * lower) :
    512 ≤ logRatioGridIndex (upper - lower) lower ∧
      logRatioGridIndex (upper - lower) lower < 2048 := by
  constructor
  · exact log_ratio_grid_index_lower _ _ hD (by omega)
  · unfold logRatioGridIndex
    apply (Nat.div_lt_iff_lt_mul hD).2
    omega

private theorem cast_sub_two_mul_div (V D : ℕ) (hD : 0 < D) :
    ((V - 2 * D : ℕ) : ℚ) / D = max 0 ((V : ℚ) / D - 2) := by
  have hp : (0 : ℚ) < D := by exact_mod_cast hD
  by_cases hh : 2 * D ≤ V
  · have hq : (2 : ℚ) * D ≤ V := by exact_mod_cast hh
    have hnonneg : 0 ≤ (V : ℚ) / D - 2 := sub_nonneg.mpr ((le_div_iff₀ hp).2 hq)
    rw [max_eq_right hnonneg, Nat.cast_sub hh]
    push_cast
    field_simp
  · have hr : V ≤ 2 * D := by omega
    have hq : (V : ℚ) ≤ 2 * D := by exact_mod_cast hr
    have hnonpos : (V : ℚ) / D - 2 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hp).2 hq)
    rw [max_eq_left hnonpos, Nat.sub_eq_zero_of_le hr, Nat.cast_zero, zero_div]

/-- The polynomial branch numerator in the exact verifier is the rational wedge over its common denominator. -/
theorem quadrature_polynomial_wedge_scale (U V D D' : ℕ) (hD : 0 < D) (hD' : 0 < D') :
    ((D * D' + (V - 2 * D) * D' + (U - 2 * D') * D : ℕ) : ℚ) / ((D : ℚ) * D') =
      1 + max 0 ((V : ℚ) / D - 2) + max 0 ((U : ℚ) / D' - 2) := by
  have hp : (0 : ℚ) < D := by exact_mod_cast hD
  have hp' : (0 : ℚ) < D' := by exact_mod_cast hD'
  rw [← cast_sub_two_mul_div V D hD, ← cast_sub_two_mul_div U D' hD']
  push_cast
  field_simp

end OddTwin.Certs
