module

public import OddTwin.Certs.QuadratureP57Coverage
public import OddTwin.Certs.QuadraturePointwise
public import OddTwin.Certs.QuadratureLogWedge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real density majorants for the actual p5/p7 cells

The centered and bare branches bound the same respective real kernels as the
source verifier. The binary-reduced logarithm net and exact integer branch
prices upper-bound the rectangle cost. The separately treated A1 corridor
correction is not part of this pointwise estimate.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.P57Grid

open OddTwin.Certs.QuadratureGrid (logDensity)

private theorem scale_pos : 0 < (D : ℝ) := by norm_num [D]
private theorem Q_pos : 0 < (Q : ℝ) := by norm_num [Q]

/-- The row-dependent centered kernel, or the unweighted kernel in strip 2. -/
noncomputable def cellKernel (p : Preset) (i : ℕ) (m : ℤ) : ℝ → ℝ → ℝ :=
  let a : ℝ := (aQ p : ℝ) / Q
  let b : ℝ := (bQ p : ℝ) / Q
  if i < 2 then P57.centeredKernel a b ((m : ℝ) / D) else P57.kernel a b

/-- The absolute kernel bound decoded from the integer source model. -/
noncomputable def kernelMajorant (p : Preset) (i : ℕ) (x X m y Y : ℤ) : ℝ :=
  if i < 2 then
    (P57.maxU Q D (aQ p) (bQ p) x X : ℝ) * (P57.maxV m y Y : ℝ) /
      ((Q : ℝ) * D * ((3*m-D : ℤ) : ℝ))
  else (maxCorners p x X y Y : ℝ) / (3 * (Q : ℝ) * (D : ℝ)^2)

private theorem bare_at_corner (p : Preset) (x y : ℤ) :
    P57.kernel ((aQ p : ℝ) / Q) ((bQ p : ℝ) / Q) ((x : ℝ) / D) ((y : ℝ) / D) =
      (cornerNumerator Q D (aQ p) (bQ p) x y 0 0 : ℝ) /
        (3 * (Q : ℝ) * (D : ℝ)^2) := by
  have h := corner_scale Q D (aQ p) (bQ p) x y 0 0 (by decide) (by decide)
  dsimp only at h
  have hR := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at hR
  simpa [P57.kernel] using hR

theorem kernel_cell_upper (p : Preset) (i : ℕ) (x X m y Y : ℤ) (u v : ℝ)
    (hm : 0 < 3*m-D)
    (hx : (x : ℝ)/D ≤ u) (hX : u ≤ (X : ℝ)/D)
    (hy : (y : ℝ)/D ≤ v) (hY : v ≤ (Y : ℝ)/D) :
    |cellKernel p i m u v| ≤ kernelMajorant p i x X m y Y := by
  by_cases hi : i < 2
  · simp only [cellKernel, kernelMajorant, ite_eq_left hi]
    have hm' : (0 : ℝ) < ((3*m-D : ℤ) : ℝ) := by exact_mod_cast hm
    have hmR : (1 : ℝ)/3 < (m : ℝ)/D := by
      apply (lt_div_iff₀ scale_pos).mpr
      push_cast at hm'
      linarith
    have h := P57.centered_cell_bound
      ((aQ p : ℝ)/Q) ((bQ p : ℝ)/Q) ((m : ℝ)/D)
      ((x : ℝ)/D) ((X : ℝ)/D) ((y : ℝ)/D) ((Y : ℝ)/D) u v hmR hx hX hy hY
    have e := P57.centered_majorant_scale Q D (aQ p) (bQ p) m x X y Y
      (by decide) (by decide) hm
    dsimp only at e
    have eR := congrArg (fun q : ℚ => (q : ℝ)) e
    simp only [P57.centeredSlope] at h eR
    push_cast at eR
    exact h.trans_eq (by push_cast; exact eR)
  · simp only [cellKernel, kernelMajorant, ite_eq_right hi]
    let a : ℝ := (aQ p : ℝ)/Q
    let b : ℝ := (bQ p : ℝ)/Q
    have he (s t : ℝ) :
        QuadratureGrid.realBilinear 1 (-a) (-a) b s t = P57.kernel a b s t := by
      unfold QuadratureGrid.realBilinear P57.kernel
      ring
    have h := QuadratureGrid.real_bilinear_abs_upper 1 (-a) (-a) b
      ((x : ℝ)/D) ((X : ℝ)/D) ((y : ℝ)/D) ((Y : ℝ)/D) u v hx hX hy hY
    simp only [he] at h
    dsimp only [a,b] at h
    simp only [bare_at_corner] at h
    have hpos : 0 < 3 * (Q : ℝ) * (D : ℝ)^2 :=
      mul_pos (mul_pos (by norm_num) Q_pos) (pow_pos scale_pos _)
    simp only [abs_div, abs_of_pos hpos, max_div_div_right hpos.le] at h
    simpa only [maxCorners, Int.cast_max, Int.cast_abs] using h

private theorem gated_log_upper (n d : ℤ) (hd : 0 < d) :
    logDensity ((n : ℝ)/d) ≤
      ((if 2*d < n then ratioUnits logGridFastUpperUnits (n-d) d else 0 : ℤ) : ℝ)/10^12 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases h : 2*d < n
  · have hlt : (2 : ℝ) < (n : ℝ)/d := by
      apply (lt_div_iff₀ hdR).mpr
      exact_mod_cast h
    rw [ite_eq_left h, logDensity, ite_eq_left hlt,
      ratioUnits_fast_reference _ _ hd (by omega)]
    have hnZ := Int.toNat_of_nonneg (show 0 ≤ n-d by omega)
    have hdZ := Int.toNat_of_nonneg hd.le
    have hnR := congrArg (fun z : ℤ => (z : ℝ)) hnZ
    have hdR' := congrArg (fun z : ℤ => (z : ℝ)) hdZ
    push_cast at hnR hdR'
    have he : (n : ℝ)/d - 1 = ((n-d).toNat : ℝ)/(d.toNat : ℝ) := by
      rw [hnR, hdR', sub_div, div_self hdR.ne']
    rw [he]
    exact log_le_ratio_upper_units _ _ (by omega) (by omega)
  · have hnlt : ¬ (2 : ℝ) < (n : ℝ)/d := by
      intro h'
      apply h
      exact_mod_cast (lt_div_iff₀ hdR).mp h'
    simp only [ite_eq_right h, logDensity, ite_eq_right hnlt, Int.cast_zero, zero_div]
    exact le_rfl

private theorem log_density_nonneg (t : ℝ) : 0 ≤ logDensity t := by
  unfold logDensity
  split
  next h => exact Real.log_nonneg (by linarith)
  next => exact le_rfl

private theorem scaled_ratio (n d : ℤ) (hd : 0 < (d : ℝ)) :
    (((n : ℝ)/D) / ((d : ℝ)/D)) = (n : ℝ)/d := by
  have hD := scale_pos.ne'
  field_simp

private theorem wedge_upper (X y Y : ℤ)
    (hd : 0 < D - 2*X) (hdd : 0 < D - 3*X+y) :
    let d := D - 2*X
    let dd := D - 3*X+y
    1 + logDensity (((Y : ℝ)/D) / ((d : ℝ)/D)) +
      logDensity (((X : ℝ)/D) / ((dd : ℝ)/D)) ≤
      (wedgeUnits logGridFastUpperUnits X y Y : ℝ)/logScale := by
  dsimp only
  have hdR : 0 < ((D - 2*X : ℤ) : ℝ) := by exact_mod_cast hd
  have hddR : 0 < ((D - 3*X+y : ℤ) : ℝ) := by exact_mod_cast hdd
  rw [scaled_ratio _ _ hdR, scaled_ratio _ _ hddR]
  refine (add_le_add (add_le_add (le_refl (1 : ℝ)) (gated_log_upper Y _ hd))
    (gated_log_upper X _ hdd)).trans_eq ?_
  unfold wedgeUnits
  dsimp only
  simp only [Int.cast_add, show (logScale : ℝ) = 10^12 by norm_num [logScale]]
  ring

private theorem bounded_price_scale (p : Preset) (i : ℕ) (x X m y Y : ℤ)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < D - 2*X) (hm : 0 < 3*m-D) :
    let d := D - 2*X
    let w := wedgeUnits logGridFastUpperUnits X y Y
    let (n,z) := cellFraction logGridFastUpperUnits p i x X m y Y
    (((142 / 15 : ℝ) * kernelMajorant p i x X m y Y * ((w : ℝ)/logScale)) /
      (((d : ℝ)/D)^2*((x : ℝ)/D)*((y : ℝ)/D))) *
      (((X : ℝ)-x)/D) * (((Y : ℝ)-y)/D) = (n : ℝ)/(z : ℝ)/(unit : ℝ) := by
  dsimp only
  have hD := scale_pos.ne'
  have hQ := Q_pos.ne'
  have hL : (logScale : ℝ) ≠ 0 := by norm_num [logScale]
  have hU : (unit : ℝ) ≠ 0 := by norm_num [unit]
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hd' : ((D-2*X : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm' : ((3*m-D : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases hi : i < 2
  · simp only [cellFraction, kernelMajorant, ite_eq_left hi, P57.cellNumerator,
      P57.cellDenominator]
    push_cast at hd' hm' ⊢
    field_simp
  · simp only [cellFraction, kernelMajorant, ite_eq_right hi, polynomialNum, logarithmicDen]
    push_cast at hd' ⊢
    field_simp
    ring

/-- Multiplying the real logarithmic density inside a source rectangle by
the rectangle's area is bounded by the exact integer cell price in the
source's fine-grid scale, in both the centered and bare branches. -/
theorem cell_log_majorant (p : Preset) (i : ℕ) (x X m y Y : ℤ) (u v : ℝ)
    (hx0 : 0 < x) (hy0 : 0 < y) (hd0 : 0 < D - 2*X) (hdd0 : 0 < D - 3*X+y)
    (hm0 : 0 < 3*m-D)
    (hx : (x : ℝ)/D ≤ u) (hX : u ≤ (X : ℝ)/D)
    (hy : (y : ℝ)/D ≤ v) (hY : v ≤ (Y : ℝ)/D) :
    outerDensity (cellKernel p i m) logDensity u v * (((X : ℝ)-x)/D) * (((Y : ℝ)-y)/D) ≤
      ((cellFraction logGridFastUpperUnits p i x X m y Y).1 : ℝ) /
        ((cellFraction logGridFastUpperUnits p i x X m y Y).2 : ℝ) / (unit : ℝ) := by
  let d : ℤ := D-2*X
  let dd : ℤ := D-3*X+y
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx0
  have hyR : 0 < (y : ℝ) := by exact_mod_cast hy0
  have hd : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hdd : 0 < (dd : ℝ) := by exact_mod_cast hdd0
  have hW : 0 ≤ ((X : ℝ)-x)/D := by
    exact div_nonneg (sub_nonneg.mpr ((div_le_div_iff_of_pos_right scale_pos).1 (hx.trans hX)))
      scale_pos.le
  have hH : 0 ≤ ((Y : ℝ)-y)/D := by
    exact div_nonneg (sub_nonneg.mpr ((div_le_div_iff_of_pos_right scale_pos).1 (hy.trans hY)))
      scale_pos.le
  have hcut : (d : ℝ)/D = 1-2*((X : ℝ)/D) := by
    push_cast [d]
    rw [sub_div, div_self scale_pos.ne', mul_div_assoc]
  have hcut' : (dd : ℝ)/D = 1-3*((X : ℝ)/D)+(y : ℝ)/D := by
    push_cast [dd]
    rw [add_div, sub_div, div_self scale_pos.ne', mul_div_assoc]
  have hbnd := outer_density_cell_upper (cellKernel p i m) logDensity
    ((x : ℝ)/D) ((X : ℝ)/D) ((y : ℝ)/D) ((Y : ℝ)/D) u v
    ((d : ℝ)/D) ((dd : ℝ)/D) (kernelMajorant p i x X m y Y)
    ((wedgeUnits logGridFastUpperUnits X y Y : ℝ) / logScale)
    QuadratureGrid.logDensity_mono log_density_nonneg (div_pos hxR scale_pos)
    (div_pos hyR scale_pos) hx hy hX hY (div_pos hd scale_pos)
    (div_pos hdd scale_pos) hcut.le hcut'.le
    (kernel_cell_upper p i x X m y Y u v hm0 hx hX hy hY)
    (wedge_upper X y Y hd0 hdd0)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbnd hW) hH).trans_eq
    (bounded_price_scale p i x X m y Y hx0 hy0 hd0 hm0)

/-- The pointwise majorant at an actual, accepted finite index. -/
theorem accepted_cell_log_majorant (p : Preset) {i k j : ℕ} (h : Accepted p i k j)
    {u v : ℝ} (hz : InCell p i k j u v) :
    let (x,X) := xSlab p i k
    let (y,Y) := modeledYCell p i k j
    let m := midpoint (yBottom p x) (yTop x X)
    let (n,z) := cellFraction logGridFastUpperUnits p i x X m y Y
    outerDensity (cellKernel p i m) logDensity u v *
        (((X : ℝ)-x)/D) * (((Y : ℝ)-y)/D) ≤ (n : ℝ)/(z : ℝ)/(unit : ℝ) := by
  have hm := accepted_margins p h
  unfold InCell at hz
  generalize hS : xSlab p i k = a at hm hz ⊢
  generalize hY : modeledYCell p i k j = b at hm hz ⊢
  obtain ⟨x,X⟩ := a
  obtain ⟨y,Y⟩ := b
  dsimp only at hm hz ⊢
  obtain ⟨hx, hy, hd, hdd, hmid, _⟩ := hm
  simp only [coordinate, Rat.cast_div, Rat.cast_intCast] at hz
  exact cell_log_majorant p i x X _ y Y u v hx hy hd hdd hmid hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

end OddTwin.Certs.Quadrature.P57Grid
