module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Eight-box and quadrature arithmetic

The eight cell bounds are recomputed from the exact rational formula in
Proposition 4.2, including the two cells deleted at zero cost. These theorems
do not assert the analytic comparison between the cell costs and prime counts.
-/

@[expose] public section

namespace OddTwin.Certs

/-- The Buchstab envelope constant used in the paper. -/
def buchstabEnvelopeConstant : ℚ := 71 / 125

/-- The four intervals of the eight-box proof, in thousandths. -/
def eightBoxKnots : List ℚ := [240 / 1000, 309 / 1000, 400 / 1000, 455 / 1000, 475 / 1000]

/-- The one-variable antiderivative used to evaluate the cell kernel. -/
def eightBoxPrimitive (x : ℚ) : ℚ :=
  let c : ℚ := 425 / 1000
  (x - c) * |x - c| / 2

/-- The elementary density envelope for one of the two cell coordinates. -/
def eightBoxDensity (t d : ℚ) : ℚ := max (1 / t) (buchstabEnvelopeConstant / d)

/-- The two exact zero-cost cell tests from Proposition 4.2. -/
def eightBoxDeleted (a b l e : ℚ) : Prop :=
  let dY := min (1 - 2 * b) ((1 + a) / 4) - 1 / 10000
  e ≤ dY ∨
    (17 ≤ 50 * l ∧ 0 < 2 * a + 3 * l - 2 ∧ 0 < 4 * a + 3 * l - 3 ∧
      0 < 9 * a + 2 * l - 5 ∧ 0 < 1 - 3 * b + 2 * l)

instance (a b l e : ℚ) : Decidable (eightBoxDeleted a b l e) := by
  unfold eightBoxDeleted
  infer_instance

/-- One oriented box cost, with the diagonal box counted at half weight. -/
def eightBoxCost (i j : ℕ) : ℚ :=
  let a := eightBoxKnots[i]?.getD 0
  let b := eightBoxKnots[i + 1]?.getD 0
  let l := eightBoxKnots[j]?.getD 0
  let e := eightBoxKnots[j + 1]?.getD 0
  if eightBoxDeleted a b l e then 0 else
    let dY := min (1 - 2 * b) ((1 + a) / 4) - 1 / 10000
    let R := min ((1 - 2 * e) / 6) (199 / 100 * dY)
    let dX := min l (1 - 2 * e - 2 * R) - 1 / 10000
    (eightBoxPrimitive b - eightBoxPrimitive a) *
      (eightBoxPrimitive e - eightBoxPrimitive l) *
      eightBoxDensity a dX * eightBoxDensity (1 - b) dX * eightBoxDensity l dY *
      (2 / R) * (if i = j then 1 / 2 else 1)

/-- The exact margins needed to apply the box argument. -/
def eightBoxParametersOK (i j : ℕ) : Prop :=
  let a := eightBoxKnots[i]?.getD 0
  let b := eightBoxKnots[i + 1]?.getD 0
  let l := eightBoxKnots[j]?.getD 0
  let e := eightBoxKnots[j + 1]?.getD 0
  let dY := min (1 - 2 * b) ((1 + a) / 4) - 1 / 10000
  let R := min ((1 - 2 * e) / 6) (199 / 100 * dY)
  let dX := min l (1 - 2 * e - 2 * R) - 1 / 10000
  eightBoxDeleted a b l e ∨ (0 < dY ∧ 0 < R ∧ R < 2 * dY ∧ 0 < dX ∧ dX < l ∧ dX + 2 * (e + R) < 1)

instance (i j : ℕ) : Decidable (eightBoxParametersOK i j) := by
  unfold eightBoxParametersOK
  infer_instance

/-- Each ordered box is either deleted or satisfies every arithmetic margin of the bound. -/
theorem eight_box_parameters_ok :
    ((List.range 4).all fun i ↦ (List.range (i + 1)).all fun j ↦
      decide (eightBoxParametersOK i j)) = true := by
  norm_num [eightBoxParametersOK, eightBoxDeleted, eightBoxKnots, List.range_succ, min_def]

/-- For each ordered cell, round its upper bound towards positive infinity in millionths. -/
def eightBoxCostUnits : List ℤ :=
  (List.range 4).flatMap fun i ↦ (List.range (i + 1)).map fun j ↦
    ⌈(1000000 : ℚ) * eightBoxCost i j⌉

/-- Exact recomputation of the eight nonzero entries, including the two zero entries. -/
theorem eight_box_cost_units :
    eightBoxCostUnits = [0, 66817, 72627, 9303, 33704, 22021, 16653, 63708, 83246, 0] := by
  norm_num [eightBoxCostUnits, eightBoxCost, eightBoxKnots, eightBoxDeleted,
    eightBoxPrimitive, eightBoxDensity, buchstabEnvelopeConstant, List.range_succ, min_def, max_def]

/-- The oriented costs from Proposition 4.2 sum to 368079 millionths. -/
theorem eight_box_cost_sum : eightBoxCostUnits.sum = 368079 := by
  rw [eight_box_cost_units]
  decide

/-- Removing both oriented costs from 1 leaves the claimed rational lower coefficient. -/
theorem eight_box_lower_coefficient :
    1 - (2 * eightBoxCostUnits.sum : ℚ) / 1000000 = 263842 / 1000000 ∧
      (1 / 6 : ℚ) < 263842 / 1000000 := by
  rw [eight_box_cost_sum]
  norm_num

/-- The finite-layer algebra in Proposition 4.4 gives the stated continuum coefficient. -/
theorem stratified_square_rational_coefficient (A t : ℚ) (hA : A ≠ 0) (ht : t ≠ 0) :
    let H := A / (2 * t)
    buchstabEnvelopeConstant / (H * (A - t * H)) =
      (4 * t) * buchstabEnvelopeConstant / A^2 := by
  dsimp [buchstabEnvelopeConstant]
  have hhalf : A - t * (A / (2 * t)) = A / 2 := by field_simp; ring
  rw [hhalf]
  field_simp
  ring

/-- The endpoint algebra for the ordered union integral in (4.3). -/
theorem ordered_union_antiderivative (d : ℚ) :
    d * (d / 5) - 2 * (d / 5)^2 = (3 / 25) * d^2 := by ring

/-- The improved two-orientation prefactor in (4.3). -/
theorem ordered_union_rational_prefactor (d : ℚ) (hd : d ≠ 0) :
    2 * buchstabEnvelopeConstant / (d * (d / 5) - 2 * (d / 5)^2) =
      142 / (15 * d^2) := by
  rw [ordered_union_antiderivative]
  unfold buchstabEnvelopeConstant
  field_simp
  ring

/-- The geometric inequalities used to sharpen the envelope hold throughout the residual triangle. -/
theorem ordered_union_geometry (u v : ℚ)
    (_hu : 1 / 3 ≤ u) (huv : u ≤ v) (_hleft : v ≤ 4 * u - 1) (hright : 5 * v + 2 * u ≤ 3) :
    let d := 1 - 2 * u
    let d' := 1 - 3 * u + v
    1 / 8 < d ∧ d ≤ d' ∧ 3 * d ≥ u ∧ v ≤ 3 * d ∧
      4 * u + 3 * v ≤ 3 ∧ 4 * d ≥ 1 - v ∧ u + 2 * d / 5 < 1 / 2 ∧ v - d < u := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The characteristic-specific deletion slope of Table 2. -/
def wedgeAlpha (p : ℚ) : ℚ := p / (p^2 - p + 1)

/-- The exact wedge slopes listed in Table 2. -/
theorem wedge_alpha_table :
    [5, 7, 11, 13, 17, 19, 23, 29, 43].map wedgeAlpha =
      [5 / 21, 7 / 43, 11 / 111, 13 / 157, 17 / 273, 19 / 343, 23 / 507, 29 / 813, 43 / 1807] := by
  norm_num [wedgeAlpha]

/-- Crossing the left edge of the residual triangle yields the stated lower vertices for 5 and 7. -/
theorem wedge_alpha_vertices :
    (1 + wedgeAlpha 5) / (3 + 2 * wedgeAlpha 5) = 26 / 73 ∧
    (1 + wedgeAlpha 7) / (3 + 2 * wedgeAlpha 7) = 50 / 143 ∧
    (3 / 8 : ℚ) < 31 / 73 ∧ (3 / 8 : ℚ) < 57 / 143 := by
  norm_num [wedgeAlpha]


open Finset

private lemma log_atanh_scaled_upper (w : ℝ) (hw : 0 ≤ w) (hw₁ : w < 1) (n : ℕ) :
    Real.log ((1 + w) / (1 - w)) ≤
      (∑ i ∈ range n, 2 * w^(2*i+1) / (2*i+1)) +
        2 * w^(2*n+1) / ((2*n+1) * (1 - w^2)) := by
  let f : ℕ → ℝ := fun i ↦ 2 * w ^ (2 * i + 1) / (2 * i + 1)
  let g : ℕ → ℝ := fun i ↦ (2 * w ^ (2 * n + 1) / (2 * n + 1)) * (w ^ 2) ^ i
  have hf : HasSum f (Real.log ((1 + w) / (1 - w))) := by
    have hs := Real.hasSum_log_sub_log_of_abs_lt_one (show |w| < 1 by rwa [abs_of_nonneg hw])
    rw [← Real.log_div (by positivity : 1 + w ≠ 0) (by linarith : 1 - w ≠ 0)] at hs
    convert hs using 1
    ext i
    dsimp [f]
    ring
  have hq : |w^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hw₁.le)]
  have hg : Summable g := (summable_geometric_of_abs_lt_one hq).mul_left _
  have htail : ∀ i : ℕ, f (i + n) ≤ g i := by
    intro i
    have hexp : 2 * (i + n) + 1 = (2 * n + 1) + 2 * i := by omega
    dsimp only [f, g]
    rw [hexp, pow_add, pow_mul]
    rw [div_mul_eq_mul_div, mul_assoc]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith
  have hts := (summable_nat_add_iff n).2 hf.summable
  have hsum := hts.tsum_le_tsum htail hg
  have htsum : ∑' i, g i = 2 * w^(2*n+1) / ((2*n+1) * (1-w^2)) := by
    simp only [g, tsum_mul_left, tsum_geometric_of_abs_lt_one hq]
    rw [← div_eq_mul_inv, div_div]
  rw [htsum] at hsum
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add n]
  exact add_le_add le_rfl hsum

/-- The rational upper bound from summing the first twenty terms and a geometric tail. -/
def atanhLogUpper (x : ℚ) : ℚ :=
  let w := (x - 1) / (x + 1)
  (∑ i ∈ Finset.range 20, 2 * w^(2*i+1) / (2*i+1)) +
    2 * w^41 / (41 * (1 - w^2))

/-- The exact rational upper bound used in the logarithmic quadrature. -/
theorem log_le_atanh_upper (x : ℚ) (hx : 1 ≤ x) :
    Real.log (x : ℝ) ≤ (atanhLogUpper x : ℝ) := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  let w : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hpos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hx') hpos.le
  have hw₁ : w < 1 := by exact (div_lt_one hpos).2 (by linarith)
  have hratio : (1 + w) / (1 - w) = (x : ℝ) := by
    have hd : 1 - w ≠ 0 := by linarith
    rw [div_eq_iff hd]
    dsimp [w]
    field_simp
    ring
  have h := log_atanh_scaled_upper w hw hw₁ 20
  rw [hratio] at h
  unfold atanhLogUpper
  push_cast
  norm_num [w] at h
  exact h

/-- Extending a logarithmic upper bound at a positive reference point by the tangent line. -/
theorem log_upper_tangent (a x B : ℝ) (ha : 0 < a) (hx : 0 < x) (hB : Real.log a ≤ B) :
    Real.log x ≤ B + (x - a) / a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne', sub_div, div_self ha.ne'] at *
  linarith

/-- The affine form of the symmetric kernel on a single knot rectangle. -/
def bilinearCellKernel (a b c d : ℚ) (u v : ℚ) : ℚ := a * u * v + b * u + c * v + d

private theorem abs_bilinear_of_unit_coords (a b c d x X y Y s t M : ℚ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h00 : |bilinearCellKernel a b c d x y| ≤ M)
    (h01 : |bilinearCellKernel a b c d x Y| ≤ M)
    (h10 : |bilinearCellKernel a b c d X y| ≤ M)
    (h11 : |bilinearCellKernel a b c d X Y| ≤ M) :
    |bilinearCellKernel a b c d ((1 - s) * x + s * X) ((1 - t) * y + t * Y)| ≤ M := by
  let w00 := (1 - s) * (1 - t)
  let w01 := (1 - s) * t
  let w10 := s * (1 - t)
  let w11 := s * t
  have h00w : 0 ≤ w00 := mul_nonneg (by linarith) (by linarith)
  have h01w : 0 ≤ w01 := mul_nonneg (by linarith) ht₀
  have h10w : 0 ≤ w10 := mul_nonneg hs₀ (by linarith)
  have h11w : 0 ≤ w11 := mul_nonneg hs₀ ht₀
  have hid : bilinearCellKernel a b c d ((1 - s) * x + s * X) ((1 - t) * y + t * Y) =
      w00 * bilinearCellKernel a b c d x y + w01 * bilinearCellKernel a b c d x Y +
        w10 * bilinearCellKernel a b c d X y + w11 * bilinearCellKernel a b c d X Y := by
    dsimp [w00, w01, w10, w11, bilinearCellKernel]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h11w]
  have hC := (abs_add_le
    (w00 * bilinearCellKernel a b c d x y + w01 * bilinearCellKernel a b c d x Y)
    (w10 * bilinearCellKernel a b c d X y))
  have hB := abs_add_le (w00 * bilinearCellKernel a b c d x y) (w01 * bilinearCellKernel a b c d x Y)
  rw [abs_mul (w10), abs_of_nonneg h10w] at hC
  rw [abs_mul (w00), abs_of_nonneg h00w, abs_mul (w01), abs_of_nonneg h01w] at hB
  have hr (f w : ℚ) (h : |f| ≤ M) (hw : 0 ≤ w) := mul_le_mul_of_nonneg_left h hw
  have hweights : w00 * M + w01 * M + w10 * M + w11 * M = M := by
    dsimp [w00, w01, w10, w11]
    ring
  linarith [hr _ _ h00 h00w, hr _ _ h01 h01w, hr _ _ h10 h10w, hr _ _ h11 h11w, hB, hC]

/-- The maximum of the absolute value of a bilinear kernel on a knot cell is bounded by its corners. -/
theorem bilinear_cell_abs_upper (a b c d x X y Y u v : ℚ)
    (hx : x ≤ u) (hX : u ≤ X) (hy : y ≤ v) (hY : v ≤ Y) :
    |bilinearCellKernel a b c d u v| ≤
      max (max |bilinearCellKernel a b c d x y| |bilinearCellKernel a b c d x Y|)
        (max |bilinearCellKernel a b c d X y| |bilinearCellKernel a b c d X Y|) := by
  have hcoord (l z r : ℚ) (hl : l ≤ z) (hr : z ≤ r) :
      ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) * l + t * r := by
    rcases lt_or_eq_of_le (hl.trans hr) with h | h
    · have hp : 0 < r - l := by linarith
      refine ⟨(z - l) / (r - l), div_nonneg (by linarith) hp.le, ?_, ?_⟩
      · apply (div_le_one hp).mpr
        linarith
      · field_simp
        ring
    · have he : z = l := by linarith
      exact ⟨0, le_rfl, by norm_num, by simp [he]⟩
  obtain ⟨s, hs₀, hs₁, hu⟩ := hcoord x u X hx hX
  obtain ⟨t, ht₀, ht₁, hv⟩ := hcoord y v Y hy hY
  rw [hu, hv]
  exact abs_bilinear_of_unit_coords a b c d x X y Y s t _ hs₀ hs₁ ht₀ ht₁
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

end OddTwin.Certs
