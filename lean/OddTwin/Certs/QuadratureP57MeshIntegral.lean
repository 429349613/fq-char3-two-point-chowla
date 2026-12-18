module

public import OddTwin.Certs.QuadratureP57Pointwise
public import OddTwin.Certs.QuadratureIntegral
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Canonically selected real characteristic-specific mesh

The open horizontal interiors of actual source slabs are disjoint. Outside
their boundary lines, the retained region therefore selects one horizontal
slab and one midpoint independently of which vertical rectangle is used.
Integrating this piecewise mesh is bounded by the sum of source rectangle
prices. This is not an identification of that mesh with the paper's E(q).
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.P57Grid

open MeasureTheory
open scoped BigOperators ENNReal
open OddTwin.Certs.QuadratureGrid (node wedge logDensity)

attribute [local irreducible] actualIndices

private theorem segment_ordered (p : Preset) {i : ℕ} (hi : i < 3) :
    (xSegment p i).1 ≤ (xSegment p i).2 := by
  interval_cases i <;> cases p <;> decide +kernel

private theorem segment_separated (p : Preset) {i i' : ℕ} (hi' : i' < 3) (h : i < i') :
    (xSegment p i).2 ≤ (xSegment p i').1 := by
  interval_cases i' <;> interval_cases i <;> cases p <;> decide +kernel

private theorem xSlab_nodes (p : Preset) (i k : ℕ) :
    xSlab p i k = (node (xSegment p i).1 (xSegment p i).2 NX k,
      node (xSegment p i).1 (xSegment p i).2 NX (k+1)) := by
  cases hs : xSegment p i with
  | mk lo hi => simp only [xSlab, hs, node, Nat.cast_add, Nat.cast_one]

private theorem xSlab_in_segment (p : Preset) {i k : ℕ} (hi : i < 3) (hk : k < NX) :
    (xSegment p i).1 ≤ (xSlab p i k).1 ∧ (xSlab p i k).2 ≤ (xSegment p i).2 := by
  rw [xSlab_nodes]
  have hn : 0 < NX := by decide
  obtain ⟨h0, hN⟩ := QuadratureGrid.node_endpoints (xSegment p i).1 (xSegment p i).2 hn
  have hm := QuadratureGrid.node_monotone (segment_ordered p hi) hn
  exact ⟨by simpa only [h0] using hm (Nat.zero_le k),
    by simpa only [hN] using hm (Nat.succ_le_of_lt hk)⟩

private theorem xSlab_separated_same (p : Preset) {i k k' : ℕ} (hi : i < 3) (hk : k < k') :
    (xSlab p i k).2 ≤ (xSlab p i k').1 := by
  rw [xSlab_nodes, xSlab_nodes]
  exact QuadratureGrid.node_monotone (segment_ordered p hi) (by decide : 0 < NX)
    (Nat.succ_le_of_lt hk)

private theorem xSlab_separated (p : Preset) {i i' k k' : ℕ}
    (hi' : i' < 3) (h : i < i') (hk : k < NX) (hk' : k' < NX) :
    (xSlab p i k).2 ≤ (xSlab p i' k').1 :=
  (xSlab_in_segment p (h.trans hi') hk).2.trans
    ((segment_separated p hi' h).trans (xSlab_in_segment p hi' hk').1)

theorem real_coordinate_strictMono : StrictMono (fun x : ℤ => (coordinate x : ℝ)) := by
  intro a b h
  apply Rat.cast_lt.mpr
  rw [coordinate_agrees, coordinate_agrees]
  exact QuadratureGrid.coordinate_strictMono h

/-- The open interior of a valid actual horizontal slab. -/
def OpenSlab (p : Preset) (s : ℕ × ℕ) (u : ℝ) : Prop :=
  s.1 < 3 ∧ s.2 < NX ∧
    (coordinate (xSlab p s.1 s.2).1 : ℝ) < u ∧
    u < (coordinate (xSlab p s.1 s.2).2 : ℝ)

/-- Two different actual x-slabs cannot contain the same point in their
open interiors, either across strip boundaries or inside one strip. -/
theorem openSlab_unique (p : Preset) {s t : ℕ × ℕ} {u : ℝ}
    (hs : OpenSlab p s u) (ht : OpenSlab p t u) : s = t := by
  obtain ⟨i,k⟩ := s
  obtain ⟨i',k'⟩ := t
  rcases hs with ⟨hi, hk, hx, hX⟩
  rcases ht with ⟨hi', hk', hx', hX'⟩
  rcases lt_trichotomy i i' with h | rfl | h
  · have ho := real_coordinate_strictMono.monotone (xSlab_separated p hi' h hk hk')
    exact (lt_irrefl u ((hX.trans_le ho).trans hx')).elim
  · rcases lt_trichotomy k k' with h | rfl | h
    · have ho := real_coordinate_strictMono.monotone (xSlab_separated_same p hi h)
      exact (lt_irrefl u ((hX.trans_le ho).trans hx')).elim
    · rfl
    · have ho := real_coordinate_strictMono.monotone (xSlab_separated_same p hi h)
      exact (lt_irrefl u ((hX'.trans_le ho).trans hx)).elim
  · have ho := real_coordinate_strictMono.monotone (xSlab_separated p hi h hk' hk)
    exact (lt_irrefl u ((hX'.trans_le ho).trans hx)).elim

/-- Choose the unique open slab if one exists. The default can matter only
away from the open-slab cover; its value on retained boundary lines is immaterial. -/
noncomputable def selectedSlab (p : Preset) (u : ℝ) : ℕ × ℕ := by
  classical
  exact if h : ∃ s, OpenSlab p s u then Classical.choose h else (2,0)

theorem selectedSlab_eq (p : Preset) {s : ℕ × ℕ} {u : ℝ} (h : OpenSlab p s u) :
    selectedSlab p u = s := by
  classical
  have he : ∃ z, OpenSlab p z u := ⟨s, h⟩
  unfold selectedSlab
  rw [dite_eq_left he]
  exact openSlab_unique p (Classical.choose_spec he) h

/-- The a.e. source rectangle and its actual selected horizontal slab. -/
theorem selected_rectangle_ae (p : Preset) :
    ∀ᵐ z : ℝ × ℝ ∂volume, Retained p z.1 z.2 →
      ∃ i k j, (i,k,j) ∈ actualIndices p ∧ selectedSlab p z.1 = (i,k) ∧
        InCell p i k j z.1 z.2 := by
  filter_upwards [actual_grid_cover_ae p] with z h
  intro hr
  obtain ⟨i,k,j,hm,_,_,hx,hX,hy,hY⟩ := h hr
  have hv := mem_actualIndices.mp hm
  exact ⟨i,k,j,hm,selectedSlab_eq p ⟨hv.1,hv.2.1,hx,hX⟩,
    hx.le,hX.le,hy.le,hY.le⟩

/-- Source row midpoint as a function of its horizontal slab index. -/
def rowMidpoint (p : Preset) (s : ℕ × ℕ) : ℤ :=
  let (x,X) := xSlab p s.1 s.2
  midpoint (yBottom p x) (yTop x X)

/-- The actual mesh density: select an x-slab first, then use its own
centered or bare kernel throughout that horizontal slab. -/
noncomputable def meshDensity (p : Preset) (z : ℝ × ℝ) : ℝ≥0∞ :=
  let s := selectedSlab p z.1
  ENNReal.ofReal (outerDensity (cellKernel p s.1 (rowMidpoint p s)) logDensity z.1 z.2)

/-- The retained post-breach wedge in the plane. -/
def retainedSet (p : Preset) : Set (ℝ × ℝ) := {z | Retained p z.1 z.2}

private theorem retained_iff_closed (p : Preset) (u v : ℝ) :
    Retained p u v ↔ wedge (alpha p : ℝ) u ≤ v ∧ v ≤ 4*u-1 ∧ v ≤ (3-2*u)/5 ∧
      ¬ (9 < 14*u+8*v ∧ 3 < u+6*v) := by
  constructor
  · intro h
    refine ⟨h.lower,h.left,h.right,?_⟩
    by_cases hu : 3/8 ≤ u
    · exact h.notDeleted rfl hu
    · intro hcut
      linarith only [h.right, hcut.1, lt_of_not_ge hu]
  · rintro ⟨hl, hL, hR, hc⟩
    exact ⟨hl, hL, hR, fun _ _ => hc⟩

theorem retainedSet_measurable (p : Preset) : MeasurableSet (retainedSet p) := by
  let A : Set (ℝ × ℝ) := {z | wedge (alpha p : ℝ) z.1 ≤ z.2}
  let B : Set (ℝ × ℝ) := {z | z.2 ≤ 4*z.1-1}
  let C : Set (ℝ × ℝ) := {z | z.2 ≤ (3-2*z.1)/5}
  let L : Set (ℝ × ℝ) := {z | 9 < 14*z.1+8*z.2}
  let R : Set (ℝ × ℝ) := {z | 3 < z.1+6*z.2}
  have hA : IsClosed A := by
    apply isClosed_le _ continuous_snd
    change Continuous (fun z : ℝ × ℝ => z.1 + (alpha p : ℝ) * (1-2*z.1))
    fun_prop
  have hB : IsClosed B := isClosed_le continuous_snd (by fun_prop)
  have hC : IsClosed C := isClosed_le continuous_snd (by fun_prop)
  have hL : IsOpen L := isOpen_lt continuous_const (by fun_prop)
  have hR : IsOpen R := isOpen_lt continuous_const (by fun_prop)
  have h : retainedSet p = A ∩ (B ∩ (C ∩ (L ∩ R)ᶜ)) := by
    ext z
    exact retained_iff_closed p z.1 z.2
  rw [h]
  exact (hA.inter (hB.inter (hC.inter (hL.inter hR).isClosed_compl))).measurableSet

def rectangleXLo (p : Preset) (r : CellIndex) : ℝ := coordinate (xSlab p r.1 r.2.1).1
def rectangleXHi (p : Preset) (r : CellIndex) : ℝ := coordinate (xSlab p r.1 r.2.1).2
def rectangleYLo (p : Preset) (r : CellIndex) : ℝ := coordinate (modeledYCell p r.1 r.2.1 r.2.2).1
def rectangleYHi (p : Preset) (r : CellIndex) : ℝ := coordinate (modeledYCell p r.1 r.2.1 r.2.2).2

noncomputable def rectangleArea (p : Preset) (r : CellIndex) : ℝ :=
  (rectangleXHi p r - rectangleXLo p r) * (rectangleYHi p r - rectangleYLo p r)

private theorem rectangle_widths_pos (p : Preset) {r : CellIndex} (hr : r ∈ actualIndices p) :
    0 < rectangleXHi p r - rectangleXLo p r ∧ 0 < rectangleYHi p r - rectangleYLo p r := by
  obtain ⟨i,k,j⟩ := r
  have h := mem_actualIndices.mp hr
  exact ⟨sub_pos.mpr (real_coordinate_strictMono h.2.2.2.1),
    sub_pos.mpr (real_coordinate_strictMono h.2.2.2.2.2)⟩

theorem rectangleArea_pos (p : Preset) {r : CellIndex} (hr : r ∈ actualIndices p) :
    0 < rectangleArea p r := by
  obtain ⟨hx, hy⟩ := rectangle_widths_pos p hr
  exact mul_pos hx hy

/-- Decode the unrounded source fraction at one actual rectangle. -/
def rectangleFraction (p : Preset) (r : CellIndex) : ℤ × ℤ :=
  let (x,X) := xSlab p r.1 r.2.1
  let (y,Y) := modeledYCell p r.1 r.2.1 r.2.2
  cellFraction logGridFastUpperUnits p r.1 x X (rowMidpoint p (r.1,r.2.1)) y Y

/-- Price in ordinary units, with the source fine-grid factor removed. -/
noncomputable def rectanglePrice (p : Preset) (r : CellIndex) : ℝ :=
  ((rectangleFraction p r).1 : ℝ) / ((rectangleFraction p r).2 : ℝ) / (unit : ℝ)

/-- The exact real price of a selected source cell majorizes its density
times area, in the real computed mesh. -/
theorem mesh_real_density_area_le_price (p : Preset) {i k j : ℕ} {z : ℝ × ℝ}
    (hr : (i,k,j) ∈ actualIndices p) (hz : InCell p i k j z.1 z.2) :
    outerDensity (cellKernel p i (rowMidpoint p (i,k))) logDensity z.1 z.2 *
        rectangleArea p (i,k,j) ≤ rectanglePrice p (i,k,j) := by
  have h := accepted_cell_log_majorant p (mem_actualIndices.mp hr) hz
  simpa only [rowMidpoint, rectangleArea, rectanglePrice, rectangleFraction, rectangleXLo,
    rectangleXHi, rectangleYLo, rectangleYHi, coordinate, Rat.cast_div, Rat.cast_intCast,
    ← sub_div, ← mul_assoc] using h

private theorem mesh_density_le (p : Preset) {i k j : ℕ} {z : ℝ × ℝ}
    (hr : (i,k,j) ∈ actualIndices p) (hs : selectedSlab p z.1 = (i,k))
    (hz : InCell p i k j z.1 z.2) :
    meshDensity p z ≤ ENNReal.ofReal (rectanglePrice p (i,k,j) / rectangleArea p (i,k,j)) := by
  unfold meshDensity
  rw [hs]
  dsimp only
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (rectangleArea_pos p hr)).mpr ?_)
  exact mesh_real_density_area_le_price p hr hz

/-- The genuine selected p5/p7 mesh lower Lebesgue integral is bounded by
the finite sum of exact rectangle prices. The A1 remainder is separate. -/
theorem lintegral_mesh_le_rectangle_prices (p : Preset) :
    (∫⁻ z in retainedSet p, meshDensity p z ∂volume) ≤
      ∑ r ∈ actualIndices p, ENNReal.ofReal (rectanglePrice p r) := by
  let upper (r : CellIndex) := ENNReal.ofReal (rectanglePrice p r / rectangleArea p r)
  refine (lintegral_le_finite_rectangular_witness_sum (actualIndices p)
    (retainedSet p) (retainedSet_measurable p)
    (rectangleXLo p) (rectangleXHi p) (rectangleYLo p) (rectangleYHi p) upper
    (meshDensity p) ?_).trans ?_
  · filter_upwards [selected_rectangle_ae p] with z h
    intro hz
    obtain ⟨i,k,j,hr,hs,hc⟩ := h hz
    exact ⟨(i,k,j), hr, ⟨⟨hc.1,hc.2.1⟩,hc.2.2⟩, mesh_density_le p hr hs hc⟩
  · apply le_of_eq
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hx, _⟩ := rectangle_widths_pos p hr
    have ha := rectangleArea_pos p hr
    rw [← ENNReal.ofReal_mul hx.le]
    change ENNReal.ofReal (rectangleArea p r) *
      ENNReal.ofReal (rectanglePrice p r / rectangleArea p r) = _
    rw [← ENNReal.ofReal_mul ha.le, mul_comm (rectangleArea p r), div_mul_cancel₀ _ ha.ne']

end OddTwin.Certs.Quadrature.P57Grid
