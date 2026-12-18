module

public import OddTwin.Certs.QuadratureUniversalIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Positivity of actual universal quadrature cells

Membership in the modeled rectangle enumeration gives positive integer
widths and denominators. The proof covers every accepted cell and does
not assume its overlap with the retained region has positive measure.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalBridge

open OddTwin.Certs.QuadratureGrid UniversalPolynomialGrid MeasureTheory
open scoped ENNReal

attribute [local irreducible] actualSlabIndices actualRectangleIndices

/-- The geometric coordinate scale is exactly the integer model's D. -/
theorem coordinate_eq_int_div_D (z : ℤ) :
    coordinate z = (z : ℚ) / (D : ℚ) := by
  rw [coordinate, D_agrees]

/-- Coordinate normalization over the reals used by the pointwise majorant. -/
theorem coordinate_real_eq_int_div_D (z : ℤ) :
    (coordinate z : ℝ) = (z : ℝ) / (D : ℝ) := by
  rw [coordinate_eq_int_div_D]
  push_cast
  rfl

/-- All valid modeled slabs lie in the enclosing rational range, with at
most a single outward grid step at each end. -/
theorem validSlab_coordinate_range {i k : ℕ} (h : ValidSlab i k) :
    1 / 3 - step < coordinate (xSlab i k).1 ∧
      coordinate (xSlab i k).2 < 3 / 7 + step := by
  rcases h with ⟨hi, hk⟩ | ⟨rfl, hk⟩
  · rw [xSlab_agrees_low hi]
    have hlow : 1 / 3 ≤ exactKnot i := by
      unfold exactKnot
      exact le_add_of_nonneg_right (by positivity)
    have hhigh : exactKnot (i + 1) ≤ 3 / 8 := by
      have hii : ((i + 1 : ℕ) : ℚ) ≤ 12 := by exact_mod_cast (Nat.succ_le_of_lt hi)
      unfold exactKnot
      linarith
    have hstep : exactKnot i ≤ exactKnot (i + 1) := by
      unfold exactKnot
      push_cast
      linarith
    obtain ⟨hL, _⟩ := rounded_node_bounds hstep (by decide : 0 < 64) hk.le
    obtain ⟨_, hH⟩ := rounded_node_bounds hstep (by decide : 0 < 64) (Nat.succ_le_of_lt hk)
    exact ⟨by linarith, by linarith⟩
  · rw [xSlab_agrees_high]
    have hstep : (3 : ℚ) / 8 ≤ 3 / 7 := by norm_num
    obtain ⟨hL, _⟩ := rounded_node_bounds hstep (by decide : 0 < 768) hk.le
    obtain ⟨_, hH⟩ := rounded_node_bounds hstep (by decide : 0 < 768) (Nat.succ_le_of_lt hk)
    exact ⟨by linarith, hH⟩

private theorem mem_insertNode_iff {z w : ℤ} {ys : List ℤ} :
    w ∈ insertNode z ys ↔ w = z ∨ w ∈ ys := by
  induction ys with
  | nil => simp [insertNode]
  | cons y ys ih =>
    by_cases hy : z ≤ y
    · simp [insertNode, hy]
    · simp [insertNode, hy, ih, or_left_comm]

private theorem fold_insertNode_bounded
    (P : ℤ → Prop) (split ys : List ℤ)
    (hs : ∀ z ∈ split, P z) (hy : ∀ z ∈ ys, P z) :
    ∀ z ∈ split.foldl (fun zs z => insertNode z zs) ys, P z := by
  induction split generalizing ys with
  | nil => simpa using hy
  | cons w ws ih =>
    apply ih (insertNode w ys) (fun z hz => hs z (List.mem_cons_of_mem w hz))
    intro z hz
    rcases mem_insertNode_iff.mp hz with rfl | hz
    · exact hs z List.mem_cons_self
    · exact hy z hz

/-- Inserted knots are interior, and every uniform model node lies
between the same two strip ends. -/
theorem yNodes_mem_bounds {x top z : ℤ} (hxt : x ≤ top) (hz : z ∈ yNodes x top) :
    x ≤ z ∧ z ≤ top := by
  unfold yNodes at hz
  refine fold_insertNode_bounded (fun w => x ≤ w ∧ w ≤ top) _ _ ?_ ?_ z hz
  · intro w hw
    have h := of_decide_eq_true (List.mem_filter.mp hw).2
    exact ⟨h.1.le, h.2.le⟩
  · intro w hw
    change w ∈ (((List.range 193).flatMap fun j : ℕ => [(j : ℤ)]).map
      (fun j : ℤ => x + (top - x) * j / 192)) at hw
    rw [← List.map_eq_flatMap, List.map_map] at hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj' : j ≤ 192 := Nat.le_of_lt_succ (List.mem_range.mp hj)
    obtain ⟨h0, h192⟩ := node_endpoints x top (by decide : 0 < 192)
    have hmono := node_monotone hxt (by decide : 0 < 192)
    change x ≤ node x top 192 j ∧ node x top 192 j ≤ top
    exact ⟨by simpa only [h0] using hmono (Nat.zero_le j),
      by simpa only [h192] using hmono hj'⟩

/-- A modeled cell comes from a nonempty slab and an increasing pair of
consecutive vertical nodes. Both members are inside the vertical strip. -/
theorem slabCells_integer_bounds {i k : ℕ} {y Y : ℤ}
    (h : (y, Y) ∈ slabCells i k) :
    let x := (xSlab i k).1
    let X := (xSlab i k).2
    x < X ∧ x ≤ y ∧ y < Y ∧ Y ≤ yTop x X := by
  unfold slabCells at h
  generalize hSlab : xSlab i k = pair at h ⊢
  obtain ⟨x, X⟩ := pair
  dsimp only at h ⊢
  by_cases hbad : yTop x X ≤ x ∨ X ≤ x
  · simp [hbad] at h
  · rw [ite_eq_right hbad] at h
    have hxt : x < yTop x X := lt_of_not_ge (fun hn => hbad (Or.inl hn))
    have hxX : x < X := lt_of_not_ge (fun hn => hbad (Or.inr hn))
    obtain ⟨hzip, hb⟩ := List.mem_filter.mp h
    obtain ⟨hymem, hYmem⟩ := List.of_mem_zip hzip
    exact ⟨hxX, (yNodes_mem_bounds hxt.le hymem).1, of_decide_eq_true hb,
      (yNodes_mem_bounds hxt.le (List.mem_of_mem_tail hYmem)).2⟩

private theorem dLower_integer_scaled (X : ℤ) :
    dLower X = (↑(D - 2 * X : ℤ) : ℚ) / (D : ℚ) := by
  rw [dLower, coordinate_eq_int_div_D]
  push_cast
  have hD : (D : ℚ) ≠ 0 := by norm_num [D]
  field_simp [hD]

private theorem dPrimeLower_integer_scaled (X y : ℤ) :
    dPrimeLower X y = (↑(D - 3 * X + y : ℤ) : ℚ) / (D : ℚ) := by
  rw [dPrimeLower, coordinate_eq_int_div_D, coordinate_eq_int_div_D]
  push_cast
  have hD : (D : ℚ) ≠ 0 := by norm_num [D]
  field_simp [hD]

private theorem int_pos_of_scaled_pos {z : ℤ} (h : 0 < (z : ℚ) / (D : ℚ)) : 0 < z := by
  have hD : 0 < (D : ℚ) := by norm_num [D]
  have hz := (div_pos_iff_of_pos_right hD).mp h
  exact_mod_cast hz

/-- Every finite index supplies all four integer denominator margins and
both positive integer widths for the polynomial and logarithmic sums. -/
theorem actualRectangle_integer_positivity {r : ActualRectangleIndex}
    (hr : r ∈ actualRectangleIndices) :
    let x := (xSlab r.1.1 r.1.2).1
    let X := (xSlab r.1.1 r.1.2).2
    let y := r.2.1
    let Y := r.2.2
    0 < x ∧ 0 < y ∧ 0 < D - 2 * X ∧ 0 < D - 3 * X + y ∧
      0 < X - x ∧ 0 < Y - y := by
  obtain ⟨⟨i, k⟩, y, Y⟩ := r
  obtain ⟨hslab, hcell⟩ := (mem_actualRectangleIndices (i := i) (k := k) (y := y) (Y := Y)).mp hr
  obtain ⟨hxX, hxy, hyY, _⟩ := slabCells_integer_bounds hcell
  obtain ⟨hxL, hXH⟩ := validSlab_coordinate_range hslab
  have hxy' : verticalLo 0 (xSlab i k).1 ≤ y := by simpa only [yBottom_agrees] using hxy
  obtain ⟨hx, hy, hd, hdd⟩ := cell_denominators_from_margins (a := 0) (by norm_num)
    hxX.le hxL.le hXH.le hxy'
  rw [coordinate_eq_int_div_D] at hx hy
  rw [dLower_integer_scaled] at hd
  rw [dPrimeLower_integer_scaled] at hdd
  exact ⟨int_pos_of_scaled_pos hx, int_pos_of_scaled_pos hy, int_pos_of_scaled_pos hd,
    int_pos_of_scaled_pos hdd, sub_pos.mpr hxX, sub_pos.mpr hyY⟩

/-- For a matching branch, the real point satisfies the normalized
rectangle inequalities required by the explicit cell majorants. -/
theorem ActualRectangleMatches.scaled_bounds {r : ActualRectangleIndex} {j : ℕ} {p : ℝ × ℝ}
    (h : ActualRectangleMatches r j p) :
    ((xSlab r.1.1 r.1.2).1 : ℝ) / (D : ℝ) ≤ p.1 ∧
      p.1 ≤ ((xSlab r.1.1 r.1.2).2 : ℝ) / (D : ℝ) ∧
      (r.2.1 : ℝ) / (D : ℝ) ≤ p.2 ∧ p.2 ≤ (r.2.2 : ℝ) / (D : ℝ) := by
  obtain ⟨_, _, _, ⟨hx, hX⟩, hy, hY⟩ := h
  exact ⟨by simpa only [actualXLo, coordinate_real_eq_int_div_D] using hx.le,
    by simpa only [actualXHi, coordinate_real_eq_int_div_D] using hX.le,
    by simpa only [actualYLo, coordinate_real_eq_int_div_D] using hy.le,
    by simpa only [actualYHi, coordinate_real_eq_int_div_D] using hY.le⟩

/-- The area factors used in the integer model are the actual real
rectangle widths. -/
theorem actualRectangle_widths_scaled (r : ActualRectangleIndex) :
    actualXHi r - actualXLo r =
      (↑((xSlab r.1.1 r.1.2).2 - (xSlab r.1.1 r.1.2).1 : ℤ) : ℝ) / (D : ℝ) ∧
    actualYHi r - actualYLo r = (↑(r.2.2 - r.2.1 : ℤ) : ℝ) / (D : ℝ) := by
  simp only [actualXHi, actualXLo, actualYHi, actualYLo, coordinate_real_eq_int_div_D,
    Int.cast_sub, sub_div, and_self]

theorem actualRectangle_widths_pos {r : ActualRectangleIndex}
    (hr : r ∈ actualRectangleIndices) :
    0 < actualXHi r - actualXLo r ∧ 0 < actualYHi r - actualYLo r := by
  obtain ⟨_, _, _, _, hx, hy⟩ := actualRectangle_integer_positivity hr
  obtain ⟨hxW, hyW⟩ := actualRectangle_widths_scaled r
  have hD : 0 < (D : ℝ) := by norm_num [D]
  exact ⟨hxW.symm ▸ div_pos (by exact_mod_cast hx) hD,
    hyW.symm ▸ div_pos (by exact_mod_cast hy) hD⟩

/-- The area of every indexed rectangle is positive before any integration. -/
theorem actualRectangle_area_pos {r : ActualRectangleIndex}
    (hr : r ∈ actualRectangleIndices) :
    0 < (actualXHi r - actualXLo r) * (actualYHi r - actualYLo r) := by
  obtain ⟨hx, hy⟩ := actualRectangle_widths_pos hr
  exact mul_pos hx hy

/-- The measure is the product of the actual integer widths scaled by D. -/
theorem volume_actualRectangle (r : ActualRectangleIndex) :
    volume (actualRectangle r) =
      ENNReal.ofReal ((↑((xSlab r.1.1 r.1.2).2 - (xSlab r.1.1 r.1.2).1 : ℤ) : ℝ) / (D : ℝ)) *
        ENNReal.ofReal ((↑(r.2.2 - r.2.1 : ℤ) : ℝ) / (D : ℝ)) := by
  obtain ⟨hx, hy⟩ := actualRectangle_widths_scaled r
  rw [actualRectangle, volume_closedRectangle, hx, hy]

theorem actualRectangle_volume_pos {r : ActualRectangleIndex}
    (hr : r ∈ actualRectangleIndices) : 0 < volume (actualRectangle r) := by
  obtain ⟨hx, hy⟩ := actualRectangle_widths_pos hr
  have hle : actualXLo r ≤ actualXHi r := sub_nonneg.mp hx.le
  rw [actualRectangle, volume_closedRectangle_of_le hle]
  exact ENNReal.ofReal_pos.mpr (mul_pos hx hy)

end OddTwin.Certs.Quadrature.UniversalBridge
