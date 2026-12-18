module

public import OddTwin.Certs.QuadratureGrid
public import OddTwin.Certs.QuadraturePWLModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coverage bridge for the actual universal post-breach polynomial grid

This file identifies the integer slab and top-boundary functions of
`UniversalPolynomialGrid` with the outward real-domain geometry, and
proves coverage for the exact retained ordered region with slope zero.
It does not assert the numerical value of any full source-grid sum.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalBridge

open OddTwin.Certs.QuadratureGrid
open UniversalPolynomialGrid

/-- The exact rational knot location used for the twelve-piece profile. -/
def exactKnot (i : ℕ) : ℚ := 1 / 3 + (i : ℚ) / 288

/-- Both model and geometry use the same coordinate units. -/
theorem D_agrees : (D : ℚ) = scale := by norm_num [D, scale]

/-- Both model and geometry use the same exact switch index. -/
theorem switch_agrees : c38 = switchIndex := by norm_num [c38, switchIndex]

private theorem ceil_cast_div (n : ℤ) (d : ℕ) :
    ⌈(n : ℚ) / (d : ℚ)⌉ = ceilDiv n (d : ℤ) :=
  Rat.ceil_intCast_div_natCast n d

private theorem scaled_knot (i : ℕ) :
    scale * exactKnot i = (((96 + (i : ℤ)) * D : ℤ) : ℚ) / (288 : ℕ) := by
  push_cast
  unfold exactKnot
  rw [D_agrees]
  norm_num [scale]
  ring

/-- The model's left-knot index is the geometric floor of its exact rational knot. -/
theorem knotLo_agrees (i : ℕ) : knotLo i = floorD (exactKnot i) := by
  unfold floorD knotLo
  rw [scaled_knot, Rat.floor_intCast_div_natCast]
  rfl

/-- The model's right-knot index is the geometric ceiling of its exact rational knot. -/
theorem knotHi_agrees (i : ℕ) : knotHi i = ceilD (exactKnot i) := by
  unfold ceilD knotHi
  rw [scaled_knot, ceil_cast_div]
  rfl

/-- Every lower slab of the actual model is the corresponding nondecreasing
integer subdivision of the matching affine piece. -/
theorem xSlab_agrees_low {i : ℕ} (hi : i < 12) (k : ℕ) :
    xSlab i k =
      (node (floorD (exactKnot i)) (ceilD (exactKnot (i + 1))) 64 k,
        node (floorD (exactKnot i)) (ceilD (exactKnot (i + 1))) 64 (k + 1)) := by
  simp [xSlab, xSegment, hi, knotLo_agrees, knotHi_agrees, node]

/-- Every upper slab of the actual model is the rounded subdivision of
the interval from the switch to the right tip of the residual triangle. -/
theorem xSlab_agrees_high (k : ℕ) :
    xSlab 12 k =
      (node (floorD (3 / 8)) (ceilD (3 / 7)) 768 k,
        node (floorD (3 / 8)) (ceilD (3 / 7)) 768 (k + 1)) := by
  have h : ceilD (3 / 7) = ceilDiv (3 * D) 7 := by
    unfold ceilD
    have he : scale * ((3 : ℚ) / 7) = (((3 * D : ℤ) : ℚ)) / (7 : ℕ) := by
      norm_num [scale, D]
    rw [he, ceil_cast_div]
    rfl
  simp [xSlab, xSegment, node, switch_agrees, switch_exact.2.1, h]

private theorem scaled_affine (c m x : ℤ) (d : ℕ) :
    scale * (((c : ℚ) - (m : ℚ) * coordinate x) / (d : ℚ)) =
      (((c * D - m * x : ℤ) : ℚ)) / (d : ℚ) := by
  push_cast
  rw [D_agrees]
  unfold coordinate
  norm_num [scale]
  ring

private theorem ceilD_affine (c m x : ℤ) (d : ℕ) :
    ceilD (((c : ℚ) - (m : ℚ) * coordinate x) / (d : ℚ)) =
      ceilDiv (c * D - m * x) (d : ℤ) := by
  unfold ceilD
  rw [scaled_affine, ceil_cast_div]

private theorem ceilD_left (X : ℤ) : ceilD (4 * coordinate X - 1) = 4 * X - D := by
  have h : scale * (4 * coordinate X - 1) = ((4 * X - D : ℤ) : ℚ) := by
    unfold coordinate
    push_cast
    rw [D_agrees]
    norm_num [scale]
    ring
  rw [ceilD, h, Int.ceil_intCast]

private theorem ceilD_right (x : ℤ) :
    ceilD ((3 - 2 * coordinate x) / 5) = ceilDiv (3 * D - 2 * x) 5 := by
  simpa using ceilD_affine 3 2 x 5

private theorem ceilD_breach_first (x : ℤ) :
    ceilD ((9 - 14 * coordinate x) / 8) = ceilDiv (9 * D - 14 * x) 8 := by
  simpa using ceilD_affine 9 14 x 8

private theorem ceilD_breach_second (x : ℤ) :
    ceilD ((3 - coordinate x) / 6) = ceilDiv (3 * D - x) 6 := by
  simpa using ceilD_affine 3 1 x 6

/-- The actual integer top boundary is precisely the geometric outward
upper boundary with the breach flag enabled. -/
theorem yTop_agrees (x X : ℤ) : yTop x X = verticalHi true x X := by
  by_cases h : switchIndex ≤ x
  · simp [yTop, verticalHi, switch_agrees, h, ceilD_left, ceilD_right,
      ceilD_breach_first, ceilD_breach_second]
  · simp [yTop, verticalHi, switch_agrees, h, ceilD_left, ceilD_right]

/-- At slope zero the lower vertical index is the slab's left integer index. -/
theorem yBottom_agrees (x : ℤ) : verticalLo 0 x = x := by
  have h : scale * coordinate x = (x : ℚ) := by
    unfold coordinate
    norm_num [scale]
    ring
  simp [verticalLo, wedge, floorD, h]

/-- The exact ordered region of the universal post-breach sum. -/
def Retained (u v : ℝ) : Prop :=
  1 / 3 ≤ u ∧ u ≤ v ∧ v ≤ 4 * u - 1 ∧ 5 * v + 2 * u ≤ 3 ∧
    ¬ (9 < 14 * u + 8 * v ∧ 3 < u + 6 * v)

/-- The switch guard in the computational model makes no change to the
exact residual triangle below (3/8), where breach is impossible. -/
theorem retained_iff (u v : ℝ) :
    Retained u v ↔ Survives true 0 u v := by
  constructor
  · rintro ⟨_, huv, hl, hr, he⟩
    exact ⟨by simpa [wedge] using huv, hl, by linarith,
      fun _ _ => he⟩
  · intro h
    have huv : u ≤ v := by simpa [wedge] using h.lower
    refine ⟨by linarith [h.left], huv, h.left, by linarith [h.right], ?_⟩
    by_cases hc : 3 / 8 ≤ u
    · exact h.notDeleted rfl hc
    · intro he
      linarith [h.right, he.1, lt_of_not_ge hc]

/-- The actual grid's two vertical bounds enclose every retained point on
the horizontal projection of a slab. -/
theorem yTop_covers {x X : ℤ} {u v : ℝ} (huv : Retained u v)
    (hx : (coordinate x : ℝ) ≤ u) (hX : u ≤ (coordinate X : ℝ)) :
    (coordinate x : ℝ) ≤ v ∧ v ≤ (coordinate (yTop x X) : ℝ) := by
  have h := (retained_iff u v).mp huv
  have hv := vertical_strip_cover
    (a := (0 : ℚ)) (by norm_num) hx hX (show Survives true ((0 : ℚ) : ℝ) u v by simpa using h)
  simpa only [← yTop_agrees, yBottom_agrees] using hv

/-- Exactly the modeled finite index ranges: twelve low pieces of 64
slabs each, followed by piece twelve of 768 slabs. -/
def ValidSlab (i k : ℕ) : Prop := (i < 12 ∧ k < 64) ∨ (i = 12 ∧ k < 768)

private theorem twelve_knot_cover {u : ℝ} (hu : 1 / 3 ≤ u) (hU : u ≤ 3 / 8) :
    ∃ i < 12, (exactKnot i : ℝ) ≤ u ∧ u ≤ (exactKnot (i + 1) : ℝ) := by
  by_cases he : u = 3 / 8
  · refine ⟨11, by decide, ?_, ?_⟩ <;> norm_num [he, exactKnot]
  · set w : ℝ := 288 * (u - 1 / 3)
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have hwd : w < 12 := by dsimp [w]; linarith [lt_of_le_of_ne hU he]
    let i := ⌊w⌋₊
    have hi₀ : (i : ℝ) ≤ w := Nat.floor_le hw
    have hi₁ : w < (i : ℝ) + 1 := Nat.lt_floor_add_one w
    have hi : i < 12 := by exact_mod_cast hi₀.trans_lt hwd
    refine ⟨i, hi, ?_, ?_⟩
    · unfold exactKnot
      push_cast
      dsimp [w] at hi₀
      linarith
    · unfold exactKnot
      push_cast
      dsimp [w] at hi₁
      linarith

/-- The low exact piece corresponding to a given outward slab, or the
high zero-profile piece. In an overlap of rounded adjacent pieces this
predicate selects the one belonging to the actual real point. -/
def ExactPiece (i : ℕ) (u : ℝ) : Prop :=
  (i < 12 ∧ (exactKnot i : ℝ) ≤ u ∧ u ≤ (exactKnot (i + 1) : ℝ)) ∨
    (i = 12 ∧ 3 / 8 ≤ u)

/-- The actual modeled horizontal slabs cover the complete retained real
region, including both the exact knot edges and the (3/8) switch. -/
theorem actual_horizontal_cover {u v : ℝ} (h : Retained u v) :
    ∃ i k, ValidSlab i k ∧ ExactPiece i u ∧ (xSlab i k).1 < (xSlab i k).2 ∧
      (coordinate (xSlab i k).1 : ℝ) ≤ u ∧ u ≤ (coordinate (xSlab i k).2 : ℝ) := by
  by_cases hu : u ≤ 3 / 8
  · obtain ⟨i, hi, hl, hH⟩ := twelve_knot_cover h.1 hu
    have hstep : exactKnot i < exactKnot (i + 1) := by
      unfold exactKnot
      push_cast
      linarith
    obtain ⟨k, hk, h₁, h₂, h₃⟩ :=
      rounded_grid_cover hstep (n := 64) (by decide) hl hH
    refine ⟨i, k, Or.inl ⟨hi, hk⟩, Or.inl ⟨hi, hl, hH⟩, ?_⟩
    simpa only [xSlab_agrees_low hi] using And.intro h₃ (And.intro h₁ h₂)
  · have h₀ : (3 : ℝ) / 8 ≤ u := (lt_of_not_ge hu).le
    have hur : u ≤ 3 / 7 := by linarith [h.2.1, h.2.2.2.1]
    obtain ⟨k, hk, h₁, h₂, h₃⟩ :=
      rounded_grid_cover (show (3 : ℚ) / 8 < 3 / 7 by norm_num) (n := 768) (by decide)
        (by simpa using h₀) (by simpa using hur)
    refine ⟨12, k, Or.inr ⟨rfl, hk⟩, Or.inr ⟨rfl, h₀⟩, ?_⟩
    simpa only [xSlab_agrees_high] using And.intro h₃ (And.intro h₁ h₂)

/-- An interior point of a vertical subcell lying in a low knot interval
passes the model's strict overlap tests for that affine branch. -/
theorem actual_low_branch {j : ℕ} (hj : j < 12) {y Y : ℤ} {v : ℝ}
    (hy : (coordinate y : ℝ) < v) (hY : v < (coordinate Y : ℝ))
    (hl : (exactKnot j : ℝ) ≤ v) (hh : v ≤ (exactKnot (j + 1) : ℝ))
    (hv : v < 3 / 8) :
    branchCrosses j y Y = true := by
  obtain ⟨h₁, h₂⟩ := rounded_knots_overlap hy hY hl hh
  have h₃ := (switch_branch_overlap hy hY).1 hv
  have hj' : j ≠ 12 := by omega
  simp only [branchCrosses, ite_eq_right hj', decide_eq_true_eq, switch_agrees,
    knotHi_agrees, knotLo_agrees]
  exact ⟨h₃, h₁, h₂⟩

/-- An interior point of a vertical subcell above the switch always selects
the actual zero-affine branch. -/
theorem actual_high_branch {y Y : ℤ} {v : ℝ}
    (hy : (coordinate y : ℝ) < v) (hY : v < (coordinate Y : ℝ))
    (hv : 3 / 8 < v) :
    branchCrosses 12 y Y = true := by
  have h := (switch_branch_overlap hy hY).2 hv
  simpa [branchCrosses, switch_agrees] using h

/-- The exact rational affine interpolation of the model's low profile values. -/
def exactAffinePiece (i : ℕ) (u : ℚ) : ℚ :=
  let p := (phis[i]?.getD 0 : ℤ)
  let delta := (phis[i + 1]?.getD 0 : ℤ) - p
  ((p : ℚ) + (delta : ℚ) * (288 * u - (96 + (i : ℚ)))) / 1000000

/-- The actual integer mark values represent exactly the affine
interpolation of the source's rational knot values. -/
theorem model_phi_agrees {i : ℕ} (hi : i < 12) (x : ℤ) :
    ((phi i x : ℤ) : ℚ) / ((Q : ℚ) * D) = exactAffinePiece i (coordinate x) := by
  simp only [phi, ite_eq_left hi, exactAffinePiece, coordinate, Q, D, scale,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_pow]
  ring


private theorem insertNode_first {ys : List ℤ} {x z : ℤ}
    (h : ys.head? = some x) (hz : x < z) :
    (insertNode z ys).head? = some x := by
  cases ys with
  | nil => simp at h
  | cons a ys =>
    have he : a = x := Option.some.inj h
    subst a
    simp [insertNode, not_le_of_gt hz]

private theorem insertNode_last {ys : List ℤ} {X z : ℤ}
    (h : ys.getLast? = some X) (hz : z ≤ X) :
    (insertNode z ys).getLast? = some X := by
  induction ys with
  | nil => simp at h
  | cons a ys ih =>
    by_cases hza : z ≤ a
    · simpa [insertNode, hza] using h
    · rw [insertNode, ite_eq_right hza]
      cases ys with
      | nil =>
        have he : a = X := Option.some.inj h
        exact False.elim (hza (he ▸ hz))
      | cons b bs =>
        have htail : (b :: bs).getLast? = some X := by simpa using h
        have hins := ih htail
        rw [List.getLast?_cons, hins]
        rfl

private theorem insertNodes_endpoints (split ys : List ℤ) {x top : ℤ}
    (h : ∀ z ∈ split, x < z ∧ z < top)
    (hx : ys.head? = some x) (htop : ys.getLast? = some top) :
    (split.foldl (fun zs z => insertNode z zs) ys).head? = some x ∧
      (split.foldl (fun zs z => insertNode z zs) ys).getLast? = some top := by
  induction split generalizing ys with
  | nil => exact ⟨hx, htop⟩
  | cons z zs ih =>
    have h₁ := h z List.mem_cons_self
    exact ih (insertNode z ys) (fun w hw => h w (List.mem_cons_of_mem z hw))
      (insertNode_first hx h₁.1) (insertNode_last htop h₁.2.le)

/-- The actual vertical node list retains its two strip ends despite the
addition of all strictly interior rounded knots and possible repetitions. -/
theorem yNodes_endpoints (x top : ℤ) :
    (yNodes x top).head? = some x ∧ (yNodes x top).getLast? = some top := by
  unfold yNodes
  apply insertNodes_endpoints
  · intro z hz
    exact of_decide_eq_true (List.mem_filter.mp hz).2
  · change (((List.range 193).flatMap fun j : ℕ => [(j : ℤ)]).map
      (fun j : ℤ => x + (top - x) * j / 192)).head? = some x
    rw [← List.map_eq_flatMap]
    simp [List.head?_range]
  · change (((List.range 193).flatMap fun j : ℕ => [(j : ℤ)]).map
      (fun j : ℤ => x + (top - x) * j / 192)).getLast? = some top
    rw [← List.map_eq_flatMap]
    simp [List.getLast?_range]

private theorem list_positive_cell {ys : List ℤ} {x top : ℤ} {v : ℝ}
    (hhead : ys.head? = some x) (hlast : ys.getLast? = some top) (hwidth : x < top)
    (hx : (coordinate x : ℝ) ≤ v) (hTop : v ≤ (coordinate top : ℝ)) :
    ∃ y Y, (y,Y) ∈ ys.zip ys.tail ∧ y < Y ∧
      (coordinate y : ℝ) ≤ v ∧ v ≤ (coordinate Y : ℝ) := by
  induction ys generalizing x with
  | nil => simp at hhead
  | cons a ys ih =>
    have he : a = x := Option.some.inj hhead
    subst x
    cases ys with
    | nil =>
      have he : a = top := Option.some.inj hlast
      exact (lt_irrefl _ (he ▸ hwidth)).elim
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some top := by simpa using hlast
      by_cases hv : v ≤ (coordinate b : ℝ)
      · by_cases hab : a < b
        · exact ⟨a, b, by simp, hab, hx, hv⟩
        · have hab' : a ≤ b :=
            coordinate_strictMono.le_iff_le.mp (Rat.cast_le.mp (hx.trans hv))
          have hba : b = a := le_antisymm (le_of_not_gt hab) hab'
          have hbt : b < top := by simpa only [hba] using hwidth
          have hbv : (coordinate b : ℝ) ≤ v := by simpa only [hba] using hx
          obtain ⟨y, Y, hm, hy, hl, hU⟩ := ih rfl hlast' hbt hbv
          exact ⟨y, Y, List.mem_cons_of_mem (a,b) hm, hy, hl, hU⟩
      · have hbv := lt_of_not_ge hv
        have hbt : b < top :=
          coordinate_strictMono.lt_iff_lt.mp (Rat.cast_lt.mp (hbv.trans_le hTop))
        obtain ⟨y, Y, hm, hy, hl, hU⟩ := ih rfl hlast' hbt hbv.le
        exact ⟨y, Y, List.mem_cons_of_mem (a,b) hm, hy, hl, hU⟩

/-- The actual modeled cells cover every retained real point off the
diagonal. Diagonal points are the only exception needed for discarding
potentially zero-height strips. -/
theorem actual_grid_cover {u v : ℝ} (h : Retained u v) (huv : u < v) :
    ∃ i k y Y, ValidSlab i k ∧ ExactPiece i u ∧ (y,Y) ∈ slabCells i k ∧
      (coordinate (xSlab i k).1 : ℝ) ≤ u ∧ u ≤ (coordinate (xSlab i k).2 : ℝ) ∧
      (coordinate y : ℝ) ≤ v ∧ v ≤ (coordinate Y : ℝ) := by
  obtain ⟨i, k, hvalid, hp, hX, h₁, h₂⟩ := actual_horizontal_cover h
  generalize hs : xSlab i k = p at hX h₁ h₂
  obtain ⟨x, X⟩ := p
  dsimp only at hX h₁ h₂
  obtain ⟨h₃, h₄⟩ := yTop_covers h h₁ h₂
  have hwidth : x < yTop x X := coordinate_strictMono.lt_iff_lt.mp
    (Rat.cast_lt.mp ((h₁.trans_lt huv).trans_le h₄))
  obtain ⟨hf, hl⟩ := yNodes_endpoints x (yTop x X)
  obtain ⟨y, Y, hmem, hlt, h₅, h₆⟩ := list_positive_cell hf hl hwidth h₃ h₄
  have hcell : (y,Y) ∈ slabCells i k := by
    unfold slabCells
    rw [hs]
    dsimp only
    have hnot : ¬ (yTop x X ≤ x ∨ X ≤ x) := by omega
    rw [ite_eq_right hnot]
    exact List.mem_filter.mpr ⟨hmem, decide_eq_true hlt⟩
  exact ⟨i, k, y, Y, hvalid, hp, hcell, by simpa only [hs] using h₁,
    by simpa only [hs] using h₂, h₅, h₆⟩


/-- The actual per-cell branch filter includes an affine piece for every
retained vertical coordinate away from the switch and cell boundaries. -/
theorem actual_branch_choice {u v : ℝ} (h : Retained u v) {y Y : ℤ}
    (hy : (coordinate y : ℝ) < v) (hY : v < (coordinate Y : ℝ)) (hv : v ≠ 3 / 8) :
    ∃ j, ExactPiece j v ∧ branchCrosses j y Y = true := by
  rcases lt_or_gt_of_ne hv with hl | hh
  · obtain ⟨j, hj, hv₀, hv₁⟩ := twelve_knot_cover (h.1.trans h.2.1) hl.le
    exact ⟨j, Or.inl ⟨hj, hv₀, hv₁⟩, actual_low_branch hj hy hY hv₀ hv₁ hl⟩
  · exact ⟨12, Or.inr ⟨rfl, hh.le⟩, actual_high_branch hy hY hh⟩

end OddTwin.Certs.Quadrature.UniversalBridge
