module

public import OddTwin.Certs.QuadratureGrid
import Mathlib.Tactic

/-!
# Refinement and aggregation of the exact rational outer grid

These are geometric and rounding lemmas for the cell certificates. They
do not compute the source's grid sums, nor prove its analytic comparison
between the discrepancy and the enclosing integral.
-/

@[expose] public section

namespace OddTwin.Certs.QuadratureGrid

/-- Membership in an adjacent, positive-width pair of sorted grid indices. -/
def Adjacent (pts : Finset ℤ) (l r : ℤ) : Prop :=
  l ∈ pts ∧ r ∈ pts ∧ l < r ∧ ∀ i ∈ pts, ¬ (l < i ∧ i < r)

/-- Every point between two distinct retained grid nodes lies in a nonempty
adjacent cell, even after arbitrary interior refinements and deduplication. -/
theorem adjacent_cell_cover {pts : Finset ℤ} {lo hi : ℤ}
    (hlo : lo ∈ pts) (hhi : hi ∈ pts) (hwidth : lo < hi) {u : ℝ}
    (hu : (coordinate lo : ℝ) ≤ u) (hU : u ≤ (coordinate hi : ℝ)) :
    ∃ l r, Adjacent pts l r ∧ (coordinate l : ℝ) ≤ u ∧ u ≤ (coordinate r : ℝ) := by
  classical
  by_cases hu' : u < (coordinate hi : ℝ)
  · let L := pts.filter fun i => (coordinate i : ℝ) ≤ u
    let R := pts.filter fun i => u < (coordinate i : ℝ)
    have hl : L.Nonempty := ⟨lo, Finset.mem_filter.mpr ⟨hlo, hu⟩⟩
    have hr : R.Nonempty := ⟨hi, Finset.mem_filter.mpr ⟨hhi, hu'⟩⟩
    let l := L.max' hl
    let r := R.min' hr
    have hL : l ∈ pts ∧ (coordinate l : ℝ) ≤ u :=
      Finset.mem_filter.mp (Finset.max'_mem L hl)
    have hR : r ∈ pts ∧ u < (coordinate r : ℝ) :=
      Finset.mem_filter.mp (Finset.min'_mem R hr)
    have hlt : l < r :=
      coordinate_strictMono.lt_iff_lt.mp (Rat.cast_lt.mp (hL.2.trans_lt hR.2))
    refine ⟨l, r, ⟨hL.1, hR.1, hlt, ?_⟩, hL.2, hR.2.le⟩
    intro i hi hmid
    rcases le_or_gt (coordinate i : ℝ) u with hp | hp
    · exact (not_lt_of_ge (Finset.le_max' L i (Finset.mem_filter.mpr ⟨hi, hp⟩))) hmid.1
    · exact (not_lt_of_ge (Finset.min'_le R i (Finset.mem_filter.mpr ⟨hi, hp⟩))) hmid.2
  · let L := pts.filter fun i => (coordinate i : ℝ) < u
    let R := pts.filter fun i => u ≤ (coordinate i : ℝ)
    have hle : (coordinate hi : ℝ) ≤ u := le_of_not_gt hu'
    have hl : L.Nonempty :=
      ⟨lo, Finset.mem_filter.mpr ⟨hlo, (Rat.cast_lt.mpr (coordinate_strictMono hwidth)).trans_le hle⟩⟩
    have hr : R.Nonempty := ⟨hi, Finset.mem_filter.mpr ⟨hhi, hU⟩⟩
    let l := L.max' hl
    let r := R.min' hr
    have hL : l ∈ pts ∧ (coordinate l : ℝ) < u :=
      Finset.mem_filter.mp (Finset.max'_mem L hl)
    have hR : r ∈ pts ∧ u ≤ (coordinate r : ℝ) :=
      Finset.mem_filter.mp (Finset.min'_mem R hr)
    have hlt : l < r :=
      coordinate_strictMono.lt_iff_lt.mp (Rat.cast_lt.mp (hL.2.trans_le hR.2))
    refine ⟨l, r, ⟨hL.1, hR.1, hlt, ?_⟩, hL.2.le, hR.2⟩
    intro i hi hmid
    rcases lt_or_ge (coordinate i : ℝ) u with hp | hp
    · exact (not_lt_of_ge (Finset.le_max' L i (Finset.mem_filter.mpr ⟨hi, hp⟩))) hmid.1
    · exact (not_lt_of_ge (Finset.min'_le R i (Finset.mem_filter.mpr ⟨hi, hp⟩))) hmid.2

/-- The Python sorted-set vertical grid, including strictly interior extra
breakpoints. Taking consecutive elements gives the adjacent-cell relation. -/
def refinedPoints (lo hi : ℤ) (n : ℕ) (extra : Finset ℤ) : Finset ℤ :=
  ((Finset.range (n + 1)).image (node lo hi n)) ∪
    extra.filter (fun i => lo < i ∧ i < hi)

/-- The candidate extra points used for multiple affine pieces: the switch
plus the floors of left knots and the ceilings of right knots. -/
def knotExtraPoints (knots : List ℚ) : Finset ℤ :=
  insert switchIndex ((knots.dropLast.map floorD).toFinset ∪ ((knots.drop 1).map ceilD).toFinset)

/-- Extra knots and deduplication preserve the two strip end indices. -/
theorem refinedPoints_endpoints (lo hi : ℤ) {n : ℕ} (hn : 0 < n) (extra : Finset ℤ) :
    lo ∈ refinedPoints lo hi n extra ∧ hi ∈ refinedPoints lo hi n extra := by
  obtain ⟨h₀, hₙ⟩ := node_endpoints lo hi hn
  constructor
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), h₀⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), hₙ⟩))

/-- No integer point in the refined grid extends outside the original integer strip. -/
theorem refinedPoints_inside {lo hi : ℤ} (h : lo ≤ hi) {n : ℕ} (hn : 0 < n)
    {extra : Finset ℤ} {i : ℤ} (hi' : i ∈ refinedPoints lo hi n extra) : lo ≤ i ∧ i ≤ hi := by
  rcases Finset.mem_union.mp hi' with h₁ | h₂
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h₁
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨h₀, hₙ⟩ := node_endpoints lo hi hn
    exact ⟨by simpa only [h₀] using node_monotone h hn (Nat.zero_le j),
      by simpa only [hₙ] using node_monotone h hn hj'⟩
  · obtain ⟨_, hl, hu⟩ := Finset.mem_filter.mp h₂
    exact ⟨hl.le, hu.le⟩

/-- The sorted, deduplicated vertical grid encloses a retained point whenever
the enclosing strip has positive width. -/
theorem refined_vertical_cover {breach : Bool} {a : ℚ} (ha : a ≤ 1 / 2)
    {x X : ℤ} {u v : ℝ} (hx : (coordinate x : ℝ) ≤ u) (hX : u ≤ (coordinate X : ℝ))
    (h : Survives breach (a : ℝ) u v) {n : ℕ} (hn : 0 < n)
    (hwidth : verticalLo a x < verticalHi breach x X) (extra : Finset ℤ) :
    ∃ y Y, Adjacent (refinedPoints (verticalLo a x) (verticalHi breach x X) n extra) y Y ∧
      (coordinate y : ℝ) ≤ v ∧ v ≤ (coordinate Y : ℝ) := by
  obtain ⟨hl, hr⟩ := vertical_strip_cover ha hx hX h
  obtain ⟨hlo, hhi⟩ := refinedPoints_endpoints (verticalLo a x) (verticalHi breach x X) hn extra
  exact adjacent_cell_cover hlo hhi hwidth hl hr

/-- When the source omits a zero-or-negative-width vertical strip, any retained
point it contained must have been on its single horizontal boundary line. -/
theorem skipped_vertical_strip_boundary {breach : Bool} {a : ℚ} (ha : a ≤ 1 / 2)
    {x X : ℤ} {u v : ℝ} (hx : (coordinate x : ℝ) ≤ u) (hX : u ≤ (coordinate X : ℝ))
    (h : Survives breach (a : ℝ) u v) (hz : verticalHi breach x X ≤ verticalLo a x) :
    v = (coordinate (verticalLo a x) : ℝ) ∧
      verticalLo a x = verticalHi breach x X := by
  obtain ⟨hl, hr⟩ := vertical_strip_cover ha hx hX h
  have hv : v ≤ (coordinate (verticalLo a x) : ℝ) :=
    hr.trans (Rat.cast_le.mpr (coordinate_strictMono.monotone hz))
  have he := le_antisymm hv hl
  refine ⟨he, le_antisymm ?_ hz⟩
  exact coordinate_strictMono.le_iff_le.mp (Rat.cast_le.mp (hl.trans hr))

/-- The exact knot coordinates of the twelve-piece universal profile. -/
def universalKnot (m : ℕ) : ℚ := 1 / 3 + (m : ℚ) / 288

/-- The exact full knot list consumed by the universal source grid. -/
def universalKnots : List ℚ := (List.range 13).map universalKnot

/-- The low and high portions of the universal grid use (12cdot 64+768)
horizontal slices, before skipping degenerate rectangles. -/
theorem universal_nominal_slice_count : 12 * 64 + 768 = (1536 : ℕ) := by decide

private theorem universalKnot_step (m : ℕ) : universalKnot m < universalKnot (m + 1) := by
  unfold universalKnot
  push_cast
  linarith

/-- A real point below the switch lies in a source knot piece and one of
the 64 horizontal slices allocated to that piece. -/
theorem universal_lower_grid_cover {u : ℝ} (hu : 1 / 3 ≤ u) (hU : u ≤ 3 / 8) :
    ∃ m < 12, ∃ k < 64,
      let lo := floorD (universalKnot m)
      let hi := ceilD (universalKnot (m + 1))
      (coordinate (node lo hi 64 k) : ℝ) ≤ u ∧
        u ≤ (coordinate (node lo hi 64 (k + 1)) : ℝ) ∧
        node lo hi 64 k < node lo hi 64 (k + 1) := by
  have hk₀ : (universalKnot 0 : ℝ) ≤ u := by simpa [universalKnot] using hu
  have hk₁₂ : u ≤ (universalKnot 12 : ℝ) := by
    have he : (universalKnot 12 : ℝ) = 3 / 8 := by norm_num [universalKnot]
    simpa only [he] using hU
  have hkwidth : (universalKnot 0 : ℝ) < (universalKnot 12 : ℝ) := by norm_num [universalKnot]
  let g := fun k : ℕ => (universalKnot k : ℝ)
  have step' : ∃ m < 12, g m ≤ u ∧ u ≤ g (m + 1) ∧ g m < g (m + 1) := by
    -- This is the same interval-cover argument, now on the unrounded knots.
    have cover (n : ℕ) (hn : g 0 < g n) (hm : u ≤ g n) :
        ∃ i < n, g i ≤ u ∧ u ≤ g (i + 1) ∧ g i < g (i + 1) := by
      induction n with
      | zero => exact (lt_irrefl _ hn).elim
      | succ n ih =>
        by_cases hmid : u ≤ g n
        · by_cases hnd : g 0 < g n
          · obtain ⟨i, hi, h₁, h₂, h₃⟩ := ih hnd hmid
            exact ⟨i, hi.trans (Nat.lt_succ_self _), h₁, h₂, h₃⟩
          · have he := le_of_not_gt hnd
            exact ⟨n, Nat.lt_succ_self _, he.trans hk₀, hm, he.trans_lt hn⟩
        · exact ⟨n, Nat.lt_succ_self _, (lt_of_not_ge hmid).le, hm,
            (lt_of_not_ge hmid).trans_le hm⟩
    exact cover 12 hkwidth hk₁₂
  obtain ⟨m, hm, hl, hh, _⟩ := step'
  exact ⟨m, hm, rounded_grid_cover (universalKnot_step m) (by decide) hl hh⟩

/-- A real point above the switch lies in one of the 768 high horizontal slices. -/
theorem universal_upper_grid_cover {u : ℝ} (hu : 3 / 8 ≤ u) (hU : u ≤ 3 / 7) :
    ∃ k < 768,
      let lo := floorD (3 / 8)
      let hi := ceilD (3 / 7)
      (coordinate (node lo hi 768 k) : ℝ) ≤ u ∧
        u ≤ (coordinate (node lo hi 768 (k + 1)) : ℝ) ∧
        node lo hi 768 k < node lo hi 768 (k + 1) := by
  exact rounded_grid_cover (show (3 : ℚ) / 8 < 3 / 7 by norm_num) (by decide)
    (by simpa using hu) (by simpa using hU)

/-- Exact positive-denominator equivalence of ceiling division and the
integer formula used by the Python certificate. -/
theorem ceilDiv_eq (num : ℤ) (den : ℕ) :
    ⌈(num : ℚ) / den⌉ = -((-num) / (den : ℤ)) :=
  Rat.ceil_intCast_div_natCast num den

/-- The individual cell's upward rounding on the source's (10^{-22}) grid. -/
def costUnits (q : ℚ) : ℤ := ⌈(10 ^ 22 : ℚ) * q⌉

/-- The reported rounding from integer cell-cost sum to billionths. -/
def reportedUnits (q : ℤ) : ℤ := ⌈(q : ℚ) / (10 ^ 13)⌉

/-- Each upward rounding is in the sound direction, both per cell and after
aggregation. This verifies the rounding scale without evaluating the grid. -/
theorem rounded_aggregation_upper {I : Type*} (cells : Finset I) (price : I → ℚ) :
    (∑ i ∈ cells, price i) ≤ ((reportedUnits (∑ i ∈ cells, costUnits (price i))) : ℚ) / 10 ^ 9 := by
  have h₁ : (10 ^ 22 : ℚ) * (∑ i ∈ cells, price i) ≤
      ((∑ i ∈ cells, costUnits (price i) : ℤ) : ℚ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_le_sum fun i _ => Int.le_ceil ((10 ^ 22 : ℚ) * price i)
  have h₂ : ((∑ i ∈ cells, costUnits (price i) : ℤ) : ℚ) / 10 ^ 13 ≤
      (reportedUnits (∑ i ∈ cells, costUnits (price i)) : ℚ) := Int.le_ceil _
  norm_num at h₁ h₂ ⊢
  linarith


/-- The absolute value of an affine function anywhere on a real segment is
bounded by the larger of its two endpoint absolute values. -/
theorem real_affine_abs_upper (A B l r z : ℝ) (hl : l ≤ z) (hr : z ≤ r) :
    |A * z + B| ≤ max |A * l + B| |A * r + B| := by
  apply abs_le.mpr
  by_cases hA : 0 ≤ A
  · have h₁ : A * l + B ≤ A * z + B := by linarith [mul_le_mul_of_nonneg_left hl hA]
    have h₂ : A * z + B ≤ A * r + B := by linarith [mul_le_mul_of_nonneg_left hr hA]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h₁),
      h₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · have hA' : A ≤ 0 := (lt_of_not_ge hA).le
    have h₁ : A * r + B ≤ A * z + B := by linarith [mul_le_mul_of_nonpos_left hr hA']
    have h₂ : A * z + B ≤ A * l + B := by linarith [mul_le_mul_of_nonpos_left hl hA']
    exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans h₁),
      h₂.trans ((le_abs_self _).trans (le_max_left _ _))⟩

/-- The real-valued kernel of one fixed pair of affine pieces. -/
def realBilinear (a b c d u v : ℝ) : ℝ := a * u * v + b * u + c * v + d

/-- The four-corner maximum bounds the absolute bilinear kernel at every
real point, not merely at rational grid points. -/
theorem real_bilinear_abs_upper (a b c d x X y Y u v : ℝ)
    (hx : x ≤ u) (hX : u ≤ X) (hy : y ≤ v) (hY : v ≤ Y) :
    |realBilinear a b c d u v| ≤
      max (max |realBilinear a b c d x y| |realBilinear a b c d x Y|)
        (max |realBilinear a b c d X y| |realBilinear a b c d X Y|) := by
  have horizontal (w : ℝ) : realBilinear a b c d w v = (a * v + b) * w + (c * v + d) := by
    unfold realBilinear
    ring
  have vertical (w z : ℝ) : realBilinear a b c d w z = (a * w + c) * z + (b * w + d) := by
    unfold realBilinear
    ring
  have h₁ : |realBilinear a b c d u v| ≤
      max |realBilinear a b c d x v| |realBilinear a b c d X v| := by
    simp only [horizontal]
    exact real_affine_abs_upper _ _ _ _ _ hx hX
  have h₂ (w : ℝ) : |realBilinear a b c d w v| ≤
      max |realBilinear a b c d w y| |realBilinear a b c d w Y| := by
    simp only [vertical]
    exact real_affine_abs_upper _ _ _ _ _ hy hY
  exact h₁.trans (max_le ((h₂ x).trans (le_max_left _ _)) ((h₂ X).trans (le_max_right _ _)))

/-- The part of the symmetric kernel without a reweighting. -/
def bareKernel (a b u v : ℝ) : ℝ := u * v - a * (u + v) + b

/-- Reweighting the horizontal profile to make the kernel vanish at the
chosen midpoint of the vertical interval. -/
noncomputable def midpointKernel (a b m u v : ℝ) : ℝ :=
  bareKernel a b u v - (bareKernel a b u m) / (m - 1 / 3) * (v - 1 / 3)

/-- The separation of the midpoint kernel into the two affine factors
used by `eval_p57_exact`. -/
theorem midpoint_kernel_factorization (a b m u v : ℝ) (hm : m ≠ 1 / 3) :
    midpointKernel a b m u v = (((3 * a - 1) * u + a - 3 * b) * (v - m)) / (3 * m - 1) := by
  have hd : 3 * m - 1 ≠ 0 := by intro h; exact hm (by linarith)
  apply (eq_div_iff hd).2
  unfold midpointKernel
  calc
    (bareKernel a b u v - bareKernel a b u m / (m - 1 / 3) * (v - 1 / 3)) *
        (3 * m - 1) = bareKernel a b u v * (3 * m - 1) -
        3 * (bareKernel a b u m / (m - 1 / 3) * (m - 1 / 3)) * (v - 1 / 3) := by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hm)]
      unfold bareKernel
      ring

/-- The midpoint absolute kernel bound used for the two low strip types
in the characteristic-specific source routine. -/
theorem midpoint_kernel_cell_upper (a b m x X y Y u v : ℝ)
    (hm : 1 / 3 < m) (hx : x ≤ u) (hX : u ≤ X) (hy : y ≤ v) (hY : v ≤ Y) :
    |midpointKernel a b m u v| ≤
      (max |(3 * a - 1) * x + a - 3 * b| |(3 * a - 1) * X + a - 3 * b|) *
      (max |y - m| |Y - m|) / (3 * m - 1) := by
  have hd : 0 < 3 * m - 1 := by linarith
  rw [midpoint_kernel_factorization a b m u v hm.ne', abs_div, abs_mul, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  have h₁ : |(3 * a - 1) * u + a - 3 * b| ≤
      max |(3 * a - 1) * x + a - 3 * b| |(3 * a - 1) * X + a - 3 * b| := by
    simpa only [sub_eq_add_neg, add_assoc] using
      real_affine_abs_upper (3 * a - 1) (a - 3 * b) x X u hx hX
  have h₂ : |v - m| ≤ max |y - m| |Y - m| := by
    simpa [sub_eq_add_neg] using real_affine_abs_upper 1 (-m) y Y v hy hY
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

/-- The vertical midpoint denominator in the characteristic-specific
sum is strictly positive under the observed wedge margin, despite downward
rounding of both the lower strip endpoint and the midpoint itself. -/
theorem rounded_midpoint_positive {a : ℚ} (ha : a ≤ 1 / 2)
    (hmargin : (1 : ℚ) / 3 + step < wedge a (leftEnd a - step))
    {x hi : ℤ} (hx : leftEnd a - step ≤ coordinate x) (hhi : verticalLo a x ≤ hi) :
    0 < 3 * coordinate ((verticalLo a x + hi) / 2) - 1 := by
  have hmid : verticalLo a x ≤ (verticalLo a x + hi) / 2 := by
    omega
  have hw := wedge_monotone ha hx
  have hfloor := (floorD_bounds (wedge a (coordinate x))).1
  have hc := coordinate_strictMono.monotone hmid
  change coordinate (floorD (wedge a (coordinate x))) ≤ _ at hc
  linarith

/-- Exact lower-midpoint margins and short corridor endpoint order for the
two characteristic-specific post-breach evaluations. -/
theorem p57_source_corridor_parameters :
    (1 : ℚ) / 3 + step < wedge (5 / 21) (leftEnd (5 / 21) - step) ∧
    (1 : ℚ) / 3 + step < wedge (7 / 43) (leftEnd (7 / 43) - step) ∧
    leftEnd (5 / 21) < 3 / 8 ∧ (3 : ℚ) / 8 < 383 / 1000 ∧ 383 / 1000 < rightEnd (5 / 21) ∧
    leftEnd (7 / 43) < 3 / 8 ∧ (3 : ℚ) / 8 < 385 / 1000 ∧ 385 / 1000 < rightEnd (7 / 43) := by
  norm_num [wedge, leftEnd, rightEnd, step, scale]

/-- Positivity of every denominator factor in the (A_1) corridor correction,
including the possible upward rounding of its right endpoint. -/
theorem corridor_A1_denominators {X : ℚ} (hX : 3 / 8 ≤ X) (hX' : X ≤ 385 / 1000 + step) :
    let d := 1 - 2 * X
    let theta := 2 * X - 3 / 4
    let k := d - theta
    0 < d ∧ 0 < k ∧ 0 < 1 - 3 * d ∧ 0 < 1 - 3 * k := by
  norm_num [step, scale] at hX'
  dsimp
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end OddTwin.Certs.QuadratureGrid
