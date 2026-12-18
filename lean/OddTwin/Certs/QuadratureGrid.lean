module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Real-domain geometry of the exact rational outer grid

This module treats the grid in the `eval_pwl_exact` and `eval_p57_exact`
routines of the paper's verification scripts. It proves outward rounding,
coverage by nonempty integer-grid cells, the wedge and breach boundaries,
positive cell denominator bounds, and the exact integer normalization.

These are cell-level results. In particular this module does not evaluate
the full grid sums, identify the analytic prime-pair discrepancy with the
integral, or check the separate zero-automorphic stratified-square grid.
-/

@[expose] public section

namespace OddTwin.Certs.QuadratureGrid

/-- The coordinate scale `D_GRID` used in the source routines. -/
def scale : ℚ := 1000000000

/-- The largest possible outward displacement of a grid coordinate. -/
def step : ℚ := 1 / scale

/-- Lower grid index of a rational endpoint. -/
def floorD (t : ℚ) : ℤ := ⌊scale * t⌋

/-- Upper grid index of a rational endpoint. -/
def ceilD (t : ℚ) : ℤ := ⌈scale * t⌉

/-- Decode an integer grid coordinate exactly. -/
def coordinate (i : ℤ) : ℚ := i / scale

private theorem scale_pos : 0 < scale := by norm_num [scale]

/-- Decoding preserves the order of the integer grid. -/
theorem coordinate_strictMono : StrictMono coordinate := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) scale_pos

/-- Rounding down puts a rational endpoint in the next closed grid interval. -/
theorem floorD_bounds (t : ℚ) :
    t - step < coordinate (floorD t) ∧ coordinate (floorD t) ≤ t := by
  unfold step coordinate
  constructor
  · refine (lt_div_iff₀ scale_pos).2 ?_
    rw [sub_mul, one_div_mul_cancel scale_pos.ne']
    simpa only [floorD, mul_comm, sub_lt_iff_lt_add', add_comm] using Int.lt_floor_add_one (scale * t)
  · exact (div_le_iff₀ scale_pos).2 (by simpa only [floorD, mul_comm] using Int.floor_le (scale * t))

/-- Rounding up puts a rational endpoint in the previous closed grid interval. -/
theorem ceilD_bounds (t : ℚ) :
    t ≤ coordinate (ceilD t) ∧ coordinate (ceilD t) < t + step := by
  unfold step coordinate
  constructor
  · exact (le_div_iff₀ scale_pos).2 (by simpa only [ceilD, mul_comm] using Int.le_ceil (scale * t))
  · refine (div_lt_iff₀ scale_pos).2 ?_
    rw [add_mul, one_div_mul_cancel scale_pos.ne']
    simpa only [ceilD, mul_comm] using Int.ceil_lt_add_one (scale * t)

/-- A source strip node, including the integer floor in its subdivision. -/
def node (lo hi : ℤ) (n k : ℕ) : ℤ := lo + ((hi - lo) * (k : ℤ)) / (n : ℤ)

/-- Nodes have no backwards steps when the strip is ordered. -/
theorem node_monotone {lo hi : ℤ} (h : lo ≤ hi) {n : ℕ} (hn : 0 < n) :
    Monotone (node lo hi n) := by
  intro i j hij
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hij' : (i : ℤ) ≤ (j : ℤ) := by exact_mod_cast hij
  unfold node
  have hdiv := Int.ediv_le_ediv hn' (mul_le_mul_of_nonneg_left hij' (sub_nonneg.mpr h))
  omega

/-- The two end nodes are exactly the two rounded endpoints. -/
theorem node_endpoints (lo hi : ℤ) {n : ℕ} (hn : 0 < n) :
    node lo hi n 0 = lo ∧ node lo hi n n = hi := by
  have hn' : (n : ℤ) ≠ 0 := (show 0 < (n : ℤ) by exact_mod_cast hn).ne'
  constructor
  · simp [node]
  · rw [node, Int.mul_ediv_cancel _ hn']
    ring

private theorem exists_nonempty_cell {A : Type*} [LinearOrder A] (f : ℕ → A)
    (n : ℕ) (u : A) (hl : f 0 ≤ u) (hr : u ≤ f n)
    (hwide : f 0 < f n) : ∃ i < n, f i ≤ u ∧ u ≤ f (i + 1) ∧ f i < f (i + 1) := by
  induction n with
  | zero => exact (lt_irrefl _ hwide).elim
  | succ n ih =>
    by_cases hm : u ≤ f n
    · by_cases hn : f 0 < f n
      · obtain ⟨i, hi, h₁, h₂, h₃⟩ := ih hm hn
        exact ⟨i, hi.trans (Nat.lt_succ_self _), h₁, h₂, h₃⟩
      · have hzero : f n ≤ f 0 := le_of_not_gt hn
        exact ⟨n, Nat.lt_succ_self _, hzero.trans hl, hr, hzero.trans_lt hwide⟩
    · exact ⟨n, Nat.lt_succ_self _, (lt_of_not_ge hm).le, hr, (lt_of_not_ge hm).trans_le hr⟩

/-- Subdividing a nonempty integer strip covers every real point in it, even
when some rounded subdivisions had zero width and were skipped. -/
theorem grid_cover {lo hi : ℤ} (h : lo < hi) {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hl : (coordinate lo : ℝ) ≤ u) (hr : u ≤ (coordinate hi : ℝ)) :
    ∃ i < n, (coordinate (node lo hi n i) : ℝ) ≤ u ∧
      u ≤ (coordinate (node lo hi n (i + 1)) : ℝ) ∧
      node lo hi n i < node lo hi n (i + 1) := by
  let f := fun k : ℕ => (coordinate (node lo hi n k) : ℝ)
  obtain ⟨h₀, hₙ⟩ := node_endpoints lo hi hn
  have h₁ : f 0 ≤ u := by simpa [f, h₀] using hl
  have h₂ : u ≤ f n := by simpa [f, hₙ] using hr
  have hw : f 0 < f n := by
    simpa [f, h₀, hₙ] using (Rat.cast_lt (K := ℝ)).mpr (coordinate_strictMono h)
  obtain ⟨k, hk, hkl, hkr, hks⟩ := exists_nonempty_cell f n u h₁ h₂ hw
  refine ⟨k, hk, hkl, hkr, ?_⟩
  exact lt_of_not_ge fun hn => (not_lt_of_ge (Rat.cast_le.mpr
    (coordinate_strictMono.monotone hn))) hks

/-- Outward-rounded subdivision of a rational interval covers it over the reals. -/
theorem rounded_grid_cover {a b : ℚ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    {u : ℝ} (ha : (a : ℝ) ≤ u) (hb : u ≤ (b : ℝ)) :
    ∃ i < n, (coordinate (node (floorD a) (ceilD b) n i) : ℝ) ≤ u ∧
      u ≤ (coordinate (node (floorD a) (ceilD b) n (i + 1)) : ℝ) ∧
      node (floorD a) (ceilD b) n i < node (floorD a) (ceilD b) n (i + 1) := by
  have hl := (floorD_bounds a).2
  have hr := (ceilD_bounds b).1
  have hidx := coordinate_strictMono.lt_iff_lt.mp (hl.trans_lt (hab.trans_le hr))
  exact grid_cover hidx hn ((Rat.cast_le.mpr hl).trans ha) (hb.trans (Rat.cast_le.mpr hr))

/-- All nodes of an outward-rounded strip are at most one grid unit outside
its original interval. -/
theorem rounded_node_bounds {a b : ℚ} (hab : a ≤ b) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    a - step < coordinate (node (floorD a) (ceilD b) n k) ∧
    coordinate (node (floorD a) (ceilD b) n k) < b + step := by
  have hidx := coordinate_strictMono.le_iff_le.mp
    ((floorD_bounds a).2.trans (hab.trans (ceilD_bounds b).1))
  obtain ⟨h₀, hₙ⟩ := node_endpoints (floorD a) (ceilD b) hn
  have hlow : floorD a ≤ node (floorD a) (ceilD b) n k := by
    simpa only [h₀] using node_monotone hidx hn (Nat.zero_le k)
  have hhigh : node (floorD a) (ceilD b) n k ≤ ceilD b := by
    simpa only [hₙ] using node_monotone hidx hn hk
  exact ⟨(floorD_bounds a).1.trans_le (coordinate_strictMono.monotone hlow),
    (coordinate_strictMono.monotone hhigh).trans_lt (ceilD_bounds b).2⟩

/-- The wedge lower graph, used both for exact arithmetic and the real domain. -/
def wedge {R : Type*} [Ring R] (alpha u : R) : R := u + alpha * (1 - 2 * u)

/-- The exact (u)-coordinate of the lower wedge's left-edge intersection. -/
def leftEnd (a : ℚ) : ℚ := (1 + a) / (3 + 2 * a)

/-- The exact (u)-coordinate of the lower wedge's right-edge intersection. -/
def rightEnd (a : ℚ) : ℚ := (3 - 5 * a) / (7 - 10 * a)

/-- The interval used by the three post-breach evaluations. -/
theorem exact_endpoint_examples :
    leftEnd 0 = 1 / 3 ∧ rightEnd 0 = 3 / 7 ∧
    leftEnd (5 / 21) = 26 / 73 ∧ rightEnd (5 / 21) = 38 / 97 ∧
    leftEnd (7 / 43) = 50 / 143 ∧ rightEnd (7 / 43) = 94 / 231 := by
  norm_num [leftEnd, rightEnd]

/-- The intersection equations for the wedge and the two residual-triangle edges. -/
theorem wedge_intersections {a : ℚ} (ha : 0 ≤ a) (hA : a ≤ 1 / 2) :
    wedge a (leftEnd a) = 4 * leftEnd a - 1 ∧
    wedge a (rightEnd a) = (3 - 2 * rightEnd a) / 5 := by
  have hl : 3 + 2 * a ≠ 0 := (show 0 < 3 + 2 * a by linarith).ne'
  have hr : 7 - 10 * a ≠ 0 := (show 0 < 7 - 10 * a by linarith).ne'
  constructor
  · unfold wedge leftEnd
    field_simp
    ring
  · have he : rightEnd a * (7 - 10 * a) = 3 - 5 * a := div_mul_cancel₀ _ hr
    unfold wedge
    linarith only [he]

/-- Every allowed horizontal endpoint is in the universal rational horizontal range. -/
theorem endpoint_range {a : ℚ} (ha : 0 ≤ a) (hA : a ≤ 1 / 2) :
    1 / 3 ≤ leftEnd a ∧ rightEnd a ≤ 3 / 7 := by
  unfold leftEnd rightEnd
  constructor
  · apply (le_div_iff₀ (show 0 < 3 + 2 * a by linarith)).2
    linarith
  · apply (div_le_iff₀ (show 0 < 7 - 10 * a by linarith)).2
    linarith

/-- Within the range of wedge slopes used in the quadrature, its lower graph
is increasing in the horizontal variable. -/
theorem wedge_monotone {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a : R} (ha : a ≤ 1 / 2) : Monotone (wedge a) := by
  intro x y hxy
  unfold wedge
  nlinarith only [mul_nonneg (show 0 ≤ 1 - 2 * a by linarith) (sub_nonneg.mpr hxy)]

/-- The exact horizontal real interval containing the wedge-clipped region. -/
theorem real_wedge_projection {a : ℚ} (ha : 0 ≤ a) (hA : a ≤ 1 / 2) {u v : ℝ}
    (hv : wedge (a : ℝ) u ≤ v) (hleft : v ≤ 4 * u - 1)
    (hright : v ≤ (3 - 2 * u) / 5) :
    (leftEnd a : ℝ) ≤ u ∧ u ≤ (rightEnd a : ℝ) := by
  have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have hA' : (a : ℝ) ≤ 1 / 2 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hA
    norm_num at hc ⊢
    exact hc
  have hl : 0 < (3 : ℝ) + 2 * a := by linarith
  have hr : 0 < (7 : ℝ) - 10 * a := by linarith
  unfold leftEnd rightEnd
  push_cast
  constructor
  · apply (div_le_iff₀ hl).2
    unfold wedge at hv
    linarith
  · apply (le_div_iff₀ hr).2
    unfold wedge at hv
    linarith

/-- The source's integer coordinate of the (3/8) break. -/
def switchIndex : ℤ := 375000000

/-- There is no rounding displacement at the breach/affine switch. -/
theorem switch_exact :
    coordinate switchIndex = 3 / 8 ∧ floorD (3 / 8) = switchIndex ∧
      ceilD (3 / 8) = switchIndex := by
  norm_num [coordinate, switchIndex, scale, floorD, ceilD]

/-- The actual real domain entering a post- or pre-breach outer quadrature. -/
structure Survives (breach : Bool) (a u v : ℝ) : Prop where
  lower : wedge a u ≤ v
  left : v ≤ 4 * u - 1
  right : v ≤ (3 - 2 * u) / 5
  notDeleted : breach = true → 3 / 8 ≤ u → ¬ (9 < 14 * u + 8 * v ∧ 3 < u + 6 * v)

/-- The complement of the strict breach removal is the maximum of the two
upper lines, not their minimum. -/
theorem breach_complement (u v : ℝ) :
    (¬ (9 < 14 * u + 8 * v ∧ 3 < u + 6 * v)) ↔
    v ≤ max ((9 - 14 * u) / 8) ((3 - u) / 6) := by
  rw [not_and_or, le_max_iff]
  push Not
  exact or_congr ⟨by intro h; linarith, by intro h; linarith⟩
    ⟨by intro h; linarith, by intro h; linarith⟩

/-- Exactly the lower vertical grid index used in a source strip. -/
def verticalLo (a : ℚ) (x : ℤ) : ℤ := floorD (wedge a (coordinate x))

/-- Exactly the upper vertical grid index used in a source strip. -/
def verticalHi (breach : Bool) (x X : ℤ) : ℤ :=
  let pre := min (ceilD (4 * coordinate X - 1)) (ceilD ((3 - 2 * coordinate x) / 5))
  if breach && decide (switchIndex ≤ x) then
    min pre (max (ceilD ((9 - 14 * coordinate x) / 8)) (ceilD ((3 - coordinate x) / 6)))
  else pre

private theorem coordinate_min_real (i j : ℤ) :
    (coordinate (min i j) : ℝ) = min (coordinate i : ℝ) (coordinate j : ℝ) := by
  rcases le_total i j with h | h
  · simp only [min_eq_left h, min_eq_left (Rat.cast_le.mpr (coordinate_strictMono.monotone h))]
  · simp only [min_eq_right h, min_eq_right (Rat.cast_le.mpr (coordinate_strictMono.monotone h))]

/-- The source's outward vertical rounding encloses every retained point
of an arbitrary horizontal strip. It is sound even for a strip straddling
the (3/8) switch, where no breach clipping is used. -/
theorem vertical_strip_cover {breach : Bool} {a : ℚ} (ha : a ≤ 1 / 2) {x X : ℤ}
    {u v : ℝ} (hx : (coordinate x : ℝ) ≤ u) (hX : u ≤ (coordinate X : ℝ))
    (h : Survives breach (a : ℝ) u v) :
    (coordinate (verticalLo a x) : ℝ) ≤ v ∧ v ≤ (coordinate (verticalHi breach x X) : ℝ) := by
  have ha' : (a : ℝ) ≤ 1 / 2 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr ha
    norm_num at hc ⊢
    exact hc
  have hl : (coordinate (verticalLo a x) : ℝ) ≤ wedge (a : ℝ) (coordinate x : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr (floorD_bounds (wedge a (coordinate x))).2
    simpa [verticalLo, wedge] using hc
  refine ⟨hl.trans ((wedge_monotone ha' hx).trans h.lower), ?_⟩
  have h₁ : 4 * (coordinate X : ℝ) - 1 ≤ (coordinate (ceilD (4 * coordinate X - 1)) : ℝ) := by
    exact_mod_cast (ceilD_bounds (4 * coordinate X - 1)).1
  have h₂ : (3 - 2 * (coordinate x : ℝ)) / 5 ≤
      (coordinate (ceilD ((3 - 2 * coordinate x) / 5)) : ℝ) := by
    exact_mod_cast (ceilD_bounds ((3 - 2 * coordinate x) / 5)).1
  have hpre : v ≤ (coordinate (min (ceilD (4 * coordinate X - 1))
      (ceilD ((3 - 2 * coordinate x) / 5))) : ℝ) := by
    rw [coordinate_min_real]
    exact le_min (by linarith [h.left]) (by linarith [h.right])
  unfold verticalHi
  dsimp only
  split
  · rename_i hb
    have hcut : breach = true ∧ switchIndex ≤ x := by simpa using hb
    have hswitch : (3 : ℝ) / 8 ≤ (coordinate x : ℝ) := by
      have he : (coordinate switchIndex : ℝ) = 3 / 8 := by norm_num [coordinate, switchIndex, scale]
      rw [← he]
      exact Rat.cast_le.mpr (coordinate_strictMono.monotone hcut.2)
    have hnd := h.notDeleted hcut.1 (hswitch.trans hx)
    have he := (breach_complement u v).mp hnd
    rw [coordinate_min_real]
    refine le_min hpre ?_
    rcases le_max_iff.mp he with hv | hv
    · have ha₁ : (9 - 14 * (coordinate x : ℝ)) / 8 ≤
          (coordinate (ceilD ((9 - 14 * coordinate x) / 8)) : ℝ) := by
        exact_mod_cast (ceilD_bounds ((9 - 14 * coordinate x) / 8)).1
      exact (show v ≤ (coordinate (ceilD ((9 - 14 * coordinate x) / 8)) : ℝ) by linarith).trans
        (Rat.cast_le.mpr (coordinate_strictMono.monotone (le_max_left _ _)))
    · have ha₁ : (3 - (coordinate x : ℝ)) / 6 ≤
          (coordinate (ceilD ((3 - coordinate x) / 6)) : ℝ) := by
        exact_mod_cast (ceilD_bounds ((3 - coordinate x) / 6)).1
      exact (show v ≤ (coordinate (ceilD ((3 - coordinate x) / 6)) : ℝ) by linarith).trans
        (Rat.cast_le.mpr (coordinate_strictMono.monotone (le_max_right _ _)))
  · exact hpre

/-- A positive-width base vertical subdivision covers the strip enclosure. -/
theorem vertical_grid_cover {breach : Bool} {a : ℚ} (ha : a ≤ 1 / 2) {x X : ℤ}
    {u v : ℝ} (hx : (coordinate x : ℝ) ≤ u) (hX : u ≤ (coordinate X : ℝ))
    (h : Survives breach (a : ℝ) u v) {n : ℕ} (hn : 0 < n)
    (hwidth : verticalLo a x < verticalHi breach x X) :
    ∃ j < n, (coordinate (node (verticalLo a x) (verticalHi breach x X) n j) : ℝ) ≤ v ∧
      v ≤ (coordinate (node (verticalLo a x) (verticalHi breach x X) n (j + 1)) : ℝ) ∧
      node (verticalLo a x) (verticalHi breach x X) n j <
        node (verticalLo a x) (verticalHi breach x X) n (j + 1) := by
  obtain ⟨hvlo, hvhi⟩ := vertical_strip_cover ha hx hX h
  exact grid_cover hwidth hn hvlo hvhi

/-- For an interior point of a vertical cell in a knot interval, the corresponding
affine branch is in the Python routine's overlap filter. -/
theorem rounded_knots_overlap {y Y : ℤ} {k K : ℚ} {v : ℝ}
    (hy : (coordinate y : ℝ) < v) (hY : v < (coordinate Y : ℝ))
    (hk : (k : ℝ) ≤ v) (hK : v ≤ (K : ℝ)) :
    y < ceilD K ∧ floorD k < Y := by
  constructor
  · have hb : v ≤ (coordinate (ceilD K) : ℝ) :=
      hK.trans (Rat.cast_le.mpr (ceilD_bounds K).1)
    exact coordinate_strictMono.lt_iff_lt.mp (Rat.cast_lt.mp (hy.trans_le hb))
  · have hb : (coordinate (floorD k) : ℝ) ≤ v :=
      (Rat.cast_le.mpr (floorD_bounds k).2).trans hk
    exact coordinate_strictMono.lt_iff_lt.mp (Rat.cast_lt.mp (hb.trans_lt hY))

/-- The asymmetric branch test at (3/8) includes the branch of every point
in the open vertical cell, away from the switch itself. -/
theorem switch_branch_overlap {y Y : ℤ} {v : ℝ}
    (hy : (coordinate y : ℝ) < v) (hY : v < (coordinate Y : ℝ)) :
    (v < 3 / 8 → y < switchIndex) ∧ (3 / 8 < v → switchIndex < Y) := by
  have he : (coordinate switchIndex : ℝ) = 3 / 8 := by norm_num [coordinate, switchIndex, scale]
  constructor <;> intro hv
  · exact coordinate_strictMono.lt_iff_lt.mp (Rat.cast_lt.mp (hy.trans (he ▸ hv)))
  · exact coordinate_strictMono.lt_iff_lt.mp (Rat.cast_lt.mp ((he ▸ hv).trans hY))


/-- The smallest value of (1-2u) on a rectangle whose right edge is (X). -/
def dLower (X : ℤ) : ℚ := 1 - 2 * coordinate X

/-- The smallest value of (1-3u+v) on a rectangle with right/lower edges (X,y). -/
def dPrimeLower (X y : ℤ) : ℚ := 1 - 3 * coordinate X + coordinate y

/-- Explicit uniform rational margins accounting for two outward roundings. -/
theorem cell_rational_margins {a : ℚ} (ha : 0 ≤ a) {x X y : ℤ} (hxX : x ≤ X)
    (hx : 1 / 3 - step ≤ coordinate x) (hX : coordinate X ≤ 3 / 7 + step)
    (hy : verticalLo a x ≤ y) :
    1 / 3 - 2 * step < coordinate y ∧
    1 / 7 - 2 * step ≤ dLower X ∧ 1 / 21 - 5 * step < dPrimeLower X y := by
  have ht : coordinate x ≤ coordinate X := coordinate_strictMono.monotone hxX
  have hhalf : (3 : ℚ) / 7 + step < 1 / 2 := by norm_num [step, scale]
  have hg : coordinate x ≤ wedge a (coordinate x) := by
    unfold wedge
    linarith [mul_nonneg ha (show 0 ≤ 1 - 2 * coordinate x by linarith)]
  have hy₀ : wedge a (coordinate x) - step < coordinate y :=
    (floorD_bounds (wedge a (coordinate x))).1.trans_le (coordinate_strictMono.monotone hy)
  have hy₁ : (1 : ℚ) / 3 - 2 * step < coordinate y := by linarith
  unfold dLower dPrimeLower
  exact ⟨hy₁, by linarith, by linarith⟩

/-- Every denominator used in either cell envelope is strictly positive. -/
theorem cell_denominators_from_margins {a : ℚ} (ha : 0 ≤ a) {x X y : ℤ} (hxX : x ≤ X)
    (hx : 1 / 3 - step ≤ coordinate x) (hX : coordinate X ≤ 3 / 7 + step)
    (hy : verticalLo a x ≤ y) :
    0 < coordinate x ∧ 0 < coordinate y ∧ 0 < dLower X ∧ 0 < dPrimeLower X y := by
  obtain ⟨h₁, h₂, h₃⟩ := cell_rational_margins ha hxX hx hX hy
  norm_num [step, scale] at hx h₁ h₂ h₃
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- At any accepted horizontal subcell with endpoints in the wedge projection
and any refined vertical subcell starting no lower than the actual integer
vertical strip, no cell denominator can vanish. -/
theorem accepted_cell_denominators {a lo hi : ℚ} (ha : 0 ≤ a) (hA : a ≤ 1 / 2)
    (hl : leftEnd a ≤ lo) (hh : hi ≤ rightEnd a) (hlohi : lo ≤ hi) {n k : ℕ}
    (hk : k < n) {y : ℤ} (hy : verticalLo a (node (floorD lo) (ceilD hi) n k) ≤ y) :
    let x := node (floorD lo) (ceilD hi) n k
    let X := node (floorD lo) (ceilD hi) n (k + 1)
    0 < coordinate x ∧ 0 < coordinate y ∧ 0 < dLower X ∧ 0 < dPrimeLower X y := by
  have hn : 0 < n := (Nat.zero_le k).trans_lt hk
  have hix := coordinate_strictMono.le_iff_le.mp
    ((floorD_bounds lo).2.trans (hlohi.trans (ceilD_bounds hi).1))
  obtain ⟨h₁, h₂⟩ := endpoint_range ha hA
  have hl' := (rounded_node_bounds hlohi hn hk.le).1
  have hh' := (rounded_node_bounds hlohi hn (Nat.succ_le_iff.mpr hk)).2
  have hmon := node_monotone hix hn (Nat.le_succ k)
  dsimp only
  exact cell_denominators_from_margins ha hmon (by linarith) (by linarith) hy

/-- Interior assumptions on the refined rectangle give the cell's advertised
lower cutoffs at every real point of its closure. -/
theorem real_cutoff_bounds {u v : ℝ} {X y : ℤ}
    (hX : u ≤ (coordinate X : ℝ)) (hy : (coordinate y : ℝ) ≤ v) :
    (dLower X : ℝ) ≤ 1 - 2 * u ∧ (dPrimeLower X y : ℝ) ≤ 1 - 3 * u + v := by
  unfold dLower dPrimeLower
  push_cast
  constructor <;> linarith

/-- Uniform cell ratios that replace the variable ratios in the two density
terms by the correct corner and cutoff values. -/
theorem cell_ratio_upper {u v X Y y d dd : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : u ≤ X) (hY : v ≤ Y) (hy : y ≤ v)
    (hd : 0 < d) (hdd : 0 < dd) (hdlo : d ≤ 1 - 2 * X)
    (hddlo : dd ≤ 1 - 3 * X + y) :
    v / (1 - 2 * u) ≤ Y / d ∧ u / (1 - 3 * u + v) ≤ X / dd := by
  have hd' : d ≤ 1 - 2 * u := by linarith
  have hdd' : dd ≤ 1 - 3 * u + v := by linarith
  constructor
  · apply (div_le_div_iff₀ (hd.trans_le hd') hd).2
    exact (mul_le_mul_of_nonneg_right hY hd.le).trans
      (mul_le_mul_of_nonneg_left hd' (hv.trans hY))
  · apply (div_le_div_iff₀ (hdd.trans_le hdd') hdd).2
    exact (mul_le_mul_of_nonneg_right hX hdd.le).trans
      (mul_le_mul_of_nonneg_left hdd' (hu.trans hX))

/-- The logarithmic term, with the script's explicit (t>2) gate.
For (tgeq 1) it agrees with the positive part of (log(t-1)). -/
noncomputable def logDensity (t : ℝ) : ℝ := if 2 < t then Real.log (t - 1) else 0

/-- The rational polynomial replacement for the logarithmic density term. -/
def polyDensity {R : Type*} [Ring R] [LinearOrder R] (t : R) : R := max 0 (t - 2)

/-- The gated logarithmic density is nonnegative and increasing on the real line. -/
theorem logDensity_mono : Monotone logDensity := by
  intro x y hxy
  unfold logDensity
  by_cases hx : 2 < x
  · rw [ite_eq_left hx, ite_eq_left (hx.trans_le hxy)]
    exact Real.log_le_log (by linarith) (by linarith)
  · by_cases hy : 2 < y
    · rw [ite_eq_right hx, ite_eq_left hy]
      exact Real.log_nonneg (by linarith)
    · rw [ite_eq_right hx, ite_eq_right hy]

/-- Matching the source gate to the positive-part notation on its genuine domain. -/
theorem logDensity_eq_positive_part {t : ℝ} (ht : 1 ≤ t) :
    logDensity t = max 0 (Real.log (t - 1)) := by
  unfold logDensity
  by_cases h : 2 < t
  · rw [ite_eq_left h, max_eq_right (Real.log_nonneg (by linarith))]
  · rw [ite_eq_right h]
    by_cases he : t = 1
    · simp [he]
    · rw [max_eq_left (Real.log_nonpos (by linarith [lt_of_le_of_ne ht (Ne.symm he)])
        (by linarith [le_of_not_gt h]))]

/-- The rational density bound follows from the elementary logarithmic tangent
inequality. It holds on the entire gated domain. -/
theorem logDensity_le_poly (t : ℝ) : logDensity t ≤ polyDensity t := by
  unfold logDensity polyDensity
  by_cases h : 2 < t
  · rw [ite_eq_left h]
    exact (show Real.log (t - 1) ≤ t - 2 by
      have hh := Real.log_le_sub_one_of_pos (show 0 < t - 1 by linarith)
      linarith).trans (le_max_right _ _)
  · rw [ite_eq_right h]
    exact le_max_left _ _

private theorem positive_part_div (a c : ℚ) (hc : 0 < c) :
    polyDensity (a / c) = max 0 (a - 2 * c) / c := by
  unfold polyDensity
  have he : a / c - 2 = (a - 2 * c) / c := by
    field_simp
  rw [he]
  by_cases h : 0 ≤ a - 2 * c
  · rw [max_eq_right (div_nonneg h hc.le), max_eq_right h]
  · have hx := le_of_not_ge h
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hx hc.le), max_eq_left hx, zero_div]

/-- Exact integer-style numerator of the rational bracket in `eval_pwl_exact`. -/
theorem polynomial_bracket_normalization (X Y d dd : ℚ) (hd : 0 < d) (hdd : 0 < dd) :
    1 + polyDensity (Y / d) + polyDensity (X / dd) =
      (d * dd + max 0 (Y - 2 * d) * dd + max 0 (X - 2 * dd) * d) / (d * dd) := by
  rw [positive_part_div Y d hd, positive_part_div X dd hdd]
  field_simp

/-- Cancellation of all four coordinate-scale powers in either cell sum.
Here (H) is the source's scaled corner maximum and (C/B) is whichever
certified bracket the routine uses. This is the exact, pre-ceiling rational
cell contribution, without any numerical approximation. -/
theorem scaled_cell_price (D Q x y d dx dy H C B : ℚ)
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hd : d ≠ 0) (hB : B ≠ 0) :
    ((142 / 15 : ℚ) * (dx / D) * (dy / D) * (H / (3 * Q * D^2)) /
        ((d / D)^2 * (x / D) * (y / D))) * (C / B) =
      (142 * dx * dy * H * C) / (45 * Q * d^2 * x * y * B) := by
  field_simp
  ring

end OddTwin.Certs.QuadratureGrid
