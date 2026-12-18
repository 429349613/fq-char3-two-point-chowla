module

public import OddTwin.Certs.QuadratureP57Grid
public import OddTwin.Certs.QuadratureAssembly
public import OddTwin.Certs.QuadratureUniversalBridgeAE
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Real-domain coverage of the two characteristic-specific grids

The integer nodes of the actual p5 and p7 routines, not a replaced grid, cover
the post-breach wedge away from its lower boundary. Every covering cell has a
finite source index, positive horizontal and vertical widths, and positive
cutoff and midpoint denominators. These results do not yet compare the
prime-factor measure with the analytic corridor correction.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.P57Grid

open OddTwin.Certs.QuadratureGrid (scale floorD ceilD node Survives verticalLo verticalHi
  leftEnd rightEnd wedge)

theorem coordinate_agrees (x : ℤ) : coordinate x = QuadratureGrid.coordinate x := by
  norm_num [coordinate, D, QuadratureGrid.coordinate, scale]

theorem yBottom_agrees (p : Preset) (x : ℤ) : yBottom p x = verticalLo (alpha p) x := by
  rw [yBottom_eq_floor, verticalLo, floorD, coordinate_agrees]
  rfl

theorem yTop_agrees (x X : ℤ) : yTop x X = verticalHi true x X := by
  exact UniversalBridge.yTop_agrees x X

theorem alpha_range (p : Preset) : 0 ≤ alpha p ∧ alpha p ≤ 1 / 2 := by
  cases p <;> decide +kernel

/-- The exact rational corridor endpoint, represented by an integer without rounding. -/
def corridorEnd (p : Preset) : ℚ := coordinate (endOfCorridor p)

theorem corridorEnd_exact (p : Preset) :
    floorD (corridorEnd p) = endOfCorridor p ∧ ceilD (corridorEnd p) = endOfCorridor p := by
  cases p <;> decide +kernel

/-- The three exact horizontal intervals: below the switch, corridor, and bare. -/
def stripLo (p : Preset) : ℕ → ℚ
  | 0 => leftEnd (alpha p)
  | 1 => 3 / 8
  | _ => corridorEnd p

def stripHi (p : Preset) : ℕ → ℚ
  | 0 => 3 / 8
  | 1 => corridorEnd p
  | _ => rightEnd (alpha p)

theorem xSegment_agrees (p : Preset) {i : ℕ} (hi : i < 3) :
    xSegment p i = (floorD (stripLo p i), ceilD (stripHi p i)) := by
  interval_cases i <;> cases p <;> decide +kernel

theorem strip_order (p : Preset) {i : ℕ} (hi : i < 3) :
    stripLo p i < stripHi p i := by
  interval_cases i <;> cases p <;> decide +kernel

theorem xSlab_agrees (p : Preset) {i : ℕ} (hi : i < 3) (k : ℕ) :
    xSlab p i k =
      (node (floorD (stripLo p i)) (ceilD (stripHi p i)) NX k,
       node (floorD (stripLo p i)) (ceilD (stripHi p i)) NX (k + 1)) := by
  unfold xSlab
  rw [xSegment_agrees p hi]
  simp only [node, Nat.cast_add, Nat.cast_one]

theorem yCell_agrees (lo hi : ℤ) (j : ℕ) :
    yCell lo hi j = (node lo hi NY j, node lo hi NY (j + 1)) := by
  simp only [yCell, node, Nat.cast_add, Nat.cast_one]

/-- The exact characteristic-dependent post-breach region before ignoring
its measure-zero lower boundary. -/
def Retained (p : Preset) (u v : ℝ) : Prop := Survives true (alpha p : ℝ) u v

private theorem exact_strip_choice (p : Preset) {u : ℝ}
    (hl : (leftEnd (alpha p) : ℝ) ≤ u) (hh : u ≤ (rightEnd (alpha p) : ℝ)) :
    ∃ i < 3, (stripLo p i : ℝ) ≤ u ∧ u ≤ (stripHi p i : ℝ) := by
  by_cases h₀ : u ≤ 3 / 8
  · exact ⟨0, by decide, hl, by simpa [stripHi] using h₀⟩
  · by_cases h₁ : u ≤ (corridorEnd p : ℝ)
    · exact ⟨1, by decide, by simpa [stripLo] using (le_of_not_ge h₀), h₁⟩
    · exact ⟨2, by decide, le_of_not_ge h₁, hh⟩

theorem horizontal_cover (p : Preset) {u v : ℝ} (h : Retained p u v) :
    ∃ i k, i < 3 ∧ k < NX ∧
      (stripLo p i : ℝ) ≤ u ∧ u ≤ (stripHi p i : ℝ) ∧
      (coordinate (xSlab p i k).1 : ℝ) ≤ u ∧ u ≤ (coordinate (xSlab p i k).2 : ℝ) ∧
      (xSlab p i k).1 < (xSlab p i k).2 := by
  have ha := alpha_range p
  obtain ⟨hl, hh⟩ := QuadratureGrid.real_wedge_projection ha.1 ha.2 h.lower h.left h.right
  obtain ⟨i, hi, hli, hhi⟩ := exact_strip_choice p hl hh
  obtain ⟨k, hk, hx, hX, hw⟩ := QuadratureGrid.rounded_grid_cover (n := NX)
    (strip_order p hi) (by decide) hli hhi
  refine ⟨i, k, hi, hk, hli, hhi, ?_⟩
  rw [xSlab_agrees p hi k, coordinate_agrees, coordinate_agrees]
  exact ⟨hx, hX, hw⟩

/-- The rectangle whose vertical indices are computed on the slab's actual strip. -/
def modeledYCell (p : Preset) (i k j : ℕ) : ℤ × ℤ :=
  let (x, X) := xSlab p i k
  yCell (yBottom p x) (yTop x X) j

/-- Exactly the source index ranges and acceptance conditions. -/
def Accepted (p : Preset) (i k j : ℕ) : Prop :=
  i < 3 ∧ k < NX ∧ j < NY ∧
    (xSlab p i k).1 < (xSlab p i k).2 ∧
      yBottom p (xSlab p i k).1 < yTop (xSlab p i k).1 (xSlab p i k).2 ∧
      (modeledYCell p i k j).1 < (modeledYCell p i k j).2

instance (p : Preset) (i k j : ℕ) : Decidable (Accepted p i k j) := by
  unfold Accepted
  infer_instance

/-- The finite index type used by the characteristic-specific quadrature. -/
abbrev CellIndex := ℕ × ℕ × ℕ

def actualIndices (p : Preset) : Finset CellIndex :=
  ((Finset.range 3).product ((Finset.range NX).product (Finset.range NY))).filter
    fun r ↦ Accepted p r.1 r.2.1 r.2.2

private theorem mem_filtered_ranges (r s t : ℕ) (ok : CellIndex → Prop) [DecidablePred ok]
    (i k j : ℕ) :
    (i,k,j) ∈ ((Finset.range r).product ((Finset.range s).product (Finset.range t))).filter ok ↔
      (i < r ∧ k < s ∧ j < t) ∧ ok (i,k,j) := by
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]

attribute [local irreducible] actualIndices

theorem mem_actualIndices {p : Preset} {i k j : ℕ} :
    (i,k,j) ∈ actualIndices p ↔ Accepted p i k j := by
  rw [actualIndices, mem_filtered_ranges]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h⟩⟩

/-- Closed rectangle membership, using the actual modeled endpoints. -/
def InCell (p : Preset) (i k j : ℕ) (u v : ℝ) : Prop :=
  (coordinate (xSlab p i k).1 : ℝ) ≤ u ∧ u ≤ (coordinate (xSlab p i k).2 : ℝ) ∧
  (coordinate (modeledYCell p i k j).1 : ℝ) ≤ v ∧
    v ≤ (coordinate (modeledYCell p i k j).2 : ℝ)

/-- Every retained point strictly above the lower wedge has an accepted
finite source index and lies in the corresponding modeled rectangle. -/
theorem covers_above_lower (p : Preset) {u v : ℝ} (h : Retained p u v)
    (hlower : wedge (alpha p : ℝ) u < v) :
    ∃ i k j, (i,k,j) ∈ actualIndices p ∧
      (stripLo p i : ℝ) ≤ u ∧ u ≤ (stripHi p i : ℝ) ∧ InCell p i k j u v := by
  obtain ⟨i, k, hi, hk, hli, hhi, hx, hX, hw⟩ := horizontal_cover p h
  generalize hSlab : xSlab p i k = z at hx hX hw
  obtain ⟨x, X⟩ := z
  rw [coordinate_agrees] at hx hX
  have ha := (alpha_range p).2
  have haR : (alpha p : ℝ) ≤ 1 / 2 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr ha
    norm_num at hc ⊢
    exact hc
  obtain ⟨hbot, htop⟩ := QuadratureGrid.vertical_strip_cover ha hx hX h
  have hfloor : (QuadratureGrid.coordinate (verticalLo (alpha p) x) : ℝ) ≤
      wedge (alpha p : ℝ) (QuadratureGrid.coordinate x : ℝ) := by
    have hf := Rat.cast_le (K := ℝ) |>.mpr
      (QuadratureGrid.floorD_bounds (wedge (alpha p) (QuadratureGrid.coordinate x))).2
    simpa only [verticalLo, wedge, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
      Rat.cast_ofNat] using hf
  have hbot' := hfloor.trans_lt ((QuadratureGrid.wedge_monotone haR hx).trans_lt hlower)
  have hwidth : verticalLo (alpha p) x < verticalHi true x X :=
    QuadratureGrid.coordinate_strictMono.lt_iff_lt.mp
      (Rat.cast_lt.mp (hbot'.trans_le htop))
  obtain ⟨j, hj, hy, hY, hwy⟩ := QuadratureGrid.grid_cover (n := NY) hwidth
    (by decide) hbot htop
  have hcell :
      modeledYCell p i k j =
        (node (verticalLo (alpha p) x) (verticalHi true x X) NY j,
          node (verticalLo (alpha p) x) (verticalHi true x X) NY (j + 1)) := by
    unfold modeledYCell
    rw [hSlab]
    simp only [yCell_agrees, yBottom_agrees, yTop_agrees]
  refine ⟨i, k, j, mem_actualIndices.mpr ?_, hli, hhi, ?_⟩
  · unfold Accepted
    rw [hSlab, hcell, yBottom_agrees, yTop_agrees]
    exact ⟨hi, hk, hj, hw, hwidth, hwy⟩
  · unfold InCell
    rw [hSlab, hcell]
    simp only [coordinate_agrees]
    exact ⟨hx, hX, hy, hY⟩

private theorem yBottom_ge_x (p : Preset) (x : ℤ) (hx : x ≤ 410000000) :
    x ≤ yBottom p x := by
  have hd : 0 ≤ D - 2*x := by unfold D; omega
  have hp : 0 ≤ alphaNum p := by cases p <;> decide
  have hq := Int.ediv_nonneg (mul_nonneg hp hd) (by positivity : (0 : ℤ) ≤ alphaDen p)
  unfold yBottom
  omega

/-- Integer positivity margins for all admitted cells and their chosen midpoint.
They cover the base denominator in both branches and the additional midpoint
denominator in the centered branch. -/
theorem accepted_margins (p : Preset) {i k j : ℕ} (h : Accepted p i k j) :
    let (x, X) := xSlab p i k
    let (y, Y) := modeledYCell p i k j
    let m := midpoint (yBottom p x) (yTop x X)
    0 < x ∧ 0 < y ∧ 0 < D - 2 * X ∧ 0 < D - 3 * X + y ∧ 0 < 3 * m - D ∧ 0 < Y := by
  obtain ⟨hi, hk, hj, hwx, hwy, hw⟩ := h
  have hXS := xSlab_bounds p i k hi hk
  generalize hSlab : xSlab p i k = z at hwx hwy hXS ⊢
  obtain ⟨x, X⟩ := z
  dsimp only at hwx hwy hXS ⊢
  have hYS := yCell_bounds p x X j hj hXS.1 (hwx.le.trans hXS.2) hwy.le
  have hm := (P57.floorMidpoint_bounds _ _ hwy.le).1
  have hb := yBottom_ge_x p x (hwx.le.trans hXS.2)
  have hmd : 0 < 3 * midpoint (yBottom p x) (yTop x X) - D := by
    unfold midpoint D
    omega
  have he : modeledYCell p i k j = yCell (yBottom p x) (yTop x X) j := by
    unfold modeledYCell
    rw [hSlab]
  rw [he] at hw ⊢
  generalize hYCell : yCell (yBottom p x) (yTop x X) j = w at hYS hw ⊢
  obtain ⟨y, Y⟩ := w
  dsimp only at hYS hw ⊢
  unfold D
  exact ⟨by omega, by omega, by omega, by omega, hmd, by omega⟩

/-- Arithmetic denominator positivity of the exact cell price in each modeled
branch (independent of how the integer log values were supplied). -/
theorem accepted_fraction_den_positive (anchor : ℕ → ℤ) (p : Preset)
    {i k j : ℕ} (h : Accepted p i k j) :
    let (x, X) := xSlab p i k
    let (y, Y) := modeledYCell p i k j
    let m := midpoint (yBottom p x) (yTop x X)
    0 < (cellFraction anchor p i x X m y Y).2 := by
  have hm := accepted_margins p h
  generalize hs : xSlab p i k = z at hm ⊢
  generalize ht : modeledYCell p i k j = w at hm ⊢
  obtain ⟨x,X⟩ := z
  obtain ⟨y,Y⟩ := w
  dsimp only at hm ⊢
  rcases hm with ⟨hx, hy, hd, _, hm, _⟩
  unfold cellFraction
  dsimp only
  split
  · exact P57.cell_denominator_pos _ _ _ _ _ _ _ (by decide) hm hd hx hy (by decide)
  · unfold logarithmicDen
    have hQ : 0 < Q := by decide
    have hL : 0 < logScale := by decide
    positivity

/-- Every retained point has its vertical coordinate beyond the corridor.
Thus no vertical centered mark is used in the two horizontal centered strips. -/
theorem retained_above_corridor (p : Preset) {u v : ℝ} (h : Retained p u v) :
    (corridorEnd p : ℝ) < v := by
  have hmargin : corridorEnd p < wedge (alpha p) (leftEnd (alpha p)) := by
    cases p <;> decide +kernel
  have hmarginR :
      (corridorEnd p : ℝ) < wedge (alpha p : ℝ) (leftEnd (alpha p) : ℝ) := by
    simpa only [wedge, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hmargin
  have ha := alpha_range p
  have haR : (alpha p : ℝ) ≤ 1 / 2 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr ha.2
    norm_num at hc ⊢
    exact hc
  obtain ⟨hl, _⟩ :=
    QuadratureGrid.real_wedge_projection ha.1 ha.2 h.lower h.left h.right
  exact hmarginR.trans_le ((QuadratureGrid.wedge_monotone haR hl).trans h.lower)

/-- The centered strips are on or below the corridor end, while the bare
strip starts at it. The common closed boundary may be ignored for integration. -/
theorem strip_branch_limits (p : Preset) {i : ℕ} (hi : i < 3) {u : ℝ}
    (hlo : (stripLo p i : ℝ) ≤ u) (hhi : u ≤ (stripHi p i : ℝ)) :
    (i < 2 → u ≤ (corridorEnd p : ℝ)) ∧ (i = 2 → (corridorEnd p : ℝ) ≤ u) := by
  constructor
  · intro h
    have he : stripHi p i ≤ corridorEnd p := by
      interval_cases i <;> cases p <;> decide +kernel
    exact hhi.trans (Rat.cast_le.mpr he)
  · rintro rfl
    exact hlo

/-- Each accepted index appears in the actual fraction transcript of its slab. -/
theorem accepted_in_transcript (anchor : ℕ → ℤ) (p : Preset)
    {i k j : ℕ} (h : Accepted p i k j) :
    let (x,X) := xSlab p i k
    let (y,Y) := modeledYCell p i k j
    let m := midpoint (yBottom p x) (yTop x X)
    let (n,d) := cellFraction anchor p i x X m y Y
    (y,Y,n,d) ∈ slabTranscript anchor p i k := by
  obtain ⟨_, _, hj, hwx, hwy, hw⟩ := h
  unfold modeledYCell at hw ⊢
  unfold slabTranscript
  generalize hs : xSlab p i k = z at hwx hwy hw ⊢
  obtain ⟨x, X⟩ := z
  dsimp only at hwx hwy hw ⊢
  rw [ite_eq_right (not_or_intro (not_le.mpr hwx) (not_le.mpr hwy))]
  exact List.mem_filterMap.mpr
    ⟨j, List.mem_range.mpr hj, by
      rcases he : yCell (yBottom p x) (yTop x X) j with ⟨y,Y⟩
      simp only [he] at hw ⊢
      rw [ite_eq_left hw]⟩

/-- A corridor slab lies between the two exact integer switches, with no
rounding displacement at either end. -/
theorem corridor_slab_bounds (p : Preset) {k : ℕ} (hk : k < NX) :
    c38 ≤ (xSlab p 1 k).1 ∧ (xSlab p 1 k).2 ≤ endOfCorridor p := by
  have hlo : c38 ≤ endOfCorridor p := by cases p <;> decide
  have hn : 0 < NX := by decide
  have he : xSlab p 1 k =
      (node c38 (endOfCorridor p) NX k, node c38 (endOfCorridor p) NX (k+1)) := by
    simp only [xSlab, xSegment, node, Nat.cast_add, Nat.cast_one]
  obtain ⟨h0, hN⟩ := QuadratureGrid.node_endpoints c38 (endOfCorridor p) hn
  have hmono := QuadratureGrid.node_monotone hlo hn
  rw [he]
  exact ⟨by simpa only [h0] using hmono (Nat.zero_le k),
    by simpa only [hN] using hmono (Nat.succ_le_of_lt hk)⟩

/-- The A1 factor is nonnegative at each actual corridor slab endpoint,
with its analytic denominator factors positive. -/
theorem corridor_A1_nonnegative (p : Preset) {k : ℕ} (hk : k < NX) :
    0 ≤ A1 (coordinate (xSlab p 1 k).2) := by
  obtain ⟨hl, hX⟩ := corridor_slab_bounds p hk
  have hseg : (xSlab p 1 k).1 ≤ (xSlab p 1 k).2 := by
    rw [xSlab_agrees p (i := 1) (by decide)]
    have hidx : floorD (stripLo p 1) ≤ ceilD (stripHi p 1) := by cases p <;> decide +kernel
    exact QuadratureGrid.node_monotone hidx (by decide : 0 < NX) (Nat.le_succ k)
  have hm (a b : ℤ) (h : a ≤ b) : coordinate a ≤ coordinate b := by
    rw [coordinate_agrees, coordinate_agrees]
    exact QuadratureGrid.coordinate_strictMono.monotone h
  have hs : coordinate c38 = 3 / 8 := by decide +kernel
  have hLo : (3 : ℚ) / 8 ≤ coordinate (xSlab p 1 k).2 := hs ▸ hm _ _ (hl.trans hseg)
  have hCorr : corridorEnd p ≤ (385 : ℚ) / 1000 + QuadratureGrid.step := by cases p <;> decide +kernel
  have hHi := (hm _ _ hX).trans hCorr
  have hp := QuadratureGrid.corridor_A1_denominators hLo hHi
  dsimp only at hp
  rcases hp with ⟨hd, hk', hd', hk''⟩
  unfold A1
  dsimp only
  positivity

/-- Clearing the reduced rational denominator gives the exact fine-grid
fraction carried in the source's correction slot. -/
theorem correction_fraction_scale (p : Preset) (x X m : ℤ) :
    let (n,d) := correctionFraction p x X m
    0 < d ∧ (n : ℚ) / d = (unit : ℚ) * correctionValue p x X m := by
  let q := correctionValue p x X m
  change (0 : ℤ) < q.den ∧ ((q.num * unit : ℤ) : ℚ) / (q.den : ℤ) = (unit : ℚ) * q
  have hq : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hr : (q.num : ℚ) / (q.den : ℤ) = q := by
    rw [← Rat.divInt_eq_div]
    exact Rat.num_divInt_den q
  refine ⟨by exact_mod_cast hq, ?_⟩
  rw [Int.cast_mul, mul_comm (q.num : ℚ) (unit : ℚ), mul_div_assoc, hr]

/-- An accepted centered corridor cell has the source's single correction
slot in its slab. The slot is nonnegative and is priced at the exact scale.
The assertion is purely algebraic, not yet a prime-factor error estimate. -/
theorem accepted_corridor_correction (p : Preset) {k j : ℕ} (h : Accepted p 1 k j) :
    let (x,X) := xSlab p 1 k
    let m := midpoint (yBottom p x) (yTop x X)
    let (n,d) := correctionFraction p x X m
    slabCorrection p 1 k = some (n,d) ∧
      0 < d ∧ (n : ℚ) / d = (unit : ℚ) * correctionValue p x X m ∧
      0 ≤ correctionValue p x X m := by
  have hA := corridor_A1_nonnegative p h.2.1
  have hpos := (accepted_margins p h)
  obtain ⟨_, _, _, hx, hy, _⟩ := h
  unfold slabCorrection
  generalize hs : xSlab p 1 k = z at hA hpos hx hy ⊢
  obtain ⟨x,X⟩ := z
  generalize ht : modeledYCell p 1 k j = w at hpos
  obtain ⟨y,Y⟩ := w
  dsimp only at hA hpos hx hy ⊢
  have hxR : 0 < coordinate x := by
    unfold coordinate
    exact div_pos (by exact_mod_cast hpos.1) (by norm_num [D])
  have hXx : coordinate x ≤ coordinate X := by
    rw [coordinate_agrees, coordinate_agrees]
    exact QuadratureGrid.coordinate_strictMono.monotone hx.le
  have hV : 0 ≤ correctionValue p x X (midpoint (yBottom p x) (yTop x X)) := by
    unfold correctionValue
    dsimp only
    exact div_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hXx))
        ((abs_nonneg _).trans (le_max_left _ _))) hA) hxR.le
  have hex := correction_fraction_scale p x X (midpoint (yBottom p x) (yTop x X))
  dsimp only at hex
  exact ⟨by simp [hx, hy], hex.1, hex.2, hV⟩

open MeasureTheory

/-- The strict lower-wedge condition loses only the graph of one affine
function, whose vertical sections are singletons. -/
theorem lower_wedge_null (p : Preset) :
    (volume : Measure (ℝ × ℝ)) {z | z.2 = wedge (alpha p : ℝ) z.1} = 0 := by
  let f : ℝ → ℝ := wedge (alpha p : ℝ)
  have hf : Continuous f := by
    change Continuous (fun u : ℝ => u + (alpha p : ℝ) * (1 - 2 * u))
    fun_prop
  change (volume : Measure (ℝ × ℝ)) {z | z.2 = f z.1} = 0
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 = f z.1} :=
    (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) {z | z.2 = f z.1} = 0
  rw [Measure.prod_apply hm]
  have he (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = f z.1} = {f x} := by
    ext y
    rfl
  simp [he]

/-- Almost every retained point is strictly inside an actual grid rectangle;
it uses a centered strip below the corridor end and the bare strip above it. -/
theorem actual_grid_cover_ae (p : Preset) :
    ∀ᵐ z : ℝ × ℝ ∂volume, Retained p z.1 z.2 →
      ∃ i k j, (i,k,j) ∈ actualIndices p ∧
        (stripLo p i : ℝ) ≤ z.1 ∧ z.1 ≤ (stripHi p i : ℝ) ∧
        (coordinate (xSlab p i k).1 : ℝ) < z.1 ∧
        z.1 < (coordinate (xSlab p i k).2 : ℝ) ∧
        (coordinate (modeledYCell p i k j).1 : ℝ) < z.2 ∧
        z.2 < (coordinate (modeledYCell p i k j).2 : ℝ) := by
  have hb : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ wedge (alpha p : ℝ) z.1 := by
    rw [ae_iff]
    simpa only [not_not] using lower_wedge_null p
  filter_upwards [hb, UniversalBridge.ae_away_from_grid] with z hne hg
  intro hr
  obtain ⟨i,k,j,hi,hlo,hhi,hx,hX,hy,hY⟩ := covers_above_lower p hr (lt_of_le_of_ne hr.lower hne.symm)
  have haway (w : ℤ) : z.1 ≠ (coordinate w : ℝ) ∧ z.2 ≠ (coordinate w : ℝ) := by
    simpa only [coordinate_agrees] using hg w
  exact ⟨i,k,j,hi,hlo,hhi, lt_of_le_of_ne hx (haway _).1.symm,
    lt_of_le_of_ne hX (haway _).1, lt_of_le_of_ne hy (haway _).2.symm, lt_of_le_of_ne hY (haway _).2⟩

end OddTwin.Certs.Quadrature.P57Grid
