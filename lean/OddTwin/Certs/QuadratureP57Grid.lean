module

public import OddTwin.Certs.QuadratureP57
public import OddTwin.Certs.QuadratureRounding
public import OddTwin.Certs.QuadratureLogNet
import Mathlib.Tactic.IntervalCases

/-!
# The characteristic-five and -seven post-breach integer grids

An exact model of the two S308 `eval_p57_exact` presets. The 384 by 96
grid, midpoint branch, third-strip four-corner branch, and per-slab A1
corrections are computed from parameters rather than from exported costs.
`anchor` supplies the integer log net; `logGridUpperUnits` is its reference
definition. Transcript sample theorems are regressions, not whole-grid replay.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.P57Grid

inductive Preset
  | five
  | seven
  deriving DecidableEq, Repr

def D : ℤ := 10^9
def unit : ℤ := 10^22
def logScale : ℤ := 10^12
def Q : ℤ := 30000000
def c38 : ℤ := 375000000
def NX : ℕ := 384
def NY : ℕ := 96

def alphaNum : Preset → ℤ
  | .five => 5
  | .seven => 7

def alphaDen : Preset → ℕ
  | .five => 21
  | .seven => 43

def alpha (p : Preset) : ℚ := (alphaNum p : ℚ) / alphaDen p

def aQ : Preset → ℤ
  | .five => 37756 * 300
  | .seven => 37943 * 300

def bQ : Preset → ℤ
  | .five => 1421337 * 3
  | .seven => 1434807 * 3

def endOfCorridor : Preset → ℤ
  | .five => 383000000
  | .seven => 385000000

def coordinate (x : ℤ) : ℚ := (x : ℚ) / D

theorem preset_coefficients :
    alpha .five = 5 / 21 ∧ alpha .seven = 7 / 43 ∧
    (aQ .five : ℚ) / Q = 37756 / 10^5 ∧ (aQ .seven : ℚ) / Q = 37943 / 10^5 ∧
    (bQ .five : ℚ) / Q = 1421337 / 10^7 ∧ (bQ .seven : ℚ) / Q = 1434807 / 10^7 ∧
    coordinate (endOfCorridor .five) = 383 / 1000 ∧
    coordinate (endOfCorridor .seven) = 385 / 1000 := by
  decide +kernel

def xSegment (p : Preset) : ℕ → ℤ × ℤ
  | 0 => (⌊(D : ℚ) * P57.leftEdge (alpha p)⌋, c38)
  | 1 => (c38, endOfCorridor p)
  | 2 => (endOfCorridor p, ⌈(D : ℚ) * P57.rightEdge (alpha p)⌉)
  | _ => (0, 0)

/-- Endpoints of the uniform integer partition within one horizontal strip. -/
def xSlab (p : Preset) (i k : ℕ) : ℤ × ℤ :=
  let (lo, hi) := xSegment p i
  (lo + (hi - lo) * (k : ℤ) / (NX : ℤ), lo + (hi - lo) * ((k : ℤ) + 1) / (NX : ℤ))

/-- The floored sloping lower edge, computed without rational division. -/
def yBottom (p : Preset) (x : ℤ) : ℤ :=
  x + alphaNum p * (D - 2 * x) / (alphaDen p : ℤ)

/-- Exact correspondence of the optimized integer lower edge and the source's
rational floor operation. -/
theorem yBottom_eq_floor (p : Preset) (x : ℤ) :
    yBottom p x = ⌊(D : ℚ) * P57.wedgeLower (alpha p) (coordinate x)⌋ := by
  have hD : (D : ℚ) ≠ 0 := by norm_num [D]
  have ha : (alphaDen p : ℚ) ≠ 0 := by cases p <;> norm_num [alphaDen]
  have h : (D : ℚ) * P57.wedgeLower (alpha p) (coordinate x) =
      (x : ℚ) + ((alphaNum p * (D - 2 * x) : ℤ) : ℚ) / (alphaDen p : ℚ) := by
    simp only [P57.wedgeLower, alpha, coordinate, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
    field_simp
  rw [h, Int.floor_intCast_add, Rat.floor_intCast_div_natCast]
  rfl

/-- The rounded upper edge, including S308's conditional breach clipping. -/
def yTop (x X : ℤ) : ℤ :=
  let h := min (4 * X - D) (ceilDiv (3 * D - 2 * x) 5)
  if c38 ≤ x then min h (max (ceilDiv (9 * D - 14 * x) 8) (ceilDiv (3 * D - x) 6)) else h

def yCell (bot top : ℤ) (j : ℕ) : ℤ × ℤ :=
  (bot + (top - bot) * (j : ℤ) / (NY : ℤ),
    bot + (top - bot) * ((j : ℤ) + 1) / (NY : ℤ))

def midpoint (bot top : ℤ) : ℤ := (bot + top) / 2

/-- The source's integer log interpolation, with a replaceable certified anchor. -/
def ratioUnits (anchor : ℕ → ℤ) (n d : ℤ) : ℤ :=
  anchor (logRatioGridIndex n.toNat d.toNat) + logRatioTangentUnits n.toNat d.toNat

theorem ratioUnits_reference (n d : ℤ) :
    ratioUnits logGridUpperUnits n d = logRatioUpperUnits n.toNat d.toNat := rfl

/-- The fast anchor computes exactly the source's rationally rounded net on
the active positive-ratio branch. -/
theorem ratioUnits_fast_reference (n d : ℤ) (hd : 0 < d) (hn : d ≤ n) :
    ratioUnits logGridFastUpperUnits n d = logRatioUpperUnits n.toNat d.toNat := by
  have hd' : 0 < d.toNat := by omega
  have hn' : d.toNat ≤ n.toNat := by omega
  unfold ratioUnits logRatioUpperUnits
  rw [log_grid_fast_upper_units_eq _ (log_ratio_grid_index_lower _ _ hd' hn')]

def wedgeUnits (anchor : ℕ → ℤ) (xUpper y yUpper : ℤ) : ℤ :=
  let d := D - 2 * xUpper
  let dd := D - 3 * xUpper + y
  logScale + (if 2 * d < yUpper then ratioUnits anchor (yUpper - d) d else 0) +
    (if 2 * dd < xUpper then ratioUnits anchor (xUpper - dd) dd else 0)

def maxCorners (p : Preset) (x X y Y : ℤ) : ℤ :=
  let c := fun u v ↦ |cornerNumerator Q D (aQ p) (bQ p) u v 0 0|
  max (max (c x y) (c x Y)) (max (c X y) (c X Y))

/-- The unrounded fraction at a positive-width cell. Branches 0 and 1
are centered at the slab midpoint; branch 2 uses the four corners. -/
def cellFraction (anchor : ℕ → ℤ) (p : Preset) (i : ℕ)
    (x X m y Y : ℤ) : ℤ × ℤ :=
  let d := D - 2 * X
  let w := wedgeUnits anchor X y Y
  if i < 2 then
    (P57.cellNumerator D unit Q (aQ p) (bQ p) m x X y Y w,
      P57.cellDenominator Q D m d x y logScale)
  else
    (polynomialNum unit (X - x) (Y - y) (maxCorners p x X y Y) w,
      logarithmicDen Q x y d logScale)

/-- Exact rational A1 of the source's per-slab corridor correction. -/
def A1 (X : ℚ) : ℚ :=
  let d := 1 - 2 * X
  let th := 2 * X - 3 / 4
  let k := d - th
  th^2 * (64 / (144 * d^3 * (1 - 3 * d)) + 1 / (6 * k^3 * (1 - 3 * k)))

def correctionValue (p : Preset) (x X m : ℤ) : ℚ :=
  let a : ℚ := (aQ p : ℚ) / Q
  let b : ℚ := (bQ p : ℚ) / Q
  let φ := max |P57.midpointWeight a b (coordinate m) (coordinate x)|
    |P57.midpointWeight a b (coordinate m) (coordinate X)|
  8 * (coordinate X - coordinate x) * φ * A1 (coordinate X) / coordinate x

/-- As in the Python source, reduce the rational correction first, then
multiply its numerator (not its denominator) by the fine-grid scale. -/
def correctionFraction (p : Preset) (x X m : ℤ) : ℤ × ℤ :=
  let c := correctionValue p x X m
  (c.num * unit, c.den)

/-- The optional correction slot comes before the vertical cells of strip 1. -/
def slabCorrection (p : Preset) (i k : ℕ) : Option (ℤ × ℤ) :=
  let (x, X) := xSlab p i k
  let bot := yBottom p x
  let top := yTop x X
  if i = 1 ∧ x < X ∧ bot < top then some (correctionFraction p x X (midpoint bot top))
  else none

/-- Every positive-width source cell in a slab with its exact fraction. -/
def slabTranscript (anchor : ℕ → ℤ) (p : Preset) (i k : ℕ) : List (ℤ × ℤ × ℤ × ℤ) :=
  let (x, X) := xSlab p i k
  let bot := yBottom p x
  let top := yTop x X
  let m := midpoint bot top
  if X ≤ x ∨ top ≤ bot then []
  else (List.range NY).filterMap fun j ↦
    let (y, Y) := yCell bot top j
    if y < Y then
      let (n,d) := cellFraction anchor p i x X m y Y
      some (y,Y,n,d)
    else none

/-- The independently represented fields and fraction of a single source entry. -/
def cellAt (anchor : ℕ → ℤ) (p : Preset) (i k j : ℕ) :
    ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (x, X) := xSlab p i k
  let bot := yBottom p x
  let top := yTop x X
  let (y, Y) := yCell bot top j
  let (n,d) := cellFraction anchor p i x X (midpoint bot top) y Y
  (x,X,y,Y,n,d)

private theorem xSegment_bounds (p : Preset) (i : ℕ) (hi : i < 3) :
    349000000 ≤ (xSegment p i).1 ∧
      (xSegment p i).1 ≤ (xSegment p i).2 ∧ (xSegment p i).2 ≤ 410000000 := by
  interval_cases i <;> cases p <;> decide +kernel

private theorem interp_bounds (lo hi : ℤ) (k n : ℕ) (hk : k ≤ n) (hn : 0 < n)
    (hlo : lo ≤ hi) :
    lo ≤ lo + (hi - lo) * (k : ℤ) / (n : ℤ) ∧ lo + (hi - lo) * (k : ℤ) / (n : ℤ) ≤ hi := by
  have hp : (0 : ℤ) < n := by exact_mod_cast hn
  have hk' : (k : ℤ) ≤ n := by exact_mod_cast hk
  have hn₁ := Int.ediv_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (by positivity : (0 : ℤ) ≤ k)) hp.le
  have hn₂ := Int.ediv_le_of_le_mul hp (mul_le_mul_of_nonneg_left hk' (sub_nonneg.mpr hlo))
  omega

/-- Conservative uniform integer horizontal bounds over all three strips. -/
theorem xSlab_bounds (p : Preset) (i k : ℕ) (hi : i < 3) (hk : k < NX) :
    349000000 ≤ (xSlab p i k).1 ∧ (xSlab p i k).2 ≤ 410000000 := by
  have hb := xSegment_bounds p i hi
  unfold xSlab
  generalize hseg : xSegment p i = z at hb ⊢
  obtain ⟨lo, hi'⟩ := z
  rcases hb with ⟨hl, hle, hu⟩
  have hpos : 0 < NX := by decide
  have hfirst := (interp_bounds lo hi' k NX hk.le hpos hle).1
  have hlast := (interp_bounds lo hi' (k+1) NX hk hpos hle).2
  simp only [Nat.cast_add, Nat.cast_one] at hlast
  exact ⟨hl.trans hfirst, hlast.trans hu⟩

private theorem yBottom_lower (p : Preset) (x : ℤ) (hx : x ≤ 410000000) :
    x ≤ yBottom p x := by
  unfold yBottom
  have hm : 0 ≤ D - 2 * x := by unfold D; omega
  have hp : 0 ≤ alphaNum p := by cases p <;> decide
  have hq := Int.ediv_nonneg (mul_nonneg hp hm) (by positivity : (0 : ℤ) ≤ alphaDen p)
  omega

private theorem yTop_upper (x X : ℤ) (hx : 349000000 ≤ x) : yTop x X ≤ 461000000 := by
  have hh : ceilDiv (3 * D - 2 * x) 5 ≤ 461000000 := by
    unfold ceilDiv D
    omega
  unfold yTop
  dsimp only
  split
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans hh)
  · exact (min_le_right _ _).trans hh

/-- Conservative vertical bounds for the visited vertical cells. -/
theorem yCell_bounds (p : Preset) (x X : ℤ) (j : ℕ) (hj : j < NY)
    (hx : 349000000 ≤ x) (hx' : x ≤ 410000000) (ht : yBottom p x ≤ yTop x X) :
    349000000 ≤ (yCell (yBottom p x) (yTop x X) j).1 ∧
      (yCell (yBottom p x) (yTop x X) j).2 ≤ 461000000 := by
  have hpos : 0 < NY := by decide
  unfold yCell
  exact ⟨hx.trans ((yBottom_lower p x hx').trans (interp_bounds _ _ j NY hj.le hpos ht).1),
    (by
      have hu := (interp_bounds _ _ (j+1) NY hj hpos ht).2
      exact (by simpa only [Nat.cast_add, Nat.cast_one] using hu : _ ≤ yTop x X).trans
        (yTop_upper x X hx))⟩

private theorem active_anchor_bounds (n d : ℤ) (hd : 0 < d) (hn : d ≤ n) (hu : n < 4 * d) :
    512 ≤ logRatioGridIndex n.toNat d.toNat ∧ logRatioGridIndex n.toNat d.toNat < 2048 := by
  have hd' : 0 < d.toNat := by omega
  have hn' : d.toNat ≤ n.toNat := by omega
  have hu' : n.toNat < 4 * d.toNat := by omega
  refine ⟨log_ratio_grid_index_lower _ _ hd' hn', ?_⟩
  unfold logRatioGridIndex
  exact (Nat.div_lt_iff_lt_mul hd').2 (by omega)

/-- The center and edge denominator scales are positive and every active
log interpolation uses an anchor in the finite 512–2047 table. -/
theorem grid_log_range (X y Y : ℤ) (hX : X ≤ 410000000)
    (hy : 349000000 ≤ y) (hY : Y ≤ 461000000) :
    let d := D - 2 * X
    let dd := D - 3 * X + y
    0 < d ∧ 0 < dd ∧
      (2 * d < Y → 512 ≤ logRatioGridIndex (Y-d).toNat d.toNat ∧
        logRatioGridIndex (Y-d).toNat d.toNat < 2048) ∧
      (2 * dd < X → 512 ≤ logRatioGridIndex (X-dd).toNat dd.toNat ∧
        logRatioGridIndex (X-dd).toNat dd.toNat < 2048) := by
  dsimp only
  have hd : 0 < D - 2 * X := by unfold D; omega
  have hdd : 0 < D - 3 * X + y := by unfold D; omega
  exact ⟨hd, hdd,
    fun h ↦ active_anchor_bounds _ _ hd (by omega) (by unfold D; omega),
    fun h ↦ active_anchor_bounds _ _ hdd (by omega) (by unfold D; omega)⟩

/-- Agreement on the finite anchor domain suffices for a cell's wedge price. -/
theorem wedgeUnits_congr (A B : ℕ → ℤ) (X y Y : ℤ)
    (hX : X ≤ 410000000) (hy : 349000000 ≤ y) (hY : Y ≤ 461000000)
    (hA : ∀ k : ℕ, 512 ≤ k → k < 2048 → A k = B k) :
    wedgeUnits A X y Y = wedgeUnits B X y Y := by
  let d := D - 2 * X
  let dd := D - 3 * X + y
  have hb := grid_log_range X y Y hX hy hY
  have h₁ : (if 2*d < Y then ratioUnits A (Y-d) d else 0) =
      (if 2*d < Y then ratioUnits B (Y-d) d else 0) := by
    split
    next h =>
      obtain ⟨hl, hr⟩ := hb.2.2.1 h
      unfold ratioUnits
      rw [hA _ hl hr]
    next => rfl
  have h₂ : (if 2*dd < X then ratioUnits A (X-dd) dd else 0) =
      (if 2*dd < X then ratioUnits B (X-dd) dd else 0) := by
    split
    next h =>
      obtain ⟨hl, hr⟩ := hb.2.2.2 h
      unfold ratioUnits
      rw [hA _ hl hr]
    next => rfl
  change logScale + _ + _ = logScale + _ + _
  exact congrArg₂ (· + ·) (congrArg (logScale + ·) h₁) h₂

theorem cellFraction_congr (A B : ℕ → ℤ) (p : Preset) (i : ℕ) (x X m y Y : ℤ)
    (hX : X ≤ 410000000) (hy : 349000000 ≤ y) (hY : Y ≤ 461000000)
    (hA : ∀ k : ℕ, 512 ≤ k → k < 2048 → A k = B k) :
    cellFraction A p i x X m y Y = cellFraction B p i x X m y Y := by
  unfold cellFraction
  rw [wedgeUnits_congr A B X y Y hX hy hY hA]

/-- The whole slab is independent of logarithm anchors outside the finite
certified domain; the arithmetic correction is anchor-free. -/
theorem slabTranscript_congr (A B : ℕ → ℤ) (p : Preset) (i k : ℕ) (hi : i < 3) (hk : k < NX)
    (hA : ∀ t : ℕ, 512 ≤ t → t < 2048 → A t = B t) :
    slabTranscript A p i k = slabTranscript B p i k := by
  have hx := xSlab_bounds p i k hi hk
  unfold slabTranscript
  generalize hx' : xSlab p i k = xy at hx ⊢
  obtain ⟨x, X⟩ := xy
  dsimp only
  split
  · rfl
  next hv =>
    apply List.filterMap_congr
    intro j hj
    have hV : x < X ∧ yBottom p x < yTop x X := by
      simpa only [not_or, not_le] using hv
    have hc := yCell_bounds p x X j (List.mem_range.1 hj) hx.1 (hV.1.le.trans hx.2) hV.2.le
    generalize hcell : yCell (yBottom p x) (yTop x X) j = yy at hc ⊢
    obtain ⟨y,Y⟩ := yy
    dsimp only
    rw [cellFraction_congr A B p i x X _ y Y hx.2 hc.1 hc.2 hA]

-- Regression against exact S308 transcript record 0.
theorem first_five_source_fraction :
    cellAt logGridFastUpperUnits .five 0 0 0 =
      (356164383, 356213434, 424657533, 424659576,
       663874484287758205828218408000000000000000000000000000000000000000000000,
       1543731795289842412179480215209726019865422400000000000000000000) := by
  decide +kernel

-- Regression against exact S308 transcript record 36864.
theorem first_five_source_correction :
    xSlab .five 1 0 = (375000000, 375020833) ∧
    slabCorrection .five 1 0 = some
      (77677794277982206380180180358457878284735519746375956400000000000000000000000000,
       12013525939653173517419071189923685792150427618245551252160611631273971) := by
  decide +kernel

-- Regression against exact S308 transcript record 36865.
theorem first_five_corridor_cell :
    cellAt logGridFastUpperUnits .five 1 0 0 =
      (375000000, 375020833, 434523809, 434685019,
       1014840245904758148955066772400000000000000000000000000000000000000000000000,
       1497116724072611024508261650926275600000000000000000000000000000) := by
  decide +kernel

-- Regression against exact S308 transcript record 99741.
theorem five_nonconstant_log_anchor_cell :
    cellAt logGridFastUpperUnits .five 2 266 93 =
      (389062983, 389085776, 444069478, 444092912,
       23869510326235057566344171018182774272000000000000000000000000000000,
       11477282891864114391635869695434649600000000000000000000) := by
  decide +kernel

-- Regression against exact S308 transcript record 0.
theorem first_seven_source_fraction :
    cellAt logGridFastUpperUnits .seven 0 0 0 =
      (349650349, 349716363, 398601398, 398604148,
       2714887239737694343855533000000000000000000000000000000000000000000000000,
       1111650567827428708037533527296240304945810000000000000000000000) := by
  decide +kernel

-- Regression against exact S308 transcript record 36864.
theorem first_seven_source_correction :
    xSlab .seven 1 0 = (375000000, 375026041) ∧
    slabCorrection .seven 1 0 = some
      (57152423618738593960642749605958851779033160541438345044950000000000000000000000000,
       3336512921175399830280502260000526133224381871675197153333183698746620437) := by
  decide +kernel

-- Regression against exact S308 transcript record 36865.
theorem first_seven_corridor_cell :
    cellAt logGridFastUpperUnits .seven 1 0 0 =
      (375000000, 375026041, 415697674, 416054989,
       5780419238448938488608450784530000000000000000000000000000000000000000000000,
       1308375560312733976699243501839780450000000000000000000000000000) := by
  decide +kernel

-- Regression against exact S308 transcript record 80927.
theorem seven_nonconstant_log_anchor_cell :
    cellAt logGridFastUpperUnits .seven 2 70 95 =
      (388997001, 389054101, 444056105, 444255249,
       200184855557774734783633921333646869440000000000000000000000000000000,
       11481545875404905905084026426101367000000000000000000000) := by
  decide +kernel

end OddTwin.Certs.Quadrature.P57Grid
