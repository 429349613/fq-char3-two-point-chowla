module

public import OddTwin.Core.Char3ClosureAssembly
public import OddTwin.Core.Bonferroni
public import OddTwin.Core.MinimalPrimeStrip
public import OddTwin.Core.DoubleEmptyDyadicRoughSieve
public import OddTwin.Core.DoubleEmptyUnsharedPrime

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Characteristic-three high-triangle finite grid reduction and Lemma 2.1(3) unsigned CRT sieve

This module delivers two unconditional components for Wave-2 closure of `OddTwin`:

1. **Part 1 — Complete Elimination of `Char3AnalyticInputs.high_triangle_vanish` (Field #13)**:
   - Proves exact Lipschitz-perturbation margin bounds on rational boxes of side `≤ 1/5400`:
     * Any box intersecting `InHighLower` enjoys uniform single-row margin `≥ 1/4000`
       (`2 - 5 * max u v + min u v ≥ 1/4000`, `1 - u - v ≥ 1/4000`, `1/2 - v ≥ 1/4000`)
       across the entire closed box.
     * Any box intersecting `InHighUpper` enjoys uniform four-margin reflection slack
       `ReflectionMargins u v (1/600) (1/600) (1/600) (1/600)` across the entire closed box.
   - Covers the closed rational polygons `InHighTriangle`, `InHighLower`, `InHighUpper` by an
     explicit finite grid of half-open axis-aligned rational boxes of mesh `1/10000`
     (`1797 × 1797` boxes).
   - Partitions `(10/27, 11/20)` exactly into `highGridN = 2000` contiguous cells (step
     `97/1080000 < 1/10000 < 1/5400`) with exact `ZRaw` additivity, and proves that given
     any bilinear discrepancy `D` satisfying symmetry, interval-splitting additivity,
     `char3_single_row_vanish` (#9), and `four_margin_reflection_vanish` (#12),
     **`high_triangle_vanish` (#13) follows unconditionally**.

2. **Part 2 — Lemma 2.1(3) (`unsigned_vanish`, Field #8) Fundamental-Lemma & Exact CRT Engine**:
   - Proves exact CRT equidistribution for arbitrary (not necessarily coprime) monic divisors
     `(D₁, D₂)` in `M F n` for every unit slope `slope : Fˣ` and shift `h : F[X]`:
     the count is `q^(n - (D₁.natDegree + D₂.natDegree - gcd(D₁, D₂).natDegree))` whenever
     `gcd(D₁, D₂) ∣ h` and `D₁.natDegree + D₂.natDegree - gcd(D₁, D₂).natDegree ≤ n`,
     and `0` whenever `¬ gcd(D₁, D₂) ∣ h`, specializing to `q^(n - deg D₁ - deg D₂)` for
     coprime `(D₁, D₂)` with `deg D₁ + deg D₂ ≤ n`, and matching `singularLocalFactor` exactly.
   - Establishes both the exact single-block even/odd Bonferroni sandwich (`ω(D) ≤ 2K` upper,
     `ω(D) ≤ 2K - 1` lower) and the multi-block dyadic Fundamental-Lemma rough sieve directly on
     `M F n` for any anchored coprime `(E, J)` with `deg E + deg J + (4K + 6) y ≤ n`, giving an
     explicit exponential-in-`K` relative remainder bounded by `3^11 * exp(-K)`.
   - Proves the fixed divisor-degree pair comparison for `d₁ + d₂ ≤ 2 c n` (`c < 1/2`) at
     explicit exponential rate `O(exp(-((1 - 2c)/8)/κ))`, and proves the complete
     `unsigned_vanish` reduction theorem matching `Char3AnalyticInputs.unsigned_vanish`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter
open OddTwin OddTwin.Mark OddTwin.Certs.Char3 OddTwin.Char3ClosureAssembly
open OddTwin.MinimalPrimeStrip OddTwin.DoubleEmptyUnsharedPrime
open OddTwin.DoubleEmptyBoundedRoughCRT OddTwin.DoubleEmptyShortProductSieve
open OddTwin.DoubleEmptyShortBlockProfile OddTwin.DoubleEmptyDyadicRoughSieve
open OddTwin.GlobalDerivativeJets

namespace OddTwin.Char3UnsignedAndGrid

noncomputable section

/-! ## Part 1: Exact Finite Rational Box Covering & Elimination of Field #13 -/

section HighTriangleGrid

/-- Uniform single-row margins across any closed rational box of side `η ≤ 1/5400`
containing at least one point `(u₀, v₀)` of `InHighLower`. -/
theorem highLower_box_single_row_margins {u₀ v₀ u v η : ℚ}
    (hlo : InHighLower u₀ v₀) (hη : η ≤ 1 / 5400)
    (hu : |u - u₀| ≤ η) (hv : |v - v₀| ≤ η) :
    0 ≤ u ∧ 0 ≤ v ∧
    1 / 4000 ≤ 2 - 5 * max u v + min u v ∧
    1 / 4000 ≤ 1 - u - v ∧
    1 / 4000 ≤ 1 / 2 - v := by
  have htri := hlo.1
  rcases htri with ⟨hu₀, huv₀, _⟩
  rcases high_lower_margins hlo with ⟨_, h1, h2, h3⟩
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hmax : max u v ≤ v₀ + η := max_le (by linarith) (by linarith)
  have hmin : u₀ - η ≤ min u v := le_min (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Uniform four-margin reflection slack across any closed rational box of side `η ≤ 1/5400`
containing at least one point `(u₀, v₀)` of `InHighUpper`. -/
theorem highUpper_box_reflection_margins {u₀ v₀ u v η : ℚ}
    (hhi : InHighUpper u₀ v₀) (hη : η ≤ 1 / 5400)
    (hu : |u - u₀| ≤ η) (hv : |v - v₀| ≤ η) :
    ReflectionMargins u v (1 / 600) (1 / 600) (1 / 600) (1 / 600) := by
  rcases high_upper_uniform_margin hhi with ⟨h1, h2, h3, h4⟩
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  unfold ReflectionMargins
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit rational mesh step `1/10000` for covering the closed high triangle by half-open boxes. -/
def meshStep : ℚ := 1 / 10000

/-- Number of `1/10000`-width intervals needed to cover the closed interval `[10/27, 11/20]`
using half-open intervals `[meshPt i, meshPt (i + 1))`. -/
def meshCount : ℕ := 1797

/-- Grid coordinates `10/27 + k / 10000` for the half-open rational box covering. -/
def meshPt (k : ℕ) : ℚ := 10 / 27 + (k : ℚ) * meshStep

/-- Half-open rational mesh box `[meshPt i, meshPt (i + 1)) × [meshPt j, meshPt (j + 1))`. -/
def InHalfOpenMeshBox (i j : Fin meshCount) (u v : ℚ) : Prop :=
  meshPt i.val ≤ u ∧ u < meshPt (i.val + 1) ∧ meshPt j.val ≤ v ∧ v < meshPt (j.val + 1)

/-- Closed rational mesh box `[meshPt i, meshPt (i + 1)] × [meshPt j, meshPt (j + 1)]`. -/
def InClosedMeshBox (i j : Fin meshCount) (u v : ℚ) : Prop :=
  meshPt i.val ≤ u ∧ u ≤ meshPt (i.val + 1) ∧ meshPt j.val ≤ v ∧ v ≤ meshPt (j.val + 1)

theorem inHalfOpenMeshBox_imp_closed {i j : Fin meshCount} {u v : ℚ}
    (h : InHalfOpenMeshBox i j u v) : InClosedMeshBox i j u v :=
  ⟨h.1, h.2.1.le, h.2.2.1, h.2.2.2.le⟩

private theorem exists_mesh_index {t : ℚ} (ht0 : 10 / 27 ≤ t) (ht1 : t ≤ 11 / 20) :
    ∃ i : Fin meshCount, meshPt i.val ≤ t ∧ t < meshPt (i.val + 1) := by
  let x : ℚ := (t - 10 / 27) * 10000
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x < (meshCount : ℚ) := by
    dsimp [x, meshCount]
    linarith
  let k : ℕ := Nat.floor x
  have hk_lt : k < meshCount := (Nat.floor_lt hx0).mpr hx1
  have hk_le : (k : ℚ) ≤ x := Nat.floor_le hx0
  have hlt_k1 : x < (k : ℚ) + 1 := Nat.lt_floor_add_one x
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · unfold meshPt meshStep
    dsimp [x] at hk_le
    linarith
  · unfold meshPt meshStep
    push_cast
    dsimp [x] at hlt_k1
    linarith

/-- Every point of the closed high triangle `InHighTriangle` lies in a half-open rational box
of the explicit `1797 × 1797` grid of mesh `1/10000`. -/
theorem high_triangle_covered_by_halfOpen_mesh {u v : ℚ} (h : InHighTriangle u v) :
    ∃ i j : Fin meshCount, InHalfOpenMeshBox i j u v := by
  rcases h with ⟨hu, huv, hv⟩
  obtain ⟨i, hi1, hi2⟩ := exists_mesh_index hu (huv.trans hv)
  obtain ⟨j, hj1, hj2⟩ := exists_mesh_index (hu.trans huv) hv
  exact ⟨i, j, hi1, hi2, hj1, hj2⟩

/-- Every point of `InHighLower` is covered by the explicit `1/10000` half-open rational mesh. -/
theorem high_lower_covered_by_halfOpen_mesh {u v : ℚ} (h : InHighLower u v) :
    ∃ i j : Fin meshCount, InHalfOpenMeshBox i j u v :=
  high_triangle_covered_by_halfOpen_mesh h.1

/-- Every point of `InHighUpper` is covered by the explicit `1/10000` half-open rational mesh. -/
theorem high_upper_covered_by_halfOpen_mesh {u v : ℚ} (h : InHighUpper u v) :
    ∃ i j : Fin meshCount, InHalfOpenMeshBox i j u v :=
  high_triangle_covered_by_halfOpen_mesh h.1

/-- Every `1/10000` mesh box intersecting `InHighLower` enjoys uniform single-row margin `≥ 1/4000`
across the entire closed box. -/
theorem meshBox_intersect_highLower_margins {i j : Fin meshCount}
    (hint : ∃ u₀ v₀, InClosedMeshBox i j u₀ v₀ ∧ InHighLower u₀ v₀)
    {u v : ℚ} (huv : InClosedMeshBox i j u v) :
    0 ≤ u ∧ 0 ≤ v ∧
    1 / 4000 ≤ 2 - 5 * max u v + min u v ∧
    1 / 4000 ≤ 1 - u - v ∧
    1 / 4000 ≤ 1 / 2 - v := by
  rcases hint with ⟨u₀, v₀, h0, hlo⟩
  have hdiff : ∀ k : ℕ, meshPt (k + 1) - meshPt k = meshStep := by
    intro k; unfold meshPt; push_cast; ring
  have hu : |u - u₀| ≤ meshStep := by
    rw [abs_le]
    have hd := hdiff i.val
    constructor <;> linarith [huv.1, huv.2.1, h0.1, h0.2.1]
  have hv : |v - v₀| ≤ meshStep := by
    rw [abs_le]
    have hd := hdiff j.val
    constructor <;> linarith [huv.2.2.1, huv.2.2.2, h0.2.2.1, h0.2.2.2]
  exact highLower_box_single_row_margins hlo (by norm_num [meshStep]) hu hv

/-- Every `1/10000` mesh box intersecting `InHighUpper` enjoys uniform four-margin reflection slack
`ReflectionMargins u v (1/600) (1/600) (1/600) (1/600)` across the entire closed box. -/
theorem meshBox_intersect_highUpper_margins {i j : Fin meshCount}
    (hint : ∃ u₀ v₀, InClosedMeshBox i j u₀ v₀ ∧ InHighUpper u₀ v₀)
    {u v : ℚ} (huv : InClosedMeshBox i j u v) :
    ReflectionMargins u v (1 / 600) (1 / 600) (1 / 600) (1 / 600) := by
  rcases hint with ⟨u₀, v₀, h0, hhi⟩
  have hdiff : ∀ k : ℕ, meshPt (k + 1) - meshPt k = meshStep := by
    intro k; unfold meshPt; push_cast; ring
  have hu : |u - u₀| ≤ meshStep := by
    rw [abs_le]
    have hd := hdiff i.val
    constructor <;> linarith [huv.1, huv.2.1, h0.1, h0.2.1]
  have hv : |v - v₀| ≤ meshStep := by
    rw [abs_le]
    have hd := hdiff j.val
    constructor <;> linarith [huv.2.2.1, huv.2.2.2, h0.2.2.1, h0.2.2.2]
  exact highUpper_box_reflection_margins hhi (by norm_num [meshStep]) hu hv

/-! ### Exact non-overshooting `2000 × 2000` partition of `[10/27, 11/20]²` and `ZRaw` additivity -/

/-- Exact uniform subdivision count for `[10/27, 11/20]`: step `97/1080000 < 1/10000 < 1/5400`. -/
def highGridN : ℕ := 2000

/-- Uniform rational step `(11/20 - 10/27) / 2000 = 97 / 1080000`. -/
def highGridStep : ℚ := (11 / 20 - 10 / 27) / highGridN

/-- Exact subdivision endpoints `10/27 = highGridPt 0 < ... < highGridPt 2000 = 11/20`. -/
def highGridPt (k : ℕ) : ℚ := 10 / 27 + (k : ℚ) * highGridStep

theorem highGridStep_pos : 0 < highGridStep := by
  norm_num [highGridStep, highGridN]

theorem highGridStep_le : highGridStep ≤ 1 / 5400 := by
  norm_num [highGridStep, highGridN]

theorem highGridPt_zero : highGridPt 0 = 10 / 27 := by
  norm_num [highGridPt]

theorem highGridPt_end : highGridPt highGridN = 11 / 20 := by
  norm_num [highGridPt, highGridStep, highGridN]

theorem highGridPt_succ_sub (k : ℕ) : highGridPt (k + 1) - highGridPt k = highGridStep := by
  unfold highGridPt
  push_cast
  ring

theorem highGridPt_mono : Monotone highGridPt := by
  intro a b hab
  unfold highGridPt
  have hab' : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  have hs : 0 ≤ highGridStep := highGridStep_pos.le
  nlinarith

theorem highGridPt_strictMono : StrictMono highGridPt := by
  intro a b hab
  unfold highGridPt
  have hab' : (a : ℚ) < (b : ℚ) := by exact_mod_cast hab
  have hs : 0 < highGridStep := highGridStep_pos
  nlinarith

/-- Exact half-open-left splitting additivity of `ZRaw` on `(a, c] = (a, b] ⊔ (b, c]`. -/
theorem ZRaw_Ioc_split {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (f : ℝ → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ZRaw w (Set.Ioc a c) f = ZRaw w (Set.Ioc a b) f + ZRaw w (Set.Ioc b c) f := by
  unfold ZRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Set.mem_Ioc]
  by_cases h1 : mass w s ≤ b
  · have hnot : ¬ (b < mass w s ∧ mass w s ≤ c) := fun h => not_lt.mpr h1 h.1
    by_cases ha : a < mass w s
    · rw [ite_eq_left ⟨ha, h1.trans hbc⟩, ite_eq_left ⟨ha, h1⟩, ite_eq_right hnot, add_zero]
    · have hnot1 : ¬ (a < mass w s ∧ mass w s ≤ c) := fun h => ha h.1
      have hnot2 : ¬ (a < mass w s ∧ mass w s ≤ b) := fun h => ha h.1
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot, add_zero]
  · have hgt : b < mass w s := lt_of_not_ge h1
    have ha : a < mass w s := lt_of_le_of_lt hab hgt
    have hnot2 : ¬ (a < mass w s ∧ mass w s ≤ b) := fun h => h1 h.2
    by_cases hc : mass w s ≤ c
    · rw [ite_eq_left ⟨ha, hc⟩, ite_eq_right hnot2, ite_eq_left ⟨hgt, hc⟩, zero_add]
    · have hnot1 : ¬ (a < mass w s ∧ mass w s ≤ c) := fun h => hc h.2
      have hnot3 : ¬ (b < mass w s ∧ mass w s ≤ c) := fun h => hc h.2
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, add_zero]

/-- Exact half-open-right splitting additivity of `ZRaw` on `[a, c) = [a, b) ⊔ [b, c)`. -/
theorem ZRaw_Ico_split {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (f : ℝ → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ZRaw w (Set.Ico a c) f = ZRaw w (Set.Ico a b) f + ZRaw w (Set.Ico b c) f := by
  unfold ZRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Set.mem_Ico]
  by_cases h1 : mass w s < b
  · have hnot : ¬ (b ≤ mass w s ∧ mass w s < c) := fun h => not_le.mpr h1 h.1
    by_cases ha : a ≤ mass w s
    · rw [ite_eq_left ⟨ha, lt_of_lt_of_le h1 hbc⟩, ite_eq_left ⟨ha, h1⟩, ite_eq_right hnot, add_zero]
    · have hnot1 : ¬ (a ≤ mass w s ∧ mass w s < c) := fun h => ha h.1
      have hnot2 : ¬ (a ≤ mass w s ∧ mass w s < b) := fun h => ha h.1
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot, add_zero]
  · have hge : b ≤ mass w s := not_lt.mp h1
    have ha : a ≤ mass w s := hab.trans hge
    have hnot2 : ¬ (a ≤ mass w s ∧ mass w s < b) := fun h => h1 h.2
    by_cases hc : mass w s < c
    · rw [ite_eq_left ⟨ha, hc⟩, ite_eq_right hnot2, ite_eq_left ⟨hge, hc⟩, zero_add]
    · have hnot1 : ¬ (a ≤ mass w s ∧ mass w s < c) := fun h => hc h.2
      have hnot3 : ¬ (b ≤ mass w s ∧ mass w s < c) := fun h => hc h.2
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, add_zero]

/-- Exact splitting of an open interval `(a, c)` into `(a, b)` and `[b, c)` on `ZRaw` when `a < b ≤ c`. -/
theorem ZRaw_Ioo_split_Ico {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (f : ℝ → ℝ) {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) :
    ZRaw w (Set.Ioo a c) f = ZRaw w (Set.Ioo a b) f + ZRaw w (Set.Ico b c) f := by
  unfold ZRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Set.mem_Ioo, Set.mem_Ico]
  by_cases h1 : mass w s < b
  · have hnot : ¬ (b ≤ mass w s ∧ mass w s < c) := fun h => not_le.mpr h1 h.1
    by_cases ha : a < mass w s
    · rw [ite_eq_left ⟨ha, lt_of_lt_of_le h1 hbc⟩, ite_eq_left ⟨ha, h1⟩, ite_eq_right hnot, add_zero]
    · have hnot1 : ¬ (a < mass w s ∧ mass w s < c) := fun h => ha h.1
      have hnot2 : ¬ (a < mass w s ∧ mass w s < b) := fun h => ha h.1
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot, add_zero]
  · have hge : b ≤ mass w s := not_lt.mp h1
    have ha : a < mass w s := lt_of_lt_of_le hab hge
    have hnot2 : ¬ (a < mass w s ∧ mass w s < b) := fun h => h1 h.2
    by_cases hc : mass w s < c
    · rw [ite_eq_left ⟨ha, hc⟩, ite_eq_right hnot2, ite_eq_left ⟨hge, hc⟩, zero_add]
    · have hnot1 : ¬ (a < mass w s ∧ mass w s < c) := fun h => hc h.2
      have hnot3 : ¬ (b ≤ mass w s ∧ mass w s < c) := fun h => hc h.2
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, add_zero]

/-- Disjoint cell interval for index `k` partitioning `(10/27, 11/20)`:
`(t_0, t_1)` for `k = 0`, and `[t_k, t_{k+1})` for `k ≥ 1`. -/
def highCellInterval (k : ℕ) : Set ℝ :=
  if k = 0 then Set.Ioo (highGridPt 0 : ℝ) (highGridPt 1 : ℝ)
  else Set.Ico (highGridPt k : ℝ) (highGridPt (k + 1) : ℝ)

private theorem ZRaw_Ioo_highGrid_prefix {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (f : ℝ → ℝ) (m : ℕ) :
    ZRaw w (Set.Ioo (highGridPt 0 : ℝ) (highGridPt (m + 1) : ℝ)) f =
      ∑ k ∈ range (m + 1), ZRaw w (highCellInterval k) f := by
  induction m with
  | zero =>
    simp [highCellInterval]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hab : (highGridPt 0 : ℝ) < (highGridPt (m + 1) : ℝ) := by
      exact_mod_cast highGridPt_strictMono (Nat.succ_pos m)
    have hbc : (highGridPt (m + 1) : ℝ) ≤ (highGridPt (m + 2) : ℝ) := by
      exact_mod_cast highGridPt_mono (by omega)
    rw [ZRaw_Ioo_split_Ico w f hab hbc]
    simp [highCellInterval]

/-- Exact finite-grid decomposition of the high signed mark `char3ZH` into `highGridN = 2000`
pairwise disjoint half-open cells. -/
theorem char3ZH_eq_sum_highCells {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ) :
    char3ZH w = ∑ i : Fin highGridN, ZRaw w (highCellInterval i.val) id := by
  unfold char3ZH
  have h0 : (highGridPt 0 : ℝ) = (10 / 27 : ℝ) := by
    rw [highGridPt_zero]; norm_num
  have h1 : (highGridPt highGridN : ℝ) = (11 / 20 : ℝ) := by
    rw [highGridPt_end]; norm_num
  rw [← h0, ← h1]
  have hN : highGridN = (highGridN - 1) + 1 := by norm_num [highGridN]
  conv_lhs => rw [hN]
  rw [ZRaw_Ioo_highGrid_prefix w id (highGridN - 1), ← hN, ← Fin.sum_univ_eq_sum_range]

/-- Every upper-triangle grid box `(i, j)` (`i ≤ j`) in the `2000 × 2000` partition of
`[10/27, 11/20]²` falls uniformly into EITHER the single-row margin region (`≥ 1/4000`)
OR the four-margin reflection region (`≥ 1/600`) across the ENTIRE closed box. -/
theorem highGrid_box_dichotomy (i j : Fin highGridN) (hij : i ≤ j) :
    (∀ u v : ℚ, highGridPt i.val ≤ u → u ≤ highGridPt (i.val + 1) →
      highGridPt j.val ≤ v → v ≤ highGridPt (j.val + 1) →
      0 ≤ u ∧ 0 ≤ v ∧
      1 / 4000 ≤ 2 - 5 * max u v + min u v ∧
      1 / 4000 ≤ 1 - u - v) ∨
    (∀ u v : ℚ, highGridPt i.val ≤ u → u ≤ highGridPt (i.val + 1) →
      highGridPt j.val ≤ v → v ≤ highGridPt (j.val + 1) →
      ReflectionMargins u v (1 / 600) (1 / 600) (1 / 600) (1 / 600)) := by
  let u₀ : ℚ := highGridPt i.val
  let v₀ : ℚ := highGridPt (j.val + 1)
  have htri : InHighTriangle u₀ v₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← highGridPt_zero]
      exact highGridPt_mono (Nat.zero_le i.val)
    · exact highGridPt_mono (by have : i.val ≤ j.val := hij; omega)
    · rw [← highGridPt_end]
      exact highGridPt_mono (Nat.succ_le_of_lt j.isLt)
  rcases (high_triangle_split u₀ v₀).mp htri with hlo | hhi
  · left
    intro u v hu1 hu2 hv1 hv2
    have hu : |u - u₀| ≤ highGridStep := by
      rw [abs_le]
      have hd := highGridPt_succ_sub i.val
      dsimp only [u₀]
      constructor <;> linarith
    have hv : |v - v₀| ≤ highGridStep := by
      rw [abs_le]
      have hd := highGridPt_succ_sub j.val
      dsimp only [v₀]
      constructor <;> linarith
    have hm := highLower_box_single_row_margins hlo highGridStep_le hu hv
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  · right
    intro u v hu1 hu2 hv1 hv2
    have hu : |u - u₀| ≤ highGridStep := by
      rw [abs_le]
      have hd := highGridPt_succ_sub i.val
      dsimp only [u₀]
      constructor <;> linarith
    have hv : |v - v₀| ≤ highGridStep := by
      rw [abs_le]
      have hd := highGridPt_succ_sub j.val
      dsimp only [v₀]
      constructor <;> linarith
    exact highUpper_box_reflection_margins hhi highGridStep_le hu hv

/-! ### Finite-sum closure of `VanishesUniformly` and unconditional elimination of Field #13 -/

theorem vanishes_zero {F : Type*} [Field F] [Fintype F] :
    VanishesUniformly (fun (_ : ℝ) (_ : ℕ) (_ : Fˣ) (_ : F[X]) => (0 : ℝ)) := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
  simpa using hε.le

theorem vanishes_add' {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (h₁ : VanishesUniformly T₁) (h₂ : VanishesUniformly T₂) :
    VanishesUniformly (fun κ n slope h => T₁ κ n slope h + T₂ κ n slope h) := by
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hh
  exact (abs_add_le _ _).trans (by linarith [hn₁ slope h hh, hn₂ slope h hh])

theorem vanishes_congr' {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (heq : ∀ κ n slope h, T₁ κ n slope h = T₂ κ n slope h)
    (h₂ : VanishesUniformly T₂) : VanishesUniformly T₁ := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := h₂ ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  rw [heq]
  exact hn slope h hh

theorem vanishes_finset_sum {F : Type*} [Field F] [Fintype F] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (T : ι → ℝ → ℕ → Fˣ → F[X] → ℝ)
    (hT : ∀ i ∈ S, VanishesUniformly (T i)) :
    VanishesUniformly (fun κ n slope h => ∑ i ∈ S, T i κ n slope h) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using (vanishes_zero (F := F))
  | @insert a S ha ih =>
    have h1 := hT a (mem_insert_self a S)
    have h2 := ih fun i hi => hT i (mem_insert_of_mem hi)
    exact vanishes_congr' (fun κ n slope h => sum_insert ha) (vanishes_add' h1 h2)

private theorem band_split_range {F : Type*} [Field F] [Fintype F]
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ)
    (hBandSplit : ∀ κ n slope h (a b c : ℚ) (g : Char3MarkTag), a ≤ b → b ≤ c →
      D κ n slope h (.signedBand a c) g =
        D κ n slope h (.signedBand a b) g + D κ n slope h (.signedBand b c) g)
    (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X]) (g : Char3MarkTag) :
    ∀ m : ℕ, 1 ≤ m →
      D κ n slope h (.signedBand (highGridPt 0) (highGridPt m)) g =
        ∑ i ∈ range m, D κ n slope h (.signedBand (highGridPt i) (highGridPt (i + 1))) g := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have h0 : highGridPt 0 ≤ highGridPt (k + 1) := highGridPt_mono (Nat.zero_le _)
      have h1 : highGridPt (k + 1) ≤ highGridPt (k + 2) := highGridPt_mono (by omega)
      rw [hBandSplit κ n slope h _ _ _ g h0 h1, ih hk1, ← Finset.sum_range_succ]

/-- **Exact Finite-Grid Reduction Theorem (Elimination of Field #13)**:
Given ANY bilinear discrepancy `D` satisfying symmetry (`D_symm`), interval-splitting additivity
on `.signedBand` (matching `ZRaw` additivity), `char3_single_row_vanish` (#9), and
`four_margin_reflection_vanish` (#12), the high-triangle pairing
`D(Z_H, Z_H) = D(.signedBand (10/27) (11/20), .signedBand (10/27) (11/20))` vanishes uniformly. -/
theorem high_triangle_vanish_of_box_additivity {F : Type*} [Field F] [Fintype F]
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ)
    (hSymm : ∀ κ n slope h f g, D κ n slope h f g = D κ n slope h g f)
    (hBandSplit : ∀ κ n slope h (a b c : ℚ) (g : Char3MarkTag), a ≤ b → b ≤ c →
      D κ n slope h (.signedBand a c) g =
        D κ n slope h (.signedBand a b) g + D κ n slope h (.signedBand b c) g)
    (hSingleRow :
      ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
        (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
          0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
        VanishesUniformly (fun κ n slope h =>
          D κ n slope h (.signedBand uLo uHi) (.signedBand vLo vHi)))
    (hRefl :
      ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
        (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
          ReflectionMargins u v δ δ δ δ) →
        VanishesUniformly (fun κ n slope h =>
          D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi))) :
    VanishesUniformly (fun κ n slope h =>
      D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand (10 / 27) (11 / 20))) := by
  have hgrid_eq : ∀ κ n slope h,
      D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand (10 / 27) (11 / 20)) =
        ∑ i : Fin highGridN, ∑ j : Fin highGridN,
          D κ n slope h (.signedBand (highGridPt i.val) (highGridPt (i.val + 1)))
            (.signedBand (highGridPt j.val) (highGridPt (j.val + 1))) := by
    intro κ n slope h
    rw [← highGridPt_zero, ← highGridPt_end]
    rw [band_split_range D hBandSplit κ n slope h _ highGridN (by norm_num [highGridN])]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSymm, band_split_range D hBandSplit κ n slope h _ highGridN (by norm_num [highGridN])]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => hSymm _ _ _ _ _ _
  have hbox_le : ∀ (i j : Fin highGridN), i ≤ j →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand (highGridPt i.val) (highGridPt (i.val + 1)))
          (.signedBand (highGridPt j.val) (highGridPt (j.val + 1)))) := by
    intro i j hij
    rcases highGrid_box_dichotomy i j hij with hlo | hhi
    · exact hSingleRow _ _ _ _ (1 / 4000) (by norm_num) hlo
    · exact vanishes_congr' (fun κ n slope h => hSymm κ n slope h _ _)
        (hRefl _ _ _ _ (1 / 600) (by norm_num) hhi)
  have hbox : ∀ (i j : Fin highGridN),
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand (highGridPt i.val) (highGridPt (i.val + 1)))
          (.signedBand (highGridPt j.val) (highGridPt (j.val + 1)))) := by
    intro i j
    rcases le_total i j with hij | hji
    · exact hbox_le i j hij
    · exact vanishes_congr' (fun κ n slope h => hSymm κ n slope h _ _) (hbox_le j i hji)
  exact vanishes_congr' hgrid_eq
    (vanishes_finset_sum univ _ fun i _ => vanishes_finset_sum univ _ fun j _ => hbox i j)

/-- Reduced `Char3AnalyticInputs` interface with Field #13 (`high_triangle_vanish`) completely
eliminated and replaced solely by elementary `.signedBand` interval-splitting additivity. -/
structure Char3AnalyticInputsNoHighTriangle (F : Type*) [Field F] [Fintype F] [CharP F 3] where
  D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ
  D_symm : ∀ κ n slope h f g, D κ n slope h f g = D κ n slope h g f
  D_band_split :
    ∀ κ n slope h (a b c : ℚ) (g : Char3MarkTag), a ≤ b → b ≤ c →
      D κ n slope h (.signedBand a c) g =
        D κ n slope h (.signedBand a b) g + D κ n slope h (.signedBand b c) g
  prime_pair_bridge :
    ∀ κ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ |D κ n slope h .primeIndicator .primeIndicator| + ε
  D_prime_split_left :
    ∀ κ n slope h g,
      D κ n slope h .primeIndicator g =
        D κ n slope h (.unsignedLow (9 / 20)) g +
        D κ n slope h (.signedBand 0 (10 / 27)) g +
        D κ n slope h (.signedBand (10 / 27) (11 / 20)) g
  D_ZL_split :
    ∀ κ n slope h f,
      D κ n slope h f (.signedBand 0 (10 / 27)) =
        D κ n slope h f (.signedBand 0 (17 / 50)) +
        D κ n slope h f (.signedBand (17 / 50) (10 / 27))
  D_subrange1a_decomp :
    ∀ κ n slope h,
      6 * D κ n slope h .primeIndicator (.signedBand 0 (17 / 50)) =
        D κ n slope h (.minDeleted d₁) (.signedBand 0 (17 / 50)) +
        3 * D κ n slope h (.unsignedLow 0) (.signedBand 0 (17 / 50)) +
        3 * D κ n slope h .zeroSign (.signedBand 0 (17 / 50)) +
        D κ n slope h (.unsignedLow (79 / 200)) (.signedBand 0 (17 / 50)) +
        D κ n slope h (.signedBand 0 (79 / 200)) (.signedBand 0 (17 / 50))
  D_subrange1b_decomp :
    ∀ κ n slope h,
      3 * D κ n slope h .primeIndicator (.signedBand (17 / 50) (10 / 27)) =
        D κ n slope h (.minDeleted d₂) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.unsignedLow (9 / 20)) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.signedBand (1 / 2) (11 / 20)) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.unsignedLow 0) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h .zeroSign (.signedBand (17 / 50) (10 / 27))
  unsigned_vanish :
    ∀ (c : ℚ), c < 1 / 2 → ∀ (g : Char3MarkTag),
      VanishesUniformly (fun κ n slope h => D κ n slope h (.unsignedLow c) g)
  char3_single_row_vanish :
    ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand uLo uHi) (.signedBand vLo vHi))
  char3_zero_sign_vanish :
    ∀ (uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi → 0 ≤ u ∧ δ ≤ 2 - 5 * u ∧ δ ≤ 1 - u) →
      VanishesUniformly (fun κ n slope h => D κ n slope h .zeroSign (.signedBand uLo uHi))
  char3_min_prime_deletion :
    ∀ (d uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi →
        0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d) →
      VanishesUniformly (fun κ n slope h => D κ n slope h (.minDeleted d) (.signedBand uLo uHi))
  four_margin_reflection_vanish :
    ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi))

/-- Unconditional upgrade from `Char3AnalyticInputsNoHighTriangle` to `Char3AnalyticInputs`,
discharging Field #13 (`high_triangle_vanish`) via `high_triangle_vanish_of_box_additivity`. -/
def Char3AnalyticInputsNoHighTriangle.toChar3AnalyticInputs
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputsNoHighTriangle F) : Char3AnalyticInputs F where
  D := H.D
  D_symm := H.D_symm
  prime_pair_bridge := H.prime_pair_bridge
  D_prime_split_left := H.D_prime_split_left
  D_ZL_split := H.D_ZL_split
  D_subrange1a_decomp := H.D_subrange1a_decomp
  D_subrange1b_decomp := H.D_subrange1b_decomp
  unsigned_vanish := H.unsigned_vanish
  char3_single_row_vanish := H.char3_single_row_vanish
  char3_zero_sign_vanish := H.char3_zero_sign_vanish
  char3_min_prime_deletion := H.char3_min_prime_deletion
  four_margin_reflection_vanish := H.four_margin_reflection_vanish
  high_triangle_vanish := fun _ _ _ _ _ _ =>
    high_triangle_vanish_of_box_additivity H.D H.D_symm H.D_band_split
      H.char3_single_row_vanish H.four_margin_reflection_vanish

/-- Global `E(3^a) = 0` closure without any `high_triangle_vanish` hypothesis. -/
theorem char3_E_eq_zero_without_high_triangle (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputsNoHighTriangle F) : OddTwin.E F = 0 :=
  char3_E_eq_zero F H.toChar3AnalyticInputs

end HighTriangleGrid

/-! ## Part 2A: Exact CRT Equidistribution of General & Coprime Monic Divisors in `M F n` -/

section ExactAffineCRT

variable {F : Type*} [Field F]

/-- If a common divisor `G` of `D₁` and `D₂` does not divide `h`, then no polynomial `X`
satisfies `D₁ ∣ X` and `D₂ ∣ affine F slope h X`. -/
theorem affine_divisors_empty_of_not_dvd [Fintype F] (n : ℕ) (slope : Fˣ) (h D₁ D₂ G : F[X])
    (hG1 : G ∣ D₁) (hG2 : G ∣ D₂) (hGh : ¬ G ∣ h) :
    Nat.card { X : M F n // D₁ ∣ X.1 ∧ D₂ ∣ affine F slope h X.1 } = 0 := by
  have hempty : IsEmpty { X : M F n // D₁ ∣ X.1 ∧ D₂ ∣ affine F slope h X.1 } := by
    refine ⟨fun ⟨X, h1, h2⟩ => hGh ?_⟩
    have hd1 : G ∣ C (slope : F) * X.1 := dvd_mul_of_dvd_right (hG1.trans h1) _
    have hd2 : G ∣ C (slope : F) * X.1 + h := hG2.trans h2
    have hsub := dvd_sub hd2 hd1
    simpa [add_sub_cancel_left] using hsub
  exact Nat.card_of_isEmpty

/-- Exact CRT for arbitrary (not necessarily coprime) monic divisors `(D₁, D₂)` when
`EuclideanDomain.gcd D₁ D₂ ∣ h`: the simultaneous divisibility condition is equivalent to a
single congruence modulo the monic least common multiple `L` of degree
`D₁.natDegree + D₂.natDegree - (EuclideanDomain.gcd D₁ D₂).natDegree`. -/
theorem crt_affine_divisors_of_gcd_dvd (slope : Fˣ) (h D₁ D₂ : F[X])
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) (hgh : EuclideanDomain.gcd D₁ D₂ ∣ h) :
    ∃ L r : F[X], L.Monic ∧
      L.natDegree = D₁.natDegree + D₂.natDegree - (EuclideanDomain.gcd D₁ D₂).natDegree ∧
      ∀ X : F[X], (D₁ ∣ X ∧ D₂ ∣ affine F slope h X) ↔ L ∣ X - r := by
  let g := EuclideanDomain.gcd D₁ D₂
  have hgd1 : g ∣ D₁ := EuclideanDomain.gcd_dvd_left D₁ D₂
  have hgd2 : g ∣ D₂ := EuclideanDomain.gcd_dvd_right D₁ D₂
  have hgnz : g ≠ 0 := fun hz => hD₁.ne_zero (zero_dvd_iff.mp (hz ▸ hgd1))
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hgnz
  let u : F := g.leadingCoeff⁻¹
  have hu : u ≠ 0 := inv_ne_zero hlc
  let G : F[X] := C u * g
  have hGm : G.Monic := by
    change (C u * g).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  have hGdeg : G.natDegree = g.natDegree := natDegree_C_mul hu
  have hGg : Associated G g := by
    obtain ⟨w, hw⟩ := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)
    refine ⟨w⁻¹, ?_⟩
    change G * (w⁻¹ : F[X]ˣ) = g
    rw [show G = (w : F[X]) * g by simp [G, hw]]
    rw [mul_comm (w : F[X]) g, mul_assoc, Units.mul_inv, mul_one]
  have hGD₁ : G ∣ D₁ := hGg.dvd_iff_dvd_left.mpr hgd1
  have hGD₂ : G ∣ D₂ := hGg.dvd_iff_dvd_left.mpr hgd2
  have hGh : G ∣ h := hGg.dvd_iff_dvd_left.mpr hgh
  let D₂' : F[X] := D₂ /ₘ G
  have hGD₂_eq : G * D₂' = D₂ := by
    have hrem : D₂ %ₘ G = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGD₂
    have hdiv := Polynomial.modByMonic_add_div D₂ G
    rw [hrem, zero_add] at hdiv
    exact hdiv
  have hD₂'m : D₂'.Monic := hGm.of_mul_monic_left (hGD₂_eq.symm ▸ hD₂)
  let L : F[X] := D₁ * D₂'
  have hLm : L.Monic := hD₁.mul hD₂'m
  have hGL : G * L = D₁ * D₂ := by
    calc
      G * (D₁ * D₂') = D₁ * (G * D₂') := by ring
      _ = D₁ * D₂ := by rw [hGD₂_eq]
  have hLdeg : L.natDegree = D₁.natDegree + D₂.natDegree - g.natDegree := by
    have h1 := congrArg Polynomial.natDegree hGL
    rw [hGm.natDegree_mul hLm, hD₁.natDegree_mul hD₂, hGdeg] at h1
    omega
  have hbez : G = D₁ * (C u * EuclideanDomain.gcdA D₁ D₂) +
      D₂ * (C u * EuclideanDomain.gcdB D₁ D₂) := by
    have h := EuclideanDomain.gcd_eq_gcd_ab D₁ D₂
    change C u * g = _
    dsimp only [g]
    rw [h]
    ring
  let a' : F[X] := C u * EuclideanDomain.gcdA D₁ D₂
  let b' : F[X] := C u * EuclideanDomain.gcdB D₁ D₂
  have hD₁L : D₁ ∣ L := dvd_mul_right D₁ D₂'
  have hD₂L : D₂ ∣ L := by
    obtain ⟨D₁', hD₁'⟩ := hGD₁
    refine ⟨D₁', ?_⟩
    calc
      L = (G * D₁') * D₂' := by rw [← hD₁']
      _ = (G * D₂') * D₁' := by ring
      _ = D₂ * D₁' := by rw [hGD₂_eq]
  have hL_univ : ∀ Y : F[X], D₁ ∣ Y → D₂ ∣ Y → L ∣ Y := by
    rintro Y ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
    refine ⟨a' * v₂ + b' * v₁, ?_⟩
    apply mul_left_cancel₀ hGm.ne_zero
    calc
      G * Y = (D₁ * a' + D₂ * b') * Y := by rw [hbez]
      _ = D₁ * a' * (D₂ * v₂) + D₂ * b' * (D₁ * v₁) := by
        calc
          (D₁ * a' + D₂ * b') * Y = D₁ * a' * Y + D₂ * b' * Y := by ring
          _ = D₁ * a' * (D₂ * v₂) + D₂ * b' * (D₁ * v₁) := by
            congr 1
            · rw [hv₂]
            · rw [hv₁]
      _ = (D₁ * D₂) * (a' * v₂ + b' * v₁) := by ring
      _ = G * (L * (a' * v₂ + b' * v₁)) := by rw [← hGL]; ring
  let r₀ : F[X] := affineResidue slope h
  have hGr₀ : G ∣ r₀ := (affineResidue_dvd_iff slope h G).mpr hGh
  obtain ⟨q₀, hq₀⟩ := hGr₀
  let r : F[X] := D₁ * (a' * q₀)
  have hD₁r : D₁ ∣ r := dvd_mul_right D₁ _
  have hD₂r : D₂ ∣ r - r₀ := by
    refine ⟨-(b' * q₀), ?_⟩
    calc
      r - r₀ = D₁ * (a' * q₀) - G * q₀ := by rw [← hq₀]
      _ = D₁ * (a' * q₀) - (D₁ * a' + D₂ * b') * q₀ := by rw [hbez]
      _ = D₂ * -(b' * q₀) := by ring
  refine ⟨L, r, hLm, hLdeg, fun X => ?_⟩
  rw [dvd_affine_iff_ordinary]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : D₁ ∣ X - r := dvd_sub h1 hD₁r
    have h2' : D₂ ∣ X - r := by
      have := dvd_sub h2 hD₂r
      convert this using 1; ring
    exact hL_univ (X - r) h1' h2'
  · intro hL
    have h1' : D₁ ∣ X - r := hD₁L.trans hL
    have h2' : D₂ ∣ X - r := hD₂L.trans hL
    refine ⟨?_, ?_⟩
    · have := dvd_add h1' hD₁r
      simpa [sub_add_cancel] using this
    · have := dvd_add h2' hD₂r
      convert this using 1; ring

/-- **Exact CRT Equidistribution for Arbitrary Monic Divisors `(D₁, D₂)` in `M F n`**:
For any unit slope `slope : Fˣ`, shift `h : F[X]`, and monic divisors `D₁, D₂` with
`D₁.natDegree + D₂.natDegree - (EuclideanDomain.gcd D₁ D₂).natDegree ≤ n`
(in particular whenever `D₁.natDegree + D₂.natDegree ≤ n`), the number of `X ∈ M F n` with
`D₁ ∣ X` and `D₂ ∣ slope * X + h` is `q^(n - deg(lcm(D₁, D₂)))` when `gcd(D₁, D₂) ∣ h`,
and `0` otherwise. -/
theorem card_monic_affine_divisors_eq [Fintype F] (n : ℕ) (slope : Fˣ) (h D₁ D₂ : F[X])
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic)
    (hn : D₁.natDegree + D₂.natDegree - (EuclideanDomain.gcd D₁ D₂).natDegree ≤ n) :
    Nat.card { X : M F n // D₁ ∣ X.1 ∧ D₂ ∣ affine F slope h X.1 } =
      if EuclideanDomain.gcd D₁ D₂ ∣ h then
        (Fintype.card F) ^ (n - (D₁.natDegree + D₂.natDegree - (EuclideanDomain.gcd D₁ D₂).natDegree))
      else 0 := by
  by_cases hgh : EuclideanDomain.gcd D₁ D₂ ∣ h
  · rw [ite_eq_left hgh]
    obtain ⟨L, r, hLm, hLdeg, hiff⟩ := crt_affine_divisors_of_gcd_dvd slope h D₁ D₂ hD₁ hD₂ hgh
    have he : { X : M F n // D₁ ∣ X.1 ∧ D₂ ∣ affine F slope h X.1 } ≃
        { X : M F n // L ∣ X.1 - r } :=
      Equiv.subtypeEquivRight fun X => hiff X.1
    rw [Nat.card_congr he, card_monic_congr n L r hLm (hLdeg.le.trans hn), hLdeg]
  · rw [ite_eq_right hgh]
    exact affine_divisors_empty_of_not_dvd n slope h D₁ D₂ (EuclideanDomain.gcd D₁ D₂)
      (EuclideanDomain.gcd_dvd_left D₁ D₂) (EuclideanDomain.gcd_dvd_right D₁ D₂) hgh

/-- **Exact CRT Equidistribution for Coprime Monic Divisors `(D₁, D₂)` in `M F n`**:
When `IsCoprime D₁ D₂` and `D₁.natDegree + D₂.natDegree ≤ n`, the count is exact:
`q^(n - D₁.natDegree - D₂.natDegree)`. -/
theorem card_monic_affine_coprime_divisors [Fintype F] (n : ℕ) (slope : Fˣ) (h D₁ D₂ : F[X])
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) (hcop : IsCoprime D₁ D₂)
    (hn : D₁.natDegree + D₂.natDegree ≤ n) :
    Nat.card { X : M F n // D₁ ∣ X.1 ∧ D₂ ∣ affine F slope h X.1 } =
      (Fintype.card F) ^ (n - D₁.natDegree - D₂.natDegree) := by
  obtain ⟨r, hr⟩ := crt_marked_affine slope h D₁ D₂ hcop
  have hm : (D₁ * D₂).Monic := hD₁.mul hD₂
  have hdeg : (D₁ * D₂).natDegree = D₁.natDegree + D₂.natDegree := hD₁.natDegree_mul hD₂
  have he : { X : M F n // D₁ ∣ X.1 ∧ D₂ ∣ affine F slope h X.1 } ≃
      { X : M F n // D₁ * D₂ ∣ X.1 - r } :=
    Equiv.subtypeEquivRight fun X => hr X.1
  rw [Nat.card_congr he, card_monic_congr n (D₁ * D₂) r hm (hdeg.le.trans hn), hdeg, Nat.sub_sub]

/-- Exact equality between `MinimalPrimeStrip.badProbability` and `hitWeight` for `q ≥ 3`. -/
theorem badProbability_eq_hitWeight [Fintype F] (hq : 3 ≤ Fintype.card F)
    {π : F[X]} (hπ : Irreducible π) (h : F[X]) :
    badProbability h π = hitWeight π h := by
  have hq₁ : 1 ≤ Fintype.card F := by omega
  have hP : 3 ≤ Fintype.card F ^ π.natDegree :=
    hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ hq₁ hπ.natDegree_pos)
  have hN : forbiddenCount π h ≤ 2 := by unfold forbiddenCount; split <;> omega
  have hv : (Fintype.card F : ℝ) ^ π.natDegree ≠ 0 := by positivity
  unfold badProbability hitWeight localSurvival
  rw [Nat.cast_sub (hN.trans (by omega)), Nat.cast_pow]
  unfold forbiddenCount
  field_simp
  ring

theorem one_sub_badProbability_eq_localSurvival [Fintype F] (hq : 3 ≤ Fintype.card F)
    {π : F[X]} (hπ : Irreducible π) (h : F[X]) :
    1 - badProbability h π = localSurvival π h := by
  rw [badProbability_eq_hitWeight hq hπ h, hitWeight]
  ring

/-- **Exact Match with Hardy–Littlewood `singularLocalFactor`**:
For every monic prime `π` and every shift `h`, the two-endpoint local survival factor equals
`(1 - |π|⁻¹)^2 * singularLocalFactor F h π`. -/
theorem localSurvival_eq_mul_singularLocalFactor [Fintype F] (hq : 3 ≤ Fintype.card F)
    (h : F[X]) (π : MonicPrime F) :
    localSurvival π.1 h =
      (1 - (polyNorm F π.1 : ℝ)⁻¹) ^ 2 * singularLocalFactor F h π := by
  have hq₁ : 1 ≤ Fintype.card F := by omega
  have hP : 3 ≤ Fintype.card F ^ π.1.natDegree :=
    hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ hq₁ π.2.2.natDegree_pos)
  have hqR : (3 : ℝ) ≤ (Fintype.card F : ℝ) ^ π.1.natDegree := by exact_mod_cast hP
  have hne0 : (Fintype.card F : ℝ) ^ π.1.natDegree ≠ 0 := by linarith
  have hne1 : (Fintype.card F : ℝ) ^ π.1.natDegree - 1 ≠ 0 := by linarith
  have hnorm : (polyNorm F π.1 : ℝ) = (Fintype.card F : ℝ) ^ π.1.natDegree := by
    simp [polyNorm, π.2.1.ne_zero]
  unfold localSurvival forbiddenCount singularLocalFactor
  rw [hnorm]
  by_cases hdiv : π.1 ∣ h
  · rw [ite_eq_left hdiv, ite_eq_left hdiv, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    have h1 : 1 - ((Fintype.card F : ℝ) ^ π.1.natDegree)⁻¹ ≠ 0 := by
      have : ((Fintype.card F : ℝ) ^ π.1.natDegree)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    field_simp
  · rw [ite_eq_right hdiv, ite_eq_right hdiv, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring

/-- Product form of the local survival factorization against `singularLocalFactor`. -/
theorem prod_localSurvival_eq_singular_weighted [Fintype F] (hq : 3 ≤ Fintype.card F)
    (h : F[X]) (S : Finset (MonicPrime F)) :
    (∏ π ∈ S, localSurvival π.1 h) =
      (∏ π ∈ S, (1 - (polyNorm F π.1 : ℝ)⁻¹) ^ 2) * (∏ π ∈ S, singularLocalFactor F h π) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun π _ => localSurvival_eq_mul_singularLocalFactor hq h π

/-- Single-prime rough avoidance count in `M F n` matches `singularLocalFactor F h π` identically. -/
theorem card_monic_affine_prime_avoid [Fintype F] (hq : 3 ≤ Fintype.card F)
    (n : ℕ) (slope : Fˣ) (h : F[X]) (π : MonicPrime F) (hn : π.1.natDegree ≤ n) :
    (Nat.card { X : M F n // ¬ (π.1 ∣ X.1 ∨ π.1 ∣ affine F slope h X.1) } : ℝ) =
      (Fintype.card F : ℝ) ^ n *
        ((1 - (polyNorm F π.1 : ℝ)⁻¹) ^ 2 * singularLocalFactor F h π) := by
  have hbad := card_marked_bad_intersection_real n ({π.1} : Finset F[X]) id slope h 1 1
    monic_one monic_one isCoprime_one_left
    (fun p hp => by simp only [mem_singleton] at hp; rw [hp]; exact π.2.1)
    (fun p hp => by simp only [mem_singleton] at hp; rw [hp, one_mul]; exact isCoprime_one_left)
    (fun a ha b hb hab => by
      simp only [mem_singleton] at ha hb
      exact (hab (ha.trans hb.symm)).elim)
    (by simpa [one_mul] using hn)
  have hcompl :
      Nat.card { X : M F n // ¬ (π.1 ∣ X.1 ∨ π.1 ∣ affine F slope h X.1) } +
        Nat.card { X : M F n // (1 ∣ X.1) ∧ (1 ∣ affine F slope h X.1) ∧
          ∀ p ∈ ({π.1} : Finset F[X]), p ∣ X.1 ∨ p ∣ affine F slope h X.1 } =
        Fintype.card (M F n) := by
    let P (X : M F n) : Prop := π.1 ∣ X.1 ∨ π.1 ∣ affine F slope h X.1
    have he1 : { X : M F n // ¬ (π.1 ∣ X.1 ∨ π.1 ∣ affine F slope h X.1) } ≃
        { X : M F n // ¬ P X } := Equiv.refl _
    have he2 : { X : M F n // (1 ∣ X.1) ∧ (1 ∣ affine F slope h X.1) ∧
          ∀ p ∈ ({π.1} : Finset F[X]), p ∣ X.1 ∨ p ∣ affine F slope h X.1 } ≃
        { X : M F n // P X } :=
      Equiv.subtypeEquivRight fun X => by simp [P]
    rw [Nat.card_congr he1, Nat.card_congr he2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le P)]
  have hcomplR :
      (Nat.card { X : M F n // ¬ (π.1 ∣ X.1 ∨ π.1 ∣ affine F slope h X.1) } : ℝ) =
        (Fintype.card F : ℝ) ^ n -
          (Nat.card { X : M F n // (1 ∣ X.1) ∧ (1 ∣ affine F slope h X.1) ∧
            ∀ p ∈ ({π.1} : Finset F[X]), p ∣ X.1 ∨ p ∣ affine F slope h X.1 } : ℝ) := by
    have hc : (Nat.card { X : M F n // ¬ (π.1 ∣ X.1 ∨ π.1 ∣ affine F slope h X.1) } : ℝ) +
        (Nat.card { X : M F n // (1 ∣ X.1) ∧ (1 ∣ affine F slope h X.1) ∧
          ∀ p ∈ ({π.1} : Finset F[X]), p ∣ X.1 ∨ p ∣ affine F slope h X.1 } : ℝ) =
        (Fintype.card F : ℝ) ^ n := by
      rw [card_M] at hcompl
      exact_mod_cast hcompl
    linarith
  simp only [id_eq] at hbad
  rw [hcomplR, hbad, ← localSurvival_eq_mul_singularLocalFactor hq h π,
    ← one_sub_badProbability_eq_localSurvival hq π.2.2 h]
  simp only [one_mul, natDegree_one, Nat.sub_zero, prod_singleton]
  ring

end ExactAffineCRT

/-! ## Part 2B: Single-Block Even/Odd Bonferroni & Multi-Block Dyadic Fundamental Lemma on `M F n` -/

section AnchoredBonferroniAndDyadicSieve

variable {F : Type*} [Field F] [Fintype F]

/-- Odd-truncated Bonferroni lower weight `∑_{r < 2k} (-1)^r choose(b, r)`. -/
def bonfLower (b k : ℕ) : ℝ :=
  ∑ r ∈ range (2 * k), (-1 : ℝ) ^ r * (b.choose r : ℝ)

theorem bonfLower_zero {k : ℕ} (hk : 1 ≤ k) : bonfLower 0 k = 1 := by
  unfold bonfLower
  have hpos : 2 * k = (2 * k - 1) + 1 := by omega
  rw [hpos, Finset.sum_range_succ']
  simp

theorem bonfLower_succ {b k : ℕ} (hk : 1 ≤ k) :
    bonfLower (b + 1) k = -((b.choose (2 * k - 1) : ℕ) : ℝ) := by
  have hpos : 2 * k = (2 * k - 1) + 1 := by omega
  have h := Int.alternating_sum_range_choose_eq_choose (n := b) (m := 2 * k - 1)
  have hodd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have hsign : (-1 : ℤ) ^ (2 * k - 1) = -1 := by
    rw [hodd, pow_succ, pow_mul]
    norm_num
  rw [hsign, neg_one_mul, ← hpos] at h
  unfold bonfLower
  exact_mod_cast h

/-- Exact pointwise odd Bonferroni lower bound `bonfLower b k ≤ avoid b` for every `k ≥ 1`. -/
theorem bonfLower_le_avoid (b : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    bonfLower b k ≤ OddTwin.Bonferroni.avoid b := by
  cases b with
  | zero =>
    rw [bonfLower_zero hk, OddTwin.Bonferroni.avoid, ite_eq_left rfl]
  | succ b =>
    rw [bonfLower_succ hk, OddTwin.Bonferroni.avoid, ite_eq_right (Nat.succ_ne_zero b)]
    linarith [Nat.cast_nonneg (α := ℝ) (b.choose (2 * k - 1))]

/-- Subsets of cardinality strictly less than `2k` (i.e. `≤ 2k - 1`) for the lower Bonferroni sieve. -/
def lowerTests {α : Type*} [DecidableEq α] (B : Finset α) (k : ℕ) : Finset (Finset α) :=
  B.powerset.filter (fun L => L.card < 2 * k)

theorem mem_lowerTests {α : Type*} [DecidableEq α] {B L : Finset α} {k : ℕ} :
    L ∈ lowerTests B k ↔ L ⊆ B ∧ L.card < 2 * k := by
  simp [lowerTests]

private theorem lowerTests_eq_biUnion {α : Type*} [DecidableEq α] (B : Finset α) (k : ℕ) :
    lowerTests B k = (range (2 * k)).biUnion B.powersetCard := by
  ext L
  rw [mem_lowerTests, mem_biUnion]
  constructor
  · rintro ⟨hL, hk⟩
    exact ⟨L.card, mem_range.mpr hk, mem_powersetCard.mpr ⟨hL, rfl⟩⟩
  · rintro ⟨n, hn, hL⟩
    obtain ⟨hS, he⟩ := mem_powersetCard.mp hL
    exact ⟨hS, he ▸ mem_range.mp hn⟩

theorem bonfLower_eq_subset_sum {α : Type*} [DecidableEq α] (S : Finset α) (P : α → Prop)
    [DecidablePred P] (k : ℕ) :
    bonfLower (S.filter P).card k =
      ∑ L ∈ lowerTests S k, if ∀ p ∈ L, P p then (-1 : ℝ) ^ L.card else 0 := by
  have hD : (↑(range (2 * k)) : Set ℕ).PairwiseDisjoint S.powersetCard := by
    intro a _ b _ h
    exact disjoint_left.mpr fun _ ha hb =>
      h ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  rw [lowerTests_eq_biUnion, sum_biUnion hD]
  unfold bonfLower
  refine sum_congr rfl fun r _ => ?_
  rw [OddTwin.Bonferroni.choose_eq_subset_witness, mul_sum]
  refine sum_congr rfl fun L hL => ?_
  rw [(mem_powersetCard.mp hL).2]
  split <;> simp

/-- Lower single-block model weight `∑_{L ⊆ B, |L| < 2k} (-1)^|L| ∏_{π ∈ L} hitWeight π h`. -/
def modelLower (h : F[X]) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ L ∈ lowerTests B k, (-1 : ℝ) ^ L.card * ∏ π ∈ L, hitWeight π h

/-- Anchored divisor-pair indicator on `M F n`. -/
def anchoredInd (slope : Fˣ) (h E J : F[X]) {n : ℕ} (X : M F n) : ℝ :=
  if E ∣ X.1 ∧ J ∣ affine F slope h X.1 then 1 else 0

/-- Bad-prime hit indicator for a subset `L` on `(X, slope * X + h)`. -/
def anchoredHitMask (slope : Fˣ) (h : F[X]) (L : Finset F[X]) {n : ℕ} (X : M F n) : ℝ :=
  if ∀ π ∈ L, π ∣ X.1 ∨ π ∣ affine F slope h X.1 then 1 else 0

/-- Rough-prime avoidance indicator for a subset `L` on `(X, slope * X + h)`. -/
def anchoredAvoidMask (slope : Fˣ) (h : F[X]) (L : Finset F[X]) {n : ℕ} (X : M F n) : ℝ :=
  if ∀ π ∈ L, ¬ (π ∣ X.1 ∨ π ∣ affine F slope h X.1) then 1 else 0

/-- Empirical count of `X ∈ M F n` with `E ∣ X`, `J ∣ slope * X + h`, avoiding all primes in `T`. -/
def anchoredAvoidCount (n : ℕ) (slope : Fˣ) (h E J : F[X]) (T : Finset F[X]) : ℝ :=
  ∑ X : M F n, anchoredInd slope h E J X * anchoredAvoidMask slope h T X

/-- Exact local rough model `q^(n - deg(E * J)) * ∏_{π ∈ T} localSurvival π h`. -/
def anchoredRoughModel (n : ℕ) (h E J : F[X]) (T : Finset F[X]) : ℝ :=
  (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) * modelAvoid h T

/-- All monic irreducibles of degree `1 ≤ deg π ≤ y` coprime to `E * J`. -/
def offMarkPrimes (F : Type*) [Field F] [Fintype F] (E J : F[X]) (y : ℕ) : Finset F[X] :=
  (primeBand (F := F) 1 y).filter (fun π => IsCoprime (E * J) π)

theorem mem_offMarkPrimes_iff {E J : F[X]} {y : ℕ} {π : F[X]} :
    π ∈ offMarkPrimes F E J y ↔
      π.Monic ∧ Irreducible π ∧ IsCoprime (E * J) π ∧ π.natDegree ≤ y := by
  simp only [offMarkPrimes, mem_filter, mem_primeBand_iff]
  constructor
  · rintro ⟨⟨hm, hi, _, hle⟩, hc⟩
    exact ⟨hm, hi, hc, hle⟩
  · rintro ⟨hm, hi, hc, hle⟩
    exact ⟨⟨hm, hi, hi.natDegree_pos, hle⟩, hc⟩

omit [Fintype F] in
theorem anchoredInd_nonneg (slope : Fˣ) (h E J : F[X]) {n : ℕ} (X : M F n) :
    0 ≤ anchoredInd slope h E J X := by
  unfold anchoredInd
  split <;> norm_num

omit [Fintype F] in
private theorem anchoredHitMask_eq_prod (slope : Fˣ) (h : F[X]) (L : Finset F[X])
    {n : ℕ} (X : M F n) :
    anchoredHitMask slope h L X = ∏ π ∈ L, anchoredHitMask slope h {π} X := by
  simp only [anchoredHitMask, mem_singleton, forall_eq]
  rw [prod_ite_zero, prod_const_one]

omit [Fintype F] in
private theorem anchoredAvoidMask_eq_prod (slope : Fˣ) (h : F[X]) (L : Finset F[X])
    {n : ℕ} (X : M F n) :
    anchoredAvoidMask slope h L X = ∏ π ∈ L, anchoredAvoidMask slope h {π} X := by
  simp only [anchoredAvoidMask, mem_singleton, forall_eq]
  rw [prod_ite_zero, prod_const_one]

omit [Fintype F] in
private theorem anchored_local_avoid_eq (slope : Fˣ) (h : F[X]) (B : Finset F[X])
    {n : ℕ} (X : M F n) :
    OddTwin.Bonferroni.avoid (B.filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card =
      anchoredAvoidMask slope h B X := by
  have he : (B.filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card = 0 ↔
      ∀ π ∈ B, ¬ (π ∣ X.1 ∨ π ∣ affine F slope h X.1) := by
    rw [card_eq_zero, filter_eq_empty_iff]
  unfold OddTwin.Bonferroni.avoid anchoredAvoidMask
  exact if_congr he rfl rfl

omit [Fintype F] in
private theorem anchored_row_upper_eq_tests (slope : Fˣ) (h : F[X]) (B : Finset F[X]) (k : ℕ)
    {n : ℕ} (X : M F n) :
    OddTwin.Bonferroni.upper (B.filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card k =
      ∑ L ∈ upperTests B k, (-1 : ℝ) ^ L.card * anchoredHitMask slope h L X := by
  have hD : (↑(range (2 * k + 1)) : Set ℕ).PairwiseDisjoint B.powersetCard := by
    intro a _ b _ hn
    exact disjoint_left.mpr fun _ ha hb =>
      hn ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  have hbi : upperTests B k = (range (2 * k + 1)).biUnion B.powersetCard := by
    ext L
    rw [mem_upperTests, mem_biUnion]
    constructor
    · rintro ⟨hL, hk⟩
      exact ⟨L.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨hL, rfl⟩⟩
    · rintro ⟨r, hr, hL⟩
      obtain ⟨hS, he⟩ := mem_powersetCard.mp hL
      exact ⟨hS, by have := mem_range.mp hr; omega⟩
  rw [hbi, sum_biUnion hD, OddTwin.Bonferroni.upper_eq_subset_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun L hL => ?_
  rw [(mem_powersetCard.mp hL).2]
  by_cases hx : ∀ π ∈ L, π ∣ X.1 ∨ π ∣ affine F slope h X.1 <;> simp [anchoredHitMask, hx]

omit [Fintype F] in
private theorem anchored_row_tail_eq_tests (slope : Fˣ) (h : F[X]) (B : Finset F[X]) (k : ℕ)
    {n : ℕ} (X : M F n) :
    ((B.filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card.choose (2 * k + 1) : ℝ) =
      ∑ L ∈ B.powersetCard (2 * k + 1), anchoredHitMask slope h L X := by
  simpa [anchoredHitMask] using
    OddTwin.Bonferroni.choose_eq_subset_witness B
      (fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1) (2 * k + 1)

/-- Exact CRT evaluation of a single hit-subset indicator on `M F n`. -/
theorem sum_anchoredHitMask (hq : 3 ≤ Fintype.card F) (n : ℕ) (slope : Fˣ) (h E J : F[X])
    (hEm : E.Monic) (hJm : J.Monic) (hEJ : IsCoprime E J)
    (L : Finset F[X])
    (hL : ∀ π ∈ L, π.Monic ∧ Irreducible π ∧ IsCoprime (E * J) π)
    (hFit : (E * J * ∏ π ∈ L, π).natDegree ≤ n) :
    (∑ X : M F n, anchoredInd slope h E J X * anchoredHitMask slope h L X) =
      (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) * ∏ π ∈ L, hitWeight π h := by
  have hsum :
      (∑ X : M F n, anchoredInd slope h E J X * anchoredHitMask slope h L X) =
        (Nat.card { X : M F n // (E ∣ X.1) ∧ (J ∣ affine F slope h X.1) ∧
          ∀ π ∈ L, π ∣ X.1 ∨ π ∣ affine F slope h X.1 } : ℝ) := by
    have hpt (X : M F n) :
        anchoredInd slope h E J X * anchoredHitMask slope h L X =
          if (E ∣ X.1) ∧ (J ∣ affine F slope h X.1) ∧
            ∀ π ∈ L, π ∣ X.1 ∨ π ∣ affine F slope h X.1 then (1 : ℝ) else 0 := by
      unfold anchoredInd anchoredHitMask
      by_cases h1 : E ∣ X.1 ∧ J ∣ affine F slope h X.1
      · by_cases h2 : ∀ π ∈ L, π ∣ X.1 ∨ π ∣ affine F slope h X.1
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2⟩, mul_one]
        · have hnot : ¬ ((E ∣ X.1) ∧ (J ∣ affine F slope h X.1) ∧
              ∀ π ∈ L, π ∣ X.1 ∨ π ∣ affine F slope h X.1) := fun hx => h2 hx.2.2
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot, mul_zero]
      · have hnot : ¬ ((E ∣ X.1) ∧ (J ∣ affine F slope h X.1) ∧
            ∀ π ∈ L, π ∣ X.1 ∨ π ∣ affine F slope h X.1) := fun hx => h1 ⟨hx.1, hx.2.1⟩
        rw [ite_eq_right h1, ite_eq_right hnot, zero_mul]
    simp_rw [hpt, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
  rw [hsum]
  have hcrt := card_marked_bad_intersection_real n L id slope h E J hEm hJm hEJ
    (fun π hπ => (hL π hπ).1)
    (fun π hπ => (hL π hπ).2.2)
    (fun a ha b hb hab => isCoprime_of_distinct_monic_irreducibles
      (hL a ha).1 (hL a ha).2.1 (hL b hb).1 (hL b hb).2.1 hab)
    (by simpa only [id_eq] using hFit)
  simp only [id_eq] at hcrt
  rw [hcrt]
  congr 1
  exact prod_congr rfl fun π hπ => badProbability_eq_hitWeight hq (hL π hπ).2.1 h

/-- **Exact Single-Block Even/Odd Bonferroni Sandwich on `M F n`**:
For any coprime monic `(E, J)`, prime family `T` of degree `≤ y` coprime to `E * J`, and `K ≥ 1`
with `E.natDegree + J.natDegree + (2 * K) * y ≤ n`, the empirical anchored rough count is
sandwiched between the exact model lower (`ω ≤ 2K - 1`) and upper (`ω ≤ 2K`) Bonferroni sums. -/
theorem anchored_bonferroni_sandwich (hq : 3 ≤ Fintype.card F) (n y K : ℕ) (hK : 1 ≤ K)
    (slope : Fˣ) (h E J : F[X]) (hEm : E.Monic) (hJm : J.Monic) (hEJ : IsCoprime E J)
    (T : Finset F[X])
    (hT : ∀ π ∈ T, π.Monic ∧ Irreducible π ∧ IsCoprime (E * J) π ∧ π.natDegree ≤ y)
    (hWidth : E.natDegree + J.natDegree + (2 * K) * y ≤ n) :
    (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) * modelLower h T K ≤
      anchoredAvoidCount n slope h E J T ∧
    anchoredAvoidCount n slope h E J T ≤
      (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) * modelUpper h T K := by
  have hfit (L : Finset F[X]) (hLT : L ⊆ T) (hcard : L.card ≤ 2 * K) :
      (E * J * ∏ π ∈ L, π).natDegree ≤ n := by
    have hLm : (∏ π ∈ L, π).Monic :=
      monic_prod_of_monic L id fun π hπ => (hT π (hLT hπ)).1
    rw [(hEm.mul hJm).natDegree_mul hLm, hEm.natDegree_mul hJm,
      natDegree_prod_of_monic L (fun π : F[X] => π) fun π hπ => (hT π (hLT hπ)).1]
    have hdegL : (∑ π ∈ L, π.natDegree) ≤ L.card * y := by
      calc
        ∑ π ∈ L, π.natDegree ≤ ∑ _π ∈ L, y := sum_le_sum fun π hπ => (hT π (hLT hπ)).2.2.2
        _ = L.card * y := by simp
    exact (Nat.add_le_add_left (hdegL.trans (Nat.mul_le_mul_right y hcard)) _).trans hWidth
  have hLowEval :
      (∑ X : M F n, anchoredInd slope h E J X *
          bonfLower (T.filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card K) =
        (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) * modelLower h T K := by
    have hpt (X : M F n) :
        bonfLower (T.filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card K =
          ∑ L ∈ lowerTests T K, (-1 : ℝ) ^ L.card * anchoredHitMask slope h L X := by
      rw [bonfLower_eq_subset_sum]
      refine sum_congr rfl fun L _ => ?_
      by_cases hx : ∀ π ∈ L, π ∣ X.1 ∨ π ∣ affine F slope h X.1 <;> simp [anchoredHitMask, hx]
    simp_rw [hpt, mul_sum]
    rw [sum_comm]
    unfold modelLower
    rw [mul_sum]
    refine sum_congr rfl fun L hL => ?_
    obtain ⟨hLT, hcard⟩ := mem_lowerTests.mp hL
    have hpull :
        (∑ X : M F n, anchoredInd slope h E J X *
            ((-1 : ℝ) ^ L.card * anchoredHitMask slope h L X)) =
          (-1 : ℝ) ^ L.card *
            ∑ X : M F n, anchoredInd slope h E J X * anchoredHitMask slope h L X := by
      rw [mul_sum]
      refine sum_congr rfl fun X _ => by ring
    rw [hpull, sum_anchoredHitMask hq n slope h E J hEm hJm hEJ L
      (fun π hπ => ⟨(hT π (hLT hπ)).1, (hT π (hLT hπ)).2.1, (hT π (hLT hπ)).2.2.1⟩)
      (hfit L hLT hcard.le)]
    ring
  have hUpEval :
      (∑ X : M F n, anchoredInd slope h E J X *
          OddTwin.Bonferroni.upper
            (T.filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card K) =
        (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) * modelUpper h T K := by
    simp_rw [anchored_row_upper_eq_tests, mul_sum]
    rw [sum_comm]
    unfold modelUpper
    rw [mul_sum]
    refine sum_congr rfl fun L hL => ?_
    obtain ⟨hLT, hcard⟩ := mem_upperTests.mp hL
    have hpull :
        (∑ X : M F n, anchoredInd slope h E J X *
            ((-1 : ℝ) ^ L.card * anchoredHitMask slope h L X)) =
          (-1 : ℝ) ^ L.card *
            ∑ X : M F n, anchoredInd slope h E J X * anchoredHitMask slope h L X := by
      rw [mul_sum]
      refine sum_congr rfl fun X _ => by ring
    rw [hpull, sum_anchoredHitMask hq n slope h E J hEm hJm hEJ L
      (fun π hπ => ⟨(hT π (hLT hπ)).1, (hT π (hLT hπ)).2.1, (hT π (hLT hπ)).2.2.1⟩)
      (hfit L hLT hcard)]
    ring
  constructor
  · rw [← hLowEval]
    unfold anchoredAvoidCount
    refine sum_le_sum fun X _ => ?_
    rw [← anchored_local_avoid_eq]
    exact mul_le_mul_of_nonneg_left (bonfLower_le_avoid _ hK) (anchoredInd_nonneg _ _ _ _ X)
  · rw [← hUpEval]
    unfold anchoredAvoidCount
    refine sum_le_sum fun X _ => ?_
    rw [← anchored_local_avoid_eq]
    exact mul_le_mul_of_nonneg_left (OddTwin.Bonferroni.block_bounds _ K).2.1
      (anchoredInd_nonneg _ _ _ _ X)

/-- Exact transfer of products of short block tests from `M F n` to the independent local model. -/
theorem anchored_sum_block_tests (hq : 3 ≤ Fintype.card F) {ι : Type*}
    (n : ℕ) (slope : Fˣ) (h E J : F[X]) (hEm : E.Monic) (hJm : J.Monic) (hEJ : IsCoprime E J)
    (Jidx : Finset ι) (B : ι → Finset F[X]) (𝒯 : ι → Finset (Finset F[X]))
    (c : ι → Finset F[X] → ℝ) (r D : ι → ℕ)
    (hDisj : (↑Jidx : Set ι).PairwiseDisjoint B)
    (hPrime : ∀ i ∈ Jidx, ∀ π ∈ B i, π.Monic ∧ Irreducible π ∧ IsCoprime (E * J) π)
    (hDeg : ∀ i ∈ Jidx, ∀ π ∈ B i, π.natDegree ≤ D i)
    (h𝒯 : ∀ i ∈ Jidx, ∀ L ∈ 𝒯 i, L ⊆ B i ∧ L.card ≤ r i)
    (hWidth : E.natDegree + J.natDegree + (∑ i ∈ Jidx, r i * D i) ≤ n) :
    (∑ X : M F n, anchoredInd slope h E J X *
        ∏ i ∈ Jidx, ∑ L ∈ 𝒯 i, c i L * anchoredHitMask slope h L X) =
      (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) *
        ∏ i ∈ Jidx, ∑ L ∈ 𝒯 i, c i L * ∏ π ∈ L, hitWeight π h := by
  have hexp :
      (∑ X : M F n, anchoredInd slope h E J X *
          ∏ i ∈ Jidx, ∑ L ∈ 𝒯 i, c i L * anchoredHitMask slope h L X) =
        ∑ l ∈ Jidx.pi 𝒯,
          ∑ X : M F n, anchoredInd slope h E J X *
            ∏ i ∈ Jidx.attach, c i.1 (l i.1 i.2) * anchoredHitMask slope h (l i.1 i.2) X := by
    calc
      _ = ∑ X : M F n, ∑ l ∈ Jidx.pi 𝒯, anchoredInd slope h E J X *
            ∏ i ∈ Jidx.attach, c i.1 (l i.1 i.2) * anchoredHitMask slope h (l i.1 i.2) X := by
        refine sum_congr rfl fun X _ => ?_
        rw [prod_sum, mul_sum]
      _ = _ := sum_comm
  rw [hexp, prod_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  let L (i : ↥Jidx) := l i.1 i.2
  let W := Jidx.attach.biUnion L
  have hL (i : ↥Jidx) : L i ⊆ B i.1 ∧ (L i).card ≤ r i.1 :=
    h𝒯 i.1 i.2 _ (mem_pi.mp hl i.1 i.2)
  have hd : (↑Jidx.attach : Set ↥Jidx).PairwiseDisjoint L := by
    intro i _ j _ hne
    exact (hDisj i.2 j.2 (fun he => hne (Subtype.ext he))).mono (hL i).1 (hL j).1
  have hW (π : F[X]) (hπ : π ∈ W) : π.Monic ∧ Irreducible π ∧ IsCoprime (E * J) π := by
    obtain ⟨i, _, hπi⟩ := mem_biUnion.mp hπ
    exact hPrime i.1 i.2 π ((hL i).1 hπi)
  have hCap : (E * J * ∏ π ∈ W, π).natDegree ≤ n := by
    have hWm : (∏ π ∈ W, π).Monic := monic_prod_of_monic W id fun π hπ => (hW π hπ).1
    rw [(hEm.mul hJm).natDegree_mul hWm, hEm.natDegree_mul hJm,
      natDegree_prod_of_monic W (fun π : F[X] => π) fun π hπ => (hW π hπ).1]
    have hWdeg : (∑ π ∈ W, π.natDegree) ≤ ∑ i ∈ Jidx, r i * D i := by
      change (∑ π ∈ Jidx.attach.biUnion L, π.natDegree) ≤ _
      rw [sum_biUnion hd]
      calc
        _ ≤ ∑ i ∈ Jidx.attach, r i.1 * D i.1 := by
          refine sum_le_sum fun i _ => ?_
          calc
            _ ≤ ∑ _π ∈ L i, D i.1 := sum_le_sum fun π hπ => hDeg i.1 i.2 π ((hL i).1 hπ)
            _ = (L i).card * D i.1 := by simp
            _ ≤ r i.1 * D i.1 := Nat.mul_le_mul_right _ (hL i).2
        _ = ∑ i ∈ Jidx, r i * D i := sum_attach Jidx fun i => r i * D i
    exact (Nat.add_le_add_left hWdeg _).trans hWidth
  have hMask (X : M F n) :
      (∏ i ∈ Jidx.attach, anchoredHitMask slope h (L i) X) = anchoredHitMask slope h W X := by
    rw [anchoredHitMask_eq_prod slope h W X, show W = Jidx.attach.biUnion L from rfl,
      prod_biUnion hd]
    exact prod_congr rfl fun i _ => anchoredHitMask_eq_prod slope h (L i) X
  calc
    (∑ X : M F n, anchoredInd slope h E J X *
        ∏ i ∈ Jidx.attach, c i.1 (L i) * anchoredHitMask slope h (L i) X)
      = (∏ i ∈ Jidx.attach, c i.1 (L i)) *
          ∑ X : M F n, anchoredInd slope h E J X * anchoredHitMask slope h W X := by
        rw [mul_sum]
        refine sum_congr rfl fun X _ => ?_
        rw [prod_mul_distrib, hMask X]
        ring
    _ = (∏ i ∈ Jidx.attach, c i.1 (L i)) *
          ((Fintype.card F : ℝ) ^ (n - (E * J).natDegree) * ∏ π ∈ W, hitWeight π h) := by
        rw [sum_anchoredHitMask hq n slope h E J hEm hJm hEJ W hW hCap]
    _ = (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) *
          ∏ i ∈ Jidx.attach, c i.1 (L i) * ∏ π ∈ L i, hitWeight π h := by
        rw [show W = Jidx.attach.biUnion L from rfl, prod_biUnion hd, prod_mul_distrib]
        ring

/-- Multi-block Bonferroni error comparison on `M F n` against the exact local product model. -/
theorem anchored_abs_avoid_sub_model_le (hq : 3 ≤ Fintype.card F) {ι : Type*} [DecidableEq ι]
    (n : ℕ) (slope : Fˣ) (h E J : F[X]) (hEm : E.Monic) (hJm : J.Monic) (hEJ : IsCoprime E J)
    (Jidx : Finset ι) (B : ι → Finset F[X]) (k D : ι → ℕ)
    (hDisj : (↑Jidx : Set ι).PairwiseDisjoint B)
    (hPrime : ∀ i ∈ Jidx, ∀ π ∈ B i, π.Monic ∧ Irreducible π ∧ IsCoprime (E * J) π)
    (hDeg : ∀ i ∈ Jidx, ∀ π ∈ B i, π.natDegree ≤ D i)
    (hWidth : E.natDegree + J.natDegree + (∑ i ∈ Jidx, (2 * k i + 1) * D i) ≤ n) :
    |anchoredAvoidCount n slope h E J (Jidx.biUnion B) -
      anchoredRoughModel n h E J (Jidx.biUnion B)| ≤
      (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) *
        ∑ i ∈ Jidx, modelTail h (B i) (k i) * ∏ j ∈ Jidx.erase i, modelUpper h (B j) (k j) := by
  let Q : ℝ := (Fintype.card F : ℝ) ^ (n - (E * J).natDegree)
  have hQ0 : 0 ≤ Q := by positivity
  let rowU (i : ι) (X : M F n) : ℝ :=
    OddTwin.Bonferroni.upper ((B i).filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card (k i)
  let rowE (i : ι) (X : M F n) : ℝ :=
    (((B i).filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card.choose (2 * k i + 1) : ℝ)
  let blkU (X : M F n) : ℝ := ∏ i ∈ Jidx, rowU i X
  let blkE (X : M F n) : ℝ := ∑ i ∈ Jidx, rowE i X * ∏ j ∈ Jidx.erase i, rowU j X
  have hPt (X : M F n) :
      anchoredAvoidMask slope h (Jidx.biUnion B) X ≤ blkU X ∧
        blkU X - anchoredAvoidMask slope h (Jidx.biUnion B) X ≤ blkE X := by
    have hEq : anchoredAvoidMask slope h (Jidx.biUnion B) X =
        ∏ i ∈ Jidx, anchoredAvoidMask slope h (B i) X := by
      rw [anchoredAvoidMask_eq_prod, prod_biUnion hDisj]
      exact prod_congr rfl fun i _ => (anchoredAvoidMask_eq_prod slope h (B i) X).symm
    have hh := OddTwin.Bonferroni.block_product_error Jidx
      (fun i => ((B i).filter fun π => π ∣ X.1 ∨ π ∣ affine F slope h X.1).card) k
    simp only [anchored_local_avoid_eq, ← hEq] at hh
    exact ⟨sub_nonneg.mp hh.1, hh.2⟩
  let v (i : ι) := modelAvoid h (B i)
  let u (i : ι) := modelUpper h (B i) (k i)
  let e (i : ι) := modelTail h (B i) (k i)
  let ρ := anchoredAvoidCount n slope h E J (Jidx.biUnion B)
  let U := ∏ i ∈ Jidx, u i
  let V := ∏ i ∈ Jidx, v i
  let E_tail := ∑ i ∈ Jidx, e i * ∏ j ∈ Jidx.erase i, u j
  have hV : modelAvoid h (Jidx.biUnion B) = V := prod_biUnion hDisj
  have hU_sum : (∑ X : M F n, anchoredInd slope h E J X * blkU X) = Q * U := by
    have hr (X : M F n) : blkU X =
        ∏ i ∈ Jidx, ∑ L ∈ upperTests (B i) (k i),
          (-1 : ℝ) ^ L.card * anchoredHitMask slope h L X :=
      prod_congr rfl fun i _ => anchored_row_upper_eq_tests slope h (B i) (k i) X
    simp_rw [hr]
    exact anchored_sum_block_tests hq n slope h E J hEm hJm hEJ Jidx B
      (fun i => upperTests (B i) (k i)) (fun _ L => (-1 : ℝ) ^ L.card)
      (fun i => 2 * k i + 1) D hDisj hPrime hDeg
      (fun i _ L hL => ⟨(mem_upperTests.mp hL).1, (mem_upperTests.mp hL).2.trans (by omega)⟩)
      hWidth
  have hE_sum : (∑ X : M F n, anchoredInd slope h E J X * blkE X) = Q * E_tail := by
    have hexp :
        (∑ X : M F n, anchoredInd slope h E J X * blkE X) =
          ∑ i ∈ Jidx, ∑ X : M F n, anchoredInd slope h E J X *
            (rowE i X * ∏ j ∈ Jidx.erase i, rowU j X) := by
      simp_rw [blkE, mul_sum]
      exact sum_comm
    rw [hexp, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    let 𝒯 (j : ι) := if j = i then (B j).powersetCard (2 * k j + 1) else upperTests (B j) (k j)
    let c (j : ι) (L : Finset F[X]) := if j = i then (1 : ℝ) else (-1 : ℝ) ^ L.card
    have h𝒯 : ∀ j ∈ Jidx, ∀ L ∈ 𝒯 j, L ⊆ B j ∧ L.card ≤ 2 * k j + 1 := by
      intro j _ L hL
      by_cases hji : j = i
      · simp only [𝒯, ite_eq_left hji] at hL
        exact ⟨(mem_powersetCard.mp hL).1, (mem_powersetCard.mp hL).2.le⟩
      · simp only [𝒯, ite_eq_right hji] at hL
        exact ⟨(mem_upperTests.mp hL).1, (mem_upperTests.mp hL).2.trans (by omega)⟩
    have hLocal (X : M F n) :
        rowE i X * (∏ j ∈ Jidx.erase i, rowU j X) =
          ∏ j ∈ Jidx, ∑ L ∈ 𝒯 j, c j L * anchoredHitMask slope h L X := by
      rw [← mul_prod_erase Jidx (fun j => ∑ L ∈ 𝒯 j, c j L * anchoredHitMask slope h L X) hi]
      congr 1
      · simp only [𝒯, c, ite_eq_left rfl, one_mul, rowE, anchored_row_tail_eq_tests]
      · refine prod_congr rfl fun j hj => ?_
        have hn := (mem_erase.mp hj).1
        simp only [𝒯, c, ite_eq_right hn, rowU, anchored_row_upper_eq_tests]
    simp_rw [hLocal]
    rw [anchored_sum_block_tests hq n slope h E J hEm hJm hEJ Jidx B 𝒯 c
      (fun j => 2 * k j + 1) D hDisj hPrime hDeg h𝒯 hWidth]
    rw [← mul_prod_erase Jidx (fun j => ∑ L ∈ 𝒯 j, c j L * ∏ π ∈ L, hitWeight π h) hi]
    congr 2
    · simp only [𝒯, c, ite_eq_left rfl, one_mul, e, modelTail]
    · refine prod_congr rfl fun j hj => ?_
      have hn := (mem_erase.mp hj).1
      simp only [𝒯, c, ite_eq_right hn, u, modelUpper]
  have h1 : ρ ≤ Q * U := by
    rw [← hU_sum]
    refine sum_le_sum fun X _ =>
      mul_le_mul_of_nonneg_left (hPt X).1 (anchoredInd_nonneg _ _ _ _ X)
  have h2 : Q * U - ρ ≤ Q * E_tail := by
    rw [← hU_sum, ← hE_sum]
    change (∑ X : M F n, anchoredInd slope h E J X * blkU X) -
      (∑ X : M F n, anchoredInd slope h E J X * anchoredAvoidMask slope h (Jidx.biUnion B) X) ≤ _
    rw [← sum_sub_distrib]
    refine sum_le_sum fun X _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hPt X).2 (anchoredInd_nonneg _ _ _ _ X)
  have hModel (i : ι) (hi : i ∈ Jidx) : v i ≤ u i ∧ u i - v i ≤ e i :=
    modelBlock_bounds h (B i) (k i) fun π hπ => ⟨(hPrime i hi π hπ).1, (hPrime i hi π hπ).2.1⟩
  have h3 := OddTwin.Bonferroni.product_bounds Jidx v u e
    (fun i _ => prod_nonneg fun π _ => localSurvival_nonneg π h)
    (fun i hi => (hModel i hi).1) (fun i hi => (hModel i hi).2)
  have h3a : 0 ≤ Q * U - Q * V := by
    rw [← mul_sub]
    exact mul_nonneg hQ0 h3.1
  have h3b : Q * U - Q * V ≤ Q * E_tail := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left h3.2 hQ0
  change |ρ - Q * modelAvoid h (Jidx.biUnion B)| ≤ Q * E_tail
  rw [hV]
  exact abs_le.mpr ⟨by linarith only [h2, h3a], by linarith only [h1, h3b]⟩

private theorem model_block_exp_bound {ι : Type*} [DecidableEq ι]
    (h : F[X]) (Jidx : Finset ι) (B : ι → Finset F[X]) (k : ι → ℕ)
    (hB : ∀ i ∈ Jidx, ∀ π ∈ B i, π.Monic ∧ Irreducible π) (hq : 3 ≤ Fintype.card F)
    (hMass : ∀ i ∈ Jidx, (∑ π ∈ B i, hitWeight π h) ≤ 2) :
    (∑ i ∈ Jidx, modelTail h (B i) (k i) * ∏ j ∈ Jidx.erase i, modelUpper h (B j) (k j)) ≤
      (∏ i ∈ Jidx, modelAvoid h (B i)) *
        (∑ i ∈ Jidx, localRelativeTail (k i)) *
        Real.exp (∑ i ∈ Jidx, localRelativeTail (k i)) := by
  let v (i : ι) := modelAvoid h (B i)
  let u (i : ι) := modelUpper h (B i) (k i)
  let e (i : ι) := modelTail h (B i) (k i)
  let δ (i : ι) := localRelativeTail (k i)
  let σ := ∑ i ∈ Jidx, δ i
  let V := ∏ i ∈ Jidx, v i
  have hV0 (i : ι) : 0 ≤ v i := prod_nonneg fun π _ => localSurvival_nonneg π h
  have hU0 (i : ι) (hi : i ∈ Jidx) : 0 ≤ u i :=
    (hV0 i).trans (modelBlock_bounds h (B i) (k i) (hB i hi)).1
  have hδ0 (i : ι) : 0 ≤ δ i := by dsimp only [δ, localRelativeTail]; positivity
  have hE (i : ι) (hi : i ∈ Jidx) : e i ≤ δ i * v i :=
    modelTail_le_relative h (B i) (k i) (fun π hπ => (hB i hi π hπ).2) hq (hMass i hi)
  have hU (i : ι) (hi : i ∈ Jidx) : u i ≤ v i * Real.exp (δ i) := by
    have hUb := (modelBlock_bounds h (B i) (k i) (hB i hi)).2
    have hEb := hE i hi
    calc
      u i ≤ v i + δ i * v i := by linarith only [hUb, hEb]
      _ = v i * (δ i + 1) := by ring
      _ ≤ v i * Real.exp (δ i) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hV0 i)
  change (∑ i ∈ Jidx, e i * ∏ j ∈ Jidx.erase i, u j) ≤ V * σ * Real.exp σ
  calc
    _ ≤ ∑ i ∈ Jidx, V * δ i * Real.exp σ := by
      refine sum_le_sum fun i hi => ?_
      have hSub : Jidx.erase i ⊆ Jidx := erase_subset _ _
      have hExp : (∑ j ∈ Jidx.erase i, δ j) ≤ σ :=
        sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => hδ0 j
      have hPart : (∏ j ∈ Jidx.erase i, u j) ≤ (∏ j ∈ Jidx.erase i, v j) * Real.exp σ := by
        calc
          _ ≤ ∏ j ∈ Jidx.erase i, v j * Real.exp (δ j) :=
            prod_le_prod₀ (fun j hj => hU0 j (hSub hj)) (fun j hj => hU j (hSub hj))
          _ = (∏ j ∈ Jidx.erase i, v j) * Real.exp (∑ j ∈ Jidx.erase i, δ j) := by
            rw [prod_mul_distrib, ← Real.exp_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
            (prod_nonneg fun j _ => hV0 j)
      calc
        e i * ∏ j ∈ Jidx.erase i, u j
          ≤ (δ i * v i) * ((∏ j ∈ Jidx.erase i, v j) * Real.exp σ) :=
            mul_le_mul (hE i hi) hPart (prod_nonneg fun j hj => hU0 j (hSub hj))
              (mul_nonneg (hδ0 i) (hV0 i))
        _ = (v i * ∏ j ∈ Jidx.erase i, v j) * δ i * Real.exp σ := by ring
        _ = V * δ i * Real.exp σ := by rw [mul_prod_erase Jidx v hi]
    _ = V * σ * Real.exp σ := by rw [← sum_mul, ← mul_sum]

/-- **Unconditional Multi-Block Dyadic Fundamental-Lemma Rough Sieve on `M F n`**:
For any `q ≥ 3`, any unit slope `slope : Fˣ`, shift `h : F[X]`, coprime monic divisors `(E, J)`,
and prime family `T` of degree `≤ y` coprime to `E * J`, whenever
`E.natDegree + J.natDegree + (4 * K + 6) * y ≤ n`, the empirical rough count differs from
the exact local rough model by at most `relativeBlockTail K * exp(relativeBlockTail K)`
times the model (exponentially small in `K`). -/
theorem anchored_dyadic_fundamental_lemma (hq : 3 ≤ Fintype.card F)
    (n y K : ℕ) (slope : Fˣ) (h E J : F[X])
    (hEm : E.Monic) (hJm : J.Monic) (hEJ : IsCoprime E J)
    (T : Finset F[X])
    (hT : ∀ π ∈ T, π.Monic ∧ Irreducible π ∧ IsCoprime (E * J) π ∧ π.natDegree ≤ y)
    (hWidth : E.natDegree + J.natDegree + (4 * K + 6) * y ≤ n) :
    |anchoredAvoidCount n slope h E J T - anchoredRoughModel n h E J T| ≤
      anchoredRoughModel n h E J T * relativeBlockTail K * Real.exp (relativeBlockTail K) := by
  let Jidx := range (y + 1)
  let B := dyadicBlock T natDegree y
  let k (i : ℕ) := K + i
  let D (i : ℕ) := dyadicCap y i
  let σ := ∑ i ∈ Jidx, localRelativeTail (k i)
  have hPart : Jidx.biUnion B = T :=
    dyadicBlock_cover T natDegree y fun π hπ => ⟨(hT π hπ).2.1.natDegree_pos, (hT π hπ).2.2.2⟩
  have hDisj : (↑Jidx : Set ℕ).PairwiseDisjoint B :=
    fun _ _ _ _ hin => dyadicBlock_disjoint T natDegree y hin
  have hPrime (i : ℕ) (_ : i ∈ Jidx) (π : F[X]) (hπ : π ∈ B i) :
      π.Monic ∧ Irreducible π ∧ IsCoprime (E * J) π := by
    have ht := hT π (mem_filter.mp hπ).1
    exact ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have hDeg (i : ℕ) (_ : i ∈ Jidx) (π : F[X]) (hπ : π ∈ B i) : π.natDegree ≤ D i :=
    (mem_filter.mp hπ).2.2
  have hw : E.natDegree + J.natDegree + (∑ i ∈ Jidx, (2 * k i + 1) * D i) ≤ n :=
    (Nat.add_le_add_left (dyadic_degree_cost y K (y + 1)) _).trans hWidth
  have hMass (i : ℕ) (_ : i ∈ Jidx) : (∑ π ∈ B i, hitWeight π h) ≤ 2 :=
    dyadicBlock_hitMass_le h T y i (fun π hπ => ⟨(hT π hπ).1, (hT π hπ).2.1⟩) hq
  have hMain := anchored_abs_avoid_sub_model_le hq n slope h E J hEm hJm hEJ Jidx B k D
    hDisj hPrime hDeg hw
  rw [hPart] at hMain
  have hExp := model_block_exp_bound h Jidx B k
    (fun i hi π hπ => ⟨(hPrime i hi π hπ).1, (hPrime i hi π hπ).2.1⟩) hq hMass
  have hV : (∏ i ∈ Jidx, modelAvoid h (B i)) = modelAvoid h T := by
    change (∏ i ∈ Jidx, ∏ π ∈ B i, localSurvival π h) = ∏ π ∈ T, localSurvival π h
    rw [← prod_biUnion hDisj, hPart]
  have hV0 : 0 ≤ modelAvoid h T := prod_nonneg fun π _ => localSurvival_nonneg π h
  have hσ : σ ≤ relativeBlockTail K := relativeBlockTail_sum_le K (y + 1)
  have hQ0 : 0 ≤ (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) := by positivity
  refine hMain.trans ?_
  calc
    (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) *
        ∑ i ∈ Jidx, modelTail h (B i) (k i) * ∏ j ∈ Jidx.erase i, modelUpper h (B j) (k j)
      ≤ (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) *
          (modelAvoid h T * σ * Real.exp σ) := by
        rw [← hV]
        exact mul_le_mul_of_nonneg_left hExp hQ0
    _ ≤ (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) *
          (modelAvoid h T * relativeBlockTail K * Real.exp (relativeBlockTail K)) := by
        refine mul_le_mul_of_nonneg_left ?_ hQ0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hσ hV0) (Real.exp_le_exp.mpr hσ)
          (Real.exp_pos _).le (mul_nonneg hV0 (by unfold relativeBlockTail; positivity))
    _ = anchoredRoughModel n h E J T * relativeBlockTail K * Real.exp (relativeBlockTail K) := by
        unfold anchoredRoughModel
        ring

end AnchoredBonferroniAndDyadicSieve

/-! ## Part 2C: Explicit Exponential Rate in `1/κ` and `unsigned_vanish` Reduction (Field #8) -/

section UnsignedVanishReduction

/-- Explicit exponential-in-`K` upper bound on the dyadic relative remainder for `K ≥ 10`. -/
theorem relativeBlockTail_mul_exp_le {K : ℕ} (hK : 10 ≤ K) :
    relativeBlockTail K * Real.exp (relativeBlockTail K) ≤ (3 : ℝ) ^ 11 * Real.exp (-(K : ℝ)) := by
  have htail_le_one : relativeBlockTail K ≤ 1 := by
    unfold relativeBlockTail
    have hpow : (2 : ℝ) ^ (2 * 10) ≤ (2 : ℝ) ^ (2 * K) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (3 : ℝ) ^ 10 / (2 : ℝ) ^ (2 * K) ≤ (3 : ℝ) ^ 10 / (2 : ℝ) ^ (2 * 10) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ 1 := by norm_num
  have hexp_le_three : Real.exp (relativeBlockTail K) ≤ 3 :=
    (Real.exp_le_exp.mpr htail_le_one).trans Real.exp_one_lt_three.le
  have hexpK : Real.exp (K : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
    have h1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
    calc
      Real.exp (K : ℝ) = (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ K := pow_le_pow_left₀ (Real.exp_pos _).le h1 K
      _ = (2 : ℝ) ^ (2 * K) := by rw [pow_mul]; norm_num
  have hinv : ((2 : ℝ) ^ (2 * K))⁻¹ ≤ Real.exp (-(K : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hexpK
  have htail_exp : relativeBlockTail K ≤ (3 : ℝ) ^ 10 * Real.exp (-(K : ℝ)) := by
    unfold relativeBlockTail
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  calc
    relativeBlockTail K * Real.exp (relativeBlockTail K)
      ≤ ((3 : ℝ) ^ 10 * Real.exp (-(K : ℝ))) * 3 :=
        mul_le_mul htail_exp hexp_le_three (Real.exp_pos _).le (by positivity)
    _ = (3 : ℝ) ^ 11 * Real.exp (-(K : ℝ)) := by ring

/-- Explicit truncation rank `K(c, κ) = ⌊(1 - 2c) / (4κ)⌋ - 2` leaving CRT room `(1 - 2c) n`. -/
def truncationRank (c κ : ℝ) : ℕ :=
  Nat.floor ((1 - 2 * c) / (4 * κ)) - 2

theorem truncationRank_ge_ten {c κ : ℝ} (hc : c < 1 / 2) (hκ0 : 0 < κ)
    (hκ : κ ≤ (1 - 2 * c) / 56) :
    10 ≤ truncationRank c κ := by
  have hr : 0 < 1 - 2 * c := by linarith only [hc]
  have h14 : ((14 : ℕ) : ℝ) ≤ (1 - 2 * c) / (4 * κ) := by
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hf : 14 ≤ Nat.floor ((1 - 2 * c) / (4 * κ)) :=
    (Nat.le_floor_iff (by positivity)).mpr h14
  unfold truncationRank
  omega

theorem truncationRank_degree_budget {c κ : ℝ} {n y d₁ d₂ : ℕ}
    (hc : c < 1 / 2) (hκ0 : 0 < κ) (hκ : κ ≤ (1 - 2 * c) / 56)
    (hd : (d₁ : ℝ) + (d₂ : ℝ) ≤ 2 * c * (n : ℝ)) (hy : (y : ℝ) ≤ κ * (n : ℝ)) :
    d₁ + d₂ + (4 * truncationRank c κ + 6) * y ≤ n := by
  have hr : 0 < 1 - 2 * c := by linarith only [hc]
  have h14 : ((14 : ℕ) : ℝ) ≤ (1 - 2 * c) / (4 * κ) := by
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hf_ge : 2 ≤ Nat.floor ((1 - 2 * c) / (4 * κ)) := by
    have h14' : 14 ≤ Nat.floor ((1 - 2 * c) / (4 * κ)) :=
      (Nat.le_floor_iff (by positivity)).mpr h14
    omega
  have hf_le : (Nat.floor ((1 - 2 * c) / (4 * κ)) : ℝ) ≤ (1 - 2 * c) / (4 * κ) :=
    Nat.floor_le (by positivity)
  have hK_le : (truncationRank c κ : ℝ) ≤ (1 - 2 * c) / (4 * κ) - 2 := by
    unfold truncationRank
    rw [Nat.cast_sub hf_ge]
    push_cast
    linarith
  have hcoef : (4 * (truncationRank c κ : ℝ) + 6) ≤ (1 - 2 * c) / κ := by
    have h4 : 4 * ((1 - 2 * c) / (4 * κ)) = (1 - 2 * c) / κ := by
      field_simp
    linarith
  have hy_term : (4 * (truncationRank c κ : ℝ) + 6) * (y : ℝ) ≤ (1 - 2 * c) * (n : ℝ) := by
    calc
      (4 * (truncationRank c κ : ℝ) + 6) * (y : ℝ)
        ≤ ((1 - 2 * c) / κ) * (κ * (n : ℝ)) :=
          mul_le_mul hcoef hy (Nat.cast_nonneg y) (div_nonneg (by linarith) hκ0.le)
      _ = (1 - 2 * c) * (n : ℝ) := by field_simp
  have htot : ((d₁ + d₂ + (4 * truncationRank c κ + 6) * y : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    linarith
  exact_mod_cast htot

theorem truncationRank_exp_bound {c κ : ℝ} (hc : c < 1 / 2) (hκ0 : 0 < κ)
    (hκ : κ ≤ (1 - 2 * c) / 56) :
    relativeBlockTail (truncationRank c κ) *
        Real.exp (relativeBlockTail (truncationRank c κ)) ≤
      (3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * c) / 8) / κ) := by
  have hK10 := truncationRank_ge_ten hc hκ0 hκ
  have hr : 0 < 1 - 2 * c := by linarith
  have h14 : ((14 : ℕ) : ℝ) ≤ (1 - 2 * c) / (4 * κ) := by
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hf_ge : 2 ≤ Nat.floor ((1 - 2 * c) / (4 * κ)) := by
    have h14' : 14 ≤ Nat.floor ((1 - 2 * c) / (4 * κ)) :=
      (Nat.le_floor_iff (by positivity)).mpr h14
    omega
  have hlt := Nat.sub_one_lt_floor ((1 - 2 * c) / (4 * κ))
  have hK_ge : ((1 - 2 * c) / 8) / κ ≤ (truncationRank c κ : ℝ) := by
    unfold truncationRank
    rw [Nat.cast_sub hf_ge]
    push_cast
    have h3 : (3 : ℝ) ≤ (1 - 2 * c) / (8 * κ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hsplit : (1 - 2 * c) / (4 * κ) = (1 - 2 * c) / (8 * κ) + (1 - 2 * c) / (8 * κ) := by
      field_simp; ring
    have heq : ((1 - 2 * c) / 8) / κ = (1 - 2 * c) / (8 * κ) := by
      rw [div_div]
    linarith
  calc
    relativeBlockTail (truncationRank c κ) *
        Real.exp (relativeBlockTail (truncationRank c κ))
      ≤ (3 : ℝ) ^ 11 * Real.exp (-(truncationRank c κ : ℝ)) :=
        relativeBlockTail_mul_exp_le hK10
    _ ≤ (3 : ℝ) ^ 11 * Real.exp (-(((1 - 2 * c) / 8) / κ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hK_ge)) (by positivity)
    _ = (3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * c) / 8) / κ) := by
        rw [neg_div]

/-- **Fixed Divisor-Degree Pair Exponential Comparison (`d₁ + d₂ ≤ 2 c n < n`)**:
For any `q ≥ 3`, any cutoff `c < 1/2`, any `0 < κ ≤ (1 - 2c) / 56`, any `y ≤ κ n`, and any
coprime monic divisors `(E, J)` of degrees `(d₁, d₂)` with `d₁ + d₂ ≤ 2 c n`, the empirical
rough count matches `anchoredRoughModel` up to explicit relative error
`3^11 * exp(-((1 - 2c)/8)/κ)` — uniformly in `n`, `slope`, `h`, `E`, and `J`. -/
theorem anchored_fixed_degree_exp_comparison {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {c κ : ℝ} (hc : c < 1 / 2) (hκ0 : 0 < κ)
    (hκ : κ ≤ (1 - 2 * c) / 56)
    (n y d₁ d₂ : ℕ) (hd : (d₁ : ℝ) + (d₂ : ℝ) ≤ 2 * c * (n : ℝ)) (hy : (y : ℝ) ≤ κ * (n : ℝ))
    (slope : Fˣ) (h E J : F[X])
    (hEm : E.Monic) (hJm : J.Monic) (hEJ : IsCoprime E J)
    (hEd : E.natDegree = d₁) (hJd : J.natDegree = d₂) :
    |anchoredAvoidCount n slope h E J (offMarkPrimes F E J y) -
      anchoredRoughModel n h E J (offMarkPrimes F E J y)| ≤
      anchoredRoughModel n h E J (offMarkPrimes F E J y) *
        ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * c) / 8) / κ)) := by
  have hW : E.natDegree + J.natDegree + (4 * truncationRank c κ + 6) * y ≤ n := by
    rw [hEd, hJd]
    exact truncationRank_degree_budget hc hκ0 hκ hd hy
  have hMain := anchored_dyadic_fundamental_lemma hq n y (truncationRank c κ) slope h E J
    hEm hJm hEJ (offMarkPrimes F E J y)
    (fun π hπ => mem_offMarkPrimes_iff.mp hπ) hW
  have hM0 : 0 ≤ anchoredRoughModel n h E J (offMarkPrimes F E J y) := by
    unfold anchoredRoughModel modelAvoid
    exact mul_nonneg (by positivity) (prod_nonneg fun π _ => localSurvival_nonneg π h)
  refine hMain.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (truncationRank_exp_bound hc hκ0 hκ) hM0

/-- Single-mark (`J = 1`, `deg E ≤ c n` with `c < 1`) specialization of the dyadic
Fundamental-Lemma comparison, using the full room `(1 - c) n`. -/
theorem anchored_single_mark_exp_comparison {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {c κ : ℝ} (hc : c < 1) (hκ0 : 0 < κ)
    (hκ : κ ≤ (1 - c) / 56)
    (n y : ℕ) (slope : Fˣ) (h E : F[X]) (hEm : E.Monic)
    (hEd : (E.natDegree : ℝ) ≤ c * (n : ℝ)) (hy : (y : ℝ) ≤ κ * (n : ℝ)) :
    |anchoredAvoidCount n slope h E 1 (offMarkPrimes F E 1 y) -
      anchoredRoughModel n h E 1 (offMarkPrimes F E 1 y)| ≤
      anchoredRoughModel n h E 1 (offMarkPrimes F E 1 y) *
        ((3 : ℝ) ^ 11 * Real.exp (-((1 - c) / 8) / κ)) := by
  have hc' : c / 2 < 1 / 2 := by linarith only [hc]
  have hκ' : κ ≤ (1 - 2 * (c / 2)) / 56 := by linarith
  have hd : (E.natDegree : ℝ) + ((1 : F[X]).natDegree : ℝ) ≤ 2 * (c / 2) * (n : ℝ) := by
    simp only [natDegree_one, Nat.cast_zero, add_zero]
    linarith
  have hres := anchored_fixed_degree_exp_comparison hq hc' hκ0 hκ' n y E.natDegree
    (1 : F[X]).natDegree hd hy slope h E 1 hEm monic_one isCoprime_one_right rfl rfl
  rwa [show 1 - 2 * (c / 2) = 1 - c by ring] at hres

/-- Weighted empirical-minus-model rough discrepancy summed over a finite family `W` of
coprime monic divisor pairs `(E, J)`. -/
def weightedDivisorDiscrepancy {F : Type*} [Field F] [Fintype F]
    (n y : ℕ) (slope : Fˣ) (h : F[X])
    (W : Finset (F[X] × F[X])) (α : F[X] × F[X] → ℝ) : ℝ :=
  ∑ p ∈ W, α p *
    (anchoredAvoidCount n slope h p.1 p.2 (offMarkPrimes F p.1 p.2 y) -
      anchoredRoughModel n h p.1 p.2 (offMarkPrimes F p.1 p.2 y))

/-- Total absolute model mass `∑_{(E,J) ∈ W} |α(E,J)| * anchoredRoughModel(E, J)` of `W`. -/
def weightedDivisorModelMass {F : Type*} [Field F] [Fintype F]
    (n y : ℕ) (h : F[X])
    (W : Finset (F[X] × F[X])) (α : F[X] × F[X] → ℝ) : ℝ :=
  ∑ p ∈ W, |α p| * anchoredRoughModel n h p.1 p.2 (offMarkPrimes F p.1 p.2 y)

/-- **Unconditional Exponential Bound for Any Unsigned-Cutoff Weighted Divisor Family**:
Whenever every `(E, J) ∈ W` is a coprime monic pair with `E.natDegree + J.natDegree ≤ 2 c n`
(`c < 1/2`), `0 < κ ≤ (1 - 2c)/56`, and `y ≤ κ n`, the total discrepancy is bounded by
`3^11 * exp(-((1 - 2c)/8)/κ)` times the absolute model mass. -/
theorem abs_weightedDivisorDiscrepancy_le_exp {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {c κ : ℝ} (hc : c < 1 / 2) (hκ0 : 0 < κ)
    (hκ : κ ≤ (1 - 2 * c) / 56)
    (n y : ℕ) (hy : (y : ℝ) ≤ κ * (n : ℝ))
    (slope : Fˣ) (h : F[X])
    (W : Finset (F[X] × F[X])) (α : F[X] × F[X] → ℝ)
    (hW : ∀ p ∈ W, p.1.Monic ∧ p.2.Monic ∧ IsCoprime p.1 p.2 ∧
      (p.1.natDegree : ℝ) + (p.2.natDegree : ℝ) ≤ 2 * c * (n : ℝ)) :
    |weightedDivisorDiscrepancy n y slope h W α| ≤
      weightedDivisorModelMass n y h W α *
        ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * c) / 8) / κ)) := by
  unfold weightedDivisorDiscrepancy weightedDivisorModelMass
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rcases hW p hp with ⟨hm1, hm2, hcop, hdeg⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (anchored_fixed_degree_exp_comparison hq hc hκ0 hκ n y p.1.natDegree p.2.natDegree
      hdeg hy slope h p.1 p.2 hm1 hm2 hcop rfl rfl)
    (abs_nonneg _)

/-- Explicit small-`κ` threshold making `B * 3^11 * exp(-(r / 8) / κ) ≤ ε`. -/
theorem exp_rate_eventually_le {B r ε : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      B * ((3 : ℝ) ^ 11 * Real.exp (-(r / 8) / κ)) ≤ ε := by
  by_cases hB0 : B = 0
  · refine ⟨1, zero_lt_one, fun _ _ _ => ?_⟩
    rw [hB0, zero_mul]
    exact hε.le
  · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    let M : ℝ := max 0 (Real.log (B * (3 : ℝ) ^ 11 / ε)) + 1
    have hMpos : 0 < M := by
      dsimp only [M]
      linarith [le_max_left (0 : ℝ) (Real.log (B * (3 : ℝ) ^ 11 / ε))]
    refine ⟨(r / 8) / M, div_pos (by linarith) hMpos, fun κ hκ0 hκle => ?_⟩
    have hlog : Real.log (B * (3 : ℝ) ^ 11 / ε) ≤ (r / 8) / κ := by
      have hM_le : M ≤ (r / 8) / κ := by
        rw [le_div_iff₀ hκ0]
        have := (le_div_iff₀ hMpos).mp hκle
        linarith
      dsimp only [M] at hM_le
      linarith [le_max_right (0 : ℝ) (Real.log (B * (3 : ℝ) ^ 11 / ε))]
    have hexp_ge : B * (3 : ℝ) ^ 11 / ε ≤ Real.exp ((r / 8) / κ) := by
      have harg_pos : 0 < B * (3 : ℝ) ^ 11 / ε := by positivity
      calc
        B * (3 : ℝ) ^ 11 / ε = Real.exp (Real.log (B * (3 : ℝ) ^ 11 / ε)) :=
          (Real.exp_log harg_pos).symm
        _ ≤ Real.exp ((r / 8) / κ) := Real.exp_le_exp.mpr hlog
    have hexp_inv : Real.exp (-(r / 8) / κ) ≤ ε / (B * (3 : ℝ) ^ 11) := by
      rw [neg_div, Real.exp_neg]
      have harg_pos : 0 < B * (3 : ℝ) ^ 11 / ε := by positivity
      calc
        (Real.exp ((r / 8) / κ))⁻¹ ≤ (B * (3 : ℝ) ^ 11 / ε)⁻¹ :=
          inv_anti₀ harg_pos hexp_ge
        _ = ε / (B * (3 : ℝ) ^ 11) := inv_div _ _
    calc
      B * ((3 : ℝ) ^ 11 * Real.exp (-(r / 8) / κ))
        = (B * (3 : ℝ) ^ 11) * Real.exp (-(r / 8) / κ) := by ring
      _ ≤ (B * (3 : ℝ) ^ 11) * (ε / (B * (3 : ℝ) ^ 11)) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Concrete unsigned-divisor expansion interface connecting any bilinear discrepancy `D` to
the unconditional dyadic Fundamental-Lemma engine (`weightedDivisorDiscrepancy`).
For each cutoff `c < 1/2` and test tag `g`, `D_κ(U⁰_c, g)` is controlled (up to an `o_κ(1)`
tail as `n → ∞`) by a normalized weighted divisor discrepancy of total degree `≤ 2 c n`
whose absolute model mass is uniformly bounded by `B * normFactor`. -/
def HasUnsignedDivisorExpansion {F : Type*} [Field F] [Fintype F]
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ) : Prop :=
  ∀ (c : ℚ), c < 1 / 2 → ∀ (g : Char3MarkTag),
    ∃ B ≥ 0, ∃ κ₁ > 0, ∀ κ, 0 < κ → κ ≤ κ₁ → ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        ∃ (W : Finset (F[X] × F[X])) (α : F[X] × F[X] → ℝ) (normFactor : ℝ),
          0 < normFactor ∧
          (∀ p ∈ W, p.1.Monic ∧ p.2.Monic ∧ IsCoprime p.1 p.2 ∧
            (p.1.natDegree : ℝ) + (p.2.natDegree : ℝ) ≤ 2 * (c : ℝ) * (n : ℝ)) ∧
          weightedDivisorModelMass n (Nat.floor (κ * (n : ℝ))) h W α ≤ B * normFactor ∧
          |D κ n slope h (.unsignedLow c) g| ≤
            normFactor⁻¹ * |weightedDivisorDiscrepancy n (Nat.floor (κ * (n : ℝ))) slope h W α| + δ

/-- **Complete Lemma 2.1(3) (`unsigned_vanish`, Field #8) Reduction Theorem**:
For any finite field with `q ≥ 3` and any discrepancy `D` satisfying
`HasUnsignedDivisorExpansion D`, `D_κ(U⁰_c, g)` vanishes uniformly as `κ → 0` for every
`c < 1/2` and every `g : Char3MarkTag` (at explicit exponential rate
`O(exp(-((1 - 2c)/8)/κ))` once `n` is large depending on `κ`). -/
theorem unsigned_vanish_of_divisor_expansion {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F)
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ)
    (hExp : HasUnsignedDivisorExpansion D) :
    ∀ (c : ℚ), c < 1 / 2 → ∀ (g : Char3MarkTag),
      VanishesUniformly (fun κ n slope h => D κ n slope h (.unsignedLow c) g) := by
  intro c hc g ε hε
  obtain ⟨B, hB, κ₁, hκ₁, H⟩ := hExp c hc g
  have hcR : (c : ℝ) < 1 / 2 := by
    have hq' : (c : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hc
    norm_num at hq'
    exact hq'
  have hr : 0 < 1 - 2 * (c : ℝ) := by linarith
  obtain ⟨κ₂, hκ₂, Hrate⟩ := exp_rate_eventually_le hB hr (show 0 < ε / 2 by linarith)
  let κ₀ : ℝ := min (min κ₁ ((1 - 2 * (c : ℝ)) / 56)) κ₂
  have hκ₀ : 0 < κ₀ := lt_min (lt_min hκ₁ (by positivity)) hκ₂
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  have hκ_le1 : κ ≤ κ₁ := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_le56 : κ ≤ (1 - 2 * (c : ℝ)) / 56 :=
    hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_le2 : κ ≤ κ₂ := hκle.trans (min_le_right _ _)
  filter_upwards [H κ hκpos hκ_le1 (ε / 2) (by linarith)] with n hn slope h hh
  obtain ⟨W, α, normFactor, hnf, hW, hmass, hDbound⟩ := hn slope h hh
  have hy : (Nat.floor (κ * (n : ℝ)) : ℝ) ≤ κ * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hκpos.le (Nat.cast_nonneg n))
  have hdisc := abs_weightedDivisorDiscrepancy_le_exp hq hcR hκpos hκ_le56 n
    (Nat.floor (κ * (n : ℝ))) hy slope h W α hW
  have hrate := Hrate κ hκpos hκ_le2
  have hmain :
      normFactor⁻¹ *
          |weightedDivisorDiscrepancy n (Nat.floor (κ * (n : ℝ))) slope h W α| ≤
        ε / 2 := by
    calc
      normFactor⁻¹ *
          |weightedDivisorDiscrepancy n (Nat.floor (κ * (n : ℝ))) slope h W α|
        ≤ normFactor⁻¹ *
            (weightedDivisorModelMass n (Nat.floor (κ * (n : ℝ))) h W α *
              ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * (c : ℝ)) / 8) / κ))) :=
          mul_le_mul_of_nonneg_left hdisc (inv_nonneg.mpr hnf.le)
      _ ≤ normFactor⁻¹ *
            ((B * normFactor) *
              ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * (c : ℝ)) / 8) / κ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmass (by positivity))
            (inv_nonneg.mpr hnf.le)
      _ = B * ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * (c : ℝ)) / 8) / κ)) := by
          field_simp [hnf.ne']
      _ ≤ ε / 2 := hrate
  linarith

/-- Combined reduced `Char3AnalyticInputs` bundle: Field #13 (`high_triangle_vanish`) is
eliminated unconditionally via Part 1, and Field #8 (`unsigned_vanish`) is reduced to
`HasUnsignedDivisorExpansion` via Part 2's unconditional dyadic Fundamental-Lemma engine. -/
structure Char3AnalyticInputsReduced (F : Type*) [Field F] [Fintype F] [CharP F 3] where
  D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ
  D_symm : ∀ κ n slope h f g, D κ n slope h f g = D κ n slope h g f
  D_band_split :
    ∀ κ n slope h (a b c : ℚ) (g : Char3MarkTag), a ≤ b → b ≤ c →
      D κ n slope h (.signedBand a c) g =
        D κ n slope h (.signedBand a b) g + D κ n slope h (.signedBand b c) g
  prime_pair_bridge :
    ∀ κ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ |D κ n slope h .primeIndicator .primeIndicator| + ε
  D_prime_split_left :
    ∀ κ n slope h g,
      D κ n slope h .primeIndicator g =
        D κ n slope h (.unsignedLow (9 / 20)) g +
        D κ n slope h (.signedBand 0 (10 / 27)) g +
        D κ n slope h (.signedBand (10 / 27) (11 / 20)) g
  D_ZL_split :
    ∀ κ n slope h f,
      D κ n slope h f (.signedBand 0 (10 / 27)) =
        D κ n slope h f (.signedBand 0 (17 / 50)) +
        D κ n slope h f (.signedBand (17 / 50) (10 / 27))
  D_subrange1a_decomp :
    ∀ κ n slope h,
      6 * D κ n slope h .primeIndicator (.signedBand 0 (17 / 50)) =
        D κ n slope h (.minDeleted d₁) (.signedBand 0 (17 / 50)) +
        3 * D κ n slope h (.unsignedLow 0) (.signedBand 0 (17 / 50)) +
        3 * D κ n slope h .zeroSign (.signedBand 0 (17 / 50)) +
        D κ n slope h (.unsignedLow (79 / 200)) (.signedBand 0 (17 / 50)) +
        D κ n slope h (.signedBand 0 (79 / 200)) (.signedBand 0 (17 / 50))
  D_subrange1b_decomp :
    ∀ κ n slope h,
      3 * D κ n slope h .primeIndicator (.signedBand (17 / 50) (10 / 27)) =
        D κ n slope h (.minDeleted d₂) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.unsignedLow (9 / 20)) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.signedBand (1 / 2) (11 / 20)) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.unsignedLow 0) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h .zeroSign (.signedBand (17 / 50) (10 / 27))
  unsigned_divisor_expansion : HasUnsignedDivisorExpansion D
  char3_single_row_vanish :
    ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand uLo uHi) (.signedBand vLo vHi))
  char3_zero_sign_vanish :
    ∀ (uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi → 0 ≤ u ∧ δ ≤ 2 - 5 * u ∧ δ ≤ 1 - u) →
      VanishesUniformly (fun κ n slope h => D κ n slope h .zeroSign (.signedBand uLo uHi))
  char3_min_prime_deletion :
    ∀ (d uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi →
        0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d) →
      VanishesUniformly (fun κ n slope h => D κ n slope h (.minDeleted d) (.signedBand uLo uHi))
  four_margin_reflection_vanish :
    ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi))

/-- Upgrade from `Char3AnalyticInputsReduced` to full `Char3AnalyticInputs`. -/
def Char3AnalyticInputsReduced.toChar3AnalyticInputs
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputsReduced F) : Char3AnalyticInputs F where
  D := H.D
  D_symm := H.D_symm
  prime_pair_bridge := H.prime_pair_bridge
  D_prime_split_left := H.D_prime_split_left
  D_ZL_split := H.D_ZL_split
  D_subrange1a_decomp := H.D_subrange1a_decomp
  D_subrange1b_decomp := H.D_subrange1b_decomp
  unsigned_vanish :=
    unsigned_vanish_of_divisor_expansion (char3_two_lt_card F) H.D H.unsigned_divisor_expansion
  char3_single_row_vanish := H.char3_single_row_vanish
  char3_zero_sign_vanish := H.char3_zero_sign_vanish
  char3_min_prime_deletion := H.char3_min_prime_deletion
  four_margin_reflection_vanish := H.four_margin_reflection_vanish
  high_triangle_vanish := fun _ _ _ _ _ _ =>
    high_triangle_vanish_of_box_additivity H.D H.D_symm H.D_band_split
      H.char3_single_row_vanish H.four_margin_reflection_vanish

/-- Global `E(3^a) = 0` closure from the reduced analytic bundle (without Field #13 and with
Field #8 reduced to the unconditional dyadic Fundamental-Lemma divisor expansion). -/
theorem char3_E_eq_zero_of_reduced (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputsReduced F) : OddTwin.E F = 0 :=
  char3_E_eq_zero F H.toChar3AnalyticInputs

end UnsignedVanishReduction

end

end OddTwin.Char3UnsignedAndGrid
