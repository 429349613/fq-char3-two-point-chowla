module

public import OddTwin.Certs.QuadratureIntegral
public import OddTwin.Certs.QuadratureUniversalBridgeAE
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FunProp

/-!
# Finite enumeration of the actual universal rectangles

A rectangle is indexed by the modeled horizontal piece and slab and the
two vertical integer endpoints. Almost every point of the exact retained
region has an index in the finite enumeration, with its correct exact
horizontal and vertical affine pieces selected. An overlapping rectangle
from another horizontal piece need not supply a bound at that point.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalBridge

open OddTwin.Certs.QuadratureGrid UniversalPolynomialGrid MeasureTheory
open scoped BigOperators ENNReal

/-- The exact modeled horizontal indices, with their two actual ranges. -/
def actualSlabIndices : Finset (ℕ × ℕ) :=
  (Finset.range 12).product (Finset.range 64) ∪
    ({12} : Finset ℕ).product (Finset.range 768)

theorem mem_actualSlabIndices {i k : ℕ} :
    (i, k) ∈ actualSlabIndices ↔ ValidSlab i k := by
  simp [actualSlabIndices, ValidSlab, and_comm, eq_comm]

/-- An index is the pair of a horizontal index pair and vertical endpoints. -/
abbrev ActualRectangleIndex := (ℕ × ℕ) × (ℤ × ℤ)

/-- All actual positive vertical cells of all valid horizontal slabs. -/
def actualRectangleIndices : Finset ActualRectangleIndex :=
  actualSlabIndices.biUnion fun s =>
    ({s} : Finset (ℕ × ℕ)).product (slabCells s.1 s.2).toFinset

/-- An index is enumerated exactly when its slab is valid and its vertical
endpoints occur together in that slab's actual cell list. -/
theorem mem_actualRectangleIndices {i k : ℕ} {y Y : ℤ} :
    ((i, k), (y, Y)) ∈ actualRectangleIndices ↔
      ValidSlab i k ∧ (y, Y) ∈ slabCells i k := by
  simp [actualRectangleIndices, mem_actualSlabIndices]

-- Prevent elaboration from computing the concrete list of slab indices.
attribute [local irreducible] actualSlabIndices actualRectangleIndices

/-- The exact alpha-zero retained domain in the planar measure space. -/
def retainedSet : Set (ℝ × ℝ) := {p | Retained p.1 p.2}

/-- The retained set is closed: breach removes an intersection of two
open half-planes from a closed intersection of half-planes. -/
theorem isClosed_retainedSet : IsClosed retainedSet := by
  have hU : IsClosed {p : ℝ × ℝ | 1 / 3 ≤ p.1} :=
    isClosed_le continuous_const continuous_fst
  have hL : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd
  have hV : IsClosed {p : ℝ × ℝ | p.2 ≤ 4 * p.1 - 1} :=
    isClosed_le continuous_snd (by fun_prop)
  have hW : IsClosed {p : ℝ × ℝ | 5 * p.2 + 2 * p.1 ≤ 3} :=
    isClosed_le (by fun_prop) continuous_const
  have hB₁ : IsOpen {p : ℝ × ℝ | 9 < 14 * p.1 + 8 * p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hB₂ : IsOpen {p : ℝ × ℝ | 3 < p.1 + 6 * p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  exact hU.inter (hL.inter (hV.inter (hW.inter (hB₁.inter hB₂).isClosed_compl)))

theorem measurableSet_retainedSet : MeasurableSet retainedSet :=
  isClosed_retainedSet.measurableSet

/-- The left endpoint of a modeled rectangle. -/
def actualXLo (r : ActualRectangleIndex) : ℝ := coordinate (xSlab r.1.1 r.1.2).1
/-- The right endpoint of a modeled rectangle. -/
def actualXHi (r : ActualRectangleIndex) : ℝ := coordinate (xSlab r.1.1 r.1.2).2
/-- The lower endpoint of a modeled rectangle. -/
def actualYLo (r : ActualRectangleIndex) : ℝ := coordinate r.2.1
/-- The upper endpoint of a modeled rectangle. -/
def actualYHi (r : ActualRectangleIndex) : ℝ := coordinate r.2.2

/-- The actual closed rectangle, including its measure-zero boundary. -/
def actualRectangle (r : ActualRectangleIndex) : Set (ℝ × ℝ) :=
  closedRectangle (actualXLo r) (actualXHi r) (actualYLo r) (actualYHi r)

/-- The matching witness selects one vertical affine branch and verifies
that the point belongs to both exact pieces and both open grid intervals. -/
def ActualRectangleMatches (r : ActualRectangleIndex) (j : ℕ) (p : ℝ × ℝ) : Prop :=
  ExactPiece r.1.1 p.1 ∧ ExactPiece j p.2 ∧ branchCrosses j r.2.1 r.2.2 = true ∧
    p.1 ∈ Set.Ioo (actualXLo r) (actualXHi r) ∧
    p.2 ∈ Set.Ioo (actualYLo r) (actualYHi r)

theorem ActualRectangleMatches.mem {r : ActualRectangleIndex} {j : ℕ} {p : ℝ × ℝ}
    (h : ActualRectangleMatches r j p) : p ∈ actualRectangle r := by
  obtain ⟨_, _, _, ⟨hx, hX⟩, hy, hY⟩ := h
  exact ⟨⟨hx.le, hX.le⟩, hy.le, hY.le⟩

/-- A.e. retained points have a finite index, with a correct selected
horizontal piece and at least one accepted vertical affine branch. -/
theorem actualRectangle_cover_ae :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ retainedSet →
      ∃ r ∈ actualRectangleIndices, ∃ j, ActualRectangleMatches r j p := by
  filter_upwards [actual_grid_cover_ae] with p h
  intro hp
  obtain ⟨i, k, j, y, Y, hslab, hi, hj, hcell, hbranch, hx, hX, hy, hY⟩ := h hp
  refine ⟨((i, k), (y, Y)), ?_, j, ?_⟩
  · exact (mem_actualRectangleIndices (i := i) (k := k) (y := y) (Y := Y)).mpr
      ⟨hslab, hcell⟩
  · exact ⟨hi, hj, hbranch, ⟨hx, hX⟩, hy, hY⟩

/-- The finite rectangle majorant, with a bound required only when the
chosen rectangle and branch match the two exact pieces of the point. -/
theorem lintegral_le_actual_rectangle_sum
    (upper : ActualRectangleIndex → ℝ≥0∞) (f : ℝ × ℝ → ℝ≥0∞)
    (hBound : ∀ p ∈ retainedSet, ∀ r ∈ actualRectangleIndices, ∀ j,
      ActualRectangleMatches r j p → f p ≤ upper r) :
    (∫⁻ p in retainedSet, f p ∂volume) ≤
      ∑ r ∈ actualRectangleIndices,
        (ENNReal.ofReal (actualXHi r - actualXLo r) *
          ENNReal.ofReal (actualYHi r - actualYLo r)) * upper r := by
  refine lintegral_le_finite_rectangular_witness_sum actualRectangleIndices retainedSet
    measurableSet_retainedSet actualXLo actualXHi actualYLo actualYHi upper f ?_
  filter_upwards [actualRectangle_cover_ae] with p h
  intro hp
  obtain ⟨r, hr, j, hj⟩ := h hp
  refine ⟨r, hr, ?_, hBound p hp r hr j hj⟩
  exact ActualRectangleMatches.mem hj

end OddTwin.Certs.Quadrature.UniversalBridge
