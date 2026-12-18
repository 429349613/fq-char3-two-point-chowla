module

public import OddTwin.Certs.QuadratureAssociationSum
public import OddTwin.Certs.QuadratureUniversalPositive
public import OddTwin.Certs.QuadratureLogModel
import Mathlib.Tactic

/-! Exact finite sum for the logarithmic grid, independently of the
measure-theoretic reduction and the arithmetic packed proof. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalBridge

open UniversalPolynomialGrid (D Q xSlab slabCells)
open scoped BigOperators

attribute [local irreducible] actualSlabIndices actualRectangleIndices

def logarithmicCellCost (r : ActualRectangleIndex) : ℚ :=
  let t := xSlab r.1.1 r.1.2
  let q := UniversalLogGrid.cellFraction r.1.1 t.1 t.2 r.2.1 r.2.2
  (q.1 : ℚ) / (q.2 : ℚ)

def logarithmicSlabCost (s : ℕ × ℕ) : ℚ :=
  ((UniversalLogGrid.slabTranscript s.1 s.2).map fun (_, _, n, d) => (n : ℚ) / (d : ℚ)).sum

def RatioUnitsNonneg : Prop :=
  ∀ (n d : ℤ), 0 < d → d ≤ n → 0 ≤ UniversalLogGrid.ratioUnits n d

theorem logarithmicCellCost_nonneg (hRatio : RatioUnitsNonneg)
    {r : ActualRectangleIndex} (hr : r ∈ actualRectangleIndices) :
    0 ≤ logarithmicCellCost r := by
  obtain ⟨hx, hy, hd, hdd, hX, hY⟩ := actualRectangle_integer_positivity hr
  let x := (xSlab r.1.1 r.1.2).1
  let X := (xSlab r.1.1 r.1.2).2
  let y := r.2.1
  let Y := r.2.2
  let d := D - 2 * X
  let dd := D - 3 * X + y
  change 0 < x at hx
  change 0 < y at hy
  change 0 < d at hd
  change 0 < dd at hdd
  change 0 < X - x at hX
  change 0 < Y - y at hY
  have hM : 0 ≤ UniversalLogGrid.maxCorners r.1.1 x X y Y := by
    unfold UniversalLogGrid.maxCorners
    exact Int.natCast_nonneg _
  have hQ : 0 < Q := by decide
  have hL : 0 < UniversalLogGrid.L := by decide
  have h1 : 0 ≤ (if 2*d < Y then UniversalLogGrid.ratioUnits (Y-d) d else 0) := by
    split
    · next h => exact hRatio _ _ hd (by omega)
    · rfl
  have h2 : 0 ≤ (if 2*dd < X then UniversalLogGrid.ratioUnits (X-dd) dd else 0) := by
    split
    · next h => exact hRatio _ _ hdd (by omega)
    · rfl
  change 0 ≤ ((polynomialNum (10^22) (X-x) (Y-y) (UniversalLogGrid.maxCorners r.1.1 x X y Y)
    (UniversalLogGrid.L + (if 2*d < Y then UniversalLogGrid.ratioUnits (Y-d) d else 0) +
      (if 2*dd < X then UniversalLogGrid.ratioUnits (X-dd) dd else 0)) : ℤ) : ℚ) /
      (logarithmicDen Q x y d UniversalLogGrid.L : ℤ)
  unfold polynomialNum logarithmicDen
  apply div_nonneg <;> apply Int.cast_nonneg <;> positivity

theorem logarithmicSlabCost_eq (s : ℕ × ℕ) :
    logarithmicSlabCost s = ((slabCells s.1 s.2).map fun t => logarithmicCellCost (s, t)).sum := by
  unfold logarithmicSlabCost UniversalLogGrid.slabTranscript
  simp only [List.map_map]
  rfl

theorem logarithmicSlabCost_nonneg (hRatio : RatioUnitsNonneg) {s : ℕ × ℕ}
    (hs : s ∈ actualSlabIndices) : 0 ≤ logarithmicSlabCost s := by
  rw [logarithmicSlabCost_eq]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,k⟩ := s
  obtain ⟨y,Y⟩ := t
  exact logarithmicCellCost_nonneg hRatio
    (mem_actualRectangleIndices.mpr ⟨mem_actualSlabIndices.mp hs, ht⟩)

theorem logarithmic_cell_sum_le_slab_sum (hRatio : RatioUnitsNonneg) :
    (∑ r ∈ actualRectangleIndices, logarithmicCellCost r) ≤
      ∑ s ∈ actualSlabIndices, logarithmicSlabCost s := by
  have hDisjoint : Set.PairwiseDisjoint (↑actualSlabIndices : Set (ℕ × ℕ))
      (fun s => ({s} : Finset (ℕ × ℕ)).product (slabCells s.1 s.2).toFinset) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro c ha hb
    have hca : c.1 = a := by simpa using (Finset.mem_product.mp ha).1
    have hcb : c.1 = b := by simpa using (Finset.mem_product.mp hb).1
    exact hab (hca.symm.trans hcb)
  unfold actualRectangleIndices
  rw [Finset.sum_biUnion hDisjoint]
  apply Finset.sum_le_sum
  intro s hs
  rw [Finset.product_eq_sprod, Finset.sum_product (s := ({s} : Finset (ℕ × ℕ)))
    (t := (slabCells s.1 s.2).toFinset), Finset.sum_singleton, logarithmicSlabCost_eq]
  apply finset_sum_le_list_sum_rat
  intro t ht
  obtain ⟨i,k⟩ := s
  obtain ⟨y,Y⟩ := t
  exact logarithmicCellCost_nonneg hRatio
    (mem_actualRectangleIndices.mpr ⟨mem_actualSlabIndices.mp hs, ht⟩)

end OddTwin.Certs.Quadrature.UniversalBridge
