module

public import OddTwin.Certs.QuadratureUniversalBridge
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalBridge

open OddTwin.Certs.QuadratureGrid
open UniversalPolynomialGrid
open MeasureTheory

private theorem graph_null (f : ℝ → ℝ) (hf : Continuous f) :
    (volume : Measure (ℝ × ℝ)) {p | p.2 = f p.1} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1} :=
    (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) {p | p.2 = f p.1} = 0
  rw [Measure.prod_apply hm]
  have he (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = f p.1} = {f x} := by
    ext y
    rfl
  simp [he]

/-- The ignored diagonal has zero planar measure. -/
theorem diagonal_null :
    (volume : Measure (ℝ × ℝ)) {p | p.1 = p.2} = 0 := by
  simpa only [id_eq, eq_comm] using graph_null id continuous_id

private theorem grid_level_null (i : ℤ) :
    (volume : Measure (ℝ × ℝ)) {p | p.1 = (coordinate i : ℝ)} = 0 := by
  have he : {p : ℝ × ℝ | p.1 = (coordinate i : ℝ)} =
      {(coordinate i : ℝ)} ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp
  rw [he]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ))
    ({(coordinate i : ℝ)} ×ˢ (Set.univ : Set ℝ)) = 0
  rw [Measure.prod_prod]
  simp

/-- Almost no points lie on any rational coordinate line of the source
integer grid, so weak cell membership can be made strict for integration. -/
theorem ae_away_from_grid :
    ∀ᵐ p : ℝ × ℝ ∂volume, ∀ i : ℤ,
      p.1 ≠ (coordinate i : ℝ) ∧ p.2 ≠ (coordinate i : ℝ) := by
  rw [ae_all_iff]
  intro i
  have hx : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ (coordinate i : ℝ) := by
    rw [ae_iff]
    simpa only [not_not] using grid_level_null i
  have hy : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ (coordinate i : ℝ) := by
    rw [ae_iff]
    simpa only [not_not] using graph_null (fun _ => (coordinate i : ℝ)) continuous_const
  filter_upwards [hx, hy] with p hp hq
  exact ⟨hp, hq⟩

/-- Almost every point of the exact retained region lies strictly inside one
actual modeled rectangle, with its exact horizontal and vertical profile
pieces selected and its vertical piece accepted by the model's branch filter. -/
theorem actual_grid_cover_ae :
    ∀ᵐ p : ℝ × ℝ ∂volume, Retained p.1 p.2 →
      ∃ i k j y Y, ValidSlab i k ∧ ExactPiece i p.1 ∧ ExactPiece j p.2 ∧
        (y,Y) ∈ slabCells i k ∧ branchCrosses j y Y = true ∧
        (coordinate (xSlab i k).1 : ℝ) < p.1 ∧ p.1 < (coordinate (xSlab i k).2 : ℝ) ∧
        (coordinate y : ℝ) < p.2 ∧ p.2 < (coordinate Y : ℝ) := by
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa only [not_not] using diagonal_null
  filter_upwards [hdiag, ae_away_from_grid] with p hne haway
  intro hp
  obtain ⟨i, k, y, Y, hvalid, hpiece, hcell, hx, hX, hy, hY⟩ :=
    actual_grid_cover hp (lt_of_le_of_ne hp.2.1 hne)
  have hy' := lt_of_le_of_ne hy (Ne.symm (haway y).2)
  have hY' := lt_of_le_of_ne hY (haway Y).2
  have hswitch : p.2 ≠ 3 / 8 := by
    have he : (coordinate switchIndex : ℝ) = 3 / 8 := by
      norm_num [coordinate, scale, switchIndex]
    simpa only [he] using (haway switchIndex).2
  obtain ⟨j, hj, hbranch⟩ := actual_branch_choice hp hy' hY' hswitch
  exact ⟨i, k, j, y, Y, hvalid, hpiece, hj, hcell, hbranch,
    lt_of_le_of_ne hx (Ne.symm (haway (xSlab i k).1).1),
    lt_of_le_of_ne hX (haway (xSlab i k).2).1, hy', hY'⟩

end OddTwin.Certs.Quadrature.UniversalBridge
