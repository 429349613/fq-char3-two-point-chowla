module

public import OddTwin.Certs.QuadraturePreBreachArithmetic
import Mathlib.Tactic

/-!
# Coverage of the manuscript's uncut alpha-zero grid

This proves that the pre-breach rectangles cover the pre-breach ordered
triangle almost everywhere. It does not apply that numerical integral to
the manuscript's discrepancy.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPreBreach

open UniversalPolynomialGrid (D xSlab yNodes branchCrosses)
open OddTwin.Certs.QuadratureGrid
open UniversalBridge MeasureTheory
open scoped ENNReal

/-- The ordered residual triangle before deleting the open breach. -/
def PreRegion (u v : ℝ) : Prop :=
  1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ 5*v+2*u ≤ 3

/-- The actual pre-breach set in the planar measure space. -/
def preSet : Set (ℝ × ℝ) := {p | PreRegion p.1 p.2}

theorem preSet_isClosed : IsClosed preSet := by
  have hu : IsClosed {p : ℝ × ℝ | 1 / 3 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have huv : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
  have hv₁ : IsClosed {p : ℝ × ℝ | p.2 ≤ 4 * p.1 - 1} :=
    isClosed_le continuous_snd (by fun_prop)
  have hv₂ : IsClosed {p : ℝ × ℝ | 5 * p.2 + 2 * p.1 ≤ 3} :=
    isClosed_le (by fun_prop) continuous_const
  exact hu.inter (huv.inter (hv₁.inter hv₂))

theorem preSet_measurableSet : MeasurableSet preSet := preSet_isClosed.measurableSet

/-- The horizontal projection is shared with the retained grid. Each
projection point has a retained diagonal point at the same u-value. -/
theorem pre_horizontal_cover {u v : ℝ} (h : PreRegion u v) :
    ∃ i k, ValidSlab i k ∧ ExactPiece i u ∧ (xSlab i k).1 < (xSlab i k).2 ∧
      (coordinate (xSlab i k).1 : ℝ) ≤ u ∧ u ≤ (coordinate (xSlab i k).2 : ℝ) := by
  have hu : 7*u ≤ 3 := by linarith [h.2.1,h.2.2.2]
  have hd : Retained u u :=
    ⟨h.1, le_rfl, by linarith [h.1], by linarith, by rintro ⟨_,hnd⟩; linarith⟩
  exact actual_horizontal_cover hd

private theorem ceilDiv_upper_real (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ) := by
  have h := Int.ediv_mul_le (-n) (ne_of_gt hd)
  have hr : n ≤ (ceilDiv n d) * d := by
    unfold ceilDiv
    rw [neg_mul]
    omega
  exact (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).2 (by exact_mod_cast hr)

/-- The uncut upper endpoint majorizes either original real ceiling branch. -/
theorem pre_top_covers {x X : ℤ} {u v : ℝ} (h : PreRegion u v)
    (hx : (coordinate x : ℝ) ≤ u) (hX : u ≤ (coordinate X : ℝ)) :
    (coordinate x : ℝ) ≤ v ∧ v ≤ (coordinate (preTop x X) : ℝ) := by
  refine ⟨hx.trans h.2.1, ?_⟩
  have hleft : (coordinate (4*X-D) : ℝ) = 4 * (coordinate X : ℝ) - 1 := by
    repeat' rw [coordinate_real_eq_int_div_D]
    norm_num [D]
    ring
  have hright : (3 - 2 * (coordinate x : ℝ)) / 5 ≤
      (coordinate (ceilDiv (3*D-2*x) 5) : ℝ) := by
    rw [coordinate_real_eq_int_div_D, coordinate_real_eq_int_div_D]
    have hr := ceilDiv_upper_real (3*D-2*x) 5 (by decide)
    push_cast at hr
    norm_num [D] at hr ⊢
    linarith
  have hl : v ≤ (coordinate (4*X-D) : ℝ) := by rw [hleft]; linarith [h.2.2.1]
  have hr : v ≤ (coordinate (ceilDiv (3*D-2*x) 5) : ℝ) :=
    (show v ≤ (3 - 2 * (coordinate x : ℝ)) / 5 by linarith [h.2.2.2]).trans hright
  unfold preTop
  rcases le_total (4*X-D) (ceilDiv (3*D-2*x) 5) with he | he
  · rwa [min_eq_left he]
  · rwa [min_eq_right he]

private theorem positive_vertical_pair {ys : List ℤ} {x top : ℤ} {v : ℝ}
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
          obtain ⟨y,Y,hm,hy,hl,hU⟩ := ih rfl hlast'
            (by simpa only [hba] using hwidth) (by simpa only [hba] using hx)
          exact ⟨y,Y,List.mem_cons_of_mem (a,b) hm,hy,hl,hU⟩
      · have hbv := lt_of_not_ge hv
        have hbt : b < top :=
          coordinate_strictMono.lt_iff_lt.mp (Rat.cast_lt.mp (hbv.trans_le hTop))
        obtain ⟨y,Y,hm,hy,hl,hU⟩ := ih rfl hlast' hbt hbv.le
        exact ⟨y,Y,List.mem_cons_of_mem (a,b) hm,hy,hl,hU⟩

/-- Uncut rectangles cover all pre-breach points off the diagonal. -/
theorem pre_grid_cover {u v : ℝ} (h : PreRegion u v) (huv : u < v) :
    ∃ i k y Y, ValidSlab i k ∧ ExactPiece i u ∧ (y,Y) ∈ preSlabCells i k ∧
      (coordinate (xSlab i k).1 : ℝ) ≤ u ∧ u ≤ (coordinate (xSlab i k).2 : ℝ) ∧
      (coordinate y : ℝ) ≤ v ∧ v ≤ (coordinate Y : ℝ) := by
  obtain ⟨i,k,hvalid,hp,hX,h₁,h₂⟩ := pre_horizontal_cover h
  generalize he : xSlab i k = xX at hX h₁ h₂
  obtain ⟨x,X⟩ := xX
  dsimp only at hX h₁ h₂
  obtain ⟨h₃,h₄⟩ := pre_top_covers h h₁ h₂
  have hwidth : x < preTop x X := coordinate_strictMono.lt_iff_lt.mp
    (Rat.cast_lt.mp ((h₁.trans_lt huv).trans_le h₄))
  obtain ⟨hf,hl⟩ := yNodes_endpoints x (preTop x X)
  obtain ⟨y,Y,hm,hw,h₅,h₆⟩ := positive_vertical_pair hf hl hwidth h₃ h₄
  have hc : (y,Y) ∈ preSlabCells i k := by
    unfold preSlabCells
    rw [he]
    dsimp only
    rw [ite_eq_right (by omega : ¬(preTop x X ≤ x ∨ X ≤ x))]
    exact List.mem_filter.mpr ⟨hm, decide_eq_true hw⟩
  exact ⟨i,k,y,Y,hvalid,hp,hc,by simpa only [he] using h₁,by simpa only [he] using h₂,h₅,h₆⟩

theorem pre_branch_choice {u v : ℝ} (h : PreRegion u v) {y Y : ℤ}
    (hy : (coordinate y : ℝ) < v) (hY : v < (coordinate Y : ℝ)) (hv : v ≠ 3/8) :
    ∃ j, ExactPiece j v ∧ branchCrosses j y Y = true := by
  rcases lt_or_gt_of_ne hv with hl | hh
  · have hd : 1/3 ≤ v := h.1.trans h.2.1
    have hr : Retained v v :=
      ⟨hd, le_rfl, by linarith, by linarith, by rintro ⟨_,hnd⟩; linarith⟩
    exact actual_branch_choice hr hy hY hv
  · exact ⟨12, Or.inr ⟨rfl, hh.le⟩, actual_high_branch hy hY hh⟩

/-- The actual finite index set for the pre-breach rectangles. -/
def preRectangleIndices : Finset ActualRectangleIndex :=
  actualSlabIndices.biUnion fun s =>
    ({s} : Finset (ℕ × ℕ)).product (preSlabCells s.1 s.2).toFinset

theorem mem_preRectangleIndices {s : ℕ × ℕ} {y Y : ℤ} :
    (s,(y,Y)) ∈ preRectangleIndices ↔ s ∈ actualSlabIndices ∧ (y,Y) ∈ preSlabCells s.1 s.2 := by
  simp [preRectangleIndices]

attribute [local irreducible] actualSlabIndices preRectangleIndices

/-- Almost every point in the pre-breach triangle has a matching rectangle and vertical branch. -/
theorem preRectangle_cover_ae :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ preSet →
      ∃ r ∈ preRectangleIndices, ∃ j, ActualRectangleMatches r j p := by
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa only [not_not] using diagonal_null
  filter_upwards [hdiag, ae_away_from_grid] with p hne haway
  intro hp
  obtain ⟨i,k,y,Y,hvalid,hi,hc,hx,hX,hy,hY⟩ :=
    pre_grid_cover hp (lt_of_le_of_ne hp.2.1 hne)
  have hyl := lt_of_le_of_ne hy (Ne.symm (haway y).2)
  have hyu := lt_of_le_of_ne hY (haway Y).2
  have hswitch : p.2 ≠ 3/8 := by
    have he : (coordinate switchIndex : ℝ) = 3/8 := by norm_num [coordinate, scale, switchIndex]
    simpa only [he] using (haway switchIndex).2
  obtain ⟨j,hj,hb⟩ := pre_branch_choice hp hyl hyu hswitch
  refine ⟨((i,k),(y,Y)), ?_, j, ?_⟩
  · exact (mem_preRectangleIndices (s := (i,k)) (y := y) (Y := Y)).2
      ⟨(mem_actualSlabIndices (i := i) (k := k)).2 hvalid,hc⟩
  · exact ⟨hi, hj, hb, ⟨lt_of_le_of_ne hx (Ne.symm (haway (xSlab i k).1).1),
      lt_of_le_of_ne hX (haway (xSlab i k).2).1⟩, hyl, hyu⟩

end OddTwin.Certs.Quadrature.UniversalPreBreach
