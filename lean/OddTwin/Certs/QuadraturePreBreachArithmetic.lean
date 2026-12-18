module

public import OddTwin.Certs.QuadraturePreBreachModel
public import OddTwin.Certs.QuadratureLogarithmicIntegral
import Mathlib.Tactic

/-!
# Sound integer ceiling aggregation for the pre-breach model

This checks the finite cost of the original uncut geometry, not any
discrepancy estimate. The retained integral proof is used only for its
existing logarithm and coordinate lemmas.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPreBreach

open UniversalPolynomialGrid (D Q xSlab yNodes)
open UniversalBridge
open scoped BigOperators

/-- The endpoints of an accepted pre-breach cell are ordered and its widths are positive. -/
theorem preSlabCells_integer_bounds {i k : ℕ} {y Y : ℤ}
    (h : (y,Y) ∈ preSlabCells i k) :
    let x := (xSlab i k).1
    let X := (xSlab i k).2
    x < X ∧ x ≤ y ∧ y < Y ∧ Y ≤ preTop x X := by
  unfold preSlabCells at h
  generalize he : xSlab i k = xX at h ⊢
  obtain ⟨x,X⟩ := xX
  dsimp only at h ⊢
  by_cases hb : preTop x X ≤ x ∨ X ≤ x
  · simp [hb] at h
  · rw [ite_eq_right hb] at h
    have hx : x ≤ preTop x X := by omega
    obtain ⟨hz, hw⟩ := List.mem_filter.mp h
    obtain ⟨hy,hY⟩ := List.of_mem_zip hz
    exact ⟨by omega, (yNodes_mem_bounds hx hy).1, of_decide_eq_true hw,
      (yNodes_mem_bounds hx (List.mem_of_mem_tail hY)).2⟩

/-- The denominator parameters stay positive even with the breach clip disabled. -/
theorem preSlabCells_positive {i k : ℕ} {y Y : ℤ} (hs : ValidSlab i k)
    (h : (y,Y) ∈ preSlabCells i k) :
    let x := (xSlab i k).1
    let X := (xSlab i k).2
    0 < x ∧ 0 < y ∧ 0 < D - 2*X ∧ 0 < D - 3*X + y ∧ 0 < X-x ∧ 0 < Y-y := by
  obtain ⟨hlo,hhi⟩ := validSlab_coordinate_range hs
  obtain ⟨hwidth,hy,hheight,_⟩ := preSlabCells_integer_bounds h
  rw [coordinate_eq_int_div_D] at hlo hhi
  have hx' : 333333332 < (xSlab i k).1 := by
    norm_num [D, QuadratureGrid.step, QuadratureGrid.scale] at hlo
    exact_mod_cast (by linarith : (333333332 : ℚ) < (xSlab i k).1)
  have hX' : (xSlab i k).2 < 428571430 := by
    norm_num [D, QuadratureGrid.step, QuadratureGrid.scale] at hhi
    exact_mod_cast (by linarith : ((xSlab i k).2 : ℚ) < 428571430)
  dsimp only [D]
  omega

theorem pre_fraction_den_pos {i k : ℕ} {y Y : ℤ} (hs : ValidSlab i k)
    (h : (y,Y) ∈ preSlabCells i k) :
    0 < (UniversalLogGrid.cellFraction i (xSlab i k).1 (xSlab i k).2 y Y).2 := by
  obtain ⟨hx,hy,hd,_,_,_⟩ := preSlabCells_positive hs h
  unfold UniversalLogGrid.cellFraction logarithmicDen
  dsimp only
  have hQ : 0 < Q := by decide
  have hL : 0 < UniversalLogGrid.L := by decide
  positivity

private theorem ceilDiv_upper_rat (n d : ℤ) (hd : 0 < d) :
    (n : ℚ) / (d : ℚ) ≤ (ceilDiv n d : ℚ) := by
  apply ceilingCheck_sound
  unfold ceilingCheck ceilDiv
  apply decide_eq_true
  refine ⟨hd, ?_⟩
  have h := Int.ediv_mul_le (-n) (ne_of_gt hd)
  rw [neg_mul]
  omega

private theorem foldl_add_map {A : Type} (f : A → ℤ) (xs : List A) (z : ℤ) :
    xs.foldl (fun u x => u + f x) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ac_rfl

theorem preSlabRounded_eq_sum (i k : ℕ) :
    preSlabRounded i k = ((preSlabTranscript i k).map fun (_,_,n,d) => ceilDiv n d).sum := by
  unfold preSlabRounded
  rw [foldl_add_map, zero_add]

private theorem rounded_list_upper (ts : List (ℤ × ℤ × ℤ × ℤ))
    (h : ∀ t ∈ ts, 0 < t.2.2.2) :
    (ts.map (fun (_,_,n,d) => (n : ℚ)/(d : ℚ))).sum ≤
      (((ts.map (fun (_,_,n,d) => ceilDiv n d)).sum : ℤ) : ℚ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨y,Y,n,d⟩ := t
    have hd : 0 < d := h _ List.mem_cons_self
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    exact add_le_add (ceilDiv_upper_rat n d hd) ht

/-- The exact pre-breach slab prices are bounded by summing their integer ceilings. -/
theorem preSlabCost_le_rounded {s : ℕ × ℕ} (hs : s ∈ actualSlabIndices) :
    preSlabCost s ≤ (preSlabRounded s.1 s.2 : ℚ) := by
  rw [preSlabCost, preSlabRounded_eq_sum]
  apply rounded_list_upper
  intro t ht
  unfold preSlabTranscript at ht
  obtain ⟨⟨y,Y⟩, hy, rfl⟩ := List.mem_map.mp ht
  exact pre_fraction_den_pos (mem_actualSlabIndices.mp hs) hy

theorem pre_fraction_num_nonneg {i k : ℕ} {y Y : ℤ} (hs : ValidSlab i k)
    (h : (y,Y) ∈ preSlabCells i k) :
    0 ≤ (UniversalLogGrid.cellFraction i (xSlab i k).1 (xSlab i k).2 y Y).1 := by
  obtain ⟨_,_,hd,hdd,hx,hy⟩ := preSlabCells_positive hs h
  let x := (xSlab i k).1
  let X := (xSlab i k).2
  let d := D-2*X
  let dd := D-3*X+y
  have hM : 0 ≤ UniversalLogGrid.maxCorners i x X y Y := by
    unfold UniversalLogGrid.maxCorners
    exact Int.natCast_nonneg _
  have hL : 0 < UniversalLogGrid.L := by decide
  have h₁ : 0 ≤ (if 2*d < Y then UniversalLogGrid.ratioUnits (Y-d) d else 0) := by
    split
    · next hh => exact actual_ratio_units_nonneg _ _ hd (by omega)
    · rfl
  have h₂ : 0 ≤ (if 2*dd < X then UniversalLogGrid.ratioUnits (X-dd) dd else 0) := by
    split
    · next hh => exact actual_ratio_units_nonneg _ _ hdd (by omega)
    · rfl
  change 0 ≤ polynomialNum (10^22) (X-x) (Y-y)
    (UniversalLogGrid.maxCorners i x X y Y)
    (UniversalLogGrid.L +
      (if 2*d < Y then UniversalLogGrid.ratioUnits (Y-d) d else 0) +
      (if 2*dd < X then UniversalLogGrid.ratioUnits (X-dd) dd else 0))
  unfold polynomialNum
  positivity

theorem preSlabCost_nonneg {s : ℕ × ℕ} (hs : s ∈ actualSlabIndices) :
    0 ≤ preSlabCost s := by
  unfold preSlabCost preSlabTranscript
  rw [List.map_map]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨⟨y,Y⟩, hy, rfl⟩ := List.mem_map.mp ha
  exact div_nonneg (by exact_mod_cast pre_fraction_num_nonneg (mem_actualSlabIndices.mp hs) hy)
    (by exact_mod_cast (pre_fraction_den_pos (mem_actualSlabIndices.mp hs) hy).le)

/-- Consecutive blocks of rounded high-slab prices add exactly. -/
theorem roundedHighBlock_append (start count tail : ℕ) :
    roundedHighBlock start (count + tail) =
      roundedHighBlock start count + roundedHighBlock (start + count) tail := by
  have he (s n : ℕ) : roundedHighBlock s n =
      ((List.range' s n).map (preSlabRounded 12)).sum := by
    unfold roundedHighBlock
    have hh : (List.range n).map (s + ·) = List.range' s n := by
      rw [List.range_eq_range']
      simpa only [Nat.add_zero] using (List.map_add_range' (a := s) 0 n 1)
    rw [← hh, List.map_map]
    rfl
  simp_rw [he]
  rw [← List.range'_append_1, List.map_append, List.sum_append]

end OddTwin.Certs.Quadrature.UniversalPreBreach
