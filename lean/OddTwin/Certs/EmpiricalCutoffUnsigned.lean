module

public import OddTwin.Certs.EmpiricalCutoffBands
public import OddTwin.Core.SelectedDoubleSieve
import Mathlib.Tactic

/-! The positive Cauchy-Schwarz norms reindex as unsigned short-union
tests. This algebra does not reindex the *signed mixed correction* as
an unsigned test; its unselected cofactor sign remains. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical

open OddTwin.Mark OddTwin.AsymmetricRough
open scoped BigOperators
noncomputable section

/-- A union of selected factors has at most the sum of the individual
selected masses, also when the two selected sieve subsets intersect. -/
theorem mark_mass_union_le {α : Type*} [DecidableEq α] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (U V : Finset α) :
    mass w (U ∪ V) ≤ mass w U + mass w V := by
  have he : (U \ V) ∪ V = U ∪ V := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hd : Disjoint (U \ V) V := Finset.disjoint_left.2 (fun _ hx hy => (Finset.mem_sdiff.1 hx).2 hy)
  rw [← he]
  unfold mass
  rw [Finset.sum_union hd]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hw i)) le_rfl

/-- The signed coefficient of a selected sieve subset in a linear
combination of the source ramps. The weights can be any functions of
the fixed opposite factorization's type and cutoff, including indicators. -/
def combinedSieveCoeff {ι α : Type*} (t : Finset ι) (w : α → ℝ)
    (height β : ι → ℝ) (Δ : ℝ) (L : Finset α) : ℝ :=
  ∑ i ∈ t, β i * (mobiusSign L * sieveRamp (height i) Δ (mass w L))

theorem combined_sieve_coeff_vanishes {ι α : Type*} (t : Finset ι) (w : α → ℝ)
    (height β : ι → ℝ) (Δ H : ℝ) (hH : ∀ i ∈ t, height i ≤ H)
    (L : Finset α) (hL : H < mass w L) : combinedSieveCoeff t w height β Δ L = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp only [sieveRamp, max_eq_left (sub_nonpos.mpr ((hH i hi).trans hL.le)), zero_div,
    min_eq_right zero_le_one, mul_zero]

theorem sum_combined_sieve_coeff {ι α : Type*} (t : Finset ι) (w : α → ℝ)
    (height β : ι → ℝ) (Δ : ℝ) (Z : Finset α) :
    (∑ i ∈ t, β i * (∑ L ∈ Z.powerset, mobiusSign L * sieveRamp (height i) Δ (mass w L))) =
      ∑ L ∈ Z.powerset, combinedSieveCoeff t w height β Δ L := by
  simp_rw [Finset.mul_sum, combinedSieveCoeff]
  exact Finset.sum_comm

/-- Exact unsigned coefficient on the full union V of the mark and
both selected sieve subsets. There is no factor depending on Vᶜ. -/
def unsignedNormUnionCoeff {α : Type*} [DecidableEq α] (a p : Finset α → ℝ) (V : Finset α) : ℝ :=
  ∑ U ∈ V.powerset, a U * doubleSieveUnionCoeff p p (V \ U)

theorem double_sieve_coeff_vanishes {α : Type*} [DecidableEq α] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (p : Finset α → ℝ) (H : ℝ)
    (hp : ∀ L, H < mass w L → p L = 0) (S : Finset α) (hS : 2 * H < mass w S) :
    doubleSieveUnionCoeff p p S = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  have hu := (Finset.mem_filter.1 hq).2
  have hm := mark_mass_union_le w hw q.1 q.2
  rw [hu] at hm
  by_cases h : H < mass w q.1
  · rw [hp q.1 h, zero_mul]
  · rw [hp q.2 (by linarith only [hm, hS, le_of_not_gt h]), mul_zero]

theorem unsigned_norm_union_vanishes {α : Type*} [DecidableEq α] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (a p : Finset α → ℝ) (u H : ℝ)
    (ha : ∀ U, u < mass w U → a U = 0)
    (hp : ∀ L, H < mass w L → p L = 0)
    (V : Finset α) (hV : u + 2 * H < mass w V) :
    unsignedNormUnionCoeff a p V = 0 := by
  apply Finset.sum_eq_zero
  intro U hU
  by_cases h : u < mass w U
  · rw [ha U h, zero_mul]
  · have hsubset := Finset.mem_powerset.1 hU
    have hm := mark_mass_union_le w hw U (V \ U)
    rw [Finset.union_sdiff_of_subset hsubset] at hm
    rw [double_sieve_coeff_vanishes w hw p H hp _ (by linarith only [hm, hV, le_of_not_gt h]),
      mul_zero]

/-- The square norm, with the residual sign removed and the original mark
weight kept, is exactly an unsigned selected-union test of mass at most
u+2H. This covers both the active amplitude and the grouped inactive sum. -/
theorem unsigned_norm_square_short_union {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (a p : Finset α → ℝ) (u H : ℝ)
    (ha : ∀ U, u < mass w U → a U = 0)
    (hp : ∀ L, H < mass w L → p L = 0) :
    (∑ U : Finset α, a U * (∑ L ∈ (Uᶜ : Finset α).powerset, p L)^2) =
      ∑ V ∈ (Finset.univ : Finset (Finset α)).filter (fun V => mass w V ≤ u + 2 * H),
        unsignedNormUnionCoeff a p V := by
  have hm := merge_selected_sieve
    (fun U L => a U * doubleSieveUnionCoeff p p L) (fun _ => 1)
  simp only [mul_one] at hm
  simp_rw [pow_two, ← sum_doubleSieveUnionCoeff, Finset.mul_sum]
  refine hm.trans ?_
  symm
  exact Finset.sum_subset (Finset.filter_subset _ _) (fun V hV hn =>
    unsigned_norm_union_vanishes w hw a p u H ha hp V (by
      by_contra! h
      exact hn (Finset.mem_filter.2 ⟨hV, h⟩)))

/-- In particular, for a cell with the source margin u+2H<1/2,
every nonzero term of the unsigned norm fits strictly below half-degree. -/
theorem unsigned_norm_union_lt_half {α : Type*} [DecidableEq α] (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (a p : Finset α → ℝ) (u H : ℝ)
    (ha : ∀ U, u < mass w U → a U = 0)
    (hp : ∀ L, H < mass w L → p L = 0) (hshort : u + 2 * H < 1 / 2)
    (V : Finset α) (hV : unsignedNormUnionCoeff a p V ≠ 0) :
    mass w V < 1 / 2 :=
  (le_of_not_gt (fun hv => hV (unsigned_norm_union_vanishes w hw a p u H ha hp V hv))).trans_lt hshort

/-- The ordered band and the actual two source-ramp amplitudes furnish a
finite obstruction to deducing a signed residual from zero unsigned
cross correlation. The two states are abstract weighted types, not
a claimed empirical polynomial-pair population. -/
theorem zero_unsigned_does_not_kill_signed_band :
    let W : Bool → ℝ := fun z => if z then 1/26 else 25/26
    let σ : Bool → ℝ := fun z => if z then 1 else -1
    let h : Fin 2 → ℝ := ![1/50, 1/25]
    let a : Bool → Fin 2 → ℝ := fun z => if z then ![1,1] else
      ![threeSlotSieve (1/50) (1/50) (1/125), threeSlotSieve (1/25) (1/50) (1/125)]
    (∑ z : Bool, W z * (a z 0 * a z 1)) = 0 ∧
      (∑ z : Bool, W z * (σ z * mixedRemainder Finset.univ (1/5) (1/100) (9/100) h (a z))) = 2/13 := by
  dsimp only
  simp only [threeSlotSieve_opposite_signs.1, threeSlotSieve_opposite_signs.2]
  norm_num [Fintype.sum_bool, mixedRemainder, Fin.sum_univ_two, bandProduct, orderedBand,
    pairCutoff, layerCutoff, Matrix.cons_val_zero, Matrix.cons_val_one]

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical
