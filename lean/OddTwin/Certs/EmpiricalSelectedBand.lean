module

public import OddTwin.Certs.EmpiricalCutoffUnsigned
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic

/-! Exact termwise localization inside the signed selected-union
remainder. No arithmetic cancellation assumption is made. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.SelectedBand

open Finset OddTwin.Mark OddTwin.AsymmetricRough UniversalBridge
open scoped BigOperators
noncomputable section

/-- The actual source layer selection coefficient. -/
def layerCoeff {α : Type*} (w : α → ℝ) (h Δ : ℝ) (S : Finset α) : ℝ :=
  mobiusSign S * sieveRamp h Δ (mass w S)

private theorem ramp_eq_zero_of_ge (h Δ x : ℝ) (hx : h ≤ x) :
    sieveRamp h Δ x = 0 := by
  simp [sieveRamp, max_eq_left (sub_nonpos.mpr hx)]

/-- Exact accounting for row slack: cap deficits and overlap are
the only improvement over the coarse sum of the two heights. -/
theorem signed_union_row_margin {α : Type*} [DecidableEq α] (w : α → ℝ)
    (d u ε m h j : ℝ) (L R : Finset α) (hd : d = 1-2*u) :
    1 - m - 2*(u+mass w (L∪R)) =
      ε - (m-pairCutoff d ε h j) +
        2*((h-mass w L)+(j-mass w R)+mass w (L∩R)) := by
  have hm : mass w (L∪R) + mass w (L∩R) = mass w L + mass w R := by
    unfold mass
    exact Finset.sum_union_inter
  subst d
  unfold pairCutoff
  linarith only [hm]

/-- A term that actually survives the two source ramps and has
nonpositive row length lies beyond the explicit deficit budget.
If m is within ε above the pair cutoff, there is no such term. -/
theorem nonpositive_row_budget_necessary {α : Type*} [DecidableEq α]
    (w : α → ℝ) (u ε m h j Δ : ℝ) (L R : Finset α)
    (hw : ∀ i, 0 ≤ w i)
    (hL : layerCoeff w h Δ L ≠ 0) (hR : layerCoeff w j Δ R ≠ 0)
    (hrow : 1 ≤ m+2*(u+mass w (L∪R))) :
    0 < (h-mass w L) + (j-mass w R) + mass w (L∩R) ∧
    ε+2*((h-mass w L)+(j-mass w R)+mass w (L∩R)) ≤
      m-pairCutoff (1-2*u) ε h j := by
  have hs {c : ℝ} {S : Finset α} (hS : layerCoeff w c Δ S ≠ 0) :
      mass w S < c := by
    by_contra! hn
    apply hS
    simp [layerCoeff, ramp_eq_zero_of_ge c Δ _ hn]
  have hp : 0 < (h-mass w L)+(j-mass w R)+mass w (L∩R) :=
    add_pos_of_pos_of_nonneg (add_pos (sub_pos.mpr (hs hL)) (sub_pos.mpr (hs hR)))
      (Finset.sum_nonneg fun i _ => hw i)
  refine ⟨hp, ?_⟩
  have he := signed_union_row_margin w (1-2*u) u ε m h j L R rfl
  linarith only [hrow,he]

/-- On the whole lower ε-substrip every nonzero term is geometrically
short enough. This is a statement about exact actual union masses. -/
theorem lower_band_actual_union_strictly_short {α : Type*} [DecidableEq α]
    (w : α → ℝ) (u ε m h j Δ : ℝ) (L R : Finset α)
    (hw : ∀ i, 0 ≤ w i)
    (hL : layerCoeff w h Δ L ≠ 0) (hR : layerCoeff w j Δ R ≠ 0)
    (hm : m ≤ pairCutoff (1-2*u) ε h j+ε) :
    m+2*(u+mass w (L∪R)) < 1 := by
  by_contra! hbad
  obtain ⟨hp, hb⟩ := nonpositive_row_budget_necessary w u ε m h j Δ L R hw hL hR hbad
  linarith only [hp,hb,hm]

/-- Against a row variable cut with a prescribed geometric margin,
any overlapping selected prime of at least this size forces the
term into the short-row region, provided the margin is strict. -/
theorem union_row_positive_margin_of_overlap {α : Type*} [DecidableEq α]
    (w : α → ℝ) (u ε m h j Δ ρ : ℝ) (L R : Finset α) (i : α)
    (hw : ∀ l, 0 ≤ w l) (hi : i ∈ L ∩ R)
    (hL : layerCoeff w h Δ L ≠ 0) (hR : layerCoeff w j Δ R ≠ 0)
    (hm : m - pairCutoff (1-2*u) ε h j ≤ ε+2*w i-ρ) :
    m+2*(u+mass w (L∪R)) < 1-ρ := by
  have hs {c : ℝ} {S : Finset α} (hS : layerCoeff w c Δ S ≠ 0) :
      mass w S < c := by
    by_contra! hn
    apply hS
    simp [layerCoeff, ramp_eq_zero_of_ge c Δ _ hn]
  have hope : w i ≤ mass w (L∩R) := Finset.single_le_sum (fun l _ => hw l) hi
  have he := signed_union_row_margin w (1-2*u) u ε m h j L R rfl
  linarith only [hm, hope, he, hs hL, hs hR]

/-- On two selected labels with these degree slots there is exactly
one nonzero term in the source double-sieve coefficient. The union
is disjoint, so there is no overlap-sign cancellation. -/
theorem two_label_cross_coefficient {α : Type*} [DecidableEq α]
    (w : α → ℝ) (a b : α) (hab : a ≠ b) (h j Δ : ℝ)
    (hb : h ≤ w b) (hABh : h ≤ w a + w b) (hABj : j ≤ w a + w b) :
    doubleSieveUnionCoeff (layerCoeff w h Δ) (layerCoeff w j Δ) ({a,b} : Finset α) =
      sieveRamp h Δ (w a) * sieveRamp j Δ (w b) := by
  classical
  have hb' : b ∉ ({a} : Finset α) := by simpa [Finset.mem_singleton] using hab.symm
  have ha' : a ∉ ({b} : Finset α) := by simpa [Finset.mem_singleton] using hab
  have hS : mass w ({a,b} : Finset α) = w a + w b := by simp [mass,hab]
  have hz (t : ℝ) (ht : t ≤ w a + w b) : layerCoeff w t Δ {a,b} = 0 := by
    simp [layerCoeff, hS, ramp_eq_zero_of_ge t Δ _ ht]
  have hz' : layerCoeff w h Δ {b} = 0 := by
    simp [layerCoeff, mass, ramp_eq_zero_of_ge h Δ _ hb]
  have hs (f : Finset α → ℝ) :
      (∑ t ∈ ({b} : Finset α).powerset, f t) = f ∅ + f {b} := by
    change (∑ t ∈ (insert b (∅ : Finset α)).powerset, f t) = _
    rw [Finset.sum_powerset_insert (notMem_empty b)]
    simp
  have hne₀ : ({a} : Finset α) ≠ {a,b} := by
    intro he
    have hx : b ∈ ({a,b} : Finset α) := by simp
    rw [← he] at hx
    exact hb' hx
  have hne₁ : (∅ : Finset α) ≠ {a,b} := by
    intro he
    have hx : a ∈ ({a,b} : Finset α) := by simp
    rw [← he] at hx
    exact notMem_empty a hx
  have hne₂ : ({b} : Finset α) ≠ {a,b} := by
    intro he
    have hx : a ∈ ({a,b} : Finset α) := by simp
    rw [← he] at hx
    exact ha' hx
  have hba : ({b} ∪ {a} : Finset α) = {a,b} := by ext i; simp [or_comm]
  unfold doubleSieveUnionCoeff
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_powerset_insert ha', hs, Finset.insert_empty]
  simp [hz h hABh, hz j hABj, hz', hne₀, hne₁, hne₂, hba]
  simp [layerCoeff, mobiusSign, mass]

/-- The exact decimal-rational witness is strictly inside the
retained region, not solely on a limiting boundary. -/
theorem actual_retained_disjoint_union_exceeds_row :
    let u : ℝ := 39/100
    let v : ℝ := 41/100
    let d := 1-2*u
    let ε : ℝ := 1/200
    let Δ : ℝ := 11/1000
    let h := 2*Δ
    let j := 4*Δ
    let m : ℝ := 12/100
    let r : ℝ := u+2/100+4/100
    Retained u v ∧ j = d/5 ∧
    orderedBand d ε m h j ∧
    u+2*j < 1/2 ∧ r < 1/2 ∧ 1 < m+2*r ∧
    1-m-r < 2*(r-m) ∧ 1+m < 4*r ∧
    1-2*u < v ∧ 1-3*u+v < u ∧
    doubleSieveUnionCoeff
      (layerCoeff (![2/100, 4/100] : Fin 2 → ℝ) h Δ)
      (layerCoeff (![2/100, 4/100] : Fin 2 → ℝ) j Δ) {0,1} = 8/121 := by
  dsimp only
  refine ⟨by norm_num [Retained], by norm_num, by norm_num [orderedBand,pairCutoff,layerCutoff],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [two_label_cross_coefficient]
  all_goals norm_num [sieveRamp,min_def,max_def]

section OriginalMarks

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The paper's original selected mark weight, including its ties. -/
def markWeight (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (U : Finset α) : ℝ := by
  classical
  exact if mass w U ∈ I then tieWeight (mass w U) * f (mass w U) else 0

theorem markWeight_signed_sum_eq_Z (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    (∑ U : Finset α, markWeight w I f U * mobiusSign Uᶜ) = Z w I f := by
  classical
  unfold Z markWeight
  exact Finset.sum_congr rfl (fun U _ => by
    by_cases h : mass w U ∈ I <;> simp [h])

/-- The exact cross-layer version of the original signed mark. -/
def originalCrossMark (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (h j Δ : ℝ) : ℝ :=
  ∑ U : Finset α, markWeight w I f U *
    ((∑ L ∈ (Uᶜ : Finset α).powerset, layerCoeff w h Δ L) *
     (∑ R ∈ (Uᶜ : Finset α).powerset, layerCoeff w j Δ R)) * mobiusSign Uᶜ

/-- Coefficient after merging the original mark and the selections.
The residual sign is not included in this coefficient. -/
def originalCrossUnionCoeff (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ)
    (h j Δ : ℝ) (V : Finset α) : ℝ :=
  ∑ U ∈ V.powerset, markWeight w I f U *
    doubleSieveUnionCoeff (layerCoeff w h Δ) (layerCoeff w j Δ) (V \ U) *
    mobiusSign (V \ U)

theorem original_cross_mark_eq_signed_union
    (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (h j Δ : ℝ) :
    originalCrossMark w I f h j Δ =
      ∑ V : Finset α, originalCrossUnionCoeff w I f h j Δ V * mobiusSign Vᶜ :=
  merge_signed_double_sieve (markWeight w I f) (layerCoeff w h Δ) (layerCoeff w j Δ)

end OriginalMarks

/-- The role labels are the original mark, two short selected factors,
and one unselected irreducible cofactor. -/
def selectedRightType : Fin 4 → ℝ := ![39/100,2/100,4/100,55/100]

/-- The long row carries a nonzero signed source summand. It uses
the exact tie and complementary-sign rules, not a synthetic sign. -/
theorem actual_original_mark_long_row_term (f : ℝ → ℝ) :
    let V : Finset (Fin 4) := {0,1,2}
    originalCrossUnionCoeff selectedRightType ({39/100} : Set ℝ) f
      (22/1000) (44/1000) (11/1000) V * mobiusSign Vᶜ = -(8/121)*f (39/100) := by
  classical
  dsimp only
  unfold originalCrossUnionCoeff
  have hU : ({0} : Finset (Fin 4)) ∈ ({0,1,2} : Finset (Fin 4)).powerset := by decide
  rw [Finset.sum_eq_single_of_mem {0} hU]
  · have hV : ({0,1,2} : Finset (Fin 4)) \ {0} = {1,2} := by decide
    have hR : ({0,1,2} : Finset (Fin 4))ᶜ = {3} := by decide
    rw [hV, hR, two_label_cross_coefficient]
    all_goals norm_num [markWeight, tieWeight, selectedRightType, sieveRamp, mobiusSign, mass,
      min_def, max_def]
    ring
  · intro U hU' hne
    have hall : ({0,1,2} : Finset (Fin 4)).powerset =
        {∅, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}} := by decide
    rw [hall] at hU'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU'
    rcases hU' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [markWeight, mass, selectedRightType]
    · exact (hne rfl).elim
    all_goals norm_num [markWeight, mass, selectedRightType, Finset.sum_insert]

/-- A selected factor above both layer heights kills the actual union
coefficient, rather than merely its relaxed support bound. -/
theorem double_selection_above_both_heights_zero {α : Type*} [DecidableEq α]
    (w : α → ℝ) (h j Δ : ℝ) (V : Finset α) (x : α) (hx : x ∈ V)
    (hw : ∀ i, 0 ≤ w i) (hh : h ≤ w x) (hj : j ≤ w x) :
    doubleSieveUnionCoeff (layerCoeff w h Δ) (layerCoeff w j Δ) V = 0 := by
  unfold doubleSieveUnionCoeff
  apply Finset.sum_eq_zero
  intro p hp
  have he := (Finset.mem_filter.mp hp).2
  have hx' : x ∈ p.1 ∪ p.2 := he ▸ hx
  rcases Finset.mem_union.mp hx' with hL | hR
  · have hwL := hh.trans (Finset.single_le_sum (fun i _ => hw i) hL)
    simp [layerCoeff, ramp_eq_zero_of_ge h Δ (mass w p.1) hwL]
  · have hwR := hj.trans (Finset.single_le_sum (fun i _ => hw i) hR)
    simp [layerCoeff, ramp_eq_zero_of_ge j Δ (mass w p.2) hwR]

/-- The exact signed source sum which is left after retaining only
terms whose literal merged degree leaves a nonpositive free row. -/
def nonpositiveRowCrossMark {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (m h j Δ : ℝ) : ℝ := by
  classical
  exact ∑ V : Finset α, if 1 ≤ m+2*mass w V then
    originalCrossUnionCoeff w I f h j Δ V * mobiusSign Vᶜ else 0

/-- Even the sum over every merged union in the ill-scoped region
is nonzero in the actual labelled row. All other unions either
fit the short row or have zero coefficient. -/
theorem actual_nonpositive_row_cross_mark (f : ℝ → ℝ) :
    nonpositiveRowCrossMark selectedRightType ({39/100} : Set ℝ) f
      (12/100) (22/1000) (44/1000) (11/1000) = -(8/121)*f (39/100) := by
  classical
  let W : Finset (Fin 4) := {0,1,2}
  have hw : ∀ i, 0 ≤ selectedRightType i := by intro i; fin_cases i <;> norm_num [selectedRightType]
  have hmW : mass selectedRightType W = 45/100 := by
    norm_num [W, mass, selectedRightType, Finset.sum_insert]
  unfold nonpositiveRowCrossMark
  rw [Finset.sum_eq_single W]
  · rw [ite_eq_left (by rw [hmW]; norm_num)]
    exact actual_original_mark_long_row_term f
  · intro V _ hv
    by_cases h3 : (3:Fin 4) ∈ V
    · have he : originalCrossUnionCoeff selectedRightType ({39/100} : Set ℝ) f
          (22/1000) (44/1000) (11/1000) V = 0 := by
        apply Finset.sum_eq_zero
        intro U _
        by_cases hh : (3 : Fin 4) ∈ U
        · have hge := Finset.single_le_sum (fun i _ => hw i) hh
          have hge' : (55/100 : ℝ) ≤ mass selectedRightType U := by
            simpa [selectedRightType, mass] using hge
          have hne : mass selectedRightType U ≠ 39/100 := by linarith only [hge']
          simp [markWeight, hne]
        · have hz := double_selection_above_both_heights_zero selectedRightType
            (22/1000) (44/1000) (11/1000) (V \ U) 3
            (Finset.mem_sdiff.2 ⟨h3,hh⟩) hw
            (by norm_num [selectedRightType]) (by norm_num [selectedRightType])
          simp [hz]
      simp [he]
    · have hsub : V ⊆ W := by
        intro i hi
        fin_cases i
        · simp [W]
        · simp [W]
        · simp [W]
        · exact (h3 hi).elim
      have hnot : ¬ W ⊆ V := fun h => hv (Finset.Subset.antisymm hsub h)
      obtain ⟨i,hi,hiV⟩ := Finset.not_subset.mp hnot
      have hsub' : V ⊆ W.erase i := fun k hk =>
        Finset.mem_erase.2 ⟨fun he => hiV (he ▸ hk), hsub hk⟩
      have hmass := Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun i _ _ => hw i)
      have herase := Finset.sum_erase_add W selectedRightType hi
      have hlo : (2/100 : ℝ) ≤ selectedRightType i := by fin_cases i <;> norm_num [selectedRightType]
      change mass selectedRightType V ≤ mass selectedRightType (W.erase i) at hmass
      change mass selectedRightType (W.erase i)+selectedRightType i = mass selectedRightType W at herase
      have hbelow : (12/100 : ℝ)+2*mass selectedRightType V < 1 := by
        linarith only [hmass,herase,hmW,hlo]
      exact ite_eq_right (not_le_of_gt hbelow)
  · simp

section PolynomialRealization

open Polynomial

/-- A finite field has a monic irreducible of each positive degree.
This uses its finite extension, not a search for irreducibles. -/
theorem finite_field_monic_irreducible_of_degree
    (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 0 < n) :
    ∃ f : F[X], f ∈ OddTwin.P F n := by
  let ⟨p,hp⟩ := CharP.exists F
  let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let K := FiniteField.Extension F p n
  obtain ⟨x,hx⟩ := Field.exists_primitive_element_of_finite_top F K
  have hi : IsIntegral F x := IsIntegral.of_finite F x
  refine ⟨minpoly F x, ⟨minpoly.monic hi, ?_⟩, minpoly.irreducible hi⟩
  exact ((Field.primitive_element_iff_minpoly_natDegree_eq F x).1 hx).trans
    (FiniteField.finrank_extension F p n)

private theorem irreducible_degree_eq_of_dvd {F : Type*} [Field F] {p q : F[X]}
    (hp : Irreducible p) (hq : Irreducible q) (hd : p ∣ q) :
    p.natDegree = q.natDegree :=
  Polynomial.natDegree_eq_of_degree_eq
    (Polynomial.degree_eq_degree_of_associated (hp.associated_of_dvd hq hd))

private theorem degree_lower_of_product_prime {F ι : Type*} [Field F]
    (s : Finset ι) (P : ι → F[X]) (r : ℕ)
    (hP : ∀ i ∈ s, Irreducible (P i) ∧ r < (P i).natDegree) :
    ∀ π : F[X], Irreducible π → π ∣ (∏ i ∈ s, P i) → r < π.natDegree := by
  intro π hπ hdiv
  obtain ⟨i, hi, hdi⟩ := (hπ.prime.dvd_finsetProd_iff P).1 hdiv
  rw [irreducible_degree_eq_of_dvd hπ (hP i hi).1 hdi]
  exact (hP i hi).2

/-- The degree recipe can be realized by genuine coprime squarefree
rough polynomial pairs, at arbitrarily large total degrees and
some admissible shift. This is not a positive-density assertion
or a fixed-shift asymptotic. -/
theorem actual_rough_polynomial_row_realization
    (F : Type*) [Field F] [Finite F] (N : ℕ) (hN : 0 < N) :
    ∃ P : Fin 7 → F[X],
      (∀ i, P i ∈ OddTwin.P F ((![41,12,47,39,2,4,55] : Fin 7 → ℕ) i * N)) ∧
      let X₀ := ∏ i : Fin 3, P (i.castAdd 4)
      let Y₀ := ∏ i : Fin 4, P (i.natAdd 3)
      X₀ ∈ OddTwin.Rough F (100*N) N ∧ Y₀ ∈ OddTwin.Rough F (100*N) N ∧
      Squarefree (X₀*Y₀) ∧
      Y₀-X₀ ∈ OddTwin.admissibleShift F (100*N) 1 ∧
      OddTwin.affine F 1 (Y₀-X₀) X₀ = Y₀ := by
  classical
  let d : Fin 7 → ℕ := ![41,12,47,39,2,4,55]
  have hlow : ∀ i, 1 < d i := by decide
  have hinj : Function.Injective d := by decide
  choose P hP using (fun i : Fin 7 =>
    finite_field_monic_irreducible_of_degree F (d i*N)
      (Nat.mul_pos ((by decide : 0 < 1).trans (hlow i)) hN))
  refine ⟨P,hP,?_⟩
  let X₀ := ∏ i : Fin 3, P (i.castAdd 4)
  let Y₀ := ∏ i : Fin 4, P (i.natAdd 3)
  have hX : X₀ ∈ OddTwin.M F (100*N) := by
    refine ⟨Polynomial.monic_prod_of_monic _ _ (fun i _ => (hP (i.castAdd 4)).1.1), ?_⟩
    change (∏ i : Fin 3, P (i.castAdd 4)).natDegree = 100*N
    rw [Polynomial.natDegree_prod_of_monic Finset.univ (fun i : Fin 3 => P (i.castAdd 4))
      (fun i _ => (hP (i.castAdd 4)).1.1)]
    simp_rw [(hP _).1.2]
    rw [← Finset.sum_mul]
    congr 1
  have hY : Y₀ ∈ OddTwin.M F (100*N) := by
    refine ⟨Polynomial.monic_prod_of_monic _ _ (fun i _ => (hP (i.natAdd 3)).1.1), ?_⟩
    change (∏ i : Fin 4, P (i.natAdd 3)).natDegree = 100*N
    rw [Polynomial.natDegree_prod_of_monic Finset.univ (fun i : Fin 4 => P (i.natAdd 3))
      (fun i _ => (hP (i.natAdd 3)).1.1)]
    simp_rw [(hP _).1.2]
    rw [← Finset.sum_mul]
    congr 1
  have hXY : Squarefree (X₀*Y₀) := by
    change Squarefree ((∏ i : Fin 3, P (i.castAdd 4)) * ∏ i : Fin 4, P (i.natAdd 3))
    rw [← Fin.prod_univ_add (a := 3) (b := 4) P]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_)
      (fun i _ => (hP i).2.squarefree)
    apply IsCoprime.isRelPrime
    apply (hP i).2.coprime_iff_not_dvd.2
    intro hdiv
    apply hij
    apply hinj
    apply Nat.eq_of_mul_eq_mul_right hN
    simpa only [(hP i).1.2, (hP j).1.2] using irreducible_degree_eq_of_dvd (hP i).2 (hP j).2 hdiv
  have hne : Y₀-X₀ ≠ 0 := by
    intro he
    have hEq := sub_eq_zero.1 he
    have hU := (IsRelPrime.of_squarefree_mul hXY)
      (show X₀ ∣ X₀ from dvd_rfl) (show X₀ ∣ Y₀ from hEq.symm ▸ dvd_rfl)
    have hZ := Polynomial.natDegree_eq_zero_of_isUnit hU
    have hp : 0 < (100 : ℕ)*N := Nat.mul_pos (by decide) hN
    rw [hX.2] at hZ
    omega
  have hshift : Y₀-X₀ ∈ OddTwin.V F (100*N) := by
    have hx := (OddTwin.mem_M_iff_sub_X_pow_mem_V F).1 hX
    have hy := (OddTwin.mem_M_iff_sub_X_pow_mem_V F).1 hY
    convert (OddTwin.V F (100*N)).sub_mem hy hx using 1; ring
  have hu (i : Fin 7) : N < (P i).natDegree := by
    rw [(hP i).1.2]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (hlow i) hN
  change X₀ ∈ OddTwin.Rough F (100*N) N ∧ Y₀ ∈ OddTwin.Rough F (100*N) N ∧
    Squarefree (X₀*Y₀) ∧ _ ∧ _
  refine ⟨⟨hX, hXY.of_mul_left, ?_⟩, ⟨hY, hXY.of_mul_right, ?_⟩, hXY,
    ⟨hne, ?_⟩, ?_⟩
  · intro π hπ hdiv
    exact degree_lower_of_product_prime Finset.univ (fun i : Fin 3 => P (i.castAdd 4)) N
      (fun i _ => ⟨(hP _).2,hu _⟩) π hπ.2 hdiv
  · intro π hπ hdiv
    exact degree_lower_of_product_prime Finset.univ (fun i : Fin 4 => P (i.natAdd 3)) N
      (fun i _ => ⟨(hP _).2,hu _⟩) π hπ.2 hdiv
  · simpa using hshift
  · simp [OddTwin.affine]

end PolynomialRealization

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.SelectedBand
