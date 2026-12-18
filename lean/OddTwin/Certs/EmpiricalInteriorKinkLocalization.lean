module

public import OddTwin.Certs.EmpiricalInteriorTwoTinyCancellation
import Mathlib.Tactic

/-! Exact cancellation and boundary localization with arbitrary
small-factor blocks in the genuine selected-union expression. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorKinkLocalization

open Finset OddTwin.Mark OddTwin.AsymmetricRough SelectedBand
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Signed ramp sum over the genuine labels in B, at the base mass x. -/
def blockRamp (w : α→ℝ) (H Δ x : ℝ) (B : Finset α) : ℝ :=
  ∑ T∈B.powerset,mobiusSign T*sieveRamp H Δ (x+mass w T)

/-- A strict interior crossing of a piecewise-linear breakpoint.
Touching a breakpoint at an endpoint is harmless. -/
def kinkCross (H Δ x b : ℝ) : Prop :=
  (x<H-Δ ∧ H-Δ<x+b) ∨ (x<H ∧ H<x+b)

omit [DecidableEq α] in
private theorem mass_mono (w : α→ℝ) (hw : ∀ i,0≤w i) {S T : Finset α}
    (h : S⊆T) : mass w S≤mass w T :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _=>hw i)

private theorem ramp_off (H Δ x : ℝ) (hx : H≤x) : sieveRamp H Δ x=0 := by
  simp [sieveRamp,max_eq_left (sub_nonpos.2 hx)]

private theorem ramp_plateau (H Δ x : ℝ) (hΔ : 0<Δ) (hx : x≤H-Δ) :
    sieveRamp H Δ x=1 := by
  rw [sieveRamp,max_eq_right (by linarith : 0≤H-x),min_eq_left]
  exact (le_div_iff₀ hΔ).2 (by linarith)

private theorem ramp_linear_between (H Δ x : ℝ) (hΔ : 0<Δ)
    (hx : H-Δ≤x) (hx' : x≤H) :
    sieveRamp H Δ x=(H-x)/Δ := by
  rw [sieveRamp,max_eq_right (sub_nonneg.2 hx'),min_eq_right]
  exact (div_le_iff₀ hΔ).2 (by linarith)

omit [DecidableEq α] in
private theorem powerset_mobius_zero {B : Finset α} (hB : B.Nonempty) :
    (∑ T∈B.powerset,mobiusSign T)=0 := by
  unfold mobiusSign
  exact_mod_cast (Finset.sum_powerset_neg_one_pow_card_of_nonempty hB)

private theorem mass_add_label (w : α→ℝ) {p : α} {T : Finset α} (hp : p∉T) :
    mass w (insert p T)=w p+mass w T := by simp only [mass,sum_insert hp]

private theorem mobius_add_label {p : α} {T : Finset α} (hp : p∉T) :
    mobiusSign (insert p T)= -mobiusSign T := by
  unfold mobiusSign
  rw [card_insert_of_notMem hp,pow_succ]
  ring

/-- Exact affine cancellation for any block of at least TWO labels.
Pair by one label; the first difference is constant, whose signed
sum over the remaining nonempty block also vanishes. -/
theorem affine_block_sum_zero (w : α→ℝ) (B : Finset α) (hB : 2≤B.card) (x c r : ℝ) :
    (∑ T∈B.powerset,mobiusSign T*(c+r*(x+mass w T)))=0 := by
  classical
  have hN : B.Nonempty := card_pos.1 (by omega)
  obtain ⟨p,hp⟩ := hN
  let R := B.erase p
  have hpR : p∉R := notMem_erase p B
  have hR : R.Nonempty := by
    apply card_pos.1
    dsimp only [R]
    rw [card_erase_of_mem hp]
    omega
  have he : insert p R=B := insert_erase hp
  rw [← he,sum_powerset_insert hpR,← sum_add_distrib]
  calc
    _ = ∑ T∈R.powerset, -(r*w p)*mobiusSign T := by
      apply sum_congr rfl
      intro T hT
      have hn : p∉T := fun h=>hpR ((mem_powerset.1 hT) h)
      rw [mass_add_label w hn,mobius_add_label hn]
      ring
    _ = _ := by rw [← mul_sum,powerset_mobius_zero hR,mul_zero]

/-- If the actual subset-mass interval does not cross a kink,
the corresponding block is exactly zero. The factor set otherwise
need not have a special degree type or bounded cardinality. -/
theorem block_ramp_zero_of_no_kink (w : α→ℝ) (hw : ∀ i,0≤w i)
    (B : Finset α) (hB : 2≤B.card) (H Δ x : ℝ) (hΔ : 0<Δ)
    (hk : ¬kinkCross H Δ x (mass w B)) : blockRamp w H Δ x B=0 := by
  classical
  have hMass (T : Finset α) (hT : T∈B.powerset) :
      0≤mass w T ∧ mass w T≤mass w B :=
    ⟨sum_nonneg (fun a _=>hw a),mass_mono w hw (mem_powerset.1 hT)⟩
  unfold blockRamp
  by_cases hLo : x+mass w B≤H-Δ
  · calc
      _ = ∑ T∈B.powerset,mobiusSign T := by
        refine sum_congr rfl (fun T hT=>?_ )
        rw [ramp_plateau H Δ _ hΔ (by linarith [(hMass T hT).2]),mul_one]
      _ = 0 := powerset_mobius_zero (card_pos.1 (by omega))
  by_cases hHi : H≤x
  · apply sum_eq_zero
    intro T hT
    rw [ramp_off H Δ _ (by linarith [(hMass T hT).1]),mul_zero]
  have h₁ : H-Δ≤x := le_of_not_gt (fun h=>hk (.inl ⟨h,lt_of_not_ge hLo⟩))
  have h₂ : x+mass w B≤H := le_of_not_gt (fun h=>hk (.inr ⟨lt_of_not_ge hHi,h⟩))
  calc
    _ = ∑ T∈B.powerset,mobiusSign T*(H/Δ+(-1/Δ)*(x+mass w T)) := by
      refine sum_congr rfl (fun T hT=>?_ )
      rw [ramp_linear_between H Δ _ hΔ (by linarith [(hMass T hT).1])
        (by linarith [(hMass T hT).2])]
      ring
    _ = 0 := affine_block_sum_zero w B hB x (H/Δ) (-1/Δ)

private theorem disjoint_powerset_inter {A B S T : Finset α} (hd : Disjoint A B)
    (hS : S⊆A) (hT : T⊆B) : (S∪T)∩A=S := by
  ext i
  constructor
  · rintro hi
    rcases mem_union.1 (mem_inter.1 hi).1 with h|h
    · exact h
    · exact (Finset.disjoint_left.1 hd (mem_inter.1 hi).2 (hT h)).elim
  · intro hi
    exact mem_inter.2 ⟨mem_union_left _ hi,hS hi⟩

/-- Exact split of a powerset into allocation inside two disjoint
label blocks; multiplicities are kept by the union bijection. -/
theorem powerset_disjoint_sum_split (A B : Finset α) (hd : Disjoint A B)
    (f : Finset α→ℝ) :
    (∑ T∈(A∪B).powerset,f T) =
      ∑ S∈A.powerset,∑ T∈B.powerset,f (S∪T) := by
  classical
  let C := A.powerset ×ˢ B.powerset
  let g (z : Finset α × Finset α) := z.1∪z.2
  have hf : Set.InjOn g (↑C : Set (Finset α×Finset α)) := by
    intro z hz z' hz' he
    have ha := mem_product.1 hz
    have ha' := mem_product.1 hz'
    have hl := disjoint_powerset_inter hd (mem_powerset.1 ha.1) (mem_powerset.1 ha.2)
    have hl' := disjoint_powerset_inter hd (mem_powerset.1 ha'.1) (mem_powerset.1 ha'.2)
    have hr := disjoint_powerset_inter hd.symm (mem_powerset.1 ha.2) (mem_powerset.1 ha.1)
    have hr' := disjoint_powerset_inter hd.symm (mem_powerset.1 ha'.2) (mem_powerset.1 ha'.1)
    rw [union_comm z.2 z.1] at hr
    rw [union_comm z'.2 z'.1] at hr'
    exact Prod.ext (hl.symm.trans ((congrArg (·∩A) he).trans hl'))
      (hr.symm.trans ((congrArg (·∩B) he).trans hr'))
  have hC : C.image g=(A∪B).powerset := by
    ext T
    constructor
    · rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.1 h
      obtain ⟨hz₁,hz₂⟩ := mem_product.1 hz
      exact mem_powerset.2 (union_subset_union (mem_powerset.1 hz₁) (mem_powerset.1 hz₂))
    · intro h
      refine mem_image.2 ⟨(T∩A,T∩B),mem_product.2
        ⟨mem_powerset.2 inter_subset_right,mem_powerset.2 inter_subset_right⟩,?_⟩
      dsimp only [g]
      rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 h)]
  rw [← hC,sum_image hf]
  exact sum_product _ _ _

private theorem mass_mobius_union (w : α→ℝ) {A B : Finset α} (hd : Disjoint A B) :
    mass w (A∪B)=mass w A+mass w B ∧
      mobiusSign (A∪B)=mobiusSign A*mobiusSign B := by
  constructor
  · exact sum_union hd
  · simp only [mobiusSign,card_union_of_disjoint hd,pow_add]

/-- Literal row filter in merged degree, with the short side
removed. -/
def inMergedStrip (lo hi m x : ℝ) : Prop :=
  (lo≤x ∧ x≤hi) ∧ 1≤m+2*x

/-- Cutoff locations crossed while adding the small-factor union.
Endpoint conventions are those of the source's closed tests. -/
def stripCross (lo hi m x b : ℝ) : Prop :=
  (x<lo ∧ lo≤x+b) ∨ (x≤hi ∧ hi<x+b) ∨ (m+2*x<1 ∧ 1≤m+2*(x+b))

theorem in_strip_iff_base_of_no_cutoff (lo hi m x b y : ℝ)
    (hxy : x≤y) (hy : y≤x+b) (h : ¬stripCross lo hi m x b) :
    inMergedStrip lo hi m y ↔ inMergedStrip lo hi m x := by
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hm⟩
    refine ⟨⟨?_,hxy.trans hhi⟩,?_⟩
    · exact le_of_not_gt (fun hh=>h (.inl ⟨hh,hlo.trans hy⟩))
    · exact le_of_not_gt (fun hh=>h (.inr (.inr ⟨hh,by linarith⟩)))
  · rintro ⟨⟨hlo,hhi⟩,hm⟩
    refine ⟨⟨hlo.trans hxy,?_⟩,by linarith⟩
    exact le_of_not_gt (fun hh=>h (.inr (.inl ⟨hhi,hh.trans_le hy⟩)))


/-- The original two signed layer weights with the actual repaired
merged-degree mask. No unsigned replacement. -/
def maskedAllocation (w : α→ℝ) (H J Δ u lo hi m : ℝ) (L T : Finset α) : ℝ := by
  classical
  exact if inMergedStrip lo hi m (u+mass w (L∪T)) then
    layerCoeff w H Δ L*layerCoeff w J Δ T else 0

def conditionalAllocation (w : α→ℝ) (H J Δ u lo hi m : ℝ)
    (A C B : Finset α) : ℝ :=
  ∑ L∈B.powerset,∑ T∈B.powerset,
    maskedAllocation w H J Δ u lo hi m (A∪L) (C∪T)

/-- For these fixed remainder choices, possible residual support is
the union of a merged-strip crossing and a double ramp crossing. -/
def localBoundary (w : α→ℝ) (H J Δ u lo hi m : ℝ) (A C B : Finset α) : Prop :=
  stripCross lo hi m (u+mass w (A∪C)) (mass w B) ∨
    (kinkCross H Δ (mass w A) (mass w B) ∧ kinkCross J Δ (mass w C) (mass w B))

set_option maxHeartbeats 500000 in
/-- If the literal merged mask stays constant, the small blocks
in the two copies are independent algebraically, not arithmetically.
The exact remainder phase and its sign are retained. -/
theorem conditional_allocation_factorizes (w : α→ℝ) (hw : ∀ i,0≤w i)
    (H J Δ u lo hi m : ℝ) (A C B : Finset α)
    (hA : Disjoint A B) (hC : Disjoint C B)
    (hcut : ¬stripCross lo hi m (u+mass w (A∪C)) (mass w B)) :
    conditionalAllocation w H J Δ u lo hi m A C B =
      if inMergedStrip lo hi m (u+mass w (A∪C)) then
        (mobiusSign A*mobiusSign C)*blockRamp w H Δ (mass w A) B*
          blockRamp w J Δ (mass w C) B else 0 := by
  classical
  have hAC : Disjoint (A∪C) B := disjoint_union_left.2 ⟨hA,hC⟩
  have hh (L T : Finset α) (hL : L∈B.powerset) (hT : T∈B.powerset) :
      inMergedStrip lo hi m (u+mass w ((A∪L)∪(C∪T))) ↔
        inMergedStrip lo hi m (u+mass w (A∪C)) := by
    have hsub : L∪T⊆B := union_subset (mem_powerset.1 hL) (mem_powerset.1 hT)
    have he : (A∪L)∪(C∪T)=(A∪C)∪(L∪T) := by
      ext i
      simp only [mem_union]
      tauto
    rw [he,(mass_mobius_union w (hAC.mono_right hsub)).1]
    exact in_strip_iff_base_of_no_cutoff lo hi m _ _ _
      (by linarith [show 0≤mass w (L∪T) from sum_nonneg (fun i _=>hw i)])
      (by linarith [mass_mono w hw hsub]) hcut
  by_cases hx : inMergedStrip lo hi m (u+mass w (A∪C))
  · rw [ite_eq_left hx,conditionalAllocation]
    calc
      _ = ∑ L∈B.powerset,∑ T∈B.powerset,
          (mobiusSign A*mobiusSign C)*
            (mobiusSign L*sieveRamp H Δ (mass w A+mass w L))*
            (mobiusSign T*sieveRamp J Δ (mass w C+mass w T)) := by
        refine sum_congr rfl (fun L hL=>sum_congr rfl (fun T hT=>?_ ))
        rw [maskedAllocation,ite_eq_left ((hh L T hL hT).2 hx)]
        have ha := mass_mobius_union w (hA.mono_right (mem_powerset.1 hL))
        have hc := mass_mobius_union w (hC.mono_right (mem_powerset.1 hT))
        simp only [layerCoeff,ha.1,ha.2,hc.1,hc.2]
        ring
      _ = _ := by
        simp only [blockRamp,mul_sum,sum_mul]
        rw [sum_comm]
  · rw [ite_eq_right hx,conditionalAllocation]
    refine sum_eq_zero (fun L hL=>sum_eq_zero (fun T hT=>?_))
    exact ite_eq_right (fun h=>hx ((hh L T hL hT).1 h))

/-- On any two genuine remainder selections off the boundary, the
whole signed allocation across the small degrees cancels. -/
theorem conditional_allocation_vanishes_off_boundary (w : α→ℝ) (hw : ∀ i,0≤w i)
    (H J Δ u lo hi m : ℝ) (hΔ : 0<Δ) (A C B : Finset α)
    (hA : Disjoint A B) (hC : Disjoint C B) (hB : 2≤B.card)
    (hn : ¬localBoundary w H J Δ u lo hi m A C B) :
    conditionalAllocation w H J Δ u lo hi m A C B=0 := by
  have hcut : ¬stripCross lo hi m (u+mass w (A∪C)) (mass w B) := fun h=>hn (.inl h)
  rw [conditional_allocation_factorizes w hw H J Δ u lo hi m A C B hA hC hcut]
  split
  · by_cases h : kinkCross H Δ (mass w A) (mass w B)
    · have hJ : ¬kinkCross J Δ (mass w C) (mass w B) := fun hj=>hn (.inr ⟨h,hj⟩)
      rw [block_ramp_zero_of_no_kink w hw B hB J Δ (mass w C) hΔ hJ,mul_zero]
    · rw [block_ramp_zero_of_no_kink w hw B hB H Δ (mass w A) hΔ h,mul_zero,zero_mul]
  · rfl

/-- The full signed allocation sum over R ∪ B localizes exactly to
the explicit boundary pairs of remainder selections. No averaging or
probabilistic statement is made about those boundary pairs. -/
theorem exact_filtered_allocation_localization (w : α→ℝ) (hw : ∀ i,0≤w i)
    (H J Δ u lo hi m : ℝ) (hΔ : 0<Δ) (R B : Finset α)
    (hd : Disjoint R B) (hB : 2≤B.card) :
    (∑ L∈(R∪B).powerset,∑ T∈(R∪B).powerset,
      maskedAllocation w H J Δ u lo hi m L T) =
      ∑ A∈R.powerset,∑ C∈R.powerset, if localBoundary w H J Δ u lo hi m A C B then
        conditionalAllocation w H J Δ u lo hi m A C B else 0 := by
  classical
  have hrow (L : Finset α) :
      (∑ T∈(R∪B).powerset,maskedAllocation w H J Δ u lo hi m L T) =
        ∑ C∈R.powerset,∑ T∈B.powerset,maskedAllocation w H J Δ u lo hi m L (C∪T) :=
    powerset_disjoint_sum_split R B hd _
  calc
    _ = ∑ L∈(R∪B).powerset,∑ C∈R.powerset,∑ T∈B.powerset,
        maskedAllocation w H J Δ u lo hi m L (C∪T) :=
      sum_congr rfl (fun L _=>hrow L)
    _ = ∑ A∈R.powerset,∑ L∈B.powerset,∑ C∈R.powerset,∑ T∈B.powerset,
        maskedAllocation w H J Δ u lo hi m (A∪L) (C∪T) :=
      powerset_disjoint_sum_split R B hd _
    _ = ∑ A∈R.powerset,∑ C∈R.powerset,
        conditionalAllocation w H J Δ u lo hi m A C B := by
      refine sum_congr rfl (fun A _=>?_)
      rw [sum_comm]
      rfl
    _ = _ := by
      refine sum_congr rfl (fun A hA=>sum_congr rfl (fun C hC=>?_))
      by_cases h : localBoundary w H J Δ u lo hi m A C B
      · exact (ite_eq_left h).symm
      · rw [ite_eq_right h]
        exact conditional_allocation_vanishes_off_boundary w hw H J Δ u lo hi m hΔ A C B
          (hd.mono_left (mem_powerset.1 hA)) (hd.mono_left (mem_powerset.1 hC)) hB h

/-- Weighted form of the exact overlap regrouping, keeping an
arbitrary multiplier depending on the merged union. -/
theorem weighted_union_fiber_reindex (S : Finset α) (a p q : Finset α→ℝ) :
    (∑ V∈S.powerset,a V*doubleSieveUnionCoeff p q V) =
      ∑ L∈S.powerset,∑ T∈S.powerset,a (L∪T)*(p L*q T) := by
  classical
  rw [← sum_product S.powerset S.powerset
    (fun Q : Finset α×Finset α=>a (Q.1∪Q.2)*(p Q.1*q Q.2))]
  have hm : ∀ Q∈S.powerset ×ˢ S.powerset,Q.1∪Q.2∈S.powerset := by
    intro Q hQ
    obtain ⟨hL,hT⟩ := mem_product.1 hQ
    exact mem_powerset.2 (union_subset (mem_powerset.1 hL) (mem_powerset.1 hT))
  rw [← sum_fiberwise_of_maps_to hm
    (fun Q : Finset α×Finset α=>a (Q.1∪Q.2)*(p Q.1*q Q.2))]
  refine sum_congr rfl (fun V hV=>?_)
  have he :
      ((S.powerset ×ˢ S.powerset).filter fun Q=>Q.1∪Q.2=V) =
        (V.powerset ×ˢ V.powerset).filter (fun Q=>Q.1∪Q.2=V) := by
    ext Q
    simp only [mem_filter,mem_product,mem_powerset]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨⟨h ▸ subset_union_left,h ▸ subset_union_right⟩,h⟩
    · rintro ⟨⟨hL,hT⟩,h⟩
      exact ⟨⟨hL.trans (mem_powerset.1 hV),hT.trans (mem_powerset.1 hV)⟩,h⟩
  rw [he,doubleSieveUnionCoeff,mul_sum]
  refine sum_congr rfl (fun Q hQ=>?_)
  rw [(mem_filter.1 hQ).2]

section OriginalSource

variable [Fintype α]

private theorem complement_sign_after_union (U V : Finset α) (hV : V⊆Uᶜ) :
    mobiusSign V*mobiusSign (U∪V)ᶜ=mobiusSign Uᶜ := by
  have hdis : Disjoint V (U∪V)ᶜ := by
    rw [Finset.disjoint_left]
    intro a ha h
    exact (mem_compl.1 h) (mem_union_right _ ha)
  have he : V∪(U∪V)ᶜ=Uᶜ := by
    ext a
    simp only [mem_union,mem_compl]
    have ha : a∈V→a∉U := fun ha=>mem_compl.1 (hV ha)
    tauto
  rw [← he]
  exact (mass_mobius_union (fun _=>0) hdis).2.symm

/-- Actual merged source sum at a fixed original mark U, including
both Möbius signs, before multiplying by the original mark weight.
This arbitrary-block identity preserves the literal failed-side
cutoff and the closed degree rectangle. -/
theorem exact_filtered_original_mark_localization
    (w : α→ℝ) (hw : ∀ i,0≤w i) (H J Δ lo hi m : ℝ) (hΔ : 0<Δ)
    (U R B : Finset α) (hpart : Uᶜ=R∪B) (hd : Disjoint R B) (hB : 2≤B.card) :
    (∑ V∈(Uᶜ : Finset α).powerset,
      if inMergedStrip lo hi m (mass w (U∪V)) then
        doubleSieveUnionCoeff (layerCoeff w H Δ) (layerCoeff w J Δ) V*
          mobiusSign V*mobiusSign (U∪V)ᶜ else 0) =
      mobiusSign Uᶜ*(∑ A∈R.powerset,∑ C∈R.powerset,
        if localBoundary w H J Δ (mass w U) lo hi m A C B then
          conditionalAllocation w H J Δ (mass w U) lo hi m A C B else 0) := by
  classical
  let S := (Uᶜ : Finset α)
  let a (V : Finset α) := if inMergedStrip lo hi m (mass w U+mass w V) then (1:ℝ) else 0
  have hs (V : Finset α) (hV : V⊆S) :
      mass w (U∪V)=mass w U+mass w V := by
    apply (mass_mobius_union w _).1
    rw [Finset.disjoint_left]
    intro i hi h
    exact (mem_compl.1 (hV h)) hi
  calc
    _ = mobiusSign Uᶜ*(∑ V∈S.powerset,
        a V*doubleSieveUnionCoeff (layerCoeff w H Δ) (layerCoeff w J Δ) V) := by
      rw [mul_sum]
      refine sum_congr rfl (fun V hV=>?_)
      rw [hs V (mem_powerset.1 hV),mul_assoc _ (mobiusSign V),
        complement_sign_after_union U V (mem_powerset.1 hV)]
      by_cases h : inMergedStrip lo hi m (mass w U+mass w V)
      · simp only [a,ite_eq_left h,one_mul,mul_comm]
      · simp only [a,ite_eq_right h,zero_mul,mul_zero]
    _ = mobiusSign Uᶜ*(∑ L∈S.powerset,∑ T∈S.powerset,
        maskedAllocation w H J Δ (mass w U) lo hi m L T) := by
      rw [weighted_union_fiber_reindex]
      congr 1
      refine sum_congr rfl (fun L _=>sum_congr rfl (fun T _=>?_) )
      by_cases h : inMergedStrip lo hi m (mass w U+mass w (L∪T))
      · simp only [a,maskedAllocation,ite_eq_left h,one_mul]
      · simp only [a,maskedAllocation,ite_eq_right h,zero_mul]
    _ = _ := by
      change mobiusSign Uᶜ*(∑ L∈(Uᶜ : Finset α).powerset,∑ T∈(Uᶜ : Finset α).powerset,
        maskedAllocation w H J Δ (mass w U) lo hi m L T)=_
      rw [show (Uᶜ : Finset α).powerset=(R∪B).powerset from congrArg powerset hpart,
        exact_filtered_allocation_localization w hw H J Δ (mass w U) lo hi m hΔ R B hd hB]


/-- Any small block B works, even with arbitrarily many factors.
When all other complementary factors are too large to enter the
merged degree strip, the empty remainder pair is the only possible
one; it has an exact affine/plateau cancellation. -/
theorem arbitrary_small_block_cancels_in_strip
    (w : α→ℝ) (hw : ∀ i,0≤w i) (H J Δ lo hi m : ℝ) (hΔ : 0<Δ)
    (U R B : Finset α) (hpart : Uᶜ=R∪B) (hd : Disjoint R B) (hB : 2≤B.card)
    (hb : mass w B≤Δ) (hH : H=Δ ∨ Δ+mass w B≤H)
    (hlo : lo≤mass w U) (hhi : mass w U+mass w B≤hi) (hm : 1≤m+2*mass w U)
    (hlarge : ∀ i∈R,hi<mass w U+w i) :
    (∑ V∈(Uᶜ : Finset α).powerset,
      if inMergedStrip lo hi m (mass w (U∪V)) then
        doubleSieveUnionCoeff (layerCoeff w H Δ) (layerCoeff w J Δ) V*
          mobiusSign V*mobiusSign (U∪V)ᶜ else 0)=0 := by
  classical
  rw [exact_filtered_original_mark_localization w hw H J Δ lo hi m hΔ U R B hpart hd hB]
  suffices hz : (∑ A∈R.powerset,∑ C∈R.powerset,
      if localBoundary w H J Δ (mass w U) lo hi m A C B then
        conditionalAllocation w H J Δ (mass w U) lo hi m A C B else 0)=0 by
    rw [hz,mul_zero]
  have hBn : 0≤mass w B := sum_nonneg (fun a _=>hw a)
  have hNoKink (Q : ℝ) (hQ : Q=Δ ∨ Δ+mass w B≤Q) : ¬kinkCross Q Δ 0 (mass w B) := by
    unfold kinkCross
    intro hh
    rcases hQ with he|he <;> rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
  refine sum_eq_zero (fun A hA=>sum_eq_zero (fun C hC=>?_))
  split
  · next hbd =>
    by_cases hAC : (A∪C).Nonempty
    · obtain ⟨i,hi_mem⟩ := hAC
      have hiR : i∈R := (union_subset (mem_powerset.1 hA) (mem_powerset.1 hC)) hi_mem
      unfold conditionalAllocation
      refine sum_eq_zero (fun L _=>sum_eq_zero (fun T _=>?_))
      have hi' : i∈(A∪L)∪(C∪T) := by
        rcases mem_union.1 hi_mem with h|h
        · exact mem_union_left _ (mem_union_left _ h)
        · exact mem_union_right _ (mem_union_left _ h)
      have hk : w i≤mass w ((A∪L)∪(C∪T)) :=
        Finset.single_le_sum (f:=w) (fun j _=>hw j) hi'
      have hnot : ¬ inMergedStrip lo hi m (mass w U+mass w ((A∪L)∪(C∪T))) :=
        fun hh=>not_lt_of_ge hh.1.2 (by linarith [hlarge i hiR])
      exact ite_eq_right hnot
    · have he : A∪C=∅ := Finset.not_nonempty_iff_eq_empty.1 hAC
      have hAe : A=∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro i hiA
        exact notMem_empty _ (he ▸ mem_union_left _ hiA)
      have hCe : C=∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro i hiC
        exact notMem_empty _ (he ▸ mem_union_right _ hiC)
      have hb₀ : ¬localBoundary w H J Δ (mass w U) lo hi m A C B := by
        rw [hAe,hCe]
        simp only [localBoundary,empty_union,show mass w (∅:Finset α)=0 by simp [mass],add_zero]
        intro h
        rcases h with h|h
        · unfold stripCross at h
          rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
        · exact hNoKink H hH h.1
      exact (hb₀ hbd).elim
  · rfl


end OriginalSource

/-- Dropping along the clipped ramp costs at most the displacement
divided by its width, including at both kinks. -/
theorem ramp_drop_bound (H Δ x t : ℝ) (hΔ : 0<Δ) (ht : 0≤t) :
    0≤sieveRamp H Δ x-sieveRamp H Δ (x+t) ∧
      sieveRamp H Δ x-sieveRamp H Δ (x+t)≤t/Δ := by
  let a := max (0:ℝ) (H-x)
  let b := max (0:ℝ) (H-(x+t))
  have hba : b≤a := max_le_max le_rfl (by linarith)
  have hab : a≤b+t := by
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right ht)
    · have h := le_max_right (0:ℝ) (H-(x+t))
      change H-(x+t)≤b at h
      linarith
  have hba' := div_le_div_of_nonneg_right hba hΔ.le
  have hab' : a/Δ≤b/Δ+t/Δ := by rw [←add_div]; exact div_le_div_of_nonneg_right hab hΔ.le
  change 0≤min 1 (a/Δ)-min 1 (b/Δ) ∧ min 1 (a/Δ)-min 1 (b/Δ)≤t/Δ
  refine ⟨sub_nonneg.2 (min_le_min_left _ hba'),?_⟩
  by_cases h : b/Δ≤1
  · rw [min_eq_right h]
    linarith [min_le_right (1:ℝ) (a/Δ)]
  · rw [min_eq_left (le_of_not_ge h)]
    linarith [min_le_left (1:ℝ) (a/Δ),div_nonneg ht hΔ.le]

omit [DecidableEq α] in
private theorem abs_label_sign (T : Finset α) : |mobiusSign T|=1 := by
  simp [mobiusSign,abs_pow]

/-- Quantitative boundary budget: pairing by any chosen label
bounds the signed block by half its assignments times its
normalized displacement. No assertion of signed averaging. -/
theorem block_ramp_abs_by_a_label (w : α→ℝ) (B : Finset α) (p : α) (hp : p∈B)
    (H Δ x : ℝ) (hΔ : 0<Δ) (hw : 0≤w p) :
    |blockRamp w H Δ x B|≤(2:ℝ)^(B.card-1)*(w p/Δ) := by
  classical
  let R := B.erase p
  have hpr : p∉R := notMem_erase p B
  have he : insert p R=B := insert_erase hp
  let f (T : Finset α) :=
    mobiusSign T*(sieveRamp H Δ (x+mass w T)-sieveRamp H Δ (x+mass w T+w p))
  have hsplit : blockRamp w H Δ x B=∑ T∈R.powerset,f T := by
    rw [blockRamp,←he,sum_powerset_insert hpr,←sum_add_distrib]
    refine sum_congr rfl (fun T hT=>?_ )
    have hn : p∉T := fun h=>hpr ((mem_powerset.1 hT) h)
    rw [mass_add_label w hn,mobius_add_label hn,
      show x+(w p+mass w T)=x+mass w T+w p by ring]
    dsimp only [f]
    ring
  have hf (T : Finset α) : |f T|≤w p/Δ := by
    obtain ⟨h₁,h₂⟩ := ramp_drop_bound H Δ (x+mass w T) (w p) hΔ hw
    dsimp only [f]
    rw [abs_mul,abs_label_sign,one_mul,abs_of_nonneg h₁]
    exact h₂
  rw [hsplit]
  calc
    _ ≤ ∑ T∈R.powerset,|f T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T∈R.powerset,w p/Δ := sum_le_sum (fun T _=>hf T)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
        show R.card=B.card-1 from card_erase_of_mem hp]

/-- When the literal merged cutoff is constant, the signed square
of the small-label contribution gains two such factors. On a true
cutoff crossing this estimate is deliberately not asserted. -/
theorem conditional_abs_budget_off_cutoff (w : α→ℝ) (hw : ∀ i,0≤w i)
    (H J Δ u lo hi m : ℝ) (hΔ : 0<Δ) (A C B : Finset α) (p : α) (hp : p∈B)
    (hA : Disjoint A B) (hC : Disjoint C B)
    (hcut : ¬stripCross lo hi m (u+mass w (A∪C)) (mass w B)) :
    |conditionalAllocation w H J Δ u lo hi m A C B|≤((2:ℝ)^(B.card-1)*(w p/Δ))^2 := by
  rw [conditional_allocation_factorizes w hw H J Δ u lo hi m A C B hA hC hcut]
  split
  · simp only [abs_mul,abs_label_sign,one_mul,pow_two]
    exact mul_le_mul (block_ramp_abs_by_a_label w B p hp H Δ (mass w A) hΔ (hw p))
      (block_ramp_abs_by_a_label w B p hp J Δ (mass w C) hΔ (hw p)) (abs_nonneg _)
      (mul_nonneg (by positivity) (div_nonneg (hw p) hΔ.le))
  · rw [abs_zero]
    exact sq_nonneg _


end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorKinkLocalization
