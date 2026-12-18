module

public import OddTwin.Core.Prop69DerivedBoundarySigns

/-! Splitting an involution on any coefficient object that has a
commuting half endomorphism, without requiring a rational structure. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open OddTwin.Prop69DeckEigensheaf

namespace OddTwin.Prop69HalfDeckSplit

noncomputable section

variable {C : Type*} [Category C] [Preadditive C] [HasKernels C]
variable {M : C} (s h : M ⟶ M) (hs : s ≫ s = 𝟙 M)
variable (hd : h + h = 𝟙 M) (hc : h ≫ s = s ≫ h)

def plusHalf : M ⟶ invariants s :=
  kernel.lift _ (h + h ≫ s) (by
    simp only [Preadditive.comp_sub,Category.comp_id,Preadditive.add_comp,Category.assoc,hs]
    abel)

def minusHalf : M ⟶ antiInvariants s :=
  kernel.lift _ (h - h ≫ s) (by
    simp only [Preadditive.comp_add,Category.comp_id,Preadditive.sub_comp,Category.assoc,hs]
    abel)

@[simp] theorem plusHalf_ι :
    plusHalf s h hs ≫ kernel.ι (s - 𝟙 M) = h + h ≫ s := kernel.lift_ι _ _ _

@[simp] theorem minusHalf_ι :
    minusHalf s h hs ≫ kernel.ι (s + 𝟙 M) = h - h ≫ s := kernel.lift_ι _ _ _

variable {s h} in
include hc in
theorem inv_half_commute : kernel.ι (s - 𝟙 M) ≫ h ≫ s = kernel.ι (s - 𝟙 M) ≫ h := by
  rw [hc,← Category.assoc,invariant_ι_comp]

variable {s h} in
include hc in
theorem anti_half_commute : kernel.ι (s + 𝟙 M) ≫ h ≫ s = - (kernel.ι (s + 𝟙 M) ≫ h) := by
  rw [hc,← Category.assoc,antiInvariant_ι_comp,Preadditive.neg_comp]

include hd hc in
@[simp] theorem inv_ι_plusHalf :
    kernel.ι (s - 𝟙 M) ≫ plusHalf s h hs = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (s - 𝟙 M))).mp
  simp only [Category.assoc,plusHalf_ι,Preadditive.comp_add,inv_half_commute hc,Category.id_comp]
  rw [← Preadditive.comp_add,hd,Category.comp_id]

include hc in
@[simp] theorem inv_ι_minusHalf :
    kernel.ι (s - 𝟙 M) ≫ minusHalf s h hs = 0 := by
  apply (cancel_mono (kernel.ι (s + 𝟙 M))).mp
  simp only [Category.assoc,minusHalf_ι,Preadditive.comp_sub,inv_half_commute hc,sub_self,zero_comp]

include hc in
@[simp] theorem anti_ι_plusHalf :
    kernel.ι (s + 𝟙 M) ≫ plusHalf s h hs = 0 := by
  apply (cancel_mono (kernel.ι (s - 𝟙 M))).mp
  simp only [Category.assoc,plusHalf_ι,Preadditive.comp_add,anti_half_commute hc,
    add_neg_cancel,zero_comp]

include hd hc in
@[simp] theorem anti_ι_minusHalf :
    kernel.ι (s + 𝟙 M) ≫ minusHalf s h hs = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (s + 𝟙 M))).mp
  simp only [Category.assoc,minusHalf_ι,Preadditive.comp_sub,anti_half_commute hc,
    sub_neg_eq_add,Category.id_comp]
  rw [← Preadditive.comp_add,hd,Category.comp_id]

variable [HasBinaryBiproducts C]

/-- Checked direct sum decomposition over any coefficient object
where halving is available, not just over a rational-linear category. -/
def splitWithHalf : M ≅ invariants s ⊞ antiInvariants s where
  hom := biprod.lift (plusHalf s h hs) (minusHalf s h hs)
  inv := biprod.desc (kernel.ι (s - 𝟙 M)) (kernel.ι (s + 𝟙 M))
  hom_inv_id := by
    simp only [biprod.lift_desc,plusHalf_ι,minusHalf_ι]
    calc
      _ = h + h := by abel
      _ = _ := hd
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [inv_ι_plusHalf s h hs hd hc,
      inv_ι_minusHalf s h hs hc, anti_ι_plusHalf s h hs hc, anti_ι_minusHalf s h hs hd hc]

end
end OddTwin.Prop69HalfDeckSplit
