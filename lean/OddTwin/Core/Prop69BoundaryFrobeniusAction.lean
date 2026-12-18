module

public import OddTwin.Core.Prop69PositiveMarkCompactFrobenius
public import OddTwin.Core.Prop69ProperCohomologySplit

/-! Frobenius on the actual proper model induces a concrete
endomorphism of its integral sign boundary-cohomology groups.
This is not a classical comparison or a Lefschetz trace formula. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69DeckSheaf OddTwin.Prop69IntegralEllAdicSign OddTwin.Prop69BoundaryDeckKernel
open OddTwin.Prop69PositiveMarkCompactification OddTwin.Prop69PositiveMarkCompactFrobenius

namespace OddTwin.Prop69BoundaryFrobeniusAction

noncomputable section
universe u

section Generic

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)
variable (s d : Y ⟶ Y) (t e : Z ⟶ Z)
variable (hs : s ≫ f = f) (hd : d ≫ f = f)
variable (ht : t ≫ i = i ≫ s) (he : e ≫ i = i ≫ d)
variable (hc : s ≫ d = d ≫ s)
variable (ℓ : ℕ) [Fact ℓ.Prime]

include hc in
theorem testEndo_commute :
    proTestEndo f s hs ≫ proTestEndo f d hd = proTestEndo f d hd ≫ proTestEndo f s hs := by
  apply NatTrans.ext
  funext U
  change pullbackDeck f U.hom s hs ≫ pullbackDeck f U.hom d hd =
    pullbackDeck f U.hom d hd ≫ pullbackDeck f U.hom s hs
  apply pullback.hom_ext
  · simp [pullbackDeck]
  · simp [pullbackDeck,hc]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include hc in
theorem integralEndo_commute :
    integralDeckOnSheaf f s hs ℓ ≫ integralDeckOnSheaf f d hd ℓ =
      integralDeckOnSheaf f d hd ℓ ≫ integralDeckOnSheaf f s hs ℓ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let P := continuousMapPresheafAb (ℤ_[ℓ])
  change P.map ((proTestEndo f s hs).app U.unop).op ≫ P.map ((proTestEndo f d hd).app U.unop).op =
    P.map ((proTestEndo f d hd).app U.unop).op ≫ P.map ((proTestEndo f s hs).app U.unop).op
  rw [← P.map_comp,← P.map_comp,← op_comp,← op_comp]
  exact congrArg (fun m => P.map m.op) (NatTrans.congr_app (testEndo_commute f s d hs hd hc).symm U.unop)

include hc in
theorem kernelEndo_commute :
    boundaryKernelDeck f i s t hs ht ℓ ≫ boundaryKernelDeck f i d e hd he ℓ =
      boundaryKernelDeck f i d e hd he ℓ ≫ boundaryKernelDeck f i s t hs ht ℓ := by
  apply (cancel_mono (kernel.ι (restrictBoundary f i ℓ))).mp
  simp only [Category.assoc,boundaryKernelDeck,kernel.lift_ι,kernel.lift_ι_assoc]
  rw [integralEndo_commute f s d hs hd hc ℓ]

include hc in
def signEndo : boundarySignSheaf f i d e hd he ℓ ⟶ boundarySignSheaf f i d e hd he ℓ :=
  kernel.lift _ (kernel.ι _ ≫ boundaryKernelDeck f i s t hs ht ℓ) (by
    let σ := boundaryKernelDeck f i s t hs ht ℓ
    let δ := boundaryKernelDeck f i d e hd he ℓ
    let k := kernel.ι (δ + 𝟙 (boundaryKernel f i ℓ))
    change (k ≫ σ) ≫ (δ + 𝟙 _) = 0
    have hh : σ ≫ (δ + 𝟙 _) = (δ + 𝟙 _) ≫ σ := by
      simp only [Preadditive.comp_add,Preadditive.add_comp,Category.comp_id,Category.id_comp]
      rw [kernelEndo_commute f i s d t e hs hd ht he hc ℓ]
    calc
      _ = k ≫ σ ≫ (δ + 𝟙 _) := Category.assoc _ _ _
      _ = k ≫ (δ + 𝟙 _) ≫ σ := congrArg (fun a => k ≫ a) hh
      _ = (k ≫ (δ + 𝟙 _)) ≫ σ := (Category.assoc _ _ _).symm
      _ = 0 := by rw [show k ≫ (δ + 𝟙 _) = 0 from kernel.condition _, zero_comp])

include hc in
theorem signEndo_ι :
    signEndo f i s d t e hs hd ht he hc ℓ ≫ kernel.ι _ =
      kernel.ι _ ≫ boundaryKernelDeck f i s t hs ht ℓ :=
  kernel.lift_ι _ _ _

end Generic

section Literal

open OddTwin.Prop69PositiveMarkBoundaryModel OddTwin.Prop69ProperCohomologySplit

variable (K : Type u) [Field K] [Fintype K] (p n : ℕ) [ExpChar K p]
variable (hq : p^n = Fintype.card K) (ℓ : ℕ) [Fact ℓ.Prime]

include hq in
def literalFrobeniusOnSign : signOnProperModel K ℓ ⟶ signOnProperModel K ℓ :=
  signEndo (compactToBase K) (compactBoundaryImmersion K)
    (compactFrobenius K p n) (compactDeck K) (boundaryFrobenius K p n) (compactBoundaryDeck K)
    (compactFrobenius_over_finite_field K p n hq) (compactDeck_over_base K)
    (compactFrobenius_boundary_commutes K p n) (compactBoundaryDeck_commutes K)
    (compactFrobenius_deck_commutes K p n) ℓ

include hq in
/-- The endomorphism on every ordinary cohomology group of the
specified proper model, induced by arithmetic Frobenius. -/
def literalProperCohomologyFrobenius (j : ℕ) :
    (modelCohomology (Spec (CommRingCat.of K)) j).obj (signOnProperModel K ℓ) ⟶
      (modelCohomology (Spec (CommRingCat.of K)) j).obj (signOnProperModel K ℓ) :=
  (modelCohomology (Spec (CommRingCat.of K)) j).map (literalFrobeniusOnSign K p n hq ℓ)

end Literal
end
end OddTwin.Prop69BoundaryFrobeniusAction
