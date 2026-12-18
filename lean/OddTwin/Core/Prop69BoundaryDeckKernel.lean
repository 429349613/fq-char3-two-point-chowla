module

public import OddTwin.Core.Prop69ZeroBoundarySheaf

/-! Boundary vanishing on the transported coefficient sheaf, with the
deck endomorphism and its anti-invariant kernel. The base schemes and
compatible boundary map are inputs, not a proved compactification. -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69DeckSheaf OddTwin.Prop69IntegralEllAdicSign

namespace OddTwin.Prop69BoundaryDeckKernel

noncomputable section
universe u

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)

/-- The actual map of pro-étale test pullbacks obtained by including the
boundary in the ambient covering scheme. -/
def boundaryPullback {U : Scheme.{u}} (a : U ⟶ X) :
    pullback a (i ≫ f) ⟶ pullback a f :=
  pullback.lift (pullback.fst a (i ≫ f)) (pullback.snd a (i ≫ f) ≫ i)
    (by rw [Category.assoc,pullback.condition])

set_option backward.isDefEq.respectTransparency false in
def boundaryTest : proCoverTest (i ≫ f) ⟶ proCoverTest f where
  app U := boundaryPullback f i U.hom
  naturality {U V} b := by
    have h : b.left ≫ V.hom = U.hom := Over.w ((Scheme.ProEt.forget X).map b)
    let m {W : Scheme.{u}} (a : W ⟶ X) : pullback U.hom a ⟶ pullback V.hom a :=
      pullback.lift (pullback.fst U.hom a ≫ b.left) (pullback.snd U.hom a)
        (by rw [Category.assoc,h,pullback.condition])
    change m (i ≫ f) ≫ boundaryPullback f i V.hom = boundaryPullback f i U.hom ≫ m f
    apply pullback.hom_ext <;> simp [m,boundaryPullback]

variable (s : Y ⟶ Y) (t : Z ⟶ Z) (hs : s ≫ f = f) (hi : t ≫ i = i ≫ s)

include s hs hi in
theorem boundaryDeck_comp : t ≫ (i ≫ f) = i ≫ f := by
  rw [← Category.assoc,hi,Category.assoc,hs]

set_option backward.isDefEq.respectTransparency false in
theorem boundaryTest_deck_commutes :
    proTestEndo (i ≫ f) t (boundaryDeck_comp f i s t hs hi) ≫ boundaryTest f i =
      boundaryTest f i ≫ proTestEndo f s hs := by
  apply NatTrans.ext
  funext U
  change pullbackDeck (i ≫ f) U.hom t (boundaryDeck_comp f i s t hs hi) ≫
      boundaryPullback f i U.hom = boundaryPullback f i U.hom ≫ pullbackDeck f U.hom s hs
  apply pullback.hom_ext
  · simp [boundaryPullback,pullbackDeck]
  · simp [boundaryPullback,pullbackDeck,hi]

variable (ℓ : ℕ) [Fact ℓ.Prime]

def restrictBoundary : integralDeckSections f ℓ ⟶ integralDeckSections (i ≫ f) ℓ :=
  ⟨Functor.whiskerRight (NatTrans.op (boundaryTest f i)) (continuousMapPresheafAb (ℤ_[ℓ]))⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem deck_restrictBoundary :
    integralDeckOnSheaf f s hs ℓ ≫ restrictBoundary f i ℓ =
      restrictBoundary f i ℓ ≫ integralDeckOnSheaf (i ≫ f) t (boundaryDeck_comp f i s t hs hi) ℓ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let P := continuousMapPresheafAb (ℤ_[ℓ])
  change P.map ((proTestEndo f s hs).app U.unop).op ≫
      P.map ((boundaryTest f i).app U.unop).op =
    P.map ((boundaryTest f i).app U.unop).op ≫
      P.map ((proTestEndo (i ≫ f) t (boundaryDeck_comp f i s t hs hi)).app U.unop).op
  rw [← P.map_comp,← P.map_comp,← op_comp,← op_comp]
  exact congrArg (fun m => P.map m.op) (NatTrans.congr_app
    (boundaryTest_deck_commutes f i s t hs hi).symm U.unop)

abbrev boundaryKernel := kernel (restrictBoundary f i ℓ)

include t hi in
def boundaryKernelDeck : boundaryKernel f i ℓ ⟶ boundaryKernel f i ℓ :=
  kernel.lift _ (kernel.ι _ ≫ integralDeckOnSheaf f s hs ℓ) (by
    rw [Category.assoc,deck_restrictBoundary f i s t hs hi ℓ,← Category.assoc,
      kernel.condition,zero_comp])

theorem boundaryKernelDeck_sq (h₂ : s ≫ s = 𝟙 Y) :
    boundaryKernelDeck f i s t hs hi ℓ ≫ boundaryKernelDeck f i s t hs hi ℓ = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (restrictBoundary f i ℓ))).mp
  rw [Category.assoc,boundaryKernelDeck,kernel.lift_ι,← Category.assoc,
    kernel.lift_ι,Category.assoc,integralDeckOnSheaf_sq f s hs h₂ ℓ,
    Category.comp_id,Category.id_comp]

/-- Actual anti-invariant sheaf kernel on boundary-vanishing sections. -/
def boundarySignSheaf :=
  kernel (boundaryKernelDeck f i s t hs hi ℓ + 𝟙 (boundaryKernel f i ℓ))

/-- Cohomology of the specified boundary model. It is deliberately not
identified here with classical compact-support étale cohomology. -/
def BoundaryModelSignCohomology (n : ℕ) : Type (u+1) :=
  ((sheafCompose _ AddCommGrpCat.uliftFunctor.{u+1}).obj
    (boundarySignSheaf f i s t hs hi ℓ)).H n

end
end OddTwin.Prop69BoundaryDeckKernel
