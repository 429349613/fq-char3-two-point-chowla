module

public import OddTwin.Core.Prop69DeckSheaf
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

/-! The literal deck sign with actual integral ℓ-adic coefficients on
the pro-étale site. This only constructs ordinary cohomology, not
compactly supported cohomology or a trace comparison. -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69PositiveMarkEtaleSite
open OddTwin.Prop69DeckSheaf

namespace OddTwin.Prop69IntegralEllAdicSign

noncomputable section
universe u

/-- Base change of the actual pro-étale test object along the cover. -/
def proCoverTest {X Y : Scheme.{u}} (f : Y ⟶ X) : X.ProEt ⥤ Scheme.{u} :=
  Scheme.ProEt.forget X ⋙ Over.pullback f ⋙ Over.forget Y

theorem proCoverTest_continuous {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (proCoverTest f).IsContinuous (Scheme.ProEt.topology X) Scheme.proetaleTopology := by
  have := Functor.isContinuous_comp (Over.pullback f) (Over.forget Y)
    (Scheme.proetaleTopology.over X) (Scheme.proetaleTopology.over Y) Scheme.proetaleTopology
  exact Functor.isContinuous_comp (Scheme.ProEt.forget X) (Over.pullback f ⋙ Over.forget Y)
    (Scheme.ProEt.topology X) (Scheme.proetaleTopology.over X) Scheme.proetaleTopology

/-- On a test (U), the sections are genuine continuous maps
(U	imes_XY	omathbb Z_ell) with the (ell)-adic topology. -/
def integralDeckSections {X Y : Scheme.{u}} (f : Y ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime] :
    Sheaf (Scheme.ProEt.topology X) Ab.{u} :=
  let := proCoverTest_continuous f
  ((proCoverTest f).sheafPushforwardContinuous _ _ _).obj
    ⟨continuousMapPresheafAb (ℤ_[ℓ]), .of_le Scheme.proetaleTopology_le_fpqcTopology
      (isSheaf_fpqcTopology_continuousMapPresheafAb _)⟩

set_option backward.isDefEq.respectTransparency false in
def proTestEndo {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Y ⟶ Y) (hs : s ≫ f = f) :
    proCoverTest f ⟶ proCoverTest f where
  app U := pullbackDeck f U.hom s hs
  naturality {U V} a := by
    have he : a.left ≫ V.hom = U.hom := Over.w ((Scheme.ProEt.forget X).map a)
    let g : pullback U.hom f ⟶ pullback V.hom f :=
      pullback.lift (pullback.fst U.hom f ≫ a.left) (pullback.snd U.hom f)
        (by rw [Category.assoc,he,pullback.condition])
    change g ≫ pullbackDeck f V.hom s hs = pullbackDeck f U.hom s hs ≫ g
    apply pullback.hom_ext
    · simp [pullbackDeck,g]
    · simp [pullbackDeck,g]

set_option backward.isDefEq.respectTransparency false in
theorem proTestEndo_sq {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Y ⟶ Y)
    (hs : s ≫ f = f) (h₂ : s ≫ s = 𝟙 Y) :
    proTestEndo f s hs ≫ proTestEndo f s hs = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  change pullbackDeck f U.hom s hs ≫ pullbackDeck f U.hom s hs = 𝟙 _
  apply pullback.hom_ext
  · simp [pullbackDeck]
  · simp [pullbackDeck,h₂]

def integralDeckOnSheaf {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Y ⟶ Y)
    (hs : s ≫ f = f) (ℓ : ℕ) [Fact ℓ.Prime] :
    integralDeckSections f ℓ ⟶ integralDeckSections f ℓ :=
  ⟨Functor.whiskerRight (NatTrans.op (proTestEndo f s hs)) (continuousMapPresheafAb (ℤ_[ℓ]))⟩

theorem integralDeckOnSheaf_sq {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Y ⟶ Y)
    (hs : s ≫ f = f) (h₂ : s ≫ s = 𝟙 Y) (ℓ : ℕ) [Fact ℓ.Prime] :
    integralDeckOnSheaf f s hs ℓ ≫ integralDeckOnSheaf f s hs ℓ = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change (continuousMapPresheafAb (ℤ_[ℓ])).map ((proTestEndo f s hs).app U.unop).op ≫
    (continuousMapPresheafAb (ℤ_[ℓ])).map ((proTestEndo f s hs).app U.unop).op = 𝟙 _
  rw [← Functor.map_comp,← op_comp]
  have h := NatTrans.congr_app (proTestEndo_sq f s hs h₂) U.unop
  change (proTestEndo f s hs).app _ ≫ (proTestEndo f s hs).app _ = 𝟙 _ at h
  rw [h]
  exact (continuousMapPresheafAb (ℤ_[ℓ])).map_id _

abbrev actualIntegralSections (K : Type u) [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] :=
  integralDeckSections (projection K) ℓ

abbrev actualIntegralDeck (K : Type u) [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] :=
  integralDeckOnSheaf (projection K) (deck K) deck_comp_proj ℓ

theorem actualIntegralDeck_sq (K : Type u) [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] :
    actualIntegralDeck K ℓ ≫ actualIntegralDeck K ℓ = 𝟙 _ :=
  integralDeckOnSheaf_sq (projection K) (deck K) deck_comp_proj deck_comp_deck ℓ

/-- The actual anti-invariant ℤ_ℓ coefficient sheaf. Its sections are
the kernel of deck plus identity, without assuming that two is invertible. -/
def integralSignSheaf (K : Type u) [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] :=
  kernel (actualIntegralDeck K ℓ + 𝟙 (actualIntegralSections K ℓ))

/-- Ordinary ℓ-adic sheaf cohomology with the literal deck sign coefficient.
There is no compact-support functor in this definition. -/
def OrdinarySignCohomology (K : Type u) [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Type (u+1) :=
  ((sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj (integralSignSheaf K ℓ)).H n

end
end OddTwin.Prop69IntegralEllAdicSign
