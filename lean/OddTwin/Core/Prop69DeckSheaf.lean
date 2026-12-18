module

public import OddTwin.Core.Prop69PositiveMarkEtaleSite
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! Actual deck sections on the small étale site, formed from the
discrete rational continuous-function sheaf and literal base-change
along the Kummer cover. -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69PositiveMarkEtaleSite

namespace OddTwin.Prop69DeckSheaf

noncomputable section

universe u

local instance discreteRatSpace : TopologicalSpace ℚ := ⊥
local instance discreteRat : DiscreteTopology ℚ := ⟨rfl⟩

/-- Continuous functions to the discrete coefficient field, viewed as
a presheaf of rational modules, with restriction by precomposition. -/
def ratPresheaf : Scheme.{u}ᵒᵖ ⥤ ModuleCat.{u} ℚ where
  obj U := ModuleCat.of ℚ C(U.unop,ℚ)
  map {U V} f := ModuleCat.ofHom
    { __ := ContinuousMap.compAddMonoidHom' f.unop.base.hom
      map_smul' _ _ := rfl }

theorem ratPresheaf_isFpqcSheaf : Presheaf.IsSheaf Scheme.fpqcTopology ratPresheaf.{u} := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat ℚ) Ab)
  exact isSheaf_fpqcTopology_continuousMapPresheafAb ℚ

theorem etale_le_fpqc : Scheme.etaleTopology.{u} ≤ Scheme.fpqcTopology := by
  apply le_trans _ Scheme.fppfTopology_le_fpqcTopology
  apply Precoverage.toGrothendieck_mono
  exact Scheme.precoverage_mono fun _ _ f hf => ⟨inferInstance, inferInstance⟩

theorem ratPresheaf_isEtaleSheaf : Presheaf.IsSheaf Scheme.etaleTopology ratPresheaf.{u} :=
  .of_le etale_le_fpqc ratPresheaf_isFpqcSheaf

theorem smallForget_continuous (X : Scheme.{u}) : (Scheme.Etale.forget X).IsContinuous
    (Scheme.smallEtaleTopology X) (Scheme.etaleTopology.over X) := by
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale
  let hm : P.IsMultiplicative := AlgebraicGeometry.Etale.instIsMultiplicativeScheme
  let : P.IsStableUnderComposition := hm.toIsStableUnderComposition
  let : P.IsStableUnderBaseChange := inferInstanceAs
    (MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Etale.{u}))
  let : P.ContainsIdentities := hm.toContainsIdentities
  let : P.HasOfPostcompProperty P := inferInstanceAs
    (MorphismProperty.HasOfPostcompProperty (@AlgebraicGeometry.Etale.{u}) (@AlgebraicGeometry.Etale.{u}))
  let : P.RespectsIso := MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f _ => (inferInstance : AlgebraicGeometry.Etale f))
  let : Scheme.etalePrecoverage.{u}.HasIsos := inferInstanceAs (Scheme.precoverage P).HasIsos
  let : Scheme.etalePrecoverage.{u}.IsStableUnderComposition := inferInstanceAs
    (Scheme.precoverage P).IsStableUnderComposition
  let : Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange := inferInstanceAs
    (Scheme.precoverage P).IsStableUnderBaseChange
  have hle : Scheme.etalePrecoverage.{u} ≤ P.precoverage := fun _ _ h => h.2
  have h := MorphismProperty.isContinuous_comap_forget (S := X) Scheme.etalePrecoverage hle
  rw [MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology _ hle] at h
  exact h

/-- The literal base-changed test scheme attached to an object of the
small étale site. Its underlying scheme is the fiber product U ×ₓ Y. -/
def coverTest {X Y : Scheme.{u}} (f : Y ⟶ X) : X.Etale ⥤ Scheme.{u} :=
  Scheme.Etale.forget X ⋙ Over.pullback f ⋙ Over.forget Y

theorem coverTest_continuous {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (coverTest f).IsContinuous (Scheme.smallEtaleTopology X) Scheme.etaleTopology := by
  let := smallForget_continuous X
  have := Functor.isContinuous_comp (Over.pullback f) (Over.forget Y)
    (Scheme.etaleTopology.over X) (Scheme.etaleTopology.over Y) Scheme.etaleTopology
  exact Functor.isContinuous_comp (Scheme.Etale.forget X) (Over.pullback f ⋙ Over.forget Y)
    (Scheme.smallEtaleTopology X) (Scheme.etaleTopology.over X) Scheme.etaleTopology

/-- At U this actual sheaf has sections C(U ×ₓ Y, ℚ with discrete topology). -/
def deckSections {X Y : Scheme.{u}} (f : Y ⟶ X) :
    Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u} ℚ) :=
  let := coverTest_continuous f
  ((coverTest f).sheafPushforwardContinuous _ _ _).obj ⟨ratPresheaf,ratPresheaf_isEtaleSheaf⟩

/-- The pullback endomorphism fixes U and acts on the Y coordinate. -/
def pullbackDeck {X Y U : Scheme.{u}} (f : Y ⟶ X) (a : U ⟶ X) (s : Y ⟶ Y)
    (hs : s ≫ f = f) : pullback a f ⟶ pullback a f :=
  pullback.lift (pullback.fst a f) (pullback.snd a f ≫ s) (by rw [Category.assoc,hs,pullback.condition])

set_option backward.isDefEq.respectTransparency false in
def testEndo {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Y ⟶ Y) (hs : s ≫ f = f) :
    coverTest f ⟶ coverTest f where
  app U := pullbackDeck f U.hom s hs
  naturality {U V} a := by
    have he : a.left ≫ V.hom = U.hom := Over.w ((Scheme.Etale.forget X).map a)
    let g : pullback U.hom f ⟶ pullback V.hom f :=
      pullback.lift (pullback.fst U.hom f ≫ a.left) (pullback.snd U.hom f)
        (by rw [Category.assoc,he,pullback.condition])
    change g ≫ pullbackDeck f V.hom s hs = pullbackDeck f U.hom s hs ≫ g
    apply pullback.hom_ext
    · simp [pullbackDeck,g]
    · simp [pullbackDeck,g]

set_option backward.isDefEq.respectTransparency false in
theorem testEndo_sq {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Y ⟶ Y)
    (hs : s ≫ f = f) (h₂ : s ≫ s = 𝟙 Y) :
    testEndo f s hs ≫ testEndo f s hs = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  change pullbackDeck f U.hom s hs ≫ pullbackDeck f U.hom s hs = 𝟙 _
  apply pullback.hom_ext
  · simp [pullbackDeck]
  · simp [pullbackDeck,h₂]

/-- This is pullback by the actual deck map, not a formal sign generator. -/
def deckOnSheaf {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Y ⟶ Y) (hs : s ≫ f = f) :
    deckSections f ⟶ deckSections f :=
  ⟨Functor.whiskerRight (NatTrans.op (testEndo f s hs)) ratPresheaf⟩

theorem deckOnSheaf_sq {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Y ⟶ Y)
    (hs : s ≫ f = f) (h₂ : s ≫ s = 𝟙 Y) :
    deckOnSheaf f s hs ≫ deckOnSheaf f s hs = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change ratPresheaf.map ((testEndo f s hs).app U.unop).op ≫
    ratPresheaf.map ((testEndo f s hs).app U.unop).op = 𝟙 _
  rw [← ratPresheaf.map_comp,← op_comp]
  have h := NatTrans.congr_app (testEndo_sq f s hs h₂) U.unop
  change (testEndo f s hs).app _ ≫ (testEndo f s hs).app _ = 𝟙 _ at h
  rw [h]
  exact ratPresheaf.map_id _

abbrev actualDeckSections (K : Type u) [CommRing K] := deckSections (projection K)

abbrev actualDeckOnSheaf (K : Type u) [CommRing K] :=
  deckOnSheaf (projection K) (deck K) deck_comp_proj

theorem actualDeckOnSheaf_sq (K : Type u) [CommRing K] :
    actualDeckOnSheaf K ≫ actualDeckOnSheaf K = 𝟙 _ :=
  deckOnSheaf_sq (projection K) (deck K) deck_comp_proj deck_comp_deck

end

end OddTwin.Prop69DeckSheaf
