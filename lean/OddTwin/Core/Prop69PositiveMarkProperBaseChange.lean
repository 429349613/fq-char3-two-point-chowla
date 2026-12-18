module

public import OddTwin.Core.Prop69PositiveMarkCompactFrobenius
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Base change of the proper positive-mark Frobenius model

All three objects, the proper scheme, original affine open, and closed
boundary, are pulled back as actual schemes. The extended deck and
power-q Frobenius morphisms are pulled back as morphisms over the
original field. In particular the latter uses the identity on the new
scalar base, not absolute Frobenius of that scalar field.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69PositiveMarkEtaleSite
open OddTwin.Prop69PositiveMarkCompactification OddTwin.Prop69PositiveMarkCompactFrobenius
open OddTwin.Prop69SchemeFrobenius

namespace OddTwin.Prop69PositiveMarkProperBaseChange

noncomputable section

universe u

section BaseChange

variable {S T X Y : Scheme.{u}} (h : T ⟶ S)
variable {f : X ⟶ S} {g : Y ⟶ S} (e : X ⟶ Y) (he : e ≫ g = f)

/-- The literal map between the two scheme pullbacks,
with identity on the new scalar scheme. -/
def pullbackOver : pullback f h ⟶ pullback g h :=
  pullback.map f h g h e (𝟙 T) (𝟙 S) (by rw [Category.comp_id, he])
    (by rw [Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)] theorem pullbackOver_fst :
    pullbackOver h e he ≫ pullback.fst g h = pullback.fst f h ≫ e := by
  simp [pullbackOver]

@[reassoc (attr := simp)] theorem pullbackOver_snd :
    pullbackOver h e he ≫ pullback.snd g h = pullback.snd f h := by
  simp [pullbackOver]

theorem pullbackOver_isPullback :
    IsPullback (pullbackOver h e he) (pullback.fst f h) (pullback.fst g h) e := by
  refine IsPullback.of_right ?_ (pullbackOver_fst h e he) (IsPullback.of_hasPullback g h).flip
  rw [pullbackOver_snd, he]
  exact (IsPullback.of_hasPullback f h).flip

theorem pullbackOver_range :
    Set.range (pullbackOver h e he) = pullback.fst g h ⁻¹' Set.range e := by
  simp [pullbackOver, Scheme.Pullback.range_map]

theorem pullbackOver_involution (e : X ⟶ X) (he : e ≫ f = f) (hh : e ≫ e = 𝟙 X) :
    pullbackOver h e he ≫ pullbackOver h e he = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackOver_fst, pullbackOver_fst_assoc, Category.id_comp]
    rw [hh, Category.comp_id]
  · simp

theorem pullbackOver_commutes
    (a : X ⟶ X) (b : Y ⟶ Y) (ha : a ≫ f = f) (hb : b ≫ g = g) (hc : a ≫ e = e ≫ b) :
    pullbackOver h a ha ≫ pullbackOver h e he = pullbackOver h e he ≫ pullbackOver h b hb := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackOver_fst, pullbackOver_fst_assoc]
    rw [hc]
  · simp

end BaseChange

variable (K L : Type u) [Field K] [CommRing L] [Algebra K L]

/-- The actual scalar extension map Spec L → Spec K. -/
def scalarExtension : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- The literal scalar structural map of the original open Kummer scheme. -/
def openToBase : CoverScheme K ⟶ Spec (CommRingCat.of K) := projection K ≫ structureMap K

theorem openDeck_over_base : deck K ≫ openToBase K = openToBase K := by
  rw [openToBase, ← Category.assoc, deck_comp_proj]

abbrev ModelL : Scheme := pullback (compactToBase K) (scalarExtension K L)
abbrev OpenL : Scheme := pullback (openToBase K) (scalarExtension K L)
abbrev BoundaryL : Scheme :=
  pullback (compactBoundaryImmersion K ≫ compactToBase K) (scalarExtension K L)

def modelToOriginal : ModelL K L ⟶ CompactModel K :=
  pullback.fst (compactToBase K) (scalarExtension K L)

def modelToBase : ModelL K L ⟶ Spec (CommRingCat.of L) :=
  pullback.snd (compactToBase K) (scalarExtension K L)

def openToOriginal : OpenL K L ⟶ CoverScheme K :=
  pullback.fst (openToBase K) (scalarExtension K L)

def openToScalar : OpenL K L ⟶ Spec (CommRingCat.of L) :=
  pullback.snd (openToBase K) (scalarExtension K L)

def boundaryToOriginal : BoundaryL K L ⟶ CompactBoundary K :=
  pullback.fst (compactBoundaryImmersion K ≫ compactToBase K) (scalarExtension K L)

def boundaryToScalar : BoundaryL K L ⟶ Spec (CommRingCat.of L) :=
  pullback.snd (compactBoundaryImmersion K ≫ compactToBase K) (scalarExtension K L)

theorem modelToBase_proper : IsProper (modelToBase K L) := by
  let _ := compactToBase_proper K
  unfold modelToBase
  infer_instance

def openImmersion : OpenL K L ⟶ ModelL K L :=
  pullbackOver (scalarExtension K L) (compactOpenImmersion K) (compactOpen_over_base K)

def boundaryImmersion : BoundaryL K L ⟶ ModelL K L :=
  pullbackOver (scalarExtension K L) (compactBoundaryImmersion K) rfl

theorem open_cartesian :
    IsPullback (openImmersion K L) (openToOriginal K L) (modelToOriginal K L)
      (compactOpenImmersion K) :=
  pullbackOver_isPullback (scalarExtension K L) _ _

theorem boundary_cartesian :
    IsPullback (boundaryImmersion K L) (boundaryToOriginal K L) (modelToOriginal K L)
      (compactBoundaryImmersion K) :=
  pullbackOver_isPullback (scalarExtension K L) _ _

theorem openImmersion_isOpen : IsOpenImmersion (openImmersion K L) :=
  MorphismProperty.of_isPullback (open_cartesian K L).flip (compactOpen_isOpenImmersion K)

theorem boundaryImmersion_isClosed : IsClosedImmersion (boundaryImmersion K L) :=
  MorphismProperty.of_isPullback (boundary_cartesian K L).flip (compactBoundary_isClosedImmersion K)

theorem openImmersion_range :
    Set.range (openImmersion K L) = modelToOriginal K L ⁻¹' Set.range (compactOpenImmersion K) :=
  pullbackOver_range (scalarExtension K L) _ _

theorem boundaryImmersion_range :
    Set.range (boundaryImmersion K L) =
      modelToOriginal K L ⁻¹' Set.range (compactBoundaryImmersion K) :=
  pullbackOver_range (scalarExtension K L) _ _

theorem boundary_exact :
    Set.range (boundaryImmersion K L) = (Set.range (openImmersion K L))ᶜ := by
  rw [boundaryImmersion_range, openImmersion_range, compactBoundary_exact, Set.preimage_compl]

theorem openImmersion_dense : DenseRange (openImmersion K L) := by
  rw [DenseRange, openImmersion_range]
  let _ : UniversallyOpen (scalarExtension K L) := inferInstance
  let _ : UniversallyOpen (modelToOriginal K L) := inferInstanceAs
    (UniversallyOpen (pullback.fst (compactToBase K) (scalarExtension K L)))
  exact (compactOpen_dense K).preimage (modelToOriginal K L).isOpenMap

/-- Base change of the actual deck action on the compact model. -/
def deckL : ModelL K L ⟶ ModelL K L :=
  pullbackOver (scalarExtension K L) (compactDeck K) (compactDeck_over_base K)

def openDeckL : OpenL K L ⟶ OpenL K L :=
  pullbackOver (scalarExtension K L) (deck K) (openDeck_over_base K)

theorem boundaryDeck_over_base :
    compactBoundaryDeck K ≫ (compactBoundaryImmersion K ≫ compactToBase K) =
      compactBoundaryImmersion K ≫ compactToBase K := by
  rw [← Category.assoc, compactBoundaryDeck_commutes, Category.assoc, compactDeck_over_base]

def boundaryDeckL : BoundaryL K L ⟶ BoundaryL K L :=
  pullbackOver (scalarExtension K L) (compactBoundaryDeck K) (boundaryDeck_over_base K)

theorem deckL_square : deckL K L ≫ deckL K L = 𝟙 _ :=
  pullbackOver_involution (scalarExtension K L) (compactDeck K)
    (compactDeck_over_base K) (compactDeck_square K)

theorem boundaryDeckL_square : boundaryDeckL K L ≫ boundaryDeckL K L = 𝟙 _ :=
  pullbackOver_involution (scalarExtension K L) (compactBoundaryDeck K)
    (boundaryDeck_over_base K) (compactBoundaryDeck_square K)

theorem deckL_over_scalar : deckL K L ≫ modelToBase K L = modelToBase K L :=
  pullbackOver_snd (scalarExtension K L) _ _

theorem deckL_toOriginal :
    deckL K L ≫ modelToOriginal K L = modelToOriginal K L ≫ compactDeck K :=
  pullbackOver_fst (scalarExtension K L) _ _

theorem deckL_open_commutes :
    openDeckL K L ≫ openImmersion K L = openImmersion K L ≫ deckL K L :=
  pullbackOver_commutes (scalarExtension K L) _ _ _ _ _ _ (compactDeck_restricts K).symm

theorem deckL_boundary_commutes :
    boundaryDeckL K L ≫ boundaryImmersion K L = boundaryImmersion K L ≫ deckL K L :=
  pullbackOver_commutes (scalarExtension K L) _ _ _ _ _ _ (compactBoundaryDeck_commutes K)

section Frobenius

variable (p n : ℕ) [Fintype K] [ExpChar K p] (hq : p ^ n = Fintype.card K)

/-- Power-q Frobenius over the extended scalar field: pull back the
actual finite-base morphism and keep the entire new scalar scheme fixed. -/
def relativeFrobenius : ModelL K L ⟶ ModelL K L :=
  pullbackOver (scalarExtension K L) (compactFrobenius K p n)
    (compactFrobenius_over_finite_field K p n hq)

def relativeBoundaryFrobenius : BoundaryL K L ⟶ BoundaryL K L :=
  pullbackOver (scalarExtension K L) (boundaryFrobenius K p n)
    (boundaryFrobenius_over_finite_field K p n hq)

def relativeOpenFrobenius : OpenL K L ⟶ OpenL K L :=
  pullbackOver (scalarExtension K L) (schemeFrobenius p n (openToBase K))
    (schemeFrobenius_over_finite_field p n (openToBase K) hq)

theorem relativeFrobenius_over_scalar :
    relativeFrobenius K L p n hq ≫ modelToBase K L = modelToBase K L :=
  pullbackOver_snd (scalarExtension K L) _ _

theorem relativeFrobenius_toOriginal :
    relativeFrobenius K L p n hq ≫ modelToOriginal K L =
      modelToOriginal K L ≫ compactFrobenius K p n :=
  pullbackOver_fst (scalarExtension K L) _ _

/-- In coordinates on the global sections, new L-scalars are fixed. -/
theorem relativeFrobenius_fixes_new_scalars (a : L) :
    (relativeFrobenius K L p n hq).appTop
      ((modelToBase K L).appTop ((Scheme.ΓSpecIso (CommRingCat.of L)).inv a)) =
    (modelToBase K L).appTop ((Scheme.ΓSpecIso (CommRingCat.of L)).inv a) := by
  have h := congrArg (fun m : ModelL K L ⟶ Spec (CommRingCat.of L) => m.appTop)
    (relativeFrobenius_over_scalar K L p n hq)
  exact ConcreteCategory.congr_hom h ((Scheme.ΓSpecIso (CommRingCat.of L)).inv a)

theorem relativeOpenFrobenius_toOriginal [ExpChar (CoverRing K) p] :
    relativeOpenFrobenius K L p n hq ≫ openToOriginal K L =
      openToOriginal K L ≫
        OddTwin.Prop69AffineFrobeniusScheme.affineFrobenius p n (CoverRing K) := by
  have hh := pullbackOver_fst (scalarExtension K L) (schemeFrobenius p n (openToBase K))
    (schemeFrobenius_over_finite_field p n (openToBase K) hq)
  exact hh.trans (congrArg (fun m : CoverScheme K ⟶ CoverScheme K => openToOriginal K L ≫ m)
    (schemeFrobenius_affine (R := CoverRing K) p n (openToBase K)))

theorem relativeFrobenius_open_commutes :
    relativeOpenFrobenius K L p n hq ≫ openImmersion K L =
      openImmersion K L ≫ relativeFrobenius K L p n hq :=
  pullbackOver_commutes (scalarExtension K L) _ _ _ _ _ _
    (schemeFrobenius_natural p n (openToBase K) (compactToBase K) (compactOpenImmersion K))

theorem relativeFrobenius_boundary_commutes :
    relativeBoundaryFrobenius K L p n hq ≫ boundaryImmersion K L =
      boundaryImmersion K L ≫ relativeFrobenius K L p n hq :=
  pullbackOver_commutes (scalarExtension K L) _ _ _ _ _ _
    (compactFrobenius_boundary_commutes K p n)

theorem relativeFrobenius_deck_commutes :
    relativeFrobenius K L p n hq ≫ deckL K L =
      deckL K L ≫ relativeFrobenius K L p n hq :=
  pullbackOver_commutes (scalarExtension K L) _ _ _ _ _ _
    (compactFrobenius_deck_commutes K p n)

theorem relativeBoundaryFrobenius_deck_commutes :
    relativeBoundaryFrobenius K L p n hq ≫ boundaryDeckL K L =
      boundaryDeckL K L ≫ relativeBoundaryFrobenius K L p n hq :=
  pullbackOver_commutes (scalarExtension K L) _ _ _ _ _ _
    (boundaryFrobenius_deck_commutes K p n)

end Frobenius

end

end OddTwin.Prop69PositiveMarkProperBaseChange
