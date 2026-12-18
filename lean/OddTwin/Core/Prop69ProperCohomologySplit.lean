module

public import OddTwin.Core.Prop69IntegralBoundarySplit
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! Cohomology of the concrete ordinary proper-boundary model preserves
the checked integral sign decomposition. No classical comparison or
trace theorem is built into these constructions. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69BoundaryDeckKernel
open OddTwin.Prop69PositiveMarkCompactification OddTwin.Prop69IntegralBoundarySplit

namespace OddTwin.Prop69ProperCohomologySplit

noncomputable section
universe u

def liftAbelianSheaf (X : Scheme.{u}) :
    Sheaf (Scheme.ProEt.topology X) Ab.{u} ⥤ Sheaf (Scheme.ProEt.topology X) Ab.{u+1} :=
  sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1,u}

instance liftAbelianSheaf_additive (X : Scheme.{u}) : (liftAbelianSheaf X).Additive where
  map_add := by
    intro A B g₁ g₂
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact AddCommGrpCat.uliftFunctor.{u+1,u}.map_add (f := g₁.hom.app U) (g := g₂.hom.app U)

def modelCohomology (X : Scheme.{u}) (n : ℕ) : Sheaf (Scheme.ProEt.topology X) Ab.{u} ⥤ Ab.{u+1} :=
  liftAbelianSheaf X ⋙ Sheaf.functorH.{u+1,u+1,u,u+1} (Scheme.ProEt.topology X) n

instance modelCohomology_additive (X : Scheme.{u}) (n : ℕ) : (modelCohomology X n).Additive := by
  unfold modelCohomology
  infer_instance

def mapBiprodByAdditivity {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] (A B : C) : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by rw [biprod.lift_desc,← F.map_comp,← F.map_comp,← F.map_add,biprod.total,F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp]
    
open OddTwin.Prop69DeckEigensheaf in
/-- On the exhibited cohomological summands the deck acts by +1
and -1, respectively. A Frobenius trace formula still needs comparison
with the classical compact-support theory. -/
theorem map_deck_diagonal {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasKernels C]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] {A : C} (s : A ⟶ A) :
    biprod.desc (F.map (kernel.ι (s - 𝟙 A))) (F.map (kernel.ι (s + 𝟙 A))) ≫ F.map s =
      biprod.map (𝟙 (F.obj (invariants s))) (-𝟙 (F.obj (antiInvariants s))) ≫
        biprod.desc (F.map (kernel.ι (s - 𝟙 A))) (F.map (kernel.ι (s + 𝟙 A))) := by
  apply biprod.hom_ext' <;>
    simp only [biprod.inl_desc_assoc,biprod.inr_desc_assoc,
      biprod.inl_map_assoc,biprod.inr_map_assoc,Category.id_comp,Preadditive.neg_comp,
      biprod.inl_desc,biprod.inr_desc,← F.map_comp,invariant_ι_comp,antiInvariant_ι_comp,F.map_neg]

variable (K : Type u) [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime]

abbrev literalInvariantSheaf :=
  OddTwin.Prop69DeckEigensheaf.invariants
    (boundaryKernelDeck (compactToBase K) (compactBoundaryImmersion K)
      (compactDeck K) (compactBoundaryDeck K) (compactDeck_over_base K)
      (compactBoundaryDeck_commutes K) ℓ)

/-- Every ordinary cohomology group of the checked proper-boundary
model decomposes, integrally for odd ℓ, into the two sign summands. -/
def literalCohomology_split (h₂ : ℓ ≠ 2) (n : ℕ) :
    (modelCohomology (Spec (CommRingCat.of K)) n).obj
      (boundaryKernel (compactToBase K) (compactBoundaryImmersion K) ℓ) ≅
    (modelCohomology (Spec (CommRingCat.of K)) n).obj (literalInvariantSheaf K ℓ) ⊞
    (modelCohomology (Spec (CommRingCat.of K)) n).obj
      (OddTwin.Prop69PositiveMarkBoundaryModel.signOnProperModel K ℓ) := by
  let F := modelCohomology (Spec (CommRingCat.of K)) n
  exact F.mapIso (literalProperIntegralSplit ℓ K h₂) ≪≫ mapBiprodByAdditivity F _ _

end
end OddTwin.Prop69ProperCohomologySplit
