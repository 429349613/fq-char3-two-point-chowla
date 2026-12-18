module

public import OddTwin.Core.Prop69ActualAffineLiftAmalgamation

/-!
# An actual small-étale cover lifting the chosen quotient section

The finite étale model of a lift on a faithfully flat affine weakly
étale test is surjective over the base. Its completed lift therefore
places the entire generated covering sieve in the real lift image.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69ActualAffineLiftAmalgamation OddTwin.Prop69ActualAffineLiftDescent
open OddTwin.Prop69ProetaleAffineSingletonGlue OddTwin.Prop69ActualAbsoluteLiftCech
open OddTwin.Prop69AbsoluteQuotientLiftFibers OddTwin.Prop69BoundaryH1AbsolutePushout
open OddTwin.Prop69ActualH1EtaleCoverCriterion OddTwin.Prop69EtaleProetaleBoundaryRestriction
open OddTwin.Prop69BoundaryCohomologyComparisonMap
open scoped TensorProduct

namespace OddTwin.Prop69ActualAffineLiftEtaleCover

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [WeaklyEtale (affineBase R S)] [Surjective (affineBase R S)]
variable {Z : Scheme.{u}} (i : Z ⟶ Spec (CommRingCat.of R))
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A] [Fintype A] [DecidableEq A]
variable {s : (Q₀ i A).obj.obj (op (T₀ (Spec (CommRingCat.of R))))}
variable (p : liftFiber (absolutePushout i A) (quotientSectionAt i A s (affineTest R S)))

local notation "D₀" => actualAffineLiftAlgebra R S i A p
local notation "E₀" => S ⊗[R] D₀
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The finite étale model is surjective since its scalar extension is
a split finite product with a coordinate numbered zero. -/
instance descended_surjective : Surjective (affineBase R D₀) := by
  let e := actualAffineLift_splitEquiv R S i A p
  let eval : E₀ →ₐ[S] S := (Pi.evalAlgHom S (fun _ : A => S) 0).comp e.toAlgHom
  let j := Spec.map (CommRingCat.ofHom eval.toRingHom)
  have hj : j ≫ affineBase S E₀ = 𝟙 (Spec (CommRingCat.of S)) := by
    rw [affineBase]
    change Spec.map (CommRingCat.ofHom eval.toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact eval.commutes x
  have hf : j ≫ affineBase R E₀ = affineBase R S := by
    rw [affineBase_comp R S E₀, ← Category.assoc, hj, Category.id_comp]
  have hs : Surjective (j ≫ affineBase R E₀) := by rw [hf]; infer_instance
  rw [affineBase_comp R D₀ E₀, ← Category.assoc] at hs
  exact @Surjective.of_comp _ _ _ (j ≫ affineBase D₀ E₀) _ hs

/-- This is a literal object of the small étale site of the affine base. -/
def descendedEtaleTest : (Spec (CommRingCat.of R)).Etale :=
  have : Etale (affineBase R D₀) := descended_etale R S i A p
  Scheme.Etale.mk (affineBase R D₀)

def descendedToFinal : descendedEtaleTest R S i A p ⟶ T₀ (Spec (CommRingCat.of R)) :=
  terminalIsTerminal.from _

theorem descendedToFinal_left_surjective :
    Surjective (descendedToFinal R S i A p).left := by
  let X := Spec (CommRingCat.of R)
  let V : X.Etale := Scheme.Etale.mk (𝟙 X)
  let e : T₀ X ⟶ V := MorphismProperty.Over.homMk (T₀ X).hom (Category.comp_id _) trivial
  let t : V ⟶ T₀ X := terminalIsTerminal.from V
  have hrt : e ≫ t = 𝟙 _ := terminalIsTerminal.hom_ext _ _
  have hle : (T₀ X).hom ≫ t.left = 𝟙 _ := congrArg (fun k => k.left) hrt
  have hinj : Function.Injective (T₀ X).hom :=
    Function.Injective.of_comp (f := t.left) (by
      change Function.Injective ((T₀ X).hom ≫ t.left)
      rw [hle]
      exact fun _ _ e => e)
  refine ⟨fun x => ?_⟩
  obtain ⟨y,hy⟩ := (affineBase R D₀).surjective ((T₀ X).hom x)
  refine ⟨y, hinj ?_⟩
  change ((descendedToFinal R S i A p).left ≫ (T₀ X).hom) y = (T₀ X).hom x
  have hw : (descendedToFinal R S i A p).left ≫ (T₀ X).hom = affineBase R D₀ :=
    (descendedToFinal R S i A p).w
  rw [hw]
  exact hy

include p in
/-- The actual finite coefficient quotient section is étale-locally
liftable as soon as it has a lift on one surjective affine weakly
étale test. -/
theorem affineLift_implies_etale_local :
    Presheaf.imageSieve ((directAb (Spec (CommRingCat.of R))).map (absolutePushout i A).g).hom s ∈
      J (Spec (CommRingCat.of R)) (T₀ (Spec (CommRingCat.of R))) := by
  let V := descendedEtaleTest R S i A p
  let f := descendedToFinal R S i A p
  have hcover : Sieve.ofArrows (fun _ : Unit => V) (fun _ => f) ∈
      J (Spec (CommRingCat.of R)) (T₀ (Spec (CommRingCat.of R))) := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨y,hy⟩ := (descendedToFinal_left_surjective R S i A p).surj x
    exact ⟨(),y,hy⟩
  apply GrothendieckTopology.superset_covering _ _ hcover
  rintro W a ⟨W', b, a', ⟨u⟩, rfl⟩
  have h : Presheaf.imageSieve ((directAb (Spec (CommRingCat.of R))).map (absolutePushout i A).g).hom s f := by
    obtain ⟨q⟩ := descended_has_lift R S i A p
    change ∃ y : (absolutePushout i A).X₂.obj.obj (op (affineTest R D₀)),
      (absolutePushout i A).g.hom.app _ y =
        (absoluteQuotient i A).obj.map ((siteInclusion (Spec (CommRingCat.of R))).map f).op s
    refine ⟨q.val, q.property.trans ?_⟩
    unfold quotientSectionAt
    have heq : (proFinalIsTerminal (X := Spec (CommRingCat.of R))).from (affineTest R D₀) =
        (siteInclusion (Spec (CommRingCat.of R))).map f :=
      (proFinalIsTerminal (X := Spec (CommRingCat.of R))).hom_ext _ _
    rw [heq]
    rfl
  exact (Presheaf.imageSieve _ _).downward_closed h b

end
end OddTwin.Prop69ActualAffineLiftEtaleCover
