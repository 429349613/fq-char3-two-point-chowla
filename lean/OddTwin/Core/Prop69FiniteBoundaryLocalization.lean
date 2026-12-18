module

public import OddTwin.Core.Prop69BoundaryRestrictionEpi
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Category.Grp.Ulift

/-! The actual short exact boundary sequence for discrete coefficients,
with its localization long exact sequence on the proper ambient site.
No comparison with classical compactly supported étale cohomology. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69ZeroBoundarySheaf OddTwin.Prop69BoundaryRestrictionEpi
open OddTwin.Prop69ProperCohomologySplit OddTwin.Prop69PositiveMarkProperBaseChange

namespace OddTwin.Prop69FiniteBoundaryLocalization

noncomputable section
universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
variable [DiscreteTopology A]

def boundarySequence : ShortComplex (Sheaf (Scheme.ProEt.topology X) Ab.{u}) :=
  ShortComplex.mk (kernel.ι (restrictBoundary i A)) (restrictBoundary i A) (kernel.condition _)

instance liftAbelianSheaf_preservesFiniteLimits :
    PreservesFiniteLimits (liftAbelianSheaf X) := by
  let G := sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u+1}
  have : PreservesFiniteLimits (liftAbelianSheaf X ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u} ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u+1,u}))
  exact preservesFiniteLimits_of_reflects_of_preserves (liftAbelianSheaf X) G

set_option backward.isDefEq.respectTransparency false in
theorem liftedRestriction_locallySurjective :
    Sheaf.IsLocallySurjective ((liftAbelianSheaf X).map (restrictBoundary i A)) := by
  constructor
  intro U s
  have h : Presheaf.imageSieve (restrictBoundary i A).hom s.down ∈ Scheme.ProEt.topology X U :=
    (boundaryRestriction_locallySurjective i A).imageSieve_mem s.down
  apply (Scheme.ProEt.topology X).superset_covering ?_ h
  rintro V f ⟨t,ht⟩
  exact ⟨ULift.up t, congrArg ULift.up ht⟩

def liftedSequence : ShortComplex (Sheaf (Scheme.ProEt.topology X) Ab.{u+1}) :=
  (boundarySequence i A).map (liftAbelianSheaf X)

set_option backward.isDefEq.respectTransparency false in
theorem liftedSequence_shortExact : (liftedSequence i A).ShortExact := by
  have he : Sheaf.IsLocallySurjective ((liftAbelianSheaf X).map (restrictBoundary i A)) :=
    liftedRestriction_locallySurjective i A
  apply ShortComplex.ShortExact.mk'
  · apply ShortComplex.exact_of_f_is_kernel
    exact KernelFork.mapIsLimit _ (kernelIsKernel (restrictBoundary i A)) (liftAbelianSheaf X)
  · exact inferInstanceAs (Mono ((liftAbelianSheaf X).map (kernel.ι (restrictBoundary i A))))
  · exact inferInstanceAs (Epi ((liftAbelianSheaf X).map (restrictBoundary i A)))

abbrev boundaryLongSequence (j : ℕ) :=
  Sheaf.H.longSequence (liftedSequence_shortExact i A) j (j+1) rfl

theorem boundaryLongSequence_exact (j : ℕ) :
    (boundaryLongSequence i A j).Exact :=
  Sheaf.H.longSequence_exact (liftedSequence_shortExact i A) j (j+1) rfl

end
end OddTwin.Prop69FiniteBoundaryLocalization
