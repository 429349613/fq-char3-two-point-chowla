module

public import OddTwin.Core.Prop69SmallEtaleBoundarySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB

/-! The all-degree boundary long exact sequence on the small étale site
for the literal proper compactification. Comparison with the pro-étale
LES, identification with j_!, and traces are separate statements. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69SmallEtaleBoundarySequence OddTwin.Prop69PositiveMarkProperBaseChange

namespace OddTwin.Prop69SmallEtaleBoundaryLES

noncomputable section
universe u

variable (X : Scheme.{u})

instance : IsGrothendieckAbelian.{u+1} (Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1}) := by
  have : EssentiallySmall.{u+1} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall (Scheme.smallEtaleTopology X) Ab.{u+1}

def liftSmallEtale :
    Sheaf (Scheme.smallEtaleTopology X) Ab.{u} ⥤
      Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1} :=
  sheafCompose _ AddCommGrpCat.uliftFunctor.{u+1,u}

instance : (liftSmallEtale X).Additive where
  map_add := by intros; rfl

instance : PreservesFiniteLimits (liftSmallEtale X) := by
  let G := sheafToPresheaf (Scheme.smallEtaleTopology X) Ab.{u+1}
  have : PreservesFiniteLimits (liftSmallEtale X ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Scheme.smallEtaleTopology X) Ab.{u} ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u+1,u}))
  exact preservesFiniteLimits_of_reflects_of_preserves (liftSmallEtale X) G

variable {X} {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A]

def smallBoundaryShortComplex :
    ShortComplex (Sheaf (Scheme.smallEtaleTopology X) Ab.{u}) :=
  ShortComplex.mk (kernel.ι (smallEtaleRestriction i A)) (smallEtaleRestriction i A)
    (kernel.condition _)

def liftedBoundary :
    ShortComplex (Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1}) :=
  (smallBoundaryShortComplex i A).map (liftSmallEtale X)

set_option backward.isDefEq.respectTransparency false in
theorem liftedBoundaryRestriction_locallySurjective :
    Sheaf.IsLocallySurjective ((liftSmallEtale X).map (smallEtaleRestriction i A)) := by
  constructor
  intro U s
  have h : Presheaf.imageSieve (smallEtaleRestriction i A).hom s.down ∈
      Scheme.smallEtaleTopology X U :=
    (smallEtaleRestriction_locallySurjective i A).imageSieve_mem s.down
  apply (Scheme.smallEtaleTopology X).superset_covering ?_ h
  rintro V f ⟨t,ht⟩
  exact ⟨ULift.up t, congrArg ULift.up ht⟩

set_option backward.isDefEq.respectTransparency false in
theorem smallEtaleBoundary_shortExact : (liftedBoundary i A).ShortExact := by
  have he : Sheaf.IsLocallySurjective ((liftSmallEtale X).map (smallEtaleRestriction i A)) :=
    liftedBoundaryRestriction_locallySurjective i A
  apply ShortComplex.ShortExact.mk'
  · apply ShortComplex.exact_of_f_is_kernel
    exact KernelFork.mapIsLimit _ (kernelIsKernel (smallEtaleRestriction i A)) (liftSmallEtale X)
  · exact inferInstanceAs (Mono ((liftSmallEtale X).map (kernel.ι (smallEtaleRestriction i A))))
  · exact inferInstanceAs (Epi ((liftSmallEtale X).map (smallEtaleRestriction i A)))

abbrev smallEtaleBoundaryLongSequence (j : ℕ) :=
  Sheaf.H.longSequence (smallEtaleBoundary_shortExact i A) j (j+1) rfl

theorem smallEtaleBoundaryLongSequence_exact (j : ℕ) :
    (smallEtaleBoundaryLongSequence i A j).Exact :=
  Sheaf.H.longSequence_exact (smallEtaleBoundary_shortExact i A) j (j+1) rfl

variable (K L : Type u) [Field K] [CommRing L] [Algebra K L]
variable (ℓ n : ℕ)
local instance : TopologicalSpace (ULift.{u} (ZMod (ℓ ^ n))) := ⊥
local instance : DiscreteTopology (ULift.{u} (ZMod (ℓ ^ n))) := ⟨rfl⟩
local instance : IsTopologicalAddGroup (ULift.{u} (ZMod (ℓ ^ n))) := inferInstance

def properSmallEtaleFiniteBoundaryLES (j : ℕ) : ComposableArrows Ab.{u+1} 5 :=
  letI : IsClosedImmersion (boundaryImmersion K L) := boundaryImmersion_isClosed K L
  smallEtaleBoundaryLongSequence (boundaryImmersion K L) (ULift.{u} (ZMod (ℓ ^ n))) j

theorem properSmallEtaleFiniteBoundaryLES_exact (j : ℕ) :
    (properSmallEtaleFiniteBoundaryLES K L ℓ n j).Exact := by
  have : IsClosedImmersion (boundaryImmersion K L) := boundaryImmersion_isClosed K L
  exact smallEtaleBoundaryLongSequence_exact (boundaryImmersion K L) (ULift.{u} (ZMod (ℓ ^ n))) j

end
end OddTwin.Prop69SmallEtaleBoundaryLES
