module

public import OddTwin.Core.Prop69ProetaleOpenCovers
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! For discrete coefficients the actual boundary restriction on the proper
ambient site is locally surjective: a boundary section is locally constant,
and its constant value extends over the corresponding Zariski test. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Opposite
open OddTwin.Prop69IntegralEllAdicSign OddTwin.Prop69ZeroBoundarySheaf
open OddTwin.Prop69ProetaleOpenCovers OddTwin.Prop69DiscreteBoundaryLocalLifts

namespace OddTwin.Prop69BoundaryRestrictionEpi

noncomputable section
universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
variable [DiscreteTopology A]

set_option backward.isDefEq.respectTransparency false in
theorem boundaryRestriction_locallySurjective :
    Sheaf.IsLocallySurjective (restrictBoundary i A) := by
  constructor
  intro V g
  let G : C((pullback V.hom i : Scheme),A) := g
  choose W hWo hWx c hc using (fun x => proper_test_local_const i V G x)
  let ω (x : V.left) : V.left.Opens := ⟨W x,hWo x⟩
  have hcov : ∀ x : V.left, ∃ j, x ∈ ω j := fun x => ⟨x,hWx x⟩
  apply (Scheme.ProEt.topology X).superset_covering ?_ (openTests_cover V ω hcov)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro T f ⟨j⟩
  let f := openTestHom V (ω j)
  let U := openTest V (ω j)
  let t : C(U.left,A) := ⟨fun _ => c j,continuous_const⟩
  refine ⟨t, ?_⟩
  change t.comp (pullback.fst U.hom i).base.hom =
    G.comp ((proCoverTest i).map f).base.hom
  apply ContinuousMap.ext
  intro z
  change c j = G (((proCoverTest i).map f) z)
  apply Eq.symm
  apply hc j
  have he := (boundaryTestToBase i).naturality f
  change ((proCoverTest i).map f) ≫ pullback.fst V.hom i =
    pullback.fst U.hom i ≫ (ω j).ι at he
  have hz := congrArg (fun m : pullback U.hom i ⟶ V.left => m z) he
  change pullback.fst V.hom i (((proCoverTest i).map f) z) =
    (ω j).ι (pullback.fst U.hom i z) at hz
  rw [hz]
  exact (pullback.fst U.hom i z).2

theorem boundaryRestriction_epi : Epi (restrictBoundary i A) := by
  have : Sheaf.IsLocallySurjective (restrictBoundary i A) := boundaryRestriction_locallySurjective i A
  infer_instance

end
end OddTwin.Prop69BoundaryRestrictionEpi
