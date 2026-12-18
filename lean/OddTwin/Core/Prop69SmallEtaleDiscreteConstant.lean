module

public import OddTwin.Core.Prop69SmallEtaleBoundaryLES
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-! Discrete continuous functions form the actual constant abelian sheaf
on the literal small étale site. No comparison of higher cohomology follows
merely from this coefficient identification. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69SmallEtaleBoundaryLES OddTwin.Prop69SmallEtaleBoundarySequence

namespace OddTwin.Prop69SmallEtaleDiscreteConstant

noncomputable section
universe u

variable (X : Scheme.{u}) (A : Type u)
variable [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev liftedAbsolute :=
  (liftSmallEtale X).obj (smallEtaleAbsolute A)

abbrev constants : X.Etaleᵒᵖ ⥤ Ab.{u+1} :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift.{u+1} A))

def constantToAbsolute : constants X A ⟶ (liftedAbsolute X A).obj where
  app U := AddCommGrpCat.ofHom
    { toFun a := ULift.up (⟨fun _ => a.down, continuous_const⟩ : C(U.unop.left,A))
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality := by intros; rfl

theorem constantToAbsolute_locallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (constantToAbsolute X A) := by
  constructor
  intro U a a' h
  by_cases hU : Nonempty U.unop.left
  · obtain ⟨x⟩ := hU
    have h₁ : a = a' := by
      apply ULift.ext
      exact congrArg (fun f : ULift.{u+1} C(U.unop.left,A) => f.down x) h
    rw [h₁, Presheaf.equalizerSieve_self_eq_top]
    exact (Scheme.smallEtaleTopology X).top_mem _
  · have : IsEmpty U.unop.left := not_nonempty_iff.mp hU
    have hcov : ∀ x : U.unop.left, ∃ j : Empty, x ∈ (fun _ => (⊤ : U.unop.left.Opens)) j :=
      fun x => isEmptyElim x
    apply (Scheme.smallEtaleTopology X).superset_covering ?_ (openEtaleTests_cover U.unop _ hcov)
    apply (Sieve.generate_le_iff _ _).mpr
    rintro V f ⟨j⟩
    exact isEmptyElim j

variable [DiscreteTopology A]

theorem constantToAbsolute_locallySurjective :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (constantToAbsolute X A) := by
  constructor
  intro V s
  let f : C(V.left,A) := s.down
  let ω (x : V.left) : V.left.Opens :=
    ⟨f ⁻¹' {f x},(isOpen_discrete _).preimage f.continuous⟩
  have hcov (x : V.left) : ∃ j, x ∈ ω j := ⟨x, rfl⟩
  apply (Scheme.smallEtaleTopology X).superset_covering ?_ (openEtaleTests_cover V ω hcov)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro W g ⟨j⟩
  refine ⟨ULift.up (f j), ?_⟩
  apply ULift.ext
  apply ContinuousMap.ext
  intro z
  exact z.2.symm

def smallEtaleDiscreteConstantIso :
    (constantSheaf (Scheme.smallEtaleTopology X) Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} A)) ≅ liftedAbsolute X A := by
  have := constantToAbsolute_locallyInjective X A
  have := constantToAbsolute_locallySurjective X A
  have hw := (Scheme.smallEtaleTopology X).W_of_isLocallyBijective (constantToAbsolute X A)
  have hm : IsIso ((presheafToSheaf (Scheme.smallEtaleTopology X) Ab.{u+1}).map
      (constantToAbsolute X A)) := by
    rwa [GrothendieckTopology.W_iff] at hw
  exact asIso ((presheafToSheaf _ _).map (constantToAbsolute X A)) ≪≫
    asIso ((sheafificationAdjunction (Scheme.smallEtaleTopology X) Ab.{u+1}).counit.app
      (liftedAbsolute X A))

end
end OddTwin.Prop69SmallEtaleDiscreteConstant
