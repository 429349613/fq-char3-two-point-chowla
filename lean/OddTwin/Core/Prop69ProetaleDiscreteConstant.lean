module

public import OddTwin.Core.Prop69ProetaleOpenCovers
public import OddTwin.Core.Prop69ProperCohomologySplit
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-! Discrete continuous functions form the actual constant abelian sheaf
on the literal pro-étale site. No comparison of higher cohomology follows
merely from this coefficient identification. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69ZeroBoundarySheaf OddTwin.Prop69ProetaleOpenCovers
open OddTwin.Prop69ProperCohomologySplit

namespace OddTwin.Prop69ProetaleDiscreteConstant

noncomputable section
universe u

variable (X : Scheme.{u}) (A : Type u)
variable [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev liftedAbsolute :=
  (liftAbelianSheaf X).obj (absoluteSections A X)

abbrev constants : X.ProEtᵒᵖ ⥤ Ab.{u+1} :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift.{u+1} A))

def constantToAbsolute : constants X A ⟶ (liftedAbsolute X A).obj where
  app U := AddCommGrpCat.ofHom
    { toFun a := ULift.up (⟨fun _ => a.down, continuous_const⟩ : C(U.unop.left,A))
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality := by intros; rfl

theorem constantToAbsolute_locallyInjective :
    Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) (constantToAbsolute X A) := by
  constructor
  intro U a a' h
  by_cases hU : Nonempty U.unop.left
  · obtain ⟨x⟩ := hU
    have h₁ : a = a' := by
      apply ULift.ext
      exact congrArg (fun f : ULift.{u+1} C(U.unop.left,A) => f.down x) h
    rw [h₁, Presheaf.equalizerSieve_self_eq_top]
    exact (Scheme.ProEt.topology X).top_mem _
  · have : IsEmpty U.unop.left := not_nonempty_iff.mp hU
    exact (Scheme.ProEt.topology X).superset_covering bot_le (Scheme.ProEt.bot_mem_topology U.unop)

variable [DiscreteTopology A]

theorem constantToAbsolute_locallySurjective :
    Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) (constantToAbsolute X A) := by
  constructor
  intro V s
  let f : C(V.left,A) := s.down
  let ω (x : V.left) : V.left.Opens :=
    ⟨f ⁻¹' {f x},(isOpen_discrete _).preimage f.continuous⟩
  have hcov (x : V.left) : ∃ j, x ∈ ω j := ⟨x, rfl⟩
  apply (Scheme.ProEt.topology X).superset_covering ?_ (openTests_cover V ω hcov)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro W g ⟨j⟩
  refine ⟨ULift.up (f j), ?_⟩
  apply ULift.ext
  apply ContinuousMap.ext
  intro z
  exact z.2.symm

def proetaleDiscreteConstantIso :
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} A)) ≅ liftedAbsolute X A := by
  have := constantToAbsolute_locallyInjective X A
  have := constantToAbsolute_locallySurjective X A
  have hw := (Scheme.ProEt.topology X).W_of_isLocallyBijective (constantToAbsolute X A)
  have hm : IsIso ((presheafToSheaf (Scheme.ProEt.topology X) Ab.{u+1}).map
      (constantToAbsolute X A)) := by
    rwa [GrothendieckTopology.W_iff] at hw
  exact asIso ((presheafToSheaf _ _).map (constantToAbsolute X A)) ≪≫
    asIso ((sheafificationAdjunction (Scheme.ProEt.topology X) Ab.{u+1}).counit.app
      (liftedAbsolute X A))

end
end OddTwin.Prop69ProetaleDiscreteConstant
