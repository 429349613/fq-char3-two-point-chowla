module

public import OddTwin.Core.Prop69BoundaryRestrictionEpi
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Category.Grp.Ulift

/-! The corresponding discrete coefficient boundary sequence on the actual
small étale site. This first supplies the sheaf and its local exactness,
without identifying higher cohomology across the two sites. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Opposite
open OddTwin.Prop69DeckSheaf OddTwin.Prop69DiscreteBoundaryLocalLifts

namespace OddTwin.Prop69SmallEtaleBoundarySequence

noncomputable section
universe u v

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev smallEtaleTest (X : Scheme.{u}) : X.Etale ⥤ Scheme.{u} :=
  Scheme.Etale.forget X ⋙ Over.forget X

def smallEtaleAbsolute : Sheaf (Scheme.smallEtaleTopology X) Ab.{u} :=
  letI := smallForget_continuous X
  letI : (smallEtaleTest X).IsContinuous (Scheme.smallEtaleTopology X) Scheme.etaleTopology :=
    Functor.isContinuous_comp (Scheme.Etale.forget X) (Over.forget X)
      (Scheme.smallEtaleTopology X) (Scheme.etaleTopology.over X) Scheme.etaleTopology
  ((smallEtaleTest X).sheafPushforwardContinuous _ _ _).obj
    ⟨continuousMapPresheafAb A, .of_le etale_le_fpqc
      (isSheaf_fpqcTopology_continuousMapPresheafAb A)⟩

def smallEtaleBoundary : Sheaf (Scheme.smallEtaleTopology X) Ab.{u} :=
  letI := coverTest_continuous i
  ((coverTest i).sheafPushforwardContinuous _ _ _).obj
    ⟨continuousMapPresheafAb A, .of_le etale_le_fpqc
      (isSheaf_fpqcTopology_continuousMapPresheafAb A)⟩

set_option backward.isDefEq.respectTransparency false in
def smallEtaleBoundaryToTest : coverTest i ⟶ smallEtaleTest X where
  app U := pullback.fst U.hom i
  naturality {U V} a := by
    have h : a.left ≫ V.hom = U.hom := Over.w ((Scheme.Etale.forget X).map a)
    let g : pullback U.hom i ⟶ pullback V.hom i :=
      pullback.lift (pullback.fst U.hom i ≫ a.left) (pullback.snd U.hom i)
        (by rw [Category.assoc,h,pullback.condition])
    change g ≫ pullback.fst V.hom i = pullback.fst U.hom i ≫ a.left
    simp [g]

def smallEtaleRestriction : smallEtaleAbsolute (X := X) A ⟶ smallEtaleBoundary i A :=
  ⟨Functor.whiskerRight (NatTrans.op (smallEtaleBoundaryToTest i))
    (continuousMapPresheafAb A)⟩

def smallEtaleZeroBoundary : Sheaf (Scheme.smallEtaleTopology X) Ab.{u} :=
  kernel (smallEtaleRestriction i A)

set_option backward.isDefEq.respectTransparency.types false in
def openEtaleTest (V : X.Etale) (W : V.left.Opens) : X.Etale :=
  MorphismProperty.Over.mk _ (W.ι ≫ V.hom) (by infer_instance)

def openEtaleTestHom (V : X.Etale) (W : V.left.Opens) : openEtaleTest V W ⟶ V :=
  MorphismProperty.Over.homMk W.ι (by rfl) trivial

theorem openEtaleTests_cover (V : X.Etale) {J : Type v} (W : J → V.left.Opens)
    (hW : ∀ x : V.left, ∃ j, x ∈ W j) :
    Sieve.generate (Presieve.ofArrows (fun j => openEtaleTest V (W j))
      (fun j => openEtaleTestHom V (W j))) ∈ Scheme.smallEtaleTopology X V := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, hj⟩ := hW x
  exact Set.mem_iUnion.mpr ⟨j, ⟨⟨x, hj⟩, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem smallEtaleRestriction_locallySurjective [IsClosedImmersion i] [DiscreteTopology A] :
    Sheaf.IsLocallySurjective (smallEtaleRestriction i A) := by
  constructor
  intro V g
  let G : C((pullback V.hom i : Scheme),A) := g
  choose W hWo hWx c hc using (fun x => closedEmbedding_local_const
    (pullback.fst V.hom i) (pullback.fst V.hom i).isClosedEmbedding G x)
  let ω (x : V.left) : V.left.Opens := ⟨W x,hWo x⟩
  have hcov : ∀ x : V.left, ∃ j, x ∈ ω j := fun x => ⟨x,hWx x⟩
  apply (Scheme.smallEtaleTopology X).superset_covering ?_ (openEtaleTests_cover V ω hcov)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro T f ⟨j⟩
  let f := openEtaleTestHom V (ω j)
  let U := openEtaleTest V (ω j)
  let t : C(U.left,A) := ⟨fun _ => c j,continuous_const⟩
  refine ⟨t, ?_⟩
  change t.comp (pullback.fst U.hom i).base.hom = G.comp ((coverTest i).map f).base.hom
  apply ContinuousMap.ext
  intro z
  change c j = G (((coverTest i).map f) z)
  apply Eq.symm
  apply hc j
  have he := (smallEtaleBoundaryToTest i).naturality f
  change ((coverTest i).map f) ≫ pullback.fst V.hom i =
    pullback.fst U.hom i ≫ (ω j).ι at he
  have hz := congrArg (fun m : pullback U.hom i ⟶ V.left => m z) he
  change pullback.fst V.hom i (((coverTest i).map f) z) =
    (ω j).ι (pullback.fst U.hom i z) at hz
  rw [hz]
  exact (pullback.fst U.hom i z).2

theorem smallEtaleRestriction_epi [IsClosedImmersion i] [DiscreteTopology A] :
    Epi (smallEtaleRestriction i A) := by
  have := smallEtaleRestriction_locallySurjective i A
  infer_instance

end
end OddTwin.Prop69SmallEtaleBoundarySequence
