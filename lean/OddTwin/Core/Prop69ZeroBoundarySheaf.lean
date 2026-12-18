module

public import OddTwin.Core.Prop69IntegralEllAdicSign
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The genuine boundary-zero kernel on a pro-étale site. For discrete
coefficients its sections vanish on an open neighborhood of the
boundary. No compactification or comparison with classical (j_!)
is claimed here. -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69IntegralEllAdicSign

namespace OddTwin.Prop69ZeroBoundarySheaf

noncomputable section
universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev baseTest (X : Scheme.{u}) : X.ProEt ⥤ Scheme.{u} :=
  Scheme.ProEt.forget X ⋙ Over.forget X

def absoluteSections (X : Scheme.{u}) : Sheaf (Scheme.ProEt.topology X) Ab.{u} :=
  ((baseTest X).sheafPushforwardContinuous _ _ _).obj
    ⟨continuousMapPresheafAb A, .of_le Scheme.proetaleTopology_le_fpqcTopology
      (isSheaf_fpqcTopology_continuousMapPresheafAb A)⟩

def boundarySections : Sheaf (Scheme.ProEt.topology X) Ab.{u} :=
  let := proCoverTest_continuous i
  ((proCoverTest i).sheafPushforwardContinuous _ _ _).obj
    ⟨continuousMapPresheafAb A, .of_le Scheme.proetaleTopology_le_fpqcTopology
      (isSheaf_fpqcTopology_continuousMapPresheafAb A)⟩

set_option backward.isDefEq.respectTransparency false in
def boundaryTestToBase : proCoverTest i ⟶ baseTest X where
  app U := pullback.fst U.hom i
  naturality {U V} a := by
    have h : a.left ≫ V.hom = U.hom := Over.w ((Scheme.ProEt.forget X).map a)
    let g : pullback U.hom i ⟶ pullback V.hom i :=
      pullback.lift (pullback.fst U.hom i ≫ a.left) (pullback.snd U.hom i)
        (by rw [Category.assoc,h,pullback.condition])
    change g ≫ pullback.fst V.hom i = pullback.fst U.hom i ≫ a.left
    simp [g]

/-- Restriction to the actual base-changed boundary inside each test. -/
def restrictBoundary : absoluteSections A X ⟶ boundarySections i A :=
  ⟨Functor.whiskerRight (NatTrans.op (boundaryTestToBase i)) (continuousMapPresheafAb A)⟩

/-- The sheaf kernel imposing vanishing along that boundary. -/
def zeroBoundary : Sheaf (Scheme.ProEt.topology X) Ab.{u} :=
  kernel (restrictBoundary i A)

abbrev evalAt (U : X.ProEt) : Sheaf (Scheme.ProEt.topology X) Ab.{u} ⥤ Ab.{u} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)

instance (U : X.ProEt) : PreservesFiniteLimits (evalAt U) := by
  unfold evalAt
  infer_instance

/-- Functions in the ordinary abelian-group kernel actually vanish
on every point of the literal pulled-back boundary. -/
theorem kernel_vanishes (U : X.ProEt)
    (f : ((evalAt U).map (restrictBoundary i A)).hom.ker) (p : (pullback U.hom i : Scheme)) :
    ContinuousMap.toFun (f.val : C(U.left,A)) (pullback.fst U.hom i p) = 0 := by
  have h := f.property
  change ((f.val : C(U.left,A)).comp (pullback.fst U.hom i).base.hom) = 0 at h
  exact congrArg (fun g : C((pullback U.hom i : Scheme),A) => g p) h

/-- Categorical evaluation of the kernel agrees with the concrete one. -/
def pointKernel (U : X.ProEt) :
    (zeroBoundary i A).obj.obj (op U) ≅
      AddCommGrpCat.of ((evalAt U).map (restrictBoundary i A)).hom.ker :=
  PreservesKernel.iso (evalAt U) (restrictBoundary i A) ≪≫
    AddCommGrpCat.kernelIsoKer _

/-- For discrete coefficients the zero locus is an open neighborhood
of the actual boundary image. -/
theorem kernel_zero_open [DiscreteTopology A] (U : X.ProEt)
    (f : ((evalAt U).map (restrictBoundary i A)).hom.ker) :
    ∃ W : Set U.left, IsOpen W ∧ Set.range (pullback.fst U.hom i) ⊆ W ∧
      ∀ x ∈ W, ContinuousMap.toFun (f.val : C(U.left,A)) x = 0 := by
  let F : C(U.left,A) := f.val
  refine ⟨F ⁻¹' ({0} : Set A),(isOpen_discrete _).preimage F.continuous,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact kernel_vanishes i A U f p
  · intro x hx
    exact hx

end
end OddTwin.Prop69ZeroBoundarySheaf
