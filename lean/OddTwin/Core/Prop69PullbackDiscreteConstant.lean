module

public import OddTwin.Core.Prop69SmallEtaleDiscreteConstant
public import OddTwin.Core.Prop69ProetaleDiscreteConstant
public import OddTwin.Core.Prop69EtaleProetaleBoundaryRestriction
public import Mathlib.CategoryTheory.Sites.Pullback

/-! Actual inverse image sends the discrete absolute coefficient sheaf of
the small étale site to the corresponding pro-étale coefficient sheaf. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69EtaleProetaleBoundaryRestriction
open OddTwin.Prop69SmallEtaleDiscreteConstant OddTwin.Prop69ProetaleDiscreteConstant

namespace OddTwin.Prop69PullbackDiscreteConstant

noncomputable section
universe u

variable (X : Scheme.{u})

abbrev sitePush :=
  (siteInclusion X).sheafPushforwardContinuous Ab.{u+1}
    (Scheme.smallEtaleTopology X) (Scheme.ProEt.topology X)

abbrev sitePull :=
  (siteInclusion X).sheafPullback Ab.{u+1}
    (Scheme.smallEtaleTopology X) (Scheme.ProEt.topology X)

def sitePullAdj : sitePull X ⊣ sitePush X :=
  (siteInclusion X).sheafAdjunctionContinuous Ab.{u+1}
    (Scheme.smallEtaleTopology X) (Scheme.ProEt.topology X)

def pushSectionsIso (U : X.Etale) :
    sitePush X ⋙ (sheafSections (Scheme.smallEtaleTopology X) Ab.{u+1}).obj (op U) ≅
      (sheafSections (Scheme.ProEt.topology X) Ab.{u+1}).obj
        (op ((siteInclusion X).obj U)) := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

def pullCommuteConstant :
    constantSheaf (Scheme.smallEtaleTopology X) Ab.{u+1} ⋙ sitePull X ≅
      constantSheaf (Scheme.ProEt.topology X) Ab.{u+1} := by
  let U : X.Etale := ⊤_ X.Etale
  have hU : IsTerminal U := terminalIsTerminal
  have hV : IsTerminal ((siteInclusion X).obj U) := IsTerminal.isTerminalObj _ _ hU
  let a := (constantSheafAdj (Scheme.smallEtaleTopology X) Ab.{u+1} hU).comp (sitePullAdj X)
  exact (a.ofNatIsoRight (pushSectionsIso X U)).leftAdjointUniq
    (constantSheafAdj (Scheme.ProEt.topology X) Ab.{u+1} hV)

variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A]

def pullEtaleDiscreteAbsoluteIso :
    (sitePull X).obj (Prop69SmallEtaleDiscreteConstant.liftedAbsolute X A) ≅
      Prop69ProetaleDiscreteConstant.liftedAbsolute X A :=
  (sitePull X).mapIso (smallEtaleDiscreteConstantIso X A).symm ≪≫
    (pullCommuteConstant X).app _ ≪≫ proetaleDiscreteConstantIso X A

end
end OddTwin.Prop69PullbackDiscreteConstant
