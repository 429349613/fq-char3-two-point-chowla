module

public import OddTwin.Core.Prop69DiscreteBoundaryLocalLifts
public import Mathlib.AlgebraicGeometry.Restrict

/-! Actual Zariski open covers of a weakly étale test give covers in the
small pro-étale site. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace OddTwin.Prop69ProetaleOpenCovers

noncomputable section
universe u v

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (V : X.ProEt)

def openTest (W : V.left.Opens) : X.ProEt :=
  Scheme.ProEt.mk (W.ι ≫ V.hom)

def openTestHom (W : V.left.Opens) : openTest V W ⟶ V :=
  MorphismProperty.Over.homMk W.ι (by rfl) trivial

theorem openTests_cover {ι : Type v} (W : ι → V.left.Opens)
    (hW : ∀ x : V.left, ∃ j, x ∈ W j) :
    Sieve.generate (Presieve.ofArrows (fun j => openTest V (W j))
      (fun j => openTestHom V (W j))) ∈ Scheme.ProEt.topology X V := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  change Presieve.ofArrows (fun j => (W j).toScheme) (fun j => (W j).ι) ∈
    Scheme.proetalePrecoverage V.left
  have hr : ∀ x : V.left, ∃ j, x ∈ Set.range (W j).ι := by
    intro x
    obtain ⟨j,hj⟩ := hW x
    exact ⟨j, ⟨⟨x,hj⟩,rfl⟩⟩
  exact ⟨Scheme.zariskiPrecoverage_le_qcPrecoverage _
      ((Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).2
        ⟨hr,fun _ => inferInstance⟩),
    (Scheme.ofArrows_mem_precoverage_iff @WeaklyEtale).2
      ⟨hr,fun _ => inferInstance⟩⟩

end
end OddTwin.Prop69ProetaleOpenCovers
