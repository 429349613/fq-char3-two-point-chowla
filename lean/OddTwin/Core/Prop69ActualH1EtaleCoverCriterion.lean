module
public import OddTwin.Core.Prop69ActualH1LocalLift
public import OddTwin.Core.SheafSectionImageSieve

/-! For the canonical pushed-down presentation, H¹ is onto precisely
when every terminal quotient section has a small-étale covering sieve of
local lifts through the coimage. This does not show that the sieves cover. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Abelian
open OddTwin.Prop69BoundaryCanonicalDegreeZero OddTwin.Prop69BoundaryCohomologyComparisonMap
open OddTwin.Prop69BoundaryH1CanonicalPresentation OddTwin.Prop69ActualH1LocalLift
namespace OddTwin.Prop69ActualH1EtaleCoverCriterion
noncomputable section
universe u
variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev J (X : Scheme.{u}) := Scheme.smallEtaleTopology X
abbrev T₀ (X : Scheme.{u}) := ⊤_ (X.Etale)
abbrev C₀ (i : Z ⟶ X) (A : Type u) [TopologicalSpace A] [AddCommGroup A]
    [IsTopologicalAddGroup A] := (pushCoimage (boundaryInjectivePresentation i A)).X₃
abbrev Q₀ (i : Z ⟶ X) (A : Type u) [TopologicalSpace A] [AddCommGroup A]
    [IsTopologicalAddGroup A] := (directAb X).obj (boundaryInjectivePresentation i A).X₃

def terminalHomEquiv (F : Sheaf (J X) Ab.{u+1}) :
    (unitSmall X ⟶ F) ≃ F.obj.obj (op (T₀ X)) :=
  Ext.addEquiv₀.symm.toEquiv.trans (Sheaf.H.equiv₀ F terminalIsTerminal).toEquiv

theorem terminalHomEquiv_naturality {F G : Sheaf (J X) Ab.{u+1}} (a : F ⟶ G)
    (x : unitSmall X ⟶ F) :
    terminalHomEquiv G (x ≫ a) = a.hom.app _ (terminalHomEquiv F x) := by
  have h := (Sheaf.H.equiv₀_naturality (terminalIsTerminal : IsTerminal (T₀ X)) a (Ext.mk₀ x)).symm
  simpa [terminalHomEquiv, Sheaf.H.map_apply, Ext.mk₀_comp_mk₀] using h

def quotientLiftSieve (s : (Q₀ i A).obj.obj (op (T₀ X))) : Sieve (T₀ X) :=
  Presheaf.imageSieve (boundaryQuotientComparison i A).hom s

theorem quotientLiftSieve_cover_iff (s : (Q₀ i A).obj.obj (op (T₀ X))) :
    quotientLiftSieve i A s ∈ J X (T₀ X) ↔
      ∃ z : (C₀ i A).obj.obj (op (T₀ X)), (boundaryQuotientComparison i A).hom.app _ z = s := by
  let a := boundaryQuotientComparison i A
  have : Mono a := by
    change Mono (Abelian.factorThruCoimage ((directAb X).map (boundaryInjectivePresentation i A).g))
    infer_instance
  let b := (sheafCompose (J X) (forget Ab.{u+1})).map a
  have hf (V) : Function.Injective (b.hom.app V) := by
    change Function.Injective (a.hom.app V)
    apply (AddCommGrpCat.mono_iff_injective _).mp
    exact (NatTrans.mono_iff_mono_app _).mp (Functor.map_mono (sheafToPresheaf _ _) a) _
  exact (OddTwin.SheafSectionImageSieve.lift_iff_cover (J X) b hf s).symm

theorem boundaryComparison_one_surjective_iff_etale_cover :
    Function.Surjective (boundaryComparison i A 1) ↔
      ∀ s : (Q₀ i A).obj.obj (op (T₀ X)), quotientLiftSieve i A s ∈ J X (T₀ X) := by
  rw [boundaryComparison_one_surjective_iff_lift]
  constructor
  · intro h s
    obtain ⟨x,hx⟩ := h ((terminalHomEquiv (Q₀ i A)).symm s)
    apply (quotientLiftSieve_cover_iff i A s).mpr
    refine ⟨terminalHomEquiv (C₀ i A) x, ?_⟩
    rw [← terminalHomEquiv_naturality, hx]
    exact (terminalHomEquiv (Q₀ i A)).apply_symm_apply s
  · intro h y
    obtain ⟨z,hz⟩ := (quotientLiftSieve_cover_iff i A _).mp (h (terminalHomEquiv (Q₀ i A) y))
    refine ⟨(terminalHomEquiv (C₀ i A)).symm z, (terminalHomEquiv (Q₀ i A)).injective ?_⟩
    rw [terminalHomEquiv_naturality, Equiv.apply_symm_apply, hz]

end
end OddTwin.Prop69ActualH1EtaleCoverCriterion
