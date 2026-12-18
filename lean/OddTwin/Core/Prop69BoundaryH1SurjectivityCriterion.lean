module
public import OddTwin.Core.Prop69BoundaryComparisonNaturality
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! The comparison on H¹ is onto precisely when all target degree-zero
sections of the injective presentation quotient can be lifted, under a
comparison of presentations with isomorphic degree-zero middle sections. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian
open OddTwin.Prop69BoundaryCohomologyComparisonMap OddTwin.Prop69BoundaryCanonicalDegreeZero
open OddTwin.Prop69BoundaryComparisonNaturality
namespace OddTwin.Prop69BoundaryH1SurjectivityCriterion
noncomputable section
universe u
variable {X : Scheme.{u}}
variable {S : ShortComplex (Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1})}
variable {T : ShortComplex (Sheaf (Scheme.ProEt.topology X) Ab.{u+1})}

theorem comparison_one_surjective_iff
    (hS : S.ShortExact) (hT : T.ShortExact) (a : S.map (inverseAb X) ⟶ T)
    [Injective S.X₂] [Injective T.X₂]
    (hm : Function.Surjective (cohomologyComparisonFromAdjoint a.τ₂ 0)) :
    Function.Surjective (cohomologyComparisonFromAdjoint a.τ₁ 1) ↔
      Function.Surjective (cohomologyComparisonFromAdjoint a.τ₃ 0) := by
  let D := unitSmall X
  let E := unitProetale X
  change Function.Surjective (cohomologyComparisonFromAdjoint a.τ₁ 1) ↔ _
  constructor
  · intro hs y
    obtain ⟨x,hx⟩ := hs (y.comp hT.extClass (show 0 + 1 = 1 from rfl))
    obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₁ D hS x
      (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    have hc := comparison_connecting hS hT a 0 z
    rw [hz, hx] at hc
    let m := cohomologyComparisonFromAdjoint a.τ₃ 0
    have hk : (y - m z).comp hT.extClass (show 0 + 1 = 1 from rfl) = 0 := by
      change hT.extClass.postcomp E (show 0+1=1 from rfl) (y-m z) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hc
    obtain ⟨w,hw⟩ := Ext.covariant_sequence_exact₃ E hT _ (n₁ := 1) rfl hk
    obtain ⟨v,hv⟩ := hm w
    refine ⟨z + Sheaf.H.map S.g 0 v, ?_⟩
    rw [map_add]
    have hn := comparison_natural_from_adjoint S.g T.g a.τ₂ a.τ₃ a.comm₂₃.symm 0 v
    rw [hv] at hn
    rw [hn]
    change m z + w.comp (Ext.mk₀ T.g) (add_zero 0) = y
    rw [hw, add_comm, sub_add_cancel]
  · intro hs y
    obtain ⟨x,hx⟩ := Ext.covariant_sequence_exact₁ E hT y
      (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    obtain ⟨z,hz⟩ := hs x
    exact ⟨z.comp hS.extClass rfl, (comparison_connecting hS hT a 0 z).trans
      (by rw [hz, hx])⟩

end
end OddTwin.Prop69BoundaryH1SurjectivityCriterion
