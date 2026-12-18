module
public import OddTwin.Core.Prop69PullbackDiscreteConstant
public import OddTwin.Core.ExtOneAdjointUnit
public import OddTwin.Core.Prop69BoundaryCohomologyComparisonMap
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian
open OddTwin.Prop69EtaleProetaleBoundaryRestriction OddTwin.Prop69PullbackDiscreteConstant
open OddTwin.Prop69SmallEtaleDiscreteConstant OddTwin.Prop69ProetaleDiscreteConstant
namespace OddTwin.Prop69CanonicalDiscretePullback
noncomputable section
universe u
variable (X : Scheme.{u})
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A]

abbrev etaleAbsolute := Prop69SmallEtaleDiscreteConstant.liftedAbsolute X A

abbrev proetaleAbsolute := Prop69ProetaleDiscreteConstant.liftedAbsolute X A

def absoluteRestriction :
    (sitePush X).obj (proetaleAbsolute X A) ≅ etaleAbsolute X A :=
  eqToIso (by rfl)

section Helper
variable {C D : Type*} [Category* C] [Category* D] (J : GrothendieckTopology C)
  [HasWeakSheafify J D] {T : C} (hT : IsTerminal T) {B : D} {F : Sheaf J D}
  (t : (Functor.const Cᵒᵖ).obj B ⟶ F.obj)

private theorem constantAdj_map :
    (constantSheafAdj J D hT).homEquiv B F
      ((presheafToSheaf J D).map t ≫ (sheafificationAdjunction J D).counit.app F) =
    t.app (op T) := by
  have h : (sheafificationAdjunction J D).homEquiv _ F
      ((presheafToSheaf J D).map t ≫ (sheafificationAdjunction J D).counit.app F) = t := by
    let a := sheafificationAdjunction J D
    have hc : a.homEquiv F.obj F (a.counit.app F) = 𝟙 F.obj := by
      apply (a.homEquiv F.obj F).symm.injective
      rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
      simp
    exact ((a.homEquiv_naturality_left t (a.counit.app F)).trans
      (show t ≫ a.homEquiv F.obj F (a.counit.app F) = t by rw [hc, Category.comp_id]))
  rw [constantSheafAdj, Adjunction.comp_homEquiv, Equiv.trans_apply, h]
  rw [Adjunction.homEquiv_unit]
  change 𝟙 _ ≫ t.app (op T) = _
  exact Category.id_comp _
end Helper

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem actualAbsoluteAdjoint :
    IsIso (((sitePullAdj X).homEquiv (etaleAbsolute X A) (proetaleAbsolute X A)).symm
      (absoluteRestriction X A).inv) := by
  let U : X.Etale := ⊤_ X.Etale
  let V := (siteInclusion X).obj U
  have hU : IsTerminal U := terminalIsTerminal
  have hV : IsTerminal V := IsTerminal.isTerminalObj _ _ hU
  let E := constantSheafAdj (Scheme.smallEtaleTopology X) Ab.{u+1} hU
  let P := constantSheafAdj (Scheme.ProEt.topology X) Ab.{u+1} hV
  let Z := AddCommGrpCat.of (ULift.{u+1} A)
  let e := smallEtaleDiscreteConstantIso X A
  let p := proetaleDiscreteConstantIso X A
  let d := (E.comp (sitePullAdj X)).ofNatIsoRight (pushSectionsIso X U)
  let k := d.leftAdjointUniq P
  let g : (sitePull X).obj (etaleAbsolute X A) ≅ proetaleAbsolute X A :=
    (sitePull X).mapIso e.symm ≪≫ k.app Z ≪≫ p
  suffices hh : (sitePullAdj X).homEquiv _ _ g.hom = (absoluteRestriction X A).inv by
    rw [← hh, Equiv.symm_apply_apply]
    infer_instance
  have he : (E.homEquiv Z (etaleAbsolute X A) e.hom) =
      P.homEquiv Z (proetaleAbsolute X A) p.hom := by
    dsimp only [E, P, e, p, smallEtaleDiscreteConstantIso, proetaleDiscreteConstantIso,
      Iso.trans_hom, asIso_hom]
    rw [constantAdj_map, constantAdj_map]
    rfl
  apply (cancel_epi e.hom).mp
  rw [← (sitePullAdj X).homEquiv_naturality_left]
  have hl : (sitePull X).map e.hom ≫ g.hom = k.hom.app Z ≫ p.hom := by
    change (sitePull X).map e.hom ≫ (((sitePull X).map e.inv ≫ k.hom.app Z) ≫ p.hom) = _
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      (sitePull X).map_id _, Category.id_comp]
  rw [hl]
  apply (E.homEquiv _ _).injective
  have hk : d.homEquiv _ _ (k.hom.app Z ≫ p.hom) = P.homEquiv Z (proetaleAbsolute X A) p.hom := by
    rw [d.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app d P,
      Adjunction.homEquiv_unit]
  have hi : (pushSectionsIso X U).hom.app (proetaleAbsolute X A) = 𝟙 _ := rfl
  rw [E.homEquiv_naturality_right]
  have hh : E.homEquiv Z ((sitePush X).obj (proetaleAbsolute X A))
      (e.hom ≫ (absoluteRestriction X A).inv) = E.homEquiv Z (etaleAbsolute X A) e.hom := by
    change E.homEquiv Z (etaleAbsolute X A) (e.hom ≫ 𝟙 _) = _
    rw [Category.comp_id]
  rw [← E.homEquiv_naturality_right, hh, he]
  change ((E.comp (sitePullAdj X)).ofNatIsoRight (pushSectionsIso X U)).homEquiv Z
      (proetaleAbsolute X A) (k.hom.app Z ≫ p.hom) = _ at hk
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv,
    Equiv.trans_apply, hi] at hk
  exact (Category.comp_id _).symm.trans hk

theorem actualAbsoluteUnit :
    IsIso ((sitePullAdj X).unit.app (etaleAbsolute X A)) := by
  let a := sitePullAdj X
  let b := (absoluteRestriction X A).inv
  let f := (a.homEquiv (etaleAbsolute X A) (proetaleAbsolute X A)).symm b
  have hf : IsIso f := actualAbsoluteAdjoint X A
  have hb : a.homEquiv _ _ f = b := Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at hb
  have hh : a.unit.app (etaleAbsolute X A) = b ≫ inv ((sitePush X).map f) := by
    rw [← hb, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change IsIso (a.unit.app (etaleAbsolute X A))
  rw [hh]
  infer_instance

open OddTwin.Prop69BoundaryCohomologyComparisonMap

theorem actualAbsoluteH1_injective :
    Function.Injective (cohomologyComparison (absoluteRestriction X A).inv 1) := by
  let F := etaleAbsolute X A
  let G := proetaleAbsolute X A
  let a := (inverseAbAdj X)
  let b : F ⟶ (directAb X).obj G := (absoluteRestriction X A).inv
  let f := (a.homEquiv _ _).symm b
  have : IsIso f := actualAbsoluteAdjoint X A
  have : IsIso (a.unit.app F) := actualAbsoluteUnit X A
  let g := ((inverseAbConstant X).inv.app (AddCommGrpCat.of (ULift ℤ)))
  have h₁ : Function.Injective ((Ext.mk₀ g).precomp ((inverseAb X).obj F) (zero_add 1)) := by
    intro x y hxy
    change (Ext.mk₀ g).comp x (zero_add 1) = (Ext.mk₀ g).comp y (zero_add 1) at hxy
    have h := congrArg (fun z => (Ext.mk₀ (inv g)).comp z (zero_add 1)) hxy
    simpa only [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp] using h
  have h₂ : Function.Injective ((Ext.mk₀ f).postcomp ((constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift ℤ))) (add_zero 1)) := by
    intro x y hxy
    change x.comp (Ext.mk₀ f) (add_zero 1) = y.comp (Ext.mk₀ f) (add_zero 1) at hxy
    have h := congrArg (fun z => z.comp (Ext.mk₀ (inv f)) (add_zero 1)) hxy
    simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      IsIso.hom_inv_id, Ext.comp_mk₀_id] using h
  exact h₂.comp (h₁.comp (OddTwin.ExtOneAdjointUnit.mapExtOne_injective_of_isIso_unit a _ _))

end
end OddTwin.Prop69CanonicalDiscretePullback
