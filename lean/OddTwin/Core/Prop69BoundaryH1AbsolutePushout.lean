module

public import OddTwin.Core.Prop69ActualH1EtaleQuotientLift
public import OddTwin.Core.Prop69FiniteBoundaryLocalization
public import Mathlib.Algebra.Homology.ShortComplex.Pushout
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Reducing boundary lift torsors to absolute lift torsors

Push out the fixed injective presentation of the boundary-zero sheaf
along its inclusion into the absolute discrete coefficient sheaf.
The resulting presentation is an actual extension with absolute
coefficients. If its quotient sections have étale-local lifts,
one subtracts a local absolute coefficient section having the same
boundary values, which then gives a lift in the original middle
object. We do not assert that those absolute torsors descend.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69BoundaryCohomologyComparisonMap OddTwin.Prop69BoundaryH1CanonicalPresentation
open OddTwin.Prop69ActualH1EtaleQuotientLift OddTwin.Prop69ActualH1EtaleCoverCriterion
open OddTwin.Prop69FiniteBoundaryLocalization OddTwin.Prop69SmallEtaleBoundaryLES
open OddTwin.Prop69SmallEtaleBoundarySequence

namespace OddTwin.Prop69BoundaryH1AbsolutePushout

noncomputable section
universe u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

section Correction

variable {C : Type u} [Category C] (J : GrothendieckTopology C)
variable {I A P B Q : Cᵒᵖ ⥤ Ab.{w}}

/-- An absolute lift can be corrected whenever its boundary values are
locally liftable by absolute sections and its zero-boundary kernel is
the original middle object. -/
theorem imageSieve_of_local_correction (a : I ⟶ P) (b : A ⟶ P) (r : P ⟶ B)
    (q : I ⟶ Q) (t : P ⟶ Q) (h₁ : a ≫ t = q) (h₂ : b ≫ t = 0)
    (hb : Presheaf.IsLocallySurjective J (b ≫ r))
    (hk : ∀ (V : Cᵒᵖ) (x : P.obj V), r.app V x = 0 →
      ∃ y : I.obj V, a.app V y = x)
    {V : Cᵒᵖ} (s : Q.obj V) (hs : Presheaf.imageSieve t s ∈ J V.unop) :
    Presheaf.imageSieve q s ∈ J V.unop := by
  let S := Presheaf.imageSieve t s
  let T {W : C} {f : W ⟶ V.unop} (hf : S f) : Sieve W :=
    Presheaf.imageSieve (b ≫ r) (r.app (op W) hf.choose)
  have hcov : Sieve.bind S (fun _ _ h => T h) ∈ J V.unop :=
    J.bind_covering (S := S) (R := fun _ _ h => T h) hs
      (fun W _ hf => hb.imageSieve_mem (r.app (op W) hf.choose))
  refine J.superset_covering ?_ hcov
  rintro U k ⟨W, g, f, hf, ⟨z, hz⟩, rfl⟩
  let y : P.obj (op W) := hf.choose
  let d : P.obj (op U) := P.map g.op y - b.app (op U) z
  have hd : r.app (op U) d = 0 := by
    change (r.app (op U)).hom (P.map g.op y - b.app (op U) z) = 0
    rw [map_sub, NatTrans.naturality_apply]
    exact sub_eq_zero.mpr hz.symm
  obtain ⟨x, hx⟩ := hk (op U) d hd
  refine ⟨x, ?_⟩
  have hqa : q.app (op U) x = t.app (op U) (a.app (op U) x) :=
    congrArg (fun n : I ⟶ Q => n.app (op U) x) h₁.symm
  have htb : t.app (op U) (b.app (op U) z) = 0 :=
    congrArg (fun n : A ⟶ Q => n.app (op U) z) h₂
  change q.app (op U) x = Q.map (g ≫ f).op s
  rw [hqa, hx]
  change (t.app (op U)).hom (P.map g.op y - b.app (op U) z) = _
  rw [map_sub, htb, sub_zero, NatTrans.naturality_apply, op_comp,
    CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  exact congrArg (fun v => Q.map g.op v) hf.choose_spec

end Correction

section Actual

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  [DiscreteTopology A]

abbrev boundarySequenceLarge := liftedSequence i A
abbrev injectiveBoundary := boundaryInjectivePresentation i A

/-- The same pushout, viewed as an extension of the original
injective middle by the boundary coefficient quotient. -/
abbrev boundaryCorrectionSequence :=
  (boundarySequenceLarge i A).push (injectiveBoundary i A).f

/-- The original injective extension with its kernel changed to the
absolute coefficient sheaf. -/
def absolutePushout : ShortComplex (Sheaf (Scheme.ProEt.topology X) Ab.{u+1}) :=
  ShortComplex.mk
    (pushout.inl (boundarySequenceLarge i A).f (injectiveBoundary i A).f)
    (pushout.desc 0 (injectiveBoundary i A).g (by simp)) (by simp)

omit [IsClosedImmersion i] [DiscreteTopology A] in
/-- The new absolute coefficient extension is actually short exact. -/
theorem absolutePushout_shortExact : (absolutePushout i A).ShortExact := by
  let S := boundarySequenceLarge i A
  let I := injectiveBoundary i A
  let e := pushoutSymmetry S.f I.f
  have h : absolutePushout i A ≅ I.push S.f := by
    refine ShortComplex.isoMk (S₁ := absolutePushout i A) (S₂ := I.push S.f)
      (Iso.refl _) e (Iso.refl _) ?_ ?_
    · change 𝟙 _ ≫ pushout.inr I.f S.f = pushout.inl S.f I.f ≫ e.hom
      rw [Category.id_comp, inl_comp_pushoutSymmetry_hom]
    · change e.hom ≫ pushout.desc I.g 0 _ = pushout.desc 0 I.g _ ≫ 𝟙 _
      rw [Category.comp_id]
      apply pushout.hom_ext
      · rw [← Category.assoc, inl_comp_pushoutSymmetry_hom]
        simp
      · rw [← Category.assoc, inr_comp_pushoutSymmetry_hom]
        simp
  exact ShortComplex.shortExact_of_iso h.symm
    ((boundaryInjectivePresentation_exact i A).push S.f)

theorem restricted_boundary_restriction_locallySurjective :
    Sheaf.IsLocallySurjective ((directAb X).map (boundarySequenceLarge i A).g) := by
  change Sheaf.IsLocallySurjective ((liftSmallEtale X).map (smallEtaleRestriction i A))
  exact liftedBoundaryRestriction_locallySurjective i A

/-- Local lifting of the absolute pushout through étale tests suffices
for local lifting of the original boundary quotient, hence for
surjectivity of the original (H^1) comparison. -/
theorem boundaryH1_surjective_of_absolutePushout_local_lift
    (h : ∀ s : (Q₀ i A).obj.obj (op (T₀ X)),
      Presheaf.imageSieve ((directAb X).map (absolutePushout i A).g).hom s ∈
        J X (T₀ X)) :
    Function.Surjective (boundaryComparison i A 1) := by
  apply (boundaryComparison_one_surjective_iff_quotient_etale_local i A).2
  intro s
  let S := boundarySequenceLarge i A
  let I := injectiveBoundary i A
  let P := boundaryCorrectionSequence i A
  let D := directAb X
  let C := absolutePushout i A
  let j : S.X₂ ⟶ P.X₂ := pushout.inl _ _
  have h₁ : (D.map P.f).hom ≫ (D.map C.g).hom = (D.map I.g).hom := by
    have hh : P.f ≫ C.g = I.g := by
      change pushout.inr _ _ ≫ pushout.desc _ _ _ = (injectiveBoundary i A).g
      simp
    have hf : D.map P.f ≫ D.map C.g = D.map I.g := by
      rw [← CategoryTheory.Functor.map_comp, hh]
    exact congrArg (fun k => k.hom) hf
  have h₂ : (D.map j).hom ≫ (D.map C.g).hom = 0 := by
    have hh : j ≫ C.g = 0 := by
      change pushout.inl _ _ ≫ pushout.desc _ _ _ = _
      simp
    have hf : D.map j ≫ D.map C.g = 0 := by
      rw [← CategoryTheory.Functor.map_comp, hh, CategoryTheory.Functor.map_zero]
    exact congrArg (fun k => k.hom) hf
  have hr : (D.map j).hom ≫ (D.map P.g).hom = (D.map S.g).hom := by
    have hh : j ≫ P.g = S.g := by
      change pushout.inl _ _ ≫ pushout.desc _ _ _ = (boundarySequenceLarge i A).g
      simp
    have hf : D.map j ≫ D.map P.g = D.map S.g := by
      rw [← CategoryTheory.Functor.map_comp, hh]
    exact congrArg (fun k => k.hom) hf
  have hb : Presheaf.IsLocallySurjective (J X) ((D.map j).hom ≫ (D.map P.g).hom) := by
    rw [hr]
    exact restricted_boundary_restriction_locallySurjective i A
  have hP : P.ShortExact := (liftedSequence_shortExact i A).push I.f
  have hk (V : X.Etaleᵒᵖ) (x : (D.obj P.X₂).obj.obj V)
      (hx : (D.map P.g).hom.app V x = 0) :
      ∃ y : (D.obj I.X₂).obj.obj V, (D.map P.f).hom.app V y = x := by
    let F := D ⋙ sheafToPresheaf (J X) Ab.{u+1} ⋙ (evaluation _ _).obj V
    have hF : (P.map F).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ hP.fIsKernel F)
    exact (ShortComplex.ab_exact_iff _).mp hF x hx
  exact imageSieve_of_local_correction (J X) _ _ _ _ _ h₁ h₂ hb hk s (h s)

end Actual
end
end OddTwin.Prop69BoundaryH1AbsolutePushout
