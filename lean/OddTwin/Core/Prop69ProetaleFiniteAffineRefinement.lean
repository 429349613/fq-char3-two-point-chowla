module
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact

/-! A literal pro-étale covering sieve over a compact test has a finite
jointly surjective family of affine arrows belonging to the same sieve.
This is an affine refinement, not a finite étale descent assertion. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace OddTwin.Prop69ProetaleFiniteAffineRefinement
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {U : X.ProEt}
abbrev forgetScheme (X : Scheme.{u}) : X.ProEt ⥤ Scheme.{u} :=
  Scheme.ProEt.forget X ⋙ Over.forget X

def affineComponent (A : U.left.AffineCover.{0} @WeaklyEtale) (j : A.I₀) : X.ProEt :=
  let _ : WeaklyEtale (A.f j) := A.map_prop j
  Scheme.ProEt.mk (A.f j ≫ U.hom)

def affineArrow (A : U.left.AffineCover.{0} @WeaklyEtale) (j : A.I₀) :
    affineComponent A j ⟶ U :=
  MorphismProperty.Over.homMk (A.f j) rfl trivial

theorem exists_finite_affine_refinement [CompactSpace U.left]
    (S : Sieve U) (hS : S ∈ Scheme.ProEt.topology X U) :
    ∃ (A : U.left.AffineCover.{0} @WeaklyEtale), Finite A.I₀ ∧
      ∀ j : A.I₀, S (affineArrow A j) := by
  let _ : (Scheme.ProEt.precoverage X).IsStableUnderComposition := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  let _ : (Scheme.ProEt.precoverage X).IsStableUnderBaseChange := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  let _ : (Scheme.ProEt.precoverage X).HasIsos := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  obtain ⟨R, hR, hle⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
       (J := Scheme.ProEt.precoverage X) (S := S)).mp hS
  obtain ⟨E, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hR
  let E' : U.left.Cover Scheme.proetalePrecoverage :=
    E.map (forgetScheme X) le_rfl
  let D : U.left.Cover (Scheme.precoverage @WeaklyEtale) := E'.forgetQc
  let _ : QuasiCompactCover D.toPreZeroHypercover := inferInstanceAs
    (QuasiCompactCover E'.forgetQc.toPreZeroHypercover)
  obtain ⟨n, f, O, hO, hcov⟩ :=
    QuasiCompactCover.exists_isAffineOpen_of_isCompact D.toPreZeroHypercover
      (U := ⊤) (show IsCompact (Set.univ : Set U.left) from isCompact_univ)
  simp only [TopologicalSpace.Opens.coe_top, ← Set.univ_subset_iff, Set.subset_def,
    Set.mem_univ, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, forall_const] at hcov
  choose idx pt hpt hpt' using hcov
  let A : U.left.AffineCover.{0} @WeaklyEtale :=
    { I₀ := Fin n
      X j := Γ(_, O j)
      f j := (hO j).fromSpec ≫ D.f (f j)
      idx := idx
      covers x := by
        use (hO _).isoSpec.hom.base ⟨pt x, hpt x⟩
        rw [← Scheme.Hom.comp_apply, ← IsAffineOpen.isoSpec_inv_ι, Category.assoc,
          Iso.hom_inv_id_assoc]
        simp [hpt']
      map_prop j := by
        let _ : WeaklyEtale (D.f (f j)) := D.map_prop _
        infer_instance }
  refine ⟨A, inferInstanceAs (Finite (Fin n)), ?_⟩
  intro j
  let a := E.f (f j)
  let W : X.ProEt := E.X (f j)
  let g : Spec (A.X j) ⟶ U.left := A.f j
  let V := affineComponent A j
  let h : V ⟶ U := affineArrow A j
  have hf : (hO j).fromSpec ≫ a.left = g := rfl
  let b : V ⟶ W := MorphismProperty.Over.homMk (hO j).fromSpec
    (by
      change (hO j).fromSpec ≫ W.hom = g ≫ U.hom
      have hw : a.left ≫ U.hom = W.hom := MorphismProperty.Over.w a
      rw [← hw, ← Category.assoc, hf]) trivial
  have hb : b ≫ a = h := MorphismProperty.Over.Hom.ext hf
  change S h
  rw [← hb]
  exact S.downward_closed (hle _ _ ⟨f j⟩) b

end
end OddTwin.Prop69ProetaleFiniteAffineRefinement
