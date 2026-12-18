module
public import OddTwin.Core.Prop69ProetaleFiniteAffineRefinement
public import Mathlib.AlgebraicGeometry.Cover.Sigma
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! Gluing ordinary sheaf sections over the disjoint affine components
of a finite pro-étale cover. The resulting weakly étale source is the
spectrum of a finite product ring, and remains a genuine cover.
This is not an étale descent statement. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace OddTwin.Prop69ProetaleAffineLiftAmalgamation
noncomputable section
universe u w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OddTwin.Prop69ProetaleFiniteAffineRefinement

variable {X : Scheme.{u}} {U : X.ProEt}
variable (A : U.left.AffineCover.{0} @WeaklyEtale)

abbrev components : A.I₀ → Scheme.{u} := fun j => Spec (A.X j)
abbrev totalArrowScheme : (∐ components A) ⟶ U.left := Sigma.desc A.f

instance : WeaklyEtale (totalArrowScheme A) :=
  IsZariskiLocalAtSource.sigmaDesc A.map_prop

def totalTest : X.ProEt := Scheme.ProEt.mk (totalArrowScheme A ≫ U.hom)

def totalArrow : totalTest A ⟶ U :=
  MorphismProperty.Over.homMk (totalArrowScheme A) rfl trivial

def componentι (j : A.I₀) : affineComponent A j ⟶ totalTest A :=
  MorphismProperty.Over.homMk (Sigma.ι (components A) j)
    (by simp [totalTest, affineComponent, ← Category.assoc]) trivial

@[simp, reassoc] theorem componentι_totalArrow (j : A.I₀) :
    componentι A j ≫ totalArrow A = affineArrow A j := by
  apply MorphismProperty.Over.Hom.ext
  exact Sigma.ι_comp_desc _ _

theorem totalArrow_surjective : Surjective (totalArrow A).left := by
  refine ⟨fun x => ?_⟩
  obtain ⟨y,hy⟩ := A.covers x
  refine ⟨Sigma.ι (components A) (A.idx x) y, ?_⟩
  change Sigma.desc A.f (Sigma.ι (components A) (A.idx x) y) = x
  rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  exact hy

instance [Finite A.I₀] : IsAffine (totalTest A).left := by
  change IsAffine (∐ components A)
  let _ (j : A.I₀) : IsAffine (components A j) := inferInstanceAs (IsAffine (Spec (A.X j)))
  infer_instance

theorem componentι_cover :
    Sieve.generate (Presieve.ofArrows (affineComponent A) (componentι A)) ∈
      Scheme.ProEt.topology X (totalTest A) := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  change Presieve.ofArrows (components A) (fun j => Sigma.ι (components A) j) ∈
    Scheme.proetalePrecoverage (∐ components A)
  have hc : ∀ x : (∐ components A : Scheme), ∃ j, x ∈ Set.range (Sigma.ι (components A) j) := by
    intro x
    obtain ⟨j,y,h⟩ := (sigmaOpenCover (components A)).exists_eq x
    exact ⟨j,y,h⟩
  exact ⟨Scheme.zariskiPrecoverage_le_qcPrecoverage _
      ((Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).2
        ⟨hc,fun _ => inferInstance⟩),
    (Scheme.ofArrows_mem_precoverage_iff @WeaklyEtale).2
      ⟨hc,fun _ => inferInstance⟩⟩

variable {P : X.ProEtᵒᵖ ⥤ Type w}
variable (hP : Presieve.IsSheaf (Scheme.ProEt.topology X) P)
include hP

theorem empty_sections_subsingleton (V : X.ProEt) [IsEmpty V.left] :
    Subsingleton (P.obj (op V)) := by
  have hs : Presieve.IsSheafFor P (⊥ : Presieve V) :=
    hP.isSheafFor _ (by simpa using (Scheme.ProEt.bot_mem_topology V))
  constructor
  intro a b
  exact hs.isSeparatedFor (fun _ _ h => False.elim h) a b
    (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)

theorem total_sections_exists
    (s : ∀ j : A.I₀, P.obj (op (affineComponent A j))) :
    ∃ t : P.obj (op (totalTest A)), ∀ j, P.map (componentι A j).op t = s j := by
  have hs : Presieve.IsSheafFor P (Presieve.ofArrows (affineComponent A) (componentι A)) :=
    hP.isSheafFor _ (componentι_cover A)
  rw [Presieve.isSheafFor_arrows_iff] at hs
  obtain ⟨t,ht,_⟩ := hs s (by
    intro i j Z a b h
    by_cases hij : i = j
    · subst j
      have he : a = b := by
        apply MorphismProperty.Over.Hom.ext
        apply (cancel_mono (Sigma.ι (components A) i)).mp
        exact congrArg (fun k => k.left) h
      rw [he]
    · let _ : IsEmpty Z.left := isEmpty_of_commSq_sigmaι_of_ne
        (g := components A) ⟨congrArg (fun k => k.left) h⟩ hij
      exact (empty_sections_subsingleton hP Z).elim _ _)
  exact ⟨t,ht⟩

omit hP in
theorem total_sections_ext {Q : X.ProEtᵒᵖ ⥤ Type w}
    (hQ : Presieve.IsSheaf (Scheme.ProEt.topology X) Q)
    {x y : Q.obj (op (totalTest A))}
    (h : ∀ j, Q.map (componentι A j).op x = Q.map (componentι A j).op y) : x = y := by
  have hs : Presieve.IsSheafFor Q (Presieve.ofArrows (affineComponent A) (componentι A)) :=
    hQ.isSheafFor _ (componentι_cover A)
  rw [Presieve.isSheafFor_arrows_iff] at hs
  obtain ⟨t,_,ht⟩ := hs _ (Presieve.Arrows.toCompatible Q (componentι A) x).property
  exact (ht x (fun _ => rfl)).trans (ht y (fun j => (h j).symm)).symm

omit hP in
/-- A locally liftable section over an affine test lifts over a *single*
surjective weakly étale affine test. In particular this does not assert
that the single arrow is étale. -/
theorem exists_affine_proetale_lift [IsAffine U.left]
    {Q : X.ProEtᵒᵖ ⥤ Type w}
    (hP' : Presieve.IsSheaf (Scheme.ProEt.topology X) P)
    (hQ : Presieve.IsSheaf (Scheme.ProEt.topology X) Q)
    (τ : P ⟶ Q) (s : Q.obj (op U))
    (hs : Presheaf.imageSieve τ s ∈ Scheme.ProEt.topology X U) :
    ∃ (V : X.ProEt) (f : V ⟶ U),
      IsAffine V.left ∧ WeaklyEtale f.left ∧ Surjective f.left ∧
      QuasiCompact f.left ∧ (Presheaf.imageSieve τ s) f := by
  obtain ⟨B,hB,hf⟩ := exists_finite_affine_refinement (Presheaf.imageSieve τ s) hs
  let _ : Finite B.I₀ := hB
  choose z hz using hf
  obtain ⟨t,ht⟩ := total_sections_exists B hP' z
  refine ⟨totalTest B,totalArrow B,inferInstance, ?_, totalArrow_surjective B, ?_, t, ?_⟩
  · exact inferInstanceAs (WeaklyEtale (totalArrowScheme B))
  · exact inferInstanceAs (QuasiCompact (totalArrowScheme B))
  · change τ.app _ t = Q.map (totalArrow B).op s
    refine total_sections_ext B hQ (x := τ.app _ t) (y := Q.map (totalArrow B).op s) ?_
    intro j
    have hn := NatTrans.naturality_apply τ (componentι B j).op t
    change τ.app _ (P.map (componentι B j).op t) =
      Q.map (componentι B j).op (τ.app _ t) at hn
    rw [← hn, ht, hz, ← ConcreteCategory.comp_apply, ← Q.map_comp, ← op_comp,
      componentι_totalArrow]

end
end OddTwin.Prop69ProetaleAffineLiftAmalgamation
