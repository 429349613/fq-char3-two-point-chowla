module

public import OddTwin.Core.Prop69AffineProjectiveClosure
public import OddTwin.Core.Prop69PositiveMarkEtaleSite

/-!
# Extending an affine involution to the proper model

A finite collection of generators may be enlarged by its image under
the involution. The degree filtration of their span is then stable, so
the involution acts on Proj and on its reduced closed complement.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped DirectSum

namespace OddTwin.Prop69AffineProjectiveClosure

noncomputable section

universe u
variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
variable (W : Submodule K A) (σ : A →ₐ[K] A)

section Extend

variable (hσ : ∀ a ∈ W, σ a ∈ W)

include hσ in
theorem maps_power (n : ℕ) {x : A} (hx : x ∈ W ^ n) : σ x ∈ W ^ n := by
  have hs : Submodule.map σ.toLinearMap W ≤ W := by
    rintro _ ⟨a,ha,rfl⟩
    exact hσ a ha
  have h := Submodule.mem_map_of_mem (f := σ.toLinearMap) hx
  rw [Submodule.map_pow] at h
  exact pow_le_pow_left' hs n h

def coefficientAction (n : ℕ) : (W ^ n : Submodule K A) →+ (W ^ n : Submodule K A) :=
  ((σ.toLinearMap.comp (W ^ n : Submodule K A).subtype).codRestrict
    (W ^ n) (fun a => maps_power W σ hσ n a.property)).toAddMonoidHom

@[simp] theorem coefficientAction_val (n : ℕ) (a : (W ^ n : Submodule K A)) :
    (coefficientAction W σ hσ n a : A) = σ a := rfl

/-- Extension of the algebra endomorphism degree by degree. -/
def extensionRingHom : Homogenized W →+* Homogenized W :=
  DirectSum.toSemiring (A := fun n : ℕ => ↥(W ^ n : Submodule K A))
    (fun n => (DirectSum.of _ n).comp (coefficientAction W σ hσ n))
    (by
      change DirectSum.of _ 0 _ = DirectSum.of _ 0 _
      congr 1
      apply Subtype.ext
      exact map_one σ)
    (by
      intro i j a b
      simp only [AddMonoidHom.comp_apply]
      rw [DirectSum.of_mul_of (A := fun n : ℕ => ↥(W ^ n : Submodule K A))]
      congr 1
      apply Subtype.ext
      exact map_mul σ (a : A) (b : A))

@[simp] theorem extensionRingHom_of (n : ℕ) (x : (W ^ n : Submodule K A)) :
    extensionRingHom W σ hσ (DirectSum.of _ n x) =
      DirectSum.of _ n (coefficientAction W σ hσ n x) := by
  rw [extensionRingHom, DirectSum.toSemiring_of]
  rfl

def gradedExtension : piece W →+*ᵍ piece W where
  __ := extensionRingHom W σ hσ
  map_mem := by
    rintro n _ ⟨a,rfl⟩
    exact ⟨coefficientAction W σ hσ n a, (extensionRingHom_of W σ hσ n a).symm⟩

@[simp] theorem gradedExtension_of (n : ℕ) (x : (W ^ n : Submodule K A)) :
    gradedExtension W σ hσ (DirectSum.of _ n x) =
      DirectSum.of _ n (coefficientAction W σ hσ n x) := extensionRingHom_of W σ hσ n x

theorem gradedExtension_evaluate (x : Homogenized W) :
    evaluate W (gradedExtension W σ hσ x) = σ (evaluate W x) := by
  have h : (evaluate W).toRingHom.comp (extensionRingHom W σ hσ) =
      σ.toRingHom.comp (evaluate W).toRingHom := by
    apply DirectSum.ringHom_ext
    intro n a
    change evaluate W (extensionRingHom W σ hσ (DirectSum.of _ n a)) =
      σ (evaluate W (DirectSum.of _ n a))
    simp only [extensionRingHom_of, evaluate_of, coefficientAction_val]
  exact RingHom.congr_fun h x

@[simp] theorem gradedExtension_homogenizer (oneW : (1 : A) ∈ W) :
    gradedExtension W σ hσ (homogenizer W oneW) = homogenizer W oneW := by
  apply evaluate_injOn_piece W 1 ((gradedExtension W σ hσ).map_mem (homogenizer_mem W oneW))
    (homogenizer_mem W oneW)
  change evaluate W (gradedExtension W σ hσ (homogenizer W oneW)) =
    evaluate W (homogenizer W oneW)
  simp only [gradedExtension_evaluate, evaluate_homogenizer, map_one]

@[simp] theorem gradedExtension_scalar (k : K) :
    gradedExtension W σ hσ (algebraMap K (Homogenized W) k) = algebraMap K (Homogenized W) k := by
  have hk : algebraMap K (Homogenized W) k ∈ piece W 0 :=
    SetLike.algebraMap_mem_graded (piece W) k
  apply evaluate_injOn_piece W 0 ((gradedExtension W σ hσ).map_mem hk) hk
  change evaluate W (gradedExtension W σ hσ (algebraMap K (Homogenized W) k)) =
    evaluate W (algebraMap K (Homogenized W) k)
  simp only [gradedExtension_evaluate, AlgHom.commutes]

variable (invσ : Function.Involutive σ)

include invσ in
theorem gradedExtension_square :
    (gradedExtension W σ hσ).comp (gradedExtension W σ hσ) = GradedRingHom.id _ := by
  apply GradedRingHom.toRingHom_injective
  apply DirectSum.ringHom_ext
  intro n a
  change gradedExtension W σ hσ (gradedExtension W σ hσ (DirectSum.of _ n a)) =
    DirectSum.of _ n a
  simp only [gradedExtension_of]
  congr 1
  exact Subtype.ext (invσ (a : A))

include invσ in
theorem gradedExtension_irrelevant :
    HomogeneousIdeal.irrelevant (piece W) ≤
      (HomogeneousIdeal.irrelevant (piece W)).map (gradedExtension W σ hσ) := by
  let g := gradedExtension W σ hσ
  intro x hx
  have h0 : GradedRing.proj (piece W) 0 x = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hx
  have hy : g x ∈ HomogeneousIdeal.irrelevant (piece W) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply, ← g.map_directSumDecompose]
    change g (GradedRing.proj (piece W) 0 x) = 0
    rw [h0, map_zero]
  have he : g (g x) = x := GradedRingHom.congr_fun (gradedExtension_square W σ hσ invσ) x
  change x ∈ ((HomogeneousIdeal.irrelevant (piece W)).toIdeal).map g.toRingHom
  exact he ▸ Ideal.mem_map_of_mem g.toRingHom hy

/-- The actual morphism of proper schemes extending the affine involution. -/
def modelAction : Model W ⟶ Model W :=
  Proj.map (gradedExtension W σ hσ) (gradedExtension_irrelevant W σ hσ invσ)

private theorem proj_map_eq_id {R S : Type u} [CommRing R]
    [SetLike S R] [AddSubgroupClass S R] (P : ℕ → S) [GradedRing P]
    (f : P →+*ᵍ P) (hf : HomogeneousIdeal.irrelevant P ≤ (HomogeneousIdeal.irrelevant P).map f)
    (h : f = GradedRingHom.id P) : Proj.map f hf = 𝟙 (Proj P) := by
  subst f
  exact Proj.map_id

theorem modelAction_square : modelAction W σ hσ invσ ≫ modelAction W σ hσ invσ = 𝟙 _ := by
  simp only [modelAction, ← Proj.map_comp]
  exact proj_map_eq_id (piece W) _ _ (gradedExtension_square W σ hσ invσ)

private theorem away_map_fromZero {R S : Type u} [CommRing R]
    [SetLike S R] [AddSubgroupClass S R] (P : ℕ → S) [GradedRing P]
    (g : P →+*ᵍ P) (s : R) (x : P 0) :
    Away.map g s (fromZeroRingHom P (Submonoid.powers s) x) =
      fromZeroRingHom P (Submonoid.powers (g s)) (g.gradedZeroRingHom x) := by
  have hw : Submonoid.powers s ≤ Submonoid.comap g.toRingHom (Submonoid.powers (g s)) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n, by change g s ^ n = g (s ^ n); rw [map_pow]⟩
  change HomogeneousLocalization.mk (NumDenSameDeg.map g hw ⟨0, x, 1, one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, g.gradedZeroRingHom x, 1, one_mem _⟩
  apply congrArg HomogeneousLocalization.mk
  apply NumDenSameDeg.ext
  · rfl
  · rfl
  · exact map_one g

private theorem proj_map_toSpecZero {R S : Type u} [CommRing R]
    [SetLike S R] [AddSubgroupClass S R] (P : ℕ → S) [GradedRing P]
    (g : P →+*ᵍ P) (hg : HomogeneousIdeal.irrelevant P ≤ (HomogeneousIdeal.irrelevant P).map g) :
    Proj.map g hg ≫ Proj.toSpecZero P =
      Proj.toSpecZero P ≫ Spec.map (CommRingCat.ofHom g.gradedZeroRingHom) := by
  refine (Proj.mapAffineOpenCover g hg).openCover.hom_ext _ _ fun s => ?_
  let a : Σ i : {m : ℕ // 0 < m}, ↥(P i.val) := s
  change Proj.awayι P (g a.2) (g.map_mem a.2.2) a.1.2 ≫ (Proj.map g hg ≫ Proj.toSpecZero P) =
    Proj.awayι P (g a.2) (g.map_mem a.2.2) a.1.2 ≫
      (Proj.toSpecZero P ≫ Spec.map (CommRingCat.ofHom g.gradedZeroRingHom))
  refine (Proj.awayι_comp_map_assoc g hg a.1.2 a.2.val a.2.2 _).trans ?_
  rw [Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact away_map_fromZero P g a.2.val x

/-- The extended action is a morphism over the original scalar base. -/
theorem modelAction_over_base :
    modelAction W σ hσ invσ ≫ modelToBase W = modelToBase W := by
  unfold modelAction modelToBase
  rw [← Category.assoc, proj_map_toSpecZero, Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply Subtype.ext
  exact gradedExtension_scalar W σ hσ x

def modelActionIso : Model W ≅ Model W where
  hom := modelAction W σ hσ invσ
  inv := modelAction W σ hσ invσ
  hom_inv_id := modelAction_square W σ hσ invσ
  inv_hom_id := modelAction_square W σ hσ invσ

theorem modelAction_preimage_chart (oneW : (1 : A) ∈ W) :
    modelAction W σ hσ invσ ⁻¹ᵁ Proj.basicOpen (piece W) (homogenizer W oneW) =
      Proj.basicOpen (piece W) (homogenizer W oneW) := by
  rw [modelAction, Proj.map_preimage_basicOpen, gradedExtension_homogenizer]

theorem modelAction_preimage_boundary (oneW : (1 : A) ∈ W) :
    modelAction W σ hσ invσ ⁻¹' (boundaryClosed W oneW : Set (Model W)) =
      (boundaryClosed W oneW : Set (Model W)) := by
  exact congrArg (fun s : (Model W).Opens => (s : Set (Model W))ᶜ)
    (modelAction_preimage_chart W σ hσ invσ oneW)

theorem modelAction_image_boundary (oneW : (1 : A) ∈ W) :
    modelAction W σ hσ invσ '' (boundaryClosed W oneW : Set (Model W)) =
      (boundaryClosed W oneW : Set (Model W)) := by
  let f := modelAction W σ hσ invσ
  let C := (boundaryClosed W oneW : Set (Model W))
  have hf : Function.Involutive f := fun x =>
    congrFun (congrArg (fun m : Model W ⟶ Model W => (m : Model W → Model W))
      (modelAction_square W σ hσ invσ)) x
  have he : f ⁻¹' C = C := modelAction_preimage_boundary W σ hσ invσ oneW
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact Set.mem_preimage.mp (he.symm ▸ hy)
  · intro hx
    refine ⟨f x, ?_, hf x⟩
    exact Set.mem_preimage.mp (he.symm ▸ hx)

theorem modelAction_boundaryIdeal (oneW : (1 : A) ∈ W) :
    (boundaryIdeal W oneW).map (modelAction W σ hσ invσ) = boundaryIdeal W oneW := by
  unfold boundaryIdeal
  rw [Scheme.IdealSheafData.map_vanishingIdeal, modelAction_image_boundary]
  congr 1
  apply SetLike.coe_injective
  exact (boundaryClosed W oneW).isClosed.closure_eq

/-- Restrict the model involution to the actual reduced closed boundary scheme. -/
def boundaryAction (oneW : (1 : A) ∈ W) : Boundary W oneW ⟶ Boundary W oneW :=
  Scheme.IdealSheafData.subschemeMap (boundaryIdeal W oneW) (boundaryIdeal W oneW)
    (modelAction W σ hσ invσ) (by rw [modelAction_boundaryIdeal])

@[reassoc] theorem boundaryAction_commutes (oneW : (1 : A) ∈ W) :
    boundaryAction W σ hσ invσ oneW ≫ boundaryImmersion W oneW =
      boundaryImmersion W oneW ≫ modelAction W σ hσ invσ := by
  unfold boundaryAction boundaryImmersion
  exact Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

theorem boundaryAction_square (oneW : (1 : A) ∈ W) :
    boundaryAction W σ hσ invσ oneW ≫ boundaryAction W σ hσ invσ oneW = 𝟙 _ := by
  let _ := boundaryImmersion_closed W oneW
  apply (cancel_mono (boundaryImmersion W oneW)).mp
  simp only [Category.assoc, boundaryAction_commutes, boundaryAction_commutes_assoc, modelAction_square,
    Category.comp_id, Category.id_comp]

end Extend

section Chart

variable (hσ : ∀ a ∈ W, σ a ∈ W) (invσ : Function.Involutive σ)
variable (oneW : (1 : A) ∈ W)

private theorem chartEvaluation_fraction
    (z : NumDenSameDeg (piece W) (Submonoid.powers (homogenizer W oneW))) :
    chartEvaluation W oneW (HomogeneousLocalization.mk z) = evaluate W z.num := by
  obtain ⟨n,hn⟩ := z.den_mem
  have hv : (evaluate W).toRingHom (homogenizer W oneW) * 1 = 1 := by
    change evaluate W (homogenizer W oneW) * 1 = 1
    rw [evaluate_homogenizer, one_mul]
  change Localization.awayLift (evaluate W).toRingHom _
    (isUnit_iff_exists_inv.mpr ⟨(1 : A), hv⟩)
    (Localization.mk (z.num : Homogenized W) ⟨z.den, z.den_mem⟩) = _
  have he : (⟨(z.den : Homogenized W), z.den_mem⟩ : Submonoid.powers (homogenizer W oneW)) =
      ⟨homogenizer W oneW ^ n, n, rfl⟩ := Subtype.ext hn.symm
  rw [he, Localization.awayLift_mk _ _ _ _ hv n, one_pow, mul_one]
  rfl

private theorem powers_le (s t : Homogenized W) (h : gradedExtension W σ hσ s = t) :
    Submonoid.powers s ≤ Submonoid.comap (gradedExtension W σ hσ).toRingHom (Submonoid.powers t) := by
  rintro _ ⟨n,rfl⟩
  exact ⟨n, by change t ^ n = gradedExtension W σ hσ (s ^ n); rw [map_pow, h]⟩

private theorem awayι_comp_modelAction (s t : Homogenized W) (hs : s ∈ piece W 1)
    (h : gradedExtension W σ hσ s = t) :
    Proj.awayι (piece W) t
        (h ▸ (gradedExtension W σ hσ).map_mem hs) (by decide) ≫ modelAction W σ hσ invσ =
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (gradedExtension W σ hσ)
        (powers_le W σ hσ s t h))) ≫
      Proj.awayι (piece W) s hs (by decide) := by
  subst t
  exact Proj.awayι_comp_map _ _ (by decide) _ hs

/-- Restriction of the projective involution is the *given* affine involution. -/
theorem chartImmersion_action_commutes (hW : Algebra.adjoin K (W : Set A) = ⊤) :
    chartImmersion W oneW hW ≫ modelAction W σ hσ invσ =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ chartImmersion W oneW hW := by
  let t := homogenizer W oneW
  have ht : gradedExtension W σ hσ t = t := gradedExtension_homogenizer W σ hσ oneW
  unfold chartImmersion
  rw [Category.assoc, awayι_comp_modelAction W σ hσ invσ t t (homogenizer_mem W oneW) ht,
    ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := HomogeneousLocalization.mk_surjective x
  change NumDenSameDeg (piece W) (Submonoid.powers (homogenizer W oneW)) at z
  let zz : NumDenSameDeg (piece W) (Submonoid.powers (homogenizer W oneW)) :=
    z.map (gradedExtension W σ hσ)
      (powers_le W σ hσ (homogenizer W oneW) (homogenizer W oneW) ht)
  change chartEvaluation W oneW (HomogeneousLocalization.mk zz) =
    σ (chartEvaluation W oneW (HomogeneousLocalization.mk z))
  rw [chartEvaluation_fraction, chartEvaluation_fraction]
  exact gradedExtension_evaluate W σ hσ z.num

end Chart

end
end OddTwin.Prop69AffineProjectiveClosure
