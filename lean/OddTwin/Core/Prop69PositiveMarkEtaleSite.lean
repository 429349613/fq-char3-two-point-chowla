module

public import OddTwin.Core.Prop69PositiveMarkKummerEtale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! The literal positive-mark Kummer projection is a singleton étale
covering in Mathlib's site. The deck endomorphism is a scheme involution
over the base. These are geometric inputs, not assertions about
compactly supported étale cohomology. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Polynomial
open OddTwin.Prop69PositiveMarkKummerEtale

namespace OddTwin.Prop69PositiveMarkEtaleSite

noncomputable section

variable {K : Type*} [CommRing K]

abbrev BaseScheme (K : Type*) [CommRing K] := Spec (CommRingCat.of (OpenRing K))

abbrev CoverScheme (K : Type*) [CommRing K] := Spec (CommRingCat.of (CoverRing K))

def structureMap (K : Type*) [CommRing K] : BaseScheme K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (baseMap K))

theorem structureMap_locallyOfFiniteType : LocallyOfFiniteType (structureMap K) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  change (baseMap K).FiniteType
  exact RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)
    (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem structureMap_separated : IsSeparated (structureMap K) := by
  unfold structureMap
  infer_instance

theorem structureMap_quasiCompact : QuasiCompact (structureMap K) := by
  unfold structureMap
  infer_instance

theorem cover_algebraMap_injective :
    Function.Injective (algebraMap (OpenRing K) (CoverRing K)) := by
  cases subsingleton_or_nontrivial (OpenRing K) with
  | inl h => exact Function.injective_of_subsingleton _
  | inr h =>
    refine AdjoinRoot.of.injective_of_monic_of_degree_pos
      (Prop69QuadraticEtale.equation_monic (openDiscr K)) ?_
    rw [← natDegree_pos_iff_degree_pos, Prop69QuadraticEtale.equation_natDegree]
    decide

theorem projection_surjective : Surjective (projection K) := by
  refine ⟨?_⟩
  change Function.Surjective (PrimeSpectrum.comap (algebraMap (OpenRing K) (CoverRing K)))
  apply RingHom.IsIntegral.comap_surjective _ cover_algebraMap_injective
  exact (RingHom.finite_algebraMap.mpr
    (Prop69QuadraticEtale.module_finite (openDiscr K))).to_isIntegral

theorem singleton_etale_cover (h₂ : IsUnit (2 : K)) :
    Presieve.singleton (projection K) ∈ Scheme.etalePrecoverage (BaseScheme K) :=
  (Scheme.singleton_mem_precoverage_iff @Etale _).mpr
    ⟨(projection_surjective (K := K)).surj,projection_etale h₂⟩

/-- The actual sign involution as a morphism of affine schemes. -/
def deck (K : Type*) [CommRing K] : CoverScheme K ⟶ CoverScheme K :=
  Spec.map (CommRingCat.ofHom (coverSignHom K).toRingHom)

theorem deck_comp_deck : deck K ≫ deck K = 𝟙 _ := by
  rw [deck,← Spec.map_comp,← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (coverSignHom_sq (K := K))

theorem deck_comp_proj : deck K ≫ projection K = projection K := by
  change Spec.map (CommRingCat.ofHom (coverSignHom K).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (OpenRing K) (CoverRing K))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => (coverSignHom K).commutes x

/-- The sign involution is an isomorphism over the base scheme. -/
def deckIso (K : Type*) [CommRing K] : CoverScheme K ≅ CoverScheme K where
  hom := deck K
  inv := deck K
  hom_inv_id := deck_comp_deck
  inv_hom_id := deck_comp_deck

section GeometricPoints

universe u

variable {R Ω : Type u} [CommRing R] [CommRing Ω] [Algebra R Ω]

def schemePoint (x : OpenHom R Ω) : Spec (CommRingCat.of Ω) ⟶ BaseScheme R :=
  Spec.map (CommRingCat.ofHom x.val)

/-- This is the literal scheme-morphism fiber at a field-valued point,
rather than the underlying topological preimage of a prime. -/
abbrev SchemeFiber (x : OpenHom R Ω) :=
  {f : Spec (CommRingCat.of Ω) ⟶ CoverScheme R // f ≫ projection R = schemePoint x}

/-- Affine duality identifies the actual scheme-morphism fiber and the
quadratic algebra lifts. -/
def specFiberEquiv (x : OpenHom R Ω) : CoverHom x ≃ SchemeFiber x := by
  let fwd (f : CoverHom x) : SchemeFiber x :=
    ⟨Spec.map (CommRingCat.ofHom f.val), by
      change Spec.map (CommRingCat.ofHom f.val) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (OpenRing R) (CoverRing R))) =
        Spec.map (CommRingCat.ofHom x.val)
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext f.property⟩
  apply Equiv.ofBijective fwd
  constructor
  · intro f g he
    apply Subtype.ext
    have hh := Spec.map_injective (congrArg Subtype.val he)
    exact congrArg CommRingCat.Hom.hom hh
  · intro f
    obtain ⟨g,hg⟩ := Spec.map_surjective f.val
    have hgg : (CommRingCat.ofHom (algebraMap (OpenRing R) (CoverRing R))) ≫ g =
        CommRingCat.ofHom x.val := by
      apply Spec.map_injective
      rw [Spec.map_comp,hg]
      exact f.property
    exact ⟨⟨g.hom,congrArg CommRingCat.Hom.hom hgg⟩, Subtype.ext hg⟩

theorem specFiberEquiv_sign {x : OpenHom R Ω} (f : CoverHom x) :
    (specFiberEquiv x (pointSign f)).val = (specFiberEquiv x f).val ≫ deck R := by
  change Spec.map (CommRingCat.ofHom (f.val.comp (coverSignHom R).toRingHom)) =
    Spec.map (CommRingCat.ofHom f.val) ≫ Spec.map (CommRingCat.ofHom (coverSignHom R).toRingHom)
  rw [← Spec.map_comp]
  rfl

theorem geometricPoint_ne_deck {L : Type u} [Field L] [Algebra R L]
    (h₂ : (2 : L) ≠ 0) {x : OpenHom R L} (f : SchemeFiber x) :
    f.val ≫ deck R ≠ f.val := by
  obtain ⟨g,rfl⟩ := (specFiberEquiv x).surjective f
  rw [← specFiberEquiv_sign]
  intro h
  exact pointSign_ne_self (isUnit_iff_ne_zero.mpr h₂) g
    ((specFiberEquiv x).injective (Subtype.ext h))

/-- Every separably closed geometric fiber consists of two points
interchanged by the actual deck scheme isomorphism. -/
theorem geometricSchemeFiber_two {L : Type u} [Field L] [IsSepClosed L] [Algebra R L]
    (h₂ : (2 : L) ≠ 0) (x : OpenHom R L) :
    ∃ f : SchemeFiber x, f.val ≫ deck R ≠ f.val ∧
      ∀ g : SchemeFiber x, g.val = f.val ∨ g.val = f.val ≫ deck R := by
  let : NeZero ((2 : ℕ) : L) := ⟨by simpa only [Nat.cast_ofNat] using h₂⟩
  obtain ⟨z,hz⟩ := IsSepClosed.exists_pow_nat_eq (discr (openPointsEquiv x).val.val) 2
  let f := (coverRootEquiv x).symm ⟨z,hz⟩
  refine ⟨specFiberEquiv x f,geometricPoint_ne_deck h₂ _,?_⟩
  intro g
  obtain ⟨g,rfl⟩ := (specFiberEquiv x).surjective g
  have he : (coverRootEquiv x g).val ^ 2 = (coverRootEquiv x f).val ^ 2 :=
    (coverRootEquiv x g).property.trans (coverRootEquiv x f).property.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · have he' := (coverRootEquiv x).injective (Subtype.ext h)
    exact Or.inl (congrArg (fun p => (specFiberEquiv x p).val) he')
  · have he' := (coverRootEquiv x).injective (Subtype.ext (h.trans (pointSign_root f).symm))
    exact Or.inr ((congrArg (fun p => (specFiberEquiv x p).val) he').trans (specFiberEquiv_sign f))

end GeometricPoints

end

end OddTwin.Prop69PositiveMarkEtaleSite
