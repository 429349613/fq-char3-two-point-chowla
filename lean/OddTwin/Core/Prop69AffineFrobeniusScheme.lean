module

public import OddTwin.Core.Prop69PositiveMarkFrobenius
public import OddTwin.Core.Prop69PositiveMarkEtaleSite
public import Mathlib.Algebra.CharP.Frobenius

/-! True affine scheme Frobenius on the literal positive-mark cover,
including its compatibility with the deck map and the checked point
character computation. No cohomological trace formula is used. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69PositiveMarkEtaleSite
open OddTwin.Prop69PositiveMarkFrobenius

namespace OddTwin.Prop69AffineFrobeniusScheme
universe u

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] (p n : ℕ)
variable [ExpChar R p] [ExpChar S p]

def affineFrobenius (R : Type u) [CommRing R] [ExpChar R p] :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (iterateFrobenius R p n))

theorem affineFrobenius_natural (a : R →+* S) :
    affineFrobenius p n S ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom a) ≫ affineFrobenius p n R := by
  rw [affineFrobenius,affineFrobenius,← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (a.iterateFrobenius_comm p n).symm

variable (K : Type u) [CommRing K] [ExpChar (OpenRing K) p] [ExpChar (CoverRing K) p]

theorem affineFrobenius_projection :
    affineFrobenius p n (CoverRing K) ≫ projection K =
      projection K ≫ affineFrobenius p n (OpenRing K) :=
  affineFrobenius_natural p n (algebraMap (OpenRing K) (CoverRing K))

omit [ExpChar (OpenRing K) p] in
theorem affineFrobenius_deck :
    affineFrobenius p n (CoverRing K) ≫ deck K =
      deck K ≫ affineFrobenius p n (CoverRing K) :=
  affineFrobenius_natural p n (coverSignHom K).toRingHom

end

noncomputable section
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Fintype K]
variable (p n : ℕ) [ExpChar (CoverRing K) p] [ExpChar L p]

def pointMorphism {x : OpenHom K L} (f : CoverHom x) :
    Spec (CommRingCat.of L) ⟶ CoverScheme K :=
  Spec.map (CommRingCat.ofHom f.val)

theorem pointMorphism_frobenius (hq : p^n = Fintype.card K) (x : OpenHom K K)
    (f : CoverHom (extendOpen (L := L) x)) :
    pointMorphism (frobeniusLift x f) = pointMorphism f ≫ affineFrobenius p n (CoverRing K) := by
  rw [pointMorphism,pointMorphism,affineFrobenius,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change f.val a ^ Fintype.card K = f.val (iterateFrobenius _ p n a)
  rw [f.val.map_iterateFrobenius,iterateFrobenius_def,hq]

omit [Fintype K] in
theorem pointMorphism_sign {x : OpenHom K L} (f : CoverHom x) :
    pointMorphism (pointSign f) = pointMorphism f ≫ deck K := by
  rw [pointMorphism,pointMorphism,deck,← Spec.map_comp]
  rfl

/-- The genuine scheme Frobenius either fixes or swaps the two actual
sheets over each rational base point, according to the original
quadratic discriminant character. -/
theorem pointMorphism_scheme_action [DecidableEq K] (h₂ : ringChar K ≠ 2)
    (hq : p^n = Fintype.card K) (x : OpenHom K K)
    (f : CoverHom (extendOpen (L := L) x)) :
    (quadraticChar K (discr (openPointsEquiv x).val.val) = 1 ∧
      pointMorphism f ≫ affineFrobenius p n (CoverRing K) = pointMorphism f) ∨
    (quadraticChar K (discr (openPointsEquiv x).val.val) = -1 ∧
      pointMorphism f ≫ affineFrobenius p n (CoverRing K) = pointMorphism f ≫ deck K) := by
  rw [← pointMorphism_frobenius p n hq x f,← pointMorphism_sign f]
  rcases frobeniusLift_action h₂ x f with ⟨h,hh⟩ | ⟨h,hh⟩
  · exact Or.inl ⟨h,congrArg pointMorphism hh⟩
  · exact Or.inr ⟨h,congrArg pointMorphism hh⟩


end

section PointExistence
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable (p : ℕ) [ExpChar K p]

/-- A genuine geometric point ensures that the actual affine coordinate
rings have the required exponential characteristic, not just a model ring. -/
theorem open_expChar_of_point (x : OpenHom K L) : ExpChar (OpenRing K) p := by
  have : Nontrivial (OpenRing K) := x.val.domain_nontrivial
  exact expChar_of_injective_ringHom (baseMap K).injective p

theorem cover_expChar_of_point (x : OpenHom K L) :
    ExpChar (CoverRing K) p := by
  have := open_expChar_of_point p x
  exact expChar_of_injective_ringHom cover_algebraMap_injective p

end PointExistence

section FiniteFieldBase
variable (K : Type u) [Field K] [Fintype K] (p n : ℕ)
variable [ExpChar K p] [ExpChar (OpenRing K) p]

omit [ExpChar (OpenRing K) p] in
/-- Power-q scheme Frobenius is defined over the actual finite base field. -/
theorem affineFrobenius_field_identity (hq : p^n = Fintype.card K) :
    affineFrobenius p n K = 𝟙 _ := by
  rw [affineFrobenius,← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change iterateFrobenius K p n a = a
  rw [iterateFrobenius_def,hq]
  exact FiniteField.pow_card a

theorem affineFrobenius_structureMap (hq : p^n = Fintype.card K) :
    affineFrobenius p n (OpenRing K) ≫ structureMap K = structureMap K := by
  change affineFrobenius p n (OpenRing K) ≫ Spec.map (CommRingCat.ofHom (baseMap K)) = _
  rw [affineFrobenius_natural,affineFrobenius_field_identity K p n hq,Category.comp_id]
  rfl

end FiniteFieldBase
end OddTwin.Prop69AffineFrobeniusScheme
