module
public import OddTwin.Core.Prop69FiniteFieldCoordinateScissor
public import OddTwin.Core.Prop69PositiveMarkFrobenius

/-! Literal rational points of the Kummer double cover. No sheaf,
cohomological trace, or comparison theorem is used. -/

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69PositiveMarkFrobenius
open OddTwin.Prop69FiniteFieldMidpoint OddTwin.Prop69FiniteFieldCoordinateScissor

namespace OddTwin.Prop69FiniteFieldSignedCoordinateSum

variable {K : Type*} [Field K]

/-- Ring maps from the actual total affine cover, respecting the scalar field. -/
def TotalCoverPoints (K : Type*) [Field K] :=
  {g : CoverRing K →+* K //
    g.comp ((algebraMap (OpenRing K) (CoverRing K)).comp (baseMap K)) = algebraMap K K}

noncomputable def totalCoverPointsEquiv :
    TotalCoverPoints K ≃ (Σ x : OpenHom K K, CoverHom x) where
  toFun g := ⟨⟨g.val.comp (algebraMap (OpenRing K) (CoverRing K)),
    by rw [RingHom.comp_assoc]; exact g.property⟩,⟨g.val,rfl⟩⟩
  invFun p := ⟨p.2.val,by rw [← RingHom.comp_assoc,p.2.property]; exact p.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨x,hx⟩,⟨g,hg⟩⟩
    change g.comp (algebraMap (OpenRing K) (CoverRing K)) = x at hg
    subst x
    rfl

/-- The same rational cover is the actual equation (z^2=Δ(x))
over the six-coordinate principal open. -/
noncomputable def coordinateCoverPointsEquiv :
    TotalCoverPoints K ≃
      (Σ x : OpenPoints K, {z : K // z^2 = discr x.val.val}) :=
  totalCoverPointsEquiv.trans (Equiv.sigmaCongr openPointsEquiv coverRootEquiv)

section
variable [Fintype K] [DecidableEq K]

/-- The explicit unsigned base count, including all correction terms. -/
noncomputable def basePointCountValue (K : Type*) [Field K] [Fintype K] [DecidableEq K] : ℤ :=
  (Fintype.card K : ℤ)^3+(quadraticChar K (-2)-1)*(Fintype.card K : ℤ)^2
    -2*quadraticChar K (-2)*(Fintype.card K : ℤ)
    -3-quadraticChar K 3-quadraticChar K (-2)-quadraticChar K 6

noncomputable def coordinateSignedSum (K : Type*) [Field K] [Fintype K] [DecidableEq K] : ℤ :=
  let _ : Fintype (OpenPoints K) := Fintype.ofFinite _
  ∑ x : OpenPoints K, quadraticChar K (discr x.val.val)

theorem actualBase_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (Nat.card (OpenHom K K) : ℤ) = basePointCountValue K :=
  openAlgebraHom_count h₂ h₃

/-- Signed rational-point count as a literal difference of the two affine
point sets. The identity itself only requires odd characteristic. -/
theorem cover_minus_base_signed (h₂ : ringChar K ≠ 2) :
    (Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ) =
      coordinateSignedSum K := by
  classical
  rw [Nat.card_congr (totalCoverPointsEquiv (K := K)),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,rationalTotal_count_sub_base h₂]
  unfold coordinateSignedSum
  let _ : Fintype (OpenPoints K) := Fintype.ofFinite _
  exact (openPointsEquiv (K := K) (A := K)).sum_comp
    (fun x => quadraticChar K (discr x.val.val))

/-- The total literal affine-cover count is the explicit base count plus the
genuine signed character sum. No evaluation of the latter is assumed. -/
theorem totalCover_count_with_corrections (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (Nat.card (TotalCoverPoints K) : ℤ) =
      basePointCountValue K + coordinateSignedSum K := by
  have h := cover_minus_base_signed (K := K) h₂
  rw [actualBase_count h₂ h₃] at h
  omega

theorem cover_minus_explicit_base (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (Nat.card (TotalCoverPoints K) : ℤ) - basePointCountValue K = coordinateSignedSum K := by
  rw [← actualBase_count h₂ h₃]
  exact cover_minus_base_signed h₂

end

end OddTwin.Prop69FiniteFieldSignedCoordinateSum
