module
public import OddTwin.Core.Prop69FiniteFieldSignedCoordinateSum
public import OddTwin.Core.CartierWronskian

/-! The literal finite-field cover-minus-base sum is the Möbius-weighted
sum over the actual four polynomial factors. This is a point count only. -/

@[expose] public section
open scoped BigOperators
open Polynomial UniqueFactorizationMonoid
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69FiniteFieldPositiveLiteral
open OddTwin.Prop69FiniteFieldSignedCoordinateSum OddTwin.CartierWronskian
open OddTwin.Prop69FiniteFieldPositiveCount

namespace OddTwin.Prop69FiniteFieldSignedMobius

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
local instance : Finite (PositivePolynomialLocus K) :=
  Finite.of_injective (positiveLiteralEquiv.symm.trans positiveFactorizationsEquivGoodMarks)
    (positiveLiteralEquiv.symm.trans positiveFactorizationsEquivGoodMarks).injective

/-- A genuine odd-characteristic Pellet comparison for the two
degree-two cofactor weights in the literal factorization. -/
theorem coordinateSign_eq_cofactor_moebius (h₂ : ringChar K ≠ 2) (x : OpenPoints K) :
    quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val) =
      moebius ((literalPointEquiv (Ring.two_ne_zero h₂) x).val.2.1) *
      moebius ((literalPointEquiv (Ring.two_ne_zero h₂) x).val.2.2) := by
  let w := literalPointEquiv (Ring.two_ne_zero h₂) x
  have h₁ := w.property.2.2.1
  have h₂' := w.property.2.2.2.1
  change _ = moebius w.val.2.1 * moebius w.val.2.2
  rw [← literalPointEquiv_discr (Ring.two_ne_zero h₂) x,map_mul,
    monic_moebius_discr _ h₁.monic h₂,monic_moebius_discr _ h₂'.monic h₂,
    h₁.natDegree_eq,h₂'.natDegree_eq]
  norm_num
  congr! 2

noncomputable def literalMobiusSum (K : Type*) [Field K] [Fintype K] [DecidableEq K] : ℤ :=
  let _ : Fintype (PositivePolynomialLocus K) := Fintype.ofFinite _
  ∑ w : PositivePolynomialLocus K, moebius w.val.2.1 * moebius w.val.2.2

theorem coordinateSignedSum_eq_literalMobiusSum (h₂ : ringChar K ≠ 2) :
    coordinateSignedSum K = literalMobiusSum K := by
  unfold coordinateSignedSum literalMobiusSum
  let _ : Fintype (OpenPoints K) := Fintype.ofFinite _
  let _ : Fintype (PositivePolynomialLocus K) := Fintype.ofFinite _
  exact Fintype.sum_equiv (literalPointEquiv (Ring.two_ne_zero h₂))
    (fun x => quadraticChar K (OddTwin.Prop69PositiveMarkKummerEtale.discr x.val.val))
    (fun w => moebius w.val.2.1 * moebius w.val.2.2)
    (coordinateSign_eq_cofactor_moebius h₂)

theorem cover_minus_base_literal_moebius (h₂ : ringChar K ≠ 2) :
    (Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ) = literalMobiusSum K :=
  (cover_minus_base_signed h₂).trans (coordinateSignedSum_eq_literalMobiusSum h₂)

theorem cover_minus_explicit_base_literal_moebius (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (Nat.card (TotalCoverPoints K) : ℤ) - basePointCountValue K = literalMobiusSum K :=
  (cover_minus_explicit_base h₂ h₃).trans (coordinateSignedSum_eq_literalMobiusSum h₂)

end OddTwin.Prop69FiniteFieldSignedMobius
