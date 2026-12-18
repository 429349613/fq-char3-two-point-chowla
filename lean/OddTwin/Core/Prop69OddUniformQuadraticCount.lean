module
public import OddTwin.Core.Prop69TernaryQuarticQuadraticBound
public import OddTwin.Core.Prop69OddConicPencilQuadraticBound

/-! A uniform all-odd quadratic bound for the literal finite point sets.
It is not a compactly supported cohomological trace identity. -/
@[expose] public section
open OddTwin.Prop69FiniteFieldSignedCoordinateSum OddTwin.Prop69PositiveMarkKummerEtale
namespace OddTwin.Prop69OddUniformQuadraticCount

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cover_minus_base_uniform_quadratic_bound (h₂ : ringChar K ≠ 2) :
    |(Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ)| ≤
      10 * (Fintype.card K : ℤ)^2 := by
  by_cases h₃ : ringChar K = 3
  · let _ : CharP K 3 := h₃ ▸ ringChar.charP K
    exact OddTwin.Prop69TernaryQuarticTransform.cover_minus_base_quadratic_bound
  · exact (OddTwin.Prop69OddQuarticConicPencil.cover_minus_base_odd_quadratic_bound h₂ h₃).trans
      (by nlinarith [sq_nonneg ((Fintype.card K : ℤ))])

end OddTwin.Prop69OddUniformQuadraticCount
