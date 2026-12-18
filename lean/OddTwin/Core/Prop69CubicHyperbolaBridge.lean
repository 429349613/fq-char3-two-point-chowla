module
public import OddTwin.Core.Prop69FiniteFieldSignedMobius
public import OddTwin.Core.Prop69TernaryCubicBaseCount
public import OddTwin.Core.Prop69TernaryQuarticQuadraticBound
public import OddTwin.Core.Prop69OddConicPencilQuadraticBound

@[expose] public section
open scoped BigOperators Matrix
open Polynomial UniqueFactorizationMonoid
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69FiniteFieldPositiveLiteral
open OddTwin.Prop69FiniteFieldSignedCoordinateSum OddTwin.Prop69FiniteFieldSignedMobius
open OddTwin.Prop69FiniteFieldCoordinateScissor OddTwin.Prop69FiniteFieldPositiveCount
open OddTwin.Prop69FiniteFieldPositiveFactors OddTwin.Prop69Incidence OddTwin.Prop69Specialization
open OddTwin.Prop69TernaryQuarticTransform OddTwin.Prop69OddQuarticConicPencil

namespace OddTwin.Prop69CubicHyperbolaBridge
variable {K : Type*} [Field K]

/-- Unrestricted monic polynomial locus in equation (hyperbola-S) of the
manuscript: n=3, e₁=e₂=1, d₁=d₂=2, λ=−1 and H=2X³+X. No squarefree
condition is imposed on D₁ or D₂ in this definition. -/
def CubicHyperbolaLocus (K : Type*) [Field K] :=
  {w : (K[X] × K[X]) × K[X] × K[X] //
    IsMonicOfDegree w.1.1 1 ∧ IsMonicOfDegree w.1.2 1 ∧
    IsMonicOfDegree w.2.1 2 ∧ IsMonicOfDegree w.2.2 2 ∧
    w.2.2*w.1.2+w.2.1*w.1.1=counterexampleShift K}

set_option maxHeartbeats 1000000 in
noncomputable def cubicHyperbolaCoordinates : RawPoints K ≃ CubicHyperbolaLocus K where
  toFun x := ⟨((X-C (x.val 0),X-C (x.val 1)),
      monicQuadratic (x.val 2,x.val 3),monicQuadratic (x.val 4,x.val 5)),
    ⟨⟨natDegree_X_sub_C _,monic_X_sub_C _⟩,⟨natDegree_X_sub_C _,monic_X_sub_C _⟩,
      monicQuadratic_monicOfDegree _,monicQuadratic_monicOfDegree _,by
        have h := (shift_relation_iff x.val).mpr x.property
        rw [mul_comm (monicQuadratic (x.val 4,x.val 5)),
          mul_comm (monicQuadratic (x.val 2,x.val 3)),add_comm]
        exact h⟩⟩
  invFun w := by
    let v : Coords K := ![-w.val.1.1.coeff 0,-w.val.1.2.coeff 0,
      w.val.2.1.coeff 1,w.val.2.1.coeff 0,w.val.2.2.coeff 1,w.val.2.2.coeff 0]
    refine ⟨v,(shift_relation_iff v).mp ?_⟩
    change (X-C (-w.val.1.1.coeff 0))*monicQuadratic (quadraticCoeffs w.val.2.1)+
      (X-C (-w.val.1.2.coeff 0))*monicQuadratic (quadraticCoeffs w.val.2.2) = _
    rw [monicLinear_eq_root_factor w.property.1,monicLinear_eq_root_factor w.property.2.1,
      monicQuadratic_quadraticCoeffs w.property.2.2.1,
      monicQuadratic_quadraticCoeffs w.property.2.2.2.1,
      mul_comm w.val.1.1,mul_comm w.val.1.2,add_comm]
    exact w.property.2.2.2.2
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [monicQuadratic]
  right_inv w := by
    apply Subtype.ext
    change ((X-C (-w.val.1.1.coeff 0),X-C (-w.val.1.2.coeff 0)),
      monicQuadratic (quadraticCoeffs w.val.2.1),
      monicQuadratic (quadraticCoeffs w.val.2.2)) = w.val
    rw [monicLinear_eq_root_factor w.property.1,monicLinear_eq_root_factor w.property.2.1,
      monicQuadratic_quadraticCoeffs w.property.2.2.1,
      monicQuadratic_quadraticCoeffs w.property.2.2.2.1]

def squarefreeHyperbolaEquiv :
    PositivePolynomialLocus K ≃
      {w : CubicHyperbolaLocus K // Squarefree w.val.2.1 ∧ Squarefree w.val.2.2} where
  toFun w := ⟨⟨w.val,w.property.1,w.property.2.1,w.property.2.2.1,w.property.2.2.2.1,
    w.property.2.2.2.2.2.2⟩, w.property.2.2.2.2.1,w.property.2.2.2.2.2.1⟩
  invFun w := ⟨w.val.val,w.val.property.1,w.val.property.2.1,w.val.property.2.2.1,
    w.val.property.2.2.2.1,w.property.1,w.property.2,w.val.property.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype K] [DecidableEq K]

local instance : Finite (CubicHyperbolaLocus K) :=
  Finite.of_injective (cubicHyperbolaCoordinates (K := K)).symm
    (cubicHyperbolaCoordinates (K := K)).symm.injective

/-- Actual unrestricted Möbius–hyperbola entry S(1,1). -/
noncomputable def S11 (K : Type*) [Field K] [Fintype K] [DecidableEq K] : ℤ :=
  let _ : Fintype (CubicHyperbolaLocus K) := Fintype.ofFinite _
  ∑ w : CubicHyperbolaLocus K, moebius w.val.2.1*moebius w.val.2.2

theorem S11_eq_literalMobiusSum : S11 K = literalMobiusSum K := by
  classical
  let _ : Fintype (CubicHyperbolaLocus K) := Fintype.ofFinite _
  let _ : Finite (PositivePolynomialLocus K) :=
    Finite.of_injective (squarefreeHyperbolaEquiv (K := K)) squarefreeHyperbolaEquiv.injective
  let _ : Fintype (PositivePolynomialLocus K) := Fintype.ofFinite _
  let f (w : CubicHyperbolaLocus K) := moebius w.val.2.1*moebius w.val.2.2
  have hp :
      (∑ w : PositivePolynomialLocus K, moebius w.val.2.1*moebius w.val.2.2) =
      ∑ w : {w : CubicHyperbolaLocus K // Squarefree w.val.2.1 ∧ Squarefree w.val.2.2}, f w.val :=
    Fintype.sum_equiv squarefreeHyperbolaEquiv _ _ (fun _ => rfl)
  change (∑ w : CubicHyperbolaLocus K, f w) =
    ∑ w : PositivePolynomialLocus K, moebius w.val.2.1*moebius w.val.2.2
  rw [hp,← Finset.sum_subtype
    (Finset.univ.filter (fun w : CubicHyperbolaLocus K => Squarefree w.val.2.1 ∧ Squarefree w.val.2.2))
    (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro w _ hw
  have h : ¬(Squarefree w.val.2.1 ∧ Squarefree w.val.2.2) := by simpa using hw
  rcases not_and_or.mp h with h₁ | h₂
  · simp [f,moebius_of_not_squarefree h₁]
  · simp [f,moebius_of_not_squarefree h₂]

theorem cover_minus_base_S11 (h₂ : ringChar K ≠ 2) :
    (Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ) = S11 K :=
  (cover_minus_base_literal_moebius h₂).trans S11_eq_literalMobiusSum.symm

theorem S11_bound_nonternary (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    |S11 K| ≤ 6*(Fintype.card K : ℤ)^2 := by
  rw [← cover_minus_base_S11 h₂]
  exact cover_minus_base_odd_quadratic_bound h₂ h₃

theorem S11_bound_all_odd (h₂ : ringChar K ≠ 2) :
    |S11 K| ≤ 10*(Fintype.card K : ℤ)^2 := by
  rw [← cover_minus_base_S11 h₂]
  by_cases h₃ : ringChar K = 3
  · let _ : CharP K 3 := ringChar.of_eq h₃
    exact cover_minus_base_quadratic_bound
  · exact (cover_minus_base_odd_quadratic_bound h₂ h₃).trans
      (mul_le_mul_of_nonneg_right (by decide) (sq_nonneg _))

/-- The n=3 and (e₁,e₂)=(1,1) entry contributes with e₁e₂=1;
ambient normalization by q^n gives this actual uniform 1/q estimate. -/
theorem S11_ambient_normalized (h₂ : ringChar K ≠ 2) :
    |(S11 K : ℚ)/(Fintype.card K : ℚ)^3| ≤ 10/(Fintype.card K : ℚ) := by
  have hq : (0:ℚ) < Fintype.card K := by positivity
  have h : |(S11 K : ℚ)| ≤ 10*(Fintype.card K : ℚ)^2 := by
    exact_mod_cast S11_bound_all_odd (K := K) h₂
  rw [abs_div,abs_of_pos (pow_pos hq _)]
  apply (div_le_div_iff₀ (pow_pos hq _) hq).mpr
  have hm := mul_le_mul_of_nonneg_right h hq.le
  nlinarith

end OddTwin.Prop69CubicHyperbolaBridge
