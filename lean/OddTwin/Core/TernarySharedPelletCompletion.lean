module

public import OddTwin.Core.TernaryResidueDifferencing
public import OddTwin.Core.MarkedTwoPeriodPellet

import Mathlib.Tactic

/-! The ternary two-period bound for two actual Pellet signs sharing
an active prime with distinct normalized affine roots. -/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.SharedPrimeSignedCorrelation (chiC)
open OddTwin.SharedPrimeTernaryFourier OddTwin.TernaryResidueDifferencing
open OddTwin.QuadraticParallelogram
open OddTwin.FiniteSignedDifferencing (PeriodicWeight)
open OddTwin.SameDLocalCompletion
open OddTwin.SameDGroupedCube (norm_residueChar_le_one)
open OddTwin.CartierWronskian (residueQuadraticChar)
open OddTwin.MarkedRepairedCompletion OddTwin.MarkedTwoPeriodPellet

namespace OddTwin.TernarySharedPelletCompletion

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [CharP F 3] {g : ℕ}

/-- One unit-slope Frobenius projection shared by both affine signs. -/
def cubeResidueProjection (g : ℕ) (P : F[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 3] : V F g →+ AdjoinRoot P :=
  (frobenius (AdjoinRoot P) 3).toAddMonoidHom.comp (residueProjection g P)

omit [Fintype F] [CharP F 3] in
theorem cubeResidueProjection_apply {P : F[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 3] (z : V F g) :
    cubeResidueProjection g P z=(AdjoinRoot.mk P z.1)^3 := rfl

omit [CharP F 3] in
private theorem residue_card {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) : Fintype.card (AdjoinRoot P)=Fintype.card F^P.natDegree :=
  (Fintype.card_congr (residueEquiv hPm).symm).trans (card_V F _)

/-- The actual two simultaneous residue signs, after splitting the
complement between two independently complete periods. -/
theorem shared_residue_two_period_bound {P A₁ A₂ B₁ B₂ M₁ M₂ : F[X]}
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hB₁ : ¬P∣B₁) (hB₂ : ¬P∣B₂)
    (hGap : ¬P∣A₁*B₂-A₂*B₁)
    (hM₁ : ¬P∣M₁) (hM₂ : ¬P∣M₂)
    (hg₁ : M₁.natDegree+P.natDegree≤g) (hg₂ : M₂.natDegree+P.natDegree≤g)
    (w₁ : PeriodicWeight (periodMul g M₁)) (w₂ : PeriodicWeight (periodMul g M₂))
    (ξ : AddChar (V F g) ℂ) :
    ‖𝔼 z, w₁.value z*(w₂.value z*(ξ z*
      ((residueQuadraticChar P (A₁+B₁*z.1^3)*residueQuadraticChar P (A₂+B₂*z.1^3) : ℤ) : ℂ)))‖^4≤
        4/(Fintype.card F : ℝ)^P.natDegree := by
  classical
  let : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective 3
  let K := AdjoinRoot P
  let π := cubeResidueProjection g P
  let a₁ := AdjoinRoot.mk P A₁/AdjoinRoot.mk P B₁
  let a₂ := AdjoinRoot.mk P A₂/AdjoinRoot.mk P B₂
  let d := a₂-a₁
  let b := (residueQuadraticChar P B₁ : ℂ)*(residueQuadraticChar P B₂ : ℂ)
  have hb : ‖b‖≤1 := norm_mul_bound_one (norm_residueChar_le_one _ _) (norm_residueChar_le_one _ _)
  have hB₁' : AdjoinRoot.mk P B₁≠0 := AdjoinRoot.mk_eq_zero.not.mpr hB₁
  have hB₂' : AdjoinRoot.mk P B₂≠0 := AdjoinRoot.mk_eq_zero.not.mpr hB₂
  have hd : d≠0 := by
    intro ht
    apply hGap
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,map_mul,map_mul,sub_eq_zero]
    exact ((div_eq_div_iff hB₂' hB₁').mp (sub_eq_zero.mp ht)).symm
  have hLoc (A B : F[X]) (hB : AdjoinRoot.mk P B≠0) (z : V F g) :
      (residueQuadraticChar P (A+B*z.1^3) : ℂ)=
        (residueQuadraticChar P B : ℂ)*chiC (AdjoinRoot.mk P A/AdjoinRoot.mk P B+π z) := by
    rw [residueChar_eq_quad_mk,residueChar_eq_quad_mk]
    rw [map_add,map_mul,map_pow]
    have he : AdjoinRoot.mk P A+AdjoinRoot.mk P B*(AdjoinRoot.mk P z.1)^3 =
        AdjoinRoot.mk P B*(AdjoinRoot.mk P A/AdjoinRoot.mk P B+π z) := by
      rw [show π z=(AdjoinRoot.mk P z.1)^3 from cubeResidueProjection_apply z,mul_add,
        mul_div_cancel₀ _ hB]
    rw [he]
    simp only [chiC,map_mul,Int.cast_mul]
  have hM (z : V F g) :
      ((residueQuadraticChar P (A₁+B₁*z.1^3)*residueQuadraticChar P (A₂+B₂*z.1^3) : ℤ) : ℂ)=
        b*mixedSymbol d (a₁+π z) := by
    rw [Int.cast_mul,hLoc A₁ B₁ hB₁' z,hLoc A₂ B₂ hB₂' z]
    change _=b*(chiC (a₁+π z)*chiC (a₁+π z+d))
    rw [show a₁+π z+d=a₂+π z by unfold d; ring]
    unfold b
    ring
  let C (z : V F g) := w₁.value z*(w₂.value z*(ξ z*mixedSymbol d (a₁+π z)))
  have hE : (𝔼 z, w₁.value z*(w₂.value z*(ξ z*
      ((residueQuadraticChar P (A₁+B₁*z.1^3)*residueQuadraticChar P (A₂+B₂*z.1^3) : ℤ) : ℂ)))) =
      b*𝔼 z, C z := by
    rw [mul_expect]
    apply expect_congr rfl
    intro z _
    rw [hM]
    unfold C
    ring
  have hF : Function.Surjective (frobenius K 3) :=
    Finite.surjective_of_injective (frobenius_inj K 3)
  have hpg : P.natDegree≤g := by omega
  have hπ : Function.Surjective π := hF.comp (residueProjection_surjective hPm hpg)
  have h₁ : Function.Surjective (π.comp (periodMul g M₁)) :=
    hF.comp (period_projection_surjective hPm hM₁ hg₁)
  have h₂ : Function.Surjective (π.comp (periodMul g M₂)) :=
    hF.comp (period_projection_surjective hPm hM₂ hg₂)
  have hh := ternary_shared_two_period_bound π hπ (periodMul g M₁) (periodMul g M₂)
    h₁ h₂ w₁ w₂ ξ a₁ hd
  rw [hE,norm_mul,mul_pow]
  refine (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hb)).trans ?_
  simpa only [C,residue_card hPm,Nat.cast_pow] using hh

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

/-- The two literal Pellet signs need not have an unshared prime.
Only the selected shared root must be odd on both sides and distinct
after normalization; the other factors may occupy two independent
periods whose product need not fit the coefficient box. -/
theorem two_signed_rows_shared_ternary
    (R₁ R₂ : ScaledPowerRow F 3 g) {P M₁ M₂ : F[X]}
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP₁ : ¬P∣R₁.slope) (hP₂ : ¬P∣R₂.slope)
    (hGap : ¬P∣R₁.anchor*R₂.slope-R₂.anchor*R₁.slope)
    (hM₁ : ¬P∣M₁) (hM₂ : ¬P∣M₂)
    (hg₁ : M₁.natDegree+P.natDegree≤g) (hg₂ : M₂.natDegree+P.natDegree≤g)
    (ho₁ : Odd (R₁.exponent P)) (ho₂ : Odd (R₂.exponent P))
    (h₁ : ∀ Q ∈ R₁.factors.erase P, Q∣M₁ ∨ Q∣M₂)
    (h₂ : ∀ Q ∈ R₂.factors.erase P, Q∣M₁ ∨ Q∣M₂)
    (f₁ f₂ : F[X] → ℂ) (hf₁ : PolyPeriodic M₁ f₁) (hf₂ : PolyPeriodic M₂ f₂)
    (hn₁ : normBoundOne f₁) (hn₂ : normBoundOne f₂) (ξ : AddChar (V F g) ℂ) :
    ‖𝔼 z : V F g, f₁ z.1*(f₂ z.1*(ξ z*
      ((UniqueFactorizationMonoid.moebius (R₁.eval z.1)*
        UniqueFactorizationMonoid.moebius (R₂.eval z.1) : ℤ) : ℂ)))‖^4≤
      4/(Fintype.card F : ℝ)^P.natDegree := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S₁ := R₁.factors.erase P
  let S₂ := R₂.factors.erase P
  let L (S : Finset F[X]) := S.filter (fun Q => Q∣M₁)
  let T (S : Finset F[X]) := S.filter (fun Q => ¬Q∣M₁)
  let W₁ (z : F[X]) := f₁ z*(cProd R₁ (L S₁) z*cProd R₂ (L S₂) z)
  let W₂ (z : F[X]) := f₂ z*(cProd R₁ (T S₁) z*cProd R₂ (T S₂) z)
  have hL (S : Finset F[X]) (Q : F[X]) (hQ : Q∈L S) : Q∣M₁ := (mem_filter.mp hQ).2
  have hT (S : Finset F[X]) (hS : ∀ Q ∈ S, Q∣M₁ ∨ Q∣M₂)
      (Q : F[X]) (hQ : Q∈T S) : Q∣M₂ :=
    (hS Q (mem_filter.mp hQ).1).resolve_left (mem_filter.mp hQ).2
  have hp₁ : PolyPeriodic M₁ W₁ := by
    intro z t
    simp only [W₁,hf₁ z t,cProd_periodic R₁ (L S₁) M₁ (hL S₁) z t,
      cProd_periodic R₂ (L S₂) M₁ (hL S₂) z t]
  have hp₂ : PolyPeriodic M₂ W₂ := by
    intro z t
    simp only [W₂,hf₂ z t,cProd_periodic R₁ (T S₁) M₂ (hT S₁ h₁) z t,
      cProd_periodic R₂ (T S₂) M₂ (hT S₂ h₂) z t]
  have hW₁ : normBoundOne W₁ := fun z => norm_mul_bound_one (hn₁ z)
    (norm_mul_bound_one (cProd_norm_le_one R₁ (L S₁) z) (cProd_norm_le_one R₂ (L S₂) z))
  have hW₂ : normBoundOne W₂ := fun z => norm_mul_bound_one (hn₂ z)
    (norm_mul_bound_one (cProd_norm_le_one R₁ (T S₁) z) (cProd_norm_le_one R₂ (T S₂) z))
  let C₀ : ℂ := (R₁.prefactor : ℂ)*(R₂.prefactor : ℂ)
  have hc₀ : ‖C₀‖≤1 := norm_mul_bound_one (prefactor_norm_le_one R₁) (prefactor_norm_le_one R₂)
  let r (z : V F g) : ℂ :=
    W₁ z.1*(W₂ z.1*(ξ z*((residueQuadraticChar P (R₁.eval z.1)*
      residueQuadraticChar P (R₂.eval z.1) : ℤ) : ℂ)))
  have hE : (𝔼 z : V F g, f₁ z.1*(f₂ z.1*(ξ z*
      ((UniqueFactorizationMonoid.moebius (R₁.eval z.1)*
        UniqueFactorizationMonoid.moebius (R₂.eval z.1) : ℤ) : ℂ)))) =
      C₀*𝔼 z, r z := by
    rw [mul_expect]
    apply expect_congr rfl
    intro z _
    rw [R₁.moebius_eq_prefactor_mul_characterProd (by decide) z,
      R₂.moebius_eq_prefactor_mul_characterProd (by decide) z,
      charProd_with_active_any R₁ P,charProd_with_active_any R₂ P,
      odd_power_residueChar _ _ ho₁,odd_power_residueChar _ _ ho₂]
    simp only [Int.cast_mul,C₀,r,W₁,W₂]
    have E₁ := cProd_split (S := S₁) M₁ R₁ z.1
    have E₂ := cProd_split (S := S₂) M₁ R₂ z.1
    change cProd R₁ S₁ z.1=cProd R₁ (L S₁) z.1*cProd R₁ (T S₁) z.1 at E₁
    change cProd R₂ S₂ z.1=cProd R₂ (L S₂) z.1*cProd R₂ (T S₂) z.1 at E₂
    change f₁ z.1*(f₂ z.1*(ξ z*
      (((R₁.prefactor : ℂ)*((residueQuadraticChar P (R₁.eval z.1) : ℂ)*cProd R₁ S₁ z.1))*
       ((R₂.prefactor : ℂ)*((residueQuadraticChar P (R₂.eval z.1) : ℂ)*cProd R₂ S₂ z.1))))) = _
    rw [E₁,E₂]
    ring
  have hr : ‖𝔼 z, r z‖^4≤4/(Fintype.card F : ℝ)^P.natDegree := by
    simpa only [r,ScaledPowerRow.eval_eq_linearPower,weightLift] using
      shared_residue_two_period_bound hPm hP₁ hP₂ hGap hM₁ hM₂ hg₁ hg₂
        (weightLift M₁ W₁ hp₁ hW₁) (weightLift M₂ W₂ hp₂ hW₂) ξ
  rw [hE,norm_mul,mul_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hc₀)).trans hr

end

end OddTwin.TernarySharedPelletCompletion
