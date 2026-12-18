module

public import OddTwin.Core.PrimeJetRayMoments
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Tactic

/-! Exact reciprocal roots of the nonprincipal ray L-polynomial and
their power-sum identification with prime-power moments. -/

@[expose] public section

open scoped BigOperators Polynomial Classical PowerSeries
open Finset Polynomial
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments

namespace OddTwin.PrimeJetInverseRoots

noncomputable section

section Formal

variable {A : Type*} [CommRing A]

/-- Formal geometric series in one reciprocal root. -/
def rootGeom (a : A) : A⟦X⟧ := PowerSeries.mk fun n => a^n

theorem rootGeom_mul_linear (a : A) :
    rootGeom a * (1-PowerSeries.C a*PowerSeries.X)=1 := by
  have h : rootGeom a*(PowerSeries.C a*PowerSeries.X) =
      PowerSeries.X*(PowerSeries.C a*rootGeom a) := by ring
  rw [mul_sub,mul_one,h]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      simp [rootGeom,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
      simp only [map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,rootGeom,
        PowerSeries.coeff_mk,pow_succ',sub_self,PowerSeries.coeff_one,Nat.succ_ne_zero,ite_false]

/-- The logarithmic derivative of one factor, multiplied by X. -/
def rootLogMoment (a : A) : A⟦X⟧ :=
  -(PowerSeries.C a*PowerSeries.X*rootGeom a)

theorem rootLogMoment_coeff_succ (a : A) (n : ℕ) :
    PowerSeries.coeff (n+1) (rootLogMoment a) = -a^(n+1) := by
  rw [rootLogMoment,map_neg,
    show PowerSeries.C a*PowerSeries.X*rootGeom a =
      PowerSeries.X*(PowerSeries.C a*rootGeom a) by ring,
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,rootGeom,PowerSeries.coeff_mk,pow_succ']

theorem root_linear_logDerivative (a : A) :
    PowerSeries.X * PowerSeries.derivative (1-PowerSeries.C a*PowerSeries.X) =
      rootLogMoment a*(1-PowerSeries.C a*PowerSeries.X) := by
  have h : PowerSeries.derivative (1-PowerSeries.C a*PowerSeries.X)= -PowerSeries.C a := by
    rw [map_sub,PowerSeries.derivative_one,Derivation.leibniz,PowerSeries.derivative_X,
      PowerSeries.derivative_C,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero,zero_sub]
  rw [h,rootLogMoment,neg_mul,mul_assoc,rootGeom_mul_linear,mul_one]
  ring

def inverseRootFactors (S : Multiset A) : A[X] :=
  (S.map fun a => 1-Polynomial.C a*Polynomial.X).prod

def inverseRootSeries (S : Multiset A) : A⟦X⟧ :=
  (S.map fun a => 1-PowerSeries.C a*PowerSeries.X).prod

def inverseRootMomentSeries (S : Multiset A) : A⟦X⟧ := (S.map rootLogMoment).sum

theorem inverseRootMoment_coeff_succ (S : Multiset A) (n : ℕ) :
    PowerSeries.coeff (n+1) (inverseRootMomentSeries S) = -(S.map fun a => a^(n+1)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [inverseRootMomentSeries]
  | cons a S ih =>
      rw [inverseRootMomentSeries,Multiset.map_cons,Multiset.sum_cons,map_add,
        rootLogMoment_coeff_succ,← inverseRootMomentSeries,ih,Multiset.map_cons,Multiset.sum_cons]
      abel

theorem inverseRootSeries_coe (S : Multiset A) : (inverseRootFactors S : A⟦X⟧)=inverseRootSeries S := by
  induction S using Multiset.induction_on with
  | empty => simp [inverseRootFactors,inverseRootSeries]
  | cons a S ih =>
      rw [inverseRootFactors,inverseRootSeries,Multiset.map_cons,Multiset.prod_cons,
        Multiset.map_cons,Multiset.prod_cons,Polynomial.coe_mul,← inverseRootFactors,ih,
        inverseRootSeries,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
        Polynomial.coe_C,Polynomial.coe_X]

theorem inverseRootSeries_logDerivative (S : Multiset A) :
    PowerSeries.X * PowerSeries.derivative (inverseRootSeries S) =
      inverseRootMomentSeries S*inverseRootSeries S := by
  induction S using Multiset.induction_on with
  | empty => simp [inverseRootSeries,inverseRootMomentSeries]
  | cons a S ih =>
      rw [inverseRootSeries,Multiset.map_cons,Multiset.prod_cons,← inverseRootSeries,
        inverseRootMomentSeries,Multiset.map_cons,Multiset.sum_cons,← inverseRootMomentSeries,
        Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact (by
        linear_combination (1-PowerSeries.C a*PowerSeries.X)*ih+
          inverseRootSeries S*root_linear_logDerivative a)

end Formal

section Factorization

variable {A : Type*} [Field A]

theorem reverse_X_sub_C_eq_inverse_factor (a : A) :
    (Polynomial.X-Polynomial.C a).reverse = 1-Polynomial.C a*Polynomial.X := by
  rw [Polynomial.reverse,natDegree_X_sub_C,sub_eq_add_neg,← Polynomial.C_neg,reflect_add,
    reflect_one_X,reflect_C]
  simp [sub_eq_add_neg]

theorem reverse_prod_X_sub_C (S : Multiset A) :
    ((S.map fun a => Polynomial.X-Polynomial.C a).prod).reverse=inverseRootFactors S := by
  induction S using Multiset.induction_on with
  | empty => simp [inverseRootFactors,Polynomial.reverse]
  | cons a S ih =>
      unfold inverseRootFactors at ih ⊢
      simp only [Multiset.map_cons,Multiset.prod_cons,reverse_mul_of_domain,
        reverse_X_sub_C_eq_inverse_factor,ih]

/-- The roots of the reversed L-polynomial are exactly its reciprocal
roots, including multiplicities, because the constant coefficient is 1. -/
theorem inverseRootFactors_reverse_roots [IsAlgClosed A]
    {P : A[X]} (hP : P.coeff 0=1) : inverseRootFactors P.reverse.roots=P := by
  have hTrail : P.natTrailingDegree=0 := natTrailingDegree_eq_zero.mpr (Or.inr (hP ▸ one_ne_zero))
  have hMonic : P.reverse.Monic := by rw [Monic,reverse_leadingCoeff,trailingCoeff,hTrail,hP]
  have hRev : P.reverse.reverse=P := by
    rw [Polynomial.reverse,reverse_natDegree,hTrail,Nat.sub_zero]
    exact reflect_reflect
  rw [← reverse_prod_X_sub_C,← (IsAlgClosed.splits P.reverse).eq_prod_roots_of_monic hMonic,hRev]

end Factorization

section Actual

variable {F A : Type*} [Field F] [Fintype F] [Field A] [IsAlgClosed A]

omit [IsAlgClosed A] in
/-- There is exactly one reduced degree-zero monic, and it contributes
the scalar 1 to the ray L-polynomial. -/
theorem rayCoefficient_zero (I : F[X]) {h : ℕ} (χ : RayGroup I h →* A) :
    rayCoefficient I h χ 0=1 := by
  let : Fintype (ReducedAt I 0) := Fintype.ofFinite _
  let f₀ : ReducedAt I 0 := ⟨⟨1,monic_one,natDegree_one⟩,isCoprime_one_right⟩
  have h₀ (x : ReducedAt I 0) : x=f₀ :=
    Subtype.ext (Subtype.ext (eq_one_of_monic_natDegree_zero x.1.2.1 x.1.2.2))
  change (∑ x : ReducedAt I 0, χ (labelOfDegree I h 0 x))=1
  rw [sum_eq_single_of_mem f₀ (mem_univ _)]
  · change χ (rayLabel I h 1)=1
    rw [map_one,map_one]
  · intro x _ hx
    exact False.elim (hx (h₀ x))

/-- Actual ray-prime-power moments are minus the reciprocal-root power
sums of the nonprincipal L-polynomial, for every positive degree. -/
theorem rayPrimeMoment_eq_inverseRoot_power_sum {I : F[X]} (hI : I.Monic)
    {h : ℕ} {χ : RayGroup I h →* A} (hχ : χ≠1) (n : ℕ) :
    rayPrimeMoment I χ (n+1) = -((rayLPolynomial χ).reverse.roots.map fun a => a^(n+1)).sum := by
  let L := rayLPolynomial χ
  let S := L.reverse.roots
  have hL₀ : L.coeff 0=1 := (coeff_rayLPolynomial hI hχ 0).trans (rayCoefficient_zero I χ)
  have hL : inverseRootFactors S=L := inverseRootFactors_reverse_roots hL₀
  have hS : inverseRootSeries S=(L : A⟦X⟧) := (inverseRootSeries_coe S).symm.trans (congrArg (fun q : A[X] => (q : A⟦X⟧)) hL)
  have hFormal := inverseRootSeries_logDerivative S
  rw [hS,rayLPolynomial_logDerivative hI hχ] at hFormal
  have hLne : (L : A⟦X⟧)≠0 := by
    intro hzero
    have hz := congrArg (PowerSeries.coeff (R := A) 0) hzero
    rw [Polynomial.coeff_coe,hL₀,map_zero] at hz
    exact one_ne_zero hz
  have he := mul_right_cancel₀ hLne hFormal
  have hCoeff := congrArg (PowerSeries.coeff (R := A) (n+1)) he
  rwa [PowerSeries.coeff_mk,inverseRootMoment_coeff_succ] at hCoeff

end Actual

end

end OddTwin.PrimeJetInverseRoots
