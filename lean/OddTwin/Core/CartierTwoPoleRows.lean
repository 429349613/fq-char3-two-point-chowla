module

public import OddTwin.Core.CartierLinearLogRadius

import Mathlib.Tactic

/-!
# Actual coefficient rows for the canonical log ray at two linear poles

The poles are normalized to 0 and 1. A unit row is coprime to the
squared modulus exactly when both evaluations are nonzero. The log
phase is expressed at those two points. The degree-one, degree-two,
and degree-three rows are then parameterized by their evaluations
and, for degree three, the free quadratic coefficient.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical
open OddTwin.CartierLinearLogRadius
open OddTwin.CartierLogRayCharacter
open OddTwin.CartierCanonicalLogMaskFourier (residueLogChar residueLogChar_period)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase logPhase_eq_of_residue)
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments

namespace OddTwin.CartierTwoPoleRows

noncomputable section

variable {F : Type*} [Field F]

abbrev polePair : F[X] := (X-C 0)*(X-C 1)

theorem polePair_monic : (polePair (F := F)).Monic :=
  (monic_X_sub_C 0).mul (monic_X_sub_C 1)

theorem polePair_natDegree : (polePair (F := F)).natDegree=2 := by
  rw [show (polePair (F := F)) = (X-C 0)*(X-C 1) from rfl,
    (monic_X_sub_C (0:F)).natDegree_mul (monic_X_sub_C 1),natDegree_X_sub_C,natDegree_X_sub_C]

theorem polePair_degree : (polePair (F := F)).degree=2 := by
  rw [degree_eq_natDegree polePair_monic.ne_zero,polePair_natDegree]
  norm_num

theorem polePair_separable : (polePair (F := F)).Separable :=
  separable_X_sub_C.mul separable_X_sub_C (linear_coprime_iff.mpr one_ne_zero)

theorem polePair_dvd_iff_eval {P : F[X]} :
    polePair ∣ P ↔ P.eval 0=0 ∧ P.eval 1=0 := by
  rw [← linear_dvd_iff_eval_zero 0 P,← linear_dvd_iff_eval_zero 1 P]
  constructor
  · intro h
    exact ⟨(dvd_mul_right (X-C 0) (X-C 1)).trans h,(dvd_mul_left (X-C 1) (X-C 0)).trans h⟩
  · exact fun h => (linear_coprime_iff.mpr (one_ne_zero : (1:F)≠0)).mul_dvd h.1 h.2

theorem polePair_coprime_iff_eval {P : F[X]} :
    IsCoprime polePair P ↔ P.eval 0≠0 ∧ P.eval 1≠0 := by
  change IsCoprime ((X-C 0)*(X-C 1)) P ↔ _
  rw [IsCoprime.mul_left_iff,(irreducible_X_sub_C 0).coprime_iff_not_dvd,
    (irreducible_X_sub_C 1).coprime_iff_not_dvd,linear_dvd_iff_eval_zero,linear_dvd_iff_eval_zero]

abbrev twoPoleConductor : F[X] := polePair^2*1

theorem twoPoleConductor_monic : (twoPoleConductor (F := F)).Monic :=
  (polePair_monic.pow 2).mul monic_one

theorem twoPoleConductor_natDegree : (twoPoleConductor (F := F)).natDegree=4 := by
  change (polePair^2 * (1 : F[X])).natDegree=4
  rw [mul_one,natDegree_pow,polePair_natDegree]

theorem twoPoleConductor_coprime_iff_eval {P : F[X]} :
    IsCoprime twoPoleConductor P ↔ P.eval 0≠0 ∧ P.eval 1≠0 := by
  change IsCoprime (polePair^2 * (1 : F[X])) P ↔ _
  rw [mul_one,← polePair_coprime_iff_eval]
  exact ⟨fun h => h.of_isCoprime_of_dvd_left (by rw [pow_two]; exact dvd_mul_right _ _),
    fun h => h.pow_left⟩

/-- Linear interpolation of the actual residue, not a replacement
of the squared conductor in the logarithmic phase. -/
theorem modByMonic_polePair (P : F[X]) :
    P %ₘ polePair = C (P.eval 1-P.eval 0)*X+C (P.eval 0) := by
  let R := C (P.eval 1-P.eval 0)*X+C (P.eval 0)
  have hR : polePair ∣ P-R := polePair_dvd_iff_eval.mpr (by
    constructor <;> simp [R])
  rw [modByMonic_eq_of_dvd_sub polePair_monic hR]
  exact (modByMonic_eq_self_iff polePair_monic).mpr (by
    rw [polePair_degree]
    exact degree_linear_lt)

theorem residueLogChar_polePair (φ : AddChar F ℂ) (k x : F[X]) :
    residueLogChar φ polePair k x =
      φ ((-k.eval 0)*x.eval 0+k.eval 1*x.eval 1) := by
  change φ (((k*x) %ₘ polePair).coeff (polePair.natDegree-1))=_
  rw [polePair_natDegree,modByMonic_polePair]
  congr 1
  rw [show (2:ℕ)-1=1 from rfl,coeff_add,coeff_C_mul_X,ite_eq_left rfl,coeff_C_succ,add_zero,eval_mul,eval_mul]
  ring

def poleDerivativeArgument (k P : F[X]) : F :=
  (-k.eval 0)*(P.derivative.eval 0/P.eval 0)+k.eval 1*(P.derivative.eval 1/P.eval 1)

theorem logPhase_polePair (φ : AddChar F ℂ) (k P : F[X])
    (h₀ : P.eval 0≠0) (h₁ : P.eval 1≠0) :
    logPhase polePair polePair_monic (residueLogChar φ polePair k) P =
      φ (poleDerivativeArgument k P) := by
  let u := P.derivative.eval 0/P.eval 0
  let v := P.derivative.eval 1/P.eval 1
  let D := C (v-u)*X+C u
  have hD₀ : D.eval 0=u := by simp [D]
  have hD₁ : D.eval 1=v := by simp [D]
  have hD : polePair ∣ P.derivative-D*P := by
    apply polePair_dvd_iff_eval.mpr
    simp only [eval_sub,eval_mul,hD₀,hD₁,u,v,div_mul_cancel₀ _ h₀,div_mul_cancel₀ _ h₁,sub_self,
      and_self]
  rw [logPhase_eq_of_residue _ _ (residueLogChar_period φ polePair_monic k)
    (polePair_coprime_iff_eval.mpr ⟨h₀,h₁⟩) hD,residueLogChar_polePair,hD₀,hD₁]
  rfl

def twoPoleLogRay (φ : AddChar F ℂ) (k : F[X]) :
    RayGroup (twoPoleConductor (F := F)) 0 →* ℂ :=
  twistedLogRayChar polePair_monic φ k (1 : RayGroup (1:F[X]) 0 →* ℂ)

theorem twoPoleLogRay_ne_one [Fintype F] (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (hk : k.eval 0≠0) :
    twoPoleLogRay φ k≠1 :=
  twistedLogRayChar_ne_one φ hφ polePair_monic polePair_separable
    (by rw [polePair_natDegree]; decide) isCoprime_one_right
    (fun hd => hk (polePair_dvd_iff_eval.mp hd).1) 1

theorem rayPrimeValue_twoPoleLogRay (φ : AddChar F ℂ) (k P : F[X]) (hm : P.Monic)
    (h₀ : P.eval 0≠0) (h₁ : P.eval 1≠0) :
    rayPrimeValue twoPoleConductor (twoPoleLogRay φ k) P = φ (poleDerivativeArgument k P) := by
  rw [twoPoleLogRay,rayPrimeValue_twistedLog,rayPrimeValue,
    dite_eq_left ⟨hm,isCoprime_one_left⟩,MonoidHom.one_apply,mul_one,logPhase_polePair φ k P h₀ h₁]

def linearRow (u : F) : F[X] := X+C u

def quadraticRow (u v : F) : F[X] := X^2+C (v-u-1)*X+C u

def cubicRow (u v s : F) : F[X] := X^3+C s*X^2+C (v-u-1-s)*X+C u

theorem linearRow_monic (u : F) : (linearRow u).Monic := monic_X_add_C u

theorem quadraticRow_monic (u v : F) : (quadraticRow u v).Monic := by
  rw [quadraticRow,add_assoc]
  exact monic_X_pow_add degree_linear_lt

theorem cubicRow_monic (u v s : F) : (cubicRow u v s).Monic := by
  rw [cubicRow,add_assoc (X^3 : F[X]) (C s*X^2),add_assoc (X^3 : F[X])]
  exact monic_X_pow_add degree_quadratic_lt

theorem linearRow_natDegree (u : F) : (linearRow u).natDegree=1 := natDegree_X_add_C u

theorem quadraticRow_natDegree (u v : F) : (quadraticRow u v).natDegree=2 := by
  simpa only [quadraticRow,C_1,one_mul] using
    (natDegree_quadratic (a := (1:F)) (b := v-u-1) (c := u) one_ne_zero)

theorem cubicRow_natDegree (u v s : F) : (cubicRow u v s).natDegree=3 := by
  simpa only [cubicRow,C_1,one_mul] using
    (natDegree_cubic (a := (1:F)) (b := s) (c := v-u-1-s) (d := u) one_ne_zero)

@[simp] theorem linearRow_eval_zero (u : F) : (linearRow u).eval 0=u := by simp [linearRow]

@[simp] theorem linearRow_eval_one (u : F) : (linearRow u).eval 1=u+1 := by
  simp [linearRow,add_comm]

@[simp] theorem quadraticRow_eval_zero (u v : F) : (quadraticRow u v).eval 0=u := by
  simp [quadraticRow]

@[simp] theorem quadraticRow_eval_one (u v : F) : (quadraticRow u v).eval 1=v := by
  simp [quadraticRow]

@[simp] theorem cubicRow_eval_zero (u v s : F) : (cubicRow u v s).eval 0=u := by simp [cubicRow]

@[simp] theorem cubicRow_eval_one (u v s : F) : (cubicRow u v s).eval 1=v := by
  simp [cubicRow]

@[simp] theorem cubicRow_coeff_two (u v s : F) : (cubicRow u v s).coeff 2=s := by
  rw [cubicRow,coeff_add,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C_succ]
  norm_num

@[simp] theorem linearRow_derivative_eval (u x : F) :
    (linearRow u).derivative.eval x=1 := by simp [linearRow]

@[simp] theorem quadraticRow_derivative_eval_zero (u v : F) :
    (quadraticRow u v).derivative.eval 0=v-u-1 := by
  simp [quadraticRow,derivative_mul]

@[simp] theorem quadraticRow_derivative_eval_one (u v : F) :
    (quadraticRow u v).derivative.eval 1=v-u+1 := by
  simp [quadraticRow,derivative_mul]
  ring

@[simp] theorem cubicRow_derivative_eval_zero (u v s : F) :
    (cubicRow u v s).derivative.eval 0=v-u-1-s := by
  simp [cubicRow,derivative_mul]

@[simp] theorem cubicRow_derivative_eval_one (u v s : F) :
    (cubicRow u v s).derivative.eval 1=v-u+2+s := by
  simp [cubicRow,derivative_mul]
  ring

theorem eq_linearRow_of_monic {P : F[X]} (hm : P.Monic) (hd : P.natDegree=1) :
    P=linearRow (P.eval 0) := by
  rw [linearRow,← coeff_zero_eq_eval_zero]
  exact hm.eq_X_add_C hd

theorem eq_quadraticRow_of_monic {P : F[X]} (hm : P.Monic) (hd : P.natDegree=2) :
    P=quadraticRow (P.eval 0) (P.eval 1) := by
  have hP := hm.as_sum
  rw [hd] at hP
  have hP' : P=X^2+C (P.coeff 1)*X+C (P.coeff 0) := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one,
      add_comm (C (P.coeff 0)) (C (P.coeff 1)*X),← add_assoc] using hP
  have hu : P.eval 0=P.coeff 0 := (coeff_zero_eq_eval_zero _).symm
  have hv : P.eval 1=(P.coeff 1)+P.coeff 0+1 := by
    conv_lhs => rw [hP']
    simp
    ring
  rw [quadraticRow,hu,hv,show P.coeff 1+P.coeff 0+1-P.coeff 0-1=P.coeff 1 by ring]
  exact hP'

theorem eq_cubicRow_of_monic {P : F[X]} (hm : P.Monic) (hd : P.natDegree=3) :
    P=cubicRow (P.eval 0) (P.eval 1) (P.coeff 2) := by
  have hP := hm.as_sum
  rw [hd] at hP
  have hP' : P=X^3+C (P.coeff 2)*X^2+C (P.coeff 1)*X+C (P.coeff 0) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one] at hP
    calc
      _ = _ := hP
      _ = _ := by ring
  have hu : P.eval 0=P.coeff 0 := (coeff_zero_eq_eval_zero _).symm
  have hv : P.eval 1=P.coeff 1+P.coeff 0+P.coeff 2+1 := by
    conv_lhs => rw [hP']
    simp
    ring
  rw [cubicRow,hu,hv,show P.coeff 1+P.coeff 0+P.coeff 2+1-P.coeff 0-1-P.coeff 2=P.coeff 1 by ring]
  exact hP'

abbrev Nonzero (F : Type*) [Zero F] := {u : F // u≠0}

abbrev LinearUnits (F : Type*) [Field F] := {u : F // u≠0 ∧ u+1≠0}

def reducedLinearRowsEquiv : ReducedAt (twoPoleConductor (F := F)) 1 ≃ LinearUnits F where
  toFun P := ⟨P.1.1.eval 0,by
    have h := twoPoleConductor_coprime_iff_eval.mp P.2
    refine ⟨h.1,?_⟩
    have he : P.1.1.eval 1=P.1.1.eval 0+1 := by
      conv_lhs => rw [eq_linearRow_of_monic P.1.2.1 P.1.2.2]
      exact linearRow_eval_one _
    simpa only [he] using h.2⟩
  invFun u := ⟨⟨linearRow u.1,linearRow_monic _,linearRow_natDegree _⟩,
    twoPoleConductor_coprime_iff_eval.mpr (by simpa using u.2)⟩
  left_inv P := Subtype.ext (Subtype.ext (eq_linearRow_of_monic P.1.2.1 P.1.2.2).symm)
  right_inv u := Subtype.ext (linearRow_eval_zero u.1)

def reducedQuadraticRowsEquiv :
    ReducedAt (twoPoleConductor (F := F)) 2 ≃ Nonzero F × Nonzero F where
  toFun P := ⟨⟨P.1.1.eval 0,(twoPoleConductor_coprime_iff_eval.mp P.2).1⟩,
    ⟨P.1.1.eval 1,(twoPoleConductor_coprime_iff_eval.mp P.2).2⟩⟩
  invFun uv := ⟨⟨quadraticRow uv.1.1 uv.2.1,quadraticRow_monic _ _,quadraticRow_natDegree _ _⟩,
    twoPoleConductor_coprime_iff_eval.mpr (by simpa using And.intro uv.1.2 uv.2.2)⟩
  left_inv P := Subtype.ext (Subtype.ext (eq_quadraticRow_of_monic P.1.2.1 P.1.2.2).symm)
  right_inv uv := Prod.ext (Subtype.ext (quadraticRow_eval_zero _ _))
    (Subtype.ext (quadraticRow_eval_one _ _))

def reducedCubicRowsEquiv :
    ReducedAt (twoPoleConductor (F := F)) 3 ≃ (Nonzero F × Nonzero F) × F where
  toFun P := ⟨⟨⟨P.1.1.eval 0,(twoPoleConductor_coprime_iff_eval.mp P.2).1⟩,
    ⟨P.1.1.eval 1,(twoPoleConductor_coprime_iff_eval.mp P.2).2⟩⟩,P.1.1.coeff 2⟩
  invFun uvs :=
    ⟨⟨cubicRow uvs.1.1.1 uvs.1.2.1 uvs.2,cubicRow_monic _ _ _,cubicRow_natDegree _ _ _⟩,
      twoPoleConductor_coprime_iff_eval.mpr (by simpa using And.intro uvs.1.1.2 uvs.1.2.2)⟩
  left_inv P := Subtype.ext (Subtype.ext (eq_cubicRow_of_monic P.1.2.1 P.1.2.2).symm)
  right_inv uvs :=
    Prod.ext (Prod.ext (Subtype.ext (cubicRow_eval_zero _ _ _))
      (Subtype.ext (cubicRow_eval_one _ _ _))) (cubicRow_coeff_two _ _ _)

end

end OddTwin.CartierTwoPoleRows
