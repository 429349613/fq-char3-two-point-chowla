module

public import OddTwin.Track4.PrincipalCosetDigits
public import Mathlib.GroupTheory.Coset.Defs

@[expose] public section

open PowerSeries
open scoped PowerSeries MatrixGroups

namespace OddTwin.Track4

variable (F : Type*) [Field F]

/-- Literal principal-congruence subgroup of GL₂(O), where O is the power
series ring. This version does not yet pass to the projective quotient. -/
noncomputable def integralPrincipal : Subgroup (GL (Fin 2) F⟦X⟧) :=
  (Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := F))).ker

theorem integral_chart_det (M : PrincipalChart F) :
    IsUnit (M.toMatrix F).det := by
  apply isUnit_iff_constantCoeff.mpr
  simp [PrincipalChart.toMatrix, Matrix.det_fin_two_of, M.ha, M.hc, M.hd]

noncomputable def chartToIntegral (M : PrincipalChart F) : integralPrincipal F :=
  ⟨Matrix.GeneralLinearGroup.mk'' (M.toMatrix F) (integral_chart_det F M), by
    change Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := F)) _ = 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.map, Matrix.map_apply, PrincipalChart.toMatrix,
        M.ha,M.hc,M.hd]⟩

theorem chartToIntegral_inj : Function.Injective (chartToIntegral F) := by
  intro M N h
  have hmat : M.toMatrix F = N.toMatrix F :=
    congrArg (fun Z : integralPrincipal F => (Z.val : Matrix (Fin 2) (Fin 2) F⟦X⟧)) h
  have h₀ (i j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) F⟦X⟧ => A i j) hmat
  have ha : M.a = N.a := h₀ 0 0
  have hc : M.c = N.c := h₀ 1 0
  have hd₀ : (M.d : F⟦X⟧) = (N.d : F⟦X⟧) := h₀ 1 1
  have hd : M.d = N.d := Units.ext hd₀
  have ht : (X : F⟦X⟧)*M.x*(M.d : F⟦X⟧) = X*N.x*(N.d : F⟦X⟧) := h₀ 0 1
  rw [← hd₀] at ht
  have hx := mul_left_cancel₀ (X_ne_zero : (X : F⟦X⟧) ≠ 0)
    (mul_right_cancel₀ M.d.ne_zero ht)
  cases M; cases N; cases ha; cases hc; cases hx; cases hd; rfl

theorem chartToIntegral_surj : Function.Surjective (chartToIntegral F) := by
  intro M
  let A : Matrix (Fin 2) (Fin 2) F⟦X⟧ := ↑M.val
  have h0 := M.property
  change Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := F)) M.val = 1 at h0
  have h₁ := (Matrix.GeneralLinearGroup.ext_iff _ _).mp h0
  have he (i j : Fin 2) : constantCoeff (A i j) = (1 : Matrix (Fin 2) (Fin 2) F) i j := h₁ i j
  obtain ⟨N,hN⟩ := principal_chart_exists F (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    (by simpa using he 0 0) (by simpa using he 0 1) (by simpa using he 1 0) (by simpa using he 1 1)
  refine ⟨N, Subtype.ext (Units.ext ?_)⟩
  change N.toMatrix F = A
  exact hN.trans (Matrix.eta_fin_two A).symm

/-- Principal matrices whose upper-right entry is divisible by X^(n+1).
This is the intersection condition for conjugation by diag(X^n,1). -/
noncomputable def integralPrincipalDeep (n : ℕ) : Subgroup (integralPrincipal F) where
  carrier := {M | (X : F⟦X⟧)^(n+1) ∣ (M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1}
  one_mem' := by change _ ∣ (1 : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1; simp
  mul_mem' := by
    intro M N hM hN
    change (X : F⟦X⟧)^(n+1) ∣ (M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1 at hM
    change (X : F⟦X⟧)^(n+1) ∣ (N.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1 at hN
    change _ ∣ ((M.val*N.val : GL (Fin 2) F⟦X⟧) : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hN _) (dvd_mul_of_dvd_left hM _)
  inv_mem' := by
    intro M hM
    change (X : F⟦X⟧)^(n+1) ∣ (M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1 at hM
    change _ ∣ ((M.val⁻¹ : GL (Fin 2) F⟦X⟧) : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1
    rw [Matrix.GeneralLinearGroup.coe_inv]
    let A : Matrix (Fin 2) (Fin 2) F⟦X⟧ := ↑M.val
    have hA : IsUnit A.det := M.val.det.isUnit
    change _ ∣ A⁻¹ 0 1
    rw [Matrix.nonsing_inv_apply A hA]
    change _ ∣ _ * (Matrix.adjugate (M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧)) 0 1
    apply dvd_mul_of_dvd_right
    rw [Matrix.adjugate_fin_two]
    change _ ∣ -((M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1)
    exact dvd_neg.mpr hM

/-- The exact subgroup index, not yet a Haar-measure theorem.
The relative numerator condition is unaffected by the inverse determinant
unit in the matrix inverse. -/
noncomputable def integralPrincipalCosetEquiv (n : ℕ) :
    Quotient (principalRelativeSetoid F n) ≃ integralPrincipal F ⧸ integralPrincipalDeep F n := by
  let e := Equiv.ofBijective (chartToIntegral F) ⟨chartToIntegral_inj F, chartToIntegral_surj F⟩
  refine Quotient.congr e ?_
  intro M N
  rw [QuotientGroup.leftRel_apply]
  let A := M.toMatrix F
  let B := N.toMatrix F
  have ha : IsUnit A.det := integral_chart_det F M
  change ((X : F⟦X⟧)^(n+1) ∣ (A.adjugate*B) 0 1) ↔
    (X : F⟦X⟧)^(n+1) ∣
      (((chartToIntegral F M).val⁻¹ * (chartToIntegral F N).val : GL (Fin 2) F⟦X⟧) :
        Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv]
  change _ ↔ (X : F⟦X⟧)^(n+1) ∣ (A⁻¹*B) 0 1
  rw [Matrix.nonsing_inv_apply A ha, Matrix.smul_mul]
  change _ ↔ (X : F⟦X⟧)^(n+1) ∣ (↑(ha.unit⁻¹) : F⟦X⟧) * (A.adjugate*B) 0 1
  rw [(ha.unit⁻¹).isUnit.dvd_mul_left]

theorem integralPrincipal_index [Fintype F] (n : ℕ) :
    Nat.card (integralPrincipal F ⧸ integralPrincipalDeep F n) = (Fintype.card F)^n := by
  rw [Nat.card_congr (integralPrincipalCosetEquiv F n).symm, card_principalRelativeDigits]

end OddTwin.Track4

#print axioms OddTwin.Track4.integralPrincipalCosetEquiv
#print axioms OddTwin.Track4.integralPrincipal_index
