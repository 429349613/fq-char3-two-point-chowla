module

public import OddTwin.Track4.ProjectivePrincipalIndex
import Mathlib.Tactic.FieldSimp

@[expose] public section

open PowerSeries
open scoped PowerSeries LaurentSeries MatrixGroups

namespace OddTwin.Track4

variable (F : Type*) [Field F]

noncomputable def psLaurent : F⟦X⟧ →+* F⸨X⸩ := algebraMap F⟦X⟧ F⸨X⸩

theorem psLaurent_injective : Function.Injective (psLaurent F) :=
  HahnSeries.ofPowerSeries_injective

noncomputable def zPow (n : ℕ) : F⸨X⸩ :=
  psLaurent F ((X : F⟦X⟧)^n)

theorem zPow_ne_zero (n : ℕ) : zPow F n ≠ 0 := by
  exact (map_ne_zero_iff (psLaurent F) (psLaurent_injective F)).mpr (pow_ne_zero _ X_ne_zero)

/-- The diagonal Laurent element defining the principal local double-coset
intersection at radius n. -/
noncomputable def diagonalLaurent (n : ℕ) : GL (Fin 2) F⸨X⸩ :=
  ⟨!![zPow F n,0;0,1], !![(zPow F n)⁻¹,0;0,1],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, zPow_ne_zero],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, zPow_ne_zero]⟩

noncomputable def mapLaurent (M : GL (Fin 2) F⟦X⟧) : GL (Fin 2) F⸨X⸩ :=
  Matrix.GeneralLinearGroup.map (psLaurent F) M

noncomputable def conjLaurent (n : ℕ) (M : GL (Fin 2) F⟦X⟧) : GL (Fin 2) F⸨X⸩ :=
  (diagonalLaurent F n)⁻¹ * mapLaurent F M * diagonalLaurent F n

private theorem conjLaurent_mat (n : ℕ) (M : GL (Fin 2) F⟦X⟧) :
    (conjLaurent F n M : Matrix (Fin 2) (Fin 2) F⸨X⸩) =
      !![psLaurent F ((M : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 0),
          (zPow F n)⁻¹ * psLaurent F ((M : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1);
        zPow F n * psLaurent F ((M : Matrix (Fin 2) (Fin 2) F⟦X⟧) 1 0),
          psLaurent F ((M : Matrix (Fin 2) (Fin 2) F⟦X⟧) 1 1)] := by
  unfold conjLaurent
  simp only [Matrix.GeneralLinearGroup.coe_mul]
  change (!![(zPow F n)⁻¹,0;0,1] : Matrix (Fin 2) (Fin 2) F⸨X⸩) *
    (psLaurent F).mapMatrix (M : Matrix (Fin 2) (Fin 2) F⟦X⟧) *
    !![zPow F n,0;0,1] = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  all_goals
    field_simp [zPow_ne_zero]

private theorem principal_entries (M : integralPrincipal F) (i j : Fin 2) :
    constantCoeff ((M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) i j) =
      (1 : Matrix (Fin 2) (Fin 2) F) i j := by
  have h := M.property
  change Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := F)) M.val = 1 at h
  exact (Matrix.GeneralLinearGroup.ext_iff _ _).mp h i j

private theorem Laurent_diag_forward (n : ℕ) (M : integralPrincipal F)
    (h : M ∈ integralPrincipalDeep F n) :
    ∃ N : integralPrincipal F, conjLaurent F n M.val = mapLaurent F N.val := by
  let A : Matrix (Fin 2) (Fin 2) F⟦X⟧ := ↑M.val
  change (X : F⟦X⟧)^(n+1) ∣ A 0 1 at h
  obtain ⟨k,hk⟩ := h
  let Nmat : Matrix (Fin 2) (Fin 2) F⟦X⟧ :=
    !![A 0 0, X*k; X^n*A 1 0, A 1 1]
  have h00 : constantCoeff (A 0 0) = 1 := by simpa using principal_entries F M 0 0
  have h10 : constantCoeff (A 1 0) = 0 := by simpa using principal_entries F M 1 0
  have h11 : constantCoeff (A 1 1) = 1 := by simpa using principal_entries F M 1 1
  have hdet : IsUnit Nmat.det := by
    apply isUnit_iff_constantCoeff.mpr
    simp [Nmat, Matrix.det_fin_two_of, h00,h11]
  let N := Matrix.GeneralLinearGroup.mk'' Nmat hdet
  have hN : N ∈ integralPrincipal F := by
    change Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := F)) N = 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Nmat, Matrix.GeneralLinearGroup.map, Matrix.map_apply, h00,h10,h11]
  refine ⟨⟨N,hN⟩, Units.ext ?_⟩
  change (conjLaurent F n M.val : Matrix (Fin 2) (Fin 2) F⸨X⸩) =
    (psLaurent F).mapMatrix Nmat
  rw [conjLaurent_mat]
  change !![psLaurent F (A 0 0), (zPow F n)⁻¹ * psLaurent F (A 0 1);
    zPow F n * psLaurent F (A 1 0), psLaurent F (A 1 1)] = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Nmat, Matrix.map_apply, zPow]
  rw [hk, pow_succ, mul_assoc, map_mul, map_mul]
  have hX : psLaurent F (X : F⟦X⟧) ≠ 0 := by
    intro hzero
    exact X_ne_zero ((psLaurent_injective F) (by simpa using hzero))
  rw [map_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hX), one_mul]

private theorem Laurent_diag_reverse (n : ℕ) (M N : integralPrincipal F)
    (h : Matrix.ProjGenLinGroup.mk (conjLaurent F n M.val) =
      Matrix.ProjGenLinGroup.mk (mapLaurent F N.val)) :
    M ∈ integralPrincipalDeep F n := by
  let A : Matrix (Fin 2) (Fin 2) F⟦X⟧ := ↑M.val
  let B : Matrix (Fin 2) (Fin 2) F⟦X⟧ := ↑N.val
  obtain ⟨u,hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have hg := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu
  have hd := hg 1 1
  have hb := hg 0 1
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.mul_diagonal, conjLaurent_mat]
    at hd hb
  change psLaurent F (A 1 1)*(u : F⸨X⸩) = psLaurent F (B 1 1) at hd
  change ((zPow F n)⁻¹*psLaurent F (A 0 1))*(u : F⸨X⸩) =
    psLaurent F (B 0 1) at hb
  have hb' : psLaurent F (A 0 1)*(u : F⸨X⸩) = zPow F n * psLaurent F (B 0 1) := by
    calc
      _ = zPow F n * (((zPow F n)⁻¹*psLaurent F (A 0 1))*(u : F⸨X⸩)) := by
        field_simp [zPow_ne_zero]
      _ = _ := by rw [hb]
  have hintegral : A 0 1 * B 1 1 = X^n * B 0 1 * A 1 1 := by
    apply psLaurent_injective F
    simp only [map_mul]
    change psLaurent F (A 0 1) * psLaurent F (B 1 1) =
      zPow F n * psLaurent F (B 0 1) * psLaurent F (A 1 1)
    calc
      _ = (psLaurent F (A 0 1) * (u : F⸨X⸩)) * psLaurent F (A 1 1) := by
        rw [← hd]; ring
      _ = _ := by rw [hb']
  have hdiv : (X : F⟦X⟧) ∣ B 0 1 := PowerSeries.X_dvd_iff.mpr (by
    simpa using principal_entries F N 0 1)
  obtain ⟨k,hk⟩ := hdiv
  have hB11 : constantCoeff (B 1 1) = 1 := by simpa using principal_entries F N 1 1
  have hunit : IsUnit (B 1 1) := isUnit_iff_constantCoeff.mpr (by rw [hB11]; exact isUnit_one)
  change (X : F⟦X⟧)^(n+1) ∣ A 0 1
  apply hunit.dvd_mul_right.mp
  rw [hintegral,hk,pow_succ]
  exact ⟨k * A 1 1, by ring⟩

/-- The projective diagonal-conjugate intersection is exactly the upper
entry divisibility level. This identifies the group-count input prior to
putting Haar measure on the projective double coset. -/
theorem projective_diag_intersection (n : ℕ) (M : integralPrincipal F) :
    Matrix.ProjGenLinGroup.mk (conjLaurent F n M.val) ∈ principalInfinity F ↔
      M ∈ integralPrincipalDeep F n := by
  constructor
  · intro h
    obtain ⟨N,hN,hN'⟩ := h
    exact Laurent_diag_reverse F n M ⟨N,hN⟩ hN'.symm
  · intro h
    obtain ⟨N,hN⟩ := Laurent_diag_forward F n M h
    exact ⟨N.val,N.property,(congrArg Matrix.ProjGenLinGroup.mk hN).symm⟩

end OddTwin.Track4

#print axioms OddTwin.Track4.projective_diag_intersection
