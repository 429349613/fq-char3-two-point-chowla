module

public import OddTwin.Track4.IntegralPrincipalQuotient
public import OddTwin.Track4.GammaLevel

@[expose] public section

open PowerSeries
open scoped PowerSeries LaurentSeries MatrixGroups

namespace OddTwin.Track4

variable (F : Type*) [Field F]

noncomputable def toProjective :
    GL (Fin 2) F⟦X⟧ →* PGL(2,F⸨X⸩) :=
  (Matrix.ProjGenLinGroup.mk : GL (Fin 2) F⸨X⸩ →* PGL(2,F⸨X⸩)).comp
    (Matrix.GeneralLinearGroup.map (algebraMap F⟦X⟧ F⸨X⸩))

noncomputable def principalProjectiveMap :
    integralPrincipal F →* principalInfinity F :=
  ((toProjective F).comp (integralPrincipal F).subtype).codRestrict
    (principalInfinity F) fun M => ⟨M.val,M.property,rfl⟩

private theorem principalProjective_surj : Function.Surjective (principalProjectiveMap F) := by
  rintro ⟨g,hg⟩
  obtain ⟨M,hM,rfl⟩ := hg
  exact ⟨⟨M,hM⟩, rfl⟩

/-- The image of the integral upper-entry congruence subgroup in PGL₂. -/
noncomputable def principalProjectiveDeep (n : ℕ) : Subgroup (principalInfinity F) :=
  (integralPrincipalDeep F n).map (principalProjectiveMap F)

private theorem principalProjective_ker_le_deep (n : ℕ) :
    (principalProjectiveMap F).ker ≤ integralPrincipalDeep F n := by
  intro M hM
  let g := Matrix.GeneralLinearGroup.map (algebraMap F⟦X⟧ F⸨X⸩) M.val
  have hg : Matrix.ProjGenLinGroup.mk g = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.mp hM)
  have hc := Matrix.ProjGenLinGroup.mk_eq_one.mp hg
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
  obtain ⟨u,hu⟩ := hc
  have hzero : (g : Matrix (Fin 2) (Fin 2) F⸨X⸩) 0 1 = 0 := by
    rw [← hu, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_ne]
    decide
  have hpow : (((M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1) : F⸨X⸩) = 0 := hzero
  have hentry : (M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1 = 0 :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by rw [map_zero]; exact hpow)
  change _ ∣ (M.val : Matrix (Fin 2) (Fin 2) F⟦X⟧) 0 1
  rw [hentry]
  exact dvd_zero _

private theorem principalProjective_comap_deep (n : ℕ) :
    (principalProjectiveDeep F n).comap (principalProjectiveMap F) =
      integralPrincipalDeep F n := by
  ext M
  constructor
  · rintro ⟨N,hN,h⟩
    have hk : N⁻¹*M ∈ (principalProjectiveMap F).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have hh := (integralPrincipalDeep F n).mul_mem hN
      (principalProjective_ker_le_deep F n hk)
    simpa only [mul_inv_cancel_left] using hh
  · intro hM
    exact ⟨M,hM,rfl⟩

/-- The genuine projective subgroup index. This proves that taking the
projective image does not collapse any of the q^n integral root cosets.
Identification of the image subgroup with a conjugate intersection and
transfer to Haar measure remain separate. -/
theorem principalProjective_index [Fintype F] (n : ℕ) :
    Nat.card (principalInfinity F ⧸ principalProjectiveDeep F n) = (Fintype.card F)^n := by
  rw [← Nat.card_congr (cosetOfSurjective _ (principalProjective_surj F)
    (principalProjectiveDeep F n)), principalProjective_comap_deep, integralPrincipal_index]

end OddTwin.Track4

#print axioms OddTwin.Track4.principalProjective_index
