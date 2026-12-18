module

public import OddTwin.Certs.SchurWeylBridge

/-!
# Character Reynolds operator on word coordinates

This module reconstructs the averaging statements lost from the former
version of the coordinate bridge. It is not required by the other
recovered modules.
-/

public section

open Equiv

namespace OddTwin.Certs.SchurWeyl

noncomputable section

variable {K I A : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Character-weighted Reynolds averaging on permutation word coordinates. -/
def average (χ : Perm I →* Kˣ) : Module.End K ((I → A) → K) where
  toFun v w := (Fintype.card (Perm I) : K)⁻¹ *
    ∑ s : Perm I, (χ s : K) * v (permuteWord s.symm w)
  map_add' u v := by
    funext w
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext w
    change (Fintype.card (Perm I) : K)⁻¹ *
      (∑ s : Perm I, (χ s : K) * (c * v (permuteWord s.symm w))) =
      c * ((Fintype.card (Perm I) : K)⁻¹ *
        (∑ s : Perm I, (χ s : K) * v (permuteWord s.symm w)))
    simp_rw [mul_left_comm (↑(χ _) : K) c, ← Finset.mul_sum]
    ring

theorem average_apply (χ : Perm I →* Kˣ) (v : (I → A) → K) (w : I → A) :
    average χ v w = (Fintype.card (Perm I) : K)⁻¹ *
      ∑ s : Perm I, (χ s : K) * v (permuteWord s.symm w) := by rfl

theorem average_mem (χ : Perm I →* Kˣ) (v : (I → A) → K) :
    average χ v ∈ twistedWords χ := by
  rw [mem_twistedWords]
  intro t w
  rw [average_apply, average_apply]
  calc
    _ = (Fintype.card (Perm I) : K)⁻¹ *
        ∑ s : Perm I, (χ t : K) * ((χ s : K) * v (permuteWord s.symm w)) := by
      apply congrArg ((Fintype.card (Perm I) : K)⁻¹ * ·)
      apply Fintype.sum_equiv (Equiv.mulLeft t.symm)
      intro s
      change (χ s : K) * v (permuteWord s.symm (permuteWord t w)) =
        (χ t : K) * ((χ (t.symm * s) : K) * v (permuteWord (t.symm * s).symm w))
      rw [← permuteWord_mul, show (t.symm * s).symm = s.symm * t by rfl,
        ← mul_assoc, ← Units.val_mul, ← map_mul, ← mul_assoc,
        show t * t.symm = 1 from mul_inv_cancel t, one_mul]
    _ = _ := by rw [← Finset.mul_sum]; ring

variable [CharZero K]

theorem average_eq_of_mem (χ : Perm I →* Kˣ) {v : (I → A) → K}
    (hv : v ∈ twistedWords χ) : average χ v = v := by
  funext w
  rw [average_apply]
  have h (s : Perm I) : (χ s : K) * v (permuteWord s.symm w) = v w := by
    rw [(mem_twistedWords _ _).mp hv, ← mul_assoc, ← Units.val_mul, ← map_mul,
      show s * s.symm = 1 from mul_inv_cancel s, map_one, Units.val_one, one_mul]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem average_idempotent (χ : Perm I →* Kˣ) :
    (average (A := A) χ).comp (average χ) = average χ := by
  apply LinearMap.ext
  intro v
  exact average_eq_of_mem χ (average_mem χ v)

theorem range_average (χ : Perm I →* Kˣ) :
    LinearMap.range (average (A := A) χ) = twistedWords χ := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact average_mem χ w
  · intro hv
    exact ⟨v, average_eq_of_mem χ hv⟩

end
end OddTwin.Certs.SchurWeyl
