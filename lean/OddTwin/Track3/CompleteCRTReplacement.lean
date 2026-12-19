module

public import OddTwin.Track3.KloostermanCRT

/-!
# Explicit complete distinct-prime local replacement

The shared-prime bound remains an explicit hypothesis. This theorem says nothing
about the manuscript's unidentified centered discrepancy or short-target weights.
-/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanCRT
noncomputable section

section Single
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Literal single-factor transform at a prime coordinate. -/
def singleLocalTransform (ψ : AddChar F ℂ) (a b c k : F) : ℂ :=
  ∑ y : F, ψ (k*y) * weightedKl₃ ψ a b (c*y)

/-- The nonzero-frequency transform is q times a rank-two sum, with exact sign. -/
theorem singleLocalTransform_eq_rank_two (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    (a b : F) {c k : F} (hc : c ≠ 0) (hk : k ≠ 0) :
    singleLocalTransform ψ a b c k =
      (Fintype.card F : ℂ)*∑ u : Fˣ, ψ (a*(u:F)+b*(-c/(k*(u:F)))) := by
  rw [singleLocalTransform, weightedKl₃_fourier ψ hp, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  let v₀ : Fˣ := Units.mk0 (-c/(k*(u:F)))
    (div_ne_zero (neg_ne_zero.mpr hc) (mul_ne_zero hk u.ne_zero))
  have hiff (v : Fˣ) : k+c*(((u*v)⁻¹:Fˣ):F)=0 ↔ v=v₀ := by
    rw [Units.ext_iff]
    change k+c*(((u*v)⁻¹:Fˣ):F)=0 ↔ (v:F)= -c/(k*(u:F))
    rw [Units.val_inv_eq_inv_val, Units.val_mul, ← div_eq_mul_inv,
      add_div' c k _ (mul_ne_zero u.ne_zero v.ne_zero), div_eq_zero_iff,
      eq_div_iff (mul_ne_zero hk u.ne_zero)]
    simp only [mul_ne_zero u.ne_zero v.ne_zero, or_false]
    constructor <;> intro h <;> linear_combination h
  simp only [hiff]
  rw [sum_eq_single v₀]
  · simp [v₀, mul_comm]
  · intro v _ hv
    simp [hv]
  · intro hn
    exact (hn (mem_univ _)).elim

omit [DecidableEq F] in
private theorem norm_char_value (ψ : AddChar F ℂ) (x : F) : ‖ψ x‖=1 := by
  have h : ψ x * star (ψ x) = 1 := by
    rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj,
      ← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one]
  have hn : ‖ψ x‖^2 = 1 := by
    simpa only [pow_two, norm_mul, norm_star, norm_one] using congrArg norm h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp hn

theorem norm_singleLocalTransform_le (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    (a b : F) {c k : F} (hc : c ≠ 0) (hk : k ≠ 0) :
    ‖singleLocalTransform ψ a b c k‖ ≤ (Fintype.card F : ℝ)*((Fintype.card F : ℝ)-1) := by
  rw [singleLocalTransform_eq_rank_two ψ hp a b hc hk, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ u : Fˣ, ‖ψ (a*(u:F)+b*(-c/(k*(u:F))))‖ := norm_sum_le _ _
    _ = (Fintype.card F : ℝ)-1 := by
      simp only [norm_char_value ψ, sum_const, card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem singleLocalTransform_zero (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    (a b : F) {c : F} (hc : c ≠ 0) :
    singleLocalTransform ψ a b c 0 = 0 := by
  simpa only [singleLocalTransform, zero_mul, ψ.map_zero_eq_one, one_mul] using
    weightedKl₃_zero_frequency_vanish ψ hp a b hc

end Single

section Distinct
variable {F G H : Type*} [Field G] [Field H]
  [Fintype F] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

/-- Fully specified complete three-coordinate product, after CRT transport. -/
def completeDistinctProduct (shared : F → ℂ)
    (ψG : AddChar G ℂ) (a b c k : G)
    (ψH : AddChar H ℂ) (A B C K : H) : ℂ :=
  ∑ y : F × G × H,
    shared y.1 * (ψG (k*y.2.1)*weightedKl₃ ψG a b (c*y.2.1)) *
      (ψH (K*y.2.2)*weightedKl₃ ψH A B (C*y.2.2))

theorem completeDistinctProduct_factor (shared : F → ℂ)
    (ψG : AddChar G ℂ) (a b c k : G)
    (ψH : AddChar H ℂ) (A B C K : H) :
    completeDistinctProduct shared ψG a b c k ψH A B C K =
      (∑ y : F, shared y)*singleLocalTransform ψG a b c k*singleLocalTransform ψH A B C K := by
  simp only [completeDistinctProduct, singleLocalTransform, Fintype.sum_prod_type]
  simp_rw [← mul_sum, ← sum_mul]
  congr 1
  simp_rw [← mul_sum]
  rw [← sum_mul]

theorem completeDistinctProduct_zero (shared : F → ℂ)
    (ψG : AddChar G ℂ) (hpG : ψG ≠ 1) (a b : G) {c k : G} (hc : c ≠ 0)
    (ψH : AddChar H ℂ) (hpH : ψH ≠ 1) (A B : H) {C K : H} (hC : C ≠ 0)
    (hzero : k=0 ∨ K=0) :
    completeDistinctProduct shared ψG a b c k ψH A B C K = 0 := by
  rw [completeDistinctProduct_factor]
  rcases hzero with rfl | rfl
  · rw [singleLocalTransform_zero ψG hpG a b hc, mul_zero, zero_mul]
  · rw [singleLocalTransform_zero ψH hpH A B hC, mul_zero]

/-- This theorem is conditional in precisely the shared-prime factor. Substituting
8·Q₁^(5/2) is legitimate only after verifying that it is the allowed GOS correlation
or one of the bounded one-zero cases. -/
theorem norm_completeDistinctProduct_le (shared : F → ℂ)
    (ψG : AddChar G ℂ) (hpG : ψG ≠ 1) (a b : G) {c k : G} (hc : c ≠ 0) (hk : k ≠ 0)
    (ψH : AddChar H ℂ) (hpH : ψH ≠ 1) (A B : H) {C K : H} (hC : C ≠ 0) (hK : K ≠ 0)
    {X : ℝ} (hX : ‖∑ y : F, shared y‖ ≤ X) :
    ‖completeDistinctProduct shared ψG a b c k ψH A B C K‖ ≤
      X*((Fintype.card G : ℝ)*((Fintype.card G : ℝ)-1))*
        ((Fintype.card H : ℝ)*((Fintype.card H : ℝ)-1)) := by
  rw [completeDistinctProduct_factor, norm_mul, norm_mul]
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hG := norm_singleLocalTransform_le ψG hpG a b hc hk
  have hH := norm_singleLocalTransform_le ψH hpH A B hC hK
  apply mul_le_mul _ hH (norm_nonneg _) (mul_nonneg hX0 ((norm_nonneg _).trans hG))
  exact mul_le_mul hX hG (norm_nonneg _) hX0

end Distinct
end
end OddTwin.KloostermanCRT
#print axioms OddTwin.KloostermanCRT.singleLocalTransform_eq_rank_two
#print axioms OddTwin.KloostermanCRT.norm_singleLocalTransform_le
#print axioms OddTwin.KloostermanCRT.completeDistinctProduct_zero
#print axioms OddTwin.KloostermanCRT.norm_completeDistinctProduct_le
