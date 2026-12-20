import ASGauss.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Quadratic Character & Additive Character Orthogonality (Author: nap)
Proves basic identities for `quadChar` and `AddChar` over any odd finite field `K`.
-/

open scoped BigOperators Classical

namespace ASGauss

noncomputable section

section CharBasic

variable {K : Type*} [Field K] [Fintype K]

lemma addChar_norm_one (ψ₀ : AddChar K ℂ) (a : K) : ‖ψ₀ a‖ = 1 := by
  have hpow : ψ₀ a ^ Fintype.card K = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]; simp [nsmul_eq_mul]
  have hn : ‖ψ₀ a‖ ^ Fintype.card K = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn

lemma addChar_ne_zero (ψ₀ : AddChar K ℂ) (a : K) : ψ₀ a ≠ 0 := by
  intro h; have h1 := addChar_norm_one ψ₀ a; rw [h, norm_zero] at h1; norm_num at h1

lemma addChar_neg_eq_star (ψ₀ : AddChar K ℂ) (a : K) : ψ₀ (-a) = star (ψ₀ a) := by
  have h1 : ψ₀ a * ψ₀ (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : ψ₀ a * star (ψ₀ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, addChar_norm_one]; norm_num
  exact mul_left_cancel₀ (addChar_ne_zero ψ₀ a) (h1.trans h2.symm)

lemma twistAddChar_ne_one {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) {a : K} (ha : a ≠ 0) :
    twistAddChar ψ₀ a ≠ 1 := by
  intro h
  have ⟨b, hb⟩ : ∃ b : K, ψ₀ b ≠ 1 := by
    by_contra hh; push Not at hh; exact hψ (DFunLike.ext _ _ hh)
  have hval := congrArg (fun f : AddChar K ℂ => f (a⁻¹ * b)) h
  simp [twistAddChar, AddChar.mulShift_apply, ← mul_assoc, mul_inv_cancel₀ ha] at hval
  exact hb hval

lemma sum_addChar_eq_zero {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) : ∑ a : K, ψ₀ a = 0 := by
  have ⟨b, hb⟩ : ∃ b : K, ψ₀ b ≠ 1 := by
    by_contra h; push Not at h; exact hψ (DFunLike.ext _ _ h)
  have hshift : ψ₀ b * ∑ a : K, ψ₀ a = ∑ a : K, ψ₀ a := by
    rw [Finset.mul_sum]
    simpa [AddChar.map_add_eq_mul] using Equiv.sum_comp (Equiv.addLeft b) (fun a : K => ψ₀ a)
  exact (mul_eq_zero.mp (by linear_combination hshift : (ψ₀ b - 1) * _ = 0)).resolve_left
    (sub_ne_zero.mpr hb)

lemma sum_addChar_mul {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) (c : K) :
    ∑ a : K, ψ₀ (c * a) = if c = 0 then (Fintype.card K : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc]
  · exact sum_addChar_eq_zero (twistAddChar_ne_one hψ hc)

end CharBasic

section QuadCharBasic

variable {K : Type*} [Field K]

lemma two_ne_zero_of_odd {p : ℕ} [CharP K p] (hp : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
  rcases CharP.char_is_prime_or_zero K p with hpr | rfl
  · exact hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hd)
  · simp at hd

lemma quadChar_zero : quadChar (0 : K) = 0 := by simp [quadChar]
lemma quadChar_one : quadChar (1 : K) = 1 := by simp [quadChar, IsSquare.one]
lemma quadChar_eq_one_or_neg_one {a : K} (ha : a ≠ 0) : quadChar a = 1 ∨ quadChar a = -1 := by
  unfold quadChar; simp only [ha, ↓reduceIte]; split_ifs <;> simp
lemma norm_quadChar_of_ne_zero {a : K} (ha : a ≠ 0) : ‖quadChar a‖ = 1 := by
  rcases quadChar_eq_one_or_neg_one ha with h | h <;> simp [h]
lemma quadChar_ne_zero {a : K} (ha : a ≠ 0) : quadChar a ≠ 0 := by
  rcases quadChar_eq_one_or_neg_one ha with h | h <;> simp [h]
lemma quadChar_sq {a : K} (ha : a ≠ 0) : quadChar a * quadChar a = 1 := by
  rcases quadChar_eq_one_or_neg_one ha with h | h <;> simp [h]
lemma star_quadChar (a : K) : star (quadChar a) = quadChar a := by unfold quadChar; split_ifs <;> simp

variable [Fintype K] {p : ℕ} [CharP K p]

lemma quadChar_eq_euler (hp : p ≠ 2) {a : K} (ha : a ≠ 0) :
    quadChar a = if a ^ (Fintype.card K / 2) = 1 then 1 else -1 := by
  have h2 : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  simp only [quadChar, ha, ↓reduceIte, FiniteField.isSquare_iff h2 ha]

lemma pow_half_eq_one_or_neg_one (hp : p ≠ 2) {a : K} (ha : a ≠ 0) :
    a ^ (Fintype.card K / 2) = 1 ∨ a ^ (Fintype.card K / 2) = -1 := by
  have hcard : Odd (Fintype.card K) := by
    obtain ⟨n, hn⟩ := FiniteField.card K p
    rw [hn.2]
    exact (Nat.Prime.odd_of_ne_two (CharP.char_is_prime K p) hp).pow
  have h2d : 2 * (Fintype.card K / 2) = Fintype.card K - 1 := by
    rcases hcard with ⟨m, hm⟩; omega
  exact sq_eq_one_iff.mp (by
    rw [← pow_mul, mul_comm, h2d]; exact FiniteField.pow_card_sub_one_eq_one a ha)

lemma quadChar_mul (hp : p ≠ 2) (a b : K) :
    quadChar (a * b) = quadChar a * quadChar b := by
  by_cases ha : a = 0; · simp [ha, quadChar]
  by_cases hb : b = 0; · simp [hb, quadChar]
  rw [quadChar_eq_euler hp (mul_ne_zero ha hb), quadChar_eq_euler hp ha,
    quadChar_eq_euler hp hb, mul_pow]
  have hne : (1 : K) ≠ -1 := fun h => two_ne_zero_of_odd hp (by linear_combination h)
  rcases pow_half_eq_one_or_neg_one hp ha with hpa | hpa <;>
    rcases pow_half_eq_one_or_neg_one hp hb with hpb | hpb <;>
    simp [hpa, hpb, hne.symm]

lemma quadChar_inv (hp : p ≠ 2) (a : K) : quadChar a⁻¹ = quadChar a := by
  by_cases ha : a = 0; · simp [ha]
  have hm : quadChar a * quadChar a⁻¹ = 1 := by
    rw [← quadChar_mul hp, mul_inv_cancel₀ ha, quadChar_one]
  calc quadChar a⁻¹ = quadChar a * (quadChar a * quadChar a⁻¹) := by
        rw [← mul_assoc, quadChar_sq ha, one_mul]
    _ = quadChar a := by rw [hm, mul_one]

lemma quadChar_sq_eq_one (hp : p ≠ 2) {a : K} (ha : a ≠ 0) : quadChar (a ^ 2) = 1 := by
  rw [sq, quadChar_mul hp, quadChar_sq ha]

lemma quadChar_pow (hp : p ≠ 2) (a : K) (n : ℕ) : quadChar (a ^ n) = quadChar a ^ n := by
  induction n with
  | zero => simp [quadChar_one]
  | succ k ih => rw [pow_succ, quadChar_mul hp, ih, pow_succ]

lemma card_sq_eq (hp : p ≠ 2) (b : K) :
    ((Finset.univ.filter fun x : K => x ^ 2 = b).card : ℂ) = 1 + quadChar b := by
  by_cases hb : b = 0
  · subst hb
    have hf : (Finset.univ.filter fun x : K => x ^ 2 = 0) = {0} := by ext x; simp
    rw [hf]; simp [quadChar]
  · simp only [quadChar, hb, ↓reduceIte]
    split_ifs with hsq
    · obtain ⟨r, rfl⟩ := hsq
      have hr : r ≠ 0 := fun h => hb (by simp [h])
      have hf : (Finset.univ.filter fun x : K => x ^ 2 = r * r) = {r, -r} := by
        ext x; simp [sq, mul_self_eq_mul_self_iff]
      have hne : r ≠ -r := fun h => two_ne_zero_of_odd hp
        ((mul_eq_zero.mp (by linear_combination h : (2 : K) * r = 0)).resolve_right hr)
      rw [hf, Finset.card_pair hne]; norm_num
    · have hf : (Finset.univ.filter fun x : K => x ^ 2 = b) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro h; exact hsq ⟨x, by rw [← sq, h]⟩
      rw [hf]; simp

end QuadCharBasic

end

end ASGauss
