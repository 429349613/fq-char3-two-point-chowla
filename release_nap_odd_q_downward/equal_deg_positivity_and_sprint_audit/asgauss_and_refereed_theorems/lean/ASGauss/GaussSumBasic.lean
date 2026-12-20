import ASGauss.QuadChar

/-!
# Quadratic Gauss Sum Laws over Odd Finite Fields (Author: nap)
Proves `quadGauss_eq_sum_quadChar`, `quadGauss_scale`, `star_quadGauss`,
`quadGauss_mul_star`, `quadGauss_sq`, `quadGauss_ne_zero`, and `norm_quadGauss`.
-/

open scoped BigOperators Classical

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [CharP K p]

lemma quadGauss_eq_sum_quadChar (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) :
    quadGauss ψ₀ = ∑ b : K, quadChar b * ψ₀ b := by
  unfold quadGauss
  have hfib : ∑ a : K, ψ₀ (a ^ 2) =
      ∑ b : K, ((Finset.univ.filter fun a : K => a ^ 2 = b).card : ℂ) * ψ₀ b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : K => a ^ 2) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ a ∈ Finset.univ.filter (fun a : K => a ^ 2 = b), ψ₀ (a ^ 2)
        = ∑ _a ∈ Finset.univ.filter (fun a : K => a ^ 2 = b), ψ₀ b :=
          Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hfib]
  simp_rw [card_sq_eq hp, add_mul, one_mul, Finset.sum_add_distrib,
    sum_addChar_eq_zero hψ, zero_add]

lemma quadGauss_scale (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {a : K} (ha : a ≠ 0) : ∑ x : K, ψ₀ (a * x ^ 2) = quadChar a * quadGauss ψ₀ := by
  have hne := twistAddChar_ne_one hψ ha
  calc ∑ x : K, ψ₀ (a * x ^ 2)
      = quadGauss (twistAddChar ψ₀ a) := by
          simp [quadGauss, twistAddChar, AddChar.mulShift_apply]
    _ = ∑ b : K, quadChar b * ψ₀ (a * b) := by
          rw [quadGauss_eq_sum_quadChar hp hne]; simp [twistAddChar, AddChar.mulShift_apply]
    _ = ∑ c : K, quadChar (a⁻¹ * c) * ψ₀ c := by
          simpa [← mul_assoc, mul_inv_cancel₀ ha] using
            (Equiv.sum_comp (Equiv.mulLeft₀ a⁻¹ (inv_ne_zero ha)) (fun b => quadChar b * ψ₀ (a * b))).symm
    _ = quadChar a * ∑ c : K, quadChar c * ψ₀ c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [quadChar_mul hp, quadChar_inv hp]; ring
    _ = quadChar a * quadGauss ψ₀ := by rw [← quadGauss_eq_sum_quadChar hp hψ]

lemma quadGauss_twist (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {a : K} (ha : a ≠ 0) : quadGauss (twistAddChar ψ₀ a) = quadChar a * quadGauss ψ₀ := by
  simpa [quadGauss, twistAddChar, AddChar.mulShift_apply] using quadGauss_scale hp hψ ha

lemma star_quadGauss (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) :
    star (quadGauss ψ₀) = quadChar (-1 : K) * quadGauss ψ₀ := by
  calc star (quadGauss ψ₀)
      = ∑ a : K, star (ψ₀ (a ^ 2)) := by simp [quadGauss]
    _ = ∑ a : K, ψ₀ ((-1 : K) * a ^ 2) :=
          Finset.sum_congr rfl fun a _ => by rw [← addChar_neg_eq_star]; simp
    _ = quadChar (-1 : K) * quadGauss ψ₀ :=
          quadGauss_scale hp hψ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))

lemma quadGauss_mul_star (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) :
    quadGauss ψ₀ * star (quadGauss ψ₀) = (Fintype.card K : ℂ) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hp
  calc quadGauss ψ₀ * star (quadGauss ψ₀)
      = ∑ x : K, ∑ y : K, ψ₀ (x ^ 2 - y ^ 2) := by
        simp only [quadGauss, star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← addChar_neg_eq_star, ← AddChar.map_add_eq_mul, sub_eq_add_neg, add_comm]
    _ = ∑ u : K, ∑ v : K, ψ₀ (u * v) := by
        let e : K × K ≃ K × K :=
          { toFun := fun q => (q.1 - q.2, q.1 + q.2)
            invFun := fun q => ((q.1 + q.2) / 2, (q.2 - q.1) / 2)
            left_inv := fun ⟨x, y⟩ => by ext <;> field_simp <;> ring
            right_inv := fun ⟨u, v⟩ => by ext <;> field_simp <;> ring }
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        calc ∑ q : K × K, ψ₀ (q.1 ^ 2 - q.2 ^ 2)
            = ∑ q : K × K, ψ₀ ((e q).1 * (e q).2) :=
                Finset.sum_congr rfl fun ⟨x, y⟩ _ => by simp [e]; congr 1; ring
          _ = ∑ q : K × K, ψ₀ (q.1 * q.2) := Equiv.sum_comp e (fun q : K × K => ψ₀ (q.1 * q.2))
    _ = (Fintype.card K : ℂ) := by
        simp_rw [sum_addChar_mul hψ]; simp

lemma quadGauss_sq (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) :
    quadGauss ψ₀ ^ 2 = quadChar (-1 : K) * (Fintype.card K : ℂ) := by
  have hs := star_quadGauss hp hψ
  have hm := quadGauss_mul_star hp hψ
  have hsq := quadChar_sq (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))
  calc quadGauss ψ₀ ^ 2
      = (quadChar (-1 : K) * quadChar (-1 : K)) * quadGauss ψ₀ ^ 2 := by rw [hsq, one_mul]
    _ = quadChar (-1 : K) * (quadGauss ψ₀ * (quadChar (-1 : K) * quadGauss ψ₀)) := by ring
    _ = quadChar (-1 : K) * (Fintype.card K : ℂ) := by rw [← hs, hm]

lemma quadGauss_ne_zero (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) :
    quadGauss ψ₀ ≠ 0 := by
  intro h
  have hm := quadGauss_mul_star hp hψ
  rw [h, zero_mul] at hm
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hm.symm

lemma norm_quadGauss (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) :
    ‖quadGauss ψ₀‖ = Real.sqrt (Fintype.card K : ℝ) := by
  have hm := quadGauss_mul_star hp hψ
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hm
  have hr : ‖quadGauss ψ₀‖ ^ 2 = (Fintype.card K : ℝ) := by exact_mod_cast hm
  rw [← Real.sqrt_sq (norm_nonneg _), hr]

lemma neg_quadGauss_mul_star (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) :
    (-quadGauss ψ₀) * star (-quadGauss ψ₀) = (Fintype.card K : ℂ) := by
  simpa using quadGauss_mul_star hp hψ

end

end ASGauss
