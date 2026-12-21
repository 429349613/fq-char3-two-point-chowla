import NapNewTheorems.FrobeniusFibre
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Wave S20 Theorem 1: algebraic core of the `q`-van der Corput step (Author: nap)

Source: `S20_ALIEN_MECHANISMS_REPORT.md` §2 (Theorem 1, proof steps 1 and 2).

The characteristic-`p` polynomial facts (`F = I(H) + G ^ p` has `F' = H` for every `G`;
`(G + k * H₁) ^ p = G ^ p + k ^ p * H₁ ^ p`; `(G + k * H₁) ^ p ≡ G ^ p (mod H₁)`) live in
`NapNewTheorems/FrobeniusFibre.lean`. This file adds:

* `frobenius_inverse_reduction`: the exact `Frob_p⁻¹` reduction
  `χ_H(I + G ^ p) = χ_H(r + G)` whenever `r ^ p ≡ I (mod H)`, for any multiplicative function
  `χ_H` that is periodic modulo `H` and takes values in `{0, ±1}`, `p` odd.
* `vdc_cauchy_schwarz`: the exact subgroup `q`-van der Corput (`A`-process) inequality
  `|∑_{G ∈ V} a(G) b(G)|² ≤ (|V| / |K|²) ∑_{G ∈ V} |∑_{k ∈ K} b(G + σ_k)|²`
  for a finite set `V` stable under the shifts `σ_k` and a `1`-bounded shift-invariant `a`;
  `sum_norm_sq_sum_shift` expands the right-hand side into the correlation sum
  `∑_{k₀, k₁ ∈ K} ∑_{G ∈ V} b(G + σ_{k₀}) conj b(G + σ_{k₁})` of the report.
* `qvdc_step`, `qvdc_step_frobenius`: the instantiation to `V_m = F[X]_{< m}`,
  `K₁ = F[X]_{< m - deg H₁}`, `σ_k = k * H₁` over a finite field `F`, where
  `a(G) = χ_{H₁}(Q(G ^ p))` factors out identically.
-/

namespace NapNewTheorems

open Polynomial

open scoped ComplexConjugate

/-! ## 1. The `Frob_p⁻¹` reduction -/

section FrobeniusInverse

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- **Exact `Frob_p⁻¹` reduction** (`S20_ALIEN_MECHANISMS_REPORT.md` §2, Step 1). Let `χ` be a
multiplicative function on `R[X]`, periodic modulo `H`, with values in `{0, 1, -1}` (for
instance the quadratic residue symbol modulo a squarefree `H`), and let `p` be an odd prime with
`char R = p`. If `r ^ p ≡ I (mod H)` then `χ(I + G ^ p) = χ(r + G)` for every `G`. -/
theorem frobenius_inverse_reduction (hp2 : p ≠ 2) {H I r : R[X]} (hr : H ∣ r ^ p - I)
    (χ : R[X] → ℤ) (hmul : ∀ A B, χ (A * B) = χ A * χ B)
    (hper : ∀ A A', H ∣ A - A' → χ A = χ A')
    (hval : ∀ A, χ A = 0 ∨ χ A = 1 ∨ χ A = -1) (G : R[X]) :
    χ (I + G ^ p) = χ (r + G) := by
  have hp : p.Prime := Fact.out
  have h1 : χ ((r + G) ^ p) = χ (I + G ^ p) := by
    refine hper _ _ ?_
    rw [add_pow_char]
    have h0 : r ^ p + G ^ p - (I + G ^ p) = r ^ p - I := by ring
    rw [h0]
    exact hr
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ A : R[X], χ (A ^ n) = χ A ^ n := by
    intro n hn A
    induction n, hn using Nat.le_induction with
    | base => rw [pow_one, pow_one]
    | succ n _ ih => rw [pow_succ, hmul, ih, pow_succ]
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h3 : χ (r + G) ^ p = χ (r + G) := by
    rcases hval (r + G) with h | h | h
    · rw [h, zero_pow hp.ne_zero]
    · rw [h, one_pow]
    · rw [h, hodd.neg_one_pow]
  rw [← h1, hpow p hp.one_le, h3]

end FrobeniusInverse

/-! ## 2. The abstract `q`-van der Corput Cauchy–Schwarz step -/

section VdC

variable {M κ : Type*} [AddCommGroup M]

/-- Summation over a finite set `V` is invariant under a shift that maps `V` into itself. -/
theorem sum_shift_eq (V : Finset M) (s : M) (hV : ∀ G ∈ V, G + s ∈ V) (F : M → ℂ) :
    ∑ G ∈ V, F (G + s) = ∑ G ∈ V, F G := by
  classical
  have himg : V.image (fun G => G + s) = V := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hV) ?_
    rw [Finset.card_image_of_injective _ (add_left_injective s)]
  calc ∑ G ∈ V, F (G + s) = ∑ G' ∈ V.image (fun G => G + s), F G' :=
        (Finset.sum_image fun x _ y _ hxy => add_left_injective s hxy).symm
    _ = ∑ G ∈ V, F G := by rw [himg]

/-- **Exact subgroup `q`-van der Corput inequality** (`S20_ALIEN_MECHANISMS_REPORT.md` §2,
Step 2). Let `V` be a finite subset of an abelian group that is stable under the shifts `σ_k`,
`k ∈ K` (zero boundary error), `a` a `1`-bounded function with `a(G + σ_k) = a(G)` on `V`, and
`b` arbitrary. Then
`|∑_{G ∈ V} a(G) b(G)|² ≤ (|V| / |K|²) ∑_{G ∈ V} |∑_{k ∈ K} b(G + σ_k)|²`. -/
theorem vdc_cauchy_schwarz (V : Finset M) (K : Finset κ) (hK : K.Nonempty) (σ : κ → M)
    (hV : ∀ k ∈ K, ∀ G ∈ V, G + σ k ∈ V) (a b : M → ℂ) (ha : ∀ G ∈ V, ‖a G‖ ≤ 1)
    (hinv : ∀ k ∈ K, ∀ G ∈ V, a (G + σ k) = a G) :
    ‖∑ G ∈ V, a G * b G‖ ^ 2 ≤
      (V.card : ℝ) / (K.card : ℝ) ^ 2 * ∑ G ∈ V, ‖∑ k ∈ K, b (G + σ k)‖ ^ 2 := by
  have hKpos : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr hK
  have hshift : ∀ k ∈ K, ∑ G ∈ V, a G * b G = ∑ G ∈ V, a G * b (G + σ k) := by
    intro k hk
    calc ∑ G ∈ V, a G * b G = ∑ G ∈ V, a (G + σ k) * b (G + σ k) :=
          (sum_shift_eq V (σ k) (hV k hk) fun G => a G * b G).symm
      _ = ∑ G ∈ V, a G * b (G + σ k) :=
          Finset.sum_congr rfl fun G hG => by rw [hinv k hk G hG]
  have havg : (K.card : ℂ) * ∑ G ∈ V, a G * b G = ∑ G ∈ V, a G * ∑ k ∈ K, b (G + σ k) := by
    calc (K.card : ℂ) * ∑ G ∈ V, a G * b G = ∑ _k ∈ K, ∑ G ∈ V, a G * b G := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ K, ∑ G ∈ V, a G * b (G + σ k) := Finset.sum_congr rfl hshift
      _ = ∑ G ∈ V, ∑ k ∈ K, a G * b (G + σ k) := Finset.sum_comm
      _ = ∑ G ∈ V, a G * ∑ k ∈ K, b (G + σ k) :=
          Finset.sum_congr rfl fun G _ => (Finset.mul_sum _ _ _).symm
  have hnorm : (K.card : ℝ) * ‖∑ G ∈ V, a G * b G‖ ≤ ∑ G ∈ V, ‖∑ k ∈ K, b (G + σ k)‖ := by
    calc (K.card : ℝ) * ‖∑ G ∈ V, a G * b G‖ = ‖(K.card : ℂ) * ∑ G ∈ V, a G * b G‖ := by
          rw [norm_mul, Complex.norm_natCast]
      _ = ‖∑ G ∈ V, a G * ∑ k ∈ K, b (G + σ k)‖ := by rw [havg]
      _ ≤ ∑ G ∈ V, ‖a G * ∑ k ∈ K, b (G + σ k)‖ := norm_sum_le _ _
      _ ≤ ∑ G ∈ V, ‖∑ k ∈ K, b (G + σ k)‖ := Finset.sum_le_sum fun G hG => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (ha G hG)
  have hcs : (∑ G ∈ V, ‖∑ k ∈ K, b (G + σ k)‖) ^ 2 ≤
      (V.card : ℝ) * ∑ G ∈ V, ‖∑ k ∈ K, b (G + σ k)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have h1 : ((K.card : ℝ) * ‖∑ G ∈ V, a G * b G‖) ^ 2 ≤
      (V.card : ℝ) * ∑ G ∈ V, ‖∑ k ∈ K, b (G + σ k)‖ ^ 2 :=
    (pow_le_pow_left₀ (mul_nonneg hKpos.le (norm_nonneg _)) hnorm 2).trans hcs
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hKpos 2)]
  calc ‖∑ G ∈ V, a G * b G‖ ^ 2 * (K.card : ℝ) ^ 2
      = ((K.card : ℝ) * ‖∑ G ∈ V, a G * b G‖) ^ 2 := by ring
    _ ≤ (V.card : ℝ) * ∑ G ∈ V, ‖∑ k ∈ K, b (G + σ k)‖ ^ 2 := h1

/-- Expansion of the right-hand side of the van der Corput inequality into the correlation sum
`∑_{k₀, k₁ ∈ K} ∑_{G ∈ V} b(G + σ_{k₀}) conj b(G + σ_{k₁})` of the report. -/
theorem sum_norm_sq_sum_shift (V : Finset M) (K : Finset κ) (σ : κ → M) (b : M → ℂ) :
    ((∑ G ∈ V, ‖∑ k ∈ K, b (G + σ k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₀ ∈ K, ∑ k₁ ∈ K, ∑ G ∈ V, b (G + σ k₀) * conj (b (G + σ k₁)) := by
  push_cast
  simp only [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₀ _ => ?_
  rw [Finset.sum_comm]

/-- The van der Corput inequality with the correlation sum on the right-hand side, exactly as
displayed in `S20_ALIEN_MECHANISMS_REPORT.md` §2, Step 2. -/
theorem vdc_cauchy_schwarz_correlation (V : Finset M) (K : Finset κ) (hK : K.Nonempty)
    (σ : κ → M) (hV : ∀ k ∈ K, ∀ G ∈ V, G + σ k ∈ V) (a b : M → ℂ) (ha : ∀ G ∈ V, ‖a G‖ ≤ 1)
    (hinv : ∀ k ∈ K, ∀ G ∈ V, a (G + σ k) = a G) :
    ‖∑ G ∈ V, a G * b G‖ ^ 2 ≤
      (V.card : ℝ) / (K.card : ℝ) ^ 2 *
        (∑ k₀ ∈ K, ∑ k₁ ∈ K, ∑ G ∈ V, b (G + σ k₀) * conj (b (G + σ k₁))).re := by
  rw [← sum_norm_sq_sum_shift, Complex.ofReal_re]
  exact vdc_cauchy_schwarz V K hK σ hV a b ha hinv

end VdC

/-! ## 3. Instantiation to polynomial boxes over a finite field -/

section PolyBox

variable (F : Type*) [Field F] [Fintype F]

theorem finite_setOf_degree_lt (m : ℕ) : {G : F[X] | G.degree < m}.Finite := by
  have hfin : ((degreeLT F m : Submodule F F[X]) : Set F[X]).Finite := by
    have : Finite (degreeLT F m) := Finite.of_equiv _ (degreeLTEquiv F m).symm.toEquiv
    exact Set.finite_coe_iff.mp this
  refine hfin.subset fun G hG => ?_
  rw [SetLike.mem_coe, mem_degreeLT]
  exact hG

/-- The box `V_m = F[X]_{< m}` of polynomials of degree `< m` over a finite field, as a finset. -/
noncomputable def polyBox (m : ℕ) : Finset F[X] := (finite_setOf_degree_lt F m).toFinset

variable {F}

@[simp]
theorem mem_polyBox {m : ℕ} {G : F[X]} : G ∈ polyBox F m ↔ G.degree < m := by
  unfold polyBox
  rw [Set.Finite.mem_toFinset]
  rfl

/-- `|V_m| = q ^ m`. -/
theorem card_polyBox (m : ℕ) : (polyBox F m).card = Fintype.card F ^ m := by
  classical
  have h1 : (polyBox F m).card = Nat.card (degreeLT F m) := by
    unfold polyBox
    rw [← Set.ncard_eq_toFinset_card _ (finite_setOf_degree_lt F m), ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun G => mem_degreeLT.symm)
  rw [h1, Nat.card_congr (degreeLTEquiv F m).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

theorem polyBox_nonempty (m : ℕ) : (polyBox F m).Nonempty :=
  ⟨0, by rw [mem_polyBox, degree_zero]; exact WithBot.bot_lt_coe m⟩

/-- `V_m` is stable under the shifts `G ↦ G + k * H₁`, `deg k < m - deg H₁`
("shifting `G ↦ G + k₁ H₁` permutes `V_m` bijectively with zero boundary error"). -/
theorem add_mul_mem_polyBox {m : ℕ} {H₁ : F[X]} (hdeg : H₁.natDegree ≤ m) {k G : F[X]}
    (hk : k ∈ polyBox F (m - H₁.natDegree)) (hG : G ∈ polyBox F m) :
    G + k * H₁ ∈ polyBox F m := by
  rw [mem_polyBox] at hk hG ⊢
  refine (degree_add_le _ _).trans_lt (max_lt hG ?_)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [zero_mul, degree_zero]
    exact WithBot.bot_lt_coe m
  rcases eq_or_ne H₁ 0 with rfl | hH0
  · rw [mul_zero, degree_zero]
    exact WithBot.bot_lt_coe m
  rw [degree_eq_natDegree (mul_ne_zero hk0 hH0), natDegree_mul hk0 hH0]
  rw [degree_eq_natDegree hk0] at hk
  have hk' : k.natDegree < m - H₁.natDegree := by exact_mod_cast hk
  exact_mod_cast (by omega : k.natDegree + H₁.natDegree < m)

/-- **The `q`-van der Corput step on `V_m`** (`S20_ALIEN_MECHANISMS_REPORT.md` §2, Step 2).
Let `F` be a finite field with `q` elements, `deg H₁ ≤ m`, `a` a `1`-bounded function on `F[X]`
that is periodic modulo `H₁`, and `b` arbitrary. With `K₁ = F[X]_{< m - deg H₁}`,
`|∑_{G ∈ V_m} a(G) b(G)|² ≤ (|V_m| / |K₁|²) ∑_{G ∈ V_m} |∑_{k ∈ K₁} b(G + k H₁)|²`,
where `|V_m| = q^m` and `|K₁| = q^{m - deg H₁}`. -/
theorem qvdc_step {m : ℕ} {H₁ : F[X]} (hdeg : H₁.natDegree ≤ m) (a b : F[X] → ℂ)
    (ha : ∀ G, ‖a G‖ ≤ 1) (hper : ∀ G G' : F[X], H₁ ∣ G - G' → a G = a G') :
    ‖∑ G ∈ polyBox F m, a G * b G‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ m / ((Fintype.card F : ℝ) ^ (m - H₁.natDegree)) ^ 2 *
        ∑ G ∈ polyBox F m, ‖∑ k ∈ polyBox F (m - H₁.natDegree), b (G + k * H₁)‖ ^ 2 := by
  have h := vdc_cauchy_schwarz (polyBox F m) (polyBox F (m - H₁.natDegree))
    (polyBox_nonempty _) (fun k : F[X] => k * H₁)
    (fun k hk G hG => add_mul_mem_polyBox hdeg hk hG) a b (fun G _ => ha G)
    (fun k _ G _ => hper _ _ (by rw [add_sub_cancel_left]; exact dvd_mul_left _ _))
  rw [card_polyBox, card_polyBox] at h
  push_cast at h
  exact h

/-- **The `q`-van der Corput step on a Frobenius fibre.** With `a(G) = χ(Q(G ^ p))` for a
`1`-bounded `χ` that is periodic modulo `H₁` and an arbitrary polynomial expression `Q`
(for instance `Q(Y) = ∏_j (I(H) + h_j + Y)`): since `(G + k H₁) ^ p ≡ G ^ p (mod H₁)`, the factor
`χ_{H₁}` "factors out identically" and
`|∑_{G ∈ V_m} χ(Q(G^p)) b(G)|² ≤ (|V_m| / |K₁|²) ∑_{G ∈ V_m} |∑_{k ∈ K₁} b(G + k H₁)|²`. -/
theorem qvdc_step_frobenius (p : ℕ) {m : ℕ} {H₁ : F[X]} (hdeg : H₁.natDegree ≤ m)
    (χ : F[X] → ℂ) (hχ : ∀ A, ‖χ A‖ ≤ 1) (hχper : ∀ A A' : F[X], H₁ ∣ A - A' → χ A = χ A')
    (Q : F[X][X]) (b : F[X] → ℂ) :
    ‖∑ G ∈ polyBox F m, χ (Q.eval (G ^ p)) * b G‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ m / ((Fintype.card F : ℝ) ^ (m - H₁.natDegree)) ^ 2 *
        ∑ G ∈ polyBox F m, ‖∑ k ∈ polyBox F (m - H₁.natDegree), b (G + k * H₁)‖ ^ 2 :=
  qvdc_step hdeg (fun G => χ (Q.eval (G ^ p))) b (fun _ => hχ _) fun G G' hGG' =>
    hχper _ _ ((hGG'.trans (sub_dvd_pow_sub_pow G G' p)).trans (sub_dvd_eval_sub _ _ Q))

end PolyBox

end NapNewTheorems
