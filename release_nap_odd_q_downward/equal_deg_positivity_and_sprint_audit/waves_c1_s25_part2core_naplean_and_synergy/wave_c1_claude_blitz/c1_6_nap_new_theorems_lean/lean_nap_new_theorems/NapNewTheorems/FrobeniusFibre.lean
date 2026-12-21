import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Frobenius fibres of the derivative in characteristic `p` (Author: nap)

Shared characteristic-`p` polynomial lemmas behind Wave S20 Theorem 1 (`F = I(H) + G^p`) and
Wave S24-1 (`B = B_0^p + H`):

* `derivative_pow_char`, `derivative_pow_add_char`, `derivative_derivative_pow_add_char`:
  in characteristic `p`, `(B₀ ^ p + H)' = H'` and `(B₀ ^ p + H)'' = H''`, so every differential
  expression in `B = B₀ ^ p + H` is independent of `B₀`.
* `pFreePart p B = ∑_{p ∤ n} b_n X^n`: the canonical representative `H(B)` of the Frobenius fibre
  of `B`; `derivative_pFreePart : (pFreePart p B)' = B'` and
  `pFreePart_pow_add_char : pFreePart p (B₀ ^ p + H) = H` whenever `H` is `p`-free.
* `derivative_eq_iff_exists_add_pow` (perfect fields): `F' = F₀'` iff `F = F₀ + G ^ p` for some
  `G`, and `G` is unique (`existsUnique_add_pow_of_derivative_eq`). Hence the Frobenius fibres
  `{F₀ + G ^ p}` are exactly the level sets of the derivative.
* `add_mul_pow_char`, `pow_dvd_add_mul_pow_sub_pow`, `dvd_add_mul_pow_sub_pow`: the exact shift
  identity `(G + k * H₁) ^ p = G ^ p + k ^ p * H₁ ^ p` and the congruences
  `(G + k * H₁) ^ p ≡ G ^ p (mod H₁ ^ p)`, `(G + k * H₁) ^ n ≡ G ^ n (mod H₁)`.
-/

namespace NapNewTheorems

open Polynomial

section PFreePart

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The `p`-free-exponent part `H(B) = ∑_{p ∤ n} b_n X^n` of a polynomial `B = ∑ b_n X^n`.
In characteristic `p` this is the canonical representative of the Frobenius fibre
`{B₀ ^ p + H}` containing `B`. -/
noncomputable def pFreePart (B : R[X]) : R[X] :=
  ∑ n ∈ B.support.filter (fun n => ¬ p ∣ n), monomial n (B.coeff n)

theorem coeff_pFreePart (B : R[X]) (n : ℕ) :
    (pFreePart p B).coeff n = if p ∣ n then 0 else B.coeff n := by
  classical
  simp only [pFreePart, finsetSum_coeff, coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  by_cases hp : p ∣ n <;> by_cases h0 : B.coeff n = 0 <;>
    simp [Finset.mem_filter, mem_support_iff, hp, h0]

theorem natDegree_pFreePart_le (B : R[X]) : (pFreePart p B).natDegree ≤ B.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_pFreePart]
  split_ifs
  · rfl
  · exact coeff_eq_zero_of_natDegree_lt hN

theorem pFreePart_add (A B : R[X]) : pFreePart p (A + B) = pFreePart p A + pFreePart p B := by
  ext n
  simp only [coeff_add, coeff_pFreePart]
  split_ifs <;> simp

/-- A polynomial supported on exponents prime to `p` is its own `p`-free part. -/
theorem pFreePart_eq_self {H : R[X]} (hH : ∀ n, p ∣ n → H.coeff n = 0) : pFreePart p H = H := by
  ext n
  rw [coeff_pFreePart]
  split_ifs with h
  · exact (hH n h).symm
  · rfl

/-- The `p`-free part is supported on exponents prime to `p`. -/
theorem coeff_pFreePart_of_dvd (B : R[X]) {n : ℕ} (h : p ∣ n) : (pFreePart p B).coeff n = 0 := by
  rw [coeff_pFreePart, ite_eq_left h]

end PFreePart

section CharP

variable {R : Type*} [CommRing R] (p : ℕ) [CharP R p]

/-- In characteristic `p` the derivative of a `p`-th power vanishes. -/
theorem derivative_pow_char (A : R[X]) : derivative (A ^ p) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero, C_0, zero_mul, zero_mul]

/-- **Frobenius splitting, first derivative**: `(B₀ ^ p + H)' = H'` in characteristic `p`. -/
theorem derivative_pow_add_char (B₀ H : R[X]) : derivative (B₀ ^ p + H) = derivative H := by
  rw [derivative_add, derivative_pow_char, zero_add]

/-- **Frobenius splitting, second derivative**: `(B₀ ^ p + H)'' = H''` in characteristic `p`. -/
theorem derivative_derivative_pow_add_char (B₀ H : R[X]) :
    derivative (derivative (B₀ ^ p + H)) = derivative (derivative H) := by
  rw [derivative_pow_add_char]

/-- All higher derivatives of `B₀ ^ p + H` are independent of `B₀` in characteristic `p`. -/
theorem iterate_derivative_pow_add_char (B₀ H : R[X]) {k : ℕ} (hk : 0 < k) :
    derivative^[k] (B₀ ^ p + H) = derivative^[k] H := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_pow_add_char]

/-- The derivative only sees the `p`-free part: `(pFreePart p B)' = B'` in characteristic `p`. -/
theorem derivative_pFreePart (B : R[X]) : derivative (pFreePart p B) = derivative B := by
  ext n
  rw [coeff_derivative, coeff_derivative, coeff_pFreePart]
  split_ifs with h
  · have h0 : (n : R) + 1 = 0 := by
      have := (CharP.cast_eq_zero_iff R p (n + 1)).mpr h
      simpa using this
    rw [h0, mul_zero, mul_zero]
  · rfl

theorem derivative_derivative_pFreePart (B : R[X]) :
    derivative (derivative (pFreePart p B)) = derivative (derivative B) := by
  rw [derivative_pFreePart]

/-- The shift `G ↦ G + k * H₁` stays inside the Frobenius fibre of the derivative:
`(F₀ + (G + k * H₁) ^ p)' = F₀'`. -/
theorem derivative_add_shift_pow_char (F₀ G k H₁ : R[X]) :
    derivative (F₀ + (G + k * H₁) ^ p) = derivative F₀ := by
  rw [derivative_add, derivative_pow_char, add_zero]

variable [Fact p.Prime]

/-- Coefficients of a `p`-th power in characteristic `p`: `A ^ p = ∑ a_i ^ p X^{p i}`. -/
theorem coeff_pow_char (A : R[X]) (n : ℕ) :
    (A ^ p).coeff n = if p ∣ n then A.coeff (n / p) ^ p else 0 := by
  rw [← map_frobenius_expand, coeff_map, coeff_expand (Fact.out : p.Prime).pos]
  split_ifs
  · rfl
  · exact map_zero _

/-- A `p`-th power has trivial `p`-free part. -/
theorem pFreePart_pow_char (A : R[X]) : pFreePart p (A ^ p) = 0 := by
  ext n
  rw [coeff_pFreePart, coeff_zero]
  split_ifs with h
  · rfl
  · rw [coeff_pow_char, ite_eq_right h]

/-- If `B = B₀ ^ p + H` with `H` supported on exponents prime to `p` (for instance
`H = ∑_{j=1}^{p-1} X^j B_j^p`), then `H` is recovered as the `p`-free part of `B`. -/
theorem pFreePart_pow_add_char (B₀ : R[X]) {H : R[X]} (hH : ∀ n, p ∣ n → H.coeff n = 0) :
    pFreePart p (B₀ ^ p + H) = H := by
  rw [pFreePart_add, pFreePart_pow_char, zero_add, pFreePart_eq_self p hH]

/-- **Exact `q`-van der Corput shift identity** (Wave S20 Theorem 1, Step 2):
`(G + k * H₁) ^ p = G ^ p + k ^ p * H₁ ^ p` in characteristic `p`. -/
theorem add_mul_pow_char (G k H₁ : R[X]) : (G + k * H₁) ^ p = G ^ p + k ^ p * H₁ ^ p := by
  rw [add_pow_char, mul_pow]

/-- `(G + k * H₁) ^ p ≡ G ^ p (mod H₁ ^ p)` in characteristic `p`. -/
theorem pow_dvd_add_mul_pow_sub_pow (G k H₁ : R[X]) : H₁ ^ p ∣ (G + k * H₁) ^ p - G ^ p := by
  rw [add_mul_pow_char, add_sub_cancel_left]
  exact dvd_mul_left _ _

end CharP

section AnyRing

variable {R : Type*} [CommRing R]

/-- `(G + k * H₁) ^ n ≡ G ^ n (mod H₁)` in any commutative ring (Wave S20 Theorem 1, Step 2:
"`χ_{H₁}` factors out identically"). -/
theorem dvd_add_mul_pow_sub_pow (G k H₁ : R[X]) (n : ℕ) : H₁ ∣ (G + k * H₁) ^ n - G ^ n := by
  have h : H₁ ∣ (G + k * H₁) - G := by
    rw [add_sub_cancel_left]
    exact dvd_mul_left _ _
  exact h.trans (sub_dvd_pow_sub_pow _ _ n)

/-- Any polynomial expression `Q` (with polynomial coefficients) is invariant modulo `H₁` under
the shift `G ↦ G + k * H₁`. -/
theorem dvd_eval_add_mul_sub_eval (Q : R[X][X]) (G k H₁ : R[X]) :
    H₁ ∣ Q.eval (G + k * H₁) - Q.eval G := by
  have h : H₁ ∣ (G + k * H₁) - G := by
    rw [add_sub_cancel_left]
    exact dvd_mul_left _ _
  exact h.trans (sub_dvd_eval_sub _ _ Q)

end AnyRing

section FieldCharP

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- `G ↦ G ^ p` is injective on `K[X]` in characteristic `p`. -/
theorem pow_char_injective : Function.Injective (fun G : K[X] => G ^ p) := by
  intro G₁ G₂ h
  have h' : G₁ ^ p = G₂ ^ p := h
  have h0 : (G₁ - G₂) ^ p = 0 := by rw [sub_pow_char, h', sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp h0)

end FieldCharP

section Perfect

variable {K : Type*} [Field K] [PerfectField K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Over a perfect field of characteristic `p`, a polynomial with vanishing derivative is a
`p`-th power. -/
theorem exists_pow_eq_of_derivative_eq_zero {D : K[X]} (hD : derivative D = 0) :
    ∃ G : K[X], G ^ p = D := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcomp : (frobenius K p).comp ((frobeniusEquiv K p).symm : K →+* K) = RingHom.id K := by
    ext x
    simp
  refine ⟨(contract p D).map ((frobeniusEquiv K p).symm : K →+* K), ?_⟩
  rw [← map_frobenius_expand, map_expand, map_map, hcomp, map_id, expand_contract p hD hp0]

/-- **Frobenius fibres are the level sets of the derivative** (perfect field, characteristic
`p`): `F' = F₀'` if and only if `F = F₀ + G ^ p` for some `G`. -/
theorem derivative_eq_iff_exists_add_pow {F F₀ : K[X]} :
    derivative F = derivative F₀ ↔ ∃ G : K[X], F = F₀ + G ^ p := by
  constructor
  · intro h
    obtain ⟨G, hG⟩ := exists_pow_eq_of_derivative_eq_zero p (D := F - F₀)
      (by rw [derivative_sub, h, sub_self])
    exact ⟨G, by rw [hG]; ring⟩
  · rintro ⟨G, rfl⟩
    rw [derivative_add, derivative_pow_char, add_zero]

/-- Uniqueness of the Frobenius coordinate: if `F' = F₀'` then `F = F₀ + G ^ p` for a unique
`G` (Wave S20 Theorem 1: "write every `F` uniquely as `F = I(H) + G ^ p`"). -/
theorem existsUnique_add_pow_of_derivative_eq {F F₀ : K[X]} (h : derivative F = derivative F₀) :
    ∃! G : K[X], F = F₀ + G ^ p := by
  obtain ⟨G, hG⟩ := (derivative_eq_iff_exists_add_pow p).mp h
  refine ⟨G, hG, fun G' hG' => ?_⟩
  apply pow_char_injective p
  have : F₀ + G' ^ p = F₀ + G ^ p := hG'.symm.trans hG
  exact add_left_cancel this

/-- The decomposition `B = B₀ ^ p + H` of Wave S24-1 exists with `H = pFreePart p B`, and `B₀` is
unique. -/
theorem existsUnique_pow_add_pFreePart (B : K[X]) : ∃! B₀ : K[X], B = B₀ ^ p + pFreePart p B := by
  have h : derivative B = derivative (pFreePart p B) := (derivative_pFreePart p B).symm
  obtain ⟨G, hG, huniq⟩ := existsUnique_add_pow_of_derivative_eq p h
  refine ⟨G, hG.trans (add_comm _ _), fun G' hG' => huniq G' ?_⟩
  exact hG'.trans (add_comm _ _)

end Perfect

end NapNewTheorems
