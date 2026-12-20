import ASGauss.ResInf
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Data.Nat.Prime.Basic

/-!
# Complete Multiplicativity & Frobenius Laws of `fChar` (Author: nap)
Proves:
- Characteristic-`p` degeneracy `polyTr (F ^ e) P = 0` for `p ∣ e`
- Complete multiplicativity `fChar ψ₀ x (F₁ * F₂) = fChar ψ₀ x F₁ * fChar ψ₀ x F₂`
- Frobenius identity `polyTr F (P ^ p) = (polyTr F P) ^ p` for ALL monic `F`
- `fChar ψ₀ (x ^ p) F = fChar ψ₀ x F` when `ψ₀` is `Frob_p`-invariant
- Exact twisted Frobenius law `f_{x^p, ψ_c} = f_{x, ψ_{c^(q/p)}}` (Erratum #1 formalized)
- Unconditional `q`-Frobenius invariance `f_{x^q} = f_x`
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

lemma polyTr_eq_zero_of_char_dvd {p : ℕ} [CharP K p] {F : K[X]} (hF : F.Monic)
    {e : ℕ} (hpe : p ∣ e) (P : K[X]) : polyTr (F ^ e) P = 0 := by
  rw [polyTr_pow hF, (CharP.cast_eq_zero_iff K p e).mpr hpe, zero_mul]

lemma polyTr_multiset_prod (s : Multiset K[X]) (hs : ∀ F ∈ s, F.Monic) (P : K[X]) :
    polyTr s.prod P = (s.map fun F => polyTr F P).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [polyTr_one]
  | cons F s ih =>
    simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have hF : F.Monic := hs F (Multiset.mem_cons_self F s)
    have hsm : s.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic s id fun G hG => hs G (Multiset.mem_cons_of_mem hG)
    rw [polyTr_mul hF hsm, ih fun G hG => hs G (Multiset.mem_cons_of_mem hG)]

lemma polyTr_eq_sum_aroots {L : Type*} [Field L] (φ : K →+* L) {F : K[X]}
    (hF : F.Monic) (hsplit : (F.map φ).Splits) (P : K[X]) :
    φ (polyTr F P) = ((F.map φ).roots.map fun a => (P.map φ).eval a).sum := by
  rw [polyTr_map φ hF]
  have hprod : F.map φ = ((F.map φ).roots.map fun a => X - C a).prod :=
    hsplit.eq_prod_roots_of_monic (hF.map φ)
  conv_lhs => rw [hprod]
  rw [polyTr_multiset_prod]
  · rw [Multiset.map_map]; congr 1
    exact Multiset.map_congr rfl fun a _ => polyTr_linear a (P.map φ)
  · intro G hG
    rcases Multiset.mem_map.mp hG with ⟨a, _, rfl⟩
    exact Polynomial.monic_X_sub_C a

lemma polyTr_frobenius {p : ℕ} [Fact p.Prime] [CharP K p] {F : K[X]} (hF : F.Monic) (P : K[X]) :
    polyTr F (P ^ p) = (polyTr F P) ^ p := by
  let L := F.SplittingField
  let φ : K →+* L := algebraMap K L
  suffices h : φ (polyTr F (P ^ p)) = φ ((polyTr F P) ^ p) from φ.injective h
  rw [map_pow, polyTr_eq_sum_aroots φ hF (Polynomial.SplittingField.splits F),
    polyTr_eq_sum_aroots φ hF (Polynomial.SplittingField.splits F), Polynomial.map_pow]
  have hsum_pow : ∀ (t : Multiset L), (t.map fun x => x ^ p).sum = t.sum ^ p := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp [(Fact.out : p.Prime).ne_zero]
    | cons x t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [ih, ← add_pow_char]
  have heq : ((F.map φ).roots.map fun a => ((P.map φ) ^ p).eval a) =
      (((F.map φ).roots.map fun a => (P.map φ).eval a).map fun x => x ^ p) := by
    rw [Multiset.map_map]; congr 1; ext a; simp [Polynomial.eval_pow]
  rw [heq, hsum_pow]

lemma polyTr_eq_polyTr_of_dvd_mod {F P Q : K[X]} (hF : F.Monic) (h : P %ₘ F = Q %ₘ F) :
    polyTr F P = polyTr F Q := by
  rw [← polyTr_modByMonic hF P, h, polyTr_modByMonic hF Q]

theorem fChar_one (ψ₀ : AddChar K ℂ) (x : K[X]) : fChar ψ₀ x 1 = 1 := by
  simp [fChar, polyTr_one]

/-- Complete multiplicativity of `f_x` over ALL monic polynomials (coprime or not). -/
theorem fChar_mul (ψ₀ : AddChar K ℂ) (x : K[X]) {F₁ F₂ : K[X]}
    (h₁ : F₁.Monic) (h₂ : F₂.Monic) :
    fChar ψ₀ x (F₁ * F₂) = fChar ψ₀ x F₁ * fChar ψ₀ x F₂ := by
  simp [fChar, polyTr_mul h₁ h₂, AddChar.map_add_eq_mul]

theorem fChar_pow (ψ₀ : AddChar K ℂ) (x : K[X]) {F : K[X]} (hF : F.Monic) (e : ℕ) :
    fChar ψ₀ x (F ^ e) = fChar ψ₀ x F ^ e := by
  induction e with
  | zero => simp [fChar_one]
  | succ n ih => rw [pow_succ, fChar_mul ψ₀ x (hF.pow n) hF, ih, pow_succ]

theorem fChar_pow_char_eq_one {p : ℕ} [CharP K p] (ψ₀ : AddChar K ℂ) (x : K[X])
    {F : K[X]} (hF : F.Monic) {e : ℕ} (hpe : p ∣ e) : fChar ψ₀ x (F ^ e) = 1 := by
  simp [fChar, polyTr_eq_zero_of_char_dvd hF hpe]

theorem fChar_multiset_prod (ψ₀ : AddChar K ℂ) (x : K[X])
    (s : Multiset K[X]) (hs : ∀ F ∈ s, F.Monic) :
    fChar ψ₀ x s.prod = (s.map fun F => fChar ψ₀ x F).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [fChar_one]
  | cons F s ih =>
    simp only [Multiset.prod_cons, Multiset.map_cons]
    have hF : F.Monic := hs F (Multiset.mem_cons_self F s)
    have hsm : s.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic s id fun G hG => hs G (Multiset.mem_cons_of_mem hG)
    rw [fChar_mul ψ₀ x hF hsm, ih fun G hG => hs G (Multiset.mem_cons_of_mem hG)]

/-- `p`-Frobenius invariance holds for ALL monic `F` when `ψ₀` is `Frob_p`-invariant. -/
theorem fChar_frobenius_p {p : ℕ} [Fact p.Prime] [CharP K p] (ψ₀ : AddChar K ℂ)
    (hψ : ∀ a : K, ψ₀ (a ^ p) = ψ₀ a) (x : K[X]) {F : K[X]} (hF : F.Monic) :
    fChar ψ₀ (x ^ p) F = fChar ψ₀ x F := by
  simp only [fChar]
  rw [show (x ^ p) ^ 2 = (x ^ 2) ^ p by ring, polyTr_frobenius hF, hψ]

/-- Exact twisted Frobenius law: for `ψ_c(a) = ψ₀(c·a)`, `f_{x^p, ψ_c} = f_{x, ψ_{c^(q/p)}}`. -/
theorem fChar_frobenius_twisted {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype K]
    (ψ₀ : AddChar K ℂ) (hψ : ∀ a : K, ψ₀ (a ^ p) = ψ₀ a)
    (c : K) (x : K[X]) {F : K[X]} (hF : F.Monic) :
    fChar (twistAddChar ψ₀ c) (x ^ p) F =
      fChar (twistAddChar ψ₀ (c ^ (Fintype.card K / p))) x F := by
  simp only [fChar, twistAddChar, AddChar.mulShift_apply]
  rw [show (x ^ p) ^ 2 = (x ^ 2) ^ p by ring, polyTr_frobenius hF]
  have hdvd : p ∣ Fintype.card K := by
    obtain ⟨n, hn⟩ := FiniteField.card K p
    rw [hn.2]; exact dvd_pow_self p n.pos.ne'
  have hcp : (c ^ (Fintype.card K / p)) ^ p = c := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, FiniteField.pow_card]
  calc ψ₀ (c * polyTr F (x ^ 2) ^ p)
      = ψ₀ ((c ^ (Fintype.card K / p) * polyTr F (x ^ 2)) ^ p) := by rw [mul_pow, hcp]
    _ = ψ₀ (c ^ (Fintype.card K / p) * polyTr F (x ^ 2)) := hψ _

/-- Unconditional `q`-Frobenius invariance for ANY additive character `ψ₀`. -/
theorem fChar_frobenius_q [Fintype K] (ψ₀ : AddChar K ℂ) (x : K[X]) {F : K[X]} (hF : F.Monic) :
    fChar ψ₀ (x ^ Fintype.card K) F = fChar ψ₀ x F := by
  obtain ⟨p, _⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨n, hn⟩ := FiniteField.card K p
  simp only [fChar]
  rw [hn.2, show (x ^ p ^ n.val) ^ 2 = (x ^ 2) ^ p ^ n.val by ring]
  have hiter : ∀ k : ℕ, polyTr F ((x ^ 2) ^ p ^ k) = (polyTr F (x ^ 2)) ^ p ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show p ^ (k + 1) = p ^ k * p by rw [pow_succ], pow_mul, polyTr_frobenius hF, ih, ← pow_mul]
  rw [hiter n.val, ← hn.2, FiniteField.pow_card]

lemma fChar_modByMonic (ψ₀ : AddChar K ℂ) (x : K[X]) {F : K[X]} (hF : F.Monic) :
    fChar ψ₀ (x %ₘ F) F = fChar ψ₀ x F := by
  simp only [fChar]
  congr 1
  apply polyTr_eq_polyTr_of_dvd_mod hF
  rw [sq, sq, Polynomial.mul_modByMonic, modByMonic_idem x F hF, ← Polynomial.mul_modByMonic]

end

end ASGauss
