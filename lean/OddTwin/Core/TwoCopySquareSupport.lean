module

public import OddTwin.Core.TwoCopyDerivativeExceptional
public import OddTwin.Core.TwoCopyWronskian
public import Mathlib.FieldTheory.RatFunc.Basic

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Fixed support of a square-ratio Frobenius exception

If the ratio of two polynomials moving on a Frobenius line is a square,
every prime factor of the first polynomial belongs to a fixed support.
This supplies a finite counting reduction for the quadratic degeneracy,
not a short character-sum estimate.
-/

open Polynomial
open scoped RatFunc
open OddTwin.CartierWronskian (wronskian)
open OddTwin.TwoCopyCollisionCount (movingWronskian movingWronskian_eq cofactorDifferential
  cofactorDifferential_add)
open OddTwin.TwoCopyDerivativeExceptional (ratioIsPower frobSlope derivative_expand_zero
  movingWronskian_add_expand derivative_ne_zero_of_separable_pos)
open OddTwin.TwoCopyWronskian (fixedNumerator wronskians_sub_mul_sq_eq_fixedNumerator)

namespace OddTwin.TwoCopySquareSupport

@[expose] public section

variable {F : Type*} [Field F]

/-- A prime in the numerator of a square ratio, but not in its denominator,
has at least a second copy in the numerator. -/
theorem sq_dvd_of_ratio_square {A B P : F[X]} (hP : Irreducible P)
    (hPA : P ∣ A) (hPB : ¬ P ∣ B) (h : ratioIsPower 2 A B) :
    P ^ 2 ∣ A := by
  obtain ⟨hB, z, hz⟩ := h
  have hden : (algebraMap F[X] F⟮X⟯ z.denom)^2 ≠ 0 :=
    pow_ne_zero _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z))
  have hb : algebraMap F[X] F⟮X⟯ B ≠ 0 := RatFunc.algebraMap_ne_zero hB
  rw [← RatFunc.num_div_denom z, div_pow] at hz
  have hcross : A * z.denom ^ 2 = B * z.num ^ 2 := by
    apply RatFunc.algebraMap_injective F
    simpa only [map_mul, map_pow, mul_comm] using (div_eq_div_iff hb hden).mp hz
  have hpU : P ∣ z.num :=
    hP.prime.dvd_of_dvd_pow ((hP.prime.dvd_mul.mp
      (hcross ▸ dvd_mul_of_dvd_left hPA (z.denom ^ 2))).resolve_left hPB)
  have hpV : ¬ P ∣ z.denom := fun hp =>
    hP.not_isUnit (z.isCoprime_num_denom.isUnit_of_dvd' hpU hp)
  have hc : IsCoprime (P ^ 2) (z.denom ^ 2) := (hP.coprime_iff_not_dvd.mpr hpV).pow
  apply hc.dvd_of_dvd_mul_right
  rw [hcross]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpU _) B

noncomputable def crossFrob (A₁ A₂ B₁ B₂ : F[X]) : F[X] :=
  A₁ * B₂ - A₂ * B₁

noncomputable def fixedSquareSupport (A₁ A₂ B₁ B₂ : F[X]) : F[X] :=
  crossFrob A₁ A₂ B₁ B₂ * wronskian B₁ A₁

theorem wronskian_add_self_scale_of_derivative_zero (A B z : F[X]) (hz : z.derivative = 0) :
    wronskian B (A + B * z) = wronskian B A := by
  simp only [wronskian, derivative_add, derivative_mul, hz, mul_zero, add_zero]
  ring

/-- Pointwise fixed support, with no assumption that the moving Wronskian
has a generic factorization or that its roots are all simple. -/
theorem prime_dvd_fixedSquareSupport_of_square {A₁ A₂ B₁ B₂ z P : F[X]}
    (hP : Irreducible P) (hz : z.derivative = 0)
    (hL : P ∣ A₁ + B₁ * z)
    (h : ratioIsPower 2 (A₁ + B₁ * z) (A₂ + B₂ * z)) :
    P ∣ fixedSquareSupport A₁ A₂ B₁ B₂ := by
  by_cases h₂ : P ∣ A₂ + B₂ * z
  · apply dvd_mul_of_dvd_left _ (wronskian B₁ A₁)
    have hcross : (A₁ + B₁ * z) * B₂ - (A₂ + B₂ * z) * B₁ =
      crossFrob A₁ A₂ B₁ B₂ := by unfold crossFrob; ring
    rw [← hcross]
    exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left h₂ _)
  · apply dvd_mul_of_dvd_right _ (crossFrob A₁ A₂ B₁ B₂)
    have hL' : P ∣ (A₁ + B₁ * z).derivative := by
      simpa only [show (2 : ℕ) - 1 = 1 by decide, pow_one] using
        pow_sub_one_dvd_derivative_of_pow_dvd (sq_dvd_of_ratio_square hP hL h₂ h)
    rw [← wronskian_add_self_scale_of_derivative_zero A₁ B₁ z hz, wronskian]
    exact dvd_sub (dvd_mul_of_dvd_right hL' _) (dvd_mul_of_dvd_right hL _)

abbrev SupportedBox (F : Type*) [Field F] (K : F[X]) (N : ℕ) :=
  {f : V F N // ∀ P : F[X], Irreducible P → P ∣ f.1 → P ∣ K}

/-- Exact count reduction: the Frobenius-line parameter injects into a
finite box of polynomials supported on the fixed factor set. -/
theorem card_square_frob_line_le_supported [Fintype F] {p m N : ℕ} [CharP F p]
    (hp : 0 < p) (A₁ A₂ B₁ B₂ : F[X]) (hB : B₁ ≠ 0)
    (hN : ∀ z : V F m, A₁ + B₁ * expand F p z.1 ∈ V F N) :
    Nat.card {z : V F m //
      ratioIsPower 2 (A₁ + B₁ * expand F p z.1) (A₂ + B₂ * expand F p z.1)} ≤
      Nat.card (SupportedBox F (fixedSquareSupport A₁ A₂ B₁ B₂) N) := by
  let Z := {z : V F m //
    ratioIsPower 2 (A₁ + B₁ * expand F p z.1) (A₂ + B₂ * expand F p z.1)}
  let f (z : Z) : SupportedBox F (fixedSquareSupport A₁ A₂ B₁ B₂) N :=
    ⟨⟨A₁ + B₁ * expand F p z.1.1, hN z.1⟩, fun _ hP hPd =>
      prime_dvd_fixedSquareSupport_of_square hP (derivative_expand_zero _) hPd z.2⟩
  apply Nat.card_le_card_of_injective f
  intro u v h
  have hv := congrArg (fun x : SupportedBox F (fixedSquareSupport A₁ A₂ B₁ B₂) N => x.1.1) h
  change A₁ + B₁ * expand F p u.1.1 = A₁ + B₁ * expand F p v.1.1 at hv
  exact Subtype.ext (Subtype.ext (expand_injective hp (mul_left_cancel₀ hB (add_left_cancel hv))))

/-- The same count reduction for the actual moving Wronskians. -/
theorem card_moving_square_frob_line_le_supported [Fintype F] {p m N : ℕ} [CharP F p]
    (hp : 0 < p) (D G₁ G₂ C₁ C₂ x : F[X]) (hB : frobSlope D G₁ ≠ 0)
    (hN : ∀ z : V F m, movingWronskian D G₁ C₁ (x + expand F p z.1) ∈ V F N) :
    Nat.card {z : V F m //
      ratioIsPower 2 (movingWronskian D G₁ C₁ (x + expand F p z.1))
        (movingWronskian D G₂ C₂ (x + expand F p z.1))} ≤
      Nat.card (SupportedBox F
        (fixedSquareSupport (movingWronskian D G₁ C₁ x) (movingWronskian D G₂ C₂ x)
          (frobSlope D G₁) (frobSlope D G₂)) N) := by
  simp only [movingWronskian_add_expand] at hN ⊢
  exact card_square_frob_line_le_supported hp _ _ _ _ hB hN

theorem crossFrob_moving (D G₁ G₂ C₁ C₂ x : F[X]) :
    crossFrob (movingWronskian D G₁ C₁ x) (movingWronskian D G₂ C₂ x)
        (frobSlope D G₁) (frobSlope D G₂) =
      D.derivative * fixedNumerator D G₁ G₂ C₁ C₂ := by
  rw [← wronskians_sub_mul_sq_eq_fixedNumerator D G₁ G₂ C₁ C₂ x]
  simp only [crossFrob, movingWronskian, frobSlope]
  ring

/-- A prime occurring only in the first marked modulus can certify that the
fixed collision numerator is not the zero polynomial. -/
theorem fixedNumerator_ne_zero_of_anchor_prime {D G₁ G₂ C₁ C₂ P : F[X]}
    (hP : Irreducible P) (hP₁ : P ∣ G₁) (hP₂ : ¬ P ∣ G₂)
    (hD₁C : ¬ P ∣ (D * G₁).derivative * C₁) :
    fixedNumerator D G₁ G₂ C₁ C₂ ≠ 0 := by
  intro hz
  have hEq := sub_eq_zero.mp hz
  have hW : P ∣ wronskian (D * G₁) C₁ := by
    have hh : P ∣ wronskian (D * G₁) C₁ * G₂ ^ 2 := by
      rw [hEq]
      exact dvd_mul_of_dvd_right (hP₁.trans (dvd_pow_self _ (by decide))) _
    exact (hP.prime.dvd_mul.mp hh).resolve_right (hP₂ ∘ hP.prime.dvd_of_dvd_pow)
  have hDc : P ∣ (D * G₁) * C₁.derivative :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP₁ _) _
  have hh := dvd_sub hDc hW
  rw [wronskian, sub_sub_cancel] at hh
  exact hD₁C hh

/-- In the actual left marked factor, the prime of (G_1) is simple and
cannot divide the cofactor supplied by the unit shift. -/
theorem fixedNumerator_ne_zero_of_source_anchor [Finite F]
    {D E₁ E₂ J₁ J₂ H A₀ C₁ C₂ : F[X]}
    (hE : Irreducible E₁) (hDJ : ¬ E₁ ∣ D) (hJ₂ : ¬ E₁ ∣ J₂)
    (hG₂ : ¬ E₁ ∣ E₂ * J₁) (hH : ¬ E₁ ∣ H)
    (hrow : E₁ * A₀ + J₁ * C₁ = H) :
    fixedNumerator D (E₁ * J₂) (E₂ * J₁) C₁ C₂ ≠ 0 := by
  refine fixedNumerator_ne_zero_of_anchor_prime hE (dvd_mul_right ..) hG₂ ?_
  intro hn
  have hC : ¬ E₁ ∣ C₁ := by
    intro hh
    exact hH (hrow ▸ dvd_add (dvd_mul_right E₁ A₀) (dvd_mul_of_dvd_right hh J₁))
  have hdE : E₁.derivative ≠ 0 :=
    derivative_ne_zero_of_separable_pos (PerfectField.separable_of_irreducible hE) hE.natDegree_pos
  have hdE' : ¬ E₁ ∣ E₁.derivative := fun h =>
    (not_le_of_gt (natDegree_derivative_lt hE.natDegree_pos.ne')) (natDegree_le_of_dvd h hdE)
  have hD := (hE.prime.dvd_mul.mp hn).resolve_right hC
  have hStrip : E₁ ∣ E₁ * (D.derivative * J₂ + D * J₂.derivative) := dvd_mul_right _ _
  have hProd : E₁ ∣ D * E₁.derivative * J₂ := by
    convert dvd_sub hD hStrip using 1
    simp only [derivative_mul]
    ring
  exact ((hE.prime.dvd_mul.mp ((hE.prime.dvd_mul.mp hProd).resolve_right hJ₂)).resolve_left hDJ)
    |> hdE'

noncomputable def selfCandidate (D G C x : F[X]) : F[X] :=
  wronskian (frobSlope D G) (movingWronskian D G C x)

theorem selfCandidate_add_jet_one {p : ℕ} [CharP F p] (D G C x z : F[X]) :
    selfCandidate D G C (x + X * expand F p z) = selfCandidate D G C x +
      G ^ 4 * D * D.derivative.derivative * expand F p z := by
  simp only [selfCandidate, frobSlope, movingWronskian_eq,
    cofactorDifferential, wronskian, derivative_add, derivative_sub, derivative_mul,
    derivative_X, derivative_expand_zero, mul_zero, add_zero, one_mul]
  ring

theorem selfCandidate_add_jet_two {p : ℕ} [CharP F p] (D G C x z : F[X])
    (hD : D.derivative.derivative = 0) :
    selfCandidate D G C (x + X ^ 2 * expand F p z) = selfCandidate D G C x -
      2 * G ^ 4 * D * D.derivative * expand F p z := by
  simp only [selfCandidate, frobSlope, movingWronskian_eq,
    cofactorDifferential, wronskian, pow_two, derivative_add, derivative_sub, derivative_mul,
    derivative_X, derivative_expand_zero, hD, mul_zero, add_zero, zero_mul, one_mul, mul_one]
  ring


theorem card_selfCandidate_zero_jet_one_le [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D G C x : F[X]} (hD : D ≠ 0) (hG : G ≠ 0)
    (hD'' : D.derivative.derivative ≠ 0) :
    Nat.card {z : V F m // selfCandidate D G C (x + X * expand F p z.1) = 0} ≤ 1 := by
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun u v => ?_⟩
  have hu := u.2
  have hv := v.2
  rw [selfCandidate_add_jet_one] at hu hv
  have he := add_left_cancel (hu.trans hv.symm)
  exact Subtype.ext (Subtype.ext (expand_injective hp
    (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hG) hD) hD'') he)))

theorem card_selfCandidate_zero_jet_two_le [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D G C x : F[X]} (hD : D ≠ 0) (hG : G ≠ 0)
    (hD' : D.derivative ≠ 0) (hD'' : D.derivative.derivative = 0) (hodd : (2 : F) ≠ 0) :
    Nat.card {z : V F m // selfCandidate D G C (x + X ^ 2 * expand F p z.1) = 0} ≤ 1 := by
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun u v => ?_⟩
  have hu := u.2
  have hv := v.2
  rw [selfCandidate_add_jet_two _ _ _ _ _ hD''] at hu hv
  have he : (2 * G ^ 4 * D * D.derivative) * expand F p u.1.1 =
      (2 * G ^ 4 * D * D.derivative) * expand F p v.1.1 := by
    linear_combination hv - hu
  have htwo : (2 : F[X]) ≠ 0 := by
    rw [← Polynomial.C_ofNat]
    exact Polynomial.C_ne_zero.mpr hodd
  exact Subtype.ext (Subtype.ext (expand_injective hp
    (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero htwo (pow_ne_zero _ hG)) hD) hD') he)))

/-- The fixed support for the moving square-ratio count is nonzero whenever
the inter-copy and single-copy anchor numerators are nonzero. -/
theorem fixedSquareSupport_moving_ne_zero {D G₁ G₂ C₁ C₂ x : F[X]}
    (hD : D.derivative ≠ 0) (hN : fixedNumerator D G₁ G₂ C₁ C₂ ≠ 0)
    (hS : selfCandidate D G₁ C₁ x ≠ 0) :
    fixedSquareSupport (movingWronskian D G₁ C₁ x) (movingWronskian D G₂ C₂ x)
      (frobSlope D G₁) (frobSlope D G₂) ≠ 0 := by
  rw [fixedSquareSupport, crossFrob_moving]
  exact mul_ne_zero (mul_ne_zero hD hN) hS

end
end OddTwin.TwoCopySquareSupport
