module

public import OddTwin.Core.CartierWronskian
public import Mathlib.FieldTheory.Perfect

import all OddTwin.Core.CartierWronskian -- Unfold the Wronskian in its algebraic shift identity.

/-!
# The fixed numerator of a two-copy Wronskian collision

For a polynomial variable `x`, changing the two cofactors by `-G₁ * x` and
`-G₂ * x` adds the same first-order differential expression after dividing
the two Wronskians by `G₁²` and `G₂²`, respectively. The cleared identity
requires no division and no nonvanishing assumptions. It yields a necessary
condition for common factors, not an estimate of a character sum.
-/

@[expose] public section

open Polynomial
open OddTwin.CartierWronskian (wronskian)
open scoped RatFunc

namespace OddTwin.TwoCopyWronskian

section Algebra

variable {R : Type*} [CommRing R]

/-- The shifted cofactor contributes a term depending on `D` and `x` but
not on the cofactor multiplier after extracting `G²`. -/
theorem wronskian_cofactor_shift (D G C₀ x : R[X]) :
    wronskian (D * G) (C₀ - G * x) =
      wronskian (D * G) C₀ + G ^ 2 * (D.derivative * x - D * x.derivative) := by
  simp only [wronskian, derivative_sub, derivative_mul]
  ring

/-- The two coefficients of the differential expression on the affine
test polynomials `x = u + vT`. -/
theorem wronskian_cofactor_affine_shift (D G C₀ : R[X]) (u v : R) :
    wronskian (D * G) (C₀ - G * (C u + C v * X)) =
      wronskian (D * G) C₀ +
        G ^ 2 * (C u * D.derivative + C v * (X * D.derivative - D)) := by
  rw [wronskian_cofactor_shift]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul,
    mul_one, zero_add]
  ring

/-- The fixed cleared numerator, expressed purely in terms of the starting cofactors. -/
noncomputable def fixedNumerator (D G₁ G₂ C₁₀ C₂₀ : R[X]) : R[X] :=
  wronskian (D * G₁) C₁₀ * G₂ ^ 2 - wronskian (D * G₂) C₂₀ * G₁ ^ 2

/-- The cleared two-copy Wronskian expression is exactly the fixed numerator. -/
theorem wronskians_sub_mul_sq_eq_fixedNumerator (D G₁ G₂ C₁₀ C₂₀ x : R[X]) :
    wronskian (D * G₁) (C₁₀ - G₁ * x) * G₂ ^ 2 -
        wronskian (D * G₂) (C₂₀ - G₂ * x) * G₁ ^ 2 =
      fixedNumerator D G₁ G₂ C₁₀ C₂₀ := by
  rw [wronskian_cofactor_shift, wronskian_cofactor_shift, fixedNumerator]
  ring

/-- Every common polynomial divisor of the two moving Wronskians divides
the fixed numerator. In particular this applies to every common irreducible. -/
theorem dvd_fixedNumerator_of_dvd_wronskians {D G₁ G₂ C₁₀ C₂₀ x P : R[X]}
    (h₁ : P ∣ wronskian (D * G₁) (C₁₀ - G₁ * x))
    (h₂ : P ∣ wronskian (D * G₂) (C₂₀ - G₂ * x)) :
    P ∣ fixedNumerator D G₁ G₂ C₁₀ C₂₀ :=
  wronskians_sub_mul_sq_eq_fixedNumerator D G₁ G₂ C₁₀ C₂₀ x ▸
    dvd_sub (dvd_mul_of_dvd_left h₁ (G₂ ^ 2)) (dvd_mul_of_dvd_left h₂ (G₁ ^ 2))

/-- The two affine-test coefficients are coprime exactly when `D` is
separable. This is just a Bézout row operation. -/
theorem isCoprime_derivative_affine_iff_separable (D : R[X]) :
    IsCoprime D.derivative (X * D.derivative - D) ↔ D.Separable := by
  rw [Polynomial.separable_def']
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨-b, a + b * X, ?_⟩
    calc
      _ = a * D.derivative + b * (X * D.derivative - D) := by ring
      _ = 1 := hab
  · rintro ⟨a, b, hab⟩
    refine ⟨b + a * X, -a, ?_⟩
    calc
      _ = a * D + b * D.derivative := by ring
      _ = 1 := hab

/-- If `K = H + D'x - Dx'`, applying `D' ∂ - D''` to `K` cancels
the undifferentiated `x` term exactly. -/
theorem derivative_elimination (H D x : R[X]) :
    let K := H + D.derivative * x - D * x.derivative
    D.derivative * K.derivative - D.derivative.derivative * K =
      D.derivative * H.derivative - D.derivative.derivative * H +
        D * D.derivative.derivative * x.derivative -
        D * D.derivative * x.derivative.derivative := by
  simp only [derivative_add, derivative_sub, derivative_mul]
  ring

/-- Divisibility by `P²` forces `P` to divide the differentiated expression
used in the repeated-factor test; neither primality nor an odd characteristic
is needed for this implication. -/
theorem dvd_derivative_elimination_of_sq_dvd {P K : R[X]} (h : P ^ 2 ∣ K) (D : R[X]) :
    P ∣ D.derivative * K.derivative - D.derivative.derivative * K := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨D.derivative * (P * A.derivative + 2 * P.derivative * A) -
    D.derivative.derivative * P * A, ?_⟩
  simp only [pow_two, derivative_mul]
  ring

end Algebra

section Field

variable {F : Type*} [Field F]

/-- A common moving Wronskian divisor cannot have degree larger than that
of the fixed numerator unless the latter vanishes. -/
theorem natDegree_le_of_dvd_wronskians {D G₁ G₂ C₁₀ C₂₀ x P : F[X]}
    (h₁ : P ∣ wronskian (D * G₁) (C₁₀ - G₁ * x))
    (h₂ : P ∣ wronskian (D * G₂) (C₂₀ - G₂ * x))
    (hfixed : fixedNumerator D G₁ G₂ C₁₀ C₂₀ ≠ 0) :
    P.natDegree ≤ (fixedNumerator D G₁ G₂ C₁₀ C₂₀).natDegree :=
  Polynomial.natDegree_le_of_dvd (dvd_fixedNumerator_of_dvd_wronskians h₁ h₂) hfixed

/-- Away from `G₁G₂`, if an irreducible divides the fixed numerator then
it divides the first moving Wronskian precisely when it divides the second. -/
theorem irreducible_dvd_wronskian_iff_of_dvd_fixedNumerator
    {D G₁ G₂ C₁₀ C₂₀ x P : F[X]} (hp : Irreducible P)
    (hg₁ : ¬ P ∣ G₁) (hg₂ : ¬ P ∣ G₂)
    (hf : P ∣ fixedNumerator D G₁ G₂ C₁₀ C₂₀) :
    P ∣ wronskian (D * G₁) (C₁₀ - G₁ * x) ↔
      P ∣ wronskian (D * G₂) (C₂₀ - G₂ * x) := by
  let L₁ := wronskian (D * G₁) (C₁₀ - G₁ * x)
  let L₂ := wronskian (D * G₂) (C₂₀ - G₂ * x)
  have hprime := hp.prime
  have hcross : P ∣ L₁ * G₂ ^ 2 - L₂ * G₁ ^ 2 := by
    change P ∣ _ - _
    rwa [wronskians_sub_mul_sq_eq_fixedNumerator]
  change (P ∣ L₁) ↔ (P ∣ L₂)
  constructor
  · intro h
    have hd : P ∣ L₂ * G₁ ^ 2 := by
      convert dvd_sub (dvd_mul_of_dvd_left h (G₂ ^ 2)) hcross using 1
      ring
    exact (hprime.dvd_or_dvd hd).resolve_right (hg₁ ∘ hprime.dvd_of_dvd_pow)
  · intro h
    have hd : P ∣ L₁ * G₂ ^ 2 := by
      convert dvd_add hcross (dvd_mul_of_dvd_left h (G₁ ^ 2)) using 1
      ring
    exact (hprime.dvd_or_dvd hd).resolve_right (hg₂ ∘ hprime.dvd_of_dvd_pow)

/-- Over a perfect coefficient field, the two affine-test coefficients
are coprime exactly when `D` is squarefree. -/
theorem isCoprime_derivative_affine_iff_squarefree [PerfectField F] (D : F[X]) :
    IsCoprime D.derivative (X * D.derivative - D) ↔ Squarefree D :=
  (isCoprime_derivative_affine_iff_separable D).trans PerfectField.separable_iff_squarefree

/-- Over a finite field, no irreducible divides both affine-test coefficients
when the smoothing polynomial `D` is squarefree. -/
theorem irreducible_not_dvd_derivative_affine_both [Finite F] {D P : F[X]}
    (hD : Squarefree D) (hp : Irreducible P) :
    ¬ (P ∣ D.derivative ∧ P ∣ X * D.derivative - D) := by
  rintro ⟨h₁, h₂⟩
  exact hp.not_isUnit (((isCoprime_derivative_affine_iff_squarefree D).mpr hD).isUnit_of_dvd' h₁ h₂)

end Field

section RationalRepeatedFactor

variable {F : Type*} [Field F]

open OddTwin.CartierWronskian (rationalDerivative rationalDerivativeAddHom rationalDerivative_add
  rationalDerivative_mul rationalDerivative_pow rationalDerivative_zero)

local postfix:max "′" => rationalDerivative

private theorem rat_derivative_sub (a b : F⟮X⟯) : (a - b)′ = a′ - b′ :=
  (rationalDerivativeAddHom (F := F)).map_sub a b

/-- The differentiated expression for the rational cofactor
`K = H + D'x - Dx'`. -/
noncomputable def repeatedFactorExpression (H D x : F⟮X⟯) : F⟮X⟯ :=
  let K := H + D′ * x - D * x′
  D′ * K′ - (D′)′ * K

/-- The rational counterpart of the derivative elimination identity,
allowing `H` to be any rational function. -/
theorem repeatedFactorExpression_eq (H D x : F⟮X⟯) :
    repeatedFactorExpression H D x =
      D′ * H′ - (D′)′ * H + D * (D′)′ * x′ - D * D′ * (x′)′ := by
  simp only [repeatedFactorExpression, rat_derivative_sub, rationalDerivative_add,
    rationalDerivative_mul]
  ring

/-- The repeated-factor expression is unaffected by adding a function
whose derivative vanishes to the variable `x`. -/
theorem repeatedFactorExpression_add_of_derivative_eq_zero (H D x z : F⟮X⟯)
    (hz : z′ = 0) : repeatedFactorExpression H D (x + z) = repeatedFactorExpression H D x := by
  simp only [repeatedFactorExpression_eq, rationalDerivative_add, hz, add_zero]

/-- In characteristic `p` the repeated-factor expression is invariant
under adding a Frobenius power `z^p` to `x`. -/
theorem repeatedFactorExpression_add_frobenius {p : ℕ} [CharP F p]
    (H D x z : F⟮X⟯) :
    repeatedFactorExpression H D (x + z ^ p) = repeatedFactorExpression H D x := by
  apply repeatedFactorExpression_add_of_derivative_eq_zero
  rw [rationalDerivative_pow, CharP.cast_eq_zero F⟮X⟯ p, zero_mul, zero_mul]

end RationalRepeatedFactor

end OddTwin.TwoCopyWronskian
