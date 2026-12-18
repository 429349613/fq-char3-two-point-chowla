module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Algebraic checks for the cubic counterexample to Proposition 6.9

This module certifies the discriminant factorization and the claimed generating-series coefficient.
It makes no assertions about the geometric or cohomological side of the proposition.
-/

@[expose] public section

namespace OddTwin.Prop69AlgebraCert

/-- The discriminant in the repeated-root projection for the cubic shift `H = 2T³ + T`. -/
theorem cubic_projection_discriminant {R : Type*} [CommRing R] :
    let T : Polynomial R := Polynomial.X
    let H := 2 * T ^ 3 + T
    4 * H.derivative ^ 3 - 108 * H ^ 2 = 4 * (6 * T ^ 2 - 1) ^ 2 * (3 * T ^ 2 + 1) := by
  dsimp
  have hD : Polynomial.derivative (2 * (Polynomial.X : Polynomial R) ^ 3 + Polynomial.X) =
      6 * Polynomial.X ^ 2 + 1 := by
    simp [Polynomial.derivative_mul, Polynomial.C_ofNat]
    ring
  rw [hD]
  ring

open Polynomial in
/-- The explicit shift in the cubic example is squarefree, by a Bézout identity. -/
theorem cubic_shift_squarefree {R : Type*} [CommRing R] :
    Squarefree (2 * (X : R[X]) ^ 3 + X) := by
  apply Separable.squarefree
  rw [separable_def']
  refine ⟨-9 * X, 1 + 3 * X ^ 2, ?_⟩
  have hd : derivative (2 * (X : R[X]) ^ 3 + X) = 6 * X ^ 2 + 1 := by
    simp [derivative_mul, C_ofNat]
    ring
  rw [hd]
  ring

open Polynomial in
/-- The discriminant along the triple-root cubic locus, used in bidegree `(1, 1)`. -/
theorem cubic_triple_root_discriminant {R : Type*} [CommRing R] [Nontrivial R] (r : R) :
    (2 * (X : R[X]) ^ 3 + X - (X - C r) ^ 3).discr =
      -(6 * r ^ 2 - 1) ^ 2 * (3 * r ^ 2 + 4) := by
  have hexpand : 2 * (X : R[X]) ^ 3 + X - (X - C r) ^ 3 =
      X^3 + C (3 * r) * X^2 + C (1 - 3 * r^2) * X + C (r^3) := by
    simp only [map_mul, map_sub, map_one, map_pow, C_ofNat]
    ring
  rw [hexpand]
  have hdeg : (X^3 + C (3 * r) * X^2 + C (1 - 3 * r^2) * X + C (r^3)).degree = 3 := by
    apply degree_eq_of_le_of_coeff_ne_zero
    · rw [degree_le_iff_coeff_zero]
      intro n hn
      have h : 3 < n := by exact_mod_cast hn
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        h0, h1, h2, h3, ite_false, add_zero]
    · simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
  rw [discr_of_degree_eq_three hdeg]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  ring

open PowerSeries

/-- The exact power-series expression on the published right-hand side after putting
`n = 3` and setting the two degree-marking variables to zero. -/
noncomputable def publishedCubicZeroMarkSeries : PowerSeries ℚ :=
  let u : PowerSeries ℚ := X
  (1 + u)⁻¹ * (((1 + u) * (1 + u)) * (1 - u ^ 2)⁻¹) ^ 2

/-- The zero-mark specialization of the published rational expression simplifies to
`(1 + u)/(1 - u)^2` in the actual power-series ring. -/
theorem published_cubic_zero_mark_simplifies :
    publishedCubicZeroMarkSeries = (1 + X) * ((1 - X : PowerSeries ℚ)⁻¹) ^ 2 := by
  let a : PowerSeries ℚ := 1 + X
  let b : PowerSeries ℚ := 1 - X
  have ha : constantCoeff a ≠ 0 := by simp [a]
  have hprod : (1 - (X : PowerSeries ℚ) ^ 2) = a * b := by dsimp [a, b]; ring
  unfold publishedCubicZeroMarkSeries
  dsimp only
  rw [hprod, PowerSeries.mul_inv_rev]
  change a⁻¹ * ((a * a) * (b⁻¹ * a⁻¹)) ^ 2 = a * b⁻¹ ^ 2
  calc
    _ = a * (a * a⁻¹) ^ 3 * b⁻¹ ^ 2 := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel a ha, one_pow, mul_one]

/-- The published coefficient `[u³ x⁰ y⁰]` is exactly seven. -/
theorem published_cubic_zero_mark_coefficient :
    coeff 3 publishedCubicZeroMarkSeries = 7 := by
  have hg : (1 - X : PowerSeries ℚ)⁻¹ = mk 1 :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (mk_one_mul_one_sub_eq_one ℚ)
  rw [published_cubic_zero_mark_simplifies, hg, show (2 : ℕ) = 1 + 1 by decide,
    mk_one_pow_eq_mk_choose_add ℚ 1, add_mul, one_mul, map_add]
  norm_num [coeff_succ_X_mul]

/-- The (xy)-specialization of the published generating function in the cubic example. -/
noncomputable def publishedCubicPositiveMarkSeries : PowerSeries ℚ :=
  let v : PowerSeries ℚ := X
  let r := (1 - v ^ 2)⁻¹
  publishedCubicZeroMarkSeries * (C 9 - C 12 * v * r + C 6 * v ^ 2 * r ^ 2)

/-- The paper's right side also gives the coefficient nine at positive bidegree `(1, 1)`. -/
theorem published_cubic_positive_mark_coefficient :
    coeff 3 publishedCubicPositiveMarkSeries = 9 := by
  let v : PowerSeries ℚ := X
  let a := publishedCubicZeroMarkSeries
  let r : PowerSeries ℚ := (1 - v ^ 2)⁻¹
  let f := a * r
  let g := a * r ^ 2
  have hcc : constantCoeff (1 - v ^ 2) ≠ 0 := by simp [v]
  have hr : r * (1 - v ^ 2) = 1 := PowerSeries.inv_mul_cancel _ hcc
  have hf : f - v ^ 2 * f = a := by
    calc
      _ = a * (r * (1 - v ^ 2)) := by dsimp [f]; ring
      _ = _ := by rw [hr, mul_one]
  have hg : g - v ^ 2 * g = f := by
    calc
      _ = f * (r * (1 - v ^ 2)) := by dsimp [f, g]; ring
      _ = _ := by rw [hr, mul_one]
  have ha (i : ℕ) : coeff i a = (i + 1 : ℕ) + (if i = 0 then 0 else i : ℕ) := by
    have hgeom : (1 - X : PowerSeries ℚ)⁻¹ = mk 1 :=
      (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (mk_one_mul_one_sub_eq_one ℚ)
    dsimp only [a]
    cases i with
    | zero =>
      rw [published_cubic_zero_mark_simplifies, hgeom]
      norm_num
    | succ i =>
      rw [published_cubic_zero_mark_simplifies, hgeom, show (2 : ℕ) = 1 + 1 by decide,
        mk_one_pow_eq_mk_choose_add ℚ 1, add_mul, one_mul, map_add]
      simp [coeff_succ_X_mul, Nat.choose_one_right]
      ring
  have hf0 : coeff 0 f = 1 := by
    have h := congrArg (coeff 0) hf
    simpa [v, coeff_X_pow_mul', ha] using h
  have hf1 : coeff 1 f = 3 := by
    have h := congrArg (coeff 1) hf
    norm_num [v, coeff_X_pow_mul', ha] at h
    exact h
  have hf2 : coeff 2 f = 6 := by
    have h := congrArg (coeff 2) hf
    norm_num [v, coeff_X_pow_mul', ha, hf0] at h
    linarith
  have hg1 : coeff 1 g = 3 := by
    have h := congrArg (coeff 1) hg
    simpa [v, coeff_X_pow_mul', hf1] using h
  have heq : publishedCubicPositiveMarkSeries =
      C 9 * a - C 12 * (v ^ 1 * f) + C 6 * (v ^ 2 * g) := by
    dsimp [publishedCubicPositiveMarkSeries, v, a, r, f, g]
    ring
  rw [heq]
  norm_num [v, coeff_X_pow_mul', hf2, hg1, a, published_cubic_zero_mark_coefficient]

end OddTwin.Prop69AlgebraCert
