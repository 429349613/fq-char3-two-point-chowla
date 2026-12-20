import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# AS-Gauss Core Definitions (Author: nap)
Exact polynomial residue-at-infinity trace, Artin-Schreier quadratic character `fChar`,
Euler trace, power-sum Hankel matrix, quadratic character, and quadratic Gauss sum
over any odd finite field `K` (prime or non-prime).
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace ASGauss

noncomputable section

/-- Coefficient of `T⁻¹` in `P(T) / F(T)` for monic `F` (zero when `deg F = 0`). -/
def resInf {K : Type*} [Field K] (P F : K[X]) : K :=
  if F.natDegree = 0 then 0 else (P %ₘ F).coeff (F.natDegree - 1)

/-- Logarithmic-derivative trace `Tr_F(P) = [T⁻¹](P · F' / F)`. -/
def polyTr {K : Type*} [Field K] (F P : K[X]) : K :=
  resInf (P * F.derivative) F

/-- Euler trace `tr_C(P) = [T⁻¹](P / C)`. -/
def eulerTr {K : Type*} [Field K] (C P : K[X]) : K :=
  resInf P C

/-- Root power sum `s_k(F) = Tr_F(T^k) = [T⁻¹](T^k F' / F)`. -/
def powSum {K : Type*} [Field K] (F : K[X]) (k : ℕ) : K :=
  polyTr F (X ^ k)

/-- Power-sum Hankel Gram matrix `H_F = (s_{i+j}(F))_{0 ≤ i, j < c}`. -/
def hankelMat {K : Type*} [Field K] (F : K[X]) (c : ℕ) : Matrix (Fin c) (Fin c) K :=
  Matrix.of fun i j => powSum F (i.val + j.val)

/-- Quadratic multiplicative character `χ₂ : K → ℂ` taking values in `{0, 1, -1}`. -/
def quadChar {K : Type*} [Field K] (a : K) : ℂ :=
  if a = 0 then 0 else if IsSquare a then 1 else -1

/-- Quadratic Gauss sum `g(ψ₀) = ∑_{a ∈ K} ψ₀(a²)`. -/
def quadGauss {K : Type*} [Field K] [Fintype K] (ψ₀ : AddChar K ℂ) : ℂ :=
  ∑ a : K, ψ₀ (a ^ 2)

/-- Artin-Schreier quadratic character `f_x(F) = ψ₀(Tr_F(x²))`. -/
def fChar {K : Type*} [Field K] (ψ₀ : AddChar K ℂ) (x F : K[X]) : ℂ :=
  ψ₀ (polyTr F (x ^ 2))

/-- Polynomial in `V_c` reconstructed from a coefficient vector `v : Fin c → K`. -/
def polyOfVec {K : Type*} [Field K] {c : ℕ} (v : Fin c → K) : K[X] :=
  ∑ i : Fin c, monomial i.val (v i)

/-- Coefficient vector of degree `< c` extracted from `P : K[X]`. -/
def vecOfPoly {K : Type*} [Field K] (c : ℕ) (P : K[X]) : Fin c → K :=
  fun i => P.coeff i.val

/-- Twisted additive character `ψ_a(x) = ψ₀(a · x)`. -/
def twistAddChar {K : Type*} [Field K] (ψ₀ : AddChar K ℂ) (a : K) : AddChar K ℂ :=
  ψ₀.mulShift a

/-- Parseval kernel `G_c(C₁, C₂) = q⁻ᶜ ∑_{x ∈ V_c} f_x(C₁) conj(f_x(C₂))`. -/
def parsevalG {K : Type*} [Field K] [Fintype K]
    (ψ₀ : AddChar K ℂ) (c : ℕ) (C₁ C₂ : K[X]) : ℂ :=
  ((Fintype.card K : ℂ)⁻¹) ^ c *
    ∑ v : Fin c → K, fChar ψ₀ (polyOfVec v) C₁ * star (fChar ψ₀ (polyOfVec v) C₂)

/-- Predicate: `F` is monic of exact degree `c`. -/
def IsMonicDeg {K : Type*} [Field K] (c : ℕ) (F : K[X]) : Prop :=
  F.Monic ∧ F.natDegree = c

/-- Canonical polynomial Möbius function `(-1)^ω(F)` on squarefree monic polynomials, `0` else. -/
def polyMu {K : Type*} [Field K] [UniqueFactorizationMonoid K[X]] (F : K[X]) : ℂ :=
  if Squarefree F then (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0

lemma coeff_polyOfVec {K : Type*} [Field K] {c : ℕ} (v : Fin c → K) (k : ℕ) :
    (polyOfVec v).coeff k = if h : k < c then v ⟨k, h⟩ else 0 := by
  unfold polyOfVec
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ k := fun he => hb (Fin.ext he)
      simp [this]
    · simp
  · exact Finset.sum_eq_zero fun b _ => by
      have : b.val ≠ k := fun he => h (he ▸ b.isLt)
      simp [this]

lemma polyOfVec_vecOfPoly {K : Type*} [Field K] {c : ℕ} {P : K[X]}
    (hP : ∀ k ≥ c, P.coeff k = 0) : polyOfVec (vecOfPoly c P) = P := by
  ext k
  rw [coeff_polyOfVec]
  split_ifs with h
  · rfl
  · exact (hP k (Nat.le_of_not_lt h)).symm

lemma vecOfPoly_polyOfVec {K : Type*} [Field K] {c : ℕ} (v : Fin c → K) :
    vecOfPoly c (polyOfVec v) = v := by
  ext i
  simp [vecOfPoly, coeff_polyOfVec, i.isLt]

lemma polyOfVec_zero {K : Type*} [Field K] {c : ℕ} :
    polyOfVec (0 : Fin c → K) = 0 := by
  simp [polyOfVec]

lemma polyOfVec_add {K : Type*} [Field K] {c : ℕ} (u v : Fin c → K) :
    polyOfVec (u + v) = polyOfVec u + polyOfVec v := by
  ext k
  simp [coeff_polyOfVec]
  split_ifs <;> simp

lemma polyOfVec_smul {K : Type*} [Field K] {c : ℕ} (a : K) (v : Fin c → K) :
    polyOfVec (a • v) = C a * polyOfVec v := by
  ext k
  simp [coeff_polyOfVec]

lemma natDegree_polyOfVec_lt {K : Type*} [Field K] {c : ℕ} (hc : 0 < c) (v : Fin c → K) :
    (polyOfVec v).natDegree < c := by
  by_cases hv : polyOfVec v = 0
  · simpa [hv] using hc
  · rw [natDegree_lt_iff_degree_lt hv]
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_polyOfVec, dite_eq_right (by omega)]

lemma polyTr_mul_of_mem {K : Type*} [Field K] (F P : K[X]) :
    polyTr F P = eulerTr F (P * F.derivative) := rfl

lemma fChar_def {K : Type*} [Field K] (ψ₀ : AddChar K ℂ) (x F : K[X]) :
    fChar ψ₀ x F = ψ₀ (polyTr F (x ^ 2)) := rfl

end

end ASGauss
