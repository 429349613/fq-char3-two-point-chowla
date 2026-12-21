import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Coefficient boxes `V_n = { f : deg f < n }` (Author: nap)

Shared infrastructure for the Part II core of `hexagon:2612.01695v1`:

* `toPoly n : (Fin n → R) →ₗ[R] R[X]`, the coefficient vector `c ↦ ∑ i, c i * X ^ i`;
* `coeffVec n : R[X] →ₗ[R] (Fin n → R)`, its left inverse (the first `n` coefficients);
* `box K ℓ : Finset K[X]`, the box `V_ℓ` of all polynomials of degree `< ℓ` over a finite
  coefficient ring, with `mem_box` and `card_box : #V_ℓ = |K| ^ ℓ`.
-/

open Polynomial

namespace Part2Core

section Semiring

variable {R : Type*} [Semiring R]

/-- The polynomial `∑ i, c i * X ^ i` attached to a coefficient vector, as a linear map. -/
noncomputable def toPoly (n : ℕ) : (Fin n → R) →ₗ[R] R[X] where
  toFun c := ∑ i : Fin n, monomial (i : ℕ) (c i)
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_monomial]

theorem toPoly_apply {n : ℕ} (c : Fin n → R) :
    toPoly n c = ∑ i : Fin n, monomial (i : ℕ) (c i) := rfl

theorem coeff_toPoly {n : ℕ} (c : Fin n → R) (k : ℕ) :
    (toPoly n c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  rw [toPoly_apply, finsetSum_coeff]
  by_cases h : k < n
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨k, h⟩ : Fin n)]
    · exact coeff_monomial_same k _
    · intro b _ hb
      exact coeff_monomial_of_ne _ (fun hkb => hb (Fin.ext hkb.symm))
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => coeff_monomial_of_ne _ (fun hkb => h ?_)
    rw [hkb]
    exact b.2

theorem degree_toPoly_lt {n : ℕ} (c : Fin n → R) : (toPoly n c).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_toPoly, dite_eq_right (by omega)]

/-- The first `n` coefficients of a polynomial, as a linear map. -/
noncomputable def coeffVec (n : ℕ) : R[X] →ₗ[R] (Fin n → R) where
  toFun f i := f.coeff i
  map_add' f g := by ext i; simp
  map_smul' r f := by ext i; simp

@[simp]
theorem coeffVec_apply {n : ℕ} (f : R[X]) (i : Fin n) : coeffVec n f i = f.coeff i := rfl

theorem coeffVec_toPoly {n : ℕ} (c : Fin n → R) : coeffVec n (toPoly n c) = c := by
  ext i
  rw [coeffVec_apply, coeff_toPoly, dite_eq_left i.2]

theorem toPoly_coeffVec {n : ℕ} {f : R[X]} (hf : f.degree < n) :
    toPoly n (coeffVec n f) = f := by
  ext k
  rw [coeff_toPoly]
  by_cases h : k < n
  · rw [dite_eq_left h, coeffVec_apply]
  · rw [dite_eq_right h]
    exact (coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hf (by exact_mod_cast not_lt.mp h))).symm

theorem toPoly_injective (n : ℕ) : Function.Injective (toPoly n : (Fin n → R) → R[X]) :=
  Function.LeftInverse.injective (g := coeffVec n) coeffVec_toPoly

/-- A coefficient vector of length `m` padded with zeros up to length `n ≥ m`. -/
theorem toPoly_coeffVec_toPoly {m n : ℕ} (hmn : m ≤ n) (c : Fin m → R) :
    toPoly n (coeffVec n (toPoly m c)) = toPoly m c :=
  toPoly_coeffVec (lt_of_lt_of_le (degree_toPoly_lt c) (by exact_mod_cast hmn))

end Semiring

section Box

variable (K : Type*) [Semiring K] [Fintype K]

/-- The box `V_ℓ` of all polynomials of degree `< ℓ` over a finite coefficient ring. -/
noncomputable def box (ℓ : ℕ) : Finset K[X] :=
  (Finset.univ : Finset (Fin ℓ → K)).map ⟨toPoly ℓ, toPoly_injective ℓ⟩

variable {K}

theorem mem_box {ℓ : ℕ} {f : K[X]} : f ∈ box K ℓ ↔ f.degree < ℓ := by
  simp only [box, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨c, rfl⟩
    exact degree_toPoly_lt c
  · intro h
    exact ⟨coeffVec ℓ f, toPoly_coeffVec h⟩

theorem card_box (ℓ : ℕ) : (box K ℓ).card = Fintype.card K ^ ℓ := by
  classical
  rw [box, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

theorem zero_mem_box (ℓ : ℕ) : (0 : K[X]) ∈ box K ℓ := by
  rw [mem_box, degree_zero]
  exact WithBot.bot_lt_coe ℓ

end Box

section BoxRing

variable {K : Type*} [Ring K] [Fintype K]

theorem sub_mem_box {ℓ : ℕ} {f g : K[X]} (hf : f ∈ box K ℓ) (hg : g ∈ box K ℓ) :
    f - g ∈ box K ℓ := by
  rw [mem_box] at *
  exact lt_of_le_of_lt (degree_sub_le f g) (max_lt hf hg)

end BoxRing

end Part2Core
