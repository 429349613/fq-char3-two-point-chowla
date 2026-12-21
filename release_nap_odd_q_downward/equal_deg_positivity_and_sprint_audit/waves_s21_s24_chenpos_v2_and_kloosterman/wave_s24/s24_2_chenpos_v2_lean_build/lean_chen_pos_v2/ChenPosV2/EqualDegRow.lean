import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Equal-Degree Row Parameterization & Wronskian Identities `[EQ-PATCH-1]` (Author: nap)
Over any field `K`:
- `eq_deg_row_relation`: `A = A₀ + J (X^m + x₀)`, `C = C₀ - C λ⁻¹ E x₀` satisfies `EA + C λ JC = F`.
- `eq_deg_row_monic_A`: `A` is monic of degree `n - v`.
- `eq_deg_row_monic_C`: `C` is monic of degree `n - u`.
- `eq_deg_row_K_mod_E`: `K = W(ED, C) ≡ -C λ⁻¹ E' D F · J_inv (mod E)`.
- `eq_deg_wronsk_frob_inv`: `W(B, C - C λ⁻¹ B f^p) = W(B, C)` in characteristic `p`.
- `eq_deg_tworows_cross`: `B' C₂ - B C₁ = C λ⁻¹ F (E₁ - E₂)` (§18 cross-identity).
-/

open Polynomial

namespace ChenPos

variable {K : Type*} [Field K]

/-- Polynomial Wronskian `W(B, U) = B U' - B' U`. -/
noncomputable def wronsk (B U : K[X]) : K[X] := B * derivative U - derivative B * U

/-- Affine shift preserves the equal-degree Bézout equation `E A + C λ · J C = F`. -/
theorem eq_deg_row_relation {lam : K} {m : ℕ} {E J A₀ C₀ F x₀ : K[X]}
    (hlam : lam ≠ 0)
    (hbase : E * A₀ + E * J * X ^ m + C lam * J * C₀ = F) :
    E * (A₀ + J * (X ^ m + x₀)) + C lam * J * (C₀ - C lam⁻¹ * E * x₀) = F := by
  have h1 : C lam * C lam⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
  linear_combination hbase - E * J * x₀ * h1

/-- Monicity and exact degree `n - v` of `A = A₀ + J (X^m + x₀)` (`m = n - u - v`). -/
theorem eq_deg_row_monic_A {n u v m : ℕ} {J A₀ x₀ : K[X]}
    (hJ : J.Monic) (hdegJ : J.natDegree = u) (hm : u + v + m = n)
    (hA₀ : A₀.natDegree < u) (hx₀ : x₀.natDegree < m) (hm_pos : 1 ≤ m) :
    (A₀ + J * (X ^ m + x₀)).Monic ∧ (A₀ + J * (X ^ m + x₀)).natDegree = n - v := by
  have hxm_deg : (X ^ m : K[X]).natDegree = m := natDegree_X_pow m
  have hlt_x : x₀.degree < (X ^ m : K[X]).degree := by
    by_cases hx : x₀ = 0
    · rw [hx, degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe m
    · rw [degree_eq_natDegree hx, degree_X_pow]; exact_mod_cast hx₀
  have hmx : (X ^ m + x₀).Monic := (monic_X_pow m).add_of_left hlt_x
  have hmx_deg : (X ^ m + x₀).natDegree = m := by
    have := degree_add_eq_left_of_degree_lt hlt_x
    rw [degree_eq_natDegree hmx.ne_zero, degree_X_pow] at this
    exact_mod_cast this
  have hprod : (J * (X ^ m + x₀)).Monic := hJ.mul hmx
  have hprod_deg : (J * (X ^ m + x₀)).natDegree = n - v := by
    rw [natDegree_mul hJ.ne_zero hmx.ne_zero, hdegJ, hmx_deg]; omega
  have hlt_A : A₀.degree < (J * (X ^ m + x₀)).degree := by
    by_cases hA : A₀ = 0
    · rw [hA, degree_zero, degree_eq_natDegree hprod.ne_zero, hprod_deg]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hA, degree_eq_natDegree hprod.ne_zero, hprod_deg]
      exact_mod_cast (by omega : A₀.natDegree < n - v)
  have hA_mon : (A₀ + J * (X ^ m + x₀)).Monic := hprod.add_of_right hlt_A
  have hA_deg : (A₀ + J * (X ^ m + x₀)).natDegree = n - v := by
    have := degree_add_eq_right_of_degree_lt hlt_A
    rw [degree_eq_natDegree hA_mon.ne_zero, degree_eq_natDegree hprod.ne_zero, hprod_deg] at this
    exact_mod_cast this
  exact ⟨hA_mon, hA_deg⟩

/-- Monicity and exact degree `n - u` of `C = C₀ - C λ⁻¹ E x₀` whenever `C₀` is monic of deg `n - u`. -/
theorem eq_deg_row_monic_C {lam : K} {n u v m : ℕ} {E C₀ x₀ : K[X]}
    (hC₀ : C₀.Monic) (hdegC₀ : C₀.natDegree = n - u)
    (hdegE : E.natDegree = v) (hm : u + v + m = n) (hx₀ : x₀.natDegree < m) :
    (C₀ - C lam⁻¹ * E * x₀).Monic ∧ (C₀ - C lam⁻¹ * E * x₀).natDegree = n - u := by
  have hlt : (C lam⁻¹ * E * x₀).degree < C₀.degree := by
    by_cases h0 : C lam⁻¹ * E * x₀ = 0
    · rw [h0, degree_zero, degree_eq_natDegree hC₀.ne_zero, hdegC₀]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree h0, degree_eq_natDegree hC₀.ne_zero, hdegC₀]
      have h1 : (C lam⁻¹ * E * x₀).natDegree ≤ v + x₀.natDegree := by
        calc (C lam⁻¹ * E * x₀).natDegree
            ≤ (C lam⁻¹ * E).natDegree + x₀.natDegree := natDegree_mul_le
          _ ≤ (C lam⁻¹).natDegree + E.natDegree + x₀.natDegree :=
              Nat.add_le_add_right natDegree_mul_le _
          _ = v + x₀.natDegree := by rw [natDegree_C, zero_add, hdegE]
      exact_mod_cast (by omega : (C lam⁻¹ * E * x₀).natDegree < n - u)
  have hmon : (C₀ - C lam⁻¹ * E * x₀).Monic := by
    rw [sub_eq_add_neg]; exact hC₀.add_of_left (by rwa [degree_neg])
  have hdeg : (C₀ - C lam⁻¹ * E * x₀).natDegree = n - u := by
    have := degree_add_eq_left_of_degree_lt (by rwa [degree_neg] : (-(C lam⁻¹ * E * x₀)).degree < C₀.degree)
    rw [← sub_eq_add_neg, degree_eq_natDegree hmon.ne_zero, degree_eq_natDegree hC₀.ne_zero, hdegC₀] at this
    exact_mod_cast this
  exact ⟨hmon, hdeg⟩

/-- Exact congruence `K = W(ED, C₀) ≡ -C λ⁻¹ E' D F · J_inv (mod E)` (`[EQ-PATCH-1]`). -/
theorem eq_deg_row_K_mod_E {lam : K} {E J Jinv D A C₀ F : K[X]}
    (hlam : lam ≠ 0) (heq : E * A + C lam * J * C₀ = F)
    (hinv : E ∣ J * Jinv - 1) :
    E ∣ wronsk (E * D) C₀ - (-(C lam⁻¹ * derivative E * D * F * Jinv)) := by
  have h1 : C lam * C lam⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
  have hK : wronsk (E * D) C₀ - (-(C lam⁻¹ * derivative E * D * F * Jinv)) =
      E * (D * derivative C₀ - derivative D * C₀ + C lam⁻¹ * derivative E * D * A * Jinv) +
        (derivative E * D * C₀) * (J * Jinv - 1) := by
    unfold wronsk
    rw [derivative_mul]
    linear_combination -(C lam⁻¹ * derivative E * D * Jinv) * heq +
      (derivative E * D * J * C₀ * Jinv) * h1
  rw [hK]
  exact dvd_add (dvd_mul_right E _) (dvd_mul_of_dvd_right hinv _)

/-- Frobenius translation invariance: `W(B, C₀ - C λ⁻¹ · B · f^p) = W(B, C₀)` in char `p`. -/
theorem eq_deg_wronsk_frob_inv {p : ℕ} [CharP K p] {lam : K} {B C₀ f : K[X]} :
    wronsk B (C₀ - C lam⁻¹ * B * f ^ p) = wronsk B C₀ := by
  have hdf : derivative (f ^ p) = 0 := by
    simp [derivative_pow]
  unfold wronsk
  rw [derivative_sub, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, hdf,
    mul_zero, add_zero]
  ring

/-- Chen §18 equal-degree cross-identity: `B' C₂ - B C₁ = C λ⁻¹ F (E₁ - E₂)`. -/
theorem eq_deg_tworows_cross {lam : K} {E₁ E₂ J₁ J₂ A C₁ C₂ F : K[X]}
    (hlam : lam ≠ 0)
    (h1 : E₁ * A + C lam * J₁ * C₁ = F)
    (h2 : E₂ * A + C lam * J₂ * C₂ = F) :
    (E₁ * J₂) * C₂ - (E₂ * J₁) * C₁ = C lam⁻¹ * F * (E₁ - E₂) := by
  have hinv : C lam * C lam⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
  linear_combination C lam⁻¹ * E₁ * h2 - C lam⁻¹ * E₂ * h1 -
    ((E₁ * J₂) * C₂ - (E₂ * J₁) * C₁) * hinv

end ChenPos
