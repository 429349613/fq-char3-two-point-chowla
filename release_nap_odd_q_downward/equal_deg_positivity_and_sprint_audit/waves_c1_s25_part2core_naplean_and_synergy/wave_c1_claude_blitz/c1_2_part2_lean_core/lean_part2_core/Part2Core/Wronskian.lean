import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Wronskian identities for the rows of `hexagon:2612.01695v1`, Part II (Author: nap)

`W(B, C) = B C' - B' C` (`L2768`).  Everything here is an exact polynomial identity over an
arbitrary commutative ring (of characteristic `p` where Frobenius is used); no field, no
finiteness and no parity assumption on `p` is needed.

* `wronsk_twojets_second`, `wronsk_twojets_third`: the last two relations of
  `eq:row-res-twojets` (`L2776-2780`) in fraction-free form.
* `wronsk_add_mul_pow_char`: the translation `x ↦ x + D z^p` preserves `K` and `H` (`L2774`).
* `wronsk_mul_pow_pred_char`: `W(B R^{p-1}, C) = R^{p-2} W(B, C R)` (`L3823`).
* `wronsk_row_expansion`: the common-prime identity of `L3797-3800` for an arbitrary unit `λ`,
  `K(t₁) = K₀ + K₁ t₁ - λ⁻¹ H t₁² - λ⁻¹ D R F t₁'`.
-/

open Polynomial

namespace Part2Core

variable {R : Type*} [CommRing R]

/-- The polynomial Wronskian `W(B, C) = B C' - B' C`. -/
noncomputable def wronsk (B C : R[X]) : R[X] := B * derivative C - derivative B * C

theorem wronsk_self (B : R[X]) : wronsk B B = 0 := by
  unfold wronsk; ring

theorem wronsk_antisymm (B C : R[X]) : wronsk C B = -wronsk B C := by
  unfold wronsk; ring

theorem wronsk_add_right (B C₁ C₂ : R[X]) :
    wronsk B (C₁ + C₂) = wronsk B C₁ + wronsk B C₂ := by
  unfold wronsk; rw [derivative_add]; ring

theorem wronsk_add_left (B₁ B₂ C : R[X]) :
    wronsk (B₁ + B₂) C = wronsk B₁ C + wronsk B₂ C := by
  unfold wronsk; rw [derivative_add]; ring

theorem wronsk_sub_right (B C₁ C₂ : R[X]) :
    wronsk B (C₁ - C₂) = wronsk B C₁ - wronsk B C₂ := by
  unfold wronsk; rw [derivative_sub]; ring

/-- Leibniz rule in the second slot: `W(B, U S) = S W(B, U) + B U S'`. -/
theorem wronsk_mul_right (B U S : R[X]) :
    wronsk B (U * S) = S * wronsk B U + B * U * derivative S := by
  unfold wronsk; rw [derivative_mul]; ring

/-- Leibniz rule in the first slot: `W(B S, U) = S W(B, U) - B U S'`. -/
theorem wronsk_mul_left (B U S : R[X]) :
    wronsk (B * S) U = S * wronsk B U - B * U * derivative S := by
  unfold wronsk; rw [derivative_mul]; ring

/-- A common factor comes out squared: `W(B S, U S) = S² W(B, U)`. -/
theorem wronsk_mul_mul (B U S : R[X]) : wronsk (B * S) (U * S) = S ^ 2 * wronsk B U := by
  unfold wronsk; rw [derivative_mul, derivative_mul]; ring

/-- `eq:row-res-twojets`, second relation, fraction-free:
`B' K' - B'' K = B (B' C'' - B'' C')` for `K = W(B, C)`; hence `K' ≡ (B''/B') K (mod B)`. -/
theorem wronsk_twojets_second (B C : R[X]) :
    derivative B * derivative (wronsk B C) - derivative (derivative B) * wronsk B C =
      B * (derivative B * derivative (derivative C) -
        derivative (derivative B) * derivative C) := by
  unfold wronsk
  simp only [derivative_sub, derivative_mul]
  ring

theorem dvd_wronsk_twojets_second (B C : R[X]) :
    B ∣ derivative B * derivative (wronsk B C) - derivative (derivative B) * wronsk B C :=
  ⟨_, wronsk_twojets_second B C⟩

/-- `eq:row-res-twojets`, third relation, fraction-free: if `E A + J C = F` and `K = W(E D, C)`
then `J K + E' D F = E (J D C' - J D' C + E' D A)`; hence `K ≡ -E' D F / J (mod E)`.
(For the unequal normalisation `E A + λ J C = F` apply this with `J := C λ * J`.) -/
theorem wronsk_twojets_third {E J A C D F : R[X]} (h : E * A + J * C = F) :
    J * wronsk (E * D) C + derivative E * D * F =
      E * (J * D * derivative C - J * derivative D * C + derivative E * D * A) := by
  unfold wronsk
  rw [derivative_mul, ← h]
  ring

theorem dvd_wronsk_twojets_third {E J A C D F : R[X]} (h : E * A + J * C = F) :
    E ∣ J * wronsk (E * D) C + derivative E * D * F :=
  ⟨_, wronsk_twojets_third h⟩

/-- `L3797-3800` for an arbitrary unit `λ` (`lam * lamInv = 1`): with `E = E₀ + J t₁`,
`C = C₀ - λ⁻¹ A t₁` and `E₀ A + λ J C₀ = F`,
`W(E D, C R) = K₀ + K₁ t₁ - λ⁻¹ H t₁² - λ⁻¹ D R F t₁'`, where `K₀ = W(E₀ D, C₀ R)`,
`K₁ = W(J D, C₀ R) - λ⁻¹ W(E₀ D, A R)` and `H = W(J D, A R)`. -/
theorem wronsk_row_expansion {lam lamInv : R} (hlam : lam * lamInv = 1)
    {E₀ J A C₀ D S F t₁ : R[X]} (heq : E₀ * A + C lam * J * C₀ = F) :
    wronsk ((E₀ + J * t₁) * D) ((C₀ - C lamInv * A * t₁) * S) =
      wronsk (E₀ * D) (C₀ * S) +
        (wronsk (J * D) (C₀ * S) - C lamInv * wronsk (E₀ * D) (A * S)) * t₁ -
        C lamInv * wronsk (J * D) (A * S) * t₁ ^ 2 -
        C lamInv * D * S * F * derivative t₁ := by
  have h1 : (C lam : R[X]) * C lamInv = 1 := by rw [← C_mul, hlam, C_1]
  unfold wronsk
  simp only [add_mul, sub_mul, derivative_add, derivative_sub, derivative_mul, derivative_C,
    zero_mul, zero_add]
  linear_combination -(C lamInv * D * S * derivative t₁) * heq +
    (J * D * C₀ * S * derivative t₁) * h1

/-- The row relation is preserved along the pencil: `E(t₁) A + λ J C(t₁) = F`. -/
theorem row_relation_pencil {lam lamInv : R} (hlam : lam * lamInv = 1)
    {E₀ J A C₀ F : R[X]} (heq : E₀ * A + C lam * J * C₀ = F) (t₁ : R[X]) :
    (E₀ + J * t₁) * A + C lam * J * (C₀ - C lamInv * A * t₁) = F := by
  have h1 : (C lam : R[X]) * C lamInv = 1 := by rw [← C_mul, hlam, C_1]
  linear_combination heq - (J * A * t₁) * h1

section CharP

variable {p : ℕ} [CharP R p]

/-- In characteristic `p` every `p`-th power has zero derivative. -/
theorem derivative_pow_char (f : R[X]) : derivative (f ^ p) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero, C_0, zero_mul, zero_mul]

/-- `L2774`: the translation `C ↦ C + B z^p` preserves `W(B, ·)`.  With `B = E D` this is the
invariance of `K` under `x ↦ x + D z^p`; with `B = J D` it is the invariance of `H`. -/
theorem wronsk_add_mul_pow_char (B U z : R[X]) :
    wronsk B (U + B * z ^ p) = wronsk B U := by
  unfold wronsk
  rw [derivative_add, derivative_mul, derivative_pow_char]
  ring

theorem wronsk_sub_mul_pow_char (B U z : R[X]) :
    wronsk B (U - B * z ^ p) = wronsk B U := by
  unfold wronsk
  rw [derivative_sub, derivative_mul, derivative_pow_char]
  ring

/-- `L3808-3811`: the shift `t₂ ↦ t₂ + Y^p + X Z^p` moves the first jet `(t₂, t₂')` by
`(Y^p + X Z^p, Z^p)`, a unipotent (hence invertible) linear image of `(Y^p, Z^p)`. -/
theorem derivative_shift_char (t₂ Y Z : R[X]) :
    derivative (t₂ + Y ^ p + X * Z ^ p) = derivative t₂ + Z ^ p := by
  rw [derivative_add, derivative_add, derivative_mul, derivative_pow_char, derivative_pow_char,
    derivative_X]
  ring

/-- `L3820-3825`: `W(B R^{p-1}, C) = R^{p-2} W(B, C R)`; "differentiating `R^{p-1}` gives the
coefficient `-1`". -/
theorem wronsk_mul_pow_pred_char (hp : 2 ≤ p) (B U S : R[X]) :
    wronsk (B * S ^ (p - 1)) U = S ^ (p - 2) * wronsk B (U * S) := by
  have h1 : ((p - 1 : ℕ) : R) = -1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, CharP.cast_eq_zero, zero_sub]
  have h2 : S ^ (p - 1) = S ^ (p - 2) * S := by
    rw [← pow_succ]
    congr 1
    omega
  unfold wronsk
  rw [derivative_mul, derivative_mul, derivative_pow, h1, show p - 1 - 1 = p - 2 by omega, h2,
    C_neg, C_1]
  ring

end CharP

end Part2Core
