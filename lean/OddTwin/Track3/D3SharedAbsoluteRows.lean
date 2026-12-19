module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Absolute input ledger for the D₃ shared-prime class.
All finite populations are actual inputs, never inferred from
the unspecified no-hit extension in the manuscript. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.D3SharedAbsolute
noncomputable section

variable {I J A : Type*}

/-- Weighted cardinal domination of a literal row after
collecting all signed lifts at each literal atom. -/
theorem abs_row_le {s : Finset I} (w : I → ℝ) {cap : ℝ}
    (hc : ∀ i ∈ s, |w i| ≤ cap) :
    |∑ i ∈ s, w i| ≤ (s.card : ℝ) * cap := by
  calc
    _ ≤ ∑ i ∈ s, |w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, cap := sum_le_sum hc
    _ = _ := by simp [nsmul_eq_mul]

/-- Fixed (J,A): specify hit and ambient unit populations
separately. The no-hit unit weights are not recovered from
the hit weights; their bound is an independent input. -/
theorem abs_centered_row_le (hit units : Finset I)
    (wHit wUnit : I → ℝ) (cap μ H V : ℝ)
    (hc : 0 ≤ cap) (hμ : 0 ≤ μ)
    (hHit : ∀ i ∈ hit, |wHit i| ≤ cap)
    (hUnit : ∀ i ∈ units, |wUnit i| ≤ cap)
    (hH : (hit.card : ℝ) ≤ H) (hV : μ * (units.card : ℝ) ≤ V) :
    |(∑ i ∈ hit, wHit i) - μ * (∑ i ∈ units, wUnit i)| ≤
      H * cap + V * cap := by
  calc
    _ ≤ |∑ i ∈ hit, wHit i| + |μ * (∑ i ∈ units, wUnit i)| :=
      abs_sub _ _
    _ ≤ (hit.card : ℝ) * cap + μ * ((units.card : ℝ) * cap) := by
      rw [abs_mul, abs_of_nonneg hμ]
      exact add_le_add (abs_row_le wHit hHit)
        (mul_le_mul_of_nonneg_left (abs_row_le wUnit hUnit) hμ)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hH hc)
        (mul_le_mul_of_nonneg_right hV hc)

/-- The exact shared-prime count reduces to an injective map to
(P,Q,Q′), with multiplication reconstructing both moduli.
The prime-degree and uniqueness proofs are literal inputs. -/
theorem shared_card_le_cube {P : Type*} (row : Finset (A × A)) (primes : Finset P)
    (triple : A × A → P × P × P)
    (hmem : ∀ e ∈ row, triple e ∈ primes.product (primes.product primes))
    (hInj : Set.InjOn triple (↑row : Set (A × A))) :
    row.card ≤ primes.card ^ 3 := by
  calc
    _ ≤ (primes.product (primes.product primes)).card :=
      card_le_card_of_injOn triple hmem hInj
    _ = _ := by simp [card_product, pow_succ, mul_assoc]

/-- Ordered shared labels. Only cardinalities are needed here.
One can take the kernel to be a single positive majorant
M11/M10/M01/M00, or a signed combination already dominated
pointwise. A coupled cofactor mask may enter the kernel. -/
theorem abs_shared_kernel_le (outer : Finset J) (shared : J → Finset (A × A))
    (K : J → A × A → ℝ) (B C H₂ : ℝ)
    (hC : 0 ≤ C) (hH : 0 ≤ H₂)
    (hB : (outer.card : ℝ) ≤ B)
    (hshared : ∀ j ∈ outer, ((shared j).card : ℝ) ≤ C)
    (hK : ∀ j ∈ outer, ∀ e ∈ shared j, |K j e| ≤ H₂) :
    |∑ j ∈ outer, ∑ e ∈ shared j, K j e| ≤ B * (C * H₂) := by
  have hrow : ∀ j ∈ outer, |∑ e ∈ shared j, K j e| ≤ C * H₂ := by
    intro j hj
    exact (abs_row_le (K j) (hK j hj)).trans
      (mul_le_mul_of_nonneg_right (hshared j hj) hH)
  exact (abs_row_le (fun j => ∑ e ∈ shared j, K j e) hrow).trans
    (mul_le_mul_of_nonneg_right hB (mul_nonneg hC hH))

/-- For row products (or their pointwise majorants) use the
same pair population for both factors. The absolute outer
bound is *not* a product of two independently chosen shared
classes. -/
theorem abs_shared_product_le (outer : Finset J) (shared : J → Finset (A × A))
    (R S : J → A → ℝ) (B C U V : ℝ)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hB : (outer.card : ℝ) ≤ B)
    (hshared : ∀ j ∈ outer, ((shared j).card : ℝ) ≤ C)
    (hR : ∀ j ∈ outer, ∀ e ∈ shared j, |R j e.1| ≤ U)
    (hS : ∀ j ∈ outer, ∀ e ∈ shared j, |S j e.2| ≤ V) :
    |∑ j ∈ outer, ∑ e ∈ shared j, R j e.1 * S j e.2| ≤ B * (C * (U * V)) := by
  apply abs_shared_kernel_le outer shared _ B C (U * V) hC (mul_nonneg hU hV) hB hshared
  intro j hj e he
  rw [abs_mul]
  exact mul_le_mul (hR j hj e he) (hS j hj e he) (abs_nonneg _) hU

end
end OddTwin.D3SharedAbsolute
