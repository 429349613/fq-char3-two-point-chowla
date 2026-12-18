module

public import OddTwin.Core.SquareSupportDegreeCount
public import OddTwin.Core.FrobeniusJetExceptional

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Explicit finite square-ratio bound in the marked equations

The bounds (6n) and (22n) are deliberately conservative. Together
with the Frobenius-complement count and stars-and-bars gate, they give
a single theorem on actual marked rows. No signed completion or
smooth-prime distribution theorem is assumed.
-/

open Polynomial Finset
open scoped BigOperators
open OddTwin.CartierWronskian (wronskian)
open OddTwin.TwoCopyCollisionCount (movingWronskian)
open OddTwin.TwoCopyDerivativeExceptional (frobSlope ratioIsPower numFrobSlots expand_mem_box
  derivative_ne_zero_of_separable_pos)
open OddTwin.TwoCopySquareSupport (crossFrob fixedSquareSupport selfCandidate
  fixedNumerator_ne_zero_of_source_anchor fixedSquareSupport_moving_ne_zero)
open OddTwin.SquareSupportDegreeCount (card_moving_square_line_le_elementary)
open OddTwin.FrobeniusJetExceptional (numJetSlots card_marked_square_ratio_le)

namespace OddTwin.MarkedSquareFiniteBound

@[expose] public section

variable {F : Type*} [Field F]

theorem natDegree_wronskian_le (A B : F[X]) :
    (wronskian A B).natDegree ≤ A.natDegree + B.natDegree := by
  rw [wronskian]
  have h₁ : (A * B.derivative).natDegree ≤ A.natDegree + B.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add le_rfl ((natDegree_derivative_le B).trans (Nat.sub_le _ _)))
  have h₂ : (A.derivative * B).natDegree ≤ A.natDegree + B.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add ((natDegree_derivative_le A).trans (Nat.sub_le _ _)) le_rfl)
  simpa only [max_self] using (natDegree_sub_le_of_le h₁ h₂)

theorem natDegree_movingWronskian_le {D G C x : F[X]} {n : ℕ}
    (hD : D.natDegree ≤ n) (hG : G.natDegree ≤ 2 * n)
    (hC : C.natDegree ≤ n) (hX : x.natDegree ≤ n) :
    (movingWronskian D G C x).natDegree ≤ 6 * n := by
  have hDG : (D * G).natDegree ≤ 3 * n :=
    (natDegree_mul_le_of_le hD hG).trans (by omega)
  have hGX : (G * x).natDegree ≤ 3 * n :=
    (natDegree_mul_le_of_le hG hX).trans (by omega)
  have hCn : C.natDegree ≤ 3 * n := hC.trans (by omega)
  have hCx := natDegree_sub_le_of_le hCn hGX
  unfold movingWronskian
  exact (natDegree_wronskian_le ..).trans (Nat.add_le_add hDG hCx |>.trans (by omega))

theorem natDegree_frobSlope_le {D G : F[X]} {n : ℕ}
    (hD : D.natDegree ≤ n) (hG : G.natDegree ≤ 2 * n) :
    (frobSlope D G).natDegree ≤ 5 * n := by
  have hD' := (natDegree_derivative_le D).trans ((Nat.sub_le _ _).trans hD)
  unfold frobSlope
  rw [pow_two]
  exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le hG hG) hD').trans (by omega)

theorem natDegree_fixedSquareSupport_le {A₁ A₂ B₁ B₂ : F[X]} {n : ℕ}
    (hA₁ : A₁.natDegree ≤ 6 * n) (hA₂ : A₂.natDegree ≤ 6 * n)
    (hB₁ : B₁.natDegree ≤ 5 * n) (hB₂ : B₂.natDegree ≤ 5 * n) :
    (fixedSquareSupport A₁ A₂ B₁ B₂).natDegree ≤ 22 * n := by
  have hK : (crossFrob A₁ A₂ B₁ B₂).natDegree ≤ 11 * n := by
    unfold crossFrob
    have h₁ : (A₁ * B₂).natDegree ≤ 11 * n := (natDegree_mul_le_of_le hA₁ hB₂).trans (by omega)
    have h₂ : (A₂ * B₁).natDegree ≤ 11 * n := (natDegree_mul_le_of_le hA₂ hB₁).trans (by omega)
    simpa only [max_self] using (natDegree_sub_le_of_le h₁ h₂)
  have hP : (wronskian B₁ A₁).natDegree ≤ 11 * n :=
    (natDegree_wronskian_le ..).trans (Nat.add_le_add hB₁ hA₁ |>.trans (by omega))
  unfold fixedSquareSupport
  exact (natDegree_mul_le_of_le hK hP).trans (by omega)

def supportBudget (q n r : ℕ) : ℕ :=
  q * (6 * n + 1) ^ (∑ d : Fin (r + 1), q ^ d.1) *
    2 ^ (22 * n / (r + 1) + 6 * n / (r + 1))

/-- Explicit degree-capped count on actual simultaneous marked equations.
All events counted are square ratios of moving Wronskians, not sign
averages on the remaining rows. -/
theorem card_marked_copies_square_le_explicit [Fintype F] {p N : ℕ} [CharP F p]
    (hp : 3 ≤ p) {E₁ E₂ J₁ J₂ H C₁₀ C₂₀ D : F[X]} (A₀ : M F N) (m n r : ℕ)
    (hm : m = N - (J₁ * J₂).natDegree)
    (hN : N ≤ n) (hDcap : D.natDegree ≤ n)
    (hE₁cap : E₁.natDegree ≤ n) (hE₂cap : E₂.natDegree ≤ n)
    (hJ₁cap : J₁.natDegree ≤ n) (hJ₂cap : J₂.natDegree ≤ n)
    (hC₁cap : C₁₀.natDegree ≤ n) (hC₂cap : C₂₀.natDegree ≤ n)
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ : IsCoprime J₁ J₂)
    (h₁ : IsCoprime J₁ E₁) (h₂ : IsCoprime J₂ E₂)
    (h₁₀ : E₁ * A₀.1 + J₁ * C₁₀ = H) (h₂₀ : E₂ * A₀.1 + J₂ * C₂₀ = H)
    (hD : D.Separable) (hDpos : 0 < D.natDegree) (hodd : (2 : F) ≠ 0)
    (hE : Irreducible E₁) (hE₁D : ¬ E₁ ∣ D) (hE₁J₂ : ¬ E₁ ∣ J₂)
    (hE₁G₂ : ¬ E₁ ∣ E₂ * J₁) (hE₁H : ¬ E₁ ∣ H) :
    Nat.card {z : (M F N) × F[X] × F[X] //
      E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      ratioIsPower 2 (wronskian (D * (E₁ * J₂)) z.2.1)
        (wronskian (D * (E₂ * J₁)) z.2.2)} ≤
      (Fintype.card F) ^ (m - numFrobSlots p m) * supportBudget (Fintype.card F) n r +
        (Fintype.card F) ^ (m - numFrobSlots p m - numJetSlots p m 2) *
          (Fintype.card F) ^ (numFrobSlots p m) := by
  have hp0 : 0 < p := by omega
  have hm' : m ≤ n := by omega
  have hD' := derivative_ne_zero_of_separable_pos hD hDpos
  have hG₁ : E₁ * J₂ ≠ 0 := mul_ne_zero hE.ne_zero hJ₂.ne_zero
  have hG₁cap : (E₁ * J₂).natDegree ≤ 2 * n :=
    (natDegree_mul_le_of_le hE₁cap hJ₂cap).trans (by omega)
  have hG₂cap : (E₂ * J₁).natDegree ≤ 2 * n :=
    (natDegree_mul_le_of_le hE₂cap hJ₁cap).trans (by omega)
  have hFixed : TwoCopyWronskian.fixedNumerator D (E₁ * J₂) (E₂ * J₁) C₁₀ C₂₀ ≠ 0 :=
    fixedNumerator_ne_zero_of_source_anchor hE hE₁D hE₁J₂ hE₁G₂ hE₁H h₁₀
  have hSlope₁ : frobSlope D (E₁ * J₂) ≠ 0 := mul_ne_zero (pow_ne_zero _ hG₁) hD'
  have hxcap (x : V F m) : x.1.natDegree ≤ n := by
    apply Polynomial.natDegree_le_of_degree_le
    exact (Polynomial.mem_degreeLT.mp x.2).le.trans (by exact_mod_cast hm')
  refine card_marked_square_ratio_le hp A₀ hJ₁ hJ₂ hJ h₁ h₂ h₁₀ h₂₀
    hD.ne_zero hG₁ hD' hodd _ m hm ?_
  intro u hu
  have hSupport := fixedSquareSupport_moving_ne_zero hD' hFixed hu
  have hSupportCap : (fixedSquareSupport
      (movingWronskian D (E₁ * J₂) C₁₀ u.1.1)
      (movingWronskian D (E₂ * J₁) C₂₀ u.1.1)
      (frobSlope D (E₁ * J₂)) (frobSlope D (E₂ * J₁))).natDegree ≤ 22 * n :=
    natDegree_fixedSquareSupport_le
      (natDegree_movingWronskian_le hDcap hG₁cap hC₁cap (hxcap u.1))
      (natDegree_movingWronskian_le hDcap hG₂cap hC₂cap (hxcap u.1))
      (natDegree_frobSlope_le hDcap hG₁cap) (natDegree_frobSlope_le hDcap hG₂cap)
  have hMove (z : V F (numFrobSlots p m)) :
      movingWronskian D (E₁ * J₂) C₁₀ (u.1.1 + expand F p z.1) ∈ V F (6 * n + 1) := by
    let x : V F m := u.1 + ⟨expand F p z.1, expand_mem_box hp0 z.2⟩
    have hX := natDegree_movingWronskian_le hDcap hG₁cap hC₁cap (hxcap x)
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_le_of_natDegree_le hX).trans_lt (by exact_mod_cast Nat.lt_succ_self (6 * n))
  refine (card_moving_square_line_le_elementary hp0 hSlope₁ hMove hSupport r).trans ?_
  unfold supportBudget
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.div_le_div_right hSupportCap) _))

end
end OddTwin.MarkedSquareFiniteBound
