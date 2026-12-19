module

public import OddTwin.Track4.ResidueFourier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial
open scoped BigOperators Classical LaurentSeries

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F]

/-- Cancellation of a common monic factor in a residue character, including
the trivial quotient modulus of degree zero. -/
theorem residueChar_cancel_monic (ψ : AddChar F ℂ) {A B : F[X]}
    (hA : A.Monic) (hB : B.Monic) (m : F[X]) :
    OddTwin.residueChar F ψ (A * B) (A*m) =
      OddTwin.residueChar F ψ B m := by
  have ha : OddTwin.atInfinity F A ≠ 0 := by
    intro h
    have ha₀ := OddTwin.atInfinity_coeff_neg F A A.natDegree
    rw [h, HahnSeries.coeff_zero, coeff_natDegree, hA.leadingCoeff] at ha₀
    exact zero_ne_one ha₀
  unfold OddTwin.residueChar
  rw [OddTwin.residueCoeff_eq_laurent_atInfinity F (hA.mul hB),
    OddTwin.residueCoeff_eq_laurent_atInfinity F hB, map_mul, map_mul,
    mul_div_mul_left _ _ ha]

/-- An arithmetical step for the nonunit filter: in the locus `e = B*x`,
the determinant congruence modulo `A*B` both forces `B ∣ H` and reduces the
congruence to `A`. -/
theorem determinant_reduce {A B : F[X]} (a x H : F[X]) :
    A*B ∣ a*(B*x)-H ↔ ∃ H₁, H = B*H₁ ∧ A ∣ a*x-H₁ := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨a*x-A*v, ?_, ⟨v, ?_⟩⟩
    · linear_combination -hv
    · ring
  · rintro ⟨H₁, rfl, v, hv⟩
    refine ⟨v, ?_⟩
    linear_combination B*hv

variable [Fintype F]

/-- Complete sum over the fibre `a + A⋅V_b`: it vanishes unless `B ∣ m`.
This is the finite Fourier step for removing a nonunit divisor `B` of the
second determinant variable. -/
theorem determinant_fibre_fourier (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {b : ℕ}
    (hb : 0 < b) {A : F[X]} (hA : A.Monic) (B : OddTwin.M F b) (a m t : F[X]) :
    (∑ k : OddTwin.V F b, OddTwin.residueChar F ψ (A*B.val) (m*(a+A*k.val)+t)) =
      if B.val ∣ m then (Fintype.card F : ℂ)^b *
        OddTwin.residueChar F ψ (A*B.val) (m*a+t) else 0 := by
  have hterm (k : OddTwin.V F b) :
      OddTwin.residueChar F ψ (A*B.val) (m*(a+A*k.val)+t) =
        OddTwin.residueChar F ψ (A*B.val) (m*a+t) *
          OddTwin.residueChar F ψ B.val (k.val*m) := by
    rw [show m*(a+A*k.val)+t = (m*a+t)+A*(k.val*m) by ring,
      residueChar_add, residueChar_cancel_monic F ψ hA B.property.1]
  simp_rw [hterm]
  rw [← Finset.mul_sum, residue_sum_orth F ψ hψ hb B m]
  split_ifs <;> simp [mul_comm]

/-- In the surviving divisible mode, the phase itself reduces to the shorter
modulus, and the fibre contributes the size of its additive box. -/
theorem determinant_fibre_reduced (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {b : ℕ}
    (hb : 0 < b) {A : F[X]} (hA : A.Monic) (B : OddTwin.M F b) (a m x l : F[X]) :
    (∑ k : OddTwin.V F b,
      OddTwin.residueChar F ψ (A*B.val) ((B.val*m)*(a+A*k.val)+l*(B.val*x))) =
      (Fintype.card F : ℂ)^b * OddTwin.residueChar F ψ A (m*a+l*x) := by
  rw [determinant_fibre_fourier F ψ hψ hb hA, ite_eq_left (dvd_mul_right B.val m)]
  rw [show ((B.val*m)*a+l*(B.val*x)) = B.val*(m*a+l*x) by ring, mul_comm A B.val,
    residueChar_cancel_monic F ψ B.property.1 hA]

/-- Removing a divisor of degree `b` reduces both the modulus and the first
frequency length and determinant degree, preserving the infinity length. -/
theorem determinant_fibre_preserves_infinity_length (d i j h b : ℕ)
    (hd : b ≤ d) (hi : b ≤ i) (hh : b ≤ h) :
    2*(d-b) - ((i-b)+j+(h-b)) = 2*d - (i+j+h) := by
  omega

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.residueChar_cancel_monic
#print axioms P5Bridge.DrinfeldGL2.determinant_reduce
#print axioms P5Bridge.DrinfeldGL2.determinant_fibre_fourier

#print axioms P5Bridge.DrinfeldGL2.determinant_fibre_reduced
#print axioms P5Bridge.DrinfeldGL2.determinant_fibre_preserves_infinity_length
