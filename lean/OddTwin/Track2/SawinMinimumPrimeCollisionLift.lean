module

public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial

namespace OddTwin.SawinMinimumPrimeCollisionLift
variable {F : Type*} [Field F]

/-- The exact collision numerator after cancelling the common residue
modulo the small shared prime P₂. -/
theorem collision_lift_divisibility
    {P P' P₂ J J' J₁ H : F[X]} (hP₂ : P₂ ≠ 0)
    (hJ : J' = J+P₂*H)
    (hχ : P₂*J₁ ∣ (P-P₂)*P'*J'-(P'-P₂)*P*J) :
    J₁ ∣ (P-P')*J+H*P'*(P-P₂) := by
  have hfactor : (P-P₂)*P'*J'-(P'-P₂)*P*J =
      P₂*((P-P')*J+H*P'*(P-P₂)) := by rw [hJ]; ring
  exact (mul_dvd_mul_iff_left hP₂).mp (hfactor ▸ hχ)

/-- Once the small quotient L is fixed, the other prime is among the
prime divisors of one actual polynomial, not of a fictitious full box. -/
theorem collision_prime_dvd_lift
    {P P' P₂ J J₁ H L : F[X]} (hL : (P-P')*J+H*P'*(P-P₂)=J₁*L) :
    P' ∣ P*J-J₁*L := by
  refine ⟨J-H*(P-P₂),?_⟩
  linear_combination hL

#print axioms collision_lift_divisibility
#print axioms collision_prime_dvd_lift
end OddTwin.SawinMinimumPrimeCollisionLift
