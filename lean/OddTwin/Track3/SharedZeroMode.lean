module

public import OddTwin.Track3.KloostermanCRT

/-! Exact shared-constant CRT pairing for arbitrary weights and a sharp
universal cancellation criterion. No manuscript D₃ identification. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanCRT
noncomputable section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def collapseSharedWeight (w : X → Y → Z → ℂ) (y : Y) (z : Z) : ℂ :=
  ∑ x : X, w x y z

def testPairing (w : Y → Z → ℂ) (u : Y → ℂ) (v : Z → ℂ) : ℂ :=
  ∑ y : Y, ∑ z : Z, w y z * (u y * v z)

/-- The shared constant sees exactly the weight collapsed along the shared CRT factor. -/
theorem sharedConstant_pairing (w : X → Y → Z → ℂ) (c : ℂ)
    (u : Y → ℂ) (v : Z → ℂ) :
    (∑ y : Y, ∑ z : Z, ∑ x : X, w x y z * (c * (u y * v z))) =
      c * testPairing (collapseSharedWeight w) u v := by
  simp only [testPairing, collapseSharedWeight, mul_sum, sum_mul]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  apply sum_congr rfl
  intro x _
  ring

/-- Separable collapsed weights kill the shared constant against any centered pair. -/
theorem testPairing_add_separable (f : Y → ℂ) (g : Z → ℂ)
    (u : Y → ℂ) (v : Z → ℂ)
    (hu : ∑ y : Y, u y = 0) (hv : ∑ z : Z, v z = 0) :
    testPairing (fun y z => f y + g z) u v = 0 := by
  classical
  unfold testPairing
  have hi (y : Y) :
      (∑ z : Z, (f y + g z) * (u y * v z)) =
        (∑ z : Z, g z * v z) * u y := by
    simp only [add_mul, sum_add_distrib]
    have h₁ : (∑ z : Z, f y * (u y * v z)) = (f y * u y) * (∑ z : Z, v z) := by
      rw [mul_sum]
      simp only [mul_assoc]
    have h₂ : (∑ z : Z, g z * (u y * v z)) = (∑ z : Z, g z * v z) * u y := by
      rw [sum_mul]
      apply sum_congr rfl
      intro z _
      ring
    rw [h₁, h₂, hv, mul_zero, zero_add]
  simp_rw [hi]
  rw [← mul_sum, hu, mul_zero]

/-- Specialization to actual weighted rank-three prime profiles. -/
theorem sharedConstant_weightedKl3
    {F G : Type*} [Field F] [Field G] [Fintype F] [Fintype G]
    [DecidableEq F] [DecidableEq G]
    (w : X → F → G → ℂ) (d : ℂ) (f : F → ℂ) (g : G → ℂ)
    (hw : ∀ y z, collapseSharedWeight w y z = f y + g z)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a b : F) {c : F} (hc : c ≠ 0)
    (χ : AddChar G ℂ) (hχ : χ ≠ 1) (A B : G) {C : G} (hC : C ≠ 0) :
    (∑ y : F, ∑ z : G, ∑ x : X,
      w x y z * (d * (weightedKl₃ ψ a b (c*y) * weightedKl₃ χ A B (C*z)))) = 0 := by
  rw [sharedConstant_pairing]
  have he : collapseSharedWeight w = fun y z => f y + g z := funext fun y =>
    funext fun z => hw y z
  rw [he, testPairing_add_separable f g _ _
    (weightedKl₃_zero_frequency_vanish ψ hψ a b hc)
    (weightedKl₃_zero_frequency_vanish χ hχ A B hC), mul_zero]

end

#print axioms sharedConstant_pairing
#print axioms testPairing_add_separable
#print axioms sharedConstant_weightedKl3
end OddTwin.KloostermanCRT
