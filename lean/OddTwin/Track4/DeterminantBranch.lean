module

public import OddTwin.Track4.ResidueSplit

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F]

private theorem periodic_determinant {A : F[X]} (u x H : F[X]) :
    (A ∣ u*x-H) ↔ A ∣ (u %ₘ A)*x-H := by
  symm
  apply dvd_iff_dvd_of_dvd_sub
  rw [show ((u %ₘ A)*x-H)-(u*x-H) = (u %ₘ A-u)*x by ring]
  exact dvd_mul_of_dvd_left (dvd_modByMonic_sub u A) x

private theorem det_divisible {A B : F[X]} (hB : B ≠ 0) (u x H₁ : F[X]) :
    A*B ∣ u*(B*x)-B*H₁ ↔ A ∣ u*x-H₁ := by
  rw [mul_comm A B, show u*(B*x)-B*H₁ = B*(u*x-H₁) by ring, mul_dvd_mul_iff_left hB]

variable [Fintype F]

/-- Weighted branch of the *unfiltered* determinant congruence with second
entry restricted to multiples of B. The second coordinate is parametrized
as B*x with x in the shorter degree-a box. -/
def determinantBranch (ψ : AddChar F ℂ) {a b : ℕ}
    (A : OddTwin.M F a) (B : OddTwin.M F b)
    (H m l : F[X]) : ℂ :=
  ∑ x : OddTwin.V F a, ∑ u : OddTwin.V F (a+b),
    if A.val*B.val ∣ u.val*(B.val*x.val)-H then
      OddTwin.residueChar F ψ (A.val*B.val) (m*u.val+l*(B.val*x.val))
    else 0

def unfilteredDeterminant (ψ : AddChar F ℂ) {a : ℕ}
    (A : OddTwin.M F a) (H m l : F[X]) : ℂ :=
  ∑ x : OddTwin.V F a, ∑ y : OddTwin.V F a,
    if A.val ∣ y.val*x.val-H then OddTwin.residueChar F ψ A.val (m*y.val+l*x.val) else 0

theorem determinantBranch_zero_of_not_dvd (ψ : AddChar F ℂ) {a b : ℕ}
    (A : OddTwin.M F a) (B : OddTwin.M F b) (H m l : F[X])
    (hH : ¬ B.val ∣ H) :
    determinantBranch F ψ A B H m l = 0 := by
  have h (u x : F[X]) : ¬ A.val*B.val ∣ u*(B.val*x)-H := by
    intro h'
    obtain ⟨H₁, he, _⟩ := (determinant_reduce F u x H).mp h'
    exact hH ⟨H₁, he⟩
  simp [determinantBranch, h]

private theorem branchInner (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {a b : ℕ}
    (hb : 0 < b) (A : OddTwin.M F a) (B : OddTwin.M F b)
    (H₁ m l : F[X]) (x : OddTwin.V F a) :
    (∑ u : OddTwin.V F (a+b), if A.val*B.val ∣ u.val*(B.val*x.val)-B.val*H₁ then
      OddTwin.residueChar F ψ (A.val*B.val) (m*u.val+l*(B.val*x.val)) else 0) =
    if B.val ∣ m then (Fintype.card F : ℂ)^b *
      ∑ y : OddTwin.V F a, if A.val ∣ y.val*x.val-H₁ then
        OddTwin.residueChar F ψ (A.val*B.val) (m*y.val+l*(B.val*x.val)) else 0
      else 0 := by
  let w : F[X] → ℂ := fun z => if A.val ∣ z*x.val-H₁ then 1 else 0
  have hu (u : OddTwin.V F (a+b)) :
      (if A.val*B.val ∣ u.val*(B.val*x.val)-B.val*H₁ then
        OddTwin.residueChar F ψ (A.val*B.val) (m*u.val+l*(B.val*x.val)) else 0) =
        w (u.val %ₘ A.val) *
          OddTwin.residueChar F ψ (A.val*B.val) (m*u.val+l*(B.val*x.val)) := by
    rw [det_divisible F B.property.1.ne_zero,
      periodic_determinant F]
    simp [w, ite_mul]
  simp_rw [hu, weighted_determinant_fibres F ψ hψ hb A B m (l*(B.val*x.val))]
  simp only [w, ite_mul, zero_mul, one_mul]

/-- Removing a divisor of a second variable also imposes its divisibility
on the first Fourier frequency. -/
theorem determinantBranch_zero_mode (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {a b : ℕ}
    (hb : 0 < b) (A : OddTwin.M F a) (B : OddTwin.M F b)
    (H₁ m l : F[X]) (hm : ¬ B.val ∣ m) :
    determinantBranch F ψ A B (B.val*H₁) m l = 0 := by
  simp [determinantBranch, branchInner F ψ hψ hb A B H₁ m l, hm]

/-- Each surviving divisor-removal term is exactly a shorter unfiltered
determinant sum, times the cardinality of the removed residue fibre. -/
theorem determinantBranch_reduce (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {a b : ℕ}
    (hb : 0 < b) (A : OddTwin.M F a) (B : OddTwin.M F b)
    (H₁ m₁ l : F[X]) :
    determinantBranch F ψ A B (B.val*H₁) (B.val*m₁) l =
      (Fintype.card F : ℂ)^b * unfilteredDeterminant F ψ A H₁ m₁ l := by
  simp_rw [determinantBranch, branchInner F ψ hψ hb A B H₁ (B.val*m₁) l,
    ite_eq_left (dvd_mul_right B.val m₁)]
  rw [← Finset.mul_sum, unfilteredDeterminant]
  congr 1
  congr 1
  funext x
  congr 1
  funext y
  rw [show B.val*m₁*y.val+l*(B.val*x.val) = B.val*(m₁*y.val+l*x.val) by ring]
  rw [mul_comm A.val B.val, residueChar_cancel_monic F ψ B.property.1 A.property.1]

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.determinantBranch_zero_of_not_dvd
#print axioms P5Bridge.DrinfeldGL2.determinantBranch_zero_mode
#print axioms P5Bridge.DrinfeldGL2.determinantBranch_reduce
