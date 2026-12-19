module

public import OddTwin.Track4.DeterminantBranch
public import OddTwin.Track4.MultiplesEquiv

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F] [Fintype F]

def determinantRow (ψ : AddChar F ℂ) {d : ℕ} (c : OddTwin.M F d)
    (H m l e : F[X]) : ℂ :=
  ∑ u : OddTwin.V F d, if c.val ∣ u.val*e-H then
    OddTwin.residueChar F ψ c.val (m*u.val+l*e) else 0

def filteredDeterminant (ψ : AddChar F ℂ) {d : ℕ} (c : OddTwin.M F d)
    (H m l : F[X]) : ℂ :=
  ∑ e ∈ (Finset.univ : Finset (OddTwin.V F d)).filter (fun e => IsCoprime e.val c.val),
    determinantRow F ψ c H m l e.val

/-- Exact finite linearity of a divisor filter. In the migrated project one
can use `coprime_indicator_eq_sum_monicDivisors` with a Möbius weight to
supply the indicator identity. This theorem does not assert a new Möbius
axiom or any spectral bound. -/
theorem determinant_divisor_superposition (ψ : AddChar F ℂ) {d : ℕ} (c : OddTwin.M F d)
    (H m l : F[X]) (D : Finset F[X]) (weight : F[X] → ℂ)
    (hfilter : ∀ e : OddTwin.V F d,
      (if IsCoprime e.val c.val then (1 : ℂ) else 0) =
        ∑ B ∈ D, if B ∣ e.val then weight B else 0) :
    filteredDeterminant F ψ c H m l =
      ∑ B ∈ D, weight B *
        ∑ e ∈ (Finset.univ : Finset (OddTwin.V F d)).filter (fun e => B ∣ e.val),
          determinantRow F ψ c H m l e.val := by
  calc
    _ = ∑ e : OddTwin.V F d, (if IsCoprime e.val c.val then (1 : ℂ) else 0) *
          determinantRow F ψ c H m l e.val := by
      simp [filteredDeterminant, Finset.sum_filter, ite_mul]
    _ = ∑ e : OddTwin.V F d, ∑ B ∈ D,
          (if B ∣ e.val then weight B else 0) * determinantRow F ψ c H m l e.val := by
      simp_rw [hfilter, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.mul_sum, Finset.sum_filter]
      simp [ite_mul]

/-- The divisor-filtered summand at B is the branch already reduced by
`determinantBranch_reduce`. -/
theorem determinant_divisor_to_branch (ψ : AddChar F ℂ) {a b : ℕ}
    (A : OddTwin.M F a) (B : OddTwin.M F b) (H m l : F[X]) :
    (∑ e ∈ (Finset.univ : Finset (OddTwin.V F (a+b))).filter (fun e => B.val ∣ e.val),
      determinantRow F ψ
        (⟨A.val*B.val, A.property.1.mul B.property.1,
          by rw [A.property.1.natDegree_mul B.property.1, A.property.2, B.property.2]⟩ :
            OddTwin.M F (a+b))
        H m l e.val) =
      determinantBranch F ψ A B H m l := by
  rw [sum_multiples_box]
  rfl

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.determinant_divisor_superposition
#print axioms P5Bridge.DrinfeldGL2.determinant_divisor_to_branch
