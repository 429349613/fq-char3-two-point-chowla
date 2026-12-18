module

public import OddTwin.Certs.SawinC1OverlapArithmetic

/-! # The restricted diagonal character polynomial and its mixed derivative -/

@[expose] public section

open Finset MvPolynomial

namespace OddTwin.Certs.SchurWeyl

noncomputable section

/-- The overlap polynomial obtained by tensoring the active exterior and
symmetric diagonal characters with each surviving removed invariant line. -/
def restrictedDiagonalWeightPolynomial (m d k r : ℕ) : MvPolynomial (Fin m) ℕ :=
  ∑ a ∈ range (d + 1), ∑ b ∈ range (k + 1),
    if a + b = r ∧ b ≤ 1 then diagonalWeightPolynomial (Fin m) (d - a) (k - b) else 0

/-- Index the polynomial by the right-degree pieces of the actual orientation split. -/
theorem restrictedDiagonalWeightPolynomial_by_right (m d k r : ℕ) :
    restrictedDiagonalWeightPolynomial m d k r =
      ∑ b ∈ range (k + 1), if b ≤ r ∧ r - b ≤ d ∧ b ≤ 1 then
        diagonalWeightPolynomial (Fin m) (d - (r - b)) (k - b) else 0 := by
  unfold restrictedDiagonalWeightPolynomial
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hb : b ≤ r
  · have he (a : ℕ) : a + b = r ↔ a = r - b := by omega
    by_cases hb1 : b ≤ 1 <;> simp [he, hb, hb1]
  · have he (a : ℕ) : a + b ≠ r := by omega
    simp [he, hb]

/-- The mixed derivative of the overlap polynomial at all ones is exactly the
finite arithmetic model. This theorem applies to any ordering of the m letters. -/
theorem mixed_partial_restrictedDiagonalWeightPolynomial (m d k r : ℕ) (xs : List (Fin m))
    (hn : xs.Nodup) (hcover : ∀ a : Fin m, a ∈ xs) :
    (eval (fun _ => (1 : ℕ)) (iteratedPartial xs (restrictedDiagonalWeightPolynomial m d k r)) : ℤ) =
      restrictedMixedDerivativeModel m d k r := by
  unfold restrictedDiagonalWeightPolynomial restrictedMixedDerivativeModel SawinC1.overlapSum
  simp only [map_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hab : a + b = r
  · by_cases hb : b ≤ 1
    · rw [ite_eq_left ⟨hab, hb⟩, ite_eq_left hab, ite_eq_left hb, mixed_partial_trace_eq_weight xs hn hcover]
    · simp only [ite_eq_right (fun h : a + b = r ∧ b ≤ 1 => hb h.2), ite_eq_left hab,
        ite_eq_right hb, map_zero, Int.natCast_zero]
  · simp only [ite_eq_right (fun h : a + b = r ∧ b ≤ 1 => hab h.1), ite_eq_right hab,
      map_zero, Int.natCast_zero]

end
end OddTwin.Certs.SchurWeyl
