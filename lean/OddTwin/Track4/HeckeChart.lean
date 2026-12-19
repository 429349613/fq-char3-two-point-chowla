module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact matrix chart calculations for the geometric tester kernel, before
membership in arithmetic quotients or spectral estimates. -/

@[expose] public section

namespace OddTwin.Track4

variable {K : Type*} [Field K]

/-- A matrix in the big Bruhat cell has an exact unipotent/antidiagonal chart.
The middle top-right entry can also be read directly from the determinant. -/
theorem antidiagonal_chart (a b c d : K) (hc : c ≠ 0) :
    !![a,b;c,d] =
      (!![1,a/c;0,1] : Matrix (Fin 2) (Fin 2) K) *
      !![0, b-a*d/c; c,0] *
      !![1,d/c;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  ring

/-- Local test matrices before multiplying by the unique central valuation
shift. The top-left, bottom-left and bottom-right entries have the exact
sign and powers used to read the two rational Laurent expansions. -/
theorem tester_matrix_entries (si sj x y a b c d : K) :
    (!![si, -si*x;0,1] : Matrix (Fin 2) (Fin 2) K) *
      !![a,b;c,d] * !![sj,y;0,1] =
    !![si*sj*(a-c*x), si*((a-c*x)*y+b-x*d); c*sj,c*y+d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The exact determinant condition is reproduced by the antidiagonal entry. -/
theorem antidiagonal_schur_det (a b c d : K) (hc : c ≠ 0) :
    b-a*d/c = -Matrix.det (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) K)/c := by
  rw [Matrix.det_fin_two_of]
  field_simp
  ring

end OddTwin.Track4

#print axioms OddTwin.Track4.antidiagonal_chart
#print axioms OddTwin.Track4.tester_matrix_entries
#print axioms OddTwin.Track4.antidiagonal_schur_det
