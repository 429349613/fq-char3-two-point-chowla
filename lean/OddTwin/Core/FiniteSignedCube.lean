module

public import OddTwin.Core.FiniteSignedDifferencing
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Real signed cube expansion and finite exceptional union bound

For a real-valued quadratic character, complex conjugation does not change
any vertex value in iterated differencing. We give the resulting exact
product indexed by the subset-sum vertices used by local CRT collision
bounds.
-/

@[expose] public section

open scoped BigOperators NNRat
open Finset

namespace OddTwin.FiniteSignedDifferencing

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- The shift offset at a Boolean cube vertex. -/
def cubeOffset {r : ℕ} (a : Fin r → G) (b : Fin r → Bool) : G :=
  ∑ i, if b i then a i else 0

theorem cubeOffset_cons {r : ℕ} (a : Fin (r+1) → G) (b : Bool) (t : Fin r → Bool) :
    cubeOffset a (Fin.cons b t) =
      (if b then a 0 else 0) + cubeOffset (fun i => a i.succ) t := by
  simp only [cubeOffset, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem difference_ofReal (a : G) (f : G → ℝ) :
    difference a (fun x => (f x : ℂ)) = fun x => ((f (x+a) * f x : ℝ) : ℂ) := by
  funext x
  simp [difference]

/-- The exact real signed product at every Boolean cube vertex. -/
theorem iteratedDifference_ofReal_eq_cube {r : ℕ}
    (a : Fin r → G) (f : G → ℝ) (x : G) :
    iteratedDifference a (fun y => (f y : ℂ)) x =
      ((∏ b : Fin r → Bool, f (x + cubeOffset a b) : ℝ) : ℂ) := by
  induction r generalizing f with
  | zero => simp [iteratedDifference, cubeOffset]
  | succ r ih =>
    rw [iteratedDifference_succ, difference_ofReal, ih]
    apply congrArg Complex.ofReal
    calc
      _ = ∏ t : Fin r → Bool, ∏ b : Bool, f (x + cubeOffset a (Fin.cons b t)) := by
        apply prod_congr rfl
        intro t _
        rw [Fintype.prod_bool]
        simp only [cubeOffset_cons, ite_true, Bool.false_eq_true, ite_false, zero_add]
        simp only [add_comm, add_left_comm]
      _ = ∏ p : Bool × (Fin r → Bool), f (x + cubeOffset a (Fin.cons p.1 p.2)) :=
        (Fintype.prod_prod_type_right (fun p : Bool × (Fin r → Bool) =>
          f (x + cubeOffset a (Fin.cons p.1 p.2)))).symm
      _ = _ :=
        Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (r+1) => Bool)) _ _ fun _ => rfl

/-- Boolean cube vertices and subsets of the coordinate set. -/
def cubeSubsetEquiv (r : ℕ) : (Fin r → Bool) ≃ Finset (Fin r) where
  toFun b := univ.filter fun j => b j
  invFun s j := decide (j ∈ s)
  left_inv b := by
    funext j
    cases e : b j <;> simp [e]
  right_inv s := by
    ext j
    simp

theorem cubeOffset_eq_sum_subset {r : ℕ} (a : Fin r → G) (b : Fin r → Bool) :
    cubeOffset a b = ∑ i ∈ cubeSubsetEquiv r b, a i := by
  simp only [cubeSubsetEquiv, Equiv.coe_fn_mk, sum_filter, cubeOffset]

/-- For quadratic-character applications we may use subsets as the
vertices: the arguments are exactly `x + sum_(i∈S) a_i`. -/
theorem iteratedDifference_ofReal_eq_subset_cube {r : ℕ}
    (a : Fin r → G) (f : G → ℝ) (x : G) :
    iteratedDifference a (fun y => (f y : ℂ)) x =
      ((∏ S : Finset (Fin r), f (x + ∑ i ∈ S, a i) : ℝ) : ℂ) := by
  rw [iteratedDifference_ofReal_eq_cube]
  apply congrArg Complex.ofReal
  exact Fintype.prod_equiv (cubeSubsetEquiv r) _ _ fun b => by rw [cubeOffset_eq_sum_subset]

/-- Finite union bound for the bad-shift probability, written in the
normalized density convention of the iterated differencing theorem. -/
theorem density_biUnion_le_sum {I T : Type*} [DecidableEq T] [Fintype T]
    (s : Finset I) (bad : I → Finset T) :
    ((s.biUnion bad).dens : ℝ) ≤ ∑ i ∈ s, ((bad i).dens : ℝ) := by
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, ← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_biUnion_le (s := s) (t := bad)))
    (by positivity)

end

end OddTwin.FiniteSignedDifferencing
