module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finite signed D₃ ledger. No polynomial-counting hypothesis, model
coupling, asymptotic estimate, or comparison-rate claim is made here. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.D3SignedFinite
noncomputable section

variable {I L A : Type*} [Fintype I] [Fintype L]

def center (H U μ : I → ℝ) (i : I) : ℝ := H i - μ i * U i

/-- A single scalar comparison; no model mass is assigned to any row. -/
theorem telescope (N C : ℝ) (w H U μ : I → ℝ) :
    N * (∑ i : I, w i * H i) - C =
      N * (∑ i : I, w i * center H U μ i) +
        (N * (∑ i : I, w i * (μ i * U i)) - C) := by
  have h : (∑ i : I, w i * center H U μ i) =
      (∑ i : I, w i * H i) - (∑ i : I, w i * (μ i * U i)) := by
    simp only [center, mul_sub, sum_sub_distrib]
  rw [h]
  ring

/-- Ordered empirical pair classes. Inputs 'share' and 'high' are to
be specialized to the actual shared modulus and cofactor-gcd predicates. -/
inductive Cell where
  | equal | shared | high | low
  deriving DecidableEq

instance : Fintype Cell :=
  ⟨{Cell.equal, Cell.shared, Cell.high, Cell.low}, fun d => by cases d <;> simp⟩

def classify [DecidableEq A] (a : I → A) (share high : I → I → Bool)
    (i k : I) : Cell :=
  if a i = a k then .equal else
  if share i k then .shared else if high i k then .high else .low

def pairMoment (cell : I → I → Cell) (d : Cell)
    (w X Y : I → ℝ) : ℝ :=
  ∑ i : I, ∑ k : I,
    if cell i k = d then (w i * w k) * (X i * Y k) else 0

/-- The same paired mask occurs in all four signed terms, even when
one or both actual hit indicators are replaced by the unit center. -/
theorem pairMoment_center (cell : I → I → Cell) (d : Cell)
    (w H U μ : I → ℝ) :
    pairMoment cell d w (center H U μ) (center H U μ) =
      pairMoment cell d w H H - pairMoment cell d w H (fun i => μ i * U i) -
        pairMoment cell d w (fun i => μ i * U i) H +
          pairMoment cell d w (fun i => μ i * U i) (fun i => μ i * U i) := by
  simp only [pairMoment, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  by_cases h : cell i k = d
  · simp only [ite_eq_left h, center]
    ring
  · simp [h]

/-- Each outer box is handled by applying this identity to its own
finite atom type; the outer sum can then be taken without extra data. -/
theorem square_partition (cell : I → I → Cell) (w K : I → ℝ) :
    (∑ i : I, w i * K i)^2 = ∑ d : Cell, pairMoment cell d w K K := by
  rw [pow_two, sum_mul]
  simp only [mul_sum, pairMoment]
  rw [sum_comm (s := (univ : Finset Cell))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset Cell))]
  apply sum_congr rfl
  intro k _
  simp [sum_ite_eq]; ring

variable [DecidableEq L]

def fibreMass (p : I → L) (w : I → ℝ) (l : L) : ℝ :=
  ∑ i ∈ (univ.filter fun i => p i = l), |w i|

private theorem weighted_push (p : I → L) (w : I → ℝ) (g : L → ℝ) :
    (∑ i : I, |w i| * g (p i)) =
      ∑ l : L, fibreMass p w l * g l := by
  rw [← Finset.sum_fiberwise univ p (fun i => |w i| * g (p i))]
  apply sum_congr rfl
  intro l _
  rw [fibreMass, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

/-- Two-axis absolute domination with a genuinely coupled kernel.
'cap' bounds the total weight of preimages, not an individual lift.
A class restriction can be part of Majorant and need not factor. -/
theorem pair_fibre_domination (p : I → L) (w : I → ℝ)
    (actual : I → I → ℝ) (Majorant : L → L → ℝ) (cap : L → ℝ)
    (hMajorant : ∀ l m, 0 ≤ Majorant l m)
    (hWeight : ∀ l, fibreMass p w l ≤ cap l)
    (hActual : ∀ i k, |actual i k| ≤ Majorant (p i) (p k)) :
    |∑ i : I, ∑ k : I, w i * w k * actual i k| ≤
      ∑ l : L, ∑ m : L, cap l * cap m * Majorant l m := by
  have hcap : ∀ l, 0 ≤ cap l := fun l =>
    (sum_nonneg (fun i _ => abs_nonneg (w i)) : 0 ≤ fibreMass p w l).trans (hWeight l)
  calc
    _ ≤ ∑ i : I, ∑ k : I, |w i| * (|w k| * Majorant (p i) (p k)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hActual i k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = ∑ l : L, ∑ m : L, fibreMass p w l * fibreMass p w m * Majorant l m := by
      have hrow (i : I) : (∑ k : I, |w k| * Majorant (p i) (p k)) =
          ∑ m : L, fibreMass p w m * Majorant (p i) m :=
        weighted_push p w (fun m => Majorant (p i) m)
      simp only [← mul_sum, hrow]
      rw [weighted_push p w (fun l => ∑ m : L, fibreMass p w m * Majorant l m)]
      apply sum_congr rfl
      intro l _
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      ring
    _ ≤ _ := by
      refine sum_le_sum fun l _ => sum_le_sum fun m _ => ?_
      apply mul_le_mul_of_nonneg_right _ (hMajorant l m)
      exact mul_le_mul (hWeight l) (hWeight m)
        (sum_nonneg (fun i _ => abs_nonneg (w i)) : 0 ≤ fibreMass p w m) (hcap l)

end
end OddTwin.D3SignedFinite
