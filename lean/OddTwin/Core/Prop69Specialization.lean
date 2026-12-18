module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OddTwin.Core.Prop69Incidence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Specialized cubic fiber counts for the counterexample to Proposition 6.9

The exact exceptional and deleted point counts are algebraic. This file does not define
topological Euler characteristics and does not make a cohomological claim.
-/

@[expose] public section

namespace OddTwin.Prop69Specialization

open Polynomial Prop69Incidence
open scoped Classical

variable {K : Type*} [Field K]

/-- The shift for the cubic counterexample. -/
noncomputable def counterexampleShift (K : Type*) [Field K] : K[X] := 2 * X ^ 3 + X

/-- The explicit example meets the squarefree cubic shift conditions. -/
theorem counterexampleShift_isCubicShift : IsCubicShift (counterexampleShift K) := by
  refine ⟨?_, ?_, Prop69AlgebraCert.cubic_shift_squarefree⟩
  · unfold counterexampleShift
    have h2 : (2 : K[X]).natDegree ≤ 0 := by
      rw [← C_ofNat]
      simp
    have h3 : (X ^ 3 : K[X]).natDegree ≤ 3 := by simp
    have hx : (X : K[X]).natDegree ≤ 3 := by norm_num [natDegree_X]
    exact natDegree_add_le_of_le (natDegree_mul_le_of_le h2 h3) hx
  · unfold counterexampleShift
    rw [← C_ofNat]
    norm_num [coeff_add, coeff_C_mul_X_pow, coeff_X]

/-- The specialization of the incidence equivalence to the counterexample. -/
noncomputable def counterexampleIncidenceEquiv :
    NonzeroCubicProjection (counterexampleShift K) ≃
      RepeatedCubicIncidence (counterexampleShift K) :=
  cubicIncidenceEquiv _ counterexampleShift_isCubicShift

/-- Evaluate the discriminant factorization at a point of the projection base. -/
theorem counterexample_discriminant_eval (s : K) :
    (projectionFiberCubic (counterexampleShift K) s).discr =
      4 * (6 * s ^ 2 - 1) ^ 2 * (3 * s ^ 2 + 1) := by
  have h := congrArg (fun P : K[X] ↦ P.eval s)
    (Prop69AlgebraCert.cubic_projection_discriminant (R := K))
  rw [projectionFiberCubic_discr]
  simpa [counterexampleShift] using h

/-- The exceptional projection values are exactly the two disjoint quadratic root sets. -/
theorem counterexample_discriminant_zero_iff [CharZero K] (s : K) :
    (projectionFiberCubic (counterexampleShift K) s).discr = 0 ↔
      s ^ 2 = 1 / 6 ∨ s ^ 2 = -(1 / 3) := by
  rw [counterexample_discriminant_eval]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · have h' := (mul_eq_zero.mp h).resolve_left (by norm_num : (4 : K) ≠ 0)
      have h'' : 6 * s ^ 2 - 1 = 0 := by simpa [pow_two, mul_eq_zero] using h'
      left
      linear_combination (1 / 6 : K) * h''
    · right
      linear_combination (1 / 3 : K) * h
  · rintro (h | h)
    · have h' : 6 * s ^ 2 - 1 = 0 := by linear_combination 6 * h
      simp [h']
    · have h' : 3 * s ^ 2 + 1 = 0 := by linear_combination 3 * h
      simp [h']

/-- The shift has the root zero and the two roots of a nonzero quadratic value. -/
theorem counterexample_shift_zero_iff [CharZero K] (s : K) :
    (counterexampleShift K).eval s = 0 ↔ s = 0 ∨ s ^ 2 = -(1 / 2) := by
  have h : (counterexampleShift K).eval s = s * (2 * s ^ 2 + 1) := by
    simp [counterexampleShift]
    ring
  rw [h, mul_eq_zero]
  constructor
  · rintro (h₀ | h₁)
    · exact Or.inl h₀
    · right
      linear_combination (1 / 2 : K) * h₁
  · rintro (h₀ | h₁)
    · exact Or.inl h₀
    · right
      linear_combination 2 * h₁

private theorem ne_neg_of_sq_ne_zero [CharZero K] {s : K} (h : s ^ 2 ≠ 0) : s ≠ -s := by
  intro he
  have hh : 2 * s = 0 := by linear_combination he
  have hs := (mul_eq_zero.mp hh).resolve_left (by norm_num : (2 : K) ≠ 0)
  exact h (by simp [hs])

/-- There are exactly four exceptional base values of the projection for this cubic shift. -/
theorem counterexample_exceptional_base_count [CharZero K] [IsAlgClosed K] :
    ∃ E : Finset K, E.card = 4 ∧ ∀ s : K,
      s ∈ E ↔ (projectionFiberCubic (counterexampleShift K) s).discr = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 6 : K) (by decide : 0 < 2)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 / 3) : K) (by decide : 0 < 2)
  have hrn : r ≠ -r := ne_neg_of_sq_ne_zero (by rw [hr]; norm_num)
  have htn : t ≠ -t := ne_neg_of_sq_ne_zero (by rw [ht]; norm_num)
  have hd : r ^ 2 ≠ t ^ 2 := by rw [hr, ht]; norm_num
  have hc {a b : K} (ha : a ^ 2 = r ^ 2) (hb : b ^ 2 = t ^ 2) : a ≠ b := by
    intro h
    subst b
    exact hd (ha.symm.trans hb)
  have hrmem : r ∉ ({-r, t, -t} : Finset K) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hrn, hc rfl rfl, hc rfl (by ring)⟩
  have hrmem' : -r ∉ ({t, -t} : Finset K) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hc (by ring) rfl, hc (by ring) (by ring)⟩
  refine ⟨{r, -r, t, -t}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hrmem, Finset.card_insert_of_notMem hrmem', Finset.card_pair htn]
  · intro s
    rw [counterexample_discriminant_zero_iff, ← hr, ← ht,
      sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]
    simp [or_assoc]

/-- Exactly three points of the full projection curve have `d = 0`: one above each root of
the specialized shift. -/
theorem counterexample_deleted_base_count [CharZero K] [IsAlgClosed K] :
    ∃ Z : Finset K, Z.card = 3 ∧ ∀ s : K,
      s ∈ Z ↔ 0 ∈ (projectionFiberCubic (counterexampleShift K) s).roots := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 / 2) : K) (by decide : 0 < 2)
  have htsq : t ^ 2 ≠ 0 := by rw [ht]; norm_num
  have htn : t ≠ -t := ne_neg_of_sq_ne_zero htsq
  have ht0 : t ≠ 0 := by
    intro ht'
    exact htsq (by simp [ht'])
  have h0mem : (0 : K) ∉ ({t, -t} : Finset K) := by simp [ht0, Ne.symm ht0]
  refine ⟨{0, t, -t}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem h0mem, Finset.card_pair htn]
  · intro s
    rw [zero_mem_projectionFiberCubic_roots_iff, counterexample_shift_zero_iff, ← ht,
      sq_eq_sq_iff_eq_or_eq_neg]
    simp

/-- The removed zero-difference points are not in the exceptional projection fibers. -/
theorem counterexample_deleted_values_not_exceptional [CharZero K] {s : K}
    (h : 0 ∈ (projectionFiberCubic (counterexampleShift K) s).roots) :
    (projectionFiberCubic (counterexampleShift K) s).discr ≠ 0 := by
  rw [zero_mem_projectionFiberCubic_roots_iff, counterexample_shift_zero_iff] at h
  intro hz
  rw [counterexample_discriminant_zero_iff] at hz
  rcases h with rfl | h
  · norm_num at hz
  · rcases hz with h₁ | h₂
    · exact (by norm_num : (1 / 6 : K) ≠ -(1 / 2)) (h₁.symm.trans h)
    · exact (by norm_num : (-(1 / 3) : K) ≠ -(1 / 2)) (h₂.symm.trans h)

/-- At the explicit cubic, every exceptional projection fiber has two points
and every other fiber has three. This counts the full fibers, before the deletions. -/
theorem counterexample_full_fiber_count [CharZero K] [IsAlgClosed K] (s : K) :
    (projectionFiberCubic (counterexampleShift K) s).roots.toFinset.card =
      if s ^ 2 = 1 / 6 ∨ s ^ 2 = -(1 / 3) then 2 else 3 := by
  rw [projectionFiberCubic_distinct_root_count counterexampleShift_isCubicShift.squarefree s
    (IsAlgClosed.splits _), counterexample_discriminant_zero_iff]
  simp

/-- In midpoint coordinates `s = x + y`, `d = 2y`, the projection curve is the
union of a line and a conic. This is the algebraic identity behind an alternative
constructible stratification of the cubic example. -/
theorem counterexample_projection_midpoint (x y : K) :
    (2 * y) ^ 3 - (counterexampleShift K).derivative.eval (x + y) * (2 * y) +
      2 * (counterexampleShift K).eval (x + y) =
      2 * x * (2 * x ^ 2 + 1 - 6 * y ^ 2) := by
  have h : (counterexampleShift K).derivative = 6 * X ^ 2 + 1 := by
    simp [counterexampleShift, Polynomial.derivative_mul, Polynomial.C_ofNat]
    ring
  rw [h]
  simp [counterexampleShift]
  ring

end OddTwin.Prop69Specialization
