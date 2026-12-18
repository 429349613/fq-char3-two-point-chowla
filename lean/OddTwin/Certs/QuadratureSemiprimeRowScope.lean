module

public import OddTwin.Certs.QuadratureOrderedUnion
import Mathlib.Tactic

/-! Exact retained geometry and the scope of a proposed row argument for
the joint two-prime contribution. The witnesses are real degree ratios,
not assertions that particular irreducibles or cancellations exist. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion

open UniversalBridge
open scoped BigOperators

/-- Under the proposed cutoffs, a marked partition has at most two parts
whenever all its parts are strictly above its own cutoff. -/
theorem retained_part_count_le_two {u v : ℝ} (h : Retained u v)
    {k : ℕ} (parts : Fin k → ℝ) (which : Bool)
    (hm : (∑ i, parts i) = if which then v else u)
    (hp : ∀ i, (if which then 1 - 2 * u else 1 - 3 * u + v) < parts i) :
    k ≤ 2 := by
  by_cases hk : k = 0
  · simp [hk]
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hv := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty (α := Fin k)) (fun i _ => hp i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  rw [hm] at hv
  obtain ⟨hd, hd', _, _⟩ := retained_ratio_domain h
  have hvc : v ≤ 3 * (1 - 2*u) := by linarith [h.2.1, h.2.2.2.1]
  have huc : u ≤ 3 * (1 - 3*u + v) := by linarith [h.2.1, h.2.2.2.1]
  by_contra! hn
  have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
  cases which
  · simp only [Bool.false_eq_true, ite_false] at hv
    have hz := mul_le_mul_of_nonneg_right h3 hd'.le
    linarith
  · simp only [ite_true] at hv
    have hz := mul_le_mul_of_nonneg_right h3 hd.le
    linarith

/-- A retained interior ratio pair can satisfy both semiprime cutoff tests
and both extra linear relations cited for the joint deletion. Moreover, the
primitive application that pairs one component against the entire other
mark satisfies neither printed branch inequality, even with zero margin
and the smallest odd characteristic. This is not a counterexample to
another choice of row or to the conclusion of the analytic lemma. -/
theorem retained_semiprime_component_full_row_witness :
    let u : ℝ := 21 / 50
    let v : ℝ := 17 / 40
    let a := u / 2
    let b := v / 2
    Retained u v ∧
    1 - 3*u + v < a ∧ 1 - 2*u < b ∧
    a + a = u ∧ b + b = v ∧
    4*u + 3*v < 3 ∧ v - (1 - 2*u) < u ∧
    b < u ∧ a < v ∧
    1 - u - b < 2 * (u - b) ∧ 1 + b < 4*u ∧
    1 - v - a < 2 * (v - a) ∧ 1 + a < 4*v := by
  norm_num [Retained]

end OddTwin.Certs.Quadrature.OrderedUnion
