module

public import OddTwin.Track4.BranchUnitRemoval
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F]

/-- Exact Euclidean quotient/remainder parametrization of the larger box. -/
def residueSplit {a b : ℕ} (A : OddTwin.M F a) :
    (OddTwin.V F a × OddTwin.V F b) ≃ OddTwin.V F (a+b) where
  toFun t := ⟨t.1.val+A.val*t.2.val, (OddTwin.V F (a+b)).add_mem
    (mem_degreeLT.mpr ((mem_degreeLT.mp t.1.property).trans_le (by exact_mod_cast Nat.le_add_right a b)))
    (mem_degreeLT.mpr (by
      by_cases ht : t.2.val = 0
      · simp [ht]
      · rw [degree_mul, degree_eq_natDegree A.property.1.ne_zero, A.property.2,
          Nat.cast_add]
        exact WithBot.add_lt_add_left (by simp) (mem_degreeLT.mp t.2.property)))⟩
  invFun p := ⟨⟨p.val %ₘ A.val, mem_degreeLT.mpr (by
      have h := degree_modByMonic_lt p.val A.property.1
      rw [degree_eq_natDegree A.property.1.ne_zero, A.property.2] at h
      exact h)⟩,
    ⟨p.val /ₘ A.val, mem_degreeLT.mpr (by
      by_cases hq : p.val /ₘ A.val = 0
      · simp [hq]
      · have hp : p.val ≠ 0 := by intro hh; exact hq (by simp [hh])
        have hh := mem_degreeLT.mp p.property
        have hl : A.val.degree ≤ p.val.degree :=
          le_of_not_gt (fun h => hq ((divByMonic_eq_zero_iff A.property.1).mpr h))
        rw [degree_eq_natDegree hp, Nat.cast_lt] at hh
        rw [degree_eq_natDegree hp, degree_eq_natDegree A.property.1.ne_zero,
          A.property.2, Nat.cast_le] at hl
        rw [degree_eq_natDegree hq, natDegree_divByMonic p.val A.property.1,
          A.property.2, Nat.cast_lt]
        omega)⟩⟩
  left_inv := by
    rintro ⟨r,q⟩
    have hdeg : r.val.degree < A.val.degree := by
      rw [degree_eq_natDegree A.property.1.ne_zero, A.property.2]
      exact mem_degreeLT.mp r.property
    apply Prod.ext <;> apply Subtype.ext
    · exact (div_modByMonic_unique q.val r.val A.property.1 ⟨rfl, hdeg⟩).2
    · exact (div_modByMonic_unique q.val r.val A.property.1 ⟨rfl, hdeg⟩).1
  right_inv := fun p => Subtype.ext (modByMonic_add_div p.val A.val)

/-- One-variable phase sums in a full degree a+b box, with any weight that
depends only on the residue modulo A. This packages the entire lift sum
needed for the nonunit filter. -/
theorem weighted_determinant_fibres [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {a b : ℕ} (hb : 0 < b) (A : OddTwin.M F a) (B : OddTwin.M F b)
    (m t : F[X]) (w : F[X] → ℂ) :
    (∑ x : OddTwin.V F (a+b),
      w (x.val %ₘ A.val) * OddTwin.residueChar F ψ (A.val*B.val) (m*x.val+t)) =
      if B.val ∣ m then (Fintype.card F : ℂ)^b *
        ∑ y : OddTwin.V F a,
          w y.val * OddTwin.residueChar F ψ (A.val*B.val) (m*y.val+t) else 0 := by
  calc
    _ = ∑ z : OddTwin.V F a × OddTwin.V F b,
      w z.1.val * OddTwin.residueChar F ψ (A.val*B.val) (m*(z.1.val+A.val*z.2.val)+t) := by
      apply Fintype.sum_equiv (residueSplit F A).symm
      intro x
      change _ = w (x.val %ₘ A.val) * OddTwin.residueChar F ψ (A.val*B.val)
        (m*((x.val %ₘ A.val)+A.val*(x.val /ₘ A.val))+t)
      rw [modByMonic_add_div]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, determinant_fibre_fourier F ψ hψ hb A.property.1 B]
      split_ifs with h
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · simp

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.residueSplit
#print axioms P5Bridge.DrinfeldGL2.weighted_determinant_fibres
