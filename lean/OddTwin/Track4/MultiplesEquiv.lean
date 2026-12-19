module

public import OddTwin.Track4.ResidueSplit

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F]

def degreeBoxSwap (a b : ℕ) : OddTwin.V F (a+b) ≃ OddTwin.V F (b+a) where
  toFun x := ⟨x.val, by simpa only [Nat.add_comm a b] using x.property⟩
  invFun x := ⟨x.val, by simpa only [Nat.add_comm b a] using x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Degree-bounded multiples of a monic B are canonically parametrized by the
shorter quotient box. This replaces the change of variables e=B*x in a
nonunit-divisor branch, not an asymptotic approximation. -/
def multiplesBoxEquiv {a b : ℕ} (B : OddTwin.M F b) :
    OddTwin.V F a ≃ {e : OddTwin.V F (a+b) // B.val ∣ e.val} where
  toFun x :=
    let e := (degreeBoxSwap F a b).symm (residueSplit F (b := a) B (0,x))
    ⟨e, by change B.val ∣ 0+B.val*x.val; simp⟩
  invFun e := ((residueSplit F (b := a) B).symm (degreeBoxSwap F a b e.val)).2
  left_inv x := by
    change ((residueSplit F (b := a) B).symm
        (degreeBoxSwap F a b ((degreeBoxSwap F a b).symm
          (residueSplit F (b := a) B (0,x))))).2 = x
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change 0+B.val*(e.val.val /ₘ B.val) = e.val.val
    have hr := (modByMonic_eq_zero_iff_dvd B.property.1).mpr e.property
    simpa only [hr] using modByMonic_add_div e.val.val B.val

@[simp] theorem multiplesBoxEquiv_val {a b : ℕ} (B : OddTwin.M F b) (x : OddTwin.V F a) :
    (multiplesBoxEquiv F B x).val.val = B.val*x.val := by
  change 0+B.val*x.val = B.val*x.val
  exact zero_add _

/-- Exact substitution under arbitrary weights on the restricted list of
polynomials, with no duplication or omission of residues. -/
theorem sum_multiples_box [Fintype F] {a b : ℕ}
    (B : OddTwin.M F b) (f : F[X] → ℂ) :
    ∑ e ∈ (Finset.univ : Finset (OddTwin.V F (a+b))).filter (fun e => B.val ∣ e.val), f e.val =
      ∑ x : OddTwin.V F a, f (B.val*x.val) := by
  rw [Finset.sum_subtype (p := fun e : OddTwin.V F (a+b) => B.val ∣ e.val) _ (by simp)]
  apply Fintype.sum_equiv (multiplesBoxEquiv F B).symm
  intro e
  obtain ⟨x, rfl⟩ := (multiplesBoxEquiv F B).surjective e
  rw [Equiv.symm_apply_apply, multiplesBoxEquiv_val]

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.multiplesBoxEquiv
#print axioms P5Bridge.DrinfeldGL2.sum_multiples_box
