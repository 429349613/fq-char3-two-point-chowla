module

public import OddTwin.Track4.FiniteLevel
public import Mathlib.GroupTheory.Coset.Defs

@[expose] public section

open Polynomial
open scoped MatrixGroups

namespace OddTwin.Track4

variable (R : Type*) [CommRing R]

/-- The standard upper triangular subgroup in determinant one. -/
def slUpperTriangular : Subgroup SL(2,R) where
  carrier := {M | M 1 0 = 0}
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0; simp
  mul_mem' := by
    intro A B hA hB
    change (A : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 at hA
    change (B : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 at hB
    change ((A*B : SL(2,R)) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    simp
  inv_mem' := by
    intro A hA
    change (A : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 at hA
    change ((A⁻¹ : SL(2,R)) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simpa using congrArg Neg.neg hA

variable {G H : Type*} [Group G] [Group H]

def mapCoset (f : G →* H) (K : Subgroup H) : G ⧸ K.comap f → H ⧸ K :=
  Quotient.lift (fun x => (f x : H ⧸ K)) (by
    intro a b h
    apply QuotientGroup.eq.mpr
    have hh : (a : G ⧸ K.comap f) = b := Quotient.sound h
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using QuotientGroup.eq.mp hh)

/-- A surjective group homomorphism identifies the coset of the pullback
subgroup with the corresponding coset in the target. No normality of the
upper triangular subgroup is needed. -/
noncomputable def cosetOfSurjective (f : G →* H) (hf : Function.Surjective f)
    (K : Subgroup H) : G ⧸ K.comap f ≃ H ⧸ K := by
  refine Equiv.ofBijective (mapCoset f K) ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        intro h
        have he : (f a : H ⧸ K) = f b := h
        have hh := QuotientGroup.eq.mp he
        apply QuotientGroup.eq.mpr
        simpa only [Subgroup.mem_comap, map_mul, map_inv] using hh
  · intro y
    induction y using Quotient.inductionOn with
    | h b =>
      obtain ⟨a,rfl⟩ := hf b
      exact ⟨QuotientGroup.mk a,rfl⟩

variable (F : Type*) [Field F]

/-- The polynomial congruence subgroup is defined as the pullback of the
upper triangular line stabilizer in the residue ring. -/
noncomputable def gamma0SL {d : ℕ} (Q : OddTwin.M F d) : Subgroup SL(2,F[X]) :=
  (slUpperTriangular (F[X] ⧸ Ideal.span {Q.val})).comap
    (Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (Ideal.span {Q.val})))

theorem mem_gamma0SL_iff {d : ℕ} (Q : OddTwin.M F d) (M : SL(2,F[X])) :
    M ∈ gamma0SL F Q ↔ Q.val ∣ M 1 0 := by
  change Ideal.Quotient.mk (Ideal.span {Q.val}) (M 1 0) = 0 ↔ Q.val ∣ M 1 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

variable [Fintype F]

/-- Exact finite-level flag quotient for the polynomial SL₂ arithmetic
group. This is not the full adelic PGL₂ quotient identification. -/
noncomputable def gamma0SL_cosets {d : ℕ} (Q : OddTwin.M F d) :
    SL(2,F[X]) ⧸ gamma0SL F Q ≃
      SL(2,(F[X] ⧸ Ideal.span {Q.val})) ⧸ slUpperTriangular (F[X] ⧸ Ideal.span {Q.val}) :=
  cosetOfSurjective _
    (sl2_lift_polynomial_level F Q) (slUpperTriangular (F[X] ⧸ Ideal.span {Q.val}))

end OddTwin.Track4

#print axioms OddTwin.Track4.cosetOfSurjective
#print axioms OddTwin.Track4.mem_gamma0SL_iff
#print axioms OddTwin.Track4.gamma0SL_cosets
