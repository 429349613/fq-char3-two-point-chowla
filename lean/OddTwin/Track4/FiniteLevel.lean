module

public import OddTwin.Track4.LevelLift
public import OddTwin.Core.Basic
public import Mathlib.RingTheory.Ideal.Nonunits

@[expose] public section

open Polynomial
open scoped MatrixGroups Classical

namespace OddTwin.Track4

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Finite rings have the required unit-pivot property: choose a pivot
separately modulo each maximal ideal, then lift all residues by CRT. -/
theorem finite_ring_pivot [Finite S] (a c : S) (h : IsCoprime a c) :
    ∃ t, IsUnit (a+t*c) := by
  let ι := {I : Ideal S // I.IsMaximal}
  let I (i : ι) : Ideal S := i.val
  have hI (i : ι) : (I i).IsMaximal := i.property
  have hfinite : Finite ι := Finite.of_injective (fun i : ι => (i.val : Set S))
    (fun _ _ hxy => Subtype.ext (SetLike.coe_injective hxy))
  have hpair : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    exact Ideal.isCoprime_of_isMaximal (fun h => hij (Subtype.ext h))
  let f : ∀ i : ι, S ⧸ I i := fun i => if a ∈ I i then 1 else 0
  obtain ⟨u,hu⟩ := Ideal.quotientInfToPiQuotient_surj hpair f
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨t, ?_⟩
  by_contra hnu
  obtain ⟨J,hJ,hmem⟩ := exists_max_ideal_of_mem_nonunits hnu
  let j : ι := ⟨J,hJ⟩
  have hj := congrFun hu j
  rw [Ideal.quotientInfToPiQuotient_mk'] at hj
  change Ideal.Quotient.mk J t = if a ∈ J then 1 else 0 at hj
  have hz := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_add, map_mul, hj] at hz
  by_cases ha : a ∈ J
  · have hza := (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    rw [ite_eq_left ha, hza, one_mul, zero_add] at hz
    have hmc := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨x,y,hxy⟩ := h
    have := J.add_mem (J.mul_mem_left x ha) (J.mul_mem_left y hmc)
    rw [hxy] at this
    exact hJ.ne_top ((Ideal.eq_top_iff_one J).mpr this)
  · rw [ite_eq_right ha, zero_mul, add_zero] at hz
    exact ha (Ideal.Quotient.eq_zero_iff_mem.mp hz)

/-- Reduction on SL₂ is surjective through any surjective ring map with
finite target. -/
theorem sl2_lift_finite [Finite S] (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) :=
  sl2_lift f hf finite_ring_pivot

variable (F : Type*) [Field F] [Fintype F]

/-- A polynomial quotient by a monic modulus is finite by Euclidean
remainder representatives, even when the modulus is not squarefree. -/
theorem polynomial_residue_finite {d : ℕ} (Q : OddTwin.M F d) :
    Finite (F[X] ⧸ Ideal.span {Q.val}) := by
  let I : Ideal F[X] := Ideal.span {Q.val}
  let f : OddTwin.V F d → F[X] ⧸ I := fun x => Ideal.Quotient.mk I x.val
  refine Finite.of_surjective f ?_
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hd : (a %ₘ Q.val).degree < (d : WithBot ℕ) := by
    have h := degree_modByMonic_lt a Q.property.1
    rwa [degree_eq_natDegree Q.property.1.ne_zero, Q.property.2] at h
  refine ⟨⟨a %ₘ Q.val, mem_degreeLT.mpr hd⟩, ?_⟩
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (dvd_modByMonic_sub _ _))

/-- The exact finite-level lifting used in the manuscript: reduction modulo
any monic Q over a finite field, with no squarefree restriction, lifts
determinant-one matrices and hence primitive flags. -/
theorem sl2_lift_polynomial_level {d : ℕ} (Q : OddTwin.M F d) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2)
      (Ideal.Quotient.mk (Ideal.span {Q.val}))) := by
  let hfinite := polynomial_residue_finite F Q
  exact sl2_lift_finite _ Ideal.Quotient.mk_surjective

theorem lift_polynomial_primitive_column {d : ℕ} (Q : OddTwin.M F d)
    (a c : F[X] ⧸ Ideal.span {Q.val}) (h : IsCoprime a c) :
    ∃ M : SL(2,F[X]),
      Ideal.Quotient.mk (Ideal.span {Q.val}) (M 0 0) = a ∧
      Ideal.Quotient.mk (Ideal.span {Q.val}) (M 1 0) = c :=
  lift_primitive_column _ (sl2_lift_polynomial_level F Q) a c h

end OddTwin.Track4

#print axioms OddTwin.Track4.finite_ring_pivot
#print axioms OddTwin.Track4.sl2_lift_polynomial_level
#print axioms OddTwin.Track4.lift_polynomial_primitive_column
