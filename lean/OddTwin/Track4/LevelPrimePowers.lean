module

public import OddTwin.Track4.LevelLift
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

open scoped MatrixGroups

namespace OddTwin.Track4

variable {R : Type*} [CommRing R]

/-- A positive power of a maximal ideal gives a local quotient, even if
the original ring is not local. -/
theorem maximal_power_quotient_local (I : Ideal R) [I.IsMaximal] {n : ℕ} (hn : n ≠ 0) :
    IsLocalRing (R ⧸ I^n) := by
  let hnontrivial : Nontrivial (R ⧸ I^n) := Ideal.Quotient.nontrivial_iff.mpr (by
    intro h
    have hle := Ideal.pow_le_self (I := I) hn
    rw [h] at hle
    exact Ideal.IsMaximal.ne_top ‹I.IsMaximal› (top_le_iff.mp hle))
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases ha : a ∈ I
  · right
    have hna : 1-a ∉ I := by
      intro h
      have ho := I.add_mem h ha
      rw [sub_add_cancel] at ho
      exact Ideal.IsMaximal.ne_top ‹I.IsMaximal› ((Ideal.eq_top_iff_one I).mpr ho)
    rw [← map_one (Ideal.Quotient.mk (I^n)), ← map_sub]
    exact Ideal.Quotient.isUnit_mk_pow_of_notMem I hna
  · left
    exact Ideal.Quotient.isUnit_mk_pow_of_notMem I ha

/-- Strong approximation at a finite prime-power level in determinant one,
expressed as surjectivity to the product of the local residue factors.
The geometric/adelic identification is a separate step. -/
theorem sl2_lift_maximal_powers {ι : Type*} [Finite ι]
    (P : ι → Ideal R) [∀ i, (P i).IsMaximal] (hP : Function.Injective P)
    (k : ι → ℕ) (hk : ∀ i, k i ≠ 0) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2)
      (RingHom.pi fun i => Ideal.Quotient.mk (P i ^ k i))) := by
  let hlocal (i : ι) : IsLocalRing (R ⧸ (P i ^ k i)) := maximal_power_quotient_local (P i) (hk i)
  refine sl2_lift_crt (fun i => P i ^ k i) ?_
  intro i j hij
  exact (Ideal.isCoprime_of_isMaximal (fun h => hij (hP h))).pow

end OddTwin.Track4

#print axioms OddTwin.Track4.maximal_power_quotient_local
#print axioms OddTwin.Track4.sl2_lift_maximal_powers
