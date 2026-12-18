module

public import OddTwin.Certs.SchurWeylActiveRelabel
public import OddTwin.Certs.SawinC1OverlapArithmetic

/-!
# The actual restricted invariant dimensions in Sawin's C1 coefficient

The finite sum is proved by reindexing the actual equivariant
factorization, using the genuine active and removed-space ranks.
-/

@[expose] public section

open Finset Equiv
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace OddTwin.Certs.SchurWeyl

noncomputable section

variable (K : Type) [Field K] [CharZero K]

/-- Every actual fixed-space tensor block is finite-dimensional. -/
theorem finiteRestrictedFactor (m p r l b : ℕ) :
    Module.Finite K (RestrictedFixedFactor K (Fin m) p r l b) := by
  let T := ActiveOrientationCarrier K (Fin m) p l
  let I := ActiveOrientationInvariants K (Fin m) p l
  let J := (letterPermutation K (Fin r) b).invariants
  let _ : AddCommGroup T := TensorProduct.addCommGroup
  let _ : AddCommGroup I := I.addCommGroup
  let _ : AddCommGroup J := J.addCommGroup
  let coeffBasis := (Pi.basisFun K (Fin p → Fin m)).map
    (tensorCoordinates (K := K) (I := Fin p) (A := Fin m)).symm
  let _ : Module.Finite K T :=
    Module.Finite.of_basis (coeffBasis.tensorProduct (orientationBasis K (Fin p) l))
  let _ : IsNoetherian K T := isNoetherian_of_isNoetherianRing_of_finite K T
  let _ : Module.Finite K (twistedWords (A := Fin r) (signCharacter K (Fin b))) :=
    Module.Finite.of_basis (orientationBasis K (Fin r) b)
  let _ : Module.Finite K I := Module.Finite.of_injective I.subtype (Submodule.subtype_injective _)
  let _ : Module.Finite K J := Module.Finite.of_injective J.subtype (Submodule.subtype_injective _)
  let _ : Module.Free K I := Module.Free.of_divisionRing K I
  let _ : Module.Free K J := Module.Free.of_divisionRing K J
  exact Module.Finite.of_basis ((Module.Free.chooseBasis K I).tensorProduct (Module.Free.chooseBasis K J))

/-- Sawin's restricted fixed-space rank equals the explicit dimension sum, for any
chosen relabelling of the active and removed slots. -/
theorem actualRestricted_finrank_eq_model (m : ℕ) {d k p r : ℕ}
    (hm : 1 ≤ m) (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :
    (Module.finrank K (ActualRestrictedInvariants K (Fin m) e) : ℤ) =
      SawinC1.removedDimensionModel m d k r := by
  have hp : p + r = d + k := by simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  let _ (j : Fin (k + 1)) : Module.Finite K (RestrictedFixedFactor K (Fin m) p r (k - j.val) j.val) :=
    finiteRestrictedFactor K m p r _ _
  let f (a b : ℕ) := if b ≤ 1 then (m.choose (d - a) : ℤ) * SawinC1.symmetricBlockSize m (k - b) else 0
  have hf : SawinC1.removedDimensionModel m d k r = SawinC1.overlapSum d k r f := by
    rw [SawinC1.removedDimensionModel_piecewise, SawinC1.overlapSum_by_left]
    apply sum_congr rfl
    intro a _
    by_cases h : a ≤ r ∧ r - a ≤ k
    · simp [f, h.1, h.2]
    · have hn : ¬ (a ≤ r ∧ r - a ≤ k ∧ r - a ≤ 1) := fun x => h ⟨x.1, x.2.1⟩
      rw [ite_eq_right hn, ite_eq_right h]
  rw [hf, SawinC1.overlapSum_by_right, (actualRestrictedFixedEquiv K (Fin m) e).finrank_eq,
    Module.finrank_pi_fintype]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun b =>
    (Module.finrank K (RestrictedFixedFactor K (Fin m) p r (k - b) b) : ℤ))]
  apply sum_congr rfl
  intro b hb
  have hbk : b ≤ k := by simpa using hb
  rw [restrictedFixedFactor_finrank K _ _ _ _ _ hm]
  by_cases h : b ≤ r ∧ r - b ≤ d
  · have hl : k - b ≤ p := by omega
    have he : p - (k - b) = d - (r - b) := by omega
    by_cases h1 : b ≤ 1
    · rw [ite_eq_left ⟨hl, h.1, h1⟩, ite_eq_left h]
      simp only [f, ite_eq_left h1, he, SawinC1.symmetricBlockSize_eq, Int.natCast_mul]
    · rw [ite_eq_right (fun x => h1 x.2.2), ite_eq_left h]
      simp [f, h1]
  · have hn : ¬ (k - b ≤ p ∧ b ≤ r ∧ b ≤ 1) := by
      intro x
      apply h
      exact ⟨x.2.1, by omega⟩
    rw [ite_eq_right hn, ite_eq_right h]
    rfl

/-- The canonical active/removed relabelling of `d+k` original slots. -/
def canonicalRestrictedRelabel (d k r : ℕ) (hr : r ≤ d + k) :
    (Fin (d + k - r) ⊕ Fin r) ≃ (Fin d ⊕ Fin k) :=
  (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr))).trans finSumFinEquiv.symm

/-- The genuine dimension function on permitted removed sizes, extended
by zero beyond the number of original slots. -/
def actualRestrictedDimension (m d k r : ℕ) : ℤ :=
  if hr : r ≤ d + k then
    Module.finrank K (ActualRestrictedInvariants K (Fin m) (canonicalRestrictedRelabel d k r hr))
  else 0

theorem actualRestrictedDimension_eq_model (m d k r : ℕ) (hm : 1 ≤ m) (hr : r ≤ d + k) :
    actualRestrictedDimension K m d k r = SawinC1.removedDimensionModel m d k r := by
  rw [actualRestrictedDimension, dite_eq_left hr]
  exact actualRestricted_finrank_eq_model K m hm _

/-- Sawin's subtracted alternating dimension sum now uses actual restricted invariants. -/
theorem actualRestrictedDimensionCorrection_eq_model (m d k : ℕ) (hm : 1 ≤ m) :
    SawinC1.sawinDimensionCorrection m (d + k) (actualRestrictedDimension K m d k) =
      SawinC1.sawinDimensionCorrection m (d + k) (SawinC1.removedDimensionModel m d k) := by
  unfold SawinC1.sawinDimensionCorrection
  apply sum_congr rfl
  intro r hr
  rw [actualRestrictedDimension_eq_model K m d k r hm (by simpa using hr)]

/-- The finite leading derivative overlap sum minus the genuine restricted dimension
correction has the positive closed coefficient. This statement leaves the
identification of the leading derivative sum with the actual diagonal trace separate. -/
theorem restrictedMixedDerivative_actualDimension_eq_positive (m d k : ℕ) (hm : 2 ≤ m) :
    (∑ r ∈ range (d + k + 1), (-1 : ℤ)^r * restrictedMixedDerivativeModel m d k r) -
      SawinC1.sawinDimensionCorrection m (d + k) (actualRestrictedDimension K m d k) =
      SawinC1.positiveC1Count m d k := by
  rw [actualRestrictedDimensionCorrection_eq_model K _ _ _ (by omega)]
  exact restrictedC1Model_eq_positive m d k hm

/-- Once the leading actual mixed trace derivatives are identified overlap by overlap,
the coefficient in the manuscript follows using the genuine dimension correction. -/
theorem actualRestrictedC1_of_mixedDerivative (m n d : ℕ) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d ≤ n) (D : ℕ → ℤ)
    (hD : ∀ r, r ≤ n → D r = restrictedMixedDerivativeModel m d (n - d) r) :
    (∑ r ∈ range (n + 1), (-1 : ℤ)^r * D r) -
      SawinC1.sawinDimensionCorrection m n (actualRestrictedDimension K m d (n - d)) =
      SawinC1.manuscriptC1Count m n d := by
  have hsum : (∑ r ∈ range (n + 1), (-1 : ℤ)^r * D r) =
      ∑ r ∈ range (n + 1), (-1 : ℤ)^r * restrictedMixedDerivativeModel m d (n - d) r := by
    apply sum_congr rfl
    intro r hr
    rw [hD r (by simpa using hr)]
  have hn' : d + (n - d) = n := by omega
  have hmain := restrictedMixedDerivative_actualDimension_eq_positive K m d (n - d) hm
  have hcount := SawinC1.correctedC1Count_eq_manuscript m n d hm hn
  have hp := SawinC1.correctedC1Count_eq_positive m d (n - d) hm
  rw [hsum, ← hcount, hp]
  simpa only [hn'] using hmain

end
end OddTwin.Certs.SchurWeyl
