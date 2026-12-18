module

public import OddTwin.Certs.SchurWeylActualC1FixedNaturality
public import OddTwin.Certs.SchurWeylActualC1ActiveTrace
public import OddTwin.Certs.SchurWeylActualRestrictedDimensions
public import OddTwin.Certs.SchurWeylRestrictedTracePolynomial

/-!
# The actual restricted diagonal trace and Sawin's coefficient C1

The trace polynomial is identified by evaluating it at every diagonal,
in the literal indexed tensor representation. Differentiating this
polynomial gives the actual C1 coefficient (including the separate
actual dimension correction). Sawin's analytic progression theorem is
not assumed or proved here.
-/

@[expose] public section

open Equiv Function Representation MvPolynomial Finset
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [CharZero K]

/-- The fixed part of the active tensor is finite-dimensional. -/
theorem activeOrientationFixed_finite (m p l : ℕ) :
    Module.Finite K (ActiveOrientationInvariants K (Fin m) p l) := by
  let T := ActiveOrientationCarrier K (Fin m) p l
  let I := ActiveOrientationInvariants K (Fin m) p l
  let _ : AddCommGroup T := TensorProduct.addCommGroup
  let coeffBasis := (Pi.basisFun K (Fin p → Fin m)).map
    (tensorCoordinates (K := K) (I := Fin p) (A := Fin m)).symm
  let _ : Module.Finite K T :=
    Module.Finite.of_basis (coeffBasis.tensorProduct (orientationBasis K (Fin p) l))
  let _ : IsNoetherian K T := isNoetherian_of_isNoetherianRing_of_finite K T
  exact Module.Finite.of_injective I.subtype (Submodule.subtype_injective _)

/-- The removed orientation invariant space is finite-dimensional. -/
theorem removedOrientationFixed_finite (r b : ℕ) :
    Module.Finite K (letterPermutation K (Fin r) b).invariants := by
  let _ : Module.Finite K (twistedWords (A := Fin r) (signCharacter K (Fin b))) :=
    Module.Finite.of_basis (orientationBasis K (Fin r) b)
  exact Module.Finite.of_injective (letterPermutation K (Fin r) b).invariants.subtype
    (Submodule.subtype_injective _)

/-- The trace on one actual fixed tensor factor is the active trace times the removed rank. -/
theorem restrictedFactor_diagonal_trace (m p r l b : ℕ) (lam : Fin m → K) :
    LinearMap.trace K (RestrictedFixedFactor K (Fin m) p r l b)
      (TensorProduct.map (activeOrientationInvariantDiagonal p l lam) LinearMap.id) =
    LinearMap.trace K (ActiveOrientationInvariants K (Fin m) p l)
      (activeOrientationInvariantDiagonal p l lam) *
      (Module.finrank K (letterPermutation K (Fin r) b).invariants : K) := by
  let T := ActiveOrientationCarrier K (Fin m) p l
  let I := ActiveOrientationInvariants K (Fin m) p l
  let J := (letterPermutation K (Fin r) b).invariants
  let _ : AddCommGroup T := TensorProduct.addCommGroup
  let _ : AddCommGroup I := I.addCommGroup
  let _ : AddCommGroup J := J.addCommGroup
  let _ : Module.Finite K I := activeOrientationFixed_finite m p l
  let _ : Module.Finite K J := removedOrientationFixed_finite r b
  let _ : Module.Free K I := Module.Free.of_divisionRing K I
  let _ : Module.Free K J := Module.Free.of_divisionRing K J
  rw [LinearMap.trace_tensorProduct', LinearMap.trace_id]

/-- The actual restricted trace is a sum of the per-overlap fixed tensor traces. -/
theorem actualRestrictedDiagonal_trace_sum (m : ℕ) {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) (lam : Fin m → K) :
    LinearMap.trace K (ActualRestrictedInvariants K (Fin m) e) (actualRestrictedDiagonal e lam) =
      ∑ j : Fin (k + 1),
        LinearMap.trace K (ActiveOrientationInvariants K (Fin m) p (k - j.val))
          (activeOrientationInvariantDiagonal p (k - j.val) lam) *
        (Module.finrank K (letterPermutation K (Fin r) j.val).invariants : K) := by
  let W (j : Fin (k + 1)) := RestrictedFixedFactor K (Fin m) p r (k - j.val) j.val
  let _ (j : Fin (k + 1)) : Module.Finite K (W j) := finiteRestrictedFactor K m p r _ _
  let E := actualRestrictedFixedEquiv K (Fin m) e
  let F (j : Fin (k + 1)) : Module.End K (W j) :=
    TensorProduct.map (activeOrientationInvariantDiagonal p (k - j.val) lam) LinearMap.id
  have h : E.conj (actualRestrictedDiagonal e lam) = LinearMap.pi (fun j => (F j).comp (LinearMap.proj j)) := by
    apply LinearMap.ext
    intro v
    funext j
    change E (actualRestrictedDiagonal e lam (E.symm v)) j = F j (v j)
    rw [show E (actualRestrictedDiagonal e lam (E.symm v)) j = F j ((E (E.symm v)) j) from
      actualRestrictedFixedEquiv_diagonal e lam (E.symm v) j, LinearEquiv.apply_symm_apply]
  let X := ActualRestrictedInvariants K (Fin m) e
  let _ : AddCommGroup (ActualRestrictedCarrier K (Fin m) e) := TensorProduct.addCommGroup
  let _ : AddCommGroup X := (ActualRestrictedInvariants K (Fin m) e).addCommGroup
  let _ (j : Fin (k + 1)) : AddCommGroup (ActiveOrientationCarrier K (Fin m) p (k - j.val)) :=
    TensorProduct.addCommGroup
  let _ (j : Fin (k + 1)) : AddCommGroup (ActiveOrientationInvariants K (Fin m) p (k - j.val)) :=
    (ActiveOrientationInvariants K (Fin m) p (k - j.val)).addCommGroup
  let _ (j : Fin (k + 1)) : AddCommGroup (W j) := TensorProduct.addCommGroup
  have hc : LinearMap.trace K (∀ j, W j) (E.conj (actualRestrictedDiagonal e lam)) =
      LinearMap.trace K X (actualRestrictedDiagonal e lam) :=
    LinearMap.trace_conj' (R := K) (M := X) (N := ∀ j, W j) _ E
  rw [← hc, h, trace_pointwise (W := W) F]
  apply sum_congr rfl
  intro j _
  exact restrictedFactor_diagonal_trace m p r (k - j.val) j.val lam

/-- Every diagonal evaluation of the restricted polynomial gives the trace in Sawin's genuine
restricted space, including the active-only sign. -/
theorem eval₂_actualRestrictedDiagonalTrace (m : ℕ) {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) (lam : Fin m → K) :
    MvPolynomial.eval₂Hom (Nat.castRingHom K) lam (restrictedDiagonalWeightPolynomial m d k r) =
      LinearMap.trace K (ActualRestrictedInvariants K (Fin m) e) (actualRestrictedDiagonal e lam) := by
  have hp : p + r = d + k := by simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e
  rw [restrictedDiagonalWeightPolynomial_by_right, map_sum, actualRestrictedDiagonal_trace_sum]
  rw [Fin.sum_univ_eq_sum_range (fun b =>
    LinearMap.trace K (ActiveOrientationInvariants K (Fin m) p (k - b))
      (activeOrientationInvariantDiagonal p (k - b) lam) *
      (Module.finrank K (letterPermutation K (Fin r) b).invariants : K))]
  apply sum_congr rfl
  intro b hb
  have hbk : b ≤ k := by simpa using hb
  rw [removedOrientationFixed_finrank]
  by_cases hbr : b ≤ r ∧ b ≤ 1
  · rw [ite_eq_left hbr, Nat.cast_one, mul_one]
    by_cases hl : k - b ≤ p
    · have h1 : b ≤ r ∧ r - b ≤ d ∧ b ≤ 1 := ⟨hbr.1, by omega, hbr.2⟩
      rw [ite_eq_left h1]
      have he : p - (k - b) = d - (r - b) := by omega
      let e' : (Fin (p - (k - b)) ⊕ Fin (k - b)) ≃ Fin p :=
        finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hl))
      rw [← he, eval₂_activeOrientationInvariantTrace e' lam]
    · have hn : ¬ (b ≤ r ∧ r - b ≤ d ∧ b ≤ 1) := by omega
      rw [ite_eq_right hn, map_zero]
      let _ := orientationSpace_subsingleton (K := K) (p := p) (l := k - b) (by omega : p < k - b)
      have hz : activeOrientationInvariantDiagonal p (k - b) lam = 0 := by
        apply LinearMap.ext
        intro v
        exact Subsingleton.elim _ _
      rw [hz, map_zero]
  · have hn : ¬ (b ≤ r ∧ r - b ≤ d ∧ b ≤ 1) := fun h => hbr ⟨h.1, h.2.2⟩
    rw [ite_eq_right hn, ite_eq_right hbr, Nat.cast_zero, mul_zero, map_zero]

/-- The formal mixed derivative of the actual diagonal character. -/
def actualRestrictedMixedDerivative (m d k r : ℕ) : ℤ :=
  (MvPolynomial.eval (fun _ => (1 : ℕ))
    (iteratedPartial (Finset.univ : Finset (Fin m)).toList (restrictedDiagonalWeightPolynomial m d k r)) : ℕ)

/-- The actual mixed derivative equals the finite arithmetic overlap model. -/
theorem actualRestrictedMixedDerivative_eq_model (m d k r : ℕ) :
    actualRestrictedMixedDerivative m d k r = restrictedMixedDerivativeModel m d k r := by
  exact mixed_partial_restrictedDiagonalWeightPolynomial m d k r _ (Finset.nodup_toList _) (by simp)

/-- Sawin's actual coefficient C1 for this two-block representation. Its leading terms are
the mixed derivatives of the actual diagonal trace polynomial, and its subtraction uses the
actual restricted invariant dimensions. -/
def actualSawinC1 (K : Type) [Field K] [CharZero K] (m n d : ℕ) : ℤ :=
  (∑ r ∈ range (n + 1), (-1 : ℤ)^r * actualRestrictedMixedDerivative m d (n - d) r) -
    SawinC1.sawinDimensionCorrection m n (actualRestrictedDimension K m d (n - d))

/-- The literal Sawin C1 coefficient is exactly the closed count in the manuscript. -/
theorem actualSawinC1_eq_manuscript (m n d : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d ≤ n) :
    actualSawinC1 K m n d = SawinC1.manuscriptC1Count m n d :=
  actualRestrictedC1_of_mixedDerivative K m n d hm hn hd (actualRestrictedMixedDerivative m d (n - d))
    (fun r _ => actualRestrictedMixedDerivative_eq_model m d (n - d) r)

/-- The actual C1 coefficient also equals the explicitly positive coefficient formula. -/
theorem actualSawinC1_eq_positive (m n d : ℕ) (hm : 2 ≤ m) (hd : d ≤ n) :
    actualSawinC1 K m n d = SawinC1.positiveC1Count m d (n - d) := by
  have he : d + (n - d) = n := by omega
  unfold actualSawinC1
  simp_rw [actualRestrictedMixedDerivative_eq_model]
  simpa only [he] using restrictedMixedDerivative_actualDimension_eq_positive K m d (n - d) hm

/-- Nonnegativity of the actual two-block C1 coefficient. -/
theorem actualSawinC1_nonnegative (m n d : ℕ) (hm : 2 ≤ m) (hd : d ≤ n) :
    0 ≤ actualSawinC1 K m n d := by
  rw [actualSawinC1_eq_positive m n d hm hd, ← SawinC1.correctedC1Count_eq_positive m d (n - d) hm]
  exact SawinC1.correctedC1Count_nonnegative m d (n - d) hm

/-- The actual C1 coefficient vanishes above the permitted exterior degree. -/
theorem actualSawinC1_zero (m n d : ℕ) (hm : 2 ≤ m) (hd : d ≤ n) (hmd : m ≤ d) :
    actualSawinC1 K m n d = 0 := by
  rw [actualSawinC1_eq_positive m n d hm hd, ← SawinC1.correctedC1Count_eq_positive m d (n - d) hm]
  exact SawinC1.correctedC1Count_zero m d (n - d) hm hmd

end
end OddTwin.Certs.SchurWeyl
