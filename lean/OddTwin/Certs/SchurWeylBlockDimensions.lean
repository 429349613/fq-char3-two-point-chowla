module

public import OddTwin.Certs.SchurWeylTensorTransport
public import OddTwin.Certs.SchurWeylRemovedWedge
public import OddTwin.Certs.SawinC1Correction
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Dimensions of the candidate C1 orbit factors

The active block dimension is computed in the actual induced tensor
invariants already used for C2, now on an alphabet with m letters.
The removed block dimension is computed separately. This does not
assert the restriction decomposition of the original S_n representation.
-/

public section

open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

/-- Weak compositions of k into m positive-alphabet positions. -/
theorem weakContent_card_fin (m k : ℕ) (hm : 1 ≤ m) :
    Fintype.card (WeakContent (Fin m) k) = (m - 1 + k).choose (m - 1) := by
  calc
    _ = Fintype.card (Sym (Fin m) k) :=
      Fintype.card_congr (Sym.equivNatSumOfFintype (Fin m) k).symm
    _ = _ := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin,
        show m + k - 1 = m - 1 + k by omega]
      exact Nat.choose_symm_of_eq_add (by omega)

variable {K : Type} [Field K] [CharZero K]

/-- The actual active-slot tensor invariants have the exterior times
symmetric binomial dimension. -/
theorem actualInducedTensor_finrank (m d k : ℕ) (hm : 1 ≤ m) :
    Module.finrank K (ActualInducedTensorInvariants K (Fin m) d k) =
      m.choose d * (m - 1 + k).choose (m - 1) := by
  rw [(actualInducedTensorCoordinates (K := K) (A := Fin m) d k).finrank_eq,
    (invariantWordCoordinates (K := K) (A := Fin m) d k).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, weakContent_card_fin m k hm]
  simp [ExteriorIndex]

/-- For one candidate C1 orbit factor, the active block contributes
its binomial dimension exactly when the removed signed degree is at most
one. The requirement b≤r ensures a word for the removed alphabet. -/
theorem removedOrbitFactor_finrank (m d k r b : ℕ) (hm : 1 ≤ m) (hbr : b ≤ r) :
    Module.finrank K
      (ActualInducedTensorInvariants K (Fin m) d k ⊗[K]
        (letterPermutation K (Fin r) b).invariants) =
      if b ≤ 1 then m.choose d * (m - 1 + k).choose (m - 1) else 0 := by
  by_cases hb : b ≤ 1
  · let T := ActualInducedTensorInvariants K (Fin m) d k
    let e := (TensorProduct.congr (LinearEquiv.refl K T)
      (letterInvariantSmallEquiv (K := K) hb (Fin.castLE hbr))).trans (TensorProduct.rid K T)
    rw [ite_eq_left hb, e.finrank_eq]
    exact actualInducedTensor_finrank m d k hm
  · rw [ite_eq_right hb]
    have hbot := letterInvariant_eq_bot (K := K) (A := Fin r) b (by omega)
    have hz (v : (letterPermutation K (Fin r) b).invariants) : v = 0 := by
      apply Subtype.ext
      have hv : v.val ∈ (⊥ : Submodule K (twistedWords (A := Fin r) (signCharacter K (Fin b)))) :=
        hbot ▸ v.property
      simpa using hv
    have ht (v : ActualInducedTensorInvariants K (Fin m) d k ⊗[K]
        (letterPermutation K (Fin r) b).invariants) : v = 0 := by
      induction v using TensorProduct.inductionOn with
      | tmul x y => rw [hz y, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, zero_add]
    have : Subsingleton (ActualInducedTensorInvariants K (Fin m) d k ⊗[K]
        (letterPermutation K (Fin r) b).invariants) :=
      ⟨fun x y => (ht x).trans (ht y).symm⟩
    exact Module.finrank_zero_of_subsingleton

open Finset

/-- Summing the proved candidate orbit factor ranks gives the finite
dimension model used in the C1 correction. Identifying this sum with
the rank of the actual restricted space still requires the equivariant
Mackey or wedge decomposition. -/
theorem removedOrbitFactor_sum_eq_model (m d k r : ℕ) (hm : 1 ≤ m) :
    (∑ a ∈ range (d + 1), if a ≤ r ∧ r - a ≤ k then
      (Module.finrank K
        (ActualInducedTensorInvariants K (Fin m) (d - a) (k - (r - a)) ⊗[K]
          (letterPermutation K (Fin r) (r - a)).invariants) : ℤ) else 0) =
      SawinC1.removedDimensionModel m d k r := by
  rw [SawinC1.removedDimensionModel_piecewise]
  apply sum_congr rfl
  intro a _
  by_cases hh : a ≤ r ∧ r - a ≤ k
  · rw [ite_eq_left hh, removedOrbitFactor_finrank _ _ _ _ _ hm (Nat.sub_le r a)]
    by_cases hb : r - a ≤ 1 <;>
      simp [hh.1, hh.2, hb, SawinC1.symmetricBlockSize_eq]
  · have hn : ¬ (a ≤ r ∧ r - a ≤ k ∧ r - a ≤ 1) :=
      fun h => hh ⟨h.1, h.2.1⟩
    rw [ite_eq_right hh, ite_eq_right hn]

end OddTwin.Certs.SchurWeyl
