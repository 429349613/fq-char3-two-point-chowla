module

public import OddTwin.Certs.SchurWeylOrientedSubsets
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Equivariant concatenation of oriented subset blocks

Concatenation sends the tensor of two oriented subset vectors to the
orientation obtained by placing the left block first. It intertwines
the two independent alphabet actions.
-/

@[expose] public section

open Equiv Function Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

/-- Concatenate independently oriented words, keeping the alphabet
blocks disjoint. -/
def concatBlockWord {P Q : Type*} {p q : ℕ} (u : Fin p → P) (v : Fin q → Q) :
    Fin (p + q) → P ⊕ Q :=
  Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ v) ∘ finSumFinEquiv.symm

theorem concatBlockWord_apply {P Q : Type*} {p q : ℕ}
    (u : Fin p → P) (v : Fin q → Q) (i : Fin (p + q)) :
    concatBlockWord u v i =
      Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ v) (finSumFinEquiv.symm i) := rfl

theorem concatBlockWord_injective {P Q : Type*} {p q : ℕ} {u : Fin p → P} {v : Fin q → Q}
    (hu : Injective u) (hv : Injective v) :
    Injective (concatBlockWord u v) := by
  have h : Injective (Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ v)) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hu (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (hv (Sum.inr.inj h))
  exact h.comp finSumFinEquiv.symm.injective

/-- The slot permutation of the concatenation induced by separate
permutations of the two input words. -/
def concatSlotPerm {p q : ℕ} (s : Perm (Fin p)) (t : Perm (Fin q)) : Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (twoBlockHom (Fin p) (Fin q) (s, t))

theorem concatBlockWord_slot_permute {P Q : Type*} {p q : ℕ} (s : Perm (Fin p))
    (t : Perm (Fin q)) (u : Fin p → P) (v : Fin q → Q) :
    concatBlockWord (permuteWord s u) (permuteWord t v) =
      permuteWord (concatSlotPerm s t) (concatBlockWord u v) := by
  funext i
  have h : finSumFinEquiv.symm ((concatSlotPerm s t).symm i) =
      (twoBlockHom (Fin p) (Fin q) (s, t)).symm (finSumFinEquiv.symm i) := by
    simp [concatSlotPerm, Equiv.permCongr_def]
  rw [permuteWord_apply]
  change Sum.elim (Sum.inl ∘ permuteWord s u) (Sum.inr ∘ permuteWord t v)
      (finSumFinEquiv.symm i) =
    Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ v) (finSumFinEquiv.symm ((concatSlotPerm s t).symm i))
  rw [h]
  have hp := congrFun (permuteWord_twoBlock s t (Sum.inl ∘ u) (Sum.inr ∘ v))
    (finSumFinEquiv.symm i)
  rw [permuteWord_apply] at hp
  refine Eq.trans ?_ hp.symm
  cases hz : finSumFinEquiv.symm i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, permuteWord_apply]

/-- Changing letters in the two alphabet blocks commutes with
concatenation. -/
theorem concatBlockWord_alphabet {P Q : Type*} {p q : ℕ} (s : Perm P) (t : Perm Q)
    (u : Fin p → P) (v : Fin q → Q) :
    (twoBlockHom P Q (s, t)) ∘ concatBlockWord u v =
      concatBlockWord (s ∘ u) (t ∘ v) := by
  funext i
  rw [Function.comp_apply, twoBlockHom_eq_sumCongrHom, Perm.sumCongrHom_apply]
  unfold concatBlockWord
  simp only [Function.comp_apply]
  cases h : finSumFinEquiv.symm i <;> rfl

variable {K P Q : Type*} [Field K] [CharZero K] [Fintype P] [Fintype Q] [LinearOrder P] [LinearOrder Q]

/-- The increasing orientation has its standard coordinate basis vector. -/
theorem orientationVector_exteriorWord {P : Type*} [Fintype P] [LinearOrder P] {k : ℕ}
    (s : ExteriorIndex P k) :
    orientationVector (K := K) (exteriorWord s) = orientationBasis K P k s := by
  rw [orientationBasis_apply]
  apply (alternatingCoordinates k).injective
  rw [← alternatingCoordinates_symm_single, LinearEquiv.apply_symm_apply]
  funext t
  rw [alternatingCoordinates_apply, Pi.single_apply]
  by_cases h : t = s
  · subst t
    have h₁ : permuteWord (1 : Perm (Fin k)).symm (exteriorWord s) = exteriorWord s := by
      rw [show (1 : Perm (Fin k)).symm = 1 by rfl, permuteWord_one]
    rw [orientationVector_apply_of_perm _ _ (exteriorWord_injective s) _ h₁, map_one,
      Units.val_one, ite_eq_left rfl]
  · have hn : Set.range (exteriorWord t) ≠ Set.range (exteriorWord s) := by
      intro hr
      rw [exteriorWord_range, exteriorWord_range] at hr
      exact h (Subtype.ext (Finset.coe_injective hr))
    rw [orientationVector_apply_of_range_ne _ _ hn, ite_eq_right h]

/-- Bilinear concatenation of the oriented basis vectors, extended as
a linear map on the tensor product. -/
def concatOrientation (p q : ℕ) :
    (twistedWords (A := P) (signCharacter K (Fin p)) ⊗[K]
      twistedWords (A := Q) (signCharacter K (Fin q))) →ₗ[K]
        twistedWords (A := P ⊕ Q) (signCharacter K (Fin (p + q))) :=
  ((orientationBasis K P p).tensorProduct (orientationBasis K Q q)).constr K
    (fun x => orientationVector (concatBlockWord (exteriorWord x.1) (exteriorWord x.2)))

theorem concatOrientation_apply_basis (p q : ℕ) (s : ExteriorIndex P p) (t : ExteriorIndex Q q) :
    concatOrientation p q (orientationBasis K P p s ⊗ₜ[K] orientationBasis K Q q t) =
      orientationVector (concatBlockWord (exteriorWord s) (exteriorWord t)) := by
  rw [← Module.Basis.tensorProduct_apply, concatOrientation, Module.Basis.constr_basis]

/-- Concatenating arbitrary injective orientations gives their actual
concatenated orientation, including the orientation signs. -/
theorem concatOrientation_apply_words {p q : ℕ} (u : Fin p → P) (v : Fin q → Q)
    (hu : Injective u) (hv : Injective v) :
    concatOrientation p q (orientationVector (K := K) u ⊗ₜ[K] orientationVector v) =
      orientationVector (concatBlockWord u v) := by
  let S := orientationSupport u hu
  let T := orientationSupport v hv
  obtain ⟨s, hs⟩ := permuteWord_for_inj_range (exteriorWord_injective S) hu
    ((exteriorWord_range S).trans (orientationSupport_range u hu))
  obtain ⟨t, ht⟩ := permuteWord_for_inj_range (exteriorWord_injective T) hv
    ((exteriorWord_range T).trans (orientationSupport_range v hv))
  have hS : orientationVector (K := K) u = (signCharacter K (Fin p) s : K) • orientationBasis K P p S := by
    rw [← hs, orientationVector_permuteWord, orientationVector_exteriorWord]
  have hT : orientationVector (K := K) v = (signCharacter K (Fin q) t : K) • orientationBasis K Q q T := by
    rw [← ht, orientationVector_permuteWord, orientationVector_exteriorWord]
  have hχ : signCharacter K (Fin (p + q)) (concatSlotPerm s t) =
      signCharacter K (Fin p) s * signCharacter K (Fin q) t := by
    rw [concatSlotPerm, signCharacter_permCongr, signCharacter_twoBlock]
  rw [hS, hT, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    map_smul, concatOrientation_apply_basis, ← hs, ← ht, concatBlockWord_slot_permute,
    orientationVector_permuteWord, hχ, Units.val_mul]

/-- The separate letter actions on the tensor of two orientation spaces. -/
def splitOrientationRep (K P Q : Type*) [Field K] (p q : ℕ) :
    Representation K (Perm P × Perm Q)
      (twistedWords (A := P) (signCharacter K (Fin p)) ⊗[K]
        twistedWords (A := Q) (signCharacter K (Fin q))) :=
  Representation.tprod
    ((letterPermutation K P p).comp (MonoidHom.fst (Perm P) (Perm Q)))
    ((letterPermutation K Q q).comp (MonoidHom.snd (Perm P) (Perm Q)))

/-- Concatenation intertwines the actual independent letter actions
with the restriction of the combined alphabet action. -/
def concatOrientationIntertwining (p q : ℕ) :
    (splitOrientationRep K P Q p q).IntertwiningMap
      ((letterPermutation K (P ⊕ Q) (p + q)).comp (twoBlockHom P Q)) :=
  ⟨concatOrientation p q, fun st => by
    apply ((orientationBasis K P p).tensorProduct (orientationBasis K Q q)).ext
    rintro ⟨S, T⟩
    simp only [Module.Basis.tensorProduct_apply', LinearMap.comp_apply, splitOrientationRep,
      tprod_apply, TensorProduct.map_tmul]
    change concatOrientation p q (letterPermutation K P p st.1 (orientationBasis K P p S)
      ⊗ₜ[K] letterPermutation K Q q st.2 (orientationBasis K Q q T)) =
      letterPermutation K (P ⊕ Q) (p + q) (twoBlockHom P Q st)
        (concatOrientation p q (orientationBasis K P p S ⊗ₜ[K] orientationBasis K Q q T))
    rw [← orientationVector_exteriorWord (K := K) S, ← orientationVector_exteriorWord (K := K) T,
      letterPermutation_orientationVector, letterPermutation_orientationVector,
      concatOrientation_apply_words _ _ (st.1.injective.comp (exteriorWord_injective S))
        (st.2.injective.comp (exteriorWord_injective T)),
      concatOrientation_apply_words _ _ (exteriorWord_injective S) (exteriorWord_injective T),
      letterPermutation_orientationVector, concatBlockWord_alphabet]⟩

theorem concatOrientationIntertwining_apply (p q : ℕ)
    (v : twistedWords (A := P) (signCharacter K (Fin p)) ⊗[K]
      twistedWords (A := Q) (signCharacter K (Fin q))) :
    concatOrientationIntertwining (K := K) (P := P) (Q := Q) p q v = concatOrientation p q v :=
  rfl

end
end OddTwin.Certs.SchurWeyl
