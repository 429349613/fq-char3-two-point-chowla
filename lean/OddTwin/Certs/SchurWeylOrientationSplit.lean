module

public import OddTwin.Certs.SchurWeylOrientationConcat
public import OddTwin.Certs.SchurWeylOrientationRestriction
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.Sum.Order

/-!
# The actual Young restriction as independent orientation blocks

The right-block degree is the cardinality of the right part of an
oriented subset. Each tensor basis is identified with precisely that
subset basis, multiplied by its orientation unit. The resulting
equivalence intertwines the block actions, rather than merely comparing
dimensions.
-/

@[expose] public section

open Equiv Function Representation
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

/-- The finite support indices of the block decomposition. -/
abbrev SplitOrientationIndex (P Q : Type*) (k : ℕ) :=
  Σ j : Fin (k + 1), ExteriorIndex P (k - j.val) × ExteriorIndex Q j.val

theorem splitDegree_add (k : ℕ) (j : Fin (k + 1)) : k - j.val + j.val = k :=
  Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)

/-- The disjoint union of the two supports, with their required cardinalities. -/
def splitOrientationSupport {P Q : Type*} {k : ℕ} (x : SplitOrientationIndex P Q k) :
    ExteriorIndex (P ⊕ Q) k :=
  ⟨x.2.1.val.disjSum x.2.2.val, by
    rw [Finset.card_disjSum, x.2.1.property, x.2.2.property, splitDegree_add]⟩

/-- Every support splits uniquely into its left and right parts. -/
def splitOrientationSupportEquiv (P Q : Type*) (k : ℕ) :
    SplitOrientationIndex P Q k ≃ ExteriorIndex (P ⊕ Q) k := by
  classical
  refine Equiv.ofBijective splitOrientationSupport ⟨?_, ?_⟩
  · rintro ⟨j, S, T⟩ ⟨j', S', T'⟩ h
    have h₀ : S.val.disjSum T.val = S'.val.disjSum T'.val := congrArg Subtype.val h
    have hS : S.val = S'.val := by
      simpa only [Finset.toLeft_disjSum] using congrArg Finset.toLeft h₀
    have hT : T.val = T'.val := by
      simpa only [Finset.toRight_disjSum] using congrArg Finset.toRight h₀
    have hj : j = j' := Fin.ext (T.property.symm.trans
      ((congrArg Finset.card hT).trans T'.property))
    subst j'
    rw [show S = S' from Subtype.ext hS, show T = T' from Subtype.ext hT]
  · intro U
    have h₀ := Finset.card_toLeft_add_card_toRight (u := U.val)
    have h := h₀.trans U.property
    let j : Fin (k + 1) := ⟨U.val.toRight.card, by omega⟩
    let S : ExteriorIndex P (k - j.val) := ⟨U.val.toLeft, by dsimp [j]; omega⟩
    let T : ExteriorIndex Q j.val := ⟨U.val.toRight, rfl⟩
    exact ⟨⟨j, S, T⟩, Subtype.ext Finset.toLeft_disjSum_toRight⟩

/-- Concatenation has precisely the disjoint union of the input supports. -/
theorem concatBlockWord_range {P Q : Type*} [LinearOrder P] [LinearOrder Q] {p q : ℕ}
    (S : ExteriorIndex P p) (T : ExteriorIndex Q q) :
    Set.range (concatBlockWord (exteriorWord S) (exteriorWord T)) =
      (S.val.disjSum T.val : Set (P ⊕ Q)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rw [concatBlockWord_apply]
    cases finSumFinEquiv.symm i with
    | inl l =>
      exact Finset.inl_mem_disjSum.mpr ((exteriorWord_range S).le ⟨l, rfl⟩)
    | inr r =>
      exact Finset.inr_mem_disjSum.mpr ((exteriorWord_range T).le ⟨r, rfl⟩)
  · intro hx
    obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := Finset.mem_disjSum.mp hx
    · obtain ⟨l, hl⟩ := (exteriorWord_range S).ge ha
      exact ⟨finSumFinEquiv (Sum.inl l), by simpa [concatBlockWord_apply] using congrArg (Sum.inl : P → P ⊕ Q) hl⟩
    · obtain ⟨r, hr⟩ := (exteriorWord_range T).ge hb
      exact ⟨finSumFinEquiv (Sum.inr r), by simpa [concatBlockWord_apply] using congrArg (Sum.inr : Q → P ⊕ Q) hr⟩

/-- Slot degree transport along an equality of natural numbers. -/
def orientationDegreeCast {K A : Type*} [Field K] {k l : ℕ} (h : k = l) :
    twistedWords (A := A) (signCharacter K (Fin k)) ≃ₗ[K]
      twistedWords (A := A) (signCharacter K (Fin l)) :=
  h ▸ LinearEquiv.refl K _

theorem orientationDegreeCast_word {K A : Type*} [Field K] [CharZero K] [DecidableEq A]
    {k l : ℕ} (h : k = l) (w : Fin k → A) :
    orientationDegreeCast h (orientationVector (K := K) w) =
      orientationVector (w ∘ (finCongr h).symm) := by
  subst l
  rfl

theorem orientationDegreeCast_natural {K A : Type*} [Field K] {k l : ℕ} (h : k = l)
    (g : Perm A) (v : twistedWords (A := A) (signCharacter K (Fin k))) :
    orientationDegreeCast h (letterPermutation K A k g v) =
      letterPermutation K A l g (orientationDegreeCast h v) := by
  subst l
  rfl

variable (K P Q : Type*) [Field K]

/-- The tensor in one prescribed right degree. -/
abbrev SplitOrientationFactor {k : ℕ} (j : Fin (k + 1)) :=
  twistedWords (A := P) (signCharacter K (Fin (k - j.val))) ⊗[K]
    twistedWords (A := Q) (signCharacter K (Fin j.val))

/-- Finite product of the independent tensor blocks. -/
abbrev SplitOrientationSpace (k : ℕ) :=
  ∀ j : Fin (k + 1), SplitOrientationFactor K P Q j

/-- The actual pointwise action on tensor blocks. -/
def splitOrientationProductRep (k : ℕ) :
    Representation K (Perm P × Perm Q) (SplitOrientationSpace K P Q k) where
  toFun g := LinearMap.pi fun j =>
    (splitOrientationRep K P Q (k - j.val) j.val g).comp (LinearMap.proj j)
  map_one' := by
    apply LinearMap.ext
    intro v
    funext j
    change splitOrientationRep K P Q (k - j.val) j.val 1 (v j) = v j
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext j
    change splitOrientationRep K P Q (k - j.val) j.val (g * h) (v j) =
      splitOrientationRep K P Q (k - j.val) j.val g
        (splitOrientationRep K P Q (k - j.val) j.val h (v j))
    rw [map_mul]
    rfl

theorem splitOrientationProductRep_apply {k : ℕ} (g : Perm P × Perm Q)
    (v : SplitOrientationSpace K P Q k) (j : Fin (k + 1)) :
    splitOrientationProductRep K P Q k g v j =
      splitOrientationRep K P Q (k - j.val) j.val g (v j) := by rfl

variable [CharZero K] [Fintype P] [Fintype Q] [LinearOrder P] [LinearOrder Q]

local instance : LinearOrder (P ⊕ Q) := show LinearOrder (P ⊕ₗ Q) from inferInstance

/-- The actual intertwiner from one degree to the full orientation space. -/
def concatOrientationAt {k : ℕ} (j : Fin (k + 1)) :
    (splitOrientationRep K P Q (k - j.val) j.val).IntertwiningMap
      ((letterPermutation K (P ⊕ Q) k).comp (twoBlockHom P Q)) :=
  ⟨(orientationDegreeCast (splitDegree_add k j)).toLinearMap.comp
    (concatOrientation (k - j.val) j.val), fun st => by
      apply LinearMap.ext
      intro v
      change orientationDegreeCast (splitDegree_add k j)
        (concatOrientation (k - j.val) j.val (splitOrientationRep K P Q (k - j.val) j.val st v)) =
        letterPermutation K (P ⊕ Q) k (twoBlockHom P Q st)
          (orientationDegreeCast (splitDegree_add k j) (concatOrientation (k - j.val) j.val v))
      have hv := (concatOrientationIntertwining (K := K) (P := P) (Q := Q)
        (k - j.val) j.val).isIntertwining _ _ st v
      rw [concatOrientationIntertwining_apply, concatOrientationIntertwining_apply] at hv
      rw [hv]
      exact orientationDegreeCast_natural (splitDegree_add k j) (twoBlockHom P Q st)
        (concatOrientation (k - j.val) j.val v)⟩

/-- The concatenated word with total degree expressed as the original total degree. -/
def splitOrientationWord {k : ℕ} (x : SplitOrientationIndex P Q k) :
    Fin k → P ⊕ Q :=
  concatBlockWord (exteriorWord x.2.1) (exteriorWord x.2.2) ∘
    (finCongr (splitDegree_add k x.1)).symm

omit [Fintype P] [Fintype Q] in
theorem splitOrientationWord_injective {k : ℕ} (x : SplitOrientationIndex P Q k) :
    Injective (splitOrientationWord P Q x) :=
  (concatBlockWord_injective (exteriorWord_injective _) (exteriorWord_injective _)).comp
    (finCongr _).symm.injective

omit [Fintype P] [Fintype Q] in
theorem splitOrientationWord_support {k : ℕ} (x : SplitOrientationIndex P Q k) :
    orientationSupport (splitOrientationWord P Q x) (splitOrientationWord_injective P Q x) =
      splitOrientationSupportEquiv P Q k x := by
  apply Subtype.ext
  apply Finset.coe_injective
  change (↑(orientationSupport (splitOrientationWord P Q x) (splitOrientationWord_injective P Q x)).val :
    Set (P ⊕ Q)) = (x.2.1.val.disjSum x.2.2.val : Set (P ⊕ Q))
  rw [orientationSupport_range, splitOrientationWord, Set.range_comp,
    (finCongr _).symm.surjective.range_eq, Set.image_univ, concatBlockWord_range]

/-- The full orientation basis, reindexed and rescaled by actual concatenation units. -/
def splitOrientationBasis (k : ℕ) :
    Module.Basis (SplitOrientationIndex P Q k) K
      (twistedWords (A := P ⊕ Q) (signCharacter K (Fin k))) :=
  ((orientationBasis K (P ⊕ Q) k).reindex (splitOrientationSupportEquiv P Q k).symm).unitsSMul
    (fun x => orientationUnit (K := K) (splitOrientationWord P Q x)
      (splitOrientationWord_injective P Q x))

theorem splitOrientationBasis_apply {k : ℕ} (x : SplitOrientationIndex P Q k) :
    splitOrientationBasis K P Q k x = orientationVector (splitOrientationWord P Q x) := by
  rw [orientationVector_eq_basis _ (splitOrientationWord_injective P Q x),
    splitOrientationWord_support, splitOrientationBasis, Module.Basis.unitsSMul_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm]
  rfl

theorem concatOrientationAt_apply_basis {k : ℕ} (x : SplitOrientationIndex P Q k) :
    concatOrientationAt K P Q x.1
      (orientationBasis K P (k - x.1.val) x.2.1 ⊗ₜ[K] orientationBasis K Q x.1.val x.2.2) =
        splitOrientationBasis K P Q k x := by
  change orientationDegreeCast (splitDegree_add k x.1) (concatOrientation (k - x.1.val) x.1.val
    (orientationBasis K P (k - x.1.val) x.2.1 ⊗ₜ[K] orientationBasis K Q x.1.val x.2.2)) = _
  rw [concatOrientation_apply_basis, orientationDegreeCast_word, splitOrientationBasis_apply]
  rfl

/-- The standard product basis formed from the tensor bases of the degrees. -/
def splitOrientationProductBasis (k : ℕ) :
    Module.Basis (SplitOrientationIndex P Q k) K (SplitOrientationSpace K P Q k) :=
  Pi.basis fun j => (orientationBasis K P (k - j.val)).tensorProduct (orientationBasis K Q j.val)

/-- The explicit equivalence from the finite product of two-block tensors to the full orientation. -/
def splitOrientationLinearEquiv (k : ℕ) : SplitOrientationSpace K P Q k ≃ₗ[K]
    twistedWords (A := P ⊕ Q) (signCharacter K (Fin k)) :=
  (splitOrientationProductBasis K P Q k).equiv (splitOrientationBasis K P Q k) (Equiv.refl _)

theorem splitOrientationLinearEquiv_single {k : ℕ} (j : Fin (k + 1))
    (v : SplitOrientationFactor K P Q j) :
    splitOrientationLinearEquiv K P Q k (Pi.single j v) = concatOrientationAt K P Q j v := by
  let b := (orientationBasis K P (k - j.val)).tensorProduct (orientationBasis K Q j.val)
  suffices h : (splitOrientationLinearEquiv K P Q k).toLinearMap.comp
      (LinearMap.single K (SplitOrientationFactor K P Q) j) =
      (concatOrientationAt K P Q j).toLinearMap from LinearMap.congr_fun h v
  apply b.ext
  intro x
  change splitOrientationLinearEquiv K P Q k (Pi.single j (b x)) =
    concatOrientationAt K P Q j (b x)
  have hb : (splitOrientationProductBasis K P Q k) ⟨j, x⟩ = Pi.single j (b x) := by
    rw [splitOrientationProductBasis, Pi.basis_apply]
  rw [← hb, splitOrientationLinearEquiv, Module.Basis.equiv_apply, Equiv.refl_apply]
  exact (concatOrientationAt_apply_basis (K := K) (P := P) (Q := Q) ⟨j, x⟩).symm.trans
    (congrArg (concatOrientationAt K P Q j) (Module.Basis.tensorProduct_apply' _ _ _).symm)

/-- On the full product, the concatenation equivalence intertwines every block permutation. -/
def splitOrientationEquiv (k : ℕ) :
    (splitOrientationProductRep K P Q k).Equiv
      ((letterPermutation K (P ⊕ Q) k).comp (twoBlockHom P Q)) :=
  .mk (splitOrientationLinearEquiv K P Q k) fun g => by
    apply LinearMap.ext
    intro v
    change splitOrientationLinearEquiv K P Q k (splitOrientationProductRep K P Q k g v) =
      letterPermutation K (P ⊕ Q) k (twoBlockHom P Q g) (splitOrientationLinearEquiv K P Q k v)
    rw [← LinearMap.sum_single_apply (SplitOrientationFactor K P Q) v]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h : splitOrientationProductRep K P Q k g (Pi.single j (v j)) =
        Pi.single j (splitOrientationRep K P Q (k - j.val) j.val g (v j)) := by
      funext i
      rw [splitOrientationProductRep_apply]
      by_cases hi : i = j
      · subst i
        simp only [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
    rw [h, splitOrientationLinearEquiv_single, splitOrientationLinearEquiv_single]
    exact (concatOrientationAt K P Q j).isIntertwining _ _ g (v j)

set_option backward.isDefEq.respectTransparency false in
/-- The actual induced representation restricted to the Young subgroup decomposes as the
product of tensors of its two genuine orientation spaces. -/
def inducedOrientationYoungSplitIso (K : Type) [Field K] [CharZero K] {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :
    Rep.res (relabelYoungMap e) (wordInducedCharacter K d k) ≅
      Rep.of (X := SplitOrientationSpace K (Fin p) (Fin r) k) (splitOrientationProductRep K (Fin p) (Fin r) k) :=
  (inducedOrientationYoungRestrictIso K e).trans (Rep.mkIso
    (splitOrientationEquiv K (Fin p) (Fin r) k).symm)

end
end OddTwin.Certs.SchurWeyl
