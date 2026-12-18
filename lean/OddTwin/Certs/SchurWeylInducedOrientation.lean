module

public import OddTwin.Certs.SchurWeylMonomialInduction
public import OddTwin.Certs.SchurWeylOrientedSubsets
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Induction is the signed oriented-subset representation

The two-block induced representation is identified with the actual
alphabet permutation action on alternating words. The construction
uses Frobenius reciprocity and verifies the coset-indexed monomial
basis conditions, not a dimension identity.
-/

public section

open CategoryTheory Equiv Function Representation

namespace OddTwin.Certs.SchurWeyl

noncomputable section

/-- Order the ambient slots so that the input blocks are consecutive. -/
private local instance blockSlotOrder (d k : ℕ) : LinearOrder (Fin d ⊕ Fin k) :=
  LinearOrder.lift' (finSumFinEquiv : Fin d ⊕ Fin k ≃ Fin (d + k)) finSumFinEquiv.injective

private def blockSlotDecidableEq (d k : ℕ) : DecidableEq (Fin d ⊕ Fin k) :=
  @LinearOrder.toDecidableEq _ (blockSlotOrder d k)

variable {K : Type} [Field K] [CharZero K]

/-- The actual alternating word representation with the permutation
action on the ambient alphabet. -/
abbrev wordOrientationObject (K : Type) [Field K] (d k : ℕ) :
    Rep K (Perm (Fin d ⊕ Fin k)) :=
  Rep.of (letterPermutation K (Fin d ⊕ Fin k) k)

/-- A left-coset representative gives its oriented image of the
reference signed k-block. Induction acts on the representative by
right inverse multiplication, so the indexing word uses its inverse. -/
def signedCosetWord (d k : ℕ) (g : Perm (Fin d ⊕ Fin k)) : Fin k → Fin d ⊕ Fin k :=
  g.symm ∘ Sum.inr

theorem signedCosetWord_injective (d k : ℕ) (g : Perm (Fin d ⊕ Fin k)) :
    Function.Injective (signedCosetWord d k g) :=
  g.symm.injective.comp Sum.inr_injective

/-- The support of the signed coset word. -/
def signedCosetSupport (d k : ℕ) (g : Perm (Fin d ⊕ Fin k)) :
    ExteriorIndex (Fin d ⊕ Fin k) k :=
  @orientationSupport (Fin d ⊕ Fin k) (blockSlotDecidableEq d k) k
    (signedCosetWord d k g) (signedCosetWord_injective d k g)

theorem signedCosetSupport_range (d k : ℕ) (g : Perm (Fin d ⊕ Fin k)) :
    ((signedCosetSupport d k g).val : Set (Fin d ⊕ Fin k)) = Set.range (signedCosetWord d k g) :=
  @orientationSupport_range (Fin d ⊕ Fin k) (blockSlotDecidableEq d k) k
    (signedCosetWord d k g) (signedCosetWord_injective d k g)

/-- Every k-subset is the support of a signed coset word. -/
theorem signedCosetSupport_surjective (d k : ℕ) : Surjective (signedCosetSupport d k) := by
  intro S
  let u : Fin k ≃ {z : Fin d ⊕ Fin k // z ∈ S.val} :=
    (S.val.orderIsoOfFin S.property).toEquiv
  let v : Fin d ≃ {z : Fin d ⊕ Fin k // z ∉ S.val} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_subtype_compl]
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, S.property, Nat.add_sub_cancel])
  let g : Perm (Fin d ⊕ Fin k) :=
    (v.sumCongr u).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S.val)))
  have hw : signedCosetWord d k g.symm = exteriorWord S := by
    funext i
    change g.symm.symm (Sum.inr i) = exteriorWord S i
    rw [Equiv.symm_symm, exteriorWord_apply]
    rfl
  refine ⟨g.symm, Subtype.ext (Finset.coe_injective ?_)⟩
  rw [signedCosetSupport_range, hw, exteriorWord_range]

/-- Two representatives with the same signed support differ by a
left multiplication in the two-block subgroup. -/
theorem signedCosetSupport_fiber (d k : ℕ) (g h : Perm (Fin d ⊕ Fin k))
    (hh : signedCosetSupport d k g = signedCosetSupport d k h) :
    ∃ s : Perm (Fin d) × Perm (Fin k), g = twoBlockHom (Fin d) (Fin k) s * h := by
  have hrange : Set.range (signedCosetWord d k g) = Set.range (signedCosetWord d k h) := by
    rw [← signedCosetSupport_range, ← signedCosetSupport_range, hh]
  have hright : Set.MapsTo (g * h.symm) (Set.range Sum.inr) (Set.range Sum.inr) := by
    rintro _ ⟨j, rfl⟩
    have hm : h.symm (Sum.inr j) ∈ Set.range (signedCosetWord d k h) := ⟨j, rfl⟩
    rw [← hrange] at hm
    obtain ⟨i, hi⟩ := hm
    change g.symm (Sum.inr i) = h.symm (Sum.inr j) at hi
    exact ⟨i, (g.apply_symm_apply _).symm.trans (congrArg g hi)⟩
  obtain ⟨s, hs⟩ := MonoidHom.mem_range.mp
    (Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      ((Perm.perm_mapsTo_inl_iff_mapsTo_inr (g * h.symm)).mpr hright))
  refine ⟨s, ?_⟩
  rw [twoBlockHom_eq_sumCongrHom, hs, mul_assoc,
    show h.symm * h = 1 from inv_mul_cancel h, mul_one]

/-- Orientation with the decidable equality induced by the fixed slot order. -/
def twoBlockOrientationVector (K : Type) [Field K] [CharZero K] (d k : ℕ)
    (e : Fin k → Fin d ⊕ Fin k) :
    twistedWords (A := Fin d ⊕ Fin k) (signCharacter K (Fin k)) :=
  @orientationVector K (Fin d ⊕ Fin k) _ (blockSlotDecidableEq d k) k e

/-- The reference oriented k-block is an eigenvector for the actual
inducing character of the two-block subgroup. -/
def twoBlockOrientationEigenvector (K : Type) [Field K] [CharZero K] (d k : ℕ) :
    characterEigenspace ((letterPermutation K (Fin d ⊕ Fin k) k).comp
      (twoBlockHom (Fin d) (Fin k))) (inducingCharacter K d k) :=
  ⟨twoBlockOrientationVector K d k Sum.inr, by
    rw [mem_characterEigenspace]
    rintro ⟨s, t⟩
    change letterPermutation K (Fin d ⊕ Fin k) k (twoBlockHom (Fin d) (Fin k) (s, t))
        (twoBlockOrientationVector K d k Sum.inr) =
      (inducingCharacter K d k (s, t) : K) • twoBlockOrientationVector K d k Sum.inr
    unfold twoBlockOrientationVector
    rw [@letterPermutation_orientationVector K (Fin d ⊕ Fin k) _ _ (blockSlotDecidableEq d k) k
        (twoBlockHom (Fin d) (Fin k) (s, t)) Sum.inr, inducingCharacter_apply]
    have hw : (twoBlockHom (Fin d) (Fin k) (s, t)) ∘ Sum.inr =
        permuteWord t.symm (Sum.inr : Fin k → Fin d ⊕ Fin k) := by
      funext i
      rw [Function.comp_apply, twoBlockHom_apply_inr, permuteWord_apply, Equiv.symm_symm]
    rw [hw, @orientationVector_permuteWord K (Fin d ⊕ Fin k) _ _ (blockSlotDecidableEq d k) k
        t.symm Sum.inr, signCharacter_symm]⟩

/-- Actual Frobenius reciprocity morphism from the induced character to
the signed orientation representation. -/
def inducedOrientationMorphism (K : Type) [Field K] [CharZero K] (d k : ℕ) :
    wordInducedCharacter K d k ⟶ wordOrientationObject K d k :=
  characterInductionMorphism (twoBlockHom (Fin d) (Fin k)) (inducingCharacter K d k) _
    (twoBlockOrientationEigenvector K d k)

/-- Every generator is carried to its actual oriented subset vector. -/
theorem inducedOrientationMorphism_apply (d k : ℕ) (g : Perm (Fin d ⊕ Fin k)) :
    inducedOrientationMorphism K d k
      (characterInductionGenerator (twoBlockHom (Fin d) (Fin k)) (inducingCharacter K d k) g) =
      twoBlockOrientationVector K d k (signedCosetWord d k g) := by
  rw [inducedOrientationMorphism, characterInductionMorphism_apply]
  change letterPermutation K (Fin d ⊕ Fin k) k g.symm (twoBlockOrientationVector K d k Sum.inr) =
    twoBlockOrientationVector K d k (signedCosetWord d k g)
  unfold twoBlockOrientationVector
  rw [@letterPermutation_orientationVector K (Fin d ⊕ Fin k) _ _ (blockSlotDecidableEq d k) k
    g.symm Sum.inr]
  rfl

/-- The actual two-block sign-induced representation is isomorphic
to the permutation action on oriented k-subsets. -/
def inducedOrientationIso (K : Type) [Field K] [CharZero K] (d k : ℕ) :
    wordInducedCharacter K d k ≅ wordOrientationObject K d k :=
  characterInductionMonomialIso (twoBlockHom (Fin d) (Fin k))
    (inducingCharacter K d k) (letterPermutation K (Fin d ⊕ Fin k) k)
    (orientationBasis K (Fin d ⊕ Fin k) k) (inducedOrientationMorphism K d k)
    (signedCosetSupport d k)
    (fun g => orientationUnit (K := K) (signedCosetWord d k g) (signedCosetWord_injective d k g))
    (signedCosetSupport_surjective d k) (signedCosetSupport_fiber d k)
    (fun g => (inducedOrientationMorphism_apply d k g).trans
      (@orientationVector_eq_basis K (Fin d ⊕ Fin k) _ _ _ (blockSlotOrder d k) k
        (signedCosetWord d k g) (signedCosetWord_injective d k g)))

/-- Restricting the induced character preserves the oriented-subset
model for any subgroup map. -/
def inducedOrientationRestrictIso (K : Type) [Field K] [CharZero K] (d k : ℕ)
    {Γ : Type} [Group Γ] (ψ : Γ →* Perm (Fin d ⊕ Fin k)) :
    Rep.res ψ (wordInducedCharacter K d k) ≅ Rep.res ψ (wordOrientationObject K d k) :=
  (Rep.resFunctor ψ).mapIso (inducedOrientationIso K d k)

end
end OddTwin.Certs.SchurWeyl
