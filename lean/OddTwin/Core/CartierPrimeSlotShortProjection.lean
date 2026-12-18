module

public import OddTwin.Core.CartierSmoothPrimeSlots
import Mathlib.Tactic

/-!
# Exact residue and leading-digit projection for literal smooth prime slots

A monic residual factor with enough free coefficients supplies both
ordinary short anchors for every actual choice of large prime slots.
The result includes nonunit short residues. No logarithmic derivative,
unit-at-denominator, or Cartier conditioning is taken in this count.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierSmoothPrimeSlots
open OddTwin.CartierFactoredAnchors (ProductAnchoredFactors card_product_anchored_factors)

noncomputable section

namespace OddTwin.CartierPrimeSlotShortProjection

variable {F : Type*} [Field F] [Fintype F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual smooth family, then the residue and top-digit tests on
the product with a fixed monic first factor. -/
def shortAnchoredFamily {l h : ℕ}
    (E : F[X]) (D : ι → Finset ℕ) (R : Finset ℕ)
    (X : M F l) (K₀ : M F (l+h)) (I : F[X]) (top : ℕ) : Finset F[X] :=
  (factoredFamily E D R h).filter fun Y => I ∣ X.val*Y-K₀.val ∧
    X.val*Y-K₀.val ∈ V F (l+h-top)

/-- Product of a literal eligible prime tuple. -/
def slotProduct {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ} (E : F[X])
    (a : DegreeAllocation D R h) (u : SlotPrimeChoice E a) : F[X] :=
  ∏ i : ι, (u i).val

omit [DecidableEq ι] in
private theorem slotProduct_spec {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    {a : DegreeAllocation D R h} (u : SlotPrimeChoice E a) {I : F[X]} (hIE : I ∣ E) :
    (slotProduct E a u).Monic ∧ (slotProduct E a u).natDegree = ∑ i, (a.val i).val ∧
      IsCoprime I (slotProduct E a u) := by
  have hs (i : ι) := mem_usablePrimes_iff.mp (u i).property
  unfold slotProduct
  refine ⟨monic_prod_of_monic _ _ (fun i _ => (hs i).1),
    (natDegree_prod_of_monic _ _ (fun i _ => (hs i).1)).trans
      (Finset.sum_congr rfl fun i _ => (hs i).2.2.1), IsCoprime.prod_right fun i _ => ?_⟩
  exact ((hs i).2.1.coprime_iff_not_dvd.mpr
    (fun h => (hs i).2.2.2 (h.trans hIE))).symm

omit [DecidableEq ι] in
/-- After fixing the actual primes, arbitrary prescribed product
residue and top digits cost exactly deg I + top residual coefficients. -/
theorem card_anchored_slot_residual {E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {l h top : ℕ}
    (X : M F l) (K₀ : M F (l+h)) (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (a : DegreeAllocation D R h) (u : SlotPrimeChoice E a)
    (hfit : I.natDegree+top ≤ residualDegree a) :
    Nat.card {Z : M F (residualDegree a) //
      I ∣ X.val*(slotProduct E a u*Z.val)-K₀.val ∧
      X.val*(slotProduct E a u*Z.val)-K₀.val ∈ V F (l+h-top)} =
      (Fintype.card F)^(residualDegree a-(I.natDegree+top)) := by
  let s := ∑ i, (a.val i).val
  let r := residualDegree a
  let m := r-top
  have hs := slotProduct_spec u hIE
  have hsr : s+r=h := Nat.add_sub_of_le a.property.1
  have ht : l+s+m=l+h-top := by dsimp only [m]; omega
  let A : M F (l+s) := ⟨X.val*slotProduct E a u,X.property.1.mul hs.1,by
    rw [X.property.1.natDegree_mul hs.1, X.property.2, hs.2.1]⟩
  let K : M F (l+s+r) := ⟨K₀.val,K₀.property.1,by rw [K₀.property.2]; omega⟩
  have hh (Z : M F r) :
      (I ∣ X.val*(slotProduct E a u*Z.val)-K₀.val ∧
        X.val*(slotProduct E a u*Z.val)-K₀.val ∈ V F (l+h-top)) ↔
      (I ∣ A.val*Z.val-K.val ∧ A.val*Z.val-K.val ∈ V F (l+s+m)) := by
    change _ ↔ (I ∣ (X.val*slotProduct E a u)*Z.val-K₀.val ∧
      (X.val*slotProduct E a u)*Z.val-K₀.val ∈ V F (l+s+m))
    rw [ht, mul_assoc]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hh),
    card_product_anchored_factors A K hI (hIX.mul_right hs.2.2) (by dsimp [m,r] at *; omega)
      (Nat.sub_le _ _)]
  congr 1
  dsimp only [m,r]
  omega

/-- Exact sum over the literal eligible prime slots, even when the
residual degree varies across allocations. -/
theorem card_shortAnchoredFamily {E I : F[X]} {l h top : ℕ}
    (D : ι → Finset ℕ) (R : Finset ℕ) (X : M F l) (K₀ : M F (l+h))
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ a ∈ D i, r < a)
    (hfit : ∀ a : DegreeAllocation D R h, I.natDegree+top ≤ residualDegree a) :
    (shortAnchoredFamily E D R X K₀ I top).card =
      ∑ a : DegreeAllocation D R h, (∏ i, (usablePrimes E (a.val i).val).card) *
        (Fintype.card F)^(residualDegree a-(I.natDegree+top)) := by
  let P (Y : F[X]) : Prop := I ∣ X.val*Y-K₀.val ∧ X.val*Y-K₀.val ∈ V F (l+h-top)
  let T := FactoredTemplate E D R h
  let e : {t : T // P (factoredValue t)} ≃
      (Σ a : DegreeAllocation D R h, Σ u : SlotPrimeChoice E a,
        {Z : M F (residualDegree a) // P (slotProduct E a u*Z.val)}) := {
    toFun := fun t => ⟨t.val.1,t.val.2.1,⟨t.val.2.2,t.property⟩⟩
    invFun := fun t => ⟨⟨t.1,t.2.1,t.2.2.val⟩,t.2.2.property⟩
    left_inv := fun t => by cases t; rfl
    right_inv := fun t => by cases t; rfl }

  have hset :
      ((Finset.univ : Finset T).filter fun t => P (factoredValue t)).image factoredValue =
        shortAnchoredFamily E D R X K₀ I top := by
    ext Y
    simp only [shortAnchoredFamily, factoredFamily, Finset.mem_filter,
      Finset.mem_image, Finset.mem_univ, true_and, P]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t,rfl⟩,ht⟩
    · rintro ⟨⟨t,rfl⟩,ht⟩
      exact ⟨t,ht,rfl⟩
  rw [← hset, Finset.card_image_of_injective _ (factoredValue_injective hD hR),
    ← Fintype.card_subtype (fun t : T => P (factoredValue t)), Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.card_sigma]
  have hfibre (u : SlotPrimeChoice E a) :
      Fintype.card {Z : M F (residualDegree a) // P (slotProduct E a u*Z.val)} =
      (Fintype.card F)^(residualDegree a-(I.natDegree+top)) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_anchored_slot_residual X K₀ hI hIE hIX a u (hfit a)
  simp only [hfibre,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]

/-- Ordinary short-data projection of the disjoint-slot family is
exactly uniform. The identity is for its true indicator weight. -/
theorem card_shortAnchoredFamily_mul_pow_eq {E I : F[X]} {l h top : ℕ}
    (D : ι → Finset ℕ) (R : Finset ℕ) (X : M F l) (K₀ : M F (l+h))
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ a ∈ D i, r < a)
    (hfit : ∀ a : DegreeAllocation D R h, I.natDegree+top ≤ residualDegree a) :
    (shortAnchoredFamily E D R X K₀ I top).card*(Fintype.card F)^(I.natDegree+top) =
      (factoredFamily E D R h).card := by
  rw [card_shortAnchoredFamily D R X K₀ hI hIE hIX hD hR hfit,
    card_factoredFamily E D R h hD hR, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hfit a)]

/-- Every short residue/digit prescription is met by a genuinely
smooth candidate whenever at least one allocation and prime tuple
exists. This does not assert that any candidate passes Cartier. -/
theorem shortAnchoredFamily_nonempty_of_nonempty {E I : F[X]} {l h top : ℕ}
    (D : ι → Finset ℕ) (R : Finset ℕ) (X : M F l) (K₀ : M F (l+h))
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ a ∈ D i, r < a)
    (hfit : ∀ a : DegreeAllocation D R h, I.natDegree+top ≤ residualDegree a)
    (hne : (factoredFamily E D R h).Nonempty) :
    (shortAnchoredFamily E D R X K₀ I top).Nonempty := by
  have he := card_shortAnchoredFamily_mul_pow_eq D R X K₀ hI hIE hIX hD hR hfit
  rw [← Finset.card_pos] at hne ⊢
  rw [← he] at hne
  by_contra! hz
  have hh : (shortAnchoredFamily E D R X K₀ I top).card = 0 := by omega
  simp [hh] at hne

end OddTwin.CartierPrimeSlotShortProjection
