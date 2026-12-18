module

public import OddTwin.Core.CartierActiveSlotLogCapacity
import OddTwin.Core.AnchoredDerivativeJets
import Mathlib.Tactic

/-!
# No logarithmic collisions for sufficiently short active products

Removing a genuinely common frozen multiplier shrinks the degree
used to compare the two log classes. When twice the active-prime
plus residual degree fits below the denominator degree, equality
of reduced log classes forces equality of the actual active tuples
and residuals if one varying product is separable. This gives an
exact collision count on the real unit/anchor-filtered population.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierSmoothPrimeSlots
open OddTwin.CartierPrimeSlotShortProjection (slotProduct)
open OddTwin.CartierFixedSlotLogObstruction
open OddTwin.CartierActiveSlotLogCapacity
open OddTwin.AnchoredDerivativeJets (exists_affine_source_target)

noncomputable section

namespace OddTwin.CartierActiveSlotNoLogCollision

variable {F : Type*} [Field F] [Fintype F]
variable {ι : Type*} [Fintype ι]

/-- Product of the actual varying primes only. -/
def activePart {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    {a : DegreeAllocation D R h} {S : Finset ι} (u : ActiveSlotChoice E a S) : F[X] :=
  ∏ i : ↥S, (u i).val

/-- The common frozen part, independent of the varying primes. -/
def frozenPart {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    {a : DegreeAllocation D R h} (S : Finset ι) (u₀ : SlotPrimeChoice E a) : F[X] :=
  ∏ i ∈ (Finset.univ : Finset ι) \ S, (u₀ i).val

/-- Removing the actual frozen primes is a literal factorization. -/
theorem slotProduct_eq_frozen_mul_active {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    {a : DegreeAllocation D R h} {S : Finset ι} (u₀ : SlotPrimeChoice E a)
    (u : ActiveSlotChoice E a S) : slotProduct E a (extendActiveSlots u₀ u) = frozenPart S u₀*activePart u := by
  let f (i : ι) := (extendActiveSlots u₀ u i).val
  have hf : (∏ i ∈ (Finset.univ : Finset ι) \ S, f i) = frozenPart S u₀ := by
    unfold frozenPart
    refine Finset.prod_congr rfl fun i hi => ?_
    have hn := (Finset.mem_sdiff.mp hi).2
    simp [f,extendActiveSlots,hn]
  have ha : (∏ i ∈ S, f i) = activePart u := by
    unfold activePart
    rw [← Finset.prod_coe_sort S f]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [f,extendActiveSlots,i.property]
  have hdis : Disjoint ((Finset.univ : Finset ι) \ S) S := Finset.sdiff_disjoint
  have hu : ((Finset.univ : Finset ι) \ S)∪S = Finset.univ := by
    ext i
    simp
  change (∏ i, f i) = _
  rw [← hu,Finset.prod_union hdis,hf,ha]

/-- Exact degree of the varying product. The frozen prime
degrees do not enter the collision gap. -/
theorem activePart_monic_natDegree {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    {a : DegreeAllocation D R h} {S : Finset ι} (u : ActiveSlotChoice E a S) :
    (activePart u).Monic ∧ (activePart u).natDegree = ∑ i ∈ S, (a.val i).val := by
  have hu (i : ↥S) := mem_usablePrimes_iff.mp (u i).property
  unfold activePart
  refine ⟨monic_prod_of_monic _ _ (fun i _ => (hu i).1),?_⟩
  rw [natDegree_prod_of_monic _ _ (fun i _ => (hu i).1)]
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset ↥S) = Finset.univ)
    (fun i _ => (hu i).2.2.1)
  rw [h, Finset.sum_coe_sort S (fun i => (a.val i).val)]

/-- In an actual disjoint slot family with a shorter squarefree
residual, separability of the varying polynomial is automatic
over a perfect coefficient field. -/
theorem activePart_mul_separable_of_squarefree_residual [PerfectField F]
    {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    {a : DegreeAllocation D R h} {S : Finset ι} (u₀ : SlotPrimeChoice E a)
    (u : ActiveSlotChoice E a S) (Z : M F (residualDegree a)) (hZ : Squarefree Z.val)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ d ∈ D i, r < d) :
    (activePart u*Z.val).Separable := by
  let T : FactoredTemplate E D R h := ⟨a,extendActiveSlots u₀ u,Z⟩
  have hcop : IsCoprime (primePart T) Z.val := by
    unfold primePart
    refine IsCoprime.prod_left fun i _ => ?_
    have hi := mem_usablePrimes_iff.mp (T.2.1 i).property
    apply hi.2.1.coprime_iff_not_dvd.mpr
    intro hdiv
    have hd := natDegree_le_of_dvd hdiv Z.property.1.ne_zero
    rw [hi.2.2.1, Z.property.2] at hd
    exact (not_lt_of_ge hd) (hR _ a.property.2 i _ (a.val i).property)
  have hs : (factoredValue T).Separable := PerfectField.separable_iff_squarefree.mpr
    (squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr hcop,
      (primePart_squarefree_coprime T hD).1,hZ⟩)
  apply hs.of_dvd
  refine ⟨frozenPart S u₀,?_⟩
  change slotProduct E a (extendActiveSlots u₀ u)*Z.val = (activePart u*Z.val)*frozenPart S u₀
  rw [slotProduct_eq_frozen_mul_active]
  ring

/-- Actual two-copy exclusion in the small-active-degree window.
The short residue/top anchors may subsequently restrict either
residual without changing this implication. -/
theorem active_slots_eq_of_same_log {B E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {l h : ℕ} (X : M F l) (a : DegreeAllocation D R h)
    {S : Finset ι} (u₀ : SlotPrimeChoice E a) {u v : ActiveSlotChoice E a S}
    (Z W : M F (residualDegree a))
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ d ∈ D i, r < d)
    (hgap : 2*((∑ i ∈ S, (a.val i).val)+residualDegree a) < B.natDegree)
    (hsep : (activePart u*Z.val).Separable)
    (hunit : IsCoprime B (X.val*(slotProduct E a (extendActiveSlots u₀ u)*Z.val)))
    {c : F[X]}
    (hleft : B ∣ (X.val*(slotProduct E a (extendActiveSlots u₀ u)*Z.val)).derivative-
      c*(X.val*(slotProduct E a (extendActiveSlots u₀ u)*Z.val)))
    (hright : B ∣ (X.val*(slotProduct E a (extendActiveSlots u₀ v)*W.val)).derivative-
      c*(X.val*(slotProduct E a (extendActiveSlots u₀ v)*W.val))) :
    u=v ∧ Z=W := by
  let A := X.val*frozenPart S u₀
  let U := activePart u*Z.val
  let V := activePart v*W.val
  have hul : X.val*(slotProduct E a (extendActiveSlots u₀ u)*Z.val) = A*U := by
    rw [slotProduct_eq_frozen_mul_active]
    dsimp only [A,U]
    ring
  have hur : X.val*(slotProduct E a (extendActiveSlots u₀ v)*W.val) = A*V := by
    rw [slotProduct_eq_frozen_mul_active]
    dsimp only [A,V]
    ring
  have hu := activePart_monic_natDegree u
  have hv := activePart_monic_natDegree v
  have hdU : U.natDegree = (∑ i ∈ S, (a.val i).val)+residualDegree a := by
    change (activePart u*Z.val).natDegree = _
    rw [hu.1.natDegree_mul Z.property.1,hu.2,Z.property.2]
  have hdV : V.natDegree = (∑ i ∈ S, (a.val i).val)+residualDegree a := by
    change (activePart v*W.val).natDegree = _
    rw [hv.1.natDegree_mul W.property.1,hv.2,W.property.2]
  rw [hul,IsCoprime.mul_right_iff] at hunit
  have he := fixed_multiplier_log_class_unique_of_separable hunit.1 hgap
    (hu.1.mul Z.property.1) (hv.1.mul W.property.1) hdU hdV hsep
    (hul ▸ hleft) (hur ▸ hright)
  let T : FactoredTemplate E D R h := ⟨a,extendActiveSlots u₀ u,Z⟩
  let T' : FactoredTemplate E D R h := ⟨a,extendActiveSlots u₀ v,W⟩
  have hT : factoredValue T = factoredValue T' := by
    change slotProduct E a (extendActiveSlots u₀ u)*Z.val =
      slotProduct E a (extendActiveSlots u₀ v)*W.val
    rw [slotProduct_eq_frozen_mul_active, slotProduct_eq_frozen_mul_active,
      mul_assoc,mul_assoc]
    exact congrArg (fun t => frozenPart S u₀*t) he
  have hTT := factoredValue_injective hD hR hT
  refine ⟨?_,Subtype.ext (congrArg (fun tt : FactoredTemplate E D R h => tt.2.2.val) hTT)⟩
  funext i
  apply Subtype.ext
  have hh := congrArg (fun tt : FactoredTemplate E D R h => (tt.2.1 i.val).val) hTT
  simpa [T,T',extendActiveSlots,i.property] using hh

omit [Fintype F] [Fintype ι] in
/-- Every unit product has an actual reduced log class. -/
theorem exists_reduced_log_class_of_unit {B K : F[X]} (hB : B.Monic) (hu : IsCoprime B K) :
    ∃ c : V F B.natDegree, B ∣ K.derivative-c.val*K := by
  obtain ⟨z,hz⟩ := exists_affine_source_target hu 0 K.derivative
  let c := z %ₘ B
  have hc := (hz c).mpr (dvd_modByMonic_sub z B)
  refine ⟨⟨c,Polynomial.mem_degreeLT.mpr ?_⟩,?_⟩
  · rw [← degree_eq_natDegree hB.ne_zero]
    exact degree_modByMonic_lt _ hB
  · rw [zero_add, mul_comm K c, ← neg_sub, dvd_neg] at hc
    exact hc

/-- The genuine unit- and short-anchor-filtered population, with
separability on the varying part only. -/
abbrev SeparableAnchoredActiveSlots (B : F[X]) {E I : F[X]}
    {D : ι → Finset ℕ} {R : Finset ℕ} {l h top : ℕ}
    (X : M F l) (K₀ : M F (l+h)) (a : DegreeAllocation D R h)
    (S : Finset ι) (u₀ : SlotPrimeChoice E a) :=
  {t : (Σ u : ActiveSlotChoice E a S,
      AnchoredResidual (I := I) (top := top) X K₀ a (extendActiveSlots u₀ u)) //
    (activePart t.1*t.2.val.val).Separable ∧
      IsCoprime B (X.val*(slotProduct E a (extendActiveSlots u₀ t.1)*t.2.val.val))}

/-- Their actual reduced log projection is injective in the stated
window. This is a collision statement, not an equidistribution
assumption on the actual prime slots. -/
theorem injective_reduced_log_on_separable_active
    {B E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {l h top : ℕ}
    (hB : B.Monic) (X : M F l) (K₀ : M F (l+h)) (a : DegreeAllocation D R h)
    {S : Finset ι} (u₀ : SlotPrimeChoice E a)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ d ∈ D i, r < d)
    (hgap : 2*((∑ i ∈ S, (a.val i).val)+residualDegree a) < B.natDegree) :
    ∃ L : SeparableAnchoredActiveSlots B (I := I) (top := top) X K₀ a S u₀ → V F B.natDegree,
      (∀ t, let K := X.val*(slotProduct E a (extendActiveSlots u₀ t.val.1)*t.val.2.val.val)
        B ∣ K.derivative-(L t).val*K) ∧ Function.Injective L := by
  let T := SeparableAnchoredActiveSlots B (I := I) (top := top) X K₀ a S u₀
  let K (t : T) := X.val*(slotProduct E a (extendActiveSlots u₀ t.val.1)*t.val.2.val.val)
  choose L hL using (fun t : T => exists_reduced_log_class_of_unit hB t.property.2)
  refine ⟨L,hL,?_⟩
  intro t w he
  have ht := hL t
  have hw := hL w
  rw [← he] at hw
  obtain ⟨hu,hZ⟩ := active_slots_eq_of_same_log X a u₀ t.val.2.val w.val.2.val
    hD hR hgap t.property.1 t.property.2 ht hw
  apply Subtype.ext
  cases t with
  | mk t ht =>
    cases w with
    | mk w hw =>
      rcases t with ⟨u,Z⟩
      rcases w with ⟨v,W⟩
      dsimp only at hu hZ
      subst v
      have hr : Z=W := Subtype.ext hZ
      subst W
      rfl

/-- The exact colliding-pair count for a finite injective projection:
only identical rows contribute. -/
theorem card_collision_diagonal_of_injective {α β : Type*} (L : α → β)
    (hL : Function.Injective L) :
    Nat.card {z : α×α // L z.1=L z.2} = Nat.card α := by
  apply Nat.card_congr
  exact {
    toFun := fun z => z.val.1
    invFun := fun a => ⟨(a,a),rfl⟩
    left_inv := fun z => Subtype.ext (Prod.ext rfl (hL z.property))
    right_inv := fun _ => rfl }

end OddTwin.CartierActiveSlotNoLogCollision
