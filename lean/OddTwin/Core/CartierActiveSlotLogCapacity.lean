module

public import OddTwin.Core.CartierFixedSlotLogObstruction
import OddTwin.Core.MinimalPrimeStrip
import Mathlib.Tactic

/-!
# Logarithmic support of actual anchored active-slot families

With all but a declared set of prime slots frozen, the true short
residual budget and the actual number of eligible primes bound the
support in the reduced logarithmic classes. This obstruction also
applies to correlated or reweighted draws, and it can be summed over
genuinely varying degree allocations. It does not assert that any one
preassigned class must be missing.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierSmoothPrimeSlots
open OddTwin.CartierFixedSlotLogObstruction
open OddTwin.CartierPrimeSlotShortProjection (slotProduct)

noncomputable section

namespace OddTwin.CartierActiveSlotLogCapacity

variable {F : Type*} [Field F] [Fintype F]
variable {ι : Type*} [Fintype ι]

/-- An active choice varies exactly the components of a true prime
tuple indexed by the selected slots. -/
abbrev ActiveSlotChoice {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    (E : F[X]) (a : DegreeAllocation D R h) (S : Finset ι) :=
  (i : ↥S) → ↥(usablePrimes E (a.val i.val).val)

/-- Extend an active choice by the actual frozen primes, without
replacing any prime choices by formal counts. -/
def extendActiveSlots {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    {a : DegreeAllocation D R h} {S : Finset ι}
    (u₀ : SlotPrimeChoice E a) (u : ActiveSlotChoice E a S) : SlotPrimeChoice E a :=
  fun i => if hi : i ∈ S then u ⟨i,hi⟩ else u₀ i

/-- Every tuple satisfying the freeze is modeled by exactly the
declared active coordinates. -/
theorem extendActiveSlots_surjective_on_frozen {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {h : ℕ} {a : DegreeAllocation D R h} {S : Finset ι} {u₀ u : SlotPrimeChoice E a}
    (hfreeze : ∀ i ∉ S, u i=u₀ i) :
    ∃ v : ActiveSlotChoice E a S, extendActiveSlots u₀ v=u := by
  refine ⟨fun i => u i.val,?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp [extendActiveSlots, hi]
  · simp [extendActiveSlots, hi, hfreeze i hi]

/-- Degree-volume upper bound for the actual usable prime set. -/
theorem card_usablePrimes_mul_le_pow (E : F[X]) {d : ℕ} (hd : 0 < d) :
    (usablePrimes E d).card*d ≤ (Fintype.card F)^d := by
  apply OddTwin.MinimalPrimeStrip.prime_family_card_mul_degree_le d hd
  intro P hP
  have hp := mem_usablePrimes_iff.mp hP
  exact ⟨⟨hp.1,hp.2.2.1⟩,hp.2.1⟩

/-- The realized support on unit products when only S may vary.
Each constituent is the actual anchored residual/log predicate. -/
def activeSlotLogSupport (B : F[X]) {E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {l h top : ℕ} (X : M F l) (K₀ : M F (l+h)) (a : DegreeAllocation D R h)
    (S : Finset ι) (u₀ : SlotPrimeChoice E a) : Finset (V F B.natDegree) :=
  (Finset.univ : Finset (ActiveSlotChoice E a S)).biUnion fun u =>
    realizedLogClasses B (I := I) (top := top) X K₀ a (extendActiveSlots u₀ u)

/-- Exact semantic characterization of this support, allowing
any genuine active tuple and enforcing every actual ordinary anchor. -/
theorem mem_activeSlotLogSupport_iff (B : F[X]) {E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {l h top : ℕ} (X : M F l) (K₀ : M F (l+h)) (a : DegreeAllocation D R h)
    (S : Finset ι) (u₀ : SlotPrimeChoice E a) (c : V F B.natDegree) :
    c ∈ activeSlotLogSupport B (I := I) (top := top) X K₀ a S u₀ ↔
    ∃ u : SlotPrimeChoice E a, (∀ i ∉ S, u i=u₀ i) ∧
      ∃ Z : AnchoredResidual (I := I) (top := top) X K₀ a u,
        let K := X.val*(slotProduct E a u*Z.val.val)
        IsCoprime B K ∧ B ∣ K.derivative-c.val*K := by
  constructor
  · intro hc
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hc
    refine ⟨extendActiveSlots u₀ v, ?_, (Finset.mem_filter.mp hv).2⟩
    intro i hi
    simp [extendActiveSlots, hi]
  · rintro ⟨u,hu,hZ⟩
    obtain ⟨v,rfl⟩ := extendActiveSlots_surjective_on_frozen hu
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hZ⟩⟩

/-- Cardinal support bound taking the actual usable prime counts
and the exact ordinary short residual budget into account. -/
theorem card_activeSlotLogSupport_le {B E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {l h top : ℕ} (X : M F l) (K₀ : M F (l+h)) (a : DegreeAllocation D R h)
    (S : Finset ι) (u₀ : SlotPrimeChoice E a)
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (hfit : I.natDegree+top ≤ residualDegree a) :
    (activeSlotLogSupport B (I := I) (top := top) X K₀ a S u₀).card ≤
      (∏ i ∈ S, (usablePrimes E (a.val i).val).card) *
        (Fintype.card F)^(residualDegree a-(I.natDegree+top)) := by
  let support (u : ActiveSlotChoice E a S) :=
    realizedLogClasses B (I := I) (top := top) X K₀ a (extendActiveSlots u₀ u)
  let free := (Fintype.card F)^(residualDegree a-(I.natDegree+top))
  calc
    _ ≤ ∑ u : ActiveSlotChoice E a S, (support u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u : ActiveSlotChoice E a S, free := Finset.sum_le_sum
      fun u _ => card_realizedLogClasses_le X K₀ hI hIE hIX a (extendActiveSlots u₀ u) hfit
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,free]
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe]
      rw [Finset.prod_coe_sort S (fun i => (usablePrimes E (a.val i).val).card)]

/-- Refined capacity. The degree divisor gains are multiplicative;
no probabilistic independence in the log class is asserted. -/
theorem card_activeSlotLogSupport_mul_degree_le {B E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {l h top : ℕ} (X : M F l) (K₀ : M F (l+h)) (a : DegreeAllocation D R h)
    (S : Finset ι) (u₀ : SlotPrimeChoice E a)
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (hfit : I.natDegree+top ≤ residualDegree a) :
    (activeSlotLogSupport B (I := I) (top := top) X K₀ a S u₀).card *
      (∏ i ∈ S, (a.val i).val) ≤
      (Fintype.card F)^((∑ i ∈ S, (a.val i).val)+(residualDegree a-(I.natDegree+top))) := by
  let q := Fintype.card F
  let f := residualDegree a-(I.natDegree+top)
  have hslot (i : ι) :
      (usablePrimes E (a.val i).val).card*(a.val i).val ≤ q^((a.val i).val) := by
    by_cases hz : (a.val i).val=0
    · simp [hz]
    · exact card_usablePrimes_mul_le_pow E (Nat.pos_of_ne_zero hz)
  calc
    _ ≤ ((∏ i ∈ S, (usablePrimes E (a.val i).val).card)*q^f)*(∏ i ∈ S, (a.val i).val) :=
      Nat.mul_le_mul_right _ (card_activeSlotLogSupport_le X K₀ a S u₀ hI hIE hIX hfit)
    _ = (∏ i ∈ S, ((usablePrimes E (a.val i).val).card*(a.val i).val))*q^f := by
      rw [Finset.prod_mul_distrib]
      ring
    _ ≤ (∏ i ∈ S, q^((a.val i).val))*q^f := Nat.mul_le_mul_right _
      (Finset.prod_le_prod (fun i _ => hslot i))
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, ← pow_add]

private theorem active_prime_degree_pos {E : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    {a : DegreeAllocation D R h} (u₀ : SlotPrimeChoice E a) (i : ι) : 0 < (a.val i).val := by
  have hp := mem_usablePrimes_iff.mp (u₀ i).property
  by_contra! hz
  have hz' : (u₀ i).val.natDegree=0 := hp.2.2.1.trans (Nat.eq_zero_of_le_zero hz)
  have hh := eq_one_of_monic_natDegree_zero hp.1 hz'
  exact hp.2.1.not_isUnit (hh ▸ isUnit_one)

omit [Fintype ι] in
private theorem exists_not_mem_of_card_lt {α : Type*} [Fintype α] (T : Finset α)
    (h : T.card < Fintype.card α) : ∃ x : α, x ∉ T := by
  by_contra! hfalse
  have hc := Finset.card_le_card (show (Finset.univ : Finset α) ⊆ T from fun x _ => hfalse x)
  rw [Finset.card_univ] at hc
  exact (not_lt_of_ge hc) h

/-- If the active degree-capacity is strictly below the full reduced
logarithmic volume, some log class is genuinely missing. This includes
the equality-in-free-length case when the degree divisor gain is
nontrivial. -/
theorem exists_missing_active_log_of_capacity {B E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {l h top : ℕ} (X : M F l) (K₀ : M F (l+h)) (a : DegreeAllocation D R h)
    (S : Finset ι) (u₀ : SlotPrimeChoice E a)
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (hfit : I.natDegree+top ≤ residualDegree a)
    (hcap : (Fintype.card F)^((∑ i ∈ S, (a.val i).val)+(residualDegree a-(I.natDegree+top))) <
      (Fintype.card F)^B.natDegree *(∏ i ∈ S, (a.val i).val)) :
    ∃ c : V F B.natDegree, c ∉ activeSlotLogSupport B (I := I) (top := top) X K₀ a S u₀ := by
  apply exists_not_mem_of_card_lt
  rw [card_V]
  exact lt_of_mul_lt_mul_right' ((card_activeSlotLogSupport_mul_degree_le X K₀ a S u₀ hI hIE hIX hfit).trans_lt hcap)

/-- With at most k active slots of individual degree at most theta,
the true short-residue-conditioned log projection cannot cover all
classes when k*theta plus the free residual length is below deg B.
In particular this applies to varying just one or two prime slots. -/
theorem exists_missing_active_log_of_slot_budget {B E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {l h top k theta : ℕ} (X : M F l) (K₀ : M F (l+h)) (a : DegreeAllocation D R h)
    (S : Finset ι) (u₀ : SlotPrimeChoice E a)
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (hfit : I.natDegree+top ≤ residualDegree a)
    (hk : S.card ≤ k) (hslot : ∀ i ∈ S, (a.val i).val ≤ theta)
    (hshort : k*theta+(residualDegree a-(I.natDegree+top)) < B.natDegree) :
    ∃ c : V F B.natDegree, c ∉ activeSlotLogSupport B (I := I) (top := top) X K₀ a S u₀ := by
  apply exists_missing_active_log_of_capacity X K₀ a S u₀ hI hIE hIX hfit
  have hsum : (∑ i ∈ S, (a.val i).val) ≤ k*theta := by
    calc
      _ ≤ ∑ _i ∈ S, theta := Finset.sum_le_sum hslot
      _ = S.card*theta := by simp
      _ ≤ _ := Nat.mul_le_mul_right theta hk
  have hprod : 1 ≤ ∏ i ∈ S, (a.val i).val := Finset.one_le_prod fun i _ =>
    active_prime_degree_pos u₀ i
  calc
    _ < (Fintype.card F)^B.natDegree := (Nat.pow_lt_pow_iff_right Fintype.one_lt_card).mpr
      ((Nat.add_le_add_right hsum _).trans_lt hshort)
    _ ≤ _ := by simpa only [mul_one] using Nat.mul_le_mul_left ((Fintype.card F)^B.natDegree) hprod

/-- Union over the actual eligible degree allocations; every
allocation has its own fixed remaining prime tuple. -/
def allocationActiveLogSupport (B : F[X]) {E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ}
    {l h top : ℕ} (X : M F l) (K₀ : M F (l+h)) (S : Finset ι)
    (A : Finset (DegreeAllocation D R h)) (u₀ : ∀ a : ↥A, SlotPrimeChoice E a.val) :
    Finset (V F B.natDegree) :=
  (Finset.univ : Finset ↥A).biUnion fun a =>
    activeSlotLogSupport B (I := I) (top := top) X K₀ a.val S (u₀ a)

/-- Active degree variation has its literal finite entropy cost.
Only the actual log support is unioned, with both short tests and
the unit condition still in force. -/
theorem card_allocationActiveLogSupport_mul_le {B E I : F[X]} {D : ι → Finset ℕ}
    {R : Finset ℕ} {l h top n L : ℕ} (X : M F l) (K₀ : M F (l+h)) (S : Finset ι)
    (A : Finset (DegreeAllocation D R h)) (u₀ : ∀ a : ↥A, SlotPrimeChoice E a.val)
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (hfit : ∀ a ∈ A, I.natDegree+top ≤ residualDegree a)
    (hprod : ∀ a ∈ A, L ≤ ∏ i ∈ S, (a.val i).val)
    (hbudget : ∀ a ∈ A, (∑ i ∈ S, (a.val i).val)+(residualDegree a-(I.natDegree+top)) ≤ n) :
    (allocationActiveLogSupport B (I := I) (top := top) X K₀ S A u₀).card*L ≤
      A.card*(Fintype.card F)^n := by
  let C (a : ↥A) := (activeSlotLogSupport B (I := I) (top := top) X K₀ a.val S (u₀ a)).card
  have hc : (allocationActiveLogSupport B (I := I) (top := top) X K₀ S A u₀).card ≤
      ∑ a : ↥A, C a := Finset.card_biUnion_le
  calc
    _ ≤ (∑ a : ↥A, C a)*L := Nat.mul_le_mul_right _ hc
    _ = ∑ a : ↥A, C a*L := Finset.sum_mul _ _ _
    _ ≤ ∑ _a : ↥A, (Fintype.card F)^n := by
      refine Finset.sum_le_sum fun a _ => ?_
      calc
        _ ≤ C a*(∏ i ∈ S, (a.val.val i).val) := Nat.mul_le_mul_left _ (hprod a.val a.property)
        _ ≤ (Fintype.card F)^((∑ i ∈ S, (a.val.val i).val)+
            (residualDegree a.val-(I.natDegree+top))) :=
          card_activeSlotLogSupport_mul_degree_le X K₀ a.val S (u₀ a) hI hIE hIX (hfit a.val a.property)
        _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos (hbudget a.val a.property)
    _ = _ := by simp

/-- If all inactive degree positions are fixed, the exact number of
possible allocations is no greater than the product of the active
interval sizes. This combines with the preceding support bound
without assuming independent log residues within those intervals. -/
theorem card_allocations_le_active_interval_volume {D : ι → Finset ℕ} {R : Finset ℕ} {h : ℕ}
    (S : Finset ι) (A : Finset (DegreeAllocation D R h)) (d₀ : ι → ℕ)
    (hfixed : ∀ a ∈ A, ∀ i ∉ S, (a.val i).val=d₀ i) :
    A.card ≤ ∏ i ∈ S, (D i).card := by
  let mapA (a : ↥A) (i : ↥S) : ↥(D i.val) := a.val.val i.val
  have hi : Function.Injective mapA := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hm : i∈S
    · exact congrFun hab ⟨i,hm⟩
    · exact Subtype.ext ((hfixed a.val a.property i hm).trans (hfixed b.val b.property i hm).symm)
  have hh := Fintype.card_le_of_injective mapA hi
  rw [Fintype.card_coe, Fintype.card_pi] at hh
  simp only [Fintype.card_coe] at hh
  rwa [Finset.prod_coe_sort S (fun i => (D i).card)] at hh

end OddTwin.CartierActiveSlotLogCapacity
