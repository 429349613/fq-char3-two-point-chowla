module

public import OddTwin.Track4.DoubleCosetCount
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

open MeasureTheory

namespace OddTwin.Track4

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- The actual set underlying JgJ, defined by pulling its right-coset image
back from the quotient. -/
def doubleCosetSet (J : Subgroup G) (g : G) : Set G :=
  {x : G | QuotientGroup.mk x ∈ rightCosetsOfDouble J g}

omit [MeasurableSpace G] [MeasurableMul G] in
theorem mem_doubleCosetSet {J : Subgroup G} {g x : G} :
    x ∈ doubleCosetSet J g ↔ ∃ a b : J, x = a.val*g*b.val := by
  constructor
  · rintro ⟨a,ha⟩
    have hh : (a.val*g : G)⁻¹*x ∈ J := QuotientGroup.eq.mp ha
    exact ⟨a, ⟨(a.val*g : G)⁻¹*x,hh⟩, (mul_inv_cancel_left (a.val*g) x).symm⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨a, QuotientGroup.eq.mpr ?_⟩
    simpa only [inv_mul_cancel_left] using b.property

/-- With a left-invariant measure, the volume of a finite right-coset
partition of JgJ is its exact subgroup index times the volume of J.
The local projective topology and measurability of J are hypotheses. -/
theorem doubleCoset_measure (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (J : Subgroup G) (g : G) (hJ : MeasurableSet (J : Set G))
    [Finite (J ⧸ doubleCosetStab J g)] :
    μ (doubleCosetSet J g) =
      (Nat.card (J ⧸ doubleCosetStab J g) : ENNReal) * μ (J : Set G) := by
  classical
  let C := rightCosetsOfDouble J g
  let hfinite : Finite C := Finite.of_equiv _ (quotientDoubleEquiv J g)
  let Cfin := Fintype.ofFinite C
  let r (i : C) : G := i.property.choose.val*g
  have hr (i : C) : (r i : G ⧸ J) = i.val := i.property.choose_spec
  let S (i : C) : Set G := (fun x => (r i)⁻¹*x) ⁻¹' (J : Set G)
  have hs (i : C) : MeasurableSet (S i) :=
    hJ.preimage (measurable_const_mul ((r i)⁻¹))
  have hh (i : C) (x : G) : x ∈ S i ↔ (x : G ⧸ J) = i.val := by
    rw [← hr i, eq_comm, QuotientGroup.eq]
    rfl
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij (Subtype.ext (((hh i x).mp hxi).symm.trans ((hh j x).mp hxj)))
  have hUnion : doubleCosetSet J g = ⋃ i, S i := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨(x : G ⧸ J),hx⟩,(hh _ x).mpr rfl⟩
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      change (x : G ⧸ J) ∈ C
      rw [(hh i x).mp hi]
      exact i.property
  rw [hUnion, measure_iUnion hdis hs]
  simp_rw [show ∀ i, μ (S i) = μ (J : Set G) from
    fun i => measure_preimage_mul μ (r i)⁻¹ (J : Set G)]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Nat.card_congr (quotientDoubleEquiv J g)]

end OddTwin.Track4

#print axioms OddTwin.Track4.doubleCoset_measure
