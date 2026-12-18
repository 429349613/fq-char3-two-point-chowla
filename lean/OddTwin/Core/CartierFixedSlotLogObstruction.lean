module

public import OddTwin.Core.CartierPrimeSlotShortProjection
import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Fixed prime tuples cannot supply a uniform logarithmic projection

Once the prime tuple is held fixed, a degree-r residual with the
ordinary short anchors has only q^(r - deg I - top) possible values.
A unit product has at most one reduced logarithmic derivative modulo
the actual denominator B. Thus the weighted family with this tuple
misses some logarithmic classes whenever the residual free length is
smaller than deg B. Averaging over actual prime choices is necessary.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierPrimeSlotShortProjection
open OddTwin.CartierSmoothPrimeSlots
open OddTwin.CartierWronskian (wronskian)

noncomputable section

namespace OddTwin.CartierFixedSlotLogObstruction

variable {F : Type*} [Field F]

/-- Reduced logarithmic residue is unique on a true unit, including
when the unit comes from a fixed smooth prime tuple. -/
theorem reduced_log_class_unique {B K : F[X]} (hBK : IsCoprime B K)
    {c d : V F B.natDegree}
    (hc : B ∣ K.derivative-c.val*K) (hd : B ∣ K.derivative-d.val*K) : c=d := by
  have hm : B ∣ K*(c.val-d.val) := by
    have hh := dvd_sub hd hc
    convert hh using 1
    ring
  have hv : B ∣ c.val-d.val := hBK.dvd_of_dvd_mul_left hm
  have hs := (V F B.natDegree).sub_mem c.property d.property
  by_cases h0 : c.val-d.val=0
  · exact Subtype.ext (sub_eq_zero.mp h0)
  · have hl := (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hs)
    exact (not_lt_of_ge (natDegree_le_of_dvd hv h0) hl).elim

section ActualSlots

variable [Fintype F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual anchored residual factors for a given actual prime
tuple, with no logarithmic or Cartier filter discarded. -/
abbrev AnchoredResidual {E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {l h top : ℕ}
    (X : M F l) (K₀ : M F (l+h))
    (a : DegreeAllocation D R h) (u : SlotPrimeChoice E a) :=
    {Z : M F (residualDegree a) //
      I ∣ X.val*(slotProduct E a u*Z.val)-K₀.val ∧
      X.val*(slotProduct E a u*Z.val)-K₀.val ∈ V F (l+h-top)}

/-- Short data may be exactly uniform but logarithmic classes need
not be: this is the true realized support for the fixed tuple. -/
def realizedLogClasses (B : F[X]) {E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {l h top : ℕ}
    (X : M F l) (K₀ : M F (l+h))
    (a : DegreeAllocation D R h) (u : SlotPrimeChoice E a) : Finset (V F B.natDegree) :=
  Finset.univ.filter fun c =>
    ∃ Z : AnchoredResidual (I := I) (top := top) X K₀ a u,
      let K := X.val*(slotProduct E a u*Z.val.val)
      IsCoprime B K ∧ B ∣ K.derivative-c.val*K

omit [DecidableEq ι] in
/-- True support count in a particular ordinary short fibre, not an
independent-prime distribution. -/
theorem card_realizedLogClasses_le {B E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {l h top : ℕ}
    (X : M F l) (K₀ : M F (l+h))
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (a : DegreeAllocation D R h) (u : SlotPrimeChoice E a)
    (hfit : I.natDegree+top ≤ residualDegree a) :
    (realizedLogClasses B (I := I) (top := top) X K₀ a u).card ≤
      (Fintype.card F)^(residualDegree a-(I.natDegree+top)) := by
  let S := realizedLogClasses B (I := I) (top := top) X K₀ a u
  let A := AnchoredResidual (I := I) (top := top) X K₀ a u
  have he (c : ↥S) := (Finset.mem_filter.mp c.property).2
  let f (c : ↥S) : A := Classical.choose (he c)
  have hf : Function.Injective f := by
    intro c d hcd
    have hc := Classical.choose_spec (he c)
    have hd := Classical.choose_spec (he d)
    change IsCoprime B (X.val*(slotProduct E a u*(f c).val.val)) ∧
      B ∣ (X.val*(slotProduct E a u*(f c).val.val)).derivative-
        c.val.val*(X.val*(slotProduct E a u*(f c).val.val)) at hc
    change IsCoprime B (X.val*(slotProduct E a u*(f d).val.val)) ∧
      B ∣ (X.val*(slotProduct E a u*(f d).val.val)).derivative-
        d.val.val*(X.val*(slotProduct E a u*(f d).val.val)) at hd
    rw [← hcd] at hd
    exact Subtype.ext (reduced_log_class_unique hc.1 hc.2 hd.2)
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard] at hcard
  exact hcard.trans_eq (card_anchored_slot_residual X K₀ hI hIE hIX a u hfit)

omit [DecidableEq ι] in
/-- A concrete empty log class in every fixed eligible prime tuple
with a sufficiently short residual. Both ordinary anchors and the
unit test are retained. -/
theorem exists_unrepresented_logClass_of_short_residual
    {B E I : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {l h top : ℕ}
    (X : M F l) (K₀ : M F (l+h))
    (hI : I.Monic) (hIE : I ∣ E) (hIX : IsCoprime I X.val)
    (a : DegreeAllocation D R h) (u : SlotPrimeChoice E a)
    (hfit : I.natDegree+top ≤ residualDegree a)
    (hshort : residualDegree a-(I.natDegree+top) < B.natDegree) :
    ∃ c : V F B.natDegree,
      ∀ Z : AnchoredResidual (I := I) (top := top) X K₀ a u,
        let K := X.val*(slotProduct E a u*Z.val.val)
        IsCoprime B K → ¬ B ∣ K.derivative-c.val*K := by
  let S := realizedLogClasses B (I := I) (top := top) X K₀ a u
  have hS : S.card < (Finset.univ : Finset (V F B.natDegree)).card := by
    rw [Finset.card_univ,card_V]
    exact (card_realizedLogClasses_le X K₀ hI hIE hIX a u hfit).trans_lt
      ((Nat.pow_lt_pow_iff_right Fintype.one_lt_card).mpr hshort)
  have hnot : ∃ c : V F B.natDegree, c ∉ S := by
    by_contra! hall
    exact (not_lt_of_ge (Finset.card_le_card (fun c _ => hall c)) hS)
  obtain ⟨c,hc⟩ := hnot
  refine ⟨c,?_⟩
  intro Z
  dsimp only
  intro hu hl
  exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨Z,hu,hl⟩⟩)

end ActualSlots

private theorem low_degree_wronskian {Z W : F[X]} {r : ℕ}
    (hZ : Z.natDegree ≤ r) (hW : W.natDegree ≤ r) :
    (wronskian Z W).natDegree ≤ 2*r := by
  have hh : r+r=2*r := by omega
  rw [← hh]
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le_of_le hZ ((natDegree_derivative_le W).trans (Nat.sub_le _ _ |>.trans hW)))
    (natDegree_mul_le_of_le ((natDegree_derivative_le Z).trans (Nat.sub_le _ _ |>.trans hZ)) hW))

/-- In a sufficiently short residual range, two residuals in a
fixed logarithmic class coincide as soon as one is separable.
Thus, in this range, each fixed tuple contributes at most one
separable residual to a chosen log class, irrespective of anchors. -/
theorem fixed_multiplier_log_class_unique_of_separable
    {B A Z W c : F[X]} {r : ℕ}
    (hA : IsCoprime B A) (hgap : 2*r < B.natDegree)
    (hZ : Z.Monic) (hW : W.Monic) (hdZ : Z.natDegree = r) (hdW : W.natDegree = r)
    (hsep : Z.Separable) (hz : B ∣ (A*Z).derivative-c*(A*Z)) (hw : B ∣ (A*W).derivative-c*(A*W)) :
    Z=W := by
  have hwdiv : B ∣ A^2*wronskian Z W := by
    have hh := dvd_sub (dvd_mul_of_dvd_right hw (A*Z)) (dvd_mul_of_dvd_left hz (A*W))
    convert hh using 1
    simp only [OddTwin.CartierWronskian.wronskian, derivative_mul]
    ring
  have hbdiv := (hA.pow_right).dvd_of_dvd_mul_left hwdiv
  have hzero : wronskian Z W=0 := by
    by_contra hne
    have hdeg := natDegree_le_of_dvd hbdiv hne
    exact (not_lt_of_ge (hdeg.trans (low_degree_wronskian hdZ.le hdW.le)) hgap).elim
  have hmul : Z.derivative*W=Z*W.derivative := (sub_eq_zero.mp hzero).symm
  have hdvd : Z ∣ W := hsep.dvd_of_dvd_mul_left (hmul.symm ▸ dvd_mul_right Z W.derivative)
  exact (eq_of_monic_of_dvd_of_natDegree_le hZ hW hdvd (by rw [hdZ, hdW])).symm

end OddTwin.CartierFixedSlotLogObstruction
