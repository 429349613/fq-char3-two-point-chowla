module

public import OddTwin.Core.CartierUnweightedCompletion
import all OddTwin.Core.LocalDerivativeJets
import Mathlib.Tactic

/-!
# Exact unweighted count of bounded Cartier-dot completions

A short affine product test becomes one bounded dot product once the
finite-pole test is satisfied. Under the explicit bounded Bézout
conditions, the admissible target has an exact fibre cardinality.
This is not a count weighted by smooth prime slots.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierBoundedDotProduct (exists_dot_product_in_caps)
open OddTwin.CartierExactSourceSlice (CartierExact incl mem_box_mul_iff)
open OddTwin.CartierWronskian (cartier cartier_add cartier_mul_pow)
open OddTwin.CartierFactoredAnchors (ProductAnchoredFactors product_anchors_iff_factor_anchors polarTest)
open OddTwin.CartierUnweightedCompletion (exists_anchored_cartier_obstruction)

noncomputable section

namespace OddTwin.CartierUnweightedFiberCount

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem dot_in_box (x : ι → F[X]) (cap : ι → ℕ) {a : ℕ}
    (hcap : ∀ i, (x i).natDegree+cap i ≤ a) (y : (i : ι) → V F (cap i)) :
    (∑ i, x i*(y i).val) ∈ V F a := by
  refine (V F a).sum_mem fun i _ => ?_
  by_cases h0 : (y i).val = 0
  · rw [h0,mul_zero]
    exact (V F a).zero_mem
  · have hi := (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp (y i).property)
    have hd := natDegree_mul_le_of_le (p := x i) le_rfl (Nat.le_sub_one_of_lt hi)
    exact Polynomial.mem_degreeLT.mpr ((degree_le_of_natDegree_le hd).trans_lt
      (Nat.cast_lt.mpr (by have h := hcap i; omega)))

omit [DecidableEq ι] in
private def boundedDotHom (x : ι → F[X]) (cap : ι → ℕ) {a : ℕ}
    (hcap : ∀ i, (x i).natDegree+cap i ≤ a) :
    ((i : ι) → V F (cap i)) →+ V F a where
  toFun y := ⟨∑ i, x i*(y i).val,dot_in_box x cap hcap y⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' y w := by
    apply Subtype.ext
    change ∑ i, x i*((y i).val+(w i).val) = (∑ i, x i*(y i).val)+(∑ i, x i*(w i).val)
    simp only [mul_add,Finset.sum_add_distrib]

/-- All bounded unweighted targets have exactly the same cardinality,
with no losses depending on the target or coefficients. -/
theorem card_bounded_dot_product_fibre [Fintype F] (x : ι → F[X]) (j : ι)
    (hj : x j ≠ 0) (hprim : ∀ H : F[X], (∀ i, H ∣ x i) → IsUnit H)
    {a : ℕ} (cap : ι → ℕ) (hdeg : ∀ i, (x i).natDegree+(x j).natDegree ≤ a)
    (hjcap : a-(x j).natDegree ≤ cap j) (hcap : ∀ i, i ≠ j → (x j).natDegree ≤ cap i)
    (hupper : ∀ i, (x i).natDegree+cap i ≤ a) {A : F[X]} (hA : A ∈ V F a) :
    Nat.card {y : (i : ι) → V F (cap i) // (∑ i, x i*(y i).val) = A} =
      (Fintype.card F)^((∑ i, cap i)-a) := by
  let f := boundedDotHom x cap hupper
  let A₀ : V F a := ⟨A,hA⟩
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨y,hy⟩ := exists_dot_product_in_caps x j hj hprim cap hdeg hjcap hcap t.property
    exact ⟨y, Subtype.ext hy⟩
  have hdom : Fintype.card ((i : ι) → V F (cap i)) = (Fintype.card F)^(∑ i, cap i) := by
    rw [Fintype.card_pi]
    simp only [card_V, Finset.prod_pow_eq_pow_sum]
  have hAdeg : a ≤ ∑ i, cap i := by
    have hh := Fintype.card_le_of_surjective f hf
    rw [card_V, hdom, Nat.pow_le_pow_iff_right Fintype.one_lt_card] at hh
    exact hh
  obtain ⟨y,hy⟩ := hf A₀
  let E : {v : (i : ι) → V F (cap i) // (∑ i, x i*(v i).val) = A} ≃
      {v : (i : ι) → V F (cap i) // f v = A₀} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hv => Subtype.ext hv, fun hv => congrArg Subtype.val hv⟩
  rw [Nat.card_congr E, Nat.card_congr (OddTwin.LocalDerivativeJets.addFiberEquivKer f y hy)]
  have hh := AddSubgroup.card_ker_mul_card_of_surjective hf
  rw [Nat.card_eq_fintype_card (α := V F a),
    Nat.card_eq_fintype_card (α := (i : ι) → V F (cap i)), card_V, hdom] at hh
  have hpow : (Fintype.card F)^((∑ i, cap i)-a)*(Fintype.card F)^a =
      (Fintype.card F)^(∑ i, cap i) := by rw [← pow_add, Nat.sub_add_cancel hAdeg]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos Fintype.card_pos) (hh.trans hpow.symm)

section Actual

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]

/-- A dual partner tests each coefficient of a polynomial written in
the given Frobenius-coordinate box, making that parametrization
injective without any spanning assumption. -/
theorem dualFrobeniusSum_injective (B : F[X]) (U V : ι → F[X])
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) =
      if i=j then 1 else 0) :
    Function.Injective (fun y : ι → F[X] => ∑ i, V i*(y i)^p) := by
  intro y w he
  funext j
  have htest (z : ι → F[X]) :
      cartier (p := p) (incl (U j*(∑ i, V i*(z i)^p))/(incl B)^2) = incl (z j) := by
    have hh := CartierBoundedDotProduct.cartier_factored_sum_eq_dot B U V
      (fun i => if i=j then 1 else 0) z hdual
    simpa only [ite_pow, one_pow, zero_pow (Fact.out : Nat.Prime p).ne_zero, mul_ite,
      one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ite_mul] using hh
  change (∑ i, V i*(y i)^p) = ∑ i, V i*(w i)^p at he
  apply RatFunc.algebraMap_injective F
  rw [← htest y, he, htest w]

omit [CharP F p] [PerfectRing F p] in
private theorem slot_mem_box {V₀ y : F[X]} {cap L : ℕ}
    (hy : y ∈ V F cap) (hl : V₀.natDegree+p*(cap-1) < L) :
    V₀*y^p ∈ V F L := by
  by_cases h0 : y=0
  · rw [h0,zero_pow (Fact.out : Nat.Prime p).ne_zero,mul_zero]
    exact (V F L).zero_mem
  · have hd := (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hy)
    have hterm := natDegree_mul_le_of_le (p := V₀) le_rfl
      (natDegree_pow_le_of_le p (Nat.le_sub_one_of_lt hd))
    exact Polynomial.mem_degreeLT.mpr ((degree_le_of_natDegree_le hterm).trans_lt (Nat.cast_lt.mpr hl))

/-- Exact dot fibres give an injectively parameterized family of
actual monic exact completions. The lower bound counts distinct
second factors in the original fixed residue/top-digit class. It does
not require or imply their smoothness. -/
theorem card_anchored_unweighted_factor_completions_ge [Fintype F]
    {l h m : ℕ} (X : M F l) (K₀ : M F (l+h)) {B M : F[X]} (hB : B.Monic) (hs : B.Separable)
    (hb : 0 < B.natDegree) (hM : M ≠ 0) (hMB : IsCoprime B (M^p))
    (hMX : IsCoprime (M^p) X.val) (hm : m ≤ h) (hi : (M^p).natDegree ≤ m)
    (Y₀ : ProductAnchoredFactors X K₀ (M^p) m) (hpol : B ∣ polarTest B (X.val*Y₀.val.val))
    (hK₀ : CartierExact p B K₀.val) {d : ℕ} (hd : 0 < d)
    (hcut : l+m=(M^p).natDegree+(2*B.natDegree+d))
    (U V x : ι → F[X]) (hx : X.val = ∑ i, U i*(x i)^p) (hX : Squarefree X.val)
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) =
      if i=j then 1 else 0)
    (j : ι) (hj : x j ≠ 0) (cap : ι → ℕ)
    (hdeg : ∀ i, (x i).natDegree+(x j).natDegree ≤ d/p)
    (hjcap : d/p-(x j).natDegree ≤ cap j)
    (hcaps : ∀ i, i ≠ j → (x j).natDegree ≤ cap i)
    (hupper : ∀ i, (x i).natDegree+cap i ≤ d/p)
    (hfit : ∀ i, (V i).natDegree+p*(cap i-1) < m-(M^p).natDegree) :
    (Fintype.card F)^((∑ i, cap i)-d/p) ≤
      Nat.card {Y : ProductAnchoredFactors X K₀ (M^p) m // CartierExact p B (X.val*Y.val.val)} := by
  have htop : X.val*Y₀.val.val-K₀.val ∈
      OddTwin.V F ((M^p).natDegree+(2*B.natDegree+d)) :=
    Eq.mp (congrArg (fun k => X.val*Y₀.val.val-K₀.val ∈ OddTwin.V F k) hcut) Y₀.property.2
  obtain ⟨A,hA,he⟩ := exists_anchored_cartier_obstruction hB hs hb hd hMB hK₀ hpol
    Y₀.property.1 htop hM
  have hprim : ∀ H : F[X], (∀ i, H ∣ x i) → IsUnit H := by
    apply CartierBoundedDotProduct.coordinate_primitive_of_squarefree_frobenius_sum (p := p)
      (Fact.out : Nat.Prime p).two_le U x
    rwa [← hx]
  let W := {y : (i : ι) → OddTwin.V F (cap i) // (∑ i, x i*(y i).val) = -A}
  let T := {Y : ProductAnchoredFactors X K₀ (M^p) m // CartierExact p B (X.val*Y.val.val)}
  have hcard : Nat.card W = (Fintype.card F)^((∑ i, cap i)-d/p) :=
    card_bounded_dot_product_fibre x j hj hprim cap hdeg hjcap hcaps hupper
      ((OddTwin.V F (d/p)).neg_mem hA)
  have hI : M^p ≠ 0 := pow_ne_zero _ hM
  let py (y : W) : F[X] := ∑ i, V i*(y.val i).val^p
  let f (y : W) : T := by
    have hY₁ : py y ∈ OddTwin.V F (m-(M^p).natDegree) :=
      (OddTwin.V F (m-(M^p).natDegree)).sum_mem fun i _ =>
        slot_mem_box (y.val i).property (hfit i)
    have hvar : M^p*py y ∈ OddTwin.V F m := by
      have hh := (mem_box_mul_iff hI _).mpr hY₁
      rwa [Nat.add_sub_of_le hi] at hh
    have hV : (M^p*py y).degree < Y₀.val.val.degree := by
      rw [degree_eq_natDegree Y₀.val.property.1.ne_zero, Y₀.val.property.2]
      exact (Polynomial.mem_degreeLT.mp hvar).trans_le (by exact_mod_cast hm)
    let Y : OddTwin.M F h := ⟨Y₀.val.val+M^p*py y, Y₀.val.property.1.add_of_left hV, by
      rw [natDegree_add_eq_left_of_degree_lt hV, Y₀.val.property.2]⟩
    have hY : (M^p ∣ X.val*Y.val-K₀.val ∧ X.val*Y.val-K₀.val ∈ OddTwin.V F (l+m)) :=
      (product_anchors_iff_factor_anchors X K₀ Y₀ hMX Y).mpr (by
        change M^p ∣ Y₀.val.val+M^p*py y-Y₀.val.val ∧
          Y₀.val.val+M^p*py y-Y₀.val.val ∈ OddTwin.V F m
        rw [add_sub_cancel_left]
        exact ⟨dvd_mul_right _ _,hvar⟩)
    refine ⟨⟨Y,hY⟩,?_⟩
    have hpair : cartier (p := p) (incl (X.val*py y)/(incl B)^2) = incl (-A) := by
      dsimp [py]
      rw [hx, CartierBoundedDotProduct.cartier_factored_sum_eq_dot B U V x
        (fun i => (y.val i).val) hdual, y.property]
    have hprod : X.val*Y.val = X.val*Y₀.val.val+M^p*(X.val*py y) := by
      change X.val*(Y₀.val.val+M^p*py y) = _
      ring
    have hvarCart : cartier (p := p) (incl (M^p*(X.val*py y))/(incl B)^2) =
        incl M*cartier (p := p) (incl (X.val*py y)/(incl B)^2) := by
      rw [map_mul, map_pow, mul_div_assoc, cartier_mul_pow]
    change cartier (p := p) (incl (X.val*Y.val)/(incl B)^2) = _
    rw [hprod, map_add, add_div, cartier_add, he, hvarCart, hpair, map_mul, map_neg,
      mul_neg, add_neg_cancel]
  have hf : Function.Injective f := by
    intro y w heq
    have hval := congrArg (fun v : T => v.val.val.val) heq
    change Y₀.val.val+M^p*py y = Y₀.val.val+M^p*py w at hval
    have hsum := dualFrobeniusSum_injective B U V hdual
      (mul_left_cancel₀ hI (add_left_cancel hval))
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun hsum i))
  rw [← hcard]
  exact Nat.card_le_card_of_injective f hf

end Actual

end OddTwin.CartierUnweightedFiberCount
