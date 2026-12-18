module

public import OddTwin.Core.CartierBoundedDotProduct
import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Anchored unweighted factor completion in a bounded dual box

The product base already satisfies the finite logarithmic residue test.
A bounded Bézout solution in the prescribed dual-coordinate box fixes
the polynomial Cartier obstruction while preserving exact residue and
top-digit anchors. This does not make the completed factor smooth.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical RatFunc
open OddTwin.CartierExactSourceSlice (CartierExact incl mem_box_mul_iff)
open OddTwin.CartierWronskian (cartier cartier_add cartier_mul_pow wronskian)
open OddTwin.CartierFactoredAnchors (ProductAnchoredFactors product_anchors_iff_factor_anchors
  polarTest cartierExact_iff_polar_and_polynomial polar_vanishing_iff_bounded_pole_primitive)

noncomputable section

namespace OddTwin.CartierUnweightedCompletion

variable {F : Type*} [Field F]
variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]

/-- Cartier sends a polynomial length-n box into the polynomial box
of length floor(n/p). -/
theorem exists_cartier_polynomial_in_box {A : F[X]} {n : ℕ} (hA : A ∈ V F n) :
    ∃ C₀ ∈ V F (n/p), cartier (p := p) (incl A) = incl C₀ := by
  obtain ⟨u,rfl⟩ := OddTwin.CartierWronskian.polynomialSplit_surjective (p := p) A
  let j := OddTwin.CartierWronskian.lastCoordinate p
  refine ⟨u j, ?_, ?_⟩
  · rw [Polynomial.mem_degreeLT, degree_lt_iff_coeff_zero] at hA ⊢
    intro i hi
    have hi' : n/p ≤ i := by exact_mod_cast hi
    have hp := (Fact.out : Nat.Prime p).pos
    have hmul := Nat.mul_le_mul_left p hi'
    have hm := Nat.mod_lt n hp
    have hd := Nat.mod_add_div n p
    have hi'' : n ≤ p*i+j.val := by dsimp [j, OddTwin.CartierWronskian.lastCoordinate]; omega
    have hc := hA (p*i+j.val) (by exact_mod_cast hi'')
    rw [OddTwin.CartierWronskian.polynomialSplit_coeff] at hc
    exact (pow_eq_zero_iff hp.ne').mp hc
  · rw [← OddTwin.CartierWronskian.expansion_of_polynomials, OddTwin.CartierWronskian.cartier_expansion]

omit [Fact p.Prime] [CharP F p] [PerfectRing F p] in
private theorem polar_sub (B K A : F[X]) : polarTest B (K-A) = polarTest B K-polarTest B A := by
  simp only [polarTest, derivative_sub]
  ring

omit [Fact p.Prime] [CharP F p] [PerfectRing F p] in
private theorem polar_const_mul (B I Z : F[X]) (hI : I.derivative = 0) :
    polarTest B (I*Z) = I*polarTest B Z := by
  simp only [polarTest, derivative_mul, hI, zero_mul]
  ring

private theorem cartier_div_denominator_eq_polynomial {B Z : F[X]} (hB : B.Monic)
    (hs : B.Separable) (hb : 0 < B.natDegree) (hpol : B ∣ polarTest B Z) :
    cartier (p := p) (incl Z/(incl B)^2) = cartier (p := p) (incl (Z /ₘ B^2)) := by
  obtain ⟨Y,_,hy⟩ := (polar_vanishing_iff_bounded_pole_primitive hB hs hb).mp hpol
  let C₀ := Z /ₘ B^2
  have h : incl Z/(incl B)^2 = incl (wronskian B Y)/(incl B)^2+incl C₀ := by
    conv_lhs => rw [hy]
    rw [map_add, add_div, map_mul, map_pow]
    field_simp [RatFunc.algebraMap_ne_zero hB.ne_zero]
    rfl
  have hzero : cartier (p := p) (incl (wronskian B Y)/(incl B)^2) = 0 :=
    CartierExactSourceSlice.wronskian_cartier_exact B Y
  rw [h,cartier_add,hzero,zero_add]

variable [Fintype F]

/-- If the base numerator has the right finite residues and the same
short anchors as an exact numerator, its remaining Cartier obstruction
is exactly M times a polynomial in a bounded output box. -/
theorem exists_anchored_cartier_obstruction {B M K K₀ : F[X]} (hB : B.Monic)
    (hs : B.Separable) (hb : 0 < B.natDegree) {d : ℕ} (hd : 0 < d)
    (hMB : IsCoprime B (M^p)) (hK₀ : CartierExact p B K₀)
    (hpol : B ∣ polarTest B K) (hResidue : M^p ∣ K-K₀)
    (hTop : K-K₀ ∈ V F ((M^p).natDegree+(2*B.natDegree+d))) (hM : M ≠ 0) :
    ∃ A ∈ V F (d/p), cartier (p := p) (incl K/(incl B)^2) = incl (M*A) := by
  obtain ⟨Z,hZ⟩ := hResidue
  have hM' : (M^p).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F p, C_0, zero_mul, zero_mul]
  have hp₀ := ((cartierExact_iff_polar_and_polynomial hB hs hb).mp hK₀).1
  have hpol' : B ∣ polarTest B Z := by
    have hh := dvd_sub hpol hp₀
    rw [← polar_sub, hZ, polar_const_mul _ _ _ hM'] at hh
    exact hMB.dvd_of_dvd_mul_left hh
  have hz : Z ∈ V F (2*B.natDegree+d) := by
    rw [hZ] at hTop
    exact (mem_box_mul_iff (pow_ne_zero _ hM) _).mp hTop
  have hdeg : Z.natDegree < 2*B.natDegree+d := by
    by_cases h0 : Z = 0
    · rw [h0,natDegree_zero]
      omega
    · exact (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hz)
  have hP : Z /ₘ B^2 ∈ V F d := by
    apply Polynomial.mem_degreeLT.mpr
    apply (degree_le_of_natDegree_le (show (Z /ₘ B^2).natDegree ≤ (Z /ₘ B^2).natDegree from le_rfl)).trans_lt
    rw [Nat.cast_lt, natDegree_divByMonic _ (hB.pow 2), hB.natDegree_pow]
    omega
  obtain ⟨A,hA,hc⟩ := exists_cartier_polynomial_in_box (p := p) hP
  refine ⟨A,hA,?_⟩
  have hk : K = K₀+M^p*Z := by linear_combination hZ
  have hzero : cartier (p := p) (incl K₀/(incl B)^2) = 0 := hK₀
  rw [hk, map_add, add_div, cartier_add, hzero, zero_add, map_mul, map_pow, mul_div_assoc,
    cartier_mul_pow, cartier_div_denominator_eq_polynomial hB hs hb hpol', hc, map_mul]

section ActualFactor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {l h m : ℕ}

omit [CharP F p] [PerfectRing F p] [Fintype F] in
private theorem degree_of_slot_term {V₀ y : F[X]} {cap L : ℕ}
    (hy : y ∈ V F cap) (hl : V₀.natDegree+p*(cap-1) < L) :
    V₀*y^p ∈ V F L := by
  by_cases h0 : y=0
  · rw [h0,zero_pow (Fact.out : Nat.Prime p).ne_zero,mul_zero]
    exact (V F L).zero_mem
  · have hd := (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hy)
    have hterm := natDegree_mul_le_of_le (p := V₀) le_rfl
      (natDegree_pow_le_of_le p (Nat.le_sub_one_of_lt hd))
    exact Polynomial.mem_degreeLT.mpr ((degree_le_of_natDegree_le hterm).trans_lt (Nat.cast_lt.mpr hl))

/-- Actual unweighted factor completion under the displayed dual basis,
primitive first factor, and rectangular cap conditions. The monic
degree, literal product residue and top anchors are all retained.
No assumption of independence or smoothness of the second factor. -/
theorem exists_anchored_cartier_factor_completion
    (X : M F l) (K₀ : M F (l+h)) {B M : F[X]} (hB : B.Monic) (hs : B.Separable)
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
    (hfit : ∀ i, (V i).natDegree+p*(cap i-1) < m-(M^p).natDegree) :
    ∃ Y : ProductAnchoredFactors X K₀ (M^p) m, CartierExact p B (X.val*Y.val.val) := by
  have htop : X.val*Y₀.val.val-K₀.val ∈
      OddTwin.V F ((M^p).natDegree+(2*B.natDegree+d)) :=
    Eq.mp (congrArg (fun k => X.val*Y₀.val.val-K₀.val ∈ OddTwin.V F k) hcut) Y₀.property.2
  obtain ⟨A,hA,he⟩ := exists_anchored_cartier_obstruction hB hs hb hd hMB hK₀ hpol
    Y₀.property.1 htop hM
  have hprim : ∀ H : F[X], (∀ i, H ∣ x i) → IsUnit H := by
    apply CartierBoundedDotProduct.coordinate_primitive_of_squarefree_frobenius_sum (p := p)
      (Fact.out : Nat.Prime p).two_le U x
    rwa [← hx]
  obtain ⟨y,hy⟩ := CartierBoundedDotProduct.exists_dot_product_in_caps x j hj hprim cap
    hdeg hjcap hcaps ((OddTwin.V F (d/p)).neg_mem hA)
  let Y₁ := ∑ i, V i*(y i).val^p
  have hY₁ : Y₁ ∈ OddTwin.V F (m-(M^p).natDegree) :=
    (OddTwin.V F (m-(M^p).natDegree)).sum_mem fun i _ => degree_of_slot_term (y i).property (hfit i)
  have hI : M^p ≠ 0 := pow_ne_zero _ hM
  have hvar : M^p*Y₁ ∈ OddTwin.V F m := by
    have hh := (mem_box_mul_iff hI _).mpr hY₁
    rwa [Nat.add_sub_of_le hi] at hh
  have hV : (M^p*Y₁).degree < Y₀.val.val.degree := by
    rw [degree_eq_natDegree Y₀.val.property.1.ne_zero, Y₀.val.property.2]
    exact (Polynomial.mem_degreeLT.mp hvar).trans_le (by exact_mod_cast hm)
  let Y : OddTwin.M F h := ⟨Y₀.val.val+M^p*Y₁, Y₀.val.property.1.add_of_left hV, by
    rw [natDegree_add_eq_left_of_degree_lt hV, Y₀.val.property.2]⟩
  have hY : (M^p ∣ X.val*Y.val-K₀.val ∧ X.val*Y.val-K₀.val ∈ OddTwin.V F (l+m)) :=
    (product_anchors_iff_factor_anchors X K₀ Y₀ hMX Y).mpr (by
      change M^p ∣ Y₀.val.val+M^p*Y₁-Y₀.val.val ∧
        Y₀.val.val+M^p*Y₁-Y₀.val.val ∈ OddTwin.V F m
      rw [add_sub_cancel_left]
      exact ⟨dvd_mul_right _ _,hvar⟩)
  refine ⟨⟨Y,hY⟩,?_⟩
  have hpair : cartier (p := p) (incl (X.val*Y₁)/(incl B)^2) = incl (-A) := by
    dsimp [Y₁]
    rw [hx, CartierBoundedDotProduct.cartier_factored_sum_eq_dot B U V x
      (fun i => (y i).val) hdual, hy]
  have hprod : X.val*Y.val = X.val*Y₀.val.val+M^p*(X.val*Y₁) := by
    change X.val*(Y₀.val.val+M^p*Y₁) = _
    ring
  have hvarCart : cartier (p := p) (incl (M^p*(X.val*Y₁))/(incl B)^2) =
      incl M*cartier (p := p) (incl (X.val*Y₁)/(incl B)^2) := by
    rw [map_mul, map_pow, mul_div_assoc, cartier_mul_pow]
  change cartier (p := p) (incl (X.val*Y.val)/(incl B)^2) = _
  rw [hprod, map_add, add_div, cartier_add, he, hvarCart, hpair, map_mul, map_neg,
    mul_neg, add_neg_cancel]

end ActualFactor

end OddTwin.CartierUnweightedCompletion
