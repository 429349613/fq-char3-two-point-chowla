module

public import OddTwin.Core.CartierExactSourceSlice
public import OddTwin.Core.AnchoredDerivativeJets
import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Factorizing an anchored Cartier numerator

The short product residue and top-digit anchors are transferred exactly
to the second monic factor. The finite Cartier pole restriction is an
explicit logarithmic derivative condition, separate from the Cartier
test on the polynomial part at infinity.
-/

@[expose] public section

open Polynomial
open scoped BigOperators Classical RatFunc
open OddTwin.CartierExactSourceSlice
  (CartierExact incl mem_box_mul_iff literalCRTBoxEquiv LiteralCRTBox wronskian_mem_strict_box)
open OddTwin.CartierWronskian (wronskian cartier cartier_add)
open OddTwin.AnchoredDerivativeJets (exists_affine_source_target)

noncomputable section

namespace OddTwin.CartierFactoredAnchors

variable {F : Type*} [Field F]

section ProductAnchors

variable {l h m : ℕ}

/-- The actual second factors for which the monic product satisfies the
prescribed short residue and top-digit anchors. -/
abbrev ProductAnchoredFactors (X : M F l) (K₀ : M F (l+h)) (I : F[X]) (m : ℕ) :=
  {Y : M F h // I ∣ X.val*Y.val-K₀.val ∧ X.val*Y.val-K₀.val ∈ V F (l+m)}

/-- The top anchor is first solved by monic polynomial division.
A correction of degree below deg(I) then fixes the full product
residue without perturbing the specified top coefficients. -/
theorem exists_product_anchored_factor (X : M F l) (K₀ : M F (l+h)) {I : F[X]}
    (hI : I.Monic) (hIX : IsCoprime I X.val) (hi : I.natDegree ≤ m) (hm : m ≤ h) :
    Nonempty (ProductAnchoredFactors X K₀ I m) := by
  let Y₀ := K₀.val /ₘ X.val
  have hX := X.property.1
  have hKd : X.val.degree ≤ K₀.val.degree := by
    rw [degree_eq_natDegree hX.ne_zero, degree_eq_natDegree K₀.property.1.ne_zero,
      X.property.2, K₀.property.2, Nat.cast_le]
    omega
  have hmY : Y₀.Monic := by
    change (K₀.val /ₘ X.val).leadingCoeff = _
    rw [leadingCoeff_divByMonic_of_monic hX hKd, K₀.property.1.leadingCoeff]
  have hdY : Y₀.natDegree = h := by
    rw [show Y₀=K₀.val /ₘ X.val from rfl, natDegree_divByMonic _ hX, K₀.property.2, X.property.2]
    omega
  obtain ⟨r, hr⟩ := exists_affine_source_target hIX (X.val*Y₀) K₀.val
  let z := r %ₘ I
  have hz : z ∈ V F m := by
    rw [Polynomial.mem_degreeLT]
    exact (degree_modByMonic_lt r hI).trans_le (degree_le_of_natDegree_le hi)
  have hzd : z.degree < Y₀.degree := by
    rw [degree_eq_natDegree hmY.ne_zero, hdY]
    exact (Polynomial.mem_degreeLT.mp hz).trans_le (by exact_mod_cast hm)
  let Y : M F h := ⟨Y₀+z, hmY.add_of_left hzd, by
    rw [natDegree_add_eq_left_of_degree_lt hzd, hdY]⟩
  have hdiff : X.val*Y.val-K₀.val = X.val*z-(K₀.val %ₘ X.val) := by
    change X.val*(Y₀+z)-K₀.val = _
    rw [modByMonic_eq_sub_mul_div]
    dsimp only [Y₀]
    ring
  have hprod : X.val*z ∈ V F (l+m) := by
    have := (mem_box_mul_iff hX.ne_zero m).mpr hz
    rwa [X.property.2] at this
  have hrem : K₀.val %ₘ X.val ∈ V F (l+m) := by
    rw [Polynomial.mem_degreeLT]
    refine (degree_modByMonic_lt _ hX).trans_le ?_
    rw [degree_eq_natDegree hX.ne_zero, X.property.2, Nat.cast_le]
    omega
  refine ⟨⟨Y,?_,?_⟩⟩
  · change I ∣ X.val*(Y₀+z)-K₀.val
    rw [mul_add, hr]
    exact dvd_modByMonic_sub _ _
  · rw [hdiff]
    exact (V F (l+m)).sub_mem hprod hrem

/-- Subtracting one matched product transfers the two exact anchors
back to the same residue and top-digit conditions on the factor. -/
theorem product_anchors_iff_factor_anchors (X : M F l) (K₀ : M F (l+h)) {I : F[X]}
    (Y₀ : ProductAnchoredFactors X K₀ I m) (hIX : IsCoprime I X.val) (Y : M F h) :
    (I ∣ X.val*Y.val-K₀.val ∧ X.val*Y.val-K₀.val ∈ V F (l+m)) ↔
      (I ∣ Y.val-Y₀.val.val ∧ Y.val-Y₀.val.val ∈ V F m) := by
  have hz := Y₀.property
  have hsub : X.val*(Y.val-Y₀.val.val) =
      (X.val*Y.val-K₀.val)-(X.val*Y₀.val.val-K₀.val) := by ring
  have hadd : X.val*Y.val-K₀.val =
      X.val*(Y.val-Y₀.val.val)+(X.val*Y₀.val.val-K₀.val) := by ring
  have hmul : X.val*(Y.val-Y₀.val.val) ∈ V F (l+m) ↔ Y.val-Y₀.val.val ∈ V F m := by
    have := mem_box_mul_iff (y := Y.val-Y₀.val.val) X.property.1.ne_zero m
    rwa [X.property.2] at this
  constructor
  · rintro ⟨hI,hm⟩
    refine ⟨hIX.dvd_of_dvd_mul_left (hsub ▸ dvd_sub hI hz.1), hmul.mp ?_⟩
    rw [hsub]
    exact (V F (l+m)).sub_mem hm hz.2
  · rintro ⟨hI,hm⟩
    rw [hadd]
    exact ⟨dvd_add (dvd_mul_of_dvd_right hI _) hz.1,
      (V F (l+m)).add_mem (hmul.mpr hm) hz.2⟩

/-- The exact unweighted count before the logarithmic and Cartier
tests. This counts a deterministic fibre, not a model for the
distribution of factored or prime inputs inside that fibre. -/
theorem card_product_anchored_factors [Fintype F]
    (X : M F l) (K₀ : M F (l+h)) {I : F[X]} (hI : I.Monic)
    (hIX : IsCoprime I X.val) (hi : I.natDegree ≤ m) (hm : m ≤ h) :
    Nat.card (ProductAnchoredFactors X K₀ I m) = (Fintype.card F)^(m-I.natDegree) := by
  obtain ⟨Y₀⟩ := exists_product_anchored_factor X K₀ hI hIX hi hm
  let e : V F h ≃ M F h := (Polynomial.monicEquivDegreeLT (R := F) h).symm
  let z₀ := e.symm Y₀.val
  have hz₀ : Y₀.val.val = (Polynomial.X : F[X])^h+z₀.val :=
    (congrArg Subtype.val (e.apply_symm_apply Y₀.val)).symm
  have hn : I.natDegree+(m-I.natDegree) ≤ h := by omega
  have hme : I.natDegree+(m-I.natDegree) = m := by omega
  have ea : LiteralCRTBox z₀ I (m-I.natDegree) ≃ ProductAnchoredFactors X K₀ I m := by
    refine e.subtypeEquiv fun z => ?_
    rw [product_anchors_iff_factor_anchors X K₀ Y₀ hIX]
    have hz : (e z).val = (Polynomial.X : F[X])^h+z.val := rfl
    rw [hz, hz₀, show (Polynomial.X : F[X])^h+z.val-((Polynomial.X : F[X])^h+z₀.val)=z.val-z₀.val by ring]
    change _ ∧ _ ∈ V F (I.natDegree+(m-I.natDegree)) ↔ _
    rw [hme]
  rw [← Nat.card_congr ea, ← Nat.card_congr (literalCRTBoxEquiv z₀ I hI.ne_zero hn),
    Nat.card_eq_fintype_card, card_V]

end ProductAnchors

section FinitePole

/-- A polynomial version of the simple-pole residue test for K/B².
For separable B, division by (B′)^2 at B is immaterial to vanishing. -/
def polarTest (B K : F[X]) : F[X] := B.derivative*K.derivative-B.derivative.derivative*K

theorem polarTest_wronskian (B Y : F[X]) :
    polarTest B (wronskian B Y) =
      B * (B.derivative*Y.derivative.derivative-B.derivative.derivative*Y.derivative) := by
  simp only [polarTest, OddTwin.CartierWronskian.wronskian, derivative_sub, derivative_mul]
  ring

private theorem polarTest_sub (B K L : F[X]) :
    polarTest B (K-L) = polarTest B K-polarTest B L := by
  simp only [polarTest, derivative_sub]
  ring

private theorem polarTest_mul_denominator (B Z : F[X]) :
    polarTest B (B*Z) = B.derivative^2 * Z+B*polarTest B Z := by
  simp only [polarTest, derivative_mul]
  ring

/-- Zero finite residues are equivalent to a decomposition into a
Wronskian of a numerator of degree < b plus the polynomial part at
infinity. This uses Bézout/monic remainders rather than partial
fractions over a splitting field. -/
theorem polar_vanishing_iff_bounded_pole_primitive {B K : F[X]} (hB : B.Monic) (hs : B.Separable)
    (hb : 0 < B.natDegree) :
    B ∣ polarTest B K ↔
      ∃ Y ∈ V F B.natDegree, K = wronskian B Y+B^2*(K /ₘ (B^2)) := by
  constructor
  · intro hK
    obtain ⟨r,hr⟩ := exists_affine_source_target hs K 0
    let Y := r %ₘ B
    have hy : Y ∈ V F B.natDegree := by
      rw [Polynomial.mem_degreeLT, ← degree_eq_natDegree hB.ne_zero]
      exact degree_modByMonic_lt _ hB
    have hBY : B ∣ K+B.derivative*Y := by
      rw [← sub_zero (K+B.derivative*Y), hr]
      exact dvd_modByMonic_sub _ _
    have hdiff : B ∣ K-wronskian B Y := by
      rw [show K-wronskian B Y = K+B.derivative*Y-B*Y.derivative by
        rw [OddTwin.CartierWronskian.wronskian]; ring]
      exact dvd_sub hBY (dvd_mul_right _ _)
    obtain ⟨R,hR⟩ := hdiff
    have hpol : B ∣ polarTest B (K-wronskian B Y) := by
      rw [polarTest_sub, polarTest_wronskian]
      exact dvd_sub hK (dvd_mul_right _ _)
    rw [hR, polarTest_mul_denominator] at hpol
    have hd : B ∣ B.derivative^2*R := by
      simpa only [add_sub_cancel_right] using dvd_sub hpol (dvd_mul_right B (polarTest B R))
    obtain ⟨C₀,hC₀⟩ := hs.pow_right.dvd_of_dvd_mul_left hd
    have hKR : K = wronskian B Y+B^2*C₀ := by rw [hC₀] at hR; linear_combination hR
    have hy' : Y ∈ V F (B.natDegree+1) := by
      rw [Polynomial.mem_degreeLT] at hy ⊢
      exact hy.trans (Nat.cast_lt.mpr (by omega))
    have hW := wronskian_mem_strict_box hb (by decide : 0 < (1 : ℕ)) hy'
    have hsmall : (wronskian B Y).degree < (B^2).degree := by
      rw [degree_eq_natDegree (pow_ne_zero _ hB.ne_zero), hB.natDegree_pow]
      simpa only [Polynomial.mem_degreeLT, Nat.add_sub_cancel] using hW
    have hc : K /ₘ B^2 = C₀ := by
      rw [hKR, add_divByMonic, mul_divByMonic_cancel_left _ (hB.pow 2),
        (divByMonic_eq_zero_iff (hB.pow 2)).mpr hsmall, zero_add]
    exact ⟨Y,hy,by rw [hc]; exact hKR⟩
  · rintro ⟨Y, _, h⟩
    have hp : polarTest B (wronskian B Y+B^2*(K /ₘ B^2)) =
        polarTest B (wronskian B Y)+polarTest B (B * (B*(K /ₘ B^2))) := by
      rw [show B^2*(K /ₘ B^2)=B*(B*(K /ₘ B^2)) by ring]
      simp only [polarTest, derivative_add]
      ring
    rw [show polarTest B K = _ from congrArg (polarTest B) h, hp, polarTest_wronskian,
      polarTest_mul_denominator]
    exact dvd_add (dvd_mul_right _ _) (dvd_add ⟨B.derivative^2*(K /ₘ B^2), by ring⟩ (dvd_mul_right _ _))

/-- Given logarithmic derivatives c for X and its dual c* at B,
the finite Cartier restriction on the product is exactly Y'=c*Y
modulo B. -/
theorem polar_product_iff_dual_log_derivative {B X Y c cstar : F[X]} (hs : B.Separable)
    (hX : IsCoprime B X) (hc : B ∣ X.derivative-c*X)
    (hcstar : B ∣ B.derivative*cstar-(B.derivative.derivative-c*B.derivative)) :
    B ∣ polarTest B (X*Y) ↔ B ∣ Y.derivative-cstar*Y := by
  let R := B.derivative*(X.derivative-c*X)*Y +
    (B.derivative*cstar-(B.derivative.derivative-c*B.derivative))*X*Y
  have hr : B ∣ R := dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hcstar _) _)
  have h : polarTest B (X*Y) = (B.derivative*X)*(Y.derivative-cstar*Y)+R := by
    simp only [polarTest, R, derivative_mul]
    ring
  rw [h]
  constructor
  · intro hp
    exact (hs.mul_right hX).dvd_of_dvd_mul_left
      (by simpa only [add_sub_cancel_right] using dvd_sub hp hr)
  · intro hy
    exact dvd_add (dvd_mul_of_dvd_right hy _) hr

/-- The paired residue classes exist for every unit first factor,
and are algebraically determined by the two displayed congruences. -/
theorem exists_dual_log_derivative {B X : F[X]} (hs : B.Separable) (hX : IsCoprime B X) :
    ∃ c cstar : F[X], B ∣ X.derivative-c*X ∧
      B ∣ B.derivative*cstar-(B.derivative.derivative-c*B.derivative) := by
  obtain ⟨c,hc⟩ := exists_affine_source_target hX 0 X.derivative
  obtain ⟨cstar,hcs⟩ := exists_affine_source_target hs 0
    (B.derivative.derivative-c*B.derivative)
  refine ⟨c,cstar,?_,?_⟩
  · have hh := (hc c).mpr (by rw [sub_self]; exact dvd_zero _)
    rw [zero_add, mul_comm X c, ← neg_sub, dvd_neg] at hh
    exact hh
  · have hh := (hcs cstar).mpr (by rw [sub_self]; exact dvd_zero _)
    rwa [zero_add] at hh

/-- A derivative-zero short modulus can be removed from the
homogeneous logarithmic derivative condition. -/
theorem log_derivative_on_anchored_difference {B I c Y₀ Z : F[X]}
    (hBI : IsCoprime B I) (hI : I.derivative = 0) (hY₀ : B ∣ Y₀.derivative-c*Y₀) :
    B ∣ (Y₀+I*Z).derivative-c*(Y₀+I*Z) ↔ B ∣ Z.derivative-c*Z := by
  rw [show (Y₀+I*Z).derivative-c*(Y₀+I*Z) =
    I*(Z.derivative-c*Z)+(Y₀.derivative-c*Y₀) by
      simp only [derivative_add, derivative_mul, hI, zero_mul]; ring]
  constructor
  · intro h
    exact hBI.dvd_of_dvd_mul_left
      (by simpa only [add_sub_cancel_right] using dvd_sub h hY₀)
  · intro h
    exact dvd_add (dvd_mul_of_dvd_right h _) hY₀

section Exact

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p] [Fintype F]

/-- Complete exact Cartier test: finite logarithmic-residue vanishing
and polynomial-part integrability are logically separate. -/
theorem cartierExact_iff_polar_and_polynomial {B K : F[X]} (hB : B.Monic) (hs : B.Separable)
    (hb : 0 < B.natDegree) :
    CartierExact p B K ↔ B ∣ polarTest B K ∧ cartier (p := p) (incl (K /ₘ B^2)) = 0 := by
  have he (Y : F[X]) (hy : K = wronskian B Y+B^2*(K /ₘ B^2)) :
      CartierExact p B K ↔ cartier (p := p) (incl (K /ₘ B^2)) = 0 := by
    let A := K /ₘ B^2
    have h : incl K/(incl B)^2 = incl (wronskian B Y)/(incl B)^2+incl A := by
      conv_lhs => rw [hy]
      rw [map_add, add_div, map_mul, map_pow]
      field_simp [RatFunc.algebraMap_ne_zero hB.ne_zero]
      rfl
    have hw : cartier (p := p) (incl (wronskian B Y)/(incl B)^2) = 0 :=
      CartierExactSourceSlice.wronskian_cartier_exact B Y
    unfold CartierExact
    rw [h, cartier_add, hw, zero_add]
  constructor
  · intro hK
    have hd : 0 < K.natDegree+2 := by omega
    have hbK : K ∈ V F (2*B.natDegree+(K.natDegree+2)-1) := by
      apply Polynomial.mem_degreeLT.mpr
      exact (degree_le_of_natDegree_le le_rfl).trans_lt (by exact_mod_cast (show
        K.natDegree < 2*B.natDegree+(K.natDegree+2)-1 by omega))
    obtain ⟨Y,_,hY⟩ := (CartierExactSourceSlice.wronskian_image_iff_strict_cartier_slice
      (p := p) hB hs hb hd).mpr ⟨hbK,hK⟩
    have hp : B ∣ polarTest B K := by rw [← hY, polarTest_wronskian]; exact dvd_mul_right _ _
    obtain ⟨Z,_,hZ⟩ := (polar_vanishing_iff_bounded_pole_primitive hB hs hb).mp hp
    exact ⟨hp,(he Z hZ).mp hK⟩
  · rintro ⟨hp,hP⟩
    obtain ⟨Z,_,hZ⟩ := (polar_vanishing_iff_bounded_pole_primitive hB hs hb).mp hp
    exact (he Z hZ).mpr hP

/-- For actual products, after selecting the logarithmic-derivative
class of X, the remaining exact source condition is the dual
logarithmic constraint on Y and a polynomial Cartier equation. -/
theorem cartierExact_product_iff_dual_and_infinity {B X Y c cstar : F[X]}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hX : IsCoprime B X)
    (hc : B ∣ X.derivative-c*X)
    (hcs : B ∣ B.derivative*cstar-(B.derivative.derivative-c*B.derivative)) :
    CartierExact p B (X*Y) ↔ B ∣ Y.derivative-cstar*Y ∧
      cartier (p := p) (incl ((X*Y) /ₘ B^2)) = 0 := by
  rw [cartierExact_iff_polar_and_polynomial hB hs hb, polar_product_iff_dual_log_derivative hs hX hc hcs]

end Exact

end FinitePole

end OddTwin.CartierFactoredAnchors
