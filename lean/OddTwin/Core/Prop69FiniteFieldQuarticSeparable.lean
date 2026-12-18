module
public import OddTwin.Core.Prop69FiniteFieldQuarticCoincidence
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
open Polynomial
open OddTwin.Prop69FiniteFieldOffDiagonalReduction OddTwin.Prop69FiniteFieldQuarticCoincidence

namespace OddTwin.Prop69FiniteFieldQuarticSeparable

variable {K : Type*} [Field K]

noncomputable def shiftedQuadratic (b c : K) : K[X] := (X-C c)^2-C b

noncomputable def pairedPolynomial (r s : K) : K[X] :=
  shiftedQuadratic (4*(shiftEval s/(s-r))) 0 *
    shiftedQuadratic (4*(shiftEval r/(r-s))) (3*(r+s))

theorem shiftedQuadratic_separable (h₂ : (2:K) ≠ 0) {b : K} (hb : b ≠ 0) (c : K) :
    (shiftedQuadratic b c).Separable := by
  rw [separable_def]
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).mpr
  have hd : derivative (shiftedQuadratic b c) = C 2*(X-C c) := by
    simp [shiftedQuadratic, derivative_pow, mul_comm]
  intro u
  rw [hd]
  by_cases hu : u = algebraMap K (AlgebraicClosure K) c
  · left
    simpa [shiftedQuadratic,hu] using hb
  · right
    have h2 : algebraMap K (AlgebraicClosure K) 2 ≠ 0 :=
      (_root_.map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr h₂
    simpa [map_mul, map_sub] using mul_ne_zero h2 (sub_ne_zero.mpr hu)

theorem shifted_pair_coprime (h₂ : (2:K) ≠ 0) {a b c : K} (hc : c ≠ 0)
    (hD : (c^2+a-b)^2 ≠ 4*c^2*a) :
    IsCoprime (shiftedQuadratic a 0) (shiftedQuadratic b c) := by
  let E := AlgebraicClosure K
  let f := algebraMap K E
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K E _ _).mpr
  intro u
  by_contra! h
  have ha : u^2 = f a := by
    apply sub_eq_zero.mp
    simpa [shiftedQuadratic,f] using h.1
  have hb : (f c-u)^2 = f b := by
    have he : (u-f c)^2-f b = 0 := by simpa [shiftedQuadratic,f] using h.2
    linear_combination he
  have h' := (common_quadratic_root ((_root_.map_ne_zero f).mpr h₂) (f a) (f b) (f c)).1 ⟨u,ha,hb⟩
  rcases h' with ⟨hz,_,_⟩ | ⟨_,hD'⟩
  · exact ((_root_.map_ne_zero f).mpr hc) hz
  · apply hD
    apply f.injective
    simpa only [map_pow,map_add,map_sub,map_mul,map_ofNat] using hD'

theorem pairedPolynomial_eval (r s u : K) :
    (pairedPolynomial r s).eval u = pairedQuartic r s u := by
  simp [pairedPolynomial,shiftedQuadratic,pairedQuartic]
  ring_nf
  simp

/-- The actual generic quartic is separable. The common-root exclusion
is checked over the algebraic closure in the coprimality proof. -/
theorem pairedPolynomial_separable (h₂ : (2:K) ≠ 0) {r s : K}
    (hrs : r ≠ s) (hr : shiftEval r ≠ 0) (hs : shiftEval s ≠ 0)
    (hc : 3*(r+s) ≠ 0) (hobs : coincidenceObstruction r s ≠ 0) :
    (pairedPolynomial r s).Separable := by
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K)=2*2 by norm_num]
    exact mul_ne_zero h₂ h₂
  have hD : ((3*(r+s))^2+4*(shiftEval s/(s-r))-4*(shiftEval r/(r-s)))^2 ≠
      4*(3*(r+s))^2*(4*(shiftEval s/(s-r))) := by
    intro h
    apply hobs
    apply (off_common_root_nonzero_center h₂ hrs hc).1
    exact (common_quadratic_root h₂ _ _ _).2 (Or.inr ⟨hc,h⟩)
  unfold pairedPolynomial
  exact (shiftedQuadratic_separable h₂
    (mul_ne_zero h4 (div_ne_zero hs (sub_ne_zero.mpr hrs.symm))) _).mul
      (shiftedQuadratic_separable h₂
        (mul_ne_zero h4 (div_ne_zero hr (sub_ne_zero.mpr hrs))) _)
      (shifted_pair_coprime h₂ hc hD)

theorem pairedPolynomial_geometricallySeparable (h₂ : (2:K) ≠ 0) {r s : K}
    (hrs : r ≠ s) (hr : shiftEval r ≠ 0) (hs : shiftEval s ≠ 0)
    (hc : 3*(r+s) ≠ 0) (hobs : coincidenceObstruction r s ≠ 0) :
    ((pairedPolynomial r s).map (algebraMap K (AlgebraicClosure K))).Separable :=
  (pairedPolynomial_separable h₂ hrs hr hs hc hobs).map

open OddTwin.Prop69FiniteFieldMidpoint OddTwin.Prop69FiniteFieldQuarticPairing

/-- Actual affine rational-point count on the double cover y²=P(x). -/
theorem paired_affine_count [Fintype K] [DecidableEq K] (h₂ : ringChar K ≠ 2)
    (r s : K) :
    ((squareFamily K (fun u => (pairedPolynomial r s).eval u)).ncard : ℤ) =
      (Fintype.card K : ℤ) + pairWeight r s := by
  simp_rw [pairedPolynomial_eval]
  rw [squareFamily_count h₂]
  simp [pairWeight]

/-- Reciprocal equation in the second affine chart, with t=1/x and
z=y/x². Its t=0 slice is z²=1. -/
def reciprocalQuartic (a b c t : K) : K :=
  (1-a*t^2)*((c*t-1)^2-b*t^2)

theorem quartic_chart_transition (a b c x y : K) (hx : x ≠ 0)
    (hy : y^2 = (x^2-a)*((c-x)^2-b)) :
    (y/x^2)^2 = reciprocalQuartic a b c x⁻¹ := by
  unfold reciprocalQuartic
  rw [div_pow,hy]
  field_simp

theorem reciprocal_infinity_points (a b c z : K) :
    z^2 = reciprocalQuartic a b c 0 ↔ z=1 ∨ z= -1 := by
  simp [reciprocalQuartic,sq_eq_one_iff]

end OddTwin.Prop69FiniteFieldQuarticSeparable
