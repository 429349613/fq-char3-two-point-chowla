module

public import OddTwin.Core.Prop69PairedQuarticHasse
public import OddTwin.Certs.EmpiricalConditionalCoordinateEnergy
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Generic *split* quartic character sums, using the existing Hasse
bound once. Inversion about a genuine root converts to a monic split
cubic; the single special character value contributes the offset +1. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.SplitQuarticTransfer

open Polynomial Finset
open OddTwin.Prop69FiniteFieldMidpoint
open scoped BigOperators Classical

noncomputable section
variable {F : Type*} [Field F]

def splitQuartic (a b c d x : F) : F := (x-a)*(x-b)*(x-c)*(x-d)

def splitCubic (r s t x : F) : F := (x+r)*(x+s)*(x+t)

def splitCurve (r s t : F) : WeierstrassCurve F :=
  WeierstrassCurve.ofCubic (r+s+t) (r*s+r*t+s*t) (r*s*t)

theorem split_curve_delta (r s t : F) :
    (splitCurve r s t).Δ = 16*(r-s)^2*(r-t)^2*(s-t)^2 := by
  simp only [splitCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,WeierstrassCurve.ofCubic_a₁,
    WeierstrassCurve.ofCubic_a₂,WeierstrassCurve.ofCubic_a₃,WeierstrassCurve.ofCubic_a₄,
    WeierstrassCurve.ofCubic_a₆]
  ring

theorem split_curve_delta_ne_zero (h₂ : ringChar F≠2) (r s t : F)
    (hrs : r≠s) (hrt : r≠t) (hst : s≠t) : (splitCurve r s t).Δ≠0 := by
  rw [split_curve_delta,show (16:F)=(2:F)^4 by norm_num]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Ring.two_ne_zero h₂))
    (pow_ne_zero _ (sub_ne_zero.2 hrs))) (pow_ne_zero _ (sub_ne_zero.2 hrt)))
    (pow_ne_zero _ (sub_ne_zero.2 hst))

private theorem cubic_equation_iff (r s t x y : F) :
    (splitCurve r s t).toAffine.Equation x y ↔ y^2=splitCubic r s t x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [splitCurve,WeierstrassCurve.ofCubic_a₁,WeierstrassCurve.ofCubic_a₃,
    zero_mul,add_zero]
  change y^2=x^3+(r+s+t)*x^2+(r*s+r*t+s*t)*x+(r*s*t) ↔ _
  rw [show x^3+(r+s+t)*x^2+(r*s+r*t+s*t)*x+(r*s*t)=splitCubic r s t x by
    unfold splitCubic
    ring]

variable [Fintype F]

/-- The vendor Hasse discrepancy is exactly the cubic quadratic-character
sum, with the single point at infinity accounted for. -/
theorem split_cubic_hasse (h₂ : ringChar F≠2) (r s t : F)
    (hrs : r≠s) (hrt : r≠t) (hst : s≠t) :
    (∑ x : F,quadraticChar F (splitCubic r s t x))^2≤4*(Fintype.card F:ℤ) := by
  let W := splitCurve r s t
  have hΔ : W.Δ≠0 := split_curve_delta_ne_zero h₂ r s t hrs hrt hst
  let _ : W.IsElliptic := ⟨hΔ.isUnit⟩
  let e : {p : F×F // W.toAffine.Equation p.1 p.2} ≃
      ↥(squareFamily F (splitCubic r s t)) :=
    (Equiv.prodComm F F).subtypeEquiv (fun p=>cubic_equation_iff r s t p.1 p.2)
  have hd : (Nat.card W.toAffine.Point:ℤ)-((Fintype.card F+1:ℕ):ℤ)=
     ∑ x : F,quadraticChar F (splitCubic r s t x) := by
    rw [W.toAffine.natCard_point_eq_one_add_equation hΔ,Nat.card_congr e,Nat.card_coe_set_eq]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [squareFamily_count h₂]
    ring
  rw [← hd]
  exact WeierstrassCurve.hasse_bound h₂ W

def cubicAfterInversion (a b c d u : F) : F :=
  (1+(a-b)*u)*(1+(a-c)*u)*(1+(a-d)*u)

def inversionScale (a b c d : F) : F := (a-b)*(a-c)*(a-d)

def inversionRoots (a b c d : F) : F×F×F :=
  ((a-c)*(a-d), (a-b)*(a-d), (a-b)*(a-c))

omit [Fintype F] in
theorem inversion_coordinates_identity (a b c d u : F) (hu : u≠0) :
    u^4*splitQuartic a b c d (a+u⁻¹)=cubicAfterInversion a b c d u := by
  unfold splitQuartic cubicAfterInversion
  field_simp [hu]; ring

omit [Fintype F] in
theorem split_cubic_scale_identity (a b c d u : F) :
    splitCubic (inversionRoots a b c d).1 (inversionRoots a b c d).2.1
      (inversionRoots a b c d).2.2 (inversionScale a b c d*u) =
        (inversionScale a b c d)^2*cubicAfterInversion a b c d u := by
  unfold splitCubic inversionRoots inversionScale cubicAfterInversion
  ring

omit [Fintype F] in
theorem inversion_roots_distinct (a b c d : F)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    (inversionRoots a b c d).1≠(inversionRoots a b c d).2.1 ∧
      (inversionRoots a b c d).1≠(inversionRoots a b c d).2.2 ∧
      (inversionRoots a b c d).2.1≠(inversionRoots a b c d).2.2 := by
  change (a-c)*(a-d)≠(a-b)*(a-d) ∧ (a-c)*(a-d)≠(a-b)*(a-c) ∧
    (a-b)*(a-d)≠(a-b)*(a-c)
  constructor
  · intro h
    exact hbc (by linear_combination mul_right_cancel₀ (sub_ne_zero.2 had) h)
  constructor
  · intro h
    rw [mul_comm (a-b)] at h
    exact hbd (by linear_combination mul_left_cancel₀ (sub_ne_zero.2 hac) h)
  · intro h
    exact hcd (by linear_combination mul_left_cancel₀ (sub_ne_zero.2 hab) h)

private theorem coeff_inv_char (a b c d u : F) (hu : u≠0) :
    quadraticChar F (splitQuartic a b c d (a+u⁻¹)) =
      quadraticChar F (cubicAfterInversion a b c d u) := by
  have h := congrArg (quadraticChar F) (inversion_coordinates_identity a b c d u hu)
  rw [map_mul,show u^4=(u^2)^2 by ring,quadraticChar_sq_one' (pow_ne_zero _ hu),one_mul] at h
  exact h

/-- Exact shift of the quartic character sum by one. The lost root
x=a contributes 0; the new reciprocal coordinate u=0 contributes 1. -/
theorem split_quartic_sum_add_one (a b c d : F) (hab : a≠b) (hac : a≠c) (had : a≠d) :
    (∑ x : F,quadraticChar F (splitQuartic a b c d x))+1 =
      ∑ u : F,quadraticChar F (splitCubic (inversionRoots a b c d).1
        (inversionRoots a b c d).2.1 (inversionRoots a b c d).2.2 u) := by
  let e : F ≃ F := ({toFun:=Inv.inv,invFun:=Inv.inv,left_inv:=inv_inv,right_inv:=inv_inv} : F ≃ F).trans
    (Equiv.addLeft a)
  let L := inversionScale a b c d
  let f (x : F) := quadraticChar F (splitQuartic a b c d x)
  let q (u : F) := quadraticChar F (cubicAfterInversion a b c d u)
  let g (u : F) := quadraticChar F (splitCubic (inversionRoots a b c d).1
    (inversionRoots a b c d).2.1 (inversionRoots a b c d).2.2 u)
  have hL : L≠0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hac)) (sub_ne_zero.2 had)
  have h0 : f (e 0)=0 := by simp [e,f,splitQuartic]
  have hq0 : q 0=1 := by simp [q,cubicAfterInversion]
  have hf (u : F) (hu : u∈(univ : Finset F).erase 0) : f (e u)=q u :=
    coeff_inv_char a b c d u (mem_erase.1 hu).1
  have hg (u : F) : g (L*u)=q u := by
    change quadraticChar F (splitCubic _ _ _ (inversionScale a b c d*u))=
      quadraticChar F (cubicAfterInversion a b c d u)
    rw [split_cubic_scale_identity,map_mul,quadraticChar_sq_one' hL,one_mul]
  change (∑ x : F,f x)+1=∑ u : F,g u
  calc
    _ = (∑ u : F,f (e u))+1 := by rw [e.sum_comp]
    _ = (∑ u∈(univ : Finset F).erase 0,q u)+1 := by
      rw [← sum_erase_add _ _ (mem_univ (0:F)),h0,add_zero,sum_congr rfl hf]
    _ = ∑ u : F,q u := by rw [← sum_erase_add _ _ (mem_univ (0:F)),hq0]
    _ = ∑ u : F,g (L*u) := sum_congr rfl (fun u _=>(hg u).symm)
    _ = _ := Equiv.sum_comp (Equiv.mulLeft₀ L hL) g

theorem split_quartic_hasse (h₂ : ringChar F≠2) (a b c d : F)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    ((∑ x : F,quadraticChar F (splitQuartic a b c d x))+1)^2≤4*(Fintype.card F:ℤ) := by
  obtain ⟨h₁,h₂',h₃⟩ := inversion_roots_distinct a b c d hab hac had hbc hbd hcd
  rw [split_quartic_sum_add_one a b c d hab hac had]
  exact split_cubic_hasse h₂ _ _ _ h₁ h₂' h₃

theorem split_quartic_abs_hasse (h₂ : ringChar F≠2) (a b c d : F)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    |∑ x : F,(quadraticChar F (splitQuartic a b c d x):ℝ)|≤
      2*Real.sqrt (Fintype.card F:ℝ)+1 := by
  let S := ∑ x : F,(quadraticChar F (splitQuartic a b c d x):ℝ)
  let q := (Fintype.card F:ℝ)
  have hq : 0≤q := by positivity
  have hsq : (S+1)^2≤4*q := by
    dsimp only [S,q]
    exact_mod_cast split_quartic_hasse h₂ a b c d hab hac had hbc hbd hcd
  have hA : |S+1|≤2*Real.sqrt q := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
    rw [sq_abs,mul_pow,Real.sq_sqrt hq]
    norm_num
    linarith only [hsq]
  change |S|≤2*Real.sqrt q+1
  calc
    _ = |(S+1)+(-1)| := by ring_nf
    _ ≤ |S+1|+|-1| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg,abs_one]; linarith only [hA]

open OddTwin.Certs.Quadrature.OrderedUnion.Empirical.ConditionalCoordinateEnergy

/-- For paired linear signs, all admissible noncollision shifts now
have the unconditional Hasse upper on the genuine autocorrelation. -/
theorem paired_autocorrelation_hasse (h₂ : ringChar F≠2) (a b t : F) (hab : a≠b)
    (ht : t∉badPairedShift a b) :
    |∑ x : F,(quadraticChar F (pairedAutoPolynomial a b t x):ℝ)|≤
      2*Real.sqrt (Fintype.card F:ℝ)+1 := by
  have hi := paired_autocorrelation_distinct_roots a b t hab ht
  have hdist (i j : Fin 4) (hij : i≠j) :
      (![a,b,a-t,b-t] : Fin 4→F) i≠(![a,b,a-t,b-t] : Fin 4→F) j :=
    fun h=>hij (hi h)
  have h02 : a≠a-t := hdist 0 2 (by decide)
  have h03 : a≠b-t := hdist 0 3 (by decide)
  have h12 : b≠a-t := hdist 1 2 (by decide)
  have h13 : b≠b-t := hdist 1 3 (by decide)
  have h23 : a-t≠b-t := hdist 2 3 (by decide)
  have he (x : F) : pairedAutoPolynomial a b t x=splitQuartic a b (a-t) (b-t) x := by
    unfold pairedAutoPolynomial splitQuartic
    ring
  simp_rw [he]
  exact split_quartic_abs_hasse h₂ a b (a-t) (b-t) hab h02 h03 h12 h13 h23

variable {H P : Type*} [Fintype H] [AddGroup P] [Fintype P]

theorem paired_quadratic_coordinate_energy_hasse (h₂ : ringChar F≠2)
    (e : H×P ≃ F) (φ : P→+F) (hφ : Function.Injective φ)
    (hstep : ∀ j p w,e (j,p+w)=e (j,p)+φ w)
    (a b : F) (hab : a≠b) :
    (∑ j : H,(coordinateMean e (pairedQuadratic a b) j)^2)/(Fintype.card H:ℝ) ≤
      3/(Fintype.card P:ℝ)+(2*Real.sqrt (Fintype.card F:ℝ)+1)/(Fintype.card F:ℝ) :=
  paired_quadratic_coordinate_energy_upper e φ hφ hstep a b _ (by positivity)
    (fun t ht=>(le_abs_self _).trans (paired_autocorrelation_hasse h₂ a b t hab ht))

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.SplitQuarticTransfer

