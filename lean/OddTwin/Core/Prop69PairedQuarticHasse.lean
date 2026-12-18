module
public import OddTwin.Core.Prop69QuarticWeierstrassSeparable
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse

@[expose] public section
open Polynomial
open OddTwin.Prop69QuarticWeierstrassSeparable OddTwin.Prop69QuarticWeierstrassChart
open OddTwin.Prop69FiniteFieldOffDiagonalReduction OddTwin.Prop69FiniteFieldQuarticPairing
open OddTwin.Prop69FiniteFieldQuarticCoincidence

namespace OddTwin.Prop69PairedQuarticHasse
variable {K : Type*} [Field K]

def pairCurve (r s : K) : WeierstrassCurve K :=
  WeierstrassCurve.ofCubic (cubicA (qa r s) (qb r s))
    (cubicB (qa r s) (qb r s) (qc r s) (qd r s))
    (cubicC (qa r s) (qb r s) (qc r s))

theorem vendor_cubic_eq (a b c d : K) :
    WeierstrassCurve.cubicPoly (cubicA a b) (cubicB a b c d) (cubicC a b c) =
      cubicPoly a b c d := by
  unfold WeierstrassCurve.cubicPoly cubicPoly
  ring

theorem vendor_delta_ne_zero (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) {α β γ : K}
    (h : (WeierstrassCurve.cubicPoly α β γ).Separable) :
    (WeierstrassCurve.ofCubic α β γ).Δ ≠ 0 := by
  let P := WeierstrassCurve.cubicPoly α β γ
  have hm : P.Monic := WeierstrassCurve.monic_cubicPoly _ _ _
  have hd : P.natDegree = 3 := WeierstrassCurve.natDegree_cubicPoly _ _ _
  have hdeg : P.degree = 3 := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    rfl
  have hr : P.resultant P.derivative ≠ 0 := resultant_ne_zero _ _ h
  have hD := resultant_deriv (f := P) (by rw [hdeg]; decide)
  have hder : P.derivative.natDegree = 2 := by
    have he : P.derivative = C (3:K)*X^2+C (2*α)*X+C β := by
      simp [P,WeierstrassCurve.cubicPoly,derivative_pow, map_ofNat, map_mul]
      ring
    rw [he]
    compute_degree!
  have hd' : P.natDegree-1 = P.derivative.natDegree := by rw [hd,hder]
  rw [hd',hm.leadingCoeff,mul_one] at hD
  have hn : P.discr ≠ 0 := by
    intro hz
    apply hr
    rw [hD,hz,mul_zero]
  have he : (WeierstrassCurve.ofCubic α β γ).Δ = 16*P.discr := by
    rw [discr_of_degree_eq_three hdeg]
    simp [P,WeierstrassCurve.cubicPoly,WeierstrassCurve.Δ,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [he,show (16:K)=(2:K)^4 by norm_num]
  exact mul_ne_zero (pow_ne_zero _ h₂) hn

theorem pairCurve_delta_ne_zero (h₂ : (2:K) ≠ 0) {r s : K}
    (hrs : r ≠ s) (hr : shiftEval r ≠ 0) (hs : shiftEval s ≠ 0)
    (hc : 3*(r+s) ≠ 0) (hobs : coincidenceObstruction r s ≠ 0) :
    (pairCurve r s).Δ ≠ 0 := by
  unfold pairCurve
  apply vendor_delta_ne_zero h₂ (fun hz => hc (by rw [hz,zero_mul]))
  rw [vendor_cubic_eq]
  exact paired_cubic_separable h₂ hrs hr hs hc hobs

/-- The actual projective Weierstrass point discrepancy is exactly
the original quartic character sum plus one. -/
theorem pairCurve_discrepancy [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) {r s : K}
    (hrs : r ≠ s) (hr : shiftEval r ≠ 0) (hs : shiftEval s ≠ 0)
    (hc : 3*(r+s) ≠ 0) (hobs : coincidenceObstruction r s ≠ 0) :
    (Nat.card (pairCurve r s).toAffine.Point : ℤ) - (Fintype.card K+1 : ℤ) =
      pairWeight r s + 1 := by
  let W := pairCurve r s
  have hΔ : W.Δ ≠ 0 := pairCurve_delta_ne_zero (Ring.two_ne_zero h₂) hrs hr hs hc hobs
  let e : {p : K × K // W.toAffine.Equation p.1 p.2} ≃
      cubic (qa r s) (qb r s) (qc r s) (qd r s) :=
    Equiv.subtypeEquivRight fun p => by
      rw [WeierstrassCurve.Affine.equation_iff]
      have he := eval_cubicPoly (Ring.two_ne_zero h₂) (qa r s) (qb r s) (qc r s) (qd r s) p.1
      have he' := WeierstrassCurve.eval_cubicPoly (cubicA (qa r s) (qb r s))
        (cubicB (qa r s) (qb r s) (qc r s) (qd r s))
        (cubicC (qa r s) (qb r s) (qc r s)) p.1
      rw [vendor_cubic_eq] at he'
      simp only [W,pairCurve,WeierstrassCurve.ofCubic_a₁,WeierstrassCurve.ofCubic_a₃,
        zero_mul,add_zero]
      change p.2^2 = p.1^3+cubicA (qa r s) (qb r s)*p.1^2+
        cubicB (qa r s) (qb r s) (qc r s) (qd r s)*p.1+cubicC (qa r s) (qb r s) (qc r s) ↔ _
      rw [← he',he]
      rfl
  change (Nat.card W.toAffine.Point : ℤ) - (Fintype.card K+1 : ℤ) = _
  rw [W.toAffine.natCard_point_eq_one_add_equation hΔ,Nat.card_congr e,Nat.cast_add,Nat.cast_one,
    paired_cubic_affine_count h₂ hrs hs hc]
  ring

theorem pairWeight_hasse [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) {r s : K}
    (hrs : r ≠ s) (hr : shiftEval r ≠ 0) (hs : shiftEval s ≠ 0)
    (hc : 3*(r+s) ≠ 0) (hobs : coincidenceObstruction r s ≠ 0) :
    (pairWeight r s + 1)^2 ≤ 4*(Fintype.card K : ℤ) := by
  let W := pairCurve r s
  have hΔ : W.Δ ≠ 0 := pairCurve_delta_ne_zero (Ring.two_ne_zero h₂) hrs hr hs hc hobs
  let _ : W.IsElliptic := ⟨hΔ.isUnit⟩
  rw [← pairCurve_discrepancy h₂ hrs hr hs hc hobs]
  exact WeierstrassCurve.hasse_bound h₂ W

end OddTwin.Prop69PairedQuarticHasse
