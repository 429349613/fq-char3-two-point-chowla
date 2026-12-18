module
public import OddTwin.Core.Prop69QuarticWeierstrassChart
public import OddTwin.Core.Prop69FiniteFieldQuarticSeparable

@[expose] public section
open Polynomial
open OddTwin.Prop69QuarticWeierstrassChart
namespace OddTwin.Prop69QuarticWeierstrassSeparable

variable {K : Type*} [Field K]

noncomputable def quarticPoly (a b c d : K) : K[X] :=
  X^4+C a*X^3+C b*X^2+C c*X+C d

def cubicA (a b : K) := -2*shift a b+a^2/4
def cubicB (a b c d : K) := (shift a b)^2-4*d+a*lin a b c 0
def cubicC (a b c : K) := (lin a b c 0)^2

noncomputable def cubicPoly (a b c d : K) : K[X] :=
  X^3+C (cubicA a b)*X^2+C (cubicB a b c d)*X+C (cubicC a b c)

theorem eval_cubicPoly (h₂ : (2:K) ≠ 0) (a b c d u : K) :
    (cubicPoly a b c d).eval u = u*(u-shift a b)^2-4*d*u+(lin a b c u)^2 := by
  have h₄ : (4:K) ≠ 0 := by rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
  simp [cubicPoly,cubicA,cubicB,cubicC,lin]
  field_simp [h₂,h₄]
  ring

theorem eval_derivative_cubicPoly (h₂ : (2:K) ≠ 0) (a b c d u : K) :
    (derivative (cubicPoly a b c d)).eval u =
      a*lin a b c u-4*con a b d u+2*u*(u-shift a b) := by
  have h₄ : (4:K) ≠ 0 := by rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
  simp [cubicPoly,cubicA,cubicB,cubicC,lin,con,derivative_pow]
  field_simp [h₂,h₄]
  ring

/-- A common root of the cubic and its derivative gives a common root
of the original quartic and its derivative, over the same field. -/
theorem cubic_double_root_lifts (h₂ : (2:K) ≠ 0) {a b c d u : K}
    (hnd : lin a b c 0 ≠ 0 ∨ con a b d 0 ≠ 0)
    (h : (cubicPoly a b c d).eval u=0)
    (hd : (derivative (cubicPoly a b c d)).eval u=0) :
    ∃ x : K, (quarticPoly a b c d).eval x=0 ∧ (derivative (quarticPoly a b c d)).eval x=0 := by
  have h₄ : (4:K) ≠ 0 := by rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
  rw [eval_cubicPoly h₂] at h
  rw [eval_derivative_cubicPoly h₂] at hd
  by_cases hu : u=0
  · have hl : lin a b c 0=0 := by
      simpa [hu,sq_eq_zero_iff] using h
    have he : con a b d 0=0 := by
      simp only [hu,hl,mul_zero,zero_sub,zero_mul,add_zero] at hd
      exact (mul_eq_zero.mp (neg_eq_zero.mp hd)).resolve_left h₄
    exact (hnd.elim (fun hn => hn hl) (fun hn => hn he)).elim
  · let x := -lin a b c u/(2*u)
    let y := (u-shift a b)/2-x^2-a*x/2
    have hx : 2*u*x = -lin a b c u := by
      rw [mul_comm]; exact div_mul_cancel₀ _ (mul_ne_zero h₂ hu)
    have hE : con a b d u = u*x^2 := by
      apply mul_left_cancel₀ (mul_ne_zero h₄ hu)
      have hh : 4*u*con a b d u = (lin a b c u)^2 := by
        unfold con
        field_simp [h₄]
        linear_combination -h
      rw [hh]
      linear_combination -(2*u*x-lin a b c u)*hx
    have hy : y=0 := by
      apply mul_left_cancel₀ (mul_ne_zero h₄ hu)
      rw [mul_zero]
      unfold y
      field_simp [h₂]
      linear_combination 2*hd-2*a*hx+8*hE
    have hU : chartU a b (x,y)=u := by
      dsimp [chartU,y]
      field_simp
      ring
    refine ⟨x,?_,?_⟩
    · have he := quartic_equation h₂ a b c d x y
      dsimp only at he
      rw [hU,hE,hy] at he
      simp [quarticPoly]
      linear_combination -he+x*hx
    · have hu' : u = 2*x^2+a*x+shift a b := by
        rw [← hU,hy]
        dsimp [chartU]
        field_simp
        ring
      have hv : 2*u*x+lin a b c u=0 := by rw [hx,neg_add_cancel]
      rw [hu'] at hv
      clear_value x
      simp [quarticPoly,derivative_pow]
      unfold lin shift at hv
      linear_combination (norm := (field_simp [h₂,h₄]; ring)) hv

theorem cubicPoly_separable (h₂ : (2:K) ≠ 0) {a b c d : K}
    (hnd : lin a b c 0 ≠ 0 ∨ con a b d 0 ≠ 0)
    (hQ : (quarticPoly a b c d).Separable) :
    (cubicPoly a b c d).Separable := by
  let E := AlgebraicClosure K
  let f := algebraMap K E
  have h2E : (2:E) ≠ 0 := by simpa only [map_ofNat] using (_root_.map_ne_zero f).mpr h₂
  have hndE : lin (f a) (f b) (f c) 0 ≠ 0 ∨ con (f a) (f b) (f d) 0 ≠ 0 := by
    simpa only [lin,con,shift, map_sub,map_mul,map_div₀,map_pow,map_zero,map_ofNat, map_add]
      using hnd.imp (fun h => (_root_.map_ne_zero f).mpr h)
        (fun h => (_root_.map_ne_zero f).mpr h)
  have hp : (quarticPoly a b c d).map f = quarticPoly (f a) (f b) (f c) (f d) := by
    simp [quarticPoly]
  have hq : (cubicPoly a b c d).map f = cubicPoly (f a) (f b) (f c) (f d) := by
    simp [cubicPoly,cubicA,cubicB,cubicC,lin,shift,map_div₀,map_ofNat]
  have hs : (quarticPoly (f a) (f b) (f c) (f d)).Separable := hp ▸ hQ.map
  rw [← separable_map f,hq,separable_def]
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed E E]
  intro u
  by_contra! hu
  have hu₁ : (cubicPoly (f a) (f b) (f c) (f d)).eval u=0 := by simpa using hu.1
  have hu₂ : (derivative (cubicPoly (f a) (f b) (f c) (f d))).eval u=0 := by simpa using hu.2
  obtain ⟨x,hx,hx'⟩ := cubic_double_root_lifts h2E hndE hu₁ hu₂
  have hc := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed E E _ _).1 hs x
  exact hc.elim (fun h => h (by simpa using hx)) (fun h => h (by simpa using hx'))

open OddTwin.Prop69FiniteFieldOffDiagonalReduction OddTwin.Prop69FiniteFieldQuarticPairing
open OddTwin.Prop69FiniteFieldQuarticSeparable OddTwin.Prop69FiniteFieldMidpoint
open OddTwin.Prop69FiniteFieldQuarticCoincidence

def pairA (r s : K) := 4*(shiftEval s/(s-r))
def pairB (r s : K) := 4*(shiftEval r/(r-s))
def pairCenter (r s : K) := 3*(r+s)

def qa (r s : K) := -2*pairCenter r s
def qb (r s : K) := (pairCenter r s)^2-pairB r s-pairA r s
def qc (r s : K) := 2*pairA r s*pairCenter r s
def qd (r s : K) := -pairA r s*((pairCenter r s)^2-pairB r s)

theorem quarticPoly_pair (r s : K) :
    quarticPoly (qa r s) (qb r s) (qc r s) (qd r s) = pairedPolynomial r s := by
  simp [quarticPoly,pairedPolynomial,shiftedQuadratic,qa,qb,qc,qd,pairA,pairB,pairCenter,map_ofNat]
  ring

theorem pair_not_square_degenerate (h₂ : (2:K) ≠ 0) {r s : K}
    (hrs : r ≠ s) (hs : shiftEval s ≠ 0) (hc : pairCenter r s ≠ 0) :
    lin (qa r s) (qb r s) (qc r s) 0 ≠ 0 ∨
      con (qa r s) (qb r s) (qd r s) 0 ≠ 0 := by
  have h₄ : (4:K) ≠ 0 := by rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
  have hA : pairA r s ≠ 0 := mul_ne_zero h₄ (div_ne_zero hs (sub_ne_zero.mpr hrs.symm))
  have hB : shift (qa r s) (qb r s) = -pairA r s-pairB r s := by
    unfold shift qa qb
    field_simp [h₄]
    ring
  have hL : lin (qa r s) (qb r s) (qc r s) 0 =
      pairCenter r s*(pairA r s-pairB r s) := by
    unfold lin
    rw [hB]
    unfold qa qc
    field_simp [h₂]
    ring
  by_cases he : pairA r s=pairB r s
  · right
    unfold con
    rw [hB,← he]
    unfold qd
    rw [← he]
    have h : -pairA r s*((pairCenter r s)^2-pairA r s) -
        (0-(-pairA r s-pairA r s))^2/4 = -pairA r s*(pairCenter r s)^2 := by
      field_simp [h₄]
      ring
    rw [h]
    exact mul_ne_zero (neg_ne_zero.mpr hA) (pow_ne_zero _ hc)
  · left
    rw [hL]
    exact mul_ne_zero hc (sub_ne_zero.mpr he)

theorem paired_cubic_separable (h₂ : (2:K) ≠ 0) {r s : K}
    (hrs : r ≠ s) (hr : shiftEval r ≠ 0) (hs : shiftEval s ≠ 0)
    (hc : 3*(r+s) ≠ 0) (hobs : coincidenceObstruction r s ≠ 0) :
    (cubicPoly (qa r s) (qb r s) (qc r s) (qd r s)).Separable := by
  apply cubicPoly_separable h₂ (pair_not_square_degenerate h₂ hrs hs hc)
  rw [quarticPoly_pair]
  exact pairedPolynomial_separable h₂ hrs hr hs hc hobs

/-- Actual cubic affine equation count expressed using the original
quartic character weight. Its projective point at infinity is separate. -/
theorem paired_cubic_affine_count [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) {r s : K} (hrs : r ≠ s) (hs : shiftEval s ≠ 0)
    (hc : pairCenter r s ≠ 0) :
    (Nat.card (cubic (qa r s) (qb r s) (qc r s) (qd r s)) : ℤ) =
      (Fintype.card K : ℤ)+pairWeight r s+1 := by
  have e : quartic (qa r s) (qb r s) (qc r s) (qd r s) ≃
      squareFamily K (fun u => (pairedPolynomial r s).eval u) := by
    refine (Equiv.prodComm K K).subtypeEquiv ?_
    intro p
    have he := congrArg (Polynomial.eval p.1) (quarticPoly_pair r s)
    simp only [quarticPoly,eval_add,eval_mul,eval_pow,eval_X,eval_C] at he
    change (p.2^2=p.1^4+qa r s*p.1^3+qb r s*p.1^2+qc r s*p.1+qd r s) ↔
      p.2^2=(pairedPolynomial r s).eval p.1
    rw [he]
  rw [affine_card_difference h₂ _ _ _ _
      (pair_not_square_degenerate (Ring.two_ne_zero h₂) hrs hs hc),
    Nat.card_congr e,Nat.card_coe_set_eq,paired_affine_count h₂]

end OddTwin.Prop69QuarticWeierstrassSeparable
