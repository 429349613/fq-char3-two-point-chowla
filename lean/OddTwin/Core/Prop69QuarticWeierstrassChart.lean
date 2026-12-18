module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import OddTwin.Core.Prop69FiniteFieldMidpoint

@[expose] public section
open Set
namespace OddTwin.Prop69QuarticWeierstrassChart

variable {K : Type*} [Field K]

def shift (a b : K) := b-a^2/4
def lin (a b c u : K) := a*(u-shift a b)/2+c
def con (a b d u : K) := d-(u-shift a b)^2/4

def quartic (a b c d : K) : Set (K × K) :=
  {p | p.2^2 = p.1^4+a*p.1^3+b*p.1^2+c*p.1+d}

def cubic (a b c d : K) : Set (K × K) :=
  {p | p.2^2 = p.1*(p.1-shift a b)^2-4*d*p.1+(lin a b c p.1)^2}

def chartU (a b : K) (p : K × K) : K :=
  2*(p.2+p.1^2+a*p.1/2)+shift a b

theorem quartic_equation (h₂ : (2:K) ≠ 0) (a b c d x y : K) :
    let u := chartU a b (x,y)
    u*x^2+lin a b c u*x+con a b d u =
      x^4+a*x^3+b*x^2+c*x+d-y^2 := by
  have h₄ : (4:K) ≠ 0 := by rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
  dsimp [chartU,lin,con,shift]
  field_simp [h₂,h₄]
  ring

def quarticNonzero (a b c d : K) : Set (K × K) :=
  {p | p ∈ quartic a b c d ∧ chartU a b p ≠ 0}

def cubicNonzero (a b c d : K) : Set (K × K) :=
  {p | p ∈ cubic a b c d ∧ p.1 ≠ 0}

/-- Actual bijection after deleting the exceptional u=0 chart slice. -/
def nonzeroChartEquiv (h₂ : (2:K) ≠ 0) (a b c d : K) :
    quarticNonzero a b c d ≃ cubicNonzero a b c d where
  toFun p := ⟨(chartU a b p.val,2*chartU a b p.val*p.val.1+lin a b c (chartU a b p.val)),by
    refine ⟨?_,p.property.2⟩
    let u := chartU a b p.val
    have h := quartic_equation h₂ a b c d p.val.1 p.val.2
    have hp := p.property.1
    change p.val.2^2 = _ at hp
    rw [hp,sub_self] at h
    change (2*u*p.val.1+lin a b c u)^2 =
      u*(u-shift a b)^2-4*d*u+(lin a b c u)^2
    change u*p.val.1^2+lin a b c u*p.val.1+con a b d u=0 at h
    unfold con at h
    have h₄ : (4:K) ≠ 0 := by
      rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
    field_simp [h₄] at h
    linear_combination u*h⟩
  invFun p := by
    let u := p.val.1
    let x := (p.val.2-lin a b c u)/(2*u)
    let y := (u-shift a b)/2-x^2-a*x/2
    have hu : u ≠ 0 := p.property.2
    have hx : 2*u*x = p.val.2-lin a b c u := by
      rw [mul_comm]; exact div_mul_cancel₀ _ (mul_ne_zero h₂ hu)
    have hy : chartU a b (x,y) = u := by
      dsimp [chartU,y]
      field_simp
      ring
    refine ⟨(x,y),?_,by rw [hy]; exact hu⟩
    have hq := p.property.1
    change p.val.2^2 = _ at hq
    have he : u*x^2+lin a b c u*x+con a b d u=0 := by
      apply mul_left_cancel₀ (mul_ne_zero (show (4:K) ≠ 0 by
        rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂) hu)
      rw [mul_zero]
      have hv : p.val.2=2*u*x+lin a b c u := by rw [hx,sub_add_cancel]
      rw [hv] at hq
      have h₄ : (4:K) ≠ 0 := by
        rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
      have hid : 4*u*(u*x^2+lin a b c u*x+con a b d u) =
          (2*u*x+lin a b c u)^2 - (u*(u-shift a b)^2-4*d*u+(lin a b c u)^2) := by
        unfold con
        field_simp [h₄]
        ring
      rw [hid]
      exact sub_eq_zero.mpr hq
    have he' := quartic_equation h₂ a b c d x y
    dsimp only at he'
    rw [hy,he] at he'
    exact (sub_eq_zero.mp he'.symm).symm
  left_inv p := by
    apply Subtype.ext
    have hu : chartU a b p.val ≠ 0 := p.property.2
    have hx : (2*chartU a b p.val*p.val.1+lin a b c (chartU a b p.val)-
      lin a b c (chartU a b p.val))/(2*chartU a b p.val) = p.val.1 := by
      rw [add_sub_cancel_right,mul_comm, mul_div_cancel_right₀ _ (mul_ne_zero h₂ hu)]
    refine Prod.ext hx ?_
    change (chartU a b p.val-shift a b)/2-
      ((2*chartU a b p.val*p.val.1+lin a b c (chartU a b p.val)-lin a b c (chartU a b p.val))/(2*chartU a b p.val))^2-
      a*((2*chartU a b p.val*p.val.1+lin a b c (chartU a b p.val)-lin a b c (chartU a b p.val))/(2*chartU a b p.val))/2 = _
    rw [hx]
    dsimp [chartU]
    field_simp
    ring
  right_inv p := by
    apply Subtype.ext
    let x := (p.val.2-lin a b c p.val.1)/(2*p.val.1)
    have hx : 2*p.val.1*x = p.val.2-lin a b c p.val.1 := by
      rw [mul_comm]; exact div_mul_cancel₀ _ (mul_ne_zero h₂ p.property.2)
    have hu : chartU a b (x,(p.val.1-shift a b)/2-x^2-a*x/2) = p.val.1 := by
      dsimp [chartU]
      field_simp
      ring
    refine Prod.ext hu ?_
    change 2*chartU a b (x,(p.val.1-shift a b)/2-x^2-a*x/2)*x+
      lin a b c (chartU a b (x,(p.val.1-shift a b)/2-x^2-a*x/2)) = p.val.2
    rw [hu,hx,sub_add_cancel]

def quarticZero (a b c d : K) : Set (K × K) :=
  {p | p ∈ quartic a b c d ∧ chartU a b p = 0}

def cubicZero (a b c d : K) : Set (K × K) :=
  {p | p ∈ cubic a b c d ∧ p.1 = 0}

def quarticZeroEquiv (h₂ : (2:K) ≠ 0) (a b c d : K) :
    quarticZero a b c d ≃ {x : K // lin a b c 0*x+con a b d 0=0} where
  toFun p := ⟨p.val.1,by
    have h := quartic_equation h₂ a b c d p.val.1 p.val.2
    change chartU a b p.val*p.val.1^2+lin a b c (chartU a b p.val)*p.val.1+
      con a b d (chartU a b p.val) = _ at h
    rw [p.property.2,zero_mul,zero_add,p.property.1,sub_self] at h
    exact h⟩
  invFun x := by
    let y := -shift a b/2-x.val^2-a*x.val/2
    have hu : chartU a b (x.val,y)=0 := by
      dsimp [chartU,y]; field_simp; ring
    refine ⟨(x.val,y),?_,hu⟩
    have h := quartic_equation h₂ a b c d x.val y
    dsimp only at h
    rw [hu,zero_mul,zero_add,x.property] at h
    exact (sub_eq_zero.mp h.symm).symm
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change -shift a b/2-p.val.1^2-a*p.val.1/2=p.val.2
    have h := p.property.2
    unfold chartU at h
    field_simp at h ⊢
    linear_combination -h
  right_inv _ := rfl

open OddTwin.Prop69FiniteFieldMidpoint

def cubicZeroEquiv (a b c d : K) : cubicZero a b c d ≃ squareRoots K ((lin a b c 0)^2) where
  toFun p := ⟨p.val.2,by
    have h := p.property.1
    change p.val.2^2=p.val.1*(p.val.1-shift a b)^2-4*d*p.val.1+(lin a b c p.val.1)^2 at h
    change p.val.2^2 = (lin a b c 0)^2
    simpa [p.property.2] using h⟩
  invFun v := ⟨(0,v.val),by
    constructor
    · change v.val^2=0*(0-shift a b)^2-4*d*0+(lin a b c 0)^2
      have hv : v.val^2 = (lin a b c 0)^2 := v.property
      simpa using hv
    · rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.property.2.symm rfl)
  right_inv _ := rfl

/-- The cubic has exactly one extra affine point when the quartic is
not in the indicated square-quartic degeneration. -/
theorem exceptional_slice_difference [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) (a b c d : K)
    (h : lin a b c 0 ≠ 0 ∨ con a b d 0 ≠ 0) :
    (Nat.card (cubicZero a b c d) : ℤ) =
      (Nat.card (quarticZero a b c d) : ℤ)+1 := by
  rw [Nat.card_congr (quarticZeroEquiv (Ring.two_ne_zero h₂) a b c d),
    Nat.card_congr (cubicZeroEquiv a b c d),Nat.card_coe_set_eq,squareRoots_count h₂]
  by_cases hL : lin a b c 0=0
  · have hE := h.resolve_left (not_not_intro hL)
    have hempty : IsEmpty {x : K // lin a b c 0*x+con a b d 0=0} :=
      ⟨fun x => hE (by simpa [hL] using x.property)⟩
    let _ := hempty
    have hz : Nat.card {x : K // lin a b c 0*x+con a b d 0=0} = 0 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_eq_zero
    rw [hz,hL]
    simp
  · have hone : Nat.card {x : K // lin a b c 0*x+con a b d 0=0} = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      let x := -con a b d 0 / lin a b c 0
      have hx : lin a b c 0*x+con a b d 0=0 := by
        rw [mul_comm]
        dsimp [x]
        rw [div_mul_cancel₀ _ hL,neg_add_cancel]
      refine ⟨⟨x,hx⟩,fun y => Subtype.ext ?_⟩
      apply mul_left_cancel₀ hL
      exact add_right_cancel (y.property.trans hx.symm)
    rw [quadraticChar_sq_one' hL,hone]
    norm_num

private theorem partition_card {T : Type*} [Finite T] (A : Set T) (p : T → Prop) :
    Nat.card A = Nat.card {x : T // x ∈ A ∧ p x} + Nat.card {x : T // x ∈ A ∧ ¬p x} := by
  classical
  let e (q : T → Prop) : {x : A // q x.val} ≃ {x : T // x ∈ A ∧ q x} :=
    ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩,
      fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Nat.card_congr (Equiv.sumCompl (fun x : A => p x.val)),
    Nat.card_sum,Nat.card_congr (e p),Nat.card_congr (e (fun x => ¬p x))]

/-- Exact affine chart accounting: the normalized cubic has one more
affine point. This theorem does not invoke a smooth completion or Hasse. -/
theorem affine_card_difference [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) (a b c d : K)
    (h : lin a b c 0 ≠ 0 ∨ con a b d 0 ≠ 0) :
    (Nat.card (cubic a b c d) : ℤ) = (Nat.card (quartic a b c d) : ℤ)+1 := by
  have hq : Nat.card (quartic a b c d) =
      Nat.card (quarticZero a b c d)+Nat.card (quarticNonzero a b c d) :=
    partition_card _ (fun p => chartU a b p=0)
  have hc : Nat.card (cubic a b c d) =
      Nat.card (cubicZero a b c d)+Nat.card (cubicNonzero a b c d) :=
    partition_card _ (fun p : K × K => p.1=0)
  rw [hq,hc,← Nat.card_congr (nonzeroChartEquiv (Ring.two_ne_zero h₂) a b c d)]
  have he := exceptional_slice_difference h₂ a b c d h
  omega

end OddTwin.Prop69QuarticWeierstrassChart
