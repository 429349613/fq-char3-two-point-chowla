module

public import OddTwin.Core.TernarySharedPelletCompletion
public import OddTwin.Core.DoubleEmptySignedSelectedDeweight

import Mathlib.Tactic

/-! A signed bound on a genuine Cartier line inside a literal finer
P class. The actual coarse projection is invariant along this line.
In characteristic three the selected prime can be shared, with
distinct local roots and two separate short complementary periods. -/

@[expose] public section

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.CartierWronskian OddTwin.ConditionalSmoothingBox
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyRefinementProject
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.DoubleEmptySignedSelectedDeweight
open OddTwin.SignedFourierProjection OddTwin.SameDLocalCompletion
open OddTwin.MarkedRepairedCompletion OddTwin.MarkedTwoPeriodPellet
open OddTwin.TernarySharedPelletCompletion

namespace OddTwin.DoubleEmptyProjectedSharedPellet

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [CharP F 3] {g : ℕ}

omit [Fintype F] [CharP F 3] in
theorem cubeCoordinate_mem (C : Chart F 3) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s+2*R.modulus.natDegree+3*g≤R.free) (z : V F g) :
    C.D d*R.modulus^2*z.1^3∈V F R.free := by
  by_cases hz : z.1=0
  · rw [hz,zero_pow (by norm_num),mul_zero]
    exact (V F R.free).zero_mem
  have hz' : z.1.natDegree<g := by
    have hh := Polynomial.mem_degreeLT.mp z.2
    rw [degree_eq_natDegree hz] at hh
    exact_mod_cast hh
  have hd : (C.D d*R.modulus^2*z.1^3).natDegree<C.s+2*R.modulus.natDegree+3*g := by
    have h₁ : (C.D d*R.modulus^2*z.1^3).natDegree≤
        (C.D d*R.modulus^2).natDegree+(z.1^3).natDegree := Polynomial.natDegree_mul_le
    have h₂ : (C.D d*R.modulus^2).natDegree≤
        (C.D d).natDegree+(R.modulus^2).natDegree := Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_pow] at h₁ h₂
    rw [(C.D_monic_degree d).2] at h₂
    omega
  apply Polynomial.mem_degreeLT.mpr
  exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hd.trans_le hWidth)

/-- Additive Cartier variable before applying the literal finer
period. The available degree budget is in the finer coordinates. -/
def cubeCoordinate (C : Chart F 3) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s+2*R.modulus.natDegree+3*g≤R.free) : V F g →+ V F R.free where
  toFun z := ⟨C.D d*R.modulus^2*z.1^3,cubeCoordinate_mem C R d hWidth z⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' z t := by
    apply Subtype.ext
    change C.D d*R.modulus^2*(z.1+t.1)^3=C.D d*R.modulus^2*z.1^3+C.D d*R.modulus^2*t.1^3
    rw [add_pow_char,mul_add]

/-- A line entirely inside the fixed finer monic class. -/
def refinedCubeShift (C : Chart F 3) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s+2*R.modulus.natDegree+3*g≤R.free) : V F g →+ C.XBox :=
  R.period.comp (cubeCoordinate C R d hWidth)

omit [Fintype F] in
theorem P_refinedCubeShift (C : Chart F 3) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s+2*R.modulus.natDegree+3*g≤R.free) (x : C.XBox) (z : V F g) :
    C.P (x+refinedCubeShift C R d hWidth z)=C.P x+C.D d*(R.modulus*z.1)^3 := by
  change C.Pₐ.1+C.I*(x.1+R.W*(C.D d*R.modulus^2*z.1^3))=_
  unfold Refinement.modulus Chart.P
  ring

omit [Fintype F] in
theorem Q_refinedCubeShift (C : Chart F 3) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s+2*R.modulus.natDegree+3*g≤R.free) (x : C.XBox) (z : V F g) :
    C.Q (x+refinedCubeShift C R d hWidth z)=C.Q x-C.D d*(R.modulus*z.1)^3 := by
  unfold Chart.Q
  rw [P_refinedCubeShift]
  ring

theorem projected_refinedCubeShift (C : Chart F 3) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s+2*R.modulus.natDegree+3*g≤R.free) (x : C.XBox) (z : V F g)
    (H : C.XBox → ℂ) :
    projectAlong R.period H (x+refinedCubeShift C R d hWidth z)=projectAlong R.period H x :=
  projectAlong_period R.period H x (cubeCoordinate C R d hWidth z)

/-- All geometric and nonvanishing hypotheses for the two honest
Pellet rows on a finer line. Q is normalized only by a unit scalar. -/
structure RefinedPelletFiber (C : Chart F 3) (R : Refinement C) (g : ℕ) where
  d : C.DBox
  x : C.XBox
  scale : F
  scale_ne_zero : scale≠0
  width : C.s+2*R.modulus.natDegree+3*g≤R.free
  Q_monic : Polynomial.C scale*C.Q x∈M F C.n
  resP : (C.D d).resultant (C.P x)≠0
  resQ : (C.D d).resultant (Polynomial.C scale*C.Q x)≠0
  WP : wronskian (C.D d) (C.P x)≠0
  WQ : wronskian (C.D d) (Polynomial.C scale*C.Q x)≠0

namespace RefinedPelletFiber

variable {C : Chart F 3} {R : Refinement C} (L : RefinedPelletFiber C R g)

def shift : V F g →+ C.XBox := refinedCubeShift C R L.d L.width

omit [Fintype F] in
theorem shift_value (z : V F g) : L.shift z=R.period (cubeCoordinate C R L.d L.width z) := rfl

omit [Fintype F] [CharP F 3] in
theorem n_pos (C : Chart F 3) : 0<C.n := by
  have hs := C.hs0
  have hbal := C.balance
  omega

def qRoot : F := Classical.choose
    (Finite.surjective_of_injective (frobenius_inj F 3) (-L.scale))

theorem qRoot_cube : L.qRoot^3 = -L.scale :=
  Classical.choose_spec (Finite.surjective_of_injective (frobenius_inj F 3) (-L.scale))

omit [Fintype F] in
theorem P_increment_mem (z : V F g) :
    C.P (L.x+L.shift z)-C.P L.x∈V F (C.n-R.top) := by
  rw [L.shift_value,← R.finerEquiv_value]
  exact (R.finerEquiv L.x (cubeCoordinate C R L.d L.width z)).2.2

def rowP : ScaledPowerRow F 3 g where
  denominator := C.D L.d
  anchor := C.P L.x
  multiplier := R.modulus
  deg := C.n
  deg_pos := n_pos C
  denominator_monic := (C.D_monic_degree L.d).1
  resultant_ne_zero := L.resP
  wronskian_ne_zero := L.WP
  in_monic_box z := by
    rw [← P_refinedCubeShift C R L.d L.width L.x z]
    exact (C.conditionedP (L.x+L.shift z)).1.2

def rowQ : ScaledPowerRow F 3 g where
  denominator := C.D L.d
  anchor := Polynomial.C L.scale*C.Q L.x
  multiplier := Polynomial.C L.qRoot*R.modulus
  deg := C.n
  deg_pos := n_pos C
  denominator_monic := (C.D_monic_degree L.d).1
  resultant_ne_zero := L.resQ
  wronskian_ne_zero := L.WQ
  in_monic_box z := by
    have hInc := (V F (C.n-R.top)).smul_mem (-L.scale) (L.P_increment_mem z)
    have hMono := mem_monic_add_box (Nat.sub_le C.n R.top)
      (⟨Polynomial.C L.scale*C.Q L.x,L.Q_monic⟩ : M F C.n) hInc
    have he : C.D L.d*((Polynomial.C L.qRoot*R.modulus)*z.1)^3 =
        (-L.scale) • (C.P (L.x+L.shift z)-C.P L.x) := by
      change _=(-L.scale) • (C.P (L.x+refinedCubeShift C R L.d L.width z)-C.P L.x)
      rw [P_refinedCubeShift,add_sub_cancel_left,Polynomial.smul_eq_C_mul]
      simp only [mul_pow,← map_pow,L.qRoot_cube,map_neg]
      ring
    rw [he]
    exact hMono

omit [Fintype F] in
theorem rowP_eval (z : V F g) : L.rowP.eval z.1=C.P (L.x+L.shift z) :=
  (P_refinedCubeShift C R L.d L.width L.x z).symm

theorem rowQ_eval (z : V F g) : L.rowQ.eval z.1=Polynomial.C L.scale*C.Q (L.x+L.shift z) := by
  change Polynomial.C L.scale*C.Q L.x+C.D L.d*((Polynomial.C L.qRoot*R.modulus)*z.1)^3=_
  change _=Polynomial.C L.scale*C.Q (L.x+refinedCubeShift C R L.d L.width z)
  rw [Q_refinedCubeShift]
  simp only [mul_pow,← map_pow,L.qRoot_cube,map_neg]
  ring

theorem rowQ_slope : L.rowQ.slope=-Polynomial.C L.scale*L.rowP.slope := by
  change C.D L.d*(Polynomial.C L.qRoot*R.modulus)^3=_
  simp only [mul_pow,← map_pow,L.qRoot_cube,map_neg]
  unfold ScaledPowerRow.slope rowP
  ring

theorem row_cross_eq :
    L.rowP.anchor*L.rowQ.slope-L.rowQ.anchor*L.rowP.slope =
      -Polynomial.C L.scale*C.target*L.rowP.slope := by
  rw [L.rowQ_slope]
  change C.P L.x*(-Polynomial.C L.scale*L.rowP.slope)-
    (Polynomial.C L.scale*(C.target-C.P L.x))*L.rowP.slope=_
  ring

end RefinedPelletFiber

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

/-- Scoped actual projected signed correlation: a shared active
prime of odd order on both sides is allowed. The unit target
condition makes the affine roots distinct. The two complementary
periods are independently short, not required to have a short product. -/
theorem norm_projected_shared_fibre_fourth
    {C : Chart F 3} {R : Refinement C} (L : RefinedPelletFiber C R g)
    {P M₁ M₂ : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬P∣L.rowP.slope) (hTarget : ¬P∣C.target)
    (hM₁ : ¬P∣M₁) (hM₂ : ¬P∣M₂)
    (hg₁ : M₁.natDegree+P.natDegree≤g) (hg₂ : M₂.natDegree+P.natDegree≤g)
    (ho₁ : Odd (L.rowP.exponent P)) (ho₂ : Odd (L.rowQ.exponent P))
    (h₁ : ∀ Q ∈ L.rowP.factors.erase P, Q∣M₁ ∨ Q∣M₂)
    (h₂ : ∀ Q ∈ L.rowQ.factors.erase P, Q∣M₁ ∨ Q∣M₂)
    (f₁ f₂ : F[X] → ℂ) (hf₁ : PolyPeriodic M₁ f₁) (hf₂ : PolyPeriodic M₂ f₂)
    (hn₁ : normBoundOne f₁) (hn₂ : normBoundOne f₂)
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) :
    ‖𝔼 z : V F g, f₁ z.1*(f₂ z.1*
      (signedEndpointProduct C ξ (L.x+L.shift z)*projectAlong R.period H (L.x+L.shift z)))‖^4≤
      ‖projectAlong R.period H L.x‖^4*(4/(Fintype.card F : ℝ)^P.natDegree) := by
  have hp : Prime P := (Fact.out : Irreducible P).prime
  have hu : IsUnit (Polynomial.C L.scale) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr L.scale_ne_zero)
  have hn : ¬P∣-Polynomial.C L.scale := fun h => hp.not_isUnit (isUnit_of_dvd_unit h hu.neg)
  have hP₂ : ¬P∣L.rowQ.slope := by rw [L.rowQ_slope,hp.dvd_mul]; exact not_or.mpr ⟨hn,hP⟩
  have hGap : ¬P∣L.rowP.anchor*L.rowQ.slope-L.rowQ.anchor*L.rowP.slope := by
    rw [L.row_cross_eq,hp.dvd_mul,hp.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨hn,hTarget⟩,hP⟩
  let ξ' := ξ.compAddMonoidHom L.shift
  let r (z : V F g) :=
    f₁ z.1*(f₂ z.1*(ξ' z*
      ((UniqueFactorizationMonoid.moebius (L.rowP.eval z.1)*
        UniqueFactorizationMonoid.moebius (L.rowQ.eval z.1) : ℤ) : ℂ)))
  have hr : ‖𝔼 z, r z‖^4≤4/(Fintype.card F : ℝ)^P.natDegree :=
    two_signed_rows_shared_ternary L.rowP L.rowQ hPm hP hP₂ hGap hM₁ hM₂ hg₁ hg₂ ho₁ ho₂
      h₁ h₂ f₁ f₂ hf₁ hf₂ hn₁ hn₂ ξ'
  have he (z : V F g) : UniqueFactorizationMonoid.moebius (L.rowQ.eval z.1) =
      UniqueFactorizationMonoid.moebius (C.Q (L.x+L.shift z)) := by
    rw [L.rowQ_eval]
    exact (associated_unit_mul_left _ _ hu).moebius_eq
  have hMean : (𝔼 z : V F g, f₁ z.1*(f₂ z.1*
      (signedEndpointProduct C ξ (L.x+L.shift z)*projectAlong R.period H (L.x+L.shift z)))) =
      (ξ L.x*projectAlong R.period H L.x)*𝔼 z, r z := by
    rw [mul_expect]
    apply expect_congr rfl
    intro z _
    rw [show projectAlong R.period H (L.x+L.shift z)=projectAlong R.period H L.x
      from projected_refinedCubeShift C R L.d L.width L.x z H]
    simp only [signedEndpointProduct,OddTwin.moebius,r,L.rowP_eval,he,Int.cast_mul,AddChar.map_add_eq_mul,
      ξ',AddChar.compAddMonoidHom_apply]
    ring
  rw [hMean,norm_mul,norm_mul,ξ.norm_apply,one_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

/-- In particular the bound applies to the exact selected-term
projection, without modifying the averaging law of fine prime D. -/
theorem norm_projectedSource_shared_fibre_fourth
    {C : Chart F 3} {R : Refinement C} (L : RefinedPelletFiber C R g)
    (A : CoarseD C) (smoothCut lo hi : ℕ)
    {P M₁ M₂ : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬P∣L.rowP.slope) (hTarget : ¬P∣C.target)
    (hM₁ : ¬P∣M₁) (hM₂ : ¬P∣M₂)
    (hg₁ : M₁.natDegree+P.natDegree≤g) (hg₂ : M₂.natDegree+P.natDegree≤g)
    (ho₁ : Odd (L.rowP.exponent P)) (ho₂ : Odd (L.rowQ.exponent P))
    (h₁ : ∀ Q ∈ L.rowP.factors.erase P, Q∣M₁ ∨ Q∣M₂)
    (h₂ : ∀ Q ∈ L.rowQ.factors.erase P, Q∣M₁ ∨ Q∣M₂)
    (f₁ f₂ : F[X] → ℂ) (hf₁ : PolyPeriodic M₁ f₁) (hf₂ : PolyPeriodic M₂ f₂)
    (hn₁ : normBoundOne f₁) (hn₂ : normBoundOne f₂) (ξ : AddChar C.XBox ℂ) :
    let H := projectAlong R.period (sourceTerm A smoothCut lo hi)
    ‖𝔼 z : V F g, f₁ z.1*(f₂ z.1*
      (signedEndpointProduct C ξ (L.x+L.shift z)*H (L.x+L.shift z)))‖^4≤
      ‖H L.x‖^4*(4/(Fintype.card F : ℝ)^P.natDegree) :=
  norm_projected_shared_fibre_fourth L hPm hP hTarget hM₁ hM₂ hg₁ hg₂ ho₁ ho₂ h₁ h₂ f₁ f₂ hf₁ hf₂ hn₁ hn₂ ξ _

end

end OddTwin.DoubleEmptyProjectedSharedPellet
