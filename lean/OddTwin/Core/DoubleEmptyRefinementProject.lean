module

public import OddTwin.Core.DoubleEmptySelectorTail
import all OddTwin.Core.CartierWronskian

import Mathlib.Tactic

/-! The additive projection for one actual refinement of the
source P-chart, with exact modulus and high-coefficient digits. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyHankelSpan OddTwin.DoubleEmptyHankelBand
open OddTwin.SignedFourierProjection
open OddTwin.CartierWronskian (wronskian)

namespace OddTwin.DoubleEmptyRefinementProject

noncomputable section

variable {F : Type*} [Field F] {p : ℕ}

/-- An appended modulus multiplies the present modulus I. The
additional fixed top coefficients are counted in the physical
monic P coordinate, not in the raw X offset. -/
structure Refinement (C : Chart F p) where
  W : F[X]
  hW : W ≠ 0
  top : ℕ
  top_ge : C.h ≤ top

namespace Refinement

variable {C : Chart F p} (R : Refinement C)

def modulus : F[X] := C.I*R.W

theorem modulus_ne_zero : R.modulus ≠ 0 := mul_ne_zero C.hI R.hW

def free : ℕ := C.n-R.top-R.modulus.natDegree

abbrev finer (x : C.XBox) :=
  ConditionalSmoothingBox.Conditioned C.n (C.conditionedP x).1 R.modulus (C.n-R.top)

theorem free_le_X_width : R.free ≤ C.nx-R.W.natDegree := by
  have ht := R.top_ge
  unfold free modulus Chart.nx Chart.ell
  rw [natDegree_mul C.hI R.hW]
  omega

/-- Translations in X fixing the finer modulus and top digits of P. -/
def period : V F R.free →+ C.XBox where
  toFun y := ⟨R.W*y.1, (ConditionalSmoothingBox.mem_box_mul_iff R.hW).mpr
    (Polynomial.degreeLT_mono R.free_le_X_width y.2)⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)

theorem period_val (y : V F R.free) : (R.period y).1=R.W*y.1 := rfl

/-- The smaller uniform additive box corresponds bijectively to
the actual monics in the prescribed finer residue and top class. -/
def finerEquiv (x : C.XBox) : V F R.free ≃ R.finer x :=
  ConditionalSmoothingBox.conditionedEquiv (Nat.sub_le C.n R.top)
    (C.conditionedP x).1 R.modulus R.modulus_ne_zero

theorem finerEquiv_value (x : C.XBox) (y : V F R.free) :
    (R.finerEquiv x y).1.1=C.P (x+R.period y) := by
  change (C.Pₐ.1+C.I*x.1)+(C.I*R.W)*y.1=C.Pₐ.1+C.I*(x.1+R.W*y.1)
  ring

variable [Fintype F]

/-- This projection is exactly the uniform mean in the actual
finer monic class, not a mean already conditioned on roughness. -/
theorem projectAlong_eq_finer_mean (g : F[X] → ℂ) (x : C.XBox) :
    letI : Fintype (R.finer x) := Fintype.ofFinite _
    projectAlong R.period (fun z => g (C.P z)) x =
      𝔼 P : R.finer x, g P.1.1 := by
  let : Fintype (R.finer x) := Fintype.ofFinite _
  exact Fintype.expect_equiv (R.finerEquiv x)
    (fun y => g (C.P (x+R.period y))) (fun P => g P.1.1)
    (fun y => congrArg g (R.finerEquiv_value x y).symm)

variable [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- Low Hankel rank implies that the linear frequency is retained
by the refinement, provided it contains the short-relation period
and fixes sufficiently many top digits. -/
theorem lowRank_period_zero (w : C.XBox →ₗ[F] F) {j : ℕ}
    (hWidth : p≤C.sd-(sourceShortModulus (F := F) p j).natDegree)
    (hCols : j<C.cy)
    (hRef : C.I^p*sourceShortModulus p j ∣ R.W)
    (hTop : (p+1)*C.h+p*(j+1)≤R.top)
    (hRank : (boxHankelMatrix w (C.I^p) C.matrix_atom_cap).rank≤j)
    (y : V F R.free) :
    w (R.period y)=0 := by
  let J := sourceShortModulus (F := F) p j
  have hJ : J≠0 := sourceShortModulus_ne_zero _ _
  obtain ⟨Z,hZ⟩ := hRef
  have hZ₀ : Z≠0 := by
    intro hz
    exact R.hW (hZ.trans (by rw [hz,mul_zero]))
  by_cases hy₀ : y.1=0
  · have hy : R.period y=0 := Subtype.ext (by rw [period_val,hy₀,mul_zero]; rfl)
    rw [hy,map_zero]
  have hp : 0<p := (Fact.out : p.Prime).pos
  have hsd : C.I.natDegree+C.h+J.natDegree≤C.s := by
    have hShort := C.shortD
    change p≤C.s-(C.I.natDegree+C.h)-J.natDegree at hWidth
    omega
  have hcd : C.I.natDegree+C.h+j<C.c := by
    change j<C.c-(C.I.natDegree+C.h) at hCols
    omega
  have hOverlap :=
    source_overlap_length (j := j) (d := J.natDegree) C.balance hsd hcd
  have hDegW : R.W.natDegree=p*C.I.natDegree+J.natDegree+Z.natDegree := by
    rw [hZ,natDegree_mul (mul_ne_zero (pow_ne_zero _ C.hI) hJ) hZ₀,
      natDegree_mul (pow_ne_zero _ C.hI) hJ,natDegree_pow]
  have hDegM : R.modulus.natDegree=(p+1)*C.I.natDegree+J.natDegree+Z.natDegree := by
    rw [modulus,natDegree_mul C.hI R.hW,hDegW]
    ring
  have hy : y.1.natDegree<R.free := by
    have he := Polynomial.mem_degreeLT.mp y.2
    rw [degree_eq_natDegree hy₀] at he
    exact_mod_cast he
  have hLen : (Z*y.1).natDegree<C.sd-J.natDegree+p*(C.cy-j-1) := by
    rw [natDegree_mul hZ₀ hy₀]
    change Z.natDegree+y.1.natDegree<
      (C.s-(C.I.natDegree+C.h)-J.natDegree)+p*(C.c-(C.I.natDegree+C.h)-j-1)
    rw [hOverlap]
    change y.1.natDegree<C.n-R.top-R.modulus.natDegree at hy
    rw [hDegM] at hy
    rw [Nat.mul_add]
    omega
  have hz : (Z*y.1).degree < (C.sd-J.natDegree+p*(C.cy-j-1) : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast hLen)
  let e := extendBoxFunctional w
  have hr : (hankelMatrix e (C.I^p) p C.sd C.cy).rank≤j := by
    rw [hankelMatrix_extendBox w (C.I^p) C.matrix_atom_cap]
    exact hRank
  have h := low_hankel_rank_annihilates_box e (C.I^p) J hJ
    (fun _ h0 hd => dvd_sourceShortModulus h0 hd) hWidth hCols hr hz
  rw [← extendBoxFunctional_agrees w (R.period y),period_val,hZ,mul_assoc]
  exact h

/-- The literal complex selector extended to polynomials P. -/
def selectorOnMonics (C : Chart F p) (sel : F[X] → F[X] → F[X] → ℂ) (P : F[X]) : ℂ :=
  𝔼 d : C.PrimeD, sel (C.D d.1) (wronskian (C.D d.1) P) (wronskian (C.D d.1) (C.target-P))

omit [Fact p.Prime] [CharP F p] [PerfectRing F p] in
/-- Exact coarse projection of the actual prime-D selector. -/
theorem selector_projection_eq_finer_mean (sel : F[X] → F[X] → F[X] → ℂ) (x : C.XBox) :
    letI : Fintype (R.finer x) := Fintype.ofFinite _
    projectAlong R.period (averageSelector C sel) x =
      𝔼 P : R.finer x, selectorOnMonics C sel P.1.1 :=
  R.projectAlong_eq_finer_mean (selectorOnMonics C sel) x

end Refinement

variable [Fintype F]

/-- Chen's literal common refinement is a refinement of this pair
chart. Its period contains the exact short-rank modulus after
dividing out the old I multiplier. -/
theorem exists_literal_refinement (C : Chart F p) (M₀ L d E : F[X]) {j a : ℕ}
    (hM₀ : M₀≠0) (hL₀ : L≠0) (hL : L=d*E)
    (hI : C.I=M₀*E^p) (hH : C.h=p*d.natDegree) :
    ∃ R : Refinement C,
      R.modulus=(M₀*L^p)^(p+1)*sourceShortModulus p (j+a) ∧
      R.top=(p+1)*(p*L.natDegree)+p*(j+a+1) ∧
      C.I^p*sourceShortModulus p j ∣ R.W ∧ (p+1)*C.h+p*(j+1)≤R.top := by
  let J := sourceShortModulus (F := F) p j
  let J₁ := sourceShortModulus (F := F) p (j+a)
  let M₁ := (M₀*L^p)^(p+1)*J₁
  let hPlus := (p+1)*(p*L.natDegree)+p*(j+a+1)
  obtain ⟨hDiv,hTop⟩ := common_refinement_conditions M₀ L d E J J₁ hL₀ hL
    (a := a) (j := j) (p := p) (sourceShortModulus_dvd p (Nat.le_add_right j a))
  rw [← hI] at hDiv
  rw [← hH] at hTop
  obtain ⟨Z,hZ⟩ := hDiv
  let W := C.I^p*J*Z
  have hMul : C.I*W=M₁ := by
    change C.I*(C.I^p*J*Z)=(M₀*L^p)^(p+1)*J₁
    rw [hZ,pow_succ]
    ring
  have hM₁ : M₁≠0 := mul_ne_zero
    (pow_ne_zero _ (mul_ne_zero hM₀ (pow_ne_zero _ hL₀))) (sourceShortModulus_ne_zero _ _)
  have hW : W≠0 := fun h0 => hM₁ (hMul.symm.trans (by rw [h0,mul_zero]))
  have hOld : C.h≤(p+1)*C.h := by
    calc
      _ = 1*C.h := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right C.h (by omega)
  have hh : C.h≤hPlus := hOld.trans ((Nat.le_add_right _ _).trans hTop)
  exact ⟨⟨W,hW,hPlus,hh⟩,hMul,rfl,⟨Z,rfl⟩,hTop⟩

end

end OddTwin.DoubleEmptyRefinementProject
