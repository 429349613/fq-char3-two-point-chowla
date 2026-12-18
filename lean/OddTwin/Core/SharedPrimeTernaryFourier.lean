module

public import OddTwin.Core.SharedPrimeSignedCorrelation
public import OddTwin.Core.CartierTwoPoleTernaryWeil
public import OddTwin.Core.SignedFourierProjection

import Mathlib.Tactic

/-! A shared quadratic residue prime has a small pointwise mixed
Fourier coefficient in characteristic three whenever the two roots
are distinct. The input is the verified char-three Kloosterman bound. -/

@[expose] public section

open Finset
open scoped BigOperators Classical
open OddTwin.SharedPrimeSignedCorrelation OddTwin.SignedFourierProjection
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients

namespace OddTwin.SharedPrimeTernaryFourier

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A split affine conic with its two points at infinity deleted. -/
abbrev MixedConic (d : F) := Σ x : F, {y : F // y^2=x*(x+d)}

theorem four_ne_zero_of_two {F : Type*} [Field F] (h₂ : (2:F)≠0) : (4:F)≠0 := by
  have h : (2:F)^2=4 := by norm_num
  rw [← h]
  exact pow_ne_zero _ h₂

omit [Fintype F] [DecidableEq F] in
theorem conic_product (d x y : F) (h : y^2=x*(x+d)) :
    (2*x+d+2*y)*(2*x+d-2*y)=d^2 := by
  linear_combination -4*h

/-- The full, exact hyperbola parametrization of the two-root phase. -/
def mixedConicEquiv (d : F) (hd : d≠0) (h₂ : (2:F)≠0) : MixedConic d ≃ Nonzero F where
  toFun s := ⟨2*s.1+d+2*s.2.1, fun h => by
    have he := conic_product d s.1 s.2.1 s.2.2
    rw [h,zero_mul] at he
    exact (pow_ne_zero _ hd) he.symm⟩
  invFun u := by
    let v := d^2/u.1
    have huv : u.1*v=d^2 := by dsimp only [v]; exact mul_div_cancel₀ _ u.2
    refine ⟨(u.1+v-2*d)/4,⟨(u.1-v)/4,?_⟩⟩
    have h4 := four_ne_zero_of_two h₂
    field_simp
    linear_combination -4*huv
  left_inv s := by
    let u := 2*s.1+d+2*s.2.1
    let v := 2*s.1+d-2*s.2.1
    have huv : u*v=d^2 := conic_product _ _ _ s.2.2
    have hu : u≠0 := by
      intro hz
      rw [hz,zero_mul] at huv
      exact (pow_ne_zero 2 hd) huv.symm
    have he : d^2/u=v := (div_eq_iff hu).2 (by simpa only [mul_comm] using huv.symm)
    have h4 := four_ne_zero_of_two h₂
    apply Sigma.subtype_ext
    · change (u+d^2/u-2*d)/4=s.1
      rw [he]
      dsimp only [u,v]
      field_simp
      ring
    · change (u-d^2/u)/4=s.2.1
      rw [he]
      dsimp only [u,v]
      field_simp
      ring
  right_inv u := by
    apply Subtype.ext
    change 2*((u.1+d^2/u.1-2*d)/4)+d+2*((u.1-d^2/u.1)/4)=u.1
    have h4 := four_ne_zero_of_two h₂
    field_simp [u.2]
    ring

omit [Fintype F] [DecidableEq F] in
theorem mixedConicEquiv_symm_fst (d : F) (hd : d≠0) (h₂ : (2:F)≠0) (u : Nonzero F) :
    ((mixedConicEquiv d hd h₂).symm u).1=(u.1+d^2/u.1-2*d)/4 := rfl

theorem mixedLocalFourier_eq_kloosterman (hodd : ringChar F≠2) (h₂ : (2:F)≠0)
    (φ : AddChar F ℂ) (hφ : φ≠1) {d : F} (hd : d≠0) :
    mixedLocalFourier φ d =
      φ (-(2*d)/4)*kloostermanSum φ ((1:F)/4) (-(d^2)/4) := by
  let e := mixedConicEquiv d hd h₂
  have hCount (x : F) :
      (Fintype.card {y : F // y^2=x*(x+d)} : ℂ) = chiC x*chiC (x+d)+1 := by
    have hcard : ({y : F | y^2=x*(x+d)}.toFinset).card=Fintype.card {y : F // y^2=x*(x+d)} :=
      (Set.toFinset_card _).trans (Fintype.card_congr (Equiv.refl _))
    have h : (Fintype.card {y : F // y^2=x*(x+d)} : ℤ) = quadraticChar F (x*(x+d))+1 := by
      simpa only [hcard] using quadraticChar_card_sqrts hodd (x*(x+d))
    unfold chiC
    rw [← Int.cast_mul,← map_mul,← Int.cast_one,← Int.cast_add]
    exact_mod_cast h
  have hC : (∑ s : MixedConic d, φ s.1) = mixedLocalFourier φ d+∑ x : F, φ x := by
    rw [Fintype.sum_sigma (fun s : MixedConic d => φ s.1),
      mixedLocalFourier,shiftedQuadraticCorrelation,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    change (∑ _y : {y : F // y^2=x*(x+d)}, φ x)=_
    rw [sum_const,nsmul_eq_mul,card_univ,hCount]
    ring
  rw [AddChar.sum_eq_ite,ite_eq_right (show φ≠0 from hφ),add_zero] at hC
  rw [← hC,kloostermanSum,mul_sum]
  let : Fintype (Nonzero F) :=
    @Subtype.fintype F (fun u => u≠0) (fun a => @instDecidableNot (a=0) (Classical.propDecidable _)) _
  refine (Fintype.sum_equiv e.symm
    (fun u : Nonzero F => φ (-(2*d)/4)*φ (kloostermanArgument (1/4) (-(d^2)/4) u.1))
    (fun s : MixedConic d => φ s.1) ?_).symm
  intro u
  rw [show (e.symm u).1=(u.1+d^2/u.1-2*d)/4 from mixedConicEquiv_symm_fst d hd h₂ u,
    ← φ.map_add_eq_mul]
  congr 1
  unfold kloostermanArgument
  have h4 := four_ne_zero_of_two h₂
  field_simp [u.2]
  ring

/-- Pointwise mixed Fourier control for every frequency, without an
average over admissible relative gaps. The gap must be nonzero. -/
theorem norm_mixedLocalFourier_le [CharP F 3] (φ : AddChar F ℂ) {d : F} (hd : d≠0) :
    ‖mixedLocalFourier φ d‖≤2*Real.sqrt (Fintype.card F : ℝ) := by
  have hodd : ringChar F≠2 := by rw [ringChar.eq F 3]; decide
  have h₂ : (2:F)≠0 := by
    have h3 : (3:F)=0 := CharP.cast_eq_zero F 3
    have he : (2:F) = -1 := by linear_combination h3
    rw [he]
    exact neg_ne_zero.mpr one_ne_zero
  by_cases hφ : φ=1
  · subst φ
    have h := sum_two_shifted_quadratic_chars hodd (0:F) d
    rw [ite_eq_right (Ne.symm hd),zero_sub] at h
    have he : mixedLocalFourier (1 : AddChar F ℂ) d=(-1:ℂ) := by
      simp only [mixedLocalFourier,shiftedQuadraticCorrelation,one_apply,mul_one,chiC,← Int.cast_mul,
        ← Int.cast_sum]
      exact_mod_cast (by simpa only [add_zero] using h :
        (∑ x : F, quadraticChar F x*quadraticChar F (x+d))=(-1:ℤ))
    rw [he,norm_neg,norm_one]
    have hq : 1≤(Fintype.card F : ℝ) := by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    have hs : 1≤Real.sqrt (Fintype.card F : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq
    linarith
  · rw [mixedLocalFourier_eq_kloosterman hodd h₂ φ hφ hd,norm_mul,φ.norm_apply,one_mul]
    have h4 := four_ne_zero_of_two h₂
    exact OddTwin.CartierTwoPoleTernaryWeil.norm_kloostermanSum_le φ hφ
      (div_ne_zero one_ne_zero h4) (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd)) h4)

def mixedSymbol (d x : F) : ℂ := chiC x*chiC (x+d)

theorem norm_mixedSymbol_le_one (d x : F) : ‖mixedSymbol d x‖≤1 := by
  have hx (y : F) : ‖chiC y‖≤1 := by
    rcases quadraticChar_isQuadratic F y with h | h | h <;> simp [chiC,h]
  rw [mixedSymbol,norm_mul]
  exact (mul_le_mul (hx x) (hx (x+d)) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem norm_mixedSymbol_fourier_le [CharP F 3] {d : F} (hd : d≠0) (ψ : AddChar F ℂ) :
    ‖fourier (mixedSymbol d) ψ‖≤2*Real.sqrt (Fintype.card F : ℝ)/(Fintype.card F : ℝ) := by
  have he : fourier (mixedSymbol d) ψ=mixedLocalFourier (-ψ) d/(Fintype.card F : ℂ) := by
    unfold fourier mixedSymbol mixedLocalFourier shiftedQuadraticCorrelation
    rw [Fintype.expect_eq_sum_div_card]
    simp only [AddChar.neg_apply',ψ.inv_apply_eq_conj,mul_right_comm]
  rw [he,Complex.norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_mixedLocalFourier_le (-ψ) hd) (by positivity)

end

end OddTwin.SharedPrimeTernaryFourier
