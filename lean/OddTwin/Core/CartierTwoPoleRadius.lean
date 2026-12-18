module

public import OddTwin.Core.CartierTwoPoleCoefficients
public import OddTwin.Core.CartierRayRootPrimeBound

import Mathlib.Tactic

/-!
# Elementary reciprocal-root bounds for the exact two-linear-pole ray

The finite Kloosterman trace is real, with absolute value at most
q-1 by direct summation. This yields a strict uniform full-field
radius below q; if q ≤ 5 the same elementary bound already forces
the square-root radius. The general square-root estimate for
Kloosterman sums is not assumed here.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical ComplexConjugate
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients
open OddTwin.CartierLogRayCharacter (rayPrimeValue_twistedLog)
open OddTwin.CartierCanonicalLogMaskFourier (residueLogChar)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase)
open OddTwin.CartierSmoothPrimeSlots (usablePrimes mem_usablePrimes_iff)
open OddTwin.CartierRayRootPrimeBound (norm_usableRayPrimeSum_mul_le_of_roots)

namespace OddTwin.CartierTwoPoleRadius

noncomputable section

variable {F : Type*} [Field F]

def nonzeroNegEquiv : Equiv.Perm (Nonzero F) where
  toFun x := ⟨-x.1,neg_ne_zero.mpr x.2⟩
  invFun x := ⟨-x.1,neg_ne_zero.mpr x.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)

theorem kloostermanArgument_neg (α β x : F) :
    kloostermanArgument α β (-x) = -(kloostermanArgument α β x) := by
  simp only [kloostermanArgument,mul_neg,div_neg]
  ring

section ComplexAlgebra

theorem complex_eq_realCast_of_im_zero {w : ℂ} (hi : w.im=0) :
    (w.re : ℂ)=w := by
  apply Complex.ext <;> simp [hi]

theorem norm_eq_abs_re_of_im_zero {w : ℂ} (hi : w.im=0) :
    ‖w‖=|w.re| := by
  rw [← complex_eq_realCast_of_im_zero hi,Complex.norm_real,Complex.ofReal_re,Real.norm_eq_abs]

theorem quadratic_root_coordinates {q s : ℝ} {w : ℂ}
    (h : w^2+(s:ℂ)*w+(q:ℂ)=0) :
    w.re^2-w.im^2+s*w.re+q=0 ∧ (2*w.re+s)*w.im=0 := by
  constructor
  · have e := congrArg Complex.re h
    simp [pow_two,Complex.mul_re] at e
    simpa only [pow_two] using e
  · have e := congrArg Complex.im h
    simp [pow_two,Complex.mul_im] at e
    nlinarith only [e]

theorem norm_quadratic_root_eq_sqrt_of_nonreal {q s : ℝ} {w : ℂ}
    (h : w^2+(s:ℂ)*w+(q:ℂ)=0) (hi : w.im≠0) :
    ‖w‖=Real.sqrt q := by
  obtain ⟨he,hI⟩ := quadratic_root_coordinates h
  have hlin := (mul_eq_zero.mp hI).resolve_right hi
  have hN : w.re^2+w.im^2=q := by
    nlinarith only [he,congrArg (fun x : ℝ => w.re*x) hlin]
  rw [Complex.norm_def,Complex.normSq_apply]
  congr 1
  simpa only [pow_two] using hN

theorem norm_quadratic_root_le_max {q s : ℝ} (hq : 0<q) {w : ℂ}
    (h : w^2+(s:ℂ)*w+(q:ℂ)=0) :
    ‖w‖≤max |s| (Real.sqrt q) := by
  by_cases hi : w.im=0
  · have he := (quadratic_root_coordinates h).1
    have hl : w.re^2 < -(s*w.re) := by simp [hi] at he; linarith
    have hu := hl.trans_le (neg_le_abs (s*w.re))
    rw [abs_mul,← sq_abs w.re,pow_two] at hu
    rw [norm_eq_abs_re_of_im_zero hi]
    exact (lt_of_mul_lt_mul_right hu (abs_nonneg _)).le.trans (le_max_left _ _)
  · rw [norm_quadratic_root_eq_sqrt_of_nonreal h hi]
    exact le_max_right _ _

theorem norm_quadratic_root_eq_sqrt_of_trace {q s : ℝ} {w : ℂ}
    (h : w^2+(s:ℂ)*w+(q:ℂ)=0) (hs : s^2≤4*q) :
    ‖w‖=Real.sqrt q := by
  by_cases hi : w.im=0
  · have he := (quadratic_root_coordinates h).1
    rw [hi,zero_pow (by decide),sub_zero] at he
    have hsquare : (2*w.re+s)^2=s^2-4*q := by nlinarith only [he]
    have hz : (2*w.re+s)^2=0 := by nlinarith only [hs,hsquare,sq_nonneg (2*w.re+s)]
    have hl : 2*w.re+s=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hz)
    have hN : w.re^2=q := by nlinarith only [he,congrArg (fun a : ℝ => a*w.re) hl]
    rw [Complex.norm_def,Complex.normSq_apply,hi,mul_zero,add_zero,← pow_two,hN]
  · exact norm_quadratic_root_eq_sqrt_of_nonreal h hi

end ComplexAlgebra

variable [Fintype F]

theorem card_nonzero : Fintype.card (Nonzero F)=Fintype.card F-1 := by
  let e : Nonzero F ≃ ↥((Finset.univ : Finset F).erase 0) :=
    { toFun := fun u => ⟨u.1,by simp [u.2]⟩
      invFun := fun u => ⟨u.1,(Finset.mem_erase.mp u.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

theorem norm_kloostermanSum_le (φ : AddChar F ℂ) (α β : F) :
    ‖kloostermanSum φ α β‖≤(Fintype.card F : ℝ)-1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,card_nonzero]
  rw [Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos (α := F))),Nat.cast_one]

theorem star_addChar_value (φ : AddChar F ℂ) (x : F) : conj (φ x)=φ (-x) := by
  rw [φ.map_neg_eq_inv,Complex.inv_def,← Complex.sq_norm,φ.norm_apply,one_pow,inv_one]
  simp

theorem kloostermanSum_conj (φ : AddChar F ℂ) (α β : F) :
    conj (kloostermanSum φ α β)=kloostermanSum φ α β := by
  rw [kloostermanSum,map_sum]
  simp only [star_addChar_value,← kloostermanArgument_neg]
  exact Equiv.sum_comp (nonzeroNegEquiv (F := F))
    (fun x : Nonzero F => φ (kloostermanArgument α β x.1))

theorem kloostermanSum_im (φ : AddChar F ℂ) (α β : F) :
    (kloostermanSum φ α β).im=0 := by
  have h := congrArg Complex.im (kloostermanSum_conj φ α β)
  rw [Complex.conj_im] at h
  linarith

theorem twoPole_normalized_root_equation (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) {w : ℂ} (hw₀ : w≠0)
    (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    w=1 ∨
      (w/polePhaseScale φ (-k.eval 0) (k.eval 1))^2 +
        kloostermanSum φ (-k.eval 0) (k.eval 1)*(w/polePhaseScale φ (-k.eval 0) (k.eval 1)) +
        (Fintype.card F : ℂ)=0 := by
  let L := rayLPolynomial (twoPoleLogRay φ k)
  let z := polePhaseScale φ (-k.eval 0) (k.eval 1)
  let K := kloostermanSum φ (-k.eval 0) (k.eval 1)
  let q : ℂ := Fintype.card F
  have hz : z≠0 := (φ.val_isUnit _).ne_zero
  let : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw₀)
  have he := (eval₂_reverse_eq_zero_iff (RingHom.id ℂ) w⁻¹ L).mp (by
    rw [invOf_eq_inv,inv_inv,eval₂_id]
    exact isRoot_of_mem_roots hw)
  rw [eval₂_id] at he
  rw [show L=rayLPolynomial (twoPoleLogRay φ k) from rfl,
    twoPoleLogRay_LPolynomial_eq φ hφ k h₀ h₁,eval_mul,eval_sub,eval_one,eval_X] at he
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  · right
    simp only [eval_add,eval_mul,eval_pow,eval_one,eval_C,eval_X] at h
    change 1+z*K*w⁻¹+q*z^2*(w⁻¹)^2=0 at h
    change (w/z)^2+K*(w/z)+q=0
    field_simp [hw₀] at h
    field_simp [hz]
    linear_combination h

/-- For all finite fields this supplies a uniform bound without using
Weil; for q ≥ 3 the maximum simplifies to q-1. -/
theorem twoPole_inverseRoot_norm_le_max (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) {w : ℂ}
    (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤max ((Fintype.card F : ℝ)-1) (Real.sqrt (Fintype.card F : ℝ)) := by
  let q : ℝ := Fintype.card F
  let z := polePhaseScale φ (-k.eval 0) (k.eval 1)
  let K := kloostermanSum φ (-k.eval 0) (k.eval 1)
  have hq : (1:ℝ)≤q := by
    change (1:ℝ)≤(Fintype.card F:ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)))
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  by_cases hzero : w=0
  · rw [hzero,norm_zero]
    exact (Real.sqrt_nonneg _).trans (le_max_right _ _)
  rcases twoPole_normalized_root_equation φ hφ k h₀ h₁ hzero hw with h1|h
  · rw [h1,norm_one]
    have hs : (1:ℝ)≤Real.sqrt q := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
    exact hs.trans (le_max_right _ _)
  · have hK := kloostermanSum_im φ (-k.eval 0) (k.eval 1)
    have hh : (w/z)^2+(K.re:ℂ)*(w/z)+(q:ℂ)=0 := by
      rw [complex_eq_realCast_of_im_zero hK,show (q:ℂ)=(Fintype.card F : ℂ) by simp [q]]
      exact h
    have hb := norm_quadratic_root_le_max hq₀ hh
    rw [norm_div,show ‖z‖=1 from φ.norm_apply _,div_one,← norm_eq_abs_re_of_im_zero hK] at hb
    exact hb.trans (max_le_max_right _ (norm_kloostermanSum_le φ _ _))

theorem twoPole_inverseRoot_norm_le_card_sub_one (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (hq : 3≤Fintype.card F) {w : ℂ}
    (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤(Fintype.card F : ℝ)-1 := by
  refine (twoPole_inverseRoot_norm_le_max φ hφ k h₀ h₁ hw).trans (max_le le_rfl ?_)
  have hqR : (3:ℝ)≤Fintype.card F := by exact_mod_cast hq
  apply (Real.sqrt_le_iff).mpr
  have hq₀ : (0:ℝ)≤Fintype.card F := Nat.cast_nonneg _
  exact ⟨by linarith,by nlinarith only [mul_nonneg hq₀ (sub_nonneg.mpr hqR)]⟩

/-- In the small fields this is a genuine square-root bound from the
explicit finite polynomial, not a supplied RH hypothesis. -/
theorem twoPole_inverseRoot_norm_le_sqrt_of_card_le_five
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (hq₅ : Fintype.card F≤5) {w : ℂ}
    (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤Real.sqrt (Fintype.card F : ℝ) := by
  let q : ℝ := Fintype.card F
  let z := polePhaseScale φ (-k.eval 0) (k.eval 1)
  let K := kloostermanSum φ (-k.eval 0) (k.eval 1)
  have hq : (1:ℝ)≤q := by
    change (1:ℝ)≤(Fintype.card F:ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)))
  have hqR₅ : q≤5 := by
    change (Fintype.card F : ℝ)≤5
    exact_mod_cast hq₅
  by_cases hzero : w=0
  · simpa only [hzero,norm_zero] using Real.sqrt_nonneg q
  rcases twoPole_normalized_root_equation φ hφ k h₀ h₁ hzero hw with h1|h
  · rw [h1,norm_one]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
  · have hK := kloostermanSum_im φ (-k.eval 0) (k.eval 1)
    have hh : (w/z)^2+(K.re:ℂ)*(w/z)+(q:ℂ)=0 := by
      rw [complex_eq_realCast_of_im_zero hK,show (q:ℂ)=(Fintype.card F : ℂ) by simp [q]]
      exact h
    have hb : |K.re|≤q-1 := by
      rw [← norm_eq_abs_re_of_im_zero hK]
      exact norm_kloostermanSum_le φ _ _
    have hb₂ : K.re^2≤4*q := by
      rw [← sq_abs K.re]
      refine (pow_le_pow_left₀ (abs_nonneg _) hb _).trans ?_
      nlinarith only [hq,mul_nonneg (show 0≤q by linarith) (sub_nonneg.mpr hqR₅)]
    have he := norm_quadratic_root_eq_sqrt_of_trace hh hb₂
    rw [norm_div,show ‖z‖=1 from φ.norm_apply _,div_one] at he
    exact he.le

/-- The actual small-field two-pole prime sum, including the
literal excluded-prime cost and the smaller prime powers. -/
theorem norm_twoPole_logPrimeSum_mul_le_of_card_le_five
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (hq₅ : Fintype.card F≤5)
    {E : F[X]} (hE : E≠0) {d : ℕ} (hd : 0<d) :
    (d:ℝ)*‖∑ P ∈ usablePrimes E d,
      logPhase polePair polePair_monic (residueLogChar φ polePair k) P‖ ≤
      4*(Real.sqrt (Fintype.card F:ℝ))^d+2*(Fintype.card F:ℝ)^(d/2)+E.natDegree := by
  have hR := norm_usableRayPrimeSum_mul_le_of_roots twoPoleConductor_monic hE
    (twoPoleLogRay_ne_one φ hφ k h₀) hd (Real.sqrt_nonneg _)
    (fun _ hw => twoPole_inverseRoot_norm_le_sqrt_of_card_le_five φ hφ k h₀ h₁ hq₅ hw)
  have hs : (∑ P ∈ usablePrimes E d, rayPrimeValue twoPoleConductor (twoPoleLogRay φ k) P) =
      ∑ P ∈ usablePrimes E d, logPhase polePair polePair_monic (residueLogChar φ polePair k) P := by
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [twoPoleLogRay,rayPrimeValue_twistedLog,rayPrimeValue,
      dite_eq_left ⟨(mem_usablePrimes_iff.mp hP).1,isCoprime_one_left⟩,MonoidHom.one_apply,mul_one]
  simpa only [hs,twoPoleConductor_natDegree,add_zero,Nat.cast_ofNat] using hR


end

end OddTwin.CartierTwoPoleRadius
