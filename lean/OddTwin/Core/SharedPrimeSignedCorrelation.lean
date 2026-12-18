module

public import OddTwin.Core.AnchoredDerivativeJets
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic
import all OddTwin.Core.CartierWronskian

/-!
# Signed correlation of two affine factors at a shared residue prime

A common prime of the two Wronskians is not automatically an
obstruction: the relevant degeneracy is equality of the two affine
roots. The untwisted complete sum and the Fourier second moment across
the root gap are exact. The literal marked equations identify this
gap by a fixed cross determinant.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierWronskian (wronskian)
open OddTwin.LocalDerivativeJets (rowWronskian)
open OddTwin.AnchoredDerivativeJets (MarkedAnchorPair cube_dvd_of_dvd_and_square_jet)
open OddTwin.TwoCopyWronskian (fixedNumerator dvd_fixedNumerator_of_dvd_wronskians)

noncomputable section

namespace OddTwin.SharedPrimeSignedCorrelation

section FiniteField

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The complete shift autocorrelation of the quadratic character.
In particular two equal affine roots give a correlation of size
`q - 1`, while two distinct affine roots give exactly `-1`. -/
theorem sum_two_shifted_quadratic_chars (hodd : ringChar K ≠ 2) (a b : K) :
    (∑ x : K, quadraticChar K (x+a) * quadraticChar K (x+b)) =
      (if a = b then (Fintype.card K : ℤ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    have he := Equiv.sum_comp (Equiv.addRight a) (fun x : K => quadraticChar K x * quadraticChar K x)
    rw [show (∑ x : K, quadraticChar K (x+a)*quadraticChar K (x+a)) = _ from he]
    rw [Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ (0 : K))]
    simp only [MulChar.map_zero, mul_zero, add_zero]
    calc
      _ = ∑ _x ∈ (Finset.univ : Finset K) \ {0}, (1 : ℤ) :=
        Finset.sum_congr rfl fun x hx => by
          rw [← pow_two, quadraticChar_sq_one (by simpa only [Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_singleton, true_and] using hx)]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Finset.card_singleton,
          Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]
  · rw [ite_eq_right hab, zero_sub]
    let d := a-b
    have hd : d ≠ 0 := sub_ne_zero.mpr hab
    let e : K ≃ K := (Equiv.mulLeft₀ d hd).trans (Equiv.subRight a)
    rw [← e.sum_comp]
    have hxy (x : K) : e x+a = d*x ∧ e x+b = (-d)*(1-x) := by
      change d*x-a+a=d*x ∧ d*x-a+b=(-d)*(1-x)
      constructor <;> dsimp [d] <;> ring
    have hterm (x : K) :
        quadraticChar K (e x+a) * quadraticChar K (e x+b) =
          quadraticChar K (-1) * (quadraticChar K x * quadraticChar K (1-x)) := by
      rw [(hxy x).1, (hxy x).2, neg_eq_neg_one_mul d, map_mul, map_mul, map_mul]
      calc
        _ = (quadraticChar K d)^2 * (quadraticChar K (-1) *
          (quadraticChar K x * quadraticChar K (1-x))) := by ring
        _ = _ := by rw [quadraticChar_sq_one hd, one_mul]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← jacobiSum]
    have hinv : (quadraticChar K)⁻¹ = quadraticChar K :=
      inv_eq_of_mul_eq_one_right (by
        simpa only [pow_two] using (quadraticChar_isQuadratic K).sq_eq_one)
    have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hodd)
    rw [hinv] at hJ
    rw [hJ, mul_neg, ← pow_two, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]

abbrev chiC (x : K) : ℂ := (quadraticChar K x : ℂ)

private theorem sum_two_shifted_quadratic_chars_complex (hodd : ringChar K ≠ 2) (x y : K) :
    (∑ a : K, chiC (x+a) * chiC (y+a)) =
      (if x = y then (Fintype.card K : ℂ) else 0) - 1 := by
  have hs := sum_two_shifted_quadratic_chars hodd x y
  by_cases h : x = y
  · rw [ite_eq_left h] at hs ⊢
    exact_mod_cast (by simpa only [add_comm x, add_comm y] using hs :
      (∑ a : K, quadraticChar K (x+a) * quadraticChar K (y+a)) = (Fintype.card K : ℤ) - 1)
  · rw [ite_eq_right h, zero_sub] at hs ⊢
    exact_mod_cast (by simpa only [add_comm x, add_comm y] using hs :
      (∑ a : K, quadraticChar K (x+a) * quadraticChar K (y+a)) = -1)

/-- The shifted Fourier/Jacobi kernel acting on the first residue
weight. For the mixed signed factor use `f(t) = χ(t) ψ(t)`. -/
def shiftedQuadraticCorrelation (f : K → ℂ) (a : K) : ℂ :=
  ∑ x : K, f x * chiC (x+a)

private theorem conjugate_chiC (x : K) : star (chiC x) = chiC x := by
  simp

/-- Exact second moment over the relative affine root. The input may
include an additive Fourier phase. This is not a pointwise twisted
Weil bound. -/
theorem shifted_quadratic_correlation_normSq_sum (hodd : ringChar K ≠ 2) (f : K → ℂ) :
    (∑ a : K, Complex.normSq (shiftedQuadraticCorrelation f a)) =
      (Fintype.card K : ℝ) * (∑ x : K, Complex.normSq (f x)) -
        Complex.normSq (∑ x : K, f x) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, ← Complex.star_def]
  have hpair (a : K) :
      shiftedQuadraticCorrelation f a * star (shiftedQuadraticCorrelation f a) =
        ∑ x : K, ∑ y : K, (f x * star (f y)) * (chiC (x+a) * chiC (y+a)) := by
    rw [shiftedQuadraticCorrelation, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul, conjugate_chiC]
    ring
  simp_rw [hpair]
  have hx (x : K) :
      (∑ a : K, ∑ y : K, (f x * star (f y)) * (chiC (x+a) * chiC (y+a))) =
        ∑ y : K, (f x * star (f y)) *
          ((if x = y then (Fintype.card K : ℂ) else 0)-1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, sum_two_shifted_quadratic_chars_complex hodd]
  rw [Finset.sum_comm]
  simp_rw [hx, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Define the actual mixed local Fourier coefficient with two affine
quadratic residue factors (the first root translated to zero). -/
def mixedLocalFourier (ψ : AddChar K ℂ) (a : K) : ℂ :=
  shiftedQuadraticCorrelation (fun x => chiC x * ψ x) a

private theorem mixedInput_normSq_sum (ψ : AddChar K ℂ) :
    (∑ x : K, Complex.normSq (chiC x * ψ x)) = (Fintype.card K : ℝ)-1 := by
  rw [Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ (0 : K))]
  simp only [chiC, MulChar.map_zero, Int.cast_zero, zero_mul, Complex.normSq_zero, add_zero]
  trans ∑ _x ∈ (Finset.univ : Finset K) \ {0}, (1 : ℝ)
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x ≠ 0 := by
      simpa only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] using hx
    have hψ : Complex.normSq (ψ x) = 1 := by
      rw [Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow]
    rw [Complex.normSq_mul, hψ, mul_one]
    rcases quadraticChar_dichotomy hx' with h | h <;> norm_num [chiC, h, Complex.normSq_intCast]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_singleton, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),
      Nat.cast_one]

/-- A square-root-on-average bound for the actual translated mixed
quadratic factor, uniform in the additive twist. -/
theorem mixedLocalFourier_normSq_sum_le (hodd : ringChar K ≠ 2) (ψ : AddChar K ℂ) :
    (∑ a : K, Complex.normSq (mixedLocalFourier ψ a)) ≤
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ)-1) := by
  simp only [mixedLocalFourier, shifted_quadratic_correlation_normSq_sum hodd]
  rw [mixedInput_normSq_sum]
  exact sub_le_self _ (Complex.normSq_nonneg _)


/-- For a nonprincipal additive phase, the shifted mixed factor has
the exact second moment q(q−2) across all root gaps. -/
theorem mixedLocalFourier_normSq_sum_nonprincipal (hodd : ringChar K ≠ 2)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ a : K, Complex.normSq (mixedLocalFourier ψ a)) =
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ)-2) := by
  let χ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
    (quadraticChar_ne_one hodd)
  have hg := gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
  rw [← star_gaussSum_eq, Complex.star_def, Complex.mul_conj] at hg
  have hG : Complex.normSq (∑ x : K, chiC x*ψ x) = Fintype.card K := by
    apply Complex.ofReal_injective
    change (Complex.normSq (gaussSum χ ψ) : ℂ) = _
    simpa only [Complex.ofReal_natCast] using hg
  simp only [mixedLocalFourier, shifted_quadratic_correlation_normSq_sum hodd, mixedInput_normSq_sum, hG]
  ring

/-- Translate the root of the first affine factor to zero. The additive
phase and leading coefficients contribute only constant unit phases. -/
theorem sum_two_affine_twisted_eq (ψ : AddChar K ℂ) {a c : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (b d : K) :
    (∑ x : K, chiC (a*x+b) * chiC (c*x+d) * ψ x) =
      (chiC (a*c)*ψ (-(b/a))) * mixedLocalFourier ψ (d/c-b/a) := by
  let e : K ≃ K := Equiv.subRight (b/a)
  have he := Equiv.sum_comp e (fun x : K => chiC (a*x+b)*chiC (c*x+d)*ψ x)
  rw [← he, mixedLocalFourier, shiftedQuadraticCorrelation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change chiC (a*(x-b/a)+b)*chiC (c*(x-b/a)+d)*ψ (x-b/a) = _
  rw [show a*(x-b/a)+b = a*x by field_simp; ring,
    show c*(x-b/a)+d = c*(x+(d/c-b/a)) by field_simp; ring,
    sub_eq_add_neg x, AddChar.map_add_eq_mul]
  simp only [chiC, map_mul, Int.cast_mul]
  ring

/-- For the mixed local Fourier magnitude, the normalized root gap is
the only relevant information in two affine forms with unit slopes. -/
theorem two_affine_twisted_normSq (ψ : AddChar K ℂ) {a c : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (b d : K) :
    Complex.normSq (∑ x : K, chiC (a*x+b) * chiC (c*x+d) * ψ x) =
      Complex.normSq (mixedLocalFourier ψ (d/c-b/a)) := by
  rw [sum_two_affine_twisted_eq ψ ha hc, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (ψ _), AddChar.norm_apply, one_pow, mul_one]
  rcases quadraticChar_dichotomy (mul_ne_zero ha hc) with h | h <;>
    norm_num [chiC, h, Complex.normSq_intCast]

omit [Fintype K] [DecidableEq K] in
/-- Inversion of the varying mark unit produces distinct gaps on the
actual nonzero-coefficient residue model. -/
theorem inverse_mark_gap_injective {k : K} (hk : k ≠ 0) (b : K) :
    Function.Injective (fun u : Kˣ => k * (b⁻¹-(u : K)⁻¹)) := by
  intro u v h
  exact Units.ext (inv_injective (sub_right_injective (mul_left_cancel₀ hk h)))

/-- In a varying right-mark residue, one field gap is missing but there
is no multiplicity loss. This gives a uniform second-moment estimate
for the mixed **two-factor** character with any fixed additive twist. -/
theorem mixedLocalFourier_normSq_sum_over_mark_units_le (hodd : ringChar K ≠ 2)
    (ψ : AddChar K ℂ) {k : K} (hk : k ≠ 0) (b : K) :
    (∑ u : Kˣ, Complex.normSq (mixedLocalFourier ψ (k*(b⁻¹-(u : K)⁻¹)))) ≤
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ)-1) := by
  rw [← Finset.sum_image (f := fun a => Complex.normSq (mixedLocalFourier ψ a))
    (s := Finset.univ) (inverse_mark_gap_injective hk b).injOn]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Complex.normSq_nonneg _)).trans (mixedLocalFourier_normSq_sum_le hodd ψ)

/-- Multiplication by a unit after the Frobenius automorphism, viewed
as the common additive change of the free residue block. -/
def sharedFrobeniusResidueEquiv (p : ℕ) [ExpChar K p] [PerfectRing K p]
    (β : Kˣ) : K ≃+ K :=
  (frobeniusEquiv K p).toAddEquiv.trans
    { toEquiv := Equiv.mulLeft₀ (β : K) β.ne_zero, map_add' := mul_add _ }

omit [Fintype K] [DecidableEq K] in
theorem sharedFrobeniusResidueEquiv_apply (p : ℕ) [ExpChar K p] [PerfectRing K p]
    (β : Kˣ) (x : K) : sharedFrobeniusResidueEquiv p β x = (β : K)*x^p := rfl

/-- On a complete residue field, a fixed common Frobenius perturbation
transports the additive phase and does not change the relative roots. -/
theorem two_affine_frobenius_twisted_normSq (p : ℕ) [ExpChar K p] [PerfectRing K p]
    (β : Kˣ) (ψ : AddChar K ℂ) {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) (b d : K) :
    Complex.normSq (∑ x : K, chiC (a*((β : K)*x^p)+b) *
      chiC (c*((β : K)*x^p)+d) * ψ x) =
      Complex.normSq (mixedLocalFourier
        (ψ.compAddMonoidHom (sharedFrobeniusResidueEquiv p β).symm.toAddMonoidHom) (d/c-b/a)) := by
  let e := sharedFrobeniusResidueEquiv p β
  let ψ' := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  have he := e.toEquiv.sum_comp
    (fun x => chiC (a*x+b)*chiC (c*x+d)*ψ' x)
  have hx (x : K) : ψ' (e x) = ψ x := by
    change ψ (e.symm (e x)) = _
    rw [AddEquiv.symm_apply_apply]
  have he' : (∑ x : K, chiC (a*(e x)+b)*chiC (c*(e x)+d)*ψ' (e x)) =
      ∑ x : K, chiC (a*x+b)*chiC (c*x+d)*ψ' x := he
  simp only [hx] at he'
  simp only [e, sharedFrobeniusResidueEquiv_apply] at he'
  exact (congrArg Complex.normSq he').trans (two_affine_twisted_normSq ψ' ha hc b d)

end FiniteField

section WrappingRows

variable {F : Type*} [Field F] {N : ℕ}

/-- The fixed determinant controlling whether the two cofactor residue
signs have the same root. -/
def markedCrossDet (s : MarkedAnchorPair F N) : F[X] :=
  s.C₁₀*s.rightMultiplier - s.C₂₀*s.leftMultiplier

/-- The literal marked equations simplify the fixed determinant to the
source shift times the difference of the original marks. -/
theorem markedCrossDet_eq (s : MarkedAnchorPair F N) :
    markedCrossDet s = s.H * (s.E₂-s.E₁) := by
  have ha := s.anchor_left
  have hb := s.anchor_right
  change s.C₁₀ * (s.E₂*s.J₁) - s.C₂₀ * (s.E₁*s.J₂) = _
  linear_combination s.E₂*ha - s.E₁*hb

/-- The same cross determinant is obtained on every literal paired row. -/
theorem marked_row_cross_eq (s : MarkedAnchorPair F N) (z : s.Rows) :
    z.val.2.1*s.rightMultiplier - z.val.2.2*s.leftMultiplier = markedCrossDet s := by
  obtain ⟨x, rfl⟩ := s.rowsEquivBox.surjective z
  rw [s.rowsEquivBox_left, s.rowsEquivBox_right, markedCrossDet]
  ring

/-- The earlier cleared numerator itself is a single Wronskian of
the cross determinant. -/
theorem fixedNumerator_eq_cross_wronskian (D G₁ G₂ C₁ C₂ : F[X]) :
    fixedNumerator D G₁ G₂ C₁ C₂ = wronskian (D*G₁*G₂) (C₁*G₂-C₂*G₁) := by
  simp only [fixedNumerator, OddTwin.CartierWronskian.wronskian, derivative_sub, derivative_mul]
  ring

/-- Simple shared Wronskian divisibility upgrades an affine-root
collision from `π | E₂−E₁` to `π² | E₂−E₁`. -/
theorem square_dvd_mark_difference_of_shared_root (s : MarkedAnchorPair F N)
    {π D : F[X]} (hs : π.Separable)
    (hDG : IsCoprime π (D*s.leftMultiplier*s.rightMultiplier)) (hH : IsCoprime π s.H)
    (z : s.Rows) (h₁ : π ∣ wronskian (D*s.leftMultiplier) z.val.2.1)
    (h₂ : π ∣ wronskian (D*s.rightMultiplier) z.val.2.2)
    (hroot : π ∣ markedCrossDet s) : π^2 ∣ s.E₂-s.E₁ := by
  obtain ⟨x, rfl⟩ := s.rowsEquivBox.surjective z
  rw [s.rowsEquivBox_left] at h₁
  rw [s.rowsEquivBox_right] at h₂
  have hW := dvd_fixedNumerator_of_dvd_wronskians h₁ h₂
  rw [fixedNumerator_eq_cross_wronskian] at hW
  change π ∣ wronskian (D*s.leftMultiplier*s.rightMultiplier) (markedCrossDet s) at hW
  obtain ⟨b, hb⟩ := hroot
  let T := D*s.leftMultiplier*s.rightMultiplier
  have hp : π ∣ T * π.derivative * b := by
    rw [hb, OddTwin.CartierWronskian.wronskian, derivative_mul] at hW
    convert dvd_sub hW (dvd_mul_right π (T*b.derivative - T.derivative*b)) using 1
    dsimp [T]
    ring
  have hbb : π ∣ b := (hDG.mul_right hs).dvd_of_dvd_mul_left hp
  have hdet : π^2 ∣ markedCrossDet s := by
    rw [hb, pow_two]
    exact mul_dvd_mul_left _ hbb
  rw [markedCrossDet_eq] at hdet
  exact (hH.pow_left (m := 2)).dvd_of_dvd_mul_left hdet

/-- With simultaneous square jets, the actual same-root obstruction
forces three powers of the prime in the marked difference. -/
theorem cube_dvd_mark_difference_of_shared_root_and_square_jets (s : MarkedAnchorPair F N)
    {π D : F[X]} (hπ : π.Monic) (hs : π.Separable) (hodd : (2 : F) ≠ 0)
    (hDG : IsCoprime π (D*s.leftMultiplier*s.rightMultiplier)) (hH : IsCoprime π s.H)
    (z : s.Rows) (h₁ : π^2 ∣ wronskian (D*s.leftMultiplier) z.val.2.1)
    (h₂ : π^2 ∣ wronskian (D*s.rightMultiplier) z.val.2.2)
    (hroot : π ∣ markedCrossDet s) : π^3 ∣ s.E₂-s.E₁ := by
  obtain ⟨x, rfl⟩ := s.rowsEquivBox.surjective z
  rw [s.rowsEquivBox_left] at h₁
  rw [s.rowsEquivBox_right] at h₂
  have hW := dvd_fixedNumerator_of_dvd_wronskians h₁ h₂
  rw [fixedNumerator_eq_cross_wronskian] at hW
  have hjet : π^2 ∣ rowWronskian (D*s.leftMultiplier*s.rightMultiplier) (markedCrossDet s) := by
    rw [← dvd_neg]
    convert hW using 1
    simp only [rowWronskian, OddTwin.CartierWronskian.wronskian, markedCrossDet, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hdet := cube_dvd_of_dvd_and_square_jet hπ hs hDG hodd hroot hjet
  rw [markedCrossDet_eq] at hdet
  exact (hH.pow_left (m := 3)).dvd_of_dvd_mul_left hdet


section Residue

variable {K : Type*} [Field K]

/-- The same-root condition for the actual two marked cofactors is
exactly divisibility of the marked cross determinant. -/
theorem marked_residue_roots_equal_iff {π : F[X]} [Fact (Irreducible π)]
    (s : MarkedAnchorPair F N) (z : s.Rows)
    (h₁ : ¬π ∣ s.leftMultiplier) (h₂ : ¬π ∣ s.rightMultiplier) :
    AdjoinRoot.mk π z.val.2.1 / AdjoinRoot.mk π s.leftMultiplier =
      AdjoinRoot.mk π z.val.2.2 / AdjoinRoot.mk π s.rightMultiplier ↔
      π ∣ markedCrossDet s := by
  rw [← AdjoinRoot.mk_eq_zero, ← marked_row_cross_eq s z, map_sub, map_mul, map_mul, sub_eq_zero,
    div_eq_div_iff (AdjoinRoot.mk_eq_zero.not.mpr h₁) (AdjoinRoot.mk_eq_zero.not.mpr h₂)]

/-- The normalized affine gap is a fixed nonzero scalar times the
difference of two inverse mark residues. No cofactor distribution is
assumed; the marked equations force the displayed identity. -/
theorem marked_normalized_residue_gap (φ : F[X] →+* K)
    (s : MarkedAnchorPair F N) (z : s.Rows)
    (hE₁ : φ s.E₁ ≠ 0) (hE₂ : φ s.E₂ ≠ 0) (hJ₁ : φ s.J₁ ≠ 0) (hJ₂ : φ s.J₂ ≠ 0) :
    φ z.val.2.1 / φ s.leftMultiplier - φ z.val.2.2 / φ s.rightMultiplier =
      (φ s.H/(φ s.J₁*φ s.J₂))*((φ s.E₁)⁻¹-(φ s.E₂)⁻¹) := by
  have hl : φ s.leftMultiplier ≠ 0 := by
    rw [MarkedAnchorPair.leftMultiplier, map_mul]
    exact mul_ne_zero hE₁ hJ₂
  have hr : φ s.rightMultiplier ≠ 0 := by
    rw [MarkedAnchorPair.rightMultiplier, map_mul]
    exact mul_ne_zero hE₂ hJ₁
  calc
    _ = φ (z.val.2.1*s.rightMultiplier-z.val.2.2*s.leftMultiplier) /
        (φ s.leftMultiplier*φ s.rightMultiplier) := by
      rw [map_sub, map_mul, map_mul]
      field_simp
    _ = _ := by
      rw [marked_row_cross_eq, markedCrossDet_eq, MarkedAnchorPair.leftMultiplier,
        MarkedAnchorPair.rightMultiplier]
      simp only [map_mul, map_sub]
      field_simp

variable [Fintype K] [DecidableEq K]

/-- The two-factor signed residue sum in the genuine marked row,
with the common Frobenius perturbation in both copies. -/
def markedMixedResidueFourier (φ : F[X] →+* K)
    (s : MarkedAnchorPair F N) (z : s.Rows) (p : ℕ) (β : Kˣ) (ψ : AddChar K ℂ) : ℂ :=
  ∑ x : K, chiC (φ z.val.2.1 - φ s.leftMultiplier*((β : K)*x^p)) *
    chiC (φ z.val.2.2 - φ s.rightMultiplier*((β : K)*x^p)) * ψ x

/-- Actual mixed local Fourier energy after the fixed common short
class/Frobenius shift. The expression reduces to the forced gap of the
two original mark residues. -/
theorem marked_mixed_residue_normSq_eq (φ : F[X] →+* K)
    (s : MarkedAnchorPair F N) (z : s.Rows)
    (hE₁ : φ s.E₁ ≠ 0) (hE₂ : φ s.E₂ ≠ 0) (hJ₁ : φ s.J₁ ≠ 0) (hJ₂ : φ s.J₂ ≠ 0)
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (β : Kˣ) (ψ : AddChar K ℂ) :
    Complex.normSq (markedMixedResidueFourier φ s z p β ψ) =
      Complex.normSq (mixedLocalFourier
        (ψ.compAddMonoidHom (sharedFrobeniusResidueEquiv p β).symm.toAddMonoidHom)
        ((φ s.H/(φ s.J₁*φ s.J₂))*((φ s.E₁)⁻¹-(φ s.E₂)⁻¹))) := by
  have hl : φ s.leftMultiplier ≠ 0 := by
    rw [MarkedAnchorPair.leftMultiplier, map_mul]
    exact mul_ne_zero hE₁ hJ₂
  have hr : φ s.rightMultiplier ≠ 0 := by
    rw [MarkedAnchorPair.rightMultiplier, map_mul]
    exact mul_ne_zero hE₂ hJ₁
  have he := two_affine_frobenius_twisted_normSq p β ψ
    (neg_ne_zero.mpr hl) (neg_ne_zero.mpr hr) (φ z.val.2.1) (φ z.val.2.2)
  have hsign :
      φ z.val.2.2 / -φ s.rightMultiplier - φ z.val.2.1 / -φ s.leftMultiplier =
        φ z.val.2.1 / φ s.leftMultiplier - φ z.val.2.2 / φ s.rightMultiplier := by
    simp only [div_neg]
    ring
  rw [hsign, marked_normalized_residue_gap φ s z hE₁ hE₂ hJ₁ hJ₂] at he
  simpa only [markedMixedResidueFourier, neg_mul, neg_add_eq_sub] using he

/-- Right-mark-residue averaged bound in the literal two-copy rows.
The transverse unit coordinate is the right mark at the tested prime;
the other three mark residues, the shift and the residue phase are
fixed. Unlike a pointwise Weil estimate, it allows the two affine roots
to coincide at one exceptional unit. -/
theorem marked_family_mixed_normSq_sum_le (φ : F[X] →+* K)
    (s : Kˣ → MarkedAnchorPair F N) (z : (u : Kˣ) → (s u).Rows)
    (e j₁ j₂ h : Kˣ)
    (he : ∀ u, φ (s u).E₁ = e) (hu : ∀ u, φ (s u).E₂ = u)
    (hj₁ : ∀ u, φ (s u).J₁ = j₁) (hj₂ : ∀ u, φ (s u).J₂ = j₂) (hh : ∀ u, φ (s u).H = h)
    (hodd : ringChar K ≠ 2) (p : ℕ) [ExpChar K p] [PerfectRing K p]
    (β : Kˣ) (ψ : AddChar K ℂ) :
    (∑ u : Kˣ, Complex.normSq (markedMixedResidueFourier φ (s u) (z u) p β ψ)) ≤
      (Fintype.card K : ℝ)*((Fintype.card K : ℝ)-1) := by
  have hp (u : Kˣ) := marked_mixed_residue_normSq_eq φ (s u) (z u)
    (by rw [he]; exact e.ne_zero) (by rw [hu]; exact u.ne_zero)
    (by rw [hj₁]; exact j₁.ne_zero) (by rw [hj₂]; exact j₂.ne_zero) p β ψ
  simp_rw [hp, he, hu, hj₁, hj₂, hh]
  exact mixedLocalFourier_normSq_sum_over_mark_units_le hodd _
    (div_ne_zero h.ne_zero (mul_ne_zero j₁.ne_zero j₂.ne_zero)) e

end Residue

end WrappingRows

end OddTwin.SharedPrimeSignedCorrelation
