module

public import OddTwin.Core.CartierKloostermanTernary
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Tactic

/-!
# The actual characteristic-three elliptic curve and its prime-radius link

This module does not assume a particular Hasse supplier. The exact
point-count identity is independent of Hasse; the three radius/prime
consequences explicitly take the square-point-count bound for this
specific elliptic family and need no general sheaf assertion.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients OddTwin.CartierTwoPoleRadius
open OddTwin.CartierTwoPoleRadiusSmallFields OddTwin.CartierKloostermanTernary
open OddTwin.CartierLogRayCharacter (rayPrimeValue_twistedLog)
open OddTwin.CartierCanonicalLogMaskFourier (residueLogChar)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase)
open OddTwin.CartierSmoothPrimeSlots (usablePrimes mem_usablePrimes_iff)
open OddTwin.CartierRayRootPrimeBound (norm_usableRayPrimeSum_mul_le_of_roots)

namespace OddTwin.CartierTwoPoleTernaryHasseLink

noncomputable section

variable {F : Type*} [Field F]

/-- The actual Weierstrass cubic y² = x³ + x² - a. -/
def ternaryCurve (a : F) : WeierstrassCurve F := ⟨0,1,0,0,-a⟩

theorem ternaryCurve_equation (a x y : F) :
    (ternaryCurve a).toAffine.Equation x y ↔ x^3+x^2-y^2=a := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y^2+0*x*y+0*y=x^3+1*x^2+0*x+-a ↔ _
  constructor <;> intro h <;> linear_combination -h

theorem ternaryCurve_discriminant [CharP F 3] (a : F) : (ternaryCurve a).Δ=a := by
  rw [WeierstrassCurve.Δ_of_char_three]
  change -(0^2+4*1)^2*(0^2*(-a)+4*1*(-a)-0*0*0+1*0^2-0^2)-8*(2*0+0*0)^3=a
  linear_combination 21*a*CharP.cast_eq_zero F 3

theorem ternaryCurve_isElliptic [CharP F 3] {a : F} (ha : a≠0) :
    (ternaryCurve a).IsElliptic :=
  ⟨by rw [ternaryCurve_discriminant]; exact isUnit_iff_ne_zero.mpr ha⟩

variable [Fintype F] [CharP F 3]

/-- The genuine Mathlib group of rational points, including the
point at infinity, has exactly one extra point beyond the literal
affine fiber count. -/
theorem ternaryCurve_natCard_point {a : F} (ha : a≠0) :
    Nat.card (ternaryCurve a).toAffine.Point = cubicAffineCount a + 1 := by
  let _ := ternaryCurve_isElliptic ha
  rw [Nat.card_congr (ternaryCurve a).toAffine.pointEquiv]
  change Nat.card (Option {xy : F × F // (ternaryCurve a).toAffine.Equation xy.1 xy.2})=_
  rw [Finite.card_option]
  congr 1
  let S := (univ : Finset (F × F)).filter (fun xy => xy.1^3+xy.1^2-xy.2^2=a)
  let e : {xy : F × F // (ternaryCurve a).toAffine.Equation xy.1 xy.2} ≃ S :=
    Equiv.subtypeEquivProp (funext (fun xy => propext <| (ternaryCurve_equation a xy.1 xy.2).trans
      (by simp [S])))
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

theorem cubicTrace_eq_ternaryCurve_point_error {a : F} (ha : a≠0) :
    cubicTrace a =
      (((Nat.card (ternaryCurve a).toAffine.Point:ℝ)-(Fintype.card F+1):ℝ):ℂ) := by
  rw [ternaryCurve_natCard_point ha,cubicTrace]
  push_cast
  ring

/-- One elementary Hasse input, specialized just to these curves. -/
def TernaryHasse (F : Type*) [Field F] [Fintype F] : Prop :=
  ∀ a : F, a≠0 →
    ((Nat.card (ternaryCurve a).toAffine.Point:ℤ)-(Fintype.card F+1))^2≤4*Fintype.card F

/-- Point-count geometry supplies the missing Kloosterman square
bound with the exact two active coefficients and additive phase. -/
theorem norm_kloostermanSum_sq_le_of_ternaryHasse (hH : TernaryHasse F)
    (φ : AddChar F ℂ) (hφ : φ≠1) {α β : F} (hα : α≠0) (hβ : β≠0) :
    ‖kloostermanSum φ α β‖^2≤4*(Fintype.card F : ℝ) := by
  obtain ⟨c,hc0,hc⟩ := exists_frobenius_shift φ hφ
  have ha : -(α*β)/c^3≠0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hα hβ)) (pow_ne_zero _ hc0)
  rw [kloostermanSum_eq_cubicTrace_of_frobenius_shift φ hφ hc0 hc hα,
    cubicTrace_eq_ternaryCurve_point_error ha, Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact_mod_cast hH _ ha

theorem twoPole_inverseRoot_exact_of_ternaryHasse (hH : TernaryHasse F)
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    w=1 ∨ ‖w‖=Real.sqrt (Fintype.card F : ℝ) :=
  twoPole_inverseRoot_eq_one_or_norm_eq_sqrt_of_trace_sq φ hφ k h₀ h₁
    (norm_kloostermanSum_sq_le_of_ternaryHasse hH φ hφ (neg_ne_zero.mpr h₀) h₁) hw

theorem twoPole_inverseRoot_norm_le_of_ternaryHasse (hH : TernaryHasse F)
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤Real.sqrt (Fintype.card F : ℝ) := by
  rcases twoPole_inverseRoot_exact_of_ternaryHasse hH φ hφ k h₀ h₁ hw with h|h
  · rw [h,norm_one,← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  · exact h.le

theorem norm_twoPole_logPrimeSum_mul_le_of_ternaryHasse (hH : TernaryHasse F)
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    {E : F[X]} (hE : E≠0) {d : ℕ} (hd : 0<d) :
    (d:ℝ)*‖∑ P ∈ usablePrimes E d,
      logPhase polePair polePair_monic (residueLogChar φ polePair k) P‖ ≤
      4*(Real.sqrt (Fintype.card F:ℝ))^d+2*(Fintype.card F:ℝ)^(d/2)+E.natDegree := by
  have hR := norm_usableRayPrimeSum_mul_le_of_roots twoPoleConductor_monic hE
    (twoPoleLogRay_ne_one φ hφ k h₀) hd (Real.sqrt_nonneg _)
    (fun _ hw => twoPole_inverseRoot_norm_le_of_ternaryHasse hH φ hφ k h₀ h₁ hw)
  have hs : (∑ P ∈ usablePrimes E d, rayPrimeValue twoPoleConductor (twoPoleLogRay φ k) P) =
      ∑ P ∈ usablePrimes E d, logPhase polePair polePair_monic (residueLogChar φ polePair k) P := by
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [twoPoleLogRay,rayPrimeValue_twistedLog,rayPrimeValue,
      dite_eq_left ⟨(mem_usablePrimes_iff.mp hP).1,isCoprime_one_left⟩,MonoidHom.one_apply,mul_one]
  simpa only [hs,twoPoleConductor_natDegree,add_zero,Nat.cast_ofNat] using hR

end

end OddTwin.CartierTwoPoleTernaryHasseLink
