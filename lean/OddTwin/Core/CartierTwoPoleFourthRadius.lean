module

public import OddTwin.Core.CartierKloostermanFourthBound
public import OddTwin.Core.CartierTwoPoleRadiusSmallFields

import Mathlib.Tactic

/-!
# An unconditional fourth-moment radius on the actual two-pole ray

The elementary pairing bound gives a q^(3/4) radius over every
finite field for this exact two-linear-pole family. It improves
the earlier q/sqrt(2) estimate once q ≥ 12. The root and eligible
prime sums retain the same genuine squared conductor and literal
omissions. No ordinary short twist is included here.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients OddTwin.CartierTwoPoleRadius
open OddTwin.CartierTwoPoleRadiusSmallFields
open OddTwin.CartierKloostermanFourthBound
open OddTwin.CartierLogRayCharacter (rayPrimeValue_twistedLog)
open OddTwin.CartierCanonicalLogMaskFourier (residueLogChar)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase)
open OddTwin.CartierSmoothPrimeSlots (usablePrimes mem_usablePrimes_iff)
open OddTwin.CartierRayRootPrimeBound (norm_usableRayPrimeSum_mul_le_of_roots)

namespace OddTwin.CartierTwoPoleFourthRadius

noncomputable section

def fourthPairingRadius (q : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (3*q*(q-1)^2))

theorem sqrt_le_fourthPairingRadius {q : ℝ} (hq : 2≤q) :
    Real.sqrt q ≤ fourthPairingRadius q := by
  unfold fourthPairingRadius
  apply Real.sqrt_le_sqrt
  refine (Real.le_sqrt (show 0≤q by linarith) (by positivity)).mpr ?_
  have h₀ : 0≤q := by linarith
  have h₂ : q-1≤(q-1)^2 := by
    nlinarith only [mul_nonneg (show 0≤q-1 by linarith) (show 0≤q-2 by linarith)]
  have he : q≤3*(q-1)^2 := by linarith only [hq,h₂]
  nlinarith only [mul_le_mul_of_nonneg_left he h₀]

theorem fourthPairingRadius_le_sqrt_half_card_sq {q : ℝ} (hq : 12≤q) :
    fourthPairingRadius q≤Real.sqrt (q^2/2) := by
  unfold fourthPairingRadius
  apply Real.sqrt_le_sqrt
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  have h₀ : 0≤q := by linarith
  have hSq : (q-1)^2≤q^2 :=
    pow_le_pow_left₀ (show 0≤q-1 by linarith) (show q-1≤q by linarith) _
  have hB : 3*q*(q-1)^2≤3*q*q^2 := mul_le_mul_of_nonneg_left hSq (by positivity)
  exact hB.trans (by nlinarith only [mul_le_mul_of_nonneg_right hq (pow_nonneg h₀ 3)])

variable {F : Type*} [Field F] [Fintype F]

theorem norm_kloostermanSum_le_fourthPairingRadius (φ : AddChar F ℂ) (hφ : φ≠1)
    {α : F} (hα : α≠0) (β : F) :
    ‖kloostermanSum φ α β‖≤fourthPairingRadius (Fintype.card F) := by
  let q : ℝ := Fintype.card F
  let K := kloostermanSum φ α β
  let B := 3*q*(q-1)^2
  have hB : 0≤B := by dsimp [B,q]; positivity
  have hK : ‖K‖^4≤B := norm_kloostermanSum_pow_four_le_pairing_bound φ hφ hα β
  have hK₂ : ‖K‖^2≤Real.sqrt B := (Real.le_sqrt (sq_nonneg _) hB).mpr (by
    simpa only [← pow_mul] using hK)
  exact (Real.le_sqrt (norm_nonneg _) (Real.sqrt_nonneg B)).mpr hK₂

theorem twoPole_inverseRoot_norm_le_fourthPairingRadius (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤fourthPairingRadius (Fintype.card F) := by
  let q : ℝ := Fintype.card F
  have hqN : 2≤Fintype.card F := Fintype.one_lt_card
  have hq : 2≤q := by
    change (2:ℝ)≤(Fintype.card F:ℝ)
    exact_mod_cast hqN
  have hq₀ : 0<q := by linarith
  have hS := sqrt_le_fourthPairingRadius hq
  have hS₁ : (1:ℝ)≤Real.sqrt q := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1≤q by linarith)
  apply twoPole_inverseRoot_norm_le_of_quadratic φ hφ k h₀ h₁ (hS₁.trans hS) _ hw
  intro v hv
  have hK : |(twoPoleTrace φ k).re|≤fourthPairingRadius q := by
    rw [← norm_eq_abs_re_of_im_zero (kloostermanSum_im φ _ _)]
    exact norm_kloostermanSum_le_fourthPairingRadius φ hφ (neg_ne_zero.mpr h₀) (k.eval 1)
  have hv' : v^2+((twoPoleTrace φ k).re:ℂ)*v+(q:ℂ)=0 := by
    simpa only [q,Complex.ofReal_natCast] using hv
  exact (norm_quadratic_root_le_max hq₀ hv').trans (max_le hK hS)

theorem norm_twoPole_logPrimeSum_mul_le_fourthPairingRadius
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    {E : F[X]} (hE : E≠0) {d : ℕ} (hd : 0<d) :
    (d:ℝ)*‖∑ P ∈ usablePrimes E d,
      logPhase polePair polePair_monic (residueLogChar φ polePair k) P‖ ≤
      4*(fourthPairingRadius (Fintype.card F))^d+2*(Fintype.card F:ℝ)^(d/2)+E.natDegree := by
  have hR := norm_usableRayPrimeSum_mul_le_of_roots twoPoleConductor_monic hE
    (twoPoleLogRay_ne_one φ hφ k h₀) hd (Real.sqrt_nonneg _)
    (fun _ hw => twoPole_inverseRoot_norm_le_fourthPairingRadius φ hφ k h₀ h₁ hw)
  have hs : (∑ P ∈ usablePrimes E d, rayPrimeValue twoPoleConductor (twoPoleLogRay φ k) P) =
      ∑ P ∈ usablePrimes E d, logPhase polePair polePair_monic (residueLogChar φ polePair k) P := by
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [twoPoleLogRay,rayPrimeValue_twistedLog,rayPrimeValue,
      dite_eq_left ⟨(mem_usablePrimes_iff.mp hP).1,isCoprime_one_left⟩,MonoidHom.one_apply,mul_one]
  simpa only [hs,twoPoleConductor_natDegree,add_zero,Nat.cast_ofNat,fourthPairingRadius] using hR

end

end OddTwin.CartierTwoPoleFourthRadius
