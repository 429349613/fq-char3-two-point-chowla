module

public import OddTwin.Core.CartierTwoPoleTernaryHasseLink
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse

import Mathlib.Tactic

/-!
# Unconditional Weil radius for the actual two-pole ray in characteristic three

The exact cubic point-count identity is combined with the locally
verified odd-characteristic Manin proof of Hasse. The field size is
arbitrary. Both coefficients are active, and no extra short ray
twist is included.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients OddTwin.CartierTwoPoleRadius
open OddTwin.CartierTwoPoleTernaryHasseLink
open OddTwin.CartierCanonicalLogMaskFourier (residueLogChar)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase)
open OddTwin.CartierSmoothPrimeSlots (usablePrimes)

namespace OddTwin.CartierTwoPoleTernaryWeil

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

theorem ternaryHasse_verified : TernaryHasse F := by
  intro a ha
  let _ := ternaryCurve_isElliptic ha
  exact WeierstrassCurve.hasse_bound (by rw [ringChar.eq F 3]; decide) (ternaryCurve a)

/-- Every genuine two-pole Kloosterman trace in characteristic three
has square at most 4q, for any nontrivial additive character. -/
theorem norm_kloostermanSum_sq_le (φ : AddChar F ℂ) (hφ : φ≠1)
    {α β : F} (hα : α≠0) (hβ : β≠0) : ‖kloostermanSum φ α β‖^2≤4*(Fintype.card F : ℝ) :=
  norm_kloostermanSum_sq_le_of_ternaryHasse ternaryHasse_verified φ hφ hα hβ

theorem norm_kloostermanSum_le (φ : AddChar F ℂ) (hφ : φ≠1)
    {α β : F} (hα : α≠0) (hβ : β≠0) :
    ‖kloostermanSum φ α β‖≤2*Real.sqrt (Fintype.card F : ℝ) := by
  have h := norm_kloostermanSum_sq_le φ hφ hα hβ
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card F))
  have hp : 0≤2*Real.sqrt (Fintype.card F:ℝ) := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hp).mp (by
    simpa only [mul_pow,hs,show (2:ℝ)^2=4 by norm_num] using h)

theorem twoPole_inverseRoot_exact (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    w=1 ∨ ‖w‖=Real.sqrt (Fintype.card F : ℝ) :=
  twoPole_inverseRoot_exact_of_ternaryHasse ternaryHasse_verified φ hφ k h₀ h₁ hw

theorem norm_twoPole_logPrimeSum_mul_le (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    {E : F[X]} (hE : E≠0) {d : ℕ} (hd : 0<d) :
    (d:ℝ)*‖∑ P ∈ usablePrimes E d, logPhase polePair polePair_monic (residueLogChar φ polePair k) P‖ ≤
      4*(Real.sqrt (Fintype.card F:ℝ))^d+2*(Fintype.card F:ℝ)^(d/2)+E.natDegree :=
  norm_twoPole_logPrimeSum_mul_le_of_ternaryHasse ternaryHasse_verified φ hφ k h₀ h₁ hE hd

end

end OddTwin.CartierTwoPoleTernaryWeil
