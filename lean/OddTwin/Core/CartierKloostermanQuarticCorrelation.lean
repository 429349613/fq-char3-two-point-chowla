module

public import OddTwin.Core.CartierKloostermanDiscriminant
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The exact centered cyclic square is a quartic quadratic-character correlation

For odd characteristic, the count of square roots at a discriminant
minus one is the quadratic character of that discriminant. The cyclic
self-convolution in the finite certificates is therefore a literal
quartic correlation, with no independent-character model.
-/

@[expose] public section

open Finset
open scoped BigOperators Classical
open OddTwin.CartierKloostermanDiscriminant OddTwin.CartierTwoPoleCoefficients

namespace OddTwin.CartierKloostermanQuarticCorrelation

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem discriminantWeight_eq_quadraticChar (h₂ : (2:F)≠0) (s y : F) :
    discriminantWeight s y=quadraticChar F (y*y+4*s) := by
  have hc : ringChar F≠2 := by
    intro h
    exact h₂ (by simpa only [h,Nat.cast_ofNat] using CharP.cast_eq_zero F (ringChar F))
  have he : discriminantRootCount s y=({u : F | u^2=y*y+4*s}.toFinset).card := by
    unfold discriminantRootCount
    congr 1
    ext u
    simp [pow_two]
  rw [discriminantWeight,he,quadraticChar_card_sqrts hc,add_sub_cancel_right]

def quarticDiscriminantCorrelation (s y : F) : ℤ :=
  ∑ t : F, quadraticChar F ((t*t+4*s)*((y-t)*(y-t)+4*s))

theorem discriminantCyclicSquare_eq_quarticCorrelation (h₂ : (2:F)≠0) (s y : F) :
    cyclicIntConvolution (discriminantWeight s) (discriminantWeight s) y =
      quarticDiscriminantCorrelation s y := by
  simp only [cyclicIntConvolution,quarticDiscriminantCorrelation,
    discriminantWeight_eq_quadraticChar h₂,map_mul]

/-- The Fourier coefficient of the quartic correlation is the
square of the true Kloosterman trace. -/
theorem kloostermanSquare_eq_quarticFourier (φ : AddChar F ℂ) (hφ : φ≠1)
    {α β : F} (hα : α≠0) (hβ : β≠0) (h₂ : (2:F)≠0) :
    kloostermanSum φ α β ^ 2 =
      ∑ y : F, (quarticDiscriminantCorrelation (α*β) y : ℂ)*φ y := by
  rw [kloostermanSum_eq_discriminant_fourier φ hφ hα hβ h₂,pow_two,
    ← fourier_cyclicIntConvolution φ (discriminantWeight (α*β)) (discriminantWeight (α*β))]
  simp only [discriminantCyclicSquare_eq_quarticCorrelation h₂]

/-- Exact location of the remaining square-root barrier: square-root
control on the true trace is equivalent to linear, not merely
q^(3/2), control of this true quartic Fourier coefficient. -/
theorem norm_kloostermanSum_le_two_sqrt_iff_quarticFourier
    (φ : AddChar F ℂ) (hφ : φ≠1) {α β : F} (hα : α≠0) (hβ : β≠0) (h₂ : (2:F)≠0) :
    ‖kloostermanSum φ α β‖≤2*Real.sqrt (Fintype.card F:ℝ) ↔
      ‖∑ y : F, (quarticDiscriminantCorrelation (α*β) y : ℂ)*φ y‖≤4*(Fintype.card F:ℝ) := by
  let q : ℝ := Fintype.card F
  have hq : 0≤q := Nat.cast_nonneg _
  have hBound : (2*Real.sqrt q)^2=4*q := by
    rw [mul_pow,Real.sq_sqrt hq]
    norm_num
  have hSquare := congrArg norm (kloostermanSquare_eq_quarticFourier φ hφ hα hβ h₂)
  rw [norm_pow] at hSquare
  constructor
  · intro h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [hSquare,hBound] at h'
  · intro h
    have h' : ‖kloostermanSum φ α β‖^2≤(2*Real.sqrt q)^2 := by
      rw [hSquare,hBound]
      exact h
    simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (show 0≤2*Real.sqrt q by positivity)]
      using (sq_le_sq.mp h')

end

end OddTwin.CartierKloostermanQuarticCorrelation
