module

public import OddTwin.Core.HayesWeilRHZMod3
public import HayesCharacters.General.FullBoxMomentsClosureGeneral

import Mathlib.Tactic

/-!
# Unconditional `ClassicalHayesWeilRH F` for ALL Finite Fields `F`

Instantiates `OddTwin.Char3ClosureAssembly.ClassicalHayesWeilRH F` unconditionally for every
finite field `(F : Type*) [Field F] [Fintype F]` (every prime-power cardinality `q = p^a`,
every characteristic `p`) directly from the generalized Stepanov–Bombieri + Lang-tower theorem
`HayesCharacters.weilHayes_moment_bound_general`, together with immediate unconditional
growing-conductor corollaries:
- `all_growing_prime_chart_lower`
- `all_growing_selector_tail`
- `all_shortLogPrimeSum_bound`

All theorems depend strictly on `{propext, Classical.choice, Quot.sound}` with zero `sorry`
and zero custom axioms.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial
open Polynomial Finset
open OddTwin OddTwin.PrimeJetRayLabels OddTwin.PrimeJetInverseRoots
open OddTwin.PrimeJetRangeLower OddTwin.PrimeJetSquareRootRange OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyWeilSelectorRange
open OddTwin.Char3ClosureAssembly OddTwin.HayesWeilRHBridge
open HayesCharacters HayesCharacters.MomentBounds

namespace OddTwin.HayesWeilRHAll

noncomputable section

/-- **Unconditional `ClassicalHayesWeilRH F` for EVERY finite field `F`**: zero external axioms,
proved directly from `HayesCharacters.weilHayes_moment_bound_general`. -/
theorem classicalHayesWeilRH_all (F : Type*) [Field F] [Fintype F] :
    ClassicalHayesWeilRH F :=
  classicalHayesWeilRH_of_fullBoxHayesWeilLe (HayesCharacters.weilHayes_moment_bound_general F)

/-- Unconditional growing-conductor prime-chart lower bound over ANY finite field `𝔽_q[T]`. -/
theorem all_growing_prime_chart_lower {F : Type*} [Field F] [Fintype F]
    {I : F[X]} (hI : I.Monic) {n h a : ℕ}
    (hn : 0 < n) (D₀ : M F n) (hD : IsCoprime I D₀.1)
    (hFit : I.natDegree + h + a ≤ n / 2)
    (hCut : 2 * (2 * ((I.natDegree + h : ℕ) : ℝ) + (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) ^ a) :
    inverseUnitFactor I hI.ne_zero / (2 * (n : ℝ)) ≤
      𝔼 x : V F (n - (I.natDegree + h)), primeChartIndicator D₀.1 I x :=
  hayes_implies_growing_prime_chart_lower (classicalHayesWeilRH_all F) hI hn D₀ hD hFit hCut

/-- Unconditional growing-conductor double-empty selector Fourier tail over ANY finite field `𝔽_q[T]`. -/
theorem all_growing_selector_tail {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]
    (C : Chart F p) (hI : C.I.Monic)
    (hD : IsCoprime C.I C.Dₐ.1) {a : ℕ}
    (hFit : C.I.natDegree + C.h + a ≤ C.s / 2)
    (hCut : 2 * (2 * ((C.I.natDegree + C.h : ℕ) : ℝ) + (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) ^ a)
    (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀ ≠ 0) {ε : F} (hε : ε ≠ 0)
    (hq : 3 ≤ Fintype.card F)
    (sel : F[X] → F[X] → F[X] → ℂ) (hSel : ∀ D P Q, ‖sel D P Q‖ ≤ 1)
    (S : Finset (AddChar C.XBox ℂ)) {T : ℕ} (hT : 1 ≤ T)
    (hRank : ∀ ψ ∈ S, ∃ w : C.XBox →ₗ[F] F, (∀ x, ψ x = ψ₀ (w x)) ∧
      T ≤ (DoubleEmptyHankelBand.boxHankelMatrix w (C.I ^ p) C.matrix_atom_cap).rank) :
    ∑ ψ ∈ S, ‖SignedFourierProjection.fourier (averageSelector C sel) ψ‖ ^ 2 ≤
      16 * ((T + 1 : ℕ) : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ T :=
  hayes_implies_growing_selector_tail (classicalHayesWeilRH_all F) C hI hD hFit hCut
    ψ₀ hψ₀ hε hq sel hSel S hT hRank

/-- Unconditional conductor-sensitive logarithmic prime-progression bound over ANY finite field `𝔽_q[T]`. -/
theorem all_shortLogPrimeSum_bound {F : Type*} [Field F] [Fintype F]
    {B I E : F[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E ≠ 0) (hd : 0 < d) (ht : top ≤ d)
    (φ : AddChar F ℂ) (hφ : φ ≠ 1) (k : F[X]) (hk : ¬ B ∣ k)
    (P₀ : M F d) (hP₀ : IsCoprime I P₀.val) :
    (d : ℝ) * ‖∑ P ∈ OddTwin.CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top,
      OddTwin.CartierTwoSlotLogProgressionReduction.logPhase B hB
        (OddTwin.CartierCanonicalLogMaskFourier.residueLogChar φ B k) P‖ ≤
      ((2 * B.natDegree + I.natDegree + top : ℕ) : ℝ) *
          (Real.sqrt (Fintype.card F : ℝ)) ^ d +
        2 * (Fintype.card F : ℝ) ^ (d / 2) + E.natDegree :=
  hayes_implies_shortLogPrimeSum_bound (classicalHayesWeilRH_all F)
    hB hs hb hI hBI hIE hE hd ht φ hφ k hk P₀ hP₀

end

end OddTwin.HayesWeilRHAll

#print axioms OddTwin.HayesWeilRHAll.classicalHayesWeilRH_all
#print axioms OddTwin.HayesWeilRHAll.all_growing_prime_chart_lower
#print axioms OddTwin.HayesWeilRHAll.all_growing_selector_tail
#print axioms OddTwin.HayesWeilRHAll.all_shortLogPrimeSum_bound
