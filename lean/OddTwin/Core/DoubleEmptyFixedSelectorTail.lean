module

public import OddTwin.Core.PrimeJetProgressionLower
public import OddTwin.Core.DoubleEmptySelectorTail

import Mathlib.Tactic

/-! The same-class prime lower supplies the denominator of the
literal selector's Fourier tail in fixed residue and top data. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.PrimeJetProgressionLower OddTwin.DoubleEmptySelectorTail
open OddTwin.DoubleEmptyScaledPrimeSieve OddTwin.DoubleEmptyHankelBand
open OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptyFixedSelectorTail

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

/-- Once the class data are fixed, sufficiently large degree makes
the original free-width condition automatic as well as ensuring the
correct prime lower. The threshold is simultaneous over all centres
of the fixed residue and digit data. -/
theorem eventually_fixed_chart_prime_input {I : F[X]} (hI : I.Monic) (h : ℕ) :
    ∃ N : ℕ, ∀ (C : Chart F p), C.I=I → C.h=h → N≤C.s → IsCoprime C.I C.Dₐ.1 →
      C.s≤2*C.sd ∧ inverseUnitFactor C.I C.hI/(2*(C.s : ℝ)) ≤
        𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d := by
  obtain ⟨N,hN⟩ := eventually_fixed_prime_chart_density hI h
  refine ⟨max N (2*(I.natDegree+h)),fun C hCI hCh hLarge hD => ?_⟩
  subst I
  subst h
  refine ⟨?_,?_⟩
  · have hWidth := (le_max_right N (2*(C.I.natDegree+C.h))).trans hLarge
    unfold Chart.sd Chart.ell
    omega
  · exact hN C.s ((le_max_left _ _).trans hLarge) C.Dₐ hD

variable [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- The actual selector's rank tail, with both width and the
same-class prime denominator discharged when the monic modulus and
top width are fixed in advance. Other source chart data can vary.
This theorem gives no bound for growing modulus or digit width. -/
theorem eventually_fixed_source_selector_fourier_tail {I : F[X]} (hI : I.Monic) (h : ℕ)
    (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀≠0) {ε : F} (hε : ε≠0)
    (hq : 3≤Fintype.card F) :
    ∃ N : ℕ, ∀ (C : Chart F p), C.I=I → C.h=h → N≤C.s → IsCoprime C.I C.Dₐ.1 →
    ∀ (sel : F[X] → F[X] → F[X] → ℂ), (∀ D P Q, ‖sel D P Q‖≤1) →
    ∀ (S : Finset (AddChar C.XBox ℂ)) (T : ℕ), 1≤T →
      (∀ ψ ∈ S, ∃ w : C.XBox →ₗ[F] F, (∀ x, ψ x=ψ₀ (w x)) ∧
        T ≤ (boxHankelMatrix w (C.I^p) C.matrix_atom_cap).rank) →
      ∑ ψ ∈ S, ‖fourier (averageSelector C sel) ψ‖^2 ≤
        16*((T+1 : ℕ) : ℝ)^2/(Fintype.card F : ℝ)^T := by
  obtain ⟨N,hN⟩ := eventually_fixed_chart_prime_input (p := p) hI h
  refine ⟨N,fun C hCI hCh hn hD sel hSel S T hT hRank => ?_⟩
  obtain ⟨hWidth,hBase⟩ := hN C hCI hCh hn hD
  exact source_selector_fourier_tail C ψ₀ hψ₀ hε hq hWidth hBase sel hSel S hT hRank

end

end OddTwin.DoubleEmptyFixedSelectorTail
