module

public import OddTwin.Core.DoubleEmptyFixedSelectorTail
public import OddTwin.Core.PrimeJetSquareRootRange

import Mathlib.Tactic

/-! Source-specific degree bookkeeping and conditional growing-range
prime input for the actual double-empty selector. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.PrimeJetRangeLower OddTwin.PrimeJetSquareRootRange
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.DoubleEmptyHankelBand OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptyWeilSelectorRange

noncomputable section

variable {F : Type*} [Field F]

/-- If dE=L, the pair chart uses I=M E^p and h'=p deg d.
The pair-dependent degree of d cancels from the total jet length. -/
theorem pair_chart_total_jet_length {M L E d : F[X]} (hM : M.Monic) (hd : d.Monic)
    (hE : E.Monic) (he : d*E=L) (p : ℕ) :
    (M*E^p).natDegree+p*d.natDegree = M.natDegree+p*L.natDegree := by
  rw [← he,hM.natDegree_mul (hE.pow _),hd.natDegree_mul hE,natDegree_pow]
  ring

/-- The manuscript takes s=N/5+O(p). With a specified lower rounding
buffer B, this integer inequality puts a digits of slack into the
half-degree cutoff for the actual prime degree s. -/
theorem source_half_margin_of_rounding {N s B L a : ℕ}
    (hRound : N/5≤s+B) (hBudget : 10*(L+a)+5*B≤N) :
    L+a≤s/2 := by omega

/-- The two third-power jet tests in the simple-prime variance fit
before s/2 if the base length plus the desired margin fit into s/6
and their total extra degree fits into s/3. -/
theorem source_two_cubic_tests_half_margin {s L a u v : ℕ}
    (hBase : L+a≤s/6) (hTest : 3*(u+v)≤s/3) :
    L+3*(u+v)+a≤s/2 := by omega

/-- The exact sufficient half-term rule provides no margin at or
past the half-degree boundary. This is not a nonexistence claim
about primes in the individual charts. -/
theorem half_degree_cutoff_has_no_positive_margin {q s L : ℕ} (hq : 2≤q)
    (hL : s/2≤L) :
    ¬ ∃ a : ℕ, L+a≤s/2 ∧ 2*(2*L+q)≤q^a := by
  rintro ⟨a,ha,hcut⟩
  have hzero : a=0 := by omega
  rw [hzero,pow_zero] at hcut
  omega

variable [Fintype F]

/-- The actual ray chart's density for two added cubic residue tests,
with the same leading digits. Unit eligibility is required in the
combined modulus. -/
theorem cubic_test_prime_chart_relative_error {I π ρ : F[X]}
    (hI : I.Monic) (hπ : π.Monic) (hρ : ρ.Monic) {s h a : ℕ} (hs : 0<s)
    (D₀ : M F s) (hD : IsCoprime (I*(π*ρ)^3) D₀.1)
    (hR : RayRadius (I*(π*ρ)^3) h (Real.sqrt (Fintype.card F : ℝ)))
    (hBase : I.natDegree+h+a≤s/6) (hTest : 3*(π.natDegree+ρ.natDegree)≤s/3)
    {K : ℝ} (hK : 0<K)
    (hCut : K*(2*(((I*(π*ρ)^3).natDegree+h : ℕ) : ℝ)+(Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ)^a) :
    |(s : ℝ)*(𝔼 x : V F (s-((I*(π*ρ)^3).natDegree+h)), primeChartIndicator D₀.1 (I*(π*ρ)^3) x) /
        inverseUnitFactor (I*(π*ρ)^3) (hI.mul ((hπ.mul hρ).pow 3)).ne_zero-1| ≤ 1/K := by
  have hDeg : (I*(π*ρ)^3).natDegree=I.natDegree+3*(π.natDegree+ρ.natDegree) := by
    rw [hI.natDegree_mul ((hπ.mul hρ).pow 3),natDegree_pow,hπ.natDegree_mul hρ]
  have hFit : (I*(π*ρ)^3).natDegree+h+a≤s/2 := by
    have h := source_two_cubic_tests_half_margin hBase hTest
    rw [hDeg]
    omega
  let hKMonic := hI.mul ((hπ.mul hρ).pow 3)
  apply (abs_prime_chart_relative_error_le_of_radius hKMonic hs (by omega) D₀ hD
    (Real.sqrt_nonneg _) hR).trans
  exact sqrt_relative_defect_le_inv_of_margin hKMonic hFit hK hCut

variable {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- Conditional growing-ray version of the exact double-empty
selector tail. The power inequality makes the lower probability
valid for this actual chart, and the half-degree fit also gives
the source upper-sieve width. -/
theorem source_selector_fourier_tail_of_sqrt_margin (C : Chart F p) (hI : C.I.Monic)
    (hD : IsCoprime C.I C.Dₐ.1)
    (hR : RayRadius C.I C.h (Real.sqrt (Fintype.card F : ℝ))) {a : ℕ}
    (hFit : C.I.natDegree+C.h+a≤C.s/2)
    (hCut : 2*(2*((C.I.natDegree+C.h : ℕ) : ℝ)+(Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ)^a)
    (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀≠0) {ε : F} (hε : ε≠0)
    (hq : 3≤Fintype.card F)
    (sel : F[X] → F[X] → F[X] → ℂ) (hSel : ∀ D P Q, ‖sel D P Q‖≤1)
    (S : Finset (AddChar C.XBox ℂ)) {T : ℕ} (hT : 1≤T)
    (hRank : ∀ ψ ∈ S, ∃ w : C.XBox →ₗ[F] F, (∀ x, ψ x=ψ₀ (w x)) ∧
      T ≤ (boxHankelMatrix w (C.I^p) C.matrix_atom_cap).rank) :
    ∑ ψ ∈ S, ‖fourier (averageSelector C sel) ψ‖^2 ≤
      16*((T+1 : ℕ) : ℝ)^2/(Fintype.card F : ℝ)^T := by
  have hWidth : C.s≤2*C.sd := by
    unfold Chart.sd Chart.ell
    omega
  have hLower : inverseUnitFactor C.I C.hI/(2*(C.s : ℝ)) ≤
      𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d :=
    prime_chart_density_half_of_sqrt_margin hI C.hs0 C.Dₐ hD hR hFit hCut
  exact source_selector_fourier_tail C ψ₀ hψ₀ hε hq hWidth hLower sel hSel S hT hRank

end

end OddTwin.DoubleEmptyWeilSelectorRange
