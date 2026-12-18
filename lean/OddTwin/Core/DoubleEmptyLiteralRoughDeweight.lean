module

public import OddTwin.Core.DoubleEmptyRefinementProject
public import OddTwin.Core.DoubleEmptyPrimeDUnsharedJoint

import Mathlib.Tactic

/-! Conditional rough deweighting of a single actual double-empty
pair subclass. The independent prime-D and P measures are the
literal product law in that subclass. The selector can read only
D and the two Wronskians; rough upper tests read the endpoint
residues, separately from the selector. -/

@[expose] public section

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.DoubleEmptyHankelSpan OddTwin.DoubleEmptyHankelBand
open OddTwin.DoubleEmptyRefinementProject OddTwin.DoubleEmptyPrimeDUnsharedJoint
open OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptyLiteralRoughDeweight

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

/-- The exact y-rough condition on the product of the actual
endpoints. No assertion on its survival probability is included. -/
def pairRoughSet (C : Chart F p) (y : ℕ) : Finset C.XBox :=
  univ.filter fun x =>
    ∀ π : F[X], π.Monic → Irreducible π → π.natDegree≤y → ¬π ∣ C.P x*C.Q x

/-- Each test depends only on both endpoint residues. It is not a
test on D or on values of the selector. -/
def endpointResidueTest (C : Chart F p) (S : Finset F[X])
    (test : F[X] → F[X] → ℝ) (x : C.XBox) : ℝ :=
  test ((C.P x) %ₘ (∏ π ∈ S, π)) ((C.Q x) %ₘ (∏ π ∈ S, π))

omit [Fintype F] in
theorem endpointResidueTest_periodic (C : Chart F p) (S : Finset F[X])
    (test : F[X] → F[X] → ℝ) (hS : ∀ π ∈ S, π.Monic)
    (u : C.XBox) (hu : (∏ π ∈ S, π) ∣ u.1) (x : C.XBox) :
    endpointResidueTest C S test (x+u)=endpointResidueTest C S test x :=
  two_endpoint_residue_test_periodic C.Pₐ.1 C.I C.target (∏ π ∈ S, π)
    (monic_prod_of_monic S id hS) test u hu x

/-- The numerical prime selector tail for a band whose ranks are
all at least t. -/
def selectorTail (F : Type*) [Field F] [Fintype F] (t : ℕ) : ℝ :=
  16*((t+1 : ℕ) : ℝ)^2/(Fintype.card F : ℝ)^t

/-- Concrete finite band expansion data. A short test may have
signed coefficients; its sum must majorize the rough indicator.
No existence assertion for upper-sieve data is made. -/
structure SieveBands (C : Chart F p) (J K : Type*) where
  idx : Finset J
  band : J → Finset (AddChar C.XBox ℂ)
  lower : J → ℕ
  upper : J → ℕ
  testIdx : J → Finset K
  primes : J → K → Finset F[X]
  coeff : J → K → ℝ
  test : J → K → F[X] → F[X] → ℝ
  meanUpper : J → ℝ

namespace SieveBands

variable {C : Chart F p} {J K : Type*} (A : SieveBands C J K)

def weight (b : J) (x : C.XBox) : ℝ :=
  ∑ k ∈ A.testIdx b, A.coeff b k*endpointResidueTest C (A.primes b k) (A.test b k) x

def bound (y : ℕ) : ℝ :=
  (∑ b ∈ A.idx,
    Real.sqrt (((pairRoughSet C y).dens : ℝ)*A.meanUpper b*selectorTail F (A.lower b))) /
    ((pairRoughSet C y).dens : ℝ)

end SieveBands

/-- Guards for applying a supplied sieve to the literal selector.
The unlisted characters are low rank. Tests for each nonconstant
band are short enough to separate the off-diagonal characters;
the constant-weight alternative permits a terminal band. -/
structure SieveGuards {C : Chart F p} {J K : Type*} (R : Refinement C)
    (t y : ℕ) (ψ₀ : AddChar F ℂ) (A : SieveBands C J K) : Prop where
  survival : 0<((pairRoughSet C y).dens : ℝ)
  width : p≤C.sd-(sourceShortModulus (F := F) p t).natDegree
  columns : t<C.cy
  refines : C.I^p*sourceShortModulus p t ∣ R.W
  top : (p+1)*C.h+p*(t+1)≤R.top
  disjoint : (↑A.idx : Set J).PairwiseDisjoint A.band
  omitted_low : ∀ χ ∉ A.idx.biUnion A.band,
    ∃ w : C.XBox →ₗ[F] F, (∀ x, χ x=ψ₀ (w x)) ∧
      (boxHankelMatrix w (C.I^p) C.matrix_atom_cap).rank≤t
  band_nonzero : ∀ b ∈ A.idx, 1≤A.lower b
  band_ranks : ∀ b ∈ A.idx, ∀ χ ∈ A.band b, ∃ w : C.XBox →ₗ[F] F,
    (∀ x, χ x=ψ₀ (w x)) ∧ A.lower b≤(boxHankelMatrix w (C.I^p) C.matrix_atom_cap).rank ∧
      (boxHankelMatrix w (C.I^p) C.matrix_atom_cap).rank≤A.upper b
  majorant : ∀ b ∈ A.idx, ∀ x, roughMask (pairRoughSet C y) x≤A.weight b x
  short_columns : ∀ b ∈ A.idx, 2*A.upper b<C.cy ∨ ∀ x z, A.weight b x=A.weight b z
  long_test_primes : ∀ b ∈ A.idx, ∀ k ∈ A.testIdx b, ∀ π ∈ A.primes b k,
    π.Monic ∧ Irreducible π ∧ 2*A.upper b<π.natDegree ∧ IsCoprime π (C.I^p)
  short_test_product : ∀ b ∈ A.idx, ∀ k ∈ A.testIdx b, (∏ π ∈ A.primes b k, π).natDegree≤C.sd
  mean_nonneg : ∀ b ∈ A.idx, 0≤A.meanUpper b
  mean : ∀ b ∈ A.idx, (𝔼 x, A.weight b x)≤A.meanUpper b

variable [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- Rough conditional deweighting in one exact pair subclass. The
spectral bounds use the actual same-class prime D density; the
rough test means and survival remain visible arithmetic inputs. -/
theorem pair_rough_deweight_of_prime_input (C : Chart F p) (R : Refinement C)
    {J K : Type*} (A : SieveBands C J K) {t y : ℕ}
    (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀≠0) {ε : F} (hε : ε≠0)
    (hq : 3≤Fintype.card F) (hWide : C.s≤2*C.sd)
    (hBase : inverseUnitFactor C.I C.hI/(2*(C.s : ℝ))≤
      𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d)
    (sel : F[X] → F[X] → F[X] → ℂ) (hSel : ∀ D H K, ‖sel D H K‖≤1)
    (hA : SieveGuards R t y ψ₀ A) :
    (𝔼 x ∈ pairRoughSet C y,
      ‖averageSelector C sel x-projectAlong R.period (averageSelector C sel) x‖) ≤ A.bound y := by
  let g := averageSelector C sel
  let gPlus := projectAlong R.period g
  let f (x : C.XBox) := g x-gPlus x
  have hCover (χ : AddChar C.XBox ℂ) (hχ : χ ∉ A.idx.biUnion A.band) : fourier f χ=0 := by
    obtain ⟨w,hw,hr⟩ := hA.omitted_low χ hχ
    have hAnn (u : V F R.free) : χ (R.period u)=1 := by
      rw [hw, R.lowRank_period_zero w hA.width hA.columns hA.refines hA.top hr u, ψ₀.map_zero_eq_one]
    change fourier (fun x => g x-projectAlong R.period g x) χ=0
    rw [fourier_residual_projectAlong,ite_eq_left hAnn]
  have hDecomp (x : C.XBox) : f x=∑ b ∈ A.idx, synthesize (A.band b) (fourier f) x :=
    recovers_from_disjoint_bands A.idx A.band f hA.disjoint hCover x
  have hTail (b : J) (hb : b ∈ A.idx) : ∑ χ ∈ A.band b, ‖fourier f χ‖^2≤selectorTail F (A.lower b) := by
    have hr := residual_band_energy_le R.period g (A.band b)
    refine hr.trans (source_selector_fourier_tail C ψ₀ hψ₀ hε hq hWide hBase sel hSel
      (A.band b) (hA.band_nonzero b hb) ?_)
    intro χ hχ
    obtain ⟨w,hw,hL,_⟩ := hA.band_ranks b hb χ hχ
    exact ⟨w,hw,hL⟩
  exact rough_conditional_l1_from_hankel_bands ψ₀ hψ₀ (C.I^p) C.matrix_atom_cap A.idx A.upper
    (pairRoughSet C y) hA.survival g gPlus A.band (fun _ => fourier f)
    A.testIdx A.primes A.coeff (fun b k => endpointResidueTest C (A.primes b k) (A.test b k))
    A.meanUpper (fun b => selectorTail F (A.lower b)) hDecomp hA.majorant hA.short_columns
    hA.long_test_primes hA.short_test_product
    (fun b hb k hk u hu x => endpointResidueTest_periodic C (A.primes b k) (A.test b k)
      (fun π hπ => (hA.long_test_primes b hb k hk π hπ).1) u hu x)
    (fun b hb χ hχ => let ⟨w,hw,_,hU⟩ := hA.band_ranks b hb χ hχ; ⟨w,hw,hU⟩)
    hA.mean_nonneg hA.mean hTail

/-- The prime denominator and width in the preceding deweighting
are unconditional at every fixed finite refinement budget. This
does not supply any growing modulus estimate or an upper sieve. -/
theorem eventually_fixed_jet_pair_rough_deweight (B : ℕ) (hq : 3≤Fintype.card F) :
    ∃ N : ℕ, ∀ (C : Chart F p), C.I.Monic → C.ell≤B → N≤C.s →
      IsCoprime C.I C.Dₐ.1 → ∀ (R : Refinement C) {J K : Type*} (A : SieveBands C J K)
      (t y : ℕ) (ψ₀ : AddChar F ℂ), ψ₀≠0 → ∀ ε : F, ε≠0 →
      ∀ sel : F[X] → F[X] → F[X] → ℂ, (∀ D H K, ‖sel D H K‖≤1) →
      SieveGuards R t y ψ₀ A →
      (𝔼 x ∈ pairRoughSet C y,
        ‖averageSelector C sel x-projectAlong R.period (averageSelector C sel) x‖) ≤ A.bound y := by
  obtain ⟨N,hN⟩ := eventually_bounded_budget_joint_prime_input (F := F) (p := p) B
  refine ⟨max N (2*B),fun C hI hB hs hD R J K A t y ψ₀ hψ₀ ε hε sel hSel hA => ?_⟩
  have hWidth : C.s≤2*C.sd := by
    have hS := (le_max_right N (2*B)).trans hs
    unfold Chart.sd
    omega
  exact pair_rough_deweight_of_prime_input C R A ψ₀ hψ₀ hε hq hWidth
    (hN C hI hB ((le_max_left _ _).trans hs) hD) sel hSel hA

end

end OddTwin.DoubleEmptyLiteralRoughDeweight
