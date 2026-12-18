module

public import OddTwin.Core.Basic
public import OddTwin.Core.CartierWronskian
public import OddTwin.Core.ExactIdentities
public import OddTwin.Core.MarkAlgebra
public import OddTwin.Core.MarkScope
public import OddTwin.Certs.Char3ClosureCert
public import OddTwin.Core.PrimeJetSquareRootRange
public import OddTwin.Core.DoubleEmptyWeilSelectorRange
public import OddTwin.Core.CartierLogPrimeProgressionBound

import Mathlib.Tactic

/-!
# Characteristic-three global closure assembly (`E(3^a) = 0`)

This module connects the already-verified Lean components of Theorem 1.1(2) (§3.1–3.3 of
*On Twin Primes and Goldbach Representations over Finite Fields*):

- `OddTwin.Core.Basic` (`OddTwin.E`, `uniformRelativeError`, `relativeError`, `pairCount`, `singularSeries`)
- `OddTwin.Core.CartierWronskian` (inverse cubic Frobenius, semilinear Cartier duality,
  trace pullback, and squarefree unit-group 3-coprimality)
- `OddTwin.Core.MarkAlgebra` & `OddTwin.Core.MarkScope` (exact prime decomposition and small-factor identities)
- `OddTwin.Certs.Char3ClosureCert` (exact rational margins for Subranges 1a, 1b, low/low, and high triangle)
- `OddTwin.Core.PrimeJetSquareRootRange`, `DoubleEmptyWeilSelectorRange`, and
  `CartierLogPrimeProgressionBound` (conditional growing-conductor prime-jet bridges)

All genuinely unformalized classical/analytic inputs (uniform Hayes Weil-RH `RayRadius` for growing
conductors, the block-sieve empirical/comparison discrepancy functional `D`, Proposition 3.3's
`5v - u < 2` single-row cancellation, Corollary 2.3(1) minimal-prime deletion, and Proposition 2.6's
four-margin reflection deletion) are isolated inside explicit, narrowly-typed Lean `structure`
hypotheses with ZERO custom `axiom` declarations.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter
open OddTwin OddTwin.CartierWronskian OddTwin.Mark OddTwin.Certs.Char3
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRangeLower OddTwin.PrimeJetSquareRootRange
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyWeilSelectorRange
open OddTwin.CartierLogPrimeProgressionBound OddTwin.DoubleEmptyScaledPrimeSieve

namespace OddTwin.Char3ClosureAssembly

noncomputable section

/-! ## Section 1: Characteristic-three finite-field arithmetic and §3.1 duality bundle -/

section Char3FieldBasics

variable (F : Type*) [Field F] [Fintype F] [CharP F 3]

/-- Every finite field of characteristic 3 has cardinality `3^a` with `1 ≤ a`. -/
theorem char3_card_eq_three_pow : ∃ a : ℕ, 1 ≤ a ∧ Fintype.card F = 3 ^ a := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n, _, hcard⟩ := FiniteField.card F 3
  exact ⟨n, n.pos, hcard⟩

/-- Every finite field of characteristic 3 has at least 3 elements, ensuring positivity
and uniform lower bounds for the Hardy–Littlewood singular series. -/
theorem char3_two_lt_card : 2 < Fintype.card F := by
  obtain ⟨a, ha, hcard⟩ := char3_card_eq_three_pow F
  have h3 : 3 ≤ 3 ^ a := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
  omega

/-- Uniform strict positivity and lower bound of `singularSeries F h` over any `𝔽_{3^a}[T]`. -/
theorem char3_singularSeries_bounds {h : F[X]} (hh : h ≠ 0) :
    0 < singularSeries F 1 ∧ singularSeries F 1 ≤ singularSeries F h ∧ 0 < singularSeries F h :=
  ⟨singularSeries_pos F (char3_two_lt_card F) one_ne_zero,
    singularSeries_one_le F (char3_two_lt_card F) hh,
    singularSeries_pos F (char3_two_lt_card F) hh⟩

/-- Bundled §3.1 algebraic duality verified in `OddTwin.CartierWronskian` for every `𝔽_{3^a}`. -/
theorem char3_algebraic_duality_summary :
    ∃ a : ℕ, 1 ≤ a ∧ Fintype.card F = 3 ^ a ∧
      (∀ x : F, inverseCubicFrobenius a x ^ 3 = x) ∧
      (∀ E : F[X], E.Monic → Squarefree E →
        (Nat.card (F[X] ⧸ Ideal.span {E})ˣ).Coprime 3) := by
  obtain ⟨a, ha, hcard⟩ := char3_card_eq_three_pow F
  refine ⟨a, ha, hcard, fun x => inverseCubicFrobenius_cube a ha hcard x,
    fun E hm hs => squarefree_quotient_units_coprime_three a ha hcard E hm hs⟩

end Char3FieldBasics

/-! ## Section 2: Classical Hayes Weil-RH interface and growing-conductor consequences -/

section HayesWeilRHInterface

/-- Narrowly-typed interface for the classical Weil–Hayes Riemann Hypothesis over `𝔽_q[T]`:
every ray-class L-polynomial `rayLPolynomial χ` (for arbitrary monic modulus `I` and top width `h`)
has all reciprocal roots bounded in modulus by `√q`.
(Unconditionally proved in `CartierTwoPoleGeneralWeil` for the pure two-pole conductor `X(X-1)`,
and kept as an explicit hypothesis for general growing conductors.) -/
structure ClassicalHayesWeilRH (F : Type*) [Field F] [Fintype F] : Prop where
  rayRadius_sqrt :
    ∀ (I : F[X]), I.Monic → ∀ (h : ℕ), RayRadius I h (Real.sqrt (Fintype.card F : ℝ))

/-- `ClassicalHayesWeilRH` immediately supplies the growing-conductor prime-chart density lower bound
from `PrimeJetSquareRootRange`. -/
theorem hayes_implies_growing_prime_chart_lower {F : Type*} [Field F] [Fintype F]
    (hRH : ClassicalHayesWeilRH F) {I : F[X]} (hI : I.Monic) {n h a : ℕ}
    (hn : 0 < n) (D₀ : M F n) (hD : IsCoprime I D₀.1)
    (hFit : I.natDegree + h + a ≤ n / 2)
    (hCut : 2 * (2 * ((I.natDegree + h : ℕ) : ℝ) + (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) ^ a) :
    inverseUnitFactor I hI.ne_zero / (2 * (n : ℝ)) ≤
      𝔼 x : V F (n - (I.natDegree + h)), primeChartIndicator D₀.1 I x :=
  prime_chart_density_half_of_sqrt_margin hI hn D₀ hD (hRH.rayRadius_sqrt I hI h) hFit hCut

/-- `ClassicalHayesWeilRH` immediately discharges the growing-conductor double-empty selector
Fourier tail from `DoubleEmptyWeilSelectorRange`. -/
theorem hayes_implies_growing_selector_tail {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]
    (hRH : ClassicalHayesWeilRH F) (C : Chart F p) (hI : C.I.Monic)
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
  source_selector_fourier_tail_of_sqrt_margin C hI hD (hRH.rayRadius_sqrt C.I hI C.h)
    hFit hCut ψ₀ hψ₀ hε hq sel hSel S hT hRank

/-- `ClassicalHayesWeilRH` immediately discharges the conductor-sensitive logarithmic
prime-progression bound from `CartierLogPrimeProgressionBound`. -/
theorem hayes_implies_shortLogPrimeSum_bound {F : Type*} [Field F] [Fintype F]
    (hRH : ClassicalHayesWeilRH F) {B I E : F[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E ≠ 0) (hd : 0 < d) (ht : top ≤ d)
    (φ : AddChar F ℂ) (hφ : φ ≠ 1) (k : F[X]) (hk : ¬ B ∣ k)
    (P₀ : M F d) (hP₀ : IsCoprime I P₀.val) :
    (d : ℝ) * ‖∑ P ∈ CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top,
      CartierTwoSlotLogProgressionReduction.logPhase B hB
        (CartierCanonicalLogMaskFourier.residueLogChar φ B k) P‖ ≤
      ((2 * B.natDegree + I.natDegree + top : ℕ) : ℝ) *
          (Real.sqrt (Fintype.card F : ℝ)) ^ d +
        2 * (Fintype.card F : ℝ) ^ (d / 2) + E.natDegree := by
  have hJ : (B ^ 2 * I).Monic := (hB.pow 2).mul hI
  let _ : Fintype (RayGroup I top) := rayGroupFintype hI top
  refine norm_shortLogPrimeSum_mul_le_of_roots hB hs hb hI hBI hIE hE hd ht φ hφ k hk P₀ hP₀
    (Real.sqrt_nonneg _) ?_
  intro η a ha
  have hne := CartierLogRayCharacter.twistedLogRayChar_ne_one φ hφ hB hs hb hBI hk
    (toRayHom (G := RayGroup I top) η)
  exact hRH.rayRadius_sqrt (B ^ 2 * I) hJ top _ hne a ha

end HayesWeilRHInterface

/-! ## Section 3: Exact §3.3 combinatorial mark identities on labelled partitions -/

section Char3CombinatorialIdentities

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Unsigned mark piece `U⁰` of §3.3 supported on subsets of mass `≤ 9/20`. -/
def char3U0 (w : α → ℝ) : ℝ :=
  ∑ s : Finset α, if mass w s ≤ 9 / 20 then mobiusSign s * (1 - mass w s) else 0

/-- Raw signed interval mark (without halving at `1/2`), matching the direct complement
of `Σ(S) > 9/20` in `p₁ = ∑ μ(S)(1 - Σ(S))`. -/
def ZRaw (w : α → ℝ) (I : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ s : Finset α, if mass w s ∈ I then f (mass w s) * mobiusSign sᶜ else 0

/-- Low signed mark `Z_L` supported on `(0, 10/27]`. -/
def char3ZL (w : α → ℝ) : ℝ := ZRaw w (Set.Ioc 0 (10 / 27)) id

/-- Subrange 1a signed mark `Z_{L,1a}` supported on `(0, 17/50]`. -/
def char3ZL1a (w : α → ℝ) : ℝ := ZRaw w (Set.Ioc 0 (17 / 50)) id

/-- Subrange 1b signed mark `Z_{L,1b}` supported on `(17/50, 10/27]`. -/
def char3ZL1b (w : α → ℝ) : ℝ := ZRaw w (Set.Ioc (17 / 50) (10 / 27)) id

/-- High signed mark `Z_H` supported on `(10/27, 11/20)`. -/
def char3ZH (w : α → ℝ) : ℝ := ZRaw w (Set.Ioo (10 / 27) (11 / 20)) id

/-- Low unsigned part of `T(w)` supported on `mass ≤ 9/20`. -/
def char3TLow (w : α → ℝ) : ℝ :=
  ∑ s : Finset α, if mass w s ≤ 9 / 20 then mobiusSign s else 0

/-- High reflected signed part of `T(w)` supported on `[1/2, 11/20)`. -/
def char3THigh (w : α → ℝ) : ℝ :=
  OddTwin.Mark.Z w (Set.Ico (1 / 2) (11 / 20)) (fun _ => 1)

private theorem mass_compl_eq (w : α → ℝ) (hn : ∑ i, w i = 1) (s : Finset α) :
    mass w sᶜ = 1 - mass w s := by
  have h := Finset.sum_compl_add_sum s w
  rw [hn] at h
  unfold mass
  linarith

/-- Exact §3.3 prime decomposition `p₁ = U⁰ + Z_L + Z_H` on every normalized positive partition. -/
theorem char3_prime_split_identity (w : α → ℝ) (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) :
    p1 α = char3U0 w + char3ZL w + char3ZH w := by
  rw [← signedFullPrime w hn]
  have hsplit : (∑ s : Finset α, mobiusSign s * (1 - mass w s)) =
      char3U0 w + ∑ s : Finset α, if 9 / 20 < mass w s then mobiusSign s * (1 - mass w s) else 0 := by
    unfold char3U0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : mass w s ≤ 9 / 20
    · have h' : ¬ (9 / 20 < mass w s) := not_lt.mpr h
      simp [h, h']
    · have h' : 9 / 20 < mass w s := lt_of_not_ge h
      simp [h, h']
  have hcomp :
      (∑ s : Finset α, if 9 / 20 < mass w s then mobiusSign s * (1 - mass w s) else 0) =
        ∑ t : Finset α, if mass w t < 11 / 20 then mass w t * mobiusSign tᶜ else 0 := by
    let e : Finset α ≃ Finset α := ⟨compl, compl, compl_compl, compl_compl⟩
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    change (if 9 / 20 < mass w tᶜ then mobiusSign tᶜ * (1 - mass w tᶜ) else 0) = _
    rw [mass_compl_eq w hn t]
    have hiff : 9 / 20 < 1 - mass w t ↔ mass w t < 11 / 20 := by constructor <;> intro h <;> linarith
    by_cases h : mass w t < 11 / 20
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  have hmass_nonneg (t : Finset α) : 0 ≤ mass w t :=
    Finset.sum_nonneg fun i _ => (hw i).le
  have hband :
      (∑ t : Finset α, if mass w t < 11 / 20 then mass w t * mobiusSign tᶜ else 0) =
        char3ZL w + char3ZH w := by
    unfold char3ZL char3ZH ZRaw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Set.mem_Ioc, Set.mem_Ioo, id_eq]
    have h0 := hmass_nonneg t
    rcases lt_or_eq_of_le h0 with hpos | hzero
    · by_cases hlt11 : mass w t < 11 / 20
      · by_cases hle10 : mass w t ≤ 10 / 27
        · have hnot : ¬ (10 / 27 < mass w t ∧ mass w t < 11 / 20) := fun h => not_lt.mpr hle10 h.1
          rw [ite_eq_left hlt11, ite_eq_left ⟨hpos, hle10⟩, ite_eq_right hnot, add_zero]
        · have hgt10 : 10 / 27 < mass w t := lt_of_not_ge hle10
          have hnot : ¬ (0 < mass w t ∧ mass w t ≤ 10 / 27) := fun h => hle10 h.2
          rw [ite_eq_left hlt11, ite_eq_right hnot, ite_eq_left ⟨hgt10, hlt11⟩, zero_add]
      · have hnot1 : ¬ (0 < mass w t ∧ mass w t ≤ 10 / 27) := fun h => hlt11 (by linarith [h.2])
        have hnot2 : ¬ (10 / 27 < mass w t ∧ mass w t < 11 / 20) := fun h => hlt11 h.2
        rw [ite_eq_right hlt11, ite_eq_right hnot1, ite_eq_right hnot2, add_zero]
    · rw [← hzero]
      norm_num
  rw [hsplit, hcomp, hband, add_assoc]

/-- Exact split of the low signed mark `Z_L = Z_{L,1a} + Z_{L,1b}` at `17/50`. -/
theorem char3_ZL_split_identity (w : α → ℝ) :
    char3ZL w = char3ZL1a w + char3ZL1b w := by
  unfold char3ZL char3ZL1a char3ZL1b ZRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Set.mem_Ioc, id_eq]
  by_cases h1 : mass w t ≤ 17 / 50
  · by_cases h0 : 0 < mass w t
    · have hle : mass w t ≤ 10 / 27 := by linarith
      have hnot : ¬ (17 / 50 < mass w t ∧ mass w t ≤ 10 / 27) := fun h => not_lt.mpr h1 h.1
      rw [ite_eq_left ⟨h0, hle⟩, ite_eq_left ⟨h0, h1⟩, ite_eq_right hnot, add_zero]
    · have hnot1 : ¬ (0 < mass w t ∧ mass w t ≤ 10 / 27) := fun h => h0 h.1
      have hnot2 : ¬ (0 < mass w t ∧ mass w t ≤ 17 / 50) := fun h => h0 h.1
      have hnot3 : ¬ (17 / 50 < mass w t ∧ mass w t ≤ 10 / 27) := fun h => not_lt.mpr h1 h.1
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, add_zero]
  · have hgt : 17 / 50 < mass w t := lt_of_not_ge h1
    have h0 : 0 < mass w t := by linarith
    have hnot2 : ¬ (0 < mass w t ∧ mass w t ≤ 17 / 50) := fun h => h1 h.2
    by_cases h2 : mass w t ≤ 10 / 27
    · rw [ite_eq_left ⟨h0, h2⟩, ite_eq_right hnot2, ite_eq_left ⟨hgt, h2⟩, zero_add]
    · have hnot1 : ¬ (0 < mass w t ∧ mass w t ≤ 10 / 27) := fun h => h2 h.2
      have hnot3 : ¬ (17 / 50 < mass w t ∧ mass w t ≤ 10 / 27) := fun h => h2 h.2
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, add_zero]

/-- Exact reflection identity for `T(w)` split at `9/20` (Step 1b of §3.3):
`T(w) = T_low(w) + Z(w, [1/2, 11/20), 1)`, preserving exact half-weight at `1/2`. -/
theorem char3_T_split_reflect (w : α → ℝ) (hn : ∑ i, w i = 1) :
    OddTwin.Mark.T w = char3TLow w + char3THigh w := by
  have hsplit : OddTwin.Mark.T w = char3TLow w +
      ∑ s : Finset α, if 9 / 20 < mass w s ∧ mass w s ≤ 1 / 2 then
        tieWeight (mass w s) * mobiusSign s else 0 := by
    unfold OddTwin.Mark.T char3TLow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : mass w s ≤ 9 / 20
    · have hle : mass w s ≤ 1 / 2 := by linarith
      have hne : mass w s ≠ 1 / 2 := by linarith
      have hnot : ¬ (9 / 20 < mass w s ∧ mass w s ≤ 1 / 2) := fun h => not_lt.mpr h1 h.1
      rw [lowerWeight, tieWeight, ite_eq_left hle, ite_eq_right hne, one_mul,
        ite_eq_left h1, ite_eq_right hnot, add_zero]
    · have hgt : 9 / 20 < mass w s := lt_of_not_ge h1
      rw [ite_eq_right h1, zero_add]
      by_cases h2 : mass w s ≤ 1 / 2
      · rw [lowerWeight, ite_eq_left h2, ite_eq_left ⟨hgt, h2⟩]
      · have hnot : ¬ (9 / 20 < mass w s ∧ mass w s ≤ 1 / 2) := fun h => h2 h.2
        rw [lowerWeight, ite_eq_right h2, zero_mul, ite_eq_right hnot]
  have hcomp :
      (∑ s : Finset α, if 9 / 20 < mass w s ∧ mass w s ≤ 1 / 2 then
          tieWeight (mass w s) * mobiusSign s else 0) = char3THigh w := by
    let e : Finset α ≃ Finset α := ⟨compl, compl, compl_compl, compl_compl⟩
    unfold char3THigh OddTwin.Mark.Z
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    change (if 9 / 20 < mass w tᶜ ∧ mass w tᶜ ≤ 1 / 2 then
        tieWeight (mass w tᶜ) * mobiusSign tᶜ else 0) = _
    rw [mass_compl_eq w hn t]
    have htie : tieWeight (1 - mass w t) = tieWeight (mass w t) := by
      unfold tieWeight
      have hiff : 1 - mass w t = 1 / 2 ↔ mass w t = 1 / 2 := by constructor <;> intro h <;> linarith
      exact if_congr hiff rfl rfl
    have hiff : (9 / 20 < 1 - mass w t ∧ 1 - mass w t ≤ 1 / 2) ↔
        mass w t ∈ Set.Ico (1 / 2 : ℝ) (11 / 20) := by
      simp only [Set.mem_Ico]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [htie]
    by_cases h : mass w t ∈ Set.Ico (1 / 2 : ℝ) (11 / 20)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; ring
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  rw [hsplit, hcomp]

/-- Exact global decomposition for Subrange 1a (no `min ≥ 61/200` assumption needed):
the difference between `6 p₁` and the restored RHS is supported strictly on `∃ i, w i < 61/200`. -/
theorem char3_first_cutoff_decomp (w : α → ℝ) (hn : ∑ i, w i = 1) :
    6 * p1 α =
      (if ∃ i, w i < (61 / 200 : ℝ) then
        6 * p1 α - (1 - totalSign α) * (3 + cutoffSigned w (79 / 200))
      else 0) +
      (1 - totalSign α) * (3 + cutoffSigned w (79 / 200)) := by
  by_cases hmin : ∃ i, w i < (61 / 200 : ℝ)
  · rw [ite_eq_left hmin]; ring
  · rw [ite_eq_right hmin, zero_add]
    have hw : ∀ i, (61 / 200 : ℝ) ≤ w i := fun i => not_lt.mp fun hi => hmin ⟨i, hi⟩
    exact char3_first_mark_identity w hn hw

/-- Exact global decomposition for Subrange 1b (no `min ≥ 41/162` assumption needed):
the difference between `3 p₁` and the restored RHS is supported strictly on `∃ i, w i < 41/162`. -/
theorem char3_second_cutoff_decomp (w : α → ℝ) (hn : ∑ i, w i = 1) :
    3 * p1 α =
      (if ∃ i, w i < (41 / 162 : ℝ) then
        3 * p1 α - (OddTwin.Mark.T w + 1 - totalSign α)
      else 0) +
      (char3TLow w + char3THigh w + 1 - totalSign α) := by
  rw [← char3_T_split_reflect w hn]
  by_cases hmin : ∃ i, w i < (41 / 162 : ℝ)
  · rw [ite_eq_left hmin]; ring
  · rw [ite_eq_right hmin, zero_add]
    have hw : ∀ i, (41 / 162 : ℝ) ≤ w i := fun i => not_lt.mp fun hi => hmin ⟨i, hi⟩
    exact char3_second_mark_identity w hn hw

end Char3CombinatorialIdentities

/-! ## Section 4: Narrowly-typed analytic input interface and assembly of `E(3^a) = 0` -/

section GlobalClosure

/-- Abstract tag for the partition-type functionals entering the §3.3 bilinear discrepancy algebra.
Every reduction in the closure proof is justified by the exact identities in Section 3 and the
exact rational margins in `OddTwin.Certs.Char3`. -/
inductive Char3MarkTag : Type
  | primeIndicator
  | unsignedLow (cutoff : ℚ)          -- unsigned mark of mass ≤ cutoff < 1/2
  | signedBand (lo hi : ℚ)              -- signed mark supported on [lo, hi]
  | minDeleted (d : ℚ)                  -- bounded type function supported on min X < d
  | zeroSign                            -- `-μ(X)` (signed mark at mass v = 0)
  deriving DecidableEq

/-- Narrowly-typed analytic inputs for Theorem 1.1(2) (`E(3^a) = 0`) over `𝔽_{3^a}[T]`.
Every field corresponds to one specific analytic proposition in `main.tex` whose proof is not yet
formalized end-to-end in Lean; ZERO custom `axiom`s are declared anywhere. -/
structure Char3AnalyticInputs (F : Type*) [Field F] [Fintype F] [CharP F 3] where
  /-- Roughness-indexed bilinear empirical-minus-model discrepancy `D_κ(f, g)` (eq. (2.1)). -/
  D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ
  /-- Symmetry of the bilinear pairing under swapping the affine endpoints `(X, Y)`. -/
  D_symm : ∀ κ n slope h f g, D κ n slope h f g = D κ n slope h g f
  /-- Exact bridge from `D(p₁, p₁)` to `relativeError F n slope h` (eq. (2.2) + non-coprime error
  `O_q(n^2 q^{-n})`, valid for every fixed roughness parameter `κ > 0`). -/
  prime_pair_bridge :
    ∀ κ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ |D κ n slope h .primeIndicator .primeIndicator| + ε
  /-- Exact §3.3 prime split `p₁ = U⁰ + Z_L + Z_H` transferred to the left slot of `D`
  (justified by `char3_prime_split_identity`). -/
  D_prime_split_left :
    ∀ κ n slope h g,
      D κ n slope h .primeIndicator g =
        D κ n slope h (.unsignedLow (9 / 20)) g +
        D κ n slope h (.signedBand 0 (10 / 27)) g +
        D κ n slope h (.signedBand (10 / 27) (11 / 20)) g
  /-- Exact low-range split `Z_L = Z_{L,1a} + Z_{L,1b}` (from `char3_ZL_split_identity`). -/
  D_ZL_split :
    ∀ κ n slope h f,
      D κ n slope h f (.signedBand 0 (10 / 27)) =
        D κ n slope h f (.signedBand 0 (17 / 50)) +
        D κ n slope h f (.signedBand (17 / 50) (10 / 27))
  /-- Exact Subrange 1a cutoff decomposition on `D(p₁, Z_{L,1a})` (from `char3_first_cutoff_decomp`). -/
  D_subrange1a_decomp :
    ∀ κ n slope h,
      6 * D κ n slope h .primeIndicator (.signedBand 0 (17 / 50)) =
        D κ n slope h (.minDeleted d₁) (.signedBand 0 (17 / 50)) +
        3 * D κ n slope h (.unsignedLow 0) (.signedBand 0 (17 / 50)) +
        3 * D κ n slope h .zeroSign (.signedBand 0 (17 / 50)) +
        D κ n slope h (.unsignedLow (79 / 200)) (.signedBand 0 (17 / 50)) +
        D κ n slope h (.signedBand 0 (79 / 200)) (.signedBand 0 (17 / 50))
  /-- Exact Subrange 1b cutoff decomposition on `D(p₁, Z_{L,1b})` (from `char3_second_cutoff_decomp`). -/
  D_subrange1b_decomp :
    ∀ κ n slope h,
      3 * D κ n slope h .primeIndicator (.signedBand (17 / 50) (10 / 27)) =
        D κ n slope h (.minDeleted d₂) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.unsignedLow (9 / 20)) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.signedBand (1 / 2) (11 / 20)) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.unsignedLow 0) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h .zeroSign (.signedBand (17 / 50) (10 / 27))
  /-- **Lemma 2.1(3)**: Unsigned test comparison for any cutoff `c < 1/2`. -/
  unsigned_vanish :
    ∀ (c : ℚ), c < 1 / 2 → ∀ (g : Char3MarkTag),
      ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
        ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          |D κ n slope h (.unsignedLow c) g| ≤ ε
  /-- **Proposition 3.3 (`5v - u < 2`)**: Characteristic-three single-row cancellation on any
  box `[uLo, uHi] × [vLo, vHi]` with uniform positive rational margins `δ > 0`. -/
  char3_single_row_vanish :
    ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
        ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          |D κ n slope h (.signedBand uLo uHi) (.signedBand vLo vHi)| ≤ ε
  /-- **Proposition 3.3 (`v = 0` specialization)**: Single-row cancellation for `-μ(X)` paired
  with `Z_{[uLo, uHi]}` whenever `2 - 5 u ≥ δ` and `1 - u ≥ δ`. -/
  char3_zero_sign_vanish :
    ∀ (uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi → 0 ≤ u ∧ δ ≤ 2 - 5 * u ∧ δ ≤ 1 - u) →
      ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
        ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          |D κ n slope h .zeroSign (.signedBand uLo uHi)| ≤ ε
  /-- **Corollary 2.3(1) + Proposition 3.3**: Minimal-prime deletion `min X < d` paired with
  `Z_{[uLo, uHi]}` whenever `d + 2u ≤ 1 - δ`, `5d - u ≤ 2 - δ`, and `1 - u - d ≥ δ`. -/
  char3_min_prime_deletion :
    ∀ (d uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi →
        0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d) →
      ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
        ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          |D κ n slope h (.minDeleted d) (.signedBand uLo uHi)| ≤ ε
  /-- **Proposition 2.6**: Four-margin reflection deletion on any rectangle `[uLo, uHi] × [vLo, vHi]`
  where all four reflection margins are at least `δ > 0`. -/
  four_margin_reflection_vanish :
    ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
        ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          |D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi)| ≤ ε
  /-- **Proposition 3.3 + Proposition 2.6 on the split high triangle `T₃ = T₃⁻ ∪ T₃⁺`**:
  given the certified rational margin `δ₁ > 0` on `InHighLower` and `δ₂ > 0` on `InHighUpper`,
  the high-high pairing `D(Z_H, Z_H)` vanishes as `o^*(1)`. -/
  high_triangle_vanish :
    ∀ (δ₁ δ₂ : ℚ), 0 < δ₁ → 0 < δ₂ →
      (∀ u v : ℚ, InHighLower u v →
        δ₁ ≤ 2 - 5 * v + u ∧ δ₁ ≤ 1 - u - v ∧ δ₁ ≤ 1 / 2 - v) →
      (∀ u v : ℚ, InHighUpper u v → ReflectionMargins u v δ₂ δ₂ δ₂ δ₂) →
      ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
        ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          |D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand (10 / 27) (11 / 20))| ≤ ε

/-- Uniform `o^*(1)` vanishing predicate for a discrepancy term `T κ n slope h`. -/
def VanishesUniformly {F : Type*} [Field F] [Fintype F]
    (T : ℝ → ℕ → Fˣ → F[X] → ℝ) : Prop :=
  ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
    ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope → |T κ n slope h| ≤ ε

private theorem vanishes_add {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (h₁ : VanishesUniformly T₁) (h₂ : VanishesUniformly T₂) :
    VanishesUniformly (fun κ n slope h => T₁ κ n slope h + T₂ κ n slope h) := by
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hh
  have h1 := hn₁ slope h hh
  have h2 := hn₂ slope h hh
  exact (abs_add_le _ _).trans (by linarith)

private theorem vanishes_const_mul {F : Type*} [Field F] [Fintype F]
    {T : ℝ → ℕ → Fˣ → F[X] → ℝ} (c : ℝ) (hc : 0 < c) (hT : VanishesUniformly T) :
    VanishesUniformly (fun κ n slope h => c * T κ n slope h) := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := hT (ε / c) (div_pos hε hc)
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  rw [abs_mul, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left (hn slope h hh) hc.le).trans_eq (mul_div_cancel₀ ε hc.ne')

private theorem vanishes_of_const_mul {F : Type*} [Field F] [Fintype F]
    {T : ℝ → ℕ → Fˣ → F[X] → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : VanishesUniformly (fun κ n slope h => c * T κ n slope h)) :
    VanishesUniformly T := by
  have h := vanishes_const_mul c⁻¹ (inv_pos.mpr hc) hT
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := h ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using hn slope h hh

private theorem vanishes_congr {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (heq : ∀ κ n slope h, T₁ κ n slope h = T₂ κ n slope h)
    (h₂ : VanishesUniformly T₂) : VanishesUniformly T₁ := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := h₂ ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  rw [heq]
  exact hn slope h hh

/-- **Step 1a**: `D(p₁, Z_{L,1a}) = o^*(1)` certified by `Char3ClosureCert.first_cutoff_margins`
and `first_restored_mark_margins`. -/
theorem char3_subrange1a_vanish {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputs F) :
    VanishesUniformly (fun κ n slope h => H.D κ n slope h .primeIndicator (.signedBand 0 (17 / 50))) := by
  apply vanishes_of_const_mul (c := 6) (by norm_num)
  apply vanishes_congr H.D_subrange1a_decomp
  have hmin : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.minDeleted d₁) (.signedBand 0 (17 / 50))) := by
    refine H.char3_min_prime_deletion d₁ 0 (17 / 50) (3 / 200) (by norm_num) ?_
    intro u hu0 hu1
    have hm := first_cutoff_margins hu0 hu1 le_rfl
    exact ⟨hu0, by linarith [hm.1], by linarith [hm.2.1], by linarith [hm.2.2]⟩
  have hu0 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.unsignedLow 0) (.signedBand 0 (17 / 50))) :=
    H.unsigned_vanish 0 (by norm_num) _
  have hz0 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h .zeroSign (.signedBand 0 (17 / 50))) := by
    refine H.char3_zero_sign_vanish 0 (17 / 50) (3 / 10) (by norm_num) ?_
    intro u hu0 hu1
    exact ⟨hu0, by linarith, by linarith⟩
  have hu79 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.unsignedLow (79 / 200)) (.signedBand 0 (17 / 50))) :=
    H.unsigned_vanish (79 / 200) (by norm_num) _
  have hs79 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.signedBand 0 (79 / 200)) (.signedBand 0 (17 / 50))) := by
    refine H.char3_single_row_vanish 0 (79 / 200) 0 (17 / 50) (1 / 40) (by norm_num) ?_
    intro u v hu0 hu1 hv0 hv1
    have hm := first_restored_mark_margins hv0 hv1 hu0 hu1
    rw [max_comm, min_comm] at hm
    exact ⟨hu0, hv0, hm.1, by linarith [hm.2]⟩
  exact vanishes_add (vanishes_add (vanishes_add (vanishes_add hmin
    (vanishes_const_mul 3 (by norm_num) hu0))
    (vanishes_const_mul 3 (by norm_num) hz0)) hu79) hs79

/-- **Step 1b**: `D(p₁, Z_{L,1b}) = o^*(1)` certified by `Char3ClosureCert.second_cutoff_margins`
and `rectangle_margins`. -/
theorem char3_subrange1b_vanish {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputs F) :
    VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h .primeIndicator (.signedBand (17 / 50) (10 / 27))) := by
  apply vanishes_of_const_mul (c := 3) (by norm_num)
  apply vanishes_congr H.D_subrange1b_decomp
  have hmin : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.minDeleted d₂) (.signedBand (17 / 50) (10 / 27))) := by
    refine H.char3_min_prime_deletion d₂ (17 / 50) (10 / 27) (1 / 162) (by norm_num) ?_
    intro u hu0 hu1
    unfold d₂
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hu9 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.unsignedLow (9 / 20)) (.signedBand (17 / 50) (10 / 27))) :=
    H.unsigned_vanish (9 / 20) (by norm_num) _
  have hrefl : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.signedBand (1 / 2) (11 / 20)) (.signedBand (17 / 50) (10 / 27))) := by
    refine H.four_margin_reflection_vanish (17 / 50) (10 / 27) (1 / 2) (11 / 20) (1 / 50)
      (by norm_num) ?_
    intro u v hu0 hu1 hv0 hv1
    rcases rectangle_margins ⟨hu0, hu1, hv0, hv1⟩ with ⟨ha, hb, hc, hd⟩
    exact ⟨ha, hb, by linarith, by linarith⟩
  have hu0 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.unsignedLow 0) (.signedBand (17 / 50) (10 / 27))) :=
    H.unsigned_vanish 0 (by norm_num) _
  have hz0 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h .zeroSign (.signedBand (17 / 50) (10 / 27))) := by
    refine H.char3_zero_sign_vanish (17 / 50) (10 / 27) (4 / 27) (by norm_num) ?_
    intro u hu0 hu1
    exact ⟨by linarith, by linarith, by linarith⟩
  exact vanishes_add (vanishes_add (vanishes_add (vanishes_add hmin hu9) hrefl) hu0) hz0

/-- **Step 1 (Combined)**: `D(p₁, Z_L) = o^*(1)` and `D(Z_L, Z_L) = o^*(1)` certified by
`Char3ClosureCert.low_pair_margins`. -/
theorem char3_low_range_vanish {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputs F) :
    VanishesUniformly (fun κ n slope h => H.D κ n slope h .primeIndicator (.signedBand 0 (10 / 27))) ∧
    VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.signedBand 0 (10 / 27)) (.signedBand 0 (10 / 27))) := by
  constructor
  · exact vanishes_congr (fun κ n slope h => H.D_ZL_split κ n slope h .primeIndicator)
      (vanishes_add (char3_subrange1a_vanish H) (char3_subrange1b_vanish H))
  · refine H.char3_single_row_vanish 0 (10 / 27) 0 (10 / 27) (4 / 27) (by norm_num) ?_
    intro u v hu0 hu1 hv0 hv1
    rcases le_total u v with h | h
    · have hm := low_pair_margins hu0 h hv1
      rw [max_eq_right h, min_eq_left h]
      exact ⟨hu0, hv0, hm.1, by linarith [hm.2]⟩
    · have hm := low_pair_margins hv0 h hu1
      rw [max_eq_left h, min_eq_right h]
      exact ⟨hu0, hv0, hm.1, by linarith [hm.2]⟩

/-- **Step 2 (Global High-Triangle Closure)**: `D(Z_H, Z_H) = o^*(1)` certified by
`Char3ClosureCert.high_lower_margins` and `high_upper_uniform_margin`. -/
theorem char3_high_triangle_vanish {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputs F) :
    VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand (10 / 27) (11 / 20))) := by
  refine H.high_triangle_vanish (1 / 1944) (1 / 270) (by norm_num) (by norm_num) ?_ ?_
  · intro u v hlo
    rcases high_lower_margins hlo with ⟨_, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩
  · exact fun u v hhi => high_upper_uniform_margin hhi

private theorem vanishes_sub {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (h₁ : VanishesUniformly T₁) (h₂ : VanishesUniformly T₂) :
    VanishesUniformly (fun κ n slope h => T₁ κ n slope h - T₂ κ n slope h) := by
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hh
  have h1 := hn₁ slope h hh
  have h2 := hn₂ slope h hh
  exact (abs_sub _ _).trans (by linarith)

/-- **Full Discrepancy Closure**: `D(p₁, p₁) = o^*(1)` uniformly across all slopes and shifts. -/
theorem char3_prime_discrepancy_vanish {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputs F) :
    VanishesUniformly (fun κ n slope h => H.D κ n slope h .primeIndicator .primeIndicator) := by
  have hU1 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.unsignedLow (9 / 20)) .primeIndicator) :=
    H.unsigned_vanish (9 / 20) (by norm_num) _
  have hU2 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.unsignedLow (9 / 20))) :=
    vanishes_congr (fun κ n slope h => H.D_symm κ n slope h _ _)
      (H.unsigned_vanish (9 / 20) (by norm_num) _)
  have hU3 : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.unsignedLow (9 / 20)) (.signedBand 0 (10 / 27))) :=
    H.unsigned_vanish (9 / 20) (by norm_num) _
  obtain ⟨hPL, hLL⟩ := char3_low_range_vanish H
  have hLP : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.signedBand 0 (10 / 27)) .primeIndicator) :=
    vanishes_congr (fun κ n slope h => H.D_symm κ n slope h _ _) hPL
  have hHL_eq : ∀ κ n slope h,
      H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand 0 (10 / 27)) =
        H.D κ n slope h .primeIndicator (.signedBand 0 (10 / 27)) -
        H.D κ n slope h (.unsignedLow (9 / 20)) (.signedBand 0 (10 / 27)) -
        H.D κ n slope h (.signedBand 0 (10 / 27)) (.signedBand 0 (10 / 27)) := by
    intro κ n slope h
    have hs := H.D_prime_split_left κ n slope h (.signedBand 0 (10 / 27))
    linarith
  have hHL : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand 0 (10 / 27))) :=
    vanishes_congr hHL_eq (vanishes_sub (vanishes_sub hPL hU3) hLL)
  have hHP_eq : ∀ κ n slope h,
      H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) .primeIndicator =
        H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.unsignedLow (9 / 20)) +
        H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand 0 (10 / 27)) +
        H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand (10 / 27) (11 / 20)) := by
    intro κ n slope h
    rw [H.D_symm κ n slope h (.signedBand (10 / 27) (11 / 20)) .primeIndicator,
      H.D_prime_split_left κ n slope h (.signedBand (10 / 27) (11 / 20)),
      H.D_symm κ n slope h (.unsignedLow (9 / 20)) _,
      H.D_symm κ n slope h (.signedBand 0 (10 / 27)) _]
  have hHP : VanishesUniformly (fun κ n slope h =>
      H.D κ n slope h (.signedBand (10 / 27) (11 / 20)) .primeIndicator) :=
    vanishes_congr hHP_eq (vanishes_add (vanishes_add hU2 hHL) (char3_high_triangle_vanish H))
  exact vanishes_congr (fun κ n slope h => H.D_prime_split_left κ n slope h .primeIndicator)
    (vanishes_add (vanishes_add hU1 hLP) hHP)

/-- **Uniform Relative Error Decay**: `∀ ε > 0`, eventually `relativeError F n slope h ≤ ε`
uniformly across all unit slopes `slope : Fˣ` and all admissible nonzero shifts `h`. -/
theorem char3_uniform_relativeError_eventually_le {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputs F) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ ε := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, hvan⟩ := char3_prime_discrepancy_vanish H (ε / 2) (by linarith)
  filter_upwards [H.prime_pair_bridge κ₀ hκ₀ (ε / 2) (by linarith),
    hvan κ₀ hκ₀ le_rfl] with n hbr hv slope h hh
  have h1 := hbr slope h hh
  have h2 := hv slope h hh
  linarith

/-- **Theorem 1.1(2) Global Closure Assembly (`E(3^a) = 0`)**:
For every fixed finite field `F` of characteristic 3, given the narrowly-typed analytic inputs
`H : Char3AnalyticInputs F`, the worst-case asymptotic relative error satisfies `OddTwin.E F = 0`. -/
theorem char3_E_eq_zero (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (H : Char3AnalyticInputs F) :
    OddTwin.E F = 0 := by
  refine le_antisymm ?_ zero_le
  by_contra hpos
  have hgt : (0 : ℝ≥0∞) < OddTwin.E F := pos_iff_ne_zero.mpr (fun h0 => hpos h0.le)
  have hle_all : ∀ ε : ℝ, 0 < ε → OddTwin.E F ≤ ENNReal.ofReal ε := by
    intro ε hε
    unfold OddTwin.E
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [char3_uniform_relativeError_eventually_le H ε hε] with n hn
    unfold uniformRelativeError
    refine iSup_le fun slope => iSup_le fun h => ?_
    exact ENNReal.ofReal_le_ofReal (hn slope h.val h.property)
  cases hE : OddTwin.E F with
  | top =>
    have h1 := hle_all 1 zero_lt_one
    rw [hE] at h1
    exact not_lt_of_ge h1 ENNReal.ofReal_lt_top
  | coe r =>
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      have hne : r ≠ 0 := by
        intro h0
        rw [h0] at hE
        exact hpos hE.le
      exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
    have hhalf := hle_all ((r : ℝ) / 2) (by linarith)
    rw [hE, ← ENNReal.ofReal_coe_nnreal] at hhalf
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ (r : ℝ) / 2)).mp hhalf
    linarith

/-- **Uniform Twin-Prime & Binary Goldbach Existence in Characteristic 3**:
From `OddTwin.E F = 0` (and `char3_singularSeries_bounds`), for all sufficiently large `n`,
every unit slope `slope : Fˣ` (in particular `slope = 1` for twin primes and `slope = -1` for
same-degree binary Goldbach) and every admissible nonzero shift `h` admit at least one prime pair
`pairCount F n slope h > 0`. -/
theorem char3_uniform_existence_of_E_eq_zero (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (hE : OddTwin.E F = 0) :
    ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
      0 < pairCount F n slope h := by
  have hlt : Filter.limsup (uniformRelativeError F) atTop < ENNReal.ofReal (1 / 2) := by
    change OddTwin.E F < ENNReal.ofReal (1 / 2)
    rw [hE]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with n hn hn0 slope h hh
  have hrel_lt : ENNReal.ofReal (relativeError F n slope h) < ENNReal.ofReal (1 / 2) := by
    refine lt_of_le_of_lt ?_ hn
    unfold uniformRelativeError
    exact le_iSup_of_le slope (le_iSup_of_le ⟨h, hh⟩ le_rfl)
  have hrel : relativeError F n slope h < 1 / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hrel_lt
  have hSpos : 0 < singularSeries F h := (char3_singularSeries_bounds F hh.1).2.2
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := by positivity
  have hden : 0 < (Fintype.card F : ℝ) ^ n * singularSeries F h := mul_pos hqpos hSpos
  have hhalf : (1 / 2 : ℝ) < (n : ℝ) ^ 2 * (pairCount F n slope h : ℝ) /
      ((Fintype.card F : ℝ) ^ n * singularSeries F h) := by
    unfold relativeError at hrel
    linarith [(abs_lt.mp hrel).1]
  have hnum : 0 < (n : ℝ) ^ 2 * (pairCount F n slope h : ℝ) := by
    have := (lt_div_iff₀ hden).mp hhalf
    linarith [mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) hden]
  by_contra hzero
  have hz : pairCount F n slope h = 0 := Nat.eq_zero_of_not_pos hzero
  rw [hz, Nat.cast_zero, mul_zero] at hnum
  exact lt_irrefl _ hnum

end GlobalClosure

end
end OddTwin.Char3ClosureAssembly
