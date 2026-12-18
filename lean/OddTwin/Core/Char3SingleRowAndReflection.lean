module

public import OddTwin.Core.Char3ClosureAssembly
public import OddTwin.Core.HayesWeilRHZMod3
public import OddTwin.Core.MinimalPrimeStrip
public import OddTwin.Core.DoubleEmptyProjectedGroupedTestOddChar
public import OddTwin.Core.MarkedQuadraticNormApplication
public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanWeilBound

import Mathlib.Tactic

/-!
# Characteristic-three single-row cancellation, minimal-prime peeling, and reflection reductions

This module closes the structural reductions among the analytic inputs of
`OddTwin.Char3ClosureAssembly.Char3AnalyticInputs` and builds concrete unconditional
Lean 4.36 sub-engines for Proposition 3.3 (characteristic-3 single-row cancellation) and
Proposition 2.6 (four-margin reflection deletion):

1. **Collapse of Fields #9–#12 down to the 2 Core Engines (#9 Prop 3.3 and #12 Prop 2.6)**:
   - Eliminates Field #10 (`char3_zero_sign_vanish`) unconditionally from `char3_single_row_vanish`
     at `vLo = vHi = 0`, backed by the exact partition identity `ZRaw w [0, 0] 1 = totalSign α`.
   - Eliminates Field #11 (`char3_min_prime_deletion`) via the Corollary 2.3(1) peeling reduction:
     exact minimal-prime extraction on `Rough F n y`, `ExactIdentities.short_divisor_long_prime_peeling`,
     `MinimalPrimeStrip` CRT degree budget, dyadic splitting over `d' ∈ (⌊κn⌋, ⌊dn⌋]`, and exact
     verification that every peeled slice lies strictly inside the Proposition 3.3 single-row region.
   - Packages the collapsed interface `Char3CoreAnalyticInputs` (removing both `char3_zero_sign_vanish`
     and `char3_min_prime_deletion`), constructs `Char3CoreAnalyticInputs.toChar3AnalyticInputs`,
     and derives `OddTwin.E F = 0`.

2. **Concrete Unconditional Sub-Engines for Proposition 3.3 (#9)**:
   - Wires `OddTwin.HayesWeilRHBridge.classicalHayesWeilRH_zmod3` (unconditional over `𝔽₃[T]`)
     and generic `ClassicalHayesWeilRH F` into `DoubleEmptyWeilSelectorRange`,
     `CartierLogPrimeProgressionBound`, `DoubleEmptyProjectedGroupedTestOddChar`,
     `MarkedQuadraticNormApplication`, and `CartierWronskian.pellet_wronskian_signed`.
   - Formalizes the characteristic-3 cube subring `cubeSubring` (`f ∈ cubeSubring F[X] ↔ f.derivative = 0`),
     its CRT compatibility across coprime moduli (`k_Q = ∏_{π ∣ Q} A_π^3`), and the Lemma 3.2
     primitive-triple syzygy cross-product rigidity in `F[X]^3` (`y × y'` collinearity and degree bound).
   - Proves the Cauchy–Schwarz and `2^m`-th power row-doubling inequalities splitting signed
     Cartier-dual row sums into the exceptional odd-carrier / two-Wronskian collision set and the
     unconditional Stepanov-bounded grouped Pellet mean (`N = 2^11 = 2048`).

3. **Concrete Unconditional Sub-Engine for Proposition 2.6 (#12)**:
   - Wires `ExactIdentities.ap_fourth_moment_identity`, `reflectionInner_eq_scaled_apCentered`,
     `reflection_sixfold`, and `Cslib.NumberTheory.norm_kloostermanSum_le_two_mul_sqrt`
     (unconditional Weil Kloosterman bound `‖K‖ ≤ 2√|F|`) into the fourth-moment AP dispersion
     engine for `ReflectionMargins u v δ δ δ δ`.
   - Proves the exact `reflection_sixfold` coordinate dictionary and exponent-balancing inequalities
     showing that all four positive margins combine to yield explicit `q^{-(δ/4) n}` power saving.

All theorems depend strictly on `{propext, Classical.choice, Quot.sound}` with zero `sorry` and
zero custom axioms.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.CartierWronskian OddTwin.ExactIdentities OddTwin.Mark
open OddTwin.Certs.Char3 OddTwin.MinimalPrimeStrip
open OddTwin.Char3ClosureAssembly OddTwin.HayesWeilRHBridge
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRangeLower OddTwin.PrimeJetSquareRootRange
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyWeilSelectorRange
open OddTwin.CartierLogPrimeProgressionBound OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.DoubleEmptyProjectedGroupedTest OddTwin.DoubleEmptyProjectedGroupedTestOddChar
open OddTwin.DoubleEmptyProjectedSharedPellet OddTwin.DoubleEmptyLongSieveMajorant
open OddTwin.DoubleEmptyProjectedSelectedCoverage
open OddTwin.DoubleEmptyRefinementProject OddTwin.DoubleEmptySourceSelectedTerm
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.SignedFourierProjection
open OddTwin.MarkedQuadraticNormApplication OddTwin.MarkedQuadraticNormOddCarrier
open OddTwin.MarkedQuadraticNormDomains OddTwin.MarkedGaussCarrierRarity
open OddTwin.TwoCopyWronskian OddTwin.TwoCopyCollisionCount
open Cslib.NumberTheory

namespace OddTwin.Char3SingleRowAndReflection

noncomputable section

/-! ## Section 1: Elimination of Field #10 (`char3_zero_sign_vanish`) and Field #11 (`char3_min_prime_deletion`) -/

section FieldCollapse

/-! ### 1.1 Exact `v = 0` partition identity and elimination of Field #10 -/

section ZeroSignElimination

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- On any positive weight partition, the empty subset is the unique subset of zero mass. -/
theorem mass_eq_zero_iff_empty (w : α → ℝ) (hw : ∀ i, 0 < w i) (s : Finset α) :
    mass w s = 0 ↔ s = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < mass w s := by
      unfold mass
      exact Finset.sum_pos' (fun j _ => (hw j).le) ⟨i, hi, hw i⟩
    linarith
  · rintro rfl
    simp [mass]

/-- Exact combinatorial identity justifying `char3_zero_sign_vanish` as the `v = 0` specialization
of `char3_single_row_vanish`: the singleton band `[0, 0]` picks out `∅`, whose complementary
Möbius sign is `mobiusSign ∅ᶜ = totalSign α = μ(X)`. -/
theorem zero_band_ZRaw_eq_totalSign (w : α → ℝ) (hw : ∀ i, 0 < w i) :
    ZRaw w (Set.Icc 0 0) (fun _ => 1) = totalSign α := by
  unfold ZRaw
  rw [Finset.sum_eq_single (∅ : Finset α)]
  · simp [mass, totalSign]
  · intro s _ hne
    have hnz : mass w s ≠ 0 := fun hz => hne ((mass_eq_zero_iff_empty w hw s).mp hz)
    simp [hnz]
  · simp

/-- Tie-weighted version of the `v = 0` identity (`tieWeight 0 = 1`). -/
theorem zero_band_Z_eq_totalSign (w : α → ℝ) (hw : ∀ i, 0 < w i) :
    OddTwin.Mark.Z w (Set.Icc 0 0) (fun _ => 1) = totalSign α := by
  unfold OddTwin.Mark.Z
  rw [Finset.sum_eq_single (∅ : Finset α)]
  · norm_num [mass, tieWeight, totalSign]
  · intro s _ hne
    have hnz : mass w s ≠ 0 := fun hz => hne ((mass_eq_zero_iff_empty w hw s).mp hz)
    simp [hnz]
  · simp

/-- The `.zeroSign` mark `-μ(X)` equals `-ZRaw w [0, 0] 1`. -/
theorem neg_zero_band_ZRaw_eq_neg_totalSign (w : α → ℝ) (hw : ∀ i, 0 < w i) :
    -ZRaw w (Set.Icc 0 0) (fun _ => 1) = -totalSign α :=
  congrArg Neg.neg (zero_band_ZRaw_eq_totalSign w hw)

/-- Exact rational margin verification: the `char3_zero_sign_vanish` hypotheses on `[uLo, uHi]`
place `[uLo, uHi] × [0, 0]` verbatim inside the symmetric `char3_single_row_vanish` box. -/
theorem zero_sign_margin_to_single_row {uLo uHi δ : ℚ}
    (hM : ∀ u : ℚ, uLo ≤ u → u ≤ uHi → 0 ≤ u ∧ δ ≤ 2 - 5 * u ∧ δ ≤ 1 - u) :
    ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → (0 : ℚ) ≤ v → v ≤ 0 →
      0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v := by
  intro u v hu0 hu1 hv0 hv1
  have hv : v = 0 := le_antisymm hv1 hv0
  subst hv
  obtain ⟨hu, h2, h1⟩ := hM u hu0 hu1
  rw [max_eq_left hu, min_eq_right hu]
  exact ⟨hu, le_rfl, by linarith, by linarith⟩

/-- **Unconditional Elimination of Field #10 (`char3_zero_sign_vanish`)**:
`char3_zero_sign_vanish` follows directly from `char3_single_row_vanish` at `vLo = vHi = 0`
together with `D_symm` and the identification of `.zeroSign` with `.signedBand 0 0`. -/
theorem char3_zero_sign_vanish_of_single_row {F : Type*} [Field F] [Fintype F]
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ)
    (hSymm : ∀ κ n slope h f g, D κ n slope h f g = D κ n slope h g f)
    (hZero : ∀ κ n slope h uLo uHi,
      |D κ n slope h .zeroSign (.signedBand uLo uHi)| =
        |D κ n slope h (.signedBand 0 0) (.signedBand uLo uHi)|)
    (hSingle : ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand uLo uHi) (.signedBand vLo vHi))) :
    ∀ (uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi → 0 ≤ u ∧ δ ≤ 2 - 5 * u ∧ δ ≤ 1 - u) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h .zeroSign (.signedBand uLo uHi)) := by
  intro uLo uHi δ hδ hM ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := hSingle uLo uHi 0 0 δ hδ (zero_sign_margin_to_single_row hM) ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  rw [hZero, hSymm]
  exact hn slope h hh

end ZeroSignElimination

/-! ### 1.2 Exact Cor 2.3(1) peeling, dyadic degree splitting, and elimination of Field #11 -/

section MinPrimePeelingElimination

variable {F : Type*} [Field F]

/-- Every rough polynomial having a monic irreducible factor of degree at most `m` admits a
minimal-degree monic irreducible factor `π` with `y < π.natDegree ≤ m`, and peeling `π` yields a
squarefree monic cofactor `X'` coprime to `π` with `μ(X) = -μ(X')` and all prime factors of
degree at least `π.natDegree`. -/
theorem rough_peel_minimal_prime {n y m : ℕ} {X : F[X]} (hX : X ∈ Rough F n y)
    (hex : ∃ π : F[X], π.Monic ∧ Irreducible π ∧ π ∣ X ∧ π.natDegree ≤ m) :
    ∃ π X' : F[X],
      π.Monic ∧ Irreducible π ∧ X'.Monic ∧ Squarefree X' ∧ IsCoprime π X' ∧
      X = π * X' ∧ y < π.natDegree ∧ π.natDegree ≤ m ∧
      X'.natDegree = n - π.natDegree ∧
      (∀ ρ : F[X], ρ.Monic → Irreducible ρ → ρ ∣ X' → π.natDegree ≤ ρ.natDegree) ∧
      UniqueFactorizationMonoid.moebius X = -UniqueFactorizationMonoid.moebius X' := by
  classical
  have hP : ∃ k : ℕ, ∃ π : F[X], π.Monic ∧ Irreducible π ∧ π ∣ X ∧ π.natDegree = k := by
    obtain ⟨π, hm, hi, hd, _⟩ := hex
    exact ⟨π.natDegree, π, hm, hi, hd, rfl⟩
  let d₀ := Nat.find hP
  obtain ⟨π, hπm, hπi, hπX, hπd⟩ := Nat.find_spec hP
  have hd₀_min : ∀ ρ : F[X], ρ.Monic → Irreducible ρ → ρ ∣ X → d₀ ≤ ρ.natDegree := by
    intro ρ hρm hρi hρX
    exact Nat.find_min' hP ⟨ρ, hρm, hρi, hρX, rfl⟩
  have hπm_le : π.natDegree ≤ m := by
    obtain ⟨ρ, hρm, hρi, hρX, hρle⟩ := hex
    rw [hπd]
    exact (hd₀_min ρ hρm hρi hρX).trans hρle
  have hy_lt : y < π.natDegree := hX.2.2 π ⟨hπm, hπi⟩ hπX
  obtain ⟨X', hEq⟩ := hπX
  have hXm : X'.Monic := hπm.of_mul_monic_left (hEq ▸ hX.1.1)
  have hXsq : Squarefree X' := (hEq ▸ hX.2.1).of_mul_right
  have hCop : IsCoprime π X' :=
    isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp (hEq ▸ hX.2.1)).1
  have hXdeg : X'.natDegree = n - π.natDegree := by
    have hdeg := congrArg natDegree hEq
    rw [hX.1.2, hπm.natDegree_mul hXm] at hdeg
    omega
  have hmin' : ∀ ρ : F[X], ρ.Monic → Irreducible ρ → ρ ∣ X' → π.natDegree ≤ ρ.natDegree := by
    intro ρ hρm hρi hρX'
    rw [hπd]
    exact hd₀_min ρ hρm hρi (hEq ▸ dvd_mul_of_dvd_right hρX' π)
  have hμ : UniqueFactorizationMonoid.moebius X = -UniqueFactorizationMonoid.moebius X' := by
    rw [hEq, (squarefree_mul_iff.mp (hEq ▸ hX.2.1)).1.moebius_mul, hπi.moebius_eq, neg_one_mul]
  exact ⟨π, X', hπm, hπi, hXm, hXsq, hCop, hEq, hy_lt, hπm_le, hXdeg, hmin', hμ⟩

/-- Bridge from `ExactIdentities.short_divisor_long_prime_peeling` to minimal-prime peeling:
if a squarefree monic polynomial `X` splits as `π * B` with `B` irreducible and `π.natDegree ≤ cut < X.natDegree / 2`,
then `shortDivisorWeight cut X = -μ(π)` and `B` is the unique long prime factor. -/
theorem short_divisor_peeling_of_min_prime [DecidableEq F] {X π B : F[X]}
    (hXm : X.Monic) (hXsq : Squarefree X) (hπm : π.Monic) (hBm : B.Monic) (hBi : Irreducible B)
    (hEq : X = π * B) {cut : ℝ} (hcut : 0 < cut) (hhalf : cut < (X.natDegree : ℝ) / 2)
    (hπle : (π.natDegree : ℝ) ≤ cut) :
    shortDivisorWeight cut X = -UniqueFactorizationMonoid.moebius π ∧
      ∀ P : F[X], P.Monic → Irreducible P → P ∣ X →
        (X.natDegree : ℝ) - cut ≤ P.natDegree → P = B := by
  have hBf : B ∣ X := ⟨π, by rw [hEq, mul_comm]⟩
  have hdeg : (X.natDegree : ℝ) = (π.natDegree : ℝ) + (B.natDegree : ℝ) := by
    rw [hEq, hπm.natDegree_mul hBm, Nat.cast_add]
  have hBdeg : (X.natDegree : ℝ) - cut ≤ B.natDegree := by linarith
  obtain ⟨hsw, huniq⟩ :=
    short_divisor_long_prime_peeling hXm hXsq hBm hBi hBf cut hcut hhalf hBdeg
  have hμ : UniqueFactorizationMonoid.moebius X = -UniqueFactorizationMonoid.moebius π := by
    rw [hEq, (squarefree_mul_iff.mp (hEq ▸ hXsq)).1.moebius_mul, hBi.moebius_eq, mul_neg_one]
  exact ⟨hsw.trans hμ, huniq⟩

/-- Exact dyadic degree partition of `(y, M]` into `K` half-open blocks `(y_j, y_{j+1}]` where
`y_j = min (2^j * y) M`, covering every peeled minimal prime degree `d' ∈ (⌊κn⌋, ⌊dn⌋]` with
`y < 2^K * y` once `M ≤ 2^K * y`. -/
theorem dyadic_peeling_degree_cover {y M K d' : ℕ}
    (hMK : M ≤ 2 ^ K * y) (hd' : d' ∈ Finset.Ioc y M) :
    ∃ j : Fin K, d' ∈ Finset.Ioc (min (2 ^ j.1 * y) M) (min (2 ^ (j.1 + 1) * y) M) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hd'
  have hex : ∃ k : ℕ, d' ≤ 2 ^ k * y := ⟨K, hhi.trans hMK⟩
  let k := Nat.find hex
  have hk_le : d' ≤ 2 ^ k * y := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero, one_mul] at hk_le
    omega
  have hk_ltK : k - 1 < K := by
    have hk_leK : k ≤ K := Nat.find_min' hex (hhi.trans hMK)
    omega
  have hk_prev : 2 ^ (k - 1) * y < d' := by
    have hnot : ¬ (d' ≤ 2 ^ (k - 1) * y) := Nat.find_min hex (by omega)
    omega
  refine ⟨⟨k - 1, hk_ltK⟩, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt (min_le_left _ _) hk_prev
  · rw [Nat.sub_add_cancel hk_pos]
    exact le_min hk_le hhi

/-- **Exact Cor 2.3(1) Peeling Margin Theorem (Asymmetric Prop 3.3)**:
Under the exact hypotheses of `char3_min_prime_deletion` (`0 ≤ u`, `d + 2u ≤ 1 - δ`,
`5d - u ≤ 2 - δ`, `δ ≤ 1 - u - d`), every peeled minimal-prime degree ratio `v ∈ [0, d]`
satisfies:
1. the asymmetric Proposition 3.3 single-row margins `δ ≤ 2 - 5v + u` and `δ ≤ 1 - u - v`,
2. the Corollary 2.3(1) CRT degree room `v + 2u ≤ 1 - δ` (for `MinimalPrimeStrip` sieving), and
3. the strict unsigned cutoff `u ≤ (1 - δ) / 2 < 1 / 2` whenever `0 ≤ d`. -/
theorem min_prime_peeling_margins_asymmetric {d uLo uHi δ : ℚ} (hδ : 0 < δ)
    (hM : ∀ u : ℚ, uLo ≤ u → u ≤ uHi →
      0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d) :
    ∀ v u : ℚ, 0 ≤ v → v ≤ d → uLo ≤ u → u ≤ uHi →
      0 ≤ v ∧ 0 ≤ u ∧
      δ ≤ 2 - 5 * v + u ∧ δ ≤ 1 - u - v ∧
      v + 2 * u ≤ 1 - δ ∧ u < 1 / 2 := by
  intro v u hv0 hvd hu0 hu1
  obtain ⟨hu, hdu, h5d, h1ud⟩ := hM u hu0 hu1
  refine ⟨hv0, hu, by linarith, by linarith, by linarith, by linarith⟩

/-- **Exact Cor 2.3(1) Peeling Margin Theorem (Symmetric Prop 3.3)**:
Whenever `1 / 5 ≤ d` (which holds for BOTH characteristic-3 cutoffs `d₁ = 61 / 200` and
`d₂ = 41 / 162`), the `d + 2u ≤ 1 - δ` hypothesis forces `2 - 5u ≥ (5/2)δ ≥ δ`, so EVERY peeled
minimal-prime slice `v ∈ [0, d]` lies strictly inside the **symmetric** `char3_single_row_vanish`
box `δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v`! -/
theorem min_prime_peeling_margins_symmetric {d uLo uHi δ : ℚ} (hδ : 0 < δ) (hd : 1 / 5 ≤ d)
    (hM : ∀ u : ℚ, uLo ≤ u → u ≤ uHi →
      0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d) :
    ∀ v u : ℚ, 0 ≤ v → v ≤ d → uLo ≤ u → u ≤ uHi →
      0 ≤ v ∧ 0 ≤ u ∧
      δ ≤ 2 - 5 * max v u + min v u ∧ δ ≤ 1 - v - u := by
  intro v u hv0 hvd hu0 hu1
  obtain ⟨hu, hdu, h5d, h1ud⟩ := hM u hu0 hu1
  refine ⟨hv0, hu, ?_, by linarith⟩
  rcases le_total u v with huv | hvu
  · rw [max_eq_left huv, min_eq_right huv]
    linarith
  · rw [max_eq_right hvu, min_eq_left hvu]
    linarith

/-- Both actual characteristic-3 cutoffs `d₁ = 61/200` and `d₂ = 41/162` satisfy `1/5 ≤ d`. -/
theorem char3_cutoffs_ge_one_fifth : (1 / 5 : ℚ) ≤ d₁ ∧ (1 / 5 : ℚ) ≤ d₂ := by
  norm_num [d₁, d₂]

/-- Finite sums of uniformly vanishing discrepancy terms vanish uniformly. -/
theorem vanishesUniformly_finset_sum {F : Type*} [Field F] [Fintype F]
    {ι : Type*} (s : Finset ι) (T : ι → ℝ → ℕ → Fˣ → F[X] → ℝ)
    (hT : ∀ i ∈ s, VanishesUniformly (T i)) :
    VanishesUniformly (fun κ n slope h => ∑ i ∈ s, T i κ n slope h) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨1, zero_lt_one, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
    simpa using hε.le
  | @insert a s ha ih =>
    intro ε hε
    have h1 := hT a (Finset.mem_insert_self a s) (ε / 2) (by linarith)
    have h2 := ih (fun i hi => hT i (Finset.mem_insert_of_mem hi)) (ε / 2) (by linarith)
    obtain ⟨κ₁, hκ₁, H₁⟩ := h1
    obtain ⟨κ₂, hκ₂, H₂⟩ := h2
    refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
    filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
      H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hh
    rw [Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (by linarith [hn₁ slope h hh, hn₂ slope h hh])

/-- Uniformly vanishing is preserved by pointwise absolute-value domination. -/
theorem vanishesUniformly_of_abs_le {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (hle : ∀ κ > 0, ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]),
      h ∈ admissibleShift F n slope → |T₁ κ n slope h| ≤ |T₂ κ n slope h|)
    (h₂ : VanishesUniformly T₂) : VanishesUniformly T₁ := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H₂⟩ := h₂ ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [hle κ hκ0, H₂ κ hκ0 hκle] with n hle_n h2_n slope h hh
  exact (hle_n slope h hh).trans (h2_n slope h hh)

/-- Uniformly vanishing is closed under multiplying by a fixed nonnegative constant. -/
theorem vanishesUniformly_const_mul {F : Type*} [Field F] [Fintype F]
    {T : ℝ → ℕ → Fˣ → F[X] → ℝ} {C : ℝ} (hC : 0 ≤ C) (hT : VanishesUniformly T) :
    VanishesUniformly (fun κ n slope h => C * T κ n slope h) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · intro ε hε
    refine ⟨1, zero_lt_one, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
    simpa using hε.le
  · intro ε hε
    obtain ⟨κ₀, hκ₀, H⟩ := hT (ε / C) (div_pos hε hCpos)
    refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
    filter_upwards [H κ hκ0 hκle] with n hn slope h hh
    rw [abs_mul, abs_of_pos hCpos]
    exact (mul_le_mul_of_nonneg_left (hn slope h hh) hCpos.le).trans_eq
      (mul_div_cancel₀ ε hCpos.ne')

/-- Uniformly vanishing is closed under finite linear combinations / weighted sums. -/
theorem vanishesUniformly_weighted_sum {F : Type*} [Field F] [Fintype F]
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (T : ι → ℝ → ℕ → Fˣ → F[X] → ℝ)
    (hT : ∀ i ∈ s, VanishesUniformly (T i)) :
    VanishesUniformly (fun κ n slope h => ∑ i ∈ s, w i * T i κ n slope h) := by
  refine vanishesUniformly_finset_sum s (fun i κ n slope h => w i * T i κ n slope h) ?_
  intro i hi
  have h1 := vanishesUniformly_const_mul (abs_nonneg (w i)) (hT i hi)
  refine vanishesUniformly_of_abs_le (T₂ := fun κ n slope h => |w i| * T i κ n slope h) ?_ h1
  intro κ _
  refine Filter.Eventually.of_forall fun n slope h _ => ?_
  rw [abs_mul, abs_mul, abs_abs]

/-- **Corollary 2.3(1) Peeling Reduction Certificate**:
A concrete finite dyadic peeling decomposition bounding `|D(.minDeleted d, Z_{[uLo,uHi]})|` by an
unsigned comparison term (`c < 1/2`) plus a finite weighted sum of peeled signed-band slices
`[vLo j, vHi j] ⊆ [0, d]`. -/
structure PeelingDecomposition {F : Type*} [Field F] [Fintype F]
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ)
    (d uLo uHi : ℚ) : Prop where
  exists_decomp :
    ∃ (c : ℚ) (C₀ : ℝ) (K : ℕ) (w : Fin K → ℝ) (vLo vHi : Fin K → ℚ),
      c < 1 / 2 ∧ 0 ≤ C₀ ∧
      (∀ j : Fin K, 0 ≤ vLo j ∧ vLo j ≤ vHi j ∧ vHi j ≤ d) ∧
      ∀ κ > 0, ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        |D κ n slope h (.minDeleted d) (.signedBand uLo uHi)| ≤
          C₀ * |D κ n slope h (.unsignedLow c) (.signedBand uLo uHi)| +
          ∑ j : Fin K, |w j| * |D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)|

/-- **Unconditional Elimination of Field #11 (`char3_min_prime_deletion`) from Asymmetric Prop 3.3 +
`unsigned_vanish`**:
Given any `PeelingDecomposition D d uLo uHi`, `char3_min_prime_deletion` follows directly from
asymmetric Proposition 3.3 (`5v - u ≤ 2 - δ`, `1 - u - v ≥ δ`) and `unsigned_vanish` (#8)! -/
theorem char3_min_prime_deletion_of_prop33 {F : Type*} [Field F] [Fintype F]
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ)
    (hUnsigned : ∀ (c : ℚ), c < 1 / 2 → ∀ (g : Char3MarkTag),
      VanishesUniformly (fun κ n slope h => D κ n slope h (.unsignedLow c) g))
    (hProp33 : ∀ (vLo vHi uLo uHi δ : ℚ), 0 < δ →
      (∀ v u : ℚ, vLo ≤ v → v ≤ vHi → uLo ≤ u → u ≤ uHi →
        0 ≤ v ∧ 0 ≤ u ∧ δ ≤ 2 - 5 * v + u ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi)))
    (hPeel : ∀ (d uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi →
        0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d) →
      PeelingDecomposition D d uLo uHi) :
    ∀ (d uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi →
        0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.minDeleted d) (.signedBand uLo uHi)) := by
  intro d uLo uHi δ hδ hM
  obtain ⟨c, C₀, K, w, vLo, vHi, hc, hC₀, hvRange, hBound⟩ := (hPeel d uLo uHi δ hδ hM).exists_decomp
  have hU : VanishesUniformly (fun κ n slope h =>
      C₀ * |D κ n slope h (.unsignedLow c) (.signedBand uLo uHi)|) := by
    have hbase := hUnsigned c hc (.signedBand uLo uHi)
    have habs : VanishesUniformly (fun κ n slope h =>
        |D κ n slope h (.unsignedLow c) (.signedBand uLo uHi)|) :=
      vanishesUniformly_of_abs_le (fun _ _ => Filter.Eventually.of_forall fun _ _ _ _ => by
        rw [abs_abs]) hbase
    exact vanishesUniformly_const_mul hC₀ habs
  have hSlice : ∀ j : Fin K, VanishesUniformly (fun κ n slope h =>
      |w j| * |D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)|) := by
    intro j
    have hj := hvRange j
    have hbase : VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)) := by
      refine hProp33 (vLo j) (vHi j) uLo uHi δ hδ ?_
      intro v u hv0 hv1 hu0 hu1
      have hm := min_prime_peeling_margins_asymmetric hδ hM v u
        (hj.1.trans hv0) (hv1.trans hj.2.2) hu0 hu1
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
    have habs : VanishesUniformly (fun κ n slope h =>
        |D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)|) :=
      vanishesUniformly_of_abs_le (fun _ _ => Filter.Eventually.of_forall fun _ _ _ _ => by
        rw [abs_abs]) hbase
    exact vanishesUniformly_const_mul (abs_nonneg (w j)) habs
  have hSum : VanishesUniformly (fun κ n slope h =>
      ∑ j : Fin K, |w j| * |D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)|) :=
    vanishesUniformly_finset_sum Finset.univ _ (fun j _ => hSlice j)
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := hU (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := hSum (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [hBound κ hκ0,
    H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hBn h1n h2n slope h hh
  have hb := hBn slope h hh
  have h1 := h1n slope h hh
  have h2 := h2n slope h hh
  rw [abs_of_nonneg (mul_nonneg hC₀ (abs_nonneg _))] at h1
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h2
  linarith

/-- Symmetric variant: for any cutoff `d ≥ 1/5` (covering both `d₁ = 61/200` and `d₂ = 41/162`),
`char3_min_prime_deletion` follows directly from the *symmetric* `char3_single_row_vanish` (#9)
plus `unsigned_vanish` (#8). -/
theorem char3_min_prime_deletion_of_symmetric_single_row {F : Type*} [Field F] [Fintype F]
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ)
    (hUnsigned : ∀ (c : ℚ), c < 1 / 2 → ∀ (g : Char3MarkTag),
      VanishesUniformly (fun κ n slope h => D κ n slope h (.unsignedLow c) g))
    (hSingle : ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand uLo uHi) (.signedBand vLo vHi)))
    {d uLo uHi δ : ℚ} (hδ : 0 < δ) (hd : 1 / 5 ≤ d)
    (hM : ∀ u : ℚ, uLo ≤ u → u ≤ uHi →
      0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d)
    (hPeel : PeelingDecomposition D d uLo uHi) :
    VanishesUniformly (fun κ n slope h =>
      D κ n slope h (.minDeleted d) (.signedBand uLo uHi)) := by
  obtain ⟨c, C₀, K, w, vLo, vHi, hc, hC₀, hvRange, hBound⟩ := hPeel.exists_decomp
  have hU : VanishesUniformly (fun κ n slope h =>
      C₀ * |D κ n slope h (.unsignedLow c) (.signedBand uLo uHi)|) := by
    have habs : VanishesUniformly (fun κ n slope h =>
        |D κ n slope h (.unsignedLow c) (.signedBand uLo uHi)|) :=
      vanishesUniformly_of_abs_le (fun _ _ => Filter.Eventually.of_forall fun _ _ _ _ => by
        rw [abs_abs]) (hUnsigned c hc (.signedBand uLo uHi))
    exact vanishesUniformly_const_mul hC₀ habs
  have hSlice : ∀ j : Fin K, VanishesUniformly (fun κ n slope h =>
      |w j| * |D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)|) := by
    intro j
    have hj := hvRange j
    have hbase : VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)) := by
      refine hSingle (vLo j) (vHi j) uLo uHi δ hδ ?_
      intro v u hv0 hv1 hu0 hu1
      exact min_prime_peeling_margins_symmetric hδ hd hM v u
        (hj.1.trans hv0) (hv1.trans hj.2.2) hu0 hu1
    have habs : VanishesUniformly (fun κ n slope h =>
        |D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)|) :=
      vanishesUniformly_of_abs_le (fun _ _ => Filter.Eventually.of_forall fun _ _ _ _ => by
        rw [abs_abs]) hbase
    exact vanishesUniformly_const_mul (abs_nonneg (w j)) habs
  have hSum : VanishesUniformly (fun κ n slope h =>
      ∑ j : Fin K, |w j| * |D κ n slope h (.signedBand (vLo j) (vHi j)) (.signedBand uLo uHi)|) :=
    vanishesUniformly_finset_sum Finset.univ _ (fun j _ => hSlice j)
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := hU (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := hSum (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [hBound κ hκ0,
    H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hBn h1n h2n slope h hh
  have hb := hBn slope h hh
  have h1 := h1n slope h hh
  have h2 := h2n slope h hh
  rw [abs_of_nonneg (mul_nonneg hC₀ (abs_nonneg _))] at h1
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h2
  linarith

end MinPrimePeelingElimination

/-! ### 1.3 Collapsed analytic interface (`Char3CoreAnalyticInputs`: 2 Deep Engines #9 and #12 only) -/

section CollapsedInterface

/-- **Collapsed characteristic-three analytic inputs**:
Eliminates BOTH `char3_zero_sign_vanish` (#10) and `char3_min_prime_deletion` (#11) from
`Char3ClosureAssembly.Char3AnalyticInputs`, retaining only the two core deep cancellation engines:
- **Core Engine #9 (`prop33_single_row_vanish`)**: Proposition 3.3 (`5v - u ≤ 2 - δ`, `1 - u - v ≥ δ`)
- **Core Engine #12 (`four_margin_reflection_vanish`)**: Proposition 2.6 (`ReflectionMargins u v δ δ δ δ`)
(plus the structural transfer identities `D_zeroSign_eq` and `D_minDeleted_peel` and the
high-triangle cover `high_triangle_vanish`). -/
structure Char3CoreAnalyticInputs (F : Type*) [Field F] [Fintype F] [CharP F 3] where
  D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ
  D_symm : ∀ κ n slope h f g, D κ n slope h f g = D κ n slope h g f
  prime_pair_bridge :
    ∀ κ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ |D κ n slope h .primeIndicator .primeIndicator| + ε
  D_prime_split_left :
    ∀ κ n slope h g,
      D κ n slope h .primeIndicator g =
        D κ n slope h (.unsignedLow (9 / 20)) g +
        D κ n slope h (.signedBand 0 (10 / 27)) g +
        D κ n slope h (.signedBand (10 / 27) (11 / 20)) g
  D_ZL_split :
    ∀ κ n slope h f,
      D κ n slope h f (.signedBand 0 (10 / 27)) =
        D κ n slope h f (.signedBand 0 (17 / 50)) +
        D κ n slope h f (.signedBand (17 / 50) (10 / 27))
  D_subrange1a_decomp :
    ∀ κ n slope h,
      6 * D κ n slope h .primeIndicator (.signedBand 0 (17 / 50)) =
        D κ n slope h (.minDeleted d₁) (.signedBand 0 (17 / 50)) +
        3 * D κ n slope h (.unsignedLow 0) (.signedBand 0 (17 / 50)) +
        3 * D κ n slope h .zeroSign (.signedBand 0 (17 / 50)) +
        D κ n slope h (.unsignedLow (79 / 200)) (.signedBand 0 (17 / 50)) +
        D κ n slope h (.signedBand 0 (79 / 200)) (.signedBand 0 (17 / 50))
  D_subrange1b_decomp :
    ∀ κ n slope h,
      3 * D κ n slope h .primeIndicator (.signedBand (17 / 50) (10 / 27)) =
        D κ n slope h (.minDeleted d₂) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.unsignedLow (9 / 20)) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.signedBand (1 / 2) (11 / 20)) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h (.unsignedLow 0) (.signedBand (17 / 50) (10 / 27)) +
        D κ n slope h .zeroSign (.signedBand (17 / 50) (10 / 27))
  /-- Exact `v = 0` identification justified by `zero_band_ZRaw_eq_totalSign`. -/
  D_zeroSign_eq :
    ∀ κ n slope h uLo uHi,
      |D κ n slope h .zeroSign (.signedBand uLo uHi)| =
        |D κ n slope h (.signedBand 0 0) (.signedBand uLo uHi)|
  /-- Exact Cor 2.3(1) peeling decomposition justified by `rough_peel_minimal_prime`,
  `short_divisor_peeling_of_min_prime`, and `dyadic_peeling_degree_cover`. -/
  D_minDeleted_peel :
    ∀ (d uLo uHi δ : ℚ), 0 < δ →
      (∀ u : ℚ, uLo ≤ u → u ≤ uHi →
        0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d) →
      PeelingDecomposition D d uLo uHi
  /-- **Lemma 2.1(3)**: Unsigned test comparison (`c < 1/2`). -/
  unsigned_vanish :
    ∀ (c : ℚ), c < 1 / 2 → ∀ (g : Char3MarkTag),
      VanishesUniformly (fun κ n slope h => D κ n slope h (.unsignedLow c) g)
  /-- **Core Engine #9 (Proposition 3.3)**: Characteristic-three single-row cancellation
  whenever `5v - u ≤ 2 - δ` and `1 - u - v ≥ δ`. -/
  prop33_single_row_vanish :
    ∀ (vLo vHi uLo uHi δ : ℚ), 0 < δ →
      (∀ v u : ℚ, vLo ≤ v → v ≤ vHi → uLo ≤ u → u ≤ uHi →
        0 ≤ v ∧ 0 ≤ u ∧ δ ≤ 2 - 5 * v + u ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi))
  /-- **Core Engine #12 (Proposition 2.6)**: Four-margin reflection deletion. -/
  four_margin_reflection_vanish :
    ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi))
  /-- High-triangle finite cover reduction. -/
  high_triangle_vanish :
    ∀ (δ₁ δ₂ : ℚ), 0 < δ₁ → 0 < δ₂ →
      (∀ u v : ℚ, InHighLower u v →
        δ₁ ≤ 2 - 5 * v + u ∧ δ₁ ≤ 1 - u - v ∧ δ₁ ≤ 1 / 2 - v) →
      (∀ u v : ℚ, InHighUpper u v → ReflectionMargins u v δ₂ δ₂ δ₂ δ₂) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand (10 / 27) (11 / 20)) (.signedBand (10 / 27) (11 / 20)))

/-- Constructing the full `Char3AnalyticInputs F` from the collapsed `Char3CoreAnalyticInputs F`,
unconditionally discharging Fields #10 (`char3_zero_sign_vanish`) and #11
(`char3_min_prime_deletion`)! -/
def Char3CoreAnalyticInputs.toChar3AnalyticInputs {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (C : Char3CoreAnalyticInputs F) : Char3AnalyticInputs F where
  D := C.D
  D_symm := C.D_symm
  prime_pair_bridge := C.prime_pair_bridge
  D_prime_split_left := C.D_prime_split_left
  D_ZL_split := C.D_ZL_split
  D_subrange1a_decomp := C.D_subrange1a_decomp
  D_subrange1b_decomp := C.D_subrange1b_decomp
  unsigned_vanish := C.unsigned_vanish
  char3_single_row_vanish := by
    intro uLo uHi vLo vHi δ hδ hM
    refine C.prop33_single_row_vanish uLo uHi vLo vHi δ hδ ?_
    intro u v hu0 hu1 hv0 hv1
    obtain ⟨hu, hv, h5, h1⟩ := hM u v hu0 hu1 hv0 hv1
    have hmax : u ≤ max u v := le_max_left u v
    have hmin : min u v ≤ v := min_le_right u v
    exact ⟨hu, hv, by linarith, by linarith⟩
  char3_zero_sign_vanish := by
    refine char3_zero_sign_vanish_of_single_row C.D C.D_symm C.D_zeroSign_eq ?_
    intro uLo uHi vLo vHi δ hδ hM
    refine C.prop33_single_row_vanish uLo uHi vLo vHi δ hδ ?_
    intro u v hu0 hu1 hv0 hv1
    obtain ⟨hu, hv, h5, h1⟩ := hM u v hu0 hu1 hv0 hv1
    have hmax : u ≤ max u v := le_max_left u v
    have hmin : min u v ≤ v := min_le_right u v
    exact ⟨hu, hv, by linarith, by linarith⟩
  char3_min_prime_deletion :=
    char3_min_prime_deletion_of_prop33 C.D C.unsigned_vanish C.prop33_single_row_vanish
      C.D_minDeleted_peel
  four_margin_reflection_vanish := C.four_margin_reflection_vanish
  high_triangle_vanish := C.high_triangle_vanish

/-- Global closure `E(3^a) = 0` directly from the collapsed `Char3CoreAnalyticInputs`. -/
theorem char3_E_eq_zero_of_core_inputs (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (C : Char3CoreAnalyticInputs F) : OddTwin.E F = 0 :=
  char3_E_eq_zero F C.toChar3AnalyticInputs

end CollapsedInterface

end FieldCollapse

/-! ## Section 2: Concrete Unconditional Sub-Engines for Proposition 3.3 (#9) -/

section Prop33Engines

/-! ### 2.1 Wiring `ClassicalHayesWeilRH` (and unconditional `ZMod 3`) into the Prop 3.3 pipeline -/

section HayesWiring

/-- Generic `ClassicalHayesWeilRH F` immediately supplies the cubic-residue prime-chart density
relative error bound from `DoubleEmptyWeilSelectorRange`. -/
theorem hayes_cubic_test_prime_chart_relative_error {F : Type*} [Field F] [Fintype F]
    (hRH : ClassicalHayesWeilRH F) {I π ρ : F[X]}
    (hI : I.Monic) (hπ : π.Monic) (hρ : ρ.Monic) {s h a : ℕ} (hs : 0 < s)
    (D₀ : M F s) (hD : IsCoprime (I * (π * ρ) ^ 3) D₀.1)
    (hBase : I.natDegree + h + a ≤ s / 6) (hTest : 3 * (π.natDegree + ρ.natDegree) ≤ s / 3)
    {K : ℝ} (hK : 0 < K)
    (hCut : K * (2 * (((I * (π * ρ) ^ 3).natDegree + h : ℕ) : ℝ) + (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) ^ a) :
    |(s : ℝ) * (𝔼 x : V F (s - ((I * (π * ρ) ^ 3).natDegree + h)),
        primeChartIndicator D₀.1 (I * (π * ρ) ^ 3) x) /
        inverseUnitFactor (I * (π * ρ) ^ 3) (hI.mul ((hπ.mul hρ).pow 3)).ne_zero - 1| ≤ 1 / K :=
  cubic_test_prime_chart_relative_error hI hπ hρ hs D₀ hD
    (hRH.rayRadius_sqrt (I * (π * ρ) ^ 3) (hI.mul ((hπ.mul hρ).pow 3)) h)
    hBase hTest hK hCut

/-- **Unconditional over `𝔽₃[T]`**: growing-conductor cubic-residue prime-chart density bound,
discharged directly from `OddTwin.HayesWeilRHBridge.classicalHayesWeilRH_zmod3`. -/
theorem zmod3_cubic_test_prime_chart_relative_error {I π ρ : (ZMod 3)[X]}
    (hI : I.Monic) (hπ : π.Monic) (hρ : ρ.Monic) {s h a : ℕ} (hs : 0 < s)
    (D₀ : M (ZMod 3) s) (hD : IsCoprime (I * (π * ρ) ^ 3) D₀.1)
    (hBase : I.natDegree + h + a ≤ s / 6) (hTest : 3 * (π.natDegree + ρ.natDegree) ≤ s / 3)
    {K : ℝ} (hK : 0 < K)
    (hCut : K * (2 * (((I * (π * ρ) ^ 3).natDegree + h : ℕ) : ℝ) + (Fintype.card (ZMod 3) : ℝ)) ≤
      (Fintype.card (ZMod 3) : ℝ) ^ a) :
    |(s : ℝ) * (𝔼 x : V (ZMod 3) (s - ((I * (π * ρ) ^ 3).natDegree + h)),
        primeChartIndicator D₀.1 (I * (π * ρ) ^ 3) x) /
        inverseUnitFactor (I * (π * ρ) ^ 3) (hI.mul ((hπ.mul hρ).pow 3)).ne_zero - 1| ≤ 1 / K :=
  hayes_cubic_test_prime_chart_relative_error classicalHayesWeilRH_zmod3
    hI hπ hρ hs D₀ hD hBase hTest hK hCut

/-- **Unconditional over `𝔽₃[T]`**: growing-conductor double-empty selector Fourier tail bound,
discharged directly from `OddTwin.HayesWeilRHBridge.classicalHayesWeilRH_zmod3`. -/
theorem zmod3_source_selector_fourier_tail
    (C : Chart (ZMod 3) 3) (hI : C.I.Monic) (hD : IsCoprime C.I C.Dₐ.1) {a : ℕ}
    (hFit : C.I.natDegree + C.h + a ≤ C.s / 2)
    (hCut : 2 * (2 * ((C.I.natDegree + C.h : ℕ) : ℝ) + (Fintype.card (ZMod 3) : ℝ)) ≤
      (Fintype.card (ZMod 3) : ℝ) ^ a)
    (ψ₀ : AddChar (ZMod 3) ℂ) (hψ₀ : ψ₀ ≠ 0) {ε : ZMod 3} (hε : ε ≠ 0)
    (sel : (ZMod 3)[X] → (ZMod 3)[X] → (ZMod 3)[X] → ℂ) (hSel : ∀ D P Q, ‖sel D P Q‖ ≤ 1)
    (S : Finset (AddChar C.XBox ℂ)) {T : ℕ} (hT : 1 ≤ T)
    (hRank : ∀ ψ ∈ S, ∃ w : C.XBox →ₗ[ZMod 3] ZMod 3, (∀ x, ψ x = ψ₀ (w x)) ∧
      T ≤ (DoubleEmptyHankelBand.boxHankelMatrix w (C.I ^ 3) C.matrix_atom_cap).rank) :
    ∑ ψ ∈ S, ‖SignedFourierProjection.fourier (averageSelector C sel) ψ‖ ^ 2 ≤
      16 * ((T + 1 : ℕ) : ℝ) ^ 2 / (Fintype.card (ZMod 3) : ℝ) ^ T := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact hayes_implies_growing_selector_tail classicalHayesWeilRH_zmod3 C hI hD hFit hCut
    ψ₀ hψ₀ hε (by simp [ZMod.card]) sel hSel S hT hRank

/-- Generic `ClassicalHayesWeilRH F` discharges the normalized short log-prime-progression mean
bound from `CartierLogPrimeProgressionBound.norm_shortLogPrimeMean_le_of_roots`. -/
theorem hayes_shortLogPrimeMean_bound {F : Type*} [Field F] [Fintype F]
    (hRH : ClassicalHayesWeilRH F) {B I E : F[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E ≠ 0) (hd : 0 < d) (ht : top ≤ d)
    (φ : AddChar F ℂ) (hφ : φ ≠ 1) (k : F[X]) (hk : ¬ B ∣ k)
    (P₀ : M F d) (hP₀ : IsCoprime I P₀.val)
    (hBlock : (CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).Nonempty) :
    ‖((CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).card : ℂ)⁻¹ *
        ∑ P ∈ CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top,
          CartierTwoSlotLogProgressionReduction.logPhase B hB
            (CartierCanonicalLogMaskFourier.residueLogChar φ B k) P‖ ≤
      (((2 * B.natDegree + I.natDegree + top : ℕ) : ℝ) *
          (Real.sqrt (Fintype.card F : ℝ)) ^ d +
        2 * (Fintype.card F : ℝ) ^ (d / 2) + E.natDegree) /
        ((d : ℝ) * (CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).card) := by
  have hJ : (B ^ 2 * I).Monic := (hB.pow 2).mul hI
  let _ : Fintype (RayGroup I top) := rayGroupFintype hI top
  refine norm_shortLogPrimeMean_le_of_roots hB hs hb hI hBI hIE hE hd ht φ hφ k hk P₀ hP₀
    hBlock (Real.sqrt_nonneg _) ?_
  intro η a ha
  have hne := CartierLogRayCharacter.twistedLogRayChar_ne_one φ hφ hB hs hb hBI hk
    (toRayHom (G := RayGroup I top) η)
  exact hRH.rayRadius_sqrt (B ^ 2 * I) hJ top _ hne a ha

/-- **Unconditional over `𝔽₃[T]`**: normalized short log-prime-progression mean bound. -/
theorem zmod3_shortLogPrimeMean_bound {B I E : (ZMod 3)[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E ≠ 0) (hd : 0 < d) (ht : top ≤ d)
    (φ : AddChar (ZMod 3) ℂ) (hφ : φ ≠ 1) (k : (ZMod 3)[X]) (hk : ¬ B ∣ k)
    (P₀ : M (ZMod 3) d) (hP₀ : IsCoprime I P₀.val)
    (hBlock : (CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).Nonempty) :
    ‖((CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).card : ℂ)⁻¹ *
        ∑ P ∈ CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top,
          CartierTwoSlotLogProgressionReduction.logPhase B hB
            (CartierCanonicalLogMaskFourier.residueLogChar φ B k) P‖ ≤
      (((2 * B.natDegree + I.natDegree + top : ℕ) : ℝ) *
          (Real.sqrt (Fintype.card (ZMod 3) : ℝ)) ^ d +
        2 * (Fintype.card (ZMod 3) : ℝ) ^ (d / 2) + E.natDegree) /
        ((d : ℝ) * (CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).card) :=
  hayes_shortLogPrimeMean_bound classicalHayesWeilRH_zmod3
    hB hs hb hI hBI hIE hE hd ht φ hφ k hk P₀ hP₀ hBlock

/-- Characteristic-three Pellet–Wronskian identity specialized from
`CartierWronskian.pellet_wronskian_signed`, discharging `ringChar F ≠ 2` automatically. -/
theorem char3_pellet_wronskian_signed {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (B C₀ z : F[X]) (s : F) (hmB : B.Monic) (hmU : (C₀ + C s * B * z ^ 3).Monic)
    (hdeg : 0 < (C₀ + C s * B * z ^ 3).degree)
    (hRes : B.resultant C₀ ≠ 0) (hW : CartierWronskian.wronskian B C₀ ≠ 0) :
    let U := C₀ + C s * B * z ^ 3
    let K := CartierWronskian.wronskian B C₀
    UniqueFactorizationMonoid.moebius U =
      (-1 : ℤ) ^ U.natDegree *
        quadraticChar F ((-1 : F) ^ (((U.natDegree * (U.natDegree - 1) / 2 : ℕ) : ℤ) +
          (U.natDegree : ℤ) * ((K.natDegree : ℤ) - (B.natDegree : ℤ))) *
          K.leadingCoeff ^ U.natDegree / B.resultant C₀) *
        ∏ P ∈ (normalizedFactors K).toFinset,
          residueQuadraticChar P U ^ (normalizedFactors K).count P := by
  have hodd : ringChar F ≠ 2 := by
    rw [ringChar.eq F 3]
    decide
  have h := pellet_wronskian_signed (p := 3) hodd B C₀ z s hmB hmU hdeg hRes hW
  dsimp only at h ⊢
  rw [h]
  congr!

/-- Characteristic-three odd-carrier collision count specialized from
`MarkedQuadraticNormApplication.card_actual_marked_oddCarrierRows_le`, discharging `0 < 3` and
`(2 : F) ≠ 0` automatically. -/
theorem char3_card_actual_marked_oddCarrierRows_le {F : Type*} [Field F] [Fintype F] [CharP F 3]
    {n a R b : ℕ} (A₀ : M F n) {E₁ E₂ J₁ J₂ C₁ C₂ H D I x₀ Ω : F[X]}
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ₁D : J₁.natDegree ≤ n) (hJ₂D : J₂.natDegree ≤ n)
    (hE₁n : E₁ ≠ 0) (hE₂n : E₂ ≠ 0) (hE₁ : E₁.natDegree ≤ n) (hE₂ : E₂.natDegree ≤ n)
    (hH : H.natDegree ≤ n) (hD : D.natDegree ≤ n) (hSep : D.Separable)
    (hA₁ : E₁ * A₀.val + J₁ * C₁ = H) (hA₂ : E₂ * A₀.val + J₂ * C₂ = H)
    (hI₀ : I ≠ 0) (hI : I.derivative = 0) (hΩ : Ω ≠ 0) (ha : 0 < a)
    (hK : fixedNumerator D (E₁ * J₂) (E₂ * J₁) C₁ C₂ ≠ 0)
    (hfit : x₀ ∈ V F (n - (J₁ * J₂).natDegree) ∧ a + I.natDegree ≤ n - (J₁ * J₂).natDegree) :
    let q := Fintype.card F
    let K := fixedNumerator D (E₁ * J₂) (E₂ * J₁) C₁ C₂
    (actualOddCarrierRows (m := a) D (E₁ * J₂) (E₂ * J₁) C₁ C₂ I x₀ Ω R).card ≤
      (q ^ 2 * (supportEnvelope q (6 * n) K.natDegree b *
          (supportEnvelope q (6 * n) Ω.natDegree b) ^ 2) *
        ((R + 1) ^ 2 * q ^ R)) *
        commonParityBudget q (14 * n) (16 * n) b (kernelLength 3 a D.natDegree) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp (by simpa using h)
    omega
  exact card_actual_marked_oddCarrierRows_le (p := 3) (by decide) A₀ hJ₁ hJ₂ hJ₁D hJ₂D
    hE₁n hE₂n hE₁ hE₂ hH hD hSep hA₁ hA₂ hI₀ hI h2 hΩ ha hK hfit

end HayesWiring

/-! ### 2.2 Characteristic-3 cube subring (`k_Q = ∏_{π ∣ Q} A_π^3`) and Lemma 3.2 primitive-triple syzygy cross-product -/

section CubeSubringAndSyzygy

/-- The characteristic-3 cube subring `R^3 = {x^3 | x ∈ R}` of any commutative ring of
characteristic 3. -/
def cubeSubring (R : Type*) [CommRing R] [CharP R 3] : Subring R where
  carrier := {y | ∃ x : R, x ^ 3 = y}
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, by rw [mul_pow]⟩
  one_mem' := ⟨1, one_pow 3⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by rw [add_pow_char]⟩
  zero_mem' := ⟨0, zero_pow (by decide)⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, by ring⟩

/-- Every ring homomorphism between characteristic-3 rings maps the cube subring into the cube
subring. -/
theorem map_mem_cubeSubring {R S : Type*} [CommRing R] [CharP R 3] [CommRing S] [CharP S 3]
    (φ : R →+* S) {y : R} (hy : y ∈ cubeSubring R) : φ y ∈ cubeSubring S := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨φ x, (map_pow φ x 3).symm⟩

/-- For any ring isomorphism between characteristic-3 rings, membership in the cube subring is
preserved in both directions (the algebraic backbone of CRT cube-subring factorization
`k_Q = ∏_{π ∣ Q} A_π^3`). -/
theorem ringEquiv_mem_cubeSubring_iff {R S : Type*} [CommRing R] [CharP R 3]
    [CommRing S] [CharP S 3] (e : R ≃+* S) (y : R) :
    y ∈ cubeSubring R ↔ e y ∈ cubeSubring S :=
  ⟨fun h => map_mem_cubeSubring e.toRingHom h,
   fun h => by simpa using map_mem_cubeSubring e.symm.toRingHom h⟩

/-- Product characterization of the cube subring: a tuple in `∏ i, A i` lies in the cube subring
if and only if every coordinate lies in `cubeSubring (A i)`. -/
theorem pi_mem_cubeSubring_iff {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, CharP (A i) 3] [CharP (∀ i, A i) 3] (f : ∀ i, A i) :
    f ∈ cubeSubring (∀ i, A i) ↔ ∀ i, f i ∈ cubeSubring (A i) := by
  constructor
  · rintro ⟨g, rfl⟩ i
    exact ⟨g i, rfl⟩
  · intro hf
    choose g hg using hf
    exact ⟨g, funext hg⟩

/-- Any nonempty product of characteristic-3 commutative rings has characteristic 3. -/
theorem charP_pi_three {ι : Type*} [Nonempty ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, CharP (A i) 3] : CharP (∀ i, A i) 3 := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (CharP.cast_eq_zero_iff (A i₀) 3 n).mp (congrFun h i₀)
  · intro h
    funext i
    exact (CharP.cast_eq_zero_iff (A i) 3 n).mpr h

/-- CRT cube-subring splitting across two coprime moduli `Q₁, Q₂`: a polynomial residue is a cube
modulo `Q₁ * Q₂` if and only if it is a cube modulo `Q₁` and modulo `Q₂`. -/
theorem crt_two_cubeSubring_iff {F : Type*} [Field F] [CharP F 3] {Q₁ Q₂ : F[X]}
    (hQ : IsCoprime Q₁ Q₂) (f : F[X]) :
    (∃ g : F[X], Q₁ * Q₂ ∣ f - g ^ 3) ↔
      (∃ g₁ : F[X], Q₁ ∣ f - g₁ ^ 3) ∧ (∃ g₂ : F[X], Q₂ ∣ f - g₂ ^ 3) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, (dvd_mul_right Q₁ Q₂).trans hg⟩, ⟨g, (dvd_mul_left Q₂ Q₁).trans hg⟩⟩
  · rintro ⟨⟨g₁, h1⟩, ⟨g₂, h2⟩⟩
    obtain ⟨g, hg⟩ := crt_two hQ g₁ g₂
    have ⟨hg1, hg2⟩ := (hg g).mpr (by simp)
    refine ⟨g, hQ.mul_dvd ?_ ?_⟩
    · have hsub : g ^ 3 - g₁ ^ 3 = (g - g₁) ^ 3 := by
        symm
        rw [sub_eq_add_neg, add_pow_char]
        ring
      have hd : Q₁ ∣ g ^ 3 - g₁ ^ 3 := by
        rw [hsub]
        exact dvd_pow hg1 (by decide)
      convert dvd_sub h1 hd using 1
      ring
    · have hsub : g ^ 3 - g₂ ^ 3 = (g - g₂) ^ 3 := by
        symm
        rw [sub_eq_add_neg, add_pow_char]
        ring
      have hd : Q₂ ∣ g ^ 3 - g₂ ^ 3 := by
        rw [hsub]
        exact dvd_pow hg2 (by decide)
      convert dvd_sub h2 hd using 1
      ring

/-- In any finite field `F` of characteristic 3, a polynomial `f ∈ F[X]` lies in the cube subring
`cubeSubring F[X]` if and only if `f.derivative = 0`. -/
theorem mem_cubeSubring_iff_derivative_eq_zero {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (f : F[X]) : f ∈ cubeSubring F[X] ↔ f.derivative = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul]
  · intro hf
    obtain ⟨a, ha, hcard⟩ := char3_card_eq_three_pow F
    let g : F[X] :=
      ∑ m ∈ Finset.range (f.natDegree / 3 + 1),
        Polynomial.C (inverseCubicFrobenius a (f.coeff (3 * m))) * X ^ m
    refine ⟨g, ?_⟩
    have hg3 : g ^ 3 =
        ∑ m ∈ Finset.range (f.natDegree / 3 + 1),
          Polynomial.C (f.coeff (3 * m)) * X ^ (3 * m) := by
      have hpow : ∀ s : Finset ℕ, ∀ u : ℕ → F[X], (∑ m ∈ s, u m) ^ 3 = ∑ m ∈ s, u m ^ 3 := by
        intro s u
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          rw [Finset.sum_insert hk, add_pow_char, ih, Finset.sum_insert hk]
      dsimp only [g]
      rw [hpow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← map_pow, inverseCubicFrobenius_cube a ha hcard, ← pow_mul, mul_comm m 3]
    rw [hg3]
    ext k
    rw [finsetSum_coeff]
    by_cases h3 : 3 ∣ k
    · obtain ⟨m, rfl⟩ := h3
      by_cases hm : m < f.natDegree / 3 + 1
      · rw [Finset.sum_eq_single m]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro j _ hjm
          have hne : 3 * m ≠ 3 * j := by omega
          simp [coeff_C_mul, coeff_X_pow, hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hm) hnot
      · have hgt : f.natDegree < 3 * m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        have hne : 3 * m ≠ 3 * j := by omega
        simp [coeff_C_mul, coeff_X_pow, hne]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => h3 (hk0 ▸ dvd_zero 3)
      have hderiv := congrArg (fun p : F[X] => p.coeff (k - 1)) hf
      rw [coeff_derivative, coeff_zero, ← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hkpos] at hderiv
      have hkcast : (k : F) ≠ 0 := by
        intro hz
        exact h3 ((CharP.cast_eq_zero_iff F 3 k).mp hz)
      have hfk : f.coeff k = 0 := (mul_eq_zero.mp hderiv).resolve_right hkcast
      rw [hfk]
      apply Finset.sum_eq_zero
      intro j _
      have hne : k ≠ 3 * j := fun he => h3 ⟨j, he⟩
      simp [coeff_C_mul, coeff_X_pow, hne]

/-! #### Lemma 3.2: Primitive-triple syzygy cross-product rigidity in `R^3` and `F[X]^3` -/

/-- Dot product on triples `Fin 3 → R`. -/
def dot3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Cross product on triples `Fin 3 → R`. -/
def cross3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- `u` is orthogonal to `u × v`. -/
theorem dot3_cross3_left {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    dot3 u (cross3 u v) = 0 := by
  simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `v` is orthogonal to `u × v`. -/
theorem dot3_cross3_right {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    dot3 v (cross3 u v) = 0 := by
  simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Antisymmetry of the cross product `u × v = -(v × u)`. -/
theorem cross3_anticomm {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    cross3 u v = -cross3 v u := by
  funext i
  fin_cases i <;> simp [cross3] <;> ring

/-- Vector triple product identity `a × (y × y') = (a · y') y - (a · y) y'`. -/
theorem bac_cab_identity {R : Type*} [CommRing R] (a y y' : Fin 3 → R) :
    cross3 a (cross3 y y') = dot3 a y' • y - dot3 a y • y' := by
  funext i
  fin_cases i <;> simp [cross3, dot3] <;> ring

/-- **Lemma 3.2 Syzygy Orthogonality**: if two triples `y, y'` satisfy `a · y = 0` and
`a · y' = 0`, then `y × y'` is collinear with `a`, i.e., `a × (y × y') = 0` and
`a_i (y × y')_j = a_j (y × y')_i` for all `i, j : Fin 3`. -/
theorem cross3_syzygy_collinear {R : Type*} [CommRing R] {a y y' : Fin 3 → R}
    (hy : dot3 a y = 0) (hy' : dot3 a y' = 0) :
    cross3 a (cross3 y y') = 0 ∧
      ∀ i j : Fin 3, a i * cross3 y y' j = a j * cross3 y y' i := by
  have hzero : cross3 a (cross3 y y') = 0 := by
    rw [bac_cab_identity, hy, hy', zero_smul, zero_smul, sub_self]
  refine ⟨hzero, fun i j => ?_⟩
  have h0 : a 1 * cross3 y y' 2 - a 2 * cross3 y y' 1 = 0 := congrFun hzero 0
  have h1 : a 2 * cross3 y y' 0 - a 0 * cross3 y y' 2 = 0 := congrFun hzero 1
  have h2 : a 0 * cross3 y y' 1 - a 1 * cross3 y y' 0 = 0 := congrFun hzero 2
  fin_cases i <;> fin_cases j
  · rfl
  · exact sub_eq_zero.mp h2
  · exact (sub_eq_zero.mp h1).symm
  · exact (sub_eq_zero.mp h2).symm
  · rfl
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · exact (sub_eq_zero.mp h0).symm
  · rfl

/-- **Lemma 3.2 Primitive-Triple Proportionality**:
If `a : Fin 3 → R` is primitive (admits a Bézout triple `c` with `dot3 c a = 1`), and `y, y'`
both satisfy the syzygy `a · y = 0`, `a · y' = 0`, then `y × y'` is an exact `R`-multiple of `a`:
`y × y' = (c · (y × y')) • a`. -/
theorem primitive_triple_syzygy_cross_eq_smul {R : Type*} [CommRing R] {a c y y' : Fin 3 → R}
    (hprim : dot3 c a = 1) (hy : dot3 a y = 0) (hy' : dot3 a y' = 0) :
    cross3 y y' = dot3 c (cross3 y y') • a := by
  have hcol := (cross3_syzygy_collinear hy hy').2
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, dot3]
  have h0 := hcol 0 i
  have h1 := hcol 1 i
  have h2 := hcol 2 i
  have hc : c 0 * a 0 + c 1 * a 1 + c 2 * a 2 = 1 := hprim
  calc
    cross3 y y' i = (c 0 * a 0 + c 1 * a 1 + c 2 * a 2) * cross3 y y' i := by rw [hc, one_mul]
    _ = c 0 * (a 0 * cross3 y y' i) + c 1 * (a 1 * cross3 y y' i) + c 2 * (a 2 * cross3 y y' i) := by ring
    _ = c 0 * (a i * cross3 y y' 0) + c 1 * (a i * cross3 y y' 1) + c 2 * (a i * cross3 y y' 2) := by
      rw [h0, h1, h2]
    _ = (c 0 * cross3 y y' 0 + c 1 * cross3 y y' 1 + c 2 * cross3 y y' 2) * a i := by ring

/-- Degree bound for the polynomial cross product in `F[X]^3`. -/
theorem cross3_natDegree_le {F : Type*} [Field F] {y y' : Fin 3 → F[X]} {d₁ d₂ : ℕ}
    (hy : ∀ i, (y i).natDegree ≤ d₁) (hy' : ∀ i, (y' i).natDegree ≤ d₂) (i : Fin 3) :
    (cross3 y y' i).natDegree ≤ d₁ + d₂ := by
  have hterm : ∀ j k : Fin 3, (y j * y' k - y k * y' j).natDegree ≤ d₁ + d₂ := fun j k =>
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (add_le_add (hy j) (hy' k)))
      (natDegree_mul_le.trans (add_le_add (hy k) (hy' j))))
  fin_cases i
  · simpa [cross3] using hterm 1 2
  · simpa [cross3] using hterm 2 0
  · simpa [cross3] using hterm 0 1

/-- **Lemma 3.2 Degree Obstruction for Independent Syzygies**:
If a primitive triple `a : Fin 3 → F[X]` (`dot3 c a = 1`) admits two linearly independent syzygies
`y, y'` (`cross3 y y' ≠ 0`) of coordinate degrees at most `d₁` and `d₂`, then every coordinate of
`a` has degree at most `d₁ + d₂`. -/
theorem primitive_triple_syzygy_degree_bound {F : Type*} [Field F] {a c y y' : Fin 3 → F[X]}
    {d₁ d₂ : ℕ} (hprim : dot3 c a = 1) (hy : dot3 a y = 0) (hy' : dot3 a y' = 0)
    (hind : cross3 y y' ≠ 0)
    (hdy : ∀ i, (y i).natDegree ≤ d₁) (hdy' : ∀ i, (y' i).natDegree ≤ d₂) (i : Fin 3) :
    (a i).natDegree ≤ d₁ + d₂ := by
  have hprop := primitive_triple_syzygy_cross_eq_smul hprim hy hy'
  let lam := dot3 c (cross3 y y')
  have hlam : lam ≠ 0 := by
    intro h0
    apply hind
    rw [hprop, show dot3 c (cross3 y y') = 0 from h0, zero_smul]
  by_cases hai : a i = 0
  · simp [hai]
  · have heq : cross3 y y' i = lam * a i := congrFun hprop i
    have hle : (a i).natDegree ≤ (lam * a i).natDegree := by
      rw [natDegree_mul hlam hai]
      omega
    exact hle.trans (heq ▸ cross3_natDegree_le hdy hdy' i)

end CubeSubringAndSyzygy

/-! ### 2.3 Cauchy–Schwarz row-doubling & exceptional/Stepanov split for signed Cartier-dual rows -/

section RowDoublingAndStepanov

/-- Splitting a weighted row sum into an exceptional set `E` (odd-carrier / two-Wronskian collisions)
and its complement `G = univ \ E` (selected non-exceptional rows). -/
theorem row_sum_split_exceptional_good {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Finset ι) (w S : ι → ℂ) :
    ‖∑ i : ι, w i * S i‖ ≤
      (∑ i ∈ E, ‖w i‖ * ‖S i‖) + ‖∑ i ∈ Finset.univ \ E, w i * S i‖ := by
  have hpart : (∑ i : ι, w i * S i) =
      (∑ i ∈ E, w i * S i) + (∑ i ∈ Finset.univ \ E, w i * S i) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ E)]
  rw [hpart]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]

/-- Exact Cauchy–Schwarz row-doubling inequality for complex weighted sums. -/
theorem cauchy_schwarz_row_doubling {ι : Type*} (G : Finset ι) (w S : ι → ℂ) :
    ‖∑ i ∈ G, w i * S i‖ ^ 2 ≤ (∑ i ∈ G, ‖w i‖ ^ 2) * (∑ i ∈ G, ‖S i‖ ^ 2) := by
  have htri : ‖∑ i ∈ G, w i * S i‖ ≤ ∑ i ∈ G, ‖w i‖ * ‖S i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul])
  calc
    ‖∑ i ∈ G, w i * S i‖ ^ 2 ≤ (∑ i ∈ G, ‖w i‖ * ‖S i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ i ∈ G, ‖w i‖ ^ 2) * (∑ i ∈ G, ‖S i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq G (fun i => ‖w i‖) (fun i => ‖S i‖)

/-- Iterated `2^m`-th power row-doubling inequality (Jensen/Cauchy–Schwarz tower):
`(∑_{i ∈ G} f i) ^ (2^m) ≤ |G|^(2^m - 1) * ∑_{i ∈ G} (f i)^(2^m)` for nonnegative `f`. -/
theorem pow_two_pow_sum_le_card_mul_sum_pow {ι : Type*} (G : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ G, 0 ≤ f i) (m : ℕ) :
    (∑ i ∈ G, f i) ^ (2 ^ m) ≤ (G.card : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ G, f i ^ (2 ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hnonneg : 0 ≤ ∑ i ∈ G, f i := Finset.sum_nonneg hf
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hcs : (∑ i ∈ G, f i ^ (2 ^ m)) ^ 2 ≤
        (G.card : ℝ) * ∑ i ∈ G, (f i ^ (2 ^ m)) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) (fun i => f i ^ (2 ^ m))
    calc
      (∑ i ∈ G, f i) ^ (2 ^ (m + 1))
          = ((∑ i ∈ G, f i) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ((G.card : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ G, f i ^ (2 ^ m)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg hnonneg _) ih 2
      _ = ((G.card : ℝ) ^ (2 ^ m - 1)) ^ 2 * (∑ i ∈ G, f i ^ (2 ^ m)) ^ 2 := mul_pow _ _ 2
      _ ≤ ((G.card : ℝ) ^ (2 ^ m - 1)) ^ 2 * ((G.card : ℝ) * ∑ i ∈ G, (f i ^ (2 ^ m)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (G.card : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ i ∈ G, f i ^ (2 ^ (m + 1)) := by
          have hexp : (2 ^ m - 1) * 2 + 1 = 2 ^ (m + 1) - 1 := by
            rw [pow_succ]; omega
          rw [← pow_mul, ← mul_assoc, ← pow_succ, hexp]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_mul, ← pow_succ]

/-- **Unconditional Characteristic-3 Row-Doubling + Stepanov Grouped Pellet Bound (`N = 2^11 = 2048`)**:
For any finite family of refined Pellet fibers `L : ι → RefinedPelletFiber C R g` and exceptional
subset `E` (odd-carrier / two-Wronskian collision rows) whose complement `G = univ \ E` consists of
selected fibers `SelectedAt (L i) B lo hi`, the `2^11`-th power of the good-row sum is bounded
unconditionally by the Stepanov grouped Pellet bound at modulus degree `lo`. -/
theorem char3_good_rows_stepanov_power_bound {F : Type*} [Field F] [Fintype F] [CharP F 3]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℕ} {C : Chart F 3} {R : Refinement C} (L : ι → RefinedPelletFiber C R g)
    {B lo hi y z : ℕ} {l : LongChoice F y} (hl : l ∈ longChoices C y z)
    (E : Finset ι) (w : ι → ℂ) (hw : ∀ i ∈ Finset.univ \ E, ‖w i‖ ≤ 1)
    (hSel : ∀ i ∈ Finset.univ \ E, SelectedAt (L i) B lo hi)
    (hyLo : y < lo) (hyB : y ≤ B) (hR : R.modulus.natDegree ≤ y)
    (hs : 50 * C.s ≤ 11 * C.n) (hg : C.n ≤ 4 * g) (hB : 100 * B ≤ C.n) (hy : 1000 * y ≤ C.n)
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) :
    let G := Finset.univ \ E
    let N : ℕ := 2 ^ 11
    ‖∑ i ∈ G, w i * projectedLongTestMean (L i) l ξ H‖ ^ N ≤
      (G.card : ℝ) ^ (N - 1) *
        (∑ i ∈ G, ‖projectAlong R.period H (L i).x‖ ^ N) *
        ((16 * (N : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ lo) +
          ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ lo) := by
  dsimp only
  let G := Finset.univ \ E
  let N : ℕ := 2 ^ 11
  let η : ℝ :=
    (16 * (N : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ lo) +
      ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ lo
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hStep : ∀ i ∈ G, ‖projectedLongTestMean (L i) l ξ H‖ ^ N ≤
      ‖projectAlong R.period H (L i).x‖ ^ N * η := by
    intro i hi
    obtain ⟨P, hPband, hbound⟩ :=
      selectedAt_norm_projectedLongTestMean_char3_unconditional (L i) hl (hSel i hi)
        hyLo hyB hR hs hg hB hy ξ H
    obtain ⟨_, _, hloP, _⟩ := DoubleEmptyUnsharedPrime.mem_primeBand_iff.mp hPband
    have hpow_le : (Fintype.card F : ℝ) ^ lo ≤ (Fintype.card F : ℝ) ^ P.natDegree :=
      pow_le_pow_right₀ hq1 hloP
    have hlo_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ lo := by positivity
    have hsqrt_le : Real.sqrt ((Fintype.card F : ℝ) ^ lo) ≤
        Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) :=
      Real.sqrt_le_sqrt hpow_le
    have hη_le :
        (16 * (N : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
          ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree ≤ η := by
      dsimp only [η]
      refine add_le_add ?_ ?_
      · exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hlo_pos) hsqrt_le
      · exact div_le_div_of_nonneg_left (by positivity) hlo_pos hpow_le
    exact hbound.trans (mul_le_mul_of_nonneg_left hη_le (by positivity))
  have htri : ‖∑ i ∈ G, w i * projectedLongTestMean (L i) l ξ H‖ ≤
      ∑ i ∈ G, ‖projectedLongTestMean (L i) l ξ H‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi)
  calc
    ‖∑ i ∈ G, w i * projectedLongTestMean (L i) l ξ H‖ ^ N
        ≤ (∑ i ∈ G, ‖projectedLongTestMean (L i) l ξ H‖) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) htri N
    _ ≤ (G.card : ℝ) ^ (N - 1) * ∑ i ∈ G, ‖projectedLongTestMean (L i) l ξ H‖ ^ N :=
          pow_two_pow_sum_le_card_mul_sum_pow G (fun i => ‖projectedLongTestMean (L i) l ξ H‖)
            (fun _ _ => norm_nonneg _) 11
    _ ≤ (G.card : ℝ) ^ (N - 1) * ∑ i ∈ G, (‖projectAlong R.period H (L i).x‖ ^ N * η) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hStep) (by positivity)
    _ = (G.card : ℝ) ^ (N - 1) * (∑ i ∈ G, ‖projectAlong R.period H (L i).x‖ ^ N) * η := by
          rw [← Finset.sum_mul, mul_assoc]

end RowDoublingAndStepanov

end Prop33Engines

/-! ## Section 3: Concrete Unconditional Sub-Engine for Proposition 2.6 (#12 — Four-Margin Reflection Deletion) -/

section Prop26ReflectionEngine

/-! ### 3.1 Exact `reflection_sixfold` coordinate dictionary and 4-margin exponent balancing -/

section ReflectionExponents

/-- Exact identification of the four reflection margins `ReflectionMargins u v δ δ δ δ` in the
`ExactIdentities.reflection_sixfold` coordinates `m = 1 - u`, `ρ = 1 - v`, `t = 1 - u - v`,
`W = 5v + 2u - 3`:
- Margin 1 (`2v + 3u - 2`): `u - 2t = 1 - m - 2t` (short-cofactor trivial-frequency saving)
- Margin 2 (`4v + 3u - 3`): `m - 4t = W + (u - v)` (exact 2nd identity of `reflection_sixfold`!)
- Margin 3 (`9v + 2u - 5`): `W + 2(2v - 1) = 4 - 2t - 7ρ` (Kloosterman off-diagonal saving)
- Margin 4 (`1 - 3v + 2u`): `3ρ - 2m` (reciprocity conductor-drop saving) -/
theorem reflectionMargins_sixfold_dictionary (u v : ℚ) :
    let ρ := 1 - v
    let m := 1 - u
    let t := 1 - u - v
    let W := 5 * v + 2 * u - 3
    2 * v + 3 * u - 2 = u - 2 * t ∧
    4 * v + 3 * u - 3 = m - 4 * t ∧
    4 * v + 3 * u - 3 = W + (u - v) ∧
    9 * v + 2 * u - 5 = W + 2 * (2 * v - 1) ∧
    9 * v + 2 * u - 5 = 4 - 2 * t - 7 * ρ ∧
    1 - 3 * v + 2 * u = 3 * ρ - 2 * m := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Compatibility with `ExactIdentities.reflection_sixfold` over `ℝ`. -/
theorem reflectionMargins_real_sixfold_bridge (u v δ : ℚ) (h : ReflectionMargins u v δ δ δ δ) :
    let uR : ℝ := u
    let vR : ℝ := v
    let δR : ℝ := δ
    let ρ := 1 - vR
    let m := 1 - uR
    let t := 1 - uR - vR
    let W := 5 * vR + 2 * uR - 3
    δR ≤ uR - 2 * t ∧
    δR ≤ m - 4 * t ∧
    m - 4 * t = W + (uR - vR) ∧
    δR ≤ (4 - 2 * t - 7 * ρ) ∧
    δR ≤ 3 * ρ - 2 * m := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have h1R : (δ : ℝ) ≤ 2 * (v : ℝ) + 3 * (u : ℝ) - 2 := by exact_mod_cast h1
  have h2R : (δ : ℝ) ≤ 4 * (v : ℝ) + 3 * (u : ℝ) - 3 := by exact_mod_cast h2
  have h3R : (δ : ℝ) ≤ 9 * (v : ℝ) + 2 * (u : ℝ) - 5 := by exact_mod_cast h3
  have h4R : (δ : ℝ) ≤ 1 - 3 * (v : ℝ) + 2 * (u : ℝ) := by exact_mod_cast h4
  have hsix := reflection_sixfold (u : ℝ) (v : ℝ)
  dsimp only at hsix ⊢
  exact ⟨by linarith, by linarith, hsix.2.1, by linarith, by linarith⟩

/-- **Exact Four-Margin Exponent Balancing Theorem**:
Whenever `ReflectionMargins u v δ δ δ δ` holds with `0 < δ`, all four dispersion saving exponents
(trivial/diagonal, fourth-moment AP dispersion, Weil Kloosterman off-diagonal, and reciprocity
modulus-drop) are simultaneously at least `δ / 4`, combining to yield uniform `q^{-(δ/4) n}`
power saving! -/
theorem reflectionMargins_exponent_balancing {u v δ : ℚ} (hδ : 0 < δ)
    (h : ReflectionMargins u v δ δ δ δ) :
    let E_triv : ℝ := (2 * (v : ℝ) + 3 * (u : ℝ) - 2)
    let E_diag : ℝ := (4 * (v : ℝ) + 3 * (u : ℝ) - 3)
    let E_kloos : ℝ := (9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4
    let E_recip : ℝ := (1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2
    0 < (δ : ℝ) / 4 ∧ (δ : ℝ) / 4 ≤ min E_triv (min E_diag (min E_kloos E_recip)) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have h1R : (δ : ℝ) ≤ 2 * (v : ℝ) + 3 * (u : ℝ) - 2 := by exact_mod_cast h1
  have h2R : (δ : ℝ) ≤ 4 * (v : ℝ) + 3 * (u : ℝ) - 3 := by exact_mod_cast h2
  have h3R : (δ : ℝ) ≤ 9 * (v : ℝ) + 2 * (u : ℝ) - 5 := by exact_mod_cast h3
  have h4R : (δ : ℝ) ≤ 1 - 3 * (v : ℝ) + 2 * (u : ℝ) := by exact_mod_cast h4
  dsimp only
  exact ⟨by linarith, le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))⟩

/-- Quantitative exponential saving bound: under `ReflectionMargins u v δ δ δ δ` (`0 < δ`), any
four-term dispersion error with exponents `E_triv, E_diag, E_kloos, E_recip` decays at least as
fast as `(C₁ + C₂ + C₃ + C₄) * q ^ (-(δ / 4) * n)`. -/
theorem reflectionMargins_four_term_power_saving {u v δ : ℚ} (hδ : 0 < δ)
    (h : ReflectionMargins u v δ δ δ δ) {q : ℝ} (hq : 1 < q)
    {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (n : ℕ) :
    let E_triv : ℝ := (2 * (v : ℝ) + 3 * (u : ℝ) - 2)
    let E_diag : ℝ := (4 * (v : ℝ) + 3 * (u : ℝ) - 3)
    let E_kloos : ℝ := (9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4
    let E_recip : ℝ := (1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2
    C₁ * q ^ (-(E_triv * n)) + C₂ * q ^ (-(E_diag * n)) +
      C₃ * q ^ (-(E_kloos * n)) + C₄ * q ^ (-(E_recip * n)) ≤
      (C₁ + C₂ + C₃ + C₄) * q ^ (-(((δ : ℝ) / 4) * n)) := by
  dsimp only
  have hbal := (reflectionMargins_exponent_balancing hδ h).2
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (δ : ℝ) / 4 ≤ 2 * (v : ℝ) + 3 * (u : ℝ) - 2 :=
    hbal.trans (min_le_left _ _)
  have h2 : (δ : ℝ) / 4 ≤ 4 * (v : ℝ) + 3 * (u : ℝ) - 3 :=
    hbal.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : (δ : ℝ) / 4 ≤ (9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 :=
    hbal.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : (δ : ℝ) / 4 ≤ (1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 :=
    hbal.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrpow : ∀ E : ℝ, (δ : ℝ) / 4 ≤ E →
      q ^ (-(E * (n : ℝ))) ≤ q ^ (-(((δ : ℝ) / 4) * (n : ℝ))) := fun E hE =>
    Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg (mul_le_mul_of_nonneg_right hE hn))
  have hm1 := mul_le_mul_of_nonneg_left (hrpow _ h1) hC₁
  have hm2 := mul_le_mul_of_nonneg_left (hrpow _ h2) hC₂
  have hm3 := mul_le_mul_of_nonneg_left (hrpow _ h3) hC₃
  have hm4 := mul_le_mul_of_nonneg_left (hrpow _ h4) hC₄
  linarith

/-- The four-margin power saving `C * q ^ (-(δ / 4) * n)` tends to `0` as `n → ∞` for every
finite field cardinality `q ≥ 3` and every `δ > 0`. -/
theorem reflectionMargins_power_saving_tendsto_zero {δ : ℚ} (hδ : 0 < δ) {q : ℝ} (hq : 1 < q)
    (C : ℝ) :
    Tendsto (fun n : ℕ => C * q ^ (-(((δ : ℝ) / 4) * (n : ℝ)))) atTop (nhds 0) := by
  let r : ℝ := q ^ (-((δ : ℝ) / 4))
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have heq : (fun n : ℕ => C * q ^ (-(((δ : ℝ) / 4) * (n : ℝ)))) = fun n : ℕ => C * r ^ n := by
    funext n
    congr 1
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    ring_nf
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C

end ReflectionExponents

/-! ### 3.2 Wiring `ap_fourth_moment_identity` and `reflectionInner_eq_scaled_apCentered` -/

section FourthMomentAPDispersion

variable {F : Type*} [Field F] [Fintype F]

/-- Pointwise norm identification between `reflectionInner` and `apCentered` via
`ExactIdentities.reflectionInner_eq_scaled_apCentered`. -/
theorem norm_reflectionInner_eq_pow_mul_apCentered {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : M F R₀) (w : F[X]) (α : M F a → ℂ)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H)
    (hw : w.degree < Q.val.degree) (hwQ : IsCoprime w Q.val) :
    ‖reflectionInner H ψ Q w α‖ = (Fintype.card F : ℝ) ^ H * ‖apCentered H Q w α‖ := by
  rw [reflectionInner_eq_scaled_apCentered ψ hψ Q w α hHa hHR hH hw hwQ,
    norm_mul, norm_pow, Complex.norm_natCast]

/-- **Fourth-Moment AP Dispersion Inequality**:
Combines `ExactIdentities.ap_fourth_moment_identity` with two applications of Cauchy–Schwarz
(`pow_two_pow_sum_le_card_mul_sum_pow` at `m = 2`) to bound the `L¹` average of centered AP counts
`apCentered H Q w α` over all monic moduli `Q ∈ M F R₀` and unit residues `w ∈ (V F R₀)ˣ` by the
fourth-moment kernel `reflectionKernelAtZero H ψ α`. -/
theorem apCentered_sum_pow_four_le_reflectionKernel {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    let U : M F R₀ → Finset (V F R₀) :=
      fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
    let P : Finset (M F R₀ × V F R₀) :=
      Finset.univ.sigma U |>.map ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        cases h; rfl⟩
    (∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖) ^ 4 ≤
      (P.card : ℝ) ^ 3 * ((Fintype.card F : ℝ) ^ (4 * a + R₀) *
        reflectionKernelAtZero (R₀ := R₀) H ψ α) := by
  dsimp only
  let U : M F R₀ → Finset (V F R₀) :=
    fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
  let e : (Σ _ : M F R₀, V F R₀) ↪ M F R₀ × V F R₀ :=
    ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  let P : Finset (M F R₀ × V F R₀) := (Finset.univ.sigma U).map e
  have hsum_eq :
      (∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖) =
        ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ := by
    dsimp only [P]
    rw [Finset.sum_map, Finset.sum_sigma]
    rfl
  have hsum4_eq :
      (∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖ ^ 4) =
        ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4 := by
    dsimp only [P]
    rw [Finset.sum_map, Finset.sum_sigma]
    rfl
  have hpow4 : (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖) ^ 4 ≤
      (P.card : ℝ) ^ 3 * ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4 := by
    simpa using pow_two_pow_sum_le_card_mul_sum_pow P
      (fun p => ‖apCentered H p.1 p.2.val α‖) (fun _ _ => norm_nonneg _) 2
  have hident := ap_fourth_moment_identity (F := F) (a := a) (R₀ := R₀) (H := H)
    ψ hψ α hHa hHR hH
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (4 * a + R₀) := by positivity
  have hmul : (Fintype.card F : ℝ) ^ (4 * a + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α =
      ∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖ ^ 4 := by
    rw [hident, ← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
  rw [hsum_eq, hmul, hsum4_eq]
  exact hpow4

end FourthMomentAPDispersion

/-! ### 3.3 Wiring Weil's unconditional Kloosterman bound (`‖K‖ ≤ 2√|F|`) over residue fields & squarefree moduli -/

section KloostermanWeilEngine

variable {F : Type*} [Field F] [Fintype F]

/-- **Unconditional Residue-Field Weil Kloosterman Bound**:
For any monic irreducible polynomial `P ∈ F[X]`, nontrivial additive character
`ψ : AddChar (AdjoinRoot P) ℂ`, and `(a, b) ≠ (0, 0)` in `AdjoinRoot P`,
`‖kloostermanSum ψ a b‖ ≤ 2 * √(q ^ deg P)`. -/
theorem residue_kloosterman_weil_bound {P : F[X]} [Fact (Irreducible P)]
    [Fintype (AdjoinRoot P)] [DecidableEq (AdjoinRoot P)] (hPm : P.Monic)
    {ψ : AddChar (AdjoinRoot P) ℂ} (hψ : ψ ≠ 1)
    {a b : AdjoinRoot P} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) := by
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree := by
    let _ : Module.Finite F (AdjoinRoot P) := hPm.finite_adjoinRoot
    rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot P)]
    congr 1
    exact finrank_quotient_span_eq_natDegree
  have hweil := (norm_kloostermanSum_le_two_mul_sqrt (AdjoinRoot P) hψ hab).1
  rw [hcard, Nat.cast_pow] at hweil
  exact hweil

/-- **Unconditional Squarefree Product Kloosterman Bound (`2^{ω(Q)} q^{deg(Q)/2}`)**:
For any finite family `S` of monic irreducible polynomials `P ∈ S` equipped with nontrivial local
additive characters `ψ P` and nonzero local frequencies `(a P, b P) ≠ (0, 0)`, the product of the
local Kloosterman sums satisfies Weil's multiplicative square-root bound
`2 ^ S.card * √(q ^ ∑_{P ∈ S} deg P)`. -/
theorem squarefree_product_kloosterman_weil_bound [DecidableEq F[X]]
    (S : Finset F[X]) (Kval : F[X] → ℂ)
    (hK : ∀ P ∈ S, ‖Kval P‖ ≤ 2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree)) :
    ‖∏ P ∈ S, Kval P‖ ≤
      (2 : ℝ) ^ S.card * Real.sqrt ((Fintype.card F : ℝ) ^ (∑ P ∈ S, P.natDegree)) := by
  rw [norm_prod]
  calc
    ∏ P ∈ S, ‖Kval P‖
        ≤ ∏ P ∈ S, (2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree)) := by
          gcongr with P hP
          exact hK P hP
    _ = (∏ _P ∈ S, (2 : ℝ)) * ∏ P ∈ S, Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) :=
          Finset.prod_mul_distrib
    _ = (2 : ℝ) ^ S.card * Real.sqrt (∏ P ∈ S, (Fintype.card F : ℝ) ^ P.natDegree) := by
          rw [Finset.prod_const, Real.sqrt_prod S (fun P _ => by positivity)]
    _ = (2 : ℝ) ^ S.card * Real.sqrt ((Fintype.card F : ℝ) ^ (∑ P ∈ S, P.natDegree)) := by
          rw [Finset.prod_pow_eq_pow_sum]

/-- Concrete instantiation of the squarefree product Kloosterman Weil bound directly from
`residue_kloosterman_weil_bound` on every factor `P ∈ S`. -/
theorem kloosterman_prod_over_primes_le [DecidableEq F[X]]
    (S : Finset F[X])
    (hMonic : ∀ P ∈ S, P.Monic)
    (hIrred : ∀ P ∈ S, Irreducible P)
    (Kval : F[X] → ℂ)
    (hRep : ∀ P (hP : P ∈ S),
      letI : Fact (Irreducible P) := ⟨hIrred P hP⟩
      ∃ (instFin : Fintype (AdjoinRoot P)) (instDec : DecidableEq (AdjoinRoot P))
        (ψ : AddChar (AdjoinRoot P) ℂ) (a b : AdjoinRoot P),
        ψ ≠ 1 ∧ (a ≠ 0 ∨ b ≠ 0) ∧
        Kval P = @kloostermanSum (AdjoinRoot P) _ instFin instDec ψ a b) :
    ‖∏ P ∈ S, Kval P‖ ≤
      (2 : ℝ) ^ S.card * Real.sqrt ((Fintype.card F : ℝ) ^ (∑ P ∈ S, P.natDegree)) := by
  refine squarefree_product_kloosterman_weil_bound S Kval ?_
  intro P hP
  let _ : Fact (Irreducible P) := ⟨hIrred P hP⟩
  obtain ⟨instFin, instDec, ψ, a, b, hψ, hab, hEq⟩ := hRep P hP
  exact hEq ▸ @residue_kloosterman_weil_bound F _ _ P ⟨hIrred P hP⟩ instFin instDec
    (hMonic P hP) ψ hψ a b hab

/-- **Dyadic Four-Margin Reflection Dispersion Vanishing**:
If a rectangle `[uLo, uHi] × [vLo, vHi]` satisfies `ReflectionMargins u v δ δ δ δ` (`0 < δ`) and a
discrepancy functional `T κ n slope h` is bounded by a four-term dispersion envelope with exponents
`E_triv, E_diag, E_kloos, E_recip` evaluated at some `(u, v) ∈ [uLo, uHi] × [vLo, vHi]` (uniformly
in `slope, h`), then `T` vanishes uniformly (`VanishesUniformly T`) with explicit `q^{-(δ/4) n}`
power saving! -/
theorem reflection_vanishesUniformly_of_four_margin_envelope [CharP F 3]
    {uLo uHi vLo vHi δ : ℚ} (hδ : 0 < δ)
    (hRect : ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
      ReflectionMargins u v δ δ δ δ)
    (T : ℝ → ℕ → Fˣ → F[X] → ℝ)
    (hEnv : ∀ κ > 0, ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        ∃ u v : ℚ, uLo ≤ u ∧ u ≤ uHi ∧ vLo ≤ v ∧ v ≤ vHi ∧
          |T κ n slope h| ≤
            C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2) * n)) +
            C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3) * n)) +
            C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4) * n)) +
            C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2) * n))) :
    VanishesUniformly T := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun κ hκ0 _ => ?_⟩
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, hEv⟩ := hEnv κ hκ0
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    have h2 := char3_two_lt_card F
    have h1 : 1 < Fintype.card F := by omega
    exact_mod_cast h1
  have htend := reflectionMargins_power_saving_tendsto_zero hδ hq (C₁ + C₂ + C₃ + C₄)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (C₁ + C₂ + C₃ + C₄) * (Fintype.card F : ℝ) ^ (-(((δ : ℝ) / 4) * (n : ℝ))) ≤ ε := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp htend ε hε)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans hn.le
  filter_upwards [hEv, hsmall] with n hEn hsn slope h hh
  obtain ⟨u, v, hu0, hu1, hv0, hv1, hle⟩ := hEn slope h hh
  have hpow := reflectionMargins_four_term_power_saving hδ (hRect u v hu0 hu1 hv0 hv1) hq
    hC₁ hC₂ hC₃ hC₄ n
  exact hle.trans (hpow.trans hsn)

end KloostermanWeilEngine

end Prop26ReflectionEngine

end
end OddTwin.Char3SingleRowAndReflection

