module

public import OddTwin.Core.Char3Prop33Final
public import OddTwin.Core.DoubleEmptyScaledPrimeSieve
public import OddTwin.Core.DoubleEmptyHankelBand
public import OddTwin.Core.DoubleEmptyLinearRoughPrecision
public import OddTwin.Core.PrimeJetSquareRootRange
public import OddTwin.Core.CartierSmoothPrimeSlots

import all OddTwin.Core.CartierWronskian
import all OddTwin.Core.Char3SingleRowEngine
import all OddTwin.Core.Char3Prop33Final
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Characteristic-Three Proposition 3.3 — Multi-Row Doubling & Complete Atomic Engines

Builds unconditionally on `OddTwin.Core.Char3Prop33Final` (all 30 audited theorems),
`OddTwin.Core.DoubleEmptyScaledPrimeSieve`, `OddTwin.Core.DoubleEmptyHankelBand`,
`OddTwin.Core.DoubleEmptyLinearRoughPrecision`, `OddTwin.Core.PrimeJetSquareRootRange`, and
`OddTwin.Core.CartierSmoothPrimeSlots` over EVERY finite field `F` of characteristic 3
(`q = 3^a`, zero Drinfeld, zero Deligne Weil II, zero Sawin 2024, zero Chen 2026).

## Section 1 — Multi-Row Doubling Bypass (`main.tex` lines 444, 453–461, 903, 959–961)
- `singleRowSum_multi_row_doubling_bound`: exact sign-absorbing Cauchy–Schwarz eliminating
  `b₁ : Ω → ℂ` across `t : T` even with `‖𝔼 x, b₁ x * F x t‖` inside `𝔼 t`.
- `doubled_row_collision_and_stepanov_abs`: combines `singleRowSum_multi_row_doubling_bound` +
  `two_copy_doubling_collision_split` + `gStarDP_collision_expect_le`.
- `rowA_double_wronskian_formula`: exact polynomial identity for
  `W((J₀ + E*t)*D, (A₀ + slope⁻¹*C*t)*P)` showing coefficient `-D * P * F` on `t'`.
- `rowA_wronskian_char3_relation`: exact `CharP F 3` identities
  `W(J*D*P², A) = P * W(J*D, A*P)` and
  `E² * W(J*D, A*P) - (slope⁻¹*J)² * W(E*D, C*P) = W(E*J*D, F*P)`.
- `rowA_moving_collision_prob_le`: exact moving-collision probability bound
  `≤ 2 / q^(min k (deg π_*))` under `t ↦ t + Y₁³ + X * Z₁³` for any irreducible `π_* ∤ D * P * F`.
- `short_class_fourier_L1_bound`: exact Fourier support cardinality `≤ q^(deg I + h₀)` and `L¹`
  norm bound `≤ q^(deg I + h₀) * A_max` (independent of `n`!) for any function constant on short
  classes `(x %ₘ I, top h₀ digits)`.
- `row_class_decomposition_by_E`: exact partition of `admissibleRowPairs F y h u₀ v₀` into
  `(E, r)` residue classes with `J = T^{v₀} - (T^{v₀} %ₘ E) + r + E * t`, `t ∈ V F (v₀ - u₀)`.

## Section 2 — Step (i): Row-Pair Injectivity, `HayesWeilRHAll` Bad-Row Sparsity & Lemma 3.2 Density
- `stepI_row_target_injective`: injectivity of `E ↦ (-slope⁻¹ * h) * E⁻¹ mod J` on `M_{u₀}` (`u₀ ≤ v₀`).
- `stepI_hayes_good_row_sparsity`: unconditional bad-row sparsity bound on actual
  `admissibleRowPairs F y h u₀ v₀`, wiring `stepI_good_row_prevalence_hayes` +
  `stepI_row_target_injective` + `char3_not_dvd_card_units_residueRing`.
- `stepI_balanced_smooth_density_lower`: combines `CartierSmoothPrimeSlots.factoredFamily_scaled_lower`
  with `Char3SingleRowEngine.lemma32_smooth_cartier_prevalence`.

## Section 3 — Step (ii): Low-Rank Measurability, Unconditional Hayes Prime Annihilation & Rank-Adapted Majorants `W_b`
- `stepII_low_rank_short_class_measurable`: if `rank(hankelMatrix ξ 1 3 S c) ≤ b` (`b < c`), then
  `ξ` vanishes on `sourceShortModulus F 3 b * V F (S + 3*(c - b - 1) - deg I_b)` via overlapping span.
- `stepII_hayes_primeChart_density_lower`: discharges `PrimeJetSquareRootRange` baseline density
  `inverseUnitFactor I hI / (2*d) ≤ 𝔼 primeChartIndicator` unconditionally from
  `HayesWeilRHAll.classicalHayesWeilRH_all F`.
- `stepII_low_rank_prime_annihilation_unconditional`: unconditional `≤ 16*(r+1)² / q^r` prime-chart
  annihilation bound via `DoubleEmptyScaledPrimeSieve.primeChart_annihilation_le_rank_square`.
- `stepII_rank_adapted_rough_majorant`: explicit short-product upper-sieve majorant
  `W_b = rowDyadicUpper slope h E J (T_b) y k_b` supported on primes `> 2b`, proving pointwise
  `1_R ≤ W_b`, exact rank-`b` cross-term orthogonality (`source_band_test_cross_eq_zero`), and
  explicit mean bound `𝔼 W_b ≤ (∏_{deg π ≤ 2b} (1 - hitWeight π h)⁻¹) * exp(relativeBlockTail k_b) * modelAvoid h (smallPrimes y)`.
- `stepII_linear_rank_tail_bound`: unconditional summable tail bound connecting
  `stepII_rank_adapted_majorant_deweight` with `DoubleEmptyLinearRoughPrecision.summable_linearRankCost`.

## Section 4 — Step (iii): Symmetric `rowA` `w_Q`-Weighted Sieve, Complete `K₁` Regularity & Greedy Period Packing
- `prop33WronskianA` & `prop33WronskianA_shift_invariant`: symmetric `rowA` Wronskian `W(J*D, A*P)`.
- `stepIII_rowA_dyadic_upper_sieve_under_wQ`: exact `w_Q`-weighted dyadic Bonferroni upper sieve on
  `rowA` for `T = smallPrimes y \ {π ∣ EJQ}` (with exact tiny-factor ratio!).
- `stepIII_K1_linear_dvd_prob_eq`: **exact** `w_Q`-weighted CRT divisibility probability
  `𝔼 [w_Q · 1_{D ∣ K₁}] = q^{-deg D}` for squarefree `D` coprime to `Q, J, D_p, P` with `3*ℓ + 2*deg D ≤ m`.
- `stepIII_K1_small_prime_tail`: **exact** `w_Q`-weighted tail bound for
  `∑_{distinct π ∣ K₁, deg π ≤ B, π ∤ QJD_pP} deg π > η n` via the `k`-th elementary symmetric sum!
- `stepIII_K1_degree_drop_tail`: exact `w_Q`-weighted degree-drop probability `≤ q^{-(T_r / 3)}` for `K₁ = K / Q³`.
- `stepIII_greedy_period_packing`: exact greedy bin-packing of primes of degree `≤ θ` into
  `r ≤ D_tot / (θ + 1) + 1` pairwise disjoint products `M_j` of degree `≤ 2θ` avoiding `P`.
- `stepIII_regular_K1_extract_unshared_prime`: extracts a simple prime `π_* ∣ K₁` of degree `> √n`
  with `¬ π_* ∣ K₂` and `¬ π_* ∣ D_p P F Q` from regularity + non-collision against `L`.

## Section 5 — Strictly Smaller Multi-Row Residual Interface (`Prop33MultiRowAtomicCore`) → Field #9
- `Prop33MultiRowAtomicCore F`: separates `double_empty_bound` (`u₀ = v₀ = 0`) from the positive
  wedge (`√n ≤ v₀ - u₀`), and replaces fixed-`(E, J)` cancellation with authentic multi-row
  doubled cancellation across `E`-classes (`J = J_r + E * t`).
- `Prop33MultiRowAtomicCore.toPolynomialSingleRowBridge` and
  `concrete_prop33_single_row_of_multi_row_core`: exact signature match for
  `ConcreteChar3TwoEngineCore.concrete_prop33_single_row`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs.Char3
open OddTwin.Char3ClosureAssembly OddTwin.RoughDiscrepancy
open OddTwin.Char3UnsignedAndGrid OddTwin.Char3SingleRowAndReflection
open OddTwin.Char3ConcreteUnsigned OddTwin.Char3SingleRowEngine
open OddTwin.Char3Prop33Closure OddTwin.Char3Prop33Final OddTwin.HayesWeilRHAll
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetSquareRootRange
open OddTwin.CartierSmoothPrimeSlots OddTwin.CartierRayRootPrimeBound
open OddTwin.CartierLogPrimeProgressionBound
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.DoubleEmptyShortBlockProfile OddTwin.DoubleEmptyDyadicRoughSieve
open OddTwin.DoubleEmptyShortProductSieve OddTwin.DoubleEmptyHankelSpan
open OddTwin.DoubleEmptyHankelBand OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.DoubleEmptyLinearRoughDeweight OddTwin.DoubleEmptyLinearRoughPrecision
open OddTwin.DoubleEmptyProjectedGroupedTestOddChar
open OddTwin.SameDLocalCompletion OddTwin.FiniteSignedDifferencing
open OddTwin.SignedFourierProjection OddTwin.CartierWronskian
open OddTwin.MinimalPrimeStrip OddTwin.ConditionalSmoothingBox

namespace OddTwin.Char3Prop33Complete

noncomputable section

/-! ## Section 1: Multi-Row Doubling Bypass & `rowA` Algebraic Identities -/

section MultiRowDoubling

variable {F : Type*} [Field F]

/-- **Exact Sign-Absorbing Multi-Row Cauchy–Schwarz Doubling** (`main.tex` lines 453–454, 960):
Keeps the exact `‖𝔼 x, b₁ x * F x t‖` inside `𝔼 t` by introducing unit phases `η t = conj(z) / ‖z‖`,
swapping `𝔼 t` and `𝔼 x`, applying Cauchy–Schwarz in `x` to eliminate `b₁`, and dropping
`‖η t₁ * conj(η t₂)‖ ≤ 1` by the triangle inequality. -/
theorem singleRowSum_multi_row_doubling_bound {Ω T : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T]
    (b₁ : Ω → ℂ) (F : Ω → T → ℂ) :
    (𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖) ^ 2 ≤
      (𝔼 x : Ω, ‖b₁ x‖ ^ 2) *
        (𝔼 t₁ : T, 𝔼 t₂ : T, ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖) := by
  let η : T → ℂ := fun t =>
    let z := 𝔼 x : Ω, b₁ x * F x t
    if z = 0 then 0 else (starRingEnd ℂ) z / (‖z‖ : ℂ)
  have hη_norm : ∀ t : T, ‖η t‖ ≤ 1 := by
    intro t
    dsimp only [η]
    split_ifs with hz
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hη_mul : ∀ t : T, (‖𝔼 x : Ω, b₁ x * F x t‖ : ℂ) = η t * (𝔼 x : Ω, b₁ x * F x t) := by
    intro t
    dsimp only [η]
    set z := 𝔼 x : Ω, b₁ x * F x t
    split_ifs with hz
    · simp [hz]
    · have hmul : (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      rw [div_mul_eq_mul_div, hmul, pow_two, mul_div_cancel_right₀ _ hne]
  have hswap : ((𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖) : ℂ) =
      𝔼 x : Ω, b₁ x * (𝔼 t : T, η t * F x t) := by
    have hof : ((𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖) : ℂ) =
        𝔼 t : T, (‖𝔼 x : Ω, b₁ x * F x t‖ : ℂ) := by
      simp [Finset.expect_eq_sum_div_card]
    rw [hof]
    calc
      (𝔼 t : T, (‖𝔼 x : Ω, b₁ x * F x t‖ : ℂ))
          = 𝔼 t : T, η t * (𝔼 x : Ω, b₁ x * F x t) := Finset.expect_congr rfl fun t _ => hη_mul t
      _ = 𝔼 t : T, 𝔼 x : Ω, η t * (b₁ x * F x t) :=
            Finset.expect_congr rfl fun t _ => Finset.mul_expect _ _ _
      _ = 𝔼 x : Ω, 𝔼 t : T, η t * (b₁ x * F x t) := Finset.expect_comm _ _ _
      _ = 𝔼 x : Ω, b₁ x * (𝔼 t : T, η t * F x t) :=
            Finset.expect_congr rfl fun x _ => by
              rw [Finset.mul_expect]
              exact Finset.expect_congr rfl fun t _ => by ring
  have hsq1 : (𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖) ^ 2 =
      ‖𝔼 x : Ω, b₁ x * (𝔼 t : T, η t * F x t)‖ ^ 2 := by
    have hnn : 0 ≤ 𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖ := Finset.expect_nonneg fun _ _ => norm_nonneg _
    have hrew : (𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖) = ‖𝔼 x : Ω, b₁ x * (𝔼 t : T, η t * F x t)‖ := by
      have h1 : ‖Complex.ofReal (𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖)‖ =
          𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [← h1]
      congr 1
      have hpush : Complex.ofReal (𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖) =
          𝔼 t : T, (‖𝔼 x : Ω, b₁ x * F x t‖ : ℂ) := by
        simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div,
          Complex.ofReal_sum, Complex.ofReal_natCast]
      exact hpush.trans hswap
    exact congrArg (· ^ 2) hrew
  have hcs : ‖𝔼 x : Ω, b₁ x * (𝔼 t : T, η t * F x t)‖ ^ 2 ≤
      (𝔼 x : Ω, ‖b₁ x‖ ^ 2) * (𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2) := by
    have h1 : ‖𝔼 x : Ω, b₁ x * (𝔼 t : T, η t * F x t)‖ ≤
        𝔼 x : Ω, ‖b₁ x‖ * ‖𝔼 t : T, η t * F x t‖ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun x _ => ?_)
      rw [norm_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖b₁ x‖)
        (fun x => ‖𝔼 t : T, η t * F x t‖))
  have hexp : (𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2) ≤
      𝔼 t₁ : T, 𝔼 t₂ : T, ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖ := by
    have heqC : ((𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2) : ℂ) =
        𝔼 t₁ : T, 𝔼 t₂ : T,
          η t₁ * (starRingEnd ℂ) (η t₂) * (𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)) := by
      have hof : ((𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2) : ℂ) =
          𝔼 x : Ω, ((‖𝔼 t : T, η t * F x t‖ ^ 2 : ℝ) : ℂ) := by
        simp [Finset.expect_eq_sum_div_card]
      rw [hof]
      calc
        (𝔼 x : Ω, ((‖𝔼 t : T, η t * F x t‖ ^ 2 : ℝ) : ℂ))
            = 𝔼 x : Ω, (𝔼 t₁ : T, η t₁ * F x t₁) *
                (starRingEnd ℂ) (𝔼 t₂ : T, η t₂ * F x t₂) := by
              refine Finset.expect_congr rfl fun x _ => ?_
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = 𝔼 x : Ω, 𝔼 t₁ : T, 𝔼 t₂ : T,
              (η t₁ * (starRingEnd ℂ) (η t₂)) * (F x t₁ * (starRingEnd ℂ) (F x t₂)) := by
              refine Finset.expect_congr rfl fun x _ => ?_
              rw [map_expect, Finset.expect_mul]
              refine Finset.expect_congr rfl fun t₁ _ => ?_
              rw [Finset.mul_expect]
              refine Finset.expect_congr rfl fun t₂ _ => ?_
              rw [map_mul]; ring
        _ = 𝔼 t₁ : T, 𝔼 x : Ω, 𝔼 t₂ : T,
              (η t₁ * (starRingEnd ℂ) (η t₂)) * (F x t₁ * (starRingEnd ℂ) (F x t₂)) :=
              Finset.expect_comm _ _ _
        _ = 𝔼 t₁ : T, 𝔼 t₂ : T, 𝔼 x : Ω,
              (η t₁ * (starRingEnd ℂ) (η t₂)) * (F x t₁ * (starRingEnd ℂ) (F x t₂)) :=
              Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
        _ = _ := Finset.expect_congr rfl fun t₁ _ =>
              Finset.expect_congr rfl fun t₂ _ => (Finset.mul_expect _ _ _).symm
    have hnn : 0 ≤ 𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
    have hrew : (𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2) =
        ‖𝔼 t₁ : T, 𝔼 t₂ : T,
          η t₁ * (starRingEnd ℂ) (η t₂) * (𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂))‖ := by
      have h1 : ‖Complex.ofReal (𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2)‖ =
          𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [← h1]
      congr 1
      have hpush : Complex.ofReal (𝔼 x : Ω, ‖𝔼 t : T, η t * F x t‖ ^ 2) =
          𝔼 x : Ω, ((‖𝔼 t : T, η t * F x t‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div,
          Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_pow]
      have heqC' : (𝔼 x : Ω, ((‖𝔼 t : T, η t * F x t‖ ^ 2 : ℝ) : ℂ)) =
          𝔼 t₁ : T, 𝔼 t₂ : T,
            η t₁ * (starRingEnd ℂ) (η t₂) * (𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)) := by
        simpa only [Complex.ofReal_pow] using heqC
      exact hpush.trans heqC'
    rw [hrew]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun t₁ _ => ?_)
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun t₂ _ => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hη12 : ‖η t₁‖ * ‖η t₂‖ ≤ 1 := by
      have h1 := hη_norm t₁; have h2 := hη_norm t₂
      nlinarith [norm_nonneg (η t₁), norm_nonneg (η t₂)]
    exact (mul_le_mul_of_nonneg_right hη12 (norm_nonneg _)).trans (by rw [one_mul])
  rw [hsq1]
  exact hcs.trans (mul_le_mul_of_nonneg_left hexp (Finset.expect_nonneg fun _ _ => sq_nonneg _))

/-- **Multi-Row Doubled Collision + Stepanov Assembly (with `‖·‖` Inside `𝔼 t`)**. -/
theorem doubled_row_collision_and_stepanov_abs {Ω T ιQ : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype ιQ] [Nonempty ιQ]
    (b₁ : Ω → ℂ) {B₁ : ℝ} (hb₁ : (𝔼 x : Ω, ‖b₁ x‖ ^ 2) ≤ B₁)
    (F : Ω → T → ℂ) (gDPQ : ιQ → T → ℝ) {M pL η_step : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ q t, gDPQ q t ≤ M)
    (hη0 : 0 ≤ η_step)
    (Coll : T → T → Prop) [DecidableRel Coll]
    (hpL : ∀ t₁ : T, (𝔼 t₂ : T, if Coll t₁ t₂ then (1 : ℝ) else 0) ≤ pL)
    (hcoll_bound : ∀ t₁ t₂ : T, Coll t₁ t₂ →
      ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖ ≤ gStarDP gDPQ t₂)
    (hnoncoll : ∀ t₁ t₂ : T, ¬ Coll t₁ t₂ →
      ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖ ≤ η_step) :
    (𝔼 t : T, ‖𝔼 x : Ω, b₁ x * F x t‖) ^ 2 ≤ B₁ * (M * pL + η_step) := by
  have h1 := singleRowSum_multi_row_doubling_bound b₁ F
  have hsplit := two_copy_doubling_collision_split Coll
    (fun t₁ t₂ => ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖)
  have hcol : (𝔼 t₁ : T, 𝔼 t₂ : T,
      if Coll t₁ t₂ then ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖ else 0) ≤ M * pL := by
    refine (Finset.expect_le_expect fun t₁ _ => ?_).trans (le_of_eq (Fintype.expect_const _))
    have hstep : (𝔼 t₂ : T,
        if Coll t₁ t₂ then ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖ else 0) ≤
        𝔼 t₂ : T, gStarDP gDPQ t₂ * (if Coll t₁ t₂ then (1 : ℝ) else 0) :=
      Finset.expect_le_expect fun t₂ _ => by
        split_ifs with hc
        · rw [mul_one]; exact hcoll_bound t₁ t₂ hc
        · simp
    exact hstep.trans (gStarDP_collision_expect_le gDPQ hM0 hM
      (fun t₂ => if Coll t₁ t₂ then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num) (hpL t₁))
  have hnc : (𝔼 t₁ : T, 𝔼 t₂ : T,
      if ¬ Coll t₁ t₂ then ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖ else 0) ≤ η_step := by
    refine (Finset.expect_le_expect fun t₁ _ =>
      (Finset.expect_le_expect fun t₂ _ => ?_).trans (le_of_eq (Fintype.expect_const _))).trans
      (le_of_eq (Fintype.expect_const _))
    by_cases hc : Coll t₁ t₂
    · rw [ite_eq_right (not_not.mpr hc)]; exact hη0
    · rw [ite_eq_left hc]; exact hnoncoll t₁ t₂ hc
  have hsum : (𝔼 t₁ : T, 𝔼 t₂ : T, ‖𝔼 x : Ω, F x t₁ * (starRingEnd ℂ) (F x t₂)‖) ≤
      M * pL + η_step := by linarith
  have hpL0 : 0 ≤ pL := (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num).trans
    (hpL (Classical.arbitrary T))
  exact h1.trans <| (mul_le_mul_of_nonneg_left hsum (Finset.expect_nonneg fun _ _ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hb₁ (by nlinarith))

/-- **Exact `rowA` Double-Copy Wronskian Formula (`main.tex` eq. (2.14))**:
When `E * A₀ - slope⁻¹ * J₀ * C = F_tgt`, shifting `J(t) = J₀ + E * t`, `A(t) = A₀ + slope⁻¹ * C * t`
preserves `E * A(t) - slope⁻¹ * J(t) * C = F_tgt` and yields the exact quadratic-derivative formula
with coefficient `-D * P * F_tgt` on `t'`. -/
theorem rowA_double_wronskian_formula
    (slope : Fˣ) (E J₀ A₀ C₀ D P F_tgt t : F[X])
    (hrel : E * A₀ - Polynomial.C ((slope⁻¹ : Fˣ) : F) * J₀ * C₀ = F_tgt) :
    let sc := Polynomial.C ((slope⁻¹ : Fˣ) : F)
    E * (A₀ + sc * C₀ * t) - sc * (J₀ + E * t) * C₀ = F_tgt ∧
    CartierWronskian.wronskian ((J₀ + E * t) * D) ((A₀ + sc * C₀ * t) * P) =
      CartierWronskian.wronskian (J₀ * D) (A₀ * P) +
        (CartierWronskian.wronskian (E * D) (A₀ * P) +
          sc * CartierWronskian.wronskian (J₀ * D) (C₀ * P)) * t +
        sc * CartierWronskian.wronskian (E * D) (C₀ * P) * t ^ 2 -
        D * P * F_tgt * t.derivative := by
  dsimp only
  set sc := Polynomial.C ((slope⁻¹ : Fˣ) : F)
  have hsc' : sc.derivative = 0 := derivative_C
  constructor
  · linear_combination hrel
  · simp only [CartierWronskian.wronskian, derivative_mul, derivative_add, hsc', zero_mul, zero_add]
    rw [← hrel]; ring

/-- **Exact `CharP F 3` Wronskian Factorization Identity**:
`W(J * D * P², A) = P * W(J * D, A * P)` (because `-2 = 1` in characteristic 3!). -/
private lemma modByMonic_add_mul_eq {a b d : F[X]} (hd : d.Monic) (ha : a.degree < d.degree) :
    (a + d * b) %ₘ d = a := by
  rw [add_modByMonic, mul_modByMonic, modByMonic_self, zero_mul, zero_modByMonic, add_zero]
  · rw [(modByMonic_eq_self_iff hd).mpr ha]
  · exact hd

theorem rowA_wronskian_char3_mul_P [CharP F 3] (J D P A : F[X]) :
    CartierWronskian.wronskian (J * D * P ^ 2) A =
      P * CartierWronskian.wronskian (J * D) (A * P) := by
  have h3 : (3 : F[X]) = 0 := by
    have : (3 : F) = 0 := CharP.cast_eq_zero F 3
    rw [← map_ofNat Polynomial.C 3, this, map_zero]
  simp only [CartierWronskian.wronskian, derivative_mul, derivative_pow, Nat.cast_ofNat]
  rw [show (Polynomial.C (2 : F) : F[X]) = (2 : F[X]) from map_ofNat Polynomial.C 2]
  linear_combination -(J * D * P * P.derivative * A) * h3

/-- Clean exact `CharP F 3` relation with `sc` (`slope⁻¹`) accounted for precisely:
`E² * W(J*D, A*P) - sc * J² * W(E*D, C₀*P) = W(E*J*D, F_tgt*P)` when `E*A - sc*J*C₀ = F_tgt`. -/
theorem rowA_wronskian_diff_identity
    (sc : F[X]) (hsc' : sc.derivative = 0)
    (E J A C₀ D P F_tgt : F[X])
    (hrel : E * A - sc * J * C₀ = F_tgt) :
    E ^ 2 * CartierWronskian.wronskian (J * D) (A * P) -
      sc * J ^ 2 * CartierWronskian.wronskian (E * D) (C₀ * P) =
      CartierWronskian.wronskian (E * J * D) (F_tgt * P) := by
  rw [← hrel]
  simp only [CartierWronskian.wronskian, derivative_mul, derivative_sub, hsc', zero_mul, zero_add]
  ring

/-- **Exact Moving-Collision Density Bound mod `π_*` (`main.tex` line 461)**:
For ANY quadratic-derivative polynomial `Q(t) = c₀ + c₁ * t + c₂ * t² + c_d * t'` with
`¬ π_* ∣ c_d` (`π_*` monic irreducible), perturbing `t = t₀ + Y₁³ + X * Z₁³` (`Y₁, Z₁ ∈ V F k`)
gives `Pr[π_* ∣ Q(t)] ≤ 2 / q^(min k π_*.natDegree)`! -/
theorem rowA_moving_collision_prob_le [Fintype F] [CharP F 3]
    {π : F[X]} (hπm : π.Monic) (hπi : Irreducible π)
    (c₀ c₁ c₂ cd t₀ : F[X]) (hcd : ¬ π ∣ cd) (k : ℕ) :
    let Q (t : F[X]) := c₀ + c₁ * t + c₂ * t ^ 2 + cd * t.derivative
    let m := min k π.natDegree
    (𝔼 p : V F k × V F k,
      if π ∣ Q (t₀ + p.1.1 ^ 3 + Polynomial.X * p.2.1 ^ 3) then (1 : ℝ) else 0) ≤
      2 / (Fintype.card F : ℝ) ^ m := by
  dsimp only
  let Q (t : F[X]) := c₀ + c₁ * t + c₂ * t ^ 2 + cd * t.derivative
  let m := min k π.natDegree
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hd_cube : ∀ r : F[X], (r ^ 3).derivative = 0 := fun r => by
    rw [derivative_pow]
    have h3 : (Polynomial.C (3 : F) : F[X]) = 0 := by
      rw [show (3 : F) = 0 from CharP.cast_eq_zero F 3, map_zero]
    simp [h3]
  -- Evaluate `Q (t₀ + Y³ + X * Z³)` explicitly in char 3!
  have hQ_eval : ∀ Y Z : F[X],
      Q (t₀ + Y ^ 3 + Polynomial.X * Z ^ 3) =
        c₂ * (Y ^ 3) ^ 2 +
          (c₁ + 2 * c₂ * (t₀ + Polynomial.X * Z ^ 3)) * Y ^ 3 +
          (Q (t₀ + Polynomial.X * Z ^ 3)) := by
    intro Y Z
    dsimp only [Q]
    rw [derivative_add, derivative_add, hd_cube Y, derivative_mul, derivative_X, hd_cube Z,
      derivative_add, derivative_mul, derivative_X, hd_cube Z]
    ring
  let _ : Fact (Irreducible π) := ⟨hπi⟩
  let φ : F[X] →+* AdjoinRoot π := AdjoinRoot.mk π
  have hker : ∀ f : F[X], φ f = 0 ↔ π ∣ f := fun f => AdjoinRoot.mk_eq_zero
  -- Helper: injectivity of `y ↦ (y %ₘ π)^3` on `V F m` (since `char 3` Frobenius is injective!).
  have hfrob_inj : Function.Injective (fun y : V F m => φ (y.1 ^ 3)) := by
    intro y₁ y₂ he
    have hd : π ∣ y₁.1 ^ 3 - y₂.1 ^ 3 := by
      rw [← hker, map_sub]; exact sub_eq_zero.mpr he
    have hsub3 : (y₁.1 - y₂.1) ^ 3 = y₁.1 ^ 3 - y₂.1 ^ 3 := by
      have h3 : (3 : F[X]) = 0 := by
        have : (3 : F) = 0 := CharP.cast_eq_zero F 3
        rw [← map_ofNat Polynomial.C 3, this, map_zero]
      linear_combination -(y₁.1 ^ 2 * y₂.1 - y₁.1 * y₂.1 ^ 2) * h3
    rw [← hsub3] at hd
    have hdy : π ∣ y₁.1 - y₂.1 := (irreducible_iff_prime.mp hπi).dvd_of_dvd_pow hd
    have hdeg : (y₁.1 - y₂.1).degree < π.degree := by
      have hsub := (V F m).sub_mem y₁.2 y₂.2
      exact (Polynomial.mem_degreeLT.mp hsub).trans_le (by
        rw [degree_eq_natDegree hπm.ne_zero]; exact_mod_cast (min_le_right k π.natDegree))
    have h0 : y₁.1 - y₂.1 = 0 := by
      by_contra hne
      exact (not_le_of_gt hdeg) (degree_le_of_dvd hdy hne)
    exact Subtype.ext (sub_eq_zero.mp h0)
  -- Helper: count `u ∈ V F k` hitting a set of at most `r` values of `φ (u^3)`.
  have hcount_box : ∀ (S : Finset (AdjoinRoot π)),
      (𝔼 u : V F k, if φ (u.1 ^ 3) ∈ S then (1 : ℝ) else 0) ≤ (S.card : ℝ) / q ^ m := by
    intro S
    have hm_le : m ≤ k := min_le_left k π.natDegree
    let split : V F m × V F (k - m) ≃ V F k :=
      Equiv.ofBijective
        (fun p => ⟨p.1.1 + Polynomial.X ^ m * p.2.1, (V F k).add_mem
          (Polynomial.mem_degreeLT.mpr ((Polynomial.mem_degreeLT.mp p.1.2).trans_le (by exact_mod_cast hm_le)))
          (Polynomial.mem_degreeLT.mpr <| by
            by_cases h0 : p.2.1 = 0
            · simp [h0]
            · have hlt := (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp p.2.2)
              have hmul : (Polynomial.X ^ m * p.2.1).natDegree < k := by
                rw [natDegree_mul (pow_ne_zero m X_ne_zero) h0, natDegree_X_pow]; omega
              exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul))⟩)
        ⟨fun p₁ p₂ he => by
            have hv : p₁.1.1 + X ^ m * p₁.2.1 = p₂.1.1 + X ^ m * p₂.2.1 := congrArg Subtype.val he
            have hmod : p₁.1.1 = p₂.1.1 := by
              have h1 : (p₁.1.1 + X ^ m * p₁.2.1) %ₘ X ^ m = p₁.1.1 :=
                modByMonic_add_mul_eq (monic_X_pow m) (by rw [degree_X_pow]; exact Polynomial.mem_degreeLT.mp p₁.1.2)
              have h2 : (p₂.1.1 + X ^ m * p₂.2.1) %ₘ X ^ m = p₂.1.1 :=
                modByMonic_add_mul_eq (monic_X_pow m) (by rw [degree_X_pow]; exact Polynomial.mem_degreeLT.mp p₂.1.2)
              rw [← h1, hv, h2]
            refine Prod.ext (Subtype.ext hmod) (Subtype.ext ?_)
            exact mul_left_cancel₀ (pow_ne_zero m X_ne_zero) (by linear_combination hv - hmod),
         fun u => by
            let lo := u.1 %ₘ X ^ m
            let hi := u.1 /ₘ X ^ m
            have hlo : lo ∈ V F m := Polynomial.mem_degreeLT.mpr <| by
              simpa [degree_X_pow] using degree_modByMonic_lt u.1 (monic_X_pow m)
            have hhi : hi ∈ V F (k - m) := Polynomial.mem_degreeLT.mpr <| by
              by_cases h0 : hi = 0
              · simp [h0]
              · have hne : u.1 ≠ 0 := fun hu => h0 (by simp [hi, hu])
                have hlt := (natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp u.2)
                have hdiv : u.1 = X ^ m * hi + lo := (modByMonic_add_div u.1 (X ^ m)).symm.trans (by ring)
                have hdeg_hi : hi.natDegree < k - m := by
                  have hlo_lt : lo.degree < (X ^ m * hi).degree := by
                    have hlo_m : lo.degree < (m : WithBot ℕ) := Polynomial.mem_degreeLT.mp hlo
                    have hge : (m : WithBot ℕ) ≤ (X ^ m * hi).degree := by
                      rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero m X_ne_zero) h0),
                        natDegree_mul (pow_ne_zero m X_ne_zero) h0, natDegree_X_pow]
                      exact_mod_cast Nat.le_add_right m hi.natDegree
                    exact hlo_m.trans_le hge
                  have hd_eq : u.1.degree = (X ^ m * hi).degree := by
                    rw [hdiv, degree_add_eq_left_of_degree_lt hlo_lt]
                  have h1 : (X ^ m * hi).natDegree = u.1.natDegree :=
                    natDegree_eq_of_degree_eq hd_eq.symm
                  rw [natDegree_mul (pow_ne_zero m X_ne_zero) h0, natDegree_X_pow] at h1; omega
                exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg_hi)
            exact ⟨(⟨lo, hlo⟩, ⟨hi, hhi⟩), Subtype.ext (by
              change lo + X ^ m * hi = u.1
              have := modByMonic_add_div u.1 (X ^ m)
              linear_combination this)⟩⟩
    rw [Fintype.expect_eq_sum_div_card]
    have hsum_eq : (∑ u : V F k, if φ (u.1 ^ 3) ∈ S then (1 : ℝ) else 0) =
        ∑ v : V F (k - m), ∑ y : V F m, if φ ((y.1 + X ^ m * v.1) ^ 3) ∈ S then (1 : ℝ) else 0 := by
      rw [← Equiv.sum_comp split, Fintype.sum_prod_type_right]
      rfl
    have hinner : ∀ v : V F (k - m),
        (∑ y : V F m, if φ ((y.1 + X ^ m * v.1) ^ 3) ∈ S then (1 : ℝ) else 0) ≤ (S.card : ℝ) := by
      intro v
      have hcard : ((Finset.univ : Finset (V F m)).filter
          fun y => φ ((y.1 + X ^ m * v.1) ^ 3) ∈ S).card ≤ S.card := by
        have hinj : Function.Injective (fun y : V F m => φ ((y.1 + X ^ m * v.1) ^ 3)) := by
          intro y₁ y₂ he
          dsimp only at he
          apply hfrob_inj
          have hadd : ∀ y : V F m, φ ((y.1 + X ^ m * v.1) ^ 3) = φ (y.1 ^ 3) + φ ((X ^ m * v.1) ^ 3) := by
            intro y
            have h3 : (3 : F[X]) = 0 := by
              have : (3 : F) = 0 := CharP.cast_eq_zero F 3
              rw [← map_ofNat Polynomial.C 3, this, map_zero]
            have hbin : (y.1 + X ^ m * v.1) ^ 3 = y.1 ^ 3 + (X ^ m * v.1) ^ 3 := by
              linear_combination (y.1 ^ 2 * (X ^ m * v.1) + y.1 * (X ^ m * v.1) ^ 2) * h3
            rw [hbin, map_add]
          rw [hadd, hadd] at he
          exact add_right_cancel he
        exact Finset.card_le_card_of_injOn (fun y => φ ((y.1 + X ^ m * v.1) ^ 3))
          (fun y hy => (Finset.mem_filter.mp hy).2) (fun _ _ _ _ h => hinj h)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    rw [hsum_eq, card_V, Nat.cast_pow]
    have hsum_le : (∑ v : V F (k - m),
        ∑ y : V F m, if φ ((y.1 + X ^ m * v.1) ^ 3) ∈ S then (1 : ℝ) else 0) ≤
        q ^ (k - m) * (S.card : ℝ) := by
      refine (Finset.sum_le_sum fun v _ => hinner v).trans ?_
      rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul, Nat.cast_pow]
    refine (div_le_div_of_nonneg_right hsum_le (pow_nonneg hqpos.le k)).trans ?_
    have hqk : q ^ k = q ^ (k - m) * q ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    rw [hqk, mul_div_mul_left _ _ (pow_pos hqpos (k - m)).ne']
  -- Split on whether `φ c₂ = 0`.
  have hsw1 : ∀ g : V F k → V F k → ℝ,
      (𝔼 p : V F k × V F k, g p.1 p.2) = 𝔼 y : V F k, 𝔼 z : V F k, g y z := fun g => by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_div, div_div]
  have hsw2 : ∀ g : V F k → V F k → ℝ,
      (𝔼 p : V F k × V F k, g p.1 p.2) = 𝔼 z : V F k, 𝔼 y : V F k, g y z := fun g =>
    (hsw1 g).trans (Finset.expect_comm _ _ _)
  by_cases hc2 : φ c₂ = 0
  · -- Linear case: `c₂ ≡ 0 mod π`, so `Q(t₀ + Y³ + X Z³) ≡ (c₁ - cd * Z³) ...` wait, `+ cd * Z³`!
    have hrew : ∀ Y Z : F[X],
        φ (Q (t₀ + Y ^ 3 + X * Z ^ 3)) =
          φ c₁ * φ (Y ^ 3) + (φ c₁ * φ X + φ cd) * φ (Z ^ 3) + φ (Q t₀) := by
      intro Y Z
      rw [hQ_eval Y Z]
      dsimp only [Q]
      rw [derivative_add, derivative_mul, derivative_X, hd_cube Z]
      simp only [map_add, map_mul, hc2, zero_mul, zero_add, mul_zero, add_zero, one_mul]
      ring
    by_cases hc1 : φ c₁ = 0
    · -- Then `φ (c₁ * X + cd) = φ cd ≠ 0`, so `φ (Z³)` has at most 1 solution!
      have hcd_ne : φ cd ≠ 0 := fun h => hcd ((hker cd).mp h)
      let S : Finset (AdjoinRoot π) := {-(φ (Q t₀) * (φ cd)⁻¹)}
      rw [hsw1 (fun y z => if π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3) then (1 : ℝ) else 0)]
      refine (Finset.expect_le_expect fun y _ => ?_).trans (le_of_eq (Fintype.expect_const _))
      have hle : (𝔼 z : V F k, if π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3) then (1 : ℝ) else 0) ≤
          𝔼 z : V F k, if φ (z.1 ^ 3) ∈ S then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun z _ => by
          by_cases hd : π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3)
          · have hz0 : φ (Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3)) = 0 := (hker _).mpr hd
            rw [hrew, hc1, zero_mul, zero_add, zero_mul, zero_add] at hz0
            have hsol : φ (z.1 ^ 3) = -(φ (Q t₀) * (φ cd)⁻¹) := by
              have h1 : φ cd * φ (z.1 ^ 3) = -φ (Q t₀) := eq_neg_of_add_eq_zero_left hz0
              have := congrArg (fun a => (φ cd)⁻¹ * a) h1
              simp only [← mul_assoc, inv_mul_cancel₀ hcd_ne, one_mul] at this
              rw [this]; ring
            simp [hd, S, hsol]
          · rw [ite_eq_right hd]; split_ifs <;> norm_num
      exact hle.trans <| (hcount_box S).trans (by
        simp only [S, Finset.card_singleton, Nat.cast_one]
        exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hqpos.le m))
    · -- `φ c₁ ≠ 0`: for every fixed `Z`, `φ (Y³)` has at most 1 solution!
      rw [hsw2 (fun y z => if π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3) then (1 : ℝ) else 0)]
      refine (Finset.expect_le_expect fun z _ => ?_).trans (le_of_eq (Fintype.expect_const _))
      let rhs := -(((φ c₁ * φ X + φ cd) * φ (z.1 ^ 3) + φ (Q t₀)) * (φ c₁)⁻¹)
      let S : Finset (AdjoinRoot π) := {rhs}
      have hle : (𝔼 y : V F k, if π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3) then (1 : ℝ) else 0) ≤
          𝔼 y : V F k, if φ (y.1 ^ 3) ∈ S then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun y _ => by
          by_cases hd : π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3)
          · have hz0 : φ (Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3)) = 0 := (hker _).mpr hd
            rw [hrew] at hz0
            have hsol : φ (y.1 ^ 3) = rhs := by
              have h1 : φ c₁ * φ (y.1 ^ 3) = -((φ c₁ * φ X + φ cd) * φ (z.1 ^ 3) + φ (Q t₀)) := by
                linear_combination hz0
              have := congrArg (fun a => (φ c₁)⁻¹ * a) h1
              simp only [← mul_assoc, inv_mul_cancel₀ hc1, one_mul] at this
              rw [this]; dsimp only [rhs]; ring
            simp [hd, S, hsol]
          · rw [ite_eq_right hd]; split_ifs <;> norm_num
      exact hle.trans <| (hcount_box S).trans (by
        simp only [S, Finset.card_singleton, Nat.cast_one]
        exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hqpos.le m))
  · -- Quadratic case: `φ c₂ ≠ 0`, for every fixed `Z`, `φ (Y³)` satisfies a degree-2 polynomial in a field!
    rw [hsw2 (fun y z => if π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3) then (1 : ℝ) else 0)]
    refine (Finset.expect_le_expect fun z _ => ?_).trans (le_of_eq (Fintype.expect_const _))
    let a : AdjoinRoot π := φ c₂
    let b : AdjoinRoot π := φ (c₁ + 2 * c₂ * (t₀ + X * z.1 ^ 3))
    let c : AdjoinRoot π := φ (Q (t₀ + X * z.1 ^ 3))
    let poly : (AdjoinRoot π)[X] := C a * X ^ 2 + C b * X + C c
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hc2' : poly.coeff 2 = a := by simp [poly, coeff_C_mul, coeff_X_pow]
      rw [h0, coeff_zero] at hc2'; exact hc2 hc2'.symm
    have hpoly_deg : poly.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp [natDegree_X])
    let S : Finset (AdjoinRoot π) := poly.roots.toFinset
    have hScard : S.card ≤ 2 :=
      (Multiset.toFinset_card_le poly.roots).trans ((card_roots' poly).trans hpoly_deg)
    have hle : (𝔼 y : V F k, if π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3) then (1 : ℝ) else 0) ≤
        𝔼 y : V F k, if φ (y.1 ^ 3) ∈ S then (1 : ℝ) else 0 :=
      Finset.expect_le_expect fun y _ => by
        by_cases hd : π ∣ Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3)
        · have hz0 : φ (Q (t₀ + y.1 ^ 3 + X * z.1 ^ 3)) = 0 := (hker _).mpr hd
          rw [hQ_eval y.1 z.1] at hz0
          have heval : poly.eval (φ (y.1 ^ 3)) = 0 := by
            simp only [poly, eval_add, eval_mul, eval_C, eval_pow, eval_X, a, b, c]
            simpa only [map_add, map_mul, map_pow] using hz0
          have hmem : φ (y.1 ^ 3) ∈ S :=
            Multiset.mem_toFinset.mpr ((mem_roots hpoly_ne).mpr heval)
          rw [ite_eq_left hd, ite_eq_left hmem]
        · rw [ite_eq_right hd]; split_ifs <;> norm_num
    exact hle.trans <| (hcount_box S).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hScard) (pow_nonneg hqpos.le m))

/-- **Short-Class Fourier `L¹` Norm Bound (Independent of `n`!)**:
For any function `a : V F m → ℝ` bounded by `|a x| ≤ A_max` and constant on short classes
determined by `(x %ₘ I, top h₀ digits)` (`I.Monic`, `I.natDegree + h₀ ≤ m`), its Fourier
expansion is supported on at most `q^(deg I + h₀)` characters, and its Fourier `L¹` norm satisfies
`∑ ψ, ‖fourier a ψ‖ ≤ q^(deg I + h₀) * A_max` (independent of `m`!). -/
theorem short_class_fourier_L1_bound [Fintype F] {m h₀ : ℕ} {I : F[X]}
    (hI : I.Monic) (hfit : I.natDegree + h₀ ≤ m)
    (a : V F m → ℝ) {A_max : ℝ} (hA0 : 0 ≤ A_max) (hA : ∀ x, |a x| ≤ A_max)
    (hconst : ∀ x y : V F m,
      I ∣ x.1 - y.1 →
      (∀ k : ℕ, m - h₀ ≤ k → k < m → x.1.coeff k = y.1.coeff k) →
      a x = a y) :
    let K : AddSubgroup (V F m) :=
      { carrier := {z : V F m | I ∣ z.1 ∧ ∀ k : ℕ, m - h₀ ≤ k → k < m → z.1.coeff k = 0}
        zero_mem' := ⟨dvd_zero _, fun _ _ _ => coeff_zero _⟩
        add_mem' := fun {x y} hx hy => ⟨dvd_add hx.1 hy.1, fun k h1 h2 => by
          change (x.1 + y.1).coeff k = 0
          rw [coeff_add, hx.2 k h1 h2, hy.2 k h1 h2, add_zero]⟩
        neg_mem' := fun {x} hx => ⟨dvd_neg.mpr hx.1, fun k h1 h2 => by
          change (-x.1).coeff k = 0
          rw [coeff_neg, hx.2 k h1 h2, neg_zero]⟩ }
    ∃ S : Finset (AddChar (V F m) ℂ),
      S.card ≤ (Fintype.card F) ^ (I.natDegree + h₀) ∧
      (∀ ψ ∈ S, ∀ z ∈ K, ψ z = 1) ∧
      (∀ x : V F m, (a x : ℂ) = ∑ ψ ∈ S, SignedFourierProjection.fourier (fun u => (a u : ℂ)) ψ * ψ x) ∧
      (∑ ψ ∈ S, ‖SignedFourierProjection.fourier (fun u => (a u : ℂ)) ψ‖) ≤
        ((Fintype.card F) ^ (I.natDegree + h₀) : ℝ) * A_max := by
  dsimp only
  let K : AddSubgroup (V F m) :=
    { carrier := {z : V F m | I ∣ z.1 ∧ ∀ k : ℕ, m - h₀ ≤ k → k < m → z.1.coeff k = 0}
      zero_mem' := ⟨dvd_zero _, fun _ _ _ => coeff_zero _⟩
      add_mem' := fun {x y} hx hy => ⟨dvd_add hx.1 hy.1, fun k h1 h2 => by
        change (x.1 + y.1).coeff k = 0
        rw [coeff_add, hx.2 k h1 h2, hy.2 k h1 h2, add_zero]⟩
      neg_mem' := fun {x} hx => ⟨dvd_neg.mpr hx.1, fun k h1 h2 => by
        change (-x.1).coeff k = 0
        rw [coeff_neg, hx.2 k h1 h2, neg_zero]⟩ }
  let S : Finset (AddChar (V F m) ℂ) := Finset.univ.filter fun ψ => ∀ z ∈ K, ψ z = 1
  -- Short-class map into `V F (deg I) × (Fin h₀ → F)` has image size `≤ q^(deg I + h₀)`.
  let π : V F m → V F I.natDegree × (Fin h₀ → F) := fun x =>
    (⟨x.1 %ₘ I, Polynomial.mem_degreeLT.mpr <|
        (degree_modByMonic_lt x.1 hI).trans_eq (degree_eq_natDegree hI.ne_zero)⟩,
     fun j => x.1.coeff (m - h₀ + j.val))
  have hker_eq : ∀ x y : V F m, π x = π y → x - y ∈ K := by
    intro x y he
    have h1 : x.1 %ₘ I = y.1 %ₘ I := congrArg (fun p => p.1.1) he
    have h2 : ∀ j : Fin h₀, x.1.coeff (m - h₀ + j.val) = y.1.coeff (m - h₀ + j.val) :=
      fun j => congrFun (congrArg Prod.snd he) j
    refine ⟨?_, ?_⟩
    · have hx := dvd_modByMonic_sub x.1 I
      have hy := dvd_modByMonic_sub y.1 I
      have : x.1 - y.1 = (y.1 %ₘ I - y.1) - (x.1 %ₘ I - x.1) := by rw [h1]; ring
      change I ∣ x.1 - y.1; rw [this]; exact dvd_sub hy hx
    · intro k hk1 hk2
      have hj : k - (m - h₀) < h₀ := by omega
      have hhe := h2 ⟨k - (m - h₀), hj⟩
      simp only [Nat.add_sub_of_le hk1] at hhe
      change (x.1 - y.1).coeff k = 0; rw [coeff_sub, hhe, sub_self]
  -- Count `|S| ≤ |V F m ⧸ K| ≤ |V F (deg I) × (Fin h₀ → F)| = q^(deg I + h₀)`.
  have hQcard : Fintype.card (V F m ⧸ K) ≤ (Fintype.card F) ^ (I.natDegree + h₀) := by
    let fQ : V F m ⧸ K → V F I.natDegree × (Fin h₀ → F) :=
      Quotient.lift π fun x y hxy => by
        have hmem : -x + y ∈ K := QuotientAddGroup.leftRel_apply.mp hxy
        refine Prod.ext (Subtype.ext ?_) (funext fun j => ?_)
        · change x.1 %ₘ I = y.1 %ₘ I
          have hd : I ∣ y.1 - x.1 := by simpa [sub_eq_add_neg, add_comm] using hmem.1
          obtain ⟨q, hq⟩ := hd
          have hy : y.1 = x.1 + I * q := by linear_combination hq
          have hx_deg : (x.1 %ₘ I).degree < I.degree := degree_modByMonic_lt x.1 hI
          have hxr : I ∣ x.1 - x.1 %ₘ I := by simpa using dvd_neg.mpr (dvd_modByMonic_sub x.1 I)
          obtain ⟨q0, hq0⟩ := hxr
          have hy' : y.1 = x.1 %ₘ I + I * (q0 + q) := by linear_combination hy + hq0
          rw [hy', modByMonic_add_mul_eq hI hx_deg]
        · have hj1 : m - h₀ ≤ m - h₀ + j.val := Nat.le_add_right _ _
          have hj2 : m - h₀ + j.val < m := by have := j.isLt; omega
          have hc := hmem.2 (m - h₀ + j.val) hj1 hj2
          change (-x.1 + y.1).coeff (m - h₀ + j.val) = 0 at hc
          rw [coeff_add, coeff_neg] at hc
          exact (eq_of_sub_eq_zero (by linear_combination hc)).symm
    have hfinj : Function.Injective fQ := by
      intro a b he
      refine Quotient.inductionOn₂ a b (fun x y hxy => QuotientAddGroup.eq.mpr ?_) he
      have hmem := hker_eq y x hxy.symm
      simpa [sub_eq_add_neg, add_comm] using hmem
    have hcard_cod : Fintype.card (V F I.natDegree × (Fin h₀ → F)) =
        (Fintype.card F) ^ (I.natDegree + h₀) := by
      rw [Fintype.card_prod, card_V, Fintype.card_fun, Fintype.card_fin, pow_add]
    exact (Fintype.card_le_of_injective fQ hfinj).trans_eq hcard_cod
  -- Bound `|S| ≤ |V F m ⧸ K| ≤ q^(deg I + h₀)` directly via Parseval on `1_K`!
  have hScard : S.card ≤ (Fintype.card F) ^ (I.natDegree + h₀) := by
    let indK : V F m → ℂ := fun x => if x ∈ K then 1 else 0
    have hK_card_pos : 0 < (Finset.univ.filter fun x : V F m => x ∈ K).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩⟩
    have hG_pos : (0 : ℝ) < (Fintype.card (V F m) : ℝ) := by exact_mod_cast Fintype.card_pos (α := V F m)
    have hK_pos : (0 : ℝ) < ((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) := by
      exact_mod_cast hK_card_pos
    have hnorm_one : ∀ (ψ : AddChar (V F m) ℂ) (x : V F m), ‖ψ x‖ = 1 := fun ψ x => by
      have hnsmul : ∀ (r : ℕ), ψ (r • x) = ψ x ^ r := fun r => by
        induction r with
        | zero => simp [ψ.map_zero_eq_one]
        | succ r ih => rw [succ_nsmul, ψ.map_add_eq_mul, ih, pow_succ]
      have hpow : ψ x ^ Fintype.card (V F m) = 1 := by
        rw [← hnsmul, card_nsmul_eq_zero, ψ.map_zero_eq_one]
      have hnp : ‖ψ x‖ ^ Fintype.card (V F m) = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_pos (α := V F m)).ne').mp hnp
    have hf_in : ∀ ψ ∈ S, SignedFourierProjection.fourier indK ψ =
        ((Finset.univ.filter fun x : V F m => x ∈ K).card : ℂ) / (Fintype.card (V F m) : ℂ) := by
      intro ψ hψ
      unfold SignedFourierProjection.fourier
      rw [Finset.expect_eq_sum_div_card]
      congr 1
      have hsum : (∑ x : V F m, indK x * (starRingEnd ℂ) (ψ x)) =
          ∑ x ∈ Finset.univ.filter (fun x : V F m => x ∈ K), (1 : ℂ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [indK]
        split_ifs with hx
        · rw [(Finset.mem_filter.mp hψ).2 x hx, map_one, mul_one]
        · rw [zero_mul]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpars := fourier_parseval indK
    have hLHS : (∑ ψ ∈ S, ‖SignedFourierProjection.fourier indK ψ‖ ^ 2) =
        (S.card : ℝ) * (((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) /
          (Fintype.card (V F m) : ℝ)) ^ 2 := by
      calc
        _ = ∑ _ψ ∈ S, (((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) /
              (Fintype.card (V F m) : ℝ)) ^ 2 := Finset.sum_congr rfl fun ψ hψ => by
                rw [hf_in ψ hψ, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hRHS : (𝔼 x : V F m, ‖indK x‖ ^ 2) =
        ((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) / (Fintype.card (V F m) : ℝ) := by
      rw [Finset.expect_eq_sum_div_card]
      congr 1
      have hsum : (∑ x : V F m, ‖indK x‖ ^ 2) = ∑ x : V F m, if x ∈ K then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun x _ => by dsimp only [indK]; split_ifs <;> simp
      rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle_p : (S.card : ℝ) * (((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) /
        (Fintype.card (V F m) : ℝ)) ^ 2 ≤
        ((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) / (Fintype.card (V F m) : ℝ) := by
      rw [← hLHS, ← hRHS, ← hpars]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    have hdiv_pos : 0 < ((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) /
        (Fintype.card (V F m) : ℝ) := div_pos hK_pos hG_pos
    have hS_le_idx : (S.card : ℝ) * ((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) ≤
        (Fintype.card (V F m) : ℝ) := by
      have h1 : (S.card : ℝ) * (((Finset.univ.filter fun x : V F m => x ∈ K).card : ℝ) /
          (Fintype.card (V F m) : ℝ)) ≤ 1 := by
        nlinarith [hle_p, hdiv_pos]
      rwa [← mul_div_assoc, div_le_one hG_pos] at h1
    have hS_le_nat : S.card * Fintype.card K ≤ Fintype.card (V F m) := by
      have hc : (Finset.univ.filter fun x : V F m => x ∈ K).card = Fintype.card K := by
        rw [Fintype.card_subtype]
      rw [hc] at hS_le_idx
      exact_mod_cast hS_le_idx
    have hlag : Fintype.card (V F m) = Fintype.card (V F m ⧸ K) * Fintype.card K := by
      have h1 := AddSubgroup.index_mul_card K
      have h2 : K.index = Fintype.card (V F m ⧸ K) := by
        rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [h2] at h1
      simpa only [Nat.card_eq_fintype_card] using h1.symm
    rw [hlag] at hS_le_nat
    exact (Nat.le_of_mul_le_mul_right hS_le_nat (by
      have := hK_card_pos; rw [Fintype.card_subtype]; exact this)).trans hQcard
  -- Show `fourier a ψ = 0` outside `S`!
  have hvan : ∀ ψ : AddChar (V F m) ℂ, ψ ∉ S →
      SignedFourierProjection.fourier (fun u => (a u : ℂ)) ψ = 0 := by
    intro ψ hψ
    have hne : ∃ z ∈ K, ψ z ≠ 1 := by
      by_contra hall; push Not at hall
      exact hψ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨z, hz, hψz⟩ := hne
    refine fourier_eq_zero_of_period z (fun u => (a u : ℂ)) ψ ?_ hψz
    intro x
    congr 1
    exact hconst (x + z) x (by simpa using hz.1) (fun k hk1 hk2 => by
      change (x.1 + z.1).coeff k = x.1.coeff k; rw [coeff_add, hz.2 k hk1 hk2, add_zero])
  have hinv : ∀ x : V F m, (a x : ℂ) =
      ∑ ψ ∈ S, SignedFourierProjection.fourier (fun u => (a u : ℂ)) ψ * ψ x := by
    intro x
    have h := fourier_inversion (fun u : V F m => (a u : ℂ)) x
    rw [← h]
    refine (Finset.sum_subset (Finset.subset_univ S) fun ψ _ hψ => ?_).symm
    rw [hvan ψ hψ, zero_mul]
  have hL1 : (∑ ψ ∈ S, ‖SignedFourierProjection.fourier (fun u => (a u : ℂ)) ψ‖) ≤
      ((Fintype.card F) ^ (I.natDegree + h₀) : ℝ) * A_max := by
    have hnorm_one : ∀ (ψ : AddChar (V F m) ℂ) (x : V F m), ‖ψ x‖ = 1 := fun ψ x => by
      have hnsmul : ∀ (r : ℕ), ψ (r • x) = ψ x ^ r := fun r => by
        induction r with
        | zero => simp [ψ.map_zero_eq_one]
        | succ r ih => rw [succ_nsmul, ψ.map_add_eq_mul, ih, pow_succ]
      have hpow : ψ x ^ Fintype.card (V F m) = 1 := by
        rw [← hnsmul, card_nsmul_eq_zero, ψ.map_zero_eq_one]
      have hnp : ‖ψ x‖ ^ Fintype.card (V F m) = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_pos (α := V F m)).ne').mp hnp
    have hpt : ∀ ψ ∈ S, ‖SignedFourierProjection.fourier (fun u => (a u : ℂ)) ψ‖ ≤ A_max := by
      intro ψ _
      unfold SignedFourierProjection.fourier
      refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
      refine (Finset.expect_le_expect fun u _ => ?_).trans (le_of_eq (Fintype.expect_const _))
      rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, hnorm_one ψ u, mul_one]
      exact hA u
    exact (Finset.sum_le_sum hpt).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hA0
  exact ⟨S, hScard, fun ψ hψ => (Finset.mem_filter.mp hψ).2, hinv, hL1⟩

/-- **Exact Partition of `admissibleRowPairs` by `(E, r)` Class (`J = J_r + E * t`)**:
Every pair `(E, J) ∈ admissibleRowPairs F y h u₀ v₀` with `u₀ ≤ v₀` uniquely determines
`E ∈ roughAtDeg F u₀ y`, a residue `r = J %ₘ E ∈ V F u₀` coprime to `E`, and a quotient shift
`t ∈ V F (v₀ - u₀)` with `J = X ^ v₀ - (X ^ v₀ %ₘ E) + r + E * t`! -/
theorem row_class_decomposition_by_E [Fintype F] {y u₀ v₀ : ℕ} {h : F[X]} (huv : u₀ ≤ v₀)
    {E J : F[X]} (hEJ : (E, J) ∈ admissibleRowPairs F y h u₀ v₀) :
    let r := J %ₘ E
    let J_r := X ^ v₀ - (X ^ v₀ %ₘ E) + r
    E ∈ roughAtDeg F u₀ y ∧
    r ∈ V F u₀ ∧
    IsCoprime r E ∧
    ∃ t : V F (v₀ - u₀), J = J_r + E * t.1 := by
  dsimp only
  obtain ⟨hmem, hcop, _, _⟩ := Finset.mem_filter.mp hEJ
  obtain ⟨hE, hJ⟩ := Finset.mem_product.mp hmem
  have hEm : E.Monic := (mem_roughAtDeg.mp hE).1.1
  have hEdeg : E.natDegree = u₀ := (mem_roughAtDeg.mp hE).1.2
  have hJm : J.Monic := (mem_roughAtDeg.mp hJ).1.1
  have hJdeg : J.natDegree = v₀ := (mem_roughAtDeg.mp hJ).1.2
  have hr_mem : J %ₘ E ∈ V F u₀ := Polynomial.mem_degreeLT.mpr <|
    (degree_modByMonic_lt J hEm).trans_eq (by rw [degree_eq_natDegree hEm.ne_zero, hEdeg])
  have hr_cop : IsCoprime (J %ₘ E) E := by
    have hd : E ∣ J %ₘ E - J := dvd_modByMonic_sub J E
    obtain ⟨q, hq⟩ := hd
    have he : J %ₘ E = J + E * q := by linear_combination hq
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b, a - b * q, by rw [he]; linear_combination hab⟩
  have hdiff : E ∣ J - (X ^ v₀ - (X ^ v₀ %ₘ E) + J %ₘ E) := by
    have h1 : E ∣ J - J %ₘ E := by simpa using dvd_neg.mpr (dvd_modByMonic_sub J E)
    have h2 : E ∣ X ^ v₀ - X ^ v₀ %ₘ E := by simpa using dvd_neg.mpr (dvd_modByMonic_sub (X ^ v₀) E)
    convert dvd_sub h1 h2 using 1; ring
  obtain ⟨t, ht⟩ := hdiff
  have ht_mem : t ∈ V F (v₀ - u₀) := by
    rw [Polynomial.mem_degreeLT]
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hlt_v : (J - X ^ v₀).degree < (v₀ : WithBot ℕ) :=
        Polynomial.mem_degreeLT.mp ((mem_M_iff_sub_X_pow_mem_V F).mp ⟨hJm, hJdeg⟩)
      have hm1 : (X ^ v₀ %ₘ E).degree < (v₀ : WithBot ℕ) :=
        (degree_modByMonic_lt _ hEm).trans_le (by
          rw [degree_eq_natDegree hEm.ne_zero, hEdeg]; exact_mod_cast huv)
      have hm2 : (J %ₘ E).degree < (v₀ : WithBot ℕ) :=
        (Polynomial.mem_degreeLT.mp hr_mem).trans_le (by exact_mod_cast huv)
      have heq_sub : E * t = (J - X ^ v₀) + (X ^ v₀ %ₘ E) - (J %ₘ E) := by
        linear_combination -ht
      have hdeg_Et : (E * t).degree < (v₀ : WithBot ℕ) := by
        rw [heq_sub]
        exact Polynomial.mem_degreeLT.mp ((V F v₀).sub_mem
          ((V F v₀).add_mem (Polynomial.mem_degreeLT.mpr hlt_v) (Polynomial.mem_degreeLT.mpr hm1))
          (Polynomial.mem_degreeLT.mpr hm2))
      have hnat_Et : (E * t).natDegree < v₀ :=
        (natDegree_lt_iff_degree_lt (mul_ne_zero hEm.ne_zero ht0)).mpr hdeg_Et
      rw [natDegree_mul hEm.ne_zero ht0, hEdeg] at hnat_Et
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (show t.natDegree < v₀ - u₀ by omega))
  exact ⟨hE, hr_mem, hr_cop, ⟨t, ht_mem⟩, by linear_combination ht⟩

end MultiRowDoubling

/-! ## Section 2: Step (i) — Row-Pair Injectivity, `HayesWeilRHAll` Bad-Row Sparsity & Smooth Density -/

section StepIComplete

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- **Injectivity of `E ↦ (-slope⁻¹ * h) * E⁻¹ mod J` on `M_{u₀}` (`u₀ ≤ v₀`)**:
Whenever `J` is monic of degree `v₀`, `u₀ ≤ v₀`, and `h` is coprime to `J`, distinct monic
polynomials `E₁, E₂ ∈ M_{u₀}` coprime to `J` give distinct target units in `(ResidueRing J)ˣ`! -/
theorem stepI_row_target_injective (_slope : Fˣ) {J h : F[X]} (hJm : J.Monic)
    {u₀ v₀ : ℕ} (huv : u₀ ≤ v₀) (hJv : J.natDegree = v₀) (hhJ : IsCoprime J h)
    {E₁ E₂ : F[X]} (hE₁ : E₁ ∈ M F u₀) (hE₂ : E₂ ∈ M F u₀)
    (hcop₁ : IsCoprime J E₁) (hcop₂ : IsCoprime J E₂)
    (heq : bottomLabel hhJ * (bottomLabel hcop₁)⁻¹ = bottomLabel hhJ * (bottomLabel hcop₂)⁻¹) :
    E₁ = E₂ := by
  have hinv := mul_left_cancel heq
  have hEeq : bottomLabel hcop₁ = bottomLabel hcop₂ := inv_injective hinv
  have hval := congrArg (fun u : (ResidueRing J)ˣ => (u : ResidueRing J)) hEeq
  have hd : J ∣ E₁ - E₂ := by
    change Ideal.Quotient.mk (Ideal.span {J}) E₁ = Ideal.Quotient.mk (Ideal.span {J}) E₂ at hval
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hval
    exact hval
  have hsub_deg : (E₁ - E₂).degree < J.degree := by
    have h1 := (mem_M_iff_sub_X_pow_mem_V F).mp hE₁
    have h2 := (mem_M_iff_sub_X_pow_mem_V F).mp hE₂
    have hdiff : E₁ - E₂ = (E₁ - X ^ u₀) - (E₂ - X ^ u₀) := by ring
    have hmem : E₁ - E₂ ∈ V F u₀ := hdiff ▸ (V F u₀).sub_mem h1 h2
    exact (Polynomial.mem_degreeLT.mp hmem).trans_le (by
      rw [degree_eq_natDegree hJm.ne_zero, hJv]; exact_mod_cast huv)
  by_contra hne
  exact (not_le_of_gt hsub_deg) (degree_le_of_dvd hd (sub_ne_zero.mpr hne))

/-- **Unconditional Step (i) Bad-Row Sparsity Bound on Actual `admissibleRowPairs`**:
Directly wires `Char3Prop33Final.stepI_good_row_prevalence_hayes` (using `HayesWeilRHAll` +
`3 ∤ |G_J|` on squarefree `J`) and `stepI_row_target_injective` onto the actual finite set
`admissibleRowPairs F y h u₀ v₀`! -/
theorem stepI_hayes_good_row_sparsity [CharP F 3] {y u₀ v₀ aP ℓ : ℕ}
    (huv : u₀ ≤ v₀) (haP : 0 < aP) (hℓ : 0 < ℓ) (h : F[X])
    (hPne : ∀ J ∈ roughAtDeg F v₀ y, (usablePrimes J aP).Nonempty)
    (hQne : ∀ J ∈ roughAtDeg F v₀ y, (usablePrimes J ℓ).Nonempty)
    (f : ∀ J : F[X], (ResidueRing J)ˣ → ℝ)
    (hf0 : ∀ J z, 0 ≤ f J z) (hf1 : ∀ J z, f J z ≤ 1)
    {μ : ℝ} (hμ : 0 < μ)
    (hmean : ∀ (J : F[X]) (hJm : J.Monic), J ∈ roughAtDeg F v₀ y →
      let _ : Fintype (ResidueRing J) := Fintype.ofEquiv _ (residueEquivBox hJm)
      μ ≤ 𝔼 z : (ResidueRing J)ˣ, f J z)
    {M_max : ℝ} (_hM0 : 0 ≤ M_max)
    (hMle : ∀ J ∈ roughAtDeg F v₀ y,
      hayesPrimeMeanBound (Fintype.card F) J.natDegree aP (usablePrimes J aP).card *
        hayesPrimeMeanBound (Fintype.card F) J.natDegree ℓ (usablePrimes J ℓ).card ≤ M_max) :
    let badPair (p : F[X] × F[X]) : Prop :=
      ∃ (hJm : p.2.Monic) (hJh : IsCoprime p.2 h) (hJE : IsCoprime p.2 p.1),
        let _ : Fintype (ResidueRing p.2) := Fintype.ofEquiv _ (residueEquivBox hJm)
        let ν : (ResidueRing p.2)ˣ → ℝ := fun t =>
          (((usablePrimes p.2 aP).card : ℝ) * ((usablePrimes p.2 ℓ).card : ℝ))⁻¹ *
            ∑ P ∈ usablePrimes p.2 aP, ∑ Q ∈ usablePrimes p.2 ℓ,
              if ∃ (hP : IsCoprime p.2 P) (hQ : IsCoprime p.2 Q),
                  bottomLabel hP * (bottomLabel hQ)⁻¹ ^ 3 = t then (1 : ℝ) else 0
        (∑ t : (ResidueRing p.2)ˣ, ν t * f p.2 (bottomLabel hJh * (bottomLabel hJE)⁻¹ * t)) < μ / 2
    (((admissibleRowPairs F y h u₀ v₀).filter badPair).card : ℝ) /
        (Fintype.card F : ℝ) ^ (u₀ + v₀) ≤
      4 * M_max ^ 2 * (Fintype.card F : ℝ) ^ (v₀ - u₀) / μ := by
  dsimp only
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let badPair (p : F[X] × F[X]) : Prop :=
    ∃ (hJm : p.2.Monic) (hJh : IsCoprime p.2 h) (hJE : IsCoprime p.2 p.1),
      let _ : Fintype (ResidueRing p.2) := Fintype.ofEquiv _ (residueEquivBox hJm)
      let ν : (ResidueRing p.2)ˣ → ℝ := fun t =>
        (((usablePrimes p.2 aP).card : ℝ) * ((usablePrimes p.2 ℓ).card : ℝ))⁻¹ *
          ∑ P ∈ usablePrimes p.2 aP, ∑ Q ∈ usablePrimes p.2 ℓ,
            if ∃ (hP : IsCoprime p.2 P) (hQ : IsCoprime p.2 Q),
                bottomLabel hP * (bottomLabel hQ)⁻¹ ^ 3 = t then (1 : ℝ) else 0
      (∑ t : (ResidueRing p.2)ˣ, ν t * f p.2 (bottomLabel hJh * (bottomLabel hJE)⁻¹ * t)) < μ / 2
  -- Bound the fiber over each fixed `J ∈ roughAtDeg F v₀ y`!
  have hfiber : ∀ J ∈ roughAtDeg F v₀ y,
      (((admissibleRowPairs F y h u₀ v₀).filter fun p => p.2 = J ∧ badPair p).card : ℝ) ≤
        4 * M_max ^ 2 * q ^ v₀ / μ := by
    intro J hJ
    have hJm : J.Monic := (mem_roughAtDeg.mp hJ).1.1
    have hJdeg : J.natDegree = v₀ := (mem_roughAtDeg.mp hJ).1.2
    have hJsq : Squarefree J := (mem_roughAtDeg.mp hJ).2.1
    let _ : Fintype (ResidueRing J) := Fintype.ofEquiv _ (residueEquivBox hJm)
    by_cases hJh : IsCoprime J h
    · let μJ : ℝ := 𝔼 z : (ResidueRing J)ˣ, f J z
      have hμJ_ge : μ ≤ μJ := hmean J hJm hJ
      have hμJ_pos : 0 < μJ := lt_of_lt_of_le hμ hμJ_ge
      let fiberE := (admissibleRowPairs F y h u₀ v₀).filter fun p => p.2 = J ∧ badPair p
      let badU : Finset (ResidueRing J)ˣ := Finset.univ.filter fun u =>
        let ν : (ResidueRing J)ˣ → ℝ := fun t =>
          (((usablePrimes J aP).card : ℝ) * ((usablePrimes J ℓ).card : ℝ))⁻¹ *
            ∑ P ∈ usablePrimes J aP, ∑ Q ∈ usablePrimes J ℓ,
              if ∃ (hP : IsCoprime J P) (hQ : IsCoprime J Q),
                  bottomLabel hP * (bottomLabel hQ)⁻¹ ^ 3 = t then (1 : ℝ) else 0
        (∑ t : (ResidueRing J)ˣ, ν t * f J (u * t)) < μJ / 2
      have hmap_card : fiberE.card ≤ badU.card := by
        let target : (F[X] × F[X]) → (ResidueRing J)ˣ := fun p =>
          if hJE : IsCoprime J p.1 then bottomLabel hJh * (bottomLabel hJE)⁻¹ else 1
        refine Finset.card_le_card_of_injOn target ?_ ?_
        · intro p hp
          obtain ⟨hpadm, hpJ, hbad⟩ := Finset.mem_filter.mp hp
          have hcopJE : IsCoprime J p.1 := hpJ ▸ (Finset.mem_filter.mp hpadm).2.1.symm
          have hcopJ : IsCoprime p.2 p.1 := hpJ ▸ hcopJE
          dsimp only [target]
          rw [dite_eq_left hcopJE]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨_, _, _, hlt⟩ := hbad
          subst hpJ
          exact hlt.trans_le (by linarith)
        · intro p₁ hp₁ p₂ hp₂ he
          obtain ⟨h1adm, h1J, _⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨h2adm, h2J, _⟩ := Finset.mem_filter.mp hp₂
          have hcop1 : IsCoprime J p₁.1 := h1J ▸ (Finset.mem_filter.mp h1adm).2.1.symm
          have hcop2 : IsCoprime J p₂.1 := h2J ▸ (Finset.mem_filter.mp h2adm).2.1.symm
          have hE1 : p₁.1 ∈ M F u₀ := (mem_roughAtDeg.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1adm).1).1).1
          have hE2 : p₂.1 ∈ M F u₀ := (mem_roughAtDeg.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2adm).1).1).1
          dsimp only [target] at he
          rw [dite_eq_left hcop1, dite_eq_left hcop2] at he
          have hinj := stepI_row_target_injective (1 : Fˣ) hJm huv hJdeg hJh hE1 hE2 hcop1 hcop2 he
          exact Prod.ext hinj (h1J.trans h2J.symm)
      have hprev := stepI_good_row_prevalence_hayes hJm hJsq haP hℓ (hPne J hJ) (hQne J hJ)
        (f J) (hf0 J) (hf1 J) hμJ_pos Finset.univ
      have hcard_units : (Fintype.card (ResidueRing J)ˣ : ℝ) ≤ q ^ v₀ := by
        have h1 : Fintype.card (ResidueRing J)ˣ ≤ Fintype.card (ResidueRing J) :=
          Fintype.card_le_of_injective (fun u : (ResidueRing J)ˣ => (u : ResidueRing J)) (fun _ _ h => Units.ext h)
        have h2 : Fintype.card (ResidueRing J) = (Fintype.card F) ^ v₀ := by
          have hc : Fintype.card (ResidueRing J) = Fintype.card (V F J.natDegree) :=
            Fintype.card_congr (residueEquivBox hJm).symm
          rw [hc, card_V, hJdeg]
        dsimp only [q]; exact_mod_cast (h1.trans_eq h2)
      have hMJ := hMle J hJ
      have hM_nn : 0 ≤ hayesPrimeMeanBound (Fintype.card F) J.natDegree aP (usablePrimes J aP).card *
          hayesPrimeMeanBound (Fintype.card F) J.natDegree ℓ (usablePrimes J ℓ).card :=
        mul_nonneg (hayesPrimeMeanBound_nonneg _ _ _ _) (hayesPrimeMeanBound_nonneg _ _ _ _)
      calc
        (fiberE.card : ℝ)
            ≤ (badU.card : ℝ) := by exact_mod_cast hmap_card
        _ ≤ 4 * (hayesPrimeMeanBound (Fintype.card F) J.natDegree aP (usablePrimes J aP).card *
              hayesPrimeMeanBound (Fintype.card F) J.natDegree ℓ (usablePrimes J ℓ).card) ^ 2 *
              (Fintype.card (ResidueRing J)ˣ : ℝ) / μJ := hprev
        _ ≤ 4 * M_max ^ 2 * q ^ v₀ / μ := by
            have hnum : 4 * (hayesPrimeMeanBound (Fintype.card F) J.natDegree aP (usablePrimes J aP).card *
                hayesPrimeMeanBound (Fintype.card F) J.natDegree ℓ (usablePrimes J ℓ).card) ^ 2 *
                (Fintype.card (ResidueRing J)ˣ : ℝ) ≤ 4 * M_max ^ 2 * q ^ v₀ := by
              have hsq : (hayesPrimeMeanBound (Fintype.card F) J.natDegree aP (usablePrimes J aP).card *
                  hayesPrimeMeanBound (Fintype.card F) J.natDegree ℓ (usablePrimes J ℓ).card) ^ 2 ≤
                  M_max ^ 2 := pow_le_pow_left₀ hM_nn hMJ 2
              nlinarith [hcard_units, hsq, sq_nonneg M_max, pow_nonneg hqpos.le v₀]
            exact div_le_div₀ (by positivity) hnum hμ hμJ_ge
    · have hempty : ((admissibleRowPairs F y h u₀ v₀).filter fun p => p.2 = J ∧ badPair p) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hp, hpJ, _⟩
        exact hJh (hpJ ▸ (Finset.mem_filter.mp hp).2.2.2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  -- Sum over `J ∈ roughAtDeg F v₀ y` (cardinality `≤ q ^ v₀`).
  have hcard_rough : ((roughAtDeg F v₀ y).card : ℝ) ≤ q ^ v₀ := by
    have hsub : roughAtDeg F v₀ y ⊆ (Finset.univ : Finset (V F v₀)).image (fun v => X ^ v₀ + v.1) := by
      intro J hJ
      exact Finset.mem_image.mpr ⟨⟨J - X ^ v₀, (mem_M_iff_sub_X_pow_mem_V F).mp (mem_roughAtDeg.mp hJ).1⟩,
        Finset.mem_univ _, by ring⟩
    dsimp only [q]
    exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [card_V])))
  have htotal : (((admissibleRowPairs F y h u₀ v₀).filter badPair).card : ℝ) ≤
      q ^ v₀ * (4 * M_max ^ 2 * q ^ v₀ / μ) := by
    have hpart : (admissibleRowPairs F y h u₀ v₀).filter badPair =
        (roughAtDeg F v₀ y).biUnion fun J =>
          (admissibleRowPairs F y h u₀ v₀).filter fun p => p.2 = J ∧ badPair p := by
      ext p; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hp, hb⟩
        exact ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2, hp, rfl, hb⟩
      · rintro ⟨_, _, hp, _, hb⟩; exact ⟨hp, hb⟩
    rw [hpart]
    calc
      (((roughAtDeg F v₀ y).biUnion fun J =>
            (admissibleRowPairs F y h u₀ v₀).filter fun p => p.2 = J ∧ badPair p).card : ℝ)
          ≤ ∑ J ∈ roughAtDeg F v₀ y,
              (((admissibleRowPairs F y h u₀ v₀).filter fun p => p.2 = J ∧ badPair p).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _J ∈ roughAtDeg F v₀ y, (4 * M_max ^ 2 * q ^ v₀ / μ) := Finset.sum_le_sum hfiber
      _ = ((roughAtDeg F v₀ y).card : ℝ) * (4 * M_max ^ 2 * q ^ v₀ / μ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q ^ v₀ * (4 * M_max ^ 2 * q ^ v₀ / μ) :=
            mul_le_mul_of_nonneg_right hcard_rough (by positivity)
  have heq : q ^ v₀ * (4 * M_max ^ 2 * q ^ v₀ / μ) / q ^ (u₀ + v₀) =
      4 * M_max ^ 2 * q ^ (v₀ - u₀) / μ := by
    have hv_eq : v₀ = (v₀ - u₀) + u₀ := (Nat.sub_add_cancel huv).symm
    conv_lhs => rw [pow_add, hv_eq, pow_add]
    field_simp [hqpos.ne', hμ.ne']
  exact (div_le_div_of_nonneg_right htotal (pow_nonneg hqpos.le (u₀ + v₀))).trans_eq heq

/-- **Step (i) Smooth-Slot Factored Density + Lemma 3.2 Prevalence Combination**:
Combines `CartierSmoothPrimeSlots.factoredFamily_scaled_lower` with
`Char3SingleRowEngine.lemma32_smooth_cartier_prevalence` to yield simultaneously:
1. the exact factored smooth-product cardinality lower bound `(4*U)^{-|ι|} * |DegreeAllocation| * q^L`,
2. the Lemma 3.2 `L¹` deviation bound `≤ √η`, and
3. the uniform `W ≥ 1/2` prevalence lower bound `1 - q^4 / q^(2k - m) - 4η`. -/
theorem stepI_balanced_smooth_density_lower
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : F[X]} (hB : B ≠ 0) (D : ι → Finset ℕ) (R : Finset ℕ) (L U : ℕ)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ a ∈ D i, r < a)
    (hdegrees : ∀ i, ∀ a ∈ D i, 3 ≤ a ∧ a ≤ U ∧ 4 * B.natDegree ≤ (Fintype.card F) ^ a)
    {m k : ℕ} (hkm : k ≤ m) (hmk2 : m ≤ 2 * k)
    (W : TripleBox F m → ℝ) {η : ℝ}
    (hL2 : (𝔼 x : TripleBox F m,
      if ¬ IsSyzygyBad F m (m - k) x then (W x - 1) ^ 2 else 0) ≤ η) :
    (Nat.card (DegreeAllocation D R L) : ℝ) * (Fintype.card F : ℝ) ^ L ≤
      ((factoredFamily B D R L).card : ℝ) * (4 * (U : ℝ)) ^ (Fintype.card ι) ∧
    (𝔼 x : TripleBox F m, if ¬ IsSyzygyBad F m (m - k) x then |W x - 1| else 0) ≤ Real.sqrt η ∧
    1 - (Fintype.card F : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ (2 * k - m) - 4 * η ≤
      𝔼 x : TripleBox F m,
        if ¬ IsSyzygyBad F m (m - k) x ∧ (1 / 2 : ℝ) ≤ W x then (1 : ℝ) else 0 := by
  have hfac := factoredFamily_scaled_lower hB D R L U hD hR hdegrees
  have hlem := lemma32_smooth_cartier_prevalence hkm hmk2 W hL2
  exact ⟨by exact_mod_cast hfac, hlem.1, hlem.2⟩

end StepIComplete

/-! ## Section 3: Step (ii) — Low-Rank Measurability, Unconditional Hayes Prime Annihilation & Rank-Adapted Majorants `W_b` -/

section StepIIComplete

variable {F : Type*} [Field F] [Fintype F]

/-- **Step (ii) Overlapping-Span Low-Rank Measurability (`main.tex` line 439)**:
In `CharP F 3`, if `rank_{𝔽_q}(hankelMatrix ξ 1 3 S c) ≤ b` with `b < c` and
`deg (sourceShortModulus F 3 b) + 3 ≤ S`, then `ξ` vanishes on
`sourceShortModulus F 3 b * V F (S + 3 * (c - b - 1) - deg I_b)`!
In particular, every character of Hankel rank `≤ b` is constant on short classes modulo `I_b`
and top `m - (S + 3 * (c - b - 1))` digits. -/
theorem stepII_low_rank_short_class_measurable_overlap [CharP F 3]
    (ξ : F[X] →ₗ[F] F) {S c b : ℕ}
    (hr : (hankelMatrix ξ 1 3 S c).rank ≤ b) (hbc : b < c)
    (hIS : (sourceShortModulus (F := F) 3 b).natDegree + 3 ≤ S) :
    let Ib := sourceShortModulus (F := F) 3 b
    ∀ f : F[X], f.degree < (S + 3 * (c - b - 1) - Ib.natDegree : ℕ) → ξ (Ib * f) = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : PerfectRing F 3 := char3_all_perfectRing
  dsimp only
  set Ib := sourceShortModulus (F := F) 3 b
  let d0 := S - Ib.natDegree
  have hd0_ge : 3 ≤ d0 := by omega
  have hmon : ∀ k₀ : ℕ, k₀ < c - b → ∀ j : ℕ, j < d0 →
      ξ (Ib * X ^ (j + 3 * k₀)) = 0 := by
    intro k₀ hk₀ j hj
    have hwin : k₀ + b < c := by omega
    obtain ⟨u, hu, hrel⟩ := matrix_consecutive_relation (hankelMatrix ξ 1 3 S c) hr hwin
    obtain ⟨W, hW⟩ := dvd_sourceShortModulus (F := F) (p := 3)
      (relationPolynomial_ne_zero hu) (relationPolynomial_natDegree_le u)
    have hIb0 : sourceShortModulus (F := F) 3 b ≠ 0 := sourceShortModulus_ne_zero 3 b
    have hP0 : (relationPolynomial (p := 3) u) ^ 3 ≠ 0 := pow_ne_zero 3 (relationPolynomial_ne_zero hu)
    have hW0 : W ≠ 0 := fun hz => hIb0 (by rw [hW, hz, mul_zero])
    have hdIb : (sourceShortModulus (F := F) 3 b).natDegree =
        ((relationPolynomial (p := 3) u) ^ 3).natDegree + W.natDegree := by
      rw [hW, natDegree_mul hP0 hW0]
    have hW_deg : (W * X ^ j).degree < (S : WithBot ℕ) := by
      have hj' : j < S - (sourceShortModulus (F := F) 3 b).natDegree := hj
      have hdeg : (W * X ^ j).natDegree < S := by
        rw [natDegree_mul hW0 (pow_ne_zero j X_ne_zero), natDegree_X_pow]
        omega
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
    have hann := hankel_relation_annihilates_box (p := 3) ξ 1 hwin u hrel hW_deg
    have heq : 1 * X ^ (3 * k₀) * (relationPolynomial (p := 3) u) ^ 3 * (W * X ^ j) =
        sourceShortModulus (F := F) 3 b * X ^ (j + 3 * k₀) := by rw [hW, pow_add]; ring
    rwa [heq] at hann
  intro f hf
  apply box_linear_annihilates_of_monomials (w := ξ) Ib _ hf
  intro e he
  by_cases hlt : e < d0
  · simpa using hmon 0 (by omega) e hlt
  · let k₀ := min (c - b - 1) ((e - d0) / 3 + 1)
    have hk₀_lt : k₀ < c - b := by omega
    have hle_e : 3 * k₀ ≤ e := by omega
    have hj_lt : e - 3 * k₀ < d0 := by omega
    have := hmon k₀ hk₀_lt (e - 3 * k₀) hj_lt
    simpa only [Nat.sub_add_cancel hle_e] using this

/-- **Unconditional All-`𝔽_{3^a}` Hayes Baseline Prime-Chart Density Lower Bound**:
Discharges the sole prime-distribution hypothesis `hbase` of
`DoubleEmptyScaledPrimeSieve.primeChart_annihilation_le_rank_square` using
`HayesWeilRHAll.classicalHayesWeilRH_all F` and
`PrimeJetSquareRootRange.prime_chart_density_half_of_sqrt_margin`! -/
theorem stepII_hayes_primeChart_density_lower [CharP F 3]
    {I : F[X]} (hI : I.Monic) {n h a : ℕ}
    (hn : 0 < n) (D₀ : M F n) (hD : IsCoprime I D₀.1)
    (hFit : I.natDegree + h + a ≤ n / 2)
    (hCut : 2 * (2 * ((I.natDegree + h : ℕ) : ℝ) + (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) ^ a) :
    inverseUnitFactor I hI.ne_zero / (2 * (n : ℝ)) ≤
      𝔼 x : V F (n - (I.natDegree + h)), primeChartIndicator D₀.1 I x :=
  prime_chart_density_half_of_sqrt_margin hI hn D₀ hD
    ((classicalHayesWeilRH_all F).rayRadius_sqrt I hI h) hFit hCut

/-- **Unconditional `16 * (r + 1)² / q^r` Prime-Chart Annihilation Bound over ALL `𝔽_{3^a}`**:
Directly composes `stepII_hayes_primeChart_density_lower` (at `h = 0`) with
`DoubleEmptyScaledPrimeSieve.primeChart_annihilation_le_rank_square`! Zero external assumptions! -/
theorem stepII_low_rank_prime_annihilation_unconditional [CharP F 3]
    {s c d a : ℕ} (D₀ : M F d) (I : F[X]) (hI : I.Monic) (hd : 0 < d)
    (hdeg : I.natDegree + s = d) (hs : d ≤ 2 * s) (hD : IsCoprime I D₀.1)
    (hFit : I.natDegree + a ≤ d / 2)
    (hCut : 2 * (2 * (I.natDegree : ℝ) + (Fintype.card F : ℝ)) ≤ (Fintype.card F : ℝ) ^ a)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (w : F[X] →ₗ[F] F) {ε : F} (hε : ε ≠ 0) :
    (𝔼 x : V F s, if annihilatesDirection (p := 3) ψ w D₀.1 I ε c x
      then primeChartIndicator D₀.1 I x else 0) / (𝔼 x : V F s, primeChartIndicator D₀.1 I x) ≤
      16 * (((hankelMatrix w (I ^ 3) 3 s c).rank + 1 : ℕ) : ℝ) ^ 2 /
        (Fintype.card F : ℝ) ^ (hankelMatrix w (I ^ 3) 3 s c).rank := by
  have hbase0 := stepII_hayes_primeChart_density_lower (h := 0) hI hd D₀ hD
    (by simpa using hFit) (by simpa using hCut)
  have hlen : d - (I.natDegree + 0) = s := by omega
  have hbase : inverseUnitFactor I hI.ne_zero / (2 * (d : ℝ)) ≤
      𝔼 x : V F s, primeChartIndicator D₀.1 I x := by
    cases hlen; exact hbase0
  exact primeChart_annihilation_le_rank_square (p := 3) D₀ I hI.ne_zero hd (by omega) hs
    ψ hψ w hε hbase

/-- **Step (ii) Explicit Rank-Adapted Rough Majorant `W_b` (`main.tex` line 439)**:
For rank band `b`, sets `T_b := (smallPrimes y).filter (fun π => 2 * b < π.natDegree)` and
`W_b(x) := rowDyadicUpper slope h E J T_b y k_b x`. Proves ALL 3 core properties unconditionally:
1. Pointwise majorization `1_R(x) ≤ rowAvoidMask T_b x ≤ W_b x`!
2. Exact mean bound `𝔼 W_b ≤ (∏_{π ∈ smallPrimes y \ T_b} (1 - hitWeight π h)⁻¹) * exp(relativeBlockTail k_b) * modelAvoid h (smallPrimes y)`!
3. Every test subset `L` inside `W_b` consists exclusively of monic irreducibles of degree `> 2 * b`
   coprime to `E, J`, with product degree `≤ (4 * k_b + 6) * y`! -/
theorem stepII_rank_adapted_rough_majorant [CharP F 3] (hq : 3 ≤ Fintype.card F) {n : ℕ}
    (slope : Fˣ) {h E J : F[X]}
    (hh : h ∈ admissibleShift F n slope) (hEm : E.Monic) (hJm : J.Monic)
    (hcopEJ : IsCoprime E J) (hdeg : E.natDegree + J.natDegree < n)
    (y b k_b : ℕ)
    (hEy : ∀ π ∈ smallPrimes (F := F) y, IsCoprime E π)
    (hJy : ∀ π ∈ smallPrimes (F := F) y, IsCoprime J π)
    (hWidth : (4 * k_b + 6) * y ≤ n - E.natDegree - J.natDegree) :
    let m := n - E.natDegree - J.natDegree
    let T_b := (smallPrimes (F := F) y).filter fun π => 2 * b < π.natDegree
    let W_b := rowDyadicUpper slope h E J T_b y k_b
    (∀ x : V F m, rowAvoidMask slope h E J (smallPrimes (F := F) y) x ≤ W_b x) ∧
    (∀ π ∈ T_b, π.Monic ∧ Irreducible π ∧ 2 * b < π.natDegree ∧
      IsCoprime E π ∧ IsCoprime J π ∧ π.natDegree ≤ y) ∧
    (𝔼 x : V F m, W_b x) ≤
      (∏ π ∈ (smallPrimes (F := F) y) \ T_b, (1 - hitWeight π h)⁻¹) *
        Real.exp (relativeBlockTail k_b) * modelAvoid h (smallPrimes (F := F) y) := by
  dsimp only
  let m := n - E.natDegree - J.natDegree
  let T := smallPrimes (F := F) y
  let T_b := T.filter fun π => 2 * b < π.natDegree
  let W_b := rowDyadicUpper (n := n) slope h E J T_b y k_b
  have hT_mem : ∀ π ∈ T, π.Monic ∧ Irreducible π ∧ π.natDegree ≤ y := fun π hπ =>
    mem_smallPrimes.mp hπ
  have hTb_spec : ∀ π ∈ T_b, π.Monic ∧ Irreducible π ∧ 2 * b < π.natDegree ∧
      IsCoprime E π ∧ IsCoprime J π ∧ π.natDegree ≤ y := fun π hπ => by
    obtain ⟨hπT, hgt⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hm, hi, hle⟩ := hT_mem π hπT
    exact ⟨hm, hi, hgt, hEy π hπT, hJy π hπT, hle⟩
  have hsieve := stepIII_row_dyadic_upper_sieve_under_wQ (Q := 1) (D := 1) (P := 1) hq slope hh
    hEm hJm hcopEJ hdeg monic_one isCoprime_one_right isCoprime_one_right isCoprime_one_right
    T_b y k_b (fun π hπ => by
      obtain ⟨hm, hi, _, hE, hJ, hle⟩ := hTb_spec π hπ
      exact ⟨hm, hi, isCoprime_one_left, hE, hJ, hle⟩)
    (by simpa using hWidth)
  have hw1 : ∀ x : V F m,
      cubicDivWeight (1 : F[X]) (fun t => prop33Wronskian slope E 1 1 (rowBaseC F n slope h E J) t) x = 1 :=
    fun x => by simp [cubicDivWeight]
  have hmaj : ∀ x : V F m, rowAvoidMask slope h E J T x ≤ W_b x := by
    intro x
    have hmono : rowAvoidMask slope h E J T x ≤ rowAvoidMask slope h E J T_b x := by
      unfold rowAvoidMask
      by_cases h1 : ∀ π ∈ T, ¬ π ∣ rowA F n slope h E J x * rowC F n slope h E J x
      · rw [ite_eq_left h1, ite_eq_left (fun π hπ => h1 π (Finset.mem_filter.mp hπ).1)]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    exact hmono.trans (hsieve.1 x)
  -- Exact factor ratio `modelAvoid h T_b = (∏_{T \ T_b} (1 - hitWeight)⁻¹) * modelAvoid h T`.
  have hfac_pos : ∀ π ∈ T, 0 < 1 - hitWeight π h := by
    intro π hπ
    obtain ⟨_, hi, _⟩ := hT_mem π hπ
    have hle := hitWeight_le_two_thirds hi h hq
    linarith
  have hratio : modelAvoid h T_b =
      (∏ π ∈ T \ T_b, (1 - hitWeight π h)⁻¹) * modelAvoid h T := by
    have hls : ∀ π : F[X], localSurvival π h = 1 - hitWeight π h := fun π => by
      unfold hitWeight; ring
    unfold modelAvoid
    simp_rw [hls]
    have hsplit : (∏ π ∈ T, (1 - hitWeight π h)) =
        (∏ π ∈ T_b, (1 - hitWeight π h)) * (∏ π ∈ T \ T_b, (1 - hitWeight π h)) := by
      have hdisj : Disjoint T_b (T \ T_b) := disjoint_sdiff_self_right
      rw [← Finset.prod_union hdisj, Finset.union_sdiff_of_subset (Finset.filter_subset _ T)]
    have hne : (∏ π ∈ T \ T_b, (1 - hitWeight π h)) ≠ 0 :=
      (Finset.prod_pos fun π hπ => hfac_pos π (Finset.mem_sdiff.mp hπ).1).ne'
    rw [Finset.prod_inv_distrib, hsplit]
    field_simp [hne]
  have hmean : (𝔼 x : V F m, W_b x) ≤
      (∏ π ∈ T \ T_b, (1 - hitWeight π h)⁻¹) * Real.exp (relativeBlockTail k_b) * modelAvoid h T := by
    have h2 : (𝔼 x : V F m, W_b x) ≤ modelAvoid h T_b * Real.exp (relativeBlockTail k_b) := by
      have h2' := hsieve.2.1
      have heq_e : (𝔼 x : V F m, cubicDivWeight (1 : F[X])
            (fun t => prop33Wronskian slope E 1 1 (rowBaseC F n slope h E J) t) x * W_b x) =
          𝔼 x : V F m, W_b x :=
        Finset.expect_congr rfl fun x _ => by rw [hw1 x, one_mul]
      exact heq_e.symm.le.trans h2'
    calc
      (𝔼 x : V F m, W_b x) ≤ modelAvoid h T_b * Real.exp (relativeBlockTail k_b) := h2
      _ = _ := by rw [hratio]; ring
  exact ⟨hmaj, hTb_spec, hmean⟩

/-- **Exact Cross-Term Orthogonality of `rowBlockUpper` Against Rank-`b` Characters**:
Directly applies `DoubleEmptyHankelBand.source_band_test_cross_eq_zero` to any linear combination
of divisibility tests `1_{∀ π ∈ L, π ∣ rowA(x) * rowC(x)}` supported on primes `π ∈ T_b` (`deg π > 2b`),
with product degree `≤ s`! -/
theorem stepII_rank_band_test_cross_eq_zero [CharP F 3] {N s c b : ℕ}
    {J : Type*} (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀ ≠ 0)
    (B : F[X]) (hcap : B.natDegree + s + 3 * c ≤ N) (hc : 2 * b < c)
    (js : Finset J) (S : J → Finset F[X]) (coeff : J → ℝ)
    (test : J → degreeLT F N → ℝ)
    (hS : ∀ j ∈ js, ∀ P ∈ S j, P.Monic ∧ Irreducible P ∧ 2 * b < P.natDegree ∧ IsCoprime P B)
    (hshort : ∀ j ∈ js, (∏ P ∈ S j, P).natDegree ≤ s)
    (hper : ∀ j ∈ js, ∀ a : degreeLT F N, (∏ P ∈ S j, P) ∣ a.1 → ∀ x, test j (x + a) = test j x)
    (ψ χ : AddChar (degreeLT F N) ℂ) (hne : ψ ≠ χ) (w z : degreeLT F N →ₗ[F] F)
    (hw : ∀ a, ψ a = ψ₀ (w a)) (hz : ∀ a, χ a = ψ₀ (z a))
    (hwR : (boxHankelMatrix (p := 3) w B hcap).rank ≤ b)
    (hzR : (boxHankelMatrix (p := 3) z B hcap).rank ≤ b) :
    (𝔼 x : degreeLT F N, ((∑ j ∈ js, coeff j * test j x : ℝ) : ℂ) *
      ψ x * (starRingEnd ℂ) (χ x)) = 0 :=
  source_band_test_cross_eq_zero (p := 3) ψ₀ hψ₀ B hcap hc js S coeff test
    hS hshort hper ψ χ hne w z hw hz hwR hzR

/-- **Step (ii) Uniform Rank-Band Tail Decay (`DoubleEmptyLinearRoughPrecision`)**:
Combines `stepII_rank_adapted_majorant_deweight` with `exists_uniform_linear_rank_tail` to yield
a single rank threshold `j = j(q, ε)` (independent of `n` and `y`!) bounding the high-rank
`L¹` rough-conditional remainder below `ε * √R_mass`. -/
theorem stepII_linear_rank_tail_bound (hq : 3 ≤ Fintype.card F) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ (B : ℕ) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
      (indR : Ω → ℝ) (W g : ℕ → Ω → ℝ) {R_mass : ℝ},
      0 ≤ R_mass →
      (∀ x, 0 ≤ indR x) → (∀ x, indR x ≤ 1) →
      (∀ b ∈ Finset.Ico (j + 1) (B + 1), ∀ x, indR x ≤ W b x) →
      (𝔼 x : Ω, indR x) ≤ R_mass →
      (∀ b ∈ Finset.Ico (j + 1) (B + 1),
        (𝔼 x : Ω, W b x * (g b x) ^ 2) ≤ (linearRankCost F b) ^ 2) →
      (𝔼 x : Ω, indR x * |∑ b ∈ Finset.Ico (j + 1) (B + 1), g b x|) ≤ ε * Real.sqrt R_mass := by
  obtain ⟨j, hj⟩ := exists_uniform_linear_rank_tail (F := F) hq hε
  refine ⟨j, fun B Ω _ _ indR W g R_mass hR0 hind0 hind1 hW hR hτ => ?_⟩
  have hdw := stepII_rank_adapted_majorant_deweight (Finset.Ico (j + 1) (B + 1)) indR W g
    (fun b => (linearRankCost F b) ^ 2) hind0 hind1 hW hR hτ
  calc
    (𝔼 x : Ω, indR x * |∑ b ∈ Finset.Ico (j + 1) (B + 1), g b x|)
        ≤ ∑ b ∈ Finset.Ico (j + 1) (B + 1), Real.sqrt (R_mass * (linearRankCost F b) ^ 2) := hdw
    _ = (∑ b ∈ Finset.Ico (j + 1) (B + 1), linearRankCost F b) * Real.sqrt R_mass := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Real.sqrt_mul hR0, Real.sqrt_sq (linearRankCost_nonneg b), mul_comm]
    _ ≤ ε * Real.sqrt R_mass := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hsum_nn : 0 ≤ ∑ b ∈ Finset.Ico (j + 1) (B + 1), linearRankCost F b :=
          Finset.sum_nonneg fun b _ => linearRankCost_nonneg b
        linarith [hj B]

end StepIIComplete

/-! ## Section 4: Step (iii) — `rowA` `w_Q` Sieve, Complete `K₁` Regularity & Greedy Period Packing -/

section StepIIIComplete

variable {F : Type*} [Field F] [Fintype F]

/-- Symmetric `rowA`-side Wronskian `K(x) = W(J * D, (A₀ + J * x) * P)` matching
`Char3Prop33Closure.rowA` (`u₀ = deg E ≤ v₀ = deg J`). -/
def prop33WronskianA (J D P A₀ : F[X]) {m : ℕ} (x : V F m) : F[X] :=
  CartierWronskian.wronskian (J * D) ((A₀ + J * x.1) * P)

omit [Fintype F] in
/-- `prop33WronskianA` agrees identically with `prop33Wronskian (1 : Fˣ) J D P A₀`! -/
theorem prop33WronskianA_eq (J D P A₀ : F[X]) {m : ℕ} (x : V F m) :
    prop33WronskianA J D P A₀ x = prop33Wronskian (1 : Fˣ) J D P A₀ x := by
  simp [prop33WronskianA, prop33Wronskian]

omit [Fintype F] in
/-- Exact cubic-shift invariance of `prop33WronskianA` under `x ↦ x + D * P² * z³`. -/
theorem prop33WronskianA_shift_invariant [CharP F 3] (J D P A₀ : F[X]) {m : ℕ}
    (x z : V F m) (hmem : x.1 + D * P ^ 2 * z.1 ^ 3 ∈ V F m) :
    prop33WronskianA J D P A₀ ⟨x.1 + D * P ^ 2 * z.1 ^ 3, hmem⟩ =
      prop33WronskianA J D P A₀ x := by
  simp only [prop33WronskianA_eq]
  exact prop33Wronskian_shift_invariant (1 : Fˣ) J D P A₀ x z hmem

/-- **Exact `w_Q`-Weighted CRT Divisibility Probability `𝔼 [w_Q · 1_{D ∣ K}] = q^{-deg D}`**:
For ANY finite set `U` of distinct monic irreducibles coprime to `Q, J, D_p, P` with product
`D = ∏ π ∈ U, π` satisfying **`3 * deg Q + 2 * deg D ≤ m`**, we have **EXACTLY** (zero error,
zero `q^{2ℓ}` loss!):
`𝔼 x : V F m, cubicDivWeight Q K x * 1_{∀ π ∈ U, π ∣ K x} = (q ^ (deg D))⁻¹`! -/
theorem stepIII_K1_linear_dvd_prob_eq [CharP F 3] {m : ℕ}
    (slope : Fˣ) {Q E Dp P C₀ : F[X]}
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime Dp Q) (hPQ : IsCoprime P Q)
    (U : Finset F[X])
    (hU : ∀ π ∈ U, π.Monic ∧ Irreducible π ∧ IsCoprime π Q ∧
      IsCoprime E π ∧ IsCoprime Dp π ∧ IsCoprime P π)
    (hfit : 3 * Q.natDegree + 2 * (∏ π ∈ U, π).natDegree ≤ m) :
    let K (x : V F m) := prop33Wronskian slope E Dp P C₀ x
    (𝔼 x : V F m, cubicDivWeight Q K x * if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0) =
      ((Fintype.card F : ℝ) ^ (∏ π ∈ U, π).natDegree)⁻¹ := by
  dsimp only
  let ℓ := Q.natDegree
  let D : F[X] := ∏ π ∈ U, π
  let sD := D.natDegree
  let K (x : V F m) := prop33Wronskian slope E Dp P C₀ x
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hDm : D.Monic := monic_prod_of_monic U id fun π hπ => (hU π hπ).1
  have hDsq : Squarefree D := by
    have haux : ∀ (T : Finset F[X]),
        (∀ π ∈ T, π.Monic ∧ Irreducible π) → Squarefree (∏ π ∈ T, π) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact squarefree_one
      | @insert a s ha ih =>
        intro hT
        rw [Finset.prod_insert ha]
        have h1 : Squarefree a := (hT a (Finset.mem_insert_self a s)).2.squarefree
        have h2 : Squarefree (∏ π ∈ s, π) := ih fun π hπ => hT π (Finset.mem_insert_of_mem hπ)
        have hcop : IsCoprime a (∏ π ∈ s, π) := IsCoprime.prod_right fun π hπ =>
          OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            (hT a (Finset.mem_insert_self a s)).1 (hT a (Finset.mem_insert_self a s)).2
            (hT π (Finset.mem_insert_of_mem hπ)).1 (hT π (Finset.mem_insert_of_mem hπ)).2
            (fun he => ha (he ▸ hπ))
        exact (squarefree_mul_iff.mpr ⟨hcop.isRelPrime, h1, h2⟩)
    exact haux U fun π hπ => ⟨(hU π hπ).1, (hU π hπ).2.1⟩
  have hQ3m : (Q ^ 3).Monic := hQ.pow 3
  have hD2m : (D ^ 2).Monic := hDm.pow 2
  have hQD : IsCoprime (Q ^ 3) (D ^ 2) :=
    ((IsCoprime.prod_right fun π hπ => (hU π hπ).2.2.1.symm).pow_left).pow_right
  -- `y ↦ (y %ₘ D, y' %ₘ D)` is a bijection `V F (2 * sD) ≃ V F sD × V F sD`.
  let jetMap : V F (2 * sD) → V F sD × V F sD := fun y =>
    (⟨y.1 %ₘ D, Polynomial.mem_degreeLT.mpr <|
        (degree_modByMonic_lt y.1 hDm).trans_eq (degree_eq_natDegree hDm.ne_zero)⟩,
     ⟨y.1.derivative %ₘ D, Polynomial.mem_degreeLT.mpr <|
        (degree_modByMonic_lt y.1.derivative hDm).trans_eq (degree_eq_natDegree hDm.ne_zero)⟩)
  have hjet_inj : Function.Injective jetMap := by
    intro y₁ y₂ he
    have h1 : D ∣ y₁.1 - y₂.1 := by
      have hm : y₁.1 %ₘ D = y₂.1 %ₘ D := congrArg (fun p => p.1.1) he
      have : y₁.1 - y₂.1 = (y₂.1 %ₘ D - y₂.1) - (y₁.1 %ₘ D - y₁.1) := by rw [hm]; ring
      rw [this]; exact dvd_sub (dvd_modByMonic_sub y₂.1 D) (dvd_modByMonic_sub y₁.1 D)
    have h2 : D ∣ (y₁.1 - y₂.1).derivative := by
      have hm : y₁.1.derivative %ₘ D = y₂.1.derivative %ₘ D := congrArg (fun p => p.2.1) he
      rw [derivative_sub]
      have : y₁.1.derivative - y₂.1.derivative =
          (y₂.1.derivative %ₘ D - y₂.1.derivative) - (y₁.1.derivative %ₘ D - y₁.1.derivative) := by
        rw [hm]; ring
      rw [this]; exact dvd_sub (dvd_modByMonic_sub _ D) (dvd_modByMonic_sub _ D)
    obtain ⟨w, hw⟩ := h1
    have hD_dw : D ∣ D.derivative * w := by
      rw [hw, derivative_mul] at h2
      have := dvd_sub h2 (dvd_mul_right D w.derivative)
      simpa using this
    have hD_sep : IsCoprime D D.derivative := (PerfectField.separable_iff_squarefree.mpr hDsq)
    have hDw : D ∣ w := hD_sep.dvd_of_dvd_mul_left hD_dw
    have hD2_dvd : D ^ 2 ∣ y₁.1 - y₂.1 := by
      rw [hw, pow_two]; exact mul_dvd_mul_left D hDw
    have hdeg : (y₁.1 - y₂.1).degree < (D ^ 2).degree := by
      rw [degree_eq_natDegree hD2m.ne_zero, natDegree_pow]
      exact Polynomial.mem_degreeLT.mp ((V F (2 * sD)).sub_mem y₁.2 y₂.2)
    have h0 : y₁.1 - y₂.1 = 0 := by
      by_contra hne; exact (not_le_of_gt hdeg) (degree_le_of_dvd hD2_dvd hne)
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hjet_bij : Function.Bijective jetMap := by
    have hcard : Fintype.card (V F (2 * sD)) = Fintype.card (V F sD × V F sD) := by
      rw [card_V, Fintype.card_prod, card_V, ← pow_add, two_mul]
    exact (Fintype.bijective_iff_injective_and_card jetMap).mpr ⟨hjet_inj, hcard⟩
  -- For every `x`, `(∀ π ∈ U, π ∣ K x) ↔ D ∣ K x`.
  have hD_iff : ∀ x : V F m, (∀ π ∈ U, π ∣ K x) ↔ D ∣ K x := fun x => by
    constructor
    · intro hall
      refine Finset.prod_dvd_of_coprime ?_ hall
      intro π₁ hπ₁ π₂ hπ₂ hne
      exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
        (hU π₁ hπ₁).1 (hU π₁ hπ₁).2.1 (hU π₂ hπ₂).1 (hU π₂ hπ₂).2.1 hne
    · intro hd π hπ; exact (Finset.dvd_prod_of_mem id hπ).trans hd
  -- `B * sEP` is coprime to `D`.
  let B := E * Dp
  let sEP := Polynomial.C (slope : F) * E * P
  have hslope_cop : ∀ π ∈ U, IsCoprime (Polynomial.C (slope : F)) π := fun π _ =>
    ⟨Polynomial.C ((slope⁻¹ : Fˣ) : F), 0, by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, zero_mul, add_zero]⟩
  have hcoef_cop : IsCoprime (B * sEP) D :=
    IsCoprime.prod_right fun π hπ =>
      (((hU π hπ).2.2.2.1.mul_left (hU π hπ).2.2.2.2.1).mul_left
        (((hslope_cop π hπ).mul_left (hU π hπ).2.2.2.1).mul_left (hU π hπ).2.2.2.2.2))
  have ⟨invC, _, hinvC⟩ := hcoef_cop
  -- Count `Bad = {r ∈ V F (2 * sD) | D ∣ K r}` has EXACT card `q ^ sD`!
  let Kf (y : F[X]) : F[X] := CartierWronskian.wronskian B ((C₀ + Polynomial.C (slope : F) * E * y) * P)
  let Bad : Finset (V F (2 * sD)) := Finset.univ.filter fun r => D ∣ Kf r.1
  have hKf_eq : ∀ y : F[X],
      Kf y = (B * sEP) * y.derivative +
        (B * (C₀ * P).derivative - B.derivative * (C₀ * P) + (B * sEP.derivative - B.derivative * sEP) * y) := by
    intro y; dsimp only [Kf, sEP]
    simp only [CartierWronskian.wronskian, derivative_mul, derivative_add]; ring
  have hBad_card : Bad.card = (Fintype.card F) ^ sD := by
    let e := Equiv.ofBijective jetMap hjet_bij
    have hbij : Bad.card = Fintype.card (V F sD) := by
      rw [← Fintype.card_coe Bad]
      refine Fintype.card_of_bijective (f := fun r : ↥Bad => (e r.1).1) ⟨?_, ?_⟩
      · intro r₁ r₂ he
        have hr1 : D ∣ Kf r₁.1.1 := (Finset.mem_filter.mp r₁.2).2
        have hr2 : D ∣ Kf r₂.1.1 := (Finset.mem_filter.mp r₂.2).2
        have h1 : D ∣ r₁.1.1 - r₂.1.1 := by
          have hm : r₁.1.1 %ₘ D = r₂.1.1 %ₘ D := congrArg Subtype.val he
          have : r₁.1.1 - r₂.1.1 = (r₂.1.1 %ₘ D - r₂.1.1) - (r₁.1.1 %ₘ D - r₁.1.1) := by rw [hm]; ring
          rw [this]; exact dvd_sub (dvd_modByMonic_sub _ D) (dvd_modByMonic_sub _ D)
        have hsub : D ∣ Kf r₁.1.1 - Kf r₂.1.1 := dvd_sub hr1 hr2
        rw [hKf_eq, hKf_eq] at hsub
        have hrew : (B * sEP * r₁.1.1.derivative +
              (B * (C₀ * P).derivative - B.derivative * (C₀ * P) +
                (B * sEP.derivative - B.derivative * sEP) * r₁.1.1)) -
            (B * sEP * r₂.1.1.derivative +
              (B * (C₀ * P).derivative - B.derivative * (C₀ * P) +
                (B * sEP.derivative - B.derivative * sEP) * r₂.1.1)) =
            B * sEP * (r₁.1.1.derivative - r₂.1.1.derivative) +
              (B * sEP.derivative - B.derivative * sEP) * (r₁.1.1 - r₂.1.1) := by ring
        rw [hrew] at hsub
        have hder : D ∣ B * sEP * (r₁.1.1.derivative - r₂.1.1.derivative) := by
          have := dvd_sub hsub (dvd_mul_of_dvd_right h1 (B * sEP.derivative - B.derivative * sEP))
          simpa using this
        have hder' : D ∣ r₁.1.1.derivative - r₂.1.1.derivative :=
          IsCoprime.dvd_of_dvd_mul_left hcoef_cop.symm hder
        have hmod_d : r₁.1.1.derivative %ₘ D = r₂.1.1.derivative %ₘ D := by
          have : r₁.1.1.derivative %ₘ D - r₂.1.1.derivative %ₘ D =
              (r₁.1.1.derivative %ₘ D - r₁.1.1.derivative) -
                (r₂.1.1.derivative %ₘ D - r₂.1.1.derivative) +
                (r₁.1.1.derivative - r₂.1.1.derivative) := by ring
          have hd : D ∣ r₁.1.1.derivative %ₘ D - r₂.1.1.derivative %ₘ D := by
            rw [this]; exact dvd_add (dvd_sub (dvd_modByMonic_sub _ D) (dvd_modByMonic_sub _ D)) hder'
          have hdeg : (r₁.1.1.derivative %ₘ D - r₂.1.1.derivative %ₘ D).degree < D.degree := by
            rw [degree_eq_natDegree hDm.ne_zero]
            exact Polynomial.mem_degreeLT.mp <| (V F sD).sub_mem
              (Polynomial.mem_degreeLT.mpr <| (degree_modByMonic_lt _ hDm).trans_eq (degree_eq_natDegree hDm.ne_zero))
              (Polynomial.mem_degreeLT.mpr <| (degree_modByMonic_lt _ hDm).trans_eq (degree_eq_natDegree hDm.ne_zero))
          by_contra hne
          exact (not_le_of_gt hdeg) (degree_le_of_dvd hd (sub_ne_zero.mpr hne))
        exact Subtype.ext (e.injective (Prod.ext he (Subtype.ext hmod_d)))
      · intro r0
        let rhs := -invC * (B * (C₀ * P).derivative - B.derivative * (C₀ * P) +
          (B * sEP.derivative - B.derivative * sEP) * r0.1)
        let r1 : V F sD := ⟨rhs %ₘ D, Polynomial.mem_degreeLT.mpr <|
          (degree_modByMonic_lt rhs hDm).trans_eq (degree_eq_natDegree hDm.ne_zero)⟩
        let y := e.symm (r0, r1)
        have hy := e.apply_symm_apply (r0, r1)
        have hy0 : D ∣ y.1 - r0.1 := by
          have hm : y.1 %ₘ D = r0.1 := congrArg (fun p => p.1.1) hy
          have : y.1 - r0.1 = -(y.1 %ₘ D - y.1) := by rw [hm]; ring
          rw [this]; exact dvd_neg.mpr (dvd_modByMonic_sub y.1 D)
        have hy1 : D ∣ y.1.derivative - rhs := by
          have hm : y.1.derivative %ₘ D = rhs %ₘ D := congrArg (fun p => p.2.1) hy
          have : y.1.derivative - rhs =
              (rhs %ₘ D - rhs) - (y.1.derivative %ₘ D - y.1.derivative) := by rw [hm]; ring
          rw [this]; exact dvd_sub (dvd_modByMonic_sub _ D) (dvd_modByMonic_sub _ D)
        have hDy : D ∣ Kf y.1 := by
          rw [hKf_eq]
          have h1 : D ∣ B * sEP * (y.1.derivative - rhs) := dvd_mul_of_dvd_right hy1 _
          have h2 : D ∣ (B * sEP.derivative - B.derivative * sEP) * (y.1 - r0.1) :=
            dvd_mul_of_dvd_right hy0 _
          have h3 : D ∣ B * sEP * rhs +
              (B * (C₀ * P).derivative - B.derivative * (C₀ * P) +
                (B * sEP.derivative - B.derivative * sEP) * r0.1) := by
            have ⟨t, ht⟩ : ∃ t, B * sEP * invC = 1 - D * t := by
              have ⟨k, hk⟩ := show ∃ k, invC * (B * sEP) + k * D = 1 from by
                have hcb := hinvC
                exact ⟨_, hcb⟩
              exact ⟨k, by linear_combination hk⟩
            refine ⟨t * (B * (C₀ * P).derivative - B.derivative * (C₀ * P) +
              (B * sEP.derivative - B.derivative * sEP) * r0.1), ?_⟩
            dsimp only [rhs]; linear_combination
              -(B * (C₀ * P).derivative - B.derivative * (C₀ * P) +
                (B * sEP.derivative - B.derivative * sEP) * r0.1) * ht
          convert dvd_add (dvd_add h1 h2) h3 using 1; ring
        refine ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDy⟩⟩, congrArg Prod.fst hy⟩
    rw [hbij, card_V]
  -- Now evaluate `𝔼 [w_Q · 1_{D ∣ K}]` by exact CRT over `Q³ * D²`!
  obtain ⟨_, huniq, hQ3_iff⟩ := stepII_unit_cutoff_decomp (m := m) slope hQ hEQ hDQ hPQ
  have hQ3_deg : (Q ^ 3).natDegree = 3 * ℓ := natDegree_pow Q 3
  have hD2_deg : (D ^ 2).natDegree = 2 * sD := natDegree_pow D 2
  have hM_deg : (Q ^ 3 * D ^ 2).natDegree = 3 * ℓ + 2 * sD := by
    rw [natDegree_mul hQ3m.ne_zero hD2m.ne_zero, hQ3_deg, hD2_deg]
  have hMm : (Q ^ 3 * D ^ 2).Monic := hQ3m.mul hD2m
  have hsum_eq : (∑ x : V F m,
      cubicDivWeight Q K x * if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0) =
      q ^ (2 * ℓ) * ∑ a : V F ℓ, ∑ r : ↥Bad,
        (Nat.card {x : V F m // Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1 ∧
          D ^ 2 ∣ x.1 - r.1.1} : ℝ) := by
    have hD2_congr : ∀ x y : F[X], D ^ 2 ∣ x - y → (D ∣ Kf x ↔ D ∣ Kf y) := by
      intro x y hxy
      have hd1 : D ∣ x - y := (dvd_pow_self D (by decide : 2 ≠ 0)).trans hxy
      have hd2 : D ∣ x.derivative - y.derivative := by
        obtain ⟨w, hw⟩ := hxy
        rw [← derivative_sub, hw, derivative_mul, derivative_pow]
        refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_pow_self D (by decide : 2 ≠ 0)) _)
        refine dvd_mul_of_dvd_left ?_ _
        refine dvd_mul_of_dvd_left ?_ _
        exact dvd_mul_of_dvd_right (by simp) _
      refine dvd_iff_dvd_of_dvd_sub ?_
      change D ∣ Kf x - Kf y
      rw [hKf_eq, hKf_eq]
      have : (B * sEP * x.derivative + (B * (C₀ * P).derivative - B.derivative * (C₀ * P) +
            (B * sEP.derivative - B.derivative * sEP) * x)) -
          (B * sEP * y.derivative + (B * (C₀ * P).derivative - B.derivative * (C₀ * P) +
            (B * sEP.derivative - B.derivative * sEP) * y)) =
          B * sEP * (x.derivative - y.derivative) +
            (B * sEP.derivative - B.derivative * sEP) * (x - y) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)
    have hpt : ∀ x : V F m,
        cubicDivWeight Q K x * (if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0) =
          q ^ (2 * ℓ) * ∑ a : V F ℓ, ∑ r : ↥Bad,
            if Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1 ∧
                D ^ 2 ∣ x.1 - r.1.1 then (1 : ℝ) else 0 := by
      intro x
      unfold cubicDivWeight
      change (if Q ^ 3 ∣ K x then (Fintype.card F : ℝ) ^ (2 * ℓ) else 0) *
          (if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0) = _
      have hpull : (if Q ^ 3 ∣ K x then q ^ (2 * ℓ) else 0) =
          q ^ (2 * ℓ) * (if Q ^ 3 ∣ K x then (1 : ℝ) else 0) := by split_ifs <;> ring
      rw [hpull, mul_assoc]
      congr 1
      have hbad_iff : (∀ π ∈ U, π ∣ K x) ↔ ∃ r : ↥Bad, D ^ 2 ∣ x.1 - r.1.1 := by
        rw [hD_iff x]
        let r : V F (2 * sD) := ⟨x.1 %ₘ D ^ 2, Polynomial.mem_degreeLT.mpr <|
          (degree_modByMonic_lt x.1 hD2m).trans_eq (by rw [degree_eq_natDegree hD2m.ne_zero, hD2_deg])⟩
        have hr_dvd : D ^ 2 ∣ x.1 - r.1 := by simpa using dvd_neg.mpr (dvd_modByMonic_sub x.1 (D ^ 2))
        constructor
        · intro hd
          exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hD2_congr x.1 r.1 hr_dvd).mp hd⟩⟩, hr_dvd⟩
        · rintro ⟨⟨r', hr'⟩, hd⟩
          exact (hD2_congr x.1 r'.1 hd).mpr (Finset.mem_filter.mp hr').2
      by_cases h1 : Q ^ 3 ∣ K x
      · obtain ⟨a0, ha0⟩ := (hQ3_iff x).mp h1
        have huniq_a : ∀ a : V F ℓ, Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1 ↔ a = a0 :=
          fun a => ⟨fun ha => huniq a a0 x ha ha0, fun he => he ▸ ha0⟩
        by_cases h2 : ∀ π ∈ U, π ∣ K x
        · obtain ⟨r0, hr0⟩ := hbad_iff.mp h2
          have huniq_r : ∀ r : ↥Bad, D ^ 2 ∣ x.1 - r.1.1 ↔ r = r0 := by
            intro r
            constructor
            · intro hr
              have hd : D ^ 2 ∣ r.1.1 - r0.1.1 := by
                have : r.1.1 - r0.1.1 = (x.1 - r0.1.1) - (x.1 - r.1.1) := by ring
                rw [this]; exact dvd_sub hr0 hr
              have hdeg : (r.1.1 - r0.1.1).degree < (D ^ 2).degree := by
                rw [degree_eq_natDegree hD2m.ne_zero, hD2_deg]
                exact Polynomial.mem_degreeLT.mp ((V F (2 * sD)).sub_mem r.1.2 r0.1.2)
              have h0 : r.1.1 - r0.1.1 = 0 := by
                by_contra hne; exact (not_le_of_gt hdeg) (degree_le_of_dvd hd hne)
              exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h0))
            · rintro rfl; exact hr0
          rw [ite_eq_left h1, ite_eq_left h2, mul_one]
          have hs : (∑ a : V F ℓ, ∑ r : ↥Bad,
              if Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1 ∧
                  D ^ 2 ∣ x.1 - r.1.1 then (1 : ℝ) else 0) =
              ∑ a : V F ℓ, ∑ r : ↥Bad, if a = a0 ∧ r = r0 then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by
              simp only [huniq_a a, huniq_r r]
          rw [hs]
          simp_rw [ite_and]
          simp
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
          symm
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r _ => ?_
          rw [ite_eq_right (fun ⟨_, hr⟩ => h2 (hbad_iff.mpr ⟨r, hr⟩))]
      · rw [ite_eq_right h1, zero_mul]
        symm
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r _ => ?_
        rw [ite_eq_right (fun ⟨ha, _⟩ => h1 ((hQ3_iff x).mpr ⟨a, ha⟩))]
    rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcnt : ∀ (a : V F ℓ) (r : ↥Bad),
      Nat.card {x : V F m // Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1 ∧
        D ^ 2 ∣ x.1 - r.1.1} = (Fintype.card F) ^ (m - (3 * ℓ + 2 * sD)) := by
    intro a r
    have ⟨u, v, huv⟩ := hQD
    let c := stepII_residueAnchor slope E Dp P C₀ Q a.1 * (v * D ^ 2) + r.1.1 * (u * Q ^ 3)
    have hiff : ∀ x : V F m,
        (Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1 ∧ D ^ 2 ∣ x.1 - r.1.1) ↔
          Q ^ 3 * D ^ 2 ∣ x.1 - c := by
      intro x
      have hc1 : Q ^ 3 ∣ c - stepII_residueAnchor slope E Dp P C₀ Q a.1 := by
        refine ⟨u * (r.1.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1), ?_⟩
        dsimp only [c]; linear_combination stepII_residueAnchor slope E Dp P C₀ Q a.1 * huv
      have hc2 : D ^ 2 ∣ c - r.1.1 := by
        refine ⟨v * (stepII_residueAnchor slope E Dp P C₀ Q a.1 - r.1.1), ?_⟩
        dsimp only [c]; linear_combination r.1.1 * huv
      constructor
      · rintro ⟨h1, h2⟩
        refine IsCoprime.mul_dvd ⟨u, v, huv⟩ ?_ ?_
        · have : x.1 - c = (x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1) -
              (c - stepII_residueAnchor slope E Dp P C₀ Q a.1) := by ring
          rw [this]; exact dvd_sub h1 hc1
        · have : x.1 - c = (x.1 - r.1.1) - (c - r.1.1) := by ring
          rw [this]; exact dvd_sub h2 hc2
      · intro hd
        constructor
        · have : x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1 =
              (x.1 - c) + (c - stepII_residueAnchor slope E Dp P C₀ Q a.1) := by ring
          rw [this]; exact dvd_add ((dvd_mul_right _ _).trans hd) hc1
        · have : x.1 - r.1.1 = (x.1 - c) + (c - r.1.1) := by ring
          rw [this]; exact dvd_add ((dvd_mul_left _ _).trans hd) hc2
    have he := Equiv.subtypeEquivRight hiff
    rw [Nat.card_congr he]
    exact card_box_congr_eq (Q ^ 3 * D ^ 2) c hMm.ne_zero (hM_deg ▸ hfit) |> fun hh => by
      rwa [hM_deg] at hh
  rw [Fintype.expect_eq_sum_div_card, hsum_eq, card_V, Nat.cast_pow]
  have hinner : (∑ a : V F ℓ, ∑ r : ↥Bad,
      (Nat.card {x : V F m // Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E Dp P C₀ Q a.1 ∧
        D ^ 2 ∣ x.1 - r.1.1} : ℝ)) = q ^ ℓ * q ^ sD * q ^ (m - (3 * ℓ + 2 * sD)) := by
    simp_rw [hcnt, Nat.cast_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_coe, hBad_card, card_V, Nat.cast_pow]
    ring
  rw [hinner]
  have h1 : q ^ (2 * ℓ) * (q ^ ℓ * q ^ sD * q ^ (m - (3 * ℓ + 2 * sD))) =
      q ^ (3 * ℓ + 2 * sD + (m - (3 * ℓ + 2 * sD))) / q ^ sD := by
    have hnum : q ^ (2 * ℓ) * (q ^ ℓ * q ^ sD * q ^ (m - (3 * ℓ + 2 * sD))) * q ^ sD =
        q ^ (3 * ℓ + 2 * sD + (m - (3 * ℓ + 2 * sD))) := by
      have : q ^ (2 * ℓ) * (q ^ ℓ * q ^ sD * q ^ (m - (3 * ℓ + 2 * sD))) * q ^ sD =
          q ^ (2 * ℓ + ℓ + sD + (m - (3 * ℓ + 2 * sD)) + sD) := by simp only [pow_add]; ring
      rw [this]; congr 1; omega
    exact (eq_div_iff (pow_pos hqpos sD).ne').mpr hnum
  rw [h1, Nat.add_sub_cancel' hfit, div_div]
  change q ^ m / (q ^ sD * q ^ m) = (q ^ sD)⁻¹
  rw [mul_comm, div_mul_eq_div_div, div_self (pow_pos hqpos m).ne', one_div]

/-- **Exact `w_Q`-Weighted Small-Prime Tail (`main.tex` Step (iii) Regularity)**:
For any finite set `S` of monic irreducibles of degree `≤ B` coprime to `Q, E, D_p, P`, any
`k ≥ 1` with **`3 * deg Q + 2 * k * B ≤ m`**, the `w_Q`-weighted probability that `K` has
at least `k` distinct prime factors in `S` (in particular, that `∑_{π ∈ S, π ∣ K} deg π > (k - 1) * B`)
is bounded by **`(k!)⁻¹ * (∑_{π ∈ S} q^{-deg π})^k`**.
At `B = ⌊√n⌋`, `k = ⌈η √n / 2⌉`, this gives `≤ (e * (1 + log √n) / k)^k = 2^{-Ω(η √n)}`! -/
theorem stepIII_K1_small_prime_tail [CharP F 3] {m : ℕ}
    (slope : Fˣ) {Q E Dp P C₀ : F[X]}
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime Dp Q) (hPQ : IsCoprime P Q)
    (S : Finset F[X]) (B k : ℕ)
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ IsCoprime π Q ∧
      IsCoprime E π ∧ IsCoprime Dp π ∧ IsCoprime P π ∧ π.natDegree ≤ B)
    (hfit : 3 * Q.natDegree + 2 * (k * B) ≤ m) :
    let K (x : V F m) := prop33Wronskian slope E Dp P C₀ x
    (𝔼 x : V F m, cubicDivWeight Q K x *
      if k * B < ∑ π ∈ S.filter (fun π => π ∣ K x), π.natDegree then (1 : ℝ) else 0) ≤
      ((k.factorial : ℝ)⁻¹) * (∑ π ∈ S, ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹) ^ k := by
  dsimp only
  let K (x : V F m) := prop33Wronskian slope E Dp P C₀ x
  let q : ℝ := (Fintype.card F : ℝ)
  have hpt : ∀ x : V F m,
      cubicDivWeight Q K x *
        (if k * B < ∑ π ∈ S.filter (fun π => π ∣ K x), π.natDegree then (1 : ℝ) else 0) ≤
      ∑ U ∈ S.powersetCard k,
        cubicDivWeight Q K x * (if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0) := by
    intro x
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (cubicDivWeight_nonneg Q K x)
    by_cases hgt : k * B < ∑ π ∈ S.filter (fun π => π ∣ K x), π.natDegree
    · rw [ite_eq_left hgt]
      have hcard_gt : k < (S.filter (fun π => π ∣ K x)).card := by
        have hle : (∑ π ∈ S.filter (fun π => π ∣ K x), π.natDegree) ≤
            (S.filter (fun π => π ∣ K x)).card * B :=
          (Finset.sum_le_sum fun π hπ => (hS π (Finset.mem_filter.mp hπ).1).2.2.2.2.2.2).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])
        have h1 : k * B < (S.filter (fun π => π ∣ K x)).card * B := hgt.trans_le hle
        exact lt_of_mul_lt_mul_right h1 (Nat.zero_le B)
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcard_gt.le
      have hUmem : U ∈ S.powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨hUsub.trans (Finset.filter_subset _ S), hUcard⟩
      have hUdvd : ∀ π ∈ U, π ∣ K x := fun π hπ => (Finset.mem_filter.mp (hUsub hπ)).2
      have hle := Finset.single_le_sum (s := S.powersetCard k)
        (f := fun U => if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hUmem
      rwa [ite_eq_left hUdvd] at hle
    · rw [ite_eq_right hgt]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hterm : ∀ U ∈ S.powersetCard k,
      (𝔼 x : V F m, cubicDivWeight Q K x * (if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0)) =
        ∏ π ∈ U, (q ^ π.natDegree)⁻¹ := by
    intro U hU
    obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
    have hdegU : (∏ π ∈ U, π).natDegree ≤ k * B := by
      have h1 : (∏ π ∈ U, π).natDegree = ∑ π ∈ U, π.natDegree :=
        natDegree_prod_of_monic U id fun π hπ => (hS π (hUsub hπ)).1
      rw [h1]
      exact (Finset.sum_le_sum fun π hπ => (hS π (hUsub hπ)).2.2.2.2.2.2).trans_eq
        (by rw [Finset.sum_const, hUcard, smul_eq_mul])
    have he := stepIII_K1_linear_dvd_prob_eq slope (C₀ := C₀) hQ hEQ hDQ hPQ U
      (fun π hπ => let h := hS π (hUsub hπ); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hdegU) _) hfit)
    have h1_deg : (∏ π ∈ U, π).natDegree = ∑ π ∈ U, π.natDegree :=
      natDegree_prod_of_monic U id fun π hπ => (hS π (hUsub hπ)).1
    rw [he, h1_deg, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  -- `k! * ∑_{U ∈ S.powersetCard k} ∏_{π ∈ U} w π ≤ (∑_{π ∈ S} w π)^k` (by simple induction on `k`!).
  have hsym : ∀ (w : F[X] → ℝ), (∀ π ∈ S, 0 ≤ w π) →
      (k.factorial : ℝ) * (∑ U ∈ S.powersetCard k, ∏ π ∈ U, w π) ≤ (∑ π ∈ S, w π) ^ k := by
    intro w hw
    have haux : ∀ (r : ℕ), (r.factorial : ℝ) * (∑ U ∈ S.powersetCard r, ∏ π ∈ U, w π) ≤
        (∑ π ∈ S, w π) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep : ((r + 1 : ℕ) : ℝ) * (∑ U ∈ S.powersetCard (r + 1), ∏ π ∈ U, w π) ≤
            (∑ π ∈ S, w π) * (∑ V ∈ S.powersetCard r, ∏ π ∈ V, w π) := by
          have hcard_sum : ∀ U ∈ S.powersetCard (r + 1),
              ((r + 1 : ℕ) : ℝ) * (∏ π ∈ U, w π) =
                ∑ π ∈ U, w π * (∏ ρ ∈ U.erase π, w ρ) := fun U hU => by
            have h1 : ∀ π ∈ U, w π * (∏ ρ ∈ U.erase π, w ρ) = ∏ ρ ∈ U, w ρ :=
              fun π hπ => Finset.mul_prod_erase U w hπ
            rw [Finset.sum_congr rfl h1, Finset.sum_const, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]
          rw [Finset.mul_sum, Finset.sum_congr rfl hcard_sum]
          have hswap : (∑ U ∈ S.powersetCard (r + 1), ∑ π ∈ U, w π * (∏ ρ ∈ U.erase π, w ρ)) =
              ∑ π ∈ S, w π * ∑ V ∈ (S.erase π).powersetCard r, ∏ ρ ∈ V, w ρ := by
            have h1 : ∀ U ∈ S.powersetCard (r + 1),
                (∑ π ∈ U, w π * (∏ ρ ∈ U.erase π, w ρ)) =
                  ∑ π ∈ S, if π ∈ U then w π * (∏ ρ ∈ U.erase π, w ρ) else 0 := fun U hU => by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun π hπ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_nbij (fun U => U.erase π) ?_ ?_ ?_ ?_
            · intro U hU
              obtain ⟨hUp, hπU⟩ := Finset.mem_filter.mp hU
              obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUp
              refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase π hUsub, ?_⟩
              rw [Finset.card_erase_of_mem hπU, hUcard, Nat.add_sub_cancel]
            · intro U₁ h₁ U₂ h₂ he
              dsimp only at he
              have h1 := (Finset.mem_filter.mp h₁).2
              have h2 := (Finset.mem_filter.mp h₂).2
              rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, he]
            · intro V hV
              obtain ⟨hVsub, hVcard⟩ := Finset.mem_powersetCard.mp hV
              have hπnV : π ∉ V := fun hp => (Finset.notMem_erase π S) (hVsub hp)
              refine ⟨insert π V, Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hπ (hVsub.trans (Finset.erase_subset π S)),
                  by rw [Finset.card_insert_of_notMem hπnV, hVcard]⟩,
                 Finset.mem_insert_self π V⟩, Finset.erase_insert hπnV⟩
            · intro U _; rfl
          rw [hswap, Finset.sum_mul]
          refine Finset.sum_le_sum fun π hπ => mul_le_mul_of_nonneg_left ?_ (hw π hπ)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun V hV => Finset.mem_powersetCard.mpr
              ⟨(Finset.mem_powersetCard.mp hV).1.trans (Finset.erase_subset π S),
               (Finset.mem_powersetCard.mp hV).2⟩)
            fun V hV _ => Finset.prod_nonneg fun ρ hρ => hw ρ ((Finset.mem_powersetCard.mp hV).1 hρ)
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
        calc
          ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) * (∑ U ∈ S.powersetCard (r + 1), ∏ π ∈ U, w π)
              = (r.factorial : ℝ) * (((r + 1 : ℕ) : ℝ) * (∑ U ∈ S.powersetCard (r + 1), ∏ π ∈ U, w π)) := by ring
          _ ≤ (r.factorial : ℝ) * ((∑ π ∈ S, w π) * (∑ V ∈ S.powersetCard r, ∏ π ∈ V, w π)) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (∑ π ∈ S, w π) * ((r.factorial : ℝ) * (∑ V ∈ S.powersetCard r, ∏ π ∈ V, w π)) := by ring
          _ ≤ (∑ π ∈ S, w π) * (∑ π ∈ S, w π) ^ r :=
                mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hw)
    exact haux k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc
    (𝔼 x : V F m, cubicDivWeight Q K x *
        if k * B < ∑ π ∈ S.filter (fun π => π ∣ K x), π.natDegree then (1 : ℝ) else 0)
        ≤ 𝔼 x : V F m, ∑ U ∈ S.powersetCard k,
            cubicDivWeight Q K x * (if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0) :=
          Finset.expect_le_expect fun x _ => hpt x
    _ = ∑ U ∈ S.powersetCard k,
          𝔼 x : V F m, cubicDivWeight Q K x * (if ∀ π ∈ U, π ∣ K x then (1 : ℝ) else 0) :=
        Finset.expect_sum_comm _ _ _
    _ = ∑ U ∈ S.powersetCard k, ∏ π ∈ U, (q ^ π.natDegree)⁻¹ := Finset.sum_congr rfl hterm
    _ ≤ (k.factorial : ℝ)⁻¹ * (∑ π ∈ S, (q ^ π.natDegree)⁻¹) ^ k := by
        have h := hsym (fun π => (q ^ π.natDegree)⁻¹) (fun _ _ => by positivity)
        rw [inv_mul_eq_div, le_div_iff₀ hfac_pos, mul_comm]
        exact h

omit [Fintype F] in
/-- **Greedy `O_θ(1)`-Period Packing (`main.tex` line 470)**:
Given any finite set `S` of monic irreducibles all of degree `≤ θ` with total degree `≤ D_tot`
and a distinguished excluded prime `P ∉ S` (`1 ≤ θ`), there exist `r ≤ D_tot / (θ + 1) + 1`
pairwise disjoint products `M : Fin r → F[X]` such that:
1. Every `M j` is monic of degree `≤ 2 * θ`.
2. Every `π ∈ S` divides some `M (aF π)`.
3. `¬ P ∣ M j` for all `j`! -/
theorem stepIII_greedy_period_packing (S : Finset F[X]) {P : F[X]} {θ D_tot : ℕ}
    (hθ : 1 ≤ θ) (hPm : P.Monic) (hPi : Irreducible P) (hPnot : P ∉ S)
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ π.natDegree ≤ θ)
    (hD : (∑ π ∈ S, π.natDegree) ≤ D_tot) :
    ∃ (r : ℕ) (M : Fin r → F[X]) (aF : F[X] → Fin r),
      r ≤ D_tot / (θ + 1) + 1 ∧
      (∀ j, (M j).Monic ∧ (M j).natDegree ≤ 2 * θ ∧ ¬ P ∣ M j) ∧
      (∀ π ∈ S, π ∣ M (aF π)) := by
  -- Prove by strong induction on `S.card` building bins of degree in `[θ + 1, 2 * θ]` (plus at most one leftover `≤ θ`).
  have hbins_disj : ∀ (T : Finset F[X]),
      (∀ π ∈ T, π.Monic ∧ Irreducible π ∧ π.natDegree ≤ θ) →
      P ∉ T →
      ∃ L : List (Finset F[X]),
        (∀ B ∈ L, B ⊆ T ∧ (∑ π ∈ B, π.natDegree) ≤ 2 * θ) ∧
        (∀ π ∈ T, ∃ B ∈ L, π ∈ B) ∧
        (L.map (fun B => ∑ π ∈ B, π.natDegree)).sum ≤ (∑ π ∈ T, π.natDegree) ∧
        (L.length - 1) * (θ + 1) ≤ (L.map (fun B => ∑ π ∈ B, π.natDegree)).sum := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hTm hPT
      by_cases hsum : (∑ π ∈ T, π.natDegree) ≤ 2 * θ
      · refine ⟨[T], by simp [hsum], fun π hπ => ⟨T, List.mem_singleton_self _, hπ⟩, by simp, by simp⟩
      · let valid := T.powerset.filter fun B => θ < ∑ π ∈ B, π.natDegree
        have hvne : valid.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _), by omega⟩⟩
        obtain ⟨B, hBmem, hBmin_c⟩ := Finset.exists_min_image valid Finset.card hvne
        have hBsub : B ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hBmem).1
        have hBgt : θ < ∑ π ∈ B, π.natDegree := (Finset.mem_filter.mp hBmem).2
        have hBne : B.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hBgt; omega
        have hBle : (∑ π ∈ B, π.natDegree) ≤ 2 * θ := by
          obtain ⟨π₀, hπ₀⟩ := hBne
          have hlt : (∑ π ∈ B.erase π₀, π.natDegree) ≤ θ := by
            by_contra hgt; push Not at hgt
            have hmem : B.erase π₀ ∈ valid := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr ((Finset.erase_subset π₀ B).trans hBsub), hgt⟩
            exact (not_le_of_gt (Finset.card_erase_lt_of_mem hπ₀)) (hBmin_c _ hmem)
          have hadd := Finset.add_sum_erase B (fun π => π.natDegree) hπ₀
          have hπd := (hTm π₀ (hBsub hπ₀)).2.2
          omega
        have hss : T \ B ⊂ T := Finset.sdiff_ssubset hBsub hBne
        obtain ⟨L', hL'spec, hL'cov, hL'sum, hL'len⟩ := ih (T \ B) hss
          (fun π hπ => hTm π (Finset.mem_sdiff.mp hπ).1)
          (fun hp => hPT (Finset.mem_sdiff.mp hp).1)
        refine ⟨B :: L', ?_, ?_, ?_, ?_⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hCL
          · exact ⟨hBsub, hBle⟩
          · exact ⟨(hL'spec C hCL).1.trans Finset.sdiff_subset, (hL'spec C hCL).2⟩
        · intro π hπ
          by_cases hπB : π ∈ B
          · exact ⟨B, List.mem_cons_self, hπB⟩
          · obtain ⟨C, hCL, hπC⟩ := hL'cov π (Finset.mem_sdiff.mpr ⟨hπ, hπB⟩)
            exact ⟨C, List.mem_cons_of_mem _ hCL, hπC⟩
        · simp only [List.map_cons, List.sum_cons]
          have hsplit := Finset.sum_sdiff hBsub (f := fun π => π.natDegree)
          omega
        · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
          cases hL' : L' with
          | nil => simp
          | cons hd tl =>
            rw [hL'] at hL'len
            simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons, List.sum_cons] at hL'len ⊢
            have hmul : (tl.length + 1) * (θ + 1) = (θ + 1) + tl.length * (θ + 1) := by ring
            rw [hmul]; omega
  obtain ⟨L, hLspec, hLcov, hLsum, hLlen⟩ := hbins_disj S hS hPnot
  have hLlen_le : L.length ≤ D_tot / (θ + 1) + 1 := by
    have h1 : (L.length - 1) * (θ + 1) ≤ D_tot := hLlen.trans (hLsum.trans hD)
    have h2 : L.length - 1 ≤ D_tot / (θ + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr h1
    omega
  let r := L.length
  let M : Fin r → F[X] := fun j => ∏ π ∈ L.get j, π
  have hMspec : ∀ j : Fin r, (M j).Monic ∧ (M j).natDegree ≤ 2 * θ ∧ ¬ P ∣ M j := fun j => by
    have hj := hLspec (L.get j) (List.get_mem L j)
    refine ⟨monic_prod_of_monic _ id fun π hπ => (hS π (hj.1 hπ)).1, ?_, ?_⟩
    · have hnd : (M j).natDegree = ∑ π ∈ L.get j, π.natDegree :=
        natDegree_prod_of_monic (L.get j) id fun π hπ => (hS π (hj.1 hπ)).1
      rw [hnd]; exact hj.2
    · intro hPdvd
      have hdvd_ex : ∀ (T : Finset F[X]), P ∣ ∏ π ∈ T, π → ∃ π ∈ T, P ∣ π := fun T => by
        induction T using Finset.induction_on with
        | empty => intro h; exact absurd (isUnit_of_dvd_one h) hPi.1
        | @insert a s ha ih =>
          intro h
          rw [Finset.prod_insert ha] at h
          rcases (irreducible_iff_prime.mp hPi).dvd_or_dvd h with hpa | hps
          · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
          · obtain ⟨π, hπ, hp⟩ := ih hps
            exact ⟨π, Finset.mem_insert_of_mem hπ, hp⟩
      obtain ⟨π, hπ, hPπ⟩ := hdvd_ex (L.get j) hPdvd
      have heq := eq_of_monic_of_associated hPm (hS π (hj.1 hπ)).1
        (hPi.associated_of_dvd (hS π (hj.1 hπ)).2.1 hPπ)
      exact hPnot (heq ▸ hj.1 hπ)
  by_cases hr0 : r = 0
  · refine ⟨1, fun _ => 1, fun _ => ⟨0, Nat.zero_lt_one⟩, Nat.succ_le_succ (Nat.zero_le _),
      fun _ => ⟨monic_one, by simp, fun h => hPi.1 (isUnit_of_dvd_one h)⟩,
      fun π hπ => ?_⟩
    obtain ⟨B, hBL, _⟩ := hLcov π hπ
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hr0
    simp [hnil] at hBL
  · let aF : F[X] → Fin r := fun π =>
      if h : ∃ j : Fin r, π ∈ L.get j then Classical.choose h
      else ⟨0, Nat.pos_of_ne_zero hr0⟩
    have hcov : ∀ π ∈ S, π ∣ M (aF π) := fun π hπ => by
      obtain ⟨B, hBL, hπB⟩ := hLcov π hπ
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hBL
      have hex : ∃ j' : Fin r, π ∈ L.get j' := ⟨j, hπB⟩
      dsimp only [aF]
      rw [dite_eq_left hex]
      exact Finset.dvd_prod_of_mem id (Classical.choose_spec hex)
    exact ⟨r, M, aF, hLlen_le, hMspec, hcov⟩

omit [Fintype F] in
/-- **Regular `K₁` Unshared Simple Prime Extraction (`main.tex` lines 960–961)**:
If `K₁ ≠ 0` has degree `≥ d_lo`, squareful degree `≤ T_r`, small-prime (`≤ s_cut`) degree `≤ S_sm`,
and `L` is a squarefree divisor of `K₁` of degree `> 2 * T_r + S_sm + deg_excl` (e.g.
`D_excl = W(EJDP², F) * Q * D_p * P`) with `¬ (L ∣ K₂)`, then there exists a monic irreducible
`π_* ∣ L` (hence `π_* ∣ K₁`, `deg π_* > s_cut`) with:
1. `Odd ((normalizedFactors K₁).count π_*)` (in fact `= 1`!),
2. `¬ π_* ∣ K₂`, and
3. `π_* ∉ Excl` (for any finite excluded prime set `Excl` of total degree `≤ deg_excl`)! -/
theorem stepIII_regular_K1_extract_unshared_prime
    {K₁ K₂ L : F[X]} (_hK₁ : K₁ ≠ 0) (hLm : L.Monic) (hLsq : Squarefree L) (hLK₁ : L ∣ K₁)
    (hnot : ¬ L ∣ K₂) (s_cut : ℕ) (Excl : Finset F[X])
    (hL_simple : ∀ π : F[X], π.Monic → Irreducible π → π ∣ L →
      (normalizedFactors K₁).count π = 1 ∧ s_cut < π.natDegree ∧ π ∉ Excl) :
    ∃ π : F[X], π.Monic ∧ Irreducible π ∧
      π ∣ L ∧ π ∣ K₁ ∧ (normalizedFactors K₁).count π = 1 ∧
      Odd ((normalizedFactors K₁).count π) ∧ s_cut < π.natDegree ∧ π ∉ Excl ∧ ¬ π ∣ K₂ := by
  have hnf_spec : ∀ π ∈ normalizedFactors L, π.Monic ∧ Irreducible π := fun π hπ => by
    have hi : Irreducible π := irreducible_of_normalized_factor π hπ
    have hnorm : normalize π = π := normalize_normalized_factor π hπ
    have hlc : (normalize π).Monic := Polynomial.monic_normalize hi.ne_zero
    rw [hnorm] at hlc
    exact ⟨hlc, hi⟩
  have hfac : (normalizedFactors L).prod = L :=
    eq_of_monic_of_associated (by
      simpa only [Multiset.map_id] using
        monic_multiset_prod_of_monic (normalizedFactors L) id fun π hπ => (hnf_spec π hπ).1)
      hLm (prod_normalizedFactors hLm.ne_zero)
  rw [← hfac] at hnot
  have hex : ∃ π ∈ normalizedFactors L, ¬ π ∣ K₂ := by
    by_contra hall; push Not at hall
    have hnd := (squarefree_iff_nodup_normalizedFactors hLm.ne_zero).mp hLsq
    have hd : (normalizedFactors L).toFinset.prod id ∣ K₂ := by
      refine Finset.prod_dvd_of_coprime ?_ fun π hπ => hall π (Multiset.mem_toFinset.mp hπ)
      intro π₁ h₁ π₂ h₂ hne
      have hm1 := (hnf_spec π₁ (Multiset.mem_toFinset.mp h₁)).1
      have hi1 := (hnf_spec π₁ (Multiset.mem_toFinset.mp h₁)).2
      have hm2 := (hnf_spec π₂ (Multiset.mem_toFinset.mp h₂)).1
      have hi2 := (hnf_spec π₂ (Multiset.mem_toFinset.mp h₂)).2
      exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles hm1 hi1 hm2 hi2 hne
    have hpeq : (normalizedFactors L).toFinset.prod id = (normalizedFactors L).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id, Multiset.toFinset_val, hnd.dedup]
    exact hnot (hpeq ▸ hd)
  obtain ⟨π, hπmem, hπK2⟩ := hex
  have hπm : π.Monic := (hnf_spec π hπmem).1
  have hπi : Irreducible π := (hnf_spec π hπmem).2
  have hπL : π ∣ L := dvd_of_mem_normalizedFactors hπmem
  obtain ⟨hc1, hgt, hneE⟩ := hL_simple π hπm hπi hπL
  exact ⟨π, hπm, hπi, hπL, hπL.trans hLK₁, hc1, hc1 ▸ odd_one, hgt, hneE, hπK2⟩

end StepIIIComplete

/-! ## Section 5: Strictly Smaller Multi-Row Residual Interface (`Prop33MultiRowAtomicCore`) → Field #9 -/

section MultiRowResidual

/-- **Row-level Step (i)–(iii) Data for the Multi-Row Doubling Reduction**:
Unlike `Char3Prop33Closure.Prop33RowStepData` (which paired with fixed-`(E, J)` cancellation),
this pairs directly with **multi-row doubled cancellation** across `E`-classes (`J = J_r + E * t`). -/
structure Prop33MultiRowAtomicCore (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  /-- **Residual Atom A — Double-empty case (`u₀ = v₀ = 0`, `main.tex` lines 475–495)**. -/
  double_empty_bound :
    ∀ δ : ℚ, 0 < δ →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧
        ∀ κ > 0, ∃ (C₂ c : ℝ), 0 ≤ C₂ ∧ 0 < c ∧
          ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            singleRowSum F n (roughCutoff κ n) slope h 0 0 ≤
              C₁ * κ ^ 5 * modelAvoid h (smallPrimes (F := F) (roughCutoff κ n)) +
              C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))
  /-- **Residual Atom B — Positive-wedge multi-row Step (i)+(ii)+(iii-a) & doubled Step (iii-b)**
  (`√n ≤ v₀ - u₀`, `u₀ + v₀ ≤ (1 - δ) n`, `5 v₀ - u₀ ≤ (2 - δ) n`):
  Notice the crucial difference from Lane 2's `Prop33MinimalResidual`:
  the Stepanov cancellation bound is imposed on the **multi-row sum**
  `q^{-(u₀+v₀)} ∑_{(E, J) ∈ GoodRows} |𝔼_x μ(A) μ(C) g_j⁻¹ W₀ g_reg|`
  (matching `main.tex` line 903 & `singleRowSum_multi_row_doubling_bound`), NOT inside a single
  fixed row `(E, J)`! -/
  positive_wedge_multi_row_core :
    ∀ δ : ℚ, 0 < δ →
      ∃ (c_μ C_II C_III : ℝ), 0 < c_μ ∧ 0 ≤ C_II ∧ 0 ≤ C_III ∧
        ∀ κ > 0, ∃ (C_rem c_exp : ℝ), 0 ≤ C_rem ∧ 0 < c_exp ∧
          ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            ∀ u₀ v₀ : ℕ,
              u₀ ≤ v₀ →
              Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ) →
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) →
              5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) →
              let y := roughCutoff κ n
              ∃ GoodRows : Finset (F[X] × F[X]),
                GoodRows ⊆ admissibleRowPairs F y h u₀ v₀ ∧
                -- Step (i) bad-row sparsity (wired to `stepI_hayes_good_row_sparsity`)
                (((admissibleRowPairs F y h u₀ v₀ \ GoodRows).card : ℝ) /
                    (Fintype.card F : ℝ) ^ (u₀ + v₀) ≤
                  C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))) ∧
                ∃ D : (p : F[X] × F[X]) → Prop33RowStepData F n y slope h u₀ v₀ p,
                  (∀ p ∈ GoodRows,
                    (∀ x, c_μ * κ ^ 2 ≤ (D p).g_j x) ∧
                    (𝔼 x : V F (n - u₀ - v₀),
                      (if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                          rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                          Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                        (1 : ℝ) else 0) * |(D p).g x - (D p).g_j x| ≤
                      (c_μ * κ ^ 2) *
                        (C_II * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) +
                          C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10)))) ∧
                    ((𝔼 x : V F (n - u₀ - v₀),
                      ((D p).W₀ x -
                        if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                            rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                            Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                          (1 : ℝ) else 0) * (D p).g x) +
                     (𝔼 x : V F (n - u₀ - v₀), (D p).W₀ x * ((D p).g x - (D p).g_reg x)) ≤
                      (c_μ * κ ^ 2) *
                        (C_III * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) +
                          C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))))) ∧
                  -- Step (iii-b) Multi-row doubled collision + Stepanov bound (AFTER summing over `GoodRows`!)
                  ((Fintype.card F : ℝ) ^ (u₀ + v₀))⁻¹ *
                    ∑ p ∈ GoodRows,
                      |𝔼 x : V F (n - u₀ - v₀),
                        ((moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                          (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)) *
                        ((D p).g_j x)⁻¹ * (D p).W₀ x * (D p).g_reg x| ≤
                    C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))

/-- **Direct Multi-Row Bypass to `Prop33PolynomialSingleRowBridge`**:
Assembles `Prop33MultiRowAtomicCore F` directly into `Prop33PolynomialSingleRowBridge F`
(bypassing Lane 2's fixed-`(E, J)` `Prop33ThreeStepAtomicBridge` completely!), using
`stepIII_quantifier_safe_deweight_le` on every good row and summing the multi-row main term
outside `|·|`. -/
theorem Prop33MultiRowAtomicCore.toPolynomialSingleRowBridge
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Prop33MultiRowAtomicCore F) :
    Prop33PolynomialSingleRowBridge F := by
  refine ⟨fun δ hδ => ?_⟩
  obtain ⟨C1_0, hC1_0, h0Rest⟩ := H.double_empty_bound δ hδ
  obtain ⟨c_μ, C_II, C_III, hc_μ, hC_II, hC_III, hPRest⟩ := H.positive_wedge_multi_row_core δ hδ
  refine ⟨max C1_0 (C_II + C_III), le_max_of_le_left hC1_0, fun κ hκ => ?_⟩
  obtain ⟨C2_0, c_0, hC2_0, hc_0, h0Ev⟩ := h0Rest κ hκ
  obtain ⟨C_rem, c_exp, hC_rem, hc_exp, hPEv⟩ := hPRest κ hκ
  refine ⟨max C2_0 (4 * C_rem), min c_0 c_exp, le_max_of_le_left hC2_0, lt_min hc_0 hc_exp, ?_⟩
  filter_upwards [h0Ev, hPEv] with n hn0 hnP slope h hh u₀ v₀ huv hgap hsum h5
  let q : ℝ := (Fintype.card F : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hqpos : (0 : ℝ) < q := by linarith
  have hn10 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpow_mono : ∀ c : ℝ, min c_0 c_exp ≤ c →
      q ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤ q ^ (-(min c_0 c_exp) * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
    fun c hc => Real.rpow_le_rpow_of_exponent_le hq1 (by nlinarith)
  set y := roughCutoff κ n
  have hmav0 : 0 ≤ modelAvoid h (smallPrimes (F := F) y) := by
    unfold modelAvoid
    exact Finset.prod_nonneg fun π hπ => by
      have hm := mem_smallPrimes.mp hπ
      have hle := hitWeight_le_two_thirds hm.2.1 h (char3_two_lt_card F)
      unfold hitWeight at hle; linarith
  have habs_mu : ∀ f : F[X], |(moebius F f : ℝ)| ≤ 1 := fun f => by
    unfold moebius
    by_cases hs : Squarefree f
    · rw [hs.moebius_eq]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hs]; simp
  rcases hgap with ⟨rfl, rfl⟩ | hsqrt
  · -- Case 1: Double-empty `(u₀, v₀) = (0, 0)`.
    have hcard_pos : ((admissibleRowPairs F y h 0 0).card : ℝ) / q ^ (0 + 0) = 1 := by
      have hmem1 : ((1 : F[X]), (1 : F[X])) ∈ admissibleRowPairs F y h 0 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_,
          isCoprime_one_left, isCoprime_one_left, isCoprime_one_left⟩
        exact ⟨mem_roughAtDeg.mpr ⟨⟨monic_one, natDegree_one⟩, squarefree_one,
            fun π hπ hd => absurd (isUnit_of_dvd_one hd) hπ.2.1⟩,
          mem_roughAtDeg.mpr ⟨⟨monic_one, natDegree_one⟩, squarefree_one,
            fun π hπ hd => absurd (isUnit_of_dvd_one hd) hπ.2.1⟩⟩
      have heq1 : admissibleRowPairs F y h 0 0 = {(1, 1)} := by
        ext ⟨E, J⟩; simp only [Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun hp => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hmem1⟩
        obtain ⟨hE, hJ⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        exact ⟨eq_one_of_monic_natDegree_zero (mem_roughAtDeg.mp hE).1.1 (mem_roughAtDeg.mp hE).1.2,
               eq_one_of_monic_natDegree_zero (mem_roughAtDeg.mp hJ).1.1 (mem_roughAtDeg.mp hJ).1.2⟩
      rw [heq1, Finset.card_singleton]; simp
    rw [hcard_pos, mul_one]
    have h0 := hn0 slope h hh
    have h1 : C1_0 * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) ≤
        max C1_0 (C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hmav0
    have h2 : C2_0 * q ^ (-c_0 * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤
        max C2_0 (4 * C_rem) * q ^ (-(min c_0 c_exp) * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
      mul_le_mul (le_max_left _ _) (hpow_mono c_0 (min_le_left _ _))
        (Real.rpow_nonneg hqpos.le _) (le_max_of_le_left hC2_0)
    linarith
  · -- Case 2: Positive wedge `√n ≤ v₀ - u₀`.
    obtain ⟨GoodRows, hGsub, hBadDens, D, hGoodSpec, hMultiMain⟩ :=
      hnP slope h hh u₀ v₀ huv hsqrt hsum h5
    let Rrem : ℝ := C_rem * q ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))
    have hRrem0 : 0 ≤ Rrem := by dsimp only [Rrem]; positivity
    have hμ0 : 0 < c_μ * κ ^ 2 := by positivity
    let rowVal (p : F[X] × F[X]) : ℝ :=
      |𝔼 x : V F (n - u₀ - v₀),
        if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
            rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
            Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
          (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
            (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
        else 0|
    let mainVal (p : F[X] × F[X]) : ℝ :=
      |𝔼 x : V F (n - u₀ - v₀),
        ((moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
          (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)) *
        ((D p).g_j x)⁻¹ * (D p).W₀ x * (D p).g_reg x|
    have hgood_pt : ∀ p ∈ GoodRows,
        rowVal p ≤ (C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) +
          2 * Rrem + mainVal p := by
      intro p hp
      obtain ⟨hgj, hII, hIIIa⟩ := hGoodSpec p hp
      let s : V F (n - u₀ - v₀) → ℝ := fun x =>
        (moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
          (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)
      let indR : V F (n - u₀ - v₀) → ℝ := fun x =>
        if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
            rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
            Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
          (1 : ℝ) else 0
      have hs1 : ∀ x, |s x| ≤ 1 := fun x => by
        dsimp only [s]; rw [abs_mul]
        have h1 := habs_mu (rowA F n slope h p.1 p.2 x)
        have h2 := habs_mu (rowC F n slope h p.1 p.2 x)
        nlinarith [abs_nonneg (moebius F (rowA F n slope h p.1 p.2 x) : ℝ),
          abs_nonneg (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)]
      have hind0 : ∀ x, 0 ≤ indR x := fun x => by dsimp only [indR]; split_ifs <;> norm_num
      have hEq : rowVal p = |𝔼 x : V F (n - u₀ - v₀), s x * indR x| := by
        dsimp only [rowVal]; congr 1
        exact Finset.expect_congr rfl fun x _ => by dsimp only [s, indR]; split_ifs <;> ring
      rw [hEq]
      have hdw := stepIII_quantifier_safe_deweight_le s indR (D p).W₀ (D p).g (D p).g_j (D p).g_reg hμ0
        hs1 hind0 (D p).W₀_ge_ind (D p).g_nonneg hgj (D p).g_reg_nonneg (D p).g_reg_le
      have hsum_err :
          (𝔼 x : V F (n - u₀ - v₀), indR x * |(D p).g x - (D p).g_j x|) +
          (𝔼 x : V F (n - u₀ - v₀), ((D p).W₀ x - indR x) * (D p).g x) +
          (𝔼 x : V F (n - u₀ - v₀), (D p).W₀ x * ((D p).g x - (D p).g_reg x)) ≤
          (c_μ * κ ^ 2) * ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 2 * Rrem) := by
        linarith
      have hdiv : ((𝔼 x : V F (n - u₀ - v₀), indR x * |(D p).g x - (D p).g_j x|) +
          (𝔼 x : V F (n - u₀ - v₀), ((D p).W₀ x - indR x) * (D p).g x) +
          (𝔼 x : V F (n - u₀ - v₀), (D p).W₀ x * ((D p).g x - (D p).g_reg x))) / (c_μ * κ ^ 2) ≤
          (C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 2 * Rrem :=
        (div_le_iff₀ hμ0).mpr (by linarith)
      have hdw' : |𝔼 x : V F (n - u₀ - v₀), s x * indR x| ≤
          ((𝔼 x : V F (n - u₀ - v₀), indR x * |(D p).g x - (D p).g_j x|) +
           (𝔼 x : V F (n - u₀ - v₀), ((D p).W₀ x - indR x) * (D p).g x) +
           (𝔼 x : V F (n - u₀ - v₀), (D p).W₀ x * ((D p).g x - (D p).g_reg x))) / (c_μ * κ ^ 2) +
          mainVal p := by
        have hdw_rew : |𝔼 x : V F (n - u₀ - v₀), s x * indR x| ≤
            mainVal p + (c_μ * κ ^ 2)⁻¹ *
              ((𝔼 x : V F (n - u₀ - v₀), indR x * |(D p).g x - (D p).g_j x|) +
               (𝔼 x : V F (n - u₀ - v₀), ((D p).W₀ x - indR x) * (D p).g x) +
               (𝔼 x : V F (n - u₀ - v₀), (D p).W₀ x * ((D p).g x - (D p).g_reg x))) := by
          exact hdw
        rw [div_eq_mul_inv, mul_comm]; linarith
      linarith [hdw', hdiv]
    have hbad_pt : ∀ p : F[X] × F[X], rowVal p ≤ 1 := fun p => by
      dsimp only [rowVal]
      have habs : ∀ f : V F (n - u₀ - v₀) → ℝ, |𝔼 x, f x| ≤ 𝔼 x, |f x| := fun f => by
        rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div,
          Nat.abs_cast]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
      refine (habs _).trans ?_
      refine (Finset.expect_le_expect fun x _ => ?_).trans (le_of_eq (Fintype.expect_const _))
      split_ifs
      · rw [abs_mul]
        have h1 := habs_mu (rowA F n slope h p.1 p.2 x)
        have h2 := habs_mu (rowC F n slope h p.1 p.2 x)
        nlinarith [abs_nonneg (moebius F (rowA F n slope h p.1 p.2 x) : ℝ),
          abs_nonneg (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)]
      · simp
    have hcard_le : ((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀) ≤ 1 := by
      have hcard_r : ∀ d : ℕ, (roughAtDeg F d y).card ≤ (Fintype.card F) ^ d := fun d => by
        have hsub : roughAtDeg F d y ⊆ (Finset.univ : Finset (V F d)).image (fun v => X ^ d + v.1) := by
          intro E hE
          exact Finset.mem_image.mpr ⟨⟨E - X ^ d, (mem_M_iff_sub_X_pow_mem_V F).mp (mem_roughAtDeg.mp hE).1⟩,
            Finset.mem_univ _, by ring⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [card_V]))
      have hprod : (admissibleRowPairs F y h u₀ v₀).card ≤ (Fintype.card F) ^ (u₀ + v₀) := by
        rw [pow_add]
        exact (Finset.card_filter_le _ _).trans
          ((Finset.card_product _ _).le.trans (Nat.mul_le_mul (hcard_r u₀) (hcard_r v₀)))
      exact (div_le_one (pow_pos hqpos (u₀ + v₀))).mpr (by dsimp only [q]; exact_mod_cast hprod)
    have hsplit : (∑ p ∈ admissibleRowPairs F y h u₀ v₀, rowVal p) =
        (∑ p ∈ GoodRows, rowVal p) +
        (∑ p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, rowVal p) := by
      have := Finset.sum_sdiff hGsub (f := rowVal)
      linarith
    have hgood_sum : (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ GoodRows, rowVal p) ≤
        ((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀) *
          ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) +
        2 * Rrem + Rrem := by
      have h1 : (∑ p ∈ GoodRows, rowVal p) ≤
          (GoodRows.card : ℝ) *
            ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 2 * Rrem) +
          ∑ p ∈ GoodRows, mainVal p := by
        refine (Finset.sum_le_sum hgood_pt).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hGcard : (GoodRows.card : ℝ) ≤ ((admissibleRowPairs F y h u₀ v₀).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hGsub
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hqpos.le (u₀ + v₀)))
      rw [mul_add] at h2
      have h3 : (q ^ (u₀ + v₀))⁻¹ * ((GoodRows.card : ℝ) *
            ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) + 2 * Rrem)) ≤
          ((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀) *
            ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) + 2 * Rrem := by
        rw [div_eq_mul_inv, mul_add]
        have ha : (q ^ (u₀ + v₀))⁻¹ * ((GoodRows.card : ℝ) *
              ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y))) ≤
            ((admissibleRowPairs F y h u₀ v₀).card : ℝ) * (q ^ (u₀ + v₀))⁻¹ *
              ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) := by
          have hmul_le := mul_le_mul_of_nonneg_right hGcard
            (mul_nonneg (mul_nonneg (add_nonneg hC_II hC_III) (by positivity : 0 ≤ κ ^ 5)) hmav0)
          calc
            _ = (q ^ (u₀ + v₀))⁻¹ * ((GoodRows.card : ℝ) *
                  ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y))) := rfl
            _ ≤ (q ^ (u₀ + v₀))⁻¹ * (((admissibleRowPairs F y h u₀ v₀).card : ℝ) *
                  ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y))) :=
                mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr (pow_nonneg hqpos.le _))
            _ = _ := by ring
        have hb : (q ^ (u₀ + v₀))⁻¹ * ((GoodRows.card : ℝ) * (2 * Rrem)) ≤ 2 * Rrem := by
          have hGd : (GoodRows.card : ℝ) / q ^ (u₀ + v₀) ≤ 1 :=
            (div_le_div_of_nonneg_right hGcard (pow_nonneg hqpos.le _)).trans hcard_le
          calc
            _ = ((GoodRows.card : ℝ) / q ^ (u₀ + v₀)) * (2 * Rrem) := by ring
            _ ≤ 1 * (2 * Rrem) := mul_le_mul_of_nonneg_right hGd (by linarith)
            _ = _ := one_mul _
        linarith
      linarith [h2, h3, hMultiMain]
    have hbad_sum : (q ^ (u₀ + v₀))⁻¹ *
        (∑ p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, rowVal p) ≤ Rrem := by
      calc
        _ ≤ (q ^ (u₀ + v₀))⁻¹ *
              ∑ _p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hbad_pt p)
              (inv_nonneg.mpr (pow_nonneg hqpos.le _))
        _ = ((admissibleRowPairs F y h u₀ v₀ \ GoodRows).card : ℝ) / q ^ (u₀ + v₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv, mul_comm]
        _ ≤ Rrem := hBadDens
    have hsr : singleRowSum F n y slope h u₀ v₀ =
        (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ GoodRows, rowVal p) +
        (q ^ (u₀ + v₀))⁻¹ * (∑ p ∈ admissibleRowPairs F y h u₀ v₀ \ GoodRows, rowVal p) := by
      unfold singleRowSum
      rw [← mul_add, ← hsplit]
    have hm_le : ((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀) *
          ((C_II + C_III) * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y)) ≤
        max C1_0 (C_II + C_III) * κ ^ 5 *
          (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀)) *
          modelAvoid h (smallPrimes (F := F) y) := by
      have hfac_nn : 0 ≤ (((admissibleRowPairs F y h u₀ v₀).card : ℝ) / q ^ (u₀ + v₀)) *
          κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) :=
        mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hqpos.le (u₀ + v₀)))
          (pow_nonneg hκ.le 5)) hmav0
      have h := mul_le_mul_of_nonneg_right (le_max_right C1_0 (C_II + C_III)) hfac_nn
      linarith
    have hr_le : 4 * Rrem ≤
        max C2_0 (4 * C_rem) * q ^ (-(min c_0 c_exp) * (n : ℝ) ^ ((1 : ℝ) / 10)) := by
      calc
        4 * Rrem = (4 * C_rem) * q ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10)) := by dsimp only [Rrem]; ring
        _ ≤ max C2_0 (4 * C_rem) * q ^ (-(min c_0 c_exp) * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
            mul_le_mul (le_max_right _ _) (hpow_mono c_exp (min_le_right _ _))
              (Real.rpow_nonneg hqpos.le _) (le_max_of_le_left hC2_0)
    linarith [hsr, hgood_sum, hbad_sum, hm_le, hr_le]

/-- **Field #9 Reduction from `Prop33MultiRowAtomicCore F`**:
Matches the exact signature of `ConcreteChar3TwoEngineCore.concrete_prop33_single_row` over every
finite field `F` of characteristic 3, bypassing Lane 2's fixed-row `Prop33ThreeStepAtomicBridge`. -/
theorem concrete_prop33_single_row_of_multi_row_core
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : Prop33MultiRowAtomicCore F) :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)) :=
  concrete_prop33_single_row_of_polynomial_bridge H.toPolynomialSingleRowBridge

end MultiRowResidual

end

/-! ## Section 6: Axiom Audit (`#print axioms`) -/

#print axioms singleRowSum_multi_row_doubling_bound
#print axioms doubled_row_collision_and_stepanov_abs
#print axioms rowA_double_wronskian_formula
#print axioms rowA_wronskian_char3_mul_P
#print axioms rowA_wronskian_diff_identity
#print axioms rowA_moving_collision_prob_le
#print axioms short_class_fourier_L1_bound
#print axioms row_class_decomposition_by_E
#print axioms stepI_row_target_injective
#print axioms stepI_hayes_good_row_sparsity
#print axioms stepI_balanced_smooth_density_lower
#print axioms stepII_low_rank_short_class_measurable_overlap
#print axioms stepII_hayes_primeChart_density_lower
#print axioms stepII_low_rank_prime_annihilation_unconditional
#print axioms stepII_rank_adapted_rough_majorant
#print axioms stepII_rank_band_test_cross_eq_zero
#print axioms stepII_linear_rank_tail_bound
#print axioms prop33WronskianA_eq
#print axioms prop33WronskianA_shift_invariant
#print axioms stepIII_K1_linear_dvd_prob_eq
#print axioms stepIII_K1_small_prime_tail
#print axioms stepIII_greedy_period_packing
#print axioms stepIII_regular_K1_extract_unshared_prime
#print axioms Prop33MultiRowAtomicCore.toPolynomialSingleRowBridge
#print axioms concrete_prop33_single_row_of_multi_row_core

end OddTwin.Char3Prop33Complete
