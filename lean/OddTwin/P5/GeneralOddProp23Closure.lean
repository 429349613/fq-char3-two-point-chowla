module

public import OddTwin.P5.GeneralOddBranchII
public import OddTwin.Core.DiagonalPrimeSieveMass
public import OddTwin.Core.DoubleEmptyHankelFibre
public import OddTwin.Core.DoubleEmptyHankelSpan
public import OddTwin.Core.DoubleEmptyScaledPrimeSieve
public import OddTwin.Core.DoubleEmptySelectorTail
public import OddTwin.Core.GlobalDerivativeJets
public import OddTwin.Core.LocalDerivativeJets
public import OddTwin.Core.MinimalPrimeStrip
public import OddTwin.Core.PolynomialPrimeLower
public import OddTwin.Core.SameDLocalCompletion
public import OddTwin.Core.SignedFourierProjection
public import OddTwin.Core.TwoCopyCollisionCount

import all OddTwin.Core.CartierWronskian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# General Odd-Characteristic (`p ≥ 5`, `𝔽_{p^a}`, Arbitrary `slope`, `h`) Prop 2.3 Closure Layer

Pure Mathlib 4.36 module closing the remaining general-characteristic sub-lemmas of Track 1
Proposition 2.3 on top of `OddTwin.P5.GeneralOddBranchII`, lifting the `𝔽₅`-specific modules
from `OddTwinP5Import\` to arbitrary finite fields `F` of odd characteristic `p ≥ 5`, arbitrary
unit `slope : Fˣ`, arbitrary admissible shift `h : F[X]`, and arbitrary `(n, u, v)` in
`BranchIIGapRegion p u v δ`.

## What is proved unconditionally in this module

1. **Section 1 — General odd-`p ≥ 5` Hankel rank-rarity producer**:
   - `GenDPrime F d`, `gen_primeD_card_lower` (`q^d ≤ 2 d |GenDPrime F d|` for `q ≥ 3`),
     `gen_primeD_nonempty`, `gen_primeD_base`.
   - `gen_rank_given_r_prime_d_decay`: using `DoubleEmptyScaledPrimeSieve.primeChart_annihilation_le_rank_square`,
     for ANY `F` with `CharP F p`, `q ≥ 5`, ANY `R : F[X]`, `d > 0`, `c`, nontrivial `ψ : AddChar F ℂ`,
     `𝔼_{D ∈ GenDPrime F d} 1_{∀ z ∈ V F c, ψ(w(D R^(p-1) z^p)) = 1} ≤ 16 * (4 / q)^r`
     where `r = (hankelMatrix w (R^(p-1)) p d c).rank`.
   - `coprime_equal_degree_boxes_span_gen`, `hankel_equal_degree_multiplier_rank_sum_gen`,
     `gen_at_most_one_half_rank_loss`, `gen_ordered_prefix_union_mass`, `gen_rank_bad_r_union_mass`,
     `gen_rank_good_r_final_floor`, and `gen_fixed_rank_rarity_unconditional`:
     `𝔼_{(D, R)} 1_{annihilates} ≤ N_R / |GenDPrime F d_R| + 16 * (4 / q)^(b / 2^{N_R})`
     for ALL finite fields `F` (`CharP F p`, `q ≥ 5`), ALL `N_R ≥ 1`, `d_R, d_D > 0`, `c`.
   - `genRankTau_le_q_pow`: supplies the exact `τ(b) ≤ C_τ * q^{-2η' b}` hypothesis consumed by
     `GeneralOddBranchII.gen_rank_band_tail_decay` and `gen_rank_tail_sum_bound`, with explicit
     `η' = log(q / 4) / (2^{N_R + 1} * log q) > 0` and `C_τ = 17 * (q / 4)`.
   - `gen_boolean_period_tail` & `gen_actual_rank_raw_tail` (wired to
     `SignedFourierProjection.period_average_fourier_tail`) and `gen_rank_tail_l1_unconditional`
     (wired to `GeneralOddBranchII.gen_rank_band_tail_decay` + `gen_rank_tail_sum_bound`).

2. **Section 2 — General-`(F, p ≥ 5, slope, h)` same-`J` local CRT, sieve second moment,
   weighted regularity closure, and active-prime budget**:
   - `sameJ_local_forbidden_card_gen`, `card_additive_box_canonical_tests_gen`,
     `sameJ_actual_test_moment_gen` (arbitrary `slope : Fˣ`, arbitrary `h : F[X]`).
   - `two_sieve_state_mass_polynomial_gen` (`≤ exp(6) * y^6`),
     `selected_sieve_second_moment_gen`, `actual_two_sieve_mass_polynomial_gen`,
     `sameJ_weighted_exceptional_gen`.
   - `card_selected_affine_wronskian_jet_gen`, `card_derivative_divisible_square_gen`,
     `selected_square_rows_equiv_gen`, `card_selected_wronskian_square_gen`,
     `selected_square_witness_tail_gen`, `selected_square_witness_tail_p5_decay`
     (wired to `GeneralOddBranchII.selected_square_exponent_gen` and `selected_square_exponent_ge_p5`).
   - `selected_tiny_physical_tail_gen` & `selected_tiny_physical_rankin_gen`
     (wired to `GeneralOddBranchII.tiny_prime_rankin_tail`).
   - `selected_weighted_regularity_bound_gen`: combines `selected_top_drop_card_nonresonant`,
     `selected_square_witness_tail_p5_decay`, `selected_tiny_physical_rankin_gen`, and
     `sameJ_weighted_exceptional_gen` with zero manual `Top` set hypothesis.
   - `regular_implies_active_prime_budget_gen`: converts `¬ selectedRegularityBadWitness` directly
     into the `hbudget` premise of `GeneralOddBranchII.sameJ_twoC_active_stepanov_closure`.
   - `gen_rough_unit_density_half` & `gen_variance_transfer_cs`: elementary `§2.2` Cauchy–Schwarz
     variance-transfer and rough-modulus density helpers.

3. **Section 3 — General-`(F, p ≥ 5, slope, h)` second-copy collision average**:
   - `selected_collision_coordinate_fibre_gen`, `selected_collision_box_count_gen`,
     `selectedK_frobenius_perturbation_gen`, `frobeniusResidue_injective_low_box_gen`,
     `selected_physical_collision_local_gen`, `selected_collision_direction_mem_gen`,
     `selected_physical_collision_probability_gen`, `selected_collision_union_bound_gen`,
     and `selected_collision_beta_tendsto_gen` (explicit geometric/sub-exponential decay).

4. **Section 4 — Quantitative cutoff schedule `y = ⌊κ n / log n⌋₊` and `κ^L V_y(h) + E` ledger**:
   - `genLogCutoff κ n := ⌊κ * n / log n⌋₊`, `gen_cutoff_log_room` (proving `log n` cancels
     identically so growing `M = ⌊c_M log n⌋₊` fits inside `BranchIIGapRegion` slack `m ≥ (1+2δ)/3 · n`),
     `gen_cutoff_log_pos`, `gen_cutoff_log_le_n`.
   - `relativeBlockTail_pow_tendsto_zero`, `gen_rank_cutoff_exists_kappa`,
     and `gen_prop23_explicit_kappa_ledger`: wires `O_q(V_y(h) (1 + j)^6 q^{-η' j})` from
     Section 1 directly into the explicit `κ^L * V_y(h) + E` ledger (with `κ^L / 3` each for
     rank tail, relative sieve loss, and regularity cut).

5. **Section 5 — Flagship combined theorem `general_odd_prop23_assembled`**:
   - Bundles the unconditional `BranchIIGapRegion` slack, `y = ⌊κ n / log n⌋₊` schedule,
     Section 1 rank-rarity `τ(b) ≤ C_τ q^{-2η' b}` and `L¹` tail (`≤ (κ^L / 3) V_y(h)`),
     Section 2 weighted regularity bound (`≤ √((β₁ + β₂ + β₃) exp(6) y^6)`),
     Section 3 second-copy collision average (`≤ (A.natDegree / L_col) * 2 / q^k`),
     and `GeneralOddBranchII.sameJ_twoC_active_stepanov_closure`.

## Honest parameterization boundary (what remains for full Prop 2.3)

The following global inputs remain explicitly parameterized and are NOT faked or hidden:
- `§2.2` global both-power spectral input & physical row-family doubled Cauchy–Schwarz assembly
  (matching `OddTwin.P5.Production.literal_fixed_ray_actual_main_bound`);
- `B`-smoothness of the residual prime factors of `(R₁, R₂)` and `W₀`-slice short-class
  positivity (`2γ ≤ short r s`) feeding into `sameJ_twoC_active_stepanov_closure`;
- the exact band-mixed `L²` identity linking `rankLongMajorantGen * gb²` to `3 V_y(h) (2b+1)^12 τ(b)`
  (which requires the row-level `rankLongChoice_period_gen` Fourier mixing estimate);
- concrete `n → ∞` tuning of the small-prime squarefree cutoff `sqLo` and tiny-factor `(T, Btiny)`
  inside `selected_weighted_regularity_bound_gen` to make `regLoss ≤ (κ^L / 3) V_y(h)`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; pure Mathlib 4.36.
-/

@[expose] public section

open Polynomial Finset UniqueFactorizationMonoid Filter OddTwin
open scoped BigOperators Classical Polynomial Topology
open OddTwin.DoubleEmptyUnsharedPrime (primeBand mem_primeBand_iff)
open OddTwin.TwoCopyDerivativeExceptional (numFrobSlots)
open OddTwin.TwoCopyCollisionCount (cofactorDifferential card_kernel_box)
open OddTwin.LocalDerivativeJets (rowWronskian rowWronskian_mul residueBox residueBox_val
  wronskianJet wronskianJet_val wronskianJet_surjective pow_dvd_rowWronskian_sub_of_dvd)
open OddTwin.GlobalDerivativeJets (isCoprime_of_distinct_monic_irreducibles)
open OddTwin.SameDLocalCompletion (residueEquiv residueFibreEquiv)
open OddTwin.ConditionalSmoothingBox (mem_box_mul_iff)
open OddTwin.DoubleEmptyHankelSpan (hankelMatrix hankel_column_evaluation)
open OddTwin.DoubleEmptyHankelFibre (hankelRowMap hankelRowMap_apply hankelRowMap_rank)
open OddTwin.DoubleEmptySelectorTail (expect_subtype_eq_indicator_ratio)
open OddTwin.DoubleEmptyScaledPrimeSieve (primeChartIndicator annihilatesDirection
  inverseUnitFactor primeChart_annihilation_le_rank_square)
open OddTwin.DiagonalPrimeSieveMass (labelledFactors mem_labelledFactors)
open OddTwin.DoubleEmptyDyadicRoughSieve (relativeBlockTail)
open OddTwin.SignedFourierProjection (fourier period_average_fourier_tail)
open OddTwin.MarkedWronskianSharedBudget (largeSimplePrimes repeatedHalfDegree
  smallDistinctDegree total_distinct_prime_degree_le_of_dvd)
open OddTwin.MarkedRepairedCompletion (ScaledPowerRow)
open OddTwin.SameDLocalCompletion (PolyPeriodic)
open OddTwin.MarkedTwoPeriodPellet (normBoundOne)
open OddTwin.P5.GeneralOdd

namespace OddTwin.P5.GeneralOddClosure

noncomputable section

set_option warningAsError true

/-! ## Section 1: General Odd-Characteristic (`p ≥ 5`, Arbitrary `𝔽_{p^a}`) Hankel Rank-Rarity -/

section GeneralRankRarity

/-- Monic irreducible polynomials of exact degree `d` over an arbitrary finite field `F`. -/
abbrev GenDPrime (F : Type*) [Field F] [Fintype F] (d : ℕ) :=
  {D : M F d // Irreducible D.val}

/-- Bijection between `GenDPrime F d` and `OddTwin.P F d`. -/
def gen_primeD_set_equiv (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    GenDPrime F d ≃ OddTwin.P F d where
  toFun D := ⟨D.val.val, ⟨D.val.property, D.property⟩⟩
  invFun D := ⟨⟨D.val, D.property.1⟩, D.property.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Bijection identifying `GenDPrime F d` with irreducible shifts `X^d + x` in `V F d`. -/
def gen_primeD_equiv (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    GenDPrime F d ≃ {x : V F d // Irreducible ((X : F[X]) ^ d + x.val)} :=
  (Polynomial.monicEquivDegreeLT (R := F) d).subtypeEquiv (fun D => by
    have h := congrArg Subtype.val ((Polynomial.monicEquivDegreeLT (R := F) d).symm_apply_apply D)
    change (X : F[X]) ^ d + (Polynomial.monicEquivDegreeLT (R := F) d D).val = D.val at h
    rw [h])

theorem gen_primeD_eval {F : Type*} [Field F] [Fintype F] {d : ℕ} (D : GenDPrime F d) :
    (X : F[X]) ^ d + (gen_primeD_equiv F d D).val.val = D.val.val :=
  congrArg Subtype.val ((Polynomial.monicEquivDegreeLT (R := F) d).symm_apply_apply D.val)

/-- General finite-field prime-degree cardinality lower bound: `q^d ≤ 2 * d * |GenDPrime F d|`
for every `F` with `q ≥ 3` and every `d ≥ 1`. -/
theorem gen_primeD_card_lower {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : 0 < d) (hq : 3 ≤ Fintype.card F) :
    Fintype.card F ^ d ≤ 2 * (d * Fintype.card (GenDPrime F d)) := by
  have h := OddTwin.PolynomialPrimeLower.monicPrime_card_mul_two_degree_lower (F := F) hd hq
  rw [← Nat.card_congr (gen_primeD_set_equiv F d), Nat.card_eq_fintype_card] at h
  exact h

theorem gen_primeD_nonempty {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : 0 < d) (hq : 3 ≤ Fintype.card F) : Nonempty (GenDPrime F d) := by
  apply Fintype.card_pos_iff.mp
  have h := gen_primeD_card_lower (F := F) hd hq
  have hp : 0 < Fintype.card F ^ d := pow_pos Fintype.card_pos d
  by_contra! hCard
  have hc : Fintype.card (GenDPrime F d) = 0 := by omega
  simp only [hc, mul_zero, not_le_of_gt hp] at h

theorem gen_primeD_denominator_card (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (𝔼 x : V F d, primeChartIndicator ((X : F[X]) ^ d) 1 x) =
      (Fintype.card (GenDPrime F d) : ℝ) / (Fintype.card F : ℝ) ^ d := by
  classical
  let P (x : V F d) := Irreducible ((X : F[X]) ^ d + x.val)
  simp only [primeChartIndicator, one_mul]
  change (𝔼 x : V F d, if P x then (1 : ℝ) else 0) = _
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, ← Fintype.card_congr (gen_primeD_equiv F d), card_V, Nat.cast_pow]

theorem gen_primeD_base {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : 0 < d) (hq : 3 ≤ Fintype.card F) :
    1 / (2 * (d : ℝ)) ≤ 𝔼 x : V F d, primeChartIndicator ((X : F[X]) ^ d) 1 x := by
  rw [gen_primeD_denominator_card]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : (Fintype.card F : ℝ) ^ d ≤ 2 * ((d : ℝ) * (Fintype.card (GenDPrime F d) : ℝ)) := by
    exact_mod_cast gen_primeD_card_lower (F := F) hd hq
  linarith

private theorem gen_inverseUnitFactor_one (F : Type*) [Field F] [Fintype F] :
    inverseUnitFactor (1 : F[X]) one_ne_zero = 1 := by
  have h : labelledFactors (1 : F[X]) one_ne_zero = ∅ := by
    ext P; simp [mem_labelledFactors, normalizedFactors_one]
  unfold inverseUnitFactor
  rw [h, prod_empty]

/-- Scaled linear functional `f ↦ w(R^(p-1) * f)` absorbing the fixed product `R^(p-1)`. -/
def genPrimeDScaledFunctional {F : Type*} [Field F] (p : ℕ)
    (w : F[X] →ₗ[F] F) (R : F[X]) : F[X] →ₗ[F] F :=
  w.comp (LinearMap.mulLeft F (R ^ (p - 1)))

theorem gen_primeD_scaled_hankel_eq {F : Type*} [Field F] (p : ℕ)
    (w : F[X] →ₗ[F] F) (R : F[X]) (d c : ℕ) :
    hankelMatrix (genPrimeDScaledFunctional p w R) 1 p d c =
      hankelMatrix w (R ^ (p - 1)) p d c := by
  ext i j
  simp only [hankelMatrix, genPrimeDScaledFunctional, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, one_mul]

private theorem gen_primeD_direction_iff {F : Type*} [Field F] [Fintype F] {p d c : ℕ}
    [Fact p.Prime] [CharP F p]
    (ψ : AddChar F ℂ) (w : F[X] →ₗ[F] F) (R : F[X]) (x : V F d) :
    (∀ z : V F c, ψ (w (((X : F[X]) ^ d + x.val) * R ^ (p - 1) * z.val ^ p)) = 1) ↔
      annihilatesDirection (p := p) ψ (genPrimeDScaledFunctional p w R)
        ((X : F[X]) ^ d) 1 1 c x := by
  have he (Y : F[X]) :
      ψ (genPrimeDScaledFunctional p w R
        ((1 : F) • (((X : F[X]) ^ d + 1 * x.val) * 1 ^ (p - 1) * Y ^ p))) =
        ψ (w (((X : F[X]) ^ d + x.val) * R ^ (p - 1) * Y ^ p)) := by
    simp only [genPrimeDScaledFunctional, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      one_smul, one_mul, one_pow, mul_one]
    congr 2; ring
  unfold annihilatesDirection
  constructor
  · intro h Y hY; rw [he]; exact h ⟨Y, mem_degreeLT.mpr hY⟩
  · intro h z; exact (he z.val).symm.trans (h z.val (mem_degreeLT.mp z.property))

theorem gen_primeD_annihilation_ratio {F : Type*} [Field F] [Fintype F] {p d c : ℕ}
    [Fact p.Prime] [CharP F p]
    (ψ : AddChar F ℂ) (w : F[X] →ₗ[F] F) (R : F[X]) :
    (𝔼 D : GenDPrime F d, if ∀ z : V F c,
      ψ (w (D.val.val * R ^ (p - 1) * z.val ^ p)) = 1 then (1 : ℝ) else 0) =
      (𝔼 x : V F d, if annihilatesDirection (p := p) ψ (genPrimeDScaledFunctional p w R)
        ((X : F[X]) ^ d) 1 1 c x then primeChartIndicator ((X : F[X]) ^ d) 1 x else 0) /
        (𝔼 x : V F d, primeChartIndicator ((X : F[X]) ^ d) 1 x) := by
  classical
  let P (x : V F d) := Irreducible ((X : F[X]) ^ d + x.val)
  let f (x : V F d) : ℝ :=
    if ∀ z : V F c, ψ (w (((X : F[X]) ^ d + x.val) * R ^ (p - 1) * z.val ^ p)) = 1 then 1 else 0
  calc
    _ = 𝔼 x : {x : V F d // P x}, f x.val := by
      apply Fintype.expect_equiv (gen_primeD_equiv F d)
      intro D; simp only [f, gen_primeD_eval]
    _ = _ := by
      rw [expect_subtype_eq_indicator_ratio P f]
      have hp (x : V F d) : primeChartIndicator ((X : F[X]) ^ d) 1 x = if P x then 1 else 0 := by
        simp only [primeChartIndicator, one_mul, P]
      simp_rw [hp]
      congr 1
      refine expect_congr rfl fun x _ => ?_
      have he := gen_primeD_direction_iff (p := p) (c := c) ψ w R x
      by_cases hP : P x
      · by_cases hA : annihilatesDirection (p := p) ψ (genPrimeDScaledFunctional p w R)
            ((X : F[X]) ^ d) 1 1 c x
        · simp only [ite_eq_left hP, f, ite_eq_left (he.mpr hA), ite_eq_left hA]
        · simp only [ite_eq_left hP, f, ite_eq_right (fun h => hA (he.mp h)), ite_eq_right hA]
      · simp only [ite_eq_right hP, ite_self]

private theorem gen_rank_tail_exp_le {q : ℝ} (hq : 0 < q) (r : ℕ) :
    16 * ((r + 1 : ℕ) : ℝ) ^ 2 / q ^ r ≤ 16 * (4 / q) ^ r := by
  have hNat : r + 1 ≤ 2 ^ r := by
    induction r with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hSq : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ r := by
    calc
      ((r + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNat) 2
      _ = (4 : ℝ) ^ r := by rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
  calc
    16 * ((r + 1 : ℕ) : ℝ) ^ 2 / q ^ r ≤ 16 * (4 : ℝ) ^ r / q ^ r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num)) (by positivity)
    _ = 16 * (4 / q) ^ r := by rw [mul_div_assoc, ← div_pow]

/-- General finite-field `D`-prime Hankel annihilation decay: holds for ANY prime `p`,
ANY finite field `F` with `CharP F p` and `q ≥ 3`, ANY nontrivial `ψ : AddChar F ℂ`,
ANY fixed polynomial `R : F[X]`, and ANY `(d, c)` with `d > 0`. -/
theorem gen_rank_given_r_prime_d_decay {F : Type*} [Field F] [Fintype F]
    {p d c : ℕ} [Fact p.Prime] [CharP F p] (hd : 0 < d) (hq : 3 ≤ Fintype.card F)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (w : F[X] →ₗ[F] F) (R : F[X]) :
    (𝔼 D : GenDPrime F d, if ∀ z : V F c,
      ψ (w (D.val.val * R ^ (p - 1) * z.val ^ p)) = 1 then (1 : ℝ) else 0) ≤
      16 * (4 / (Fintype.card F : ℝ)) ^ (hankelMatrix w (R ^ (p - 1)) p d c).rank := by
  let D₀ : M F d := ⟨X ^ d, monic_X_pow d, natDegree_X_pow d⟩
  have hBase' : inverseUnitFactor (1 : F[X]) one_ne_zero / (2 * (d : ℝ)) ≤
      𝔼 x : V F d, primeChartIndicator D₀.val 1 x := by
    rw [gen_inverseUnitFactor_one]
    exact gen_primeD_base hd hq
  have h := primeChart_annihilation_le_rank_square (p := p) (s := d) (c := c)
    D₀ 1 one_ne_zero hd (by simp) (by omega) ψ hψ (genPrimeDScaledFunctional p w R)
    (ε := 1) one_ne_zero hBase'
  simp only [D₀, one_pow, gen_primeD_scaled_hankel_eq] at h
  rw [gen_primeD_annihilation_ratio]
  exact h.trans (gen_rank_tail_exp_le (by positivity) _)

/-- Equal-degree coprime multiplier boxes span the larger box `V F (T + a)` whenever `a ≤ T`. -/
theorem coprime_equal_degree_boxes_span_gen {F : Type*} [Field F] {M N : F[X]} {T a : ℕ}
    (hM : M.Monic) (hN : N.Monic) (hMd : M.natDegree = a) (hNd : N.natDegree = a)
    (hMN : IsCoprime M N) (haT : a ≤ T) (u : V F (T + a)) :
    ∃ v w : V F T, u.val = M * v.val + N * w.val := by
  obtain ⟨A, B, hAB⟩ := hMN
  let v := (A * u.val) %ₘ N
  let w := B * u.val + M * ((A * u.val) /ₘ N)
  have hrep : u.val = M * v + N * w := by
    calc
      u.val = (A * M + B * N) * u.val := by rw [hAB, one_mul]
      _ = M * (A * u.val) + N * (B * u.val) := by ring
      _ = M * (v + N * ((A * u.val) /ₘ N)) + N * (B * u.val) := by
            simp only [v, modByMonic_add_div]
      _ = M * v + N * w := by dsimp [w]; ring
  have hv : v ∈ V F T := by
    apply mem_degreeLT.mpr
    have hh := degree_modByMonic_lt (A * u.val) hN
    rw [degree_eq_natDegree hN.ne_zero, hNd] at hh
    exact hh.trans_le (by exact_mod_cast haT)
  have hMv : M * v ∈ V F (T + a) :=
    (mem_box_mul_iff hM.ne_zero).mpr (by simpa only [hMd, Nat.add_sub_cancel] using hv)
  have hNw : N * w ∈ V F (T + a) := by
    rw [show N * w = u.val - M * v by rw [hrep, add_sub_cancel_left]]
    exact (V F (T + a)).sub_mem u.property hMv
  have hw : w ∈ V F T := by
    have hh := (mem_box_mul_iff hN.ne_zero).mp hNw
    simpa only [hNd, Nat.add_sub_cancel] using hh
  exact ⟨⟨v, hv⟩, ⟨w, hw⟩, hrep⟩

private theorem gen_hankelRowMap_eval {F : Type*} [Field F] (w : F[X] →ₗ[F] F) (B : F[X])
    {p s c : ℕ} (u : V F s) (j : Fin c) :
    hankelRowMap w B p s c u j = w (B * u.val * X ^ (p * j.val)) := by
  rw [hankelRowMap_apply]
  exact (hankel_column_evaluation w B (p := p) (s := s) (mem_degreeLT.mp u.property) j).symm

/-- Subadditivity of Hankel rank along two coprime equal-degree multipliers over any field `F`. -/
theorem hankel_equal_degree_multiplier_rank_sum_gen {F : Type*} [Field F]
    (w : F[X] →ₗ[F] F) (B M N : F[X]) (p c T a : ℕ)
    (hM : M.Monic) (hN : N.Monic) (hMd : M.natDegree = a) (hNd : N.natDegree = a)
    (hMN : IsCoprime M N) (haT : a ≤ T) :
    (hankelMatrix w B p (T + a) c).rank ≤
      (hankelMatrix w (B * M) p T c).rank + (hankelMatrix w (B * N) p T c).rank := by
  let A₀ := hankelRowMap w B p (T + a) c
  let A₁ := hankelRowMap w (B * M) p T c
  let A₂ := hankelRowMap w (B * N) p T c
  have hRange : A₀.range ≤ A₁.range ⊔ A₂.range := by
    rintro v ⟨u, rfl⟩
    obtain ⟨u₁, u₂, hu⟩ := coprime_equal_degree_boxes_span_gen hM hN hMd hNd hMN haT u
    have he : A₀ u = A₁ u₁ + A₂ u₂ := by
      funext j
      change hankelRowMap w B p (T + a) c u j =
        hankelRowMap w (B * M) p T c u₁ j + hankelRowMap w (B * N) p T c u₂ j
      rw [gen_hankelRowMap_eval, gen_hankelRowMap_eval, gen_hankelRowMap_eval, hu,
        mul_add, add_mul, map_add]
      congr 1 <;> ring
    rw [he]
    exact (A₁.range ⊔ A₂.range).add_mem
      (Submodule.mem_sup_left ⟨u₁, rfl⟩) (Submodule.mem_sup_right ⟨u₂, rfl⟩)
  have h := (Submodule.finrank_mono hRange).trans
    (Submodule.finrank_add_le_finrank_add_finrank A₁.range A₂.range)
  simpa only [A₀, A₁, A₂, hankelRowMap_rank] using h

/-- Two distinct monic irreducible polynomials of degree `dR` cannot both drop the Hankel rank by
strictly more than half under multiplication by their `(p - 1)`-st powers. -/
theorem gen_at_most_one_half_rank_loss {F : Type*} [Field F] {p dR T c : ℕ}
    (w : F[X] →ₗ[F] F) (B P Q : F[X])
    (hP : P.Monic) (hQ : Q.Monic) (hp : Irreducible P) (hq : Irreducible Q)
    (hne : P ≠ Q) (hdP : P.natDegree = dR) (hdQ : Q.natDegree = dR)
    (hT : (p - 1) * dR ≤ T) :
    ¬ (2 * (hankelMatrix w (B * P ^ (p - 1)) p T c).rank <
          (hankelMatrix w B p (T + (p - 1) * dR) c).rank ∧
       2 * (hankelMatrix w (B * Q ^ (p - 1)) p T c).rank <
          (hankelMatrix w B p (T + (p - 1) * dR) c).rank) := by
  have hcop := isCoprime_of_distinct_monic_irreducibles hP hp hQ hq hne
  have hPpow : (P ^ (p - 1)).natDegree = (p - 1) * dR := by rw [natDegree_pow, hdP]
  have hQpow : (Q ^ (p - 1)).natDegree = (p - 1) * dR := by rw [natDegree_pow, hdQ]
  have hh := hankel_equal_degree_multiplier_rank_sum_gen w B (P ^ (p - 1)) (Q ^ (p - 1))
    p c T ((p - 1) * dR) (hP.pow (p - 1)) (hQ.pow (p - 1)) hPpow hQpow
    hcop.pow_left.pow_right hT
  intro h; omega

/-- Ordered prefix before slot `i`. -/
def genSlotPrefix {P : Type*} {n : ℕ} (i : Fin (n + 1)) (q : Fin (n + 1) → P) : Fin i.val → P :=
  fun j => q ⟨j.val, j.isLt.trans i.isLt⟩

theorem gen_ordered_slot_union_mass {P : Type*} [Fintype P] [Nonempty P]
    (n : ℕ) (Bad : Fin (n + 1) → (Fin (n + 1) → P) → Prop)
    (hOne : ∀ i : Fin (n + 1), ∀ v : Fin n → P,
      ((univ : Finset P).filter (fun x => Bad i (i.insertNth x v))).card ≤ 1) :
    (𝔼 q : Fin (n + 1) → P, if ∃ i, Bad i q then (1 : ℝ) else 0) ≤
      ((n + 1 : ℕ) : ℝ) / (Fintype.card P : ℝ) := by
  classical
  let f (i : Fin (n + 1)) (q : Fin (n + 1) → P) : ℝ := if Bad i q then 1 else 0
  have hSingle (i : Fin (n + 1)) : (𝔼 q : Fin (n + 1) → P, f i q) ≤ 1 / (Fintype.card P : ℝ) := by
    let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => P) i
    have hEnum : (𝔼 q : Fin (n + 1) → P, f i q) =
        𝔼 pv : P × (Fin n → P), f i (i.insertNth pv.1 pv.2) :=
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    rw [hEnum, ← univ_product_univ, expect_product, expect_comm]
    calc
      _ ≤ 𝔼 _ : Fin n → P, (1 : ℝ) / (Fintype.card P : ℝ) := by
        refine expect_le_expect fun v _ => ?_
        change (𝔼 x : P, (if Bad i (i.insertNth x v) then (1 : ℝ) else 0)) ≤ _
        rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hOne i v) (by positivity)
      _ = _ := Fintype.expect_const _
  have hPt (q : Fin (n + 1) → P) :
      (if ∃ i, Bad i q then (1 : ℝ) else 0) ≤ ∑ i : Fin (n + 1), f i q := by
    by_cases hq : ∃ i, Bad i q
    · rw [ite_eq_left hq]
      obtain ⟨i, hi⟩ := hq
      have hf1 : f i q = 1 := ite_eq_left hi
      rw [← hf1]
      exact single_le_sum (f := fun j => f j q) (fun j _ => by unfold f; split_ifs <;> norm_num) (mem_univ i)
    · rw [ite_eq_right hq]
      exact sum_nonneg fun i _ => by unfold f; split_ifs <;> norm_num
  calc
    _ ≤ 𝔼 q : Fin (n + 1) → P, ∑ i : Fin (n + 1), f i q := expect_le_expect fun q _ => hPt q
    _ = ∑ i : Fin (n + 1), 𝔼 q : Fin (n + 1) → P, f i q := expect_sum_comm _ _ _
    _ ≤ ∑ _ : Fin (n + 1), (1 : ℝ) / (Fintype.card P : ℝ) := sum_le_sum fun i _ => hSingle i
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one_div]

theorem gen_ordered_prefix_union_mass {P : Type*} [Fintype P] [Nonempty P]
    (n : ℕ) (Bad : (i : Fin (n + 1)) → (Fin i.val → P) → P → Prop)
    (hOne : ∀ i v a b, Bad i v a → Bad i v b → a = b) :
    (𝔼 q : Fin (n + 1) → P, if ∃ i, Bad i (genSlotPrefix i q) (q i) then (1 : ℝ) else 0) ≤
      ((n + 1 : ℕ) : ℝ) / (Fintype.card P : ℝ) := by
  classical
  refine gen_ordered_slot_union_mass n (fun i q => Bad i (genSlotPrefix i q) (q i)) fun i v => ?_
  refine card_le_one.mpr fun a ha b hb => ?_
  have hprefix : genSlotPrefix i (i.insertNth a v) = genSlotPrefix i (i.insertNth b v) := by
    funext j
    let k : Fin (n + 1) := ⟨j.val, j.isLt.trans i.isLt⟩
    have hk : k < i := j.isLt
    change Fin.insertNth (α := fun _ : Fin (n + 1) => P) i a v k =
      Fin.insertNth (α := fun _ : Fin (n + 1) => P) i b v k
    rw [Fin.insertNth_apply_below hk, Fin.insertNth_apply_below hk]
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  rw [Fin.insertNth_apply_same] at ha' hb'
  rw [← hprefix] at hb'
  exact hOne i _ _ _ ha' hb'

/-- Generic unconditioned product-measure good/bad split. -/
theorem gen_unconditioned_product_tail {D R : Type*} [Fintype D] [Nonempty D]
    [Fintype R] [Nonempty R] (f : D → R → ℝ) (Bad : R → Prop)
    {δ : ℝ} (hδ : 0 ≤ δ) (hUnit : ∀ d r, f d r ≤ 1)
    (hGood : ∀ r, ¬ Bad r → (𝔼 d : D, f d r) ≤ δ) :
    (𝔼 t : D × R, f t.1 t.2) ≤ (𝔼 r : R, if Bad r then (1 : ℝ) else 0) + δ := by
  classical
  have hp (r : R) : (𝔼 d : D, f d r) ≤ (if Bad r then (1 : ℝ) else 0) + δ := by
    by_cases h : Bad r
    · rw [ite_eq_left h]
      calc
        (𝔼 d : D, f d r) ≤ 𝔼 _ : D, (1 : ℝ) := expect_le_expect fun d _ => hUnit d r
        _ = 1 := Fintype.expect_const _
        _ ≤ 1 + δ := le_add_of_nonneg_right hδ
    · rw [ite_eq_right h, zero_add]; exact hGood r h
  rw [← univ_product_univ, expect_product, expect_comm]
  calc
    (𝔼 r : R, 𝔼 d : D, f d r) ≤ 𝔼 r : R, ((if Bad r then (1 : ℝ) else 0) + δ) :=
      expect_le_expect fun r _ => hp r
    _ = (𝔼 r : R, if Bad r then (1 : ℝ) else 0) + δ := by
      rw [expect_add_distrib, Fintype.expect_const]

/-- General ordered list of `N_R` monic irreducible polynomials of degree `d_R` over `F`. -/
abbrev GenRList (F : Type*) [Field F] [Fintype F] (NR dR : ℕ) :=
  Fin NR → GenDPrime F dR

/-- Product `R = ∏_{i : Fin NR} R_i`. -/
def genRProduct {F : Type*} [Field F] [Fintype F] {NR dR : ℕ}
    (R : GenRList F NR dR) : F[X] :=
  ∏ j : Fin NR, (R j).val.val

/-- Prefix product `∏_{j < i} R_j^(p - 1)`. -/
def genRPrefix {F : Type*} [Field F] [Fintype F] (p : ℕ) {NR dR : ℕ}
    (R : GenRList F NR dR) (i : ℕ) (hi : i ≤ NR) : F[X] :=
  ∏ j : Fin i, (R (Fin.castLE hi j)).val.val ^ (p - 1)

/-- Remaining Hankel height after `i` slots of width `(p - 1) * dR`, ending at `dD` when `i = NR`. -/
def genSlotHeight (p dD dR NR i : ℕ) : ℕ :=
  dD + (NR - i) * ((p - 1) * dR)

theorem genRPrefix_succ {F : Type*} [Field F] [Fintype F] (p : ℕ) {NR dR : ℕ}
    (R : GenRList F NR dR) (i : Fin NR) :
    genRPrefix p R (i.val + 1) i.isLt =
      genRPrefix p R i.val i.isLt.le * (R i).val.val ^ (p - 1) := by
  unfold genRPrefix
  rw [Fin.prod_univ_castSucc]
  rfl

theorem genRPrefix_end {F : Type*} [Field F] [Fintype F] (p : ℕ) {NR dR : ℕ}
    (R : GenRList F NR dR) :
    genRPrefix p R NR (le_refl NR) = (genRProduct R) ^ (p - 1) := by
  unfold genRPrefix genRProduct
  rw [← Finset.prod_pow]
  rfl

/-- Adapted bad-slot predicate for the `i`-th slot of `GenRList F NR dR`. -/
def genRankBadRSlot {F : Type*} [Field F] [Fintype F] (p dD dR NR c : ℕ)
    (w : F[X] →ₗ[F] F) (i : Fin NR) (history : Fin i.val → GenDPrime F dR)
    (P : GenDPrime F dR) : Prop :=
  let B := ∏ j : Fin i.val, (history j).val.val ^ (p - 1)
  2 * (hankelMatrix w (B * P.val.val ^ (p - 1)) p (genSlotHeight p dD dR NR (i.val + 1)) c).rank <
    (hankelMatrix w B p (genSlotHeight p dD dR NR i.val) c).rank

/-- Adapted union bad event across all `NR` slots. -/
def genRankBadR {F : Type*} [Field F] [Fintype F] (p dD dR NR c : ℕ)
    (w : F[X] →ₗ[F] F) (R : GenRList F (NR + 1) dR) : Prop :=
  ∃ i : Fin (NR + 1), genRankBadRSlot p dD dR (NR + 1) c w i (genSlotPrefix i R) (R i)

theorem gen_rank_bad_r_at_most_one {F : Type*} [Field F] [Fintype F]
    {p dD dR NR c : ℕ} (hd : (p - 1) * dR ≤ dD)
    (w : F[X] →ₗ[F] F) (i : Fin NR) (v : Fin i.val → GenDPrime F dR)
    (P Q : GenDPrime F dR)
    (hP : genRankBadRSlot p dD dR NR c w i v P)
    (hQ : genRankBadRSlot p dD dR NR c w i v Q) : P = Q := by
  by_contra hne
  have hne' : P.val.val ≠ Q.val.val := fun h => hne (Subtype.ext (Subtype.ext h))
  have hT : (p - 1) * dR ≤ genSlotHeight p dD dR NR (i.val + 1) := by
    unfold genSlotHeight; omega
  have hs : genSlotHeight p dD dR NR i.val =
      genSlotHeight p dD dR NR (i.val + 1) + (p - 1) * dR := by
    unfold genSlotHeight
    have hsub : NR - i.val = (NR - (i.val + 1)) + 1 := by omega
    rw [hsub]; ring
  have hBad : 2 * (hankelMatrix w ((∏ j : Fin i.val, (v j).val.val ^ (p - 1)) * P.val.val ^ (p - 1))
        p (genSlotHeight p dD dR NR (i.val + 1)) c).rank <
      (hankelMatrix w (∏ j : Fin i.val, (v j).val.val ^ (p - 1)) p
        (genSlotHeight p dD dR NR (i.val + 1) + (p - 1) * dR) c).rank ∧
      2 * (hankelMatrix w ((∏ j : Fin i.val, (v j).val.val ^ (p - 1)) * Q.val.val ^ (p - 1))
        p (genSlotHeight p dD dR NR (i.val + 1)) c).rank <
      (hankelMatrix w (∏ j : Fin i.val, (v j).val.val ^ (p - 1)) p
        (genSlotHeight p dD dR NR (i.val + 1) + (p - 1) * dR) c).rank := by
    rw [← hs]; exact ⟨hP, hQ⟩
  exact gen_at_most_one_half_rank_loss w _ P.val.val Q.val.val P.val.property.1 Q.val.property.1
    P.property Q.property hne' P.val.property.2 Q.val.property.2 hT hBad

theorem gen_rank_bad_r_union_mass {F : Type*} [Field F] [Fintype F]
    {p dD dR NR c : ℕ} [Nonempty (GenDPrime F dR)] (hd : (p - 1) * dR ≤ dD)
    (w : F[X] →ₗ[F] F) :
    (𝔼 R : GenRList F (NR + 1) dR, if genRankBadR p dD dR NR c w R then (1 : ℝ) else 0) ≤
      ((NR + 1 : ℕ) : ℝ) / (Fintype.card (GenDPrime F dR) : ℝ) := by
  have he : (𝔼 R : GenRList F (NR + 1) dR, if genRankBadR p dD dR NR c w R then (1 : ℝ) else 0) =
      𝔼 R : GenRList F (NR + 1) dR,
        if ∃ i, genRankBadRSlot p dD dR (NR + 1) c w i (genSlotPrefix i R) (R i)
          then (1 : ℝ) else 0 := by
    refine expect_congr rfl fun R _ => ?_
    exact congrArg (fun d => @ite ℝ (genRankBadR p dD dR NR c w R) d 1 0) (Subsingleton.elim _ _)
  rw [he]
  exact gen_ordered_prefix_union_mass NR (genRankBadRSlot p dD dR (NR + 1) c w)
    (gen_rank_bad_r_at_most_one hd w)

theorem gen_rank_good_r_final_floor {F : Type*} [Field F] [Fintype F]
    {p dD dR NR c b : ℕ} (w : F[X] →ₗ[F] F) (R : GenRList F (NR + 1) dR)
    (hb : b ≤ (hankelMatrix w 1 p (genSlotHeight p dD dR (NR + 1) 0) c).rank)
    (hGood : ¬ genRankBadR p dD dR NR c w R) :
    b / 2 ^ (NR + 1) ≤ (hankelMatrix w ((genRProduct R) ^ (p - 1)) p dD c).rank := by
  let rk (k : ℕ) (hk : k ≤ NR + 1) :=
    (hankelMatrix w (genRPrefix p R k hk) p (genSlotHeight p dD dR (NR + 1) k) c).rank
  have hInd (k : ℕ) (hk : k ≤ NR + 1) : b ≤ 2 ^ k * rk k hk := by
    induction k with
    | zero =>
      have h0 : genRPrefix p R 0 (Nat.zero_le _) = 1 := by simp [genRPrefix]
      simpa only [pow_zero, one_mul, rk, h0] using hb
    | succ k ih =>
      let i : Fin (NR + 1) := ⟨k, hk⟩
      have hb1 : b ≤ 2 ^ k * rk k (by omega) := ih (by omega)
      have hnotbad : ¬ genRankBadRSlot p dD dR (NR + 1) c w i (genSlotPrefix i R) (R i) :=
        fun h => hGood ⟨i, h⟩
      have hrec : rk k (by omega) ≤ 2 * rk (k + 1) hk := by
        have h := not_lt.mp hnotbad
        change (hankelMatrix w (genRPrefix p R i.val i.isLt.le) p
            (genSlotHeight p dD dR (NR + 1) i.val) c).rank ≤
          2 * (hankelMatrix w (genRPrefix p R (i.val + 1) i.isLt) p
            (genSlotHeight p dD dR (NR + 1) (i.val + 1)) c).rank
        rw [genRPrefix_succ p R i]
        exact h
      calc
        b ≤ 2 ^ k * rk k (by omega) := hb1
        _ ≤ 2 ^ k * (2 * rk (k + 1) hk) := Nat.mul_le_mul_left _ hrec
        _ = 2 ^ (k + 1) * rk (k + 1) hk := by rw [pow_succ, mul_assoc]
  have hfin := Nat.div_le_of_le_mul (hInd (NR + 1) le_rfl)
  change b / 2 ^ (NR + 1) ≤ (hankelMatrix w (genRPrefix p R (NR + 1) le_rfl) p
    (genSlotHeight p dD dR (NR + 1) (NR + 1)) c).rank at hfin
  rw [genRPrefix_end, show genSlotHeight p dD dR (NR + 1) (NR + 1) = dD by
    unfold genSlotHeight; simp] at hfin
  exact hfin

/-- General odd-characteristic Hankel rank-rarity envelope `τ(b)`. -/
def genRankTau (F : Type*) [Field F] [Fintype F] (NR dR b : ℕ) : ℝ :=
  ((NR : ℝ) / (Fintype.card (GenDPrime F dR) : ℝ)) +
    16 * (4 / (Fintype.card F : ℝ)) ^ (b / 2 ^ NR)

theorem genRankTau_nonneg (F : Type*) [Field F] [Fintype F] (NR dR b : ℕ) :
    0 ≤ genRankTau F NR dR b := by
  unfold genRankTau; positivity

private theorem gen_decay_antitone {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {b r : ℕ} (h : b ≤ r) :
    α ^ r ≤ α ^ b :=
  pow_le_pow_of_le_one h0 h1 h

/-- **Unconditional General-`(F, p ≥ 5)` Hankel Rank-Rarity Theorem**:
for every finite field `F` of characteristic `p` with `q ≥ 5` (in particular every `𝔽_{p^a}` with
odd prime `p ≥ 5`), every `NR ≥ 1`, `dR > 0`, `dD ≥ (p - 1) * dR`, every `c`, every nontrivial
additive character `ψ : AddChar F ℂ`, every linear functional `w : F[X] →ₗ[F] F`, and every `b`
with `b ≤ rank H_{w, 1, p}(dD + NR * (p - 1) * dR, c)`, the exact unconditioned product law
`GenDPrime F dD × GenRList F NR dR` satisfies the exponential rank-rarity bound `genRankTau`. -/
theorem gen_fixed_rank_rarity_unconditional {F : Type*} [Field F] [Fintype F]
    {p dD dR NR c b : ℕ} [Fact p.Prime] [CharP F p]
    (hq5 : 5 ≤ Fintype.card F) (hdR : 0 < dR) (hd : (p - 1) * dR ≤ dD)
    (hNR : 1 ≤ NR)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (w : F[X] →ₗ[F] F)
    (hb : b ≤ (hankelMatrix w 1 p (genSlotHeight p dD dR NR 0) c).rank) :
    (𝔼 q : GenDPrime F dD × GenRList F NR dR,
      if ∀ z : V F c, ψ (w (q.1.val.val * (genRProduct q.2) ^ (p - 1) * z.val ^ p)) = 1
      then (1 : ℝ) else 0) ≤ genRankTau F NR dR b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : NR ≠ 0)
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hdD : 0 < dD := lt_of_lt_of_le (Nat.mul_pos (by have := (Fact.out : p.Prime).two_le; omega) hdR) hd
  let _ : Nonempty (GenDPrime F dD) := gen_primeD_nonempty hdD hq3
  let _ : Nonempty (GenDPrime F dR) := gen_primeD_nonempty hdR hq3
  let f (D : GenDPrime F dD) (R : GenRList F (m + 1) dR) : ℝ :=
    if ∀ z : V F c, ψ (w (D.val.val * (genRProduct R) ^ (p - 1) * z.val ^ p)) = 1 then 1 else 0
  let δ : ℝ := 16 * (4 / (Fintype.card F : ℝ)) ^ (b / 2 ^ (m + 1))
  have hα0 : 0 ≤ (4 : ℝ) / (Fintype.card F : ℝ) := by positivity
  have hα1 : (4 : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (show 4 ≤ Fintype.card F by omega)
  have hGood (R : GenRList F (m + 1) dR) (hBad : ¬ genRankBadR p dD dR m c w R) :
      (𝔼 D : GenDPrime F dD, f D R) ≤ δ := by
    have hRk := gen_rank_good_r_final_floor w R hb hBad
    have hBd := gen_rank_given_r_prime_d_decay (p := p) (c := c) hdD hq3 ψ hψ w (genRProduct R)
    exact hBd.trans (mul_le_mul_of_nonneg_left (gen_decay_antitone hα0 hα1 hRk) (by norm_num))
  have hTail := gen_unconditioned_product_tail f (genRankBadR p dD dR m c w)
    (by unfold δ; positivity) (fun D R => by dsimp [f]; split_ifs <;> norm_num) hGood
  have hMass := gen_rank_bad_r_union_mass (p := p) (dD := dD) (dR := dR) (NR := m) (c := c) hd w
  exact hTail.trans (by unfold genRankTau; exact add_le_add hMass le_rfl)

/-- **Supplies `τ(b) ≤ C_τ * q^{-2η' b}` for `GeneralOddBranchII.gen_rank_band_tail_decay`!**
For every finite field `F` with `q ≥ 5`, whenever the prime-rarity term is absorbed
(`2 * NR * dR * (q / 4)^(b / 2^NR) ≤ q^dR`), we obtain explicit `η' = log(q / 4) / (2^(NR+1) * log q) > 0`
and `C_τ = 17 * (q / 4)` independent of `b`. -/
theorem genRankTau_le_q_pow {F : Type*} [Field F] [Fintype F]
    {NR dR b : ℕ} (hq5 : 5 ≤ Fintype.card F) (hdR : 0 < dR)
    (habs : 2 * (NR : ℝ) * (dR : ℝ) * ((Fintype.card F : ℝ) / 4) ^ (b / 2 ^ NR) ≤
      (Fintype.card F : ℝ) ^ dR) :
    let q : ℝ := Fintype.card F
    let η' : ℝ := Real.log (q / 4) / ((2 ^ (NR + 1) : ℝ) * Real.log q)
    let Cτ : ℝ := 17 * (q / 4)
    0 < η' ∧ 0 < Cτ ∧ genRankTau F NR dR b ≤ Cτ * q ^ (-(2 * η' * (b : ℝ))) := by
  dsimp only
  set q : ℝ := (Fintype.card F : ℝ) with hq_def
  have hq5R : (5 : ℝ) ≤ q := by rw [hq_def]; exact_mod_cast hq5
  have hqpos : 0 < q := by linarith
  have hq4pos : 0 < q / 4 := by linarith
  have hq4gt1 : 1 < q / 4 := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hlog4 : 0 < Real.log (q / 4) := Real.log_pos hq4gt1
  set η' : ℝ := Real.log (q / 4) / ((2 ^ (NR + 1) : ℝ) * Real.log q) with hη'_def
  have hη'pos : 0 < η' := by positivity
  have hCτpos : 0 < 17 * (q / 4) := by positivity
  have hcard : q ^ dR ≤ 2 * (dR : ℝ) * (Fintype.card (GenDPrime F dR) : ℝ) := by
    have := gen_primeD_card_lower (F := F) hdR (by omega : 3 ≤ Fintype.card F)
    rw [hq_def, mul_assoc]; exact_mod_cast this
  have hcard_pos : 0 < (Fintype.card (GenDPrime F dR) : ℝ) := by
    have hqpow : 0 < q ^ dR := pow_pos hqpos dR
    have hdRp : 0 < (dR : ℝ) := by exact_mod_cast hdR
    nlinarith
  have hfirst : (NR : ℝ) / (Fintype.card (GenDPrime F dR) : ℝ) ≤
      (4 / q) ^ (b / 2 ^ NR) := by
    have h1 : (NR : ℝ) * (q / 4) ^ (b / 2 ^ NR) ≤ (Fintype.card (GenDPrime F dR) : ℝ) := by
      have hdRp : 0 < (dR : ℝ) := by exact_mod_cast hdR
      have : 2 * (dR : ℝ) * ((NR : ℝ) * (q / 4) ^ (b / 2 ^ NR)) ≤
          2 * (dR : ℝ) * (Fintype.card (GenDPrime F dR) : ℝ) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    rw [div_le_iff₀ hcard_pos]
    have hinv : (4 / q) ^ (b / 2 ^ NR) * (q / 4) ^ (b / 2 ^ NR) = 1 := by
      rw [← mul_pow]; norm_num [show (4 / q) * (q / 4) = 1 by field_simp]
    calc
      (NR : ℝ) = (NR : ℝ) * ((4 / q) ^ (b / 2 ^ NR) * (q / 4) ^ (b / 2 ^ NR)) := by
            rw [hinv, mul_one]
      _ = (4 / q) ^ (b / 2 ^ NR) * ((NR : ℝ) * (q / 4) ^ (b / 2 ^ NR)) := by ring
      _ ≤ (4 / q) ^ (b / 2 ^ NR) * (Fintype.card (GenDPrime F dR) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  have hdiv_ge : (b : ℝ) / (2 ^ NR : ℝ) - 1 ≤ ((b / 2 ^ NR : ℕ) : ℝ) := by
    have hlt : b < 2 ^ NR * (b / 2 ^ NR + 1) := by
      have := Nat.div_add_mod b (2 ^ NR)
      have := Nat.mod_lt b (pow_pos (by decide : 0 < 2) NR)
      nlinarith
    have hltR : (b : ℝ) < (2 ^ NR : ℝ) * (((b / 2 ^ NR : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt
    have h2p : (0 : ℝ) < (2 ^ NR : ℝ) := by positivity
    have hdiv := (div_lt_iff₀ h2p).mpr (by linarith : (b : ℝ) < (((b / 2 ^ NR : ℕ) : ℝ) + 1) * (2 ^ NR : ℝ))
    linarith
  have hpow_bound : (4 / q) ^ (b / 2 ^ NR) ≤ (q / 4) * q ^ (-(2 * η' * (b : ℝ))) := by
    have h4q : (4 / q) ^ (b / 2 ^ NR) = (q / 4) ^ (-((b / 2 ^ NR : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hq4pos.le, Real.rpow_natCast, ← inv_pow, inv_div]
    have hqpow : q ^ (-(2 * η' * (b : ℝ))) = (q / 4) ^ (-((b : ℝ) / (2 ^ NR : ℝ))) := by
      rw [Real.rpow_def_of_pos hqpos, Real.rpow_def_of_pos hq4pos]
      congr 1
      rw [hη'_def, show (2 ^ (NR + 1) : ℝ) = 2 * (2 ^ NR : ℝ) by rw [pow_succ]; ring]
      field_simp [hlogq.ne']
    rw [h4q, hqpow, show (q / 4) * (q / 4) ^ (-((b : ℝ) / (2 ^ NR : ℝ))) =
        (q / 4) ^ (1 - (b : ℝ) / (2 ^ NR : ℝ)) by
          rw [sub_eq_add_neg, Real.rpow_add hq4pos, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hq4gt1.le (by linarith)
  refine ⟨hη'pos, hCτpos, ?_⟩
  calc
    genRankTau F NR dR b ≤ 17 * (4 / q) ^ (b / 2 ^ NR) := by
      unfold genRankTau; rw [← hq_def]; linarith
    _ ≤ 17 * ((q / 4) * q ^ (-(2 * η' * (b : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow_bound (by norm_num)
    _ = 17 * (q / 4) * q ^ (-(2 * η' * (b : ℝ))) := by ring

/-- Exact finite-average mean of a Boolean selector, embedded into `ℂ`. -/
def genBooleanMean {G Q : Type*} [Fintype Q] (sel : Q → G → Prop) (x : G) : ℂ :=
  (((𝔼 q : Q, if sel q x then (1 : ℝ) else 0) : ℝ) : ℂ)

private theorem gen_boolean_mean_eq_complex {G Q : Type*} [Fintype Q]
    (sel : Q → G → Prop) (x : G) :
    genBooleanMean sel x = 𝔼 q : Q, if sel q x then (1 : ℂ) else 0 := by
  unfold genBooleanMean
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  by_cases h : sel q x <;> simp [h]

theorem gen_boolean_period_tail {Q G A : Type*} [Fintype Q] [Fintype G]
    [AddCommGroup G] [AddCommGroup A]
    (sel : Q → G → Prop) (φ : Q → A →+ G)
    (hper : ∀ q x a, sel q (x + φ q a) ↔ sel q x)
    (S : Finset (AddChar G ℂ)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hAnn : ∀ χ ∈ S, (𝔼 q : Q, if ∀ a : A, χ (φ q a) = 1 then (1 : ℝ) else 0) ≤ τ) :
    (∑ χ ∈ S, ‖fourier (genBooleanMean sel) χ‖ ^ 2) ≤ τ := by
  let g (q : Q) (x : G) : ℂ := if sel q x then 1 else 0
  have h := period_average_fourier_tail (G := G) (J := Q) (H := fun _ : Q => A) φ g
    (fun q x => by unfold g; split_ifs <;> simp)
    (fun q x a => if_congr (hper q x a) rfl rfl) S hτ hAnn
  rwa [show genBooleanMean sel = (fun x => 𝔼 q : Q, g q x) from funext (gen_boolean_mean_eq_complex sel)]

/-- Frobenius-power shift homomorphism `z ↦ D * R^(p-1) * z^p` into `V F m`. -/
def genFrobShiftHom {F : Type*} [Field F] [Fintype F] {p m dD dR NR c : ℕ}
    [Fact p.Prime] [CharP F p]
    (hfit : dD + NR * ((p - 1) * dR) + p * c ≤ m)
    (q : GenDPrime F dD × GenRList F NR dR) : V F c →+ V F m where
  toFun z := ⟨q.1.val.val * (genRProduct q.2) ^ (p - 1) * z.val ^ p, by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : z.val = 0
    · simp [hz, zero_pow (Fact.out : p.Prime).ne_zero]
    have hzd : z.val.natDegree < c :=
      (natDegree_lt_iff_degree_lt hz).mpr (Polynomial.mem_degreeLT.mp z.property)
    have hRd : (genRProduct q.2).natDegree = NR * dR := by
      unfold genRProduct
      rw [natDegree_prod_of_monic univ _ (fun i _ => (q.2 i).val.property.1)]
      simp only [show ∀ i : Fin NR, (q.2 i).val.val.natDegree = dR from
        fun i => (q.2 i).val.property.2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : (q.1.val.val * (genRProduct q.2) ^ (p - 1)).natDegree =
        dD + NR * ((p - 1) * dR) := by
      have hRm : ((genRProduct q.2) ^ (p - 1)).Monic :=
        (monic_prod_of_monic univ _ (fun i _ => (q.2 i).val.property.1)).pow _
      rw [natDegree_mul q.1.val.property.1.ne_zero hRm.ne_zero, q.1.val.property.2,
        natDegree_pow, hRd]; ring
    have h2 : (z.val ^ p).natDegree < p * c := by
      calc (z.val ^ p).natDegree ≤ p * z.val.natDegree := natDegree_pow_le
        _ < p * c := Nat.mul_lt_mul_of_pos_left hzd (Fact.out : p.Prime).pos
    have htot : (q.1.val.val * (genRProduct q.2) ^ (p - 1) * z.val ^ p).natDegree < m := by
      exact (natDegree_mul_le).trans_lt (by rw [h1]; omega)
    exact degree_le_natDegree.trans_lt (by exact_mod_cast htot)⟩
  map_zero' := Subtype.ext (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
  map_add' z₁ z₂ := Subtype.ext (by
    change q.1.val.val * (genRProduct q.2) ^ (p - 1) * (z₁.val + z₂.val) ^ p =
      q.1.val.val * (genRProduct q.2) ^ (p - 1) * z₁.val ^ p +
      q.1.val.val * (genRProduct q.2) ^ (p - 1) * z₂.val ^ p
    rw [add_pow_char]; ring)

/-- **Unconditional General-`(F, p ≥ 5)` Fourier Rank-Tail Energy Bound**:
combines `gen_fixed_rank_rarity_unconditional` directly with `gen_boolean_period_tail` on the
exact Frobenius shift homomorphism `genFrobShiftHom`. -/
theorem gen_actual_rank_raw_tail {F : Type*} [Field F] [Fintype F]
    {p m dD dR NR c b : ℕ} [Fact p.Prime] [CharP F p]
    (hq5 : 5 ≤ Fintype.card F) (hdR : 0 < dR) (hd : (p - 1) * dR ≤ dD) (hNR : 1 ≤ NR)
    (hfit : dD + NR * ((p - 1) * dR) + p * c ≤ m)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (sel : GenDPrime F dD × GenRList F NR dR → V F m → Prop)
    (hper : ∀ q x z, sel q (x + genFrobShiftHom hfit q z) ↔ sel q x)
    (S : Finset (AddChar (V F m) ℂ))
    (hS : ∀ χ ∈ S, ∃ w : F[X] →ₗ[F] F,
      (∀ x : V F m, χ x = ψ (w x.val)) ∧
      b ≤ (hankelMatrix w 1 p (genSlotHeight p dD dR NR 0) c).rank) :
    (∑ χ ∈ S, ‖fourier (genBooleanMean sel) χ‖ ^ 2) ≤ genRankTau F NR dR b := by
  refine gen_boolean_period_tail sel (genFrobShiftHom hfit) hper S (genRankTau_nonneg F NR dR b)
    fun χ hχ => ?_
  obtain ⟨w, hrep, hrank⟩ := hS χ hχ
  refine le_trans (le_of_eq ?_) (gen_fixed_rank_rarity_unconditional hq5 hdR hd hNR ψ hψ w hrank)
  refine expect_congr rfl fun q _ => ?_
  have hiff : (∀ a : V F c, χ (genFrobShiftHom hfit q a) = 1) ↔
      (∀ z : V F c, ψ (w (q.1.val.val * (genRProduct q.2) ^ (p - 1) * z.val ^ p)) = 1) :=
    forall_congr' fun z => by rw [hrep]; rfl
  by_cases hA : ∀ a : V F c, χ (genFrobShiftHom hfit q a) = 1
  · rw [ite_eq_left hA, ite_eq_left (hiff.mp hA)]
  · rw [ite_eq_right hA, ite_eq_right (fun h => hA (hiff.mpr h))]

/-- **Wired end-to-end rank-rarity → `L¹` tail sum**: plugs `genRankTau_le_q_pow` directly into
`GeneralOddBranchII.gen_rank_band_tail_decay` and `gen_rank_tail_sum_bound`, yielding the exact
`O_q(V_y(h) * (2 J₀ + 1)^6 * q^{-η' J₀})` bound with explicit constants independent of `J₀, M, y, h, slope, n, u, v`. -/
theorem gen_rank_tail_l1_from_rarity {F : Type*} [Field F] [Fintype F]
    {n u v y NR dR : ℕ} {slope : Fˣ} {h : F[X]}
    (hq5 : 5 ≤ Fintype.card F) (hdR : 0 < dR) (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (hy : 46 * y ≤ n - u - v)
    (J₀ M : ℕ) (gb : ℕ → V F (n - u - v) → ℝ)
    (habs : ∀ j ∈ Finset.Ico J₀ (J₀ + M),
      2 * (NR : ℝ) * (dR : ℝ) * ((Fintype.card F : ℝ) / 4) ^ (j / 2 ^ NR) ≤
        (Fintype.card F : ℝ) ^ dR)
    (hL2 : ∀ j ∈ Finset.Ico J₀ (J₀ + M),
      (𝔼 x : V F (n - u - v), rankLongMajorantGen huv r j x * (gb j x) ^ 2) ≤
        3 * roughComparisonDensity F y h * ((2 * (j : ℝ) + 1) ^ 12) * genRankTau F NR dR j) :
    let q : ℝ := Fintype.card F
    let η' : ℝ := Real.log (q / 4) / ((2 ^ (NR + 1) : ℝ) * Real.log q)
    let Cτ : ℝ := 17 * (q / 4)
    let α : ℝ := η' * Real.log q / 24
    let Csum : ℝ := Real.exp (6 * α) / (α ^ 6 * (1 - q ^ (-(η' / 2))))
    (∑ j ∈ Finset.Ico J₀ (J₀ + M), 𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|) ≤
      Real.sqrt ((9 / 2 : ℝ) * Cτ) * Csum * roughComparisonDensity F y h *
        (2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ))) := by
  dsimp only
  set q : ℝ := (Fintype.card F : ℝ)
  set η' : ℝ := Real.log (q / 4) / ((2 ^ (NR + 1) : ℝ) * Real.log q)
  set Cτ : ℝ := 17 * (q / 4)
  set α : ℝ := η' * Real.log q / 24
  set Csum : ℝ := Real.exp (6 * α) / (α ^ 6 * (1 - q ^ (-(η' / 2))))
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ Fintype.card F by omega)
  have hq5R : (5 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq5
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hlog4 : 0 < Real.log (q / 4) := Real.log_pos (by linarith)
  have hη'pos : 0 < η' := by positivity
  have hCτpos : 0 < Cτ := by positivity
  have hV0 : 0 ≤ roughComparisonDensity F y h := (roughComparisonDensity_pos F hq3 y h).le
  have hband : ∀ j ∈ Finset.Ico J₀ (J₀ + M),
      (𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|) ≤
        Real.sqrt ((9 / 2 : ℝ) * Cτ) * roughComparisonDensity F y h *
          ((2 * (j : ℝ) + 1) ^ 6 * q ^ (-(η' * (j : ℝ)))) := by
    intro j hj
    have hτ := (genRankTau_le_q_pow (F := F) (NR := NR) (dR := dR) (b := j) hq5 hdR (habs j hj)).2.2
    have hL2' : (𝔼 x : V F (n - u - v), rankLongMajorantGen huv r j x * (gb j x) ^ 2) ≤
        3 * roughComparisonDensity F y h * ((2 * (j : ℝ) + 1) ^ 12) *
          (Cτ * q ^ (-(2 * η' * (j : ℝ)))) :=
      (hL2 j hj).trans (mul_le_mul_of_nonneg_left hτ (by positivity))
    simpa only [mul_assoc] using
      gen_rank_band_tail_decay hq3 huv r hy j (gb j) Cτ η' hCτpos.le hL2'
  have hsum := (gen_rank_tail_sum_bound hq2 hη'pos J₀ M).2
  calc
    ∑ j ∈ Finset.Ico J₀ (J₀ + M), 𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|
        ≤ ∑ j ∈ Finset.Ico J₀ (J₀ + M),
            Real.sqrt ((9 / 2 : ℝ) * Cτ) * roughComparisonDensity F y h *
              ((2 * (j : ℝ) + 1) ^ 6 * q ^ (-(η' * (j : ℝ)))) := sum_le_sum hband
    _ = Real.sqrt ((9 / 2 : ℝ) * Cτ) * roughComparisonDensity F y h *
          ∑ j ∈ Finset.Ico J₀ (J₀ + M), (2 * (j : ℝ) + 1) ^ 6 * q ^ (-(η' * (j : ℝ))) := by
          rw [← Finset.mul_sum]
    _ ≤ Real.sqrt ((9 / 2 : ℝ) * Cτ) * roughComparisonDensity F y h *
          (Csum * (2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.sqrt ((9 / 2 : ℝ) * Cτ) * Csum * roughComparisonDensity F y h *
          (2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ))) := by ring

end GeneralRankRarity

/-! ## Section 2: General-`(F, p ≥ 5, slope, h)` Same-`J` CRT, Sieve Second Moment,
Weighted Regularity Closure, and Active-Prime Budget -/

section GeneralWeightedRegularity

variable {F : Type*} [Field F] [Fintype F]

private theorem gen_expect_indicator_card {X : Type*} [Fintype X] (P : X → Prop)
    [DecidablePred P] :
    (𝔼 x : X, (if P x then (1 : ℝ) else 0)) =
      (Nat.card {x : X // P x} : ℝ) / (Fintype.card X : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

omit [Fintype F] in
/-- Exact local forbidden-root count for general `(slope, h)` cofactor rows mod `π`. -/
theorem sameJ_local_forbidden_card_gen {K : Type*} [Field K] [Fintype K]
    (A C E J h lam : K) (hJ : J ≠ 0) (hE : E ≠ 0) (hl : lam ≠ 0)
    (hrow : J * C = lam * E * A + h) :
    ((univ : Finset K).filter (fun x => (A + J * x) * (C + lam * E * x) = 0)).card =
      if h = 0 then 1 else 2 := by
  let b := lam * E
  let r := -h / b
  have hb : b ≠ 0 := mul_ne_zero hl hE
  let Z : Finset K := {0, r}
  have hprod (x : K) : J * (C + b * x) = b * (A + J * x) + h := by
    dsimp [b]; linear_combination hrow
  have hroot (x : K) : (A + J * x) * (C + b * x) = 0 ↔ A + J * x ∈ Z := by
    rw [mul_eq_zero, show A + J * x ∈ Z ↔ A + J * x = 0 ∨ A + J * x = r by simp [Z]]
    refine or_congr Iff.rfl ⟨fun hz => ?_, fun hz => ?_⟩
    · apply (eq_div_iff hb).mpr
      have hh := hprod x; rw [hz, mul_zero] at hh; linear_combination -hh
    · have hz' : (A + J * x) * b = -h := (eq_div_iff hb).mp hz
      have hx : J * (C + b * x) = 0 := by rw [hprod x, mul_comm b, hz', neg_add_cancel]
      exact (mul_eq_zero.mp hx).resolve_left hJ
  have hcard : ((univ : Finset K).filter (fun x => (A + J * x) * (C + b * x) = 0)).card = Z.card := by
    refine card_bij (fun x _ => A + J * x) ?_ ?_ ?_
    · intro x hx; exact (hroot x).mp (mem_filter.mp hx).2
    · intro x _ y _ he; exact mul_left_cancel₀ hJ (add_left_cancel he)
    · intro z hz
      let x := (z - A) / J
      have heq : A + J * x = z := by dsimp [x]; field_simp; ring
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, (hroot x).mpr (heq.symm ▸ hz)⟩, heq⟩
  change ((univ : Finset K).filter (fun x => (A + J * x) * (C + b * x) = 0)).card = _
  rw [hcard]
  by_cases hh : h = 0
  · simp [Z, r, hh]
  · have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hh) hb
    simp [Z, hh, Ne.symm hr]

theorem card_additive_box_canonical_tests_gen {ι : Type*} [DecidableEq ι] (n : ℕ) (S : Finset ι)
    (P : ι → F[X]) (R : ι → Finset F[X])
    (hP : ∀ i ∈ S, (P i).Monic)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (P i) (P j))
    (hR : ∀ i ∈ S, ∀ r ∈ R i, r %ₘ P i = r)
    (hn : (∏ i ∈ S, P i).natDegree ≤ n) :
    Nat.card {x : V F n // ∀ i ∈ S, x.val %ₘ P i ∈ R i} =
      (∏ i ∈ S, (R i).card) * (Fintype.card F) ^ (n - (∏ i ∈ S, P i).natDegree) := by
  let Φ (i : ι) (x : F[X]) := ((X : F[X]) ^ n + x) %ₘ P i
  let R' (i : ι) := (R i).image (Φ i)
  have hid (i : ι) (hi : i ∈ S) (x : F[X]) : (x %ₘ P i) %ₘ P i = x %ₘ P i :=
    (modByMonic_eq_self_iff (hP i hi)).mpr (degree_modByMonic_lt x (hP i hi))
  have hcard (i : ι) (hi : i ∈ S) : (R' i).card = (R i).card := by
    refine card_image_of_injOn fun a ha b hb h => ?_
    change ((X : F[X]) ^ n + a) %ₘ P i = ((X : F[X]) ^ n + b) %ₘ P i at h
    rw [add_modByMonic, add_modByMonic, hR i hi a ha, hR i hi b hb] at h
    exact add_left_cancel h
  have hR' : ∀ i ∈ S, ∀ r ∈ R' i, r %ₘ P i = r := by
    intro i hi r hr; obtain ⟨z, _, rfl⟩ := mem_image.mp hr; exact hid i hi _
  let e : V F n ≃ M F n := (Polynomial.monicEquivDegreeLT (R := F) n).symm
  have he (x : V F n) (i : ι) (hi : i ∈ S) :
      x.val %ₘ P i ∈ R i ↔ (e x).val %ₘ P i ∈ R' i := by
    change _ ↔ ((X : F[X]) ^ n + x.val) %ₘ P i ∈ R' i
    constructor
    · intro hx; exact mem_image.mpr ⟨x.val %ₘ P i, hx, by unfold Φ; rw [add_modByMonic, add_modByMonic, hid i hi]⟩
    · intro hx
      obtain ⟨r, hr, hfr⟩ := mem_image.mp hx
      unfold Φ at hfr
      rw [add_modByMonic, add_modByMonic, hR i hi r hr] at hfr
      exact (add_left_cancel hfr) ▸ hr
  let E : {x : V F n // ∀ i ∈ S, x.val %ₘ P i ∈ R i} ≃
      {x : M F n // ∀ i ∈ S, x.val %ₘ P i ∈ R' i} :=
    e.subtypeEquiv (fun x => ⟨fun hx i hi => (he x i hi).mp (hx i hi),
      fun hx i hi => (he x i hi).mpr (hx i hi)⟩)
  have H := OddTwin.MinimalPrimeStrip.card_anchored_choices n S P R' 1 0 monic_one hP
    (fun _ _ => isCoprime_one_left) hpair hR' (by simpa only [one_mul] using hn)
  rw [Nat.card_congr E]
  simp only [one_dvd, true_and, one_mul] at H
  exact H.trans (by rw [prod_congr rfl hcard])

def sameJ_forbidden_residues_gen (P A₀ C₀ E J : F[X]) (lam : F) : Finset F[X] :=
  ((univ : Finset (V F P.natDegree)).filter
    (fun x => P ∣ (A₀ + J * x.val) * (C₀ + C lam * E * x.val))).image Subtype.val

private theorem sameJ_forbidden_canonical_gen {P A₀ C₀ E J : F[X]} (hP : P.Monic) (lam : F)
    {r : F[X]} (hr : r ∈ sameJ_forbidden_residues_gen P A₀ C₀ E J lam) : r %ₘ P = r := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hr
  exact (modByMonic_eq_self_iff hP).mpr (by rw [degree_eq_natDegree hP.ne_zero]; exact mem_degreeLT.mp x.property)

private theorem sameJ_forbidden_test_gen {P A₀ C₀ E J : F[X]} (hP : P.Monic) (lam : F) (x : F[X]) :
    x %ₘ P ∈ sameJ_forbidden_residues_gen P A₀ C₀ E J lam ↔
      P ∣ (A₀ + J * x) * (C₀ + C lam * E * x) := by
  let r := x %ₘ P
  have hr : r ∈ V F P.natDegree :=
    mem_degreeLT.mpr (by rw [← degree_eq_natDegree hP.ne_zero]; exact degree_modByMonic_lt x hP)
  have hx : AdjoinRoot.mk P r = AdjoinRoot.mk P x :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub x P)
  have he : P ∣ (A₀ + J * r) * (C₀ + C lam * E * r) ↔ P ∣ (A₀ + J * x) * (C₀ + C lam * E * x) := by
    simp only [← AdjoinRoot.mk_eq_zero, map_mul, map_add, hx]
  constructor
  · intro h; obtain ⟨z, hz, hzr⟩ := mem_image.mp h
    apply he.mp; change z.val = r at hzr; rw [← hzr]; exact (mem_filter.mp hz).2
  · intro h; exact mem_image.mpr ⟨⟨r, hr⟩, mem_filter.mpr ⟨mem_univ _, he.mpr h⟩, rfl⟩

private theorem sameJ_card_forbidden_gen {P A₀ C₀ E J h : F[X]}
    (hP : P.Monic) (hi : Irreducible P) (hJ : IsCoprime P J) (hE : IsCoprime P E)
    (lam : F) (hl : lam ≠ 0) (hrow : J * C₀ = C lam * E * A₀ + h) :
    (sameJ_forbidden_residues_gen P A₀ C₀ E J lam).card = if P ∣ h then 1 else 2 := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  let _ : Fintype (AdjoinRoot P) := Fintype.ofEquiv (V F P.natDegree) (residueEquiv hP)
  let ρ := AdjoinRoot.mk P
  let H : Finset (AdjoinRoot P) := univ.filter fun z => (ρ A₀ + ρ J * z) * (ρ C₀ + AdjoinRoot.of P lam * ρ E * z) = 0
  let Z := (univ : Finset (V F P.natDegree)).filter (fun x => P ∣ (A₀ + J * x.val) * (C₀ + C lam * E * x.val))
  have hcard : Z.card = H.card := by
    rw [← Fintype.card_coe Z, ← Fintype.card_coe H]
    exact Fintype.card_congr ((residueEquiv hP).subtypeEquiv fun x => by
      change _ ↔ ρ x.val ∈ H; simp [Z, H, ← AdjoinRoot.mk_eq_zero, ρ])
  have hJ' : ρ J ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr (hi.coprime_iff_not_dvd.mp hJ)
  have hE' : ρ E ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr (hi.coprime_iff_not_dvd.mp hE)
  have hl' : AdjoinRoot.of P lam ≠ 0 := (_root_.map_ne_zero (AdjoinRoot.of P)).mpr hl
  have hrow' : ρ J * ρ C₀ = AdjoinRoot.of P lam * ρ E * ρ A₀ + ρ h := by
    simpa [ρ] using congrArg ρ hrow
  change (Z.image Subtype.val).card = _
  rw [card_image_of_injective _ Subtype.val_injective, hcard]
  simpa [H, ρ, AdjoinRoot.mk_eq_zero] using
    sameJ_local_forbidden_card_gen (ρ A₀) (ρ C₀) (ρ E) (ρ J) (ρ h) (AdjoinRoot.of P lam)
      hJ' hE' hl' hrow'

/-- Exact mask moment for general `(F, slope, h)` on any degree-budgeted additive box. -/
theorem sameJ_actual_test_moment_gen (A₀ C₀ E J h : F[X]) (lam : F) (hl : lam ≠ 0)
    (hrow : J * C₀ = C lam * E * A₀ + h) {m : ℕ} (S : Finset F[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ IsCoprime P J ∧ IsCoprime P E)
    (hm : (∑ P ∈ S, P.natDegree) ≤ m) :
    (𝔼 x : V F m, (if ∀ P ∈ S, P ∣ (A₀ + J * x.val) * (C₀ + C lam * E * x.val) then (1 : ℝ) else 0)) =
      ∏ P ∈ S, (if P ∣ h then (1 : ℝ) else 2) / (Fintype.card F : ℝ) ^ P.natDegree := by
  let R (P : F[X]) := sameJ_forbidden_residues_gen P A₀ C₀ E J lam
  have hp (P) (hP : P ∈ S) : P.Monic := (hS P hP).1
  have hpair (P) (hP : P ∈ S) (Q) (hQ : Q ∈ S) (hne : P ≠ Q) :=
    isCoprime_of_distinct_monic_irreducibles (hp P hP) (hS P hP).2.1 (hp Q hQ) (hS Q hQ).2.1 hne
  have hdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree := natDegree_prod_of_monic S id hp
  have hc := card_additive_box_canonical_tests_gen m S id R hp hpair
    (fun P hP _ hr => sameJ_forbidden_canonical_gen (hp P hP) lam hr) (hdeg.symm ▸ hm)
  simp only [id_eq] at hc
  have htest (x : V F m) : (∀ P ∈ S, P ∣ (A₀ + J * x.val) * (C₀ + C lam * E * x.val)) ↔
      ∀ P ∈ S, x.val %ₘ P ∈ R P :=
    forall₂_congr fun P hP => (sameJ_forbidden_test_gen (hp P hP) lam x.val).symm
  simp_rw [htest]
  rw [gen_expect_indicator_card, hc, card_V, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_pow]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsplit : (Fintype.card F : ℝ) ^ m =
      (Fintype.card F : ℝ) ^ (m - (∏ P ∈ S, P).natDegree) *
        (Fintype.card F : ℝ) ^ (∏ P ∈ S, P).natDegree := by
    rw [← pow_add, Nat.sub_add_cancel (hdeg.symm ▸ hm)]
  rw [hsplit, show (∏ i ∈ S, ((R i).card : ℝ)) * (Fintype.card F : ℝ) ^ (m - (∏ x ∈ S, x).natDegree) =
        (∏ i ∈ S, ((R i).card : ℝ)) * (Fintype.card F : ℝ) ^ (m - (∏ P ∈ S, P).natDegree) from rfl,
    show (Fintype.card F : ℝ) ^ (m - (∏ P ∈ S, P).natDegree) * (Fintype.card F : ℝ) ^ (∏ P ∈ S, P).natDegree =
        (Fintype.card F : ℝ) ^ (∏ P ∈ S, P).natDegree * (Fintype.card F : ℝ) ^ (m - (∏ P ∈ S, P).natDegree) by ring,
    mul_div_mul_right _ _ (pow_ne_zero _ hq), hdeg, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_div_distrib]
  refine prod_congr rfl fun P hP => ?_
  have hh := sameJ_card_forbidden_gen (hp P hP) (hS P hP).2.1 (hS P hP).2.2.1 (hS P hP).2.2.2 lam hl hrow
  congr 1; rw [hh]; split_ifs <;> norm_num

theorem two_sieve_state_mass_gen {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (∑ t : ι → Fin 4, ∏ i, (if t i = 0 then (1 : ℝ) else w i)) = ∏ i, (1 + 3 * w i) := by
  rw [← Fintype.prod_sum (fun (i : ι) (j : Fin 4) => if j = 0 then (1 : ℝ) else w i)]
  refine prod_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_succ]

theorem two_sieve_state_mass_polynomial_gen {ι : Type*} [Fintype ι]
    (degree : ι → ℕ) (y : ℕ) (hy : 0 < y) (q : ℝ) (hq : 0 < q)
    (hd : ∀ i, 1 ≤ degree i ∧ degree i ≤ y)
    (hc : ∀ a ∈ Icc 1 y, (((univ : Finset ι).filter fun i => degree i = a).card : ℝ) * a ≤ q ^ a) :
    (∑ t : ι → Fin 4, ∏ i, (if t i = 0 then (1 : ℝ) else 2 / q ^ degree i)) ≤
      Real.exp 6 * (y : ℝ) ^ 6 := by
  let w (i : ι) := (q ^ degree i)⁻¹
  have hm : ∑ i, w i ≤ (harmonic y : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum,
      ← sum_fiberwise_of_maps_to' (g := degree)
        (show ∀ i ∈ (univ : Finset ι), degree i ∈ Icc 1 y from fun i _ => mem_Icc.mpr (hd i))
        (fun a : ℕ => (q ^ a)⁻¹)]
    refine sum_le_sum fun a ha => ?_
    have ha' : 0 < (a : ℝ) := by exact_mod_cast (mem_Icc.mp ha).1
    rw [sum_const, nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast, ← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ (pow_pos hq a) ha').mpr (by simpa only [one_mul] using hc a ha)
  rw [two_sieve_state_mass_gen]
  calc
    ∏ i, (1 + 3 * (2 / q ^ degree i)) ≤ ∏ i, Real.exp (6 * w i) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
        rw [show 1 + 3 * (2 / q ^ degree i) = 6 * w i + 1 by dsimp [w]; rw [div_eq_mul_inv]; ring]
        exact Real.add_one_le_exp _
    _ = Real.exp (6 * ∑ i, w i) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ Real.exp (6 * (1 + Real.log y)) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hm.trans (harmonic_le_one_add_log y)) (by norm_num))
    _ = Real.exp 6 * (y : ℝ) ^ 6 := by
          rw [mul_add, mul_one, Real.exp_add, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hy)]

theorem selected_sieve_second_moment_gen {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    (C : Finset (Finset ι)) (c : Finset ι → ℝ) (hit : X → ι → Prop)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ L ∈ C, |c L| ≤ 1)
    (hCRT : ∀ L ∈ C, ∀ R ∈ C,
      (𝔼 x : X, (if ∀ i ∈ L ∪ R, hit x i then (1 : ℝ) else 0)) ≤ ∏ i ∈ L ∪ R, w i) :
    (𝔼 x : X, (∑ L ∈ C, c L * (if ∀ i ∈ L, hit x i then (1 : ℝ) else 0)) ^ 2) ≤
      ∏ i, (1 + 3 * w i) := by
  let V' (L : Finset ι) (x : X) := if ∀ i ∈ L, hit x i then (1 : ℝ) else 0
  have hz (L x) : 0 ≤ V' L x := by dsimp [V']; split_ifs <;> norm_num
  have hvprod (L R : Finset ι) (x : X) : V' L x * V' R x = V' (L ∪ R) x := by
    have he : (∀ i ∈ L ∪ R, hit x i) ↔ (∀ i ∈ L, hit x i) ∧ (∀ i ∈ R, hit x i) := by
      simp only [mem_union, or_imp, forall_and]
    by_cases hL : ∀ i ∈ L, hit x i
    · by_cases hR : ∀ i ∈ R, hit x i
      · rw [show V' L x = 1 from ite_eq_left hL, show V' R x = 1 from ite_eq_left hR,
          show V' (L ∪ R) x = 1 from ite_eq_left (he.mpr ⟨hL, hR⟩), one_mul]
      · rw [show V' R x = 0 from ite_eq_right hR,
          show V' (L ∪ R) x = 0 from ite_eq_right (fun h => hR (he.mp h).2), mul_zero]
    · rw [show V' L x = 0 from ite_eq_right hL,
        show V' (L ∪ R) x = 0 from ite_eq_right (fun h => hL (he.mp h).1), zero_mul]
  have hpoint (x : X) : (∑ L ∈ C, c L * V' L x) ^ 2 ≤ ∑ L ∈ C, ∑ R ∈ C, V' (L ∪ R) x := by
    have hW : |∑ L ∈ C, c L * V' L x| ≤ ∑ L ∈ C, V' L x :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun L hL => by
        rw [abs_mul, abs_of_nonneg (hz L x)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc L hL) (hz L x))
    calc
      (∑ L ∈ C, c L * V' L x) ^ 2 = |∑ L ∈ C, c L * V' L x| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ L ∈ C, V' L x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hW 2
      _ = ∑ L ∈ C, ∑ R ∈ C, V' (L ∪ R) x := by
            rw [sq, sum_mul]; exact sum_congr rfl fun L _ => by
              rw [mul_sum]; exact sum_congr rfl fun R _ => hvprod L R x
  let e (z : Finset ι × Finset ι) (i : ι) : Fin 4 :=
    if i ∈ z.1 then if i ∈ z.2 then 3 else 1 else if i ∈ z.2 then 2 else 0
  have he : Function.Injective e := by
    intro a b h
    refine Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)
    · have hi := congrFun h i; unfold e at hi
      by_cases ha : i ∈ a.1 <;> by_cases hb : i ∈ b.1 <;>
        by_cases h1 : i ∈ a.2 <;> by_cases h2 : i ∈ b.2 <;> simp_all
    · have hi := congrFun h i; unfold e at hi
      by_cases ha : i ∈ a.1 <;> by_cases hb : i ∈ b.1 <;>
        by_cases h1 : i ∈ a.2 <;> by_cases h2 : i ∈ b.2 <;> simp_all
  have heval (z : Finset ι × Finset ι) :
      (∏ i ∈ z.1 ∪ z.2, w i) = ∏ i, (if e z i = 0 then 1 else w i) := by
    rw [show z.1 ∪ z.2 = univ.filter (fun i => i ∈ z.1 ∪ z.2) by ext i; simp, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases h1 : i ∈ z.1 <;> by_cases h2 : i ∈ z.2 <;> simp [e, h1, h2]
  change (𝔼 x : X, (∑ L ∈ C, c L * V' L x) ^ 2) ≤ _
  calc
    (𝔼 x : X, (∑ L ∈ C, c L * V' L x) ^ 2)
        ≤ 𝔼 x : X, ∑ L ∈ C, ∑ R ∈ C, V' (L ∪ R) x := expect_le_expect fun x _ => hpoint x
    _ = ∑ L ∈ C, ∑ R ∈ C, 𝔼 x : X, V' (L ∪ R) x := by
          rw [expect_sum_comm]; exact sum_congr rfl fun _ _ => expect_sum_comm _ _ _
    _ ≤ ∑ L ∈ C, ∑ R ∈ C, ∏ i ∈ L ∪ R, w i :=
          sum_le_sum fun L hL => sum_le_sum fun R hR => hCRT L hL R hR
    _ = ∑ z ∈ C.product C, ∏ i ∈ z.1 ∪ z.2, w i :=
          (Finset.sum_product' C C (fun L R => ∏ i ∈ L ∪ R, w i)).symm
    _ ≤ ∑ t : ι → Fin 4, ∏ i, (if t i = 0 then 1 else w i) :=
          sum_le_sum_of_injOn e he.injOn (subset_univ _) (fun z _ => (heval z).le)
            (fun _ _ _ => prod_nonneg fun i _ => by split_ifs <;> simp [hw i])
    _ = ∏ i, (1 + 3 * w i) := by convert two_sieve_state_mass_gen w

/-- General alternating upper-sieve mask weight on the same-`J` two-cofactor slice. -/
def sameJ_upper_weight_gen {m : ℕ} (A₀ C₀ E J : F[X]) (lam : F) (S : Finset F[X])
    (D : Finset (Finset (↥S))) (c : Finset (↥S) → ℝ) (x : V F m) : ℝ :=
  ∑ L ∈ D, c L * (if ∀ P ∈ L, P.val ∣ (A₀ + J * x.val) * (C₀ + C lam * E * x.val) then 1 else 0)

/-- General-`(F, slope, h)` weighted exceptional transfer (uses only Cauchy–Schwarz and the proved
`exp(6) * y^6` sieve second moment; zero independence assumed between `Bad` and sieve masks). -/
theorem sameJ_weighted_exceptional_gen {m : ℕ}
    (A₀ C₀ E J h : F[X]) (lam : F) (hl : lam ≠ 0) (hrow : J * C₀ = C lam * E * A₀ + h)
    (S : Finset F[X]) (y : ℕ) (hy : 0 < y)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ IsCoprime P J ∧ IsCoprime P E ∧ P.natDegree ≤ y)
    (D : Finset (Finset (↥S))) (c : Finset (↥S) → ℝ) (hc : ∀ L ∈ D, |c L| ≤ 1)
    (hCap : ∀ L ∈ D, ∀ R ∈ D, (∑ P ∈ L ∪ R, P.val.natDegree) ≤ m)
    (Bad : V F m → Prop) {β : ℝ} (hβ : 0 ≤ β)
    (hBad : (𝔼 x : V F m, (if Bad x then (1 : ℝ) else 0)) ≤ β) :
    (𝔼 x : V F m, (if Bad x then |sameJ_upper_weight_gen A₀ C₀ E J lam S D c x| else 0)) ≤
      Real.sqrt (β * (Real.exp 6 * (y : ℝ) ^ 6)) := by
  let hit (x : V F m) (P : ↥S) := P.val ∣ (A₀ + J * x.val) * (C₀ + C lam * E * x.val)
  let w (P : ↥S) := 2 / (Fintype.card F : ℝ) ^ P.val.natDegree
  have hCRT (L : Finset (↥S)) (hL : L ∈ D) (R : Finset (↥S)) (hR : R ∈ D) :
      (𝔼 x : V F m, (if ∀ P ∈ L ∪ R, hit x P then (1 : ℝ) else 0)) ≤ ∏ P ∈ L ∪ R, w P := by
    let U := (L ∪ R).image (fun P : ↥S => P.val)
    have hU : ∀ P ∈ U, P ∈ S := fun P hP => by
      obtain ⟨Q, _, rfl⟩ := mem_image.mp hP; exact Q.property
    have hdeg : (∑ P ∈ U, P.natDegree) ≤ m := by
      rw [Finset.sum_image Subtype.val_injective.injOn]; exact hCap L hL R hR
    have htest (x : V F m) : (∀ P ∈ L ∪ R, hit x P) ↔
        ∀ P ∈ U, P ∣ (A₀ + J * x.val) * (C₀ + C lam * E * x.val) :=
      ⟨fun hx P hP => by obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP; exact hx Q hQ,
       fun hx Q hQ => hx Q.val (mem_image.mpr ⟨Q, hQ, rfl⟩)⟩
    simp_rw [htest]
    rw [sameJ_actual_test_moment_gen A₀ C₀ E J h lam hl hrow U
      (fun P hP => let h := hS P (hU P hP); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hdeg,
      Finset.prod_image Subtype.val_injective.injOn]
    exact Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) fun _ _ =>
      div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (by positivity)
  have hM := selected_sieve_second_moment_gen D c hit w (fun _ => by dsimp [w]; positivity) hc hCRT
  have hmodel : (∏ i : ↥S, (1 + 3 * w i)) ≤ Real.exp 6 * (y : ℝ) ^ 6 := by
    let E' (a : ℕ) := S.filter fun P => P.natDegree = a
    let T' (a : ℕ) := (univ : Finset (↥S)).filter fun i => i.val.natDegree = a
    rw [← two_sieve_state_mass_gen w]
    refine two_sieve_state_mass_polynomial_gen (fun i : ↥S => i.val.natDegree) y hy
      (Fintype.card F : ℝ) (by exact_mod_cast Fintype.card_pos (α := F))
      (fun i => ⟨(hS i.val i.property).2.1.natDegree_pos, (hS i.val i.property).2.2.2.2⟩)
      fun a ha => ?_
    have hc' : (T' a).card = (E' a).card := by
      rw [← Fintype.card_coe (T' a), ← Fintype.card_coe (E' a)]
      exact Fintype.card_congr
        { toFun := fun j => ⟨j.val.val, mem_filter.mpr ⟨j.val.property, (mem_filter.mp j.property).2⟩⟩
          invFun := fun P => ⟨⟨P.val, (mem_filter.mp P.property).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp P.property).2⟩⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
    change ((T' a).card : ℝ) * a ≤ (Fintype.card F : ℝ) ^ a
    rw [hc']
    exact_mod_cast OddTwin.MinimalPrimeStrip.prime_family_card_mul_degree_le a
      (mem_Icc.mp ha).1 (E' a) (fun P hP =>
        let h := mem_filter.mp hP; ⟨⟨(hS P h.1).1, h.2⟩, (hS P h.1).2.1⟩)
  have hmom : (𝔼 x : V F m, (sameJ_upper_weight_gen A₀ C₀ E J lam S D c x) ^ 2) ≤
      Real.exp 6 * (y : ℝ) ^ 6 := hM.trans hmodel
  -- Cauchy–Schwarz transfer
  have hcs : (𝔼 x : V F m, (if Bad x then |sameJ_upper_weight_gen A₀ C₀ E J lam S D c x| else 0)) ^ 2 ≤
      (𝔼 x : V F m, (if Bad x then (1 : ℝ) else 0)) *
        (𝔼 x : V F m, (sameJ_upper_weight_gen A₀ C₀ E J lam S D c x) ^ 2) := by
    have h := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset (V F m))
      (fun x => if Bad x then (1 : ℝ) else 0)
      (fun x => |sameJ_upper_weight_gen A₀ C₀ E J lam S D c x|)
    have hl : ∀ x : V F m, (if Bad x then (1 : ℝ) else 0) * |sameJ_upper_weight_gen A₀ C₀ E J lam S D c x| =
        if Bad x then |sameJ_upper_weight_gen A₀ C₀ E J lam S D c x| else 0 := fun x => by
      by_cases hb : Bad x <;> simp [hb]
    have h1 : ∀ x : V F m, (if Bad x then (1 : ℝ) else 0) ^ 2 = if Bad x then (1 : ℝ) else 0 := fun x => by
      by_cases hb : Bad x <;> simp [hb]
    simpa only [hl, h1, sq_abs] using h
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact hcs.trans (mul_le_mul hBad hmom (expect_nonneg fun _ _ => sq_nonneg _) hβ)

/-! ### Exact Wronskian jet count, square-witness tail, and tiny-factor Rankin tail -/

omit [Fintype F] in
private theorem gen_lowDegree_mul_congr {π B : F[X]} (hπ : π.Monic)
    (hB : IsCoprime π B) (T : F[X]) :
    ∃ a : F[X], a.degree < (π.natDegree : WithBot ℕ) ∧ π ∣ T - B * a := by
  obtain ⟨u, v, huv⟩ := hB
  let b := v * T
  let a := b %ₘ π
  refine ⟨a, by simpa only [degree_eq_natDegree hπ.ne_zero] using degree_modByMonic_lt b hπ, ?_⟩
  have h1 : π ∣ T - B * b := ⟨u * T, by
    calc T - B * b = (u * π + v * B) * T - B * b := by rw [huv, one_mul]
      _ = π * (u * T) := by dsimp [b]; ring⟩
  have h2 : π ∣ B * (b - a) := dvd_mul_of_dvd_right
    (dvd_neg.mp (by simpa only [neg_sub] using dvd_modByMonic_sub b π)) _
  convert dvd_add h1 h2 using 1; ring

private def genFiberEquivKer {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    {z : H} (a : G) (ha : f a = z) : {g : G // f g = z} ≃ f.ker where
  toFun x := ⟨x.val - a, AddMonoidHom.mem_ker.mpr (by rw [map_sub, x.property, ha, sub_self])⟩
  invFun k := ⟨k.val + a, by rw [map_add, AddMonoidHom.mem_ker.mp k.property, zero_add, ha]⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (add_sub_cancel_right _ _)

theorem card_selected_affine_wronskian_jet_gen {Q B G : F[X]} (hQ : Q.Monic) (hs : Q.Separable)
    (hB : IsCoprime Q B) (hG : IsCoprime Q G) {e m : ℕ}
    (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0)
    (hlen : (e + 1) * Q.natDegree ≤ m) (C₀ : F[X]) :
    Nat.card {x : V F m // Q ^ e ∣ CartierWronskian.wronskian B (C₀ + G * x.val)} =
      (Fintype.card F) ^ (m - e * Q.natDegree) := by
  let Gmul : F[X] →+ F[X] := ⟨⟨fun x => G * x, mul_zero G⟩, mul_add G⟩
  let f : V F m →+ V F (Q ^ e).natDegree :=
    (residueBox (Q ^ e) (hQ.pow e)).toAddMonoidHom.comp
      ((rowWronskian B).toAddMonoidHom.comp (Gmul.comp (V F m).subtype.toAddMonoidHom))
  let z := residueBox (Q ^ e) (hQ.pow e) (-(rowWronskian B C₀))
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨v, hv⟩ := wronskianJet_surjective (D := B) hQ hs hB hc hlen y
    obtain ⟨x, hx, hd⟩ := gen_lowDegree_mul_congr (hQ.pow (e + 1)) hG.pow_left v.val
    have hx' : x ∈ V F m := mem_degreeLT.mpr
      (hx.trans_le (by rw [hQ.natDegree_pow (e + 1)]; exact_mod_cast hlen))
    have hd' : Q ^ (e + 1) ∣ G * x - v.val := by simpa only [neg_sub] using dvd_neg.mpr hd
    have hj : Q ^ e ∣ rowWronskian B (G * x) - rowWronskian B v.val :=
      pow_dvd_rowWronskian_sub_of_dvd e hd'
    refine ⟨⟨x, hx'⟩, ?_⟩
    calc f ⟨x, hx'⟩ = wronskianJet B (Q ^ e) (hQ.pow e) m v := Subtype.ext (by
          change (rowWronskian B (G * x)) %ₘ (Q ^ e) = _
          rw [wronskianJet_val]; exact modByMonic_eq_of_dvd_sub (hQ.pow e) hj)
      _ = y := hv
  obtain ⟨a, ha⟩ := hf z
  have heq : Nat.card {x : V F m // Q ^ e ∣ CartierWronskian.wronskian B (C₀ + G * x.val)} = Nat.card f.ker := by
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight fun x => ?_).trans (genFiberEquivKer f a ha)
    symm
    change residueBox (Q ^ e) (hQ.pow e) (rowWronskian B (G * x.val)) =
      residueBox (Q ^ e) (hQ.pow e) (-(rowWronskian B C₀)) ↔ _
    rw [← Subtype.coe_inj, residueBox_val, residueBox_val, ← sub_eq_zero, ← sub_modByMonic,
      modByMonic_eq_zero_iff_dvd (hQ.pow e), sub_neg_eq_add, add_comm, ← map_add]
    have hw (u : F[X]) : CartierWronskian.wronskian B u = -(rowWronskian B u) := by
      rw [CartierWronskian.wronskian]
      change B * u.derivative - B.derivative * u = -(B.derivative * u - B * u.derivative)
      ring
    rw [hw, dvd_neg]
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective hf
  change Nat.card f.ker * Nat.card (V F (Q ^ e).natDegree) = Nat.card (V F m) at hcard
  simp only [Nat.card_eq_fintype_card, card_V, hQ.natDegree_pow e] at hcard
  have he : e * Q.natDegree ≤ m := (Nat.mul_le_mul_right _ (Nat.le_succ e)).trans hlen
  rw [heq, Nat.card_eq_fintype_card]
  exact Nat.mul_right_cancel (pow_pos (Fintype.card_pos (α := F)) (e * Q.natDegree))
    (hcard.trans (by rw [← pow_add, Nat.sub_add_cancel he]))

omit [Fintype F] in
private theorem gen_wronskian_square_iff_deriv {H B C y : F[X]}
    (hB : IsCoprime H B) (hy : H ^ 3 ∣ C - B * y) :
    H ^ 2 ∣ CartierWronskian.wronskian B C ↔ H ^ 2 ∣ y.derivative := by
  have hj : H ^ 2 ∣ rowWronskian B C - rowWronskian B (B * y) :=
    pow_dvd_rowWronskian_sub_of_dvd 2 hy
  have hw (u : F[X]) : CartierWronskian.wronskian B u = -(rowWronskian B u) := by
    rw [CartierWronskian.wronskian]
    change B * u.derivative - B.derivative * u = -(B.derivative * u - B * u.derivative)
    ring
  rw [hw, dvd_neg, dvd_iff_dvd_of_dvd_sub hj, rowWronskian_mul, neg_mul, dvd_neg]
  exact ⟨(show IsCoprime (H ^ 2) (B ^ 2) from hB.pow).dvd_of_dvd_mul_left,
    fun hz => dvd_mul_of_dvd_right hz (B ^ 2)⟩

omit [Fintype F] in
private theorem gen_exists_affineQuotientEquiv {M B G : F[X]} (C₀ : F[X])
    (hB : IsCoprime M B) (hG : IsCoprime M G) :
    ∃ e : AdjoinRoot M ≃ AdjoinRoot M, ∀ x,
      AdjoinRoot.mk M B * e x = AdjoinRoot.mk M C₀ + AdjoinRoot.mk M G * x := by
  let mk := AdjoinRoot.mk M
  obtain ⟨u, v, hv⟩ := hB
  obtain ⟨s, t, ht⟩ := hG
  have hB' : mk B * mk v = 1 := by
    have hh := congrArg mk hv
    rw [mul_comm]
    simpa only [map_add, map_mul, map_one, mk, AdjoinRoot.mk_self, mul_zero, zero_add] using hh
  have hG' : mk G * mk t = 1 := by
    have hh := congrArg mk ht
    rw [mul_comm]
    simpa only [map_add, map_mul, map_one, mk, AdjoinRoot.mk_self, mul_zero, zero_add] using hh
  refine ⟨⟨fun x => mk v * (mk C₀ + mk G * x), fun y => mk t * (mk B * y - mk C₀),
    fun x => by calc _ = mk t * ((mk B * mk v) * (mk C₀ + mk G * x) - mk C₀) := by ring
      _ = (mk G * mk t) * x := by rw [hB', one_mul, add_sub_cancel_left]; ring
      _ = x := by rw [hG', one_mul],
    fun y => by calc _ = mk v * (mk C₀ + (mk G * mk t) * (mk B * y - mk C₀)) := by ring
      _ = (mk B * mk v) * y := by rw [hG', one_mul, add_sub_cancel]; ring
      _ = y := by rw [hB', one_mul]⟩,
    fun x => by change mk B * (mk v * (mk C₀ + mk G * x)) = _; rw [← mul_assoc, hB', one_mul]⟩

theorem card_derivative_divisible_square_gen {p : ℕ} [CharP F p] (hp : 0 < p)
    {H : F[X]} (hH : H.Monic) :
    Nat.card {x : V F (3 * H.natDegree) // H ^ 2 ∣ x.val.derivative} ≤
      (Fintype.card F) ^ (H.natDegree + numFrobSlots p (3 * H.natDegree)) := by
  let s := H.natDegree
  let Z := {x : V F (3 * s) // H ^ 2 ∣ x.val.derivative}
  let K := {x : V F (3 * s) // x.val.derivative = 0}
  let q (x : Z) : V F s := ⟨x.2.choose, by
    have hder : x.1.1.derivative ∈ V F (3 * s) :=
      mem_degreeLT.mpr ((degree_derivative_le (p := x.1.1)).trans_lt (mem_degreeLT.mp x.1.2))
    rw [x.2.choose_spec] at hder
    have hh := (mem_box_mul_iff (hH.pow 2).ne_zero).mp hder
    rwa [hH.natDegree_pow 2, show 3 * s - 2 * H.natDegree = s by dsimp [s]; omega] at hh⟩
  have hq (x : Z) : x.1.1.derivative = H ^ 2 * (q x).1 := x.2.choose_spec
  let I := Set.range q
  let rep (i : I) : Z := Classical.choose i.2
  have hrep (i : I) : q (rep i) = i.1 := Classical.choose_spec i.2
  let qi (x : Z) : I := ⟨q x, ⟨x, rfl⟩⟩
  let e (x : Z) : I × K := ⟨qi x, ⟨x.1 - (rep (qi x)).1, by
    change (x.1.1 - (rep (qi x)).1.1).derivative = 0
    rw [derivative_sub, hq x, hq (rep (qi x)), hrep, sub_self]⟩⟩
  have he : Function.Injective e := by
    intro x y hxy
    have hi : qi x = qi y := congrArg Prod.fst hxy
    have hk : x.1 - (rep (qi x)).1 = y.1 - (rep (qi y)).1 := congrArg (fun z : I × K => z.2.1) hxy
    rw [hi] at hk
    exact Subtype.ext (by simpa only [sub_add_cancel] using congrArg (fun z => z + (rep (qi y)).1) hk)
  have hI : Nat.card I ≤ (Fintype.card F) ^ s := by
    convert Nat.card_le_card_of_injective (fun i : I => i.1) Subtype.val_injective using 1
    rw [Nat.card_eq_fintype_card, card_V]
  have hK : Nat.card K = (Fintype.card F) ^ numFrobSlots p (3 * s) := by
    simpa [K, cofactorDifferential, numFrobSlots] using
      (card_kernel_box (F := F) (m := 3 * s) hp (1 : F[X]) separable_one)
  calc
    Nat.card Z ≤ Nat.card (I × K) := Nat.card_le_card_of_injective e he
    _ = Nat.card I * Nat.card K := Nat.card_prod _ _
    _ ≤ (Fintype.card F) ^ (s + numFrobSlots p (3 * s)) := by
          rw [hK, pow_add]; exact Nat.mul_le_mul_right _ hI

theorem card_selected_wronskian_square_gen {p m : ℕ} [CharP F p] (hp : 0 < p)
    {H B G : F[X]} (hH : H.Monic) (hB : IsCoprime H B) (hG : IsCoprime H G)
    (hm : 3 * H.natDegree ≤ m) (C₀ : F[X]) :
    Nat.card {x : V F m // H ^ 2 ∣ CartierWronskian.wronskian B (C₀ + G * x.val)} ≤
      (Fintype.card F) ^ (m - 3 * H.natDegree + (H.natDegree + numFrobSlots p (3 * H.natDegree))) := by
  let M := H ^ 3
  let mk := AdjoinRoot.mk M
  let hex := gen_exists_affineQuotientEquiv C₀ (show IsCoprime M B from hB.pow_left)
    (show IsCoprime M G from hG.pow_left)
  let e := Classical.choose hex
  let r := residueEquiv (hH.pow 3)
  let f (x : V F m) : V F M.natDegree := r.symm (e (mk x.val))
  have hdeg : M.natDegree = 3 * H.natDegree := hH.natDegree_pow 3
  have hB' : ∀ a, mk B * e a = mk C₀ + mk G * a := Classical.choose_spec hex
  have hf (x : V F m) : H ^ 3 ∣ (C₀ + G * x.val) - B * (f x).val :=
    AdjoinRoot.mk_eq_mk.mp (by
      change mk (C₀ + G * x.val) = mk (B * (f x).val)
      simp only [map_add, map_mul, show mk (f x).val = e (mk x.val) from r.apply_symm_apply _, hB'])
  let S := {y : V F M.natDegree // H ^ 2 ∣ y.val.derivative}
  have hpred (x : V F m) : H ^ 2 ∣ CartierWronskian.wronskian B (C₀ + G * x.val) ↔ H ^ 2 ∣ (f x).val.derivative :=
    gen_wronskian_square_iff_deriv hB (hf x)
  let E₁ : {x : V F m // H ^ 2 ∣ CartierWronskian.wronskian B (C₀ + G * x.val)} ≃ Σ y : S, {x : V F m // f x = y.val} :=
    { toFun := fun x => ⟨⟨f x.val, (hpred x.val).mp x.property⟩, ⟨x.val, rfl⟩⟩
      invFun := fun y => ⟨y.2.val, (hpred y.2.val).mpr (y.2.property.symm ▸ y.1.property)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := by rintro ⟨⟨y, hy⟩, ⟨x, hxy⟩⟩; change f x = y at hxy; subst y; rfl }
  have E₂ (y : S) : {x : V F m // f x = y.val} ≃ V F (m - M.natDegree) := by
    let a := e.symm (r y.val)
    refine (Equiv.subtypeEquivRight fun x : V F m => ?_).trans
      (residueFibreEquiv (hH.pow 3) (hdeg.symm ▸ hm) a).symm
    change r.symm (e (mk x.val)) = y.val ↔ mk x.val = a
    exact ⟨fun hx => e.injective (by simpa [a] using congrArg r hx), fun hx => by simp [a, hx]⟩
  have hEqv := E₁.trans ((Equiv.sigmaCongrRight E₂).trans (Equiv.sigmaEquivProd S (V F (m - M.natDegree))))
  have hd : Nat.card S ≤
      (Fintype.card F) ^ (H.natDegree + numFrobSlots p (3 * H.natDegree)) := by
    have hraw := card_derivative_divisible_square_gen hp hH
    refine le_trans (le_of_eq (Nat.card_congr ?_)) hraw
    exact Equiv.subtypeEquiv (LinearEquiv.ofEq _ _ (congrArg (V F) hdeg)).toEquiv fun _ => Iff.rfl
  rw [Nat.card_congr hEqv, Nat.card_prod, hdeg, Nat.card_eq_fintype_card (α := V F (m - 3 * H.natDegree)),
    card_V, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ hd

/-- General-`(F, p ≥ 5)` square-witness tail bound, simplified directly via
`GeneralOddBranchII.selected_square_exponent_gen` and `selected_square_exponent_ge_p5`. -/
theorem selected_square_witness_tail_p5_decay {p m : ℕ} [CharP F p] (hp : 5 ≤ p)
    (B G C₀ : F[X]) (lo hi : ℕ) (hroom : ∀ d ∈ Icc lo hi, 3 * d ≤ m) :
    (𝔼 x : V F m,
      (if ∃ d ∈ Icc lo hi, ∃ H : M F d, IsCoprime H.val B ∧ IsCoprime H.val G ∧
        H.val ^ 2 ∣ CartierWronskian.wronskian B (C₀ + G * x.val) then (1 : ℝ) else 0)) ≤
      ∑ d ∈ Icc lo hi, ((Fintype.card F : ℝ) ^ (((p - 3) * d) / p))⁻¹ := by
  let q : ℝ := Fintype.card F
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let hit (d : ℕ) (H : M F d) (x : V F m) :=
    IsCoprime H.val B ∧ IsCoprime H.val G ∧ H.val ^ 2 ∣ CartierWronskian.wronskian B (C₀ + G * x.val)
  let v (d : ℕ) (H : M F d) (x : V F m) : ℝ := if hit d H x then 1 else 0
  have hv (d H x) : 0 ≤ v d H x := by dsimp [v]; split_ifs <;> norm_num
  have hpoint (x : V F m) :
      (if ∃ d ∈ Icc lo hi, ∃ H : M F d, hit d H x then (1 : ℝ) else 0) ≤
        ∑ d ∈ Icc lo hi, ∑ H : M F d, v d H x := by
    split_ifs with h
    · obtain ⟨d, hd, H, hH⟩ := h
      simpa only [v, ite_eq_left hH] using
        (single_le_sum (f := fun H' : M F d => v d H' x) (fun H' _ => hv d H' x) (mem_univ H)).trans
          (single_le_sum (f := fun d' => ∑ H' : M F d', v d' H' x)
            (fun d' _ => sum_nonneg fun H' _ => hv d' H' x) hd)
    · exact sum_nonneg fun d _ => sum_nonneg fun H _ => hv d H x
  have hmass (d : ℕ) (hd : d ∈ Icc lo hi) (H : M F d) :
      (𝔼 x : V F m, v d H x) ≤ q ^ (m - 3 * d + (d + numFrobSlots p (3 * d))) / q ^ m := by
    by_cases Hgood : IsCoprime H.val B ∧ IsCoprime H.val G
    · have hh := card_selected_wronskian_square_gen (by omega : 0 < p) H.2.1 Hgood.1 Hgood.2
        (by simpa only [H.2.2] using hroom d hd) C₀
      simp only [H.2.2] at hh
      simp_rw [v, hit, Hgood.1, Hgood.2, true_and]
      rw [gen_expect_indicator_card, card_V, Nat.cast_pow]
      exact div_le_div_of_nonneg_right (by dsimp only [q]; exact_mod_cast hh) (by positivity)
    · simp_rw [show ∀ x, v d H x = 0 from fun x => ite_eq_right (fun h => Hgood ⟨h.1, h.2.1⟩)]
      rw [Finset.expect_const_zero]; positivity
  calc
    (𝔼 x : V F m, if ∃ d ∈ Icc lo hi, ∃ H : M F d, hit d H x then (1 : ℝ) else 0)
        ≤ 𝔼 x : V F m, ∑ d ∈ Icc lo hi, ∑ H : M F d, v d H x := expect_le_expect fun x _ => hpoint x
    _ = ∑ d ∈ Icc lo hi, ∑ H : M F d, 𝔼 x : V F m, v d H x := by
          rw [expect_sum_comm]; exact sum_congr rfl fun _ _ => expect_sum_comm _ _ _
    _ ≤ ∑ d ∈ Icc lo hi, ∑ _H : M F d, q ^ (m - 3 * d + (d + numFrobSlots p (3 * d))) / q ^ m :=
          sum_le_sum fun d hd => sum_le_sum fun H _ => hmass d hd H
    _ = ∑ d ∈ Icc lo hi, q ^ d * (q ^ (m - 3 * d + (d + numFrobSlots p (3 * d))) / q ^ m) := by
          simp only [sum_const, nsmul_eq_mul, card_univ, card_M, Nat.cast_pow, q]
    _ = ∑ d ∈ Icc lo hi, (q ^ (((p - 3) * d) / p))⁻¹ :=
          sum_congr rfl fun d hd => selected_square_exponent_gen (by omega : 4 ≤ p) (hroom d hd) hq0

/-- Exact monotonicity corollary comparing characteristic `p ≥ 5` to `p = 5`. -/
theorem selected_square_witness_tail_le_p5 {p m : ℕ} [CharP F p] (hp : 5 ≤ p)
    (B G C₀ : F[X]) (lo hi : ℕ) (hroom : ∀ d ∈ Icc lo hi, 3 * d ≤ m) :
    (𝔼 x : V F m,
      (if ∃ d ∈ Icc lo hi, ∃ H : M F d, IsCoprime H.val B ∧ IsCoprime H.val G ∧
        H.val ^ 2 ∣ CartierWronskian.wronskian B (C₀ + G * x.val) then (1 : ℝ) else 0)) ≤
      ∑ d ∈ Icc lo hi, ((Fintype.card F : ℝ) ^ ((2 * d) / 5))⁻¹ := by
  refine (selected_square_witness_tail_p5_decay hp B G C₀ lo hi hroom).trans (sum_le_sum fun d _ => ?_)
  exact inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := F)) (selected_square_exponent_ge_p5 hp))

/-- General-`F` tiny-factor Rankin tail wired directly to `GeneralOddBranchII.tiny_prime_rankin_tail`. -/
theorem selected_tiny_physical_rankin_gen {m : ℕ}
    (B G C₀ : F[X]) (T Btiny : ℕ) (hB : 1 ≤ Btiny) (lam : ℝ) (hlam : 0 ≤ lam)
    (hCop : ∀ P ∈ primeBand (F := F) 1 Btiny, IsCoprime P B ∧ IsCoprime P G)
    (hm : 2 * (T + Btiny) ≤ m) :
    (𝔼 x : V F m,
      (if T ≤ ∑ P ∈ (primeBand (F := F) 1 Btiny).filter (fun P => P ∣ CartierWronskian.wronskian B (C₀ + G * x.val)),
        P.natDegree then (1 : ℝ) else 0)) ≤
      Real.exp (-(lam * (T : ℝ) / (Btiny : ℝ)) + 2 * Real.exp lam * Real.log ((Btiny : ℝ) + 1)) := by
  have h := tiny_prime_rankin_tail (F := F) (X := V F m)
    (fun x P => P ∣ CartierWronskian.wronskian B (C₀ + G * x.val)) T Btiny hB 1 lam zero_le_one hlam
    fun U hU _ hdeg => by
      let Q := ∏ P ∈ U, P
      have hUp (P) (hP : P ∈ U) := mem_primeBand_iff.mp (hU hP)
      have hQm : Q.Monic := monic_prod_of_monic U id fun P hP => (hUp P hP).1
      have hpair (P) (hp : P ∈ U) (R) (hr : R ∈ U) (hne : P ≠ R) : IsCoprime P R :=
        isCoprime_of_distinct_monic_irreducibles (hUp P hp).1 (hUp P hp).2.1
          (hUp R hr).1 (hUp R hr).2.1 hne
      have hsq : Squarefree Q := Finset.squarefree_prod_of_pairwise_isCoprime
        (fun P hp R hr hne => (hpair P hp R hr hne).isRelPrime) (fun P hp => (hUp P hp).2.1.squarefree)
      have hQB : IsCoprime Q B := IsCoprime.prod_left fun P hp => (hCop P (hU hp)).1
      have hQG : IsCoprime Q G := IsCoprime.prod_left fun P hp => (hCop P (hU hp)).2
      have hd : Q.natDegree = ∑ P ∈ U, P.natDegree :=
        natDegree_prod_of_monic U id fun P hp => (hUp P hp).1
      have hcount := card_selected_affine_wronskian_jet_gen (m := m) hQm
        (PerfectField.separable_iff_squarefree.mpr hsq) hQB hQG (e := 1)
        (fun k hk hk' => by
          have hk1 : k = 1 := by omega
          rw [hk1, Nat.cast_one]
          exact one_ne_zero)
        (by rw [hd]; omega) C₀
      have hcount' : Nat.card {x : V F m // Q ∣ CartierWronskian.wronskian B (C₀ + G * x.val)} =
          (Fintype.card F) ^ (m - Q.natDegree) := by simpa only [pow_one, one_mul] using hcount
      have hiff (x : V F m) : (∀ P ∈ U, P ∣ CartierWronskian.wronskian B (C₀ + G * x.val)) ↔
          Q ∣ CartierWronskian.wronskian B (C₀ + G * x.val) :=
        ⟨Finset.prod_dvd_of_coprime hpair, fun h P hp => (Finset.dvd_prod_of_mem id hp).trans h⟩
      simp_rw [hiff]
      rw [gen_expect_indicator_card, hcount', card_V, Nat.cast_pow, Nat.cast_pow]
      have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hqeq : (Fintype.card F : ℝ) ^ m =
          (Fintype.card F : ℝ) ^ (m - Q.natDegree) * (Fintype.card F : ℝ) ^ Q.natDegree := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : Q.natDegree ≤ m)]
      rw [hqeq, div_mul_eq_div_div, div_self (pow_ne_zero _ hq0), one_div,
        show (∏ P ∈ U, (1 : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree) =
          ((Fintype.card F : ℝ) ^ Q.natDegree)⁻¹ by
            simp only [one_div, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hd]]
  simpa only [mul_one] using h

/-- The three regularity bad events of a general `(F, p ≥ 5, slope, h)` W₀-slice. -/
def selectedRegularityBadWitnessGen {m : ℕ} (B G C : F[X])
    (cut sqLo sqHi T Btiny : ℕ) (x : V F m) : Prop :=
  let K := CartierWronskian.wronskian B (C + G * x.val)
  K.degree < (cut : WithBot ℕ) ∨
    (∃ d ∈ Icc sqLo sqHi, ∃ H : M F d, IsCoprime H.val B ∧ IsCoprime H.val G ∧ H.val ^ 2 ∣ K) ∨
    T ≤ ∑ P ∈ (primeBand (F := F) 1 Btiny).filter (fun P => P ∣ K), P.natDegree

/-- **Flagship General-`(F, p ≥ 5, slope, h)` Weighted Regularity Theorem**:
combines `GeneralOddBranchII.selected_top_drop_card_nonresonant`,
`selected_square_witness_tail_p5_decay`, `selected_tiny_physical_rankin_gen`, and
`sameJ_weighted_exceptional_gen` with explicit elementary closed-form error terms. -/
theorem selected_weighted_regularity_bound_gen {p m : ℕ} [CharP F p] (hp : 5 ≤ p)
    (A₀ C₀ E J h D R : F[X]) (lam : F) (hl : lam ≠ 0)
    (hrow : J * C₀ = C lam * E * A₀ + h)
    (cut T₁ sqLo sqHi T Btiny : ℕ) (rParam : ℝ) (hrParam : 0 ≤ rParam)
    (hT1 : T₁ ≤ m) (hBtiny : 1 ≤ Btiny)
    (Sieve : Finset F[X]) (y : ℕ) (hy : 0 < y)
    (Masks : Finset (Finset (↥Sieve))) (c : Finset (↥Sieve) → ℝ)
    (hc : ∀ L ∈ Masks, |c L| ≤ 1)
    (hMaskCap : ∀ L ∈ Masks, ∀ M ∈ Masks, (∑ P ∈ L ∪ M, P.val.natDegree) ≤ m)
    (hSieve : ∀ P ∈ Sieve, P.Monic ∧ Irreducible P ∧ IsCoprime P J ∧ IsCoprime P E ∧ P.natDegree ≤ y)
    (hSqCap : ∀ d ∈ Icc sqLo sqHi, 3 * d ≤ m)
    (hTinyCap : 2 * (T + Btiny) ≤ m)
    (hTinyCop : ∀ P ∈ primeBand (F := F) 1 Btiny,
      IsCoprime P (E * D) ∧ IsCoprime P (C lam * E * R))
    (hB : 0 < (E * D).natDegree) (hG : 0 < (C lam * E * R).natDegree)
    (hcut : cut ≤ (E * D).natDegree + (C lam * E * R).natDegree + (m - T₁) - 1) :
    let B := E * D
    let G := C lam * E * R
    let Cbase := C₀ * R
    let q : ℝ := Fintype.card F
    let β₁ := q ^ (m - ((p - 1) * T₁) / p) / q ^ m
    let β₂ := ∑ d ∈ Icc sqLo sqHi, (q ^ (((p - 3) * d) / p))⁻¹
    let β₃ := Real.exp (-(rParam * (T : ℝ) / (Btiny : ℝ)) +
      2 * Real.exp rParam * Real.log ((Btiny : ℝ) + 1))
    (𝔼 x : V F m, (if selectedRegularityBadWitnessGen B G Cbase cut sqLo sqHi T Btiny x
      then |sameJ_upper_weight_gen A₀ C₀ E J lam Sieve Masks c x| else 0)) ≤
      Real.sqrt ((β₁ + β₂ + β₃) * (Real.exp 6 * (y : ℝ) ^ 6)) := by
  dsimp only
  let B := E * D; let G := C lam * E * R; let Cbase := C₀ * R
  let q : ℝ := Fintype.card F
  let β₁ := q ^ (m - ((p - 1) * T₁) / p) / q ^ m
  let β₂ := ∑ d ∈ Icc sqLo sqHi, (q ^ (((p - 3) * d) / p))⁻¹
  let β₃ := Real.exp (-(rParam * (T : ℝ) / (Btiny : ℝ)) +
    2 * Real.exp rParam * Real.log ((Btiny : ℝ) + 1))
  let B₁ (x : V F m) := (CartierWronskian.wronskian B (Cbase + G * x.val)).degree < (cut : WithBot ℕ)
  let B₂ (x : V F m) := ∃ d ∈ Icc sqLo sqHi, ∃ H : M F d,
    IsCoprime H.val B ∧ IsCoprime H.val G ∧ H.val ^ 2 ∣ CartierWronskian.wronskian B (Cbase + G * x.val)
  let B₃ (x : V F m) := T ≤ ∑ P ∈ (primeBand (F := F) 1 Btiny).filter
    (fun P => P ∣ CartierWronskian.wronskian B (Cbase + G * x.val)), P.natDegree
  let I' (P : V F m → Prop) (x : V F m) : ℝ := if P x then 1 else 0
  have h1 : (𝔼 x : V F m, I' B₁ x) ≤ β₁ := by
    have hh : (𝔼 x : V F m, I' B₁ x) =
        (Nat.card {x : V F m // B₁ x} : ℝ) / (Fintype.card (V F m) : ℝ) :=
      @gen_expect_indicator_card (V F m) _ B₁ (fun x => Classical.propDecidable (B₁ x))
    rw [hh, card_V, Nat.cast_pow]
    exact div_le_div_of_nonneg_right
      (by
        dsimp only [B₁, q]
        exact_mod_cast selected_top_drop_card_nonresonant (by omega : 0 < p) hT1 B G Cbase hB hG cut hcut)
      (by positivity)
  have h2 : (𝔼 x : V F m, I' B₂ x) ≤ β₂ := by
    have he : (𝔼 x : V F m, I' B₂ x) = 𝔼 x : V F m,
        if ∃ d ∈ Icc sqLo sqHi, ∃ H : M F d, IsCoprime H.val B ∧ IsCoprime H.val G ∧
          H.val ^ 2 ∣ CartierWronskian.wronskian B (Cbase + G * x.val) then (1 : ℝ) else 0 :=
      expect_congr rfl fun x _ => congrArg (fun d => @ite ℝ (B₂ x) d 1 0) (Subsingleton.elim _ _)
    rw [he]; exact selected_square_witness_tail_p5_decay hp B G Cbase sqLo sqHi hSqCap
  have h3 : (𝔼 x : V F m, I' B₃ x) ≤ β₃ := by
    have he : (𝔼 x : V F m, I' B₃ x) = 𝔼 x : V F m,
        if T ≤ ∑ P ∈ (primeBand (F := F) 1 Btiny).filter
          (fun P => P ∣ CartierWronskian.wronskian B (Cbase + G * x.val)), P.natDegree then (1 : ℝ) else 0 :=
      expect_congr rfl fun x _ => congrArg (fun d => @ite ℝ (B₃ x) d 1 0) (Subsingleton.elim _ _)
    rw [he]; exact selected_tiny_physical_rankin_gen B G Cbase T Btiny hBtiny rParam hrParam hTinyCop hTinyCap
  refine sameJ_weighted_exceptional_gen A₀ C₀ E J h lam hl hrow Sieve y hy hSieve Masks c hc hMaskCap
    (selectedRegularityBadWitnessGen B G Cbase cut sqLo sqHi T Btiny) (by positivity) ?_
  calc
    (𝔼 x : V F m, if selectedRegularityBadWitnessGen B G Cbase cut sqLo sqHi T Btiny x then (1 : ℝ) else 0)
        ≤ 𝔼 x : V F m, (I' B₁ x + I' B₂ x + I' B₃ x) := by
          refine expect_le_expect fun x _ => ?_
          have hnn (P : V F m → Prop) : 0 ≤ I' P x := by unfold I'; split_ifs <;> norm_num
          by_cases hbad : selectedRegularityBadWitnessGen B G Cbase cut sqLo sqHi T Btiny x
          · rw [ite_eq_left hbad]
            rcases hbad with ha | hb | hc
            · rw [show I' B₁ x = 1 from ite_eq_left ha]; linarith [hnn B₂, hnn B₃]
            · rw [show I' B₂ x = 1 from ite_eq_left hb]; linarith [hnn B₁, hnn B₃]
            · rw [show I' B₃ x = 1 from ite_eq_left hc]; linarith [hnn B₁, hnn B₂]
          · rw [ite_eq_right hbad]; linarith [hnn B₁, hnn B₂, hnn B₃]
    _ = (𝔼 x : V F m, I' B₁ x) + (𝔼 x : V F m, I' B₂ x) + (𝔼 x : V F m, I' B₃ x) := by
          rw [expect_add_distrib, expect_add_distrib]
    _ ≤ β₁ + β₂ + β₃ := add_le_add (add_le_add h1 h2) h3

/-- **Connects regularity to `GeneralOddBranchII.sameJ_twoC_active_stepanov_closure`**:
on any good point `x` avoiding `selectedRegularityBadWitnessGen`, if repeated factors of
`K = W(B, Cbase + G * x)` coprime to `B * G` have half-degree `≤ sqHi` and the known
`B * G`-supported repeated half-degree and small degree are bounded by `repBG` and `smallBG`,
then the exact `hbudget` hypothesis of `sameJ_twoC_active_stepanov_closure` holds automatically. -/
theorem regular_implies_active_prime_budget_gen {m : ℕ}
    (B G Cbase h L : F[X]) (cut sqLo sqHi T Btiny : ℕ) (x : V F m)
    (hgood : ¬ selectedRegularityBadWitnessGen B G Cbase cut sqLo sqHi T Btiny x)
    (hK : CartierWronskian.wronskian B (Cbase + G * x.val) ≠ 0)
    (hrep : repeatedHalfDegree (CartierWronskian.wronskian B (Cbase + G * x.val)) ≤ sqLo - 1)
    (hroom : h.natDegree + L.natDegree + 3 * (sqLo - 1) + (T - 1) < cut) :
    h.natDegree + L.natDegree + 3 * repeatedHalfDegree (CartierWronskian.wronskian B (Cbase + G * x.val)) +
      smallDistinctDegree (CartierWronskian.wronskian B (Cbase + G * x.val)) Btiny <
        (CartierWronskian.wronskian B (Cbase + G * x.val)).natDegree := by
  let K := CartierWronskian.wronskian B (Cbase + G * x.val)
  have h1 : cut ≤ K.natDegree := by
    have hn : ¬ K.degree < (cut : WithBot ℕ) := fun hc => hgood (Or.inl hc)
    rw [degree_eq_natDegree hK] at hn
    have : (cut : WithBot ℕ) ≤ (K.natDegree : WithBot ℕ) := not_lt.mp hn
    exact_mod_cast this
  have h2 : ∑ P ∈ (primeBand (F := F) 1 Btiny).filter (fun P => P ∣ K), P.natDegree < T :=
    not_le.mp fun hc => hgood (Or.inr (Or.inr hc))
  have h3 : smallDistinctDegree K Btiny ≤
      ∑ P ∈ (primeBand (F := F) 1 Btiny).filter (fun P => P ∣ K), P.natDegree := by
    unfold smallDistinctDegree
    refine sum_le_sum_of_subset fun P hP => ?_
    obtain ⟨hmem, hdeg⟩ := mem_filter.mp hP
    have hnf := (mem_normalizedFactors_iff' hK).mp (Multiset.mem_toFinset.mp hmem)
    exact mem_filter.mpr ⟨mem_primeBand_iff.mpr
      ⟨(normalize_eq_self_iff_monic hnf.1.ne_zero).mp hnf.2.1, hnf.1, hnf.1.natDegree_pos, hdeg⟩,
      hnf.2.2⟩
  dsimp only [K] at h1 h2 h3
  omega

/-- Elementary `§2.2` variance-transfer inequality (Cauchy–Schwarz on a finite row index set):
converts a uniform/weighted second-moment bound on admissible row variances into an `L¹` bound. -/
theorem gen_variance_transfer_cs {ι : Type*} (Γ : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ Γ, 0 ≤ w i) (hv : ∀ i ∈ Γ, 0 ≤ v i)
    {W V : ℝ} (hW : ∑ i ∈ Γ, w i ≤ W) (hV : ∑ i ∈ Γ, w i * v i ≤ V) :
    (∑ i ∈ Γ, w i * Real.sqrt (v i)) ≤ Real.sqrt (W * V) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Γ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * Real.sqrt (v i))
  have hl : ∑ i ∈ Γ, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (v i)) =
      ∑ i ∈ Γ, w i * Real.sqrt (v i) :=
    sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have h1 : ∑ i ∈ Γ, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ Γ, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have h2 : ∑ i ∈ Γ, (Real.sqrt (w i) * Real.sqrt (v i)) ^ 2 = ∑ i ∈ Γ, w i * v i :=
    sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi), Real.sq_sqrt (hv i hi)]
  rw [hl, h1, h2] at hcs
  exact hcs.trans (by
    rw [← Real.sqrt_mul (sum_nonneg hw)]
    exact Real.sqrt_le_sqrt (mul_le_mul hW hV (sum_nonneg fun i hi => mul_nonneg (hw i hi) (hv i hi))
      ((sum_nonneg hw).trans hW)))

/-- General-`F` rough-modulus unit density lower bound: if every irreducible factor of `B` has
degree `> y` and `deg B ≤ 2^y` (Wait: sharper! `∑_{P ∣ B} 1 / q^{deg P} ≤ deg B / (y * q^y)`),
then `∏_{P ∣ B} (1 - 1 / q^{deg P}) ≥ 1/2` whenever `deg B ≤ y` and `q ≥ 3` (actually whenever
`2 * deg B ≤ q^y`!). -/
theorem gen_rough_unit_density_half {y : ℕ} (hq : 3 ≤ Fintype.card F)
    (B : F[X]) (hB0 : B ≠ 0)
    (hrough : ∀ P ∈ (normalizedFactors B).toFinset, y < P.natDegree)
    (hcap : 2 * B.natDegree ≤ Fintype.card F ^ (y + 1)) :
    (1 / 2 : ℝ) ≤ ∏ P ∈ (normalizedFactors B).toFinset,
      (1 - (1 : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree) := by
  let S := (normalizedFactors B).toFinset
  let q : ℝ := Fintype.card F
  have hq3 : (3 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq
  have hsum_le : (∑ P ∈ S, (1 : ℝ) / q ^ P.natDegree) ≤ 1 / 2 := by
    have hdeg_le : ∑ P ∈ S, P.natDegree ≤ B.natDegree :=
      total_distinct_prime_degree_le_of_dvd hB0
        (fun P hP => (normalize_eq_self_iff_monic
          ((mem_normalizedFactors_iff' hB0).mp (Multiset.mem_toFinset.mp hP)).1.ne_zero).mp
          ((mem_normalizedFactors_iff' hB0).mp (Multiset.mem_toFinset.mp hP)).2.1)
        (fun P hP => ((mem_normalizedFactors_iff' hB0).mp (Multiset.mem_toFinset.mp hP)).1)
        (fun P hP => ((mem_normalizedFactors_iff' hB0).mp (Multiset.mem_toFinset.mp hP)).2.2)
    have hcard_le : (S.card : ℝ) ≤ (B.natDegree : ℝ) := by
      have : S.card ≤ ∑ P ∈ S, P.natDegree := by
        calc S.card = ∑ _P ∈ S, 1 := by simp
          _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hP => by
                have := hrough P hP; omega
      exact_mod_cast this.trans hdeg_le
    calc
      ∑ P ∈ S, (1 : ℝ) / q ^ P.natDegree
          ≤ ∑ _P ∈ S, (1 : ℝ) / q ^ (y + 1) := sum_le_sum fun P hP =>
            one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by linarith) (by have := hrough P hP; omega))
      _ = (S.card : ℝ) / q ^ (y + 1) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (B.natDegree : ℝ) / q ^ (y + 1) := div_le_div_of_nonneg_right hcard_le (by positivity)
      _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            have : (2 : ℝ) * (B.natDegree : ℝ) ≤ q ^ (y + 1) := by dsimp [q]; exact_mod_cast hcap
            linarith
  have hbernoulli : ∀ (T : Finset F[X]) (a : F[X] → ℝ),
      (∀ P ∈ T, 0 ≤ a P) → (∀ P ∈ T, a P ≤ 1) →
      1 - ∑ P ∈ T, a P ≤ ∏ P ∈ T, (1 - a P) := by
    intro T a ha0 ha1
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [sum_insert hx, prod_insert hx]
      have hx0 : 0 ≤ a x := ha0 x (mem_insert_self _ _)
      have hx1 : a x ≤ 1 := ha1 x (mem_insert_self _ _)
      have hih := ih (fun P hP => ha0 P (mem_insert_of_mem hP)) (fun P hP => ha1 P (mem_insert_of_mem hP))
      have hsum0 : 0 ≤ ∑ P ∈ T, a P := sum_nonneg fun P hP => ha0 P (mem_insert_of_mem hP)
      nlinarith
  have ha1 : ∀ P ∈ S, (1 : ℝ) / q ^ P.natDegree ≤ 1 := fun P _ =>
    div_le_one_of_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ q)) (by positivity)
  linarith [hbernoulli S (fun P => (1 : ℝ) / q ^ P.natDegree) (fun _ _ => by positivity) ha1]

end GeneralWeightedRegularity

/-! ## Section 3: General-`(F, p ≥ 5, slope, h)` Second-Copy Collision Average -/

section GeneralSecondCopyCollision

private theorem finite_quad_fibre_le_two_gen {ι K : Type*} [Field K]
    (S : Finset ι) (f : ι → K) (hi : Set.InjOn f S) (a b c : K) (hnz : a ≠ 0 ∨ b ≠ 0) :
    (S.filter fun i => a * (f i) ^ 2 + b * f i + c = 0).card ≤ 2 := by
  let P : K[X] := C a * X ^ 2 + C b * X + C c
  have hcoef2 : P.coeff 2 = a := by simp [P, coeff_C_mul, coeff_X_pow]
  have hcoef1 : P.coeff 1 = b := by simp [P, coeff_C_mul, coeff_X_pow]
  have hp : P ≠ 0 := fun hz => hnz.elim
    (fun ha => ha (by simpa [hz] using hcoef2.symm))
    (fun hb => hb (by simpa [hz] using hcoef1.symm))
  have hd : P.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hj2 : j ≠ 2 := by omega
    have hx : (X : K[X]).coeff j = 0 := by rw [coeff_X, ite_eq_right hj1.symm]
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, hx, coeff_C,
      ite_eq_right hj0, ite_eq_right hj2, mul_zero, add_zero]
  calc
    (S.filter fun i => a * (f i) ^ 2 + b * f i + c = 0).card ≤ P.roots.toFinset.card :=
      card_le_card_of_injOn f (fun i hi' => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
        simpa [IsRoot, P] using (mem_filter.mp hi').2) (hi.mono (filter_subset _ _))
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ ≤ 2 := hd

theorem selected_collision_coordinate_fibre_gen {ι J K : Type*} [Field K]
    (S : Finset ι) (T : Finset J) (f : ι → K) (g : J → K)
    (hf : Set.InjOn f S) (hg : Set.InjOn g T) (a b c d t : K) (hc : c ≠ 0) :
    (∀ j ∈ T, (S.filter fun i => a * (f i + t * g j) ^ 2 + b * (f i + t * g j) - c * g j + d = 0).card ≤ 2) ∨
    (∀ i ∈ S, (T.filter fun j => a * (f i + t * g j) ^ 2 + b * (f i + t * g j) - c * g j + d = 0).card ≤ 2) := by
  by_cases ha : a ≠ 0
  · left; intro j _
    let k := t * g j
    simp_rw [show ∀ i, a * (f i + t * g j) ^ 2 + b * (f i + t * g j) - c * g j + d =
      a * (f i) ^ 2 + (2 * a * k + b) * f i + (a * k ^ 2 + b * k - c * g j + d) from
        fun i => by dsimp [k]; ring]
    exact finite_quad_fibre_le_two_gen S f hf a _ _ (Or.inl ha)
  · have ha0 : a = 0 := not_ne_iff.mp ha
    by_cases hb : b ≠ 0
    · left; intro j _
      simp_rw [show ∀ i, a * (f i + t * g j) ^ 2 + b * (f i + t * g j) - c * g j + d =
        0 * (f i) ^ 2 + b * f i + (b * (t * g j) - c * g j + d) from fun i => by rw [ha0]; ring]
      exact finite_quad_fibre_le_two_gen S f hf 0 b _ (Or.inr hb)
    · right; have hb0 : b = 0 := not_ne_iff.mp hb
      intro i _
      simp_rw [show ∀ j, a * (f i + t * g j) ^ 2 + b * (f i + t * g j) - c * g j + d =
        0 * (g j) ^ 2 + (-c) * g j + d from fun j => by rw [ha0, hb0]; ring]
      exact finite_quad_fibre_le_two_gen T g hg 0 (-c) d (Or.inr (neg_ne_zero.mpr hc))

theorem selected_collision_box_count_gen {ι J K : Type*} [Field K]
    (S : Finset ι) (T : Finset J) (f : ι → K) (g : J → K)
    (hf : Set.InjOn f S) (hg : Set.InjOn g T) (a b c d t : K) (hc : c ≠ 0) :
    ((S.product T).filter fun z =>
      a * (f z.1 + t * g z.2) ^ 2 + b * (f z.1 + t * g z.2) - c * g z.2 + d = 0).card ≤
      2 * max S.card T.card := by
  let Z (i : ι) (j : J) := a * (f i + t * g j) ^ 2 + b * (f i + t * g j) - c * g j + d = 0
  let P := (S.product T).filter fun z => Z z.1 z.2
  rcases selected_collision_coordinate_fibre_gen S T f g hf hg a b c d t hc with h | h
  · let F' : J → Finset (ι × J) := fun j => (S.filter fun i => Z i j).product {j}
    have hs : P ⊆ T.biUnion F' := fun x hx => by
      obtain ⟨hab, hz⟩ := mem_filter.mp hx; obtain ⟨ha, hb⟩ := mem_product.mp hab
      exact mem_biUnion.mpr ⟨x.2, hb, mem_product.mpr ⟨mem_filter.mpr ⟨ha, hz⟩, mem_singleton_self _⟩⟩
    calc P.card ≤ (T.biUnion F').card := card_le_card hs
      _ ≤ ∑ j ∈ T, (F' j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ T, 2 := sum_le_sum fun j hj => by simpa [F'] using h j hj
      _ = 2 * T.card := by simp [Nat.mul_comm]
      _ ≤ 2 * max S.card T.card := Nat.mul_le_mul_left 2 (le_max_right _ _)
  · let F' : ι → Finset (ι × J) := fun i => ({i} : Finset ι).product (T.filter fun j => Z i j)
    have hs : P ⊆ S.biUnion F' := fun x hx => by
      obtain ⟨hab, hz⟩ := mem_filter.mp hx; obtain ⟨ha, hb⟩ := mem_product.mp hab
      exact mem_biUnion.mpr ⟨x.1, ha, mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨hb, hz⟩⟩⟩
    calc P.card ≤ (S.biUnion F').card := card_le_card hs
      _ ≤ ∑ i ∈ S, (F' i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ S, 2 := sum_le_sum fun i hi => by simpa [F'] using h i hi
      _ = 2 * S.card := by simp [Nat.mul_comm]
      _ ≤ 2 * max S.card T.card := Nat.mul_le_mul_left 2 (le_max_left _ _)

theorem selectedK_frobenius_perturbation_gen {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (a b c d t Y Z : F[X]) :
    let Kfun := fun u : F[X] => a * u ^ 2 + b * u - c * u.derivative + d
    Kfun (t + Y ^ p + X * Z ^ p) =
      a * (Y ^ p + X * Z ^ p) ^ 2 + (2 * a * t + b) * (Y ^ p + X * Z ^ p) - c * Z ^ p + Kfun t := by
  have hd (L : F[X]) : (L ^ p).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F p, C_0, zero_mul, zero_mul]
  dsimp only
  simp only [derivative_add, derivative_mul, derivative_X, hd, add_zero, mul_zero, one_mul]
  ring

theorem frobeniusResidue_injective_low_box_gen {F : Type*} [Field F] {p k : ℕ}
    [Fact p.Prime] [CharP F p] {P : F[X]} [Fact (Irreducible P)]
    (hP : P.Monic) (hk : k ≤ P.natDegree) :
    Function.Injective (fun x : V F k => (AdjoinRoot.mk P x.1) ^ p) := by
  let _ : CharP (AdjoinRoot P) p := charP_of_injective_algebraMap' F p
  intro x y hxy
  have hmk : AdjoinRoot.mk P x.1 = AdjoinRoot.mk P y.1 := frobenius_inj (AdjoinRoot P) p hxy
  have lift (z : V F k) : z.1 ∈ V F P.natDegree :=
    mem_degreeLT.mpr ((mem_degreeLT.mp z.2).trans_le (by exact_mod_cast hk))
  have hz : (⟨x.1, lift x⟩ : V F P.natDegree) = ⟨y.1, lift y⟩ := (residueEquiv hP).injective hmk
  exact Subtype.ext (congrArg (fun z : V F P.natDegree => z.1) hz)

theorem selected_collision_direction_mem_gen {F : Type*} [Field F] {p k Δ : ℕ}
    (hk : 0 < k) (hΔ : p * (k - 1) + 1 < Δ) (z : V F k × V F k) :
    z.1.val ^ p + X * z.2.val ^ p ∈ V F Δ := by
  have hnd (u : V F k) : u.val.natDegree < k := by
    by_cases hu : u.val = 0
    · simpa only [hu, natDegree_zero] using hk
    · exact (natDegree_lt_iff_degree_lt hu).mpr (mem_degreeLT.mp u.property)
  have hpow (u : V F k) : (u.val ^ p).natDegree ≤ p * (k - 1) :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left p (by have := hnd u; omega))
  have hmul : (X * z.2.val ^ p : F[X]).natDegree ≤ p * (k - 1) + 1 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; have := hpow z.2; omega)
  exact mem_degreeLT.mpr ((degree_le_of_natDegree_le le_rfl).trans_lt
    (Nat.cast_lt.mpr ((natDegree_add_le _ _).trans_lt
      (max_lt ((hpow z.1).trans_lt (by omega)) (hmul.trans_lt hΔ)))))

theorem selected_physical_collision_local_gen {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} [Fact p.Prime] [CharP F p] {P : F[X]} [Fact (Irreducible P)]
    (hPm : P.Monic) (hk : k ≤ P.natDegree) (a b c d t : F[X]) (hc : ¬ P ∣ c) :
    let K := fun u : F[X] => a * u ^ 2 + b * u - c * u.derivative + d
    ((univ.product univ : Finset (V F k × V F k)).filter fun z =>
      P ∣ K (t + z.1.val ^ p + X * z.2.val ^ p)).card ≤ 2 * (Fintype.card F) ^ k := by
  dsimp only
  let φ := AdjoinRoot.mk P
  let f (Y : V F k) := (φ Y.val) ^ p
  have hf : Function.Injective f := frobeniusResidue_injective_low_box_gen (p := p) hPm hk
  have hcn : φ c ≠ 0 := fun he => hc (AdjoinRoot.mk_eq_zero.mp he)
  have heq (z : V F k × V F k) :
      (P ∣ a * (t + z.1.val ^ p + X * z.2.val ^ p) ^ 2 + b * (t + z.1.val ^ p + X * z.2.val ^ p) -
        c * (t + z.1.val ^ p + X * z.2.val ^ p).derivative + d) ↔
      φ a * (f z.1 + φ X * f z.2) ^ 2 + φ (2 * a * t + b) * (f z.1 + φ X * f z.2) -
        φ c * f z.2 + φ (a * t ^ 2 + b * t - c * t.derivative + d) = 0 := by
    have hv := selectedK_frobenius_perturbation_gen (p := p) a b c d t z.1.val z.2.val
    dsimp only at hv; rw [hv, ← AdjoinRoot.mk_eq_zero]
    change φ _ = 0 ↔ _; simp only [f, map_add, map_sub, map_mul, map_pow]
  have hc' := selected_collision_box_count_gen (univ : Finset (V F k)) univ f f
    hf.injOn hf.injOn (φ a) (φ (2 * a * t + b)) (φ c) (φ (a * t ^ 2 + b * t - c * t.derivative + d)) (φ X) hcn
  simp_rw [heq]; simpa only [card_univ, max_self, card_V] using hc'

/-- **Row-Averaged Second-Copy Collision Probability** over the entire monic `t`-box `V F Δ`
for arbitrary finite field `F` of odd characteristic `p ≥ 5`. -/
theorem selected_physical_collision_probability_gen {F : Type*} [Field F] [Fintype F]
    {p k Δ : ℕ} [Fact p.Prime] [CharP F p] {P : F[X]} [Fact (Irreducible P)]
    (hPm : P.Monic) (hk : k ≤ P.natDegree) (a b c d : F[X]) (hc : ¬ P ∣ c)
    (hdir : ∀ z : V F k × V F k, z.1.val ^ p + X * z.2.val ^ p ∈ V F Δ) :
    let K := fun u : F[X] => a * u ^ 2 + b * u - c * u.derivative + d
    (𝔼 u : V F Δ, (if P ∣ K (X ^ Δ + u.val) then (1 : ℝ) else 0)) ≤
      2 / (Fintype.card F : ℝ) ^ k := by
  dsimp only
  let K (u : F[X]) := a * u ^ 2 + b * u - c * u.derivative + d
  let e (u : V F Δ) : ℝ := if P ∣ K (X ^ Δ + u.val) then 1 else 0
  let D (z : V F k × V F k) : V F Δ := ⟨z.1.val ^ p + X * z.2.val ^ p, hdir z⟩
  change (𝔼 u : V F Δ, e u) ≤ _
  have hOn (u : V F Δ) : (𝔼 z : V F k × V F k, e (u + D z)) ≤ 2 / (Fintype.card F : ℝ) ^ k := by
    let S := (univ : Finset (V F k × V F k)).filter fun z =>
      P ∣ K ((X ^ Δ + u.val) + z.1.val ^ p + X * z.2.val ^ p)
    have hs : S.card ≤ 2 * (Fintype.card F) ^ k := by
      simpa only [S, K, show (univ.product univ : Finset (V F k × V F k)) = univ from rfl] using
        selected_physical_collision_local_gen (p := p) hPm hk a b c d (X ^ Δ + u.val) hc
    have hMean : (𝔼 z : V F k × V F k, e (u + D z)) =
        𝔼 z : V F k × V F k, if P ∣ K ((X ^ Δ + u.val) + z.1.val ^ p + X * z.2.val ^ p) then (1 : ℝ) else 0 :=
      expect_congr rfl fun z _ => by simp only [e, D, Submodule.coe_add, add_assoc]
    rw [hMean, Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one,
      Fintype.card_prod, card_V, Nat.cast_mul, Nat.cast_pow]
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := by positivity
    refine (div_le_iff₀ (mul_pos hpos hpos)).mpr ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hs
  calc
    (𝔼 u : V F Δ, e u) = 𝔼 z : V F k × V F k, 𝔼 u : V F Δ, e (u + D z) := by
      rw [← Fintype.expect_const (ι := V F k × V F k) (𝔼 u : V F Δ, e u)]
      exact expect_congr rfl fun z _ => (Fintype.expect_equiv (Equiv.addRight (D z)) _ _ fun _ => rfl).symm
    _ = 𝔼 u : V F Δ, 𝔼 z : V F k × V F k, e (u + D z) := expect_comm _ _ _
    _ ≤ 𝔼 _ : V F Δ, (2 / (Fintype.card F : ℝ) ^ k) := expect_le_expect fun u _ => hOn u
    _ = 2 / (Fintype.card F : ℝ) ^ k := Fintype.expect_const _

/-- **Simultaneous Row-Averaged Second-Copy Collision Union Bound** over ALL eligible left primes
`P ∈ S` (`P ∣ A`, `deg P ≥ L`, `deg P ≥ k`, `¬ P ∣ c`), allowing the active prime `P` to be chosen
after the CRT slice without conditioning. -/
theorem selected_collision_union_bound_gen {F : Type*} [Field F] [Fintype F]
    {p k Δ : ℕ} [Fact p.Prime] [CharP F p]
    (A a b c d : F[X]) (hA : A ≠ 0) (S : Finset F[X]) (L : ℕ) (hL : 0 < L)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ A ∧ L ≤ P.natDegree ∧ k ≤ P.natDegree ∧ ¬ P ∣ c)
    (hdir : ∀ z : V F k × V F k, z.1.val ^ p + X * z.2.val ^ p ∈ V F Δ) :
    let K := fun u : F[X] => a * u ^ 2 + b * u - c * u.derivative + d
    (𝔼 t : V F Δ, (if ∃ P ∈ S, P ∣ K (X ^ Δ + t.val) then (1 : ℝ) else 0)) ≤
      ((A.natDegree / L : ℕ) : ℝ) * (2 / (Fintype.card F : ℝ) ^ k) := by
  dsimp only
  let K (u : F[X]) := a * u ^ 2 + b * u - c * u.derivative + d
  let I' (P : F[X]) (t : V F Δ) : ℝ := if P ∣ K (X ^ Δ + t.val) then 1 else 0
  have hcard : S.card ≤ A.natDegree / L :=
    (Nat.le_div_iff_mul_le hL).mpr (calc
      S.card * L = ∑ _ ∈ S, L := by simp
      _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hP => (hS P hP).2.2.2.1
      _ ≤ A.natDegree := total_distinct_prime_degree_le_of_dvd hA
            (fun P hP => (hS P hP).1) (fun P hP => (hS P hP).2.1) (fun P hP => (hS P hP).2.2.1))
  have hSingle (P : F[X]) (hP : P ∈ S) : (𝔼 t : V F Δ, I' P t) ≤ 2 / (Fintype.card F : ℝ) ^ k := by
    obtain ⟨hm, hi, _, _, hk, hc⟩ := hS P hP
    let _ : Fact (Irreducible P) := ⟨hi⟩
    exact selected_physical_collision_probability_gen hm hk a b c d hc hdir
  calc
    (𝔼 t : V F Δ, if ∃ P ∈ S, P ∣ K (X ^ Δ + t.val) then (1 : ℝ) else 0)
        ≤ 𝔼 t : V F Δ, ∑ P ∈ S, I' P t := by
          refine expect_le_expect fun t _ => ?_
          have hnn (Q) : 0 ≤ I' Q t := by unfold I'; split_ifs <;> norm_num
          by_cases hbad : ∃ P ∈ S, P ∣ K (X ^ Δ + t.val)
          · obtain ⟨P, hP, hhit⟩ := hbad
            rw [ite_eq_left ⟨P, hP, hhit⟩]
            exact (ite_eq_left hhit : I' P t = 1) ▸ single_le_sum (fun Q _ => hnn Q) hP
          · rw [ite_eq_right hbad]; exact sum_nonneg fun Q _ => hnn Q
    _ = ∑ P ∈ S, 𝔼 t : V F Δ, I' P t := expect_sum_comm _ _ _
    _ ≤ ∑ _ ∈ S, 2 / (Fintype.card F : ℝ) ^ k := sum_le_sum hSingle
    _ = (S.card : ℝ) * (2 / (Fintype.card F : ℝ) ^ k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((A.natDegree / L : ℕ) : ℝ) * (2 / (Fintype.card F : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Explicit exponential/sub-exponential decay of the averaged second-copy collision budget
`((C_A * n / L) : ℝ) * (2 / q^k)` when `k ≥ ⌊c_k * n⌋` (`c_k > 0`) or `k = Nat.sqrt (C_n * n)`. -/
theorem selected_collision_beta_tendsto_gen {q c : ℝ} (hq : 2 ≤ q) (hc : 0 < c) {CA : ℝ} (hCA : 0 ≤ CA) :
    Tendsto (fun n : ℕ => (CA * (n : ℝ)) * (2 / q ^ Nat.floor (c * (n : ℝ)))) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let r : ℝ := q ^ (-c)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have ht : Tendsto (fun n : ℕ => (2 * q * CA) * ((n : ℝ) ^ 1 * r ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1).const_mul (2 * q * CA)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards with n
  have hfl : c * (n : ℝ) - 1 ≤ (Nat.floor (c * (n : ℝ)) : ℝ) := by
    have := Nat.lt_floor_add_one (c * (n : ℝ)); linarith
  have hinv : (q ^ Nat.floor (c * (n : ℝ)))⁻¹ ≤ q * r ^ n := by
    rw [show (q ^ Nat.floor (c * (n : ℝ)))⁻¹ = q ^ (-((Nat.floor (c * (n : ℝ)) : ℕ) : ℝ)) by
      rw [Real.rpow_neg hq0.le, Real.rpow_natCast]]
    calc
      q ^ (-((Nat.floor (c * (n : ℝ)) : ℕ) : ℝ))
          ≤ q ^ (1 - c * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
      _ = q * r ^ n := by
            rw [show (1 : ℝ) - c * (n : ℝ) = 1 + (-c) * (n : ℝ) by ring, Real.rpow_add hq0,
              Real.rpow_one, Real.rpow_mul hq0.le, Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    CA * (n : ℝ) * (2 / q ^ Nat.floor (c * (n : ℝ)))
        = 2 * CA * (n : ℝ) * (q ^ Nat.floor (c * (n : ℝ)))⁻¹ := by ring
    _ ≤ 2 * CA * (n : ℝ) * (q * r ^ n) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (2 * q * CA) * ((n : ℝ) ^ 1 * r ^ n) := by ring

end GeneralSecondCopyCollision

/-! ## Section 4: Quantitative Cutoff Schedule `y = ⌊κ n / log n⌋₊` & Explicit `κ^L V_y(h) + E` Ledger -/

section CutoffScheduleAndLedger

/-- Quantitative logarithmic cutoff schedule `y = ⌊κ * n / log n⌋₊`. -/
def genLogCutoff (κ : ℝ) (n : ℕ) : ℕ :=
  ⌊κ * (n : ℝ) / Real.log (n : ℝ)⌋₊

/-- Growing sieve block order `M = ⌊c_M * log n⌋₊` compatible with `y = ⌊κ * n / log n⌋₊`. -/
def genLogSieveOrder (cM : ℝ) (n : ℕ) : ℕ :=
  ⌊cM * Real.log (n : ℝ)⌋₊

/-- **Exact `log n` Cancellation Theorem**: inside any `BranchIIGapRegion p u v δ` (`p ≥ 5`),
setting `y = ⌊κ * n / log n⌋₊` and `M = ⌊c_M * log n⌋₊` cancels `log n` identically for all
`n ≥ 3` (`log n ≥ 1`), so the full `50 * (2 * ((4 * M + 6) * y)) ≤ m = n - u - v` room holds
whenever `100 * (4 * c_M + 6) * κ ≤ (1 + 2δ) / 3`! -/
theorem gen_cutoff_log_room {p n u v : ℕ} (hp : 5 ≤ p) (hn : 3 ≤ n) {δ κ cM : ℝ}
    (huv : u ≤ v) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2)
    (hB2 : 4 * (v : ℝ) ≤ (n : ℝ) + (u : ℝ) - δ * (n : ℝ))
    (hNotB1 : ((p : ℝ) - 1) * ((v : ℝ) - (u : ℝ)) > (n : ℝ) - (u : ℝ) - (v : ℝ) - δ * (n : ℝ))
    (hκ : 0 < κ) (hcM : 0 ≤ cM)
    (hsmall : 100 * (4 * cM + 6) * κ ≤ (1 + 2 * δ) / 3) :
    let y := genLogCutoff κ n
    let M := genLogSieveOrder cM n
    50 * (2 * ((4 * M + 6) * y)) ≤ n - u - v ∧
    46 * y ≤ n - u - v ∧
    y ≤ n := by
  dsimp only
  have hnpos : 0 < n := by omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by
        have h3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
        linarith)
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hm := (branchII_gap_degree_slack hp hnpos huv hδ0 hδh hB2 hNotB1).1
  have hy_le : (genLogCutoff κ n : ℝ) ≤ κ * (n : ℝ) / Real.log (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hM_le : (genLogSieveOrder cM n : ℝ) ≤ cM * Real.log (n : ℝ) :=
    Nat.floor_le (by positivity)
  have h4M6 : (4 * (genLogSieveOrder cM n : ℝ) + 6) ≤ (4 * cM + 6) * Real.log (n : ℝ) := by
    nlinarith
  have hRoomR : ((50 * (2 * ((4 * genLogSieveOrder cM n + 6) * genLogCutoff κ n)) : ℕ) : ℝ) ≤
      ((n - u - v : ℕ) : ℝ) := by
    push_cast
    calc
      50 * (2 * ((4 * (genLogSieveOrder cM n : ℝ) + 6) * (genLogCutoff κ n : ℝ)))
          = 100 * (4 * (genLogSieveOrder cM n : ℝ) + 6) * (genLogCutoff κ n : ℝ) := by ring
      _ ≤ 100 * ((4 * cM + 6) * Real.log (n : ℝ)) * (κ * (n : ℝ) / Real.log (n : ℝ)) := by
            have h1 : 0 ≤ 100 * (4 * (genLogSieveOrder cM n : ℝ) + 6) := by positivity
            have h2 : 0 ≤ κ * (n : ℝ) / Real.log (n : ℝ) := by positivity
            exact mul_le_mul (by linarith) hy_le (by positivity) (by positivity)
      _ = 100 * (4 * cM + 6) * κ * (n : ℝ) := by field_simp [hlog_pos.ne']
      _ ≤ (1 + 2 * δ) / 3 * (n : ℝ) := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n)
      _ ≤ ((n - u - v : ℕ) : ℝ) := hm
  have hRoom : 50 * (2 * ((4 * genLogSieveOrder cM n + 6) * genLogCutoff κ n)) ≤ n - u - v := by
    exact_mod_cast hRoomR
  have h46 : 46 * genLogCutoff κ n ≤ n - u - v := by
    have : 46 * genLogCutoff κ n ≤ 50 * (2 * ((4 * genLogSieveOrder cM n + 6) * genLogCutoff κ n)) := by
      have : 46 ≤ 100 * (4 * genLogSieveOrder cM n + 6) := by omega
      nlinarith
    exact this.trans hRoom
  have hyn : genLogCutoff κ n ≤ n := by omega
  exact ⟨hRoom, h46, hyn⟩

theorem gen_cutoff_log_pos {κ : ℝ} {n : ℕ} (hn : 3 ≤ n) (_hκ : 0 < κ)
    (hge : Real.log (n : ℝ) ≤ κ * (n : ℝ)) : 1 ≤ genLogCutoff κ n := by
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ((one_le_div hlog).mpr hge)).ne'

theorem relativeBlockTail_pow_tendsto_zero (d : ℕ) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ d * (relativeBlockTail M * Real.exp (relativeBlockTail M)))
      atTop (𝓝 0) := by
  have hRewrite (M : ℕ) : relativeBlockTail M = (3 : ℝ) ^ 10 * (1 / 4 : ℝ) ^ M := by
    calc relativeBlockTail M = (3 : ℝ) ^ 10 / (4 : ℝ) ^ M := by norm_num [relativeBlockTail, pow_mul]
      _ = (3 : ℝ) ^ 10 * (1 / 4 : ℝ) ^ M := by rw [div_pow, one_pow, mul_one_div]
  have hB : Tendsto relativeBlockTail atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul ((3 : ℝ) ^ 10)
    rw [mul_zero] at h; exact h.congr (fun M => (hRewrite M).symm)
  have hE : Tendsto (fun M : ℕ => Real.exp (relativeBlockTail M)) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hB
  have hBd : Tendsto (fun M : ℕ => (M : ℝ) ^ d * relativeBlockTail M) atTop (𝓝 0) := by
    rw [← mul_zero ((3 : ℝ) ^ 10)]
    refine ((tendsto_pow_const_mul_const_pow_of_lt_one d
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul
      ((3 : ℝ) ^ 10)).congr fun M => by rw [hRewrite]; ring
  simpa only [mul_assoc, zero_mul] using hBd.mul hE

/-- Explicit polynomial-decay rate of `relativeBlockTail (genLogSieveOrder cM n)` when
`M = ⌊c_M * log n⌋₊`: `≤ 4 * 3^10 * n^{-c_M * log 4}` for all `n ≥ 1`. -/
theorem relativeBlockTail_log_schedule_le {cM : ℝ} (_hcM : 0 < cM) {n : ℕ} (hn : 1 ≤ n) :
    relativeBlockTail (genLogSieveOrder cM n) ≤
      4 * (3 : ℝ) ^ 10 * (n : ℝ) ^ (-(cM * Real.log 4)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hRewrite : relativeBlockTail (genLogSieveOrder cM n) =
      (3 : ℝ) ^ 10 * (4 : ℝ) ^ (-((genLogSieveOrder cM n : ℕ) : ℝ)) := by
    have : relativeBlockTail (genLogSieveOrder cM n) =
        (3 : ℝ) ^ 10 / (4 : ℝ) ^ genLogSieveOrder cM n := by
      norm_num [relativeBlockTail, pow_mul]
    rw [this, div_eq_mul_inv, ← Real.rpow_natCast (4 : ℝ), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
  have hfl : cM * Real.log (n : ℝ) - 1 ≤ (genLogSieveOrder cM n : ℝ) := by
    have := Nat.lt_floor_add_one (cM * Real.log (n : ℝ))
    change cM * Real.log (n : ℝ) - 1 ≤ (⌊cM * Real.log (n : ℝ)⌋₊ : ℝ)
    linarith
  have h4 : (4 : ℝ) ^ (-((genLogSieveOrder cM n : ℕ) : ℝ)) ≤
      4 * (n : ℝ) ^ (-(cM * Real.log 4)) := by
    calc
      (4 : ℝ) ^ (-((genLogSieveOrder cM n : ℕ) : ℝ))
          ≤ (4 : ℝ) ^ (1 - cM * Real.log (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 * Real.exp (-(cM * Real.log 4) * Real.log (n : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one,
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
            congr 2; ring
      _ = 4 * (n : ℝ) ^ (-(cM * Real.log 4)) := by
            rw [mul_comm (-(cM * Real.log 4)), ← Real.rpow_def_of_pos hnR]
  rw [hRewrite]
  calc
    (3 : ℝ) ^ 10 * (4 : ℝ) ^ (-((genLogSieveOrder cM n : ℕ) : ℝ))
        ≤ (3 : ℝ) ^ 10 * (4 * (n : ℝ) ^ (-(cM * Real.log 4))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 4 * (3 : ℝ) ^ 10 * (n : ℝ) ^ (-(cM * Real.log 4)) := by ring

/-- Existence of a fixed rank cutoff `J₀` independent of `(n, u, v, y, h, slope)` making the
entire `O_q((2J₀ + 1)^6 q^{-η' J₀})` rank-tail constant `≤ ε`. -/
theorem gen_rank_cutoff_exists_eps {q η' C : ℝ} (hq : 2 ≤ q) (hη' : 0 < η') (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∀ M : ℕ,
      C * ∑ j ∈ Finset.Ico J₀ (J₀ + M), (2 * (j : ℝ) + 1) ^ 6 * q ^ (-(η' * (j : ℝ))) ≤ ε := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let α : ℝ := η' * Real.log q / 24
  let Csum : ℝ := Real.exp (6 * α) / (α ^ 6 * (1 - q ^ (-(η' / 2))))
  have hCsum : 0 < Csum := (gen_rank_tail_sum_bound hq hη' 0 0).1
  let r : ℝ := q ^ (-η')
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have ht : Tendsto (fun J₀ : ℕ => (C * Csum * (3 : ℝ) ^ 6) * (((J₀ + 1 : ℕ) : ℝ) ^ 6 * r ^ J₀))
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun J₀ : ℕ => ((J₀ + 1 : ℕ) : ℝ) ^ 6 * r ^ (J₀ + 1)) atTop (𝓝 0) :=
      (tendsto_pow_const_mul_const_pow_of_lt_one 6 hr0 hr1).comp (tendsto_add_atTop_nat 1)
    have hrpos : 0 < r := Real.rpow_pos_of_pos hq0 _
    have h := hshift.const_mul (C * Csum * (3 : ℝ) ^ 6 * r⁻¹)
    rw [mul_zero] at h
    exact h.congr fun J₀ => by rw [pow_succ]; field_simp [hrpos.ne']; ring
  obtain ⟨J₀, hJ₀⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  refine ⟨J₀, fun M => ?_⟩
  have hsum := (gen_rank_tail_sum_bound hq hη' J₀ M).2
  have hpow : (2 * (J₀ : ℝ) + 1) ^ 6 ≤ (3 : ℝ) ^ 6 * ((J₀ + 1 : ℕ) : ℝ) ^ 6 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 6
  have hrpow : q ^ (-(η' * (J₀ : ℝ))) = r ^ J₀ := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; ring
  calc
    C * ∑ j ∈ Finset.Ico J₀ (J₀ + M), (2 * (j : ℝ) + 1) ^ 6 * q ^ (-(η' * (j : ℝ)))
        ≤ C * (Csum * (2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum hC
    _ = C * Csum * (2 * (J₀ : ℝ) + 1) ^ 6 * r ^ J₀ := by rw [hrpow]; ring
    _ ≤ C * Csum * ((3 : ℝ) ^ 6 * ((J₀ + 1 : ℕ) : ℝ) ^ 6) * r ^ J₀ := by
          gcongr
    _ = (C * Csum * (3 : ℝ) ^ 6) * (((J₀ + 1 : ℕ) : ℝ) ^ 6 * r ^ J₀) := by ring
    _ ≤ ε := hJ₀.le

/-- **Explicit `κ^L * V_y(h) + E` Ledger** wiring Section 1's unconditional rank-rarity `L¹` tail
`O_q(V_y(h) * (2J₀ + 1)^6 * q^{-η' J₀})` together with the relative sieve loss, regularity cut,
and main-term/collision error `E`. -/
theorem gen_prop23_explicit_kappa_ledger {F : Type*} [Field F] [Fintype F]
    {n u v y NR dR L : ℕ} {slope : Fˣ} {h : F[X]} {κ : ℝ}
    (hq5 : 5 ≤ Fintype.card F) (hdR : 0 < dR) (huv : u + v < n)
    (r : GenBranchIIRow F n u v y slope h) (hy : 46 * y ≤ n - u - v)
    (_hκ : 0 < κ) (J₀ M : ℕ) (gb : ℕ → V F (n - u - v) → ℝ)
    (sieveLoss regLoss E : ℝ)
    (habs : ∀ j ∈ Finset.Ico J₀ (J₀ + M),
      2 * (NR : ℝ) * (dR : ℝ) * ((Fintype.card F : ℝ) / 4) ^ (j / 2 ^ NR) ≤
        (Fintype.card F : ℝ) ^ dR)
    (hL2 : ∀ j ∈ Finset.Ico J₀ (J₀ + M),
      (𝔼 x : V F (n - u - v), rankLongMajorantGen huv r j x * (gb j x) ^ 2) ≤
        3 * roughComparisonDensity F y h * ((2 * (j : ℝ) + 1) ^ 12) * genRankTau F NR dR j)
    (hRankCut :
      let q : ℝ := Fintype.card F
      let η' : ℝ := Real.log (q / 4) / ((2 ^ (NR + 1) : ℝ) * Real.log q)
      let Cτ : ℝ := 17 * (q / 4)
      let α : ℝ := η' * Real.log q / 24
      let Csum : ℝ := Real.exp (6 * α) / (α ^ 6 * (1 - q ^ (-(η' / 2))))
      Real.sqrt ((9 / 2 : ℝ) * Cτ) * Csum * (2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ))) ≤
        κ ^ L / 3)
    (hSieveCut : sieveLoss ≤ (κ ^ L / 3) * roughComparisonDensity F y h)
    (hRegCut : regLoss ≤ (κ ^ L / 3) * roughComparisonDensity F y h)
    (corr : ℝ)
    (hTotal : corr ≤ (∑ j ∈ Finset.Ico J₀ (J₀ + M),
        𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|) + sieveLoss + regLoss + E) :
    corr ≤ κ ^ L * roughComparisonDensity F y h + E := by
  have hV0 : 0 ≤ roughComparisonDensity F y h := (roughComparisonDensity_pos F (by omega) y h).le
  have htail := gen_rank_tail_l1_from_rarity hq5 hdR huv r hy J₀ M gb habs hL2
  have hrank : (∑ j ∈ Finset.Ico J₀ (J₀ + M), 𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|) ≤
      (κ ^ L / 3) * roughComparisonDensity F y h := by
    refine htail.trans ?_
    have := mul_le_mul_of_nonneg_right hRankCut hV0
    linarith
  linarith

end CutoffScheduleAndLedger

/-! ## Section 5: Flagship Combined General-`(F, p ≥ 5, slope, h)` Assembly Theorem -/

section FlagshipAssembly

/-- **Flagship Combined General-`(F, p ≥ 5, slope, h)` Track 1 Prop 2.3 Closure Theorem**:
assembles in one unconditional pure-Mathlib 4.36 declaration:
1. Exact `BranchIIGapRegion p u v δ` linear slack (`m = n - u - v ≥ (1 + 2δ)/3 · n`,
   `(p - 1)(v - u) > (1 - δ)/3 · n`),
2. Quantitative cutoff schedule `y = ⌊κ * n / log n⌋₊` with growing sieve order `M = ⌊c_M * log n⌋₊`,
3. Unconditional Hankel rank-rarity `τ(b) ≤ C_τ q^{-2η' b}` and explicit `κ^L * V_y(h) + E` ledger,
4. General-`(F, p ≥ 5, slope, h)` weighted regularity bound `√((β₁ + β₂ + β₃) exp(6) y^6)`,
5. Row-averaged second-copy collision union bound `≤ (A.natDegree / L_col) * 2 / q^k`,
6. Unconditional active-prime selection, greedy period packing, and odd-char Stepanov closure
   (`GeneralOddBranchII.sameJ_twoC_active_stepanov_closure`). -/
theorem general_odd_prop23_assembled {F : Type*} [Field F] [Fintype F]
    {p n u v NR dR L_exp : ℕ} [Fact p.Prime] [CharP F p]
    (hp : 5 ≤ p) (hn : 3 ≤ n) {δ κ cM : ℝ}
    (huv : u ≤ v) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2)
    (hB2 : 4 * (v : ℝ) ≤ (n : ℝ) + (u : ℝ) - δ * (n : ℝ))
    (hNotB1 : ((p : ℝ) - 1) * ((v : ℝ) - (u : ℝ)) > (n : ℝ) - (u : ℝ) - (v : ℝ) - δ * (n : ℝ))
    (hκ : 0 < κ) (hcM : 0 ≤ cM)
    (hsmall : 100 * (4 * cM + 6) * κ ≤ (1 + 2 * δ) / 3)
    (hlog : Real.log (n : ℝ) ≤ κ * (n : ℝ))
    {slope : Fˣ} {h : F[X]} (hdR : 0 < dR)
    (r : GenBranchIIRow F n u v (genLogCutoff κ n) slope h)
    -- (a) Rank-tail ledger inputs
    (J₀ Mband : ℕ) (gb : ℕ → V F (n - u - v) → ℝ) (sieveLoss regLoss E corr : ℝ)
    (habs : ∀ j ∈ Finset.Ico J₀ (J₀ + Mband),
      2 * (NR : ℝ) * (dR : ℝ) * ((Fintype.card F : ℝ) / 4) ^ (j / 2 ^ NR) ≤
        (Fintype.card F : ℝ) ^ dR)
    (hL2 : ∀ j ∈ Finset.Ico J₀ (J₀ + Mband),
      (𝔼 x : V F (n - u - v),
        rankLongMajorantGen (branchII_gap_degree_slack hp (by omega) huv hδ0 hδh hB2 hNotB1).2.2.2.2.1 r j x *
          (gb j x) ^ 2) ≤
        3 * roughComparisonDensity F (genLogCutoff κ n) h *
          ((2 * (j : ℝ) + 1) ^ 12) * genRankTau F NR dR j)
    (hRankCut :
      let q : ℝ := Fintype.card F
      let η' : ℝ := Real.log (q / 4) / ((2 ^ (NR + 1) : ℝ) * Real.log q)
      let Cτ : ℝ := 17 * (q / 4)
      let α : ℝ := η' * Real.log q / 24
      let Csum : ℝ := Real.exp (6 * α) / (α ^ 6 * (1 - q ^ (-(η' / 2))))
      Real.sqrt ((9 / 2 : ℝ) * Cτ) * Csum * (2 * (J₀ : ℝ) + 1) ^ 6 * q ^ (-(η' * (J₀ : ℝ))) ≤
        κ ^ L_exp / 3)
    (hSieveCut : sieveLoss ≤ (κ ^ L_exp / 3) * roughComparisonDensity F (genLogCutoff κ n) h)
    (hRegCut : regLoss ≤ (κ ^ L_exp / 3) * roughComparisonDensity F (genLogCutoff κ n) h)
    (hTotal : corr ≤ (∑ j ∈ Finset.Ico J₀ (J₀ + Mband),
        𝔼 x : V F (n - u - v), r.rowRough x * |gb j x|) + sieveLoss + regLoss + E)
    -- (b) Second-copy collision average inputs
    {k Δ Lcol : ℕ} (Acol acol bcol ccol dcol : F[X]) (hAcol : Acol ≠ 0)
    (Scol : Finset F[X]) (hLcol : 0 < Lcol)
    (hScol : ∀ P ∈ Scol, P.Monic ∧ Irreducible P ∧ P ∣ Acol ∧
      Lcol ≤ P.natDegree ∧ k ≤ P.natDegree ∧ ¬ P ∣ ccol)
    (hdir : ∀ z : V F k × V F k, z.1.val ^ p + X * z.2.val ^ p ∈ V F Δ)
    -- (c) Active-prime Stepanov closure inputs
    {g B Dtot : ℕ} (R₁ R₂ : ScaledPowerRow F p g) (Lmod : F[X])
    (hh0 : h ≠ 0) (hLmod0 : Lmod ≠ 0)
    (hbudget : h.natDegree + Lmod.natDegree + 3 * repeatedHalfDegree R₁.W +
      smallDistinctDegree R₁.W B < R₁.W.natDegree)
    (hEligible : ∀ P : F[X], P.Monic → Irreducible P → B < P.natDegree →
      P ∣ R₁.W → ¬ P ∣ h → ¬ P ∣ Lmod → ¬ P ∣ R₁.slope ∧ P ∉ R₂.factors)
    (hDegBound : ∀ P : F[X], P ∈ largeSimplePrimes R₁.W B → P.natDegree ≤ g)
    (hSmooth₁ : ∀ P ∈ largeSimplePrimes R₁.W B,
      ∀ Q ∈ (R₁.factors.erase P).filter (fun Q => ¬ Q ∣ R₁.slope), Q.natDegree ≤ B)
    (hSmooth₂ : ∀ Q ∈ R₂.factors.filter (fun Q => ¬ Q ∣ R₂.slope), Q.natDegree ≤ B)
    (hTot : ∀ P ∈ largeSimplePrimes R₁.W B,
      ∑ Q ∈ ((R₁.factors.erase P).filter (fun Q => ¬ Q ∣ R₁.slope)) ∪
          (R₂.factors.filter (fun Q => ¬ Q ∣ R₂.slope)), Q.natDegree ≤ Dtot)
    (hfit : ∀ P ∈ largeSimplePrimes R₁.W B, 2 * B + P.natDegree ≤ g)
    (ξ : AddChar (V F g) ℂ) :
    let y := genLogCutoff κ n
    let M := genLogSieveOrder cM n
    (1 ≤ y ∧ 50 * (2 * ((4 * M + 6) * y)) ≤ n - u - v ∧ 46 * y ≤ n - u - v) ∧
    (corr ≤ κ ^ L_exp * roughComparisonDensity F y h + E) ∧
    ((𝔼 t : V F Δ, if ∃ P ∈ Scol,
      P ∣ (acol * (X ^ Δ + t.val) ^ 2 + bcol * (X ^ Δ + t.val) -
        ccol * (X ^ Δ + t.val).derivative + dcol) then (1 : ℝ) else 0) ≤
      ((Acol.natDegree / Lcol : ℕ) : ℝ) * (2 / (Fintype.card F : ℝ) ^ k)) ∧
    (∃ (P : F[X]) (r' : ℕ) (Mper : Fin (r' + 1) → F[X]),
      P.Monic ∧ Irreducible P ∧ B < P.natDegree ∧
      ¬ P ∣ h ∧ ¬ P ∣ Lmod ∧ P ∉ R₂.factors ∧
      r' + 1 ≤ Dtot / (B + 1) + 1 ∧
      (∀ j, (Mper j).Monic ∧ ¬ P ∣ Mper j ∧ (Mper j).natDegree + P.natDegree ≤ g) ∧
      ∀ (f : Fin (r' + 1) → F[X] → ℂ),
        (∀ j, PolyPeriodic (Mper j) (f j)) → (∀ j, normBoundOne (f j)) →
        let N := 2 ^ (r' + 1)
        let qP := (Fintype.card F : ℝ) ^ P.natDegree
        ‖𝔼 t : V F g, (∏ j, f j t.1) * (ξ t *
          ((UniqueFactorizationMonoid.moebius (R₁.eval t.1) *
            UniqueFactorizationMonoid.moebius (R₂.eval t.1) : ℤ) : ℂ))‖ ^ N ≤
          (16 * (2 ^ (r' + 1) : ℝ)) / Real.sqrt qP + ((N * N - N : ℕ) : ℝ) / qP) := by
  have hq5 : 5 ≤ Fintype.card F := by
    obtain ⟨m, _, hm⟩ := FiniteField.card F p
    rw [hm]
    exact hp.trans (Nat.le_self_pow m.ne_zero p)
  have hgap := branchII_gap_degree_slack hp (by omega) huv hδ0 hδh hB2 hNotB1
  have hroom := gen_cutoff_log_room hp hn huv hδ0 hδh hB2 hNotB1 hκ hcM hsmall
  have hy1 := gen_cutoff_log_pos hn hκ hlog
  refine ⟨⟨hy1, hroom.1, hroom.2.1⟩, ?_, ?_, ?_⟩
  · exact gen_prop23_explicit_kappa_ledger (NR := NR) hq5 hdR hgap.2.2.2.2.1 r hroom.2.1 hκ J₀ Mband gb
      sieveLoss regLoss E habs hL2 hRankCut hSieveCut hRegCut corr hTotal
  · exact selected_collision_union_bound_gen Acol acol bcol ccol dcol hAcol Scol Lcol hLcol hScol hdir
  · exact sameJ_twoC_active_stepanov_closure hp R₁ R₂ h Lmod hh0 hLmod0 hbudget hEligible
      hDegBound hSmooth₁ hSmooth₂ hTot hfit ξ

end FlagshipAssembly

end
end OddTwin.P5.GeneralOddClosure

/-! ## Transitive Axiom Audit -/

#print axioms OddTwin.P5.GeneralOddClosure.gen_primeD_card_lower
#print axioms OddTwin.P5.GeneralOddClosure.gen_primeD_nonempty
#print axioms OddTwin.P5.GeneralOddClosure.gen_primeD_denominator_card
#print axioms OddTwin.P5.GeneralOddClosure.gen_primeD_base
#print axioms OddTwin.P5.GeneralOddClosure.gen_primeD_scaled_hankel_eq
#print axioms OddTwin.P5.GeneralOddClosure.gen_primeD_annihilation_ratio
#print axioms OddTwin.P5.GeneralOddClosure.gen_rank_given_r_prime_d_decay
#print axioms OddTwin.P5.GeneralOddClosure.coprime_equal_degree_boxes_span_gen
#print axioms OddTwin.P5.GeneralOddClosure.hankel_equal_degree_multiplier_rank_sum_gen
#print axioms OddTwin.P5.GeneralOddClosure.gen_at_most_one_half_rank_loss
#print axioms OddTwin.P5.GeneralOddClosure.gen_ordered_slot_union_mass
#print axioms OddTwin.P5.GeneralOddClosure.gen_ordered_prefix_union_mass
#print axioms OddTwin.P5.GeneralOddClosure.gen_unconditioned_product_tail
#print axioms OddTwin.P5.GeneralOddClosure.gen_rank_bad_r_at_most_one
#print axioms OddTwin.P5.GeneralOddClosure.gen_rank_bad_r_union_mass
#print axioms OddTwin.P5.GeneralOddClosure.gen_rank_good_r_final_floor
#print axioms OddTwin.P5.GeneralOddClosure.gen_fixed_rank_rarity_unconditional
#print axioms OddTwin.P5.GeneralOddClosure.genRankTau_le_q_pow
#print axioms OddTwin.P5.GeneralOddClosure.gen_boolean_period_tail
#print axioms OddTwin.P5.GeneralOddClosure.gen_actual_rank_raw_tail
#print axioms OddTwin.P5.GeneralOddClosure.gen_rank_tail_l1_from_rarity
#print axioms OddTwin.P5.GeneralOddClosure.sameJ_local_forbidden_card_gen
#print axioms OddTwin.P5.GeneralOddClosure.card_additive_box_canonical_tests_gen
#print axioms OddTwin.P5.GeneralOddClosure.sameJ_actual_test_moment_gen
#print axioms OddTwin.P5.GeneralOddClosure.two_sieve_state_mass_gen
#print axioms OddTwin.P5.GeneralOddClosure.two_sieve_state_mass_polynomial_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_sieve_second_moment_gen
#print axioms OddTwin.P5.GeneralOddClosure.sameJ_weighted_exceptional_gen
#print axioms OddTwin.P5.GeneralOddClosure.card_selected_affine_wronskian_jet_gen
#print axioms OddTwin.P5.GeneralOddClosure.card_derivative_divisible_square_gen
#print axioms OddTwin.P5.GeneralOddClosure.card_selected_wronskian_square_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_square_witness_tail_p5_decay
#print axioms OddTwin.P5.GeneralOddClosure.selected_square_witness_tail_le_p5
#print axioms OddTwin.P5.GeneralOddClosure.selected_tiny_physical_rankin_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_weighted_regularity_bound_gen
#print axioms OddTwin.P5.GeneralOddClosure.regular_implies_active_prime_budget_gen
#print axioms OddTwin.P5.GeneralOddClosure.gen_variance_transfer_cs
#print axioms OddTwin.P5.GeneralOddClosure.gen_rough_unit_density_half
#print axioms OddTwin.P5.GeneralOddClosure.selected_collision_coordinate_fibre_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_collision_box_count_gen
#print axioms OddTwin.P5.GeneralOddClosure.selectedK_frobenius_perturbation_gen
#print axioms OddTwin.P5.GeneralOddClosure.frobeniusResidue_injective_low_box_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_collision_direction_mem_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_physical_collision_local_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_physical_collision_probability_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_collision_union_bound_gen
#print axioms OddTwin.P5.GeneralOddClosure.selected_collision_beta_tendsto_gen
#print axioms OddTwin.P5.GeneralOddClosure.gen_cutoff_log_room
#print axioms OddTwin.P5.GeneralOddClosure.gen_cutoff_log_pos
#print axioms OddTwin.P5.GeneralOddClosure.relativeBlockTail_pow_tendsto_zero
#print axioms OddTwin.P5.GeneralOddClosure.relativeBlockTail_log_schedule_le
#print axioms OddTwin.P5.GeneralOddClosure.gen_rank_cutoff_exists_eps
#print axioms OddTwin.P5.GeneralOddClosure.gen_prop23_explicit_kappa_ledger
#print axioms OddTwin.P5.GeneralOddClosure.general_odd_prop23_assembled
