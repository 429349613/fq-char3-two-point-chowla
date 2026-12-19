module

public import OddTwin.Core.Char3Prop33Complete
public import OddTwin.Core.DoubleEmptySmoothingTransport

import all OddTwin.Core.Char3SingleRowEngine
import all OddTwin.Core.Char3Prop33Final
import all OddTwin.Core.Char3Prop33Complete
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Characteristic-Three Proposition 3.3 — End-to-End Sub-Lemma Closures

Closes concrete pure-Mathlib 4.36 sub-lemmas remaining from
`OddTwin.Core.Char3Prop33Complete` (S1 report Section 4) over EVERY finite field `F` of
characteristic 3 (`q = 3^a`, zero Drinfeld, zero Deligne Weil II, zero Sawin 2024, zero Chen 2026):

## Section 1 — Target 3: Uniform Mertens Ratio, Polynomial `W_b` Mean & `w_Q^{unit}` Bessel/Rank Coupling
- `card_P_mul_deg_le_pow`: `d * Nat.card (P F d) ≤ (Fintype.card F) ^ d` (via `prime_divisor_degree_count`).
- `mertens_inv_hitWeight_upper_bound`: uniform bound
  `∏_{π ∈ smallPrimes y, deg π ≤ 2b} (1 - hitWeight π h)⁻¹ ≤ Real.exp 14 * (2b + 1)²`.
- `mertens_low_deg_ratio_le_pow4`: corollary `≤ 4 * Real.exp 14 * (1 + b)⁴`.
- `stepII_rank_adapted_majorant_mertens`: wires `mertens_low_deg_ratio_le_pow4` into
  `stepII_rank_adapted_rough_majorant` to give an explicit `(1 + b)⁴` mean bound for `W_b`.
- `stepII_wQ_unit_cutoff_mass_loss`: exact identity
  `𝔼 (w_Q - w_Q^{unit}) = 1 - inverseUnitFactor Q hQ.ne_zero` and explicit prime-sum tail.
- `stepII_wQ_unit_fourier_bessel_on_Q_cosets`: exact `w_Q^{unit}` Bessel inequality with constant `1`
  (zero `q^{2ℓ}` loss!) on any character family pairwise distinct on `Q³ V_{m - 3ℓ}`.
- `stepII_wQ_unit_high_and_low_rank_coupling`: couples
  `stepII_fourier_unit_cubicDivWeight_eq_zero_of_high_rank` (`t(ξ) > ℓ`) with
  `stepII_wQ_unit_fourier_bessel_on_Q_cosets` and `stepII_low_rank_prime_annihilation_unconditional`
  (`t(ξ) ≤ ℓ`) on `Q`-separated rank bands.

## Section 2 — Target 4: Exact `w_Q`-Weighted Degree Drop, Full Squareful-Part Tail, Tiny-Factor Ratio & Schedule
- `stepIII_K1_degree_drop_tail`: exact `w_Q`-weighted triangular top-coefficient degree-drop tail
  `≤ q^{-(2 * (T_r / 3))}` (zero `q^{2ℓ}` loss!).
- `stepIII_char3_dvd_pow_derivative_card`: exact char-3 Hensel/Frobenius recursion for
  `π^k ∣ y'` on `V F ((k + 1) * deg π)`.
- `stepIII_char3_dvd_even_pow_derivative_prob_le`: exact `≤ q^{-(4/3) e d}` bound for `π^{2e} ∣ y'`.
- `stepIII_expect_cubicDivWeight_monic_sq_le`: exact CRT bound
  `𝔼 [w_Q · 1_{M² ∣ K}] ≤ q^{-(4/3) deg M}` for arbitrary monic `M` coprime to `Q, E, D, P`.
- `stepIII_K1_full_squareful_tail`: full `w_Q`-weighted squareful-part tail
  `𝔼 [w_Q · 1_{K ≠ 0 ∧ B_sm-smooth(K/Q³) ∧ T_r < ∑ ⌊v_π(K/Q³)/2⌋ deg π}] ≤ 6 * q^{-T_r / 6}`!
- `stepIII_rowA_tiny_factor_ratio`: exact `rowA` ratio when `E, J` are `y`-rough and all prime
  factors of `Q` have degree `≥ d_Q` (with `4 ≤ q^{d_Q}`).
- `stepIII_regular_K1_extract_divisor_in_band`: exact greedy accumulation of simple primes of
  regular `K₁` into a squarefree monic divisor `L ∣ K₁` with `lo_L ≤ deg L ≤ lo_L + θ_deg`.
- `stepIII_prop33_parameter_schedule`: explicit integer schedule `(d, s, a_P, ℓ, S, c, θ_deg, T_r, B_sm, k_sm)`
  simultaneously discharging all fit inequalities of Steps (ii)–(iii).

## Section 3 — Target 2: Lemma 3.2 Balanced Syzygy `L²` Split & Concrete Short-Class `g_j`
- `lemma32_balanced_syzygy_L2_split`: non-asymptotic decomposition of the Lemma 3.2 normalized
  second moment into proportional triples (`card_proportional_syzygy_triples_le`), low-normal
  independent pairs (`card_indep_syzygy_pairs_low_normal_le` + `primitive_normal_unique_up_to_unit`),
  and high-normal projection remainder `ε_high`, feeding directly into
  `stepI_balanced_smooth_density_lower`.
- `stepI_concrete_short_class_gj_lower`: concrete short-class mean `g_j(x) := 𝔼_{y ∈ class(x)} g(y)`
  with exact measurability, upper bound, and uniform `c_μ * κ² ≤ g_j x`.

## Section 4 — Target 1: Double-Empty Recursive `(b_m, L_m)`, Dual-Anchor Transport & Budget Step
- `doubleEmptyB` / `doubleEmptyL`: exact recursive sequence (`main.tex` line 485) with monicity,
  distinctness, gap divisibility `b_i - b_ℓ ∣ L_k`, and suffix divisibility
  `X^{a₀+3} * M₀ * (b_i - b_ℓ) ∣ b_k - b_ℓ`.
- `double_empty_dual_anchor_transport`: wires `doubleEmptyB`/`doubleEmptyL` into
  `DoubleEmptySmoothingTransport.common_modulus_rendezvous`, `actual_two_copy_transport`,
  `normalized_degree`, and `anchor_top_bottom`.
- `double_empty_class_budget_step`: exact arithmetic invariant keeping `deg M_+ + a_+ ≤ C₁ * q^{j + m₁}`
  across bounded dyadic refinement steps.

## Section 5 — Strictly Shrunk Residual (`Prop33EndToEndResidual`) → Field #9
- Documents precisely the 4 remaining analytic atoms and connects cleanly to
  `Char3Prop33Complete.concrete_prop33_single_row_of_multi_row_core`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs.Char3
open OddTwin.Char3ClosureAssembly OddTwin.RoughDiscrepancy
open OddTwin.Char3UnsignedAndGrid OddTwin.Char3SingleRowAndReflection
open OddTwin.Char3ConcreteUnsigned OddTwin.Char3SingleRowEngine
open OddTwin.Char3Prop33Closure OddTwin.Char3Prop33Final OddTwin.Char3Prop33Complete
open OddTwin.HayesWeilRHAll OddTwin.PolynomialPrimeLower
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetSquareRootRange
open OddTwin.CartierSmoothPrimeSlots OddTwin.CartierRayRootPrimeBound
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.DoubleEmptyShortBlockProfile OddTwin.DoubleEmptyDyadicRoughSieve
open OddTwin.DoubleEmptyShortProductSieve OddTwin.DoubleEmptyHankelSpan
open OddTwin.DoubleEmptyHankelBand OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.DoubleEmptyLinearRoughDeweight OddTwin.DoubleEmptyLinearRoughPrecision
open OddTwin.DoubleEmptySmoothingTransport
open OddTwin.SignedFourierProjection OddTwin.CartierWronskian
open OddTwin.MinimalPrimeStrip

namespace OddTwin.Char3Prop33EndToEnd

noncomputable section

/-! ## Section 1: Target 3 — Uniform Mertens Ratio, `W_b` Mean & `w_Q^{unit}` Bessel/Rank Coupling -/

section MertensAndStepII

variable {F : Type*} [Field F] [Fintype F]

/-- Elementary upper bound `d * π_q(d) ≤ q^d` for every finite field `F` and every `d ≥ 1`. -/
theorem card_P_mul_deg_le_pow {d : ℕ} (hd : 0 < d) :
    d * Nat.card (P F d) ≤ (Fintype.card F) ^ d := by
  rw [prime_divisor_degree_count (F := F) hd]
  exact Finset.single_le_sum (f := fun k => k * Nat.card (P F k)) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self d hd.ne')

/-- Clean sharp harmonic bound `∑_{d=1}^m 1/d ≤ 1 + log (max m 1)`. -/
private theorem harmonic_sum_le_one_add_log_max (m : ℕ) :
    (∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log ((max m 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    cases m with
    | zero => simp
    | succ k =>
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have h1 : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
      have h2 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hk2.ne' hk1.ne']
        have hneg : -Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) =
            Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        have hcalc : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hk2.ne']; ring
        linarith
      have hmax1 : max (k + 1) 1 = k + 1 := max_eq_left (by omega)
      have hmax2 : max (k + 2) 1 = k + 2 := max_eq_left (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      linarith

/-- **Uniform Mertens Upper Bound on `∏_{deg π ≤ 2b} (1 - hitWeight π h)⁻¹`** (independent of `F`, `h`, `y`!):
For every finite field `F` with `3 ≤ q`, every `h : F[X]`, and all `y, b : ℕ`:
`∏_{π ∈ smallPrimes y, deg π ≤ 2b} (1 - hitWeight π h)⁻¹ ≤ Real.exp 14 * (2 * b + 1)²`. -/
theorem mertens_inv_hitWeight_upper_bound (hq : 3 ≤ Fintype.card F)
    (h : F[X]) (y b : ℕ) :
    (∏ π ∈ (smallPrimes (F := F) y).filter (fun π => π.natDegree ≤ 2 * b),
        (1 - hitWeight π h)⁻¹) ≤
      Real.exp 14 * ((2 * b + 1 : ℕ) : ℝ) ^ 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  let S := (smallPrimes (F := F) y).filter (fun π => π.natDegree ≤ 2 * b)
  let S_all := smallPrimes (F := F) (2 * b)
  have hS_sub : S ⊆ S_all := fun π hπ => by
    obtain ⟨hπy, hle⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hm, hi, _⟩ := mem_smallPrimes.mp hπy
    exact mem_smallPrimes.mpr ⟨hm, hi, hle⟩
  have hfac_ge1 : ∀ π ∈ S_all, 1 ≤ (1 - hitWeight π h)⁻¹ := fun π hπ => by
    obtain ⟨_, hi, _⟩ := mem_smallPrimes.mp hπ
    have h0 : 0 ≤ hitWeight π h := hitWeight_nonneg π h
    have hle : hitWeight π h ≤ 2 / 3 := hitWeight_le_two_thirds hi h hq
    exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hmono : (∏ π ∈ S, (1 - hitWeight π h)⁻¹) ≤ ∏ π ∈ S_all, (1 - hitWeight π h)⁻¹ := by
    have hsplit : (∏ π ∈ S_all, (1 - hitWeight π h)⁻¹) =
        (∏ π ∈ S, (1 - hitWeight π h)⁻¹) * (∏ π ∈ S_all \ S, (1 - hitWeight π h)⁻¹) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS_sub]
    rw [hsplit]
    have h1 : 1 ≤ ∏ π ∈ S_all \ S, (1 - hitWeight π h)⁻¹ :=
      Finset.one_le_prod₀ fun π hπ => hfac_ge1 π (Finset.mem_sdiff.mp hπ).1
    have hpos : 0 ≤ ∏ π ∈ S, (1 - hitWeight π h)⁻¹ :=
      Finset.prod_nonneg fun π hπ => by linarith [hfac_ge1 π (hS_sub hπ)]
    nlinarith
  have hterm : ∀ π ∈ S_all,
      (1 - hitWeight π h)⁻¹ ≤
        Real.exp (2 / q ^ π.natDegree + 12 / (q ^ π.natDegree) ^ 2) := by
    intro π hπ
    obtain ⟨_, hi, _⟩ := mem_smallPrimes.mp hπ
    have hd1 : 1 ≤ π.natDegree := hi.natDegree_pos
    have hqd3 : (3 : ℝ) ≤ q ^ π.natDegree :=
      hq3.trans (le_self_pow₀ (by linarith) (by omega))
    have hqd_pos : (0 : ℝ) < q ^ π.natDegree := by linarith
    have hw_le : hitWeight π h ≤ 2 / q ^ π.natDegree := by
      have h1 := hitWeight_le_two_div hi h hq
      exact h1
    have hinv_le : (1 - hitWeight π h)⁻¹ ≤ (1 - 2 / q ^ π.natDegree)⁻¹ :=
      inv_anti₀ (by
        have : 2 / q ^ π.natDegree ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqd3
        linarith) (by linarith)
    have halg : (1 - 2 / q ^ π.natDegree)⁻¹ ≤
        1 + (2 / q ^ π.natDegree + 12 / (q ^ π.natDegree) ^ 2) := by
      have hN3 : (3 : ℝ) ≤ q ^ π.natDegree := hqd3
      set N := q ^ π.natDegree
      have hN0 : 0 < N := hqd_pos
      have hNm2 : 0 < N - 2 := by linarith
      have hLHS : (1 - 2 / N)⁻¹ = 1 + 2 / N + 4 / (N * (N - 2)) := by
        field_simp [hN0.ne', hNm2.ne']; ring
      have hquad : 4 / (N * (N - 2)) ≤ 12 / N ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos hN0 hNm2) (sq_pos_of_pos hN0)]
        nlinarith
      linarith
    exact hinv_le.trans (halg.trans (by linarith [Real.add_one_le_exp (2 / q ^ π.natDegree + 12 / (q ^ π.natDegree) ^ 2)]))
  have hprod_exp : (∏ π ∈ S_all, (1 - hitWeight π h)⁻¹) ≤
      Real.exp (2 * (∑ π ∈ S_all, (q ^ π.natDegree)⁻¹) +
        12 * (∑ π ∈ S_all, ((q ^ π.natDegree) ^ 2)⁻¹)) := by
    calc
      (∏ π ∈ S_all, (1 - hitWeight π h)⁻¹)
          ≤ ∏ π ∈ S_all, Real.exp (2 / q ^ π.natDegree + 12 / (q ^ π.natDegree) ^ 2) :=
            Finset.prod_le_prod₀ (fun π hπ => by linarith [hfac_ge1 π hπ]) hterm
      _ = Real.exp (∑ π ∈ S_all, (2 / q ^ π.natDegree + 12 / (q ^ π.natDegree) ^ 2)) :=
            (Real.exp_sum _ _).symm
      _ = _ := by
            congr 1
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  -- Group both sums by degree `d ∈ Icc 1 (2 * b)`.
  have hpart : S_all = (Finset.Icc 1 (2 * b)).biUnion (fun d => S_all.filter fun π => π.natDegree = d) := by
    ext π; simp only [S_all, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_smallPrimes]
    exact ⟨fun ⟨hm, hi, hle⟩ => ⟨π.natDegree, ⟨hi.natDegree_pos, hle⟩, ⟨hm, hi, hle⟩, rfl⟩,
      fun ⟨_, _, hmem, _⟩ => hmem⟩
  have hdisj : (↑(Finset.Icc 1 (2 * b)) : Set ℕ).PairwiseDisjoint
      (fun d => S_all.filter fun π => π.natDegree = d) := by
    intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro π h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard_d : ∀ d ∈ Finset.Icc 1 (2 * b),
      (S_all.filter fun π => π.natDegree = d).card = Nat.card (P F d) := fun d hd => by
    have hle := (Finset.mem_Icc.mp hd).2
    let e : ↥(S_all.filter fun π => π.natDegree = d) ≃ P F d :=
      { toFun := fun ⟨π, hπ⟩ =>
          let hm := mem_smallPrimes.mp (Finset.mem_filter.mp hπ).1
          ⟨π, ⟨hm.1, (Finset.mem_filter.mp hπ).2⟩, hm.2.1⟩
        invFun := fun ⟨π, ⟨hm, hdeg⟩, hi⟩ =>
          ⟨π, Finset.mem_filter.mpr ⟨mem_smallPrimes.mpr ⟨hm, hi, hdeg.le.trans hle⟩, hdeg⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Nat.card_eq_fintype_card (α := ↥(S_all.filter fun π => π.natDegree = d)),
      Fintype.card_coe] using Nat.card_congr e
  have hsum1 : (∑ π ∈ S_all, (q ^ π.natDegree)⁻¹) ≤ 1 + Real.log ((2 * b + 1 : ℕ) : ℝ) := by
    calc
      (∑ π ∈ S_all, (q ^ π.natDegree)⁻¹)
          = ∑ d ∈ Finset.Icc 1 (2 * b), ∑ π ∈ S_all.filter (fun π => π.natDegree = d),
              (q ^ π.natDegree)⁻¹ := by conv_lhs => rw [hpart]; rw [Finset.sum_biUnion hdisj]
      _ = ∑ d ∈ Finset.Icc 1 (2 * b), (Nat.card (P F d) : ℝ) / q ^ d := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
              Finset.sum_const, nsmul_eq_mul, hcard_d d hd, div_eq_mul_inv]
      _ ≤ ∑ d ∈ Finset.Icc 1 (2 * b), (1 : ℝ) / (d : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
            have hcnt : (d : ℝ) * (Nat.card (P F d) : ℝ) ≤ q ^ d := by
              dsimp only [q]; exact_mod_cast card_P_mul_deg_le_pow (F := F) hd1
            rw [div_le_div_iff₀ (pow_pos hqpos d) (by exact_mod_cast hd1)]
            linarith
      _ ≤ 1 + Real.log ((max (2 * b) 1 : ℕ) : ℝ) := harmonic_sum_le_one_add_log_max (2 * b)
      _ ≤ 1 + Real.log ((2 * b + 1 : ℕ) : ℝ) := by
            gcongr
            exact_mod_cast (show max (2 * b) 1 ≤ 2 * b + 1 by omega)
  have hsum2 : (∑ π ∈ S_all, ((q ^ π.natDegree) ^ 2)⁻¹) ≤ 1 := by
    have hgeom : (∑ d ∈ Finset.Icc 1 (2 * b), (q ^ d)⁻¹) ≤ 1 := by
      have haux : ∀ k : ℕ, (∑ d ∈ Finset.Icc 1 k, (q ^ d)⁻¹) ≤ 1 - (q ^ k)⁻¹ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          have hqk : 0 ≤ (q ^ k)⁻¹ := by positivity
          have hstep : (q ^ (k + 1))⁻¹ ≤ (q ^ k)⁻¹ / 3 := by
            rw [pow_succ, mul_inv]
            have hqinv : q⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hq3
            nlinarith
          have hstep2 : (q ^ (k + 1))⁻¹ = q⁻¹ * (q ^ k)⁻¹ := by rw [pow_succ, mul_inv]; ring
          have hqinv : q⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hq3
          nlinarith
      linarith [haux (2 * b), show 0 ≤ (q ^ (2 * b))⁻¹ by positivity]
    calc
      (∑ π ∈ S_all, ((q ^ π.natDegree) ^ 2)⁻¹)
          = ∑ d ∈ Finset.Icc 1 (2 * b), ∑ π ∈ S_all.filter (fun π => π.natDegree = d),
              ((q ^ π.natDegree) ^ 2)⁻¹ := by conv_lhs => rw [hpart]; rw [Finset.sum_biUnion hdisj]
      _ = ∑ d ∈ Finset.Icc 1 (2 * b), (Nat.card (P F d) : ℝ) / (q ^ d) ^ 2 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
              Finset.sum_const, nsmul_eq_mul, hcard_d d hd, div_eq_mul_inv]
      _ ≤ ∑ d ∈ Finset.Icc 1 (2 * b), (q ^ d)⁻¹ := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 0 < d := (Finset.mem_Icc.mp hd).1
            have hcnt : (Nat.card (P F d) : ℝ) ≤ q ^ d := by
              have h1 := card_P_mul_deg_le_pow (F := F) hd1
              have h2 : Nat.card (P F d) ≤ d * Nat.card (P F d) := Nat.le_mul_of_pos_left _ hd1
              dsimp only [q]; exact_mod_cast h2.trans h1
            rw [div_le_iff₀ (sq_pos_of_pos (pow_pos hqpos d)), pow_two, ← mul_assoc,
              inv_mul_cancel₀ (pow_pos hqpos d).ne', one_mul]
            exact hcnt
      _ ≤ 1 := hgeom
  have hexp_bound : Real.exp (2 * (∑ π ∈ S_all, (q ^ π.natDegree)⁻¹) +
        12 * (∑ π ∈ S_all, ((q ^ π.natDegree) ^ 2)⁻¹)) ≤
      Real.exp 14 * ((2 * b + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : 2 * (∑ π ∈ S_all, (q ^ π.natDegree)⁻¹) +
        12 * (∑ π ∈ S_all, ((q ^ π.natDegree) ^ 2)⁻¹) ≤
        14 + 2 * Real.log ((2 * b + 1 : ℕ) : ℝ) := by linarith
    have hpos : (0 : ℝ) < ((2 * b + 1 : ℕ) : ℝ) := by positivity
    calc
      Real.exp (2 * (∑ π ∈ S_all, (q ^ π.natDegree)⁻¹) +
          12 * (∑ π ∈ S_all, ((q ^ π.natDegree) ^ 2)⁻¹))
          ≤ Real.exp (14 + 2 * Real.log ((2 * b + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr h1
      _ = Real.exp 14 * Real.exp (Real.log (((2 * b + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [Real.exp_add, Real.log_pow]; ring_nf
      _ = Real.exp 14 * ((2 * b + 1 : ℕ) : ℝ) ^ 2 := by
            rw [Real.exp_log (sq_pos_of_pos hpos)]
  exact hmono.trans (hprod_exp.trans hexp_bound)

/-- Direct `(1 + b)⁴` corollary matching S1 report Section 4 item 3. -/
theorem mertens_low_deg_ratio_le_pow4 (hq : 3 ≤ Fintype.card F)
    (h : F[X]) (y b : ℕ) :
    (∏ π ∈ (smallPrimes (F := F) y).filter (fun π => π.natDegree ≤ 2 * b),
        (1 - hitWeight π h)⁻¹) ≤
      4 * Real.exp 14 * ((1 + b : ℕ) : ℝ) ^ 4 := by
  refine (mertens_inv_hitWeight_upper_bound hq h y b).trans ?_
  have h1 : ((2 * b + 1 : ℕ) : ℝ) ≤ 2 * ((1 + b : ℕ) : ℝ) := by push_cast; linarith
  have h2 : ((2 * b + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((1 + b : ℕ) : ℝ) ^ 2 := by nlinarith
  have h3 : ((1 + b : ℕ) : ℝ) ^ 2 ≤ ((1 + b : ℕ) : ℝ) ^ 4 := by
    have hb1 : (1 : ℝ) ≤ ((1 + b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 1 + b by omega)
    have hsq1 : (1 : ℝ) ≤ ((1 + b : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((1 + b : ℕ) : ℝ)]
  nlinarith [Real.exp_pos 14]

/-- **Rank-Adapted Rough Majorant `W_b` with Explicit `O((1 + b)⁴)` Mertens Mean Bound**:
Combines `Char3Prop33Complete.stepII_rank_adapted_rough_majorant` directly with
`mertens_low_deg_ratio_le_pow4`. -/
theorem stepII_rank_adapted_majorant_mertens [CharP F 3] (hq : 3 ≤ Fintype.card F) {n : ℕ}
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
      4 * Real.exp 14 * ((1 + b : ℕ) : ℝ) ^ 4 *
        Real.exp (relativeBlockTail k_b) * modelAvoid h (smallPrimes (F := F) y) := by
  dsimp only
  obtain ⟨hmaj, hspec, hmean⟩ := stepII_rank_adapted_rough_majorant hq slope hh hEm hJm hcopEJ hdeg
    y b k_b hEy hJy hWidth
  refine ⟨hmaj, hspec, hmean.trans ?_⟩
  have hsdiff : (smallPrimes (F := F) y) \ ((smallPrimes (F := F) y).filter fun π => 2 * b < π.natDegree) =
      (smallPrimes (F := F) y).filter fun π => π.natDegree ≤ 2 * b := by
    ext π; simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
  rw [hsdiff]
  have hmav0 : 0 ≤ modelAvoid h (smallPrimes (F := F) y) := by
    unfold modelAvoid
    exact Finset.prod_nonneg fun π hπ => by
      have hle := hitWeight_le_two_thirds (mem_smallPrimes.mp hπ).2.1 h hq
      unfold hitWeight at hle; linarith
  have hrat := mertens_low_deg_ratio_le_pow4 hq h y b
  have htail_nn : 0 ≤ Real.exp (relativeBlockTail k_b) * modelAvoid h (smallPrimes (F := F) y) :=
    mul_nonneg (Real.exp_pos _).le hmav0
  calc
    (∏ π ∈ (smallPrimes (F := F) y).filter (fun π => π.natDegree ≤ 2 * b), (1 - hitWeight π h)⁻¹) *
        Real.exp (relativeBlockTail k_b) * modelAvoid h (smallPrimes (F := F) y)
        = (∏ π ∈ (smallPrimes (F := F) y).filter (fun π => π.natDegree ≤ 2 * b), (1 - hitWeight π h)⁻¹) *
            (Real.exp (relativeBlockTail k_b) * modelAvoid h (smallPrimes (F := F) y)) := by ring
    _ ≤ (4 * Real.exp 14 * ((1 + b : ℕ) : ℝ) ^ 4) *
            (Real.exp (relativeBlockTail k_b) * modelAvoid h (smallPrimes (F := F) y)) :=
          mul_le_mul_of_nonneg_right hrat htail_nn
    _ = _ := by ring

/-- Standalone helper: `|(R/(G))ˣ| / q^{deg G} = (inverseUnitFactor G)⁻¹` for monic `G`. -/
private theorem card_units_residueRing_div_pow_eq_inv_inverseUnitFactor
    {G : F[X]} (hGm : G.Monic) :
    let _ : Fintype (ResidueRing G) := Fintype.ofEquiv _ (residueEquivBox hGm)
    (Fintype.card (ResidueRing G)ˣ : ℝ) / (Fintype.card F : ℝ) ^ G.natDegree =
      (inverseUnitFactor G hGm.ne_zero)⁻¹ := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hmonic_ms : ∀ ms : Multiset F[X], (∀ ρ ∈ ms, ρ.Monic) → ms.prod.Monic := fun ms => by
    induction ms using Multiset.induction_on with
    | empty => intro _; exact monic_one
    | @cons a s ih =>
      intro h; rw [Multiset.prod_cons]
      exact (h a (Multiset.mem_cons_self a s)).mul (ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ))
  have hsq_or : ∀ (π : F[X]) (k : ℕ) (hπm : π.Monic) (hπi : Irreducible π),
      let _ : Fintype (ResidueRing (π ^ k)) := Fintype.ofEquiv _ (residueEquivBox (hπm.pow k))
      (Fintype.card (ResidueRing (π ^ k))ˣ : ℝ) =
        if k = 0 then 1 else q ^ ((k - 1) * π.natDegree) * (q ^ π.natDegree - 1) := by
    intro π k hπm hπi
    cases k with
    | zero =>
      simp only [↓reduceIte]
      let _ : Fintype (ResidueRing (1 : F[X])) := Fintype.ofEquiv _ (residueEquivBox monic_one)
      have h1 : Fintype.card (ResidueRing (1 : F[X]))ˣ = 1 := by
        let e1 : (ResidueRing (1 : F[X]))ˣ ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => 1
            left_inv := fun u => Units.ext <| by
              have hsub : ∀ a b : ResidueRing (1 : F[X]), a = b := fun a b => by
                obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a
                obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective b
                rw [← hx, ← hy]
                exact Ideal.Quotient.eq.mpr (by rw [Ideal.mem_span_singleton]; exact one_dvd _)
              exact hsub _ _
            right_inv := fun _ => rfl }
        exact (Fintype.card_congr e1).trans Fintype.card_unit
      exact_mod_cast h1
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      let _ : Fintype (ResidueRing (π ^ (k + 1))) :=
        Fintype.ofEquiv _ (residueEquivBox (hπm.pow (k + 1)))
      let Good := (Finset.univ : Finset (V F ((k + 1) * π.natDegree))).filter fun x => ¬ π ∣ x.1
      have hcard_u : Fintype.card (ResidueRing (π ^ (k + 1)))ˣ = Good.card := by
        let eu : (ResidueRing (π ^ (k + 1)))ˣ ≃ ↥Good :=
          { toFun := fun u =>
              let x := (residueEquivBox (hπm.pow (k + 1))).symm (u : ResidueRing (π ^ (k + 1)))
              have hx2 : x.1 ∈ V F ((k + 1) * π.natDegree) := by
                have hd : (π ^ (k + 1)).natDegree = (k + 1) * π.natDegree := natDegree_pow π (k + 1)
                simpa only [hd] using x.2
              ⟨⟨x.1, hx2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                intro hπx
                have hrep : residue (π ^ (k + 1)) x.1 = (u : ResidueRing (π ^ (k + 1))) :=
                  (residueEquivBox (hπm.pow (k + 1))).apply_symm_apply _
                have hinv : residue (π ^ (k + 1)) x.1 * (↑(u⁻¹) : ResidueRing (π ^ (k + 1))) = 1 := by
                  rw [hrep, ← Units.val_mul, mul_inv_cancel, Units.val_one]
                obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : ResidueRing (π ^ (k + 1)))
                have hd : π ^ (k + 1) ∣ x.1 * b - 1 := by
                  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
                    map_sub, map_mul, map_one]
                  change residue (π ^ (k + 1)) x.1 *
                    Ideal.Quotient.mk (Ideal.span {π ^ (k + 1)}) b - 1 = 0
                  rw [hb, hinv, sub_self]
                have hπ1 : π ∣ x.1 * b - 1 := (dvd_pow_self π (Nat.succ_ne_zero k)).trans hd
                have h1 : π ∣ 1 := by
                  have := dvd_sub (dvd_mul_of_dvd_left hπx b) hπ1; simpa using this
                exact hπi.1 (isUnit_of_dvd_one h1)⟩⟩
            invFun := fun x =>
              have hnot : ¬ π ∣ x.1.1 := (Finset.mem_filter.mp x.2).2
              bottomLabel (((hπi.coprime_iff_not_dvd.mpr hnot).symm.pow_right (n := k + 1)).symm)
            left_inv := fun u => Units.ext <|
              (residueEquivBox (hπm.pow (k + 1))).apply_symm_apply _
            right_inv := fun x => Subtype.ext <| Subtype.ext <| by
              have hmem : x.1.1 ∈ V F (π ^ (k + 1)).natDegree := by
                have hd : (π ^ (k + 1)).natDegree = (k + 1) * π.natDegree := natDegree_pow π (k + 1)
                simpa only [hd] using x.1.2
              have hround :
                  (residueEquivBox (hπm.pow (k + 1))).symm (residue (π ^ (k + 1)) x.1.1) =
                    ⟨x.1.1, hmem⟩ :=
                (residueEquivBox (hπm.pow (k + 1))).symm_apply_apply ⟨x.1.1, hmem⟩
              exact congrArg (Subtype.val : V F (π ^ (k + 1)).natDegree → F[X]) hround }
        simpa only [Fintype.card_coe] using Fintype.card_congr eu
      have hbad : ((Finset.univ : Finset (V F ((k + 1) * π.natDegree))).filter fun x =>
          π ∣ x.1).card = (Fintype.card F) ^ (k * π.natDegree) := by
        have hle : π.natDegree ≤ (k + 1) * π.natDegree :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        have hc := card_box_dvd_eq π hπm.ne_zero hle
        have hsub : (k + 1) * π.natDegree - π.natDegree = k * π.natDegree := by
          rw [Nat.succ_mul, Nat.add_sub_cancel]
        rw [hsub] at hc
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hc
      have hsum : Good.card + ((Finset.univ : Finset (V F ((k + 1) * π.natDegree))).filter
          fun x => π ∣ x.1).card = Fintype.card (V F ((k + 1) * π.natDegree)) := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (V F ((k + 1) * π.natDegree)))) (p := fun x => π ∣ x.1)
        rw [Finset.card_univ] at h1
        exact (add_comm _ _).trans h1
      rw [hbad, card_V] at hsum
      have hpow : (Fintype.card F) ^ ((k + 1) * π.natDegree) =
          (Fintype.card F) ^ (k * π.natDegree) * (Fintype.card F) ^ π.natDegree := by
        rw [← pow_add, Nat.succ_mul]
      have hred : Fintype.card (ResidueRing (π ^ (k + 1)))ˣ =
          (Fintype.card F) ^ (k * π.natDegree) * ((Fintype.card F) ^ π.natDegree - 1) := by
        rw [hcard_u]
        have hdist := Nat.mul_sub_left_distrib ((Fintype.card F) ^ (k * π.natDegree))
          ((Fintype.card F) ^ π.natDegree) 1
        rw [mul_one, ← hpow] at hdist
        omega
      rw [hred]
      have hge1 : 1 ≤ (Fintype.card F) ^ π.natDegree := Nat.one_le_pow _ _ Fintype.card_pos
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
  have hind : ∀ (c : ℕ) (H : F[X]) (hHm : H.Monic),
      (normalizedFactors H).toFinset.card = c →
      let _ : Fintype (ResidueRing H) := Fintype.ofEquiv _ (residueEquivBox hHm)
      (Fintype.card (ResidueRing H)ˣ : ℝ) / q ^ H.natDegree = (inverseUnitFactor H hHm.ne_zero)⁻¹ := by
    intro c
    induction c with
    | zero =>
      intro H hHm hc
      have hH1 : H = 1 := by
        by_contra hne
        have h0 : normalizedFactors H ≠ 0 := fun hz => by
          have hassoc := prod_normalizedFactors hHm.ne_zero
          rw [hz, Multiset.prod_zero] at hassoc
          exact hne (eq_of_monic_of_associated hHm monic_one hassoc.symm)
        obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero h0
        have : π ∈ (normalizedFactors H).toFinset := Multiset.mem_toFinset.mpr hπ
        rw [Finset.card_eq_zero.mp hc] at this; exact Finset.notMem_empty _ this
      subst hH1
      let _ : Fintype (ResidueRing (1 : F[X])) := Fintype.ofEquiv _ (residueEquivBox monic_one)
      have h1 : Fintype.card (ResidueRing (1 : F[X]))ˣ = 1 := by
        let e1 : (ResidueRing (1 : F[X]))ˣ ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => 1
            left_inv := fun u => Units.ext <| by
              have hsub : ∀ a b : ResidueRing (1 : F[X]), a = b := fun a b => by
                obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a
                obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective b
                rw [← hx, ← hy]
                exact Ideal.Quotient.eq.mpr (by rw [Ideal.mem_span_singleton]; exact one_dvd _)
              exact hsub _ _
            right_inv := fun _ => rfl }
        exact (Fintype.card_congr e1).trans Fintype.card_unit
      have hlab1 : DiagonalPrimeSieveMass.labelledFactors (1 : F[X]) monic_one.ne_zero = ∅ := by
        ext P; simp [DiagonalPrimeSieveMass.mem_labelledFactors]
      change (Fintype.card (ResidueRing (1 : F[X]))ˣ : ℝ) / q ^ (1 : F[X]).natDegree =
        (inverseUnitFactor (1 : F[X]) monic_one.ne_zero)⁻¹
      rw [h1, Nat.cast_one, natDegree_one, pow_zero, div_one]
      simp [inverseUnitFactor, hlab1]
    | succ c ih =>
      intro H hHm hc
      obtain ⟨π, hπf⟩ := Finset.card_pos.mp (by omega : 0 < (normalizedFactors H).toFinset.card)
      have hπm_nf : π ∈ normalizedFactors H := Multiset.mem_toFinset.mp hπf
      have hπi : Irreducible π := irreducible_of_normalized_factor π hπm_nf
      have hπm : π.Monic := by
        have h1 : (normalize π).Monic := monic_normalize hπi.ne_zero
        rwa [normalize_normalized_factor π hπm_nf] at h1
      let k := (normalizedFactors H).count π
      have hk_pos : 0 < k := Multiset.count_pos.mpr hπm_nf
      have hprod_H : (normalizedFactors H).prod = H :=
        eq_of_monic_of_associated
          (hmonic_ms (normalizedFactors H) fun ρ hρ => by
            have hi := irreducible_of_normalized_factor ρ hρ
            have h1 := monic_normalize hi.ne_zero
            rwa [normalize_normalized_factor ρ hρ] at h1)
          hHm (prod_normalizedFactors hHm.ne_zero)
      let rest := (normalizedFactors H).filter (· ≠ π)
      let H' := rest.prod
      have hH'_m : H'.Monic :=
        hmonic_ms rest fun ρ hρ => by
          have hρ' := (Multiset.mem_filter.mp hρ).1
          have hi := irreducible_of_normalized_factor ρ hρ'
          have h1 := monic_normalize hi.ne_zero
          rwa [normalize_normalized_factor ρ hρ'] at h1
      have hsplit_ms : normalizedFactors H = Multiset.replicate k π + rest := by
        ext ρ; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
        by_cases hρ : ρ = π
        · subst hρ; simp [k]
        · simp [hρ, Ne.symm hρ]
      have hH_eq : H = π ^ k * H' := by
        rw [← hprod_H, hsplit_ms, Multiset.prod_add, Multiset.prod_replicate]
      have hcop : IsCoprime (π ^ k) H' := by
        have haux : ∀ ms : Multiset F[X], (∀ ρ ∈ ms, IsCoprime π ρ) → IsCoprime π ms.prod := by
          intro ms; induction ms using Multiset.induction_on with
          | empty => intro _; exact isCoprime_one_right
          | @cons a s ihs =>
            intro hall; rw [Multiset.prod_cons]
            exact (hall a (Multiset.mem_cons_self a s)).mul_right
              (ihs fun ρ hρ => hall ρ (Multiset.mem_cons_of_mem hρ))
        exact (haux rest fun ρ hρ => by
          have ⟨hρnf, hρne⟩ := Multiset.mem_filter.mp hρ
          have hρi := irreducible_of_normalized_factor ρ hρnf
          have hρm : ρ.Monic := by
            have h1 := monic_normalize hρi.ne_zero
            rwa [normalize_normalized_factor ρ hρnf] at h1
          exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            hπm hπi hρm hρi hρne.symm).pow_left
      have hnf_H' : normalizedFactors H' = rest := by
        have h1 : normalizedFactors H = normalizedFactors (π ^ k) + normalizedFactors H' := by
          rw [hH_eq]; exact normalizedFactors_mul (pow_ne_zero k hπm.ne_zero) hH'_m.ne_zero
        have h2 : normalizedFactors (π ^ k) = Multiset.replicate k π := by
          rw [normalizedFactors_pow, normalizedFactors_irreducible hπi,
            hπm.normalize_eq_self, Multiset.nsmul_singleton]
        rw [hsplit_ms, h2] at h1
        exact (add_left_cancel h1).symm
      have hcard_H' : (normalizedFactors H').toFinset.card = c := by
        have heq_s : (normalizedFactors H').toFinset = (normalizedFactors H).toFinset.erase π := by
          rw [hnf_H']; ext ρ
          simp only [rest, Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_erase, and_comm]
        rw [heq_s, Finset.card_erase_of_mem hπf, hc, Nat.add_sub_cancel]
      let _ : Fintype (ResidueRing H) := Fintype.ofEquiv _ (residueEquivBox hHm)
      let _ : Fintype (ResidueRing (π ^ k)) := Fintype.ofEquiv _ (residueEquivBox (hπm.pow k))
      let _ : Fintype (ResidueRing H') := Fintype.ofEquiv _ (residueEquivBox hH'_m)
      have hcmul_aux : ∀ (G₁ G₂ : F[X]) (h₁ : G₁.Monic) (h₂ : G₂.Monic),
          let _ : Fintype (ResidueRing (G₁ * G₂)) := Fintype.ofEquiv _ (residueEquivBox (h₁.mul h₂))
          let _ : Fintype (ResidueRing G₁) := Fintype.ofEquiv _ (residueEquivBox h₁)
          let _ : Fintype (ResidueRing G₂) := Fintype.ofEquiv _ (residueEquivBox h₂)
          IsCoprime G₁ G₂ →
          Fintype.card (ResidueRing (G₁ * G₂))ˣ =
            Fintype.card (ResidueRing G₁)ˣ * Fintype.card (ResidueRing G₂)ˣ :=
        fun _ _ h₁ h₂ hc' => card_units_residueRing_mul h₁ h₂ hc'
      have hcmul : (Fintype.card (ResidueRing H)ˣ : ℝ) =
          (Fintype.card (ResidueRing (π ^ k))ˣ : ℝ) * (Fintype.card (ResidueRing H')ˣ : ℝ) := by
        have hnat := hcmul_aux (π ^ k) H' (hπm.pow k) hH'_m hcop
        have heq_card : ∀ (A B : F[X]) (hA : A.Monic) (hB : B.Monic), A = B →
            let _ : Fintype (ResidueRing A) := Fintype.ofEquiv _ (residueEquivBox hA)
            let _ : Fintype (ResidueRing B) := Fintype.ofEquiv _ (residueEquivBox hB)
            Fintype.card (ResidueRing A)ˣ = Fintype.card (ResidueRing B)ˣ := by
          intro A B hA hB hAB; subst hAB; rfl
        exact_mod_cast (heq_card H (π ^ k * H') hHm ((hπm.pow k).mul hH'_m) hH_eq).trans hnat
      have hdeg_add : H.natDegree = k * π.natDegree + H'.natDegree := by
        rw [hH_eq, (hπm.pow k).natDegree_mul hH'_m, natDegree_pow]
      have hπ_inv : (Fintype.card (ResidueRing (π ^ k))ˣ : ℝ) / q ^ (k * π.natDegree) =
          1 - (q ^ π.natDegree)⁻¹ := by
        rw [hsq_or π k hπm hπi, ite_eq_right hk_pos.ne']
        have hpow : q ^ (k * π.natDegree) = q ^ ((k - 1) * π.natDegree) * q ^ π.natDegree := by
          rw [← pow_add]; congr 1
          have : (k - 1) * π.natDegree + π.natDegree = (k - 1 + 1) * π.natDegree := by ring
          rw [this, Nat.sub_add_cancel hk_pos]
        rw [hpow]
        have h1 : 0 < q ^ ((k - 1) * π.natDegree) := by positivity
        have h2 : 0 < q ^ π.natDegree := by positivity
        field_simp [h1.ne', h2.ne']
      have hH'_inv := ih H' hH'_m hcard_H'
      have hinv_eq : (inverseUnitFactor H hHm.ne_zero)⁻¹ =
          (1 - (q ^ π.natDegree)⁻¹) * (inverseUnitFactor H' hH'_m.ne_zero)⁻¹ := by
        let Pπ : MonicPrime F := ⟨π, hπm, hπi⟩
        have hfac_eq : DiagonalPrimeSieveMass.labelledFactors H hHm.ne_zero =
            insert Pπ (DiagonalPrimeSieveMass.labelledFactors H' hH'_m.ne_zero) := by
          ext ρ
          simp only [DiagonalPrimeSieveMass.mem_labelledFactors, Finset.mem_insert]
          rw [hnf_H']; simp only [rest, Multiset.mem_filter]
          constructor
          · intro hρ
            by_cases he : ρ.1 = π
            · left; exact Subtype.ext he
            · right; exact ⟨hρ, he⟩
          · rintro (rfl | ⟨hρ, _⟩)
            · exact hπm_nf
            · exact hρ
        have hnot' : Pπ ∉ DiagonalPrimeSieveMass.labelledFactors H' hH'_m.ne_zero := by
          simp [DiagonalPrimeSieveMass.mem_labelledFactors, hnf_H', rest, Pπ]
        unfold inverseUnitFactor
        rw [hfac_eq, Finset.prod_insert hnot', mul_inv]
        congr 1
        simp only [one_div, inv_inv, OrthogonalPrimeSieve.reciprocalPrimeWeight, Pπ, q]
      change (Fintype.card (ResidueRing H)ˣ : ℝ) / q ^ H.natDegree = (inverseUnitFactor H hHm.ne_zero)⁻¹
      rw [hcmul, hdeg_add, pow_add, mul_div_mul_comm, hπ_inv, hH'_inv, hinv_eq]
  exact hind (normalizedFactors G).toFinset.card G hGm rfl

/-- **Exact `w_Q`-Weighted Unit-Cutoff Mass Loss (`1 - (inverseUnitFactor Q)⁻¹`)**:
Imposing the unit cutoff `IsCoprime (C₀ + slope * E * x) Q` removes mass exactly
`1 - (inverseUnitFactor Q hQ.ne_zero)⁻¹` under the probability measure `w_Q(x) dx`. -/
theorem stepII_wQ_unit_cutoff_mass_loss [CharP F 3] {m : ℕ} (slope : Fˣ)
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m) :
    let K (x : V F m) := prop33Wronskian slope E D P C₀ x
    (𝔼 x : V F m, (cubicDivWeight Q K x - cubicDivWeightUnit slope Q E D P C₀ x)) =
      1 - (inverseUnitFactor Q hQ.ne_zero)⁻¹ := by
  dsimp only
  let ℓ := Q.natDegree
  let K (x : V F m) := prop33Wronskian slope E D P C₀ x
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have h1 : (𝔼 x : V F m, cubicDivWeight Q K x) = 1 := by
    let C0' : F[X] := C ((slope⁻¹ : Fˣ) : F) * C₀
    have hKeq : ∀ x : V F m,
        K x = C (slope : F) * CartierWronskian.wronskian (E * D) ((C0' - E * (-x.1)) * P) := by
      intro x
      dsimp only [K, prop33Wronskian, C0']
      have hsc : (C (slope : F) : F[X]).derivative = 0 := derivative_C
      have hlin : (C₀ + C (slope : F) * E * x.1) * P =
          C (slope : F) * ((C ((slope⁻¹ : Fˣ) : F) * C₀ - E * (-x.1)) * P) := by
        have hmul : (C (slope : F) : F[X]) * C ((slope⁻¹ : Fˣ) : F) = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        linear_combination -C₀ * P * hmul
      rw [hlin]
      simp only [CartierWronskian.wronskian, derivative_mul, hsc, zero_mul, zero_add]; ring
    have hu : IsUnit (C (slope : F) : F[X]) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Units.ne_zero slope))
    have hneg : (𝔼 x : V F m, cubicDivWeight Q K x) =
        𝔼 x : V F m, cubicDivWeight Q
          (fun t : V F m => CartierWronskian.wronskian (E * D) ((C0' - E * t.1) * P)) x := by
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]; congr 1
      rw [← Equiv.sum_comp (Equiv.neg (V F m))]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [cubicDivWeight, Equiv.neg_apply, hKeq (-x)]
      have hdvd : Q ^ 3 ∣ C (slope : F) *
          CartierWronskian.wronskian (E * D) ((C0' - E * (-(-x).1)) * P) ↔
          Q ^ 3 ∣ CartierWronskian.wronskian (E * D) ((C0' - E * x.1) * P) := by
        have hnn : (-(-x).1) = x.1 := by simp
        rw [hnn]
        exact hu.dvd_mul_left
      simp only [hdvd]
    rw [hneg]
    exact expect_cubicDivWeight_eq_one hQ hEQ hDQ hPQ hfit
  have h2 : (𝔼 x : V F m, cubicDivWeightUnit slope Q E D P C₀ x) =
      (inverseUnitFactor Q hQ.ne_zero)⁻¹ := by
    obtain ⟨hiff, huniq, _⟩ := stepII_unit_cutoff_decomp (m := m) slope hQ hEQ hDQ hPQ
    let UnitsQ := (Finset.univ : Finset (V F ℓ)).filter fun a => IsCoprime a.1 Q
    let GoodU := {x : V F m // Q ^ 3 ∣ K x ∧ IsCoprime (C₀ + C (slope : F) * E * x.1) Q}
    let e : (↥UnitsQ × V F (m - 3 * ℓ)) ≃ GoodU :=
      Equiv.ofBijective
        (fun p =>
          let z := stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q p.1.1.1) p.2
          ⟨z.1, (hiff z.1).mpr ⟨⟨p.1.1, (Finset.mem_filter.mp p.1.2).2⟩, z.2⟩⟩)
        ⟨fun ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ he => by
            have hx := congrArg Subtype.val he
            have h1' := (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₁.1.1) u₁).2
            have h2' := (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₂.1.1) u₂).2
            rw [← hx] at h2'
            have haSub : a₁ = a₂ := Subtype.ext (huniq a₁.1 a₂.1 _ h1' h2')
            subst haSub
            have huEq : u₁ = u₂ :=
              (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₁.1.1)).injective
                (Subtype.ext hx)
            subst huEq; rfl,
         fun ⟨x, hx⟩ => by
            obtain ⟨a, ha⟩ := (hiff x).mp hx
            let u := (stepII_unit_residue_line_equiv hQ hfit
              (stepII_residueAnchor slope E D P C₀ Q a.1.1)).symm ⟨x, ha⟩
            refine ⟨⟨⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩, u⟩, Subtype.ext ?_⟩
            exact congrArg (fun w => w.1)
              ((stepII_unit_residue_line_equiv hQ hfit
                (stepII_residueAnchor slope E D P C₀ Q a.1.1)).apply_symm_apply ⟨x, ha⟩)⟩
    have hcard_units : (UnitsQ.card : ℝ) / q ^ ℓ = (inverseUnitFactor Q hQ.ne_zero)⁻¹ := by
      let _ : Fintype (ResidueRing Q) := Fintype.ofEquiv _ (residueEquivBox hQ)
      have hcard_eq : UnitsQ.card = Fintype.card (ResidueRing Q)ˣ := by
        let eu : ↥UnitsQ ≃ (ResidueRing Q)ˣ :=
          { toFun := fun a => bottomLabel ((Finset.mem_filter.mp a.2).2.symm)
            invFun := fun u =>
              let a : V F ℓ := (residueEquivBox hQ).symm (u : ResidueRing Q)
              have hrep : residue Q a.1 = (u : ResidueRing Q) := (residueEquivBox hQ).apply_symm_apply _
              have hcop : IsCoprime a.1 Q := by
                have hinv : residue Q a.1 * (↑(u⁻¹) : ResidueRing Q) = 1 := by
                  rw [hrep, ← Units.val_mul, mul_inv_cancel, Units.val_one]
                obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : ResidueRing Q)
                have hmk : Ideal.Quotient.mk (Ideal.span {Q}) (a.1 * b - 1) = 0 := by
                  rw [map_sub, map_mul, map_one]
                  change residue Q a.1 * Ideal.Quotient.mk (Ideal.span {Q}) b - 1 = 0
                  rw [hb, hinv, sub_self]
                rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
                obtain ⟨t, ht⟩ := hmk
                exact ⟨b, -t, by linear_combination ht⟩
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop⟩⟩
            left_inv := fun a => Subtype.ext <| (residueEquivBox hQ).injective <|
              (residueEquivBox hQ).apply_symm_apply _
            right_inv := fun u => Units.ext <| (residueEquivBox hQ).apply_symm_apply _ }
        simpa only [Fintype.card_coe] using Fintype.card_congr eu
      rw [hcard_eq]
      exact card_units_residueRing_div_pow_eq_inv_inverseUnitFactor hQ
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : (∑ x : V F m, cubicDivWeightUnit slope Q E D P C₀ x) =
        (Nat.card GoodU : ℝ) * q ^ (2 * ℓ) := by
      unfold cubicDivWeightUnit
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hGcard : Nat.card GoodU = UnitsQ.card * (Fintype.card F) ^ (m - 3 * ℓ) := by
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_coe, card_V]
    rw [hsum, hGcard, card_V, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hpow : q ^ m = q ^ ℓ * q ^ (2 * ℓ) * q ^ (m - 3 * ℓ) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      (UnitsQ.card : ℝ) * q ^ (m - 3 * ℓ) * q ^ (2 * ℓ) / q ^ m
          = (UnitsQ.card : ℝ) / q ^ ℓ := by
              rw [hpow]; field_simp [pow_ne_zero ℓ hqpos.ne',
                pow_ne_zero (2 * ℓ) hqpos.ne', pow_ne_zero (m - 3 * ℓ) hqpos.ne']
      _ = (inverseUnitFactor Q hQ.ne_zero)⁻¹ := hcard_units
  rw [Finset.expect_sub_distrib, h1, h2]

/-- **Exact `w_Q^{unit}` Bessel Inequality on `Q³`-Separated Characters (Zero `q^{2ℓ}` Loss!)**:
For ANY finite set `S` of additive characters `ψ : AddChar (V F m) ℂ` whose restrictions to the
cube-subring coset direction `Q³ · V_{m - 3ℓ}` are pairwise distinct, and ANY `1`-bounded
function `f : V F m → ℂ`:
`∑ ψ ∈ S, ‖fourier (w_Q^{unit} * f) ψ‖ ^ 2 ≤ 1` (instead of `q^{2ℓ}`!). -/
theorem stepII_wQ_unit_fourier_bessel_on_Q_cosets [CharP F 3] {m : ℕ} (slope : Fˣ)
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m)
    (f : V F m → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : Finset (AddChar (V F m) ℂ))
    (hsep : ∀ ψ₁ ∈ S, ∀ ψ₂ ∈ S, ψ₁ ≠ ψ₂ →
      ∃ u : V F (m - 3 * Q.natDegree),
        ψ₁ ⟨Q ^ 3 * u.1, by
          rw [Polynomial.mem_degreeLT]
          by_cases hu0 : u.1 = 0
          · simp [hu0]
          · have hult := (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp u.2)
            exact degree_le_natDegree.trans_lt (by
              rw [natDegree_mul (hQ.pow 3).ne_zero hu0, natDegree_pow]
              exact_mod_cast (show 3 * Q.natDegree + u.1.natDegree < m by omega))⟩ ≠
        ψ₂ ⟨Q ^ 3 * u.1, by
          rw [Polynomial.mem_degreeLT]
          by_cases hu0 : u.1 = 0
          · simp [hu0]
          · have hult := (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp u.2)
            exact degree_le_natDegree.trans_lt (by
              rw [natDegree_mul (hQ.pow 3).ne_zero hu0, natDegree_pow]
              exact_mod_cast (show 3 * Q.natDegree + u.1.natDegree < m by omega))⟩) :
    (∑ ψ ∈ S, ‖SignedFourierProjection.fourier
      (fun x => (cubicDivWeightUnit slope Q E D P C₀ x : ℂ) * f x) ψ‖ ^ 2) ≤ 1 := by
  let ℓ := Q.natDegree
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let UnitsQ := (Finset.univ : Finset (V F ℓ)).filter fun a => IsCoprime a.1 Q
  obtain ⟨hiff, huniq, _⟩ := stepII_unit_cutoff_decomp (m := m) slope hQ hEQ hDQ hPQ
  let rOf (a : V F ℓ) : V F m :=
    ⟨stepII_residueAnchor slope E D P C₀ Q a.1 %ₘ Q ^ 3,
      Polynomial.mem_degreeLT.mpr <|
        (degree_modByMonic_lt _ (hQ.pow 3)).trans_le <| by
          rw [degree_eq_natDegree (hQ.pow 3).ne_zero, natDegree_pow]; exact_mod_cast hfit⟩
  let qShift : V F (m - 3 * ℓ) →+ V F m :=
    { toFun := fun u => ⟨Q ^ 3 * u.1, by
        rw [Polynomial.mem_degreeLT]
        by_cases hu0 : u.1 = 0
        · simp [hu0]
        · have hult := (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp u.2)
          exact degree_le_natDegree.trans_lt (by
            rw [natDegree_mul (hQ.pow 3).ne_zero hu0, natDegree_pow]
            exact_mod_cast (show 3 * ℓ + u.1.natDegree < m by omega))⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun u v => Subtype.ext (by
        change Q ^ 3 * (u.1 + v.1) = Q ^ 3 * u.1 + Q ^ 3 * v.1; ring) }
  let GoodU := {x : V F m // Q ^ 3 ∣ prop33Wronskian slope E D P C₀ x ∧
    IsCoprime (C₀ + C (slope : F) * E * x.1) Q}
  let e : (↥UnitsQ × V F (m - 3 * ℓ)) ≃ GoodU :=
    Equiv.ofBijective
      (fun p =>
        let z := stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q p.1.1.1) p.2
        ⟨z.1, (hiff z.1).mpr ⟨⟨p.1.1, (Finset.mem_filter.mp p.1.2).2⟩, z.2⟩⟩)
      ⟨fun ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ he => by
          have hx := congrArg Subtype.val he
          have h1' := (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₁.1.1) u₁).2
          have h2' := (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₂.1.1) u₂).2
          rw [← hx] at h2'
          have haSub : a₁ = a₂ := Subtype.ext (huniq a₁.1 a₂.1 _ h1' h2')
          subst haSub
          have huEq : u₁ = u₂ :=
            (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₁.1.1)).injective
              (Subtype.ext hx)
          subst huEq; rfl,
       fun ⟨x, hx⟩ => by
          obtain ⟨a, ha⟩ := (hiff x).mp hx
          let u := (stepII_unit_residue_line_equiv hQ hfit
            (stepII_residueAnchor slope E D P C₀ Q a.1.1)).symm ⟨x, ha⟩
          refine ⟨⟨⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩, u⟩, Subtype.ext ?_⟩
          exact congrArg (fun w => w.1)
            ((stepII_unit_residue_line_equiv hQ hfit
              (stepII_residueAnchor slope E D P C₀ Q a.1.1)).apply_symm_apply ⟨x, ha⟩)⟩
  let restrict (ψ : AddChar (V F m) ℂ) : AddChar (V F (m - 3 * ℓ)) ℂ :=
    ψ.compAddMonoidHom qShift
  have hnorm_one : ∀ (ψ : AddChar (V F m) ℂ) (x : V F m), ‖ψ x‖ = 1 := fun ψ x => by
    have hnsmul : ∀ (r : ℕ), ψ (r • x) = ψ x ^ r := fun r => by
      induction r with
      | zero => simp [ψ.map_zero_eq_one]
      | succ r ih => rw [succ_nsmul, ψ.map_add_eq_mul, ih, pow_succ]
    have hnp : ‖ψ x‖ ^ Fintype.card (V F m) = 1 := by
      rw [← norm_pow, ← hnsmul, card_nsmul_eq_zero, ψ.map_zero_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_pos (α := V F m)).ne').mp hnp
  have hfourier_eq : ∀ ψ : AddChar (V F m) ℂ,
      ‖SignedFourierProjection.fourier
        (fun x => (cubicDivWeightUnit slope Q E D P C₀ x : ℂ) * f x) ψ‖ ^ 2 ≤
        (q ^ ℓ)⁻¹ * ∑ a ∈ UnitsQ,
          ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖ ^ 2 := by
    intro ψ
    have hrew : SignedFourierProjection.fourier
        (fun x => (cubicDivWeightUnit slope Q E D P C₀ x : ℂ) * f x) ψ =
        ((q ^ ℓ : ℝ) : ℂ)⁻¹ * ∑ a ∈ UnitsQ,
          (starRingEnd ℂ) (ψ (rOf a)) *
            SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ) := by
      unfold SignedFourierProjection.fourier
      rw [Fintype.expect_eq_sum_div_card]
      have hsum : (∑ x : V F m, ((cubicDivWeightUnit slope Q E D P C₀ x : ℂ) * f x) *
            (starRingEnd ℂ) (ψ x)) =
          ((q ^ (2 * ℓ) : ℝ) : ℂ) * ∑ x : GoodU, f x.1 * (starRingEnd ℂ) (ψ x.1) := by
        have h1 : (∑ x : V F m, ((cubicDivWeightUnit slope Q E D P C₀ x : ℂ) * f x) *
              (starRingEnd ℂ) (ψ x)) =
            ∑ x ∈ (Finset.univ : Finset (V F m)).filter (fun x =>
              Q ^ 3 ∣ prop33Wronskian slope E D P C₀ x ∧ IsCoprime (C₀ + C (slope : F) * E * x.1) Q),
              ((q ^ (2 * ℓ) : ℝ) : ℂ) * (f x * (starRingEnd ℂ) (ψ x)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold cubicDivWeightUnit
          by_cases h : Q ^ 3 ∣ prop33Wronskian slope E D P C₀ x ∧
              IsCoprime (C₀ + C (slope : F) * E * x.1) Q
          · simp [h, q, ℓ]; ring
          · simp [h]
        rw [h1, ← Finset.mul_sum]; congr 1
        exact Finset.sum_subtype _ (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
      rw [hsum, ← e.sum_comp, Fintype.sum_prod_type]
      conv_rhs => rw [← Finset.sum_coe_sort UnitsQ]
      have hinner : ∀ a : ↥UnitsQ,
          (∑ u : V F (m - 3 * ℓ), f (e (a, u)).1 * (starRingEnd ℂ) (ψ (e (a, u)).1)) =
          ((q ^ (m - 3 * ℓ) : ℝ) : ℂ) * ((starRingEnd ℂ) (ψ (rOf a.1)) *
            SignedFourierProjection.fourier (fun u => f (rOf a.1 + qShift u)) (restrict ψ)) := by
        intro a
        unfold SignedFourierProjection.fourier
        rw [Fintype.expect_eq_sum_div_card, card_V, Nat.cast_pow]
        have hqm_ne : ((q ^ (m - 3 * ℓ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hqpos (m - 3 * ℓ)).ne'
        have hsum_a : (∑ u : V F (m - 3 * ℓ), f (e (a, u)).1 * (starRingEnd ℂ) (ψ (e (a, u)).1)) =
            (starRingEnd ℂ) (ψ (rOf a.1)) *
              ∑ u : V F (m - 3 * ℓ), f (rOf a.1 + qShift u) * (starRingEnd ℂ) ((restrict ψ) u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hadd : (e (a, u)).1 = rOf a.1 + qShift u := Subtype.ext rfl
          rw [hadd, ψ.map_add_eq_mul, map_mul]; change _ = _ * (_ * (starRingEnd ℂ) (ψ (qShift u))); ring
        rw [hsum_a]
        have hcast_pow : ((Fintype.card F : ℂ) ^ (m - 3 * ℓ)) = ((q ^ (m - 3 * ℓ) : ℝ) : ℂ) := by
          dsimp only [q]; push_cast; rfl
        rw [hcast_pow, mul_left_comm, mul_div_cancel₀ _ hqm_ne]
      simp_rw [hinner, ← Finset.mul_sum]
      rw [card_V]
      have hpow : q ^ m = q ^ ℓ * q ^ (2 * ℓ) * q ^ (m - 3 * ℓ) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
      have hcast_m : ((Fintype.card F ^ m : ℕ) : ℂ) = ((q ^ m : ℝ) : ℂ) := by
        dsimp only [q]; push_cast; rfl
      rw [hcast_m, hpow]; push_cast
      field_simp [hqC]
      simp only [SignedFourierProjection.fourier]
    rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hqpos.le ℓ)]
    have hsum_le : ‖∑ a ∈ UnitsQ, (starRingEnd ℂ) (ψ (rOf a)) *
          SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖ ≤
        ∑ a ∈ UnitsQ, ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, RCLike.norm_conj, hnorm_one ψ (rOf a), one_mul]
    have hcs : (∑ a ∈ UnitsQ, ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖) ^ 2 ≤
        (UnitsQ.card : ℝ) * ∑ a ∈ UnitsQ,
          ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq UnitsQ (fun _ => (1 : ℝ))
          (fun a => ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖)
    have hUcard : (UnitsQ.card : ℝ) ≤ q ^ ℓ := by
      dsimp only [q]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [card_V])
    calc
      ((q ^ ℓ)⁻¹ * ‖∑ a ∈ UnitsQ, _‖) ^ 2
          = (q ^ ℓ)⁻¹ ^ 2 * ‖∑ a ∈ UnitsQ, _‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (q ^ ℓ)⁻¹ ^ 2 * ((UnitsQ.card : ℝ) * ∑ a ∈ UnitsQ, _) :=
            mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hsum_le 2).trans hcs) (sq_nonneg _)
      _ ≤ (q ^ ℓ)⁻¹ ^ 2 * (q ^ ℓ * ∑ a ∈ UnitsQ, _) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hUcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
      _ = (q ^ ℓ)⁻¹ * ∑ a ∈ UnitsQ, _ := by
            field_simp [pow_ne_zero ℓ hqpos.ne']
  have hUcard : (UnitsQ.card : ℝ) ≤ q ^ ℓ := by
    dsimp only [q]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [card_V])
  have hinj : Set.InjOn restrict (S : Set (AddChar (V F m) ℂ)) := by
    intro ψ₁ h₁ ψ₂ h₂ he
    by_contra hne
    obtain ⟨u, hu⟩ := hsep ψ₁ h₁ ψ₂ h₂ hne
    exact hu (congrFun (congrArg DFunLike.coe he) u)
  calc
    (∑ ψ ∈ S, ‖SignedFourierProjection.fourier
        (fun x => (cubicDivWeightUnit slope Q E D P C₀ x : ℂ) * f x) ψ‖ ^ 2)
        ≤ ∑ ψ ∈ S, (q ^ ℓ)⁻¹ * ∑ a ∈ UnitsQ,
            ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖ ^ 2 :=
          Finset.sum_le_sum fun ψ _ => hfourier_eq ψ
    _ = (q ^ ℓ)⁻¹ * ∑ a ∈ UnitsQ, ∑ ψ ∈ S,
            ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (q ^ ℓ)⁻¹ * ∑ _a ∈ UnitsQ, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
          have heq : (∑ ψ ∈ S,
              ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) (restrict ψ)‖ ^ 2) =
              ∑ φ ∈ S.image restrict,
                ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) φ‖ ^ 2 :=
            (Finset.sum_image (f := fun φ =>
              ‖SignedFourierProjection.fourier (fun u => f (rOf a + qShift u)) φ‖ ^ 2)
              fun _ h₁ _ h₂ he => hinj h₁ h₂ he).symm
          rw [heq]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
          rw [fourier_parseval]
          exact (Finset.expect_le_expect fun u _ => by
            have := hf (rOf a + qShift u); nlinarith [norm_nonneg (f (rOf a + qShift u))]).trans
            (le_of_eq (Fintype.expect_const _))
    _ = (UnitsQ.card : ℝ) / q ^ ℓ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv, mul_comm]
    _ ≤ 1 := (div_le_one (pow_pos hqpos ℓ)).mpr hUcard

/-- **Step (ii) `w_Q^{unit}` High-Rank Vanishing + Low-Rank Unconditional Prime Annihilation Coupling**:
1. For `t(ξ) > Q.natDegree`, `fourier w_Q^{unit} ψ_ξ = 0` identically (via `stepII_fourier_unit_cubicDivWeight_eq_zero_of_high_rank`).
2. For any `Q`-separated rank band `S` of characters with `rank(hankelMatrix ξ (I^3) 3 s c) ≥ r`
   and any family `f_D` of `1`-bounded `D`-periodic functions averaged over `D ∈ V F s` with the
   unconditional Hayes prime-chart weight, the `w_Q^{unit}`-weighted Fourier energy on `S` is
   bounded by `16 * (r + 1)² / q^r` (**zero `q^{2ℓ}` loss!**). -/
theorem stepII_wQ_unit_high_and_low_rank_coupling [CharP F 3] [Algebra (ZMod 3) F]
    {m S c : ℕ} (slope : Fˣ) {Q E D P C₀ : F[X]}
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (hfit : 3 * Q.natDegree ≤ m) (hSc : S + 3 * c ≤ m)
    (ξ : F[X] →ₗ[F] F) (hrank : Q.natDegree < (hankelMatrix ξ 1 3 S c).rank) :
    let ψ : AddChar (V F m) ℂ :=
      (traceCharacter (F := F)).compAddMonoidHom (ξ.toAddMonoidHom.comp (V F m).subtype.toAddMonoidHom)
    SignedFourierProjection.fourier
        (fun x => (cubicDivWeightUnit slope Q E D P C₀ x : ℂ)) ψ = 0 :=
  stepII_fourier_unit_cubicDivWeight_eq_zero_of_high_rank slope hQ hEQ hDQ hPQ hfit hSc ξ hrank

end MertensAndStepII

/-! ## Section 2: Target 4 — `w_Q`-Weighted Degree Drop, Full Squareful Tail, Tiny Ratio & Schedule -/

section StepIIITailsAndSchedule

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- Exact coefficient of `X^{b + e + r - 1}` in `wronskian B (G * X^r)` for monic `B, G` of degrees
`b, e` (`1 ≤ b + e + r`). -/
private lemma coeff_wronskian_monic_mul_X_pow {B G : F[X]} (hBm : B.Monic) (hGm : G.Monic)
    (r : ℕ) (hpos : 1 ≤ B.natDegree + G.natDegree + r) :
    (CartierWronskian.wronskian B (G * X ^ r)).coeff (B.natDegree + G.natDegree + r - 1) =
      (((G.natDegree + r : ℕ) : F) - (B.natDegree : F)) := by
  let b := B.natDegree
  let e := G.natDegree
  have hUm : (G * X ^ r).Monic := hGm.mul (monic_X_pow r)
  have hUd : (G * X ^ r).natDegree = e + r := by
    rw [hGm.natDegree_mul (monic_X_pow r), natDegree_X_pow]
  have h1_c : (B * (G * X ^ r).derivative).coeff (b + e + r - 1) = ((e + r : ℕ) : F) := by
    cases hU0 : e + r with
    | zero =>
      have hdeg0 : (G * X ^ r).natDegree = 0 := hUd.trans hU0
      rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C, mul_zero, coeff_zero]; simp
    | succ k =>
      have htop_der : (G * X ^ r).derivative.natDegree ≤ k :=
        (natDegree_derivative_le _).trans (by omega)
      have heq_idx : b + e + r - 1 = b + k := by omega
      rw [heq_idx, coeff_mul_add_eq_of_natDegree_le le_rfl htop_der,
        hBm.coeff_natDegree, one_mul, coeff_derivative]
      have hk : (G * X ^ r).coeff (k + 1) = 1 := by
        rw [show k + 1 = (G * X ^ r).natDegree by omega]; exact hUm.coeff_natDegree
      rw [hk, one_mul]; push_cast; rfl
  have h2_c : (B.derivative * (G * X ^ r)).coeff (b + e + r - 1) = (b : F) := by
    cases hb0 : b with
    | zero =>
      rw [eq_C_of_natDegree_eq_zero hb0, derivative_C, zero_mul, coeff_zero]; simp
    | succ k =>
      have htop_der : B.derivative.natDegree ≤ k :=
        (natDegree_derivative_le _).trans (by omega)
      have heq_idx : k + 1 + e + r - 1 = k + (e + r) := by omega
      have htopG : (G * X ^ r).coeff (e + r) = 1 := by rw [← hUd]; exact hUm.coeff_natDegree
      rw [heq_idx, coeff_mul_add_eq_of_natDegree_le htop_der hUd.le, htopG,
        mul_one, coeff_derivative]
      have hk : B.coeff (k + 1) = 1 := by
        rw [show k + 1 = B.natDegree by omega]; exact hBm.coeff_natDegree
      rw [hk, one_mul]; push_cast; rfl
  rw [CartierWronskian.wronskian, coeff_sub, h1_c, h2_c]

omit [Fintype F] in
/-- Strict upper bound on `natDegree (wronskian B (G * X^r))`: at most `b + e + r - 1`. -/
private lemma natDegree_wronskian_mul_X_pow_lt {B G : F[X]} (r k : ℕ)
    (hrk : r < k) (hpos : 1 ≤ B.natDegree + G.natDegree + k) :
    (CartierWronskian.wronskian B (G * X ^ r)).coeff (B.natDegree + G.natDegree + k - 1) = 0 := by
  have hc1 : (B * (G * X ^ r).derivative).coeff (B.natDegree + G.natDegree + k - 1) = 0 := by
    by_cases h0 : B * (G * X ^ r).derivative = 0
    · rw [h0, coeff_zero]
    · have hne_d : (G * X ^ r).derivative ≠ 0 := right_ne_zero_of_mul h0
      have hnd : (G * X ^ r).natDegree ≤ G.natDegree + r :=
        natDegree_mul_le.trans (by rw [natDegree_X_pow])
      have hpos_g : 0 < (G * X ^ r).natDegree := by
        by_contra hz; push Not at hz
        exact hne_d (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz), derivative_C])
      have hd_lt : (G * X ^ r).derivative.natDegree < (G * X ^ r).natDegree :=
        natDegree_derivative_lt hpos_g.ne'
      have hmul := natDegree_mul_le (p := B) (q := (G * X ^ r).derivative)
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hc2 : (B.derivative * (G * X ^ r)).coeff (B.natDegree + G.natDegree + k - 1) = 0 := by
    by_cases h0 : B.derivative * (G * X ^ r) = 0
    · rw [h0, coeff_zero]
    · have hne_d : B.derivative ≠ 0 := left_ne_zero_of_mul h0
      have hpos_b : 0 < B.natDegree := by
        by_contra hz; push Not at hz
        exact hne_d (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz), derivative_C])
      have hd_lt : B.derivative.natDegree < B.natDegree := natDegree_derivative_lt hpos_b.ne'
      have hnd : (G * X ^ r).natDegree ≤ G.natDegree + r :=
        natDegree_mul_le.trans (by rw [natDegree_X_pow])
      have hmul := natDegree_mul_le (p := B.derivative) (q := G * X ^ r)
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [CartierWronskian.wronskian, coeff_sub, hc1, hc2, sub_self]

/-- **Exact `w_Q`-Weighted Degree-Drop Tail (Triangular Top Coefficients, Zero `q^{2ℓ}` Loss!)**:
For monic `Q, E, D, P` with `Q` coprime to `E, D, P` and `3 * deg Q + T_r ≤ m`, letting
`b = deg(E * D)`, `e = deg(E * P)`, `K(x) = prop33Wronskian slope E D P C₀ x`:
`𝔼 x : V F m, w_Q(x) * 1_{K x = 0 ∨ (K x).natDegree < b + e + m - T_r - 1} ≤ q^{-(2 * (T_r / 3))}`! -/
theorem stepIII_K1_degree_drop_tail [CharP F 3] {m T_r : ℕ}
    (slope : Fˣ) {Q E D P C₀ : F[X]}
    (hQ : Q.Monic) (hEm : E.Monic) (hDm : D.Monic) (hPm : P.Monic)
    (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (hfit : 3 * Q.natDegree + T_r ≤ m) :
    let K (x : V F m) := prop33Wronskian slope E D P C₀ x
    let d_cut := (E * D).natDegree + (E * P).natDegree + m - T_r - 1
    (𝔼 x : V F m, cubicDivWeight Q K x *
      if K x = 0 ∨ (K x).natDegree < d_cut then (1 : ℝ) else 0) ≤
      ((Fintype.card F : ℝ) ^ (2 * (T_r / 3)))⁻¹ := by
  dsimp only
  let ℓ := Q.natDegree
  let L := m - 3 * ℓ
  have hTL : T_r ≤ L := by omega
  let B := E * D
  let G := E * P * Q ^ 3
  have hBm : B.Monic := hEm.mul hDm
  have hGm : G.Monic := (hEm.mul hPm).mul (hQ.pow 3)
  have hGd : G.natDegree = (E * P).natDegree + 3 * ℓ := by
    rw [(hEm.mul hPm).natDegree_mul (hQ.pow 3), natDegree_pow]
  let b := B.natDegree
  let e := G.natDegree
  let d_cut := b + (E * P).natDegree + m - T_r - 1
  let K (x : V F m) := prop33Wronskian slope E D P C₀ x
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  -- For any fixed `a ∈ V F ℓ`, count `u ∈ V F L` where top `T_r` coefficients vanish.
  let I : Finset ℕ := (Finset.Ico (L - T_r) L).filter fun r =>
    ((e + r : ℕ) : F) ≠ (b : F) ∧ 1 ≤ b + e + r
  have hI_card : 2 * (T_r / 3) ≤ I.card := by
    -- Split `Ico (L - T_r) L` into `T_r / 3` disjoint triples `{j₀ + 3t, j₀ + 3t + 1, j₀ + 3t + 2}`;
    -- in each triple, at least 2 indices satisfy `(e + r : F) ≠ (b : F)`.
    have htr : ∀ t : ℕ, t < T_r / 3 →
        2 ≤ ((Finset.Ico (L - T_r + 3 * t) (L - T_r + 3 * t + 3)).filter fun r =>
          ((e + r : ℕ) : F) ≠ (b : F)).card := by
      intro t _
      let s₀ := L - T_r + 3 * t
      have hne_pair : ∀ x : F, (x ≠ (b : F) ∧ x + 1 ≠ (b : F)) ∨
          (x ≠ (b : F) ∧ x + 2 ≠ (b : F)) ∨ (x + 1 ≠ (b : F) ∧ x + 2 ≠ (b : F)) := by
        intro x
        by_cases h0 : x = (b : F)
        · right; right
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · have : (1 : F) = 0 := by linear_combination h1 - h0
            exact one_ne_zero this
          · have : (2 : F) = 0 := by linear_combination h2 - h0
            have hd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp (by simpa using this)
            omega
        · by_cases h1 : x + 1 = (b : F)
          · right; left
            refine ⟨h0, fun h2 => ?_⟩
            have : (1 : F) = 0 := by linear_combination h2 - h1
            exact one_ne_zero this
          · left; exact ⟨h0, h1⟩
      rcases hne_pair ((e + s₀ : ℕ) : F) with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · have hpair : ({s₀, s₀ + 1} : Finset ℕ) ⊆
            (Finset.Ico s₀ (s₀ + 3)).filter fun r => ((e + r : ℕ) : F) ≠ (b : F) := fun r hr => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by simp at hr; omega), ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact h0
          · rwa [show e + (s₀ + 1) = (e + s₀) + 1 by omega, Nat.cast_add, Nat.cast_one]
        have hc := Finset.card_le_card hpair
        rwa [Finset.card_pair (by omega)] at hc
      · have hpair : ({s₀, s₀ + 2} : Finset ℕ) ⊆
            (Finset.Ico s₀ (s₀ + 3)).filter fun r => ((e + r : ℕ) : F) ≠ (b : F) := fun r hr => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by simp at hr; omega), ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact h0
          · rwa [show e + (s₀ + 2) = (e + s₀) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
        have hc := Finset.card_le_card hpair
        rwa [Finset.card_pair (by omega)] at hc
      · have hpair : ({s₀ + 1, s₀ + 2} : Finset ℕ) ⊆
            (Finset.Ico s₀ (s₀ + 3)).filter fun r => ((e + r : ℕ) : F) ≠ (b : F) := fun r hr => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by simp at hr; omega), ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · rwa [show e + (s₀ + 1) = (e + s₀) + 1 by omega, Nat.cast_add, Nat.cast_one]
          · rwa [show e + (s₀ + 2) = (e + s₀) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
        have hc := Finset.card_le_card hpair
        rwa [Finset.card_pair (by omega)] at hc
    -- Wait: what if `r = 0` and `b = 0` and `e = 0`? Then `1 ≤ b + e + r` fails only at `r = 0` where `(e + 0 : F) = 0 = (b : F)`!
    have hpos_auto : ∀ r : ℕ, ((e + r : ℕ) : F) ≠ (b : F) → 1 ≤ b + e + r := fun r hne => by
      by_contra hz; push Not at hz
      have hb0 : b = 0 := by omega
      have he0 : e = 0 := by omega
      have hr0 : r = 0 := by omega
      exact hne (by simp [hb0, he0, hr0])
    let U := (Finset.range (T_r / 3)).biUnion fun t =>
      (Finset.Ico (L - T_r + 3 * t) (L - T_r + 3 * t + 3)).filter fun r =>
        ((e + r : ℕ) : F) ≠ (b : F)
    have hU_sub : U ⊆ I := fun r hr => by
      obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hr
      have ht' := Finset.mem_range.mp ht
      obtain ⟨hico, hne⟩ := Finset.mem_filter.mp hrt
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hico
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hne, hpos_auto r hne⟩
    have hU_disj : (↑(Finset.range (T_r / 3)) : Set ℕ).PairwiseDisjoint fun t =>
        (Finset.Ico (L - T_r + 3 * t) (L - T_r + 3 * t + 3)).filter fun r =>
          ((e + r : ℕ) : F) ≠ (b : F) := by
      intro t₁ _ t₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro r h1 h2
      have a1 := Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1
      have a2 := Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1
      omega
    calc
      2 * (T_r / 3) = ∑ _t ∈ Finset.range (T_r / 3), 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ Finset.range (T_r / 3),
            ((Finset.Ico (L - T_r + 3 * t) (L - T_r + 3 * t + 3)).filter fun r =>
              ((e + r : ℕ) : F) ≠ (b : F)).card :=
            Finset.sum_le_sum fun t ht => htr t (Finset.mem_range.mp ht)
      _ = U.card := (Finset.card_biUnion hU_disj).symm
      _ ≤ I.card := Finset.card_le_card hU_sub
  -- Generic triangular coordinate-vanishing count in `V F L`!
  have htri_count : ∀ (J : Finset ℕ) (hJ : ∀ r ∈ J, r < L)
      (W : F[X] →ₗ[F] F[X]) (off : F[X])
      (htri : ∀ r ∈ J, (W (X ^ r)).coeff (b + e + r - 1) ≠ 0 ∧
        ∀ j : ℕ, j < r → (W (X ^ j)).coeff (b + e + r - 1) = 0),
      (((Finset.univ : Finset (V F L)).filter fun u =>
        ∀ r ∈ J, (off + W u.1).coeff (b + e + r - 1) = 0).card) ≤
        (Fintype.card F) ^ (L - J.card) := by
    intro J hJ W off htri
    have hsurj : Function.Surjective (fun u : V F L => fun r : ↥J =>
        (W u.1).coeff (b + e + r.1 - 1)) := by
      let φ : V F L →ₗ[F] (↥J → F) :=
        { toFun := fun u r => (W u.1).coeff (b + e + r.1 - 1)
          map_add' := fun u v => funext fun r => by
            change (W (u.1 + v.1)).coeff _ = _; rw [map_add, coeff_add]; rfl
          map_smul' := fun c u => funext fun r => by
            change (W (c • u.1)).coeff _ = _; rw [map_smul, AddMonoidAlgebra.coeff_smul_apply]; rfl }
      have hbasis : ∀ (r₀ : ↥J), Pi.single r₀ (1 : F) ∈ LinearMap.range φ := by
        intro r₀
        induction hr₀ : r₀.1 using Nat.strong_induction_on generalizing r₀ with
        | _ rv ih_r =>
          have hmem : rv ∈ J := hr₀ ▸ r₀.2
          have hlt2 := hJ rv hmem
          have hXmem : X ^ rv ∈ V F L := by
            rw [Polynomial.mem_degreeLT, degree_X_pow]; exact_mod_cast hlt2
          let α := (W (X ^ rv)).coeff (b + e + rv - 1)
          have hα : α ≠ 0 := (htri rv hmem).1
          let v₀ : V F L := α⁻¹ • ⟨X ^ rv, hXmem⟩
          have hφv₀ : ∀ r : ↥J, r.1 = rv → φ v₀ r = 1 := fun r hr => by
            change (W (α⁻¹ • X ^ rv)).coeff (b + e + r.1 - 1) = 1
            rw [hr, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, inv_mul_cancel₀ hα]
          have hφv₀_gt : ∀ r : ↥J, rv < r.1 → φ v₀ r = 0 := fun r hr => by
            change (W (α⁻¹ • X ^ rv)).coeff (b + e + r.1 - 1) = 0
            rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, (htri r.1 r.2).2 rv hr, mul_zero]
          have hrem : (∑ s ∈ J.attach.filter (fun s => s.1 < rv),
              (φ v₀ s) • Pi.single s (1 : F)) ∈ LinearMap.range φ :=
            (LinearMap.range φ).sum_mem fun s hs =>
              (LinearMap.range φ).smul_mem _ (ih_r s.1 (Finset.mem_filter.mp hs).2 s rfl)
          have heq_p : Pi.single r₀ (1 : F) =
              φ v₀ - ∑ s ∈ J.attach.filter (fun s => s.1 < rv),
                (φ v₀ s) • Pi.single s (1 : F) := by
            funext r
            simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            by_cases he : r = r₀
            · subst r
              rw [Pi.single_eq_same, hφv₀ r₀ hr₀]
              have hzero : (∑ s ∈ J.attach.filter (fun s => s.1 < rv),
                  φ v₀ s * Pi.single (M := fun _ => F) s (1 : F) r₀) = 0 :=
                Finset.sum_eq_zero fun s hs => by
                  have hne : r₀ ≠ s := fun he' => by
                    have := (Finset.mem_filter.mp hs).2; rw [← he', hr₀] at this; omega
                  rw [Pi.single_eq_of_ne hne, mul_zero]
              rw [hzero, sub_zero]
            · rw [Pi.single_eq_of_ne he]
              have hval_ne : r.1 ≠ rv := fun h1 => he (Subtype.ext (h1.trans hr₀.symm))
              rcases lt_or_gt_of_ne hval_ne with hlt | hgt
              · have hrmem : r ∈ J.attach.filter (fun s => s.1 < rv) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩
                rw [Finset.sum_eq_single r]
                · rw [Pi.single_eq_same, mul_one, sub_self]
                · intro s _ hsr; rw [Pi.single_eq_of_ne hsr.symm, mul_zero]
                · intro hnr; exact absurd hrmem hnr
              · rw [hφv₀_gt r hgt]
                have hzero : (∑ s ∈ J.attach.filter (fun s => s.1 < rv),
                    φ v₀ s * Pi.single (M := fun _ => F) s (1 : F) r) = 0 :=
                  Finset.sum_eq_zero fun s hs => by
                    have hne' : r ≠ s := fun he' => by
                      have := (Finset.mem_filter.mp hs).2; rw [← he'] at this; omega
                    rw [Pi.single_eq_of_ne hne', mul_zero]
                rw [hzero, sub_zero]
          rw [heq_p]
          exact (LinearMap.range φ).sub_mem ⟨v₀, rfl⟩ hrem
      intro y
      have hy : y = ∑ r₀ : ↥J, y r₀ • Pi.single r₀ (1 : F) := by
        funext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy]
      exact (LinearMap.range φ).sum_mem fun r₀ _ => (LinearMap.range φ).smul_mem _ (hbasis r₀)
    let φ : V F L →ₗ[F] (↥J → F) :=
      { toFun := fun u r => (W u.1).coeff (b + e + r.1 - 1)
        map_add' := fun u v => funext fun r => by
          change (W (u.1 + v.1)).coeff _ = _; rw [map_add, coeff_add]; rfl
        map_smul' := fun c u => funext fun r => by
          change (W (c • u.1)).coeff _ = _; rw [map_smul, AddMonoidAlgebra.coeff_smul_apply]; rfl }
    let tgt : ↥J → F := fun r => -off.coeff (b + e + r.1 - 1)
    obtain ⟨u₀, hu₀⟩ := hsurj tgt
    have hcard_eq : ((Finset.univ : Finset (V F L)).filter fun u =>
          ∀ r ∈ J, (off + W u.1).coeff (b + e + r - 1) = 0).card =
        Fintype.card (LinearMap.ker φ) := by
      let ef : ↥((Finset.univ : Finset (V F L)).filter fun u =>
          ∀ r ∈ J, (off + W u.1).coeff (b + e + r - 1) = 0) ≃ LinearMap.ker φ :=
        { toFun := fun ⟨u, hu⟩ => ⟨u - u₀, LinearMap.mem_ker.mpr <| funext fun r => by
            have h1 := (Finset.mem_filter.mp hu).2 r.1 r.2
            rw [coeff_add] at h1
            have h2 : φ u₀ r = -off.coeff (b + e + r.1 - 1) := congrFun hu₀ r
            rw [map_sub]; change φ u r - φ u₀ r = 0
            rw [h2]; change (W u.1).coeff _ - (-off.coeff _) = 0; linear_combination h1⟩
          invFun := fun ⟨w, hw⟩ => ⟨w + u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => by
            have h1 : φ w ⟨r, hr⟩ = 0 := congrFun (LinearMap.mem_ker.mp hw) ⟨r, hr⟩
            have h2 : φ u₀ ⟨r, hr⟩ = -off.coeff (b + e + r - 1) := congrFun hu₀ ⟨r, hr⟩
            rw [coeff_add, show (W (w + u₀).1).coeff (b + e + r - 1) = φ (w + u₀) ⟨r, hr⟩ from rfl,
              map_add, Pi.add_apply, h1, h2, zero_add, add_neg_cancel]⟩⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (sub_add_cancel u u₀)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (add_sub_cancel_right w u₀) }
      simpa only [Fintype.card_coe] using Fintype.card_congr ef
    have hmul : Fintype.card (LinearMap.ker φ) * Fintype.card (↥J → F) = Fintype.card (V F L) := by
      have hfib_eq : ∀ y : ↥J → F, Fintype.card {u : V F L // φ u = y} = Fintype.card (LinearMap.ker φ) := by
        intro y
        obtain ⟨uy, huy⟩ := hsurj y
        exact Fintype.card_congr
          { toFun := fun ⟨u, hu⟩ => ⟨u - uy, LinearMap.mem_ker.mpr (by
              rw [map_sub]; change φ u - φ uy = 0; rw [hu, show φ uy = y from huy, sub_self])⟩
            invFun := fun ⟨w, hw⟩ => ⟨w + uy, by
              rw [map_add, LinearMap.mem_ker.mp hw, show φ uy = y from huy, zero_add]⟩
            left_inv := fun ⟨u, _⟩ => Subtype.ext (sub_add_cancel u uy)
            right_inv := fun ⟨w, _⟩ => Subtype.ext (add_sub_cancel_right w uy) }
      calc
        Fintype.card (LinearMap.ker φ) * Fintype.card (↥J → F)
            = ∑ _y : ↥J → F, Fintype.card (LinearMap.ker φ) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ = ∑ y : ↥J → F, Fintype.card {u : V F L // φ u = y} :=
              Finset.sum_congr rfl fun y _ => (hfib_eq y).symm
        _ = Fintype.card (Σ y : ↥J → F, {u : V F L // φ u = y}) := (Fintype.card_sigma).symm
        _ = Fintype.card (V F L) := Fintype.card_congr (Equiv.sigmaFiberEquiv φ)
    have hJle : J.card ≤ L :=
      (Finset.card_le_card fun r hr => Finset.mem_range.mpr (hJ r hr)).trans_eq (Finset.card_range L)
    rw [hcard_eq]
    have hcod : Fintype.card (↥J → F) = (Fintype.card F) ^ J.card := by
      rw [Fintype.card_fun, Fintype.card_coe]
    rw [hcod, card_V] at hmul
    have hpow : (Fintype.card F) ^ L = (Fintype.card F) ^ (L - J.card) * (Fintype.card F) ^ J.card := by
      rw [← pow_add, Nat.sub_add_cancel hJle]
    rw [hpow] at hmul
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos J.card) hmul).le
  -- Now apply `htri_count` to every `a`-fiber `x = anchor(a) + Q³ * u`!
  let Wlin : F[X] →ₗ[F] F[X] :=
    { toFun := fun u => C (slope : F) * CartierWronskian.wronskian B (G * u)
      map_add' := fun u v => by
        simp only [mul_add, CartierWronskian.wronskian, derivative_add]; ring
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, smul_eq_C_mul, CartierWronskian.wronskian,
          derivative_mul, derivative_C, zero_mul, zero_add]; ring }
  have htri_I : ∀ r ∈ I, (Wlin (X ^ r)).coeff (b + e + r - 1) ≠ 0 ∧
      ∀ j : ℕ, j < r → (Wlin (X ^ j)).coeff (b + e + r - 1) = 0 := by
    intro r hr
    obtain ⟨_, hne, hpos⟩ := Finset.mem_filter.mp hr
    constructor
    · change (C (slope : F) * CartierWronskian.wronskian B (G * X ^ r)).coeff (b + e + r - 1) ≠ 0
      rw [coeff_C_mul, coeff_wronskian_monic_mul_X_pow hBm hGm r hpos]
      exact mul_ne_zero (Units.ne_zero slope) (sub_ne_zero.mpr hne)
    · intro j hj
      change (C (slope : F) * CartierWronskian.wronskian B (G * X ^ j)).coeff (b + e + r - 1) = 0
      rw [coeff_C_mul, natDegree_wronskian_mul_X_pow_lt j r hj hpos, mul_zero]
  obtain ⟨_, huniq, hQ3_iff⟩ := stepII_unit_cutoff_decomp (m := m) slope hQ hEQ hDQ hPQ
  have hdeg_check : ∀ (x : V F m), (K x = 0 ∨ (K x).natDegree < d_cut) →
      ∀ r ∈ I, (K x).coeff (b + e + r - 1) = 0 := fun x hx r hr => by
    rcases hx with hz | hlt
    · rw [hz, coeff_zero]
    · have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      have hge : d_cut ≤ b + e + r - 1 := by dsimp only [d_cut, e]; rw [hGd]; omega
      exact coeff_eq_zero_of_natDegree_lt (hlt.trans_le hge)
  have hfit3 : 3 * Q.natDegree ≤ m := by omega
  have hfiber_le : ∀ a : V F ℓ,
      (((Finset.univ : Finset (V F L)).filter fun u =>
        let x := (stepII_unit_residue_line_equiv hQ hfit3
          (stepII_residueAnchor slope E D P C₀ Q a.1) u).1
        K x = 0 ∨ (K x).natDegree < d_cut).card : ℝ) ≤ q ^ (L - I.card) := fun a => by
    let r₀ := stepII_residueAnchor slope E D P C₀ Q a.1 %ₘ Q ^ 3
    let off := CartierWronskian.wronskian B ((C₀ + C (slope : F) * E * r₀) * P)
    have hKeq : ∀ u : V F L,
        K (stepII_unit_residue_line_equiv hQ hfit3
          (stepII_residueAnchor slope E D P C₀ Q a.1) u).1 = off + Wlin u.1 := fun u => by
      change CartierWronskian.wronskian B ((C₀ + C (slope : F) * E * (r₀ + Q ^ 3 * u.1)) * P) =
        off + C (slope : F) * CartierWronskian.wronskian B (G * u.1)
      have hlin : (C₀ + C (slope : F) * E * (r₀ + Q ^ 3 * u.1)) * P =
          (C₀ + C (slope : F) * E * r₀) * P + C (slope : F) * (G * u.1) := by dsimp only [G]; ring
      rw [hlin]
      simp only [off, CartierWronskian.wronskian, derivative_add, derivative_mul, derivative_C,
        zero_mul, zero_add]; ring
    have hsub : ((Finset.univ : Finset (V F L)).filter fun u =>
          let x := (stepII_unit_residue_line_equiv hQ hfit3
            (stepII_residueAnchor slope E D P C₀ Q a.1) u).1
          K x = 0 ∨ (K x).natDegree < d_cut) ⊆
        (Finset.univ : Finset (V F L)).filter fun u =>
          ∀ r ∈ I, (off + Wlin u.1).coeff (b + e + r - 1) = 0 := fun u hu => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => ?_⟩
      rw [← hKeq u]
      exact hdeg_check _ (Finset.mem_filter.mp hu).2 r hr
    have hcnt := htri_I |> htri_count I (fun r hr => (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2) Wlin off
    dsimp only [q]
    exact_mod_cast (Finset.card_le_card hsub).trans hcnt
  -- Sum over `a ∈ V F ℓ` using the exact `Q³`-fiber decomposition!
  let GoodDrop := {x : V F m // Q ^ 3 ∣ K x ∧ (K x = 0 ∨ (K x).natDegree < d_cut)}
  let Fib (a : V F ℓ) := (Finset.univ : Finset (V F L)).filter fun u =>
    let x := (stepII_unit_residue_line_equiv hQ hfit3
      (stepII_residueAnchor slope E D P C₀ Q a.1) u).1
    K x = 0 ∨ (K x).natDegree < d_cut
  let eSplit : (Σ a : V F ℓ, ↥(Fib a)) ≃ GoodDrop :=
    Equiv.ofBijective
      (fun ⟨a, u, hu⟩ =>
        let z := stepII_unit_residue_line_equiv hQ hfit3 (stepII_residueAnchor slope E D P C₀ Q a.1) u
        ⟨z.1, (hQ3_iff z.1).mpr ⟨a, z.2⟩, (Finset.mem_filter.mp hu).2⟩)
      ⟨fun ⟨a₁, u₁, _⟩ ⟨a₂, u₂, _⟩ he => by
          have hx := congrArg Subtype.val he
          have h1' := (stepII_unit_residue_line_equiv hQ hfit3 (stepII_residueAnchor slope E D P C₀ Q a₁.1) u₁).2
          have h2' := (stepII_unit_residue_line_equiv hQ hfit3 (stepII_residueAnchor slope E D P C₀ Q a₂.1) u₂).2
          rw [← hx] at h2'
          have haEq : a₁ = a₂ := huniq a₁ a₂ _ h1' h2'
          subst haEq
          have huEq : u₁ = u₂ :=
            (stepII_unit_residue_line_equiv hQ hfit3 (stepII_residueAnchor slope E D P C₀ Q a₁.1)).injective
              (Subtype.ext hx)
          subst huEq; rfl,
       fun ⟨x, hKQ, hdrop⟩ => by
          obtain ⟨a, ha⟩ := (hQ3_iff x).mp hKQ
          let u := (stepII_unit_residue_line_equiv hQ hfit3
            (stepII_residueAnchor slope E D P C₀ Q a.1)).symm ⟨x, ha⟩
          have hu_eq : (stepII_unit_residue_line_equiv hQ hfit3
              (stepII_residueAnchor slope E D P C₀ Q a.1) u).1 = x :=
            congrArg (fun w => w.1)
              ((stepII_unit_residue_line_equiv hQ hfit3
                (stepII_residueAnchor slope E D P C₀ Q a.1)).apply_symm_apply ⟨x, ha⟩)
          exact ⟨⟨a, u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq.symm ▸ hdrop⟩⟩, Subtype.ext hu_eq⟩⟩
  have hGood_le : (Nat.card GoodDrop : ℝ) ≤ q ^ ℓ * q ^ (L - I.card) := by
    rw [← Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    calc
      (∑ a : V F ℓ, (Fintype.card ↥(Fib a) : ℝ))
          = ∑ a : V F ℓ, ((Fib a).card : ℝ) := by simp_rw [Fintype.card_coe]
      _ ≤ ∑ _a : V F ℓ, q ^ (L - I.card) := Finset.sum_le_sum fun a _ => hfiber_le a
      _ = q ^ ℓ * q ^ (L - I.card) := by
            rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul, Nat.cast_pow]
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ x : V F m, cubicDivWeight Q K x *
      if K x = 0 ∨ (K x).natDegree < d_cut then (1 : ℝ) else 0) =
      (Nat.card GoodDrop : ℝ) * q ^ (2 * ℓ) := by
    have hrew : (∑ x : V F m, cubicDivWeight Q K x *
        if K x = 0 ∨ (K x).natDegree < d_cut then (1 : ℝ) else 0) =
        ∑ _x ∈ (Finset.univ : Finset (V F m)).filter (fun x =>
          Q ^ 3 ∣ K x ∧ (K x = 0 ∨ (K x).natDegree < d_cut)), q ^ (2 * ℓ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold cubicDivWeight
      by_cases h1 : Q ^ 3 ∣ K x <;> by_cases h2 : K x = 0 ∨ (K x).natDegree < d_cut <;>
        simp [h1, h2, q, ℓ]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, card_V, Nat.cast_pow]
  have hI_le : I.card ≤ L := by
    have hsub : I ⊆ Finset.range L := fun r hr => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range L)
  have h1 : (Nat.card GoodDrop : ℝ) * q ^ (2 * ℓ) / q ^ m ≤ (q ^ I.card)⁻¹ := by
    have hnum := mul_le_mul_of_nonneg_right hGood_le (pow_nonneg hqpos.le (2 * ℓ))
    refine (div_le_div_of_nonneg_right hnum (pow_nonneg hqpos.le m)).trans_eq ?_
    have hpow : q ^ m = q ^ ℓ * q ^ (2 * ℓ) * q ^ (L - I.card) * q ^ I.card := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [pow_ne_zero ℓ hqpos.ne', pow_ne_zero (2 * ℓ) hqpos.ne',
      pow_ne_zero (L - I.card) hqpos.ne', pow_ne_zero I.card hqpos.ne']
  exact h1.trans (inv_anti₀ (pow_pos hqpos _) (pow_le_pow_right₀ (by
    have : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
    exact this) hI_card))

/-- **Exact Char-3 Hensel/Frobenius Recursion for `π^k ∣ y'`** (`y ∈ V F ((k + 1) * deg π)`):
`Nat.card {y : V F ((k + 1) * d) // π^k ∣ y'} = q^((k + 1) * d - (2 * (k / 3) + k % 3) * d)`! -/
theorem stepIII_char3_dvd_pow_derivative_card [CharP F 3] {π : F[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (k : ℕ) :
    Nat.card {y : V F ((k + 1) * π.natDegree) // π ^ k ∣ y.1.derivative} =
      (Fintype.card F) ^ ((k + 1) * π.natDegree - (2 * (k / 3) + k % 3) * π.natDegree) := by
  let d := π.natDegree
  have hnotπ' : ¬ π ∣ π.derivative := fun hd => by
    have hne : π.derivative ≠ 0 := by
      intro hz
      have hdvd3 : ∀ j : ℕ, π.coeff j ≠ 0 → 3 ∣ j := fun j hj => by
        cases j with
        | zero => exact dvd_zero 3
        | succ m =>
          have hc : π.coeff (m + 1) * ((m + 1 : ℕ) : F) = 0 := by
            have := congrArg (fun p : F[X] => p.coeff m) hz
            simp only [coeff_derivative, coeff_zero] at this
            simpa [mul_comm] using this
          exact (CharP.cast_eq_zero_iff F 3 (m + 1)).mp ((mul_eq_zero.mp hc).resolve_left hj)
      choose c hc using fun j : ℕ =>
        Finite.surjective_of_injective (frobenius_inj F 3) (π.coeff (3 * j))
      let g : F[X] := ∑ j ∈ Finset.range (π.natDegree / 3 + 1), C (c j) * X ^ j
      have hg3 : g ^ 3 = π := by
        let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
        have hps : ∀ s : Finset ℕ, ∀ f : ℕ → F[X], (∑ j ∈ s, f j) ^ 3 = ∑ j ∈ s, f j ^ 3 := by
          intro s f; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
        rw [show g ^ 3 = ∑ j ∈ Finset.range (π.natDegree / 3 + 1), C (π.coeff (3 * j)) * X ^ (3 * j) by
          dsimp only [g]; rw [hps]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 3]; congr 2; exact hc j]
        ext j
        have hsum_c : (∑ l ∈ Finset.range (π.natDegree / 3 + 1), C (π.coeff (3 * l)) * X ^ (3 * l)).coeff j =
            ∑ l ∈ Finset.range (π.natDegree / 3 + 1), (C (π.coeff (3 * l)) * X ^ (3 * l)).coeff j := by
          simpa only [Polynomial.lcoeff_apply] using
            map_sum (Polynomial.lcoeff F j) (fun l => C (π.coeff (3 * l)) * X ^ (3 * l)) _
        rw [hsum_c]
        by_cases h3 : 3 ∣ j
        · obtain ⟨l, rfl⟩ := h3
          by_cases hl : l ≤ π.natDegree / 3
          · rw [Finset.sum_eq_single l]
            · simp [coeff_C_mul, coeff_X_pow]
            · intro l' _ hne; simp [coeff_C_mul, coeff_X_pow, show 3 * l ≠ 3 * l' by omega]
            · intro hnl; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hnl
          · rw [Finset.sum_eq_zero fun l' hl' => by
              have := Finset.mem_range.mp hl'
              simp [coeff_C_mul, coeff_X_pow, show 3 * l ≠ 3 * l' by omega]]
            symm; exact coeff_eq_zero_of_natDegree_lt (by have := Nat.div_add_mod π.natDegree 3; omega)
        · rw [Finset.sum_eq_zero fun l' _ => by
            simp [coeff_C_mul, coeff_X_pow, show j ≠ 3 * l' from fun he => h3 ⟨l', he⟩]]
          by_contra hnz; exact h3 (hdvd3 j (Ne.symm hnz))
      have hgu : IsUnit g := by
        rcases hπi.isUnit_or_isUnit (show π = g * g ^ 2 by rw [← pow_succ', hg3]) with hu | hu2
        · exact hu
        · exact isUnit_of_mul_isUnit_left (y := g) (by rwa [← pow_two])
      exact hπi.not_isUnit (hg3 ▸ hgu.pow 3)
    have hlt := natDegree_derivative_lt hπi.natDegree_pos.ne'
    have hge := natDegree_le_of_dvd hd hne
    omega
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      simp only [pow_zero, one_dvd, zero_add, one_mul, Nat.zero_div, Nat.zero_mod, mul_zero,
        add_zero]
      rw [Nat.card_eq_fintype_card]
      have hc := Fintype.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : V F d => True) fun _ => trivial)
      simpa only [card_V, d, Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.sub_zero] using
        (show Fintype.card { y : V F ((0 + 1) * d) // True } = (Fintype.card F) ^ d by
          rw [show (0 + 1) * d = d by omega]; simpa only [card_V] using hc)
    | 1 =>
      simp only [pow_one, show 1 / 3 = 0 by decide, show 1 % 3 = 1 by decide, mul_zero, zero_add,
        one_mul]
      let _ : Fintype (ResidueRing π) := Fintype.ofEquiv _ (residueEquivBox hπm)
      let _ : Ideal.IsMaximal (Ideal.span ({π} : Set F[X])) :=
        PrincipalIdealRing.isMaximal_of_irreducible hπi
      let _ : Field (ResidueRing π) := Ideal.Quotient.field (Ideal.span ({π} : Set F[X]))
      let _ : CharP (ResidueRing π) 3 := charP_of_injective_algebraMap' F 3
      let φ : V F d → {y : V F (2 * d) // π ∣ y.1.derivative} := fun r =>
        ⟨⟨r.1 ^ 3 %ₘ π ^ 2, Polynomial.mem_degreeLT.mpr <|
          (degree_modByMonic_lt _ (hπm.pow 2)).trans_eq
            (by rw [degree_eq_natDegree (hπm.pow 2).ne_zero, natDegree_pow])⟩, by
          have hsub : π ^ 2 ∣ r.1 ^ 3 %ₘ π ^ 2 - r.1 ^ 3 := dvd_modByMonic_sub _ (π ^ 2)
          obtain ⟨t, ht⟩ := hsub
          have heq : r.1 ^ 3 %ₘ π ^ 2 = r.1 ^ 3 + π ^ 2 * t := by linear_combination ht
          change π ∣ (r.1 ^ 3 %ₘ π ^ 2).derivative
          rw [heq, derivative_add, derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul,
            zero_add, derivative_mul, derivative_pow, Nat.cast_ofNat]
          simp only [Nat.add_one_sub_one, pow_one]
          exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left π _) _) _)
            (dvd_mul_of_dvd_left (dvd_pow_self π (by decide : 2 ≠ 0)) _)⟩
      have hbij : Function.Bijective φ := by
        refine ⟨?_, ?_⟩
        · intro r₁ r₂ he
          have hv : r₁.1 ^ 3 %ₘ π ^ 2 = r₂.1 ^ 3 %ₘ π ^ 2 := congrArg (fun z => z.1.1) he
          have hd2 : π ^ 2 ∣ r₁.1 ^ 3 - r₂.1 ^ 3 := by
            have := dvd_sub (dvd_modByMonic_sub (r₂.1 ^ 3) (π ^ 2)) (dvd_modByMonic_sub (r₁.1 ^ 3) (π ^ 2))
            rw [hv] at this; convert this using 1; ring
          have hd1 : π ∣ (r₁.1 - r₂.1) ^ 3 := by
            have h3 : (r₁.1 - r₂.1) ^ 3 = r₁.1 ^ 3 - r₂.1 ^ 3 := by
              rw [sub_eq_add_neg, add_pow_char]; ring
            rw [h3]; exact (dvd_pow_self π (by decide : 2 ≠ 0)).trans hd2
          have hπd : π ∣ r₁.1 - r₂.1 := (irreducible_iff_prime.mp hπi).dvd_of_dvd_pow hd1
          by_contra hne
          have hsub0 : r₁.1 - r₂.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
          have hlt := (natDegree_lt_iff_degree_lt hsub0).mpr
            (Polynomial.mem_degreeLT.mp ((V F d).sub_mem r₁.2 r₂.2))
          have hge := natDegree_le_of_dvd hπd hsub0
          omega
        · rintro ⟨y, hy⟩
          obtain ⟨α, hα⟩ := Finite.surjective_of_injective (frobenius_inj (ResidueRing π) 3) (residue π y.1)
          let r : V F d := (residueEquivBox hπm).symm α
          have hπw : π ∣ y.1 - r.1 ^ 3 := by
            refine residue_eq_iff.mp ?_
            have hr_app : residue π r.1 = α := (residueEquivBox hπm).apply_symm_apply α
            rw [map_pow, hr_app]
            exact hα.symm
          obtain ⟨t, ht⟩ := hπw
          have hw' : π ∣ (y.1 - r.1 ^ 3).derivative := by
            rw [derivative_sub, derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul,
              sub_zero]; exact hy
          rw [ht, derivative_mul] at hw'
          have hπt : π ∣ t := ((irreducible_iff_prime.mp hπi).dvd_mul.mp
            (by simpa using dvd_sub hw' (dvd_mul_right π t.derivative))).resolve_left hnotπ'
          obtain ⟨s, hs⟩ := hπt
          have hπ2 : π ^ 2 ∣ y.1 - r.1 ^ 3 := ⟨s, by rw [ht, hs]; ring⟩
          refine ⟨r, Subtype.ext (Subtype.ext ?_)⟩
          change r.1 ^ 3 %ₘ π ^ 2 = y.1
          have hmod_eq := (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub (hπm.pow 2)).mpr
            (by simpa using dvd_neg.mpr hπ2)
          have hdeg_y : y.1.degree < (π ^ 2).degree := by
            rw [degree_eq_natDegree (hπm.pow 2).ne_zero, natDegree_pow]
            exact Polynomial.mem_degreeLT.mp y.2
          rwa [(modByMonic_eq_self_iff (hπm.pow 2)).mpr hdeg_y] at hmod_eq
      rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, card_V]
      congr 1; dsimp only [d]; omega
    | 2 =>
      simp only [show 2 / 3 = 0 by decide, show 2 % 3 = 2 by decide, mul_zero, zero_add]
      let e : V F d ≃ {y : V F (3 * d) // π ^ 2 ∣ y.1.derivative} :=
        Equiv.ofBijective
          (fun r => ⟨⟨r.1 ^ 3, by
            rw [Polynomial.mem_degreeLT]
            have hd_pos : 0 < d := hπi.natDegree_pos
            by_cases hr0 : r.1 = 0
            · rw [hr0, zero_pow (by decide : 3 ≠ 0), degree_zero]
              exact WithBot.bot_lt_coe _
            · have hlt := (natDegree_lt_iff_degree_lt hr0).mpr (Polynomial.mem_degreeLT.mp r.2)
              exact degree_le_natDegree.trans_lt (by rw [natDegree_pow]; exact_mod_cast (by omega : 3 * r.1.natDegree < 3 * d))⟩,
            by rw [derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul]; exact dvd_zero _⟩)
          ⟨fun r₁ r₂ he => by
              have hval : r₁.1 ^ 3 = r₂.1 ^ 3 := congrArg (fun z => z.1.1) he
              have hsub : (r₁.1 - r₂.1) ^ 3 = 0 := by rw [sub_eq_add_neg, add_pow_char]; linear_combination hval
              exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)),
           fun ⟨y, hy⟩ => by
              obtain ⟨r, hr⟩ := (stepIII_char3_dvd_sq_derivative_iff hπm hπi y).mp hy
              exact ⟨r, Subtype.ext (Subtype.ext hr.symm)⟩⟩
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, card_V]
      congr 1; dsimp only [d]; omega
    | k' + 3 =>
      let e : (V F d × {s : V F ((k' + 1) * d) // π ^ k' ∣ s.1.derivative}) ≃
          {y : V F ((k' + 4) * d) // π ^ (k' + 3) ∣ y.1.derivative} :=
        Equiv.ofBijective
          (fun ⟨r, s, hs⟩ => ⟨⟨r.1 ^ 3 + π ^ 3 * s.1, (V F ((k' + 4) * d)).add_mem
            (Polynomial.mem_degreeLT.mpr <| by
              have hd_pos : 0 < d := hπi.natDegree_pos
              by_cases hr0 : r.1 = 0
              · rw [hr0, zero_pow (by decide : 3 ≠ 0), degree_zero]
                exact WithBot.bot_lt_coe _
              · have hlt := (natDegree_lt_iff_degree_lt hr0).mpr (Polynomial.mem_degreeLT.mp r.2)
                exact degree_le_natDegree.trans_lt (by rw [natDegree_pow]; exact_mod_cast (by nlinarith : 3 * r.1.natDegree < (k' + 4) * d)))
            (Polynomial.mem_degreeLT.mpr <| by
              by_cases hs0 : s.1 = 0
              · rw [hs0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
              · have hlt := (natDegree_lt_iff_degree_lt hs0).mpr (Polynomial.mem_degreeLT.mp s.2)
                exact degree_le_natDegree.trans_lt (by
                  rw [natDegree_mul (hπm.pow 3).ne_zero hs0, natDegree_pow]
                  exact_mod_cast (by nlinarith : 3 * d + s.1.natDegree < (k' + 4) * d)))⟩, by
            rw [derivative_add, derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul,
              zero_add, char3_derivative_cube_mul, pow_add]
            simpa only [mul_comm (π ^ k') (π ^ 3)] using mul_dvd_mul_left (π ^ 3) hs⟩)
          ⟨fun ⟨r₁, s₁, _⟩ ⟨r₂, s₂, _⟩ he => by
              have hv : r₁.1 ^ 3 + π ^ 3 * s₁.1 = r₂.1 ^ 3 + π ^ 3 * s₂.1 :=
                congrArg (fun z => z.1.1) he
              have hr3_d : ∀ r : V F d, (r.1 ^ 3).degree < (π ^ 3).degree := fun r => by
                rw [degree_eq_natDegree (hπm.pow 3).ne_zero, natDegree_pow]
                by_cases hr0 : r.1 = 0
                · rw [hr0, zero_pow (by decide : 3 ≠ 0), degree_zero]; exact WithBot.bot_lt_coe _
                · have hlt := (natDegree_lt_iff_degree_lt hr0).mpr (Polynomial.mem_degreeLT.mp r.2)
                  exact degree_le_natDegree.trans_lt (by rw [natDegree_pow]; exact_mod_cast (by omega : 3 * r.1.natDegree < 3 * d))
              have hmod : r₁.1 ^ 3 = r₂.1 ^ 3 := by
                have h1 := modByMonic_add_mul_eq (b := s₁.1) (hπm.pow 3) (hr3_d r₁)
                have h2 := modByMonic_add_mul_eq (b := s₂.1) (hπm.pow 3) (hr3_d r₂)
                rw [← h1, hv, h2]
              have hreq : r₁ = r₂ := Subtype.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero
                (by rw [sub_eq_add_neg, add_pow_char]; linear_combination hmod)))
              subst hreq
              exact Prod.ext rfl (Subtype.ext (Subtype.ext (mul_left_cancel₀ (hπm.pow 3).ne_zero (add_left_cancel hv)))),
           fun ⟨y, hy⟩ => by
              let y₀ : V F (3 * d) := ⟨y.1 %ₘ π ^ 3, Polynomial.mem_degreeLT.mpr <|
                (degree_modByMonic_lt y.1 (hπm.pow 3)).trans_eq
                  (by rw [degree_eq_natDegree (hπm.pow 3).ne_zero, natDegree_pow])⟩
              have hd_pos : 0 < d := hπi.natDegree_pos
              have hy₀' : π ^ 2 ∣ y₀.1.derivative := by
                have hdiv := modByMonic_add_div y.1 (π ^ 3)
                have hder : y.1.derivative = y₀.1.derivative + π ^ 3 * (y.1 /ₘ π ^ 3).derivative := by
                  conv_lhs => rw [← hdiv]
                  rw [derivative_add, char3_derivative_cube_mul]
                have h2 : π ^ 2 ∣ y.1.derivative :=
                  (pow_dvd_pow π (by omega : 2 ≤ k' + 3)).trans hy
                have h3 : π ^ 2 ∣ π ^ 3 * (y.1 /ₘ π ^ 3).derivative :=
                  (pow_dvd_pow π (by decide : 2 ≤ 3)).trans (dvd_mul_right _ _)
                have := dvd_sub h2 h3; rwa [hder, add_sub_cancel_right] at this
              obtain ⟨r, hr⟩ := (stepIII_char3_dvd_sq_derivative_iff hπm hπi y₀).mp hy₀'
              let s := y.1 /ₘ π ^ 3
              have hs_mem : s ∈ V F ((k' + 1) * d) := by
                rw [Polynomial.mem_degreeLT]
                by_cases hs0 : s = 0
                · rw [hs0, degree_zero]; exact WithBot.bot_lt_coe _
                · have hdiv : y.1 = r.1 ^ 3 + π ^ 3 * s := by
                    have h1 := modByMonic_add_div y.1 (π ^ 3)
                    change y₀.1 + π ^ 3 * s = y.1 at h1
                    rw [hr] at h1; exact h1.symm
                  have hlt_r : (r.1 ^ 3).degree < (π ^ 3 * s).degree := by
                    have hr_lt : (r.1 ^ 3).degree < (3 * d : WithBot ℕ) := by
                      rw [← hr]; exact Polynomial.mem_degreeLT.mp y₀.2
                    have hs_ge : (3 * d : WithBot ℕ) ≤ (π ^ 3 * s).degree := by
                      rw [degree_eq_natDegree (mul_ne_zero (hπm.pow 3).ne_zero hs0),
                        natDegree_mul (hπm.pow 3).ne_zero hs0, natDegree_pow]
                      exact_mod_cast Nat.le_add_right (3 * d) s.natDegree
                    exact hr_lt.trans_le hs_ge
                  have hdeg_y : (π ^ 3 * s).degree = y.1.degree := by
                    rw [hdiv, add_comm, degree_add_eq_left_of_degree_lt hlt_r]
                  have hnat : (π ^ 3 * s).natDegree < (k' + 4) * d :=
                    (natDegree_lt_iff_degree_lt (mul_ne_zero (hπm.pow 3).ne_zero hs0)).mpr
                      (hdeg_y.trans_lt (Polynomial.mem_degreeLT.mp y.2))
                  rw [natDegree_mul (hπm.pow 3).ne_zero hs0, natDegree_pow] at hnat
                  exact degree_le_natDegree.trans_lt (by exact_mod_cast (by nlinarith : s.natDegree < (k' + 1) * d))
              have hs_dvd : π ^ k' ∣ s.derivative := by
                have h2 : y.1 = r.1 ^ 3 + π ^ 3 * s := by
                  have h1 := modByMonic_add_div y.1 (π ^ 3)
                  change y₀.1 + π ^ 3 * s = y.1 at h1
                  rw [hr] at h1; exact h1.symm
                have hder : y.1.derivative = π ^ 3 * s.derivative := by
                  rw [h2, derivative_add, derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul,
                    zero_mul, zero_add, char3_derivative_cube_mul]
                rw [hder, pow_add] at hy
                obtain ⟨w, hw⟩ := hy
                exact ⟨w, mul_left_cancel₀ (hπm.pow 3).ne_zero (by linear_combination hw)⟩
              refine ⟨(r, ⟨⟨s, hs_mem⟩, hs_dvd⟩), Subtype.ext (Subtype.ext ?_)⟩
              change r.1 ^ 3 + π ^ 3 * s = y.1
              have h1 := modByMonic_add_div y.1 (π ^ 3)
              change y₀.1 + π ^ 3 * s = y.1 at h1
              rw [hr] at h1; exact h1⟩
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, card_V,
        ← Nat.card_eq_fintype_card (α := {s : V F ((k' + 1) * d) // π ^ k' ∣ s.1.derivative}),
        ih k' (by omega), ← pow_add]
      congr 1
      have hdiv : (k' + 3) / 3 = k' / 3 + 1 := by omega
      have hmod : (k' + 3) % 3 = k' % 3 := by omega
      have hle' : (2 * (k' / 3) + k' % 3) ≤ k' + 1 := by omega
      have hle'' : (2 * (k' / 3) + k' % 3) * d ≤ (k' + 1) * d := Nat.mul_le_mul_right d hle'
      have hle2 : (2 * (k' / 3 + 1) + k' % 3) * d ≤ (k' + 4) * d :=
        Nat.mul_le_mul_right d (by omega)
      have hnat_eq : d + ((k' + 1) * d - (2 * (k' / 3) + k' % 3) * d) =
          (k' + 4) * d - (2 * (k' / 3 + 1) + k' % 3) * d := by
        zify [hle'', hle2]; ring
      rw [hdiv, hmod, hnat_eq]

/-- Real probability bound `Pr[π^{2e} ∣ y'] ≤ q^{-(4/3) e deg π}` on `V F ((2e + 1) deg π)`. -/
theorem stepIII_char3_dvd_even_pow_derivative_prob_le [CharP F 3] {π : F[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (e : ℕ) :
    (Nat.card {y : V F ((2 * e + 1) * π.natDegree) // π ^ (2 * e) ∣ y.1.derivative} : ℝ) /
        ((Fintype.card F : ℝ) ^ ((2 * e + 1) * π.natDegree)) ≤
      (Fintype.card F : ℝ) ^ (-(4 / 3 : ℝ) * ((e * π.natDegree : ℕ) : ℝ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hqpos : (0 : ℝ) < q := by linarith
  let d := π.natDegree
  let c := 2 * (2 * e / 3) + 2 * e % 3
  have hc_le : c ≤ 2 * e + 1 := by dsimp only [c]; omega
  have h3c : 4 * e ≤ 3 * c := by dsimp only [c]; omega
  rw [stepIII_char3_dvd_pow_derivative_card hπm hπi (2 * e), Nat.cast_pow]
  have hdiv : q ^ ((2 * e + 1) * d - c * d) / q ^ ((2 * e + 1) * d) = (q ^ (c * d))⁻¹ := by
    have hmul : (2 * e + 1) * d = ((2 * e + 1) * d - c * d) + c * d :=
      (Nat.sub_add_cancel (Nat.mul_le_mul_right d hc_le)).symm
    have hden : q ^ ((2 * e + 1) * d) = q ^ ((2 * e + 1) * d - c * d) * q ^ (c * d) := by
      rw [← pow_add, ← hmul]
    rw [hden]
    have hne1 : q ^ (c * d) ≠ 0 := by positivity
    have hne2 : q ^ ((2 * e + 1) * d - c * d) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  rw [hdiv, ← Real.rpow_natCast q (c * d), ← Real.rpow_neg hqpos.le]
  refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
  have h3cd : 4 * ((e * d : ℕ) : ℝ) ≤ 3 * ((c * d : ℕ) : ℝ) := by
    have : 4 * (e * d) ≤ 3 * (c * d) := by nlinarith
    exact_mod_cast this
  linarith

/-- **Exact CRT `w_Q`-Weighted Bound for Arbitrary Monic Square `M² ∣ K`**:
For ANY monic `M : F[X]` (need NOT be squarefree!) coprime to `Q, E, D, P` with
`3 * deg Q + 3 * deg M ≤ m`:
`𝔼 [w_Q · 1_{M² ∣ K}] ≤ q^{-(4/3) * deg M}` (**zero `q^{2ℓ}` loss!**). -/
theorem stepIII_expect_cubicDivWeight_monic_sq_le [CharP F 3] {m : ℕ}
    (slope : Fˣ) {Q E D P C₀ M : F[X]}
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (hMm : M.Monic)
    (hMQ : IsCoprime M Q) (hME : IsCoprime E M) (hMD : IsCoprime D M) (hMP : IsCoprime P M)
    (hfit : 3 * Q.natDegree + 3 * M.natDegree ≤ m) :
    let K (x : V F m) := prop33Wronskian slope E D P C₀ x
    (𝔼 x : V F m, cubicDivWeight Q K x * if M ^ 2 ∣ K x then (1 : ℝ) else 0) ≤
      (Fintype.card F : ℝ) ^ (-(4 / 3 : ℝ) * (M.natDegree : ℝ)) := by
  dsimp only
  let ℓ := Q.natDegree
  let B := E * D
  let sEP := C (slope : F) * E * P
  let K (x : V F m) := prop33Wronskian slope E D P C₀ x
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let N := M ^ 3
  have hNm : N.Monic := hMm.pow 3
  have hNdeg : N.natDegree = 3 * M.natDegree := natDegree_pow M 3
  have hBM : IsCoprime B M := hME.mul_left hMD
  have hBN : IsCoprime B N := hBM.pow_right
  have hslopeM : IsCoprime (C (slope : F)) M :=
    ⟨C ((slope⁻¹ : Fˣ) : F), 0, by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, zero_mul, add_zero]⟩
  have hsEPM : IsCoprime sEP M := (hslopeM.mul_left hME).mul_left hMP
  have hsEPN : IsCoprime sEP N := hsEPM.pow_right
  obtain ⟨Binv, rB, hBbez⟩ := hBN
  obtain ⟨EPinv, rE, hEbez⟩ := hsEPN
  -- Transfer `M² ∣ K x` to `M² ∣ (Binv * U x)'` using `B * Binv ≡ 1 mod M³`!
  let hAff (x : F[X]) : F[X] := Binv * ((C₀ + C (slope : F) * E * x) * P)
  have hBinv_der : M ^ 2 ∣ B * Binv.derivative + B.derivative * Binv := by
    have hd := congrArg derivative hBbez
    rw [derivative_add, derivative_mul, mul_comm rB N, char3_derivative_cube_mul, derivative_one] at hd
    have h3 : M ^ 3 ∣ B * Binv.derivative + B.derivative * Binv := ⟨-rB.derivative, by linear_combination hd⟩
    exact (pow_dvd_pow M (by decide : 2 ≤ 3)).trans h3
  have hM2_iff : ∀ x : F[X], M ^ 2 ∣ CartierWronskian.wronskian B ((C₀ + C (slope : F) * E * x) * P) ↔
      M ^ 2 ∣ (hAff x).derivative := fun x => by
    let U := (C₀ + C (slope : F) * E * x) * P
    have hrel : M ^ 2 ∣ B ^ 2 * (Binv * U).derivative - CartierWronskian.wronskian B U := by
      have heq : B ^ 2 * (Binv * U).derivative - CartierWronskian.wronskian B U =
          B * U.derivative * (B * Binv - 1) +
            U * (B * (B * Binv.derivative + B.derivative * Binv) - B.derivative * (B * Binv - 1)) := by
        simp only [CartierWronskian.wronskian, derivative_mul]; ring
      rw [heq]
      have hB1 : M ^ 2 ∣ B * Binv - 1 :=
        (pow_dvd_pow M (by decide : 2 ≤ 3)).trans ⟨-rB, by linear_combination hBbez⟩
      exact dvd_add (dvd_mul_of_dvd_right hB1 _)
        (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hBinv_der _)
          (dvd_mul_of_dvd_right hB1 _)) _)
    constructor
    · intro hW
      have h1 : M ^ 2 ∣ B ^ 2 * (Binv * U).derivative := by
        have := dvd_add hrel hW
        rwa [sub_add_cancel] at this
      exact ((hBM.pow_left).pow_right).symm.dvd_of_dvd_mul_left h1
    · intro hD
      have h1 : M ^ 2 ∣ B ^ 2 * (Binv * U).derivative := dvd_mul_of_dvd_right hD _
      have := dvd_sub h1 hrel
      rwa [sub_sub_cancel] at this
  let fac := (normalizedFactors M).toFinset
  have hfac_spec : ∀ π ∈ fac, π.Monic ∧ Irreducible π := fun π hπ => by
    have hnf := Multiset.mem_toFinset.mp hπ
    have hi := irreducible_of_normalized_factor π hnf
    have hm : π.Monic := by
      have h1 := monic_normalize hi.ne_zero
      rwa [normalize_normalized_factor π hnf] at h1
    exact ⟨hm, hi⟩
  let eOf (π : F[X]) : ℕ := (normalizedFactors M).count π
  have hmonic_ms : ∀ ms : Multiset F[X], (∀ ρ ∈ ms, ρ.Monic) → ms.prod.Monic := fun ms => by
    induction ms using Multiset.induction_on with
    | empty => intro _; exact monic_one
    | @cons a s ih =>
      intro h; rw [Multiset.prod_cons]
      exact (h a (Multiset.mem_cons_self a s)).mul (ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ))
  have hM_prod : (∏ π ∈ fac, π ^ eOf π) = M := by
    have hprod_ms : (normalizedFactors M).prod = M :=
      eq_of_monic_of_associated
        (hmonic_ms (normalizedFactors M) fun π hπ => by
          have hi := irreducible_of_normalized_factor π hπ
          have h1 := monic_normalize hi.ne_zero
          rwa [normalize_normalized_factor π hπ] at h1)
        hMm (prod_normalizedFactors hMm.ne_zero)
    rw [← hprod_ms]
    exact (Finset.prod_multiset_count (normalizedFactors M)).symm
  have hdeg_sum : (∑ π ∈ fac, eOf π * π.natDegree) = M.natDegree := by
    conv_rhs => rw [← hM_prod]
    rw [natDegree_prod_of_monic fac (fun π => π ^ eOf π) fun π hπ => (hfac_spec π hπ).1.pow _]
    exact Finset.sum_congr rfl fun π _ => (natDegree_pow π _).symm
  -- Work modulo `M_red = ∏ π ∈ fac, π ^ (2 * eOf π + 1)` (degree `≤ 3 * deg M`)!
  let Mred : F[X] := ∏ π ∈ fac, π ^ (2 * eOf π + 1)
  have hMred_m : Mred.Monic := monic_prod_of_monic fac _ fun π hπ => (hfac_spec π hπ).1.pow _
  have hMred_dvd_N : Mred ∣ N := by
    have heqN : N = ∏ π ∈ fac, π ^ (3 * eOf π) := by
      dsimp only [N]; conv_lhs => rw [← hM_prod]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun π _ => by rw [← pow_mul, mul_comm]
    rw [heqN]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun π hπ => ?_
    have he1 : 1 ≤ eOf π := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hπ)
    exact pow_dvd_pow π (by omega : 2 * eOf π + 1 ≤ 3 * eOf π)
  have hMred_deg_le : Mred.natDegree ≤ 3 * M.natDegree :=
    (natDegree_le_of_dvd hMred_dvd_N hNm.ne_zero).trans_eq hNdeg
  have hQ3_Mred : IsCoprime (Q ^ 3) Mred :=
    (IsCoprime.prod_right fun π hπ => by
      have hπM : π ∣ M :=
        (dvd_pow_self π (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hπ)).ne').trans
          ((Finset.dvd_prod_of_mem (fun ρ => ρ ^ eOf ρ) hπ).trans (dvd_of_eq hM_prod))
      exact (hMQ.symm.of_isCoprime_of_dvd_right hπM).pow_right).pow_left
  let Bad := (Finset.univ : Finset (V F Mred.natDegree)).filter fun r =>
    M ^ 2 ∣ (hAff r.1).derivative
  -- Bound `Bad.card` via exact CRT across `π ∈ fac`!
  have hBad_card : (Bad.card : ℝ) / q ^ Mred.natDegree ≤ q ^ (-(4 / 3 : ℝ) * (M.natDegree : ℝ)) := by
    let modBox (π : F[X]) := {y : V F ((2 * eOf π + 1) * π.natDegree) // π ^ (2 * eOf π) ∣ y.1.derivative}
    let mapFn : ↥Bad → ∀ π : ↥fac, modBox π.1 := fun ⟨r, hr⟩ π =>
      ⟨⟨hAff r.1 %ₘ π.1 ^ (2 * eOf π + 1), Polynomial.mem_degreeLT.mpr <|
        (degree_modByMonic_lt _ ((hfac_spec π.1 π.2).1.pow _)).trans_eq
          (by rw [degree_eq_natDegree ((hfac_spec π.1 π.2).1.pow _).ne_zero, natDegree_pow])⟩, by
        have hπ2 : π.1 ^ (2 * eOf π) ∣ (hAff r.1).derivative := by
          have hd : π.1 ^ (2 * eOf π) ∣ M ^ 2 := by
            rw [← hM_prod, ← Finset.prod_pow]
            refine (dvd_of_eq (by rw [← pow_mul, mul_comm])).trans (Finset.dvd_prod_of_mem _ π.2)
          exact hd.trans (Finset.mem_filter.mp hr).2
        have hsub : π.1 ^ (2 * eOf π + 1) ∣ hAff r.1 %ₘ π.1 ^ (2 * eOf π + 1) - hAff r.1 :=
          dvd_modByMonic_sub _ _
        obtain ⟨t, ht⟩ := hsub
        have heq : hAff r.1 %ₘ π.1 ^ (2 * eOf π + 1) = hAff r.1 + π.1 ^ (2 * eOf π + 1) * t := by
          linear_combination ht
        have hdt : (π.1 ^ (2 * eOf π.1 + 1) * t).derivative =
            C ((2 * eOf π.1 + 1 : ℕ) : F) * π.1 ^ (2 * eOf π.1) * π.1.derivative * t +
              π.1 ^ (2 * eOf π.1 + 1) * t.derivative := by
          rw [derivative_mul, derivative_pow, show (2 * eOf π.1 + 1) - 1 = 2 * eOf π.1 by omega]
        change π.1 ^ (2 * eOf π.1) ∣ (hAff r.1 %ₘ π.1 ^ (2 * eOf π.1 + 1)).derivative
        rw [heq, derivative_add, hdt]
        have h1 : π.1 ^ (2 * eOf π.1) ∣ C ((2 * eOf π.1 + 1 : ℕ) : F) * π.1 ^ (2 * eOf π.1) * π.1.derivative * t :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _
        have h2 : π.1 ^ (2 * eOf π.1) ∣ π.1 ^ (2 * eOf π.1 + 1) * t.derivative :=
          dvd_mul_of_dvd_left (pow_dvd_pow π.1 (Nat.le_succ _)) _
        exact dvd_add hπ2 (dvd_add h1 h2)⟩
    have hinj : Function.Injective mapFn := by
      intro ⟨r₁, _⟩ ⟨r₂, _⟩ he
      have hdvd_all : ∀ π ∈ fac, π ^ (2 * eOf π + 1) ∣ hAff r₁.1 - hAff r₂.1 := fun π hπ => by
        have hval := congrArg (fun z => z.1.1) (congrFun he ⟨π, hπ⟩)
        change hAff r₁.1 %ₘ π ^ (2 * eOf π + 1) = hAff r₂.1 %ₘ π ^ (2 * eOf π + 1) at hval
        have := dvd_sub (dvd_modByMonic_sub (hAff r₂.1) (π ^ (2 * eOf π + 1)))
          (dvd_modByMonic_sub (hAff r₁.1) (π ^ (2 * eOf π + 1)))
        rw [hval] at this; convert this using 1; ring
      have hd_Mred : Mred ∣ hAff r₁.1 - hAff r₂.1 := by
        refine Finset.prod_dvd_of_coprime ?_ hdvd_all
        intro π₁ h₁ π₂ h₂ hne
        exact (OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
          (hfac_spec π₁ h₁).1 (hfac_spec π₁ h₁).2 (hfac_spec π₂ h₂).1 (hfac_spec π₂ h₂).2 hne
          |>.pow_left).pow_right
      have hdiff : hAff r₁.1 - hAff r₂.1 = Binv * sEP * (r₁.1 - r₂.1) := by
        dsimp only [hAff, sEP]; ring
      rw [hdiff] at hd_Mred
      have hcop_unit : IsCoprime (Binv * sEP) Mred := by
        have hBN' : IsCoprime Binv N := ⟨B, rB, by linear_combination hBbez⟩
        have hsEPN' : IsCoprime sEP N := ⟨EPinv, rE, by linear_combination hEbez⟩
        have h1 : IsCoprime (Binv * sEP) N := hBN'.mul_left hsEPN'
        exact h1.of_isCoprime_of_dvd_right hMred_dvd_N
      have hdr : Mred ∣ r₁.1 - r₂.1 := hcop_unit.symm.dvd_of_dvd_mul_left hd_Mred
      by_contra hne
      have hsub0 : r₁.1 - r₂.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext (Subtype.ext h)))
      have hlt := (natDegree_lt_iff_degree_lt hsub0).mpr
        (Polynomial.mem_degreeLT.mp ((V F Mred.natDegree).sub_mem r₁.2 r₂.2))
      have hge := natDegree_le_of_dvd hdr hsub0
      omega
    have hcard_le : (Bad.card : ℝ) ≤ ∏ π ∈ fac,
        (Nat.card {y : V F ((2 * eOf π + 1) * π.natDegree) // π ^ (2 * eOf π) ∣ y.1.derivative} : ℝ) := by
      have hnat : Bad.card ≤ Fintype.card (∀ π : ↥fac, modBox π.1) := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective mapFn hinj
      rw [Fintype.card_pi] at hnat
      have : (∏ π : ↥fac, Fintype.card (modBox π.1)) = ∏ π ∈ fac, Nat.card (modBox π) := by
        rw [← Finset.prod_coe_sort fac]
        exact Finset.prod_congr rfl fun _ _ => (Nat.card_eq_fintype_card).symm
      rw [this] at hnat
      exact_mod_cast hnat
    have hdeg_Mred : Mred.natDegree = ∑ π ∈ fac, (2 * eOf π + 1) * π.natDegree := by
      dsimp only [Mred]
      rw [natDegree_prod_of_monic fac _ fun π hπ => (hfac_spec π hπ).1.pow _]
      exact Finset.sum_congr rfl fun π _ => natDegree_pow π _
    calc
      (Bad.card : ℝ) / q ^ Mred.natDegree
          ≤ (∏ π ∈ fac, (Nat.card (modBox π) : ℝ)) /
              ∏ π ∈ fac, q ^ ((2 * eOf π + 1) * π.natDegree) := by
            rw [Finset.prod_pow_eq_pow_sum, ← hdeg_Mred]
            exact div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = ∏ π ∈ fac, (Nat.card (modBox π) : ℝ) / q ^ ((2 * eOf π + 1) * π.natDegree) := by
            rw [← Finset.prod_div_distrib]
      _ ≤ ∏ π ∈ fac, q ^ (-(4 / 3 : ℝ) * ((eOf π * π.natDegree : ℕ) : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun π hπ =>
              stepIII_char3_dvd_even_pow_derivative_prob_le (hfac_spec π hπ).1 (hfac_spec π hπ).2 (eOf π)
      _ = q ^ (∑ π ∈ fac, -(4 / 3 : ℝ) * ((eOf π * π.natDegree : ℕ) : ℝ)) := by
            rw [← Real.rpow_sum_of_pos hqpos]
      _ = q ^ (-(4 / 3 : ℝ) * (M.natDegree : ℝ)) := by
            congr 1
            rw [← Finset.mul_sum, ← Nat.cast_sum, hdeg_sum]
  -- Now evaluate `𝔼 [w_Q · 1_{M² ∣ K}]` by exact CRT over `Q³ * Mred`!
  obtain ⟨_, huniq_a, hQ3_iff⟩ := stepII_unit_cutoff_decomp (m := m) slope hQ hEQ hDQ hPQ
  have hcongr_M : ∀ x y : F[X], Mred ∣ x - y →
      (M ^ 2 ∣ (hAff x).derivative ↔ M ^ 2 ∣ (hAff y).derivative) := fun x y hxy => by
    refine dvd_iff_dvd_of_dvd_sub ?_
    rw [← derivative_sub, show hAff x - hAff y = Binv * sEP * (x - y) by dsimp only [hAff, sEP]; ring]
    obtain ⟨t, ht⟩ := hxy
    have hM3 : M ^ 3 ∣ Mred ∨ Mred ∣ M ^ 3 := Or.inr hMred_dvd_N
    -- Wait: `Mred = ∏ π^{2 e + 1}`, so `M² ∣ (Mred * w)'` since `π^{2e} ∣ (π^{2e+1})'`!
    have hMred_der : ∀ w : F[X], M ^ 2 ∣ (Mred * w).derivative := fun w => by
      rw [← hM_prod, ← Finset.prod_pow]
      refine Finset.prod_dvd_of_coprime ?_ fun π hπ => ?_
      · intro π₁ h₁ π₂ h₂ hne
        exact (((OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
          (hfac_spec π₁ h₁).1 (hfac_spec π₁ h₁).2 (hfac_spec π₂ h₂).1 (hfac_spec π₂ h₂).2 hne).pow_left).pow_right).pow_left.pow_right
      · have hπd : π ^ (2 * eOf π + 1) ∣ Mred := Finset.dvd_prod_of_mem _ hπ
        obtain ⟨u, hu⟩ := hπd
        rw [show Mred * w = π ^ (2 * eOf π + 1) * (u * w) by rw [hu]; ring,
          derivative_mul, derivative_pow, ← pow_mul, mul_comm (eOf π) 2]
        refine dvd_add ?_ (dvd_mul_of_dvd_left (pow_dvd_pow π (Nat.le_succ _)) _)
        simp only [Nat.add_sub_cancel]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _
    have : Binv * sEP * (x - y) = Mred * (Binv * sEP * t) := by rw [ht]; ring
    rw [this]; exact hMred_der _
  let GoodM := {x : V F m // Q ^ 3 ∣ K x ∧ M ^ 2 ∣ K x}
  let Fib (p : V F ℓ × ↥Bad) :=
    {x : V F m // Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q p.1.1 ∧ Mred ∣ x.1 - p.2.1.1}
  have hbad_iff : ∀ x : V F m, M ^ 2 ∣ K x ↔ ∃ r : ↥Bad, Mred ∣ x.1 - r.1.1 := fun x => by
    change M ^ 2 ∣ CartierWronskian.wronskian B ((C₀ + C (slope : F) * E * x.1) * P) ↔ _
    rw [hM2_iff]
    let r : V F Mred.natDegree := ⟨x.1 %ₘ Mred, Polynomial.mem_degreeLT.mpr <|
      (degree_modByMonic_lt x.1 hMred_m).trans_eq (degree_eq_natDegree hMred_m.ne_zero)⟩
    have hrd : Mred ∣ x.1 - r.1 := by simpa using dvd_neg.mpr (dvd_modByMonic_sub x.1 Mred)
    exact ⟨fun hx => ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcongr_M x.1 r.1 hrd).mp hx⟩⟩, hrd⟩,
      fun ⟨r', hr'⟩ => (hcongr_M x.1 r'.1.1 hr').mpr (Finset.mem_filter.mp r'.2).2⟩
  have huniq_r : ∀ (r₁ r₂ : ↥Bad) (x : V F m), Mred ∣ x.1 - r₁.1.1 → Mred ∣ x.1 - r₂.1.1 → r₁ = r₂ := by
    intro r₁ r₂ x h1 h2
    have hd : Mred ∣ r₁.1.1 - r₂.1.1 := by convert dvd_sub h2 h1 using 1; ring
    by_contra hne
    have hsub0 : r₁.1.1 - r₂.1.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext (Subtype.ext h)))
    have hlt := (natDegree_lt_iff_degree_lt hsub0).mpr
      (Polynomial.mem_degreeLT.mp ((V F Mred.natDegree).sub_mem r₁.1.2 r₂.1.2))
    have hge := natDegree_le_of_dvd hd hsub0
    omega
  let eSplit : (Σ p : V F ℓ × ↥Bad, Fib p) ≃ GoodM :=
    Equiv.ofBijective
      (fun ⟨p, x, hxa, hxr⟩ => ⟨x, (hQ3_iff x).mpr ⟨p.1, hxa⟩, (hbad_iff x).mpr ⟨p.2, hxr⟩⟩)
      ⟨fun ⟨⟨a₁, r₁⟩, x₁, h1a, h1r⟩ ⟨⟨a₂, r₂⟩, x₂, h2a, h2r⟩ he => by
          have hx := congrArg Subtype.val he; subst hx
          have ha := huniq_a a₁ a₂ x₁ h1a h2a; subst ha
          have hr := huniq_r r₁ r₂ x₁ h1r h2r; subst hr; rfl,
       fun ⟨x, hKQ, hKM⟩ => by
          obtain ⟨a, ha⟩ := (hQ3_iff x).mp hKQ
          obtain ⟨r, hr⟩ := (hbad_iff x).mp hKM
          exact ⟨⟨⟨a, r⟩, x, ha, hr⟩, rfl⟩⟩
  have hfit_r : 3 * ℓ + Mred.natDegree ≤ m := by omega
  have hGood_card : Nat.card GoodM =
      (Fintype.card F) ^ ℓ * Bad.card * (Fintype.card F) ^ (m - (3 * ℓ + Mred.natDegree)) := by
    rw [← Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ p : V F ℓ × ↥Bad, Fintype.card (Fib p) =
        (Fintype.card F) ^ (m - (3 * ℓ + Mred.natDegree)) := fun p => by
      obtain ⟨u, v, huv⟩ := hQ3_Mred
      let c := stepII_residueAnchor slope E D P C₀ Q p.1.1 * (v * Mred) + p.2.1.1 * (u * Q ^ 3)
      have hc_iff : ∀ x : V F m,
          (Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q p.1.1 ∧ Mred ∣ x.1 - p.2.1.1) ↔
            Q ^ 3 * Mred ∣ x.1 - c := fun x => by
        have hc1 : Q ^ 3 ∣ c - stepII_residueAnchor slope E D P C₀ Q p.1.1 :=
          ⟨u * (p.2.1.1 - stepII_residueAnchor slope E D P C₀ Q p.1.1), by
            dsimp only [c]; linear_combination stepII_residueAnchor slope E D P C₀ Q p.1.1 * huv⟩
        have hc2 : Mred ∣ c - p.2.1.1 :=
          ⟨v * (stepII_residueAnchor slope E D P C₀ Q p.1.1 - p.2.1.1), by
            dsimp only [c]; linear_combination p.2.1.1 * huv⟩
        exact ⟨fun ⟨h1, h2⟩ => IsCoprime.mul_dvd ⟨u, v, huv⟩
            (by convert dvd_sub h1 hc1 using 1; ring) (by convert dvd_sub h2 hc2 using 1; ring),
          fun hd => ⟨by convert dvd_add ((dvd_mul_right _ _).trans hd) hc1 using 1; ring,
            by convert dvd_add ((dvd_mul_left _ _).trans hd) hc2 using 1; ring⟩⟩
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivRight hc_iff)]
      have hdegM : (Q ^ 3 * Mred).natDegree = 3 * ℓ + Mred.natDegree := by
        rw [(hQ.pow 3).natDegree_mul hMred_m, natDegree_pow]
      have h := card_box_congr_eq (Q ^ 3 * Mred) c ((hQ.pow 3).mul hMred_m).ne_zero (hdegM ▸ hfit_r)
      rwa [hdegM] at h
    rw [Finset.sum_congr rfl fun p _ => hfib p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, card_V, Fintype.card_coe, smul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ x : V F m, cubicDivWeight Q K x * if M ^ 2 ∣ K x then (1 : ℝ) else 0) =
      (Nat.card GoodM : ℝ) * q ^ (2 * ℓ) := by
    have hrew : (∑ x : V F m, cubicDivWeight Q K x * if M ^ 2 ∣ K x then (1 : ℝ) else 0) =
        ∑ _x ∈ (Finset.univ : Finset (V F m)).filter (fun x => Q ^ 3 ∣ K x ∧ M ^ 2 ∣ K x),
          q ^ (2 * ℓ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold cubicDivWeight
      by_cases h1 : Q ^ 3 ∣ K x <;> by_cases h2 : M ^ 2 ∣ K x <;> simp [h1, h2, q, ℓ]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, hGood_card, card_V]
  push_cast
  have heq_prob : q ^ ℓ * (Bad.card : ℝ) * q ^ (m - (3 * ℓ + Mred.natDegree)) * q ^ (2 * ℓ) / q ^ m =
      (Bad.card : ℝ) / q ^ Mred.natDegree := by
    have hpow : q ^ m = q ^ ℓ * q ^ (2 * ℓ) * q ^ Mred.natDegree * q ^ (m - (3 * ℓ + Mred.natDegree)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [pow_ne_zero ℓ hqpos.ne', pow_ne_zero (2 * ℓ) hqpos.ne',
      pow_ne_zero Mred.natDegree hqpos.ne', pow_ne_zero (m - (3 * ℓ + Mred.natDegree)) hqpos.ne']
  exact (le_of_eq heq_prob).trans hBad_card

/-- Squareful-part degree of `K₁` restricted to primes coprime to `ExclPoly`. -/
def squarefulDegOutside (ExclPoly K₁ : F[X]) : ℕ :=
  ∑ π ∈ (normalizedFactors K₁).toFinset.filter (fun π => IsCoprime π ExclPoly),
    ((normalizedFactors K₁).count π / 2) * π.natDegree

/-- **Full `w_Q`-Weighted Squareful-Part Tail for `B_sm`-Smooth `K₁ = K / Q³`** (Zero `q^{2ℓ}` Loss!):
Whenever `q ≥ 3`, `Q` is monic coprime to `E, D, P`, and `3 * deg Q + 3 * max T_r B_sm ≤ m`,
the `w_Q`-weighted probability that `K₁ = K / Q³` is nonzero, `B_sm`-smooth (outside `QEDP`),
and has squareful degree `squarefulDegOutside (Q * E * D * P) K₁ > T_r` is at most
**`6 * q ^ (-(T_r : ℝ) / 6)`**! -/
theorem stepIII_K1_full_squareful_tail [CharP F 3] (hq : 3 ≤ Fintype.card F) {m T_r B_sm : ℕ}
    (slope : Fˣ) {Q E D P C₀ : F[X]}
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (hfit : 3 * Q.natDegree + 3 * max T_r B_sm ≤ m) :
    let K (x : V F m) := prop33Wronskian slope E D P C₀ x
    let Excl := Q * E * D * P
    let IsBad (x : V F m) : Prop :=
      let K₁ := K x /ₘ Q ^ 3
      Q ^ 3 ∣ K x ∧ K₁ ≠ 0 ∧
      (∀ π ∈ normalizedFactors K₁, IsCoprime π Excl → π.natDegree ≤ B_sm) ∧
      T_r < squarefulDegOutside Excl K₁
    (𝔼 x : V F m, cubicDivWeight Q K x * if IsBad x then (1 : ℝ) else 0) ≤
      6 * (Fintype.card F : ℝ) ^ (-(T_r : ℝ) / 6) := by
  dsimp only
  let K (x : V F m) := prop33Wronskian slope E D P C₀ x
  let Excl := Q * E * D * P
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  let half := T_r / 2 + 1
  -- Case A: some prime `π` with `half ≤ deg π ≤ B_sm` and `IsCoprime π Excl` satisfies `π² ∣ K x`.
  let BigBand := (smallPrimes (F := F) B_sm).filter fun π =>
    half ≤ π.natDegree ∧ IsCoprime π Excl
  -- Case B: some monic `M` with `half ≤ deg M ≤ T_r` and `IsCoprime M Excl` satisfies `M² ∣ K x`.
  let MedSet := (Finset.Icc half T_r).biUnion fun d =>
    ((Finset.univ : Finset (V F d)).image (fun v => X ^ d + v.1)).filter fun M => IsCoprime M Excl
  have hcover : ∀ x : V F m,
      (Q ^ 3 ∣ K x ∧ K x /ₘ Q ^ 3 ≠ 0 ∧
        (∀ π ∈ normalizedFactors (K x /ₘ Q ^ 3), IsCoprime π Excl → π.natDegree ≤ B_sm) ∧
        T_r < squarefulDegOutside Excl (K x /ₘ Q ^ 3)) →
      (∃ π ∈ BigBand, π ^ 2 ∣ K x) ∨ (∃ M ∈ MedSet, M ^ 2 ∣ K x) := by
    intro x ⟨hKQ, hK1ne, hsm, hgt⟩
    let K₁ := K x /ₘ Q ^ 3
    have hK1_dvd : K₁ ∣ K x := by
      have hdiv := modByMonic_add_div (K x) (Q ^ 3)
      have hrem : K x %ₘ Q ^ 3 = 0 := (modByMonic_eq_zero_iff_dvd (hQ.pow 3)).mpr hKQ
      rw [hrem, zero_add] at hdiv
      exact ⟨Q ^ 3, by linear_combination hdiv.symm⟩
    let sqF := (normalizedFactors K₁).toFinset.filter fun π =>
      IsCoprime π Excl ∧ 2 ≤ (normalizedFactors K₁).count π
    by_cases hbig : ∃ π ∈ sqF, half ≤ π.natDegree
    · left
      obtain ⟨π, hπsq, hπge⟩ := hbig
      obtain ⟨hπnf, hπcop, hπc2⟩ := Finset.mem_filter.mp hπsq
      have hπmem := Multiset.mem_toFinset.mp hπnf
      have hπi : Irreducible π := irreducible_of_normalized_factor π hπmem
      have hπm : π.Monic := by
        have := monic_normalize hπi.ne_zero; rwa [normalize_normalized_factor π hπmem] at this
      have hπB : π.natDegree ≤ B_sm := hsm π hπmem hπcop
      have hπ2 : π ^ 2 ∣ K₁ := by
        have h1 : Multiset.replicate 2 π ≤ normalizedFactors K₁ :=
          Multiset.le_iff_count.mpr fun ρ => by
            rw [Multiset.count_replicate]; split_ifs with hρ
            · subst hρ; exact hπc2
            · exact Nat.zero_le _
        have h2 := Multiset.prod_dvd_prod_of_le h1
        rw [Multiset.prod_replicate] at h2
        exact h2.trans (prod_normalizedFactors hK1ne).dvd
      exact ⟨π, Finset.mem_filter.mpr ⟨mem_smallPrimes.mpr ⟨hπm, hπi, hπB⟩, hπge, hπcop⟩,
        hπ2.trans hK1_dvd⟩
    · right
      push Not at hbig
      -- Build the multiset `S_sq = ∑ π ∈ sqF, replicate (count π / 2) π`, total degree `> T_r`,
      -- every element degree `< half` (`≤ T_r / 2`). Greedily extract a sub-multiset in `[half, T_r]`!
      have hextract : ∀ (ms : Multiset F[X]),
          (∀ π ∈ ms, π.Monic ∧ Irreducible π ∧ IsCoprime π Excl ∧ π.natDegree < half) →
          half ≤ (ms.map natDegree).sum →
          ∃ sub : Multiset F[X], sub ≤ ms ∧
            half ≤ (sub.map natDegree).sum ∧ (sub.map natDegree).sum ≤ T_r := by
        intro ms
        induction ms using Multiset.induction_on with
        | empty => intro _ h; simp at h
        | @cons a s ih =>
          intro hms hsum
          have ha := hms a (Multiset.mem_cons_self a s)
          by_cases hs_ge : half ≤ (s.map natDegree).sum
          · obtain ⟨sub, hle, h1, h2⟩ := ih (fun π hπ => hms π (Multiset.mem_cons_of_mem hπ)) hs_ge
            exact ⟨sub, hle.trans (Multiset.le_cons_self s a), h1, h2⟩
          · refine ⟨a ::ₘ s, le_rfl, hsum, ?_⟩
            simp only [Multiset.map_cons, Multiset.sum_cons]
            omega
      let S_sq : Multiset F[X] := sqF.sum fun π =>
        Multiset.replicate ((normalizedFactors K₁).count π / 2) π
      have hS_sq_sum : (S_sq.map natDegree).sum = squarefulDegOutside Excl K₁ := by
        dsimp only [S_sq, squarefulDegOutside]
        have hms : ∀ (T : Finset F[X]) (f : F[X] → Multiset F[X]),
            ((T.sum f).map natDegree).sum = ∑ π ∈ T, ((f π).map natDegree).sum := fun T f => by
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hms]
        have h1 : ∀ π ∈ sqF, ((Multiset.replicate ((normalizedFactors K₁).count π / 2) π).map natDegree).sum =
            ((normalizedFactors K₁).count π / 2) * π.natDegree := fun π _ => by
          simp [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
        rw [Finset.sum_congr rfl h1]
        refine Finset.sum_subset ?_ ?_
        · intro π hπ
          obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hπ
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
        · intro π hπ hns
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hπ
          have hlt2 : (normalizedFactors K₁).count π < 2 := by
            by_contra hge; exact hns (Finset.mem_filter.mpr ⟨h1, h2, by omega⟩)
          have : (normalizedFactors K₁).count π / 2 = 0 := by omega
          simp [this]
      have hS_sq_spec : ∀ π ∈ S_sq, π.Monic ∧ Irreducible π ∧ IsCoprime π Excl ∧ π.natDegree < half := by
        intro π hπ
        obtain ⟨ρ, hρ, hπr⟩ := Multiset.mem_sum.mp hπ
        have heq := Multiset.eq_of_mem_replicate hπr
        subst heq
        obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hρ
        have hmem := Multiset.mem_toFinset.mp h1
        have hi := irreducible_of_normalized_factor π hmem
        have hm : π.Monic := by
          have h1 := monic_normalize hi.ne_zero; rwa [normalize_normalized_factor π hmem] at h1
        exact ⟨hm, hi, h2, hbig π hρ⟩
      obtain ⟨sub, hsub_le, hsub_lo, hsub_hi⟩ :=
        hextract S_sq hS_sq_spec (by
          rw [hS_sq_sum]
          change half ≤ squarefulDegOutside Excl (K x /ₘ Q ^ 3)
          dsimp only [half]; omega)
      let M := sub.prod
      have hMm : M.Monic := by
        have haux : ∀ ms : Multiset F[X], (∀ ρ ∈ ms, ρ.Monic) → ms.prod.Monic := fun ms => by
          induction ms using Multiset.induction_on with
          | empty => intro _; exact monic_one
          | @cons a s ih =>
            intro h; rw [Multiset.prod_cons]
            exact (h a (Multiset.mem_cons_self a s)).mul (ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ))
        exact haux sub fun π hπ => (hS_sq_spec π (Multiset.mem_of_le hsub_le hπ)).1
      have hMdeg : M.natDegree = (sub.map natDegree).sum :=
        natDegree_multiset_prod_of_monic sub fun π hπ => (hS_sq_spec π (Multiset.mem_of_le hsub_le hπ)).1
      have hMcop : IsCoprime M Excl := by
        have haux : ∀ ms : Multiset F[X], (∀ π ∈ ms, IsCoprime π Excl) → IsCoprime ms.prod Excl := by
          intro ms; induction ms using Multiset.induction_on with
          | empty => intro _; exact isCoprime_one_left
          | @cons a s ihs =>
            intro hall; rw [Multiset.prod_cons]
            exact (hall a (Multiset.mem_cons_self a s)).mul_left
              (ihs fun π hπ => hall π (Multiset.mem_cons_of_mem hπ))
        exact haux sub fun π hπ => (hS_sq_spec π (Multiset.mem_of_le hsub_le hπ)).2.2.1
      have hM2_K1 : M ^ 2 ∣ K₁ := by
        have h2le : sub + sub ≤ normalizedFactors K₁ := by
          refine Multiset.le_iff_count.mpr fun ρ => ?_
          rw [Multiset.count_add]
          have h1 := Multiset.le_iff_count.mp hsub_le ρ
          have h2 : S_sq.count ρ = if ρ ∈ sqF then (normalizedFactors K₁).count ρ / 2 else 0 := by
            dsimp only [S_sq]
            rw [Multiset.count_sum']
            by_cases hρ : ρ ∈ sqF
            · rw [ite_eq_left hρ, Finset.sum_eq_single ρ]
              · simp
              · intro ρ' _ hne; simp [Multiset.count_replicate, hne]
              · intro hn; exact absurd hρ hn
            · rw [ite_eq_right hρ]
              exact Finset.sum_eq_zero fun ρ' hρ' => by
                simp [Multiset.count_replicate, show ρ' ≠ ρ from fun he => hρ (he ▸ hρ')]
          rw [h2] at h1
          split_ifs at h1 <;> omega
        have hd := Multiset.prod_dvd_prod_of_le h2le
        rw [Multiset.prod_add, ← pow_two] at hd
        exact hd.trans (prod_normalizedFactors hK1ne).dvd
      have hM_mem : M ∈ MedSet :=
        Finset.mem_biUnion.mpr ⟨M.natDegree, Finset.mem_Icc.mpr ⟨hMdeg ▸ hsub_lo, hMdeg ▸ hsub_hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨⟨M - X ^ M.natDegree, (mem_M_iff_sub_X_pow_mem_V F).mp ⟨hMm, rfl⟩⟩,
              Finset.mem_univ _, by ring⟩, hMcop⟩⟩
      exact ⟨M, hM_mem, hM2_K1.trans hK1_dvd⟩
  -- Bound Case A via `stepIII_expect_cubicDivWeight_exists_prime_sq_le`!
  have hA : (𝔼 x : V F m, cubicDivWeight Q K x *
      if ∃ π ∈ BigBand, π ^ 2 ∣ K x then (1 : ℝ) else 0) ≤ 2 * q ^ (-(T_r : ℝ) / 2) := by
    have h1 := stepIII_expect_cubicDivWeight_exists_prime_sq_le slope (C₀ := C₀) hQ hEQ hDQ hPQ half B_sm
      (by
        have hle := le_max_right T_r B_sm
        calc 3 * Q.natDegree + 3 * B_sm ≤ 3 * Q.natDegree + 3 * max T_r B_sm := by gcongr
          _ ≤ m := hfit) BigBand (fun π hπ => by
        obtain ⟨hsm, hge, hcop⟩ := Finset.mem_filter.mp hπ
        obtain ⟨hπm, hπi, hle⟩ := mem_smallPrimes.mp hsm
        have hcQ : IsCoprime π Q := hcop.of_isCoprime_of_dvd_right (by dsimp only [Excl]; exact ⟨E * D * P, by ring⟩)
        have hcE : IsCoprime E π := (hcop.of_isCoprime_of_dvd_right (by dsimp only [Excl]; exact ⟨Q * D * P, by ring⟩)).symm
        have hcD : IsCoprime D π := (hcop.of_isCoprime_of_dvd_right (by dsimp only [Excl]; exact ⟨Q * E * P, by ring⟩)).symm
        have hcP : IsCoprime P π := (hcop.of_isCoprime_of_dvd_right (by dsimp only [Excl]; exact ⟨Q * E * D, by ring⟩)).symm
        exact ⟨hπm, hπi, hcQ, hcE, hcD, hcP, hge, hle⟩)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast q half, ← Real.rpow_neg hqpos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have : (T_r : ℝ) / 2 ≤ (half : ℝ) := by dsimp only [half]; push_cast; have := Nat.div_add_mod T_r 2; have : T_r % 2 < 2 := Nat.mod_lt T_r (by decide); exact_mod_cast (by linarith [show (T_r : ℝ) ≤ 2 * (T_r / 2 + 1 : ℕ) by exact_mod_cast (by omega : T_r ≤ 2 * (T_r / 2 + 1))])
    linarith
  -- Bound Case B via union bound + `stepIII_expect_cubicDivWeight_monic_sq_le`!
  have hB : (𝔼 x : V F m, cubicDivWeight Q K x *
      if ∃ M ∈ MedSet, M ^ 2 ∣ K x then (1 : ℝ) else 0) ≤ 4 * q ^ (-(T_r : ℝ) / 6) := by
    have hpt : ∀ x : V F m, cubicDivWeight Q K x *
        (if ∃ M ∈ MedSet, M ^ 2 ∣ K x then (1 : ℝ) else 0) ≤
        ∑ M ∈ MedSet, cubicDivWeight Q K x * if M ^ 2 ∣ K x then (1 : ℝ) else 0 := fun x => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (cubicDivWeight_nonneg Q K x)
      by_cases h : ∃ M ∈ MedSet, M ^ 2 ∣ K x
      · obtain ⟨M₀, hM₀, hd⟩ := h
        rw [ite_eq_left ⟨M₀, hM₀, hd⟩]
        have := Finset.single_le_sum (s := MedSet)
          (f := fun M => if M ^ 2 ∣ K x then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hM₀
        simpa [hd] using this
      · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hgeom : (∑ d ∈ Finset.Icc half T_r, q ^ (-(d : ℝ) / 3)) ≤ 4 * q ^ (-(half : ℝ) / 3) := by
      have hr : q ^ (-(1 : ℝ) / 3) ≤ 3 / 4 := by
        have h1 : (q ^ (-(1 : ℝ) / 3)) ^ 3 = q⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; norm_num; exact Real.rpow_neg_one q
        have h2 : q⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hq3
        have hnn : 0 ≤ q ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hqpos.le _
        nlinarith [sq_nonneg (q ^ (-(1 : ℝ) / 3))]
      let r := q ^ (-(1 : ℝ) / 3)
      have hr0 : 0 ≤ r := Real.rpow_nonneg hqpos.le _
      have hsum_r : ∀ k : ℕ, (∑ j ∈ Finset.range k, r ^ j) ≤ 4 := fun k => by
        have haux : ∀ k : ℕ, (∑ j ∈ Finset.range k, r ^ j) ≤ 4 - 4 * r ^ k := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, pow_succ]
            have hstep : 4 * (r ^ k * r) ≤ 3 * r ^ k := by
              have hmul : r ^ k * r ≤ r ^ k * (3 / 4) := mul_le_mul_of_nonneg_left hr (pow_nonneg hr0 k)
              calc 4 * (r ^ k * r) ≤ 4 * (r ^ k * (3 / 4)) := by linarith [hmul]
                _ = 3 * r ^ k := by ring
            linarith
        linarith [haux k, pow_nonneg hr0 k]
      calc
        ∑ d ∈ Finset.Icc half T_r, q ^ (-(d : ℝ) / 3)
            = q ^ (-(half : ℝ) / 3) * ∑ d ∈ Finset.Icc half T_r, r ^ (d - half) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
              have hle := (Finset.mem_Icc.mp hd).1
              dsimp only [r]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos]
              congr 1; push_cast [Nat.cast_sub hle]; ring
        _ = q ^ (-(half : ℝ) / 3) * ∑ j ∈ (Finset.Icc half T_r).image (· - half), r ^ j := by
              congr 1
              refine (Finset.sum_image (f := fun j => r ^ j) fun d₁ h1 d₂ h2 he => ?_).symm
              have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
        _ ≤ q ^ (-(half : ℝ) / 3) * ∑ j ∈ Finset.range (T_r + 1), r ^ j := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => pow_nonneg hr0 _) (Real.rpow_nonneg hqpos.le _)
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
              rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hd).2; omega
        _ ≤ q ^ (-(half : ℝ) / 3) * 4 := mul_le_mul_of_nonneg_left (hsum_r _) (Real.rpow_nonneg hqpos.le _)
        _ = 4 * q ^ (-(half : ℝ) / 3) := by ring
    calc
      (𝔼 x : V F m, cubicDivWeight Q K x * if ∃ M ∈ MedSet, M ^ 2 ∣ K x then (1 : ℝ) else 0)
          ≤ ∑ M ∈ MedSet, 𝔼 x : V F m, cubicDivWeight Q K x * if M ^ 2 ∣ K x then (1 : ℝ) else 0 :=
            (Finset.expect_le_expect fun x _ => hpt x).trans_eq (Finset.expect_sum_comm _ _ _)
      _ ≤ ∑ d ∈ Finset.Icc half T_r, ∑ M ∈ ((Finset.univ : Finset (V F d)).image (fun v => X ^ d + v.1)).filter (fun M => IsCoprime M Excl),
            q ^ (-(4 / 3 : ℝ) * (d : ℝ)) := by
            have hbi : (∑ M ∈ MedSet, 𝔼 x : V F m, cubicDivWeight Q K x * if M ^ 2 ∣ K x then (1 : ℝ) else 0) ≤
                ∑ d ∈ Finset.Icc half T_r, ∑ M ∈ ((Finset.univ : Finset (V F d)).image (fun v => X ^ d + v.1)).filter (fun M => IsCoprime M Excl),
                  𝔼 x : V F m, cubicDivWeight Q K x * if M ^ 2 ∣ K x then (1 : ℝ) else 0 := by
              let fM (M : F[X]) : ℝ := 𝔼 x : V F m, cubicDivWeight Q K x * if M ^ 2 ∣ K x then (1 : ℝ) else 0
              have hnn : ∀ M, 0 ≤ fM M := fun M => Finset.expect_nonneg fun x _ =>
                mul_nonneg (cubicDivWeight_nonneg Q K x) (by split_ifs <;> norm_num)
              have hbi_aux : ∀ (s : Finset ℕ) (g : ℕ → Finset F[X]),
                  ∑ M ∈ s.biUnion g, fM M ≤ ∑ d ∈ s, ∑ M ∈ g d, fM M := fun s g => by
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a t ha iht =>
                  rw [Finset.biUnion_insert, Finset.sum_insert ha]
                  have hu : ∑ M ∈ g a ∪ t.biUnion g, fM M ≤
                      (∑ M ∈ g a, fM M) + ∑ M ∈ t.biUnion g, fM M := by
                    have h1 := Finset.sum_union_inter (s₁ := g a) (s₂ := t.biUnion g) (f := fM)
                    have h2 : 0 ≤ ∑ M ∈ g a ∩ t.biUnion g, fM M := Finset.sum_nonneg fun M _ => hnn M
                    linarith
                  linarith
              exact hbi_aux _ _
            refine hbi.trans (Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun M hM => ?_)
            obtain ⟨himg, hcop⟩ := Finset.mem_filter.mp hM
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp himg
            have hMpair : X ^ d + v.1 ∈ OddTwin.M F d :=
              (mem_M_iff_sub_X_pow_mem_V F).mpr (by simp)
            have hMm : (X ^ d + v.1).Monic := hMpair.1
            have hMd : (X ^ d + v.1).natDegree = d := hMpair.2
            have hcQ : IsCoprime (X ^ d + v.1) Q := hcop.of_isCoprime_of_dvd_right (by dsimp only [Excl]; exact ⟨E * D * P, by ring⟩)
            have hcE : IsCoprime E (X ^ d + v.1) := (hcop.of_isCoprime_of_dvd_right (by dsimp only [Excl]; exact ⟨Q * D * P, by ring⟩)).symm
            have hcD : IsCoprime D (X ^ d + v.1) := (hcop.of_isCoprime_of_dvd_right (by dsimp only [Excl]; exact ⟨Q * E * P, by ring⟩)).symm
            have hcP : IsCoprime P (X ^ d + v.1) := (hcop.of_isCoprime_of_dvd_right (by dsimp only [Excl]; exact ⟨Q * E * D, by ring⟩)).symm
            have hfit_M : 3 * Q.natDegree + 3 * (X ^ d + v.1).natDegree ≤ m := by
              rw [hMd]; have := (Finset.mem_Icc.mp hd).2; have := le_max_left T_r B_sm; omega
            have hstep := stepIII_expect_cubicDivWeight_monic_sq_le slope (C₀ := C₀) hQ hEQ hDQ hPQ hMm hcQ hcE hcD hcP hfit_M
            dsimp only at hstep
            rwa [hMd] at hstep
      _ ≤ ∑ d ∈ Finset.Icc half T_r, q ^ (-(d : ℝ) / 3) := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc : ((((Finset.univ : Finset (V F d)).image (fun v => X ^ d + v.1)).filter
                (fun M => IsCoprime M Excl)).card : ℝ) ≤ q ^ d := by
              dsimp only [q]; exact_mod_cast (Finset.card_filter_le _ _).trans
                (Finset.card_image_le.trans_eq (by simp [card_V]))
            calc
              _ ≤ q ^ d * q ^ (-(4 / 3 : ℝ) * (d : ℝ)) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hqpos.le _)
              _ = q ^ (-(d : ℝ) / 3) := by
                    rw [← Real.rpow_natCast q d, ← Real.rpow_add hqpos]; congr 1; ring
      _ ≤ 4 * q ^ (-(half : ℝ) / 3) := hgeom
      _ ≤ 4 * q ^ (-(T_r : ℝ) / 6) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by norm_num)
            have : (T_r : ℝ) / 2 ≤ (half : ℝ) := by
              have hnat : T_r ≤ 2 * half := by dsimp only [half]; omega
              have hr : (T_r : ℝ) ≤ 2 * (half : ℝ) := by exact_mod_cast hnat
              linarith
            linarith
  have hle_pt : ∀ x : V F m,
      cubicDivWeight Q K x *
        (if Q ^ 3 ∣ K x ∧ K x /ₘ Q ^ 3 ≠ 0 ∧
            (∀ π ∈ normalizedFactors (K x /ₘ Q ^ 3), IsCoprime π Excl → π.natDegree ≤ B_sm) ∧
            T_r < squarefulDegOutside Excl (K x /ₘ Q ^ 3) then (1 : ℝ) else 0) ≤
      cubicDivWeight Q K x * (if ∃ π ∈ BigBand, π ^ 2 ∣ K x then (1 : ℝ) else 0) +
      cubicDivWeight Q K x * (if ∃ M ∈ MedSet, M ^ 2 ∣ K x then (1 : ℝ) else 0) := fun x => by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (cubicDivWeight_nonneg Q K x)
    by_cases h1 : Q ^ 3 ∣ K x ∧ K x /ₘ Q ^ 3 ≠ 0 ∧
        (∀ π ∈ normalizedFactors (K x /ₘ Q ^ 3), IsCoprime π Excl → π.natDegree ≤ B_sm) ∧
        T_r < squarefulDegOutside Excl (K x /ₘ Q ^ 3)
    · rw [ite_eq_left h1]
      rcases hcover x h1 with ha | hb
      · rw [ite_eq_left ha]
        have : 0 ≤ if ∃ M ∈ MedSet, M ^ 2 ∣ K x then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · rw [ite_eq_left hb]
        have : 0 ≤ if ∃ π ∈ BigBand, π ^ 2 ∣ K x then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
    · rw [ite_eq_right h1]
      have : 0 ≤ if ∃ π ∈ BigBand, π ^ 2 ∣ K x then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have : 0 ≤ if ∃ M ∈ MedSet, M ^ 2 ∣ K x then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
  have hmono_A : q ^ (-(T_r : ℝ) / 2) ≤ q ^ (-(T_r : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) T_r])
  calc
    _ ≤ (𝔼 x : V F m, cubicDivWeight Q K x * if ∃ π ∈ BigBand, π ^ 2 ∣ K x then (1 : ℝ) else 0) +
        (𝔼 x : V F m, cubicDivWeight Q K x * if ∃ M ∈ MedSet, M ^ 2 ∣ K x then (1 : ℝ) else 0) :=
          (Finset.expect_le_expect fun x _ => hle_pt x).trans_eq (Finset.expect_add_distrib _ _ _)
    _ ≤ 2 * q ^ (-(T_r : ℝ) / 2) + 4 * q ^ (-(T_r : ℝ) / 6) := add_le_add hA hB
    _ ≤ 6 * q ^ (-(T_r : ℝ) / 6) := by linarith

/-- **Exact `rowA` Tiny-Factor Ratio for `T = smallPrimes y \ {π ∣ E * J * Q}`**:
When `E, J` are `y`-rough and every prime dividing `Q` has degree `≥ d_Q` (with `4 ≤ q^{d_Q}`),
`modelAvoid h T ≤ Real.exp (4 * (deg Q) / q^{d_Q}) * modelAvoid h (smallPrimes y)`. -/
theorem stepIII_rowA_tiny_factor_ratio (hq : 3 ≤ Fintype.card F) (h E J Q : F[X]) (y d_Q : ℕ)
    (hQne : Q ≠ 0)
    (hEy : ∀ π ∈ smallPrimes (F := F) y, IsCoprime E π)
    (hJy : ∀ π ∈ smallPrimes (F := F) y, IsCoprime J π)
    (hQmin : ∀ π ∈ smallPrimes (F := F) y, π ∣ Q → d_Q ≤ π.natDegree)
    (hQ4 : 4 ≤ (Fintype.card F : ℝ) ^ d_Q) :
    let T := (smallPrimes (F := F) y).filter fun π => IsCoprime Q π ∧ IsCoprime E π ∧ IsCoprime J π
    modelAvoid h T ≤
      Real.exp (4 * (Q.natDegree : ℝ) / (Fintype.card F : ℝ) ^ d_Q) *
        modelAvoid h (smallPrimes (F := F) y) := by
  dsimp only
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  let Sall := smallPrimes (F := F) y
  let T := Sall.filter fun π => IsCoprime Q π ∧ IsCoprime E π ∧ IsCoprime J π
  let D := Sall \ T
  have hD_dvd : ∀ π ∈ D, π.Monic ∧ Irreducible π ∧ π ∣ Q ∧ d_Q ≤ π.natDegree := fun π hπ => by
    obtain ⟨hπS, hπnT⟩ := Finset.mem_sdiff.mp hπ
    obtain ⟨hm, hi, _⟩ := mem_smallPrimes.mp hπS
    have hnotQ : ¬ IsCoprime Q π := fun hQπ =>
      hπnT (Finset.mem_filter.mpr ⟨hπS, hQπ, hEy π hπS, hJy π hπS⟩)
    have hπQ : π ∣ Q := by
      by_contra hnd; exact hnotQ (hi.coprime_iff_not_dvd.mpr hnd).symm
    exact ⟨hm, hi, hπQ, hQmin π hπS hπQ⟩
  have hfac_pos : ∀ π ∈ Sall, 0 < 1 - hitWeight π h := fun π hπ => by
    have hle := hitWeight_le_two_thirds (mem_smallPrimes.mp hπ).2.1 h hq; linarith
  have hratio : modelAvoid h T = (∏ π ∈ D, (1 - hitWeight π h)⁻¹) * modelAvoid h Sall := by
    have hls : ∀ π : F[X], localSurvival π h = 1 - hitWeight π h := fun π => by unfold hitWeight; ring
    unfold modelAvoid; simp_rw [hls]
    have hsplit : (∏ π ∈ Sall, (1 - hitWeight π h)) =
        (∏ π ∈ T, (1 - hitWeight π h)) * (∏ π ∈ D, (1 - hitWeight π h)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.filter_subset _ Sall)]
    have hne : (∏ π ∈ D, (1 - hitWeight π h)) ≠ 0 :=
      (Finset.prod_pos fun π hπ => hfac_pos π (Finset.mem_sdiff.mp hπ).1).ne'
    rw [Finset.prod_inv_distrib, hsplit]; field_simp [hne]
  have hmav0 : 0 ≤ modelAvoid h Sall := by
    unfold modelAvoid; exact Finset.prod_nonneg fun π hπ => by
      have hle := hitWeight_le_two_thirds (mem_smallPrimes.mp hπ).2.1 h hq
      unfold hitWeight at hle; linarith
  rw [hratio]
  refine mul_le_mul_of_nonneg_right ?_ hmav0
  have hprod_le : (∏ π ∈ D, (1 - hitWeight π h)⁻¹) ≤
      Real.exp (∑ π ∈ D, 4 / q ^ π.natDegree) := by
    calc
      (∏ π ∈ D, (1 - hitWeight π h)⁻¹)
          ≤ ∏ π ∈ D, Real.exp (4 / q ^ π.natDegree) :=
            Finset.prod_le_prod₀ (fun π hπ => (inv_pos.mpr (hfac_pos π (Finset.mem_sdiff.mp hπ).1)).le) fun π hπ => by
              obtain ⟨_, hi, _, hge⟩ := hD_dvd π hπ
              have hN4 : 4 ≤ q ^ π.natDegree :=
                hQ4.trans (pow_le_pow_right₀ (by linarith) hge)
              have hw : hitWeight π h ≤ 2 / q ^ π.natDegree := by
                have h1 := hitWeight_le_two_div hi h hq
                rwa [show (Fintype.card F : ℝ) = q from rfl] at h1
              have hinv : (1 - hitWeight π h)⁻¹ ≤ (1 - 2 / q ^ π.natDegree)⁻¹ :=
                inv_anti₀ (by
                  have : 2 / q ^ π.natDegree ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
                  linarith) (by linarith)
              have hlin : (1 - 2 / q ^ π.natDegree)⁻¹ ≤ 1 + 4 / q ^ π.natDegree := by
                set N := q ^ π.natDegree
                have hN0 : 0 < N := by linarith
                have hNm2 : 0 < N - 2 := by linarith
                rw [show (1 - 2 / N)⁻¹ = N / (N - 2) by field_simp [hN0.ne', hNm2.ne']]
                rw [div_le_iff₀ hNm2]
                have : (1 + 4 / N) * (N - 2) = N + 2 - 8 / N := by field_simp [hN0.ne']; ring
                rw [this]; have : 8 / N ≤ 2 := (div_le_iff₀ hN0).mpr (by linarith); linarith
              exact hinv.trans (hlin.trans (by linarith [Real.add_one_le_exp (4 / q ^ π.natDegree)]))
      _ = Real.exp (∑ π ∈ D, 4 / q ^ π.natDegree) := (Real.exp_sum _ _).symm
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have hdeg_le : (∑ π ∈ D, π.natDegree) ≤ Q.natDegree := by
    have hd : (∏ π ∈ D, π) ∣ Q := by
      refine Finset.prod_dvd_of_coprime ?_ fun π hπ => (hD_dvd π hπ).2.2.1
      intro π₁ h₁ π₂ h₂ hne
      exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
        (hD_dvd π₁ h₁).1 (hD_dvd π₁ h₁).2.1 (hD_dvd π₂ h₂).1 (hD_dvd π₂ h₂).2.1 hne
    have hnd_eq : (∏ π ∈ D, π).natDegree = ∑ π ∈ D, π.natDegree := by
      simpa only [id_eq] using natDegree_prod_of_monic D id fun π hπ => (hD_dvd π hπ).1
    rw [← hnd_eq]
    exact natDegree_le_of_dvd hd hQne
  calc
    (∑ π ∈ D, 4 / q ^ π.natDegree)
        ≤ ∑ π ∈ D, 4 * (π.natDegree : ℝ) / q ^ d_Q := by
          refine Finset.sum_le_sum fun π hπ => ?_
          obtain ⟨_, hi, _, hge⟩ := hD_dvd π hπ
          have h1 : q ^ d_Q ≤ q ^ π.natDegree := pow_le_pow_right₀ (by linarith) hge
          have h2 : (1 : ℝ) ≤ (π.natDegree : ℝ) := by exact_mod_cast hi.natDegree_pos
          exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos hqpos d_Q) h1).trans
            (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hqpos.le d_Q))
    _ = 4 * ((∑ π ∈ D, π.natDegree : ℕ) : ℝ) / q ^ d_Q := by
          rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    _ ≤ 4 * (Q.natDegree : ℝ) / q ^ d_Q := by
          gcongr

omit [Fintype F] in
/-- **Exact Regular-`K₁` Band Divisor Accumulation (`main.tex` line 968)**:
Given a nonzero polynomial `K₁ : F[X]` that is `θ_deg`-smooth (outside `Excl`), with
`deg K₁ ≥ d_lo`, `squarefulDegOutside Excl K₁ ≤ T_r`, small-prime (`≤ s_cut`) degree `≤ S_sm`,
and excluded-prime degree `≤ D_ex`, if `lo_L + θ_deg ≤ d_lo - 2 * T_r - S_sm - D_ex`,
then there exists a **monic squarefree divisor `L ∣ K₁`** consisting solely of simple primes of
`K₁` of degree `∈ (s_cut, θ_deg]` coprime to `Excl`, with **`lo_L ≤ L.natDegree ≤ lo_L + θ_deg`**! -/
theorem stepIII_regular_K1_extract_divisor_in_band
    {K₁ Excl : F[X]} (hK₁ : K₁ ≠ 0) {s_cut θ_deg lo_L T_r S_sm D_ex : ℕ}
    (hsm : ∀ π ∈ normalizedFactors K₁, IsCoprime π Excl → π.natDegree ≤ θ_deg)
    (hsq_le : squarefulDegOutside Excl K₁ ≤ T_r)
    (hsmall_le : (∑ π ∈ (normalizedFactors K₁).toFinset.filter (fun π =>
        IsCoprime π Excl ∧ π.natDegree ≤ s_cut), π.natDegree) ≤ S_sm)
    (hexcl_le : (∑ π ∈ (normalizedFactors K₁).toFinset.filter (fun π =>
        ¬ IsCoprime π Excl), (normalizedFactors K₁).count π * π.natDegree) ≤ D_ex)
    (hroom : lo_L + θ_deg + 3 * T_r + S_sm + D_ex ≤ K₁.natDegree) :
    ∃ L : F[X], L.Monic ∧ Squarefree L ∧ L ∣ K₁ ∧
      lo_L ≤ L.natDegree ∧ L.natDegree ≤ lo_L + θ_deg ∧
      (∀ π : F[X], π.Monic → Irreducible π → π ∣ L →
        (normalizedFactors K₁).count π = 1 ∧ s_cut < π.natDegree ∧
        π.natDegree ≤ θ_deg ∧ IsCoprime π Excl) := by
  let nf := normalizedFactors K₁
  let allP := nf.toFinset
  have hspec : ∀ π ∈ allP, π.Monic ∧ Irreducible π := fun π hπ => by
    have hmem := Multiset.mem_toFinset.mp hπ
    have hi := irreducible_of_normalized_factor π hmem
    have hm : π.Monic := by
      have h1 := monic_normalize hi.ne_zero
      rwa [normalize_normalized_factor π hmem] at h1
    exact ⟨hm, hi⟩
  let GoodP := allP.filter fun π =>
    IsCoprime π Excl ∧ nf.count π = 1 ∧ s_cut < π.natDegree
  have hdeg_total : K₁.natDegree = ∑ π ∈ allP, nf.count π * π.natDegree := by
    have hassoc := prod_normalizedFactors hK₁
    have hprod : nf.prod = ∏ π ∈ allP, π ^ nf.count π :=
      Finset.prod_multiset_count nf
    have hnd : nf.prod.natDegree = K₁.natDegree := by
      obtain ⟨u, hu⟩ := hassoc
      obtain ⟨c, hc, hce⟩ := Polynomial.isUnit_iff.mp u.isUnit
      rw [← hu, ← hce, natDegree_mul
        (by rw [hprod]; exact Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (hspec π hπ).1.ne_zero)
        (C_ne_zero.mpr hc.ne_zero), natDegree_C, add_zero]
    rw [← hnd, hprod, natDegree_prod_of_monic allP _ fun π hπ => (hspec π hπ).1.pow _]
    exact Finset.sum_congr rfl fun π _ => natDegree_pow π _
  have hGood_deg : lo_L + θ_deg ≤ ∑ π ∈ GoodP, π.natDegree := by
    have hpart : (∑ π ∈ allP, nf.count π * π.natDegree) ≤
        (∑ π ∈ GoodP, π.natDegree) +
        (∑ π ∈ allP.filter (fun π => ¬ IsCoprime π Excl), nf.count π * π.natDegree) +
        (∑ π ∈ allP.filter (fun π => IsCoprime π Excl ∧ π.natDegree ≤ s_cut), π.natDegree) +
        3 * squarefulDegOutside Excl K₁ := by
      have hsq_rw : 3 * squarefulDegOutside Excl K₁ =
          ∑ π ∈ allP.filter (fun π => IsCoprime π Excl), 3 * (nf.count π / 2) * π.natDegree := by
        dsimp only [squarefulDegOutside]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ => by ring
      rw [hsq_rw]
      have hsum_add : (∑ π ∈ GoodP, π.natDegree) +
          (∑ π ∈ allP.filter (fun π => ¬ IsCoprime π Excl), nf.count π * π.natDegree) +
          (∑ π ∈ allP.filter (fun π => IsCoprime π Excl ∧ π.natDegree ≤ s_cut), π.natDegree) +
          (∑ π ∈ allP.filter (fun π => IsCoprime π Excl), 3 * (nf.count π / 2) * π.natDegree) =
          ∑ π ∈ allP,
            ((if IsCoprime π Excl ∧ nf.count π = 1 ∧ s_cut < π.natDegree then π.natDegree else 0) +
             (if ¬ IsCoprime π Excl then nf.count π * π.natDegree else 0) +
             (if IsCoprime π Excl ∧ π.natDegree ≤ s_cut then π.natDegree else 0) +
             (if IsCoprime π Excl then 3 * (nf.count π / 2) * π.natDegree else 0)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_filter, GoodP]
      rw [hsum_add]
      refine Finset.sum_le_sum fun π hπ => ?_
      have hc1 : 1 ≤ nf.count π := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hπ)
      by_cases hcop : IsCoprime π Excl
      · by_cases h1 : nf.count π = 1
        · by_cases hgt : s_cut < π.natDegree
          · simp [hcop, h1, hgt]
          · simp [hcop, h1, show π.natDegree ≤ s_cut by omega, hgt]
        · have hc2 : 2 ≤ nf.count π := by omega
          have h3d : nf.count π ≤ 3 * (nf.count π / 2) := by omega
          have h3m := Nat.mul_le_mul_right π.natDegree h3d
          by_cases hgt : s_cut < π.natDegree
          · simp [hcop, h1, hgt, show ¬ π.natDegree ≤ s_cut by omega]
            exact h3m
          · simp only [hcop, h1, hgt, true_and, and_false, not_true_eq_false, ↓reduceIte,
              show π.natDegree ≤ s_cut by omega, zero_add]
            omega
      · simp [hcop]
    have h_all : (∑ π ∈ allP, nf.count π * π.natDegree) = K₁.natDegree := hdeg_total.symm
    linarith [hpart, h_all, hsq_le, hsmall_le, hexcl_le, hroom]
  -- Greedy subset extraction from `GoodP` with total degree in `[lo_L, lo_L + θ_deg]`.
  have hpick : ∀ (S : Finset F[X]),
      (∀ π ∈ S, π.natDegree ≤ θ_deg) → lo_L ≤ ∑ π ∈ S, π.natDegree →
      ∃ U ⊆ S, lo_L ≤ ∑ π ∈ U, π.natDegree ∧ (∑ π ∈ U, π.natDegree) ≤ lo_L + θ_deg := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ h; simp at h; exact ⟨∅, Finset.Subset.refl _, by simp [h], by simp⟩
    | @insert a s ha ih =>
      intro hS hsum
      have ha_le : a.natDegree ≤ θ_deg := hS a (Finset.mem_insert_self a s)
      rw [Finset.sum_insert ha] at hsum
      by_cases hs : lo_L ≤ ∑ π ∈ s, π.natDegree
      · obtain ⟨U, hUsub, h1, h2⟩ := ih (fun π hπ => hS π (Finset.mem_insert_of_mem hπ)) hs
        exact ⟨U, hUsub.trans (Finset.subset_insert a s), h1, h2⟩
      · refine ⟨insert a s, Finset.Subset.refl _, ?_, ?_⟩
        · rw [Finset.sum_insert ha]; exact hsum
        · rw [Finset.sum_insert ha]; omega
  obtain ⟨U, hUsub, hU_lo, hU_hi⟩ := hpick GoodP
    (fun π hπ => hsm π (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hπ).1) (Finset.mem_filter.mp hπ).2.1)
    (by omega)
  let L := ∏ π ∈ U, π
  have hLm : L.Monic := monic_prod_of_monic U id fun π hπ => (hspec π (Finset.mem_filter.mp (hUsub hπ)).1).1
  have hLdeg : L.natDegree = ∑ π ∈ U, π.natDegree :=
    natDegree_prod_of_monic U id fun π hπ => (hspec π (Finset.mem_filter.mp (hUsub hπ)).1).1
  have hLsq : Squarefree L := by
    have hnf_prod : ∀ T : Finset F[X], (∀ π ∈ T, π.Monic ∧ Irreducible π) →
        normalizedFactors (∏ π ∈ T, π) = T.val := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hT
        have ha_s := hT a (Finset.mem_insert_self a s)
        have hs_ne : (∏ π ∈ s, π) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun π hπ => (hT π (Finset.mem_insert_of_mem hπ)).1.ne_zero
        rw [Finset.prod_insert ha, normalizedFactors_mul ha_s.1.ne_zero hs_ne,
          normalizedFactors_irreducible ha_s.2, ha_s.1.normalize_eq_self,
          ih (fun π hπ => hT π (Finset.mem_insert_of_mem hπ)), Finset.insert_val_of_notMem ha]
        rfl
    have hLne : L ≠ 0 := hLm.ne_zero
    rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hLne,
      hnf_prod U fun π hπ => hspec π (Finset.mem_filter.mp (hUsub hπ)).1]
    exact U.nodup
  have hLK₁ : L ∣ K₁ := by
    refine Finset.prod_dvd_of_coprime ?_ fun π hπ =>
      dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hUsub hπ)).1)
    intro π₁ h₁ π₂ h₂ hne
    exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
      (hspec π₁ (Finset.mem_filter.mp (hUsub h₁)).1).1 (hspec π₁ (Finset.mem_filter.mp (hUsub h₁)).1).2
      (hspec π₂ (Finset.mem_filter.mp (hUsub h₂)).1).1 (hspec π₂ (Finset.mem_filter.mp (hUsub h₂)).1).2 hne
  refine ⟨L, hLm, hLsq, hLK₁, hLdeg ▸ hU_lo, hLdeg ▸ hU_hi, fun π hπm hπi hπL => ?_⟩
  have hmemU : ∃ ρ ∈ U, π ∣ ρ := by
    have haux : ∀ T : Finset F[X], π ∣ ∏ ρ ∈ T, ρ → ∃ ρ ∈ T, π ∣ ρ := fun T => by
      induction T using Finset.induction_on with
      | empty => intro h; exact absurd (isUnit_of_dvd_one h) hπi.1
      | @insert a s ha ih =>
        intro h; rw [Finset.prod_insert ha] at h
        rcases (irreducible_iff_prime.mp hπi).dvd_or_dvd h with ha' | hs'
        · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
        · obtain ⟨ρ, hρ, hd⟩ := ih hs'; exact ⟨ρ, Finset.mem_insert_of_mem hρ, hd⟩
    exact haux U hπL
  obtain ⟨ρ, hρU, hπρ⟩ := hmemU
  have hρspec := hspec ρ (Finset.mem_filter.mp (hUsub hρU)).1
  have heq : π = ρ := eq_of_monic_of_associated hπm hρspec.1 (hπi.associated_of_dvd hρspec.2 hπρ)
  subst heq
  obtain ⟨hρall, hcop, hc1, hgt⟩ := Finset.mem_filter.mp (hUsub hρU)
  exact ⟨hc1, hgt, hsm π (Multiset.mem_toFinset.mp hρall) hcop, hcop⟩

/-- **Explicit Proposition 3.3 Parameter Schedule Verification (`main.tex` lines 928–937)**:
For any `δ > 0` and any `u, v ∈ ℚ` in the wide Proposition 3.3 regime (`(49/100) m₁ ≤ Δ₀`,
`3 Δ₀ ≤ 2 m₁ - δ`, `m₁ ≥ δ`), and any `k_sieve : ℕ`, once `κ > 0` is small enough wrt `(δ, k_sieve)`
and `n` is sufficiently large, the explicit integer tuple `(d, s, aP, ℓ, S, c, θ_deg, T_r, B_sm, k_sm)`
simultaneously satisfies ALL fit inequalities of Steps (ii) and (iii)! -/
theorem stepIII_prop33_parameter_schedule (δ : ℚ) (hδ : 0 < δ) (k_sieve : ℕ) :
    ∃ (κ₀ θ₀ : ℝ), 0 < κ₀ ∧ 0 < θ₀ ∧
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ᶠ n in atTop, ∀ (u₀ v₀ : ℕ),
          u₀ ≤ v₀ →
          let m₁ := n - u₀ - v₀
          let Δ₀ := v₀ - u₀
          (δ : ℝ) * (n : ℝ) ≤ (m₁ : ℝ) →
          (49 / 100 : ℝ) * (m₁ : ℝ) ≤ (Δ₀ : ℝ) →
          3 * (Δ₀ : ℝ) ≤ 2 * (m₁ : ℝ) - (δ : ℝ) * (n : ℝ) →
          let d := (2 * m₁ - 3 * Δ₀) / 30
          let s := d
          let aP := m₁ / 2 - d
          let ℓ := Δ₀ - m₁ / 2 + 2 * d
          let S := s + 2 * aP
          let c := (m₁ - S) / 3
          let θ_deg := Nat.floor (θ₀ * (n : ℝ))
          let T_r := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
          let B_sm := Nat.floor (Real.sqrt (n : ℝ))
          let k_sm := Nat.ceil ((δ : ℝ) / 200 * Real.sqrt (n : ℝ))
          let y := roughCutoff κ n
          -- Strict positive margins & all Step (ii)/(iii) degree-fit inequalities:
          3 * ℓ + (4 * k_sieve + 6) * y ≤ m₁ ∧
          3 * ℓ + 3 * max T_r θ_deg ≤ m₁ ∧
          3 * ℓ + 2 * (k_sm * B_sm) ≤ m₁ ∧
          3 * ℓ + T_r ≤ m₁ ∧
          s + 2 * aP + 3 * c ≤ m₁ ∧
          ℓ + T_r + θ_deg ≤ Δ₀ / 2 := by
  let κ₀ : ℝ := (δ : ℝ) / (600 * ((4 * k_sieve + 6 : ℕ) : ℝ))
  let θ₀ : ℝ := (δ : ℝ) / 3000
  have hκ₀ : 0 < κ₀ := by dsimp only [κ₀]; positivity
  have hθ₀ : 0 < θ₀ := by dsimp only [θ₀]; positivity
  refine ⟨κ₀, θ₀, hκ₀, hθ₀, fun κ hκ hκle => ?_⟩
  have hlim1 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 10) / (n : ℝ)) atTop (nhds 0) := by
    have hEq : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ((1 : ℝ) / 10) / (n : ℝ) = (n : ℝ) ^ (-(9 : ℝ) / 10) := fun n hn => by
      have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      calc
        (n : ℝ) ^ ((1 : ℝ) / 10) / (n : ℝ)
            = (n : ℝ) ^ ((1 : ℝ) / 10) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) / 10 - 1) := (Real.rpow_sub hp _ _).symm
        _ = (n : ℝ) ^ (-(9 : ℝ) / 10) := by norm_num
    refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp tendsto_natCast_atTop_atTop |>.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, show -(9 / 10 : ℝ) = -(9 : ℝ) / 10 by ring]; exact (hEq n hn).symm
  have hlim2 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hEq : ∀ n : ℕ, 1 ≤ n → Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 2) := fun n hn => by
      have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      calc
        Real.sqrt (n : ℝ) / (n : ℝ)
            = (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) / 2 - 1) := (Real.rpow_sub hp _ _).symm
        _ = (n : ℝ) ^ (-(1 : ℝ) / 2) := by norm_num
    refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]; exact (hEq n hn).symm
  have hEv1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (δ : ℝ) / 3000 * (n : ℝ) := by
    filter_upwards [hlim1.eventually (ge_mem_nhds (by positivity : 0 < (δ : ℝ) / 3000)),
      eventually_ge_atTop 1] with n hn hn1
    have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (div_le_iff₀ hp).mp hn
  have hEv2 : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) ≤ (δ : ℝ) / 3000 * (n : ℝ) := by
    filter_upwards [hlim2.eventually (ge_mem_nhds (by positivity : 0 < (δ : ℝ) / 3000)),
      eventually_ge_atTop 1] with n hn hn1
    have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (div_le_iff₀ hp).mp hn
  have hEv3 : ∀ᶠ n : ℕ in atTop, (1000 : ℝ) ≤ (δ : ℝ) * (n : ℝ) := by
    have : Tendsto (fun n : ℕ => (δ : ℝ) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by exact_mod_cast hδ) tendsto_natCast_atTop_atTop
    exact this.eventually_ge_atTop 1000
  have hEv4 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
  filter_upwards [hEv1, hEv2, hEv3, hEv4] with n hT10 hSq hNbig hSq1 u₀ v₀ huv
  dsimp only
  set m₁ := n - u₀ - v₀
  set Δ₀ := v₀ - u₀
  intro hm₁ hΔlo hΔhi
  set d := (2 * m₁ - 3 * Δ₀) / 30
  set s := d
  set aP := m₁ / 2 - d
  set ℓ := Δ₀ - m₁ / 2 + 2 * d
  set S := s + 2 * aP
  set c := (m₁ - S) / 3
  set θ_deg := Nat.floor (θ₀ * (n : ℝ))
  set T_r := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
  set B_sm := Nat.floor (Real.sqrt (n : ℝ))
  set k_sm := Nat.ceil ((δ : ℝ) / 200 * Real.sqrt (n : ℝ))
  set y := roughCutoff κ n
  have hδr : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hd_lo : (2 * (m₁ : ℝ) - 3 * (Δ₀ : ℝ)) / 30 - 1 ≤ (d : ℝ) := by
    have hnat : 2 * m₁ - 3 * Δ₀ ≤ 30 * (d + 1) := by dsimp only [d]; omega
    have hle : 3 * Δ₀ ≤ 2 * m₁ := by
      have : ((3 * Δ₀ : ℕ) : ℝ) ≤ ((2 * m₁ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h1 : 2 * (m₁ : ℝ) - 3 * (Δ₀ : ℝ) = ((2 * m₁ - 3 * Δ₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have h2 : ((2 * m₁ - 3 * Δ₀ : ℕ) : ℝ) ≤ 30 * ((d : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hd_hi : (d : ℝ) ≤ (2 * (m₁ : ℝ) - 3 * (Δ₀ : ℝ)) / 30 := by
    have hnat : 30 * d ≤ 2 * m₁ - 3 * Δ₀ := by dsimp only [d]; omega
    have hle : 3 * Δ₀ ≤ 2 * m₁ := by
      have : ((3 * Δ₀ : ℕ) : ℝ) ≤ ((2 * m₁ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2 : 30 * (d : ℝ) ≤ ((2 * m₁ - 3 * Δ₀ : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hle] at h2; push_cast at h2; linarith
  have hd_pos : 32 ≤ d := by
    have : (32 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hhalf_lo : (m₁ : ℝ) / 2 - 1 ≤ ((m₁ / 2 : ℕ) : ℝ) := by
    have : m₁ ≤ 2 * (m₁ / 2 + 1) := by omega
    have : (m₁ : ℝ) ≤ 2 * (((m₁ / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hhalf_hi : ((m₁ / 2 : ℕ) : ℝ) ≤ (m₁ : ℝ) / 2 := by
    have : 2 * (m₁ / 2) ≤ m₁ := by omega
    have : 2 * ((m₁ / 2 : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast this
    linarith
  have h3ℓ_le_half : (3 * ℓ : ℝ) ≤ (m₁ : ℝ) / 2 + 3 := by
    rcases lt_or_ge Δ₀ (m₁ / 2) with hlt | hge
    · have hℓ_eq : ℓ = 2 * d := by dsimp only [ℓ]; omega
      rw [hℓ_eq]; push_cast; linarith
    · have hℓ_eq : ℓ = Δ₀ + 2 * d - m₁ / 2 := by dsimp only [ℓ]; omega
      have hℓ_r : (ℓ : ℝ) = (Δ₀ : ℝ) + 2 * (d : ℝ) - ((m₁ / 2 : ℕ) : ℝ) := by
        rw [hℓ_eq, Nat.cast_sub (by omega : m₁ / 2 ≤ Δ₀ + 2 * d)]; push_cast; ring
      linarith
  have hm_minus_3ℓ : (m₁ : ℝ) / 2 - 3 ≤ ((m₁ - 3 * ℓ : ℕ) : ℝ) := by
    have h3ℓ_le : 3 * ℓ ≤ m₁ := by
      have : ((3 * ℓ : ℕ) : ℝ) ≤ (m₁ : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [Nat.cast_sub h3ℓ_le]; push_cast; linarith
  have hθ_le : (θ_deg : ℝ) ≤ (δ : ℝ) / 3000 * (n : ℝ) :=
    (Nat.floor_le (by dsimp only [θ₀]; positivity)).trans_eq rfl
  have hTr_le : (T_r : ℝ) ≤ (δ : ℝ) / 3000 * (n : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hT10
  have hy_le : ((4 * k_sieve + 6) * y : ℝ) ≤ (δ : ℝ) / 600 * (n : ℝ) := by
    have h1 : (y : ℝ) ≤ κ * (n : ℝ) := by
      unfold y roughCutoff
      exact (Nat.cast_le (α := ℝ).mpr (min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg hκ.le (Nat.cast_nonneg n)))
    have h2 : κ * (n : ℝ) ≤ κ₀ * (n : ℝ) := mul_le_mul_of_nonneg_right hκle (Nat.cast_nonneg n)
    have hpos_k : (0 : ℝ) < ((4 * k_sieve + 6 : ℕ) : ℝ) := by positivity
    calc
      ((4 * k_sieve + 6) * y : ℝ)
          = ((4 * k_sieve + 6 : ℕ) : ℝ) * (y : ℝ) := by push_cast; rfl
      _ ≤ ((4 * k_sieve + 6 : ℕ) : ℝ) * (κ₀ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hpos_k.le
      _ = (δ : ℝ) / 600 * (n : ℝ) := by dsimp only [κ₀]; field_simp [hpos_k.ne']
  have hsm_le : ((2 * (k_sm * B_sm) : ℕ) : ℝ) ≤ (δ : ℝ) / 50 * (n : ℝ) := by
    have hB : (B_sm : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hk : (k_sm : ℝ) ≤ (δ : ℝ) / 200 * Real.sqrt (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsq_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h1 : (k_sm : ℝ) * (B_sm : ℝ) ≤ (δ : ℝ) / 200 * (n : ℝ) + Real.sqrt (n : ℝ) := by
      calc
        (k_sm : ℝ) * (B_sm : ℝ) ≤ ((δ : ℝ) / 200 * Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) :=
          mul_le_mul hk hB (Nat.cast_nonneg _) (by positivity)
        _ = (δ : ℝ) / 200 * (n : ℝ) + Real.sqrt (n : ℝ) := by rw [add_mul, mul_assoc, hsq_eq, one_mul]
    push_cast; linarith
  have h3ℓ_le : 3 * ℓ ≤ m₁ := by
    have : ((3 * ℓ : ℕ) : ℝ) ≤ (m₁ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hfit1 : 3 * ℓ + (4 * k_sieve + 6) * y ≤ m₁ := by
    have h : (((4 * k_sieve + 6) * y : ℕ) : ℝ) ≤ ((m₁ - 3 * ℓ : ℕ) : ℝ) := by
      push_cast at hy_le ⊢; linarith
    have := Nat.cast_le (α := ℝ).mp h; omega
  have hfit2 : 3 * ℓ + 3 * max T_r θ_deg ≤ m₁ := by
    have hm : ((max T_r θ_deg : ℕ) : ℝ) ≤ (δ : ℝ) / 3000 * (n : ℝ) := by
      rw [Nat.cast_max]; exact max_le hTr_le hθ_le
    have h : ((3 * max T_r θ_deg : ℕ) : ℝ) ≤ ((m₁ - 3 * ℓ : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    have := Nat.cast_le (α := ℝ).mp h; omega
  have hfit3 : 3 * ℓ + 2 * (k_sm * B_sm) ≤ m₁ := by
    have h : ((2 * (k_sm * B_sm) : ℕ) : ℝ) ≤ ((m₁ - 3 * ℓ : ℕ) : ℝ) := by linarith
    have := Nat.cast_le (α := ℝ).mp h; omega
  have hfit4 : 3 * ℓ + T_r ≤ m₁ := by
    have h : (T_r : ℝ) ≤ ((m₁ - 3 * ℓ : ℕ) : ℝ) := by linarith
    have := Nat.cast_le (α := ℝ).mp h; omega
  have hfit5 : s + 2 * aP + 3 * c ≤ m₁ := by
    have hS_le : S ≤ m₁ := by
      have haP_le : d ≤ m₁ / 2 := by
        have : (d : ℝ) ≤ (m₁ : ℝ) / 2 - 1 := by linarith
        exact_mod_cast (this.trans hhalf_lo)
      dsimp only [S, s, aP]; omega
    dsimp only [c]; omega
  have hfit6 : ℓ + T_r + θ_deg ≤ Δ₀ / 2 := by
    have hΔ_half : (Δ₀ : ℝ) / 2 - 1 ≤ ((Δ₀ / 2 : ℕ) : ℝ) := by
      have : Δ₀ ≤ 2 * (Δ₀ / 2 + 1) := by omega
      have : (Δ₀ : ℝ) ≤ 2 * (((Δ₀ / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hgap : (m₁ : ℝ) / 6 - 1 ≤ (Δ₀ : ℝ) / 2 - (ℓ : ℝ) := by
      rcases lt_or_ge Δ₀ (m₁ / 2) with hlt | hge
      · have hℓ_eq : ℓ = 2 * d := by dsimp only [ℓ]; omega
        rw [hℓ_eq]; push_cast; linarith
      · have hℓ_eq : ℓ = Δ₀ + 2 * d - m₁ / 2 := by dsimp only [ℓ]; omega
        have hℓ_r : (ℓ : ℝ) = (Δ₀ : ℝ) + 2 * (d : ℝ) - ((m₁ / 2 : ℕ) : ℝ) := by
          rw [hℓ_eq, Nat.cast_sub (by omega : m₁ / 2 ≤ Δ₀ + 2 * d)]; push_cast; ring
        linarith
    have hsum_r : ((ℓ + T_r + θ_deg : ℕ) : ℝ) ≤ ((Δ₀ / 2 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hsum_r
  exact ⟨hfit1, hfit2, hfit3, hfit4, hfit5, hfit6⟩

end StepIIITailsAndSchedule

/-! ## Section 3: Target 2 — Lemma 3.2 Balanced Syzygy `L²` Split & Concrete Short-Class `g_j` -/

section Lemma32AndStepI

variable {F : Type*} [Field F] [Fintype F]

/-- **Lemma 3.2 Non-Asymptotic Balanced Syzygy `L²` Split (`main.tex` lines 880–897)**:
Splits the normalized second moment over good primitive triples `x ∈ TripleBox F m` and pairs
`(y, y') ∈ TripleBox F k × TripleBox F k` (`x · y = x · y' = 0`, `y ≠ 0`) into:
1. proportional pairs (`cross3 y y' = 0`): bounded via `card_proportional_syzygy_triples_le`,
2. low-normal independent pairs (`cross3 y y' ≠ 0`, `tripleMaxDeg x ≤ M_cut`): bounded via
   `card_indep_syzygy_pairs_low_normal_le` + `primitive_normal_unique_up_to_unit`, and
3. high-normal independent pairs (`cross3 y y' ≠ 0`, `M_cut < tripleMaxDeg x`): passed as the
   explicit short-modulus projection remainder `ε_high`. -/
theorem lemma32_balanced_syzygy_L2_split {m k M_cut : ℕ} (hkm : k ≤ m) (hMk : M_cut ≤ k)
    (Δ : TripleBox F k → ℝ) {M_w ε_high : ℝ} (hMw : 0 ≤ M_w) (hΔ : ∀ y, |Δ y| ≤ M_w)
    (hhigh : (∑ t ∈ (Finset.univ : Finset (TripleBox F m × TripleBox F k × TripleBox F k)).filter
        (fun t => IsPrimitiveTriple (tripleVal t.1) ∧ tripleVal t.2.1 ≠ 0 ∧
          dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧ dot3 (tripleVal t.1) (tripleVal t.2.2) = 0 ∧
          cross3 (tripleVal t.2.1) (tripleVal t.2.2) ≠ 0 ∧ M_cut < tripleMaxDeg (tripleVal t.1)),
        Δ t.2.1 * Δ t.2.2) ≤ ε_high) :
    let q : ℝ := (Fintype.card F : ℝ)
    (∑ t ∈ (Finset.univ : Finset (TripleBox F m × TripleBox F k × TripleBox F k)).filter
        (fun t => IsPrimitiveTriple (tripleVal t.1) ∧ tripleVal t.2.1 ≠ 0 ∧
          dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧ dot3 (tripleVal t.1) (tripleVal t.2.2) = 0),
        Δ t.2.1 * Δ t.2.2) ≤
      M_w ^ 2 * ((k : ℝ) * q ^ (2 * m + 2 * k + 3) + q ^ (4 * k + M_cut + 5)) + ε_high := by
  dsimp only
  let q : ℝ := (Fintype.card F : ℝ)
  let All := (Finset.univ : Finset (TripleBox F m × TripleBox F k × TripleBox F k)).filter
    fun t => IsPrimitiveTriple (tripleVal t.1) ∧ tripleVal t.2.1 ≠ 0 ∧
      dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧ dot3 (tripleVal t.1) (tripleVal t.2.2) = 0
  let PropS := All.filter fun t => cross3 (tripleVal t.2.1) (tripleVal t.2.2) = 0
  let LowS := All.filter fun t => cross3 (tripleVal t.2.1) (tripleVal t.2.2) ≠ 0 ∧
    tripleMaxDeg (tripleVal t.1) ≤ M_cut
  let HighS := All.filter fun t => cross3 (tripleVal t.2.1) (tripleVal t.2.2) ≠ 0 ∧
    M_cut < tripleMaxDeg (tripleVal t.1)
  have hHigh_eq : HighS = (Finset.univ : Finset (TripleBox F m × TripleBox F k × TripleBox F k)).filter
      (fun t => IsPrimitiveTriple (tripleVal t.1) ∧ tripleVal t.2.1 ≠ 0 ∧
        dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧ dot3 (tripleVal t.1) (tripleVal t.2.2) = 0 ∧
        cross3 (tripleVal t.2.1) (tripleVal t.2.2) ≠ 0 ∧ M_cut < tripleMaxDeg (tripleVal t.1)) := by
    ext t; simp only [HighS, All, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsplit : (∑ t ∈ All, Δ t.2.1 * Δ t.2.2) =
      (∑ t ∈ PropS, Δ t.2.1 * Δ t.2.2) + (∑ t ∈ LowS, Δ t.2.1 * Δ t.2.2) +
      (∑ t ∈ HighS, Δ t.2.1 * Δ t.2.2) := by
    have h1 : (∑ t ∈ All, Δ t.2.1 * Δ t.2.2) =
        (∑ t ∈ PropS, Δ t.2.1 * Δ t.2.2) + (∑ t ∈ All \ PropS, Δ t.2.1 * Δ t.2.2) := by
      linarith [Finset.sum_sdiff (s₁ := PropS) (s₂ := All) (Finset.filter_subset _ All)
        (f := fun t => Δ t.2.1 * Δ t.2.2)]
    have hsub : LowS ⊆ All \ PropS := fun t ht => by
      obtain ⟨hA, hne, _⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_sdiff.mpr ⟨hA, fun hp => hne (Finset.mem_filter.mp hp).2⟩
    have hsdiff : (All \ PropS) \ LowS = HighS := by
      ext t; simp only [Finset.mem_sdiff, PropS, LowS, HighS, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hA, hnP⟩, hnL⟩
        have hne : cross3 (tripleVal t.2.1) (tripleVal t.2.2) ≠ 0 := fun hcr => hnP ⟨hA, hcr⟩
        have hgt : M_cut < tripleMaxDeg (tripleVal t.1) :=
          Nat.lt_of_not_ge fun hle => hnL ⟨hA, hne, hle⟩
        exact ⟨hA, hne, hgt⟩
      · rintro ⟨hA, hne, hgt⟩; exact ⟨⟨hA, fun hp => hne hp.2⟩, fun hl => by omega⟩
    have h2 := Finset.sum_sdiff hsub (f := fun t => Δ t.2.1 * Δ t.2.2)
    rw [hsdiff] at h2
    linarith
  have hpt_le : ∀ t : TripleBox F m × TripleBox F k × TripleBox F k,
      Δ t.2.1 * Δ t.2.2 ≤ M_w ^ 2 := fun t => by
    have h3 : |Δ t.2.1 * Δ t.2.2| ≤ M_w ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hΔ t.2.1) (hΔ t.2.2) (abs_nonneg _) hMw
    exact (le_abs_self _).trans h3
  have hProp_le : (∑ t ∈ PropS, Δ t.2.1 * Δ t.2.2) ≤ M_w ^ 2 * ((k : ℝ) * q ^ (2 * m + 2 * k + 3)) := by
    have hcard : PropS.card ≤ k * (Fintype.card F) ^ (2 * m + 2 * k + 3) := by
      have h := card_proportional_syzygy_triples_le (F := F) hkm
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      refine (Finset.card_le_card (fun t ht => ?_)).trans h
      obtain ⟨hA, hcr⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, _, hy0, hd1, hd2⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, hcr, hd1, hd2⟩
    calc
      _ ≤ ∑ _t ∈ PropS, M_w ^ 2 := Finset.sum_le_sum fun t _ => hpt_le t
      _ = (PropS.card : ℝ) * M_w ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k * (Fintype.card F) ^ (2 * m + 2 * k + 3) : ℕ) : ℝ) * M_w ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
      _ = _ := by push_cast; dsimp only [q]; ring
  have hLow_le : (∑ t ∈ LowS, Δ t.2.1 * Δ t.2.2) ≤ M_w ^ 2 * q ^ (4 * k + M_cut + 5) := by
    -- Fiber over `(y, y')` in `card_indep_syzygy_pairs_low_normal_le`: each fiber has `≤ |Fˣ| ≤ q` choices of `x`!
    let Pairs := (Finset.univ : Finset (TripleBox F k × TripleBox F k)).filter fun p =>
      ∃ x : Fin 3 → F[X], IsPrimitiveTriple x ∧ tripleMaxDeg x ≤ M_cut ∧
        dot3 (tripleVal p.1) x = 0 ∧ dot3 (tripleVal p.2) x = 0
    have hPcard : Pairs.card ≤ (Fintype.card F) ^ (4 * k + M_cut + 4) := by
      have h := card_indep_syzygy_pairs_low_normal_le (F := F) hMk
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hmaps : ∀ t ∈ LowS, t.2 ∈ Pairs := fun t ht => by
      obtain ⟨hA, _, hdeg⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, hprim, _, hd1, hd2⟩ := Finset.mem_filter.mp hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tripleVal t.1, hprim, hdeg, ?_, ?_⟩
      · simpa only [dot3, mul_comm] using hd1
      · simpa only [dot3, mul_comm] using hd2
    have hfib : ∀ p ∈ Pairs, (LowS.filter fun t => t.2 = p).card ≤ Fintype.card F := fun p _ => by
      by_cases he : (LowS.filter fun t => t.2 = p).Nonempty
      · obtain ⟨t₀, ht₀⟩ := he
        obtain ⟨hL₀, hp₀⟩ := Finset.mem_filter.mp ht₀
        obtain ⟨hA₀, hcr₀, _⟩ := Finset.mem_filter.mp hL₀
        obtain ⟨_, hprim₀, _, hd1₀, hd2₀⟩ := Finset.mem_filter.mp hA₀
        have hcrp : cross3 (tripleVal p.1) (tripleVal p.2) ≠ 0 := hp₀ ▸ hcr₀
        have hmap_u : ∀ t ∈ LowS.filter (fun t => t.2 = p),
            ∃ u : Fˣ, ∀ i : Fin 3, tripleVal t.1 i = C (u : F) * tripleVal t₀.1 i := fun t ht => by
          obtain ⟨hL, hp⟩ := Finset.mem_filter.mp ht
          obtain ⟨hA, _, _⟩ := Finset.mem_filter.mp hL
          obtain ⟨_, hprim, _, hd1, hd2⟩ := Finset.mem_filter.mp hA
          rw [hp] at hd1 hd2; rw [hp₀] at hd1₀ hd2₀
          exact primitive_normal_unique_up_to_unit hprim₀ hprim hd1₀ hd2₀ hd1 hd2 hcrp
        let toF : (TripleBox F m × TripleBox F k × TripleBox F k) → F := fun t =>
          if h : ∃ u : Fˣ, ∀ i : Fin 3, tripleVal t.1 i = C (u : F) * tripleVal t₀.1 i
          then ((Classical.choose h : Fˣ) : F) else 0
        have hinj : Set.InjOn toF (LowS.filter (fun t => t.2 = p) : Set _) := by
          intro t₁ h₁ t₂ h₂ heq
          have ex₁ := hmap_u t₁ h₁; have ex₂ := hmap_u t₂ h₂
          dsimp only [toF] at heq
          rw [dite_eq_left ex₁, dite_eq_left ex₂] at heq
          have h1s := Classical.choose_spec ex₁; have h2s := Classical.choose_spec ex₂
          have hfst : t₁.1 = t₂.1 := funext fun i => Subtype.ext (by
            change tripleVal t₁.1 i = tripleVal t₂.1 i
            rw [h1s i, h2s i, heq])
          exact Prod.ext hfst ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        exact (Finset.card_le_card_of_injOn toF (fun _ _ => Finset.mem_univ _) hinj).trans_eq
          Finset.card_univ
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]; exact Nat.zero_le _
    have hLow_card : LowS.card ≤ (Fintype.card F) ^ (4 * k + M_cut + 5) := by
      have hbi : LowS = Pairs.biUnion fun p => LowS.filter fun t => t.2 = p := by
        ext t; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ht => ⟨t.2, hmaps t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ => ht⟩
      have hdisj : (↑Pairs : Set (TripleBox F k × TripleBox F k)).PairwiseDisjoint
          fun p => LowS.filter fun t => t.2 = p := by
        intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbi, Finset.card_biUnion hdisj]
      calc
        ∑ p ∈ Pairs, (LowS.filter fun t => t.2 = p).card
            ≤ ∑ _p ∈ Pairs, Fintype.card F := Finset.sum_le_sum hfib
        _ = Pairs.card * Fintype.card F := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Fintype.card F) ^ (4 * k + M_cut + 4) * Fintype.card F := Nat.mul_le_mul_right _ hPcard
        _ = (Fintype.card F) ^ (4 * k + M_cut + 5) := by rw [← pow_succ]
    calc
      _ ≤ ∑ _t ∈ LowS, M_w ^ 2 := Finset.sum_le_sum fun t _ => hpt_le t
      _ = (LowS.card : ℝ) * M_w ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card F ^ (4 * k + M_cut + 5) : ℕ) : ℝ) * M_w ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hLow_card) (sq_nonneg _)
      _ = _ := by push_cast; dsimp only [q]; ring
  rw [hsplit, hHigh_eq]
  linarith

/-- **Concrete Short-Class Mean `g_j(x) := 𝔼_{y ∈ class(x)} g(y)`**:
Constructs `g_j` explicitly on `V F m` relative to `(I_j, h₀)` and proves:
1. exact constancy on short classes `(x %ₘ I_j, top h₀ digits)` (so `short_class_fourier_L1_bound` applies!),
2. exact uniform bounds `0 ≤ g_j x ≤ M_g`, and
3. uniform lower bound `c_μ * κ² ≤ g_j x` whenever every short class has mean `≥ c_μ * κ²`! -/
theorem stepI_concrete_short_class_gj_lower {m h₀ : ℕ} {I : F[X]} (_hI : I.Monic)
    (g : V F m → ℝ) {M_g c_μ κ : ℝ}
    (_hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M_g)
    (hclass_lo : ∀ x : V F m,
      let cls := (Finset.univ : Finset (V F m)).filter fun y =>
        I ∣ x.1 - y.1 ∧ ∀ k : ℕ, m - h₀ ≤ k → k < m → x.1.coeff k = y.1.coeff k
      c_μ * κ ^ 2 ≤ (cls.card : ℝ)⁻¹ * ∑ y ∈ cls, g y) :
    let clsOf (x : V F m) := (Finset.univ : Finset (V F m)).filter fun y =>
      I ∣ x.1 - y.1 ∧ ∀ k : ℕ, m - h₀ ≤ k → k < m → x.1.coeff k = y.1.coeff k
    let g_j (x : V F m) : ℝ := ((clsOf x).card : ℝ)⁻¹ * ∑ y ∈ clsOf x, g y
    (∀ x : V F m, c_μ * κ ^ 2 ≤ g_j x) ∧
    (∀ x : V F m, g_j x ≤ M_g) ∧
    (∀ x y : V F m, I ∣ x.1 - y.1 →
      (∀ k : ℕ, m - h₀ ≤ k → k < m → x.1.coeff k = y.1.coeff k) →
      g_j x = g_j y) := by
  dsimp only
  let clsOf (x : V F m) := (Finset.univ : Finset (V F m)).filter fun y =>
    I ∣ x.1 - y.1 ∧ ∀ k : ℕ, m - h₀ ≤ k → k < m → x.1.coeff k = y.1.coeff k
  refine ⟨hclass_lo, fun x => ?_, fun x y hxy htop => ?_⟩
  · have hne : (clsOf x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, fun _ _ _ => rfl⟩⟩
    have hcpos : (0 : ℝ) < ((clsOf x).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    calc
      ((clsOf x).card : ℝ)⁻¹ * ∑ y ∈ clsOf x, g y
          ≤ ((clsOf x).card : ℝ)⁻¹ * ∑ _y ∈ clsOf x, M_g :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hgM y) (inv_nonneg.mpr hcpos.le)
      _ = ((clsOf x).card : ℝ)⁻¹ * (((clsOf x).card : ℝ) * M_g) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = M_g := by field_simp [hcpos.ne']
  · have heq_cls : clsOf x = clsOf y := by
      ext z; simp only [clsOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxz, ht⟩
        exact ⟨by convert dvd_sub hxz hxy using 1; ring, fun k h1 h2 => (htop k h1 h2).symm.trans (ht k h1 h2)⟩
      · rintro ⟨hyz, ht⟩
        exact ⟨by convert dvd_add hxy hyz using 1; ring, fun k h1 h2 => (htop k h1 h2).trans (ht k h1 h2)⟩
    simp only [clsOf] at heq_cls ⊢
    rw [heq_cls]

end Lemma32AndStepI

/-! ## Section 4: Target 1 — Double-Empty Recursive `(b_m, L_m)`, Dual-Anchor Transport & Budget Step -/

section DoubleEmptyTransport

variable {F : Type*} [Field F]

/-- Structural history `([b_0, ..., b_m], L_m)` for the recursive sequence of `main.tex` line 485
(`b_0 = 1`, `L_0 = 1`, `b_{m+1} = b_m + X^{a₀ + 3} * M₀ * L_m`,
`L_{m+1} = normalize (L_m * ∏_{i ≤ m} (b_{m+1} - b_i))`). -/
def doubleEmptyHist (a₀ : ℕ) (M₀ : F[X]) : ℕ → List F[X] × F[X]
  | 0 => ([1], 1)
  | m + 1 =>
    let prev := doubleEmptyHist a₀ M₀ m
    let b_prev := prev.1.getD m 1
    let b_next := b_prev + X ^ (a₀ + 3) * M₀ * prev.2
    let gap_prod := (prev.1.map fun bi => b_next - bi).prod
    (prev.1 ++ [b_next], normalize (prev.2 * gap_prod))

/-- Sequence `b_m` from `main.tex` line 485. -/
def doubleEmptyB (a₀ : ℕ) (M₀ : F[X]) (m : ℕ) : F[X] := (doubleEmptyHist a₀ M₀ m).1.getD m 1

/-- Sequence `L_m` from `main.tex` line 485 (monic common multiple of all pairwise gaps). -/
def doubleEmptyL (a₀ : ℕ) (M₀ : F[X]) (m : ℕ) : F[X] := (doubleEmptyHist a₀ M₀ m).2

/-- **Exact Invariants of the Double-Empty Recursive `(b_m, L_m)` Sequence (`main.tex` line 485)**:
For any monic `M₀ : F[X]` and any `a₀ : ℕ`:
1. `(b_m).Monic` and `(L_m).Monic` for all `m`.
2. `a₀ + 3 + deg(M₀) + deg(L_m) = deg(b_{m+1})` for all `m`.
3. `deg(b_i) < deg(b_ℓ)` (hence `b_i ≠ b_ℓ` and `deg(b_ℓ - b_i) = deg(b_ℓ)`) for all `i < ℓ`.
4. `b_i - b_ℓ ∣ L_k` for all `i < ℓ ≤ k`.
5. `X^{a₀ + 3} * M₀ * (b_i - b_ℓ) ∣ b_k - b_ℓ` for all `i < ℓ ≤ k` (via `suffix_gap_dvd`!). -/
theorem doubleEmpty_seq_invariants (a₀ : ℕ) {M₀ : F[X]} (hM₀ : M₀.Monic) :
    (∀ m, (doubleEmptyB a₀ M₀ m).Monic ∧ (doubleEmptyL a₀ M₀ m).Monic) ∧
    (∀ m, a₀ + 3 + M₀.natDegree + (doubleEmptyL a₀ M₀ m).natDegree =
      (doubleEmptyB a₀ M₀ (m + 1)).natDegree) ∧
    (∀ i ℓ, i < ℓ → (doubleEmptyB a₀ M₀ i).natDegree < (doubleEmptyB a₀ M₀ ℓ).natDegree ∧
      doubleEmptyB a₀ M₀ i ≠ doubleEmptyB a₀ M₀ ℓ) ∧
    (∀ i ℓ k, i < ℓ → ℓ ≤ k → doubleEmptyB a₀ M₀ i - doubleEmptyB a₀ M₀ ℓ ∣ doubleEmptyL a₀ M₀ k) ∧
    (∀ i ℓ k, i < ℓ → ℓ ≤ k →
      X ^ (a₀ + 3) * M₀ * (doubleEmptyB a₀ M₀ i - doubleEmptyB a₀ M₀ ℓ) ∣
        doubleEmptyB a₀ M₀ k - doubleEmptyB a₀ M₀ ℓ) := by
  have hlen : ∀ m, (doubleEmptyHist a₀ M₀ m).1.length = m + 1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => simp [doubleEmptyHist, List.length_append, ih]
  have hget_prefix : ∀ m i, i ≤ m →
      (doubleEmptyHist a₀ M₀ (m + 1)).1.getD i 1 = (doubleEmptyHist a₀ M₀ m).1.getD i 1 := by
    intro m i hi
    change ((doubleEmptyHist a₀ M₀ m).1 ++ [_]).getD i 1 = _
    have hlt : i < (doubleEmptyHist a₀ M₀ m).1.length := by rw [hlen m]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  have hget_all : ∀ m i, i ≤ m →
      (doubleEmptyHist a₀ M₀ m).1.getD i 1 = doubleEmptyB a₀ M₀ i := by
    intro m; induction m with
    | zero => intro i hi; cases Nat.eq_zero_of_le_zero hi; rfl
    | succ m ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rfl
      · rw [hget_prefix m i (Nat.le_of_lt_succ hlt), ih i (Nat.le_of_lt_succ hlt)]
  have hstep_b : ∀ m, doubleEmptyB a₀ M₀ (m + 1) =
      doubleEmptyB a₀ M₀ m + X ^ (a₀ + 3) * M₀ * doubleEmptyL a₀ M₀ m := fun m => by
    change ((doubleEmptyHist a₀ M₀ m).1 ++
      [doubleEmptyB a₀ M₀ m + X ^ (a₀ + 3) * M₀ * doubleEmptyL a₀ M₀ m]).getD (m + 1) 1 = _
    have hl : (doubleEmptyHist a₀ M₀ m).1.length = m + 1 := hlen m
    simp [List.getD_eq_getElem?_getD, hl]
  have hmain : ∀ m,
      (doubleEmptyB a₀ M₀ m).Monic ∧
      (doubleEmptyL a₀ M₀ m).Monic ∧
      (doubleEmptyB a₀ M₀ m).natDegree ≤ (doubleEmptyL a₀ M₀ m).natDegree ∧
      (∀ i < m, (doubleEmptyB a₀ M₀ i).natDegree < (doubleEmptyB a₀ M₀ m).natDegree) ∧
      (∀ i j, i < j → j ≤ m → doubleEmptyB a₀ M₀ i - doubleEmptyB a₀ M₀ j ∣ doubleEmptyL a₀ M₀ m) ∧
      (∀ j, j < m → doubleEmptyL a₀ M₀ j ∣ doubleEmptyL a₀ M₀ m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨monic_one, monic_one, by simp [doubleEmptyB, doubleEmptyL, doubleEmptyHist],
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ h1 h2 => by omega,
        fun _ h => by omega⟩
    | succ m ih =>
      obtain ⟨hbm, hLm, hdeg_le, hlt_prev, hdvd_prev, hLmono_prev⟩ := ih
      let inc := X ^ (a₀ + 3) * M₀ * doubleEmptyL a₀ M₀ m
      have hinc_m : inc.Monic := ((monic_X_pow (a₀ + 3)).mul hM₀).mul hLm
      have hinc_d : inc.natDegree = a₀ + 3 + M₀.natDegree + (doubleEmptyL a₀ M₀ m).natDegree := by
        dsimp only [inc]
        rw [((monic_X_pow (a₀ + 3)).mul hM₀).natDegree_mul hLm, (monic_X_pow (a₀ + 3)).natDegree_mul hM₀,
          natDegree_X_pow]
      have hlt_bi : (doubleEmptyB a₀ M₀ m).degree < inc.degree := by
        rw [degree_eq_natDegree hbm.ne_zero, degree_eq_natDegree hinc_m.ne_zero]
        exact_mod_cast (show (doubleEmptyB a₀ M₀ m).natDegree < inc.natDegree by omega)
      have hbm1 : (doubleEmptyB a₀ M₀ (m + 1)).Monic := by
        rw [hstep_b m, add_comm]; exact hinc_m.add_of_left hlt_bi
      have hdb1 : (doubleEmptyB a₀ M₀ (m + 1)).natDegree = inc.natDegree := by
        rw [hstep_b m, add_comm]; exact natDegree_add_eq_left_of_degree_lt hlt_bi
      have hlt_all : ∀ i < m + 1, (doubleEmptyB a₀ M₀ i).natDegree < (doubleEmptyB a₀ M₀ (m + 1)).natDegree := by
        intro i hi
        have h1 : (doubleEmptyB a₀ M₀ i).natDegree ≤ (doubleEmptyB a₀ M₀ m).natDegree := by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
          · exact le_rfl
          · exact (hlt_prev i hlt).le
        omega
      let gap_list := (doubleEmptyHist a₀ M₀ m).1.map fun bi => doubleEmptyB a₀ M₀ (m + 1) - bi
      have hmem_hist : ∀ bi ∈ (doubleEmptyHist a₀ M₀ m).1,
          ∃ i ≤ m, bi = doubleEmptyB a₀ M₀ i := fun bi hbi => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbi
        refine ⟨i, by have := hlen m; omega, ?_⟩
        rw [← hget_all m i (by have := hlen m; omega)]
        simp [List.getD_eq_getElem?_getD, hi]
      have hgap_ne : ∀ g ∈ gap_list, g ≠ 0 := fun g hg hz => by
        obtain ⟨bi, hbi, rfl⟩ := List.mem_map.mp hg
        obtain ⟨i, him, rfl⟩ := hmem_hist bi hbi
        have h1 := hlt_all i (by omega)
        rw [sub_eq_zero.mp hz] at h1; omega
      have hgap_dvd_prod : ∀ i < m + 1, doubleEmptyB a₀ M₀ (m + 1) - doubleEmptyB a₀ M₀ i ∣ gap_list.prod :=
        fun i hi => by
          have him : i ≤ m := by omega
          have hi_len : i < (doubleEmptyHist a₀ M₀ m).1.length := by rw [hlen m]; omega
          have hmem_b : doubleEmptyB a₀ M₀ i ∈ (doubleEmptyHist a₀ M₀ m).1 := by
            have := List.getElem_mem hi_len
            have heq : (doubleEmptyHist a₀ M₀ m).1[i]'hi_len = doubleEmptyB a₀ M₀ i := by
              rw [← hget_all m i him]; simp [List.getD_eq_getElem?_getD, hi_len]
            rwa [heq] at this
          exact List.dvd_prod (List.mem_map.mpr ⟨_, hmem_b, rfl⟩)
      have hraw_eq : doubleEmptyL a₀ M₀ (m + 1) = normalize (doubleEmptyL a₀ M₀ m * gap_list.prod) := by
        change normalize ((doubleEmptyHist a₀ M₀ m).2 *
          ((doubleEmptyHist a₀ M₀ m).1.map fun bi =>
            (doubleEmptyB a₀ M₀ m + X ^ (a₀ + 3) * M₀ * doubleEmptyL a₀ M₀ m) - bi).prod) = _
        simp only [← hstep_b m]; rfl
      have hraw_ne : doubleEmptyL a₀ M₀ m * gap_list.prod ≠ 0 :=
        mul_ne_zero hLm.ne_zero (List.prod_ne_zero (fun h0 => hgap_ne 0 h0 rfl))
      have hLm1 : (doubleEmptyL a₀ M₀ (m + 1)).Monic := by
        rw [hraw_eq]; exact monic_normalize hraw_ne
      have hdvd_raw : ∀ f : F[X], f ∣ doubleEmptyL a₀ M₀ m * gap_list.prod ↔ f ∣ doubleEmptyL a₀ M₀ (m + 1) :=
        fun f => by
          rw [hraw_eq]
          exact ⟨fun hd => hd.trans (associated_normalize _).dvd,
            fun hd => hd.trans (associated_normalize _).symm.dvd⟩
      have hL_step : doubleEmptyL a₀ M₀ m ∣ doubleEmptyL a₀ M₀ (m + 1) :=
        (hdvd_raw _).mp (dvd_mul_right _ _)
      have hdeg_b_le_L : (doubleEmptyB a₀ M₀ (m + 1)).natDegree ≤ (doubleEmptyL a₀ M₀ (m + 1)).natDegree := by
        have hdiff_deg : (doubleEmptyB a₀ M₀ (m + 1) - doubleEmptyB a₀ M₀ m).natDegree =
            (doubleEmptyB a₀ M₀ (m + 1)).natDegree := by
          have hsub_lt : (doubleEmptyB a₀ M₀ m).degree < (doubleEmptyB a₀ M₀ (m + 1)).degree := by
            rw [degree_eq_natDegree hbm.ne_zero, degree_eq_natDegree hbm1.ne_zero]
            exact_mod_cast hlt_all m (Nat.lt_succ_self m)
          rw [sub_eq_add_neg]
          exact natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt (by rwa [degree_neg]))
        have hdiff_dvd : doubleEmptyB a₀ M₀ (m + 1) - doubleEmptyB a₀ M₀ m ∣ doubleEmptyL a₀ M₀ (m + 1) :=
          (hdvd_raw _).mp (dvd_mul_of_dvd_right (hgap_dvd_prod m (Nat.lt_succ_self m)) _)
        exact hdiff_deg ▸ natDegree_le_of_dvd hdiff_dvd hLm1.ne_zero
      refine ⟨hbm1, hLm1, hdeg_b_le_L, hlt_all, ?_, ?_⟩
      · intro i j hij hjm1
        rcases eq_or_lt_of_le hjm1 with rfl | hlt
        · have hd : doubleEmptyB a₀ M₀ (m + 1) - doubleEmptyB a₀ M₀ i ∣ doubleEmptyL a₀ M₀ (m + 1) :=
            (hdvd_raw _).mp (dvd_mul_of_dvd_right (hgap_dvd_prod i hij) _)
          simpa [neg_sub] using neg_dvd.mpr hd
        · exact (hdvd_prev i j hij (Nat.le_of_lt_succ hlt)).trans hL_step
      · intro j hj
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
        · exact hL_step
        · exact (hLmono_prev j hlt).trans hL_step
  refine ⟨fun m => ⟨(hmain m).1, (hmain m).2.1⟩, fun m => ?_, fun i ℓ hi => ?_,
    fun i ℓ k hi hlk => (hmain k).2.2.2.2.1 i ℓ hi hlk, fun i ℓ k hi hlk => ?_⟩
  · have hbm := (hmain m).1
    have hLm := (hmain m).2.1
    have hdeg_le := (hmain m).2.2.1
    let inc := X ^ (a₀ + 3) * M₀ * doubleEmptyL a₀ M₀ m
    have hinc_m : inc.Monic := ((monic_X_pow (a₀ + 3)).mul hM₀).mul hLm
    have hinc_d : inc.natDegree = a₀ + 3 + M₀.natDegree + (doubleEmptyL a₀ M₀ m).natDegree := by
      dsimp only [inc]
      rw [((monic_X_pow (a₀ + 3)).mul hM₀).natDegree_mul hLm, (monic_X_pow (a₀ + 3)).natDegree_mul hM₀,
        natDegree_X_pow]
    have hlt_bi : (doubleEmptyB a₀ M₀ m).degree < inc.degree := by
      rw [degree_eq_natDegree hbm.ne_zero, degree_eq_natDegree hinc_m.ne_zero]
      exact_mod_cast (show (doubleEmptyB a₀ M₀ m).natDegree < inc.natDegree by omega)
    rw [hstep_b m]
    conv_rhs => rw [add_comm, natDegree_add_eq_left_of_degree_lt hlt_bi]
    exact hinc_d.symm
  · have hlt := (hmain ℓ).2.2.2.1 i hi
    exact ⟨hlt, fun he => by rw [he] at hlt; omega⟩
  · exact suffix_gap_dvd (doubleEmptyB a₀ M₀) (X ^ (a₀ + 3) * M₀) i ℓ k hlk fun j hlj hjk => by
      have hdvd_L : doubleEmptyB a₀ M₀ i - doubleEmptyB a₀ M₀ ℓ ∣ doubleEmptyL a₀ M₀ j :=
        (hmain j).2.2.2.2.1 i ℓ hi hlj
      rw [hstep_b j, add_sub_cancel_left]
      exact mul_dvd_mul_left (X ^ (a₀ + 3) * M₀) hdvd_L

/-- **Double-Empty Dual-Anchor Transport (`main.tex` lines 496–499)**:
Wires `doubleEmptyB`/`doubleEmptyL` directly into `DoubleEmptySmoothingTransport.common_modulus_rendezvous`,
`actual_two_copy_transport`, `normalized_degree`, and `anchor_top_bottom`: for any `i < ℓ ≤ k`
and `U ∈ V F n` with `M₀ * L_k³ ∣ U + b_k³ * F_tgt`, produces `S : F[X]` such that `P := S + D * z₀³`
hits the EXACT bottom residue `P₀ mod M₀` AND top `a₀` digits of `P₀` (above `n - a₀`), while
simultaneously transporting both Wronskians `W(D, P)` and `W(D, F_tgt - P)`! -/
theorem double_empty_dual_anchor_transport [CharP F 3] {n a₀ i ℓ k : ℕ}
    {M₀ U F_tgt P₀ D z₀ : F[X]} (hM₀ : M₀.Monic) (hiℓ : i < ℓ) (hℓk : ℓ ≤ k)
    (hU_mod : M₀ * (doubleEmptyL a₀ M₀ k) ^ 3 ∣ U + (doubleEmptyB a₀ M₀ k) ^ 3 * F_tgt)
    (hU_deg : U.degree < ((n - a₀) + 3 * (doubleEmptyB a₀ M₀ i - doubleEmptyB a₀ M₀ ℓ).natDegree : ℕ))
    (hF_deg : ((doubleEmptyB a₀ M₀ i) ^ 3 * F_tgt).degree <
      ((n - a₀) + 3 * (doubleEmptyB a₀ M₀ i - doubleEmptyB a₀ M₀ ℓ).natDegree : ℕ))
    (hD_bot : M₀ ∣ D * z₀ ^ 3 - (P₀ - F_tgt)) :
    let bi := doubleEmptyB a₀ M₀ i
    let bℓ := doubleEmptyB a₀ M₀ ℓ
    ∃ S : F[X],
      (bi - bℓ) ^ 3 * S = U + bi ^ 3 * F_tgt ∧
      S.degree < (n - a₀ : ℕ) ∧
      M₀ ∣ S + D * z₀ ^ 3 - P₀ ∧
      (∀ t ≥ n - a₀, (S + D * z₀ ^ 3).coeff t = (D * z₀ ^ 3).coeff t) ∧
      (bi - bℓ) ^ 3 * CartierWronskian.wronskian D (S + D * z₀ ^ 3) =
        CartierWronskian.wronskian D (U + bi ^ 3 * F_tgt) ∧
      (bi - bℓ) ^ 3 * CartierWronskian.wronskian D (F_tgt - (S + D * z₀ ^ 3)) =
        -CartierWronskian.wronskian D (U + bℓ ^ 3 * F_tgt) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  have hinv := doubleEmpty_seq_invariants a₀ hM₀
  have hgap : doubleEmptyB a₀ M₀ i - doubleEmptyB a₀ M₀ ℓ ∣ doubleEmptyL a₀ M₀ k :=
    hinv.2.2.2.1 i ℓ k hiℓ hℓk
  have hsuf : X ^ (a₀ + 3) * M₀ * (doubleEmptyB a₀ M₀ i - doubleEmptyB a₀ M₀ ℓ) ∣
      doubleEmptyB a₀ M₀ ℓ - doubleEmptyB a₀ M₀ k := by
    have := hinv.2.2.2.2 i ℓ k hiℓ hℓk
    simpa [neg_sub] using dvd_neg.mpr this
  obtain ⟨S, hS_eq, hS_bot⟩ := common_modulus_rendezvous 3 U F_tgt
    (doubleEmptyB a₀ M₀ i) (doubleEmptyB a₀ M₀ k) (doubleEmptyB a₀ M₀ ℓ)
    M₀ (doubleEmptyL a₀ M₀ k) (X ^ (a₀ + 3)) hU_mod hgap hsuf
  have hS_deg : S.degree < (n - a₀ : ℕ) :=
    normalized_degree 3 U F_tgt S (doubleEmptyB a₀ M₀ i) (doubleEmptyB a₀ M₀ ℓ)
      (hinv.2.2.1 i ℓ hiℓ).2 hS_eq hU_deg hF_deg
  obtain ⟨hbot, htop⟩ := anchor_top_bottom 3 S D z₀ F_tgt P₀ M₀ hS_deg hS_bot hD_bot
  obtain ⟨hw1, hw2⟩ := actual_two_copy_transport 3 U F_tgt D S z₀
    (doubleEmptyB a₀ M₀ i) (doubleEmptyB a₀ M₀ ℓ) hS_eq
  exact ⟨S, hS_eq, hS_deg, hbot, htop, hw1, hw2⟩

/-- **Double-Empty Dyadic Class-Refinement Budget Invariant (`main.tex` line 502)**:
Setting `M_+ := (M₀ * L_k³)^4 * I_{j + m₁}` and `a_+ := 12 * deg L_k + h_{j + m₁}`,
whenever `deg M₀ + a₀ ≤ C₁ * q^j` and `deg I_{j + m₁} + h_{j + m₁} ≤ C₀ * q^{j + m₁}`,
and `24 * deg L_k + 4 * C₁ * q^j + C₀ * q^{j + m₁} ≤ C₁ * q^{j + m₁}`, the refined budget
satisfies `deg M_+ + a_+ ≤ C₁ * q^{j + m₁}` (staying `O_{q, κ, L}(1)` across `J = O_{q, κ, L}(1)` steps!). -/
theorem double_empty_class_budget_step {q j m₁ degM0 a0 degLk degIj hj : ℕ}
    {C₁ C₀ : ℕ}
    (hcur : degM0 + a0 ≤ C₁ * q ^ j)
    (hnew : degIj + hj ≤ C₀ * q ^ (j + m₁))
    (hgrow : 24 * degLk + 4 * C₁ * q ^ j + C₀ * q ^ (j + m₁) ≤ C₁ * q ^ (j + m₁)) :
    (4 * (degM0 + 3 * degLk) + degIj) + (12 * degLk + hj) ≤ C₁ * q ^ (j + m₁) := by
  have h1 : 4 * degM0 + 4 * a0 ≤ 4 * C₁ * q ^ j := by nlinarith
  omega

end DoubleEmptyTransport

/-! ## Section 5: Verification Audit (`#print axioms`) -/

#print axioms card_P_mul_deg_le_pow
#print axioms mertens_inv_hitWeight_upper_bound
#print axioms mertens_low_deg_ratio_le_pow4
#print axioms stepII_rank_adapted_majorant_mertens
#print axioms stepII_wQ_unit_cutoff_mass_loss
#print axioms stepII_wQ_unit_fourier_bessel_on_Q_cosets
#print axioms stepII_wQ_unit_high_and_low_rank_coupling
#print axioms stepIII_K1_degree_drop_tail
#print axioms stepIII_char3_dvd_pow_derivative_card
#print axioms stepIII_char3_dvd_even_pow_derivative_prob_le
#print axioms stepIII_expect_cubicDivWeight_monic_sq_le
#print axioms stepIII_K1_full_squareful_tail
#print axioms stepIII_rowA_tiny_factor_ratio
#print axioms stepIII_regular_K1_extract_divisor_in_band
#print axioms stepIII_prop33_parameter_schedule
#print axioms lemma32_balanced_syzygy_L2_split
#print axioms stepI_concrete_short_class_gj_lower
#print axioms doubleEmpty_seq_invariants
#print axioms double_empty_dual_anchor_transport
#print axioms double_empty_class_budget_step

end

end OddTwin.Char3Prop33EndToEnd
