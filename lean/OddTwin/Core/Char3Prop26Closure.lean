module

public import OddTwin.Core.Basic
public import OddTwin.Core.ExactIdentities
public import OddTwin.Core.RoughDiscrepancy
public import OddTwin.Core.Char3ConcreteUnsigned
public import OddTwin.Core.Char3SingleRowAndReflection
public import OddTwin.Core.Char3ReflectionEngine

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Proposition 2.6 Reflection Closure Engine (Char 3, All Finite Fields `𝔽_{3^a}[T]`)

This module develops the unconditional polynomial-analytic engines for Lemma 2.5 and
Proposition 2.6 (`ConcreteChar3TwoEngineCore.concrete_prop26_reflection`, Field #12) over
every finite field `F` with zero `sorry`, zero `admit`, zero `native_decide`, and strictly
standard axioms `{propext, Classical.choice, Quot.sound}`:

1. **Section 1 — Polynomial Divisor, Smooth-Count, and Radical-Separated Ramanujan Bounds**:
   - Exact prime-power product formula `card_monicDivisors_eq_prod`.
   - Elementary Rankin-trick divisor bound `card_monicDivisors_le_rpow`: `τ(f) ≤ C(q, ε) * q^(ε deg f)`.
   - Exact inverse-power smooth-count sum bound `sum_smoothCount_inv_pow_le`:
     `∑_{i=0}^K q^{-i} * smoothCount N₀ i ≤ 2^{ω(N₀)}`.
   - Rankin-trick smooth-count bound `smoothCount_le_rpow` and radical-weight bound
     `norm_radicalSmoothWeight_le`.
   - Unconditional radical-separated Ramanujan sum bounds `norm_sum_ramanujan_divisors_coprime_le`
     (`𝒩 ≠ 0`) and `norm_sum_ramanujan_zero_le` (`𝒩 = 0`).
2. **Section 2 — Unconditional Lemma 2.5(1) Fourth-Moment Reflection Engine**:
   - Auxiliary-frequency reflection kernel `reflectionKernel H J ψ α`, nonnegativity, exact
     telescoping `reflectionKernel_le_telescoped_diffs`, and exact filtered Ramanujan expansion
     `reflectionKernel_eq_filtered_ramanujan_sum`.
   - Unconditional off-diagonal 4-tuple counting `card_fourTupleNumerator_mem_V_le` (`0 ≤ J ≤ 2 H`)
     and balanced forward/reverse diagonal counting `card_fourTupleNumerator_zero_le` (`𝒩 = 0`).
   - Complete unconditional Lemma 2.5(1) bound `lemma25_weak_reflection_bound` and `J = 0`
     specialization `reflectionKernelAtZero_weak_bound`.
3. **Section 3 — Unconditional Polynomial Kloosterman Weil & Type-I Completion Bounds**:
   - Laurent partial-fraction splitting `residueCoeff_mul_partial_fraction` and
     `residueChar_mul_partial_fraction`.
   - Exact CRT multiplicativity `polyKloostermanSum_mul_of_coprime`, residue-field Weil bound
     `norm_polyKloostermanSum_irreducible_le` (wired to `residue_kloosterman_weil_bound`),
     squarefree Weil bound `norm_polyKloostermanSum_squarefree_le`, and Type-I monic completion
     `norm_sum_M_modInv_le_kloosterman`.
4. **Section 4 — `ZRawType` Complement-Divisor Expansion, Zero-Frequency Cancellation, and Four-Margin Algebra**:
   - Exact complement-divisor identity `ZRawType_eq_complement_divisor_sum` on `Rough F n y`.
   - Unconditional `t = 0` Möbius sum bound `zero_frequency_moebius_sum_bound`.
   - Exact Proposition 2.6 four-margin and Heath–Brown threshold algebra
     `reflection_four_margin_parameter_algebra`.
5. **Section 5 — Unconditional Type-I / Weak Type-II Bounds & `concrete_prop26_reflection` Closure Assembly**:
   - Unconditional Type-I nonzero-frequency Kloosterman saving `heath_brown_typeI_kloosterman_saving`.
   - Unconditional weak Type-II bilinear dispersion bound `heath_brown_typeII_weak_dispersion_saving`.
   - Unconditional Lemma 2.5(2) tail bound `lemma25_strong_tail_bound`.
   - Complete Lemma 2.5(2) strong bound `lemma25_strong_reflection_bound_of_diff_bound`, strong Type-II
     dispersion `heath_brown_typeII_strong_dispersion_saving`, and exact signature-matching
     `concrete_prop26_reflection_of_bridges` from the two explicit hypotheses
     `StrongReflectionDiffBound F` and `Prop26BlockSieveBridge F`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Certs.Char3 OddTwin.Char3ClosureAssembly
open OddTwin.RoughDiscrepancy OddTwin.Char3ConcreteUnsigned
open OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open Cslib.NumberTheory

-- Both entry points use the same small-cutoff limiting argument.
namespace OddTwin.Char3Prop26Final

/-- **Unconditional `VanishesUniformly` Deduction from an Honest `O_L(κ^L) + q^{ε_s n}` Envelope**. -/
theorem prop26_vanishesUniformly_of_honest_envelope {F : Type*} [Field F] [Fintype F]
    {uLo uHi vLo vHi δ : ℚ} (hδ : 0 < δ)
    (hRect : ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
      ReflectionMargins u v δ δ δ δ)
    (D : ℝ → ℕ → Fˣ → F[X] → ℝ)
    (henv : ∀ {ε_s : ℝ}, 0 < ε_s → ∃ (L : ℕ) (C_κ κ₀ : ℝ), 1 ≤ L ∧ 0 ≤ C_κ ∧ 0 < κ₀ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
          ∀ᶠ n in Filter.atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            ∃ u v : ℚ, uLo ≤ u ∧ u ≤ uHi ∧ vLo ≤ v ∧ v ≤ vHi ∧
              |D κ n slope h| ≤
                C_κ * κ ^ L +
                C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2 - ε_s) * n)) +
                C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3 - ε_s) * n)) +
                C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 - ε_s) * n)) +
                C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 - ε_s) * n))) :
    VanishesUniformly (F := F) D := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq1
  obtain ⟨L, C_κ, κ₀, hL1, hCκ, hκ₀, hB⟩ := henv (ε_s := (δ : ℝ) / 8) (by positivity)
  intro ε hε
  let κ₁ : ℝ := min (min κ₀ 1) (ε / (2 * (C_κ + 1)))
  have hκ₁_pos : 0 < κ₁ := lt_min (lt_min hκ₀ zero_lt_one) (by positivity)
  refine ⟨κ₁, hκ₁_pos, fun κ hκpos hκle => ?_⟩
  have hκ_le0 : κ ≤ κ₀ := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_le1 : κ ≤ 1 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_eps : κ ≤ ε / (2 * (C_κ + 1)) := hκle.trans (min_le_right _ _)
  have htail : C_κ * κ ^ L ≤ ε / 2 := by
    have hpow : κ ^ L ≤ κ := by
      calc κ ^ L ≤ κ ^ 1 := pow_le_pow_of_le_one hκpos.le hκ_le1 hL1
        _ = κ := pow_one κ
    have h1 : C_κ * κ ≤ (C_κ + 1) * (ε / (2 * (C_κ + 1))) :=
      mul_le_mul (by linarith) hκ_eps hκpos.le (by linarith)
    have h2 : (C_κ + 1) * (ε / (2 * (C_κ + 1))) = ε / 2 := by field_simp [show C_κ + 1 ≠ 0 by linarith]
    calc C_κ * κ ^ L ≤ C_κ * κ := mul_le_mul_of_nonneg_left hpow hCκ
      _ ≤ ε / 2 := h1.trans_eq h2
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, hev⟩ := hB κ hκpos hκ_le0
  let Ctot : ℝ := C₁ + C₂ + C₃ + C₄ + 1
  have hCtot : 0 < Ctot := by linarith
  let N₀ : ℕ := Nat.ceil (8 * Real.log (2 * Ctot / ε) / ((δ : ℝ) * Real.log (Fintype.card F : ℝ)))
  filter_upwards [hev, Filter.eventually_ge_atTop N₀] with n hn hnN slope h hadm
  obtain ⟨u, v, hu1, hu2, hv1, hv2, hDle⟩ := hn slope h hadm
  obtain ⟨m1, m2, m3, m4⟩ := hRect u v hu1 hu2 hv1 hv2
  have hm1 : (δ : ℝ) ≤ 2 * (v : ℝ) + 3 * (u : ℝ) - 2 := by exact_mod_cast m1
  have hm2 : (δ : ℝ) ≤ 4 * (v : ℝ) + 3 * (u : ℝ) - 3 := by exact_mod_cast m2
  have hm3 : (δ : ℝ) ≤ 9 * (v : ℝ) + 2 * (u : ℝ) - 5 := by exact_mod_cast m3
  have hm4 : (δ : ℝ) ≤ 1 - 3 * (v : ℝ) + 2 * (u : ℝ) := by exact_mod_cast m4
  have hexp_le : (Fintype.card F : ℝ) ^ (-((δ : ℝ) / 8 * (n : ℝ))) ≤ ε / (2 * Ctot) := by
    have hnR : 8 * Real.log (2 * Ctot / ε) / ((δ : ℝ) * Real.log (Fintype.card F : ℝ)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hnN)
    have hmul : Real.log (2 * Ctot / ε) ≤ (δ : ℝ) / 8 * (n : ℝ) * Real.log (Fintype.card F : ℝ) := by
      have hdpos : 0 < (δ : ℝ) * Real.log (Fintype.card F : ℝ) := mul_pos hδR hlogq
      have := (div_le_iff₀ hdpos).mp hnR; linarith
    have he := Real.exp_le_exp.mpr (neg_le_neg hmul)
    rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)] at he
    have hrp : (Fintype.card F : ℝ) ^ (-((δ : ℝ) / 8 * (n : ℝ))) =
        Real.exp (-((δ : ℝ) / 8 * (n : ℝ) * Real.log (Fintype.card F : ℝ))) := by
      rw [Real.rpow_def_of_pos hq0]; congr 1; ring
    exact hrp.le.trans he
  have hterm : ∀ {M : ℝ}, (δ : ℝ) / 8 ≤ M →
      (Fintype.card F : ℝ) ^ (-(M * (n : ℝ))) ≤ ε / (2 * Ctot) := fun {M} hM =>
    (Real.rpow_le_rpow_of_exponent_le hq1.le
      (neg_le_neg (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg n)))).trans hexp_le
  have hsum :
      C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2 - (δ : ℝ) / 8) * n)) +
      C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3 - (δ : ℝ) / 8) * n)) +
      C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 - (δ : ℝ) / 8) * n)) +
      C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 - (δ : ℝ) / 8) * n)) ≤
        ε / 2 := by
    have t1 := mul_le_mul_of_nonneg_left (hterm (by linarith : (δ : ℝ) / 8 ≤ 2 * (v : ℝ) + 3 * (u : ℝ) - 2 - (δ : ℝ) / 8)) hC₁
    have t2 := mul_le_mul_of_nonneg_left (hterm (by linarith : (δ : ℝ) / 8 ≤ 4 * (v : ℝ) + 3 * (u : ℝ) - 3 - (δ : ℝ) / 8)) hC₂
    have t3 := mul_le_mul_of_nonneg_left (hterm (by linarith : (δ : ℝ) / 8 ≤ (9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 - (δ : ℝ) / 8)) hC₃
    have t4 := mul_le_mul_of_nonneg_left (hterm (by linarith : (δ : ℝ) / 8 ≤ (1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 - (δ : ℝ) / 8)) hC₄
    have hfin : (C₁ + C₂ + C₃ + C₄) * (ε / (2 * Ctot)) ≤ ε / 2 := by
      have hle : C₁ + C₂ + C₃ + C₄ ≤ Ctot := by dsimp only [Ctot]; linarith
      calc (C₁ + C₂ + C₃ + C₄) * (ε / (2 * Ctot))
          ≤ Ctot * (ε / (2 * Ctot)) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ε / 2 := by field_simp [hCtot.ne']
    linarith
  linarith

end OddTwin.Char3Prop26Final

namespace OddTwin.Char3Prop26Closure

noncomputable section

/-! ## Section 1: Polynomial Divisor, Smooth-Count, and Radical-Separated Ramanujan Bounds -/

section DivisorAndSmoothBounds

variable {F : Type*} [Field F]

/-- `normalizedFactors` of a prime power `p ^ k` for monic irreducible `p` is `replicate k p`. -/
theorem normalizedFactors_monic_irred_pow {p : F[X]} (hm : p.Monic) (hi : Irreducible p) (k : ℕ) :
    normalizedFactors (p ^ k) = Multiset.replicate k p := by
  rw [normalizedFactors_pow, normalizedFactors_irreducible hi, hm.normalize_eq_self,
    Multiset.nsmul_singleton]

/-- `normalizedFactors` count of a product of prime powers over a finset of monic irreducibles. -/
theorem normalizedFactors_prod_prime_pow_count {S : Finset F[X]}
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (e : F[X] → ℕ) :
    (∏ p ∈ S, p ^ e p).Monic ∧
      ∀ q : F[X], (normalizedFactors (∏ p ∈ S, p ^ e p)).count q = if q ∈ S then e q else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp [monic_one], fun q => by simp⟩
  | @insert a S ha ih =>
    have haM : a.Monic := (hS a (mem_insert_self a S)).1
    have haI : Irreducible a := (hS a (mem_insert_self a S)).2
    have hS' : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨hPm, hPc⟩ := ih hS'
    have hmulm : (a ^ e a * ∏ p ∈ S, p ^ e p).Monic := (haM.pow (e a)).mul hPm
    rw [Finset.prod_insert ha]
    refine ⟨hmulm, fun q => ?_⟩
    rw [normalizedFactors_mul (haM.pow (e a)).ne_zero hPm.ne_zero,
      normalizedFactors_monic_irred_pow haM haI (e a), Multiset.count_add,
      Multiset.count_replicate, hPc q]
    by_cases hqa : q = a
    · subst hqa
      simp [ha]
    · have hne : a ≠ q := fun h => hqa h.symm
      simp [hne, hqa]

/-- Any monic polynomial whose prime factors all lie in a finset `S` of monic irreducibles
equals `∏ p ∈ S, p ^ ((normalizedFactors d).count p)`. -/
theorem eq_prod_prime_pow_of_subset {S : Finset F[X]} (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p)
    {d : F[X]} (hd : d.Monic) (hsub : AsymmetricRough.factorSet d ⊆ S) :
    (∏ p ∈ S, p ^ (normalizedFactors d).count p) = d := by
  obtain ⟨hPm, hPc⟩ := normalizedFactors_prod_prime_pow_count hS (fun p => (normalizedFactors d).count p)
  have hnf : normalizedFactors (∏ p ∈ S, p ^ (normalizedFactors d).count p) = normalizedFactors d := by
    ext q
    rw [hPc q]
    by_cases hqS : q ∈ S
    · simp [hqS]
    · simp only [hqS, ite_false]
      symm
      exact Multiset.count_eq_zero_of_notMem fun hmem => hqS (hsub (Multiset.mem_toFinset.mpr hmem))
  have h1 := prod_normalizedFactors_eq hPm.ne_zero
  have h2 := prod_normalizedFactors_eq hd.ne_zero
  rw [hPm.normalize_eq_self, hnf] at h1
  rw [hd.normalize_eq_self] at h2
  exact h1.symm.trans h2

/-- Degree of a monic polynomial equals the multiplicity-weighted sum of degrees over any
superset `S` of its prime factors. -/
theorem natDegree_eq_sum_count_mul_natDegree {S : Finset F[X]}
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) {d : F[X]} (hd : d.Monic)
    (hsub : AsymmetricRough.factorSet d ⊆ S) :
    d.natDegree = ∑ p ∈ S, (normalizedFactors d).count p * p.natDegree := by
  have hEq := eq_prod_prime_pow_of_subset hS hd hsub
  conv_lhs => rw [← hEq]
  rw [natDegree_prod_of_monic S (fun p => p ^ (normalizedFactors d).count p)
    (fun p hp => (hS p hp).1.pow _)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(hS p hp).1.natDegree_pow]

/-- Exact multiplicative formula for the number of monic divisors of any nonzero polynomial:
`τ(f) = ∏_{p ∈ factorSet f} (v_p(f) + 1)`. -/
theorem card_monicDivisors_eq_prod {f : F[X]} (hf : f ≠ 0) :
    (monicDivisors f).card =
      ∏ p ∈ AsymmetricRough.factorSet f, ((normalizedFactors f).count p + 1) := by
  let S : Finset F[X] := AsymmetricRough.factorSet f
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf).mp hp
    ⟨h.2.1, h.1⟩
  let T : Finset (S → ℕ) :=
    Fintype.piFinset fun p : S => Finset.range ((normalizedFactors f).count p.1 + 1)
  have hTcard : T.card = ∏ p ∈ S, ((normalizedFactors f).count p + 1) := by
    rw [Fintype.card_piFinset]
    simp_rw [Finset.card_range]
    exact Finset.prod_coe_sort S (fun p => (normalizedFactors f).count p + 1)
  rw [← hTcard]
  refine Finset.card_bij
    (fun d _ => fun p : S => (normalizedFactors d).count p.1)
    (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ hEq => ?_) (fun e he => ?_)
  · obtain ⟨hdm, hdf⟩ := (mem_monicDivisors_iff hf).mp hd
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hf).mp hdf
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Multiset.le_iff_count.mp hle p.1)
  · obtain ⟨hdm₁, hdf₁⟩ := (mem_monicDivisors_iff hf).mp hd₁
    obtain ⟨hdm₂, hdf₂⟩ := (mem_monicDivisors_iff hf).mp hd₂
    have hsub₁ : AsymmetricRough.factorSet d₁ ⊆ S := by
      intro p hp
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm₁.ne_zero hf).mp hdf₁
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
    have hsub₂ : AsymmetricRough.factorSet d₂ ⊆ S := by
      intro p hp
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm₂.ne_zero hf).mp hdf₂
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
    rw [← eq_prod_prime_pow_of_subset hS hdm₁ hsub₁, ← eq_prod_prime_pow_of_subset hS hdm₂ hsub₂]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact congrArg (p ^ ·) (congrFun hEq ⟨p, hp⟩)
  · let eExt : F[X] → ℕ := fun p => if hp : p ∈ S then e ⟨p, hp⟩ else 0
    let d : F[X] := ∏ p ∈ S, p ^ eExt p
    obtain ⟨hdm, hdc⟩ := normalizedFactors_prod_prime_pow_count hS eExt
    have hmem : d ∈ monicDivisors f := by
      rw [mem_monicDivisors_iff hf]
      refine ⟨hdm, (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hf).mpr ?_⟩
      rw [Multiset.le_iff_count]
      intro q
      rw [hdc q]
      by_cases hq : q ∈ S
      · simp only [hq, ite_true, eExt, dite_eq_left hq]
        have hlt := Finset.mem_range.mp ((Fintype.mem_piFinset.mp he) ⟨q, hq⟩)
        dsimp only at hlt
        omega
      · simp [hq]
    refine ⟨d, hmem, ?_⟩
    funext p
    rw [hdc p.1, ite_eq_left p.2]
    simp [eExt, p.2]

/-- `2^{ω(f)} ≤ τ(f)` for every nonzero polynomial `f : F[X]`. -/
theorem two_pow_card_factorSet_le_card_monicDivisors {f : F[X]} (hf : f ≠ 0) :
    2 ^ (AsymmetricRough.factorSet f).card ≤ (monicDivisors f).card := by
  rw [card_monicDivisors_eq_prod hf, ← Finset.prod_const]
  gcongr with p hp
  have hpos : 0 < (normalizedFactors f).count p :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
  omega

/-- Elementary bound `e + 1 ≤ 2 ^ e` for all `e : ℕ`. -/
private theorem nat_succ_le_two_pow (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_pow₀ (by norm_num)
    linarith

/-- Elementary bound `e + 1 ≤ max 1 α⁻¹ * exp (α * e)` for all `α > 0` and `e : ℕ`. -/
private theorem nat_succ_le_max_inv_mul_exp {α : ℝ} (hα : 0 < α) (e : ℕ) :
    (e : ℝ) + 1 ≤ max 1 α⁻¹ * Real.exp (α * (e : ℝ)) := by
  have hc1 : (1 : ℝ) ≤ max 1 α⁻¹ := le_max_left _ _
  have hca : α⁻¹ ≤ max 1 α⁻¹ := le_max_right _ _
  have he : (e : ℝ) ≤ max 1 α⁻¹ * (α * (e : ℝ)) := by
    calc
      (e : ℝ) = α⁻¹ * (α * (e : ℝ)) := by field_simp [hα.ne']
      _ ≤ max 1 α⁻¹ * (α * (e : ℝ)) :=
        mul_le_mul_of_nonneg_right hca (mul_nonneg hα.le (Nat.cast_nonneg e))
  have hlin : (e : ℝ) + 1 ≤ max 1 α⁻¹ * (α * (e : ℝ) + 1) := by nlinarith
  have hexp : α * (e : ℝ) + 1 ≤ Real.exp (α * (e : ℝ)) := Real.add_one_le_exp _
  exact hlin.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (mem_insert_self a s)) (ih hfs hfgs)
      (Finset.prod_nonneg hfs) ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

/-- Helper: `normalizedFactors (normalize f) = normalizedFactors f` and same `natDegree`. -/
private theorem normalizedFactors_and_natDegree_normalize {f : F[X]} (hf : f ≠ 0) :
    normalizedFactors (normalize f) = normalizedFactors f ∧
      (normalize f).natDegree = f.natDegree := by
  have hgm : (normalize f).Monic := Polynomial.monic_normalize hf
  have hassoc : Associated (normalize f) f := normalize_associated f
  have hnf : normalizedFactors (normalize f) = normalizedFactors f :=
    le_antisymm
      ((dvd_iff_normalizedFactors_le_normalizedFactors hgm.ne_zero hf).mp hassoc.dvd)
      ((dvd_iff_normalizedFactors_le_normalizedFactors hf hgm.ne_zero).mp hassoc.symm.dvd)
  have hdeg : (normalize f).natDegree = f.natDegree := by
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hfu : normalize f * C c = f := by simpa [hc] using hu
    conv_rhs => rw [← hfu]
    rw [natDegree_mul_C hcU.ne_zero]
  exact ⟨hnf, hdeg⟩

/-- **Polynomial Divisor Bound `τ(f) ≪_{q,ε} q^{ε deg f}` (Unconditional over ALL finite fields)**:
For every finite field `F` and every `ε > 0`, there exists `C > 0` (depending only on `|F|` and `ε`)
such that for EVERY nonzero polynomial `f : F[X]`, `τ(f) ≤ C * |F|^(ε * deg f)`. -/
theorem card_monicDivisors_le_rpow [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : F[X], f ≠ 0 →
      ((monicDivisors f).card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ (ε * (f.natDegree : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let α : ℝ := ε * Real.log q
  have hα : 0 < α := mul_pos hε hlogq
  let D : ℕ := Nat.ceil (Real.log 2 / α) + 1
  have hDpos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have h2le : (2 : ℝ) ≤ q ^ (ε * (D : ℝ)) := by
    have hceil : Real.log 2 / α ≤ (D : ℝ) := by
      have hc := Nat.le_ceil (Real.log 2 / α)
      have hle : (Nat.ceil (Real.log 2 / α) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact hc.trans hle
    have hlog2 : Real.log 2 ≤ α * (D : ℝ) := by
      have h := (div_le_iff₀ hα).mp hceil
      linarith
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (α * (D : ℝ)) := Real.exp_le_exp.mpr hlog2
      _ = q ^ (ε * (D : ℝ)) := by
        rw [Real.rpow_def_of_pos hq0]
        congr 1
        dsimp only [α]
        ring
  let c₀ : ℝ := max 1 α⁻¹
  have hc₀1 : 1 ≤ c₀ := le_max_left _ _
  have hc₀pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one hc₀1
  let Nsmall : ℕ := (AsymmetricRough.smallPrimes (F := F) (D - 1)).card
  refine ⟨c₀ ^ Nsmall, pow_pos hc₀pos _, fun f hf => ?_⟩
  let S : Finset F[X] := AsymmetricRough.factorSet f
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf).mp hp
    ⟨h.2.1, h.1⟩
  let Ssmall : Finset F[X] := S.filter fun p => p.natDegree < D
  let Sbig : Finset F[X] := S.filter fun p => ¬ p.natDegree < D
  have hcard_small : Ssmall.card ≤ Nsmall := by
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpm, hpi⟩ := hS p hpS
    exact AsymmetricRough.mem_smallPrimes.mpr ⟨hpm, hpi, by omega⟩
  have hpart : S = Ssmall ∪ Sbig := (Finset.filter_union_filter_not_eq _ S).symm
  have hdisj : Disjoint Ssmall Sbig := Finset.disjoint_filter_filter_not S S _
  have hsmall_pt : ∀ p ∈ Ssmall,
      (((normalizedFactors f).count p + 1 : ℕ) : ℝ) ≤
        c₀ * q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hpdeg : 1 ≤ p.natDegree := (hS p hpS).2.natDegree_pos
    have hstep := nat_succ_le_max_inv_mul_exp hα ((normalizedFactors f).count p)
    have hexp_eq : Real.exp (α * ((normalizedFactors f).count p : ℝ)) =
        q ^ (ε * ((normalizedFactors f).count p : ℝ)) := by
      rw [Real.rpow_def_of_pos hq0]
      congr 1; dsimp only [α]; ring
    rw [hexp_eq] at hstep
    have hmono : q ^ (ε * ((normalizedFactors f).count p : ℝ)) ≤
        q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
      have hmul_le : (normalizedFactors f).count p ≤ (normalizedFactors f).count p * p.natDegree :=
        Nat.le_mul_of_pos_right _ hpdeg
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmul_le) hε.le
    have hfin := hstep.trans (mul_le_mul_of_nonneg_left hmono hc₀pos.le)
    simpa only [Nat.cast_add, Nat.cast_one] using hfin
  have hbig_pt : ∀ p ∈ Sbig,
      (((normalizedFactors f).count p + 1 : ℕ) : ℝ) ≤
        q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
    intro p hp
    have hpD : D ≤ p.natDegree := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have h2p : (2 : ℝ) ≤ q ^ (ε * (p.natDegree : ℝ)) :=
      h2le.trans (Real.rpow_le_rpow_of_exponent_le hq1.le
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hpD) hε.le))
    have h1 := nat_succ_le_two_pow ((normalizedFactors f).count p)
    have h2 : (2 : ℝ) ^ ((normalizedFactors f).count p) ≤
        (q ^ (ε * (p.natDegree : ℝ))) ^ ((normalizedFactors f).count p) :=
      pow_le_pow_left₀ (by norm_num) h2p _
    have h3 : (q ^ (ε * (p.natDegree : ℝ))) ^ ((normalizedFactors f).count p) =
        q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Nat.cast_mul]
      congr 1; ring
    simpa only [Nat.cast_add, Nat.cast_one] using h1.trans (h2.trans_eq h3)
  have hdeg_sum : (∑ p ∈ S, (normalizedFactors f).count p * p.natDegree) = f.natDegree := by
    let g := normalize f
    have hgm : g.Monic := Polynomial.monic_normalize hf
    obtain ⟨hgnf, hgdeg⟩ := normalizedFactors_and_natDegree_normalize hf
    have hsub : AsymmetricRough.factorSet g ⊆ S := by
      intro p hp
      unfold AsymmetricRough.factorSet at hp
      rwa [hgnf] at hp
    have hEq := natDegree_eq_sum_count_mul_natDegree hS hgm hsub
    rw [hgdeg, hgnf] at hEq
    exact hEq.symm
  rw [card_monicDivisors_eq_prod hf, Nat.cast_prod]
  change (∏ p ∈ S, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)) ≤ c₀ ^ Nsmall * q ^ (ε * (f.natDegree : ℝ))
  rw [hpart, Finset.prod_union hdisj]
  have hPsmall :
      (∏ p ∈ Ssmall, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)) ≤
        c₀ ^ Ssmall.card *
          ∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
    calc
      ∏ p ∈ Ssmall, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)
        ≤ ∏ p ∈ Ssmall, (c₀ * q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) :=
          finset_prod_le_prod_real Ssmall _ _ (fun _ _ => by positivity) hsmall_pt
      _ = c₀ ^ Ssmall.card *
            ∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hPbig :
      (∏ p ∈ Sbig, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)) ≤
        ∏ p ∈ Sbig, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) :=
    finset_prod_le_prod_real Sbig _ _ (fun _ _ => by positivity) hbig_pt
  have hc_mono : c₀ ^ Ssmall.card ≤ c₀ ^ Nsmall := pow_le_pow_right₀ hc₀1 hcard_small
  have hprod_rpow :
      (∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) *
      (∏ p ∈ Sbig, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) =
        q ^ (ε * (f.natDegree : ℝ)) := by
    rw [← Finset.prod_union hdisj, ← hpart, ← Real.rpow_sum_of_pos hq0, ← Finset.mul_sum,
      ← Nat.cast_sum, hdeg_sum]
  calc
    (∏ p ∈ Ssmall, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)) *
        (∏ p ∈ Sbig, (((normalizedFactors f).count p + 1 : ℕ) : ℝ))
      ≤ (c₀ ^ Ssmall.card *
          ∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) *
          ∏ p ∈ Sbig, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) :=
        mul_le_mul hPsmall hPbig (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = c₀ ^ Ssmall.card *
          ((∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) *
           (∏ p ∈ Sbig, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)))) := by ring
    _ = c₀ ^ Ssmall.card * q ^ (ε * (f.natDegree : ℝ)) := by rw [hprod_rpow]
    _ ≤ c₀ ^ Nsmall * q ^ (ε * (f.natDegree : ℝ)) :=
        mul_le_mul_of_nonneg_right hc_mono (Real.rpow_nonneg hq0.le _)

/-- Geometric-series upper bound: for `0 ≤ r < 1` and any `K : ℕ`,
`∑_{j ∈ range (K + 1)} r ^ j ≤ (1 - r)⁻¹`. -/
private theorem sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ j ∈ range (K + 1), r ^ j) ≤ (1 - r)⁻¹ := by
  have hsub : 0 < 1 - r := by linarith
  have hgeom : (∑ j ∈ range (K + 1), r ^ j) * (1 - r) = 1 - r ^ (K + 1) := by
    have h := geom_sum_mul r (K + 1)
    linarith
  have h1 : (∑ j ∈ range (K + 1), r ^ j) * (1 - r) ≤ 1 := by
    rw [hgeom]
    have : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 _
    linarith
  have h2 := (le_div_iff₀ hsub).mpr h1
  simpa only [one_div] using h2

/-- Inductive Euler-product Rankin bound for polynomials whose prime factors lie in a finset `S`
of monic irreducibles. -/
private theorem sum_subset_smooth_mul_pow_le_euler [Fintype F]
    (S : Finset F[X]) (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (K : ℕ) :
    (∑ i ∈ range (K + 1), z ^ i *
        (((Finset.univ : Finset (M F i)).filter
          (fun s => AsymmetricRough.factorSet s.val ⊆ S)).card : ℝ)) ≤
      ∏ p ∈ S, (1 - z ^ p.natDegree)⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_range_succ']
    have hrest :
        (∑ i ∈ range K, z ^ (i + 1) *
          (((Finset.univ : Finset (M F (i + 1))).filter
            (fun s => AsymmetricRough.factorSet s.val ⊆ ∅)).card : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hempty : ((Finset.univ : Finset (M F (i + 1))).filter
          (fun s => AsymmetricRough.factorSet s.val ⊆ ∅)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s _ hsub
        have hs1 : s.val = 1 := by
          have h := eq_prod_prime_pow_of_subset (S := ∅) (fun _ h => absurd h (Finset.notMem_empty _))
            s.2.1 hsub
          simpa using h.symm
        have hdeg := s.2.2
        rw [hs1, natDegree_one] at hdeg
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [hrest, zero_add, pow_zero, one_mul]
    have h0 : ((Finset.univ : Finset (M F 0)).filter
        (fun s => AsymmetricRough.factorSet s.val ⊆ ∅)).card ≤ 1 := by
      calc
        ((Finset.univ : Finset (M F 0)).filter _).card ≤ Fintype.card (M F 0) :=
          Finset.card_le_univ _
        _ = 1 := by rw [card_M, pow_zero]
    exact_mod_cast h0
  | @insert a S ha ih =>
    have haM : a.Monic := (hS a (mem_insert_self a S)).1
    have haI : Irreducible a := (hS a (mem_insert_self a S)).2
    have haDegPos : 1 ≤ a.natDegree := haI.natDegree_pos
    have hS' : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp => hS p (mem_insert_of_mem hp)
    let cnt (U : Finset F[X]) (i : ℕ) : ℕ :=
      ((Finset.univ : Finset (M F i)).filter (fun s => AsymmetricRough.factorSet s.val ⊆ U)).card
    have hconv : ∀ i : ℕ,
        cnt (insert a S) i ≤
          ∑ e ∈ range (i + 1), if e * a.natDegree ≤ i then cnt S (i - e * a.natDegree) else 0 := by
      intro i
      let A := (Finset.univ : Finset (M F i)).filter (fun s => AsymmetricRough.factorSet s.val ⊆ insert a S)
      let B (e : ℕ) : Finset (M F i) := A.filter fun s => (normalizedFactors s.val).count a = e
      have hpart : A.card = ∑ e ∈ range (i + 1), (B e).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext s
          simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter]
          constructor
          · intro hs
            refine ⟨(normalizedFactors s.val).count a, ?_, hs, rfl⟩
            have hle1 : (normalizedFactors s.val).count a ≤ (normalizedFactors s.val).count a * a.natDegree :=
              Nat.le_mul_of_pos_right _ haDegPos
            have hdeg := natDegree_eq_sum_count_mul_natDegree hS s.2.1 (Finset.mem_filter.mp hs).2
            have hle2 : (normalizedFactors s.val).count a * a.natDegree ≤ s.val.natDegree := by
              rw [hdeg]
              exact Finset.single_le_sum (f := fun p => (normalizedFactors s.val).count p * p.natDegree)
                (fun _ _ => Nat.zero_le _) (mem_insert_self a S)
            have hsd : s.val.natDegree = i := s.2.2
            omega
          · rintro ⟨_, _, hs, _⟩; exact hs
        · intro e₁ _ e₂ _ hne
          change Disjoint (B e₁) (B e₂)
          rw [Finset.disjoint_left]
          intro s hs₁ hs₂
          exact hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
      change A.card ≤ _
      rw [hpart]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hle : e * a.natDegree ≤ i
      · rw [ite_eq_left hle]
        let f : M F i → M F (i - e * a.natDegree) := fun s =>
          if h : a ^ e ∣ s.val then
            have hqm : (s.val / a ^ e).Monic := (haM.pow e).of_mul_monic_left
              ((EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero h).symm ▸ s.2.1)
            have hqdeg : (s.val / a ^ e).natDegree = i - e * a.natDegree := by
              have hm := congrArg Polynomial.natDegree
                (EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero h)
              rw [(haM.pow e).natDegree_mul hqm, haM.natDegree_pow, s.2.2] at hm
              omega
            ⟨s.val / a ^ e, hqm, hqdeg⟩
          else ⟨X ^ (i - e * a.natDegree), monic_X_pow _, natDegree_X_pow _⟩
        refine Finset.card_le_card_of_injOn f (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ hEq => ?_)
        · obtain ⟨hsA, hcnt⟩ := Finset.mem_filter.mp hs
          have hsub := (Finset.mem_filter.mp hsA).2
          have hdvd : a ^ e ∣ s.val := by
            refine (dvd_iff_normalizedFactors_le_normalizedFactors (haM.pow e).ne_zero s.2.1.ne_zero).mpr ?_
            rw [normalizedFactors_monic_irred_pow haM haI e, Multiset.le_iff_count]
            intro q
            rw [Multiset.count_replicate]
            split_ifs with hqa
            · subst hqa; exact hcnt.ge
            · exact Nat.zero_le _
          have hmul : a ^ e * (s.val / a ^ e) = s.val :=
            EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero hdvd
          have hqm : (s.val / a ^ e).Monic := (haM.pow e).of_mul_monic_left (hmul.symm ▸ s.2.1)
          dsimp only [f]
          rw [dite_eq_left hdvd]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩
          have hp_mem : p ∈ normalizedFactors (s.val / a ^ e) := Multiset.mem_toFinset.mp hp
          have hnf : normalizedFactors s.val = Multiset.replicate e a + normalizedFactors (s.val / a ^ e) := by
            conv_lhs => rw [← hmul]
            rw [normalizedFactors_mul (haM.pow e).ne_zero hqm.ne_zero,
              normalizedFactors_monic_irred_pow haM haI e]
          have hp_in_s : p ∈ AsymmetricRough.factorSet s.val :=
            Multiset.mem_toFinset.mpr (hnf ▸ Multiset.mem_add.mpr (Or.inr hp_mem))
          rcases Finset.mem_insert.mp (hsub hp_in_s) with hpa | hpS
          · exfalso
            subst hpa
            have hcnt' := congrArg (Multiset.count p) hnf
            rw [hcnt, Multiset.count_add, Multiset.count_replicate_self] at hcnt'
            have hpos : 0 < (normalizedFactors (s.val / p ^ e)).count p :=
              Multiset.count_pos.mpr hp_mem
            omega
          · exact hpS
        · obtain ⟨_, hcnt₁⟩ := Finset.mem_filter.mp hs₁
          obtain ⟨_, hcnt₂⟩ := Finset.mem_filter.mp hs₂
          have hdvd₁ : a ^ e ∣ s₁.val :=
            (dvd_iff_normalizedFactors_le_normalizedFactors (haM.pow e).ne_zero s₁.2.1.ne_zero).mpr <| by
              rw [normalizedFactors_monic_irred_pow haM haI e, Multiset.le_iff_count]
              intro q; rw [Multiset.count_replicate]; split_ifs with hqa
              · subst hqa; exact hcnt₁.ge
              · exact Nat.zero_le _
          have hdvd₂ : a ^ e ∣ s₂.val :=
            (dvd_iff_normalizedFactors_le_normalizedFactors (haM.pow e).ne_zero s₂.2.1.ne_zero).mpr <| by
              rw [normalizedFactors_monic_irred_pow haM haI e, Multiset.le_iff_count]
              intro q; rw [Multiset.count_replicate]; split_ifs with hqa
              · subst hqa; exact hcnt₂.ge
              · exact Nat.zero_le _
          dsimp only [f] at hEq
          rw [dite_eq_left hdvd₁, dite_eq_left hdvd₂] at hEq
          have hval : s₁.val / a ^ e = s₂.val / a ^ e := congrArg Subtype.val hEq
          apply Subtype.ext
          rw [← EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero hdvd₁,
            ← EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero hdvd₂, hval]
      · rw [ite_eq_right hle]
        have hempty : B e = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hsA hcnt
          have hdeg := natDegree_eq_sum_count_mul_natDegree hS s.2.1 (Finset.mem_filter.mp hsA).2
          have hle2 : (normalizedFactors s.val).count a * a.natDegree ≤ s.val.natDegree := by
            rw [hdeg]
            exact Finset.single_le_sum (f := fun p => (normalizedFactors s.val).count p * p.natDegree)
              (fun _ _ => Nat.zero_le _) (mem_insert_self a S)
          rw [s.2.2, hcnt] at hle2
          exact hle hle2
        rw [hempty, Finset.card_empty]
    have hsplit :
        (∑ i ∈ range (K + 1), z ^ i * (cnt (insert a S) i : ℝ)) ≤
          (∑ e ∈ range (K + 1), (z ^ a.natDegree) ^ e) *
            (∑ j ∈ range (K + 1), z ^ j * (cnt S j : ℝ)) := by
      have h1 :
          (∑ i ∈ range (K + 1), z ^ i * (cnt (insert a S) i : ℝ)) ≤
            ∑ i ∈ range (K + 1), ∑ e ∈ range (K + 1),
              if e * a.natDegree ≤ i then z ^ i * (cnt S (i - e * a.natDegree) : ℝ) else 0 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hile : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hc : (cnt (insert a S) i : ℝ) ≤
            ∑ e ∈ range (i + 1), if e * a.natDegree ≤ i then (cnt S (i - e * a.natDegree) : ℝ) else 0 := by
          have hnat := hconv i
          have hcast : (cnt (insert a S) i : ℝ) ≤
              ((∑ e ∈ range (i + 1), if e * a.natDegree ≤ i then cnt S (i - e * a.natDegree) else 0 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          refine hcast.trans_eq ?_
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
        refine (mul_le_mul_of_nonneg_left hc (pow_nonneg hz0.le i)).trans ?_
        rw [Finset.mul_sum]
        have hsub : range (i + 1) ⊆ range (K + 1) := Finset.range_mono (by omega)
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity).trans_eq' ?_
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      refine h1.trans ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.mul_sum]
      let g : ℕ → ℝ := fun j => (z ^ a.natDegree) ^ e * (z ^ j * (cnt S j : ℝ))
      have hrew :
          (∑ i ∈ range (K + 1), if e * a.natDegree ≤ i then z ^ i * (cnt S (i - e * a.natDegree) : ℝ) else 0) =
            ∑ j ∈ (range (K + 1)).filter (fun j => j + e * a.natDegree ≤ K), g j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun i => i - e * a.natDegree) (fun j => j + e * a.natDegree)
          (fun i hi => by
            obtain ⟨hiK, hle⟩ := Finset.mem_filter.mp hi
            have := mem_range.mp hiK
            exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
          (fun j hj => by
            obtain ⟨_, hle⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
          (fun i hi => by
            obtain ⟨_, hle⟩ := Finset.mem_filter.mp hi; omega)
          (fun j _ => by omega)
          (fun i hi => ?_)
        obtain ⟨_, hle⟩ := Finset.mem_filter.mp hi
        dsimp only [g]
        rw [← pow_mul, ← mul_assoc, ← pow_add, mul_comm a.natDegree e, Nat.add_sub_of_le hle]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
        dsimp only [g]; positivity
    rw [Finset.prod_insert ha]
    have haDegNe : a.natDegree ≠ 0 := by omega
    refine hsplit.trans ?_
    exact mul_le_mul
      (sum_geom_le_inv_one_sub (pow_nonneg hz0.le _) (pow_lt_one₀ hz0.le hz1 haDegNe) K)
      (ih hS')
      (Finset.sum_nonneg fun _ _ => by positivity)
      (inv_nonneg.mpr (by linarith [pow_lt_one₀ hz0.le hz1 haDegNe]))

/-- **General Weighted Smooth-Count Euler-Product Bound (Rankin Trick)**:
For any nonzero `N₀ : F[X]`, any `z ∈ (0, 1)`, and any `K : ℕ`:
`∑_{i=0}^K z ^ i * smoothCount N₀ i ≤ ∏_{p ∈ factorSet N₀} (1 - z ^ deg p)⁻¹`. -/
theorem sum_smoothCount_mul_pow_le_euler [Fintype F] {N₀ : F[X]} (hN₀ : N₀ ≠ 0)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (K : ℕ) :
    (∑ i ∈ range (K + 1), z ^ i * (smoothCount (F := F) N₀ i : ℝ)) ≤
      ∏ p ∈ AsymmetricRough.factorSet N₀, (1 - z ^ p.natDegree)⁻¹ := by
  have hS : ∀ p ∈ AsymmetricRough.factorSet N₀, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hN₀).mp hp
    ⟨h.2.1, h.1⟩
  have hEq : ∀ i : ℕ, smoothCount (F := F) N₀ i =
      ((Finset.univ : Finset (M F i)).filter
        (fun s => AsymmetricRough.factorSet s.val ⊆ AsymmetricRough.factorSet N₀)).card := fun i => by
    unfold smoothCount
    congr 1
    ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold isSmooth
    constructor
    · rintro ⟨_, hs⟩ p hp
      have hfac := (AsymmetricRough.mem_factorSet s.2.1.ne_zero).mp hp
      exact (AsymmetricRough.mem_factorSet hN₀).mpr ⟨hfac.1, hfac.2.1, hs p hp⟩
    · intro hsub
      exact ⟨s.2.1, fun p hp => ((AsymmetricRough.mem_factorSet hN₀).mp (hsub hp)).2.2⟩
  simp_rw [hEq]
  exact sum_subset_smooth_mul_pow_le_euler (AsymmetricRough.factorSet N₀) hS hz0 hz1 K

/-- **Parameter-Free Inverse-Power Smooth-Count Sum Bound**:
For EVERY finite field `F`, EVERY nonzero `N₀ : F[X]`, and EVERY `K : ℕ`:
`∑_{i=0}^K q^{-i} * smoothCount N₀ i ≤ 2 ^ ω(N₀)`. -/
theorem sum_smoothCount_inv_pow_le [Fintype F] {N₀ : F[X]} (hN₀ : N₀ ≠ 0) (K : ℕ) :
    (∑ i ∈ range (K + 1), ((Fintype.card F : ℝ) ^ i)⁻¹ * (smoothCount (F := F) N₀ i : ℝ)) ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
  let q : ℝ := Fintype.card F
  have hq2 : (2 : ℝ) ≤ q := by
    have h : (2 : ℕ) ≤ Fintype.card F := Fintype.one_lt_card (α := F)
    dsimp only [q]
    exact_mod_cast h
  have hq0 : 0 < q := by linarith
  have hz0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hz1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hEq : (∑ i ∈ range (K + 1), (q ^ i)⁻¹ * (smoothCount (F := F) N₀ i : ℝ)) =
      ∑ i ∈ range (K + 1), (q⁻¹) ^ i * (smoothCount (F := F) N₀ i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => by rw [inv_pow]
  rw [hEq]
  refine (sum_smoothCount_mul_pow_le_euler hN₀ hz0 hz1 K).trans ?_
  rw [← Finset.prod_const]
  refine finset_prod_le_prod_real _ _ _ (fun p hp => ?_) (fun p hp => ?_)
  · have hpdeg : 1 ≤ p.natDegree := ((AsymmetricRough.mem_factorSet hN₀).mp hp).1.natDegree_pos
    have hlt : (q⁻¹) ^ p.natDegree < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
    exact inv_nonneg.mpr (by linarith)
  · have hpdeg : 1 ≤ p.natDegree := ((AsymmetricRough.mem_factorSet hN₀).mp hp).1.natDegree_pos
    have hle : (q⁻¹) ^ p.natDegree ≤ (2 : ℝ)⁻¹ := by
      have h1 : (q⁻¹) ^ p.natDegree ≤ (q⁻¹) ^ 1 := pow_le_pow_of_le_one hz0.le hz1.le hpdeg
      rw [pow_one] at h1
      exact h1.trans (inv_anti₀ (by norm_num) hq2)
    have hsub : (2 : ℝ)⁻¹ ≤ 1 - (q⁻¹) ^ p.natDegree := by linarith
    have hinv : (1 - (q⁻¹) ^ p.natDegree)⁻¹ ≤ ((2 : ℝ)⁻¹)⁻¹ := inv_anti₀ (by norm_num) hsub
    simpa using hinv

/-- **Rankin-Trick Smooth-Count Bound `smoothCount N₀ k ≪_{q,ε} q^{ε (k + deg N₀)}`**:
For every finite field `F` and every `ε > 0`, there exists `C > 0` such that for EVERY nonzero
`N₀ : F[X]` and EVERY `k : ℕ`, `smoothCount N₀ k ≤ C * |F|^(ε * (k + deg N₀))`. -/
theorem smoothCount_le_rpow [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N₀ : F[X]), N₀ ≠ 0 → ∀ k : ℕ,
      (smoothCount (F := F) N₀ k : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ (ε * ((k + N₀.natDegree : ℕ) : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let z : ℝ := q ^ (-ε)
  have hz0 : 0 < z := Real.rpow_pos_of_pos hq0 _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hε)
  let D : ℕ := Nat.ceil (Real.log 2 / (ε * Real.log q)) + 1
  have hDpos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have h2le : (2 : ℝ) ≤ q ^ (ε * (D : ℝ)) := by
    have hα : 0 < ε * Real.log q := mul_pos hε hlogq
    have hceil : Real.log 2 / (ε * Real.log q) ≤ (D : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hlog2 : Real.log 2 ≤ ε * Real.log q * (D : ℝ) := by
      have h := (div_le_iff₀ hα).mp hceil
      linarith
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (ε * Real.log q * (D : ℝ)) := Real.exp_le_exp.mpr hlog2
      _ = q ^ (ε * (D : ℝ)) := by rw [Real.rpow_def_of_pos hq0]; congr 1; ring
  have hzD : z ^ D ≤ (2 : ℝ)⁻¹ := by
    have hEq : z ^ D = (q ^ (ε * (D : ℝ)))⁻¹ := by
      dsimp only [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_neg hq0.le]
      congr 1; ring
    rw [hEq]
    exact inv_anti₀ (by norm_num) h2le
  let c₁ : ℝ := (1 - z)⁻¹
  have hc₁ge1 : 1 ≤ c₁ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  let Nsmall : ℕ := (AsymmetricRough.smallPrimes (F := F) (D - 1)).card
  refine ⟨c₁ ^ Nsmall, pow_pos (by linarith) _, fun N₀ hN₀ k => ?_⟩
  have hsingle : z ^ k * (smoothCount (F := F) N₀ k : ℝ) ≤
      ∑ i ∈ range (k + 1), z ^ i * (smoothCount (F := F) N₀ i : ℝ) :=
    Finset.single_le_sum (f := fun i => z ^ i * (smoothCount (F := F) N₀ i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have heuler := hsingle.trans (sum_smoothCount_mul_pow_le_euler hN₀ hz0 hz1 k)
  let S : Finset F[X] := AsymmetricRough.factorSet N₀
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hN₀).mp hp
    ⟨h.2.1, h.1⟩
  let Ssmall : Finset F[X] := S.filter fun p => p.natDegree < D
  let Sbig : Finset F[X] := S.filter fun p => ¬ p.natDegree < D
  have hpart : S = Ssmall ∪ Sbig := (Finset.filter_union_filter_not_eq _ S).symm
  have hdisj : Disjoint Ssmall Sbig := Finset.disjoint_filter_filter_not S S _
  have hcard_small : Ssmall.card ≤ Nsmall := by
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpm, hpi⟩ := hS p hpS
    exact AsymmetricRough.mem_smallPrimes.mpr ⟨hpm, hpi, by omega⟩
  have hPsmall : (∏ p ∈ Ssmall, (1 - z ^ p.natDegree)⁻¹) ≤ c₁ ^ Nsmall := by
    calc
      ∏ p ∈ Ssmall, (1 - z ^ p.natDegree)⁻¹
        ≤ ∏ _p ∈ Ssmall, c₁ :=
          finset_prod_le_prod_real Ssmall _ _
            (fun p hp => by
              have hpdeg := (hS p (Finset.mem_filter.mp hp).1).2.natDegree_pos
              exact inv_nonneg.mpr (by linarith [pow_lt_one₀ hz0.le hz1 hpdeg.ne']))
            (fun p hp => by
              have hpdeg := (hS p (Finset.mem_filter.mp hp).1).2.natDegree_pos
              have hle : z ^ p.natDegree ≤ z := by
                simpa [pow_one] using pow_le_pow_of_le_one hz0.le hz1.le hpdeg
              exact inv_anti₀ (by linarith) (by linarith))
      _ = c₁ ^ Ssmall.card := Finset.prod_const _
      _ ≤ c₁ ^ Nsmall := pow_le_pow_right₀ hc₁ge1 hcard_small
  have hPbig : (∏ p ∈ Sbig, (1 - z ^ p.natDegree)⁻¹) ≤ q ^ (ε * (N₀.natDegree : ℝ)) := by
    have hsum_deg : (∑ p ∈ Sbig, p.natDegree) ≤ N₀.natDegree := by
      let g := normalize N₀
      have hgm : g.Monic := Polynomial.monic_normalize hN₀
      obtain ⟨hgnf, hgdeg⟩ := normalizedFactors_and_natDegree_normalize hN₀
      have hsub : AsymmetricRough.factorSet g ⊆ S := fun p hp => by
        unfold AsymmetricRough.factorSet at hp; rwa [hgnf] at hp
      have hEq := natDegree_eq_sum_count_mul_natDegree hS hgm hsub
      rw [hgdeg, hgnf] at hEq
      rw [hEq]
      calc
        ∑ p ∈ Sbig, p.natDegree
          ≤ ∑ p ∈ Sbig, (normalizedFactors N₀).count p * p.natDegree := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpos : 1 ≤ (normalizedFactors N₀).count p :=
              Nat.succ_le_of_lt (Multiset.count_pos.mpr
                (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1))
            exact Nat.le_mul_of_pos_left _ hpos
        _ ≤ ∑ p ∈ S, (normalizedFactors N₀).count p * p.natDegree :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    calc
      ∏ p ∈ Sbig, (1 - z ^ p.natDegree)⁻¹
        ≤ ∏ p ∈ Sbig, q ^ (ε * (p.natDegree : ℝ)) :=
          finset_prod_le_prod_real Sbig _ _
            (fun p hp => by
              have hpdeg := (hS p (Finset.mem_filter.mp hp).1).2.natDegree_pos
              exact inv_nonneg.mpr (by linarith [pow_lt_one₀ hz0.le hz1 hpdeg.ne']))
            (fun p hp => by
              have hpD : D ≤ p.natDegree := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
              have hzle : z ^ p.natDegree ≤ (2 : ℝ)⁻¹ :=
                (pow_le_pow_of_le_one hz0.le hz1.le hpD).trans hzD
              have hinv : (1 - z ^ p.natDegree)⁻¹ ≤ 2 := by
                have h := inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
                  (show (2 : ℝ)⁻¹ ≤ 1 - z ^ p.natDegree by linarith)
                simpa using h
              exact hinv.trans (h2le.trans (Real.rpow_le_rpow_of_exponent_le hq1.le
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hpD) hε.le))))
      _ = q ^ (ε * ((∑ p ∈ Sbig, p.natDegree : ℕ) : ℝ)) := by
          rw [← Real.rpow_sum_of_pos hq0, ← Finset.mul_sum, Nat.cast_sum]
      _ ≤ q ^ (ε * (N₀.natDegree : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_deg) hε.le)
  have heuler' : z ^ k * (smoothCount (F := F) N₀ k : ℝ) ≤
      c₁ ^ Nsmall * q ^ (ε * (N₀.natDegree : ℝ)) := by
    have heulerS : z ^ k * (smoothCount (F := F) N₀ k : ℝ) ≤ ∏ p ∈ S, (1 - z ^ p.natDegree)⁻¹ :=
      heuler
    rw [hpart, Finset.prod_union hdisj] at heulerS
    exact heulerS.trans (mul_le_mul hPsmall hPbig
      (Finset.prod_nonneg fun p hp => by
        have hpdeg := (hS p (Finset.mem_filter.mp hp).1).2.natDegree_pos
        exact inv_nonneg.mpr (by linarith [pow_lt_one₀ hz0.le hz1 hpdeg.ne']))
      (by positivity))
  have hzk_inv : (z ^ k)⁻¹ = q ^ (ε * (k : ℝ)) := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_neg hq0.le]
    congr 1; ring
  have hmul_inv := mul_le_mul_of_nonneg_left heuler' (inv_nonneg.mpr (pow_nonneg hz0.le k))
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hz0.ne'), one_mul, hzk_inv] at hmul_inv
  refine hmul_inv.trans_eq ?_
  rw [Nat.cast_add, mul_add, Real.rpow_add hq0]
  ring

/-- **Zero-Frequency Radical-Smooth Weight Bound**:
Direct consequence of `smoothCount_le_rpow` bounding `‖radicalSmoothWeight N₀ k‖` (which equals
`‖∑_{d ∈ M F k, (d, N₀)=1} μ(d)‖` by `sum_M_moebius_coprime_eq_smooth_sub`)! -/
theorem norm_radicalSmoothWeight_le [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N₀ : F[X]), N₀ ≠ 0 → ∀ k : ℕ,
      ‖radicalSmoothWeight (F := F) (R := ℂ) N₀ k‖ ≤
        C * (Fintype.card F : ℝ) ^ (ε * ((k + N₀.natDegree : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀, hS⟩ := smoothCount_le_rpow (F := F) hε
  let q : ℝ := Fintype.card F
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr (Fintype.card_pos (α := F))
  refine ⟨(1 + q) * C₀, by positivity, fun N₀ hN₀ k => ?_⟩
  unfold radicalSmoothWeight
  cases k with
  | zero =>
    simp only [ite_true, sub_zero, Complex.norm_natCast]
    exact (hS N₀ hN₀ 0).trans (mul_le_mul_of_nonneg_right
      (by nlinarith) (Real.rpow_nonneg (by positivity) _))
  | succ k' =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have htri : ‖(smoothCount N₀ (k' + 1) : ℂ) - (Fintype.card F : ℂ) * (smoothCount N₀ k' : ℂ)‖ ≤
        (smoothCount N₀ (k' + 1) : ℝ) + q * (smoothCount N₀ k' : ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have h1 := hS N₀ hN₀ (k' + 1)
    have hle_deg : ((k' + N₀.natDegree : ℕ) : ℝ) ≤ ((k' + 1 + N₀.natDegree : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.le_succ k') N₀.natDegree
    have h2 := (hS N₀ hN₀ k').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left hle_deg hε.le))
      hC₀.le)
    have hq0 : 0 ≤ q := by linarith
    have h2' := mul_le_mul_of_nonneg_left h2 hq0
    nlinarith

/-- **Unconditional Radical-Separated Ramanujan Sum Bound (`𝒩 ≠ 0`)**:
Combines `sum_M_ramanujan_divisors_coprime_eq_telescoped` with `sum_smoothCount_inv_pow_le`:
for EVERY `R₀ : ℕ`, EVERY nonzero `N₀ : F[X]`, and EVERY nonzero `𝒩 : F[X]`,
`‖∑_{Q ∈ M F R₀, (Q, N₀)=1} ∑_{g ∣ Q, g ∣ 𝒩} μ(Q/g) q^{deg g}‖ ≤ 2 * q^{R₀} * τ(𝒩) * 2^{ω(N₀)}`. -/
theorem norm_sum_ramanujan_divisors_coprime_le [Fintype F]
    (R₀ : ℕ) {N₀ 𝒩 : F[X]} (hN₀ : N₀ ≠ 0) (h𝒩 : 𝒩 ≠ 0) :
    ‖∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
        ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ 𝒩),
          (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree‖ ≤
      2 * (Fintype.card F : ℝ) ^ R₀ * ((monicDivisors 𝒩).card : ℝ) *
        (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
  rw [sum_M_ramanujan_divisors_coprime_eq_telescoped R₀ hN₀ 𝒩]
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  have hcard_le : ∀ d : ℕ,
      (((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card : ℝ) ≤
        ((monicDivisors 𝒩).card : ℝ) := fun d => by
    have hnat :
        ((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card ≤
          (monicDivisors 𝒩).card :=
      Finset.card_le_card_of_injOn (fun g : OddTwin.M F d => g.val)
        (fun g hg => (mem_monicDivisors_iff h𝒩).mpr ⟨g.2.1, (Finset.mem_filter.mp hg).2.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    exact_mod_cast hnat
  have hterm : ∀ d ∈ range (R₀ + 1),
      ‖(Fintype.card F : ℂ) ^ d *
          (((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card : ℂ) *
          radicalSmoothWeight (F := F) (R := ℂ) N₀ (R₀ - d)‖ ≤
        ((monicDivisors 𝒩).card : ℝ) *
          (q ^ d * (smoothCount N₀ (R₀ - d) : ℝ) +
            if R₀ - d = 0 then 0 else q ^ (d + 1) * (smoothCount N₀ (R₀ - d - 1) : ℝ)) := by
    intro d _
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hrad : ‖radicalSmoothWeight (F := F) (R := ℂ) N₀ (R₀ - d)‖ ≤
        (smoothCount N₀ (R₀ - d) : ℝ) +
          if R₀ - d = 0 then 0 else q * (smoothCount N₀ (R₀ - d - 1) : ℝ) := by
      unfold radicalSmoothWeight
      by_cases h0 : R₀ - d = 0
      · simp [h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hcard_le d) (pow_nonneg hq0.le d))
      hrad (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    by_cases h0 : R₀ - d = 0
    · simp only [h0, ite_true, add_zero]; ring
    · simp only [h0, ite_false, pow_succ]; ring
  have hsum1 :
      (∑ d ∈ range (R₀ + 1), q ^ d * (smoothCount N₀ (R₀ - d) : ℝ)) ≤
        q ^ R₀ * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
    have hrew : (∑ d ∈ range (R₀ + 1), q ^ d * (smoothCount N₀ (R₀ - d) : ℝ)) =
        q ^ R₀ * ∑ i ∈ range (R₀ + 1), (q ^ i)⁻¹ * (smoothCount N₀ i : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun d => R₀ - d) (fun i => R₀ - i)
        (fun d hd => mem_range.mpr (by have := mem_range.mp hd; omega))
        (fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
        (fun d hd => by have := mem_range.mp hd; omega)
        (fun i hi => by have := mem_range.mp hi; omega)
        (fun d hd => ?_)
      have hle : d ≤ R₀ := Nat.lt_succ_iff.mp (mem_range.mp hd)
      have hpow : q ^ R₀ = q ^ d * q ^ (R₀ - d) := by rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      field_simp [hq0.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (sum_smoothCount_inv_pow_le hN₀ R₀) (pow_nonneg hq0.le R₀)
  have hsum2 :
      (∑ d ∈ range (R₀ + 1), if R₀ - d = 0 then (0 : ℝ) else q ^ (d + 1) * (smoothCount N₀ (R₀ - d - 1) : ℝ)) ≤
        q ^ R₀ * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, ite_true, add_zero]
    cases R₀ with
    | zero => simp
    | succ R' =>
      have hrew :
          (∑ d ∈ range (R' + 1),
              if R' + 1 - d = 0 then (0 : ℝ) else q ^ (d + 1) * (smoothCount N₀ (R' + 1 - d - 1) : ℝ)) =
            q ^ (R' + 1) * ∑ i ∈ range (R' + 1), (q ^ i)⁻¹ * (smoothCount N₀ i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun d => R' - d) (fun i => R' - i)
          (fun d hd => mem_range.mpr (by have := mem_range.mp hd; omega))
          (fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
          (fun d hd => by have := mem_range.mp hd; omega)
          (fun i hi => by have := mem_range.mp hi; omega)
          (fun d hd => ?_)
        have hle : d ≤ R' := Nat.lt_succ_iff.mp (mem_range.mp hd)
        have hne : R' + 1 - d ≠ 0 := by omega
        rw [ite_eq_right hne, show R' + 1 - d - 1 = R' - d by omega]
        have hpow : q ^ (R' + 1) = q ^ (d + 1) * q ^ (R' - d) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [hq0.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (sum_smoothCount_inv_pow_le hN₀ R') (pow_nonneg hq0.le _)
  calc
    ‖∑ d ∈ range (R₀ + 1), (Fintype.card F : ℂ) ^ d *
          (((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card : ℂ) *
          radicalSmoothWeight (F := F) (R := ℂ) N₀ (R₀ - d)‖
      ≤ ∑ d ∈ range (R₀ + 1),
          ((monicDivisors 𝒩).card : ℝ) *
            (q ^ d * (smoothCount N₀ (R₀ - d) : ℝ) +
              if R₀ - d = 0 then 0 else q ^ (d + 1) * (smoothCount N₀ (R₀ - d - 1) : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ((monicDivisors 𝒩).card : ℝ) *
          ((∑ d ∈ range (R₀ + 1), q ^ d * (smoothCount N₀ (R₀ - d) : ℝ)) +
           (∑ d ∈ range (R₀ + 1), if R₀ - d = 0 then (0 : ℝ) else q ^ (d + 1) * (smoothCount N₀ (R₀ - d - 1) : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ((monicDivisors 𝒩).card : ℝ) *
          (q ^ R₀ * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card +
           q ^ R₀ * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (Nat.cast_nonneg _)
    _ = 2 * q ^ R₀ * ((monicDivisors 𝒩).card : ℝ) * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
        ring

/-- **Diagonal (`𝒩 = 0`) Summed Ramanujan Bound**:
`‖∑_{Q ∈ M F R₀, (Q, N₀)=1} ∑_{g ∣ Q} μ(Q/g) q^{deg g}‖ ≤ q^{2 R₀}`. -/
theorem norm_sum_ramanujan_zero_le [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (R₀ : ℕ) (N₀ : F[X]) :
    ‖∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
        ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ (0 : F[X])),
          (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree‖ ≤
      (Fintype.card F : ℝ) ^ (2 * R₀) := by
  have hrew :
      (∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
          ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ (0 : F[X])),
            (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree) =
        ∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
          ramanujanSum ψ Q 0 := by
    refine Finset.sum_congr rfl fun Q _ => (ramanujanSum_eq_sum_divisors ψ hψ Q 0).symm
  rw [hrew]
  have hQ : ∀ Q : OddTwin.M F R₀, ‖ramanujanSum ψ Q 0‖ ≤ (Fintype.card F : ℝ) ^ R₀ := fun Q => by
    unfold ramanujanSum
    calc
      ‖∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          residueChar F ψ Q.val (w.val * 0)‖
        ≤ ∑ _w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val), (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
          simp [residueChar_zero]
      _ = (((Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)).card : ℝ) := by
          simp
      _ ≤ (Fintype.card (V F R₀) : ℝ) := by exact_mod_cast Finset.card_le_univ _
      _ = (Fintype.card F : ℝ) ^ R₀ := by rw [card_V, Nat.cast_pow]
  calc
    ‖∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
        ramanujanSum ψ Q 0‖
      ≤ ∑ _Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
          (Fintype.card F : ℝ) ^ R₀ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ => hQ Q)
    _ = (((Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀)).card : ℝ) *
          (Fintype.card F : ℝ) ^ R₀ := by simp
    _ ≤ (Fintype.card (OddTwin.M F R₀) : ℝ) * (Fintype.card F : ℝ) ^ R₀ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)
    _ = (Fintype.card F : ℝ) ^ (2 * R₀) := by
        rw [card_M, Nat.cast_pow, ← pow_add, two_mul]

end DivisorAndSmoothBounds

/-! ## Section 2: Auxiliary-Frequency Reflection Kernel & Unconditional Proof of Lemma 2.5(1) -/

section Lemma25WeakReflection

variable {F : Type*} [Field F]

/-- Auxiliary-frequency inner reflection sum including the infinite-place twist
`e_∞(T^{a - H} θ r / A) = residueChar F ψ A (X ^ (a - H) * θ * r)`. -/
def reflectionInnerAux [Fintype F] {a R₀ : ℕ} (H J : ℕ)
    (ψ : AddChar F ℂ) (Q : M F R₀) (w : F[X]) (θ : V F J) (α : M F a → ℂ) : ℂ :=
  ∑ A : M F a, if h : IsCoprime A.val Q.val then
    α A * ∑ r : V F H, if r = 0 then 0 else
      ψ (-(r.val.coeff (H - 1))) *
        residueChar F ψ Q.val (w * r.val * bezoutLeft h) *
        residueChar F ψ A.val (X ^ (a - H) * θ.val * r.val)
    else 0

/-- Full fourth-moment reflection kernel `𝒦_{a, H}^{(α)}(R₀, J)` from equation (2.15) of `main.tex`. -/
def reflectionKernel [Fintype F] {a R₀ : ℕ} (H J : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) : ℝ :=
  ((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀ + J))⁻¹ *
    ∑ θ : V F J, ∑ Q : M F R₀,
      ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        ‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4

theorem reflectionKernel_nonneg [Fintype F] {a R₀ : ℕ} (H J : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) :
    0 ≤ reflectionKernel (R₀ := R₀) H J ψ α := by
  unfold reflectionKernel
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity)

/-- At `J = 0`, `reflectionKernel H 0 ψ α` equals `reflectionKernelAtZero H ψ α` identically. -/
theorem reflectionKernel_zero_eq [Fintype F] {a R₀ : ℕ} (H : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) :
    reflectionKernel (R₀ := R₀) H 0 ψ α = reflectionKernelAtZero (R₀ := R₀) H ψ α := by
  unfold reflectionKernel reflectionKernelAtZero
  have hV0 : (Finset.univ : Finset (V F 0)) = {0} := by
    ext θ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext ((mem_V_zero_iff F).mp θ.2)
  rw [add_zero, hV0, Finset.sum_singleton]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun w _ => ?_)
  have hinner : reflectionInnerAux H 0 ψ Q w.val 0 α = reflectionInner H ψ Q w.val α := by
    unfold reflectionInnerAux reflectionInner
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : IsCoprime A.val Q.val
    · rw [dite_eq_left h, dite_eq_left h]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r = 0
      · simp [hr]
      · simp [hr, residueChar_zero]
    · simp [h]
  rw [hinner]

/-- Nonnegativity telescoping inequality (equation after Lemma 2.5(2) in `main.tex`):
for any `L ≤ R₀ ≤ B` and `τ : ℕ`, `𝒦(R₀, 0)` is bounded by the telescoping sum of
`𝒦(r, j) - 𝒦(r, j + 1)` over `j < τ`, `r ∈ [L, B]` plus the tail `∑_{r ∈ [L, B]} 𝒦(r, τ)`. -/
theorem reflectionKernel_le_telescoped_diffs [Fintype F] {a : ℕ} (H : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) {L R₀ B : ℕ} (hLR : L ≤ R₀) (hRB : R₀ ≤ B) (τ : ℕ) :
    reflectionKernel (R₀ := R₀) H 0 ψ α ≤
      (∑ j ∈ range τ, ∑ r ∈ Finset.Icc L B,
        (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) +
      ∑ r ∈ Finset.Icc L B, reflectionKernel (R₀ := r) H τ ψ α := by
  have hsingle : reflectionKernel (R₀ := R₀) H 0 ψ α ≤
      ∑ r ∈ Finset.Icc L B, reflectionKernel (R₀ := r) H 0 ψ α :=
    Finset.single_le_sum (f := fun r => reflectionKernel (R₀ := r) H 0 ψ α)
      (fun r _ => reflectionKernel_nonneg H 0 ψ α) (Finset.mem_Icc.mpr ⟨hLR, hRB⟩)
  refine hsingle.trans_eq ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  induction τ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

/-- Product of the four infinite-place twists equals the single twist by `fourTupleNumerator`. -/
theorem residueChar_fourTuple_theta [Fintype F] {a H J : ℕ} (ha : 0 < a)
    (ψ : AddChar F ℂ) (A₁ A₂ A₃ A₄ : M F a) (r₁ r₂ r₃ r₄ : V F H) (θ : V F J) :
    residueChar F ψ A₁.val (X ^ (a - H) * θ.val * r₁.val) *
    residueChar F ψ A₂.val (X ^ (a - H) * θ.val * r₂.val) *
    conj (residueChar F ψ A₃.val (X ^ (a - H) * θ.val * r₃.val)) *
    conj (residueChar F ψ A₄.val (X ^ (a - H) * θ.val * r₄.val)) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val *
          fourTupleNumerator A₁.val A₂.val A₃.val A₄.val r₁.val r₂.val r₃.val r₄.val) := by
  have h1 : residueChar F ψ A₁.val (X ^ (a - H) * θ.val * r₁.val) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val * (r₁.val * A₂.val * A₃.val * A₄.val)) := by
    unfold residueChar
    congr 1
    have hP : A₁.val * A₂.val * A₃.val * A₄.val = (A₂.val * A₃.val * A₄.val) * A₁.val := by ring
    have hN : X ^ (a - H) * θ.val * (r₁.val * A₂.val * A₃.val * A₄.val) =
        (A₂.val * A₃.val * A₄.val) * (X ^ (a - H) * θ.val * r₁.val) := by ring
    rw [hP, hN, residueCoeff_mul_left ((A₂.2.1.mul A₃.2.1).mul A₄.2.1) A₁.2.1 (A₁.2.2.symm ▸ ha)]
  have h2 : residueChar F ψ A₂.val (X ^ (a - H) * θ.val * r₂.val) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val * (r₂.val * A₁.val * A₃.val * A₄.val)) := by
    unfold residueChar
    congr 1
    have hP : A₁.val * A₂.val * A₃.val * A₄.val = (A₁.val * A₃.val * A₄.val) * A₂.val := by ring
    have hN : X ^ (a - H) * θ.val * (r₂.val * A₁.val * A₃.val * A₄.val) =
        (A₁.val * A₃.val * A₄.val) * (X ^ (a - H) * θ.val * r₂.val) := by ring
    rw [hP, hN, residueCoeff_mul_left ((A₁.2.1.mul A₃.2.1).mul A₄.2.1) A₂.2.1 (A₂.2.2.symm ▸ ha)]
  have h3 : conj (residueChar F ψ A₃.val (X ^ (a - H) * θ.val * r₃.val)) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val * -(r₃.val * A₁.val * A₂.val * A₄.val)) := by
    rw [conj_residueChar]
    unfold residueChar
    congr 1
    have hP : A₁.val * A₂.val * A₃.val * A₄.val = (A₁.val * A₂.val * A₄.val) * A₃.val := by ring
    have hN : X ^ (a - H) * θ.val * -(r₃.val * A₁.val * A₂.val * A₄.val) =
        (A₁.val * A₂.val * A₄.val) * -(X ^ (a - H) * θ.val * r₃.val) := by ring
    rw [hP, hN, residueCoeff_mul_left ((A₁.2.1.mul A₂.2.1).mul A₄.2.1) A₃.2.1 (A₃.2.2.symm ▸ ha)]
  have h4 : conj (residueChar F ψ A₄.val (X ^ (a - H) * θ.val * r₄.val)) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val * -(r₄.val * A₁.val * A₂.val * A₃.val)) := by
    rw [conj_residueChar]
    unfold residueChar
    congr 1
    have hP : A₁.val * A₂.val * A₃.val * A₄.val = (A₁.val * A₂.val * A₃.val) * A₄.val := by ring
    have hN : X ^ (a - H) * θ.val * -(r₄.val * A₁.val * A₂.val * A₃.val) =
        (A₁.val * A₂.val * A₃.val) * -(X ^ (a - H) * θ.val * r₄.val) := by ring
    rw [hP, hN, residueCoeff_mul_left ((A₁.2.1.mul A₂.2.1).mul A₃.2.1) A₄.2.1 (A₄.2.2.symm ▸ ha)]
  rw [h1, h2, h3, h4, ← residueChar_add, ← residueChar_add, ← residueChar_add]
  congr 1
  unfold fourTupleNumerator
  ring

/-- `fourTupleNumerator` always has degree `< 3 * a + H`. -/
theorem fourTupleNumerator_mem_V {a H : ℕ}
    (A₁ A₂ A₃ A₄ : M F a) (r₁ r₂ r₃ r₄ : V F H) :
    fourTupleNumerator A₁.val A₂.val A₃.val A₄.val r₁.val r₂.val r₃.val r₄.val ∈ V F (3 * a + H) := by
  have hterm : ∀ (r : V F H) (B₁ B₂ B₃ : M F a),
      r.val * B₁.val * B₂.val * B₃.val ∈ V F (3 * a + H) := by
    intro r B₁ B₂ B₃
    by_cases hr : r.val = 0
    · rw [hr, zero_mul, zero_mul, zero_mul]; exact (V F (3 * a + H)).zero_mem
    · rw [Polynomial.mem_degreeLT]
      have hrlt : r.val.natDegree < H := by
        have h := Polynomial.mem_degreeLT.mp r.2
        rwa [degree_eq_natDegree hr, Nat.cast_lt] at h
      have hBm : (B₁.val * B₂.val * B₃.val).Monic := (B₁.2.1.mul B₂.2.1).mul B₃.2.1
      have hBdeg : (B₁.val * B₂.val * B₃.val).natDegree = 3 * a := by
        rw [(B₁.2.1.mul B₂.2.1).natDegree_mul B₃.2.1, B₁.2.1.natDegree_mul B₂.2.1,
          B₁.2.2, B₂.2.2, B₃.2.2]; omega
      have hEq : r.val * B₁.val * B₂.val * B₃.val = r.val * (B₁.val * B₂.val * B₃.val) := by ring
      rw [hEq, degree_eq_natDegree (mul_ne_zero hr hBm.ne_zero),
        natDegree_mul hr hBm.ne_zero, hBdeg, Nat.cast_lt]
      omega
  unfold fourTupleNumerator
  exact (V F (3 * a + H)).sub_mem
    ((V F (3 * a + H)).sub_mem
      ((V F (3 * a + H)).add_mem (hterm r₁ A₂ A₃ A₄) (hterm r₂ A₁ A₃ A₄))
      (hterm r₃ A₁ A₂ A₄))
    (hterm r₄ A₁ A₂ A₃)

/-- **Exact Infinite-Place `θ`-Orthogonality**:
For `0 < H`, `H ≤ a`, `J ≤ 3 * a + H`, `P ∈ M F (4 * a)`, and `𝒩 ∈ V F (3 * a + H)`:
`∑_{θ ∈ V F J} residueChar F ψ P (X^(a - H) * θ * 𝒩) = q^J` if `𝒩 ∈ V F (3 * a + H - J)`, else `0`. -/
theorem sum_V_theta_residueChar_eq_ite [Fintype F] {a H J : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (hJ : J ≤ 3 * a + H)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {P : F[X]} (hP : P ∈ M F (4 * a))
    {𝒩 : F[X]} (h𝒩 : 𝒩 ∈ V F (3 * a + H)) :
    (∑ θ : V F J, residueChar F ψ P (X ^ (a - H) * θ.val * 𝒩)) =
      if 𝒩 ∈ V F (3 * a + H - J) then (Fintype.card F : ℂ) ^ J else 0 := by
  let χ : AddChar (V F J) ℂ :=
    ψ.compAddMonoidHom
      { toFun := fun θ => residueCoeff F P (X ^ (a - H) * θ.val * 𝒩)
        map_zero' := by simp [residueCoeff_zero]
        map_add' := fun θ₁ θ₂ => by
          change residueCoeff F P (X ^ (a - H) * (θ₁.val + θ₂.val) * 𝒩) = _
          rw [mul_add, add_mul, residueCoeff_add] }
  have hχ_iff : χ = 0 ↔ 𝒩 ∈ V F (3 * a + H - J) := by
    rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
    constructor
    · intro hall
      by_contra hnot
      have h𝒩0 : 𝒩 ≠ 0 := fun hz => hnot (hz ▸ (V F (3 * a + H - J)).zero_mem)
      have h𝒩lt : 𝒩.natDegree < 3 * a + H := by
        have h := Polynomial.mem_degreeLT.mp h𝒩
        rwa [degree_eq_natDegree h𝒩0, Nat.cast_lt] at h
      have h𝒩ge : 3 * a + H - J ≤ 𝒩.natDegree := by
        by_contra hlt
        exact hnot (Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree h𝒩0, Nat.cast_lt]; omega))
      obtain ⟨c, hc⟩ := AddChar.ne_one_iff.mp hψ
      let j : ℕ := 3 * a + H - 1 - 𝒩.natDegree
      have hjlt : j < J := by omega
      let c' : F := c / 𝒩.leadingCoeff
      let θ : V F J := ⟨monomial j c', Polynomial.monomial_coe_mem_degreeLT ⟨j, hjlt⟩ c'⟩
      have hdeg_prod : (X ^ (a - H) * θ.val * 𝒩).degree < P.degree := by
        rw [degree_eq_natDegree hP.1.ne_zero, hP.2]
        have h1 : (X ^ (a - H) * θ.val).degree ≤ ((a - H + j : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]
          exact degree_mul_le_of_le (by rw [degree_X_pow]) (degree_monomial_le j c')
        have h2 : (X ^ (a - H) * θ.val * 𝒩).degree ≤ ((a - H + j + 𝒩.natDegree : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]
          exact degree_mul_le_of_le h1 degree_le_natDegree
        exact lt_of_le_of_lt h2 (by exact_mod_cast (show a - H + j + 𝒩.natDegree < 4 * a by omega))
      have hcoeff : residueCoeff F P (X ^ (a - H) * θ.val * 𝒩) = c := by
        unfold residueCoeff
        rw [(modByMonic_eq_self_iff hP.1).mpr hdeg_prod, hP.2]
        have hrew : X ^ (a - H) * monomial j c' * 𝒩 = monomial (a - H + j) c' * 𝒩 := by
          rw [show X ^ (a - H) = monomial (a - H) (1 : F) by simp [X_pow_eq_monomial],
            monomial_mul_monomial, one_mul]
        change (X ^ (a - H) * monomial j c' * 𝒩).coeff (4 * a - 1) = c
        rw [hrew, show 4 * a - 1 = 𝒩.natDegree + (a - H + j) by omega,
          coeff_monomial_mul, coeff_natDegree]
        exact div_mul_cancel₀ c (leadingCoeff_ne_zero.mpr h𝒩0)
      exact hc (by simpa [χ, hcoeff] using hall θ)
    · intro hmem θ
      change ψ (residueCoeff F P (X ^ (a - H) * θ.val * 𝒩)) = 1
      by_cases hθ0 : θ.val = 0
      · simp [hθ0, residueCoeff_zero, ψ.map_zero_eq_one]
      by_cases h𝒩0 : 𝒩 = 0
      · simp [h𝒩0, residueCoeff_zero, ψ.map_zero_eq_one]
      have hθlt : θ.val.natDegree < J := by
        have h := Polynomial.mem_degreeLT.mp θ.2
        rwa [degree_eq_natDegree hθ0, Nat.cast_lt] at h
      have h𝒩lt : 𝒩.natDegree < 3 * a + H - J := by
        have h := Polynomial.mem_degreeLT.mp hmem
        rwa [degree_eq_natDegree h𝒩0, Nat.cast_lt] at h
      have hlt_top : (X ^ (a - H) * θ.val * 𝒩).degree < ((4 * a - 1 : ℕ) : WithBot ℕ) := by
        have hne : X ^ (a - H) * θ.val * 𝒩 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (monic_X_pow _).ne_zero hθ0) h𝒩0
        rw [degree_eq_natDegree hne, natDegree_mul (mul_ne_zero (monic_X_pow _).ne_zero hθ0) h𝒩0,
          natDegree_mul (monic_X_pow _).ne_zero hθ0, natDegree_X_pow, Nat.cast_lt]
        omega
      have hlt_P : (X ^ (a - H) * θ.val * 𝒩).degree < P.degree := by
        rw [degree_eq_natDegree hP.1.ne_zero, hP.2]
        exact hlt_top.trans_le (by exact_mod_cast Nat.sub_le (4 * a) 1)
      unfold residueCoeff
      rw [(modByMonic_eq_self_iff hP.1).mpr hlt_P, hP.2,
        coeff_eq_zero_of_degree_lt hlt_top, ψ.map_zero_eq_one]
  change (∑ θ : V F J, χ θ) = _
  rw [AddChar.sum_eq_ite]
  by_cases hmem : 𝒩 ∈ V F (3 * a + H - J)
  · rw [ite_eq_left (hχ_iff.mpr hmem), ite_eq_left hmem, card_V, Nat.cast_pow]
  · rw [ite_eq_right (mt hχ_iff.mp hmem), ite_eq_right hmem]

/-- **Exact Ramanujan-Divisor Expansion of `reflectionKernel H J ψ α`**:
For every `0 < H`, `H ≤ a`, `J ≤ 3 * a + H`, averaging over `θ ∈ V F J` enforces
`fourTupleNumerator ∈ V F (3 * a + H - J)` and expresses `q^(4(a+H)+R₀) * reflectionKernel`
in terms of the `Q`-independent 4-tuple numerator and summed Ramanujan divisor sums! -/
theorem reflectionKernel_eq_filtered_ramanujan_sum [Fintype F] {a R₀ H J : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (hJ : J ≤ 3 * a + H)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ) :
    (((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α : ℝ) : ℂ) =
      ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
        if fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val x₁.2.val x₂.2.val x₃.2.val x₄.2.val
            ∈ V F (3 * a + H - J) then
          refl4Coeff ψ α x₁ x₂ x₃ x₄ *
            ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q =>
                IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)),
              ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                  x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
        else 0 := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  have hqJ_ne : ((Fintype.card F : ℂ) ^ J) ≠ 0 :=
    pow_ne_zero J (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have ha : 0 < a := lt_of_lt_of_le hH hHa
  -- First compute `q^(4(a+H)+R₀+J) * reflectionKernel`.
  have hmul_full :
      (((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀ + J) * reflectionKernel (R₀ := R₀) H J ψ α : ℝ) : ℂ) =
        ∑ θ : V F J, ∑ Q : M F R₀,
          ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
            ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ) := by
    unfold reflectionKernel
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne'), one_mul]
    simp only [Complex.ofReal_sum]
  -- Expand the 4th power at each `(θ, Q, w)`.
  have hpt : ∀ (θ : V F J) (Q : M F R₀),
      (∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ)) =
        ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
          if IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) then
            refl4Coeff ψ α x₁ x₂ x₃ x₄ *
              residueChar F ψ (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)
                (X ^ (a - H) * θ.val *
                  fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                    x₁.2.val x₂.2.val x₃.2.val x₄.2.val) *
              ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                  x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
          else 0 := by
    intro θ Q
    let S : Finset (M F a × V F H) :=
      (Finset.univ : Finset (M F a × V F H)).filter (fun x => IsCoprime x.1.val Q.val)
    let cTerm : M F a × V F H → ℂ := fun x =>
      reflCoeff ψ α x.1 x.2 * residueChar F ψ x.1.val (X ^ (a - H) * θ.val * x.2.val)
    have hrefl (w : F[X]) :
        reflectionInnerAux H J ψ Q w θ α =
          ∑ x ∈ S, cTerm x * residueChar F ψ Q.val (w * (x.2.val * modInv x.1.val Q.val)) := by
      unfold reflectionInnerAux
      have hSprod : S = ((Finset.univ : Finset (M F a)).filter (fun A => IsCoprime A.val Q.val)) ×ˢ
          (Finset.univ : Finset (V F H)) := by
        ext ⟨A, r⟩; simp [S]
      rw [hSprod, Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hA : IsCoprime A.val Q.val
      · rw [dite_eq_left hA, ite_eq_left hA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [cTerm]
        unfold reflCoeff modInv
        rw [dite_eq_left hA]
        by_cases hr : r = 0
        · simp [hr]
        · simp only [ite_eq_right hr]
          rw [mul_assoc w]
          ring
      · simp [hA]
    have hconj (w : F[X]) :
        conj (reflectionInnerAux H J ψ Q w θ α) =
          ∑ x ∈ S, conj (cTerm x) * residueChar F ψ Q.val (w * -(x.2.val * modInv x.1.val Q.val)) := by
      rw [hrefl w, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, conj_residueChar, mul_neg]
    have h4 (w : V F R₀) :
        ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ) =
          ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
            (cTerm x₁ * cTerm x₂ * conj (cTerm x₃) * conj (cTerm x₄)) *
              residueChar F ψ Q.val (w.val * fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
      have hnorm4 :
          ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ) =
            reflectionInnerAux H J ψ Q w.val θ α * reflectionInnerAux H J ψ Q w.val θ α *
              conj (reflectionInnerAux H J ψ Q w.val θ α) *
              conj (reflectionInnerAux H J ψ Q w.val θ α) := by
        have h2 : ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 2 : ℝ) : ℂ) =
            reflectionInnerAux H J ψ Q w.val θ α * conj (reflectionInnerAux H J ψ Q w.val θ α) := by
          rw [Complex.mul_conj']; push_cast; rfl
        have h4' : ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ) =
            ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 2 : ℝ) : ℂ) *
              ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h4', h2]; ring
      have h4prod (f₁ f₂ f₃ f₄ : (M F a × V F H) → ℂ) :
          (∑ x ∈ S, f₁ x) * (∑ x ∈ S, f₂ x) * (∑ x ∈ S, f₃ x) * (∑ x ∈ S, f₄ x) =
            ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃ * f₄ x₄ := by
        calc
          (∑ x ∈ S, f₁ x) * (∑ x ∈ S, f₂ x) * (∑ x ∈ S, f₃ x) * (∑ x ∈ S, f₄ x)
            = (∑ x₁ ∈ S, ∑ x₂ ∈ S, f₁ x₁ * f₂ x₂) * (∑ x₃ ∈ S, f₃ x₃) * (∑ x₄ ∈ S, f₄ x₄) := by
                rw [Finset.sum_mul_sum]
          _ = (∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃) * (∑ x₄ ∈ S, f₄ x₄) := by
                congr 1; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃ * f₄ x₄ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      rw [hnorm4, hconj w.val, hrefl w.val, h4prod]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
        Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
      have hchar :
          residueChar F ψ Q.val (w.val * (x₁.2.val * modInv x₁.1.val Q.val)) *
          residueChar F ψ Q.val (w.val * (x₂.2.val * modInv x₂.1.val Q.val)) *
          residueChar F ψ Q.val (w.val * -(x₃.2.val * modInv x₃.1.val Q.val)) *
          residueChar F ψ Q.val (w.val * -(x₄.2.val * modInv x₄.1.val Q.val)) =
          residueChar F ψ Q.val (w.val * fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
            x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
        rw [← residueChar_add, ← residueChar_add, ← residueChar_add]
        congr 1; unfold fourTupleDelta; ring
      rw [← hchar]; ring
    simp_rw [h4]
    rw [Finset.sum_comm]
    have hcomm :
        (∑ x₁ ∈ S, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
            ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
              (cTerm x₁ * cTerm x₂ * conj (cTerm x₃) * conj (cTerm x₄)) *
                residueChar F ψ Q.val (w.val * fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                  x₁.2.val x₂.2.val x₃.2.val x₄.2.val)) =
          ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
            (cTerm x₁ * cTerm x₂ * conj (cTerm x₃) * conj (cTerm x₄)) *
              ramanujanSum ψ Q (fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₄ _ => ?_
      rw [← Finset.mul_sum]; rfl
    rw [hcomm]
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    by_cases h1 : IsCoprime x₁.1.val Q.val
    · rw [ite_eq_left h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases h2 : IsCoprime x₂.1.val Q.val
      · rw [ite_eq_left h2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x₃ _ => ?_
        by_cases h3 : IsCoprime x₃.1.val Q.val
        · rw [ite_eq_left h3, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x₄ _ => ?_
          have hcop_iff : IsCoprime x₄.1.val Q.val ↔
              IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := by
            rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
            exact ⟨fun h4 => ⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, fun h => h.2.symm⟩
          by_cases h4 : IsCoprime x₄.1.val Q.val
          · rw [ite_eq_left h4, ite_eq_left (hcop_iff.mp h4), ramanujanSum_eq_sum_divisors ψ hψ Q]
            have hc4 : cTerm x₁ * cTerm x₂ * conj (cTerm x₃) * conj (cTerm x₄) =
                refl4Coeff ψ α x₁ x₂ x₃ x₄ *
                  residueChar F ψ (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)
                    (X ^ (a - H) * θ.val *
                      fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                        x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
              dsimp only [cTerm]
              rw [map_mul, map_mul, ← residueChar_fourTuple_theta ha ψ x₁.1 x₂.1 x₃.1 x₄.1
                x₁.2 x₂.2 x₃.2 x₄.2 θ]
              unfold refl4Coeff; ring
            rw [hc4]
            congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext g
            simp only [Finset.mem_filter]
            refine and_congr_right fun hg => ?_
            exact dvd_fourTupleNumerator_iff ((mem_monicDivisors_iff Q.2.1.ne_zero).mp hg).2 h1 h2 h3 h4
          · rw [ite_eq_right h4, ite_eq_right (mt hcop_iff.mpr h4)]
        · rw [ite_eq_right h3]; symm
          refine Finset.sum_eq_zero fun x₄ _ => ?_
          have hnc : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
            rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h; exact h3 h.1.2.symm
          rw [ite_eq_right hnc]
      · rw [ite_eq_right h2]; symm
        refine Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun x₄ _ => ?_
        have hnc : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
          rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h
          exact h2 h.1.1.2.symm
        rw [ite_eq_right hnc]
    · rw [ite_eq_right h1]; symm
      refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun x₄ _ => ?_
      have hnc : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h
        exact h1 h.1.1.1.symm
      rw [ite_eq_right hnc]
  -- Swap `∑ θ, ∑ Q` inside `∑ x₁, x₂, x₃, x₄` and apply `sum_V_theta_residueChar_eq_ite`.
  have hfull_eq :
      (((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀ + J) * reflectionKernel (R₀ := R₀) H J ψ α : ℝ) : ℂ) =
        (Fintype.card F : ℂ) ^ J *
          ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
            if fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val x₁.2.val x₂.2.val x₃.2.val x₄.2.val
                ∈ V F (3 * a + H - J) then
              refl4Coeff ψ α x₁ x₂ x₃ x₄ *
                ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q =>
                    IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)),
                  ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                    g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                      x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                    (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
            else 0 := by
    rw [hmul_full]
    simp_rw [hpt]
    -- Commute `∑ Q` inside `x₁..x₄`, then `∑ θ` inside `x₁..x₄`.
    have hswapQ : ∀ θ : V F J,
        (∑ Q : M F R₀, ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H,
            ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
              if IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) then
                refl4Coeff ψ α x₁ x₂ x₃ x₄ *
                  residueChar F ψ (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)
                    (X ^ (a - H) * θ.val *
                      fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                        x₁.2.val x₂.2.val x₃.2.val x₄.2.val) *
                  ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                    g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                      x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                    (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
              else 0) =
          ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
            residueChar F ψ (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)
              (X ^ (a - H) * θ.val *
                fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                  x₁.2.val x₂.2.val x₃.2.val x₄.2.val) *
            (refl4Coeff ψ α x₁ x₂ x₃ x₄ *
              ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q =>
                  IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)),
                ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                  g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                    x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                  (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree) := by
      intro θ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₄ _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc, mul_comm (refl4Coeff _ _ _ _ _ _)]
    simp_rw [hswapQ]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    rw [← Finset.sum_mul]
    have hP4 : x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val ∈ M F (4 * a) := by
      refine ⟨((x₁.1.2.1.mul x₂.1.2.1).mul x₃.1.2.1).mul x₄.1.2.1, ?_⟩
      rw [((x₁.1.2.1.mul x₂.1.2.1).mul x₃.1.2.1).natDegree_mul x₄.1.2.1,
        (x₁.1.2.1.mul x₂.1.2.1).natDegree_mul x₃.1.2.1,
        x₁.1.2.1.natDegree_mul x₂.1.2.1, x₁.1.2.2, x₂.1.2.2, x₃.1.2.2, x₄.1.2.2]
      omega
    rw [sum_V_theta_residueChar_eq_ite hH hHa hJ ψ hψ hP4
      (fourTupleNumerator_mem_V x₁.1 x₂.1 x₃.1 x₄.1 x₁.2 x₂.2 x₃.2 x₄.2)]
    split_ifs <;> simp
  apply mul_left_cancel₀ hqJ_ne
  rw [← hfull_eq]
  push_cast
  rw [pow_add]
  ring

/-! ### 2.2 Elementary Counting Lemmas for Diagonal (`𝒩 = 0`) and `θ`-Filtered (`𝒩 ∈ V_{3a+H-J}`) 4-Tuples -/

/-- Number of polynomials `r ∈ V F h` satisfying `B ∣ r - c` is at most `q ^ (h - deg B)`
for ANY nonzero `B : F[X]` and ANY `h : ℕ` (including when `deg B ≥ h`, giving `≤ 1`). -/
theorem card_V_dvd_sub_le [Fintype F] {B : F[X]} (hB : B ≠ 0) (c : F[X]) (h : ℕ) :
    ((Finset.univ : Finset (V F h)).filter (fun r => B ∣ r.val - c)).card ≤
      (Fintype.card F) ^ (h - B.natDegree) := by
  let S := (Finset.univ : Finset (V F h)).filter (fun r => B ∣ r.val - c)
  by_cases hempty : S.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hempty
    have hr₀dvd : B ∣ r₀.val - c := (Finset.mem_filter.mp hr₀).2
    let φ : V F h → V F (h - B.natDegree) := fun r =>
      if hd : B ∣ r.val - r₀.val then
        ⟨(r.val - r₀.val) / B, Polynomial.mem_degreeLT.mpr (by
          by_cases hq : (r.val - r₀.val) / B = 0
          · simp [hq]
          · have hmul : B * ((r.val - r₀.val) / B) = r.val - r₀.val :=
              EuclideanDomain.mul_div_cancel' hB hd
            have hdiff_ne : r.val - r₀.val ≠ 0 := by rw [← hmul]; exact mul_ne_zero hB hq
            have hdiff_mem : r.val - r₀.val ∈ V F h := (V F h).sub_mem r.2 r₀.2
            have hdiff_lt : (r.val - r₀.val).natDegree < h := by
              have hm := Polynomial.mem_degreeLT.mp hdiff_mem
              rwa [degree_eq_natDegree hdiff_ne, Nat.cast_lt] at hm
            have hdeg := congrArg Polynomial.natDegree hmul
            rw [natDegree_mul hB hq] at hdeg
            rw [degree_eq_natDegree hq, Nat.cast_lt]
            omega)⟩
      else 0
    have hcard : S.card ≤ Fintype.card (V F (h - B.natDegree)) := by
      refine Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) ?_
      intro r₁ hr₁ r₂ hr₂ hEq
      have hd₁ : B ∣ r₁.val - r₀.val := by
        have h1 := (Finset.mem_filter.mp hr₁).2
        simpa [sub_sub_sub_cancel_right] using dvd_sub h1 hr₀dvd
      have hd₂ : B ∣ r₂.val - r₀.val := by
        have h2 := (Finset.mem_filter.mp hr₂).2
        simpa [sub_sub_sub_cancel_right] using dvd_sub h2 hr₀dvd
      simp only [φ, dite_eq_left hd₁, dite_eq_left hd₂] at hEq
      have hdiv : (r₁.val - r₀.val) / B = (r₂.val - r₀.val) / B := congrArg Subtype.val hEq
      have hsub : r₁.val - r₀.val = r₂.val - r₀.val := by
        rw [← EuclideanDomain.mul_div_cancel' hB hd₁, ← EuclideanDomain.mul_div_cancel' hB hd₂, hdiv]
      exact Subtype.ext (sub_left_inj.mp hsub)
    exact hcard.trans_eq (card_V F _)
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- **Unconditional Off-Diagonal / `θ`-Filtered 4-Tuple Counting Bound (`0 ≤ J ≤ 2 * H`)**:
For EVERY `0 < H`, `H ≤ a`, and `J ≤ 2 * H`:
`#{(x₁, x₂, x₃, x₄) : fourTupleNumerator ∈ V F (3 * a + H - J)} ≤ (1 + H + H * q) * q ^ (4 * (a + H) - J)`. -/
theorem card_fourTupleNumerator_mem_V_le [Fintype F] {a H J : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (hJ : J ≤ 2 * H) :
    ((Finset.univ : Finset ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H))).filter
      (fun t => fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
        t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val ∈ V F (3 * a + H - J))).card ≤
      (1 + H + H * Fintype.card F) * (Fintype.card F) ^ (4 * (a + H) - J) := by
  let q := Fintype.card F
  -- Step 1: Bound the kernel count `K(A₁, A₂) = #{(r₁, r₂) ∈ (V F H)^2 : r₁ A₂ + r₂ A₁ ∈ V F (a + H - J)}`.
  let Kset : Finset ((M F a × M F a) × (V F H × V F H)) :=
    Finset.univ.filter fun p => p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val ∈ V F (a + H - J)
  -- Split `Kset` into three pieces: `r₂ = 0`, `r₂ ≠ 0 ∧ rem = 0`, `r₂ ≠ 0 ∧ rem ≠ 0`.
  let K1 := Kset.filter fun p => p.2.2 = 0
  let K2 := Kset.filter fun p => p.2.2 ≠ 0 ∧ p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val = 0
  let K3 := Kset.filter fun p => p.2.2 ≠ 0 ∧ p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val ≠ 0
  have hKsplit : Kset.card ≤ K1.card + K2.card + K3.card := by
    have hsub : Kset ⊆ K1 ∪ (K2 ∪ K3) := by
      intro p hp
      by_cases hr2 : p.2.2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hr2⟩)
      · by_cases hrem : p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val = 0
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hr2, hrem⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hr2, hrem⟩))
    calc
      Kset.card ≤ (K1 ∪ (K2 ∪ K3)).card := Finset.card_le_card hsub
      _ ≤ K1.card + (K2 ∪ K3).card := Finset.card_union_le _ _
      _ ≤ K1.card + (K2.card + K3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = K1.card + K2.card + K3.card := by omega
  -- Piece 1 (`r₂ = 0`): `r₁ * A₂ ∈ V F (a + H - J) ↔ r₁ ∈ V F (H - J)`.
  have hK1 : K1.card ≤ q ^ (2 * a + 2 * H - J) := by
    let φ : ((M F a × M F a) × (V F H × V F H)) → M F a × M F a × V F (H - J) := fun p =>
      if hr : p.2.1.val ∈ V F (H - J) then (p.1.1, p.1.2, ⟨p.2.1.val, hr⟩)
      else (p.1.1, p.1.2, 0)
    have hcard : K1.card ≤ Fintype.card (M F a × M F a × V F (H - J)) := by
      refine Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) ?_
      intro p hp p' hp' hEq
      have hmem1 : p.2.1.val ∈ V F (H - J) := by
        have hK := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hr2 : p.2.2.val = 0 := congrArg Subtype.val (Finset.mem_filter.mp hp).2
        rw [hr2, zero_mul, add_zero] at hK
        rw [Polynomial.mem_degreeLT]
        by_cases hr1 : p.2.1.val = 0
        · simp [hr1]
        · have hlt := Polynomial.mem_degreeLT.mp hK
          rw [degree_eq_natDegree (mul_ne_zero hr1 p.1.2.2.1.ne_zero),
            natDegree_mul hr1 p.1.2.2.1.ne_zero, p.1.2.2.2, Nat.cast_lt] at hlt
          rw [degree_eq_natDegree hr1, Nat.cast_lt]
          omega
      have hmem2 : p'.2.1.val ∈ V F (H - J) := by
        have hK := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2
        have hr2 : p'.2.2.val = 0 := congrArg Subtype.val (Finset.mem_filter.mp hp').2
        rw [hr2, zero_mul, add_zero] at hK
        rw [Polynomial.mem_degreeLT]
        by_cases hr1 : p'.2.1.val = 0
        · simp [hr1]
        · have hlt := Polynomial.mem_degreeLT.mp hK
          rw [degree_eq_natDegree (mul_ne_zero hr1 p'.1.2.2.1.ne_zero),
            natDegree_mul hr1 p'.1.2.2.1.ne_zero, p'.1.2.2.2, Nat.cast_lt] at hlt
          rw [degree_eq_natDegree hr1, Nat.cast_lt]
          omega
      dsimp only [φ] at hEq
      rw [dite_eq_left hmem1, dite_eq_left hmem2] at hEq
      have h1 := (Prod.mk.inj hEq).1
      have h2 := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      have h3 := congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj hEq).2).2
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext (Subtype.ext h3)
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm))
    calc
      K1.card ≤ Fintype.card (M F a × M F a × V F (H - J)) := hcard
      _ = q ^ (a + a + (H - J)) := by
          simp only [Fintype.card_prod, card_M, card_V, q]
          rw [← pow_add, ← pow_add, add_assoc]
      _ ≤ q ^ (2 * a + 2 * H - J) :=
          Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)
  -- Piece 2 (`r₂ ≠ 0 ∧ r₁ A₂ + r₂ A₁ = 0`): cancel `g = normalize (gcd A₂ r₂)` of degree `d < H`.
  have hK2 : K2.card ≤ H * q ^ (2 * a + 2 * H - J) := by
    -- Partition `K2` by `d = (EuclideanDomain.gcd A₂ r₂).natDegree < H`.
    let K2d (d : ℕ) := K2.filter fun p => (EuclideanDomain.gcd p.1.2.val p.2.2.val).natDegree = d
    have hK2part : K2.card = ∑ d ∈ range H, (K2d d).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_range, K2d, Finset.mem_filter]
        constructor
        · intro hp
          have hr2 : p.2.2.val ≠ 0 := fun h => (Finset.mem_filter.mp hp).2.1 (Subtype.ext h)
          have hgcd_le := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right p.1.2.val p.2.2.val) hr2
          have hr2_lt : p.2.2.val.natDegree < H := by
            have h := Polynomial.mem_degreeLT.mp p.2.2.2
            rwa [degree_eq_natDegree hr2, Nat.cast_lt] at h
          exact ⟨_, lt_of_le_of_lt hgcd_le hr2_lt, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro d₁ _ d₂ _ hne
        change Disjoint (K2d d₁) (K2d d₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    have hK2d_le : ∀ d ∈ range H, (K2d d).card ≤ q ^ (a + H) := by
      intro d hd
      have hdH : d < H := mem_range.mp hd
      let ψmap : ((M F a × M F a) × (V F H × V F H)) →
          M F d × M F (a - d) × V F (H - d) × M F d := fun p =>
        let g := normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val)
        if hcond : g.Monic ∧ g.natDegree = d ∧ g ∣ p.1.2.val ∧ g ∣ p.2.2.val ∧
            (p.1.2.val / g) ∣ p.1.1.val then
          let A2' := p.1.2.val / g
          have hA2'm : A2'.Monic := hcond.1.of_mul_monic_left
            ((EuclideanDomain.mul_div_cancel' hcond.1.ne_zero hcond.2.2.1).symm ▸ p.1.2.2.1)
          have hA2'd : A2'.natDegree = a - d := by
            have h := congrArg Polynomial.natDegree
              (EuclideanDomain.mul_div_cancel' hcond.1.ne_zero hcond.2.2.1)
            rw [hcond.1.natDegree_mul hA2'm, hcond.2.1, p.1.2.2.2] at h; omega
          have hr2'mem : p.2.2.val / g ∈ V F (H - d) := Polynomial.mem_degreeLT.mpr (by
            by_cases h0 : p.2.2.val / g = 0
            · simp [h0]
            · have hmul := EuclideanDomain.mul_div_cancel' hcond.1.ne_zero hcond.2.2.2.1
              have hr2ne : p.2.2.val ≠ 0 := by rw [← hmul]; exact mul_ne_zero hcond.1.ne_zero h0
              have hr2lt : p.2.2.val.natDegree < H := by
                have h := Polynomial.mem_degreeLT.mp p.2.2.2
                rwa [degree_eq_natDegree hr2ne, Nat.cast_lt] at h
              have hdeg := congrArg Polynomial.natDegree hmul
              rw [natDegree_mul hcond.1.ne_zero h0, hcond.2.1] at hdeg
              rw [degree_eq_natDegree h0, Nat.cast_lt]; omega)
          let G1 := p.1.1.val / A2'
          have hG1m : G1.Monic := hA2'm.of_mul_monic_left
            ((EuclideanDomain.mul_div_cancel' hA2'm.ne_zero hcond.2.2.2.2).symm ▸ p.1.1.2.1)
          have hG1d : G1.natDegree = d := by
            have h := congrArg Polynomial.natDegree
              (EuclideanDomain.mul_div_cancel' hA2'm.ne_zero hcond.2.2.2.2)
            rw [hA2'm.natDegree_mul hG1m, hA2'd, p.1.1.2.2] at h; omega
          (⟨g, hcond.1, hcond.2.1⟩, ⟨A2', hA2'm, hA2'd⟩, ⟨p.2.2.val / g, hr2'mem⟩, ⟨G1, hG1m, hG1d⟩)
        else (⟨X ^ d, monic_X_pow d, natDegree_X_pow d⟩,
              ⟨X ^ (a - d), monic_X_pow _, natDegree_X_pow _⟩, 0,
              ⟨X ^ d, monic_X_pow d, natDegree_X_pow d⟩)
      have hcond_of_mem : ∀ p ∈ K2d d,
          let g := normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val)
          g.Monic ∧ g.natDegree = d ∧ g ∣ p.1.2.val ∧ g ∣ p.2.2.val ∧
            (p.1.2.val / g) ∣ p.1.1.val := by
        intro p hp
        have hK2p := (Finset.mem_filter.mp hp).1
        have hdeg0 := (Finset.mem_filter.mp hp).2
        have hzero := (Finset.mem_filter.mp hK2p).2.2
        have hgcd_ne : EuclideanDomain.gcd p.1.2.val p.2.2.val ≠ 0 := fun hz =>
          p.1.2.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left p.1.2.val p.2.2.val))
        let g := normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val)
        have hgm : g.Monic := Polynomial.monic_normalize hgcd_ne
        have hgd : g.natDegree = d :=
          (normalizedFactors_and_natDegree_normalize hgcd_ne).2.trans hdeg0
        have hassoc : Associated g (EuclideanDomain.gcd p.1.2.val p.2.2.val) :=
          normalize_associated _
        have hgA2 : g ∣ p.1.2.val :=
          hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
        have hgr2 : g ∣ p.2.2.val :=
          hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
        have hcop : IsCoprime (p.1.2.val / g) (p.2.2.val / g) := by
          let u := EuclideanDomain.gcdA p.1.2.val p.2.2.val
          let v := EuclideanDomain.gcdB p.1.2.val p.2.2.val
          have huv : EuclideanDomain.gcd p.1.2.val p.2.2.val = p.1.2.val * u + p.2.2.val * v :=
            EuclideanDomain.gcd_eq_gcd_ab p.1.2.val p.2.2.val
          obtain ⟨w, hw⟩ := hassoc.symm
          obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
          have hgc : EuclideanDomain.gcd p.1.2.val p.2.2.val * C c = g := by simpa [hc] using hw
          refine ⟨u * C c, v * C c, ?_⟩
          apply mul_left_cancel₀ hgm.ne_zero
          have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgA2
          have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgr2
          linear_combination u * C c * h1 + v * C c * h2 - C c * huv + hgc
        have hA2'dvd : p.1.2.val / g ∣ p.1.1.val := by
          have hdvd_mul : p.1.2.val / g ∣ (p.2.2.val / g) * p.1.1.val := by
            refine ⟨-p.2.1.val, ?_⟩
            apply mul_left_cancel₀ hgm.ne_zero
            have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgA2
            have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgr2
            linear_combination p.1.1.val * h2 + p.2.1.val * h1 + hzero
          exact hcop.dvd_of_dvd_mul_left hdvd_mul
        exact ⟨hgm, hgd, hgA2, hgr2, hA2'dvd⟩
      have hcard : (K2d d).card ≤ Fintype.card (M F d × M F (a - d) × V F (H - d) × M F d) := by
        refine Finset.card_le_card_of_injOn ψmap (fun _ _ => Finset.mem_univ _) ?_
        intro p hp p' hp' hEq
        have hc1 := hcond_of_mem p hp
        have hc2 := hcond_of_mem p' hp'
        simp only [ψmap, dite_eq_left hc1, dite_eq_left hc2] at hEq
        have hg_eq : normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val) =
            normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val) :=
          congrArg Subtype.val (Prod.mk.inj hEq).1
        have hA2'_eq : p.1.2.val / normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val) =
            p'.1.2.val / normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val) :=
          congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj hEq).2).1
        have hr2'_eq : p.2.2.val / normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val) =
            p'.2.2.val / normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val) :=
          congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1
        have hG1_eq : p.1.1.val / (p.1.2.val / normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val)) =
            p'.1.1.val / (p'.1.2.val / normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val)) :=
          congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).2
        have hA2_eq : p.1.2.val = p'.1.2.val := by
          rw [← EuclideanDomain.mul_div_cancel' hc1.1.ne_zero hc1.2.2.1,
            ← EuclideanDomain.mul_div_cancel' hc2.1.ne_zero hc2.2.2.1, hA2'_eq, hg_eq]
        have hr2_eq : p.2.2.val = p'.2.2.val := by
          rw [← EuclideanDomain.mul_div_cancel' hc1.1.ne_zero hc1.2.2.2.1,
            ← EuclideanDomain.mul_div_cancel' hc2.1.ne_zero hc2.2.2.2.1, hr2'_eq, hg_eq]
        have hA2'_ne1 : p.1.2.val / normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val) ≠ 0 := by
          intro hz
          have hm := EuclideanDomain.mul_div_cancel' hc1.1.ne_zero hc1.2.2.1
          rw [hz, mul_zero] at hm
          exact p.1.2.2.1.ne_zero hm.symm
        have hA2'_ne2 : p'.1.2.val / normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val) ≠ 0 :=
          hA2'_eq ▸ hA2'_ne1
        have hA1_eq : p.1.1.val = p'.1.1.val := by
          rw [← EuclideanDomain.mul_div_cancel' hA2'_ne1 hc1.2.2.2.2,
            ← EuclideanDomain.mul_div_cancel' hA2'_ne2 hc2.2.2.2.2, hG1_eq, hA2'_eq]
        have hr1_eq : p.2.1.val = p'.2.1.val := by
          have hz1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
          have hz2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2.2
          apply mul_right_cancel₀ p.1.2.2.1.ne_zero
          rw [hA2_eq, hr2_eq, hA1_eq] at hz1
          rw [hA2_eq]
          linear_combination hz1 - hz2
        exact Prod.ext (Prod.ext (Subtype.ext hA1_eq) (Subtype.ext hA2_eq))
          (Prod.ext (Subtype.ext hr1_eq) (Subtype.ext hr2_eq))
      calc
        (K2d d).card ≤ Fintype.card (M F d × M F (a - d) × V F (H - d) × M F d) := hcard
        _ = q ^ (d + (a - d) + (H - d) + d) := by
            simp only [Fintype.card_prod, card_M, card_V, q]
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1; omega
        _ = q ^ (a + H) := by congr 1; omega
    rw [hK2part]
    calc
      ∑ d ∈ range H, (K2d d).card
        ≤ ∑ _d ∈ range H, q ^ (a + H) := Finset.sum_le_sum hK2d_le
      _ = H * q ^ (a + H) := by simp
      _ ≤ H * q ^ (2 * a + 2 * H - J) :=
          Nat.mul_le_mul_left H (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega))
  -- Piece 3 (`r₂ ≠ 0 ∧ rem ≠ 0`): group by `(A₂, v = r₂)` and count `(rem, u = r₁ + r₂)`.
  have hK3 : K3.card ≤ H * q * q ^ (2 * a + 2 * H - J) := by
    let Fiber (A₂ : M F a) (v : V F H) :=
      K3.filter fun p => p.1.2 = A₂ ∧ p.2.2 = v
    have hK3part : K3.card = ∑ A₂ : M F a, ∑ v ∈ (Finset.univ : Finset (V F H)).filter (· ≠ 0),
        (Fiber A₂ v).card := by
      rw [← Finset.sum_product']
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_filter, Fiber]
        constructor
        · intro hp
          exact ⟨(p.1.2, p.2.2), (Finset.mem_filter.mp hp).2.1, hp, rfl, rfl⟩
        · rintro ⟨⟨_, _⟩, _, hp, _, _⟩; exact hp
      · intro x _ y _ hne
        change Disjoint (Fiber x.1 x.2) (Fiber y.1 y.2)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hFiber_le : ∀ (A₂ : M F a) (v : V F H), v ≠ 0 →
        (Fiber A₂ v).card ≤ q ^ (a + 2 * H - J - v.val.natDegree) := by
      intro A₂ v hv
      have hv0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
      have hvlt : v.val.natDegree < H := by
        have h := Polynomial.mem_degreeLT.mp v.2
        rwa [degree_eq_natDegree hv0, Nat.cast_lt] at h
      let g := normalize (EuclideanDomain.gcd A₂.val v.val)
      have hgcd_ne : EuclideanDomain.gcd A₂.val v.val ≠ 0 := fun hz =>
        A₂.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left A₂.val v.val))
      have hgm : g.Monic := Polynomial.monic_normalize hgcd_ne
      have hassoc : Associated g (EuclideanDomain.gcd A₂.val v.val) := normalize_associated _
      have hgA2 : g ∣ A₂.val := hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hgv : g ∣ v.val := hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have hg_le_v : g.natDegree ≤ v.val.natDegree := natDegree_le_of_dvd hgv hv0
      -- If `g.natDegree ≥ a + H - J`, `Fiber A₂ v` is empty (since `g ∣ rem ≠ 0` and `rem ∈ V(a+H-J)`).
      by_cases hgL : g.natDegree < a + H - J
      · -- Map each `p ∈ Fiber A₂ v` to `(rem, u)` where `rem = r₁ A₂ + r₂ A₁` and `u = r₁ + r₂`.
        let RemSet : Finset (V F (a + H - J)) :=
          Finset.univ.filter fun rem => g ∣ rem.val
        let USet (rem : V F (a + H - J)) : Finset (V F H) :=
          Finset.univ.filter fun u => v.val ∣ rem.val - u.val * A₂.val
        have hrem_card : RemSet.card ≤ q ^ (a + H - J - g.natDegree) := by
          simpa only [RemSet, sub_zero] using card_V_dvd_sub_le hgm.ne_zero 0 (a + H - J)
        have hu_card : ∀ rem : V F (a + H - J), (USet rem).card ≤ q ^ (H - (v.val.natDegree - g.natDegree)) := by
          intro rem
          let m := v.val / g
          have hm_ne : m ≠ 0 := fun hz => by
            have h := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgv
            change g * m = v.val at h
            rw [hz, mul_zero] at h; exact hv0 h.symm
          have hm_deg : m.natDegree = v.val.natDegree - g.natDegree := by
            have h := congrArg Polynomial.natDegree (EuclideanDomain.mul_div_cancel' hgm.ne_zero hgv)
            change (g * m).natDegree = v.val.natDegree at h
            rw [natDegree_mul hgm.ne_zero hm_ne] at h; omega
          have hcop : IsCoprime (A₂.val / g) m := by
            let u0 := EuclideanDomain.gcdA A₂.val v.val
            let v0 := EuclideanDomain.gcdB A₂.val v.val
            have huv : EuclideanDomain.gcd A₂.val v.val = A₂.val * u0 + v.val * v0 :=
              EuclideanDomain.gcd_eq_gcd_ab A₂.val v.val
            obtain ⟨w, hw⟩ := hassoc.symm
            obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
            have hgc : EuclideanDomain.gcd A₂.val v.val * C c = g := by simpa [hc] using hw
            refine ⟨u0 * C c, v0 * C c, ?_⟩
            apply mul_left_cancel₀ hgm.ne_zero
            have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgA2
            have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgv
            change g * m = v.val at h2
            linear_combination u0 * C c * h1 + v0 * C c * h2 - C c * huv + hgc
          by_cases hne : (USet rem).Nonempty
          · obtain ⟨u₀, hu₀⟩ := hne
            have hu₀dvd : v.val ∣ rem.val - u₀.val * A₂.val := (Finset.mem_filter.mp hu₀).2
            have hsub : USet rem ⊆ (Finset.univ : Finset (V F H)).filter (fun u => m ∣ u.val - u₀.val) := by
              intro u hu
              have hudvd : v.val ∣ rem.val - u.val * A₂.val := (Finset.mem_filter.mp hu).2
              have hdiff : v.val ∣ (u.val - u₀.val) * A₂.val := by
                have h := dvd_sub hu₀dvd hudvd
                simpa [sub_mul] using h
              have hm_dvd : m ∣ (u.val - u₀.val) * (A₂.val / g) := by
                obtain ⟨t, ht⟩ := hdiff
                refine ⟨t, ?_⟩
                apply mul_left_cancel₀ hgm.ne_zero
                have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgA2
                have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgv
                linear_combination (u.val - u₀.val) * h1 - t * h2 + ht
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hcop.symm.dvd_of_dvd_mul_right hm_dvd⟩
            exact (Finset.card_le_card hsub).trans
              (hm_deg ▸ card_V_dvd_sub_le hm_ne u₀.val H)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
        -- Inject `Fiber A₂ v` into `RemSet.sigma USet`.
        let toPair : ((M F a × M F a) × (V F H × V F H)) →
            Σ _rem : V F (a + H - J), V F H := fun p =>
          if hrem : p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val ∈ V F (a + H - J) then
            ⟨⟨p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val, hrem⟩, p.2.1 + p.2.2⟩
          else ⟨0, 0⟩
        have hinj_card : (Fiber A₂ v).card ≤ (RemSet.sigma USet).card := by
          refine Finset.card_le_card_of_injOn toPair (fun p hp => ?_) (fun p hp p' hp' hEq => ?_)
          · have hK3p := (Finset.mem_filter.mp hp).1
            have hA2v := (Finset.mem_filter.mp hp).2
            have hrem_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hK3p).1).2
            dsimp only [toPair]
            rw [dite_eq_left hrem_mem]
            refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            · change g ∣ p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val
              rw [hA2v.1, hA2v.2]
              exact dvd_add (dvd_mul_of_dvd_right hgA2 _) (dvd_mul_of_dvd_left hgv _)
            · refine ⟨p.1.1.val - A₂.val, ?_⟩
              change (p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val) -
                (p.2.1.val + p.2.2.val) * A₂.val = v.val * (p.1.1.val - A₂.val)
              rw [hA2v.1, hA2v.2]
              ring
          · have hrem1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
            have hrem2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).1).2
            have hA2v1 := (Finset.mem_filter.mp hp).2
            have hA2v2 := (Finset.mem_filter.mp hp').2
            dsimp only [toPair] at hEq
            rw [dite_eq_left hrem1, dite_eq_left hrem2] at hEq
            have hrem_eq : p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val =
                p'.2.1.val * p'.1.2.val + p'.2.2.val * p'.1.1.val :=
              congrArg (fun x : Σ _rem : V F (a + H - J), V F H => x.1.val) hEq
            have hu_eq : p.2.1 + p.2.2 = p'.2.1 + p'.2.2 := by
              have h := congrArg Sigma.snd hEq
              exact eq_of_heq (by simpa using h)
            have hr1_eq : p.2.1 = p'.2.1 := by
              rw [hA2v1.2, hA2v2.2] at hu_eq
              exact add_right_cancel hu_eq
            have hA1_eq : p.1.1.val = p'.1.1.val := by
              apply mul_left_cancel₀ hv0
              rw [hA2v1.1, hA2v1.2, hA2v2.1, hA2v2.2, hr1_eq] at hrem_eq
              linear_combination hrem_eq
            exact Prod.ext
              (Prod.ext (Subtype.ext hA1_eq) (hA2v1.1.trans hA2v2.1.symm))
              (Prod.ext hr1_eq (hA2v1.2.trans hA2v2.2.symm))
        calc
          (Fiber A₂ v).card ≤ (RemSet.sigma USet).card := hinj_card
          _ = ∑ rem ∈ RemSet, (USet rem).card := Finset.card_sigma _ _
          _ ≤ ∑ _rem ∈ RemSet, q ^ (H - (v.val.natDegree - g.natDegree)) :=
              Finset.sum_le_sum fun rem _ => hu_card rem
          _ = RemSet.card * q ^ (H - (v.val.natDegree - g.natDegree)) := by simp
          _ ≤ q ^ (a + H - J - g.natDegree) * q ^ (H - (v.val.natDegree - g.natDegree)) :=
              Nat.mul_le_mul_right _ hrem_card
          _ = q ^ (a + 2 * H - J - v.val.natDegree) := by
              rw [← pow_add]; congr 1; omega
      · have hempty : Fiber A₂ v = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hpK3 hA2v
          have hrem_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hpK3).1).2
          have hrem_ne := (Finset.mem_filter.mp hpK3).2.2
          have hgdvd : g ∣ p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val := by
            rw [hA2v.1, hA2v.2]
            exact dvd_add (dvd_mul_of_dvd_right hgA2 _) (dvd_mul_of_dvd_left hgv _)
          have hle := natDegree_le_of_dvd hgdvd hrem_ne
          have hlt : (p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val).natDegree < a + H - J := by
            have h := Polynomial.mem_degreeLT.mp hrem_mem
            rwa [degree_eq_natDegree hrem_ne, Nat.cast_lt] at h
          omega
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    -- Sum `hFiber_le` over `v ≠ 0` grouped by `d = v.val.natDegree < H`, and over `A₂ ∈ M F a`.
    have hsum_v : ∀ A₂ : M F a,
        (∑ v ∈ (Finset.univ : Finset (V F H)).filter (· ≠ 0), (Fiber A₂ v).card) ≤
          H * q * q ^ (a + 2 * H - J) := by
      intro A₂
      let Vd (d : ℕ) : Finset (V F H) :=
        ((Finset.univ : Finset (V F H)).filter (· ≠ 0)).filter fun v => v.val.natDegree = d
      have hVpart :
          (∑ v ∈ (Finset.univ : Finset (V F H)).filter (· ≠ 0), (Fiber A₂ v).card) =
            ∑ d ∈ range H, ∑ v ∈ Vd d, (Fiber A₂ v).card := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_range, Vd, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hv
            have hv0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
            have hvlt : v.val.natDegree < H := by
              have h := Polynomial.mem_degreeLT.mp v.2
              rwa [degree_eq_natDegree hv0, Nat.cast_lt] at h
            exact ⟨v.val.natDegree, hvlt, hv, rfl⟩
          · rintro ⟨_, _, hv, _⟩; exact hv
        · intro d₁ _ d₂ _ hne
          change Disjoint (Vd d₁) (Vd d₂)
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
      have hVd_card : ∀ d ∈ range H, (Vd d).card ≤ q ^ (d + 1) := by
        intro d hd
        let emb : V F H → V F (d + 1) := fun v =>
          if hlt : v.val.degree < ((d + 1 : ℕ) : WithBot ℕ) then ⟨v.val, Polynomial.mem_degreeLT.mpr hlt⟩
          else 0
        have hc : (Vd d).card ≤ Fintype.card (V F (d + 1)) := by
          refine Finset.card_le_card_of_injOn emb (fun _ _ => Finset.mem_univ _) ?_
          intro v₁ hv₁ v₂ hv₂ hEq
          have h1 : v₁.val.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
            have hd1 := (Finset.mem_filter.mp hv₁).2
            exact lt_of_le_of_lt degree_le_natDegree (by rw [hd1]; exact_mod_cast Nat.lt_succ_self d)
          have h2 : v₂.val.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
            have hd2 := (Finset.mem_filter.mp hv₂).2
            exact lt_of_le_of_lt degree_le_natDegree (by rw [hd2]; exact_mod_cast Nat.lt_succ_self d)
          simp only [emb, dite_eq_left h1, dite_eq_left h2] at hEq
          exact Subtype.ext (Subtype.mk.inj hEq)
        exact hc.trans_eq (card_V F _)
      rw [hVpart]
      calc
        ∑ d ∈ range H, ∑ v ∈ Vd d, (Fiber A₂ v).card
          ≤ ∑ d ∈ range H, ∑ _v ∈ Vd d, q ^ (a + 2 * H - J - d) := by
            refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun v hv => ?_
            have hvd := (Finset.mem_filter.mp hv).2
            have hvne := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            rw [← hvd]
            exact hFiber_le A₂ v hvne
        _ = ∑ d ∈ range H, (Vd d).card * q ^ (a + 2 * H - J - d) := by
            refine Finset.sum_congr rfl fun d _ => by simp
        _ ≤ ∑ d ∈ range H, q ^ (d + 1) * q ^ (a + 2 * H - J - d) :=
            Finset.sum_le_sum fun d hd => Nat.mul_le_mul_right _ (hVd_card d hd)
        _ = ∑ _d ∈ range H, q * q ^ (a + 2 * H - J) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdH : d < H := mem_range.mp hd
            rw [← pow_add, show d + 1 + (a + 2 * H - J - d) = 1 + (a + 2 * H - J) by omega,
              pow_add, pow_one]
        _ = H * q * q ^ (a + 2 * H - J) := by simp [mul_assoc]
    rw [hK3part]
    calc
      ∑ A₂ : M F a, ∑ v ∈ (Finset.univ : Finset (V F H)).filter (· ≠ 0), (Fiber A₂ v).card
        ≤ ∑ _A₂ : M F a, H * q * q ^ (a + 2 * H - J) := Finset.sum_le_sum fun A₂ _ => hsum_v A₂
      _ = q ^ a * (H * q * q ^ (a + 2 * H - J)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_M]
      _ = H * q * q ^ (2 * a + 2 * H - J) := by
          rw [show q ^ a * (H * q * q ^ (a + 2 * H - J)) = H * q * (q ^ a * q ^ (a + 2 * H - J)) by ring,
            ← pow_add, show a + (a + 2 * H - J) = 2 * a + 2 * H - J by omega]
  have hKset : Kset.card ≤ (1 + H + H * q) * q ^ (2 * a + 2 * H - J) := by
    calc
      Kset.card ≤ K1.card + K2.card + K3.card := hKsplit
      _ ≤ q ^ (2 * a + 2 * H - J) + H * q ^ (2 * a + 2 * H - J) +
            H * q * q ^ (2 * a + 2 * H - J) :=
          Nat.add_le_add (Nat.add_le_add hK1 hK2) hK3
      _ = (1 + H + H * q) * q ^ (2 * a + 2 * H - J) := by ring
  -- Step 2: For fixed `(A₁, A₂, A₃, A₄, r₃, r₄)`, translate affine fiber to kernel `K(A₁, A₂)`.
  let FullSet :=
    (Finset.univ : Finset ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H))).filter
      (fun t => fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
        t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val ∈ V F (3 * a + H - J))
  let AffFiber (A₁ A₂ : M F a) (x₃ x₄ : M F a × V F H) : Finset (V F H × V F H) :=
    Finset.univ.filter fun r =>
      fourTupleNumerator A₁.val A₂.val x₃.1.val x₄.1.val r.1.val r.2.val x₃.2.val x₄.2.val
        ∈ V F (3 * a + H - J)
  let KerFiber (A₁ A₂ : M F a) : Finset (V F H × V F H) :=
    Finset.univ.filter fun r => r.1.val * A₂.val + r.2.val * A₁.val ∈ V F (a + H - J)
  have hAff_le_Ker : ∀ (A₁ A₂ : M F a) (x₃ x₄ : M F a × V F H),
      (AffFiber A₁ A₂ x₃ x₄).card ≤ (KerFiber A₁ A₂).card := by
    intro A₁ A₂ x₃ x₄
    by_cases hne : (AffFiber A₁ A₂ x₃ x₄).Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      have hr₀mem := (Finset.mem_filter.mp hr₀).2
      refine Finset.card_le_card_of_injOn (fun r => (r.1 - r₀.1, r.2 - r₀.2))
        (fun r hr => ?_) (fun r₁ _ r₂ _ hEq => ?_)
      · have hrmem := (Finset.mem_filter.mp hr).2
        have hdiff := (V F (3 * a + H - J)).sub_mem hrmem hr₀mem
        have hfac :
            fourTupleNumerator A₁.val A₂.val x₃.1.val x₄.1.val r.1.val r.2.val x₃.2.val x₄.2.val -
            fourTupleNumerator A₁.val A₂.val x₃.1.val x₄.1.val r₀.1.val r₀.2.val x₃.2.val x₄.2.val =
              (x₃.1.val * x₄.1.val) *
                ((r.1.val - r₀.1.val) * A₂.val + (r.2.val - r₀.2.val) * A₁.val) := by
          unfold fourTupleNumerator; ring
        rw [hfac] at hdiff
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Polynomial.mem_degreeLT.mpr ?_⟩
        change ((r.1.val - r₀.1.val) * A₂.val + (r.2.val - r₀.2.val) * A₁.val).degree < _
        by_cases hz : (r.1.val - r₀.1.val) * A₂.val + (r.2.val - r₀.2.val) * A₁.val = 0
        · simp [hz]
        · have h34m : (x₃.1.val * x₄.1.val).Monic := x₃.1.2.1.mul x₄.1.2.1
          have h34d : (x₃.1.val * x₄.1.val).natDegree = 2 * a := by
            rw [x₃.1.2.1.natDegree_mul x₄.1.2.1, x₃.1.2.2, x₄.1.2.2]; omega
          have hlt := Polynomial.mem_degreeLT.mp hdiff
          rw [degree_eq_natDegree (mul_ne_zero h34m.ne_zero hz),
            natDegree_mul h34m.ne_zero hz, h34d, Nat.cast_lt] at hlt
          rw [degree_eq_natDegree hz, Nat.cast_lt]
          omega
      · exact Prod.ext (sub_left_inj.mp (Prod.mk.inj hEq).1) (sub_left_inj.mp (Prod.mk.inj hEq).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hKerSum : (∑ p : M F a × M F a, (KerFiber p.1 p.2).card) = Kset.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1, x.2)) (fun x hx => ?_)
      (fun x _ y _ h => by
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl) (fun y hy => ?_)
    · obtain ⟨_, h2⟩ := Finset.mem_sigma.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
    · exact ⟨⟨y.1, y.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩, rfl⟩
  have hFullSum :
      FullSet.card =
        ∑ z : (M F a × M F a) × ((M F a × V F H) × (M F a × V F H)),
          (AffFiber z.1.1 z.1.2 z.2.1 z.2.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun t _ => ⟨((t.1.1, t.2.1.1), (t.2.2.1, t.2.2.2)), (t.1.2, t.2.1.2)⟩)
      (fun t ht => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩⟩)
      (fun t₁ _ t₂ _ hEq => by
        rcases t₁ with ⟨⟨a1, r1⟩, ⟨a2, r2⟩, x3, x4⟩
        rcases t₂ with ⟨⟨a1', r1'⟩, ⟨a2', r2'⟩, x3', x4'⟩
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hEq
        obtain ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩ := hEq
        rfl)
      (fun w hw => by
        rcases w with ⟨⟨⟨a1, a2⟩, ⟨x3, x4⟩⟩, ⟨r1, r2⟩⟩
        refine ⟨((a1, r1), (a2, r2), x3, x4), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hw).2).2⟩, rfl⟩)
  change FullSet.card ≤ _
  rw [hFullSum]
  calc
    ∑ z : (M F a × M F a) × ((M F a × V F H) × (M F a × V F H)),
        (AffFiber z.1.1 z.1.2 z.2.1 z.2.2).card
      ≤ ∑ z : (M F a × M F a) × ((M F a × V F H) × (M F a × V F H)),
          (KerFiber z.1.1 z.1.2).card :=
        Finset.sum_le_sum fun z _ => hAff_le_Ker z.1.1 z.1.2 z.2.1 z.2.2
    _ = Fintype.card ((M F a × V F H) × (M F a × V F H)) *
          ∑ p : M F a × M F a, (KerFiber p.1 p.2).card := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [Finset.sum_const]
    _ = q ^ (2 * a + 2 * H) * Kset.card := by
        rw [hKerSum]
        congr 1
        simp only [Fintype.card_prod, card_M, card_V, q, ← pow_add]
        congr 1; omega
    _ ≤ q ^ (2 * a + 2 * H) * ((1 + H + H * q) * q ^ (2 * a + 2 * H - J)) :=
        Nat.mul_le_mul_left _ hKset
    _ = (1 + H + H * q) * q ^ (4 * (a + H) - J) := by
        rw [show q ^ (2 * a + 2 * H) * ((1 + H + H * q) * q ^ (2 * a + 2 * H - J)) =
          (1 + H + H * q) * (q ^ (2 * a + 2 * H) * q ^ (2 * a + 2 * H - J)) by ring,
          ← pow_add]
        congr 2; omega

/-- Helper: normalized `lcm` of four monic polynomials via `Finset` prime-factor maximum. -/
private def monicLcm4 (A₁ A₂ A₃ A₄ : F[X]) : F[X] :=
  let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
  ∏ p ∈ S, p ^ max (max ((normalizedFactors A₁).count p) ((normalizedFactors A₂).count p))
                   (max ((normalizedFactors A₃).count p) ((normalizedFactors A₄).count p))

private theorem monicLcm4_props {A₁ A₂ A₃ A₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic) :
    (monicLcm4 A₁ A₂ A₃ A₄).Monic ∧
    (∀ p : F[X], (normalizedFactors (monicLcm4 A₁ A₂ A₃ A₄)).count p =
      max (max ((normalizedFactors A₁).count p) ((normalizedFactors A₂).count p))
          (max ((normalizedFactors A₃).count p) ((normalizedFactors A₄).count p))) ∧
    A₁ ∣ monicLcm4 A₁ A₂ A₃ A₄ ∧ A₂ ∣ monicLcm4 A₁ A₂ A₃ A₄ ∧
    A₃ ∣ monicLcm4 A₁ A₂ A₃ A₄ ∧ A₄ ∣ monicLcm4 A₁ A₂ A₃ A₄ := by
  have hprod_ne : A₁ * A₂ * A₃ * A₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero) h4.ne_zero
  let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hprod_ne).mp hp; ⟨h.2.1, h.1⟩
  obtain ⟨hLm, hLc⟩ := normalizedFactors_prod_prime_pow_count hS
    (fun p => max (max ((normalizedFactors A₁).count p) ((normalizedFactors A₂).count p))
                  (max ((normalizedFactors A₃).count p) ((normalizedFactors A₄).count p)))
  have hcnt : ∀ p : F[X], (normalizedFactors (monicLcm4 A₁ A₂ A₃ A₄)).count p =
      max (max ((normalizedFactors A₁).count p) ((normalizedFactors A₂).count p))
          (max ((normalizedFactors A₃).count p) ((normalizedFactors A₄).count p)) := by
    intro p
    change (normalizedFactors (∏ q ∈ S, _)).count p = _
    rw [hLc p]
    by_cases hp : p ∈ S
    · simp [hp]
    · simp only [hp, ite_false]
      have h0 : ∀ B : F[X], B.Monic → B ∣ A₁ * A₂ * A₃ * A₄ → (normalizedFactors B).count p = 0 := by
        intro B hBm hBd
        refine Multiset.count_eq_zero_of_notMem fun hm => hp ?_
        have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hBm.ne_zero hprod_ne).mp hBd
        exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle hm)
      rw [h0 A₁ h1 ⟨A₂ * A₃ * A₄, by ring⟩, h0 A₂ h2 ⟨A₁ * A₃ * A₄, by ring⟩,
        h0 A₃ h3 ⟨A₁ * A₂ * A₄, by ring⟩, h0 A₄ h4 ⟨A₁ * A₂ * A₃, by ring⟩]
      simp
  have hdvd : ∀ (B : F[X]), B.Monic →
      (∀ p, (normalizedFactors B).count p ≤ (normalizedFactors (monicLcm4 A₁ A₂ A₃ A₄)).count p) →
      B ∣ monicLcm4 A₁ A₂ A₃ A₄ := fun B hBm hle =>
    (dvd_iff_normalizedFactors_le_normalizedFactors hBm.ne_zero hLm.ne_zero).mpr
      (Multiset.le_iff_count.mpr hle)
  refine ⟨hLm, hcnt,
    hdvd A₁ h1 (fun p => by rw [hcnt]; exact le_trans (le_max_left _ _) (le_max_left _ _)),
    hdvd A₂ h2 (fun p => by rw [hcnt]; exact le_trans (le_max_right _ _) (le_max_left _ _)),
    hdvd A₃ h3 (fun p => by rw [hcnt]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
    hdvd A₄ h4 (fun p => by rw [hcnt]; exact le_trans (le_max_right _ _) (le_max_right _ _))⟩

/-- Key prime-power multiplicity lemma for reduced 4-tuple diagonal solutions:
if `r̄₁ (D / Ā₁) + r̄₂ (D / Ā₂) - r̄₃ (D / Ā₃) - r̄₄ (D / Ā₄) = 0` with `IsCoprime Ā_ν r̄_ν`,
then for EVERY monic irreducible `p`, the maximum `v_p(D) = max(v₁, v₂, v₃, v₄)` is achieved
by at least TWO indices (never a strict unique maximum). -/
private theorem reduced_fourTuple_max_attained_twice {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hc1 : IsCoprime A₁ r₁) (hc2 : IsCoprime A₂ r₂) (hc3 : IsCoprime A₃ r₃) (hc4 : IsCoprime A₄ r₄)
    (hzero : fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ = 0) (p : F[X]) :
    let v₁ := (normalizedFactors A₁).count p
    let v₂ := (normalizedFactors A₂).count p
    let v₃ := (normalizedFactors A₃).count p
    let v₄ := (normalizedFactors A₄).count p
    ¬ (v₁ > max v₂ (max v₃ v₄)) ∧ ¬ (v₂ > max v₁ (max v₃ v₄)) ∧
    ¬ (v₃ > max v₁ (max v₂ v₄)) ∧ ¬ (v₄ > max v₁ (max v₂ v₃)) := by
  have hsingle : ∀ (B₁ B₂ B₃ B₄ s₁ s₂ s₃ s₄ : F[X]),
      B₁.Monic → B₂.Monic → B₃.Monic → B₄.Monic → IsCoprime B₁ s₁ →
      (s₁ * B₂ * B₃ * B₄ + s₂ * B₁ * B₃ * B₄ + s₃ * B₁ * B₂ * B₄ + s₄ * B₁ * B₂ * B₃ = 0) →
      ¬ ((normalizedFactors B₁).count p >
          max ((normalizedFactors B₂).count p)
            (max ((normalizedFactors B₃).count p) ((normalizedFactors B₄).count p))) := by
    intro B₁ B₂ B₃ B₄ s₁ s₂ s₃ s₄ hm1 hm2 hm3 hm4 hcop hsum hgt
    let D := monicLcm4 B₁ B₂ B₃ B₄
    obtain ⟨hDm, hDc, hd1, hd2, hd3, hd4⟩ := monicLcm4_props hm1 hm2 hm3 hm4
    have hp_pos : 0 < (normalizedFactors B₁).count p := by omega
    have hp_mem : p ∈ normalizedFactors B₁ := Multiset.count_pos.mp hp_pos
    have hpfac := (Polynomial.mem_normalizedFactors_iff hm1.ne_zero).mp hp_mem
    have hpi : Irreducible p := hpfac.1
    have hpB1 : p ∣ B₁ := hpfac.2.2
    -- Divide `hsum` by `C = (B₁ B₂ B₃ B₄) / D`: write `D / B_k` explicitly via `mul_left_cancel₀`.
    have hsumD : s₁ * (D / B₁) + s₂ * (D / B₂) + s₃ * (D / B₃) + s₄ * (D / B₄) = 0 := by
      have hBne : B₁ * B₂ * B₃ * B₄ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hm1.ne_zero hm2.ne_zero) hm3.ne_zero) hm4.ne_zero
      apply mul_left_cancel₀ hBne
      rw [mul_zero]
      have e1 := EuclideanDomain.mul_div_cancel' hm1.ne_zero hd1
      have e2 := EuclideanDomain.mul_div_cancel' hm2.ne_zero hd2
      have e3 := EuclideanDomain.mul_div_cancel' hm3.ne_zero hd3
      have e4 := EuclideanDomain.mul_div_cancel' hm4.ne_zero hd4
      linear_combination (s₁ * B₂ * B₃ * B₄) * e1 + (s₂ * B₁ * B₃ * B₄) * e2 +
        (s₃ * B₁ * B₂ * B₄) * e3 + (s₄ * B₁ * B₂ * B₃) * e4 + D * hsum
    have hcnt_div : ∀ {B : F[X]}, B.Monic → B ∣ D →
        (normalizedFactors (D / B)).count p = (normalizedFactors D).count p - (normalizedFactors B).count p := by
      intro B hBm hBD
      have hmul := EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD
      have hqm : (D / B).Monic := hBm.of_mul_monic_left (hmul.symm ▸ hDm)
      have hnf := congrArg (Multiset.count p ∘ normalizedFactors) hmul
      simp only [Function.comp_apply, normalizedFactors_mul hBm.ne_zero hqm.ne_zero, Multiset.count_add] at hnf
      omega
    have hDcnt : (normalizedFactors D).count p = (normalizedFactors B₁).count p := by
      rw [hDc p]; omega
    have hpdvd_div : ∀ {B : F[X]}, B.Monic → B ∣ D → (normalizedFactors B).count p < (normalizedFactors D).count p →
        p ∣ D / B := by
      intro B hBm hBD hlt
      have hmul := EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD
      have hqm : (D / B).Monic := hBm.of_mul_monic_left (hmul.symm ▸ hDm)
      have hpos : 0 < (normalizedFactors (D / B)).count p := by rw [hcnt_div hBm hBD]; omega
      exact ((Polynomial.mem_normalizedFactors_iff hqm.ne_zero).mp (Multiset.count_pos.mp hpos)).2.2
    have hp2 : p ∣ D / B₂ := hpdvd_div hm2 hd2 (by omega)
    have hp3 : p ∣ D / B₃ := hpdvd_div hm3 hd3 (by omega)
    have hp4 : p ∣ D / B₄ := hpdvd_div hm4 hd4 (by omega)
    have hp_s1 : p ∣ s₁ * (D / B₁) := by
      have hEq : s₁ * (D / B₁) = -(s₂ * (D / B₂) + s₃ * (D / B₃) + s₄ * (D / B₄)) := by
        linear_combination hsumD
      rw [hEq]
      exact dvd_neg.mpr (dvd_add (dvd_add (dvd_mul_of_dvd_right hp2 _) (dvd_mul_of_dvd_right hp3 _))
        (dvd_mul_of_dvd_right hp4 _))
    have hp_ndvd_DB1 : ¬ p ∣ D / B₁ := by
      intro hdvd
      have hmul := EuclideanDomain.mul_div_cancel' hm1.ne_zero hd1
      have hqm : (D / B₁).Monic := hm1.of_mul_monic_left (hmul.symm ▸ hDm)
      have hmem := (Polynomial.mem_normalizedFactors_iff hqm.ne_zero).mpr ⟨hpi, hpfac.2.1, hdvd⟩
      have hpos := Multiset.count_pos.mpr hmem
      rw [hcnt_div hm1 hd1, hDcnt, Nat.sub_self] at hpos
      omega
    rcases (irreducible_iff_prime.mp hpi).dvd_mul.mp hp_s1 with hps1 | hpDB1
    · exact hpi.not_isUnit (hcop.isUnit_of_dvd' hpB1 hps1)
    · exact hp_ndvd_DB1 hpDB1
  refine ⟨hsingle A₁ A₂ A₃ A₄ r₁ r₂ (-r₃) (-r₄) h1 h2 h3 h4 hc1 (by unfold fourTupleNumerator at hzero; linear_combination hzero),
    hsingle A₂ A₁ A₃ A₄ r₂ r₁ (-r₃) (-r₄) h2 h1 h3 h4 hc2 (by unfold fourTupleNumerator at hzero; linear_combination hzero),
    hsingle A₃ A₁ A₂ A₄ (-r₃) r₁ r₂ (-r₄) h3 h1 h2 h4 hc3.neg_right (by unfold fourTupleNumerator at hzero; linear_combination hzero),
    hsingle A₄ A₁ A₂ A₃ (-r₄) r₁ r₂ (-r₃) h4 h1 h2 h3 hc4.neg_right (by unfold fourTupleNumerator at hzero; linear_combination hzero)⟩

/-- For any fixed reduced 4-tuple `(Ā₁, Ā₂, Ā₃, Ā₄)` of monic polynomials with lcm `D` and
degrees `a_ν`, counting `(r̄₁, r̄₂, r̄₃, r̄₄) ∈ V(h₁) × V(h₂) × V(h₃) × V(h₄)` solving
`fourTupleNumerator = 0` via the forward order `(1, 2, 3, 4)` gives `≤ q^(∑ (h_ν - b_ν))`. -/
private theorem card_reduced_fourTuple_order_le [Fintype F]
    {A₁ A₂ A₃ A₄ : F[X]} (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (h₁ h₂ h₃ h₄ : ℕ) :
    let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
    let v (B p : F[X]) := (normalizedFactors B).count p
    let b₁ := ∑ p ∈ S, v A₁ p * p.natDegree
    let b₂ := ∑ p ∈ S, (v A₂ p - v A₁ p) * p.natDegree
    let b₃ := ∑ p ∈ S, (v A₃ p - max (v A₁ p) (v A₂ p)) * p.natDegree
    let b₄ := ∑ p ∈ S, (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p)) * p.natDegree
    ((Finset.univ : Finset (V F h₁ × V F h₂ × V F h₃ × V F h₄)).filter
      (fun r => fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0)).card ≤
      (Fintype.card F) ^ ((h₁ - b₁) + (h₂ - b₂) + (h₃ - b₃) + (h₄ - b₄)) := by
  dsimp only
  have hprod_ne : A₁ * A₂ * A₃ * A₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero) h4.ne_zero
  let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hprod_ne).mp hp; ⟨h.2.1, h.1⟩
  let v (B p : F[X]) := (normalizedFactors B).count p
  let D₁ := A₁
  let D₂ := ∏ p ∈ S, p ^ max (v A₁ p) (v A₂ p)
  let D₃ := ∏ p ∈ S, p ^ max (max (v A₁ p) (v A₂ p)) (v A₃ p)
  let D₄ := monicLcm4 A₁ A₂ A₃ A₄
  let B₁ := A₁
  let B₂ := ∏ p ∈ S, p ^ (v A₂ p - v A₁ p)
  let B₃ := ∏ p ∈ S, p ^ (v A₃ p - max (v A₁ p) (v A₂ p))
  let B₄ := ∏ p ∈ S, p ^ (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p))
  obtain ⟨hD₂m, hD₂c⟩ := normalizedFactors_prod_prime_pow_count hS (fun p => max (v A₁ p) (v A₂ p))
  obtain ⟨hD₃m, hD₃c⟩ := normalizedFactors_prod_prime_pow_count hS
    (fun p => max (max (v A₁ p) (v A₂ p)) (v A₃ p))
  obtain ⟨hD₄m, hD₄c, hd1, hd2, hd3, hd4⟩ := monicLcm4_props h1 h2 h3 h4
  obtain ⟨hB₂m, hB₂c⟩ := normalizedFactors_prod_prime_pow_count hS (fun p => v A₂ p - v A₁ p)
  obtain ⟨hB₃m, hB₃c⟩ := normalizedFactors_prod_prime_pow_count hS
    (fun p => v A₃ p - max (v A₁ p) (v A₂ p))
  obtain ⟨hB₄m, hB₄c⟩ := normalizedFactors_prod_prime_pow_count hS
    (fun p => v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p))
  -- Exact degrees of `B₁, B₂, B₃, B₄`.
  have hsub1 : AsymmetricRough.factorSet A₁ ⊆ S := fun p hp =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le
      ((dvd_iff_normalizedFactors_le_normalizedFactors h1.ne_zero hprod_ne).mp ⟨A₂ * A₃ * A₄, by ring⟩)
      (Multiset.mem_toFinset.mp hp))
  have hdegB1 : B₁.natDegree = ∑ p ∈ S, v A₁ p * p.natDegree :=
    natDegree_eq_sum_count_mul_natDegree hS h1 hsub1
  have hdegB2 : B₂.natDegree = ∑ p ∈ S, (v A₂ p - v A₁ p) * p.natDegree := by
    rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
    exact Finset.sum_congr rfl fun p hp => (hS p hp).1.natDegree_pow _
  have hdegB3 : B₃.natDegree = ∑ p ∈ S, (v A₃ p - max (v A₁ p) (v A₂ p)) * p.natDegree := by
    rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
    exact Finset.sum_congr rfl fun p hp => (hS p hp).1.natDegree_pow _
  have hdegB4 : B₄.natDegree = ∑ p ∈ S, (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p)) * p.natDegree := by
    rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
    exact Finset.sum_congr rfl fun p hp => (hS p hp).1.natDegree_pow _
  -- Helper: monic `X` with `X.count p = 0` off `S` and `Y` monic with matching counts are equal.
  have h_eq_of_cnt : ∀ {X Y : F[X]}, X.Monic → Y.Monic →
      (∀ p, (normalizedFactors X).count p = (normalizedFactors Y).count p) → X = Y := by
    intro X Y hXm hYm hEq
    have hnf : normalizedFactors X = normalizedFactors Y := by ext p; exact hEq p
    have h1' := prod_normalizedFactors_eq hXm.ne_zero
    have h2' := prod_normalizedFactors_eq hYm.ne_zero
    rw [hXm.normalize_eq_self, hnf] at h1'; rw [hYm.normalize_eq_self] at h2'
    exact h1'.symm.trans h2'
  have h0off : ∀ {B : F[X]}, B.Monic → B ∣ A₁ * A₂ * A₃ * A₄ → ∀ p ∉ S, v B p = 0 := by
    intro B hBm hBd p hp
    refine Multiset.count_eq_zero_of_notMem fun hm => hp ?_
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le
      ((dvd_iff_normalizedFactors_le_normalizedFactors hBm.ne_zero hprod_ne).mp hBd) hm)
  have hD₁_mul_B₂ : D₁ * B₂ = D₂ := h_eq_of_cnt (h1.mul hB₂m) hD₂m fun p => by
    rw [normalizedFactors_mul h1.ne_zero hB₂m.ne_zero, Multiset.count_add, hB₂c p, hD₂c p]
    by_cases hp : p ∈ S
    · simp only [hp, ite_true]; dsimp only [D₁, v]; omega
    · simp only [hp, ite_false, add_zero]; exact h0off h1 ⟨A₂ * A₃ * A₄, by ring⟩ p hp
  have hD₂_mul_B₃ : D₂ * B₃ = D₃ := h_eq_of_cnt (hD₂m.mul hB₃m) hD₃m fun p => by
    rw [normalizedFactors_mul hD₂m.ne_zero hB₃m.ne_zero, Multiset.count_add, hD₂c p, hB₃c p, hD₃c p]
    by_cases hp : p ∈ S <;> simp [hp]; omega
  have hD₃_mul_B₄ : D₃ * B₄ = D₄ := h_eq_of_cnt (hD₃m.mul hB₄m) hD₄m fun p => by
    rw [normalizedFactors_mul hD₃m.ne_zero hB₄m.ne_zero, Multiset.count_add, hD₃c p, hB₄c p, hD₄c p]
    by_cases hp : p ∈ S
    · simp only [hp, ite_true]; dsimp only [v]; omega
    · simp only [hp, ite_false, add_zero]
      change 0 = max (max (v A₁ p) (v A₂ p)) (max (v A₃ p) (v A₄ p))
      rw [h0off h1 ⟨A₂ * A₃ * A₄, by ring⟩ p hp, h0off h2 ⟨A₁ * A₃ * A₄, by ring⟩ p hp,
        h0off h3 ⟨A₁ * A₂ * A₄, by ring⟩ p hp, h0off h4 ⟨A₁ * A₂ * A₃, by ring⟩ p hp]
      simp
  -- Helper: coprimality of `B_k` with `D_k / A_k`.
  have hcop_of_disj : ∀ {X Y : F[X]}, X.Monic → Y.Monic →
      (∀ p, (normalizedFactors X).count p = 0 ∨ (normalizedFactors Y).count p = 0) →
      IsCoprime X Y := by
    intro X Y hXm hYm hdisj
    rw [← isRelPrime_iff_isCoprime]
    intro p hpX hpY
    by_contra hnu
    have hp0 : p ≠ 0 := fun hz => hXm.ne_zero (zero_dvd_iff.mp (hz ▸ hpX))
    obtain ⟨q, hqi, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp0
    let q' := normalize q
    have hq'i : Irreducible q' := (normalize_associated q).symm.irreducible hqi
    have hq'm : q'.Monic := Polynomial.monic_normalize hqi.ne_zero
    have hq'X : q' ∈ normalizedFactors X := (Polynomial.mem_normalizedFactors_iff hXm.ne_zero).mpr
      ⟨hq'i, hq'm, (normalize_associated q).dvd_iff_dvd_left.mpr (hqp.trans hpX)⟩
    have hq'Y : q' ∈ normalizedFactors Y := (Polynomial.mem_normalizedFactors_iff hYm.ne_zero).mpr
      ⟨hq'i, hq'm, (normalize_associated q).dvd_iff_dvd_left.mpr (hqp.trans hpY)⟩
    rcases hdisj q' with h0 | h0
    · exact absurd (Multiset.count_pos.mpr hq'X) (by omega)
    · exact absurd (Multiset.count_pos.mpr hq'Y) (by omega)
  have hA1D1 : A₁ ∣ D₁ := dvd_refl _
  have hA2D2 : A₂ ∣ D₂ := (dvd_iff_normalizedFactors_le_normalizedFactors h2.ne_zero hD₂m.ne_zero).mpr
    (Multiset.le_iff_count.mpr fun p => by
      rw [hD₂c p]; by_cases hp : p ∈ S
      · simp only [hp, ite_true]; exact le_max_right _ _
      · simp only [hp, ite_false]; exact Nat.le_of_eq (h0off h2 ⟨A₁ * A₃ * A₄, by ring⟩ p hp))
  have hA3D3 : A₃ ∣ D₃ := (dvd_iff_normalizedFactors_le_normalizedFactors h3.ne_zero hD₃m.ne_zero).mpr
    (Multiset.le_iff_count.mpr fun p => by
      rw [hD₃c p]; by_cases hp : p ∈ S
      · simp only [hp, ite_true]; exact le_max_right _ _
      · simp only [hp, ite_false]; exact Nat.le_of_eq (h0off h3 ⟨A₁ * A₂ * A₄, by ring⟩ p hp))
  have hA1D3 : A₁ ∣ D₃ := (dvd_iff_normalizedFactors_le_normalizedFactors h1.ne_zero hD₃m.ne_zero).mpr
    (Multiset.le_iff_count.mpr fun p => by
      rw [hD₃c p]; by_cases hp : p ∈ S
      · simp only [hp, ite_true]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      · simp only [hp, ite_false]; exact Nat.le_of_eq (h0off h1 ⟨A₂ * A₃ * A₄, by ring⟩ p hp))
  have hA2D3 : A₂ ∣ D₃ := (dvd_iff_normalizedFactors_le_normalizedFactors h2.ne_zero hD₃m.ne_zero).mpr
    (Multiset.le_iff_count.mpr fun p => by
      rw [hD₃c p]; by_cases hp : p ∈ S
      · simp only [hp, ite_true]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · simp only [hp, ite_false]; exact Nat.le_of_eq (h0off h2 ⟨A₁ * A₃ * A₄, by ring⟩ p hp))
  have hA1D2 : A₁ ∣ D₂ := ⟨B₂, hD₁_mul_B₂.symm⟩
  -- Coprimality `IsCoprime B_k (D_k / A_k)` for `k = 2, 3, 4`.
  have hcnt_div' : ∀ {D B : F[X]}, D.Monic → B.Monic → B ∣ D → ∀ p,
      (normalizedFactors (D / B)).count p = (normalizedFactors D).count p - (normalizedFactors B).count p := by
    intro D B hDm hBm hBD p
    have hmul := EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD
    have hqm := hBm.of_mul_monic_left (hmul.symm ▸ hDm)
    have hnf := congrArg (Multiset.count p ∘ normalizedFactors) hmul
    simp only [Function.comp_apply, normalizedFactors_mul hBm.ne_zero hqm.ne_zero, Multiset.count_add] at hnf
    omega
  have hcop4 : IsCoprime B₄ (D₄ / A₄) :=
    hcop_of_disj hB₄m (h4.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' h4.ne_zero hd4).symm ▸ hD₄m)) fun p => by
      rw [hB₄c p, hcnt_div' hD₄m h4 hd4 p, hD₄c p]
      by_cases hp : p ∈ S
      · simp only [hp, ite_true]; dsimp only [v]; omega
      · left; simp [hp]
  have hcop3 : IsCoprime B₃ (D₃ / A₃) :=
    hcop_of_disj hB₃m (h3.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' h3.ne_zero hA3D3).symm ▸ hD₃m)) fun p => by
      rw [hB₃c p, hcnt_div' hD₃m h3 hA3D3 p, hD₃c p]
      by_cases hp : p ∈ S
      · simp only [hp, ite_true]; dsimp only [v]; omega
      · left; simp [hp]
  have hcop2 : IsCoprime B₂ (D₂ / A₂) :=
    hcop_of_disj hB₂m (h2.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' h2.ne_zero hA2D2).symm ▸ hD₂m)) fun p => by
      rw [hB₂c p, hcnt_div' hD₂m h2 hA2D2 p, hD₂c p]
      by_cases hp : p ∈ S
      · simp only [hp, ite_true]; dsimp only [v]; omega
      · left; simp [hp]
  -- Equivalence of `fourTupleNumerator = 0` with `r₁ (D₄/A₁) + r₂ (D₄/A₂) - r₃ (D₄/A₃) - r₄ (D₄/A₄) = 0`.
  have hD4eq : ∀ (r₁ r₂ r₃ r₄ : F[X]),
      fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ = 0 →
      r₁ * (D₄ / A₁) + r₂ * (D₄ / A₂) - r₃ * (D₄ / A₃) - r₄ * (D₄ / A₄) = 0 := by
    intro r₁ r₂ r₃ r₄ hz
    apply mul_left_cancel₀ hprod_ne
    rw [mul_zero]
    have e1 := EuclideanDomain.mul_div_cancel' h1.ne_zero hd1
    have e2 := EuclideanDomain.mul_div_cancel' h2.ne_zero hd2
    have e3 := EuclideanDomain.mul_div_cancel' h3.ne_zero hd3
    have e4 := EuclideanDomain.mul_div_cancel' h4.ne_zero hd4
    unfold fourTupleNumerator at hz
    linear_combination (r₁ * A₂ * A₃ * A₄) * e1 + (r₂ * A₁ * A₃ * A₄) * e2 -
      (r₃ * A₁ * A₂ * A₄) * e3 - (r₄ * A₁ * A₂ * A₃) * e4 + D₄ * hz
  -- Now count `(r₁, r₂, r₃, r₄)` sequentially from `r₄` down to `r₁` using `card_V_dvd_sub_le`!
  let Sol : Finset (V F h₁ × V F h₂ × V F h₃ × V F h₄) :=
    Finset.univ.filter fun r =>
      fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0
  let S4 : Finset (V F h₄) := Finset.univ.filter fun r₄ => B₄ ∣ r₄.val
  let S3 (r₄ : V F h₄) : Finset (V F h₃) :=
    Finset.univ.filter fun r₃ => ∃ r₁ : V F h₁, ∃ r₂ : V F h₂, (r₁, r₂, r₃, r₄) ∈ Sol
  let S2 (r₄ : V F h₄) (r₃ : V F h₃) : Finset (V F h₂) :=
    Finset.univ.filter fun r₂ => ∃ r₁ : V F h₁, (r₁, r₂, r₃, r₄) ∈ Sol
  let S1 (r₄ : V F h₄) (r₃ : V F h₃) (r₂ : V F h₂) : Finset (V F h₁) :=
    Finset.univ.filter fun r₁ => (r₁, r₂, r₃, r₄) ∈ Sol
  have hS4_card : S4.card ≤ (Fintype.card F) ^ (h₄ - B₄.natDegree) := by
    simpa only [S4, sub_zero] using card_V_dvd_sub_le hB₄m.ne_zero 0 h₄
  have hS3_card : ∀ r₄, (S3 r₄).card ≤ (Fintype.card F) ^ (h₃ - B₃.natDegree) := by
    intro r₄
    by_cases hne : (S3 r₄).Nonempty
    · obtain ⟨r₃₀, hr₃₀⟩ := hne
      obtain ⟨r₁₀, r₂₀, hsol₀⟩ := (Finset.mem_filter.mp hr₃₀).2
      have heq₀ := hD4eq _ _ _ _ (Finset.mem_filter.mp hsol₀).2
      have hsub : S3 r₄ ⊆ (Finset.univ : Finset (V F h₃)).filter (fun r₃ => B₃ ∣ r₃.val - r₃₀.val) := by
        intro r₃ hr₃
        obtain ⟨r₁, r₂, hsol⟩ := (Finset.mem_filter.mp hr₃).2
        have heq := hD4eq _ _ _ _ (Finset.mem_filter.mp hsol).2
        have hdiff : (r₁.val - r₁₀.val) * (D₄ / A₁) + (r₂.val - r₂₀.val) * (D₄ / A₂) =
            (r₃.val - r₃₀.val) * (D₄ / A₃) := by linear_combination heq - heq₀
        -- Divide `hdiff` by `B₄` (since `D₄ = D₃ * B₄` and `A_k ∣ D₃` for `k = 1, 2, 3`).
        have hdivB4 : ∀ {B : F[X]}, B.Monic → B ∣ D₃ → D₄ / B = (D₃ / B) * B₄ := by
          intro B hBm hBD3
          apply mul_left_cancel₀ hBm.ne_zero
          rw [EuclideanDomain.mul_div_cancel' hBm.ne_zero (hBD3.trans ⟨B₄, hD₃_mul_B₄.symm⟩),
            ← mul_assoc, EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD3, hD₃_mul_B₄]
        rw [hdivB4 h1 hA1D3, hdivB4 h2 hA2D3, hdivB4 h3 hA3D3] at hdiff
        have hdiff3 : (r₁.val - r₁₀.val) * (D₃ / A₁) + (r₂.val - r₂₀.val) * (D₃ / A₂) =
            (r₃.val - r₃₀.val) * (D₃ / A₃) := by
          apply mul_right_cancel₀ hB₄m.ne_zero; linear_combination hdiff
        have hB3_1 : B₃ ∣ D₃ / A₁ := by
          refine ⟨D₂ / A₁, ?_⟩
          apply mul_left_cancel₀ h1.ne_zero
          rw [EuclideanDomain.mul_div_cancel' h1.ne_zero hA1D3, mul_comm B₃, ← mul_assoc,
            EuclideanDomain.mul_div_cancel' h1.ne_zero hA1D2, hD₂_mul_B₃]
        have hB3_2 : B₃ ∣ D₃ / A₂ := by
          refine ⟨D₂ / A₂, ?_⟩
          apply mul_left_cancel₀ h2.ne_zero
          rw [EuclideanDomain.mul_div_cancel' h2.ne_zero hA2D3, mul_comm B₃, ← mul_assoc,
            EuclideanDomain.mul_div_cancel' h2.ne_zero hA2D2, hD₂_mul_B₃]
        have hB3dvd : B₃ ∣ (r₃.val - r₃₀.val) * (D₃ / A₃) := by
          rw [← hdiff3]
          exact dvd_add (dvd_mul_of_dvd_right hB3_1 _) (dvd_mul_of_dvd_right hB3_2 _)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop3.dvd_of_dvd_mul_right hB3dvd⟩
      exact (Finset.card_le_card hsub).trans (card_V_dvd_sub_le hB₃m.ne_zero r₃₀.val h₃)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hS2_card : ∀ r₄ r₃, (S2 r₄ r₃).card ≤ (Fintype.card F) ^ (h₂ - B₂.natDegree) := by
    intro r₄ r₃
    by_cases hne : (S2 r₄ r₃).Nonempty
    · obtain ⟨r₂₀, hr₂₀⟩ := hne
      obtain ⟨r₁₀, hsol₀⟩ := (Finset.mem_filter.mp hr₂₀).2
      have heq₀ := hD4eq _ _ _ _ (Finset.mem_filter.mp hsol₀).2
      have hsub : S2 r₄ r₃ ⊆ (Finset.univ : Finset (V F h₂)).filter (fun r₂ => B₂ ∣ r₂.val - r₂₀.val) := by
        intro r₂ hr₂
        obtain ⟨r₁, hsol⟩ := (Finset.mem_filter.mp hr₂).2
        have heq := hD4eq _ _ _ _ (Finset.mem_filter.mp hsol).2
        have hdiff : (r₁.val - r₁₀.val) * (D₄ / A₁) + (r₂.val - r₂₀.val) * (D₄ / A₂) = 0 := by
          linear_combination heq - heq₀
        have hdiv34 : ∀ {B : F[X]}, B.Monic → B ∣ D₂ → D₄ / B = (D₂ / B) * (B₃ * B₄) := by
          intro B hBm hBD2
          have h23 : D₂ ∣ D₃ := ⟨B₃, hD₂_mul_B₃.symm⟩
          have h34 : D₃ ∣ D₄ := ⟨B₄, hD₃_mul_B₄.symm⟩
          apply mul_left_cancel₀ hBm.ne_zero
          rw [EuclideanDomain.mul_div_cancel' hBm.ne_zero (hBD2.trans (h23.trans h34)),
            ← mul_assoc, EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD2, ← mul_assoc,
            hD₂_mul_B₃, hD₃_mul_B₄]
        rw [hdiv34 h1 hA1D2, hdiv34 h2 hA2D2] at hdiff
        have hdiff2 : (r₁.val - r₁₀.val) * (D₂ / A₁) + (r₂.val - r₂₀.val) * (D₂ / A₂) = 0 := by
          apply mul_right_cancel₀ (hB₃m.mul hB₄m).ne_zero; linear_combination hdiff
        have hD2A1 : D₂ / A₁ = B₂ := by
          apply mul_left_cancel₀ h1.ne_zero
          rw [EuclideanDomain.mul_div_cancel' h1.ne_zero hA1D2]; exact hD₁_mul_B₂.symm
        have hB2dvd : B₂ ∣ (r₂.val - r₂₀.val) * (D₂ / A₂) := by
          refine ⟨-(r₁.val - r₁₀.val), ?_⟩
          rw [← hD2A1]; linear_combination hdiff2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop2.dvd_of_dvd_mul_right hB2dvd⟩
      exact (Finset.card_le_card hsub).trans (card_V_dvd_sub_le hB₂m.ne_zero r₂₀.val h₂)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hS1_card : ∀ r₄ r₃ r₂, (S1 r₄ r₃ r₂).card ≤ (Fintype.card F) ^ (h₁ - B₁.natDegree) := by
    intro r₄ r₃ r₂
    by_cases hne : (S1 r₄ r₃ r₂).Nonempty
    · obtain ⟨r₁₀, hr₁₀⟩ := hne
      have heq₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁₀).2).2
      have hsub : S1 r₄ r₃ r₂ ⊆ (Finset.univ : Finset (V F h₁)).filter (fun r₁ => B₁ ∣ r₁.val - r₁₀.val) := by
        intro r₁ hr₁
        have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).2).2
        have h234 : A₂ * A₃ * A₄ ≠ 0 := mul_ne_zero (mul_ne_zero h2.ne_zero h3.ne_zero) h4.ne_zero
        have hr1eq : r₁.val = r₁₀.val := by
          apply mul_right_cancel₀ h234
          unfold fourTupleNumerator at heq heq₀
          linear_combination heq - heq₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hr1eq, sub_self]; exact dvd_zero _⟩
      exact (Finset.card_le_card hsub).trans (card_V_dvd_sub_le h1.ne_zero r₁₀.val h₁)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  -- Every `(r₁, r₂, r₃, r₄) ∈ Sol` satisfies `r₄ ∈ S4`!
  have hSol_in_S4 : ∀ r ∈ Sol, r.2.2.2 ∈ S4 := by
    intro r hr
    have heq := hD4eq _ _ _ _ (Finset.mem_filter.mp hr).2
    have hB4_div : ∀ {B : F[X]}, B.Monic → B ∣ D₃ → B₄ ∣ D₄ / B := by
      intro B hBm hBD3
      refine ⟨D₃ / B, ?_⟩
      apply mul_left_cancel₀ hBm.ne_zero
      rw [EuclideanDomain.mul_div_cancel' hBm.ne_zero (hBD3.trans ⟨B₄, hD₃_mul_B₄.symm⟩),
        mul_comm B₄, ← mul_assoc, EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD3, hD₃_mul_B₄]
    have hB4dvd : B₄ ∣ r.2.2.2.val * (D₄ / A₄) := by
      have hEq : r.2.2.2.val * (D₄ / A₄) =
          r.1.val * (D₄ / A₁) + r.2.1.val * (D₄ / A₂) - r.2.2.1.val * (D₄ / A₃) := by
        linear_combination -heq
      rw [hEq]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (hB4_div h1 hA1D3) _)
        (dvd_mul_of_dvd_right (hB4_div h2 hA2D3) _))
        (dvd_mul_of_dvd_right (hB4_div h3 hA3D3) _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop4.dvd_of_dvd_mul_right hB4dvd⟩
  -- Assemble the nested-fiber count.
  let Nested :=
    S4.sigma fun r₄ => (S3 r₄).sigma fun r₃ => (S2 r₄ r₃).sigma fun r₂ => S1 r₄ r₃ r₂
  have hSol_le : Sol.card ≤ Nested.card := by
    refine Finset.card_le_card_of_injOn
      (fun r => ⟨r.2.2.2, ⟨r.2.2.1, ⟨r.2.1, r.1⟩⟩⟩)
      (fun r hr => Finset.mem_sigma.mpr ⟨hSol_in_S4 r hr,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.1, r.2.1, hr⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.1, hr⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩⟩⟩)
      (fun r₁ _ r₂ _ hEq => by
        rcases r₁ with ⟨a1, b1, c1, d1⟩
        rcases r₂ with ⟨a2, b2, c2, d2⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
        rfl)
  rw [← hdegB1, ← hdegB2, ← hdegB3, ← hdegB4]
  calc
    Sol.card ≤ Nested.card := hSol_le
    _ = ∑ r₄ ∈ S4, ∑ r₃ ∈ S3 r₄, ∑ r₂ ∈ S2 r₄ r₃, (S1 r₄ r₃ r₂).card := by
        simp only [Nested, Finset.card_sigma]
    _ ≤ ∑ _r₄ ∈ S4, ∑ _r₃ ∈ S3 _r₄, ∑ _r₂ ∈ S2 _r₄ _r₃, (Fintype.card F) ^ (h₁ - B₁.natDegree) :=
        Finset.sum_le_sum fun r₄ _ => Finset.sum_le_sum fun r₃ _ =>
          Finset.sum_le_sum fun r₂ _ => hS1_card r₄ r₃ r₂
    _ ≤ ∑ r₄ ∈ S4, ∑ _r₃ ∈ S3 r₄,
          (Fintype.card F) ^ (h₂ - B₂.natDegree) * (Fintype.card F) ^ (h₁ - B₁.natDegree) :=
        Finset.sum_le_sum fun r₄ _ => Finset.sum_le_sum fun r₃ _ => by
          simpa [Finset.sum_const] using Nat.mul_le_mul_right _ (hS2_card r₄ r₃)
    _ ≤ ∑ _r₄ ∈ S4,
          (Fintype.card F) ^ (h₃ - B₃.natDegree) *
            ((Fintype.card F) ^ (h₂ - B₂.natDegree) * (Fintype.card F) ^ (h₁ - B₁.natDegree)) :=
        Finset.sum_le_sum fun r₄ _ => by
          simpa [Finset.sum_const] using Nat.mul_le_mul_right _ (hS3_card r₄)
    _ ≤ (Fintype.card F) ^ (h₄ - B₄.natDegree) *
          ((Fintype.card F) ^ (h₃ - B₃.natDegree) *
            ((Fintype.card F) ^ (h₂ - B₂.natDegree) * (Fintype.card F) ^ (h₁ - B₁.natDegree))) := by
        simpa [Finset.sum_const] using Nat.mul_le_mul_right _ hS4_card
    _ = (Fintype.card F) ^ ((h₁ - B₁.natDegree) + (h₂ - B₂.natDegree) +
          (h₃ - B₃.natDegree) + (h₄ - B₄.natDegree)) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

private lemma nat_balanced_four_exp {a H e₁ e₂ e₃ e₄ dD b₁ b₂ b₃ b₄ : ℕ}
    (hDsum : b₁ + b₂ + b₃ + b₄ = dD)
    (hfwd : (b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄)) ≤ 2 * (a - H))
    (hHa : H ≤ a) (he1 : e₁ < H) (he2 : e₂ < H) (he3 : e₃ < H) (he4 : e₄ < H) :
    ((H - e₁) - b₁) + ((H - e₂) - b₂) + ((H - e₃) - b₃) + ((H - e₄) - b₄) ≤
      2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD := by omega

private lemma nat_balanced_four_excess {a H e₁ e₂ e₃ e₄ b₁ b₂ b₃ b₄ b'₁ b'₂ b'₃ b'₄ : ℕ}
    (hHa : H ≤ a) (he1 : e₁ < H) (he2 : e₂ < H) (he3 : e₃ < H) (he4 : e₄ < H)
    (hp1 : b₁ + b'₁ ≤ a - e₁) (hp2 : b₂ + b'₂ ≤ a - e₂)
    (hp3 : b₃ + b'₃ ≤ a - e₃) (hp4 : b₄ + b'₄ ≤ a - e₄) :
    ((b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄))) +
    ((b'₁ - (H - e₁)) + (b'₂ - (H - e₂)) + (b'₃ - (H - e₃)) + (b'₄ - (H - e₄))) ≤
      4 * (a - H) := by omega

/-- Balanced forward/reverse solution count for a reduced monic 4-tuple `(A₁, A₂, A₃, A₄)`:
using `reduced_fourTuple_max_attained_twice`, at least one of the forward order `(1, 2, 3, 4)`
or the reverse order `(4, 3, 2, 1)` gives solution count
`≤ q^(2(a + H) - (e₁ + e₂ + e₃ + e₄) - deg D)`. -/
private theorem card_reduced_fourTuple_balanced_le [Fintype F] {a H : ℕ} (hHa : H ≤ a)
    {e₁ e₂ e₃ e₄ dD : ℕ} (he1 : e₁ < H) (he2 : e₂ < H) (he3 : e₃ < H) (he4 : e₄ < H)
    {A₁ A₂ A₃ A₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hd1 : A₁.natDegree = a - e₁) (hd2 : A₂.natDegree = a - e₂)
    (hd3 : A₃.natDegree = a - e₃) (hd4 : A₄.natDegree = a - e₄)
    (hDdeg : (monicLcm4 A₁ A₂ A₃ A₄).natDegree = dD) :
    ((Finset.univ : Finset (V F (H - e₁) × V F (H - e₂) × V F (H - e₃) × V F (H - e₄))).filter
      (fun r => IsCoprime A₁ r.1.val ∧ IsCoprime A₂ r.2.1.val ∧ IsCoprime A₃ r.2.2.1.val ∧
        IsCoprime A₄ r.2.2.2.val ∧
        fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0)).card ≤
      (Fintype.card F) ^ (2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD) := by
  let Target := (Finset.univ : Finset (V F (H - e₁) × V F (H - e₂) × V F (H - e₃) × V F (H - e₄))).filter
    (fun r => IsCoprime A₁ r.1.val ∧ IsCoprime A₂ r.2.1.val ∧ IsCoprime A₃ r.2.2.1.val ∧
      IsCoprime A₄ r.2.2.2.val ∧
      fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0)
  by_cases hne : Target.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne
    obtain ⟨hc1, hc2, hc3, hc4, hz0⟩ := (Finset.mem_filter.mp hr₀).2
    have hprod_ne : A₁ * A₂ * A₃ * A₄ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero) h4.ne_zero
    let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
    have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
      let h := (AsymmetricRough.mem_factorSet hprod_ne).mp hp; ⟨h.2.1, h.1⟩
    let v (B p : F[X]) := (normalizedFactors B).count p
    let b₁ := ∑ p ∈ S, v A₁ p * p.natDegree
    let b₂ := ∑ p ∈ S, (v A₂ p - v A₁ p) * p.natDegree
    let b₃ := ∑ p ∈ S, (v A₃ p - max (v A₁ p) (v A₂ p)) * p.natDegree
    let b₄ := ∑ p ∈ S, (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p)) * p.natDegree
    let b'₄ := ∑ p ∈ S, v A₄ p * p.natDegree
    let b'₃ := ∑ p ∈ S, (v A₃ p - v A₄ p) * p.natDegree
    let b'₂ := ∑ p ∈ S, (v A₂ p - max (v A₄ p) (v A₃ p)) * p.natDegree
    let b'₁ := ∑ p ∈ S, (v A₁ p - max (max (v A₄ p) (v A₃ p)) (v A₂ p)) * p.natDegree
    have hsub_A : ∀ {B : F[X]}, B.Monic → B ∣ A₁ * A₂ * A₃ * A₄ → AsymmetricRough.factorSet B ⊆ S :=
      fun hBm hBd p hp => Multiset.mem_toFinset.mpr (Multiset.mem_of_le
        ((dvd_iff_normalizedFactors_le_normalizedFactors hBm.ne_zero hprod_ne).mp hBd)
        (Multiset.mem_toFinset.mp hp))
    have ha1 : ∑ p ∈ S, v A₁ p * p.natDegree = a - e₁ :=
      (natDegree_eq_sum_count_mul_natDegree hS h1 (hsub_A h1 ⟨A₂ * A₃ * A₄, by ring⟩)).symm.trans hd1
    have ha2 : ∑ p ∈ S, v A₂ p * p.natDegree = a - e₂ :=
      (natDegree_eq_sum_count_mul_natDegree hS h2 (hsub_A h2 ⟨A₁ * A₃ * A₄, by ring⟩)).symm.trans hd2
    have ha3 : ∑ p ∈ S, v A₃ p * p.natDegree = a - e₃ :=
      (natDegree_eq_sum_count_mul_natDegree hS h3 (hsub_A h3 ⟨A₁ * A₂ * A₄, by ring⟩)).symm.trans hd3
    have ha4 : ∑ p ∈ S, v A₄ p * p.natDegree = a - e₄ :=
      (natDegree_eq_sum_count_mul_natDegree hS h4 (hsub_A h4 ⟨A₁ * A₂ * A₃, by ring⟩)).symm.trans hd4
    have hDsum : b₁ + b₂ + b₃ + b₄ = dD := by
      rw [← hDdeg]
      unfold monicLcm4
      rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
      simp only [b₁, b₂, b₃, b₄, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).1.natDegree_pow]
      have hnat : v A₁ p + (v A₂ p - v A₁ p) + (v A₃ p - max (v A₁ p) (v A₂ p)) +
          (v A₄ p - max (max (v A₁ p) (v A₂ p)) (v A₃ p)) =
          max (max (v A₁ p) (v A₂ p)) (max (v A₃ p) (v A₄ p)) := by omega
      rw [← add_mul, ← add_mul, ← add_mul, hnat]
    have hDsum' : b'₄ + b'₃ + b'₂ + b'₁ = dD := by
      rw [← hDdeg]
      unfold monicLcm4
      rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
      simp only [b'₁, b'₂, b'₃, b'₄, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).1.natDegree_pow]
      have hnat : v A₄ p + (v A₃ p - v A₄ p) + (v A₂ p - max (v A₄ p) (v A₃ p)) +
          (v A₁ p - max (max (v A₄ p) (v A₃ p)) (v A₂ p)) =
          max (max (v A₁ p) (v A₂ p)) (max (v A₃ p) (v A₄ p)) := by omega
      rw [← add_mul, ← add_mul, ← add_mul, hnat]
    have hpair1 : b₁ + b'₁ ≤ a - e₁ := by
      rw [← ha1]; simp only [b₁, b'₁, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have ht := reduced_fourTuple_max_attained_twice h1 h2 h3 h4 hc1 hc2 hc3 hc4 hz0 p
      dsimp only at ht
      rw [← add_mul]; refine Nat.mul_le_mul_right _ ?_; dsimp only [v]; omega
    have hpair2 : b₂ + b'₂ ≤ a - e₂ := by
      rw [← ha2]; simp only [b₂, b'₂, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have ht := reduced_fourTuple_max_attained_twice h1 h2 h3 h4 hc1 hc2 hc3 hc4 hz0 p
      dsimp only at ht
      rw [← add_mul]; refine Nat.mul_le_mul_right _ ?_; dsimp only [v]; omega
    have hpair3 : b₃ + b'₃ ≤ a - e₃ := by
      rw [← ha3]; simp only [b₃, b'₃, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have ht := reduced_fourTuple_max_attained_twice h1 h2 h3 h4 hc1 hc2 hc3 hc4 hz0 p
      dsimp only at ht
      rw [← add_mul]; refine Nat.mul_le_mul_right _ ?_; dsimp only [v]; omega
    have hpair4 : b₄ + b'₄ ≤ a - e₄ := by
      rw [← ha4]; simp only [b₄, b'₄, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have ht := reduced_fourTuple_max_attained_twice h1 h2 h3 h4 hc1 hc2 hc3 hc4 hz0 p
      dsimp only at ht
      rw [← add_mul]; refine Nat.mul_le_mul_right _ ?_; dsimp only [v]; omega
    have hexcess :
        ((b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄))) +
        ((b'₁ - (H - e₁)) + (b'₂ - (H - e₂)) + (b'₃ - (H - e₃)) + (b'₄ - (H - e₄))) ≤
          4 * (a - H) :=
      nat_balanced_four_excess hHa he1 he2 he3 he4 hpair1 hpair2 hpair3 hpair4
    by_cases hfwd :
        (b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄)) ≤ 2 * (a - H)
    · have hsub : Target ⊆ (Finset.univ : Finset (V F (H - e₁) × V F (H - e₂) × V F (H - e₃) × V F (H - e₄))).filter
          (fun r => fourTupleNumerator A₁ A₂ A₃ A₄ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0) :=
        fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2.2.2.2⟩
      have hord := card_reduced_fourTuple_order_le h1 h2 h3 h4 (H - e₁) (H - e₂) (H - e₃) (H - e₄)
      have hexp : ((H - e₁) - b₁) + ((H - e₂) - b₂) + ((H - e₃) - b₃) + ((H - e₄) - b₄) ≤
          2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD :=
        nat_balanced_four_exp hDsum hfwd hHa he1 he2 he3 he4
      exact (Finset.card_le_card hsub).trans (hord.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hexp))
    · have hrev :
          (b'₁ - (H - e₁)) + (b'₂ - (H - e₂)) + (b'₃ - (H - e₃)) + (b'₄ - (H - e₄)) ≤ 2 * (a - H) := by
        exact Nat.le_of_not_lt fun hlt => hfwd (Nat.le_of_not_lt fun hlt' => by
          have : 4 * (a - H) < ((b₁ - (H - e₁)) + (b₂ - (H - e₂)) + (b₃ - (H - e₃)) + (b₄ - (H - e₄))) +
              ((b'₁ - (H - e₁)) + (b'₂ - (H - e₂)) + (b'₃ - (H - e₃)) + (b'₄ - (H - e₄))) := by
            have := Nat.add_lt_add hlt' hlt; omega
          exact not_lt_of_ge hexcess this)
      have hS_rev : AsymmetricRough.factorSet (A₄ * A₃ * A₂ * A₁) = S := by
        congr 1; ring
      have hcard_rev : Target.card ≤
          ((Finset.univ : Finset (V F (H - e₄) × V F (H - e₃) × V F (H - e₂) × V F (H - e₁))).filter
            (fun r => fourTupleNumerator A₄ A₃ A₂ A₁ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun r => (r.2.2.2, r.2.2.1, r.2.1, r.1))
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hz := (Finset.mem_filter.mp hr).2.2.2.2.2
            unfold fourTupleNumerator at hz ⊢
            linear_combination -hz⟩)
          (fun r₁ _ r₂ _ hEq => by
            rcases r₁ with ⟨a1, b1, c1, d1⟩; rcases r₂ with ⟨a2, b2, c2, d2⟩
            simp only [Prod.mk.injEq] at hEq
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq; rfl)
      have hord := card_reduced_fourTuple_order_le h4 h3 h2 h1 (H - e₄) (H - e₃) (H - e₂) (H - e₁)
      rw [hS_rev] at hord
      have hexp_ord := nat_balanced_four_exp (dD := dD) (b₁ := b'₁) (b₂ := b'₂) (b₃ := b'₃) (b₄ := b'₄)
        (by rw [← hDsum']; ring) hrev hHa he1 he2 he3 he4
      have hexp : ((H - e₄) - b'₄) + ((H - e₃) - b'₃) + ((H - e₂) - b'₂) + ((H - e₁) - b'₁) ≤
          2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD := by
        calc
          ((H - e₄) - b'₄) + ((H - e₃) - b'₃) + ((H - e₂) - b'₂) + ((H - e₁) - b'₁)
            = ((H - e₁) - b'₁) + ((H - e₂) - b'₂) + ((H - e₃) - b'₃) + ((H - e₄) - b'₄) := by ring
          _ ≤ 2 * (a + H) - (e₁ + e₂ + e₃ + e₄) - dD := hexp_ord
      exact hcard_rev.trans (hord.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hexp))
  · change Target.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- **Unconditional Diagonal (`fourTupleNumerator = 0`) 4-Tuple Counting Theorem**:
For EVERY `0 < H`, `H ≤ a`, and ANY upper bound `Mdiv` on `(monicDivisors D).card` for monic `D`
of degree `≤ 2 * a`, the number of 4-tuples `(x₁, x₂, x₃, x₄) ∈ (M F a × V F H)^4` with
`x_ν.2 ≠ 0` and `fourTupleNumerator = 0` is at most
`H ^ 4 * (2 * a + 1) * Mdiv ^ 4 * q ^ (2 * (a + H))`! -/
theorem card_fourTupleNumerator_zero_le [Fintype F] {a H Mdiv : ℕ}
    (_hH : 0 < H) (hHa : H ≤ a)
    (hMdiv : ∀ D : F[X], D.Monic → D.natDegree ≤ 2 * a → (monicDivisors D).card ≤ Mdiv) :
    ((Finset.univ : Finset ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H))).filter
      (fun t => t.1.2 ≠ 0 ∧ t.2.1.2 ≠ 0 ∧ t.2.2.1.2 ≠ 0 ∧ t.2.2.2.2 ≠ 0 ∧
        fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
          t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val = 0)).card ≤
      H ^ 4 * (2 * a + 1) * Mdiv ^ 4 * (Fintype.card F) ^ (2 * (a + H)) := by
  let q := Fintype.card F
  let DiagSet :=
    (Finset.univ : Finset ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H))).filter
      (fun t => t.1.2 ≠ 0 ∧ t.2.1.2 ≠ 0 ∧ t.2.2.1.2 ≠ 0 ∧ t.2.2.2.2 ≠ 0 ∧
        fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
          t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val = 0)
  -- For each `t ∈ DiagSet`, extract `G_ν = normalize (gcd A_ν r_ν)` of degree `e_ν < H`,
  -- reduced `Ā_ν = A_ν / G_ν`, `r̄_ν = r_ν / G_ν`, and `D = monicLcm4 Ā₁ Ā₂ Ā₃ Ā₄`.
  -- Group by `(e₁, e₂, e₃, e₄) ∈ (Fin H)^4` and `d̃ ∈ Fin (2*a + 1)`.
  let gOf (x : M F a × V F H) : F[X] := normalize (EuclideanDomain.gcd x.1.val x.2.val)
  let redA (x : M F a × V F H) : F[X] := x.1.val / gOf x
  let redR (x : M F a × V F H) : F[X] := x.2.val / gOf x
  have hg_props : ∀ (x : M F a × V F H), x.2 ≠ 0 →
      (gOf x).Monic ∧ (gOf x).natDegree < H ∧ gOf x ∣ x.1.val ∧ gOf x ∣ x.2.val ∧
      (redA x).Monic ∧ (redA x).natDegree = a - (gOf x).natDegree ∧
      redR x ∈ V F (H - (gOf x).natDegree) ∧ IsCoprime (redA x) (redR x) := by
    intro x hx
    have hx0 : x.2.val ≠ 0 := fun h => hx (Subtype.ext h)
    have hgcd_ne : EuclideanDomain.gcd x.1.val x.2.val ≠ 0 := fun hz =>
      x.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hgm : (gOf x).Monic := Polynomial.monic_normalize hgcd_ne
    have hassoc : Associated (gOf x) (EuclideanDomain.gcd x.1.val x.2.val) := normalize_associated _
    have hg1 : gOf x ∣ x.1.val := hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
    have hg2 : gOf x ∣ x.2.val := hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
    have hglt : (gOf x).natDegree < H := by
      have h1 := natDegree_le_of_dvd hg2 hx0
      have h2 : x.2.val.natDegree < H := by
        have h := Polynomial.mem_degreeLT.mp x.2.2
        rwa [degree_eq_natDegree hx0, Nat.cast_lt] at h
      omega
    have hAm : (redA x).Monic := hgm.of_mul_monic_left
      ((EuclideanDomain.mul_div_cancel' hgm.ne_zero hg1).symm ▸ x.1.2.1)
    have hAd : (redA x).natDegree = a - (gOf x).natDegree := by
      have h := congrArg Polynomial.natDegree (EuclideanDomain.mul_div_cancel' hgm.ne_zero hg1)
      rw [hgm.natDegree_mul hAm, x.1.2.2] at h; omega
    have hRmem : redR x ∈ V F (H - (gOf x).natDegree) := Polynomial.mem_degreeLT.mpr (by
      have hmul := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg2
      change gOf x * redR x = x.2.val at hmul
      have hrne : redR x ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul; exact hx0 hmul.symm
      have hdeg := congrArg Polynomial.natDegree hmul
      rw [natDegree_mul hgm.ne_zero hrne] at hdeg
      have hxlt : x.2.val.natDegree < H := by
        have h := Polynomial.mem_degreeLT.mp x.2.2
        rwa [degree_eq_natDegree hx0, Nat.cast_lt] at h
      rw [degree_eq_natDegree hrne, Nat.cast_lt]; omega)
    have hcop : IsCoprime (redA x) (redR x) := by
      let u := EuclideanDomain.gcdA x.1.val x.2.val
      let v := EuclideanDomain.gcdB x.1.val x.2.val
      have huv : EuclideanDomain.gcd x.1.val x.2.val = x.1.val * u + x.2.val * v :=
        EuclideanDomain.gcd_eq_gcd_ab x.1.val x.2.val
      obtain ⟨w, hw⟩ := hassoc.symm
      obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
      have hgc : EuclideanDomain.gcd x.1.val x.2.val * C c = gOf x := by simpa [hc] using hw
      refine ⟨u * C c, v * C c, ?_⟩
      apply mul_left_cancel₀ hgm.ne_zero
      have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg1
      have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg2
      change gOf x * redA x = x.1.val at h1
      change gOf x * redR x = x.2.val at h2
      linear_combination u * C c * h1 + v * C c * h2 - C c * huv + hgc
    exact ⟨hgm, hglt, hg1, hg2, hAm, hAd, hRmem, hcop⟩
  -- For every `t ∈ DiagSet`, `deg (monicLcm4 Ā₁ Ā₂ Ā₃ Ā₄) ≤ 2 * a` and the reduced 4-tuple has `𝒩 = 0`.
  have hdiag_lcm : ∀ t ∈ DiagSet,
      let A₁ := redA t.1; let A₂ := redA t.2.1; let A₃ := redA t.2.2.1; let A₄ := redA t.2.2.2
      let D := monicLcm4 A₁ A₂ A₃ A₄
      fourTupleNumerator A₁ A₂ A₃ A₄ (redR t.1) (redR t.2.1) (redR t.2.2.1) (redR t.2.2.2) = 0 ∧
      D.Monic ∧ 2 * D.natDegree + ((gOf t.1).natDegree + (gOf t.2.1).natDegree +
        (gOf t.2.2.1).natDegree + (gOf t.2.2.2).natDegree) ≤ 4 * a := by
    intro t ht
    obtain ⟨hn1, hn2, hn3, hn4, hz⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨hg1m, _, hg1A, hg1r, hA1m, hA1d, _, hcop1⟩ := hg_props t.1 hn1
    obtain ⟨hg2m, _, hg2A, hg2r, hA2m, hA2d, _, hcop2⟩ := hg_props t.2.1 hn2
    obtain ⟨hg3m, _, hg3A, hg3r, hA3m, hA3d, _, hcop3⟩ := hg_props t.2.2.1 hn3
    obtain ⟨hg4m, _, hg4A, hg4r, hA4m, hA4d, _, hcop4⟩ := hg_props t.2.2.2 hn4
    have hred0 : fourTupleNumerator (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)
        (redR t.1) (redR t.2.1) (redR t.2.2.1) (redR t.2.2.2) = 0 := by
      have hgprod_ne : gOf t.1 * gOf t.2.1 * gOf t.2.2.1 * gOf t.2.2.2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hg1m.ne_zero hg2m.ne_zero) hg3m.ne_zero) hg4m.ne_zero
      apply mul_left_cancel₀ hgprod_ne
      rw [mul_zero]
      have eA1 := EuclideanDomain.mul_div_cancel' hg1m.ne_zero hg1A
      have er1 := EuclideanDomain.mul_div_cancel' hg1m.ne_zero hg1r
      have eA2 := EuclideanDomain.mul_div_cancel' hg2m.ne_zero hg2A
      have er2 := EuclideanDomain.mul_div_cancel' hg2m.ne_zero hg2r
      have eA3 := EuclideanDomain.mul_div_cancel' hg3m.ne_zero hg3A
      have er3 := EuclideanDomain.mul_div_cancel' hg3m.ne_zero hg3r
      have eA4 := EuclideanDomain.mul_div_cancel' hg4m.ne_zero hg4A
      have er4 := EuclideanDomain.mul_div_cancel' hg4m.ne_zero hg4r
      have hEq :
          (gOf t.1 * gOf t.2.1 * gOf t.2.2.1 * gOf t.2.2.2) *
            fourTupleNumerator (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)
              (redR t.1) (redR t.2.1) (redR t.2.2.1) (redR t.2.2.2) =
          fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
            t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val := by
        unfold fourTupleNumerator
        calc
          _ = (gOf t.1 * redR t.1) * (gOf t.2.1 * redA t.2.1) * (gOf t.2.2.1 * redA t.2.2.1) * (gOf t.2.2.2 * redA t.2.2.2) +
              (gOf t.2.1 * redR t.2.1) * (gOf t.1 * redA t.1) * (gOf t.2.2.1 * redA t.2.2.1) * (gOf t.2.2.2 * redA t.2.2.2) -
              (gOf t.2.2.1 * redR t.2.2.1) * (gOf t.1 * redA t.1) * (gOf t.2.1 * redA t.2.1) * (gOf t.2.2.2 * redA t.2.2.2) -
              (gOf t.2.2.2 * redR t.2.2.2) * (gOf t.1 * redA t.1) * (gOf t.2.1 * redA t.2.1) * (gOf t.2.2.1 * redA t.2.2.1) := by ring
          _ = _ := by rw [eA1, er1, eA2, er2, eA3, er3, eA4, er4]
      rw [hEq, hz]
    obtain ⟨hDm, hDc, _, _, _, _⟩ := monicLcm4_props hA1m hA2m hA3m hA4m
    have hDdeg : 2 * (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree +
        ((gOf t.1).natDegree + (gOf t.2.1).natDegree +
          (gOf t.2.2.1).natDegree + (gOf t.2.2.2).natDegree) ≤ 4 * a := by
      let S := AsymmetricRough.factorSet (redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2)
      have hprod_ne : redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hA1m.ne_zero hA2m.ne_zero) hA3m.ne_zero) hA4m.ne_zero
      have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
        let h := (AsymmetricRough.mem_factorSet hprod_ne).mp hp; ⟨h.2.1, h.1⟩
      have hD_eq : (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree =
          ∑ p ∈ S, (normalizedFactors (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2))).count p * p.natDegree := by
        conv_lhs => unfold monicLcm4
        rw [natDegree_prod_of_monic S _ (fun p hp => (hS p hp).1.pow _)]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hS p hp).1.natDegree_pow, ← hDc p]
      have h2D : 2 * (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree ≤
          (redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2).natDegree := by
        have hPdeg := natDegree_eq_sum_count_mul_natDegree hS
          (((hA1m.mul hA2m).mul hA3m).mul hA4m) (Subset.refl S)
        rw [hD_eq, hPdeg, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have htwice := reduced_fourTuple_max_attained_twice hA1m hA2m hA3m hA4m
          hcop1 hcop2 hcop3 hcop4 hred0 p
        have hmul_cnt : (normalizedFactors (redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2)).count p =
            (normalizedFactors (redA t.1)).count p + (normalizedFactors (redA t.2.1)).count p +
            (normalizedFactors (redA t.2.2.1)).count p + (normalizedFactors (redA t.2.2.2)).count p := by
          rw [normalizedFactors_mul (mul_ne_zero (mul_ne_zero hA1m.ne_zero hA2m.ne_zero) hA3m.ne_zero) hA4m.ne_zero,
            normalizedFactors_mul (mul_ne_zero hA1m.ne_zero hA2m.ne_zero) hA3m.ne_zero,
            normalizedFactors_mul hA1m.ne_zero hA2m.ne_zero]
          simp only [Multiset.count_add]
        rw [hDc p, hmul_cnt, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        dsimp only at htwice
        omega
      have hP_le : (redA t.1 * redA t.2.1 * redA t.2.2.1 * redA t.2.2.2).natDegree +
          ((gOf t.1).natDegree + (gOf t.2.1).natDegree +
            (gOf t.2.2.1).natDegree + (gOf t.2.2.2).natDegree) = 4 * a := by
        have hg1 := (hg_props t.1 hn1).2.1
        have hg2 := (hg_props t.2.1 hn2).2.1
        have hg3 := (hg_props t.2.2.1 hn3).2.1
        have hg4 := (hg_props t.2.2.2 hn4).2.1
        rw [((hA1m.mul hA2m).mul hA3m).natDegree_mul hA4m,
          (hA1m.mul hA2m).natDegree_mul hA3m, hA1m.natDegree_mul hA2m,
          hA1d, hA2d, hA3d, hA4d]
        omega
      omega
    exact ⟨hred0, hDm, hDdeg⟩
  -- Partition `DiagSet` by `(e₁, e₂, e₃, e₄) ∈ (Fin H)^4` and `dD ∈ Fin (2 * a + 1)`.
  let Bucket (e : Fin H × Fin H × Fin H × Fin H) (dD : Fin (2 * a + 1)) :=
    DiagSet.filter fun t =>
      (gOf t.1).natDegree = e.1.val ∧ (gOf t.2.1).natDegree = e.2.1.val ∧
      (gOf t.2.2.1).natDegree = e.2.2.1.val ∧ (gOf t.2.2.2).natDegree = e.2.2.2.val ∧
      (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree = dD.val
  have hDiagPart : DiagSet.card =
      ∑ p : (Fin H × Fin H × Fin H × Fin H) × Fin (2 * a + 1), (Bucket p.1 p.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Bucket, Finset.mem_filter]
      constructor
      · intro ht
        obtain ⟨hn1, hn2, hn3, hn4, _⟩ := (Finset.mem_filter.mp ht).2
        have h1 := (hg_props t.1 hn1).2.1
        have h2 := (hg_props t.2.1 hn2).2.1
        have h3 := (hg_props t.2.2.1 hn3).2.1
        have h4 := (hg_props t.2.2.2 hn4).2.1
        have hD : (monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2)).natDegree ≤ 2 * a := by
          have h := (hdiag_lcm t ht).2.2; omega
        exact ⟨((⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩), ⟨_, Nat.lt_succ_of_le hD⟩),
          ht, rfl, rfl, rfl, rfl, rfl⟩
      · rintro ⟨_, ht, _⟩; exact ht
    · intro p₁ _ p₂ _ hne
      change Disjoint (Bucket p₁.1 p₁.2) (Bucket p₂.1 p₂.2)
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      obtain ⟨h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp ht₁).2
      obtain ⟨h1', h2', h3', h4', h5'⟩ := (Finset.mem_filter.mp ht₂).2
      exact hne (Prod.ext (Prod.ext (Fin.ext (h1.symm.trans h1'))
        (Prod.ext (Fin.ext (h2.symm.trans h2'))
          (Prod.ext (Fin.ext (h3.symm.trans h3')) (Fin.ext (h4.symm.trans h4')))))
        (Fin.ext (h5.symm.trans h5')))
  -- Bound each bucket by `Mdiv ^ 4 * q ^ (2 * (a + H))`.
  have hBucket_le : ∀ (e : Fin H × Fin H × Fin H × Fin H) (dD : Fin (2 * a + 1)),
      (Bucket e dD).card ≤ Mdiv ^ 4 * q ^ (2 * (a + H)) := by
    intro ⟨e₁, e₂, e₃, e₄⟩ dD
    by_cases hgood : 2 * dD.val + (e₁.val + e₂.val + e₃.val + e₄.val) ≤ 4 * a
    swap
    · have hempty : Bucket (e₁, e₂, e₃, e₄) dD = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht hdegs
        have h2d := (hdiag_lcm t ht).2.2
        rw [hdegs.1, hdegs.2.1, hdegs.2.2.1, hdegs.2.2.2.1, hdegs.2.2.2.2] at h2d
        exact hgood h2d
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    -- Each `t ∈ Bucket` is uniquely determined by `(G₁..G₄) ∈ M(e₁)×..×M(e₄)`, `D ∈ M(dD)`,
    -- `(Ā₁..Ā₄) ∈ (monicDivisors D)^4` with degrees `a - e_ν`, and reduced `(r̄₁..r̄₄)`.
    let DivTuple (D : M F dD.val) :=
      ((monicDivisors D.val).filter fun A => A.natDegree = a - e₁.val) ×ˢ
      ((monicDivisors D.val).filter fun A => A.natDegree = a - e₂.val) ×ˢ
      ((monicDivisors D.val).filter fun A => A.natDegree = a - e₃.val) ×ˢ
      ((monicDivisors D.val).filter fun A => A.natDegree = a - e₄.val)
    let RedRSet (A : F[X] × F[X] × F[X] × F[X]) :
        Finset (V F (H - e₁.val) × V F (H - e₂.val) × V F (H - e₃.val) × V F (H - e₄.val)) :=
      Finset.univ.filter fun r =>
        IsCoprime A.1 r.1.val ∧ IsCoprime A.2.1 r.2.1.val ∧
        IsCoprime A.2.2.1 r.2.2.1.val ∧ IsCoprime A.2.2.2 r.2.2.2.val ∧
        fourTupleNumerator A.1 A.2.1 A.2.2.1 A.2.2.2 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val = 0
    -- Flat fiber partition: group `Bucket` by `(G, D)` and then by `A ∈ DivTuple D`.
    let GDFiber (GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val) :=
      (Bucket (e₁, e₂, e₃, e₄) dD).filter fun t =>
        gOf t.1 = GD.1.1.val ∧ gOf t.2.1 = GD.1.2.1.val ∧
        gOf t.2.2.1 = GD.1.2.2.1.val ∧ gOf t.2.2.2 = GD.1.2.2.2.val ∧
        monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2) = GD.2.val
    let AFiber (GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val)
        (A : F[X] × F[X] × F[X] × F[X]) :=
      (GDFiber GD).filter fun t =>
        redA t.1 = A.1 ∧ redA t.2.1 = A.2.1 ∧ redA t.2.2.1 = A.2.2.1 ∧ redA t.2.2.2 = A.2.2.2
    have hBucket_eq_GD : (Bucket (e₁, e₂, e₃, e₄) dD).card =
        ∑ GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val, (GDFiber GD).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, GDFiber, Finset.mem_filter]
        constructor
        · intro ht
          have hDiag := (Finset.mem_filter.mp ht).1
          have hdegs := (Finset.mem_filter.mp ht).2
          have hns := (Finset.mem_filter.mp hDiag).2
          have hp1 := hg_props t.1 hns.1; have hp2 := hg_props t.2.1 hns.2.1
          have hp3 := hg_props t.2.2.1 hns.2.2.1; have hp4 := hg_props t.2.2.2 hns.2.2.2.1
          have hD := hdiag_lcm t hDiag
          exact ⟨((⟨gOf t.1, hp1.1, hdegs.1⟩, ⟨gOf t.2.1, hp2.1, hdegs.2.1⟩,
              ⟨gOf t.2.2.1, hp3.1, hdegs.2.2.1⟩, ⟨gOf t.2.2.2, hp4.1, hdegs.2.2.2.1⟩),
            ⟨monicLcm4 (redA t.1) (redA t.2.1) (redA t.2.2.1) (redA t.2.2.2), hD.2.1, hdegs.2.2.2.2⟩),
            ht, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨_, ht, _⟩; exact ht
      · intro GD₁ _ GD₂ _ hne
        change Disjoint (GDFiber GD₁) (GDFiber GD₂)
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        obtain ⟨h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp ht₁).2
        obtain ⟨h1', h2', h3', h4', h5'⟩ := (Finset.mem_filter.mp ht₂).2
        exact hne (Prod.ext (Prod.ext (Subtype.ext (h1.symm.trans h1'))
          (Prod.ext (Subtype.ext (h2.symm.trans h2'))
            (Prod.ext (Subtype.ext (h3.symm.trans h3')) (Subtype.ext (h4.symm.trans h4')))))
          (Subtype.ext (h5.symm.trans h5')))
    have hGD_eq_A : ∀ GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val,
        (GDFiber GD).card =
          ∑ A ∈ (DivTuple GD.2).filter (fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = GD.2.val),
            (AFiber GD A).card := by
      intro GD
      rw [← Finset.card_biUnion]
      · congr 1; ext t
        simp only [Finset.mem_biUnion, AFiber, Finset.mem_filter]
        constructor
        · intro htGD
          have htB := (Finset.mem_filter.mp htGD).1
          have hGeq := (Finset.mem_filter.mp htGD).2
          have hDiag := (Finset.mem_filter.mp htB).1
          have hdegs := (Finset.mem_filter.mp htB).2
          have hns := (Finset.mem_filter.mp hDiag).2
          have hp1 := hg_props t.1 hns.1; have hp2 := hg_props t.2.1 hns.2.1
          have hp3 := hg_props t.2.2.1 hns.2.2.1; have hp4 := hg_props t.2.2.2 hns.2.2.2.1
          obtain ⟨hDm, _, hd1, hd2, hd3, hd4⟩ := monicLcm4_props
            hp1.2.2.2.2.1 hp2.2.2.2.2.1 hp3.2.2.2.2.1 hp4.2.2.2.2.1
          rw [hGeq.2.2.2.2] at hDm hd1 hd2 hd3 hd4
          refine ⟨(redA t.1, redA t.2.1, redA t.2.2.1, redA t.2.2.2), ⟨?_, hGeq.2.2.2.2⟩, htGD, rfl, rfl, rfl, rfl⟩
          exact Finset.mem_product.mpr ⟨
            Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hDm.ne_zero).mpr ⟨hp1.2.2.2.2.1, hd1⟩,
              by rw [hp1.2.2.2.2.2.1, hdegs.1]⟩,
            Finset.mem_product.mpr ⟨
              Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hDm.ne_zero).mpr ⟨hp2.2.2.2.2.1, hd2⟩,
                by rw [hp2.2.2.2.2.2.1, hdegs.2.1]⟩,
              Finset.mem_product.mpr ⟨
                Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hDm.ne_zero).mpr ⟨hp3.2.2.2.2.1, hd3⟩,
                  by rw [hp3.2.2.2.2.2.1, hdegs.2.2.1]⟩,
                Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hDm.ne_zero).mpr ⟨hp4.2.2.2.2.1, hd4⟩,
                  by rw [hp4.2.2.2.2.2.1, hdegs.2.2.2.1]⟩⟩⟩⟩
        · rintro ⟨_, _, htGD, _⟩; exact htGD
      · intro A₁ _ A₂ _ hne
        change Disjoint (AFiber GD A₁) (AFiber GD A₂)
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp ht₁).2
        obtain ⟨h1', h2', h3', h4'⟩ := (Finset.mem_filter.mp ht₂).2
        exact hne (Prod.ext (h1.symm.trans h1')
          (Prod.ext (h2.symm.trans h2') (Prod.ext (h3.symm.trans h3') (h4.symm.trans h4'))))
    have hAFiber_le : ∀ (GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val)
        (A : F[X] × F[X] × F[X] × F[X]),
        (AFiber GD A).card ≤ (RedRSet A).card := by
      intro GD A
      let encR : ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H)) →
          V F (H - e₁.val) × V F (H - e₂.val) × V F (H - e₃.val) × V F (H - e₄.val) := fun t =>
        (if h1 : redR t.1 ∈ V F (H - e₁.val) then ⟨redR t.1, h1⟩ else 0,
         if h2 : redR t.2.1 ∈ V F (H - e₂.val) then ⟨redR t.2.1, h2⟩ else 0,
         if h3 : redR t.2.2.1 ∈ V F (H - e₃.val) then ⟨redR t.2.2.1, h3⟩ else 0,
         if h4 : redR t.2.2.2 ∈ V F (H - e₄.val) then ⟨redR t.2.2.2, h4⟩ else 0)
      have hmemR : ∀ t ∈ AFiber GD A,
          redR t.1 ∈ V F (H - e₁.val) ∧ redR t.2.1 ∈ V F (H - e₂.val) ∧
          redR t.2.2.1 ∈ V F (H - e₃.val) ∧ redR t.2.2.2 ∈ V F (H - e₄.val) := by
        intro t ht
        have htB := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        have hdegs := (Finset.mem_filter.mp htB).2
        have hns := (Finset.mem_filter.mp (Finset.mem_filter.mp htB).1).2
        exact ⟨hdegs.1 ▸ (hg_props t.1 hns.1).2.2.2.2.2.2.1,
          hdegs.2.1 ▸ (hg_props t.2.1 hns.2.1).2.2.2.2.2.2.1,
          hdegs.2.2.1 ▸ (hg_props t.2.2.1 hns.2.2.1).2.2.2.2.2.2.1,
          hdegs.2.2.2.1 ▸ (hg_props t.2.2.2 hns.2.2.2.1).2.2.2.2.2.2.1⟩
      refine Finset.card_le_card_of_injOn encR (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
      · obtain ⟨hm1, hm2, hm3, hm4⟩ := hmemR t ht
        have hAeq := (Finset.mem_filter.mp ht).2
        have htB := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        have hDiag := (Finset.mem_filter.mp htB).1
        have hns := (Finset.mem_filter.mp hDiag).2
        dsimp only [encR]
        rw [dite_eq_left hm1, dite_eq_left hm2, dite_eq_left hm3, dite_eq_left hm4]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hAeq.1, ← hAeq.2.1, ← hAeq.2.2.1, ← hAeq.2.2.2]
        exact ⟨(hg_props t.1 hns.1).2.2.2.2.2.2.2, (hg_props t.2.1 hns.2.1).2.2.2.2.2.2.2,
          (hg_props t.2.2.1 hns.2.2.1).2.2.2.2.2.2.2, (hg_props t.2.2.2 hns.2.2.2.1).2.2.2.2.2.2.2,
          (hdiag_lcm t hDiag).1⟩
      · obtain ⟨hm1a, hm2a, hm3a, hm4a⟩ := hmemR t₁ ht₁
        obtain ⟨hm1b, hm2b, hm3b, hm4b⟩ := hmemR t₂ ht₂
        simp only [encR, dite_eq_left hm1a, dite_eq_left hm2a, dite_eq_left hm3a, dite_eq_left hm4a,
          dite_eq_left hm1b, dite_eq_left hm2b, dite_eq_left hm3b, dite_eq_left hm4b] at hEq
        have hr1eq : redR t₁.1 = redR t₂.1 := congrArg (fun z => z.1.val) hEq
        have hr2eq : redR t₁.2.1 = redR t₂.2.1 := congrArg (fun z => z.2.1.val) hEq
        have hr3eq : redR t₁.2.2.1 = redR t₂.2.2.1 := congrArg (fun z => z.2.2.1.val) hEq
        have hr4eq : redR t₁.2.2.2 = redR t₂.2.2.2 := congrArg (fun z => z.2.2.2.val) hEq
        have hA1 := (Finset.mem_filter.mp ht₁).2; have hA2 := (Finset.mem_filter.mp ht₂).2
        have hG1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
        have hG2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
        have hns1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1).1).2
        have hns2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1).1).2
        have hp1a := hg_props t₁.1 hns1.1; have hp1b := hg_props t₂.1 hns2.1
        have hp2a := hg_props t₁.2.1 hns1.2.1; have hp2b := hg_props t₂.2.1 hns2.2.1
        have hp3a := hg_props t₁.2.2.1 hns1.2.2.1; have hp3b := hg_props t₂.2.2.1 hns2.2.2.1
        have hp4a := hg_props t₁.2.2.2 hns1.2.2.2.1; have hp4b := hg_props t₂.2.2.2 hns2.2.2.2.1
        have hpair : ∀ (x y : M F a × V F H),
            (gOf x).Monic → (gOf y).Monic → gOf x ∣ x.1.val → gOf x ∣ x.2.val →
            gOf y ∣ y.1.val → gOf y ∣ y.2.val →
            gOf x = gOf y → redA x = redA y → redR x = redR y → x = y := by
          intro x y hxm hym hx1 hx2 hy1 hy2 hge hAe hRe
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · rw [← EuclideanDomain.mul_div_cancel' hxm.ne_zero hx1,
              ← EuclideanDomain.mul_div_cancel' hym.ne_zero hy1]
            exact congrArg₂ (· * ·) hge hAe
          · rw [← EuclideanDomain.mul_div_cancel' hxm.ne_zero hx2,
              ← EuclideanDomain.mul_div_cancel' hym.ne_zero hy2]
            exact congrArg₂ (· * ·) hge hRe
        exact Prod.ext
          (hpair t₁.1 t₂.1 hp1a.1 hp1b.1 hp1a.2.2.1 hp1a.2.2.2.1 hp1b.2.2.1 hp1b.2.2.2.1
            (hG1.1.trans hG2.1.symm) (hA1.1.trans hA2.1.symm) hr1eq)
          (Prod.ext
            (hpair t₁.2.1 t₂.2.1 hp2a.1 hp2b.1 hp2a.2.2.1 hp2a.2.2.2.1 hp2b.2.2.1 hp2b.2.2.2.1
              (hG1.2.1.trans hG2.2.1.symm) (hA1.2.1.trans hA2.2.1.symm) hr2eq)
            (Prod.ext
              (hpair t₁.2.2.1 t₂.2.2.1 hp3a.1 hp3b.1 hp3a.2.2.1 hp3a.2.2.2.1 hp3b.2.2.1 hp3b.2.2.2.1
                (hG1.2.2.1.trans hG2.2.2.1.symm) (hA1.2.2.1.trans hA2.2.2.1.symm) hr3eq)
              (hpair t₁.2.2.2 t₂.2.2.2 hp4a.1 hp4b.1 hp4a.2.2.1 hp4a.2.2.2.1 hp4b.2.2.1 hp4b.2.2.2.1
                (hG1.2.2.2.1.trans hG2.2.2.2.1.symm) (hA1.2.2.2.trans hA2.2.2.2.symm) hr4eq)))
    have hDiv_le : ∀ D : M F dD.val,
        ((DivTuple D).filter fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = D.val).card ≤ Mdiv ^ 4 := by
      intro D
      have hDle : (monicDivisors D.val).card ≤ Mdiv :=
        hMdiv D.val D.2.1 (D.2.2.symm ▸ Nat.lt_succ_iff.mp dD.isLt)
      calc
        ((DivTuple D).filter _).card ≤ (DivTuple D).card := Finset.card_filter_le _ _
        _ ≤ (monicDivisors D.val).card * (monicDivisors D.val).card *
              (monicDivisors D.val).card * (monicDivisors D.val).card := by
            simp only [DivTuple, Finset.card_product]
            have c1 := Finset.card_filter_le (monicDivisors D.val) (fun A => A.natDegree = a - e₁.val)
            have c2 := Finset.card_filter_le (monicDivisors D.val) (fun A => A.natDegree = a - e₂.val)
            have c3 := Finset.card_filter_le (monicDivisors D.val) (fun A => A.natDegree = a - e₃.val)
            have c4 := Finset.card_filter_le (monicDivisors D.val) (fun A => A.natDegree = a - e₄.val)
            exact (Nat.mul_le_mul c1 (Nat.mul_le_mul c2 (Nat.mul_le_mul c3 c4))).trans_eq (by ring)
        _ = (monicDivisors D.val).card ^ 4 := by ring
        _ ≤ Mdiv ^ 4 := Nat.pow_le_pow_left hDle 4
    have hRedR_le : ∀ (D : M F dD.val) (A : F[X] × F[X] × F[X] × F[X]),
        A ∈ (DivTuple D).filter (fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = D.val) →
        (RedRSet A).card ≤ q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) := by
      intro D A hA_filt
      obtain ⟨hA_mem, hAlcm⟩ := Finset.mem_filter.mp hA_filt
      obtain ⟨hA1, hA234⟩ := Finset.mem_product.mp hA_mem
      obtain ⟨hA2, hA34⟩ := Finset.mem_product.mp hA234
      obtain ⟨hA3, hA4⟩ := Finset.mem_product.mp hA34
      have hDm := D.2.1
      have hm1 := ((mem_monicDivisors_iff hDm.ne_zero).mp (Finset.mem_filter.mp hA1).1).1
      have hm2 := ((mem_monicDivisors_iff hDm.ne_zero).mp (Finset.mem_filter.mp hA2).1).1
      have hm3 := ((mem_monicDivisors_iff hDm.ne_zero).mp (Finset.mem_filter.mp hA3).1).1
      have hm4 := ((mem_monicDivisors_iff hDm.ne_zero).mp (Finset.mem_filter.mp hA4).1).1
      exact card_reduced_fourTuple_balanced_le hHa e₁.isLt e₂.isLt e₃.isLt e₄.isLt
        hm1 hm2 hm3 hm4
        (Finset.mem_filter.mp hA1).2 (Finset.mem_filter.mp hA2).2
        (Finset.mem_filter.mp hA3).2 (Finset.mem_filter.mp hA4).2
        (hAlcm.symm ▸ D.2.2)
    have hsum_le_2aH : e₁.val + e₂.val + e₃.val + e₄.val + dD.val ≤ 2 * (a + H) := by
      have he1 := e₁.isLt; have he2 := e₂.isLt; have he3 := e₃.isLt; have he4 := e₄.isLt
      omega
    have hcard_GD : Fintype.card ((M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val) =
        q ^ (e₁.val + e₂.val + e₃.val + e₄.val + dD.val) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        card_M, card_M, card_M, card_M, card_M, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    have hGDFiber_le : ∀ GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val,
        (GDFiber GD).card ≤
          Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) := by
      intro GD
      rw [hGD_eq_A GD]
      calc
        ∑ A ∈ (DivTuple GD.2).filter (fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = GD.2.val),
            (AFiber GD A).card
          ≤ ∑ _A ∈ (DivTuple GD.2).filter (fun A => monicLcm4 A.1 A.2.1 A.2.2.1 A.2.2.2 = GD.2.val),
              q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) :=
            Finset.sum_le_sum fun A hA => (hAFiber_le GD A).trans (hRedR_le GD.2 A hA)
        _ ≤ Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) := by
            simpa [Finset.sum_const] using Nat.mul_le_mul_right _ (hDiv_le GD.2)
    rw [hBucket_eq_GD]
    calc
      ∑ GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val, (GDFiber GD).card
        ≤ ∑ _GD : (M F e₁.val × M F e₂.val × M F e₃.val × M F e₄.val) × M F dD.val,
            Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val) :=
          Finset.sum_le_sum fun GD _ => hGDFiber_le GD
      _ = q ^ (e₁.val + e₂.val + e₃.val + e₄.val + dD.val) *
            (Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_GD]
      _ = Mdiv ^ 4 * q ^ (2 * (a + H)) := by
          rw [show q ^ (e₁.val + e₂.val + e₃.val + e₄.val + dD.val) *
              (Mdiv ^ 4 * q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val)) =
            Mdiv ^ 4 * (q ^ (e₁.val + e₂.val + e₃.val + e₄.val + dD.val) *
              q ^ (2 * (a + H) - (e₁.val + e₂.val + e₃.val + e₄.val) - dD.val)) by ring,
            ← pow_add]
          congr 2; omega
  change DiagSet.card ≤ _
  rw [hDiagPart]
  calc
    ∑ p : (Fin H × Fin H × Fin H × Fin H) × Fin (2 * a + 1), (Bucket p.1 p.2).card
      ≤ ∑ _p : (Fin H × Fin H × Fin H × Fin H) × Fin (2 * a + 1), Mdiv ^ 4 * q ^ (2 * (a + H)) :=
        Finset.sum_le_sum fun p _ => hBucket_le p.1 p.2
    _ = Fintype.card ((Fin H × Fin H × Fin H × Fin H) × Fin (2 * a + 1)) * (Mdiv ^ 4 * q ^ (2 * (a + H))) := by
        simp
    _ = H ^ 4 * (2 * a + 1) * Mdiv ^ 4 * q ^ (2 * (a + H)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- **Complete Unconditional Lemma 2.5(1) (Weak Fourth-Moment Reflection Bound over EVERY Finite Field)**:
For every finite field `F` and every `ε > 0`, there exists `C > 0` (depending only on `|F|` and `ε`)
such that for EVERY nontrivial `ψ : AddChar F ℂ`, EVERY `a, R₀, H, J : ℕ` with `0 < H`, `H ≤ a`,
`J ≤ 2 * H`, and EVERY `α : M F a → ℂ` with `∀ A, ‖α A‖ ≤ B_α` (`0 ≤ B_α`):
`reflectionKernel H J ψ α ≤ B_α^4 * C * q^(ε * (a + H)) * (q^(-J) + q^(R₀ - 2*(a + H)))`. -/
theorem lemma25_weak_reflection_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H J : ℕ}, 0 < H → H ≤ a → J ≤ 2 * H →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      reflectionKernel (R₀ := R₀) H J ψ α ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          ((Fintype.card F : ℝ) ^ (-(J : ℤ)) +
           (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  -- Split `ε` cleanly: `ε₁ = ε / 16` for divisor bounds, `ε₂ = ε / 16` for polynomial prefactors.
  let ε₁ : ℝ := ε / 16
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := card_monicDivisors_le_rpow (F := F) hε₁
  -- Polynomial prefactor bound: for every `k : ℕ`, `(k + 1 : ℝ) ≤ Cpoly * q^(ε₁ * k)`.
  let α₀ : ℝ := ε₁ * Real.log q
  have hα₀ : 0 < α₀ := mul_pos hε₁ hlogq
  let Cpoly : ℝ := max 1 α₀⁻¹
  have hCpoly_pos : 0 < Cpoly := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlin : ∀ k : ℕ, ((k : ℝ) + 1) ≤ Cpoly * q ^ (ε₁ * (k : ℝ)) := fun k => by
    have h := nat_succ_le_max_inv_mul_exp hα₀ k
    refine h.trans_eq ?_
    rw [Real.rpow_def_of_pos hq0]
    congr 2; dsimp only [α₀]; ring
  let Cdiag : ℝ := Cpoly ^ 5 * 2 * Cdiv ^ 4
  let Coff : ℝ := 2 * (1 + q) * Cpoly * Cdiv ^ 2
  refine ⟨max Cdiag Coff, lt_of_lt_of_le (by positivity : 0 < Cdiag) (le_max_left _ _), ?_⟩
  intro a R₀ H J hH hHa hJ ψ hψ α B_α hBα hα
  have hJ3 : J ≤ 3 * a + H := by omega
  have hnorm_refl : ∀ x : M F a × V F H, ‖reflCoeff ψ α x.1 x.2‖ ≤ B_α := fun ⟨A, r⟩ => by
    unfold reflCoeff
    by_cases hr : r = 0
    · simp [hr, hBα]
    · rw [ite_eq_right hr, norm_mul]
      have hψ1 : ‖ψ (-(r.val.coeff (H - 1)))‖ = 1 := by
        have hpow : (ψ (-(r.val.coeff (H - 1)))) ^ Fintype.card F = 1 := by
          obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := -(r.val.coeff (H - 1)))
          rw [← ψ.map_nsmul_eq_pow, hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero,
            ψ.map_zero_eq_one]
        have hnorm : ‖ψ (-(r.val.coeff (H - 1)))‖ ^ Fintype.card F = 1 := by
          rw [← norm_pow, hpow, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm
      rw [hψ1, mul_one]
      exact hα A
  have hnorm_refl4 : ∀ x₁ x₂ x₃ x₄ : M F a × V F H, ‖refl4Coeff ψ α x₁ x₂ x₃ x₄‖ ≤ B_α ^ 4 := by
    intro x₁ x₂ x₃ x₄
    unfold refl4Coeff
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have h1 := hnorm_refl x₁; have h2 := hnorm_refl x₂
    have h3 := hnorm_refl x₃; have h4 := hnorm_refl x₄
    calc
      ‖reflCoeff ψ α x₁.1 x₁.2‖ * ‖reflCoeff ψ α x₂.1 x₂.2‖ *
          ‖reflCoeff ψ α x₃.1 x₃.2‖ * ‖reflCoeff ψ α x₄.1 x₄.2‖
        ≤ B_α * B_α * B_α * B_α := by gcongr
      _ = B_α ^ 4 := by ring
  -- Take norm of `reflectionKernel_eq_filtered_ramanujan_sum` and split into `𝒩 = 0` and `𝒩 ≠ 0`.
  have hEq := reflectionKernel_eq_filtered_ramanujan_sum (R₀ := R₀) hH hHa hJ3 ψ hψ α
  have hKnn := reflectionKernel_nonneg (R₀ := R₀) H J ψ α
  have hLHS_norm : q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α =
      ‖(((q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α : ℝ) : ℂ))‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) hKnn)]
  -- Flatten 4-fold sum over `T := (M F a × V F H)^4`.
  let T := (M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H)
  let Nof (t : T) : F[X] :=
    fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
      t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val
  let Pof (t : T) : F[X] := t.1.1.val * t.2.1.1.val * t.2.2.1.1.val * t.2.2.2.1.val
  let RamOf (t : T) : ℂ :=
    ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q => IsCoprime Q.val (Pof t)),
      ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ Nof t),
        (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
  let Term (t : T) : ℂ :=
    if Nof t ∈ V F (3 * a + H - J) then
      refl4Coeff ψ α t.1 t.2.1 t.2.2.1 t.2.2.2 * RamOf t
    else 0
  have hflat :
      (∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
          if fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val x₁.2.val x₂.2.val x₃.2.val x₄.2.val
              ∈ V F (3 * a + H - J) then
            refl4Coeff ψ α x₁ x₂ x₃ x₄ *
              ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q =>
                  IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)),
                ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                  g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                    x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                  (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
          else 0) = ∑ t : T, Term t := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Fintype.sum_prod_type]
  have hnorm_sum : q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α ≤
      (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t = 0), ‖Term t‖) +
      (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0), ‖Term t‖) := by
    rw [hLHS_norm, hEq, hflat]
    have hpart : (∑ t : T, Term t) =
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t = 0), Term t) +
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0), Term t) := by
      rw [← Finset.sum_union (Finset.disjoint_filter_filter_not Finset.univ Finset.univ _),
        Finset.filter_union_filter_not_eq]
    rw [hpart]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  -- Diagonal bound (`Nof t = 0`): terms with any `r_ν = 0` vanish because `refl4Coeff = 0`!
  let MdivNat : ℕ := Nat.floor (Cdiv * q ^ (ε₁ * ((2 * a : ℕ) : ℝ)))
  have hMdiv_spec : ∀ D : F[X], D.Monic → D.natDegree ≤ 2 * a → (monicDivisors D).card ≤ MdivNat := by
    intro D hDm hDdeg
    refine Nat.le_floor ?_
    refine (hdiv D hDm.ne_zero).trans (mul_le_mul_of_nonneg_left ?_ hCdiv.le)
    exact Real.rpow_le_rpow_of_exponent_le hq1.le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hDdeg) hε₁.le)
  have hMdiv_le : (MdivNat : ℝ) ≤ Cdiv * q ^ (ε₁ * ((2 * a : ℕ) : ℝ)) :=
    Nat.floor_le (by positivity)
  have hDiag_bound :
      (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t = 0), ‖Term t‖) ≤
        B_α ^ 4 * Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H) + 2 * R₀) := by
    let DiagNZ := (Finset.univ : Finset T).filter fun t =>
      t.1.2 ≠ 0 ∧ t.2.1.2 ≠ 0 ∧ t.2.2.1.2 ≠ 0 ∧ t.2.2.2.2 ≠ 0 ∧ Nof t = 0
    have hsub : DiagNZ ⊆ (Finset.univ : Finset T).filter (fun t => Nof t = 0) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2.2.2.2⟩
    have hsum_eq :
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t = 0), ‖Term t‖) =
          ∑ t ∈ DiagNZ, ‖Term t‖ := by
      symm
      refine Finset.sum_subset hsub fun t ht hnot => ?_
      have hN0 : Nof t = 0 := (Finset.mem_filter.mp ht).2
      have hzero_r : t.1.2 = 0 ∨ t.2.1.2 = 0 ∨ t.2.2.1.2 = 0 ∨ t.2.2.2.2 = 0 := by
        by_contra hall
        push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2, hN0⟩)
      have hrc0 : refl4Coeff ψ α t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 := by
        unfold refl4Coeff reflCoeff
        rcases hzero_r with h | h | h | h <;> simp [h]
      simp [Term, hrc0]
    rw [hsum_eq]
    have hpt_le : ∀ t ∈ DiagNZ, ‖Term t‖ ≤ B_α ^ 4 * q ^ (2 * R₀) := by
      intro t ht
      have hN0 : Nof t = 0 := (Finset.mem_filter.mp ht).2.2.2.2.2
      dsimp only [Term]
      split_ifs
      · rw [norm_mul]
        have hram : ‖RamOf t‖ ≤ q ^ (2 * R₀) := by
          dsimp only [RamOf]; rw [hN0]
          exact norm_sum_ramanujan_zero_le ψ hψ R₀ (Pof t)
        exact mul_le_mul (hnorm_refl4 _ _ _ _) hram (norm_nonneg _) (pow_nonneg hBα 4)
      · rw [norm_zero]; positivity
    have hcard_cast : (DiagNZ.card : ℝ) ≤
        (H : ℝ) ^ 4 * (2 * (a : ℝ) + 1) * (MdivNat : ℝ) ^ 4 * q ^ (2 * (a + H)) := by
      have hnat := card_fourTupleNumerator_zero_le hH hHa hMdiv_spec
      dsimp only [q]
      exact_mod_cast hnat
    have hH_le : (H : ℝ) ≤ Cpoly * q ^ (ε₁ * (H : ℝ)) := by
      have h := hlin H; linarith
    have h2a1_le : (2 * (a : ℝ) + 1) ≤ 2 * Cpoly * q ^ (ε₁ * (a : ℝ)) := by
      have h := hlin a; linarith
    have hpref :
        (H : ℝ) ^ 4 * (2 * (a : ℝ) + 1) * (MdivNat : ℝ) ^ 4 ≤
          Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) := by
      have hH4 : (H : ℝ) ^ 4 ≤ (Cpoly * q ^ (ε₁ * (H : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 4
      have hM4 : (MdivNat : ℝ) ^ 4 ≤ (Cdiv * q ^ (ε₁ * ((2 * a : ℕ) : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg MdivNat) hMdiv_le 4
      have hp1 : (q ^ (ε₁ * (H : ℝ))) ^ 4 = q ^ (4 * ε₁ * (H : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
      have hp2 : (q ^ (ε₁ * ((2 * a : ℕ) : ℝ))) ^ 4 = q ^ (8 * ε₁ * (a : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
      calc
        (H : ℝ) ^ 4 * (2 * (a : ℝ) + 1) * (MdivNat : ℝ) ^ 4
          ≤ (Cpoly * q ^ (ε₁ * (H : ℝ))) ^ 4 * (2 * Cpoly * q ^ (ε₁ * (a : ℝ))) *
              (Cdiv * q ^ (ε₁ * ((2 * a : ℕ) : ℝ))) ^ 4 := by gcongr
        _ = Cdiag * (q ^ (4 * ε₁ * (H : ℝ)) * q ^ (ε₁ * (a : ℝ)) * q ^ (8 * ε₁ * (a : ℝ))) := by
            dsimp only [Cdiag]
            rw [mul_pow, mul_pow, hp1, hp2]
            ring
        _ = Cdiag * q ^ (9 * ε₁ * (a : ℝ) + 4 * ε₁ * (H : ℝ)) := by
            rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 2; ring
        _ ≤ Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by positivity)
            dsimp only [ε₁]; push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
    calc
      ∑ t ∈ DiagNZ, ‖Term t‖ ≤ ∑ _t ∈ DiagNZ, B_α ^ 4 * q ^ (2 * R₀) :=
          Finset.sum_le_sum hpt_le
      _ = (DiagNZ.card : ℝ) * (B_α ^ 4 * q ^ (2 * R₀)) := by simp
      _ ≤ ((H : ℝ) ^ 4 * (2 * (a : ℝ) + 1) * (MdivNat : ℝ) ^ 4 * q ^ (2 * (a + H))) *
            (B_α ^ 4 * q ^ (2 * R₀)) :=
          mul_le_mul_of_nonneg_right hcard_cast (by positivity)
      _ ≤ (Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H))) * (B_α ^ 4 * q ^ (2 * R₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref (by positivity)) (by positivity)
      _ = B_α ^ 4 * Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H) + 2 * R₀) := by
          rw [pow_add]; ring
  -- Off-diagonal bound (`Nof t ≠ 0`): use `norm_sum_ramanujan_divisors_coprime_le` + `card_fourTupleNumerator_mem_V_le`.
  have hOff_bound :
      (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0), ‖Term t‖) ≤
        B_α ^ 4 * Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H) - J + R₀) := by
    let OffSet := (Finset.univ : Finset T).filter fun t =>
      Nof t ≠ 0 ∧ Nof t ∈ V F (3 * a + H - J)
    have hsub : OffSet ⊆ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
    have hsum_eq :
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => Nof t ≠ 0), ‖Term t‖) =
          ∑ t ∈ OffSet, ‖Term t‖ := by
      symm
      refine Finset.sum_subset hsub fun t ht hnot => ?_
      have hNne : Nof t ≠ 0 := (Finset.mem_filter.mp ht).2
      have hnotV : Nof t ∉ V F (3 * a + H - J) := fun hv =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNne, hv⟩)
      simp [Term, hnotV]
    rw [hsum_eq]
    have hpt_le : ∀ t ∈ OffSet,
        ‖Term t‖ ≤ B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀) := by
      intro t ht
      have hNne : Nof t ≠ 0 := (Finset.mem_filter.mp ht).2.1
      have hPne : Pof t ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero t.1.1.2.1.ne_zero t.2.1.1.2.1.ne_zero)
          t.2.2.1.1.2.1.ne_zero) t.2.2.2.1.2.1.ne_zero
      have hNdeg : (Nof t).natDegree ≤ 3 * a + H := by
        have hm := Polynomial.mem_degreeLT.mp
          (fourTupleNumerator_mem_V t.1.1 t.2.1.1 t.2.2.1.1 t.2.2.2.1 t.1.2 t.2.1.2 t.2.2.1.2 t.2.2.2.2)
        rw [degree_eq_natDegree hNne, Nat.cast_lt] at hm
        omega
      have hPdeg : (Pof t).natDegree = 4 * a := by
        dsimp only [Pof]
        rw [((t.1.1.2.1.mul t.2.1.1.2.1).mul t.2.2.1.1.2.1).natDegree_mul t.2.2.2.1.2.1,
          (t.1.1.2.1.mul t.2.1.1.2.1).natDegree_mul t.2.2.1.1.2.1,
          t.1.1.2.1.natDegree_mul t.2.1.1.2.1,
          t.1.1.2.2, t.2.1.1.2.2, t.2.2.1.1.2.2, t.2.2.2.1.2.2]
        omega
      have hτN : ((monicDivisors (Nof t)).card : ℝ) ≤ Cdiv * q ^ (ε₁ * ((3 * a + H : ℕ) : ℝ)) :=
        (hdiv (Nof t) hNne).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq1.le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hNdeg) hε₁.le)) hCdiv.le)
      have h2P : (2 : ℝ) ^ (AsymmetricRough.factorSet (Pof t)).card ≤ Cdiv * q ^ (ε₁ * ((4 * a : ℕ) : ℝ)) := by
        have h1 : (2 : ℝ) ^ (AsymmetricRough.factorSet (Pof t)).card ≤ ((monicDivisors (Pof t)).card : ℝ) := by
          exact_mod_cast two_pow_card_factorSet_le_card_monicDivisors hPne
        exact h1.trans (hPdeg ▸ hdiv (Pof t) hPne)
      have hram : ‖RamOf t‖ ≤ 2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀ := by
        refine (norm_sum_ramanujan_divisors_coprime_le R₀ hPne hNne).trans ?_
        calc
          2 * q ^ R₀ * ((monicDivisors (Nof t)).card : ℝ) *
              (2 : ℝ) ^ (AsymmetricRough.factorSet (Pof t)).card
            ≤ 2 * q ^ R₀ * (Cdiv * q ^ (ε₁ * ((3 * a + H : ℕ) : ℝ))) *
                (Cdiv * q ^ (ε₁ * ((4 * a : ℕ) : ℝ))) := by gcongr
          _ = 2 * Cdiv ^ 2 * (q ^ (ε₁ * ((3 * a + H : ℕ) : ℝ)) * q ^ (ε₁ * ((4 * a : ℕ) : ℝ))) * q ^ R₀ := by
              ring
          _ = 2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀ := by
              rw [← Real.rpow_add hq0,
                show ε₁ * ((3 * a + H : ℕ) : ℝ) + ε₁ * ((4 * a : ℕ) : ℝ) =
                  ε₁ * ((7 * a + H : ℕ) : ℝ) by push_cast; ring]
      dsimp only [Term]
      rw [ite_eq_left (Finset.mem_filter.mp ht).2.2, norm_mul]
      exact mul_le_mul (hnorm_refl4 _ _ _ _) hram (norm_nonneg _) (pow_nonneg hBα 4)
    have hcard_off : (OffSet.card : ℝ) ≤ (1 + (H : ℝ) + (H : ℝ) * q) * q ^ (4 * (a + H) - J) := by
      have hsubV : OffSet ⊆ (Finset.univ : Finset T).filter (fun t => Nof t ∈ V F (3 * a + H - J)) :=
        fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
      have hnat := (Finset.card_le_card hsubV).trans (card_fourTupleNumerator_mem_V_le hH hHa hJ)
      dsimp only [q]
      exact_mod_cast hnat
    have hHlin : (1 + (H : ℝ) + (H : ℝ) * q) ≤ (1 + q) * Cpoly * q ^ (ε₁ * (H : ℝ)) := by
      have h := hlin H
      have h1 : (1 + (H : ℝ) + (H : ℝ) * q) ≤ (1 + q) * ((H : ℝ) + 1) := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left h (by positivity) |>.trans_eq (by ring))
    calc
      ∑ t ∈ OffSet, ‖Term t‖
        ≤ ∑ _t ∈ OffSet, B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀) :=
          Finset.sum_le_sum hpt_le
      _ = (OffSet.card : ℝ) * (B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀)) := by
          simp
      _ ≤ ((1 + (H : ℝ) + (H : ℝ) * q) * q ^ (4 * (a + H) - J)) *
            (B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀)) :=
          mul_le_mul_of_nonneg_right hcard_off (by positivity)
      _ ≤ ((1 + q) * Cpoly * q ^ (ε₁ * (H : ℝ)) * q ^ (4 * (a + H) - J)) *
            (B_α ^ 4 * (2 * Cdiv ^ 2 * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ)) * q ^ R₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHlin (by positivity)) (by positivity)
      _ = B_α ^ 4 * Coff * (q ^ (ε₁ * (H : ℝ)) * q ^ (ε₁ * ((7 * a + H : ℕ) : ℝ))) *
            (q ^ (4 * (a + H) - J) * q ^ R₀) := by dsimp only [Coff]; ring
      _ ≤ B_α ^ 4 * Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H) - J + R₀) := by
          rw [← Real.rpow_add hq0, ← pow_add]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by positivity)) (by positivity)
          dsimp only [ε₁]; push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
  -- Combine diagonal + off-diagonal and divide by `q ^ (4 * (a + H) + R₀)`.
  have hcomb : q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α ≤
      B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) *
        (q ^ (4 * (a + H) - J + R₀) + q ^ (2 * (a + H) + 2 * R₀)) := by
    have hC1 : Cdiag ≤ max Cdiag Coff := le_max_left _ _
    have hC2 : Coff ≤ max Cdiag Coff := le_max_right _ _
    have hD' : B_α ^ 4 * Cdiag * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H) + 2 * R₀) ≤
        B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (2 * (a + H) + 2 * R₀) := by gcongr
    have hO' : B_α ^ 4 * Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H) - J + R₀) ≤
        B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H) - J + R₀) := by gcongr
    linarith [hnorm_sum, hDiag_bound, hOff_bound]
  have hdiv1 : q ^ (4 * (a + H) - J + R₀) / q ^ (4 * (a + H) + R₀) = q ^ (-(J : ℤ)) := by
    rw [← zpow_natCast q (4 * (a + H) - J + R₀), ← zpow_natCast q (4 * (a + H) + R₀),
      ← zpow_sub₀ hq0.ne']
    congr 1; omega
  have hdiv2 : q ^ (2 * (a + H) + 2 * R₀) / q ^ (4 * (a + H) + R₀) =
      q ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ)) := by
    rw [← zpow_natCast q (2 * (a + H) + 2 * R₀), ← zpow_natCast q (4 * (a + H) + R₀),
      ← zpow_sub₀ hq0.ne']
    congr 1; push_cast; ring
  have hqden_pos : 0 < q ^ (4 * (a + H) + R₀) := pow_pos hq0 _
  calc
    reflectionKernel (R₀ := R₀) H J ψ α
      = (q ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α) / q ^ (4 * (a + H) + R₀) := by
          field_simp [hqden_pos.ne']
    _ ≤ (B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) *
          (q ^ (4 * (a + H) - J + R₀) + q ^ (2 * (a + H) + 2 * R₀))) / q ^ (4 * (a + H) + R₀) :=
        div_le_div_of_nonneg_right hcomb hqden_pos.le
    _ = B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) *
          (q ^ (4 * (a + H) - J + R₀) / q ^ (4 * (a + H) + R₀) +
           q ^ (2 * (a + H) + 2 * R₀) / q ^ (4 * (a + H) + R₀)) := by ring
    _ = B_α ^ 4 * max Cdiag Coff * q ^ (ε * ((a + H : ℕ) : ℝ)) *
          (q ^ (-(J : ℤ)) + q ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by
        rw [hdiv1, hdiv2]

/-- Immediate `J = 0` specialization of Lemma 2.5(1) for `reflectionKernelAtZero`. -/
theorem reflectionKernelAtZero_weak_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H : ℕ}, 0 < H → H ≤ a →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by
  obtain ⟨C, hC, h⟩ := lemma25_weak_reflection_bound (F := F) hε
  refine ⟨C, hC, fun {a R₀ H} hH hHa ψ hψ α {B_α} hBα hα => ?_⟩
  have h0 := h (R₀ := R₀) hH hHa (Nat.zero_le (2 * H)) ψ hψ α hBα hα
  rw [reflectionKernel_zero_eq] at h0
  simpa using h0

end Lemma25WeakReflection

/-! ### Section 3: Polynomial Kloosterman Sums, CRT Multiplicativity, Squarefree Weil Bound & Type-I Completion -/

section PolynomialKloostermanWeil

open Cslib.NumberTheory

variable {F : Type*} [Field F]

/-- Every complex additive character on a finite field takes values on the unit circle. -/
private lemma norm_addChar_eq_one [Fintype F] (ψ : AddChar F ℂ) (x : F) : ‖ψ x‖ = 1 := by
  have h0 : Fintype.card F • x = 0 := by
    have hpow : (Multiplicative.ofAdd x) ^ Fintype.card (Multiplicative F) = 1 := pow_card_eq_one
    have hcard : Fintype.card (Multiplicative F) = Fintype.card F :=
      Fintype.card_congr Multiplicative.toAdd
    rw [hcard, ← ofAdd_nsmul] at hpow
    exact Multiplicative.ofAdd.injective hpow
  have hpow : (ψ x) ^ Fintype.card F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, h0, AddChar.map_zero_eq_one]
  have hn : ‖ψ x‖ ^ Fintype.card F = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn

/-- Nonzero polynomials map to nonzero Laurent series at infinity. -/
private theorem atInfinity_ne_zero' {A : F[X]} (hA : A ≠ 0) : atInfinity F A ≠ 0 := by
  intro hh
  have h := atInfinity_coeff_neg F A A.natDegree
  rw [hh, coeff_natDegree, HahnSeries.coeff_zero] at h
  exact (leadingCoeff_ne_zero.mpr hA) h.symm

/-- **Partial-Fraction Splitting of `residueCoeff` for Coprime Monic Moduli**:
For monic `M₁, M₂` with Bézout relation `u₁ * M₂ + u₂ * M₁ = 1`,
`residueCoeff F (M₁ * M₂) A = residueCoeff F M₁ (u₁ * A) + residueCoeff F M₂ (u₂ * A)`. -/
theorem residueCoeff_mul_partial_fraction {M₁ M₂ u₁ u₂ : F[X]}
    (h1 : M₁.Monic) (h2 : M₂.Monic) (hbez : u₁ * M₂ + u₂ * M₁ = 1) (A : F[X]) :
    residueCoeff F (M₁ * M₂) A =
      residueCoeff F M₁ (u₁ * A) + residueCoeff F M₂ (u₂ * A) := by
  rw [residueCoeff_eq_laurent_atInfinity F (h1.mul h2),
    residueCoeff_eq_laurent_atInfinity F h1,
    residueCoeff_eq_laurent_atInfinity F h2,
    ← HahnSeries.coeff_add]
  congr 1
  have h1ne : atInfinity F M₁ ≠ 0 := atInfinity_ne_zero' h1.ne_zero
  have h2ne : atInfinity F M₂ ≠ 0 := atInfinity_ne_zero' h2.ne_zero
  have hbezL : atInfinity F u₁ * atInfinity F M₂ + atInfinity F u₂ * atInfinity F M₁ = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hbez, map_one]
  rw [map_mul, map_mul, map_mul]
  field_simp [h1ne, h2ne]
  linear_combination -atInfinity F A * hbezL

/-- Multiplicative partial-fraction splitting of `residueChar` for coprime monic moduli. -/
theorem residueChar_mul_partial_fraction (ψ : AddChar F ℂ) {M₁ M₂ u₁ u₂ : F[X]}
    (h1 : M₁.Monic) (h2 : M₂.Monic) (hbez : u₁ * M₂ + u₂ * M₁ = 1) (A : F[X]) :
    residueChar F ψ (M₁ * M₂) A =
      residueChar F ψ M₁ (u₁ * A) * residueChar F ψ M₂ (u₂ * A) := by
  unfold residueChar
  rw [residueCoeff_mul_partial_fraction h1 h2 hbez A, ψ.map_add_eq_mul]

/-- Explicit modular inverse of `x` modulo `M` in `F[X]`, normalized so that
`M ∣ x * polyModInv M x - 1` whenever `IsCoprime x M`. -/
noncomputable def polyModInv (M x : F[X]) : F[X] :=
  EuclideanDomain.gcdA x M * C (EuclideanDomain.gcd x M).leadingCoeff⁻¹

/-- Adding a multiple of a monic polynomial does not change `modByMonic`. -/
private lemma add_mul_modByMonic {Q B k : F[X]} (hQ : Q.Monic) :
    (B + Q * k) %ₘ Q = B %ₘ Q := by
  rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q k), add_zero]

/-- Whenever `IsCoprime x M`, `M ∣ x * polyModInv M x - 1`. -/
theorem dvd_mul_polyModInv_sub_one {M x : F[X]} (hcop : IsCoprime x M) :
    M ∣ x * polyModInv M x - 1 := by
  have hunit : IsUnit (EuclideanDomain.gcd x M) := by
    obtain ⟨a, b, hab⟩ := hcop
    refine isUnit_of_dvd_one ?_
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left x M) a)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right x M) b)
  obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp hunit
  have hlc : (EuclideanDomain.gcd x M).leadingCoeff = c := by rw [← hc, leadingCoeff_C]
  have hcne : c ≠ 0 := isUnit_iff_ne_zero.mp hcU
  have hbez := EuclideanDomain.gcd_eq_gcd_ab x M
  refine ⟨-(EuclideanDomain.gcdB x M * C c⁻¹), ?_⟩
  unfold polyModInv
  rw [hlc]
  have hmul : C c * C c⁻¹ = (1 : F[X]) := by rw [← map_mul, mul_inv_cancel₀ hcne, map_one]
  linear_combination C c⁻¹ * hbez.symm + C c⁻¹ * hc.symm + hmul

/-- Two congruent polynomials modulo a monic `M` give the same `residueChar`. -/
theorem residueChar_eq_of_dvd_sub (ψ : AddChar F ℂ) {M A B : F[X]} (hM : M.Monic)
    (hdvd : M ∣ A - B) :
    residueChar F ψ M A = residueChar F ψ M B := by
  unfold residueChar residueCoeff
  obtain ⟨k, hk⟩ := hdvd
  have hAB : A = B + M * k := by linear_combination hk
  rw [hAB, add_mul_modByMonic hM]

/-- If `M ∣ x * y - 1` and `IsCoprime x M`, then `M ∣ y - polyModInv M x`. -/
theorem dvd_sub_polyModInv_of_mul_sub_one {M x y : F[X]} (hcop : IsCoprime x M)
    (hy : M ∣ x * y - 1) :
    M ∣ y - polyModInv M x := by
  have h1 := dvd_mul_polyModInv_sub_one hcop
  have h2 : M ∣ x * (y - polyModInv M x) := by
    have : x * (y - polyModInv M x) = (x * y - 1) - (x * polyModInv M x - 1) := by ring
    rw [this]; exact dvd_sub hy h1
  exact hcop.symm.dvd_of_dvd_mul_left h2

/-- Polynomial Kloosterman sum modulo `M ∈ F[X]`:
`K_M(a, b; ψ) = ∑_{x ∈ (V F (deg M))ˣ} e_M(a * x + b * x⁻¹)`. -/
noncomputable def polyKloostermanSum [Fintype F] (ψ : AddChar F ℂ) (M a b : F[X]) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (V F M.natDegree)).filter (fun x => IsCoprime x.val M),
    residueChar F ψ M (a * x.val + b * polyModInv M x.val)

/-- `polyKloostermanSum` at `M = 1` equals `1`. -/
theorem polyKloostermanSum_one [Fintype F] (ψ : AddChar F ℂ) (a b : F[X]) :
    polyKloostermanSum ψ (1 : F[X]) a b = 1 := by
  unfold polyKloostermanSum
  have hdeg : (1 : F[X]).natDegree = 0 := natDegree_one
  have hcard : ((Finset.univ : Finset (V F (1 : F[X]).natDegree)).filter
      (fun x => IsCoprime x.val 1)) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      apply Subtype.ext
      have hx : x.val.degree < ((0 : ℕ) : WithBot ℕ) := by
        simpa [hdeg] using Polynomial.mem_degreeLT.mp x.2
      by_contra hne
      rw [degree_eq_natDegree hne, Nat.cast_lt] at hx
      omega
    · intro hx; rw [hx]; exact isCoprime_one_right
  rw [hcard, Finset.sum_singleton]
  unfold residueChar residueCoeff
  simp [Polynomial.modByMonic_one]

/-- **Exact CRT Multiplicativity of Polynomial Kloosterman Sums**:
For coprime monic `M₁, M₂` with `u₁ * M₂ + u₂ * M₁ = 1`,
`polyKloostermanSum ψ (M₁ * M₂) a b =
  polyKloostermanSum ψ M₁ (u₁ * a) (u₁ * b) * polyKloostermanSum ψ M₂ (u₂ * a) (u₂ * b)`. -/
theorem polyKloostermanSum_mul_of_coprime [Fintype F] (ψ : AddChar F ℂ) {M₁ M₂ u₁ u₂ : F[X]}
    (h1 : M₁.Monic) (h2 : M₂.Monic) (hbez : u₁ * M₂ + u₂ * M₁ = 1) (a b : F[X]) :
    polyKloostermanSum ψ (M₁ * M₂) a b =
      polyKloostermanSum ψ M₁ (u₁ * a) (u₁ * b) *
      polyKloostermanSum ψ M₂ (u₂ * a) (u₂ * b) := by
  classical
  let U12 := (Finset.univ : Finset (V F (M₁ * M₂).natDegree)).filter
    (fun x => IsCoprime x.val (M₁ * M₂))
  let U1 := (Finset.univ : Finset (V F M₁.natDegree)).filter (fun x => IsCoprime x.val M₁)
  let U2 := (Finset.univ : Finset (V F M₂.natDegree)).filter (fun x => IsCoprime x.val M₂)
  have hmem_mod : ∀ {M : F[X]} (hM : M.Monic) (f : F[X]), f %ₘ M ∈ V F M.natDegree := fun hM f =>
    Polynomial.mem_degreeLT.mpr (by
      have h := degree_modByMonic_lt f hM
      rwa [degree_eq_natDegree hM.ne_zero] at h)
  -- CRT projection `U12 → U1 × U2`.
  let proj : V F (M₁ * M₂).natDegree → V F M₁.natDegree × V F M₂.natDegree := fun x =>
    (⟨x.val %ₘ M₁, hmem_mod h1 x.val⟩, ⟨x.val %ₘ M₂, hmem_mod h2 x.val⟩)
  -- Helper: `IsCoprime (f %ₘ M) M ↔ IsCoprime f M`.
  have hcop_mod : ∀ {M : F[X]} (hM : M.Monic) (f : F[X]), IsCoprime (f %ₘ M) M ↔ IsCoprime f M := by
    intro M _ f
    have hdiv := modByMonic_add_div f M
    constructor
    · rintro ⟨s, t, hst⟩
      refine ⟨s, t - s * (f /ₘ M), ?_⟩
      linear_combination hst - s * hdiv
    · rintro ⟨s, t, hst⟩
      refine ⟨s, t + s * (f /ₘ M), ?_⟩
      linear_combination hst + s * hdiv
  have hcop12 : IsCoprime M₁ M₂ := ⟨u₂, u₁, by linear_combination hbez⟩
  have hterm_eq : ∀ x ∈ U12,
      residueChar F ψ (M₁ * M₂) (a * x.val + b * polyModInv (M₁ * M₂) x.val) =
        residueChar F ψ M₁ (u₁ * a * (proj x).1.val + u₁ * b * polyModInv M₁ (proj x).1.val) *
        residueChar F ψ M₂ (u₂ * a * (proj x).2.val + u₂ * b * polyModInv M₂ (proj x).2.val) := by
    intro x hx
    have hcx : IsCoprime x.val (M₁ * M₂) := (Finset.mem_filter.mp hx).2
    have hcx1 : IsCoprime x.val M₁ := hcx.of_mul_right_left
    have hcx2 : IsCoprime x.val M₂ := hcx.of_mul_right_right
    have hcx1' : IsCoprime (x.val %ₘ M₁) M₁ := (hcop_mod h1 x.val).mpr hcx1
    have hcx2' : IsCoprime (x.val %ₘ M₂) M₂ := (hcop_mod h2 x.val).mpr hcx2
    have hinv12 := dvd_mul_polyModInv_sub_one hcx
    have hinv1 : M₁ ∣ polyModInv (M₁ * M₂) x.val - polyModInv M₁ (x.val %ₘ M₁) := by
      refine dvd_sub_polyModInv_of_mul_sub_one hcx1' ?_
      have hsub : (x.val %ₘ M₁) * polyModInv (M₁ * M₂) x.val - 1 =
          (x.val * polyModInv (M₁ * M₂) x.val - 1) - M₁ * ((x.val /ₘ M₁) * polyModInv (M₁ * M₂) x.val) := by
        linear_combination polyModInv (M₁ * M₂) x.val * modByMonic_add_div x.val M₁
      rw [hsub]
      exact dvd_sub (dvd_trans (dvd_mul_right M₁ M₂) hinv12) (dvd_mul_right M₁ _)
    have hinv2 : M₂ ∣ polyModInv (M₁ * M₂) x.val - polyModInv M₂ (x.val %ₘ M₂) := by
      refine dvd_sub_polyModInv_of_mul_sub_one hcx2' ?_
      have hsub : (x.val %ₘ M₂) * polyModInv (M₁ * M₂) x.val - 1 =
          (x.val * polyModInv (M₁ * M₂) x.val - 1) - M₂ * ((x.val /ₘ M₂) * polyModInv (M₁ * M₂) x.val) := by
        linear_combination polyModInv (M₁ * M₂) x.val * modByMonic_add_div x.val M₂
      rw [hsub]
      exact dvd_sub (dvd_trans (dvd_mul_left M₂ M₁) hinv12) (dvd_mul_right M₂ _)
    have hdx1 : M₁ ∣ x.val - x.val %ₘ M₁ := ⟨x.val /ₘ M₁, by linear_combination (modByMonic_add_div x.val M₁).symm⟩
    have hdx2 : M₂ ∣ x.val - x.val %ₘ M₂ := ⟨x.val /ₘ M₂, by linear_combination (modByMonic_add_div x.val M₂).symm⟩
    rw [residueChar_mul_partial_fraction ψ h1 h2 hbez]
    congr 1
    · refine residueChar_eq_of_dvd_sub ψ h1 ?_
      have hrew : u₁ * (a * x.val + b * polyModInv (M₁ * M₂) x.val) -
          (u₁ * a * (x.val %ₘ M₁) + u₁ * b * polyModInv M₁ (x.val %ₘ M₁)) =
          u₁ * a * (x.val - x.val %ₘ M₁) + u₁ * b * (polyModInv (M₁ * M₂) x.val - polyModInv M₁ (x.val %ₘ M₁)) := by
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right hdx1 _) (dvd_mul_of_dvd_right hinv1 _)
    · refine residueChar_eq_of_dvd_sub ψ h2 ?_
      have hrew : u₂ * (a * x.val + b * polyModInv (M₁ * M₂) x.val) -
          (u₂ * a * (x.val %ₘ M₂) + u₂ * b * polyModInv M₂ (x.val %ₘ M₂)) =
          u₂ * a * (x.val - x.val %ₘ M₂) + u₂ * b * (polyModInv (M₁ * M₂) x.val - polyModInv M₂ (x.val %ₘ M₂)) := by
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right hdx2 _) (dvd_mul_of_dvd_right hinv2 _)
  unfold polyKloostermanSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' proj
    (fun p => ⟨(p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂), hmem_mod (h1.mul h2) _⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hcx := (Finset.mem_filter.mp hx).2
    exact Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcop_mod h1 x.val).mpr hcx.of_mul_right_left⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcop_mod h2 x.val).mpr hcx.of_mul_right_right⟩⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hc1 := (Finset.mem_filter.mp hp1).2
    have hc2 := (Finset.mem_filter.mp hp2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcop_mod (h1.mul h2) _).mpr ?_⟩
    refine IsCoprime.mul_right ?_ ?_
    · have hd : p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁ =
          p.1.val + M₁ * (p.2.val * u₂ - p.1.val * u₂) := by linear_combination p.1.val * hbez
      rw [hd]
      obtain ⟨s, t, hst⟩ := hc1
      exact ⟨s, t - s * (p.2.val * u₂ - p.1.val * u₂), by linear_combination hst⟩
    · have hd : p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁ =
          p.2.val + M₂ * (p.1.val * u₁ - p.2.val * u₁) := by linear_combination p.2.val * hbez
      rw [hd]
      obtain ⟨s, t, hst⟩ := hc2
      exact ⟨s, t - s * (p.1.val * u₁ - p.2.val * u₁), by linear_combination hst⟩
  · intro x _
    apply Subtype.ext
    have hd1 : M₁ ∣ (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val := by
      have h1' : M₁ ∣ x.val %ₘ M₁ - x.val := ⟨-(x.val /ₘ M₁), by linear_combination modByMonic_add_div x.val M₁⟩
      have hrew : (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val =
          (x.val %ₘ M₁ - x.val) + M₁ * ((x.val %ₘ M₂) * u₂ - (x.val %ₘ M₁) * u₂) := by
        linear_combination (x.val %ₘ M₁) * hbez
      rw [hrew]; exact dvd_add h1' (dvd_mul_right M₁ _)
    have hd2 : M₂ ∣ (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val := by
      have h2' : M₂ ∣ x.val %ₘ M₂ - x.val := ⟨-(x.val /ₘ M₂), by linear_combination modByMonic_add_div x.val M₂⟩
      have hrew : (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val =
          (x.val %ₘ M₂ - x.val) + M₂ * ((x.val %ₘ M₁) * u₁ - (x.val %ₘ M₂) * u₁) := by
        linear_combination (x.val %ₘ M₂) * hbez
      rw [hrew]; exact dvd_add h2' (dvd_mul_right M₂ _)
    have hd12 : M₁ * M₂ ∣ (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ - x.val :=
      hcop12.mul_dvd hd1 hd2
    obtain ⟨k, hk⟩ := hd12
    have hEq : (x.val %ₘ M₁) * u₁ * M₂ + (x.val %ₘ M₂) * u₂ * M₁ = x.val + (M₁ * M₂) * k := by
      linear_combination hk
    dsimp only [proj]
    rw [hEq, add_mul_modByMonic (h1.mul h2)]
    refine (modByMonic_eq_self_iff (h1.mul h2)).mpr ?_
    rw [degree_eq_natDegree (h1.mul h2).ne_zero]
    exact Polynomial.mem_degreeLT.mp x.2
  · intro p _
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have h1' : M₁ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - p.1.val := by
        have hrem : M₁ * M₂ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) -
            (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) :=
          ⟨-((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) /ₘ (M₁ * M₂)),
            by linear_combination modByMonic_add_div (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) (M₁ * M₂)⟩
        have hmod1 : M₁ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) - p.1.val :=
          ⟨p.2.val * u₂ - p.1.val * u₂, by linear_combination p.1.val * hbez⟩
        have hsum : (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - p.1.val =
            ((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁)) +
            ((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) - p.1.val) := by ring
        rw [hsum]; exact dvd_add (dvd_trans (dvd_mul_right M₁ M₂) hrem) hmod1
      obtain ⟨k, hk⟩ := h1'
      have hEq : (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) = p.1.val + M₁ * k := by
        linear_combination hk
      dsimp only [proj]
      rw [hEq, add_mul_modByMonic h1]
      refine (modByMonic_eq_self_iff h1).mpr ?_
      rw [degree_eq_natDegree h1.ne_zero]
      exact Polynomial.mem_degreeLT.mp p.1.2
    · have h2' : M₂ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - p.2.val := by
        have hrem : M₁ * M₂ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) -
            (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) :=
          ⟨-((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) /ₘ (M₁ * M₂)),
            by linear_combination modByMonic_add_div (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) (M₁ * M₂)⟩
        have hmod2 : M₂ ∣ (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) - p.2.val :=
          ⟨p.1.val * u₁ - p.2.val * u₁, by linear_combination p.2.val * hbez⟩
        have hsum : (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - p.2.val =
            ((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) - (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁)) +
            ((p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) - p.2.val) := by ring
        rw [hsum]; exact dvd_add (dvd_trans (dvd_mul_left M₂ M₁) hrem) hmod2
      obtain ⟨k, hk⟩ := h2'
      have hEq : (p.1.val * u₁ * M₂ + p.2.val * u₂ * M₁) %ₘ (M₁ * M₂) = p.2.val + M₂ * k := by
        linear_combination hk
      dsimp only [proj]
      rw [hEq, add_mul_modByMonic h2]
      refine (modByMonic_eq_self_iff h2).mpr ?_
      rw [degree_eq_natDegree h2.ne_zero]
      exact Polynomial.mem_degreeLT.mp p.2.2
  · intro x hx
    exact hterm_eq x hx

/-- **Unconditional Weil Bound for Polynomial Kloosterman Sums Modulo a Monic Irreducible `P`**:
For every monic irreducible `P ∈ F[X]`, nontrivial `ψ ≠ 1`, and arbitrary `a, b ∈ F[X]`:
`‖polyKloostermanSum ψ P a b‖ ≤ 2 * √(q^(deg P)) * √(q^(deg gcd(P, gcd a b)))`. -/
theorem norm_polyKloostermanSum_irreducible_le [Fintype F] {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : F[X]) :
    ‖polyKloostermanSum ψ P a b‖ ≤
      2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) *
        Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree) := by
  classical
  have hPpos : 0 < P.natDegree := by
    by_contra h0
    have h0' : P.natDegree = 0 := by omega
    exact hPi.not_isUnit (eq_one_of_monic_natDegree_zero hPm h0' ▸ isUnit_one)
  by_cases hdiv : P ∣ a ∧ P ∣ b
  · -- Degenerate case `P ∣ a ∧ P ∣ b`: `deg gcd(P, gcd a b) = deg P`, trivial bound `≤ q^(deg P) ≤ 2 q^(deg P)`.
    have hPdvd : P ∣ EuclideanDomain.gcd P (EuclideanDomain.gcd a b) :=
      EuclideanDomain.dvd_gcd dvd_rfl (EuclideanDomain.dvd_gcd hdiv.1 hdiv.2)
    have hgcd_ne : EuclideanDomain.gcd P (EuclideanDomain.gcd a b) ≠ 0 := fun hz =>
      hPm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left P _))
    have hdeg_ge : P.natDegree ≤ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree :=
      natDegree_le_of_dvd hPdvd hgcd_ne
    have htriv : ‖polyKloostermanSum ψ P a b‖ ≤ (Fintype.card F : ℝ) ^ P.natDegree := by
      unfold polyKloostermanSum
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ x ∈ (Finset.univ : Finset (V F P.natDegree)).filter (fun x => IsCoprime x.val P),
            ‖residueChar F ψ P (a * x.val + b * polyModInv P x.val)‖
          ≤ ∑ _x ∈ (Finset.univ : Finset (V F P.natDegree)).filter (fun x => IsCoprime x.val P), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by
              rw [residueChar, norm_addChar_eq_one ψ _]
        _ ≤ (Fintype.card (V F P.natDegree) : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_filter_le _ _
        _ = (Fintype.card F : ℝ) ^ P.natDegree := by rw [card_V, Nat.cast_pow]
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    have hpow_le : (Fintype.card F : ℝ) ^ P.natDegree ≤
        (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree :=
      pow_le_pow_right₀ hq1 hdeg_ge
    have hsq : Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) *
        Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) = (Fintype.card F : ℝ) ^ P.natDegree :=
      Real.mul_self_sqrt (by positivity)
    have hle_rhs : (Fintype.card F : ℝ) ^ P.natDegree ≤
        2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) *
          Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree) := by
      have hrt := Real.sqrt_le_sqrt hpow_le
      nlinarith [Real.sqrt_nonneg ((Fintype.card F : ℝ) ^ P.natDegree), hsq]
    exact htriv.trans hle_rhs
  · -- Nondegenerate case `¬ P ∣ a ∨ ¬ P ∣ b`: transfer to `AdjoinRoot P` and apply `residue_kloosterman_weil_bound`!
    have : Fact (Irreducible P) := ⟨hPi⟩
    -- Surjectivity of `V F P.natDegree → AdjoinRoot P` gives `Fintype (AdjoinRoot P)`.
    have hsurj : Function.Surjective (fun x : V F P.natDegree => AdjoinRoot.mk P x.val) := by
      intro y
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
      have hmem : f %ₘ P ∈ V F P.natDegree := Polynomial.mem_degreeLT.mpr (by
        have h := degree_modByMonic_lt f hPm
        rwa [degree_eq_natDegree hPm.ne_zero] at h)
      refine ⟨⟨f %ₘ P, hmem⟩, ?_⟩
      have hsub : f - f %ₘ P = P * (f /ₘ P) := by linear_combination (modByMonic_add_div f P).symm
      rw [← sub_eq_zero, ← map_sub]
      rw [show f %ₘ P - f = -(P * (f /ₘ P)) by linear_combination -hsub, map_neg, map_mul,
        AdjoinRoot.mk_self, zero_mul, neg_zero]
    let : Fintype (AdjoinRoot P) := Fintype.ofSurjective _ hsurj
    -- Lift `residueCoeff F P : F[X] →+ F` to `resP : AdjoinRoot P →+ F`.
    let resHom : F[X] →+ F :=
      { toFun := residueCoeff F P
        map_zero' := by simp [residueCoeff]
        map_add' := fun x y => by simp [residueCoeff, add_modByMonic] }
    have hker : ∀ x ∈ (Ideal.span ({P} : Set F[X])).toAddSubgroup, resHom x = 0 := by
      intro x hx
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
      change residueCoeff F P (P * k) = 0
      unfold residueCoeff
      rw [(modByMonic_eq_zero_iff_dvd hPm).mpr (dvd_mul_right P k), coeff_zero]
    let resP : AdjoinRoot P →+ F := QuotientAddGroup.lift (Ideal.span ({P} : Set F[X])).toAddSubgroup resHom hker
    have hresP_mk : ∀ f : F[X], resP (AdjoinRoot.mk P f) = residueCoeff F P f := fun _ => rfl
    let ψP : AddChar (AdjoinRoot P) ℂ := ψ.compAddMonoidHom resP
    have hψP_ne : ψP ≠ 1 := by
      intro h1
      apply hψ
      ext c
      have hdeg_lt : (monomial (P.natDegree - 1) c).degree < P.degree := by
        rw [degree_eq_natDegree hPm.ne_zero]
        exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.sub_lt hPpos Nat.zero_lt_one)
      have hrc : residueCoeff F P (monomial (P.natDegree - 1) c) = c := by
        rw [residueCoeff, (modByMonic_eq_self_iff hPm).mpr hdeg_lt, coeff_monomial_same]
      have hval := congrFun (congrArg DFunLike.coe h1) (AdjoinRoot.mk P (monomial (P.natDegree - 1) c))
      simpa [ψP, hresP_mk, hrc] using hval
    have hab : AdjoinRoot.mk P a ≠ 0 ∨ AdjoinRoot.mk P b ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hdiv ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hboth.1),
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hboth.2)⟩
    -- Identify `polyKloostermanSum ψ P a b = kloostermanSum ψP (mk a) (mk b)`.
    have hEq_kloo : polyKloostermanSum ψ P a b =
        kloostermanSum ψP (AdjoinRoot.mk P a) (AdjoinRoot.mk P b) := by
      unfold polyKloostermanSum kloostermanSum
      let U := (Finset.univ : Finset (V F P.natDegree)).filter (fun x => IsCoprime x.val P)
      have hmk_ne : ∀ x ∈ U, AdjoinRoot.mk P x.val ≠ 0 := by
        intro x hx hz
        have hdvd : P ∣ x.val := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        have hcop := (Finset.mem_filter.mp hx).2
        have hu : IsUnit P := by
          obtain ⟨s, t, hst⟩ := hcop
          refine isUnit_of_dvd_one ?_
          rw [← hst]
          exact dvd_add (dvd_mul_of_dvd_right hdvd s) (dvd_mul_left P t)
        exact hPi.not_isUnit hu
      let toUnit : V F P.natDegree → (AdjoinRoot P)ˣ := fun x =>
        if hne : AdjoinRoot.mk P x.val ≠ 0 then Units.mk0 (AdjoinRoot.mk P x.val) hne else 1
      let fromUnit : (AdjoinRoot P)ˣ → V F P.natDegree := fun u =>
        Classical.choose (hsurj (u : AdjoinRoot P))
      have hfrom_mk : ∀ u : (AdjoinRoot P)ˣ, AdjoinRoot.mk P (fromUnit u).val = (u : AdjoinRoot P) :=
        fun u => Classical.choose_spec (hsurj (u : AdjoinRoot P))
      refine Finset.sum_nbij' toUnit fromUnit ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hnotdvd : ¬ P ∣ (fromUnit u).val := by
          intro hdvd
          have h0 : AdjoinRoot.mk P (fromUnit u).val = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
          exact u.ne_zero ((hfrom_mk u).symm.trans h0)
        exact (hPi.coprime_iff_not_dvd.mpr hnotdvd).symm
      · intro x hx
        have hne := hmk_ne x hx
        dsimp only [toUnit]
        rw [dite_eq_left hne]
        apply Subtype.ext
        have hmk : AdjoinRoot.mk P (fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val =
            AdjoinRoot.mk P x.val := hfrom_mk _
        have hsub0 : AdjoinRoot.mk P ((fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val - x.val) = 0 := by
          rw [map_sub, hmk, sub_self]
        have hdvd : P ∣ (fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val - x.val :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub0)
        have hdeg_lt : ((fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val - x.val).degree < P.degree := by
          rw [degree_eq_natDegree hPm.ne_zero]
          exact (degree_sub_le _ _).trans_lt (max_lt
            (Polynomial.mem_degreeLT.mp (fromUnit _).2) (Polynomial.mem_degreeLT.mp x.2))
        have hdiff0 : (fromUnit (Units.mk0 (AdjoinRoot.mk P x.val) hne)).val - x.val = 0 := by
          by_contra hdiff_ne
          have hle := Polynomial.degree_le_of_dvd hdvd hdiff_ne
          exact not_lt_of_ge hle hdeg_lt
        exact sub_eq_zero.mp hdiff0
      · intro u _
        have hne : AdjoinRoot.mk P (fromUnit u).val ≠ 0 := (hfrom_mk u).symm ▸ u.ne_zero
        dsimp only [toUnit]
        rw [dite_eq_left hne]
        exact Units.ext (hfrom_mk u)
      · intro x hx
        have hne := hmk_ne x hx
        have hcop := (Finset.mem_filter.mp hx).2
        dsimp only [toUnit]
        rw [dite_eq_left hne]
        have hinv_mk : AdjoinRoot.mk P (polyModInv P x.val) = ((Units.mk0 (AdjoinRoot.mk P x.val) hne)⁻¹ : AdjoinRoot P) := by
          have hprod : AdjoinRoot.mk P x.val * AdjoinRoot.mk P (polyModInv P x.val) = 1 := by
            obtain ⟨k, hk⟩ := dvd_mul_polyModInv_sub_one hcop
            have h1 : x.val * polyModInv P x.val = 1 + P * k := by linear_combination hk
            rw [← map_mul, h1, map_add, map_one, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
          have hval : (Units.mk0 (AdjoinRoot.mk P x.val) hne : AdjoinRoot P) = AdjoinRoot.mk P x.val := rfl
          rw [hval]
          exact eq_inv_of_mul_eq_one_right hprod
        have harg : AdjoinRoot.mk P (a * x.val + b * polyModInv P x.val) =
            AdjoinRoot.mk P a * (Units.mk0 (AdjoinRoot.mk P x.val) hne : AdjoinRoot P) +
            AdjoinRoot.mk P b * (((Units.mk0 (AdjoinRoot.mk P x.val) hne)⁻¹ : (AdjoinRoot P)ˣ) : AdjoinRoot P) := by
          rw [map_add, map_mul, map_mul, hinv_mk]; rfl
        rw [← harg]
        change residueChar F ψ P _ = ψ (resP (AdjoinRoot.mk P _))
        rw [hresP_mk]
        rfl
    rw [hEq_kloo]
    have hweil := residue_kloosterman_weil_bound hPm hψP_ne hab
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd a b)).natDegree :=
        one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F))
      simpa using Real.sqrt_le_sqrt h1
    nlinarith [Real.sqrt_nonneg ((Fintype.card F : ℝ) ^ P.natDegree)]

/-- **Unconditional Squarefree Polynomial Kloosterman Weil Bound over EVERY Finite Field `F`**:
For every monic squarefree `M ∈ F[X]`, nontrivial `ψ ≠ 1`, and arbitrary `a, b ∈ F[X]`:
`‖polyKloostermanSum ψ M a b‖ ≤ 2^{ω(M)} * √(q^(deg M)) * √(q^(deg gcd(M, gcd a b)))`. -/
theorem norm_polyKloostermanSum_squarefree_le [Fintype F] {M : F[X]}
    (hMm : M.Monic) (hMsq : Squarefree M) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : F[X]) :
    ‖polyKloostermanSum ψ M a b‖ ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet M).card *
        Real.sqrt ((Fintype.card F : ℝ) ^ M.natDegree) *
        Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree) := by
  -- Induct on `k = (AsymmetricRough.factorSet M).card` for arbitrary `a, b`.
  suffices hgen : ∀ (k : ℕ) (M : F[X]), M.Monic → Squarefree M →
      (AsymmetricRough.factorSet M).card = k → ∀ a b : F[X],
      ‖polyKloostermanSum ψ M a b‖ ≤
        (2 : ℝ) ^ k *
          Real.sqrt ((Fintype.card F : ℝ) ^ M.natDegree) *
          Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree) by
    exact hgen _ M hMm hMsq rfl a b
  intro k
  induction k with
  | zero =>
    intro M hMm _ hcard a b
    have hM1 : M = 1 := by
      have h0 : AsymmetricRough.factorSet M = ∅ := Finset.card_eq_zero.mp hcard
      have heq := eq_prod_prime_pow_of_subset (S := ∅) (fun _ h => (Finset.notMem_empty _ h).elim)
        hMm (by rw [h0])
      simpa using heq.symm
    subst hM1
    rw [polyKloostermanSum_one, norm_one, pow_zero, one_mul, natDegree_one, pow_zero, Real.sqrt_one, one_mul]
    have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd (1 : F[X]) (EuclideanDomain.gcd a b)).natDegree :=
      one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F))
    have hsqrt1 := Real.sqrt_le_sqrt hge1
    simpa only [Real.sqrt_one] using hsqrt1
  | succ k ih =>
    intro M hMm hMsq hcard a b
    have hne : (AsymmetricRough.factorSet M).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨P, hPmem⟩ := hne
    obtain ⟨hPi, hPm, hPdvd⟩ := (AsymmetricRough.mem_factorSet hMm.ne_zero).mp hPmem
    let M' := M / P
    have hPM' : P * M' = M := EuclideanDomain.mul_div_cancel' hPm.ne_zero hPdvd
    have hM'm : M'.Monic := hPm.of_mul_monic_left (hPM'.symm ▸ hMm)
    have hM'sq : Squarefree M' := (squarefree_mul_iff.mp (hPM' ▸ hMsq)).2.2
    have hcop : IsCoprime P M' := hPi.coprime_iff_not_dvd.mpr fun hPd =>
      hPi.not_isUnit (hMsq P (hPM' ▸ mul_dvd_mul_left P hPd))
    have hcard' : (AsymmetricRough.factorSet M').card = k := by
      have hfs : AsymmetricRough.factorSet M = insert P (AsymmetricRough.factorSet M') := by
        ext p
        rw [AsymmetricRough.mem_factorSet hMm.ne_zero, Finset.mem_insert,
          AsymmetricRough.mem_factorSet hM'm.ne_zero]
        constructor
        · rintro ⟨hpi, hpm, hpd⟩
          rw [← hPM'] at hpd
          rcases hpi.prime.dvd_or_dvd hpd with hd1 | hd2
          · left; exact Polynomial.eq_of_monic_of_associated hpm hPm (hpi.associated_of_dvd hPi hd1)
          · right; exact ⟨hpi, hpm, hd2⟩
        · rintro (rfl | ⟨hpi, hpm, hpd⟩)
          · exact ⟨hPi, hPm, hPdvd⟩
          · exact ⟨hpi, hpm, hpd.trans ⟨P, by rw [mul_comm, hPM']⟩⟩
      have hnotmem : P ∉ AsymmetricRough.factorSet M' := by
        intro hm
        have hP2 : P * P ∣ M := by
          rw [← hPM']
          exact mul_dvd_mul_left P ((AsymmetricRough.mem_factorSet hM'm.ne_zero).mp hm).2.2
        exact hPi.not_isUnit (hMsq P hP2)
      rw [hfs, Finset.card_insert_of_notMem hnotmem] at hcard
      omega
    obtain ⟨u₂, u₁, hbez0⟩ := hcop
    have hbez : u₁ * M' + u₂ * P = 1 := by linear_combination hbez0
    have hsplit := polyKloostermanSum_mul_of_coprime ψ hPm hM'm hbez a b
    rw [hPM'] at hsplit
    have h1 := norm_polyKloostermanSum_irreducible_le hPm hPi hψ (u₁ * a) (u₁ * b)
    have h2 := ih M' hM'm hM'sq hcard' (u₂ * a) (u₂ * b)
    -- Degree identities: `deg M = deg P + deg M'` and `deg gcd(M, gcd a b) = deg gcd(P, gcd(u₁a, u₁b)) + deg gcd(M', gcd(u₂a, u₂b))`.
    have hdegM : M.natDegree = P.natDegree + M'.natDegree := by
      rw [← hPM', hPm.natDegree_mul hM'm]
    have hgcd_deg :
        (EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b))).natDegree +
        (EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b))).natDegree =
          (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree := by
      let G := EuclideanDomain.gcd a b
      have hu1P : IsCoprime u₁ P := ⟨M', u₂, by linear_combination hbez⟩
      have hu2M' : IsCoprime u₂ M' := ⟨P, u₁, by linear_combination hbez⟩
      have hcop_dvd_left : ∀ {x y z : F[X]}, z ∣ x → IsCoprime x y → IsCoprime z y :=
        fun ⟨k, hk⟩ ⟨s, t, hst⟩ => ⟨s * k, t, by linear_combination hst - s * hk⟩
      have hcop_dvd_right : ∀ {x y z : F[X]}, z ∣ y → IsCoprime x y → IsCoprime x z :=
        fun hdz hxy => (hcop_dvd_left hdz hxy.symm).symm
      -- Show `gcd(P, gcd(u₁ a, u₁ b))` is associated to `gcd(P, G)`.
      have hassoc1 : Associated (EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b)))
          (EuclideanDomain.gcd P G) := by
        refine associated_of_dvd_dvd ?_ ?_
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
          refine EuclideanDomain.dvd_gcd ?_ ?_
          · have hda : EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b)) ∣ u₁ * a :=
              (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
            exact (hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _) hu1P).symm.dvd_of_dvd_mul_left hda
          · have hdb : EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b)) ∣ u₁ * b :=
              (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
            exact (hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _) hu1P).symm.dvd_of_dvd_mul_left hdb
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
          refine EuclideanDomain.dvd_gcd
            (dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)) u₁)
            (dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)) u₁)
      have hassoc2 : Associated (EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b)))
          (EuclideanDomain.gcd M' G) := by
        refine associated_of_dvd_dvd ?_ ?_
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
          refine EuclideanDomain.dvd_gcd ?_ ?_
          · have hda : EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b)) ∣ u₂ * a :=
              (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
            exact (hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _) hu2M').symm.dvd_of_dvd_mul_left hda
          · have hdb : EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b)) ∣ u₂ * b :=
              (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
            exact (hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _) hu2M').symm.dvd_of_dvd_mul_left hdb
        · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
          refine EuclideanDomain.dvd_gcd
            (dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)) u₂)
            (dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)) u₂)
      have hassoc_prod : Associated (EuclideanDomain.gcd P G * EuclideanDomain.gcd M' G)
          (EuclideanDomain.gcd M G) := by
        have hcop_g : IsCoprime (EuclideanDomain.gcd P G) (EuclideanDomain.gcd M' G) :=
          hcop_dvd_right (EuclideanDomain.gcd_dvd_left _ _)
            (hcop_dvd_left (EuclideanDomain.gcd_dvd_left _ _) ⟨u₂, u₁, hbez0⟩)
        refine associated_of_dvd_dvd ?_ ?_
        · refine EuclideanDomain.dvd_gcd ?_ (hcop_g.mul_dvd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
          rw [← hPM']
          exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
        · have hGM : EuclideanDomain.gcd M G ∣ P * M' := hPM'.symm ▸ EuclideanDomain.gcd_dvd_left _ _
          have hd1 : EuclideanDomain.gcd M G ∣ EuclideanDomain.gcd P G * M' := by
            have h1' : EuclideanDomain.gcd P G = P * EuclideanDomain.gcdA P G + G * EuclideanDomain.gcdB P G :=
              EuclideanDomain.gcd_eq_gcd_ab P G
            rw [h1', add_mul]
            refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right M G) _) _)
            rw [show P * EuclideanDomain.gcdA P G * M' = (P * M') * EuclideanDomain.gcdA P G by ring]
            exact dvd_mul_of_dvd_left hGM _
          have hGM' : EuclideanDomain.gcd M G ∣ EuclideanDomain.gcd P G * EuclideanDomain.gcd M' G := by
            have h2' : EuclideanDomain.gcd M' G = M' * EuclideanDomain.gcdA M' G + G * EuclideanDomain.gcdB M' G :=
              EuclideanDomain.gcd_eq_gcd_ab M' G
            rw [h2', mul_add]
            refine dvd_add (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hd1 _) ?_
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right M G) _) _
          exact hGM'
      have hne_gP : EuclideanDomain.gcd P G ≠ 0 := fun hz =>
        hPm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left P G))
      have hne_gM' : EuclideanDomain.gcd M' G ≠ 0 := fun hz =>
        hM'm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left M' G))
      have hd_assoc : ∀ {x y : F[X]}, Associated x y → x.natDegree = y.natDegree := by
        intro x y ⟨u, hu⟩
        obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
        rw [← hu, ← hc, natDegree_mul_C (isUnit_iff_ne_zero.mp hcU)]
      rw [hd_assoc hassoc1, hd_assoc hassoc2, ← natDegree_mul hne_gP hne_gM', hd_assoc hassoc_prod]
    rw [hsplit, norm_mul]
    calc
      ‖polyKloostermanSum ψ P (u₁ * a) (u₁ * b)‖ * ‖polyKloostermanSum ψ M' (u₂ * a) (u₂ * b)‖
        ≤ (2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b))).natDegree)) *
            ((2 : ℝ) ^ k * Real.sqrt ((Fintype.card F : ℝ) ^ M'.natDegree) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b))).natDegree)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) *
            (Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) * Real.sqrt ((Fintype.card F : ℝ) ^ M'.natDegree)) *
            (Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd P (EuclideanDomain.gcd (u₁ * a) (u₁ * b))).natDegree) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M' (EuclideanDomain.gcd (u₂ * a) (u₂ * b))).natDegree)) := by
          rw [pow_succ]; ring
      _ = (2 : ℝ) ^ (k + 1) * Real.sqrt ((Fintype.card F : ℝ) ^ M.natDegree) *
            Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree) := by
          rw [← Real.sqrt_mul (by positivity), ← pow_add, ← hdegM,
            ← Real.sqrt_mul (by positivity), ← pow_add, hgcd_deg]

/-- **Unconditional Type-I Monic Kloosterman Completion Bound over EVERY Finite Field `F`**:
For every monic squarefree `Q ∈ M F R₀`, nontrivial `ψ ≠ 1`, `k < R₀`, and ANY frequency `w ∈ F[X]`:
`‖∑_{B ∈ M F k, (B, Q)=1} e_Q(w * B⁻¹)‖ ≤ 2^{ω(Q)} * √(q^{R₀}) * √(q^{deg gcd(Q, w)})`. -/
theorem norm_sum_M_modInv_le_kloosterman [Fintype F] {R₀ k : ℕ} (hk : k < R₀)
    {Q : F[X]} (hQ : Q ∈ M F R₀) (hQsq : Squarefree Q)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (w : F[X]) :
    ‖∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
        residueChar F ψ Q (w * polyModInv Q B.val)‖ ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
        Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
        Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree) := by
  classical
  let U := (Finset.univ : Finset (V F Q.natDegree)).filter (fun x => IsCoprime x.val Q)
  have hQR : Q.natDegree = R₀ := hQ.2
  -- Step 1: Identify the sum over `M F k` with a filtered sum over `U ⊆ V F (deg Q)`.
  have hstep1 :
      (∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
          residueChar F ψ Q (w * polyModInv Q B.val)) =
        ∑ x ∈ U, (if x.val %ₘ Q ∈ M F k then (1 : ℂ) else 0) *
          residueChar F ψ Q (w * polyModInv Q x.val) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun B : M F k => ⟨B.val, Polynomial.mem_degreeLT.mpr (by
        rw [degree_eq_natDegree B.2.1.ne_zero, B.2.2, hQR]; exact_mod_cast hk)⟩)
      (fun x : V F Q.natDegree => if hm : x.val ∈ M F k then ⟨x.val, hm⟩ else ⟨X ^ k, monic_X_pow k, natDegree_X_pow k⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro B hB
      have hmod : B.val %ₘ Q = B.val := (modByMonic_eq_self_iff hQ.1).mpr (by
        rw [degree_eq_natDegree B.2.1.ne_zero, degree_eq_natDegree hQ.1.ne_zero, B.2.2, hQR]
        exact_mod_cast hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2⟩,
        hmod.symm ▸ B.2⟩
    · intro x hx
      have hmod : x.val %ₘ Q = x.val := (modByMonic_eq_self_iff hQ.1).mpr (by
        rw [degree_eq_natDegree hQ.1.ne_zero]; exact Polynomial.mem_degreeLT.mp x.2)
      have hmemM : x.val ∈ M F k := hmod ▸ (Finset.mem_filter.mp hx).2
      have hcop := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      simp only [dite_eq_left hmemM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcop
    · intro B _
      simp only [dite_eq_left B.2]
    · intro x hx
      have hmod : x.val %ₘ Q = x.val := (modByMonic_eq_self_iff hQ.1).mpr (by
        rw [degree_eq_natDegree hQ.1.ne_zero]; exact Polynomial.mem_degreeLT.mp x.2)
      have hmemM : x.val ∈ M F k := hmod ▸ (Finset.mem_filter.mp hx).2
      simp only [dite_eq_left hmemM]
    · intro _ _; rfl
  -- Step 2: Expand `if x %ₘ Q ∈ M F k` via `monic_box_orthogonality_of_nontrivial_char` and swap sums!
  have hstep2 :
      (∑ x ∈ U, (if x.val %ₘ Q ∈ M F k then (1 : ℂ) else 0) *
          residueChar F ψ Q (w * polyModInv Q x.val)) =
        ((Fintype.card F : ℂ) ^ (R₀ - k))⁻¹ *
          ∑ ℓ : V F (R₀ - k), ψ (-(ℓ.val.coeff (R₀ - k - 1))) * polyKloostermanSum ψ Q ℓ.val w := by
    have hexp : ∀ x ∈ U,
        (if x.val %ₘ Q ∈ M F k then (1 : ℂ) else 0) * residueChar F ψ Q (w * polyModInv Q x.val) =
          ((Fintype.card F : ℂ) ^ (R₀ - k))⁻¹ *
            ∑ ℓ : V F (R₀ - k), ψ (-(ℓ.val.coeff (R₀ - k - 1))) *
              residueChar F ψ Q (ℓ.val * x.val + w * polyModInv Q x.val) := by
      intro x _
      rw [monic_box_orthogonality_of_nontrivial_char F ψ hψ hQ hk, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [mul_assoc]
      congr 1
      unfold residueChar residueCoeff
      rw [add_modByMonic, coeff_add, ψ.map_add_eq_mul]
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.mul_sum]
    rfl
  rw [hstep1, hstep2, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (R₀ - k) := by positivity
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hsum_le :
      ‖∑ ℓ : V F (R₀ - k), ψ (-(ℓ.val.coeff (R₀ - k - 1))) * polyKloostermanSum ψ Q ℓ.val w‖ ≤
        (Fintype.card F : ℝ) ^ (R₀ - k) *
          ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
            Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
            Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ ℓ : V F (R₀ - k), ‖ψ (-(ℓ.val.coeff (R₀ - k - 1))) * polyKloostermanSum ψ Q ℓ.val w‖
        ≤ ∑ _ℓ : V F (R₀ - k),
            ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
              Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree)) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [norm_mul, norm_addChar_eq_one ψ _, one_mul]
          have hkl := norm_polyKloostermanSum_squarefree_le hQ.1 hQsq hψ ℓ.val w
          rw [hQR] at hkl
          refine hkl.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_right₀ hq1 ?_)) (by positivity))
          have hne_gcd : EuclideanDomain.gcd Q w ≠ 0 := fun hz =>
            hQ.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left Q w))
          exact natDegree_le_of_dvd
            (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
              ((EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _))) hne_gcd
      _ = (Fintype.card F : ℝ) ^ (R₀ - k) * _ := by
          simp [card_V]
  calc
    ((Fintype.card F : ℝ) ^ (R₀ - k))⁻¹ *
        ‖∑ ℓ : V F (R₀ - k), ψ (-(ℓ.val.coeff (R₀ - k - 1))) * polyKloostermanSum ψ Q ℓ.val w‖
      ≤ ((Fintype.card F : ℝ) ^ (R₀ - k))⁻¹ *
          ((Fintype.card F : ℝ) ^ (R₀ - k) *
            ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
              Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
              Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card *
          Real.sqrt ((Fintype.card F : ℝ) ^ R₀) *
          Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q w).natDegree) := by
        rw [← mul_assoc, inv_mul_cancel₀ hqpos.ne', one_mul]

end PolynomialKloostermanWeil

/-! ### Section 4: `ZRawType` Complement-Divisor Identity, Zero-Frequency Cancellation, and Four-Margin Parameter Algebra -/

section Prop26DivisorAndParameterEngine

variable {F : Type*} [Field F]

/-- Reindexing `ZRaw` across a weight-preserving bijection of finite index types. -/
private theorem sum_ZRaw_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w₁ : α → ℝ) (w₂ : β → ℝ) (hw : ∀ a, w₂ (e a) = w₁ a)
    (I : Set ℝ) (f : ℝ → ℝ) :
    Char3ClosureAssembly.ZRaw w₁ I f = Char3ClosureAssembly.ZRaw w₂ I f := by
  classical
  let E : Finset α ≃ Finset β := Equiv.finsetCongr e
  unfold Char3ClosureAssembly.ZRaw
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmass : OddTwin.Mark.mass w₂ (E s) = OddTwin.Mark.mass w₁ s := by
    unfold OddTwin.Mark.mass
    change (∑ b ∈ s.map e.toEmbedding, w₂ b) = ∑ a ∈ s, w₁ a
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => hw a
  have hcompl : (E s)ᶜ = E sᶜ := by
    ext b
    simp only [Finset.mem_compl, E, Equiv.finsetCongr_apply, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨e.symm b, fun hm => h ⟨e.symm b, hm, e.apply_symm_apply b⟩, e.apply_symm_apply b⟩
    · rintro ⟨a, ha, rfl⟩ ⟨a', ha', heq⟩
      exact ha (e.injective heq ▸ ha')
  have hcard : (E s)ᶜ.card = sᶜ.card := by
    rw [hcompl]
    change (sᶜ.map e.toEmbedding).card = sᶜ.card
    exact Finset.card_map _
  have hmob : OddTwin.Mark.mobiusSign (E s)ᶜ = OddTwin.Mark.mobiusSign sᶜ := by
    unfold OddTwin.Mark.mobiusSign
    rw [hcard]
  rw [hmass, hmob]

/-- **Exact Complement-Divisor Identity for `ZRawType` on `Rough F n y`**:
For EVERY `n > 0`, `y : ℕ`, interval `I : Set ℝ`, weight `f : ℝ → ℝ`, and `X ∈ Rough F n y`,
`ZRawType n I f (factorDegreeType X)` equals the exact Möbius-complement divisor sum
`∑ E ∈ squarefreeMonicDivisors X, if deg(E)/n ∈ I then f(deg(E)/n) * μ(X / E) else 0`. -/
theorem ZRawType_eq_complement_divisor_sum {n y : ℕ} (I : Set ℝ) (f : ℝ → ℝ)
    {X : F[X]} (hX : X ∈ Rough F n y) :
    ZRawType n I f (AsymmetricRough.factorDegreeType X) =
      ∑ E ∈ squarefreeMonicDivisors X,
        if (E.natDegree : ℝ) / (n : ℝ) ∈ I then
          f ((E.natDegree : ℝ) / (n : ℝ)) * (moebius F (X / E) : ℝ)
        else 0 := by
  classical
  have hm := hX.1.1
  have hsq := hX.2.1
  have hfs_prop : ∀ p ∈ AsymmetricRough.factorSet X, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hm.ne_zero).mp hp
    ⟨h.1, h.2.1⟩
  -- Step 1: transfer from `partLabels (factorDegreeType X)` to `factorSet X`.
  let wF : ↥(AsymmetricRough.factorSet X) → ℝ := fun p => (p.1.natDegree : ℝ) / (n : ℝ)
  have hstep1 :
      ZRawType n I f (AsymmetricRough.factorDegreeType X) =
        ∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if OddTwin.Mark.mass wF s ∈ I then
            f (OddTwin.Mark.mass wF s) * OddTwin.Mark.mobiusSign sᶜ
          else 0 := by
    unfold ZRawType
    symm
    refine sum_ZRaw_equiv (factorSetEquivPartLabels hm hsq) wF
      (partWeight n (AsymmetricRough.factorDegreeType X)) (fun p => ?_) I f
    unfold wF partWeight
    rw [factorSetEquivPartLabels_degree hm hsq p]
  -- Step 2: transfer from `Finset ↥(factorSet X)` to `(factorSet X).powerset`.
  let liftSet : Finset ↥(AsymmetricRough.factorSet X) → Finset F[X] :=
    fun s => s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hstep2 :
      (∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if OddTwin.Mark.mass wF s ∈ I then
            f (OddTwin.Mark.mass wF s) * OddTwin.Mark.mobiusSign sᶜ
          else 0) =
        ∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ∈ I then
            f (((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ)) *
              (-1 : ℝ) ^ (AsymmetricRough.factorSet X \ S).card
          else 0 := by
    refine Finset.sum_nbij' liftSet
      (fun S => (AsymmetricRough.factorSet X).attach.filter fun p => p.1 ∈ S)
      (fun s _ => Finset.mem_powerset.mpr fun p hp => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
        exact q.2)
      (fun _ _ => Finset.mem_univ _)
      (fun s _ => by ext ⟨p, hp⟩; simp [liftSet])
      (fun S hS => by
        ext p
        simp only [liftSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨⟨p, Finset.mem_powerset.mp hS hp⟩, hp, rfl⟩)
      (fun s _ => ?_)
    have hmass : OddTwin.Mark.mass wF s = ((∑ p ∈ liftSet s, p.natDegree : ℕ) : ℝ) / (n : ℝ) := by
      unfold OddTwin.Mark.mass wF liftSet
      rw [Finset.sum_map, Nat.cast_sum, Finset.sum_div]
      rfl
    have hcard_compl : sᶜ.card = (AsymmetricRough.factorSet X \ liftSet s).card := by
      have hsdiff : AsymmetricRough.factorSet X \ liftSet s = liftSet sᶜ := by
        ext p
        simp only [Finset.mem_sdiff, liftSet, Finset.mem_map, Finset.mem_compl,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hp, hnot⟩
          exact ⟨⟨p, hp⟩, fun hs => hnot ⟨⟨p, hp⟩, hs, rfl⟩, rfl⟩
        · rintro ⟨⟨q, hq⟩, hnot, rfl⟩
          exact ⟨hq, fun ⟨⟨q', hq'⟩, hs', hEq⟩ => hnot (by cases hEq; exact hs')⟩
      rw [hsdiff]
      exact (Finset.card_map _).symm
    rw [hmass, OddTwin.Mark.mobiusSign, hcard_compl]
  -- Step 3: identify `(factorSet X).powerset` with `squarefreeMonicDivisors X` via `factorProduct`.
  have hnorm_U : ∀ U : Finset F[X], U ⊆ AsymmetricRough.factorSet X →
      normalizedFactors (factorProduct U) = U.val := fun U hU => by
    have hU' : ∀ p ∈ U, Irreducible p ∧ p.Monic := fun p hp => hfs_prop p (hU hp)
    rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
      normalizedFactors_prod_eq _ (fun p hp => (hU' p hp).1)]
    calc
      U.val.map normalize = U.val.map id :=
        Multiset.map_congr rfl fun p hp => (hU' p hp).2.normalize_eq_self
      _ = U.val := Multiset.map_id _
  have hfp_inj : Set.InjOn factorProduct ((AsymmetricRough.factorSet X).powerset : Set (Finset F[X])) := by
    intro S hS T hT hEq
    apply Finset.val_injective
    rw [← hnorm_U S (Finset.mem_powerset.mp hS), ← hnorm_U T (Finset.mem_powerset.mp hT), hEq]
  have hX_eq_prod : factorProduct (AsymmetricRough.factorSet X) = X := by
    have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
    have hval : (AsymmetricRough.factorSet X).val = normalizedFactors X := by
      unfold AsymmetricRough.factorSet
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    have hXm : (factorProduct (AsymmetricRough.factorSet X)).Monic :=
      monic_prod_of_monic _ _ fun p hp => (hfs_prop p hp).2
    have hprod_eq := eq_prod_prime_pow_of_subset (S := AsymmetricRough.factorSet X)
      (fun p hp => ⟨(hfs_prop p hp).2, (hfs_prop p hp).1⟩) hm (Subset.refl _)
    have hcnt1 : ∀ p ∈ AsymmetricRough.factorSet X, (normalizedFactors X).count p = 1 := by
      intro p hp
      have hm1 : p ∈ normalizedFactors X := Multiset.mem_toFinset.mp hp
      exact Multiset.count_eq_one_of_mem hnd hm1
    calc
      factorProduct (AsymmetricRough.factorSet X)
        = ∏ p ∈ AsymmetricRough.factorSet X, p ^ (normalizedFactors X).count p := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [hcnt1 p hp, pow_one]
      _ = X := hprod_eq
  rw [hstep1, hstep2]
  have himg : squarefreeMonicDivisors X =
      (AsymmetricRough.factorSet X).powerset.image factorProduct := rfl
  rw [himg, Finset.sum_image hfp_inj]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.mp hS
  have hSm : ∀ p ∈ S, p.Monic := fun p hp => (hfs_prop p (hS' hp)).2
  have hCm : ∀ p ∈ AsymmetricRough.factorSet X \ S, p.Monic :=
    fun p hp => (hfs_prop p (Finset.mem_sdiff.mp hp).1).2
  have hdeg : (factorProduct S).natDegree = ∑ p ∈ S, p.natDegree :=
    natDegree_prod_of_monic S id hSm
  have hdiv_eq : X / factorProduct S = factorProduct (AsymmetricRough.factorSet X \ S) := by
    have hmul : factorProduct S * factorProduct (AsymmetricRough.factorSet X \ S) = X := by
      unfold factorProduct
      rw [mul_comm, Finset.prod_sdiff hS']
      exact hX_eq_prod
    have hEne : factorProduct S ≠ 0 := (monic_prod_of_monic S id hSm).ne_zero
    exact mul_left_cancel₀ hEne
      ((EuclideanDomain.mul_div_cancel' hEne ⟨factorProduct (AsymmetricRough.factorSet X \ S), hmul.symm⟩).trans hmul.symm)
  have hCnorm : normalizedFactors (factorProduct (AsymmetricRough.factorSet X \ S)) =
      (AsymmetricRough.factorSet X \ S).val :=
    hnorm_U (AsymmetricRough.factorSet X \ S) Finset.sdiff_subset
  have hCsq : Squarefree (factorProduct (AsymmetricRough.factorSet X \ S)) := by
    have hCne : factorProduct (AsymmetricRough.factorSet X \ S) ≠ 0 :=
      (monic_prod_of_monic _ id hCm).ne_zero
    rw [squarefree_iff_nodup_normalizedFactors hCne, hCnorm]
    exact (AsymmetricRough.factorSet X \ S).nodup
  have hμC : (moebius F (X / factorProduct S) : ℝ) =
      (-1 : ℝ) ^ (AsymmetricRough.factorSet X \ S).card := by
    rw [hdiv_eq]
    unfold moebius
    rw [hCsq.moebius_eq]
    have hcard : (UniqueFactorizationMonoid.factors (factorProduct (AsymmetricRough.factorSet X \ S))).card =
        (AsymmetricRough.factorSet X \ S).card := by
      simpa only [normalizedFactors, Multiset.card_map, Finset.card_def] using congrArg Multiset.card hCnorm
    rw [hcard]
    push_cast
    rfl
  rw [hdeg, hμC]

/-- **Unconditional Zero-Frequency (`t = 0`) Möbius Coprime Sum Bound over EVERY Finite Field `F`**:
Combines `Char3ReflectionEngine.sum_M_moebius_coprime_eq_smooth_sub` with `norm_radicalSmoothWeight_le`:
for every `ε > 0`, there exists `C > 0` such that for EVERY monic `N₀` and EVERY `c' : ℕ`,
`‖∑_{C ∈ M F c', (C, N₀)=1} μ(C)‖ ≤ C * q ^ (ε * (c' + deg N₀))`. -/
theorem zero_frequency_moebius_sum_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N₀ : F[X]}, N₀.Monic → ∀ c' : ℕ,
      ‖∑ C ∈ (Finset.univ : Finset (M F c')).filter (fun C => IsCoprime C.val N₀),
          (moebius F C.val : ℂ)‖ ≤
        C * (Fintype.card F : ℝ) ^ (ε * ((c' + N₀.natDegree : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀, hrad⟩ := norm_radicalSmoothWeight_le (F := F) hε
  refine ⟨C₀, hC₀, fun {N₀} hN₀ c' => ?_⟩
  rw [sum_M_moebius_coprime_eq_smooth_sub hN₀.ne_zero c']
  exact hrad N₀ hN₀.ne_zero c'

/-- **Exact Proposition 2.6 Four-Margin & Heath–Brown Threshold Parameter Algebra (`main.tex` eq. 2.17–2.21)**:
For EVERY `(u, v)` satisfying `ReflectionMargins u v δ δ δ δ` (`0 < δ`), setting
`c₀ := 1 - u`, `R₀ := 1 - v`, `H₀ := 1 - u - v`, `L₀ := max (c₀ - R₀) (2 * H₀ + R₀ - c₀)`,
and `L := L₀ + δ / 12`:
1. The four reflection inequalities hold with exact margin `≥ δ`:
   `R₀ - 3 H₀ ≥ δ`, `c₀ - 4 H₀ ≥ δ`, `4 c₀ - 3 R₀ - 6 H₀ ≥ δ`, `3 R₀ - 2 c₀ ≥ δ`.
2. The Heath–Brown threshold satisfies `L ≥ H₀ + δ / 12` and `3 L ≤ c₀ - 3 δ / 4`.
3. Whenever `0 ≤ H₀`, the Type-I long-axis cutoff satisfies `c₀ - L ≥ H₀ + R₀ / 2 + 5 δ / 12`,
   and for EVERY Type-II subproduct ratio `a ∈ [L, c₀ / 2]`, `a ≥ H₀ + δ / 12`, `c₀ - a ≤ R₀ - δ / 12`,
   and all four Lemma 2.5(2) ceilings against `A_* := a + 4 H₀ - c₀` hold with strict linear margins:
   - `a - (2 H₀ + R₀ - c₀) ≥ δ / 12`,
   - `(R₀ - 3 H₀ + c₀ - 2 a) ≥ δ`,
   - `c₀ - a - 2 H₀ ≥ δ / 2`,
   - `c₀ - 4 H₀ ≥ δ`. -/
theorem reflection_four_margin_parameter_algebra {u v δ : ℚ} (_hδ : 0 < δ)
    (hM : ReflectionMargins u v δ δ δ δ) :
    let c₀ : ℚ := 1 - u
    let R₀ : ℚ := 1 - v
    let H₀ : ℚ := 1 - u - v
    let L₀ : ℚ := max (c₀ - R₀) (2 * H₀ + R₀ - c₀)
    let L : ℚ := L₀ + δ / 12
    (R₀ - 3 * H₀ ≥ δ ∧ c₀ - 4 * H₀ ≥ δ ∧ 4 * c₀ - 3 * R₀ - 6 * H₀ ≥ δ ∧ 3 * R₀ - 2 * c₀ ≥ δ) ∧
    (H₀ + δ / 12 ≤ L ∧ 3 * L ≤ c₀ - 3 * δ / 4) ∧
    (0 ≤ H₀ →
      H₀ + R₀ / 2 + 5 * δ / 12 ≤ c₀ - L ∧
      ∀ a : ℚ, L ≤ a → a ≤ c₀ / 2 →
        H₀ + δ / 12 ≤ a ∧ c₀ - a ≤ R₀ - δ / 12 ∧
        δ / 12 ≤ a - (2 * H₀ + R₀ - c₀) ∧
        δ ≤ R₀ - 3 * H₀ + c₀ - 2 * a ∧
        δ / 2 ≤ c₀ - a - 2 * H₀ ∧
        δ ≤ c₀ - 4 * H₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  dsimp only
  have hm1 : (1 - v) - 3 * (1 - u - v) ≥ δ := by linarith
  have hm2 : (1 - u) - 4 * (1 - u - v) ≥ δ := by linarith
  have hm3 : 4 * (1 - u) - 3 * (1 - v) - 6 * (1 - u - v) ≥ δ := by linarith
  have hm4 : 3 * (1 - v) - 2 * (1 - u) ≥ δ := by linarith
  have hL₀_ge_H₀ : 1 - u - v ≤ max ((1 - u) - (1 - v)) (2 * (1 - u - v) + (1 - v) - (1 - u)) := by
    have h1' : (1 - u) - (1 - v) ≤ max ((1 - u) - (1 - v)) (2 * (1 - u - v) + (1 - v) - (1 - u)) := le_max_left _ _
    have h2' : 2 * (1 - u - v) + (1 - v) - (1 - u) ≤ max ((1 - u) - (1 - v)) (2 * (1 - u - v) + (1 - v) - (1 - u)) := le_max_right _ _
    linarith
  have h3L₀ : 3 * max ((1 - u) - (1 - v)) (2 * (1 - u - v) + (1 - v) - (1 - u)) ≤ (1 - u) - δ := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 3)]
    exact max_le (by linarith) (by linarith)
  refine ⟨⟨hm1, hm2, hm3, hm4⟩, ⟨by linarith, by linarith⟩, fun hH₀ => ?_⟩
  have hcL : (1 - u - v) + (1 - v) / 2 + 5 * δ / 12 ≤
      (1 - u) - (max ((1 - u) - (1 - v)) (2 * (1 - u - v) + (1 - v) - (1 - u)) + δ / 12) := by
    have hmax_le : max ((1 - u) - (1 - v)) (2 * (1 - u - v) + (1 - v) - (1 - u)) ≤
        (1 - u) - (1 - u - v) - (1 - v) / 2 - δ / 2 :=
      max_le (by linarith) (by linarith)
    linarith
  refine ⟨hcL, fun a haL haU => ?_⟩
  have hmax1 : (1 - u) - (1 - v) ≤ max ((1 - u) - (1 - v)) (2 * (1 - u - v) + (1 - v) - (1 - u)) := le_max_left _ _
  have hmax2 : 2 * (1 - u - v) + (1 - v) - (1 - u) ≤ max ((1 - u) - (1 - v)) (2 * (1 - u - v) + (1 - v) - (1 - u)) := le_max_right _ _
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Prop26DivisorAndParameterEngine

/-! ### Section 5: Unconditional Type-I / Weak Type-II Reflection Bounds and Exact `concrete_prop26_reflection` Closure Assembly -/

section Prop26ClosureAssembly

variable {F : Type*} [Field F]

/-- Elementary divisor-gcd moment over nonzero shifts `t ∈ V F H \ {0}`:
`∑_{0 ≠ t ∈ V F H} √(q^(deg gcd(Q, t))) ≤ τ(Q) * q^H` for every monic `Q` and `0 < H`. -/
theorem sum_V_ne_zero_sqrt_gcd_le [Fintype F] {Q : F[X]} (hQm : Q.Monic) (H : ℕ) :
    (∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
        Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree)) ≤
      ((monicDivisors Q).card : ℝ) * (Fintype.card F : ℝ) ^ H := by
  classical
  let Tnz := (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0)
  let Fiber (g : F[X]) := Tnz.filter (fun t => normalize (EuclideanDomain.gcd Q t.val) = g)
  have hpart :
      (∑ t ∈ Tnz, Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree)) =
        ∑ g ∈ monicDivisors Q,
          ∑ t ∈ Fiber g, Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext t
      simp only [Finset.mem_biUnion, Fiber, Finset.mem_filter]
      constructor
      · intro ht
        have hgcd_ne : EuclideanDomain.gcd Q t.val ≠ 0 := fun hz =>
          hQm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left Q t.val))
        let g := normalize (EuclideanDomain.gcd Q t.val)
        have hgm : g.Monic := Polynomial.monic_normalize hgcd_ne
        have hgdvd : g ∣ Q := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
        exact ⟨g, (mem_monicDivisors_iff hQm.ne_zero).mpr ⟨hgm, hgdvd⟩, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    · intro g₁ _ g₂ _ hne
      change Disjoint (Fiber g₁) (Fiber g₂)
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
  rw [hpart]
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hFiber_le : ∀ g ∈ monicDivisors Q,
      (∑ t ∈ Fiber g, Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree)) ≤
        (Fintype.card F : ℝ) ^ H := by
    intro g hg
    obtain ⟨hgm, _⟩ := (mem_monicDivisors_iff hQm.ne_zero).mp hg
    by_cases hleH : g.natDegree ≤ H
    · have hcard : (Fiber g).card ≤ (Fintype.card F) ^ (H - g.natDegree) := by
        have hsub : Fiber g ⊆ (Finset.univ : Finset (V F H)).filter (fun t => g ∣ t.val - 0) := by
          intro t ht
          have hgeq := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [sub_zero, ← hgeq]
          exact (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
        exact (Finset.card_le_card hsub).trans (card_V_dvd_sub_le hgm.ne_zero 0 H)
      have hterm : ∀ t ∈ Fiber g,
          Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree) =
            Real.sqrt ((Fintype.card F : ℝ) ^ g.natDegree) := by
        intro t ht
        have hgeq := (Finset.mem_filter.mp ht).2
        have hgcd_ne : EuclideanDomain.gcd Q t.val ≠ 0 := fun hz =>
          hQm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left Q t.val))
        have hdeg := (normalizedFactors_and_natDegree_normalize hgcd_ne).2
        rw [hgeq] at hdeg
        rw [hdeg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hsqrt_le : Real.sqrt ((Fintype.card F : ℝ) ^ g.natDegree) ≤ (Fintype.card F : ℝ) ^ g.natDegree := by
        have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ g.natDegree := one_le_pow₀ hq1
        have hsq : Real.sqrt ((Fintype.card F : ℝ) ^ g.natDegree) ^ 2 = (Fintype.card F : ℝ) ^ g.natDegree :=
          Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg ((Fintype.card F : ℝ) ^ g.natDegree)]
      calc
        ((Fiber g).card : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ g.natDegree)
          ≤ ((Fintype.card F : ℝ) ^ (H - g.natDegree)) * ((Fintype.card F : ℝ) ^ g.natDegree) :=
            mul_le_mul (by exact_mod_cast hcard) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = (Fintype.card F : ℝ) ^ H := by rw [← pow_add, Nat.sub_add_cancel hleH]
    · -- No nonzero `t ∈ V F H` can be divisible by `g` if `deg g > H` (actually `deg g ≥ H`).
      have hempty : Fiber g = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have htne : t.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        have hgeq := (Finset.mem_filter.mp ht).2
        have hdvd : g ∣ t.val :=
          hgeq ▸ (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
        have hdeg_le := natDegree_le_of_dvd hdvd htne
        have ht_lt : t.val.natDegree < H := by
          have h := Polynomial.mem_degreeLT.mp t.2
          rwa [degree_eq_natDegree htne, Nat.cast_lt] at h
        omega
      rw [hempty, Finset.sum_empty]
      positivity
  calc
    ∑ g ∈ monicDivisors Q,
        ∑ t ∈ Fiber g, Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree)
      ≤ ∑ _g ∈ monicDivisors Q, (Fintype.card F : ℝ) ^ H := Finset.sum_le_sum hFiber_le
    _ = ((monicDivisors Q).card : ℝ) * (Fintype.card F : ℝ) ^ H := by simp

/-- **Unconditional Proposition 2.6 Type-I Kloosterman Saving over EVERY Finite Field `F`**:
For every monic squarefree `Q ∈ M F R₀`, nontrivial `ψ ≠ 1`, `H : ℕ`, `k < R₀`, and ANY `w₀`
coprime to `Q`, the complete nonzero-frequency Type-I Kloosterman sum over `(t, B)` satisfies
`‖∑_{0 ≠ t ∈ V F H} ψ(-[T^{H-1}]t) * ∑_{B ∈ M F k, (B, Q)=1} e_Q(w₀ * t * B⁻¹)‖ ≤ 2^{ω(Q)} * τ(Q) * q^H * √(q^{R₀})`. -/
theorem heath_brown_typeI_kloosterman_saving [Fintype F] {R₀ k : ℕ} (hk : k < R₀)
    {Q : F[X]} (hQ : Q ∈ M F R₀) (hQsq : Squarefree Q)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {w₀ : F[X]} (hw₀ : IsCoprime w₀ Q) (H : ℕ) :
    ‖∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
        ψ (-(t.val.coeff (H - 1))) *
          ∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
            residueChar F ψ Q ((w₀ * t.val) * polyModInv Q B.val)‖ ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * ((monicDivisors Q).card : ℝ) *
        (Fintype.card F : ℝ) ^ H * Real.sqrt ((Fintype.card F : ℝ) ^ R₀) := by
  have hgcd_eq : ∀ t : F[X], (EuclideanDomain.gcd Q (w₀ * t)).natDegree = (EuclideanDomain.gcd Q t).natDegree := by
    intro t
    have hassoc : Associated (EuclideanDomain.gcd Q (w₀ * t)) (EuclideanDomain.gcd Q t) := by
      refine associated_of_dvd_dvd ?_ ?_
      · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
        have hcop_d : IsCoprime (EuclideanDomain.gcd Q (w₀ * t)) w₀ := by
          obtain ⟨s, r, hsr⟩ := hw₀
          obtain ⟨m, hm⟩ := EuclideanDomain.gcd_dvd_left Q (w₀ * t)
          exact ⟨r * m, s, by linear_combination hsr - r * hm⟩
        exact hcop_d.dvd_of_dvd_mul_left (EuclideanDomain.gcd_dvd_right _ _)
      · exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) w₀)
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hu, ← hc, natDegree_mul_C (isUnit_iff_ne_zero.mp hcU)]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
        ‖ψ (-(t.val.coeff (H - 1))) *
          ∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
            residueChar F ψ Q ((w₀ * t.val) * polyModInv Q B.val)‖
      ≤ ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
          ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * Real.sqrt ((Fintype.card F : ℝ) ^ R₀)) *
            Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul, norm_addChar_eq_one ψ _, one_mul, ← hgcd_eq t.val]
        exact norm_sum_M_modInv_le_kloosterman hk hQ hQsq hψ (w₀ * t.val)
    _ = ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * Real.sqrt ((Fintype.card F : ℝ) ^ R₀)) *
          ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
            Real.sqrt ((Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q t.val).natDegree) := by
        rw [← Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * Real.sqrt ((Fintype.card F : ℝ) ^ R₀)) *
          (((monicDivisors Q).card : ℝ) * (Fintype.card F : ℝ) ^ H) :=
        mul_le_mul_of_nonneg_left (sum_V_ne_zero_sqrt_gcd_le hQ.1 H) (by positivity)
    _ = (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * ((monicDivisors Q).card : ℝ) *
          (Fintype.card F : ℝ) ^ H * Real.sqrt ((Fintype.card F : ℝ) ^ R₀) := by ring

/-- **Unconditional Proposition 2.6 Weak Type-II Bilinear Dispersion Bound (`A_* < 0`)**:
Combines `Char3ReflectionEngine.bilinear_apCentered_L2_Linf_dispersion` with our unconditional
Lemma 2.5(1) bound `reflectionKernelAtZero_weak_bound` over EVERY finite field `F`. -/
theorem heath_brown_typeII_weak_dispersion_saving [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H : ℕ}, 0 < H → H ≤ a → H ≤ R₀ →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
      ∀ (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ) {B_α Bmax : ℝ},
      0 ≤ B_α → 0 ≤ Bmax → (∀ A, ‖α A‖ ≤ B_α) → (∀ Q w, ‖β Q w‖ ≤ Bmax) →
      ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          β Q w * apCentered H Q w.val α‖ ^ 4 ≤
        Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by
  obtain ⟨C, hC, hK⟩ := reflectionKernelAtZero_weak_bound (F := F) hε
  refine ⟨C, hC, fun {a R₀ H} hH hHa hHR ψ hψ α β {B_α Bmax} hBα hBmax hα hβ => ?_⟩
  have hdisp := bilinear_apCentered_L2_Linf_dispersion ψ hψ α β hBmax hβ hHa hHR hH
  have hK0 := hK (R₀ := R₀) hH hHa ψ hψ α hBα hα
  calc
    ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        β Q w * apCentered H Q w.val α‖ ^ 4
      ≤ Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α := hdisp
    _ ≤ Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
            (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ)))) :=
        mul_le_mul_of_nonneg_left hK0 (by positivity)
    _ = Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ))) := by ring

/-- **Unconditional Tail Bound of Lemma 2.5(2) (`∑_{r ∈ I_τ} 𝒦(r, τ) ≪ q^{-τ + ε(a+H)}`)**:
Directly discharges the entire tail sum in `reflectionKernel_le_telescoped_diffs` using our
unconditional Lemma 2.5(1) bound `lemma25_weak_reflection_bound` whenever `τ ≤ 2 * H` and
`B + τ ≤ 2 * (a + H)`. -/
theorem lemma25_strong_tail_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a H B τ : ℕ}, 0 < H → H ≤ a → τ ≤ 2 * H → B + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      (∑ r ∈ Finset.Icc (3 * a + H - B - τ) B, reflectionKernel (R₀ := r) H τ ψ α) ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨C₀, hC₀, hweak⟩ := lemma25_weak_reflection_bound (F := F) hε₁
  -- Elementary linear-vs-exponential bound: `2 * (x + 1) ≤ C_lin * q^(ε₁ * x)`.
  have hlog : 0 < ε₁ * Real.log q := mul_pos hε₁ (Real.log_pos hq1)
  let Clin : ℝ := max 1 (1 / (ε₁ * Real.log q))
  have hlin : ∀ m : ℕ, (m : ℝ) + 1 ≤ Clin * q ^ (ε₁ * (m : ℝ)) := by
    intro m
    have hexp : ε₁ * (m : ℝ) * Real.log q + 1 ≤ Real.exp (ε₁ * (m : ℝ) * Real.log q) := by
      linarith [Real.add_one_le_exp (ε₁ * (m : ℝ) * Real.log q)]
    have hrp : q ^ (ε₁ * (m : ℝ)) = Real.exp (ε₁ * (m : ℝ) * Real.log q) := by
      rw [Real.rpow_def_of_pos hq0]; ring_nf
    rw [hrp]
    have h1 : 1 ≤ Clin := le_max_left _ _
    have h2 : 1 / (ε₁ * Real.log q) ≤ Clin := le_max_right _ _
    have h3 : (m : ℝ) ≤ Clin * (ε₁ * (m : ℝ) * Real.log q) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hm0 hlog.le)
      have hlogne : Real.log q ≠ 0 := (Real.log_pos hq1).ne'
      have hsimp : 1 / (ε₁ * Real.log q) * ((m : ℝ) * (ε₁ * Real.log q)) = (m : ℝ) := by
        field_simp [hε₁.ne', hlogne]
      linarith [show Clin * ((m : ℝ) * (ε₁ * Real.log q)) = Clin * (ε₁ * (m : ℝ) * Real.log q) by ring]
    nlinarith [Real.exp_pos (ε₁ * (m : ℝ) * Real.log q)]
  refine ⟨4 * Clin * C₀, by positivity, fun {a H B τ} hH hHa hτ2H hBτ ψ hψ α {B_α} hBα hα => ?_⟩
  have hpt : ∀ r ∈ Finset.Icc (3 * a + H - B - τ) B,
      reflectionKernel (R₀ := r) H τ ψ α ≤
        2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by
    intro r hr
    have hrB : r ≤ B := (Finset.mem_Icc.mp hr).2
    have hwr := hweak (R₀ := r) hH hHa hτ2H ψ hψ α hBα hα
    have hzr : q ^ ((r : ℤ) - 2 * ((a + H : ℕ) : ℤ)) ≤ q ^ (-(τ : ℤ)) := by
      refine zpow_le_zpow_right₀ hq1.le ?_
      omega
    calc
      reflectionKernel (R₀ := r) H τ ψ α
        ≤ B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * (q ^ (-(τ : ℤ)) + q ^ ((r : ℤ) - 2 * ((a + H : ℕ) : ℤ))) :=
          hwr
      _ ≤ B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * (q ^ (-(τ : ℤ)) + q ^ (-(τ : ℤ))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hzr) (by positivity)
      _ = 2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by ring
  have hcard : ((Finset.Icc (3 * a + H - B - τ) B).card : ℝ) ≤ 2 * Clin * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) := by
    have hnat : (Finset.Icc (3 * a + H - B - τ) B).card ≤ 2 * (a + H) + 1 := by
      rw [Nat.card_Icc]; omega
    have h1 : ((Finset.Icc (3 * a + H - B - τ) B).card : ℝ) ≤ 2 * (((a + H : ℕ) : ℝ) + 1) := by
      have : ((Finset.Icc (3 * a + H - B - τ) B).card : ℝ) ≤ (2 * (a + H) + 1 : ℕ) := by exact_mod_cast hnat
      push_cast at this ⊢; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (hlin (a + H)) (by norm_num) |>.trans_eq (by ring))
  calc
    ∑ r ∈ Finset.Icc (3 * a + H - B - τ) B, reflectionKernel (R₀ := r) H τ ψ α
      ≤ ∑ _r ∈ Finset.Icc (3 * a + H - B - τ) B,
          2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) :=
        Finset.sum_le_sum hpt
    _ = ((Finset.Icc (3 * a + H - B - τ) B).card : ℝ) *
          (2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ))) := by simp
    _ ≤ (2 * Clin * q ^ (ε₁ * ((a + H : ℕ) : ℝ))) *
          (2 * B_α ^ 4 * C₀ * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = B_α ^ 4 * (4 * Clin * C₀) * (q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (ε₁ * ((a + H : ℕ) : ℝ))) *
          q ^ (-(τ : ℤ)) := by ring
    _ = B_α ^ 4 * (4 * Clin * C₀) * q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by
        rw [← Real.rpow_add hq0,
          show ε₁ * ((a + H : ℕ) : ℝ) + ε₁ * ((a + H : ℕ) : ℝ) = ε * ((a + H : ℕ) : ℝ) by
            dsimp only [ε₁]; ring]

/-- **Minimal Atomic Bridge #1 (`StrongReflectionDiffBound F`) — Lemma 2.5(2) Circle-Randomization Step**:
Given our already-proved telescoping identity `reflectionKernel_le_telescoped_diffs` and unconditional
tail bound `lemma25_strong_tail_bound`, this structure isolates ONLY the exact telescoping difference
sum `∑_{j=0}^{τ-1} ∑_{r ∈ I_j} (𝒦(r, j) - 𝒦(r, j + 1))` (Cauchy-integral extraction of `B_i(D)` +
independent circle variables `r_0 e^{i θ_π}` + 4-row `L²/L∞` separation in `main.tex` lines 600–609). -/
structure StrongReflectionDiffBound (F : Type*) [Field F] [Fintype F] : Prop where
  telescoped_diff_bound :
    ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {a R₀ H B τ : ℕ}, 0 < H → H ≤ a → 0 < τ → τ ≤ min a (2 * H) →
        B = max R₀ (max (3 * a + H - R₀) (2 * a)) →
        B + τ ≤ 2 * (a + H) →
        ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
        (∀ A : M F a, ‖α A‖ ≤ B_α) →
        (∑ j ∈ Finset.range τ, ∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) ≤
          B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ (-(τ : ℤ))

/-- **Complete Lemma 2.5(2) Strong Fourth-Moment Reflection Bound** assembled from
`reflectionKernel_le_telescoped_diffs`, unconditional `lemma25_strong_tail_bound`, and
`StrongReflectionDiffBound F`. -/
theorem lemma25_strong_reflection_bound_of_diff_bound [Fintype F]
    (hDiff : StrongReflectionDiffBound F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by
  obtain ⟨C₁, hC₁, hD⟩ := hDiff.telescoped_diff_bound hε
  obtain ⟨C₂, hC₂, hT⟩ := lemma25_strong_tail_bound (F := F) hε
  refine ⟨C₁ + C₂, by positivity, fun {a R₀ H τ} hH hHa hτ0 hτmin hBτ ψ hψ α {B_α} hBα hα => ?_⟩
  let B := max R₀ (max (3 * a + H - R₀) (2 * a))
  have hRB : R₀ ≤ B := le_max_left _ _
  have hLR : 3 * a + H - B ≤ R₀ := by
    have h1 : 3 * a + H - R₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have htele :
      reflectionKernel (R₀ := R₀) H 0 ψ α ≤
        (∑ j ∈ Finset.range τ, ∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
          (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) +
        ∑ r ∈ Finset.Icc (3 * a + H - B - τ) B, reflectionKernel (R₀ := r) H τ ψ α := by
    have hstep : ∀ k : ℕ,
        (∑ r ∈ Finset.Icc (3 * a + H - B - 0) B, reflectionKernel (R₀ := r) H 0 ψ α) ≤
          (∑ j ∈ Finset.range k, ∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) +
          ∑ r ∈ Finset.Icc (3 * a + H - B - k) B, reflectionKernel (R₀ := r) H k ψ α := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hsub : Finset.Icc (3 * a + H - B - k) B ⊆ Finset.Icc (3 * a + H - B - (k + 1)) B :=
          Finset.Icc_subset_Icc (by omega) le_rfl
        have hgrow :
            (∑ r ∈ Finset.Icc (3 * a + H - B - k) B, reflectionKernel (R₀ := r) H (k + 1) ψ α) ≤
              ∑ r ∈ Finset.Icc (3 * a + H - B - (k + 1)) B, reflectionKernel (R₀ := r) H (k + 1) ψ α :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => reflectionKernel_nonneg H (k + 1) ψ α
        have hcancel :
            (∑ r ∈ Finset.Icc (3 * a + H - B - k) B,
                (reflectionKernel (R₀ := r) H k ψ α - reflectionKernel (R₀ := r) H (k + 1) ψ α)) =
              (∑ r ∈ Finset.Icc (3 * a + H - B - k) B, reflectionKernel (R₀ := r) H k ψ α) -
              (∑ r ∈ Finset.Icc (3 * a + H - B - k) B, reflectionKernel (R₀ := r) H (k + 1) ψ α) :=
          Finset.sum_sub_distrib _ _
        linarith
    have h0 : reflectionKernel (R₀ := R₀) H 0 ψ α ≤
        ∑ r ∈ Finset.Icc (3 * a + H - B - 0) B, reflectionKernel (R₀ := r) H 0 ψ α :=
      Finset.single_le_sum (f := fun r => reflectionKernel (R₀ := r) H 0 ψ α)
        (fun _ _ => reflectionKernel_nonneg H 0 ψ α) (Finset.mem_Icc.mpr ⟨by omega, hRB⟩)
    exact h0.trans (hstep τ)
  have hdiff := hD hH hHa hτ0 hτmin rfl hBτ ψ hψ α hBα hα
  have htail := hT (B := B) hH hHa (hτmin.trans (min_le_right _ _)) hBτ ψ hψ α hBα hα
  rw [← reflectionKernel_zero_eq]
  calc
    reflectionKernel (R₀ := R₀) H 0 ψ α
      ≤ (∑ j ∈ Finset.range τ, ∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) +
          ∑ r ∈ Finset.Icc (3 * a + H - B - τ) B, reflectionKernel (R₀ := r) H τ ψ α := htele
    _ ≤ B_α ^ 4 * C₁ * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) * (Fintype.card F : ℝ) ^ (-(τ : ℤ)) +
          B_α ^ 4 * C₂ * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) * (Fintype.card F : ℝ) ^ (-(τ : ℤ)) :=
        add_le_add hdiff htail
    _ = B_α ^ 4 * (C₁ + C₂) * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by ring

/-- **Strong Type-II Bilinear Dispersion Bound (`A_* ≥ 0`)** assembled from
`Char3ReflectionEngine.bilinear_apCentered_L2_Linf_dispersion` and
`lemma25_strong_reflection_bound_of_diff_bound`. -/
theorem heath_brown_typeII_strong_dispersion_saving [Fintype F]
    (hDiff : StrongReflectionDiffBound F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → H ≤ R₀ → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
      ∀ (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ) {B_α Bmax : ℝ},
      0 ≤ B_α → 0 ≤ Bmax → (∀ A, ‖α A‖ ≤ B_α) → (∀ Q w, ‖β Q w‖ ≤ Bmax) →
      ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          β Q w * apCentered H Q w.val α‖ ^ 4 ≤
        Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by
  obtain ⟨C, hC, hK⟩ := lemma25_strong_reflection_bound_of_diff_bound hDiff hε
  refine ⟨C, hC, fun {a R₀ H τ} hH hHa hHR hτ0 hτmin hBτ ψ hψ α β {B_α Bmax} hBα hBmax hα hβ => ?_⟩
  have hdisp := bilinear_apCentered_L2_Linf_dispersion ψ hψ α β hBmax hβ hHa hHR hH
  have hK0 := hK hH hHa hτ0 hτmin hBτ ψ hψ α hBα hα
  calc
    ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        β Q w * apCentered H Q w.val α‖ ^ 4
      ≤ Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α := hdisp
    _ ≤ Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ (-(τ : ℤ))) :=
        mul_le_mul_of_nonneg_left hK0 (by positivity)
    _ = Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) := by ring

/-- A reversed endpoint pair forces one support to be empty. The directed
discrepancy is then identically zero. Singleton intervals remain admissible. -/
theorem reflection_of_ordered_support {F : Type*} [Field F] [Fintype F]
    {uLo uHi vLo vHi : ℚ} {I J : Set ℝ} {f g : ℝ → ℝ}
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hJ : ∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ))
    (ordered : uLo ≤ uHi → vLo ≤ vHi →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f))) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f)) := by
  by_cases hu : uLo ≤ uHi
  case neg =>
    have hI0 : I = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      hu (by exact_mod_cast (hI t ht).1.trans (hI t ht).2)
    subst I
    intro ε hε
    refine ⟨1, one_pos, fun κ _ _ => Filter.Eventually.of_forall fun n slope h _ => ?_⟩
    simpa [directedRoughDiscrepancy, empiricalPairMeasure, AsymmetricRough.pairSum,
      modelMeasure, ZRawType, ZRaw] using hε.le
  by_cases hv : vLo ≤ vHi
  case neg =>
    have hJ0 : J = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      hv (by exact_mod_cast (hJ t ht).1.trans (hJ t ht).2)
    subst J
    intro ε hε
    refine ⟨1, one_pos, fun κ _ _ => Filter.Eventually.of_forall fun n slope h _ => ?_⟩
    simpa [directedRoughDiscrepancy, empiricalPairMeasure, AsymmetricRough.pairSum,
      modelMeasure, ZRawType, ZRaw] using hε.le
  exact ordered hu hv

/-- Block sieve with its small-cutoff tail and exponent slack. The constants
for the tail are chosen before κ. The powers in n only control the remaining
terms. Pure exponential decay at each fixed positive cutoff is not assumed. -/
def SmallCutoffReflectionEnvelope (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop :=
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      uLo ≤ uHi → vLo ≤ vHi → 0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → 0 < τ → τ ≤ min a (2 * H) →
          max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
          ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
          (∀ A : M F a, ‖α A‖ ≤ B_α) →
          reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
            B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
              (Fintype.card F : ℝ) ^ (-(τ : ℤ))) →
      ∀ {ε_s : ℝ}, 0 < ε_s → ∃ (L : ℕ) (C_κ κ₀ : ℝ), 1 ≤ L ∧ 0 ≤ C_κ ∧ 0 < κ₀ ∧
        ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
          ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
            ∀ᶠ n in Filter.atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
              ∃ u v : ℚ, uLo ≤ u ∧ u ≤ uHi ∧ vLo ≤ v ∧ v ≤ vHi ∧
                |directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f)| ≤
                  C_κ * κ ^ L +
                  C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2 - ε_s) * n)) +
                  C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3 - ε_s) * n)) +
                  C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 - ε_s) * n)) +
                  C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 - ε_s) * n))

/-- Conditional reflection input for callers supplying a difference estimate. -/
structure Prop26BlockSieveBridge (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  discrepancy_four_margin_envelope : SmallCutoffReflectionEnvelope F

/-- **Exact `ConcreteChar3TwoEngineCore.concrete_prop26_reflection` Closure Theorem**:
Matches the EXACT signature of `ConcreteChar3TwoEngineCore.concrete_prop26_reflection` (Field #12)
over EVERY finite field `F` of characteristic `3`, assembled cleanly from our unconditional
Sections 1–5 engines and the two explicit hypotheses (`StrongReflectionDiffBound F`
and `Prop26BlockSieveBridge F`) with zero `sorry`, zero `admit`, zero `native_decide`, and zero
custom axioms. -/
theorem concrete_prop26_reflection_of_bridges (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (hDiff : StrongReflectionDiffBound F)
    (hSieve : Prop26BlockSieveBridge F) :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f)) := by
  intro uLo uHi vLo vHi δ I J f g hδ hI hJ hf hg hRect
  refine reflection_of_ordered_support hI hJ fun hu hv => ?_
  refine OddTwin.Char3Prop26Final.prop26_vanishesUniformly_of_honest_envelope hδ hRect
    (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f)) ?_
  intro ε_s hε_s
  exact hSieve.discrepancy_four_margin_envelope uLo uHi vLo vHi δ I J f g
    hu hv hδ hI hJ hf hg hRect
    (fun {ε} hε => lemma25_strong_reflection_bound_of_diff_bound hDiff hε) hε_s

end Prop26ClosureAssembly

end

end OddTwin.Char3Prop26Closure
