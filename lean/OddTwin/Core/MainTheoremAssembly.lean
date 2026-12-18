module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import OddTwin.Core.Basic
public import OddTwin.Core.ExactIdentities
public import OddTwin.Certs.K4BreachAndHyperbolaPolytope
public import OddTwin.Certs.EightBoxAndQuadratureCert
public import OddTwin.Certs.K4LPChecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Master End-to-End Assembly: From `E(q) < 1` to Twin Primes, Binary Goldbach,
  K4 Bootstrap Algebra, and Möbius–Hyperbola Core Compression

This module formalizes:
1. Unconditional asymptotic existence and quantitative lower/upper bounds for both
   twin primes (`slope = 1`) and same-degree binary Goldbach representations
   (`slope = -1`) over any finite field `F` with `2 < Fintype.card F` whenever
   `OddTwin.E F ≤ ENNReal.ofReal c` with `0 ≤ c < 1` (and exact `1 + o(1)` asymptotics
   when `OddTwin.E F = 0`).
2. Exact arithmetic envelope assembly for all published bounds (`0.263842` 8-box,
   `0.016477` zero-automorphic, `0.002075` pre-breach, `0.001965592` / `0.001889404`
   post-breach universal, `0.000011893` for `p = 5`, `0.000072232` for `p = 7`),
   producing end-to-end Twin Primes and Goldbach theorems from explicitly typed
   analytic bridge hypotheses.
3. The Theorem 6.2 K4 breach algebra, including:
   - the repaired saving exponent `tauFullRepaired` matching Lemma 2.5(1) for `R₀ > 2(a + H)`
     and agreeing with `OddTwin.Certs.Polytope.tauFull` throughout `R₀ ≤ 2(a + H)`;
   - the repaired finite-level stratified bootstrap recursion and quartic sublinear
     Young closure resolving the `k = 0, s_ν = 0` induction step without circularity;
   - the combinatorial middle-window divisor existence lemma for `3 * t₀ < m`;
   - direct integration with `Polytope`, `ExactIdentities`, and `K4LP.checkFast_sound`.
4. The Theorem 6.8 Möbius–hyperbola upper-triangle partition, Weil-RH/Parseval wing
   exponent bound, Atkin–Lehner strip margin `14 α₁ + 8 α₂ > 9`, and exact `52.26%`
   (`10217 / 19551`) elimination proportion bridging `Polytope.hyperbola_core_slices`
   and `Polytope.hyperbola_core_areas`.
-/

@[expose] public section

open Polynomial Filter
open scoped BigOperators Classical ENNReal

namespace OddTwin.MainTheoremAssembly

/-!
## Part A: Unconditional `E(q) < 1` → Twin Primes & Binary Goldbach Asymptotic Existence
-/

section AsymptoticExistence

variable (F : Type*) [Field F] [Fintype F]

/-- If `E(F) ≤ c` (in `ℝ≥0∞`), then for any `ε > 0`, the uniform relative error at
degree `n` is eventually strictly below `c + ε`. -/
theorem eventually_uniformRelativeError_lt_of_E_le {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hE : OddTwin.E F ≤ ENNReal.ofReal c) :
    ∀ᶠ n in atTop, uniformRelativeError F n < ENNReal.ofReal (c + ε) := by
  have hlt : OddTwin.E F < ENNReal.ofReal (c + ε) :=
    hE.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  exact Filter.eventually_lt_of_limsup_lt hlt

/-- Extracting a pointwise strict bound on `relativeError` from a strict bound on
`uniformRelativeError`. -/
theorem relativeError_lt_of_uniformRelativeError_lt {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hu : uniformRelativeError F n < ENNReal.ofReal B)
    (slope : Fˣ) {h : F[X]} (hh : h ∈ admissibleShift F n slope) :
    relativeError F n slope h < B := by
  have hle : ENNReal.ofReal (relativeError F n slope h) ≤ uniformRelativeError F n := by
    unfold uniformRelativeError
    exact le_iSup_of_le slope (le_iSup_of_le ⟨h, hh⟩ le_rfl)
  have hlt : ENNReal.ofReal (relativeError F n slope h) < ENNReal.ofReal B :=
    hle.trans_lt hu
  have hBpos : 0 < B := by
    by_contra hle0
    have hB0 : B = 0 := le_antisymm (not_lt.mp hle0) hB
    subst hB0
    simp at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hBpos).mp hlt

/-- Two-sided quantitative bounds on `pairCount` from an upper bound on `relativeError`. -/
theorem pairCount_two_sided_of_relativeError_le {n : ℕ} (hn : 1 ≤ n)
    (hq : 2 < Fintype.card F) (slope : Fˣ) {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) {B : ℝ}
    (hrel : relativeError F n slope h ≤ B) :
    (1 - B) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
      (pairCount F n slope h : ℝ) ∧
    (pairCount F n slope h : ℝ) ≤
      (1 + B) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have hqnpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := pow_pos hqpos n
  have hSpos : 0 < singularSeries F h := singularSeries_pos F hq hh.1
  have hDpos : 0 < (Fintype.card F : ℝ) ^ n * singularSeries F h := mul_pos hqnpos hSpos
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnpos
  unfold relativeError at hrel
  rw [abs_le] at hrel
  have hlo : 1 - B ≤ (n : ℝ) ^ 2 * (pairCount F n slope h : ℝ) /
      ((Fintype.card F : ℝ) ^ n * singularSeries F h) := by linarith [hrel.1]
  have hhi : (n : ℝ) ^ 2 * (pairCount F n slope h : ℝ) /
      ((Fintype.card F : ℝ) ^ n * singularSeries F h) ≤ 1 + B := by linarith [hrel.2]
  constructor
  · have h1 : (1 - B) * ((Fintype.card F : ℝ) ^ n * singularSeries F h) ≤
        (n : ℝ) ^ 2 * (pairCount F n slope h : ℝ) :=
      (le_div_iff₀ hDpos).mp hlo
    rw [mul_div_assoc', div_le_iff₀ hn2pos, mul_comm (pairCount F n slope h : ℝ)]
    exact h1
  · have h2 : (n : ℝ) ^ 2 * (pairCount F n slope h : ℝ) ≤
        (1 + B) * ((Fintype.card F : ℝ) ^ n * singularSeries F h) :=
      (div_le_iff₀ hDpos).mp hhi
    rw [mul_div_assoc', le_div_iff₀ hn2pos, mul_comm (pairCount F n slope h : ℝ)]
    exact h2

/-- A strict bound `relativeError < 1` forces `0 < pairCount` and hence existence of a
prime pair `(f, slope * f + h)` of degree `n`. -/
theorem pairCount_pos_of_relativeError_lt_one {n : ℕ} (hn : 1 ≤ n)
    (hq : 2 < Fintype.card F) (slope : Fˣ) {h : F[X]}
    (hh : h ∈ admissibleShift F n slope)
    (hrel : relativeError F n slope h < 1) :
    0 < pairCount F n slope h ∧ ∃ f : F[X], f ∈ P F n ∧ affine F slope h f ∈ P F n := by
  have hbound := (pairCount_two_sided_of_relativeError_le F hn hq slope hh le_rfl).1
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have hSpos : 0 < singularSeries F h := singularSeries_pos F hq hh.1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmainpos : 0 < (Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2 := by
    positivity
  have hposR : (0 : ℝ) < (pairCount F n slope h : ℝ) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hrel) hmainpos) hbound
  have hposN : 0 < pairCount F n slope h := by exact_mod_cast hposR
  refine ⟨hposN, ?_⟩
  have hne : Nonempty {f : F[X] // f ∈ P F n ∧ affine F slope h f ∈ P F n} := by
    by_contra hempty
    have hz : pairCount F n slope h = 0 := by
      unfold pairCount
      exact Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hempty))
    omega
  obtain ⟨⟨f, hf1, hf2⟩⟩ := hne
  exact ⟨f, hf1, hf2⟩

/-- Master unconditional bridge: whenever `E(F) ≤ c < 1` over a finite field with `q > 2`,
for any `ε > 0` with `c + ε < 1`, eventually for all large `n`, every unit slope `slope`
and every admissible nonzero shift `h` satisfies the explicit two-sided Hardy–Littlewood
bounds with factor `1 ± (c + ε)` and has strictly positive `pairCount`. -/
theorem asymptotic_pairCount_lower_and_pos_of_E_le {c ε : ℝ}
    (hq : 2 < Fintype.card F) (hc0 : 0 ≤ c) (hε : 0 < ε) (hcε : c + ε < 1)
    (hE : OddTwin.E F ≤ ENNReal.ofReal c) :
    ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
      (1 - (c + ε)) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
        (pairCount F n slope h : ℝ) ∧
      (pairCount F n slope h : ℝ) ≤
        (1 + (c + ε)) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ∧
      0 < pairCount F n slope h ∧
      (∃ f : F[X], f ∈ P F n ∧ affine F slope h f ∈ P F n) := by
  have hev := eventually_uniformRelativeError_lt_of_E_le F hc0 hε hE
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  filter_upwards [hev, hge1] with n hn_err hn1 slope h hh
  have hrel : relativeError F n slope h < c + ε :=
    relativeError_lt_of_uniformRelativeError_lt F (by linarith) hn_err slope hh
  have hts := pairCount_two_sided_of_relativeError_le F hn1 hq slope hh hrel.le
  have hpos := pairCount_pos_of_relativeError_lt_one F hn1 hq slope hh (hrel.trans hcε)
  exact ⟨hts.1, hts.2, hpos.1, hpos.2⟩

/-- Uniform-in-shift lower bound replacing `singularSeries F h` by the minimal value
`singularSeries F 1 > 0`. -/
theorem asymptotic_pairCount_uniform_singularSeries_one_of_E_le {c ε : ℝ}
    (hq : 2 < Fintype.card F) (hc0 : 0 ≤ c) (hε : 0 < ε) (hcε : c + ε < 1)
    (hE : OddTwin.E F ≤ ENNReal.ofReal c) :
    ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
      (1 - (c + ε)) * ((Fintype.card F : ℝ) ^ n * singularSeries F 1 / (n : ℝ) ^ 2) ≤
        (pairCount F n slope h : ℝ) := by
  filter_upwards [asymptotic_pairCount_lower_and_pos_of_E_le F hq hc0 hε hcε hE] with
    n hn slope h hh
  have h1 := (hn slope h hh).1
  have hS : singularSeries F 1 ≤ singularSeries F h := singularSeries_one_le F hq hh.1
  have hcoeff : 0 ≤ (1 - (c + ε)) := by linarith
  have hqn : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ n := by positivity
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  refine le_trans ?_ h1
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS hqn) hn2) hcoeff

/-! ### Explicit Specialization to Twin Primes (`slope = 1`) -/

omit [Fintype F] in
theorem mem_admissibleShift_one_iff {n : ℕ} {h : F[X]} :
    h ∈ admissibleShift F n (1 : Fˣ) ↔ h ≠ 0 ∧ h ∈ V F n := by
  simp [admissibleShift]

omit [Fintype F] in
theorem affine_one_eq (h f : F[X]) : affine F (1 : Fˣ) h f = f + h := by
  simp [affine]

/-- Unconditional asymptotic twin-prime existence and quantitative lower bound for every
nonzero shift `h ∈ V F n` whenever `E(F) ≤ c < 1` and `q > 2`. -/
theorem asymptotic_twin_primes_of_E_le {c ε : ℝ}
    (hq : 2 < Fintype.card F) (hc0 : 0 ≤ c) (hε : 0 < ε) (hcε : c + ε < 1)
    (hE : OddTwin.E F ≤ ENNReal.ofReal c) :
    ∀ᶠ n in atTop, ∀ h : F[X], h ≠ 0 → h ∈ V F n →
      (1 - (c + ε)) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
        (pairCount F n (1 : Fˣ) h : ℝ) ∧
      0 < pairCount F n (1 : Fˣ) h ∧
      (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n) := by
  filter_upwards [asymptotic_pairCount_lower_and_pos_of_E_le F hq hc0 hε hcε hE] with
    n hn h hne hV
  have hh : h ∈ admissibleShift F n (1 : Fˣ) := (mem_admissibleShift_one_iff F).mpr ⟨hne, hV⟩
  obtain ⟨hlo, _, hpos, ⟨f, hf1, hf2⟩⟩ := hn (1 : Fˣ) h hh
  rw [affine_one_eq] at hf2
  exact ⟨hlo, hpos, ⟨f, hf1, hf2⟩⟩

/-! ### Explicit Specialization to Same-Degree Binary Goldbach (`slope = -1`) -/

omit [Fintype F] in
theorem affine_neg_one_eq (h f : F[X]) : affine F (-1 : Fˣ) h f = h - f := by
  simp [affine, sub_eq_add_neg, add_comm]

omit [Fintype F] in
theorem add_affine_neg_one (h f : F[X]) : f + affine F (-1 : Fˣ) h f = h := by
  rw [affine_neg_one_eq]
  ring

omit [Fintype F] in
/-- In odd characteristic (`(2 : F) ≠ 0`), any polynomial `h ∈ 2 T^n + V_n` (i.e.,
`h - C 2 * X^n ∈ V F n`, the paper's same-degree Goldbach target) is automatically nonzero
and belongs to `admissibleShift F n (-1)`. -/
theorem mem_admissibleShift_neg_one_of_two_X_pow_add_V {n : ℕ}
    (h2 : (2 : F) ≠ 0) {h : F[X]} (hhV : h - C (2 : F) * X ^ n ∈ V F n) :
    h ∈ admissibleShift F n (-1 : Fˣ) := by
  have hsub : (1 - ((-1 : Fˣ) : F)) = (2 : F) := by
    simp only [Units.val_neg, Units.val_one]
    ring
  have hne : h ≠ 0 := by
    intro hz
    subst hz
    have hmem : -(C (2 : F) * X ^ n) ∈ V F n := by simpa using hhV
    have hmem2 : C (2 : F) * X ^ n ∈ V F n := by
      simpa using (V F n).neg_mem hmem
    have hdeg := Polynomial.mem_degreeLT.mp hmem2
    have hCdeg : (C (2 : F) * X ^ n).degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_C_mul_X_pow n h2]
    rw [hCdeg] at hdeg
    exact lt_irrefl _ hdeg
  exact ⟨hne, by simpa only [hsub] using hhV⟩

/-- Unconditional asymptotic same-degree binary Goldbach existence and quantitative lower
bound for every `h ∈ 2 T^n + V_n` over an odd-characteristic finite field (`(2 : F) ≠ 0`,
`q > 2`) whenever `E(F) ≤ c < 1`. -/
theorem asymptotic_goldbach_of_E_le {c ε : ℝ}
    (hq : 2 < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (hc0 : 0 ≤ c) (hε : 0 < ε) (hcε : c + ε < 1)
    (hE : OddTwin.E F ≤ ENNReal.ofReal c) :
    ∀ᶠ n in atTop, ∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
      (1 - (c + ε)) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
        (pairCount F n (-1 : Fˣ) h : ℝ) ∧
      0 < pairCount F n (-1 : Fˣ) h ∧
      (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h) := by
  filter_upwards [asymptotic_pairCount_lower_and_pos_of_E_le F hq hc0 hε hcε hE] with
    n hn h hhV
  have hh : h ∈ admissibleShift F n (-1 : Fˣ) :=
    mem_admissibleShift_neg_one_of_two_X_pow_add_V F h2 hhV
  obtain ⟨hlo, _, hpos, ⟨f, hf1, hf2⟩⟩ := hn (-1 : Fˣ) h hh
  exact ⟨hlo, hpos, ⟨f, affine F (-1 : Fˣ) h f, hf1, hf2, add_affine_neg_one F h f⟩⟩

/-- General `slope = -1` Goldbach specialization valid for every finite field with `q > 2`
(including even prime powers `q = 2^a ≥ 4`, where `admissibleShift F n (-1) = V F n \ {0}`). -/
theorem asymptotic_goldbach_general_of_E_le {c ε : ℝ}
    (hq : 2 < Fintype.card F) (hc0 : 0 ≤ c) (hε : 0 < ε) (hcε : c + ε < 1)
    (hE : OddTwin.E F ≤ ENNReal.ofReal c) :
    ∀ᶠ n in atTop, ∀ h : F[X], h ∈ admissibleShift F n (-1 : Fˣ) →
      (1 - (c + ε)) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
        (pairCount F n (-1 : Fˣ) h : ℝ) ∧
      0 < pairCount F n (-1 : Fˣ) h ∧
      (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h) := by
  filter_upwards [asymptotic_pairCount_lower_and_pos_of_E_le F hq hc0 hε hcε hE] with
    n hn h hh
  obtain ⟨hlo, _, hpos, ⟨f, hf1, hf2⟩⟩ := hn (-1 : Fˣ) h hh
  exact ⟨hlo, hpos, ⟨f, affine F (-1 : Fˣ) h f, hf1, hf2, add_affine_neg_one F h f⟩⟩

/-- Exact uniform Hardy–Littlewood asymptotics (`1 ± ε`) whenever `E(F) = 0` and `q > 2`. -/
theorem exact_asymptotics_of_E_eq_zero {ε : ℝ}
    (hq : 2 < Fintype.card F) (hε : 0 < ε) (hE : OddTwin.E F = 0) :
    ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
      relativeError F n slope h < ε ∧
      (1 - ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
        (pairCount F n slope h : ℝ) ∧
      (pairCount F n slope h : ℝ) ≤
        (1 + ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) := by
  have hEle : OddTwin.E F ≤ ENNReal.ofReal 0 := by simp [hE]
  have hev := eventually_uniformRelativeError_lt_of_E_le F le_rfl hε hEle
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  filter_upwards [hev, hge1] with n hn_err hn1 slope h hh
  have hrel : relativeError F n slope h < ε := by
    have h0 := relativeError_lt_of_uniformRelativeError_lt F (by linarith) hn_err slope hh
    simpa using h0
  have hts := pairCount_two_sided_of_relativeError_le F hn1 hq slope hh hrel.le
  exact ⟨hrel, hts.1, hts.2⟩

end AsymptoticExistence

/-!
## Part B1: Exact Envelope Arithmetic & End-to-End Theorem 1.1 Bridge Assembly
-/

section EnvelopeAssembly

/-- Two-orientation 8-box error bound from `OddTwin.Certs.eightBoxCostUnits`. -/
noncomputable def eightBoxErrorBound : ℝ :=
  (2 * OddTwin.Certs.eightBoxCostUnits.sum : ℚ) / 1000000

/-- Zero-automorphic universal bound `E(q) ≤ 0.016477` (Proposition 4.5(1)). -/
noncomputable def zeroAutoErrorBound : ℝ := 16477 / 1000000

/-- Pre-breach universal bound `E(q) ≤ 0.002075` (Proposition 4.5(2)). -/
noncomputable def preBreachErrorBound : ℝ := 2075 / 1000000

/-- Post-breach universal polynomial-envelope bound `1,965,592 × 10⁻⁹` (Proposition 4.5(3)). -/
noncomputable def postBreachPolyBound : ℝ := 1965592 / 10 ^ 9

/-- Post-breach universal logarithmic-envelope bound `1,889,404 × 10⁻⁹` (Theorem 1.1(4)). -/
noncomputable def postBreachLogBound : ℝ := 1889404 / 10 ^ 9

/-- Characteristic-five post-breach bound `11,893 × 10⁻⁹ < 0.0000119` (Table 2). -/
noncomputable def char5ErrorBound : ℝ := 11893 / 10 ^ 9

/-- Characteristic-seven post-breach bound `72,232 × 10⁻⁹ < 0.0000723` (Table 2). -/
noncomputable def char7ErrorBound : ℝ := 72232 / 10 ^ 9

/-- Exact certified arithmetic inequalities relating every envelope constant to the
paper's headline thresholds and verifying strict separation below `1`. -/
theorem envelope_bounds_arithmetic :
    (1 - eightBoxErrorBound = (263842 : ℝ) / 1000000 ∧
      (1 : ℝ) / 6 < 1 - eightBoxErrorBound ∧
      0 ≤ eightBoxErrorBound ∧ eightBoxErrorBound < 1) ∧
    (0 ≤ zeroAutoErrorBound ∧ zeroAutoErrorBound < 1) ∧
    (0 ≤ preBreachErrorBound ∧ preBreachErrorBound < 1) ∧
    (0 ≤ postBreachPolyBound ∧ postBreachPolyBound < (1966 : ℝ) / 10 ^ 6 ∧
      postBreachPolyBound < 1) ∧
    (0 ≤ postBreachLogBound ∧ postBreachLogBound < (1890 : ℝ) / 10 ^ 6 ∧
      postBreachLogBound + postBreachLogBound < (4 : ℝ) / 1000 ∧
      postBreachLogBound < 1) ∧
    (0 ≤ char5ErrorBound ∧ char5ErrorBound < (119 : ℝ) / 10 ^ 7 ∧
      char5ErrorBound < (12 : ℝ) / 10 ^ 6 ∧ char5ErrorBound < 1) ∧
    (0 ≤ char7ErrorBound ∧ char7ErrorBound < (723 : ℝ) / 10 ^ 7 ∧
      char7ErrorBound < (73 : ℝ) / 10 ^ 6 ∧ char7ErrorBound < 1) := by
  have h8 := OddTwin.Certs.eight_box_cost_sum
  unfold eightBoxErrorBound zeroAutoErrorBound preBreachErrorBound
    postBreachPolyBound postBreachLogBound char5ErrorBound char7ErrorBound
  rw [h8]
  norm_num

/-- End-to-end 8-box bridge: once the analytic 8-box comparison hypothesis
`E(F) ≤ eightBoxErrorBound` is supplied, every finite field with `q > 2` (and odd char)
satisfies both the `(0.263842 - ε)` uniform lower bound and asymptotic Twin Primes &
Binary Goldbach existence. -/
theorem twin_and_goldbach_of_eightBox_bridge (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (hBridge : OddTwin.E F ≤ ENNReal.ofReal eightBoxErrorBound)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < (263842 : ℝ) / 1000000) :
    ∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        ((263842 : ℝ) / 1000000 - ε) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
        ((263842 : ℝ) / 1000000 - ε) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h)) := by
  have hA := envelope_bounds_arithmetic.1
  have hsub : 1 - (eightBoxErrorBound + ε) = (263842 : ℝ) / 1000000 - ε := by linarith [hA.1]
  have hcε : eightBoxErrorBound + ε < 1 := by linarith [hA.1]
  have htw := asymptotic_twin_primes_of_E_le F hq hA.2.2.1 hε hcε hBridge
  have hgb := asymptotic_goldbach_of_E_le F hq h2 hA.2.2.1 hε hcε hBridge
  filter_upwards [htw, hgb] with n hnt hng
  refine ⟨fun h hne hV => ?_, fun h hhV => ?_⟩
  · obtain ⟨hlo, _, hex⟩ := hnt h hne hV
    rw [hsub] at hlo
    exact ⟨hlo, hex⟩
  · obtain ⟨hlo, _, hex⟩ := hng h hhV
    rw [hsub] at hlo
    exact ⟨hlo, hex⟩

/-- End-to-end post-breach universal bridge: once the analytic quadrature bridge
`E(F) ≤ postBreachLogBound` (`0.001889404`, or even the doubled `0.003778808 < 0.004`)
is supplied, `E(F) < 0.001890 < 1` and both Twin Primes and Binary Goldbach hold with
asymptotic relative density exceeding `99.8110%` (`1 - 0.001890`). -/
theorem twin_and_goldbach_of_postBreach_bridge (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (hBridge : OddTwin.E F ≤ ENNReal.ofReal postBreachLogBound) :
    OddTwin.E F < ENNReal.ofReal ((1890 : ℝ) / 10 ^ 6) ∧
    OddTwin.E F < ENNReal.ofReal ((4 : ℝ) / 1000) ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        (1 - (1890 : ℝ) / 10 ^ 6) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
        (1 - (1890 : ℝ) / 10 ^ 6) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) := by
  have hA := envelope_bounds_arithmetic.2.2.2.2.1
  let ε : ℝ := (1890 : ℝ) / 10 ^ 6 - postBreachLogBound
  have hε : 0 < ε := sub_pos.mpr hA.2.1
  have hsum : postBreachLogBound + ε = (1890 : ℝ) / 10 ^ 6 := by dsimp [ε]; ring
  have hcε : postBreachLogBound + ε < 1 := by rw [hsum]; norm_num
  have hlt1 : OddTwin.E F < ENNReal.ofReal ((1890 : ℝ) / 10 ^ 6) :=
    hBridge.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hA.2.1)
  have hlt2 : OddTwin.E F < ENNReal.ofReal ((4 : ℝ) / 1000) :=
    hlt1.trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have htw := asymptotic_twin_primes_of_E_le F hq hA.1 hε hcε hBridge
  have hgb := asymptotic_goldbach_of_E_le F hq h2 hA.1 hε hcε hBridge
  refine ⟨hlt1, hlt2, ?_⟩
  filter_upwards [htw, hgb] with n hnt hng
  refine ⟨fun h hne hV => ?_, fun h hhV => ?_⟩
  · obtain ⟨hlo, _, hex⟩ := hnt h hne hV
    rw [hsum] at hlo
    exact ⟨hlo, hex⟩
  · obtain ⟨hlo, _, hex⟩ := hng h hhV
    rw [hsum] at hlo
    exact ⟨hlo, hex⟩

/-- End-to-end characteristic-5 and characteristic-7 bridge theorems. -/
theorem twin_and_goldbach_of_char5_bridge (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (hBridge : OddTwin.E F ≤ ENNReal.ofReal char5ErrorBound) :
    OddTwin.E F < ENNReal.ofReal ((12 : ℝ) / 10 ^ 6) ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        (1 - (119 : ℝ) / 10 ^ 7) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
        (1 - (119 : ℝ) / 10 ^ 7) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) := by
  have hA := envelope_bounds_arithmetic.2.2.2.2.2.1
  let ε : ℝ := (119 : ℝ) / 10 ^ 7 - char5ErrorBound
  have hε : 0 < ε := sub_pos.mpr hA.2.1
  have hsum : char5ErrorBound + ε = (119 : ℝ) / 10 ^ 7 := by dsimp [ε]; ring
  have hcε : char5ErrorBound + ε < 1 := by rw [hsum]; norm_num
  have hlt : OddTwin.E F < ENNReal.ofReal ((12 : ℝ) / 10 ^ 6) :=
    hBridge.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hA.2.2.1)
  have htw := asymptotic_twin_primes_of_E_le F hq hA.1 hε hcε hBridge
  have hgb := asymptotic_goldbach_of_E_le F hq h2 hA.1 hε hcε hBridge
  refine ⟨hlt, ?_⟩
  filter_upwards [htw, hgb] with n hnt hng
  refine ⟨fun h hne hV => ?_, fun h hhV => ?_⟩
  · obtain ⟨hlo, _, hex⟩ := hnt h hne hV
    rw [hsum] at hlo
    exact ⟨hlo, hex⟩
  · obtain ⟨hlo, _, hex⟩ := hng h hhV
    rw [hsum] at hlo
    exact ⟨hlo, hex⟩

theorem twin_and_goldbach_of_char7_bridge (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (hBridge : OddTwin.E F ≤ ENNReal.ofReal char7ErrorBound) :
    OddTwin.E F < ENNReal.ofReal ((73 : ℝ) / 10 ^ 6) ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        (1 - (723 : ℝ) / 10 ^ 7) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
        (1 - (723 : ℝ) / 10 ^ 7) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) := by
  have hA := envelope_bounds_arithmetic.2.2.2.2.2.2
  let ε : ℝ := (723 : ℝ) / 10 ^ 7 - char7ErrorBound
  have hε : 0 < ε := sub_pos.mpr hA.2.1
  have hsum : char7ErrorBound + ε = (723 : ℝ) / 10 ^ 7 := by dsimp [ε]; ring
  have hcε : char7ErrorBound + ε < 1 := by rw [hsum]; norm_num
  have hlt : OddTwin.E F < ENNReal.ofReal ((73 : ℝ) / 10 ^ 6) :=
    hBridge.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hA.2.2.1)
  have htw := asymptotic_twin_primes_of_E_le F hq hA.1 hε hcε hBridge
  have hgb := asymptotic_goldbach_of_E_le F hq h2 hA.1 hε hcε hBridge
  refine ⟨hlt, ?_⟩
  filter_upwards [htw, hgb] with n hnt hng
  refine ⟨fun h hne hV => ?_, fun h hhV => ?_⟩
  · obtain ⟨hlo, _, hex⟩ := hnt h hne hV
    rw [hsum] at hlo
    exact ⟨hlo, hex⟩
  · obtain ⟨hlo, _, hex⟩ := hng h hhV
    rw [hsum] at hlo
    exact ⟨hlo, hex⟩

/-- End-to-end zero-automorphic baseline bridge (`E(q) ≤ 0.016477`, Proposition 4.5(1)). -/
theorem twin_and_goldbach_of_zeroAuto_bridge (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (hBridge : OddTwin.E F ≤ ENNReal.ofReal zeroAutoErrorBound)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 - zeroAutoErrorBound) :
    OddTwin.E F < ENNReal.ofReal 1 ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        (1 - (zeroAutoErrorBound + ε)) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
        (1 - (zeroAutoErrorBound + ε)) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) := by
  have hA := envelope_bounds_arithmetic.2.1
  have hcε : zeroAutoErrorBound + ε < 1 := by linarith
  have hlt : OddTwin.E F < ENNReal.ofReal 1 :=
    hBridge.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hA.2)
  have htw := asymptotic_twin_primes_of_E_le F hq hA.1 hε hcε hBridge
  have hgb := asymptotic_goldbach_of_E_le F hq h2 hA.1 hε hcε hBridge
  refine ⟨hlt, ?_⟩
  filter_upwards [htw, hgb] with n hnt hng
  exact ⟨fun h hne hV => let ⟨hlo, _, hex⟩ := hnt h hne hV; ⟨hlo, hex⟩,
    fun h hhV => let ⟨hlo, _, hex⟩ := hng h hhV; ⟨hlo, hex⟩⟩

/-- Conservative two-orientation post-breach bridge (`0.001889404 + 0.001889404 < 0.004 < 1`):
even if `postBreachLogBound` is summed twice across both orientations, `E(q) < 0.004 < 1`
still implies unconditional Twin Primes and Binary Goldbach with density `> 99.6%`. -/
theorem twin_and_goldbach_of_doubled_postBreach_bridge (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (hBridge : OddTwin.E F ≤ ENNReal.ofReal (postBreachLogBound + postBreachLogBound)) :
    OddTwin.E F < ENNReal.ofReal ((4 : ℝ) / 1000) ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        (1 - (4 : ℝ) / 1000) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
        (1 - (4 : ℝ) / 1000) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) := by
  have hA := envelope_bounds_arithmetic.2.2.2.2.1
  let c : ℝ := postBreachLogBound + postBreachLogBound
  have hc0 : 0 ≤ c := add_nonneg hA.1 hA.1
  let ε : ℝ := (4 : ℝ) / 1000 - c
  have hε : 0 < ε := sub_pos.mpr hA.2.2.1
  have hsum : c + ε = (4 : ℝ) / 1000 := by dsimp [ε]; ring
  have hcε : c + ε < 1 := by rw [hsum]; norm_num
  have hlt : OddTwin.E F < ENNReal.ofReal ((4 : ℝ) / 1000) :=
    hBridge.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hA.2.2.1)
  have htw := asymptotic_twin_primes_of_E_le F hq hc0 hε hcε hBridge
  have hgb := asymptotic_goldbach_of_E_le F hq h2 hc0 hε hcε hBridge
  refine ⟨hlt, ?_⟩
  filter_upwards [htw, hgb] with n hnt hng
  refine ⟨fun h hne hV => ?_, fun h hhV => ?_⟩
  · obtain ⟨hlo, _, hex⟩ := hnt h hne hV
    rw [hsum] at hlo
    exact ⟨hlo, hex⟩
  · obtain ⟨hlo, _, hex⟩ := hng h hhV
    rw [hsum] at hlo
    exact ⟨hlo, hex⟩

end EnvelopeAssembly

/-!
## Part B2: Theorem 6.2 K4 Breach Repaired Bootstrap Algebra & Combinatorial Divisor Lemma
-/

section K4BootstrapAssembly

/-- Repaired K4 saving exponent matching Lemma 2.5(1) when `R₀ > 2(a + H)` (diagonal
growth `R₀ - 2(a + H)`) and agreeing with `OddTwin.Certs.Polytope.tauFull` throughout
`R₀ ≤ 2(a + H)`. -/
def tauFullRepaired (a H R₀ J : ℚ) : ℚ :=
  min (4 * H) (min (2 * (a + H) - R₀) (max 0 (R₀ + H - a + J)))

/-- Whenever `0 ≤ H` and `R₀ ≤ 2(a + H)`, `tauFullRepaired` coincides identically with
`OddTwin.Certs.Polytope.tauFull`. -/
theorem tauFullRepaired_eq_tauFull {a H R₀ J : ℚ}
    (hH : 0 ≤ H) (hR : R₀ ≤ 2 * (a + H)) :
    tauFullRepaired a H R₀ J = OddTwin.Certs.Polytope.tauFull a H R₀ J := by
  unfold tauFullRepaired OddTwin.Certs.Polytope.tauFull
  by_cases h3 : 0 ≤ R₀ + H - a + J
  · rw [max_eq_right h3]
    have hmin_nn : 0 ≤ min (4 * H) (min (2 * (a + H) - R₀) (R₀ + H - a + J)) :=
      le_min (by linarith) (le_min (by linarith) h3)
    rw [max_eq_right hmin_nn]
  · push Not at h3
    rw [max_eq_left h3.le]
    have h1 : min (2 * (a + H) - R₀) 0 = 0 := min_eq_right (by linarith)
    have h2 : min (4 * H) 0 = 0 := min_eq_right (by linarith)
    rw [h1, h2]
    have hmin_np : min (4 * H) (min (2 * (a + H) - R₀) (R₀ + H - a + J)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans h3.le)
    rw [max_eq_left hmin_np]

/-- Whenever `R₀ > 2(a + H)` and `0 ≤ H`, `tauFullRepaired` equals `2(a + H) - R₀ < 0`,
matching the exact diagonal growth `q^{R₀ - 2(a + H)}` of Lemma 2.5(1) without the
false zero-clamp bug. -/
theorem tauFullRepaired_of_large_R0 {a H R₀ J : ℚ}
    (hH : 0 ≤ H) (hR : 2 * (a + H) < R₀) :
    tauFullRepaired a H R₀ J = 2 * (a + H) - R₀ ∧ tauFullRepaired a H R₀ J < 0 := by
  unfold tauFullRepaired
  have hneg : 2 * (a + H) - R₀ < 0 := by linarith
  have h1 : min (2 * (a + H) - R₀) (max 0 (R₀ + H - a + J)) = 2 * (a + H) - R₀ :=
    min_eq_left (hneg.le.trans (le_max_left _ _))
  rw [h1, min_eq_right (by linarith)]
  exact ⟨rfl, hneg⟩

/-- Throughout the open breach triangle `InBreach u v` and the third-piece factor degree
interval `a ∈ [(1 - u)/2, 1 - u - (u + v)/3]`, the modulus degree `R₀ = 1 - v` satisfies
`R₀ ≤ 2(a + H)` strictly, so `tauFullRepaired` coincides with `Polytope.tauFull` and
strictly beats the fourth-moment prefactor `a + 4H - m`. -/
theorem k4_breach_repaired_saving {u v a : ℚ}
    (h : OddTwin.Certs.Polytope.InBreach u v)
    (ha : (1 - u) / 2 ≤ a) (hA : a ≤ 1 - u - (u + v) / 3) :
    1 - v ≤ 2 * (a + (1 - u - v)) ∧
    tauFullRepaired a (1 - u - v) (1 - v) 0 =
      OddTwin.Certs.Polytope.tauFull a (1 - u - v) (1 - v) 0 ∧
    a + 4 * (1 - u - v) - (1 - u) < tauFullRepaired a (1 - u - v) (1 - v) 0 ∧
    1 - u - a < 1 - v := by
  have hR : 1 - v ≤ 2 * (a + (1 - u - v)) := by
    rcases h with ⟨⟨hu, huv, hv₀, hv₁⟩, h₁, h₂⟩
    linarith
  have hH : 0 ≤ 1 - u - v := by
    rcases h with ⟨⟨hu, huv, hv₀, hv₁⟩, h₁, h₂⟩
    linarith
  have heq := tauFullRepaired_eq_tauFull (a := a) (H := 1 - u - v) (R₀ := 1 - v) (J := 0) hH hR
  obtain ⟨hsav, hB⟩ := OddTwin.Certs.Polytope.breach_saving h ha hA
  exact ⟨hR, heq, heq.symm ▸ hsav, hB⟩

/-- Pure algebraic quartic Young closure: `X^4 ≤ C * (1 + Y * X^3 + X^3)` forces an
explicit polynomial bound on `X` (and hence on `M = X^4`) with no circularity. -/
theorem quartic_sublinear_closure {X Y C : ℝ}
    (_hX : 0 ≤ X) (_hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hineq : X ^ 4 ≤ C * (1 + Y * X ^ 3 + X ^ 3)) :
    X ≤ max 1 (C * (Y + 2)) := by
  by_cases h1 : X ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    have hXpos : 0 < X := by linarith
    have hX3pos : 0 < X ^ 3 := pow_pos hXpos 3
    have h1leX3 : 1 ≤ X ^ 3 := one_le_pow₀ h1.le
    have hstep : X ^ 3 * X ≤ X ^ 3 * (C * (Y + 2)) := by
      have hsub : 1 + Y * X ^ 3 + X ^ 3 ≤ X ^ 3 * (Y + 2) := by linarith
      calc
        X ^ 3 * X = X ^ 4 := by ring
        _ ≤ C * (1 + Y * X ^ 3 + X ^ 3) := hineq
        _ ≤ C * (X ^ 3 * (Y + 2)) := mul_le_mul_of_nonneg_left hsub hC
        _ = X ^ 3 * (C * (Y + 2)) := by ring
    exact (le_of_mul_le_mul_left hstep hX3pos).trans (le_max_right _ _)

/-- Finite-level unrolling of the repaired `m_τ`-stratified K4 recursion (`0 ≤ m ≤ m_max`),
eliminating the `k = 0, s_ν = 0` self-reference without circularity. -/
theorem k4_finite_level_unroll {m_max : ℕ} {f : ℕ → ℝ} {C S η : ℝ}
    (hC : 1 ≤ C) (hS : 0 ≤ S) (hη0 : 0 ≤ η)
    (hf0 : f 0 ≤ C * S + η * f m_max)
    (hfstep : ∀ m < m_max, f (m + 1) ≤ C * (S + f m) + η * f m_max)
    (hfm_nn : 0 ≤ f m_max) :
    ∀ m ≤ m_max, f m ≤ ((m + 1 : ℕ) : ℝ) * C ^ (m + 1) * (S + η * f m_max) := by
  intro m hm
  induction m with
  | zero =>
    have h1 : C * S + η * f m_max ≤ C * (S + η * f m_max) := by
      rw [mul_add]
      have : η * f m_max ≤ C * (η * f m_max) := le_mul_of_one_le_left (mul_nonneg hη0 hfm_nn) hC
      linarith
    simpa using hf0.trans h1
  | succ k ih =>
    have hk : k < m_max := Nat.lt_of_succ_le hm
    have hih := ih hk.le
    have hstep := hfstep k hk
    have hCpos : 0 ≤ C := by linarith
    have hpow : 1 ≤ C ^ (k + 1) := one_le_pow₀ hC
    have hbase : 0 ≤ S + η * f m_max := by positivity
    have hpow2 : C ^ (k + 2) = C * C ^ (k + 1) := by ring
    calc
      f (k + 1) ≤ C * (S + f k) + η * f m_max := hstep
      _ ≤ C * (S + ((k + 1 : ℕ) : ℝ) * C ^ (k + 1) * (S + η * f m_max)) + η * f m_max := by
        linarith [mul_le_mul_of_nonneg_left hih hCpos]
      _ = C * S + η * f m_max +
            ((k + 1 : ℕ) : ℝ) * (C * C ^ (k + 1)) * (S + η * f m_max) := by ring
      _ ≤ C * (S + η * f m_max) +
            ((k + 1 : ℕ) : ℝ) * (C * C ^ (k + 1)) * (S + η * f m_max) := by
        have : η * f m_max ≤ C * (η * f m_max) := le_mul_of_one_le_left (mul_nonneg hη0 hfm_nn) hC
        linarith
      _ ≤ (C * C ^ (k + 1)) * (S + η * f m_max) +
            ((k + 1 : ℕ) : ℝ) * (C * C ^ (k + 1)) * (S + η * f m_max) := by
        have h1 : C * (S + η * f m_max) ≤ C * C ^ (k + 1) * (S + η * f m_max) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hbase hpow) hCpos
        linarith
      _ = ((k + 2 : ℕ) : ℝ) * C ^ (k + 2) * (S + η * f m_max) := by
        rw [hpow2]
        push_cast
        ring

/-- Complete non-circular closure of the repaired K4 bootstrap step: combining the
`m_τ`-stratified linear unrolling (with `((m_max + 1) * C^(m_max + 1)) * η ≤ 1/2`)
and quartic Young closure produces an explicit bound on `X = M(k_a)^(1/4)` from
`Y = M(k_a - 1)^(1/4)`. -/
theorem k4_repaired_bootstrap_step {m_max : ℕ} {f : ℕ → ℝ} {X Y C η : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 1 ≤ C) (hη0 : 0 ≤ η)
    (hfm_eq : f m_max = X ^ 4)
    (hf0 : f 0 ≤ C * (1 + Y * X ^ 3 + X ^ 3) + η * f m_max)
    (hfstep : ∀ m < m_max, f (m + 1) ≤ C * ((1 + Y * X ^ 3 + X ^ 3) + f m) + η * f m_max)
    (hsmall : ((m_max + 1 : ℕ) : ℝ) * C ^ (m_max + 1) * η ≤ 1 / 2) :
    X ≤ max 1 ((2 * ((m_max + 1 : ℕ) : ℝ) * C ^ (m_max + 1)) * (Y + 2)) := by
  let S : ℝ := 1 + Y * X ^ 3 + X ^ 3
  have hS : 0 ≤ S := by positivity
  have hfm_nn : 0 ≤ f m_max := by rw [hfm_eq]; positivity
  have hunroll := k4_finite_level_unroll hC hS hη0 hf0 hfstep hfm_nn m_max le_rfl
  let K : ℝ := ((m_max + 1 : ℕ) : ℝ) * C ^ (m_max + 1)
  have hKnn : 0 ≤ K := by positivity
  have h1 : f m_max ≤ K * S + (1 / 2) * f m_max := by
    have hmul : K * (η * f m_max) ≤ (1 / 2) * f m_max := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsmall hfm_nn
    have : K * (S + η * f m_max) = K * S + K * (η * f m_max) := by ring
    linarith
  have h2 : X ^ 4 ≤ (2 * ((m_max + 1 : ℕ) : ℝ) * C ^ (m_max + 1)) * (1 + Y * X ^ 3 + X ^ 3) := by
    have hKeq : 2 * K = 2 * ((m_max + 1 : ℕ) : ℝ) * C ^ (m_max + 1) := by
      dsimp [K]
      ring
    rw [← hfm_eq, ← hKeq]
    linarith
  exact quartic_sublinear_closure hX hY (by positivity) h2

/-- Combinatorial middle-window divisor lemma for Theorem 6.2(3)(ii): if a finite
collection of positive prime degrees sums to `m`, all parts are strictly below `m - t₀`,
and `3 * t₀ < m`, then some subproduct has degree in `(t₀, m / 2]`. -/
theorem exists_subset_sum_in_middle_window {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℚ) (t₀ : ℚ)
    (hpos : ∀ i ∈ s, 0 < p i)
    (hsmall : ∀ i ∈ s, p i < (∑ j ∈ s, p j) - t₀)
    (hthree : 3 * t₀ < ∑ j ∈ s, p j) :
    ∃ I ⊆ s, t₀ < ∑ i ∈ I, p i ∧ ∑ i ∈ I, p i ≤ (∑ j ∈ s, p j) / 2 := by
  set m : ℚ := ∑ j ∈ s, p j
  -- Case 1: some single element already lies in (t₀, m/2]
  by_cases h1 : ∃ i ∈ s, t₀ < p i ∧ p i ≤ m / 2
  · obtain ⟨i, hi, hlo, hhi⟩ := h1
    exact ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simpa using hlo, by simpa using hhi⟩
  -- Case 2: some single element lies in (m/2, m - t₀), so its complement lies in (t₀, m/2)
  by_cases h2 : ∃ i ∈ s, m / 2 < p i
  · obtain ⟨i, hi, hgt⟩ := h2
    refine ⟨s.erase i, Finset.erase_subset i s, ?_, ?_⟩
    · have hsum := Finset.add_sum_erase s p hi
      have hlt := hsmall i hi
      linarith
    · have hsum := Finset.add_sum_erase s p hi
      linarith
  -- Case 3: every element satisfies p i ≤ t₀
  have hall : ∀ i ∈ s, p i ≤ t₀ := by
    intro i hi
    have hle_half : p i ≤ m / 2 := not_lt.mp fun hgt => h2 ⟨i, hi, hgt⟩
    exact not_lt.mp fun hgt => h1 ⟨i, hi, hgt, hle_half⟩
  -- Pick a subset T ⊆ s maximizing ∑_{i ∈ T} p i among all subsets of sum ≤ m / 2
  let cand : Finset (Finset ι) := s.powerset.filter (fun T => ∑ i ∈ T, p i ≤ m / 2)
  have hcand_ne : cand.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, ?_⟩⟩
    have hm_nn : 0 ≤ m := Finset.sum_nonneg fun i hi => (hpos i hi).le
    simpa using (show (0 : ℚ) ≤ m / 2 by linarith)
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image cand (fun T => ∑ i ∈ T, p i) hcand_ne
  have hTsub : T ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hTmem).1
  have hTle : ∑ i ∈ T, p i ≤ m / 2 := (Finset.mem_filter.mp hTmem).2
  by_cases hTgt : t₀ < ∑ i ∈ T, p i
  · exact ⟨T, hTsub, hTgt, hTle⟩
  · -- Contradiction: Tᶜ has at least 3 elements, and its two smallest sum into (t₀, m/2)
    push Not at hTgt
    let U := s \ T
    have hsplit : (∑ i ∈ U, p i) + (∑ i ∈ T, p i) = m := Finset.sum_sdiff hTsub
    have hUsum : 2 * t₀ < ∑ i ∈ U, p i := by linarith
    have h0_mem : ∅ ∈ cand := Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset s, by
        have hm_nn : 0 ≤ m := Finset.sum_nonneg fun i hi => (hpos i hi).le
        simpa using (show (0 : ℚ) ≤ m / 2 by linarith)⟩
    have hTnn : 0 ≤ ∑ i ∈ T, p i := by simpa using hTmax ∅ h0_mem
    have ht0_nn : 0 ≤ t₀ := hTnn.trans hTgt
    have hUne : U.Nonempty := by
      by_contra hUe
      rw [Finset.not_nonempty_iff_eq_empty.mp hUe, Finset.sum_empty] at hUsum
      linarith
    have ht0_pos : 0 < t₀ := by
      obtain ⟨x, hx⟩ := hUne
      have h1' := hpos x (Finset.mem_sdiff.mp hx).1
      have h2' := hall x (Finset.mem_sdiff.mp hx).1
      linarith
    have hUcard : 3 ≤ U.card := by
      by_contra hlt3
      have hle2 : U.card ≤ 2 := by omega
      have hUbound : ∑ i ∈ U, p i ≤ (U.card : ℚ) * t₀ := by
        calc
          ∑ i ∈ U, p i ≤ ∑ _i ∈ U, t₀ :=
            Finset.sum_le_sum fun i hi => hall i (Finset.mem_sdiff.mp hi).1
          _ = (U.card : ℚ) * t₀ := by simp
      have hU2 : (U.card : ℚ) ≤ 2 := by exact_mod_cast hle2
      nlinarith
    -- Every element j ∈ U satisfies (∑ i ∈ T, p i) + p j > m / 2 by maximality of T
    have hmax_step : ∀ j ∈ U, m / 2 < (∑ i ∈ T, p i) + p j := by
      intro j hj
      by_contra hle
      push Not at hle
      have hj_s : j ∈ s := (Finset.mem_sdiff.mp hj).1
      have hj_nT : j ∉ T := (Finset.mem_sdiff.mp hj).2
      have hmem' : insert j T ∈ cand := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj_s hTsub), ?_⟩
        rw [Finset.sum_insert hj_nT]
        linarith
      have hge := hTmax (insert j T) hmem'
      rw [Finset.sum_insert hj_nT] at hge
      have := hpos j hj_s
      linarith
    -- Pick three distinct elements a, b, c ∈ U
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hU1_card : 2 ≤ (U.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase a).card)
    have hU2_card : 1 ≤ ((U.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((U.erase a).erase b).card)
    have hbU : b ∈ U := Finset.mem_of_mem_erase hb
    have hcU : c ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
    have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
    have h3sub : ({a, b, c} : Finset ι) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3sum : p a + p b + p c ≤ ∑ i ∈ U, p i := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg h3sub
        (fun i hi _ => (hpos i (Finset.mem_sdiff.mp hi).1).le)
      have heq : ∑ i ∈ ({a, b, c} : Finset ι), p i = p a + p b + p c := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
          Finset.sum_singleton]
        ring
      linarith
    have ha_gt := hmax_step a ha
    have hb_gt := hmax_step b hbU
    have hc_gt := hmax_step c hcU
    -- Pair {a, b} satisfies p a + p b > m - 2*t₀ > t₀ and p a + p b ≤ m - (∑ T + p c) < m / 2
    refine ⟨{a, b}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_sdiff.mp ha).1
      · exact (Finset.mem_sdiff.mp hbU).1
    · rw [Finset.sum_pair hab]
      linarith
    · rw [Finset.sum_pair hab]
      linarith

/-- Combined Theorem 6.2 & Lemma 6.5 bridge connecting the certified breach polytope,
exact area ratio `11 / 304`, penetration `-3 / 76`, repaired saving inequality,
short-divisor peeling identity, and LP dual soundness. -/
theorem k4_breach_master_bridge :
    OddTwin.Certs.Polytope.polygonArea
        [OddTwin.Certs.Polytope.breachA, OddTwin.Certs.Polytope.breachB,
         OddTwin.Certs.Polytope.remC] = 1 / 6384 ∧
    OddTwin.Certs.Polytope.polygonArea
        [OddTwin.Certs.Polytope.breachA, OddTwin.Certs.Polytope.breachB,
         OddTwin.Certs.Polytope.remC] /
      OddTwin.Certs.Polytope.polygonArea
        [OddTwin.Certs.Polytope.remA, OddTwin.Certs.Polytope.remB,
         OddTwin.Certs.Polytope.remC] = 11 / 304 ∧
    5 * OddTwin.Certs.Polytope.breachB.2 + 2 * OddTwin.Certs.Polytope.breachB.1 - 3 =
      -(3 / 76) ∧
    (∀ u v a : ℚ, OddTwin.Certs.Polytope.InBreach u v →
      (1 - u) / 2 ≤ a → a ≤ 1 - u - (u + v) / 3 →
      a + 4 * (1 - u - v) - (1 - u) < tauFullRepaired a (1 - u - v) (1 - v) 0) ∧
    (∀ (n : ℕ) (m : OddTwin.Certs.K4LP.Table) (p : OddTwin.Certs.K4LP.Problem)
      (d : OddTwin.Certs.K4LP.BoundCert),
      OddTwin.Certs.K4LP.checkFast n m p d = true →
      ∀ x : Fin n → ℚ, OddTwin.Certs.K4LP.Feasible m p x →
      OddTwin.Certs.K4LP.linear p.target x + OddTwin.Certs.K4LP.coefficient p.target n ≤ 0) := by
  refine ⟨OddTwin.Certs.Polytope.triangle_areas.2.1,
    OddTwin.Certs.Polytope.area_proportions.1,
    OddTwin.Certs.Polytope.breach_penetration.2.2,
    fun u v a h ha hA => (k4_breach_repaired_saving h ha hA).2.2.1,
    fun _ _ _ _ h x hx => OddTwin.Certs.K4LP.checkFast_sound h x hx⟩

/-- Direct integration of `ExactIdentities` (Proposition 2.9 sixfold reflection collapse
on `InBreach`, Lemma 6.5 short-divisor peeling, and Proposition 6.7 Walsh–Hadamard
obstruction) with `Polytope.InBreach`. -/
theorem k4_peeling_and_reflection_bridge {u v : ℚ}
    (h : OddTwin.Certs.Polytope.InBreach u v) :
    OddTwin.ExactIdentities.inResidualTriangle (u : ℝ) (v : ℝ) ∧
    (5 * (v : ℝ) + 2 * (u : ℝ) - 3 ≤ 0 ∧
      ((u : ℝ) + (v : ℝ)) / 3 - (1 - (v : ℝ)) / 2 ≤ 0) ∧
    (∀ {K : Type*} [Field K] [DecidableEq K] {f B : K[X]}, f.Monic → Squarefree f →
      B.Monic → Irreducible B → B ∣ f → ∀ cut : ℝ,
      0 < cut → cut < (f.natDegree : ℝ) / 2 →
      (f.natDegree : ℝ) - cut ≤ B.natDegree →
      OddTwin.ExactIdentities.shortDivisorWeight cut f = UniqueFactorizationMonoid.moebius f) := by
  have hrem : OddTwin.ExactIdentities.inResidualTriangle (u : ℝ) (v : ℝ) := by
    rcases h with ⟨⟨hu, huv, hv₁, hv₂⟩, _, _⟩
    have hu' : ((1 / 3 : ℚ) : ℝ) ≤ (u : ℝ) := Rat.cast_le.mpr hu
    have huv' : (u : ℝ) ≤ (v : ℝ) := Rat.cast_le.mpr huv
    have hv₁' : (v : ℝ) ≤ ((4 * u - 1 : ℚ) : ℝ) := Rat.cast_le.mpr hv₁
    have hv₂' : ((5 * v + 2 * u : ℚ) : ℝ) ≤ ((3 : ℚ) : ℝ) := Rat.cast_le.mpr hv₂
    push_cast at hu' hv₁' hv₂'
    exact ⟨hu', huv', le_min hv₁' (by linarith)⟩
  have hrefl := OddTwin.ExactIdentities.reflection_thresholds_nonpositive hrem
  refine ⟨hrem, ⟨hrefl.1, hrefl.2.1⟩, ?_⟩
  intro K _ _ f B hm hf hBm hBi hBf cut hcut hhalf hBdeg
  exact (OddTwin.ExactIdentities.short_divisor_long_prime_peeling hm hf hBm hBi hBf cut
    hcut hhalf hBdeg).1

end K4BootstrapAssembly

/-!
## Part B3: Theorem 6.8 Möbius–Hyperbola Polytope-to-Density Bridge
-/

section HyperbolaAssembly

/-- Ordered upper-triangle partition (Theorem 6.8): every point `(α₁, α₂)` in the ordered
upper triangle `0 ≤ α₁ ≤ α₂`, `α₁ + α₂ ≤ 1` is eliminated by the Weil-RH/Parseval wing
(`α₂ > 1/2`), the Atkin–Lehner/Heath–Brown strip (`α₁ + α₂ > 6/7`), or direct unrough
fourth-moment reflection (`3 α₁ + 4 α₂ > 3 ∧ 2 α₁ + 9 α₂ > 5`), OR lies in the six-vertex
core `InHyperbolaCore α₁ α₂`. -/
theorem hyperbola_upper_triangle_partition (α₁ α₂ : ℚ)
    (h0 : 0 ≤ α₁) (hord : α₁ ≤ α₂) (_hsum : α₁ + α₂ ≤ 1) :
    1 / 2 < α₂ ∨
    6 / 7 < α₁ + α₂ ∨
    (3 < 3 * α₁ + 4 * α₂ ∧ 5 < 2 * α₁ + 9 * α₂) ∨
    OddTwin.Certs.Polytope.InHyperbolaCore α₁ α₂ := by
  by_cases h1 : 1 / 2 < α₂
  · exact Or.inl h1
  by_cases h2 : 6 / 7 < α₁ + α₂
  · exact Or.inr (Or.inl h2)
  by_cases h3 : 3 < 3 * α₁ + 4 * α₂ ∧ 5 < 2 * α₁ + 9 * α₂
  · exact Or.inr (Or.inr (Or.inl h3))
  refine Or.inr (Or.inr (Or.inr ⟨h0, hord, not_lt.mp h1, not_lt.mp h2, ?_⟩))
  by_cases ha : 3 * α₁ + 4 * α₂ ≤ 3
  · exact Or.inl ha
  · refine Or.inr (not_lt.mp fun hb => h3 ⟨lt_of_not_ge ha, hb⟩)

/-- Weil-RH + Parseval wing exponent bound (Theorem 6.8(2), eq. (6.11)):
for `0 ≤ α₁ ≤ α₂`, `α₁ + α₂ < 1`, if `1/2 + δ ≤ α₂` (`0 < δ`), then
`max α₁ (3/2 - α₂) ≤ 1 - δ`, giving exponential saving `q^{-δ n + o(n)}`. -/
theorem hyperbola_wing_exponent_le {α₁ α₂ δ : ℚ}
    (_h0 : 0 ≤ α₁) (_hord : α₁ ≤ α₂) (hsum : α₁ + α₂ < 1)
    (hwing : 1 / 2 + δ ≤ α₂) :
    max α₁ (3 / 2 - α₂) ≤ 1 - δ := by
  refine max_le ?_ ?_
  · linarith
  · linarith

/-- Automatic Atkin–Lehner strip margin `14 α₁ + 8 α₂ > 9` throughout
`[0, 1/2]^2 ∩ {α₁ + α₂ > 6/7}` (Theorem 6.8(3)). -/
theorem hyperbola_strip_14_8_margin {α₁ α₂ : ℚ}
    (_h1 : α₁ ≤ 1 / 2) (h2 : α₂ ≤ 1 / 2) (hstrip : 6 / 7 < α₁ + α₂) :
    9 < 14 * α₁ + 8 * α₂ := by
  linarith

/-- Complete Möbius–hyperbola polytope-to-density summary (Theorem 6.8(3)):
exact half-core area `4667 / 39102`, symmetric core area `4667 / 19551`, eliminated area
`10217 / 39102`, exact eliminated proportion `10217 / 19551` (`≈ 52.26%`), and exact
complementary proportion summing to `1`. -/
theorem hyperbola_core_density_summary :
    OddTwin.Certs.Polytope.polygonArea OddTwin.Certs.Polytope.coreVertices = 4667 / 39102 ∧
    2 * OddTwin.Certs.Polytope.polygonArea OddTwin.Certs.Polytope.coreVertices = 4667 / 19551 ∧
    1 / 2 - 2 * OddTwin.Certs.Polytope.polygonArea OddTwin.Certs.Polytope.coreVertices =
      10217 / 39102 ∧
    (1 / 2 - 2 * OddTwin.Certs.Polytope.polygonArea OddTwin.Certs.Polytope.coreVertices) /
      (1 / 2) = 10217 / 19551 ∧
    (5225 : ℚ) / 10000 < (10217 : ℚ) / 19551 ∧
    (10217 : ℚ) / 19551 < (5226 : ℚ) / 10000 ∧
    (10217 : ℚ) / 19551 +
      (2 * OddTwin.Certs.Polytope.polygonArea OddTwin.Certs.Polytope.coreVertices) / (1 / 2) =
      1 := by
  obtain ⟨h1, h2, h3, h4⟩ := OddTwin.Certs.Polytope.hyperbola_core_areas
  refine ⟨h1, h2, h3, h4, by norm_num, by norm_num, ?_⟩
  rw [h2]
  norm_num

end HyperbolaAssembly

end OddTwin.MainTheoremAssembly
