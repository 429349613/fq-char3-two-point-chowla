module

public import OddTwin.Core.Basic
public import OddTwin.Certs.SawinEntropyCert
public import OddTwin.Certs.SchurWeylActualC1
public import OddTwin.Certs.SchurWeylC2
public import OddTwin.Certs.SchurWeylTensorTransport
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 assembly: exact asymptotics for odd `q ≥ 1087` and `q = 625`

This module closes the formal assembly for Section 5 (Lemmas 5.1–5.2 and
Theorem 1.1(3) / Theorem 5.3) of *On Twin Primes and Goldbach Representations
over Finite Fields*:

1. **Complete domain coverage / trichotomy** on the post-sieve ordered region
   `1/3 ≤ u ≤ v ≤ 19/40` (and the full ordered triangle `0 ≤ u ≤ v ≤ 1/2`),
   showing every point is eliminated by either the upper-left (`v > 4u - 1`),
   double-cusp PGL₂ (`5v + 2u > 3`), below-`3/8` kernel / characteristic-5
   Branch I (`5v - 3u < 1`), or optional `K₄` breach cuts, or else lies in
   `entropyResidualLarge` (for `q ≥ 1087`) / `entropyResidualFive` (for `q = 625`).
2. **Exact Schur–Weyl bridge (Lemma 5.1)** connecting the genuine representation
   invariants `SchurWeyl.actualSawinC1` and `SchurWeyl.actualInducedTensor_C2` /
   `SchurWeyl.mixed_partial_trace_C2` to the closed formulas and bounds in
   `SawinEntropyCert`.
3. **Exact non-asymptotic binomial entropy inequality** bounding
   `2 (C₁ + C₂ √q) q^{-(n - m)/2}` directly by `2 (1 + 2 n √q) exp(-(n v / 2)(log q - Ψ(u, v)))`
   with no Stirling error.
4. **Uniform exponential decay margins** for odd `q ≥ 1087` (`η₁₀₈₇ > 0.0029`)
   and `q = 625` (`η₆₂₅ > 0.0206`), derived from `sawin_entropy_large_maximum`
   and `sawin_entropy_five_maximum`.
5. **Conditional assembly of `OddTwin.E F = 0`** under an explicit structure
   `SawinProgressionInput` encapsulating Sawin (Acta Math. 2024, Thm. 1.7) and
   the Section 2–4 mark-to-progression reduction, with zero custom axioms.
-/

@[expose] public section

open Finset Filter Polynomial
open scoped Topology ENNReal Classical

namespace OddTwin.Certs.Section5

/-! ## Section 1: Post-sieve domain geometry and complete coverage -/

/-- The post-sieve ordered square `[1/3, 19/40]^2 ∩ {u ≤ v}` after Lemma 4.1
(eliminating `[0, 6/25)` and `[19/40, 1/2]`) and Lemma 4.3 (compressing `[6/25, 1/3)`). -/
def PostSieveOrdered (u v : ℝ) : Prop :=
  1 / 3 ≤ u ∧ u ≤ v ∧ v ≤ 19 / 40

/-- Upper-left deletion region `v > 4u - 1` (remark after Proposition 2.5). -/
def UpperLeftDeleted (u v : ℝ) : Prop :=
  4 * u - 1 < v

/-- Double-cusp `PGL₂(θ = 0)` deletion region `5v + 2u > 3` (Proposition 2.5). -/
def PGL2Deleted (u v : ℝ) : Prop :=
  (3 - 2 * u) / 5 < v

/-- Optional `K₄` four-row breach triangle inside `Δ_rem` (Theorem 6.2(3)). -/
def K4BreachDeleted (u v : ℝ) : Prop :=
  entropyResidual u v ∧ 9 < 14 * u + 8 * v ∧ 3 < u + 6 * v

/-- Below-`3/8` region where the symmetric reweighting kernel of Lemma 4.3 vanishes. -/
def BelowThreeEighths (_u v : ℝ) : Prop :=
  v < 3 / 8

/-- Characteristic-five Branch I single-row deletion wedge `5v - 3u < 1` (Proposition 2.3). -/
def BranchIFiveDeleted (u v : ℝ) : Prop :=
  5 * v - 3 * u < 1

/-- The symmetric bilinear reweighting kernel from Lemma 4.3 (with `k₀ = 0`). -/
noncomputable def section5Kernel (c : ℝ) (g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (u - c) * (v - c) - g u * (v - 1 / 3) - g v * (u - 1 / 3)

/-- The below-`3/8` piecewise-linear profile used in the proof of Theorem 1.1(3). -/
noncomputable def below38Profile (ε u : ℝ) : ℝ :=
  if 1 / 3 ≤ u ∧ u ≤ 3 / 8 - ε then (u - 1 / 3) / 2 else 0

/-- On `[1/3, 3/8 - ε]^2`, the Section 5 bilinear kernel vanishes identically. -/
theorem section5Kernel_eq_zero_below (ε u v : ℝ)
    (hu : 1 / 3 ≤ u ∧ u ≤ 3 / 8 - ε) (hv : 1 / 3 ≤ v ∧ v ≤ 3 / 8 - ε) :
    section5Kernel (1 / 3) (below38Profile ε) u v = 0 := by
  simp only [section5Kernel, below38Profile, hu, hv, and_self, ite_true]
  ring

/-- Complete domain coverage of the post-sieve ordered region for `q ≥ 1087`:
every point is either deleted by `v > 4u - 1`, `5v + 2u > 3`, or the below-`3/8`
kernel, or else lies in `entropyResidualLarge`. -/
theorem postSieve_cover_large {u v : ℝ} (h : PostSieveOrdered u v) :
    UpperLeftDeleted u v ∨ PGL2Deleted u v ∨ BelowThreeEighths u v ∨
      entropyResidualLarge u v := by
  by_cases h1 : 4 * u - 1 < v
  · exact Or.inl h1
  by_cases h2 : (3 - 2 * u) / 5 < v
  · exact Or.inr (Or.inl h2)
  by_cases h3 : v < 3 / 8
  · exact Or.inr (Or.inr (Or.inl h3))
  refine Or.inr (Or.inr (Or.inr ⟨⟨h.1, h.2.1, not_lt.mp h1, not_lt.mp h2⟩, not_lt.mp h3⟩))

/-- Refined domain coverage incorporating the optional `K₄` breach excision. -/
theorem postSieve_cover_large_with_K4 {u v : ℝ} (h : PostSieveOrdered u v) :
    UpperLeftDeleted u v ∨ PGL2Deleted u v ∨ BelowThreeEighths u v ∨
      K4BreachDeleted u v ∨ (entropyResidualLarge u v ∧ ¬ K4BreachDeleted u v) := by
  rcases postSieve_cover_large h with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · by_cases hk : K4BreachDeleted u v
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, hk⟩)))

/-- Complete domain coverage of the post-sieve ordered region for `q = 625`:
every point is either deleted by `v > 4u - 1`, `5v + 2u > 3`, or characteristic-5
Branch I (`5v - 3u < 1`), or else lies in `entropyResidualFive`. -/
theorem postSieve_cover_five {u v : ℝ} (h : PostSieveOrdered u v) :
    UpperLeftDeleted u v ∨ PGL2Deleted u v ∨ BranchIFiveDeleted u v ∨
      entropyResidualFive u v := by
  by_cases h1 : 4 * u - 1 < v
  · exact Or.inl h1
  by_cases h2 : (3 - 2 * u) / 5 < v
  · exact Or.inr (Or.inl h2)
  by_cases h3 : 5 * v - 3 * u < 1
  · exact Or.inr (Or.inr (Or.inl h3))
  refine Or.inr (Or.inr (Or.inr ⟨⟨h.1, h.2.1, not_lt.mp h1, not_lt.mp h2⟩, not_lt.mp h3⟩))

/-- Complete coverage of the entire ordered triangle `0 ≤ u ≤ v ≤ 1/2` for `q ≥ 1087`. -/
theorem fullOrdered_cover_large {u v : ℝ} (huv : u ≤ v) :
    u < 6 / 25 ∨ 19 / 40 < v ∨ (6 / 25 ≤ u ∧ u < 1 / 3) ∨
      UpperLeftDeleted u v ∨ PGL2Deleted u v ∨ BelowThreeEighths u v ∨
      entropyResidualLarge u v := by
  by_cases hs : u < 6 / 25
  · exact Or.inl hs
  by_cases hh : 19 / 40 < v
  · exact Or.inr (Or.inl hh)
  by_cases hc : u < 1 / 3
  · exact Or.inr (Or.inr (Or.inl ⟨not_lt.mp hs, hc⟩))
  have hp : PostSieveOrdered u v := ⟨not_lt.mp hc, huv, not_lt.mp hh⟩
  rcases postSieve_cover_large hp with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4)))))

/-- Complete coverage of the entire ordered triangle `0 ≤ u ≤ v ≤ 1/2` for `q = 625`. -/
theorem fullOrdered_cover_five {u v : ℝ} (huv : u ≤ v) :
    u < 6 / 25 ∨ 19 / 40 < v ∨ (6 / 25 ≤ u ∧ u < 1 / 3) ∨
      UpperLeftDeleted u v ∨ PGL2Deleted u v ∨ BranchIFiveDeleted u v ∨
      entropyResidualFive u v := by
  by_cases hs : u < 6 / 25
  · exact Or.inl hs
  by_cases hh : 19 / 40 < v
  · exact Or.inr (Or.inl hh)
  by_cases hc : u < 1 / 3
  · exact Or.inr (Or.inr (Or.inl ⟨not_lt.mp hs, hc⟩))
  have hp : PostSieveOrdered u v := ⟨not_lt.mp hc, huv, not_lt.mp hh⟩
  rcases postSieve_cover_five hp with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4)))))

/-- Coordinate bounds on the residual triangle `Δ_rem`. -/
theorem entropyResidual_bounds {u v : ℝ} (h : entropyResidual u v) :
    1 / 3 ≤ u ∧ u ≤ 3 / 7 ∧ 1 / 3 ≤ v ∧ v ≤ 5 / 11 ∧ u + v ≤ 6 / 7 := by
  rcases h with ⟨hu, huv, h1, h2⟩
  exact ⟨hu, by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinate bounds on `entropyResidualLarge`, including the strict margins
`u ≥ 11/32 > 1/3`, `u + v ≤ 6/7 < 1`, and the Bonferroni completion margin
`v - (1 - v)/2 ≥ 1/16 > 0`. -/
theorem entropyResidualLarge_margins {u v : ℝ} (h : entropyResidualLarge u v) :
    11 / 32 ≤ u ∧ u ≤ 3 / 7 ∧ 3 / 8 ≤ v ∧ v ≤ 5 / 11 ∧ u + v ≤ 6 / 7 ∧
      (1 - v) / 2 + 1 / 16 ≤ v := by
  rcases h with ⟨hr, hv⟩
  have hb := entropyResidual_bounds hr
  exact ⟨by linarith [hr.2.2.1], hb.2.1, hv, hb.2.2.2.1, hb.2.2.2.2, by linarith⟩

/-- Coordinate bounds on `entropyResidualFive`, showing `v ≥ 7/17 > 3/8` automatically
and hence `entropyResidualFive ⊆ entropyResidualLarge`. -/
theorem entropyResidualFive_margins {u v : ℝ} (h : entropyResidualFive u v) :
    6 / 17 ≤ u ∧ u ≤ 2 / 5 ∧ 7 / 17 ≤ v ∧ v ≤ 5 / 11 ∧ u + v ≤ 42 / 50 ∧
      entropyResidualLarge u v := by
  rcases h with ⟨hr, h5⟩
  have hb := entropyResidual_bounds hr
  have hu_lo : 6 / 17 ≤ u := by linarith [hr.2.2.1]
  have hv_lo : 7 / 17 ≤ v := by linarith [hr.2.2.1]
  have hu_hi : u ≤ 2 / 5 := by linarith [hr.2.2.2]
  have huv_hi : u + v ≤ 42 / 50 := by linarith [hr.2.2.2]
  exact ⟨hu_lo, hu_hi, hv_lo, hb.2.2.2.1, huv_hi, ⟨hr, by linarith⟩⟩

/-- Every corner of `entropyResidualLarge` and `entropyResidualFive` lies in its region. -/
theorem residual_corners_mem :
    entropyResidualLarge (11 / 32) (3 / 8) ∧
    entropyResidualLarge (3 / 8) (3 / 8) ∧
    entropyResidualLarge (3 / 7) (3 / 7) ∧
    entropyResidualLarge (4 / 11) (5 / 11) ∧
    entropyResidualFive (6 / 17) (7 / 17) ∧
    entropyResidualFive (2 / 5) (11 / 25) ∧
    entropyResidualFive (4 / 11) (5 / 11) := by
  norm_num [entropyResidualLarge, entropyResidualFive, entropyResidual]

/-- Upper-left deletion feasibility (Section 2.4 remark): for `u ≥ 1/3` and `v > 4u - 1`,
the interval `((1 - v)/2, 1 - 2u)` is nonempty and sits below `(1 + u)/4`, so minimal-prime
deletion eliminates all composite `A`. -/
theorem upperLeft_deletion_interval {u v : ℝ} (hu : 1 / 3 ≤ u) (h : UpperLeftDeleted u v) :
    (1 - v) / 2 < 1 - 2 * u ∧ 1 - 2 * u ≤ (1 + u) / 4 := by
  unfold UpperLeftDeleted at h
  exact ⟨by linarith, by linarith⟩

/-! ## Section 2: Exact Schur–Weyl bridge (Lemma 5.1) -/

/-- The actual mixed partial derivative of the raw induced-tensor diagonal trace polynomial
with `m - 1` letters (Sawin's `C₂` invariant from `SchurWeylTensorTransport.lean`). -/
noncomputable def actualSawinC2 (m n d : ℕ) : ℕ :=
  MvPolynomial.eval (fun _ => 1)
    (SchurWeyl.iteratedPartial (List.finRange (m - 1))
      (SchurWeyl.diagonalWeightPolynomial (Fin (m - 1)) d (n - d)))

/-- The genuine representation-theoretic `C₁` invariant from `SchurWeylActualC1` coincides
identically with the closed formula `sawinC1Formula` in `SawinEntropyCert`. -/
theorem actualSawinC1_eq_sawinC1Formula (m n d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ n) :
    SchurWeyl.actualSawinC1 ℚ m n d = sawinC1Formula n m d := by
  rw [SchurWeyl.actualSawinC1_eq_manuscript m n d hm hmn hd]
  rfl

/-- Exact bounds on the genuine representation-theoretic `C₁` invariant:
it is nonnegative, vanishes for `d ≥ m`, and is bounded by `C(m, d) C(n + m - 2, 2m - 2)`. -/
theorem actualSawinC1_bounds (m n d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ n) :
    0 ≤ SchurWeyl.actualSawinC1 ℚ m n d ∧
      (m ≤ d → SchurWeyl.actualSawinC1 ℚ m n d = 0) ∧
      SchurWeyl.actualSawinC1 ℚ m n d ≤
        (m.choose d : ℤ) * ((n + m - 2).choose (2 * m - 2) : ℤ) := by
  refine ⟨SchurWeyl.actualSawinC1_nonnegative m n d hm hd,
    fun hmd => SchurWeyl.actualSawinC1_zero m n d hm hd hmd, ?_⟩
  by_cases hdm : d < m
  · rw [actualSawinC1_eq_sawinC1Formula m n d hm hmn hd]
    exact (sawin_c1_formula_bounds n m d hm hmn hdm).2
  · rw [SchurWeyl.actualSawinC1_zero m n d hm hd (Nat.le_of_not_lt hdm)]
    positivity

/-- The genuine induced-tensor `C₂` invariant computes the diagonal trace polynomial
and evaluates to `C(m - 1, d) C(n + m - 2, 2m - 3)` (matching `sawinC2Coefficient`). -/
theorem actualSawinC2_spec (m n d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ n) :
    (∀ lam : Fin (m - 1) → ℚ,
      MvPolynomial.eval₂Hom (Nat.castRingHom ℚ) lam
        (SchurWeyl.diagonalWeightPolynomial (Fin (m - 1)) d (n - d)) =
      LinearMap.trace ℚ (SchurWeyl.ActualInducedTensorInvariants ℚ (Fin (m - 1)) d (n - d))
        (SchurWeyl.actualInvariantDiagonal d (n - d) lam)) ∧
    actualSawinC2 m n d = (m - 1).choose d * (n + m - 2).choose (2 * m - 3) ∧
    actualSawinC2 m n d = sawinC2Coefficient m d (n - d) ∧
    (m ≤ d → actualSawinC2 m n d = 0) := by
  have hact := SchurWeyl.actualInducedTensor_C2 (K := ℚ) m n d hm hmn hd
  have hclosed : actualSawinC2 m n d = (m - 1).choose d * (n + m - 2).choose (2 * m - 3) :=
    hact.2
  refine ⟨hact.1, hclosed, ?_, ?_⟩
  · rw [hclosed, sawin_c2_coefficient n m d hm hmn hd]
    by_cases hdm : d < m
    · rw [ite_eq_left hdm]
    · rw [ite_eq_right hdm, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  · intro hmd
    rw [hclosed, Nat.choose_eq_zero_of_lt (by omega), zero_mul]

/-! ## Section 3: Exact non-asymptotic binomial entropy bound -/

/-- Exact, zero-Stirling binomial entropy inequality: for all `N > 0` and `k ≤ N`,
`C(N, k) ≤ exp(N · H(k / N))`. -/
theorem nat_choose_le_exp_binEntropy {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  rcases eq_or_lt_of_le hk with hEq | hklt
  · subst hEq
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    simp [div_self hk_ne]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hkpos' : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hsubpos : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < N := Nat.cast_lt.mpr hklt
    linarith
  set p : ℝ := (k : ℝ) / (N : ℝ) with hp_def
  have hp0 : 0 < p := div_pos hkpos' hNpos
  have hp1 : p < 1 := (div_lt_one hNpos).2 (Nat.cast_lt.mpr hklt)
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_eq : 1 - p = ((N : ℝ) - k) / (N : ℝ) := by
    rw [hp_def]
    field_simp
  have hbinom : (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤ 1 := by
    have hsum : (p + (1 - p)) ^ N =
        ∑ m ∈ range (N + 1), p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ) :=
      add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at hsum
    have hmem : k ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
    have hterm := Finset.single_le_sum
      (f := fun m => p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ))
      (fun m _ => by positivity) hmem
    linarith
  have hlog_eq :
      (N : ℝ) * Real.binEntropy p =
        -((k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [Nat.cast_sub hk]
    have h1 : (N : ℝ) * p = k := by
      rw [hp_def]
      field_simp
    have h2 : (N : ℝ) * (1 - p) = (N : ℝ) - k := by
      rw [h1p_eq]
      field_simp
    calc
      (N : ℝ) * (-p * Real.log p + -(1 - p) * Real.log (1 - p))
          = -((N : ℝ) * p * Real.log p + (N : ℝ) * (1 - p) * Real.log (1 - p)) := by ring
      _ = -((k : ℝ) * Real.log p + ((N : ℝ) - k) * Real.log (1 - p)) := by rw [h1, h2]
  have hexp_eq :
      Real.exp ((N : ℝ) * Real.binEntropy p) = (p ^ k * (1 - p) ^ (N - k))⁻¹ := by
    rw [hlog_eq, Real.exp_neg, Real.exp_add, mul_comm (k : ℝ), mul_comm ((N - k : ℕ) : ℝ),
      ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos h1p0,
      Real.rpow_natCast, Real.rpow_natCast]
  rw [hexp_eq, ← one_div]
  have hprod_pos : 0 < p ^ k * (1 - p) ^ (N - k) := by positivity
  exact (le_div_iff₀ hprod_pos).2 (by linarith)

/-- Pascal shift: `C(n + m - 2, 2m - 2) ≤ C(n + m, 2m)` for `2 ≤ m ≤ n`. -/
private theorem choose_sub_two_le (m n : ℕ) (hm : 2 ≤ m) :
    (n + m - 2).choose (2 * m - 2) ≤ (n + m).choose (2 * m) := by
  have h1 : (n + m - 2).choose (2 * m - 2) ≤ (n + m - 1).choose (2 * m - 1) := by
    conv_rhs =>
      rw [show n + m - 1 = (n + m - 2) + 1 by omega, show 2 * m - 1 = (2 * m - 2) + 1 by omega,
        Nat.choose_succ_succ]
    omega
  have h2 : (n + m - 1).choose (2 * m - 1) ≤ (n + m).choose (2 * m) := by
    conv_rhs =>
      rw [show n + m = (n + m - 1) + 1 by omega, show 2 * m = (2 * m - 1) + 1 by omega,
        Nat.choose_succ_succ]
    omega
  exact h1.trans h2

/-- Relating the `C₂` second binomial factor to `C(n + m, 2m)`:
`C(n + m - 2, 2m - 3) ≤ 2n · C(n + m, 2m)` for `2 ≤ m ≤ n`. -/
private theorem choose_c2_le_two_mul_n (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (n + m - 2).choose (2 * m - 3) ≤ 2 * n * (n + m).choose (2 * m) := by
  have hstep :
      (n + m - 2).choose (2 * m - 3) * (n - m + 1) =
        (n + m - 2).choose (2 * m - 2) * (2 * m - 2) := by
    have h := Nat.choose_succ_right_eq (n + m - 2) (2 * m - 3)
    rw [show (2 * m - 3) + 1 = 2 * m - 2 by omega,
      show n + m - 2 - (2 * m - 3) = n - m + 1 by omega] at h
    exact h.symm
  have h1 : (n + m - 2).choose (2 * m - 3) ≤ (n + m - 2).choose (2 * m - 2) * (2 * m - 2) := by
    have hpos : 1 ≤ n - m + 1 := by omega
    calc
      (n + m - 2).choose (2 * m - 3)
          ≤ (n + m - 2).choose (2 * m - 3) * (n - m + 1) := Nat.le_mul_of_pos_right _ hpos
      _ = (n + m - 2).choose (2 * m - 2) * (2 * m - 2) := hstep
  have h2 : (n + m - 2).choose (2 * m - 2) * (2 * m - 2) ≤ (n + m).choose (2 * m) * (2 * n) :=
    Nat.mul_le_mul (choose_sub_two_le m n hm) (by omega)
  exact h1.trans (by simpa [Nat.mul_comm] using h2)

/-- Exact identity matching the two binomial entropy exponents to `(n v / 2) · sawinPsi u v`
at `u = d / n`, `v = 1 - m / n`. -/
theorem binomial_entropy_sum_eq_sawinPsi {m n d : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (m : ℝ) * Real.binEntropy ((d : ℝ) / (m : ℝ)) +
        ((n + m : ℕ) : ℝ) * Real.binEntropy (((2 * m : ℕ) : ℝ) / ((n + m : ℕ) : ℝ)) =
      ((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) * sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv0 : 1 - (m : ℝ) / (n : ℝ) ≠ 0 := by
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    have : (m : ℝ) / (n : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr (by omega))).2 hlt
    linarith
  have hnm0 : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have harg1 : ((d : ℝ) / (n : ℝ)) / (1 - (1 - (m : ℝ) / (n : ℝ))) = (d : ℝ) / (m : ℝ) := by
    rw [sub_sub_cancel]
    exact div_div_div_cancel_right₀ hn0 _ _
  have harg2 : (2 - 2 * (1 - (m : ℝ) / (n : ℝ))) / (2 - (1 - (m : ℝ) / (n : ℝ))) =
      ((2 * m : ℕ) : ℝ) / ((n + m : ℕ) : ℝ) := by
    push_cast
    have hnum : 2 - 2 * (1 - (m : ℝ) / (n : ℝ)) = 2 * (m : ℝ) / (n : ℝ) := by ring
    have hden : 2 - (1 - (m : ℝ) / (n : ℝ)) = ((n : ℝ) + (m : ℝ)) / (n : ℝ) := by
      field_simp [hn0]
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hn0]
  unfold sawinPsi
  rw [harg1, harg2]
  have hsub1 : 1 - (1 - (m : ℝ) / (n : ℝ)) = (m : ℝ) / (n : ℝ) := by ring
  have hsub2 : 2 - (1 - (m : ℝ) / (n : ℝ)) = ((n : ℝ) + (m : ℝ)) / (n : ℝ) := by
    field_simp [hn0]
    ring
  rw [hsub1, hsub2]
  push_cast
  have hnm_sub : (n : ℝ) - (m : ℝ) ≠ 0 := by
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith
  have hmul : ((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) * (2 / (1 - (m : ℝ) / (n : ℝ))) = (n : ℝ) := by
    field_simp [hv0, hnm_sub]
  rw [← mul_assoc, hmul, mul_add]
  congr 1 <;> field_simp [hn0]

/-- The normalized Sawin progression error contribution for modulus degree `m` and mark
degree `d`, built directly from the verified representation-theoretic invariants
`SchurWeyl.actualSawinC1` and `actualSawinC2`. -/
noncomputable def sawinNormalizedError (q : ℝ) (n m d : ℕ) : ℝ :=
  2 * ((SchurWeyl.actualSawinC1 ℚ m n d : ℝ) + (actualSawinC2 m n d : ℝ) * Real.sqrt q) *
    q ^ (-((n - m : ℕ) : ℝ) / 2)

/-- Nonnegativity of the normalized Sawin error term. -/
theorem sawinNormalizedError_nonneg {q : ℝ} (hq : 0 < q) (m n d : ℕ)
    (hm : 2 ≤ m) (hd : d ≤ n) :
    0 ≤ sawinNormalizedError q n m d := by
  unfold sawinNormalizedError
  have h1 : (0 : ℝ) ≤ (SchurWeyl.actualSawinC1 ℚ m n d : ℝ) := by
    exact_mod_cast SchurWeyl.actualSawinC1_nonnegative m n d hm hd
  have h2 : (0 : ℝ) ≤ (actualSawinC2 m n d : ℝ) * Real.sqrt q := by positivity
  have h3 : (0 : ℝ) ≤ q ^ (-((n - m : ℕ) : ℝ) / 2) := by positivity
  positivity

/-- Exact non-asymptotic exponential bound on `sawinNormalizedError` in terms of `sawinPsi`,
using `SchurWeyl.actualSawinC1_eq_manuscript`, `SchurWeyl.actualInducedTensor_C2`,
`SawinEntropyCert.sawin_c1_formula_bounds`, and `nat_choose_le_exp_binEntropy`. -/
theorem sawinNormalizedError_le_exp_psi {q : ℝ} (hq : 1 < q) {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) (hd : d ≤ m) :
    sawinNormalizedError q n m d ≤
      2 * (1 + 2 * (n : ℝ) * Real.sqrt q) *
        Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
          (Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)))) := by
  have hdn : d ≤ n := hd.trans hmn.le
  have hq0 : 0 < q := by linarith
  have hc1_nat :
      (SchurWeyl.actualSawinC1 ℚ m n d : ℝ) ≤
        (m.choose d : ℝ) * ((n + m).choose (2 * m) : ℝ) := by
    have h1 := (actualSawinC1_bounds m n d hm hmn.le hdn).2.2
    have h2 : (n + m - 2).choose (2 * m - 2) ≤ (n + m).choose (2 * m) :=
      choose_sub_two_le m n hm
    have h3 : (SchurWeyl.actualSawinC1 ℚ m n d : ℤ) ≤
        (m.choose d : ℤ) * ((n + m).choose (2 * m) : ℤ) :=
      h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity))
    exact_mod_cast h3
  have hc2_nat :
      (actualSawinC2 m n d : ℝ) ≤
        2 * (n : ℝ) * ((m.choose d : ℝ) * ((n + m).choose (2 * m) : ℝ)) := by
    have h2spec := (actualSawinC2_spec m n d hm hmn.le hdn).2.1
    have hleft : (m - 1).choose d ≤ m.choose d := Nat.choose_le_choose d (by omega)
    have hright : (n + m - 2).choose (2 * m - 3) ≤ 2 * n * (n + m).choose (2 * m) :=
      choose_c2_le_two_mul_n m n hm hmn.le
    have hprod : actualSawinC2 m n d ≤ 2 * n * (m.choose d * (n + m).choose (2 * m)) := by
      rw [h2spec]
      calc
        (m - 1).choose d * (n + m - 2).choose (2 * m - 3)
            ≤ m.choose d * (2 * n * (n + m).choose (2 * m)) := Nat.mul_le_mul hleft hright
        _ = 2 * n * (m.choose d * (n + m).choose (2 * m)) := by ring
    exact_mod_cast hprod
  have hprod_exp :
      (m.choose d : ℝ) * ((n + m).choose (2 * m) : ℝ) ≤
        Real.exp (((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
          sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) := by
    have hb1 := nat_choose_le_exp_binEntropy (N := m) (k := d) (by omega) hd
    have hb2 := nat_choose_le_exp_binEntropy (N := n + m) (k := 2 * m) (by omega) (by omega)
    calc
      (m.choose d : ℝ) * ((n + m).choose (2 * m) : ℝ)
          ≤ Real.exp ((m : ℝ) * Real.binEntropy ((d : ℝ) / (m : ℝ))) *
            Real.exp (((n + m : ℕ) : ℝ) * Real.binEntropy (((2 * m : ℕ) : ℝ) / ((n + m : ℕ) : ℝ))) :=
        mul_le_mul hb1 hb2 (by positivity) (by positivity)
      _ = Real.exp ((m : ℝ) * Real.binEntropy ((d : ℝ) / (m : ℝ)) +
            ((n + m : ℕ) : ℝ) * Real.binEntropy (((2 * m : ℕ) : ℝ) / ((n + m : ℕ) : ℝ))) :=
        (Real.exp_add _ _).symm
      _ = _ := by rw [binomial_entropy_sum_eq_sawinPsi hm hmn]
  have hqpow :
      q ^ (-((n - m : ℕ) : ℝ) / 2) =
        Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) * Real.log q) := by
    rw [Real.rpow_def_of_pos hq0, Nat.cast_sub hmn.le]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    field_simp
  have hcomb :
      (SchurWeyl.actualSawinC1 ℚ m n d : ℝ) + (actualSawinC2 m n d : ℝ) * Real.sqrt q ≤
        (1 + 2 * (n : ℝ) * Real.sqrt q) *
          Real.exp (((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
            sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) := by
    have hsqrt : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    calc
      (SchurWeyl.actualSawinC1 ℚ m n d : ℝ) + (actualSawinC2 m n d : ℝ) * Real.sqrt q
          ≤ (m.choose d : ℝ) * ((n + m).choose (2 * m) : ℝ) +
            (2 * (n : ℝ) * ((m.choose d : ℝ) * ((n + m).choose (2 * m) : ℝ))) * Real.sqrt q :=
        add_le_add hc1_nat (mul_le_mul_of_nonneg_right hc2_nat hsqrt)
      _ = (1 + 2 * (n : ℝ) * Real.sqrt q) *
            ((m.choose d : ℝ) * ((n + m).choose (2 * m) : ℝ)) := by ring
      _ ≤ (1 + 2 * (n : ℝ) * Real.sqrt q) *
            Real.exp (((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
              sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_exp (by positivity)
  unfold sawinNormalizedError
  rw [hqpow]
  calc
    2 * ((SchurWeyl.actualSawinC1 ℚ m n d : ℝ) + (actualSawinC2 m n d : ℝ) * Real.sqrt q) *
        Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) * Real.log q)
        ≤ 2 * ((1 + 2 * (n : ℝ) * Real.sqrt q) *
            Real.exp (((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
              sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)))) *
            Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) * Real.log q) := by
          gcongr
    _ = 2 * (1 + 2 * (n : ℝ) * Real.sqrt q) *
          (Real.exp (((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
            sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) *
          Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) * Real.log q)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

/-! ## Section 4: Explicit positive exponential decay margins for `q ≥ 1087` and `q = 625` -/

/-- Uniform base-`q` exponential decay rate across `entropyResidualLarge` for `q ≥ 1087`. -/
noncomputable def sawinLargeMargin (q : ℝ) : ℝ :=
  (3 / 16) * (Real.log q - sawinPsi (11 / 32) (3 / 8)) / Real.log q

/-- Uniform base-`q` exponential decay rate across `entropyResidualFive` for `q = 625`. -/
noncomputable def sawinFiveMargin : ℝ :=
  (7 / 34) * (Real.log 625 - sawinPsi (6 / 17) (7 / 17)) / Real.log 625

/-- Uniform upper bound on `sawinPsi` across `entropyResidualLarge`. -/
theorem sawinPsi_le_large_max {u v : ℝ} (h : entropyResidualLarge u v) :
    sawinPsi u v ≤ sawinPsi (11 / 32) (3 / 8) := by
  by_cases heq : u = 11 / 32 ∧ v = 3 / 8
  · rw [heq.1, heq.2]
  · have hne : u ≠ 11 / 32 ∨ v ≠ 3 / 8 := by
      by_contra hcon
      push Not at hcon
      exact heq hcon
    exact Real.exp_le_exp.mp (sawin_entropy_large_maximum.2.2 u v h hne).le

/-- Uniform upper bound on `sawinPsi` across `entropyResidualFive`. -/
theorem sawinPsi_le_five_max {u v : ℝ} (h : entropyResidualFive u v) :
    sawinPsi u v ≤ sawinPsi (6 / 17) (7 / 17) := by
  by_cases heq : u = 6 / 17 ∧ v = 7 / 17
  · rw [heq.1, heq.2]
  · have hne : u ≠ 6 / 17 ∨ v ≠ 7 / 17 := by
      by_contra hcon
      push Not at hcon
      exact heq hcon
    exact Real.exp_le_exp.mp (sawin_entropy_five_maximum.2.2 u v h hne).le

/-- Strict positivity of the base-`q` exponential margin for all `q ≥ 1087`. -/
theorem sawinLargeMargin_pos {q : ℝ} (hq : 1087 ≤ q) :
    0 < sawinLargeMargin q := by
  have hlog_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hpsi_lt : sawinPsi (11 / 32) (3 / 8) < Real.log 1087 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 sawin_entropy_large_maximum.2.1
  have hlog_le : Real.log 1087 ≤ Real.log q := Real.log_le_log (by norm_num) hq
  unfold sawinLargeMargin
  have hdiff : 0 < Real.log q - sawinPsi (11 / 32) (3 / 8) := by linarith
  positivity

/-- Strict positivity of the base-`625` exponential margin on `entropyResidualFive`. -/
theorem sawinFiveMargin_pos : 0 < sawinFiveMargin := by
  have hlog_pos : 0 < Real.log 625 := Real.log_pos (by norm_num)
  have hpsi_lt : sawinPsi (6 / 17) (7 / 17) < Real.log 625 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 sawin_entropy_five_maximum.2.1
  unfold sawinFiveMargin
  have hdiff : 0 < Real.log 625 - sawinPsi (6 / 17) (7 / 17) := by linarith
  positivity

/-- Padé upper bound `(1 - t) exp(2t) ≤ 1 + t` for all `t ≥ 0`. -/
private theorem one_sub_mul_exp_two_le_one_add {t : ℝ} (ht : 0 ≤ t) :
    (1 - t) * Real.exp (2 * t) ≤ 1 + t := by
  let g : ℝ → ℝ := fun x => (1 + x) - (1 - x) * Real.exp (2 * x)
  have hderiv : ∀ x, HasDerivAt g (1 - (1 - 2 * x) * Real.exp (2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * x) * 2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).exp
    have hprod := h2.mul h3
    convert h1.sub hprod using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      have hexp := Real.add_one_le_exp (-2 * x)
      have hmul : (1 - 2 * x) * Real.exp (2 * x) ≤ Real.exp (-2 * x) * Real.exp (2 * x) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rw [← Real.exp_add, show -2 * x + 2 * x = 0 by ring, Real.exp_zero] at hmul
      linarith
  have hg0 : g 0 ≤ g t := hmono (by simp) ht ht
  simp only [g, add_zero, sub_zero, mul_zero, Real.exp_zero, mul_one, sub_self] at hg0
  linarith

/-- Iterated Padé upper bound on `exp(y)` for `0 ≤ y < 2k`. -/
private theorem exp_le_pade_pow {y : ℝ} {k : ℕ} (hk : 0 < k) (hy : 0 ≤ y) (hyk : y < 2 * (k : ℝ)) :
    Real.exp y ≤ ((1 + y / (2 * (k : ℝ))) / (1 - y / (2 * (k : ℝ)))) ^ k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set t : ℝ := y / (2 * (k : ℝ)) with ht_def
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := (div_lt_one (by positivity)).2 hyk
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hstep : Real.exp (2 * t) ≤ (1 + t) / (1 - t) :=
    (le_div_iff₀ h1t).2 (by linarith [one_sub_mul_exp_two_le_one_add ht0])
  have hy_eq : y = (k : ℝ) * (2 * t) := by
    rw [ht_def]
    field_simp
  calc
    Real.exp y = Real.exp ((k : ℝ) * (2 * t)) := by rw [hy_eq]
    _ = (Real.exp (2 * t)) ^ k := by rw [Real.exp_nat_mul]
    _ ≤ ((1 + t) / (1 - t)) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hstep k

private lemma entropy_bin_scaled' {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hk : 0 < k) :
    b * Real.binEntropy ((a / k) / (b / k)) =
      b * Real.log b - a * Real.log a - (b - a) * Real.log (b - a) := by
  have hb : 0 < b := ha.trans hab
  have hab' : 0 < b - a := sub_pos.mpr hab
  have h₁ : (a / k) / (b / k) = a / b := by field_simp
  have h₂ : 1 - a / b = (b - a) / b := by field_simp
  rw [h₁, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [h₂, Real.log_div ha.ne' hb.ne', Real.log_div hab'.ne' hb.ne']
  field_simp
  ring

private lemma six_mul_sawinPsi_large :
    6 * sawinPsi (11 / 32) (3 / 8) =
      Real.log ((20 : ℝ) ^ 20 * 52 ^ 52 / (11 ^ 11 * 9 ^ 9 * 40 ^ 40 * 12 ^ 12)) := by
  have h1 := entropy_bin_scaled' (a := 11) (b := 20) (k := 32) (by norm_num) (by norm_num) (by norm_num)
  have h2 := entropy_bin_scaled' (a := 40) (b := 52) (k := 32) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2
  have harg₁ : (11 / 32 : ℝ) / (1 - 3 / 8) = 11 / 20 := by norm_num
  have harg₂ : (2 - 2 * (3 / 8) : ℝ) / (2 - 3 / 8) = 10 / 13 := by norm_num
  rw [sawinPsi, harg₁, harg₂, Real.log_div (by positivity) (by positivity)]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  norm_num
  linarith

private lemma seven_mul_sawinPsi_five :
    7 * sawinPsi (6 / 17) (7 / 17) =
      Real.log (((10 : ℝ) ^ 10 * 27 ^ 27 / (6 ^ 6 * 4 ^ 4 * 20 ^ 20 * 7 ^ 7)) ^ 2) := by
  have h1 := entropy_bin_scaled' (a := 6) (b := 10) (k := 17) (by norm_num) (by norm_num) (by norm_num)
  have h2 := entropy_bin_scaled' (a := 20) (b := 27) (k := 17) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2
  have harg₁ : (6 / 17 : ℝ) / (1 - 7 / 17) = 3 / 5 := by norm_num
  have harg₂ : (2 - 2 * (7 / 17) : ℝ) / (2 - 7 / 17) = 20 / 27 := by norm_num
  rw [sawinPsi, harg₁, harg₂, Real.log_pow, Real.log_div (by positivity) (by positivity)]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  norm_num
  linarith

/-- Explicit paper margin from Section 5.2: `η₁₀₈₇ > 0.0029`. -/
theorem eta_1087_gt_point0029 :
    (29 / 10000 : ℝ) < (3 / 16) * (Real.log 1087 - sawinPsi (11 / 32) (3 / 8)) := by
  have hpade := exp_le_pade_pow (y := 58 / 625) (k := 1) (by decide) (by norm_num) (by norm_num)
  have hrat :
      ((1 + (58 / 625 : ℝ) / (2 * (1 : ℕ))) / (1 - (58 / 625 : ℝ) / (2 * (1 : ℕ)))) ^ 1 <
        (1087 : ℝ) ^ 6 / ((20 : ℝ) ^ 20 * 52 ^ 52 / (11 ^ 11 * 9 ^ 9 * 40 ^ 40 * 12 ^ 12)) := by
    norm_num
  have hlt : Real.exp (58 / 625) <
      (1087 : ℝ) ^ 6 / ((20 : ℝ) ^ 20 * 52 ^ 52 / (11 ^ 11 * 9 ^ 9 * 40 ^ 40 * 12 ^ 12)) :=
    hpade.trans_lt hrat
  have hlog := (Real.lt_log_iff_exp_lt (by positivity)).2 hlt
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, ← six_mul_sawinPsi_large] at hlog
  norm_num at hlog
  linarith

/-- Explicit paper margin from Section 5.2: `η₆₂₅ > 0.0206`. -/
theorem eta_625_gt_point0206 :
    (206 / 10000 : ℝ) < (7 / 34) * (Real.log 625 - sawinPsi (6 / 17) (7 / 17)) := by
  have hpade := exp_le_pade_pow (y := 7004 / 10000) (k := 8) (by decide) (by norm_num) (by norm_num)
  have hrat :
      ((1 + (7004 / 10000 : ℝ) / (2 * (8 : ℕ))) / (1 - (7004 / 10000 : ℝ) / (2 * (8 : ℕ)))) ^ 8 <
        (625 : ℝ) ^ 7 / (((10 : ℝ) ^ 10 * 27 ^ 27 / (6 ^ 6 * 4 ^ 4 * 20 ^ 20 * 7 ^ 7)) ^ 2) := by
    norm_num
  have hlt : Real.exp (7004 / 10000) <
      (625 : ℝ) ^ 7 / (((10 : ℝ) ^ 10 * 27 ^ 27 / (6 ^ 6 * 4 ^ 4 * 20 ^ 20 * 7 ^ 7)) ^ 2) :=
    hpade.trans_lt hrat
  have hlog := (Real.lt_log_iff_exp_lt (by positivity)).2 hlt
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, ← seven_mul_sawinPsi_five] at hlog
  norm_num at hlog
  linarith

/-- Uniform exponential decay of `sawinNormalizedError` across `entropyResidualLarge`
for every `q ≥ 1087`. -/
theorem sawinNormalizedError_large_decay {q : ℝ} (hq : 1087 ≤ q) {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) (hd : d ≤ m)
    (hmem : entropyResidualLarge ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :
    sawinNormalizedError q n m d ≤
      2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-sawinLargeMargin q * (n : ℝ)) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hbase := sawinNormalizedError_le_exp_psi hq1 hm hmn hd
  have hpsi := sawinPsi_le_large_max hmem
  have hv : 3 / 8 ≤ 1 - (m : ℝ) / (n : ℝ) := hmem.2
  have hdiff_pos : 0 < Real.log q - sawinPsi (11 / 32) (3 / 8) := by
    have h1 := (Real.lt_log_iff_exp_lt (by norm_num)).2 sawin_entropy_large_maximum.2.1
    have h2 := Real.log_le_log (by norm_num) hq
    linarith
  have hdiff_le : Real.log q - sawinPsi (11 / 32) (3 / 8) ≤
      Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) := by
    linarith
  have hexp_le :
      -((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
          (Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) ≤
        (-sawinLargeMargin q * (n : ℝ)) * Real.log q := by
    unfold sawinLargeMargin
    have hcancel :
        (-(3 / 16 * (Real.log q - sawinPsi (11 / 32) (3 / 8)) / Real.log q) * (n : ℝ)) *
          Real.log q = -((n : ℝ) * (3 / 8) / 2) * (Real.log q - sawinPsi (11 / 32) (3 / 8)) := by
      field_simp [hlogq.ne']
      ring
    rw [hcancel]
    have hprod :
        ((n : ℝ) * (3 / 8) / 2) * (Real.log q - sawinPsi (11 / 32) (3 / 8)) ≤
          ((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
            (Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :=
      mul_le_mul (by nlinarith) hdiff_le hdiff_pos.le (by nlinarith)
    linarith
  calc
    sawinNormalizedError q n m d
        ≤ 2 * (1 + 2 * (n : ℝ) * Real.sqrt q) *
            Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
              (Real.log q - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)))) := hbase
    _ ≤ 2 * (1 + 2 * (n : ℝ) * Real.sqrt q) *
            Real.exp ((-sawinLargeMargin q * (n : ℝ)) * Real.log q) := by
          gcongr
    _ = 2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-sawinLargeMargin q * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hq0, mul_comm (Real.log q)]

/-- Uniform exponential decay of `sawinNormalizedError` across `entropyResidualFive`
for `q = 625`. -/
theorem sawinNormalizedError_five_decay {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) (hd : d ≤ m)
    (hmem : entropyResidualFive ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :
    sawinNormalizedError 625 n m d ≤
      2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) * (625 : ℝ) ^ (-sawinFiveMargin * (n : ℝ)) := by
  have hlogq : 0 < Real.log 625 := Real.log_pos (by norm_num)
  have hbase := sawinNormalizedError_le_exp_psi (q := 625) (by norm_num) hm hmn hd
  have hpsi := sawinPsi_le_five_max hmem
  have hv : 7 / 17 ≤ 1 - (m : ℝ) / (n : ℝ) := (entropyResidualFive_margins hmem).2.2.1
  have hdiff_pos : 0 < Real.log 625 - sawinPsi (6 / 17) (7 / 17) := by
    have h1 := (Real.lt_log_iff_exp_lt (by norm_num)).2 sawin_entropy_five_maximum.2.1
    linarith
  have hdiff_le : Real.log 625 - sawinPsi (6 / 17) (7 / 17) ≤
      Real.log 625 - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) := by
    linarith
  have hexp_le :
      -((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
          (Real.log 625 - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) ≤
        (-sawinFiveMargin * (n : ℝ)) * Real.log 625 := by
    unfold sawinFiveMargin
    have hcancel :
        (-(7 / 34 * (Real.log 625 - sawinPsi (6 / 17) (7 / 17)) / Real.log 625) * (n : ℝ)) *
          Real.log 625 = -((n : ℝ) * (7 / 17) / 2) * (Real.log 625 - sawinPsi (6 / 17) (7 / 17)) := by
      field_simp [hlogq.ne']
      ring
    rw [hcancel]
    have hprod :
        ((n : ℝ) * (7 / 17) / 2) * (Real.log 625 - sawinPsi (6 / 17) (7 / 17)) ≤
          ((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
            (Real.log 625 - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ))) :=
      mul_le_mul (by nlinarith) hdiff_le hdiff_pos.le (by nlinarith)
    linarith
  calc
    sawinNormalizedError 625 n m d
        ≤ 2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) *
            Real.exp (-((n : ℝ) * (1 - (m : ℝ) / (n : ℝ)) / 2) *
              (Real.log 625 - sawinPsi ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)))) := hbase
    _ ≤ 2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) *
            Real.exp ((-sawinFiveMargin * (n : ℝ)) * Real.log 625) := by
          gcongr
    _ = 2 * (1 + 2 * (n : ℝ) * Real.sqrt 625) * (625 : ℝ) ^ (-sawinFiveMargin * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 625)]

/-- The summed Sawin error over all integer degree pairs `(d, m)` in a residual region `R`. -/
noncomputable def sawinRegionSum (q : ℝ) (R : ℝ → ℝ → Prop) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico 2 n, ∑ d ∈ Finset.range (m + 1),
    if R ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) then sawinNormalizedError q n m d else 0

/-- Generic upper bound on `sawinRegionSum` from a uniform per-pair exponential margin `δ`. -/
theorem sawinRegionSum_le {q δ : ℝ} (hq : 0 ≤ q) (R : ℝ → ℝ → Prop) (n : ℕ)
    (hpt : ∀ m ∈ Finset.Ico 2 n, ∀ d ∈ Finset.range (m + 1),
      R ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) →
      sawinNormalizedError q n m d ≤
        2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-δ * (n : ℝ))) :
    sawinRegionSum q R n ≤
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-δ * (n : ℝ))) := by
  set B : ℝ := 2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-δ * (n : ℝ))
  have hB : 0 ≤ B := by
    have hr : 0 ≤ q ^ (-δ * (n : ℝ)) := Real.rpow_nonneg hq _
    positivity
  unfold sawinRegionSum
  calc
    ∑ m ∈ Finset.Ico 2 n, ∑ d ∈ Finset.range (m + 1),
        (if R ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) then sawinNormalizedError q n m d else 0)
        ≤ ∑ m ∈ Finset.Ico 2 n, ∑ _d ∈ Finset.range (m + 1), B := by
          apply Finset.sum_le_sum
          intro m hm
          apply Finset.sum_le_sum
          intro d hd
          split_ifs with hR
          · exact hpt m hm d hd hR
          · exact hB
    _ = ∑ m ∈ Finset.Ico 2 n, ((m + 1 : ℕ) : ℝ) * B := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _m ∈ Finset.Ico 2 n, ((n : ℝ) + 1) * B := by
          apply Finset.sum_le_sum
          intro m hm
          have hmn : m < n := (Finset.mem_Ico.mp hm).2
          have hle : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
            push_cast
            have : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
            linarith
          exact mul_le_mul_of_nonneg_right hle hB
    _ = ((Finset.Ico 2 n).card : ℝ) * (((n : ℝ) + 1) * B) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (((n : ℝ) + 1) * B) := by
          have hcard : ((Finset.Ico 2 n).card : ℝ) ≤ (n : ℝ) := by
            rw [Nat.card_Ico]
            exact_mod_cast Nat.sub_le n 2
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (n : ℝ) * ((n : ℝ) + 1) * B := by ring

/-- Polynomial times exponentially decaying factor tends to `0`. -/
private theorem tendsto_poly_mul_rpow_neg {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (C : ℝ) :
    Tendsto
      (fun n : ℕ =>
        C * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-δ * (n : ℝ)))))
      atTop (nhds 0) := by
  have hq0 : 0 < q := by linarith
  have hc : 0 < δ * Real.log q := mul_pos hδ (Real.log_pos hq)
  have hterm (k : ℕ) :
      Tendsto (fun n : ℕ => ((n : ℝ) ^ k) * Real.exp (-(δ * Real.log q) * (n : ℝ)))
        atTop (nhds 0) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hcomp := h.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    have hscale :
        Tendsto (fun n : ℕ => ((δ * Real.log q) ^ k)⁻¹ *
            ((δ * Real.log q * (n : ℝ)) ^ k * Real.exp (-(δ * Real.log q * (n : ℝ)))))
          atTop (nhds 0) := by
      simpa using hcomp.const_mul ((δ * Real.log q) ^ k)⁻¹
    refine hscale.congr fun n => ?_
    rw [mul_pow (δ * Real.log q), ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero k hc.ne'), one_mul, neg_mul]
  have hrew :
      (fun n : ℕ =>
        C * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (1 + 2 * (n : ℝ) * Real.sqrt q) * q ^ (-δ * (n : ℝ))))) =
      fun n : ℕ =>
        (2 * C) * ((n : ℝ) ^ 1 * Real.exp (-(δ * Real.log q) * (n : ℝ))) +
        (2 * C * (1 + 2 * Real.sqrt q)) * ((n : ℝ) ^ 2 * Real.exp (-(δ * Real.log q) * (n : ℝ))) +
        (4 * C * Real.sqrt q) * ((n : ℝ) ^ 3 * Real.exp (-(δ * Real.log q) * (n : ℝ))) := by
    funext n
    rw [Real.rpow_def_of_pos hq0]
    have hexp : Real.log q * (-δ * (n : ℝ)) = -(δ * Real.log q) * (n : ℝ) := by ring
    rw [hexp]
    ring
  rw [hrew]
  have h1 := (hterm 1).const_mul (2 * C)
  have h2 := (hterm 2).const_mul (2 * C * (1 + 2 * Real.sqrt q))
  have h3 := (hterm 3).const_mul (4 * C * Real.sqrt q)
  simpa using (h1.add h2).add h3

/-! ## Section 5: Clean `SawinProgressionInput` and Theorem 5.3 / Theorem 1.1(3) assembly -/

/-- Explicit analytic interface for Section 5 (Sawin, *Acta Math.* 2024, Theorem 1.7
combined with the Section 2–4 mark-to-progression reduction and Bonferroni block sieve).

There are zero global axioms: this structure states the exact analytic inequality
that links the empirical relative error `OddTwin.relativeError` on a finite field `F`
to the verified Schur–Weyl sum `sawinRegionSum` on the residual region `R`.

For every tolerance `ε > 0` (reflecting the iterated choice of small sieve parameter
`κ` and deconvolution cutoff `η` in Section 5.2), there exists a constant `C ≥ 0` such
that for all sufficiently large `n`, uniformly over all unit slopes `slope : Fˣ` and
all admissible nonzero shifts `h ∈ admissibleShift F n slope`, the relative error is
bounded by `ε` plus `C · q^{ε n}` times `sawinRegionSum q R n`. -/
structure SawinProgressionInput (F : Type*) [Field F] [Fintype F]
    (R : ℝ → ℝ → Prop) : Prop where
  /-- Uniform bound reducing `OddTwin.relativeError` to the residual Sawin sum. -/
  uniform_reduction :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤
          ε + C * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) *
            sawinRegionSum (Fintype.card F : ℝ) R n

/-- General assembly theorem: whenever a residual region `R` has a uniform positive
exponential Sawin margin `δ > 0`, `SawinProgressionInput F R` implies `OddTwin.E F = 0`. -/
theorem E_eq_zero_of_sawin_margin (F : Type*) [Field F] [Fintype F]
    (R : ℝ → ℝ → Prop)
    {δ : ℝ} (hδ : 0 < δ)
    (hpt : ∀ (n m d : ℕ), 2 ≤ m → m < n → d ≤ m →
      R ((d : ℝ) / (n : ℝ)) (1 - (m : ℝ) / (n : ℝ)) →
      sawinNormalizedError (Fintype.card F : ℝ) n m d ≤
        2 * (1 + 2 * (n : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
          (Fintype.card F : ℝ) ^ (-δ * (n : ℝ)))
    (hinput : SawinProgressionInput F R) :
    OddTwin.E F = 0 := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hE_le : ∀ η : ℝ, 0 < η → OddTwin.E F ≤ ENNReal.ofReal η := by
    intro η hη
    let ε : ℝ := min (η / 2) (δ / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_η : ε ≤ η / 2 := min_le_left _ _
    have hε_δ : ε ≤ δ / 2 := min_le_right _ _
    obtain ⟨C, hC, hev⟩ := hinput.uniform_reduction ε hε_pos
    have hlim := tendsto_poly_mul_rpow_neg (q := (Fintype.card F : ℝ)) (δ := δ / 2)
      hq1 (by linarith) C
    have htail : ∀ᶠ n : ℕ in atTop,
        C * ((n : ℝ) * ((n : ℝ) + 1) *
          (2 * (1 + 2 * (n : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
            (Fintype.card F : ℝ) ^ (-(δ / 2) * (n : ℝ)))) < η / 2 := by
      have hmem := (Metric.tendsto_atTop.mp hlim) (η / 2) (by linarith)
      obtain ⟨N, hN⟩ := hmem
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hbound : ∀ᶠ n : ℕ in atTop, uniformRelativeError F n ≤ ENNReal.ofReal η := by
      filter_upwards [hev, htail] with n hred ht
      unfold uniformRelativeError
      refine iSup₂_le fun slope h => ?_
      apply ENNReal.ofReal_le_ofReal
      have hrel := hred slope h.val h.property
      have hsum : sawinRegionSum (Fintype.card F : ℝ) R n ≤
          (n : ℝ) * ((n : ℝ) + 1) *
            (2 * (1 + 2 * (n : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
              (Fintype.card F : ℝ) ^ (-δ * (n : ℝ))) :=
        sawinRegionSum_le hq0.le R n fun m hm d hd hR =>
          hpt n m d (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) hR
      have hpow_le :
          (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) * (Fintype.card F : ℝ) ^ (-δ * (n : ℝ)) ≤
            (Fintype.card F : ℝ) ^ (-(δ / 2) * (n : ℝ)) := by
        rw [← Real.rpow_add hq0]
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        nlinarith
      have hmul :
          C * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) * sawinRegionSum (Fintype.card F : ℝ) R n ≤
            C * ((n : ℝ) * ((n : ℝ) + 1) *
              (2 * (1 + 2 * (n : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
                (Fintype.card F : ℝ) ^ (-(δ / 2) * (n : ℝ)))) := by
        calc
          C * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) * sawinRegionSum (Fintype.card F : ℝ) R n
              ≤ C * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) *
                  ((n : ℝ) * ((n : ℝ) + 1) *
                    (2 * (1 + 2 * (n : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
                      (Fintype.card F : ℝ) ^ (-δ * (n : ℝ)))) := by
                gcongr
          _ = C * ((n : ℝ) * ((n : ℝ) + 1) *
                (2 * (1 + 2 * (n : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
                  ((Fintype.card F : ℝ) ^ (ε * (n : ℝ)) *
                    (Fintype.card F : ℝ) ^ (-δ * (n : ℝ))))) := by ring
          _ ≤ C * ((n : ℝ) * ((n : ℝ) + 1) *
                (2 * (1 + 2 * (n : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
                  (Fintype.card F : ℝ) ^ (-(δ / 2) * (n : ℝ)))) := by
                gcongr
      linarith
    exact Filter.limsup_le_of_le (by isBoundedDefault) hbound
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  exact hE_le (η : ℝ) (NNReal.coe_pos.mpr hη)

/-- **Theorem 5.3(1) (Large odd prime powers `q ≥ 1087`).**
For any finite field `F` of cardinality `q ≥ 1087`, `SawinProgressionInput F entropyResidualLarge`
implies `OddTwin.E F = 0`. -/
theorem theorem_5_3_large_odd (F : Type*) [Field F] [Fintype F]
    (hq : 1087 ≤ Fintype.card F)
    (hinput : SawinProgressionInput F entropyResidualLarge) :
    OddTwin.E F = 0 := by
  have hqR : (1087 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  exact E_eq_zero_of_sawin_margin F entropyResidualLarge (sawinLargeMargin_pos hqR)
    (fun n m d hm hmn hd hmem => sawinNormalizedError_large_decay hqR hm hmn hd hmem)
    hinput

/-- **Theorem 5.3(2) (Characteristic-five prime power `q = 625`).**
For any finite field `F` of cardinality `625`, `SawinProgressionInput F entropyResidualFive`
implies `OddTwin.E F = 0`. -/
theorem theorem_5_3_char_five_625 (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = 625)
    (hinput : SawinProgressionInput F entropyResidualFive) :
    OddTwin.E F = 0 := by
  have hqR : (Fintype.card F : ℝ) = 625 := by exact_mod_cast hq
  exact E_eq_zero_of_sawin_margin F entropyResidualFive sawinFiveMargin_pos
    (fun n m d hm hmn hd hmem => by
      rw [hqR]
      exact sawinNormalizedError_five_decay hm hmn hd hmem)
    hinput

/-- **Theorem 1.1(3) unified statement:** for every finite field `F` with `|F| ≥ 1087`
or `|F| = 625`, supplying the corresponding Section 5 Sawin progression input yields
`OddTwin.E F = 0`. -/
theorem theorem_1_1_part3 (F : Type*) [Field F] [Fintype F]
    (hcase : (1087 ≤ Fintype.card F ∧ SawinProgressionInput F entropyResidualLarge) ∨
      (Fintype.card F = 625 ∧ SawinProgressionInput F entropyResidualFive)) :
    OddTwin.E F = 0 := by
  rcases hcase with ⟨hq, hi⟩ | ⟨hq, hi⟩
  · exact theorem_5_3_large_odd F hq hi
  · exact theorem_5_3_char_five_625 F hq hi

/-- **Exact `v = 3/8` boundary-overlap closure:** there exist `ε > 0` and a strict threshold
`M < log 1087` such that every point in `PostSieveOrdered u v` is either deleted by
`UpperLeftDeleted` or `PGL2Deleted`, or satisfies exact vanishing of the below-`3/8`
bilinear kernel `section5Kernel (1/3) (below38Profile ε) u v = 0`, or else lies in the
`ε`-thickened residual trapezoid with `sawinPsi u v ≤ M < log 1087`. -/
theorem exists_below38_thickening_cover :
    ∃ ε > (0 : ℝ), ∃ M : ℝ, M < Real.log 1087 ∧
      ∀ u v : ℝ, PostSieveOrdered u v →
        UpperLeftDeleted u v ∨ PGL2Deleted u v ∨
          section5Kernel (1 / 3) (below38Profile ε) u v = 0 ∨
          (entropyResidual u v ∧ 3 / 8 - ε ≤ v ∧ sawinPsi u v ≤ M) := by
  let edgePsi : ℝ → ℝ := fun v => sawinPsi ((1 + v) / 4) v
  have hcont_bin : ∀ x : ℝ, x ≠ 0 → 1 - x ≠ 0 → ContinuousAt Real.binEntropy x := by
    intro x hx0 hx1
    have heq : Real.binEntropy = fun t : ℝ => -t * Real.log t + -(1 - t) * Real.log (1 - t) := by
      funext t
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    rw [heq]
    refine (continuousAt_id.neg.mul (Real.continuousAt_log hx0)).add ?_
    exact (continuousAt_const.sub continuousAt_id).neg.mul
      ((Real.continuousAt_log hx1).comp (continuousAt_const.sub continuousAt_id))
  have hcont : ContinuousAt edgePsi (3 / 8) := by
    unfold edgePsi sawinPsi
    have hc1 : ContinuousAt (fun v : ℝ => 2 / v) (3 / 8) :=
      continuousAt_const.div continuousAt_id (by norm_num)
    have hc2 : ContinuousAt (fun v : ℝ => (1 - v) * Real.binEntropy (((1 + v) / 4) / (1 - v))) (3 / 8) := by
      refine (continuousAt_const.sub continuousAt_id).mul ?_
      refine ContinuousAt.comp (hcont_bin _ (by norm_num) (by norm_num)) ?_
      exact ((continuousAt_const.add continuousAt_id).div_const 4).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hc3 : ContinuousAt (fun v : ℝ => (2 - v) * Real.binEntropy ((2 - 2 * v) / (2 - v))) (3 / 8) := by
      refine (continuousAt_const.sub continuousAt_id).mul ?_
      refine ContinuousAt.comp (hcont_bin _ (by norm_num) (by norm_num)) ?_
      exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    exact hc1.mul (hc2.add hc3)
  have hpsi_lt : sawinPsi (11 / 32) (3 / 8) < Real.log 1087 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 sawin_entropy_large_maximum.2.1
  let M : ℝ := (sawinPsi (11 / 32) (3 / 8) + Real.log 1087) / 2
  have hM_gt : sawinPsi (11 / 32) (3 / 8) < M := by dsimp [M]; linarith
  have hM_lt : M < Real.log 1087 := by dsimp [M]; linarith
  have hedge_val : edgePsi (3 / 8) = sawinPsi (11 / 32) (3 / 8) := by
    dsimp [edgePsi]
    norm_num
  have hdist_pos : 0 < M - edgePsi (3 / 8) := by rw [hedge_val]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (M - edgePsi (3 / 8)) hdist_pos
  let ε : ℝ := min (δ / 2) (1 / 48)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_δ : ε ≤ δ / 2 := min_le_left _ _
  have hε_48 : ε ≤ 1 / 48 := min_le_right _ _
  refine ⟨ε, hε_pos, M, hM_lt, fun u v hp => ?_⟩
  by_cases h1 : 4 * u - 1 < v
  · exact Or.inl h1
  by_cases h2 : (3 - 2 * u) / 5 < v
  · exact Or.inr (Or.inl h2)
  by_cases h3 : v ≤ 3 / 8 - ε
  · refine Or.inr (Or.inr (Or.inl ?_))
    exact section5Kernel_eq_zero_below ε u v ⟨hp.1, hp.2.1.trans h3⟩ ⟨hp.1.trans hp.2.1, h3⟩
  have hres : entropyResidual u v := ⟨hp.1, hp.2.1, not_lt.mp h1, not_lt.mp h2⟩
  have hv_ge : 3 / 8 - ε ≤ v := (not_le.mp h3).le
  refine Or.inr (Or.inr (Or.inr ⟨hres, hv_ge, ?_⟩))
  by_cases hv38 : 3 / 8 ≤ v
  · exact (sawinPsi_le_large_max ⟨hres, hv38⟩).trans hM_gt.le
  · have hv_lt : v < 3 / 8 := not_le.mp hv38
    have hv_gt13 : 1 / 3 < v := by linarith
    have hv_pos : 0 < v := by linarith
    have h1v_pos : 0 < 1 - v := by linarith
    have hu_edge : (1 + v) / 4 ≤ u := by linarith [hres.2.2.1]
    have h_edge_ge_half : (2 : ℝ)⁻¹ ≤ ((1 + v) / 4) / (1 - v) := by
      rw [le_div_iff₀ h1v_pos]
      linarith
    have h_u_le_one : u / (1 - v) ≤ 1 := by
      rw [div_le_one h1v_pos]
      linarith [hres.2.1, hv_lt]
    have h_rat_le : ((1 + v) / 4) / (1 - v) ≤ u / (1 - v) :=
      div_le_div_of_nonneg_right hu_edge h1v_pos.le
    have h_edge_le_one : ((1 + v) / 4) / (1 - v) ≤ 1 := h_rat_le.trans h_u_le_one
    have hH_le : Real.binEntropy (u / (1 - v)) ≤ Real.binEntropy (((1 + v) / 4) / (1 - v)) := by
      rcases eq_or_lt_of_le h_rat_le with heq | hlt
      · rw [heq]
      · exact (Real.binEntropy_strictAntiOn
          ⟨h_edge_ge_half, h_edge_le_one⟩ ⟨h_edge_ge_half.trans hlt.le, h_u_le_one⟩ hlt).le
    have hpsi_le_edge : sawinPsi u v ≤ edgePsi v := by
      unfold edgePsi sawinPsi
      gcongr
    have hclose : dist v (3 / 8) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have hval_lt : edgePsi v < M := by
      have hd := hδ hclose
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self (edgePsi v - edgePsi (3 / 8))).trans_lt hd]
    exact hpsi_le_edge.trans hval_lt.le

end OddTwin.Certs.Section5
