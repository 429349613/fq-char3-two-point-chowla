module

public import OddTwin.Core.Prop69CubicHyperbolaBridge
public import OddTwin.Core.Prop69OddUniformQuadraticCount
public import OddTwin.Core.Prop69Specialization
public import OddTwin.Core.Prop69Genericity
public import OddTwin.Core.Prop69DistinctRootCounterexample
public import OddTwin.Core.Prop69DifferentSquarefreeShift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Repaired Section 6.5 / Proposition 6.9 Main Formalization

Unifies the repaired mathematical statements for Section 6.5 / Proposition 6.9
on Mathlib `K[X]` types and connects them with the existing verified modules
(`Prop69CubicHyperbolaBridge`, `Prop69OddUniformQuadraticCount`,
`Prop69Specialization`, `Prop69Genericity`, `Prop69DistinctRootCounterexample`,
and `Prop69DifferentSquarefreeShift`):

  (a) Exact squarefree cubic discriminant formula `4 * H'(s)^3 - 108 * H(s)^2`,
      fiber distinct-root dichotomy, and exact signed Euler counts `1 + N_H`
      (giving `5 ≠ 7` at `(0,0)` and `7 ≠ 9` at `(1,1)` for `H = 2T^3 + T`,
      contrasted with `1 + 6 = 7` for `H = 2T^3 + 1`);
  (b) General-degree squarefree counterexample `H_n(T) = T^n + (T - 1)^n` over
      ANY field with `(n : K) ≠ 0` (`n ≥ 3`), proved squarefree via an explicit
      polynomial Bézout identity without assuming algebraic closure, while
      `T^n` and `(T - 1)^n` each have only `1` distinct root (`1 + 1 < n`),
      alongside the generic-position repair off `lowRootLocus`;
  (c) Unified finite-field cubic hyperbola bounds `|S(1,1)| ≤ 10 * q^2` for all
      odd finite fields and `|S(1,1)| ≤ 6 * q^2` in characteristic `≥ 5`, together
      with their `O(1/q)` ambient normalizations.
-/

@[expose] public section

open Polynomial
open OddTwin.Prop69Incidence OddTwin.Prop69Specialization OddTwin.Prop69AlgebraCert
open OddTwin.Prop69DistinctRootCounterexample OddTwin.Prop69DifferentSquarefreeShift
open OddTwin.Prop69Genericity OddTwin.Prop69CubicHyperbolaBridge
open OddTwin.Prop69OddUniformQuadraticCount OddTwin.Prop69PositiveMarkKummerEtale
open OddTwin.Prop69FiniteFieldSignedCoordinateSum

namespace OddTwin.Prop69RepairedMain

/-! ## Part (a): Exact Squarefree Cubic Discriminant and Signed Euler Count -/

section CubicDiscriminantAndEuler

variable {K : Type*} [Field K]

/-- Exact projection-fiber cubic discriminant `4 * H'(s)^3 - 108 * H(s)^2`
for an arbitrary polynomial shift `H : K[X]` and base point `s : K`. -/
theorem repaired_cubic_projection_discr (H : K[X]) (s : K) :
    (projectionFiberCubic H s).discr =
      4 * (H.derivative.eval s) ^ 3 - 108 * (H.eval s) ^ 2 :=
  projectionFiberCubic_discr H s

open scoped Classical in
/-- Over a characteristic-zero field, for any squarefree shift `H`, every
splitting projection fiber has `2` distinct roots when `4 * H'(s)^3 - 108 * H(s)^2 = 0`
and `3` distinct roots otherwise. -/
theorem repaired_cubic_fiber_distinct_root_count [CharZero K] {H : K[X]}
    (hH : Squarefree H) (s : K) (hS : (projectionFiberCubic H s).toPoly.Splits) :
    (projectionFiberCubic H s).roots.toFinset.card =
      if 4 * (H.derivative.eval s) ^ 3 - 108 * (H.eval s) ^ 2 = 0 then 2 else 3 := by
  rw [← projectionFiberCubic_discr]
  exact projectionFiberCubic_distinct_root_count hH s hS

/-- Exact signed Euler count formula for a squarefree cubic shift with `N_H`
distinct zeros of `Δ_H(s) = 4 H'(s)^3 - 108 H(s)^2`:
  - projection curve: `χ_c(C) = 3(1 - N_H) + 2 N_H = 3 - N_H`;
  - discriminant intersection (deleting the `3` roots of `H`): `χ_c(D_F ∩ D_G) = -N_H`;
  - inclusion-exclusion on `U_{3,0,0}`: `χ_c(U_{3,0,0}) = -(1 + N_H)`;
  - signed Euler count: `(-1)^3 χ_c(U_{3,0,0}) = 1 + N_H`. -/
theorem repaired_cubic_signed_euler_formula (N_H : ℤ) :
    let chi_curve : ℤ := 3 * (1 - N_H) + 2 * N_H
    let chi_DF_DG : ℤ := chi_curve - 3
    let chi_U300 : ℤ := 1 - 1 - 1 + chi_DF_DG
    chi_curve = 3 - N_H ∧
    chi_DF_DG = -N_H ∧
    chi_U300 = -(1 + N_H) ∧
    (-1 : ℤ) ^ 3 * chi_U300 = 1 + N_H := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Exact combinatorial identity `C(r, 2) = 3 - 2 · 1_{r ≤ 2} - 1_{r = 1}`
for the distinct-root count `r ∈ {1, 2, 3}` of a monic cubic, used in the
`(e₁, e₂) = (1, 1)` expansion of Prop 6.9(3). -/
theorem repaired_cubic_choose_two_strata (r : ℕ) (h1 : 1 ≤ r) (h3 : r ≤ 3) :
    (Nat.choose r 2 : ℤ) =
      3 - (if r ≤ 2 then (2 : ℤ) else 0) - (if r = 1 then (1 : ℤ) else 0) := by
  interval_cases r <;> decide

/-- Exact specialization to `H(T) = 2T^3 + T` over an algebraically closed field
of characteristic zero:
  1. `4 H'(s)^3 - 108 H(s)^2 = 4(6s^2 - 1)^2(3s^2 + 1)` has exactly `N_H = 4`
     distinct zeros (whereas `altShift K = 2T^3 + 1` has `6` distinct zeros);
  2. `disc(H - (T - r)^3) = -(6r^2 - 1)^2(3r^2 + 4)`;
  3. The signed Euler counts `(-1)^3 χ_c(U_{3,0,0}) = 5` and `(-1)^3 χ_c(U_{3,1,1}) = 7`
     strictly differ from the naive generating-series coefficients `7` and `9`. -/
theorem repaired_cubic_counterexample_package [CharZero K] [IsAlgClosed K] :
    (∀ s : K, (projectionFiberCubic (counterexampleShift K) s).discr =
      4 * (6 * s ^ 2 - 1) ^ 2 * (3 * s ^ 2 + 1)) ∧
    (∀ r : K, (counterexampleShift K - (X - C r) ^ 3).discr =
      -(6 * r ^ 2 - 1) ^ 2 * (3 * r ^ 2 + 4)) ∧
    (∃ E : Finset K, E.card = 4 ∧
      ∀ s : K, s ∈ E ↔ 4 * ((counterexampleShift K).derivative.eval s) ^ 3 -
        108 * ((counterexampleShift K).eval s) ^ 2 = 0) ∧
    ({s : K | (projectionFiberCubic (altShift K) s).discr = 0} : Set K).ncard = 6 ∧
    (((1 + (4 : ℤ) : ℤ) : ℚ) ≠ PowerSeries.coeff 3 publishedCubicZeroMarkSeries) ∧
    ((((-1 : ℤ) ^ 3 * (9 - 6 - 6 - 3 - 3 + 4 * (-4) + 2 * 4 + 2 * 4 + 2 : ℤ)) : ℚ) ≠
      PowerSeries.coeff 3 publishedCubicPositiveMarkSeries) := by
  refine ⟨counterexample_discriminant_eval, ?_, ?_, altShift_exceptional_count, ?_, ?_⟩
  · intro r
    exact cubic_triple_root_discriminant r
  · obtain ⟨E, hcard, hmem⟩ := counterexample_exceptional_base_count (K := K)
    refine ⟨E, hcard, fun s => ?_⟩
    rw [hmem s, projectionFiberCubic_discr]
  · rw [published_cubic_zero_mark_coefficient]
    norm_num
  · rw [published_cubic_positive_mark_coefficient]
    norm_num

end CubicDiscriminantAndEuler

/-! ## Part (b): Arbitrary-Degree Squarefree Counterexample `H_n(T) = T^n + (T - 1)^n` -/

section GeneralDegreeCounterexample

variable {K : Type*} [Field K]

/-- The general-degree counterexample shift `H_n(T) = T^n + (T - 1)^n` in `K[X]`. -/
noncomputable def generalDegreeShift (K : Type*) [Field K] (n : ℕ) : K[X] :=
  X ^ n + (X - 1) ^ n

/-- Exact formal derivative `H_n'(T) = n · (T^{n-1} + (T - 1)^{n-1})` in `K[X]`. -/
theorem generalDegreeShift_derivative (n : ℕ) (hn : 1 ≤ n) :
    (generalDegreeShift K n).derivative =
      C (n : K) * (X ^ (n - 1) + (X - 1) ^ (n - 1)) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold generalDegreeShift
    simp only [Nat.add_sub_cancel, derivative_add, derivative_pow_succ, derivative_X,
      derivative_sub, derivative_one, sub_zero, mul_one, Nat.cast_add, Nat.cast_one]
    ring

/-- Explicit polynomial Bézout identity proving `H_n(T) = T^n + (T - 1)^n` is
separable and squarefree over ANY field `K` with `(n : K) ≠ 0` (`char K ∤ n`),
without assuming algebraic closure or `char K ≠ 2`. -/
theorem generalDegreeShift_separable_and_squarefree (n : ℕ) (hn : 1 ≤ n)
    (hchar : (n : K) ≠ 0) :
    (generalDegreeShift K n).Separable ∧ Squarefree (generalDegreeShift K n) := by
  cases n with
  | zero => omega
  | succ m =>
    have hcop1 : IsCoprime (X : K[X]) (1 - X) := ⟨1, 1, by ring⟩
    have hcopPow : IsCoprime ((X : K[X]) ^ m) ((1 - X) ^ m) :=
      (hcop1.pow_left (m := m)).pow_right (n := m)
    obtain ⟨p, q, hpq⟩ := hcopPow
    let D : K[X] := X ^ m + (X - 1) ^ m
    have hneg : (1 - X : K[X]) ^ m = (-1 : K[X]) ^ m * (X - 1) ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    have helim1 : (1 - X) * D + generalDegreeShift K (m + 1) = X ^ m := by
      unfold D generalDegreeShift
      simp only [pow_succ]
      ring
    have helim2 : X * D - generalDegreeShift K (m + 1) = (X - 1) ^ m := by
      unfold D generalDegreeShift
      simp only [pow_succ]
      ring
    let q' : K[X] := q * (-1 : K[X]) ^ m
    have hcomb : p * X ^ m + q' * (X - 1) ^ m = 1 := by
      dsimp only [q']
      calc
        p * X ^ m + q * (-1) ^ m * (X - 1) ^ m
            = p * X ^ m + q * ((-1) ^ m * (X - 1) ^ m) := by ring
        _ = p * X ^ m + q * (1 - X) ^ m := by rw [← hneg]
        _ = 1 := hpq
    have hbezD : (p - q') * generalDegreeShift K (m + 1) +
        (p * (1 - X) + q' * X) * D = 1 := by
      rw [← helim1, ← helim2] at hcomb
      linear_combination hcomb
    have hder : (generalDegreeShift K (m + 1)).derivative = C ((m + 1 : ℕ) : K) * D := by
      simpa [D] using generalDegreeShift_derivative (K := K) (m + 1) (by omega)
    have hinv : C ((m + 1 : ℕ) : K)⁻¹ * C ((m + 1 : ℕ) : K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (by exact_mod_cast hchar), map_one]
    have hsep : (generalDegreeShift K (m + 1)).Separable := by
      rw [separable_def']
      refine ⟨p - q', (p * (1 - X) + q' * X) * C ((m + 1 : ℕ) : K)⁻¹, ?_⟩
      rw [hder]
      calc
        (p - q') * generalDegreeShift K (m + 1) +
            (p * (1 - X) + q' * X) * C ((m + 1 : ℕ) : K)⁻¹ * (C ((m + 1 : ℕ) : K) * D)
            = (p - q') * generalDegreeShift K (m + 1) +
              (p * (1 - X) + q' * X) * (C ((m + 1 : ℕ) : K)⁻¹ * C ((m + 1 : ℕ) : K)) * D := by ring
        _ = (p - q') * generalDegreeShift K (m + 1) + (p * (1 - X) + q' * X) * D := by
              rw [hinv, mul_one]
        _ = 1 := hbezD
    exact ⟨hsep, hsep.squarefree⟩

/-- **General-degree root-count obstruction (Repaired Prop 6.9(3))**:
Over ANY field `K` with `(n : K) ≠ 0` and `n ≥ 3`, the shift
`H_n(T) = T^n + (T - 1)^n` is separable and squarefree, yet its monic degree-`n`
summands `F = T^n` and `G = (T - 1)^n` each have only `1` distinct root
(`1 + 1 = 2 < n`). -/
theorem generalDegreeShift_root_obstruction [DecidableEq K] (n : ℕ) (hn : 3 ≤ n)
    (hchar : (n : K) ≠ 0) :
    let F : K[X] := X ^ n
    let G : K[X] := (X - 1) ^ n
    F.Monic ∧ G.Monic ∧ F.natDegree = n ∧ G.natDegree = n ∧
    F + G = generalDegreeShift K n ∧
    Squarefree (F + G) ∧
    F.roots.toFinset = {0} ∧ G.roots.toFinset = {1} ∧
    F.roots.toFinset.card + G.roots.toFinset.card = 2 ∧
    F.roots.toFinset.card + G.roots.toFinset.card < n := by
  have hn0 : n ≠ 0 := by omega
  have hsq : Squarefree (generalDegreeShift K n) :=
    (generalDegreeShift_separable_and_squarefree (K := K) n (by omega) hchar).2
  have hFroots : ((X : K[X]) ^ n).roots.toFinset = ({0} : Finset K) := by
    rw [roots_pow, Multiset.toFinset_nsmul _ _ hn0, roots_X]
    rfl
  have hGroots : ((X - 1 : K[X]) ^ n).roots.toFinset = ({1} : Finset K) := by
    rw [roots_pow, Multiset.toFinset_nsmul _ _ hn0, show (X - 1 : K[X]) = X - C (1 : K) by simp,
      roots_X_sub_C]
    rfl
  dsimp only
  refine ⟨monic_X.pow n, ?_, by simp, ?_, rfl, hsq, hFroots, hGroots, ?_, ?_⟩
  · simpa using (monic_X_sub_C (1 : K)).pow n
  · rw [show (X - 1 : K[X]) = X - C (1 : K) by simp, natDegree_pow, natDegree_X_sub_C, mul_one]
  · rw [hFroots, hGroots]
    simp
  · rw [hFroots, hGroots]
    simp only [Finset.card_singleton]
    omega

open scoped Classical in
/-- Generic-position repair (re-exported from `Prop69Genericity`):
while mere squarefreeness of `H` fails to enforce `r(F) + r(H - F) ≥ n`
(by `generalDegreeShift_root_obstruction` and `squarefree_cubic_shift_two_distinct_roots`),
avoiding the nonzero Zariski bad locus `lowRootLocus k n` DOES restore
`n ≤ F.roots.toFinset.card + G.roots.toFinset.card`. -/
theorem generic_position_restores_root_bound {k : Type*} [Field k] [Algebra k K]
    (n : ℕ) {F G : K[X]} (hF : F.Splits) (hG : G.Splits) (hmF : F.Monic) (hmG : G.Monic)
    (hdF : F.natDegree ≤ n) (hdG : G.natDegree ≤ n)
    (hH : MvPolynomial.aeval (fun i : Fin n ↦ (F + G).coeff i.val) (lowRootLocus k n) ≠ 0) :
    n ≤ F.roots.toFinset.card + G.roots.toFinset.card :=
  distinct_root_sum_ge_off_lowRootLocus (k := k) n hF hG hmF hmG hdF hdG hH

end GeneralDegreeCounterexample

/-! ## Part (c): Unified Finite-Field Cubic Hyperbola Bounds -/

section FiniteFieldCubicHyperbola

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Unified all-odd finite-field cubic hyperbola bound `|S(1,1)| ≤ 10 * q^2`
for `n = 3, e₁ = e₂ = 1, H = 2T^3 + T`, paired with the cover-minus-base count identity. -/
theorem repaired_cubic_hyperbola_S11_all_odd (h₂ : ringChar K ≠ 2) :
    (Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ) = S11 K ∧
    |(Nat.card (TotalCoverPoints K) : ℤ) - (Nat.card (OpenHom K K) : ℤ)| ≤
      10 * (Fintype.card K : ℤ) ^ 2 ∧
    |S11 K| ≤ 10 * (Fintype.card K : ℤ) ^ 2 :=
  ⟨cover_minus_base_S11 h₂,
   cover_minus_base_uniform_quadratic_bound h₂,
   S11_bound_all_odd h₂⟩

/-- Sharper finite-field cubic hyperbola bound `|S(1,1)| ≤ 6 * q^2` in characteristic `≥ 5`. -/
theorem repaired_cubic_hyperbola_S11_char_ge_five (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    |S11 K| ≤ 6 * (Fintype.card K : ℤ) ^ 2 :=
  S11_bound_nonternary h₂ h₃

/-- Ambient-normalized `O(1/q)` finite-field cubic hyperbola bounds:
`≤ 10 / q` for all odd finite fields and `≤ 6 / q` in characteristic `≥ 5`. -/
theorem repaired_cubic_hyperbola_S11_normalized_all_odd (h₂ : ringChar K ≠ 2) :
    |(S11 K : ℚ) / (Fintype.card K : ℚ) ^ 3| ≤ 10 / (Fintype.card K : ℚ) :=
  S11_ambient_normalized h₂

theorem repaired_cubic_hyperbola_S11_normalized_char_ge_five
    (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    |(S11 K : ℚ) / (Fintype.card K : ℚ) ^ 3| ≤ 6 / (Fintype.card K : ℚ) := by
  have hq : (0 : ℚ) < Fintype.card K := by positivity
  have h : |(S11 K : ℚ)| ≤ 6 * (Fintype.card K : ℚ) ^ 2 := by
    exact_mod_cast S11_bound_nonternary (K := K) h₂ h₃
  rw [abs_div, abs_of_pos (pow_pos hq _)]
  apply (div_le_div_iff₀ (pow_pos hq _) hq).mpr
  have hm := mul_le_mul_of_nonneg_right h hq.le
  nlinarith

end FiniteFieldCubicHyperbola

end OddTwin.Prop69RepairedMain
