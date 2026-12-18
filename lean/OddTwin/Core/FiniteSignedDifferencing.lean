module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Finite signed differencing with arbitrary period blocks

The group theorem removes one bounded periodic factor at each differencing
step. It is independent of the construction of the polynomial periods and
of any estimate for the final complete residue-field character sum.
-/

@[expose] public section

open scoped BigOperators NNRat
open Finset

namespace OddTwin.FiniteSignedDifferencing

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- Multiplicative additive difference, with the translated factor first. -/
def difference (a : G) (f : G → ℂ) (x : G) : ℂ :=
  f (x+a) * (starRingEnd ℂ) (f x)

theorem difference_mul (a : G) (f g : G → ℂ) (x : G) :
    difference a (fun y => f y * g y) x = difference a f x * difference a g x := by
  simp only [difference, map_mul]
  ring

/-- Perform the differences in the order `0, 1, ..., r-1`. -/
def iteratedDifference : {r : ℕ} → (Fin r → G) → (G → ℂ) → G → ℂ
  | 0, _, f => f
  | _+1, a, f => iteratedDifference (fun i => a i.succ) (difference (a 0) f)

@[simp] theorem iteratedDifference_zero (a : Fin 0 → G) (f : G → ℂ) :
    iteratedDifference a f = f := rfl

theorem iteratedDifference_succ {r : ℕ} (a : Fin (r+1) → G) (f : G → ℂ) :
    iteratedDifference a f =
      iteratedDifference (fun i => a i.succ) (difference (a 0) f) := rfl

theorem difference_norm_le_one (a : G) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : G) :
    ‖difference a f x‖ ≤ 1 := by
  rw [difference, Complex.norm_mul, Complex.norm_conj]
  calc
    _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)
    _ ≤ _ := by simpa using hf x

theorem iteratedDifference_norm_le_one {r : ℕ} (a : Fin r → G) {f : G → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : G) : ‖iteratedDifference a f x‖ ≤ 1 := by
  induction r generalizing f with
  | zero => exact hf x
  | succ r ih =>
    exact ih (fun i => a i.succ) (difference_norm_le_one (a 0) hf)

variable [Fintype G]

private theorem expect_translate {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A]
    (a : G) (f : G → A) : (𝔼 x : G, f (x+a)) = 𝔼 x : G, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ => rfl

private theorem conj_expect {H : Type*} [Fintype H] (f : H → ℂ) :
    (starRingEnd ℂ) (𝔼 h, f h) = 𝔼 h, (starRingEnd ℂ) (f h) := by
  simp [Fintype.expect_eq_sum_div_card, map_div₀]

private theorem re_expect {H : Type*} [Fintype H] (f : H → ℂ) :
    (𝔼 h, f h).re = 𝔼 h, (f h).re :=
  map_expect (Complex.reCLM.toLinearMap.restrictScalars ℚ≥0) _ _

private theorem expect_sq_bound {H : Type*} [Fintype H] [Nonempty H] (a : H → ℝ) :
    (𝔼 h, a h)^2 ≤ 𝔼 h, (a h)^2 := by
  simpa only [one_mul, one_pow, Fintype.expect_one] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ : H => (1 : ℝ)) a

private theorem weighted_sq_bound (w f : G → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖𝔼 x, w x * f x‖^2 ≤ 𝔼 x, ‖f x‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans (expect_sq_bound _)
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun x _ => ?_)
  simpa only [Complex.norm_mul, one_mul] using mul_le_mul_of_nonneg_right (hw x) (norm_nonneg (f x))

private theorem translated_correlation {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ G) (f : G → ℂ) :
    (𝔼 x : G, ‖𝔼 h : H, f (x + φ h)‖^2) =
      𝔼 h : H, (𝔼 x : G, difference (φ h) f x).re := by
  have hshift (k : H) :
      (𝔼 h : H, 𝔼 x : G, f (x+φ h) * (starRingEnd ℂ) (f (x+φ k))) =
        𝔼 h : H, 𝔼 x : G, difference (φ h) f x := by
    calc
      _ = 𝔼 h : H, 𝔼 x : G, f (x+φ (h+k)) * (starRingEnd ℂ) (f (x+φ k)) :=
        (expect_translate k _).symm
      _ = _ := by
        apply expect_congr rfl
        intro h _
        simpa only [difference, map_add, add_assoc, add_left_comm, add_comm] using
          (expect_translate (φ k) (difference (φ h) f))
  have hc :
      (𝔼 x : G, (𝔼 h : H, f (x+φ h)) * (starRingEnd ℂ) (𝔼 k : H, f (x+φ k))) =
        𝔼 h : H, 𝔼 x : G, difference (φ h) f x := by
    calc
      _ = 𝔼 x : G, 𝔼 h : H, 𝔼 k : H, f (x+φ h) * (starRingEnd ℂ) (f (x+φ k)) := by
        simp only [conj_expect, Fintype.expect_mul_expect]
      _ = 𝔼 x : G, 𝔼 k : H, 𝔼 h : H, f (x+φ h) * (starRingEnd ℂ) (f (x+φ k)) :=
        expect_congr rfl fun x _ => expect_comm _ _
          (fun h k : H => f (x+φ h) * (starRingEnd ℂ) (f (x+φ k)))
      _ = 𝔼 k : H, 𝔼 x : G, 𝔼 h : H, f (x+φ h) * (starRingEnd ℂ) (f (x+φ k)) :=
        expect_comm _ _
          (fun x : G => fun k : H => 𝔼 h : H, f (x+φ h) * (starRingEnd ℂ) (f (x+φ k)))
      _ = 𝔼 k : H, 𝔼 h : H, 𝔼 x : G, f (x+φ h) * (starRingEnd ℂ) (f (x+φ k)) :=
        expect_congr rfl fun k _ => expect_comm _ _
          (fun (x : G) (h : H) => f (x+φ h) * (starRingEnd ℂ) (f (x+φ k)))
      _ = _ := by simp only [hshift, Fintype.expect_const]
  have hre := congrArg Complex.re hc
  rw [re_expect, re_expect] at hre
  simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hre

/-- One finite Cauchy--Schwarz differencing step removes one bounded
periodic factor. The remaining expectation retains its complex sign. -/
theorem signed_differencing_step {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ G) (w f : G → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    (hperiod : ∀ x h, w (x+φ h) = w x) :
    ‖𝔼 x, w x*f x‖^2 ≤ 𝔼 h : H, ‖𝔼 x, difference (φ h) f x‖ := by
  have he :
      (𝔼 x, w x*f x) = 𝔼 x : G, w x * (𝔼 h : H, f (x+φ h)) := by
    calc
      _ = 𝔼 _h : H, 𝔼 x : G, w x*f x := (Fintype.expect_const _).symm
      _ = 𝔼 h : H, 𝔼 x : G, w (x+φ h)*f (x+φ h) :=
        expect_congr rfl fun h _ => (expect_translate (φ h) (fun x => w x*f x)).symm
      _ = 𝔼 x : G, 𝔼 h : H, w (x+φ h)*f (x+φ h) :=
        expect_comm _ _ (fun (h : H) (x : G) => w (x+φ h)*f (x+φ h))
      _ = _ := by
        apply expect_congr rfl
        intro x _
        rw [mul_expect]
        exact expect_congr rfl fun h _ => by rw [hperiod]
  rw [he]
  refine (weighted_sq_bound _ _ hw).trans ?_
  rw [translated_correlation]
  exact expect_le_expect (fun _ _ => Complex.re_le_norm _)

/-- A bounded weight with a finite additive period map. We do not need the map
to be injective. In the polynomial application it is multiplication by a
period modulus on a shorter coefficient box. -/
structure PeriodicWeight {H : Type*} [AddCommGroup H] (φ : H →+ G) where
  value : G → ℂ
  norm_le_one : ∀ x, ‖value x‖ ≤ 1
  periodic : ∀ (x : G) (h : H), value (x + φ h) = value x

namespace PeriodicWeight

variable {H : Type*} [AddCommGroup H] {φ : H →+ G}

/-- Differencing a weight retains its original period map. -/
def differenced (w : PeriodicWeight φ) (a : G) : PeriodicWeight φ where
  value := difference a w.value
  norm_le_one := difference_norm_le_one a w.norm_le_one
  periodic x h := by
    unfold difference
    rw [show x + φ h + a = (x+a) + φ h by abel, w.periodic, w.periodic]

end PeriodicWeight

omit [Fintype G] in
private theorem difference_prod {I : Type*} (s : Finset I) (a : G)
    (f : I → G → ℂ) (x : G) :
    difference a (fun y => ∏ i ∈ s, f i y) x = ∏ i ∈ s, difference a (f i) x := by
  simp only [difference, map_prod, Finset.prod_mul_distrib]

private theorem expect_dyadic_power {H : Type*} [Fintype H] [Nonempty H]
    (r : ℕ) (f : H → ℝ) (hf : ∀ h, 0 ≤ f h) :
    (𝔼 h, f h)^(2^r : ℕ) ≤ 𝔼 h, (f h)^(2^r : ℕ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : 0 ≤ (𝔼 h, f h)^(2^r : ℕ) :=
      pow_nonneg (expect_nonneg fun h _ => hf h) _
    simpa only [pow_succ (2 : ℕ), pow_mul] using
      (pow_le_pow_left₀ hp ih 2).trans (expect_sq_bound (fun h => (f h)^(2^r : ℕ)))

private theorem expect_fin_succ {n : ℕ} {H : Fin (n+1) → Type*} [∀ j, Fintype (H j)]
    (f : ((j : Fin (n+1)) → H j) → ℝ) :
    (𝔼 h, f h) = 𝔼 a : H 0, 𝔼 t : ((j : Fin n) → H j.succ), f (Fin.cons a t) := by
  calc
    _ = 𝔼 p : H 0 × ((j : Fin n) → H j.succ), f (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv H) _ _ fun _ => rfl).symm
    _ = _ := by
      rw [← univ_product_univ, expect_product]

/-- Iterate signed differencing through any finite family of bounded
periodic factors. The right side is a uniform expectation over the actual
dependent tuple of shifts, and no character-sum bound is assumed here. -/
theorem finite_iterated_signed_differencing {r : ℕ} {H : Fin r → Type*}
    [∀ j, AddCommGroup (H j)] [∀ j, Fintype (H j)]
    (φ : ∀ j, H j →+ G) (w : (j : Fin r) → PeriodicWeight (φ j))
    (f : G → ℂ) :
    ‖𝔼 x, (∏ j, (w j).value x) * f x‖^(2^r : ℕ) ≤
      𝔼 h : ((j : Fin r) → H j),
        ‖𝔼 x, iteratedDifference (fun j => φ j (h j)) f x‖ := by
  induction r generalizing f with
  | zero => simp [iteratedDifference]
  | succ r ih =>
    let rest (x : G) := (∏ j : Fin r, (w j.succ).value x) * f x
    let d (a : H 0) : G → ℂ := difference (φ 0 a) rest
    have hfirst := signed_differencing_step (φ 0) (w 0).value rest
      (w 0).norm_le_one (w 0).periodic
    have hinner (a : H 0) :
        ‖𝔼 x, d a x‖^(2^r : ℕ) ≤
          𝔼 t : ((j : Fin r) → H j.succ),
            ‖𝔼 x, iteratedDifference (fun j => φ j.succ (t j))
              (difference (φ 0 a) f) x‖ := by
      have he : d a = fun x =>
          (∏ j : Fin r, ((w j.succ).differenced (φ 0 a)).value x) * difference (φ 0 a) f x := by
        funext x
        simp only [d, rest, difference_mul, difference_prod, PeriodicWeight.differenced]
      rw [he]
      exact ih (fun j => φ j.succ) (fun j => (w j.succ).differenced (φ 0 a))
        (difference (φ 0 a) f)
    calc
      _ = (‖𝔼 x, (w 0).value x * rest x‖^2)^(2^r : ℕ) := by
        simp only [Fin.prod_univ_succ, rest, mul_assoc, pow_succ (2 : ℕ), pow_mul]
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (2^r) 2]
      _ ≤ (𝔼 a : H 0, ‖𝔼 x, d a x‖)^(2^r : ℕ) :=
        pow_le_pow_left₀ (sq_nonneg _) hfirst _
      _ ≤ 𝔼 a : H 0, ‖𝔼 x, d a x‖^(2^r : ℕ) :=
        expect_dyadic_power _ _ (fun _ => norm_nonneg _)
      _ ≤ 𝔼 a : H 0, 𝔼 t : ((j : Fin r) → H j.succ),
            ‖𝔼 x, iteratedDifference (fun j => φ j.succ (t j))
              (difference (φ 0 a) f) x‖ :=
        expect_le_expect (fun a _ => hinner a)
      _ = _ := by
        rw [expect_fin_succ]
        simp only [iteratedDifference_succ, Fin.cons_zero, Fin.cons_succ]

private theorem unit_mul_conj (u : ℂ) (hu : ‖u‖ = 1) :
    u * (starRingEnd ℂ) u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

omit [Fintype G] in
private theorem difference_unit_constant (a : G) (f : G → ℂ) (u : ℂ) (hu : ‖u‖ = 1) :
    difference a (fun x => u*f x) = difference a f := by
  funext x
  simp only [difference, map_mul]
  calc
    _ = (u * (starRingEnd ℂ) u) * (f (x+a) * (starRingEnd ℂ) (f x)) := by ring
    _ = _ := by rw [unit_mul_conj u hu, one_mul]

private theorem iteratedDifference_unit_constant_norm {r : ℕ} (a : Fin r → G)
    (f : G → ℂ) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖𝔼 x, iteratedDifference a (fun y => u*f y) x‖ =
      ‖𝔼 x, iteratedDifference a f x‖ := by
  cases r with
  | zero =>
    simp only [iteratedDifference_zero, ← mul_expect, Complex.norm_mul, hu, one_mul]
  | succ r =>
    simp only [iteratedDifference_succ, difference_unit_constant _ _ _ hu]

/-- The additive modulation becomes a constant unit after the first
multiplicative difference. -/
theorem difference_additive_character (a : G) (f : G → ℂ) (ξ : AddChar G ℂ) :
    difference a (fun x => ξ x * f x) = fun x => ξ a * difference a f x := by
  funext x
  simp only [difference, ξ.map_add_eq_mul, map_mul]
  calc
    _ = (ξ x * (starRingEnd ℂ) (ξ x)) * (ξ a * (f (x+a) * (starRingEnd ℂ) (f x))) := by ring
    _ = _ := by rw [unit_mul_conj (ξ x) (ξ.norm_apply x), one_mul]

/-- A positive number of differencing steps removes a unitary additive
character from the final absolute correlation, uniformly in its frequency. -/
theorem iteratedDifference_additive_character_norm {r : ℕ} (a : Fin (r+1) → G)
    (f : G → ℂ) (ξ : AddChar G ℂ) :
    ‖𝔼 x, iteratedDifference a (fun y => ξ y * f y) x‖ =
      ‖𝔼 x, iteratedDifference a f x‖ := by
  simp only [iteratedDifference_succ, difference_additive_character]
  exact iteratedDifference_unit_constant_norm _ _ _ (ξ.norm_apply _)

/-- Arbitrary-order signed differencing, uniform in the original additive
row twist. One period factor is removed at each of the `r+1` steps. -/
theorem finite_iterated_signed_differencing_twisted {r : ℕ} {H : Fin (r+1) → Type*}
    [∀ j, AddCommGroup (H j)] [∀ j, Fintype (H j)]
    (φ : ∀ j, H j →+ G) (w : (j : Fin (r+1)) → PeriodicWeight (φ j))
    (f : G → ℂ) (ξ : AddChar G ℂ) :
    ‖𝔼 x, (∏ j, (w j).value x) * (ξ x * f x)‖^(2^(r+1) : ℕ) ≤
      𝔼 h : ((j : Fin (r+1)) → H j),
        ‖𝔼 x, iteratedDifference (fun j => φ j (h j)) f x‖ := by
  refine (finite_iterated_signed_differencing φ w (fun x => ξ x*f x)).trans_eq ?_
  exact expect_congr rfl fun h _ => iteratedDifference_additive_character_norm _ f ξ

/-- Separate a numerical final-correlation estimate on good shift tuples
from the exceptional tuple density. This is the interface for the
local collision bound and the finite-field character-sum estimate. -/
theorem expect_iterated_correlation_bound_of_good {T : Type*} [Fintype T] [Nonempty T]
    {r : ℕ} (shifts : T → Fin r → G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (bad : Finset T) {η : ℝ} (hη : 0 ≤ η)
    (hgood : ∀ t ∉ bad, ‖𝔼 x, iteratedDifference (shifts t) f x‖ ≤ η) :
    (𝔼 t, ‖𝔼 x, iteratedDifference (shifts t) f x‖) ≤ η + (bad.dens : ℝ) := by
  classical
  have hall (t : T) : ‖𝔼 x, iteratedDifference (shifts t) f x‖ ≤ 1 :=
    (RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le univ_nonempty (fun x _ => iteratedDifference_norm_le_one (shifts t) hf x))
  calc
    _ ≤ 𝔼 t : T, (η + (↑bad : Set T).indicator (1 : T → ℝ) t) := by
      apply expect_le_expect
      intro t _
      by_cases ht : t ∈ bad
      · simp only [Set.indicator_of_mem (show t ∈ (↑bad : Set T) from ht), Pi.one_apply]
        exact (hall t).trans (by linarith)
      · simp only [Set.indicator_of_notMem (show t ∉ (↑bad : Set T) from ht), add_zero]
        exact hgood t ht
    _ = _ := by
      rw [expect_add_distrib, Fintype.expect_const, expect_indicator_one]

/-- Differencing plus a supplied bound on good final correlations gives a
single signed estimate, with no premise on exceptional correlations
other than the original pointwise bound on the signed factor. -/
theorem finite_iterated_signed_differencing_twisted_of_good {r : ℕ} {H : Fin (r+1) → Type*}
    [∀ j, AddCommGroup (H j)] [∀ j, Fintype (H j)]
    (φ : ∀ j, H j →+ G) (w : (j : Fin (r+1)) → PeriodicWeight (φ j))
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ξ : AddChar G ℂ)
    (bad : Finset ((j : Fin (r+1)) → H j)) {η : ℝ} (hη : 0 ≤ η)
    (hgood : ∀ h ∉ bad, ‖𝔼 x, iteratedDifference (fun j => φ j (h j)) f x‖ ≤ η) :
    ‖𝔼 x, (∏ j, (w j).value x) * (ξ x * f x)‖^(2^(r+1) : ℕ) ≤ η + (bad.dens : ℝ) := by
  refine (finite_iterated_signed_differencing_twisted (H := H) φ w f ξ).trans ?_
  exact expect_iterated_correlation_bound_of_good
    (G := G) (T := (j : Fin (r+1)) → H j) (r := r+1) (fun h j => φ j (h j)) f hf bad hη hgood

end

end OddTwin.FiniteSignedDifferencing
