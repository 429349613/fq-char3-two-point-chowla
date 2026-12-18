module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A finite Abel and mixed-layer estimate

This concerns nonnegative coefficients of the comparison-model kernel.
It makes no inference about empirical prime-pair discrepancies.
-/

@[expose] public section

namespace OddTwin.Certs.ModelLayers

open scoped BigOperators
noncomputable section

/-- Partial sums of the signed inverse coefficients. -/
def cumulative (b : ℕ → ℝ) (v : ℕ) : ℝ := ∑ j ∈ Finset.range (v + 1), b j

/-- Finite summation by parts, with the last boundary term left explicit. -/
theorem abel_cumulative (b f : ℕ → ℝ) (t N : ℕ) :
    (∑ v ∈ Finset.range N, b v * f (t + v)) =
      (∑ v ∈ Finset.range N, cumulative b v * (f (t + v) - f (t + v + 1))) +
        (∑ v ∈ Finset.range N, b v) * f (t + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [show t + (N + 1) = t + N + 1 by omega,
      show cumulative b N = (∑ v ∈ Finset.range N, b v) + b N by
        simp only [cumulative, Finset.sum_range_succ]]
    ring

/-- The absolute size of a truncated Abel layer is controlled by its
nonnegative smoothed slopes, not by the signed coefficients themselves. -/
def smooth {ι : Type*} (vs : Finset ℕ) (C : ℕ → ℝ) (D : ι → ℕ → ℝ) (i : ι) (t : ℕ) : ℝ :=
  ∑ v ∈ vs, C v * D i (t + v)

def late (vs : Finset ℕ) (r : ℕ) : Finset ℕ := vs.filter (fun v => r ≤ v)

def early (vs : Finset ℕ) (r : ℕ) : Finset ℕ := vs.filter (fun v => v < r)

def tailMass (vs : Finset ℕ) (C : ℕ → ℝ) (r : ℕ) : ℝ := ∑ v ∈ late vs r, C v

def firstMoment (vs : Finset ℕ) (C : ℕ → ℝ) : ℝ := ∑ v ∈ vs, (v : ℝ) * C v

/-- A nonnegative first-moment bound controls a finite right tail.
The normalizing Q may upper-bound mass outside the truncation as well. -/
theorem tail_mass_le_moment_div (vs : Finset ℕ) (C : ℕ → ℝ) (r : ℕ) (hr : 0 < r)
    (hC : ∀ v ∈ vs, 0 ≤ C v) :
    tailMass vs C r ≤ firstMoment vs C / (r : ℝ) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  apply (le_div_iff₀ hrR).2
  unfold tailMass firstMoment
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ v ∈ late vs r, (v : ℝ) * C v := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hvs, hv⟩ := Finset.mem_filter.1 hv
      rw [mul_comm (C v)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (hC v hvs)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v hv _ => mul_nonneg (Nat.cast_nonneg _) (hC v hv))

theorem tail_mass_markov (vs : Finset ℕ) (C : ℕ → ℝ) (r : ℕ) (hr : 0 < r)
    (hC : ∀ v ∈ vs, 0 ≤ C v) (y Q : ℝ) (hm : firstMoment vs C ≤ y * Q) :
    tailMass vs C r ≤ y * Q / (r : ℝ) :=
  (tail_mass_le_moment_div vs C r hr hC).trans (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _))

theorem smooth_nonneg {ι : Type*} (vs : Finset ℕ) (C : ℕ → ℝ) (D : ι → ℕ → ℝ)
    (hC : ∀ v ∈ vs, 0 ≤ C v) (i : ι) (hD : ∀ s, 0 ≤ D i s) (t : ℕ) :
    0 ≤ smooth vs C D i t :=
  Finset.sum_nonneg (fun v hv => mul_nonneg (hC v hv) (hD _))

/-- Total smoothed slope budget from Fubini for finite sums. -/
theorem sum_smooth_le {ι : Type*} (layers : Finset ι) (vs : Finset ℕ)
    (C : ℕ → ℝ) (D : ι → ℕ → ℝ) (L : ℝ) (hC : ∀ v ∈ vs, 0 ≤ C v)
    (hBudget : ∀ s, (∑ i ∈ layers, D i s) ≤ L) (t : ℕ) :
    (∑ i ∈ layers, smooth vs C D i t) ≤ L * (∑ v ∈ vs, C v) := by
  unfold smooth
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  rw [← Finset.mul_sum, mul_comm L]
  exact mul_le_mul_of_nonneg_left (hBudget _) (hC v hv)

theorem smooth_split {ι : Type*} (vs : Finset ℕ) (C : ℕ → ℝ) (D : ι → ℕ → ℝ)
    (i : ι) (t r : ℕ) :
    smooth vs C D i t = smooth (early vs r) C D i t + smooth (late vs r) C D i t := by
  unfold smooth early late
  simpa only [not_lt] using
    (Finset.sum_filter_add_sum_filter_not vs (fun v : ℕ => v < r)
      (fun v => C v * D i (t + v))).symm

/-- No two distinct layers can be active in the early window. -/
def EarlySeparated {ι : Type*} (layers : Finset ι) (D : ι → ℕ → ℝ) (t r : ℕ) : Prop :=
  ∀ i ∈ layers, ∀ j ∈ layers, i ≠ j →
    ∀ v w : ℕ, v < r → w < r → D i (t + v) * D j (t + w) = 0

theorem early_products_zero {ι : Type*} (layers : Finset ι) (vs : Finset ℕ)
    (C : ℕ → ℝ) (D : ι → ℕ → ℝ) (t r : ℕ) (hSep : EarlySeparated layers D t r)
    (i : ι) (hi : i ∈ layers) (j : ι) (hj : j ∈ layers) (hij : i ≠ j) :
    smooth (early vs r) C D i t * smooth (early vs r) C D j t = 0 := by
  unfold smooth
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro v hv
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro w hw
  have hp := hSep i hi j hj hij v w (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2
  calc
    _ = (C v * C w) * (D i (t+v) * D j (t+w)) := by ring
    _ = 0 := by rw [hp, mul_zero]

/-- Ordered pairs, so cross terms contribute twice to a real square. -/
def offDiagonal {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j

theorem off_diagonal_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ offDiagonal s a := by
  unfold offDiagonal
  exact Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
    mul_nonneg (ha i hi) (ha j (Finset.mem_of_mem_erase hj))))

theorem off_diagonal_le_square {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    offDiagonal s a ≤ (∑ i ∈ s, a i)^2 := by
  unfold offDiagonal
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j hj _ => mul_nonneg (ha i hi) (ha j hj))
    _ = _ := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- A mixed product is charged to at least one tail whenever the early
terms of different layers have disjoint support. -/
theorem off_diagonal_le_two_mass_tail {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hSep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j = 0) :
    offDiagonal s (fun i => a i + b i) ≤
      2 * (∑ i ∈ s, (a i + b i)) * (∑ i ∈ s, b i) := by
  let x (i : ι) := a i + b i
  have hx : ∀ i ∈ s, 0 ≤ x i := fun i hi => add_nonneg (ha i hi) (hb i hi)
  change offDiagonal s x ≤ 2 * (∑ i ∈ s, x i) * (∑ i ∈ s, b i)
  unfold offDiagonal
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, (x i * b j + b i * x j) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
      dsimp only [x]
      nlinarith only [hSep i hi j hj hne.symm, mul_nonneg (hb i hi) (hb j hj)]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (x i * b j + b i * x j) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j hj _ => add_nonneg (mul_nonneg (hx i hi) (hb j hj))
          (mul_nonneg (hb i hi) (hx j hj)))
    _ = ∑ i ∈ s, (x i * (∑ j ∈ s, b j) + b i * (∑ j ∈ s, x j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      ring

/-- Uniform mixed-layer bound without assuming separation. -/
theorem smooth_off_diagonal_full {ι : Type*} [DecidableEq ι] (s : Finset ι) (vs : Finset ℕ)
    (C : ℕ → ℝ) (D : ι → ℕ → ℝ) (L Q : ℝ)
    (hL : 0 ≤ L) (hC : ∀ v ∈ vs, 0 ≤ C v) (hD : ∀ i ∈ s, ∀ n, 0 ≤ D i n)
    (hm : (∑ v ∈ vs, C v) ≤ Q) (hBudget : ∀ n, (∑ i ∈ s, D i n) ≤ L) (t : ℕ) :
    offDiagonal s (fun i => smooth vs C D i t) ≤ (L * Q)^2 := by
  have hp (i : ι) (hi : i ∈ s) := smooth_nonneg vs C D hC i (hD i hi) t
  have hM := (sum_smooth_le s vs C D L hC hBudget t).trans (mul_le_mul_of_nonneg_left hm hL)
  refine (off_diagonal_le_square s _ hp).trans ?_
  gcongr
  exact Finset.sum_nonneg hp

/-- Quantitative Abel separation: the first moment supplies the explicit
2 y/r factor outside the boundary strips. -/
theorem smooth_off_diagonal_separated {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (vs : Finset ℕ) (C : ℕ → ℝ) (D : ι → ℕ → ℝ) (L Q y : ℝ)
    (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hC : ∀ v ∈ vs, 0 ≤ C v)
    (hD : ∀ i ∈ s, ∀ n, 0 ≤ D i n) (hm : (∑ v ∈ vs, C v) ≤ Q)
    (hMoment : firstMoment vs C ≤ y * Q) (hBudget : ∀ n, (∑ i ∈ s, D i n) ≤ L)
    (t r : ℕ) (hr : 0 < r) (hSep : EarlySeparated s D t r) :
    offDiagonal s (fun i => smooth vs C D i t) ≤ (2 * y / (r : ℝ)) * (L * Q)^2 := by
  let a (i : ι) := smooth (early vs r) C D i t
  let b (i : ι) := smooth (late vs r) C D i t
  have ha (i : ι) (hi : i ∈ s) : 0 ≤ a i :=
    smooth_nonneg _ C D (fun v hv => hC v (Finset.mem_filter.1 hv).1) i (hD i hi) t
  have hb (i : ι) (hi : i ∈ s) : 0 ≤ b i :=
    smooth_nonneg _ C D (fun v hv => hC v (Finset.mem_filter.1 hv).1) i (hD i hi) t
  have hsplit : (fun i => smooth vs C D i t) = fun i => a i + b i :=
    funext (fun i => smooth_split vs C D i t r)
  have hTotal := (sum_smooth_le s vs C D L hC hBudget t).trans (mul_le_mul_of_nonneg_left hm hL)
  have hLate : (∑ i ∈ s, b i) ≤ L * (y * Q / (r : ℝ)) := by
    have h := sum_smooth_le s (late vs r) C D L
      (fun v hv => hC v (Finset.mem_filter.1 hv).1) hBudget t
    exact h.trans (mul_le_mul_of_nonneg_left (tail_mass_markov vs C r hr hC y Q hMoment) hL)
  have hBound := off_diagonal_le_two_mass_tail s a b ha hb
    (early_products_zero s vs C D t r hSep)
  rw [← hsplit] at hBound
  refine hBound.trans ?_
  calc
    _ ≤ 2 * (L * Q) * (L * (y * Q / (r : ℝ))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hTotal (by norm_num)) hLate
        (Finset.sum_nonneg hb) (by positivity)
    _ = _ := by ring

/-- Exact decomposition of the square into the diagonal and ordered
off-diagonal parts, with no positivity assumption on the weights. -/
theorem square_eq_diagonal_add_mixed {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 = (∑ i ∈ s, (a i)^2) + offDiagonal s a := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, a i * a j := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i ∈ s, ((∑ j ∈ s.erase i, a i * a j) + (a i)^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_two]
      exact (Finset.sum_erase_add s (fun j => a i * a j) hi).symm
    _ = _ := by rw [Finset.sum_add_distrib, add_comm]; rfl

/-- A bounded signed pair-specific multiplier changes the absolute
mixed term by at most its bound. It need not define a nonnegative square. -/
theorem abs_weighted_off_diagonal_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (w : ι → ι → ℝ) (M : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |w i j| ≤ M) :
    |∑ i ∈ s, ∑ j ∈ s.erase i, w i j * (a i * a j)| ≤ M * offDiagonal s a := by
  calc
    _ ≤ ∑ i ∈ s, |∑ j ∈ s.erase i, w i j * (a i * a j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, |w i j * (a i * a j)| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, M * (a i * a j) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
      rw [abs_mul, abs_of_nonneg (mul_nonneg (ha i hi) (ha j hj))]
      exact mul_le_mul_of_nonneg_right (hw i hi j hj hne.symm) (mul_nonneg (ha i hi) (ha j hj))
    _ = _ := by simp only [offDiagonal, Finset.mul_sum]

end
end OddTwin.Certs.ModelLayers
