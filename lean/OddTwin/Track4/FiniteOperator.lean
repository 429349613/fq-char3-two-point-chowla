module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Classical

namespace OddTwin.Track4

noncomputable section

def energy {I : Type*} [Fintype I] (f : I → ℂ) : ℝ :=
  ∑ i, ‖f i‖ ^ 2

def applyKernel {I J : Type*} [Fintype J] (A : I → J → ℂ) (f : J → ℂ) (i : I) : ℂ :=
  ∑ j, A i j * f j

/-- The unnormalized finite transform has norm squared `s` exactly when its
columns have orthogonal Gram matrix `s I`. This lemma is not an analytic
estimate; it will be used with the residue-pairing Fourier matrix. -/
theorem transform_energy {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℂ) (s : ℝ)
    (h : ∀ j k, (∑ i, A i j * (starRingEnd ℂ) (A i k)) =
      if j = k then (s : ℂ) else 0)
    (f : J → ℂ) :
    energy (applyKernel A f) = s * energy f := by
  apply Complex.ofReal_injective
  simp only [energy, Complex.ofReal_mul, Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, applyKernel, map_sum, map_mul]
  calc
    _ = ∑ i : I, ∑ j : J, ∑ k : J,
         (A i j * (starRingEnd ℂ) (A i k)) * (f j * (starRingEnd ℂ) (f k)) := by
      congr 1
      funext i
      rw [Finset.sum_mul]
      congr 1
      funext j
      rw [Finset.mul_sum]
      congr 1
      funext k
      ring
    _ = ∑ j : J, ∑ k : J,
         (∑ i : I, A i j * (starRingEnd ℂ) (A i k)) * (f j * (starRingEnd ℂ) (f k)) := by
      rw [Finset.sum_comm]
      congr 1
      funext j
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp_rw [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.mul_sum]

theorem energy_nonneg {I : Type*} [Fintype I] (f : I → ℂ) : 0 ≤ energy f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Restricting to an injected set of coordinates is a contraction. -/
theorem energy_pull_le {I J : Type*} [Fintype I] [Fintype J]
    (e : J ↪ I) (f : I → ℂ) : energy (f ∘ e) ≤ energy f := by
  simp only [energy, Function.comp_apply]
  rw [← Finset.sum_map (f := fun i => ‖f i‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

def extendZero {I J : Type*} (e : J ↪ I) (f : J → ℂ) (i : I) : ℂ :=
  if h : ∃ j, e j = i then f h.choose else 0

@[simp] theorem extendZero_apply_image {I J : Type*} (e : J ↪ I) (f : J → ℂ) (j : J) :
    extendZero e f (e j) = f j := by
  have hj : ∃ k, e k = e j := ⟨j, rfl⟩
  rw [extendZero, dite_eq_left hj, e.injective hj.choose_spec]

/-- Computing a kernel on a zero-extended vector restricts its column sum
to the embedded coordinate set. -/
theorem applyKernel_extendZero {I X J : Type*} [Fintype I] [Fintype J]
    (A : X → I → ℂ) (e : J ↪ I) (f : J → ℂ) (x : X) :
    applyKernel A (extendZero e f) x = ∑ j, A x (e j) * f j := by
  unfold applyKernel
  calc
    _ = ∑ i ∈ Finset.univ.map e, A x i * extendZero e f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hni : ¬ ∃ j, e j = i := by simpa using hi
      simp [extendZero, hni]
    _ = _ := by rw [Finset.sum_map]; simp

theorem energy_extendZero {I J : Type*} [Fintype I] [Fintype J]
    (e : J ↪ I) (f : J → ℂ) : energy (extendZero e f) = energy f := by
  unfold energy
  calc
    _ = ∑ i ∈ Finset.univ.map e, ‖extendZero e f i‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hni : ¬ ∃ j, e j = i := by simpa using hi
      simp [extendZero, hni]
    _ = _ := by rw [Finset.sum_map]; simp

/-- A partial permutation of counting coordinates followed by zero extension
is a contraction. The domains of the two embeddings are the same set of
active coordinates. -/
theorem energy_partial_permutation {I J : Type*} [Fintype I] [Fintype J]
    (e π : J ↪ I) (f : I → ℂ) :
    energy (extendZero e (f ∘ π)) ≤ energy f := by
  rw [energy_extendZero]
  exact energy_pull_le π f

/-- Composition of two equal-scale unnormalized transforms around a partial
permutation: the squared operator norm is at most `s^2`. -/
theorem energy_fourier_partial_permutation {I J : Type*} [Fintype I] [Fintype J]
    (A B : I → I → ℂ) (s : ℝ) (hs : 0 ≤ s)
    (hA : ∀ j k, (∑ i, A i j * (starRingEnd ℂ) (A i k)) =
      if j = k then (s : ℂ) else 0)
    (hB : ∀ j k, (∑ i, B i j * (starRingEnd ℂ) (B i k)) =
      if j = k then (s : ℂ) else 0)
    (e π : J ↪ I) (f : I → ℂ) :
    energy (applyKernel A (extendZero e ((applyKernel B f) ∘ π))) ≤
      s ^ 2 * energy f := by
  rw [transform_energy A s hA]
  calc
    _ ≤ s * energy (applyKernel B f) :=
      mul_le_mul_of_nonneg_left (energy_partial_permutation e π _) hs
    _ = _ := by rw [transform_energy B s hB]; ring

end

end OddTwin.Track4

#print axioms OddTwin.Track4.transform_energy

#print axioms OddTwin.Track4.energy_fourier_partial_permutation
