module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

@[expose] public section

namespace OddTwin.Track4

open scoped ENNReal

variable {V : Type*}

/-- The chosen tree end identifies each vertex by its parent and a child
label. Here that combinatorial datum is supplied as an equivalence. -/
private theorem parent_hasSum (q : ℕ) (e : V ≃ V × Fin q) (f : lp (fun _ : V => ℂ) 2) :
    HasSum (fun v : V => ‖f (e v).1‖^2) ((q : ℝ)*‖f‖^2) := by
  have hf : HasSum (fun v : V => ‖f v‖^2) (‖f‖^2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) f
  let F : V × Fin q → ℝ := fun p => ‖f p.1‖^2
  have hrow (v : V) : Summable (fun j : Fin q => F (v,j)) := (hasSum_fintype _).summable
  have hrow_val (v : V) : (∑' j : Fin q, F (v,j)) = (q : ℝ)*‖f v‖^2 := by
    simp [F, tsum_fintype, nsmul_eq_mul]
  have hF : Summable F := (summable_prod_of_nonneg (fun p : V × Fin q => sq_nonneg ‖f p.1‖)).2
    ⟨hrow, by
      have hs : Summable (fun v : V => (q : ℝ) * ‖f v‖ ^ 2) := (hf.mul_left _).summable
      exact hs.congr (fun v => (hrow_val v).symm)⟩
  have hall : HasSum F ((q : ℝ) * ‖f‖ ^ 2) := by
    have h1 := hF.hasSum
    rw [hF.tsum_prod' hrow] at h1
    simp_rw [hrow_val] at h1
    rw [(hf.mul_left (q : ℝ)).tsum_eq] at h1
    exact h1
  exact e.hasSum_iff.mpr hall

/-- Pullback by the parent coordinate in counting-measure ℓ². -/
noncomputable def parentPull (q : ℕ) (e : V ≃ V × Fin q) (f : lp (fun _ : V => ℂ) 2) :
    lp (fun _ : V => ℂ) 2 :=
  ⟨fun v => f (e v).1, memℓp_gen (by
    simpa [Real.rpow_two] using (parent_hasSum q e f).summable)⟩

/-- Exact norm scaling, not just an upper bound. -/
theorem parentPull_norm_sq (q : ℕ) (e : V ≃ V × Fin q) (f : lp (fun _ : V => ℂ) 2) :
    ‖parentPull q e f‖^2 = (q : ℝ) * ‖f‖^2 := by
  have h : HasSum (fun v : V => ‖(parentPull q e f) v‖^2) (‖parentPull q e f‖^2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (parentPull q e f)
  exact h.unique (parent_hasSum q e f)

theorem parentPull_norm (q : ℕ) (e : V ≃ V × Fin q) (f : lp (fun _ : V => ℂ) 2) :
    ‖parentPull q e f‖ = Real.sqrt q * ‖f‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    (by rw [parentPull_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)])

/-- Bounded parent pullback on the Hilbert space. -/
noncomputable def parentOperator (q : ℕ) (e : V ≃ V × Fin q) :
    lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := parentPull q e
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    (Real.sqrt q) fun f => (parentPull_norm q e f).le

/-- Norm of the parent-plus-adjoint operator. If the tree's geometric
adjacency is identified with P+P*, this supplies the spectrum envelope
used by the separate Chebyshev calculation. -/
theorem parent_plus_adjoint_bound (q : ℕ) (e : V ≃ V × Fin q) :
    ‖parentOperator q e + (parentOperator q e).adjoint‖ ≤ 2 * Real.sqrt q := by
  have hP : ‖parentOperator q e‖ ≤ Real.sqrt q :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  calc
    _ ≤ ‖parentOperator q e‖ + ‖(parentOperator q e).adjoint‖ := norm_add_le _ _
    _ = 2 * ‖parentOperator q e‖ := by
        have ha : ‖(parentOperator q e).adjoint‖ = ‖parentOperator q e‖ :=
          ContinuousLinearMap.adjoint.norm_map _
        rw [ha, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by norm_num)

end OddTwin.Track4

#print axioms OddTwin.Track4.parentPull_norm
#print axioms OddTwin.Track4.parent_plus_adjoint_bound
