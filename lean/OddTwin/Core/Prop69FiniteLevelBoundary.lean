module

public import OddTwin.Core.Prop69ZeroBoundarySheaf
public import OddTwin.Core.Prop69BoundaryDeckKernel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! Integral boundary vanishing is equivalent to finite-level boundary
vanishing, with an open zero neighborhood at each finite level. The
neighborhood may shrink with the coefficient level. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69ZeroBoundarySheaf

namespace OddTwin.Prop69FiniteLevelBoundary

noncomputable section
universe u

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem reduction_zero_iff_norm (n : ℕ) (x : ℤ_[ℓ]) :
    PadicInt.toZModPow n x = 0 ↔ ‖x‖ ≤ (ℓ : ℝ) ^ (-(n : ℤ)) := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.norm_le_pow_iff_mem_span_pow]

theorem isOpen_zero_reduction (n : ℕ) :
    IsOpen {x : ℤ_[ℓ] | PadicInt.toZModPow n x = 0} := by
  have hp : 0 < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have hr : (ℓ : ℝ) ^ (-(n : ℤ)) ≠ 0 := ne_of_gt (zpow_pos hp _)
  convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[ℓ]) hr using 1
  ext x
  exact (reduction_zero_iff_norm ℓ n x).trans (by simp [Metric.mem_closedBall,dist_eq_norm])

/-- Every fiber of the actual reduction map is open. -/
theorem isOpen_reduction_fiber (n : ℕ) (y : ZMod (ℓ ^ n)) :
    IsOpen {x : ℤ_[ℓ] | PadicInt.toZModPow n x = y} := by
  by_cases hy : ∃ a : ℤ_[ℓ], PadicInt.toZModPow n a = y
  · obtain ⟨a,ha⟩ := hy
    have eq : {x : ℤ_[ℓ] | PadicInt.toZModPow n x = y} =
        (fun x : ℤ_[ℓ] => x-a) ⁻¹' {x | PadicInt.toZModPow n x = 0} := by
      ext x
      change PadicInt.toZModPow n x = y ↔ PadicInt.toZModPow n (x-a) = 0
      rw [map_sub,ha,sub_eq_zero]
    exact eq.symm ▸ (isOpen_zero_reduction ℓ n).preimage (continuous_id.sub continuous_const)
  · have eq : {x : ℤ_[ℓ] | PadicInt.toZModPow n x = y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun a ha => hy ⟨a,ha⟩
    rw [eq]
    exact isOpen_empty

section ContinuousReduction
variable (n : ℕ) [TopologicalSpace (ZMod (ℓ ^ n))]

theorem continuous_reduction :
    Continuous (PadicInt.toZModPow n : ℤ_[ℓ] → ZMod (ℓ ^ n)) := by
  apply continuous_def.mpr
  intro s _
  have eq : (PadicInt.toZModPow n : ℤ_[ℓ] → ZMod (ℓ ^ n)) ⁻¹' s =
      ⋃ y ∈ s, {x | PadicInt.toZModPow n x = y} := by
    ext x
    simp
  rw [eq]
  exact isOpen_iUnion (fun y => isOpen_iUnion (fun _ => isOpen_reduction_fiber ℓ n y))

end ContinuousReduction

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y) (U : X.ProEt)

/-- A true boundary-kernel section vanishes on an open neighborhood of
the entire pulled-back boundary modulo each finite power of ℓ. -/
theorem finiteLevelZeroNeighborhood
    (g : ((evalAt U).map (OddTwin.Prop69BoundaryDeckKernel.restrictBoundary f i ℓ)).hom.ker)
    (n : ℕ) :
    ∃ W : Set (pullback U.hom f : Scheme), IsOpen W ∧
      Set.range (OddTwin.Prop69BoundaryDeckKernel.boundaryPullback f i U.hom) ⊆ W ∧
      ∀ x ∈ W, PadicInt.toZModPow n
        (ContinuousMap.toFun (g.val : C((pullback U.hom f : Scheme),ℤ_[ℓ])) x) = 0 := by
  let F : C((pullback U.hom f : Scheme),ℤ_[ℓ]) := g.val
  let ι := OddTwin.Prop69BoundaryDeckKernel.boundaryPullback f i U.hom
  have hF := g.property
  change F.comp ι.base.hom = 0 at hF
  refine ⟨F ⁻¹' {x | PadicInt.toZModPow n x = 0},
    (isOpen_zero_reduction ℓ n).preimage F.continuous,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    change PadicInt.toZModPow n (F (ι p)) = 0
    have hv : F (ι p) = 0 := congrArg
      (fun X : C((pullback U.hom (i ≫ f) : Scheme),ℤ_[ℓ]) => X p) hF
    rw [hv,map_zero]
  · intro x hx
    exact hx

theorem integral_zero_iff_finiteLevels (x : ℤ_[ℓ]) :
    x = 0 ↔ ∀ n, PadicInt.toZModPow n x = 0 := by
  rw [← PadicInt.ext_of_toZModPow]
  simp only [map_zero]

end
end OddTwin.Prop69FiniteLevelBoundary
