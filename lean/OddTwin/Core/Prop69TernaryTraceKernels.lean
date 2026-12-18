module
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic

/-! Literal incidence for the trace hyperplanes over the prime field.
The two-kernel count is exact without an assumption on the extension
degree beyond independence of the two tested vectors. -/
@[expose] public section
namespace OddTwin.Prop69TernaryTraceKernels
noncomputable section
open scoped BigOperators
variable {K : Type*} [Field K] [Algebra (ZMod 3) K]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev traceMul (a : K) : K →ₗ[ZMod 3] ZMod 3 :=
  (Algebra.trace (ZMod 3) K).comp (LinearMap.mulLeft (ZMod 3) a)

@[simp] theorem traceMul_apply (a x : K) :
    traceMul a x = Algebra.trace (ZMod 3) K (a*x) := rfl

variable [Finite K]

theorem traceMul_surjective {a : K} (ha : a ≠ 0) :
    Function.Surjective (traceMul a) := by
  intro t
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 3) K t
  refine ⟨a⁻¹*x, ?_⟩
  simpa [← mul_assoc, ha] using hx

abbrev tracePair (a b : K) : K →ₗ[ZMod 3] ZMod 3 × ZMod 3 :=
  (traceMul a).prod (traceMul b)

theorem tracePair_surjective {a b : K} (ha : a ≠ 0)
    (hab : ∀ c : ZMod 3, b ≠ c • a) : Function.Surjective (tracePair a b) := by
  obtain ⟨u, hu⟩ := traceMul_surjective ha (1 : ZMod 3)
  have h : ∃ v : K, traceMul a v = 0 ∧ traceMul b v ≠ 0 := by
    by_contra! h
    let c := traceMul b u
    have hz (x : K) : traceMul (b-c•a) x = 0 := by
      have hv : traceMul a (x - traceMul a x • u) = 0 := by
        rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
      have hv' := h (x - traceMul a x • u) hv
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hv'
      rw [traceMul_apply, sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul,
        ← traceMul_apply, ← traceMul_apply, hv', mul_comm (traceMul a x), sub_self]
    obtain ⟨w, hw⟩ := traceMul_surjective (sub_ne_zero.mpr (hab c)) (1 : ZMod 3)
    exact one_ne_zero (hw.symm.trans (hz w))
  obtain ⟨v, hv, hv'⟩ := h
  rintro ⟨s,t⟩
  refine ⟨s • u + ((t - s * traceMul b u) / traceMul b v) • v, Prod.ext ?_ ?_⟩
  · change traceMul a _ = s
    rw [map_add, map_smul, map_smul, hu, hv]
    simp
  · change traceMul b _ = t
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hv']
    abel

theorem traceMul_kernel_card {a : K} (ha : a ≠ 0) :
    Nat.card ((traceMul a).toAddMonoidHom.ker) * 3 = Nat.card K := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective
    (f := (traceMul a).toAddMonoidHom) (traceMul_surjective ha)
  simpa [show Nat.card (ZMod 3) = 3 by simp [Nat.card_eq_fintype_card]] using h

theorem tracePair_kernel_card {a b : K} (ha : a ≠ 0)
    (hab : ∀ c : ZMod 3, b ≠ c • a) :
    Nat.card ((tracePair a b).toAddMonoidHom.ker) * 9 = Nat.card K := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective
    (f := (tracePair a b).toAddMonoidHom) (tracePair_surjective ha hab)
  simpa [Nat.card_prod, show Nat.card (ZMod 3) = 3 by simp [Nat.card_eq_fintype_card]] using h

end
end OddTwin.Prop69TernaryTraceKernels
