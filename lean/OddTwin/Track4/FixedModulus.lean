module

public import OddTwin.Track4.ExactDispersion
public import OddTwin.Track4.FiniteOperator
public import OddTwin.Track4.ResidueFourier
import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial
open scoped BigOperators Classical
open OddTwin.Track4

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F]

private def reduce {d : ℕ} (c : OddTwin.M F d) (a : F[X]) : OddTwin.V F d :=
  ⟨a %ₘ c.val, mem_degreeLT.mpr (by
    have hdeg := degree_modByMonic_lt a c.property.1
    rw [degree_eq_natDegree c.property.1.ne_zero, c.property.2] at hdeg
    exact hdeg)⟩

private theorem reduce_eq_iff {d : ℕ} (c : OddTwin.M F d) (a b : F[X]) :
    reduce F c a = reduce F c b ↔ c.val ∣ a-b := by
  rw [← modByMonic_eq_zero_iff_dvd c.property.1, sub_modByMonic, sub_eq_zero]
  exact Subtype.val_injective.eq_iff.symm

private theorem reduce_box {d : ℕ} (c : OddTwin.M F d) (a : OddTwin.V F d) :
    reduce F c a.val = a := by
  apply Subtype.ext
  change a.val %ₘ c.val = a.val
  apply (modByMonic_eq_self_iff c.property.1).mpr
  rw [degree_eq_natDegree c.property.1.ne_zero, c.property.2]
  exact mem_degreeLT.mp a.property

private theorem dvd_sub_reduce {d : ℕ} (c : OddTwin.M F d) (a : F[X]) :
    c.val ∣ a - (reduce F c a).val := by
  rw [← dvd_neg, neg_sub]
  exact dvd_modByMonic_sub a c.val

private theorem box_eq_of_dvd_sub {d : ℕ} (c : OddTwin.M F d) (x y : OddTwin.V F d)
    (h : c.val ∣ x.val-y.val) : x = y := by
  rw [← reduce_box F c x, ← reduce_box F c y] at ⊢
  exact (reduce_eq_iff F c _ _).mpr h

private abbrev Active {d : ℕ} (c : OddTwin.M F d) :=
  {x : OddTwin.V F d // IsCoprime x.val c.val}

private def unitVal {d : ℕ} (c : OddTwin.M F d) : Active F c ↪ OddTwin.V F d :=
  ⟨Subtype.val, Subtype.val_injective⟩

private def unitInverse {d : ℕ} (c : OddTwin.M F d) : Active F c ↪ OddTwin.V F d where
  toFun x := reduce F c (modularInverse F x.val.val c.val)
  inj' := by
    intro x y he
    let u := modularInverse F x.val.val c.val
    let v := modularInverse F y.val.val c.val
    have h₁ : c.val ∣ u * x.val.val - 1 := inverse_spec F x.property
    have h₂ : c.val ∣ v * y.val.val - 1 := inverse_spec F y.property
    have h₃ : c.val ∣ u-v := (reduce_eq_iff F c _ _).mp he
    apply Subtype.ext
    apply box_eq_of_dvd_sub F c
    calc
      c.val ∣ (u*x.val.val-1)*y.val.val - (v*y.val.val-1)*x.val.val -
          (u-v)*x.val.val*y.val.val :=
        (dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)).sub
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₃ _) _)
      _ = x.val.val - y.val.val := by ring

private def Hscale {d : ℕ} (c : OddTwin.M F d) (H : F[X])
    (hH : IsCoprime c.val H) : OddTwin.V F d ↪ OddTwin.V F d where
  toFun x := reduce F c (H*x.val)
  inj' := by
    intro x y h
    apply box_eq_of_dvd_sub F c
    have hd := (reduce_eq_iff F c _ _).1 h
    rw [← mul_sub] at hd
    exact hH.dvd_of_dvd_mul_left hd

private def fourierMatrix (ψ : AddChar F ℂ) {d : ℕ} (c : OddTwin.M F d)
    (a b : OddTwin.V F d) : ℂ := OddTwin.residueChar F ψ c.val (a.val*b.val)

variable [Fintype F]

private theorem gram (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {d : ℕ} (hd : 0 < d)
    (c : OddTwin.M F d) (j k : OddTwin.V F d) :
    (∑ i, fourierMatrix F ψ c i j * (starRingEnd ℂ) (fourierMatrix F ψ c i k)) =
      if j = k then (((Fintype.card F : ℝ)^d : ℝ) : ℂ) else 0 := by
  simp only [fourierMatrix, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact residue_gram F ψ hψ hd c j k

private theorem apply_fixed (ψ : AddChar F ℂ) {d : ℕ} (c : OddTwin.M F d)
    (H : F[X]) (hH : IsCoprime c.val H) (f : OddTwin.V F d → ℂ) :
    applyKernel (fun m l => kloosterman F ψ c (H*m.val) l.val) f =
      (applyKernel (fourierMatrix F ψ c)
        (extendZero (unitVal F c) ((applyKernel (fourierMatrix F ψ c) f) ∘ unitInverse F c))) ∘
        Hscale F c H hH := by
  funext m
  simp only [Function.comp_apply, applyKernel_extendZero]
  let U := Active F c
  change applyKernel (fun m l => kloosterman F ψ c (H*m.val) l.val) f m =
    ∑ x : U, fourierMatrix F ψ c (Hscale F c H hH m) x.val *
      applyKernel (fourierMatrix F ψ c) f (unitInverse F c x)
  simp only [applyKernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext l
  rw [kloosterman, Finset.sum_mul, Finset.sum_subtype (p := fun x : OddTwin.V F d => IsCoprime x.val c.val) _ (by simp)]
  · congr 1
    funext x
    rw [residueChar_add]
    have h₁ : fourierMatrix F ψ c (Hscale F c H hH m) x.val =
        OddTwin.residueChar F ψ c.val (H*m.val*x.val.val) := by
      symm
      apply residueChar_dvd_sub F ψ c.property.1
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (dvd_sub_reduce F c _) _
    have h₂ : fourierMatrix F ψ c (unitInverse F c x) l =
        OddTwin.residueChar F ψ c.val (l.val * modularInverse F x.val.val c.val) := by
      symm
      apply residueChar_dvd_sub F ψ c.property.1
      rw [mul_comm l.val, ← sub_mul]
      exact dvd_mul_of_dvd_left (dvd_sub_reduce F c _) _
    rw [h₁, h₂]
    ring

/-- Genuine sharp special case of the geometric kernel: with a single modulus,
the full residue-box operator has norm at most the cardinality of the
residue ring. This does not control the sum over multiple moduli. -/
theorem fixedModulus_energy (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {d : ℕ} (hd : 0 < d)
    (c : OddTwin.M F d) (H : F[X]) (hH : IsCoprime c.val H) (f : OddTwin.V F d → ℂ) :
    energy (applyKernel (fun m l : OddTwin.V F d => kloosterman F ψ c (H*m.val) l.val) f) ≤
      ((Fintype.card F : ℝ)^d)^2 * energy f := by
  rw [apply_fixed F ψ c H hH f]
  refine (energy_pull_le (Hscale F c H hH) _).trans ?_
  have hg (j k : OddTwin.V F d) :
      (∑ i, fourierMatrix F ψ c i j * (starRingEnd ℂ) (fourierMatrix F ψ c i k)) =
        @ite ℂ (j = k) (Classical.propDecidable _) (((Fintype.card F : ℝ)^d : ℝ) : ℂ) 0 := by
    by_cases h : j = k <;> simpa [h] using gram F ψ hψ hd c j k
  exact energy_fourier_partial_permutation _ _ _ (pow_nonneg (Nat.cast_nonneg _) _)
    hg hg (unitVal F c) (unitInverse F c) f

private def boxEmbed {d i : ℕ} (h : i ≤ d) : OddTwin.V F i ↪ OddTwin.V F d where
  toFun x := ⟨x.val, mem_degreeLT.mpr
    ((mem_degreeLT.mp x.property).trans_le (by exact_mod_cast h))⟩
  inj' := fun _ _ hx => Subtype.ext (congrArg (fun y : OddTwin.V F d => y.val) hx)

private def nonzeroBoxEmbed {d i : ℕ} (h : i ≤ d) :
    NonzeroBox F i ↪ OddTwin.V F d :=
  (show NonzeroBox F i ↪ OddTwin.V F i from ⟨Subtype.val, Subtype.val_injective⟩).trans
    (boxEmbed F h)

/-- A single modulus at full level degree satisfies the sharp bound for any
row/column boxes up to the modulus degree, including the manuscript's
nonzero row and inclusive zero column conventions. -/
theorem dispersion_one_modulus_energy (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {d i j : ℕ} (hd : 0 < d) (hi : i ≤ d) (hj : j ≤ d)
    (c : OddTwin.M F d) (H : F[X]) (hH : IsCoprime c.val H) (f : OddTwin.V F j → ℂ) :
    energy (applyKernel (dispersionEntry F ψ (i := i) d c H) f) ≤
      ((Fintype.card F : ℝ)^d)^2 * energy f := by
  let K : OddTwin.V F d → OddTwin.V F d → ℂ :=
    fun m l => kloosterman F ψ c (H*m.val) l.val
  let e := nonzeroBoxEmbed F hi
  let b := boxEmbed F hj
  have hEq :
      applyKernel (dispersionEntry F ψ (i := i) d c H) f = (applyKernel K (extendZero b f)) ∘ e := by
    funext m
    rw [Function.comp_apply, applyKernel_extendZero]
    unfold applyKernel
    simp only [dispersionEntry_single]; rfl
  rw [hEq, ← energy_extendZero b f]
  exact (energy_pull_le e _).trans (fixedModulus_energy F ψ hψ hd c H hH _)

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.fixedModulus_energy

#print axioms P5Bridge.DrinfeldGL2.dispersion_one_modulus_energy
