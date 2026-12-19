module

public import OddTwin.Track4.ExactDispersion
public import OddTwin.Track4.ResidueFourier
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F]

private abbrev UnitsBox {d : ℕ} (c : OddTwin.M F d) :=
  {x : OddTwin.V F d // IsCoprime x.val c.val}

private def inverseResidue {d : ℕ} (c : OddTwin.M F d) (x : UnitsBox F c) : OddTwin.V F d :=
  ⟨modularInverse F x.val.val c.val %ₘ c.val, mem_degreeLT.mpr (by
    have h := degree_modByMonic_lt (modularInverse F x.val.val c.val) c.property.1
    rw [degree_eq_natDegree c.property.1.ne_zero, c.property.2] at h
    exact h)⟩

private theorem inverseResidue_spec {d : ℕ} (c : OddTwin.M F d) (x : UnitsBox F c) :
    c.val ∣ (inverseResidue F c x).val * x.val.val - 1 := by
  have h₁ := inverse_spec F x.property
  have h₂ := dvd_mul_of_dvd_left (dvd_modByMonic_sub (modularInverse F x.val.val c.val) c.val)
    x.val.val
  convert dvd_add h₁ h₂ using 1
  change (modularInverse F x.val.val c.val %ₘ c.val)*x.val.val - 1 =
    modularInverse F x.val.val c.val*x.val.val - 1 +
      ((modularInverse F x.val.val c.val %ₘ c.val)-modularInverse F x.val.val c.val)*x.val.val
  ring

private def unitInverseResidue {d : ℕ} (c : OddTwin.M F d) (x : UnitsBox F c) : UnitsBox F c :=
  ⟨inverseResidue F c x, by
    obtain ⟨v,hv⟩ := inverseResidue_spec F c x
    refine ⟨x.val.val,-v,?_⟩
    linear_combination hv⟩

private theorem reduced_mod_self {d : ℕ} (c : OddTwin.M F d) (x : OddTwin.V F d) :
    x.val %ₘ c.val = x.val := by
  apply (modByMonic_eq_self_iff c.property.1).mpr
  rw [degree_eq_natDegree c.property.1.ne_zero, c.property.2]
  exact mem_degreeLT.mp x.property

private theorem unitInverse_involutive {d : ℕ} (c : OddTwin.M F d) :
    Function.Involutive (unitInverseResidue F c) := by
  intro x
  let y := unitInverseResidue F c x
  let z := unitInverseResidue F c y
  have hyx : c.val ∣ y.val.val*x.val.val-1 := inverseResidue_spec F c x
  have hzy : c.val ∣ z.val.val*y.val.val-1 := inverseResidue_spec F c y
  have h : c.val ∣ (z.val.val-x.val.val)*y.val.val := by
    rw [show (z.val.val-x.val.val)*y.val.val =
      (z.val.val*y.val.val-1)-(y.val.val*x.val.val-1) by ring]
    exact dvd_sub hzy hyx
  have hzx : c.val ∣ z.val.val-x.val.val :=
    y.property.symm.dvd_of_dvd_mul_right h
  apply Subtype.ext
  apply Subtype.ext
  have hr := modByMonic_eq_of_dvd_sub c.property.1 hzx
  simpa only [reduced_mod_self F c] using hr

private def inversePerm {d : ℕ} (c : OddTwin.M F d) : UnitsBox F c ≃ UnitsBox F c :=
  (unitInverse_involutive F c).toPerm _

variable [Fintype F]

private theorem kl_asUnitSum (ψ : AddChar F ℂ) {d : ℕ} (c : OddTwin.M F d) (a b : F[X]) :
    kloosterman F ψ c a b =
      ∑ x : UnitsBox F c,
        OddTwin.residueChar F ψ c.val
          (a*x.val.val + b*(unitInverseResidue F c x).val.val) := by
  rw [kloosterman, Finset.sum_subtype (p := fun x : OddTwin.V F d => IsCoprime x.val c.val) _ (by simp)]
  apply Finset.sum_congr rfl
  intro x _
  symm
  apply residueChar_dvd_sub F ψ c.property.1
  change c.val ∣ (a*x.val.val+b*(modularInverse F x.val.val c.val %ₘ c.val)) -
    (a*x.val.val+b*modularInverse F x.val.val c.val)
  rw [show (a*x.val.val + b*(modularInverse F x.val.val c.val %ₘ c.val)) -
    (a*x.val.val+b*modularInverse F x.val.val c.val) =
    b*((modularInverse F x.val.val c.val %ₘ c.val)-modularInverse F x.val.val c.val) by ring]
  exact dvd_mul_of_dvd_right (dvd_modByMonic_sub _ _) _

/-- Exact algebraic symmetry, over arbitrary monic modulus and any additive
character, including non-squarefree moduli. -/
theorem kloosterman_symm (ψ : AddChar F ℂ) {d : ℕ} (c : OddTwin.M F d) (a b : F[X]) :
    kloosterman F ψ c a b = kloosterman F ψ c b a := by
  rw [kl_asUnitSum, kl_asUnitSum]
  apply Fintype.sum_equiv (inversePerm F c)
  intro x
  change _ = OddTwin.residueChar F ψ c.val
    (b*(unitInverseResidue F c x).val.val +
      a*(unitInverseResidue F c (unitInverseResidue F c x)).val.val)
  rw [unitInverse_involutive F c x, add_comm]

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.kloosterman_symm
