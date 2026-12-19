module

public import OddTwin.Track4.UnitFilterComposition
public import OddTwin.Track4.KloostermanSymmetry

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F] [Fintype F]

/-- On a unit row, the determinant equation fixes the other residue uniquely
and turns the inner sum into its reciprocal phase. -/
theorem determinantRow_unit (ψ : AddChar F ℂ) {d : ℕ}
    (c : OddTwin.M F d) (H m l : F[X]) (e : OddTwin.V F d)
    (he : IsCoprime e.val c.val) :
    determinantRow F ψ c H m l e.val =
      OddTwin.residueChar F ψ c.val (l*e.val+(H*m)*modularInverse F e.val c.val) := by
  let R := H * modularInverse F e.val c.val
  let r : OddTwin.V F d := ⟨R %ₘ c.val, mem_degreeLT.mpr (by
    have hr := degree_modByMonic_lt R c.property.1
    rw [degree_eq_natDegree c.property.1.ne_zero, c.property.2] at hr
    exact hr)⟩
  have hR : c.val ∣ R*e.val-H := by
    change c.val ∣ (H*modularInverse F e.val c.val)*e.val-H
    rw [show (H*modularInverse F e.val c.val)*e.val-H =
      H*(modularInverse F e.val c.val*e.val-1) by ring]
    exact dvd_mul_of_dvd_right (inverse_spec F he) _
  have hiff (u : OddTwin.V F d) : c.val ∣ u.val*e.val-H ↔ u = r := by
    have hdvd :
        c.val ∣ u.val*e.val-H ↔ c.val ∣ (u.val-R)*e.val := by
      rw [show (u.val-R)*e.val = (u.val*e.val-H)-(R*e.val-H) by ring]
      have hh : c.val ∣ (u.val*e.val-H)-((u.val*e.val-H)-(R*e.val-H)) := by
        convert hR using 1
        ring
      exact dvd_iff_dvd_of_dvd_sub hh
    have hu : u.val %ₘ c.val = u.val := (modByMonic_eq_self_iff c.property.1).mpr (by
      rw [degree_eq_natDegree c.property.1.ne_zero, c.property.2]
      exact mem_degreeLT.mp u.property)
    rw [hdvd]
    constructor
    · intro h
      have hh := modByMonic_eq_of_dvd_sub c.property.1 (he.symm.dvd_of_dvd_mul_right h)
      rw [hu] at hh
      exact Subtype.ext hh
    · rintro rfl
      exact dvd_mul_of_dvd_left (dvd_modByMonic_sub R c.val) _
  rw [determinantRow]
  simp_rw [hiff]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply residueChar_dvd_sub F ψ c.property.1
  change c.val ∣ (m*(R %ₘ c.val)+l*e.val) -
    (l*e.val+H*m*modularInverse F e.val c.val)
  rw [show (m*(R %ₘ c.val)+l*e.val) -
    (l*e.val+H*m*modularInverse F e.val c.val) = m*((R %ₘ c.val)-R) by
      dsimp [R]
      ring]
  exact dvd_mul_of_dvd_right (dvd_modByMonic_sub R c.val) _

/-- The filtered determinant kernel really is the original Kloosterman
kernel with coefficient H*m. This formalizes the arithmetic identification,
not the unfiltered spectral estimate. -/
theorem filteredDeterminant_eq_kloosterman (ψ : AddChar F ℂ) {d : ℕ}
    (c : OddTwin.M F d) (H m l : F[X]) :
    filteredDeterminant F ψ c H m l = kloosterman F ψ c (H*m) l := by
  rw [kloosterman_symm F ψ c (H*m) l, filteredDeterminant, kloosterman]
  apply Finset.sum_congr rfl
  intro e he
  exact determinantRow_unit F ψ c H m l e (Finset.mem_filter.mp he).2

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.determinantRow_unit
#print axioms P5Bridge.DrinfeldGL2.filteredDeterminant_eq_kloosterman
