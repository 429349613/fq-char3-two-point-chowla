module

public import OddTwin.Core.Basic
import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace P5Bridge.DrinfeldGL2

noncomputable section
variable (F : Type*) [Field F]

theorem residueChar_add (ψ : AddChar F ℂ) {c : F[X]} (a b : F[X]) :
    OddTwin.residueChar F ψ c (a+b) =
      OddTwin.residueChar F ψ c a * OddTwin.residueChar F ψ c b := by
  simp [OddTwin.residueChar, OddTwin.residueCoeff, add_modByMonic, ψ.map_add_eq_mul]

theorem residueChar_dvd_sub (ψ : AddChar F ℂ) {c a b : F[X]} (hc : c.Monic)
    (hab : c ∣ a-b) :
    OddTwin.residueChar F ψ c a = OddTwin.residueChar F ψ c b := by
  simp only [OddTwin.residueChar, OddTwin.residueCoeff]
  rw [modByMonic_eq_of_dvd_sub hc hab]

variable [Fintype F]

theorem residueChar_conj (ψ : AddChar F ℂ) {c : F[X]} (a : F[X]) :
    (starRingEnd ℂ) (OddTwin.residueChar F ψ c a) = OddTwin.residueChar F ψ c (-a) := by
  change star (ψ _) = ψ _
  rw [show OddTwin.residueCoeff F c (-a) = -(OddTwin.residueCoeff F c a) by
    simp [OddTwin.residueCoeff, neg_modByMonic]]
  simp only [ψ.map_neg_eq_inv, ψ.inv_apply_eq_conj, starRingEnd_apply]

/-- In a positive degree modulus the full additive box pairs perfectly with
itself: the sum of an additive column is nonzero exactly at residue zero. -/
theorem residue_sum_orth (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {d : ℕ} (hd : 0 < d)
    (c : OddTwin.M F d) (y : F[X]) :
    (∑ l : OddTwin.V F d, OddTwin.residueChar F ψ c.val (l.val*y)) =
      if c.val ∣ y then (Fintype.card F : ℂ)^d else 0 := by
  have hcdeg : c.val.degree = (d : WithBot ℕ) :=
    (degree_eq_natDegree c.property.1.ne_zero).trans (by rw [c.property.2])
  have hremone : (1 : F[X]) %ₘ c.val = 1 := by
    apply (modByMonic_eq_self_iff c.property.1).mpr
    rw [degree_one, hcdeg]
    exact_mod_cast hd
  have hm0 {a : F[X]} : a ∈ OddTwin.M F 0 ↔ a = 1 := by
    constructor
    · intro ha
      exact eq_one_of_monic_natDegree_zero ha.1 ha.2
    · rintro rfl
      exact ⟨monic_one, natDegree_one⟩
  have hevent : (y+1) %ₘ c.val ∈ OddTwin.M F 0 ↔ c.val ∣ y := by
    rw [hm0, add_modByMonic, hremone, ← modByMonic_eq_zero_iff_dvd c.property.1]
    constructor
    · intro h
      exact add_right_cancel (show y %ₘ c.val + 1 = (0 : F[X])+1 by simpa only [zero_add] using h)
    · intro h
      simp [h]
  have h := OddTwin.monic_box_orthogonality_of_nontrivial_char F ψ hψ
    (x := y+1) (d := 0) c.property hd
  simp only [Nat.sub_zero, hevent] at h
  have hterm (l : OddTwin.V F d) :
      ψ (-(l.val.coeff (d-1))) *
        OddTwin.residueChar F ψ c.val (l.val*(y+1)) =
      OddTwin.residueChar F ψ c.val (l.val*y) := by
    have hl : l.val %ₘ c.val = l.val :=
      (modByMonic_eq_self_iff c.property.1).mpr (by rw [hcdeg]; exact mem_degreeLT.mp l.property)
    have hcoeff : OddTwin.residueChar F ψ c.val l.val = ψ (l.val.coeff (d-1)) := by
      rw [OddTwin.residueChar, OddTwin.residueCoeff, hl, c.property.2]
    rw [mul_add, mul_one, residueChar_add, hcoeff]
    calc
      _ = (ψ (-(l.val.coeff (d-1))) * ψ (l.val.coeff (d-1))) *
          OddTwin.residueChar F ψ c.val (l.val*y) := by ring
      _ = _ := by rw [← ψ.map_add_eq_mul, neg_add_cancel, ψ.map_zero_eq_one, one_mul]
  simp_rw [hterm] at h
  have hq : ((Fintype.card F : ℂ)^d) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← (eq_inv_mul_iff_mul_eq₀ hq).1 h]
  split_ifs <;> simp

/-- Exact column Gram computation for the residue Fourier matrix. -/
theorem residue_gram (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {d : ℕ} (hd : 0 < d)
    (c : OddTwin.M F d) (a b : OddTwin.V F d) :
    (∑ l : OddTwin.V F d, OddTwin.residueChar F ψ c.val (l.val*a.val) *
      (starRingEnd ℂ) (OddTwin.residueChar F ψ c.val (l.val*b.val))) =
      if a = b then (Fintype.card F : ℂ)^d else 0 := by
  simp_rw [residueChar_conj, ← residueChar_add, ← sub_eq_add_neg, ← mul_sub]
  rw [residue_sum_orth F ψ hψ hd]
  have ha : a.val %ₘ c.val = a.val := (modByMonic_eq_self_iff c.property.1).mpr (by
    rw [degree_eq_natDegree c.property.1.ne_zero, c.property.2]
    exact mem_degreeLT.mp a.property)
  have hb : b.val %ₘ c.val = b.val := (modByMonic_eq_self_iff c.property.1).mpr (by
    rw [degree_eq_natDegree c.property.1.ne_zero, c.property.2]
    exact mem_degreeLT.mp b.property)
  have hiff : c.val ∣ a.val - b.val ↔ a = b := by
    rw [← modByMonic_eq_zero_iff_dvd c.property.1, sub_modByMonic, ha, hb, sub_eq_zero]
    exact Subtype.val_injective.eq_iff
  simp only [hiff]

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.residue_gram
