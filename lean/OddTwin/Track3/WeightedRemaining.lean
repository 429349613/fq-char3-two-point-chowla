module

public import OddTwin.Track3.KloostermanCRT
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The remaining one-zero local weighted cases

Once the both-first-zero stratum is projected off, the one-zero local shapes are elementary.
These estimates are for a complete y-sum at a nonzero additive Fourier frequency.
-/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanCRT
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem unit_sum (g : F → ℂ) :
    (∑ v : Fˣ, g (v:F)) = (∑ x : F, g x)-g 0 := by
  have hs : (univ.image fun u : Fˣ => (u:F)) = univ.erase (0:F) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u,hu⟩ => ⟨hu ▸ u.ne_zero,trivial⟩,
      fun ⟨hx,_⟩ => ⟨Units.mk0 x hx,rfl⟩⟩
  rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hs,
    sum_erase_eq_sub (mem_univ (0:F))]

private theorem sum_char_zero (ψ : AddChar F ℂ) (hp : ψ ≠ 1) {w : F} (hw : w ≠ 0) :
    (∑ x : F, ψ (w*x)) = 0 := by
  simpa [AddChar.mulShift_apply, hw, mul_comm w] using
    AddChar.sum_mulShift w (AddChar.IsPrimitive.of_ne_one hp)

private theorem unit_char_sum (ψ : AddChar F ℂ) (hp : ψ ≠ 1) {w : F} (hw : w ≠ 0) :
    (∑ x : Fˣ, ψ (w*(x:F))) = -1 := by
  rw [unit_sum (fun x : F => ψ (w*x)), sum_char_zero ψ hp hw, mul_zero, ψ.map_zero_eq_one, zero_sub]

private theorem card_units_cast' :
    (Fintype.card Fˣ : ℂ) = (Fintype.card F : ℂ)-1 := by
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

private theorem weightedKl₃_first_swap (ψ : AddChar F ℂ) (a b c : F) :
    weightedKl₃ ψ a b c = weightedKl₃ ψ b a c := by
  unfold weightedKl₃
  refine Fintype.sum_equiv (Equiv.prodComm Fˣ Fˣ) _ _ fun p => ?_
  change ψ (a*(p.1:F)+b*(p.2:F)+c*(((p.1*p.2)⁻¹:Fˣ):F)) =
    ψ (b*(p.2:F)+a*(p.1:F)+c*(((p.2*p.1)⁻¹:Fˣ):F))
  rw [mul_comm p.2 p.1, add_comm (b*(p.2:F))]

/-- Exactly one first weight nonzero and a nonzero third slope. -/
theorem weightedKl₃_one_zero (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (y : F) :
    weightedKl₃ ψ a 0 (c*y) =
      if y = 0 then -((Fintype.card F : ℂ)-1) else 1 := by
  rw [weightedKl₃, Fintype.sum_prod_type]
  by_cases hy : y=0
  · rw [ite_eq_left hy]
    simp only [hy, mul_zero, zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, unit_char_sum ψ hp ha, card_units_cast']
    ring
  · rw [ite_eq_right hy]
    simp only [zero_mul, add_zero, ψ.map_add_eq_mul]
    have h (u : Fˣ) : (∑ v : Fˣ, ψ (a*(u:F))*ψ (c*y*(((u*v)⁻¹:Fˣ):F))) =
        ψ (a*(u:F))*(-1) := by
      rw [← mul_sum]
      have hV : (∑ v : Fˣ, ψ (c*y*(((u*v)⁻¹:Fˣ):F))) = -1 := by
        calc
          _ = ∑ v : Fˣ, ψ ((c*y*((u⁻¹:Fˣ):F))*(v:F)) := by
            refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun v => ?_
            simp only [Equiv.inv_apply, mul_inv_rev, Units.val_mul]
            congr 1
            ring
          _ = _ := unit_char_sum ψ hp (mul_ne_zero (mul_ne_zero hc hy) (Units.ne_zero _))
      rw [hV]
    simp_rw [h]
    rw [← sum_mul, unit_char_sum ψ hp ha]
    norm_num

theorem weightedKl₃_one_zero_left (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (y : F) :
    weightedKl₃ ψ 0 a (c*y) =
      if y = 0 then -((Fintype.card F : ℂ)-1) else 1 := by
  rw [weightedKl₃_first_swap]
  exact weightedKl₃_one_zero ψ hp ha hc y

/-- Pairing two one-zero factors gives an exact order-q² nonzero-frequency transform. -/
theorem weighted_two_one_zero_fourier (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {a A c C k : F} (ha : a ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) (hC : C ≠ 0)
    (hk : k ≠ 0) :
    (∑ y : F, ψ (k*y)*weightedKl₃ ψ a 0 (c*y)*weightedKl₃ ψ A 0 (C*y)) =
      ((Fintype.card F : ℂ)-1)^2 - 1 := by
  let q := (Fintype.card F : ℂ)-1
  have h (y : F) : ψ (k*y)*weightedKl₃ ψ a 0 (c*y)*weightedKl₃ ψ A 0 (C*y) =
      ψ (k*y) + if y=0 then q^2-1 else 0 := by
    have ha0 : weightedKl₃ ψ a 0 0 = -q := by
      simpa [q] using weightedKl₃_one_zero ψ hp ha hc (0:F)
    have hA0 : weightedKl₃ ψ A 0 0 = -q := by
      simpa [q] using weightedKl₃_one_zero ψ hp hA hC (0:F)
    by_cases hy : y=0 <;> simp [weightedKl₃_one_zero ψ hp ha hc,
      weightedKl₃_one_zero ψ hp hA hC, ha0, hA0, hy, ψ.map_zero_eq_one, q]
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_char_zero ψ hp hk, sum_ite_eq',
    ite_eq_left (mem_univ (0:F)), zero_add]

/-- One one-zero factor against any other has an exact correction at y=0. In the
ordinary (all other weights nonzero) case the other value at 0 is 1. -/
theorem weighted_one_zero_mixed_fourier (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (A B C k : F) :
    (∑ y : F, ψ (k*y)*weightedKl₃ ψ a 0 (c*y)*weightedKl₃ ψ A B (C*y)) =
      (∑ y : F, ψ (k*y)*weightedKl₃ ψ A B (C*y)) -
        (Fintype.card F : ℂ)*weightedKl₃ ψ A B 0 := by
  have h (y : F) :
      ψ (k*y)*weightedKl₃ ψ a 0 (c*y)*weightedKl₃ ψ A B (C*y) =
      ψ (k*y)*weightedKl₃ ψ A B (C*y) -
        if y=0 then (Fintype.card F : ℂ)*weightedKl₃ ψ A B 0 else 0 := by
    have ha0 : weightedKl₃ ψ a 0 0 = -((Fintype.card F:ℂ)-1) := by
      simpa using weightedKl₃_one_zero ψ hp ha hc (0:F)
    by_cases hy : y=0 <;> simp [weightedKl₃_one_zero ψ hp ha hc, ha0, hy, ψ.map_zero_eq_one]
    ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ (0:F))]

end
end OddTwin.KloostermanCRT
#print axioms OddTwin.KloostermanCRT.weightedKl₃_one_zero
#print axioms OddTwin.KloostermanCRT.weightedKl₃_one_zero_left
#print axioms OddTwin.KloostermanCRT.weighted_two_one_zero_fourier
#print axioms OddTwin.KloostermanCRT.weighted_one_zero_mixed_fourier
