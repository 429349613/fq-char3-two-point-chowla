module

public import OddTwin.Track3.KloostermanCRT
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.Real.Sqrt

/-!
# A necessary exceptional stratum in the weighted two-factor completion

This result refutes a direct unqualified weighted extension of the local GOS correlation bound.
It does not refute the normalized nondegenerate correlation or the global discrepancy bound.
-/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanCRT
noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem sum_nonzero_char (ψ : AddChar F ℂ) (hp : ψ ≠ 1) {w : F} (hw : w ≠ 0) :
    (∑ v : Fˣ, ψ (w*(v:F))) = -1 := by
  let g : F → ℂ := fun x => ψ (w*x)
  have hsub : (univ.image fun u : Fˣ => (u : F)) = univ.erase (0:F) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u,hu⟩ => ⟨hu ▸ u.ne_zero,trivial⟩,
      fun ⟨hx,_⟩ => ⟨Units.mk0 x hx,rfl⟩⟩
  have hs : (∑ u : Fˣ, g (u:F)) = (∑ x : F, g x)-g 0 := by
    rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hsub,
      sum_erase_eq_sub (mem_univ (0:F))]
  change (∑ v : Fˣ, g (v:F)) = _
  rw [hs]
  have hn : (∑ x : F, g x) = 0 := by
    simpa [g, AddChar.mulShift_apply, hw, mul_comm w] using
      AddChar.sum_mulShift w (AddChar.IsPrimitive.of_ne_one hp)
  rw [hn]
  simp [g, ψ.map_zero_eq_one]

private theorem card_units_cast :
    (Fintype.card Fˣ : ℂ) = (Fintype.card F : ℂ)-1 := by
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem weightedKl₃_both_zero (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (w : F) :
    weightedKl₃ ψ 0 0 w =
      if w = 0 then ((Fintype.card F : ℂ)-1)^2 else -((Fintype.card F : ℂ)-1) := by
  by_cases hw : w = 0
  · rw [ite_eq_left hw]
    simp only [hw, weightedKl₃, zero_mul, add_zero, ψ.map_zero_eq_one, sum_const, card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_prod, Nat.cast_mul]
    rw [card_units_cast]
    ring
  · rw [ite_eq_right hw, weightedKl₃, Fintype.sum_prod_type]
    simp only [zero_mul, zero_add]
    have h (u : Fˣ) : (∑ v : Fˣ, ψ (w*(((u*v)⁻¹ : Fˣ):F))) = -1 := by
      calc
        _ = ∑ v : Fˣ, ψ ((w*((u⁻¹ : Fˣ):F))*(v:F)) := by
          refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun v => ?_
          simp only [Equiv.inv_apply, mul_inv_rev, Units.val_mul]
          congr 1
          ring
        _ = _ := sum_nonzero_char ψ hp (mul_ne_zero hw (Units.ne_zero _))
    simp_rw [h]
    rw [sum_const, card_univ, nsmul_eq_mul, card_units_cast]
    ring

/-- With both first weights zero in both factors, the full-y shared-prime transform has a
zero-argument spike. Its nonzero-frequency value is order q⁴, not order q^(5/2). -/
theorem degenerate_double_fourier (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {c d k : F} (hc : c ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0) :
    (∑ y : F, ψ (k*y)*weightedKl₃ ψ 0 0 (c*y)*weightedKl₃ ψ 0 0 (d*y)) =
      ((Fintype.card F : ℂ)-1)^4 - ((Fintype.card F : ℂ)-1)^2 := by
  let q : ℂ := (Fintype.card F : ℂ)-1
  have h (y : F) : ψ (k*y)*weightedKl₃ ψ 0 0 (c*y)*weightedKl₃ ψ 0 0 (d*y) =
      q^2 * ψ (k*y) + if y=0 then q^4-q^2 else 0 := by
    by_cases hy : y=0
    · simp [weightedKl₃_both_zero ψ hp, hy, ψ.map_zero_eq_one, q]
      ring
    · have hcy : c*y≠0 := mul_ne_zero hc hy
      have hdy : d*y≠0 := mul_ne_zero hd hy
      simp [weightedKl₃_both_zero ψ hp, hcy, hdy, hy, q]
      ring
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_univ (0:F))]
  have hz : (∑ y : F, ψ (k*y)) = 0 := by
    simpa [AddChar.mulShift_apply, hk, mul_comm k] using
      AddChar.sum_mulShift k (AddChar.IsPrimitive.of_ne_one hp)
  rw [hz, mul_zero, zero_add]

/-- Even in cardinality seven this contradicts a naive weighted use of the bound. -/
theorem degenerate_double_fourier_exceeds_eight_q_rpow (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {c d k : F} (hc : c ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0) (hq : Fintype.card F = 7) :
    8*(Fintype.card F : ℝ)^2*Real.sqrt (Fintype.card F) <
      ‖∑ y : F, ψ (k*y)*weightedKl₃ ψ 0 0 (c*y)*weightedKl₃ ψ 0 0 (d*y)‖ := by
  rw [degenerate_double_fourier ψ hp hc hd hk, hq]
  simp only [Nat.cast_ofNat]
  have hn : (7-1:ℂ)^4-(7-1)^2 = 1260 := by norm_num
  rw [hn]
  have hs : Real.sqrt (7:ℝ) ≤ 3 := by
    exact (Real.sqrt_le_sqrt (show (7:ℝ) ≤ 3^2 by norm_num)).trans (by rw [Real.sqrt_sq (by norm_num)])
  have hn' : ‖(1260:ℂ)‖ = 1260 := by norm_num
  rw [hn']
  linarith

/-- Restricting to unit targets removes the spike. The weighted product's nonzero
frequency becomes a Ramanujan-sum value rather than the complete-residue value. -/
theorem degenerate_double_fourier_units (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {c d k : F} (hc : c ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0) :
    (∑ y : Fˣ, ψ (k*(y:F))*weightedKl₃ ψ 0 0 (c*(y:F))*
      weightedKl₃ ψ 0 0 (d*(y:F))) = -(((Fintype.card F : ℂ)-1)^2) := by
  let q : ℂ := (Fintype.card F : ℂ)-1
  have h (y : Fˣ) : ψ (k*(y:F))*weightedKl₃ ψ 0 0 (c*(y:F))*
      weightedKl₃ ψ 0 0 (d*(y:F)) = ψ (k*(y:F))*q^2 := by
    rw [weightedKl₃_both_zero ψ hp, weightedKl₃_both_zero ψ hp,
      ite_eq_right (mul_ne_zero hc y.ne_zero), ite_eq_right (mul_ne_zero hd y.ne_zero)]
    dsimp [q]
    ring
  simp_rw [h]
  rw [← sum_mul, sum_nonzero_char ψ hp hk]
  simp [q]

/-- At zero frequency the corresponding unit-only weighted product has value (q−1)^3. -/
theorem degenerate_double_units_zero_frequency (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) :
    (∑ y : Fˣ, weightedKl₃ ψ 0 0 (c*(y:F))*
      weightedKl₃ ψ 0 0 (d*(y:F))) = ((Fintype.card F : ℂ)-1)^3 := by
  let q : ℂ := (Fintype.card F : ℂ)-1
  have h (y : Fˣ) : weightedKl₃ ψ 0 0 (c*(y:F))*
      weightedKl₃ ψ 0 0 (d*(y:F)) = q^2 := by
    rw [weightedKl₃_both_zero ψ hp, weightedKl₃_both_zero ψ hp,
      ite_eq_right (mul_ne_zero hc y.ne_zero), ite_eq_right (mul_ne_zero hd y.ne_zero)]
    dsimp [q]
    ring
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul, card_units_cast]
  dsimp [q]
  ring

/-- The zero-frequency cancellation for a single factor fails after deleting y=0:
the exact correction is minus the deleted value. -/
theorem weighted_single_zero_frequency_units (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    (a b : F) {c : F} (hc : c ≠ 0) :
    (∑ y : Fˣ, weightedKl₃ ψ a b (c*(y:F))) = -weightedKl₃ ψ a b 0 := by
  let g : F → ℂ := fun x => weightedKl₃ ψ a b (c*x)
  have hsub : (univ.image fun u : Fˣ => (u : F)) = univ.erase (0:F) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u,hu⟩ => ⟨hu ▸ u.ne_zero,trivial⟩,
      fun ⟨hx,_⟩ => ⟨Units.mk0 x hx,rfl⟩⟩
  change (∑ u : Fˣ, g (u:F)) = _
  rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hsub,
    sum_erase_eq_sub (mem_univ (0:F))]
  have hz : (∑ x : F, g x)=0 := weightedKl₃_zero_frequency_vanish ψ hp a b hc
  rw [hz]
  simp [g]


end
end OddTwin.KloostermanCRT
#print axioms OddTwin.KloostermanCRT.weightedKl₃_both_zero
#print axioms OddTwin.KloostermanCRT.degenerate_double_fourier
#print axioms OddTwin.KloostermanCRT.degenerate_double_fourier_exceeds_eight_q_rpow

#print axioms OddTwin.KloostermanCRT.degenerate_double_fourier_units
#print axioms OddTwin.KloostermanCRT.degenerate_double_units_zero_frequency
#print axioms OddTwin.KloostermanCRT.weighted_single_zero_frequency_units
