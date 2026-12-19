module

public import OddTwin.Track3.KloostermanCRT

/-!
# Exact removal of the local double-zero stratum in the projected unit-target model

At the small prime use complete-fibre centering for the third mask; at the complementary
ring use a constant first projected monic mask. The abstract theorem yields unit-target
constancy before any Cauchy–Schwarz expansion. The passage from a particular manuscript
formula to these hypotheses is separate.
-/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanCRT
noncomputable section

variable {L : Type*} [Field L] [Fintype L] [DecidableEq L]
variable {R : Type*} [CommRing R] [Fintype Rˣ]

private theorem sum_units_sub_zero_projection (g : L → ℂ) :
    (∑ u : Lˣ, g (u:L)) = (∑ x : L, g x)-g 0 := by
  have hs : (univ : Finset Lˣ).image (fun u : Lˣ => (u:L)) = univ.erase (0:L) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u,hu⟩ => ⟨hu ▸ u.ne_zero,trivial⟩,
      fun ⟨hx,_⟩ => ⟨Units.mk0 x hx,rfl⟩⟩
  rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hs,
    sum_erase_eq_sub (mem_univ (0:L))]

private theorem sum_units_permute_product {S : Type*} [CommRing S] [Fintype Sˣ]
    (z u : Sˣ) (g : Sˣ → ℂ) :
    (∑ v : Sˣ, g (z*(u*v)⁻¹)) = ∑ t : Sˣ, g t := by
  let e : Sˣ ≃ Sˣ := (Equiv.inv _).trans (Equiv.mulLeft (z*u⁻¹))
  refine Fintype.sum_equiv e _ _ fun v => ?_
  change g (z*(u*v)⁻¹) = g ((z*u⁻¹)*v⁻¹)
  rw [mul_inv_rev]
  congr 1
  ac_rfl

/-- A complete-fibre-centered mask at the small prime loses exactly the zero coordinate
when summed over two units at a unit target. -/
theorem left_unit_projection (z : Lˣ) (g : L → ℂ) (hg : ∑ x : L, g x = 0) :
    (∑ u : Lˣ, ∑ v : Lˣ, g ((z*(u*v)⁻¹ : Lˣ):L)) =
      -((Fintype.card Lˣ : ℂ)*g 0) := by
  simp_rw [sum_units_permute_product z _ (fun v => g (v:L)),
    sum_units_sub_zero_projection g, hg, zero_sub]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_neg]

/-- Exact dangerous-stratum formula. The input f₂ is the second mask after averaging over
the left coordinate; first is the constant right projection of the first mask. -/
theorem projected_double_zero_rank_one
    (zL : Lˣ) (zR : Rˣ) (first : ℂ) (f₂ : Rˣ → ℂ)
    (f₃ : L → Rˣ → ℂ) (hcenter : ∀ w, ∑ x : L, f₃ x w = 0) :
    (∑ vR : Rˣ, ∑ uR : Rˣ, first * f₂ vR *
      (∑ uL : Lˣ, ∑ vL : Lˣ,
        f₃ ((zL*(uL*vL)⁻¹ : Lˣ):L) (zR*(uR*vR)⁻¹))) =
      -((Fintype.card Lˣ : ℂ) * first * (∑ vR, f₂ vR) * (∑ t : Rˣ, f₃ 0 t)) := by
  simp_rw [left_unit_projection zL _ (hcenter _)]
  have hmove (vR : Rˣ) :
      (∑ uR : Rˣ, first * f₂ vR *
        -((Fintype.card Lˣ : ℂ) * f₃ 0 (zR*(uR*vR)⁻¹))) =
        -((Fintype.card Lˣ : ℂ) * first * f₂ vR * (∑ t : Rˣ, f₃ 0 t)) := by
    have hre : (∑ uR : Rˣ, f₃ 0 (zR*(uR*vR)⁻¹)) = ∑ t : Rˣ, f₃ 0 t := by
      simp_rw [mul_comm _ vR]
      exact sum_units_permute_product zR vR (f₃ 0)
    calc
      _ = -((Fintype.card Lˣ : ℂ) * first * f₂ vR *
            ∑ uR : Rˣ, f₃ 0 (zR*(uR*vR)⁻¹)) := by
          rw [mul_sum, ← sum_neg_distrib]
          refine sum_congr rfl fun uR _ => ?_
          ring
      _ = _ := by rw [hre]
  simp_rw [hmove]
  rw [sum_neg_distrib, ← sum_mul, ← mul_sum]

/-- In the narrower bridge, one E-axis exceeds the complementary degree even after an
error smaller than half the explicit positive margin. -/
theorem deltaABC_one_initial_long (u v z δ η₁ η₂ e : ℚ)
    (huv : u ≤ v) (hABC : 12 < 5*u+23*v)
    (hz : (u+v)/3 ≤ z) (hδ : δ ≤ z-(u+v)/3)
    (hη : η₁+η₂ = 1-u-δ) (he : e < (7*v-3)/6) :
    0 < (7*v-3)/6 ∧ (1-v-z+e < η₁ ∨ 1-v-z+e < η₂) := by
  constructor
  · linarith [hABC,huv]
  · by_contra! h
    linarith [h.1,h.2]

end
end OddTwin.KloostermanCRT
#print axioms OddTwin.KloostermanCRT.left_unit_projection
#print axioms OddTwin.KloostermanCRT.projected_double_zero_rank_one

#print axioms OddTwin.KloostermanCRT.deltaABC_one_initial_long
