module

public import OddTwin.Core.FiniteSignedDifferencing
import Mathlib.Tactic

/-!
# Complete finite additive projections of signed averages

A surjective additive projection has genuinely uniform fibres. The lemmas
here retain complex values and, where applicable, a bounded residual
periodic factor. No arithmetic or character-sum estimate is assumed.
-/

@[expose] public section

open scoped BigOperators NNRat
open Finset

namespace OddTwin.FiniteSignedDifferencing

noncomputable section

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]

/-- An exact splitting by a set-theoretic section; the section need not be
an additive or linear map. -/
def additiveProjectionEquiv (φ : G →+ K) (hφ : Function.Surjective φ) :
    G ≃ K × φ.ker := by
  let s := Function.surjInv hφ
  have hs (k : K) : φ (s k) = k := Function.rightInverse_surjInv hφ k
  refine
    { toFun := fun g => (φ g, ⟨g - s (φ g), by
        rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
      invFun := fun p => s p.1 + p.2.val
      left_inv := fun g => by simp only; abel
      right_inv := ?_ }
  rintro ⟨k,z⟩
  have he : φ (s k+z.val) = k := by
    rw [map_add, hs, AddMonoidHom.mem_ker.mp z.property, add_zero]
  apply Prod.ext
  · exact he
  · apply Subtype.ext
    change s k + z.val - s (φ (s k+z.val)) = z.val
    rw [he]
    abel

theorem additiveProjectionEquiv_fst (φ : G →+ K) (hφ : Function.Surjective φ) (g : G) :
    (additiveProjectionEquiv φ hφ g).1 = φ g := rfl

variable [Fintype G] [Fintype K]

/-- Exact complete projection for any normalized finite expectation,
including real signed and complex character-valued sums. -/
theorem expect_comp_surjective_addHom {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A]
    (φ : G →+ K) (hφ : Function.Surjective φ) (f : K → A) :
    (𝔼 x, f (φ x)) = 𝔼 y, f y := by
  classical
  let : Fintype φ.ker := Fintype.ofFinite _
  calc
    _ = 𝔼 p : K × φ.ker, f p.1 :=
      Fintype.expect_equiv (additiveProjectionEquiv φ hφ) _ _
        fun g => congrArg f (additiveProjectionEquiv_fst φ hφ g).symm
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp only [Fintype.expect_const]

/-- The same complete projection allows an arbitrary affine offset. -/
theorem expect_affine_surjective_addHom {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A]
    (φ : G →+ K) (hφ : Function.Surjective φ) (c : K) (f : K → A) :
    (𝔼 x, f (c + φ x)) = 𝔼 y, f y :=
  (expect_comp_surjective_addHom φ hφ (fun y => f (c+y))).trans
    (Fintype.expect_equiv (Equiv.addLeft c) _ _ fun _ => rfl)

/-- A prescribed local value has exact probability `1 / |K|`. -/
theorem expect_affine_single_hit [DecidableEq K] (φ : G →+ K) (hφ : Function.Surjective φ) (a b : K) :
    (𝔼 x : G, (if a+φ x = b then (1 : ℝ) else 0)) = (Fintype.card K : ℝ)⁻¹ := by
  classical
  rw [expect_affine_surjective_addHom φ hφ a (fun y => if y=b then (1 : ℝ) else 0)]
  rw [Fintype.expect_eq_sum_div_card]
  simp [div_eq_mul_inv]

/-- Factor a complex complete residue average against a weight that is
constant along a family of shifts projecting onto the whole residue field. -/
theorem expect_periodic_mul_complete {H : Type*} [AddCommGroup H] [Fintype H]
    (π : G →+ K) (φ : H →+ G) (hsurj : Function.Surjective (π.comp φ))
    (w : G → ℂ) (hw : ∀ x h, w (x+φ h) = w x) (f : K → ℂ) :
    (𝔼 x, w x * f (π x)) = (𝔼 x, w x) * 𝔼 k, f k := by
  calc
    _ = 𝔼 _h : H, 𝔼 x, w x * f (π x) := (Fintype.expect_const _).symm
    _ = 𝔼 h : H, 𝔼 x, w (x+φ h) * f (π (x+φ h)) :=
      expect_congr rfl fun h _ =>
        (Fintype.expect_equiv (Equiv.addRight (φ h)) _ _ fun _ => rfl).symm
    _ = 𝔼 x : G, 𝔼 h : H, w x * f (π x + (π.comp φ) h) := by
      simp only [hw, map_add, AddMonoidHom.comp_apply]
      exact expect_comm _ _ (fun h x => w x * f (π x + π (φ h)))
    _ = _ := by
      rw [expect_mul]
      apply expect_congr rfl
      intro x _
      rw [← mul_expect, expect_affine_surjective_addHom _ hsurj]

end

end OddTwin.FiniteSignedDifferencing
