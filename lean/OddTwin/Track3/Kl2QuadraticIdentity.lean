module

public import OddTwin.Track3.Kl2QuadraticFibre

/-! Literal rank-two Kloosterman identity in the nonsquare quadratic
model. This is finite local arithmetic, not the shared-divisor CRT
bound, a sheaf construction, or an assertion about manuscript D₃. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanMobiusCorrelation
noncomputable section

private theorem sum_by_fibre {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (g : B → ℂ) :
    (∑ x : A, g (f x)) =
      ∑ b : B, (((univ : Finset A).filter (fun x => f x = b)).card : ℂ) * g b := by
  classical
  rw [← Finset.sum_fiberwise' univ f g]
  simp [nsmul_eq_mul]

private theorem sum_units_as_mask {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (g : E → ℂ) : (∑ u : Eˣ, g (u : E)) = ∑ x : E, if x = 0 then 0 else g x := by
  classical
  have hs : (univ.image fun u : Eˣ => (u : E)) = univ.erase (0 : E) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u, hu⟩ => ⟨hu ▸ u.ne_zero, trivial⟩,
      fun ⟨hx, _⟩ => ⟨Units.mk0 x hx, rfl⟩⟩
  rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hs]
  have he : univ.erase (0 : E) = univ.filter (fun x : E => x ≠ 0) := by
    ext x
    simp
  rw [he, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = 0 <;> simp [h]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def quadModelKl2 (ψ : AddChar F ℂ) (d a : F) : ℂ :=
  ∑ z : F × F, if z.1*z.1-d*z.2*z.2 = 0 then 0 else
    ψ ((2*z.1) * (1 + a/(z.1*z.1-d*z.2*z.2)))

theorem kl2_square_add_quadModel (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hchar : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0) {d a : F}
    (hd : ¬ IsSquare d) (ha : a ≠ 0) :
    kloostermanSum ψ 1 a ^ 2 + quadModelKl2 ψ d a = 2 * (Fintype.card F : ℂ) := by
  classical
  let g : F × F → ℂ := fun w =>
    if w.2 = 0 then 0 else ψ (w.1 * (1 + a/w.2))
  let f : F × F → F × F := fun z => (z.1+z.2,z.1*z.2)
  let j : F × F → F × F := fun z => (2*z.1,z.1*z.1-d*z.2*z.2)
  have hs : kloostermanSum ψ 1 a ^ 2 = ∑ z : F × F, g (f z) := by
    simp only [pow_two, kloostermanSum, one_mul, Fintype.sum_prod_type,
      sum_mul, mul_sum]
    simp only [Units.val_inv_eq_inv_val]
    rw [sum_units_as_mask (fun x : F =>
      ∑ y : Fˣ, ψ ((y : F) + a * (y : F)⁻¹) * ψ (x + a * x⁻¹))]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx, f, g]
    · rw [ite_eq_right hx, sum_units_as_mask (fun y : F =>
        ψ (y + a * y⁻¹) * ψ (x + a * x⁻¹))]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y = 0
      · simp [hy, f, g]
      · rw [ite_eq_right hy, ← ψ.map_add_eq_mul]
        simp only [f, g, ite_eq_right (mul_ne_zero hx hy)]
        congr 1
        field_simp [hx, hy]
        ring
  have hq : quadModelKl2 ψ d a = ∑ z : F × F, g (j z) := rfl
  rw [hs, hq, sum_by_fibre f g, sum_by_fibre j g, ← sum_add_distrib]
  have hc (w : F × F) :
      ((univ : Finset (F × F)).filter (fun z => f z = w)).card +
        ((univ : Finset (F × F)).filter (fun z => j z = w)).card = 2 := by
    simpa [f, j, splitFibre, quadCoordinateFibre, Prod.ext_iff] using
      complementary_split_quad_norm_count hchar h2 hd w.1 w.2
  simp_rw [← add_mul, ← Nat.cast_add, hc, Nat.cast_ofNat]
  rw [← mul_sum, Fintype.sum_prod_type, sum_comm]
  have horth (n : F) : (∑ s : F, g (s,n)) =
      if n = -a then (Fintype.card F : ℂ) else 0 := by
    by_cases hn : n = 0
    · simp [g, hn, ha]
    · simp only [g, ite_eq_right hn]
      have hh : (1 + a/n) = 0 ↔ n = -a := by
        rw [add_div' a 1 n hn, one_mul, div_eq_zero_iff, or_iff_left hn]
        constructor <;> intro h <;> linear_combination h
      simpa only [AddChar.mulShift_apply, Nat.cast_ite, Nat.cast_zero, hh] using
        AddChar.sum_mulShift (1+a/n) (AddChar.IsPrimitive.of_ne_one hψ)
  simp only [horth]
  simp

local instance quadModelFintype (d : F) : Fintype (QuadraticAlgebra F d 0) :=
  Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd d 0).symm

theorem quadModelKl2_is_literal_extension (ψ : AddChar F ℂ) (d a : F)
    [Fact (¬ IsSquare d)] :
    quadModelKl2 ψ d a =
      kloostermanSum (ψ.compAddMonoidHom
          (QuadraticAlgebra.trace : QuadraticAlgebra F d 0 →ₗ[F] F).toAddMonoidHom)
        1 (algebraMap F (QuadraticAlgebra F d 0) a) := by
  classical
  let E := QuadraticAlgebra F d 0
  unfold kloostermanSum
  simp only [one_mul, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
    Units.val_inv_eq_inv_val]
  rw [sum_units_as_mask (fun x : E =>
    ψ (QuadraticAlgebra.trace (x + algebraMap F E a * x⁻¹)))]
  unfold quadModelKl2
  refine Fintype.sum_equiv (QuadraticAlgebra.equivProd d 0).symm _ _ fun z => ?_
  let x : E := ⟨z.1,z.2⟩
  change (if z.1*z.1-d*z.2*z.2 = 0 then 0 else _) =
    if x = 0 then 0 else _
  have hn : QuadraticAlgebra.norm x = z.1*z.1-d*z.2*z.2 := by
    simp [x, QuadraticAlgebra.norm_def]
  by_cases hx : x = 0
  · have hz : z.1*z.1-d*z.2*z.2 = 0 := by rw [← hn, hx, QuadraticAlgebra.norm_zero]
    simp only [hz, hx, ite_true]
  · have hz : z.1*z.1-d*z.2*z.2 ≠ 0 := by
      rw [← hn]
      exact fun h => hx (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h)
    rw [ite_eq_right hz, ite_eq_right hx]
    change ψ _ = ψ (QuadraticAlgebra.trace (x + algebraMap F E a * x⁻¹))
    congr 1
    rw [map_add, ← Algebra.smul_def, map_smul, smul_eq_mul, QuadraticAlgebra.inv_def,
      map_smul, QuadraticAlgebra.trace_star, smul_eq_mul, hn]
    simp only [x, QuadraticAlgebra.trace_def, zero_mul, add_zero]
    ring

theorem kl2_quadraticExtension_literal (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hchar : ringChar F ≠ 2) (h2 : (2 : F) ≠ 0) (d : F)
    [Fact (¬ IsSquare d)] {a : F} (ha : a ≠ 0) :
    kloostermanSum ψ 1 a ^ 2 +
      kloostermanSum (ψ.compAddMonoidHom
          (QuadraticAlgebra.trace : QuadraticAlgebra F d 0 →ₗ[F] F).toAddMonoidHom)
        1 (algebraMap F (QuadraticAlgebra F d 0) a) = 2 * (Fintype.card F : ℂ) := by
  rw [← quadModelKl2_is_literal_extension ψ d a]
  exact kl2_square_add_quadModel ψ hψ hchar h2 Fact.out ha

end
#print axioms kl2_square_add_quadModel
#print axioms quadModelKl2_is_literal_extension
#print axioms kl2_quadraticExtension_literal
end OddTwin.KloostermanMobiusCorrelation
