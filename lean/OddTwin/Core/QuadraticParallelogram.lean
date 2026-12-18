module

public import OddTwin.Core.SameDGroupedCube
public import OddTwin.Core.FiniteSignedProjection
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import all OddTwin.Core.FiniteSignedDifferencing
import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Exact quadratic autocorrelation and parallelogram mass

A fractional-linear permutation, with inversion at zero defined as
zero, gives the second quadratic autocorrelation exactly. Averaging
the complete parallelogram gives the elementary U² mass, with no
pointwise Weil bound.
-/

open Finset
open scoped BigOperators

namespace OddTwin.QuadraticParallelogram

@[expose] public section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def auto (a x : F) : ℤ := quadraticChar F (x+a) * quadraticChar F x

theorem sum_auto_zero : ∑ x : F, auto 0 x = (Fintype.card F : ℤ)-1 := by
  have h0 : auto 0 (0:F) = 0 := by simp [auto]
  have h1 : ∀ x ∈ (univ.erase (0:F)), auto 0 x = 1 := by
    intro x hx
    have hz := (mem_erase.mp hx).1
    rw [auto,add_zero, ← pow_two, quadraticChar_sq_one hz]
  rw [← sum_erase_add _ _ (mem_univ (0:F)), h0,add_zero]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ (0:F)), card_univ]
  exact Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos)

def inversePermutation (a : F) (ha : a ≠ 0) : F ≃ F :=
  ({ toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv } : F ≃ F).trans
    ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft 1))

omit [Fintype F] [DecidableEq F] in
theorem inversePermutation_apply (a : F) (ha : a ≠ 0) (x : F) :
    inversePermutation a ha x = 1+a*x⁻¹ := rfl

theorem sum_auto_ne_zero (hp : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    ∑ x : F, auto a x = -1 := by
  let e := inversePermutation a ha
  have heSum := (Equiv.sum_comp e (quadraticChar F)).trans (quadraticChar_sum_zero (F := F) hp)
  have hzero : quadraticChar F (e 0) = 1 := by
    change quadraticChar F (inversePermutation a ha 0) = 1
    rw [inversePermutation_apply, inv_zero,mul_zero,add_zero,map_one]
  have hf₀ : auto a 0 = 0 := by simp [auto]
  have hEq (x : F) (hx : x ∈ univ.erase (0:F)) : auto a x = quadraticChar F (e x) := by
    have hx₀ := (mem_erase.mp hx).1
    have he : e x * x = x+a := by
      change inversePermutation a ha x*x = x+a
      rw [inversePermutation_apply,add_mul,one_mul,mul_assoc,inv_mul_cancel₀ hx₀,mul_one]
    rw [auto, ← he,map_mul,mul_assoc, ← pow_two,quadraticChar_sq_one hx₀,mul_one]
  have heErase := sum_erase_add (univ : Finset F) (fun x => quadraticChar F (e x)) (mem_univ (0:F))
  rw [hzero,heSum] at heErase
  rw [← sum_erase_add _ _ (mem_univ (0:F)), hf₀,add_zero,sum_congr rfl hEq]
  omega

def cube (a b x : F) : ℤ := auto a (x+b) * auto a x

theorem sum_cube_on_direction (a : F) :
    ∑ b : F, ∑ x : F, cube a b x = (∑ x : F, auto a x)^2 := by
  calc
    _ = ∑ x : F, ∑ b : F, auto a (x+b) * auto a x := sum_comm
    _ = ∑ x : F, (∑ b : F, auto a b) * auto a x := by
      apply sum_congr rfl
      intro x _
      rw [← sum_mul]
      exact congrArg (fun n : ℤ => n * auto a x) (Equiv.sum_comp (Equiv.addLeft x) (auto a))
    _ = _ := by rw [← mul_sum,pow_two]

theorem sum_cube (hp : ringChar F ≠ 2) :
    ∑ a : F, ∑ b : F, ∑ x : F, cube a b x =
      (Fintype.card F : ℤ)*((Fintype.card F : ℤ)-1) := by
  simp_rw [sum_cube_on_direction]
  rw [← sum_erase_add _ _ (mem_univ (0:F)),sum_auto_zero]
  have h1 : ∀ a ∈ univ.erase (0:F), (∑ x : F, auto a x)^2 = (1:ℤ) := by
    intro a ha
    rw [sum_auto_ne_zero hp (mem_erase.mp ha).1]
    norm_num
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ (0:F)),
    card_univ, Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos), Nat.cast_one]
  ring

theorem expect_cube (hp : ringChar F ≠ 2) :
    (𝔼 a : F, 𝔼 b : F, 𝔼 x : F, (cube a b x : ℝ)) =
      ((Fintype.card F : ℝ)-1)/(Fintype.card F : ℝ)^2 := by
  have hs : (∑ a : F, ∑ b : F, ∑ x : F, (cube a b x : ℝ)) =
      (Fintype.card F : ℝ)*((Fintype.card F : ℝ)-1) := by exact_mod_cast sum_cube (F := F) hp
  simp_rw [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [hs]
  have hn : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp


section RealDifferencing

variable {G H₁ H₂ : Type*} [AddCommGroup G] [Fintype G]
  [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]

open OddTwin.FiniteSignedDifferencing (difference difference_mul difference_unit_constant
  difference_additive_character PeriodicWeight expect_translate weighted_sq_bound
  translated_correlation expect_sq_bound re_expect expect_comp_surjective_addHom
  expect_affine_surjective_addHom)

theorem signed_real_differencing_step (φ : H₁ →+ G) (w : PeriodicWeight φ) (f : G → ℂ) :
    ‖𝔼 x, w.value x*f x‖^2 ≤ 𝔼 h : H₁, (𝔼 x, difference (φ h) f x).re := by
  have he :
      (𝔼 x, w.value x*f x) = 𝔼 x : G, w.value x * (𝔼 h : H₁, f (x+φ h)) := by
    calc
      _ = 𝔼 _h : H₁, 𝔼 x : G, w.value x*f x := (Fintype.expect_const _).symm
      _ = 𝔼 h : H₁, 𝔼 x : G, w.value (x+φ h)*f (x+φ h) :=
        expect_congr rfl fun h _ => (expect_translate (φ h) (fun x => w.value x*f x)).symm
      _ = 𝔼 x : G, 𝔼 h : H₁, w.value (x+φ h)*f (x+φ h) :=
        expect_comm _ _ (fun (h : H₁) (x : G) => w.value (x+φ h)*f (x+φ h))
      _ = _ := by
        apply expect_congr rfl
        intro x _
        rw [mul_expect]
        exact expect_congr rfl fun h _ => by rw [w.periodic]
  rw [he, ← translated_correlation]
  exact weighted_sq_bound _ _ w.norm_le_one

/-- Retain the real signed cube expectation, by applying Jensen to
real means before bounding by the modulus of the inner mean. -/
theorem signed_two_step_real (φ₁ : H₁ →+ G) (φ₂ : H₂ →+ G)
    (w₁ : PeriodicWeight φ₁) (w₂ : PeriodicWeight φ₂) (f : G → ℂ) :
    ‖𝔼 x, w₁.value x * (w₂.value x * f x)‖^4 ≤
      𝔼 a : H₁, 𝔼 b : H₂, (𝔼 x, difference (φ₂ b) (difference (φ₁ a) f) x).re := by
  let f₁ (x : G) := w₂.value x * f x
  let d (a : H₁) : G → ℂ := difference (φ₁ a) f₁
  have hf := signed_real_differencing_step φ₁ w₁ f₁
  have hd (a : H₁) :
      ‖𝔼 x, d a x‖^2 ≤ 𝔼 b : H₂, (𝔼 x, difference (φ₂ b) (difference (φ₁ a) f) x).re := by
    have he : d a = fun x => (w₂.differenced (φ₁ a)).value x * difference (φ₁ a) f x := by
      funext x
      exact difference_mul (φ₁ a) w₂.value f x
    rw [he]
    exact signed_real_differencing_step φ₂ (w₂.differenced (φ₁ a)) _
  calc
    _ = (‖𝔼 x : G, w₁.value x*f₁ x‖^2)^2 := by rw [← pow_mul]
    _ ≤ (𝔼 a : H₁, (𝔼 x : G, d a x).re)^2 := pow_le_pow_left₀ (sq_nonneg _) hf 2
    _ ≤ 𝔼 a : H₁, (𝔼 x : G, d a x).re^2 := expect_sq_bound _
    _ ≤ 𝔼 a : H₁, ‖𝔼 x : G, d a x‖^2 := by
      apply expect_le_expect
      intro a _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    _ ≤ _ := expect_le_expect fun a _ => hd a

theorem two_differences_kill_additive_char (a b : G) (ξ : AddChar G ℂ) (f : G → ℂ) :
    difference b (difference a (fun x => ξ x * f x)) = difference b (difference a f) := by
  rw [difference_additive_character, difference_unit_constant _ _ _ (ξ.norm_apply a)]

theorem signed_two_step_real_twisted (φ₁ : H₁ →+ G) (φ₂ : H₂ →+ G)
    (w₁ : PeriodicWeight φ₁) (w₂ : PeriodicWeight φ₂) (f : G → ℂ) (ξ : AddChar G ℂ) :
    ‖𝔼 x, w₁.value x * (w₂.value x * (ξ x*f x))‖^4 ≤
      𝔼 a : H₁, 𝔼 b : H₂, (𝔼 x, difference (φ₂ b) (difference (φ₁ a) f) x).re := by
  exact (signed_two_step_real φ₁ φ₂ w₁ w₂ (fun x => ξ x*f x)).trans_eq
    (by simp_rw [two_differences_kill_additive_char])

def projectedSymbol (π : G →+ F) (c : F) (x : G) : ℂ := (quadraticChar F (c+π x) : ℂ)

omit [Fintype G] in
theorem double_difference_projectedSymbol_re (π : G →+ F) (c : F) (a b x : G) :
    (difference b (difference a (projectedSymbol π c)) x).re =
      (cube (π a) (π b) (c+π x) : ℝ) := by
  have h1 : c+π (x+b+a) = c+π x+π b+π a := by simp only [map_add]; abel
  have h2 : c+π (x+b) = c+π x+π b := by rw [map_add,add_assoc]
  have h3 : c+π (x+a) = c+π x+π a := by rw [map_add,add_assoc]
  simp only [difference,cube,auto,projectedSymbol,map_intCast,← Int.cast_mul,
    Complex.intCast_re,h1,h2,h3]

theorem expect_projected_cube
    (π : G →+ F) (hπ : Function.Surjective π) (c : F)
    (φ₁ : H₁ →+ G) (φ₂ : H₂ →+ G)
    (h₁ : Function.Surjective (π.comp φ₁)) (h₂ : Function.Surjective (π.comp φ₂))
    (hp : ringChar F ≠ 2) :
    (𝔼 a : H₁, 𝔼 b : H₂, (𝔼 x, difference (φ₂ b) (difference (φ₁ a) (projectedSymbol π c)) x).re) =
      ((Fintype.card F : ℝ)-1)/(Fintype.card F : ℝ)^2 := by
  calc
    _ = 𝔼 a : H₁, 𝔼 b : H₂, 𝔼 x : G,
        (cube ((π.comp φ₁) a) ((π.comp φ₂) b) (c+π x) : ℝ) := by
      simp_rw [re_expect,double_difference_projectedSymbol_re,AddMonoidHom.comp_apply]
    _ = 𝔼 a : H₁, 𝔼 b : H₂, 𝔼 x : F, (cube ((π.comp φ₁) a) ((π.comp φ₂) b) x : ℝ) :=
      expect_congr rfl fun a _ => expect_congr rfl fun b _ =>
        expect_affine_surjective_addHom π hπ c (fun x => (cube ((π.comp φ₁) a) ((π.comp φ₂) b) x : ℝ))
    _ = 𝔼 a : H₁, 𝔼 b : F, 𝔼 x : F, (cube ((π.comp φ₁) a) b x : ℝ) :=
      expect_congr rfl fun a _ => expect_comp_surjective_addHom (π.comp φ₂) h₂
        (fun b => 𝔼 x : F, (cube ((π.comp φ₁) a) b x : ℝ))
    _ = 𝔼 a : F, 𝔼 b : F, 𝔼 x : F, (cube a b x : ℝ) :=
      expect_comp_surjective_addHom (π.comp φ₁) h₁
        (fun a : F => 𝔼 b : F, 𝔼 x : F, (cube a b x : ℝ))
    _ = _ := expect_cube hp

/-- Exact elementary two-period bound in a genuinely complete active
residue; the sum itself may still contain two independent long periodic
factors and an arbitrary additive twist. -/
theorem projected_symbol_two_period_bound
    (π : G →+ F) (hπ : Function.Surjective π) (c : F)
    (φ₁ : H₁ →+ G) (φ₂ : H₂ →+ G)
    (h₁ : Function.Surjective (π.comp φ₁)) (h₂ : Function.Surjective (π.comp φ₂))
    (hp : ringChar F ≠ 2) (w₁ : PeriodicWeight φ₁) (w₂ : PeriodicWeight φ₂)
    (ξ : AddChar G ℂ) :
    ‖𝔼 x, w₁.value x * (w₂.value x * (ξ x * projectedSymbol π c x))‖^4 ≤
      ((Fintype.card F : ℝ)-1)/(Fintype.card F : ℝ)^2 :=
  (signed_two_step_real_twisted φ₁ φ₂ w₁ w₂ (projectedSymbol π c) ξ).trans_eq
    (expect_projected_cube π hπ c φ₁ φ₂ h₁ h₂ hp)

end RealDifferencing

section PolynomialResidues

open Polynomial
open OddTwin.SameDLocalCompletion (residueEquiv residueProjection residueProjection_surjective
  periodMul residueChar_affine_power_translate)
open OddTwin.CartierWronskian (residueQuadraticChar)
open OddTwin.FiniteSignedDifferencing (PeriodicWeight)

omit [Fintype F] [DecidableEq F] in
theorem period_projection_surjective {g : ℕ} {P M : F[X]} [Fact (Irreducible P)]
    (hPm : P.Monic) (hM : ¬ P ∣ M) (hg : M.natDegree + P.natDegree ≤ g) :
    Function.Surjective ((residueProjection g P).comp (periodMul g M)) := by
  intro z
  let b := AdjoinRoot.mk P M
  have hb : b ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hM
  have hd : P.natDegree ≤ g-M.natDegree := by omega
  obtain ⟨t,ht⟩ := residueProjection_surjective hPm hd (z/b)
  refine ⟨t,?_⟩
  change AdjoinRoot.mk P (M*t.1) = z
  rw [map_mul]
  change b * residueProjection (g-M.natDegree) P t = z
  rw [ht]
  field_simp

omit [DecidableEq F] in
theorem residueChar_eq_quad_mk {P : F[X]} [Fact (Irreducible P)]
    [Fintype (AdjoinRoot P)] [DecidableEq (AdjoinRoot P)] (z : F[X]) :
    residueQuadraticChar P z = quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P z) := by
  rw [residueQuadraticChar,dite_eq_left (Fact.out : Irreducible P)]
  simp only [quadraticChar_apply,quadraticCharFun]
  split_ifs <;> rfl

omit [DecidableEq F] in
/-- Complete two-period polynomial shift inequality with no Weil input,
when each short period-translation box can complete the selected prime.
The two period moduli need not have a short product. -/
theorem two_period_residue_completion {p g : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {P B M₁ M₂ : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hB : ¬ P ∣ B)
    (hM₁ : ¬ P ∣ M₁) (hM₂ : ¬ P ∣ M₂)
    (hg₁ : M₁.natDegree + P.natDegree ≤ g) (hg₂ : M₂.natDegree + P.natDegree ≤ g)
    (A : F[X]) (w₁ : PeriodicWeight (periodMul g M₁))
    (w₂ : PeriodicWeight (periodMul g M₂)) (ξ : AddChar (V F g) ℂ) :
    ‖𝔼 x, w₁.value x * (w₂.value x * (ξ x * (residueQuadraticChar P (A + B*x.1^p) : ℂ)))‖^4 ≤
      ((Fintype.card F : ℝ)^P.natDegree - 1)/((Fintype.card F : ℝ)^P.natDegree)^2 := by
  classical
  obtain ⟨u,hu⟩ := residueChar_affine_power_translate hp2 hPm (Fact.out : Irreducible P) hB A
  let π := residueProjection g P
  let c : AdjoinRoot P := -(AdjoinRoot.mk P u.1)
  let b : ℂ := (residueQuadraticChar P B : ℂ)
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [residueChar_eq_quad_mk]
    have hb₀ : AdjoinRoot.mk P B ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hB
    rcases quadraticChar_dichotomy hb₀ with h|h <;> simp [h]
  have hVal (x : V F g) :
      (residueQuadraticChar P (A + B*x.1^p) : ℂ) = b * projectedSymbol π c x := by
    rw [hu,Int.cast_mul]
    change b * (residueQuadraticChar P (x.1-u.1) : ℂ) = b * projectedSymbol π c x
    apply congrArg (fun z : ℂ => b*z)
    rw [residueChar_eq_quad_mk,map_sub]
    change (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P x.1 - AdjoinRoot.mk P u.1) : ℂ) =
      (quadraticChar (AdjoinRoot P) (-(AdjoinRoot.mk P u.1)+AdjoinRoot.mk P x.1) : ℂ)
    rw [sub_eq_add_neg,add_comm (AdjoinRoot.mk P x.1)]
  have he :
      (𝔼 x, w₁.value x * (w₂.value x * (ξ x * (residueQuadraticChar P (A + B*x.1^p) : ℂ)))) =
        b * 𝔼 x, w₁.value x * (w₂.value x * (ξ x * projectedSymbol π c x)) := by
    rw [mul_expect]
    apply expect_congr rfl
    intro x _
    rw [hVal]
    ring
  let _ : CharP (AdjoinRoot P) p :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective p
  have hpA : ringChar (AdjoinRoot P) ≠ 2 := by rw [ringChar.eq (AdjoinRoot P) p]; exact hp2
  have hcap : P.natDegree ≤ g := by omega
  have h := projected_symbol_two_period_bound π (residueProjection_surjective hPm hcap) c
    (periodMul g M₁) (periodMul g M₂) (period_projection_surjective hPm hM₁ hg₁)
    (period_projection_surjective hPm hM₂ hg₂) hpA w₁ w₂ ξ
  have hcard : Fintype.card (AdjoinRoot P) = (Fintype.card F)^P.natDegree :=
    (Fintype.card_congr (residueEquiv hPm).symm).trans (card_V F _)
  rw [he,Complex.norm_mul,hb,one_mul]
  rw [hcard,Nat.cast_pow] at h
  exact h

end PolynomialResidues


end
end
end OddTwin.QuadraticParallelogram
