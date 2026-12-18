module

public import OddTwin.Core.QuadraticParallelogram
public import OddTwin.Core.MarkedCrossTransport

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Even local symbols delete at most one complete residue

The A-squarefree Pellet factor uses an even exponent. If its Wronskian
shares the selected active prime, the resulting factor is only a
single-residue exclusion, not another competing odd character.
-/

open Polynomial Finset
open scoped BigOperators
open OddTwin.CartierWronskian (wronskian residueQuadraticChar)
open OddTwin.SameDLocalCompletion (residueProjection residueProjection_surjective residueChar_congr
  residueChar_affine_power_translate)
open OddTwin.FiniteSignedDifferencing (expect_affine_single_hit)
open OddTwin.QuadraticParallelogram (residueChar_eq_quad_mk)

namespace OddTwin.MarkedEvenLocalDeletion

@[expose] public section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quadraticChar_even_pow {e : ℕ} (he : 0 < e) (x : F) :
    quadraticChar F x ^ (2*e) = if x=0 then 0 else 1 := by
  by_cases hx : x = 0
  · rw [hx,ite_eq_left rfl,quadraticChar_zero,zero_pow (by omega)]
  · rw [ite_eq_right hx,pow_mul,quadraticChar_sq_one hx,one_pow]

theorem expect_even_local_deletion {G : Type*} [AddCommGroup G] [Fintype G]
    (π : G →+ F) (hπ : Function.Surjective π) (c : F) (e : ℕ) (he : 0 < e)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(𝔼 x, f x*(quadraticChar F (c+π x) : ℂ)^(2*e)) - 𝔼 x, f x‖ ≤
      (Fintype.card F : ℝ)⁻¹ := by
  rw [← expect_sub_distrib]
  calc
    _ ≤ 𝔼 x, ‖f x*(quadraticChar F (c+π x) : ℂ)^(2*e)-f x‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 x, if c+π x=0 then (1:ℝ) else 0 := by
      apply expect_le_expect
      intro x _
      rw [← Int.cast_pow,quadraticChar_even_pow he]
      by_cases hx : c+π x=0
      · rw [ite_eq_left hx,ite_eq_left hx,Int.cast_zero,mul_zero,zero_sub,norm_neg]
        exact hf x
      · rw [ite_eq_right hx,ite_eq_right hx,Int.cast_one,mul_one,sub_self,norm_zero]
    _ = _ := expect_affine_single_hit π hπ c 0

omit [DecidableEq F] in
theorem expect_even_residue_deletion {p g e : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {P B : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hB : ¬ P ∣ B) (hg : P.natDegree ≤ g) (he : 0 < e)
    (A : F[X]) (f : V F g → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(𝔼 x, f x*(residueQuadraticChar P (A+B*x.1^p) : ℂ)^(2*e)) - 𝔼 x, f x‖ ≤
      ((Fintype.card F : ℝ)^P.natDegree)⁻¹ := by
  classical
  obtain ⟨u,hu⟩ := residueChar_affine_power_translate hp2 hPm (Fact.out : Irreducible P) hB A
  let c : AdjoinRoot P := -(AdjoinRoot.mk P u.1)
  let π := residueProjection g P
  have hu' (x : V F g) :
      (residueQuadraticChar P (A+B*x.1^p) : ℂ)^(2*e) =
        (quadraticChar (AdjoinRoot P) (c+π x) : ℂ)^(2*e) := by
    rw [hu,Int.cast_mul,mul_pow]
    have hB0 : AdjoinRoot.mk P B ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hB
    rw [← Int.cast_pow,residueChar_eq_quad_mk (P := P) B,pow_mul,quadraticChar_sq_one hB0,
      one_pow,Int.cast_one,one_mul,residueChar_eq_quad_mk,map_sub]
    change (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P x.1-AdjoinRoot.mk P u.1) : ℂ)^(2*e) =
      (quadraticChar (AdjoinRoot P) (-(AdjoinRoot.mk P u.1)+AdjoinRoot.mk P x.1) : ℂ)^(2*e)
    rw [sub_eq_add_neg,add_comm (AdjoinRoot.mk P x.1)]
  simp_rw [hu']
  have hb := expect_even_local_deletion π (residueProjection_surjective hPm hg) c e he f hf
  have hcard : Fintype.card (AdjoinRoot P) = (Fintype.card F)^P.natDegree :=
    (Fintype.card_congr (OddTwin.SameDLocalCompletion.residueEquiv hPm).symm).trans (card_V F _)
  rwa [hcard,Nat.cast_pow] at hb

omit [DecidableEq F] in
theorem residue_even_zero_slope {p e : ℕ} {P B : F[X]}
    (hB : P ∣ B) (A t : F[X]) :
    (residueQuadraticChar P (A+B*t^p) : ℂ)^(2*e) = (residueQuadraticChar P A : ℂ)^(2*e) := by
  have h : residueQuadraticChar P (A+B*t^p) = residueQuadraticChar P A := by
    apply residueChar_congr
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left hB _
  rw [h]

omit [Fintype F] [DecidableEq F] in
/-- Actual normal-form relation between the first marked cofactor
Wronskian and the Wronskian governing the unchanged A-squarefree test. -/
theorem actual_A_wronskian_fixed_relation {D Eᵢ Jᵢ Jⱼ A C Z : F[X]}
    (h : Eᵢ*A+Jᵢ*C = Z) :
    Jᵢ^2*wronskian (D*(Eᵢ*Jⱼ)) C + Eᵢ^2*wronskian (D*(Jᵢ*Jⱼ)) A =
      wronskian (D*(Eᵢ*(Jᵢ*Jⱼ))) Z := by
  have h₁ := OddTwin.MarkedCrossTransport.wronskian_common_factor (D*(Eᵢ*Jⱼ)) C Jᵢ
  have h₂ := OddTwin.MarkedCrossTransport.wronskian_common_factor (D*(Jᵢ*Jⱼ)) A Eᵢ
  rw [← h₁,← h₂,← h]
  have hb₁ : D*(Eᵢ*Jⱼ)*Jᵢ = D*(Eᵢ*(Jᵢ*Jⱼ)) := by ring
  have hb₂ : D*(Jᵢ*Jⱼ)*Eᵢ = D*(Eᵢ*(Jᵢ*Jⱼ)) := by ring
  rw [hb₁,hb₂]
  simp only [wronskian, derivative_add]
  ring

omit [DecidableEq F] in
open scoped Classical in
/-- Keep a constant even symbol exactly when its local slope vanishes.
For a nonzero local slope, replace it by 1 and count its unique hole. -/
def retainedEvenConstant (P A B : F[X]) (e : ℕ) : ℂ :=
  if P ∣ B then (residueQuadraticChar P A : ℂ)^(2*e) else 1

omit [DecidableEq F] in
theorem retainedEvenConstant_norm_le_one (P A B : F[X]) (e : ℕ) :
    ‖retainedEvenConstant P A B e‖ ≤ 1 := by
  classical
  unfold retainedEvenConstant
  by_cases hB : P∣B
  · rw [ite_eq_left hB, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (OddTwin.SameDGroupedCube.norm_residueChar_le_one P A)
  · rw [ite_eq_right hB, norm_one]

omit [DecidableEq F] in
theorem expect_even_residue_retain_or_delete {p g : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {P B : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hg : P.natDegree ≤ g) (e : ℕ)
    (A : F[X]) (f : V F g → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(𝔼 x, f x*(residueQuadraticChar P (A+B*x.1^p) : ℂ)^(2*e)) -
      retainedEvenConstant P A B e*(𝔼 x, f x)‖ ≤ ((Fintype.card F : ℝ)^P.natDegree)⁻¹ := by
  classical
  unfold retainedEvenConstant
  by_cases hB : P∣B
  · rw [ite_eq_left hB]
    simp_rw [residue_even_zero_slope (p := p) (e := e) hB A]
    rw [← expect_mul, mul_comm (𝔼 x, f x), sub_self, norm_zero]
    positivity
  · rw [ite_eq_right hB,one_mul]
    by_cases he : e = 0
    · simp [he]
    · exact expect_even_residue_deletion hp2 hPm hB hg (Nat.pos_of_ne_zero he) A f hf

end
end
end OddTwin.MarkedEvenLocalDeletion
