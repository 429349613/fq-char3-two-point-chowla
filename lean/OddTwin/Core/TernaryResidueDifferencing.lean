module

public import OddTwin.Core.SharedPrimeTernaryFourier
public import OddTwin.Core.QuadraticParallelogram

import all OddTwin.Core.FiniteSignedDifferencing
import all OddTwin.Core.SignedFourierProjection
import Mathlib.Tactic

/-! Complete residue differencing using the verified ternary mixed
Fourier bound. It permits a shared distinct-root factor with two
periods, and a single quadratic factor with three periods. -/

@[expose] public section

open Finset
open scoped BigOperators Classical
open OddTwin.FiniteSignedDifferencing
open OddTwin.QuadraticParallelogram
open OddTwin.SignedFourierProjection
open OddTwin.SharedPrimeSignedCorrelation (chiC)
open OddTwin.SharedPrimeTernaryFourier

namespace OddTwin.TernaryResidueDifferencing

noncomputable section

variable {K G : Type*} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]

def fullAuto (f : K → ℂ) (a : K) : ℂ := 𝔼 x, difference a f x

/-- The normalized Fourier transform of autocorrelation is the
squared Fourier magnitude. -/
theorem fourier_fullAuto (f : K → ℂ) (ψ : AddChar K ℂ) :
    fourier (fullAuto f) ψ=(‖fourier f ψ‖^2 : ℝ) := by
  calc
    _ = 𝔼 a : K, 𝔼 x : K, f (x+a)*(starRingEnd ℂ) (f x)*(starRingEnd ℂ) (ψ a) := by
      simp only [fourier,fullAuto,difference,expect_mul]
    _ = 𝔼 x : K, (𝔼 a : K, f (a+x)*(starRingEnd ℂ) (ψ a))*(starRingEnd ℂ) (f x) := by
      rw [expect_comm]
      apply expect_congr rfl
      intro x _
      rw [expect_mul]
      apply expect_congr rfl
      intro a _
      rw [add_comm x a]
      ring
    _ = 𝔼 x, (ψ x*fourier f ψ)*(starRingEnd ℂ) (f x) := by
      apply expect_congr rfl
      intro x _
      rw [show (𝔼 a : K, f (a+x)*(starRingEnd ℂ) (ψ a))=ψ x*fourier f ψ
        from fourier_translate x f ψ]
    _ = fourier f ψ*(starRingEnd ℂ) (fourier f ψ) := by
      rw [conj_fourier,mul_expect]
      apply expect_congr rfl
      intro x _
      ring
    _ = _ := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem fullAuto_energy_le (f : K → ℂ) (hf : ∀ x, ‖f x‖≤1) {δ : ℝ}
    (hδ : ∀ ψ, ‖fourier f ψ‖≤δ) :
    (𝔼 a, ‖fullAuto f a‖^2)≤δ^2 := by
  rw [← fourier_parseval]
  simp only [fourier_fullAuto,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ ∑ ψ : AddChar K ℂ, δ^2*‖fourier f ψ‖^2 := by
      apply sum_le_sum
      intro ψ _
      rw [abs_of_nonneg (sq_nonneg (‖fourier f ψ‖)),pow_two (‖fourier f ψ‖^2)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hδ ψ) _) (sq_nonneg _)
    _ = δ^2*(𝔼 x, ‖f x‖^2) := by rw [← mul_sum,fourier_parseval]
    _ ≤ δ^2*1 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
      simpa only [Fintype.expect_const] using (expect_le_expect
        (s := (univ : Finset K)) (g := fun _ => (1 : ℝ))
        (fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)))
    _ = _ := mul_one _

theorem fullAuto_energy_eq_real_cube (f : K → ℂ) :
    (𝔼 a : K, 𝔼 b : K, (𝔼 x, difference b (difference a f) x).re) =
      𝔼 a, ‖fullAuto f a‖^2 := by
  apply expect_congr rfl
  intro a _
  have h := translated_correlation (AddMonoidHom.id K) (difference a f)
  have hx (x : K) : (𝔼 y, difference a f (x+y))=fullAuto f a := by
    simpa only [add_comm,fullAuto] using FiniteSignedDifferencing.expect_translate x (difference a f)
  simpa only [AddMonoidHom.id_apply,hx,Fintype.expect_const] using h.symm

variable {H₁ H₂ H₃ : Type*}
variable [AddCommGroup H₁] [Fintype H₁] [AddCommGroup H₂] [Fintype H₂]

/-- Two separate period groups can use every Fourier magnitude of
the complete local function, without assuming their product fits. -/
theorem projected_two_period_fourier_bound
    (π : G →+ K) (hπ : Function.Surjective π)
    (φ₁ : H₁ →+ G) (φ₂ : H₂ →+ G)
    (h₁ : Function.Surjective (π.comp φ₁)) (h₂ : Function.Surjective (π.comp φ₂))
    (w₁ : PeriodicWeight φ₁) (w₂ : PeriodicWeight φ₂) (ξ : AddChar G ℂ)
    (f : K → ℂ) (hf : ∀ x, ‖f x‖≤1) {δ : ℝ} (hδ : ∀ ψ, ‖fourier f ψ‖≤δ) :
    ‖𝔼 x, w₁.value x*(w₂.value x*(ξ x*f (π x)))‖^4≤δ^2 := by
  refine (signed_two_step_real_twisted φ₁ φ₂ w₁ w₂ (fun x => f (π x)) ξ).trans ?_
  have hDiff (a b x : G) :
      difference b (difference a (fun y => f (π y))) x =
        difference (π b) (difference (π a) f) (π x) := by
    simp only [difference,map_add]
  simp only [hDiff,← AddMonoidHom.comp_apply]
  calc
    _ = 𝔼 a : H₁, 𝔼 b : H₂, (𝔼 y : K, difference ((π.comp φ₂) b) (difference ((π.comp φ₁) a) f) y).re := by
      apply expect_congr rfl
      intro a _
      apply expect_congr rfl
      intro b _
      rw [expect_comp_surjective_addHom _ hπ]
    _ = 𝔼 a : H₁, 𝔼 b : K, (𝔼 y : K, difference b (difference ((π.comp φ₁) a) f) y).re := by
      apply expect_congr rfl
      intro a _
      exact expect_comp_surjective_addHom (π.comp φ₂) h₂
        (fun b : K => (𝔼 y : K, difference b (difference ((π.comp φ₁) a) f) y).re)
    _ = 𝔼 a : K, 𝔼 b : K, (𝔼 y : K, difference b (difference a f) y).re :=
      expect_comp_surjective_addHom (π.comp φ₁) h₁
        (fun a : K => 𝔼 b : K, (𝔼 y : K, difference b (difference a f) y).re)
    _ ≤ _ := by rw [fullAuto_energy_eq_real_cube]; exact fullAuto_energy_le f hf hδ

section Ternary

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

private theorem norm_fourier_translated_mixed (a : F) {d : F} (hd : d≠0) (ψ : AddChar F ℂ) :
    ‖fourier (fun x => mixedSymbol d (a+x)) ψ‖≤
      2*Real.sqrt (Fintype.card F : ℝ)/(Fintype.card F : ℝ) := by
  simpa only [add_comm a, fourier_translate, norm_mul, ψ.norm_apply, one_mul] using
    (norm_mixedSymbol_fourier_le hd ψ)

omit [DecidableEq F] [CharP F 3] in
private theorem mixed_delta_sq :
    (2*Real.sqrt (Fintype.card F : ℝ)/(Fintype.card F : ℝ))^2=4/(Fintype.card F : ℝ) := by
  have hq : (Fintype.card F : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

/-- Two periodic groups are available even at a shared quadratic
prime in characteristic three, provided the affine roots differ. -/
theorem ternary_shared_two_period_bound
    (π : G →+ F) (hπ : Function.Surjective π)
    (φ₁ : H₁ →+ G) (φ₂ : H₂ →+ G)
    (h₁ : Function.Surjective (π.comp φ₁)) (h₂ : Function.Surjective (π.comp φ₂))
    (w₁ : PeriodicWeight φ₁) (w₂ : PeriodicWeight φ₂) (ξ : AddChar G ℂ)
    (a : F) {d : F} (hd : d≠0) :
    ‖𝔼 x, w₁.value x*(w₂.value x*(ξ x*mixedSymbol d (a+π x)))‖^4≤4/(Fintype.card F : ℝ) :=
  (projected_two_period_fourier_bound π hπ φ₁ φ₂ h₁ h₂ w₁ w₂ ξ _
    (fun _ => norm_mixedSymbol_le_one _ _) (norm_fourier_translated_mixed a hd)).trans_eq mixed_delta_sq

variable [AddCommGroup H₃] [Fintype H₃]

/-- Third period without invoking a degree-eight character bound:
one difference is a two-root mixed symbol, apart from the single
zero direction, and the remaining two use its verified Fourier bound. -/
theorem ternary_single_three_period_bound
    (π : G →+ F) (hπ : Function.Surjective π) (c : F)
    (φ₀ : H₃ →+ G) (φ₁ : H₁ →+ G) (φ₂ : H₂ →+ G)
    (h₀ : Function.Surjective (π.comp φ₀))
    (h₁ : Function.Surjective (π.comp φ₁)) (h₂ : Function.Surjective (π.comp φ₂))
    (w₀ : PeriodicWeight φ₀) (w₁ : PeriodicWeight φ₁) (w₂ : PeriodicWeight φ₂) (ξ : AddChar G ℂ) :
    ‖𝔼 x, w₀.value x*(w₁.value x*(w₂.value x*(ξ x*chiC (c+π x))))‖^8≤
      5/(Fintype.card F : ℝ) := by
  let f (x : G) := chiC (c+π x)
  let g (x : G) := w₁.value x*(w₂.value x*(ξ x*f x))
  have hχ (x : F) : ‖chiC x‖≤1 := by
    rcases quadraticChar_isQuadratic F x with h | h | h <;> simp [chiC,h]
  have hG (a : H₃) :
      ‖𝔼 x, difference (φ₀ a) g x‖^4≤
        (if (π.comp φ₀) a=0 then (1:ℝ) else 0)+4/(Fintype.card F : ℝ) := by
    let u := φ₀ a
    let d := (π.comp φ₀) a
    let W₁ := w₁.differenced u
    let W₂ := w₂.differenced u
    let expr (x : G) := W₁.value x*(W₂.value x*mixedSymbol d (c+π x))
    have he (x : G) : difference u f x=mixedSymbol d (c+π x) := by
      simp only [f,d,u,difference,mixedSymbol,map_add,AddMonoidHom.comp_apply,
        chiC,map_intCast,← add_assoc]
      ring
    have hg : (𝔼 x, difference u g x)=ξ u*𝔼 x, expr x := by
      rw [mul_expect]
      apply expect_congr rfl
      intro x _
      unfold g
      rw [difference_mul,difference_mul,difference_additive_character]
      change W₁.value x*(W₂.value x*(ξ u*difference u f x))=ξ u*expr x
      rw [he]
      unfold expr
      ring
    change ‖𝔼 x, difference u g x‖^4≤(if d=0 then 1 else 0)+_
    rw [hg,norm_mul,ξ.norm_apply,one_mul]
    have hn : 0≤4/(Fintype.card F : ℝ) := by positivity
    by_cases hd : d=0
    · rw [ite_eq_left hd]
      have hNorm (x : G) : ‖expr x‖≤1 := by
        simp only [expr,norm_mul]
        calc
          _ ≤ 1*(1*1) := mul_le_mul (W₁.norm_le_one x)
            (mul_le_mul (W₂.norm_le_one x) (norm_mixedSymbol_le_one _ _) (norm_nonneg _) (by norm_num))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
          _ = _ := by norm_num
      have hExp : ‖𝔼 x, expr x‖≤1 := (RCLike.norm_expect_le (K := ℂ)).trans
        (by simpa only [Fintype.expect_const] using (expect_le_expect
          (s := (univ : Finset G)) (g := fun _ => (1 : ℝ)) (fun x _ => hNorm x)))
      exact (pow_le_one₀ (norm_nonneg _) hExp).trans (by linarith)
    · rw [ite_eq_right hd,zero_add]
      simpa only [expr,AddChar.zero_apply,one_mul] using
        ternary_shared_two_period_bound π hπ φ₁ φ₂ h₁ h₂ W₁ W₂ (0 : AddChar G ℂ) c hd
  have hAvg :
      (𝔼 a : H₃, ((if (π.comp φ₀) a=0 then (1:ℝ) else 0)+4/(Fintype.card F : ℝ))) =
        5/(Fintype.card F : ℝ) := by
    rw [expect_comp_surjective_addHom _ h₀
      (fun b : F => (if b=0 then (1:ℝ) else 0)+4/(Fintype.card F : ℝ)),
      expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card]
    simp [sum_ite_eq',div_eq_mul_inv]
    ring
  calc
    _ = (‖𝔼 x, w₀.value x*g x‖^2)^4 := by rw [← pow_mul]
    _ ≤ (𝔼 a : H₃, ‖𝔼 x, difference (φ₀ a) g x‖)^4 :=
      pow_le_pow_left₀ (sq_nonneg _) (signed_differencing_step φ₀ w₀.value g w₀.norm_le_one w₀.periodic) 4
    _ ≤ 𝔼 a : H₃, ‖𝔼 x, difference (φ₀ a) g x‖^4 :=
      expect_dyadic_power 2 _ (fun _ => norm_nonneg _)
    _ ≤ _ := (expect_le_expect (fun a _ => hG a)).trans_eq hAvg

end Ternary

end

end OddTwin.TernaryResidueDifferencing
