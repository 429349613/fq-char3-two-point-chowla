module

public import OddTwin.Core.FiniteSignedProjection
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-!
# Finite Fourier selection and projection on a signed row

This is the Fourier input to the deweighting step: invariant selections
vanish outside their annihilator; averaging over random period directions
gives their annihilation-probability bound for spectral mass. No
probability estimate for prime directions is assumed without a hypothesis.
-/

@[expose] public section

open Finset
open scoped BigOperators NNRat Classical

namespace OddTwin.SignedFourierProjection

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The normalized Fourier coefficient, with conjugation in the character slot. -/
def fourier (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  𝔼 x, f x * (starRingEnd ℂ) (ψ x)

private theorem conj_expect {H : Type*} [Fintype H] (f : H → ℂ) :
    (starRingEnd ℂ) (𝔼 h, f h) = 𝔼 h, (starRingEnd ℂ) (f h) := by
  simp [Fintype.expect_eq_sum_div_card, map_div₀]

private theorem re_expect {H : Type*} [Fintype H] (f : H → ℂ) :
    (𝔼 h, f h).re = 𝔼 h, (f h).re :=
  map_expect (Complex.reCLM.toLinearMap.restrictScalars ℚ≥0) _ _

private theorem expect_translate {H A : Type*} [AddCommGroup H] [Fintype H]
    [AddCommMonoid A] [Module ℚ≥0 A] (a : H) (f : H → A) :
    (𝔼 x : H, f (x+a)) = 𝔼 x : H, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ => rfl

private theorem unit_mul_conj (u : ℂ) (hu : ‖u‖ = 1) :
    u * (starRingEnd ℂ) u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

theorem fourier_sub (f g : G → ℂ) (ψ : AddChar G ℂ) :
    fourier (fun x => f x-g x) ψ = fourier f ψ - fourier g ψ := by
  simp only [fourier, sub_mul, expect_sub_distrib]

/-- A normalized Fourier coefficient under a translation. -/
theorem fourier_translate (a : G) (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourier (fun x => f (x+a)) ψ = ψ a * fourier f ψ := by
  unfold fourier
  rw [mul_expect]
  calc
    _ = 𝔼 x : G, ψ a * (f (x+a) * (starRingEnd ℂ) (ψ (x+a))) := by
      apply expect_congr rfl
      intro x _
      simp only [ψ.map_add_eq_mul, map_mul]
      have he := unit_mul_conj (ψ a) (ψ.norm_apply a)
      calc
        _ = (f (x+a) * (starRingEnd ℂ) (ψ x)) *
            (ψ a * (starRingEnd ℂ) (ψ a)) := by rw [he, mul_one]
        _ = _ := by ring
    _ = _ := expect_translate a (fun x => ψ a * (f x * (starRingEnd ℂ) (ψ x)))

/-- An invariant function has zero Fourier coefficient at a character
that is nontrivial along one of its periods. -/
theorem fourier_eq_zero_of_period (a : G) (f : G → ℂ) (ψ : AddChar G ℂ)
    (hperiod : ∀ x, f (x+a) = f x) (hn : ψ a ≠ 1) :
    fourier f ψ = 0 := by
  have h := fourier_translate a f ψ
  simp only [hperiod] at h
  have he : (ψ a-1) * fourier f ψ = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)

/-- Uniform projection to cosets of the image of an additive period map. -/
def projectAlong {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 h, f (x+φ h)

omit [Fintype G] in
theorem projectAlong_period {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ G) (f : G → ℂ) (x : G) (a : H) :
    projectAlong φ f (x+φ a) = projectAlong φ f x := by
  unfold projectAlong
  simpa only [map_add, add_left_comm, add_assoc, add_comm] using
    (expect_translate a (fun h => f (x+φ h)))

/-- The coarse projection keeps a Fourier coefficient exactly when its
character annihilates the refining period. -/
theorem fourier_projectAlong {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ G) (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourier (projectAlong φ f) ψ =
      if ∀ h, ψ (φ h) = 1 then fourier f ψ else 0 := by
  classical
  by_cases hp : ∀ h, ψ (φ h) = 1
  · have he : fourier (projectAlong φ f) ψ =
        𝔼 h : H, fourier (fun x => f (x+φ h)) ψ := by
      simp only [fourier, projectAlong, expect_mul]
      exact expect_comm _ _ (fun (x : G) (h : H) => f (x+φ h) * (starRingEnd ℂ) (ψ x))
    rw [ite_eq_left hp, he]
    simp only [fourier_translate, hp, one_mul, Fintype.expect_const]
  · obtain ⟨a,ha⟩ := not_forall.mp hp
    rw [ite_eq_right hp, fourier_eq_zero_of_period (φ a) _ _ (fun x => projectAlong_period φ f x a) ha]

/-- The residual is exactly the complementary Fourier projection. -/
theorem fourier_residual_projectAlong {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ G) (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourier (fun x => f x - projectAlong φ f x) ψ =
      if ∀ h, ψ (φ h) = 1 then 0 else fourier f ψ := by
  rw [fourier_sub, fourier_projectAlong]
  by_cases hp : ∀ h, ψ (φ h) = 1
  · simp only [ite_eq_left hp, sub_self]
  · simp only [ite_eq_right hp, sub_zero]

private theorem char_sub (ψ : AddChar G ℂ) (x y : G) :
    ψ (x-y) = ψ x * (starRingEnd ℂ) (ψ y) := by
  rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_inv, ψ.inv_apply_eq_conj]

/-- Removing the coarse projection cannot increase the energy in any
fixed frequency band. In particular the prime-direction tail bound
passes to the residual before rough-sieve localization. -/
theorem residual_band_energy_le {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ G) (f : G → ℂ) (S : Finset (AddChar G ℂ)) :
    (∑ ψ ∈ S, ‖fourier (fun x => f x-projectAlong φ f x) ψ‖^2) ≤
      ∑ ψ ∈ S, ‖fourier f ψ‖^2 := by
  apply sum_le_sum
  intro ψ _
  rw [fourier_residual_projectAlong]
  by_cases hp : ∀ h, ψ (φ h) = 1
  · simp only [ite_eq_left hp, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · simp only [ite_eq_right hp, le_rfl]

set_option maxHeartbeats 500000 in
/-- Finite Fourier inversion for the exact normalized expectation. -/
theorem fourier_inversion (f : G → ℂ) (x : G) :
    (∑ ψ : AddChar G ℂ, fourier f ψ * ψ x) = f x := by
  classical
  calc
    _ = ∑ ψ : AddChar G ℂ, 𝔼 y, f y * ψ (x-y) := by
      apply sum_congr rfl
      intro ψ _
      rw [fourier, expect_mul]
      apply expect_congr rfl
      intro y _
      rw [char_sub]
      ring
    _ = 𝔼 y, ∑ ψ : AddChar G ℂ, f y * ψ (x-y) :=
      (expect_sum_comm _ _ (fun (y : G) (ψ : AddChar G ℂ) => f y * ψ (x-y))).symm
    _ = 𝔼 y, (if x = y then (Fintype.card G : ℂ) else 0) * f y := by
      apply expect_congr rfl
      intro y _
      rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_comm]
    _ = _ := expect_boole_mul f x

private theorem conj_fourier (f : G → ℂ) (ψ : AddChar G ℂ) :
    (starRingEnd ℂ) (fourier f ψ) = 𝔼 x, (starRingEnd ℂ) (f x) * ψ x := by
  rw [fourier, conj_expect]
  simp only [map_mul, starRingEnd_apply, star_star]

/-- Parseval with no cardinality loss. -/
theorem fourier_parseval (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖fourier f ψ‖^2 = 𝔼 x, ‖f x‖^2 := by
  have he :
      (∑ ψ : AddChar G ℂ, fourier f ψ * (starRingEnd ℂ) (fourier f ψ)) =
        𝔼 x, f x * (starRingEnd ℂ) (f x) := by
    calc
      _ = ∑ ψ : AddChar G ℂ, 𝔼 x, (fourier f ψ * ψ x) * (starRingEnd ℂ) (f x) := by
        simp only [conj_fourier, mul_expect]
        apply sum_congr rfl
        intro ψ _
        apply expect_congr rfl
        intro x _
        ring
      _ = 𝔼 x, ∑ ψ : AddChar G ℂ, (fourier f ψ * ψ x) * (starRingEnd ℂ) (f x) :=
        (expect_sum_comm _ _ (fun x ψ => (fourier f ψ * ψ x) * (starRingEnd ℂ) (f x))).symm
      _ = _ := by
        apply expect_congr rfl
        intro x _
        rw [← sum_mul, fourier_inversion]
  have hr := congrArg Complex.reCLM he
  simp only [map_sum, Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at hr
  simpa only [re_expect, Complex.ofReal_re] using hr

private theorem masked_expect_norm_sq {H : Type*} [Fintype H]
    (m : H → ℝ) (f : H → ℂ) (hm : ∀ h, 0 ≤ m h)
    (hm2 : ∀ h, (m h)^2 = m h) (hf : ∀ h, f h = (m h : ℂ)*f h) :
    ‖𝔼 h, f h‖^2 ≤ (𝔼 h, m h) * (𝔼 h, ‖f h‖^2) := by
  have hnorm : ‖𝔼 h, f h‖ ≤ 𝔼 h, m h * ‖f h‖ := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun h _ => ?_)
    conv_lhs => rw [hf h]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm h)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  simpa only [hm2] using expect_mul_sq_le_sq_mul_sq univ m (fun h => ‖f h‖)

/-- Parseval bound for the spectral mass on frequencies with rare
annihilation under the family of period maps. -/
theorem period_average_fourier_tail {J : Type*} [Fintype J]
    {H : J → Type*} [∀ j, AddCommGroup (H j)]
    (φ : ∀ j, H j →+ G) (g : J → G → ℂ) (hg : ∀ j x, ‖g j x‖ ≤ 1)
    (hper : ∀ j x (h : H j), g j (x + φ j h) = g j x) (S : Finset (AddChar G ℂ))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hann : ∀ ψ ∈ S, (𝔼 j, (if ∀ h, ψ (φ j h) = 1 then (1 : ℝ) else 0)) ≤ ε) :
    (∑ ψ ∈ S, ‖fourier (fun x => 𝔼 j, g j x) ψ‖^2) ≤ ε := by
  classical
  have henergy (ψ : AddChar G ℂ) (hψ : ψ ∈ S) :
      ‖fourier (fun x => 𝔼 j, g j x) ψ‖^2 ≤ ε * (𝔼 j, ‖fourier (g j) ψ‖^2) := by
    let m (j : J) : ℝ := if ∀ h, ψ (φ j h) = 1 then 1 else 0
    have hm (j) : 0 ≤ m j := by unfold m; split <;> norm_num
    have hm2 (j) : (m j)^2 = m j := by unfold m; split <;> norm_num
    have he (j) : fourier (g j) ψ = (m j : ℂ)*fourier (g j) ψ := by
      unfold m
      split
      · simp
      · next h =>
        obtain ⟨a,ha⟩ := not_forall.mp h
        rw [fourier_eq_zero_of_period (φ j a) _ _ (fun x => hper j x a) ha, mul_zero]
    have hswap : fourier (fun x => 𝔼 j, g j x) ψ = 𝔼 j, fourier (g j) ψ := by
      simp only [fourier, expect_mul]
      exact expect_comm _ _ (fun x j => g j x * (starRingEnd ℂ) (ψ x))
    rw [hswap]
    exact (masked_expect_norm_sq m (fun j => fourier (g j) ψ) hm hm2 he).trans
      (mul_le_mul_of_nonneg_right (hann _ hψ) (expect_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ ψ ∈ S, ε * (𝔼 j, ‖fourier (g j) ψ‖^2) := sum_le_sum henergy
    _ = ε * (𝔼 j, ∑ ψ ∈ S, ‖fourier (g j) ψ‖^2) := by
      rw [← mul_sum, ← expect_sum_comm]
    _ ≤ ε * 𝔼 j, (𝔼 x, ‖g j x‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hε
      apply expect_le_expect
      intro j _
      rw [← fourier_parseval]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
    _ ≤ ε := by
      apply mul_le_of_le_one_right hε
      calc
        _ ≤ 𝔼 j : J, (1 : ℝ) := expect_le_expect fun j _ =>
          expect_le univ_nonempty fun x _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg j x) 2
        _ ≤ _ := by
          cases isEmpty_or_nonempty J with
          | inl h => simp [Finset.univ_eq_empty]
          | inr h => simp

end

end OddTwin.SignedFourierProjection
