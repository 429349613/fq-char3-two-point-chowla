module

public import OddTwin.Core.SignedFourierProjection
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Weighted Fourier-band localization on a rough row

If a sieve test has no nonzero Fourier frequencies in the difference
set of a band, the test multiplies that band's exact L² energy by its
mean. A nonnegative sieve majorant then yields the corresponding rough
L¹ projection bound. No sieve existence or rank separation is assumed
without an explicit hypothesis.
-/

@[expose] public section

open Finset
open scoped BigOperators NNRat

namespace OddTwin.SignedFourierProjection

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The partial Fourier synthesis of one finite band. -/
def synthesize (S : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) (x : G) : ℂ :=
  ∑ ψ ∈ S, c ψ * ψ x

omit [AddCommGroup G] in
private theorem coe_expect_real (f : G → ℝ) :
    ((𝔼 x, f x : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) :=
  map_expect (algebraMap ℝ ℂ) f univ

private theorem star_apply_unit (ψ : AddChar G ℂ) (x : G) :
    ψ x * (starRingEnd ℂ) (ψ x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ψ.norm_apply, one_pow, Complex.ofReal_one]

/-- A periodic test is orthogonal to a character difference which is
nontrivial along one of its periods. -/
theorem period_cross_eq_zero (a : G) (w : G → ℝ) (ψ χ : AddChar G ℂ)
    (hperiod : ∀ x, w (x+a) = w x) (hchar : ψ a ≠ χ a) :
    (𝔼 x : G, (w x : ℂ) * ψ x * (starRingEnd ℂ) (χ x)) = 0 := by
  let f (x : G) := (w x : ℂ) * ψ x * (starRingEnd ℂ) (χ x)
  let c : ℂ := ψ a * (starRingEnd ℂ) (χ a)
  have hc : c ≠ 1 := by
    intro he
    apply hchar
    calc
      ψ a = c * χ a := by
        dsimp only [c]
        rw [mul_assoc, mul_comm ((starRingEnd ℂ) (χ a)), star_apply_unit, mul_one]
      _ = _ := by rw [he, one_mul]
  have hmove (x : G) : f (x+a) = c * f x := by
    simp only [f, c, hperiod, ψ.map_add_eq_mul, χ.map_add_eq_mul, map_mul]
    ring
  have he : (𝔼 x, f x) = c * (𝔼 x, f x) := by
    calc
      (𝔼 x, f x) = 𝔼 x, f (x+a) :=
        (Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ => rfl).symm
      _ = _ := by simp only [hmove, mul_expect]
  have hzero : (c-1)*(𝔼 x, f x) = 0 := by rw [sub_mul, one_mul, ← he, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc)

/-- The orthogonality of periodic sieve tests is preserved by arbitrary
real coefficients in the sieve expansion. -/
theorem test_sum_cross_eq_zero {J : Type*} (js : Finset J) (coeff : J → ℝ)
    (w : J → G → ℝ) (ψ χ : AddChar G ℂ)
    (hsep : ∀ j ∈ js, ∃ a, (∀ x, w j (x+a) = w j x) ∧ ψ a ≠ χ a) :
    (𝔼 x : G, ((∑ j ∈ js, coeff j*w j x : ℝ) : ℂ)*ψ x*(starRingEnd ℂ) (χ x)) = 0 := by
  calc
    _ = ∑ j ∈ js, (coeff j : ℂ) * (𝔼 x : G, (w j x : ℂ)*ψ x*(starRingEnd ℂ) (χ x)) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, expect_sum_comm, mul_expect,
        mul_assoc]
    _ = _ := by
      apply sum_eq_zero
      intro j hj
      obtain ⟨a,hper,hne⟩ := hsep j hj
      rw [period_cross_eq_zero a (w j) ψ χ hper hne, mul_zero]

/-- Exact factorization of a Fourier band's energy against a test whose
nontrivial off-diagonal correlations with this band vanish. -/
theorem weighted_band_energy (S : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ)
    (w : G → ℝ)
    (hcross : ∀ ψ ∈ S, ∀ χ ∈ S, ψ ≠ χ →
      (𝔼 x : G, (w x : ℂ)*ψ x*(starRingEnd ℂ) (χ x)) = 0) :
    (𝔼 x, w x*‖synthesize S c x‖^2) =
      (𝔼 x, w x) * ∑ ψ ∈ S, ‖c ψ‖^2 := by
  let t (x : G) (ψ χ : AddChar G ℂ) : ℂ := (w x : ℂ)*ψ x*(starRingEnd ℂ) (χ x)
  have hd (ψ : AddChar G ℂ) : (𝔼 x, t x ψ ψ) = 𝔼 x, (w x : ℂ) := by
    apply expect_congr rfl
    intro x _
    dsimp only [t]
    rw [mul_assoc, star_apply_unit, mul_one]
  have hz (x : G) :
      (w x : ℂ)*synthesize S c x*(starRingEnd ℂ) (synthesize S c x) =
        ∑ ψ ∈ S, ∑ χ ∈ S, (c ψ*(starRingEnd ℂ) (c χ))*t x ψ χ := by
    calc
      _ = (∑ ψ ∈ S, (w x : ℂ)*(c ψ*ψ x)) *
            (∑ χ ∈ S, (starRingEnd ℂ) (c χ)*(starRingEnd ℂ) (χ x)) := by
        simp only [synthesize, mul_sum, map_sum, map_mul]
      _ = _ := by
        rw [sum_mul]
        apply sum_congr rfl
        intro ψ _
        rw [mul_sum]
        apply sum_congr rfl
        intro χ _
        unfold t
        ring
  have hc :
      (𝔼 x, (w x : ℂ)*synthesize S c x*(starRingEnd ℂ) (synthesize S c x)) =
        (𝔼 x, (w x : ℂ)) * ∑ ψ ∈ S, c ψ*(starRingEnd ℂ) (c ψ) := by
    calc
      _ = ∑ ψ ∈ S, ∑ χ ∈ S, (c ψ*(starRingEnd ℂ) (c χ))*(𝔼 x, t x ψ χ) := by
        simp only [hz, expect_sum_comm, mul_expect]
      _ = ∑ ψ ∈ S, (c ψ*(starRingEnd ℂ) (c ψ))*(𝔼 x, (w x : ℂ)) := by
        apply sum_congr rfl
        intro ψ hψ
        rw [sum_eq_single_of_mem ψ hψ]
        · rw [hd]
        · intro χ hχ hne
          rw [show (𝔼 x, t x ψ χ) = 0 from hcross ψ hψ χ hχ hne.symm, mul_zero]
      _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro ψ _; ring
  have hsum : ((∑ ψ ∈ S, ‖c ψ‖^2 : ℝ) : ℂ) =
      ∑ ψ ∈ S, c ψ*(starRingEnd ℂ) (c ψ) := by
    simp only [Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [coe_expect_real, Complex.ofReal_mul, coe_expect_real, hsum, ← hc]
  apply expect_congr rfl
  intro x _
  rw [Complex.ofReal_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact synthesis across a disjoint band decomposition covering the
nonzero coefficients. In particular this can be applied to the Fourier
residual after projecting to the refining classes. -/
theorem recovers_from_disjoint_bands {J : Type*} (js : Finset J)
    (S : J → Finset (AddChar G ℂ)) (f : G → ℂ)
    (hdisj : (↑js : Set J).PairwiseDisjoint S)
    (hcover : ∀ ψ ∉ js.biUnion S, fourier f ψ = 0) (x : G) :
    f x = ∑ j ∈ js, synthesize (S j) (fourier f) x := by
  classical
  conv_lhs => rw [← fourier_inversion f x]
  simp only [synthesize]
  have hsub : (∑ ψ ∈ js.biUnion S, fourier f ψ*ψ x) =
      ∑ ψ : AddChar G ℂ, fourier f ψ*ψ x :=
    sum_subset (subset_univ _) fun ψ _ hp => by rw [hcover ψ hp, zero_mul]
  rw [← hsub, sum_biUnion hdisj]

/-- The real indicator used for the rough restriction. -/
def roughMask (R : Finset G) (x : G) : ℝ :=
  (↑R : Set G).indicator (1 : G → ℝ) x

omit [AddCommGroup G] [Fintype G] in
theorem roughMask_nonneg (R : Finset G) (x : G) : 0 ≤ roughMask R x := by
  classical by_cases hx : x ∈ R <;> simp [roughMask, hx]

omit [AddCommGroup G] [Fintype G] in
theorem roughMask_sq (R : Finset G) (x : G) : (roughMask R x)^2 = roughMask R x := by
  classical by_cases hx : x ∈ R <;> simp [roughMask, hx]

omit [AddCommGroup G] in
theorem expect_roughMask (R : Finset G) : (𝔼 x, roughMask R x) = (R.dens : ℝ) :=
  expect_indicator_one R

omit [AddCommGroup G] in
/-- Uniform row expectation with the rough indicator equals conditional
rough expectation multiplied by its exact finite density. -/
theorem expect_roughMask_mul (R : Finset G) (f : G → ℝ) :
    (𝔼 x, roughMask R x*f x) = (R.dens : ℝ) * 𝔼 x ∈ R, f x := by
  classical
  simp only [roughMask, Set.indicator, Pi.one_apply, ite_mul, one_mul, zero_mul, Finset.mem_coe]
  simpa only [NNRat.smul_def] using (Fintype.expect_ite_mem R f)

omit [AddCommGroup G] in
/-- The exact Cauchy--Schwarz transition from sifted energy to sifted L¹. -/
theorem rough_l1_le_sqrt_energy (R : Finset G) (f : G → ℂ) :
    (𝔼 x, roughMask R x * ‖f x‖) ≤
      Real.sqrt ((R.dens : ℝ) * (𝔼 x, roughMask R x * ‖f x‖^2)) := by
  have hpoint (x : G) : roughMask R x * (roughMask R x * ‖f x‖) =
      roughMask R x * ‖f x‖ := by rw [← mul_assoc, ← pow_two, roughMask_sq]
  have hpoint₂ (x : G) : (roughMask R x * ‖f x‖)^2 =
      roughMask R x * ‖f x‖^2 := by rw [mul_pow, roughMask_sq]
  apply Real.le_sqrt_of_sq_le
  simpa only [hpoint, roughMask_sq, hpoint₂, expect_roughMask] using
    expect_mul_sq_le_sq_mul_sq univ (roughMask R) (fun x => roughMask R x * ‖f x‖)

/-- The conditional rough-energy-to-L¹ bridge for all prescribed frequency
bands, with explicit nonnegative upper-sieve tests and exact weighted
orthogonality on each band. -/
theorem rough_deweight_from_sieve_bands {J : Type*} (js : Finset J) (R : Finset G)
    (g gPlus : G → ℂ) (S : J → Finset (AddChar G ℂ)) (c : J → AddChar G ℂ → ℂ)
    (w : J → G → ℝ) (v B : J → ℝ)
    (hdecomp : ∀ x, g x-gPlus x = ∑ j ∈ js, synthesize (S j) (c j) x)
    (hmaj : ∀ j ∈ js, ∀ x, roughMask R x ≤ w j x)
    (hcross : ∀ j ∈ js, ∀ ψ ∈ S j, ∀ χ ∈ S j, ψ ≠ χ →
      (𝔼 x : G, (w j x : ℂ)*ψ x*(starRingEnd ℂ) (χ x)) = 0)
    (hv0 : ∀ j ∈ js, 0 ≤ v j)
    (hv : ∀ j ∈ js, (𝔼 x, w j x) ≤ v j)
    (hB : ∀ j ∈ js, ∑ ψ ∈ S j, ‖c j ψ‖^2 ≤ B j) :
    (𝔼 x, roughMask R x * ‖g x-gPlus x‖) ≤
      ∑ j ∈ js, Real.sqrt ((R.dens : ℝ)*v j*B j) := by
  have hband (j : J) (hj : j ∈ js) :
      (𝔼 x, roughMask R x * ‖synthesize (S j) (c j) x‖^2) ≤ v j*B j := by
    calc
      _ ≤ 𝔼 x, w j x * ‖synthesize (S j) (c j) x‖^2 :=
        expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (hmaj j hj x) (sq_nonneg _)
      _ = (𝔼 x, w j x) * ∑ ψ ∈ S j, ‖c j ψ‖^2 :=
        weighted_band_energy (S j) (c j) (w j) (hcross j hj)
      _ ≤ _ := mul_le_mul (hv j hj) (hB j hj) (sum_nonneg fun _ _ => sq_nonneg _) (hv0 j hj)
  calc
    _ ≤ 𝔼 x, roughMask R x * ∑ j ∈ js, ‖synthesize (S j) (c j) x‖ :=
      expect_le_expect fun x _ => by
        apply mul_le_mul_of_nonneg_left _ (roughMask_nonneg R x)
        rw [hdecomp]
        exact norm_sum_le _ _
    _ = ∑ j ∈ js, 𝔼 x, roughMask R x * ‖synthesize (S j) (c j) x‖ := by
      simp only [mul_sum, expect_sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      refine (rough_l1_le_sqrt_energy R _).trans (Real.sqrt_le_sqrt ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hband j hj) (by positivity)

end

end OddTwin.SignedFourierProjection
