module

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Field.Defs
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/- The second moment below is extracted from the Apache-licensed
   CslibFrontier KloostermanMomentsAndSalie module by Samuel Schlesinger.
   The correlation interface and all its subsequent lemmas are new. -/
@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanMobiusCorrelation
noncomputable section
universe u
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
/-- Kloosterman sum `K(a, b; ψ) = ∑ x : Fˣ, ψ (a * x + b * x⁻¹)` over any finite field `F`. -/
def kloostermanSum (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ x : Fˣ, ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))

theorem sum_norm_sq_kloostermanSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (b : F) :
    (∑ a : F, ‖kloostermanSum ψ a b‖ ^ 2) = (Fintype.card F : ℝ) ^ 2 - Fintype.card F := by
  classical
  let q := Fintype.card F
  have hC : (∑ a : F, ((‖kloostermanSum ψ a b‖ ^ 2 : ℝ) : ℂ)) =
      (q : ℂ) ^ 2 - (q : ℂ) := by
    have hterm : ∀ a : F,
        ((‖kloostermanSum ψ a b‖ ^ 2 : ℝ) : ℂ) =
          kloostermanSum ψ a b * star (kloostermanSum ψ a b) := by
      intro a
      change _ = kloostermanSum ψ a b * (starRingEnd ℂ) (kloostermanSum ψ a b)
      rw [Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hterm]
    dsimp only [kloostermanSum]
    simp_rw [star_sum, sum_mul, mul_sum]
    rw [sum_comm]
    have hswap2 :
        (∑ x : Fˣ, ∑ a : F, ∑ y : Fˣ,
            ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F)) *
              star (ψ (a * (y : F) + b * ((y⁻¹ : Fˣ) : F)))) =
          ∑ x : Fˣ, ∑ y : Fˣ,
            ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
              ∑ a : F, ψ (a * ((x : F) - (y : F))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← ψ.map_add_eq_mul,
        ← ψ.map_add_eq_mul]
      congr 1
      ring
    rw [hswap2]
    simp_rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite,
      Nat.cast_zero, sub_eq_zero, Units.ext_iff.symm]
    have hdiag : ∀ x : Fˣ,
        (∑ y : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
            if x = y then (Fintype.card F : ℂ) else 0) = (q : ℂ) := by
      intro x
      rw [sum_eq_single x]
      · simp [q, ψ.map_zero_eq_one]
      · intro y _ hyx
        rw [ite_eq_right hyx.symm, mul_zero]
      · intro hnot
        exact absurd (mem_univ x) hnot
    simp_rw [hdiag]
    rw [sum_const, card_univ, Fintype.card_units, nsmul_eq_mul]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    dsimp only [q]
    push_cast [hq1]
    ring
  rw [← Complex.ofReal_sum] at hC
  have hcast_rhs : (q : ℂ) ^ 2 - (q : ℂ) = (((q : ℝ) ^ 2 - (q : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact Complex.ofReal_injective (hC.trans hcast_rhs)

/-- The actual inner sum in the prime-pair argument, with ordinary unnormalized Kl₂ factors. -/
def correlation (ψ : AddChar F ℂ) (a b k : F) : ℂ :=
  ∑ x ∈ (univ : Finset F).filter (fun x => x ≠ 0 ∧ k * x + a ≠ 0),
    kloostermanSum ψ 1 x * kloostermanSum ψ 1 (b * x / (k * x + a))

omit [Fintype F] [DecidableEq F] in
theorem fractional_inj {a b k x y : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : k * x + a ≠ 0) (hy : k * y + a ≠ 0)
    (h : b * x / (k * x + a) = b * y / (k * y + a)) : x = y := by
  have h' := (div_eq_div_iff hx hy).mp h
  have hz : (b * a) * (x - y) = 0 := by linear_combination h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hb ha))

/-- Cauchy–Schwarz bound uniform in the nondegenerate Möbius parameters. -/
theorem norm_correlation_le_secondMoment
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {a b k : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖correlation ψ a b k‖ ≤ (Fintype.card F : ℝ)^2 - Fintype.card F := by
  let D : Finset F := univ.filter (fun x : F => x ≠ 0 ∧ k * x + a ≠ 0)
  let M : F → F := fun x => b * x / (k * x + a)
  let K : F → ℝ := fun x => ‖kloostermanSum ψ 1 x‖
  have hl (x : F) : 0 ≤ K x := norm_nonneg _
  have hfull (x : F) : kloostermanSum ψ 1 x = kloostermanSum ψ x 1 := by
    dsimp only [kloostermanSum]
    refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ (fun u => ?_)
    simp only [Equiv.inv_apply, inv_inv, one_mul]
    rw [add_comm]
  have hm : (∑ x : F, K x ^ 2) = (Fintype.card F : ℝ)^2 - Fintype.card F := by
    simp only [K, hfull]
    exact sum_norm_sq_kloostermanSum hψ 1
  have h₁ : (∑ x ∈ D, K x ^ 2) ≤ ∑ x : F, K x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  have h₂ : (∑ x ∈ D, K (M x) ^ 2) ≤ ∑ x : F, K x ^ 2 := by
    have hM : ∀ x ∈ D, ∀ y ∈ D, M x = M y → x = y := by
      intro x hx y hy
      exact fractional_inj ha hb (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2
    rw [← sum_image (f := fun x => K x ^ 2) hM]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  calc
    ‖correlation ψ a b k‖ ≤ ∑ x ∈ D, K x * K (M x) := by
      simpa only [correlation, D, M, K, norm_mul] using
        norm_sum_le D (fun x => kloostermanSum ψ 1 x * kloostermanSum ψ 1 (M x))
    _ ≤ Real.sqrt (∑ x ∈ D, K x ^ 2) * Real.sqrt (∑ x ∈ D, K (M x) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt D K (K ∘ M)
    _ ≤ Real.sqrt (∑ x : F, K x ^ 2) * Real.sqrt (∑ x : F, K x ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _), hm]

/-- An unconditional slice of the actual target, no sheaf inputs: q ≤ 64. -/
theorem norm_correlation_le_eight_smallField
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {a b k : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : Fintype.card F ≤ 64) :
    ‖correlation ψ a b k‖ ≤ 8 * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F) := by
  let q := (Fintype.card F : ℝ)
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hq64 : q ≤ 64 := by
    dsimp [q]
    exact_mod_cast hq
  have hsq : q ≤ 8 * Real.sqrt q := by
    calc
      q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0).symm
      _ ≤ 8 * Real.sqrt q := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact (Real.sqrt_le_sqrt hq64).trans (by norm_num)
  exact (norm_correlation_le_secondMoment ψ hψ ha hb).trans (by
    change q ^ 2 - q ≤ 8 * q * Real.sqrt q
    calc
      _ ≤ q ^ 2 := sub_le_self _ hq0
      _ = q * q := pow_two _
      _ ≤ (8 * Real.sqrt q) * q := mul_le_mul_of_nonneg_right hsq hq0
      _ = _ := by ring)
/-- We use the first argument for the parameter, equivalent to the second one. -/
def K₂ (ψ : AddChar F ℂ) (s : F) : ℂ := kloostermanSum ψ s 1

theorem K₂_eq (ψ : AddChar F ℂ) (s : F) : K₂ ψ s = kloostermanSum ψ 1 s := by
  dsimp only [K₂, kloostermanSum]
  refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun x => ?_
  simp only [Equiv.inv_apply, inv_inv]
  rw [add_comm]

private theorem sum_units_sub_zero (g : F → ℂ) :
    (∑ u : Fˣ, g (u : F)) = (∑ x : F, g x) - g 0 := by
  have hsub : (univ.image fun u : Fˣ => (u : F)) = univ.erase (0 : F) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u, hu⟩ => ⟨hu ▸ u.ne_zero, trivial⟩,
      fun ⟨hx, _⟩ => ⟨Units.mk0 x hx, rfl⟩⟩
  rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hsub,
    sum_erase_eq_sub (mem_univ (0 : F))]

private theorem orthog (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (d : F) :
    (∑ y : F, ψ (d*y)) = if d = 0 then (Fintype.card F : ℂ) else 0 := by
  rw [show (∑ y : F, ψ (d*y)) = ∑ y : F, ψ (y*d) by simp_rw [mul_comm d]]
  simpa only [AddChar.mulShift_apply, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift d (AddChar.IsPrimitive.of_ne_one hp)

theorem K₂_zero (ψ : AddChar F ℂ) (hp : ψ ≠ 1) : K₂ ψ (0:F) = -1 := by
  rw [K₂_eq]
  simp only [kloostermanSum, zero_mul, one_mul, add_zero]
  rw [sum_units_sub_zero, ψ.map_zero_eq_one]
  have hh : (∑ x : F, ψ x) = 0 := by simpa using orthog ψ hp (1:F)
  rw [hh, zero_sub]

theorem sum_K₂ (ψ : AddChar F ℂ) (hp : ψ ≠ 1) : ∑ a : F, K₂ ψ a = 0 := by
  dsimp only [K₂, kloostermanSum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  simp_rw [ψ.map_add_eq_mul, ← sum_mul]
  have hz : (∑ a : F, ψ (a*(x:F))) = 0 := by
    simpa [mul_comm, x.ne_zero] using orthog ψ hp (x:F)
  rw [hz, zero_mul]

/-- Grouped form of the rank-three Kloosterman sum; the product variable is s. -/
def K₃ (ψ : AddChar F ℂ) (z : F) : ℂ :=
  ∑ s : Fˣ, K₂ ψ (s : F) * ψ (z / (s : F))

theorem K₃_eq_raw (ψ : AddChar F ℂ) (z : F) :
    K₃ ψ z = ∑ x : Fˣ, ∑ y : Fˣ,
      ψ ((x : F) + (y : F) + z / ((x : F)*(y : F))) := by
  simp_rw [K₃, K₂_eq, kloostermanSum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => ?_
  simp only [Equiv.coe_mulLeft, Units.val_mul, Units.val_inv_eq_inv_val, one_mul,
    ← ψ.map_add_eq_mul]
  congr 1
  field_simp [x.ne_zero, y.ne_zero]

theorem K₃_zero (ψ : AddChar F ℂ) (hp : ψ ≠ 1) : K₃ ψ (0:F) = 1 := by
  simp only [K₃, zero_div, ψ.map_zero_eq_one, mul_one]
  rw [sum_units_sub_zero, sum_K₂ ψ hp, K₂_zero ψ hp]
  norm_num

/-- Local transform for a single Kl₃ factor. -/
def S₂ (ψ : AddChar F ℂ) (a k : F) : ℂ :=
  ∑ y : F, ψ (k*y) * K₃ ψ (a*y)

/-- Exact local transform from additive orthogonality, not Weil's inequality. -/
theorem S₂_eq (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (a k : F) :
    S₂ ψ a k = ∑ s : Fˣ, K₂ ψ (s:F) *
      (if k + a / (s:F) = 0 then (Fintype.card F : ℂ) else 0) := by
  simp only [S₂, K₃, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← orthog ψ hp (k + a/(s:F)), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, ← ψ.map_add_eq_mul]
  congr 2
  ring

theorem S₂_zero_nonzero_slope (ψ : AddChar F ℂ) (hp : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    S₂ ψ a 0 = 0 := by
  rw [S₂_eq ψ hp]
  exact sum_eq_zero fun s _ => by
    simp [div_ne_zero ha s.ne_zero]

theorem S₂_zero_zero_slope (ψ : AddChar F ℂ) (hp : ψ ≠ 1) :
    S₂ ψ (0:F) 0 = (Fintype.card F : ℂ) := by
  simp [S₂, K₃_zero ψ hp, ψ.map_zero_eq_one]

theorem S₂_nonzero_frequency (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {a k : F} (ha : a ≠ 0) (hk : k ≠ 0) :
    S₂ ψ a k = (Fintype.card F : ℂ) * K₂ ψ (-a/k) := by
  rw [S₂_eq ψ hp]
  let s₀ : Fˣ := Units.mk0 (-a/k) (div_ne_zero (neg_ne_zero.mpr ha) hk)
  have he (s : Fˣ) : k + a/(s:F) = 0 ↔ s = s₀ := by
    rw [Units.ext_iff]
    change _ ↔ (s:F) = -a/k
    constructor
    · intro h
      apply (eq_div_iff hk).2
      have h' : k*(s:F)+a = 0 := by
        rw [add_div' a k (s:F) s.ne_zero, div_eq_zero_iff] at h
        exact h.resolve_right s.ne_zero
      linear_combination h'
    · intro h
      rw [add_div' a k (s:F) s.ne_zero]
      apply div_eq_zero_iff.mpr
      left
      have h' := (eq_div_iff hk).mp h
      linear_combination h'
  simp only [he]
  rw [sum_eq_single s₀]
  · simp [s₀, mul_comm]
  · intro x _ hx
    simp [hx]
  · intro hm
    exact (hm (mem_univ _)).elim

/-- Local transform for two completed rank-three factors. -/
def S₁ (ψ : AddChar F ℂ) (a b k : F) : ℂ :=
  ∑ y : F, ψ (k*y) * (K₃ ψ (a*y)*K₃ ψ (-(b*y)))

/-- Exact orthogonality formula for the completed local product, including its zero frequency. -/
theorem S₁_eq (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (a b k : F) :
    S₁ ψ a b k = ∑ s : Fˣ, ∑ t : Fˣ, (K₂ ψ (s:F) * K₂ ψ (t:F)) *
      (if k + a/(s:F) - b/(t:F) = 0 then (Fintype.card F : ℂ) else 0) := by
  have horder : S₁ ψ a b k = ∑ y : F, ∑ s : Fˣ, ∑ t : Fˣ, ψ (k*y) *
      ((K₂ ψ (s:F) * ψ (a*y/(s:F))) * (K₂ ψ (t:F) * ψ (-(b*y)/(t:F)))) := by
    simp only [S₁, K₃]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    simp_rw [mul_sum]
  rw [horder, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← orthog ψ hp (k + a/(s:F) - b/(t:F)), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = (K₂ ψ (s:F) * K₂ ψ (t:F)) *
        (ψ (k*y) * ψ (a*y/(s:F)) * ψ (-(b*y)/(t:F))) := by ring
    _ = _ := by
      rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
      congr 2
      ring


theorem S₁_zero_second_slope (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {a k : F} (ha : a ≠ 0) (hk : k ≠ 0) :
    S₁ ψ a 0 k = (Fintype.card F : ℂ) * K₂ ψ (-a/k) := by
  simpa [S₁, S₂, K₃_zero ψ hp] using S₂_nonzero_frequency ψ hp ha hk

/-- Blindly substituting zero for β in the claimed Möbius expression drops an exact q. -/
theorem zero_second_slope_correlation (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {a k : F} (ha : a ≠ 0) (hk : k ≠ 0) :
    correlation ψ a 0 k = K₂ ψ (-a/k) - 1 := by
  have hpole : (-a/k : F) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hk
  have hmem : (-a/k : F) ∈ univ.erase 0 := mem_erase.mpr ⟨hpole, mem_univ _⟩
  have hK : ∑ s ∈ (univ : Finset F).erase 0, K₂ ψ s = 1 := by
    rw [sum_erase_eq_sub (mem_univ (0:F)), sum_K₂ ψ hp, K₂_zero ψ hp]
    norm_num
  have hf : (univ : Finset F).filter (fun s => s ≠ 0 ∧ k*s+a ≠ 0) =
      (univ.erase 0).erase (-a/k) := by
    ext s
    simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
    have he : k*s+a = 0 ↔ s = -a/k := by
      rw [eq_div_iff hk]
      constructor <;> intro h <;> linear_combination h
    simp [he, and_comm]
  simp only [correlation, hf, zero_mul, zero_div, ← K₂_eq, K₂_zero ψ hp,
    mul_neg, mul_one, sum_neg_distrib]
  rw [sum_erase_eq_sub hmem, hK]
  ring

/-- Formal Euler-characteristic arithmetic for the rank-four tensor product:
the open curve has constant Euler characteristic -1, and the sum of its Swan conductors is 4.
With degrees 0 and 2 vanishing, any dimension satisfying the GOS identity is 8. -/
theorem dimHcOne_of_gos
    (d₀ d₁ d₂ : ℕ) (hz₀ : d₀ = 0) (hz₂ : d₂ = 0)
    (hgos : (d₀ : ℤ) - d₁ + d₂ = 4 * (2 - 3) - (0 + 2 + 2)) : d₁ = 8 := by
  omega

/-- A weight-0 coefficient sheaf contributes weight at most 1 in H_c¹.
Here the Tate twist has already been applied in the geometric computation. Undoing it
introduces a factor of q; this theorem accounts for that factor explicitly. -/
theorem norm_le_eight_of_tate_trace
    (q : ℕ) {d : ℕ} (hd : d ≤ 8) (eig : Fin d → ℂ) (C : ℂ)
    (hwt : ∀ i, ‖eig i‖ ≤ Real.sqrt q)
    (htrace : C = -((q : ℂ) * ∑ i, eig i)) :
    ‖C‖ ≤ 8 * (q : ℝ) * Real.sqrt q := by
  rw [htrace, norm_neg, norm_mul, Complex.norm_natCast]
  have hs : ‖∑ i, eig i‖ ≤ (d : ℝ) * Real.sqrt q := by
    calc
      _ ≤ ∑ i, ‖eig i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, Real.sqrt q := Finset.sum_le_sum fun i _ => hwt i
      _ = _ := by simp [nsmul_eq_mul]
  have hd' : (d : ℝ) ≤ 8 := by exact_mod_cast hd
  calc
    _ ≤ (q : ℝ) * ((d : ℝ) * Real.sqrt q) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ ≤ (q : ℝ) * (8 * Real.sqrt q) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd' (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm (q : ℝ) 8]

/-- Exact terminal certificate: GOS, endpoint vanishing, compact-support trace comparison, and
the (twisted) degree-one root bound are separate mathematical inputs. This theorem makes clear
which facts must be constructed upstream and does not assert that they hold for arbitrary sums. -/
theorem norm_le_eight_of_gos_and_tate_trace
    (q d₀ d₁ d₂ : ℕ) (hz₀ : d₀ = 0) (hz₂ : d₂ = 0)
    (hgos : (d₀ : ℤ) - d₁ + d₂ = 4 * (2 - 3) - (0 + 2 + 2))
    (eig : Fin d₁ → ℂ) (C : ℂ) (hwt : ∀ i, ‖eig i‖ ≤ Real.sqrt q)
    (htrace : C = -((q : ℂ) * ∑ i, eig i)) :
    ‖C‖ ≤ 8 * (q : ℝ) * Real.sqrt q := by
  exact norm_le_eight_of_tate_trace q (dimHcOne_of_gos d₀ d₁ d₂ hz₀ hz₂ hgos).le eig C hwt htrace

/-- Algebraic Möbius collapse for the literal completed product at a nonzero β.
No nonzero assumption on α is needed for this equality. -/
theorem S₁_eq_card_mul_correlation (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    {a b k : F} (hb : b ≠ 0) :
    S₁ ψ a b k = (Fintype.card F : ℂ) * correlation ψ a b k := by
  rw [S₁_eq ψ hp]
  have hinner (s : Fˣ) :
      (∑ t : Fˣ, (K₂ ψ (s:F) * K₂ ψ (t:F)) *
        (if k + a/(s:F) - b/(t:F) = 0 then (Fintype.card F : ℂ) else 0)) =
        if k * (s:F) + a = 0 then 0 else
          (Fintype.card F : ℂ) * (K₂ ψ (s:F) * K₂ ψ (b*(s:F)/(k*(s:F)+a))) := by
    have hiff (t : Fˣ) :
        k + a/(s:F) - b/(t:F) = 0 ↔ (k*(s:F)+a)*(t:F) = b*(s:F) := by
      rw [sub_eq_zero, add_div' a k (s:F) s.ne_zero, div_eq_div_iff s.ne_zero t.ne_zero]
    by_cases hd : k*(s:F)+a = 0
    · simp only [hd, ite_eq_left, hiff, zero_mul]
      exact sum_eq_zero fun t _ => by
        simp [Ne.symm (mul_ne_zero hb s.ne_zero)]
    · let t₀ : Fˣ := Units.mk0 (b*(s:F)/(k*(s:F)+a))
          (div_ne_zero (mul_ne_zero hb s.ne_zero) hd)
      have ht (t : Fˣ) : (k*(s:F)+a)*(t:F) = b*(s:F) ↔ t = t₀ := by
        rw [Units.ext_iff]
        change _ ↔ (t:F) = b*(s:F)/(k*(s:F)+a)
        rw [eq_div_iff hd, mul_comm (k*(s:F)+a)]
      simp only [hiff, ht, ite_eq_right hd]
      rw [sum_eq_single t₀]
      · simp [t₀, mul_comm]
      · intro x _ hx
        simp [hx]
      · intro hm
        exact (hm (mem_univ _)).elim
  simp_rw [hinner]
  rw [correlation, sum_filter, mul_sum]
  have he : (∑ s : Fˣ, if k*(s:F)+a = 0 then 0 else
        (Fintype.card F : ℂ) * (K₂ ψ (s:F) * K₂ ψ (b*(s:F)/(k*(s:F)+a)))) =
      (∑ s : F, if k*s+a = 0 then 0 else
        (Fintype.card F : ℂ) * (K₂ ψ s * K₂ ψ (b*s/(k*s+a)))) -
      (if k*(0:F)+a = 0 then 0 else
        (Fintype.card F : ℂ) * (K₂ ψ 0 * K₂ ψ (b*0/(k*0+a)))) := by
    exact sum_units_sub_zero (fun s : F => if k*s+a = 0 then 0 else
      (Fintype.card F : ℂ) * (K₂ ψ s * K₂ ψ (b*s/(k*s+a))))
  rw [he]
  rw [← sum_erase_eq_sub (mem_univ (0:F))]
  have hD : (univ : Finset F).erase 0 = univ.filter (fun s : F => s ≠ 0) := by
    ext s
    simp
  rw [hD, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  simp only [K₂_eq]
  by_cases hs : s = 0 <;> by_cases hd : k*s+a = 0 <;> simp [hs, hd]

/-- Manuscript's q^(5/2) bound on the single local prime factor once the actual
Möbius correlation bound has been supplied; retains the explicit β hypothesis. -/
theorem norm_S₁_le_of_correlation
    (ψ : AddChar F ℂ) (hp : ψ ≠ 1) {a b k : F} (hb : b ≠ 0)
    (h : ‖correlation ψ a b k‖ ≤
      8*(Fintype.card F : ℝ)*Real.sqrt (Fintype.card F)) :
    ‖S₁ ψ a b k‖ ≤ 8*(Fintype.card F : ℝ)^2*Real.sqrt (Fintype.card F) := by
  rw [S₁_eq_card_mul_correlation ψ hp hb, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card F : ℝ) * (8*(Fintype.card F : ℝ)*Real.sqrt (Fintype.card F)) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by ring

end
end OddTwin.KloostermanMobiusCorrelation

#print axioms OddTwin.KloostermanMobiusCorrelation.norm_correlation_le_eight_smallField

#print axioms OddTwin.KloostermanMobiusCorrelation.K₃_eq_raw
#print axioms OddTwin.KloostermanMobiusCorrelation.S₂_zero_nonzero_slope
#print axioms OddTwin.KloostermanMobiusCorrelation.S₂_zero_zero_slope
#print axioms OddTwin.KloostermanMobiusCorrelation.S₁_zero_second_slope
#print axioms OddTwin.KloostermanMobiusCorrelation.zero_second_slope_correlation
#print axioms OddTwin.KloostermanMobiusCorrelation.norm_le_eight_of_gos_and_tate_trace

#print axioms OddTwin.KloostermanMobiusCorrelation.S₁_eq

#print axioms OddTwin.KloostermanMobiusCorrelation.S₁_eq_card_mul_correlation
#print axioms OddTwin.KloostermanMobiusCorrelation.norm_S₁_le_of_correlation
