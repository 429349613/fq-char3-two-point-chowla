module

public import OddTwin.Core.DoubleEmptyHankelSpan
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.DegreeLT

import Mathlib.Tactic

/-! Exact linear rank cost of the signed affine Wronskian direction,
before conditioning on the primality of D. -/

@[expose] public section

open scoped Polynomial BigOperators Classical
open Finset Polynomial
open OddTwin.DoubleEmptyHankelSpan

namespace OddTwin.DoubleEmptyHankelFibre

noncomputable section

variable {F : Type*} [Field F]

section AffineFibre

variable {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

/-- A nonempty linear fibre is the translate of its kernel by one
chosen solution. No surjectivity assumption is required. -/
def kernelEquivFibre (A : U →ₗ[F] W) (z : U) :
    A.ker ≃ {x : U // A x = A z} where
  toFun u := ⟨z+u.1, by rw [map_add, LinearMap.mem_ker.mp u.2, add_zero]⟩
  invFun x := ⟨x.1-z, by rw [LinearMap.mem_ker, map_sub, x.2, sub_self]⟩
  left_inv u := Subtype.ext (add_sub_cancel_left z u.1)
  right_inv x := Subtype.ext (add_sub_cancel z x.1)

variable [Fintype F] [Fintype U]

theorem card_fibre_at_solution (A : U →ₗ[F] W) (z : U) :
    Fintype.card {x : U // A x = A z} =
      Fintype.card F ^ (Module.finrank F U - Module.finrank F A.range) := by
  have hd := LinearMap.finrank_range_add_finrank_ker A
  rw [Fintype.card_congr (kernelEquivFibre A z).symm, Module.card_eq_pow_finrank (K := F)]
  congr 1
  omega

/-- Exact splitting of an arbitrary weighted mean under a simultaneous
affine rank condition. This is also the way to insert a prime upper
sieve on the translate of the kernel without changing its normalization. -/
theorem expect_weighted_fibre_at_solution (A : U →ₗ[F] W) (z : U) (g : U → ℝ) :
    (𝔼 x, if A x = A z then g x else 0) =
      (1 / (Fintype.card F : ℝ) ^ Module.finrank F A.range) *
      (𝔼 u : A.ker, g (z+u.1)) := by
  have hd := LinearMap.finrank_range_add_finrank_ker A
  have hs : (∑ x ∈ univ.filter (fun x => A x = A z), g x) =
      ∑ x : {x : U // A x=A z}, g x.1 :=
    sum_subtype (p := fun x => A x=A z) _ (by simp) g
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← sum_filter, hs,
    ← (kernelEquivFibre A z).sum_comp (fun x => g x.1),
    Module.card_eq_pow_finrank (K := F) (V := U),
    Module.card_eq_pow_finrank (K := F) (V := A.ker),
    ← hd, Nat.cast_pow, Nat.cast_pow, pow_add]
  change (∑ u : A.ker, g (z+u.1)) /
    ((Fintype.card F : ℝ)^Module.finrank F A.range * (Fintype.card F : ℝ)^Module.finrank F A.ker) =
      _
  have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Every consistent affine rank condition costs exactly q^(−r). -/
theorem expect_fibre_at_solution (A : U →ₗ[F] W) (z : U) :
    (𝔼 x, if A x = A z then (1 : ℝ) else 0) =
      1 / (Fintype.card F : ℝ) ^ Module.finrank F A.range := by
  simpa using expect_weighted_fibre_at_solution A z (fun _ => 1)

/-- Divide the fibre's prime-weighted mass by the original prime
mass. For an empty affine fibre the numerator is literally zero.
The two input bounds can be supplied by a prime density theorem and
an upper sieve on the affine kernel, respectively. -/
theorem conditioned_weighted_fibre_le (A : U →ₗ[F] W) (y : W) (g : U → ℝ)
    {b C : ℝ} (hb : 0<b) (hg : b ≤ 𝔼 x, g x) (hC : 0≤C)
    (hupper : ∀ z : U, A z=y → (𝔼 u : A.ker, g (z+u.1)) ≤ C) :
    (𝔼 x, if A x=y then g x else 0) / (𝔼 x, g x) ≤
      (1 / (Fintype.card F : ℝ) ^ Module.finrank F A.range) * (C / b) := by
  have hq : 0 ≤ 1 / (Fintype.card F : ℝ)^Module.finrank F A.range := by positivity
  by_cases hs : ∃ z : U, A z=y
  · obtain ⟨z,hz⟩ := hs
    rw [← hz, expect_weighted_fibre_at_solution, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC hb hg |>.trans'
      (div_le_div_of_nonneg_right (hupper z hz) (hb.le.trans hg))) hq
  · have hne (x : U) : A x ≠ y := fun h => hs ⟨x,h⟩
    simpa [hne] using mul_nonneg hq (div_nonneg hC hb.le)

end AffineFibre

/-- Linear map sending the polynomial D′ to all Hankel column tests. -/
def hankelRowMap (w : F[X] →ₗ[F] F) (B : F[X]) (p s c : ℕ) :
    degreeLT F s →ₗ[F] (Fin c → F) :=
  (hankelMatrix w B p s c).transpose.mulVecLin.comp (degreeLTEquiv F s).toLinearMap

theorem hankelRowMap_apply (w : F[X] →ₗ[F] F) (B : F[X]) (p s c : ℕ)
    (D' : degreeLT F s) (v : Fin c) :
    hankelRowMap w B p s c D' v =
      ∑ u : Fin s, (D'.1.coeff u.val) * hankelMatrix w B p s c u v := by
  change ∑ u : Fin s, hankelMatrix w B p s c u v * D'.1.coeff u.val = _
  exact sum_congr rfl fun u _ => mul_comm _ _

theorem hankelRowMap_rank (w : F[X] →ₗ[F] F) (B : F[X]) (p s c : ℕ) :
    Module.finrank F (hankelRowMap w B p s c).range = (hankelMatrix w B p s c).rank := by
  unfold hankelRowMap
  rw [LinearMap.range_comp_of_range_eq_top _ (degreeLTEquiv F s).range, ← Matrix.rank,
    Matrix.rank_transpose]

theorem hankelRowMap_kernel_finrank (w : F[X] →ₗ[F] F) (B : F[X]) (p s c : ℕ) :
    Module.finrank F (hankelRowMap w B p s c).ker = s-(hankelMatrix w B p s c).rank := by
  let _ : FiniteDimensional F (degreeLT F s) := Module.Finite.of_basis (degreeLT.basis F s)
  have hr := LinearMap.finrank_range_add_finrank_ker (hankelRowMap w B p s c)
  rw [hankelRowMap_rank, Module.finrank_eq_card_basis (degreeLT.basis F s), Fintype.card_fin] at hr
  omega

section Source

variable {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- In the literal affine D-chart, the Hankel affine fibre is exactly
the event that the source period annihilates the frequency. -/
theorem source_character_iff_fibre {K : Type*} [Monoid K] (ψ : AddChar F K) (hψ : ψ ≠ 0)
    (w : F[X] →ₗ[F] F) (I Da : F[X])
    {ε : F} (hε : ε ≠ 0) {s c : ℕ} (D' : degreeLT F s) :
    (∀ Y : F[X], Y.degree < c → ψ (w (ε • ((Da+I*D'.1)*I^(p-1)*Y^p))) = 1) ↔
      hankelRowMap w (I^p) p s c D' = fun v : Fin c => -w (Da*I^(p-1)*X^(p*v.val)) := by
  rw [source_affine_character_iff_columns (p := p) ψ hψ w I Da D'.1 hε (Polynomial.mem_degreeLT.mp D'.2),
    funext_iff]
  simp only [hankelRowMap_apply]

/-- For any nonnegative upper bound on the translated-kernel test,
the actual signed Hankel annihilation event under a weighted
D-distribution pays precisely the rank factor. -/
theorem conditioned_source_annihilation_le
    [Fintype F] {K : Type*} [Monoid K] (ψ : AddChar F K) (hψ : ψ ≠ 0)
    (w : F[X] →ₗ[F] F) (I Da : F[X]) {ε : F} (hε : ε ≠ 0)
    {s c : ℕ} [Fintype (degreeLT F s)] (g : degreeLT F s → ℝ)
    {b C : ℝ} (hb : 0<b) (hg : b ≤ 𝔼 D', g D') (hC : 0≤C)
    (hupper : ∀ z : degreeLT F s,
      (∀ Y : F[X], Y.degree<c → ψ (w (ε • ((Da+I*z.1)*I^(p-1)*Y^p))) = 1) →
      (𝔼 u : (hankelRowMap w (I^p) p s c).ker, g (z+u.1)) ≤ C) :
    (𝔼 D', if ∀ Y : F[X], Y.degree<c →
      ψ (w (ε • ((Da+I*D'.1)*I^(p-1)*Y^p))) = 1 then g D' else 0) / (𝔼 D', g D') ≤
      (1 / (Fintype.card F : ℝ)^(hankelMatrix w (I^p) p s c).rank) * (C / b) := by
  simp only [source_character_iff_fibre ψ hψ w I Da hε] at hupper ⊢
  have h := conditioned_weighted_fibre_le (hankelRowMap w (I^p) p s c) _ g hb hg hC hupper
  rw [hankelRowMap_rank] at h
  convert h using 1
  congr 1
  apply expect_congr rfl
  intro x _
  by_cases hx : hankelRowMap w (I^p) p s c x = fun v : Fin c => -w (Da*I^(p-1)*X^(p*v.val))
  · simp [hx]
  · simp [hx]

end Source

end

end OddTwin.DoubleEmptyHankelFibre
