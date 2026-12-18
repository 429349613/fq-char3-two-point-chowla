module

public import OddTwin.Core.CartierTwoPoleRadiusSmallFields
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

/-!
# Exact discriminant and convolution bounds for the two-pole trace

The change of variable u = 2 alpha x - y identifies the true nonzero
argument fiber at y with the roots of u² = y² + 4 alpha beta. The
centered integer fiber vector is therefore computable. Fourier
multiplication is exact: the square of the trace is the Fourier
coefficient of the cyclic self-convolution. A constant shift of that
convolution leaves every nontrivial Fourier coefficient unchanged.
The two finite integer certificates use kernel reduction only.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients
open OddTwin.CartierTwoPoleRadius OddTwin.CartierKloostermanFiberBounds

namespace OddTwin.CartierKloostermanDiscriminant

section Computable

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

def discriminantRootCount (s y : R) : ℕ :=
  ((Finset.univ : Finset R).filter (fun u => u*u=y*y+4*s)).card

def discriminantWeight (s y : R) : ℤ :=
  (discriminantRootCount s y : ℤ)-1

def cyclicIntConvolution (b c : R → ℤ) (y : R) : ℤ :=
  ∑ t : R, b t*c (y-t)

def discriminantSquareL1 (s : R) (shift : ℤ) : ℕ :=
  ∑ y : R, (cyclicIntConvolution (discriminantWeight s) (discriminantWeight s) y-shift).natAbs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem discriminantSquareL1_eleven :
    ∀ s : ZMod 11, s≠0 → discriminantSquareL1 s 0≤41 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem discriminantSquareL1_thirteen :
    ∀ s : ZMod 13, s≠0 → discriminantSquareL1 s 1≤52 := by decide +kernel

end Computable

open scoped Classical

section Actual

noncomputable section

variable {F : Type*} [Field F]

theorem kloostermanArgument_discriminant_iff
    {α : F} (hα : α≠0) (h₂ : (2:F)≠0) (β y : F) (x : Nonzero F) :
    kloostermanArgument α β x.1=y ↔
      (2*α*x.1-y)*(2*α*x.1-y)=y*y+4*(α*β) := by
  have h₄ : (4:F)≠0 := by
    rw [show (4:F)=2*2 by norm_num]
    exact mul_ne_zero h₂ h₂
  have hp : (kloostermanArgument α β x.1-y)*x.1=α*x.1*x.1-y*x.1-β := by
    rw [kloostermanArgument,sub_mul,sub_mul,div_mul_cancel₀ _ x.2]
    ring
  have hd : (2*α*x.1-y)*(2*α*x.1-y)-(y*y+4*(α*β))=
      (4*α)*((kloostermanArgument α β x.1-y)*x.1) := by rw [hp]; ring
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [hd,h,sub_self,zero_mul,mul_zero]
  · intro h
    have he := sub_eq_zero.mpr h
    rw [hd,mul_eq_zero,or_iff_right (mul_ne_zero h₄ hα),mul_eq_zero,or_iff_left x.2] at he
    exact sub_eq_zero.mp he

variable [Fintype F] [DecidableEq F]

/-- Exact finite fiber count at the actual rational argument; the
quadratic change of variable does not add any missing zero row. -/
theorem kloostermanMultiplicity_eq_discriminantRootCount
    {α β : F} (hα : α≠0) (hβ : β≠0) (h₂ : (2:F)≠0) (y : F) :
    kloostermanMultiplicity α β y=discriminantRootCount (α*β) y := by
  let S := (Finset.univ : Finset (Nonzero F)).filter (fun x => kloostermanArgument α β x.1=y)
  let T := (Finset.univ : Finset F).filter (fun u => u*u=y*y+4*(α*β))
  have hS : kloostermanMultiplicity α β y=S.card := by
    unfold kloostermanMultiplicity
    congr 1
    ext x
    simp [S]
  change kloostermanMultiplicity α β y=T.card
  rw [hS]
  have hDen : (2:F)*α≠0 := mul_ne_zero h₂ hα
  have h₄ : (4:F)≠0 := by
    rw [show (4:F)=2*2 by norm_num]
    exact mul_ne_zero h₂ h₂
  refine Finset.card_bij (fun x _ => 2*α*x.1-y) ?_ ?_ ?_
  · intro x hx
    have he := (kloostermanArgument_discriminant_iff hα h₂ β y x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  · intro x _ u _ h
    apply Subtype.ext
    exact mul_left_cancel₀ hDen (by linear_combination h)
  · intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    let x := (u+y)/(2*α)
    have hux : 2*α*x-y=u := by
      rw [show x=(u+y)/(2*α) from rfl,mul_div_cancel₀ _ hDen,add_sub_cancel_right]
    have hx : x≠0 := by
      intro hz
      have he : u=-y := by simpa [hz] using hux.symm
      rw [he,neg_mul_neg] at hu'
      exact (mul_ne_zero h₄ (mul_ne_zero hα hβ)) (by linear_combination -hu')
    let xx : Nonzero F := ⟨x,hx⟩
    refine ⟨xx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hux⟩
    apply (kloostermanArgument_discriminant_iff hα h₂ β y xx).mpr
    change (2*α*x-y)*(2*α*x-y)=y*y+4*(α*β)
    rwa [hux]

omit [DecidableEq F] in
theorem sum_addChar_eq_zero (φ : AddChar F ℂ) (hφ : φ≠1) :
    (∑ y : F, φ y)=0 := by
  simpa only [one_mul,ite_eq_right (one_ne_zero : (1:F)≠0)] using sum_addChar_mul φ hφ (1:F)

omit [DecidableEq F] in
theorem kloostermanSum_eq_centered_complex_fiber_sum (φ : AddChar F ℂ) (hφ : φ≠1)
    (α β : F) :
    kloostermanSum φ α β=∑ y : F, ((kloostermanMultiplicity α β y : ℂ)-1)*φ y := by
  let g (x : Nonzero F) := kloostermanArgument α β x.1
  have hf := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Nonzero F))) (t := (Finset.univ : Finset F)) (g := g)
    (fun _ _ => Finset.mem_univ _) φ
  simp only [Finset.sum_const,nsmul_eq_mul] at hf
  change (∑ y : F, (kloostermanMultiplicity α β y : ℂ)*φ y) = kloostermanSum φ α β at hf
  rw [← hf]
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,sum_addChar_eq_zero φ hφ,sub_zero]

/-- The true complex Fourier coefficient, without first passing
to the real part, is the centered discriminant sum. -/
theorem kloostermanSum_eq_discriminant_fourier
    (φ : AddChar F ℂ) (hφ : φ≠1) {α β : F} (hα : α≠0) (hβ : β≠0) (h₂ : (2:F)≠0) :
    kloostermanSum φ α β =
      ∑ y : F, (discriminantWeight (α*β) y : ℂ)*φ y := by
  rw [kloostermanSum_eq_centered_complex_fiber_sum φ hφ α β]
  simp only [discriminantWeight,Int.cast_sub,Int.cast_natCast,Int.cast_one,
    kloostermanMultiplicity_eq_discriminantRootCount hα hβ h₂]

omit [DecidableEq F] in
theorem fourier_cyclicIntConvolution
    (φ : AddChar F ℂ) (b c : F → ℤ) :
    (∑ y : F, (cyclicIntConvolution b c y : ℂ)*φ y) =
      (∑ t : F, (b t : ℂ)*φ t)*(∑ u : F, (c u : ℂ)*φ u) := by
  simp only [cyclicIntConvolution,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ t : F, ∑ u : F, (b t : ℂ)*(c u : ℂ)*φ (t+u) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft t) (fun y : F => (b t:ℂ)*(c (y-t):ℂ)*φ y)]
      refine Finset.sum_congr rfl fun u _ => ?_
      change (b t:ℂ)*(c ((t+u)-t):ℂ)*φ (t+u)=(b t:ℂ)*(c u:ℂ)*φ (t+u)
      rw [add_sub_cancel_left]
    _ = _ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [φ.map_add_eq_mul]
      ring

/-- An exact cyclic-square certificate gives a bound on the square
of this genuine trace. The shift is a constant function, so it
vanishes under the nontrivial additive character. -/
theorem norm_kloostermanSum_sq_le_discriminantSquareL1
    (φ : AddChar F ℂ) (hφ : φ≠1) {α β : F} (hα : α≠0) (hβ : β≠0) (h₂ : (2:F)≠0)
    (shift : ℤ) :
    ‖kloostermanSum φ α β‖^2≤discriminantSquareL1 (α*β) shift := by
  let b := discriminantWeight (α*β)
  have hK : kloostermanSum φ α β ^ 2 =
      ∑ y : F, ((cyclicIntConvolution b b y-shift : ℤ):ℂ)*φ y := by
    rw [kloostermanSum_eq_discriminant_fourier φ hφ hα hβ h₂,pow_two,
      ← fourier_cyclicIntConvolution φ b b]
    simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      sum_addChar_eq_zero φ hφ,mul_zero,sub_zero]
  rw [← norm_pow,hK]
  refine (norm_sum_le (Finset.univ : Finset F)
    (fun y => ((cyclicIntConvolution b b y-shift:ℤ):ℂ)*φ y)).trans ?_
  simp only [norm_mul,φ.norm_apply,mul_one,Complex.norm_intCast,discriminantSquareL1,Nat.cast_sum]
  refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
  change |((cyclicIntConvolution b b y-shift:ℤ):ℝ)| =
    ((cyclicIntConvolution b b y-shift).natAbs:ℝ)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

end

end Actual

end OddTwin.CartierKloostermanDiscriminant
