module

public import OddTwin.Core.CartierTwoPoleFourthRadius
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

import Mathlib.Tactic

/-!
# Characteristic-three Kloosterman sums as cubic point-count traces

For every nontrivial additive character (not just the canonical one),
the literal two-pole trace is the point-count error of a specific cubic.
The proof compares the exact additive Fourier transforms of both
families, using only orthogonality and a square completion.
-/

@[expose] public section

open Finset
open scoped BigOperators Classical
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients OddTwin.CartierTwoPoleRadius
open OddTwin.CartierKloostermanFourthBound

namespace OddTwin.CartierKloostermanTernary

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The Fourier transform with the positive kernel \(ψ(ta)\). -/
def sumFourier (φ : AddChar F ℂ) (f : F → ℂ) (t : F) : ℂ :=
  ∑ a : F, f a*φ (t*a)

theorem sumFourier_injective (φ : AddChar F ℂ) (hφ : φ≠1) :
    Function.Injective (sumFourier φ) := by
  intro f g hfg
  have dinv (f : F → ℂ) (x : F) :
      (∑ t : F, sumFourier φ f t*φ (t*(-x)))=(Fintype.card F:ℂ)*f x := by
    calc
      _ = ∑ t : F, ∑ a : F, f a*φ (t*(a-x)) := by
        simp only [sumFourier,Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by
          rw [mul_assoc,← φ.map_add_eq_mul]
          congr 1
          ring
      _ = ∑ a : F, f a*(if a=x then (Fintype.card F:ℂ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hs : (∑ t : F, φ (t*(a-x))) = if a=x then (Fintype.card F:ℂ) else 0 := by
          simpa only [mul_comm (a-x),sub_eq_zero] using sum_addChar_mul φ hφ (a-x)
        rw [← Finset.mul_sum,hs]
      _ = _ := by simp [mul_ite,mul_comm]
  funext x
  have hq : (Fintype.card F:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  rw [← dinv f x,← dinv g x,hfg]

/-- On a finite field every nontrivial additive character identifies
the field with its additive dual by multiplicative shifts. -/
theorem exists_mulShift_eq (φ : AddChar F ℂ) (hφ : φ≠1) (ψ : AddChar F ℂ) :
    ∃ c : F, ∀ x : F, ψ x=φ (c*x) := by
  have h := (Fintype.bijective_iff_injective_and_card φ.mulShift).2
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hφ),
      (AddChar.card_eq (α := F)).symm⟩
  obtain ⟨c,hc⟩ := h.2 ψ
  exact ⟨c,fun x => by
    rw [← hc, AddChar.mulShift_apply]⟩

theorem exists_frobenius_shift [CharP F 3] (φ : AddChar F ℂ) (hφ : φ≠1) :
    ∃ c : F, c≠0 ∧ ∀ x : F, φ (x^3)=φ (c*x) := by
  let σ : F →+ F := (frobenius F 3).toAddMonoidHom
  obtain ⟨c,hc⟩ := exists_mulShift_eq φ hφ (φ.compAddMonoidHom σ)
  have he (x : F) : φ (x^3)=φ (c*x) := hc x
  refine ⟨c, ?_, he⟩
  intro h0
  apply hφ
  ext y
  obtain ⟨u, rfl⟩ := Finite.surjective_of_injective (frobenius F 3).injective y
  change φ (u^3)=1
  simpa [h0] using he u

/-- The affine points of the cubic are counted by the exact fiber
of the displayed polynomial expression. -/
def cubicAffineCount (a : F) : ℕ :=
  ((univ : Finset (F × F)).filter (fun xy => xy.1^3+xy.1^2-xy.2^2=a)).card

def cubicTrace (a : F) : ℂ := (cubicAffineCount a:ℂ)-(Fintype.card F:ℂ)

theorem sum_cubicAffineCount_mul (f : F → ℂ) :
    (∑ a : F, (cubicAffineCount a:ℂ)*f a) =
    ∑ x : F, ∑ y : F, f (x^3+x^2-y^2) := by
  let g (xy : F × F) := xy.1^3+xy.1^2-xy.2^2
  have h := Finset.sum_fiberwise_of_maps_to'
    (s := (univ : Finset (F × F))) (t := (univ : Finset F)) (g := g)
    (fun _ _ => mem_univ _) f
  simpa only [sum_const,nsmul_eq_mul,cubicAffineCount,g,Fintype.sum_prod_type] using h

/-- A split quadratic double sum collapses to q; no Gauss bound is
used in the geometric comparison. -/
theorem sum_split_quadratic (φ : AddChar F ℂ) (hφ : φ≠1)
    (h₂ : (2:F)≠0) {t : F} (ht : t≠0) :
    (∑ x : F, ∑ y : F, φ (t*(x^2-y^2)))=(Fintype.card F:ℂ) := by
  calc
    _ = ∑ y : F, ∑ d : F, φ (t*d^2+(2*t*d)*y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight y) (fun x : F => φ (t*(x^2-y^2)))]
      refine Finset.sum_congr rfl fun d _ => ?_
      change φ (t*((d+y)^2-y^2))=_
      congr 1
      ring
    _ = ∑ d : F, φ (t*d^2)*(if 2*t*d=0 then (Fintype.card F:ℂ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp_rw [φ.map_add_eq_mul, ← Finset.mul_sum, sum_addChar_mul φ hφ]
    _ = _ := by simp [mul_eq_zero,h₂,ht,mul_ite,φ.map_zero_eq_one]

/-- Exact Fourier transform of the cubic point-count error. The
nonzero coefficient is matched to the actual additive character
using its multiplicative Frobenius shift. -/
theorem sumFourier_cubicTrace [CharP F 3]
    (φ : AddChar F ℂ) (hφ : φ≠1) (c : F)
    (hc : ∀ x : F, φ (x^3)=φ (c*x)) (t : F) :
    sumFourier φ cubicTrace t =
      if t=0 then 0 else (Fintype.card F:ℂ)*φ (-c^3/t) := by
  rw [sumFourier]
  simp_rw [cubicTrace,sub_mul,Finset.sum_sub_distrib,sum_cubicAffineCount_mul,
    ← Finset.mul_sum,sum_addChar_mul φ hφ]
  classical
  by_cases ht : t=0
  · simp [ht, φ.map_zero_eq_one]
  · simp only [ht, ↓reduceIte, mul_zero, sub_zero]
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective (frobenius F 3).injective t
    change u^3=t at hu
    rw [← hu]
    have hu0 : u≠0 := by
      intro h
      exact ht (by simp [← hu,h])
    have h3 : (3:F)=0 := CharP.cast_eq_zero F 3
    have h2 : (2:F) = -1 := by linear_combination h3
    let e : F := -(c/u^2)
    have he : u^3*(2*e)=c*u := by
      dsimp [e]
      rw [h2]
      field_simp
    have he2 : u^3*e^2+c*(-(c/u))=0 := by
      dsimp [e]
      field_simp
      ring
    calc
      _ = ∑ x : F, ∑ y : F, φ (u^3*((x+e)^2-y^2)+c*(-(c/u))) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [show u^3*(x^3+x^2-y^2)=(u*x)^3+u^3*(x^2-y^2) by ring,
          φ.map_add_eq_mul,hc,← φ.map_add_eq_mul]
        congr 1
        linear_combination -x*he-he2
      _ = (∑ x : F, ∑ y : F, φ (u^3*(x^2-y^2)))*φ (c*(-(c/u))) := by
        simp only [φ.map_add_eq_mul,← Finset.sum_mul]
        congr 1
        exact Equiv.sum_comp (Equiv.addRight e) (fun x : F => ∑ y : F, φ (u^3*(x^2-y^2)))
      _ = _ := by
        rw [sum_split_quadratic φ hφ (by rw [h2]; exact neg_ne_zero.mpr one_ne_zero)
          (pow_ne_zero _ hu0), ← hc]
        congr 1
        field_simp

/-- The positive reciprocal convention normalizes the actual trace
to the pole parameter used in the cubic comparison. -/
def reciprocalFamily (φ : AddChar F ℂ) (b a : F) : ℂ :=
  ∑ x : Nonzero F, φ (x.1+b*a/x.1)

theorem sumFourier_reciprocalFamily (φ : AddChar F ℂ) (hφ : φ≠1)
    {b : F} (hb : b≠0) (t : F) :
    sumFourier φ (reciprocalFamily φ b) t =
      if t=0 then 0 else (Fintype.card F:ℂ)*φ (-b/t) := by
  calc
    _ = ∑ x : Nonzero F, ∑ a : F, φ x.1 * φ ((b/x.1+t)*a) := by
      simp only [sumFourier,reciprocalFamily,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
      rw [← φ.map_add_eq_mul,← φ.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ x : Nonzero F, φ x.1*(if b/x.1+t=0 then (Fintype.card F:ℂ) else 0) := by
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum,sum_addChar_mul φ hφ]
    _ = _ := by
      by_cases ht : t=0
      · rw [ite_eq_left ht]
        apply Finset.sum_eq_zero
        intro x _
        rw [ht,add_zero,ite_eq_right (div_ne_zero hb x.2),mul_zero]
      · let x₀ : Nonzero F := ⟨-b/t,div_ne_zero (neg_ne_zero.mpr hb) ht⟩
        have he (x : Nonzero F) : b/x.1+t=0 ↔ x=x₀ := by
          constructor
          · intro hx
            apply Subtype.ext
            change x.1=-b/t
            apply (eq_div_iff ht).2
            have hx' := congrArg (fun z : F => z*x.1) hx
            simp only [add_mul,div_mul_cancel₀ _ x.2,zero_mul] at hx'
            linear_combination hx'
          · rintro rfl
            change b/(-b/t)+t=0
            field_simp
            ring
        simp only [he,ht, ↓reduceIte,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ]
        exact mul_comm _ _

/-- The entire characteristic-three family is exactly the cubic
point-count trace, including a noncanonical additive character. -/
theorem reciprocalFamily_eq_cubicTrace [CharP F 3]
    (φ : AddChar F ℂ) (hφ : φ≠1) {c : F} (hc0 : c≠0)
    (hc : ∀ x : F, φ (x^3)=φ (c*x)) :
    reciprocalFamily φ (c^3) = cubicTrace := by
  apply sumFourier_injective φ hφ
  funext t
  rw [sumFourier_reciprocalFamily φ hφ (pow_ne_zero _ hc0),sumFourier_cubicTrace φ hφ c hc]

/-- Literal Kloosterman normalization preserves the precise signed
reciprocal coefficient. -/
theorem kloostermanSum_eq_cubicTrace_of_frobenius_shift [CharP F 3]
    (φ : AddChar F ℂ) (hφ : φ≠1) {c : F} (hc0 : c≠0)
    (hc : ∀ x : F, φ (x^3)=φ (c*x)) {α : F} (hα : α≠0) (β : F) :
    kloostermanSum φ α β = cubicTrace (-(α*β)/c^3) := by
  rw [kloostermanSum_eq_normalized φ hα]
  rw [← reciprocalFamily_eq_cubicTrace φ hφ hc0 hc]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [kloostermanArgument,one_mul]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hc0),neg_div,sub_eq_add_neg]

end

end OddTwin.CartierKloostermanTernary
