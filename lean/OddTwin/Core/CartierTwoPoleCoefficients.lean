module

public import OddTwin.Core.CartierTwoPoleRows

import Mathlib.Tactic

/-!
# Exact Kloosterman polynomial for the source-shaped two-pole ray

Only one ordinary degree is summed at a time. The finite sums are
evaluated through the literal reduced monic rows and additive
orthogonality. No square-root Kloosterman bound is used here.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetInverseRoots
open OddTwin.CartierTwoPoleRows

namespace OddTwin.CartierTwoPoleCoefficients

noncomputable section

variable {F : Type*} [Field F]

def polePhaseScale (φ : AddChar F ℂ) (α β : F) : ℂ := φ (β-α)

def kloostermanArgument (α β x : F) : F := α*x-β/x

abbrev NonzeroNonone (F : Type*) [Field F] := {x : Nonzero F // x.1≠1}

def nonzeroInvEquiv : Equiv.Perm (Nonzero F) where
  toFun x := ⟨x.1⁻¹,inv_ne_zero x.2⟩
  invFun x := ⟨x.1⁻¹,inv_ne_zero x.2⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)

def oneNZ : Nonzero F := ⟨1,one_ne_zero⟩

def linearRatioEquiv : LinearUnits F ≃ NonzeroNonone F where
  toFun u :=
    ⟨⟨1+u.1⁻¹,by
      have he : 1+u.1⁻¹=(u.1+1)/u.1 := by field_simp [u.2.1]
      rw [he]
      exact div_ne_zero u.2.2 u.2.1⟩,by
        intro h
        apply inv_ne_zero u.2.1
        linear_combination h⟩
  invFun x :=
    ⟨(x.1.1-1)⁻¹,inv_ne_zero (sub_ne_zero.mpr x.2),by
      have he : (x.1.1-1)⁻¹+1=x.1.1/(x.1.1-1) := by
        field_simp [sub_ne_zero.mpr x.2]
        ring
      rw [he]
      exact div_ne_zero x.1.2 (sub_ne_zero.mpr x.2)⟩
  left_inv u := by
    apply Subtype.ext
    change (1+u.1⁻¹-1)⁻¹=u.1
    simp
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change 1+((x.1.1-1)⁻¹)⁻¹=x.1.1
    simp

def ratioEquiv : Equiv.Perm (Nonzero F × Nonzero F) where
  toFun uv := ⟨⟨uv.2.1/uv.1.1,div_ne_zero uv.2.2 uv.1.2⟩,uv.1⟩
  invFun xu := ⟨xu.2,⟨xu.1.1*xu.2.1,mul_ne_zero xu.1.2 xu.2.2⟩⟩
  left_inv uv := Prod.ext rfl (Subtype.ext (div_mul_cancel₀ _ uv.1.2))
  right_inv xu := Prod.ext (Subtype.ext (mul_div_cancel_right₀ _ xu.2.2)) rfl

theorem linear_ratio_argument (α β x : F) (hx : x≠0) (hx₁ : x≠1) :
    α/((x-1)⁻¹)+β/((x-1)⁻¹+1) = (β-α)+kloostermanArgument α β x := by
  have he : (x-1)⁻¹+1=x/(x-1) := by
    field_simp [sub_ne_zero.mpr hx₁]
    ring
  rw [he,kloostermanArgument]
  field_simp [hx,sub_ne_zero.mpr hx₁]
  ring

theorem quadratic_ratio_argument (α β x u : F) (hx : x≠0) (hu : u≠0) :
    α*((x*u-u-1)/u)+β*((x*u-u+1)/(x*u)) =
      (β-α)+kloostermanArgument α β x+(-α+β/x)/u := by
  rw [kloostermanArgument]
  field_simp [hx,hu]
  ring

theorem cubic_ratio_argument (α β x u s : F) (hx : x≠0) (hu : u≠0) :
    α*((x*u-u-1-s)/u)+β*((x*u-u+2+s)/(x*u)) =
      (β-α)+kloostermanArgument α β x+(-α+2*β/x)/u+((-α+β/x)/u)*s := by
  rw [kloostermanArgument]
  field_simp [hx,hu]
  ring

def criticalRatio {α β : F} (hα : α≠0) (hβ : β≠0) : Nonzero F :=
  ⟨β/α,div_ne_zero hβ hα⟩

theorem criticalRatio_iff {α β : F} (hα : α≠0) (hβ : β≠0) (x : Nonzero F) :
    -α+β/x.1=0 ↔ x=criticalRatio hα hβ := by
  constructor
  · intro h
    apply Subtype.ext
    change x.1=β/α
    have he : β/x.1=α := by linear_combination h
    apply (eq_div_iff hα).mpr
    simpa only [mul_comm] using ((div_eq_iff x.2).mp he).symm
  · rintro rfl
    change -α+β/(β/α)=0
    field_simp [hα,hβ]
    ring

theorem criticalRatio_argument {α β : F} (hα : α≠0) (hβ : β≠0) :
    kloostermanArgument α β (criticalRatio hα hβ).1=β-α := by
  change α*(β/α)-β/(β/α)=β-α
  field_simp [hα,hβ]

theorem criticalRatio_cubic_constant {α β : F} (hα : α≠0) (hβ : β≠0) :
    -α+2*β/(criticalRatio hα hβ).1=α := by
  change -α+2*β/(β/α)=α
  field_simp [hα,hβ]
  ring

variable [Fintype F]

def kloostermanSum (φ : AddChar F ℂ) (α β : F) : ℂ :=
  ∑ x : Nonzero F, φ (kloostermanArgument α β x.1)

theorem sum_addChar_mul (φ : AddChar F ℂ) (hφ : φ≠1) (a : F) :
    (∑ x : F, φ (a*x)) = if a=0 then (Fintype.card F : ℂ) else 0 := by
  by_cases h : a=0
  · simp [h,φ.map_zero_eq_one]
  · change (∑ x : F, φ ((Equiv.mulLeft₀ a h) x)) = _
    rw [Equiv.sum_comp (Equiv.mulLeft₀ a h) φ,AddChar.sum_eq_ite,ite_eq_right h,
      ite_eq_right (by simpa only [AddChar.one_eq_zero] using hφ)]

theorem sum_nonzero_char_mul (φ : AddChar F ℂ) (hφ : φ≠1) (a : F) :
    (∑ x : Nonzero F, φ (a*x.1)) = if a=0 then (Fintype.card F : ℂ)-1 else -1 := by
  have hS : (∑ x : Nonzero F, φ (a*x.1)) = ∑ x ∈ Finset.univ.erase 0, φ (a*x) := by
    refine Finset.sum_bij (fun x _ => x.1) (fun x _ => by simp [x.2])
      (fun x _ y _ hxy => Subtype.ext hxy) ?_ (fun _ _ => rfl)
    intro x hx
    exact ⟨⟨x,(Finset.mem_erase.mp hx).1⟩,Finset.mem_univ _,rfl⟩
  have hE := Finset.sum_erase_add (Finset.univ : Finset F)
    (fun x => φ (a*x)) (Finset.mem_univ 0)
  rw [← hS,mul_zero,φ.map_zero_eq_one,sum_addChar_mul φ hφ] at hE
  by_cases ha : a=0 <;> simp only [ha,ite_true,ite_false] at hE ⊢ <;> linear_combination hE

theorem sum_nonzero_char_div (φ : AddChar F ℂ) (hφ : φ≠1) (a : F) :
    (∑ x : Nonzero F, φ (a/x.1)) = if a=0 then (Fintype.card F : ℂ)-1 else -1 := by
  simp only [div_eq_mul_inv,show ∀ x : Nonzero F, x.1⁻¹=(nonzeroInvEquiv x).1 from fun _ => rfl]
  rw [Equiv.sum_comp (nonzeroInvEquiv (F := F)) (fun x : Nonzero F => φ (a*x.1))]
  exact sum_nonzero_char_mul φ hφ a

theorem sum_affine_addChar (φ : AddChar F ℂ) (hφ : φ≠1) (b a : F) :
    (∑ s : F, φ (b+a*s)) = φ b*(if a=0 then (Fintype.card F : ℂ) else 0) := by
  simp only [φ.map_add_eq_mul,← Finset.mul_sum,sum_addChar_mul φ hφ]

theorem sum_nonzero_nonone (g : Nonzero F → ℂ) :
    (∑ x : NonzeroNonone F, g x.1)+g oneNZ = ∑ x : Nonzero F, g x := by
  have hS : (∑ x : NonzeroNonone F, g x.1) = ∑ x ∈ Finset.univ.erase oneNZ, g x := by
    refine Finset.sum_bij (fun x _ => x.1) (fun x _ =>
      Finset.mem_erase.mpr ⟨(fun h => x.2 (congrArg Subtype.val h)),Finset.mem_univ _⟩)
      (fun x _ y _ hxy => Subtype.ext hxy) ?_ (fun _ _ => rfl)
    intro x hx
    exact ⟨⟨x,(fun he => (Finset.mem_erase.mp hx).1 (Subtype.ext he))⟩,Finset.mem_univ _,rfl⟩
  rw [hS]
  exact Finset.sum_erase_add Finset.univ g (Finset.mem_univ oneNZ)

theorem rayCoefficient_eq_twoPoleRowsSum {ι : Type*} [Fintype ι] {n : ℕ}
    (φ : AddChar F ℂ) (k : F[X]) (e : ι ≃ ReducedAt (twoPoleConductor (F := F)) n) :
    rayCoefficient twoPoleConductor 0 (twoPoleLogRay φ k) n =
      ∑ u : ι, φ (poleDerivativeArgument k (e u).1.1) := by
  let : Fintype (ReducedAt (twoPoleConductor (F := F)) n) := Fintype.ofFinite _
  change (∑ f : ReducedAt twoPoleConductor n, twoPoleLogRay φ k (labelOfDegree _ 0 n f)) = _
  rw [← Equiv.sum_comp e (fun f => twoPoleLogRay φ k (labelOfDegree _ 0 n f))]
  refine Finset.sum_congr rfl fun u _ => ?_
  let P := (e u)
  have hP := twoPoleConductor_coprime_iff_eval.mp P.2
  have hpv : rayPrimeValue twoPoleConductor (twoPoleLogRay φ k) P.1.1 =
      twoPoleLogRay φ k (labelOfDegree _ 0 n P) := by
    rw [rayPrimeValue,dite_eq_left ⟨P.1.2.1,P.2⟩]
    rfl
  rw [← hpv,rayPrimeValue_twoPoleLogRay φ k P.1.1 P.1.2.1 hP.1 hP.2]

theorem twoPoleCoeff_one (φ : AddChar F ℂ) (k : F[X]) :
    rayCoefficient twoPoleConductor 0 (twoPoleLogRay φ k) 1 =
      polePhaseScale φ (-k.eval 0) (k.eval 1)*kloostermanSum φ (-k.eval 0) (k.eval 1)-1 := by
  let α := -k.eval 0
  let β := k.eval 1
  let z := polePhaseScale φ α β
  let g (x : Nonzero F) := φ (kloostermanArgument α β x.1)
  have hsplit := sum_nonzero_nonone g
  have hz : z*g oneNZ=1 := by
    change φ (β-α)*φ (kloostermanArgument α β 1)=1
    rw [← φ.map_add_eq_mul,show β-α+kloostermanArgument α β 1=0 by
      simp [kloostermanArgument],φ.map_zero_eq_one]
  calc
    _ = ∑ u : LinearUnits F, φ (α/u.1+β/(u.1+1)) := by
      rw [rayCoefficient_eq_twoPoleRowsSum φ k reducedLinearRowsEquiv.symm]
      refine Finset.sum_congr rfl fun u _ => ?_
      change φ (poleDerivativeArgument k (linearRow u.1)) = _
      simp [poleDerivativeArgument,α,β,div_eq_mul_inv]
    _ = ∑ x : NonzeroNonone F, φ ((β-α)+kloostermanArgument α β x.1.1) := by
      rw [← Equiv.sum_comp (linearRatioEquiv (F := F)).symm (fun u => φ (α/u.1+β/(u.1+1)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact congrArg φ (linear_ratio_argument α β x.1.1 x.1.2 x.2)
    _ = z*∑ x : NonzeroNonone F, g x.1 := by
      simp only [z,polePhaseScale,g,φ.map_add_eq_mul,Finset.mul_sum]
    _ = _ := by
      change z*(∑ x : NonzeroNonone F, g x.1) = z*(∑ x : Nonzero F, g x)-1
      linear_combination z*hsplit-hz

theorem twoPoleCoeff_two (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) :
    rayCoefficient twoPoleConductor 0 (twoPoleLogRay φ k) 2 =
      (Fintype.card F : ℂ)*(polePhaseScale φ (-k.eval 0) (k.eval 1))^2 -
        polePhaseScale φ (-k.eval 0) (k.eval 1)*kloostermanSum φ (-k.eval 0) (k.eval 1) := by
  let α := -k.eval 0
  let β := k.eval 1
  have hα : α≠0 := neg_ne_zero.mpr h₀
  let z := polePhaseScale φ α β
  let q : ℂ := Fintype.card F
  let r := criticalRatio hα h₁
  let g (x : Nonzero F) := φ (kloostermanArgument α β x.1)
  have hgr : g r=z := congrArg φ (criticalRatio_argument hα h₁)
  have hrow :
      rayCoefficient twoPoleConductor 0 (twoPoleLogRay φ k) 2 =
        ∑ uv : Nonzero F × Nonzero F,
          φ (α*((uv.2.1-uv.1.1-1)/uv.1.1)+β*((uv.2.1-uv.1.1+1)/uv.2.1)) := by
    rw [rayCoefficient_eq_twoPoleRowsSum φ k reducedQuadraticRowsEquiv.symm]
    refine Finset.sum_congr rfl fun uv _ => ?_
    change φ (poleDerivativeArgument k (quadraticRow uv.1.1 uv.2.1)) = _
    simp [poleDerivativeArgument,α,β]
  calc
    _ = ∑ x : Nonzero F, ∑ u : Nonzero F,
          φ ((β-α)+kloostermanArgument α β x.1+(-α+β/x.1)/u.1) := by
      rw [hrow,← Equiv.sum_comp (ratioEquiv (F := F)).symm
        (fun uv => φ (α*((uv.2.1-uv.1.1-1)/uv.1.1)+β*((uv.2.1-uv.1.1+1)/uv.2.1))),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      exact congrArg φ (quadratic_ratio_argument α β x.1 u.1 x.2 u.2)
    _ = ∑ x : Nonzero F, z*g x*((if x=r then q else 0)-1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [φ.map_add_eq_mul,← Finset.mul_sum,sum_nonzero_char_div φ hφ,z,polePhaseScale,g,q]
      have hx : -α+β/x.1=0 ↔ x=r := criticalRatio_iff hα h₁ x
      rw [hx]
      split <;> simp
    _ = q*z^2-z*kloostermanSum φ α β := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.mul_sum,kloostermanSum]
      congr 1
      calc
        _ = ∑ x : Nonzero F, (if x=r then z*g x*q else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split <;> simp
        _ = z*g r*q := by simp
        _ = _ := by rw [hgr]; ring

theorem twoPoleCoeff_three (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) :
    rayCoefficient twoPoleConductor 0 (twoPoleLogRay φ k) 3 =
      -((Fintype.card F : ℂ)*(polePhaseScale φ (-k.eval 0) (k.eval 1))^2) := by
  let α := -k.eval 0
  let β := k.eval 1
  have hα : α≠0 := neg_ne_zero.mpr h₀
  let z := polePhaseScale φ α β
  let q : ℂ := Fintype.card F
  let r := criticalRatio hα h₁
  let A (x u : Nonzero F) :=
    (β-α)+kloostermanArgument α β x.1+(-α+2*β/x.1)/u.1
  let R (x u : Nonzero F) := (-α+β/x.1)/u.1
  have hc (u : Nonzero F) : A r u=(β-α)+(β-α)+α/u.1 := by
    change (β-α)+kloostermanArgument α β r.1+(-α+2*β/r.1)/u.1 = _
    rw [criticalRatio_argument hα h₁,criticalRatio_cubic_constant hα h₁]
  have hrow :
      rayCoefficient twoPoleConductor 0 (twoPoleLogRay φ k) 3 =
        ∑ uvs : (Nonzero F × Nonzero F) × F,
          φ (α*((uvs.1.2.1-uvs.1.1.1-1-uvs.2)/uvs.1.1.1)+
            β*((uvs.1.2.1-uvs.1.1.1+2+uvs.2)/uvs.1.2.1)) := by
    rw [rayCoefficient_eq_twoPoleRowsSum φ k reducedCubicRowsEquiv.symm]
    refine Finset.sum_congr rfl fun uvs _ => ?_
    change φ (poleDerivativeArgument k (cubicRow uvs.1.1.1 uvs.1.2.1 uvs.2)) = _
    simp [poleDerivativeArgument,α,β]
  calc
    _ = ∑ x : Nonzero F, ∑ u : Nonzero F, ∑ s : F, φ (A x u+R x u*s) := by
      rw [hrow,← Equiv.sum_comp ((ratioEquiv (F := F)).prodCongr (Equiv.refl F)).symm
        (fun uvs => φ (α*((uvs.1.2.1-uvs.1.1.1-1-uvs.2)/uvs.1.1.1)+
          β*((uvs.1.2.1-uvs.1.1.1+2+uvs.2)/uvs.1.2.1)))]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun s _ => ?_
      exact congrArg φ (cubic_ratio_argument α β x.1 u.1 s x.2 u.2)
    _ = ∑ x : Nonzero F, ∑ u : Nonzero F, (if x=r then φ (A x u)*q else 0) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      have hzero : R x u=0 ↔ x=r := by
        change (-α+β/x.1)/u.1=0 ↔ _
        rw [div_eq_zero_iff,or_iff_left u.2,criticalRatio_iff hα h₁]
      rw [sum_affine_addChar φ hφ,hzero]
      split <;> simp [q]
    _ = ∑ u : Nonzero F, φ (A r u)*q := by
      rw [Finset.sum_comm]
      simp
    _ = _ := by
      simp only [hc,φ.map_add_eq_mul,← Finset.mul_sum,← Finset.sum_mul,
        sum_nonzero_char_div φ hφ,ite_eq_right hα]
      change z*z*(-1)*q=-(q*z^2)
      ring

/-- Exact factorization of the actual ray L-polynomial in terms
of the finite two-pole Kloosterman sum. -/
theorem twoPoleLogRay_LPolynomial_eq (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) :
    rayLPolynomial (twoPoleLogRay φ k) =
      (1-X)*(1+C (polePhaseScale φ (-k.eval 0) (k.eval 1)*
        kloostermanSum φ (-k.eval 0) (k.eval 1))*X+
        C ((Fintype.card F : ℂ)*(polePhaseScale φ (-k.eval 0) (k.eval 1))^2)*X^2) := by
  let z := polePhaseScale φ (-k.eval 0) (k.eval 1)
  let K := kloostermanSum φ (-k.eval 0) (k.eval 1)
  let q : ℂ := Fintype.card F
  rw [rayLPolynomial,twoPoleConductor_natDegree,add_zero]
  rw [show (4:ℕ)=3+1 by decide,Finset.sum_range_succ,
    show (3:ℕ)=2+1 by decide,Finset.sum_range_succ,
    show (2:ℕ)=1+1 by decide,Finset.sum_range_succ,Finset.sum_range_one,
    rayCoefficient_zero,twoPoleCoeff_one,twoPoleCoeff_two φ hφ k h₀ h₁,
    twoPoleCoeff_three φ hφ k h₀ h₁]
  change monomial 0 1+monomial 1 (z*K-1)+monomial 2 (q*z^2-z*K)+monomial 3 (-(q*z^2)) =
    (1-X)*(1+C (z*K)*X+C (q*z^2)*X^2)
  simp only [← C_mul_X_pow_eq_monomial,pow_zero,pow_one,mul_one,C_1,map_sub,map_neg]
  ring

end

end OddTwin.CartierTwoPoleCoefficients
