module

public import OddTwin.Core.CartierLogRayCharacter
public import OddTwin.Core.PrimeJetInverseRoots

import Mathlib.Tactic

/-!
# An exact all-field calculation for a single linear log conductor

With no ordinary bottom or top twist, the log character attached to
one linear pole has L-polynomial 1-X. The proof sums over the true
degree-one monics and their one excluded nonunit, using a permutation
of the finite field. In particular the actual reciprocal root is 1,
uniformly over finite fields and the pole location.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetInverseRoots
open OddTwin.CartierLogRayCharacter
open OddTwin.CartierCanonicalLogMaskFourier (residueLogChar residueLogChar_period)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase logPhase_eq_of_residue)

namespace OddTwin.CartierLinearLogRadius

noncomputable section

variable {F : Type*} [Field F]

theorem linear_dvd_iff_eval_zero (a : F) (k : F[X]) :
    X-C a ∣ k ↔ k.eval a=0 := Polynomial.dvd_iff_isRoot

theorem linear_coprime_iff {a t : F} :
    IsCoprime (X-C a) (X-C t) ↔ t≠a := by
  rw [(irreducible_X_sub_C a).coprime_iff_not_dvd,linear_dvd_iff_eval_zero,
    eval_sub,eval_X,eval_C,sub_eq_zero,ne_comm]

theorem residueLogChar_linear_const (φ : AddChar F ℂ) (a z : F) (k : F[X]) :
    residueLogChar φ (X-C a) k (C z)=φ (k.eval a*z) := by
  change φ (((k*C z) %ₘ (X-C a)).coeff ((X-C a).natDegree-1)) = _
  rw [modByMonic_X_sub_C_eq_C_eval,natDegree_X_sub_C,Nat.sub_self,coeff_C_zero,
    eval_mul,eval_C]

theorem linear_logPhase_value (φ : AddChar F ℂ) (a t : F) (k : F[X]) (ht : t≠a) :
    logPhase (X-C a) (monic_X_sub_C a) (residueLogChar φ (X-C a) k) (X-C t) =
      φ (k.eval a*(a-t)⁻¹) := by
  have hdiv : X-C a ∣ (X-C t : F[X]).derivative-C ((a-t)⁻¹)*(X-C t) := by
    rw [linear_dvd_iff_eval_zero]
    simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm ht))]
  rw [logPhase_eq_of_residue _ _ (residueLogChar_period φ (monic_X_sub_C a) k)
    (linear_coprime_iff.mpr ht) hdiv,residueLogChar_linear_const]

/-- The actual no-short-twist log ray, with its square modulus. -/
def linearLogRay (φ : AddChar F ℂ) (a : F) (k : F[X]) :
    RayGroup ((X-C a)^2*1) 0 →* ℂ :=
  twistedLogRayChar (monic_X_sub_C a) φ k (1 : RayGroup (1 : F[X]) 0 →* ℂ)

theorem linearLogRay_ne_one [Fintype F] (φ : AddChar F ℂ) (hφ : φ≠1)
    (a : F) (k : F[X]) (hk : k.eval a≠0) :
    linearLogRay φ a k≠1 :=
  twistedLogRayChar_ne_one φ hφ (monic_X_sub_C a) separable_X_sub_C
    (by simp) isCoprime_one_right (mt (linear_dvd_iff_eval_zero a k).mp hk) 1

/-- Parameterize precisely the reduced monic degree-one rows,
excluding the pole itself. -/
def reducedLinearEquiv (a : F) :
    ReducedAt ((X-C a)^2*1) 1 ≃ {t : F // t≠a} where
  toFun P := ⟨-P.1.1.coeff 0, by
    have hP : P.1.1 = X-C (-P.1.1.coeff 0) := by
      simpa only [map_neg,sub_neg_eq_add] using P.1.2.1.eq_X_add_C P.1.2.2
    have hu : IsCoprime (X-C a) P.1.1 := P.2.of_isCoprime_of_dvd_left (by
      rw [mul_one,pow_two]
      exact dvd_mul_right _ _)
    rw [hP] at hu
    exact linear_coprime_iff.mp hu⟩
  invFun t := ⟨⟨X-C t.1,monic_X_sub_C _,natDegree_X_sub_C _⟩,by
    rw [mul_one]
    exact (linear_coprime_iff.mpr t.2).pow_left⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    simpa only [map_neg,sub_neg_eq_add] using (P.1.2.1.eq_X_add_C P.1.2.2).symm
  right_inv t := by
    apply Subtype.ext
    simp

variable [Fintype F]

/-- Summing the nontrivial additive character over a nonzero
linear-fractional image gives its full zero sum minus the
omitted value at zero. -/
theorem sum_linear_pole_phase (φ : AddChar F ℂ) (hφ : φ≠1)
    (a c : F) (hc : c≠0) :
    (∑ t : {t : F // t≠a}, φ (c*(a-t.1)⁻¹)) = -1 := by
  let e : F ≃ F :=
    (Equiv.subLeft a).trans ((Equiv.inv F).trans (Equiv.mulLeft₀ c hc))
  have he (x : F) : e x=c*(a-x)⁻¹ := by
    rfl
  have hsum : (∑ t : F, φ (c*(a-t)⁻¹))=0 := by
    simp only [← he]
    rw [Equiv.sum_comp e φ,AddChar.sum_eq_ite,
      ite_eq_right (by simpa only [AddChar.one_eq_zero] using hφ)]
  have ha := Finset.sum_erase_add (Finset.univ : Finset F)
    (fun t => φ (c*(a-t)⁻¹)) (Finset.mem_univ a)
  rw [hsum,sub_self,inv_zero,mul_zero,φ.map_zero_eq_one] at ha
  have hsub : (∑ t : {t : F // t≠a}, φ (c*(a-t.1)⁻¹)) =
      ∑ t ∈ Finset.univ.erase a, φ (c*(a-t)⁻¹) := by
    refine Finset.sum_bij (fun t _ => t.1) (fun t _ => by simp [t.2])
      (fun x _ y _ hxy => Subtype.ext hxy) ?_ (fun _ _ => rfl)
    intro t ht
    exact ⟨⟨t,(Finset.mem_erase.mp ht).1⟩,Finset.mem_univ _,rfl⟩
  rw [hsub]
  exact eq_neg_of_add_eq_zero_left ha

theorem linearLogRay_coefficient_one (φ : AddChar F ℂ) (hφ : φ≠1)
    (a : F) (k : F[X]) (hk : k.eval a≠0) :
    rayCoefficient ((X-C a)^2*1) 0 (linearLogRay φ a k) 1 = -1 := by
  let e := reducedLinearEquiv a
  let : Fintype (ReducedAt ((X-C a)^2*1) 1) := Fintype.ofFinite _
  change (∑ P : ReducedAt ((X-C a)^2*1) 1,
    linearLogRay φ a k (labelOfDegree _ 0 1 P)) = _
  rw [← Equiv.sum_comp e.symm (fun P : ReducedAt ((X-C a)^2*1) 1 =>
    linearLogRay φ a k (labelOfDegree _ 0 1 P))]
  calc
    _ = ∑ t : {t : F // t≠a}, φ (k.eval a*(a-t.1)⁻¹) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      let P := e.symm t
      have hv : P.1.1=X-C t.1 := rfl
      change linearLogRay φ a k (labelOfDegree _ 0 1 P) = _
      rw [← show rayPrimeValue _ (linearLogRay φ a k) P.1.1 =
          linearLogRay φ a k (labelOfDegree _ 0 1 P) by
        rw [rayPrimeValue,dite_eq_left ⟨P.1.2.1,P.2⟩]
        rfl, hv, linearLogRay, rayPrimeValue_twistedLog, linear_logPhase_value _ _ _ _ t.2,
        rayPrimeValue,dite_eq_left ⟨monic_X_sub_C _,isCoprime_one_left⟩,
        MonoidHom.one_apply,mul_one]
    _ = -1 := sum_linear_pole_phase φ hφ a (k.eval a) hk

/-- For a nontrivial pure log phase at a single linear pole,
the exact L-polynomial is independent of the field and pole. -/
theorem linearLogRay_LPolynomial_eq (φ : AddChar F ℂ) (hφ : φ≠1)
    (a : F) (k : F[X]) (hk : k.eval a≠0) :
    rayLPolynomial (linearLogRay φ a k) = 1-X := by
  have hd : (((X-C a)^2*1 : F[X]).natDegree+0)=2 := by simp [natDegree_pow]
  rw [rayLPolynomial,hd,Finset.sum_range_succ,Finset.sum_range_one,rayCoefficient_zero,
    linearLogRay_coefficient_one φ hφ a k hk]
  simp [sub_eq_add_neg,monomial_one_one_eq_X]

/-- The actual reciprocal root radius here is 1, not merely
a fixed-modulus bound strictly below the field size. -/
theorem linearLogRay_inverseRoot_eq_one (φ : AddChar F ℂ) (hφ : φ≠1)
    (a : F) (k : F[X]) (hk : k.eval a≠0) {z : ℂ}
    (hz : z ∈ (rayLPolynomial (linearLogRay φ a k)).reverse.roots) : z=1 := by
  rw [linearLogRay_LPolynomial_eq φ hφ a k hk,
    show (1-X : ℂ[X]).reverse=X-C 1 by
      rw [show (1-X : ℂ[X]) = 1-C (1:ℂ)*X by simp,← reverse_X_sub_C_eq_inverse_factor]
      have h : (X-C (1:ℂ)).natTrailingDegree=0 :=
        natTrailingDegree_eq_zero.mpr (Or.inr (by simp))
      rw [Polynomial.reverse,reverse_natDegree,h,Nat.sub_zero]
      exact reflect_reflect,
    roots_X_sub_C,Multiset.mem_singleton] at hz
  exact hz

end

end OddTwin.CartierLinearLogRadius
