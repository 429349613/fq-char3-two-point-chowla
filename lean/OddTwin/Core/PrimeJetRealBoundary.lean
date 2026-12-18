module

public import OddTwin.Core.PrimeJetBoundary
public import Mathlib.Algebra.Polynomial.Eval.Degree

import Mathlib.Tactic

/-! Noncancellation of the real pole via a nonnegative coefficient
recurrence. This discharges the remaining real order-two twist
without importing a uniform Weil root bound. -/

@[expose] public section

open scoped BigOperators Polynomial Classical PowerSeries
open Polynomial Finset
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetInverseRoots
open OddTwin.PrimeJetMomentBounds OddTwin.PrimeJetBoundary

namespace OddTwin.PrimeJetRealBoundary

noncomputable section

/-- The nonnegative real scalars as a cone inside ℂ. -/
def RealNN (z : ℂ) : Prop := z.im=0 ∧ 0≤z.re

namespace RealNN

theorem one : RealNN 1 := by simp [RealNN]

theorem mul {a b : ℂ} (ha : RealNN a) (hb : RealNN b) : RealNN (a*b) := by
  rcases ha with ⟨haI,haR⟩
  rcases hb with ⟨hbI,hbR⟩
  simp only [RealNN,Complex.mul_im,Complex.mul_re,haI,hbI,mul_zero,zero_mul,add_zero,
    sub_zero,true_and]
  exact mul_nonneg haR hbR

theorem sum {J : Type*} (S : Finset J) (f : J → ℂ) (hf : ∀ j ∈ S, RealNN (f j)) :
    RealNN (∑ j ∈ S, f j) := by
  refine ⟨?_,?_⟩
  · rw [Complex.im_sum]
    exact sum_eq_zero (fun j hj => (hf j hj).1)
  · rw [Complex.re_sum]
    exact sum_nonneg (fun j hj => (hf j hj).2)

theorem of_nat_mul {n : ℕ} (hn : 0<n) {z : ℂ} (h : RealNN ((n : ℂ)*z)) : RealNN z := by
  have hn' : (0 : ℝ)<n := by exact_mod_cast hn
  rcases h with ⟨hI,hR⟩
  simp only [Complex.mul_im,Complex.natCast_im,zero_mul,add_zero,Complex.natCast_re] at hI
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hR
  exact ⟨(mul_eq_zero.mp hI).resolve_left hn'.ne',nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using hR) hn'⟩

end RealNN

/-- Coefficient form of an X-multiplied formal logarithmic derivative
when the logarithmic moment has zero at degree zero. -/
theorem positive_log_recurrence {K M : ℂ⟦X⟧} (hM₀ : PowerSeries.coeff 0 M=0)
    (h : PowerSeries.X*PowerSeries.derivative K=M*K) {n : ℕ} (hn : 0<n) :
    (n : ℂ)*PowerSeries.coeff n K =
      ∑ j ∈ range n, PowerSeries.coeff (j+1) M*PowerSeries.coeff (n-(j+1)) K := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc := congrArg (PowerSeries.coeff (R := ℂ) (k+1)) h
  rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ'] at hc
  rw [hM₀,zero_mul,add_zero] at hc
  simpa only [Nat.cast_succ,mul_comm (PowerSeries.coeff (k+1) K)] using hc

/-- Induction through the coefficient recurrence preserves
nonnegative real coefficients. -/
theorem realNN_coeffs_of_logRecurrence (a m : ℕ → ℂ) (ha₀ : a 0=1)
    (hm : ∀ n, 0<n → RealNN (m n))
    (hRec : ∀ n : ℕ, 0<n → (n : ℂ)*a n=∑ j ∈ range n, m (j+1)*a (n-(j+1))) :
    ∀ n, RealNN (a n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h0 : n=0
      · rw [h0,ha₀]
        exact RealNN.one
      · have hn : 0<n := Nat.pos_of_ne_zero h0
        apply RealNN.of_nat_mul hn
        rw [hRec _ hn]
        apply RealNN.sum
        intro j hj
        exact (hm _ (Nat.succ_pos _)).mul (ih _ (by have := mem_range.mp hj; omega))

/-- A normalized polynomial whose logarithmic moments become
nonnegative after adding the full geometric series cannot vanish at
the positive pole if those moments are strictly positive infinitely
often. The proof is purely formal, not an asymptotic argument. -/
theorem real_positive_pole_not_cancelled {q : ℝ} (hq : 0<q)
    (L : ℂ[X]) (hL₀ : L.coeff 0=1) (lam : ℕ → ℂ) (hlam₀ : lam 0=0)
    (hLog : PowerSeries.X*PowerSeries.derivative (L : ℂ⟦X⟧) =
      PowerSeries.mk lam*(L : ℂ⟦X⟧))
    (hNN : ∀ n, 0<n → RealNN ((q : ℂ)^n+lam n))
    (hPos : ∀ N : ℕ, ∃ n>N, 0<((q : ℂ)^n+lam n).re) :
    L.eval ((q : ℂ)⁻¹)≠0 := by
  intro hR
  let Q := (q : ℂ)
  have hQ : Q≠0 := Complex.ofReal_ne_zero.mpr hq.ne'
  obtain ⟨B,hB⟩ := (dvd_iff_isRoot.mpr hR : X-C Q⁻¹ ∣ L)
  let K := C (-Q⁻¹)*B
  have hFact : L=(1-C Q*X)*K := by
    rw [hB]
    change (X-C Q⁻¹)*B = (1-C Q*X)*(C (-Q⁻¹)*B)
    symm
    calc
      _ = (C (-Q⁻¹) - (C Q*C (-Q⁻¹))*X)*B := by ring
      _ = _ := by
        rw [← map_mul,show Q*(-Q⁻¹)=(-1 : ℂ) by rw [mul_neg,mul_inv_cancel₀ hQ],
          map_neg,map_neg,map_one]
        ring
  have hK₀ : K.coeff 0=1 := by
    have h := congrArg (fun p : ℂ[X] => p.coeff 0) hFact
    simpa [hL₀,mul_coeff_zero] using h.symm
  let U : ℂ⟦X⟧ := 1-PowerSeries.C Q*PowerSeries.X
  let V : ℂ⟦X⟧ := K
  have hU₀ : PowerSeries.coeff 0 U=1 := by simp [U,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hUne : U≠0 := by
    intro he
    rw [he,map_zero] at hU₀
    exact zero_ne_one hU₀
  have hPS : (L : ℂ⟦X⟧)=U*V := by
    simp only [hFact,U,V,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_C,Polynomial.coe_X]
  let M := PowerSeries.mk lam
  let R := rootLogMoment Q
  have hOld : PowerSeries.X*PowerSeries.derivative (U*V)=M*(U*V) := by
    simpa only [hPS,M] using hLog
  have hLin : PowerSeries.X*PowerSeries.derivative U=R*U := root_linear_logDerivative Q
  have hNew : PowerSeries.X*PowerSeries.derivative V=(M-R)*V := by
    apply mul_left_cancel₀ hUne
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hOld
    linear_combination hOld-V*hLin
  let a (n : ℕ) := K.coeff n
  let m (n : ℕ) := PowerSeries.coeff n (M-R)
  have hm₀ : m 0=0 := by
    simp [m,M,R,rootLogMoment,PowerSeries.coeff_zero_eq_constantCoeff_apply,hlam₀]
  have hm (n : ℕ) (hn : 0<n) : m n=Q^n+lam n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change PowerSeries.coeff (k+1) (PowerSeries.mk lam-rootLogMoment Q)=_
    rw [map_sub,PowerSeries.coeff_mk,rootLogMoment_coeff_succ,sub_neg_eq_add,add_comm]
  have hRec (n : ℕ) (hn : 0<n) : (n : ℂ)*a n=
      ∑ j ∈ range n, m (j+1)*a (n-(j+1)) := by
    simpa only [a,m,V,Polynomial.coeff_coe] using positive_log_recurrence hm₀ hNew hn
  have hnonneg := realNN_coeffs_of_logRecurrence a m hK₀ (fun n hn => by
    rw [hm _ hn]
    exact hNN _ hn) hRec
  obtain ⟨n,hnK,hmn⟩ := hPos K.natDegree
  have hn : 0<n := Nat.zero_lt_of_lt hnK
  have hz : a n=0 := coeff_eq_zero_of_natDegree_lt hnK
  have hZero := hRec n hn
  rw [hz,mul_zero] at hZero
  have hbound : (m n).re ≤ ∑ j ∈ range n, (m (j+1)*a (n-(j+1))).re := by
    have he : n-1+1=n := Nat.sub_add_cancel hn
    have hTerm : (m (n-1+1)*a (n-(n-1+1))).re=(m n).re := by
      rw [he,Nat.sub_self]
      change (m n*K.coeff 0).re=(m n).re
      rw [hK₀,mul_one]
    rw [← hTerm]
    apply single_le_sum (f := fun j : ℕ => (m (j+1)*a (n-(j+1))).re) (a := n-1)
    · intro j _
      exact ((show RealNN (m (j+1)) from by rw [hm _ (Nat.succ_pos _)]; exact hNN _ (Nat.succ_pos _)).mul
        (hnonneg _)).2
    · exact mem_range.mpr (by omega)
  rw [← Complex.re_sum,← hZero,Complex.zero_re,hm _ hn] at hbound
  exact (not_le_of_gt hmn) hbound

/-- A scalar in the real sign monoid. -/
def RealSign (z : ℂ) : Prop := z=(-1) ∨ z=0 ∨ z=1

namespace RealSign

theorem mul {a b : ℂ} (ha : RealSign a) (hb : RealSign b) : RealSign (a*b) := by
  rcases ha with (rfl|rfl|rfl) <;> rcases hb with (rfl|rfl|rfl) <;> norm_num [RealSign]

theorem pow {a : ℂ} (h : RealSign a) (n : ℕ) : RealSign (a^n) := by
  induction n with
  | zero => exact Or.inr (Or.inr (pow_zero _))
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem of_sq_eq_one {a : ℂ} (h : a^2=1) : RealSign a := by
  have h' : (a-1)*(a+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp h' with hl|hr
  · exact Or.inr (Or.inr (sub_eq_zero.mp hl))
  · exact Or.inl (eq_neg_of_add_eq_zero_left hr)

theorem one_add_nn {a : ℂ} (h : RealSign a) : RealNN (1+a) := by
  rcases h with (rfl|rfl|rfl) <;> norm_num [RealNN]

theorem even_pow {a : ℂ} (h : RealSign a) {k : ℕ} (hk : 0<k) :
    a^(2*k)=0 ∨ a^(2*k)=1 := by
  rcases h with (rfl|rfl|rfl)
  · right
    simp [pow_mul]
  · left
    exact zero_pow (by omega)
  · right
    exact one_pow _

end RealSign

/-- X times the formal derivative commutes with rescaling X. -/
theorem rescale_X_logDerivative (z : ℂ) (f : ℂ⟦X⟧) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.rescale z f) =
      PowerSeries.rescale z (PowerSeries.X*PowerSeries.derivative f) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_rescale,pow_zero,mul_zero]
  | succ n =>
    simp only [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,PowerSeries.coeff_rescale]
    ring

theorem coe_comp_linear_eq_rescale (P : ℂ[X]) (z : ℂ) :
    (P.comp (C z*X) : ℂ⟦X⟧) = PowerSeries.rescale z (P : ℂ⟦X⟧) := by
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe,Polynomial.comp_C_mul_X_coeff,PowerSeries.coeff_rescale,Polynomial.coeff_coe,mul_comm]

section Actual

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem real_order_two_prime_value {I : F[X]} {h : ℕ} {χ : RayGroup I h →* ℂ}
    (hχsq : χ^2=1) (P : F[X]) : RealSign (rayPrimeValue I χ P) := by
  by_cases hP : P.Monic ∧ IsCoprime I P
  · rw [rayPrimeValue,dite_eq_left hP]
    apply RealSign.of_sq_eq_one
    change (χ^2) (rayLabel I h ⟨P,hP⟩)=1
    rw [hχsq,MonoidHom.one_apply]
  · exact Or.inr (Or.inl (dite_eq_right hP))

private theorem realTwist_moment_sum {I : F[X]} {h n : ℕ} (χ : RayGroup I h →* ℂ)
    (z : ℂ) (hn : 0<n) :
    (Fintype.card F : ℂ)^n+z^n*rayPrimeMoment I χ n =
      ∑ P ∈ completePrimes F n, (P.natDegree : ℂ)*
        (1+z^n*rayPrimeValue I χ P^(n/P.natDegree)) := by
  have hs : (∑ P ∈ completePrimes F n, (P.natDegree : ℂ)) = (Fintype.card F : ℂ)^n := by
    exact_mod_cast (sum_completePrime_degrees (F := F) hn)
  rw [← hs,rayPrimeMoment_eq_complete_sum χ hn,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun P _ => by ring

/-- Each real twisted prime contributes a nonnegative term. -/
theorem real_twist_moment_nonneg {I : F[X]} {h n : ℕ} {χ : RayGroup I h →* ℂ}
    (hχsq : χ^2=1) {z : ℂ} (hz : z^2=1) (hn : 0<n) :
    RealNN ((Fintype.card F : ℂ)^n+z^n*rayPrimeMoment I χ n) := by
  rw [realTwist_moment_sum χ z hn]
  apply RealNN.sum
  intro P _
  have hD : RealNN (P.natDegree : ℂ) := by simp [RealNN]
  exact hD.mul (((RealSign.of_sq_eq_one hz).pow n).mul
    ((real_order_two_prime_value hχsq P).pow _)).one_add_nn

/-- At every positive even degree the single prime X has a positive
local contribution, whether or not it divides the fixed modulus. -/
theorem real_twist_moment_even_positive {I : F[X]} {h k : ℕ} {χ : RayGroup I h →* ℂ}
    (hχsq : χ^2=1) {z : ℂ} (hz : z^2=1) (hk : 0<k) :
    0<((Fintype.card F : ℂ)^(2*k)+z^(2*k)*rayPrimeMoment I χ (2*k)).re := by
  have hn : 0<2*k := by omega
  rw [realTwist_moment_sum χ z hn,Complex.re_sum]
  have hX : (X : F[X]) ∈ completePrimes F (2*k) :=
    (mem_completePrimes hn).mpr ⟨monic_X,irreducible_X,by simp⟩
  have hp : 0<(((X : F[X]).natDegree : ℂ)*
      (1+z^(2*k)*rayPrimeValue I χ X^(2*k/(X : F[X]).natDegree))).re := by
    have hz' : z^(2*k)=1 := by rw [pow_mul,hz,one_pow]
    rw [hz',natDegree_X,Nat.div_one,Nat.cast_one,one_mul,one_mul]
    rcases (real_order_two_prime_value hχsq (X : F[X])).even_pow hk with hh|hh <;>
      rw [hh] <;> norm_num
  refine hp.trans_le (single_le_sum
    (f := fun P : F[X] => ((P.natDegree : ℂ)*
      (1+z^(2*k)*rayPrimeValue I χ P^(2*k/P.natDegree))).re) (fun P _ => ?_) hX)
  have hD : RealNN (P.natDegree : ℂ) := by simp [RealNN]
  exact (hD.mul (((RealSign.of_sq_eq_one hz).pow _).mul
    ((real_order_two_prime_value hχsq P).pow _)).one_add_nn).2

/-- The real order-two twisted L-polynomial does not cancel the pole
at q⁻¹. Its formal logarithmic derivative is the exact twisted one. -/
theorem real_twist_rayLPolynomial_nonzero {I : F[X]} (hI : I.Monic) {h : ℕ}
    {χ : RayGroup I h →* ℂ} (hχ : χ≠1) (hχsq : χ^2=1)
    {z : ℂ} (hz : z^2=1) :
    ((rayLPolynomial χ).comp (C z*X)).eval ((Fintype.card F : ℂ)⁻¹)≠0 := by
  let L := rayLPolynomial χ
  let Lz := L.comp (C z*X)
  let lam n := z^n*rayPrimeMoment I χ n
  have hq : 0<(Fintype.card F : ℝ) := by positivity
  have hL₀ : L.coeff 0=1 := (coeff_rayLPolynomial hI hχ 0).trans (rayCoefficient_zero I χ)
  have hLz₀ : Lz.coeff 0=1 := by
    rw [show Lz=L.comp (C z*X) from rfl,comp_C_mul_X_coeff,pow_zero,mul_one,hL₀]
  have hLam₀ : lam 0=0 := by simp [lam,rayPrimeMoment]
  have hLog : PowerSeries.X*PowerSeries.derivative (Lz : ℂ⟦X⟧) =
      PowerSeries.mk lam*(Lz : ℂ⟦X⟧) := by
    rw [show Lz=L.comp (C z*X) from rfl,coe_comp_linear_eq_rescale,rescale_X_logDerivative,
      rayLPolynomial_logDerivative hI hχ,map_mul,PowerSeries.rescale_mk]
  have hNN (n : ℕ) (hn : 0<n) : RealNN (((Fintype.card F : ℝ) : ℂ)^n+lam n) := by
    simpa only [Complex.ofReal_natCast] using real_twist_moment_nonneg hχsq hz hn
  have hPos (N : ℕ) : ∃ n>N, 0<((((Fintype.card F : ℝ) : ℂ)^n)+lam n).re := by
    refine ⟨2*(N+1),by omega,?_⟩
    simpa only [Complex.ofReal_natCast] using real_twist_moment_even_positive hχsq hz (Nat.succ_pos N)
  change Lz.eval ((Fintype.card F : ℂ)⁻¹)≠0
  rw [← Complex.ofReal_natCast]
  exact real_positive_pole_not_cancelled hq Lz hLz₀ lam hLam₀ hLog hNN hPos

/-- Strict q-disk bound for every inverse root of an actual nontrivial
ray L-polynomial with the data fixed. It gives no uniform gap as
the modulus or the top cutoff grows. -/
theorem norm_rayInverseRoot_lt {I : F[X]} (hI : I.Monic)
    {h : ℕ} {χ : RayGroup I h →* ℂ} (hχ : χ≠1)
    {a : ℂ} (ha : a ∈ (rayLPolynomial χ).reverse.roots) :
    ‖a‖ < (Fintype.card F : ℝ) := by
  by_contra! hge
  have haQ := (norm_rayInverseRoot_le hI hχ ha).antisymm hge
  obtain ⟨hχsq,hzsq⟩ := boundary_inverseRoot_forces_real_twist hI hχ ha haQ
  let Q := (Fintype.card F : ℂ)
  let z := Q/a
  let L := rayLPolynomial χ
  have hq : 0<(Fintype.card F : ℝ) := by positivity
  have hQ : Q≠0 := by dsimp only [Q]; exact_mod_cast Fintype.card_ne_zero
  have ha0 : a≠0 := norm_pos_iff.mp (haQ ▸ hq)
  have hL₀ : L.coeff 0=1 := (coeff_rayLPolynomial hI hχ 0).trans (rayCoefficient_zero I χ)
  have hEval : L.eval a⁻¹=0 := by
    rw [← inverseRootFactors_reverse_roots hL₀,inverseRootFactors,eval_multiset_prod,Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a,ha,by simp [ha0]⟩)
  apply real_twist_rayLPolynomial_nonzero hI hχ hχsq (z := z) hzsq
  rw [eval_comp,eval_mul,eval_C,eval_X]
  have he : z*Q⁻¹=a⁻¹ := by dsimp only [z]; field_simp
  rw [he]
  exact hEval

end Actual

end

end OddTwin.PrimeJetRealBoundary
