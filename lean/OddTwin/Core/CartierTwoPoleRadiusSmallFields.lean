module

public import OddTwin.Core.CartierKloostermanFiberBounds

import Mathlib.Tactic

/-!
# New unconditional square-root cases for the exact two-pole ray

The elementary centered-fiber bounds improve the general reciprocal
radius for the normalized two-linear-pole family. They give the true
square-root radius over every finite field of cardinality seven or
nine. Neither ordinary short anchors nor arbitrary finite conductors
are included.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial BigOperators Classical
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments
open OddTwin.CartierTwoPoleRows OddTwin.CartierTwoPoleCoefficients OddTwin.CartierTwoPoleRadius
open OddTwin.CartierKloostermanFiberBounds
open OddTwin.CartierLogRayCharacter (rayPrimeValue_twistedLog)
open OddTwin.CartierCanonicalLogMaskFourier (residueLogChar)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase)
open OddTwin.CartierSmoothPrimeSlots (usablePrimes mem_usablePrimes_iff)
open OddTwin.CartierRayRootPrimeBound (norm_usableRayPrimeSum_mul_le_of_roots)

namespace OddTwin.CartierTwoPoleRadiusSmallFields

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

abbrev twoPoleTrace (φ : AddChar F ℂ) (k : F[X]) : ℂ :=
  kloostermanSum φ (-k.eval 0) (k.eval 1)

/-- The quadratic part of the actual ray suffices for the root
bound; the other root equals one. -/
theorem twoPole_inverseRoot_norm_le_of_quadratic (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) {r : ℝ} (hr : 1≤r)
    (hquad : ∀ v : ℂ, v^2+((twoPoleTrace φ k).re:ℂ)*v+(Fintype.card F:ℂ)=0 → ‖v‖≤r)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤r := by
  by_cases hz : w=0
  · rw [hz,norm_zero]
    exact zero_le_one.trans hr
  rcases twoPole_normalized_root_equation φ hφ k h₀ h₁ hz hw with h1|he
  · simpa only [h1,norm_one] using hr
  · let z := polePhaseScale φ (-k.eval 0) (k.eval 1)
    let K := twoPoleTrace φ k
    have hi : K.im=0 := kloostermanSum_im φ _ _
    have hq : (w/z)^2+(K.re:ℂ)*(w/z)+(Fintype.card F:ℂ)=0 := by
      rw [complex_eq_realCast_of_im_zero hi]
      exact he
    have hb := hquad (w/z) hq
    rwa [norm_div,show ‖z‖=1 from φ.norm_apply _,div_one] at hb

/-- In the trace range every actual reciprocal root other than the
trivial root has exactly square-root norm. The zero case is excluded
by the constant-one Euler polynomial. -/
theorem twoPole_inverseRoot_eq_one_or_norm_eq_sqrt_of_trace_sq
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    (htrace : ‖twoPoleTrace φ k‖^2≤4*(Fintype.card F : ℝ))
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    w=1 ∨ ‖w‖=Real.sqrt (Fintype.card F : ℝ) := by
  let L := rayLPolynomial (twoPoleLogRay φ k)
  have hL : L≠0 := by
    have he : L.eval 0=1 := by
      rw [show L=rayLPolynomial (twoPoleLogRay φ k) from rfl,
        twoPoleLogRay_LPolynomial_eq φ hφ k h₀ h₁]
      simp
    intro h
    rw [h,eval_zero] at he
    exact zero_ne_one he
  have hw₀ : w≠0 := by
    intro h
    have he : L.reverse.eval w=0 := isRoot_of_mem_roots hw
    rw [h] at he
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse] at he
    exact (leadingCoeff_ne_zero.mpr hL) he
  rcases twoPole_normalized_root_equation φ hφ k h₀ h₁ hw₀ hw with h|he
  · exact Or.inl h
  · right
    let z := polePhaseScale φ (-k.eval 0) (k.eval 1)
    let K := twoPoleTrace φ k
    have hi : K.im=0 := kloostermanSum_im φ _ _
    have hh : (w/z)^2+(K.re:ℂ)*(w/z)+((Fintype.card F:ℝ):ℂ)=0 := by
      rw [complex_eq_realCast_of_im_zero hi,Complex.ofReal_natCast]
      exact he
    change ‖K‖^2≤4*(Fintype.card F:ℝ) at htrace
    rw [norm_eq_abs_re_of_im_zero hi,sq_abs] at htrace
    have hN := norm_quadratic_root_eq_sqrt_of_trace hh htrace
    rwa [norm_div,show ‖z‖=1 from φ.norm_apply _,div_one] at hN

theorem twoPole_inverseRoot_norm_le_sqrt_of_trace_sq (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0)
    (htrace : ‖twoPoleTrace φ k‖^2≤4*(Fintype.card F : ℝ))
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤Real.sqrt (Fintype.card F : ℝ) := by
  rcases twoPole_inverseRoot_eq_one_or_norm_eq_sqrt_of_trace_sq φ hφ k h₀ h₁ htrace hw with h|h
  · have hqN : 1≤Fintype.card F := Nat.succ_le_of_lt (Fintype.card_pos (α := F))
    have hq : (1:ℝ)≤(Fintype.card F:ℝ) := by exact_mod_cast hqN
    rw [h,norm_one]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
  · exact h.le

/-- In odd characteristic the centered fibers give the radius
q/sqrt(2) in this exact family, written as sqrt(q²/2). -/
theorem twoPole_inverseRoot_norm_le_sqrt_half_card_sq (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (h₂ : (2:F)≠0)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤Real.sqrt ((Fintype.card F : ℝ)^2/2) := by
  let q : ℝ := Fintype.card F
  have hqN : 2≤Fintype.card F := Fintype.one_lt_card
  have hq : 2≤q := by
    change (2:ℝ)≤(Fintype.card F:ℝ)
    exact_mod_cast hqN
  have hq₀ : 0<q := by linarith
  have hs : Real.sqrt q≤Real.sqrt (q^2/2) := Real.sqrt_le_sqrt (by
    nlinarith only [mul_nonneg hq₀.le (sub_nonneg.mpr hq)])
  have hr : (1:ℝ)≤Real.sqrt (q^2/2) := by
    have ht : 1≤Real.sqrt q := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1≤q by linarith)
    exact ht.trans hs
  apply twoPole_inverseRoot_norm_le_of_quadratic φ hφ k h₀ h₁ hr _ hw
  intro v hv
  have hi : (twoPoleTrace φ k).im=0 := kloostermanSum_im φ _ _
  have hK : |(twoPoleTrace φ k).re|≤Real.sqrt (q^2/2) := by
    rw [← norm_eq_abs_re_of_im_zero hi]
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      (norm_kloostermanSum_sq_le_half_card_sq φ hφ h₂ (neg_ne_zero.mpr h₀) (k.eval 1))
  have hv' : v^2+((twoPoleTrace φ k).re:ℂ)*v+(q:ℂ)=0 := by
    simpa only [q,Complex.ofReal_natCast] using hv
  exact (norm_quadratic_root_le_max hq₀ hv').trans (max_le hK hs)

/-- The characteristic-three elementary trace bound transports all
the way to the actual reciprocal roots, for any finite field of
that characteristic. -/
theorem twoPole_inverseRoot_norm_le_two_thirds_or_sqrt (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (h₃ : (3:F)=0)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤max (2*(Fintype.card F : ℝ)/3) (Real.sqrt (Fintype.card F : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hqN : 1≤Fintype.card F := Nat.succ_le_of_lt (Fintype.card_pos (α := F))
  have hq : 1≤q := by
    change (1:ℝ)≤(Fintype.card F:ℝ)
    exact_mod_cast hqN
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  have ht : 1≤Real.sqrt q := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
  apply twoPole_inverseRoot_norm_le_of_quadratic φ hφ k h₀ h₁
    (ht.trans (le_max_right (2*q/3) (Real.sqrt q))) _ hw
  intro v hv
  have hK : |(twoPoleTrace φ k).re|≤2*q/3 := by
    rw [← norm_eq_abs_re_of_im_zero (kloostermanSum_im φ _ _)]
    exact norm_kloostermanSum_le_two_thirds_card h₃ φ hφ (neg_ne_zero.mpr h₀) (k.eval 1)
  have hv' : v^2+((twoPoleTrace φ k).re:ℂ)*v+(q:ℂ)=0 := by
    simpa only [q,Complex.ofReal_natCast] using hv
  exact (norm_quadratic_root_le_max hq₀ hv').trans (max_le (hK.trans (le_max_left _ _))
    (le_max_right _ _))

theorem twoPole_trace_sq_le_of_card_seven (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (hcard : Fintype.card F=7) :
    ‖twoPoleTrace φ k‖^2≤4*(Fintype.card F : ℝ) := by
  have h7 : (7:F)=0 := by simpa only [hcard,Nat.cast_ofNat] using Nat.cast_card_eq_zero F
  have h₂ : (2:F)≠0 := by
    intro hz
    apply (one_ne_zero : (1:F)≠0)
    calc
      _ = (7:F)-3*2 := by norm_num
      _ = _ := by rw [h7,hz,mul_zero,sub_self]
  have hb := norm_kloostermanSum_sq_le_half_card_sq φ hφ h₂ (neg_ne_zero.mpr h₀) (k.eval 1)
  exact hb.trans (by rw [hcard]; norm_num)

theorem twoPole_trace_sq_le_of_card_nine (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (hcard : Fintype.card F=9) :
    ‖twoPoleTrace φ k‖^2≤4*(Fintype.card F : ℝ) := by
  have h9 : (9:F)=0 := by simpa only [hcard,Nat.cast_ofNat] using Nat.cast_card_eq_zero F
  have h3sq : (3:F)*3=0 := by
    calc
      _ = (9:F) := by norm_num
      _ = _ := h9
  have h₃ : (3:F)=0 := mul_self_eq_zero.mp h3sq
  have hb := norm_kloostermanSum_le_two_thirds_card h₃ φ hφ (neg_ne_zero.mpr h₀) (k.eval 1)
  have hm := pow_le_pow_left₀ (norm_nonneg _) hb 2
  exact hm.trans (by rw [hcard]; norm_num)

/-- The first new unconditional odd-field square-root case. -/
theorem twoPole_inverseRoot_norm_le_sqrt_of_card_seven (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (hcard : Fintype.card F=7)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤Real.sqrt (Fintype.card F : ℝ) :=
  twoPole_inverseRoot_norm_le_sqrt_of_trace_sq φ hφ k h₀ h₁
    (twoPole_trace_sq_le_of_card_seven φ hφ k h₀ hcard) hw

/-- The first nonprime extension of the ternary field is handled
without assuming the bound over the prime field covers its characters. -/
theorem twoPole_inverseRoot_norm_le_sqrt_of_card_nine (φ : AddChar F ℂ) (hφ : φ≠1)
    (k : F[X]) (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (hcard : Fintype.card F=9)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    ‖w‖≤Real.sqrt (Fintype.card F : ℝ) :=
  twoPole_inverseRoot_norm_le_sqrt_of_trace_sq φ hφ k h₀ h₁
    (twoPole_trace_sq_le_of_card_nine φ hφ k h₀ hcard) hw

theorem twoPole_inverseRoot_exact_of_card_seven_or_nine
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (hq : Fintype.card F=7 ∨ Fintype.card F=9)
    {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
    w=1 ∨ ‖w‖=Real.sqrt (Fintype.card F : ℝ) := by
  apply twoPole_inverseRoot_eq_one_or_norm_eq_sqrt_of_trace_sq φ hφ k h₀ h₁ _ hw
  exact hq.elim (twoPole_trace_sq_le_of_card_seven φ hφ k h₀)
    (twoPole_trace_sq_le_of_card_nine φ hφ k h₀)

/-- The small-field upgrade controls the actual eligible prime sum
with the literal exclusion polynomial rather than a model count. -/
theorem norm_twoPole_logPrimeSum_mul_le_of_card_seven_or_nine
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X])
    (h₀ : k.eval 0≠0) (h₁ : k.eval 1≠0) (hq : Fintype.card F=7 ∨ Fintype.card F=9)
    {E : F[X]} (hE : E≠0) {d : ℕ} (hd : 0<d) :
    (d:ℝ)*‖∑ P ∈ usablePrimes E d,
      logPhase polePair polePair_monic (residueLogChar φ polePair k) P‖ ≤
      4*(Real.sqrt (Fintype.card F:ℝ))^d+2*(Fintype.card F:ℝ)^(d/2)+E.natDegree := by
  have hr {w : ℂ} (hw : w ∈ (rayLPolynomial (twoPoleLogRay φ k)).reverse.roots) :
      ‖w‖≤Real.sqrt (Fintype.card F : ℝ) := by
    rcases hq with h7|h9
    · exact twoPole_inverseRoot_norm_le_sqrt_of_card_seven φ hφ k h₀ h₁ h7 hw
    · exact twoPole_inverseRoot_norm_le_sqrt_of_card_nine φ hφ k h₀ h₁ h9 hw
  have hR := norm_usableRayPrimeSum_mul_le_of_roots twoPoleConductor_monic hE
    (twoPoleLogRay_ne_one φ hφ k h₀) hd (Real.sqrt_nonneg _) (fun _ hw => hr hw)
  have hs : (∑ P ∈ usablePrimes E d, rayPrimeValue twoPoleConductor (twoPoleLogRay φ k) P) =
      ∑ P ∈ usablePrimes E d, logPhase polePair polePair_monic (residueLogChar φ polePair k) P := by
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [twoPoleLogRay,rayPrimeValue_twistedLog,rayPrimeValue,
      dite_eq_left ⟨(mem_usablePrimes_iff.mp hP).1,isCoprime_one_left⟩,MonoidHom.one_apply,mul_one]
  simpa only [hs,twoPoleConductor_natDegree,add_zero,Nat.cast_ofNat] using hR

end

end OddTwin.CartierTwoPoleRadiusSmallFields
