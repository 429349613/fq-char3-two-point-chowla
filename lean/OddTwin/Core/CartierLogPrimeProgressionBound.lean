module

public import OddTwin.Core.CartierRayRootPrimeBound
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-!
# Conditional canonical prime-progression estimate for the actual short block

The actual finite residue/top indicator has multiplicative Fourier
norm one. Each Fourier term is a genuine nonprincipal twist of the
canonical log phase on the full ray label. Only the explicit
reciprocal-root bound on those actual twists is analytic input;
the degree cost, powers of smaller primes and fixed omitted primes
are retained quantitatively.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.PrimeJetRayLabels
open OddTwin.PrimeJetRayMoments (rayPrimeValue)
open OddTwin.CartierSmoothPrimeSlots (usablePrimes mem_usablePrimes_iff)
open OddTwin.CartierTwoSlotLogProgressionReduction (shortPrimeBlock logPhase)
open OddTwin.CartierCanonicalLogMaskFourier (residueLogChar)
open OddTwin.CartierLogRayCharacter OddTwin.CartierRayRootPrimeBound

noncomputable section

namespace OddTwin.CartierLogPrimeProgressionBound

/-- Fix the actual dual through an abstract finite commutative
group, so all group instances used by the Fourier API are coherent
when specialized to the concrete product ray group. -/
abbrev RayDual (G : Type*) [CommGroup G] := AddChar (Additive G) ℂ

@[instance_reducible] def rayDualFintype (G : Type*) [CommGroup G] [Fintype G] :
    Fintype (RayDual G) := inferInstance

attribute [local instance] rayDualFintype

section Fourier

variable {G : Type*} [CommGroup G] [Fintype G]

/-- The same additive-dual character, viewed multiplicatively on
the actual finite ray group. -/
def toRayHom (η : RayDual G) : G →* ℂ where
  toFun g := η (Additive.ofMul g)
  map_one' := η.map_zero_eq_one
  map_mul' x y := η.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)

/-- Exact Fourier coefficient of a single target label. -/
def rayTargetCoeff (a : G) (η : RayDual G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * η (Additive.ofMul a⁻¹)

theorem ray_label_indicator_fourier (g a : G) :
    (if g=a then (1 : ℂ) else 0) =
      ∑ η : RayDual G, rayTargetCoeff a η * toRayHom η g := by
  have hG : (Fintype.card G : ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hZ : Additive.ofMul (a⁻¹*g) = (0 : Additive G) ↔ g=a := by
    change a⁻¹*g=1 ↔ g=a
    constructor
    · intro hh
      simpa [← mul_assoc] using congrArg (fun w : G => a*w) hh
    · rintro rfl
      exact inv_mul_cancel _
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ η : RayDual G, η (Additive.ofMul (a⁻¹*g)) := by
      rw [AddChar.sum_apply_eq_ite]
      have hc : Fintype.card (Additive G)=Fintype.card G :=
        (Fintype.card_congr (Additive.ofMul : G ≃ Additive G)).symm
      by_cases hg : g=a
      · rw [ite_eq_left hg,ite_eq_left (hZ.mpr hg),hc,inv_mul_cancel₀ hG]
      · rw [ite_eq_right hg,ite_eq_right (mt hZ.mp hg),mul_zero]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      change _ = ((Fintype.card G : ℂ)⁻¹ * η (Additive.ofMul a⁻¹))*η (Additive.ofMul g)
      rw [show Additive.ofMul (a⁻¹*g) = Additive.ofMul a⁻¹ + Additive.ofMul g by rfl,
        η.map_add_eq_mul,mul_assoc]

/-- The true one-label projection has Fourier norm one. -/
theorem rayTargetCoeff_norm_sum (a : G) :
    (∑ η : RayDual G, ‖rayTargetCoeff a η‖) = 1 := by
  have hc : (Fintype.card G : ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [rayTargetCoeff,norm_mul,norm_inv,Complex.norm_natCast,AddChar.norm_apply,mul_one,
    Finset.sum_const,Finset.card_univ,AddChar.card_eq,nsmul_eq_mul]
  rw [← Fintype.card_congr (Additive.ofMul : G ≃ Additive G)]
  exact mul_inv_cancel₀ hc

end Fourier

section Actual

variable {F : Type*} [Field F] [Fintype F]

/-- Finite Fourier expansion of the true short prime block, not a
law inferred from prime counts. All exclusions are retained in
the actual eligible prime set. -/
theorem shortLogPrimeSum_eq_ray_fourier {B I E : F[X]} (hB : B.Monic)
    (φ : AddChar F ℂ) (k : F[X]) {d top : ℕ} (P₀ : M F d)
    (hI : IsCoprime I P₀.val) (hIE : I ∣ E) (ht : top≤d)
    [Fintype (RayGroup I top)] :
    (∑ P ∈ shortPrimeBlock E I P₀ top, logPhase B hB (residueLogChar φ B k) P) =
      ∑ η : RayDual (RayGroup I top),
        rayTargetCoeff (labelOfDegree I top d ⟨P₀,hI⟩) η *
          ∑ P ∈ usablePrimes E d, rayPrimeValue (B^2*I) (twistedLogRayChar (I := I) (h := top) hB φ k (toRayHom (G := RayGroup I top) η)) P := by
  let a₀ := labelOfDegree I top d ⟨P₀,hI⟩
  let A := usablePrimes E d
  change (∑ P ∈ shortPrimeBlock E I P₀ top, logPhase B hB (residueLogChar φ B k) P) =
    ∑ η : RayDual (RayGroup I top), rayTargetCoeff a₀ η *
      ∑ P ∈ A, rayPrimeValue (B^2*I) (twistedLogRayChar (I := I) (h := top) hB φ k (toRayHom (G := RayGroup I top) η)) P
  rw [shortPrimeBlock,Finset.sum_filter]
  calc
    _ = ∑ P ∈ A, ∑ η : RayDual (RayGroup I top),
        rayTargetCoeff a₀ η *
          rayPrimeValue (B^2*I) (twistedLogRayChar (I := I) (h := top) hB φ k (toRayHom (G := RayGroup I top) η)) P := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have hp := mem_usablePrimes_iff.mp hP
      have hunit : IsCoprime I P :=
        (hp.2.1.coprime_iff_not_dvd.mpr (fun h => hp.2.2.2 (h.trans hIE))).symm
      let Pm : M F d := ⟨P,hp.1,hp.2.2.1⟩
      let aP := labelOfDegree I top d ⟨Pm,hunit⟩
      have he : (I ∣ P-P₀.val ∧ P-P₀.val ∈ V F (d-top)) ↔ aP=a₀ :=
        (labelOfDegree_eq_iff ht ⟨Pm,hunit⟩ ⟨P₀,hI⟩).symm
      have hh : (if aP=a₀ then logPhase B hB (residueLogChar φ B k) P else 0) =
          (if aP=a₀ then (1:ℂ) else 0)*logPhase B hB (residueLogChar φ B k) P := by
        split <;> simp
      have hδ : (if aP=a₀ then (1:ℂ) else 0) =
          ∑ η : RayDual (RayGroup I top), rayTargetCoeff a₀ η*toRayHom η aP := by
        by_cases heq : aP=a₀
        · simpa only [ite_eq_left heq] using ray_label_indicator_fourier (G := RayGroup I top) aP a₀
        · simpa only [ite_eq_right heq] using ray_label_indicator_fourier (G := RayGroup I top) aP a₀
      calc
        _ = (if aP=a₀ then logPhase B hB (residueLogChar φ B k) P else 0) :=
          if_congr he rfl rfl
        _ = (if aP=a₀ then (1:ℂ) else 0)*logPhase B hB (residueLogChar φ B k) P := hh
        _ = (∑ η : RayDual (RayGroup I top), rayTargetCoeff a₀ η*toRayHom η aP) *
            logPhase B hB (residueLogChar φ B k) P :=
          congrArg (fun z : ℂ => z*logPhase B hB (residueLogChar φ B k) P) hδ
        _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [rayPrimeValue_twistedLog,rayPrimeValue,dite_eq_left ⟨hp.1,hunit⟩]
          change rayTargetCoeff a₀ η * toRayHom η aP * logPhase B hB (residueLogChar φ B k) P =
            rayTargetCoeff a₀ η * (logPhase B hB (residueLogChar φ B k) P * toRayHom η aP)
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Conditional conductor-sensitive prime progression estimate.
The root bound is needed for the actual nonprincipal twists by
the short label, and the true extra omissions cost at most deg E
after multiplying by d. -/
theorem norm_shortLogPrimeSum_mul_le_of_roots {B I E : F[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E≠0) (hd : 0<d) (ht : top≤d)
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X]) (hk : ¬ B ∣ k)
    (P₀ : M F d) (hP₀ : IsCoprime I P₀.val)
    {r : ℝ} (hr : 0≤r)
    (hR : ∀ η : RayDual (RayGroup I top),
      ∀ a ∈ (rayLPolynomial (twistedLogRayChar (I := I) (h := top) hB φ k (toRayHom (G := RayGroup I top) η))).reverse.roots, ‖a‖≤r) :
    (d : ℝ)*‖∑ P ∈ shortPrimeBlock E I P₀ top, logPhase B hB (residueLogChar φ B k) P‖ ≤
      ((2*B.natDegree+I.natDegree+top : ℕ) : ℝ)*r^d+
        2*(Fintype.card F : ℝ)^(d/2)+E.natDegree := by
  let : Fintype (RayGroup I top) := rayGroupFintype hI top
  let J := B^2*I
  have hJ : J.Monic := (hB.pow 2).mul hI
  have hdJ : J.natDegree=2*B.natDegree+I.natDegree := by
    dsimp only [J]
    rw [(hB.pow 2).natDegree_mul hI,hB.natDegree_pow]
  let C : ℝ := ((2*B.natDegree+I.natDegree+top : ℕ) : ℝ)*r^d+
    2*(Fintype.card F : ℝ)^(d/2)+E.natDegree
  let a₀ := labelOfDegree I top d ⟨P₀,hP₀⟩
  let S (η : RayDual (RayGroup I top)) :=
    ∑ P ∈ usablePrimes E d, rayPrimeValue J (twistedLogRayChar (I := I) (h := top) hB φ k (toRayHom (G := RayGroup I top) η)) P
  have hS (η) : (d : ℝ)*‖S η‖≤C := by
    have hn := twistedLogRayChar_ne_one φ hφ hB hs hb hBI hk (toRayHom (G := RayGroup I top) η)
    have hh := norm_usableRayPrimeSum_mul_le_of_roots hJ hE hn hd hr (hR η)
    rwa [hdJ] at hh
  rw [shortLogPrimeSum_eq_ray_fourier hB φ k P₀ hP₀ hIE ht]
  change (d : ℝ)*‖∑ η, rayTargetCoeff a₀ η*S η‖≤C
  calc
    _ ≤ (d : ℝ)*∑ η, ‖rayTargetCoeff a₀ η*S η‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ η, ‖rayTargetCoeff a₀ η‖*((d : ℝ)*‖S η‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [norm_mul]
      ring
    _ ≤ ∑ η, ‖rayTargetCoeff a₀ η‖*C :=
      Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (hS η) (norm_nonneg _)
    _ = C := by
      rw [← Finset.sum_mul]
      rw [rayTargetCoeff_norm_sum (G := RayGroup I top) a₀,one_mul]

/-- Normalized weighted progression transfer for a genuinely
nonempty block. The denominator is the actual block count, not
an unconditional prime-count substitute. -/
theorem norm_shortLogPrimeMean_le_of_roots {B I E : F[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E≠0) (hd : 0<d) (ht : top≤d)
    (φ : AddChar F ℂ) (hφ : φ≠1) (k : F[X]) (hk : ¬ B ∣ k)
    (P₀ : M F d) (hP₀ : IsCoprime I P₀.val) (hBlock : (shortPrimeBlock E I P₀ top).Nonempty)
    {r : ℝ} (hr : 0≤r)
    (hR : ∀ η : RayDual (RayGroup I top),
      ∀ a ∈ (rayLPolynomial (twistedLogRayChar (I := I) (h := top) hB φ k
        (toRayHom (G := RayGroup I top) η))).reverse.roots, ‖a‖≤r) :
    ‖((shortPrimeBlock E I P₀ top).card : ℂ)⁻¹ *
        ∑ P ∈ shortPrimeBlock E I P₀ top, logPhase B hB (residueLogChar φ B k) P‖ ≤
      (((2*B.natDegree+I.natDegree+top : ℕ) : ℝ)*r^d+
        2*(Fintype.card F : ℝ)^(d/2)+E.natDegree) /
        ((d : ℝ)*(shortPrimeBlock E I P₀ top).card) := by
  have hD : (0 : ℝ)<d := by exact_mod_cast hd
  have hcard : (0 : ℝ)<(shortPrimeBlock E I P₀ top).card := by
    exact_mod_cast Finset.card_pos.mpr hBlock
  have h := norm_shortLogPrimeSum_mul_le_of_roots hB hs hb hI hBI hIE hE hd ht
    φ hφ k hk P₀ hP₀ hr hR
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  apply (le_div_iff₀ (mul_pos hD hcard)).mpr
  calc
    _ = (d : ℝ)*‖∑ P ∈ shortPrimeBlock E I P₀ top, logPhase B hB (residueLogChar φ B k) P‖ := by
      field_simp
    _ ≤ _ := h

end Actual

end OddTwin.CartierLogPrimeProgressionBound
