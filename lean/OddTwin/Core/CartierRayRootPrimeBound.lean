module

public import OddTwin.Core.CartierLogRayCharacter
public import OddTwin.Core.PrimeJetMomentBounds
import Mathlib.Tactic

/-!
# Conductor-sensitive prime-sum bound conditional on a root radius

The actual ray prime-power moments are separated into degree-d
primes and the genuine lower prime powers. An explicit root radius
gives a bound with the actual L-polynomial degree plus only a
proper-divisor error. Fixed extra prime omissions have their
literal degree cost. A fixed-data strict-q radius is not replaced
by a uniform square-root-q premise here.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetInverseRoots
open OddTwin.PrimeJetMomentBounds
open OddTwin.DoubleEmptyUnsharedPrime (primesAtDegree mem_primesAtDegree_iff
  excluded_prime_count_mul_lower_degree_le)
open OddTwin.CartierSmoothPrimeSlots (usablePrimes)

noncomputable section

namespace OddTwin.CartierRayRootPrimeBound

variable {F : Type*} [Field F] [Fintype F]

/-- Actual sum over degree-d primes, with the ray value extended by
zero exactly at its nonunits. -/
def degreeRayPrimeSum (J : F[X]) {top : ℕ} (χ : RayGroup J top →* ℂ) (d : ℕ) : ℂ :=
  ∑ P ∈ primesAtDegree d, rayPrimeValue J χ P

/-- Lower prime-power terms in the actual complete d-th moment. -/
def lowerRayPrimeMoment (J : F[X]) {top : ℕ} (χ : RayGroup J top →* ℂ) (d : ℕ) : ℂ :=
  ∑ P ∈ (completePrimes F d).filter (fun P => P.natDegree ≠ d),
    (P.natDegree : ℂ)*rayPrimeValue J χ P^(d/P.natDegree)

theorem degreeRayPrimeSum_mul_eq_moment_sub_lower (J : F[X]) {top d : ℕ}
    (χ : RayGroup J top →* ℂ) (hd : 0 < d) :
    (d : ℂ)*degreeRayPrimeSum J χ d = rayPrimeMoment J χ d-lowerRayPrimeMoment J χ d := by
  have hT : (completePrimes F d).filter (fun P => P.natDegree=d)=primesAtDegree d := by
    ext P
    rw [Finset.mem_filter,mem_completePrimes hd,mem_primesAtDegree_iff]
    constructor
    · rintro ⟨⟨hm,hi,_⟩,he⟩
      exact ⟨hm,he,hi⟩
    · rintro ⟨hm,hn,hi⟩
      exact ⟨⟨hm,hi,hn ▸ dvd_refl d⟩,hn⟩
  rw [rayPrimeMoment_eq_complete_sum χ hd,lowerRayPrimeMoment,
    ← Finset.sum_filter_add_sum_filter_not (completePrimes F d) (fun P => P.natDegree=d),
    add_sub_cancel_right,degreeRayPrimeSum,Finset.mul_sum]
  refine Finset.sum_congr hT.symm fun P hP => ?_
  have he := (Finset.mem_filter.mp hP).2
  rw [he,Nat.div_self hd,pow_one]

omit [Fintype F] in
private theorem proper_divisor_le_half {a d : ℕ} (hd : 0 < d) (h : a ∣ d) (hne : a≠d) :
    a ≤ d/2 := by
  obtain ⟨u,hu⟩ := h
  have h2 : 2≤u := by
    by_contra! hsmall
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl
    · simp at hu
      omega
    · exact hne (by simpa using hu.symm)
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (hu ▸ Nat.mul_le_mul_left a h2)

omit [Fintype F] in
private theorem geom_sum_le_two_pow {q : ℕ} (hq : 2≤q) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q^j) ≤ 2*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ 2*q^n+q^(n+1) := Nat.add_le_add_right ih _
        _ ≤ q^(n+1)+q^(n+1) :=
          Nat.add_le_add_right (by rw [pow_succ,mul_comm 2]; exact Nat.mul_le_mul_left _ hq) _
        _ = _ := by ring

/-- The proper-prime-power error is at most 2 q^floor(d/2), uniformly
in all finite and leading conductors. -/
theorem norm_lowerRayPrimeMoment_le {J : F[X]} (hJ : J.Monic) {top d : ℕ}
    (χ : RayGroup J top →* ℂ) (hd : 0 < d) :
    ‖lowerRayPrimeMoment J χ d‖ ≤ 2*(Fintype.card F : ℝ)^(d/2) := by
  let T := (completePrimes F d).filter (fun P => P.natDegree≠d)
  let q := Fintype.card F
  have hsmall (P : F[X]) (hP : P∈T) : P.natDegree ∈ Finset.range (d/2+1) := by
    have hp := Finset.mem_filter.mp hP
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (proper_divisor_le_half hd ((mem_completePrimes hd).mp hp.1).2.2 hp.2))
  have hsum : (∑ P ∈ T, P.natDegree) ≤ 2*q^(d/2) := by
    refine le_trans ?_ (geom_sum_le_two_pow Fintype.one_lt_card (d/2))
    rw [← Finset.sum_fiberwise_of_maps_to hsmall (fun P => P.natDegree)]
    apply Finset.sum_le_sum
    intro a _
    let U := T.filter (fun P => P.natDegree=a)
    change (∑ P ∈ U, P.natDegree) ≤ q^a
    have hU (P : F[X]) (hP : P∈U) := Finset.mem_filter.mp hP
    have hcount : (∑ P ∈ U, P.natDegree) = U.card*a := by
      rw [Finset.sum_congr rfl (fun P hP => (hU P hP).2)]
      simp
    rw [hcount]
    by_cases ha : a=0
    · simp [ha]
    · apply OddTwin.MinimalPrimeStrip.prime_family_card_mul_degree_le a (Nat.pos_of_ne_zero ha)
      intro P hP
      have hf := (mem_completePrimes hd).mp (Finset.mem_filter.mp (hU P hP).1).1
      exact ⟨⟨hf.1,(hU P hP).2⟩,hf.2.1⟩
  change ‖∑ P ∈ T, (P.natDegree : ℂ)*rayPrimeValue J χ P^(d/P.natDegree)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ P ∈ T, (P.natDegree : ℝ) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [norm_mul,norm_pow,Complex.norm_natCast]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (norm_rayPrimeValue_le_one hJ χ P))
    _ ≤ _ := by exact_mod_cast hsum

/-- The number of reciprocal roots, including multiplicity, is at
most the declared finite conductor degree plus the top cutoff. -/
theorem rayInverseRoot_count_le (J : F[X]) {top : ℕ} (χ : RayGroup J top →* ℂ) :
    (rayLPolynomial χ).reverse.roots.card ≤ J.natDegree+top := by
  apply (card_roots' _).trans
  apply (reverse_natDegree_le _).trans
  unfold rayLPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt (Finset.mem_range.mp hj))

omit [Fintype F] in
private theorem norm_root_power_sum_le (S : Multiset ℂ) (d : ℕ) {r : ℝ}
    (hR : ∀ a ∈ S, ‖a‖≤r) :
    ‖(S.map (fun a => a^d)).sum‖ ≤ (S.card : ℝ)*r^d := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      calc
        _ ≤ ‖a^d‖+‖(S.map (fun a => a^d)).sum‖ := norm_add_le _ _
        _ ≤ r^d+(S.card : ℝ)*r^d := by
          rw [norm_pow]
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hR a (by simp)) _)
            (ih fun x hx => hR x (Multiset.mem_cons_of_mem hx))
        _ = _ := add_comm _ _

/-- From a genuine reciprocal-root bound to a uniform untrimmed
prime sum. The radius hypothesis must be supplied for the actual
character, including when the modulus grows or the progression
has very short free windows. -/
theorem norm_degreeRayPrimeSum_mul_le_of_roots {J : F[X]} (hJ : J.Monic)
    {top d : ℕ} {χ : RayGroup J top →* ℂ} (hχ : χ≠1) (hd : 0<d)
    {r : ℝ} (hr : 0≤r)
    (hR : ∀ a ∈ (rayLPolynomial χ).reverse.roots, ‖a‖≤r) :
    (d : ℝ)*‖degreeRayPrimeSum J χ d‖ ≤ ((J.natDegree+top : ℕ) : ℝ)*r^d+
      2*(Fintype.card F : ℝ)^(d/2) := by
  have hm : ‖rayPrimeMoment J χ d‖ ≤ ((J.natDegree+top : ℕ) : ℝ)*r^d := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [rayPrimeMoment_eq_inverseRoot_power_sum hJ hχ u,norm_neg]
    exact (norm_root_power_sum_le _ _ hR).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast rayInverseRoot_count_le J χ) (pow_nonneg hr _))
  rw [← Complex.norm_natCast (n := d),← norm_mul,degreeRayPrimeSum_mul_eq_moment_sub_lower J χ hd]
  exact (norm_sub_le _ _).trans (add_le_add hm (norm_lowerRayPrimeMoment_le hJ χ hd))

/-- The genuine extra omitted primes cost at most deg(E) after
multiplication by the prime degree. No independence assumption
is made about the omissions. -/
theorem norm_usableRayPrimeSum_mul_le_of_roots {J E : F[X]} (hJ : J.Monic) (hE : E≠0)
    {top d : ℕ} {χ : RayGroup J top →* ℂ} (hχ : χ≠1) (hd : 0<d)
    {r : ℝ} (hr : 0≤r)
    (hR : ∀ a ∈ (rayLPolynomial χ).reverse.roots, ‖a‖≤r) :
    (d : ℝ)*‖∑ P ∈ usablePrimes E d, rayPrimeValue J χ P‖ ≤
      ((J.natDegree+top : ℕ) : ℝ)*r^d+2*(Fintype.card F : ℝ)^(d/2)+E.natDegree := by
  let S := primesAtDegree (F := F) d
  let T := S.filter (fun P => P ∣ E)
  let f (P : F[X]) := rayPrimeValue J χ P
  have he : (∑ P ∈ usablePrimes E d, f P) = degreeRayPrimeSum J χ d-(∑ P ∈ T, f P) := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun P => P ∣ E) f
    change (∑ P ∈ T, f P)+(∑ P ∈ usablePrimes E d, f P)=degreeRayPrimeSum J χ d at h
    exact eq_sub_of_add_eq (by rw [add_comm]; exact h)
  have hT : ‖∑ P ∈ T, f P‖ ≤ (T.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _P ∈ T, (1 : ℝ) := Finset.sum_le_sum
        (fun P _ => norm_rayPrimeValue_le_one hJ χ P)
      _ = _ := by simp
  have hdeg : T.card*d≤E.natDegree := excluded_prime_count_mul_lower_degree_le S hE
    (fun P hP => let hp := mem_primesAtDegree_iff.mp hP; ⟨hp.1,hp.2.2,hp.2.1.ge⟩)
  rw [he]
  calc
    _ ≤ (d : ℝ)*(‖degreeRayPrimeSum J χ d‖+‖∑ P ∈ T, f P‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = (d : ℝ)*‖degreeRayPrimeSum J χ d‖+(d : ℝ)*‖∑ P ∈ T, f P‖ := by ring
    _ ≤ _ := add_le_add (norm_degreeRayPrimeSum_mul_le_of_roots hJ hχ hd hr hR)
      ((mul_le_mul_of_nonneg_left hT (by positivity)).trans (by exact_mod_cast (mul_comm T.card d) ▸ hdeg))

end OddTwin.CartierRayRootPrimeBound
