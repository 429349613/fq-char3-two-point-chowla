module

public import OddTwin.Core.MarkedCrossTransport
public import OddTwin.Core.DoubleEmptySmoothingTransport
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Fixed shared-prime budget for the original doubled denominators

The actual two-copy source constraints make the cross-scaled
Wronskian difference independent of the free A-row variable. Under a
short-offset degree margin, the distinct common-prime degree is too
small to contain the regular simple large-prime mass of the first
Wronskian. This recovers an unshared simple prime, without inferring it
merely from unequal moduli and without assuming joint smoothness.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.CartierWronskian (wronskian)
open OddTwin.MarkedCrossTransport (actual_transported_difference transported_wronskians)

namespace OddTwin.MarkedWronskianSharedBudget

@[expose] public section

noncomputable section

variable {F : Type*} [Field F]

theorem wronskian_sub_right (B U V : F[X]) :
    wronskian B (U-V) = wronskian B U - wronskian B V := by
  simp only [wronskian, derivative_sub]
  ring

theorem actual_scaled_wronskian_difference
    {D E₁ E₂ J₁ J₂ A C₁ C₂ Z : F[X]}
    (h₁ : E₁*A+J₁*C₁ = Z) (h₂ : E₂*A+J₂*C₂ = Z) :
    (E₂*J₁)^2 * wronskian (D*(E₁*J₂)) C₁ -
      (E₁*J₂)^2 * wronskian (D*(E₂*J₁)) C₂ =
        wronskian (D*((E₁*J₂)*(E₂*J₁))) ((E₂-E₁)*Z) := by
  have h := transported_wronskians D (E₁*J₂) (E₂*J₁) C₁ C₂
  rw [← h.1, ← h.2, ← wronskian_sub_right, actual_transported_difference h₁ h₂]

theorem common_prime_dvd_fixed_wronskian
    {P D E₁ E₂ J₁ J₂ A C₁ C₂ Z : F[X]}
    (h₁ : E₁*A+J₁*C₁ = Z) (h₂ : E₂*A+J₂*C₂ = Z)
    (hp₁ : P ∣ wronskian (D*(E₁*J₂)) C₁) (hp₂ : P ∣ wronskian (D*(E₂*J₁)) C₂) :
    P ∣ wronskian (D*((E₁*J₂)*(E₂*J₁))) ((E₂-E₁)*Z) := by
  rw [← actual_scaled_wronskian_difference (D := D) h₁ h₂]
  exact dvd_sub (dvd_mul_of_dvd_right hp₁ _) (dvd_mul_of_dvd_right hp₂ _)

theorem irreducible_not_dvd_derivative [PerfectField F] {D : F[X]} (hD : Irreducible D) :
    ¬ D ∣ D.derivative := by
  have hSep := PerfectField.separable_of_irreducible hD
  rw [Polynomial.separable_def] at hSep
  exact fun h => hD.not_isUnit (hSep.isUnit_of_dvd' dvd_rfl h)

theorem fixed_wronskian_ne_zero [PerfectField F] {D G Z : F[X]} (hD : Irreducible D)
    (hG : ¬ D ∣ G) (hZ : ¬ D ∣ Z) :
    wronskian (D*G) Z ≠ 0 := by
  intro he
  rw [wronskian,sub_eq_zero,derivative_mul] at he
  have h0 : D ∣ (D*G)*Z.derivative := dvd_mul_of_dvd_left (dvd_mul_right D G) _
  have h1 : D ∣ (D.derivative*G + D*G.derivative)*Z := he ▸ h0
  have h2 : D ∣ (D*G.derivative)*Z := dvd_mul_of_dvd_left (dvd_mul_right D _) _
  have h3 := dvd_sub h1 h2
  rw [add_mul,add_sub_cancel_right] at h3
  rcases hD.prime.dvd_mul.mp h3 with h|h
  · exact (hD.prime.dvd_mul.mp h).elim (irreducible_not_dvd_derivative hD) hG
  · exact hZ h

theorem wronskian_natDegree_le_room {d c : ℕ} (B U : F[X])
    (hd : 0 < d) (hc : 0 < c) (hB : B.natDegree ≤ d) (hU : U.natDegree ≤ c) :
    (wronskian B U).natDegree ≤ d+c-1 := by
  have h₁ := natDegree_mul_le_of_le hB (natDegree_derivative_le U)
  have h₂ := natDegree_mul_le_of_le (natDegree_derivative_le B) hU
  rw [wronskian]
  exact (natDegree_sub_le _ _).trans (max_le (h₁.trans (by omega)) (h₂.trans (by omega)))

theorem wronskian_natDegree_of_distinct_casts (B U : F[X])
    (hB : B.Monic) (hU : U.Monic) (hb : 0 < B.natDegree) (hu : 0 < U.natDegree)
    (hcast : (U.natDegree : F) ≠ (B.natDegree : F)) :
    (wronskian B U).natDegree = B.natDegree+U.natDegree-1 := by
  have hb' : B.natDegree-1+1 = B.natDegree := by omega
  have hu' : U.natDegree-1+1 = U.natDegree := by omega
  have h := OddTwin.DoubleEmptySmoothingTransport.top_wronskian_coeff
    B U (B.natDegree-1) (U.natDegree-1) (by rw [hb']) (by rw [hu'])
  rw [hb',hu',hB.coeff_natDegree,hU.coeff_natDegree,mul_one,mul_one] at h
  have hind : B.natDegree-1+(U.natDegree-1)+1 = B.natDegree+U.natDegree-1 := by omega
  rw [hind] at h
  exact le_antisymm (wronskian_natDegree_le_room B U hb hu le_rfl le_rfl)
    (le_natDegree_of_ne_zero (h.trans_ne (sub_ne_zero.mpr hcast)))

theorem fixed_wronskian_degree_cap {D E₁ E₂ J₁ J₂ Z : F[X]} {s u v z : ℕ}
    (hD : D ∈ M F s) (hE₁ : E₁ ∈ M F v) (hE₂ : E₂ ∈ M F v)
    (hJ₁ : J₁ ∈ M F u) (hJ₂ : J₂ ∈ M F u)
    (hZ : Z.natDegree ≤ z) (hv : 0 < v) :
    (wronskian (D*((E₁*J₂)*(E₂*J₁))) ((E₂-E₁)*Z)).natDegree ≤ s+2*u+3*v+z-2 := by
  have hG : (D*((E₁*J₂)*(E₂*J₁))).natDegree = s+2*u+2*v := by
    rw [Monic.natDegree_mul hD.1 ((hE₁.1.mul hJ₂.1).mul (hE₂.1.mul hJ₁.1)),
      Monic.natDegree_mul (hE₁.1.mul hJ₂.1) (hE₂.1.mul hJ₁.1),
      Monic.natDegree_mul hE₁.1 hJ₂.1, Monic.natDegree_mul hE₂.1 hJ₁.1,
      hD.2,hE₁.2,hE₂.2,hJ₁.2,hJ₂.2]
    omega
  have hE := IsMonicOfDegree.natDegree_sub_lt (R := F) hv.ne'
    (show IsMonicOfDegree E₂ v from ⟨hE₂.2,hE₂.1⟩)
    (show IsMonicOfDegree E₁ v from ⟨hE₁.2,hE₁.1⟩)
  have hF := natDegree_mul_le_of_le (show (E₂-E₁).natDegree ≤ v-1 by omega) hZ
  by_cases hZ₀ : ((E₂-E₁)*Z).natDegree = 0
  · have hW : (wronskian (D*((E₁*J₂)*(E₂*J₁))) ((E₂-E₁)*Z)).natDegree ≤
        (D*((E₁*J₂)*(E₂*J₁))).natDegree-1 := by
      simp only [wronskian, derivative_of_natDegree_zero hZ₀, mul_zero,zero_sub,natDegree_neg]
      exact natDegree_mul_le.trans (by have := natDegree_derivative_le (D*((E₁*J₂)*(E₂*J₁))); omega)
    rw [hG] at hW
    omega
  · have hn := wronskian_natDegree_le_room (D*((E₁*J₂)*(E₂*J₁))) ((E₂-E₁)*Z)
      (show 0 < s+2*u+2*v by omega) (show 0 < v-1+z by omega) hG.le hF
    omega

theorem total_distinct_prime_degree_le_of_dvd {S : Finset F[X]} {K : F[X]} (hK : K ≠ 0)
    (hm : ∀ P ∈ S, P.Monic) (hi : ∀ P ∈ S, Irreducible P) (hS : ∀ P ∈ S, P ∣ K) :
    ∑ P ∈ S, P.natDegree ≤ K.natDegree := by
  classical
  have hprod : (∏ P ∈ S, P) ∣ K := by
    refine Finset.prod_dvd_of_coprime (fun P hP Q hQ hne => ?_) hS
    apply (hi P hP).coprime_iff_not_dvd.mpr
    intro hd
    have ha : Associated P Q := (hi P hP).associated_of_dvd (hi Q hQ) hd
    exact hne (by simpa only [(hm P hP).normalize_eq_self,(hm Q hQ).normalize_eq_self] using
      normalize_eq_normalize_iff_associated.mpr ha)
  rw [← Polynomial.natDegree_prod_of_monic S (fun P => P) hm]
  exact natDegree_le_of_dvd hprod hK

open scoped Classical in
/-- The bound applies to any subset of the shared distinct primes, hence
one may retain exactly the large simple primes in the first copy. -/
theorem shared_prime_degree_bounded [PerfectField F]
    {D E₁ E₂ J₁ J₂ A C₁ C₂ Z : F[X]} {s u v z : ℕ} (S : Finset F[X])
    (hD : D ∈ M F s) (hDi : Irreducible D)
    (hE₁ : E₁ ∈ M F v) (hE₂ : E₂ ∈ M F v) (hJ₁ : J₁ ∈ M F u) (hJ₂ : J₂ ∈ M F u)
    (hv : 0 < v) (hZ : Z.natDegree ≤ z)
    (hDG : ¬ D ∣ (E₁*J₂)*(E₂*J₁)) (hDZ : ¬ D ∣ (E₂-E₁)*Z)
    (h₁ : E₁*A+J₁*C₁ = Z) (h₂ : E₂*A+J₂*C₂ = Z)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ wronskian (D*(E₁*J₂)) C₁) :
    ∑ P ∈ S.filter (fun P => P ∣ wronskian (D*(E₂*J₁)) C₂), P.natDegree ≤
      s+2*u+3*v+z-2 := by
  refine (total_distinct_prime_degree_le_of_dvd (fixed_wronskian_ne_zero hDi hDG hDZ)
    (fun P hP => (hS P (mem_filter.mp hP).1).1)
    (fun P hP => (hS P (mem_filter.mp hP).1).2.1)
    (fun P hP => common_prime_dvd_fixed_wronskian h₁ h₂ (hS P (mem_filter.mp hP).1).2.2
      (mem_filter.mp hP).2)).trans (fixed_wronskian_degree_cap hD hE₁ hE₂ hJ₁ hJ₂ hZ hv)

open scoped Classical in
theorem exists_unshared_of_regular_degree [PerfectField F]
    {D E₁ E₂ J₁ J₂ A C₁ C₂ Z : F[X]} {s u v z : ℕ} (S : Finset F[X])
    (hD : D ∈ M F s) (hDi : Irreducible D)
    (hE₁ : E₁ ∈ M F v) (hE₂ : E₂ ∈ M F v) (hJ₁ : J₁ ∈ M F u) (hJ₂ : J₂ ∈ M F u)
    (hv : 0 < v) (hZ : Z.natDegree ≤ z)
    (hDG : ¬ D ∣ (E₁*J₂)*(E₂*J₁)) (hDZ : ¬ D ∣ (E₂-E₁)*Z)
    (h₁ : E₁*A+J₁*C₁ = Z) (h₂ : E₂*A+J₂*C₂ = Z)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ wronskian (D*(E₁*J₂)) C₁)
    (hreg : s+2*u+3*v+z-2 < ∑ P ∈ S, P.natDegree) :
    ∃ P ∈ S, ¬ P ∣ wronskian (D*(E₂*J₁)) C₂ := by
  have hb := shared_prime_degree_bounded S hD hDi hE₁ hE₂ hJ₁ hJ₂ hv hZ hDG hDZ h₁ h₂ hS
  by_contra! h
  rw [Finset.filter_true_of_mem h] at hb
  exact (not_lt_of_ge hb) hreg

/- The elementary decomposition used by the source regularity bounds. -/

open scoped Classical in
theorem simple_large_degree_budget {ι : Type*} (S : Finset ι) (mult deg : ι → ℕ) (T : ℕ) :
    ∑ i ∈ S, mult i * deg i ≤
      (∑ i ∈ S.filter (fun i => mult i = 1 ∧ T < deg i), deg i) +
      3*(∑ i ∈ S, mult i / 2 * deg i) +
      (∑ i ∈ S.filter (fun i => deg i ≤ T), deg i) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hzero : mult i = 0
  · simp [hzero]
  by_cases hone : mult i = 1
  · by_cases hT : T < deg i
    · simp [hone,hT,not_le_of_gt hT]
    · simp [hone,hT,le_of_not_gt hT]
  have he : mult i ≤ 3*(mult i/2) := by omega
  have hh := Nat.mul_le_mul_right (deg i) he
  rw [mul_assoc] at hh
  omega

open scoped Classical in
theorem normalized_simple_large_degree_budget (L : F[X]) (T : ℕ) :
    L.natDegree ≤
      (∑ P ∈ (normalizedFactors L).toFinset.filter
        (fun P => (normalizedFactors L).count P = 1 ∧ T < P.natDegree), P.natDegree) +
      3*(∑ P ∈ (normalizedFactors L).toFinset, (normalizedFactors L).count P / 2 * P.natDegree) +
      (∑ P ∈ (normalizedFactors L).toFinset.filter (fun P => P.natDegree ≤ T), P.natDegree) := by
  have h : (∑ P ∈ (normalizedFactors L).toFinset, (normalizedFactors L).count P * P.natDegree) =
      L.natDegree := by
    calc
      _ = ((normalizedFactors L).map natDegree).sum := by
        rw [sum_multiset_map_count]
        simp only [nsmul_eq_mul, Nat.cast_id]
      _ = _ := sum_natDegree_normalizedFactors L
  have hb := simple_large_degree_budget (normalizedFactors L).toFinset
    (normalizedFactors L).count (fun P => P.natDegree) T
  rwa [h] at hb


open scoped Classical in
def largeSimplePrimes (L : F[X]) (T : ℕ) : Finset F[X] :=
  (normalizedFactors L).toFinset.filter (fun P => (normalizedFactors L).count P = 1 ∧ T < P.natDegree)

open scoped Classical in
def repeatedHalfDegree (L : F[X]) : ℕ :=
  ∑ P ∈ (normalizedFactors L).toFinset, (normalizedFactors L).count P / 2 * P.natDegree

open scoped Classical in
def smallDistinctDegree (L : F[X]) (T : ℕ) : ℕ :=
  ∑ P ∈ (normalizedFactors L).toFinset.filter (fun P => P.natDegree ≤ T), P.natDegree

open scoped Classical in
/-- With the regularity mass stated explicitly as the degree of repeated
prime powers plus the distinct small-degree prime mass, the fixed
source difference forces a simple large unshared factor. -/
theorem exists_simple_unshared_of_small_defect [PerfectField F]
    {D E₁ E₂ J₁ J₂ A C₁ C₂ Z : F[X]} {s u v z : ℕ} (T : ℕ)
    (hD : D ∈ M F s) (hDi : Irreducible D)
    (hE₁ : E₁ ∈ M F v) (hE₂ : E₂ ∈ M F v) (hJ₁ : J₁ ∈ M F u) (hJ₂ : J₂ ∈ M F u)
    (hv : 0 < v) (hZ : Z.natDegree ≤ z)
    (hDG : ¬ D ∣ (E₁*J₂)*(E₂*J₁)) (hDZ : ¬ D ∣ (E₂-E₁)*Z)
    (h₁ : E₁*A+J₁*C₁ = Z) (h₂ : E₂*A+J₂*C₂ = Z)
    (hgap : let L := wronskian (D*(E₁*J₂)) C₁
      s+2*u+3*v+z-2 + 3*repeatedHalfDegree L + smallDistinctDegree L T < L.natDegree) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ T < P.natDegree ∧
      (normalizedFactors (wronskian (D*(E₁*J₂)) C₁)).count P = 1 ∧
      P ∣ wronskian (D*(E₁*J₂)) C₁ ∧ ¬ P ∣ wronskian (D*(E₂*J₁)) C₂ := by
  let L := wronskian (D*(E₁*J₂)) C₁
  change s+2*u+3*v+z-2 + 3*repeatedHalfDegree L + smallDistinctDegree L T < L.natDegree at hgap
  have hL : L ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hgap
    omega
  have hb : L.natDegree ≤ (∑ P ∈ largeSimplePrimes L T, P.natDegree) +
     3*repeatedHalfDegree L + smallDistinctDegree L T :=
    normalized_simple_large_degree_budget L T
  have hreg : s+2*u+3*v+z-2 < ∑ P ∈ largeSimplePrimes L T, P.natDegree := by omega
  have hS (P : F[X]) (hP : P ∈ largeSimplePrimes L T) : P.Monic ∧ Irreducible P ∧ P ∣ L := by
    have hh := (mem_normalizedFactors_iff' hL).mp (Multiset.mem_toFinset.mp (mem_filter.mp hP).1)
    exact ⟨(normalize_eq_self_iff_monic hh.1.ne_zero).mp hh.2.1,hh.1,hh.2.2⟩
  obtain ⟨P,hP,hUn⟩ := exists_unshared_of_regular_degree (largeSimplePrimes L T)
    hD hDi hE₁ hE₂ hJ₁ hJ₂ hv hZ hDG hDZ h₁ h₂ hS hreg
  have hs := hS P hP
  exact ⟨P,hs.1,hs.2.1,(mem_filter.mp hP).2.2,(mem_filter.mp hP).2.1,hs.2.2,hUn⟩

theorem original_first_wronskian_natDegree {D E₁ J₂ C₁ : F[X]} {s u v n : ℕ}
    (hD : D ∈ M F s) (hE₁ : E₁ ∈ M F v) (hJ₂ : J₂ ∈ M F u)
    (hC₁ : C₁ ∈ M F (n-u)) (hv : 0 < v) (hc : u < n)
    (hcast : ((n-u : ℕ) : F) ≠ ((s+v+u : ℕ) : F)) :
    (wronskian (D*(E₁*J₂)) C₁).natDegree = n+s+v-1 := by
  have hm := hD.1.mul (hE₁.1.mul hJ₂.1)
  have hd : (D*(E₁*J₂)).natDegree = s+v+u := by
    rw [hD.1.natDegree_mul (hE₁.1.mul hJ₂.1), hE₁.1.natDegree_mul hJ₂.1,hD.2,hE₁.2,hJ₂.2]
    omega
  have hh := wronskian_natDegree_of_distinct_casts (D*(E₁*J₂)) C₁ hm hC₁.1
    (by rw [hd]; omega) (by rw [hC₁.2]; omega) (by rwa [hd,hC₁.2])
  rw [hh,hd,hC₁.2]
  omega

/-- For the literal width m=n−v−2u, this is a strict deterministic
unshared-prime margin once the total repeated/small defect is inserted
as e, and the top coefficient does not vanish in the field. -/
theorem short_offset_free_degree_margin {s u v z n e : ℕ} (hv : 0 < v)
    (hmargin : v+z+e ≤ n-v-2*u) :
    s+2*u+3*v+z-2+e < n+s+v-1 := by omega

open scoped Classical in
theorem exists_simple_unshared_short_offset [PerfectField F]
    {D E₁ E₂ J₁ J₂ A C₁ C₂ Z : F[X]} {s u v z n : ℕ} (T : ℕ)
    (hD : D ∈ M F s) (hDi : Irreducible D)
    (hE₁ : E₁ ∈ M F v) (hE₂ : E₂ ∈ M F v) (hJ₁ : J₁ ∈ M F u) (hJ₂ : J₂ ∈ M F u)
    (hC₁ : C₁ ∈ M F (n-u)) (hv : 0 < v) (hc : u < n)
    (hcast : ((n-u : ℕ) : F) ≠ ((s+v+u : ℕ) : F)) (hZ : Z.natDegree ≤ z)
    (hDG : ¬ D ∣ (E₁*J₂)*(E₂*J₁)) (hDZ : ¬ D ∣ (E₂-E₁)*Z)
    (h₁ : E₁*A+J₁*C₁ = Z) (h₂ : E₂*A+J₂*C₂ = Z)
    (hmargin : let L := wronskian (D*(E₁*J₂)) C₁
      v+z+(3*repeatedHalfDegree L + smallDistinctDegree L T) ≤ n-v-2*u) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ T < P.natDegree ∧
      (normalizedFactors (wronskian (D*(E₁*J₂)) C₁)).count P = 1 ∧
      P ∣ wronskian (D*(E₁*J₂)) C₁ ∧ ¬ P ∣ wronskian (D*(E₂*J₁)) C₂ := by
  apply exists_simple_unshared_of_small_defect T hD hDi hE₁ hE₂ hJ₁ hJ₂ hv hZ hDG hDZ h₁ h₂
  dsimp only
  rw [original_first_wronskian_natDegree hD hE₁ hJ₂ hC₁ hv hc hcast]
  have h := short_offset_free_degree_margin (s := s) hv hmargin
  omega


/-- A squarefree Pellet denominator stays coprime to the Wronskian
whenever its numerator has the required nonzero resultant. -/
theorem coprime_denominator_wronskian [PerfectField F] {B U : F[X]}
    (hB : Squarefree B) (hBU : IsCoprime B U) :
    IsCoprime B (wronskian B U) := by
  have hBd := (PerfectField.separable_iff_squarefree.mpr hB : B.Separable)
  rw [Polynomial.separable_def] at hBd
  obtain ⟨a,b,h⟩ := hBd.mul_right hBU
  refine ⟨a+b*U.derivative,-b,?_⟩
  rw [← h,wronskian]
  ring

theorem wronskian_prime_eligible [PerfectField F] {P B U : F[X]} (hPi : Irreducible P)
    (hB : Squarefree B) (hBU : IsCoprime B U) (hP : P ∣ wronskian B U) :
    ¬ P ∣ B := by
  intro hPB
  exact hPi.not_isUnit ((coprime_denominator_wronskian hB hBU).isUnit_of_dvd' hPB hP)

open scoped Classical in
/-- The fixed-difference nonzero guards remove only a finite number
of possible degree-s smoothing primes, also inside any already
restricted candidate class. -/
theorem smoothing_prime_exception_card [PerfectField F]
    {G Z : F[X]} {s : ℕ} (S : Finset F[X]) (hG : G ≠ 0) (hZ : Z ≠ 0)
    (hS : ∀ D ∈ S, D ∈ P F s) :
    (S.filter (fun D => D ∣ G ∨ D ∣ Z)).card * s ≤ G.natDegree+Z.natDegree := by
  let B := S.filter (fun D => D ∣ G ∨ D ∣ Z)
  have hB (D : F[X]) (hD : D ∈ B) : D ∈ P F s := hS D (Finset.mem_filter.mp hD).1
  have hprod := total_distinct_prime_degree_le_of_dvd (S := B) (mul_ne_zero hG hZ)
    (fun D hD => (hB D hD).1.1) (fun D hD => (hB D hD).2)
    (fun D hD => ((Finset.mem_filter.mp hD).2).elim
      (fun h => dvd_mul_of_dvd_left h Z) (fun h => dvd_mul_of_dvd_right h G))
  have hcard : ∑ D ∈ B, D.natDegree = B.card*s := by
    calc
      _ = ∑ _D ∈ B, s := sum_congr rfl (fun D hD => (hB D hD).1.2)
      _ = _ := by simp
  rwa [hcard,natDegree_mul hG hZ] at hprod

end
end
end OddTwin.MarkedWronskianSharedBudget
