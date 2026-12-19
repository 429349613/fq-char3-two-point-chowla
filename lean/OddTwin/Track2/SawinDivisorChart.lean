module

public import OddTwin.Track2.SawinDeconvolutionFactors
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

open Polynomial UniqueFactorizationMonoid OddTwin.SawinDeconvolutionFactors
open OddTwin.SawinPowerMoebius
open scoped Classical BigOperators

namespace OddTwin.SawinDivisorChart

variable {F : Type*} [Field F]

/-- Prime slots indexed by the actual normalized factors of the polynomial. -/
noncomputable abbrev PrimeIndex (f : F[X]) := (normalizedFactors f).toFinset

noncomputable def exp (f : F[X]) (i : PrimeIndex f) : ℕ :=
  (normalizedFactors f).count i.1

noncomputable def supportSelected (f T : F[X]) : Finset (PrimeIndex f) :=
  Finset.univ.filter fun i => i.1 ∣ T

noncomputable def sieveExponentBox (f T : F[X]) : Finset (PrimeIndex f → ℕ) :=
  Fintype.piFinset
    (fun i => if i ∈ supportSelected f T then Finset.range (exp f i + 1) else {0})

noncomputable def productChart (f : F[X]) (k : PrimeIndex f → ℕ) : F[X] :=
  ∏ i, i.1 ^ k i

/-- These are the monic divisor-polynomial terms of the sieve deconvolution:
K divides f and each irreducible prime of K divides the short sieve polynomial T. -/
abbrev RestrictedMonicDivisors (f T : F[X]) :=
  {K : F[X] // K.Monic ∧ K ∣ f ∧ ∀ p ∈ normalizedFactors K, p ∣ T}

theorem slot_spec {f : F[X]} (hf : f.Monic) (i : PrimeIndex f) :
    Irreducible i.1 ∧ i.1.Monic := by
  have h := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_toFinset.mp i.2)
  exact ⟨h.1, h.2.1⟩

theorem productChart_monic {f : F[X]} (hf : f.Monic) (k : PrimeIndex f → ℕ) :
    (productChart f k).Monic :=
  monic_prod_of_monic _ _ fun i _ => (slot_spec hf i).2.pow _

theorem productChart_exp {f : F[X]} (hf : f.Monic) :
    productChart f (exp f) = f := by
  unfold productChart exp
  rw [Finset.prod_coe_sort (normalizedFactors f).toFinset
    (fun p : F[X] => p ^ (normalizedFactors f).count p), ← Finset.prod_multiset_count,
    prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

theorem product_count {f : F[X]} (hf : f.Monic) (k : PrimeIndex f → ℕ)
    (t : Finset (PrimeIndex f)) (x : F[X]) :
    (normalizedFactors (∏ i ∈ t, i.1 ^ k i)).count x =
      ∑ i ∈ t, if i.1 = x then k i else 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hpow := (slot_spec hf i).1.normalizedFactors_pow (k i)
    have hmono : (∏ j ∈ t, j.1 ^ k j).Monic :=
      monic_prod_of_monic _ _ fun j _ => (slot_spec hf j).2.pow _
    rw [Finset.prod_insert hi, Finset.sum_insert hi, normalizedFactors_mul
      ((slot_spec hf i).2.pow _).ne_zero hmono.ne_zero,
      Multiset.count_add, hpow, (slot_spec hf i).2.normalize_eq_self,
      Multiset.count_replicate, ih]

theorem exponent_count_eq {f : F[X]} (hf : f.Monic) (k : PrimeIndex f → ℕ)
    (i : PrimeIndex f) :
    (normalizedFactors (productChart f k)).count i.1 = k i := by
  unfold productChart
  rw [product_count hf]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [ite_eq_right fun h => hji (Subtype.ext h)]
  · simp

theorem selected_bounds {f T : F[X]} {k : PrimeIndex f → ℕ}
    (h : k ∈ sieveExponentBox f T) (i : PrimeIndex f) :
    k i ≤ exp f i ∧ (¬ i.1 ∣ T → k i = 0) := by
  have hm := Fintype.mem_piFinset.mp h i
  by_cases hi : i.1 ∣ T
  · have hki : k i < exp f i + 1 := by simpa [supportSelected, hi] using hm
    exact ⟨by omega, fun hcontra => (hcontra hi).elim⟩
  · have hki : k i = 0 := by simpa [supportSelected, hi] using hm
    exact ⟨by omega, fun _ => hki⟩

/-- The finite exponent box parametrizes the *actual* monic polynomial divisors
appearing in the Section 5 short-sieve Euler-factor deconvolution, without
discarding repeated powers. -/
noncomputable def monicDivisorChart {f : F[X]} (hf : f.Monic) (T : F[X]) :
    sieveExponentBox f T ≃ RestrictedMonicDivisors f T := by
  classical
  let map : sieveExponentBox f T → RestrictedMonicDivisors f T := fun k => by
    refine ⟨productChart f k.1, productChart_monic hf k.1, ?_, ?_⟩
    · refine ⟨∏ i : PrimeIndex f, i.1 ^ (exp f i - k.1 i), ?_⟩
      calc
        _ = productChart f (exp f) := (productChart_exp hf).symm
        _ = _ := (product_exponents_split (fun i : PrimeIndex f => i.1) (exp f) k.1
          (fun i => (selected_bounds k.2 i).1)).symm
    · intro p hp
      by_contra hpt
      have hpos := Multiset.count_pos.mpr hp
      unfold productChart at hpos
      rw [product_count hf] at hpos
      have hz : (∑ i : PrimeIndex f, if i.1 = p then k.1 i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with heq
        · exact (selected_bounds k.2 i).2 (by simpa only [heq] using hpt)
        · rfl
      omega
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro k l h
    apply Subtype.ext
    funext i
    rw [← exponent_count_eq hf k.1 i, ← exponent_count_eq hf l.1 i]
    exact congrArg (fun K : RestrictedMonicDivisors f T => (normalizedFactors K.1).count i.1) h
  · intro K
    let k (i : PrimeIndex f) := (normalizedFactors K.1).count i.1
    have hle : normalizedFactors K.1 ≤ normalizedFactors f :=
      (dvd_iff_normalizedFactors_le_normalizedFactors K.2.1.ne_zero hf.ne_zero).mp K.2.2.1
    have hk : k ∈ sieveExponentBox f T := by
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i.1 ∣ T
      · have hcount := Multiset.le_iff_count.mp hle i.1
        have : k i < exp f i + 1 := by unfold k exp; omega
        simpa [supportSelected, hi] using this
      · have hcount : k i = 0 := Multiset.count_eq_zero.mpr (fun hs => hi (K.2.2.2 i.1 hs))
        simpa [supportSelected, hi] using hcount
    refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
    change productChart f k = K.1
    have hsub : (normalizedFactors K.1).toFinset ⊆ (normalizedFactors f).toFinset :=
      fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx))
    unfold productChart k
    rw [Finset.prod_coe_sort (normalizedFactors f).toFinset
      (fun p : F[X] => p ^ (normalizedFactors K.1).count p),
      ← Finset.prod_multiset_count_of_subset _ _ hsub,
      prod_normalizedFactors_eq K.2.1.ne_zero, K.2.1.normalize_eq_self]

@[instance_reducible] noncomputable def restrictedMonicDivisorsFintype {f : F[X]} (hf : f.Monic) (T : F[X]) :
    Fintype (RestrictedMonicDivisors f T) :=
  Fintype.ofEquiv (sieveExponentBox f T) (monicDivisorChart hf T)

private theorem exp_pos (f : F[X]) (i : PrimeIndex f) : 0 < exp f i :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.2)

private theorem slots_relPrime {f : F[X]} (hf : f.Monic)
    (i j : PrimeIndex f) (h : i ≠ j) : IsRelPrime i.1 j.1 := by
  apply (slot_spec hf i).1.isRelPrime_iff_not_dvd.mpr
  intro hdiv
  exact h (Subtype.ext (normalizedFactors_eq_of_dvd f i.1 (Multiset.mem_toFinset.mp i.2)
    j.1 (Multiset.mem_toFinset.mp j.2) hdiv))

theorem coprime_iff_no_selected {f : F[X]} (hf : f.Monic) (T : F[X]) :
    IsCoprime f T ↔ ∀ i ∈ supportSelected f T, exp f i = 0 := by
  rw [← isRelPrime_iff_isCoprime]
  have h : IsRelPrime f T ↔ ∀ i : PrimeIndex f, IsRelPrime (i.1 ^ exp f i) T := by
    calc
      _ ↔ IsRelPrime (productChart f (exp f)) T := by rw [productChart_exp hf]
      _ ↔ _ := by
        unfold productChart
        simpa only [Finset.mem_univ, true_implies] using
          (IsRelPrime.prod_left_iff (s := fun i : PrimeIndex f => i.1 ^ exp f i)
            (t := Finset.univ) (x := T))
  rw [h]
  constructor
  · intro hc i hi
    have hdvd : i.1 ∣ T := (Finset.mem_filter.mp hi).2
    have hrel := (IsRelPrime.pow_left_iff (exp_pos f i)).mp (hc i)
    exact False.elim ((slot_spec hf i).1.isRelPrime_iff_not_dvd.mp hrel hdvd)
  · intro hc i
    by_cases hi : i.1 ∣ T
    · have he := hc i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      rw [he, pow_zero]
      exact isRelPrime_one_left
    · exact ((slot_spec hf i).1.isRelPrime_iff_not_dvd.mpr hi).pow_left

/-- The exact monic polynomial sum over K (with support inside T) in the
Section 5 short-sieve argument, with actual polynomial quotients and Möbius. -/
theorem monic_euler_deconvolution {f : F[X]} (hf : f.Monic) (T : F[X]) :
    letI := restrictedMonicDivisorsFintype hf T
    (∑ K : RestrictedMonicDivisors f T, moebius (f / K.1)) =
      if IsCoprime f T then moebius f else 0 := by
  classical
  let _ := restrictedMonicDivisorsFintype hf T
  let E := monicDivisorChart hf T
  have quotient (k : sieveExponentBox f T) :
      f / (E k).1 = ∏ i, i.1 ^ (exp f i - k.1 i) := by
    let Q := ∏ i : PrimeIndex f, i.1 ^ (exp f i - k.1 i)
    change f / productChart f k.1 = Q
    have hsplit : f = productChart f k.1 * Q := by
      calc
        _ = productChart f (exp f) := (productChart_exp hf).symm
        _ = _ := (product_exponents_split (fun i : PrimeIndex f => i.1) (exp f) k.1
          (fun i => (selected_bounds k.2 i).1)).symm
    exact (congrArg (fun z : F[X] => z / productChart f k.1) hsplit).trans
      (mul_div_cancel_left₀ Q (productChart_monic hf k.1).ne_zero)
  calc
    _ = ∑ k : sieveExponentBox f T, moebius (f / (E k).1) := by
      exact Fintype.sum_equiv E.symm _ _ fun K => by rw [E.apply_symm_apply]
    _ = ∑ k : sieveExponentBox f T, moebius (∏ i, i.1 ^ (exp f i - k.1 i)) := by
      exact Finset.sum_congr rfl fun k _ => by rw [quotient k]
    _ = ∑ k ∈ sieveExponentBox f T, moebius (∏ i, i.1 ^ (exp f i - k i)) := by
      exact Finset.sum_coe_sort (sieveExponentBox f T)
        (fun k => moebius (∏ i, i.1 ^ (exp f i - k i)))
    _ = _ := by
      rw [coprime_iff_no_selected hf T]
      have h := genuine_chart_deconvolution (supportSelected f T) (exp f) (fun i => i.1)
        (fun i => (slot_spec hf i).1) (slots_relPrime hf)
      have hprod : (∏ i : PrimeIndex f, i.1 ^ exp f i) = f := productChart_exp hf
      by_cases hc : ∀ i ∈ supportSelected f T, exp f i = 0
      · simpa only [sieveExponentBox, hprod, ite_eq_left hc] using h
      · simpa only [sieveExponentBox, hprod, ite_eq_right hc] using h

#print axioms monicDivisorChart
#print axioms exponent_count_eq
#print axioms coprime_iff_no_selected
#print axioms monic_euler_deconvolution

end OddTwin.SawinDivisorChart
