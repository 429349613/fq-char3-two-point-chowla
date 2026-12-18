module

public import OddTwin.Core.MinimalPrimeStrip
public import OddTwin.Core.AsymmetricRough
public import Mathlib.RingTheory.Radical.Basic
public import OddTwin.Certs.EmpiricalSelectedBand
import Mathlib.Tactic

/-! A one-sided finite upper bound for squarefree rough polynomial
counts, using pointings of degree slots and only the full-box
prime count. This is not prime distribution in short intervals. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.RoughBudget

open Polynomial Finset OddTwin.AsymmetricRough OddTwin.MinimalPrimeStrip
open scoped BigOperators Classical
noncomputable section

variable (F : Type*) [Field F] [Fintype F]

noncomputable instance roughFintype (n y : ℕ) : Fintype (OddTwin.Rough F n y) :=
  Fintype.ofInjective
    (fun Z : OddTwin.Rough F n y => (⟨Z.1,Z.2.1⟩ : OddTwin.M F n))
    (fun _ _ he => Subtype.ext (congrArg (fun Z : OddTwin.M F n => Z.val) he))

/-- Relative one-sided count in the full monic box, squarefree throughout. -/
def roughMass (n y : ℕ) : ℝ :=
  (Fintype.card (OddTwin.Rough F n y) : ℝ)/(Fintype.card F : ℝ)^n

private def roughPrimeRange (n y : ℕ) : Finset F[X] :=
  (smallPrimes (F := F) n).filter (fun p => y < p.natDegree)

private def primeAt (a : ℕ) : Finset F[X] :=
  (smallPrimes (F := F) a).filter (fun p => p.natDegree = a)

private theorem mem_primeAt (a : ℕ) (p : F[X]) :
    p ∈ primeAt F a ↔ p ∈ OddTwin.P F a := by
  unfold primeAt OddTwin.P OddTwin.M
  simp only [Finset.mem_filter, mem_smallPrimes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hm,hi,_⟩,ha⟩
    exact ⟨⟨hm,ha⟩,hi⟩
  · rintro ⟨⟨hm,ha⟩,hi⟩
    exact ⟨⟨hm,hi,ha.le⟩,ha⟩

private theorem factorRange_eq_filter (n y : ℕ) (Z : OddTwin.Rough F n y) :
    factorSet Z.1 = (roughPrimeRange F n y).filter (fun p => p ∣ Z.1) := by
  ext p
  rw [mem_factorSet Z.2.1.1.ne_zero]
  unfold roughPrimeRange
  simp only [Finset.mem_filter, mem_smallPrimes]
  constructor
  · rintro ⟨hi,hm,hd⟩
    exact ⟨⟨⟨hm,hi,Z.2.1.2 ▸ natDegree_le_of_dvd hd Z.2.1.1.ne_zero⟩,
      Z.2.2.2 p ⟨hm,hi⟩ hd⟩,hd⟩
  · rintro ⟨⟨⟨hm,hi,_⟩,_⟩,hd⟩
    exact ⟨hi,hm,hd⟩

omit [Fintype F] in
/-- Degree equals the sum over the actual distinct factor labels. -/
theorem rough_sum_factor_degrees (n y : ℕ) (Z : OddTwin.Rough F n y) :
    (∑ p ∈ factorSet Z.1, p.natDegree) = n := by
  classical
  rw [factorSet, Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (UniqueFactorizationMonoid.normalizedFactors_nodup Z.2.2.1.isRadical),
    Polynomial.sum_natDegree_normalizedFactors, Z.2.1.2]

omit [Fintype F] in
private theorem exists_rough_quotient (n y : ℕ) (p : F[X]) (hp : p.Monic)
    (Z : OddTwin.Rough F n y) (hd : p ∣ Z.1) :
    ∃ A : OddTwin.Rough F (n-p.natDegree) y, Z.1 = p*A.1 := by
  obtain ⟨A, hA⟩ := hd
  have hmA : A.Monic := hp.of_mul_monic_left (hA ▸ Z.2.1.1)
  have hdeg := hp.natDegree_mul hmA
  rw [← hA, Z.2.1.2] at hdeg
  have hdA : A ∣ Z.1 := hA ▸ dvd_mul_left A p
  exact ⟨⟨A, ⟨hmA, by omega⟩, Z.2.2.1.squarefree_of_dvd hdA,
    fun π hπ hdiv => Z.2.2.2 π hπ (hdiv.trans hdA)⟩, hA⟩

private theorem divisor_family_le_rough_quotients (n y : ℕ) (p : F[X]) (hp : p.Monic) :
    ((Finset.univ : Finset (OddTwin.Rough F n y)).filter (fun Z : OddTwin.Rough F n y => p ∣ Z.1)).card ≤
      Fintype.card (OddTwin.Rough F (n-p.natDegree) y) := by
  classical
  let S := (Finset.univ : Finset (OddTwin.Rough F n y)).filter (fun Z => p ∣ Z.1)
  let A (Z : S) := (exists_rough_quotient F n y p hp Z.1 (Finset.mem_filter.1 Z.2).2).choose
  have he (Z : S) : Z.1.1 = p*(A Z).1 :=
    (exists_rough_quotient F n y p hp Z.1 (Finset.mem_filter.1 Z.2).2).choose_spec
  have h := Fintype.card_le_of_injective A (fun Z₁ Z₂ hh =>
    Subtype.ext (Subtype.ext (by rw [he Z₁, he Z₂, hh])))
  simpa only [Fintype.card_coe] using h

/-- Pointing a factor's degree slots gives a finite convolution upper
bound, using no asymptotic irreducibility or signed cancellation. -/
theorem rough_card_degree_le_convolution (n y : ℕ) :
    Fintype.card (OddTwin.Rough F n y) * n ≤
      ∑ j ∈ Finset.Icc (y+1) n, (Fintype.card F)^j *
        Fintype.card (OddTwin.Rough F (n-j) y) := by
  classical
  let U : Finset (OddTwin.Rough F n y) := Finset.univ
  let T := roughPrimeRange F n y
  let f (a : ℕ) := a * Fintype.card (OddTwin.Rough F (n-a) y)
  have hT (p : F[X]) (hp : p ∈ T) :
      p.Monic ∧ p.natDegree ∈ Finset.Icc (y+1) n := by
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_filter.1 hp
    obtain ⟨hm,_,hdl⟩ := mem_smallPrimes.1 hp₁
    exact ⟨hm,Finset.mem_Icc.2 ⟨Nat.succ_le_of_lt hp₂,hdl⟩⟩
  have hgrp (j : ℕ) (hj : j ∈ Finset.Icc (y+1) n) :
      T.filter (fun p => p.natDegree = j) = primeAt F j := by
    ext p
    rw [mem_primeAt]
    change p ∈ ((smallPrimes (F := F) n).filter (fun p => y<p.natDegree)).filter
      (fun p => p.natDegree=j) ↔ _
    simp only [Finset.mem_filter, mem_smallPrimes]
    constructor
    · rintro ⟨⟨⟨hm,hi,_⟩,_⟩,he⟩
      exact ⟨⟨hm,he⟩,hi⟩
    · rintro ⟨⟨hm,he⟩,hi⟩
      exact ⟨⟨⟨hm,hi,he ▸ (Finset.mem_Icc.1 hj).2⟩,
        he ▸ lt_of_lt_of_le (Nat.lt_succ_self y) (Finset.mem_Icc.1 hj).1⟩,he⟩
  have hinner (p : F[X]) :
      (∑ Z ∈ U, if p ∣ Z.1 then p.natDegree else 0) =
        (U.filter (fun Z : OddTwin.Rough F n y => p ∣ Z.1)).card * p.natDegree := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  calc
    _ = ∑ Z ∈ U, n := by simp [U]
    _ = ∑ Z ∈ U, ∑ p ∈ T, if p ∣ Z.1 then p.natDegree else 0 := by
      refine Finset.sum_congr rfl (fun Z _ => ?_)
      rw [← Finset.sum_filter, ← factorRange_eq_filter F n y Z, rough_sum_factor_degrees]
    _ = ∑ p ∈ T, (U.filter (fun Z : OddTwin.Rough F n y => p ∣ Z.1)).card * p.natDegree := by
      rw [Finset.sum_comm]
      simp only [hinner]
    _ ≤ ∑ p ∈ T, f p.natDegree := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      unfold f
      rw [mul_comm p.natDegree]
      exact Nat.mul_le_mul_right _ (divisor_family_le_rough_quotients F n y p (hT p hp).1)
    _ = ∑ j ∈ Finset.Icc (y+1) n, (primeAt F j).card * f j := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => (hT p hp).2) (fun p => f p.natDegree)]
      apply Finset.sum_congr rfl
      intro j hj
      have he (p : F[X]) (hp : p ∈ T.filter (fun p => p.natDegree=j)) : f p.natDegree = f j :=
        congrArg f (Finset.mem_filter.1 hp).2
      calc
        _ = ∑ _p ∈ T.filter (fun p => p.natDegree=j), f j := Finset.sum_congr rfl he
        _ = _ := by simp [hgrp j hj]
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hz : 0 < j := (Nat.succ_pos _).trans_le (Finset.mem_Icc.1 hj).1
      have hc := prime_family_card_mul_degree_le (F := F) j hz (primeAt F j)
        (fun p hp => (mem_primeAt F j p).1 hp)
      unfold f
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hc

/-- The normalized finite rough recurrence upper bound. -/
theorem rough_mass_degree_le_convolution (n y : ℕ) :
    (n : ℝ) * roughMass F n y ≤ ∑ j ∈ Finset.Icc (y+1) n, roughMass F (n-j) y := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hc := rough_card_degree_le_convolution F n y
  calc
    _ = (((Fintype.card (OddTwin.Rough F n y)*n : ℕ) : ℝ)/q^n) := by
      unfold roughMass
      change (n : ℝ) * (_/q^n) = _
      rw [Nat.cast_mul]
      ring
    _ ≤ (((∑ j ∈ Finset.Icc (y+1) n, (Fintype.card F)^j *
        Fintype.card (OddTwin.Rough F (n-j) y) : ℕ) : ℝ)/q^n) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (pow_nonneg hq.le _)
    _ = _ := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hh : q^n=q^j*q^(n-j) := by
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.1 hj).2]
      change (q^j * _)/q^n = _/q^(n-j)
      rw [hh]
      field_simp [hq.ne']

private theorem rough_mass_degree_zero_le_one (y : ℕ) : roughMass F 0 y ≤ 1 := by
  have hh := Fintype.card_le_of_injective
    (fun Z : OddTwin.Rough F 0 y => (⟨Z.1,Z.2.1⟩ : OddTwin.M F 0))
    (fun _ _ he => Subtype.ext (congrArg (fun Z : OddTwin.M F 0 => Z.val) he))
  rw [OddTwin.card_M, pow_zero] at hh
  have hhr : (Fintype.card (OddTwin.Rough F 0 y) : ℝ) ≤ 1 := by exact_mod_cast hh
  simpa [roughMass] using hhr

private theorem rough_mass_below_cutoff (n y : ℕ) (hn : n ≠ 0) (hy : n ≤ y) :
    roughMass F n y = 0 := by
  have _ : IsEmpty (OddTwin.Rough F n y) := ⟨fun Z =>
    (rough_degree_zero_or_above Z.2).elim hn (not_lt_of_ge hy)⟩
  simp [roughMass]

/-- Uniform one-sided polynomial rough-count upper bound in the full
box. It uses neither short progression primes nor analytic sieve. -/
theorem rough_mass_le_inv_cutoff (n y : ℕ) (hn : y < n) :
    roughMass F n y ≤ 1/(y+1 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hnpos : 0 < n := (Nat.zero_le y).trans_lt hn
    have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
    let S := Finset.Icc (y+1) n
    let K := 1/(y+1 : ℝ)
    have hSc : (S.erase n).card = n-(y+1) := by
      have hh : n ∈ S := Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hn,le_rfl⟩
      rw [Finset.card_erase_of_mem hh]
      unfold S
      rw [Nat.card_Icc]
      omega
    have hS : n ∈ S := Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hn,le_rfl⟩
    have hrest (j : ℕ) (hj : j ∈ S.erase n) : roughMass F (n-j) y ≤ K := by
      have hmem := Finset.mem_erase.1 hj
      have hlj := Finset.mem_Icc.1 hmem.2
      by_cases h : y < n-j
      · exact ih (n-j) (by omega) h
      · rw [rough_mass_below_cutoff F (n-j) y (by omega) (by omega)]
        dsimp [K]
        positivity
    apply (mul_le_mul_iff_right₀ hnr).1
    calc
      _ ≤ ∑ j ∈ S, roughMass F (n-j) y := rough_mass_degree_le_convolution F n y
      _ = (∑ j ∈ S.erase n, roughMass F (n-j) y)+roughMass F 0 y := by
        have hh := Finset.sum_erase_add S (fun j => roughMass F (n-j) y) hS
        simpa only [Nat.sub_self] using hh.symm
      _ ≤ (((S.erase n).card : ℕ) : ℝ)*K+1 := by
        have hh := Finset.sum_le_sum hrest
        rw [Finset.sum_const,nsmul_eq_mul] at hh
        exact add_le_add hh (rough_mass_degree_zero_le_one F y)
      _ = (n : ℝ)*K := by
        rw [hSc, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_succ]
        dsimp [K]
        have hy : (y : ℝ)+1 ≠ 0 := by positivity
        field_simp [hy]
        ring

section LockedDegrees

/-- The finite fibre of genuine squarefree affine pairs over fixed
left divisor E and two selected disjoint right divisors J,W. Keeping
the condition on X,Y makes any two-side marked moduli coprime. -/
def tripleFibre (n y a b c : ℕ) (slope : Fˣ) (h : F[X])
    (t : OddTwin.Rough F a y × OddTwin.Rough F b y × OddTwin.Rough F c y) :=
  {Z : OddTwin.M F n // Squarefree (Z.1 * OddTwin.affine F slope h Z.1) ∧
    t.1.val ∣ Z.1 ∧ t.2.1.val * t.2.2.val ∣ OddTwin.affine F slope h Z.1}

noncomputable instance tripleFibreFintype (n y a b c : ℕ) (slope : Fˣ) (h : F[X])
    (t : OddTwin.Rough F a y × OddTwin.Rough F b y × OddTwin.Rough F c y) :
    Fintype (tripleFibre F n y a b c slope h t) :=
  Fintype.ofInjective (fun Z : tripleFibre F n y a b c slope h t => Z.val) Subtype.val_injective

/-- Actual selected divisor triples, counted with their multiplicities
rather than asserting unique ties or disjoint support. -/
abbrev lockedTripleTerms (n y a b c : ℕ) (slope : Fˣ) (h : F[X]) :=
  Σ t : OddTwin.Rough F a y × OddTwin.Rough F b y × OddTwin.Rough F c y,
    tripleFibre F n y a b c slope h t

private theorem card_triple_fibre_le (n y a b c : ℕ) (slope : Fˣ) (h : F[X])
    (t : OddTwin.Rough F a y × OddTwin.Rough F b y × OddTwin.Rough F c y)
    (hdeg : a+b+c ≤ n) :
    Fintype.card (tripleFibre F n y a b c slope h t) ≤ (Fintype.card F)^(n-(a+b+c)) := by
  let E := t.1.val
  let J := t.2.1.val
  let W := t.2.2.val
  have hE : E.Monic := t.1.2.1.1
  have hJ : J.Monic := t.2.1.2.1.1
  have hW : W.Monic := t.2.2.2.1.1
  have hdE : E.natDegree = a := t.1.2.1.2
  have hdJ : J.natDegree = b := t.2.1.2.1.2
  have hdW : W.natDegree = c := t.2.2.2.1.2
  by_cases hcop : IsCoprime E (J*W)
  · obtain ⟨r,hr⟩ := crt_marked_affine slope h E (J*W) hcop
    let f (Z : tripleFibre F n y a b c slope h t) :
        {Z : OddTwin.M F n // E*(J*W) ∣ Z.1-r} :=
      ⟨Z.1, (hr Z.1.1).1 Z.2.2⟩
    have hc := Nat.card_le_card_of_injective f (fun X Y he =>
      Subtype.ext (congrArg (fun Z : {z : OddTwin.M F n // E*(J*W) ∣ z.1-r} => Z.1) he))
    have hd : (E*(J*W)).natDegree = a+b+c := by
      rw [hE.natDegree_mul (hJ.mul hW), hJ.natDegree_mul hW, hdE, hdJ,hdW]
      omega
    rw [card_monic_congr n (E*(J*W)) r (hE.mul (hJ.mul hW)) (hd ▸ hdeg), hd,
      Nat.card_eq_fintype_card] at hc
    exact hc
  · have _ : IsEmpty (tripleFibre F n y a b c slope h t) :=
      ⟨fun Z => hcop (marked_coprime_of_source Z.2.1 Z.2.2.1 Z.2.2.2)⟩
    simp

/-- Genuine finite triple count: applying the existing two-modulus
congruence calculation with right modulus JW requires only a+b+c≤n.
No doubled cofactor row is assumed. -/
theorem locked_triple_card_le (n y a b c : ℕ) (slope : Fˣ) (h : F[X])
    (hdeg : a+b+c ≤ n) :
    Fintype.card (lockedTripleTerms F n y a b c slope h) ≤
      (Fintype.card (OddTwin.Rough F a y) *
       Fintype.card (OddTwin.Rough F b y) *
       Fintype.card (OddTwin.Rough F c y)) * (Fintype.card F)^(n-(a+b+c)) := by
  unfold lockedTripleTerms
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _t : OddTwin.Rough F a y × OddTwin.Rough F b y × OddTwin.Rough F c y,
        (Fintype.card F)^(n-(a+b+c)) :=
      Finset.sum_le_sum (fun t _ => card_triple_fibre_le F n y a b c slope h t hdeg)
    _ = _ := by simp [Fintype.card_prod,mul_assoc]

/-- Three nonempty rough selected degrees have at most the product
of the full-box one-sided rough budgets. -/
theorem locked_triple_relative_card_le (n y a b c : ℕ) (slope : Fˣ) (h : F[X])
    (hdeg : a+b+c ≤ n) (ha : y < a) (hb : y < b) (hc : y < c) :
    (Fintype.card (lockedTripleTerms F n y a b c slope h) : ℝ)/(Fintype.card F : ℝ)^n ≤
      (1/(y+1 : ℝ))^3 := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : q^n = (q^a*q^b*q^c)*q^(n-(a+b+c)) := by
    rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hdeg]
  have hm (s : ℕ) : 0 ≤ roughMass F s y := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le _)
  calc
    _ ≤ (((Fintype.card (OddTwin.Rough F a y) *
        Fintype.card (OddTwin.Rough F b y) *
        Fintype.card (OddTwin.Rough F c y)) * (Fintype.card F)^(n-(a+b+c)) : ℕ) : ℝ)/q^n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (locked_triple_card_le F n y a b c slope h hdeg))
        (pow_nonneg hq.le n)
    _ = roughMass F a y * roughMass F b y * roughMass F c y := by
      unfold roughMass
      push_cast
      change (_*_ * _ * q^(n-(a+b+c))) / q^n = (_/q^a)*(_/q^b)*(_/q^c)
      rw [hsum]
      field_simp [hq.ne']
    _ ≤ _ := by
      rw [pow_succ,pow_two]
      have hA := rough_mass_le_inv_cutoff F a y ha
      have hB := rough_mass_le_inv_cutoff F b y hb
      have hC := rough_mass_le_inv_cutoff F c y hc
      exact mul_le_mul (mul_le_mul hA hB (hm b) (by positivity)) hC (hm c) (by positivity)

/-- A signed weight on the actual marked triples with precisely the
paper's empirical normalization. Extra localized restrictions may
be included in the weight by setting it to zero. -/
def signedLockedTriple (n y a b c : ℕ) (slope : Fˣ) (h : F[X])
    (w : lockedTripleTerms F n y a b c slope h → ℝ) : ℝ :=
  (n : ℝ)^2 / ((Fintype.card F : ℝ)^n * OddTwin.singularSeries F h) * ∑ z, w z

/-- Uniform quantitative signed bound for every fixed-degree triple
with three nonempty rough marks in the genuine affine sample. -/
theorem signed_locked_triple_bound (n y a b c : ℕ) (slope : Fˣ) (h : F[X])
    (w : lockedTripleTerms F n y a b c slope h → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hW : ∀ z, |w z| ≤ B) (hq : 2 < Fintype.card F)
    (hh : h ∈ OddTwin.admissibleShift F n slope)
    (hdeg : a+b+c ≤ n) (ha : y < a) (hb : y < b) (hc : y < c) :
    |signedLockedTriple F n y a b c slope h w| ≤
      (n : ℝ)^2*B/(OddTwin.singularSeries F 1 * (y+1 : ℝ)^3) := by
  let q : ℝ := Fintype.card F
  let S := OddTwin.singularSeries F h
  let S₁ := OddTwin.singularSeries F 1
  have hq' : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hS : 0 < S := OddTwin.singularSeries_pos F hq hh.1
  have hS₁ : 0 < S₁ := OddTwin.singularSeries_pos F hq one_ne_zero
  have hseries : S₁ ≤ S := OddTwin.singularSeries_one_le F hq hh.1
  have hnorm : 0 ≤ (n : ℝ)^2 / (q^n*S) := by positivity
  unfold signedLockedTriple
  change |(n : ℝ)^2 / (q^n*S) * ∑ z, w z| ≤ _
  rw [abs_mul, abs_of_nonneg hnorm]
  calc
    _ ≤ (n : ℝ)^2/(q^n*S) *
        ((Fintype.card (lockedTripleTerms F n y a b c slope h) : ℝ)*B) := by
      apply mul_le_mul_of_nonneg_left _ hnorm
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using
        (Finset.sum_le_sum (s := Finset.univ) (fun z _ => hW z)))
    _ = ((n : ℝ)^2*B/S) *
        ((Fintype.card (lockedTripleTerms F n y a b c slope h) : ℝ)/q^n) := by ring
    _ ≤ ((n : ℝ)^2*B/S) * (1/(y+1 : ℝ))^3 :=
      mul_le_mul_of_nonneg_left (locked_triple_relative_card_le F n y a b c slope h hdeg ha hb hc)
        (by positivity)
    _ = ((n : ℝ)^2*B/((y+1 : ℝ)^3))/S := by
      have hy : (y+1 : ℝ) ≠ 0 := by positivity
      field_simp [hS.ne',hy]
    _ ≤ ((n : ℝ)^2*B/((y+1 : ℝ)^3))/S₁ :=
      div_le_div_of_nonneg_left (by positivity) hS₁ hseries
    _ = _ := by
      change _ = (n : ℝ)^2*B/(S₁*(y+1 : ℝ)^3)
      field_simp [hS₁.ne', (by positivity : (y+1 : ℝ) ≠ 0)]

end LockedDegrees

section ActualMarkWeights

omit [Fintype F] in
/-- Every monic divisor in a rough squarefree factorization is rough
and squarefree at its own degree. -/
theorem rough_monic_divisor {n y : ℕ} (Z : OddTwin.Rough F n y) (p : F[X])
    (hp : p.Monic) (hd : p ∣ Z.1) : p ∈ OddTwin.Rough F p.natDegree y :=
  ⟨⟨hp,rfl⟩,Z.2.2.1.squarefree_of_dvd hd,fun π hπ h => Z.2.2.2 π hπ (h.trans hd)⟩

omit [Fintype F] in
/-- The product representing an actual selected subset is a monic rough
divisor, and its precise degree is the sum of the selected degrees. -/
theorem rough_selected_divisor {n y : ℕ} (Z : OddTwin.Rough F n y)
    (T : Finset F[X]) (hT : T ⊆ factorSet Z.1) :
    (∏ p ∈ T, p) ∈ OddTwin.Rough F (∑ p ∈ T, p.natDegree) y ∧ (∏ p ∈ T, p) ∣ Z.1 := by
  classical
  have hf (p : F[X]) (hp : p ∈ T) := (mem_factorSet Z.2.1.1.ne_zero).1 (hT hp)
  have hm := Polynomial.monic_prod_of_monic T id (fun p hp => (hf p hp).2.1)
  have hdg := Polynomial.natDegree_prod_of_monic T id (fun p hp => (hf p hp).2.1)
  have hd : (∏ p ∈ T, p) ∣ Z.1 := by
    apply Finset.prod_dvd_of_coprime _ (fun p hp => (hf p hp).2.2)
    intro p hp v hv hneq
    apply (hf p hp).1.coprime_iff_not_dvd.mpr
    intro hdiv
    apply hneq
    have hdeg := Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_eq_degree_of_associated ((hf p hp).1.associated_of_dvd (hf v hv).1 hdiv))
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (hf p hp).2.1
      (hf v hv).2.1 hdiv hdeg.ge).symm
  refine ⟨?_,hd⟩
  have hr := rough_monic_divisor F Z (∏ p ∈ T, p) hm hd
  change (∏ p ∈ T, p).natDegree = ∑ p ∈ T, p.natDegree at hdg
  rw [hdg] at hr
  exact hr

omit [Fintype F] in
/-- The actual number of factor labels has the deterministic rough
bound, hence even exhaustive allocation multiplicity is fixed for
fixed roughness ratio. -/
theorem rough_factor_labels_le (n y : ℕ) (Z : OddTwin.Rough F n y) :
    (factorSet Z.1).card ≤ n/(y+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2
  calc
    _ = ∑ _p ∈ factorSet Z.1, (y+1) := by simp
    _ ≤ ∑ p ∈ factorSet Z.1, p.natDegree := by
      apply Finset.sum_le_sum
      intro p hp
      have hf := (mem_factorSet Z.2.1.1.ne_zero).1 hp
      exact Nat.succ_le_of_lt (Z.2.2.2 p ⟨hf.2.1,hf.1⟩ hf.2.2)
    _ = _ := rough_sum_factor_degrees F n y Z

end ActualMarkWeights

/-- On the literal failed-margin component, the one-copy marked
modulus still fits; the additional selected union is nonempty. -/
theorem failed_band_locked_degree_geometry (n a b c : ℕ) (hn : 0 < n)
    (hu : (1/3 : ℝ) ≤ (b : ℝ)/n)
    (hm : (a : ℝ)/n < 1-2*((b : ℝ)/n))
    (hr : ((b : ℝ)+(c : ℝ))/n < 1/2)
    (hfail : 1 ≤ (a : ℝ)/n+2*(((b : ℝ)+(c : ℝ))/n)) :
    a+b+c ≤ n ∧ 0 < c := by
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu' := (le_div_iff₀ hnr).1 hu
  have hm' := (div_lt_iff₀ hnr).1 hm
  have hr' := (div_lt_iff₀ hnr).1 hr
  rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hnr.ne'] at hm'
  have hfit : (a : ℝ)+(b : ℝ)+(c : ℝ) < n := by linarith only [hu',hm',hr']
  refine ⟨by exact_mod_cast hfit.le, ?_⟩
  by_contra! hc
  have hcz : c = 0 := by omega
  subst c
  simp only [Nat.cast_zero, add_zero] at hfail
  linarith only [hm,hfail]

section SourceRamps

open OddTwin.Mark

/-- Absolute bound for the exact two-ramp source allocation with a
specified selected union, including overlapping allocations. -/
theorem source_double_sieve_coeff_abs_le {α : Type*} [DecidableEq α]
    (w : α → ℝ) (h j Δ : ℝ) (V : Finset α) (hΔ : 0 < Δ) :
    |doubleSieveUnionCoeff
      (fun t => mobiusSign t * sieveRamp h Δ (mass w t))
      (fun t => mobiusSign t * sieveRamp j Δ (mass w t)) V| ≤ (4 : ℝ)^V.card := by
  classical
  have hA (r : ℝ) (t : Finset α) : |mobiusSign t * sieveRamp r Δ (mass w t)| ≤ 1 := by
    have hρ : 0 ≤ sieveRamp r Δ (mass w t) := by
      unfold sieveRamp
      positivity
    rw [abs_mul, abs_of_nonneg hρ]
    have hs : |mobiusSign t| = 1 := by simp [mobiusSign,abs_pow]
    rw [hs,one_mul]
    exact min_le_left _ _
  unfold doubleSieveUnionCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ (V.powerset ×ˢ V.powerset).filter (fun Q => Q.1 ∪ Q.2 = V), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul,← mul_one (1 : ℝ)]
      exact mul_le_mul (hA h p.1) (hA j p.2) (abs_nonneg _) (by norm_num)
    _ ≤ ∑ _p ∈ V.powerset ×ˢ V.powerset, (1 : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
    _ = _ := by
      simp [Finset.card_product,Finset.card_powerset, Nat.cast_pow, ← mul_pow]

end SourceRamps

section KappaFamily

/-- Exact scaling from the rough count with deadline y+1≥κn. -/
theorem locked_budget_kappa_rate (n y : ℕ) (κ B S : ℝ)
    (hn : 0 < n) (hκ : 0 < κ) (hB : 0 ≤ B) (hS : 0 < S)
    (hy : κ*(n : ℝ) ≤ (y+1 : ℝ)) :
    (n : ℝ)^2*B/(S*(y+1 : ℝ)^3) ≤ B/(S*κ^3*n) := by
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy' : κ^3*(n : ℝ)^3 ≤ (y+1 : ℝ)^3 := by
    rw [← mul_pow]
    gcongr
  calc
    _ ≤ (n : ℝ)^2*B/(S*(κ^3*(n : ℝ)^3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    _ = _ := by
      field_simp [hS.ne',hκ.ne',hnr.ne']

/-- No hidden degree-pair factor: every normalized fixed-κ family
loses exactly the number of distinct allowed degree triples in this
absolute bound. A fixed family, or any o(n) family with B uniformly
bounded, therefore vanishes uniformly in the affine parameters. -/
theorem signed_locked_family_kappa_rate
    (n y : ℕ) (κ B : ℝ) (slope : Fˣ) (h : F[X]) (D : Finset (ℕ × ℕ × ℕ))
    (w : ∀ t : ℕ × ℕ × ℕ, lockedTripleTerms F n y t.1 t.2.1 t.2.2 slope h → ℝ)
    (hn : 0 < n) (hκ : 0 < κ) (hB : 0 ≤ B) (hy : κ*(n : ℝ) ≤ (y+1 : ℝ))
    (hq : 2 < Fintype.card F) (hh : h ∈ OddTwin.admissibleShift F n slope)
    (hD : ∀ t ∈ D, t.1 + t.2.1 + t.2.2 ≤ n ∧ y < t.1 ∧ y < t.2.1 ∧ y < t.2.2)
    (hW : ∀ t ∈ D, ∀ z, |w t z| ≤ B) :
    |∑ t ∈ D, signedLockedTriple F n y t.1 t.2.1 t.2.2 slope h (w t)| ≤
      (D.card : ℝ)*(B/(OddTwin.singularSeries F 1 * κ^3 * n)) := by
  have hS := OddTwin.singularSeries_pos F hq (one_ne_zero : (1 : F[X]) ≠ 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ D, B/(OddTwin.singularSeries F 1 * κ^3 * n) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hdeg,ha,hb,hc⟩ := hD t ht
      exact (signed_locked_triple_bound F n y t.1 t.2.1 t.2.2 slope h (w t) B
        hB (hW t ht) hq hh hdeg ha hb hc).trans
          (locked_budget_kappa_rate n y κ B _ hn hκ hB hS hy)
    _ = _ := by simp [nsmul_eq_mul]

end KappaFamily

section ThinOverhang

open OddTwin.Mark SelectedBand

/-- For the actual clipped ramps, a term on the failed side with
overhang t has product at most (t−2 overlap)²/(16 Δ²). Moreover its
actual selected union lies within t/2 of the sum of its layer caps.
The shifts in this formula are normalized masses, not integer slot
indices. -/
theorem thin_failed_selected_ramps {α : Type*} [DecidableEq α]
    (w : α → ℝ) (u m h j Δ : ℝ) (L R : Finset α) (hΔ : 0 < Δ)
    (hw : ∀ i, 0 ≤ w i)
    (hL : layerCoeff w h Δ L ≠ 0) (hR : layerCoeff w j Δ R ≠ 0)
    (hfail : 1 ≤ m+2*(u+mass w (L∪R))) :
    let t := m+2*(u+h+j)-1
    let o := mass w (L∩R)
    0 ≤ t-2*o ∧
    h+j-t/2 ≤ mass w (L∪R) ∧ mass w (L∪R) ≤ h+j ∧
    sieveRamp h Δ (mass w L) * sieveRamp j Δ (mass w R) ≤
      min 1 ((t-2*o)^2/(16*Δ^2)) := by
  dsimp only
  let t := m+2*(u+h+j)-1
  let o := mass w (L∩R)
  let A := h-mass w L
  let B := j-mass w R
  have he : mass w (L∪R)+o = mass w L+mass w R := Finset.sum_union_inter
  have hm : 2*(A+B+o) ≤ t := by dsimp only [A,B,t]; linarith only [he,hfail]
  have ho : 0 ≤ o := Finset.sum_nonneg (fun i _ => hw i)
  have hs {r : ℝ} {S : Finset α} (hS : layerCoeff w r Δ S ≠ 0) :
      0 < r-mass w S := by
    by_contra! hn
    apply hS
    simp [layerCoeff,sieveRamp,max_eq_left hn]
  have hA : 0 < A := hs hL
  have hB : 0 < B := hs hR
  have ht : 0 ≤ t-2*o := by linarith only [hm,hA,hB]
  have hu₁ : h+j-t/2 ≤ mass w (L∪R) := by dsimp [t]; linarith only [hfail]
  have hu₂ : mass w (L∪R) ≤ h+j := by
    dsimp only [A,B] at hA hB
    linarith only [he,ho,hA,hB]
  change 0 ≤ t-2*o ∧ h+j-t/2 ≤ mass w (L∪R) ∧ mass w (L∪R) ≤ h+j ∧ _
  refine ⟨ht,hu₁,hu₂,le_min ?_ ?_⟩
  · have hrB : 0 ≤ sieveRamp j Δ (mass w R) := by unfold sieveRamp; positivity
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) hrB zero_le_one).trans_eq (one_mul _)
  · have hL' : sieveRamp h Δ (mass w L) ≤ A/Δ := by
      change min 1 (max 0 A/Δ) ≤ A/Δ
      rw [max_eq_right hA.le]
      exact min_le_right _ _
    have hR' : sieveRamp j Δ (mass w R) ≤ B/Δ := by
      change min 1 (max 0 B/Δ) ≤ B/Δ
      rw [max_eq_right hB.le]
      exact min_le_right _ _
    have hrB : 0 ≤ sieveRamp j Δ (mass w R) := by unfold sieveRamp; positivity
    have hsum : A+B ≤ (t-2*o)/2 := by linarith only [hm]
    have hsq := mul_self_le_mul_self (add_nonneg hA.le hB.le) hsum
    have hprod : A*B ≤ (t-2*o)^2/16 := by
      nlinarith only [hsq,sq_nonneg (A-B)]
    calc
      _ ≤ (A/Δ)*(B/Δ) := mul_le_mul hL' hR' hrB (div_nonneg hA.le hΔ.le)
      _ = (A*B)/Δ^2 := by ring
      _ ≤ ((t-2*o)^2/16)/Δ^2 := div_le_div_of_nonneg_right hprod (sq_nonneg Δ)
      _ = _ := by ring

/-- The narrow-overhang ramp estimate applies to the actual merged
coefficient, after the exact sum over overlapping allocations. -/
theorem thin_failed_actual_union_coefficient {α : Type*} [DecidableEq α]
    (w : α → ℝ) (u m h j Δ T : ℝ) (V : Finset α)
    (hΔ : 0 < Δ) (hw : ∀ i, 0 ≤ w i)
    (hfail : 1 ≤ m+2*(u+mass w V)) (ht : m+2*(u+h+j)-1 ≤ T) :
    let P := doubleSieveUnionCoeff (layerCoeff w h Δ) (layerCoeff w j Δ) V
    |P| ≤ (4 : ℝ)^V.card * (T^2/(16*Δ^2)) ∧
    (P ≠ 0 → 0 ≤ m+2*(u+h+j)-1 ∧ h+j-T/2 ≤ mass w V ∧ mass w V ≤ h+j) := by
  classical
  let M := (V.powerset ×ˢ V.powerset).filter (fun Q => Q.1∪Q.2=V)
  let P (Q : Finset α × Finset α) := layerCoeff w h Δ Q.1 * layerCoeff w j Δ Q.2
  let B := T^2/(16*Δ^2)
  change |∑ Q ∈ M, P Q| ≤ (4 : ℝ)^V.card * B ∧ (_ → _)
  have hh (Q : Finset α × Finset α) (hQ : Q ∈ M) (hP : P Q ≠ 0) :
      let t := m+2*(u+h+j)-1
      let o := mass w (Q.1∩Q.2)
      0 ≤ o ∧ 0 ≤ t-2*o ∧ h+j-t/2 ≤ mass w V ∧ mass w V ≤ h+j ∧ |P Q| ≤ B := by
    dsimp only
    have he := (Finset.mem_filter.1 hQ).2
    have hf : 1 ≤ m+2*(u+mass w (Q.1∪Q.2)) := he ▸ hfail
    have ho : 0 ≤ mass w (Q.1∩Q.2) := Finset.sum_nonneg (fun i _ => hw i)
    have hl : layerCoeff w h Δ Q.1 ≠ 0 := fun he₁ => hP (by simp [P,he₁])
    have hr : layerCoeff w j Δ Q.2 ≠ 0 := fun he₂ => hP (by simp [P,he₂])
    obtain ⟨ht₀,hlo,hhi,hamp⟩ := thin_failed_selected_ramps w u m h j Δ Q.1 Q.2 hΔ hw hl hr hf
    rw [he] at hlo hhi
    refine ⟨ho,ht₀,hlo,hhi,?_⟩
    have hs (r : ℝ) (S : Finset α) : |layerCoeff w r Δ S| = sieveRamp r Δ (mass w S) := by
      unfold layerCoeff
      rw [abs_mul,show |mobiusSign S| = 1 by simp [mobiusSign,abs_pow],one_mul]
      exact abs_of_nonneg (by unfold sieveRamp; positivity)
    have hp : m+2*(u+h+j)-1-2*mass w (Q.1∩Q.2) ≤ T := by
      linarith only [ht,ho]
    have hsq : (m+2*(u+h+j)-1-2*mass w (Q.1∩Q.2))^2 ≤ T^2 := by gcongr
    unfold P B
    rw [abs_mul,hs,hs]
    exact hamp.trans ((min_le_right _ _).trans
      (div_le_div_of_nonneg_right hsq (by positivity)))
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _Q ∈ M, B := by
        refine Finset.sum_le_sum (fun Q hQ => ?_)
        by_cases hp : P Q = 0
        · rw [hp,abs_zero]; dsimp [B]; positivity
        · exact (hh Q hQ hp).2.2.2.2
      _ ≤ ∑ _Q ∈ V.powerset ×ˢ V.powerset, B := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by dsimp [B]; positivity)
      _ = _ := by simp [Finset.card_product,Finset.card_powerset,Nat.cast_pow,← mul_pow]
  · intro hne
    change (∑ Q ∈ M, P Q) ≠ 0 at hne
    have hex : ∃ Q ∈ M, P Q ≠ 0 := by
      by_contra! hn
      exact hne (Finset.sum_eq_zero hn)
    obtain ⟨Q,hQ,hP⟩ := hex
    obtain ⟨ho,ht₀,hlo,hhi,_⟩ := hh Q hQ hP
    exact ⟨by linarith only [ho,ht₀], by linarith only [hlo,ht],hhi⟩

/-- Conversion of the literal normalized overhang and selected union
into the two exact integer-degree windows used below. -/
theorem thin_actual_degree_windows (n a b c : ℕ) (Γ T : ℝ) (hn : 0 < n)
    (ht₀ : 0 ≤ (a : ℝ)/n+2*((b : ℝ)/n+Γ)-1)
    (ht : (a : ℝ)/n+2*((b : ℝ)/n+Γ)-1 ≤ T)
    (hc : Γ-T/2 ≤ (c : ℝ)/n ∧ (c : ℝ)/n ≤ Γ) :
    (n : ℝ)*(1-2*Γ)-2*b ≤ (a : ℝ) ∧
    (a : ℝ) ≤ (n : ℝ)*(1-2*Γ)-2*b+n*T ∧
    (n : ℝ)*(Γ-T/2) ≤ (c : ℝ) ∧ (c : ℝ) ≤ n*Γ := by
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : ((a : ℝ)/n+2*((b : ℝ)/n+Γ)-1)*(n : ℝ) =
      (a : ℝ) +2*b+2*Γ*n-n := by field_simp [hnr.ne']; ring
  have hbL := mul_nonneg ht₀ hnr.le
  have hbR := mul_le_mul_of_nonneg_right ht hnr.le
  rw [he] at hbL hbR
  exact ⟨by linarith only [hbL], by linarith only [hbR],
    by simpa only [mul_comm] using (le_div_iff₀ hnr).1 hc.1,
    by simpa only [mul_comm] using (div_le_iff₀ hnr).1 hc.2⟩

/-- A finite set of integer degrees in a real interval of width L
has cardinal at most L+1. No asymptotic density is substituted. -/
theorem card_degrees_in_real_width (S : Finset ℕ) (a L : ℝ) (hL : 0 ≤ L)
    (hS : ∀ j ∈ S, a ≤ (j : ℝ) ∧ (j : ℝ) ≤ a+L) :
    (S.card : ℝ) ≤ L+1 := by
  by_cases hs : S.Nonempty
  · let lo := S.min' hs
    let hi := S.max' hs
    have hl := (hS lo (Finset.min'_mem S hs)).1
    have hh := (hS hi (Finset.max'_mem S hs)).2
    have he : S ⊆ Finset.Icc lo hi := fun j hj =>
      Finset.mem_Icc.2 ⟨Finset.min'_le S j hj,Finset.le_max' S j hj⟩
    have hcard := Finset.card_le_card he
    rw [Nat.card_Icc] at hcard
    have hmin : lo ≤ hi+1 := le_trans (Finset.min'_le_max' S hs) (Nat.le_succ _)
    have hcast : (S.card : ℝ) ≤ ((hi+1-lo : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    rw [Nat.cast_sub hmin,Nat.cast_add,Nat.cast_one] at hcast
    linarith only [hcast,hl,hh]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    simp [hs]
    linarith only [hL]

/-- Narrow overhang restricts two integer degrees in each original
mark slice. The centers may depend arbitrarily on the original mark
degree, allowing the source's height choice to vary by cell. -/
theorem thin_locked_degree_card (n : ℕ) (T : ℝ) (Γ : ℕ → ℝ)
    (D : Finset (ℕ × ℕ × ℕ)) (hT : 0 ≤ T)
    (hD : ∀ z ∈ D, z.2.1 ≤ n ∧
      (n : ℝ)*(1-2*Γ z.2.1)-2*z.2.1 ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (n : ℝ)*(1-2*Γ z.2.1)-2*z.2.1+n*T ∧
      (n : ℝ)*(Γ z.2.1-T/2) ≤ (z.2.2 : ℝ) ∧
      (z.2.2 : ℝ) ≤ n*(Γ z.2.1)) :
    (D.card : ℝ) ≤ ((n : ℝ)+1)*(n*T+1)*(n*T/2+1) := by
  let S := Finset.range (n+1)
  let B (b : ℕ) := D.filter (fun z => z.2.1 = b)
  let A (b : ℕ) := (B b).image (fun z => z.1)
  let C (b : ℕ) := (B b).image (fun z => z.2.2)
  have hA (b : ℕ) : ((A b).card : ℝ) ≤ n*T+1 := by
    apply card_degrees_in_real_width _ ((n : ℝ)*(1-2*Γ b)-2*b) (n*T) (by positivity)
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨hzD,hzb⟩ := Finset.mem_filter.1 hz
    obtain ⟨_,hl,hh,_⟩ := hD z hzD
    simpa only [hzb] using And.intro hl hh
  have hC (b : ℕ) : ((C b).card : ℝ) ≤ n*T/2+1 := by
    apply card_degrees_in_real_width _ ((n : ℝ)*(Γ b-T/2)) (n*T/2) (by positivity)
    intro c hc
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hzD,hzb⟩ := Finset.mem_filter.1 hz
    obtain ⟨_,_,_,hl,hh⟩ := hD z hzD
    rw [hzb] at hl hh
    exact ⟨hl,hh.trans_eq (by ring)⟩
  have hB (b : ℕ) : ((B b).card : ℝ) ≤ (n*T+1)*(n*T/2+1) := by
    have hc : (B b).card ≤ (A b ×ˢ C b).card := by
      apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ × ℕ => (z.1,z.2.2))
      · intro z hz
        exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
      · intro z hz z' hz' he
        have hz₁ := (Finset.mem_filter.1 hz).2
        have hz₂ := (Finset.mem_filter.1 hz').2
        change (z.1,z.2.2) = (z'.1,z'.2.2) at he
        obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
        exact Prod.ext he₁ (Prod.ext (hz₁.trans hz₂.symm) he₂)
    rw [Finset.card_product] at hc
    exact (by exact_mod_cast hc : ((B b).card : ℝ) ≤ ((A b).card : ℝ)*((C b).card : ℝ)).trans
      (mul_le_mul (hA b) (hC b) (Nat.cast_nonneg _) (by positivity))
  have he : D.card = ∑ b ∈ S, (B b).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun z => z.2.1) (fun z hz =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (hD z hz).1))
  rw [he,Nat.cast_sum]
  calc
    _ ≤ ∑ _b ∈ S, (n*T+1)*(n*T/2+1) := Finset.sum_le_sum (fun b _ => hB b)
    _ = _ := by simp [S,nsmul_eq_mul,mul_assoc]

/-- Exact fixed-κ absolute budget when the extra signed summands are
weighted by the actual clipped-ramp overhang bound. No comparison
model density or input about primes in short progressions appears. -/
theorem signed_locked_thin_overhang_bound
    (n y : ℕ) (κ B Δ T : ℝ) (Γ : ℕ → ℝ) (slope : Fˣ) (h : F[X])
    (D : Finset (ℕ × ℕ × ℕ))
    (w : ∀ t : ℕ × ℕ × ℕ, lockedTripleTerms F n y t.1 t.2.1 t.2.2 slope h → ℝ)
    (hn : 0 < n) (hκ : 0 < κ) (hB : 0 ≤ B) (hΔ : 0 < Δ) (hT : 0 ≤ T)
    (hy : κ*(n : ℝ) ≤ (y+1 : ℝ))
    (hq : 2 < Fintype.card F) (hh : h ∈ OddTwin.admissibleShift F n slope)
    (hD : ∀ t ∈ D, t.1+t.2.1+t.2.2 ≤ n ∧ y < t.1 ∧ y < t.2.1 ∧ y < t.2.2)
    (hthin : ∀ z ∈ D, z.2.1 ≤ n ∧
      (n : ℝ)*(1-2*Γ z.2.1)-2*z.2.1 ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (n : ℝ)*(1-2*Γ z.2.1)-2*z.2.1+n*T ∧
      (n : ℝ)*(Γ z.2.1-T/2) ≤ (z.2.2 : ℝ) ∧
      (z.2.2 : ℝ) ≤ n*(Γ z.2.1))
    (hW : ∀ t ∈ D, ∀ z, |w t z| ≤ B*(T^2/(16*Δ^2))) :
    |∑ t ∈ D, signedLockedTriple F n y t.1 t.2.1 t.2.2 slope h (w t)| ≤
      (((n : ℝ)+1)*(n*T+1)*(n*T/2+1))*
        (B*(T^2/(16*Δ^2))/(OddTwin.singularSeries F 1 * κ^3 * n)) := by
  have hS := OddTwin.singularSeries_pos F hq (one_ne_zero : (1 : F[X]) ≠ 0)
  refine (signed_locked_family_kappa_rate F n y κ (B*(T^2/(16*Δ^2))) slope h D w
    hn hκ (by positivity) hy hq hh hD hW).trans ?_
  exact mul_le_mul_of_nonneg_right (thin_locked_degree_card n T Γ D hT hthin) (by positivity)

end ThinOverhang

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.RoughBudget
