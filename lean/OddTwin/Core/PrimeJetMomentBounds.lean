module

public import OddTwin.Core.PrimeJetInverseRoots
public import OddTwin.Core.PolynomialPrimeLower
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic

/-! Complete Frobenius-prime support and the exact moment norm bound.
All estimates are for a fixed ray character and modulus. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.PolynomialPrimeLower OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments
open OddTwin.PrimeJetInverseRoots

namespace OddTwin.PrimeJetMomentBounds

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The complete Frobenius-prime set, before excluding factors of I. -/
def completePrimes (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  (normalizedFactors (frobeniusPolynomial (F := F) n)).toFinset

theorem mem_completePrimes {n : ℕ} (hn : 0<n) {P : F[X]} :
    P ∈ completePrimes F n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n := by
  rw [completePrimes,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff
    (frobeniusPolynomial_monic hn).ne_zero]
  constructor
  · rintro ⟨hp,hm,h⟩
    exact ⟨hm,hp,(hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).mpr
      (by simpa only [frobeniusPolynomial,Nat.card_eq_fintype_card] using h)⟩
  · rintro ⟨hm,hp,h⟩
    exact ⟨hp,hm,by
      simpa only [frobeniusPolynomial,Nat.card_eq_fintype_card] using
        (hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).mp h⟩

theorem sum_completePrime_degrees {n : ℕ} (hn : 0<n) :
    (∑ P ∈ completePrimes F n, P.natDegree)=Fintype.card F^n := by
  let f := frobeniusPolynomial (F := F) n
  have hf : f.Monic := frobeniusPolynomial_monic hn
  have hSQ : Squarefree f := frobeniusPolynomial_squarefree hn
  have hnodup := (squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hSQ
  let S := completePrimes F n
  have hprod : (∏ P ∈ S, P)=f := by
    rw [show (∏ P ∈ S, P) = S.val.prod by simp [Finset.prod_val]]
    dsimp only [S,completePrimes]
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hnodup,prod_normalizedFactors_eq hf.ne_zero,
      hf.normalize_eq_self]
  calc
    _ = (∏ P ∈ S, P).natDegree :=
      (natDegree_prod_of_monic _ _ fun _ hp => (mem_completePrimes hn).mp hp |>.1).symm
    _ = f.natDegree := by rw [hprod]
    _ = _ := natDegree_X_pow_sub_X (Nat.one_lt_pow hn.ne' Fintype.one_lt_card)

section Reindex

variable {A : Type*} [CommRing A]

omit [Field F] [Fintype F] in
private theorem one_exponent_sum (d n : ℕ) (hd : 0<d) (hn : 0<n) (v : ℕ → A) :
    (∑ k ∈ range n, if (k+1)*d=n then v (k+1) else 0) =
      if d∣n then v (n/d) else 0 := by
  by_cases h : d∣n
  · rw [ite_eq_left h]
    let k := n/d-1
    have hp : (n/d)*d=n := Nat.div_mul_cancel h
    have hpos : 0<n/d := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,zero_mul] at hp
      exact hn.ne' hp.symm
    have hk : k+1=n/d := Nat.sub_add_cancel hpos
    have hkn : k<n := by have := Nat.div_le_self n d; omega
    rw [sum_eq_single_of_mem k (mem_range.mpr hkn),hk,ite_eq_left hp]
    intro l _ hl
    apply ite_eq_right
    intro he
    apply hl
    have hkn' : (k+1)*d=n := by rw [hk,hp]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd (he.trans hkn'.symm))
  · rw [ite_eq_right h]
    exact sum_eq_zero (fun k _ => ite_eq_right (fun he => h ⟨k+1,(mul_comm _ _).trans he |>.symm⟩))

/-- Exactly one exponent for each complete Frobenius prime; ramified
primes contribute zero via the actual ray-character value. -/
theorem rayPrimeMoment_eq_complete_sum {I : F[X]} {h n : ℕ}
    (χ : RayGroup I h →* A) (hn : 0<n) :
    rayPrimeMoment I χ n =
      ∑ P ∈ completePrimes F n, (P.natDegree : A)*rayPrimeValue I χ P^(n/P.natDegree) := by
  let s := reducedPrimesThrough I n
  let T := s.filter (fun P => P.natDegree∣n)
  let f (P : F[X]) (k : ℕ) := (P.natDegree : A)*rayPrimeValue I χ P^k
  have hT : T⊆completePrimes F n := by
    intro P hP
    obtain ⟨hs,hd⟩ := mem_filter.mp hP
    obtain ⟨hm,hi,_,_⟩ := mem_reducedPrimesThrough.mp hs
    exact (mem_completePrimes hn).mpr ⟨hm,hi,hd⟩
  calc
    _ = ∑ P ∈ s, if P.natDegree∣n then f P (n/P.natDegree) else 0 := by
      apply sum_congr rfl
      intro P hP
      exact one_exponent_sum P.natDegree n (mem_reducedPrimesThrough.mp hP).2.1.natDegree_pos hn (f P)
    _ = ∑ P ∈ T, f P (n/P.natDegree) := (sum_filter _ _).symm
    _ = _ := by
      refine sum_subset hT ?_
      intro P hP hPT
      obtain ⟨hm,hi,hd⟩ := (mem_completePrimes hn).mp hP
      have hc : ¬ IsCoprime I P := fun hc =>
        hPT (mem_filter.mpr ⟨mem_reducedPrimesThrough.mpr ⟨hm,hi,Nat.le_of_dvd hn hd,hc⟩,hd⟩)
      have hp : n/P.natDegree ≠ 0 := by
        intro hz
        have hh := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at hh
        exact hn.ne' hh.symm
      change (P.natDegree : A)*rayPrimeValue I χ P^(n/P.natDegree) = 0
      rw [rayPrimeValue,dite_eq_right (fun h => hc h.2),zero_pow hp,mul_zero]

end Reindex

private theorem norm_finite_character_one {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (a : G) : ‖χ a‖=1 := by
  have hN : 0<Fintype.card G := Fintype.card_pos
  have he : (χ a)^Fintype.card G=1 := by rw [← map_pow,pow_card_eq_one,map_one]
  have hh := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_pow,norm_one] at hh
  rcases lt_trichotomy ‖χ a‖ 1 with h | h | h
  · exact False.elim ((pow_lt_one₀ (norm_nonneg _) h hN.ne').ne hh)
  · exact h
  · exact False.elim ((one_lt_pow₀ h hN.ne').ne' hh)

theorem norm_rayPrimeValue_le_one {I : F[X]} (hI : I.Monic)
    {h : ℕ} (χ : RayGroup I h →* ℂ) (P : F[X]) : ‖rayPrimeValue I χ P‖≤1 := by
  let : Fintype (RayGroup I h) := rayGroupFintype hI h
  by_cases hp : P.Monic ∧ IsCoprime I P
  · rw [rayPrimeValue,dite_eq_left hp,norm_finite_character_one]
  · simp [rayPrimeValue,hp]

/-- Exact Frobenius degree identity implies the uniform q^n magnitude
bound for every actual ray moment. -/
theorem norm_rayPrimeMoment_le {I : F[X]} (hI : I.Monic) {h n : ℕ}
    (χ : RayGroup I h →* ℂ) (hn : 0<n) :
    ‖rayPrimeMoment I χ n‖≤(Fintype.card F : ℝ)^n := by
  rw [rayPrimeMoment_eq_complete_sum χ hn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ P ∈ completePrimes F n, (P.natDegree : ℝ) := by
      apply sum_le_sum
      intro P _
      rw [norm_mul,norm_pow,Complex.norm_natCast]
      apply mul_le_of_le_one_right (by positivity)
      exact pow_le_one₀ (norm_nonneg _) (norm_rayPrimeValue_le_one hI χ P)
    _ = _ := by exact_mod_cast (sum_completePrime_degrees (F := F) hn)

/-- Total degree of the fixed primes omitted at Frobenius degree n. -/
def omittedFrobeniusDegrees (I : F[X]) (n : ℕ) : ℕ :=
  ∑ P ∈ (completePrimes F n).filter (fun P => ¬ IsCoprime I P), P.natDegree

theorem omittedFrobeniusDegrees_le {I : F[X]} (hI : I ≠ 0) {n : ℕ} (hn : 0<n) :
    omittedFrobeniusDegrees I n ≤ I.natDegree := by
  let S := (completePrimes F n).filter (fun P => ¬ IsCoprime I P)
  let T := (normalizedFactors I).toFinset
  have hSub : S⊆T := by
    intro P hP
    have hp := (mem_completePrimes hn).mp (mem_filter.mp hP).1
    have hc : ¬ IsCoprime P I := fun h => (mem_filter.mp hP).2 h.symm
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hI).mpr
      ⟨hp.2.1,hp.1,hp.2.1.dvd_iff_not_isCoprime.mpr hc⟩)
  calc
    _ ≤ ∑ P ∈ T, P.natDegree := sum_le_sum_of_subset hSub
    _ ≤ ∑ P ∈ T, (normalizedFactors I).count P*P.natDegree := by
      apply sum_le_sum
      intro P hP
      have hc := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right P.natDegree hc
    _ = ((normalizedFactors I).map natDegree).sum := by
      rw [sum_multiset_map_count]
      simp only [T,nsmul_eq_mul,Nat.cast_id]
    _ = I.natDegree := sum_natDegree_normalizedFactors I

/-- The principal moment is q^n minus a nonnegative defect bounded
by the degree of the fixed modulus, independently of n. -/
theorem rayPrimeMoment_principal {I : F[X]} {h n : ℕ} (hn : 0<n) :
    rayPrimeMoment I (1 : RayGroup I h →* ℂ) n =
      (Fintype.card F : ℂ)^n - (omittedFrobeniusDegrees I n : ℂ) := by
  let S := completePrimes F n
  let f (P : F[X]) : ℂ := P.natDegree
  have hsum : ∑ P ∈ S, f P=(Fintype.card F : ℂ)^n := by
    change (∑ P ∈ completePrimes F n, (P.natDegree : ℂ))=(Fintype.card F : ℂ)^n
    exact_mod_cast (sum_completePrime_degrees (F := F) hn)
  have hpart := sum_filter_add_sum_filter_not S (fun P => IsCoprime I P) f
  have hMissing : (omittedFrobeniusDegrees I n : ℂ) =
      ∑ P ∈ S.filter (fun P => ¬IsCoprime I P), f P := by
    change ((∑ P ∈ (completePrimes F n).filter (fun P => ¬ IsCoprime I P), P.natDegree : ℕ) : ℂ) = _
    rw [Nat.cast_sum]
  rw [rayPrimeMoment_eq_complete_sum _ hn,hMissing,← hsum,← hpart,add_sub_cancel_right]
  rw [sum_filter]
  apply sum_congr rfl
  intro P hP
  obtain ⟨hm,_,hd⟩ := (mem_completePrimes hn).mp hP
  have hp : n/P.natDegree ≠ 0 := by
    intro hz
    have hh := Nat.div_mul_cancel hd
    rw [hz,zero_mul] at hh
    exact hn.ne' hh.symm
  by_cases hc : IsCoprime I P
  · simp [rayPrimeValue,hm,hc,f]
  · simp [rayPrimeValue,hc,hp]

/-- A polynomial Vandermonde separator extracts the individual
mass of one complex frequency from consecutive power sums. -/
theorem isolate_moment_by_polynomial (S : Finset ℂ) (w : ℂ → ℂ) (a : ℂ) (ha : a ∈ S)
    (n : ℕ) :
    let L : ℂ[X] := ∏ z ∈ S.erase a, (X-C z)
    (∑ j ∈ range (L.natDegree+1), L.coeff j*(∑ z ∈ S, w z*z^(n+j))) =
      w a*a^n*L.eval a := by
  let L : ℂ[X] := ∏ z ∈ S.erase a, (X-C z)
  have hL (z : ℂ) (hz : z ∈ S) (hza : z≠a) : L.eval z=0 := by
    dsimp only [L]
    rw [eval_prod]
    apply prod_eq_zero (mem_erase.mpr ⟨hza,hz⟩)
    simp
  change _ = w a*a^n*L.eval a
  calc
    _ = ∑ z ∈ S, ∑ j ∈ range (L.natDegree+1), (w z*z^n)*(L.coeff j*z^j) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = ∑ z ∈ S, w z*z^n*L.eval z := by
      apply sum_congr rfl
      intro z _
      rw [eval_eq_sum_range, mul_sum]
    _ = _ := by
      apply sum_eq_single_of_mem a ha
      intro z hz hza
      rw [hL z hz hza,mul_zero]

open Filter

/-- Bounded finite complex power sums force each frequency of nonzero
weight to lie in the same radius. No non-cancellation assertion is
assumed: the separator handles equal-modulus phases exactly. -/
theorem norm_frequency_le_of_moments (S : Finset ℂ) (w : ℂ → ℂ) (a : ℂ)
    (ha : a ∈ S) (hwa : w a≠0) {q : ℝ} (hq : 0<q)
    (hMom : ∀ n : ℕ, 0<n → ‖∑ z ∈ S, w z*z^n‖≤q^n) : ‖a‖≤q := by
  let L : ℂ[X] := ∏ z ∈ S.erase a, (X-C z)
  let B := ∑ j ∈ range (L.natDegree+1), ‖L.coeff j‖*q^j
  let c := ‖w a*L.eval a‖
  have hL : L.eval a≠0 := by
    dsimp only [L]
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro z hz
    simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact (mem_erase.mp hz).1.symm
  have hc : 0<c := norm_pos_iff.mpr (mul_ne_zero hwa hL)
  have hb (n : ℕ) (hn : 0<n) : c*‖a‖^n≤q^n*B := by
    have he := isolate_moment_by_polynomial S w a ha n
    change (∑ j ∈ range (L.natDegree+1), L.coeff j*(∑ z ∈ S, w z*z^(n+j))) =
      w a*a^n*L.eval a at he
    calc
      _ = ‖w a*a^n*L.eval a‖ := by
        rw [show w a*a^n*L.eval a=(w a*L.eval a)*a^n by ring,norm_mul,norm_pow]
      _ ≤ ∑ j ∈ range (L.natDegree+1), ‖L.coeff j*(∑ z ∈ S, w z*z^(n+j))‖ := by
        rw [← he]
        exact norm_sum_le _ _
      _ ≤ ∑ j ∈ range (L.natDegree+1), ‖L.coeff j‖*q^(n+j) := by
        apply sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hMom _ (by omega)) (norm_nonneg _)
      _ = _ := by
        rw [show B = ∑ j ∈ range (L.natDegree+1), ‖L.coeff j‖*q^j from rfl,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_add]
        ring
  by_contra! hqa
  have hPow := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hq).mpr hqa)
  obtain ⟨n,hn,hBig⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_atTop.mp hPow) (B/c+1))).exists
  have hB : (‖a‖/q)^n≤B/c := by
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hq _) hc).mpr
    simpa only [mul_comm] using hb n hn
  linarith

/-- Every actual reciprocal root is in the closed q disk. This is
weaker than the strict boundary result needed for the PNT, and does
not assert the sharper Weil q^(1/2) bound. -/
theorem norm_rayInverseRoot_le {I : F[X]} (hI : I.Monic)
    {h : ℕ} {χ : RayGroup I h →* ℂ} (hχ : χ≠1)
    {a : ℂ} (ha : a ∈ (rayLPolynomial χ).reverse.roots) :
    ‖a‖≤(Fintype.card F : ℝ) := by
  let S := (rayLPolynomial χ).reverse.roots
  let w (z : ℂ) := (S.count z : ℂ)
  have ha' : a ∈ S.toFinset := Multiset.mem_toFinset.mpr ha
  have hw : w a≠0 := by
    dsimp only [w]
    exact_mod_cast (Multiset.count_pos.mpr ha).ne'
  refine norm_frequency_le_of_moments S.toFinset w a ha' hw (by positivity) ?_
  intro n hn
  have he : (S.map fun z => z^n).sum = ∑ z ∈ S.toFinset, w z*z^n := by
    rw [sum_multiset_map_count]
    simp [w,nsmul_eq_mul]
  rw [← he]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hMoment : -rayPrimeMoment I χ (k+1) = (S.map fun z => z^(k+1)).sum :=
    neg_eq_iff_eq_neg.mpr (rayPrimeMoment_eq_inverseRoot_power_sum hI hχ k)
  change ‖(S.map fun z => z^(k+1)).sum‖ ≤ _
  rw [← hMoment,norm_neg]
  exact norm_rayPrimeMoment_le hI χ hn

/-- At a unit complex phase, 3+4 Re z+Re(z²) is an exact square. -/
theorem unit_trig_nonneg (z : ℂ) (hz : ‖z‖=1) :
    0≤(3+4*z+z^2).re := by
  have he := Complex.normSq_eq_norm_sq z
  rw [hz,one_pow,Complex.normSq_apply] at he
  simp only [Complex.add_re,Complex.re_ofNat,Complex.mul_re,Complex.im_ofNat,zero_mul,sub_zero,pow_two]
  nlinarith [sq_nonneg (1+z.re)]

/-- Exact nonnegative three-character moment combination used in
the strict boundary argument. It is established prime by prime,
with the same fixed prime exclusions in all three terms. -/
theorem rayPrimeMoment_trig_nonneg {I : F[X]} (hI : I.Monic)
    {h n : ℕ} (χ : RayGroup I h →* ℂ) {z : ℂ} (hz : ‖z‖=1) (hn : 0<n) :
    0≤(3*rayPrimeMoment I (1 : RayGroup I h →* ℂ) n +
        4*z^n*rayPrimeMoment I χ n +
        (z^2)^n*rayPrimeMoment I (χ^2) n).re := by
  let : Fintype (RayGroup I h) := rayGroupFintype hI h
  rw [rayPrimeMoment_eq_complete_sum _ hn,rayPrimeMoment_eq_complete_sum _ hn,
    rayPrimeMoment_eq_complete_sum _ hn]
  simp only [mul_sum,← sum_add_distrib]
  change 0 ≤ Complex.reAddGroupHom (∑ P ∈ completePrimes F n, _)
  rw [map_sum]
  apply sum_nonneg
  intro P hP
  obtain ⟨hPm,_,hd⟩ := (mem_completePrimes hn).mp hP
  have hk : n/P.natDegree ≠ 0 := by
    intro hzero
    have he := Nat.div_mul_cancel hd
    rw [hzero,zero_mul] at he
    exact hn.ne' he.symm
  by_cases hc : IsCoprime I P
  · let a := χ (rayLabel I h ⟨P,hPm,hc⟩)
    let v := z^n * a^(n/P.natDegree)
    have hv : ‖v‖=1 := by rw [show v = z^n*a^(n/P.natDegree) from rfl,norm_mul,norm_pow,norm_pow,hz,norm_finite_character_one,one_pow,one_pow,mul_one]
    have heSq : (χ^2) (rayLabel I h ⟨P,hPm,hc⟩)=a^2 := by
      dsimp only [a]
      rfl
    simp only [Complex.coe_reAddGroupHom]
    rw [rayPrimeValue,dite_eq_left ⟨hPm,hc⟩,MonoidHom.one_apply,one_pow,mul_one,
      rayPrimeValue,dite_eq_left ⟨hPm,hc⟩,rayPrimeValue,dite_eq_left ⟨hPm,hc⟩,heSq]
    have hh : 3*(P.natDegree : ℂ)+4*z^n*((P.natDegree : ℂ)*a^(n/P.natDegree))+
        (z^2)^n*((P.natDegree : ℂ)*(a^2)^(n/P.natDegree)) =
      (P.natDegree : ℂ)*(3+4*v+v^2) := by
      dsimp only [v]
      rw [mul_pow,pow_right_comm z 2 n,pow_right_comm a 2 (n/P.natDegree)]
      ring
    rw [hh,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact mul_nonneg (by positivity) (unit_trig_nonneg v hv)
  · simp only [Complex.coe_reAddGroupHom]
    simp [rayPrimeValue,hc,zero_pow hk]

end

end OddTwin.PrimeJetMomentBounds
