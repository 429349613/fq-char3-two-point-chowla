module

public import OddTwin.Core.PrimeJetRayLabels
public import OddTwin.Core.AsymmetricRough
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Tactic

/-! Exact weighted prime-power moments for the fixed ray labels.
This starts from monic factorization and degree, not a prime
equidistribution theorem. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.PrimeJetRayLabels
open OddTwin.AsymmetricRough (smallPrimes mem_smallPrimes)

namespace OddTwin.PrimeJetRayMoments

noncomputable section

variable {F : Type*} [Field F]

/-- Multiplication by a coprime monic power gives a bijection onto
the reduced monic fibre with that divisibility constraint. -/
def powerDivisibilityEquiv {I P : F[X]} (hP : P.Monic) (hPI : IsCoprime I P)
    {k n : ℕ} (hn : k*P.natDegree ≤ n) :
    ReducedAt I (n-k*P.natDegree) ≃ {f : ReducedAt I n // P^k ∣ f.1.1} := by
  have hPk : (P^k).Monic := hP.pow k
  let toFun (f : ReducedAt I (n-k*P.natDegree)) : {f : ReducedAt I n // P^k ∣ f.1.1} := by
    have hd : (P^k*f.1.1).natDegree=n := by
      rw [hPk.natDegree_mul f.1.2.1,natDegree_pow,f.1.2.2]
      omega
    exact ⟨⟨⟨P^k*f.1.1,hPk.mul f.1.2.1,hd⟩,(hPI.pow_right).mul_right f.2⟩,dvd_mul_right _ _⟩
  refine Equiv.ofBijective toFun ⟨?_,?_⟩
  · intro x y h
    have he : P^k*x.1.1=P^k*y.1.1 := congrArg (fun f : {f : ReducedAt I n // P^k ∣ f.1.1} => f.1.1.1) h
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hPk.ne_zero he))
  · rintro ⟨f,hf⟩
    obtain ⟨z,hz⟩ := hf
    have hzm : z.Monic := hPk.of_mul_monic_left (hz ▸ f.1.2.1)
    have hd := f.1.2.2
    rw [hz,hPk.natDegree_mul hzm,natDegree_pow] at hd
    have hc : IsCoprime I z := (hz ▸ f.2).of_mul_right_right
    let zz : ReducedAt I (n-k*P.natDegree) := ⟨⟨z,hzm,by omega⟩,hc⟩
    exact ⟨zz, Subtype.ext (Subtype.ext (Subtype.ext hz.symm))⟩

theorem powerDivisibilityEquiv_val {I P : F[X]} (hP : P.Monic) (hPI : IsCoprime I P)
    {k n : ℕ} (hn : k*P.natDegree ≤ n) (f : ReducedAt I (n-k*P.natDegree)) :
    (powerDivisibilityEquiv hP hPI hn f).1.1.1=P^k*f.1.1 := rfl

/-- Prime-power divisibility is exactly bounded multiplicity in the
normalized factor multiset of a nonzero polynomial. -/
theorem pow_dvd_iff_le_normalizedFactor_count {P f : F[X]} (hP : P.Monic)
    (hPi : Irreducible P) (hf : f ≠ 0) (k : ℕ) :
    P^k ∣ f ↔ k ≤ (normalizedFactors f).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hPi hf, hP.normalize_eq_self]
  norm_cast

variable [Fintype F]

/-- Finite set of reduced monic primes through a degree cutoff. -/
def reducedPrimesThrough (I : F[X]) (n : ℕ) : Finset F[X] :=
  (smallPrimes n).filter (fun P => IsCoprime I P)

@[simp] theorem mem_reducedPrimesThrough {I P : F[X]} {n : ℕ} :
    P ∈ reducedPrimesThrough I n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree≤n ∧ IsCoprime I P := by
  rw [reducedPrimesThrough,mem_filter,mem_smallPrimes]
  tauto

/-- In a reduced degree-n monic, every normalized factor is among
the bounded reduced primes. -/
theorem mem_normalizedFactor_reduced {I : F[X]} {n : ℕ} (f : ReducedAt I n)
    {P : F[X]} (hP : P ∈ normalizedFactors f.1.1) : P ∈ reducedPrimesThrough I n := by
  have h := (Polynomial.mem_normalizedFactors_iff f.1.2.1.ne_zero).mp hP
  have hdeg := natDegree_le_of_dvd h.2.2 f.1.2.1.ne_zero
  obtain ⟨z,hz⟩ := h.2.2
  exact mem_reducedPrimesThrough.mpr ⟨h.2.1,h.1,hdeg.trans_eq f.1.2.2,
    (hz ▸ f.2).of_mul_right_left⟩

/-- Exact weighted count of prime-power divisors of a degree-n
reduced monic: each prime contributes its degree once per exponent. -/
theorem sum_prime_power_divisor_degrees {I : F[X]} {n : ℕ} (f : ReducedAt I n) :
    (∑ P ∈ reducedPrimesThrough I n, ∑ k ∈ range n,
      if P^(k+1) ∣ f.1.1 then P.natDegree else 0)=n := by
  have hsum :
      (∑ P ∈ reducedPrimesThrough I n, (normalizedFactors f.1.1).count P * P.natDegree)=n := by
    calc
      _ = ∑ P ∈ (normalizedFactors f.1.1).toFinset, (normalizedFactors f.1.1).count P * P.natDegree := by
        symm
        refine sum_subset (fun P hP => mem_normalizedFactor_reduced f (Multiset.mem_toFinset.mp hP)) ?_
        intro P _ hP
        rw [Multiset.count_eq_zero_of_notMem (fun hz => hP (Multiset.mem_toFinset.mpr hz)),zero_mul]
      _ = ((normalizedFactors f.1.1).map natDegree).sum := by
        rw [sum_multiset_map_count]
        simp only [nsmul_eq_mul,Nat.cast_id]
      _ = n := by rw [sum_natDegree_normalizedFactors,f.1.2.2]
  refine (sum_congr rfl ?_).trans hsum
  intro P hP
  obtain ⟨hPm,hPi,_,_⟩ := mem_reducedPrimesThrough.mp hP
  let m := (normalizedFactors f.1.1).count P
  have hmdiv : P^m ∣ f.1.1 :=
    (pow_dvd_iff_le_normalizedFactor_count hPm hPi f.1.2.1.ne_zero m).mpr le_rfl
  have hmD := natDegree_le_of_dvd hmdiv f.1.2.1.ne_zero
  rw [natDegree_pow,f.1.2.2] at hmD
  have hm : m≤n := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left m (show 1≤P.natDegree from hPi.natDegree_pos)).trans hmD
  have hFilter : (range n).filter (fun k => P^(k+1) ∣ f.1.1)=range m := by
    ext k
    rw [mem_filter,mem_range,mem_range,pow_dvd_iff_le_normalizedFactor_count hPm hPi f.1.2.1.ne_zero]
    change (k<n ∧ k+1≤m) ↔ k<m
    omega
  rw [← sum_filter,hFilter,sum_const,card_range,nsmul_eq_mul]
  rfl

variable {A : Type*} [CommRing A]

/-- Character value on a monic prime, zero when the label is not
defined because of a factor of the excluded modulus. -/
def rayPrimeValue (I : F[X]) {h : ℕ} (χ : RayGroup I h →* A) (P : F[X]) : A :=
  if hP : P.Monic ∧ IsCoprime I P then χ (rayLabel I h ⟨P,hP⟩) else 0

/-- Removing a specified prime power factors out a literal
character power and leaves the reduced-monic coefficient. -/
theorem sum_ray_weight_power_divisor {I P : F[X]} (hm : P.Monic) (hc : IsCoprime I P)
    {h n k : ℕ} (χ : RayGroup I h →* A) (hn : k*P.natDegree ≤ n) :
    (let _ : Fintype (ReducedAt I n) := Fintype.ofFinite _
     ∑ f : ReducedAt I n, if P^k ∣ f.1.1 then χ (labelOfDegree I h n f) else 0) =
      rayPrimeValue I χ P ^ k * rayCoefficient I h χ (n-k*P.natDegree) := by
  let : Fintype (ReducedAt I n) := Fintype.ofFinite _
  let : Fintype (ReducedAt I (n-k*P.natDegree)) := Fintype.ofFinite _
  let U := {f : ReducedAt I n // P^k ∣ f.1.1}
  let e := powerDivisibilityEquiv hm hc hn
  let g (f : ReducedAt I n) := χ (labelOfDegree I h n f)
  have hs : (∑ f ∈ univ.filter (fun f : ReducedAt I n => P^k ∣ f.1.1), g f) =
       ∑ f : U, g f.1 :=
    sum_subtype (p := fun (f : ReducedAt I n) => P^k ∣ f.1.1) _ (by simp) g
  change (∑ f : ReducedAt I n, if P^k ∣ f.1.1 then g f else 0) = _
  rw [← sum_filter,hs,← Equiv.sum_comp e (fun f : U => g f.1)]
  change _ = rayPrimeValue I χ P ^ k *
    ∑ f : ReducedAt I (n-k*P.natDegree), χ (labelOfDegree I h (n-k*P.natDegree) f)
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  let z : reducedMonics I := ⟨P,hm,hc⟩
  let f' : reducedMonics I := ⟨f.1.1,f.1.2.1,f.2⟩
  let y : reducedMonics I := ⟨(e f).1.1.1,(e f).1.1.2.1,(e f).1.2⟩
  have he : y=z^k*f' := by
    apply Subtype.ext
    exact powerDivisibilityEquiv_val hm hc hn f
  change χ (rayLabel I h y)=rayPrimeValue I χ P ^ k * χ (rayLabel I h f')
  rw [he,map_mul,map_pow,map_mul,map_pow,rayPrimeValue,dite_eq_left ⟨hm,hc⟩]

/-- Exact coefficient identity behind the finite-prime expansion of
the logarithmic derivative. No size claim on its roots is used. -/
theorem rayCoefficient_logDerivative_trunc {I : F[X]} {h n : ℕ} (χ : RayGroup I h →* A) :
    (n : A)*rayCoefficient I h χ n =
      ∑ P ∈ reducedPrimesThrough I n, ∑ k ∈ range n,
        if (k+1)*P.natDegree ≤ n then
          (P.natDegree : A)*rayPrimeValue I χ P^(k+1)*rayCoefficient I h χ (n-(k+1)*P.natDegree)
        else 0 := by
  let : Fintype (ReducedAt I n) := Fintype.ofFinite _
  let g (f : ReducedAt I n) := χ (labelOfDegree I h n f)
  let S := reducedPrimesThrough I n
  have hdeg (f : ReducedAt I n) :
      (n : A)=∑ P ∈ S, ∑ k ∈ range n,
        if P^(k+1) ∣ f.1.1 then (P.natDegree : A) else 0 := by
    have he := congrArg (fun k : ℕ => (k : A)) (sum_prime_power_divisor_degrees f)
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using he.symm
  change (n : A)*(∑ f : ReducedAt I n, g f) = _
  calc
    _ = ∑ f : ReducedAt I n, ∑ P ∈ S, ∑ k ∈ range n,
        (if P^(k+1) ∣ f.1.1 then (P.natDegree : A) else 0)*g f := by
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      rw [hdeg f]
      simp only [sum_mul]
    _ = ∑ P ∈ S, ∑ k ∈ range n, (P.natDegree : A)*
        (∑ f : ReducedAt I n, if P^(k+1) ∣ f.1.1 then g f else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      by_cases he : P^(k+1) ∣ f.1.1 <;> simp [he]
    _ = _ := by
      apply sum_congr rfl
      intro P hP
      obtain ⟨hm,_,_,hc⟩ := mem_reducedPrimesThrough.mp hP
      apply sum_congr rfl
      intro k _
      by_cases hk : (k+1)*P.natDegree≤n
      · rw [ite_eq_left hk, mul_assoc]
        congr 1
        exact sum_ray_weight_power_divisor hm hc χ hk
      · rw [ite_eq_right hk]
        have hz (f : ReducedAt I n) : ¬ P^(k+1) ∣ f.1.1 := by
          intro he
          have hd := natDegree_le_of_dvd he f.1.2.1.ne_zero
          rw [natDegree_pow,f.1.2.2] at hd
          exact hk hd
        simp [hz]

/-- The arithmetic ray-character von Mangoldt moment of exact degree m. -/
def rayPrimeMoment (I : F[X]) {h : ℕ} (χ : RayGroup I h →* A) (m : ℕ) : A :=
  ∑ P ∈ reducedPrimesThrough I m, ∑ k ∈ range m,
    if (k+1)*P.natDegree=m then (P.natDegree : A)*rayPrimeValue I χ P^(k+1) else 0

theorem rayPrimeMoment_enlarge {I : F[X]} {h m n : ℕ} (χ : RayGroup I h →* A) (hm : m≤n) :
    rayPrimeMoment I χ m =
      ∑ P ∈ reducedPrimesThrough I n, ∑ k ∈ range n,
        if (k+1)*P.natDegree=m then (P.natDegree : A)*rayPrimeValue I χ P^(k+1) else 0 := by
  let f (P : F[X]) (k : ℕ) : A :=
    if (k+1)*P.natDegree=m then (P.natDegree : A)*rayPrimeValue I χ P^(k+1) else 0
  have hSub : reducedPrimesThrough I m ⊆ reducedPrimesThrough I n := by
    intro P hP
    obtain ⟨hPm,hPi,hPd,hPc⟩ := mem_reducedPrimesThrough.mp hP
    exact mem_reducedPrimesThrough.mpr ⟨hPm,hPi,hPd.trans hm,hPc⟩
  change (∑ P ∈ reducedPrimesThrough I m, ∑ k ∈ range m, f P k) =
    ∑ P ∈ reducedPrimesThrough I n, ∑ k ∈ range n, f P k
  calc
    _ = ∑ P ∈ reducedPrimesThrough I m, ∑ k ∈ range n, f P k := by
      apply sum_congr rfl
      intro P hP
      refine sum_subset (range_mono hm) ?_
      intro k _ hk
      have hPd := (mem_reducedPrimesThrough.mp hP).2.1.natDegree_pos
      have hk' : m≤k := Nat.le_of_not_gt (fun h => hk (mem_range.mpr h))
      have hle : k+1≤(k+1)*P.natDegree := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1) hPd
      exact ite_eq_right (by omega)
    _ = _ := by
      refine sum_subset hSub ?_
      intro P hP hPm
      obtain ⟨hPm',hPi,_,hPc⟩ := mem_reducedPrimesThrough.mp hP
      have hd : m<P.natDegree := Nat.lt_of_not_ge
        (fun h => hPm (mem_reducedPrimesThrough.mpr ⟨hPm',hPi,h,hPc⟩))
      apply sum_eq_zero
      intro k _
      have hle : P.natDegree≤(k+1)*P.natDegree := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right P.natDegree (Nat.succ_pos k)
      exact ite_eq_right (by omega)

/-- The exact Cauchy coefficient recurrence: n a_n = Σ Λ_m a_(n−m). -/
theorem rayCoefficient_logDerivative {I : F[X]} {h n : ℕ} (χ : RayGroup I h →* A) :
    (n : A)*rayCoefficient I h χ n =
      ∑ m ∈ range (n+1), rayPrimeMoment I χ m*rayCoefficient I h χ (n-m) := by
  rw [rayCoefficient_logDerivative_trunc χ]
  symm
  let f (P : F[X]) (k m : ℕ) : A :=
    if (k+1)*P.natDegree=m then (P.natDegree : A)*rayPrimeValue I χ P^(k+1) else 0
  calc
    _ = ∑ m ∈ range (n+1), ∑ P ∈ reducedPrimesThrough I n, ∑ k ∈ range n,
        f P k m * rayCoefficient I h χ (n-m) := by
      apply sum_congr rfl
      intro m hm
      rw [rayPrimeMoment_enlarge χ (Nat.le_of_lt_succ (mem_range.mp hm))]
      simp only [sum_mul,f]
    _ = ∑ P ∈ reducedPrimesThrough I n, ∑ k ∈ range n, ∑ m ∈ range (n+1),
        f P k m * rayCoefficient I h χ (n-m) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro P _
      apply sum_congr rfl
      intro k _
      let d := (k+1)*P.natDegree
      by_cases hd : d≤n
      · rw [ite_eq_left hd,sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_of_le hd))]
        · simp [f,d]
        · intro m _ hm
          have he : (k+1)*P.natDegree≠m := Ne.symm hm
          simp [f,he]
      · rw [ite_eq_right hd]
        apply sum_eq_zero
        intro m hm
        have he : (k+1)*P.natDegree≠m := by
          intro hz
          apply hd
          dsimp only [d]
          rw [hz]
          exact Nat.le_of_lt_succ (mem_range.mp hm)
        simp [f,he]

open scoped PowerSeries

/-- The formal log-derivative identity for the actual nontrivial
ray L-polynomial. This is the algebraic bridge from prime-power
moments to inverse roots. -/
theorem rayLPolynomial_logDerivative [IsDomain A]
    {I : F[X]} (hI : I.Monic) {h : ℕ} {χ : RayGroup I h →* A} (hχ : χ≠1) :
    PowerSeries.X * PowerSeries.derivative (rayLPolynomial χ : A⟦X⟧) =
      PowerSeries.mk (rayPrimeMoment I χ) * (rayLPolynomial χ : A⟦X⟧) := by
  apply PowerSeries.ext
  intro n
  conv_rhs => rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk,Polynomial.coeff_coe,coeff_rayLPolynomial hI hχ]
  rw [← rayCoefficient_logDerivative χ]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,Polynomial.coeff_coe,
      coeff_rayLPolynomial hI hχ,Nat.cast_succ,mul_comm]

end

end OddTwin.PrimeJetRayMoments
