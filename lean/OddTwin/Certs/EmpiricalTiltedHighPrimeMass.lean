module

public import OddTwin.Certs.EmpiricalTiltedTwoResidue
import Mathlib.Tactic

/-! Exact loss from deleting genuinely large prime divisors of the shift
and marked product when building the tilted left-only Selberg sieve. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.TiltedHighPrimeMass

open Polynomial Finset OddTwin OrthogonalPrimeSieve MinimalPrimeStrip
open OddTwin.DiagonalPrimeSieveMass OddTwin.AsymmetricRough
open AsymmetricFixedShift InteriorAnchoredMass TiltedTwoResidue
open scoped BigOperators Classical

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

omit [Fintype F] in
theorem distinct_prime_divisor_degree (f : F[X]) (hf : f≠0) (S : Finset (MonicPrime F))
    (hS : ∀ P∈S,P.val∣f) :
    ∑ P∈S,P.val.natDegree≤f.natDegree := by
  have hx : (∏ P∈S,P.val)∣f :=
    prod_dvd_of_coprime (fun _ _ _ _ hne=>monicPrime_coprime_of_ne hne) hS
  rw [← natDegree_prod_of_monic S (fun p=>p.val) (fun P _=>P.2.1)]
  exact natDegree_le_of_dvd hx hf

/-- The cost of all exceptional high prime divisors of a genuine nonzero
polynomial is controlled by its degree, not by the number of test cells. -/
theorem high_divisor_prime_weight_sum (y : ℕ) (f : F[X]) (hf : f≠0)
    (S : Finset (MonicPrime F)) (hDiv : ∀ p∈S,p.val∣f) (hdeg : ∀ p∈S,y<p.val.natDegree) :
    ∑ p∈S,reciprocalPrimeWeight p≤
      (f.natDegree:ℝ)/((y+1:ℝ)*(Fintype.card F:ℝ)^(y+1)) := by
  let q := (Fintype.card F:ℝ)
  have hq : 1<q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α:=F)
  have hq₀ : 0<q := by linarith
  have hcard : S.card*(y+1)≤f.natDegree := by
    have h₁ : (∑ _p∈S,(y+1))≤∑ p∈S,p.val.natDegree :=
      sum_le_sum (fun p hp=>Nat.succ_le_of_lt (hdeg p hp))
    have h₂ := h₁.trans (distinct_prime_divisor_degree F f hf S hDiv)
    simpa only [sum_const,smul_eq_mul] using h₂
  have hcard' : (S.card:ℝ)*((y:ℝ)+1)≤(f.natDegree:ℝ) := by exact_mod_cast hcard
  have hterm (p : MonicPrime F) (hp : p∈S) :
      reciprocalPrimeWeight p≤1/q^(y+1) := by
    exact one_div_le_one_div_of_le (pow_pos hq₀ _)
      (pow_le_pow_right₀ hq.le (Nat.succ_le_of_lt (hdeg p hp)))
  calc
    _ ≤ ∑ _p∈S,1/q^(y+1) := sum_le_sum hterm
    _ = (S.card:ℝ)/q^(y+1) := by simp [nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ ((f.natDegree:ℝ)/(y+1:ℝ))/q^(y+1) := div_le_div_of_nonneg_right
      ((le_div_iff₀ (by positivity : (0:ℝ)<y+1)).2 hcard') (by positivity)
    _ = _ := by rw [div_div]

theorem exceptional_removal_penalty (y L : ℕ) (f : F[X]) (hf : f≠0)
    (S : Finset F[X]) (hDiv : ∀ p∈S,p∣f) (hdeg : ∀ p∈S,y<p.natDegree) :
    removalPenalty L S ≤
      Real.exp ((f.natDegree:ℝ)/((y+1:ℝ)*(Fintype.card F:ℝ)^(y+1))) := by
  let T := removedEligible L S
  have hS (p : MonicPrime F) (hp : p∈T) : p.val∈S := (mem_filter.1 hp).2
  calc
    _ ≤ ∏ p∈T,Real.exp (reciprocalPrimeWeight p) := prod_le_prod₀
      (fun p _=>by linarith [reciprocalPrimeWeight_pos p])
      (fun p _=>by linarith [Real.add_one_le_exp (reciprocalPrimeWeight p)])
    _ = Real.exp (∑ p∈T,reciprocalPrimeWeight p) := by rw [Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.2 (high_divisor_prime_weight_sum F y f hf T
      (fun p hp=>hDiv p.val (hS p hp)) (fun p hp=>hdeg p.val (hS p hp)))

theorem removal_penalty_union_upper (L : ℕ) (S T : Finset F[X]) :
    removalPenalty L (S∪T)≤removalPenalty L S*removalPenalty L T := by
  let A := removedEligible L S
  let B := removedEligible L T
  let w (p : MonicPrime F) := 1+reciprocalPrimeWeight p
  have h :
      removedEligible L (S∪T)=A∪B := by
    ext p
    simp only [removedEligible,A,B,mem_filter,mem_union]
    tauto
  have hA : 0≤∏ p∈A∪B,w p := prod_nonneg fun p _=>by linarith [reciprocalPrimeWeight_pos p]
  have hB : 1≤∏ p∈A∩B,w p := by
    induction (A∩B) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hw : 1≤w a := by dsimp [w]; linarith [reciprocalPrimeWeight_pos a]
      nlinarith
  unfold removalPenalty
  rw [h,← prod_union_inter]
  exact le_mul_of_one_le_right hA hB

def tiltedDiagonalMass (L : ℕ) (excluded : Finset F[X]) : ℝ :=
  ∑ R∈eligibleSubsets L excluded,∏ P∈R,tiltP (reciprocalPrimeWeight P)/(1-tiltP (reciprocalPrimeWeight P))

/-- Choosing the genuine left weight for the tilted law does not
reduce its exact Selberg mass below the original diagonal mass. -/
theorem tilted_diagonal_mass_ge (L : ℕ) (excluded : Finset F[X]) :
    diagonalMass L excluded ≤ tiltedDiagonalMass F L excluded := by
  unfold diagonalMass tiltedDiagonalMass
  apply sum_le_sum
  intro R _
  apply prod_le_prod₀
  · intro p _
    have hq : 1<(Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
    exact one_div_nonneg.2 (sub_nonneg.2 (one_le_pow₀ hq.le))
  · intro p _
    let a := (Fintype.card F:ℝ)^p.val.natDegree
    have hq : 1<(Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
    have ha : 1<a := one_lt_pow₀ hq p.2.2.natDegree_pos.ne'
    have hpa : 0<a := zero_lt_one.trans ha
    have hpx : reciprocalPrimeWeight p < 1 := by
      rw [reciprocalPrimeWeight, div_lt_one hpa]
      exact ha
    have he : 1/(a-1)=(1/a)/(1-1/a) := by
      have hb : 1-1/a≠0 := (sub_pos.2 hpx).ne'
      have hc : a-1≠0 := (sub_pos.2 ha).ne'
      field_simp [hpa.ne',hb,hc]
    change 1/(a-1)≤_
    rw [he]
    exact tilted_odds_ge _ (reciprocalPrimeWeight_pos p).le hpx

/-- Explicit one-sided large-prime mass after removing low primes and
all actual high factors of the nonzero shift/anchor product. -/
theorem tilted_high_mass_lower (hq : 3≤Fintype.card F)
    (y L : ℕ) (f : F[X]) (hf : f≠0) (S : Finset F[X])
    (hDiv : ∀ p∈S,p∣f) (hdeg : ∀ p∈S,y<p.natDegree) :
    ((2/3:ℝ)*(L+1:ℝ))/
      ((Real.exp 1*(y+1:ℝ))*Real.exp ((f.natDegree:ℝ)/((y+1:ℝ)*(Fintype.card F:ℝ)^(y+1)))) ≤
    tiltedDiagonalMass F L (smallPrimes (F:=F) y∪S) := by
  let A := removalPenalty L (smallPrimes (F:=F) y∪S)
  let Z := (Real.exp 1*(y+1:ℝ))*
    Real.exp ((f.natDegree:ℝ)/((y+1:ℝ)*(Fintype.card F:ℝ)^(y+1)))
  have hA : 0<A := prod_pos (fun p _=>by linarith [reciprocalPrimeWeight_pos p])
  have hZ : A≤Z := (removal_penalty_union_upper F L (smallPrimes (F:=F) y) S).trans
    (mul_le_mul (small_primes_removal_penalty_upper F L y)
      (exceptional_removal_penalty F y L f hf S hDiv hdeg)
      (prod_nonneg fun p _=>by linarith [reciprocalPrimeWeight_pos p]) (by positivity))
  calc
    _ ≤ ((2/3:ℝ)*(L+1:ℝ))/A :=
      div_le_div_of_nonneg_left (by positivity) hA hZ
    _ ≤ (((L+1:ℕ):ℝ)-((L-1:ℕ):ℝ)/(Fintype.card F:ℝ))/A := by
      apply div_le_div_of_nonneg_right _ hA.le
      simpa only [Nat.cast_add,Nat.cast_one] using squarefree_mass_at_least_two_thirds F hq L
    _ ≤ diagonalMass L (smallPrimes (F:=F) y∪S) := diagonalMass_ge_explicit L _
    _ ≤ _ := tilted_diagonal_mass_ge F L _

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.TiltedHighPrimeMass

