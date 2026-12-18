module

public import OddTwin.Certs.EmpiricalInteriorAnchoredMass
public import OddTwin.Certs.EmpiricalInteriorKinkLocalization
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Exact asymmetric roughness sieve for the literal polynomial pair at a
prescribed slope and shift. The shorter right cutoff uses one/two residues;
above it only the actual left-prime divisibility is excluded. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.AsymmetricFixedShift

open Polynomial Finset OddTwin MinimalPrimeStrip OrthogonalPrimeSieve
open OddTwin.DiagonalPrimeSieveMass OddTwin.AsymmetricRough
open InteriorAnchoredSieve InteriorAnchoredMass
open scoped BigOperators Classical

noncomputable section
variable (F : Type*) [Field F] [Fintype F]

abbrev Bases (J : ℕ) := eligibleSubsets J (∅ : Finset F[X])
abbrev Small (J : ℕ) := eligiblePrimes J (∅ : Finset F[X])

def mixedResidues (y : ℕ) (slope : Fˣ) (h : F[X]) (P : MonicPrime F) : Finset F[X] :=
  if P.val.natDegree≤y then badResidues slope h P.val else {0}

def mixedProbability (y : ℕ) (h : F[X]) (P : MonicPrime F) : ℝ :=
  if P.val.natDegree≤y then badProbability h P.val else reciprocalPrimeWeight P

def odds (y : ℕ) (h : F[X]) (P : MonicPrime F) : ℝ :=
  mixedProbability F y h P/(1-mixedProbability F y h P)

def mixedMass (J y : ℕ) (h : F[X]) : ℝ :=
  ∑ R∈Bases F J, ∏ P∈R, odds F y h P

private theorem qpower_ge_three (hq : 3≤Fintype.card F) (P : MonicPrime F) :
    (3:ℝ)≤(Fintype.card F:ℝ)^P.val.natDegree := by
  have hq' : (3:ℝ)≤(Fintype.card F:ℝ) := by exact_mod_cast hq
  exact hq'.trans (by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith : (1:ℝ)≤Fintype.card F) P.2.2.natDegree_pos :
        (Fintype.card F:ℝ)^1≤(Fintype.card F:ℝ)^P.val.natDegree))

private theorem prob_pos_lt_one (hq : 3≤Fintype.card F) (y : ℕ) (h : F[X])
    (P : MonicPrime F) :
    0<mixedProbability F y h P ∧ mixedProbability F y h P<1 := by
  have hp := qpower_ge_three F hq P
  have hpos : 0<(Fintype.card F:ℝ)^P.val.natDegree := by linarith
  rw [mixedProbability]
  split
  · unfold badProbability
    split <;> push_cast <;>
      exact ⟨div_pos (by norm_num) hpos,(div_lt_iff₀ hpos).2 (by linarith)⟩
  · exact ⟨reciprocalPrimeWeight_pos P,
      (div_lt_iff₀ hpos).2 (by linarith)⟩

private theorem odds_pos (hq : 3≤Fintype.card F) (y : ℕ) (h : F[X]) (P : MonicPrime F) :
    0<odds F y h P :=
  div_pos (prob_pos_lt_one F hq y h P).1 (sub_pos.2 (prob_pos_lt_one F hq y h P).2)

theorem mixed_mass_pos (hq : 3≤Fintype.card F) (J y : ℕ) (h : F[X]) :
    0<mixedMass F J y h := by
  have he : ∅∈Bases F J := mem_eligibleSubsets.2 ⟨empty_subset _,by simp⟩
  apply lt_of_lt_of_le zero_lt_one
  simpa only [mixedMass,prod_empty] using (single_le_sum
    (f:=fun R=>∏ P∈R,odds F y h P) (fun R _=>prod_nonneg (fun P _=>(odds_pos F hq y h P).le)) he)

def badEvent (n y : ℕ) (slope : Fˣ) (h : F[X]) (P : MonicPrime F) (X : M F n) : Prop :=
  X.val %ₘ P.val ∈ mixedResidues F y slope h P

omit [Fintype F] in
/-- The literal mixed event removes precisely the needed left/right residues. -/
theorem bad_event_iff (n y : ℕ) (slope : Fˣ) (h : F[X]) (P : MonicPrime F) (X : M F n) :
    badEvent F n y slope h P X ↔
      P.val∣X.val ∨ (P.val.natDegree≤y ∧ P.val∣affine F slope h X.val) := by
  unfold badEvent mixedResidues
  by_cases hp : P.val.natDegree≤y
  · rw [ite_eq_left hp,mem_badResidues_iff slope h _ _ P.2.1]
    simp [hp]
  · rw [ite_eq_right hp,mem_singleton,modByMonic_eq_zero_iff_dvd P.2.1]
    simp [hp]

omit [Fintype F] in
private theorem mixed_residue_canonical (y : ℕ) (slope : Fˣ) (h : F[X])
    (P : MonicPrime F) (a : F[X]) (ha : a∈mixedResidues F y slope h P) :
    a %ₘ P.val=a := by
  by_cases hp : P.val.natDegree≤y
  · rw [mixedResidues,ite_eq_left hp] at ha
    exact badResidues_canonical slope h _ P.2.1 a ha
  · have hz : a=0 := by simpa only [mixedResidues,ite_eq_right hp,mem_singleton] using ha
    simp [hz]

private theorem card_mixed_residue (y : ℕ) (slope : Fˣ) (h : F[X]) (P : MonicPrime F) :
    (↑(mixedResidues F y slope h P).card : ℝ)/((Fintype.card F:ℝ)^P.val.natDegree) =
      mixedProbability F y h P := by
  by_cases hp : P.val.natDegree≤y
  · rw [mixedResidues,ite_eq_left hp,badResidues_card slope h _ P.2.1,
      mixedProbability,ite_eq_left hp,badProbability]
  · simp only [mixedResidues,ite_eq_right hp,card_singleton,Nat.cast_one,mixedProbability,
      reciprocalPrimeWeight]

/-- Exact short joint-hit moments in the whole *literal* affine coefficient box.
The two residue case keeps the true divisors of the prescribed h. -/
theorem mixed_card_intersection (n y : ℕ) (slope : Fˣ) (h : F[X])
    (S : Finset (MonicPrime F)) (hS : ∑ P∈S,P.val.natDegree≤n) :
    (Nat.card {X : M F n // ∀ P∈S,badEvent F n y slope h P X} : ℝ) =
      (Fintype.card F:ℝ)^n * ∏ P∈S,mixedProbability F y h P := by
  have hPm (P : MonicPrime F) (_ : P∈S) : P.val.Monic := P.2.1
  have hdeg : ((1:F[X])*∏ P∈S,P.val).natDegree=∑ P∈S,P.val.natDegree := by
    rw [one_mul,natDegree_prod_of_monic S _ hPm]
  have he : {X : M F n // ∀ P∈S,badEvent F n y slope h P X} ≃
      {X : M F n // (1:F[X])∣X.val-0 ∧ ∀ P∈S,X.val %ₘ P.val∈mixedResidues F y slope h P} :=
    Equiv.subtypeEquivRight (fun X=>by simp only [one_dvd,true_and,badEvent])
  rw [Nat.card_congr he,card_anchored_choices n S (fun P=>P.val)
    (mixedResidues F y slope h) (1:F[X]) 0 monic_one hPm
    (fun P _=> isCoprime_one_left) (fun _ _ _ _ hp=>monicPrime_coprime_of_ne hp)
    (fun P _ a ha=>mixed_residue_canonical F y slope h P a ha) (hdeg.trans_le hS)]
  rw [hdeg,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,mul_comm]
  simp_rw [← card_mixed_residue F y slope h, prod_div_distrib,prod_pow_eq_pow_sum]
  conv_rhs => rw [show n=n-(∑ P∈S,P.val.natDegree)+(∑ P∈S,P.val.natDegree) by omega,pow_add]
  have hq0 : (Fintype.card F:ℝ)≠0 := by positivity
  field_simp

set_option maxHeartbeats 900000 in
/-- Exact finite Selberg upper bound for a fixed affine slope and shift.
There is no mean over shifts and no progressions outside the available box. -/
theorem mixed_box_upper (hq : 3≤Fintype.card F)
    (n J y : ℕ) (hn : 2*J≤n) (slope : Fˣ) (h : F[X])
    (Q : M F n → Prop) (hQ : ∀ X, Q X → ∀ P : MonicPrime F,
      P.val.natDegree≤J → ¬ badEvent F n y slope h P X) :
    (Nat.card {X : M F n // Q X} : ℝ) ≤ (Fintype.card F:ℝ)^n/mixedMass F J y h := by
  let T := Bases F J
  let e (P : MonicPrime F) (X : M F n) : ℝ := if badEvent F n y slope h P X then 1 else 0
  let p := mixedProbability F y h
  let N := (Fintype.card F:ℝ)^n
  have hN : 0<N := by dsimp [N]; positivity
  have hcard : (Fintype.card (M F n):ℝ)=N := by rw [card_M,Nat.cast_pow]
  have hT : ∅∈T := mem_eligibleSubsets.2 ⟨empty_subset _,by simp⟩
  have hOn (R : Finset (MonicPrime F)) (hR : R∈T) (P : MonicPrime F) (hP : P∈R)
      (X : M F n) (hx : Q X) : e P X=0 := by
    exact ite_eq_right (hQ X hx P ((mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hR).1 hP)).1))
  have hits (R : Finset (MonicPrime F)) (hR : R∈T) (S : Finset (MonicPrime F)) (hS : S∈T)
      (U : Finset (MonicPrime F)) (hU : U⊆R∪S) :
      (𝔼 X : M F n,∏ P∈U,e P X)=∏ P∈U,p P := by
    have ha := (mem_eligibleSubsets.1 hR).2
    have hb := (mem_eligibleSubsets.1 hS).2
    have hc := sum_union_inter (s₁:=R) (s₂:=S) (f:=fun P=>P.val.natDegree)
    have hd : ∑ P∈U,P.val.natDegree≤∑ P∈R∪S,P.val.natDegree := sum_le_sum_of_subset hU
    have ht : ∑ P∈U,P.val.natDegree≤n := by omega
    have hb₁ (X : M F n) :
        (∏ P∈U,e P X)=if ∀ P∈U,badEvent F n y slope h P X then 1 else 0 := by
      by_cases hx : ∀ P∈U,badEvent F n y slope h P X
      · rw [ite_eq_left hx]
        exact prod_eq_one (fun P hP=>ite_eq_left (hx P hP))
      · rw [ite_eq_right hx]
        push Not at hx
        obtain ⟨P,hP,hP'⟩ := hx
        exact prod_eq_zero hP (ite_eq_right hP')
    calc
      _ = 𝔼 X : M F n, if ∀ P∈U,badEvent F n y slope h P X then (1:ℝ) else 0 :=
        expect_congr rfl (fun X _=>hb₁ X)
      _ = _ := by
        rw [Finset.expect_eq_sum_div_card,Finset.sum_boole,← Fintype.card_subtype,
          ← Nat.card_eq_fintype_card,mixed_card_intersection F n y slope h U ht,
          Finset.card_univ,hcard]
        exact mul_div_cancel_left₀ _ hN.ne'
  have hs := centered_prime_expect_le T e p Q hT
    (fun P=>(prob_pos_lt_one F hq y h P).1)
    (fun P=>(prob_pos_lt_one F hq y h P).2)
    (fun P X=>by by_cases hx : badEvent F n y slope h P X <;> simp [e,hx]) hOn hits
  rw [Finset.expect_eq_sum_div_card,Finset.sum_boole,← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card,Finset.card_univ,hcard] at hs
  change (Nat.card {X : M F n // Q X}:ℝ)/N≤1/mixedMass F J y h at hs
  change (Nat.card {X : M F n // Q X}:ℝ)≤N/mixedMass F J y h
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using (div_le_iff₀ hN).1 hs

private theorem small_disjoint_big (y L : ℕ) {A B : Finset (MonicPrime F)}
    (hA : A∈Bases F y) (hB : B∈eligibleSubsets L (smallPrimes (F:=F) y)) :
    Disjoint A B := by
  apply disjoint_left.2
  intro P hp hq
  have ha := (mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hA).1 hp)).1
  exact (mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hB).1 hq)).2
    (mem_smallPrimes.2 ⟨P.2.1,P.2.2,ha⟩)

private theorem small_union_big_mem (y L : ℕ) {A B : Finset (MonicPrime F)}
    (hA : A∈Bases F y) (hB : B∈eligibleSubsets L (smallPrimes (F:=F) y)) :
    A∪B∈Bases F (y+L) := by
  refine mem_eligibleSubsets.2 ⟨?_,?_⟩
  · intro P hP
    apply mem_eligiblePrimes.2
    refine ⟨?_,notMem_empty _⟩
    rcases mem_union.1 hP with hp|hp
    · have hp' := (mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hA).1 hp)).1
      omega
    · have hp' := (mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hB).1 hp)).1
      omega
  · rw [sum_union (small_disjoint_big F y L hA hB)]
    exact Nat.add_le_add (mem_eligibleSubsets.1 hA).2 (mem_eligibleSubsets.1 hB).2

private theorem big_odds_eq_diagonal (hq : 3≤Fintype.card F)
    (y : ℕ) (h : F[X]) (P : MonicPrime F) (hp : ¬P.val.natDegree≤y) :
    odds F y h P=1/((Fintype.card F:ℝ)^P.val.natDegree-1) := by
  have hx := qpower_ge_three F hq P
  rw [odds,mixedProbability,ite_eq_right hp,reciprocalPrimeWeight]
  have h1 : ((Fintype.card F:ℝ)^P.val.natDegree)≠0 := by linarith
  have h2 : ((Fintype.card F:ℝ)^P.val.natDegree)-1≠0 := by linarith
  have h3 : (1:ℝ)-1/((Fintype.card F:ℝ)^P.val.natDegree)≠0 := by
    have h : (1:ℝ)/((Fintype.card F:ℝ)^P.val.natDegree)<1 :=
      (div_lt_iff₀ (by linarith)).2 (by linarith)
    linarith
  field_simp [h1,h2,h3]

set_option maxHeartbeats 700000 in
/-- Independent *sets of prime labels*, not assumed independent random
progressions. A small two-sided configuration and a large left-only
configuration inject into the single mixed Selberg denominator. -/
theorem mixed_mass_ge_product (hq : 3≤Fintype.card F) (y L : ℕ) (h : F[X]) :
    anchoredPairMass F y h * diagonalMass L (smallPrimes (F:=F) y)
      ≤ mixedMass F (y+L) y h := by
  let A := Bases F y
  let B := eligibleSubsets L (smallPrimes (F:=F) y)
  let W (T : Finset (MonicPrime F)) := ∏ P∈T,odds F y h P
  let g (z : Finset (MonicPrime F) × Finset (MonicPrime F)) := z.1∪z.2
  have hg (S : Finset (MonicPrime F)) (hS : S∈A) :
      S=(S.filter fun P=>P.val.natDegree≤y) :=
    (filter_eq_self.2 (fun _ hp=>(mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hS).1 hp)).1)).symm
  have hb (S : Finset (MonicPrime F)) (hS : S∈B) :
      ∀ P∈S,¬P.val.natDegree≤y := by
    intro P hP hPy
    exact (mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hS).1 hP)).2
      (mem_smallPrimes.2 ⟨P.2.1,P.2.2,hPy⟩)
  have hrec (z : Finset (MonicPrime F) × Finset (MonicPrime F)) (hz : z∈A ×ˢ B) :
      (g z).filter (fun P=>P.val.natDegree≤y)=z.1 ∧
        (g z).filter (fun P=>¬P.val.natDegree≤y)=z.2 := by
    obtain ⟨ha,hb'⟩ := mem_product.1 hz
    constructor
    · rw [show g z=z.1∪z.2 from rfl,filter_union,← hg z.1 ha,
        filter_eq_empty_iff.2 (hb z.2 hb'),union_empty]
    · rw [show g z=z.1∪z.2 from rfl,filter_union]
      have hL : z.1.filter (fun P=>¬P.val.natDegree≤y)=∅ := by
        rw [filter_eq_empty_iff]
        intro P hp hnot
        exact hnot ((mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 ha).1 hp)).1)
      rw [hL,filter_eq_self.2 (hb z.2 hb'),empty_union]
  have hginj : Set.InjOn g (↑(A ×ˢ B) : Set (Finset (MonicPrime F) × Finset (MonicPrime F))) := by
    intro z hz z' hz' hh
    apply Prod.ext
    · rw [← (hrec z hz).1,← (hrec z' hz').1,hh]
    · rw [← (hrec z hz).2,← (hrec z' hz').2,hh]
  have himage : (A ×ˢ B).image g ⊆ Bases F (y+L) := by
    intro T hT
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hT
    exact small_union_big_mem F y L (mem_product.1 hz).1 (mem_product.1 hz).2
  calc
    _ = (∑ S∈A,W S)*(∑ T∈B,W T) := by
      congr 1
      · unfold anchoredPairMass
        refine sum_congr rfl (fun R hR=>prod_congr rfl (fun P hp=>?_))
        have hy := (mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hR).1 hp)).1
        simp only [odds,mixedProbability,ite_eq_left hy]
      · unfold diagonalMass
        refine sum_congr rfl (fun R hR=>prod_congr rfl (fun P hp=>?_))
        exact (big_odds_eq_diagonal F hq y h P (hb R hR P hp)).symm
    _ = ∑ z∈A ×ˢ B,W (g z) := by
      rw [sum_mul_sum,← sum_product A B (fun z=>W z.1*W z.2)]
      refine sum_congr rfl (fun z hz=>?_ )
      obtain ⟨ha,hb'⟩ := mem_product.1 hz
      exact (prod_union (small_disjoint_big F y L ha hb')).symm
    _ = ∑ T∈(A ×ˢ B).image g,W T := (sum_image hginj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg himage
      (fun R _ _=>prod_nonneg fun P _=>(odds_pos F hq y h P).le)

/-- Prime harmonic sum, via exact counts of genuine monic irreducibles
at each positive degree. No asymptotic prime theorem is needed. -/
theorem small_prime_weight_sum_le_harmonic (y : ℕ) :
    ∑ P∈Small F y,reciprocalPrimeWeight P ≤ (harmonic y : ℝ) := by
  let S := Small F y
  let W (P : MonicPrime F) := reciprocalPrimeWeight P
  let T a := S.filter fun P=>P.val.natDegree=a
  have hm (P : MonicPrime F) (hP : P∈S) : P.val.natDegree∈Icc 1 y :=
    mem_Icc.2 ⟨P.2.2.natDegree_pos,(mem_eligiblePrimes.1 hP).1⟩
  have hh (a : ℕ) (ha : a∈Icc 1 y) :
      ∑ P∈T a,W P ≤ (a:ℝ)⁻¹ := by
    have ha0 : 0<a := (mem_Icc.1 ha).1
    let U : Finset F[X] := (T a).map ⟨Subtype.val,Subtype.val_injective⟩
    have hU (p : F[X]) (hp : p∈U) : p∈P F a := by
      obtain ⟨z,hz,rfl⟩ := mem_map.1 hp
      exact ⟨⟨z.2.1,(mem_filter.1 hz).2⟩,z.2.2⟩
    have hD : (T a).card*a≤(Fintype.card F)^a := by
      simpa only [U,card_map] using prime_family_card_mul_degree_le a ha0 U hU
    have hD' : ((T a).card:ℝ)*a≤(Fintype.card F:ℝ)^a := by exact_mod_cast hD
    have hq : 0<(Fintype.card F:ℝ)^a := by positivity
    have ha' : (0:ℝ)<a := by exact_mod_cast ha0
    calc
      _ = ((T a).card:ℝ)/((Fintype.card F:ℝ)^a) := by
        rw [show (∑ P∈T a,W P)=(∑ _P∈T a,1/((Fintype.card F:ℝ)^a)) by
          exact sum_congr rfl (fun P hP=>by dsimp only [W]; rw [reciprocalPrimeWeight,(mem_filter.1 hP).2])]
        simp [nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ (a:ℝ)⁻¹ := by
        apply (div_le_iff₀ hq).2
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ ha').2 hD'
  rw [← sum_fiberwise_of_maps_to hm W]
  calc
    _ ≤ ∑ a∈Icc 1 y,(a:ℝ)⁻¹ := sum_le_sum hh
    _ = _ := by simp [harmonic_eq_sum_Icc]
 
/-- The prime-removal penalty is linear, not a higher power of the
short cutoff. This is what saves one factor of κ in the ambient bound. -/
theorem small_primes_removal_penalty_upper (L y : ℕ) :
    removalPenalty L (smallPrimes (F:=F) y) ≤ Real.exp 1*(y+1:ℝ) := by
  have hs : removedEligible L (smallPrimes (F:=F) y)⊆Small F y := by
    intro P hP
    have h₀ := (mem_filter.1 hP).2
    exact mem_eligiblePrimes.2 ⟨(mem_smallPrimes.1 h₀).2.2,notMem_empty _⟩
  let w (P : MonicPrime F) := reciprocalPrimeWeight P
  have hH := small_prime_weight_sum_le_harmonic F y
  calc
    _ ≤ ∏ P∈Small F y,(1+w P) := by
      apply prod_le_prod_of_subset_of_one_le₀ hs
      · intro P _
        linarith [reciprocalPrimeWeight_pos P]
      · intro P _ _
        linarith [reciprocalPrimeWeight_pos P]
    _ ≤ ∏ P∈Small F y,Real.exp (w P) :=
      prod_le_prod₀ (fun P _=>by linarith [reciprocalPrimeWeight_pos P])
        (fun P _=>by linarith [Real.add_one_le_exp (w P)])
    _ = Real.exp (∑ P∈Small F y,w P) := by rw [Real.exp_sum]
    _ ≤ Real.exp (harmonic y) := Real.exp_le_exp.2 hH
    _ ≤ Real.exp 1*(y+1:ℝ) := by
      by_cases hy : y=0
      · subst y
        simp [harmonic]
      · calc
          _ ≤ Real.exp (1+Real.log (y:ℝ)) := Real.exp_le_exp.2 (harmonic_le_one_add_log y)
          _ = Real.exp 1*(y:ℝ) := by
            rw [Real.exp_add,Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hy)]
          _ ≤ _ := by gcongr; linarith

set_option maxHeartbeats 850000 in
/-- The mixed denominator times the singular series is linear in each
of the two cutoffs. The shift is the same prescribed nonzero h. -/
theorem mixed_mass_singular_lower (hq : 3≤Fintype.card F) (r L : ℕ) (h : F[X]) (h0 : h≠0) :
    4*((r:ℝ)+1)*((L:ℝ)+1)*(singularSeries F 1)^2/(27*Real.exp 1)
      ≤ mixedMass F (2*r+L) (2*r) h*singularSeries F h := by
  let R := (r:ℝ)+1
  let T := (L:ℝ)+1
  let E := Real.exp 1
  let S := singularSeries F (1:F[X])
  let H := singularSeries F h
  let A := anchoredPairMass F (2*r) h
  let D := diagonalMass L (smallPrimes (F:=F) (2*r))
  let P := removalPenalty L (smallPrimes (F:=F) (2*r))
  let G := mixedMass F (2*r+L) (2*r) h
  let C := E*(2*(r:ℝ)+1)
  have hE : 0<E := Real.exp_pos _
  have hC : 0<C := by dsimp [C]; positivity
  have hP : 0<P := prod_pos fun p _=>by linarith [reciprocalPrimeWeight_pos p]
  have hS : 0<S := singularSeries_pos F hq one_ne_zero
  have hH : 0<H := singularSeries_pos F hq h0
  have hA : 0<A := anchoredPairMass_pos F hq _ _
  have hD : 0≤D := by
    dsimp only [D,diagonalMass]
    exact sum_nonneg (fun _ _=>prod_nonneg (fun p _=>div_nonneg zero_le_one (by
      linarith [qpower_ge_three F hq p])))
  have hdd : (2/3:ℝ)*T ≤ D*C := by
    have hD₀ := (div_le_iff₀ hP).1 (diagonalMass_ge_explicit L (smallPrimes (F:=F) (2*r)))
    have hC₀ : P≤C := by
      simpa only [C,E,P,Nat.cast_mul,Nat.cast_ofNat] using small_primes_removal_penalty_upper F L (2*r)
    have hL₀ : (2/3:ℝ)*T≤((L+1:ℕ):ℝ)-((L-1:ℕ):ℝ)/(Fintype.card F:ℝ) := by
      simpa only [T,Nat.cast_add,Nat.cast_one] using squarefree_mass_at_least_two_thirds F hq L
    exact hL₀.trans (hD₀.trans (mul_le_mul_of_nonneg_left hC₀ hD))
  have hrr : (((2/3:ℝ)*R)^2)*S^2 ≤ A*H := by
    have hR₀ : (2/3:ℝ)*R≤((r+1:ℕ):ℝ)-((r-1:ℕ):ℝ)/(Fintype.card F:ℝ) := by
      simpa only [R,Nat.cast_add,Nat.cast_one] using squarefree_mass_at_least_two_thirds F hq r
    have hh := anchored_pair_mass_quadratic F hq r (2*r) le_rfl h h0
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg S)).trans hh
    gcongr
  have hB : A*D≤G := mixed_mass_ge_product F hq _ _ _
  have hshift : A*D*H≤G*H := mul_le_mul_of_nonneg_right hB hH.le
  have hstep := mul_le_mul hrr hdd (by dsimp only [T]; positivity) (mul_nonneg hA.le hH.le)
  change 4*R*T*S^2/(27*E)≤G*H
  have hh : (4*R*T*S^2/(27*E))*C≤(G*H)*C := by
    calc
      _ = (4*R*T*S^2/27)*(2*(r:ℝ)+1) := by
        dsimp only [C]
        field_simp [hE.ne']
      _ ≤ (4*R*T*S^2/27)*(2*R) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [R,T]; positivity)
        dsimp [R]
        linarith
      _ = (((2/3:ℝ)*R)^2*S^2)*((2/3:ℝ)*T) := by ring
      _ ≤ (A*H)*(D*C) := hstep
      _ = (A*D*H)*C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hshift hC.le
  exact le_of_mul_le_mul_right hh hC

/-- The genuine mixed rough box for a prescribed affine source. -/
abbrev RoughBox (n J y : ℕ) (slope : Fˣ) (h : F[X]) :=
  {X : M F n // X.val∈Rough F n J ∧ affine F slope h X.val∈Rough F n y}

/-- This bounds the complete normalized ambient fixed-shift mass,
with no division into O(n²) degree cells. -/
theorem normalized_rough_box_upper (hq : 3≤Fintype.card F)
    (n r L : ℕ) (hn : 2*(2*r+L)≤n) (slope : Fˣ) (h : F[X]) (h0 : h≠0) :
    ((n:ℝ)^2/((Fintype.card F:ℝ)^n*singularSeries F h)) *
        (Nat.card (RoughBox F n (2*r+L) (2*r) slope h):ℝ) ≤
      (27*Real.exp 1)*(n:ℝ)^2/(4*((r:ℝ)+1)*((L:ℝ)+1)*(singularSeries F 1)^2) := by
  let Q (X : M F n) :=
    X.val∈Rough F n (2*r+L) ∧ affine F slope h X.val∈Rough F n (2*r)
  let G := mixedMass F (2*r+L) (2*r) h
  let H := singularSeries F h
  let S := singularSeries F (1:F[X])
  let q := (Fintype.card F:ℝ)
  let C := 4*((r:ℝ)+1)*((L:ℝ)+1)*S^2
  let E := 27*Real.exp 1
  have hG : 0<G := mixed_mass_pos F hq _ _ _
  have hH : 0<H := singularSeries_pos F hq h0
  have hS : 0<S := singularSeries_pos F hq one_ne_zero
  have hq' : 0<q := by dsimp [q]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hE : 0<E := by dsimp [E]; positivity
  have hmul : C/E≤G*H := mixed_mass_singular_lower F hq r L h h0
  have hu : (Nat.card {X : M F n // Q X}:ℝ)≤q^n/G := by
    apply mixed_box_upper F hq n _ _ hn slope h Q
    intro X hX P hP hp
    rcases (bad_event_iff F n (2*r) slope h P X).1 hp with h₁|h₂
    · exact (rough_iff_no_smallPrime (F:=F) n _ _).1 hX.1 |>.2.2 P.val
        (mem_smallPrimes.2 ⟨P.2.1,P.2.2,hP⟩) h₁
    · exact (rough_iff_no_smallPrime (F:=F) n _ _).1 hX.2 |>.2.2 P.val
        (mem_smallPrimes.2 ⟨P.2.1,P.2.2,h₂.1⟩) h₂.2
  change ((n:ℝ)^2/(q^n*H))*(Nat.card {X : M F n // Q X}:ℝ)≤E*(n:ℝ)^2/C
  calc
    _ ≤ ((n:ℝ)^2/(q^n*H))*(q^n/G) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (n:ℝ)^2/(G*H) := by field_simp [hq'.ne',hG.ne',hH.ne']
    _ ≤ (n:ℝ)^2/(C/E) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (div_pos hC hE) hmul
    _ = _ := by field_simp [hC.ne',hE.ne']

/-- An all-cell budget for any signed sum already grouped by its monic
left input. Weight g can keep all true slope-, mark- and band-dependence. -/
theorem normalized_grouped_band_abs (hq : 3≤Fintype.card F)
    (n r L : ℕ) (hn : 2*(2*r+L)≤n) (slope : Fˣ) (h : F[X]) (h0 : h≠0)
    (A : ℝ) (hA : 0≤A) (g : RoughBox F n (2*r+L) (2*r) slope h → ℝ)
    (hg : ∀ X,|g X|≤A) :
    |((n:ℝ)^2/((Fintype.card F:ℝ)^n*singularSeries F h)) * ∑ X,g X| ≤
      A*((27*Real.exp 1)*(n:ℝ)^2/(4*((r:ℝ)+1)*((L:ℝ)+1)*(singularSeries F 1)^2)) := by
  let W := RoughBox F n (2*r+L) (2*r) slope h
  let H := ((n:ℝ)^2/((Fintype.card F:ℝ)^n*singularSeries F h))
  have hH : 0≤H := div_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
    (singularSeries_pos F hq h0).le)
  have hs : |∑ X : W,g X| ≤ (Nat.card W:ℝ)*A := by
    calc
      _ ≤ ∑ X : W,|g X| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _X : W,A := sum_le_sum (fun X _=>hg X)
      _ = _ := by simp [Nat.card_eq_fintype_card,nsmul_eq_mul]
  change |H*∑ X : W,g X|≤_
  rw [abs_mul,abs_of_nonneg hH]
  calc
    _ ≤ H*((Nat.card W:ℝ)*A) := mul_le_mul_of_nonneg_left hs hH
    _ = A*(H*(Nat.card W:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (normalized_rough_box_upper F hq n r L hn slope h h0) hA

section MarkBands

open OddTwin.Mark OddTwin.Certs.Quadrature.OrderedUnion.Empirical InteriorKinkLocalization

variable {α ι : Type*} [DecidableEq α] [LinearOrder ι]

/-- Exact original complementary Möbius sign, exact pair-specific active
cutoff, and exact clipped layer profiles. Coefficient A contains the
kernel, original selected mark restrictions, and left parity/mark weight. -/
def originalOrderedBandRow (S : Finset α) (t : Finset ι) (w : α→ℝ)
    (A d : Finset α→ℝ) (ε m Δ : ℝ) (height a : ι→ℝ) : ℝ :=
  2 * ∑ ij∈orderedPairs t, (a ij.1*a ij.2) *
    ∑ U∈S.powerset, A U*mobiusSign (S\U) *
      bandProduct (d U) ε m (height ij.1) (height ij.2)
        (blockRamp w (height ij.1) Δ 0 (S\U))
        (blockRamp w (height ij.2) Δ 0 (S\U))

set_option maxHeartbeats 700000 in
/-- Pointwise bound on the actual complete ordered-band expression,
*before* making a merged-union cutoff. A right complementary label of
degree at most η gives a quadratic gain, and all pairs of layers and
all marks are summed. No 1/n factor comes from a formal degree average. -/
theorem original_ordered_band_row_tiny (S : Finset α) (t : Finset ι) (w : α→ℝ)
    (A d : Finset α→ℝ) (ε m Δ : ℝ) (height a : ι→ℝ) (hΔ : 0<Δ)
    (K : ℕ) (hK : S.card≤K) (W η : ℝ) (hW : 0≤W) (hη : 0≤η)
    (ha : ∀ i∈t,0≤a i) (hsa : ∑ i∈t,a i≤1)
    (hA : ∀ U∈S.powerset,|A U|≤W)
    (hp : ∃ p∈S,0≤w p ∧ w p≤η ∧ ∀ U∈S.powerset,A U≠0 → p∉U) :
    |originalOrderedBandRow S t w A d ε m Δ height a|≤
      2*(2:ℝ)^K*W*((2:ℝ)^K*(η/Δ))^2 := by
  obtain ⟨p,hp,hw₀,hw₁,hpu⟩ := hp
  let C := (2:ℝ)^K*(η/Δ)
  have hC : 0≤C := by dsimp [C]; positivity
  let f (ij : ι×ι) (U : Finset α) :=
      A U*mobiusSign (S\U) *
        bandProduct (d U) ε m (height ij.1) (height ij.2)
          (blockRamp w (height ij.1) Δ 0 (S\U)) (blockRamp w (height ij.2) Δ 0 (S\U))
  have hf (ij : ι×ι) (U : Finset α) (hU : U∈S.powerset) : |f ij U|≤W*C^2 := by
    by_cases hAz : A U=0
    · simp [f,hAz,mul_nonneg hW (sq_nonneg C)]
    have hPU : p∈S\U := mem_sdiff.2 ⟨hp,hpu U hU hAz⟩
    have hCard : (S\U).card-1≤K :=
      (Nat.sub_le _ _).trans ((card_le_card sdiff_subset).trans hK)
    have hB (H : ℝ) : |blockRamp w H Δ 0 (S\U)|≤C :=
      (block_ramp_abs_by_a_label w _ p hPU H Δ 0 hΔ hw₀).trans
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) hCard)
          (div_le_div_of_nonneg_right hw₁ hΔ.le) (by positivity) (by positivity))
    have hσ : |mobiusSign (S\U)|=1 := by simp [mobiusSign,abs_pow]
    by_cases hm : orderedBand (d U) ε m (height ij.1) (height ij.2)
    · dsimp only [f]
      rw [bandProduct,ite_eq_left hm,abs_mul,abs_mul,hσ,mul_one,abs_mul,pow_two]
      exact mul_le_mul (hA U hU) (mul_le_mul (hB _) (hB _) (abs_nonneg _) hC)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hW
    · simp [f,bandProduct,hm,mul_nonneg hW (sq_nonneg C)]
  have hU (ij : ι×ι) : |∑ U∈S.powerset,f ij U|≤(2:ℝ)^K*W*C^2 := by
    calc
      _ ≤ ∑ U∈S.powerset,|f ij U| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _U∈S.powerset,W*C^2 := sum_le_sum (hf ij)
      _ = (2:ℝ)^S.card*(W*C^2) := by rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow]; norm_num
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hK)
          (mul_nonneg hW (sq_nonneg C))
  have ha₀ : 0≤∑ i∈t,a i := sum_nonneg ha
  let I := orderedPairs t
  have hsub : I⊆t ×ˢ t := filter_subset _ _
  have hweight (ij : ι×ι) (hij : ij∈t ×ˢ t) : 0≤a ij.1*a ij.2 :=
    mul_nonneg (ha _ (mem_product.1 hij).1) (ha _ (mem_product.1 hij).2)
  have hsum : ∑ ij∈I,a ij.1*a ij.2≤1 := by
    calc
      _ ≤ ∑ ij∈t ×ˢ t,a ij.1*a ij.2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p hp _=>hweight p hp)
      _ = (∑ i∈t,a i)^2 := by rw [sum_product t t (fun ij=>a ij.1*a ij.2),pow_two,sum_mul_sum]
      _ ≤ _ := by simpa only [one_pow] using (pow_le_pow_left₀ ha₀ hsa 2)
  change |2*∑ ij∈I,(a ij.1*a ij.2)*∑ U∈S.powerset,f ij U|≤2*(2:ℝ)^K*W*C^2
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ 2 * ∑ ij∈I, |(a ij.1*a ij.2)*∑ U∈S.powerset,f ij U| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ ij∈I,(a ij.1*a ij.2)*((2:ℝ)^K*W*C^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro ij hij
      rw [abs_mul,abs_of_nonneg (hweight ij (hsub hij))]
      exact mul_le_mul_of_nonneg_left (hU ij) (hweight ij (hsub hij))
    _ = 2*((∑ ij∈I,a ij.1*a ij.2)*((2:ℝ)^K*W*C^2)) := by rw [sum_mul]
    _ ≤ 2*(1*((2:ℝ)^K*W*C^2)) := by
      gcongr
    _ = _ := by ring


/-- The polynomial expression is exactly the source's mixed remainder
at each original mark, not the isolated nonpositive-row subfilter. -/
theorem original_ordered_band_eq_source_mixed (S : Finset α) (t : Finset ι) (w : α→ℝ)
    (A d : Finset α→ℝ) (ε m Δ : ℝ) (height a : ι→ℝ) (hh : Monotone height) :
    originalOrderedBandRow S t w A d ε m Δ height a =
      ∑ U∈S.powerset,A U*mobiusSign (S\U) *
        mixedRemainder t (d U) ε m height
          (fun i=>a i*(∑ T∈(S\U).powerset,SelectedBand.layerCoeff w (height i) Δ T)) := by
  let P (U : Finset α) (i : ι) := blockRamp w (height i) Δ 0 (S\U)
  have hP (U : Finset α) (i : ι) :
      P U i=∑ T∈(S\U).powerset,SelectedBand.layerCoeff w (height i) Δ T := by
    simp only [P,blockRamp,zero_add,SelectedBand.layerCoeff]
  let W (U : Finset α) := A U*mobiusSign (S\U)
  let R (U : Finset α) (ij : ι×ι) :=
    bandProduct (d U) ε m (height ij.1) (height ij.2) (a ij.1*P U ij.1) (a ij.2*P U ij.2)
  simp_rw [← hP,mixed_remainder_eq_ordered _ _ _ _ _ _ hh]
  unfold originalOrderedBandRow
  calc
    _ = 2*∑ ij∈orderedPairs t,∑ U∈S.powerset,W U*R U ij := by
      congr 1
      refine sum_congr rfl (fun ij _=>?_ )
      rw [mul_sum]
      refine sum_congr rfl (fun U _=>?_ )
      dsimp only [W,R,P,bandProduct]
      split <;> ring
    _ = 2*∑ U∈S.powerset,∑ ij∈orderedPairs t,W U*R U ij := by rw [sum_comm]
    _ = ∑ U∈S.powerset, W U * (2*∑ ij∈orderedPairs t,R U ij) := by
      simp_rw [← mul_sum]
      rw [mul_sum]
      exact sum_congr rfl (fun U _=>by ring)

/-- Subtracting the exact remaining rows leaves the dropped signed
contribution, with the same sample and the same normalizer. -/
theorem exact_ordered_band_complement {β : Type*} [Fintype β]
    (Q : β→Prop) (N : ℝ) (g : β→ℝ) :
    N*(∑ X,g X)-N*(∑ X,if ¬Q X then g X else 0) =
      N*∑ X,if Q X then g X else 0 := by
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun X _=>by by_cases hx : Q X <;> simp [hx])

/-- Source projection of a genuine polynomial pair, no degree-type
surrogate. The actual right factor labels and normalized degrees are
used even when the left and right marks have variable degree. -/
def polynomialOrderedBandRow
    (n : ℕ) (slope : Fˣ) (h : F[X]) (X : M F n) (t : Finset ι)
    (A d : Finset F[X]→ℝ) (ε m Δ : ℝ) (height a : ι→ℝ) : ℝ :=
  originalOrderedBandRow (factorSet (affine F slope h X.val)) t
    (fun p=> (p.natDegree:ℝ)/(n:ℝ)) A d ε m Δ height a

/-- Fixed-shift estimate across all source degree cells for the bounded-label,
tiny-complement part of the actual ordered-band correction. The restricting
predicate Q may depend on the whole pair. No mark degree is fixed in this
theorem. It does not estimate the no-tiny or unbounded-label complement. -/
theorem polynomial_tiny_ordered_band_all_cells (hq : 3≤Fintype.card F)
    (n r L : ℕ) (hn : 2*(2*r+L)≤n) (slope : Fˣ) (h : F[X]) (h0 : h≠0)
    (t : Finset ι) (ε Δ : ℝ) (hΔ : 0<Δ) (K : ℕ) (W η : ℝ) (hW : 0≤W) (hη : 0≤η)
    (height a : ι→ℝ) (ha : ∀ i∈t,0≤a i) (hsa : ∑ i∈t,a i≤1)
    (Q : RoughBox F n (2*r+L) (2*r) slope h→Prop)
    (m : RoughBox F n (2*r+L) (2*r) slope h→ℝ)
    (A d : RoughBox F n (2*r+L) (2*r) slope h→Finset F[X]→ℝ)
    (hK : ∀ X, Q X→(factorSet (affine F slope h X.val.val)).card≤K)
    (hA : ∀ X, Q X→∀ U∈(factorSet (affine F slope h X.val.val)).powerset,|A X U|≤W)
    (hp : ∀ X, Q X→ ∃ p∈factorSet (affine F slope h X.val.val),
      (p.natDegree:ℝ)/(n:ℝ)≤η ∧
      ∀ U∈(factorSet (affine F slope h X.val.val)).powerset,A X U≠0→p∉U) :
    |((n:ℝ)^2/((Fintype.card F:ℝ)^n*singularSeries F h))*
        ∑ X : RoughBox F n (2*r+L) (2*r) slope h,
          if Q X then polynomialOrderedBandRow F n slope h X.val t (A X) (d X) ε (m X) Δ height a else 0|
      ≤ (2*(2:ℝ)^K*W*((2:ℝ)^K*(η/Δ))^2)*
        ((27*Real.exp 1)*(n:ℝ)^2/(4*((r:ℝ)+1)*((L:ℝ)+1)*(singularSeries F 1)^2)) := by
  apply normalized_grouped_band_abs F hq n r L hn slope h h0 _ (by positivity)
  intro X
  by_cases hx : Q X
  · rw [ite_eq_left hx]
    obtain ⟨p,hp',hη',hp''⟩ := hp X hx
    apply original_ordered_band_row_tiny _ t _ _ _ ε (m X) Δ height a hΔ K (hK X hx)
      W η hW hη ha hsa (hA X hx)
    exact ⟨p,hp',by positivity,hη',hp''⟩
  · rw [ite_eq_right hx,abs_zero]
    positivity

/-- The positive left cutoff is uniform on the entire retained source
triangle, not a new assumption about the distribution of the rows. -/
theorem retained_ordered_band_left_margin {u v d ε m h j : ℝ}
    (hR : UniversalBridge.Retained u v) (hd : 1-2*u≤d) (hε : ε≤1/140)
    (hh : h≤(1-2*u)/5) (hj : j≤(1-2*u)/5)
    (hb : orderedBand d ε m h j) : (3/140:ℝ)≤m := by
  have hu : u≤3/7 := by linarith only [hR.2.1,hR.2.2.2.1]
  have hrow := hb.1
  unfold pairCutoff at hrow
  linarith only [hu,hd,hε,hh,hj,hrow]

omit [Fintype F] in
theorem retained_ordered_band_forces_left_rough
    (n J : ℕ) (hn : 0<n) (hJ : (J:ℝ)≤(n:ℝ)/50)
    (X : M F n) (hX : Squarefree X.val) (u v d ε m h j : ℝ)
    (hR : UniversalBridge.Retained u v) (hd : 1-2*u≤d) (hε : ε≤1/140)
    (hh : h≤(1-2*u)/5) (hj : j≤(1-2*u)/5)
    (hb : orderedBand d ε m h j)
    (hmin : ∀ P∈factorSet X.val,m≤(P.natDegree:ℝ)/(n:ℝ)) :
    X.val∈Rough F n J := by
  refine (mem_rough_iff_factors n J).2 ⟨X.2,hX,?_⟩
  intro P hP
  have hsize := (retained_ordered_band_left_margin hR hd hε hh hj hb).trans (hmin P hP)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have he : (J:ℝ)<(P.natDegree:ℝ) := by
    linarith only [hJ,(le_div_iff₀ hn').1 hsize,hn']
  exact_mod_cast he

/-- Scaling of the exact all-cell coefficient. Once r grows at least as
κn and L at least as δn, a row cutoff η with η²≤κτ gives a τ bound.
For example η=κ yields τ=κ, or η=κ^(3/4) gives τ=√κ. -/
theorem asymmetric_rate_arithmetic (n r L : ℕ) (κ δ η τ : ℝ)
    (hκ : 0<κ) (hδ : 0<δ) (hη : η^2≤κ*τ)
    (hshort : κ*(n:ℝ)≤(r:ℝ)+1) (hlong : δ*(n:ℝ)≤(L:ℝ)+1) :
    ((n:ℝ)^2*η^2)/(((r:ℝ)+1)*((L:ℝ)+1))≤τ/δ := by
  have hR : 0<(r:ℝ)+1 := by positivity
  have hL : 0<(L:ℝ)+1 := by positivity
  have hτ : 0≤τ := nonneg_of_mul_nonneg_right ((sq_nonneg η).trans hη) hκ
  have hz : κ*δ*(n:ℝ)^2≤((r:ℝ)+1)*((L:ℝ)+1) := by
    rw [show κ*δ*(n:ℝ)^2=(κ*(n:ℝ))*(δ*(n:ℝ)) by ring]
    exact mul_le_mul hshort hlong (by positivity) hR.le
  apply (div_le_div_iff₀ (mul_pos hR hL) hδ).2
  calc
    _ = δ*(n:ℝ)^2*η^2 := by ring
    _ ≤ (δ*(n:ℝ)^2)*(κ*τ) := mul_le_mul_of_nonneg_left hη (by positivity)
    _ = τ*(κ*δ*(n:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz hτ

end MarkBands

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.AsymmetricFixedShift

