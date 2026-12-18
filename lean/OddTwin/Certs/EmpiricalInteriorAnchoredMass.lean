module

public import OddTwin.Certs.EmpiricalInteriorAnchoredSieve
import Mathlib.Tactic

/-! A quadratic finite lower bound for the literal fixed-shift
two-sided sieve denominator, including the actual singular factor. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorAnchoredMass

open Polynomial Finset OddTwin MinimalPrimeStrip OrthogonalPrimeSieve
open OddTwin.DiagonalPrimeSieveMass
open InteriorPencilFamily InteriorAnchoredSieve
open scoped BigOperators Classical

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

private abbrev Subsets (j : ℕ) := eligibleSubsets (F:=F) j (∅ : Finset F[X])
private abbrev Primes (j : ℕ) := eligiblePrimes (F:=F) j (∅ : Finset F[X])
private abbrev w (P : MonicPrime F) := reciprocalPrimeWeight P
private abbrev W (R : Finset (MonicPrime F)) := ∏ P∈R,w F P

private theorem W_nonneg (R : Finset (MonicPrime F)) : 0≤W F R :=
  prod_nonneg (fun P _=>(reciprocalPrimeWeight_pos P).le)

/-- Free two-color mass: each included prime receives one of two labels. -/
def coloredMass (j : ℕ) : ℝ :=
  ∑ R∈eligibleSubsets j (∅ : Finset F[X]),∏ P∈R,(2*reciprocalPrimeWeight P)

/-- The cost of permitting the same prime in both original labels. -/
def overlapPenalty (r : ℕ) : ℝ :=
  ∏ P∈eligiblePrimes r (∅ : Finset F[X]), (1+(reciprocalPrimeWeight P)^2)

/-- The loss of one bad residue at a prime divisor of the prescribed h. -/
def shiftColorPenalty (j : ℕ) (h : F[X]) : ℝ :=
  ∏ P∈eligiblePrimes j (∅ : Finset F[X]), (1+if P.val∣h then reciprocalPrimeWeight P else 0)

private theorem sub_subsets {j : ℕ} {R T : Finset (MonicPrime F)}
    (hRT : R⊆T) (hT : T∈Subsets F j) : R∈Subsets F j :=
  mem_eligibleSubsets.2 ⟨hRT.trans (mem_eligibleSubsets.1 hT).1,
    (sum_le_sum_of_subset hRT).trans (mem_eligibleSubsets.1 hT).2⟩

private theorem sub_bound_mono {r s : ℕ} (h : r≤s) : Subsets F r ⊆ Subsets F s := by
  intro R hR
  obtain ⟨he,hb⟩ := mem_eligibleSubsets.1 hR
  refine mem_eligibleSubsets.2 ⟨fun P hP=>?_,hb.trans h⟩
  obtain ⟨hd,hn⟩ := mem_eligiblePrimes.1 (he hP)
  exact mem_eligiblePrimes.2 ⟨hd.trans h,hn⟩

set_option maxHeartbeats 700000 in
/-- Split a pair of squarefree configurations into common labels and
disjoint uniquely colored labels. Only the total degree cap doubles. -/
theorem squarefree_pair_mass_le_colored (r : ℕ) :
    (reciprocalSubsetMass r (∅ : Finset F[X]))^2 ≤ coloredMass F (2*r)*overlapPenalty F r := by
  classical
  let E := Primes F r
  let S := Subsets F r
  let T := Subsets F (2*r)
  let v (R : Finset (MonicPrime F)) := ∏ P∈R,(w F P)^2
  let C := T.sigma (fun R=>R.powerset)
  let f (z : Finset (MonicPrime F) × Finset (MonicPrime F)) :
      (Σ _R : Finset (MonicPrime F), Finset (MonicPrime F)) × Finset (MonicPrime F) :=
    (⟨(z.1 \ z.2) ∪ (z.2 \ z.1), z.1 \ z.2⟩,z.1∩z.2)
  let g (z : (Σ _R : Finset (MonicPrime F), Finset (MonicPrime F)) × Finset (MonicPrime F)) :=
    (W F z.1.2 * W F (z.1.1 \ z.1.2))*v z.2
  have hdis (A B : Finset (MonicPrime F)) : Disjoint (A\B) (B\A) := by
    rw [Finset.disjoint_left]
    intro P h₁ h₂
    exact (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).1
  have hrec (z : Finset (MonicPrime F) × Finset (MonicPrime F)) :
      ((f z).1.2 ∪ (f z).2, (f z).1.1 \ (f z).1.2 ∪ (f z).2)=z := by
    change ((z.1\z.2)∪(z.1∩z.2), ((z.1\z.2)∪(z.2\z.1))\(z.1\z.2)∪(z.1∩z.2))=z
    rw [sdiff_union_inter, union_sdiff_cancel_left (hdis z.1 z.2), inter_comm z.1 z.2,
      sdiff_union_inter]
  have hfi : Set.InjOn f (↑(S ×ˢ S) : Set (Finset (MonicPrime F) × Finset (MonicPrime F))) := by
    intro z _ z' _ he
    rw [← hrec z,← hrec z',he]
  have hmap : (S ×ˢ S).image f ⊆ C ×ˢ E.powerset := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hb
    obtain ⟨h₁,h₂⟩ := mem_product.1 hz
    have h₁' := mem_eligibleSubsets.1 h₁
    have h₂' := mem_eligibleSubsets.1 h₂
    have hU : (z.1\z.2)∪(z.2\z.1)∈T := by
      refine mem_eligibleSubsets.2 ⟨?_,?_⟩
      · intro P hP
        have hPe : P∈E := (mem_union.1 hP).elim
          (fun hp=>h₁'.1 (mem_sdiff.1 hp).1) (fun hp=>h₂'.1 (mem_sdiff.1 hp).1)
        obtain ⟨hpd,hpn⟩ := mem_eligiblePrimes.1 hPe
        exact mem_eligiblePrimes.2 ⟨by omega,hpn⟩
      · have hA : ∑ P∈z.1\z.2,P.val.natDegree ≤ ∑ P∈z.1,P.val.natDegree :=
          sum_le_sum_of_subset sdiff_subset
        have hB : ∑ P∈z.2\z.1,P.val.natDegree ≤ ∑ P∈z.2,P.val.natDegree :=
          sum_le_sum_of_subset sdiff_subset
        rw [sum_union (hdis z.1 z.2)]
        linarith [h₁'.2,h₂'.2]
    exact mem_product.2 ⟨mem_sigma.2 ⟨hU,mem_powerset.2 (subset_union_left)⟩,
      mem_powerset.2 fun P hP=>h₁'.1 (mem_inter.1 hP).1⟩
  have hvalue (z : Finset (MonicPrime F) × Finset (MonicPrime F)) :
      W F z.1*W F z.2=g (f z) := by
    have hA : W F (z.1∩z.2)*W F (z.1\z.2)=W F z.1 :=
      prod_inter_mul_prod_sdiff _ _ _
    have hB : W F (z.1∩z.2)*W F (z.2\z.1)=W F z.2 := by
      rw [inter_comm]
      exact prod_inter_mul_prod_sdiff _ _ _
    have hC : v (z.1∩z.2)=(W F (z.1∩z.2))^2 := by
      dsimp only [v,W]
      rw [prod_pow]
    change _ = (W F (z.1\z.2)*W F (((z.1\z.2)∪(z.2\z.1))\(z.1\z.2)))*v (z.1∩z.2)
    rw [union_sdiff_cancel_left (hdis z.1 z.2),hC,← hA,← hB]
    ring
  have hcolor : (∑ z∈C,W F z.2*W F (z.1\z.2))=coloredMass F (2*r) := by
    unfold C coloredMass
    rw [Finset.sum_sigma]
    refine sum_congr rfl (fun R _=>?_)
    simp only [two_mul, W, prod_add]
  calc
    _ = ∑ z∈S ×ˢ S,W F z.1*W F z.2 := by
      simp only [pow_two,reciprocalSubsetMass,sum_mul_sum,sum_product,S,W]
    _ = ∑ z∈(S ×ˢ S).image f,g z := by
      rw [sum_image hfi]
      exact sum_congr rfl (fun z _=>hvalue z)
    _ ≤ ∑ z∈C ×ˢ E.powerset,g z :=
      sum_le_sum_of_subset_of_nonneg hmap (fun z _ _=>mul_nonneg
        (mul_nonneg (W_nonneg F _) (W_nonneg F _)) (prod_nonneg fun _ _=>sq_nonneg _))
    _ = _ := by
      rw [sum_product]
      simp_rw [g,← mul_sum]
      rw [← sum_mul,hcolor,← prod_one_add]
      rfl

private def phaseWeight (h : F[X]) (P : MonicPrime F) : ℝ :=
  (if P.val∣h then 1 else 2)*w F P

private def extraWeight (h : F[X]) (P : MonicPrime F) : ℝ :=
  if P.val∣h then w F P else 0

private theorem phaseWeight_eq_badProbability (h : F[X]) (P : MonicPrime F) :
    phaseWeight F h P=badProbability h P.val := by
  unfold phaseWeight badProbability
  by_cases hp : P.val∣h <;> simp [hp,w,reciprocalPrimeWeight,div_eq_mul_inv]

private theorem extraWeight_nonneg (h : F[X]) (P : MonicPrime F) :
    0≤extraWeight F h P := by
  unfold extraWeight
  split
  · exact (reciprocalPrimeWeight_pos P).le
  · exact le_rfl

private theorem phaseWeight_nonneg (h : F[X]) (P : MonicPrime F) :
    0≤phaseWeight F h P := by
  unfold phaseWeight
  exact mul_nonneg (by split <;> norm_num) (reciprocalPrimeWeight_pos P).le

private theorem phaseWeight_le_odds (hq : 3≤Fintype.card F) (h : F[X]) (P : MonicPrime F) :
    phaseWeight F h P≤badProbability h P.val/(1-badProbability h P.val) := by
  rw [phaseWeight_eq_badProbability]
  have hq' : (3:ℝ)≤(Fintype.card F:ℝ) := by exact_mod_cast hq
  have hpos : 0<(Fintype.card F:ℝ)^P.val.natDegree := pow_pos (by linarith) _
  have hp : badProbability h P.val<1 := by
    have hb : (3:ℝ)≤(Fintype.card F:ℝ)^P.val.natDegree :=
      hq'.trans (le_self_pow₀ (by linarith) P.2.2.natDegree_pos.ne')
    unfold badProbability
    apply (div_lt_iff₀ hpos).2
    split <;> norm_num <;> linarith
  apply (le_div_iff₀ (sub_pos.2 hp)).2
  nlinarith [sq_nonneg (badProbability h P.val)]

set_option maxHeartbeats 700000 in
/-- At a prime dividing h the extra color is lost. Expanding the
extra-color sum gives an exact finite product upper for that loss. -/
theorem colored_mass_le_anchored (hq : 3≤Fintype.card F) (j : ℕ) (h : F[X]) :
    coloredMass F j≤anchoredPairMass F j h * shiftColorPenalty F j h := by
  classical
  let T := Subsets F j
  let E := Primes F j
  let A (R : Finset (MonicPrime F)) := ∏ P∈R,extraWeight F h P
  let B (R : Finset (MonicPrime F)) := ∏ P∈R,phaseWeight F h P
  let C := T.sigma (fun R=>R.powerset)
  let f (z : Σ _R : Finset (MonicPrime F), Finset (MonicPrime F)) := (z.1 \ z.2,z.2)
  let g (z : Finset (MonicPrime F) × Finset (MonicPrime F)) := B z.1*A z.2
  have hx (P : MonicPrime F) : 2*w F P=extraWeight F h P+phaseWeight F h P := by
    by_cases hp : P.val∣h <;> simp [extraWeight,phaseWeight,hp,two_mul]
  have hc : coloredMass F j=∑ z∈C,g (f z) := by
    unfold coloredMass C
    rw [Finset.sum_sigma]
    refine sum_congr rfl (fun R _=>?_)
    simp only [hx,prod_add,g,f,A,B,mul_comm]
  have hi : Set.InjOn f (↑C : Set (Σ _R : Finset (MonicPrime F), Finset (MonicPrime F))) := by
    intro z hz z' hz' he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change z.1\z.2=z'.1\z'.2 at h₁
    change z.2=z'.2 at h₂
    have hsub : z.2⊆z.1 := mem_powerset.1 (mem_sigma.1 hz).2
    have hsub' : z'.2⊆z'.1 := mem_powerset.1 (mem_sigma.1 hz').2
    have hh : z.1=z'.1 := by
      rw [← sdiff_union_of_subset hsub,← sdiff_union_of_subset hsub',h₁,h₂]
    cases z
    cases z'
    cases hh
    cases h₂
    rfl
  have hC : C.image f ⊆ T ×ˢ E.powerset := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.1 hz
    obtain ⟨h1,h2⟩ := mem_sigma.1 hu
    exact mem_product.2 ⟨sub_subsets F sdiff_subset h1,mem_powerset.2
      ((mem_powerset.1 h2).trans (mem_eligibleSubsets.1 h1).1)⟩
  have hnn (z : Finset (MonicPrime F) × Finset (MonicPrime F)) : 0≤g z :=
    mul_nonneg (prod_nonneg fun P _=>phaseWeight_nonneg F h P)
      (prod_nonneg fun P _=>extraWeight_nonneg F h P)
  have hB : ∑ R∈T,B R≤anchoredPairMass F j h := by
    apply sum_le_sum
    intro R _
    exact prod_le_prod₀ (fun P _=>phaseWeight_nonneg F h P) (fun P _=>phaseWeight_le_odds F hq h P)
  calc
    _ = ∑ z∈C.image f,g z := hc.trans (sum_image hi).symm
    _ ≤ ∑ z∈T ×ˢ E.powerset,g z := sum_le_sum_of_subset_of_nonneg hC (fun z _ _=>hnn z)
    _ = (∑ R∈T,B R)*shiftColorPenalty F j h := by
      rw [sum_product]
      simp_rw [g,← mul_sum]
      rw [← sum_mul,← prod_one_add]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hB
      (prod_nonneg fun P _=>add_nonneg zero_le_one (extraWeight_nonneg F h P))


private theorem w_as_norm_inv (P : MonicPrime F) :
    w F P = (polyNorm F P.val : ℝ)⁻¹ := by
  simp only [w,reciprocalPrimeWeight,one_div,polyNorm, P.2.1.ne_zero,ite_false,Nat.cast_pow]

private theorem hnorm_three (hq : 3≤Fintype.card F) (P : MonicPrime F) :
    (3:ℝ)≤(polyNorm F P.val:ℝ) := by
  have hq' : (3:ℝ)≤(Fintype.card F:ℝ) := by exact_mod_cast hq
  simp only [polyNorm,P.2.1.ne_zero,ite_false,Nat.cast_pow]
  exact hq'.trans (le_self_pow₀ (by linarith) P.2.2.natDegree_pos.ne')

private theorem local_factor_one (P : MonicPrime F) :
    singularLocalFactor F 1 P=1-((polyNorm F P.val:ℝ)-1)⁻¹^2 := by
  have hnd : ¬ P.val∣(1:F[X]) := fun h=>P.2.2.not_isUnit (isUnit_of_dvd_one h)
  simp only [singularLocalFactor,hnd,ite_false]

/-- The entire overlap cost is dominated by the existing
base singular product. No estimate for prime progressions is assumed. -/
theorem overlap_penalty_upper (hq : 3≤Fintype.card F) (r : ℕ) :
    overlapPenalty F r ≤ (singularSeries F 1)⁻¹ := by
  let E := Primes F r
  have hq' : 2<Fintype.card F := hq
  have hs : singularSeries F (1:F[X])>0 := singularSeries_pos F hq' one_ne_zero
  have hbase (P : MonicPrime F) : singularLocalFactor F 1 P≤1 := by
    rw [local_factor_one F]
    exact sub_le_self _ (sq_nonneg _)
  have hprod : singularSeries F 1≤∏ P∈E,singularLocalFactor F 1 P := by
    unfold singularSeries
    apply le_of_tendsto (multipliable_singularLocalFactor F (one_ne_zero : (1:F[X])≠0)).hasProd
    refine Filter.eventually_atTop.2 ⟨E,fun s hs'=>?_⟩
    exact prod_le_prod_of_subset_of_le_one₀ hs'
      (fun P _=>(singularLocalFactor_pos F hq' 1 P).le) (fun P _ _=>hbase P)
  have hloc (P : MonicPrime F) : 1+(w F P)^2≤(singularLocalFactor F 1 P)⁻¹ := by
    let Q := (polyNorm F P.val:ℝ)
    have hQ : 3≤Q := hnorm_three F hq P
    have hm : Q⁻¹≤(Q-1)⁻¹ := by
      simpa only [one_div] using (one_div_le_one_div_of_le (show 0<Q-1 by linarith)
        (show Q-1≤Q by linarith))
    have hn : 0≤Q⁻¹ := inv_nonneg.2 (by linarith)
    have hsq := pow_le_pow_left₀ hn hm 2
    rw [←one_div]
    apply (le_div_iff₀ (singularLocalFactor_pos F hq' 1 P)).2
    rw [local_factor_one F,w_as_norm_inv F]
    change (1+Q⁻¹^2)*(1-(Q-1)⁻¹^2)≤1
    calc
      _ ≤ (1+Q⁻¹^2)*(1-Q⁻¹^2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hsq _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (Q⁻¹^2)]
  calc
    _ ≤ ∏ P∈E,(singularLocalFactor F 1 P)⁻¹ :=
      prod_le_prod₀ (fun P _=>by positivity) (fun P _=>hloc P)
    _ = (∏ P∈E,singularLocalFactor F 1 P)⁻¹ := by rw [prod_inv_distrib]
    _ ≤ _ := by simpa only [one_div] using (one_div_le_one_div_of_le hs hprod)

set_option maxHeartbeats 500000 in
/-- The extra-color loss at the literal divisors of h is bounded
by the ratio of the genuine singular products, uniformly in h. -/
theorem shift_color_penalty_upper (hq : 3≤Fintype.card F) (j : ℕ)
    (h : F[X]) (h0 : h≠0) :
    shiftColorPenalty F j h ≤ singularSeries F h/singularSeries F 1 := by
  let R (P : MonicPrime F) := singularLocalFactor F h P/singularLocalFactor F 1 P
  have hq' : 2<Fintype.card F := hq
  have hs : singularSeries F (1:F[X])>0 := singularSeries_pos F hq' one_ne_zero
  have hRn (P : MonicPrime F) : 0<R P :=
    div_pos (singularLocalFactor_pos F hq' h P) (singularLocalFactor_pos F hq' 1 P)
  have hEq (P : MonicPrime F) (hP : ¬ P.val∣h) : R P=1 := by
    have he : singularLocalFactor F h P=singularLocalFactor F 1 P := by
      rw [local_factor_one F,singularLocalFactor,ite_eq_right hP]
    change singularLocalFactor F h P/singularLocalFactor F 1 P=1
    rw [he,div_self (singularLocalFactor_pos F hq' 1 P).ne']
  have hloc (P : MonicPrime F) : 1+extraWeight F h P≤R P := by
    by_cases hP : P.val∣h
    · have hb : singularLocalFactor F 1 P≤1 := by
        rw [local_factor_one F]
        exact sub_le_self _ (sq_nonneg _)
      have hx : 0<1-w F P := by
        rw [w_as_norm_inv F]
        exact sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith [hnorm_three F hq P]))
      have hc : 1+w F P≤(1-w F P)⁻¹ := by
        rw [←one_div]
        apply (le_div_iff₀ hx).2
        nlinarith [sq_nonneg (w F P)]
      change 1+extraWeight F h P≤singularLocalFactor F h P/singularLocalFactor F 1 P
      apply (le_div_iff₀ (singularLocalFactor_pos F hq' 1 P)).2
      rw [extraWeight,ite_eq_left hP]
      calc
        _ ≤ (1+w F P)*1 := mul_le_mul_of_nonneg_left hb
          (add_nonneg zero_le_one (reciprocalPrimeWeight_pos P).le)
        _ ≤ _ := by
          rw [mul_one,singularLocalFactor,ite_eq_left hP]
          simpa only [w_as_norm_inv F] using hc
    · rw [hEq P hP,extraWeight,ite_eq_right hP,add_zero]
  have hm : Multipliable R := by
    apply multipliable_of_ne_finset_one (s:=Primes F h.natDegree)
    intro P hn
    apply hEq
    intro hd
    exact hn (mem_eligiblePrimes.2 ⟨natDegree_le_of_dvd hd h0,notMem_empty _⟩)
  have hT : (∏' P,R P)=singularSeries F h/singularSeries F 1 := by
    apply (eq_div_iff hs.ne').2
    change (∏' P,R P)*(∏' P,singularLocalFactor F 1 P)=_
    rw [← hm.tprod_mul (multipliable_singularLocalFactor F (one_ne_zero : (1:F[X])≠0))]
    unfold singularSeries
    congr 1
    ext P
    exact div_mul_cancel₀ _ (singularLocalFactor_pos F hq' 1 P).ne'
  calc
    _ ≤ ∏ P∈Primes F j,R P := prod_le_prod₀
      (fun P _=>add_nonneg zero_le_one (extraWeight_nonneg F h P)) (fun P _=>hloc P)
    _ ≤ ∏' P,R P := Multipliable.prod_le_tprod_of_nonneg
      (fun P _=>(hRn P).le) (fun P _=>(le_add_of_nonneg_right (extraWeight_nonneg F h P)).trans
        (hloc P)) hm
    _ = _ := hT

/-- A larger total-degree truncation can only add nonnegative terms. -/
theorem anchored_pair_mass_mono (hq : 3≤Fintype.card F) (h : F[X]) {r j : ℕ}
    (hle : r≤j) : anchoredPairMass F r h≤anchoredPairMass F j h := by
  apply sum_le_sum_of_subset_of_nonneg (sub_bound_mono F hle)
  intro R _ _
  refine prod_nonneg fun P _=> ?_
  exact (phaseWeight_nonneg F h P).trans (phaseWeight_le_odds F hq h P)

private theorem shift_color_penalty_nonneg (j : ℕ) (h : F[X]) :
    0≤shiftColorPenalty F j h :=
  prod_nonneg fun P _=>add_nonneg zero_le_one (extraWeight_nonneg F h P)

/-- Explicitly quadratic in r: the exact two-residue Selberg
denominator dominates the squared degree-weighted squarefree mass,
with one actual singular series at the same nonzero shift. -/
theorem anchored_pair_mass_quadratic (hq : 3≤Fintype.card F)
    (r j : ℕ) (hrj : 2*r≤j) (h : F[X]) (h0 : h≠0) :
    ((((r+1 : ℕ):ℝ)-((r-1 : ℕ):ℝ)/(Fintype.card F:ℝ))^2) *
        (singularSeries F 1)^2 ≤ anchoredPairMass F j h*singularSeries F h := by
  let S := singularSeries F (1:F[X])
  have hS : 0<S := singularSeries_pos F hq one_ne_zero
  have hH : 0<singularSeries F h := singularSeries_pos F hq h0
  have hG := anchoredPairMass_pos F hq j h
  have hG' := anchoredPairMass_pos F hq (2*r) h
  have hD : 0≤overlapPenalty F r :=
    prod_nonneg fun P _=>by positivity
  rw [←reciprocalSubsetMass_empty_eq_explicit]
  have hbound : (reciprocalSubsetMass r (∅ : Finset F[X]))^2 ≤
      (anchoredPairMass F j h*(singularSeries F h/S))*S⁻¹ := by
    calc
      _ ≤ coloredMass F (2*r)*overlapPenalty F r := squarefree_pair_mass_le_colored F r
      _ ≤ (anchoredPairMass F (2*r) h*shiftColorPenalty F (2*r) h)*overlapPenalty F r :=
        mul_le_mul_of_nonneg_right (colored_mass_le_anchored F hq (2*r) h) hD
      _ ≤ _ := by
        apply mul_le_mul _ (overlap_penalty_upper F hq r) hD (by positivity)
        exact mul_le_mul (anchored_pair_mass_mono F hq h hrj)
          (shift_color_penalty_upper F hq (2*r) h h0)
          (shift_color_penalty_nonneg F (2*r) h) hG.le
  calc
    _ ≤ ((anchoredPairMass F j h*(singularSeries F h/S))*S⁻¹)*S^2 :=
      mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ = _ := by field_simp [hS.ne']


omit [Field F] in
/-- Linear size of the available squarefree mass over every field with
at least three elements. Together with the exact bound this gives
a pointwise O_q(k⁻²) normalized contribution for the selected cell. -/
theorem squarefree_mass_at_least_two_thirds (hq : 3≤Fintype.card F) (r : ℕ) :
    (2/3:ℝ)*((r+1 : ℕ):ℝ) ≤
      ((r+1 : ℕ):ℝ)-((r-1 : ℕ):ℝ)/(Fintype.card F:ℝ) := by
  have hq' : (3:ℝ)≤(Fintype.card F:ℝ) := by exact_mod_cast hq
  have hN : (((r-1:ℕ):ℝ) : ℝ)≤((r+1:ℕ):ℝ) := by exact_mod_cast (by omega : r-1≤r+1)
  have h := (div_le_div_of_nonneg_left (by positivity : (0:ℝ)≤((r-1:ℕ):ℝ)) (by norm_num) hq').trans
    (div_le_div_of_nonneg_right hN (by norm_num : (0:ℝ)≤3))
  linarith

/-- Genuine pointwise normalized source contribution of the selected
interior four-prime degree cell, at every prescribed nonzero h.
The shift-normalization is literally the manuscript's S(h). -/
theorem normalized_interior_signed_upper (hq : 3≤Fintype.card F)
    (k : ℕ) (hk : 0<k) (h : V F (N k)) (h0 : h.val≠0) :
    (N k:ℝ)^2 *
      (∑ z∈interiorInputFibre F k hk h,
        familyDegreeMark F (N k) (e k) (Xpoly F k z)*
          familyDegreeMark F (N k) (d k) (Ypoly F k z)) /
        ((Fintype.card F:ℝ)^(N k)*singularSeries F h.val) ≤
      1 / (((((2*k+1 : ℕ):ℝ)-((2*k-1 : ℕ):ℝ)/(Fintype.card F:ℝ))^2)*
        (singularSeries F 1)^2) := by
  classical
  let q := (Fintype.card F:ℝ)
  let G := anchoredPairMass F (4*k) h.val
  let H := singularSeries F h.val
  let U := singularSeries F (1:F[X])
  let B := (((2*k+1:ℕ):ℝ)-((2*k-1:ℕ):ℝ)/q)
  let C := ∑ z∈interiorInputFibre F k hk h,
    familyDegreeMark F (N k) (e k) (Xpoly F k z)*
      familyDegreeMark F (N k) (d k) (Ypoly F k z)
  have hG : 0<G := anchoredPairMass_pos F hq (4*k) h.val
  have hH : 0<H := singularSeries_pos F hq h0
  have hU : 0<U := singularSeries_pos F hq one_ne_zero
  have hB : 0<B := explicitSquarefreeMass_pos (F:=F) (2*k)
  have hq0 : 0<q := by dsimp [q]; positivity
  have he : (0:ℝ)<e k := by dsimp [e]; positivity
  have hd : (0:ℝ)<d k := by dsimp [d]; positivity
  have hc : (19/125:ℝ)*(N k:ℝ)^2=(e k:ℝ)*(d k:ℝ) := by
    dsimp [N,e,d]
    push_cast
    ring
  have hu : C≤(19/125:ℝ)*q^(N k)/((e k:ℝ)*(d k:ℝ)*G) :=
    interior_signed_one_copy_upper F hq k (4*k) hk (by omega) h
  have hD : B^2*U^2≤G*H := anchored_pair_mass_quadratic F hq (2*k) (4*k)
    (by omega) h.val h0
  have h1 : (N k:ℝ)^2*C≤q^(N k)/G := by
    calc
      _ ≤ (N k:ℝ)^2*((19/125:ℝ)*q^(N k)/((e k:ℝ)*(d k:ℝ)*G)) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = ((19/125:ℝ)*(N k:ℝ)^2)*q^(N k)/((e k:ℝ)*(d k:ℝ)*G) := by ring
      _ = _ := by rw [hc]; field_simp [he.ne',hd.ne',hG.ne']
  change (N k:ℝ)^2*C/(q^(N k)*H)≤1/(B^2*U^2)
  calc
    _ ≤ (q^(N k)/G)/(q^(N k)*H) := div_le_div_of_nonneg_right h1 (by positivity)
    _ = 1/(G*H) := by field_simp [hq0.ne',hG.ne',hH.ne']
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) hD


/-- The input-indexed estimate is exactly the selected sum over
genuine rough rows at the same prescribed h, not an auxiliary model. -/
theorem normalized_interior_selected_row_upper (hq : 3≤Fintype.card F)
    (k y : ℕ) (hk : 0<k) (hy : y<d k) (h : V F (N k)) (h0 : h.val≠0) :
    (N k:ℝ)^2 *
      (∑ z∈(selectedInteriorRows F k y hk hy).filter
        (fun z=>PencilMoment.rowShift F (N k) (d k) y 1 z=h.val),
        interiorRowMark F k y z) /
        ((Fintype.card F:ℝ)^(N k)*singularSeries F h.val) ≤
      1 / (((((2*k+1 : ℕ):ℝ)-((2*k-1 : ℕ):ℝ)/(Fintype.card F:ℝ))^2)*
        (singularSeries F 1)^2) := by
  classical
  have hs :
      (selectedInteriorRows F k y hk hy).filter
          (fun z=>PencilMoment.rowShift F (N k) (d k) y 1 z=h.val) =
        (interiorInputFibre F k hk h).image (inputRow F k y hk hy) := by
    ext z
    simp only [selectedInteriorRows,interiorInputFibre,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨p,rfl⟩,hp⟩
      exact ⟨p,Subtype.ext ((input_row_shift F k y hk hy p).symm.trans hp),rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,rfl⟩,(input_row_shift F k y hk hy p).trans
        (congrArg (fun z : V F (N k)=>z.val) hp)⟩
  rw [hs,sum_image (input_row_injective F k y hk hy).injOn]
  simp only [input_row_joint_mark F k y hk hy]
  simpa only [interior_original_marks_joint_sign F k hk] using
    normalized_interior_signed_upper F hq k hk h h0


end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorAnchoredMass
