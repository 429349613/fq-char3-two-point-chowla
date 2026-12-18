module

public import OddTwin.Certs.EmpiricalAsymmetricFixedShift
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-! A local law domination for the high primes of the literal affine
pair. No assertion of independence for the entire actual coefficient
box is made: joint CRT moments can be used only on degree-fitting terms. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.TiltedTwoResidue

open Finset Polynomial OddTwin MinimalPrimeStrip OrthogonalPrimeSieve
open scoped BigOperators Classical
noncomputable section

/-- The two distinct residues are 0 and the nonzero affine residue. -/
def twoResidue (x : ℝ) (l r : Bool) : ℝ :=
  match l,r with
  | false,false => 1-2*x
  | true,true => 0
  | _,_ => x

def bernoulli (p : ℝ) (a : Bool) : ℝ := if a then p else 1-p

def unnormalized (x : ℝ) (a : Bool) : ℝ := if a then x/(1-x) else 1-x

def tiltC (x : ℝ) : ℝ := 1+x^2/(1-x)

def tiltP (x : ℝ) : ℝ := x/(1-x+x^2)

theorem two_residue_nonneg (x : ℝ) (hx₀ : 0≤x) (hx₁ : x≤1/2) (l r : Bool) :
    0≤twoResidue x l r := by
  cases l <;> cases r <;> simp [twoResidue] <;> linarith

theorem tilt_normalizer_pos (x : ℝ) (hx₁ : x<1) : 0<tiltC x :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) (sub_nonneg.2 hx₁.le))

theorem tilt_probability_properties (x : ℝ) (_hx₀ : 0≤x) (hx₁ : x<1) :
    x≤tiltP x ∧ tiltP x<1 ∧ 0≤tiltP x-x ∧ tiltP x-x≤2*x^2 := by
  have hx' : 0<1-x := sub_pos.2 hx₁
  have hden : 0<1-x+x^2 := add_pos_of_pos_of_nonneg hx' (sq_nonneg _)
  have hg : x≤tiltP x := by
    apply (le_div_iff₀ hden).2
    have ht := mul_nonneg (sq_nonneg x) hx'.le
    nlinarith only [ht]
  have hlt : tiltP x<1 := by
    apply (div_lt_iff₀ hden).2
    nlinarith only [sq_pos_of_pos hx']
  refine ⟨hg,hlt,sub_nonneg.2 hg,?_⟩
  have he : tiltP x-x = x^2*(1-x)/(1-x+x^2) := by
    unfold tiltP
    field_simp [hden.ne']
    ring
  rw [he]
  apply (div_le_iff₀ hden).2
  have h1 : x^2*(1-x)≤x^2*(1-x+x^2) :=
    mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg x]) (sq_nonneg x)
  have h2 : 0≤x^2*(1-x+x^2) := mul_nonneg (sq_nonneg x) hden.le
  nlinarith only [h1,h2]

theorem unnormalized_eq_sumWeight (x : ℝ) (_hx₀ : 0≤x) (hx₁ : x<1) (a : Bool) :
    unnormalized x a = tiltC x*bernoulli (tiltP x) a := by
  have hx : 1-x≠0 := (sub_pos.2 hx₁).ne'
  have hd : 1-x+x^2≠0 := (add_pos_of_pos_of_nonneg (sub_pos.2 hx₁) (sq_nonneg x)).ne'
  cases a <;> simp only [unnormalized,bernoulli,tiltC,tiltP,
    Bool.false_eq_true,ite_false,ite_true] <;> field_simp [hx,hd]; ring

/-- Pointwise two-site domination. The 00 inequality is exactly the
square x², and the two single-hit states have equality before tilting. -/
theorem two_residue_dominated (x : ℝ) (hx₀ : 0≤x) (hx₁ : x<1)
    (l r : Bool) :
    twoResidue x l r ≤ (tiltC x)^2 *
      (bernoulli (tiltP x) l*bernoulli (tiltP x) r) := by
  have hx : 0<1-x := sub_pos.2 hx₁
  have hh : twoResidue x l r ≤ unnormalized x l*unnormalized x r := by
    cases l <;> cases r
    · simp only [twoResidue,unnormalized,Bool.false_eq_true,ite_false]
      nlinarith only [sq_nonneg x]
    · simp only [twoResidue,unnormalized,Bool.false_eq_true,ite_false,ite_true]
      field_simp [hx.ne']
      exact le_rfl
    · simp only [twoResidue,unnormalized,Bool.false_eq_true,ite_false,ite_true]
      field_simp [hx.ne']
      exact le_rfl
    · simp only [twoResidue,unnormalized,ite_true]
      positivity
  rw [unnormalized_eq_sumWeight x hx₀ hx₁,unnormalized_eq_sumWeight x hx₀ hx₁] at hh
  convert hh using 1
  ring

/-- The tilted single-side odds are at least the original odds. -/
theorem tilted_odds_ge (x : ℝ) (hx₀ : 0≤x) (hx₁ : x<1) :
    x/(1-x) ≤ tiltP x/(1-tiltP x) := by
  obtain ⟨h₁,h₂,_,_⟩ := tilt_probability_properties x hx₀ hx₁
  exact (div_le_div_of_nonneg_right h₁ (sub_nonneg.2 hx₁.le)).trans
    (div_le_div_of_nonneg_left (hx₀.trans h₁) (sub_pos.2 h₂) (sub_le_sub_left h₁ _))

theorem tilt_normalizer_exp_bound (x : ℝ) (_hx₀ : 0≤x) (hx₁ : x≤1/2) :
    (tiltC x)^2 ≤ Real.exp (4*x^2) := by
  have h₁ : 0<1-x := by linarith
  have h₂ : x^2/(1-x)≤2*x^2 := by
    apply (div_le_iff₀ h₁).2
    have h := mul_nonneg (sq_nonneg x) (show 0≤1-2*x by linarith)
    nlinarith only [h]
  have hC : 0≤tiltC x := (tilt_normalizer_pos x (by linarith)).le
  have he₁ : tiltC x≤Real.exp (x^2/(1-x)) := by
    simpa only [tiltC,add_comm] using Real.add_one_le_exp (x^2/(1-x))
  have he : tiltC x≤Real.exp (2*x^2) := he₁.trans (Real.exp_le_exp.2 h₂)
  calc
    _ ≤ (Real.exp (2*x^2))^2 := pow_le_pow_left₀ hC he 2
    _ = _ := by rw [pow_two,← Real.exp_add]; ring_nf

variable {ι : Type*} [Fintype ι]

/-- The exact cumulative tilt normalizer, before any prime estimate. -/
def totalTilt (x : ι→ℝ) : ℝ := ∏ i,(tiltC (x i))^2

theorem total_tilt_exp_bound (x : ι→ℝ) (hx₀ : ∀ i,0≤x i) (hx₁ : ∀ i,x i≤1/2) :
    totalTilt x ≤ Real.exp (4*∑ i,(x i)^2) := by
  unfold totalTilt
  calc
    _ ≤ ∏ i,Real.exp (4*(x i)^2) :=
      prod_le_prod₀ (fun _ _=>sq_nonneg _) (fun i _=>tilt_normalizer_exp_bound (x i) (hx₀ i) (hx₁ i))
    _ = _ := by rw [← Real.exp_sum,mul_sum]

def coupledWeight (x : ι→ℝ) (l r : ι→Bool) : ℝ :=
  ∏ i,twoResidue (x i) (l i) (r i)

def tiltedWeight (x : ι→ℝ) (l : ι→Bool) : ℝ :=
  ∏ i,bernoulli (tiltP (x i)) (l i)

theorem coupled_weight_dominated (x : ι→ℝ) (hx₀ : ∀ i,0≤x i) (hx₁ : ∀ i,x i≤1/2)
    (l r : ι→Bool) :
    coupledWeight x l r ≤ totalTilt x*(tiltedWeight x l*tiltedWeight x r) := by
  unfold coupledWeight totalTilt tiltedWeight
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _=>two_residue_nonneg _ (hx₀ i) (hx₁ i) _ _)
    (fun i _=>two_residue_dominated _ (hx₀ i) (by linarith [hx₁ i]) _ _)

/-- Product domination under arbitrary nonnegative left and right tests.
The independent law here is an auxiliary product of exact conditional
*local* laws, not the full distribution of actual polynomial pairs. -/
theorem tensor_tilt_nonnegative_tests (x : ι→ℝ)
    (hx₀ : ∀ i,0≤x i) (hx₁ : ∀ i,x i≤1/2)
    (L R : (ι→Bool)→ℝ) (hL : ∀ l,0≤L l) (hR : ∀ r,0≤R r) :
    (∑ l : ι→Bool,∑ r : ι→Bool,L l*R r*coupledWeight x l r) ≤
      totalTilt x*(∑ l : ι→Bool,L l*tiltedWeight x l)*(∑ r : ι→Bool,R r*tiltedWeight x r) := by
  calc
    _ ≤ ∑ l : ι→Bool,∑ r : ι→Bool,
        L l*R r*(totalTilt x*(tiltedWeight x l*tiltedWeight x r)) :=
      sum_le_sum (fun l _=>sum_le_sum (fun r _=>
        mul_le_mul_of_nonneg_left (coupled_weight_dominated x hx₀ hx₁ l r) (mul_nonneg (hL l) (hR r))))
    _ = ∑ l : ι→Bool,∑ r : ι→Bool,
        (totalTilt x*(L l*tiltedWeight x l))*(R r*tiltedWeight x r) := by
      refine sum_congr rfl (fun l _=>sum_congr rfl (fun r _=>?_))
      ring
    _ = _ := by rw [← sum_mul_sum,← mul_sum]

section GenuinePrimes

variable (F : Type*) [Field F] [Fintype F]

/-- All possible high-prime tilt errors are summable on the actual,
genuine monic primes, not on a free degree label multiset. -/
theorem prime_square_tail (y : ℕ) (S : Finset (MonicPrime F))
    (hy : ∀ p∈S,y<p.val.natDegree) :
    ∑ p∈S,(reciprocalPrimeWeight p)^2 ≤
      1/((Fintype.card F:ℝ)^y*((Fintype.card F:ℝ)-1)) := by
  let q := (Fintype.card F:ℝ)
  let L := S.sup fun p=>p.val.natDegree
  let B (a : ℕ) := S.filter fun p=>p.val.natDegree=a
  have hq : 1<q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α:=F)
  have hq₀ : 0<q := by linarith
  have hmaps (p : MonicPrime F) (hp : p∈S) : p.val.natDegree∈Ico (y+1) (L+1) :=
    mem_Ico.2 ⟨Nat.succ_le_of_lt (hy p hp),Nat.lt_succ_of_le (le_sup (f:=fun P : MonicPrime F=>P.val.natDegree) hp)⟩
  have hB (a : ℕ) (ha : a∈Ico (y+1) (L+1)) :
      ∑ p∈B a,(reciprocalPrimeWeight p)^2≤(q⁻¹)^a := by
    have ha₀ : 0<a := (Nat.zero_lt_succ y).trans_le (mem_Ico.1 ha).1
    let U : Finset F[X] := (B a).map ⟨Subtype.val,Subtype.val_injective⟩
    have hU (p : F[X]) (hp : p∈U) : p∈P F a := by
      obtain ⟨z,hz,rfl⟩ := mem_map.1 hp
      exact ⟨⟨z.2.1,(mem_filter.1 hz).2⟩,z.2.2⟩
    have hD : (B a).card*a≤(Fintype.card F)^a := by
      simpa only [U,card_map] using prime_family_card_mul_degree_le a ha₀ U hU
    have hc : ((B a).card:ℝ)≤q^a := by
      have hh : ((B a).card:ℝ)*(a:ℝ)≤q^a := by dsimp [q]; exact_mod_cast hD
      have ha' : (1:ℝ)≤a := by exact_mod_cast ha₀
      have h₀ : ((B a).card:ℝ)≤((B a).card:ℝ)*(a:ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (B a).card)
      exact h₀.trans hh
    calc
      _ = ((B a).card:ℝ)*(1/q^a)^2 := by
        rw [show (∑ p∈B a,(reciprocalPrimeWeight p)^2)=(∑ _p∈B a,(1/q^a)^2) by
          exact sum_congr rfl (fun p hp=>by rw [reciprocalPrimeWeight,(mem_filter.1 hp).2])]
        simp [nsmul_eq_mul]
      _ ≤ q^a*(1/q^a)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = (q⁻¹)^a := by
        rw [inv_pow]
        field_simp [hq₀.ne']
  rw [← sum_fiberwise_of_maps_to hmaps (fun p=>(reciprocalPrimeWeight p)^2)]
  calc
    _ ≤ ∑ a∈Ico (y+1) (L+1),(q⁻¹)^a := sum_le_sum hB
    _ ≤ (q⁻¹)^(y+1)/(1-q⁻¹) := geom_sum_Ico_le_of_lt_one (inv_nonneg.2 hq₀.le)
      ((inv_lt_one₀ hq₀).2 hq)
    _ = _ := by
      rw [pow_succ,inv_pow]
      have hx : 1-q⁻¹≠0 := (sub_pos.2 ((inv_lt_one₀ hq₀).2 hq)).ne'
      have hy : q-1≠0 := (sub_pos.2 hq).ne'
      change (q^y)⁻¹ * q⁻¹ / (1 - q⁻¹) = 1/(q^y*(q-1))
      field_simp [hq₀.ne',hx,hy]

/-- Explicit exponentially small upper for the exact normalizer on
any finite collection of true high primes. -/
theorem actual_high_prime_tilt_upper (y : ℕ) (S : Finset (MonicPrime F))
    (hy : ∀ p∈S,y<p.val.natDegree) :
    totalTilt (fun p : ↥S=>reciprocalPrimeWeight p.val) ≤
      Real.exp (4/((Fintype.card F:ℝ)^y*((Fintype.card F:ℝ)-1))) := by
  let x (p : ↥S) := reciprocalPrimeWeight p.val
  have hq : (2:ℝ)≤(Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card
  have ht (p : ↥S) : x p≤1/2 := by
    have hh : (2:ℝ)≤(Fintype.card F:ℝ)^p.val.val.natDegree := hq.trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : (1:ℝ)≤Fintype.card F)
        p.val.2.2.natDegree_pos :
          (Fintype.card F:ℝ)^1≤(Fintype.card F:ℝ)^p.val.val.natDegree))
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hh
  have hTail (S : Finset (MonicPrime F)) (hh : ∀ p∈S,y<p.val.natDegree) :
      ∑ p : ↥S,(reciprocalPrimeWeight p.val)^2 ≤
      1/((Fintype.card F:ℝ)^y*((Fintype.card F:ℝ)-1)) := by
    rw [← attach_eq_univ,Finset.sum_attach S (fun p=>(reciprocalPrimeWeight p)^2)]
    exact prime_square_tail F y S hh
  refine (total_tilt_exp_bound x (fun p=>(reciprocalPrimeWeight_pos p.val).le) ht).trans ?_
  apply Real.exp_le_exp.2
  simpa only [x,mul_one_div] using mul_le_mul_of_nonneg_left (hTail S hy) (by norm_num : (0:ℝ)≤4)

end GenuinePrimes

section LiteralStateCRT

variable (F : Type*) [Field F] [Fintype F]

def canonicalResidues (p : MonicPrime F) : Finset F[X] :=
  (univ : Finset (V F p.val.natDegree)).map ⟨Subtype.val,Subtype.val_injective⟩

theorem canonical_residue_mem_iff (p : MonicPrime F) (a : F[X]) :
    a∈canonicalResidues F p ↔ a %ₘ p.val=a := by
  rw [modByMonic_eq_self_iff p.2.1,degree_eq_natDegree p.2.1.ne_zero]
  constructor
  · intro ha
    obtain ⟨z,_,rfl⟩ := mem_map.1 ha
    exact (mem_degreeLT.1 z.2)
  · intro ha
    exact mem_map.2 ⟨⟨a,mem_degreeLT.2 ha⟩,mem_univ _,rfl⟩

private theorem card_canonical_residues (p : MonicPrime F) :
    (canonicalResidues F p).card=(Fintype.card F)^p.val.natDegree := by
  rw [canonicalResidues,card_map,card_univ,card_V]

def affineRightResidue (slope : Fˣ) (h : F[X]) (p : MonicPrime F) : F[X] :=
  affineResidue slope h %ₘ p.val

omit [Fintype F] in
private theorem affine_right_residue_ne0 (slope : Fˣ) (h : F[X]) (p : MonicPrime F)
    (hh : ¬p.val∣h) : affineRightResidue F slope h p≠0 := by
  intro hz
  apply hh
  exact (affineResidue_dvd_iff slope h _).1 ((modByMonic_eq_zero_iff_dvd p.2.1).1 hz)

def stateResidues (slope : Fˣ) (h : F[X]) (p : MonicPrime F) (l r : Bool) : Finset F[X] :=
  match l,r with
  | false,false => canonicalResidues F p \ badResidues slope h p.val
  | true,false => {0}
  | false,true => {affineRightResidue F slope h p}
  | true,true => ∅

omit [Fintype F] in
def genuineState (slope : Fˣ) (h : F[X]) (p : MonicPrime F) (X : F[X]) : Bool×Bool :=
  (decide (p.val∣X),decide (p.val∣affine F slope h X))

/-- Every state residue is canonical for applying the anchored CRT. -/
theorem state_residue_canonical (slope : Fˣ) (h : F[X]) (p : MonicPrime F) (l r : Bool)
    (a : F[X]) (ha : a∈stateResidues F slope h p l r) : a %ₘ p.val=a := by
  cases l <;> cases r
  · exact (canonical_residue_mem_iff F p a).1 (mem_sdiff.1 ha).1
  · have he : a=affineRightResidue F slope h p := mem_singleton.1 ha
    rw [he,affineRightResidue,modByMonic_eq_self_iff p.2.1]
    exact degree_modByMonic_lt _ p.2.1
  · have he : a=0 := mem_singleton.1 ha
    simp [he]
  · exact (notMem_empty _ ha).elim

/-- The bit states here really are divisibility of X and λX+h; the
disjoint-residue law is asserted only off the divisors of this h. -/
theorem genuine_state_iff (slope : Fˣ) (h X : F[X]) (p : MonicPrime F)
    (hh : ¬p.val∣h) (l r : Bool) :
    X %ₘ p.val∈stateResidues F slope h p l r ↔ genuineState F slope h p X=(l,r) := by
  have hzero : X %ₘ p.val=0 ↔ p.val∣X := modByMonic_eq_zero_iff_dvd p.2.1
  have hright : X %ₘ p.val=affineRightResidue F slope h p ↔ p.val∣affine F slope h X :=
    (modByMonic_eq_iff_dvd_sub p.2.1).trans (dvd_affine_iff_ordinary slope h X _).symm
  have hc : X %ₘ p.val∈canonicalResidues F p := by
    rw [canonical_residue_mem_iff F p _,modByMonic_eq_self_iff p.2.1]
    exact degree_modByMonic_lt _ p.2.1
  have hbad := mem_badResidues_iff slope h X _ p.2.1
  by_cases hL : p.val∣X <;> by_cases hR : p.val∣affine F slope h X
  · exact ((affine_right_residue_ne0 F slope h p hh) ((hright.2 hR).symm.trans (hzero.2 hL))).elim
  · cases l <;> cases r <;> simp [stateResidues,genuineState,hL,hR,hc,
      hbad,hzero,hright]
  · cases l <;> cases r <;> simp [stateResidues,genuineState,hL,hR,hc,
      hbad,hzero,hright]
  · cases l <;> cases r <;> simp [stateResidues,genuineState,hL,hR,hc,
      hbad,hzero,hright]

/-- Exact local cardinal, with zero in the impossible simultaneous hit. -/
theorem state_residue_card (slope : Fˣ) (h : F[X]) (p : MonicPrime F)
    (hh : ¬p.val∣h) (l r : Bool) :
    ((stateResidues F slope h p l r).card:ℝ) =
      (Fintype.card F:ℝ)^p.val.natDegree*twoResidue (reciprocalPrimeWeight p) l r := by
  let q := (Fintype.card F:ℝ)^p.val.natDegree
  have hq : q≠0 := by dsimp [q]; positivity
  have hSub : badResidues slope h p.val ⊆ canonicalResidues F p := by
    intro a ha
    exact (canonical_residue_mem_iff F p a).2 (badResidues_canonical slope h _ p.2.1 a ha)
  have hcb : (badResidues slope h p.val).card=2 := by rw [badResidues_card slope h _ p.2.1,ite_eq_right hh]
  have hct : 2≤(canonicalResidues F p).card := hcb ▸ card_le_card hSub
  cases l <;> cases r
  · rw [stateResidues,card_sdiff_of_subset hSub,hcb,Nat.cast_sub hct,Nat.cast_ofNat,
      card_canonical_residues,Nat.cast_pow]
    change q-2=q*(1-2*(1/q))
    field_simp [hq]
  · change (({affineRightResidue F slope h p} : Finset F[X]).card:ℝ)=q*(1/q)
    rw [card_singleton,Nat.cast_one,mul_one_div,div_self hq]
  · change (({0} : Finset F[X]).card:ℝ)=q*(1/q)
    rw [card_singleton,Nat.cast_one,mul_one_div,div_self hq]
  · simp [stateResidues,twoResidue]

set_option maxHeartbeats 800000 in
/-- Conditional joint CRT state law for one genuine, degree-fitting test
support. The slope and shift are fixed throughout, as are the marks.
The theorem does not require fitting all genuinely eligible primes at
once. -/
theorem anchored_two_residue_states (n : ℕ) (slope : Fˣ) (h E J : F[X])
    (hE : E.Monic) (hJ : J.Monic) (hEJ : IsCoprime E J)
    (S : Finset (MonicPrime F)) (l r : MonicPrime F→Bool)
    (hS : ∀ p∈S,IsCoprime (E*J) p.val)
    (hh : ∀ p∈S,¬p.val∣h)
    (hn : (E*J).natDegree+(∑ p∈S,p.val.natDegree)≤n) :
    (Nat.card {X : M F n // E∣X.val ∧ J∣affine F slope h X.val ∧
      ∀ p∈S,genuineState F slope h p X.val=(l p,r p)}:ℝ) =
      (Fintype.card F:ℝ)^(n-(E*J).natDegree)*
        ∏ p∈S,twoResidue (reciprocalPrimeWeight p) (l p) (r p) := by
  obtain ⟨a,ha⟩ := crt_marked_affine slope h E J hEJ
  let R (p : MonicPrime F) := stateResidues F slope h p (l p) (r p)
  have he : {X : M F n // E∣X.val ∧ J∣affine F slope h X.val ∧
        ∀ p∈S,genuineState F slope h p X.val=(l p,r p)} ≃
      {X : M F n // E*J∣X.val-a ∧ ∀ p∈S,X.val %ₘ p.val∈R p} := by
    refine Equiv.subtypeEquivRight (fun X=>?_ )
    rw [← and_assoc,ha X.val]
    apply and_congr_right
    intro _
    exact ⟨fun hx p hp=>(genuine_state_iff F slope h X.val p (hh p hp) (l p) (r p)).2 (hx p hp),
      fun hx p hp=>(genuine_state_iff F slope h X.val p (hh p hp) (l p) (r p)).1 (hx p hp)⟩
  have hm (p : MonicPrime F) (_ : p∈S) : p.val.Monic := p.2.1
  have hdeg : ((E*J)*∏ p∈S,p.val).natDegree=(E*J).natDegree+∑ p∈S,p.val.natDegree := by
    rw [(hE.mul hJ).natDegree_mul (monic_prod_of_monic S _ hm),natDegree_prod_of_monic S _ hm]
  rw [Nat.card_congr he,card_anchored_choices n S (fun p=>p.val) R (E*J) a (hE.mul hJ)
    hm hS (fun _ _ _ _ hne=>monicPrime_coprime_of_ne hne)
    (fun p _ b hb=>state_residue_canonical F slope h p (l p) (r p) b hb) (hdeg.trans_le hn)]
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  have hprod : (∏ p∈S,((R p).card:ℝ)) =
      ∏ p∈S,(Fintype.card F:ℝ)^p.val.natDegree*twoResidue (reciprocalPrimeWeight p) (l p) (r p) :=
    prod_congr rfl (fun p hp=>state_residue_card F slope h p (hh p hp) (l p) (r p))
  rw [hprod,prod_mul_distrib,prod_pow_eq_pow_sum,hdeg]
  have hn' :
      n-(E*J).natDegree=(n-((E*J).natDegree+∑ p∈S,p.val.natDegree))+
        (∑ p∈S,p.val.natDegree) := by omega
  conv_rhs => rw [hn',pow_add]
  ring

end LiteralStateCRT

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.TiltedTwoResidue

