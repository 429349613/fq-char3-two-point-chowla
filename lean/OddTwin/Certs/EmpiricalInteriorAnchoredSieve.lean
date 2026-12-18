module

public import OddTwin.Certs.EmpiricalInteriorPencilFamily
public import OddTwin.Core.DiagonalPrimeSieveMass
import Mathlib.Tactic

/-! A two-sided upper sieve at the prescribed shift, summing the
genuine interior prime anchors rather than averaging over shifts. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorAnchoredSieve

open Polynomial Finset OddTwin MinimalPrimeStrip OrthogonalPrimeSieve
open OddTwin.DiagonalPrimeSieveMass OddTwin.DoubleEmptyUnsharedPrime
open InteriorPencilFamily
open scoped BigOperators Classical

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

/-- Conditional monic progression with the actual two marked divisibilities. -/
abbrev AnchoredBox (n : ℕ) (slope : Fˣ) (h E J : F[X]) :=
  {A : M F n // E ∣ A.val ∧ J ∣ affine F slope h A.val}

omit [Fintype F] in
def badEvent {n : ℕ} {slope : Fˣ} {h E J : F[X]}
    (P : MonicPrime F) (x : AnchoredBox F n slope h E J) : Prop :=
  P.val ∣ x.val.val ∨ P.val ∣ affine F slope h x.val.val

/-- The actual conditional Selberg denominator keeps the exact one/two
residue law at every prime, including the divisors of this very shift. -/
def anchoredPairMass (j : ℕ) (h : F[X]) : ℝ :=
  ∑ R ∈ eligibleSubsets j (∅ : Finset F[X]), ∏ P ∈ R,
    badProbability h P.val / (1 - badProbability h P.val)

private theorem badProbability_pos_lt_one (hq : 3 ≤ Fintype.card F)
    (h : F[X]) (P : MonicPrime F) :
    0 < badProbability h P.val ∧ badProbability h P.val < 1 := by
  have hq' : (3:ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hpos : 0 < (Fintype.card F:ℝ)^P.val.natDegree := pow_pos (by linarith) _
  have hp : (3:ℝ) ≤ (Fintype.card F:ℝ)^P.val.natDegree := by
    calc
      _ ≤ (Fintype.card F:ℝ) := hq'
      _ = (Fintype.card F:ℝ)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) P.2.2.natDegree_pos
  unfold badProbability
  constructor
  · exact div_pos (by split <;> norm_num) hpos
  · apply (div_lt_iff₀ hpos).2
    split <;> norm_num <;> linarith

theorem anchoredPairMass_pos (hq : 3 ≤ Fintype.card F) (j : ℕ) (h : F[X]) :
    0 < anchoredPairMass F j h := by
  unfold anchoredPairMass
  have hmem : ∅ ∈ eligibleSubsets (F:=F) j (∅ : Finset F[X]) :=
    mem_eligibleSubsets.2 ⟨empty_subset _, by simp⟩
  have hnn (R : Finset (MonicPrime F)) : 0 ≤
      ∏ P ∈ R, badProbability h P.val / (1 - badProbability h P.val) :=
    prod_nonneg fun P _ => (div_pos (badProbability_pos_lt_one F hq h P).1
      (sub_pos.2 (badProbability_pos_lt_one F hq h P).2)).le
  have hb := single_le_sum (f := fun R : Finset (MonicPrime F) =>
    ∏ P ∈ R, badProbability h P.val / (1 - badProbability h P.val)) (fun R _=>hnn R) hmem
  simp only [prod_empty] at hb
  exact zero_lt_one.trans_le hb

theorem anchored_box_card (n : ℕ) (slope : Fˣ) (h E J : F[X])
    (hE : E.Monic) (hJ : J.Monic) (hc : IsCoprime E J)
    (hn : (E*J).natDegree ≤ n) :
    Nat.card (AnchoredBox F n slope h E J) =
      (Fintype.card F)^(n-(E*J).natDegree) := by
  obtain ⟨r, hr⟩ := crt_marked_affine slope h E J hc
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun x : M F n => hr x.val))]
  exact card_monic_congr n _ _ (hE.mul hJ) hn

set_option maxHeartbeats 700000 in
/-- A genuine fixed-shift marked progression, using equality of the
small-prime moments inside it, has this two-sided optimal upper
bound. No distribution across different shifts is used. -/
theorem anchored_two_sided_upper (hq : 3 ≤ Fintype.card F)
    (n j : ℕ) (slope : Fˣ) (h E J : F[X])
    (hE : E.Monic) (hJ : J.Monic) (hc : IsCoprime E J)
    (hn : (E*J).natDegree + 2*j ≤ n)
    (hoff : ∀ P : MonicPrime F, P.val.natDegree ≤ j → IsCoprime (E*J) P.val)
    (Q : AnchoredBox F n slope h E J → Prop)
    (hQ : ∀ x, Q x → ∀ P : MonicPrime F, P.val.natDegree ≤ j →
      ¬ badEvent F P x) :
    (Nat.card {x : AnchoredBox F n slope h E J // Q x} : ℝ) ≤
      (Fintype.card F : ℝ)^(n-(E*J).natDegree) / anchoredPairMass F j h := by
  classical
  let W := AnchoredBox F n slope h E J
  let _ : Fintype W := Fintype.ofFinite _
  let T := eligibleSubsets j (∅ : Finset F[X])
  let e (P : MonicPrime F) (x : W) : ℝ := if badEvent F P x then 1 else 0
  let p (P : MonicPrime F) : ℝ := badProbability h P.val
  let C := (Fintype.card F : ℝ)^(n-(E*J).natDegree)
  have hC : 0 < C := by dsimp [C]; positivity
  have hcard : (Fintype.card W : ℝ) = C := by
    rw [← Nat.card_eq_fintype_card, show Nat.card W = _ from
      anchored_box_card F n slope h E J hE hJ hc (by omega), Nat.cast_pow]
  have hT : ∅ ∈ T := mem_eligibleSubsets.2 ⟨empty_subset _, by simp⟩
  have hOn (R : Finset (MonicPrime F)) (hR : R ∈ T)
      (P : MonicPrime F) (hP : P ∈ R) (x : W) (hx : Q x) : e P x = 0 := by
    exact ite_eq_right (hQ x hx P ((mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hR).1 hP)).1))
  have hHits (R : Finset (MonicPrime F)) (hR : R ∈ T)
      (S : Finset (MonicPrime F)) (hS : S ∈ T)
      (U : Finset (MonicPrime F)) (hU : U ⊆ R∪S) :
      (𝔼 x : W, ∏ P ∈ U, e P x) = ∏ P ∈ U, p P := by
    have hdeg : ∑ P ∈ U, P.val.natDegree ≤ 2*j := by
      have h₁ := (mem_eligibleSubsets.1 hR).2
      have h₂ := (mem_eligibleSubsets.1 hS).2
      have h₃ := (sum_union_inter (s₁ := R) (s₂ := S)
        (f := fun P : MonicPrime F => P.val.natDegree))
      have h₄ : ∑ P ∈ U, P.val.natDegree ≤ ∑ P ∈ R∪S, P.val.natDegree :=
        sum_le_sum_of_subset hU
      omega
    have hpm (P : MonicPrime F) (_ : P∈U) : P.val.Monic := P.2.1
    have hh (P : MonicPrime F) (hP : P∈U) : IsCoprime (E*J) P.val := by
      apply hoff
      have he : P ∈ eligiblePrimes j (∅ : Finset F[X]) :=
        (mem_union.1 (hU hP)).elim (fun hp=>(mem_eligibleSubsets.1 hR).1 hp)
          (fun hp=>(mem_eligibleSubsets.1 hS).1 hp)
      exact (mem_eligiblePrimes.1 he).1
    have hdeg' : (E*J*∏ P ∈ U,P.val).natDegree ≤ n := by
      rw [(hE.mul hJ).natDegree_mul (monic_prod_of_monic U _ hpm),
        natDegree_prod_of_monic U _ hpm]
      omega
    have hcnt :
        (Nat.card {x : W // ∀ P∈U, badEvent F P x} : ℝ) =
          C * ∏ P∈U,p P := by
      let e₁ : {x : W // ∀ P∈U, badEvent F P x} ≃
          {x : M F n // (E ∣ x.val) ∧ (J ∣ affine F slope h x.val) ∧
            ∀ P∈U,P.val∣x.val ∨ P.val∣affine F slope h x.val} :=
        { toFun := fun x => ⟨x.val.val,x.val.2.1,x.val.2.2,x.2⟩
          invFun := fun x => ⟨⟨x.val,x.2.1,x.2.2.1⟩,x.2.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e₁]
      exact card_marked_bad_intersection_real n U (fun P=>P.val) slope h E J hE hJ hc
        hpm hh (fun _ _ _ _ hne=>monicPrime_coprime_of_ne hne) hdeg'
    have hb (x : W) : (∏ P∈U,e P x) = if ∀ P∈U,badEvent F P x then 1 else 0 := by
      by_cases hx : ∀ P∈U,badEvent F P x
      · rw [ite_eq_left hx]
        exact prod_eq_one fun P hP=>ite_eq_left (hx P hP)
      · rw [ite_eq_right hx]
        push Not at hx
        obtain ⟨P,hP,hP'⟩ := hx
        exact prod_eq_zero hP (ite_eq_right hP')
    calc
      _ = 𝔼 x : W, if ∀ P∈U,badEvent F P x then (1:ℝ) else 0 :=
        expect_congr rfl (fun x _=>hb x)
      _ = _ := by
        rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, ← Fintype.card_subtype,
          ← Nat.card_eq_fintype_card, hcnt, Finset.card_univ, hcard]
        field_simp
  have hu := centered_prime_expect_le T e p Q hT
    (fun P=>(badProbability_pos_lt_one F hq h P).1)
    (fun P=>(badProbability_pos_lt_one F hq h P).2)
    (fun P x=>by by_cases hx : badEvent F P x <;> simp [e,hx]) hOn hHits
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, Finset.card_univ, hcard] at hu
  change (Nat.card {x : W // Q x} : ℝ) / C ≤ 1 / anchoredPairMass F j h at hu
  have hb := (div_le_iff₀ hC).1 hu
  change (Nat.card {x : W // Q x} : ℝ) ≤ C / anchoredPairMass F j h
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hb


/-- The actual short primes on the two sides, not a surrogate
assigned from degrees. -/
abbrev ShortAnchors (k : ℕ) := PrimeSlot F (e k) × PrimeSlot F (d k)

def inputAnchors (k : ℕ) (z : Inputs F k) : ShortAnchors F k :=
  (z.1.1,z.2.1)

private theorem primeSlot_spec {a : ℕ} (p : PrimeSlot F a) :
    p.val.Monic ∧ p.val.natDegree=a ∧ Irreducible p.val :=
  mem_primesAtDegree_iff.1 p.2

private theorem small_no_divide_slot {a : ℕ} (Q : PrimeSlot F a)
    (P : MonicPrime F) (hP : P.val.natDegree<a) : ¬ P.val∣Q.val := by
  intro hd
  have hq := primeSlot_spec F Q
  have he := eq_of_monic_of_associated P.2.1 hq.1
    ((P.2.2.dvd_irreducible_iff_associated hq.2.2).1 hd)
  exact hP.ne (congrArg natDegree he |>.trans hq.2.1)

private theorem affine_input_eq (k : ℕ) (hk : 0<k) (h : V F (N k)) (z : Inputs F k)
    (hz : inputShift F k hk z=h) :
    affine F 1 h.val (Xpoly F k z)=Ypoly F k z := by
  have hh : Ypoly F k z-Xpoly F k z=h.val :=
    congrArg (fun a : V F (N k)=>a.val) hz
  change C (1:F)*Xpoly F k z+h.val=Ypoly F k z
  rw [C_1,one_mul]
  linear_combination -hh

set_option maxHeartbeats 450000 in
/-- Each fibre over the genuine two short prime marks injects into
the sifted progression at this prescribed h. The cofactors are not
treated as independent. -/
theorem interior_short_anchor_fibre_upper
    (hq : 3 ≤ Fintype.card F) (k j : ℕ) (hk : 0<k) (hj : 2*j ≤ 11*k)
    (h : V F (N k)) (H : ShortAnchors F k) :
    (((interiorInputFibre F k hk h).filter (fun z=>inputAnchors F k z=H)).card : ℝ) ≤
      (Fintype.card F : ℝ)^(11*k) / anchoredPairMass F j h.val := by
  classical
  let E := H.1.val
  let J := H.2.val
  let W := AnchoredBox F (N k) 1 h.val E J
  let S := (interiorInputFibre F k hk h).filter (fun z=>inputAnchors F k z=H)
  let Q (x : W) := ∀ P : MonicPrime F, P.val.natDegree≤j → ¬ badEvent F P x
  have hE : E.Monic ∧ E.natDegree=e k ∧ Irreducible E := primeSlot_spec F H.1
  have hJ : J.Monic ∧ J.natDegree=d k ∧ Irreducible J := primeSlot_spec F H.2
  have hc : IsCoprime E J := by
    apply hE.2.2.coprime_iff_not_dvd.2
    intro hd
    have he := eq_of_monic_of_associated hE.1 hJ.1 ((hE.2.2.dvd_irreducible_iff_associated hJ.2.2).1 hd)
    have he' := hE.2.1.symm.trans ((congrArg natDegree he).trans hJ.2.1)
    dsimp [e,d] at he'
    omega
  have hlen : (E*J).natDegree=e k+d k := by rw [hE.1.natDegree_mul hJ.1,hE.2.1,hJ.2.1]
  have hdeg : (E*J).natDegree+2*j≤N k := by rw [hlen]; dsimp [N,e,d]; omega
  have hoff (P : MonicPrime F) (hP : P.val.natDegree≤j) : IsCoprime (E*J) P.val := by
    rw [isCoprime_comm,P.2.2.coprime_iff_not_dvd]
    intro hd
    rcases P.2.2.prime.dvd_mul.1 hd with hd | hd
    · exact small_no_divide_slot F H.1 P (by dsimp [e]; omega) hd
    · exact small_no_divide_slot F H.2 P (by dsimp [d]; omega) hd
  have hs (z : ↥S) : inputShift F k hk z.val=h :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 z.2).1).2
  have hh (z : ↥S) : inputAnchors F k z.val=H := (Finset.mem_filter.1 z.2).2
  have hEl (z : ↥S) : z.val.1.1.val=E :=
    congrArg (fun a : ShortAnchors F k=>a.1.val) (hh z)
  have hJr (z : ↥S) : z.val.2.1.val=J :=
    congrArg (fun a : ShortAnchors F k=>a.2.val) (hh z)
  let f (z : ↥S) : {x : W // Q x} :=
    ⟨⟨⟨Xpoly F k z.val,(input_X_rough F k 0 hk (by dsimp [d]; omega) z.val).1⟩,
      by change E∣z.val.1.1.val*z.val.1.2.val; rw [← hEl z]; exact dvd_mul_right _ _,
      by change J∣affine F 1 h.val (Xpoly F k z.val)
         rw [affine_input_eq F k hk h z.val (hs z),Ypoly,← hJr z]
         exact dvd_mul_right _ _⟩, by
      intro P hP hp
      change P.val∣Xpoly F k z.val ∨ P.val∣affine F 1 h.val (Xpoly F k z.val) at hp
      rw [affine_input_eq F k hk h z.val (hs z),Xpoly,Ypoly] at hp
      rcases hp with hl | hr
      · rcases P.2.2.prime.dvd_mul.1 hl with hd | hd
        · exact small_no_divide_slot F z.val.1.1 P (by dsimp [e]; omega) hd
        · exact small_no_divide_slot F z.val.1.2 P (by dsimp [eC]; omega) hd
      · rcases P.2.2.prime.dvd_mul.1 hr with hd | hd
        · exact small_no_divide_slot F z.val.2.1 P (by dsimp [d]; omega) hd
        · exact small_no_divide_slot F z.val.2.2 P (by dsimp [dC]; omega) hd⟩
  have hf : Function.Injective f := by
    intro z z' he
    have hX : Xpoly F k z.val=Xpoly F k z'.val :=
      congrArg (fun x : {x : W // Q x}=>x.val.val.val) he
    have hY : Ypoly F k z.val=Ypoly F k z'.val := by
      rw [← affine_input_eq F k hk h z.val (hs z), ← affine_input_eq F k hk h z'.val (hs z'),hX]
    unfold Xpoly at hX
    unfold Ypoly at hY
    rw [hEl z,hEl z'] at hX
    rw [hJr z,hJr z'] at hY
    exact Subtype.ext (Prod.ext
      (Prod.ext (Subtype.ext ((hEl z).trans (hEl z').symm))
        (Subtype.ext (mul_left_cancel₀ hE.1.ne_zero hX)))
      (Prod.ext (Subtype.ext ((hJr z).trans (hJr z').symm))
        (Subtype.ext (mul_left_cancel₀ hJ.1.ne_zero hY))))
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  have hu := anchored_two_sided_upper F hq (N k) j 1 h.val E J hE.1 hJ.1 hc hdeg hoff Q
    (fun x hx P hP=>hx P hP)
  have he : N k-(E*J).natDegree=11*k := by rw [hlen]; dsimp [N,e,d]; omega
  rw [he] at hu
  exact (show (S.card:ℝ)≤(Nat.card {x : W // Q x}:ℝ) by exact_mod_cast hcard).trans hu

private theorem primeSlot_card_mul_le (a : ℕ) (ha : 0<a) :
    Fintype.card (PrimeSlot F a)*a ≤ (Fintype.card F)^a := by
  rw [Fintype.card_coe]
  exact prime_family_card_mul_degree_le a ha _ (fun p hp => by
    obtain ⟨hm,hd,hi⟩ := mem_primesAtDegree_iff.1 hp
    exact ⟨⟨hm,hd⟩,hi⟩)

set_option maxHeartbeats 450000 in
/-- Pointwise at every prescribed h: sum the literal short-anchor
fibres, with no averaging in h. The denominator is from both
primality requirements and the two exact prime counts. -/
theorem interior_shift_fibre_upper (hq : 3 ≤ Fintype.card F)
    (k j : ℕ) (hk : 0<k) (hj : 2*j≤11*k) (h : V F (N k)) :
    ((interiorInputFibre F k hk h).card : ℝ) ≤
      (Fintype.card F : ℝ)^(N k) / ((e k:ℝ)*(d k:ℝ)*anchoredPairMass F j h.val) := by
  classical
  let S := interiorInputFibre F k hk h
  let q := (Fintype.card F : ℝ)
  let G := anchoredPairMass F j h.val
  have hG : 0<G := anchoredPairMass_pos F hq j h.val
  have he : (0:ℝ)<e k := by have := hk; dsimp [e]; positivity
  have hd : (0:ℝ)<d k := by have := hk; dsimp [d]; positivity
  have hp (a : ℕ) (ha : 0<a) :
      (Fintype.card (PrimeSlot F a) : ℝ) ≤ q^a/(a:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast ha)).2
    dsimp only [q]
    exact_mod_cast primeSlot_card_mul_le F a ha
  have hanchors : (Fintype.card (ShortAnchors F k) : ℝ) ≤ (q^(e k)/(e k:ℝ))*(q^(d k)/(d k:ℝ)) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul (hp _ (by exact_mod_cast he)) (hp _ (by exact_mod_cast hd)) (by positivity)
      (by positivity)
  have heq : S.card=∑ H : ShortAnchors F k,(S.filter (fun z=>inputAnchors F k z=H)).card :=
    card_eq_sum_card_fiberwise (f:=inputAnchors F k) (fun _ _=>mem_univ _)
  calc
    _ = ∑ H : ShortAnchors F k, ((S.filter (fun z=>inputAnchors F k z=H)).card:ℝ) := by
      change (S.card:ℝ)=_
      rw [heq,Nat.cast_sum]
    _ ≤ ∑ _H : ShortAnchors F k,q^(11*k)/G :=
      sum_le_sum (fun H _=>interior_short_anchor_fibre_upper F hq k j hk hj h H)
    _ = (Fintype.card (ShortAnchors F k):ℝ)*(q^(11*k)/G) := by simp [nsmul_eq_mul]
    _ ≤ ((q^(e k)/(e k:ℝ))*(q^(d k)/(d k:ℝ)))*(q^(11*k)/G) :=
      mul_le_mul_of_nonneg_right hanchors (by positivity)
    _ = _ := by
      have hexp : e k+d k+11*k=N k := by dsimp [N,e,d]; omega
      change _ = q^(N k)/((e k:ℝ)*(d k:ℝ)*G)
      rw [←hexp,pow_add,pow_add]
      field_simp

/-- Genuine one-copy signed source sum on the four-prime block.
The two original Moebius signs have product +1 on this subfamily. -/
theorem interior_signed_one_copy_upper (hq : 3 ≤ Fintype.card F)
    (k j : ℕ) (hk : 0<k) (hj : 2*j≤11*k) (h : V F (N k)) :
    (∑ z∈interiorInputFibre F k hk h,
      familyDegreeMark F (N k) (e k) (Xpoly F k z)*
        familyDegreeMark F (N k) (d k) (Ypoly F k z)) ≤
      (19/125 : ℝ)*(Fintype.card F : ℝ)^(N k) /
        ((e k:ℝ)*(d k:ℝ)*anchoredPairMass F j h.val) := by
  simp only [interior_original_marks_joint_sign F k hk, sum_const, nsmul_eq_mul]
  rw [mul_comm ((interiorInputFibre F k hk h).card:ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (interior_shift_fibre_upper F hq k j hk hj h) (by norm_num)

/-- The corresponding fixed-h aggregate signed coprime covariance
bound, with the original squared mark weight. This is a restricted
positive block, not a bound for the remaining full signed strip. -/
theorem interior_signed_covariance_upper (hq : 3 ≤ Fintype.card F)
    (k j y : ℕ) (hk : 0<k) (hy : y<d k) (hj : 2*j≤11*k) (h : V F (N k)) :
    (∑ z∈PencilMoment.coprimeAtShift F (N k) (d k) (d k) y 1
        (selectedInteriorRows F k y hk hy) (selectedInteriorRows F k y hk hy) h.val,
        interiorRowMark F k y z.1*interiorRowMark F k y z.2) ≤
      ((19/125 : ℝ)*(Fintype.card F : ℝ)^(N k) /
        ((e k:ℝ)*(d k:ℝ)*anchoredPairMass F j h.val))^2 := by
  rw [← actual_interior_aggregate_equals_signed_sum F k y hk hy h]
  let S := interiorInputFibre F k hk h
  have hC : (interiorDistinctRightPairs F k hk h).card≤S.card^2 := by
    rw [pow_two,← Finset.card_product]
    exact Finset.card_filter_le _ _
  calc
    _ ≤ (19/125 : ℝ)^2 * (S.card:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hC) (by positivity)
    _ ≤ _ := by
      rw [mul_div_assoc, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (interior_shift_fibre_upper F hq k j hk hj h) _) (by positivity)


end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorAnchoredSieve
