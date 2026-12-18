module

public import OddTwin.Core.CartierFactoredAnchors
public import OddTwin.Core.DoubleEmptyUnsharedPrime
import Mathlib.Tactic

/-!
# Deterministic families of smooth products in disjoint prime slots

The only counts here are exact finite products and sums. The prime
slots are disjoint by degree; a residual monic factor is strictly
shorter than any slot. No distribution of these products within a
Cartier or logarithmic-derivative fibre is assumed or inferred.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.DoubleEmptyUnsharedPrime (primesAtDegree mem_primesAtDegree_iff
  prime_count_ge_half_power excluded_prime_count_mul_lower_degree_le)
open OddTwin.GlobalDerivativeJets (primeFactorSet mem_primeFactorSet_iff prod_primeFactorSet
  isCoprime_of_distinct_monic_irreducibles)

noncomputable section

namespace OddTwin.CartierSmoothPrimeSlots

section Slots

variable {F : Type*} [Field F] [Fintype F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eligible monic degree-a primes avoiding the fixed product of
denominators and short congruence moduli. -/
def usablePrimes (B : F[X]) (a : ℕ) : Finset F[X] :=
  (primesAtDegree a).filter (fun P => ¬P ∣ B)

theorem mem_usablePrimes_iff {B P : F[X]} {a : ℕ} :
    P ∈ usablePrimes B a ↔ P.Monic ∧ Irreducible P ∧ P.natDegree=a ∧ ¬P ∣ B := by
  rw [usablePrimes, Finset.mem_filter, mem_primesAtDegree_iff]
  tauto

/-- Exact accounting for the degrees of excluded primes in a slot;
when the excluded polynomial has small degree relative to q^a,
one retains at least q^a/(4a) eligible primes. -/
theorem card_usablePrimes_mul_degree_lower {B : F[X]} (hB : B ≠ 0) {a : ℕ}
    (ha : 3 ≤ a) (hsize : 4*B.natDegree ≤ (Fintype.card F)^a) :
    (Fintype.card F)^a ≤ 4*((usablePrimes B a).card*a) := by
  have hp := prime_count_ge_half_power (F := F) ha
  have he := excluded_prime_count_mul_lower_degree_le (primesAtDegree (F := F) a) hB
    (L := a) fun _ h => by
      have h' := mem_primesAtDegree_iff.mp h
      exact ⟨h'.1,h'.2.2,h'.2.1.ge⟩
  have hc := Finset.card_filter_add_card_filter_not (s := primesAtDegree (F := F) a) (fun P => P ∣ B)
  change ((primesAtDegree (F := F) a).filter fun P => P ∣ B).card+
    (usablePrimes B a).card = (primesAtDegree (F := F) a).card at hc
  rw [← hc, Nat.add_mul] at hp
  omega

/-- Select one degree per slot and set the residual degree by
subtraction from the exact desired total. -/
abbrev DegreeAllocation (D : ι → Finset ℕ) (R : Finset ℕ) (L : ℕ) :=
  {a : (i : ι) → ↥(D i) // (∑ i, (a i).val) ≤ L ∧ L-(∑ i, (a i).val) ∈ R}

def residualDegree {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (a : DegreeAllocation D R L) : ℕ := L-(∑ i, (a.val i).val)

abbrev SlotPrimeChoice (B : F[X]) {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (a : DegreeAllocation D R L) := (i : ι) → ↥(usablePrimes B (a.val i).val)

/-- A fixed admissible allocation, one eligible monic prime per slot,
and an arbitrary monic residual of the designated degree. -/
abbrev FactoredTemplate (B : F[X]) (D : ι → Finset ℕ) (R : Finset ℕ) (L : ℕ) :=
  Σ a : DegreeAllocation D R L, SlotPrimeChoice B a × M F (residualDegree a)

def primePart {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (T : FactoredTemplate B D R L) : F[X] := ∏ i : ι, (T.2.1 i).val

def factoredValue {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (T : FactoredTemplate B D R L) : F[X] := primePart T*T.2.2.val

omit [DecidableEq ι] in
private theorem slot_spec {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (T : FactoredTemplate B D R L) (i : ι) :
    (T.2.1 i).val.Monic ∧ Irreducible (T.2.1 i).val ∧
      (T.2.1 i).val.natDegree = (T.1.val i).val ∧ ¬(T.2.1 i).val ∣ B :=
  mem_usablePrimes_iff.mp (T.2.1 i).property

omit [DecidableEq ι] in
/-- The prime part is monic and has the exact slot degree sum. -/
theorem primePart_monic_natDegree {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (T : FactoredTemplate B D R L) :
    (primePart T).Monic ∧ (primePart T).natDegree = ∑ i, (T.1.val i).val := by
  unfold primePart
  exact ⟨monic_prod_of_monic _ _ fun i _ => (slot_spec T i).1,
    (natDegree_prod_of_monic _ _ fun i _ => (slot_spec T i).1).trans
      (Finset.sum_congr rfl fun i _ => (slot_spec T i).2.2.1)⟩

omit [DecidableEq ι] in
/-- Every factored value is monic of precisely the desired degree. -/
theorem factoredValue_mem_monic {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (T : FactoredTemplate B D R L) : factoredValue T ∈ M F L := by
  have h := primePart_monic_natDegree T
  refine ⟨h.1.mul T.2.2.property.1, ?_⟩
  rw [factoredValue, h.1.natDegree_mul T.2.2.property.1, h.2, T.2.2.property.2,
    residualDegree, Nat.add_sub_of_le T.1.property.1]

omit [Fintype F] [Fintype ι] in
private theorem prime_dvd_finset_product {P : F[X]} (hP : Irreducible P)
    (S : Finset ι) (f : ι → F[X]) (h : P ∣ ∏ i ∈ S, f i) :
    ∃ i ∈ S, P ∣ f i := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact (hP.not_isUnit (isUnit_of_dvd_one h)).elim
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi] at h
    rcases hP.prime.dvd_mul.mp h with h' | h'
    · exact ⟨i, Finset.mem_insert_self _ _, h'⟩
    · obtain ⟨j,hj,hdiv⟩ := ih h'
      exact ⟨j, Finset.mem_insert_of_mem hj, hdiv⟩

/-- The factored family has unique descriptions: distinct degree slots
identify their primes, and the residual has too small a degree to absorb
a slot prime. -/
theorem factoredValue_injective {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ a ∈ D i, r < a) :
    Function.Injective (factoredValue (B := B) (D := D) (R := R) (L := L)) := by
  intro U V hUV
  have he (i : ι) : (U.2.1 i).val = (V.2.1 i).val := by
    have hdiv : (U.2.1 i).val ∣ primePart U := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hVl : (U.2.1 i).val ∣ factoredValue V := hUV ▸ dvd_mul_of_dvd_left hdiv _
    rcases (slot_spec U i).2.1.prime.dvd_mul.mp hVl with hpart | hres
    · obtain ⟨j,_,hj⟩ := prime_dvd_finset_product (slot_spec U i).2.1
        (Finset.univ : Finset ι) (fun j => (V.2.1 j).val) hpart
      have heq := eq_of_monic_of_associated (slot_spec U i).1 (slot_spec V j).1
        ((slot_spec U i).2.1.associated_of_dvd (slot_spec V j).2.1 hj)
      have hd := congrArg natDegree heq
      rw [(slot_spec U i).2.2.1, (slot_spec V j).2.2.1] at hd
      have hij : i = j := by
        by_contra! hne
        exact Finset.disjoint_left.mp (hD hne) (U.1.val i).property
          (hd.symm ▸ (V.1.val j).property)
      subst j
      exact heq
    · have hlow := hR _ V.1.property.2 i _ (U.1.val i).property
      have hhi := natDegree_le_of_dvd hres V.2.2.property.1.ne_zero
      rw [(slot_spec U i).2.2.1, V.2.2.property.2] at hhi
      exact (not_lt_of_ge hhi hlow).elim
  have hr : U.2.2.val = V.2.2.val := by
    have hx : primePart U = primePart V := Finset.prod_congr rfl (fun i _ => he i)
    change primePart U*U.2.2.val = primePart V*V.2.2.val at hUV
    rw [← hx] at hUV
    exact mul_left_cancel₀ (primePart_monic_natDegree U).1.ne_zero hUV
  rcases U with ⟨a,u,r⟩
  rcases V with ⟨b,v,s⟩
  have hab : a = b := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    have hx := congrArg natDegree (he i)
    change (u i).val.natDegree = (v i).val.natDegree at hx
    simpa only [(mem_usablePrimes_iff.mp (u i).property).2.2.1,
      (mem_usablePrimes_iff.mp (v i).property).2.2.1] using hx
  subst b
  have huv : u = v := by
    funext i
    exact Subtype.ext (he i)
  have hrs : r = s := Subtype.ext hr
  rw [huv, hrs]

/-- The actual finite image of the disjoint-slot construction. -/
def factoredFamily (B : F[X]) (D : ι → Finset ℕ) (R : Finset ℕ) (L : ℕ) : Finset F[X] :=
  (Finset.univ : Finset (FactoredTemplate B D R L)).image factoredValue

/-- Exact cardinality from the actual prime counts at the selected
degrees, summed over exact-length allocations. This does not invoke
independence or equidistribution in any anchored residue class. -/
theorem card_factoredFamily (B : F[X]) (D : ι → Finset ℕ) (R : Finset ℕ) (L : ℕ)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ a ∈ D i, r < a) :
    (factoredFamily B D R L).card =
      ∑ a : DegreeAllocation D R L, (∏ i, (usablePrimes B (a.val i).val).card) *
        (Fintype.card F)^(residualDegree a) := by
  rw [factoredFamily, Finset.card_image_of_injective _ (factoredValue_injective hD hR), Finset.card_univ,
    Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, card_M]

omit [DecidableEq ι] in
/-- The no-repeat first family is squarefree and coprime to the
fixed excluded divisor B. -/
theorem primePart_squarefree_coprime {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (T : FactoredTemplate B D R L) (hD : Pairwise fun i j => Disjoint (D i) (D j)) :
    Squarefree (primePart T) ∧ IsCoprime (primePart T) B := by
  constructor
  · unfold primePart
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_)
      (fun i _ => (slot_spec T i).2.1.squarefree)
    apply isRelPrime_iff_isCoprime.mpr
    apply isCoprime_of_distinct_monic_irreducibles (slot_spec T i).1 (slot_spec T i).2.1
      (slot_spec T j).1 (slot_spec T j).2.1
    intro h
    have hd := congrArg natDegree h
    rw [(slot_spec T i).2.2.1, (slot_spec T j).2.2.1] at hd
    exact Finset.disjoint_left.mp (hD hij) (T.1.val i).property (hd.symm ▸ (T.1.val j).property)
  · unfold primePart
    exact IsCoprime.prod_left fun i _ => (slot_spec T i).2.1.coprime_iff_not_dvd.mpr (slot_spec T i).2.2.2

/-- Every prime factor of the factored template is bounded by the
slot and residual cutoffs. This uses actual irreducible divisibility
in the constructed polynomial, not a model for random factorizations. -/
theorem factoredValue_smooth {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L θ : ℕ}
    (T : FactoredTemplate B D R L) (hD : ∀ i, ∀ a ∈ D i, a ≤ θ) (hR : ∀ r ∈ R, r ≤ θ)
    {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (hp : P ∣ factoredValue T) :
    P.natDegree ≤ θ := by
  rcases hP.prime.dvd_mul.mp hp with hpart | hres
  · obtain ⟨i,_,hi⟩ := prime_dvd_finset_product hP (Finset.univ : Finset ι) (fun i => (T.2.1 i).val) hpart
    have he := eq_of_monic_of_associated hPm (slot_spec T i).1
      (hP.associated_of_dvd (slot_spec T i).2.1 hi)
    rw [he, (slot_spec T i).2.2.1]
    exact hD i _ (T.1.val i).property
  · have hh := natDegree_le_of_dvd hres T.2.2.property.1.ne_zero
    rw [T.2.2.property.2] at hh
    exact hh.trans (hR _ T.1.property.2)


/-- A quantitative lower bound for the complete factored family.
It counts actual polynomials: a slot of degree a contributes at
least q^a/(4a), and the residual contributes exactly q^r. -/
theorem factoredFamily_scaled_lower {B : F[X]} (hB : B ≠ 0)
    (D : ι → Finset ℕ) (R : Finset ℕ) (L U : ℕ)
    (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : ∀ r ∈ R, ∀ i, ∀ a ∈ D i, r < a)
    (hdegrees : ∀ i, ∀ a ∈ D i, 3 ≤ a ∧ a ≤ U ∧ 4*B.natDegree ≤ (Fintype.card F)^a) :
    Nat.card (DegreeAllocation D R L)*(Fintype.card F)^L ≤
      (factoredFamily B D R L).card*(4*U)^(Fintype.card ι) := by
  let q := Fintype.card F
  let A := DegreeAllocation D R L
  let v (a : A) (i : ι) := (usablePrimes B (a.val i).val).card
  have hh (a : A) (i : ι) : q^(a.val i).val ≤ v a i*(4*U) := by
    obtain ⟨h₁,h₂,h₃⟩ := hdegrees i _ (a.val i).property
    calc
      _ ≤ 4*(v a i*(a.val i).val) := card_usablePrimes_mul_degree_lower hB h₁ h₃
      _ = v a i*(4*(a.val i).val) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)
  have hp (a : A) : q^(∑ i, (a.val i).val) ≤
      (∏ i, v a i)*(4*U)^(Fintype.card ι) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.card_univ (α := ι), ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => hh a i
  have ha (a : A) : q^L ≤ ((∏ i, v a i)*q^(residualDegree a))*(4*U)^(Fintype.card ι) := by
    have hL : q^L = q^(∑ i, (a.val i).val)*q^(residualDegree a) := by
      rw [← pow_add, residualDegree, Nat.add_sub_of_le a.property.1]
    rw [hL]
    exact (Nat.mul_le_mul_right _ (hp a)).trans (le_of_eq (by ac_rfl))
  rw [card_factoredFamily B D R L hD hR, Nat.card_eq_fintype_card]
  have hsum : Fintype.card A*q^L = ∑ _ : A, q^L := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  change Fintype.card A*q^L ≤ (∑ a : A, (∏ i, v a i)*q^(residualDegree a))*(4*U)^(Fintype.card ι)
  rw [hsum, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => ha a

omit [DecidableEq ι] in
/-- Coprimality of a full template is reduced exactly to its arbitrary
residual factor. The prime slots were already selected off the fixed
excluded divisor. -/
theorem factoredValue_coprime_iff_residual {B : F[X]} {D : ι → Finset ℕ} {R : Finset ℕ} {L : ℕ}
    (T : FactoredTemplate B D R L) (hD : Pairwise fun i j => Disjoint (D i) (D j)) :
    IsCoprime (factoredValue T) B ↔ IsCoprime T.2.2.val B := by
  rw [factoredValue, IsCoprime.mul_left_iff, and_iff_right (primePart_squarefree_coprime T hD).2]

end Slots


section Allocations

/-- If all independent length choices leave an allowed residual
length, then the full rectangular degree allocation count is exact. -/
theorem card_degreeAllocation_of_all_fit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → Finset ℕ) (R : Finset ℕ) (L : ℕ)
    (h : ∀ a : (i : ι) → ↥(D i), (∑ i, (a i).val) ≤ L ∧ L-(∑ i, (a i).val) ∈ R) :
    Nat.card (DegreeAllocation D R L) = ∏ i, (D i).card := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_eq_fintype_card]
  simp only [Fintype.card_pi, Fintype.card_coe]

/-- To prescribe the total degree of the first squarefree factor,
choose independent lengths in all but the last slot, and fill the last
by subtraction. This gives at least the rectangular allocation count
when the last-slot interval covers the determined lengths. -/
theorem card_degreeAllocation_ge_last_slot {k L : ℕ} (D : Fin (k+1) → Finset ℕ)
    (hfit : ∀ a : (i : Fin k) → ↥(D i.castSucc),
      (∑ i, (a i).val) ≤ L ∧ L-(∑ i, (a i).val) ∈ D (Fin.last k)) :
    (∏ i : Fin k, (D i.castSucc).card) ≤ Nat.card (DegreeAllocation D ({0} : Finset ℕ) L) := by
  let e (a : (i : Fin k) → ↥(D i.castSucc)) : DegreeAllocation D ({0} : Finset ℕ) L := by
    let j : ↥(D (Fin.last k)) := ⟨L-(∑ i, (a i).val),(hfit a).2⟩
    let b : (i : Fin (k+1)) → ↥(D i) := Fin.snoc a j
    have hs : (∑ i, (b i).val) = L := by
      rw [Fin.sum_univ_castSucc]
      simp only [b, Fin.snoc_castSucc, Fin.snoc_last, j, Nat.add_sub_of_le (hfit a).1]
    exact ⟨b, by rw [hs, Nat.sub_self]; exact ⟨le_rfl, Finset.mem_singleton_self _⟩⟩
  have hi : Function.Injective e := by
    intro a b hab
    funext i
    have hh := congrArg (fun t : DegreeAllocation D ({0} : Finset ℕ) L => t.val i.castSucc) hab
    simpa only [e, Fin.snoc_castSucc] using hh
  have hc := Nat.card_le_card_of_injective e hi
  simpa only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_coe] using hc

end Allocations

section Multiplicity

variable {F : Type*} [Field F]

/-- The distinct normalized possible primes of the large-degree
first factor of a fixed product. -/
def largePrimeFactors (K : F[X]) (L : ℕ) : Finset F[X] :=
  (primeFactorSet K).filter (fun P => L ≤ P.natDegree)

theorem card_largePrimeFactors_mul (K : F[X]) (hK : K ≠ 0) (L : ℕ) :
    (largePrimeFactors K L).card*L ≤ K.natDegree := by
  have hs (π : F[X]) (h : π ∈ largePrimeFactors K L) :=
    (mem_primeFactorSet_iff hK).mp (Finset.mem_filter.mp h).1
  have hc := excluded_prime_count_mul_lower_degree_le (largePrimeFactors K L) hK (L := L)
    (fun π h => ⟨(hs π h).1,(hs π h).2.1,(Finset.mem_filter.mp h).2⟩)
  rwa [Finset.filter_true_of_mem (fun π h => (hs π h).2.2)] at hc

/-- A squarefree large-prime first factor determines the second
factor of a nonzero product. This type counts factorizations across
all splits of the degree. -/
abbrev LargeSquarefreeSplits (K : F[X]) (L : ℕ) :=
  {z : F[X] × F[X] // z.1.Monic ∧ Squarefree z.1 ∧
    (∀ P ∈ primeFactorSet z.1, L ≤ P.natDegree) ∧ z.1*z.2=K}

/-- The representation multiplicity is bounded uniformly using only
the number of large prime factors of the fixed product. -/
theorem card_largeSquarefreeSplits_le (K : F[X]) (hK : K ≠ 0) (L : ℕ) (hL : 0 < L) :
    Nat.card (LargeSquarefreeSplits K L) ≤ 2^(K.natDegree/L) := by
  classical
  let S := largePrimeFactors K L
  let e (z : LargeSquarefreeSplits K L) : ↥S.powerset :=
    ⟨primeFactorSet z.val.1, by
      apply Finset.mem_powerset.mpr
      intro P hP
      have hp := (mem_primeFactorSet_iff z.property.1.ne_zero).mp hP
      have hf : P ∣ K := z.property.2.2.2 ▸ dvd_mul_of_dvd_left hp.2.2 _
      exact Finset.mem_filter.mpr ⟨(mem_primeFactorSet_iff hK).mpr ⟨hp.1,hp.2.1,hf⟩,
        z.property.2.2.1 P hP⟩⟩
  have hi : Function.Injective e := by
    intro u v he
    have hfactor : primeFactorSet u.val.1 = primeFactorSet v.val.1 := congrArg Subtype.val he
    have hfst : u.val.1 = v.val.1 :=
      (prod_primeFactorSet u.property.1 u.property.2.1).symm.trans
        (hfactor ▸ prod_primeFactorSet v.property.1 v.property.2.1)
    have hmul := u.property.2.2.2.trans v.property.2.2.2.symm
    rw [← hfst] at hmul
    exact Subtype.ext (Prod.ext hfst (mul_left_cancel₀ u.property.1.ne_zero hmul))
  have hc := Nat.card_le_card_of_injective e hi
  rw [Nat.card_eq_finsetCard, Finset.card_powerset] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_div_iff_mul_le hL).mpr (card_largePrimeFactors_mul K hK L)))

end Multiplicity

end OddTwin.CartierSmoothPrimeSlots
