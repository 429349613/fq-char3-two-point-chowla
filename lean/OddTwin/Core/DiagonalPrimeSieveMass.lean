module

public import OddTwin.Core.OrthogonalPrimeSieve
public import OddTwin.Core.SquarefreeMonicCount
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

import Mathlib.Tactic

/-!
# Explicit diagonal sieve mass from exact squarefree counts

The unremoved subset mass is exactly the degree-weighted count of
monic squarefree polynomials through degree j. The loss from any
finite removed set is therefore an explicit product.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.OrthogonalPrimeSieve
open OddTwin.SquarefreeMonicCount

namespace OddTwin.DiagonalPrimeSieveMass

@[expose] public section

variable {F : Type*} [Field F]

noncomputable section

local instance : DecidableEq F := Classical.decEq _

noncomputable def productLabel (R : Finset (MonicPrime F)) : F[X] := ∏ P ∈ R, P.1

theorem productLabel_monic (R : Finset (MonicPrime F)) : (productLabel R).Monic :=
  monic_prod_of_monic _ _ fun P _ => P.2.1

theorem productLabel_natDegree (R : Finset (MonicPrime F)) :
    (productLabel R).natDegree = ∑ P ∈ R, P.1.natDegree :=
  natDegree_prod_of_monic _ _ fun P _ => P.2.1

theorem normalizedFactors_productLabel (R : Finset (MonicPrime F)) :
    normalizedFactors (productLabel R) = R.val.map Subtype.val := by
  classical
  unfold productLabel
  change normalizedFactors (R.val.map Subtype.val).prod = R.val.map Subtype.val
  have hi (p : F[X]) (hp : p ∈ R.val.map Subtype.val) : Irreducible p := by
    obtain ⟨P, _, rfl⟩ := Multiset.mem_map.mp hp
    exact P.2.2
  rw [normalizedFactors_prod_eq _ hi, Multiset.map_map]
  exact Multiset.map_congr rfl (fun P _ => P.2.1.normalize_eq_self)

theorem productLabel_squarefree (R : Finset (MonicPrime F)) : Squarefree (productLabel R) := by
  rw [squarefree_iff_nodup_normalizedFactors (productLabel_monic R).ne_zero, normalizedFactors_productLabel]
  exact R.nodup.map Subtype.val_injective

theorem mem_normalizedFactors_productLabel (R : Finset (MonicPrime F)) (P : MonicPrime F) :
    P.1 ∈ normalizedFactors (productLabel R) ↔ P ∈ R := by
  rw [normalizedFactors_productLabel, Multiset.mem_map]
  exact ⟨fun ⟨Q, hQ, he⟩ => Subtype.ext he ▸ hQ, fun hP => ⟨P,hP,rfl⟩⟩

theorem productLabel_injective : Function.Injective (productLabel (F := F)) := by
  intro R T h
  ext P
  rw [← mem_normalizedFactors_productLabel R P, h, mem_normalizedFactors_productLabel]

noncomputable def labelledFactors (A : F[X]) (hA : A ≠ 0) : Finset (MonicPrime F) := by
  classical
  exact (normalizedFactors A).toFinset.attach.image fun z =>
    let h := (Polynomial.mem_normalizedFactors_iff hA).mp (Multiset.mem_toFinset.mp z.2)
    ⟨z.1, h.2.1, h.1⟩

theorem mem_labelledFactors {A : F[X]} (hA : A ≠ 0) (P : MonicPrime F) :
    P ∈ labelledFactors A hA ↔ P.1 ∈ normalizedFactors A := by
  classical
  constructor
  · intro h
    obtain ⟨z, _, hz⟩ := mem_image.mp h
    have he := congrArg Subtype.val hz
    change z.1 = P.1 at he
    rw [← he]
    exact Multiset.mem_toFinset.mp z.2
  · intro h
    let z : (normalizedFactors A).toFinset := ⟨P.1, Multiset.mem_toFinset.mpr h⟩
    exact mem_image.mpr ⟨z, mem_attach _ _, Subtype.ext rfl⟩

theorem product_labelledFactors {A : F[X]} (hA : A.Monic) (hs : Squarefree A) :
    productLabel (labelledFactors A hA.ne_zero) = A := by
  classical
  let R := labelledFactors A hA.ne_zero
  have hL := productLabel_monic R
  have e :
      normalizedFactors (productLabel R) = normalizedFactors A := by
    apply (Multiset.Nodup.ext ((squarefree_iff_nodup_normalizedFactors hL.ne_zero).mp
      (productLabel_squarefree R)) ((squarefree_iff_nodup_normalizedFactors hA.ne_zero).mp hs)).mpr
    intro p
    constructor
    · intro h
      have hp := (Polynomial.mem_normalizedFactors_iff hL.ne_zero).mp h
      let P : MonicPrime F := ⟨p, hp.2.1, hp.1⟩
      exact (mem_labelledFactors hA.ne_zero P).mp ((mem_normalizedFactors_productLabel R P).mp h)
    · intro h
      have hp := (Polynomial.mem_normalizedFactors_iff hA.ne_zero).mp h
      let P : MonicPrime F := ⟨p, hp.2.1, hp.1⟩
      exact (mem_normalizedFactors_productLabel R P).mpr ((mem_labelledFactors hA.ne_zero P).mpr h)
  have h := congrArg Multiset.prod e
  rw [prod_normalizedFactors_eq hL.ne_zero, prod_normalizedFactors_eq hA.ne_zero,
    hL.normalize_eq_self, hA.normalize_eq_self] at h
  exact h

abbrev SquarefreeUpTo (F : Type*) [Field F] (j : ℕ) :=
  {A : F[X] // A.Monic ∧ Squarefree A ∧ A.natDegree ≤ j}

abbrev SquarefreeEachDegree (F : Type*) [Field F] (j : ℕ) :=
  Σ d : Fin (j + 1), {A : M F d.1 // Squarefree A.1}

noncomputable def squarefreeDegreeEquiv (j : ℕ) :
    SquarefreeEachDegree F j ≃ SquarefreeUpTo F j where
  toFun z := ⟨z.2.1.1, z.2.1.2.1, z.2.2, z.2.1.2.2.symm ▸ Nat.le_of_lt_succ z.1.2⟩
  invFun z := ⟨⟨z.1.natDegree, Nat.lt_succ_of_le z.2.2.2⟩, ⟨⟨z.1, z.2.1, rfl⟩, z.2.2.1⟩⟩
  left_inv := by
    rintro ⟨⟨d,hd⟩,⟨⟨A,hM,hD⟩,hSF⟩⟩
    change A.natDegree = d at hD
    subst d
    rfl
  right_inv _ := rfl

noncomputable def eligibleSquarefreeEquiv [Fintype F] (j : ℕ) :
    ↥(eligibleSubsets j (∅ : Finset F[X])) ≃ SquarefreeUpTo F j := by
  classical
  let f (R : ↥(eligibleSubsets j (∅ : Finset F[X]))) : SquarefreeUpTo F j :=
    ⟨productLabel R.1, productLabel_monic R.1, productLabel_squarefree R.1,
      by rw [productLabel_natDegree]; exact (mem_eligibleSubsets.mp R.2).2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro R T h
    have he := congrArg Subtype.val h
    exact Subtype.ext (productLabel_injective he)
  · intro A
    let R := labelledFactors A.1 A.2.1.ne_zero
    have hr : productLabel R = A.1 := product_labelledFactors A.2.1 A.2.2.1
    have hR : R ∈ eligibleSubsets j (∅ : Finset F[X]) := by
      apply mem_eligibleSubsets.mpr
      constructor
      · intro P hP
        have hp := (Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp
          ((mem_labelledFactors A.2.1.ne_zero P).mp hP)
        exact mem_eligiblePrimes.mpr ⟨(natDegree_le_of_dvd hp.2.2 A.2.1.ne_zero).trans A.2.2.2,
          notMem_empty _⟩
      · rw [← productLabel_natDegree, hr]
        exact A.2.2.2
    exact ⟨⟨R,hR⟩, Subtype.ext hr⟩

theorem reciprocalSubsetMass_eq_squarefree_count [Fintype F] (j : ℕ) :
    reciprocalSubsetMass j (∅ : Finset F[X]) =
      ∑ d : Fin (j + 1), (Nat.card {A : M F d.1 // Squarefree A.1} : ℝ) /
        (Fintype.card F : ℝ) ^ d.1 := by
  classical
  let E := (eligibleSquarefreeEquiv (F := F) j).trans (squarefreeDegreeEquiv j).symm
  let q := (Fintype.card F : ℝ)
  calc
    _ = ∑ R : ↥(eligibleSubsets j (∅ : Finset F[X])), ∏ P ∈ R.1, reciprocalPrimeWeight P := by
      rw [reciprocalSubsetMass, ← sum_attach, attach_eq_univ]
    _ = ∑ z : SquarefreeEachDegree F j, 1 / q ^ z.1.1 := by
      apply Fintype.sum_equiv E
      intro R
      have hE : (E R).1.1 = (productLabel R.1).natDegree := rfl
      rw [hE]
      change (∏ P ∈ R.1, 1 / q ^ P.1.natDegree) = 1 / q ^ (productLabel R.1).natDegree
      rw [productLabel_natDegree, Finset.prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro d _
      change (∑ _y : {A : M F d.1 // Squarefree A.1}, 1 / q ^ d.1) =
        (Nat.card {A : M F d.1 // Squarefree A.1} : ℝ) / q ^ d.1
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, Nat.card_eq_fintype_card]

theorem squarefreeWeightedCard [Fintype F] (d : ℕ) :
    (Nat.card {A : M F d // Squarefree A.1} : ℝ) / (Fintype.card F : ℝ) ^ d =
      1 - (if 2 ≤ d then (1 : ℝ) / (Fintype.card F : ℝ) else 0) := by
  have hq : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
  have hqr : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  by_cases hd : 2 ≤ d
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hd
    have he : d = n + 2 := by omega
    subst d
    rw [he, card_squarefreeMonic, ite_eq_left (by omega),
      Nat.cast_sub (Nat.pow_le_pow_right hq (by omega : n + 1 ≤ n + 2)), Nat.cast_pow, Nat.cast_pow,
      pow_succ (Fintype.card F : ℝ) (n+1)]
    field_simp [hqr]
  · rw [card_squarefreeMonic_low (by omega), ite_eq_right hd, sub_zero, Nat.cast_pow,
      div_self (pow_ne_zero _ hqr)]

def highDegreeEquiv (j : ℕ) : Fin (j - 1) ≃ {d : Fin (j + 1) // 2 ≤ d.1} where
  toFun i := ⟨⟨i.1 + 2, by have := i.2; omega⟩, by change 2 ≤ i.1 + 2; omega⟩
  invFun d := ⟨d.1.1 - 2, by have := d.1.2; have := d.2; omega⟩
  left_inv i := Fin.ext (by change i.1 + 2 - 2 = i.1; omega)
  right_inv d := Subtype.ext (Fin.ext (by change d.1.1 - 2 + 2 = d.1.1; exact Nat.sub_add_cancel d.2))

/-- The exact unremoved squarefree mass, including degree zero. -/
theorem reciprocalSubsetMass_empty_eq_explicit [Fintype F] (j : ℕ) :
    reciprocalSubsetMass j (∅ : Finset F[X]) =
      ((j + 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hCard := Fintype.card_congr (highDegreeEquiv j)
  rw [Fintype.card_fin, Fintype.card_subtype] at hCard
  have hSum :
      (∑ d : Fin (j + 1), if 2 ≤ d.1 then (1 : ℝ) / (Fintype.card F : ℝ) else 0) =
        ((j - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← hCard, mul_one_div]
  rw [reciprocalSubsetMass_eq_squarefree_count]
  simp_rw [squarefreeWeightedCard]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, mul_one, hSum]

/-- Explicit finite lower bound for the optimal diagonal mass, after
any finite exclusion. This retains the exact q-dependence and includes
the degree-zero configuration. -/
theorem diagonalMass_ge_explicit [Fintype F] (j : ℕ) (S : Finset F[X]) :
    (((j + 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) / removalPenalty j S ≤
      diagonalMass j S := by
  rw [← reciprocalSubsetMass_empty_eq_explicit]
  exact diagonalMass_ge_reciprocalSubsetMass_div_removalPenalty j S


open OddTwin.AsymmetricRough (smallPrimes mem_smallPrimes)
open OddTwin.MinimalPrimeStrip (prime_family_card_mul_degree_le)

theorem smallPrimes_zero_eq_empty [Fintype F] : smallPrimes (F := F) 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P h
  obtain ⟨_, hi, hd⟩ := mem_smallPrimes.mp h
  exact hi.natDegree_pos.not_ge hd

/-- The count of all monic primes up to degree d is at most q^d.
For degrees d≥2 the degree-d family costs at most q^d/2, and
the lower degree family at most q^(d−1). -/
theorem card_smallPrimes_le_power [Fintype F] (d : ℕ) :
    (smallPrimes (F := F) d).card ≤ Fintype.card F ^ d := by
  classical
  induction d with
  | zero => simp [smallPrimes_zero_eq_empty]
  | succ d hd =>
    let A := smallPrimes (F := F) d
    let B := (smallPrimes (F := F) (d + 1)).filter fun P => P.natDegree = d + 1
    have hab : smallPrimes (F := F) (d + 1) = A ∪ B := by
      ext P
      constructor
      · intro h
        obtain ⟨hPm, hPi, hPdeg⟩ := mem_smallPrimes.mp h
        by_cases hn : P.natDegree ≤ d
        · exact mem_union_left _ (mem_smallPrimes.mpr ⟨hPm,hPi,hn⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨h, by omega⟩)
      · intro h
        rcases mem_union.mp h with h | h
        · obtain ⟨hPm, hPi, hPdeg⟩ := mem_smallPrimes.mp h
          exact mem_smallPrimes.mpr ⟨hPm,hPi,by omega⟩
        · exact (mem_filter.mp h).1
    have hB : B.card * (d + 1) ≤ Fintype.card F ^ (d + 1) := by
      apply prime_family_card_mul_degree_le (d + 1) (by omega)
      intro P hP
      obtain ⟨hs, hdeg⟩ := mem_filter.mp hP
      obtain ⟨hm, hi, _⟩ := mem_smallPrimes.mp hs
      exact ⟨⟨hm, hdeg⟩, hi⟩
    rw [hab]
    refine (Finset.card_union_le (s := A) (t := B)).trans ?_
    by_cases hzero : d = 0
    · subst d
      have hA : A = ∅ := smallPrimes_zero_eq_empty
      rw [hA, card_empty, zero_add]
      simpa only [Nat.zero_add, mul_one] using hB
    · have hb₂ : B.card * 2 ≤ Fintype.card F ^ (d + 1) :=
        (Nat.mul_le_mul_left _ (by omega : 2 ≤ d + 1)).trans hB
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hp : 2 * Fintype.card F ^ d ≤ Fintype.card F ^ (d + 1) := by
        rw [pow_succ, mul_comm 2]
        exact Nat.mul_le_mul_left _ hq
      change A.card ≤ Fintype.card F ^ d at hd
      omega

/-- Exact finite exclusion penalty ≤ number of removed primes plus one.
Peel off a maximal-degree prime; its reciprocal is no larger than the
reciprocal of the current set cardinality. -/
theorem primeSetPenalty_le_card_add_one [Fintype F] (R : Finset (MonicPrime F)) :
    (∏ P ∈ R, (1 + reciprocalPrimeWeight P)) ≤ (R.card : ℝ) + 1 := by
  classical
  generalize hK : R.card = k
  induction k using Nat.strong_induction_on generalizing R with
  | ind k ih =>
    by_cases hR : R.Nonempty
    · obtain ⟨P, hP, hMax⟩ := exists_max_image R (fun Q : MonicPrime F => Q.1.natDegree) hR
      have hSub : R.image Subtype.val ⊆ smallPrimes (F := F) P.1.natDegree := by
        intro Q hQ
        obtain ⟨U,hU,rfl⟩ := mem_image.mp hQ
        exact mem_smallPrimes.mpr ⟨U.2.1,U.2.2,hMax U hU⟩
      have hRpow : R.card ≤ Fintype.card F ^ P.1.natDegree := by
        rw [← card_image_of_injective R Subtype.val_injective]
        exact (card_le_card hSub).trans (card_smallPrimes_le_power P.1.natDegree)
      have hPos : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hR
      have hw : reciprocalPrimeWeight P ≤ 1 / (R.card : ℝ) := by
        apply one_div_le_one_div_of_le hPos
        exact_mod_cast hRpow
      have hCard := card_erase_add_one hP
      have hLess : (R.erase P).card < k := by omega
      have hi := ih _ hLess (R.erase P) rfl
      have hle : (∏ Q ∈ R.erase P, (1 + reciprocalPrimeWeight Q)) ≤ (R.card : ℝ) := by
        rw [← hCard, Nat.cast_add, Nat.cast_one]
        exact hi
      have hp0 : 0 ≤ (∏ Q ∈ R.erase P, (1 + reciprocalPrimeWeight Q)) :=
        prod_nonneg fun Q _ => by linarith [reciprocalPrimeWeight_pos Q]
      calc
        _ = (1 + reciprocalPrimeWeight P) * ∏ Q ∈ R.erase P, (1 + reciprocalPrimeWeight Q) :=
          (mul_prod_erase _ _ hP).symm
        _ ≤ (1 + 1 / (R.card : ℝ)) * (R.card : ℝ) := mul_le_mul (by linarith) hle hp0
          (by have := one_div_pos.mpr hPos; linarith)
        _ = _ := by field_simp [hPos.ne']; rw [hK]
    · have he := not_nonempty_iff_eq_empty.mp hR
      simp [he]

theorem removalPenalty_le_card_add_one [Fintype F] (j : ℕ) (S : Finset F[X]) :
    removalPenalty j S ≤ (S.card : ℝ) + 1 := by
  classical
  have hC : (removedEligible j S).card ≤ S.card := by
    rw [← card_image_of_injective (removedEligible j S) Subtype.val_injective]
    apply card_le_card
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hP
    exact (mem_filter.mp hQ).2
  exact (primeSetPenalty_le_card_add_one (removedEligible j S)).trans (by exact_mod_cast
    (Nat.add_le_add_right hC 1))

theorem explicitSquarefreeMass_pos [Fintype F] (j : ℕ) :
    0 < ((j + 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  have hq : 1 ≤ (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
  have hdiv := div_le_self (by positivity : 0 ≤ ((j - 1 : ℕ) : ℝ)) hq
  push_cast
  linarith

open scoped Classical in
/-- The actual affine prime probability has an explicit sharp
squarefree diagonal denominator, with no unstated Selberg constants. -/
theorem affine_prime_expect_le_explicit [Fintype F] {s b j k : ℕ}
    (U : Submodule F (V F s)) [Fintype U] (hW : Module.finrank F U.dualAnnihilator ≤ k)
    (hcap : (k + 1) * b ≤ s)
    (E : Finset F[X]) (hE : ∀ P ∈ E, P.Monic ∧ Irreducible P)
    (A₀ : M F s) (hjs : j < s) (hjb : j + j ≤ b) :
    (𝔼 x : U, if Irreducible (A₀.1 + x.1.1) then (1 : ℝ) else 0) ≤
      ((k + E.card + 1 : ℕ) : ℝ) /
        (((j + 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  obtain ⟨S,hS,_,h⟩ := exists_deletedPrimes_optimal_upper U hW hcap E hE A₀ hjs hjb
  let W := ((j + 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let Y := removalPenalty j (S ∪ E)
  have hWpos : 0 < W := explicitSquarefreeMass_pos j
  have hYpos : 0 < Y := prod_pos fun P _ => by linarith [reciprocalPrimeWeight_pos P]
  have hPenalty : Y ≤ ((k + E.card + 1 : ℕ) : ℝ) := by
    have hC := (card_union_le (s := S) (t := E)).trans (Nat.add_le_add_right hS E.card)
    refine (removalPenalty_le_card_add_one j (S ∪ E)).trans ?_
    exact_mod_cast (Nat.add_le_add_right hC 1)
  refine h.trans ?_
  calc
    _ ≤ 1 / (W / Y) := one_div_le_one_div_of_le (div_pos hWpos hYpos) (diagonalMass_ge_explicit j (S ∪ E))
    _ = Y / W := by field_simp [hWpos.ne', hYpos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hPenalty hWpos.le


end

end
end OddTwin.DiagonalPrimeSieveMass
