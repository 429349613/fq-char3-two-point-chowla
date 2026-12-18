module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Generic independence excludes low-total-root strata

For each pair of multiplicity patterns, there is a nonzero polynomial relation on the first
`n` coefficients of their sum if the number of root coordinates is less than `n`.
Consequently algebraic independence of those coefficients repairs the particular total-root
inequality used in the Proposition 6.9 argument. No Euler characteristic formula is asserted.
-/

@[expose] public section

namespace OddTwin.Prop69Genericity

open Polynomial
open scoped BigOperators

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A monic polynomial built from a finite indexed family of roots with multiplicities. -/
noncomputable def rootProduct {A : Type*} [CommRing A] {I : Type*} [Fintype I]
    (roots : I → A) (exponents : I → ℕ) : A[X] :=
  ∏ i : I, (X - C (roots i)) ^ exponents i

/-- Root products commute with specialization of the root coordinates. -/
theorem rootProduct_map {A B : Type*} [CommRing A] [CommRing B] {I : Type*} [Fintype I]
    (φ : A →+* B) (roots : I → A) (exponents : I → ℕ) :
    (rootProduct roots exponents).map φ = rootProduct (φ ∘ roots) exponents := by
  simp only [rootProduct, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Function.comp_apply]

/-- The universal coefficient tuple of a sum of two root-multiplicity families. The first and
second root coordinates are independent indeterminates, even if the specialized roots coincide. -/
noncomputable def rootSumCoefficients (k : Type*) [Field k] (n : ℕ)
    (m : ι → ℕ) (p : κ → ℕ) : Fin n → MvPolynomial (ι ⊕ κ) k :=
  fun i ↦ (rootProduct (fun r ↦ MvPolynomial.X (Sum.inl r)) m +
    rootProduct (fun s ↦ MvPolynomial.X (Sum.inr s)) p).coeff i.val

/-- A universal coefficient maps to the corresponding coefficient of the specialized sum. -/
theorem rootSumCoefficients_specialize (n : ℕ) (m : ι → ℕ) (p : κ → ℕ)
    (r : ι → K) (s : κ → K) (i : Fin n) :
    MvPolynomial.aeval (R := k) (Sum.elim r s) (rootSumCoefficients k n m p i) =
      (rootProduct r m + rootProduct s p).coeff i.val := by
  let Ψ := MvPolynomial.aeval (R := k) (Sum.elim r s)
  let F : (MvPolynomial (ι ⊕ κ) k)[X] := rootProduct (fun i ↦ MvPolynomial.X (Sum.inl i)) m
  let G : (MvPolynomial (ι ⊕ κ) k)[X] := rootProduct (fun i ↦ MvPolynomial.X (Sum.inr i)) p
  change Ψ.toRingHom ((F + G).coeff i.val) = _
  rw [← Polynomial.coeff_map, Polynomial.map_add]
  have hF : F.map Ψ.toRingHom = rootProduct r m := by
    dsimp only [F]
    rw [rootProduct_map]
    congr 1
    ext j
    simp [Ψ]
  have hG : G.map Ψ.toRingHom = rootProduct s p := by
    dsimp only [G]
    rw [rootProduct_map]
    congr 1
    ext j
    simp [Ψ]
  rw [hF, hG]

/-- The universally defined coefficient tuple cannot be algebraically independent if its
length exceeds the number of root coordinates. -/
theorem rootSumCoefficients_not_independent (n : ℕ) (m : ι → ℕ) (p : κ → ℕ)
    (hn : Fintype.card ι + Fintype.card κ < n) :
    ¬ AlgebraicIndependent k (rootSumCoefficients k n m p) := by
  intro hi
  have hcard := hi.lift_cardinalMk_le_trdeg
  have hle : n ≤ Fintype.card ι + Fintype.card κ := by
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_sum, Cardinal.mk_fintype,
      Fintype.card_fin, Fintype.card_sum, Cardinal.lift_add, Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_le] using hcard
  exact (Nat.not_lt_of_ge hle) hn

/-- A nonzero universal relation for every multiplicity pattern with too few root coordinates. -/
theorem low_root_pattern_universal_relation (n : ℕ) (m : ι → ℕ) (p : κ → ℕ)
    (hn : Fintype.card ι + Fintype.card κ < n) :
    ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧ MvPolynomial.aeval (rootSumCoefficients k n m p) P = 0 := by
  have h := rootSumCoefficients_not_independent (k := k) n m p hn
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨P, hP, hN⟩ := h
  exact ⟨P, hN, hP⟩

/-- A universal relation remains valid after specializing the roots to any extension field. -/
theorem rootSum_relation_specializes (n : ℕ) (m : ι → ℕ) (p : κ → ℕ)
    {P : MvPolynomial (Fin n) k} (hP : MvPolynomial.aeval (rootSumCoefficients k n m p) P = 0)
    (r : ι → K) (s : κ → K) :
    MvPolynomial.aeval (fun i : Fin n ↦ (rootProduct r m + rootProduct s p).coeff i.val) P = 0 := by
  have hcomp :
      (MvPolynomial.aeval (R := k) (Sum.elim r s)).comp (MvPolynomial.aeval (rootSumCoefficients k n m p)) =
        MvPolynomial.aeval (fun i : Fin n ↦ (rootProduct r m + rootProduct s p).coeff i.val) := by
    ext i
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using
      rootSumCoefficients_specialize (k := k) n m p r s i
  rw [← hcomp, AlgHom.comp_apply, hP, map_zero]

/-- Each low-root-count multiplicity pattern imposes a nonzero algebraic relation. The
relation is an identity for every specialization in the chosen extension field. -/
theorem low_root_pattern_has_relation (n : ℕ) (m : ι → ℕ) (p : κ → ℕ)
    (hn : Fintype.card ι + Fintype.card κ < n) :
    ∃ P : MvPolynomial (Fin n) k, P ≠ 0 ∧
      ∀ (r : ι → K) (s : κ → K),
        MvPolynomial.aeval (fun i : Fin n ↦ (rootProduct r m + rootProduct s p).coeff i.val) P = 0 := by
  obtain ⟨P, hN, hP⟩ := low_root_pattern_universal_relation (k := k) n m p hn
  exact ⟨P, hN, rootSum_relation_specializes n m p hP⟩

open scoped Classical in
/-- A splitting monic polynomial is its root product indexed by the distinct roots and
weighted by their actual root multiplicities. -/
theorem splits_eq_rootProduct (F : K[X]) (hS : F.Splits) (hM : F.Monic) :
    F = rootProduct (fun r : F.roots.toFinset ↦ r.val)
      (fun r : F.roots.toFinset ↦ rootMultiplicity r.val F) := by
  calc
    _ = (F.roots.map fun a ↦ X - C a).prod := hS.eq_prod_roots_of_monic hM
    _ = ∏ a ∈ F.roots.toFinset, (X - C a) ^ rootMultiplicity a F :=
      prod_multiset_root_eq_finset_root
    _ = _ := (Finset.prod_coe_sort _ _).symm

open scoped Classical in
/-- If the coefficients of the sum are algebraically independent, the number of distinct
roots of the two monic split polynomials, counted separately, is at least their number. -/
theorem distinct_root_sum_ge_of_independent_coefficients (n : ℕ) {F G : K[X]}
    (hF : F.Splits) (hG : G.Splits) (hmF : F.Monic) (hmG : G.Monic)
    (hH : AlgebraicIndependent k (fun i : Fin n ↦ (F + G).coeff i.val)) :
    n ≤ F.roots.toFinset.card + G.roots.toFinset.card := by
  by_contra! hn
  let m : F.roots.toFinset → ℕ := fun r ↦ rootMultiplicity r.val F
  let p : G.roots.toFinset → ℕ := fun r ↦ rootMultiplicity r.val G
  have hsmall : Fintype.card F.roots.toFinset + Fintype.card G.roots.toFinset < n := by
    simpa using hn
  obtain ⟨P, hP, hzero⟩ := low_root_pattern_has_relation (k := k) (K := K) n m p hsmall
  have ht := hzero (fun r ↦ r.val) (fun s ↦ s.val)
  rw [show rootProduct (fun r : F.roots.toFinset ↦ r.val) m = F from
        (splits_eq_rootProduct F hF hmF).symm,
      show rootProduct (fun s : G.roots.toFinset ↦ s.val) p = G from
        (splits_eq_rootProduct G hG hmG).symm] at ht
  exact hP (algebraicIndependent_iff.mp hH _ ht)

section FinitePatterns

open scoped Classical

/-- Two bounded lists of multiplicities whose total number of root coordinates
is strictly less than `n`. The multiplicity bound suffices for all polynomials of degree at most
`n`. Allowing zero multiplicities only enlarges the finite family of certificates. -/
abbrev LowRootMultiplicityPattern (n : ℕ) :=
  {p : Σ r : Fin (n + 1), Σ s : Fin (n + 1),
    (Fin r.val → Fin (n + 1)) × (Fin s.val → Fin (n + 1)) // p.1.val + p.2.1.val < n}

/-- A chosen nonzero relation attached to a single bounded multiplicity pattern. -/
noncomputable def patternRelation (k : Type*) [Field k] {n : ℕ}
    (p : LowRootMultiplicityPattern n) : MvPolynomial (Fin n) k :=
  Classical.choose (low_root_pattern_universal_relation (k := k) n
    (fun i ↦ (p.val.2.2.1 i).val) (fun i ↦ (p.val.2.2.2 i).val) (by simpa using p.property))

/-- Every chosen relation is nonzero. -/
theorem patternRelation_ne_zero (k : Type*) [Field k] {n : ℕ} (p : LowRootMultiplicityPattern n) :
    patternRelation k p ≠ 0 := by
  unfold patternRelation
  exact (Classical.choose_spec (low_root_pattern_universal_relation (k := k) n
    (fun i ↦ (p.val.2.2.1 i).val) (fun i ↦ (p.val.2.2.2 i).val) (by simpa using p.property))).1

/-- A chosen relation vanishes on every point of its particular multiplicity family. -/
theorem patternRelation_vanishes {n : ℕ} (p : LowRootMultiplicityPattern n)
    (r : Fin p.val.1.val → K) (s : Fin p.val.2.1.val → K) :
    let F := rootProduct r (fun i ↦ (p.val.2.2.1 i).val)
    let G := rootProduct s (fun i ↦ (p.val.2.2.2 i).val)
    MvPolynomial.aeval (fun i : Fin n ↦ (F + G).coeff i.val) (patternRelation k p) = 0 := by
  apply rootSum_relation_specializes n _ _ _ r s
  unfold patternRelation
  exact (Classical.choose_spec (low_root_pattern_universal_relation (k := k) n
    (fun i ↦ (p.val.2.2.1 i).val) (fun i ↦ (p.val.2.2.2 i).val) (by simpa using p.property))).2

/-- A single polynomial vanishing on all sums with a deficient total number of roots. -/
noncomputable def lowRootLocus (k : Type*) [Field k] (n : ℕ) : MvPolynomial (Fin n) k :=
  ∏ p : LowRootMultiplicityPattern n, patternRelation k p

/-- The bad-locus polynomial is nonzero since every factor is nonzero. -/
theorem lowRootLocus_ne_zero (k : Type*) [Field k] (n : ℕ) : lowRootLocus k n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ ↦ patternRelation_ne_zero k p)

/-- If two monic split polynomials of degree at most `n` have fewer than `n` distinct
roots in total, their sum's lower coefficients lie on the certified algebraic bad locus. -/
theorem lowRootLocus_vanishes_of_deficient_roots (n : ℕ) {F G : K[X]}
    (hF : F.Splits) (hG : G.Splits) (hmF : F.Monic) (hmG : G.Monic)
    (hdF : F.natDegree ≤ n) (hdG : G.natDegree ≤ n)
    (hn : F.roots.toFinset.card + G.roots.toFinset.card < n) :
    MvPolynomial.aeval (fun i : Fin n ↦ (F + G).coeff i.val) (lowRootLocus k n) = 0 := by
  have hcF : F.roots.card ≤ n := hF.natDegree_eq_card_roots ▸ hdF
  have hcG : G.roots.card ≤ n := hG.natDegree_eq_card_roots ▸ hdG
  let f : Fin (n + 1) := ⟨F.roots.toFinset.card,
    Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans hcF)⟩
  let g : Fin (n + 1) := ⟨G.roots.toFinset.card,
    Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans hcG)⟩
  let eF : Fin f.val ≃ F.roots.toFinset := (Finset.equivFinOfCardEq rfl).symm
  let eG : Fin g.val ≃ G.roots.toFinset := (Finset.equivFinOfCardEq rfl).symm
  let r : Fin f.val → K := fun i ↦ (eF i).val
  let s : Fin g.val → K := fun i ↦ (eG i).val
  let m : Fin f.val → Fin (n + 1) := fun i ↦
    ⟨rootMultiplicity (r i) F, Nat.lt_succ_of_le (by
      rw [← count_roots]
      exact (Multiset.count_le_card _ _).trans hcF)⟩
  let p : Fin g.val → Fin (n + 1) := fun i ↦
    ⟨rootMultiplicity (s i) G, Nat.lt_succ_of_le (by
      rw [← count_roots]
      exact (Multiset.count_le_card _ _).trans hcG)⟩
  let w : LowRootMultiplicityPattern n := ⟨⟨f, g, m, p⟩, hn⟩
  have hFacF : rootProduct r (fun i ↦ (m i).val) = F := by
    calc
      _ = rootProduct (fun x : F.roots.toFinset ↦ x.val)
          (fun x : F.roots.toFinset ↦ rootMultiplicity x.val F) :=
        eF.prod_comp (fun x ↦ (X - C x.val) ^ rootMultiplicity x.val F)
      _ = F := (splits_eq_rootProduct F hF hmF).symm
  have hFacG : rootProduct s (fun i ↦ (p i).val) = G := by
    calc
      _ = rootProduct (fun x : G.roots.toFinset ↦ x.val)
          (fun x : G.roots.toFinset ↦ rootMultiplicity x.val G) :=
        eG.prod_comp (fun x ↦ (X - C x.val) ^ rootMultiplicity x.val G)
      _ = G := (splits_eq_rootProduct G hG hmG).symm
  have hw := patternRelation_vanishes (k := k) w r s
  change MvPolynomial.aeval
    (fun i : Fin n ↦ (rootProduct r (fun j ↦ (m j).val) +
      rootProduct s (fun j ↦ (p j).val)).coeff i.val) (patternRelation k w) = 0 at hw
  rw [hFacF, hFacG] at hw
  unfold lowRootLocus
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ w) hw

/-- Outside the certified bad locus, the distinct-root sum is at least the dimension of
the coefficient space. -/
theorem distinct_root_sum_ge_off_lowRootLocus (n : ℕ) {F G : K[X]}
    (hF : F.Splits) (hG : G.Splits) (hmF : F.Monic) (hmG : G.Monic)
    (hdF : F.natDegree ≤ n) (hdG : G.natDegree ≤ n)
    (hH : MvPolynomial.aeval (fun i : Fin n ↦ (F + G).coeff i.val) (lowRootLocus k n) ≠ 0) :
    n ≤ F.roots.toFinset.card + G.roots.toFinset.card := by
  by_contra! hn
  exact hH (lowRootLocus_vanishes_of_deficient_roots n hF hG hmF hmG hdF hdG hn)

/-- Over an infinite base field, the complement of the bad locus has a rational point. -/
theorem exists_coeff_tuple_off_lowRootLocus (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    ∃ h : Fin n → k, MvPolynomial.eval h (lowRootLocus k n) ≠ 0 := by
  by_contra! h
  exact lowRootLocus_ne_zero k n (MvPolynomial.funext fun x ↦ by simpa using h x)

end FinitePatterns

end OddTwin.Prop69Genericity
