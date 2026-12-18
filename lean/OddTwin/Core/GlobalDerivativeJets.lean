module

public import OddTwin.Core.LocalDerivativeJets
public import OddTwin.Core.MinimalPrimeStrip
import Mathlib.Tactic.Ring

/-!
# Exact simultaneous Wronskian-jet fibres by CRT

A condition modulo `π^e` is constant on the input residue classes
modulo `π^(e+1)`. This module counts the resulting CRT fibres in a
complete monic coefficient box. The bound on the total input modulus
degree is explicit; no signed cancellation or smaller-box estimate is used.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.LocalDerivativeJets (rowWronskian card_wronskian_fiber
  pow_dvd_rowWronskian_sub_of_dvd)
open OddTwin.CartierWronskian (wronskian)
open OddTwin.TwoCopyWronskian (wronskian_cofactor_shift)

noncomputable section

namespace OddTwin.GlobalDerivativeJets

variable {F : Type*} [Field F]

section Choices

variable [Fintype F]

/-- The canonical input residues modulo `π^(e+1)` realizing the
prescribed Wronskian value modulo `π^e`. -/
def localChoices (D π A : F[X]) (e : ℕ) : Finset F[X] :=
  (Finset.univ.filter fun x : V F (π ^ (e+1)).natDegree =>
    π ^ e ∣ rowWronskian D x.val - A).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Characterization of the canonical representative set. -/
theorem mem_localChoices_iff {D π A a : F[X]} {e : ℕ} :
    a ∈ localChoices D π A e ↔
      a ∈ V F (π ^ (e+1)).natDegree ∧ π ^ e ∣ rowWronskian D a - A := by
  rw [localChoices, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨ha, hdvd⟩
    exact ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩, rfl⟩

/-- All members of the canonical representative set are already reduced. -/
theorem localChoices_canonical {D π A a : F[X]} {e : ℕ} (hπ : π.Monic)
    (ha : a ∈ localChoices D π A e) : a %ₘ (π ^ (e+1)) = a := by
  apply (modByMonic_eq_self_iff (hπ.pow (e+1))).mpr
  rw [degree_eq_natDegree (hπ.pow (e+1)).ne_zero]
  exact Polynomial.mem_degreeLT.mp (mem_localChoices_iff.mp ha).1

/-- Wronskian divisibility can be checked on the canonical input residue. -/
theorem mem_localChoices_mod_iff {D π A : F[X]} {e : ℕ} (hπ : π.Monic) (X : F[X]) :
    X %ₘ (π ^ (e+1)) ∈ localChoices D π A e ↔
      π ^ e ∣ rowWronskian D X - A := by
  let r := X %ₘ (π ^ (e+1))
  have hr : r ∈ V F (π ^ (e+1)).natDegree := Polynomial.mem_degreeLT.mpr (by
    rw [← degree_eq_natDegree (hπ.pow (e+1)).ne_zero]
    exact degree_modByMonic_lt X (hπ.pow (e+1)))
  have he : π ^ e ∣ rowWronskian D r - rowWronskian D X :=
    pow_dvd_rowWronskian_sub_of_dvd e (dvd_modByMonic_sub X (π ^ (e+1)))
  rw [mem_localChoices_iff]
  refine ⟨fun h => ?_, fun h => ⟨hr, ?_⟩⟩
  · convert dvd_sub h.2 he using 1
    ring
  · convert dvd_add he h using 1
    ring

/-- There are exactly `q^deg(π)` admissible canonical input residues. -/
theorem card_localChoices {D π A : F[X]} {e : ℕ} (hπ : π.Monic)
    (hs : π.Separable) (hD : IsCoprime π D)
    (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0) :
    (localChoices D π A e).card = (Fintype.card F) ^ π.natDegree := by
  have hd := hπ.natDegree_pow (e+1)
  rw [localChoices, Finset.card_map, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_wronskian_fiber hπ hs hD hc hd.ge A, hd, Nat.add_mul, Nat.one_mul]
  congr 1
  omega

end Choices

section MonicBox

variable [Fintype F]
variable {ι : Type*} [DecidableEq ι]

/-- Count simultaneous prescribed Wronskian jets in a full monic box with
an independent fixed congruence at the anchor `B`. The available degree
must reach the sum of the input-modulus degrees and the anchor degree. -/
theorem card_monic_anchored_wronskian_jets
    (S : Finset ι) (π A : ι → F[X]) (e : ι → ℕ) (D B r : F[X]) {n : ℕ}
    (hBm : B.Monic) (hπ : ∀ i ∈ S, (π i).Monic) (hs : ∀ i ∈ S, (π i).Separable)
    (hD : ∀ i ∈ S, IsCoprime (π i) D) (hB : ∀ i ∈ S, IsCoprime B (π i))
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (π i) (π j))
    (hc : ∀ i ∈ S, ∀ k : ℕ, 0 < k → k ≤ e i → (k : F) ≠ 0)
    (hlen : B.natDegree + (∑ i ∈ S, (e i+1) * (π i).natDegree) ≤ n) :
    Nat.card {X : M F n // B ∣ X.val - r ∧
      ∀ i ∈ S, (π i) ^ (e i) ∣ rowWronskian D X.val - A i} =
        (Fintype.card F) ^ (n - B.natDegree - (∑ i ∈ S, e i * (π i).natDegree)) := by
  let p : ι → F[X] := fun i => (π i) ^ (e i+1)
  let R : ι → Finset F[X] := fun i => localChoices D (π i) (A i) (e i)
  have hpm (i : ι) (hi : i ∈ S) : (p i).Monic := (hπ i hi).pow _
  have hd : (B * ∏ i ∈ S, p i).natDegree =
      B.natDegree + (∑ i ∈ S, (e i+1) * (π i).natDegree) := by
    rw [hBm.natDegree_mul (monic_prod_of_monic S p hpm), natDegree_prod_of_monic S p hpm]
    exact congrArg (B.natDegree + ·)
      (Finset.sum_congr rfl fun i hi => (hπ i hi).natDegree_pow (e i+1))
  have heq (X : M F n) :
      (B ∣ X.val - r ∧ ∀ i ∈ S, (π i) ^ (e i) ∣ rowWronskian D X.val - A i) ↔
        (B ∣ X.val - r ∧ ∀ i ∈ S, X.val %ₘ p i ∈ R i) := by
    apply and_congr_right'
    exact ⟨fun h i hi => (mem_localChoices_mod_iff (hπ i hi) X.val).mpr (h i hi),
      fun h i hi => (mem_localChoices_mod_iff (hπ i hi) X.val).mp (h i hi)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq),
    MinimalPrimeStrip.card_anchored_choices n S p R B r hBm hpm
      (fun i hi => (hB i hi).pow_right)
      (fun i hi j hj hij => (hpair i hi j hj hij).pow)
      (fun i hi a ha => localChoices_canonical (hπ i hi) ha) (hd ▸ hlen),
    hd, Finset.prod_congr rfl (fun i hi => card_localChoices (hπ i hi) (hs i hi) (hD i hi)
      (hc i hi)), Finset.prod_pow_eq_pow_sum, ← pow_add]
  simp only [Nat.add_mul, Nat.one_mul, Finset.sum_add_distrib] at hlen ⊢
  congr 1
  omega

/-- The unanchored simultaneous Wronskian fibre in a monic box. -/
theorem card_monic_wronskian_jets
    (S : Finset ι) (π A : ι → F[X]) (e : ι → ℕ) (D : F[X]) {n : ℕ}
    (hπ : ∀ i ∈ S, (π i).Monic) (hs : ∀ i ∈ S, (π i).Separable)
    (hD : ∀ i ∈ S, IsCoprime (π i) D)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (π i) (π j))
    (hc : ∀ i ∈ S, ∀ k : ℕ, 0 < k → k ≤ e i → (k : F) ≠ 0)
    (hlen : (∑ i ∈ S, (e i+1) * (π i).natDegree) ≤ n) :
    Nat.card {X : M F n // ∀ i ∈ S, (π i) ^ (e i) ∣ rowWronskian D X.val - A i} =
      (Fintype.card F) ^ (n - (∑ i ∈ S, e i * (π i).natDegree)) := by
  simpa only [one_dvd, true_and, natDegree_one, Nat.sub_zero] using
    card_monic_anchored_wronskian_jets S π A e D 1 0 (n := n) monic_one hπ hs hD
      (fun _ _ => isCoprime_one_left) hpair hc (by simpa only [natDegree_one, zero_add] using hlen)

end MonicBox

/-- Turning an actual cofactor row into a prescribed affine Wronskian
residue when `G` is a unit modulo the selected prime power. -/
theorem exists_cofactor_row_target {π G : F[X]} (hG : IsCoprime π G)
    (D C₀ : F[X]) (e : ℕ) :
    ∃ A : F[X], ∀ X : F[X],
      ((π ^ e) ∣ wronskian (D * G) (C₀ - G * X)) ↔
        ((π ^ e) ∣ rowWronskian D X - A) := by
  have hpow : IsCoprime (π ^ e) (G ^ 2) := hG.pow
  obtain ⟨u, v, huv⟩ := hpow
  let W₀ := wronskian (D * G) C₀
  let A := -(v * W₀)
  have hbase : π ^ e ∣ W₀ + G ^ 2 * A := by
    refine ⟨u * W₀, ?_⟩
    calc
      _ = (u * π ^ e + v * G ^ 2) * W₀ + G ^ 2 * A := by rw [huv, one_mul]
      _ = _ := by dsimp [A]; ring
  refine ⟨A, fun X => ?_⟩
  rw [wronskian_cofactor_shift]
  change (π ^ e ∣ W₀ + G ^ 2 * rowWronskian D X) ↔ _
  constructor
  · intro h
    apply (show IsCoprime (π ^ e) (G ^ 2) from ⟨u, v, huv⟩).dvd_of_dvd_mul_left
    convert dvd_sub h hbase using 1
    ring
  · intro h
    convert dvd_add hbase (dvd_mul_of_dvd_right h (G ^ 2)) using 1
    ring

/-- Exact CRT count for the actual cofactor row `W(DG,C₀−GX)` under
mixed local powers. This is not a signed cancellation estimate. -/
theorem card_monic_cofactor_jets [Fintype F] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (π : ι → F[X]) (e : ι → ℕ) (D G C₀ : F[X]) {n : ℕ}
    (hπ : ∀ i ∈ S, (π i).Monic) (hs : ∀ i ∈ S, (π i).Separable)
    (hDG : ∀ i ∈ S, IsCoprime (π i) (D * G))
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (π i) (π j))
    (hc : ∀ i ∈ S, ∀ k : ℕ, 0 < k → k ≤ e i → (k : F) ≠ 0)
    (hlen : (∑ i ∈ S, (e i+1) * (π i).natDegree) ≤ n) :
    Nat.card {X : M F n // ∀ i ∈ S, (π i) ^ (e i) ∣ wronskian (D*G) (C₀ - G*X.val)} =
      (Fintype.card F) ^ (n - (∑ i ∈ S, e i * (π i).natDegree)) := by
  have hlocal i (hi : i ∈ S) := exists_cofactor_row_target
    (IsCoprime.mul_right_iff.mp (hDG i hi)).2 D C₀ (e i)
  let A (i : ι) : F[X] := if hi : i ∈ S then (hlocal i hi).choose else 0
  have hA i (hi : i ∈ S) (X : F[X]) :
      ((π i) ^ (e i) ∣ wronskian (D * G) (C₀ - G * X)) ↔
        ((π i) ^ (e i) ∣ rowWronskian D X - A i) := by
    simpa only [A, dite_eq_left hi] using (hlocal i hi).choose_spec X
  have heq (X : M F n) :
      (∀ i ∈ S, (π i) ^ (e i) ∣ wronskian (D * G) (C₀ - G * X.val)) ↔
        (∀ i ∈ S, (π i) ^ (e i) ∣ rowWronskian D X.val - A i) :=
    ⟨fun h i hi => (hA i hi X.val).mp (h i hi), fun h i hi => (hA i hi X.val).mpr (h i hi)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq)]
  exact card_monic_wronskian_jets S π A e D hπ hs
    (fun i hi => (IsCoprime.mul_right_iff.mp (hDG i hi)).1) hpair hc hlen

/-- Distinct monic irreducible polynomials give coprime CRT factors. -/
theorem isCoprime_of_distinct_monic_irreducibles {p q : F[X]}
    (hp : p.Monic) (hpi : Irreducible p) (hq : q.Monic) (hqi : Irreducible q)
    (hne : p ≠ q) : IsCoprime p q :=
  (hpi.isCoprime_or_dvd q).resolve_right fun hd =>
    hne (eq_of_monic_of_associated hp hq (hpi.associated_of_dvd hqi hd))

private theorem one_digit_nonzero (k : ℕ) (hk : 0 < k) (hk' : k ≤ 1) : (k : F) ≠ 0 := by
  have h : k = 1 := by omega
  simp [h]

private theorem two_digits_nonzero (h₂ : (2 : F) ≠ 0) (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2) :
    (k : F) ≠ 0 := by
  have h : k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl
  · simp
  · simpa using h₂

/-- Exact count with mixed first- and second-power constraints at distinct
monic irreducibles in odd characteristic. Exponent zero is also allowed. -/
theorem card_monic_mixed_cofactor_jets [Fintype F]
    (S : Finset F[X]) (e : F[X] → ℕ) (D G C₀ : F[X]) {n : ℕ}
    (hπ : ∀ π ∈ S, π.Monic ∧ Irreducible π) (hDG : ∀ π ∈ S, ¬ π ∣ D * G)
    (he : ∀ π ∈ S, e π ≤ 2) (h₂ : (2 : F) ≠ 0)
    (hlen : (∑ π ∈ S, (e π+1) * π.natDegree) ≤ n) :
    Nat.card {X : M F n // ∀ π ∈ S, π ^ (e π) ∣ wronskian (D*G) (C₀ - G*X.val)} =
      (Fintype.card F) ^ (n - (∑ π ∈ S, e π * π.natDegree)) := by
  exact card_monic_cofactor_jets S id e D G C₀
    (fun i hi => (hπ i hi).1)
    (fun i hi => PerfectField.separable_iff_squarefree.mpr (hπ i hi).2.squarefree)
    (fun i hi => ((hπ i hi).2.isCoprime_or_dvd (D*G)).resolve_right (hDG i hi))
    (fun i hi j hj hij => isCoprime_of_distinct_monic_irreducibles (hπ i hi).1 (hπ i hi).2
      (hπ j hj).1 (hπ j hj).2 hij)
    (fun i hi k hk hke => two_digits_nonzero h₂ k hk (hke.trans (he i hi))) hlen

/-- The set of normalized monic irreducible factors, with no repetitions. -/
def primeFactorSet (Q : F[X]) : Finset F[X] := by
  classical exact (UniqueFactorizationMonoid.normalizedFactors Q).toFinset

/-- Membership in the factor set of a nonzero polynomial. -/
theorem mem_primeFactorSet_iff {p Q : F[X]} (hQ : Q ≠ 0) :
    p ∈ primeFactorSet Q ↔ p.Monic ∧ Irreducible p ∧ p ∣ Q := by
  classical
  rw [primeFactorSet, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hQ, and_left_comm]

/-- A monic squarefree polynomial is the product of its distinct monic irreducible factors. -/
theorem prod_primeFactorSet {Q : F[X]} (hQ : Q.Monic) (hs : Squarefree Q) :
    (∏ π ∈ primeFactorSet Q, π) = Q := by
  classical
  have hn := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hQ.ne_zero).mp hs
  rw [primeFactorSet, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup,
    Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hQ.ne_zero,
    hQ.normalize_eq_self]

/-- The degrees of the distinct irreducible factors sum to the degree of a
monic squarefree polynomial. -/
theorem sum_degree_primeFactorSet {Q : F[X]} (hQ : Q.Monic) (hs : Squarefree Q) :
    (∑ π ∈ primeFactorSet Q, π.natDegree) = Q.natDegree := by
  rw [← natDegree_prod_of_monic (primeFactorSet Q) (fun π => π)
    (fun π hπ => ((mem_primeFactorSet_iff hQ.ne_zero).mp hπ).1), prod_primeFactorSet hQ hs]

/-- Divisibility by a squarefree modulus to a common power is equivalent
to the corresponding divisibility at each distinct irreducible factor. -/
theorem pow_dvd_iff_forall_primeFactorSet {Q : F[X]} (hQ : Q.Monic) (hs : Squarefree Q)
    (e : ℕ) (X : F[X]) :
    (Q ^ e ∣ X) ↔ (∀ π ∈ primeFactorSet Q, π ^ e ∣ X) := by
  constructor
  · intro h π hπ
    exact (pow_dvd_pow_of_dvd ((mem_primeFactorSet_iff hQ.ne_zero).mp hπ).2.2 e).trans h
  · intro h
    have hpair : ((primeFactorSet Q : Finset F[X]) : Set F[X]).Pairwise
        (fun p q => IsCoprime (p ^ e) (q ^ e)) := by
      intro p hp q hq hpq
      have hp' := (mem_primeFactorSet_iff hQ.ne_zero).mp hp
      have hq' := (mem_primeFactorSet_iff hQ.ne_zero).mp hq
      exact (isCoprime_of_distinct_monic_irreducibles hp'.1 hp'.2.1 hq'.1 hq'.2.1 hpq).pow
    have hd := Finset.prod_dvd_of_coprime (s := fun π : F[X] => π ^ e) hpair h
    rwa [Finset.prod_pow, prod_primeFactorSet hQ hs] at hd

/-- Exact number of monic inputs with the cofactor row divisible by
`Q^e`, for squarefree monic `Q` coprime to both multipliers, whenever
`(e+1)deg(Q)` free coefficients are available. -/
theorem card_monic_squarefree_cofactor_pow [Fintype F] {Q D G : F[X]}
    (hQ : Q.Monic) (hs : Squarefree Q) (hDG : IsCoprime Q (D * G))
    (e : ℕ) {n : ℕ} (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0)
    (hlen : (e+1) * Q.natDegree ≤ n) (C₀ : F[X]) :
    Nat.card {X : M F n // Q ^ e ∣ wronskian (D*G) (C₀ - G*X.val)} =
      (Fintype.card F) ^ (n - e * Q.natDegree) := by
  let S := primeFactorSet Q
  have hprime i (hi : i ∈ S) := (mem_primeFactorSet_iff hQ.ne_zero).mp hi
  have hsum : (∑ i ∈ S, i.natDegree) = Q.natDegree := sum_degree_primeFactorSet hQ hs
  have hlen' : (∑ i ∈ S, (e+1) * i.natDegree) ≤ n := by rwa [← Finset.mul_sum, hsum]
  have hcard := card_monic_cofactor_jets S id (fun _ => e) D G C₀
    (fun i hi => (hprime i hi).1)
    (fun i hi => PerfectField.separable_iff_squarefree.mpr (hprime i hi).2.1.squarefree)
    (fun i hi => hDG.of_isCoprime_of_dvd_left (hprime i hi).2.2)
    (fun i hi j hj hij => isCoprime_of_distinct_monic_irreducibles
      (hprime i hi).1 (hprime i hi).2.1 (hprime j hj).1 (hprime j hj).2.1 hij)
    (fun _ _ => hc) hlen'
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun X : M F n =>
    pow_dvd_iff_forall_primeFactorSet hQ hs e (wronskian (D*G) (C₀ - G*X.val)))]
  change Nat.card {X : M F n // ∀ i ∈ S, i ^ e ∣ wronskian (D*G) (C₀ - G*X.val)} = _
  calc
    _ = (Fintype.card F) ^ (n - (∑ i ∈ S, e * i.natDegree)) := hcard
    _ = _ := by rw [← Finset.mul_sum, hsum]

/-- The exact rational proportion for divisibility by a power of a
monic squarefree modulus. -/
theorem proportion_monic_squarefree_cofactor_pow [Fintype F] {Q D G : F[X]}
    (hQ : Q.Monic) (hs : Squarefree Q) (hDG : IsCoprime Q (D * G))
    (e : ℕ) {n : ℕ} (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0)
    (hlen : (e+1) * Q.natDegree ≤ n) (C₀ : F[X]) :
    (Nat.card {X : M F n // Q ^ e ∣ wronskian (D*G) (C₀ - G*X.val)} : ℚ) /
      (Nat.card (M F n) : ℚ) = ((Fintype.card F : ℚ) ^ (e * Q.natDegree))⁻¹ := by
  rw [card_monic_squarefree_cofactor_pow hQ hs hDG e hc hlen C₀,
    Nat.card_eq_fintype_card, card_M]
  simp only [Nat.cast_pow]
  let q : ℚ := Fintype.card F
  change q ^ (n - e * Q.natDegree) / q ^ n = (q ^ (e * Q.natDegree))⁻¹
  have he : e * Q.natDegree ≤ n := (Nat.mul_le_mul_right _ (Nat.le_succ e)).trans hlen
  have hn : q ^ n = q ^ (n - e * Q.natDegree) * q ^ (e * Q.natDegree) := by
    rw [← pow_add, Nat.sub_add_cancel he]
  rw [hn, div_mul_eq_div_div, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    one_div]

/-- First-power divisibility by squarefree monic `Q` has exact proportion
`q^(-deg Q)` once the monic input box reaches degree `2 deg Q`. -/
theorem proportion_monic_squarefree_cofactor [Fintype F] {Q D G : F[X]}
    (hQ : Q.Monic) (hs : Squarefree Q) (hDG : IsCoprime Q (D * G))
    {n : ℕ} (hlen : 2 * Q.natDegree ≤ n) (C₀ : F[X]) :
    (Nat.card {X : M F n // Q ∣ wronskian (D*G) (C₀ - G*X.val)} : ℚ) /
      (Nat.card (M F n) : ℚ) = ((Fintype.card F : ℚ) ^ Q.natDegree)⁻¹ := by
  simpa only [pow_one, one_mul] using
    proportion_monic_squarefree_cofactor_pow hQ hs hDG 1 one_digit_nonzero hlen C₀

/-- Divisibility by `Q²` for monic squarefree `Q` has exact proportion
`q^(-2 deg Q)` in odd characteristic with monic input degree at least
`3 deg Q`, away from the factors of the multipliers. -/
theorem proportion_monic_squarefree_square_cofactor [Fintype F] {Q D G : F[X]}
    (hQ : Q.Monic) (hs : Squarefree Q) (hDG : IsCoprime Q (D * G)) (h₂ : (2 : F) ≠ 0)
    {n : ℕ} (hlen : 3 * Q.natDegree ≤ n) (C₀ : F[X]) :
    (Nat.card {X : M F n // Q ^ 2 ∣ wronskian (D*G) (C₀ - G*X.val)} : ℚ) /
      (Nat.card (M F n) : ℚ) = ((Fintype.card F : ℚ) ^ (2 * Q.natDegree))⁻¹ :=
  proportion_monic_squarefree_cofactor_pow hQ hs hDG 2 (two_digits_nonzero h₂) hlen C₀

end OddTwin.GlobalDerivativeJets
