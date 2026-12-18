module

public import OddTwin.Core.Basic
public import OddTwin.Core.AsymmetricRough
public import OddTwin.Core.MarkAlgebra
public import OddTwin.Core.MarkScope
public import OddTwin.Core.Char3ClosureAssembly
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Concrete rough-pair discrepancy functional `D_κ(f, g)`, algebraic fields, and prime-pair bridge

This module constructs the concrete empirical-minus-model rough-pair discrepancy functional
`D_κ(f, g)` matching equations (2.1)–(2.2) of
*On Twin Primes and Goldbach Representations over Finite Fields* (`main.tex`), and unconditionally
discharges all 6 Group-I definitional/algebraic fields plus Field #7 (`prime_pair_bridge`) of the
characteristic-three closure architecture with zero `sorry` and zero custom axioms:

- **Section 1**: Roughness cutoff `roughCutoff κ n = min ⌊κ n⌋ (n - 1)`, canonical labelled
  partition sets `partLabels m` / normalized weights `partWeight n m`, the `y`-rough partition
  set `roughPartitions n y`, and the random-factorization comparison measure
  `Λ_n(m) = n * ∏_{j > y} (j^{m_j} m_j!)⁻¹` (`modelMeasure`), proving `Λ_n(p₁) = 1` identically
  for every `n ≥ 1`.
- **Section 2**: Monic prime factor extraction `monicPrimeFactors`, the empirical pair measure
  `empiricalPairMeasure` built directly on `OddTwin.AsymmetricRough.pairSum`, the directed
  discrepancy `directedRoughDiscrepancy`, and the symmetrized discrepancy `roughDiscrepancy`,
  together with full bilinearity, rough-multiset congruence, and the exact affine-swap identity
  `directedRoughDiscrepancy κ n slope h g f = directedRoughDiscrepancy κ n slope⁻¹ (invShift slope h) f g`
  (showing `singularSeries F (invShift slope h) = singularSeries F h`).
- **Section 3**: Exact concrete partition functions for every §3.3 mark (`p1`, `char3U0`,
  `char3TLow`, `char3ZL`, `char3ZH`, `char3ZL1a`, `char3ZL1b`, `char3THigh`, `constOne`,
  `zeroSign`, `cutoffSigned`, `signedCutoff`, `minDeleted1a`, `minDeleted1b`), unconditional
  proofs of all 5 bilinear identities (`roughD_symm`, `roughD_prime_split_left`, `roughD_ZL_split`,
  `roughD_subrange1a_decomp`, `roughD_subrange1b_decomp`), the collision-free concrete tag type
  `ConcreteChar3MarkTag`, and the explicit counterexample `char3U0_ne_char3TLow` documenting the
  tag collision on `Char3ClosureAssembly.Char3MarkTag.unsignedLow (9 / 20)`.
- **Section 4**: Exact finite-degree prime-pair bridge (eq. (2.2)) and its uniform asymptotic
  consequence `roughD_prime_pair_bridge`, unconditionally for every finite field with `2 < |F|`.
- **Section 5**: Concrete closure assembly `concrete_char3_E_eq_zero` reducing `OddTwin.E F = 0`
  (for every finite field `F` of characteristic 3) strictly to the 6 remaining genuine analytic
  estimates (#8–#13) on `directedRoughDiscrepancy`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs.Char3
open OddTwin.Char3ClosureAssembly

namespace OddTwin.RoughDiscrepancy

noncomputable section

/-! ## Section 1: Canonical labelled partitions and random-factorization measure `Λ_n` -/

section PartitionModel

/-- The integer roughness cutoff `y = min ⌊κ n⌋ (n - 1)`.
For every `0 ≤ κ < 1` and `n ≥ 1`, this equals `⌊κ n⌋` literally; capping at `n - 1` keeps
`y < n` unconditionally for all `κ : ℝ` and `n ≥ 1`, ensuring `p₁` is always supported on
`Rough F n y` and `Λ_n(p₁) = 1` for every `κ > 0`. -/
def roughCutoff (κ : ℝ) (n : ℕ) : ℕ :=
  min (Nat.floor (κ * (n : ℝ))) (n - 1)

theorem roughCutoff_lt {κ : ℝ} {n : ℕ} (hn : 0 < n) : roughCutoff κ n < n :=
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)

theorem roughCutoff_eq_floor {κ : ℝ} {n : ℕ} (hκ1 : κ < 1) (hn : 0 < n) :
    roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := by
  unfold roughCutoff
  apply min_eq_left
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : κ * (n : ℝ) < (n : ℝ) := by nlinarith
  have hfloor_lt : Nat.floor (κ * (n : ℝ)) < n := by
    by_cases h0 : 0 ≤ κ * (n : ℝ)
    · exact (Nat.floor_lt h0).mpr hlt
    · rw [Nat.floor_of_nonpos (le_of_not_ge h0)]
      exact hn
  omega

/-- Canonical finite label set for a degree multiset `m : Multiset ℕ`: each part `d ∈ m` of
multiplicity `c = m.count d` is assigned distinct labelled positions `(d, 0), …, (d, c - 1)`. -/
def partLabels (m : Multiset ℕ) : Finset (ℕ × ℕ) :=
  m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d, i)

theorem mem_partLabels {m : Multiset ℕ} {x : ℕ × ℕ} :
    x ∈ partLabels m ↔ x.1 ∈ m ∧ x.2 < m.count x.1 := by
  simp only [partLabels, mem_biUnion, Multiset.mem_toFinset, mem_image, mem_range]
  constructor
  · rintro ⟨d, hd, i, hi, hEq⟩
    cases hEq
    exact ⟨hd, hi⟩
  · rintro ⟨hd, hi⟩
    exact ⟨x.1, hd, x.2, hi, Prod.ext rfl rfl⟩

theorem card_partLabels (m : Multiset ℕ) : (partLabels m).card = m.card := by
  unfold partLabels
  rw [Finset.card_biUnion]
  · calc
      ∑ d ∈ m.toFinset, ((Finset.range (m.count d)).image fun i => (d, i)).card
        = ∑ d ∈ m.toFinset, m.count d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_range]
      _ = m.card := Multiset.toFinset_sum_count_eq m
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases mem_image.mp hx₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Normalized degree weight `d / n` on the canonical labelled positions of a multiset `m`. -/
def partWeight (n : ℕ) (m : Multiset ℕ) (x : ↥(partLabels m)) : ℝ :=
  (x.1.1 : ℝ) / (n : ℝ)

theorem partWeight_pos {n : ℕ} {m : Multiset ℕ} (hn : 0 < n) (hpos : ∀ d ∈ m, 0 < d)
    (x : ↥(partLabels m)) : 0 < partWeight n m x := by
  unfold partWeight
  have hx := (mem_partLabels.mp x.2).1
  exact div_pos (Nat.cast_pos.mpr (hpos x.1.1 hx)) (Nat.cast_pos.mpr hn)

theorem sum_partWeight {n : ℕ} {m : Multiset ℕ} (hn : 0 < n) (hsum : m.sum = n) :
    ∑ x : ↥(partLabels m), partWeight n m x = 1 := by
  have hsum_nat : (∑ x ∈ partLabels m, x.1) = m.sum := by
    unfold partLabels
    rw [Finset.sum_biUnion]
    · calc
        ∑ d ∈ m.toFinset, ∑ x ∈ (Finset.range (m.count d)).image (fun i => (d, i)), x.1
          = ∑ d ∈ m.toFinset, m.count d * d := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
            simp [Finset.sum_const]
        _ = m.sum := by
            simpa [smul_eq_mul] using (Finset.sum_multiset_count m).symm
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp hx₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    ∑ x : ↥(partLabels m), partWeight n m x
      = ∑ x ∈ partLabels m, ((x.1 : ℝ) / (n : ℝ)) := by
        simpa [partWeight] using (Finset.sum_coe_sort (partLabels m) (fun x => (x.1 : ℝ) / (n : ℝ)))
    _ = (∑ x ∈ partLabels m, (x.1 : ℝ)) / (n : ℝ) := (Finset.sum_div _ _ _).symm
    _ = ((∑ x ∈ partLabels m, x.1 : ℕ) : ℝ) / (n : ℝ) := by rw [Nat.cast_sum]
    _ = (n : ℝ) / (n : ℝ) := by rw [hsum_nat, hsum]
    _ = 1 := div_self hn0

/-- The finite set of `y`-rough partitions of `n`: partitions whose parts are all `> y`. -/
def roughPartitions (n y : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n (fun j => y < j)

theorem mem_roughPartitions {n y : ℕ} {m : Nat.Partition n} :
    m ∈ roughPartitions n y ↔ ∀ j ∈ m.parts, y < j := by
  simp [roughPartitions, Nat.Partition.restricted]

/-- The random-factorization comparison weight `Λ_n(m) = n * ∏_{j > y} 1 / (j^{m_j} * m_j!)`
from equation (2.1) of `main.tex`. Since parts not appearing in `m` have `m_j = 0` and
contribute `1 / (j^0 * 0!) = 1`, the product over `m.parts.toFinset` is exact. -/
def lambdaWeight (n : ℕ) (m : Nat.Partition n) : ℝ :=
  (n : ℝ) * ∏ j ∈ m.parts.toFinset,
    ((j : ℝ) ^ (m.parts.count j) * (Nat.factorial (m.parts.count j) : ℝ))⁻¹

theorem lambdaWeight_zero (m : Nat.Partition 0) : lambdaWeight 0 m = 0 := by
  simp [lambdaWeight]

theorem lambdaWeight_indiscrete {n : ℕ} (hn : 0 < n) :
    lambdaWeight n (Nat.Partition.indiscrete n) = 1 := by
  have hn0 : n ≠ 0 := hn.ne'
  have hparts : (Nat.Partition.indiscrete n).parts = {n} := Nat.Partition.indiscrete_parts hn0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  simp [lambdaWeight, hparts, mul_inv_cancel₀ hnR]

theorem indiscrete_mem_roughPartitions {n y : ℕ} (hn : 0 < n) (hy : y < n) :
    Nat.Partition.indiscrete n ∈ roughPartitions n y := by
  rw [mem_roughPartitions, Nat.Partition.indiscrete_parts hn.ne']
  intro j hj
  rw [Multiset.mem_singleton.mp hj]
  exact hy

theorem partition_card_one_iff {n : ℕ} (hn : 0 < n) (m : Nat.Partition n) :
    m.parts.card = 1 ↔ m = Nat.Partition.indiscrete n := by
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
    have han : a = n := by
      have hs := m.parts_sum
      rw [ha, Multiset.sum_singleton] at hs
      exact hs
    ext
    rw [ha, han, Nat.Partition.indiscrete_parts hn.ne']
  · rintro rfl
    rw [Nat.Partition.indiscrete_parts hn.ne', Multiset.card_singleton]

/-- Expectation of a degree-type functional `f : Multiset ℕ → ℝ` under the random-partition
comparison measure `Λ_n` at roughness cutoff `roughCutoff κ n`. -/
def modelMeasure (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) : ℝ :=
  ∑ m ∈ roughPartitions n (roughCutoff κ n), lambdaWeight n m * f m.parts

theorem modelMeasure_zero (κ : ℝ) (f : Multiset ℕ → ℝ) : modelMeasure κ 0 f = 0 := by
  unfold modelMeasure
  exact Finset.sum_eq_zero fun m _ => by rw [lambdaWeight_zero, zero_mul]

theorem modelMeasure_add (κ : ℝ) (n : ℕ) (f₁ f₂ : Multiset ℕ → ℝ) :
    modelMeasure κ n (fun m => f₁ m + f₂ m) = modelMeasure κ n f₁ + modelMeasure κ n f₂ := by
  unfold modelMeasure
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem modelMeasure_const_mul (κ : ℝ) (n : ℕ) (c : ℝ) (f : Multiset ℕ → ℝ) :
    modelMeasure κ n (fun m => c * f m) = c * modelMeasure κ n f := by
  unfold modelMeasure
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem modelMeasure_congr {κ : ℝ} {n : ℕ} {f₁ f₂ : Multiset ℕ → ℝ}
    (h : 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, roughCutoff κ n < d) → f₁ m = f₂ m) :
    modelMeasure κ n f₁ = modelMeasure κ n f₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [modelMeasure_zero, modelMeasure_zero]
  · unfold modelMeasure
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [h hn m.parts m.parts_sum (mem_roughPartitions.mp hm)]

/-- Single-part (prime) indicator `p₁` evaluated on a degree multiset via `OddTwin.Mark.p1`. -/
def p1Type (m : Multiset ℕ) : ℝ :=
  OddTwin.Mark.p1 ↥(partLabels m)

theorem p1Type_eq_ite (m : Multiset ℕ) : p1Type m = if m.card = 1 then 1 else 0 := by
  unfold p1Type OddTwin.Mark.p1
  rw [Fintype.card_coe, card_partLabels]

/-- Exact random-partition normalization `Λ_n(p₁) = 1` for every `n ≥ 1` and every `κ : ℝ`. -/
theorem modelMeasure_p1 {κ : ℝ} {n : ℕ} (hn : 0 < n) :
    modelMeasure κ n p1Type = 1 := by
  unfold modelMeasure
  have hmem := indiscrete_mem_roughPartitions hn (roughCutoff_lt (κ := κ) hn)
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete n)]
  · rw [lambdaWeight_indiscrete hn, p1Type_eq_ite,
      (partition_card_one_iff hn _).mpr rfl, ite_eq_left rfl, mul_one]
  · intro m _ hne
    rw [p1Type_eq_ite, ite_eq_right (mt (partition_card_one_iff hn m).mp hne), mul_zero]
  · intro hnot
    exact absurd hmem hnot

end PartitionModel

/-! ## Section 2: Monic prime factors, empirical pair measure `M_κ`, and discrepancy `D_κ` -/

section ConcreteDiscrepancy

variable {F : Type*} [Field F]

/-- The finite set of monic irreducible polynomial factors of `f` (empty when `f = 0`). -/
def monicPrimeFactors (f : F[X]) : Finset (MonicPrime F) :=
  (AsymmetricRough.factorSet f).attach.image fun p =>
    if h : p.1.Monic ∧ Irreducible p.1 then ⟨p.1, h⟩
    else ⟨X, monic_X, irreducible_X⟩

theorem prod_factorSet_eq {f : F[X]} (hm : f.Monic) (hsq : Squarefree f) :
    (∏ p ∈ AsymmetricRough.factorSet f, p) = f := by
  have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
  calc
    (∏ p ∈ AsymmetricRough.factorSet f, p)
      = (AsymmetricRough.factorSet f).val.prod := by simp [Finset.prod_val]
    _ = (normalizedFactors f).prod := by
        unfold AsymmetricRough.factorSet
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    _ = f := by
        rw [prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self]

theorem factorDegreeType_sum_of_rough {n y : ℕ} {f : F[X]} (hf : f ∈ Rough F n y) :
    (AsymmetricRough.factorDegreeType f).sum = n := by
  have hm := hf.1.1
  have hsq := hf.2.1
  have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
  have hfp : ∀ p ∈ AsymmetricRough.factorSet f, p.Monic := fun p hp =>
    ((AsymmetricRough.mem_factorSet hm.ne_zero).mp hp).2.1
  calc
    (AsymmetricRough.factorDegreeType f).sum
      = ((AsymmetricRough.factorSet f).val.map Polynomial.natDegree).sum := by
        unfold AsymmetricRough.factorDegreeType AsymmetricRough.factorSet
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    _ = ∑ p ∈ AsymmetricRough.factorSet f, p.natDegree := rfl
    _ = (∏ p ∈ AsymmetricRough.factorSet f, p).natDegree :=
        (natDegree_prod_of_monic _ _ hfp).symm
    _ = f.natDegree := by rw [prod_factorSet_eq hm hsq]
    _ = n := hf.1.2

theorem factorDegreeType_gt_of_rough {n y : ℕ} {f : F[X]} (hf : f ∈ Rough F n y) :
    ∀ d ∈ AsymmetricRough.factorDegreeType f, y < d := by
  intro d hd
  rcases Multiset.mem_map.mp hd with ⟨p, hp, rfl⟩
  have hmem := (AsymmetricRough.mem_rough_iff_factors n y).mp hf
  exact hmem.2.2 p (Multiset.mem_toFinset.mpr hp)

theorem factorDegreeType_pos_of_rough {n y : ℕ} {f : F[X]} (hf : f ∈ Rough F n y) :
    ∀ d ∈ AsymmetricRough.factorDegreeType f, 0 < d :=
  fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le y) (factorDegreeType_gt_of_rough hf d hd)

theorem monicPrimeFactors_degreeMap {f : F[X]} (hm : f.Monic) (hsq : Squarefree f) :
    (monicPrimeFactors f).val.map (fun π : MonicPrime F => π.1.natDegree) =
      AsymmetricRough.factorDegreeType f := by
  have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
  have hinj : Function.Injective (fun p : ↥(AsymmetricRough.factorSet f) =>
      if h : p.1.Monic ∧ Irreducible p.1 then (⟨p.1, h⟩ : MonicPrime F)
      else ⟨X, monic_X, irreducible_X⟩) := by
    intro p q hEq
    have hp := (AsymmetricRough.mem_factorSet hm.ne_zero).mp p.2
    have hq := (AsymmetricRough.mem_factorSet hm.ne_zero).mp q.2
    have h1 : p.1.Monic ∧ Irreducible p.1 := ⟨hp.2.1, hp.1⟩
    have h2 : q.1.Monic ∧ Irreducible q.1 := ⟨hq.2.1, hq.1⟩
    simp only [dite_eq_left h1, dite_eq_left h2, Subtype.mk.injEq] at hEq
    exact Subtype.ext hEq
  have hval : (monicPrimeFactors f).val =
      (AsymmetricRough.factorSet f).attach.val.map (fun p =>
        if h : p.1.Monic ∧ Irreducible p.1 then (⟨p.1, h⟩ : MonicPrime F)
        else ⟨X, monic_X, irreducible_X⟩) := by
    unfold monicPrimeFactors
    rw [Finset.image_val_of_injOn (fun a _ b _ h => hinj h)]
  rw [hval, Multiset.map_map]
  have hcongr : ∀ p ∈ (AsymmetricRough.factorSet f).attach.val,
      ((fun π : MonicPrime F => π.1.natDegree) ∘ fun p : ↥(AsymmetricRough.factorSet f) =>
        if h : p.1.Monic ∧ Irreducible p.1 then (⟨p.1, h⟩ : MonicPrime F)
        else ⟨X, monic_X, irreducible_X⟩) p = p.1.natDegree := by
    intro p _
    have hp := (AsymmetricRough.mem_factorSet hm.ne_zero).mp p.2
    have h1 : p.1.Monic ∧ Irreducible p.1 := ⟨hp.2.1, hp.1⟩
    simp [h1]
  rw [Multiset.map_congr rfl hcongr]
  have hattach : ((AsymmetricRough.factorSet f).attach.val.map fun p => p.1.natDegree) =
      (AsymmetricRough.factorSet f).val.map Polynomial.natDegree := by
    rw [Finset.attach_val]
    change Multiset.map (Polynomial.natDegree ∘ Subtype.val) (AsymmetricRough.factorSet f).val.attach = _
    rw [← Multiset.map_map, Multiset.attach_map_val]
  rw [hattach]
  unfold AsymmetricRough.factorDegreeType AsymmetricRough.factorSet
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

variable (F) [Fintype F]

/-- Empirical normalized pair measure `M_κ(f, g)` for arbitrary functions on `Finset (MonicPrime F)`
over `X ∈ M F n`, `Y = affine F slope h X` with `X, Y ∈ Rough F n y` and `Squarefree (X * Y)`,
normalized by `n^2 / (q^n * singularSeries F h)` as in equation (2.1). -/
def empiricalPrimeFactorMeasure (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g : Finset (MonicPrime F) → ℝ) : ℝ :=
  (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h) *
    AsymmetricRough.pairSum n (roughCutoff κ n) (roughCutoff κ n) slope h
      (fun X Y => f (monicPrimeFactors X) * g (monicPrimeFactors Y))

/-- Empirical normalized pair measure `M_κ(f, g)` for degree-type functions `f, g : Multiset ℕ → ℝ`,
built directly on `OddTwin.AsymmetricRough.pairSum`. -/
def empiricalPairMeasure (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g : Multiset ℕ → ℝ) : ℝ :=
  (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h) *
    AsymmetricRough.pairSum n (roughCutoff κ n) (roughCutoff κ n) slope h
      (fun X Y => f (AsymmetricRough.factorDegreeType X) * g (AsymmetricRough.factorDegreeType Y))

theorem empiricalPrimeFactorMeasure_eq_empiricalPairMeasure (κ : ℝ) (n : ℕ) (slope : Fˣ)
    (h : F[X]) (f g : Multiset ℕ → ℝ) :
    empiricalPrimeFactorMeasure F κ n slope h
        (fun S => f (S.val.map fun π => π.1.natDegree))
        (fun S => g (S.val.map fun π => π.1.natDegree)) =
      empiricalPairMeasure F κ n slope h f g := by
  unfold empiricalPrimeFactorMeasure empiricalPairMeasure AsymmetricRough.pairSum
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only
  split_ifs with hcond
  · rw [monicPrimeFactors_degreeMap hcond.1.1.1 hcond.1.2.1,
      monicPrimeFactors_degreeMap hcond.2.1.1.1 hcond.2.1.2.1]
  · rfl

theorem empiricalPairMeasure_zero (κ : ℝ) (slope : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) :
    empiricalPairMeasure F κ 0 slope h f g = 0 := by
  simp [empiricalPairMeasure]

theorem empiricalPairMeasure_add_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f₁ f₂ g : Multiset ℕ → ℝ) :
    empiricalPairMeasure F κ n slope h (fun m => f₁ m + f₂ m) g =
      empiricalPairMeasure F κ n slope h f₁ g + empiricalPairMeasure F κ n slope h f₂ g := by
  unfold empiricalPairMeasure AsymmetricRough.pairSum
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only
  split_ifs <;> ring

theorem empiricalPairMeasure_add_right (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g₁ g₂ : Multiset ℕ → ℝ) :
    empiricalPairMeasure F κ n slope h f (fun m => g₁ m + g₂ m) =
      empiricalPairMeasure F κ n slope h f g₁ + empiricalPairMeasure F κ n slope h f g₂ := by
  unfold empiricalPairMeasure AsymmetricRough.pairSum
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only
  split_ifs <;> ring

theorem empiricalPairMeasure_const_mul_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (c : ℝ) (f g : Multiset ℕ → ℝ) :
    empiricalPairMeasure F κ n slope h (fun m => c * f m) g =
      c * empiricalPairMeasure F κ n slope h f g := by
  unfold empiricalPairMeasure AsymmetricRough.pairSum
  have hsum : (∑ A : M F n,
      if (A : F[X]) ∈ Rough F n (roughCutoff κ n) ∧
          affine F slope h (A : F[X]) ∈ Rough F n (roughCutoff κ n) ∧
          Squarefree ((A : F[X]) * affine F slope h (A : F[X])) then
        c * f (AsymmetricRough.factorDegreeType (A : F[X])) *
          g (AsymmetricRough.factorDegreeType (affine F slope h (A : F[X])))
      else 0) =
    c * ∑ A : M F n,
      if (A : F[X]) ∈ Rough F n (roughCutoff κ n) ∧
          affine F slope h (A : F[X]) ∈ Rough F n (roughCutoff κ n) ∧
          Squarefree ((A : F[X]) * affine F slope h (A : F[X])) then
        f (AsymmetricRough.factorDegreeType (A : F[X])) *
          g (AsymmetricRough.factorDegreeType (affine F slope h (A : F[X])))
      else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> ring
  dsimp only
  rw [hsum]
  ring

theorem empiricalPairMeasure_const_mul_right (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (c : ℝ) (f g : Multiset ℕ → ℝ) :
    empiricalPairMeasure F κ n slope h f (fun m => c * g m) =
      c * empiricalPairMeasure F κ n slope h f g := by
  unfold empiricalPairMeasure AsymmetricRough.pairSum
  have hsum : (∑ A : M F n,
      if (A : F[X]) ∈ Rough F n (roughCutoff κ n) ∧
          affine F slope h (A : F[X]) ∈ Rough F n (roughCutoff κ n) ∧
          Squarefree ((A : F[X]) * affine F slope h (A : F[X])) then
        f (AsymmetricRough.factorDegreeType (A : F[X])) *
          (c * g (AsymmetricRough.factorDegreeType (affine F slope h (A : F[X]))))
      else 0) =
    c * ∑ A : M F n,
      if (A : F[X]) ∈ Rough F n (roughCutoff κ n) ∧
          affine F slope h (A : F[X]) ∈ Rough F n (roughCutoff κ n) ∧
          Squarefree ((A : F[X]) * affine F slope h (A : F[X])) then
        f (AsymmetricRough.factorDegreeType (A : F[X])) *
          g (AsymmetricRough.factorDegreeType (affine F slope h (A : F[X])))
      else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> ring
  dsimp only
  rw [hsum]
  ring

theorem empiricalPairMeasure_congr_left {κ : ℝ} {n : ℕ} {slope : Fˣ} {h : F[X]}
    {f₁ f₂ g : Multiset ℕ → ℝ}
    (hf : 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, roughCutoff κ n < d) → f₁ m = f₂ m) :
    empiricalPairMeasure F κ n slope h f₁ g = empiricalPairMeasure F κ n slope h f₂ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empiricalPairMeasure_zero, empiricalPairMeasure_zero]
  · unfold empiricalPairMeasure AsymmetricRough.pairSum
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    split_ifs with hcond
    · rw [hf hn _ (factorDegreeType_sum_of_rough hcond.1) (factorDegreeType_gt_of_rough hcond.1)]
    · rfl

theorem empiricalPairMeasure_congr_right {κ : ℝ} {n : ℕ} {slope : Fˣ} {h : F[X]}
    {f g₁ g₂ : Multiset ℕ → ℝ}
    (hg : 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, roughCutoff κ n < d) → g₁ m = g₂ m) :
    empiricalPairMeasure F κ n slope h f g₁ = empiricalPairMeasure F κ n slope h f g₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empiricalPairMeasure_zero, empiricalPairMeasure_zero]
  · unfold empiricalPairMeasure AsymmetricRough.pairSum
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    split_ifs with hcond
    · rw [hg hn _ (factorDegreeType_sum_of_rough hcond.2.1) (factorDegreeType_gt_of_rough hcond.2.1)]
    · rfl

/-- The directed empirical-minus-model discrepancy `D_κ^dir(f, g) = M_κ(f, g) - Λ_n(f) Λ_n(g)`
from equation (2.1) of `main.tex`. -/
def directedRoughDiscrepancy (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g : Multiset ℕ → ℝ) : ℝ :=
  empiricalPairMeasure F κ n slope h f g - modelMeasure κ n f * modelMeasure κ n g

/-- The symmetrized empirical-minus-model discrepancy
`D_κ(f, g) = (D_κ^dir(f, g) + D_κ^dir(g, f)) / 2`.
It agrees identically with `directedRoughDiscrepancy` on the diagonal `f = g` (in particular for
`D_κ(p₁, p₁)`), is manifestly symmetric and bilinear for all `(κ, n, slope, h)`, and inherits
every uniform bound from `directedRoughDiscrepancy` via the exact affine swap `invShift`. -/
def roughDiscrepancy (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g : Multiset ℕ → ℝ) : ℝ :=
  (directedRoughDiscrepancy F κ n slope h f g + directedRoughDiscrepancy F κ n slope h g f) / 2

theorem directedRoughDiscrepancy_add_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f₁ f₂ g : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h (fun m => f₁ m + f₂ m) g =
      directedRoughDiscrepancy F κ n slope h f₁ g + directedRoughDiscrepancy F κ n slope h f₂ g := by
  unfold directedRoughDiscrepancy
  rw [empiricalPairMeasure_add_left, modelMeasure_add]
  ring

theorem directedRoughDiscrepancy_add_right (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g₁ g₂ : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h f (fun m => g₁ m + g₂ m) =
      directedRoughDiscrepancy F κ n slope h f g₁ + directedRoughDiscrepancy F κ n slope h f g₂ := by
  unfold directedRoughDiscrepancy
  rw [empiricalPairMeasure_add_right, modelMeasure_add]
  ring

theorem directedRoughDiscrepancy_const_mul_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (c : ℝ) (f g : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h (fun m => c * f m) g =
      c * directedRoughDiscrepancy F κ n slope h f g := by
  unfold directedRoughDiscrepancy
  rw [empiricalPairMeasure_const_mul_left, modelMeasure_const_mul]
  ring

theorem directedRoughDiscrepancy_const_mul_right (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (c : ℝ) (f g : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h f (fun m => c * g m) =
      c * directedRoughDiscrepancy F κ n slope h f g := by
  unfold directedRoughDiscrepancy
  rw [empiricalPairMeasure_const_mul_right, modelMeasure_const_mul]
  ring

theorem directedRoughDiscrepancy_congr_left {κ : ℝ} {n : ℕ} {slope : Fˣ} {h : F[X]}
    {f₁ f₂ g : Multiset ℕ → ℝ}
    (hf : 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, roughCutoff κ n < d) → f₁ m = f₂ m) :
    directedRoughDiscrepancy F κ n slope h f₁ g = directedRoughDiscrepancy F κ n slope h f₂ g := by
  unfold directedRoughDiscrepancy
  rw [empiricalPairMeasure_congr_left F hf, modelMeasure_congr hf]

theorem directedRoughDiscrepancy_congr_right {κ : ℝ} {n : ℕ} {slope : Fˣ} {h : F[X]}
    {f g₁ g₂ : Multiset ℕ → ℝ}
    (hg : 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, roughCutoff κ n < d) → g₁ m = g₂ m) :
    directedRoughDiscrepancy F κ n slope h f g₁ = directedRoughDiscrepancy F κ n slope h f g₂ := by
  unfold directedRoughDiscrepancy
  rw [empiricalPairMeasure_congr_right F hg, modelMeasure_congr hg]

theorem roughDiscrepancy_symm (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h f g = roughDiscrepancy F κ n slope h g f := by
  unfold roughDiscrepancy
  ring

theorem roughDiscrepancy_diag (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h f f = directedRoughDiscrepancy F κ n slope h f f := by
  unfold roughDiscrepancy
  ring

theorem roughDiscrepancy_add_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f₁ f₂ g : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h (fun m => f₁ m + f₂ m) g =
      roughDiscrepancy F κ n slope h f₁ g + roughDiscrepancy F κ n slope h f₂ g := by
  unfold roughDiscrepancy
  rw [directedRoughDiscrepancy_add_left, directedRoughDiscrepancy_add_right]
  ring

theorem roughDiscrepancy_add_right (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g₁ g₂ : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h f (fun m => g₁ m + g₂ m) =
      roughDiscrepancy F κ n slope h f g₁ + roughDiscrepancy F κ n slope h f g₂ := by
  unfold roughDiscrepancy
  rw [directedRoughDiscrepancy_add_right, directedRoughDiscrepancy_add_left]
  ring

theorem roughDiscrepancy_const_mul_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (c : ℝ) (f g : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h (fun m => c * f m) g =
      c * roughDiscrepancy F κ n slope h f g := by
  unfold roughDiscrepancy
  rw [directedRoughDiscrepancy_const_mul_left, directedRoughDiscrepancy_const_mul_right]
  ring

theorem roughDiscrepancy_const_mul_right (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (c : ℝ) (f g : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h f (fun m => c * g m) =
      c * roughDiscrepancy F κ n slope h f g := by
  unfold roughDiscrepancy
  rw [directedRoughDiscrepancy_const_mul_right, directedRoughDiscrepancy_const_mul_left]
  ring

theorem roughDiscrepancy_congr_left {κ : ℝ} {n : ℕ} {slope : Fˣ} {h : F[X]}
    {f₁ f₂ g : Multiset ℕ → ℝ}
    (hf : 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, roughCutoff κ n < d) → f₁ m = f₂ m) :
    roughDiscrepancy F κ n slope h f₁ g = roughDiscrepancy F κ n slope h f₂ g := by
  unfold roughDiscrepancy
  rw [directedRoughDiscrepancy_congr_left F hf, directedRoughDiscrepancy_congr_right F hf]

theorem roughDiscrepancy_congr_right {κ : ℝ} {n : ℕ} {slope : Fˣ} {h : F[X]}
    {f g₁ g₂ : Multiset ℕ → ℝ}
    (hg : 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, roughCutoff κ n < d) → g₁ m = g₂ m) :
    roughDiscrepancy F κ n slope h f g₁ = roughDiscrepancy F κ n slope h f g₂ := by
  unfold roughDiscrepancy
  rw [directedRoughDiscrepancy_congr_right F hg, directedRoughDiscrepancy_congr_left F hg]

/-! ### Exact affine swap `X ↔ Y` and singular-series invariance -/

/-- The inverse affine shift `h' = -slope⁻¹ * h` satisfying
`affine F slope⁻¹ (invShift slope h) (affine F slope h X) = X`. -/
def invShift (slope : Fˣ) (h : F[X]) : F[X] :=
  -C ((slope⁻¹ : Fˣ) : F) * h

omit [Fintype F] in
theorem affine_invShift_cancel (slope : Fˣ) (h X : F[X]) :
    affine F slope⁻¹ (invShift F slope h) (affine F slope h X) = X := by
  unfold affine invShift
  calc
    C ((slope⁻¹ : Fˣ) : F) * (C (slope : F) * X + h) + -C ((slope⁻¹ : Fˣ) : F) * h
      = (C ((slope⁻¹ : Fˣ) : F) * C (slope : F)) * X := by ring
    _ = C (((slope⁻¹ * slope : Fˣ) : F)) * X := by rw [← map_mul, Units.val_mul]
    _ = X := by simp

omit [Fintype F] in
theorem invShift_admissible {n : ℕ} {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) :
    invShift F slope h ∈ admissibleShift F n slope⁻¹ := by
  have hcne : (-((slope⁻¹ : Fˣ) : F)) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)
  constructor
  · unfold invShift
    rw [← map_neg]
    exact mul_ne_zero (C_ne_zero.mpr hcne) hh.1
  · have hEq : invShift F slope h - C (1 - ((slope⁻¹ : Fˣ) : F)) * X ^ n =
        (-((slope⁻¹ : Fˣ) : F)) • (h - C (1 - (slope : F)) * X ^ n) := by
      rw [← C_mul']
      unfold invShift
      have hmul : -((slope⁻¹ : Fˣ) : F) * (1 - (slope : F)) = 1 - ((slope⁻¹ : Fˣ) : F) := by
        have hs : ((slope⁻¹ : Fˣ) : F) * (slope : F) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        linear_combination hs
      calc
        -C ((slope⁻¹ : Fˣ) : F) * h - C (1 - ((slope⁻¹ : Fˣ) : F)) * X ^ n
          = -C ((slope⁻¹ : Fˣ) : F) * h - C (-((slope⁻¹ : Fˣ) : F) * (1 - (slope : F))) * X ^ n := by
            rw [hmul]
        _ = C (-((slope⁻¹ : Fˣ) : F)) * (h - C (1 - (slope : F)) * X ^ n) := by
            rw [map_neg, map_mul, map_neg]
            ring
    rw [hEq]
    exact (V F n).smul_mem _ hh.2

theorem singularLocalFactor_invShift (slope : Fˣ) (h : F[X]) (π : MonicPrime F) :
    singularLocalFactor F (invShift F slope h) π = singularLocalFactor F h π := by
  have hu : IsUnit (C (-((slope⁻¹ : Fˣ) : F))) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (Units.ne_zero _)))
  have hdvd : π.val ∣ invShift F slope h ↔ π.val ∣ h := by
    unfold invShift
    rw [← map_neg]
    exact hu.dvd_mul_left
  simp only [singularLocalFactor, hdvd]

theorem singularSeries_invShift (slope : Fˣ) (h : F[X]) :
    singularSeries F (invShift F slope h) = singularSeries F h := by
  unfold singularSeries
  exact tprod_congr (singularLocalFactor_invShift F slope h)

theorem pairSum_swap {n yL yR : ℕ} {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) (w : F[X] → F[X] → ℝ) :
    AsymmetricRough.pairSum n yL yR slope h (fun X Y => w Y X) =
      AsymmetricRough.pairSum n yR yL slope⁻¹ (invShift F slope h) w := by
  unfold AsymmetricRough.pairSum
  let e : M F n ≃ M F n := OddTwin.affineMonicEquiv F hh
  symm
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun A _ => ?_
  have heA : (e A : F[X]) = affine F slope h A.val := rfl
  have hback : affine F slope⁻¹ (invShift F slope h) (e A : F[X]) = A.val := by
    rw [heA, affine_invShift_cancel]
  dsimp only
  rw [hback, heA]
  have hiff :
      (affine F slope h A.val ∈ Rough F n yR ∧ A.val ∈ Rough F n yL ∧
        Squarefree (affine F slope h A.val * A.val)) ↔
      (A.val ∈ Rough F n yL ∧ affine F slope h A.val ∈ Rough F n yR ∧
        Squarefree (A.val * affine F slope h A.val)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, mul_comm (affine F slope h A.val) A.val ▸ h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1, mul_comm A.val (affine F slope h A.val) ▸ h3⟩
  simp only [hiff]

theorem directedRoughDiscrepancy_swap {κ : ℝ} {n : ℕ} {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) (f g : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h g f =
      directedRoughDiscrepancy F κ n slope⁻¹ (invShift F slope h) f g := by
  unfold directedRoughDiscrepancy empiricalPairMeasure
  rw [singularSeries_invShift F slope h, mul_comm (modelMeasure κ n g)]
  have hps := pairSum_swap F (yL := roughCutoff κ n) (yR := roughCutoff κ n) hh
    (fun X Y => f (AsymmetricRough.factorDegreeType X) * g (AsymmetricRough.factorDegreeType Y))
  have hmul : (fun X Y : F[X] => g (AsymmetricRough.factorDegreeType X) *
      f (AsymmetricRough.factorDegreeType Y)) =
      (fun X Y : F[X] => f (AsymmetricRough.factorDegreeType Y) *
        g (AsymmetricRough.factorDegreeType X)) := by
    funext X Y; ring
  rw [hmul, hps]

/-- Any uniform `o^*(1)` vanishing bound for `directedRoughDiscrepancy` transfers with the exact
same `(ε, κ₀)` to the symmetrized `roughDiscrepancy`. -/
theorem vanishesUniformly_roughDiscrepancy_of_directed (f g : ℕ → Multiset ℕ → ℝ)
    (hdir : VanishesUniformly (F := F)
      (fun κ n slope h => directedRoughDiscrepancy F κ n slope h (f n) (g n))) :
    VanishesUniformly (F := F)
      (fun κ n slope h => roughDiscrepancy F κ n slope h (f n) (g n)) := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := hdir ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  have h1 := hn slope h hh
  have h2 := hn slope⁻¹ (invShift F slope h) (invShift_admissible F hh)
  unfold roughDiscrepancy
  rw [directedRoughDiscrepancy_swap F hh (f n) (g n)]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have htri := abs_add_le
    (directedRoughDiscrepancy F κ n slope h (f n) (g n))
    (directedRoughDiscrepancy F κ n slope⁻¹ (invShift F slope h) (f n) (g n))
  linarith

end ConcreteDiscrepancy

/-! ## Section 3: Concrete §3.3 marks, all 6 Group-I algebraic fields, and tag collision witness -/

section AlgebraicFields

/-- Concrete §3.3 unsigned mark `U⁰(w) = ∑_{mass ≤ 9/20} μ(S) (1 - mass(S))`. -/
def char3U0Type (n : ℕ) (m : Multiset ℕ) : ℝ :=
  Char3ClosureAssembly.char3U0 (partWeight n m)

/-- Concrete §3.3 low unsigned part of `T`: `T_low(w) = ∑_{mass ≤ 9/20} μ(S)`. -/
def char3TLowType (n : ℕ) (m : Multiset ℕ) : ℝ :=
  Char3ClosureAssembly.char3TLow (partWeight n m)

/-- Concrete §3.3 low signed mark `Z_L = ZRaw (0, 10/27] id`. -/
def char3ZLType (n : ℕ) (m : Multiset ℕ) : ℝ :=
  Char3ClosureAssembly.char3ZL (partWeight n m)

/-- Concrete §3.3 high signed mark `Z_H = ZRaw (10/27, 11/20) id`. -/
def char3ZHType (n : ℕ) (m : Multiset ℕ) : ℝ :=
  Char3ClosureAssembly.char3ZH (partWeight n m)

/-- Concrete §3.3 Subrange 1a signed mark `Z_{L,1a} = ZRaw (0, 17/50] id`. -/
def char3ZL1aType (n : ℕ) (m : Multiset ℕ) : ℝ :=
  Char3ClosureAssembly.char3ZL1a (partWeight n m)

/-- Concrete §3.3 Subrange 1b signed mark `Z_{L,1b} = ZRaw (17/50, 10/27] id`. -/
def char3ZL1bType (n : ℕ) (m : Multiset ℕ) : ℝ :=
  Char3ClosureAssembly.char3ZL1b (partWeight n m)

/-- Concrete §3.3 reflected high part of `T`: `T_high = Z [1/2, 11/20) 1`. -/
def char3THighType (n : ℕ) (m : Multiset ℕ) : ℝ :=
  Char3ClosureAssembly.char3THigh (partWeight n m)

/-- Constant unsigned weight `1` (corresponding to cutoff `0`). -/
def constOneType (_ : Multiset ℕ) : ℝ := 1

/-- Zero-mass signed weight `-μ(X) = -totalSign`. -/
def zeroSignType (m : Multiset ℕ) : ℝ :=
  -OddTwin.Mark.totalSign ↥(partLabels m)

/-- Unsigned cutoff sum `cutoffSigned w c = ∑_{0 < mass ≤ c} μ(S)`. -/
def cutoffSignedType (n : ℕ) (c : ℝ) (m : Multiset ℕ) : ℝ :=
  OddTwin.Mark.cutoffSigned (partWeight n m) c

/-- Signed complement of `cutoffSigned`: `-totalSign * cutoffSigned w c = ZRaw (0, c] (-1)`. -/
def signedCutoffType (n : ℕ) (c : ℝ) (m : Multiset ℕ) : ℝ :=
  -OddTwin.Mark.totalSign ↥(partLabels m) * OddTwin.Mark.cutoffSigned (partWeight n m) c

/-- Exact identity expressing `signedCutoffType` as a raw signed interval mark `ZRaw (0, c] (-1)`. -/
theorem signedCutoffType_eq_ZRaw (n : ℕ) (c : ℝ) (m : Multiset ℕ) :
    signedCutoffType n c m =
      Char3ClosureAssembly.ZRaw (partWeight n m) (Set.Ioc 0 c) (fun _ => -1) := by
  unfold signedCutoffType OddTwin.Mark.cutoffSigned Char3ClosureAssembly.ZRaw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Set.mem_Ioc]
  have hmc : mobiusSign sᶜ = totalSign ↥(partLabels m) * mobiusSign s := by
    have h1 : mobiusSign sᶜ * mobiusSign s = totalSign ↥(partLabels m) := by
      simp only [mobiusSign, totalSign, ← pow_add, Finset.card_compl_add_card, Finset.card_univ]
    have h2 : mobiusSign s * mobiusSign s = 1 := by
      rw [mobiusSign, ← mul_pow]; norm_num
    calc
      mobiusSign sᶜ = mobiusSign sᶜ * (mobiusSign s * mobiusSign s) := by rw [h2, mul_one]
      _ = totalSign ↥(partLabels m) * mobiusSign s := by rw [← mul_assoc, h1]
  by_cases h : 0 < mass (partWeight n m) s ∧ mass (partWeight n m) s ≤ c
  · rw [ite_eq_left h, ite_eq_left h, hmc]; ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Subrange 1a minimal-prime residual supported strictly on `∃ i, w i < 61/200`. -/
def minDeleted1aType (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∃ i : ↥(partLabels m), partWeight n m i < (61 / 200 : ℝ) then
    6 * OddTwin.Mark.p1 ↥(partLabels m) -
      (1 - OddTwin.Mark.totalSign ↥(partLabels m)) *
        (3 + OddTwin.Mark.cutoffSigned (partWeight n m) (79 / 200))
  else 0

/-- Subrange 1b minimal-prime residual supported strictly on `∃ i, w i < 41/162`. -/
def minDeleted1bType (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∃ i : ↥(partLabels m), partWeight n m i < (41 / 162 : ℝ) then
    3 * OddTwin.Mark.p1 ↥(partLabels m) -
      (OddTwin.Mark.T (partWeight n m) + 1 - OddTwin.Mark.totalSign ↥(partLabels m))
  else 0

/-- Explicit witness that `char3U0` and `char3TLow` are distinct partition functionals on
the uniform 3-part partition `(1/3, 1/3, 1/3)` (where all parts satisfy `1/3 ≥ 41/162`).
This machine-checks the tag collision on `Char3ClosureAssembly.Char3MarkTag.unsignedLow (9/20)`. -/
theorem char3U0_ne_char3TLow :
    let w : Fin 3 → ℝ := fun _ => 1 / 3
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, (41 / 162 : ℝ) ≤ w i) ∧
      Char3ClosureAssembly.char3U0 w = -1 ∧
      Char3ClosureAssembly.char3TLow w = -2 ∧
      Char3ClosureAssembly.char3U0 w ≠ Char3ClosureAssembly.char3TLow w := by
  intro w
  have hall : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hu0 : Char3ClosureAssembly.char3U0 w = -1 := by
    unfold Char3ClosureAssembly.char3U0
    rw [hall]
    norm_num (config := { decide := true }) [w, mass, mobiusSign, Finset.sum_insert]
  have htlow : Char3ClosureAssembly.char3TLow w = -2 := by
    unfold Char3ClosureAssembly.char3TLow
    rw [hall]
    norm_num (config := { decide := true }) [w, mass, mobiusSign, Finset.sum_insert]
  refine ⟨fun _ => by norm_num [w], ?_, fun _ => by norm_num [w], hu0, htlow, by linarith⟩
  simp [w]

/-! ### Pointwise §3.3 identities on rough degree multisets -/

theorem prime_split_pointwise {n : ℕ} {m : Multiset ℕ}
    (hn : 0 < n) (hsum : m.sum = n) (hpos : ∀ d ∈ m, 0 < d) :
    p1Type m = char3U0Type n m + char3ZLType n m + char3ZHType n m :=
  Char3ClosureAssembly.char3_prime_split_identity (partWeight n m)
    (partWeight_pos hn hpos) (sum_partWeight hn hsum)

theorem ZL_split_pointwise (n : ℕ) (m : Multiset ℕ) :
    char3ZLType n m = char3ZL1aType n m + char3ZL1bType n m :=
  Char3ClosureAssembly.char3_ZL_split_identity (partWeight n m)

theorem subrange1a_pointwise {n : ℕ} {m : Multiset ℕ}
    (hn : 0 < n) (hsum : m.sum = n) :
    6 * p1Type m =
      minDeleted1aType n m +
      3 * constOneType m +
      3 * zeroSignType m +
      cutoffSignedType n (79 / 200) m +
      signedCutoffType n (79 / 200) m := by
  have h := Char3ClosureAssembly.char3_first_cutoff_decomp (partWeight n m)
    (sum_partWeight hn hsum)
  unfold p1Type minDeleted1aType constOneType zeroSignType cutoffSignedType signedCutoffType
  linarith

theorem subrange1b_pointwise {n : ℕ} {m : Multiset ℕ}
    (hn : 0 < n) (hsum : m.sum = n) :
    3 * p1Type m =
      minDeleted1bType n m +
      char3TLowType n m +
      char3THighType n m +
      constOneType m +
      zeroSignType m := by
  have h := Char3ClosureAssembly.char3_second_cutoff_decomp (partWeight n m)
    (sum_partWeight hn hsum)
  unfold p1Type minDeleted1bType char3TLowType char3THighType constOneType zeroSignType
  linarith

/-! ### Unconditional Group-I algebraic identities on `directedRoughDiscrepancy` and `roughDiscrepancy` -/

variable (F : Type*) [Field F] [Fintype F]

theorem directedD_prime_split_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (g : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h p1Type g =
      directedRoughDiscrepancy F κ n slope h (char3U0Type n) g +
      directedRoughDiscrepancy F κ n slope h (char3ZLType n) g +
      directedRoughDiscrepancy F κ n slope h (char3ZHType n) g := by
  rw [← directedRoughDiscrepancy_add_left, ← directedRoughDiscrepancy_add_left]
  refine directedRoughDiscrepancy_congr_left F fun hn m hsum hgt => ?_
  exact prime_split_pointwise hn hsum (fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd))

theorem directedD_ZL_split (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h f (char3ZLType n) =
      directedRoughDiscrepancy F κ n slope h f (char3ZL1aType n) +
      directedRoughDiscrepancy F κ n slope h f (char3ZL1bType n) := by
  rw [← directedRoughDiscrepancy_add_right]
  exact directedRoughDiscrepancy_congr_right F fun _ m _ _ => ZL_split_pointwise n m

theorem directedD_subrange1a_decomp (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (g : Multiset ℕ → ℝ) :
    6 * directedRoughDiscrepancy F κ n slope h p1Type g =
      directedRoughDiscrepancy F κ n slope h (minDeleted1aType n) g +
      3 * directedRoughDiscrepancy F κ n slope h constOneType g +
      3 * directedRoughDiscrepancy F κ n slope h zeroSignType g +
      directedRoughDiscrepancy F κ n slope h (cutoffSignedType n (79 / 200)) g +
      directedRoughDiscrepancy F κ n slope h (signedCutoffType n (79 / 200)) g := by
  rw [← directedRoughDiscrepancy_const_mul_left,
    ← directedRoughDiscrepancy_const_mul_left F κ n slope h 3 constOneType,
    ← directedRoughDiscrepancy_const_mul_left F κ n slope h 3 zeroSignType,
    ← directedRoughDiscrepancy_add_left, ← directedRoughDiscrepancy_add_left,
    ← directedRoughDiscrepancy_add_left, ← directedRoughDiscrepancy_add_left]
  exact directedRoughDiscrepancy_congr_left F fun hn m hsum _ => subrange1a_pointwise hn hsum

theorem directedD_subrange1b_decomp (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (g : Multiset ℕ → ℝ) :
    3 * directedRoughDiscrepancy F κ n slope h p1Type g =
      directedRoughDiscrepancy F κ n slope h (minDeleted1bType n) g +
      directedRoughDiscrepancy F κ n slope h (char3TLowType n) g +
      directedRoughDiscrepancy F κ n slope h (char3THighType n) g +
      directedRoughDiscrepancy F κ n slope h constOneType g +
      directedRoughDiscrepancy F κ n slope h zeroSignType g := by
  rw [← directedRoughDiscrepancy_const_mul_left,
    ← directedRoughDiscrepancy_add_left, ← directedRoughDiscrepancy_add_left,
    ← directedRoughDiscrepancy_add_left, ← directedRoughDiscrepancy_add_left]
  exact directedRoughDiscrepancy_congr_left F fun hn m hsum _ => subrange1b_pointwise hn hsum

/-- **Group-I Field #2 (`D_symm`)**: unconditional symmetry of `roughDiscrepancy`. -/
theorem roughD_symm (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f g : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h f g = roughDiscrepancy F κ n slope h g f :=
  roughDiscrepancy_symm F κ n slope h f g

/-- **Group-I Field #3 (`D_prime_split_left`)**: unconditional §3.3 prime split `p₁ = U⁰ + Z_L + Z_H`. -/
theorem roughD_prime_split_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (g : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h p1Type g =
      roughDiscrepancy F κ n slope h (char3U0Type n) g +
      roughDiscrepancy F κ n slope h (char3ZLType n) g +
      roughDiscrepancy F κ n slope h (char3ZHType n) g := by
  rw [← roughDiscrepancy_add_left, ← roughDiscrepancy_add_left]
  refine roughDiscrepancy_congr_left F fun hn m hsum hgt => ?_
  exact prime_split_pointwise hn hsum (fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd))

/-- **Group-I Field #4 (`D_ZL_split`)**: unconditional low-range split `Z_L = Z_{L,1a} + Z_{L,1b}`. -/
theorem roughD_ZL_split (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f : Multiset ℕ → ℝ) :
    roughDiscrepancy F κ n slope h f (char3ZLType n) =
      roughDiscrepancy F κ n slope h f (char3ZL1aType n) +
      roughDiscrepancy F κ n slope h f (char3ZL1bType n) := by
  rw [← roughDiscrepancy_add_right]
  exact roughDiscrepancy_congr_right F fun _ m _ _ => ZL_split_pointwise n m

/-- **Group-I Field #5 (`D_subrange1a_decomp`)**: unconditional Subrange 1a cutoff decomposition. -/
theorem roughD_subrange1a_decomp (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X]) :
    6 * roughDiscrepancy F κ n slope h p1Type (char3ZL1aType n) =
      roughDiscrepancy F κ n slope h (minDeleted1aType n) (char3ZL1aType n) +
      3 * roughDiscrepancy F κ n slope h constOneType (char3ZL1aType n) +
      3 * roughDiscrepancy F κ n slope h zeroSignType (char3ZL1aType n) +
      roughDiscrepancy F κ n slope h (cutoffSignedType n (79 / 200)) (char3ZL1aType n) +
      roughDiscrepancy F κ n slope h (signedCutoffType n (79 / 200)) (char3ZL1aType n) := by
  rw [← roughDiscrepancy_const_mul_left,
    ← roughDiscrepancy_const_mul_left F κ n slope h 3 constOneType,
    ← roughDiscrepancy_const_mul_left F κ n slope h 3 zeroSignType,
    ← roughDiscrepancy_add_left, ← roughDiscrepancy_add_left,
    ← roughDiscrepancy_add_left, ← roughDiscrepancy_add_left]
  exact roughDiscrepancy_congr_left F fun hn m hsum _ => subrange1a_pointwise hn hsum

/-- **Group-I Field #6 (`D_subrange1b_decomp`)**: unconditional Subrange 1b cutoff decomposition. -/
theorem roughD_subrange1b_decomp (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X]) :
    3 * roughDiscrepancy F κ n slope h p1Type (char3ZL1bType n) =
      roughDiscrepancy F κ n slope h (minDeleted1bType n) (char3ZL1bType n) +
      roughDiscrepancy F κ n slope h (char3TLowType n) (char3ZL1bType n) +
      roughDiscrepancy F κ n slope h (char3THighType n) (char3ZL1bType n) +
      roughDiscrepancy F κ n slope h constOneType (char3ZL1bType n) +
      roughDiscrepancy F κ n slope h zeroSignType (char3ZL1bType n) := by
  rw [← roughDiscrepancy_const_mul_left,
    ← roughDiscrepancy_add_left, ← roughDiscrepancy_add_left,
    ← roughDiscrepancy_add_left, ← roughDiscrepancy_add_left]
  exact roughDiscrepancy_congr_left F fun hn m hsum _ => subrange1b_pointwise hn hsum

/-! ### Collision-free concrete tag type refining `Char3ClosureAssembly.Char3MarkTag` -/

/-- Collision-free concrete tag type for all §3.3 partition functionals, refining
`Char3ClosureAssembly.Char3MarkTag` by separating `unsignedU0` (`char3U0`, linear weight `1 - t`)
from `unsignedTLow` (`char3TLow`, constant weight `1`), `unsignedConstOne`, and `unsignedCutoff79`. -/
inductive ConcreteChar3MarkTag : Type
  | primeIndicator
  | unsignedU0
  | unsignedTLow
  | unsignedConstOne
  | unsignedCutoff79
  | signedZL
  | signedZH
  | signedZL1a
  | signedZL1b
  | signedCutoff79
  | signedTHigh
  | minDeleted1a
  | minDeleted1b
  | zeroSign
  deriving DecidableEq

/-- Exact interpretation of every `ConcreteChar3MarkTag` as a degree-type functional. -/
def tagWeight (n : ℕ) : ConcreteChar3MarkTag → (Multiset ℕ → ℝ)
  | .primeIndicator   => p1Type
  | .unsignedU0       => char3U0Type n
  | .unsignedTLow     => char3TLowType n
  | .unsignedConstOne => constOneType
  | .unsignedCutoff79 => cutoffSignedType n (79 / 200)
  | .signedZL         => char3ZLType n
  | .signedZH         => char3ZHType n
  | .signedZL1a       => char3ZL1aType n
  | .signedZL1b       => char3ZL1bType n
  | .signedCutoff79   => signedCutoffType n (79 / 200)
  | .signedTHigh      => char3THighType n
  | .minDeleted1a     => minDeleted1aType n
  | .minDeleted1b     => minDeleted1bType n
  | .zeroSign         => zeroSignType

/-- Tagged symmetrized discrepancy `D_κ(t₁, t₂)`. -/
def tagD (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (t₁ t₂ : ConcreteChar3MarkTag) : ℝ :=
  roughDiscrepancy F κ n slope h (tagWeight n t₁) (tagWeight n t₂)

/-- Tagged directed discrepancy `D_κ^dir(t₁, t₂)`. -/
def tagDDir (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (t₁ t₂ : ConcreteChar3MarkTag) : ℝ :=
  directedRoughDiscrepancy F κ n slope h (tagWeight n t₁) (tagWeight n t₂)

theorem tagD_symm (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (t₁ t₂ : ConcreteChar3MarkTag) :
    tagD F κ n slope h t₁ t₂ = tagD F κ n slope h t₂ t₁ :=
  roughD_symm F κ n slope h _ _

theorem tagD_prime_split_left (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (g : ConcreteChar3MarkTag) :
    tagD F κ n slope h .primeIndicator g =
      tagD F κ n slope h .unsignedU0 g +
      tagD F κ n slope h .signedZL g +
      tagD F κ n slope h .signedZH g :=
  roughD_prime_split_left F κ n slope h _

theorem tagD_ZL_split (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X])
    (f : ConcreteChar3MarkTag) :
    tagD F κ n slope h f .signedZL =
      tagD F κ n slope h f .signedZL1a +
      tagD F κ n slope h f .signedZL1b :=
  roughD_ZL_split F κ n slope h _

theorem tagD_subrange1a_decomp (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X]) :
    6 * tagD F κ n slope h .primeIndicator .signedZL1a =
      tagD F κ n slope h .minDeleted1a .signedZL1a +
      3 * tagD F κ n slope h .unsignedConstOne .signedZL1a +
      3 * tagD F κ n slope h .zeroSign .signedZL1a +
      tagD F κ n slope h .unsignedCutoff79 .signedZL1a +
      tagD F κ n slope h .signedCutoff79 .signedZL1a :=
  roughD_subrange1a_decomp F κ n slope h

theorem tagD_subrange1b_decomp (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X]) :
    3 * tagD F κ n slope h .primeIndicator .signedZL1b =
      tagD F κ n slope h .minDeleted1b .signedZL1b +
      tagD F κ n slope h .unsignedTLow .signedZL1b +
      tagD F κ n slope h .signedTHigh .signedZL1b +
      tagD F κ n slope h .unsignedConstOne .signedZL1b +
      tagD F κ n slope h .zeroSign .signedZL1b :=
  roughD_subrange1b_decomp F κ n slope h

end AlgebraicFields

/-! ## Section 4: Field #7 (`prime_pair_bridge`, equation (2.2)) -/

section PrimePairBridge

variable {F : Type*} [Field F]

theorem mem_rough_of_mem_P {n y : ℕ} {f : F[X]} (hf : f ∈ P F n) (hy : y < n) :
    f ∈ Rough F n y := by
  refine ⟨hf.1, hf.2.squarefree, ?_⟩
  intro π hπ hdiv
  have hassoc : Associated π f := by
    rcases hf.2.dvd_iff.mp hdiv with hu | ha
    · exact absurd hu hπ.2.not_isUnit
    · exact ha.symm
  have hEq : π = f := Polynomial.eq_of_monic_of_associated hπ.1 hf.1.1 hassoc
  rw [hEq, hf.1.2]
  exact hy

theorem p1Type_eq_indicator_P_of_rough {n y : ℕ} {f : F[X]} (hf : f ∈ Rough F n y) :
    p1Type (AsymmetricRough.factorDegreeType f) = if f ∈ P F n then 1 else 0 := by
  rw [p1Type_eq_ite]
  have hm := hf.1.1
  have hsq := hf.2.1
  have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
  have hcard : (AsymmetricRough.factorDegreeType f).card = (AsymmetricRough.factorSet f).card := by
    unfold AsymmetricRough.factorDegreeType AsymmetricRough.factorSet
    rw [Multiset.card_map, ← Multiset.toFinset_card_of_nodup hnd]
  rw [hcard]
  have hiff : (AsymmetricRough.factorSet f).card = 1 ↔ f ∈ P F n := by
    constructor
    · intro h1
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hprod := prod_factorSet_eq hm hsq
      rw [hp, Finset.prod_singleton] at hprod
      have hpmem : p ∈ AsymmetricRough.factorSet f := by rw [hp]; exact Finset.mem_singleton_self p
      have hirr := ((AsymmetricRough.mem_factorSet hm.ne_zero).mp hpmem).1
      rw [← hprod]
      exact ⟨hprod ▸ hf.1, hirr⟩
    · intro hP
      have hnf : normalizedFactors f = {f} := by
        rw [normalizedFactors_irreducible hP.2, hm.normalize_eq_self]
      unfold AsymmetricRough.factorSet
      rw [hnf]
      simp
  by_cases h : f ∈ P F n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

theorem squarefree_mul_of_mem_P_iff_ne {n : ℕ} {X Y : F[X]}
    (hX : X ∈ P F n) (hY : Y ∈ P F n) :
    Squarefree (X * Y) ↔ X ≠ Y := by
  constructor
  · intro hsq hEq
    subst hEq
    have hdvd : X * X ∣ X * X := dvd_refl _
    exact hX.2.not_isUnit (hsq X hdvd)
  · intro hne
    have hna : ¬ Associated X Y := fun ha =>
      hne (Polynomial.eq_of_monic_of_associated hX.1.1 hY.1.1 ha)
    have hcop : IsCoprime X Y :=
      EuclideanDomain.gcd_isUnit_iff.mp <| by
        rcases hX.2.dvd_iff.mp (EuclideanDomain.gcd_dvd_left X Y) with hu | ha
        · exact hu
        · exfalso
          have hXdvdY : X ∣ Y := ha.dvd.trans (EuclideanDomain.gcd_dvd_right X Y)
          rcases hY.2.dvd_iff.mp hXdvdY with hu | hb
          · exact hX.2.not_isUnit hu
          · exact hna hb.symm
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hX.2.squarefree, hY.2.squarefree⟩

variable (F) [Fintype F]

/-- Exact finite-degree relation (equation (2.2) of `main.tex`): for every `n ≥ 1`, `y < n`,
unit `slope`, and admissible shift `h`, the `p₁ ⊗ p₁` rough pair sum equals `pairCount F n slope h`
minus at most `1` (the single potential non-coprime prime pair `X = Y = h / (1 - slope)`). -/
theorem pairSum_p1_bounds {n y : ℕ} (hy : y < n) {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) :
    AsymmetricRough.pairSum n y y slope h
        (fun X Y => p1Type (AsymmetricRough.factorDegreeType X) *
          p1Type (AsymmetricRough.factorDegreeType Y)) ≤ (pairCount F n slope h : ℝ) ∧
    (pairCount F n slope h : ℝ) ≤
      AsymmetricRough.pairSum n y y slope h
        (fun X Y => p1Type (AsymmetricRough.factorDegreeType X) *
          p1Type (AsymmetricRough.factorDegreeType Y)) + 1 := by
  let SAll : Finset (M F n) :=
    Finset.univ.filter fun A => A.1 ∈ P F n ∧ affine F slope h A.1 ∈ P F n
  let SNeq : Finset (M F n) :=
    SAll.filter fun A => A.1 ≠ affine F slope h A.1
  have hSAll_card : SAll.card = pairCount F n slope h := by
    unfold pairCount
    let e : ↥SAll ≃ {f : F[X] // f ∈ P F n ∧ affine F slope h f ∈ P F n} :=
      { toFun := fun A => ⟨A.1.1, (Finset.mem_filter.mp A.2).2⟩
        invFun := fun f => ⟨⟨f.1, f.2.1.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hpairSum_eq :
      AsymmetricRough.pairSum n y y slope h
        (fun X Y => p1Type (AsymmetricRough.factorDegreeType X) *
          p1Type (AsymmetricRough.factorDegreeType Y)) = (SNeq.card : ℝ) := by
    unfold AsymmetricRough.pairSum
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    by_cases hP : A.1 ∈ P F n ∧ affine F slope h A.1 ∈ P F n
    · have hRX : A.1 ∈ Rough F n y := mem_rough_of_mem_P hP.1 hy
      have hRY : affine F slope h A.1 ∈ Rough F n y := mem_rough_of_mem_P hP.2 hy
      have hsq_iff := squarefree_mul_of_mem_P_iff_ne hP.1 hP.2
      rw [p1Type_eq_indicator_P_of_rough hRX, p1Type_eq_indicator_P_of_rough hRY]
      by_cases hne : A.1 ≠ affine F slope h A.1
      · simp [hP, hRX, hRY, hsq_iff.mpr hne, hne]
      · simp [hP, hRX, hRY, mt hsq_iff.mp hne, hne]
    · by_cases hcond : A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
          Squarefree (A.1 * affine F slope h A.1)
      · rw [ite_eq_left hcond, ite_eq_right hP,
          p1Type_eq_indicator_P_of_rough hcond.1, p1Type_eq_indicator_P_of_rough hcond.2.1]
        by_cases h1 : A.1 ∈ P F n
        · have h2 : affine F slope h A.1 ∉ P F n := fun h2 => hP ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      · simp [hcond, hP]
  have hsub : SNeq ⊆ SAll := Finset.filter_subset _ _
  have hdiff_le : (SAll \ SNeq).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun A hA B hB => ?_
    have hA' := Finset.mem_sdiff.mp hA
    have hB' := Finset.mem_sdiff.mp hB
    have hAeq : A.1 = affine F slope h A.1 := by
      by_contra hne
      exact hA'.2 (Finset.mem_filter.mpr ⟨hA'.1, hne⟩)
    have hBeq : B.1 = affine F slope h B.1 := by
      by_contra hne
      exact hB'.2 (Finset.mem_filter.mpr ⟨hB'.1, hne⟩)
    have h1m : (1 : F) - (slope : F) ≠ 0 := by
      intro h0
      have hs1 : (slope : F) = 1 := sub_eq_zero.mp h0 |>.symm
      have hA0 : A.1 = A.1 + h := by simpa [affine, hs1] using hAeq
      exact hh.1 (by linear_combination -hA0)
    have hlinA : C (1 - (slope : F)) * A.1 = h := by
      have : C (slope : F) * A.1 + h = A.1 := hAeq.symm
      rw [map_sub, map_one]
      linear_combination -this
    have hlinB : C (1 - (slope : F)) * B.1 = h := by
      have : C (slope : F) * B.1 + h = B.1 := hBeq.symm
      rw [map_sub, map_one]
      linear_combination -this
    have hAB : A.1 = B.1 := mul_left_cancel₀ (C_ne_zero.mpr h1m) (hlinA.trans hlinB.symm)
    exact Subtype.ext hAB
  have hle1 : SNeq.card ≤ SAll.card := Finset.card_le_card hsub
  have hle2 : SAll.card ≤ SNeq.card + 1 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rw [hpairSum_eq, ← hSAll_card]
  exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩

/-- Exact finite-degree bridge inequality for every `n ≥ 1`, every `κ : ℝ`, every field `F`
with `2 < |F|`, every `slope : Fˣ`, and every `h ∈ admissibleShift F n slope`. -/
theorem relativeError_le_roughDiscrepancy_add_noncoprime (hq : 2 < Fintype.card F)
    (κ : ℝ) {n : ℕ} (hn : 0 < n) (slope : Fˣ) {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) :
    relativeError F n slope h ≤
      |roughDiscrepancy F κ n slope h p1Type p1Type| +
        (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1) := by
  have hS1_pos : 0 < singularSeries F 1 := singularSeries_pos F hq one_ne_zero
  have hS1_le : singularSeries F 1 ≤ singularSeries F h := singularSeries_one_le F hq hh.1
  have hSh_pos : 0 < singularSeries F h := lt_of_lt_of_le hS1_pos hS1_le
  have hqn_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := by
    have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hden_h : 0 < (Fintype.card F : ℝ) ^ n * singularSeries F h := mul_pos hqn_pos hSh_pos
  have hden_1 : 0 < (Fintype.card F : ℝ) ^ n * singularSeries F 1 := mul_pos hqn_pos hS1_pos
  have hden_le : (Fintype.card F : ℝ) ^ n * singularSeries F 1 ≤
      (Fintype.card F : ℝ) ^ n * singularSeries F h :=
    mul_le_mul_of_nonneg_left hS1_le hqn_pos.le
  set C : ℝ := (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h)
  have hC_nonneg : 0 ≤ C := div_nonneg (sq_nonneg _) hden_h.le
  have hC_le : C ≤ (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden_1 hden_le
  obtain ⟨hlo, hhi⟩ := pairSum_p1_bounds F (roughCutoff_lt (κ := κ) hn) hh
  set S : ℝ := AsymmetricRough.pairSum n (roughCutoff κ n) (roughCutoff κ n) slope h
    (fun X Y => p1Type (AsymmetricRough.factorDegreeType X) *
      p1Type (AsymmetricRough.factorDegreeType Y))
  have hD_eq : roughDiscrepancy F κ n slope h p1Type p1Type = C * S - 1 := by
    rw [roughDiscrepancy_diag]
    unfold directedRoughDiscrepancy empiricalPairMeasure
    rw [modelMeasure_p1 hn, mul_one]
  have hrel_eq : relativeError F n slope h = |C * (pairCount F n slope h : ℝ) - 1| := by
    unfold relativeError
    dsimp only [C]
    rw [div_mul_eq_mul_div]
  have hdiff_nonneg : 0 ≤ C * ((pairCount F n slope h : ℝ) - S) :=
    mul_nonneg hC_nonneg (sub_nonneg.mpr hlo)
  have hdiff_le : C * ((pairCount F n slope h : ℝ) - S) ≤ C := by
    calc
      C * ((pairCount F n slope h : ℝ) - S) ≤ C * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hC_nonneg
      _ = C := mul_one C
  rw [hrel_eq, hD_eq]
  have hsplit : C * (pairCount F n slope h : ℝ) - 1 =
      (C * S - 1) + C * ((pairCount F n slope h : ℝ) - S) := by ring
  rw [hsplit]
  calc
    |(C * S - 1) + C * ((pairCount F n slope h : ℝ) - S)|
      ≤ |C * S - 1| + |C * ((pairCount F n slope h : ℝ) - S)| := abs_add_le _ _
    _ = |C * S - 1| + C * ((pairCount F n slope h : ℝ) - S) := by rw [abs_of_nonneg hdiff_nonneg]
    _ ≤ |C * S - 1| + C := by linarith
    _ ≤ |C * S - 1| + (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1) := by linarith

/-- **Field #7 (`prime_pair_bridge`, eq. (2.2))**: unconditionally proved for every finite field `F`
with `2 < |F|` (in particular every characteristic-3 finite field `𝔽_{3^a}`) and every `κ > 0`. -/
theorem roughD_prime_pair_bridge (hq : 2 < Fintype.card F) :
    ∀ κ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ |roughDiscrepancy F κ n slope h p1Type p1Type| + ε := by
  intro κ _ ε hε
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (show 1 < Fintype.card F by omega)
  have hS1_pos : 0 < singularSeries F 1 := singularSeries_pos F hq one_ne_zero
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1))
      atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 2 hq1
    have h1 := h0.div_const (singularSeries F 1)
    rw [zero_div] at h1
    refine h1.congr fun n => ?_
    rw [div_div]
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1) < ε := by
    have hball := (Metric.tendsto_atTop.mp htend) ε hε
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := hball
    refine ⟨N, fun n hn => ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with n hlt hn0 slope h hh
  have hbr := relativeError_le_roughDiscrepancy_add_noncoprime F hq κ hn0 slope hh
  linarith

/-- Characteristic-3 specialization of `roughD_prime_pair_bridge` matching Field #7 of
`Char3AnalyticInputs` via `tagD`. -/
theorem char3_tagD_prime_pair_bridge [CharP F 3] :
    ∀ κ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ |tagD F κ n slope h .primeIndicator .primeIndicator| + ε :=
  roughD_prime_pair_bridge F (char3_two_lt_card F)

end PrimePairBridge

/-! ## Section 5: Reduced analytic core (`#8–#13` only) and concrete closure `OddTwin.E F = 0` -/

section ConcreteClosure

/-- The 6 remaining genuine analytic estimates (#8–#13) expressed directly on the concrete
directed discrepancy `tagDDir F` (so downstream Wave-2 lanes work directly with
`AsymmetricRough.pairSum - modelMeasure * modelMeasure`). All 6 Group-I algebraic fields
and Field #7 (`prime_pair_bridge`) are already discharged unconditionally above. -/
structure ConcreteChar3AnalyticCore (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  /-- **Field #8 (Lemma 2.1(3))**: Unsigned test comparison for every low-cutoff unsigned tag
  (`unsignedU0`, `unsignedTLow`, `unsignedConstOne`, `unsignedCutoff79`) against any tag `g`. -/
  unsigned_vanish :
    ∀ t ∈ ({.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79} :
        Finset ConcreteChar3MarkTag),
      ∀ g : ConcreteChar3MarkTag,
        VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h t g)
  /-- **Field #9 (Proposition 3.3, `5v - u < 2`)**: Characteristic-three single-row cancellation
  for the two required signed-band pairs `(signedCutoff79, signedZL1a)` and `(signedZL, signedZL)`. -/
  char3_single_row_vanish :
    (∀ (δ : ℚ), 0 < δ →
      (∀ u v : ℚ, 0 ≤ u → u ≤ 79 / 200 → 0 ≤ v → v ≤ 17 / 50 →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F)
        (fun κ n slope h => tagDDir F κ n slope h .signedCutoff79 .signedZL1a)) ∧
    (∀ (δ : ℚ), 0 < δ →
      (∀ u v : ℚ, 0 ≤ u → u ≤ 10 / 27 → 0 ≤ v → v ≤ 10 / 27 →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F)
        (fun κ n slope h => tagDDir F κ n slope h .signedZL .signedZL))
  /-- **Field #10 (Proposition 3.3, `v = 0`)**: Single-row cancellation for `-μ(X)` paired with
  `Z_{L,1a}` and `Z_{L,1b}`. -/
  char3_zero_sign_vanish :
    (∀ (δ : ℚ), 0 < δ →
      (∀ u : ℚ, 0 ≤ u → u ≤ 17 / 50 → 0 ≤ u ∧ δ ≤ 2 - 5 * u ∧ δ ≤ 1 - u) →
      VanishesUniformly (F := F)
        (fun κ n slope h => tagDDir F κ n slope h .zeroSign .signedZL1a)) ∧
    (∀ (δ : ℚ), 0 < δ →
      (∀ u : ℚ, 17 / 50 ≤ u → u ≤ 10 / 27 → 0 ≤ u ∧ δ ≤ 2 - 5 * u ∧ δ ≤ 1 - u) →
      VanishesUniformly (F := F)
        (fun κ n slope h => tagDDir F κ n slope h .zeroSign .signedZL1b))
  /-- **Field #11 (Corollary 2.3(1) + Proposition 3.3)**: Minimal-prime deletion for Subranges 1a
  and 1b. -/
  char3_min_prime_deletion :
    (∀ (δ : ℚ), 0 < δ →
      (∀ u : ℚ, 0 ≤ u → u ≤ 17 / 50 →
        0 ≤ u ∧ d₁ + 2 * u ≤ 1 - δ ∧ 5 * d₁ - u ≤ 2 - δ ∧ δ ≤ 1 - u - d₁) →
      VanishesUniformly (F := F)
        (fun κ n slope h => tagDDir F κ n slope h .minDeleted1a .signedZL1a)) ∧
    (∀ (δ : ℚ), 0 < δ →
      (∀ u : ℚ, 17 / 50 ≤ u → u ≤ 10 / 27 →
        0 ≤ u ∧ d₂ + 2 * u ≤ 1 - δ ∧ 5 * d₂ - u ≤ 2 - δ ∧ δ ≤ 1 - u - d₂) →
      VanishesUniformly (F := F)
        (fun κ n slope h => tagDDir F κ n slope h .minDeleted1b .signedZL1b))
  /-- **Field #12 (Proposition 2.6)**: Four-margin reflection deletion on `[17/50, 10/27] × [1/2, 11/20]`. -/
  four_margin_reflection_vanish :
    ∀ (δ : ℚ), 0 < δ →
      (∀ u v : ℚ, 17 / 50 ≤ u → u ≤ 10 / 27 → 1 / 2 ≤ v → v ≤ 11 / 20 →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (F := F)
        (fun κ n slope h => tagDDir F κ n slope h .signedTHigh .signedZL1b)
  /-- **Field #13 (Prop. 3.3 + Prop. 2.6 on split high triangle `T₃ = T₃⁻ ∪ T₃⁺`)**: High-high
  pairing `D(Z_H, Z_H) = o^*(1)`. -/
  high_triangle_vanish :
    ∀ (δ₁ δ₂ : ℚ), 0 < δ₁ → 0 < δ₂ →
      (∀ u v : ℚ, InHighLower u v →
        δ₁ ≤ 2 - 5 * v + u ∧ δ₁ ≤ 1 - u - v ∧ δ₁ ≤ 1 / 2 - v) →
      (∀ u v : ℚ, InHighUpper u v → ReflectionMargins u v δ₂ δ₂ δ₂ δ₂) →
      VanishesUniformly (F := F)
        (fun κ n slope h => tagDDir F κ n slope h .signedZH .signedZH)

private theorem vanishes_add_local {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (h₁ : VanishesUniformly T₁) (h₂ : VanishesUniformly T₂) :
    VanishesUniformly (fun κ n slope h => T₁ κ n slope h + T₂ κ n slope h) := by
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hh
  have h1 := hn₁ slope h hh
  have h2 := hn₂ slope h hh
  exact (abs_add_le _ _).trans (by linarith)

private theorem vanishes_sub_local {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (h₁ : VanishesUniformly T₁) (h₂ : VanishesUniformly T₂) :
    VanishesUniformly (fun κ n slope h => T₁ κ n slope h - T₂ κ n slope h) := by
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hh
  have h1 := hn₁ slope h hh
  have h2 := hn₂ slope h hh
  exact (abs_sub _ _).trans (by linarith)

private theorem vanishes_const_mul_local {F : Type*} [Field F] [Fintype F]
    {T : ℝ → ℕ → Fˣ → F[X] → ℝ} (c : ℝ) (hc : 0 < c) (hT : VanishesUniformly T) :
    VanishesUniformly (fun κ n slope h => c * T κ n slope h) := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := hT (ε / c) (div_pos hε hc)
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  rw [abs_mul, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left (hn slope h hh) hc.le).trans_eq (mul_div_cancel₀ ε hc.ne')

private theorem vanishes_of_const_mul_local {F : Type*} [Field F] [Fintype F]
    {T : ℝ → ℕ → Fˣ → F[X] → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : VanishesUniformly (fun κ n slope h => c * T κ n slope h)) :
    VanishesUniformly T := by
  have h := vanishes_const_mul_local c⁻¹ (inv_pos.mpr hc) hT
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := h ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using hn slope h hh

private theorem vanishes_congr_local {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (heq : ∀ κ n slope h, T₁ κ n slope h = T₂ κ n slope h)
    (h₂ : VanishesUniformly T₂) : VanishesUniformly T₁ := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := h₂ ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  rw [heq]
  exact hn slope h hh

private theorem tagD_vanish_of_dir {F : Type*} [Field F] [Fintype F]
    (t₁ t₂ : ConcreteChar3MarkTag)
    (h : VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h t₁ t₂)) :
    VanishesUniformly (F := F) (fun κ n slope h => tagD F κ n slope h t₁ t₂) :=
  vanishesUniformly_roughDiscrepancy_of_directed F
    (fun n => tagWeight n t₁) (fun n => tagWeight n t₂) h

/-- **Concrete Discrepancy Closure (`D_κ(p₁, p₁) = o^*(1)`)**: assumes ONLY the 6 genuine
analytic estimates in `ConcreteChar3AnalyticCore F` (all 6 algebraic fields are unconditionally
proved above). -/
theorem concrete_char3_prime_discrepancy_vanish {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3AnalyticCore F) :
    VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .primeIndicator .primeIndicator) := by
  have h1a : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .primeIndicator .signedZL1a) := by
    apply vanishes_of_const_mul_local (c := 6) (by norm_num)
    apply vanishes_congr_local (tagD_subrange1a_decomp F)
    have hmin := tagD_vanish_of_dir .minDeleted1a .signedZL1a <|
      H.char3_min_prime_deletion.1 (3 / 200) (by norm_num) fun u hu0 hu1 => by
        have hm := first_cutoff_margins hu0 hu1 le_rfl
        exact ⟨hu0, by linarith [hm.1], by linarith [hm.2.1], by linarith [hm.2.2]⟩
    have hu0 := tagD_vanish_of_dir .unsignedConstOne .signedZL1a <|
      H.unsigned_vanish .unsignedConstOne (by decide) .signedZL1a
    have hz0 := tagD_vanish_of_dir .zeroSign .signedZL1a <|
      H.char3_zero_sign_vanish.1 (3 / 10) (by norm_num) fun u hu0 hu1 =>
        ⟨hu0, by linarith, by linarith⟩
    have hu79 := tagD_vanish_of_dir .unsignedCutoff79 .signedZL1a <|
      H.unsigned_vanish .unsignedCutoff79 (by decide) .signedZL1a
    have hs79 := tagD_vanish_of_dir .signedCutoff79 .signedZL1a <|
      H.char3_single_row_vanish.1 (1 / 40) (by norm_num) fun u v hu0 hu1 hv0 hv1 => by
        have hm := first_restored_mark_margins hv0 hv1 hu0 hu1
        rw [max_comm, min_comm] at hm
        exact ⟨hu0, hv0, hm.1, by linarith [hm.2]⟩
    exact vanishes_add_local (vanishes_add_local (vanishes_add_local (vanishes_add_local hmin
      (vanishes_const_mul_local 3 (by norm_num) hu0))
      (vanishes_const_mul_local 3 (by norm_num) hz0)) hu79) hs79
  have h1b : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .primeIndicator .signedZL1b) := by
    apply vanishes_of_const_mul_local (c := 3) (by norm_num)
    apply vanishes_congr_local (tagD_subrange1b_decomp F)
    have hmin := tagD_vanish_of_dir .minDeleted1b .signedZL1b <|
      H.char3_min_prime_deletion.2 (1 / 162) (by norm_num) fun u hu0 hu1 => by
        unfold d₂
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hu9 := tagD_vanish_of_dir .unsignedTLow .signedZL1b <|
      H.unsigned_vanish .unsignedTLow (by decide) .signedZL1b
    have hrefl := tagD_vanish_of_dir .signedTHigh .signedZL1b <|
      H.four_margin_reflection_vanish (1 / 50) (by norm_num) fun u v hu0 hu1 hv0 hv1 => by
        rcases rectangle_margins ⟨hu0, hu1, hv0, hv1⟩ with ⟨ha, hb, hc, hd⟩
        exact ⟨ha, hb, by linarith, by linarith⟩
    have hu0 := tagD_vanish_of_dir .unsignedConstOne .signedZL1b <|
      H.unsigned_vanish .unsignedConstOne (by decide) .signedZL1b
    have hz0 := tagD_vanish_of_dir .zeroSign .signedZL1b <|
      H.char3_zero_sign_vanish.2 (4 / 27) (by norm_num) fun u hu0 hu1 =>
        ⟨by linarith, by linarith, by linarith⟩
    exact vanishes_add_local (vanishes_add_local (vanishes_add_local (vanishes_add_local hmin hu9)
      hrefl) hu0) hz0
  have hPL : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .primeIndicator .signedZL) :=
    vanishes_congr_local (fun κ n slope h => tagD_ZL_split F κ n slope h .primeIndicator)
      (vanishes_add_local h1a h1b)
  have hLL : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .signedZL .signedZL) :=
    tagD_vanish_of_dir .signedZL .signedZL <|
      H.char3_single_row_vanish.2 (4 / 27) (by norm_num) fun u v hu0 hu1 hv0 hv1 => by
        rcases le_total u v with h | h
        · have hm := low_pair_margins hu0 h hv1
          rw [max_eq_right h, min_eq_left h]
          exact ⟨hu0, hv0, hm.1, by linarith [hm.2]⟩
        · have hm := low_pair_margins hv0 h hu1
          rw [max_eq_left h, min_eq_right h]
          exact ⟨hu0, hv0, hm.1, by linarith [hm.2]⟩
  have hHH : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .signedZH .signedZH) :=
    tagD_vanish_of_dir .signedZH .signedZH <|
      H.high_triangle_vanish (1 / 1944) (1 / 270) (by norm_num) (by norm_num)
        (fun u v hlo => by
          rcases high_lower_margins hlo with ⟨_, h1, h2, h3⟩
          exact ⟨by linarith, by linarith, h3⟩)
        (fun u v hhi => high_upper_uniform_margin hhi)
  have hU1 : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .unsignedU0 .primeIndicator) :=
    tagD_vanish_of_dir .unsignedU0 .primeIndicator <|
      H.unsigned_vanish .unsignedU0 (by decide) .primeIndicator
  have hU2 : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .signedZH .unsignedU0) :=
    vanishes_congr_local (fun κ n slope h => tagD_symm F κ n slope h _ _) <|
      tagD_vanish_of_dir .unsignedU0 .signedZH <|
        H.unsigned_vanish .unsignedU0 (by decide) .signedZH
  have hU3 : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .unsignedU0 .signedZL) :=
    tagD_vanish_of_dir .unsignedU0 .signedZL <|
      H.unsigned_vanish .unsignedU0 (by decide) .signedZL
  have hLP : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .signedZL .primeIndicator) :=
    vanishes_congr_local (fun κ n slope h => tagD_symm F κ n slope h _ _) hPL
  have hHL : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .signedZH .signedZL) := by
    apply vanishes_congr_local (T₂ := fun κ n slope h =>
      tagD F κ n slope h .primeIndicator .signedZL -
      tagD F κ n slope h .unsignedU0 .signedZL -
      tagD F κ n slope h .signedZL .signedZL)
    · intro κ n slope h
      have hs := tagD_prime_split_left F κ n slope h .signedZL
      linarith
    · exact vanishes_sub_local (vanishes_sub_local hPL hU3) hLL
  have hHP : VanishesUniformly (F := F)
      (fun κ n slope h => tagD F κ n slope h .signedZH .primeIndicator) := by
    apply vanishes_congr_local (T₂ := fun κ n slope h =>
      tagD F κ n slope h .signedZH .unsignedU0 +
      tagD F κ n slope h .signedZH .signedZL +
      tagD F κ n slope h .signedZH .signedZH)
    · intro κ n slope h
      rw [tagD_symm F κ n slope h .signedZH .primeIndicator,
        tagD_prime_split_left F κ n slope h .signedZH,
        tagD_symm F κ n slope h .unsignedU0 .signedZH,
        tagD_symm F κ n slope h .signedZL .signedZH]
    · exact vanishes_add_local (vanishes_add_local hU2 hHL) hHH
  exact vanishes_congr_local (fun κ n slope h => tagD_prime_split_left F κ n slope h .primeIndicator)
    (vanishes_add_local (vanishes_add_local hU1 hLP) hHP)

/-- **Concrete Theorem 1.1(2) Global Closure (`OddTwin.E F = 0`)**:
For every finite field `F` of characteristic 3, given ONLY the 6 genuine analytic estimates in
`ConcreteChar3AnalyticCore F` (with concrete `roughDiscrepancy`, all 5 algebraic identities, and
`prime_pair_bridge` unconditionally proved), we have `OddTwin.E F = 0`. -/
theorem concrete_char3_E_eq_zero (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3AnalyticCore F) :
    OddTwin.E F = 0 := by
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h ≤ ε := by
    intro ε hε
    obtain ⟨κ₀, hκ₀, hvan⟩ := concrete_char3_prime_discrepancy_vanish H (ε / 2) (by linarith)
    filter_upwards [char3_tagD_prime_pair_bridge F κ₀ hκ₀ (ε / 2) (by linarith),
      hvan κ₀ hκ₀ le_rfl] with n hbr hv slope h hh
    have h1 := hbr slope h hh
    have h2 := hv slope h hh
    linarith
  refine le_antisymm ?_ zero_le
  by_contra hpos
  have hle_all : ∀ ε : ℝ, 0 < ε → OddTwin.E F ≤ ENNReal.ofReal ε := by
    intro ε hε
    unfold OddTwin.E
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hunif ε hε] with n hn
    unfold uniformRelativeError
    refine iSup_le fun slope => iSup_le fun h => ?_
    exact ENNReal.ofReal_le_ofReal (hn slope h.val h.property)
  cases hE : OddTwin.E F with
  | top =>
    have h1 := hle_all 1 zero_lt_one
    rw [hE] at h1
    exact not_lt_of_ge h1 ENNReal.ofReal_lt_top
  | coe r =>
    have hrpos : (0 : ℝ) < (r : ℝ) := by
      have hne : r ≠ 0 := by
        intro h0
        rw [h0] at hE
        exact hpos hE.le
      exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
    have hhalf := hle_all ((r : ℝ) / 2) (by linarith)
    rw [hE, ← ENNReal.ofReal_coe_nnreal] at hhalf
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ (r : ℝ) / 2)).mp hhalf
    linarith

/-- Uniform twin-prime (`slope = 1`) and same-degree binary Goldbach (`slope = -1`) existence
over every `𝔽_{3^a}[T]`, directly from `ConcreteChar3AnalyticCore F`. -/
theorem concrete_char3_uniform_existence (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3AnalyticCore F) :
    ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
      0 < pairCount F n slope h :=
  char3_uniform_existence_of_E_eq_zero F (concrete_char3_E_eq_zero F H)

end ConcreteClosure

end
end OddTwin.RoughDiscrepancy
