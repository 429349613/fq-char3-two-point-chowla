module

public import OddTwin.Core.RoughDiscrepancy
public import OddTwin.Core.Char3UnsignedAndGrid
public import OddTwin.Core.Char3SingleRowAndReflection

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Concrete Unsigned-Cutoff Divisor Sieve Bridge and Minimal 2-Engine Concrete Closure

This module wires the unconditional CRT + dyadic Fundamental-Lemma rough sieve of
`OddTwin.Core.Char3UnsignedAndGrid` and the structural reductions of
`OddTwin.Core.Char3SingleRowAndReflection` directly onto the concrete discrepancy functional
`OddTwin.RoughDiscrepancy.directedRoughDiscrepancy` (`tagDDir`):

1. **Section 1 — Exact Divisor-Sum Representation of General Unsigned Marks on `Rough F n y`**:
   - Defines `unsignedMarkType n c φ m` unifying all four §3.3 unsigned tags
     (`constOneType`, `char3U0Type`, `char3TLowType`, `cutoffSignedType`).
   - Constructs an explicit degree-preserving bijection `factorSetEquivPartLabels` between
     `AsymmetricRough.factorSet X` and `partLabels (AsymmetricRough.factorDegreeType X)` for every
     monic squarefree polynomial `X`, and proves the exact divisor-sum identity
     `unsignedMarkType_eq_divisor_sum` over `squarefreeRoughDivisors F y ⌊c n⌋` as well as the
     coprime pair identity `unsignedMark_pair_eq_coprime_divisor_sum`.
2. **Section 2 — Unconditional Large-Prime Non-Squarefree & Shared-Factor Tail Bounds**:
   - Proves that every `X ∈ M F n` avoiding `smallPrimes F y` has at most `⌊1 / κ⌋` distinct prime
     factors and hence at most `2 ^ ⌊1 / κ⌋` squarefree divisors.
   - Proves the exact counting bounds `card_large_prime_sq_dvd_le` (`≤ n q^(n - y - 1)`),
     `card_large_shared_prime_le` (`≤ n q^(n - y - 1)`), and
     `card_noSmallPrimes_not_squarefree_mul_le` (`≤ 3 n q^(n - y - 1)`).
3. **Section 3 — Concrete Pair-Sum to Dyadic Fundamental Lemma & Singular-Series Comparison**:
   - Proves `offMarkPrimes_eq_smallPrimes_of_rough` and the unconditional finite-degree bridge
     `pairSum_unsigned_sub_anchoredRoughModel_le`, combining `Char3UnsignedAndGrid.abs_weightedDivisorDiscrepancy_le_exp`
     with the non-squarefree / shared-prime tail bound and proving `nonSquarefreeTail_tendsto_zero`.
   - Proves the exact singular-series factorization of `anchoredRoughModel` over `smallPrimes F y`.
4. **Section 4 — Unconditional Elimination of Fields #10, #11, #13 on `directedRoughDiscrepancy`
   and Minimal 2-Engine Concrete Bundle (`ConcreteChar3TwoEngineCore F`)**:
   - Unifies every concrete §3.3 signed mark (`Z_L`, `Z_H`, `Z_{L,1a}`, `Z_{L,1b}`, `signedCutoff79`,
     `char3THigh`, `zeroSign`, and all `2000` high-triangle grid cells) as `ZRawType n I f` with
     `|f| ≤ 1`.
   - Unconditionally discharges Field #13 (`high_triangle_vanish`) directly on `directedRoughDiscrepancy`
     from the concrete Prop 3.3 (#9) and Prop 2.6 (#12) engines via `char3ZH_eq_sum_highCells` and
     `highGrid_box_dichotomy` (with zero abstract `D_band_split` assumption).
   - Unconditionally discharges Field #10 (`char3_zero_sign_vanish`) directly on `directedRoughDiscrepancy`
     as the `[0, 0]` specialization of concrete Prop 3.3 (#9).
   - Wires Corollary 2.3(1) concrete peeling (Field #11) and `HasConcreteUnsignedDivisorExpansion`
     (Field #8, driven by `abs_weightedDivisorDiscrepancy_le_exp`) into `ConcreteChar3TwoEngineCore F`,
     proving `concrete_char3_E_eq_zero_of_two_engine_core : ConcreteChar3TwoEngineCore F → OddTwin.E F = 0`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs.Char3
open OddTwin.Char3ClosureAssembly OddTwin.RoughDiscrepancy
open OddTwin.Char3UnsignedAndGrid OddTwin.Char3SingleRowAndReflection
open OddTwin.ExactIdentities OddTwin.MinimalPrimeStrip
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptyShortBlockProfile

namespace OddTwin.Char3ConcreteUnsigned

noncomputable section

/-! ## Section 1: Exact Divisor-Sum Representation of General Unsigned Marks on `Rough F n y` -/

section UnsignedDivisorRepresentation

/-- General unsigned divisor mark on a degree multiset `m : Multiset ℕ` supported on subsets of
normalized mass `≤ c` with weight function `φ : ℝ → ℝ`. -/
def unsignedMarkType (n : ℕ) (c : ℝ) (φ : ℝ → ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ s : Finset ↥(partLabels m),
    if mass (partWeight n m) s ≤ c then mobiusSign s * φ (mass (partWeight n m) s) else 0

theorem constOneType_eq_unsignedMarkType {n : ℕ} (hn : 0 < n) {m : Multiset ℕ}
    (hpos : ∀ d ∈ m, 0 < d) :
    constOneType m = unsignedMarkType n 0 (fun _ => 1) m := by
  unfold constOneType unsignedMarkType
  symm
  rw [Finset.sum_eq_single (∅ : Finset ↥(partLabels m))]
  · simp [mass, mobiusSign]
  · intro s _ hne
    have hgt : 0 < mass (partWeight n m) s := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      unfold mass
      exact Finset.sum_pos' (fun y _ => (partWeight_pos hn hpos y).le)
        ⟨x, hx, partWeight_pos hn hpos x⟩
    rw [ite_eq_right (not_le_of_gt hgt)]
  · simp

theorem char3U0Type_eq_unsignedMarkType (n : ℕ) (m : Multiset ℕ) :
    char3U0Type n m = unsignedMarkType n (9 / 20) (fun t => 1 - t) m := rfl

theorem char3TLowType_eq_unsignedMarkType (n : ℕ) (m : Multiset ℕ) :
    char3TLowType n m = unsignedMarkType n (9 / 20) (fun _ => 1) m := by
  unfold char3TLowType char3TLow unsignedMarkType
  refine Finset.sum_congr rfl fun s _ => by simp

theorem cutoffSignedType_eq_unsignedMarkType (n : ℕ) (c : ℝ) (m : Multiset ℕ) :
    cutoffSignedType n c m =
      unsignedMarkType n c (fun t => if 0 < t then 1 else 0) m := by
  unfold cutoffSignedType cutoffSigned unsignedMarkType
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hle : mass (partWeight n m) s ≤ c
  · by_cases hpos : 0 < mass (partWeight n m) s
    · simp [hle, hpos]
    · simp [hle, hpos]
  · have hnot : ¬ (0 < mass (partWeight n m) s ∧ mass (partWeight n m) s ≤ c) := fun h => hle h.2
    simp [hle]

/-- Transfer of unsigned subset sums across any weight-preserving bijection `α ≃ β`. -/
theorem sum_unsigned_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w₁ : α → ℝ) (w₂ : β → ℝ) (hw : ∀ a, w₁ a = w₂ (e a))
    (c : ℝ) (φ : ℝ → ℝ) :
    (∑ s : Finset α, if mass w₁ s ≤ c then mobiusSign s * φ (mass w₁ s) else 0) =
      ∑ t : Finset β, if mass w₂ t ≤ c then mobiusSign t * φ (mass w₂ t) else 0 := by
  let E : Finset α ≃ Finset β := Equiv.finsetCongr e
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmass : mass w₂ (E s) = mass w₁ s := by
    unfold mass
    change (∑ b ∈ s.map e.toEmbedding, w₂ b) = ∑ a ∈ s, w₁ a
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => (hw a).symm
  have hcard : (E s).card = s.card := by
    change (s.map e.toEmbedding).card = s.card
    exact Finset.card_map _
  have hmob : mobiusSign (E s) = mobiusSign s := by
    unfold mobiusSign
    rw [hcard]
  rw [hmass, hmob]

variable {F : Type*} [Field F]

/-- Fiber cardinality of `factorSet f` at degree `d` equals `(factorDegreeType f).count d`
for every monic squarefree polynomial `f`. -/
theorem card_factorSet_degree_eq_count {f : F[X]} (hm : f.Monic) (hsq : Squarefree f) (d : ℕ) :
    ((AsymmetricRough.factorSet f).filter fun p => p.natDegree = d).card =
      (AsymmetricRough.factorDegreeType f).count d := by
  have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
  have hval : (AsymmetricRough.factorSet f).val = normalizedFactors f := by
    unfold AsymmetricRough.factorSet
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
  unfold AsymmetricRough.factorDegreeType
  rw [← hval, Multiset.count_map]
  change ((AsymmetricRough.factorSet f).filter fun p => p.natDegree = d).val.card = _
  rw [Finset.filter_val]
  congr 1
  ext p
  simp [eq_comm]

/-- Fiber cardinality of `partLabels m` at degree `d` equals `m.count d`. -/
theorem card_partLabels_degree_eq_count (m : Multiset ℕ) (d : ℕ) :
    ((partLabels m).filter fun x => x.1 = d).card = m.count d := by
  have hEq : ((partLabels m).filter fun x => x.1 = d) =
      (Finset.range (m.count d)).image fun i => (d, i) := by
    ext ⟨a, i⟩
    simp only [mem_filter, mem_partLabels, mem_image, mem_range]
    constructor
    · rintro ⟨⟨ha, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨j, hj, hEq⟩
      cases hEq
      have hpos : 0 < m.count d := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
      exact ⟨⟨Multiset.count_pos.mp hpos, hj⟩, rfl⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]

/-- Explicit degree-preserving bijection between `factorSet f` and `partLabels (factorDegreeType f)`
for every monic squarefree polynomial `f`. -/
def factorSetEquivPartLabels {f : F[X]} (hm : f.Monic) (hsq : Squarefree f) :
    ↥(AsymmetricRough.factorSet f) ≃ ↥(partLabels (AsymmetricRough.factorDegreeType f)) := by
  let m := AsymmetricRough.factorDegreeType f
  let fiberL (d : ℕ) := { p : ↥(AsymmetricRough.factorSet f) // p.1.natDegree = d }
  let fiberR (d : ℕ) := { x : ↥(partLabels m) // x.1.1 = d }
  have hcardL (d : ℕ) : Fintype.card (fiberL d) = m.count d := by
    let eL : fiberL d ≃ ↥((AsymmetricRough.factorSet f).filter fun p => p.natDegree = d) :=
      { toFun := fun ⟨⟨p, hp⟩, hd⟩ => ⟨p, mem_filter.mpr ⟨hp, hd⟩⟩
        invFun := fun ⟨p, hp⟩ => ⟨⟨p, (mem_filter.mp hp).1⟩, (mem_filter.mp hp).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eL, Fintype.card_coe]
    exact card_factorSet_degree_eq_count hm hsq d
  have hcardR (d : ℕ) : Fintype.card (fiberR d) = m.count d := by
    let eR : fiberR d ≃ ↥((partLabels m).filter fun x => x.1 = d) :=
      { toFun := fun ⟨⟨x, hx⟩, hd⟩ => ⟨x, mem_filter.mpr ⟨hx, hd⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, (mem_filter.mp hx).1⟩, (mem_filter.mp hx).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eR, Fintype.card_coe]
    exact card_partLabels_degree_eq_count m d
  let eFiber (d : ℕ) : fiberL d ≃ fiberR d :=
    Fintype.equivOfCardEq ((hcardL d).trans (hcardR d).symm)
  let eSigmaL : ↥(AsymmetricRough.factorSet f) ≃ Σ d : ℕ, fiberL d :=
    { toFun := fun p => ⟨p.1.natDegree, ⟨p, rfl⟩⟩
      invFun := fun z => z.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨d, ⟨p, hp⟩⟩ => by subst hp; rfl }
  let eSigmaR : (Σ d : ℕ, fiberR d) ≃ ↥(partLabels m) :=
    { toFun := fun z => z.2.1
      invFun := fun x => ⟨x.1.1, ⟨x, rfl⟩⟩
      left_inv := fun ⟨d, ⟨x, hx⟩⟩ => by subst hx; rfl
      right_inv := fun _ => rfl }
  exact (eSigmaL.trans (Equiv.sigmaCongrRight eFiber)).trans eSigmaR

theorem factorSetEquivPartLabels_degree {f : F[X]} (hm : f.Monic) (hsq : Squarefree f)
    (p : ↥(AsymmetricRough.factorSet f)) :
    (factorSetEquivPartLabels hm hsq p).1.1 = p.1.natDegree := by
  dsimp only [factorSetEquivPartLabels, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  exact ((Fintype.equivOfCardEq _ :
    { q : ↥(AsymmetricRough.factorSet f) // q.1.natDegree = p.1.natDegree } ≃
      { x : ↥(partLabels (AsymmetricRough.factorDegreeType f)) // x.1.1 = p.1.natDegree })
    ⟨p, rfl⟩).2

/-- Finite set of all `y`-rough squarefree monic polynomials of degree at most `D`. -/
def squarefreeRoughDivisors (F : Type*) [Field F] [Fintype F] (y D : ℕ) : Finset F[X] :=
  (((univ : Finset (Σ d : Fin (D + 1), M F d.val)).image fun z => z.2.val).filter
    fun E => Squarefree E ∧ ∀ π ∈ AsymmetricRough.factorSet E, y < π.natDegree)

theorem mem_squarefreeRoughDivisors [Fintype F] {y D : ℕ} {E : F[X]} :
    E ∈ squarefreeRoughDivisors F y D ↔
      E.Monic ∧ Squarefree E ∧ E.natDegree ≤ D ∧
        ∀ π ∈ AsymmetricRough.factorSet E, y < π.natDegree := by
  unfold squarefreeRoughDivisors
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨d, A⟩, rfl⟩, hsq, hrough⟩
    exact ⟨A.2.1, hsq, by rw [A.2.2]; exact Nat.le_of_lt_succ d.isLt, hrough⟩
  · rintro ⟨hm, hsq, hdeg, hrough⟩
    exact ⟨⟨⟨⟨E.natDegree, Nat.lt_succ_of_le hdeg⟩, ⟨E, hm, rfl⟩⟩, rfl⟩, hsq, hrough⟩

/-- **Exact Divisor-Sum Identity for General Unsigned Marks on `Rough F n y`**:
For any `n > 0`, `c ≥ 0`, weight `φ : ℝ → ℝ`, and `X ∈ Rough F n y`, `unsignedMarkType n c φ`
equals the Möbius-weighted sum over all `y`-rough squarefree monic divisors `E ∣ X` of degree
at most `⌊c n⌋`. -/
theorem unsignedMarkType_eq_divisor_sum [Fintype F] {n y : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (φ : ℝ → ℝ) {X : F[X]} (hX : X ∈ Rough F n y) :
    unsignedMarkType n c φ (AsymmetricRough.factorDegreeType X) =
      ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
        if E ∣ X then (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ)) else 0 := by
  have hm := hX.1.1
  have hsq := hX.2.1
  have hrough := ((AsymmetricRough.mem_rough_iff_factors n y).mp hX).2.2
  -- Step 1: transfer from `partLabels (factorDegreeType X)` to `factorSet X`.
  let wF : ↥(AsymmetricRough.factorSet X) → ℝ := fun p => (p.1.natDegree : ℝ) / (n : ℝ)
  have hstep1 :
      unsignedMarkType n c φ (AsymmetricRough.factorDegreeType X) =
        ∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ≤ c then mobiusSign s * φ (mass wF s) else 0 := by
    unfold unsignedMarkType
    symm
    refine sum_unsigned_equiv (factorSetEquivPartLabels hm hsq) wF
      (partWeight n (AsymmetricRough.factorDegreeType X)) (fun p => ?_) c φ
    unfold wF partWeight
    rw [factorSetEquivPartLabels_degree hm hsq p]
  -- Step 2: transfer from `Finset ↥(factorSet X)` to `(factorSet X).powerset`.
  let liftSet : Finset ↥(AsymmetricRough.factorSet X) → Finset F[X] :=
    fun s => s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hstep2 :
      (∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ≤ c then mobiusSign s * φ (mass wF s) else 0) =
        ∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ≤ c then
            (-1 : ℝ) ^ S.card * φ (((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ))
          else 0 := by
    refine Finset.sum_nbij' liftSet
      (fun S => (AsymmetricRough.factorSet X).attach.filter fun p => p.1 ∈ S)
      (fun s _ => mem_powerset.mpr fun p hp => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
        exact q.2)
      (fun _ _ => mem_univ _)
      (fun s _ => by
        ext ⟨p, hp⟩
        simp [liftSet])
      (fun S hS => by
        ext p
        simp only [liftSet, Finset.mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨⟨p, mem_powerset.mp hS hp⟩, hp, rfl⟩)
      (fun s _ => ?_)
    have hcard : (liftSet s).card = s.card := Finset.card_map _
    have hmass : mass wF s = ((∑ p ∈ liftSet s, p.natDegree : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass wF liftSet
      rw [Finset.sum_map, Nat.cast_sum, Finset.sum_div]
      rfl
    rw [hmass, mobiusSign, hcard]
  -- Step 3: transfer from `(factorSet X).powerset` to `squarefreeMonicDivisors X` via `factorProduct`.
  have hfs_prop : ∀ p ∈ AsymmetricRough.factorSet X, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hm.ne_zero).mp hp
    ⟨h.1, h.2.1⟩
  have hfp_inj : Set.InjOn factorProduct ((AsymmetricRough.factorSet X).powerset : Set (Finset F[X])) := by
    intro S hS T hT hEq
    have hS' := mem_powerset.mp hS
    have hT' := mem_powerset.mp hT
    have hnorm : ∀ U : Finset F[X], U ⊆ AsymmetricRough.factorSet X →
        normalizedFactors (factorProduct U) = U.val := fun U hU => by
      have hU' : ∀ p ∈ U, Irreducible p ∧ p.Monic := fun p hp => hfs_prop p (hU hp)
      rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
        normalizedFactors_prod_eq _ (fun p hp => (hU' p hp).1)]
      calc
        U.val.map normalize = U.val.map id :=
          Multiset.map_congr rfl fun p hp => (hU' p hp).2.normalize_eq_self
        _ = U.val := Multiset.map_id _
    apply Finset.val_injective
    rw [← hnorm S hS', ← hnorm T hT', hEq]
  have hstep3 :
      (∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ≤ c then
            (-1 : ℝ) ^ S.card * φ (((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ))
          else 0) =
        ∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ≤ c then
            (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ))
          else 0 := by
    have himg : squarefreeMonicDivisors X =
        (AsymmetricRough.factorSet X).powerset.image factorProduct := rfl
    rw [himg, Finset.sum_image hfp_inj]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' := mem_powerset.mp hS
    have hSm : ∀ p ∈ S, p.Monic := fun p hp => (hfs_prop p (hS' hp)).2
    have hSi : ∀ p ∈ S, Irreducible p := fun p hp => (hfs_prop p (hS' hp)).1
    have hdeg : (factorProduct S).natDegree = ∑ p ∈ S, p.natDegree :=
      natDegree_prod_of_monic S id hSm
    have hnorm : normalizedFactors (factorProduct S) = S.val := by
      rw [show factorProduct S = S.val.prod by simp [factorProduct, Finset.prod_val],
        normalizedFactors_prod_eq _ hSi]
      calc
        S.val.map normalize = S.val.map id :=
          Multiset.map_congr rfl fun p hp => (hSm p hp).normalize_eq_self
        _ = S.val := Multiset.map_id _
    have hsqS : Squarefree (factorProduct S) :=
      (squarefree_iff_nodup_normalizedFactors (monic_prod_of_monic S id hSm).ne_zero).mpr
        (hnorm.symm ▸ S.nodup)
    have hmobS : (moebius F (factorProduct S) : ℝ) = (-1 : ℝ) ^ S.card := by
      unfold moebius
      rw [hsqS.moebius_eq]
      have hcard : (UniqueFactorizationMonoid.factors (factorProduct S)).card = S.card := by
        simpa only [normalizedFactors, Multiset.card_map, Finset.card_def] using congrArg Multiset.card hnorm
      rw [hcard]
      push_cast
      rfl
    rw [hdeg, hmobS]
  -- Step 4: rewrite the filtered sum over `squarefreeMonicDivisors X` as a sum over
  -- `squarefreeRoughDivisors F y ⌊c n⌋`.
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdeg_iff (E : F[X]) :
      (E.natDegree : ℝ) / (n : ℝ) ≤ c ↔ E.natDegree ≤ Nat.floor (c * (n : ℝ)) := by
    rw [div_le_iff₀ hnpos, Nat.le_floor_iff (mul_nonneg hc hnpos.le)]
  have hstep4 :
      (∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ≤ c then
            (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ))
          else 0) =
        ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
          if E ∣ X then (moebius F E : ℝ) * φ ((E.natDegree : ℝ) / (n : ℝ)) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext E
    simp only [mem_filter, mem_squarefreeMonicDivisors hsq, mem_squarefreeRoughDivisors, hdeg_iff]
    constructor
    · rintro ⟨⟨hEm, hEX⟩, hEdeg⟩
      refine ⟨⟨hEm, hsq.squarefree_of_dvd hEX, hEdeg, fun π hπ => ?_⟩, hEX⟩
      have hπf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hπ
      exact hrough π ((AsymmetricRough.mem_factorSet hm.ne_zero).mpr
        ⟨hπf.1, hπf.2.1, hπf.2.2.trans hEX⟩)
    · rintro ⟨⟨hEm, _, hEdeg, _⟩, hEX⟩
      exact ⟨⟨hEm, hEX⟩, hEdeg⟩
  rw [hstep1, hstep2, hstep3, hstep4]

/-- Finite set of coprime pairs `(E, J)` of `y`-rough squarefree monic divisors with degrees
at most `D₁` and `D₂`. -/
def coprimeRoughDivisorPairs (F : Type*) [Field F] [Fintype F] (y D₁ D₂ : ℕ) :
    Finset (F[X] × F[X]) :=
  (squarefreeRoughDivisors F y D₁ ×ˢ squarefreeRoughDivisors F y D₂).filter
    fun p => IsCoprime p.1 p.2

theorem mem_coprimeRoughDivisorPairs [Fintype F] {y D₁ D₂ : ℕ} {p : F[X] × F[X]} :
    p ∈ coprimeRoughDivisorPairs F y D₁ D₂ ↔
      p.1 ∈ squarefreeRoughDivisors F y D₁ ∧
      p.2 ∈ squarefreeRoughDivisors F y D₂ ∧
      IsCoprime p.1 p.2 := by
  simp [coprimeRoughDivisorPairs, and_assoc]

/-- Exact coprime divisor-pair product formula for two unsigned marks on a squarefree rough pair
`(X, Y)`. -/
theorem unsignedMark_pair_eq_coprime_divisor_sum [Fintype F] {n y : ℕ} (hn : 0 < n)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (φ₁ φ₂ : ℝ → ℝ)
    {X Y : F[X]} (hX : X ∈ Rough F n y) (hY : Y ∈ Rough F n y) (hsq : Squarefree (X * Y)) :
    unsignedMarkType n c₁ φ₁ (AsymmetricRough.factorDegreeType X) *
        unsignedMarkType n c₂ φ₂ (AsymmetricRough.factorDegreeType Y) =
      ∑ p ∈ coprimeRoughDivisorPairs F y (Nat.floor (c₁ * (n : ℝ))) (Nat.floor (c₂ * (n : ℝ))),
        if p.1 ∣ X ∧ p.2 ∣ Y then
          (moebius F p.1 : ℝ) * (moebius F p.2 : ℝ) *
            φ₁ ((p.1.natDegree : ℝ) / (n : ℝ)) * φ₂ ((p.2.natDegree : ℝ) / (n : ℝ))
        else 0 := by
  rw [unsignedMarkType_eq_divisor_sum hn hc₁ φ₁ hX,
    unsignedMarkType_eq_divisor_sum hn hc₂ φ₂ hY,
    Finset.sum_mul_sum, ← Finset.sum_product']
  have hcopXY : IsCoprime X Y :=
    isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hsq).1
  unfold coprimeRoughDivisorPairs
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hdiv : p.1 ∣ X ∧ p.2 ∣ Y
  · have hcop : IsCoprime p.1 p.2 := by
      obtain ⟨a, b, hab⟩ := hcopXY
      obtain ⟨c, hc⟩ := hdiv.1
      obtain ⟨d, hd⟩ := hdiv.2
      exact ⟨a * c, b * d, by rw [hc, hd] at hab; linear_combination hab⟩
    simp [hdiv, hcop]
    ring
  · by_cases hcop : IsCoprime p.1 p.2
    · by_cases h1 : p.1 ∣ X
      · have h2 : ¬ p.2 ∣ Y := fun h2 => hdiv ⟨h1, h2⟩
        simp [hcop, h1, h2]
      · simp [hcop, h1]
    · by_cases h1 : p.1 ∣ X
      · have h2 : ¬ p.2 ∣ Y := fun h2 => hdiv ⟨h1, h2⟩
        simp [hcop, h1, h2]
      · simp [hcop, h1]

end UnsignedDivisorRepresentation

/-! ## Section 2: Unconditional Large-Prime Non-Squarefree & Shared-Factor Tail Bounds -/

section LargePrimeTailBounds

variable {F : Type*} [Field F] [Fintype F]

/-- Any `X ∈ M F n` avoiding `smallPrimes F y` has at most `n / (y + 1)` distinct prime factors. -/
theorem card_factorSet_mul_le_of_no_smallPrimes {n y : ℕ} {X : F[X]}
    (hX : X ∈ M F n) (havoid : ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ X) :
    (AsymmetricRough.factorSet X).card * (y + 1) ≤ n := by
  have hprod_dvd : (∏ p ∈ AsymmetricRough.factorSet X, p) ∣ X := by
    have hle : (AsymmetricRough.factorSet X).val ≤ normalizedFactors X := by
      unfold AsymmetricRough.factorSet
      rw [Multiset.toFinset_val]
      exact Multiset.dedup_le _
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
    have hmul : (normalizedFactors X).prod = (AsymmetricRough.factorSet X).val.prod * t.prod := by
      rw [ht, Multiset.prod_add]
    have hnorm : (normalizedFactors X).prod = X := by
      rw [prod_normalizedFactors_eq hX.1.ne_zero, hX.1.normalize_eq_self]
    rw [hnorm] at hmul
    refine ⟨t.prod, ?_⟩
    simpa [Finset.prod_val] using hmul
  have hmonic : ∀ p ∈ AsymmetricRough.factorSet X, p.Monic := fun p hp =>
    ((AsymmetricRough.mem_factorSet hX.1.ne_zero).mp hp).2.1
  have hdeg_le : (∑ p ∈ AsymmetricRough.factorSet X, p.natDegree) ≤ n := by
    rw [← natDegree_prod_of_monic _ _ hmonic, ← hX.2]
    exact natDegree_le_of_dvd hprod_dvd hX.1.ne_zero
  have hgt : ∀ p ∈ AsymmetricRough.factorSet X, y + 1 ≤ p.natDegree := fun p hp => by
    have hf := (AsymmetricRough.mem_factorSet hX.1.ne_zero).mp hp
    by_contra hle
    exact havoid p (mem_smallPrimes.mpr ⟨hf.2.1, hf.1, by omega⟩) hf.2.2
  calc
    (AsymmetricRough.factorSet X).card * (y + 1)
      = ∑ _p ∈ AsymmetricRough.factorSet X, (y + 1) := by simp
    _ ≤ ∑ p ∈ AsymmetricRough.factorSet X, p.natDegree := Finset.sum_le_sum hgt
    _ ≤ n := hdeg_le

/-- For `0 < κ < 1`, `n > 0`, and `y = roughCutoff κ n`, every `X ∈ M F n` avoiding `smallPrimes F y`
has at most `⌊1 / κ⌋` distinct monic prime factors. -/
theorem card_factorSet_le_floor_inv {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {X : F[X]} (hX : X ∈ M F n)
    (havoid : ∀ π ∈ smallPrimes (F := F) (roughCutoff κ n), ¬ π ∣ X) :
    (AsymmetricRough.factorSet X).card ≤ Nat.floor (1 / κ) := by
  have hy : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
  have hmul := card_factorSet_mul_le_of_no_smallPrimes hX havoid
  have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
    rw [hy]
    exact Nat.lt_floor_add_one _
  have hmulR : ((AsymmetricRough.factorSet X).card : ℝ) * ((roughCutoff κ n : ℝ) + 1) ≤ (n : ℝ) := by
    exact_mod_cast hmul
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard_le : ((AsymmetricRough.factorSet X).card : ℝ) ≤ 1 / κ := by
    rw [le_div_iff₀ hκ0]
    have h1 : ((AsymmetricRough.factorSet X).card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) := by
      have h0 : (0 : ℝ) ≤ ((AsymmetricRough.factorSet X).card : ℝ) := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_left hlt.le h0).trans hmulR
    nlinarith
  exact (Nat.le_floor_iff (by positivity)).mpr hcard_le

/-- Every `X ∈ M F n` avoiding `smallPrimes F y` has at most `2 ^ (factorSet X).card`
squarefree monic divisors in `squarefreeRoughDivisors F y D`. -/
theorem card_squarefreeRoughDivisors_dvd_le {n y D : ℕ} {X : F[X]} (hX : X ∈ M F n) :
    ((squarefreeRoughDivisors F y D).filter fun E => E ∣ X).card ≤
      2 ^ (AsymmetricRough.factorSet X).card := by
  have hsub : ((squarefreeRoughDivisors F y D).filter fun E => E ∣ X) ⊆
      (AsymmetricRough.factorSet X).powerset.image factorProduct := by
    intro E hE
    obtain ⟨hEmem, hEX⟩ := mem_filter.mp hE
    obtain ⟨hEm, hEsq, _, _⟩ := mem_squarefreeRoughDivisors.mp hEmem
    have hnd := (squarefree_iff_nodup_normalizedFactors hEm.ne_zero).mp hEsq
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hEm.ne_zero hX.1.ne_zero).mp hEX
    refine mem_image.mpr ⟨AsymmetricRough.factorSet E, mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
    · exact prod_factorSet_eq hEm hEsq
  calc
    ((squarefreeRoughDivisors F y D).filter fun E => E ∣ X).card
      ≤ ((AsymmetricRough.factorSet X).powerset.image factorProduct).card := Finset.card_le_card hsub
    _ ≤ (AsymmetricRough.factorSet X).powerset.card := Finset.card_image_le
    _ = 2 ^ (AsymmetricRough.factorSet X).card := Finset.card_powerset _

/-- Exact count of `A ∈ M F n` divisible by a fixed monic polynomial `D` with `D.natDegree ≤ n`. -/
theorem card_monic_dvd_eq (n : ℕ) {D : F[X]} (hDm : D.Monic) (hD : D.natDegree ≤ n) :
    (Finset.univ.filter fun A : M F n => D ∣ A.1).card = (Fintype.card F) ^ (n - D.natDegree) := by
  have hcard := card_monic_congr n D 0 hDm hD
  have hEq : (Finset.univ.filter fun A : M F n => D ∣ A.1).card =
      Nat.card { A : M F n // D ∣ A.1 - 0 } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext A
    simp
  rw [hEq, hcard]

/-- Unconditional upper bound on monic degree-`n` polynomials divisible by the square of a monic
prime of degree `> y`: at most `n * q ^ (n - y - 1)`. -/
theorem card_large_prime_sq_dvd_le (n y : ℕ) :
    (Finset.univ.filter fun A : M F n =>
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1).card ≤
      n * (Fintype.card F) ^ (n - y - 1) := by
  let S : Finset (M F n) := Finset.univ.filter fun A : M F n =>
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1
  let Dset : Finset ℕ := Finset.Ioc y (n / 2)
  have hcov : S ⊆ Dset.biUnion fun d =>
      (Finset.univ : Finset (M F d)).biUnion fun P =>
        Finset.univ.filter fun A : M F n => P.1 ^ 2 ∣ A.1 := by
    intro A hA
    obtain ⟨_, P, hPm, _, hPgt, hP2⟩ := mem_filter.mp hA
    have hP2deg : (P ^ 2).natDegree ≤ n := by
      rw [← A.2.2]
      exact natDegree_le_of_dvd hP2 A.2.1.ne_zero
    rw [hPm.natDegree_pow] at hP2deg
    have hdmem : P.natDegree ∈ Dset := mem_Ioc.mpr ⟨hPgt, by omega⟩
    exact mem_biUnion.mpr ⟨P.natDegree, hdmem,
      mem_biUnion.mpr ⟨⟨P, hPm, rfl⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hP2⟩⟩⟩
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos (α := F)
  calc
    S.card ≤ (Dset.biUnion fun d =>
        (Finset.univ : Finset (M F d)).biUnion fun P =>
          Finset.univ.filter fun A : M F n => P.1 ^ 2 ∣ A.1).card := Finset.card_le_card hcov
    _ ≤ ∑ d ∈ Dset, ((Finset.univ : Finset (M F d)).biUnion fun P =>
          Finset.univ.filter fun A : M F n => P.1 ^ 2 ∣ A.1).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Dset, ∑ P : M F d, (Finset.univ.filter fun A : M F n => P.1 ^ 2 ∣ A.1).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ = ∑ d ∈ Dset, (Fintype.card F) ^ (n - d) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdle : 2 * d ≤ n := by have := (mem_Ioc.mp hd).2; omega
          have hterm : ∀ P : M F d,
              (Finset.univ.filter fun A : M F n => P.1 ^ 2 ∣ A.1).card =
                (Fintype.card F) ^ (n - 2 * d) := fun P => by
            have hP2m : (P.1 ^ 2).Monic := P.2.1.pow 2
            have hP2d : (P.1 ^ 2).natDegree = 2 * d := by rw [P.2.1.natDegree_pow, P.2.2]
            rw [card_monic_dvd_eq n hP2m (hP2d.le.trans hdle), hP2d]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_M, ← pow_add]
          congr 1
          omega
    _ ≤ ∑ _d ∈ Dset, (Fintype.card F) ^ (n - y - 1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hgt := (mem_Ioc.mp hd).1
          exact Nat.pow_le_pow_right hq1 (by omega)
    _ = Dset.card * (Fintype.card F) ^ (n - y - 1) := by simp
    _ ≤ n * (Fintype.card F) ^ (n - y - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.card_Ioc]
          omega

omit [Fintype F] in
/-- Degree bound `h.natDegree ≤ n` for every admissible shift `h ∈ admissibleShift F n slope`. -/
theorem natDegree_le_of_admissibleShift {n : ℕ} {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) : h.natDegree ≤ n := by
  have hsub : (h - C (1 - (slope : F)) * X ^ n).natDegree ≤ n := by
    by_cases hz : h - C (1 - (slope : F)) * X ^ n = 0
    · rw [hz, natDegree_zero]
      exact Nat.zero_le n
    · have hlt := Polynomial.mem_degreeLT.mp hh.2
      rw [degree_eq_natDegree hz, Nat.cast_lt] at hlt
      omega
  have hterm : (C (1 - (slope : F)) * X ^ n).natDegree ≤ n :=
    natDegree_mul_le.trans (by simp)
  have heq : h = (h - C (1 - (slope : F)) * X ^ n) + C (1 - (slope : F)) * X ^ n := by ring
  rw [heq]
  exact (natDegree_add_le _ _).trans (max_le hsub hterm)

/-- Unconditional upper bound on `A ∈ M F n` sharing a monic prime factor of degree `> y` with
`affine F slope h A`: at most `n * q ^ (n - y - 1)`. -/
theorem card_large_shared_prime_le {n y : ℕ} {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) :
    (Finset.univ.filter fun A : M F n =>
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧
        P ∣ A.1 ∧ P ∣ affine F slope h A.1).card ≤
      n * (Fintype.card F) ^ (n - y - 1) := by
  let S : Finset (M F n) := Finset.univ.filter fun A : M F n =>
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧
      P ∣ A.1 ∧ P ∣ affine F slope h A.1
  let Hset : Finset F[X] := (AsymmetricRough.factorSet h).filter fun P => y < P.natDegree ∧ P.natDegree ≤ n
  have hcov : S ⊆ Hset.biUnion fun P => Finset.univ.filter fun A : M F n => P ∣ A.1 := by
    intro A hA
    obtain ⟨_, P, hPm, hPi, hPgt, hPA, hPY⟩ := mem_filter.mp hA
    have hPh : P ∣ h := (dvd_affine_iff_dvd_shift slope hPA).mp hPY
    have hPle : P.natDegree ≤ n := by
      rw [← A.2.2]
      exact natDegree_le_of_dvd hPA A.2.1.ne_zero
    have hPmem : P ∈ Hset := mem_filter.mpr
      ⟨(AsymmetricRough.mem_factorSet hh.1).mpr ⟨hPi, hPm, hPh⟩, hPgt, hPle⟩
    exact mem_biUnion.mpr ⟨P, hPmem, mem_filter.mpr ⟨mem_univ _, hPA⟩⟩
  have hHcard : Hset.card ≤ n := by
    have h1 : Hset.card ≤ (AsymmetricRough.factorSet h).card := Finset.card_le_card (filter_subset _ _)
    have hprod_dvd : (∏ P ∈ AsymmetricRough.factorSet h, P) ∣ h := by
      have hle : (AsymmetricRough.factorSet h).val ≤ normalizedFactors h := by
        unfold AsymmetricRough.factorSet
        rw [Multiset.toFinset_val]
        exact Multiset.dedup_le _
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
      have hmul : (normalizedFactors h).prod = (AsymmetricRough.factorSet h).val.prod * t.prod := by
        rw [ht, Multiset.prod_add]
      have ha : Associated (normalizedFactors h).prod h := prod_normalizedFactors hh.1
      obtain ⟨u, hu⟩ := ha
      refine ⟨t.prod * (u : F[X]), ?_⟩
      calc
        h = (normalizedFactors h).prod * (u : F[X]) := hu.symm
        _ = (AsymmetricRough.factorSet h).val.prod * t.prod * (u : F[X]) := by rw [hmul]
        _ = (∏ P ∈ AsymmetricRough.factorSet h, P) * (t.prod * (u : F[X])) := by
            simp [Finset.prod_val, mul_assoc]
    have hmon : ∀ P ∈ AsymmetricRough.factorSet h, P.Monic := fun P hP =>
      ((AsymmetricRough.mem_factorSet hh.1).mp hP).2.1
    have hpos : ∀ P ∈ AsymmetricRough.factorSet h, 1 ≤ P.natDegree := fun P hP =>
      ((AsymmetricRough.mem_factorSet hh.1).mp hP).1.natDegree_pos
    have h2 : (AsymmetricRough.factorSet h).card ≤ h.natDegree := by
      calc
        (AsymmetricRough.factorSet h).card
          = ∑ _P ∈ AsymmetricRough.factorSet h, 1 := by simp
        _ ≤ ∑ P ∈ AsymmetricRough.factorSet h, P.natDegree := Finset.sum_le_sum hpos
        _ = (∏ P ∈ AsymmetricRough.factorSet h, P).natDegree :=
            (natDegree_prod_of_monic _ _ hmon).symm
        _ ≤ h.natDegree := natDegree_le_of_dvd hprod_dvd hh.1
    exact h1.trans (h2.trans (natDegree_le_of_admissibleShift hh))
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos (α := F)
  calc
    S.card ≤ (Hset.biUnion fun P => Finset.univ.filter fun A : M F n => P ∣ A.1).card :=
          Finset.card_le_card hcov
    _ ≤ ∑ P ∈ Hset, (Finset.univ.filter fun A : M F n => P ∣ A.1).card := Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ Hset, (Fintype.card F) ^ (n - y - 1) := by
          refine Finset.sum_le_sum fun P hP => ?_
          obtain ⟨hPfac, hPgt, hPle⟩ := mem_filter.mp hP
          have hPm := ((AsymmetricRough.mem_factorSet hh.1).mp hPfac).2.1
          rw [card_monic_dvd_eq n hPm hPle]
          exact Nat.pow_le_pow_right hq1 (by omega)
    _ = Hset.card * (Fintype.card F) ^ (n - y - 1) := by simp
    _ ≤ n * (Fintype.card F) ^ (n - y - 1) := Nat.mul_le_mul_right _ hHcard

/-- **Total Non-Squarefree / Shared-Prime Exceptional Count on `M F n`**:
At most `3 * n * q ^ (n - y - 1)` elements `A ∈ M F n` avoid `smallPrimes F y` on both `A` and
`affine F slope h A` while failing `Squarefree (A * affine F slope h A)`. -/
theorem card_noSmallPrimes_not_squarefree_mul_le {n y : ℕ} {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) :
    (Finset.univ.filter fun A : M F n =>
      (∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)) ∧
        ¬ Squarefree (A.1 * affine F slope h A.1)).card ≤
      3 * n * (Fintype.card F) ^ (n - y - 1) := by
  let Bad : Finset (M F n) := Finset.univ.filter fun A : M F n =>
    (∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)) ∧
      ¬ Squarefree (A.1 * affine F slope h A.1)
  let B₁ : Finset (M F n) := Finset.univ.filter fun A : M F n =>
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1
  let B₂ : Finset (M F n) := Finset.univ.filter fun A : M F n =>
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ affine F slope h A.1
  let B₃ : Finset (M F n) := Finset.univ.filter fun A : M F n =>
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ∣ A.1 ∧ P ∣ affine F slope h A.1
  have hcov : Bad ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro A hA
    obtain ⟨_, havoid, hnsq⟩ := mem_filter.mp hA
    have hYmem : affine F slope h A.1 ∈ M F n := (affine_mem_M_iff F hh).mpr A.2
    have hprod_nz : A.1 * affine F slope h A.1 ≠ 0 := mul_ne_zero A.2.1.ne_zero hYmem.1.ne_zero
    have hdup : ¬ (normalizedFactors (A.1 * affine F slope h A.1)).Nodup :=
      mt (squarefree_iff_nodup_normalizedFactors hprod_nz).mpr hnsq
    -- Extract a repeated normalized prime factor `P` with `P ^ 2 ∣ A * Y`.
    have hexP : ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P ^ 2 ∣ A.1 * affine F slope h A.1 := by
      by_contra hall
      push Not at hall
      apply hdup
      rw [Multiset.nodup_iff_count_le_one]
      intro P
      by_contra hgt
      have hge2 : 2 ≤ (normalizedFactors (A.1 * affine F slope h A.1)).count P := by omega
      have hmemP : P ∈ normalizedFactors (A.1 * affine F slope h A.1) :=
        Multiset.count_pos.mp (by omega)
      have hPf := (Polynomial.mem_normalizedFactors_iff hprod_nz).mp hmemP
      have hrep : Multiset.replicate 2 P ≤ normalizedFactors (A.1 * affine F slope h A.1) :=
        Multiset.le_count_iff_replicate_le.mp hge2
      have hdvd2 : P ^ 2 ∣ A.1 * affine F slope h A.1 := by
        have h1 : (Multiset.replicate 2 P).prod ∣ (normalizedFactors (A.1 * affine F slope h A.1)).prod :=
          Multiset.prod_dvd_prod_of_le hrep
        rw [Multiset.prod_replicate] at h1
        exact h1.trans (prod_normalizedFactors hprod_nz).dvd
      exact hall P hPf.2.1 hPf.1 hdvd2
    obtain ⟨P, hPm, hPi, hP2⟩ := hexP
    have hPprime : Prime P := irreducible_iff_prime.mp hPi
    have hPgt : y < P.natDegree := by
      by_contra hle
      have hPsmall : P ∈ smallPrimes (F := F) y := mem_smallPrimes.mpr ⟨hPm, hPi, by omega⟩
      have hPdvd : P ∣ A.1 * affine F slope h A.1 := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2
      exact havoid P hPsmall (hPprime.dvd_mul.mp hPdvd)
    by_cases hPA : P ∣ A.1
    · by_cases hPY : P ∣ affine F slope h A.1
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, P, hPm, hPi, hPgt, hPA, hPY⟩)
      · have hcop : IsCoprime (P ^ 2) (affine F slope h A.1) :=
          (isRelPrime_iff_isCoprime.mp (hPi.isRelPrime_iff_not_dvd.mpr hPY)).pow_left
        have hP2A : P ^ 2 ∣ A.1 := hcop.dvd_of_dvd_mul_right hP2
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, P, hPm, hPi, hPgt, hP2A⟩))
    · have hcop : IsCoprime (P ^ 2) A.1 :=
        (isRelPrime_iff_isCoprime.mp (hPi.isRelPrime_iff_not_dvd.mpr hPA)).pow_left
      have hP2Y : P ^ 2 ∣ affine F slope h A.1 := hcop.dvd_of_dvd_mul_left hP2
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, P, hPm, hPi, hPgt, hP2Y⟩))
  have hB₂_eq : B₂.card = B₁.card := by
    let e : M F n ≃ M F n := affineMonicEquiv F hh
    refine Finset.card_bij (fun A _ => e A)
      (fun A hA => by
        obtain ⟨_, P, hPm, hPi, hPgt, hP2⟩ := mem_filter.mp hA
        exact mem_filter.mpr ⟨mem_univ _, P, hPm, hPi, hPgt, hP2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun B hB => by
        refine ⟨e.symm B, ?_, e.apply_symm_apply B⟩
        obtain ⟨_, P, hPm, hPi, hPgt, hP2⟩ := mem_filter.mp hB
        refine mem_filter.mpr ⟨mem_univ _, P, hPm, hPi, hPgt, ?_⟩
        have he : affine F slope h (e.symm B).1 = B.1 := congrArg Subtype.val (e.apply_symm_apply B)
        rw [he]
        exact hP2)
  have h1 : B₁.card ≤ n * (Fintype.card F) ^ (n - y - 1) :=
    card_large_prime_sq_dvd_le (F := F) n y
  have h3 : B₃.card ≤ n * (Fintype.card F) ^ (n - y - 1) :=
    card_large_shared_prime_le (F := F) (y := y) hh
  calc
    Bad.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card hcov
    _ ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
    _ ≤ B₁.card + B₂.card + B₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = B₁.card + B₁.card + B₃.card := by rw [hB₂_eq]
    _ ≤ n * (Fintype.card F) ^ (n - y - 1) + n * (Fintype.card F) ^ (n - y - 1) +
        n * (Fintype.card F) ^ (n - y - 1) := by omega
    _ = 3 * n * (Fintype.card F) ^ (n - y - 1) := by ring

end LargePrimeTailBounds

/-! ## Section 3: Concrete Pair-Sum to Dyadic Fundamental Lemma & Singular-Series Comparison -/

section ConcreteUnsignedSieveBridge

variable {F : Type*} [Field F] [Fintype F]

/-- For any `y`-rough monic divisors `E, J`, `offMarkPrimes F E J y` coincides with
`smallPrimes F y` (every prime of degree `≤ y` is automatically coprime to `E * J`). -/
theorem offMarkPrimes_eq_smallPrimes_of_rough {y D₁ D₂ : ℕ} {E J : F[X]}
    (hE : E ∈ squarefreeRoughDivisors F y D₁) (hJ : J ∈ squarefreeRoughDivisors F y D₂) :
    offMarkPrimes F E J y = smallPrimes (F := F) y := by
  obtain ⟨hEm, _, _, hErough⟩ := mem_squarefreeRoughDivisors.mp hE
  obtain ⟨hJm, _, _, hJrough⟩ := mem_squarefreeRoughDivisors.mp hJ
  ext π
  rw [mem_offMarkPrimes_iff, mem_smallPrimes]
  constructor
  · rintro ⟨hm, hi, _, hle⟩
    exact ⟨hm, hi, hle⟩
  · rintro ⟨hm, hi, hle⟩
    refine ⟨hm, hi, ?_, hle⟩
    have hnotE : ¬ π ∣ E := fun hdiv =>
      (not_lt_of_ge hle) (hErough π ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hi, hm, hdiv⟩))
    have hnotJ : ¬ π ∣ J := fun hdiv =>
      (not_lt_of_ge hle) (hJrough π ((AsymmetricRough.mem_factorSet hJm.ne_zero).mpr ⟨hi, hm, hdiv⟩))
    have hcE : IsCoprime E π :=
      (isRelPrime_iff_isCoprime.mp (hi.isRelPrime_iff_not_dvd.mpr hnotE)).symm
    have hcJ : IsCoprime J π :=
      (isRelPrime_iff_isCoprime.mp (hi.isRelPrime_iff_not_dvd.mpr hnotJ)).symm
    exact hcE.mul_left hcJ

/-- Weight function `α(E, J) = μ(E) μ(J) φ₁(deg E / n) φ₂(deg J / n)` attached to a pair of
unsigned marks. -/
def unsignedPairWeight (n : ℕ) (φ₁ φ₂ : ℝ → ℝ) (p : F[X] × F[X]) : ℝ :=
  (moebius F p.1 : ℝ) * (moebius F p.2 : ℝ) *
    φ₁ ((p.1.natDegree : ℝ) / (n : ℝ)) * φ₂ ((p.2.natDegree : ℝ) / (n : ℝ))

omit [Fintype F] in
theorem abs_unsignedPairWeight_le (n : ℕ) {φ₁ φ₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hφ₁ : ∀ t, |φ₁ t| ≤ M₁) (hφ₂ : ∀ t, |φ₂ t| ≤ M₂) (p : F[X] × F[X]) :
    |unsignedPairWeight (F := F) n φ₁ φ₂ p| ≤ M₁ * M₂ := by
  have hμ : ∀ f : F[X], |(moebius F f : ℝ)| ≤ 1 := fun f => by
    unfold moebius
    by_cases hsq : Squarefree f
    · rw [hsq.moebius_eq]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    · simp [UniqueFactorizationMonoid.moebius, hsq]
  unfold unsignedPairWeight
  rw [abs_mul, abs_mul, abs_mul]
  have h1 : |(moebius F p.1 : ℝ)| * |(moebius F p.2 : ℝ)| ≤ 1 := by
    calc
      |(moebius F p.1 : ℝ)| * |(moebius F p.2 : ℝ)| ≤ 1 * 1 :=
        mul_le_mul (hμ p.1) (hμ p.2) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : |φ₁ ((p.1.natDegree : ℝ) / (n : ℝ))| * |φ₂ ((p.2.natDegree : ℝ) / (n : ℝ))| ≤ M₁ * M₂ :=
    mul_le_mul (hφ₁ _) (hφ₂ _) (abs_nonneg _) hM₁
  calc
    |(moebius F p.1 : ℝ)| * |(moebius F p.2 : ℝ)| * |φ₁ ((p.1.natDegree : ℝ) / (n : ℝ))| *
        |φ₂ ((p.2.natDegree : ℝ) / (n : ℝ))|
      = (|(moebius F p.1 : ℝ)| * |(moebius F p.2 : ℝ)|) *
          (|φ₁ ((p.1.natDegree : ℝ) / (n : ℝ))| * |φ₂ ((p.2.natDegree : ℝ) / (n : ℝ))|) := by ring
    _ ≤ 1 * (M₁ * M₂) := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = M₁ * M₂ := one_mul _

/-- **Exact Bridge from `AsymmetricRough.pairSum` to Anchored Avoid Counts**:
For any `0 < κ < 1`, `n > 0`, `y = roughCutoff κ n`, `0 ≤ c₁, c₂`, and bounded weights `φ₁, φ₂`,
the concrete rough `pairSum` of two unsigned marks matches the coprime divisor sum of
`anchoredAvoidCount` up to the explicit non-squarefree / shared-prime tail
`(M₁ * M₂) * 4 ^ ⌊1 / κ⌋ * (3 * n * q ^ (n - y - 1))`. -/
theorem pairSum_unsigned_sub_anchoredAvoid_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n : ℕ} (hn : 0 < n) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {φ₁ φ₂ : ℝ → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ₁ : ∀ t, |φ₁ t| ≤ M₁) (hφ₂ : ∀ t, |φ₂ t| ≤ M₂)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope) :
    let y := roughCutoff κ n
    let W := coprimeRoughDivisorPairs F y (Nat.floor (c₁ * (n : ℝ))) (Nat.floor (c₂ * (n : ℝ)))
    let α := unsignedPairWeight (F := F) n φ₁ φ₂
    |AsymmetricRough.pairSum n y y slope h
        (fun X Y => unsignedMarkType n c₁ φ₁ (AsymmetricRough.factorDegreeType X) *
          unsignedMarkType n c₂ φ₂ (AsymmetricRough.factorDegreeType Y)) -
      ∑ p ∈ W, α p * anchoredAvoidCount n slope h p.1 p.2 (offMarkPrimes F p.1 p.2 y)| ≤
      (M₁ * M₂) * (4 : ℝ) ^ (Nat.floor (1 / κ)) *
        (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - y - 1)) := by
  dsimp only
  set y := roughCutoff κ n
  set D₁ := Nat.floor (c₁ * (n : ℝ))
  set D₂ := Nat.floor (c₂ * (n : ℝ))
  set W := coprimeRoughDivisorPairs F y D₁ D₂
  set α := unsignedPairWeight (F := F) n φ₁ φ₂
  -- Swap the order of summation in the anchored avoid sum.
  have hAvoidSwap :
      (∑ p ∈ W, α p * anchoredAvoidCount n slope h p.1 p.2 (offMarkPrimes F p.1 p.2 y)) =
        ∑ A : M F n,
          if ∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1) then
            ∑ p ∈ W, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then α p else 0
          else 0 := by
    unfold anchoredAvoidCount
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hpt : ∀ p ∈ W,
        α p * (anchoredInd slope h p.1 p.2 A * anchoredAvoidMask slope h (offMarkPrimes F p.1 p.2 y) A) =
          if ∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1) then
            if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then α p else 0
          else 0 := fun p hp => by
      obtain ⟨h1, h2, _⟩ := mem_coprimeRoughDivisorPairs.mp hp
      rw [offMarkPrimes_eq_smallPrimes_of_rough h1 h2]
      unfold anchoredInd anchoredAvoidMask
      by_cases hav : ∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)
      · rw [ite_eq_left hav, ite_eq_left hav, mul_one]
        by_cases hd : p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1
        · rw [ite_eq_left hd, ite_eq_left hd, mul_one]
        · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]
      · rw [ite_eq_right hav, ite_eq_right hav, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hpt]
    by_cases hav : ∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)
    · rw [ite_eq_left hav]
      exact Finset.sum_congr rfl fun p _ => ite_eq_left hav
    · rw [ite_eq_right hav]
      exact Finset.sum_eq_zero fun p _ => ite_eq_right hav
  -- Rewrite the rough `pairSum` on the same `M F n` outer sum.
  have hPairEq :
      AsymmetricRough.pairSum n y y slope h
        (fun X Y => unsignedMarkType n c₁ φ₁ (AsymmetricRough.factorDegreeType X) *
          unsignedMarkType n c₂ φ₂ (AsymmetricRough.factorDegreeType Y)) =
        ∑ A : M F n,
          if (∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)) ∧
              Squarefree (A.1 * affine F slope h A.1) then
            ∑ p ∈ W, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then α p else 0
          else 0 := by
    unfold AsymmetricRough.pairSum
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    have hYmem : affine F slope h A.1 ∈ M F n := (affine_mem_M_iff F hh).mpr A.2
    have hcond_iff :
        (A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
          Squarefree (A.1 * affine F slope h A.1)) ↔
        ((∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)) ∧
          Squarefree (A.1 * affine F slope h A.1)) := by
      rw [rough_iff_no_smallPrime, rough_iff_no_smallPrime]
      constructor
      · rintro ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩, hsq⟩
        exact ⟨fun π hπ h => h.elim (h1 π hπ) (h2 π hπ), hsq⟩
      · rintro ⟨hav, hsq⟩
        exact ⟨⟨A.2, hsq.of_mul_left, fun π hπ h => hav π hπ (Or.inl h)⟩,
          ⟨hYmem, hsq.of_mul_right, fun π hπ h => hav π hπ (Or.inr h)⟩, hsq⟩
    by_cases hcond : A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
        Squarefree (A.1 * affine F slope h A.1)
    · rw [ite_eq_left hcond, ite_eq_left (hcond_iff.mp hcond)]
      exact unsignedMark_pair_eq_coprime_divisor_sum hn hc₁ hc₂ φ₁ φ₂ hcond.1 hcond.2.1 hcond.2.2
    · rw [ite_eq_right hcond, ite_eq_right (mt hcond_iff.mpr hcond)]
  -- Subtract the two sums: only the non-squarefree `NoSmallPrimes` set `Bad` survives!
  let Bad : Finset (M F n) := Finset.univ.filter fun A : M F n =>
    (∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)) ∧
      ¬ Squarefree (A.1 * affine F slope h A.1)
  have hDiff :
      AsymmetricRough.pairSum n y y slope h
        (fun X Y => unsignedMarkType n c₁ φ₁ (AsymmetricRough.factorDegreeType X) *
          unsignedMarkType n c₂ φ₂ (AsymmetricRough.factorDegreeType Y)) -
      ∑ p ∈ W, α p * anchoredAvoidCount n slope h p.1 p.2 (offMarkPrimes F p.1 p.2 y) =
      -(∑ A ∈ Bad, ∑ p ∈ W, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then α p else 0) := by
    rw [hPairEq, hAvoidSwap, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hav : ∀ π ∈ smallPrimes (F := F) y, ¬ (π ∣ A.1 ∨ π ∣ affine F slope h A.1)
    · by_cases hsq : Squarefree (A.1 * affine F slope h A.1)
      · rw [ite_eq_left ⟨hav, hsq⟩, ite_eq_left hav,
          ite_eq_right (fun h : _ ∧ ¬ Squarefree _ => h.2 hsq), sub_self]
      · rw [ite_eq_right (fun h : _ ∧ Squarefree _ => hsq h.2), ite_eq_left hav,
          ite_eq_left ⟨hav, hsq⟩, zero_sub]
    · rw [ite_eq_right (fun h : _ ∧ Squarefree _ => hav h.1), ite_eq_right hav,
        ite_eq_right (fun h : _ ∧ ¬ Squarefree _ => hav h.1), sub_self]
  -- Bound each bad `A ∈ Bad` using `card_squarefreeRoughDivisors_dvd_le` and `card_factorSet_le_floor_inv`.
  have hEachBad : ∀ A ∈ Bad,
      |∑ p ∈ W, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then α p else 0| ≤
        (M₁ * M₂) * (4 : ℝ) ^ (Nat.floor (1 / κ)) := by
    intro A hA
    obtain ⟨_, hav, _⟩ := mem_filter.mp hA
    have hYmem : affine F slope h A.1 ∈ M F n := (affine_mem_M_iff F hh).mpr A.2
    have havX : ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 := fun π hπ h => hav π hπ (Or.inl h)
    have havY : ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ affine F slope h A.1 :=
      fun π hπ h => hav π hπ (Or.inr h)
    have hcX : (AsymmetricRough.factorSet A.1).card ≤ Nat.floor (1 / κ) :=
      card_factorSet_le_floor_inv hκ0 hκ1 hn A.2 havX
    have hcY : (AsymmetricRough.factorSet (affine F slope h A.1)).card ≤ Nat.floor (1 / κ) :=
      card_factorSet_le_floor_inv hκ0 hκ1 hn hYmem havY
    let W_A : Finset (F[X] × F[X]) := W.filter fun p => p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1
    have hsub : W_A ⊆
        ((squarefreeRoughDivisors F y D₁).filter fun E => E ∣ A.1) ×ˢ
        ((squarefreeRoughDivisors F y D₂).filter fun J => J ∣ affine F slope h A.1) := by
      intro p hp
      obtain ⟨hpW, h1, h2⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2, _⟩ := mem_coprimeRoughDivisorPairs.mp hpW
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hp1, h1⟩, mem_filter.mpr ⟨hp2, h2⟩⟩
    have hWcard : W_A.card ≤ 4 ^ (Nat.floor (1 / κ)) := by
      calc
        W_A.card
          ≤ (((squarefreeRoughDivisors F y D₁).filter fun E => E ∣ A.1) ×ˢ
              ((squarefreeRoughDivisors F y D₂).filter fun J => J ∣ affine F slope h A.1)).card :=
            Finset.card_le_card hsub
        _ = ((squarefreeRoughDivisors F y D₁).filter fun E => E ∣ A.1).card *
              ((squarefreeRoughDivisors F y D₂).filter fun J => J ∣ affine F slope h A.1).card :=
            Finset.card_product _ _
        _ ≤ 2 ^ (AsymmetricRough.factorSet A.1).card *
              2 ^ (AsymmetricRough.factorSet (affine F slope h A.1)).card :=
            Nat.mul_le_mul (card_squarefreeRoughDivisors_dvd_le A.2)
              (card_squarefreeRoughDivisors_dvd_le hYmem)
        _ ≤ 2 ^ (Nat.floor (1 / κ)) * 2 ^ (Nat.floor (1 / κ)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcX)
              (Nat.pow_le_pow_right (by decide) hcY)
        _ = 4 ^ (Nat.floor (1 / κ)) := by rw [← mul_pow]; norm_num
    rw [← Finset.sum_filter]
    calc
      |∑ p ∈ W_A, α p| ≤ ∑ p ∈ W_A, |α p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ W_A, (M₁ * M₂) := Finset.sum_le_sum fun p _ => abs_unsignedPairWeight_le n hM₁ hM₂ hφ₁ hφ₂ p
      _ = (W_A.card : ℝ) * (M₁ * M₂) := by simp
      _ ≤ ((4 ^ (Nat.floor (1 / κ)) : ℕ) : ℝ) * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hWcard) (mul_nonneg hM₁ hM₂)
      _ = (M₁ * M₂) * (4 : ℝ) ^ (Nat.floor (1 / κ)) := by push_cast; ring
  have hBadCard : (Bad.card : ℝ) ≤ 3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - y - 1) := by
    exact_mod_cast card_noSmallPrimes_not_squarefree_mul_le (F := F) (y := y) hh
  rw [hDiff, abs_neg]
  calc
    |∑ A ∈ Bad, ∑ p ∈ W, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then α p else 0|
      ≤ ∑ A ∈ Bad, |∑ p ∈ W, if p.1 ∣ A.1 ∧ p.2 ∣ affine F slope h A.1 then α p else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ Bad, ((M₁ * M₂) * (4 : ℝ) ^ (Nat.floor (1 / κ))) := Finset.sum_le_sum hEachBad
    _ = (Bad.card : ℝ) * ((M₁ * M₂) * (4 : ℝ) ^ (Nat.floor (1 / κ))) := by simp
    _ ≤ (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - y - 1)) *
          ((M₁ * M₂) * (4 : ℝ) ^ (Nat.floor (1 / κ))) :=
        mul_le_mul_of_nonneg_right hBadCard (by positivity)
    _ = (M₁ * M₂) * (4 : ℝ) ^ (Nat.floor (1 / κ)) *
          (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - y - 1)) := by ring

/-- **Master Concrete Unsigned Fundamental-Lemma Comparison on `AsymmetricRough.pairSum`**:
For any `q ≥ 3`, `c < 1/2`, `0 ≤ c₁, c₂ ≤ c`, `0 < κ ≤ min (1/2) ((1 - 2c)/56)`, `n > 0`, and
bounded weights `φ₁, φ₂`, `pairSum` of `unsignedMarkType n c₁ φ₁ ⊗ unsignedMarkType n c₂ φ₂`
matches the exact `anchoredRoughModel` sum up to:
1. the dyadic Fundamental-Lemma relative error `3^11 * exp(-((1 - 2c)/8)/κ)` times
   `weightedDivisorModelMass`, PLUS
2. the explicit non-squarefree / shared-prime tail `(M₁ * M₂) * 4 ^ ⌊1 / κ⌋ * (3 n q ^ (n - y - 1))`. -/
theorem pairSum_unsigned_sub_anchoredRoughModel_le (hq : 3 ≤ Fintype.card F)
    {c c₁ c₂ κ : ℝ} (hc : c < 1 / 2) (hc₁0 : 0 ≤ c₁) (hc₂0 : 0 ≤ c₂)
    (hc₁ : c₁ ≤ c) (hc₂ : c₂ ≤ c) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκ56 : κ ≤ (1 - 2 * c) / 56) {n : ℕ} (hn : 0 < n)
    {φ₁ φ₂ : ℝ → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ₁ : ∀ t, |φ₁ t| ≤ M₁) (hφ₂ : ∀ t, |φ₂ t| ≤ M₂)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope) :
    let y := roughCutoff κ n
    let W := coprimeRoughDivisorPairs F y (Nat.floor (c₁ * (n : ℝ))) (Nat.floor (c₂ * (n : ℝ)))
    let α := unsignedPairWeight (F := F) n φ₁ φ₂
    |AsymmetricRough.pairSum n y y slope h
        (fun X Y => unsignedMarkType n c₁ φ₁ (AsymmetricRough.factorDegreeType X) *
          unsignedMarkType n c₂ φ₂ (AsymmetricRough.factorDegreeType Y)) -
      ∑ p ∈ W, α p * anchoredRoughModel n h p.1 p.2 (offMarkPrimes F p.1 p.2 y)| ≤
      weightedDivisorModelMass n y h W α *
          ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * c) / 8) / κ)) +
        (M₁ * M₂) * (4 : ℝ) ^ (Nat.floor (1 / κ)) *
          (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - y - 1)) := by
  dsimp only
  set y := roughCutoff κ n
  set W := coprimeRoughDivisorPairs F y (Nat.floor (c₁ * (n : ℝ))) (Nat.floor (c₂ * (n : ℝ)))
  set α := unsignedPairWeight (F := F) n φ₁ φ₂
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := by
    change (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ)
    rw [roughCutoff_eq_floor hκ1 hn]
    exact Nat.floor_le (mul_nonneg hκ0.le (Nat.cast_nonneg n))
  have hWprop : ∀ p ∈ W, p.1.Monic ∧ p.2.Monic ∧ IsCoprime p.1 p.2 ∧
      (p.1.natDegree : ℝ) + (p.2.natDegree : ℝ) ≤ 2 * c * (n : ℝ) := by
    intro p hp
    obtain ⟨h1, h2, hcop⟩ := mem_coprimeRoughDivisorPairs.mp hp
    obtain ⟨hm1, _, hd1, _⟩ := mem_squarefreeRoughDivisors.mp h1
    obtain ⟨hm2, _, hd2, _⟩ := mem_squarefreeRoughDivisors.mp h2
    have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd1R : (p.1.natDegree : ℝ) ≤ c₁ * (n : ℝ) :=
      (Nat.cast_le.mpr hd1).trans (Nat.floor_le (mul_nonneg hc₁0 hnpos))
    have hd2R : (p.2.natDegree : ℝ) ≤ c₂ * (n : ℝ) :=
      (Nat.cast_le.mpr hd2).trans (Nat.floor_le (mul_nonneg hc₂0 hnpos))
    refine ⟨hm1, hm2, hcop, ?_⟩
    nlinarith
  have hSieve := abs_weightedDivisorDiscrepancy_le_exp hq hc hκ0 hκ56 n y hy_le slope h W α hWprop
  have hTail := pairSum_unsigned_sub_anchoredAvoid_le hκ0 hκ1 hn hc₁0 hc₂0 hM₁ hM₂ hφ₁ hφ₂ hh
  have hsplit :
      AsymmetricRough.pairSum n y y slope h
        (fun X Y => unsignedMarkType n c₁ φ₁ (AsymmetricRough.factorDegreeType X) *
          unsignedMarkType n c₂ φ₂ (AsymmetricRough.factorDegreeType Y)) -
      ∑ p ∈ W, α p * anchoredRoughModel n h p.1 p.2 (offMarkPrimes F p.1 p.2 y) =
      weightedDivisorDiscrepancy n y slope h W α +
      (AsymmetricRough.pairSum n y y slope h
        (fun X Y => unsignedMarkType n c₁ φ₁ (AsymmetricRough.factorDegreeType X) *
          unsignedMarkType n c₂ φ₂ (AsymmetricRough.factorDegreeType Y)) -
        ∑ p ∈ W, α p * anchoredAvoidCount n slope h p.1 p.2 (offMarkPrimes F p.1 p.2 y)) := by
    unfold weightedDivisorDiscrepancy
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hSieve hTail)

/-- The finite set of `MonicPrime F` elements of degree at most `y`. -/
def smallMonicPrimes (F : Type*) [Field F] [Fintype F] (y : ℕ) : Finset (MonicPrime F) :=
  (smallPrimes (F := F) y).attach.image fun p =>
    ⟨p.1, (mem_smallPrimes.mp p.2).1, (mem_smallPrimes.mp p.2).2.1⟩

/-- Exact singular-series factorization of `anchoredRoughModel` over `smallPrimes F y`:
`anchoredRoughModel n h E J (smallPrimes F y)` factors into `q^(n - deg(E * J))`, the squared
one-sided Mertens product `∏_{deg π ≤ y} (1 - |π|⁻¹)^2`, and the truncated Hardy–Littlewood
singular product `∏_{deg π ≤ y} singularLocalFactor F h π`. -/
theorem anchoredRoughModel_singular_factorization (hq : 3 ≤ Fintype.card F)
    (n y : ℕ) (h E J : F[X]) :
    anchoredRoughModel n h E J (smallPrimes (F := F) y) =
      (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) *
        ((∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹) ^ 2) *
          ∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) := by
  unfold anchoredRoughModel modelAvoid
  congr 1
  rw [← prod_localSurvival_eq_singular_weighted hq h (smallMonicPrimes F y)]
  symm
  unfold smallMonicPrimes
  rw [Finset.prod_image]
  · exact Finset.prod_attach (smallPrimes (F := F) y) (fun π => DoubleEmptyBoundedRoughCRT.localSurvival π h)
  · intro a _ b _ hEq
    exact Subtype.ext (congrArg (fun π : MonicPrime F => π.1) hEq)

/-- For every fixed `0 < κ < 1`, the normalized non-squarefree / shared-prime tail
`n^2 / (q^n * singularSeries F 1) * (C * 3 * n * q^(n - roughCutoff κ n - 1))`
tends to `0` exponentially fast as `n → ∞`. -/
theorem normalized_nonSquarefreeTail_tendsto_zero (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (C : ℝ) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1) *
          (C * (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1))))
      atTop (nhds 0) := by
  have hq2 : 2 < Fintype.card F := by omega
  have hS1 : 0 < singularSeries F 1 := singularSeries_pos F hq2 one_ne_zero
  have hqR : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (show 1 < Fintype.card F by omega)
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  -- Bound the tail for `n ≥ 1` by `(|C| * 3 / singularSeries F 1) * n^3 * (q^(κ/2))^{-n}` for large `n`.
  let r : ℝ := (Fintype.card F : ℝ) ^ (κ / 2)
  have hr1 : 1 < r := Real.one_lt_rpow hqR (by positivity)
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 / r ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 3 hr1
  have hscaled : Tendsto (fun n : ℕ => (3 * |C| / singularSeries F 1) * ((n : ℝ) ^ 3 / r ^ n))
      atTop (nhds 0) := by
    simpa using hbase.const_mul (3 * |C| / singularSeries F 1)
  refine squeeze_zero_norm' (a := fun n : ℕ => (3 * |C| / singularSeries F 1) * ((n : ℝ) ^ 3 / r ^ n))
    ?_ hscaled
  have hN : ∃ N : ℕ, 1 ≤ N ∧ (2 : ℝ) / κ ≤ (N : ℝ) := by
    refine ⟨max 1 (Nat.ceil (2 / κ)), le_max_left _ _, ?_⟩
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 / κ)))
  obtain ⟨N, hN1, hNκ⟩ := hN
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := hN1.trans hn
  have hn0 : 0 < n := by omega
  have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn0
  have hy_lt : roughCutoff κ n < n := roughCutoff_lt hn0
  have hy_ge : (κ / 2) * (n : ℝ) ≤ (roughCutoff κ n : ℝ) + 1 := by
    rw [hy_eq]
    have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
    have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hpow_ratio :
      (Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1) / (Fintype.card F : ℝ) ^ n ≤
        (r ^ n)⁻¹ := by
    have hsub : n - roughCutoff κ n - 1 + (roughCutoff κ n + 1) = n := by omega
    have hquot :
        (Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1) / (Fintype.card F : ℝ) ^ n =
          ((Fintype.card F : ℝ) ^ (roughCutoff κ n + 1))⁻¹ := by
      have hne : (Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1) ≠ 0 := by positivity
      have hne2 : (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≠ 0 := by positivity
      have hpow_eq : (Fintype.card F : ℝ) ^ n =
          (Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1) *
            (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) := by
        rw [← pow_add, hsub]
      rw [hpow_eq]
      field_simp
    rw [hquot]
    have hrpow : r ^ n = (Fintype.card F : ℝ) ^ ((κ / 2) * (n : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
    rw [hrpow]
    refine inv_anti₀ (Real.rpow_pos_of_pos hqpos _) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hqR.le (by push_cast; exact hy_ge)
  rw [Real.norm_eq_abs]
  simp only [abs_mul, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_pos hqpos, abs_of_pos hS1, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hrearr :
      (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F 1) *
          (|C| * (3 * (n : ℝ) * (Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1))) =
        (3 * |C| / singularSeries F 1) * ((n : ℝ) ^ 3 *
          ((Fintype.card F : ℝ) ^ (n - roughCutoff κ n - 1) / (Fintype.card F : ℝ) ^ n)) := by
    field_simp
  rw [hrearr, div_eq_mul_inv ((n : ℝ) ^ 3)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow_ratio (by positivity))
    (by positivity)

end ConcreteUnsignedSieveBridge

/-! ## Section 4: Unconditional Elimination of Fields #10, #11, #13 on `directedRoughDiscrepancy`
and Minimal 2-Engine Concrete Closure (`ConcreteChar3TwoEngineCore F`) -/

section ConcreteTwoEngineClosure

/-- Concrete signed interval mark `ZRaw (partWeight n m) I f` on a degree multiset `m`. -/
def ZRawType (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) : ℝ :=
  Char3ClosureAssembly.ZRaw (partWeight n m) I f

theorem char3ZLType_eq_ZRawType (n : ℕ) :
    char3ZLType n = ZRawType n (Set.Ioc 0 (10 / 27)) id := rfl

theorem char3ZL1aType_eq_ZRawType (n : ℕ) :
    char3ZL1aType n = ZRawType n (Set.Ioc 0 (17 / 50)) id := rfl

theorem char3ZL1bType_eq_ZRawType (n : ℕ) :
    char3ZL1bType n = ZRawType n (Set.Ioc (17 / 50) (10 / 27)) id := rfl

theorem char3ZHType_eq_ZRawType (n : ℕ) :
    char3ZHType n = ZRawType n (Set.Ioo (10 / 27) (11 / 20)) id := rfl

theorem signedCutoffType_eq_ZRawType (n : ℕ) (c : ℝ) :
    signedCutoffType n c = ZRawType n (Set.Ioc 0 c) (fun _ => -1) := by
  funext m
  exact signedCutoffType_eq_ZRaw n c m

theorem char3THighType_eq_ZRawType (n : ℕ) :
    char3THighType n = ZRawType n (Set.Ico (1 / 2) (11 / 20)) tieWeight := by
  funext m
  unfold char3THighType char3THigh OddTwin.Mark.Z ZRawType Char3ClosureAssembly.ZRaw
  refine Finset.sum_congr rfl fun s _ => by simp

theorem zeroSignType_eq_neg_ZRawType {n : ℕ} (hn : 0 < n) {m : Multiset ℕ}
    (hpos : ∀ d ∈ m, 0 < d) :
    zeroSignType m = -ZRawType n (Set.Icc 0 0) (fun _ => 1) m := by
  unfold zeroSignType ZRawType
  exact (neg_zero_band_ZRaw_eq_neg_totalSign (partWeight n m) (partWeight_pos hn hpos)).symm

variable {F : Type*} [Field F] [Fintype F]

/-- Swap invariance of `VanishesUniformly` for `directedRoughDiscrepancy` via `invShift`. -/
theorem vanishesUniformly_directed_swap {f g : ℕ → Multiset ℕ → ℝ}
    (hdir : VanishesUniformly (F := F)
      (fun κ n slope h => directedRoughDiscrepancy F κ n slope h (f n) (g n))) :
    VanishesUniformly (F := F)
      (fun κ n slope h => directedRoughDiscrepancy F κ n slope h (g n) (f n)) := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := hdir ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  rw [directedRoughDiscrepancy_swap F hh (f n) (g n)]
  exact hn slope⁻¹ (invShift F slope h) (invShift_admissible F hh)

/-- Finite-sum bilinearity of `directedRoughDiscrepancy` on the left argument. -/
theorem directedRoughDiscrepancy_finset_sum_left {ι : Type*} (S : Finset ι)
    (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X]) (f : ι → Multiset ℕ → ℝ) (g : Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h (fun m => ∑ i ∈ S, f i m) g =
      ∑ i ∈ S, directedRoughDiscrepancy F κ n slope h (f i) g := by
  induction S using Finset.induction_on with
  | empty =>
    have hzero : directedRoughDiscrepancy F κ n slope h (fun _ => 0) g = 0 := by
      have h0 := directedRoughDiscrepancy_const_mul_left F κ n slope h 0 (fun _ => 1) g
      simpa using h0
    simpa using hzero
  | @insert a S ha ih =>
    have hsum : (fun m => ∑ i ∈ insert a S, f i m) = fun m => f a m + ∑ i ∈ S, f i m := by
      funext m; exact Finset.sum_insert ha
    rw [hsum, directedRoughDiscrepancy_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum bilinearity of `directedRoughDiscrepancy` on the right argument. -/
theorem directedRoughDiscrepancy_finset_sum_right {ι : Type*} (S : Finset ι)
    (κ : ℝ) (n : ℕ) (slope : Fˣ) (h : F[X]) (f : Multiset ℕ → ℝ) (g : ι → Multiset ℕ → ℝ) :
    directedRoughDiscrepancy F κ n slope h f (fun m => ∑ i ∈ S, g i m) =
      ∑ i ∈ S, directedRoughDiscrepancy F κ n slope h f (g i) := by
  induction S using Finset.induction_on with
  | empty =>
    have hzero : directedRoughDiscrepancy F κ n slope h f (fun _ => 0) = 0 := by
      have h0 := directedRoughDiscrepancy_const_mul_right F κ n slope h 0 f (fun _ => 1)
      simpa using h0
    simpa using hzero
  | @insert a S ha ih =>
    have hsum : (fun m => ∑ i ∈ insert a S, g i m) = fun m => g a m + ∑ i ∈ S, g i m := by
      funext m; exact Finset.sum_insert ha
    rw [hsum, directedRoughDiscrepancy_add_right, ih, Finset.sum_insert ha]

/-- **Unconditional Concrete Elimination of Field #13 (`high_triangle_vanish`) on `directedRoughDiscrepancy`**:
Using `char3ZH_eq_sum_highCells` (`2000` disjoint cells), exact bilinearity of
`directedRoughDiscrepancy`, `highGrid_box_dichotomy`, and `vanishesUniformly_directed_swap`,
`tagDDir F κ n slope h .signedZH .signedZH` vanishes uniformly from concrete Prop 3.3 (#9) and
concrete Prop 2.6 (#12) with ZERO abstract `D_band_split` assumption. -/
theorem concrete_high_triangle_vanish
    (hProp33 :
      ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
        0 < δ →
        (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
        (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
        (∀ t ∈ I, |f t| ≤ 1) →
        (∀ t ∈ J, |g t| ≤ 1) →
        (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
          0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
        VanishesUniformly (F := F) (fun κ n slope h =>
          directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)))
    (hProp26 :
      ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
        0 < δ →
        (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
        (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
        (∀ t ∈ I, |f t| ≤ 1) →
        (∀ t ∈ J, |g t| ≤ 1) →
        (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
          ReflectionMargins u v δ δ δ δ) →
        VanishesUniformly (F := F) (fun κ n slope h =>
          directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f))) :
    VanishesUniformly (F := F)
      (fun κ n slope h => tagDDir F κ n slope h .signedZH .signedZH) := by
  have hcell_bounds : ∀ (k : Fin highGridN), ∀ t ∈ highCellInterval k.val,
      (highGridPt k.val : ℝ) ≤ t ∧ t ≤ (highGridPt (k.val + 1) : ℝ) := by
    intro k t ht
    unfold highCellInterval at ht
    split_ifs at ht with hk
    · rw [hk]
      exact ⟨ht.1.le, ht.2.le⟩
    · exact ⟨ht.1, ht.2.le⟩
  have hid_le : ∀ (k : Fin highGridN), ∀ t ∈ highCellInterval k.val, |id t| ≤ 1 := by
    intro k t ht
    obtain ⟨h1, h2⟩ := hcell_bounds k t ht
    have h0 : (0 : ℝ) ≤ (highGridPt k.val : ℝ) := by
      have : (0 : ℚ) ≤ highGridPt k.val :=
        (show (0 : ℚ) ≤ 10 / 27 by norm_num).trans
          (highGridPt_zero ▸ highGridPt_mono (Nat.zero_le k.val))
      exact_mod_cast this
    have h11 : (highGridPt (k.val + 1) : ℝ) ≤ 1 := by
      have : highGridPt (k.val + 1) ≤ 1 :=
        (highGridPt_mono (Nat.succ_le_of_lt k.isLt)).trans
          (highGridPt_end.le.trans (by norm_num))
      exact_mod_cast this
    rw [id_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hgrid : ∀ κ n slope h,
      tagDDir F κ n slope h .signedZH .signedZH =
        ∑ i : Fin highGridN, ∑ j : Fin highGridN,
          directedRoughDiscrepancy F κ n slope h
            (ZRawType n (highCellInterval i.val) id)
            (ZRawType n (highCellInterval j.val) id) := by
    intro κ n slope h
    change directedRoughDiscrepancy F κ n slope h (char3ZHType n) (char3ZHType n) = _
    have hZH : char3ZHType n = fun m => ∑ i : Fin highGridN, ZRawType n (highCellInterval i.val) id m := by
      funext m
      exact char3ZH_eq_sum_highCells (partWeight n m)
    rw [hZH, directedRoughDiscrepancy_finset_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact directedRoughDiscrepancy_finset_sum_right _ κ n slope h _ _
  have hcell_le : ∀ i j : Fin highGridN, i ≤ j →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h
          (ZRawType n (highCellInterval i.val) id)
          (ZRawType n (highCellInterval j.val) id)) := by
    intro i j hij
    rcases highGrid_box_dichotomy i j hij with hlo | hhi
    · exact hProp33 _ _ _ _ (1 / 4000) (highCellInterval i.val) (highCellInterval j.val) id id
        (by norm_num) (hcell_bounds i) (hcell_bounds j) (hid_le i) (hid_le j) hlo
    · exact vanishesUniformly_directed_swap <|
        hProp26 _ _ _ _ (1 / 600) (highCellInterval i.val) (highCellInterval j.val) id id
          (by norm_num) (hcell_bounds i) (hcell_bounds j) (hid_le i) (hid_le j) hhi
  have hcell : ∀ i j : Fin highGridN,
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h
          (ZRawType n (highCellInterval i.val) id)
          (ZRawType n (highCellInterval j.val) id)) := by
    intro i j
    rcases le_total i j with hij | hji
    · exact hcell_le i j hij
    · exact vanishesUniformly_directed_swap (hcell_le j i hji)
  exact vanishes_congr' hgrid
    (vanishes_finset_sum univ _ fun i _ => vanishes_finset_sum univ _ fun j _ => hcell i j)

/-- **Unconditional Concrete Elimination of Field #10 (`char3_zero_sign_vanish`) on `directedRoughDiscrepancy`**:
Discharges `directedRoughDiscrepancy F κ n slope h zeroSignType (ZRawType n I g)` directly from
concrete Prop 3.3 (#9) at `vLo = vHi = 0`. -/
theorem concrete_zero_sign_vanish
    (hProp33 :
      ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
        0 < δ →
        (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
        (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
        (∀ t ∈ I, |f t| ≤ 1) →
        (∀ t ∈ J, |g t| ≤ 1) →
        (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
          0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
        VanishesUniformly (F := F) (fun κ n slope h =>
          directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)))
    {uLo uHi δ : ℚ} (hδ : 0 < δ) (I : Set ℝ) (g : ℝ → ℝ)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hg : ∀ t ∈ I, |g t| ≤ 1)
    (hM : ∀ u : ℚ, uLo ≤ u → u ≤ uHi → 0 ≤ u ∧ δ ≤ 2 - 5 * u ∧ δ ≤ 1 - u) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h zeroSignType (ZRawType n I g)) := by
  have hbase := vanishesUniformly_directed_swap <|
    hProp33 uLo uHi 0 0 δ I (Set.Icc 0 0) g (fun _ => 1) hδ hI
      (fun t ht => by simp only [Set.mem_Icc, Rat.cast_zero] at ht ⊢; exact ht) hg (fun _ _ => by norm_num)
      (zero_sign_margin_to_single_row hM)
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := hbase ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle] with n hn slope h hh
  have heq : directedRoughDiscrepancy F κ n slope h zeroSignType (ZRawType n I g) =
      -directedRoughDiscrepancy F κ n slope h (ZRawType n (Set.Icc 0 0) (fun _ => 1)) (ZRawType n I g) := by
    have hmul := directedRoughDiscrepancy_const_mul_left F κ n slope h (-1)
      (ZRawType n (Set.Icc 0 0) (fun _ => 1)) (ZRawType n I g)
    have hcong : directedRoughDiscrepancy F κ n slope h zeroSignType (ZRawType n I g) =
        directedRoughDiscrepancy F κ n slope h (fun m => (-1) * ZRawType n (Set.Icc 0 0) (fun _ => 1) m)
          (ZRawType n I g) :=
      directedRoughDiscrepancy_congr_left F fun hn0 m _ hgt => by
        rw [zeroSignType_eq_neg_ZRawType hn0 (fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (hgt d hd))]
        ring
    rw [hcong, hmul]
    ring
  rw [heq, abs_neg]
  exact hn slope h hh

/-- Concrete Corollary 2.3(1) peeling bound for a minimal-prime residual `t_min` paired against a
signed band `ZRawType n I g` with cutoff `d ≥ 1/5`. -/
structure ConcretePeelingCert (F : Type*) [Field F] [Fintype F]
    (t_min : ConcreteChar3MarkTag) (d : ℚ) (I : Set ℝ) (g : ℝ → ℝ) : Prop where
  exists_bound :
    ∃ (t_u : ConcreteChar3MarkTag) (C₀ : ℝ) (K : ℕ) (w : Fin K → ℝ)
      (vLo vHi : Fin K → ℚ) (J : Fin K → Set ℝ) (f : Fin K → ℝ → ℝ),
      t_u ∈ ({.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79} :
        Finset ConcreteChar3MarkTag) ∧
      0 ≤ C₀ ∧
      (∀ j : Fin K, 0 ≤ vLo j ∧ vLo j ≤ vHi j ∧ vHi j ≤ d) ∧
      (∀ j : Fin K, ∀ t ∈ J j, (vLo j : ℝ) ≤ t ∧ t ≤ (vHi j : ℝ)) ∧
      (∀ j : Fin K, ∀ t ∈ J j, |f j t| ≤ 1) ∧
      ∀ κ > 0, ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        |directedRoughDiscrepancy F κ n slope h (tagWeight n t_min) (ZRawType n I g)| ≤
          C₀ * |directedRoughDiscrepancy F κ n slope h (tagWeight n t_u) (ZRawType n I g)| +
          ∑ j : Fin K, |w j| *
            |directedRoughDiscrepancy F κ n slope h (ZRawType n (J j) (f j)) (ZRawType n I g)|

/-- Concrete elimination of Field #11 (`char3_min_prime_deletion`) from concrete Prop 3.3 (#9),
unsigned vanishing (#8), and a `ConcretePeelingCert`. -/
theorem concrete_min_prime_deletion_of_peeling
    (hUnsigned :
      ∀ t ∈ ({.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79} :
          Finset ConcreteChar3MarkTag),
        ∀ g : ConcreteChar3MarkTag,
          VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h t g))
    (hProp33 :
      ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
        0 < δ →
        (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
        (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
        (∀ t ∈ I, |f t| ≤ 1) →
        (∀ t ∈ J, |g t| ≤ 1) →
        (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
          0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
        VanishesUniformly (F := F) (fun κ n slope h =>
          directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)))
    {t_min t_band : ConcreteChar3MarkTag} {d uLo uHi δ : ℚ}
    (hδ : 0 < δ) (hd : 1 / 5 ≤ d)
    (I : Set ℝ) (g : ℝ → ℝ)
    (htb : ∀ n, tagWeight n t_band = ZRawType n I g)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hg : ∀ t ∈ I, |g t| ≤ 1)
    (hM : ∀ u : ℚ, uLo ≤ u → u ≤ uHi →
      0 ≤ u ∧ d + 2 * u ≤ 1 - δ ∧ 5 * d - u ≤ 2 - δ ∧ δ ≤ 1 - u - d)
    (hPeel : ConcretePeelingCert F t_min d I g) :
    VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h t_min t_band) := by
  obtain ⟨t_u, C₀, K, w, vLo, vHi, J, f, htu, hC₀, hvR, hJB, hfB, hBound⟩ := hPeel.exists_bound
  have hU : VanishesUniformly (F := F) (fun κ n slope h =>
      C₀ * |directedRoughDiscrepancy F κ n slope h (tagWeight n t_u) (ZRawType n I g)|) := by
    have hbase := hUnsigned t_u htu t_band
    have habs : VanishesUniformly (F := F) (fun κ n slope h =>
        |directedRoughDiscrepancy F κ n slope h (tagWeight n t_u) (ZRawType n I g)|) :=
      vanishesUniformly_of_abs_le (fun _ _ => Filter.Eventually.of_forall fun n slope h _ => by
        rw [abs_abs, ← htb n]
        rfl) hbase
    exact vanishesUniformly_const_mul hC₀ habs
  have hSlice : ∀ j : Fin K, VanishesUniformly (F := F) (fun κ n slope h =>
      |w j| * |directedRoughDiscrepancy F κ n slope h (ZRawType n (J j) (f j)) (ZRawType n I g)|) := by
    intro j
    have hj := hvR j
    have hbase := hProp33 (vLo j) (vHi j) uLo uHi δ (J j) I (f j) g hδ (hJB j) hI (hfB j) hg <| by
      intro v u hv0 hv1 hu0 hu1
      exact min_prime_peeling_margins_symmetric hδ hd hM v u
        (hj.1.trans hv0) (hv1.trans hj.2.2) hu0 hu1
    have habs : VanishesUniformly (F := F) (fun κ n slope h =>
        |directedRoughDiscrepancy F κ n slope h (ZRawType n (J j) (f j)) (ZRawType n I g)|) :=
      vanishesUniformly_of_abs_le (fun _ _ => Filter.Eventually.of_forall fun _ _ _ _ => by
        rw [abs_abs]) hbase
    exact vanishesUniformly_const_mul (abs_nonneg (w j)) habs
  have hSum := vanishesUniformly_finset_sum Finset.univ _ (fun j _ => hSlice j)
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := hU (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := hSum (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [hBound κ hκ0,
    H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hBn h1n h2n slope h hh
  have hb := hBn slope h hh
  have h1 := h1n slope h hh
  have h2 := h2n slope h hh
  rw [abs_of_nonneg (mul_nonneg hC₀ (abs_nonneg _))] at h1
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h2
  change |directedRoughDiscrepancy F κ n slope h (tagWeight n t_min) (tagWeight n t_band)| ≤ ε
  rw [htb n]
  linarith

/-- Concrete divisor-expansion interface on `tagDDir F` directly driven by our unconditional
`Char3UnsignedAndGrid.abs_weightedDivisorDiscrepancy_le_exp` engine. -/
def HasConcreteUnsignedDivisorExpansion (F : Type*) [Field F] [Fintype F] : Prop :=
  ∀ t ∈ ({.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79} :
      Finset ConcreteChar3MarkTag),
    ∀ g : ConcreteChar3MarkTag,
      ∃ (c : ℚ) (B : ℝ) (κ₁ : ℝ), c < 1 / 2 ∧ 0 ≤ B ∧ 0 < κ₁ ∧
        ∀ κ, 0 < κ → κ ≤ κ₁ → ∀ δ > 0, ∀ᶠ n in atTop,
          ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            ∃ (W : Finset (F[X] × F[X])) (α : F[X] × F[X] → ℝ) (normFactor : ℝ),
              0 < normFactor ∧
              (∀ p ∈ W, p.1.Monic ∧ p.2.Monic ∧ IsCoprime p.1 p.2 ∧
                (p.1.natDegree : ℝ) + (p.2.natDegree : ℝ) ≤ 2 * (c : ℝ) * (n : ℝ)) ∧
              weightedDivisorModelMass n (Nat.floor (κ * (n : ℝ))) h W α ≤ B * normFactor ∧
              |tagDDir F κ n slope h t g| ≤
                normFactor⁻¹ * |weightedDivisorDiscrepancy n (Nat.floor (κ * (n : ℝ))) slope h W α| + δ

/-- Unconditional concrete discharge of Field #8 (`unsigned_vanish`) on `tagDDir F` from
`HasConcreteUnsignedDivisorExpansion F` via `abs_weightedDivisorDiscrepancy_le_exp`. -/
theorem concrete_unsigned_vanish_of_divisor_expansion (hq : 3 ≤ Fintype.card F)
    (hExp : HasConcreteUnsignedDivisorExpansion F) :
    ∀ t ∈ ({.unsignedU0, .unsignedTLow, .unsignedConstOne, .unsignedCutoff79} :
        Finset ConcreteChar3MarkTag),
      ∀ g : ConcreteChar3MarkTag,
        VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h t g) := by
  intro t ht g ε hε
  obtain ⟨c, B, κ₁, hc, hB, hκ₁, H⟩ := hExp t ht g
  have hcR : (c : ℝ) < 1 / 2 := by
    have hq' : (c : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hc
    norm_num at hq'
    exact hq'
  have hr : 0 < 1 - 2 * (c : ℝ) := by linarith
  obtain ⟨κ₂, hκ₂, Hrate⟩ := exp_rate_eventually_le hB hr (show 0 < ε / 2 by linarith)
  let κ₀ : ℝ := min (min κ₁ ((1 - 2 * (c : ℝ)) / 56)) κ₂
  have hκ₀ : 0 < κ₀ := lt_min (lt_min hκ₁ (by positivity)) hκ₂
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  have hκ_le1 : κ ≤ κ₁ := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_le56 : κ ≤ (1 - 2 * (c : ℝ)) / 56 :=
    hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_le2 : κ ≤ κ₂ := hκle.trans (min_le_right _ _)
  filter_upwards [H κ hκpos hκ_le1 (ε / 2) (by linarith)] with n hn slope h hh
  obtain ⟨W, α, normFactor, hnf, hW, hmass, hDbound⟩ := hn slope h hh
  have hy : (Nat.floor (κ * (n : ℝ)) : ℝ) ≤ κ * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hκpos.le (Nat.cast_nonneg n))
  have hdisc := abs_weightedDivisorDiscrepancy_le_exp hq hcR hκpos hκ_le56 n
    (Nat.floor (κ * (n : ℝ))) hy slope h W α hW
  have hrate := Hrate κ hκpos hκ_le2
  have hmain :
      normFactor⁻¹ *
          |weightedDivisorDiscrepancy n (Nat.floor (κ * (n : ℝ))) slope h W α| ≤
        ε / 2 := by
    calc
      normFactor⁻¹ *
          |weightedDivisorDiscrepancy n (Nat.floor (κ * (n : ℝ))) slope h W α|
        ≤ normFactor⁻¹ *
            (weightedDivisorModelMass n (Nat.floor (κ * (n : ℝ))) h W α *
              ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * (c : ℝ)) / 8) / κ))) :=
          mul_le_mul_of_nonneg_left hdisc (inv_nonneg.mpr hnf.le)
      _ ≤ normFactor⁻¹ *
            ((B * normFactor) *
              ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * (c : ℝ)) / 8) / κ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmass (by positivity))
            (inv_nonneg.mpr hnf.le)
      _ = B * ((3 : ℝ) ^ 11 * Real.exp (-((1 - 2 * (c : ℝ)) / 8) / κ)) := by
          field_simp [hnf.ne']
      _ ≤ ε / 2 := hrate
  linarith

/-- **Minimal 2-Engine Concrete Bundle (`ConcreteChar3TwoEngineCore F`)**:
Directly targets `RoughDiscrepancy.directedRoughDiscrepancy` with Fields #1–#7, #10, and #13
completely discharged unconditionally, requiring ONLY:
- **Core Engine #9 (Concrete Proposition 3.3)** on `ZRawType n I f ⊗ ZRawType n J g`
- **Core Engine #12 (Concrete Proposition 2.6)** on `ZRawType n J g ⊗ ZRawType n I f`
- **Isolated Unsigned Divisor-to-Model Tail (`HasConcreteUnsignedDivisorExpansion F`)**
- **Isolated Cor 2.3(1) Peeling Certificates** for `minDeleted1a` (`d₁ = 61/200`) and
  `minDeleted1b` (`d₂ = 41/162`). -/
structure ConcreteChar3TwoEngineCore (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  /-- **Core Engine #9 (Proposition 3.3)**: Concrete single-row cancellation on `directedRoughDiscrepancy`
  for any bounded `ZRaw` marks on boxes `[uLo, uHi] × [vLo, vHi]` with margin `δ > 0`. -/
  concrete_prop33_single_row :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g))
  /-- **Core Engine #12 (Proposition 2.6)**: Concrete four-margin reflection deletion on
  `directedRoughDiscrepancy` for any bounded `ZRaw` marks on boxes `[uLo, uHi] × [vLo, vHi]`
  satisfying `ReflectionMargins u v δ δ δ δ`. -/
  concrete_prop26_reflection :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f))
  /-- **Isolated Unsigned Divisor-to-Model Reduction** (discharged by `abs_weightedDivisorDiscrepancy_le_exp`). -/
  unsigned_divisor_expansion : HasConcreteUnsignedDivisorExpansion F
  /-- **Isolated Cor 2.3(1) Peeling Certificates** for Subranges 1a (`d₁`) and 1b (`d₂`). -/
  minDeleted1a_peel : ConcretePeelingCert F .minDeleted1a d₁ (Set.Ioc 0 (17 / 50)) id
  minDeleted1b_peel : ConcretePeelingCert F .minDeleted1b d₂ (Set.Ioc (17 / 50) (10 / 27)) id

/-- Unconditional upgrade from `ConcreteChar3TwoEngineCore F` to `ConcreteChar3AnalyticCore F`,
discharging Fields #8, #9, #10, #11, #12, and #13 directly on `tagDDir F`. -/
theorem ConcreteChar3TwoEngineCore.toConcreteChar3AnalyticCore
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3TwoEngineCore F) : ConcreteChar3AnalyticCore F := by
  have hU := concrete_unsigned_vanish_of_divisor_expansion (char3_two_lt_card F)
    H.unsigned_divisor_expansion
  refine ⟨hU, ?_, ?_, ?_, ?_, ?_⟩
  · -- Field #9: `(signedCutoff79, signedZL1a)` and `(signedZL, signedZL)`
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      have h := H.concrete_prop33_single_row 0 (79 / 200) 0 (17 / 50) δ
        (Set.Ioc 0 (79 / 200)) (Set.Ioc 0 (17 / 50)) (fun _ => -1) id hδ
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun _ _ => by norm_num)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
      refine vanishes_congr' (fun κ n slope h => ?_) h
      change directedRoughDiscrepancy F κ n slope h (signedCutoffType n (79 / 200)) (char3ZL1aType n) = _
      rw [signedCutoffType_eq_ZRawType, char3ZL1aType_eq_ZRawType]
    · intro δ hδ hM
      exact H.concrete_prop33_single_row 0 (10 / 27) 0 (10 / 27) δ
        (Set.Ioc 0 (10 / 27)) (Set.Ioc 0 (10 / 27)) id id hδ
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
  · -- Field #10: unconditionally eliminated via `concrete_zero_sign_vanish`
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      exact concrete_zero_sign_vanish H.concrete_prop33_single_row hδ
        (Set.Ioc 0 (17 / 50)) id
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
    · intro δ hδ hM
      exact concrete_zero_sign_vanish H.concrete_prop33_single_row hδ
        (Set.Ioc (17 / 50) (10 / 27)) id
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]) hM
  · -- Field #11: eliminated via `concrete_min_prime_deletion_of_peeling`
    refine ⟨?_, ?_⟩
    · intro δ hδ hM
      exact concrete_min_prime_deletion_of_peeling hU H.concrete_prop33_single_row
        hδ char3_cutoffs_ge_one_fifth.1 (Set.Ioc 0 (17 / 50)) id
        (fun n => char3ZL1aType_eq_ZRawType n)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
        hM H.minDeleted1a_peel
    · intro δ hδ hM
      exact concrete_min_prime_deletion_of_peeling hU H.concrete_prop33_single_row
        hδ char3_cutoffs_ge_one_fifth.2 (Set.Ioc (17 / 50) (10 / 27)) id
        (fun n => char3ZL1bType_eq_ZRawType n)
        (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
        (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
        hM H.minDeleted1b_peel
  · -- Field #12: `(signedTHigh, signedZL1b)`
    intro δ hδ hM
    have h := H.concrete_prop26_reflection (17 / 50) (10 / 27) (1 / 2) (11 / 20) δ
      (Set.Ioc (17 / 50) (10 / 27)) (Set.Ico (1 / 2) (11 / 20)) id tieWeight hδ
      (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
      (fun t ht => by norm_num; exact ⟨ht.1, ht.2.le⟩)
      (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
      (fun t _ => by unfold tieWeight; split_ifs <;> norm_num) hM
    refine vanishes_congr' (fun κ n slope h => ?_) h
    change directedRoughDiscrepancy F κ n slope h (char3THighType n) (char3ZL1bType n) = _
    rw [char3THighType_eq_ZRawType, char3ZL1bType_eq_ZRawType]
  · -- Field #13: unconditionally eliminated via `concrete_high_triangle_vanish`
    intro _ _ _ _ _ _
    exact concrete_high_triangle_vanish H.concrete_prop33_single_row H.concrete_prop26_reflection

/-- **Global Closure `OddTwin.E F = 0` from the Minimal 2-Engine Concrete Bundle**:
For every finite field `F` of characteristic 3, `ConcreteChar3TwoEngineCore F` implies
`OddTwin.E F = 0`. -/
theorem concrete_char3_E_eq_zero_of_two_engine_core (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (H : ConcreteChar3TwoEngineCore F) : OddTwin.E F = 0 :=
  concrete_char3_E_eq_zero F H.toConcreteChar3AnalyticCore

end ConcreteTwoEngineClosure

end

end OddTwin.Char3ConcreteUnsigned
