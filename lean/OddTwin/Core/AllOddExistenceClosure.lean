module

public import OddTwin.Core.AllOddExistenceBridge

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# All-Odd-Characteristic Closure: Subset-Dependent Unsigned Transfer, Exact Rough Selberg Sieve,
# Proposition 4.2 (8-Box) Empirical-to-Model Closure & Quadrature Hooks

This module extends `OddTwin.Core.AllOddExistenceBridge` in pure Mathlib 4.36 (zero `sorry`, zero
`admit`, zero `native_decide`, zero custom `axiom`, zero Drinfeld modules, zero Deligne Weil II,
zero Sawin 2024, zero Stacks, zero Chen 2026) and closes:

1. **Section 1 — Subset-Dependent Bounded/Exponential-Card Unsigned Vanishing Transfer**
   (unconditional for *every* finite field `F` with `3 ≤ |F|`, arbitrary odd characteristic!):
   - Generalizes `Char3UnsignedClosure.vanishesUniformly_unsignedMark_of_bounded` (which takes a
     mass-only `φ : ℝ → ℝ`) to `subsetUnsignedMarkType n c b` with arbitrary subset-dependent
     degree-multiset weight `b : ℕ → Multiset ℕ → ℝ` obeying `|b n e| ≤ M_b * C ^ e.card`
     (`M_b ≥ 0`, `C ≥ 0`), via the Euler-product bound
     `∑_{E ∈ squarefreeRoughDivisors F y D} C^{ω(E)} q^{-deg E} ≤ (3 / κ)^⌈C⌉`!
   - Specializes directly to the exact re-indexed divisor expansion of Proposition 4.4's /
     Proposition 4.2's stratified square `U_{min ≥ d_Y, [l, e]}(Y) * P(Y \ U)^2` (`C = 4`,
     `c = e + R < 1/2`), proving `allOdd_prop44_stratified_unsigned_vanish` unconditionally.
2. **Section 2 — Discrete Dickman Function, Signed Rough Mass, Buchstab Oscillation Contraction &
   Exact `y`-Rough Selberg Sieve `L_{r, y}`** (unconditional, pure Mathlib 4.36):
   - Exact signed Cauchy product `rough_signed_convolution_delta`, discrete Dickman function `s_y`
     with `0 ≤ s_y(k) ≤ 1 / m!` for `k ≥ m * y`, and `signedRoughMass y k = -s_y(k - y - 1) / k`.
   - Exact Buchstab oscillation contraction `|y * p_y(j₁) - y * p_y(j₂)| ≤ 2 / m!` for `j₁, j₂ ≥ m * y`
     (`m ≥ 2`), plus `realBuchstab z ≥ 1/2` on `[1, 4]` and `y * p_y(d) ≥ 2/5` for `y ≥ 20, d ≥ 3y`.
   - Exact `y`-rough Selberg weight `roughSelbergWeight y r m` (`= 1` when `min m > r`, `L² ≥ 0`),
     its exact `(A, B, C)` second-moment formula `roughSelberg_second_moment_eq`, and the exact
     asymptotic upper bound `m₀ * ∑ w(m) L_{r, y}(m)² ≤ (1 + η) * (m₀ / r)` (`κ → 0⁺`).
   - Exact super-exponential vanishing `modelMeasure_markZc_tendsto_zero` (`|Λ_n(markZc n c I)| → 0`).
3. **Section 3 — Empirical-to-Model Closure of Proposition 4.2 (`eight_box_middle_bound`)**:
   - Defines `AllOddBoxEngines F` (honestly holding `core : AllOddTwoEngineCore F` plus the two
     paper engines Cor 2.4(1) minimal-prime deletion and Prop 2.6 four-margin reflection deletion —
     zero `eight_box_middle_bound`, zero `zero_auto_middle_bound`, zero unsigned vanishing, zero
     `L_{R/2}`, zero Buchstab assumptions!).
   - Proves `allOdd_eightBox_single_box_bound` for every nonzero box via `L`-mesh refinement,
     `allOdd_prop44_stratified_unsigned_vanish`, `modelMeasure_minDeletedBandType_le_density`,
     `roughSelberg_second_moment_upper`, and `roughPartMass_le_eightBoxDensity`.
   - Proves `allOdd_eightBox_deleted_box_vanish` for `(0, 0)` and `(3, 3)`, deduces
     `AllOddEightBoxTransfer F`, and concludes `allOdd_eightBox_E_and_existence_of_box_engines`.
4. **Section 4 — Proposition 4.4 Safe-Cell Wiring & Quadrature Certificate Hooks**:
   - Connects `CutoffRepair.safe_stratified_pre_region_valid`, `stratified_square_optimal_cost`, and
     `allOdd_prop44_stratified_unsigned_vanish` into `allOdd_prop44_safe_cell_wiring`.
   - Connects `UniversalPreBreach.pre_lintegral_eq_positive_part`,
     `CutoffRepair.retained_realBuchstab_le_00389_of_log_mesh`, and
     `OrderedUnion.old_cap_checkpoint_of_log_mesh` to `AllOddExistenceBridge`, explicitly documenting
     the exact remaining uncomputed full-grid sums (`520,710`-cell `N=7200`, `preSet` log mesh
     `2075/10^6`, `retainedSet` log mesh `1889404/10^9`).
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter MeasureTheory UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs OddTwin.Certs.Char3
open OddTwin.Certs.BuchstabConstruction
open OddTwin.Certs.Quadrature
open OddTwin.Certs.Quadrature.CutoffRepair
open OddTwin.Certs.Quadrature.UniversalBridge
open OddTwin.Certs.Quadrature.UniversalPreBreach (preSet pre_lintegral_eq_positive_part
  positivePartLogarithmicIntegrand)
open OddTwin.Certs.Quadrature.OrderedUnion
open OddTwin.Certs.QuadratureGrid (logDensity)
open OddTwin.Char3ClosureAssembly OddTwin.RoughDiscrepancy
open OddTwin.Char3ConcreteUnsigned OddTwin.Char3UnsignedClosure OddTwin.Char3Prop33Closure
open OddTwin.MainTheoremAssembly OddTwin.AllOddExistenceBridge
open OddTwin.ExactIdentities (factorProduct squarefreeMonicDivisors mem_squarefreeMonicDivisors)
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRangeLower OddTwin.HayesWeilRHAll
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptyShortBlockProfile
open OddTwin.MinimalPrimeStrip OddTwin.DoubleEmptyDyadicRoughSieve OddTwin.DoubleEmptyBoundedRoughCRT

namespace OddTwin.AllOddExistenceClosure

noncomputable section

/-! ## Section 1: Subset-Dependent Bounded / `C^{|e|}` Unsigned Vanishing Transfer -/

section SubsetUnsignedVanishing

/-- General subset-dependent unsigned divisor mark on a degree multiset `m : Multiset ℕ`:
`∑_{s ⊆ partLabels m, mass s ≤ c} μ(s) * b n (degMult s)`.
Unlike `Char3ConcreteUnsigned.unsignedMarkType`, `b n` depends on the *entire* degree multiset
of the chosen divisor subset `s` (capturing `min s ≥ d_Y`, nested `P_i` weights, and `L_{R/2}²`). -/
def subsetUnsignedMarkType (n : ℕ) (c : ℝ) (b : ℕ → Multiset ℕ → ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ s : Finset ↥(partLabels m),
    if mass (partWeight n m) s ≤ c
    then mobiusSign s * b n (s.val.map fun x => x.1.1)
    else 0

/-- Exact specialization recovering `Char3ConcreteUnsigned.unsignedMarkType`. -/
theorem unsignedMarkType_eq_subsetUnsignedMarkType (n : ℕ) (c : ℝ) (φ : ℝ → ℝ) (m : Multiset ℕ) :
    unsignedMarkType n c φ m =
      subsetUnsignedMarkType n c (fun k e => φ ((e.sum : ℝ) / (k : ℝ))) m := by
  unfold unsignedMarkType subsetUnsignedMarkType
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmass : mass (partWeight n m) s = (((s.val.map fun x => x.1.1).sum : ℕ) : ℝ) / (n : ℝ) := by
    unfold mass partWeight
    rw [← Finset.sum_div]
    refine congrArg (· / (n : ℝ)) ?_
    rw [Finset.sum_eq_multiset_sum, Nat.cast_multiset_sum, Multiset.map_map]
    rfl
  rw [hmass]

/-- Exact binomial pointwise bound: if `|b n e| ≤ M_b * C ^ e.card`, then
`|subsetUnsignedMarkType n c b m| ≤ M_b * (1 + C) ^ m.card`. -/
theorem abs_subsetUnsignedMarkType_le {n : ℕ} {c M_b C : ℝ} (hMb : 0 ≤ M_b) (hC : 0 ≤ C)
    {b : ℕ → Multiset ℕ → ℝ} (hb : ∀ e : Multiset ℕ, |b n e| ≤ M_b * C ^ e.card)
    (m : Multiset ℕ) :
    |subsetUnsignedMarkType n c b m| ≤ M_b * (1 + C) ^ m.card := by
  unfold subsetUnsignedMarkType
  calc
    |∑ s : Finset ↥(partLabels m),
        if mass (partWeight n m) s ≤ c
        then mobiusSign s * b n (s.val.map fun x => x.1.1) else 0|
      ≤ ∑ s : Finset ↥(partLabels m),
          |if mass (partWeight n m) s ≤ c
           then mobiusSign s * b n (s.val.map fun x => x.1.1) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Finset ↥(partLabels m), M_b * C ^ s.card := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · rw [abs_mul, mobiusSign, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hcard : (s.val.map fun x => x.1.1).card = s.card := by
            rw [Multiset.card_map]; rfl
          simpa only [hcard] using hb (s.val.map fun x => x.1.1)
        · rw [abs_zero]; positivity
    _ = M_b * ∑ s ∈ (Finset.univ : Finset ↥(partLabels m)).powerset, C ^ s.card := by
        rw [Finset.mul_sum]; congr 1
    _ = M_b * ∑ k ∈ Finset.range ((Finset.univ : Finset ↥(partLabels m)).card + 1),
          ((Finset.univ : Finset ↥(partLabels m)).card.choose k : ℝ) * C ^ k := by
        congr 1
        rw [Finset.sum_powerset_apply_card]
        refine Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
    _ = M_b * (C + 1) ^ (Finset.univ : Finset ↥(partLabels m)).card := by
        congr 1
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    _ = M_b * (1 + C) ^ m.card := by
        rw [Finset.card_univ, Fintype.card_coe, card_partLabels, add_comm]

/-- Helper: `factorDegreeType` of `factorProduct S` equals `S.val.map natDegree` for any set `S`
of monic irreducible polynomials. -/
theorem factorDegreeType_factorProduct {F : Type*} [Field F] {S : Finset F[X]}
    (hS : ∀ p ∈ S, Irreducible p ∧ p.Monic) :
    AsymmetricRough.factorDegreeType (factorProduct S) = S.val.map Polynomial.natDegree := by
  have hnorm : normalizedFactors (factorProduct S) = S.val := by
    rw [show factorProduct S = S.val.prod by simp [factorProduct, Finset.prod_val],
      normalizedFactors_prod_eq _ (fun p hp => (hS p hp).1)]
    calc
      S.val.map normalize = S.val.map id :=
        Multiset.map_congr rfl fun p hp => (hS p hp).2.normalize_eq_self
      _ = S.val := Multiset.map_id _
  unfold AsymmetricRough.factorDegreeType
  rw [hnorm]

/-- Helper: `(factorDegreeType E).card = (factorSet E).card` for any monic squarefree `E`. -/
theorem card_factorDegreeType_eq_card_factorSet {F : Type*} [Field F] {E : F[X]}
    (hEm : E.Monic) (hEsq : Squarefree E) :
    (AsymmetricRough.factorDegreeType E).card = (AsymmetricRough.factorSet E).card := by
  have hfp : factorProduct (AsymmetricRough.factorSet E) = E := prod_factorSet_eq hEm hEsq
  have hS : ∀ p ∈ AsymmetricRough.factorSet E, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hp
    ⟨h.1, h.2.1⟩
  have hdeg := factorDegreeType_factorProduct hS
  rw [hfp] at hdeg
  rw [hdeg, Multiset.card_map]; rfl

/-- **Exact Divisor-Sum Identity for Subset-Dependent Unsigned Marks on `Rough F n y`**:
For any `n > 0`, `c ≥ 0`, degree-multiset weight `b : ℕ → Multiset ℕ → ℝ`, and `X ∈ Rough F n y`,
`subsetUnsignedMarkType n c b` equals the Möbius-weighted sum over all `y`-rough squarefree monic
divisors `E ∣ X` of degree at most `⌊c n⌋`, with weight `b n (factorDegreeType E)`. -/
theorem subsetUnsignedMarkType_eq_divisor_sum {F : Type*} [Field F] [Fintype F]
    {n y : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) (b : ℕ → Multiset ℕ → ℝ)
    {X : F[X]} (hX : X ∈ Rough F n y) :
    subsetUnsignedMarkType n c b (AsymmetricRough.factorDegreeType X) =
      ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
        if E ∣ X then (moebius F E : ℝ) * b n (AsymmetricRough.factorDegreeType E) else 0 := by
  have hm := hX.1.1
  have hsq := hX.2.1
  have hrough := ((AsymmetricRough.mem_rough_iff_factors n y).mp hX).2.2
  let wF : ↥(AsymmetricRough.factorSet X) → ℝ := fun p => (p.1.natDegree : ℝ) / (n : ℝ)
  -- Step 1: transfer from `partLabels (factorDegreeType X)` to `factorSet X`.
  have hstep1 :
      subsetUnsignedMarkType n c b (AsymmetricRough.factorDegreeType X) =
        ∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ≤ c then mobiusSign s * b n (s.val.map fun p => p.1.natDegree) else 0 := by
    let e := factorSetEquivPartLabels hm hsq
    let E_eq : Finset ↥(AsymmetricRough.factorSet X) ≃
        Finset ↥(partLabels (AsymmetricRough.factorDegreeType X)) := Equiv.finsetCongr e
    unfold subsetUnsignedMarkType
    symm
    rw [← E_eq.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hdeg_e : ∀ p : ↥(AsymmetricRough.factorSet X), (e p).1.1 = p.1.natDegree :=
      fun p => factorSetEquivPartLabels_degree hm hsq p
    have hmass : mass wF s = mass (partWeight n (AsymmetricRough.factorDegreeType X)) (E_eq s) := by
      unfold mass wF partWeight
      change (∑ p ∈ s, (p.1.natDegree : ℝ) / (n : ℝ)) =
        ∑ q ∈ s.map e.toEmbedding, (q.1.1 : ℝ) / (n : ℝ)
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => by simp [hdeg_e p]
    have hmult : (s.val.map fun p => p.1.natDegree) =
        ((E_eq s).val.map fun q => q.1.1) := by
      change (s.val.map fun p => p.1.natDegree) = (s.val.map e).map (fun q => q.1.1)
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun p _ => (hdeg_e p).symm
    have hcard : (E_eq s).card = s.card := Finset.card_map _
    rw [← hmass, ← hmult, mobiusSign, mobiusSign, hcard]
  -- Step 2: transfer from `Finset ↥(factorSet X)` to `(factorSet X).powerset`.
  let liftSet : Finset ↥(AsymmetricRough.factorSet X) → Finset F[X] :=
    fun s => s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hstep2 :
      (∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ≤ c then mobiusSign s * b n (s.val.map fun p => p.1.natDegree) else 0) =
        ∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ≤ c then
            (-1 : ℝ) ^ S.card * b n (S.val.map Polynomial.natDegree)
          else 0 := by
    refine Finset.sum_nbij' liftSet
      (fun S => (AsymmetricRough.factorSet X).attach.filter fun p => p.1 ∈ S)
      (fun s _ => mem_powerset.mpr fun p hp => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
        exact q.2)
      (fun _ _ => mem_univ _)
      (fun s _ => by ext ⟨p, hp⟩; simp [liftSet])
      (fun S hS => by
        ext p
        simp only [liftSet, Finset.mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨q, hq, hEq⟩ => hEq ▸ hq, fun hp => ⟨⟨p, mem_powerset.mp hS hp⟩, hp, rfl⟩⟩)
      (fun s _ => ?_)
    have hcard : (liftSet s).card = s.card := Finset.card_map _
    have hmass : mass wF s = ((∑ p ∈ liftSet s, p.natDegree : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass wF liftSet
      rw [Finset.sum_map, Nat.cast_sum, Finset.sum_div]; rfl
    have hmult : ((liftSet s).val.map Polynomial.natDegree) = s.val.map fun p => p.1.natDegree := by
      change (s.val.map Subtype.val).map Polynomial.natDegree = _
      rw [Multiset.map_map]; rfl
    rw [hmass, hmult, mobiusSign, hcard]
  -- Step 3: transfer from `(factorSet X).powerset` to `squarefreeMonicDivisors X`.
  have hfs_prop : ∀ p ∈ AsymmetricRough.factorSet X, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hm.ne_zero).mp hp
    ⟨h.1, h.2.1⟩
  have hfp_inj : Set.InjOn factorProduct ((AsymmetricRough.factorSet X).powerset : Set (Finset F[X])) := by
    intro S hS T hT hEq
    have hnorm : ∀ U : Finset F[X], U ⊆ AsymmetricRough.factorSet X →
        normalizedFactors (factorProduct U) = U.val := fun U hU => by
      have hU' : ∀ p ∈ U, Irreducible p ∧ p.Monic := fun p hp => hfs_prop p (hU hp)
      rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
        normalizedFactors_prod_eq _ (fun p hp => (hU' p hp).1)]
      calc U.val.map normalize = U.val.map id :=
            Multiset.map_congr rfl fun p hp => (hU' p hp).2.normalize_eq_self
        _ = U.val := Multiset.map_id _
    apply Finset.val_injective
    rw [← hnorm S (mem_powerset.mp hS), ← hnorm T (mem_powerset.mp hT), hEq]
  have hstep3 :
      (∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ≤ c then
            (-1 : ℝ) ^ S.card * b n (S.val.map Polynomial.natDegree)
          else 0) =
        ∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ≤ c then
            (moebius F E : ℝ) * b n (AsymmetricRough.factorDegreeType E)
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
      calc S.val.map normalize = S.val.map id :=
            Multiset.map_congr rfl fun p hp => (hSm p hp).normalize_eq_self
        _ = S.val := Multiset.map_id _
    have hsqS : Squarefree (factorProduct S) :=
      (squarefree_iff_nodup_normalizedFactors (monic_prod_of_monic S id hSm).ne_zero).mpr
        (hnorm.symm ▸ S.nodup)
    have hmobS : (moebius F (factorProduct S) : ℝ) = (-1 : ℝ) ^ S.card := by
      unfold moebius; rw [hsqS.moebius_eq]
      have hcard : (UniqueFactorizationMonoid.factors (factorProduct S)).card = S.card := by
        simpa only [normalizedFactors, Multiset.card_map, Finset.card_def] using
          congrArg Multiset.card hnorm
      rw [hcard]; push_cast; rfl
    have hfdt : AsymmetricRough.factorDegreeType (factorProduct S) = S.val.map Polynomial.natDegree :=
      factorDegreeType_factorProduct (fun p hp => hfs_prop p (hS' hp))
    rw [hdeg, hmobS, hfdt]
  -- Step 4: rewrite over `squarefreeRoughDivisors F y ⌊c n⌋`.
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdeg_iff (E : F[X]) :
      (E.natDegree : ℝ) / (n : ℝ) ≤ c ↔ E.natDegree ≤ Nat.floor (c * (n : ℝ)) := by
    rw [div_le_iff₀ hnpos, Nat.le_floor_iff (mul_nonneg hc hnpos.le)]
  have hstep4 :
      (∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ≤ c then
            (moebius F E : ℝ) * b n (AsymmetricRough.factorDegreeType E) else 0) =
        ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
          if E ∣ X then (moebius F E : ℝ) * b n (AsymmetricRough.factorDegreeType E) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext E
    simp only [Finset.mem_filter, mem_squarefreeRoughDivisors, hdeg_iff]
    constructor
    · rintro ⟨hmem, hdeg⟩
      obtain ⟨hEm, hEX⟩ := (mem_squarefreeMonicDivisors hsq).mp hmem
      have hEsq : Squarefree E := hsq.squarefree_of_dvd hEX
      refine ⟨⟨hEm, hEsq, hdeg, fun π hπ => ?_⟩, hEX⟩
      have hπf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hπ
      exact hrough π ((AsymmetricRough.mem_factorSet hm.ne_zero).mpr ⟨hπf.1, hπf.2.1, hπf.2.2.trans hEX⟩)
    · rintro ⟨⟨hEm, _, hdeg, _⟩, hEX⟩
      exact ⟨(mem_squarefreeMonicDivisors hsq).mpr ⟨hEm, hEX⟩, hdeg⟩
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- **Euler-Product Bound with Exponential Factor-Count Weight `C^{ω(E)}`**:
For *every* finite field `F`, `0 < κ < 1`, `n > 0`, `D ≤ n`, and `0 ≤ C ≤ (k : ℝ)`:
`∑_{E ∈ squarefreeRoughDivisors F (roughCutoff κ n) D} C^{ω(E)} * q^{-deg E} ≤ (3 / κ)^k`. -/
theorem sum_squarefreeRoughDivisors_pow_card_inv_le {F : Type*} [Field F] [Fintype F]
    {κ C : ℝ} {k : ℕ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC0 : 0 ≤ C) (hCk : C ≤ (k : ℝ))
    {n D : ℕ} (hn : 0 < n) (hDn : D ≤ n) :
    (∑ E ∈ squarefreeRoughDivisors F (roughCutoff κ n) D,
      C ^ (AsymmetricRough.factorDegreeType E).card * ((Fintype.card F : ℝ) ^ E.natDegree)⁻¹) ≤
        (3 / κ) ^ k := by
  set y := roughCutoff κ n
  have hyn : y < n := roughCutoff_lt hn
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let Pband : Finset F[X] := (Finset.Ioc y n).biUnion (primesAtDegree (F := F))
  have hsub : squarefreeRoughDivisors F y D ⊆ Pband.powerset.image factorProduct := by
    intro E hE
    obtain ⟨hEm, hEsq, hEd, hErough⟩ := mem_squarefreeRoughDivisors.mp hE
    refine Finset.mem_image.mpr ⟨AsymmetricRough.factorSet E, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hpf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hp
      have hpgt : y < p.natDegree := hErough p hp
      have hple : p.natDegree ≤ n := (natDegree_le_of_dvd hpf.2.2 hEm.ne_zero).trans (hEd.trans hDn)
      exact Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_Ioc.mpr ⟨hpgt, hple⟩,
        mem_primesAtDegree_iff.mpr ⟨hpf.2.1, rfl, hpf.1⟩⟩
    · exact prod_factorSet_eq hEm hEsq
  have hcard_le_k : ∀ E ∈ squarefreeRoughDivisors F y D,
      C ^ (AsymmetricRough.factorDegreeType E).card ≤
        (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card :=
    fun E _ => pow_le_pow_left₀ hC0 hCk _
  have hsum_le_prod :
      (∑ E ∈ squarefreeRoughDivisors F y D,
        (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹) ≤
        ∏ p ∈ Pband, (1 + (k : ℝ) * (q ^ p.natDegree)⁻¹) := by
    have hstep1 :
        (∑ E ∈ squarefreeRoughDivisors F y D,
          (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹) ≤
        ∑ E ∈ Pband.powerset.image factorProduct,
          (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hstep2 :
        (∑ E ∈ Pband.powerset.image factorProduct,
          (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹) ≤
        ∑ S ∈ Pband.powerset,
          (k : ℝ) ^ (AsymmetricRough.factorDegreeType (factorProduct S)).card *
            (q ^ (factorProduct S).natDegree)⁻¹ :=
      Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    have hstep3 :
        (∑ S ∈ Pband.powerset,
          (k : ℝ) ^ (AsymmetricRough.factorDegreeType (factorProduct S)).card *
            (q ^ (factorProduct S).natDegree)⁻¹) =
        ∑ S ∈ Pband.powerset, ∏ p ∈ S, ((k : ℝ) * (q ^ p.natDegree)⁻¹) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSprop : ∀ p ∈ S, Irreducible p ∧ p.Monic := fun p hp => by
        obtain ⟨_, _, hpm⟩ := Finset.mem_biUnion.mp (Finset.mem_powerset.mp hS hp)
        have h' := mem_primesAtDegree_iff.mp hpm
        exact ⟨h'.2.2, h'.1⟩
      have hfdt := factorDegreeType_factorProduct hSprop
      have hdeg : (factorProduct S).natDegree = ∑ p ∈ S, p.natDegree :=
        natDegree_prod_of_monic S id fun p hp => (hSprop p hp).2
      rw [hfdt, Multiset.card_map, hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
        Finset.prod_mul_distrib, Finset.prod_const]
      rfl
    have hstep4 :
        (∑ S ∈ Pband.powerset, ∏ p ∈ S, ((k : ℝ) * (q ^ p.natDegree)⁻¹)) =
        ∏ p ∈ Pband, (1 + (k : ℝ) * (q ^ p.natDegree)⁻¹) := by
      have hpa := (Finset.prod_add (fun p : F[X] => (k : ℝ) * (q ^ p.natDegree)⁻¹)
        (fun _ => (1 : ℝ)) Pband).symm
      simp only [Finset.prod_const_one, mul_one] at hpa
      rw [hpa]
      exact Finset.prod_congr rfl fun _ _ => add_comm _ _
    exact (hstep1.trans hstep2).trans_eq (hstep3.trans hstep4)
  have hprod_le_exp :
      (∏ p ∈ Pband, (1 + (k : ℝ) * (q ^ p.natDegree)⁻¹)) ≤
        Real.exp ((k : ℝ) * ∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := by
    calc (∏ p ∈ Pband, (1 + (k : ℝ) * (q ^ p.natDegree)⁻¹))
        ≤ ∏ p ∈ Pband, Real.exp ((k : ℝ) * (q ^ p.natDegree)⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p _ => by linarith [Real.add_one_le_exp ((k : ℝ) * (q ^ p.natDegree)⁻¹)])
      _ = Real.exp (∑ p ∈ Pband, (k : ℝ) * (q ^ p.natDegree)⁻¹) := (Real.exp_sum _ _).symm
      _ = Real.exp ((k : ℝ) * ∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := by rw [← Finset.mul_sum]
  have hPband_sum : (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) ≤ ∑ d ∈ Finset.Ioc y n, ((d : ℝ))⁻¹ := by
    dsimp only [Pband]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun d hd => ?_
      have hdpos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hcongr : ∀ p ∈ primesAtDegree (F := F) d, (q ^ p.natDegree)⁻¹ = (q ^ d)⁻¹ :=
        fun p hp => by rw [(mem_primesAtDegree_iff.mp hp).2.1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_primesAtDegree_eq_card_P]
      have hN : (Nat.card (P F d) : ℝ) * (d : ℝ) ≤ q ^ d := by
        dsimp only [q]
        exact_mod_cast OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d hdpos
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hqpos d)]
      calc (Nat.card (P F d) : ℝ) ≤ q ^ d / (d : ℝ) := (le_div_iff₀ hdR).mpr hN
        _ = (d : ℝ)⁻¹ * q ^ d := by rw [div_eq_mul_inv, mul_comm]
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
  have hhy : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hy1_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (y : ℝ) + 1) hκ0]; nlinarith
  have hlog_bd : (∑ d ∈ Finset.Ioc y n, ((d : ℝ))⁻¹) ≤ 1 + Real.log ((n : ℝ) / ((y : ℝ) + 1)) := by
    have hsplit : Finset.Ioc y n = insert (y + 1) (Finset.Icc (y + 2) n) := by
      ext d; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : y + 1 ∉ Finset.Icc (y + 2) n := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have h1 : (((y + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ y + 1)
    by_cases h2 : y + 2 ≤ n
    · have hl := sum_inv_Icc_le_log (a := y + 2) (b := n) (by omega) h2
      rw [show y + 2 - 1 = y + 1 by omega] at hl
      have hl' : (∑ d ∈ Finset.Icc (y + 2) n, ((d : ℝ))⁻¹) ≤
          Real.log ((n : ℝ) / ((y : ℝ) + 1)) := by
        convert hl using 1
        · refine Finset.sum_congr rfl fun d _ => by rw [one_div]
        · push_cast; rfl
      linarith
    · have hemp : Finset.Icc (y + 2) n = ∅ := Finset.Icc_eq_empty h2
      rw [hemp, Finset.sum_empty, add_zero]
      have hne : n = y + 1 := by omega
      rw [hne, show ((y + 1 : ℕ) : ℝ) / ((y : ℝ) + 1) = 1 by push_cast; exact div_self (by positivity),
        Real.log_one, add_zero]
      exact h1
  calc
    (∑ E ∈ squarefreeRoughDivisors F y D,
        C ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹)
      ≤ ∑ E ∈ squarefreeRoughDivisors F y D,
          (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹ :=
        Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_right (hcard_le_k E hE) (by positivity)
    _ ≤ Real.exp ((k : ℝ) * ∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := hsum_le_prod.trans hprod_le_exp
    _ ≤ Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / ((y : ℝ) + 1)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hPband_sum.trans hlog_bd) (Nat.cast_nonneg k))
    _ = (Real.exp (1 + Real.log ((n : ℝ) / ((y : ℝ) + 1)))) ^ k := by
        rw [Real.exp_nat_mul]
    _ = (Real.exp 1 * ((n : ℝ) / ((y : ℝ) + 1))) ^ k := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ (3 * (1 / κ)) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul Real.exp_one_lt_three.le hhy (by positivity) (by norm_num)) k
    _ = (3 / κ) ^ k := by ring

/-- Non-coprime tail bound with exponential factor-count weight `C^{ω(E)}`:
costs at most `k * (3 / κ)^k / (κ * q^(y+1))`. -/
theorem sum_squarefreeRoughDivisors_not_coprime_pow_card_inv_le {F : Type*} [Field F] [Fintype F]
    {κ C : ℝ} {k : ℕ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC0 : 0 ≤ C) (hCk : C ≤ (k : ℝ))
    {n D : ℕ} (hn : 0 < n) (hDn : D ≤ n)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope) :
    (∑ E ∈ (squarefreeRoughDivisors F (roughCutoff κ n) D).filter (fun E => ¬ IsCoprime E h),
        C ^ (AsymmetricRough.factorDegreeType E).card * ((Fintype.card F : ℝ) ^ E.natDegree)⁻¹) ≤
      (k : ℝ) * (3 / κ) ^ k / (κ * (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1)) := by
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos
  let Hbig : Finset F[X] := (AsymmetricRough.factorSet h).filter fun P => y < P.natDegree
  have hHcard : (Hbig.card : ℝ) ≤ 1 / κ := by
    have hmul : Hbig.card * (y + 1) ≤ n := by
      have hprod_dvd : (∏ P ∈ Hbig, P) ∣ h := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro P hP R hR hne
          have hP' := (AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hP).1
          have hR' := (AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hR).1
          exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            hP'.2.1 hP'.1 hR'.2.1 hR'.1 hne
        · intro P hP
          exact ((AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hP).1).2.2
      have hdeg_le : (∑ P ∈ Hbig, P.natDegree) ≤ n := by
        have hmon : ∀ P ∈ Hbig, P.Monic := fun P hP =>
          ((AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hP).1).2.1
        have hd : (∏ P ∈ Hbig, P).natDegree = ∑ P ∈ Hbig, P.natDegree :=
          natDegree_prod_of_monic Hbig id hmon
        rw [← hd]
        exact (natDegree_le_of_dvd hprod_dvd hh.1).trans (natDegree_le_of_admissibleShift hh)
      calc Hbig.card * (y + 1) = ∑ _P ∈ Hbig, (y + 1) := by simp
        _ ≤ ∑ P ∈ Hbig, P.natDegree := Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2
        _ ≤ n := hdeg_le
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hmulR : (Hbig.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hκ0]
    nlinarith [mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg Hbig.card)]
  let fE : F[X] → ℝ := fun E =>
    (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹
  have hcov : ((squarefreeRoughDivisors F y D).filter fun E => ¬ IsCoprime E h) ⊆
      Hbig.biUnion fun P =>
        ((squarefreeRoughDivisors F y D).filter fun E' => ¬ P ∣ E').image fun E' => P * E' := by
    intro E hE
    obtain ⟨hEmem, hnc⟩ := Finset.mem_filter.mp hE
    obtain ⟨hEm, hEsq, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hEmem
    have hexP : ∃ P ∈ AsymmetricRough.factorSet E, P ∣ h := by
      by_contra hall; push Not at hall; apply hnc
      rw [← prod_factorSet_eq hEm hEsq]
      refine IsCoprime.prod_left fun P hP => ?_
      have hPf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hP
      by_contra hnc'
      exact hall P hP (hPf.1.dvd_iff_not_isCoprime.mpr hnc')
    obtain ⟨P, hPE, hPh⟩ := hexP
    have hPf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hPE
    have hPH : P ∈ Hbig := Finset.mem_filter.mpr
      ⟨(AsymmetricRough.mem_factorSet hh.1).mpr ⟨hPf.1, hPf.2.1, hPh⟩, hErough P hPE⟩
    obtain ⟨E', hEE'⟩ := hPf.2.2
    have hE'm : E'.Monic := hPf.2.1.of_mul_monic_left (hEE' ▸ hEm)
    have hE'sq : Squarefree E' := hEsq.squarefree_of_dvd ⟨P, by rw [hEE', mul_comm]⟩
    have hndvd : ¬ P ∣ E' := fun hd => by
      have hcop := isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp (hEE' ▸ hEsq)).1
      obtain ⟨a, b, hab⟩ := hcop
      obtain ⟨t, ht⟩ := hd
      have h1 : P ∣ 1 := ⟨a + b * t, by rw [← hab, ht]; ring⟩
      exact hPf.1.not_isUnit (isUnit_of_dvd_one h1)
    have hE'deg : E'.natDegree ≤ D := by
      have hd : E.natDegree = P.natDegree + E'.natDegree := by rw [hEE', hPf.2.1.natDegree_mul hE'm]
      omega
    have hE'rough : ∀ π ∈ AsymmetricRough.factorSet E', y < π.natDegree := fun π hπ => by
      have hπf := (AsymmetricRough.mem_factorSet hE'm.ne_zero).mp hπ
      exact hErough π ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr
        ⟨hπf.1, hπf.2.1, hπf.2.2.trans ⟨P, by rw [hEE', mul_comm]⟩⟩)
    exact Finset.mem_biUnion.mpr ⟨P, hPH, Finset.mem_image.mpr
      ⟨E', Finset.mem_filter.mpr
        ⟨mem_squarefreeRoughDivisors.mpr ⟨hE'm, hE'sq, hE'deg, hE'rough⟩, hndvd⟩, hEE'.symm⟩⟩
  have hsumE := sum_squarefreeRoughDivisors_pow_card_inv_le (F := F) hκ0 hκ1 (by positivity : (0 : ℝ) ≤ (k : ℝ))
    le_rfl hn hDn
  have hbiU_le : ∀ (s : Finset F[X]) (g : F[X] → Finset F[X]),
      (∑ E ∈ s.biUnion g, fE E) ≤ ∑ P ∈ s, ∑ E ∈ g P, fE E := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := fE)
      have h2 : 0 ≤ ∑ E ∈ g a ∩ s.biUnion g, fE E :=
        Finset.sum_nonneg fun _ _ => by dsimp only [fE]; positivity
      linarith
  calc
    (∑ E ∈ (squarefreeRoughDivisors F y D).filter (fun E => ¬ IsCoprime E h),
        C ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹)
      ≤ ∑ E ∈ (squarefreeRoughDivisors F y D).filter (fun E => ¬ IsCoprime E h), fE E :=
        Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 hCk _) (by positivity)
    _ ≤ ∑ E ∈ Hbig.biUnion (fun P =>
          ((squarefreeRoughDivisors F y D).filter fun E' => ¬ P ∣ E').image fun E' => P * E'), fE E :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by dsimp only [fE]; positivity
    _ ≤ ∑ P ∈ Hbig, ∑ E ∈ ((squarefreeRoughDivisors F y D).filter fun E' => ¬ P ∣ E').image
          (fun E' => P * E'), fE E := hbiU_le _ _
    _ ≤ ∑ P ∈ Hbig, ∑ E' ∈ (squarefreeRoughDivisors F y D).filter fun E' => ¬ P ∣ E',
          fE (P * E') :=
        Finset.sum_le_sum fun _ _ => Finset.sum_image_le_of_nonneg fun _ _ => by dsimp only [fE]; positivity
    _ ≤ ∑ _P ∈ Hbig, ((k : ℝ) * (q ^ (y + 1))⁻¹ * (3 / κ) ^ k) := by
        refine Finset.sum_le_sum fun P hP => ?_
        have hPf := (AsymmetricRough.mem_factorSet hh.1).mp (Finset.mem_filter.mp hP).1
        have hPgt : y + 1 ≤ P.natDegree := (Finset.mem_filter.mp hP).2
        have hterm : ∀ E' ∈ (squarefreeRoughDivisors F y D).filter (fun E' => ¬ P ∣ E'),
            fE (P * E') = (k : ℝ) * (q ^ P.natDegree)⁻¹ * fE E' := fun E' hE' => by
          obtain ⟨hE'm, hE'sq, _, _⟩ := mem_squarefreeRoughDivisors.mp (Finset.mem_filter.mp hE').1
          have hnd : ¬ P ∣ E' := (Finset.mem_filter.mp hE').2
          have hcop : IsCoprime P E' := hPf.1.coprime_iff_not_dvd.mpr hnd
          have hPEsq : Squarefree (P * E') :=
            squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr hcop, hPf.1.squarefree, hE'sq⟩
          have hcard : (AsymmetricRough.factorDegreeType (P * E')).card =
              1 + (AsymmetricRough.factorDegreeType E').card := by
            rw [card_factorDegreeType_eq_card_factorSet (hPf.2.1.mul hE'm) hPEsq,
              card_factorDegreeType_eq_card_factorSet hE'm hE'sq]
            have hfs : AsymmetricRough.factorSet (P * E') = insert P (AsymmetricRough.factorSet E') := by
              ext Q
              simp only [AsymmetricRough.mem_factorSet (hPf.2.1.mul hE'm).ne_zero,
                Finset.mem_insert, AsymmetricRough.mem_factorSet hE'm.ne_zero]
              constructor
              · rintro ⟨hQi, hQm, hQd⟩
                rcases hQi.prime.dvd_or_dvd hQd with h1 | h2
                · left
                  exact Polynomial.eq_of_monic_of_associated hQm hPf.2.1
                    (hQi.associated_of_dvd hPf.1 h1)
                · exact Or.inr ⟨hQi, hQm, h2⟩
              · rintro (rfl | ⟨hQi, hQm, hQd⟩)
                · exact ⟨hPf.1, hPf.2.1, dvd_mul_right _ _⟩
                · exact ⟨hQi, hQm, hQd.trans (dvd_mul_left _ _)⟩
            have hPnot : P ∉ AsymmetricRough.factorSet E' := fun hm =>
              hnd ((AsymmetricRough.mem_factorSet hE'm.ne_zero).mp hm).2.2
            rw [hfs, Finset.card_insert_of_notMem hPnot]; omega
          dsimp only [fE]
          rw [hcard, hPf.2.1.natDegree_mul hE'm, pow_add, pow_one, pow_add, mul_inv]; ring
        calc
          (∑ E' ∈ (squarefreeRoughDivisors F y D).filter (fun E' => ¬ P ∣ E'), fE (P * E'))
            = ((k : ℝ) * (q ^ P.natDegree)⁻¹) *
                ∑ E' ∈ (squarefreeRoughDivisors F y D).filter (fun E' => ¬ P ∣ E'), fE E' := by
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          _ ≤ ((k : ℝ) * (q ^ (y + 1))⁻¹) * ∑ E' ∈ squarefreeRoughDivisors F y D, fE E' :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (inv_anti₀ (pow_pos hqpos _) (pow_le_pow_right₀ hq1 hPgt)) (Nat.cast_nonneg k))
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                  dsimp only [fE]; positivity)
                (Finset.sum_nonneg fun _ _ => by dsimp only [fE]; positivity) (by positivity)
          _ ≤ ((k : ℝ) * (q ^ (y + 1))⁻¹) * (3 / κ) ^ k :=
              mul_le_mul_of_nonneg_left hsumE (by positivity)
    _ = (Hbig.card : ℝ) * ((k : ℝ) * (q ^ (y + 1))⁻¹ * (3 / κ) ^ k) := by simp
    _ ≤ (1 / κ) * ((k : ℝ) * (q ^ (y + 1))⁻¹ * (3 / κ) ^ k) :=
        mul_le_mul_of_nonneg_right hHcard (by positivity)
    _ = (k : ℝ) * (3 / κ) ^ k / (κ * q ^ (y + 1)) := by ring

/-- Elementary `κ → 0⁺` decay of `A * κ⁻ᵐ * (3^11 / 4^⌊r / κ⌋)` for *any* natural exponent `m`. -/
theorem exists_kappa_inv_pow_nat_mul_four_pow_le {A r ε : ℝ} (m : ℕ)
    (_hA : 0 ≤ A) (hr : 0 < r) (hε : 0 < ε) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      A / κ ^ m * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ)) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => x ^ m * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h2 : Tendsto (fun x : ℝ => (A * 4 * (3 : ℝ) ^ 11 / r ^ m) * (x ^ m * Real.exp (-x)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using h1.const_mul (A * 4 * (3 : ℝ) ^ 11 / r ^ m)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h2).2 ε hε)
  let M' : ℝ := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨r / M', div_pos hr hM'pos, fun κ hκ0 hκle => ?_⟩
  have hgeM : M ≤ r / κ := (le_max_left M 1).trans
    ((le_div_iff₀ hκ0).mpr (by have := (le_div_iff₀ hM'pos).mp hκle; linarith))
  have hboundM := hM (r / κ) hgeM
  have hfour_inv : ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹ ≤ 4 * Real.exp (-(r / κ)) := by
    have hlt : r / κ - 1 < (Nat.floor (r / κ) : ℝ) := by linarith [Nat.lt_floor_add_one (r / κ)]
    have hexp_le : Real.exp (r / κ) ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) := by
      calc Real.exp (r / κ) = Real.exp 1 * Real.exp (r / κ - 1) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ 4 * Real.exp ((Nat.floor (r / κ) : ℕ) : ℝ) :=
            mul_le_mul (by linarith [Real.exp_one_lt_three])
              (Real.exp_le_exp.mpr hlt.le) (Real.exp_pos _).le (by norm_num)
        _ = 4 * (Real.exp 1) ^ Nat.floor (r / κ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ 4 * (4 : ℝ) ^ Nat.floor (r / κ) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) _) (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith
  have hEq : (A * 4 * (3 : ℝ) ^ 11 / r ^ m) * ((r / κ) ^ m * Real.exp (-(r / κ))) =
      A / κ ^ m * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) := by
    rw [div_pow]; field_simp [hr.ne', hκ0.ne']
  calc A / κ ^ m * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor (r / κ))
      = A / κ ^ m * ((3 : ℝ) ^ 11 * ((4 : ℝ) ^ Nat.floor (r / κ))⁻¹) := by ring
    _ ≤ A / κ ^ m * ((3 : ℝ) ^ 11 * (4 * Real.exp (-(r / κ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfour_inv (by positivity)) (by positivity)
    _ = (A * 4 * (3 : ℝ) ^ 11 / r ^ m) * ((r / κ) ^ m * Real.exp (-(r / κ))) := hEq.symm
    _ ≤ ε := hboundM.le

/-- Divisor-sieve main model `M₁(κ, n, c, b)` for a subset-dependent unsigned mark. -/
def subsetUnsignedMarkM1 (F : Type*) [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (c : ℝ) (b : ℕ → Multiset ℕ → ℝ) : ℝ :=
  (n : ℝ) *
    (∏ π ∈ smallPrimes (F := F) (roughCutoff κ n), (1 - ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹)) *
    ∑ E ∈ squarefreeRoughDivisors F (roughCutoff κ n) (Nat.floor (c * (n : ℝ))),
      (moebius F E : ℝ) * b n (AsymmetricRough.factorDegreeType E) *
        ((Fintype.card F : ℝ) ^ E.natDegree)⁻¹

set_option maxHeartbeats 800000 in
/-- **Buchstab-Free 1-Variable Model Comparison for Subset-Dependent Unsigned Marks**:
Compares `modelMeasure κ n (subsetUnsignedMarkType n c b)` directly to `subsetUnsignedMarkM1 F κ n c b`
under `|b n e| ≤ M_b * C ^ e.card` (`0 ≤ C ≤ k`), keeping the `(3^11 / 4^K)` factor polynomial in
`1 / κ` (`(3 / κ)^k / κ`). -/
theorem abs_modelMeasure_subsetUnsignedMark_sub_M1_le {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n K k : ℕ} (hn : 0 < n) (hK : 8 ≤ K) (hk1 : 1 ≤ k)
    {c M_b C : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hMb : 0 ≤ M_b) (hC0 : 0 ≤ C) (hCk : C ≤ (k : ℝ))
    {b : ℕ → Multiset ℕ → ℝ} (hb : ∀ e : Multiset ℕ, |b n e| ≤ M_b * C ^ e.card)
    (hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (roughCutoff κ n + 1) ≤ 1) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    |modelMeasure κ n (subsetUnsignedMarkType n c b) - subsetUnsignedMarkM1 F κ n c b| ≤
      (Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      (3 * M_b * (1 + C) ^ R / κ ^ 2) * ((R : ℝ) * δ₀) +
      M_b * (k : ℝ) ^ R * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hylt : y < n := roughCutoff_lt hn
  have hcard_part_le_R : ∀ m ∈ roughPartitions n y, m.parts.card ≤ R := fun m hm => by
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hmul : m.parts.card * (y + 1) ≤ n := by
      have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
      have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          intro h'; rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
          exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
            (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
      exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
    have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
      rw [le_div_iff₀ hκ0]
      nlinarith [mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg m.parts.card)]
    exact (Nat.le_floor_iff (by positivity)).mpr hc
  let Emp₁ : ℝ := ((n : ℝ) / q ^ n) *
    ∑ A : M F n, if A.1 ∈ Rough F n y
      then subsetUnsignedMarkType n c b (AsymmetricRough.factorDegreeType A.1) else 0
  -- Side A: `Emp₁` vs `modelMeasure`.
  have hSideA : |Emp₁ - modelMeasure κ n (subsetUnsignedMarkType n c b)| ≤
      (3 * M_b * (1 + C) ^ R / κ ^ 2) * ((R : ℝ) * δ₀) := by
    have hpart :
        (∑ A : M F n, if A.1 ∈ Rough F n y
          then subsetUnsignedMarkType n c b (AsymmetricRough.factorDegreeType A.1) else 0) =
        ∑ m ∈ roughPartitions n y,
          subsetUnsignedMarkType n c b m.parts * ((roughFiber (1 : F[X]) n y m).card : ℝ) := by
      have hdisj : (roughPartitions n y : Set (Nat.Partition n)).PairwiseDisjoint
          (roughFiber (1 : F[X]) n y) := by
        intro m₁ _ m₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro A h1 h2
        exact hne (Nat.Partition.ext
          ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1))
      have hbiU : (roughPartitions n y).biUnion (roughFiber (1 : F[X]) n y) =
          Finset.univ.filter fun A : M F n => A.1 ∈ Rough F n y := by
        ext A; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          roughFiber, isCoprime_one_left, and_true]
        refine ⟨fun ⟨_, _, hR, _⟩ => hR, fun hR => ?_⟩
        exact ⟨⟨AsymmetricRough.factorDegreeType A.1,
          fun hi => factorDegreeType_pos_of_rough hR _ hi,
          factorDegreeType_sum_of_rough hR⟩,
          mem_roughPartitions.mpr (factorDegreeType_gt_of_rough hR), hR, rfl⟩
      rw [← Finset.sum_filter, ← hbiU, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2.2.1],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hEmp_diff :
        Emp₁ - modelMeasure κ n (subsetUnsignedMarkType n c b) =
        ∑ m ∈ roughPartitions n y,
          subsetUnsignedMarkType n c b m.parts *
            (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m) := by
      dsimp only [Emp₁]; rw [hpart, modelMeasure, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hEmp_diff]
    have hterm : ∀ m ∈ roughPartitions n y,
        |subsetUnsignedMarkType n c b m.parts *
            (((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m)| ≤
          lambdaWeight n m * (M_b * (1 + C) ^ R) * ((R : ℝ) * δ₀) := fun m hm => by
      have hcard_m : (m.parts.card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hcard_part_le_R m hm
      have hfib := roughFiber_card_bounds (F := F) hq monic_one hn (by simp) m hm hδ1
      have hscale : |((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m| ≤
          lambdaWeight n m * ((R : ℝ) * δ₀) := by
        have hle : ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) ≤ lambdaWeight n m := by
          calc ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ)
              ≤ ((n : ℝ) / q ^ n) * ((q ^ n / (n : ℝ)) * lambdaWeight n m) :=
                mul_le_mul_of_nonneg_left hfib.1 (by positivity)
            _ = lambdaWeight n m := by field_simp [hnpos.ne', (pow_pos hqpos n).ne']
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hlw0 : 0 ≤ lambdaWeight n m :=
          mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)
        calc lambdaWeight n m - ((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ)
            = ((n : ℝ) / q ^ n) *
                ((q ^ n / (n : ℝ)) * lambdaWeight n m - ((roughFiber (1 : F[X]) n y m).card : ℝ)) := by
              field_simp [hnpos.ne', (pow_pos hqpos n).ne']
          _ ≤ ((n : ℝ) / q ^ n) * ((m.parts.card : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m)) :=
              mul_le_mul_of_nonneg_left hfib.2 (by positivity)
          _ = lambdaWeight n m * ((m.parts.card : ℝ) * δ₀) := by
              field_simp [hnpos.ne', (pow_pos hqpos n).ne']
          _ ≤ lambdaWeight n m * ((R : ℝ) * δ₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_m (by positivity)) hlw0
      have hbd_m : |subsetUnsignedMarkType n c b m.parts| ≤ M_b * (1 + C) ^ R :=
        (abs_subsetUnsignedMarkType_le hMb hC0 hb m.parts).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (hcard_part_le_R m hm)) hMb)
      rw [abs_mul]
      calc |subsetUnsignedMarkType n c b m.parts| *
              |((n : ℝ) / q ^ n) * ((roughFiber (1 : F[X]) n y m).card : ℝ) - lambdaWeight n m|
          ≤ (M_b * (1 + C) ^ R) * (lambdaWeight n m * ((R : ℝ) * δ₀)) :=
            mul_le_mul hbd_m hscale (abs_nonneg _) (by positivity)
        _ = lambdaWeight n m * (M_b * (1 + C) ^ R) * ((R : ℝ) * δ₀) := by ring
    have hM1_le := modelMeasure_one_le hκ0 hκ1 hn
    have hκ_bd : 1 / κ ≤ 3 / κ ^ 2 := by
      rw [div_le_div_iff₀ hκ0 (pow_pos hκ0 2)]; nlinarith
    calc |∑ m ∈ roughPartitions n y, subsetUnsignedMarkType n c b m.parts * _|
        ≤ ∑ m ∈ roughPartitions n y, |subsetUnsignedMarkType n c b m.parts * _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ roughPartitions n y, lambdaWeight n m * (M_b * (1 + C) ^ R) * ((R : ℝ) * δ₀) :=
          Finset.sum_le_sum hterm
      _ = M_b * (1 + C) ^ R * modelMeasure κ n (fun _ => 1) * ((R : ℝ) * δ₀) := by
          unfold modelMeasure; rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ M_b * (1 + C) ^ R * (3 / κ ^ 2) * ((R : ℝ) * δ₀) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM1_le.trans hκ_bd) (by positivity)) (by positivity)
      _ = (3 * M_b * (1 + C) ^ R / κ ^ 2) * ((R : ℝ) * δ₀) := by ring
  -- Side B: `Emp₁` vs `subsetUnsignedMarkM1`.
  have hSideB : |Emp₁ - subsetUnsignedMarkM1 F κ n c b| ≤
      (Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_b * (k : ℝ) ^ R * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
    let D₀ := Nat.floor (c * (n : ℝ))
    let ESet := squarefreeRoughDivisors F y D₀
    let coeffE (E : F[X]) : ℝ := (moebius F E : ℝ) * b n (AsymmetricRough.factorDegreeType E)
    have hcoeff_abs : ∀ E ∈ ESet,
        |coeffE E| ≤ M_b * (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card := fun E hE => by
      dsimp only [coeffE]; rw [abs_mul]
      have hsq := (mem_squarefreeRoughDivisors.mp hE).2.1
      have hmob1 : |(moebius F E : ℝ)| = 1 := by
        unfold moebius; rw [hsq.moebius_eq]; push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [hmob1, one_mul]
      exact (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hCk _) hMb)
    have hEmp_exp :
        (∑ A : M F n, if A.1 ∈ Rough F n y
          then subsetUnsignedMarkType n c b (AsymmetricRough.factorDegreeType A.1) else 0) =
        ∑ E ∈ ESet, coeffE E * ∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
      calc _ = ∑ A : M F n, ∑ E ∈ ESet,
              if A.1 ∈ Rough F n y then (if E ∣ A.1 then coeffE E else 0) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hR : A.1 ∈ Rough F n y
            · rw [ite_eq_left hR, subsetUnsignedMarkType_eq_divisor_sum hn hc0 b hR]
              exact Finset.sum_congr rfl fun _ _ => by rw [ite_eq_left hR]
            · rw [ite_eq_right hR]; simp [hR]
        _ = ∑ E ∈ ESet, ∑ A : M F n,
              if A.1 ∈ Rough F n y then (if E ∣ A.1 then coeffE E else 0) else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun E _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by
              by_cases h1 : A.1 ∈ Rough F n y <;> by_cases h2 : E ∣ A.1 <;> simp [h1, h2]
    let Emp₁' : ℝ := ((n : ℝ) / q ^ n) *
      ∑ E ∈ ESet, coeffE E *
        ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0
    have hnsq_err : |Emp₁ - Emp₁'| ≤
        M_b * (k : ℝ) ^ R * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by
      have hdiff : Emp₁ - Emp₁' = ((n : ℝ) / q ^ n) *
          ∑ E ∈ ESet, coeffE E *
            ((∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0)) := by
        dsimp only [Emp₁, Emp₁']; rw [hEmp_exp, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / q ^ n)]
      have hinner : ∀ E ∈ ESet,
          |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) -
            (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0)| =
          ∑ A : M F n,
            if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
        intro E _; rw [abs_sub_comm, ← Finset.sum_sub_distrib]
        have hpt : ∀ A : M F n,
            (if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (if A.1 ∈ Rough F n y ∧ E ∣ A.1 then (1 : ℝ) else 0) =
            if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1 then (1 : ℝ) else 0 := by
          intro A
          have hR_iff : A.1 ∈ Rough F n y ↔ Squarefree A.1 ∧ ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 := by
            rw [AsymmetricRough.mem_rough_iff_factors]
            constructor
            · rintro ⟨_, hsq, hgt⟩
              refine ⟨hsq, fun π hπ hdvd => ?_⟩
              have hπ' := mem_smallPrimes.mp hπ
              have := hgt π ((AsymmetricRough.mem_factorSet A.2.1.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩)
              omega
            · rintro ⟨hsq, hav⟩
              refine ⟨A.2, hsq, fun p hp => ?_⟩
              have hf := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hp
              by_contra hle
              exact hav p (mem_smallPrimes.mpr ⟨hf.2.1, hf.1, by omega⟩) hf.2.2
          rw [hR_iff]
          by_cases h1 : ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 <;>
            by_cases h2 : Squarefree A.1 <;>
            by_cases h3 : E ∣ A.1 <;> simp [h1, h2, h3]
        rw [Finset.sum_congr rfl fun A _ => hpt A,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
      have hbad_sum :
          (∑ E ∈ ESet, |coeffE E| *
            ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1
              then (1 : ℝ) else 0) ≤
          M_b * (k : ℝ) ^ R * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1)) := by
        calc
          _ ≤ ∑ E ∈ ESet, (M_b * (k : ℝ) ^ R) *
                ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1
                  then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_right ?_
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              have hEm := (mem_squarefreeRoughDivisors.mp hE).1
              have hEsq := (mem_squarefreeRoughDivisors.mp hE).2.1
              have hEr := (mem_squarefreeRoughDivisors.mp hE).2.2.2
              have hEdeg := (mem_squarefreeRoughDivisors.mp hE).2.2.1
              have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
              have hcardE : (AsymmetricRough.factorDegreeType E).card ≤ R := by
                rw [card_factorDegreeType_eq_card_factorSet hEm hEsq]
                have hmul : (AsymmetricRough.factorSet E).card * (y + 1) ≤ n := by
                  have hmon : ∀ P ∈ AsymmetricRough.factorSet E, P.Monic := fun P hP =>
                    ((AsymmetricRough.mem_factorSet hEm.ne_zero).mp hP).2.1
                  have hds : ∑ P ∈ AsymmetricRough.factorSet E, P.natDegree = E.natDegree := by
                    have h1 := natDegree_prod_of_monic (AsymmetricRough.factorSet E) id hmon
                    change (∏ P ∈ AsymmetricRough.factorSet E, P).natDegree =
                      ∑ P ∈ AsymmetricRough.factorSet E, P.natDegree at h1
                    rw [← h1, prod_factorSet_eq hEm hEsq]
                  calc _ = ∑ _P ∈ AsymmetricRough.factorSet E, (y + 1) := by simp
                    _ ≤ ∑ P ∈ AsymmetricRough.factorSet E, P.natDegree :=
                        Finset.sum_le_sum fun P hP => hEr P hP
                    _ = E.natDegree := hds
                    _ ≤ n := hEdeg.trans hD_le
                have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
                have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
                have hmulR : ((AsymmetricRough.factorSet E).card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by
                  exact_mod_cast hmul
                refine (Nat.le_floor_iff (by positivity)).mpr ?_
                rw [le_div_iff₀ hκ0]
                nlinarith [mul_le_mul_of_nonneg_left hlt.le
                  (Nat.cast_nonneg (AsymmetricRough.factorSet E).card)]
              exact (hcoeff_abs E hE).trans
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ (by exact_mod_cast hk1) hcardE) hMb)
          _ = (M_b * (k : ℝ) ^ R) * ∑ A : M F n, ∑ E ∈ ESet,
                if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1
                  then (1 : ℝ) else 0 := by rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ (M_b * (k : ℝ) ^ R) * ∑ A : M F n,
                if (∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1)
                then (2 : ℝ) ^ R else 0 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by positivity)
              by_cases hcond : (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1
              · have hex : ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1 := by
                  have hnotnd : ¬ (normalizedFactors A.1).Nodup :=
                    mt (squarefree_iff_nodup_normalizedFactors A.2.1.ne_zero).mpr hcond.2
                  rw [Multiset.nodup_iff_count_le_one] at hnotnd; push Not at hnotnd
                  obtain ⟨P, hPcnt⟩ := hnotnd
                  have hP' := (Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp
                    (Multiset.count_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hPcnt)))
                  have hPgt : y < P.natDegree := by
                    by_contra hle
                    exact hcond.1 P (mem_smallPrimes.mpr ⟨hP'.2.1, hP'.1, by omega⟩) hP'.2.2
                  have hP2 : P ^ 2 ∣ A.1 := by
                    have hle : Multiset.replicate 2 P ≤ normalizedFactors A.1 :=
                      Multiset.le_iff_count.mpr fun x => by
                        by_cases hx : x = P
                        · subst hx; simp; omega
                        · simp [hx]
                    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
                    have hprod := congrArg Multiset.prod ht
                    rw [prod_normalizedFactors_eq A.2.1.ne_zero, A.2.1.normalize_eq_self,
                      Multiset.prod_add, Multiset.prod_replicate] at hprod
                    exact ⟨t.prod, hprod⟩
                  exact ⟨P, hP'.2.1, hP'.1, hPgt, hP2⟩
                rw [ite_eq_left hex]
                have hfilt : (∑ E ∈ ESet,
                    if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1
                    then (1 : ℝ) else 0) = ((ESet.filter fun E => E ∣ A.1).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  congr 2; ext E; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hcond.1, hcond.2, h2⟩⟩
                rw [hfilt]
                exact_mod_cast (card_squarefreeRoughDivisors_dvd_le (F := F) (y := y) (D := D₀) A.2).trans
                  (Nat.pow_le_pow_right (by omega)
                    (card_factorSet_le_floor_inv (F := F) hκ0 hκ1 hn A.2 hcond.1))
              · have hzero : (∑ E ∈ ESet,
                    if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1
                    then (1 : ℝ) else 0) = 0 :=
                  Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hcond ⟨h.1, h.2.1⟩
                rw [hzero]; split_ifs <;> positivity
          _ = (M_b * (k : ℝ) ^ R) * (((Finset.univ.filter fun A : M F n =>
                ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1).card : ℝ) *
                (2 : ℝ) ^ R) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M_b * (k : ℝ) ^ R) * (((n : ℝ) * q ^ (n - y - 1)) * (2 : ℝ) ^ R) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
              dsimp only [q]; exact_mod_cast card_large_prime_sq_dvd_le (F := F) n y
          _ = M_b * (k : ℝ) ^ R * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1)) := by ring
      have hq_cancel : ((n : ℝ) / q ^ n) * ((n : ℝ) * q ^ (n - y - 1)) = (n : ℝ) ^ 2 / q ^ (y + 1) := by
        have hsplit : q ^ n = q ^ (n - y - 1) * q ^ (y + 1) := by rw [← pow_add]; congr 1; omega
        rw [hsplit]; field_simp [(pow_pos hqpos _).ne']
      calc ((n : ℝ) / q ^ n) * |∑ E ∈ ESet, coeffE E * _|
          ≤ ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, |coeffE E| *
              ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ ¬ Squarefree A.1 ∧ E ∣ A.1
                then (1 : ℝ) else 0 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun E hE => by rw [abs_mul, hinner E hE]
        _ ≤ ((n : ℝ) / q ^ n) * (M_b * (k : ℝ) ^ R * (2 : ℝ) ^ R * ((n : ℝ) * q ^ (n - y - 1))) :=
            mul_le_mul_of_nonneg_left hbad_sum (by positivity)
        _ = M_b * (k : ℝ) ^ R * (2 : ℝ) ^ R * (((n : ℝ) / q ^ n) * ((n : ℝ) * q ^ (n - y - 1))) := by ring
        _ = M_b * (k : ℝ) ^ R * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1) := by rw [hq_cancel]; ring
    have hsieve_err : |Emp₁' - subsetUnsignedMarkM1 F κ n c b| ≤
        (Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
      let u₀ (π : F[X]) : ℝ := (q ^ π.natDegree)⁻¹
      have hu0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u₀ π := fun _ _ => by dsimp only [u₀]; positivity
      have hu_bd : ∀ π ∈ smallPrimes (F := F) y, u₀ π ≤ 2 / q ^ π.natDegree := fun π _ => by
        dsimp only [u₀]; rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hE_sieve : ∀ E ∈ ESet,
          |(∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
            (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))| ≤
          (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π)) *
            ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
        intro E hE
        obtain ⟨hEm, _, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hE
        let W (A : M F n) : ℝ := if E ∣ A.1 then 1 else 0
        have hsum_eq :
            (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) =
            ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) then W A else 0 :=
          Finset.sum_congr rfl fun _ _ => by dsimp only [W]; split_ifs <;> simp_all
        rw [hsum_eq]
        have hAP : ∀ S : Finset F[X], S ⊆ smallPrimes (F := F) y →
            (∏ π ∈ S, π).natDegree ≤ (4 * K + 6) * y →
            |(∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) -
              (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ S, u₀ π)| ≤
            0 * (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ S, u₀ π) + 0 := by
          intro S hST hSdeg
          have hSm : (∏ π ∈ S, π).Monic :=
            monic_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
          have hcop : IsCoprime E (∏ π ∈ S, π) := IsCoprime.prod_right fun π hπ => by
            have hπ' := mem_smallPrimes.mp (hST hπ)
            by_contra hnc
            have hdvd : π ∣ E := hπ'.2.1.dvd_iff_not_isCoprime.mpr fun h => hnc h.symm
            have := hErough π ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩)
            omega
          have hEDm : (E * ∏ π ∈ S, π).Monic := hEm.mul hSm
          have hEDdeg : (E * ∏ π ∈ S, π).natDegree ≤ n := by rw [hEm.natDegree_mul hSm]; omega
          have hsum_card :
              (∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) =
              ((Finset.univ.filter fun A : M F n => E * (∏ π ∈ S, π) ∣ A.1).card : ℝ) := by
            have h1 : (∑ A : M F n, if (∏ π ∈ S, π) ∣ A.1 then W A else 0) =
                ∑ A : M F n, if E * (∏ π ∈ S, π) ∣ A.1 then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun A _ => by
                have hiff : ((∏ π ∈ S, π) ∣ A.1 ∧ E ∣ A.1) ↔ E * (∏ π ∈ S, π) ∣ A.1 :=
                  ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd h2 h1,
                   fun h => ⟨(dvd_mul_left _ _).trans h, (dvd_mul_right _ _).trans h⟩⟩
                dsimp only [W]
                by_cases hD : (∏ π ∈ S, π) ∣ A.1 <;> by_cases hEd : E ∣ A.1 <;> simp_all
            rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_card, card_monic_dvd_eq n hEDm hEDdeg, Nat.cast_pow]
          have hprod_u : (∏ π ∈ S, u₀ π) = (q ^ (∏ π ∈ S, π).natDegree)⁻¹ := by
            have hd : (∏ π ∈ S, π).natDegree = ∑ π ∈ S, π.natDegree :=
              natDegree_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
            dsimp only [u₀]; rw [hd, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
          rw [hprod_u]
          have hEq : q ^ (n - (E * ∏ π ∈ S, π).natDegree) =
              q ^ n * (q ^ E.natDegree)⁻¹ * (q ^ (∏ π ∈ S, π).natDegree)⁻¹ := by
            have hsplit : q ^ n = q ^ (n - (E * ∏ π ∈ S, π).natDegree) *
                q ^ E.natDegree * q ^ (∏ π ∈ S, π).natDegree := by
              rw [← pow_add, ← pow_add]; congr 1; rw [hEm.natDegree_mul hSm]; omega
            rw [hsplit]; field_simp [(pow_pos hqpos _).ne']
          change |q ^ (n - (E * ∏ π ∈ S, π).natDegree) - _| ≤ _
          rw [hEq, sub_self, abs_zero]; norm_num
        have hds := dyadic_sieve_weighted_bound hq hK le_rfl W
          (fun A => by dsimp only [W]; split_ifs <;> norm_num)
          u₀ hu0 hu_bd (by positivity) le_rfl le_rfl hAP
        simpa only [zero_mul, add_zero, mul_zero] using hds
      have hdiff : Emp₁' - subsetUnsignedMarkM1 F κ n c b =
          ((n : ℝ) / q ^ n) * ∑ E ∈ ESet, coeffE E *
            ((∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 then (1 : ℝ) else 0) -
              (q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))) := by
        dsimp only [Emp₁', subsetUnsignedMarkM1, ESet, D₀, coeffE, u₀]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by field_simp [(pow_pos hqpos n).ne']; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / q ^ n)]
      have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hsumE := sum_squarefreeRoughDivisors_pow_card_inv_le (F := F) hκ0 hκ1
        (by positivity : (0 : ℝ) ≤ (k : ℝ)) le_rfl hn hD_le
      have hpre := mul_prod_one_sub_inv_le (F := F) hq hκ0 hκ1 hn
      have hprod0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π) :=
        Finset.prod_nonneg fun π _ => by
          have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
          dsimp only [u₀]; linarith
      calc ((n : ℝ) / q ^ n) * |∑ E ∈ ESet, coeffE E * _|
          ≤ ((n : ℝ) / q ^ n) * ∑ E ∈ ESet,
              (M_b * (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card) *
                ((q ^ n * (q ^ E.natDegree)⁻¹) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π)) *
                  ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => ?_)
            rw [abs_mul]
            exact mul_le_mul (hcoeff_abs E hE) (hE_sieve E hE) (abs_nonneg _) (by positivity)
        _ = ((n : ℝ) * (∏ π ∈ smallPrimes (F := F) y, (1 - u₀ π))) * M_b *
              (∑ E ∈ ESet, (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card *
                (q ^ E.natDegree)⁻¹) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by field_simp [(pow_pos hqpos n).ne']
        _ ≤ (Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right hpre hMb) hsumE
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
    linarith [abs_sub_le Emp₁ Emp₁' (subsetUnsignedMarkM1 F κ n c b)]
  have htri := abs_sub_le (modelMeasure κ n (subsetUnsignedMarkType n c b)) Emp₁
    (subsetUnsignedMarkM1 F κ n c b)
  rw [abs_sub_comm (modelMeasure κ n (subsetUnsignedMarkType n c b)) Emp₁] at htri
  linarith

set_option maxHeartbeats 1200000 in
/-- **Quantitative Bound on `directedRoughDiscrepancy` for ANY Subset-Dependent Unsigned Mark
with `|b n e| ≤ M_b * C^{|e|}` Paired Against ANY Nonnegative `g ≥ 0`**. -/
theorem abs_directedRoughDiscrepancy_subsetUnsignedMark_nonneg_le {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n K k : ℕ} (hn : 0 < n) (hK : 8 ≤ K) (hk1 : 1 ≤ k)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope)
    {c M_b C : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hMb : 0 ≤ M_b) (hC0 : 0 ≤ C) (hCk : C ≤ (k : ℝ))
    {b : ℕ → Multiset ℕ → ℝ} (hb : ∀ e : Multiset ℕ, |b n e| ≤ M_b * C ^ e.card)
    {g : Multiset ℕ → ℝ} (hg0 : ∀ m, 0 ≤ g m)
    {M_g : ℝ} (hMg0 : 0 ≤ M_g) (hgB : ∀ m ∈ roughPartitions n (roughCutoff κ n), g m.parts ≤ M_g)
    (hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (roughCutoff κ n + 1) ≤ 1)
    (hS_small : (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1)
    (hR_small : ((Nat.floor (1 / κ) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1 / 2) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    let D₀ : ℕ := Nat.floor (c * (n : ℝ))
    let D_max : ℕ := (4 * K + 6) * y
    let M_g_mod : ℝ := modelMeasure κ n g
    |directedRoughDiscrepancy F κ n slope h (subsetUnsignedMarkType n c b) g| ≤
      (7 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_b * (3 / κ) ^ k * M_g_mod *
        ((36 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / singularSeries F 1 + 3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) *
          ((R : ℝ) * δ₀)) +
      (M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) +
        M_b * (k : ℝ) ^ R * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) +
        M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
          ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (y + 1))) +
      (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  set D₀ := Nat.floor (c * (n : ℝ))
  set D_max := (4 * K + 6) * y
  let M_g_mod : ℝ := modelMeasure κ n g
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hylt : y < n := roughCutoff_lt hn
  have hS1pos : 0 < singularSeries F 1 := singularSeries_pos F (by omega) one_ne_zero
  have hS1 : singularSeries F 1 ≤ singularSeries F h := singularSeries_one_le (F := F) hq hh.1
  have hSh_pos : 0 < singularSeries F h := hS1pos.trans_le hS1
  have hMg_mod0 : 0 ≤ M_g_mod :=
    Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)) (hg0 m.parts)
  have hD_le : D₀ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  let ESet := squarefreeRoughDivisors F y D₀
  let E_cop := ESet.filter fun E => IsCoprime E h
  let coeffE (E : F[X]) : ℝ := (moebius F E : ℝ) * b n (AsymmetricRough.factorDegreeType E)
  let fK (E : F[X]) : ℝ := (k : ℝ) ^ (AsymmetricRough.factorDegreeType E).card
  have hcoeff_abs : ∀ E ∈ ESet, |coeffE E| ≤ M_b * fK E := fun E hE => by
    dsimp only [coeffE, fK]; rw [abs_mul]
    have hsq := (mem_squarefreeRoughDivisors.mp hE).2.1
    have hmob1 : |(moebius F E : ℝ)| = 1 := by
      unfold moebius; rw [hsq.moebius_eq]; push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hmob1, one_mul]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hCk _) hMb)
  have hfK_le_R : ∀ E ∈ ESet, fK E ≤ (k : ℝ) ^ R := fun E hE => by
    have hEm := (mem_squarefreeRoughDivisors.mp hE).1
    have hEsq := (mem_squarefreeRoughDivisors.mp hE).2.1
    have hEr := (mem_squarefreeRoughDivisors.mp hE).2.2.2
    have hEdeg := (mem_squarefreeRoughDivisors.mp hE).2.2.1
    have hcardE : (AsymmetricRough.factorDegreeType E).card ≤ R := by
      rw [card_factorDegreeType_eq_card_factorSet hEm hEsq]
      have hmul : (AsymmetricRough.factorSet E).card * (y + 1) ≤ n := by
        have hmon : ∀ P ∈ AsymmetricRough.factorSet E, P.Monic := fun P hP =>
          ((AsymmetricRough.mem_factorSet hEm.ne_zero).mp hP).2.1
        have hds : ∑ P ∈ AsymmetricRough.factorSet E, P.natDegree = E.natDegree := by
          have hdeg := natDegree_prod_of_monic (AsymmetricRough.factorSet E) id hmon
          have hp : (∏ P ∈ AsymmetricRough.factorSet E, id P) = E := prod_factorSet_eq hEm hEsq
          rw [hp] at hdeg
          simpa using hdeg.symm
        calc _ = ∑ _P ∈ AsymmetricRough.factorSet E, (y + 1) := by simp
          _ ≤ ∑ P ∈ AsymmetricRough.factorSet E, P.natDegree :=
              Finset.sum_le_sum fun P hP => hEr P hP
          _ = E.natDegree := hds
          _ ≤ n := hEdeg.trans hD_le
      have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
      have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
      have hmulR : ((AsymmetricRough.factorSet E).card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by
        exact_mod_cast hmul
      refine (Nat.le_floor_iff (by positivity)).mpr ?_
      rw [le_div_iff₀ hκ0]
      nlinarith [mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (AsymmetricRough.factorSet E).card)]
    dsimp only [fK]
    exact pow_le_pow_right₀ (by exact_mod_cast hk1) hcardE
  have hsum_fK : (∑ E ∈ ESet, fK E * (q ^ E.natDegree)⁻¹) ≤ (3 / κ) ^ k :=
    sum_squarefreeRoughDivisors_pow_card_inv_le (F := F) hκ0 hκ1 (by positivity : (0 : ℝ) ≤ (k : ℝ))
      le_rfl hn hD_le
  -- Factor identity on `smallPrimes F y`.
  let u₁ (π : F[X]) : ℝ := if π ∣ h then 0 else (q ^ π.natDegree - 1)⁻¹
  have hu1_0 : ∀ π ∈ smallPrimes (F := F) y, 0 ≤ u₁ π := fun π hπ => by
    dsimp only [u₁]; split_ifs
    · exact le_rfl
    · have h3R : (3 : ℝ) ≤ q ^ π.natDegree := by
        dsimp only [q]; exact_mod_cast hq.trans (by
          simpa only [pow_one] using pow_le_pow_right₀ (by omega) (mem_smallPrimes.mp hπ).2.1.natDegree_pos)
      exact inv_nonneg.mpr (by linarith)
  have hu1_bd : ∀ π ∈ smallPrimes (F := F) y, u₁ π ≤ 2 / q ^ π.natDegree := fun π hπ => by
    dsimp only [u₁]; split_ifs
    · positivity
    · have h3R : (3 : ℝ) ≤ q ^ π.natDegree := by
        dsimp only [q]; exact_mod_cast hq.trans (by
          simpa only [pow_one] using pow_le_pow_right₀ (by omega) (mem_smallPrimes.mp hπ).2.1.natDegree_pos)
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have hprod_u1_eq :
      (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) =
      (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) *
        (∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)) := by
    have hSmp_eq : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) =
        ∏ π ∈ smallPrimes (F := F) y,
          if hp : π.Monic ∧ Irreducible π then singularLocalFactor F h ⟨π, hp⟩ else 1 := by
      unfold smallMonicPrimes
      rw [Finset.prod_image (f := singularLocalFactor F h)
        (g := fun p : {p : F[X] // p ∈ smallPrimes (F := F) y} =>
          (⟨p.1, (mem_smallPrimes.mp p.2).1, (mem_smallPrimes.mp p.2).2.1⟩ : MonicPrime F))
        (fun a _ b _ h => Subtype.ext (congrArg (fun π : MonicPrime F => π.1) h))]
      rw [← Finset.prod_attach (smallPrimes (F := F) y)
        (fun p => if hp : p.Monic ∧ Irreducible p then singularLocalFactor F h ⟨p, hp⟩ else 1)]
      exact Finset.prod_congr rfl fun p _ => by
        have hp' := mem_smallPrimes.mp p.2; rw [dite_eq_left ⟨hp'.1, hp'.2.1⟩]
    rw [hSmp_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun π hπ => by
      have hp := mem_smallPrimes.mp hπ; rw [dite_eq_left ⟨hp.1, hp.2.1⟩]
      exact shifted_local_avoid_eq_singular_mul hq h ⟨π, hp.1, hp.2.1⟩
  have htrunc_ratio := singularSeries_trunc_ratio_sub_one_le hq hκ0 hκ1 hn hh hS_small
  have htrunc_le3 : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h ≤ 3 := by
    have h1 := (abs_le.mp htrunc_ratio).2
    have h2 : 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) ≤ 2 := by
      rw [show 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) =
        2 * ((16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1)) by ring]; linarith
    change (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h - 1 ≤ _ at h1
    linarith
  have htrunc_nonneg : 0 ≤ (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h :=
    div_nonneg (Finset.prod_nonneg fun π _ => (singularLocalFactor_pos F (by omega) h π).le) hSh_pos.le
  let normC : ℝ := (n : ℝ) ^ 2 / (q ^ n * singularSeries F h)
  have hnormC0 : 0 ≤ normC := by positivity
  let Emp : ℝ := empiricalPairMeasure F κ n slope h (subsetUnsignedMarkType n c b) g
  let EmpRelax : ℝ := normC * ∑ E ∈ E_cop, coeffE E *
    ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
      then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0
  let ModCop : ℝ := normC * ∑ E ∈ E_cop, coeffE E *
    ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod) *
      (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)))
  let ModFull : ℝ := subsetUnsignedMarkM1 F κ n c b * M_g_mod
  -- STEP A: non-squarefree / shared-prime tail.
  have hStepA : |Emp - EmpRelax| ≤
      M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) := by
    have hEmp_eq : Emp = normC * ∑ E ∈ E_cop, coeffE E *
        ∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
            Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
      dsimp only [Emp, normC, empiricalPairMeasure, AsymmetricRough.pairSum]; congr 1
      calc _ = ∑ A : M F n, ∑ E ∈ E_cop,
              if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
              then coeffE E * g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hc : A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
                Squarefree (A.1 * affine F slope h A.1)
            · rw [ite_eq_left hc, subsetUnsignedMarkType_eq_divisor_sum hn hc0 b hc.1, Finset.sum_mul,
                show E_cop = ESet.filter (fun E => IsCoprime E h) from rfl, Finset.sum_filter]
              refine Finset.sum_congr rfl fun E _ => ?_
              by_cases hEA : E ∣ A.1
              · have hEh : IsCoprime E h := by
                  have hcopEY := IsCoprime.mono hEA dvd_rfl
                    (isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hc.2.2).1)
                  obtain ⟨a', b', hab⟩ := hcopEY; obtain ⟨t, ht⟩ := hEA
                  refine ⟨a' + b' * Polynomial.C (slope : F) * t, b', ?_⟩
                  have haff : affine F slope h A.1 = Polynomial.C (slope : F) * A.1 + h := rfl
                  rw [haff, ht] at hab; linear_combination hab
                dsimp only [coeffE]; simp [hc.1, hc.2.1, hc.2.2, hEA, hEh]
              · simp [hEA]
            · rw [ite_eq_right hc]; symm
              exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
        _ = ∑ E ∈ E_cop, ∑ A : M F n, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun E _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun A _ => by
              by_cases h1 : A.1 ∈ Rough F n y <;> by_cases h2 : E ∣ A.1 <;> simp [h1, h2]
    rw [hEmp_eq]; dsimp only [EmpRelax]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hnormC0]
    have hinner : ∀ E ∈ E_cop,
        |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
            Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
         (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0)| =
        ∑ A : M F n,
          if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
              ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
      intro E _; rw [abs_sub_comm, ← Finset.sum_sub_distrib]
      have hpt : ∀ A : M F n,
          (if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          (if A.1 ∈ Rough F n y ∧ affine F slope h A.1 ∈ Rough F n y ∧
              Squarefree (A.1 * affine F slope h A.1) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
          if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
              ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
          then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
        intro A
        have hR_iff : A.1 ∈ Rough F n y ↔ Squarefree A.1 ∧ ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 := by
          rw [AsymmetricRough.mem_rough_iff_factors]
          constructor
          · rintro ⟨_, hsq, hgt⟩
            refine ⟨hsq, fun π hπ hdvd => ?_⟩
            have hπ' := mem_smallPrimes.mp hπ
            have := hgt π ((AsymmetricRough.mem_factorSet A.2.1.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩)
            omega
          · rintro ⟨hsq, hav⟩
            refine ⟨A.2, hsq, fun p hp => ?_⟩
            have hf := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hp
            by_contra hle
            exact hav p (mem_smallPrimes.mpr ⟨hf.2.1, hf.1, by omega⟩) hf.2.2
        rw [hR_iff]
        by_cases h1 : ∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1 <;>
          by_cases h2 : affine F slope h A.1 ∈ Rough F n y <;>
          by_cases h3 : Squarefree A.1 <;>
          by_cases h4 : Squarefree (A.1 * affine F slope h A.1) <;>
          by_cases h5 : E ∣ A.1 <;> simp [h1, h2, h3, h4, h5]
      rw [Finset.sum_congr rfl fun A _ => hpt A,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs; exact hg0 _; exact le_rfl)]
    let Bad1 : Finset (M F n) := Finset.univ.filter fun A : M F n =>
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ^ 2 ∣ A.1
    let Bad2 : Finset (M F n) := Finset.univ.filter fun A : M F n =>
      ∃ P : F[X], P.Monic ∧ Irreducible P ∧ y < P.natDegree ∧ P ∣ A.1 ∧ P ∣ affine F slope h A.1
    have hbad_sum :
        (∑ E ∈ E_cop, |coeffE E| *
          ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
              ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) ≤
        M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1)) := by
      calc
        _ ≤ ∑ E ∈ E_cop, (M_b * (k : ℝ) ^ R) *
              ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                  ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 :=
            Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_right
              ((hcoeff_abs E (Finset.mem_filter.mp hE).1).trans
                (mul_le_mul_of_nonneg_left (hfK_le_R E (Finset.mem_filter.mp hE).1) hMb))
              (Finset.sum_nonneg fun _ _ => by split_ifs; exact hg0 _; exact le_rfl)
        _ = (M_b * (k : ℝ) ^ R) * ∑ A : M F n, ∑ E ∈ E_cop, _ := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (M_b * (k : ℝ) ^ R) * ∑ A : M F n, if A ∈ Bad1 ∪ Bad2 then M_g * (2 : ℝ) ^ R else 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by positivity)
            by_cases hcond : (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧
                affine F slope h A.1 ∈ Rough F n y ∧
                ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1))
            · have hmemB : A ∈ Bad1 ∪ Bad2 := by
                by_cases hsqA : Squarefree A.1
                · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  have hnot_cop : ¬ IsCoprime A.1 (affine F slope h A.1) := fun hcop =>
                    hcond.2.2 ⟨hsqA, squarefree_mul_iff.mpr
                      ⟨isRelPrime_iff_isCoprime.mpr hcop, hsqA, hcond.2.1.2.1⟩⟩
                  have hex : ∃ P ∈ AsymmetricRough.factorSet A.1, P ∣ affine F slope h A.1 := by
                    by_contra hall; push Not at hall; apply hnot_cop
                    conv_lhs => rw [← prod_factorSet_eq A.2.1 hsqA]
                    refine IsCoprime.prod_left fun P hP => ?_
                    by_contra hnc
                    exact hall P hP (((AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hP).1.dvd_iff_not_isCoprime.mpr hnc)
                  obtain ⟨P, hPA, hPY⟩ := hex
                  have hPf := (AsymmetricRough.mem_factorSet A.2.1.ne_zero).mp hPA
                  have hPgt : y < P.natDegree := by
                    by_contra hle
                    exact hcond.1 P (mem_smallPrimes.mpr ⟨hPf.2.1, hPf.1, by omega⟩) hPf.2.2
                  exact ⟨P, hPf.2.1, hPf.1, hPgt, hPf.2.2, hPY⟩
                · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  have hnotnd : ¬ (normalizedFactors A.1).Nodup :=
                    mt (squarefree_iff_nodup_normalizedFactors A.2.1.ne_zero).mpr hsqA
                  rw [Multiset.nodup_iff_count_le_one] at hnotnd; push Not at hnotnd
                  obtain ⟨P, hPcnt⟩ := hnotnd
                  have hP' := (Polynomial.mem_normalizedFactors_iff A.2.1.ne_zero).mp
                    (Multiset.count_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hPcnt)))
                  have hPgt : y < P.natDegree := by
                    by_contra hle
                    exact hcond.1 P (mem_smallPrimes.mpr ⟨hP'.2.1, hP'.1, by omega⟩) hP'.2.2
                  have hP2 : P ^ 2 ∣ A.1 := by
                    have hle : Multiset.replicate 2 P ≤ normalizedFactors A.1 :=
                      Multiset.le_iff_count.mpr fun x => by
                        by_cases hx : x = P
                        · subst hx; simp; omega
                        · simp [hx]
                    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
                    have hprod := congrArg Multiset.prod ht
                    rw [prod_normalizedFactors_eq A.2.1.ne_zero, A.2.1.normalize_eq_self,
                      Multiset.prod_add, Multiset.prod_replicate] at hprod
                    exact ⟨t.prod, hprod⟩
                  exact ⟨P, hP'.2.1, hP'.1, hPgt, hP2⟩
              rw [ite_eq_left hmemB]
              have hgY : g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) ≤ M_g :=
                hgB ⟨AsymmetricRough.factorDegreeType (affine F slope h A.1),
                  fun hi => factorDegreeType_pos_of_rough hcond.2.1 _ hi,
                  factorDegreeType_sum_of_rough hcond.2.1⟩
                  (mem_roughPartitions.mpr (factorDegreeType_gt_of_rough hcond.2.1))
              have hcardE : ((E_cop.filter fun E => E ∣ A.1).card : ℝ) ≤ (2 : ℝ) ^ R := by
                exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
                  ((card_squarefreeRoughDivisors_dvd_le (F := F) (y := y) (D := D₀) A.2).trans
                    (Nat.pow_le_pow_right (by omega) (card_factorSet_le_floor_inv (F := F) hκ0 hκ1 hn A.2 hcond.1)))
              have hEqSum :
                  (∑ E ∈ E_cop, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧
                      affine F slope h A.1 ∈ Rough F n y ∧
                      ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                    then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
                  ((E_cop.filter fun E => E ∣ A.1).card : ℝ) *
                    g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                refine congrArg (· * g (AsymmetricRough.factorDegreeType (affine F slope h A.1))) ?_
                exact congrArg (fun S : Finset F[X] => (S.card : ℝ)) (by
                  ext E; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨h1, _, _, _, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨h1, hcond.1, hcond.2.1, hcond.2.2, h2⟩⟩)
              rw [hEqSum, mul_comm M_g]
              exact mul_le_mul hcardE hgY (hg0 _) (by positivity)
            · have hzero : (∑ E ∈ E_cop,
                  if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                      ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
                  then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) = 0 :=
                Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
              rw [hzero]; split_ifs <;> positivity
        _ = (M_b * (k : ℝ) ^ R) * (((Bad1 ∪ Bad2).card : ℝ) * (M_g * (2 : ℝ) ^ R)) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M_b * (k : ℝ) ^ R) * ((2 * (n : ℝ) * q ^ (n - y - 1)) * (M_g * (2 : ℝ) ^ R)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            have hU : (Bad1 ∪ Bad2).card ≤ 2 * n * Fintype.card F ^ (n - y - 1) := by
              have h1 : Bad1.card ≤ n * Fintype.card F ^ (n - y - 1) := card_large_prime_sq_dvd_le (F := F) n y
              have h2 : Bad2.card ≤ n * Fintype.card F ^ (n - y - 1) := card_large_shared_prime_le (F := F) (y := y) hh
              have hu := Finset.card_union_le Bad1 Bad2
              linarith
            dsimp only [q]; exact_mod_cast hU
        _ = M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1)) := by ring
    have hq_cancel : normC * (2 * (n : ℝ) * q ^ (n - y - 1)) ≤
        2 * (n : ℝ) ^ 3 / (singularSeries F 1 * q ^ (y + 1)) := by
      have hsplit : q ^ n = q ^ (n - y - 1) * q ^ (y + 1) := by rw [← pow_add]; congr 1; omega
      have hEq : normC * (2 * (n : ℝ) * q ^ (n - y - 1)) =
          2 * (n : ℝ) ^ 3 / (singularSeries F h * q ^ (y + 1)) := by
        dsimp only [normC]; rw [hsplit]; field_simp [(pow_pos hqpos _).ne', hSh_pos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hS1pos (pow_pos hqpos _))
        (mul_le_mul_of_nonneg_right hS1 (pow_nonneg hqpos.le _))
    calc normC * |∑ E ∈ E_cop, (coeffE E * _ - coeffE E * _)|
        ≤ normC * ∑ E ∈ E_cop, |coeffE E| *
            ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ affine F slope h A.1 ∈ Rough F n y ∧
                ¬ (Squarefree A.1 ∧ Squarefree (A.1 * affine F slope h A.1)) ∧ E ∣ A.1
              then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0 := by
          refine mul_le_mul_of_nonneg_left ?_ hnormC0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun E hE => by rw [← mul_sub, abs_mul, hinner E hE]
      _ ≤ normC * (M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) * q ^ (n - y - 1))) :=
          mul_le_mul_of_nonneg_left hbad_sum hnormC0
      _ = M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (normC * (2 * (n : ℝ) * q ^ (n - y - 1))) := by ring
      _ ≤ M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3 / (singularSeries F 1 * q ^ (y + 1))) :=
          mul_le_mul_of_nonneg_left hq_cancel (by positivity)
      _ = _ := by ring
  -- STEP B: dyadic sieve + Hayes Weil-RH.
  have hsum_fK_phi : (∑ E ∈ E_cop, fK E * (Nat.card (RayGroup E 0) : ℝ)⁻¹) ≤ 2 * (3 / κ) ^ k := by
    calc (∑ E ∈ E_cop, fK E * (Nat.card (RayGroup E 0) : ℝ)⁻¹)
        ≤ ∑ E ∈ ESet, fK E * (Nat.card (RayGroup E 0) : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            dsimp only [fK]; positivity
      _ ≤ ∑ E ∈ ESet, fK E * (2 * (q ^ E.natDegree)⁻¹) := by
          refine Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_left ?_ (by dsimp only [fK]; positivity)
          have hEn : E ∈ squarefreeRoughDivisors F y n := by
            obtain ⟨h1, h2, h3, h4⟩ := mem_squarefreeRoughDivisors.mp hE
            exact mem_squarefreeRoughDivisors.mpr ⟨h1, h2, h3.trans hD_le, h4⟩
          have hr := (rayGroup_inv_sub_pow_inv_le hq hκ0 hκ1 hn hEn hR_small).2
          have h1 : 2 * (R : ℝ) / q ^ (y + 1) ≤ 1 := by
            have : 2 * (R : ℝ) / q ^ (y + 1) = 2 * ((R : ℝ) / q ^ (y + 1)) := by ring
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hqpos.le E.natDegree))
          linarith
      _ = 2 * ∑ E ∈ ESet, fK E * (q ^ E.natDegree)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (3 / κ) ^ k := mul_le_mul_of_nonneg_left hsum_fK (by norm_num)
  have hStepB : |EmpRelax - ModCop| ≤
      (6 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_b * (3 / κ) ^ k * M_g_mod *
        ((36 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / singularSeries F 1) * ((R : ℝ) * δ₀)) +
      (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
    let ε_rel : ℝ := (R : ℝ) * δ₀
    let ε_abs : ℝ := M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)
    have hE_sieve : ∀ E ∈ E_cop,
        let M_W : ℝ := (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)
        |(∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π))| ≤
        M_W * (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
        ε_rel * M_W * (18 * ((y : ℝ) + 1) ^ 2) +
        4 * q ^ D_max * ε_abs := by
      intro E hE; dsimp only
      obtain ⟨hEmem, hEh⟩ := Finset.mem_filter.mp hE
      obtain ⟨hEm, _, hEdeg, hErough⟩ := mem_squarefreeRoughDivisors.mp hEmem
      let W (A : M F n) : ℝ :=
        if E ∣ A.1 ∧ affine F slope h A.1 ∈ Rough F n y
        then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0
      let M_W : ℝ := (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)
      rw [show (∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧
            affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
          ∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) then W A else 0 from
          Finset.sum_congr rfl fun _ _ => by dsimp only [W]; split_ifs <;> simp_all]
      refine dyadic_sieve_weighted_bound hq hK le_rfl W
        (fun _ => by dsimp only [W]; split_ifs; exact hg0 _; exact le_rfl)
        u₁ hu1_0 hu1_bd (by positivity) (by positivity) (by positivity) ?_
      intro S hST hSdeg
      let D : F[X] := ∏ π ∈ S, π
      by_cases hbad : ∃ π ∈ S, π ∣ h
      · obtain ⟨π, hπS, hπh⟩ := hbad
        have hprod0 : (∏ p ∈ S, u₁ p) = 0 :=
          Finset.prod_eq_zero hπS (by dsimp only [u₁]; rw [ite_eq_left hπh])
        have hsum0 : (∑ A : M F n, if D ∣ A.1 then W A else 0) = 0 :=
          Finset.sum_eq_zero fun A _ => by
            by_cases hDA : D ∣ A.1
            · rw [ite_eq_left hDA]; dsimp only [W]
              refine ite_eq_right fun ⟨_, hYR⟩ => ?_
              have hπY := (dvd_affine_iff_dvd_shift slope ((Finset.dvd_prod_of_mem _ hπS).trans hDA)).mpr hπh
              have hπ' := mem_smallPrimes.mp (hST hπS)
              have hgt := (AsymmetricRough.mem_rough_iff_factors n y).mp hYR |>.2.2 π
                ((AsymmetricRough.mem_factorSet hYR.1.1.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hπY⟩)
              omega
            · exact ite_eq_right hDA
        rw [hsum0, hprod0, mul_zero, sub_zero, abs_zero, mul_zero, zero_add]; positivity
      · push Not at hbad
        have hDm : D.Monic := monic_prod_of_monic S id fun π hπ => (mem_smallPrimes.mp (hST hπ)).1
        have hDh : IsCoprime D h := IsCoprime.prod_left fun π hπ => by
          by_contra hnc
          exact hbad π hπ ((mem_smallPrimes.mp (hST hπ)).2.1.dvd_iff_not_isCoprime.mpr hnc)
        have hEDcop : IsCoprime E D := IsCoprime.prod_right fun π hπ => by
          have hπ' := mem_smallPrimes.mp (hST hπ)
          by_contra hnc
          have hdvd : π ∣ E := hπ'.2.1.dvd_iff_not_isCoprime.mpr fun h => hnc h.symm
          have := hErough π ((AsymmetricRough.mem_factorSet hEm.ne_zero).mpr ⟨hπ'.2.1, hπ'.1, hdvd⟩)
          omega
        let Q : F[X] := E * D
        have hQm : Q.Monic := hEm.mul hDm
        have hQdeg : Q.natDegree ≤ n := by
          dsimp only [Q, D] at *; rw [hEm.natDegree_mul hDm]; omega
        have hQh : IsCoprime Q h := hEh.mul_left hDh
        have hsum_Y :
            (∑ A : M F n, if D ∣ A.1 then W A else 0) =
            ∑ Y : M F n, if Y.1 ∈ Rough F n y ∧ Q ∣ Y.1 - h
              then g (AsymmetricRough.factorDegreeType Y.1) else 0 := by
          let e := affineMonicEquiv F hh
          conv_rhs => rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun A _ => ?_
          have heA : (e A).1 = affine F slope h A.1 := rfl
          have hdiv_iff : (D ∣ A.1 ∧ E ∣ A.1) ↔ Q ∣ (e A).1 - h := by
            have h1 : (D ∣ A.1 ∧ E ∣ A.1) ↔ Q ∣ A.1 :=
              ⟨fun ⟨h1', h2'⟩ => hEDcop.mul_dvd h2' h1',
               fun h' => ⟨(dvd_mul_left _ _).trans h', (dvd_mul_right _ _).trans h'⟩⟩
            have h2 : Q ∣ A.1 ↔ Q ∣ (e A).1 - h := by
              rw [heA, show affine F slope h A.1 - h = Polynomial.C (slope : F) * A.1 by unfold affine; ring]
              refine ⟨fun hd => hd.mul_left _, fun hd => ?_⟩
              have hinv := hd.mul_left (Polynomial.C ((slope⁻¹ : Fˣ) : F))
              rwa [← mul_assoc, ← Polynomial.C_mul, Units.inv_mul, Polynomial.C_1, one_mul] at hinv
            exact h1.trans h2
          rw [heA]; dsimp only [W]
          by_cases hD : D ∣ A.1 <;> by_cases hEa : E ∣ A.1 <;>
            by_cases hY : affine F slope h A.1 ∈ Rough F n y <;> simp_all
        have hphi_prod : (Nat.card (RayGroup Q 0) : ℝ)⁻¹ =
            (Nat.card (RayGroup E 0) : ℝ)⁻¹ * ∏ π ∈ S, u₁ π := by
          have hDcard : (Nat.card (RayGroup D 0) : ℝ) = ∏ π ∈ S, (q ^ π.natDegree - 1) := by
            have hind : ∀ U : Finset F[X], U ⊆ smallPrimes (F := F) y →
                (Nat.card (RayGroup (∏ π ∈ U, π) 0) : ℝ) = ∏ π ∈ U, (q ^ π.natDegree - 1) := by
              intro U
              induction U using Finset.induction_on with
              | empty =>
                intro _; simp only [Finset.prod_empty]
                have h1 := card_rayGroup_zero_eq_mul_prod (F := F) 1 monic_one
                have hemp : OddTwin.DiagonalPrimeSieveMass.labelledFactors (1 : F[X]) one_ne_zero = ∅ := by
                  ext P; simp [OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors]
                rw [hemp, Finset.prod_empty, natDegree_one, pow_zero, mul_one] at h1; exact h1
              | @insert a U ha ih =>
                intro hU
                have ha' := mem_smallPrimes.mp (hU (Finset.mem_insert_self a U))
                have hU' : U ⊆ smallPrimes (F := F) y := fun x hx => hU (Finset.mem_insert_of_mem hx)
                have hUm : (∏ π ∈ U, π).Monic :=
                  monic_prod_of_monic U id fun π hπ => (mem_smallPrimes.mp (hU' hπ)).1
                have hcopU : IsCoprime a (∏ π ∈ U, π) := IsCoprime.prod_right fun π hπ =>
                  OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
                    ha'.1 ha'.2.1 (mem_smallPrimes.mp (hU' hπ)).1 (mem_smallPrimes.mp (hU' hπ)).2.1
                    (fun hEq => ha (hEq ▸ hπ))
                rw [Finset.prod_insert ha, Finset.prod_insert ha,
                  card_rayGroup_zero_mul ha'.1 hUm hcopU,
                  card_rayGroup_zero_prime ha'.1 ha'.2.1, ih hU']
            exact hind S hST
          have hprod_u : (∏ π ∈ S, u₁ π) = (∏ π ∈ S, (q ^ π.natDegree - 1))⁻¹ := by
            rw [← Finset.prod_inv_distrib]
            exact Finset.prod_congr rfl fun π hπ => by dsimp only [u₁]; rw [ite_eq_right (hbad π hπ)]
          dsimp only [Q]; rw [card_rayGroup_zero_mul hEm hDm hEDcop, mul_inv, hDcard, hprod_u]
        have hg_abs_eq : modelMeasure κ n (fun m => |g m|) = M_g_mod :=
          Finset.sum_congr rfl fun m _ => by dsimp only; rw [abs_of_nonneg (hg0 m.parts)]
        have hAP_Q := abs_ap_roughType_sum_sub_main_le hq hκ0 hκ1 hn hQm hQdeg hQh g hMg0
          (fun m hm => by rw [abs_of_nonneg (hg0 m.parts)]; exact hgB m hm) hδ1
        rw [hsum_Y]; dsimp only [M_W, ε_rel, ε_abs, δ₀, M_g_mod]
        dsimp only at hAP_Q; rw [hphi_prod, hg_abs_eq] at hAP_Q
        refine (le_of_eq (by congr 1; ring)).trans (hAP_Q.trans (le_of_eq (by ring)))
    have hdiff : EmpRelax - ModCop = normC * ∑ E ∈ E_cop, coeffE E *
        ((∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧
            affine F slope h A.1 ∈ Rough F n y
            then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
          ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod) *
            (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)))) := by
      dsimp only [EmpRelax, ModCop]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hdiff, abs_mul, abs_of_nonneg hnormC0]
    have hEcop_card : (E_cop.card : ℝ) ≤ 2 * q ^ D₀ := by
      let MonD : Finset F[X] :=
        (Finset.range (D₀ + 1)).biUnion fun d => (Finset.univ : Finset (M F d)).image Subtype.val
      have hsub : E_cop ⊆ MonD := fun E hE => by
        obtain ⟨hEm, _, hEdeg, _⟩ := mem_squarefreeRoughDivisors.mp (Finset.mem_filter.mp hE).1
        exact Finset.mem_biUnion.mpr ⟨E.natDegree, Finset.mem_range.mpr (by omega),
          Finset.mem_image.mpr ⟨⟨E, hEm, rfl⟩, Finset.mem_univ _, rfl⟩⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_monic_deg_le hq D₀)
    have hprod_norm_le :
        ((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h ≤
        3 * Real.exp (2 * q) / κ := by
      rw [hprod_u1_eq]
      have hpre := mul_prod_one_sub_inv_le (F := F) hq hκ0 hκ1 hn
      have hprod0 : 0 ≤ ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹) :=
        Finset.prod_nonneg fun π _ => by
          have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
          linarith
      calc _ = ((∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h) *
              ((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)) := by ring
        _ ≤ 3 * (Real.exp (2 * q) / κ) := mul_le_mul htrunc_le3 hpre (mul_nonneg hnpos.le hprod0) (by norm_num)
        _ = _ := by ring
    have hT1 : normC * ∑ E ∈ E_cop, (M_b * fK E) *
        (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
          (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) ≤
        (6 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
      have hEq :
          normC * ∑ E ∈ E_cop, (M_b * fK E) *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) =
          (((n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) / singularSeries F h) *
            (∑ E ∈ E_cop, fK E * (Nat.card (RayGroup E 0) : ℝ)⁻¹) * M_b * M_g_mod *
              ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) := by
        dsimp only [normC]; rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
      rw [hEq]
      have h12 := mul_le_mul hprod_norm_le hsum_fK_phi
        (Finset.sum_nonneg fun _ _ => by dsimp only [fK]; positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h12 hMb) hMg_mod0) (by positivity)).trans_eq (by ring)
    have hT2 : normC * ∑ E ∈ E_cop, (M_b * fK E) *
        (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
          (18 * ((y : ℝ) + 1) ^ 2)) ≤
        M_b * (3 / κ) ^ k * M_g_mod *
          ((36 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / singularSeries F 1) * ((R : ℝ) * δ₀)) := by
      have hEq :
          normC * ∑ E ∈ E_cop, (M_b * fK E) *
            (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (18 * ((y : ℝ) + 1) ^ 2)) =
          ((n : ℝ) / singularSeries F h) *
            (∑ E ∈ E_cop, fK E * (Nat.card (RayGroup E 0) : ℝ)⁻¹) * M_b * M_g_mod *
              (18 * ((y : ℝ) + 1) ^ 2 * ε_rel) := by
        dsimp only [normC]; rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
      rw [hEq]
      have hnS : (n : ℝ) / singularSeries F h ≤ (n : ℝ) / singularSeries F 1 :=
        div_le_div_of_nonneg_left hnpos.le hS1pos hS1
      have h12 := mul_le_mul hnS hsum_fK_phi
        (Finset.sum_nonneg fun _ _ => by dsimp only [fK]; positivity) (div_nonneg hnpos.le hS1pos.le)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h12 hMb) hMg_mod0) (by positivity)).trans_eq (by dsimp only [ε_rel]; ring)
    have hT3 : normC * ∑ E ∈ E_cop, (M_b * fK E) * (4 * q ^ D_max * ε_abs) ≤
        (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) *
          ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
      have hnormS : normC ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F 1) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hqpos n) hS1pos)
          (mul_le_mul_of_nonneg_left hS1 (pow_nonneg hqpos.le n))
      have hsle : (∑ E ∈ E_cop, (M_b * fK E) * (4 * q ^ D_max * ε_abs)) ≤
          (E_cop.card : ℝ) * (M_b * (k : ℝ) ^ R * (4 * q ^ D_max * ε_abs)) := by
        calc _ ≤ ∑ _E ∈ E_cop, (M_b * (k : ℝ) ^ R * (4 * q ^ D_max * ε_abs)) :=
              Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hfK_le_R E (Finset.mem_filter.mp hE).1) hMb) (by positivity)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hsum_nn : 0 ≤ ∑ E ∈ E_cop, (M_b * fK E) * (4 * q ^ D_max * ε_abs) :=
        Finset.sum_nonneg fun _ _ => by dsimp only [fK]; positivity
      have hnorm_nn : 0 ≤ (n : ℝ) ^ 2 / (q ^ n * singularSeries F 1) :=
        div_nonneg (by positivity) (mul_pos (pow_pos hqpos n) hS1pos).le
      calc _ ≤ ((n : ℝ) ^ 2 / (q ^ n * singularSeries F 1)) *
              ((2 * q ^ D₀) * (M_b * (k : ℝ) ^ R * (4 * q ^ D_max * ε_abs))) :=
            mul_le_mul hnormS (hsle.trans (mul_le_mul_of_nonneg_right hEcop_card (by positivity)))
              hsum_nn hnorm_nn
        _ = _ := by dsimp only [ε_abs]; ring
    calc normC * |∑ E ∈ E_cop, coeffE E *
            ((∑ A : M F n, if (∀ π ∈ smallPrimes (F := F) y, ¬ π ∣ A.1) ∧ E ∣ A.1 ∧
                affine F slope h A.1 ∈ Rough F n y
                then g (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
              ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod) *
                (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π))))|
        ≤ normC * ∑ E ∈ E_cop, (M_b * fK E) *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
             ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (18 * ((y : ℝ) + 1) ^ 2) +
             4 * q ^ D_max * ε_abs) := by
          refine mul_le_mul_of_nonneg_left ?_ hnormC0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => ?_)
          rw [abs_mul]
          exact mul_le_mul (hcoeff_abs E (Finset.mem_filter.mp hE).1) (hE_sieve E hE)
            (abs_nonneg _) (by dsimp only [fK]; positivity)
      _ = normC * ∑ E ∈ E_cop, (M_b * fK E) *
            (((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (∏ π ∈ smallPrimes (F := F) y, (1 - u₁ π)) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) +
          normC * ∑ E ∈ E_cop, (M_b * fK E) *
            (ε_rel * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * M_g_mod)) *
              (18 * ((y : ℝ) + 1) ^ 2)) +
          normC * ∑ E ∈ E_cop, (M_b * fK E) * (4 * q ^ D_max * ε_abs) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      _ ≤ _ := by linarith
  -- STEP C: `|ModCop - ModFull|`.
  have hStepC : |ModCop - ModFull| ≤
      M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
        ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (y + 1)) := by
    let P_sieve : ℝ := (n : ℝ) * ∏ π ∈ smallPrimes (F := F) y, (1 - (q ^ π.natDegree)⁻¹)
    have hP_sieve0 : 0 ≤ P_sieve := mul_nonneg hnpos.le (Finset.prod_nonneg fun π _ => by
      have : (q ^ π.natDegree)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      linarith)
    have hP_sieve_le : P_sieve ≤ Real.exp (2 * q) / κ := mul_prod_one_sub_inv_le hq hκ0 hκ1 hn
    let S_ratio : ℝ := (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h
    have hModCop_eq : ModCop = S_ratio * P_sieve * M_g_mod *
        ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹ := by
      dsimp only [ModCop, normC, S_ratio, P_sieve]; rw [hprod_u1_eq, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by field_simp [(pow_pos hqpos n).ne', hnpos.ne', hSh_pos.ne']
    let ModCop1 : ℝ := P_sieve * M_g_mod * ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹
    let ModCop2 : ℝ := P_sieve * M_g_mod * ∑ E ∈ E_cop, coeffE E * (q ^ E.natDegree)⁻¹
    have hModFull_eq : ModFull = P_sieve * M_g_mod * ∑ E ∈ ESet, coeffE E * (q ^ E.natDegree)⁻¹ := by
      dsimp only [ModFull, subsetUnsignedMarkM1, P_sieve, ESet, D₀, coeffE]; ring
    have hC1 : |ModCop - ModCop1| ≤
        M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * (16 + 2 / κ) / q ^ (y + 1)) := by
      rw [show ModCop - ModCop1 = (S_ratio - 1) * (P_sieve * M_g_mod *
          ∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹) by rw [hModCop_eq]; dsimp only [ModCop1]; ring,
        abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hS_bd : |∑ E ∈ E_cop, coeffE E * (Nat.card (RayGroup E 0) : ℝ)⁻¹| ≤ M_b * (2 * (3 / κ) ^ k) := by
        calc _ ≤ ∑ E ∈ E_cop, (M_b * fK E) * (Nat.card (RayGroup E 0) : ℝ)⁻¹ :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => by
                rw [abs_mul, abs_of_nonneg (a := (Nat.card (RayGroup E 0) : ℝ)⁻¹)
                  (inv_nonneg.mpr (Nat.cast_nonneg _))]
                exact mul_le_mul_of_nonneg_right (hcoeff_abs E (Finset.mem_filter.mp hE).1)
                  (inv_nonneg.mpr (Nat.cast_nonneg _)))
          _ = M_b * ∑ E ∈ E_cop, fK E * (Nat.card (RayGroup E 0) : ℝ)⁻¹ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ M_b * (2 * (3 / κ) ^ k) := mul_le_mul_of_nonneg_left hsum_fK_phi hMb
      exact (mul_le_mul htrunc_ratio
        (mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    have hC2 : |ModCop1 - ModCop2| ≤
        M_b * M_g_mod * ((2 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * (R : ℝ) / q ^ (y + 1)) := by
      rw [show ModCop1 - ModCop2 = P_sieve * M_g_mod *
          ∑ E ∈ E_cop, coeffE E * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹) by
          dsimp only [ModCop1, ModCop2]; rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring,
        abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hS_bd : |∑ E ∈ E_cop, coeffE E * ((Nat.card (RayGroup E 0) : ℝ)⁻¹ - (q ^ E.natDegree)⁻¹)| ≤
          M_b * (3 / κ) ^ k * (2 * (R : ℝ) / q ^ (y + 1)) := by
        calc _ ≤ ∑ E ∈ E_cop, (M_b * fK E) * ((q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1))) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => by
                have hEn : E ∈ squarefreeRoughDivisors F y n := by
                  obtain ⟨h1, h2, h3, h4⟩ := mem_squarefreeRoughDivisors.mp (Finset.mem_filter.mp hE).1
                  exact mem_squarefreeRoughDivisors.mpr ⟨h1, h2, h3.trans hD_le, h4⟩
                have hr := rayGroup_inv_sub_pow_inv_le hq hκ0 hκ1 hn hEn hR_small
                rw [abs_mul, abs_of_nonneg hr.1]
                exact mul_le_mul (hcoeff_abs E (Finset.mem_filter.mp hE).1) hr.2 hr.1 (by dsimp only [fK]; positivity))
          _ ≤ ∑ E ∈ ESet, (M_b * fK E) * ((q ^ E.natDegree)⁻¹ * (2 * (R : ℝ) / q ^ (y + 1))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by dsimp only [fK]; positivity
          _ = M_b * (∑ E ∈ ESet, fK E * (q ^ E.natDegree)⁻¹) * (2 * (R : ℝ) / q ^ (y + 1)) := by
              rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ M_b * (3 / κ) ^ k * (2 * (R : ℝ) / q ^ (y + 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_fK hMb) (by positivity)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hC3 : |ModCop2 - ModFull| ≤
        M_b * M_g_mod * ((Real.exp (2 * q) / κ) * (3 / κ) ^ k * ((k : ℝ) / κ) / q ^ (y + 1)) := by
      have hsplit_E : (∑ E ∈ ESet, coeffE E * (q ^ E.natDegree)⁻¹) -
          (∑ E ∈ E_cop, coeffE E * (q ^ E.natDegree)⁻¹) =
          ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹ := by
        have hpart := Finset.sum_filter_add_sum_filter_not ESet (fun E => IsCoprime E h)
          (fun E => coeffE E * (q ^ E.natDegree)⁻¹)
        change (∑ E ∈ E_cop, _) + _ = _ at hpart; linarith
      rw [abs_sub_comm, show ModFull - ModCop2 = P_sieve * M_g_mod *
          ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹ by
          rw [hModFull_eq]; dsimp only [ModCop2]; rw [← mul_sub, hsplit_E],
        abs_mul, abs_of_nonneg (mul_nonneg hP_sieve0 hMg_mod0)]
      have hnc := sum_squarefreeRoughDivisors_not_coprime_pow_card_inv_le (F := F) hκ0 hκ1 hC0 hCk hn hD_le hh
      have hS_bd : |∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h), coeffE E * (q ^ E.natDegree)⁻¹| ≤
          M_b * ((k : ℝ) * (3 / κ) ^ k / (κ * q ^ (y + 1))) := by
        calc _ ≤ ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h),
                M_b * (C ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => by
                rw [abs_mul, abs_of_nonneg (a := (q ^ E.natDegree)⁻¹) (inv_nonneg.mpr (pow_nonneg hqpos.le _))]
                have hc : |coeffE E| ≤ M_b * C ^ (AsymmetricRough.factorDegreeType E).card := by
                  dsimp only [coeffE]; rw [abs_mul]
                  have hsq := (mem_squarefreeRoughDivisors.mp (Finset.mem_filter.mp hE).1).2.1
                  have hmob1 : |(moebius F E : ℝ)| = 1 := by
                    unfold moebius; rw [hsq.moebius_eq]; push_cast
                    rw [abs_pow, abs_neg, abs_one, one_pow]
                  rw [hmob1, one_mul]; exact hb _
                exact (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (pow_nonneg hqpos.le _))).trans_eq (by ring))
          _ = M_b * ∑ E ∈ ESet.filter (fun E => ¬ IsCoprime E h),
                C ^ (AsymmetricRough.factorDegreeType E).card * (q ^ E.natDegree)⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ M_b * ((k : ℝ) * (3 / κ) ^ k / (κ * q ^ (y + 1))) := mul_le_mul_of_nonneg_left hnc hMb
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hP_sieve_le hMg_mod0) hS_bd
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have htri1 := abs_sub_le ModCop ModCop1 ModFull
    have htri2 := abs_sub_le ModCop1 ModCop2 ModFull
    have hnn1 : 0 ≤ M_b * M_g_mod * ((2 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * (R : ℝ) / q ^ (y + 1)) := by
      positivity
    have hnn2 : 0 ≤ M_b * M_g_mod * ((3 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * ((k : ℝ) / κ) / q ^ (y + 1)) := by
      positivity
    have hsum_bd :
        M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * (16 + 2 / κ) / q ^ (y + 1)) +
        M_b * M_g_mod * ((2 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * (R : ℝ) / q ^ (y + 1)) +
        M_b * M_g_mod * ((Real.exp (2 * q) / κ) * (3 / κ) ^ k * ((k : ℝ) / κ) / q ^ (y + 1)) ≤
        M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
          ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (y + 1)) := by
      have hfactor : 0 ≤ M_b * M_g_mod * ((Real.exp (2 * q) / κ) * (3 / κ) ^ k / q ^ (y + 1)) := by
        positivity
      have hdiff_eq :
          M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
            ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (y + 1)) -
          (M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * (16 + 2 / κ) / q ^ (y + 1)) +
           M_b * M_g_mod * ((2 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * (R : ℝ) / q ^ (y + 1)) +
           M_b * M_g_mod * ((Real.exp (2 * q) / κ) * (3 / κ) ^ k * ((k : ℝ) / κ) / q ^ (y + 1))) =
          M_b * M_g_mod * ((Real.exp (2 * q) / κ) * (3 / κ) ^ k / q ^ (y + 1)) *
            (2 * (R : ℝ) + 3 * ((k : ℝ) / κ)) := by ring
      have hnn : 0 ≤ 2 * (R : ℝ) + 3 * ((k : ℝ) / κ) := by positivity
      linarith [mul_nonneg hfactor hnn]
    linarith
  -- STEP D: `|ModFull - modelMeasure * M_g_mod|`.
  have hStepD : |ModFull - modelMeasure κ n (subsetUnsignedMarkType n c b) * M_g_mod| ≤
      (Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_b * (3 / κ) ^ k * M_g_mod * ((3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) * ((R : ℝ) * δ₀)) +
      M_b * (k : ℝ) ^ R * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) := by
    dsimp only [ModFull]
    rw [← sub_mul, abs_mul, abs_of_nonneg hMg_mod0, abs_sub_comm]
    have hM1 := abs_modelMeasure_subsetUnsignedMark_sub_M1_le hq hκ0 hκ1 hn hK hk1 hc0 hc1 hMb hC0 hCk hb hdeg_room hδ1
    refine (mul_le_mul_of_nonneg_right hM1 hMg_mod0).trans_eq ?_
    have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
    have hκne : κ ^ k ≠ 0 := (pow_pos hκ0 k).ne'
    have hκ2ne : κ ^ 2 ≠ 0 := (pow_pos hκ0 2).ne'
    dsimp only [R, δ₀, q]
    simp only [one_div]
    rw [div_pow]
    field_simp [h3ne, hκne, hκ2ne]
    ring
  change |Emp - modelMeasure κ n (subsetUnsignedMarkType n c b) * M_g_mod| ≤ _
  have h1 := abs_sub_le Emp EmpRelax (modelMeasure κ n (subsetUnsignedMarkType n c b) * M_g_mod)
  have h2 := abs_sub_le EmpRelax ModCop (modelMeasure κ n (subsetUnsignedMarkType n c b) * M_g_mod)
  have h3 := abs_sub_le ModCop ModFull (modelMeasure κ n (subsetUnsignedMarkType n c b) * M_g_mod)
  change _ ≤ _ at hStepA hStepB hStepC hStepD
  have hcomb : |Emp - modelMeasure κ n (subsetUnsignedMarkType n c b) * M_g_mod| ≤
      |Emp - EmpRelax| + |EmpRelax - ModCop| + |ModCop - ModFull| +
      |ModFull - modelMeasure κ n (subsetUnsignedMarkType n c b) * M_g_mod| := by linarith
  refine hcomb.trans ?_
  have hsum_eq :
      M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) +
      ((6 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
        M_b * (3 / κ) ^ k * M_g_mod * ((36 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / singularSeries F 1) * ((R : ℝ) * δ₀)) +
        (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) *
          ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n)) +
      M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
        ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (y + 1)) +
      ((Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
        M_b * (3 / κ) ^ k * M_g_mod * ((3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) * ((R : ℝ) * δ₀)) +
        M_b * (k : ℝ) ^ R * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1))) =
      (7 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_g_mod * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_b * (3 / κ) ^ k * M_g_mod *
        ((36 * (n : ℝ) * ((y : ℝ) + 1) ^ 2 / singularSeries F 1 + 3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) *
          ((R : ℝ) * δ₀)) +
      (M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (y + 1)) +
        M_b * (k : ℝ) ^ R * M_g_mod * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (y + 1)) +
        M_b * M_g_mod * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
          ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (y + 1))) +
      (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * q ^ D₀ * q ^ D_max * (Real.sqrt q) ^ n / q ^ n) := by
    ring
  refine (add_le_add (add_le_add (add_le_add hStepA hStepB) hStepC) hStepD).trans_eq hsum_eq

set_option maxHeartbeats 1600000 in
/-- **Master Unconditional Subset-Dependent Unsigned Vanishing Theorem (ALL odd `3 ≤ |F|`)**:
Generalizes `Char3UnsignedClosure.vanishesUniformly_unsignedMark_of_bounded` from mass-only
`φ : ℝ → ℝ` to arbitrary subset-dependent degree-multiset weights `b : ℕ → Multiset ℕ → ℝ`
obeying `|b n e| ≤ M_b * C ^ e.card` (`0 ≤ C`, ANY constant `C`, e.g. `C = 1` or `C = 4`!),
for ANY `0 ≤ c < 1/2` and ANY `g` with `|g n m| ≤ C₁ + C₂ * 2 ^ m.card`. -/
theorem vanishesUniformly_subsetUnsignedMark_of_exp_card_bound {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F)
    {c M_b C C₁ C₂ : ℝ} (hc0 : 0 ≤ c) (hc_half : c < 1 / 2)
    (hMb : 0 ≤ M_b) (hC0 : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (b : ℕ → Multiset ℕ → ℝ)
    (hb : ∀ n, 0 < n → ∀ e : Multiset ℕ, |b n e| ≤ M_b * C ^ e.card)
    (g : ℕ → Multiset ℕ → ℝ)
    (hg : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |g n m| ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (subsetUnsignedMarkType n c b) (g n)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_gt1 : 1 < Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 < q := by norm_num; linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hS1pos : 0 < singularSeries F 1 := singularSeries_pos F (by omega) one_ne_zero
  let k : ℕ := max (Nat.ceil C) 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hCk : C ≤ (k : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_left (Nat.ceil C) 1)
  intro ε hε
  let γ : ℝ := 1 / 2 - c
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  let C_lead : ℝ := 14 * Real.exp (2 * q) * M_b * (3 : ℝ) ^ k * (C₁ + 3 * C₂)
  obtain ⟨κ_lead, hκ_lead_pos, hκ_lead⟩ :=
    exists_kappa_inv_pow_nat_mul_four_pow_le (k + 3) (show 0 ≤ C_lead by positivity)
      (show 0 < γ / 16 by positivity) (show 0 < ε / 2 by linarith)
  let κ₀ : ℝ := min (min (1 / 2) (γ / 144)) κ_lead
  have hκ₀ : 0 < κ₀ := lt_min (lt_min (by norm_num) (by positivity)) hκ_lead_pos
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ1 : κ < 1 := by linarith
  have hκ_γ : κ ≤ γ / 144 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_ld : κ ≤ κ_lead := hκle.trans (min_le_right _ _)
  set K : ℕ := Nat.floor (γ / (16 * κ))
  set R : ℕ := Nat.floor (1 / κ)
  have hK8 : 8 ≤ K := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith)
  have h4K6_le : ((4 * K + 6 : ℕ) : ℝ) * κ ≤ (7 / 24 : ℝ) * γ := by
    have hKle : (K : ℝ) ≤ γ / (16 * κ) := Nat.floor_le (by positivity)
    have h1 : 4 * (K : ℝ) * κ ≤ γ / 4 := by
      calc 4 * (K : ℝ) * κ = (K : ℝ) * (4 * κ) := by ring
        _ ≤ (γ / (16 * κ)) * (4 * κ) := mul_le_mul_of_nonneg_right hKle (by positivity)
        _ = γ / 4 := by field_simp [hκ0.ne']; ring
    push_cast; nlinarith
  have hlead_bd : 2 * ((7 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * ((C₁ + 3 * C₂) / κ ^ 2) *
      ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K)) ≤ ε / 2 := by
    have hKeq : K = Nat.floor ((γ / 16) / κ) := by dsimp only [K]; congr 1; ring
    rw [hKeq]
    have h := hκ_lead κ hκ0 hκ_ld
    have hEq : 2 * ((7 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * ((C₁ + 3 * C₂) / κ ^ 2) *
        ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor ((γ / 16) / κ))) =
        C_lead / κ ^ (k + 3) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ Nat.floor ((γ / 16) / κ)) := by
      dsimp only [C_lead]; rw [div_pow, pow_add, pow_succ]
      field_simp [hκ0.ne']; ring
    exact hEq ▸ h
  let M_g : ℝ := C₁ + C₂ * (2 : ℝ) ^ R
  have hMg0 : 0 ≤ M_g := by positivity
  let M_mod_bd : ℝ := (C₁ + 3 * C₂) / κ ^ 2
  have hMmod0 : 0 ≤ M_mod_bd := by positivity
  have hev_n1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hev_δ1 : ∀ᶠ n : ℕ in atTop,
      (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hd := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ q + 2 by positivity) zero_lt_one 2
    filter_upwards [hev_n1, hd] with n hn hdn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
      rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.lt_floor_add_one _
    have hpow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt.le)
    have hn2 : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact (div_le_div₀ (by positivity) hn2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow).trans
      (by rwa [show (q + 2) * (n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ)) =
        (q + 2) * ((n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ))) by ring])
  have hev_S_small : ∀ᶠ n : ℕ in atTop,
      (16 + 2 / κ) / q ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (show 0 ≤ 16 + 2 / κ by positivity) zero_lt_one 0
    filter_upwards [hev_n1, hd] with n hn hdn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
      rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    exact (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hqpos _) hpow).trans
      (by simpa [div_eq_mul_inv] using hdn)
  have hev_R_small : ∀ᶠ n : ℕ in atTop,
      (R : ℝ) / q ^ (roughCutoff κ n + 1) ≤ 1 / 2 := by
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (Nat.cast_nonneg R) (by norm_num : (0 : ℝ) < 1 / 2) 0
    filter_upwards [hev_n1, hd] with n hn hdn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
      rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg R) (Real.rpow_pos_of_pos hqpos _) hpow).trans
      (by simpa [div_eq_mul_inv] using hdn)
  have hev_err2 : ∀ᶠ n : ℕ in atTop,
      M_b * (3 / κ) ^ k * M_mod_bd *
        ((36 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / singularSeries F 1 +
          3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) *
          ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)))) ≤ ε / 12 := by
    let C_b2 : ℝ := M_b * (3 / κ) ^ k * M_mod_bd *
      (36 * 4 / singularSeries F 1 + 3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) * (R : ℝ) * (q + 2)
    have hd := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ C_b2 by positivity)
      (show 0 < ε / 12 by linarith) 5
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_le : (roughCutoff κ n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (roughCutoff κ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (roughCutoff_lt hn).le
      linarith
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
      rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.lt_floor_add_one _
    have hpow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt.le)
    have h1 : 36 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / singularSeries F 1 +
          3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2) ≤
        (36 * 4 / singularSeries F 1 + 3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) * (n : ℝ) ^ 3 := by
      have hsq : ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      have hA : 36 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / singularSeries F 1 ≤
          (36 * 4 / singularSeries F 1) * (n : ℝ) ^ 3 := by
        have hnum : 36 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 36 * 4 * (n : ℝ) ^ 3 := by
          calc 36 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2
              ≤ 36 * (n : ℝ) * (4 * (n : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 36 * 4 * (n : ℝ) ^ 3 := by ring
        exact (div_le_div_of_nonneg_right hnum hS1pos.le).trans_eq (by ring)
      have hB : 3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2) ≤
          (3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) * (n : ℝ) ^ 3 := by
        exact le_mul_of_one_le_right (by positivity) hn3
      calc _ ≤ (36 * 4 / singularSeries F 1) * (n : ℝ) ^ 3 +
              (3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) * (n : ℝ) ^ 3 := add_le_add hA hB
        _ = _ := by ring
    have h2 : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ M_b * (3 / κ) ^ k * M_mod_bd *
            (((36 * 4 / singularSeries F 1 + 3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) * (n : ℝ) ^ 3) *
              ((R : ℝ) * (((q + 2) * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (κ * (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 (mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) h2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow)
            (Nat.cast_nonneg R)) (by positivity) (by positivity)) (by positivity)
      _ = C_b2 * ((n : ℝ) ^ 5 / (Real.sqrt q) ^ (κ * (n : ℝ))) := by dsimp only [C_b2]; ring
      _ ≤ ε / 12 := hdn
  have hev_err3 : ∀ᶠ n : ℕ in atTop,
      M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
      M_b * (k : ℝ) ^ R * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
      M_b * M_mod_bd * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
        ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (roughCutoff κ n + 1)) ≤ ε / 12 := by
    let C_b3 : ℝ :=
      M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1 +
      M_b * (k : ℝ) ^ R * M_mod_bd * (2 : ℝ) ^ R +
      M_b * M_mod_bd * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ))
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
      (show 0 ≤ C_b3 by positivity) (show 0 < ε / 12 by linarith) 3
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
      rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.lt_floor_add_one _
    have hpow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt.le)
    have h1 : M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) /
          (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) ≤
        (M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * 2 / singularSeries F 1) *
          ((n : ℝ) ^ 3 / q ^ (κ * (n : ℝ))) :=
      (div_le_div_of_nonneg_left (by positivity)
        (mul_pos hS1pos (Real.rpow_pos_of_pos hqpos _))
        (mul_le_mul_of_nonneg_left hpow hS1pos.le)).trans_eq (by ring)
    have h2 : M_b * (k : ℝ) ^ R * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) ≤
        (M_b * (k : ℝ) ^ R * M_mod_bd * (2 : ℝ) ^ R) * ((n : ℝ) ^ 3 / q ^ (κ * (n : ℝ))) := by
      have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      have hmul : (2 : ℝ) ^ R * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ R * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hn23 (by positivity)
      exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hmul
        (Real.rpow_pos_of_pos hqpos _) hpow) (by positivity)).trans_eq (by ring)
    have h3 : M_b * M_mod_bd * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
          ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (roughCutoff κ n + 1)) ≤
        (M_b * M_mod_bd * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
          ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ))) * ((n : ℝ) ^ 3 / q ^ (κ * (n : ℝ))) := by
      have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      have hnum : (4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) ≤
          (4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k * ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) * (n : ℝ) ^ 3 :=
        le_mul_of_one_le_right (by positivity) hn3
      exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum
        (Real.rpow_pos_of_pos hqpos _) hpow) (by positivity)).trans_eq (by ring)
    have hsum :
        M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_b * (k : ℝ) ^ R * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_b * M_mod_bd * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
          ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (roughCutoff κ n + 1)) ≤
        C_b3 * ((n : ℝ) ^ 3 / q ^ (κ * (n : ℝ))) := by
      refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
      dsimp only [C_b3]; ring
    exact hsum.trans hdn
  have hev_err4 : ∀ᶠ n : ℕ in atTop,
      (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
          q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) *
          (Real.sqrt q) ^ n / q ^ n) ≤ ε / 12 := by
    let C_b4 : ℝ := (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) * (2 : ℝ) ^ R * (1 + q) ^ R
    have hd := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) (show (0 : ℝ) < γ / 2 by linarith)
      (show 0 ≤ C_b4 by positivity) (show 0 < ε / 12 by linarith) (2 + 2 * R)
    filter_upwards [hev_n1, hd] with n hn hdn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1n : (n + 1 : ℝ) ^ R ≤ (2 : ℝ) ^ R * (n : ℝ) ^ R := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) R
    have hqn : ((n : ℝ) + q) ^ R ≤ (1 + q) ^ R * (n : ℝ) ^ R := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) R
    have hdeg_sum : ((Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n : ℕ) : ℝ) ≤
        (1 / 2 - γ / 2) * (n : ℝ) := by
      have hD0 : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
      have hy : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by
        rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.floor_le (by positivity)
      push_cast
      have : ((4 * K + 6 : ℕ) : ℝ) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
        calc _ ≤ ((4 * K + 6 : ℕ) : ℝ) * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_left hy (by positivity)
          _ = (((4 * K + 6 : ℕ) : ℝ) * κ) * (n : ℝ) := by ring
          _ ≤ ((7 / 24 : ℝ) * γ) * (n : ℝ) := mul_le_mul_of_nonneg_right h4K6_le (by positivity)
      have hc_eq : c = 1 / 2 - γ := by dsimp only [γ]; ring
      have hD0' : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ (1 / 2 - γ) * (n : ℝ) := by
        calc (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := hD0
          _ = (1 / 2 - γ) * (n : ℝ) := by rw [hc_eq]
      have h4K : (4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this
      have h724 : (7 / 24 : ℝ) * γ * (n : ℝ) ≤ (γ / 2) * (n : ℝ) := by nlinarith
      linarith
    have hqpow_le : q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n ≤
        (q ^ ((γ / 2) * (n : ℝ)))⁻¹ := by
      rw [← pow_add, show (Real.sqrt q) ^ n = q ^ ((n : ℝ) / 2) by
        rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hqpos.le]; congr 1; ring]
      rw [← Real.rpow_natCast q (Nat.floor _ + _), ← Real.rpow_add hqpos,
        ← Real.rpow_natCast q n, ← Real.rpow_sub hqpos, ← Real.rpow_neg hqpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc _ ≤ (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) *
            ((n : ℝ) ^ 2 * ((2 : ℝ) ^ R * (n : ℝ) ^ R) * ((1 + q) ^ R * (n : ℝ) ^ R) *
              (q ^ ((γ / 2) * (n : ℝ)))⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hrew : (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
                q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n =
              (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
                (q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n) := by
            ring
          rw [hrew]
          exact mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left h1n (by positivity)) hqn (by positivity) (by positivity))
            hqpow_le (by positivity) (by positivity)
      _ = C_b4 * ((n : ℝ) ^ (2 + 2 * R) / q ^ ((γ / 2) * (n : ℝ))) := by
          dsimp only [C_b4]; rw [pow_add, show (2 * R) = R + R by omega, pow_add, div_eq_mul_inv]; ring
      _ ≤ ε / 12 := hdn
  filter_upwards [hev_n1, hev_δ1, hev_S_small, hev_R_small, hev_err2, hev_err3, hev_err4]
    with n hn hδ1 hSsm hRsm he2 he3 he4 slope h hh
  have hdeg_room : Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n ≤ n := by
    have hD0 : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hy : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by
      rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.floor_le (by positivity)
    have hRle : ((Nat.floor (c * (n : ℝ)) + (4 * K + 6) * roughCutoff κ n : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have : ((4 * K + 6 : ℕ) : ℝ) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hy (by positivity)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4K6_le (by positivity))
      have hc_eq : c = 1 / 2 - γ := by dsimp only [γ]; ring
      have hD0' : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ (1 / 2 - γ) * (n : ℝ) := by
        calc (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := hD0
          _ = (1 / 2 - γ) * (n : ℝ) := by rw [hc_eq]
      have h4K : (4 * (K : ℝ) + 6) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ * (n : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this
      have h724 : (7 / 24 : ℝ) * γ * (n : ℝ) ≤ (γ / 2) * (n : ℝ) := by nlinarith
      linarith
    exact_mod_cast hRle
  let gPos : Multiset ℕ → ℝ := fun m => max (g n m) 0
  let gNeg : Multiset ℕ → ℝ := fun m => max (-g n m) 0
  have hgsplit : ∀ m, g n m = gPos m - gNeg m := fun m => by
    dsimp only [gPos, gNeg]
    rcases le_total 0 (g n m) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith), zero_sub, neg_neg]
  have hgp_le : ∀ m ∈ roughPartitions n (roughCutoff κ n), gPos m.parts ≤ M_g := fun m hm => by
    refine max_le ?_ hMg0
    have hcard : m.parts.card ≤ R := by
      have hmul : m.parts.card * (roughCutoff κ n + 1) ≤ n := by
        have h1 : m.parts.card * (roughCutoff κ n + 1) = (m.parts.map fun _ => roughCutoff κ n + 1).sum := by simp
        have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, roughCutoff κ n + 1 ≤ d) →
            (s.map fun _ => roughCutoff κ n + 1).sum ≤ s.sum := fun s => by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            intro h'; rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
              (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
        exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
      have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
        rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.lt_floor_add_one _
      have hmulR : (m.parts.card : ℝ) * ((roughCutoff κ n : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact (Nat.le_floor_iff (div_nonneg zero_le_one hκ0.le)).mpr (by
        rw [le_div_iff₀ hκ0]
        have hstep := mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) m.parts.card)
        exact le_of_mul_le_mul_right (by linarith only [hmulR, hstep] :
          (m.parts.card : ℝ) * κ * (n : ℝ) ≤ 1 * (n : ℝ)) hnR)
    exact ((le_abs_self _).trans (hg n hn m.parts m.parts_sum (fun _ hd => m.parts_pos hd))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hcard) hC₂))
  have hgn_le : ∀ m ∈ roughPartitions n (roughCutoff κ n), gNeg m.parts ≤ M_g := fun m hm => by
    refine max_le ?_ hMg0
    have hcard : m.parts.card ≤ R := by
      have hmul : m.parts.card * (roughCutoff κ n + 1) ≤ n := by
        have h1 : m.parts.card * (roughCutoff κ n + 1) = (m.parts.map fun _ => roughCutoff κ n + 1).sum := by simp
        have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, roughCutoff κ n + 1 ≤ d) →
            (s.map fun _ => roughCutoff κ n + 1).sum ≤ s.sum := fun s => by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            intro h'; rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
              (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
        exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
      have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
        rw [roughCutoff_eq_floor hκ1 hn]; exact Nat.lt_floor_add_one _
      have hmulR : (m.parts.card : ℝ) * ((roughCutoff κ n : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact (Nat.le_floor_iff (div_nonneg zero_le_one hκ0.le)).mpr (by
        rw [le_div_iff₀ hκ0]
        have hstep := mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) m.parts.card)
        exact le_of_mul_le_mul_right (by linarith only [hmulR, hstep] :
          (m.parts.card : ℝ) * κ * (n : ℝ) ≤ 1 * (n : ℝ)) hnR)
    exact ((neg_le_abs _).trans (hg n hn m.parts m.parts_sum (fun _ hd => m.parts_pos hd))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hcard) hC₂))
  have hmod_le : ∀ {φ : Multiset ℕ → ℝ}, (∀ m, 0 ≤ φ m) →
      (∀ m ∈ roughPartitions n (roughCutoff κ n), φ m.parts ≤ C₁ + C₂ * (2 : ℝ) ^ m.parts.card) →
      modelMeasure κ n φ ≤ M_mod_bd := fun {φ} _ hφ => by
    have hM1 := modelMeasure_one_le hκ0 hκ1 hn
    have hM2 := modelMeasure_two_pow_le hκ0 hκ1 hn
    have h1κ : 1 / κ ≤ 1 / κ ^ 2 := by
      rw [div_le_div_iff₀ hκ0 (pow_pos hκ0 2)]; nlinarith only [hκ0, hκ1]
    have h2κ : 2 / κ + 1 / κ ^ 2 ≤ 3 / κ ^ 2 := by
      have ha : 2 / κ = 2 * (1 / κ) := by ring
      have hb' : 3 / κ ^ 2 = 2 * (1 / κ ^ 2) + 1 / κ ^ 2 := by ring
      linarith only [h1κ, ha, hb']
    calc modelMeasure κ n φ
        ≤ modelMeasure κ n (fun m => C₁ + C₂ * (2 : ℝ) ^ m.card) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hφ m hm)
            (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts))
      _ = C₁ * modelMeasure κ n (fun _ => 1) + C₂ * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) := by
          unfold modelMeasure; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C₁ * (1 / κ ^ 2) + C₂ * (3 / κ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hM1.trans h1κ) hC₁)
            (mul_le_mul_of_nonneg_left (hM2.trans h2κ) hC₂)
      _ = M_mod_bd := by dsimp only [M_mod_bd]; ring
  have hgp_mod : modelMeasure κ n gPos ≤ M_mod_bd := hmod_le (fun _ => le_max_right _ _) fun m _ =>
    max_le ((le_abs_self _).trans (hg n hn m.parts m.parts_sum (fun _ hd => m.parts_pos hd))) (by positivity)
  have hgn_mod : modelMeasure κ n gNeg ≤ M_mod_bd := hmod_le (fun _ => le_max_right _ _) fun m _ =>
    max_le ((neg_le_abs _).trans (hg n hn m.parts m.parts_sum (fun _ hd => m.parts_pos hd))) (by positivity)
  have hbd_pos := abs_directedRoughDiscrepancy_subsetUnsignedMark_nonneg_le hq hκ0 hκ1 hn hK8 hk1 hh
    hc0 (by linarith) hMb hC0 hCk (hb n hn) (g := gPos) (fun _ => le_max_right _ _) hMg0 hgp_le hdeg_room hδ1 hSsm hRsm
  have hbd_neg := abs_directedRoughDiscrepancy_subsetUnsignedMark_nonneg_le hq hκ0 hκ1 hn hK8 hk1 hh
    hc0 (by linarith) hMb hC0 hCk (hb n hn) (g := gNeg) (fun _ => le_max_right _ _) hMg0 hgn_le hdeg_room hδ1 hSsm hRsm
  have hmono_bd : ∀ {M : ℝ}, 0 ≤ M → M ≤ M_mod_bd →
      (7 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      M_b * (3 / κ) ^ k * M *
        ((36 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / singularSeries F 1 +
          3 * (1 + C) ^ R * κ ^ k / (3 ^ k * κ ^ 2)) *
          ((R : ℝ) * ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)))) +
      (M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_b * (k : ℝ) ^ R * M * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_b * M * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
          ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (roughCutoff κ n + 1))) +
      (8 * M_b * (k : ℝ) ^ R * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R *
          q ^ Nat.floor (c * (n : ℝ)) * q ^ ((4 * K + 6) * roughCutoff κ n) * (Real.sqrt q) ^ n / q ^ n) ≤
      (7 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_mod_bd * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) +
      ε / 12 + ε / 12 + ε / 12 := fun {M} _ hMle => by
    have t1 : (7 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) ≤
        (7 * Real.exp (2 * q) / κ) * M_b * (3 / κ) ^ k * M_mod_bd * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)
    have t2 : M_b * (3 / κ) ^ k * M * _ ≤ ε / 12 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)).trans he2
    have t3 : M_b * (k : ℝ) ^ R * M_g * (2 : ℝ) ^ R * (2 * (n : ℝ) ^ 3) /
          (singularSeries F 1 * q ^ (roughCutoff κ n + 1)) +
        M_b * (k : ℝ) ^ R * M * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) +
        M_b * M * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
          ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (roughCutoff κ n + 1)) ≤ ε / 12 := by
      have ha : M_b * (k : ℝ) ^ R * M * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) ≤
          M_b * (k : ℝ) ^ R * M_mod_bd * ((2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)
      have hb' : M_b * M * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
            ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (roughCutoff κ n + 1)) ≤
          M_b * M_mod_bd * ((4 * Real.exp (2 * q) / κ) * (3 / κ) ^ k *
            ((16 + 2 / κ) + (R : ℝ) + (k : ℝ) / κ) / q ^ (roughCutoff κ n + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle hMb) (by positivity)
      linarith only [he3, ha, hb']
    linarith only [t1, t2, t3, he4]
  have hgp_nn : 0 ≤ modelMeasure κ n gPos := Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)) (le_max_right _ _)
  have hgn_nn : 0 ≤ modelMeasure κ n gNeg := Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)) (le_max_right _ _)
  have hsplitD : directedRoughDiscrepancy F κ n slope h (subsetUnsignedMarkType n c b) (g n) =
      directedRoughDiscrepancy F κ n slope h (subsetUnsignedMarkType n c b) gPos -
      directedRoughDiscrepancy F κ n slope h (subsetUnsignedMarkType n c b) gNeg := by
    unfold directedRoughDiscrepancy empiricalPairMeasure AsymmetricRough.pairSum modelMeasure
    have h1 : (∑ A : M F n, if A.1 ∈ Rough F n (roughCutoff κ n) ∧
            affine F slope h A.1 ∈ Rough F n (roughCutoff κ n) ∧
            Squarefree (A.1 * affine F slope h A.1)
          then subsetUnsignedMarkType n c b (AsymmetricRough.factorDegreeType A.1) *
            g n (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) =
        (∑ A : M F n, if A.1 ∈ Rough F n (roughCutoff κ n) ∧
            affine F slope h A.1 ∈ Rough F n (roughCutoff κ n) ∧
            Squarefree (A.1 * affine F slope h A.1)
          then subsetUnsignedMarkType n c b (AsymmetricRough.factorDegreeType A.1) *
            gPos (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) -
        (∑ A : M F n, if A.1 ∈ Rough F n (roughCutoff κ n) ∧
            affine F slope h A.1 ∈ Rough F n (roughCutoff κ n) ∧
            Squarefree (A.1 * affine F slope h A.1)
          then subsetUnsignedMarkType n c b (AsymmetricRough.factorDegreeType A.1) *
            gNeg (AsymmetricRough.factorDegreeType (affine F slope h A.1)) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hA : A.1 ∈ Rough F n (roughCutoff κ n) ∧
          affine F slope h A.1 ∈ Rough F n (roughCutoff κ n) ∧
          Squarefree (A.1 * affine F slope h A.1)
      · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_left hA, hgsplit]; ring
      · rw [ite_eq_right hA, ite_eq_right hA, ite_eq_right hA]; ring
    have h2 : (∑ m ∈ roughPartitions n (roughCutoff κ n), lambdaWeight n m * g n m.parts) =
        (∑ m ∈ roughPartitions n (roughCutoff κ n), lambdaWeight n m * gPos m.parts) -
        (∑ m ∈ roughPartitions n (roughCutoff κ n), lambdaWeight n m * gNeg m.parts) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [hgsplit]; ring
    rw [h1, h2]; ring
  rw [hsplitD]
  have hp := hbd_pos.trans (hmono_bd hgp_nn hgp_mod)
  have hn' := hbd_neg.trans (hmono_bd hgn_nn hgn_mod)
  have htri := abs_sub (directedRoughDiscrepancy F κ n slope h (subsetUnsignedMarkType n c b) gPos)
    (directedRoughDiscrepancy F κ n slope h (subsetUnsignedMarkType n c b) gNeg)
  linarith only [hp, hn', htri, hlead_bd]

/-- Uniformly bounded specialization (`C = 1`): `|b n e| ≤ M_b` for every subset `e`. -/
theorem vanishesUniformly_subsetUnsignedMark_of_bounded {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F)
    {c M_b C₁ C₂ : ℝ} (hc0 : 0 ≤ c) (hc_half : c < 1 / 2)
    (hMb : 0 ≤ M_b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (b : ℕ → Multiset ℕ → ℝ)
    (hb : ∀ n, 0 < n → ∀ e : Multiset ℕ, |b n e| ≤ M_b)
    (g : ℕ → Multiset ℕ → ℝ)
    (hg : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |g n m| ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (subsetUnsignedMarkType n c b) (g n)) :=
  vanishesUniformly_subsetUnsignedMark_of_exp_card_bound hq hc0 hc_half hMb zero_le_one hC₁ hC₂ b
    (fun n hn e => by simpa only [one_pow, mul_one] using hb n hn e) g hg

/-! ### Instantiation on Proposition 4.4 / 4.2 Stratified Square `U_{min ≥ d_Y, [l, e]} * P(Y \ U)²` -/

/-- Exact subset-dependent unsigned product appearing on the `Y`-side of Propositions 4.2 & 4.4:
`∑_{U ⊆ α, min U > dY·n, mass U ∈ [l, e]} φ(mass U) * (∑_{D ⊆ α \ U, deg D ≤ r} μ(D) * λ(n, D))²`. -/
def stratifiedSquareType (n r : ℕ) (dY l e : ℝ) (φ : ℝ → ℝ) (lam : ℕ → Multiset ℕ → ℝ)
    (m : Multiset ℕ) : ℝ :=
  ∑ u : Finset ↥(partLabels m),
    if (∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
        l ≤ mass (partWeight n m) u ∧ mass (partWeight n m) u ≤ e
    then φ (mass (partWeight n m) u) *
      (∑ d : Finset ↥(partLabels m),
        if Disjoint d u ∧ (∑ x ∈ d, x.1.1) ≤ r
        then mobiusSign d * lam n (d.val.map fun x => x.1.1) else 0) ^ 2
    else 0

/-- Exact re-indexed divisor-multiset coefficient of `stratifiedSquareType`:
collecting all triples `(u, d₁, d₂)` with `u ∪ d₁ ∪ d₂ = s` and `u` disjoint from `d₁, d₂`. -/
def stratifiedSquareWeight (n r : ℕ) (dY l e : ℝ) (φ : ℝ → ℝ) (lam : ℕ → Multiset ℕ → ℝ)
    (E : Multiset ℕ) : ℝ :=
  (-1 : ℝ) ^ E.card *
    ∑ u : Finset ↥(partLabels E),
      if (∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
          l ≤ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ e
      then φ (((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ)) *
        ∑ d₁ : Finset ↥(partLabels E), ∑ d₂ : Finset ↥(partLabels E),
          if Disjoint d₁ u ∧ Disjoint d₂ u ∧ d₁ ∪ d₂ = uᶜ ∧
              (∑ x ∈ d₁, x.1.1) ≤ r ∧ (∑ x ∈ d₂, x.1.1) ≤ r
          then mobiusSign d₁ * mobiusSign d₂ *
            lam n (d₁.val.map fun x => x.1.1) * lam n (d₂.val.map fun x => x.1.1)
          else 0
      else 0

/-- Exact `4^{|E|}` coefficient bound on `stratifiedSquareWeight` (each element of `E` sits in
exactly one of `u`, `d₁ \ d₂`, `d₂ \ d₁`, or `d₁ ∩ d₂` — completely independent of `κ`!). -/
theorem abs_stratifiedSquareWeight_le {n r : ℕ} {dY l e M_φ M_lam : ℝ}
    (hMφ : 0 ≤ M_φ) (hMlam : 0 ≤ M_lam)
    {φ : ℝ → ℝ} (hφ : ∀ t, |φ t| ≤ M_φ)
    {lam : ℕ → Multiset ℕ → ℝ} (hlam : ∀ t : Multiset ℕ, |lam n t| ≤ M_lam)
    (E : Multiset ℕ) :
    |stratifiedSquareWeight n r dY l e φ lam E| ≤ (M_φ * M_lam ^ 2) * (4 : ℝ) ^ E.card := by
  unfold stratifiedSquareWeight
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hinner : ∀ u : Finset ↥(partLabels E),
      |∑ d₁ : Finset ↥(partLabels E), ∑ d₂ : Finset ↥(partLabels E),
        if Disjoint d₁ u ∧ Disjoint d₂ u ∧ d₁ ∪ d₂ = uᶜ ∧
            (∑ x ∈ d₁, x.1.1) ≤ r ∧ (∑ x ∈ d₂, x.1.1) ≤ r
        then mobiusSign d₁ * mobiusSign d₂ *
          lam n (d₁.val.map fun x => x.1.1) * lam n (d₂.val.map fun x => x.1.1)
        else 0| ≤ M_lam ^ 2 * (3 : ℝ) ^ uᶜ.card := fun u => by
    have hcard_pairs :
        ((Finset.univ : Finset (Finset ↥(partLabels E) × Finset ↥(partLabels E))).filter
          fun p => p.1 ∪ p.2 = uᶜ).card = 3 ^ uᶜ.card := by
      have hEquiv : {p : Finset ↥(partLabels E) × Finset ↥(partLabels E) // p.1 ∪ p.2 = uᶜ} ≃
          (↥uᶜ → Fin 3) := {
        toFun := fun ⟨⟨d₁, d₂⟩, _⟩ x =>
          if x.1 ∈ d₁ then (if x.1 ∈ d₂ then 2 else 0) else 1
        invFun := fun g =>
          ⟨(uᶜ.filter fun x => ∃ h : x ∈ uᶜ, g ⟨x, h⟩ = 0 ∨ g ⟨x, h⟩ = 2,
            uᶜ.filter fun x => ∃ h : x ∈ uᶜ, g ⟨x, h⟩ = 1 ∨ g ⟨x, h⟩ = 2), by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx
              match hval : g ⟨x, hx⟩ with
              | 0 => exact Or.inl ⟨hx, hx, Or.inl hval⟩
              | 1 => exact Or.inr ⟨hx, hx, Or.inl hval⟩
              | 2 => exact Or.inl ⟨hx, hx, Or.inr hval⟩⟩
        left_inv := fun ⟨⟨d₁, d₂⟩, hEq⟩ => by
          apply Subtype.ext; apply Prod.ext
          · ext x; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hx, hx', h0 | h2⟩
              · by_cases h1 : x ∈ d₁
                · exact h1
                · simp [h1] at h0
              · by_cases h1 : x ∈ d₁
                · exact h1
                · simp [h1] at h2
            · intro h1
              have hxu : x ∈ uᶜ := hEq ▸ Finset.mem_union_left _ h1
              refine ⟨hxu, hxu, ?_⟩
              by_cases h2 : x ∈ d₂ <;> simp [h1, h2]
          · ext x; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hx, hx', h1 | h2⟩
              · by_cases h1' : x ∈ d₁
                · by_cases h2' : x ∈ d₂ <;> simp [h1', h2'] at h1
                · have : x ∈ d₁ ∪ d₂ := hEq.symm ▸ hx
                  exact (Finset.mem_union.mp this).resolve_left h1'
              · by_cases h1' : x ∈ d₁
                · by_cases h2' : x ∈ d₂
                  · exact h2'
                  · simp [h1', h2'] at h2
                · simp [h1'] at h2
            · intro h2
              have hxu : x ∈ uᶜ := hEq ▸ Finset.mem_union_right _ h2
              refine ⟨hxu, hxu, ?_⟩
              by_cases h1 : x ∈ d₁ <;> simp [h1, h2]
        right_inv := fun g => by
          funext ⟨x, hx⟩
          have hv : g ⟨x, hx⟩ = 0 ∨ g ⟨x, hx⟩ = 1 ∨ g ⟨x, hx⟩ = 2 := by
            have := (g ⟨x, hx⟩).isLt; omega
          rcases hv with h0 | h1 | h2
          · simp [Finset.mem_filter, hx, Finset.mem_compl.mp hx, h0]
          · simp [Finset.mem_filter, hx, Finset.mem_compl.mp hx, h1]
          · simp [Finset.mem_filter, hx, Finset.mem_compl.mp hx, h2] }
      have := Fintype.card_congr hEquiv
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at this
      simpa [Fintype.card_subtype] using this
    rw [← Finset.sum_product']
    calc |∑ p : Finset ↥(partLabels E) × Finset ↥(partLabels E), _|
        ≤ ∑ p ∈ (Finset.univ : Finset (Finset ↥(partLabels E) × Finset ↥(partLabels E))).filter
            (fun p => p.1 ∪ p.2 = uᶜ), M_lam ^ 2 := by
          rw [Finset.sum_filter]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          by_cases hU : p.1 ∪ p.2 = uᶜ
          · rw [ite_eq_left hU]; split_ifs
            · rw [abs_mul, abs_mul, abs_mul, mobiusSign, mobiusSign,
                abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul]
              exact (mul_le_mul (hlam _) (hlam _) (abs_nonneg _) hMlam).trans_eq (sq M_lam).symm
            · rw [abs_zero]; positivity
          · rw [ite_eq_right hU, ite_eq_right (fun h => hU h.2.2.1), abs_zero]
      _ = ((Finset.univ.filter fun p : Finset ↥(partLabels E) × Finset ↥(partLabels E) =>
            p.1 ∪ p.2 = uᶜ).card : ℝ) * M_lam ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = M_lam ^ 2 * (3 : ℝ) ^ uᶜ.card := by rw [hcard_pairs, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  calc |∑ u : Finset ↥(partLabels E), _|
      ≤ ∑ u : Finset ↥(partLabels E), M_φ * (M_lam ^ 2 * (3 : ℝ) ^ uᶜ.card) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        split_ifs
        · rw [abs_mul]
          exact mul_le_mul (hφ _) (hinner u) (abs_nonneg _) hMφ
        · rw [abs_zero]; positivity
    _ = (M_φ * M_lam ^ 2) * ∑ u : Finset ↥(partLabels E), (3 : ℝ) ^ uᶜ.card := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (M_φ * M_lam ^ 2) * ∑ v ∈ (Finset.univ : Finset ↥(partLabels E)).powerset, (3 : ℝ) ^ v.card := by
        congr 1
        refine Finset.sum_nbij' (fun u => uᶜ) (fun v => vᶜ)
          (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
          (fun _ _ => Finset.mem_univ _)
          (fun u _ => compl_compl u) (fun v _ => compl_compl v) (fun _ _ => rfl)
    _ = (M_φ * M_lam ^ 2) * (3 + 1) ^ (Finset.univ : Finset ↥(partLabels E)).card := by
        congr 1
        rw [Finset.sum_powerset_apply_card, add_pow]
        refine Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; simp [mul_comm]
    _ = (M_φ * M_lam ^ 2) * (4 : ℝ) ^ E.card := by
        rw [Finset.card_univ, Fintype.card_coe, card_partLabels]; norm_num

/-- **Exact Subset-Dependent Divisor Representation of `stratifiedSquareType`**:
Whenever `e + 2 * (r / n) ≤ c`, `stratifiedSquareType n r dY l e φ lam` equals
`subsetUnsignedMarkType n c (stratifiedSquareWeight n r dY l e φ lam)` on every multiset `m`! -/
theorem stratifiedSquareType_eq_subsetUnsignedMarkType {n r : ℕ} (hn : 0 < n)
    {dY l e c : ℝ} (hdeg : e + 2 * ((r : ℝ) / (n : ℝ)) ≤ c)
    (φ : ℝ → ℝ) (lam : ℕ → Multiset ℕ → ℝ) (m : Multiset ℕ) :
    stratifiedSquareType n r dY l e φ lam m =
      subsetUnsignedMarkType n c (fun k => stratifiedSquareWeight k r dY l e φ lam) m := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmass_eq : ∀ s : Finset ↥(partLabels m),
      mass (partWeight n m) s = ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) := fun s => by
    unfold mass partWeight; rw [Nat.cast_sum, Finset.sum_div]
  have hLHS_exp :
      stratifiedSquareType n r dY l e φ lam m =
      ∑ u : Finset ↥(partLabels m), ∑ d₁ : Finset ↥(partLabels m), ∑ d₂ : Finset ↥(partLabels m),
        if (∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
            l ≤ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ e ∧
            Disjoint d₁ u ∧ Disjoint d₂ u ∧ (∑ x ∈ d₁, x.1.1) ≤ r ∧ (∑ x ∈ d₂, x.1.1) ≤ r
        then φ (((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ)) *
          (mobiusSign d₁ * mobiusSign d₂ *
            lam n (d₁.val.map fun x => x.1.1) * lam n (d₂.val.map fun x => x.1.1))
        else 0 := by
    unfold stratifiedSquareType
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hmass_eq u]
    by_cases hu : (∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
        l ≤ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ e
    · rw [ite_eq_left hu, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : Disjoint d₁ u ∧ (∑ x ∈ d₁, x.1.1) ≤ r
      · by_cases h2 : Disjoint d₂ u ∧ (∑ x ∈ d₂, x.1.1) ≤ r
        · rw [ite_eq_left h1, ite_eq_left h2,
            ite_eq_left ⟨hu.1, hu.2.1, hu.2.2, h1.1, h2.1, h1.2, h2.2⟩]; ring
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, mul_zero,
            ite_eq_right (fun h => h2 ⟨h.2.2.2.2.1, h.2.2.2.2.2.2⟩)]
      · rw [ite_eq_right h1, zero_mul, mul_zero,
          ite_eq_right (fun h => h1 ⟨h.2.2.2.1, h.2.2.2.2.2.1⟩)]
    · rw [ite_eq_right hu]; symm
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        ite_eq_right fun h => hu ⟨h.1, h.2.1, h.2.2.1⟩
  -- Fiberwise group triples `(u, d₁, d₂)` by their union `s = u ∪ (d₁ ∪ d₂)`.
  let T := (Finset.univ : Finset (Finset ↥(partLabels m) ×
    Finset ↥(partLabels m) × Finset ↥(partLabels m))).filter fun t =>
    (∀ x ∈ t.1, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
    l ≤ ((∑ x ∈ t.1, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧ ((∑ x ∈ t.1, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ e ∧
    Disjoint t.2.1 t.1 ∧ Disjoint t.2.2 t.1 ∧
    (∑ x ∈ t.2.1, x.1.1) ≤ r ∧ (∑ x ∈ t.2.2, x.1.1) ≤ r
  let wt (t : Finset ↥(partLabels m) × Finset ↥(partLabels m) × Finset ↥(partLabels m)) : ℝ :=
    φ (((∑ x ∈ t.1, x.1.1 : ℕ) : ℝ) / (n : ℝ)) *
      (mobiusSign t.2.1 * mobiusSign t.2.2 *
        lam n (t.2.1.val.map fun x => x.1.1) * lam n (t.2.2.val.map fun x => x.1.1))
  have hLHS_T : stratifiedSquareType n r dY l e φ lam m = ∑ t ∈ T, wt t := by
    rw [hLHS_exp, Finset.sum_filter]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hLHS_T, ← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.univ)
    (g := fun t => t.1 ∪ (t.2.1 ∪ t.2.2)) (fun _ _ => Finset.mem_univ _)]
  unfold subsetUnsignedMarkType
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsc : mass (partWeight n m) s ≤ c
  · rw [ite_eq_left hsc]
    set E := s.val.map fun x => x.1.1
    have hmob_cancel : mobiusSign s * (-1 : ℝ) ^ E.card = 1 := by
      unfold mobiusSign
      have hcard : E.card = s.card := by dsimp only [E]; rw [Multiset.card_map]; rfl
      rw [hcard, ← mul_pow]; norm_num
    unfold stratifiedSquareWeight
    rw [← mul_assoc, hmob_cancel, one_mul]
    -- Degree-preserving bijection between `↥s` and `↥(partLabels E)`.
    have hcard_eq : ∀ d : ℕ, (s.filter fun x => x.1.1 = d).card = E.count d := fun d => by
      dsimp only [E]; rw [Multiset.count_map]
      change (s.filter fun x => x.1.1 = d).val.card = _
      rw [Finset.filter_val]; congr 1
      exact Multiset.filter_congr fun _ _ => eq_comm
    let eFib (d : ℕ) : {x : ↥s // x.1.1.1 = d} ≃ {y : ↥(partLabels E) // y.1.1 = d} :=
      Fintype.equivOfCardEq (by
        have h1 : Fintype.card {x : ↥s // x.1.1.1 = d} = (s.filter fun x => x.1.1 = d).card := by
          rw [Fintype.card_subtype]
          refine Finset.card_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
        have h2 : Fintype.card {y : ↥(partLabels E) // y.1.1 = d} = E.count d := by
          rw [Fintype.card_subtype]
          rw [← card_partLabels_degree_eq_count E d]
          refine Finset.card_bij (fun y _ => y.1)
            (fun y hx => Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
        rw [h1, h2, hcard_eq d])
    let eS : ↥s ≃ ↥(partLabels E) :=
      ({ toFun := fun x => ⟨x.1.1.1, ⟨x, rfl⟩⟩
         invFun := fun z => z.2.1
         left_inv := fun _ => rfl
         right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl } : ↥s ≃ Σ d : ℕ, {x : ↥s // x.1.1.1 = d}).trans
      ((Equiv.sigmaCongrRight eFib).trans
      { toFun := fun z => z.2.1
        invFun := fun y => ⟨y.1.1, ⟨y, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl
        right_inv := fun _ => rfl })
    have heS_deg : ∀ x : ↥s, (eS x).1.1 = x.1.1.1 := fun x => (eFib x.1.1.1 ⟨x, rfl⟩).2
    let lift (A : Finset ↥(partLabels E)) : Finset ↥(partLabels m) :=
      A.map ⟨fun y => (eS.symm y).1, fun a b h => eS.symm.injective (Subtype.ext h)⟩
    let drop (B : Finset ↥(partLabels m)) : Finset ↥(partLabels E) :=
      (s.attach.filter fun x => x.1 ∈ B).map eS.toEmbedding
    have hlift_sub : ∀ A, lift A ⊆ s := fun A x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact (eS.symm y).2
    have hdrop_lift : ∀ A, drop (lift A) = A := fun A => by
      ext y
      simp only [drop, lift, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨z, hz, hzx⟩, hxy⟩
        have hz' : z = eS x := by
          have : eS.symm z = x := Subtype.ext hzx
          exact ((Equiv.eq_symm_apply eS).mp this.symm).symm
        exact hxy ▸ hz' ▸ hz
      · intro hy
        exact ⟨eS.symm y, ⟨y, hy, rfl⟩, eS.apply_symm_apply y⟩
    have hlift_drop : ∀ B, B ⊆ s → lift (drop B) = B := fun B hBs => by
      ext x
      simp only [lift, drop, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩
        have : z.1 = x := by
          change (eS.symm (eS z)).1 = x at hzx
          rwa [eS.symm_apply_apply] at hzx
        exact this ▸ hz
      · intro hx
        exact ⟨eS ⟨x, hBs hx⟩, ⟨⟨x, hBs hx⟩, hx, rfl⟩, by
          change (eS.symm (eS ⟨x, hBs hx⟩)).1 = x; rw [eS.symm_apply_apply]⟩
    have hlift_deg : ∀ A, (∑ x ∈ lift A, x.1.1) = ∑ y ∈ A, y.1.1 := fun A => by
      dsimp only [lift]; rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := heS_deg (eS.symm y); rw [eS.apply_symm_apply] at this; exact this.symm
    have hlift_mult : ∀ A, ((lift A).val.map fun x => x.1.1) = A.val.map fun y => y.1.1 := fun A => by
      change (A.val.map fun y => (eS.symm y).1).map (fun x => x.1.1) = _
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun y _ => ?_
      have := heS_deg (eS.symm y); rw [eS.apply_symm_apply] at this; exact this.symm
    have hlift_card : ∀ A, (lift A).card = A.card := fun A => Finset.card_map _
    have hlift_disj : ∀ A B, Disjoint (lift A) (lift B) ↔ Disjoint A B := fun A B => by
      simp only [Finset.disjoint_left, lift, Finset.mem_map]
      constructor
      · intro h a ha hb
        exact h ⟨a, ha, rfl⟩ ⟨a, hb, rfl⟩
      · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        have : a = b := eS.symm.injective (Subtype.ext hab.symm)
        exact h ha (this ▸ hb)
    let T_E := (Finset.univ : Finset (Finset ↥(partLabels E) ×
      Finset ↥(partLabels E) × Finset ↥(partLabels E))).filter fun p =>
      (∀ x ∈ p.1, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
      l ≤ ((∑ x ∈ p.1, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧ ((∑ x ∈ p.1, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ e ∧
      Disjoint p.2.1 p.1 ∧ Disjoint p.2.2 p.1 ∧ p.2.1 ∪ p.2.2 = p.1ᶜ ∧
      (∑ x ∈ p.2.1, x.1.1) ≤ r ∧ (∑ x ∈ p.2.2, x.1.1) ≤ r
    rw [show (∑ t ∈ T.filter fun t => t.1 ∪ (t.2.1 ∪ t.2.2) = s, wt t) =
        ∑ u : Finset ↥(partLabels E), ∑ d₁ : Finset ↥(partLabels E), ∑ d₂ : Finset ↥(partLabels E),
          if (∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
              l ≤ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ e ∧
              Disjoint d₁ u ∧ Disjoint d₂ u ∧ d₁ ∪ d₂ = uᶜ ∧
              (∑ x ∈ d₁, x.1.1) ≤ r ∧ (∑ x ∈ d₂, x.1.1) ≤ r
          then wt (lift u, lift d₁, lift d₂) else 0 from by
      have hTE_sum :
          (∑ u : Finset ↥(partLabels E), ∑ d₁ : Finset ↥(partLabels E), ∑ d₂ : Finset ↥(partLabels E),
            if (∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
                l ≤ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ e ∧
                Disjoint d₁ u ∧ Disjoint d₂ u ∧ d₁ ∪ d₂ = uᶜ ∧
                (∑ x ∈ d₁, x.1.1) ≤ r ∧ (∑ x ∈ d₂, x.1.1) ≤ r
            then wt (lift u, lift d₁, lift d₂) else 0) =
          ∑ p ∈ T_E, wt (lift p.1, lift p.2.1, lift p.2.2) := by
        dsimp only [T_E]; rw [Finset.sum_filter, Fintype.sum_prod_type]
        symm
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hTE_sum]
      refine Finset.sum_nbij'
        (fun t => (drop t.1, drop t.2.1, drop t.2.2))
        (fun p => (lift p.1, lift p.2.1, lift p.2.2)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨U, D₁, D₂⟩ ht
        obtain ⟨htT, htU⟩ := Finset.mem_filter.mp ht
        obtain ⟨h1, h2, h3, hd1, hd2, hr1, hr2⟩ := (Finset.mem_filter.mp htT).2
        have hUs : U ⊆ s := fun x hx => htU ▸ Finset.mem_union_left _ hx
        have hD1s : D₁ ⊆ s := fun x hx => htU ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hx)
        have hD2s : D₂ ⊆ s := fun x hx => htU ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hx)
        have hlu := hlift_drop U hUs; have hld1 := hlift_drop D₁ hD1s; have hld2 := hlift_drop D₂ hD2s
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_,
          (hlift_disj _ _).mp (by rwa [hld1, hlu]), (hlift_disj _ _).mp (by rwa [hld2, hlu]), ?_,
          by rwa [← hlift_deg, hld1], by rwa [← hlift_deg, hld2]⟩
        · intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
          exact (heS_deg x).symm ▸ h1 x.1 (Finset.mem_filter.mp hx).2
        · rwa [← hlift_deg, hlu]
        · rwa [← hlift_deg, hlu]
        · ext y; simp only [Finset.mem_union, Finset.mem_compl]
          constructor
          · rintro (h | h) hy
            · exact (Finset.disjoint_left.mp hd1)
                (by rw [← hld1]; exact Finset.mem_map.mpr ⟨y, h, rfl⟩)
                (by rw [← hlu]; exact Finset.mem_map.mpr ⟨y, hy, rfl⟩)
            · exact (Finset.disjoint_left.mp hd2)
                (by rw [← hld2]; exact Finset.mem_map.mpr ⟨y, h, rfl⟩)
                (by rw [← hlu]; exact Finset.mem_map.mpr ⟨y, hy, rfl⟩)
          · intro hny
            have hx : (eS.symm y).1 ∈ U ∪ (D₁ ∪ D₂) := htU.symm ▸ (eS.symm y).2
            rcases Finset.mem_union.mp hx with hU | hD
            · exfalso; apply hny
              exact Finset.mem_map.mpr ⟨eS.symm y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hU⟩,
                by change eS (eS.symm y) = y; exact eS.apply_symm_apply y⟩
            · rcases Finset.mem_union.mp hD with hD1 | hD2
              · left; exact Finset.mem_map.mpr ⟨eS.symm y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hD1⟩,
                  by change eS (eS.symm y) = y; exact eS.apply_symm_apply y⟩
              · right; exact Finset.mem_map.mpr ⟨eS.symm y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hD2⟩,
                  by change eS (eS.symm y) = y; exact eS.apply_symm_apply y⟩
      · intro ⟨u, d₁, d₂⟩ hp
        obtain ⟨h1, h2, h3, hd1, hd2, hU, hr1, hr2⟩ := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_,
          (hlift_disj d₁ u).mpr hd1, (hlift_disj d₂ u).mpr hd2,
          by rwa [hlift_deg], by rwa [hlift_deg]⟩, ?_⟩
        · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          have := heS_deg (eS.symm y); rw [eS.apply_symm_apply] at this; exact this ▸ h1 y hy
        · rwa [hlift_deg]
        · rwa [hlift_deg]
        · ext x; simp only [Finset.mem_union]
          constructor
          · rintro (hx | hx | hx) <;> exact hlift_sub _ hx
          · intro hx
            set y := eS ⟨x, hx⟩
            have hy : y ∈ u ∨ y ∈ uᶜ := by by_cases h : y ∈ u <;> simp [h]
            rcases hy with hyu | hyc
            · exact Or.inl (Finset.mem_map.mpr ⟨y, hyu, by
                change (eS.symm (eS ⟨x, hx⟩)).1 = x; rw [eS.symm_apply_apply]⟩)
            · rcases Finset.mem_union.mp (hU.symm ▸ hyc) with h' | h'
              · exact Or.inr (Or.inl (Finset.mem_map.mpr ⟨y, h', by
                  change (eS.symm (eS ⟨x, hx⟩)).1 = x; rw [eS.symm_apply_apply]⟩))
              · exact Or.inr (Or.inr (Finset.mem_map.mpr ⟨y, h', by
                  change (eS.symm (eS ⟨x, hx⟩)).1 = x; rw [eS.symm_apply_apply]⟩))
      · intro ⟨U, D₁, D₂⟩ ht
        have htU := (Finset.mem_filter.mp ht).2
        dsimp only
        exact Prod.ext (hlift_drop U (fun x hx => htU ▸ Finset.mem_union_left _ hx))
          (Prod.ext (hlift_drop D₁ (fun x hx => htU ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
            (hlift_drop D₂ (fun x hx => htU ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hx))))
      · intro ⟨u, d₁, d₂⟩ _
        dsimp only
        exact Prod.ext (hdrop_lift u) (Prod.ext (hdrop_lift d₁) (hdrop_lift d₂))
      · intro ⟨U, D₁, D₂⟩ ht
        have htU := (Finset.mem_filter.mp ht).2
        dsimp only
        rw [hlift_drop U (fun x hx => htU ▸ Finset.mem_union_left _ hx),
          hlift_drop D₁ (fun x hx => htU ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
          hlift_drop D₂ (fun x hx => htU ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hx))]]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : (∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
        l ≤ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧ ((∑ x ∈ u, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ e
    · rw [ite_eq_left hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases hcond : Disjoint d₁ u ∧ Disjoint d₂ u ∧ d₁ ∪ d₂ = uᶜ ∧
          (∑ x ∈ d₁, x.1.1) ≤ r ∧ (∑ x ∈ d₂, x.1.1) ≤ r
      · rw [ite_eq_left ⟨hu.1, hu.2.1, hu.2.2, hcond⟩, ite_eq_left hcond]
        dsimp only [wt, mobiusSign]
        rw [hlift_deg, hlift_card, hlift_card, hlift_mult, hlift_mult]
      · rw [ite_eq_right (fun h => hcond h.2.2.2), ite_eq_right hcond, mul_zero]
    · rw [ite_eq_right hu]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        ite_eq_right fun h => hu ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [ite_eq_right hsc]
    refine Finset.sum_eq_zero fun t ht => absurd ?_ hsc
    obtain ⟨htT, htU⟩ := Finset.mem_filter.mp ht
    obtain ⟨_, _, hue, _, _, hr1, hr2⟩ := (Finset.mem_filter.mp htT).2
    rw [hmass_eq s, ← htU]
    have hsum_le : ∑ x ∈ t.1 ∪ (t.2.1 ∪ t.2.2), x.1.1 ≤
        (∑ x ∈ t.1, x.1.1) + (∑ x ∈ t.2.1, x.1.1) + (∑ x ∈ t.2.2, x.1.1) := by
      have h1 := Finset.sum_union_inter (s₁ := t.1) (s₂ := t.2.1 ∪ t.2.2)
        (f := fun x : ↥(partLabels m) => x.1.1)
      have h2 := Finset.sum_union_inter (s₁ := t.2.1) (s₂ := t.2.2)
        (f := fun x : ↥(partLabels m) => x.1.1)
      omega
    have hsumR : ((∑ x ∈ t.1 ∪ (t.2.1 ∪ t.2.2), x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤
        ((∑ x ∈ t.1, x.1.1 : ℕ) : ℝ) / (n : ℝ) + ((∑ x ∈ t.2.1, x.1.1 : ℕ) : ℝ) / (n : ℝ) +
          ((∑ x ∈ t.2.2, x.1.1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hsum_le) hnR.le
    have h1 : ((∑ x ∈ t.2.1, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ (r : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hr1) hnR.le
    have h2 : ((∑ x ∈ t.2.2, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ (r : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hr2) hnR.le
    linarith

set_option maxHeartbeats 400000 in
theorem vanishesUniformly_directedRoughDiscrepancy_congr_left {F : Type*} [Field F] [Fintype F]
    {f₁ f₂ g : ℕ → Multiset ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, ∀ m : Multiset ℕ, f₁ n m = f₂ n m)
    (hvan : VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (f₂ n) (g n))) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (f₁ n) (g n)) := by
  intro ε hε
  obtain ⟨κ₀, hκ₀, H⟩ := hvan ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H κ hκ0 hκle, hf] with n hn hfn slope h hh
  have heq : directedRoughDiscrepancy F κ n slope h (f₁ n) (g n) =
      directedRoughDiscrepancy F κ n slope h (f₂ n) (g n) :=
    directedRoughDiscrepancy_congr_left F fun _ m _ _ => hfn m
  rw [heq]; exact hn slope h hh

set_option maxHeartbeats 800000 in
/-- **Unconditional All-Odd Stratified-Square Unsigned Vanishing (Prop 4.2 & Prop 4.4!)**:
For *every* finite field `F` with `3 ≤ |F|`, any cutoff `e + R ≤ c < 1/2`, bounded `φ`, bounded
`lam`, and any `g` with `|g n m| ≤ C₁ + C₂ * 2 ^ m.card`:
`D_dir(U_{min ≥ d_Y, [l, e]} * P(Y \ U)², g_n) = o*(1)` unconditionally! -/
theorem allOdd_prop44_stratified_unsigned_vanish {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F)
    {dY l e R c M_φ M_lam C₁ C₂ : ℝ}
    (hR0 : 0 ≤ R) (hc0 : 0 ≤ c) (hc_half : c < 1 / 2) (heR : e + R ≤ c)
    (hMφ : 0 ≤ M_φ) (hMlam : 0 ≤ M_lam) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (φ : ℝ → ℝ) (hφ : ∀ t, |φ t| ≤ M_φ)
    (lam : ℕ → Multiset ℕ → ℝ) (hlam : ∀ n, 0 < n → ∀ t : Multiset ℕ, |lam n t| ≤ M_lam)
    (g : ℕ → Multiset ℕ → ℝ)
    (hg : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |g n m| ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h
        (stratifiedSquareType n (Nat.floor ((R / 2) * (n : ℝ))) dY l e φ lam) (g n)) := by
  refine vanishesUniformly_directedRoughDiscrepancy_congr_left
    (f₂ := fun n => subsetUnsignedMarkType n c
      (fun k => stratifiedSquareWeight k (Nat.floor ((R / 2) * (k : ℝ))) dY l e φ lam)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1 m
    have hdeg_fn : e + 2 * ((Nat.floor ((R / 2) * (n : ℝ)) : ℝ) / (n : ℝ)) ≤ c := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hfl : (Nat.floor ((R / 2) * (n : ℝ)) : ℝ) ≤ (R / 2) * (n : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith) hnR.le)
      have hdiv : (Nat.floor ((R / 2) * (n : ℝ)) : ℝ) / (n : ℝ) ≤ R / 2 :=
        (div_le_iff₀ hnR).mpr hfl
      linarith
    exact @stratifiedSquareType_eq_subsetUnsignedMarkType n (Nat.floor ((R / 2) * (n : ℝ))) hn1
      dY l e c hdeg_fn φ lam m
  · exact vanishesUniformly_subsetUnsignedMark_of_exp_card_bound (F := F) hq
      hc0 hc_half (show 0 ≤ M_φ * M_lam ^ 2 by positivity) (by norm_num : (0 : ℝ) ≤ 4)
      hC₁ hC₂ (fun k => stratifiedSquareWeight k (Nat.floor ((R / 2) * (k : ℝ))) dY l e φ lam)
      (fun n hn E => abs_stratifiedSquareWeight_le hMφ hMlam hφ (hlam n hn) E) g hg

end SubsetUnsignedVanishing

/-! ## Section 2: Buchstab Oscillation Contraction, `markZc` Model Vanishing & Exact Rough Selberg Sieve -/

section RoughSelbergAndBuchstab

/-- On any interval `I ⊆ [a, b]` with `b < 1/2`, `modelMeasure κ n (markZc n c I)` vanishes
uniformly as `κ → 0⁺`, `n → ∞` (reusing `Char3Prop33Closure.modelMeasure_ZRawType_vanishes`
across *every* finite field `F`). -/
theorem modelMeasure_markZc_tendsto_zero {F : Type*} [Field F] [Fintype F]
    {a b c : ℚ} (hb : b < 1 / 2) (I : Set ℝ)
    (hI : ∀ t ∈ I, (a : ℝ) ≤ t ∧ t ≤ (b : ℝ)) :
    VanishesUniformly (F := F) (fun κ n _ _ => modelMeasure κ n (markZc n (c : ℝ) I)) := by
  let M : ℝ := max (|(a : ℝ) - (c : ℝ)| + |(b : ℝ) - (c : ℝ)|) 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f : ℝ → ℝ := fun t => (t - (c : ℝ)) / M
  have hf : ∀ t ∈ I, |f t| ≤ 1 := fun t ht => by
    have ⟨hlo, hhi⟩ := hI t ht
    rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
    have h1 : |t - (c : ℝ)| ≤ |(a : ℝ) - (c : ℝ)| + |(b : ℝ) - (c : ℝ)| := by
      have ha' := abs_nonneg ((a : ℝ) - (c : ℝ))
      have hb' := abs_nonneg ((b : ℝ) - (c : ℝ))
      rw [abs_le]
      constructor <;> linarith [neg_abs_le ((a : ℝ) - (c : ℝ)), le_abs_self ((b : ℝ) - (c : ℝ))]
    exact h1.trans (le_max_left _ _)
  have hvan := modelMeasure_ZRawType_vanishes (F := F) (uLo := a) (uHi := b) (δ := 1 / 2 - b)
    (by linarith) (by linarith) I f hI hf
  have hscaled := vanish_const_mul M hvan
  refine vanish_congr (fun κ n _ _ => ?_) hscaled
  rw [← modelMeasure_const_mul]
  refine modelMeasure_congr fun _ m _ _ => ?_
  unfold markZc markZ OddTwin.Mark.Z ZRawType Char3ClosureAssembly.ZRaw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hm : mass (partWeight n m) s ∈ I
  · have hlt : mass (partWeight n m) s < 1 / 2 := by
      have hbR : (b : ℝ) < 1 / 2 := by
        have := (Rat.cast_lt (K := ℝ)).mpr hb; push_cast at this; exact this
      linarith [(hI _ hm).2]
    rw [ite_eq_left hm, ite_eq_left hm, tieWeight, ite_eq_right hlt.ne]
    dsimp only [f]; field_simp [hMpos.ne']
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]

/-- **Forward Invariance of `y * roughPartMass y d`**:
If `A ≤ y * P_y(r) ≤ B` for all `d₀ - y ≤ r ≤ d₀` (with `y ≥ 1, y < d₀`), then
`A ≤ y * P_y(d) ≤ B` for ALL `d ≥ d₀`. -/
theorem roughPartMass_mul_forward_invariant {y d₀ : ℕ} {A B : ℝ}
    (hy : 1 ≤ y) (hd₀ : y < d₀)
    (hinit : ∀ r, d₀ - y ≤ r → r ≤ d₀ → A ≤ (y : ℝ) * roughPartMass y r ∧ (y : ℝ) * roughPartMass y r ≤ B) :
    ∀ d, d₀ ≤ d → A ≤ (y : ℝ) * roughPartMass y d ∧ (y : ℝ) * roughPartMass y d ≤ B := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_cases hEq : d = d₀
    · rw [hEq]; exact hinit d₀ (by omega) le_rfl
    · have hstep := roughPartMass_mul_step_eq_sum hd₀ hd
      have hmul : (d : ℝ) * ((y : ℝ) * roughPartMass y d) =
          (d₀ : ℝ) * ((y : ℝ) * roughPartMass y d₀) +
          ∑ r ∈ Finset.Icc (d₀ - y) (d - y - 1), (y : ℝ) * roughPartMass y r := by
        have h1 := congrArg ((y : ℝ) * ·) hstep
        rw [mul_add, Finset.mul_sum] at h1
        linarith
      have hr_bd : ∀ r ∈ Finset.Icc (d₀ - y) (d - y - 1),
          A ≤ (y : ℝ) * roughPartMass y r ∧ (y : ℝ) * roughPartMass y r ≤ B := fun r hr => by
        have h1 := (Finset.mem_Icc.mp hr).1
        have h2 := (Finset.mem_Icc.mp hr).2
        by_cases hle : r ≤ d₀
        · exact hinit r h1 hle
        · exact ih r (by omega) (by omega)
      have hcard : ((Finset.Icc (d₀ - y) (d - y - 1)).card : ℝ) = (d : ℝ) - (d₀ : ℝ) := by
        rw [Nat.card_Icc]
        have hnat : d - y - 1 + 1 - (d₀ - y) = d - d₀ := by omega
        rw [hnat, Nat.cast_sub hd]
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd0_bd := hinit d₀ (by omega) le_rfl
      have hsum_lo : ((d : ℝ) - (d₀ : ℝ)) * A ≤
          ∑ r ∈ Finset.Icc (d₀ - y) (d - y - 1), (y : ℝ) * roughPartMass y r := by
        calc _ = ∑ _r ∈ Finset.Icc (d₀ - y) (d - y - 1), A := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ _ := Finset.sum_le_sum fun r hr => (hr_bd r hr).1
      have hsum_hi : ∑ r ∈ Finset.Icc (d₀ - y) (d - y - 1), (y : ℝ) * roughPartMass y r ≤
          ((d : ℝ) - (d₀ : ℝ)) * B := by
        calc _ ≤ ∑ _r ∈ Finset.Icc (d₀ - y) (d - y - 1), B :=
              Finset.sum_le_sum fun r hr => (hr_bd r hr).2
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hd0pos : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hd0_bd.1 hd0pos],
             by nlinarith [mul_le_mul_of_nonneg_left hd0_bd.2 hd0pos]⟩

/-- **Exact Factorial Oscillation Contraction of `y * roughPartMass y d`**:
For every `y ≥ 1` and every `m ≥ 1`, there exists an interval `[A, B]` of width `≤ 1 / m!`
containing `y * roughPartMass y d` for ALL `d ≥ m * y + 1`. -/
theorem exists_roughPartMass_osc_interval {y : ℕ} (hy : 1 ≤ y) :
    ∀ m : ℕ, 1 ≤ m → ∃ A B : ℝ, B - A ≤ 1 / (Nat.factorial m : ℝ) ∧
      ∀ d, m * y + 1 ≤ d → A ≤ (y : ℝ) * roughPartMass y d ∧ (y : ℝ) * roughPartMass y d ≤ B := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨0, 1, by simp, fun d hd => ?_⟩
    have h0 : 0 ≤ roughPartMass y d := partMass_nonneg _ _
    have h1 := roughPartMass_le_inv_succ y d (by omega)
    have hpos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    refine ⟨by positivity, ?_⟩
    calc (y : ℝ) * roughPartMass y d ≤ (y : ℝ) * (1 / ((y : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg y)
      _ ≤ 1 := by rw [mul_one_div, div_le_one hpos]; linarith
  | succ m hm ih =>
    obtain ⟨A, B, hBA, hbd⟩ := ih
    set d₀ := (m + 1) * y + 1
    set v₀ := (y : ℝ) * roughPartMass y d₀
    have hv₀ : A ≤ v₀ ∧ v₀ ≤ B := hbd d₀ (by dsimp only [d₀]; nlinarith)
    have hm1pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    let A' : ℝ := v₀ - (v₀ - A) / (m + 1 : ℝ)
    let B' : ℝ := v₀ + (B - v₀) / (m + 1 : ℝ)
    refine ⟨A', B', ?_, ?_⟩
    · have hfac : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      calc B' - A' = (B - A) / (m + 1 : ℝ) := by dsimp only [A', B']; ring
        _ ≤ (1 / (Nat.factorial m : ℝ)) / (m + 1 : ℝ) := div_le_div_of_nonneg_right hBA hm1pos.le
        _ = 1 / (Nat.factorial (m + 1) : ℝ) := by rw [hfac, div_div]; ring
    · have hwin : ∀ d, d₀ ≤ d → d ≤ d₀ + y →
          A' ≤ (y : ℝ) * roughPartMass y d ∧ (y : ℝ) * roughPartMass y d ≤ B' := fun d hd1 hd2 => by
        have hyd0 : y < d₀ := by dsimp only [d₀]; nlinarith
        have hstep := roughPartMass_mul_step_eq_sum (y := y) (d₀ := d₀) (d := d) hyd0 hd1
        have hmul : (d : ℝ) * ((y : ℝ) * roughPartMass y d - v₀) =
            ∑ r ∈ Finset.Icc (d₀ - y) (d - y - 1), ((y : ℝ) * roughPartMass y r - v₀) := by
          have hcard : ((Finset.Icc (d₀ - y) (d - y - 1)).card : ℝ) = (d : ℝ) - (d₀ : ℝ) := by
            rw [Nat.card_Icc]
            have hnat : d - y - 1 + 1 - (d₀ - y) = d - d₀ := by omega
            rw [hnat, Nat.cast_sub hd1]
          have h1 := congrArg ((y : ℝ) * ·) hstep
          rw [mul_add, Finset.mul_sum] at h1
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
          dsimp only [v₀]; linarith
        have hcard_le : ((Finset.Icc (d₀ - y) (d - y - 1)).card : ℝ) ≤ (y : ℝ) := by
          rw [Nat.card_Icc]
          have hnat : d - y - 1 + 1 - (d₀ - y) ≤ y := by omega
          exact_mod_cast hnat
        have hd_ge : (m + 1 : ℝ) * (y : ℝ) ≤ (d : ℝ) := by
          have : (m + 1) * y ≤ d := by dsimp only [d₀] at hd1; omega
          exact_mod_cast this
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd0_sub : d₀ - y = m * y + 1 := by
          dsimp only [d₀]; rw [show (m + 1) * y + 1 = m * y + 1 + y by ring]; exact Nat.add_sub_cancel _ _
        have hsum_hi : ∑ r ∈ Finset.Icc (d₀ - y) (d - y - 1), ((y : ℝ) * roughPartMass y r - v₀) ≤
            (y : ℝ) * (B - v₀) := by
          calc _ ≤ ∑ _r ∈ Finset.Icc (d₀ - y) (d - y - 1), (B - v₀) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hr1 := (Finset.mem_Icc.mp hr).1
                have hr' : m * y + 1 ≤ r := by rw [hd0_sub] at hr1; exact hr1
                linarith [(hbd r hr').2]
            _ = ((Finset.Icc (d₀ - y) (d - y - 1)).card : ℝ) * (B - v₀) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (y : ℝ) * (B - v₀) := mul_le_mul_of_nonneg_right hcard_le (by linarith)
        have hsum_lo : -(y : ℝ) * (v₀ - A) ≤
            ∑ r ∈ Finset.Icc (d₀ - y) (d - y - 1), ((y : ℝ) * roughPartMass y r - v₀) := by
          calc _ ≤ -(((Finset.Icc (d₀ - y) (d - y - 1)).card : ℝ) * (v₀ - A)) := by
                linarith [mul_le_mul_of_nonneg_right hcard_le (by linarith : 0 ≤ v₀ - A)]
            _ = ∑ _r ∈ Finset.Icc (d₀ - y) (d - y - 1), (A - v₀) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ _ := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hr1 := (Finset.mem_Icc.mp hr).1
                have hr' : m * y + 1 ≤ r := by rw [hd0_sub] at hr1; exact hr1
                linarith [(hbd r hr').1]
        have hhi : (y : ℝ) * roughPartMass y d - v₀ ≤ (B - v₀) / (m + 1 : ℝ) := by
          rw [le_div_iff₀ hm1pos]
          have h1 : (m + 1 : ℝ) * (y : ℝ) * ((y : ℝ) * roughPartMass y d - v₀) ≤
              (y : ℝ) * (B - v₀) ∨ (y : ℝ) * roughPartMass y d - v₀ ≤ 0 := by
            by_cases hs : 0 ≤ (y : ℝ) * roughPartMass y d - v₀
            · exact Or.inl ((mul_le_mul_of_nonneg_right hd_ge hs).trans (hmul.le.trans hsum_hi))
            · exact Or.inr (le_of_not_ge hs)
          rcases h1 with h1 | h1
          · have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
            nlinarith only [h1, hyR]
          · have hBv : 0 ≤ B - v₀ := by linarith only [hv₀.2]
            have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
            nlinarith only [h1, hBv, hm1]
        have hlo : -((v₀ - A) / (m + 1 : ℝ)) ≤ (y : ℝ) * roughPartMass y d - v₀ := by
          rw [neg_le, le_div_iff₀ hm1pos]
          by_cases hs : 0 ≤ v₀ - (y : ℝ) * roughPartMass y d
          · have h1 : (m + 1 : ℝ) * (y : ℝ) * (v₀ - (y : ℝ) * roughPartMass y d) ≤
                (y : ℝ) * (v₀ - A) :=
              (mul_le_mul_of_nonneg_right hd_ge hs).trans (by linarith)
            have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
            nlinarith only [h1, hyR]
          · have hvA : 0 ≤ v₀ - A := by linarith only [hv₀.1]
            have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
            nlinarith only [hs, hvA, hm1]
        dsimp only [A', B']; constructor <;> linarith
      intro d hd
      by_cases hle : d ≤ d₀ + y
      · exact hwin d hd hle
      · refine roughPartMass_mul_forward_invariant (y := y) (d₀ := d₀ + y) hy (by omega) ?_ d (by omega)
        intro r hr1 hr2
        exact hwin r (by omega) hr2

/-- **Quantitative Buchstab Oscillation Bound**:
For all `y ≥ 1`, `m ≥ 1`, and `j₁, j₂ ≥ m * y + 1`:
`|(y : ℝ) * roughPartMass y j₁ - (y : ℝ) * roughPartMass y j₂| ≤ 1 / m!`. -/
theorem abs_roughPartMass_sub_le_inv_factorial {y m j₁ j₂ : ℕ}
    (hy : 1 ≤ y) (hm : 1 ≤ m) (hj₁ : m * y + 1 ≤ j₁) (hj₂ : m * y + 1 ≤ j₂) :
    |(y : ℝ) * roughPartMass y j₁ - (y : ℝ) * roughPartMass y j₂| ≤
      1 / (Nat.factorial m : ℝ) := by
  obtain ⟨A, B, hBA, hbd⟩ := exists_roughPartMass_osc_interval hy m hm
  have h1 := hbd j₁ hj₁
  have h2 := hbd j₂ hj₂
  rw [abs_le]
  constructor <;> linarith

/-- Elementary lower bound `realBuchstab z ≥ 1/2` on `[1, 41/10]`. -/
theorem realBuchstab_ge_half_Icc {z : ℝ} (hlo : 1 ≤ z) (hhi : z ≤ 41 / 10) :
    (1 / 2 : ℝ) ≤ realBuchstab z := by
  have heq := real_buchstab_equations
  have h12 : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → (1 / 2 : ℝ) ≤ realBuchstab x := fun x hx1 hx2 => by
    rw [heq.short x hx1 hx2, le_div_iff₀ (by linarith)]; linarith
  have h23 : ∀ x : ℝ, 2 ≤ x → x ≤ 3 → (1 / 2 : ℝ) ≤ realBuchstab x := fun x hx2 hx3 => by
    rw [heq.middle x hx2 hx3, le_div_iff₀ (by linarith)]
    have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < x - 1 by linarith)
    have hfrac : (x - 2) / 2 ≤ 1 - (x - 1)⁻¹ := by
      have hp : 0 < x - 1 := by linarith
      rw [show (1 : ℝ) - (x - 1)⁻¹ = (x - 2) / (x - 1) by field_simp [hp.ne']; ring]
      exact div_le_div_of_nonneg_left (by linarith) hp (by linarith)
    linarith
  have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := by
    have he := Real.exp_one_lt_d9
    have he3 : Real.exp 3 < 32 := by
      have h3e : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3e]
      have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith [mul_le_mul_of_nonneg_left he.le hpos]
    have hpow : (Real.exp (3 / 5)) ^ 5 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hlt2 : Real.exp (3 / 5) < 2 := by
      by_contra hge; push Not at hge
      have h5 : (2 : ℝ) ^ 5 ≤ (Real.exp (3 / 5)) ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
      rw [hpow] at h5; norm_num at h5; linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hlt2.le
  have h3_lb : (8 / 5 : ℝ) ≤ 3 * realBuchstab 3 := by
    rw [heq.middle 3 (by norm_num) le_rfl]; linarith
  have h34 : ∀ x : ℝ, 3 ≤ x → x ≤ 4 → (21 / 10 : ℝ) / 4 ≤ realBuchstab x ∧ (1 / 2 : ℝ) ≤ realBuchstab x := by
    intro x hx3 hx4
    have hdel := heq.delay x hx3
    have hcont : ContinuousOn (fun t : ℝ => realBuchstab (t - 1)) (Set.Icc 3 x) := by
      refine (ContinuousOn.congr (f := fun t => (1 + Real.log (t - 2)) / (t - 1)) ?_ ?_)
      · refine ContinuousOn.div ?_ (continuous_id.sub continuous_const).continuousOn
          (fun t ht => by change t - 1 ≠ 0; linarith [ht.1])
        exact continuousOn_const.add ((continuous_id.sub continuous_const).continuousOn.log
          fun t ht => by change t - 2 ≠ 0; linarith [ht.1])
      · intro t ht
        dsimp only
        rw [heq.middle (t - 1) (by linarith [ht.1]) (by linarith [ht.2, hx4])]; ring_nf
    have hint : (x - 3) / 2 ≤ ∫ t in (3 : ℝ)..x, realBuchstab (t - 1) := by
      have h1 := intervalIntegral.integral_mono_on hx3
        (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable_of_Icc hx3)
        (fun t ht => h23 (t - 1) (by linarith [ht.1]) (by linarith [ht.2, hx4]))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hmul : (8 / 5 : ℝ) + (x - 3) / 2 ≤ x * realBuchstab x := by linarith
    have hhalf : (1 / 2 : ℝ) ≤ realBuchstab x :=
      le_of_mul_le_mul_left (by linarith : x * (1 / 2) ≤ x * realBuchstab x) (by linarith : 0 < x)
    refine ⟨?_, hhalf⟩
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  by_cases h2 : z ≤ 2
  · exact h12 z hlo h2
  · by_cases h3 : z ≤ 3
    · exact h23 z (by linarith) h3
    · by_cases h4 : z ≤ 4
      · exact (h34 z (by linarith) h4).2
      · have hdel := heq.delay z (by linarith)
        have hdel4 := heq.delay 4 (by norm_num)
        have h4_lb : (21 / 10 : ℝ) ≤ 4 * realBuchstab 4 := by
          have := (h34 4 (by norm_num) le_rfl).1
          linarith
        have hnn : 0 ≤ ∫ t in (4 : ℝ)..z, realBuchstab (t - 1) :=
          intervalIntegral.integral_nonneg (by linarith) fun t ht =>
            (realBuchstab_bounds (by linarith [ht.1] : 1 ≤ t - 1)).1
        have hcont34 : IntervalIntegrable (fun t : ℝ => realBuchstab (t - 1)) volume 3 4 := by
          have hc : ContinuousOn (fun t : ℝ => (1 + Real.log (t - 2)) / (t - 1)) (Set.Icc 3 4) := by
            refine ContinuousOn.div ?_ (continuous_id.sub continuous_const).continuousOn
              (fun t ht => by change t - 1 ≠ 0; linarith [ht.1])
            exact continuousOn_const.add ((continuous_id.sub continuous_const).continuousOn.log
              fun t ht => by change t - 2 ≠ 0; linarith [ht.1])
          refine (hc.congr fun t ht => ?_).intervalIntegrable_of_Icc (by norm_num)
          rw [heq.middle (t - 1) (by linarith [ht.1]) (by linarith [ht.2])]; ring_nf
        have hcont4z' : IntervalIntegrable (fun t : ℝ => realBuchstab (t - 1)) volume 4 z := by
          have hlip : ContinuousOn (fun t : ℝ => realBuchstab (t - 1)) (Set.Icc 4 z) := by
            refine Metric.continuousOn_iff.mpr fun t ht ε hε => ⟨ε, hε, fun s hs hst => ?_⟩
            rw [Real.dist_eq] at hst ⊢
            rcases le_total t s with hts | hst'
            · have h1 := abs_realBuchstab_sub_le (a := t - 1) (b := s - 1)
                (by linarith [ht.1]) (by linarith)
              rw [abs_sub_comm] at h1 ⊢
              refine h1.trans_lt ?_
              have heq_abs : s - 1 - (t - 1) = |s - t| := by
                rw [show s - 1 - (t - 1) = s - t by ring, abs_of_nonneg (by linarith)]
              rw [heq_abs]; exact hst
            · have h1 := abs_realBuchstab_sub_le (a := s - 1) (b := t - 1)
                (by linarith [hs.1]) (by linarith)
              rw [abs_sub_comm] at h1
              refine h1.trans_lt ?_
              have heq_abs : t - 1 - (s - 1) = |s - t| := by
                rw [show t - 1 - (s - 1) = t - s by ring, abs_sub_comm, abs_of_nonneg (by linarith)]
              rw [heq_abs]; exact hst
          exact hlip.intervalIntegrable_of_Icc (by linarith)
        have hadd := (intervalIntegral.integral_add_adjacent_intervals hcont34 hcont4z').symm
        rw [hadd] at hdel
        have hge : (21 / 10 : ℝ) ≤ z * realBuchstab z := by linarith
        nlinarith

/-- Uniform positive lower bound `2 / 5 ≤ (y : ℝ) * roughPartMass y d` for all `y ≥ 100`
and ALL `d ≥ 3 * y`. -/
theorem roughPartMass_mul_ge_two_fifths {y d : ℕ} (hy : 100 ≤ y) (hd : 3 * y ≤ d) :
    (2 / 5 : ℝ) ≤ (y : ℝ) * roughPartMass y d := by
  have hy1 : 1 ≤ y := by omega
  have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy1
  have hy100 : (100 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hmid : ∀ r : ℕ, 3 * y ≤ r → r ≤ 4 * y + 1 → (47 / 100 : ℝ) ≤ (y : ℝ) * roughPartMass y r := by
    intro r hr1 hr2
    have happrox := abs_roughPartMass_sub_realBuchstab_le hy1 5 (by norm_num) r (by omega) (by omega)
    have hlo : (1 : ℝ) ≤ (r : ℝ) / (y : ℝ) := (one_le_div hypos).mpr (by exact_mod_cast (by omega : y ≤ r))
    have hhi : (r : ℝ) / (y : ℝ) ≤ 41 / 10 := by
      rw [div_le_iff₀ hypos]
      have : (r : ℝ) ≤ 4 * (y : ℝ) + 1 := by exact_mod_cast hr2
      linarith
    have hw := realBuchstab_ge_half_Icc hlo hhi
    have herr : ((5 - 2 : ℕ) : ℝ) / (y : ℝ) ≤ 3 / 100 := by
      push_cast; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy100
    linarith [(abs_le.mp happrox).1]
  by_cases hle : d ≤ 4 * y + 1
  · linarith [hmid d hd hle]
  · have h4 := hmid (4 * y + 1) (by omega) le_rfl
    have hosc := abs_roughPartMass_sub_le_inv_factorial (y := y) (m := 4) (j₁ := d) (j₂ := 4 * y + 1)
      hy1 (by norm_num) (by omega) (by omega)
    have hfac4 : (1 : ℝ) / (Nat.factorial 4 : ℝ) = 1 / 24 := by norm_num [Nat.factorial]
    rw [hfac4] at hosc
    linarith [(abs_le.mp hosc).1]

/-- Cumulative `y`-rough mass `S_y(k) = ∑_{d=0}^k P_y(d)`. -/
def roughCumMass (y k : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (k + 1), roughPartMass y d

theorem roughCumMass_mono (y : ℕ) : Monotone (roughCumMass y) := fun _ _ hab =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hab))
    (fun d _ _ => partMass_nonneg _ d)

theorem one_le_roughCumMass (y k : ℕ) : 1 ≤ roughCumMass y k := by
  have h0 : roughCumMass y 0 = 1 := by simp [roughCumMass, show roughPartMass y 0 = 1 from partMass_zero _]
  rw [← h0]; exact roughCumMass_mono y (Nat.zero_le k)

theorem roughCumMass_pos (y k : ℕ) : 0 < roughCumMass y k :=
  lt_of_lt_of_le zero_lt_one (one_le_roughCumMass y k)

/-- Exact Selberg cancellation identity: `∑_{a=0}^k S_y^{signed}(a) * roughCumMass y (k - a) = 1`! -/
theorem conv_signedRough_roughCumMass_eq_one (y k : ℕ) :
    (∑ a ∈ Finset.range (k + 1), signedRoughPartMass y a * roughCumMass y (k - a)) = 1 := by
  induction k with
  | zero => simp [roughCumMass, show signedRoughPartMass y 0 = 1 from signedPartMass_zero _,
      show roughPartMass y 0 = 1 from partMass_zero _]
  | succ k ih =>
    calc ∑ a ∈ Finset.range (k + 2), signedRoughPartMass y a * roughCumMass y (k + 1 - a)
        = (∑ a ∈ Finset.range (k + 1), signedRoughPartMass y a * roughCumMass y (k - a)) +
          (∑ a ∈ Finset.range (k + 2), signedRoughPartMass y a * roughPartMass y (k + 1 - a)) := by
          rw [Finset.sum_range_succ (f := fun a => signedRoughPartMass y a * roughCumMass y (k + 1 - a))]
          rw [Finset.sum_range_succ (f := fun a => signedRoughPartMass y a * roughPartMass y (k + 1 - a))]
          rw [← add_assoc, ← Finset.sum_add_distrib]
          have hstep : ∀ a ∈ Finset.range (k + 1),
              signedRoughPartMass y a * roughCumMass y (k + 1 - a) =
              signedRoughPartMass y a * roughCumMass y (k - a) +
              signedRoughPartMass y a * roughPartMass y (k + 1 - a) := fun a ha => by
            have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [show k + 1 - a = (k - a) + 1 by omega, roughCumMass, Finset.sum_range_succ]
            change signedRoughPartMass y a * (roughCumMass y (k - a) + roughPartMass y (k - a + 1)) = _
            ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
          have hlast : signedRoughPartMass y (k + 1) * roughCumMass y 0 =
              signedRoughPartMass y (k + 1) * roughPartMass y 0 := by
            simp [roughCumMass, show roughPartMass y 0 = 1 from partMass_zero _]
          simp only [Nat.sub_self]; linarith
      _ = 1 + 0 := by
          rw [ih]
          have hd := conv_rough_signedRough_eq_delta y (k + 1)
          rw [ite_eq_right (Nat.succ_ne_zero k)] at hd
          have hswap : (∑ a ∈ Finset.range (k + 2), signedRoughPartMass y a * roughPartMass y (k + 1 - a)) =
              ∑ j ∈ Finset.range (k + 2), roughPartMass y j * signedRoughPartMass y (k + 1 - j) := by
            refine Finset.sum_nbij' (fun a => k + 1 - a) (fun j => k + 1 - j)
              (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega))
              (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
              (fun a ha => by have := Finset.mem_range.mp ha; omega)
              (fun j hj => by have := Finset.mem_range.mp hj; omega)
              (fun a ha => by
                have := Finset.mem_range.mp ha
                rw [show k + 1 - (k + 1 - a) = a by omega, mul_comm])
          rw [hswap, hd]
      _ = 1 := add_zero 1

/-- Exact `y`-rough Selberg coefficient `λ(t) = S_y(r - deg t) / S_y(r)` (uniformly in `[0, 1]`!). -/
def roughSelbergLam (y r : ℕ) (_n : ℕ) (t : Multiset ℕ) : ℝ :=
  if t.sum ≤ r then roughCumMass y (r - t.sum) / roughCumMass y r else 0

theorem abs_roughSelbergLam_le_one (y r n : ℕ) (t : Multiset ℕ) :
    |roughSelbergLam y r n t| ≤ 1 := by
  unfold roughSelbergLam
  split_ifs with h
  · rw [abs_of_nonneg (div_nonneg (roughCumMass_pos y _).le (roughCumMass_pos y _).le)]
    exact (div_le_one (roughCumMass_pos y r)).mpr (roughCumMass_mono y (Nat.sub_le r t.sum))
  · simp

/-- Exact `y`-rough Selberg weight `L_{r, y}(m) = ∑_{s ⊆ m, deg s ≤ r} μ(s) S_y(r - deg s) / S_y(r)`. -/
def roughSelbergWeight (y r : ℕ) (m : Multiset ℕ) : ℝ :=
  (roughCumMass y r)⁻¹ * ∑ s : Finset ↥(partLabels m),
    if (∑ x ∈ s, x.1.1) ≤ r then mobiusSign s * roughCumMass y (r - ∑ x ∈ s, x.1.1) else 0

/-- Exact `L = 1` property whenever every part of `m` exceeds `r`! -/
theorem roughSelbergWeight_eq_one_of_min_gt {y r : ℕ} {m : Multiset ℕ} (hgt : ∀ d ∈ m, r < d) :
    roughSelbergWeight y r m = 1 := by
  unfold roughSelbergWeight
  rw [Finset.sum_eq_single (∅ : Finset ↥(partLabels m))]
  · simp [mobiusSign, (roughCumMass_pos y r).ne']
  · intro s _ hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hsum : r < ∑ z ∈ s, z.1.1 :=
      lt_of_lt_of_le (hgt x.1.1 (mem_partLabels.mp x.2).1)
        (Finset.single_le_sum (f := fun z : ↥(partLabels m) => z.1.1) (fun _ _ => Nat.zero_le _) hx)
    rw [ite_eq_right (not_le_of_gt hsum)]
  · simp

private theorem proj_partLabels_add_compl (m : Multiset ℕ) (s : Finset ↥(partLabels m)) :
    (s.val.map fun x => x.1.1) + (sᶜ.val.map fun x => x.1.1) = m := by
  have hu : s.val + sᶜ.val = (Finset.univ : Finset ↥(partLabels m)).val := by
    have hdu : s.disjUnion sᶜ disjoint_compl_right = Finset.univ := by ext x; simp
    rw [← hdu, Finset.disjUnion_val]
  rw [← Multiset.map_add, hu]
  ext j
  rw [Multiset.count_map]
  change ((Finset.univ : Finset ↥(partLabels m)).filter fun x => j = x.1.1).card = m.count j
  have hEq : ((Finset.univ : Finset ↥(partLabels m)).filter fun x => j = x.1.1).card =
      ((partLabels m).filter fun x => x.1 = j).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro x hx
      exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.symm⟩, rfl⟩
  rw [hEq]
  unfold partLabels
  have hbi : ((m.toFinset.sigma fun k => Finset.range (m.count k)).map
      ⟨fun p => (p.1, p.2), fun a b h => by
        cases a; cases b; cases h; rfl⟩).filter (fun x => x.1 = j) =
      (Finset.range (m.count j)).map
        ⟨fun i => (j, i), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨k, i⟩
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_sigma, Multiset.mem_toFinset,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨k', i'⟩, ⟨_, hi'⟩, hEq'⟩, hk⟩
      cases hEq'; subst hk; exact ⟨i', hi', rfl⟩
    · rintro ⟨i', hi', hEq'⟩
      cases hEq'
      exact ⟨⟨⟨j, i⟩, ⟨Multiset.count_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le i) hi'), hi'⟩, rfl⟩, rfl⟩
  rw [show (m.toFinset.biUnion fun k => (Finset.range (m.count k)).image fun i => (k, i)) =
      (m.toFinset.sigma fun k => Finset.range (m.count k)).map
        ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩ by
    ext ⟨k, i⟩
    simp only [Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image, Finset.mem_range,
      Finset.mem_map, Finset.mem_sigma]
    constructor
    · rintro ⟨k', hk', i', hi', hEq'⟩; exact ⟨⟨k', i'⟩, ⟨hk', hi'⟩, hEq'⟩
    · rintro ⟨⟨k', i'⟩, ⟨hk', hi'⟩, hEq'⟩; exact ⟨k', hk', i', hi', hEq'⟩,
    hbi, Finset.card_map, Finset.card_range]

/-- Exact `Λ_n` split-product identity: generalizes `roughPartitions_minDeleted_cauchy_product`
to arbitrary `f(m₁) * g(m₂)` on `y`-rough partitions. -/
theorem roughPartitions_split_mul (m₀ y : ℕ) (f g : Multiset ℕ → ℝ) :
    (∑ m ∈ roughPartitions m₀ y, partWeightRaw m.parts *
        ∑ s : Finset ↥(partLabels m.parts),
          f (s.val.map fun x => x.1.1) * g (sᶜ.val.map fun x => x.1.1)) =
      ∑ d ∈ Finset.range (m₀ + 1),
        (∑ p ∈ roughPartitions d y, partWeightRaw p.parts * f p.parts) *
        (∑ q ∈ roughPartitions (m₀ - d) y, partWeightRaw q.parts * g q.parts) := by
  have hRHS :
      (∑ d ∈ Finset.range (m₀ + 1),
        (∑ p ∈ roughPartitions d y, partWeightRaw p.parts * f p.parts) *
        (∑ q ∈ roughPartitions (m₀ - d) y, partWeightRaw q.parts * g q.parts)) =
      ∑ z ∈ (Finset.range (m₀ + 1)).sigma (fun d => roughPartitions d y ×ˢ roughPartitions (m₀ - d) y),
        partWeightRaw z.2.1.parts * partWeightRaw z.2.2.parts * (f z.2.1.parts * g z.2.2.parts) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hRHS]
  have hLHS :
      (∑ m ∈ roughPartitions m₀ y, partWeightRaw m.parts *
          ∑ s : Finset ↥(partLabels m.parts),
            f (s.val.map fun x => x.1.1) * g (sᶜ.val.map fun x => x.1.1)) =
      ∑ z ∈ (roughPartitions m₀ y).sigma (fun m => (Finset.univ : Finset (Finset ↥(partLabels m.parts)))),
        partWeightRaw z.1.parts * (f (z.2.val.map fun x => x.1.1) * g (z.2ᶜ.val.map fun x => x.1.1)) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun m _ => Finset.mul_sum ..
  rw [hLHS]
  let proj (z : Σ m : Nat.Partition m₀, Finset ↥(partLabels m.parts)) :
      Σ d : ℕ, Nat.Partition d × Nat.Partition (m₀ - d) :=
    let m₁ : Multiset ℕ := z.2.val.map fun x => x.1.1
    let m₂ : Multiset ℕ := z.2ᶜ.val.map fun x => x.1.1
    have hsum_all : m₁ + m₂ = z.1.parts := proj_partLabels_add_compl z.1.parts z.2
    have hsum_d : m₁.sum + m₂.sum = m₀ := by rw [← Multiset.sum_add, hsum_all, z.1.parts_sum]
    ⟨m₁.sum,
      ⟨m₁, fun hx => z.1.parts_pos (hsum_all ▸ Multiset.mem_add.mpr (Or.inl hx)), rfl⟩,
      ⟨m₂, fun hx => z.1.parts_pos (hsum_all ▸ Multiset.mem_add.mpr (Or.inr hx)), by omega⟩⟩
  let S_L := (roughPartitions m₀ y).sigma (fun m => (Finset.univ : Finset (Finset ↥(partLabels m.parts))))
  let S_R := (Finset.range (m₀ + 1)).sigma (fun d => roughPartitions d y ×ˢ roughPartitions (m₀ - d) y)
  have hmaps : ∀ z ∈ S_L, proj z ∈ S_R := fun z hz => by
    have hm := mem_roughPartitions.mp (Finset.mem_sigma.mp hz).1
    let m₁ : Multiset ℕ := z.2.val.map fun x => x.1.1
    let m₂ : Multiset ℕ := z.2ᶜ.val.map fun x => x.1.1
    have hsum_all : m₁ + m₂ = z.1.parts := proj_partLabels_add_compl z.1.parts z.2
    have hsum_le : m₁.sum ≤ m₀ := by
      have : m₁.sum + m₂.sum = m₀ := by rw [← Multiset.sum_add, hsum_all, z.1.parts_sum]
      omega
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsum_le),
      Finset.mem_product.mpr ⟨mem_roughPartitions.mpr fun j hj => ?_,
        mem_roughPartitions.mpr fun j hj => ?_⟩⟩
    · rcases Multiset.mem_map.mp hj with ⟨x, _, rfl⟩; exact hm x.1.1 (mem_partLabels.mp x.2).1
    · rcases Multiset.mem_map.mp hj with ⟨x, _, rfl⟩; exact hm x.1.1 (mem_partLabels.mp x.2).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun w hw => ?_
  rcases w with ⟨d, p₁, p₂⟩
  have hd_le : d ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hw).1)
  have hp1 := mem_roughPartitions.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hw).2).1
  have hp2 := mem_roughPartitions.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hw).2).2
  let mTot : Nat.Partition m₀ := ⟨p₁.parts + p₂.parts,
    fun hi => by rcases Multiset.mem_add.mp hi with h | h; exact p₁.parts_pos h; exact p₂.parts_pos h,
    by rw [Multiset.sum_add, p₁.parts_sum, p₂.parts_sum]; omega⟩
  have hmTot_mem : mTot ∈ roughPartitions m₀ y := mem_roughPartitions.mpr fun j hj => by
    rcases Multiset.mem_add.mp hj with h | h; exact hp1 j h; exact hp2 j h
  have hproj_fst : ∀ z : Σ m : Nat.Partition m₀, Finset ↥(partLabels m.parts),
      proj z = ⟨d, p₁, p₂⟩ → z.1 = mTot := fun z hpr => by
    have hp_eq : (proj z).2.1.parts + (proj z).2.2.parts = p₁.parts + p₂.parts := by cases hpr; rfl
    exact Nat.Partition.ext ((proj_partLabels_add_compl z.1.parts z.2).symm.trans hp_eq)
  have hfib_card :
      (S_L.filter fun z => proj z = ⟨d, p₁, p₂⟩).card =
        ∏ j ∈ mTot.parts.toFinset, Nat.choose (mTot.parts.count j) (p₁.parts.count j) := by
    rw [← card_partLabels_subsets_with_multiset mTot.parts p₁.parts (Multiset.le_add_right _ _)]
    refine Finset.card_bij
      (fun z hz => cast (congrArg (fun m : Nat.Partition m₀ => Finset ↥(partLabels m.parts))
        (hproj_fst z (Finset.mem_filter.mp hz).2)) z.2)
      ?_ ?_ ?_
    · intro z hz
      have hpr := (Finset.mem_filter.mp hz).2
      have hmEq := hproj_fst z hpr
      rcases z with ⟨m, s⟩; dsimp only at hmEq hpr ⊢; subst hmEq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (proj ⟨mTot, s⟩).2.1.parts = p₁.parts
      have : ∀ {a b : Σ k : ℕ, Nat.Partition k × Nat.Partition (m₀ - k)},
          a = b → a.2.1.parts = b.2.1.parts := by rintro a _ rfl; rfl
      exact this hpr
    · intro z₁ hz₁ z₂ hz₂ hEq
      have hm1 := hproj_fst z₁ (Finset.mem_filter.mp hz₁).2
      have hm2 := hproj_fst z₂ (Finset.mem_filter.mp hz₂).2
      rcases z₁ with ⟨m₁, s₁⟩; rcases z₂ with ⟨m₂, s₂⟩
      dsimp only at hm1 hm2 hEq; subst hm1; subst hm2; simpa using hEq
    · intro s hs
      have hmap : s.val.map (fun x => x.1.1) = p₁.parts := (Finset.mem_filter.mp hs).2
      have hsum_all := proj_partLabels_add_compl mTot.parts s
      have hmap2 : sᶜ.val.map (fun x => x.1.1) = p₂.parts := by rw [hmap] at hsum_all; exact add_left_cancel hsum_all
      have hpr : proj ⟨mTot, s⟩ = ⟨d, p₁, p₂⟩ := by
        have hd_eq : (s.val.map fun x => x.1.1).sum = d := by rw [hmap, p₁.parts_sum]
        have hS : ∀ (d' : ℕ) (_ : d' = d) (q₁ : Nat.Partition d') (q₂ : Nat.Partition (m₀ - d')),
            q₁.parts = p₁.parts → q₂.parts = p₂.parts →
            (⟨d', q₁, q₂⟩ : Σ k : ℕ, Nat.Partition k × Nat.Partition (m₀ - k)) = ⟨d, p₁, p₂⟩ := by
          rintro d' rfl q₁ q₂ hq1 hq2; congr 1; exact Prod.ext (Nat.Partition.ext hq1) (Nat.Partition.ext hq2)
        exact hS _ hd_eq _ _ hmap hmap2
      exact ⟨⟨mTot, s⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_sigma.mpr ⟨hmTot_mem, Finset.mem_univ _⟩, hpr⟩, by simp⟩
  have hconst : ∀ z ∈ S_L.filter (fun z => proj z = ⟨d, p₁, p₂⟩),
      partWeightRaw z.1.parts * (f (z.2.val.map fun x => x.1.1) * g (z.2ᶜ.val.map fun x => x.1.1)) =
      partWeightRaw mTot.parts * (f p₁.parts * g p₂.parts) := by
    intro z hz
    have hpr := (Finset.mem_filter.mp hz).2
    have hmEq : z.1.parts = mTot.parts := congrArg Nat.Partition.parts (hproj_fst z hpr)
    have h1 : (z.2.val.map fun x => x.1.1) = p₁.parts := by
      have : ∀ {a b : Σ k : ℕ, Nat.Partition k × Nat.Partition (m₀ - k)},
          a = b → a.2.1.parts = b.2.1.parts := by rintro a _ rfl; rfl
      exact this hpr
    have h2 : (z.2ᶜ.val.map fun x => x.1.1) = p₂.parts := by
      have : ∀ {a b : Σ k : ℕ, Nat.Partition k × Nat.Partition (m₀ - k)},
          a = b → a.2.2.parts = b.2.2.parts := by rintro a _ rfl; rfl
      exact this hpr
    exact congrArg₂ (fun a b => a * b) (congrArg partWeightRaw hmEq) (congrArg₂ (fun a b => f a * g b) h1 h2)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card, Nat.cast_prod]
  have hmul := partWeightRaw_add_mul_choose p₁.parts p₂.parts
  change partWeightRaw mTot.parts *
      (∏ j ∈ mTot.parts.toFinset, (Nat.choose (mTot.parts.count j) (p₁.parts.count j) : ℝ)) =
    partWeightRaw p₁.parts * partWeightRaw p₂.parts at hmul
  calc (∏ j ∈ mTot.parts.toFinset, (Nat.choose (mTot.parts.count j) (p₁.parts.count j) : ℝ)) *
          (partWeightRaw mTot.parts * (f p₁.parts * g p₂.parts))
      = (partWeightRaw mTot.parts *
          ∏ j ∈ mTot.parts.toFinset, (Nat.choose (mTot.parts.count j) (p₁.parts.count j) : ℝ)) *
          (f p₁.parts * g p₂.parts) := by ring
    _ = partWeightRaw p₁.parts * partWeightRaw p₂.parts * (f p₁.parts * g p₂.parts) := by rw [hmul]

private theorem sdiff_union_sdiff_eq {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (A ∪ C) \ (B ∪ C) = A ∧ (B ∪ C) \ (A ∪ C) = B ∧ (A ∪ C) ∩ (B ∪ C) = C := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hA | hC, hnot⟩
      · exact hA
      · exact absurd (Or.inr hC) hnot
    · intro hA
      exact ⟨Or.inl hA, fun h => h.elim (Finset.disjoint_left.mp hAB hA) (Finset.disjoint_left.mp hAC hA)⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hB | hC, hnot⟩
      · exact hB
      · exact absurd (Or.inr hC) hnot
    · intro hB
      exact ⟨Or.inl hB, fun h => h.elim (Finset.disjoint_right.mp hAB hB) (Finset.disjoint_left.mp hBC hB)⟩
  · ext x; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hA | hC, hB | hC'⟩
      · exact absurd hB (Finset.disjoint_left.mp hAB hA)
      · exact hC'
      · exact hC
      · exact hC
    · intro hC; exact ⟨Or.inr hC, Or.inr hC⟩

private theorem card_partLabelsCompl_fiber (m : Multiset ℕ) (S : Finset ↥(partLabels m)) (d : ℕ) :
    (Sᶜ.filter fun x => x.1.1 = d).card = (Sᶜ.val.map fun x => x.1.1).count d := by
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  change (Sᶜ.val.filter fun x => x.1.1 = d).card = (Sᶜ.val.filter fun x => d = x.1.1).card
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

private theorem exists_partLabelsComplEquiv (m : Multiset ℕ) (S : Finset ↥(partLabels m)) :
    ∃ e : ↥Sᶜ ≃ ↥(partLabels (Sᶜ.val.map fun x => x.1.1)), ∀ x : ↥Sᶜ, (e x).1.1 = x.1.1.1 := by
  let mc : Multiset ℕ := Sᶜ.val.map fun x => x.1.1
  let A (d : ℕ) : Finset ↥(partLabels m) := Sᶜ.filter fun x => x.1.1 = d
  let ef (d : ℕ) : ↥(A d) ≃ Fin (mc.count d) :=
    (A d).equivFinOfCardEq (card_partLabelsCompl_fiber m S d)
  let g : ↥Sᶜ → ↥(partLabels mc) := fun x =>
    ⟨(x.1.1.1, (ef x.1.1.1 ⟨x.1, Finset.mem_filter.mpr ⟨x.2, rfl⟩⟩).val),
      mem_partLabels.mpr ⟨Multiset.mem_map.mpr ⟨x.1, x.2, rfl⟩,
        (ef x.1.1.1 ⟨x.1, Finset.mem_filter.mpr ⟨x.2, rfl⟩⟩).isLt⟩⟩
  let gInv : ↥(partLabels mc) → ↥Sᶜ := fun y =>
    let z := (ef y.1.1).symm ⟨y.1.2, (mem_partLabels.mp y.2).2⟩
    ⟨z.1, (Finset.mem_filter.mp z.2).1⟩
  refine ⟨⟨g, gInv, fun x => ?_, fun y => ?_⟩, fun _ => rfl⟩
  · dsimp only [g, gInv]
    refine Subtype.ext ?_
    change ((ef x.1.1.1).symm (ef x.1.1.1 ⟨x.1, Finset.mem_filter.mpr ⟨x.2, rfl⟩⟩)).1 = x.1
    rw [(ef x.1.1.1).symm_apply_apply]
  · dsimp only [g, gInv]
    let z := (ef y.1.1).symm ⟨y.1.2, (mem_partLabels.mp y.2).2⟩
    have hdeg : z.1.1.1 = y.1.1 := (Finset.mem_filter.mp z.2).2
    have hstep : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (w : ↥(A d₁)),
        (ef d₁ w).val = (ef d₂ ⟨w.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp w.2).1,
          (Finset.mem_filter.mp w.2).2.trans hd⟩⟩).val := by
      rintro d₁ _ rfl w; rfl
    apply Subtype.ext; dsimp only
    exact Prod.ext hdeg (by
      change (ef z.1.1.1 ⟨z.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp z.2).1, rfl⟩⟩).val = y.1.2
      rw [hstep _ _ hdeg ⟨z.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp z.2).1, rfl⟩⟩]
      exact congrArg Fin.val ((ef y.1.1).apply_symm_apply ⟨y.1.2, (mem_partLabels.mp y.2).2⟩))

private noncomputable def partLabelsComplEquiv (m : Multiset ℕ) (S : Finset ↥(partLabels m)) :
    ↥Sᶜ ≃ ↥(partLabels (Sᶜ.val.map fun x => x.1.1)) :=
  (exists_partLabelsComplEquiv m S).choose

private theorem partLabelsComplEquiv_deg (m : Multiset ℕ) (S : Finset ↥(partLabels m)) (x : ↥Sᶜ) :
    (partLabelsComplEquiv m S x).1.1 = x.1.1.1 :=
  (exists_partLabelsComplEquiv m S).choose_spec x

set_option maxHeartbeats 1600000 in
/-- **Exact `(A, B, C)` Second-Moment Formula for the `y`-Rough Selberg Weight**:
`∑_{m ∈ roughPartitions m₀ y} partWeightRaw m.parts * L_{r,y}(m.parts)²`
equals `(S_y r)⁻² * ∑_{c=0}^r p_y(c) * ∑_{a=0}^{r-c} ∑_{b=0}^{r-c} q_y(a) q_y(b) S_y(r-c-a) S_y(r-c-b) p_y(m₀ - a - b - c)`! -/
theorem roughSelberg_second_moment_eq (y r m₀ : ℕ) :
    (∑ m ∈ roughPartitions m₀ y, partWeightRaw m.parts * (roughSelbergWeight y r m.parts) ^ 2) =
      (roughCumMass y r)⁻¹ ^ 2 *
        ∑ c ∈ Finset.range (r + 1), roughPartMass y c *
          ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
            if a + b + c ≤ m₀
            then signedRoughPartMass y a * signedRoughPartMass y b *
              roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
              roughPartMass y (m₀ - a - b - c)
            else 0 := by
  have htriple : ∀ a b c : ℕ,
      (∑ m ∈ roughPartitions m₀ y, partWeightRaw m.parts *
        ∑ s₁ : Finset ↥(partLabels m.parts), ∑ s₂ : Finset ↥(partLabels m.parts),
          if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
          then mobiusSign s₁ * mobiusSign s₂ else 0) =
      if a + b + c ≤ m₀
      then signedRoughPartMass y a * signedRoughPartMass y b * roughPartMass y c *
        roughPartMass y (m₀ - a - b - c)
      else 0 := by
    intro a b c
    let fA (t : Multiset ℕ) : ℝ := if t.sum = a then (-1 : ℝ) ^ t.card else 0
    let fB (t : Multiset ℕ) : ℝ := if t.sum = b then (-1 : ℝ) ^ t.card else 0
    let fC (t : Multiset ℕ) : ℝ := if t.sum = c then 1 else 0
    let g2 (t : Multiset ℕ) : ℝ :=
      ∑ C : Finset ↥(partLabels t), fC (C.val.map fun x => x.1.1)
    let g1 (t : Multiset ℕ) : ℝ :=
      ∑ B : Finset ↥(partLabels t), fB (B.val.map fun x => x.1.1) * g2 (Bᶜ.val.map fun x => x.1.1)
    have hsplit_inner : ∀ m : Multiset ℕ,
        (∑ s₁ : Finset ↥(partLabels m), ∑ s₂ : Finset ↥(partLabels m),
          if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
          then mobiusSign s₁ * mobiusSign s₂ else 0) =
        ∑ A : Finset ↥(partLabels m), fA (A.val.map fun x => x.1.1) * g1 (Aᶜ.val.map fun x => x.1.1) := by
      intro m
      have hcard_disj : ∀ A B C : Finset ↥(partLabels m),
          Disjoint A B → Disjoint A C → Disjoint B C →
          mobiusSign (A ∪ C) * mobiusSign (B ∪ C) = (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card := by
        intro A B C _ hAC hBC
        unfold mobiusSign
        rw [Finset.card_union_of_disjoint hAC, Finset.card_union_of_disjoint hBC, pow_add, pow_add]
        have hsq : ((-1 : ℝ) ^ C.card) * ((-1 : ℝ) ^ C.card) = 1 := by
          rw [← mul_pow]; norm_num
        linear_combination (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card * hsq
      have hrew_sum :
          (∑ s₁ : Finset ↥(partLabels m), ∑ s₂ : Finset ↥(partLabels m),
            if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
            then mobiusSign s₁ * mobiusSign s₂ else 0) =
          ∑ A : Finset ↥(partLabels m), ∑ B : Finset ↥(partLabels m), ∑ C : Finset ↥(partLabels m),
            if Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
                (∑ x ∈ A, x.1.1) = a ∧ (∑ x ∈ B, x.1.1) = b ∧ (∑ x ∈ C, x.1.1) = c
            then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card else 0 := by
        let P : Finset (Finset ↥(partLabels m) × Finset ↥(partLabels m)) := Finset.univ
        let Q : Finset (Finset ↥(partLabels m) × Finset ↥(partLabels m) × Finset ↥(partLabels m)) := Finset.univ
        rw [show (∑ s₁ : Finset ↥(partLabels m), ∑ s₂ : Finset ↥(partLabels m),
            if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
            then mobiusSign s₁ * mobiusSign s₂ else 0) =
          ∑ p ∈ P.filter (fun p =>
            (∑ x ∈ p.1 \ p.2, x.1.1) = a ∧ (∑ x ∈ p.2 \ p.1, x.1.1) = b ∧ (∑ x ∈ p.1 ∩ p.2, x.1.1) = c),
            mobiusSign p.1 * mobiusSign p.2 by simp only [P, Finset.sum_filter, Fintype.sum_prod_type]]
        rw [show (∑ A : Finset ↥(partLabels m), ∑ B : Finset ↥(partLabels m), ∑ C : Finset ↥(partLabels m),
            if Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
                (∑ x ∈ A, x.1.1) = a ∧ (∑ x ∈ B, x.1.1) = b ∧ (∑ x ∈ C, x.1.1) = c
            then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card else 0) =
          ∑ t ∈ Q.filter (fun t =>
            Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 ∧
            (∑ x ∈ t.1, x.1.1) = a ∧ (∑ x ∈ t.2.1, x.1.1) = b ∧ (∑ x ∈ t.2.2, x.1.1) = c),
            (-1 : ℝ) ^ t.1.card * (-1 : ℝ) ^ t.2.1.card by simp only [Q, Finset.sum_filter, Fintype.sum_prod_type]]
        refine Finset.sum_nbij'
          (fun p => (p.1 \ p.2, p.2 \ p.1, p.1 ∩ p.2))
          (fun t => (t.1 ∪ t.2.2, t.2.1 ∪ t.2.2)) ?_ ?_ ?_ ?_ ?_
        · intro ⟨s₁, s₂⟩ hp
          have ⟨ha, hb, hc⟩ := (Finset.mem_filter.mp hp).2
          have hdisj : Disjoint (s₁ \ s₂) (s₂ \ s₁) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
          have hdisj1 : Disjoint (s₁ \ s₂) (s₁ ∩ s₂) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have hdisj2 : Disjoint (s₂ \ s₁) (s₁ ∩ s₂) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj, hdisj1, hdisj2, ha, hb, hc⟩
        · intro ⟨A, B, C⟩ ht
          have ⟨hAB, hAC, hBC, ha, hb, hc⟩ := (Finset.mem_filter.mp ht).2
          have ⟨h1, h2, h3⟩ := sdiff_union_sdiff_eq hAB hAC hBC
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1]; exact ha, by rw [h2]; exact hb, by rw [h3]; exact hc⟩
        · intro ⟨s₁, s₂⟩ _
          exact Prod.ext (Finset.sdiff_union_inter s₁ s₂)
            (by rw [Finset.inter_comm]; exact Finset.sdiff_union_inter s₂ s₁)
        · intro ⟨A, B, C⟩ ht
          have ⟨hAB, hAC, hBC, _⟩ := (Finset.mem_filter.mp ht).2
          have ⟨h1, h2, h3⟩ := sdiff_union_sdiff_eq hAB hAC hBC
          exact Prod.ext h1 (Prod.ext h2 h3)
        · intro ⟨s₁, s₂⟩ _
          have h1 : (s₁ \ s₂) ∪ (s₁ ∩ s₂) = s₁ := Finset.sdiff_union_inter s₁ s₂
          have h2 : (s₂ \ s₁) ∪ (s₁ ∩ s₂) = s₂ := by
            rw [Finset.inter_comm]; exact Finset.sdiff_union_inter s₂ s₁
          have hdisj : Disjoint (s₁ \ s₂) (s₂ \ s₁) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
          have hdisj1 : Disjoint (s₁ \ s₂) (s₁ ∩ s₂) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
          have hdisj2 : Disjoint (s₂ \ s₁) (s₁ ∩ s₂) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
          have := hcard_disj (s₁ \ s₂) (s₂ \ s₁) (s₁ ∩ s₂) hdisj hdisj1 hdisj2
          rwa [h1, h2] at this
      rw [hrew_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hcard_eq : ∀ s : Finset ↥(partLabels m), (s.val.map fun x => x.1.1).card = s.card :=
        fun s => Multiset.card_map _ _
      have hsum_eq : ∀ s : Finset ↥(partLabels m), (s.val.map fun x => x.1.1).sum = ∑ x ∈ s, x.1.1 :=
        fun _ => rfl
      let m1 : Multiset ℕ := Aᶜ.val.map fun x => x.1.1
      let e1 : ↥Aᶜ ≃ ↥(partLabels m1) := partLabelsComplEquiv m A
      have he1_deg : ∀ x : ↥Aᶜ, (e1 x).1.1 = x.1.1.1 := partLabelsComplEquiv_deg m A
      -- Transport `(B, C)` subsets of `Aᶜ` to `(B', C')` subsets of `partLabels m1`.
      have hBC_sum :
          (∑ B : Finset ↥(partLabels m), ∑ C : Finset ↥(partLabels m),
            if Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
                (∑ x ∈ A, x.1.1) = a ∧ (∑ x ∈ B, x.1.1) = b ∧ (∑ x ∈ C, x.1.1) = c
            then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card else 0) =
          fA (A.val.map fun x => x.1.1) *
            ∑ B' : Finset ↥(partLabels m1), ∑ C' : Finset ↥(partLabels m1),
              if Disjoint B' C' then fB (B'.val.map fun x => x.1.1) * fC (C'.val.map fun x => x.1.1) else 0 := by
        dsimp only [fA]; rw [hsum_eq A, hcard_eq A]
        by_cases ha : (∑ x ∈ A, x.1.1) = a
        · rw [ite_eq_left ha]
          have hLHS_r :
              (∑ B : Finset ↥(partLabels m), ∑ C : Finset ↥(partLabels m),
                if Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
                    (∑ x ∈ A, x.1.1) = a ∧ (∑ x ∈ B, x.1.1) = b ∧ (∑ x ∈ C, x.1.1) = c
                then (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card else 0) =
              (-1 : ℝ) ^ A.card * ∑ B : Finset ↥(partLabels m), ∑ C : Finset ↥(partLabels m),
                if Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
                then fB (B.val.map fun x => x.1.1) * fC (C.val.map fun x => x.1.1) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun C _ => ?_
            dsimp only [fB, fC]; rw [hsum_eq B, hsum_eq C, hcard_eq B]
            by_cases hd : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C <;>
              by_cases hb : (∑ x ∈ B, x.1.1) = b <;> by_cases hc : (∑ x ∈ C, x.1.1) = c <;>
              simp [ha, hd, hb, hc]
          rw [hLHS_r]; congr 1
          let lift1 (S : Finset ↥(partLabels m1)) : Finset ↥(partLabels m) :=
            S.map ⟨fun y => (e1.symm y).1, fun y₁ y₂ h => e1.symm.injective (Subtype.ext h)⟩
          let drop1 (T : Finset ↥(partLabels m)) : Finset ↥(partLabels m1) :=
            (Aᶜ.attach.filter fun x => x.1 ∈ T).map e1.toEmbedding
          have hsub1 : ∀ S, Disjoint A (lift1 S) := fun S =>
            Finset.disjoint_left.mpr fun x hxA hxS => by
              obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxS
              exact (Finset.mem_compl.mp (e1.symm y).2) hxA
          have hdl1 : ∀ S, drop1 (lift1 S) = S := fun S => by
            ext y; simp only [drop1, lift1, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
              have hxe : x = e1.symm z := Subtype.ext hzx.symm
              rw [hxe, e1.apply_symm_apply]; exact hz
            · intro hy; exact ⟨e1.symm y, ⟨y, hy, rfl⟩, e1.apply_symm_apply y⟩
          have hld1 : ∀ T, Disjoint A T → lift1 (drop1 T) = T := fun T hAT => by
            ext x; simp only [drop1, lift1, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨y, ⟨z, hzT, hzy⟩, hyx⟩
              have h1 : (e1.symm (e1 z)).1 = x := by rw [← hzy] at hyx; exact hyx
              rw [e1.symm_apply_apply] at h1
              rwa [← h1]
            · intro hxT
              have hxC : x ∈ Aᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hAT hxT)
              exact ⟨e1 ⟨x, hxC⟩, ⟨⟨x, hxC⟩, hxT, rfl⟩, congrArg Subtype.val (e1.symm_apply_apply ⟨x, hxC⟩)⟩
          have hmult1 : ∀ S, (lift1 S).val.map (fun x => x.1.1) = S.val.map (fun y => y.1.1) := fun S => by
            dsimp only [lift1]; rw [Finset.map_val, Multiset.map_map]
            refine Multiset.map_congr rfl fun y _ => ?_
            have := he1_deg (e1.symm y); rw [e1.apply_symm_apply] at this; exact this.symm
          have hdisj1 : ∀ S₁ S₂, Disjoint (lift1 S₁) (lift1 S₂) ↔ Disjoint S₁ S₂ := fun S₁ S₂ => by
            simp only [Finset.disjoint_left, lift1, Finset.mem_map]
            constructor
            · intro h y hy1 hy2; exact h ⟨y, hy1, rfl⟩ ⟨y, hy2, rfl⟩
            · rintro h x ⟨y1, hy1, rfl⟩ ⟨y2, hy2, hEq⟩
              exact h hy1 (e1.symm.injective (Subtype.ext hEq) ▸ hy2)
          have hL_eq : (∑ B : Finset ↥(partLabels m), ∑ C : Finset ↥(partLabels m),
                if Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
                then fB (B.val.map fun x => x.1.1) * fC (C.val.map fun x => x.1.1) else 0) =
              ∑ p ∈ (Finset.univ : Finset (Finset ↥(partLabels m) × Finset ↥(partLabels m))).filter
                  (fun p => Disjoint A p.1 ∧ Disjoint A p.2 ∧ Disjoint p.1 p.2),
                fB (p.1.val.map fun x => x.1.1) * fC (p.2.val.map fun x => x.1.1) := by
            rw [Finset.sum_filter, Fintype.sum_prod_type]
          have hR_eq : (∑ q ∈ (Finset.univ : Finset (Finset ↥(partLabels m1) × Finset ↥(partLabels m1))).filter
                  (fun q => Disjoint q.1 q.2),
                fB (q.1.val.map fun x => x.1.1) * fC (q.2.val.map fun x => x.1.1)) =
              ∑ B' : Finset ↥(partLabels m1), ∑ C' : Finset ↥(partLabels m1),
                if Disjoint B' C' then fB (B'.val.map fun x => x.1.1) * fC (C'.val.map fun x => x.1.1) else 0 := by
            rw [Finset.sum_filter, Fintype.sum_prod_type]
          rw [hL_eq]
          calc (∑ p ∈ (Finset.univ : Finset (Finset ↥(partLabels m) × Finset ↥(partLabels m))).filter
                    (fun p => Disjoint A p.1 ∧ Disjoint A p.2 ∧ Disjoint p.1 p.2),
                  fB (p.1.val.map fun x => x.1.1) * fC (p.2.val.map fun x => x.1.1))
              = ∑ q ∈ (Finset.univ : Finset (Finset ↥(partLabels m1) × Finset ↥(partLabels m1))).filter
                    (fun q => Disjoint q.1 q.2),
                  fB (q.1.val.map fun x => x.1.1) * fC (q.2.val.map fun x => x.1.1) := by
                refine Finset.sum_nbij'
                  (fun p => (drop1 p.1, drop1 p.2))
                  (fun q => (lift1 q.1, lift1 q.2)) ?_ ?_ ?_ ?_ ?_
                · intro ⟨B, C⟩ hp
                  have ⟨hAB, hAC, hBC⟩ := (Finset.mem_filter.mp hp).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (hdisj1 _ _).mp (by rwa [hld1 B hAB, hld1 C hAC])⟩
                · intro ⟨B', C'⟩ hq
                  have hBC := (Finset.mem_filter.mp hq).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub1 B', hsub1 C', (hdisj1 _ _).mpr hBC⟩
                · intro ⟨B, C⟩ hp
                  have ⟨hAB, hAC, _⟩ := (Finset.mem_filter.mp hp).2
                  exact Prod.ext (hld1 B hAB) (hld1 C hAC)
                · intro ⟨B', C'⟩ _; exact Prod.ext (hdl1 B') (hdl1 C')
                · intro ⟨B, C⟩ hp
                  have ⟨hAB, hAC, _⟩ := (Finset.mem_filter.mp hp).2
                  rw [← hmult1 (drop1 B), ← hmult1 (drop1 C), hld1 B hAB, hld1 C hAC]
            _ = ∑ B' : Finset ↥(partLabels m1), ∑ C' : Finset ↥(partLabels m1),
                  if Disjoint B' C' then fB (B'.val.map fun x => x.1.1) * fC (C'.val.map fun x => x.1.1) else 0 :=
                hR_eq.trans (Finset.sum_congr rfl fun B' _ => Finset.sum_congr rfl fun C' _ => by
                  by_cases h : Disjoint B' C' <;> simp [h])
        · rw [ite_eq_right ha, zero_mul]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            ite_eq_right fun h => ha h.2.2.2.1
      rw [hBC_sum]; congr 1
      dsimp only [g1, g2]
      refine Finset.sum_congr rfl fun B' _ => ?_
      rw [Finset.mul_sum]
      let m2 : Multiset ℕ := B'ᶜ.val.map fun x => x.1.1
      let e2 : ↥B'ᶜ ≃ ↥(partLabels m2) := partLabelsComplEquiv m1 B'
      have he2_deg : ∀ x : ↥B'ᶜ, (e2 x).1.1 = x.1.1.1 := partLabelsComplEquiv_deg m1 B'
      let lift2 (S : Finset ↥(partLabels m2)) : Finset ↥(partLabels m1) :=
        S.map ⟨fun y => (e2.symm y).1, fun y₁ y₂ h => e2.symm.injective (Subtype.ext h)⟩
      let drop2 (T : Finset ↥(partLabels m1)) : Finset ↥(partLabels m2) :=
        (B'ᶜ.attach.filter fun x => x.1 ∈ T).map e2.toEmbedding
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' drop2 lift2 ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.disjoint_left.mpr fun x hxB hxS => by
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxS
            exact (Finset.mem_compl.mp (e2.symm y).2) hxB⟩
      · intro C' hC'
        have hBC := (Finset.mem_filter.mp hC').2
        ext x; simp only [drop2, lift2, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, ⟨z, hzC, rfl⟩, rfl⟩
          change (e2.symm (e2 z)).1 ∈ C'
          rw [e2.symm_apply_apply]; exact hzC
        · intro hxC
          have hxC' : x ∈ B'ᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hBC hxC)
          exact ⟨e2 ⟨x, hxC'⟩, ⟨⟨x, hxC'⟩, hxC, rfl⟩, congrArg Subtype.val (e2.symm_apply_apply ⟨x, hxC'⟩)⟩
      · intro S _
        ext y; simp only [drop2, lift2, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
          have hxe : x = e2.symm z := Subtype.ext hzx.symm
          rw [hxe, e2.apply_symm_apply]; exact hz
        · intro hy; exact ⟨e2.symm y, ⟨y, hy, rfl⟩, e2.apply_symm_apply y⟩
      · intro C' hC'
        have hBC := (Finset.mem_filter.mp hC').2
        have hld : lift2 (drop2 C') = C' := by
          ext x; simp only [drop2, lift2, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨y, ⟨z, hzC, rfl⟩, rfl⟩
            change (e2.symm (e2 z)).1 ∈ C'
            rw [e2.symm_apply_apply]; exact hzC
          · intro hxC
            have hxC' : x ∈ B'ᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hBC hxC)
            exact ⟨e2 ⟨x, hxC'⟩, ⟨⟨x, hxC'⟩, hxC, rfl⟩, congrArg Subtype.val (e2.symm_apply_apply ⟨x, hxC'⟩)⟩
        have hmult2 : (lift2 (drop2 C')).val.map (fun x => x.1.1) = (drop2 C').val.map (fun y => y.1.1) := by
          dsimp only [lift2]; rw [Finset.map_val, Multiset.map_map]
          refine Multiset.map_congr rfl fun y _ => ?_
          have := he2_deg (e2.symm y); rw [e2.apply_symm_apply] at this; exact this.symm
        rw [← hmult2, hld]
    have hsingle_signed : ∀ d k : ℕ,
        (∑ p ∈ roughPartitions d y, partWeightRaw p.parts * (if p.parts.sum = k then (-1 : ℝ) ^ p.parts.card else 0)) =
        if d = k then signedRoughPartMass y k else 0 := fun d k => by
      by_cases h : d = k
      · subst h; rw [ite_eq_left rfl]; unfold signedRoughPartMass signedPartMass roughPartitions
        exact Finset.sum_congr rfl fun p _ => by rw [p.parts_sum, ite_eq_left rfl, mul_comm]
      · rw [ite_eq_right h]
        exact Finset.sum_eq_zero fun p _ => by rw [p.parts_sum, ite_eq_right h, mul_zero]
    have hsingle_unsigned : ∀ d k : ℕ,
        (∑ p ∈ roughPartitions d y, partWeightRaw p.parts * (if p.parts.sum = k then (1 : ℝ) else 0)) =
        if d = k then roughPartMass y k else 0 := fun d k => by
      by_cases h : d = k
      · subst h; rw [ite_eq_left rfl]; unfold roughPartMass partMass roughPartitions
        exact Finset.sum_congr rfl fun p _ => by rw [p.parts_sum, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right h]
        exact Finset.sum_eq_zero fun p _ => by rw [p.parts_sum, ite_eq_right h, mul_zero]
    have hsingle_one : ∀ d : ℕ,
        (∑ p ∈ roughPartitions d y, partWeightRaw p.parts * (1 : ℝ)) = roughPartMass y d := fun d => by
      unfold roughPartMass partMass roughPartitions; simp
    have hstep1 : ∀ m₁ : ℕ,
        (∑ p ∈ roughPartitions m₁ y, partWeightRaw p.parts * g1 p.parts) =
        if b + c ≤ m₁
        then signedRoughPartMass y b * roughPartMass y c * roughPartMass y (m₁ - b - c)
        else 0 := fun m₁ => by
      dsimp only [g1]; rw [roughPartitions_split_mul m₁ y fB g2]
      dsimp only [fB]; simp_rw [hsingle_signed]
      by_cases hbc : b + c ≤ m₁
      · rw [ite_eq_left hbc, Finset.sum_eq_single b]
        · rw [ite_eq_left rfl]
          have hstep2 : (∑ p ∈ roughPartitions (m₁ - b) y, partWeightRaw p.parts * g2 p.parts) =
              roughPartMass y c * roughPartMass y (m₁ - b - c) := by
            have hrew : ∀ p : Nat.Partition (m₁ - b), g2 p.parts =
                ∑ C : Finset ↥(partLabels p.parts),
                  fC (C.val.map fun x => x.1.1) * (1 : ℝ) := fun p => by
              dsimp only [g2]; simp
            simp_rw [hrew]
            rw [roughPartitions_split_mul (m₁ - b) y fC (fun _ => 1)]
            dsimp only [fC]; simp_rw [hsingle_unsigned, hsingle_one]
            rw [Finset.sum_eq_single c]
            · rw [ite_eq_left rfl]
            · intro j _ hne; rw [ite_eq_right hne, zero_mul]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          rw [hstep2]; ring
        · intro j _ hne; rw [ite_eq_right hne, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hbc]
        refine Finset.sum_eq_zero fun j hj => ?_
        by_cases hjb : j = b
        · subst hjb; rw [ite_eq_left rfl]
          have hstep2 : (∑ p ∈ roughPartitions (m₁ - j) y, partWeightRaw p.parts * g2 p.parts) = 0 := by
            have hrew : ∀ p : Nat.Partition (m₁ - j), g2 p.parts =
                ∑ C : Finset ↥(partLabels p.parts),
                  fC (C.val.map fun x => x.1.1) * (1 : ℝ) := fun p => by
              dsimp only [g2]; simp
            simp_rw [hrew]
            rw [roughPartitions_split_mul (m₁ - j) y fC (fun _ => 1)]
            dsimp only [fC]; simp_rw [hsingle_unsigned, hsingle_one]
            exact Finset.sum_eq_zero fun d hd => by
              have := Finset.mem_range.mp hd
              have := Finset.mem_range.mp hj
              rw [ite_eq_right (by omega), zero_mul]
          rw [hstep2, mul_zero]
        · rw [ite_eq_right hjb, zero_mul]
    simp_rw [hsplit_inner]
    rw [roughPartitions_split_mul m₀ y fA g1]
    dsimp only [fA]; simp_rw [hsingle_signed, hstep1]
    by_cases habc : a + b + c ≤ m₀
    · rw [ite_eq_left habc, Finset.sum_eq_single a]
      · rw [ite_eq_left rfl, ite_eq_left (by omega), show m₀ - a - b - c = m₀ - (a + b + c) by omega]
        rw [show m₀ - (a + b + c) = m₀ - a - b - c by omega]; ring
      · intro j _ hne; rw [ite_eq_right hne, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right habc]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hja : j = a
      · subst hja; have hj' := Finset.mem_range.mp hj; rw [ite_eq_left rfl, ite_eq_right (by omega), mul_zero]
      · rw [ite_eq_right hja, zero_mul]
  -- Expand `(roughSelbergWeight y r m.parts)^2` by `(a, b, c) = (deg(s₁\s₂), deg(s₂\s₁), deg(s₁∩s₂))`.
  have hsq_exp : ∀ m : Multiset ℕ,
      (roughSelbergWeight y r m) ^ 2 = (roughCumMass y r)⁻¹ ^ 2 *
        ∑ c ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
          roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
            ∑ s₁ : Finset ↥(partLabels m), ∑ s₂ : Finset ↥(partLabels m),
              if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
              then mobiusSign s₁ * mobiusSign s₂ else 0 := fun m => by
    unfold roughSelbergWeight
    rw [mul_pow]; congr 1
    rw [sq, Finset.sum_mul_sum]
    have hdeg_split : ∀ s₁ s₂ : Finset ↥(partLabels m),
        (∑ x ∈ s₁, x.1.1) = (∑ x ∈ s₁ \ s₂, x.1.1) + (∑ x ∈ s₁ ∩ s₂, x.1.1) ∧
        (∑ x ∈ s₂, x.1.1) = (∑ x ∈ s₂ \ s₁, x.1.1) + (∑ x ∈ s₁ ∩ s₂, x.1.1) := fun s₁ s₂ => by
      constructor
      · rw [← Finset.sum_union (Finset.disjoint_iff_inter_eq_empty.mpr (by ext x; simp)),
            Finset.sdiff_union_inter]
      · rw [Finset.inter_comm s₁ s₂,
            ← Finset.sum_union (Finset.disjoint_iff_inter_eq_empty.mpr (by ext x; simp)),
            Finset.sdiff_union_inter]
    calc ∑ s₁ : Finset ↥(partLabels m), ∑ s₂ : Finset ↥(partLabels m),
          (if (∑ x ∈ s₁, x.1.1) ≤ r then mobiusSign s₁ * roughCumMass y (r - ∑ x ∈ s₁, x.1.1) else 0) *
          (if (∑ x ∈ s₂, x.1.1) ≤ r then mobiusSign s₂ * roughCumMass y (r - ∑ x ∈ s₂, x.1.1) else 0)
        = ∑ s₁ : Finset ↥(partLabels m), ∑ s₂ : Finset ↥(partLabels m),
            ∑ c ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
              roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
                (if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
                 then mobiusSign s₁ * mobiusSign s₂ else 0) := by
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
          obtain ⟨hd1, hd2⟩ := hdeg_split s₁ s₂
          set a₀ := ∑ x ∈ s₁ \ s₂, x.1.1
          set b₀ := ∑ x ∈ s₂ \ s₁, x.1.1
          set c₀ := ∑ x ∈ s₁ ∩ s₂, x.1.1
          by_cases h1 : ∑ x ∈ s₁, x.1.1 ≤ r
          · by_cases h2 : ∑ x ∈ s₂, x.1.1 ≤ r
            · rw [ite_eq_left h1, ite_eq_left h2]
              rw [Finset.sum_eq_single c₀]
              · rw [Finset.sum_eq_single a₀]
                · rw [Finset.sum_eq_single b₀]
                  · rw [ite_eq_left ⟨rfl, rfl, rfl⟩, hd1, hd2,
                        show r - (a₀ + c₀) = r - c₀ - a₀ by omega,
                        show r - (b₀ + c₀) = r - c₀ - b₀ by omega]; ring
                  · intro b _ hb; rw [ite_eq_right (fun h => hb h.2.1.symm), mul_zero]
                  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
                · intro a _ ha
                  exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right (fun h => ha h.1.symm), mul_zero]
                · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
              · intro c _ hc
                exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
                  rw [ite_eq_right (fun h => hc h.2.2.symm), mul_zero]
              · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
            · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]; symm
              exact Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => by
                have := Finset.mem_range.mp hc; have := Finset.mem_range.mp hb
                rw [ite_eq_right (fun h => h2 (by omega)), mul_zero]
          · rw [ite_eq_right h1, zero_mul]; symm
            exact Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
              have := Finset.mem_range.mp hc; have := Finset.mem_range.mp ha
              rw [ite_eq_right (fun h => h1 (by omega)), mul_zero]
      _ = _ := by
          conv_lhs =>
            arg 2; ext s₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          conv_lhs =>
            arg 2; ext s₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs =>
            arg 2; ext s₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [← Finset.mul_sum]
  simp_rw [hsq_exp, ← mul_assoc, mul_comm (partWeightRaw _) ((roughCumMass y r)⁻¹ ^ 2), mul_assoc,
    ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hpull :
      (∑ m ∈ roughPartitions m₀ y, partWeightRaw m.parts *
        (roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
          ∑ s₁ : Finset ↥(partLabels m.parts), ∑ s₂ : Finset ↥(partLabels m.parts),
            if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
            then mobiusSign s₁ * mobiusSign s₂ else 0)) =
      roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
        (∑ m ∈ roughPartitions m₀ y, partWeightRaw m.parts *
          ∑ s₁ : Finset ↥(partLabels m.parts), ∑ s₂ : Finset ↥(partLabels m.parts),
            if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
            then mobiusSign s₁ * mobiusSign s₂ else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  calc _ = roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
        (∑ m ∈ roughPartitions m₀ y, partWeightRaw m.parts *
          ∑ s₁ : Finset ↥(partLabels m.parts), ∑ s₂ : Finset ↥(partLabels m.parts),
            if (∑ x ∈ s₁ \ s₂, x.1.1) = a ∧ (∑ x ∈ s₂ \ s₁, x.1.1) = b ∧ (∑ x ∈ s₁ ∩ s₂, x.1.1) = c
            then mobiusSign s₁ * mobiusSign s₂ else 0) := by
          rw [← hpull]; exact Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; ring_nf
    _ = _ := by rw [htriple a b c]; split_ifs <;> ring

/-- **Non-Asymptotic Exact Upper Bound on the `y`-Rough Selberg Second Moment**:
For ANY `y ≥ 100`, `M ≥ 4`, `r ≥ 2 * M * y`, `m₀ ≥ 2 * r + M * y + 1`:
`∑_{m ∈ roughPartitions m₀ y} w(m) L_{r,y}(m)² ≤`
`1 / ((r - M * y) * (1 - 5 / (2 * M!))) + (1 + r / y)² / (M! * (y * (2 / 5) * (r - M * y) / y))`! -/
theorem roughSelberg_second_moment_le_explicit {y r m₀ M : ℕ}
    (hy : 100 ≤ y) (hM : 4 ≤ M) (hr : 2 * M * y ≤ r) (hm₀ : 2 * r + M * y + 1 ≤ m₀) :
    (∑ m ∈ roughPartitions m₀ y, partWeightRaw m.parts * (roughSelbergWeight y r m.parts) ^ 2) ≤
      (1 / ((r - M * y : ℕ) : ℝ)) * (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ)))) +
      (1 + (r : ℝ) / (y : ℝ)) ^ 3 / ((y : ℝ) * (Nat.factorial M : ℝ)) := by
  have hy1 : 1 ≤ y := by omega
  have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy1
  have hM1 : 1 ≤ M := by omega
  have hfac_ge : (24 : ℝ) ≤ (Nat.factorial M : ℝ) := by
    have : 24 ≤ Nat.factorial M := (by decide : 24 = Nat.factorial 4).le.trans (Nat.factorial_le hM)
    exact_mod_cast this
  have hfac_pos : (0 : ℝ) < (Nat.factorial M : ℝ) := by linarith
  have hMy_le_2My : M * y ≤ 2 * M * y := by
    have : 1 * (M * y) ≤ 2 * (M * y) := Nat.mul_le_mul_right (M * y) (by omega)
    linarith
  have hden_pos : (0 : ℝ) < ((r - M * y : ℕ) : ℝ) := by
    have hMy_pos : 0 < M * y := Nat.mul_pos (by omega) hy1
    have h2 : 2 * (M * y) ≤ r := by rwa [← Nat.mul_assoc]
    exact Nat.cast_pos.mpr (by omega)
  have hSr_pos : 0 < roughCumMass y r := roughCumMass_pos y r
  -- Lower bound on `roughCumMass y r` in terms of `roughPartMass y m₀`!
  have hSr_lb_pm : ((r - M * y : ℕ) : ℝ) * (roughPartMass y m₀ - 1 / ((y : ℝ) * (Nat.factorial M : ℝ))) ≤
      roughCumMass y r := by
    have hsub : Finset.Icc (M * y + 1) r ⊆ Finset.range (r + 1) := fun d hd =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hd).2; omega)
    calc ((r - M * y : ℕ) : ℝ) * (roughPartMass y m₀ - 1 / ((y : ℝ) * (Nat.factorial M : ℝ)))
        = ∑ _d ∈ Finset.Icc (M * y + 1) r,
            (roughPartMass y m₀ - 1 / ((y : ℝ) * (Nat.factorial M : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, show r + 1 - (M * y + 1) = r - M * y by omega, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Finset.Icc (M * y + 1) r, roughPartMass y d := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hosc := abs_roughPartMass_sub_le_inv_factorial hy1 hM1 (by omega : M * y + 1 ≤ m₀)
            (Finset.mem_Icc.mp hd).1
          have h1 : (y : ℝ) * (roughPartMass y m₀ - roughPartMass y d) ≤ 1 / (Nat.factorial M : ℝ) := by
            linarith [(abs_le.mp hosc).2]
          have h2 : roughPartMass y m₀ - roughPartMass y d ≤ 1 / ((y : ℝ) * (Nat.factorial M : ℝ)) := by
            rw [le_div_iff₀ (mul_pos hypos hfac_pos)]
            have := (le_div_iff₀ hfac_pos).mp h1; linarith
          linarith
      _ ≤ roughCumMass y r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => partMass_nonneg _ _
  have hpm_lb : (2 / 5 : ℝ) / (y : ℝ) ≤ roughPartMass y m₀ := by
    have h3y_m0 : 3 * y ≤ m₀ := by nlinarith
    rw [div_le_iff₀ hypos]; linarith [roughPartMass_mul_ge_two_fifths hy h3y_m0]
  have hSr_lb_const : (2 / 5 : ℝ) * ((r - M * y : ℕ) : ℝ) / (y : ℝ) ≤ roughCumMass y r := by
    have hsub : Finset.Icc (M * y + 1) r ⊆ Finset.range (r + 1) := fun d hd =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hd).2; omega)
    calc (2 / 5 : ℝ) * ((r - M * y : ℕ) : ℝ) / (y : ℝ)
        = ∑ _d ∈ Finset.Icc (M * y + 1) r, ((2 / 5 : ℝ) / (y : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show r + 1 - (M * y + 1) = r - M * y by omega, nsmul_eq_mul]; ring
      _ ≤ ∑ d ∈ Finset.Icc (M * y + 1) r, roughPartMass y d := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 := (Finset.mem_Icc.mp hd).1
          have h3y_d : 3 * y ≤ d := by nlinarith
          rw [div_le_iff₀ hypos]
          linarith [roughPartMass_mul_ge_two_fifths hy h3y_d]
      _ ≤ roughCumMass y r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => partMass_nonneg _ _
  -- Bound `∑_{a=0}^r |signedRoughPartMass y a| ≤ 1 + r / y`.
  have hsum_abs_q : (∑ a ∈ Finset.range (r + 1), |signedRoughPartMass y a|) ≤ 1 + (r : ℝ) / (y : ℝ) := by
    have hsplit : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp),
      show signedRoughPartMass y 0 = 1 from signedPartMass_zero _, abs_one]
    calc 1 + ∑ a ∈ Finset.Icc 1 r, |signedRoughPartMass y a|
        ≤ 1 + ∑ _a ∈ Finset.Icc 1 r, (1 / (y : ℝ)) := by
          gcongr with a ha
          have ha1 := (Finset.mem_Icc.mp ha).1
          by_cases hay : a ≤ y
          · have h0 : signedRoughPartMass y a = 0 := by
              rw [signedRoughPartMass_eq_sub_smoothPartMass ha1,
                smoothPartMass_eq_one_of_le hay, smoothPartMass_eq_one_of_le (by omega), sub_self]
            rw [h0, abs_zero]; positivity
          · have hq := abs_signedRoughPartMass_le (y := y) (l := a) (k := 0) hy1 ha1 (by omega)
            simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at hq
            exact hq.trans (one_div_le_one_div_of_le hypos (by exact_mod_cast (by omega : y ≤ a)))
      _ = 1 + (r : ℝ) / (y : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega, nsmul_eq_mul]; ring
  rw [roughSelberg_second_moment_eq y r m₀]
  have hmain_split :
      (∑ c ∈ Finset.range (r + 1), roughPartMass y c *
        ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
          if a + b + c ≤ m₀
          then signedRoughPartMass y a * signedRoughPartMass y b *
            roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
            roughPartMass y (m₀ - a - b - c)
          else 0) ≤
      roughPartMass y m₀ * roughCumMass y r +
      (1 / ((y : ℝ) * (Nat.factorial M : ℝ))) * (roughCumMass y r) ^ 3 * (1 + (r : ℝ) / (y : ℝ)) ^ 2 := by
    have hmain_eq :
        (∑ c ∈ Finset.range (r + 1), roughPartMass y c *
          ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
            signedRoughPartMass y a * signedRoughPartMass y b *
              roughCumMass y (r - c - a) * roughCumMass y (r - c - b) * roughPartMass y m₀) =
        roughPartMass y m₀ * roughCumMass y r := by
      have hinner_eq : ∀ c : ℕ,
          (∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
            signedRoughPartMass y a * signedRoughPartMass y b *
              roughCumMass y (r - c - a) * roughCumMass y (r - c - b) * roughPartMass y m₀) =
          roughPartMass y m₀ := fun c => by
        have hfac :
            (∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
              signedRoughPartMass y a * signedRoughPartMass y b *
                roughCumMass y (r - c - a) * roughCumMass y (r - c - b) * roughPartMass y m₀) =
            (∑ a ∈ Finset.range (r - c + 1), signedRoughPartMass y a * roughCumMass y (r - c - a)) *
            (∑ b ∈ Finset.range (r - c + 1), signedRoughPartMass y b * roughCumMass y (r - c - b)) *
            roughPartMass y m₀ := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hfac, conv_signedRough_roughCumMass_eq_one, one_mul, one_mul]
      simp_rw [hinner_eq]; rw [← Finset.sum_mul]; unfold roughCumMass; ring
    have herr :
        (∑ c ∈ Finset.range (r + 1), roughPartMass y c *
          ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
            signedRoughPartMass y a * signedRoughPartMass y b *
              roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
              (roughPartMass y (m₀ - a - b - c) - roughPartMass y m₀)) ≤
        (1 / ((y : ℝ) * (Nat.factorial M : ℝ))) * (roughCumMass y r) ^ 3 * (1 + (r : ℝ) / (y : ℝ)) ^ 2 := by
      calc _ ≤ ∑ c ∈ Finset.range (r + 1), roughPartMass y c *
              ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
                |signedRoughPartMass y a| * |signedRoughPartMass y b| *
                  ((roughCumMass y r) ^ 2 * (1 / ((y : ℝ) * (Nat.factorial M : ℝ)))) := by
            refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_) (partMass_nonneg _ c)
            have hc' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
            have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            have hosc := abs_roughPartMass_sub_le_inv_factorial hy1 hM1
              (j₁ := m₀ - a - b - c) (j₂ := m₀) (by omega) (by omega)
            have hdiff : |roughPartMass y (m₀ - a - b - c) - roughPartMass y m₀| ≤
                1 / ((y : ℝ) * (Nat.factorial M : ℝ)) := by
              rw [le_div_iff₀ (mul_pos hypos hfac_pos)]
              have h1 := (le_div_iff₀ hfac_pos).mp hosc
              have h2 : (y : ℝ) * |roughPartMass y (m₀ - a - b - c) - roughPartMass y m₀| =
                  |(y : ℝ) * roughPartMass y (m₀ - a - b - c) - (y : ℝ) * roughPartMass y m₀| := by
                rw [← mul_sub, abs_mul, abs_of_pos hypos]
              calc |roughPartMass y (m₀ - a - b - c) - roughPartMass y m₀| *
                      ((y : ℝ) * (Nat.factorial M : ℝ))
                  = ((y : ℝ) * |roughPartMass y (m₀ - a - b - c) - roughPartMass y m₀|) *
                      (Nat.factorial M : ℝ) := by ring
                _ = |(y : ℝ) * roughPartMass y (m₀ - a - b - c) - (y : ℝ) * roughPartMass y m₀| *
                      (Nat.factorial M : ℝ) := by rw [h2]
                _ ≤ 1 := h1
            have hSa := roughCumMass_mono y (Nat.sub_le (r - c) a) |>.trans (roughCumMass_mono y (Nat.sub_le r c))
            have hSb := roughCumMass_mono y (Nat.sub_le (r - c) b) |>.trans (roughCumMass_mono y (Nat.sub_le r c))
            calc _ ≤ |signedRoughPartMass y a * signedRoughPartMass y b *
                    roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
                    (roughPartMass y (m₀ - a - b - c) - roughPartMass y m₀)| := le_abs_self _
              _ = |signedRoughPartMass y a| * |signedRoughPartMass y b| *
                    (roughCumMass y (r - c - a) * roughCumMass y (r - c - b)) *
                    |roughPartMass y (m₀ - a - b - c) - roughPartMass y m₀| := by
                  simp only [abs_mul, abs_of_pos (roughCumMass_pos y _)]; ring
              _ ≤ |signedRoughPartMass y a| * |signedRoughPartMass y b| *
                    (roughCumMass y r) ^ 2 * (1 / ((y : ℝ) * (Nat.factorial M : ℝ))) := by
                  rw [sq]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left
                    (mul_le_mul hSa hSb (roughCumMass_pos y _).le hSr_pos.le) (by positivity))
                    hdiff (abs_nonneg _) (by positivity)
              _ = _ := by ring
        _ ≤ ∑ c ∈ Finset.range (r + 1), roughPartMass y c *
              ((1 + (r : ℝ) / (y : ℝ)) ^ 2 * ((roughCumMass y r) ^ 2 * (1 / ((y : ℝ) * (Nat.factorial M : ℝ))))) := by
            refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (partMass_nonneg _ c)
            have hsub : Finset.range (r - c + 1) ⊆ Finset.range (r + 1) :=
              Finset.range_mono (by omega)
            calc ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
                    |signedRoughPartMass y a| * |signedRoughPartMass y b| *
                      ((roughCumMass y r) ^ 2 * (1 / ((y : ℝ) * (Nat.factorial M : ℝ))))
                = (∑ a ∈ Finset.range (r - c + 1), |signedRoughPartMass y a|) *
                  (∑ b ∈ Finset.range (r - c + 1), |signedRoughPartMass y b|) *
                  ((roughCumMass y r) ^ 2 * (1 / ((y : ℝ) * (Nat.factorial M : ℝ)))) := by
                  rw [Finset.sum_mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun _ _ => ?_
                  rw [Finset.sum_mul]
              _ ≤ (1 + (r : ℝ) / (y : ℝ)) ^ 2 *
                  ((roughCumMass y r) ^ 2 * (1 / ((y : ℝ) * (Nat.factorial M : ℝ)))) := by
                  rw [sq (1 + (r : ℝ) / (y : ℝ))]
                  have hqa : ∑ a ∈ Finset.range (r - c + 1), |signedRoughPartMass y a| ≤
                      1 + (r : ℝ) / (y : ℝ) :=
                    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans hsum_abs_q
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hqa hqa (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
                    (mul_nonneg (sq_nonneg (roughCumMass y r)) (by positivity))
        _ = (1 / ((y : ℝ) * (Nat.factorial M : ℝ))) * (roughCumMass y r) ^ 3 * (1 + (r : ℝ) / (y : ℝ)) ^ 2 := by
            rw [← Finset.sum_mul]; unfold roughCumMass; ring
    have hEq_ite :
        (∑ c ∈ Finset.range (r + 1), roughPartMass y c *
          ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
            if a + b + c ≤ m₀
            then signedRoughPartMass y a * signedRoughPartMass y b *
              roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
              roughPartMass y (m₀ - a - b - c)
            else 0) =
        (∑ c ∈ Finset.range (r + 1), roughPartMass y c *
          ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
            signedRoughPartMass y a * signedRoughPartMass y b *
              roughCumMass y (r - c - a) * roughCumMass y (r - c - b) * roughPartMass y m₀) +
        (∑ c ∈ Finset.range (r + 1), roughPartMass y c *
          ∑ a ∈ Finset.range (r - c + 1), ∑ b ∈ Finset.range (r - c + 1),
            signedRoughPartMass y a * signedRoughPartMass y b *
              roughCumMass y (r - c - a) * roughCumMass y (r - c - b) *
              (roughPartMass y (m₀ - a - b - c) - roughPartMass y m₀)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hc' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [ite_eq_left (by omega)]; ring
    linarith only [hEq_ite, hmain_eq, herr]
  have hterm1 : roughPartMass y m₀ / roughCumMass y r ≤
      (1 / ((r - M * y : ℕ) : ℝ)) * (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ)))) := by
    have hfac_lt : 5 / (2 * (Nat.factorial M : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h1sub_pos : 0 < 1 - 5 / (2 * (Nat.factorial M : ℝ)) := by linarith
    have hratio : roughPartMass y m₀ * (1 - 5 / (2 * (Nat.factorial M : ℝ))) ≤
        roughPartMass y m₀ - 1 / ((y : ℝ) * (Nat.factorial M : ℝ)) := by
      have h1 : 1 / ((y : ℝ) * (Nat.factorial M : ℝ)) ≤
          roughPartMass y m₀ * (5 / (2 * (Nat.factorial M : ℝ))) := by
        calc 1 / ((y : ℝ) * (Nat.factorial M : ℝ))
            = ((2 / 5 : ℝ) / (y : ℝ)) * (5 / (2 * (Nat.factorial M : ℝ))) := by
              field_simp [hypos.ne', hfac_pos.ne']
          _ ≤ roughPartMass y m₀ * (5 / (2 * (Nat.factorial M : ℝ))) :=
              mul_le_mul_of_nonneg_right hpm_lb (by positivity)
      linarith
    have hSr_lb' : ((r - M * y : ℕ) : ℝ) * (1 - 5 / (2 * (Nat.factorial M : ℝ))) * roughPartMass y m₀ ≤
        roughCumMass y r :=
      (by nlinarith [mul_le_mul_of_nonneg_left hratio hden_pos.le] :
        _ ≤ ((r - M * y : ℕ) : ℝ) * (roughPartMass y m₀ - 1 / ((y : ℝ) * (Nat.factorial M : ℝ)))).trans
        hSr_lb_pm
    rw [div_le_iff₀ hSr_pos]
    calc roughPartMass y m₀
        = (1 / ((r - M * y : ℕ) : ℝ) * ((r - M * y : ℕ) : ℝ)) *
            (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ))) * (1 - 5 / (2 * (Nat.factorial M : ℝ)))) *
            roughPartMass y m₀ := by
          rw [one_div_mul_cancel hden_pos.ne', one_div_mul_cancel h1sub_pos.ne', one_mul, one_mul]
      _ = (1 / ((r - M * y : ℕ) : ℝ)) * (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ)))) *
            (((r - M * y : ℕ) : ℝ) * (1 - 5 / (2 * (Nat.factorial M : ℝ))) * roughPartMass y m₀) := by
          ring
      _ ≤ (1 / ((r - M * y : ℕ) : ℝ)) * (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ)))) * roughCumMass y r :=
          mul_le_mul_of_nonneg_left hSr_lb' (by positivity)
  have hterm2 : (1 / ((y : ℝ) * (Nat.factorial M : ℝ))) * roughCumMass y r * (1 + (r : ℝ) / (y : ℝ)) ^ 2 ≤
      (1 + (r : ℝ) / (y : ℝ)) ^ 3 / ((y : ℝ) * (Nat.factorial M : ℝ)) := by
    have hSr_ub : roughCumMass y r ≤ 1 + (r : ℝ) / (y : ℝ) := by
      have h1 : (r : ℝ) / ((y : ℝ) + 1) ≤ (r : ℝ) / (y : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg r) hypos (by linarith)
      exact (sum_roughPartMass_le y r).trans (by linarith)
    calc _ ≤ (1 / ((y : ℝ) * (Nat.factorial M : ℝ))) * (1 + (r : ℝ) / (y : ℝ)) * (1 + (r : ℝ) / (y : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSr_ub (by positivity)) (by positivity)
      _ = _ := by ring
  calc _ ≤ (roughCumMass y r)⁻¹ ^ 2 *
          (roughPartMass y m₀ * roughCumMass y r +
           (1 / ((y : ℝ) * (Nat.factorial M : ℝ))) * (roughCumMass y r) ^ 3 * (1 + (r : ℝ) / (y : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hmain_split (by positivity)
    _ = roughPartMass y m₀ / roughCumMass y r +
        (1 / ((y : ℝ) * (Nat.factorial M : ℝ))) * roughCumMass y r * (1 + (r : ℝ) / (y : ℝ)) ^ 2 := by
        field_simp [hSr_pos.ne']
    _ ≤ _ := add_le_add hterm1 hterm2

private theorem nat_pow5_le_factorial {m : ℕ} (hm : 5 ≤ m) : (m - 4) ^ 5 ≤ Nat.factorial m := by
  have h1 : m - 4 ≤ m - 3 := by omega
  have h2 : m - 4 ≤ m - 2 := by omega
  have h3 : m - 4 ≤ m - 1 := by omega
  have h4 : m - 4 ≤ m := by omega
  have hprod : (m - 4) * (m - 3) * (m - 2) * (m - 1) * m ∣ Nat.factorial m := by
    have hs : ∀ k : ℕ, 5 ≤ k →
        Nat.factorial k = k * ((k - 1) * ((k - 2) * ((k - 3) * ((k - 4) * Nat.factorial (k - 5))))) := by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [Nat.factorial_succ]
    rw [hs m hm]; exact ⟨Nat.factorial (m - 5), by ring⟩
  have hpos : 0 < Nat.factorial m := Nat.factorial_pos m
  have hle : (m - 4) * (m - 3) * (m - 2) * (m - 1) * m ≤ Nat.factorial m := Nat.le_of_dvd hpos hprod
  calc (m - 4) ^ 5 = (m - 4) * (m - 4) * (m - 4) * (m - 4) * (m - 4) := by ring
    _ ≤ (m - 4) * (m - 3) * (m - 2) * (m - 1) * m := by gcongr
    _ ≤ Nat.factorial m := hle

set_option maxHeartbeats 800000 in
/-- **Asymptotic Exact `y`-Rough Selberg Second-Moment Bound**:
For any `0 < R_half`, `2 * R_half < m_lo`, and `η > 0`, for all sufficiently small `κ > 0`
and all sufficiently large `n`, uniformly over every `m₀ ≥ m_lo * n`:
`n * ∑_{m ∈ roughPartitions m₀ (roughCutoff κ n)} partWeightRaw m.parts * L_{⌊R_half n⌋, y}(m)² ≤ (1 + η) / R_half`! -/
theorem roughSelberg_second_moment_upper {R_half m_lo η : ℝ}
    (hRh : 0 < R_half) (hmlo : 2 * R_half < m_lo) (hη : 0 < η) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ᶠ n : ℕ in atTop, ∀ m₀ : ℕ, m_lo * (n : ℝ) ≤ (m₀ : ℝ) →
        (n : ℝ) * ∑ m ∈ roughPartitions m₀ (roughCutoff κ n),
            partWeightRaw m.parts *
              (roughSelbergWeight (roughCutoff κ n) (Nat.floor (R_half * (n : ℝ))) m.parts) ^ 2 ≤
          (1 + η) / R_half := by
  let η' : ℝ := min η 1
  have hη'pos : 0 < η' := lt_min hη zero_lt_one
  have hη'1 : η' ≤ 1 := min_le_right η 1
  have hη'le : η' ≤ η := min_le_left η 1
  let cM : ℝ := min (min ((η' / 16) * R_half) ((m_lo - 2 * R_half) / 2)) (R_half / 4)
  have hcMpos : 0 < cM := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have hcM_eta : cM ≤ (η' / 16) * R_half := (min_le_left _ _).trans (min_le_left _ _)
  have hcM_mlo : cM ≤ (m_lo - 2 * R_half) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hcM_R4 : cM ≤ R_half / 4 := min_le_right _ _
  let C_err : ℝ := 2 * (1 + 2 * R_half) ^ 3 * (4 / cM) ^ 5
  let κ₀ : ℝ := min (min (1 / 2) (cM / 10)) (min (cM * (η' / 40)) ((η' / (2 * R_half)) / C_err))
  have hκ₀pos : 0 < κ₀ :=
    lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨κ₀, hκ₀pos, fun κ hκ0 hκle => ?_⟩
  have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ1 : κ < 1 := by linarith
  have hκ_cM10 : κ ≤ cM / 10 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_fac : κ ≤ cM * (η' / 40) := hκle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_err : κ ≤ (η' / (2 * R_half)) / C_err := hκle.trans ((min_le_right _ _).trans (min_le_right _ _))
  let M : ℕ := Nat.floor (cM / κ)
  have hM_ge10 : 10 ≤ M := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [le_div_iff₀ hκ0]; push_cast; linarith)
  have hM_le : (M : ℝ) ≤ cM / κ := Nat.floor_le (by positivity)
  have hM_gt : cM / κ - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (cM / κ)]
  have hM_ge_half : cM / (2 * κ) ≤ (M : ℝ) := by
    have h2 : 2 ≤ cM / κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ_cM10, hκ0]
    have hhalf : cM / (2 * κ) = (cM / κ) / 2 := by ring
    rw [hhalf]; linarith only [h2, hM_gt]
  have hM4_ge : cM / (4 * κ) ≤ ((M - 4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 4 ≤ M)]; push_cast
    have h10 : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge10
    have hq : cM / (4 * κ) = (cM / (2 * κ)) / 2 := by ring
    rw [hq]; linarith only [hM_ge_half, h10]
  have hfac_lb : (cM / (4 * κ)) ^ 5 ≤ (Nat.factorial M : ℝ) := by
    calc (cM / (4 * κ)) ^ 5 ≤ ((M - 4 : ℕ) : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hM4_ge 5
      _ ≤ (Nat.factorial M : ℝ) := by exact_mod_cast nat_pow5_le_factorial (by omega : 5 ≤ M)
  have hfac_eta : 5 / (2 * (Nat.factorial M : ℝ)) ≤ η' / 8 := by
    have hM_ge_eta : 20 / η' ≤ (M : ℝ) := by
      have h2' : 20 / η' ≤ cM / (2 * κ) := by
        rw [div_le_div_iff₀ hη'pos (by positivity : 0 < 2 * κ)]
        linarith only [hκ_fac]
      exact h2'.trans hM_ge_half
    have hfac_ge_M : (M : ℝ) ≤ (Nat.factorial M : ℝ) := by
      exact_mod_cast Nat.self_le_factorial M
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 20 / η' ≤ (Nat.factorial M : ℝ) := hM_ge_eta.trans hfac_ge_M
    have h20 : 20 ≤ (Nat.factorial M : ℝ) * η' := (div_le_iff₀ hη'pos).mp this
    linarith
  let N₀ : ℕ := max 2 (max (Nat.ceil (200 / κ)) (max (Nat.ceil (16 / (η' * R_half)))
    (Nat.ceil (2 / (m_lo - 2 * R_half)))))
  filter_upwards [eventually_ge_atTop N₀] with n hn m₀ hm₀
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_200 : 200 / κ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn_eta : 16 / (η' * R_half) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn)
  have hn_mlo : 2 / (m_lo - 2 * R_half) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn)
  set y := roughCutoff κ n
  set r := Nat.floor (R_half * (n : ℝ))
  have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn1
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
  have hy_gt : κ * (n : ℝ) - 1 < (y : ℝ) := by rw [hy_eq]; linarith [Nat.lt_floor_add_one (κ * (n : ℝ))]
  have hκn_200 : 200 ≤ κ * (n : ℝ) := by linarith only [(div_le_iff₀ hκ0).mp hn_200]
  have hy_ge_half : κ * (n : ℝ) / 2 ≤ (y : ℝ) := by linarith
  have hy_100 : 100 ≤ y := by
    have : (100 : ℝ) ≤ (y : ℝ) := by linarith
    exact_mod_cast this
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hr_le : (r : ℝ) ≤ R_half * (n : ℝ) := Nat.floor_le (by positivity)
  have hr_gt : R_half * (n : ℝ) - 1 < (r : ℝ) := by linarith [Nat.lt_floor_add_one (R_half * (n : ℝ))]
  have hMy_le : ((M * y : ℕ) : ℝ) ≤ cM * (n : ℝ) := by
    push_cast
    calc (M : ℝ) * (y : ℝ) ≤ (cM / κ) * (κ * (n : ℝ)) :=
          mul_le_mul hM_le hy_le hy_pos.le (by positivity)
      _ = cM * (n : ℝ) := by field_simp [hκ0.ne']
  have h1_le_etaR : (1 : ℝ) ≤ (η' / 16) * R_half * (n : ℝ) := by
    have := (div_le_iff₀ (show 0 < η' * R_half by positivity)).mp hn_eta
    linarith
  have h2My_le_r : 2 * M * y ≤ r := by
    have hR : ((2 * M * y : ℕ) : ℝ) ≤ (r : ℝ) := by
      have h1 : ((2 * M * y : ℕ) : ℝ) = 2 * ((M * y : ℕ) : ℝ) := by push_cast; ring
      have h2 : 2 * cM * (n : ℝ) ≤ R_half * (n : ℝ) / 2 := by nlinarith
      have h3 : (1 : ℝ) ≤ R_half * (n : ℝ) / 2 := by nlinarith
      linarith
    exact_mod_cast hR
  have h2rMy_le_m0 : 2 * r + M * y + 1 ≤ m₀ := by
    have hR : ((2 * r + M * y + 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by
      have h1 : (2 : ℝ) ≤ (m_lo - 2 * R_half) * (n : ℝ) := by
        linarith only [(div_le_iff₀ (by linarith only [hmlo] : 0 < m_lo - 2 * R_half)).mp hn_mlo]
      have h2 : cM * (n : ℝ) ≤ ((m_lo - 2 * R_half) / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcM_mlo hn_pos.le
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have h2r : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
      rw [h2r]; linarith only [hr_le, hMy_le, h1, h2, hm₀]
    exact_mod_cast hR
  have hexp := roughSelberg_second_moment_le_explicit hy_100 (by omega : 4 ≤ M) h2My_le_r h2rMy_le_m0
  have hrmy_lb : (1 - η' / 8) * R_half * (n : ℝ) ≤ ((r - M * y : ℕ) : ℝ) := by
    have h2 : 2 * (M * y) ≤ r := by rwa [← Nat.mul_assoc]
    have hMy_le_r : M * y ≤ r := by omega
    rw [Nat.cast_sub hMy_le_r]
    have h1 : ((M * y : ℕ) : ℝ) ≤ (η' / 16) * R_half * (n : ℝ) :=
      hMy_le.trans (mul_le_mul_of_nonneg_right hcM_eta hn_pos.le)
    linarith only [hr_gt, h1, h1_le_etaR]
  have hmain_le : (n : ℝ) * ((1 / ((r - M * y : ℕ) : ℝ)) *
        (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ))))) ≤ (1 + η' / 2) / R_half := by
    have h1sub_lb : 1 - η' / 8 ≤ 1 - 5 / (2 * (Nat.factorial M : ℝ)) := by linarith only [hfac_eta]
    have h18_pos : 0 < 1 - η' / 8 := by linarith only [hη'1]
    have hprod_lb : (1 - η' / 8) ^ 2 * R_half * (n : ℝ) ≤
        ((r - M * y : ℕ) : ℝ) * (1 - 5 / (2 * (Nat.factorial M : ℝ))) := by
      have := mul_le_mul hrmy_lb h1sub_lb h18_pos.le (by positivity)
      linarith only [this, (show ((1 - η' / 8) * R_half * (n : ℝ)) * (1 - η' / 8) =
        (1 - η' / 8) ^ 2 * R_half * (n : ℝ) by ring)]
    have hsq_lb : 1 - η' / 4 ≤ (1 - η' / 8) ^ 2 := by nlinarith only [hη'pos, hη'1]
    have halg : 1 ≤ (1 + η' / 2) * (1 - η' / 8) ^ 2 := by nlinarith only [hη'pos, hη'1, hsq_lb]
    have h2 : 2 * (M * y) ≤ r := by rwa [← Nat.mul_assoc]
    have hMy_pos : 0 < M * y := Nat.mul_pos (by omega) (by omega)
    rw [show (n : ℝ) * ((1 / ((r - M * y : ℕ) : ℝ)) * (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ))))) =
        (n : ℝ) / (((r - M * y : ℕ) : ℝ) * (1 - 5 / (2 * (Nat.factorial M : ℝ)))) by field_simp]
    rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)) hRh]
    calc (n : ℝ) * R_half ≤ (1 + η' / 2) * (1 - η' / 8) ^ 2 * ((n : ℝ) * R_half) :=
          le_mul_of_one_le_left (by positivity) halg
      _ = (1 + η' / 2) * ((1 - η' / 8) ^ 2 * R_half * (n : ℝ)) := by ring
      _ ≤ (1 + η' / 2) * (((r - M * y : ℕ) : ℝ) * (1 - 5 / (2 * (Nat.factorial M : ℝ)))) :=
          mul_le_mul_of_nonneg_left hprod_lb (by positivity)
  have herr_le : (n : ℝ) * ((1 + (r : ℝ) / (y : ℝ)) ^ 3 / ((y : ℝ) * (Nat.factorial M : ℝ))) ≤
      (η' / 2) / R_half := by
    have hny_le : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
      rw [div_le_div_iff₀ hy_pos hκ0]; linarith
    have hry_le : 1 + (r : ℝ) / (y : ℝ) ≤ (1 + 2 * R_half) / κ := by
      have h1 : (r : ℝ) / (y : ℝ) ≤ 2 * R_half / κ := by
        rw [div_le_div_iff₀ hy_pos hκ0]
        calc (r : ℝ) * κ ≤ (R_half * (n : ℝ)) * κ := mul_le_mul_of_nonneg_right hr_le hκ0.le
          _ = 2 * R_half * (κ * (n : ℝ) / 2) := by ring
          _ ≤ 2 * R_half * (y : ℝ) := mul_le_mul_of_nonneg_left hy_ge_half (by positivity)
      have h2 : (1 : ℝ) ≤ 1 / κ := (one_le_div hκ0).mpr hκ1.le
      have h3 : (1 : ℝ) / κ + 2 * R_half / κ = (1 + 2 * R_half) / κ := by ring
      linarith
    have hκC : C_err * κ ≤ η' / (2 * R_half) := by
      have := (le_div_iff₀ (show 0 < C_err by positivity)).mp hκ_err; linarith
    calc (n : ℝ) * ((1 + (r : ℝ) / (y : ℝ)) ^ 3 / ((y : ℝ) * (Nat.factorial M : ℝ)))
        = ((n : ℝ) / (y : ℝ)) * (1 + (r : ℝ) / (y : ℝ)) ^ 3 / (Nat.factorial M : ℝ) := by ring
      _ ≤ ((2 / κ) * ((1 + 2 * R_half) / κ) ^ 3) / (cM / (4 * κ)) ^ 5 :=
          div_le_div₀ (by positivity)
            (mul_le_mul hny_le (pow_le_pow_left₀ (by positivity) hry_le 3) (by positivity) (by positivity))
            (by positivity) hfac_lb
      _ = C_err * κ := by
          dsimp only [C_err]; field_simp [hκ0.ne', hcMpos.ne']
      _ ≤ (η' / 2) / R_half := by linarith [show η' / (2 * R_half) = (η' / 2) / R_half by ring]
  calc (n : ℝ) * _
      ≤ (n : ℝ) * ((1 / ((r - M * y : ℕ) : ℝ)) * (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ)))) +
          (1 + (r : ℝ) / (y : ℝ)) ^ 3 / ((y : ℝ) * (Nat.factorial M : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp hn_pos.le
    _ = (n : ℝ) * ((1 / ((r - M * y : ℕ) : ℝ)) * (1 / (1 - 5 / (2 * (Nat.factorial M : ℝ))))) +
        (n : ℝ) * ((1 + (r : ℝ) / (y : ℝ)) ^ 3 / ((y : ℝ) * (Nat.factorial M : ℝ))) := mul_add ..
    _ ≤ (1 + η' / 2) / R_half + (η' / 2) / R_half := add_le_add hmain_le herr_le
    _ = (1 + η') / R_half := by ring
    _ ≤ (1 + η) / R_half := div_le_div_of_nonneg_right (by linarith) hRh.le

end RoughSelbergAndBuchstab

/-! ## Section 3: Empirical-to-Model Closure of Proposition 4.2 (`eight_box_middle_bound`) -/

section EightBoxClosure

/-- Restriction of a degree-multiset weight `f` to `m` having all parts `> d * n`. -/
def minGeMark (n : ℕ) (d : ℝ) (f : Multiset ℕ → ℝ) (m : Multiset ℕ) : ℝ :=
  if ∀ x ∈ m, d * (n : ℝ) < (x : ℝ) then f m else 0

/-- Weighted min-deleted unsigned band mark (Prop 4.2 `X`-side density with exact `|u - c|`). -/
def minDeletedWeightedBandType (n y₁ y₂ : ℕ) (a b : ℝ) (φ : ℝ → ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ s : Finset ↥(partLabels m),
    if (∀ x ∈ s, y₁ < x.1.1) ∧ (∀ x ∈ sᶜ, y₂ < x.1.1) ∧
        a ≤ ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧
        ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ b
    then φ (((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ)) else 0

/-- Exact `modelMeasure` formula for `minDeletedWeightedBandType` (from `roughPartitions_minDeleted_cauchy_product`). -/
theorem modelMeasure_minDeletedWeightedBandType (κ : ℝ) (n y₁ y₂ : ℕ) (a b : ℝ) (φ : ℝ → ℝ)
    (hy₁ : roughCutoff κ n ≤ y₁) (hy₂ : roughCutoff κ n ≤ y₂) :
    modelMeasure κ n (minDeletedWeightedBandType n y₁ y₂ a b φ) =
      (n : ℝ) * ∑ d ∈ (Finset.range (n + 1)).filter
          (fun (d : ℕ) => a ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ b),
        φ ((d : ℝ) / (n : ℝ)) * roughPartMass y₁ d * roughPartMass y₂ (n - d) := by
  unfold modelMeasure minDeletedWeightedBandType
  simp_rw [lambdaWeight_eq_mul_partWeightRaw, mul_assoc]
  rw [← Finset.mul_sum]; congr 1
  have hcongr :
      (∑ m ∈ roughPartitions n (roughCutoff κ n), partWeightRaw m.parts *
        ∑ s : Finset ↥(partLabels m.parts),
          if (∀ x ∈ s, y₁ < x.1.1) ∧ (∀ x ∈ sᶜ, y₂ < x.1.1) ∧
              a ≤ ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧
              ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ b
          then φ (((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ)) else 0) =
      ∑ m ∈ roughPartitions n (roughCutoff κ n), partWeightRaw m.parts *
        ∑ s : Finset ↥(partLabels m.parts),
          if (∀ x ∈ s, y₁ < x.1.1) ∧ (∀ x ∈ sᶜ, y₂ < x.1.1)
          then (if a ≤ ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∧
                  ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ b
                then φ (((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ)) else 0) else 0 :=
    Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun s _ => by
      split_ifs <;> tauto)
  rw [hcongr, roughPartitions_minDeleted_cauchy_product n (roughCutoff κ n) y₁ y₂ hy₁ hy₂
    (fun d => if a ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ b then φ ((d : ℝ) / (n : ℝ)) else 0)]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ => by
    by_cases h : a ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ b <;> simp [h]; ring

/-- Elementary lower bound relating `eightBoxPrimitive` to the left Riemann sum of `|t - c|`. -/
theorem realAbsPrim_sub_ge (c x y : ℝ) (hxy : x ≤ y) :
    (y - x) * |x - c| - (y - x) ^ 2 ≤
      ((y - c) * |y - c| / 2) - ((x - c) * |x - c| / 2) := by
  set u := x - c; set v := y - c; set δ := y - x
  have hδ : 0 ≤ δ := by linarith
  have hv : v = u + δ := by dsimp only [u, v, δ]; ring
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith : 0 ≤ v), hv]; nlinarith
  · push Not at hu
    by_cases hvn : v ≤ 0
    · rw [abs_of_neg hu, abs_of_nonpos hvn, hv]; nlinarith
    · push Not at hvn
      rw [abs_of_neg hu, abs_of_pos hvn, hv]; nlinarith

theorem realAbsPrim_cast (x : ℚ) :
    (eightBoxPrimitive x : ℝ) = ((x : ℝ) - 425 / 1000) * |(x : ℝ) - 425 / 1000| / 2 := by
  unfold eightBoxPrimitive; push_cast; rfl

/-- Finite-`n` exact Riemann sum upper bound for `∑_{a ≤ d/n ≤ b} |d/n - c| / n` (slack `5 / n`). -/
theorem sum_abs_sub_le_eightBoxPrimitive {n : ℕ} (hn : 0 < n) {a b : ℚ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ((n : ℝ)⁻¹ * ∑ d ∈ (Finset.range (n + 1)).filter
        (fun (d : ℕ) => (a : ℝ) ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ (b : ℝ)),
      |(d : ℝ) / (n : ℝ) - (425 : ℝ) / 1000|) ≤
      (eightBoxPrimitive b : ℝ) - (eightBoxPrimitive a : ℝ) + 5 / (n : ℝ) := by
  let c : ℝ := 425 / 1000
  let F (t : ℝ) : ℝ := (t - c) * |t - c| / 2
  have hF_mono : ∀ x y : ℝ, x ≤ y → F x ≤ F y := fun x y hxy => by
    dsimp only [F]
    set u := x - c; set v := y - c
    have hvu : 0 ≤ v - u := by dsimp only [u, v]; linarith only [hxy]
    by_cases h1 : 0 ≤ u
    · rw [abs_of_nonneg h1, abs_of_nonneg (by linarith only [h1, hvu] : 0 ≤ v)]
      have hdiff : v * v - u * u = (v - u) * (v + u) := by ring
      have hp : 0 ≤ (v - u) * (v + u) := mul_nonneg hvu (by linarith only [h1, hvu])
      exact div_le_div_of_nonneg_right (by linarith only [hdiff, hp]) (by norm_num : (0 : ℝ) ≤ 2)
    · push Not at h1
      by_cases h2 : v ≤ 0
      · rw [abs_of_neg h1, abs_of_nonpos h2]
        have hdiff : u * u - v * v = (v - u) * (-v - u) := by ring
        have hp : 0 ≤ (v - u) * (-v - u) := mul_nonneg hvu (by linarith only [h1, h2])
        exact div_le_div_of_nonneg_right (by linarith only [hdiff, hp]) (by norm_num : (0 : ℝ) ≤ 2)
      · push Not at h2
        rw [abs_of_neg h1, abs_of_pos h2]
        have h1s : 0 ≤ v * v := mul_self_nonneg v
        have h2s : 0 ≤ u * u := mul_self_nonneg u
        exact div_le_div_of_nonneg_right (by linarith only [h1s, h2s]) (by norm_num : (0 : ℝ) ≤ 2)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S := (Finset.range (n + 1)).filter
    (fun (d : ℕ) => (a : ℝ) ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ (b : ℝ))
  have hbR : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hb0R : (0 : ℝ) ≤ (b : ℝ) := haR.trans habR
  have hS_eq : S = Finset.Icc (Nat.ceil ((a : ℝ) * (n : ℝ))) (Nat.floor ((b : ℝ) * (n : ℝ))) := by
    ext d; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    have hfl_le : Nat.floor ((b : ℝ) * (n : ℝ)) ≤ n := Nat.floor_le_of_le (by nlinarith)
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨Nat.ceil_le.mpr ((le_div_iff₀ hnR).mp h1), Nat.le_floor ((div_le_iff₀ hnR).mp h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega,
        (le_div_iff₀ hnR).mpr (Nat.ceil_le.mp h1),
        (div_le_iff₀ hnR).mpr ((Nat.le_floor_iff (mul_nonneg hb0R hnR.le)).mp h2)⟩
  set d₀ := Nat.ceil ((a : ℝ) * (n : ℝ))
  set d₁ := Nat.floor ((b : ℝ) * (n : ℝ))
  rw [hS_eq, realAbsPrim_cast, realAbsPrim_cast]
  change _ ≤ F (b : ℝ) - F (a : ℝ) + 5 / (n : ℝ)
  by_cases hemp : d₁ < d₀
  · have hE : Finset.Icc d₀ d₁ = ∅ := by ext d; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hE, Finset.sum_empty, mul_zero]
    linarith [hF_mono (a : ℝ) (b : ℝ) habR, show (0 : ℝ) ≤ 5 / (n : ℝ) by positivity]
  · push Not at hemp
    have hcell : ∀ d ∈ Finset.Icc d₀ d₁,
        (n : ℝ)⁻¹ * |(d : ℝ) / (n : ℝ) - c| ≤
          (F (((d + 1 : ℕ) : ℝ) / (n : ℝ)) - F ((d : ℝ) / (n : ℝ))) + 1 / (n : ℝ) ^ 2 := fun d _ => by
      have hstep := realAbsPrim_sub_ge c ((d : ℝ) / (n : ℝ)) (((d + 1 : ℕ) : ℝ) / (n : ℝ))
        (div_le_div_of_nonneg_right (by push_cast; linarith) hnR.le)
      have hdiff : ((d + 1 : ℕ) : ℝ) / (n : ℝ) - (d : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
        push_cast; field_simp [hnR.ne']; ring
      rw [hdiff, inv_pow] at hstep
      dsimp only [F]; linarith [show (1 : ℝ) / (n : ℝ) ^ 2 = ((n : ℝ) ^ 2)⁻¹ from one_div _]
    have htel : (∑ d ∈ Finset.Icc d₀ d₁, (F (((d + 1 : ℕ) : ℝ) / (n : ℝ)) - F ((d : ℝ) / (n : ℝ)))) =
        F (((d₁ + 1 : ℕ) : ℝ) / (n : ℝ)) - F ((d₀ : ℝ) / (n : ℝ)) := by
      have hIcc : Finset.Icc d₀ d₁ = (Finset.range (d₁ - d₀ + 1)).image (fun k => d₀ + k) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨d - d₀, by omega, by omega⟩, fun ⟨k, hk, hEq⟩ => by omega⟩
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have ht := Finset.sum_range_sub (fun k => F (((d₀ + k : ℕ) : ℝ) / (n : ℝ))) (d₁ - d₀ + 1)
      rw [show d₀ + (d₁ - d₀ + 1) = d₁ + 1 by omega, Nat.add_zero] at ht
      convert ht using 2 with k _
    have hcard_le : ((Finset.Icc d₀ d₁).card : ℝ) ≤ (n : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have hfl : d₁ ≤ n := Nat.floor_le_of_le (by nlinarith)
      exact_mod_cast (by omega : d₁ + 1 - d₀ ≤ n + 1)
    have hFd0 : F (a : ℝ) ≤ F ((d₀ : ℝ) / (n : ℝ)) :=
      hF_mono _ _ ((le_div_iff₀ hnR).mpr (Nat.le_ceil _))
    have hFd1 : F (((d₁ + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ F (b : ℝ) + 2 / (n : ℝ) := by
      have hd1_le : ((d₁ + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (b : ℝ) + 1 / (n : ℝ) := by
        rw [div_le_iff₀ hnR]; push_cast
        have h1 : (d₁ : ℝ) ≤ (b : ℝ) * (n : ℝ) := Nat.floor_le (mul_nonneg hb0R hnR.le)
        have h2 : ((b : ℝ) + 1 / (n : ℝ)) * (n : ℝ) = (b : ℝ) * (n : ℝ) + 1 := by field_simp [hnR.ne']
        linarith
      have hsub : F (((d₁ + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ F ((b : ℝ) + 1 / (n : ℝ)) := hF_mono _ _ hd1_le
      set u := (b : ℝ) - c; set δ := (1 : ℝ) / (n : ℝ)
      have hδ0 : 0 ≤ δ := by positivity
      have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hnR.le
      have hbu : (b : ℝ) + δ - c = u + δ := by dsimp only [u]; ring
      have hu_hi : u ≤ 1 := by dsimp only [u, c]; linarith
      have hu_lo : -1 ≤ u := by dsimp only [u, c]; linarith
      have hstep2 : F ((b : ℝ) + δ) - F (b : ℝ) ≤ 2 * δ := by
        dsimp only [F]; rw [hbu]
        change (u + δ) * |u + δ| / 2 - u * |u| / 2 ≤ 2 * δ
        by_cases hu0 : 0 ≤ u
        · rw [abs_of_nonneg hu0, abs_of_nonneg (by linarith only [hu0, hδ0] : 0 ≤ u + δ)]
          nlinarith only [hu0, hu_hi, hδ0, hδ1]
        · push Not at hu0
          by_cases huv : u + δ ≤ 0
          · rw [abs_of_neg hu0, abs_of_nonpos huv]; nlinarith only [hu0, hu_lo, huv, hδ0, hδ1]
          · push Not at huv; rw [abs_of_neg hu0, abs_of_pos huv]; nlinarith only [hu0, hu_lo, huv, hδ0, hδ1]
      have h2δ : 2 * δ = 2 / (n : ℝ) := by dsimp only [δ]; ring
      linarith only [hsub, hstep2, h2δ]
    have herr_sum : ((Finset.Icc d₀ d₁).card : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 2 / (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [mul_one_div, div_le_div_iff₀ (pow_pos hnR 2) hnR]; nlinarith
    calc (n : ℝ)⁻¹ * ∑ d ∈ Finset.Icc d₀ d₁, |(d : ℝ) / (n : ℝ) - c|
        = ∑ d ∈ Finset.Icc d₀ d₁, (n : ℝ)⁻¹ * |(d : ℝ) / (n : ℝ) - c| := Finset.mul_sum ..
      _ ≤ ∑ d ∈ Finset.Icc d₀ d₁,
            ((F (((d + 1 : ℕ) : ℝ) / (n : ℝ)) - F ((d : ℝ) / (n : ℝ))) + 1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hcell
      _ = (F (((d₁ + 1 : ℕ) : ℝ) / (n : ℝ)) - F ((d₀ : ℝ) / (n : ℝ))) +
          ((Finset.Icc d₀ d₁).card : ℝ) * (1 / (n : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, htel, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F (b : ℝ) - F (a : ℝ)) + 4 / (n : ℝ) := by
          have h22 : (2 : ℝ) / (n : ℝ) + 2 / (n : ℝ) = 4 / (n : ℝ) := by ring
          linarith only [hFd0, hFd1, herr_sum, h22]
      _ ≤ (F (b : ℝ) - F (a : ℝ)) + 5 / (n : ℝ) := by
          have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          have h45 : (4 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 5 / (n : ℝ) := by ring
          linarith only [h1n, h45]

/-- All 8 nonzero boxes satisfy `dY < l` in addition to `eightBoxParametersOK` (needed for
`roughPartMass_le_eightBoxDensity` on the `Y`-side!). -/
theorem eight_box_dY_lt_l :
    ((List.range 4).all fun i => (List.range (i + 1)).all fun j =>
      let a := eightBoxKnots[i]?.getD 0
      let b := eightBoxKnots[i + 1]?.getD 0
      let l := eightBoxKnots[j]?.getD 0
      let e := eightBoxKnots[j + 1]?.getD 0
      let dY := min (1 - 2 * b) ((1 + a) / 4) - 1 / 10000
      decide (eightBoxDeleted a b l e ∨ dY < l)) = true := by
  norm_num [eightBoxDeleted, eightBoxKnots, List.range_succ, min_def]

/-- **Honest Minimal Engine Bundle for Proposition 4.2 (Zero `eight_box_middle_bound`!)**:
Holds *only* `AllOddTwoEngineCore F` plus the two elementary paper engines from Section 2:
Cor 2.4(1) minimal-prime deletion on `empiricalPairMeasure` and Prop 2.6 four-margin reflection
cancellation on `roughDiscrepancy`. Zero `eight_box_middle_bound`, zero `zero_auto_middle_bound`,
zero unsigned vanishing, zero `L_{R/2}`, zero Buchstab assumptions! -/
structure AllOddBoxEngines (F : Type*) [Field F] [Fintype F] : Prop where
  /-- Elementary two-engine core (Prop 2.3 + Cor 2.4(1) + Prop 2.6 for Lemma 4.1). -/
  core : AllOddTwoEngineCore F
  /-- **Cor 2.4(1) minimal-prime deletion on `Y`** (at `dY < min (1 - 2b) ((1 + a) / 4)`). -/
  min_prime_deletion_Y :
    ∀ (c a b l e dY : ℝ), 0 < c → 0 < dY → dY < min (1 - 2 * b) ((1 + a) / 4) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        empiricalPairMeasure F κ n slope h (markZc n c (Set.Ico a b)) (markZc n c (Set.Ico l e)) -
        empiricalPairMeasure F κ n slope h (markZc n c (Set.Ico a b)) (minGeMark n dY (markZc n c (Set.Ico l e))))
  /-- **Cor 2.4(1) minimal-prime deletion on `X`** (at `dX < min l (1 - 2 * (e + R))`). -/
  min_prime_deletion_X :
    ∀ (c a b l e dY dX R : ℝ), 0 < c → 0 < dX → 0 < R → dX < min l (1 - 2 * (e + R)) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        empiricalPairMeasure F κ n slope h (markZc n c (Set.Ico a b)) (minGeMark n dY (markZc n c (Set.Ico l e))) -
        empiricalPairMeasure F κ n slope h (minGeMark n dX (markZc n c (Set.Ico a b))) (minGeMark n dY (markZc n c (Set.Ico l e))))
  /-- **Prop 2.6 four-margin reflection cancellation** on deleted boxes. -/
  reflection_vanish :
    ∀ (c a b l e : ℝ), 0 < c →
      17 / 50 ≤ l → 0 < 2 * a + 3 * l - 2 → 0 < 4 * a + 3 * l - 3 →
      0 < 9 * a + 2 * l - 5 → 0 < 1 - 3 * b + 2 * l →
      VanishesUniformly (F := F) (fun κ n slope h =>
        roughDiscrepancy F κ n slope h (markZc n c (Set.Ico a b)) (markZc n c (Set.Ico l e)))

/-- Exact pointwise bound: `|minGeMark n d (markZc n c (Set.Ico a b)) m| ≤ minDeletedWeightedBandType n ⌊d*n⌋ ⌊d*n⌋ a b (fun t => |t - c|) m`
for `b < 1/2`. -/
theorem abs_minGeMark_markZc_le_band {n : ℕ} (hn : 0 < n) {c d a b : ℝ} (hd : 0 ≤ d) (hb : b < 1 / 2)
    (m : Multiset ℕ) :
    |minGeMark n d (markZc n c (Set.Ico a b)) m| ≤
      minDeletedWeightedBandType n (Nat.floor (d * (n : ℝ))) (Nat.floor (d * (n : ℝ))) a b
        (fun t => |t - c|) m := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold minGeMark
  split_ifs with hmin
  · unfold markZc markZ OddTwin.Mark.Z minDeletedWeightedBandType
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have hmass_eq : mass (partWeight n m) s = ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass partWeight; rw [Nat.cast_sum, Finset.sum_div]
    have hcut1 : ∀ x ∈ s, Nat.floor (d * (n : ℝ)) < x.1.1 := fun x _ => by
      have hx := hmin x.1.1 (mem_partLabels.mp x.2).1
      exact_mod_cast (lt_of_le_of_lt (Nat.floor_le (mul_nonneg hd hnR.le)) hx)
    have hcut2 : ∀ x ∈ sᶜ, Nat.floor (d * (n : ℝ)) < x.1.1 := fun x _ => by
      have hx := hmin x.1.1 (mem_partLabels.mp x.2).1
      exact_mod_cast (lt_of_le_of_lt (Nat.floor_le (mul_nonneg hd hnR.le)) hx)
    rw [hmass_eq]
    by_cases hm : ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Ico a b
    · have hlt : ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ≠ 1 / 2 := (lt_trans hm.2 hb).ne
      rw [ite_eq_left hm, ite_eq_left ⟨hcut1, hcut2, hm.1, hm.2.le⟩,
        tieWeight, ite_eq_right hlt, one_mul, abs_mul,
        show |mobiusSign sᶜ| = 1 by unfold mobiusSign; rw [abs_pow, abs_neg, abs_one, one_pow],
        mul_one]
    · rw [ite_eq_right hm, abs_zero]
      split_ifs <;> positivity
  · rw [abs_zero]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Exact pointwise bound: `|minGeMark n dY (markZc n c (Set.Ico l e)) m| ≤ stratifiedSquareType n r dY l e (fun v => |v - c|) (roughSelbergLam y r) m`
whenever `r < dY * n` and `e < 1/2` (because `L_{r, y}(Y \ U) = 1`!). -/
theorem abs_minGeMark_markZc_le_stratifiedSquare {n y r : ℕ} (hn : 0 < n)
    {c dY l e : ℝ} (he : e < 1 / 2) (hr_lt : (r : ℝ) < dY * (n : ℝ)) (m : Multiset ℕ) :
    |minGeMark n dY (markZc n c (Set.Ico l e)) m| ≤
      stratifiedSquareType n r dY l e (fun v => |v - c|) (roughSelbergLam y r) m := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold minGeMark
  split_ifs with hmin
  · unfold markZc markZ OddTwin.Mark.Z stratifiedSquareType
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    have hu_min : ∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ) := fun x _ => hmin x.1.1 (mem_partLabels.mp x.2).1
    have hL1 : (∑ d : Finset ↥(partLabels m),
        if Disjoint d u ∧ (∑ x ∈ d, x.1.1) ≤ r
        then mobiusSign d * roughSelbergLam y r n (d.val.map fun x => x.1.1) else 0) = 1 := by
      rw [Finset.sum_eq_single (∅ : Finset ↥(partLabels m))]
      · simp [mobiusSign, roughSelbergLam, (roughCumMass_pos y r).ne']
      · intro d _ hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hsumR : (r : ℝ) < ((∑ z ∈ d, z.1.1 : ℕ) : ℝ) :=
          lt_of_lt_of_le (hr_lt.trans (hmin x.1.1 (mem_partLabels.mp x.2).1))
            (by exact_mod_cast Finset.single_le_sum (f := fun z : ↥(partLabels m) => z.1.1) (fun _ _ => Nat.zero_le _) hx)
        have hsumN : ¬ (∑ z ∈ d, z.1.1) ≤ r := fun hle => not_lt_of_ge (by exact_mod_cast hle) hsumR
        rw [ite_eq_right fun h => hsumN h.2]
      · simp
    by_cases hm : mass (partWeight n m) u ∈ Set.Ico l e
    · have hlt : mass (partWeight n m) u ≠ 1 / 2 := (lt_trans hm.2 he).ne
      rw [ite_eq_left hm, ite_eq_left ⟨hu_min, hm.1, hm.2.le⟩, hL1, one_pow, mul_one,
        tieWeight, ite_eq_right hlt, one_mul, abs_mul,
        show |mobiusSign uᶜ| = 1 by unfold mobiusSign; rw [abs_pow, abs_neg, abs_one, one_pow],
        mul_one]
    · rw [ite_eq_right hm, abs_zero]
      split_ifs <;> positivity
  · rw [abs_zero]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- **Exact `modelMeasure` Upper Bound for `stratifiedSquareType` with `roughSelbergLam`**! -/
theorem modelMeasure_stratifiedSquare_roughSelberg_le {κ : ℝ} {n r y_d : ℕ}
    (hn : 0 < n) (hy_le : roughCutoff κ n ≤ y_d) {dY l e : ℝ}
    (hdY : y_d = Nat.floor (dY * (n : ℝ))) (hdY0 : 0 ≤ dY) (φ : ℝ → ℝ) (hφ : ∀ t, 0 ≤ φ t) :
    modelMeasure κ n (stratifiedSquareType n r dY l e φ (roughSelbergLam (roughCutoff κ n) r)) ≤
      (n : ℝ) * ∑ d ∈ (Finset.range (n + 1)).filter
          (fun (d : ℕ) => l ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ e),
        φ ((d : ℝ) / (n : ℝ)) * roughPartMass y_d d *
          ∑ p ∈ roughPartitions (n - d) (roughCutoff κ n),
            partWeightRaw p.parts * (roughSelbergWeight (roughCutoff κ n) r p.parts) ^ 2 := by
  set y := roughCutoff κ n
  -- Bound via `roughPartitions_split_mul` directly on `(u, uᶜ)`.
  unfold modelMeasure
  simp_rw [lambdaWeight_eq_mul_partWeightRaw, mul_assoc]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  let fU (t : Multiset ℕ) : ℝ :=
    if (∀ x ∈ t, y_d < x) ∧ l ≤ (t.sum : ℝ) / (n : ℝ) ∧ (t.sum : ℝ) / (n : ℝ) ≤ e
    then φ ((t.sum : ℝ) / (n : ℝ)) else 0
  let gC (t : Multiset ℕ) : ℝ := (roughSelbergWeight y r t) ^ 2
  have hpt : ∀ m ∈ roughPartitions n y,
      stratifiedSquareType n r dY l e φ (roughSelbergLam y r) m.parts ≤
      ∑ u : Finset ↥(partLabels m.parts),
        fU (u.val.map fun x => x.1.1) * gC (uᶜ.val.map fun x => x.1.1) := fun m _ => by
    unfold stratifiedSquareType
    refine Finset.sum_le_sum fun u _ => ?_
    have hmass_eq : mass (partWeight n m.parts) u = (((u.val.map fun x => x.1.1).sum : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass partWeight; rw [← Finset.sum_div]; congr 1
      rw [Finset.sum_eq_multiset_sum, Nat.cast_multiset_sum, Multiset.map_map]; rfl
    rw [hmass_eq]
    by_cases hu : (∀ x ∈ u, dY * (n : ℝ) < (x.1.1 : ℝ)) ∧
        l ≤ (((u.val.map fun x => x.1.1).sum : ℕ) : ℝ) / (n : ℝ) ∧
        (((u.val.map fun x => x.1.1).sum : ℕ) : ℝ) / (n : ℝ) ≤ e
    · have hmin_yd : ∀ x ∈ (u.val.map fun z => z.1.1), y_d < x := fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
        have hlt := hu.1 z hz
        rw [hdY]; exact_mod_cast (lt_of_le_of_lt (Nat.floor_le (by positivity)) hlt)
      have hL_eq : (∑ d : Finset ↥(partLabels m.parts),
          if Disjoint d u ∧ (∑ x ∈ d, x.1.1) ≤ r
          then mobiusSign d * roughSelbergLam y r n (d.val.map fun x => x.1.1) else 0) =
          roughSelbergWeight y r (uᶜ.val.map fun x => x.1.1) := by
        let mc : Multiset ℕ := uᶜ.val.map fun x => x.1.1
        let ec : ↥uᶜ ≃ ↥(partLabels mc) := partLabelsComplEquiv m.parts u
        have hec_deg : ∀ x : ↥uᶜ, (ec x).1.1 = x.1.1.1 := partLabelsComplEquiv_deg m.parts u
        let liftc (S : Finset ↥(partLabels mc)) : Finset ↥(partLabels m.parts) :=
          S.map ⟨fun z => (ec.symm z).1, fun z₁ z₂ h => ec.symm.injective (Subtype.ext h)⟩
        let dropc (T : Finset ↥(partLabels m.parts)) : Finset ↥(partLabels mc) :=
          (uᶜ.attach.filter fun x => x.1 ∈ T).map ec.toEmbedding
        unfold roughSelbergWeight
        rw [← Finset.sum_filter]
        symm
        rw [Finset.mul_sum]
        rw [show (∑ s : Finset ↥(partLabels mc),
            (roughCumMass y r)⁻¹ *
              if (∑ x ∈ s, x.1.1) ≤ r then mobiusSign s * roughCumMass y (r - ∑ x ∈ s, x.1.1) else 0) =
          ∑ s ∈ (Finset.univ : Finset (Finset ↥(partLabels mc))).filter (fun s => (∑ x ∈ s, x.1.1) ≤ r),
            (roughCumMass y r)⁻¹ * (mobiusSign s * roughCumMass y (r - ∑ x ∈ s, x.1.1)) by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring]
        refine Finset.sum_nbij' liftc dropc ?_ ?_ ?_ ?_ ?_
        · intro S hS
          have hSr := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.disjoint_left.mpr fun x hxS hxu => by
              obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hxS
              exact (Finset.mem_compl.mp (ec.symm z).2) hxu, ?_⟩
          have hdeg : (∑ x ∈ liftc S, x.1.1) = ∑ z ∈ S, z.1.1 := by
            dsimp only [liftc]; rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun z _ => by
              have := hec_deg (ec.symm z); rw [ec.apply_symm_apply] at this; exact this.symm
          omega
        · intro T hT
          have ⟨hTu, hTr⟩ := (Finset.mem_filter.mp hT).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hdeg : (∑ z ∈ dropc T, z.1.1) = ∑ x ∈ T, x.1.1 := by
            dsimp only [dropc]; rw [Finset.sum_map]
            calc ∑ x ∈ uᶜ.attach.filter (fun x => x.1 ∈ T), (ec x).1.1
                = ∑ x ∈ uᶜ.attach.filter (fun x => x.1 ∈ T), x.1.1.1 :=
                  Finset.sum_congr rfl fun x _ => hec_deg x
              _ = ∑ x ∈ T, x.1.1 := Finset.sum_bij (fun x _ => x.1)
                  (fun x hx => (Finset.mem_filter.mp hx).2)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun x hxT => ⟨⟨x, Finset.mem_compl.mpr (Finset.disjoint_left.mp hTu hxT)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxT⟩, rfl⟩)
                  (fun _ _ => rfl)
          omega
        · intro S _
          ext z; simp only [dropc, liftc, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, ⟨w, hw, hwx⟩, heq⟩
            have hxe : x = ec.symm w := Subtype.ext hwx.symm
            rw [← heq, hxe, ec.apply_symm_apply]; exact hw
          · intro hz; exact ⟨ec.symm z, ⟨z, hz, rfl⟩, ec.apply_symm_apply z⟩
        · intro T hT
          have hTu := (Finset.mem_filter.mp hT).2.1
          ext x; simp only [dropc, liftc, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨z, ⟨w, hwT, hzw⟩, hzx⟩
            have h1 : (ec.symm (ec w)).1 = x := by
              rw [← hzw] at hzx; exact hzx
            rw [ec.symm_apply_apply] at h1
            rwa [← h1]
          · intro hxT
            have hxC : x ∈ uᶜ := Finset.mem_compl.mpr (Finset.disjoint_left.mp hTu hxT)
            exact ⟨ec ⟨x, hxC⟩, ⟨⟨x, hxC⟩, hxT, rfl⟩,
              congrArg Subtype.val (ec.symm_apply_apply ⟨x, hxC⟩)⟩
        · intro S hS
          have hSr := (Finset.mem_filter.mp hS).2
          have hdeg : (∑ x ∈ liftc S, x.1.1) = ∑ z ∈ S, z.1.1 := by
            dsimp only [liftc]; rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun z _ => by
              have := hec_deg (ec.symm z); rw [ec.apply_symm_apply] at this; exact this.symm
          have hcard : (liftc S).card = S.card := Finset.card_map _
          have hsum_m : ((liftc S).val.map fun x => x.1.1).sum = ∑ z ∈ S, z.1.1 := hdeg
          unfold roughSelbergLam mobiusSign
          rw [hsum_m, hcard, ite_eq_left hSr]; ring
      rw [ite_eq_left hu, hL_eq]
      dsimp only [fU, gC]; rw [ite_eq_left ⟨hmin_yd, hu.2.1, hu.2.2⟩]
    · rw [ite_eq_right hu]; exact mul_nonneg (by dsimp only [fU]; split_ifs; exact hφ _; exact le_rfl)
        (sq_nonneg _)
  calc ∑ m ∈ roughPartitions n y, partWeightRaw m.parts *
          stratifiedSquareType n r dY l e φ (roughSelbergLam y r) m.parts
      ≤ ∑ m ∈ roughPartitions n y, partWeightRaw m.parts *
          ∑ u : Finset ↥(partLabels m.parts),
            fU (u.val.map fun x => x.1.1) * gC (uᶜ.val.map fun x => x.1.1) :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hpt m hm) (partWeightRaw_nonneg _)
    _ = ∑ d ∈ Finset.range (n + 1),
          (∑ p ∈ roughPartitions d y, partWeightRaw p.parts * fU p.parts) *
          (∑ p ∈ roughPartitions (n - d) y, partWeightRaw p.parts * gC p.parts) :=
        roughPartitions_split_mul n y fU gC
    _ = ∑ d ∈ (Finset.range (n + 1)).filter
          (fun (d : ℕ) => l ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ e),
          φ ((d : ℝ) / (n : ℝ)) * roughPartMass y_d d *
            ∑ p ∈ roughPartitions (n - d) y, partWeightRaw p.parts * (roughSelbergWeight y r p.parts) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hle : l ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ e
        · rw [ite_eq_left hle]
          have hfd : (∑ p ∈ roughPartitions d y, partWeightRaw p.parts * fU p.parts) =
              φ ((d : ℝ) / (n : ℝ)) * roughPartMass y_d d := by
            have hsub : roughPartitions d y_d ⊆ roughPartitions d y := fun p hp =>
              mem_roughPartitions.mpr fun j hj => lt_of_le_of_lt hy_le (mem_roughPartitions.mp hp j hj)
            calc ∑ p ∈ roughPartitions d y, partWeightRaw p.parts * fU p.parts
                = ∑ p ∈ roughPartitions d y_d, partWeightRaw p.parts * fU p.parts := by
                  symm
                  refine Finset.sum_subset hsub fun p _ hnot => ?_
                  have hbad : ¬ ∀ j ∈ p.parts, y_d < j := fun h => hnot (mem_roughPartitions.mpr h)
                  dsimp only [fU]; rw [ite_eq_right (fun h => hbad h.1), mul_zero]
              _ = ∑ p ∈ roughPartitions d y_d, partWeightRaw p.parts * φ ((d : ℝ) / (n : ℝ)) :=
                  Finset.sum_congr rfl fun p hp => by
                    dsimp only [fU]; rw [p.parts_sum, ite_eq_left ⟨mem_roughPartitions.mp hp, hle⟩]
              _ = φ ((d : ℝ) / (n : ℝ)) * roughPartMass y_d d := by
                  rw [← Finset.sum_mul, mul_comm]; rfl
          rw [hfd]
        · rw [ite_eq_right hle]
          have hz : (∑ p ∈ roughPartitions d y, partWeightRaw p.parts * fU p.parts) = 0 :=
            Finset.sum_eq_zero fun p _ => by
              dsimp only [fU]; rw [p.parts_sum, ite_eq_right (fun h => hle h.2), mul_zero]
          rw [hz, zero_mul]
    _ ≤ _ := le_of_eq (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)

/-- Helper: `eightBoxDensity` cast to `ℝ` equals `max (1 / t) ((71 / 125) / d)`. -/
theorem eightBoxDensity_cast (t d : ℚ) :
    (eightBoxDensity t d : ℝ) = max (1 / (t : ℝ)) ((buchstabEnvelopeConstant : ℝ) / (d : ℝ)) := by
  unfold eightBoxDensity; push_cast; rfl

/-- Helper: `n * roughPartMass ⌊d * n⌋₊ k ≤ eightBoxDensity t d'`. -/
theorem mul_roughPartMass_le_eightBoxDensity_slack {n k : ℕ} {t d d' : ℚ}
    (hn : 0 < n) (ht0 : 0 < t) (hd'0 : 0 < d') (hkt : (t : ℝ) * (n : ℝ) ≤ (k : ℝ))
    (hyd_pos : 1 ≤ Nat.floor ((d : ℝ) * (n : ℝ)))
    (hyd_ge : (d' : ℝ) * (n : ℝ) ≤ (Nat.floor ((d : ℝ) * (n : ℝ)) : ℝ))
    (hcut : Nat.floor ((d : ℝ) * (n : ℝ)) + 1 ≤ k) :
    (n : ℝ) * roughPartMass (Nat.floor ((d : ℝ) * (n : ℝ))) k ≤ (eightBoxDensity t d' : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := roughPartMass_le_eightBoxDensity hyd_pos hcut
  rw [eightBoxDensity_cast]
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
  have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'0
  calc (n : ℝ) * roughPartMass (Nat.floor ((d : ℝ) * (n : ℝ))) k
      ≤ (n : ℝ) * max (1 / (k : ℝ)) ((buchstabEnvelopeConstant : ℝ) / (Nat.floor ((d : ℝ) * (n : ℝ)) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hnR.le
    _ = max ((n : ℝ) / (k : ℝ)) ((n : ℝ) * (buchstabEnvelopeConstant : ℝ) / (Nat.floor ((d : ℝ) * (n : ℝ)) : ℝ)) := by
        rw [mul_max_of_nonneg _ _ hnR.le]; congr 1 <;> ring
    _ ≤ max (1 / (t : ℝ)) ((buchstabEnvelopeConstant : ℝ) / (d' : ℝ)) := by
        refine max_le_max ?_ ?_
        · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) htR]; linarith
        · rw [div_le_div_iff₀ (Nat.cast_pos.mpr hyd_pos) hd'R]
          have hbc : (0 : ℝ) ≤ (buchstabEnvelopeConstant : ℝ) := by
            unfold buchstabEnvelopeConstant; norm_num
          nlinarith

/-- Clamped absolute value `t ↦ min |t - 425/1000| 1` (globally `∈ [0, 1]`, equals `|t - 425/1000|` on `[0, 1]`). -/
def absSub425Clamp (t : ℝ) : ℝ := min |t - 425 / 1000| 1

theorem absSub425Clamp_nonneg (t : ℝ) : 0 ≤ absSub425Clamp t := le_min (abs_nonneg _) zero_le_one

theorem abs_absSub425Clamp_le_one (t : ℝ) : |absSub425Clamp t| ≤ 1 := by
  rw [abs_of_nonneg (absSub425Clamp_nonneg t)]; exact min_le_right _ _

theorem absSub425Clamp_eq_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    absSub425Clamp t = |t - 425 / 1000| :=
  min_eq_left (by rw [abs_le]; constructor <;> linarith)

/-- Exact zero-sum lemma for the deleted corner cell `(0, 0)` (`e ≤ dY`, `0 < l`):
once `min(Y) > dY * n`, NO subset `U ⊆ Y` has mass in `[l, e]`. -/
theorem minGeMark_markZc_eq_zero_of_le {n : ℕ} (hn : 0 < n) {c dY l e : ℝ}
    (hl : 0 < l) (he : e ≤ dY) (m : Multiset ℕ) :
    minGeMark n dY (markZc n c (Set.Ico l e)) m = 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold minGeMark
  split_ifs with hmin
  · unfold markZc markZ OddTwin.Mark.Z
    refine Finset.sum_eq_zero fun s _ => ?_
    refine ite_eq_right fun hs => ?_
    have hne : s.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have h0 : mass (partWeight n m) s = 0 := by simp [hem, mass]
      linarith [hs.1]
    obtain ⟨x, hx⟩ := hne
    have hgt : dY * (n : ℝ) < (x.1.1 : ℝ) := hmin x.1.1 (mem_partLabels.mp x.2).1
    have hle_sum : (x.1.1 : ℝ) ≤ ∑ z ∈ s, (z.1.1 : ℝ) :=
      Finset.single_le_sum (f := fun z : ↥(partLabels m) => (z.1.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) hx
    have hmass_gt : dY < mass (partWeight n m) s := by
      unfold mass partWeight; rw [← Finset.sum_div, lt_div_iff₀ hnR]; linarith
    linarith [hs.2]
  · rfl

/-- **Deleted-Box Vanishing (Prop 4.2, cells `(0, 0)` and `(3, 3)`)**:
Whenever `eightBoxDeleted a b l e` holds (`0 < l`, `e < 1/2`), `AllOddBoxEngines F` yields
`roughDiscrepancy κ n slope h (markZc n c [a, b)) (markZc n c [l, e)) = o*(1)`! -/
theorem allOdd_eightBox_deleted_box_vanish {F : Type*} [Field F] [Fintype F]
    (H : AllOddBoxEngines F) {i j : ℕ} (hi : i < 4) (hj : j ≤ i)
    (hdel : eightBoxDeleted (eightBoxKnots[i]?.getD 0) (eightBoxKnots[i + 1]?.getD 0)
        (eightBoxKnots[j]?.getD 0) (eightBoxKnots[j + 1]?.getD 0)) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      roughDiscrepancy F κ n slope h
        (markZc n (425 / 1000) (Set.Ico (eightBoxKnots[i]?.getD 0 : ℝ) (eightBoxKnots[i + 1]?.getD 0 : ℝ)))
        (markZc n (425 / 1000) (Set.Ico (eightBoxKnots[j]?.getD 0 : ℝ) (eightBoxKnots[j + 1]?.getD 0 : ℝ)))) := by
  set a : ℚ := eightBoxKnots[i]?.getD 0
  set b : ℚ := eightBoxKnots[i + 1]?.getD 0
  set l : ℚ := eightBoxKnots[j]?.getD 0
  set e : ℚ := eightBoxKnots[j + 1]?.getD 0
  have hknots : 0 < a ∧ a ≤ b ∧ b ≤ 475 / 1000 ∧ 0 < l ∧ l ≤ e ∧ e ≤ 475 / 1000 := by
    have h1 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have h2 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp [a, b, l, e, eightBoxKnots] at * <;> norm_num
  rcases hdel with hed | hrefl
  · set dY : ℚ := min (1 - 2 * b) ((1 + a) / 4) - 1 / 10000
    have hdY0 : (0 : ℝ) < (dY : ℝ) := by
      have : (0 : ℚ) < dY := by
        have hb' := hknots.2.2.1; have ha' := hknots.1
        have : min (1 - 2 * b) ((1 + a) / 4) ≥ 5 / 100 := by
          exact le_min (by linarith) (by linarith)
        dsimp only [dY]; linarith
      exact_mod_cast this
    have hdelY := H.min_prime_deletion_Y (425 / 1000) (a : ℝ) (b : ℝ) (l : ℝ) (e : ℝ) (dY : ℝ)
      (by norm_num) hdY0 (by exact_mod_cast (show dY < min (1 - 2 * b) ((1 + a) / 4) by dsimp only [dY]; linarith))
    have hvan_mI := modelMeasure_markZc_tendsto_zero (F := F) (a := a) (b := b) (c := (425 / 1000 : ℚ))
      (by linarith [hknots.2.2.1]) (Set.Ico (a : ℝ) (b : ℝ)) (fun _ ht => ⟨ht.1, ht.2.le⟩)
    have hvan_mJ := modelMeasure_markZc_tendsto_zero (F := F) (a := l) (b := e) (c := (425 / 1000 : ℚ))
      (by linarith [hknots.2.2.2.2.2]) (Set.Ico (l : ℝ) (e : ℝ)) (fun _ ht => ⟨ht.1, ht.2.le⟩)
    rw [show ((425 / 1000 : ℚ) : ℝ) = (425 / 1000 : ℝ) by push_cast; rfl] at hvan_mI hvan_mJ
    refine vanishesUniformly_roughDiscrepancy_of_directed F
      (fun n => markZc n (425 / 1000) (Set.Ico (a : ℝ) (b : ℝ)))
      (fun n => markZc n (425 / 1000) (Set.Ico (l : ℝ) (e : ℝ))) ?_
    intro ε hε
    obtain ⟨κ1, hκ1, H1⟩ := hdelY (ε / 2) (by linarith)
    obtain ⟨κ2, hκ2, H2⟩ := hvan_mI 1 one_pos
    obtain ⟨κ3, hκ3, H3⟩ := hvan_mJ (ε / 2) (by linarith)
    refine ⟨min κ1 (min κ2 κ3), lt_min hκ1 (lt_min hκ2 hκ3), fun κ hκ0 hκle => ?_⟩
    filter_upwards [eventually_ge_atTop 1,
      H1 κ hκ0 (hκle.trans (min_le_left _ _)),
      H2 κ hκ0 (hκle.trans ((min_le_right _ _).trans (min_le_left _ _))),
      H3 κ hκ0 (hκle.trans ((min_le_right _ _).trans (min_le_right _ _)))]
      with n hn1 h1 h2 h3 slope h hh
    have hzero : empiricalPairMeasure F κ n slope h
        (markZc n (425 / 1000) (Set.Ico (a : ℝ) (b : ℝ)))
        (minGeMark n (dY : ℝ) (markZc n (425 / 1000) (Set.Ico (l : ℝ) (e : ℝ)))) = 0 := by
      unfold empiricalPairMeasure AsymmetricRough.pairSum
      refine (congrArg (_ * ·) (Finset.sum_eq_zero fun A _ => ?_)).trans (mul_zero _)
      have hl0R : (0 : ℝ) < (l : ℝ) := (Rat.cast_pos (K := ℝ)).mpr hknots.2.2.2.1
      have hedR : (e : ℝ) ≤ (dY : ℝ) := (Rat.cast_le (K := ℝ)).mpr hed
      dsimp only
      rw [minGeMark_markZc_eq_zero_of_le hn1 hl0R hedR, mul_zero, ite_self]
    have h1' := h1 slope h hh; rw [hzero, sub_zero] at h1'
    have hmod : |modelMeasure κ n (markZc n (425 / 1000) (Set.Ico (a : ℝ) (b : ℝ))) *
        modelMeasure κ n (markZc n (425 / 1000) (Set.Ico (l : ℝ) (e : ℝ)))| ≤ ε / 2 := by
      rw [abs_mul]
      exact (mul_le_mul (h2 slope h hh) (h3 slope h hh) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    unfold directedRoughDiscrepancy
    linarith [abs_sub (empiricalPairMeasure F κ n slope h
        (markZc n (425 / 1000) (Set.Ico (a : ℝ) (b : ℝ)))
        (markZc n (425 / 1000) (Set.Ico (l : ℝ) (e : ℝ))))
      (modelMeasure κ n (markZc n (425 / 1000) (Set.Ico (a : ℝ) (b : ℝ))) *
        modelMeasure κ n (markZc n (425 / 1000) (Set.Ico (l : ℝ) (e : ℝ))))]
  · obtain ⟨h17, h1, h2, h3, h4⟩ := hrefl
    have h17R : (17 / 50 : ℝ) ≤ (l : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr (show (17 / 50 : ℚ) ≤ l by linarith)
      push_cast at h; exact h
    have h1R : (0 : ℝ) < 2 * (a : ℝ) + 3 * (l : ℝ) - 2 := by
      have h := (Rat.cast_lt (K := ℝ)).mpr h1; push_cast at h; exact h
    have h2R : (0 : ℝ) < 4 * (a : ℝ) + 3 * (l : ℝ) - 3 := by
      have h := (Rat.cast_lt (K := ℝ)).mpr h2; push_cast at h; exact h
    have h3R : (0 : ℝ) < 9 * (a : ℝ) + 2 * (l : ℝ) - 5 := by
      have h := (Rat.cast_lt (K := ℝ)).mpr h3; push_cast at h; exact h
    have h4R : (0 : ℝ) < 1 - 3 * (b : ℝ) + 2 * (l : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).mpr h4; push_cast at h; exact h
    exact H.reflection_vanish (425 / 1000) (a : ℝ) (b : ℝ) (l : ℝ) (e : ℝ) (by norm_num)
      h17R h1R h2R h3R h4R

set_option maxHeartbeats 2400000 in
/-- **Single-Box Empirical-to-Model Bound (Prop 4.2, all 8 nonzero boxes)**:
For every ordered box `(i, j)` with `0 ≤ j ≤ i ≤ 3` and `¬ eightBoxDeleted`,
`AllOddBoxEngines F` + Section 1 (`abs_directedRoughDiscrepancy_subsetUnsignedMark_nonneg_le`) +
Section 2 (`modelMeasure_markZc_tendsto_zero`, `roughSelberg_second_moment_upper`) +
`roughPartMass_le_eightBoxDensity` unconditionally prove
`|D(Z_i, Z_j)| ≤ (if i = j then 1/2 else 1)⁻¹ * eightBoxCost i j + ε`! -/
theorem allOdd_eightBox_single_box_bound {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) (H : AllOddBoxEngines F) {i j : ℕ}
    (hi : i < 4) (hj : j ≤ i)
    (hndel : ¬ eightBoxDeleted (eightBoxKnots[i]?.getD 0) (eightBoxKnots[i + 1]?.getD 0)
        (eightBoxKnots[j]?.getD 0) (eightBoxKnots[j + 1]?.getD 0)) :
    ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ᶠ n : ℕ in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        |roughDiscrepancy F κ n slope h
            (markZc n (425 / 1000) (Set.Ico (eightBoxKnots[i]?.getD 0 : ℝ) (eightBoxKnots[i + 1]?.getD 0 : ℝ)))
            (markZc n (425 / 1000) (Set.Ico (eightBoxKnots[j]?.getD 0 : ℝ) (eightBoxKnots[j + 1]?.getD 0 : ℝ)))| ≤
          ((if i = j then (1 / 2 : ℝ) else 1)⁻¹) * (eightBoxCost i j : ℝ) + ε := by
  set a : ℚ := eightBoxKnots[i]?.getD 0
  set b : ℚ := eightBoxKnots[i + 1]?.getD 0
  set l : ℚ := eightBoxKnots[j]?.getD 0
  set e : ℚ := eightBoxKnots[j + 1]?.getD 0
  set dY : ℚ := min (1 - 2 * b) ((1 + a) / 4) - 1 / 10000
  set R : ℚ := min ((1 - 2 * e) / 6) (199 / 100 * dY)
  set dX : ℚ := min l (1 - 2 * e - 2 * R) - 1 / 10000
  have hok_all : eightBoxParametersOK i j := by
    have h := eight_box_parameters_ok
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h i hi j (by omega)
  have hdYl_all : eightBoxDeleted a b l e ∨ dY < l := by
    have h := eight_box_dY_lt_l
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h i hi j (by omega)
  have hdYl : dY < l := hdYl_all.resolve_left hndel
  obtain ⟨hdY0, hR0, hR2dY, hdX0, hdXl, hdX_room⟩ := hok_all.resolve_left hndel
  have hknots : 0 < a ∧ a ≤ b ∧ b ≤ 475 / 1000 ∧ 0 < l ∧ l ≤ e ∧ e ≤ 475 / 1000 ∧ l ≤ a := by
    have h1 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have h2 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp [a, b, l, e, eightBoxKnots] at * <;> norm_num
  obtain ⟨ha0, hab, hb475, hl0, hle, he475, hla⟩ := hknots
  have hcost_eq : ((if i = j then (1 / 2 : ℝ) else 1)⁻¹) * (eightBoxCost i j : ℝ) =
      ((eightBoxPrimitive b : ℝ) - (eightBoxPrimitive a : ℝ)) *
      ((eightBoxPrimitive e : ℝ) - (eightBoxPrimitive l : ℝ)) *
      (eightBoxDensity a dX : ℝ) * (eightBoxDensity (1 - b) dX : ℝ) *
      (eightBoxDensity l dY : ℝ) * (2 / (R : ℝ)) := by
    unfold eightBoxCost; rw [ite_eq_right hndel]
    change ((if i = j then (1 / 2 : ℝ) else 1)⁻¹) *
        ((((eightBoxPrimitive b - eightBoxPrimitive a) * (eightBoxPrimitive e - eightBoxPrimitive l) *
          eightBoxDensity a dX * eightBoxDensity (1 - b) dX * eightBoxDensity l dY *
          (2 / R) * (if i = j then (1 / 2 : ℚ) else 1)) : ℚ) : ℝ) = _
    push_cast
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]
  rw [hcost_eq]
  have hdY0R : (0 : ℝ) < (dY : ℝ) := by exact_mod_cast hdY0
  have hdX0R : (0 : ℝ) < (dX : ℝ) := by exact_mod_cast hdX0
  have hR0R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR0
  have he475R : (e : ℝ) ≤ 475 / 1000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr he475; push_cast at h; exact h
  have hb475R : (b : ℝ) ≤ 475 / 1000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hb475; push_cast at h; exact h
  have heR_half : (e : ℝ) + (R : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (show e + R < 1 / 2 by linarith)
    push_cast at h; exact h
  have hmlo_gt : 2 * ((R : ℝ) / 2) < 1 - (e : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (show R < 1 - e by linarith)
    push_cast at h; linarith
  have hPrim_X_nn : 0 ≤ (eightBoxPrimitive b : ℝ) - (eightBoxPrimitive a : ℝ) := by
    rw [realAbsPrim_cast, realAbsPrim_cast]
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    by_cases h1 : (425 : ℝ) / 1000 ≤ (a : ℝ)
    · rw [abs_of_nonneg (by linarith : 0 ≤ (a : ℝ) - 425 / 1000),
          abs_of_nonneg (by linarith : 0 ≤ (b : ℝ) - 425 / 1000)]; nlinarith
    · push Not at h1
      by_cases h2 : (b : ℝ) ≤ 425 / 1000
      · rw [abs_of_neg (by linarith : (a : ℝ) - 425 / 1000 < 0),
            abs_of_nonpos (by linarith : (b : ℝ) - 425 / 1000 ≤ 0)]; nlinarith
      · push Not at h2
        rw [abs_of_neg (by linarith : (a : ℝ) - 425 / 1000 < 0),
            abs_of_pos (by linarith : 0 < (b : ℝ) - 425 / 1000)]; nlinarith
  have hPrim_Y_nn : 0 ≤ (eightBoxPrimitive e : ℝ) - (eightBoxPrimitive l : ℝ) := by
    rw [realAbsPrim_cast, realAbsPrim_cast]
    have hleR : (l : ℝ) ≤ (e : ℝ) := by exact_mod_cast hle
    by_cases h1 : (425 : ℝ) / 1000 ≤ (l : ℝ)
    · rw [abs_of_nonneg (by linarith : 0 ≤ (l : ℝ) - 425 / 1000),
          abs_of_nonneg (by linarith : 0 ≤ (e : ℝ) - 425 / 1000)]; nlinarith
    · push Not at h1
      by_cases h2 : (e : ℝ) ≤ 425 / 1000
      · rw [abs_of_neg (by linarith : (l : ℝ) - 425 / 1000 < 0),
            abs_of_nonpos (by linarith : (e : ℝ) - 425 / 1000 ≤ 0)]; nlinarith
      · push Not at h2
        rw [abs_of_neg (by linarith : (l : ℝ) - 425 / 1000 < 0),
            abs_of_pos (by linarith : 0 < (e : ℝ) - 425 / 1000)]; nlinarith
  have hd_X_a_pos : 0 < (eightBoxDensity a dX : ℝ) := by
    rw [eightBoxDensity_cast]; exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (a : ℝ)) (le_max_left _ _)
  have hd_X_1b_pos : 0 < (eightBoxDensity (1 - b) dX : ℝ) := by
    rw [eightBoxDensity_cast]
    exact lt_of_lt_of_le (div_pos one_pos (by exact_mod_cast (by linarith : (0 : ℚ) < 1 - b))) (le_max_left _ _)
  have hd_Y_l_pos : 0 < (eightBoxDensity l dY : ℝ) := by
    rw [eightBoxDensity_cast]; exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (l : ℝ)) (le_max_left _ _)
  intro ε hε
  set PX := (eightBoxPrimitive b : ℝ) - (eightBoxPrimitive a : ℝ)
  set PY := (eightBoxPrimitive e : ℝ) - (eightBoxPrimitive l : ℝ)
  set DX1 := (eightBoxDensity a dX : ℝ)
  set DX2 := (eightBoxDensity (1 - b) dX : ℝ)
  set DY := (eightBoxDensity l dY : ℝ)
  set P_tot := PX * PY * DX1 * DX2 * DY * (2 / (R : ℝ))
  have hP_nn : 0 ≤ P_tot := by positivity
  let δ_rel : ℝ := ε / (4 * (P_tot + 1))
  have hδ_pos : 0 < δ_rel := by positivity
  have hex_η : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ (1 / (1 - η)) ^ 4 * (1 + η) ≤ 1 + δ_rel := by
    let f (η : ℝ) : ℝ := (1 / (1 - η)) ^ 4 * (1 + η)
    have hf_cont : ContinuousAt f 0 :=
      ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)).pow 4).mul
        (continuousAt_const.add continuousAt_id)
    have hf0 : f 0 = 1 := by norm_num [f]
    obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hf_cont δ_rel hδ_pos
    let η := min (r / 2) (1 / 4)
    have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
    refine ⟨η, hη0, by linarith [min_le_right (r / 2) (1 / 4)], ?_⟩
    have hd := hr (show dist η 0 < r by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith [min_le_left (r / 2) (1 / 4)])
    rw [Real.dist_eq, hf0] at hd; linarith [(abs_lt.mp hd).2]
  obtain ⟨η, hη0, hη_half, hη_bd⟩ := hex_η
  obtain ⟨dX', hdX'_lt, hdX'_gt⟩ : ∃ q' : ℚ, (1 - η) * (dX : ℝ) < (q' : ℝ) ∧ q' < dX := by
    obtain ⟨q', h1, h2⟩ := exists_rat_btwn (show (1 - η) * (dX : ℝ) < (dX : ℝ) by nlinarith)
    exact ⟨q', h1, by exact_mod_cast h2⟩
  obtain ⟨dY', hdY'_lt, hdY'_gt⟩ : ∃ q' : ℚ, (1 - η) * (dY : ℝ) < (q' : ℝ) ∧ q' < dY := by
    obtain ⟨q', h1, h2⟩ := exists_rat_btwn (show (1 - η) * (dY : ℝ) < (dY : ℝ) by nlinarith)
    exact ⟨q', h1, by exact_mod_cast h2⟩
  have hdX'_pos : 0 < dX' := by
    exact_mod_cast (show (0 : ℝ) < (dX' : ℝ) by linarith [mul_pos (by linarith : 0 < 1 - η) hdX0R])
  have hdY'_pos : 0 < dY' := by
    exact_mod_cast (show (0 : ℝ) < (dY' : ℝ) by linarith [mul_pos (by linarith : 0 < 1 - η) hdY0R])
  have hd_scale : ∀ (t d d' : ℚ), 0 < t → 0 < d → (1 - η) * (d : ℝ) < (d' : ℝ) →
      (eightBoxDensity t d' : ℝ) ≤ (1 / (1 - η)) * (eightBoxDensity t d : ℝ) := by
    intro t d d' _ hd hd'
    rw [eightBoxDensity_cast, eightBoxDensity_cast, mul_max_of_nonneg _ _ (div_nonneg zero_le_one (by linarith))]
    have h1_le : 1 ≤ 1 / (1 - η) := (one_le_div (by linarith)).mpr (by linarith)
    refine max_le_max (le_mul_of_one_le_left (by positivity) h1_le) ?_
    have hbc : (0 : ℝ) ≤ (buchstabEnvelopeConstant : ℝ) := by unfold buchstabEnvelopeConstant; norm_num
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdiv : (1 : ℝ) / (d' : ℝ) ≤ (1 / (1 - η)) * (1 / (d : ℝ)) := by
      rw [one_div_mul_one_div, div_le_div_iff₀ (by linarith [mul_pos (by linarith : 0 < 1 - η) hdR])
        (mul_pos (by linarith) hdR)]; linarith
    calc (buchstabEnvelopeConstant : ℝ) / (d' : ℝ) = (buchstabEnvelopeConstant : ℝ) * (1 / (d' : ℝ)) := by ring
      _ ≤ (buchstabEnvelopeConstant : ℝ) * ((1 / (1 - η)) * (1 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv hbc
      _ = (1 / (1 - η)) * ((buchstabEnvelopeConstant : ℝ) / (d : ℝ)) := by ring
  let zI (n : ℕ) := markZc n (425 / 1000) (Set.Ico (a : ℝ) (b : ℝ))
  let zJ (n : ℕ) := markZc n (425 / 1000) (Set.Ico (l : ℝ) (e : ℝ))
  let zId (n : ℕ) := minGeMark n (dX : ℝ) (zI n)
  let zJd (n : ℕ) := minGeMark n (dY : ℝ) (zJ n)
  have hvan_mI := modelMeasure_markZc_tendsto_zero (F := F) (a := a) (b := b) (c := (425 / 1000 : ℚ))
    (by linarith) (Set.Ico (a : ℝ) (b : ℝ)) (fun _ ht => ⟨ht.1, ht.2.le⟩)
  have hvan_mJ := modelMeasure_markZc_tendsto_zero (F := F) (a := l) (b := e) (c := (425 / 1000 : ℚ))
    (by linarith) (Set.Ico (l : ℝ) (e : ℝ)) (fun _ ht => ⟨ht.1, ht.2.le⟩)
  rw [show ((425 / 1000 : ℚ) : ℝ) = (425 / 1000 : ℝ) by push_cast; rfl] at hvan_mI hvan_mJ
  have hvan_delY := H.min_prime_deletion_Y (425 / 1000) (a : ℝ) (b : ℝ) (l : ℝ) (e : ℝ) (dY : ℝ)
    (by norm_num) hdY0R (by exact_mod_cast (show dY < min (1 - 2 * b) ((1 + a) / 4) by dsimp only [dY]; linarith))
  have hvan_delX := H.min_prime_deletion_X (425 / 1000) (a : ℝ) (b : ℝ) (l : ℝ) (e : ℝ) (dY : ℝ) (dX : ℝ) (R : ℝ)
    (by norm_num) hdX0R hR0R (by exact_mod_cast (show dX < min l (1 - 2 * (e + R)) by
      dsimp only [dX]; rw [show 1 - 2 * (e + R) = 1 - 2 * e - 2 * R by ring]; linarith))
  let UI (n : ℕ) := minDeletedWeightedBandType n (Nat.floor ((dX : ℝ) * (n : ℝ))) (Nat.floor ((dX : ℝ) * (n : ℝ)))
    (a : ℝ) (b : ℝ) (fun t => |t - 425 / 1000|)
  let BY (κ : ℝ) (n : ℕ) := stratifiedSquareType n (Nat.floor (((R : ℝ) / 2) * (n : ℝ)))
    (dY : ℝ) (l : ℝ) (e : ℝ) absSub425Clamp (roughSelbergLam (roughCutoff κ n) (Nat.floor (((R : ℝ) / 2) * (n : ℝ))))
  obtain ⟨κ_mI, hκ_mI, HmI⟩ := hvan_mI 1 one_pos
  obtain ⟨κ_mJ, hκ_mJ, HmJ⟩ := hvan_mJ (ε / 8) (by linarith)
  obtain ⟨κ_dY, hκ_dY, HdY⟩ := hvan_delY (ε / 8) (by linarith)
  obtain ⟨κ_dX, hκ_dX, HdX⟩ := hvan_delX (ε / 8) (by linarith)
  obtain ⟨κ_S, hκ_S, HS⟩ := roughSelberg_second_moment_upper (show 0 < (R : ℝ) / 2 by positivity) hmlo_gt hη0
  let γ_Y : ℝ := 1 / 2 - ((e : ℝ) + (R : ℝ))
  have hγ_Y : 0 < γ_Y := by dsimp only [γ_Y]; linarith
  let qR : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ qR := by dsimp only [qR]; exact_mod_cast hq
  have hqpos : 0 < qR := by linarith
  have hsq_gt1 : 1 < Real.sqrt qR := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) < qR)
    rwa [Real.sqrt_one] at this
  have hS1pos : 0 < singularSeries F 1 := singularSeries_pos F (by omega) one_ne_zero
  let C_lead : ℝ := 7 * Real.exp (2 * qR) * 1 * (3 : ℝ) ^ 4 * 3
  obtain ⟨κ_ld, hκ_ld, Hld⟩ := exists_kappa_inv_pow_nat_mul_four_pow_le (4 + 3)
    (show 0 ≤ C_lead by positivity) (show 0 < γ_Y / 16 by positivity) (show 0 < ε / 8 by linarith)
  let κ₀ : ℝ := min (min (min κ_mI κ_mJ) (min κ_dY κ_dX))
    (min (min κ_S κ_ld) (min (min (1 / 2) (γ_Y / 144)) (min (dX : ℝ) (dY : ℝ) / 2)))
  have hκ₀pos : 0 < κ₀ :=
    lt_min (lt_min (lt_min hκ_mI hκ_mJ) (lt_min hκ_dY hκ_dX))
      (lt_min (lt_min hκ_S hκ_ld) (lt_min (lt_min (by norm_num) (by positivity))
        (div_pos (lt_min hdX0R hdY0R) (by norm_num))))
  refine ⟨κ₀, hκ₀pos, fun κ hκ0 hκle => ?_⟩
  have hκ_mI' : κ ≤ κ_mI := hκle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hκ_mJ' : κ ≤ κ_mJ := hκle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hκ_dY' : κ ≤ κ_dY := hκle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ_dX' : κ ≤ κ_dX := hκle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκ_S' : κ ≤ κ_S := hκle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hκ_ld' : κ ≤ κ_ld := hκle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hκ1 : κ < 1 := by linarith
  have hκ_γ : κ ≤ γ_Y / 144 := hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hκ_dXY : κ ≤ min (dX : ℝ) (dY : ℝ) / 2 :=
    hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set K_s : ℕ := Nat.floor (γ_Y / (16 * κ))
  set R_s : ℕ := Nat.floor (1 / κ)
  have hK8 : 8 ≤ K_s := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith)
  have h4K6_le : ((4 * K_s + 6 : ℕ) : ℝ) * κ ≤ (7 / 24 : ℝ) * γ_Y := by
    have hKle : (K_s : ℝ) ≤ γ_Y / (16 * κ) := Nat.floor_le (by positivity)
    have h1 : 4 * (K_s : ℝ) * κ ≤ γ_Y / 4 := by
      calc 4 * (K_s : ℝ) * κ = (K_s : ℝ) * (4 * κ) := by ring
        _ ≤ (γ_Y / (16 * κ)) * (4 * κ) := mul_le_mul_of_nonneg_right hKle (by positivity)
        _ = γ_Y / 4 := by field_simp [hκ0.ne']; ring
    push_cast; nlinarith
  have hlead_bd : (7 * Real.exp (2 * qR) / κ) * 1 * (3 / κ) ^ 4 * (3 / κ ^ 2) *
      ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K_s) ≤ ε / 8 := by
    have hKeq : K_s = Nat.floor ((γ_Y / 16) / κ) := by dsimp only [K_s]; congr 1; ring
    have h := Hld κ hκ0 hκ_ld'; rw [← hKeq] at h
    refine (le_of_eq ?_).trans h
    dsimp only [C_lead]; field_simp [hκ0.ne']
  let M_g : ℝ := (2 : ℝ) ^ R_s
  let M_mod_bd : ℝ := 3 / κ ^ 2
  have hev_δ1 := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show (0 : ℝ) ≤ qR + 2 by positivity) one_pos 2
  have hev_S_small := eventually_poly_div_rpow_le (show (1 : ℝ) < qR by linarith) hκ0
    (show 0 ≤ 16 + 2 / κ by positivity) one_pos 0
  have hev_R_small := eventually_poly_div_rpow_le (show (1 : ℝ) < qR by linarith) hκ0
    (show 0 ≤ (R_s : ℝ) by positivity) (by norm_num : (0 : ℝ) < 1 / 2) 0
  let C_b2 : ℝ := (3 / κ) ^ 4 * M_mod_bd *
    (36 * 4 / singularSeries F 1 + 3 * (1 + 4 : ℝ) ^ R_s * κ ^ 4 / (3 ^ 4 * κ ^ 2)) * (R_s : ℝ) * (qR + 2)
  have hev_b2 := eventually_poly_div_rpow_le hsq_gt1 hκ0 (show 0 ≤ C_b2 by positivity)
    (show 0 < ε / 24 by linarith) 5
  let C_b3 : ℝ := (4 : ℝ) ^ R_s * M_g * (2 : ℝ) ^ R_s * 2 / singularSeries F 1 +
    (4 : ℝ) ^ R_s * M_mod_bd * (2 : ℝ) ^ R_s +
    M_mod_bd * ((4 * Real.exp (2 * qR) / κ) * (3 / κ) ^ 4 * (16 + 2 / κ + (R_s : ℝ) + 4 / κ))
  have hev_b3 := eventually_poly_div_rpow_le (show (1 : ℝ) < qR by linarith) hκ0 (show 0 ≤ C_b3 by positivity)
    (show 0 < ε / 24 by linarith) 3
  let C_b4 : ℝ := (8 * (4 : ℝ) ^ R_s * M_g / singularSeries F 1) * (2 : ℝ) ^ R_s * (1 + qR) ^ R_s
  have hev_b4 := eventually_poly_div_rpow_le (show (1 : ℝ) < qR by linarith) (show 0 < γ_Y / 2 by linarith)
    (show 0 ≤ C_b4 by positivity) (show 0 < ε / 24 by linarith) (2 + 2 * R_s)
  let N_geo : ℕ := max 2 (max (Nat.ceil (2 / min (dX : ℝ) (dY : ℝ)))
    (max (Nat.ceil (1 / ((dX : ℝ) - (dX' : ℝ))))
      (max (Nat.ceil (1 / ((dY : ℝ) - (dY' : ℝ))))
        (max (Nat.ceil (2 / ((l : ℝ) - (dY : ℝ))))
          (max (Nat.ceil (2 / ((a : ℝ) - (dX : ℝ))))
            (max (Nat.ceil (2 / ((1 - (b : ℝ)) - (dX : ℝ))))
              (Nat.ceil (1 / ((dY : ℝ) - (R : ℝ) / 2)))))))))
  have hslack_ev : ∀ᶠ n : ℕ in atTop,
      ((PX + 5 / (n : ℝ)) * ((1 / (1 - η)) ^ 2 * DX1 * DX2)) *
      (((PY + 5 / (n : ℝ)) * ((1 / (1 - η)) * DY)) * ((1 + η) / ((R : ℝ) / 2))) ≤
      P_tot + ε / 4 := by
    let g_sl (n : ℕ) : ℝ :=
      ((PX + 5 / (n : ℝ)) * ((1 / (1 - η)) ^ 2 * DX1 * DX2)) *
      (((PY + 5 / (n : ℝ)) * ((1 / (1 - η)) * DY)) * ((1 + η) / ((R : ℝ) / 2)))
    have ht0 : Tendsto (fun n : ℕ => (5 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 5
    have hgt : Tendsto g_sl atTop (𝓝 (((1 / (1 - η)) ^ 3 * (1 + η)) * P_tot)) := by
      have h1 : Tendsto (fun n : ℕ => (PX + 5 / (n : ℝ)) * ((1 / (1 - η)) ^ 2 * DX1 * DX2)) atTop
          (𝓝 ((PX + 0) * ((1 / (1 - η)) ^ 2 * DX1 * DX2))) :=
        (tendsto_const_nhds.add ht0).mul_const _
      have h2 : Tendsto (fun n : ℕ => ((PY + 5 / (n : ℝ)) * ((1 / (1 - η)) * DY)) * ((1 + η) / ((R : ℝ) / 2))) atTop
          (𝓝 (((PY + 0) * ((1 / (1 - η)) * DY)) * ((1 + η) / ((R : ℝ) / 2)))) :=
        ((tendsto_const_nhds.add ht0).mul_const _).mul_const _
      convert h1.mul h2 using 2
      dsimp only [P_tot]; ring
    have hlim_lt : ((1 / (1 - η)) ^ 3 * (1 + η)) * P_tot < P_tot + ε / 4 := by
      have h1_le : (1 : ℝ) ≤ 1 / (1 - η) := (one_le_div (by linarith)).mpr (by linarith)
      have h34 : (1 / (1 - η)) ^ 3 * (1 + η) ≤ (1 / (1 - η)) ^ 4 * (1 + η) :=
        mul_le_mul_of_nonneg_right (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) h1_le) (by positivity)
      have hbd1 : ((1 / (1 - η)) ^ 3 * (1 + η)) * P_tot ≤ (1 + δ_rel) * P_tot :=
        mul_le_mul_of_nonneg_right (h34.trans hη_bd) hP_nn
      have hδP : δ_rel * P_tot < ε / 4 := by
        dsimp only [δ_rel]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    exact (hgt.eventually (gt_mem_nhds hlim_lt)).mono fun _ hn => hn.le
  suffices hdir : ∀ᶠ n : ℕ in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
      |directedRoughDiscrepancy F κ n slope h (zI n) (zJ n)| ≤ P_tot + ε by
    refine hdir.mono fun n hn slope h hh => ?_
    have h1 := hn slope h hh
    have h2 := hn slope⁻¹ (invShift F slope h) (invShift_admissible F hh)
    rw [← directedRoughDiscrepancy_swap F hh] at h2
    unfold roughDiscrepancy
    have htri := abs_add_le (directedRoughDiscrepancy F κ n slope h (zI n) (zJ n))
      (directedRoughDiscrepancy F κ n slope h (zJ n) (zI n))
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (htri.trans (by linarith only [h1, h2]))
  filter_upwards [eventually_ge_atTop N_geo, HmI κ hκ0 hκ_mI', HmJ κ hκ0 hκ_mJ',
    HdY κ hκ0 hκ_dY', HdX κ hκ0 hκ_dX', HS κ hκ0 hκ_S',
    hev_δ1, hev_S_small, hev_R_small, hev_b2, hev_b3, hev_b4, hslack_ev]
    with n hn hmI hmJ hdY_ev hdX_ev hS_ev hδ1_ev hSsm_ev hRsm_ev hb2_ev hb3_ev hb4_ev hsl_ev slope h hh
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_dXY : 2 / min (dX : ℝ) (dY : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn_dX' : 1 / ((dX : ℝ) - (dX' : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn)
  have hn_dY' : 1 / ((dY : ℝ) - (dY' : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hn)
  have hn_ldY : 2 / ((l : ℝ) - (dY : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hn)
  have hn_adX : 2 / ((a : ℝ) - (dX : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hn)
  have hn_1bdX : 2 / ((1 - (b : ℝ)) - (dX : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hn)
  have hn_dYR : 1 / ((dY : ℝ) - (R : ℝ) / 2) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hn)
  -- Step 1: `|Λ(zI) * Λ(zJ)| ≤ ε / 8`
  have hmod_prod : |modelMeasure κ n (zI n) * modelMeasure κ n (zJ n)| ≤ ε / 8 := by
    rw [abs_mul]
    exact (mul_le_mul (hmI slope h hh) (hmJ slope h hh) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- Step 2: `|emp(zI, zJ) - emp(zId, zJd)| ≤ ε / 4`
  have hdel_err : |empiricalPairMeasure F κ n slope h (zI n) (zJ n) -
      empiricalPairMeasure F κ n slope h (zId n) (zJd n)| ≤ ε / 4 := by
    have htri := abs_sub_le (empiricalPairMeasure F κ n slope h (zI n) (zJ n))
      (empiricalPairMeasure F κ n slope h (zI n) (zJd n))
      (empiricalPairMeasure F κ n slope h (zId n) (zJd n))
    have hd1 : |empiricalPairMeasure F κ n slope h (zI n) (zJ n) -
        empiricalPairMeasure F κ n slope h (zI n) (zJd n)| ≤ ε / 8 := hdY_ev slope h hh
    have hd2 : |empiricalPairMeasure F κ n slope h (zI n) (zJd n) -
        empiricalPairMeasure F κ n slope h (zId n) (zJd n)| ≤ ε / 8 := hdX_ev slope h hh
    linarith only [htri, hd1, hd2]
  -- Step 3: pointwise domination `|emp(zId, zJd)| ≤ emp(BY κ n, UI n)` (with `absSub425Clamp`!)
  have hr_lt : ((Nat.floor (((R : ℝ) / 2) * (n : ℝ)) : ℕ) : ℝ) < (dY : ℝ) * (n : ℝ) := by
    have hfl : (Nat.floor (((R : ℝ) / 2) * (n : ℝ)) : ℝ) ≤ ((R : ℝ) / 2) * (n : ℝ) := Nat.floor_le (by positivity)
    have hdYR : (R : ℝ) / 2 < (dY : ℝ) := by
      have hR2 : (R : ℝ) < 2 * (dY : ℝ) := by exact_mod_cast hR2dY
      linarith only [hR2]
    have h1 : (1 : ℝ) ≤ (n : ℝ) * ((dY : ℝ) - (R : ℝ) / 2) :=
      (div_le_iff₀ (by linarith only [hdYR] : (0 : ℝ) < (dY : ℝ) - (R : ℝ) / 2)).mp hn_dYR
    linarith only [hfl, h1]
  have hUI_nn : ∀ m, 0 ≤ UI n m := fun m => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hBY_eq_unclamped : ∀ m : Multiset ℕ,
      BY κ n m = stratifiedSquareType n (Nat.floor (((R : ℝ) / 2) * (n : ℝ)))
        (dY : ℝ) (l : ℝ) (e : ℝ) (fun v => |v - 425 / 1000|)
        (roughSelbergLam (roughCutoff κ n) (Nat.floor (((R : ℝ) / 2) * (n : ℝ)))) m := fun m =>
    Finset.sum_congr rfl fun u _ => by
      split_ifs with hu
      · congr 1
        exact absSub425Clamp_eq_of_mem
          (le_trans (by exact_mod_cast hl0.le) hu.2.1)
          (le_trans hu.2.2 (by linarith))
      · rfl
  have hemp_dom : |empiricalPairMeasure F κ n slope h (zId n) (zJd n)| ≤
      empiricalPairMeasure F κ n slope⁻¹ (invShift F slope h) (BY κ n) (UI n) := by
    rw [show empiricalPairMeasure F κ n slope⁻¹ (invShift F slope h) (BY κ n) (UI n) =
        empiricalPairMeasure F κ n slope h (UI n) (BY κ n) by
      unfold empiricalPairMeasure; rw [singularSeries_invShift F, pairSum_swap F hh]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by dsimp only; split_ifs <;> ring]
    unfold empiricalPairMeasure AsymmetricRough.pairSum
    have hnorm0 : 0 ≤ (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h) :=
      div_nonneg (by positivity) (mul_pos (pow_pos hqpos n) (singularSeries_pos F (by omega) hh.1)).le
    rw [abs_mul, abs_of_nonneg hnorm0]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)) hnorm0
    dsimp only
    by_cases hA : A.val ∈ Rough F n (roughCutoff κ n) ∧
        affine F slope h A.val ∈ Rough F n (roughCutoff κ n) ∧ Squarefree (A.val * affine F slope h A.val)
    · rw [ite_eq_left hA, ite_eq_left hA, abs_mul, hBY_eq_unclamped]
      exact mul_le_mul
        (abs_minGeMark_markZc_le_band hn1 hdX0R.le (by linarith) _)
        (abs_minGeMark_markZc_le_stratifiedSquare hn1 (by linarith) hr_lt _)
        (abs_nonneg _) (hUI_nn _)
    · rw [ite_eq_right hA, ite_eq_right hA, abs_zero]
  -- Step 4: `|D_dir(BY κ n, UI n)| ≤ ε / 4` via `abs_directedRoughDiscrepancy_subsetUnsignedMark_nonneg_le`!
  have hUI_bd : ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) → |UI n m| ≤ (2 : ℝ) ^ m.card := fun m _ _ => by
    rw [abs_of_nonneg (hUI_nn m)]
    calc UI n m ≤ ∑ _s : Finset ↥(partLabels m), (1 : ℝ) :=
          Finset.sum_le_sum fun s _ => by
            split_ifs with hs
            · rw [abs_le]; constructor <;> linarith [hs.2.1, hs.2.2,
                (show (0 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha0.le),
                (show (b : ℝ) ≤ 475 / 1000 by
                  have h' := (Rat.cast_le (K := ℝ)).mpr hb475; push_cast at h'; exact h')]
            · exact zero_le_one
      _ = (2 : ℝ) ^ m.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe, card_partLabels,
            nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hUI_rg : ∀ m ∈ roughPartitions n (roughCutoff κ n), UI n m.parts ≤ M_g := fun m hm => by
    have hcard : m.parts.card ≤ R_s := by
      have hmul : m.parts.card * (roughCutoff κ n + 1) ≤ n := by
        have h1 : m.parts.card * (roughCutoff κ n + 1) = (m.parts.map fun _ => roughCutoff κ n + 1).sum := by simp
        have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, roughCutoff κ n + 1 ≤ d) →
            (s.map fun _ => roughCutoff κ n + 1).sum ≤ s.sum := fun s => by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons x s ih =>
            intro h'; rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add (h' x (Multiset.mem_cons_self _ _)) (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
        exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
      have hlt : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
        rw [roughCutoff_eq_floor hκ1 hn1]; exact Nat.lt_floor_add_one _
      have hmulR : (m.parts.card : ℝ) * ((roughCutoff κ n : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
      exact (Nat.le_floor_iff (div_nonneg zero_le_one hκ0.le)).mpr (by
        rw [le_div_iff₀ hκ0]
        have hstep := mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) m.parts.card)
        exact le_of_mul_le_mul_right (by linarith only [hmulR, hstep] :
          (m.parts.card : ℝ) * κ * (n : ℝ) ≤ 1 * (n : ℝ)) hnR)
    exact ((le_abs_self _).trans (hUI_bd m.parts m.parts_sum (fun _ hd => m.parts_pos hd))).trans
      (pow_le_pow_right₀ (by norm_num) hcard)
  have hUI_mod : modelMeasure κ n (UI n) ≤ M_mod_bd := by
    have hM2 := modelMeasure_two_pow_le hκ0 hκ1 hn1
    have h1κ : 1 / κ ≤ 1 / κ ^ 2 := by rw [div_le_div_iff₀ hκ0 (pow_pos hκ0 2)]; nlinarith only [hκ0, hκ1]
    calc modelMeasure κ n (UI n)
        ≤ modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) := Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hUI_bd m.parts m.parts_sum (fun _ hd => m.parts_pos hd)))
            (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts))
      _ ≤ 2 / κ + 1 / κ ^ 2 := hM2
      _ ≤ 3 / κ ^ 2 := by
          linarith only [h1κ, (show 2 / κ = 2 * (1 / κ) by ring),
            (show 3 / κ ^ 2 = 2 * (1 / κ ^ 2) + 1 / κ ^ 2 by ring)]
  have hUI_mod0 : 0 ≤ modelMeasure κ n (UI n) := Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)) (hUI_nn _)
  have hdeg_fn : (e : ℝ) + 2 * ((Nat.floor (((R : ℝ) / 2) * (n : ℝ)) : ℝ) / (n : ℝ)) ≤ (e : ℝ) + (R : ℝ) := by
    have hfl : (Nat.floor (((R : ℝ) / 2) * (n : ℝ)) : ℝ) ≤ ((R : ℝ) / 2) * (n : ℝ) := Nat.floor_le (by positivity)
    have hdiv : (Nat.floor (((R : ℝ) / 2) * (n : ℝ)) : ℝ) / (n : ℝ) ≤ (R : ℝ) / 2 := (div_le_iff₀ hnR).mpr hfl
    linarith
  have hdeg_room : Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) + (4 * K_s + 6) * roughCutoff κ n ≤ n := by
    have heR0 : (0 : ℝ) ≤ (e : ℝ) + (R : ℝ) := add_nonneg (by exact_mod_cast hl0.le.trans hle) hR0R.le
    have hD0 : (Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) : ℝ) ≤ ((e : ℝ) + (R : ℝ)) * (n : ℝ) :=
      Nat.floor_le (mul_nonneg heR0 hnR.le)
    have hy : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by
      rw [roughCutoff_eq_floor hκ1 hn1]; exact Nat.floor_le (by positivity)
    have hRle : ((Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) + (4 * K_s + 6) * roughCutoff κ n : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h1 : ((4 * K_s + 6 : ℕ) : ℝ) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ_Y * (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hy (by positivity)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4K6_le (by positivity))
      have h2 : (4 * (K_s : ℝ) + 6) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ_Y * (n : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h1
      dsimp only [γ_Y] at h2
      have hγ_nn : (0 : ℝ) ≤ (1 / 2 - ((e : ℝ) + (R : ℝ))) * (n : ℝ) := mul_nonneg (by linarith only [heR_half]) hnR.le
      linarith only [hD0, h2, hγ_nn]
    exact_mod_cast hRle
  have hlt_y : κ * (n : ℝ) < (roughCutoff κ n : ℝ) + 1 := by
    rw [roughCutoff_eq_floor hκ1 hn1]; exact Nat.lt_floor_add_one _
  have hpow_q : qR ^ (κ * (n : ℝ)) ≤ qR ^ (roughCutoff κ n + 1) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hlt_y.le)
  have hpow_sq : (Real.sqrt qR) ^ (κ * (n : ℝ)) ≤ (Real.sqrt qR) ^ (roughCutoff κ n + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hsq_gt1.le (by push_cast; exact hlt_y.le)
  have hδ1 : (qR + 2 * (n : ℝ) ^ 2) / (Real.sqrt qR) ^ (roughCutoff κ n + 1) ≤ 1 := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn2R : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1R]
    have hnum : qR + 2 * (n : ℝ) ^ 2 ≤ (qR + 2) * (n : ℝ) ^ 2 := by nlinarith only [hqpos, hn2R]
    have hsq_pos : 0 < (Real.sqrt qR) ^ (κ * (n : ℝ)) := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _
    calc (qR + 2 * (n : ℝ) ^ 2) / (Real.sqrt qR) ^ (roughCutoff κ n + 1)
        ≤ ((qR + 2) * (n : ℝ) ^ 2) / (Real.sqrt qR) ^ (κ * (n : ℝ)) :=
          div_le_div₀ (mul_nonneg (by linarith only [hqpos]) (sq_nonneg _)) hnum hsq_pos hpow_sq
      _ = (qR + 2) * ((n : ℝ) ^ 2 / (Real.sqrt qR) ^ (κ * (n : ℝ))) := by ring
      _ ≤ 1 := hδ1_ev
  have hSsm : (16 + 2 / κ) / qR ^ (roughCutoff κ n + 1) ≤ 1 := by
    have h0 := div_le_div_of_nonneg_left (show 0 ≤ 16 + 2 / κ by positivity) (Real.rpow_pos_of_pos hqpos _) hpow_q
    have hSsm_ev' : (16 + 2 / κ) / qR ^ (κ * (n : ℝ)) ≤ 1 := by
      rw [div_eq_mul_inv]
      have h1 : (n : ℝ) ^ 0 / qR ^ (κ * (n : ℝ)) = (qR ^ (κ * (n : ℝ)))⁻¹ := by rw [pow_zero, one_div]
      rwa [h1] at hSsm_ev
    exact h0.trans hSsm_ev'
  have hRsm : (R_s : ℝ) / qR ^ (roughCutoff κ n + 1) ≤ 1 / 2 := by
    have h0 := div_le_div_of_nonneg_left (show 0 ≤ (R_s : ℝ) by positivity) (Real.rpow_pos_of_pos hqpos _) hpow_q
    have hRsm_ev' : (R_s : ℝ) / qR ^ (κ * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_eq_mul_inv]
      have h1 : (n : ℝ) ^ 0 / qR ^ (κ * (n : ℝ)) = (qR ^ (κ * (n : ℝ)))⁻¹ := by rw [pow_zero, one_div]
      rwa [h1] at hRsm_ev
    exact h0.trans hRsm_ev'
  let b_Y := fun k : ℕ => stratifiedSquareWeight k (Nat.floor (((R : ℝ) / 2) * (n : ℝ)))
    (dY : ℝ) (l : ℝ) (e : ℝ) absSub425Clamp
    (roughSelbergLam (roughCutoff κ n) (Nat.floor (((R : ℝ) / 2) * (n : ℝ))))
  have hBY_eq : ∀ m : Multiset ℕ, BY κ n m = subsetUnsignedMarkType n ((e : ℝ) + (R : ℝ)) b_Y m := fun m =>
    stratifiedSquareType_eq_subsetUnsignedMarkType hn1 hdeg_fn _ _ m
  have hb_Y_bd : ∀ E : Multiset ℕ, |b_Y n E| ≤ 1 * (4 : ℝ) ^ E.card := fun E =>
    (abs_stratifiedSquareWeight_le (n := n) (r := Nat.floor (((R : ℝ) / 2) * (n : ℝ)))
      (dY := (dY : ℝ)) (l := (l : ℝ)) (e := (e : ℝ)) (M_φ := 1) (M_lam := 1)
      zero_le_one zero_le_one abs_absSub425Clamp_le_one
      (fun t => abs_roughSelbergLam_le_one (roughCutoff κ n) (Nat.floor (((R : ℝ) / 2) * (n : ℝ))) n t)
      E).trans_eq (by rw [one_pow, mul_one])
  have hdisc_Y : |directedRoughDiscrepancy F κ n slope⁻¹ (invShift F slope h) (BY κ n) (UI n)| ≤ ε / 4 := by
    rw [directedRoughDiscrepancy_congr_left F fun _ m _ _ => hBY_eq m]
    have heR0 : (0 : ℝ) ≤ (e : ℝ) + (R : ℝ) := add_nonneg (by exact_mod_cast hl0.le.trans hle) hR0R.le
    have hbd := abs_directedRoughDiscrepancy_subsetUnsignedMark_nonneg_le (F := F) hq hκ0 hκ1 hn1 hK8
      (by norm_num : 1 ≤ 4) (invShift_admissible F hh) (c := (e : ℝ) + (R : ℝ)) (M_b := 1) (C := 4)
      heR0 (by linarith) zero_le_one (by norm_num) (by norm_num)
      hb_Y_bd hUI_nn (by positivity) hUI_rg hdeg_room hδ1 hSsm hRsm
    have ht1 : (7 * Real.exp (2 * qR) / κ) * 1 * (3 / κ) ^ 4 * modelMeasure κ n (UI n) * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ K_s) ≤ ε / 8 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUI_mod (by positivity)) (by positivity)).trans hlead_bd
    have ht2 : 1 * (3 / κ) ^ 4 * modelMeasure κ n (UI n) *
        ((36 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / singularSeries F 1 + 3 * (1 + 4 : ℝ) ^ R_s * κ ^ 4 / (3 ^ 4 * κ ^ 2)) *
          ((R_s : ℝ) * ((qR + 2 * (n : ℝ) ^ 2) / (Real.sqrt qR) ^ (roughCutoff κ n + 1)))) ≤ ε / 24 := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hy_1 : (roughCutoff κ n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have := roughCutoff_lt (κ := κ) hn1; exact_mod_cast (by omega : roughCutoff κ n + 1 ≤ 2 * n)
      have hsq_le : ((roughCutoff κ n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
        nlinarith only [hy_1, show (0 : ℝ) ≤ (roughCutoff κ n : ℝ) + 1 by positivity]
      have hbr1 : 36 * (n : ℝ) * ((roughCutoff κ n : ℝ) + 1) ^ 2 / singularSeries F 1 ≤
          (36 * 4 / singularSeries F 1) * (n : ℝ) ^ 3 := by
        rw [div_le_iff₀ hS1pos]
        have hc := div_mul_cancel₀ (36 * 4 : ℝ) hS1pos.ne'
        have hm := mul_le_mul_of_nonneg_left hsq_le (show (0 : ℝ) ≤ 36 * (n : ℝ) by positivity)
        linarith only [hm, congrArg (· * (n : ℝ) ^ 3) hc]
      have hn2R : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1R]
      have hn3R : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1R, hn2R]
      have hbr2 : 3 * (1 + 4 : ℝ) ^ R_s * κ ^ 4 / (3 ^ 4 * κ ^ 2) ≤
          (3 * (1 + 4 : ℝ) ^ R_s * κ ^ 4 / (3 ^ 4 * κ ^ 2)) * (n : ℝ) ^ 3 :=
        le_mul_of_one_le_right (by positivity) hn3R
      have hq2 : qR + 2 * (n : ℝ) ^ 2 ≤ (qR + 2) * (n : ℝ) ^ 2 := by nlinarith only [hqpos, hn2R]
      calc _ ≤ (3 / κ) ^ 4 * M_mod_bd *
              (((36 * 4 / singularSeries F 1 + 3 * (1 + 4 : ℝ) ^ R_s * κ ^ 4 / (3 ^ 4 * κ ^ 2)) * (n : ℝ) ^ 3) *
                ((R_s : ℝ) * (((qR + 2) * (n : ℝ) ^ 2) / (Real.sqrt qR) ^ (κ * (n : ℝ))))) := by
            refine mul_le_mul (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hUI_mod (by positivity))
              (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) hq2 (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hqpos) _) hpow_sq)
                (Nat.cast_nonneg R_s)) (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = C_b2 * ((n : ℝ) ^ 5 / (Real.sqrt qR) ^ (κ * (n : ℝ))) := by dsimp only [C_b2]; ring
        _ ≤ ε / 24 := hb2_ev
    have ht3 : 1 * (4 : ℝ) ^ R_s * M_g * (2 : ℝ) ^ R_s * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * qR ^ (roughCutoff κ n + 1)) +
        1 * (4 : ℝ) ^ R_s * modelMeasure κ n (UI n) * ((2 : ℝ) ^ R_s * (n : ℝ) ^ 2 / qR ^ (roughCutoff κ n + 1)) +
        1 * modelMeasure κ n (UI n) * ((4 * Real.exp (2 * qR) / κ) * (3 / κ) ^ 4 *
          ((16 + 2 / κ) + (R_s : ℝ) + 4 / κ) / qR ^ (roughCutoff κ n + 1)) ≤ ε / 24 := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn2R : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1R]
      have hn3R : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1R, hn2R]
      have h23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1R, hn2R]
      have h1 : 1 * (4 : ℝ) ^ R_s * M_g * (2 : ℝ) ^ R_s * (2 * (n : ℝ) ^ 3) / (singularSeries F 1 * qR ^ (roughCutoff κ n + 1)) ≤
          ((4 : ℝ) ^ R_s * M_g * (2 : ℝ) ^ R_s * 2 / singularSeries F 1) * ((n : ℝ) ^ 3 / qR ^ (κ * (n : ℝ))) :=
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hS1pos (Real.rpow_pos_of_pos hqpos _))
          (mul_le_mul_of_nonneg_left hpow_q hS1pos.le)).trans_eq (by ring)
      have h2 : 1 * (4 : ℝ) ^ R_s * modelMeasure κ n (UI n) * ((2 : ℝ) ^ R_s * (n : ℝ) ^ 2 / qR ^ (roughCutoff κ n + 1)) ≤
          ((4 : ℝ) ^ R_s * M_mod_bd * (2 : ℝ) ^ R_s) * ((n : ℝ) ^ 3 / qR ^ (κ * (n : ℝ))) := by
        calc _ ≤ (4 : ℝ) ^ R_s * M_mod_bd * ((2 : ℝ) ^ R_s * (n : ℝ) ^ 3 / qR ^ (κ * (n : ℝ))) :=
              mul_le_mul (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hUI_mod (by positivity))
                (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h23 (by positivity))
                  (Real.rpow_pos_of_pos hqpos _) hpow_q) (by positivity) (by positivity)
          _ = _ := by ring
      have h3 : 1 * modelMeasure κ n (UI n) * ((4 * Real.exp (2 * qR) / κ) * (3 / κ) ^ 4 *
            ((16 + 2 / κ) + (R_s : ℝ) + 4 / κ) / qR ^ (roughCutoff κ n + 1)) ≤
          (M_mod_bd * ((4 * Real.exp (2 * qR) / κ) * (3 / κ) ^ 4 * (16 + 2 / κ + (R_s : ℝ) + 4 / κ))) *
            ((n : ℝ) ^ 3 / qR ^ (κ * (n : ℝ))) := by
        calc _ ≤ M_mod_bd * ((4 * Real.exp (2 * qR) / κ) * (3 / κ) ^ 4 *
              (16 + 2 / κ + (R_s : ℝ) + 4 / κ) * (n : ℝ) ^ 3 / qR ^ (κ * (n : ℝ))) :=
              mul_le_mul (by rw [one_mul]; exact hUI_mod)
                (div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity) hn3R)
                  (Real.rpow_pos_of_pos hqpos _) hpow_q) (by positivity) (by positivity)
          _ = _ := by ring
      refine ((add_le_add (add_le_add h1 h2) h3).trans_eq ?_).trans hb3_ev
      dsimp only [C_b3]; ring
    have ht4 : (8 * 1 * (4 : ℝ) ^ R_s * M_g / singularSeries F 1) *
        ((n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R_s * ((n : ℝ) + qR) ^ R_s *
          qR ^ Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) * qR ^ ((4 * K_s + 6) * roughCutoff κ n) *
          (Real.sqrt qR) ^ n / qR ^ n) ≤ ε / 24 := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h1n : (n + 1 : ℝ) ^ R_s ≤ (2 : ℝ) ^ R_s * (n : ℝ) ^ R_s := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith only [hn1R]) R_s
      have hqn : ((n : ℝ) + qR) ^ R_s ≤ (1 + qR) ^ R_s * (n : ℝ) ^ R_s := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hn1R, hqpos]) R_s
      have hdeg_s : ((Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) + (4 * K_s + 6) * roughCutoff κ n : ℕ) : ℝ) ≤
          (1 / 2 - γ_Y / 2) * (n : ℝ) := by
        have hD0 : (Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) : ℝ) ≤ ((e : ℝ) + (R : ℝ)) * (n : ℝ) :=
          Nat.floor_le (mul_nonneg heR0 hnR.le)
        have hy : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by
          rw [roughCutoff_eq_floor hκ1 hn1]; exact Nat.floor_le (by positivity)
        push_cast
        have h1 : ((4 * K_s + 6 : ℕ) : ℝ) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ_Y * (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hy (by positivity)).trans
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4K6_le (by positivity))
        have h2 : (4 * (K_s : ℝ) + 6) * (roughCutoff κ n : ℝ) ≤ (7 / 24 : ℝ) * γ_Y * (n : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h1
        have hγn : (0 : ℝ) ≤ γ_Y * (n : ℝ) := mul_nonneg hγ_Y.le hnR.le
        have htot : ((e : ℝ) + (R : ℝ)) * (n : ℝ) + (7 / 24 : ℝ) * γ_Y * (n : ℝ) ≤
            (1 / 2 - γ_Y / 2) * (n : ℝ) := by
          dsimp only [γ_Y] at hγn ⊢; linarith only [hγn]
        linarith only [hD0, h2, htot]
      have hqp : qR ^ Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) * qR ^ ((4 * K_s + 6) * roughCutoff κ n) *
          (Real.sqrt qR) ^ n / qR ^ n ≤ (qR ^ ((γ_Y / 2) * (n : ℝ)))⁻¹ := by
        rw [← pow_add, show (Real.sqrt qR) ^ n = qR ^ ((n : ℝ) / 2) by
          rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hqpos.le]; congr 1; ring]
        rw [← Real.rpow_natCast qR (Nat.floor _ + _), ← Real.rpow_add hqpos,
          ← Real.rpow_natCast qR n, ← Real.rpow_sub hqpos, ← Real.rpow_neg hqpos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc _ ≤ (8 * (4 : ℝ) ^ R_s * M_g / singularSeries F 1) *
              ((n : ℝ) ^ 2 * ((2 : ℝ) ^ R_s * (n : ℝ) ^ R_s) * ((1 + qR) ^ R_s * (n : ℝ) ^ R_s) *
                (qR ^ ((γ_Y / 2) * (n : ℝ)))⁻¹) := by
            rw [mul_one]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [show (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R_s * ((n : ℝ) + qR) ^ R_s *
                qR ^ Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) * qR ^ ((4 * K_s + 6) * roughCutoff κ n) *
                (Real.sqrt qR) ^ n / qR ^ n =
                (n : ℝ) ^ 2 * (n + 1 : ℝ) ^ R_s * ((n : ℝ) + qR) ^ R_s *
                (qR ^ Nat.floor (((e : ℝ) + (R : ℝ)) * (n : ℝ)) * qR ^ ((4 * K_s + 6) * roughCutoff κ n) *
                (Real.sqrt qR) ^ n / qR ^ n) by ring]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1n (by positivity)) hqn
              (by positivity) (by positivity)) hqp (by positivity) (by positivity)
        _ = C_b4 * ((n : ℝ) ^ (2 + 2 * R_s) / qR ^ ((γ_Y / 2) * (n : ℝ))) := by
            dsimp only [C_b4]; rw [pow_add, show 2 * R_s = R_s + R_s by omega, pow_add, div_eq_mul_inv]; ring
        _ ≤ ε / 24 := hb4_ev
    exact hbd.trans (by linarith only [ht1, ht2, ht3, ht4])
  -- Step 5: Exact model-measure upper bounds on `UI n` and `BY κ n`!
  have hyX_ge : (dX' : ℝ) * (n : ℝ) ≤ (Nat.floor ((dX : ℝ) * (n : ℝ)) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * ((dX : ℝ) - (dX' : ℝ)) :=
      (div_le_iff₀ (by linarith [show (dX' : ℝ) < (dX : ℝ) by exact_mod_cast hdX'_gt])).mp hn_dX'
    linarith [Nat.lt_floor_add_one ((dX : ℝ) * (n : ℝ))]
  have hyY_ge : (dY' : ℝ) * (n : ℝ) ≤ (Nat.floor ((dY : ℝ) * (n : ℝ)) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * ((dY : ℝ) - (dY' : ℝ)) :=
      (div_le_iff₀ (by linarith [show (dY' : ℝ) < (dY : ℝ) by exact_mod_cast hdY'_gt])).mp hn_dY'
    linarith [Nat.lt_floor_add_one ((dY : ℝ) * (n : ℝ))]
  have hy_min : 1 ≤ min (Nat.floor ((dX : ℝ) * (n : ℝ))) (Nat.floor ((dY : ℝ) * (n : ℝ))) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) * min (dX : ℝ) (dY : ℝ) :=
      (div_le_iff₀ (lt_min hdX0R hdY0R)).mp hn_dXY
    have h2X : (2 : ℝ) ≤ (dX : ℝ) * (n : ℝ) := by
      nlinarith only [h2, min_le_left (dX : ℝ) (dY : ℝ), hnR]
    have h2Y : (2 : ℝ) ≤ (dY : ℝ) * (n : ℝ) := by
      nlinarith only [h2, min_le_right (dX : ℝ) (dY : ℝ), hnR]
    have h1X : (1 : ℝ) ≤ (Nat.floor ((dX : ℝ) * (n : ℝ)) : ℝ) := by
      linarith only [h2X, Nat.lt_floor_add_one ((dX : ℝ) * (n : ℝ))]
    have h1Y : (1 : ℝ) ≤ (Nat.floor ((dY : ℝ) * (n : ℝ)) : ℝ) := by
      linarith only [h2Y, Nat.lt_floor_add_one ((dY : ℝ) * (n : ℝ))]
    exact le_min (by exact_mod_cast h1X) (by exact_mod_cast h1Y)
  have hy_le_X : roughCutoff κ n ≤ Nat.floor ((dX : ℝ) * (n : ℝ)) := by
    rw [roughCutoff_eq_floor hκ1 hn1]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [min_le_left (dX : ℝ) (dY : ℝ)]) hnR.le)
  have hy_le_Y : roughCutoff κ n ≤ Nat.floor ((dY : ℝ) * (n : ℝ)) := by
    rw [roughCutoff_eq_floor hκ1 hn1]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [min_le_right (dX : ℝ) (dY : ℝ)]) hnR.le)
  have hmod_UI_le : modelMeasure κ n (UI n) ≤ (PX + 5 / (n : ℝ)) * ((1 / (1 - η)) ^ 2 * DX1 * DX2) := by
    rw [modelMeasure_minDeletedWeightedBandType κ n _ _ _ _ _ hy_le_X hy_le_X]
    have hterm : ∀ d ∈ (Finset.range (n + 1)).filter
        (fun d : ℕ => (a : ℝ) ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ (b : ℝ)),
        |(d : ℝ) / (n : ℝ) - 425 / 1000| *
          roughPartMass (Nat.floor ((dX : ℝ) * (n : ℝ))) d *
          roughPartMass (Nat.floor ((dX : ℝ) * (n : ℝ))) (n - d) ≤
        |(d : ℝ) / (n : ℝ) - 425 / 1000| *
          ((eightBoxDensity a dX' : ℝ) / (n : ℝ)) *
          ((eightBoxDensity (1 - b) dX' : ℝ) / (n : ℝ)) := fun d hd => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hd).2
      have hdn : (a : ℝ) * (n : ℝ) ≤ (d : ℝ) := (le_div_iff₀ hnR).mp h1
      have hdn2 : (d : ℝ) ≤ (b : ℝ) * (n : ℝ) := (div_le_iff₀ hnR).mp h2
      have hd_le_n : d ≤ n := by
        have hbn : (b : ℝ) * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hb475R]) hnR.le
        exact_mod_cast (show (d : ℝ) ≤ (n : ℝ) by linarith only [hdn2, hbn])
      have hnd_ge : ((1 - b : ℚ) : ℝ) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd_le_n]; push_cast; linarith
      have hadX : (dX : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le hdXl hla)
      have h1bdX : (dX : ℝ) < 1 - (b : ℝ) := by
        have : dX < 1 - b := by
          have : b + e < 1 := by linarith
          linarith [show dX < 1 - 2 * e - 2 * R by dsimp only [dX]; linarith]
        exact_mod_cast this
      have hcut1 : Nat.floor ((dX : ℝ) * (n : ℝ)) + 1 ≤ d := by
        have hgap : (2 : ℝ) ≤ (n : ℝ) * ((a : ℝ) - (dX : ℝ)) := (div_le_iff₀ (by linarith)).mp hn_adX
        exact_mod_cast (show (Nat.floor ((dX : ℝ) * (n : ℝ)) : ℝ) + 1 ≤ (d : ℝ) by
          linarith [Nat.floor_le (show 0 ≤ (dX : ℝ) * (n : ℝ) by positivity)])
      have hcut2 : Nat.floor ((dX : ℝ) * (n : ℝ)) + 1 ≤ n - d := by
        have hgap : (2 : ℝ) ≤ (n : ℝ) * ((1 - (b : ℝ)) - (dX : ℝ)) := (div_le_iff₀ (by linarith)).mp hn_1bdX
        have hflX : (Nat.floor ((dX : ℝ) * (n : ℝ)) : ℝ) ≤ (dX : ℝ) * (n : ℝ) :=
          Nat.floor_le (mul_nonneg hdX0R.le hnR.le)
        have hcast : ((1 - b : ℚ) : ℝ) = 1 - (b : ℝ) := by push_cast; ring
        rw [hcast] at hnd_ge
        exact_mod_cast (show (Nat.floor ((dX : ℝ) * (n : ℝ)) : ℝ) + 1 ≤ ((n - d : ℕ) : ℝ) by
          linarith only [hflX, hgap, hnd_ge])
      have hp1 : roughPartMass (Nat.floor ((dX : ℝ) * (n : ℝ))) d ≤ (eightBoxDensity a dX' : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hnR).mpr (by
          rw [mul_comm]
          exact mul_roughPartMass_le_eightBoxDensity_slack hn1 ha0 hdX'_pos hdn (hy_min.trans (min_le_left _ _)) hyX_ge hcut1)
      have hp2 : roughPartMass (Nat.floor ((dX : ℝ) * (n : ℝ))) (n - d) ≤ (eightBoxDensity (1 - b) dX' : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hnR).mpr (by
          rw [mul_comm]
          exact mul_roughPartMass_le_eightBoxDensity_slack hn1 (by linarith) hdX'_pos hnd_ge (hy_min.trans (min_le_left _ _)) hyX_ge hcut2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)) hp2 (partMass_nonneg _ _) (by
        have : (0 : ℝ) ≤ (eightBoxDensity a dX' : ℝ) := by
          rw [eightBoxDensity_cast]; exact le_trans (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ)) (le_max_left _ _)
        positivity)
    have hD1_sc := hd_scale a dX dX' ha0 hdX0 hdX'_lt
    have hD2_sc := hd_scale (1 - b) dX dX' (by linarith) hdX0 hdX'_lt
    have hriem := sum_abs_sub_le_eightBoxPrimitive hn1 ha0.le hab (by linarith only [hb475] : b ≤ 1)
    set S_X := (Finset.range (n + 1)).filter
      (fun d : ℕ => (a : ℝ) ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ (b : ℝ))
    calc (n : ℝ) * ∑ d ∈ S_X, |(d : ℝ) / (n : ℝ) - 425 / 1000| *
            roughPartMass (Nat.floor ((dX : ℝ) * (n : ℝ))) d *
            roughPartMass (Nat.floor ((dX : ℝ) * (n : ℝ))) (n - d)
        ≤ (n : ℝ) * ∑ d ∈ S_X, |(d : ℝ) / (n : ℝ) - 425 / 1000| *
            ((eightBoxDensity a dX' : ℝ) / (n : ℝ)) * ((eightBoxDensity (1 - b) dX' : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hnR.le
      _ = ((n : ℝ)⁻¹ * ∑ d ∈ S_X, |(d : ℝ) / (n : ℝ) - 425 / 1000|) *
            ((eightBoxDensity a dX' : ℝ) * (eightBoxDensity (1 - b) dX' : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          field_simp [hnR.ne']
      _ ≤ (PX + 5 / (n : ℝ)) * (((1 / (1 - η)) * DX1) * ((1 / (1 - η)) * DX2)) := by
          have h1η_nn : (0 : ℝ) ≤ 1 / (1 - η) := div_nonneg zero_le_one (by linarith only [hη0, hη_half])
          have h1b_pos : (0 : ℝ) < ((1 - b : ℚ) : ℝ) := by
            exact_mod_cast (show (0 : ℚ) < 1 - b by linarith only [hb475])
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
          have hda_nn : (0 : ℝ) ≤ (eightBoxDensity a dX' : ℝ) := by
            rw [eightBoxDensity_cast]; exact le_trans (div_nonneg zero_le_one ha_pos.le) (le_max_left _ _)
          have hdb_nn : (0 : ℝ) ≤ (eightBoxDensity (1 - b) dX' : ℝ) := by
            rw [eightBoxDensity_cast]; exact le_trans (div_nonneg zero_le_one h1b_pos.le) (le_max_left _ _)
          exact mul_le_mul hriem
            (mul_le_mul hD1_sc hD2_sc hdb_nn (mul_nonneg h1η_nn hd_X_a_pos.le))
            (mul_nonneg hda_nn hdb_nn)
            (add_nonneg hPrim_X_nn (div_nonneg (by norm_num) hnR.le))
      _ = _ := by ring
  have hmod_BY_le : modelMeasure κ n (BY κ n) ≤
      ((PY + 5 / (n : ℝ)) * ((1 / (1 - η)) * DY)) * ((1 + η) / ((R : ℝ) / 2)) := by
    have h1 := modelMeasure_stratifiedSquare_roughSelberg_le (κ := κ) (n := n)
      (r := Nat.floor (((R : ℝ) / 2) * (n : ℝ))) (y_d := Nat.floor ((dY : ℝ) * (n : ℝ)))
      hn1 hy_le_Y (dY := (dY : ℝ)) (l := (l : ℝ)) (e := (e : ℝ)) rfl hdY0R.le
      absSub425Clamp absSub425Clamp_nonneg
    have hterm : ∀ d ∈ (Finset.range (n + 1)).filter
        (fun d : ℕ => (l : ℝ) ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ (e : ℝ)),
        absSub425Clamp ((d : ℝ) / (n : ℝ)) *
          roughPartMass (Nat.floor ((dY : ℝ) * (n : ℝ))) d *
          (∑ p ∈ roughPartitions (n - d) (roughCutoff κ n),
            partWeightRaw p.parts * (roughSelbergWeight (roughCutoff κ n) (Nat.floor (((R : ℝ) / 2) * (n : ℝ))) p.parts) ^ 2) ≤
        |(d : ℝ) / (n : ℝ) - 425 / 1000| *
          ((eightBoxDensity l dY' : ℝ) / (n : ℝ)) *
          (((1 + η) / ((R : ℝ) / 2)) / (n : ℝ)) := fun d hd => by
      have ⟨h1d, h2d⟩ := (Finset.mem_filter.mp hd).2
      have hdn : (l : ℝ) * (n : ℝ) ≤ (d : ℝ) := (le_div_iff₀ hnR).mp h1d
      have hdn2 : (d : ℝ) ≤ (e : ℝ) * (n : ℝ) := (div_le_iff₀ hnR).mp h2d
      have hd_le_n : d ≤ n := by
        have hen : (e : ℝ) * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [he475R]) hnR.le
        exact_mod_cast (show (d : ℝ) ≤ (n : ℝ) by linarith only [hdn2, hen])
      have hnd_ge : (1 - (e : ℝ)) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd_le_n]; linarith
      have hcl : absSub425Clamp ((d : ℝ) / (n : ℝ)) = |(d : ℝ) / (n : ℝ) - 425 / 1000| :=
        absSub425Clamp_eq_of_mem (by linarith [show (0 : ℝ) ≤ (l : ℝ) by exact_mod_cast hl0.le]) (by linarith)
      have hcutY : Nat.floor ((dY : ℝ) * (n : ℝ)) + 1 ≤ d := by
        have hgap : (2 : ℝ) ≤ (n : ℝ) * ((l : ℝ) - (dY : ℝ)) :=
          (div_le_iff₀ (by linarith [show (dY : ℝ) < (l : ℝ) by exact_mod_cast hdYl])).mp hn_ldY
        exact_mod_cast (show (Nat.floor ((dY : ℝ) * (n : ℝ)) : ℝ) + 1 ≤ (d : ℝ) by
          linarith [Nat.floor_le (show 0 ≤ (dY : ℝ) * (n : ℝ) by positivity)])
      have hpY : roughPartMass (Nat.floor ((dY : ℝ) * (n : ℝ))) d ≤ (eightBoxDensity l dY' : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hnR).mpr (by
          rw [mul_comm]
          exact mul_roughPartMass_le_eightBoxDensity_slack hn1 hl0 hdY'_pos hdn (hy_min.trans (min_le_right _ _)) hyY_ge hcutY)
      have hsel : (∑ p ∈ roughPartitions (n - d) (roughCutoff κ n),
            partWeightRaw p.parts * (roughSelbergWeight (roughCutoff κ n) (Nat.floor (((R : ℝ) / 2) * (n : ℝ))) p.parts) ^ 2) ≤
          ((1 + η) / ((R : ℝ) / 2)) / (n : ℝ) :=
        (le_div_iff₀ hnR).mpr (by rw [mul_comm]; exact hS_ev (n - d) hnd_ge)
      rw [hcl]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpY (abs_nonneg _)) hsel
        (Finset.sum_nonneg fun _ _ => mul_nonneg (partWeightRaw_nonneg _) (sq_nonneg _))
        (by
          have : (0 : ℝ) ≤ (eightBoxDensity l dY' : ℝ) := by
            rw [eightBoxDensity_cast]; exact le_trans (by positivity : (0 : ℝ) ≤ 1 / (l : ℝ)) (le_max_left _ _)
          positivity)
    have hDY_sc := hd_scale l dY dY' hl0 hdY0 hdY'_lt
    have hriem := sum_abs_sub_le_eightBoxPrimitive hn1 hl0.le hle (by linarith only [he475] : e ≤ 1)
    refine h1.trans ?_
    set S_Y := (Finset.range (n + 1)).filter
      (fun d : ℕ => (l : ℝ) ≤ (d : ℝ) / (n : ℝ) ∧ (d : ℝ) / (n : ℝ) ≤ (e : ℝ))
    calc (n : ℝ) * ∑ d ∈ S_Y, absSub425Clamp ((d : ℝ) / (n : ℝ)) *
            roughPartMass (Nat.floor ((dY : ℝ) * (n : ℝ))) d *
            (∑ p ∈ roughPartitions (n - d) (roughCutoff κ n),
              partWeightRaw p.parts * (roughSelbergWeight (roughCutoff κ n) (Nat.floor (((R : ℝ) / 2) * (n : ℝ))) p.parts) ^ 2)
        ≤ (n : ℝ) * ∑ d ∈ S_Y, |(d : ℝ) / (n : ℝ) - 425 / 1000| *
            ((eightBoxDensity l dY' : ℝ) / (n : ℝ)) * (((1 + η) / ((R : ℝ) / 2)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hnR.le
      _ = ((n : ℝ)⁻¹ * ∑ d ∈ S_Y, |(d : ℝ) / (n : ℝ) - 425 / 1000|) *
            ((eightBoxDensity l dY' : ℝ) * ((1 + η) / ((R : ℝ) / 2))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          field_simp [hnR.ne']
      _ ≤ (PY + 5 / (n : ℝ)) * (((1 / (1 - η)) * DY) * ((1 + η) / ((R : ℝ) / 2))) :=
          mul_le_mul hriem (mul_le_mul_of_nonneg_right hDY_sc (by positivity))
            (mul_nonneg (by rw [eightBoxDensity_cast]; exact le_trans (by positivity : (0 : ℝ) ≤ 1 / (l : ℝ)) (le_max_left _ _)) (by positivity))
            (by positivity)
      _ = _ := by ring
  -- Combine Steps 1–5!
  have hmod_prod_nn : 0 ≤ modelMeasure κ n (BY κ n) * modelMeasure κ n (UI n) :=
    mul_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts))
      (Finset.sum_nonneg fun _ _ => by split_ifs; exact mul_nonneg (absSub425Clamp_nonneg _) (sq_nonneg _); exact le_rfl))
      hUI_mod0
  have hBY_UI_le : modelMeasure κ n (UI n) * modelMeasure κ n (BY κ n) ≤ P_tot + ε / 4 :=
    (mul_le_mul hmod_UI_le hmod_BY_le (Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts))
        (Finset.sum_nonneg fun _ _ => by split_ifs; exact mul_nonneg (absSub425Clamp_nonneg _) (sq_nonneg _); exact le_rfl))
      (by positivity)).trans hsl_ev
  have hemp_BY_UI : empiricalPairMeasure F κ n slope⁻¹ (invShift F slope h) (BY κ n) (UI n) ≤
      modelMeasure κ n (BY κ n) * modelMeasure κ n (UI n) + ε / 4 := by
    have := (abs_le.mp hdisc_Y).2
    unfold directedRoughDiscrepancy at this; linarith
  have hfinal_emp : |empiricalPairMeasure F κ n slope h (zI n) (zJ n)| ≤ P_tot + 3 * ε / 4 := by
    have htri := abs_sub (empiricalPairMeasure F κ n slope h (zI n) (zJ n) -
        empiricalPairMeasure F κ n slope h (zId n) (zJd n))
      (-empiricalPairMeasure F κ n slope h (zId n) (zJd n))
    simp only [sub_neg_eq_add, sub_add_cancel, abs_neg] at htri
    linarith [hemp_dom, hemp_BY_UI, hBY_UI_le, hdel_err,
      show modelMeasure κ n (BY κ n) * modelMeasure κ n (UI n) =
        modelMeasure κ n (UI n) * modelMeasure κ n (BY κ n) by ring]
  unfold directedRoughDiscrepancy
  have htri_f := abs_sub (empiricalPairMeasure F κ n slope h (zI n) (zJ n))
    (modelMeasure κ n (zI n) * modelMeasure κ n (zJ n))
  linarith only [htri_f, hfinal_emp, hmod_prod, hε]

/-- **Genuine Derivation of `AllOddEightBoxTransfer F` from `AllOddBoxEngines F` (NO `eight_box_middle_bound`!)**:
Splits `M₀ = [6/25, 19/40)` into the 4 knot intervals of `eightBoxKnots`, uses symmetry
`roughDiscrepancy_symm` to reduce to the 10 ordered cells `(i, j)` (`0 ≤ j ≤ i ≤ 3`), kills
`(0, 0)` and `(3, 3)` via `allOdd_eightBox_deleted_box_vanish`, and bounds the 8 nonzero boxes
via `allOdd_eightBox_single_box_bound`! -/
theorem allOdd_eightBox_transfer_of_box_engines {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) (H : AllOddBoxEngines F) : AllOddEightBoxTransfer F := by
  refine ⟨H.core, ?_⟩
  let zK (n : ℕ) (i : ℕ) : Multiset ℕ → ℝ :=
    markZc n (425 / 1000) (Set.Ico (eightBoxKnots[i]?.getD 0 : ℝ) (eightBoxKnots[i + 1]?.getD 0 : ℝ))
  have hsplit_M0 : ∀ n : ℕ, ∀ m : Multiset ℕ,
      markZc n (425 / 1000) (Set.Ico (6 / 25 : ℝ) (19 / 40 : ℝ)) m =
        (zK n 0 m + zK n 1 m) + (zK n 2 m + zK n 3 m) := fun n m => by
    dsimp only [zK]; unfold markZc markZ OddTwin.Mark.Z
    simp only [eightBoxKnots, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    set t := mass (partWeight n m) s
    push_cast
    by_cases h0 : t < 240 / 1000
    · simp only [Set.mem_Ico, show ¬ (6 / 25 ≤ t ∧ t < 19 / 40) by intro h; linarith,
        show ¬ (240 / 1000 ≤ t ∧ t < 309 / 1000) by intro h; linarith,
        show ¬ (309 / 1000 ≤ t ∧ t < 400 / 1000) by intro h; linarith,
        show ¬ (400 / 1000 ≤ t ∧ t < 455 / 1000) by intro h; linarith,
        show ¬ (455 / 1000 ≤ t ∧ t < 475 / 1000) by intro h; linarith, ite_false]; ring
    · by_cases h1 : t < 309 / 1000
      · simp only [Set.mem_Ico, show (6 / 25 ≤ t ∧ t < 19 / 40) by constructor <;> linarith,
          show (240 / 1000 ≤ t ∧ t < 309 / 1000) by constructor <;> linarith,
          show ¬ (309 / 1000 ≤ t ∧ t < 400 / 1000) by intro h; linarith,
          show ¬ (400 / 1000 ≤ t ∧ t < 455 / 1000) by intro h; linarith,
          show ¬ (455 / 1000 ≤ t ∧ t < 475 / 1000) by intro h; linarith, ite_false]; ring
      · by_cases h2 : t < 400 / 1000
        · simp only [Set.mem_Ico, show (6 / 25 ≤ t ∧ t < 19 / 40) by constructor <;> linarith,
            show ¬ (240 / 1000 ≤ t ∧ t < 309 / 1000) by intro h; linarith,
            show (309 / 1000 ≤ t ∧ t < 400 / 1000) by constructor <;> linarith,
            show ¬ (400 / 1000 ≤ t ∧ t < 455 / 1000) by intro h; linarith,
            show ¬ (455 / 1000 ≤ t ∧ t < 475 / 1000) by intro h; linarith, ite_false]; ring
        · by_cases h3 : t < 455 / 1000
          · simp only [Set.mem_Ico, show (6 / 25 ≤ t ∧ t < 19 / 40) by constructor <;> linarith,
              show ¬ (240 / 1000 ≤ t ∧ t < 309 / 1000) by intro h; linarith,
              show ¬ (309 / 1000 ≤ t ∧ t < 400 / 1000) by intro h; linarith,
              show (400 / 1000 ≤ t ∧ t < 455 / 1000) by constructor <;> linarith,
              show ¬ (455 / 1000 ≤ t ∧ t < 475 / 1000) by intro h; linarith, ite_false]; ring
          · by_cases h4 : t < 475 / 1000
            · simp only [Set.mem_Ico, show (6 / 25 ≤ t ∧ t < 19 / 40) by constructor <;> linarith,
                show ¬ (240 / 1000 ≤ t ∧ t < 309 / 1000) by intro h; linarith,
                show ¬ (309 / 1000 ≤ t ∧ t < 400 / 1000) by intro h; linarith,
                show ¬ (400 / 1000 ≤ t ∧ t < 455 / 1000) by intro h; linarith,
                show (455 / 1000 ≤ t ∧ t < 475 / 1000) by constructor <;> linarith, ite_false]; ring
            · simp only [Set.mem_Ico, show ¬ (6 / 25 ≤ t ∧ t < 19 / 40) by intro h; linarith,
                show ¬ (240 / 1000 ≤ t ∧ t < 309 / 1000) by intro h; linarith,
                show ¬ (309 / 1000 ≤ t ∧ t < 400 / 1000) by intro h; linarith,
                show ¬ (400 / 1000 ≤ t ∧ t < 455 / 1000) by intro h; linarith,
                show ¬ (455 / 1000 ≤ t ∧ t < 475 / 1000) by intro h; linarith, ite_false]; ring
  intro ε hε
  have hbox : ∀ i j : ℕ, i < 4 → j ≤ i →
      ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
        ∀ᶠ n : ℕ in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          |roughDiscrepancy F κ n slope h (zK n i) (zK n j)| ≤
            ((if i = j then (1 / 2 : ℝ) else 1)⁻¹) * (eightBoxCost i j : ℝ) + ε / 20 := by
    intro i j hi hj
    by_cases hd : eightBoxDeleted (eightBoxKnots[i]?.getD 0) (eightBoxKnots[i + 1]?.getD 0)
        (eightBoxKnots[j]?.getD 0) (eightBoxKnots[j + 1]?.getD 0)
    · obtain ⟨κ₀, hκ₀, Hκ⟩ := allOdd_eightBox_deleted_box_vanish H hi hj hd (ε / 20) (by linarith)
      refine ⟨κ₀, hκ₀, fun κ hκ0 hκle => (Hκ κ hκ0 hκle).mono fun n hn slope h hh => ?_⟩
      have hcz : eightBoxCost i j = 0 := by unfold eightBoxCost; exact ite_eq_left hd
      rw [hcz, Rat.cast_zero, mul_zero, zero_add]
      exact hn slope h hh
    · exact allOdd_eightBox_single_box_bound hq H hi hj hd (ε / 20) (by linarith)
  obtain ⟨κ00, hκ00, H00⟩ := hbox 0 0 (by omega) (by omega)
  obtain ⟨κ10, hκ10, H10⟩ := hbox 1 0 (by omega) (by omega)
  obtain ⟨κ11, hκ11, H11⟩ := hbox 1 1 (by omega) (by omega)
  obtain ⟨κ20, hκ20, H20⟩ := hbox 2 0 (by omega) (by omega)
  obtain ⟨κ21, hκ21, H21⟩ := hbox 2 1 (by omega) (by omega)
  obtain ⟨κ22, hκ22, H22⟩ := hbox 2 2 (by omega) (by omega)
  obtain ⟨κ30, hκ30, H30⟩ := hbox 3 0 (by omega) (by omega)
  obtain ⟨κ31, hκ31, H31⟩ := hbox 3 1 (by omega) (by omega)
  obtain ⟨κ32, hκ32, H32⟩ := hbox 3 2 (by omega) (by omega)
  obtain ⟨κ33, hκ33, H33⟩ := hbox 3 3 (by omega) (by omega)
  let κ₀ := min (min (min κ00 κ10) (min κ11 κ20)) (min (min (min κ21 κ22) (min κ30 κ31)) (min κ32 κ33))
  refine ⟨κ₀, lt_min (lt_min (lt_min hκ00 hκ10) (lt_min hκ11 hκ20))
    (lt_min (lt_min (lt_min hκ21 hκ22) (lt_min hκ30 hκ31)) (lt_min hκ32 hκ33)), fun κ hκ0 hκle => ?_⟩
  filter_upwards
    [H00 κ hκ0 (hκle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
     H10 κ hκ0 (hκle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))),
     H11 κ hκ0 (hκle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
     H20 κ hκ0 (hκle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))),
     H21 κ hκ0 (hκle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))),
     H22 κ hκ0 (hκle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))),
     H30 κ hκ0 (hκle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
     H31 κ hκ0 (hκle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))),
     H32 κ hκ0 (hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
     H33 κ hκ0 (hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))]
    with n h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 slope h hh
  have hexp : roughDiscrepancy F κ n slope h
      (markZc n (425 / 1000) (Set.Ico (6 / 25) (19 / 40)))
      (markZc n (425 / 1000) (Set.Ico (6 / 25) (19 / 40))) =
    roughDiscrepancy F κ n slope h (zK n 0) (zK n 0) +
    roughDiscrepancy F κ n slope h (zK n 1) (zK n 1) +
    roughDiscrepancy F κ n slope h (zK n 2) (zK n 2) +
    roughDiscrepancy F κ n slope h (zK n 3) (zK n 3) +
    2 * roughDiscrepancy F κ n slope h (zK n 1) (zK n 0) +
    2 * roughDiscrepancy F κ n slope h (zK n 2) (zK n 0) +
    2 * roughDiscrepancy F κ n slope h (zK n 2) (zK n 1) +
    2 * roughDiscrepancy F κ n slope h (zK n 3) (zK n 0) +
    2 * roughDiscrepancy F κ n slope h (zK n 3) (zK n 1) +
    2 * roughDiscrepancy F κ n slope h (zK n 3) (zK n 2) := by
    rw [roughDiscrepancy_congr_left F (fun _ m _ _ => hsplit_M0 n m),
        roughDiscrepancy_congr_right F (fun _ m _ _ => hsplit_M0 n m)]
    simp only [roughDiscrepancy_add_left, roughDiscrepancy_add_right]
    rw [roughDiscrepancy_symm F κ n slope h (zK n 0) (zK n 1),
        roughDiscrepancy_symm F κ n slope h (zK n 0) (zK n 2),
        roughDiscrepancy_symm F κ n slope h (zK n 1) (zK n 2),
        roughDiscrepancy_symm F κ n slope h (zK n 0) (zK n 3),
        roughDiscrepancy_symm F κ n slope h (zK n 1) (zK n 3),
        roughDiscrepancy_symm F κ n slope h (zK n 2) (zK n 3)]
    ring
  rw [hexp]
  have hceil : ∀ i j : ℕ, (eightBoxCost i j : ℝ) ≤ (⌈(1000000 : ℚ) * eightBoxCost i j⌉ : ℝ) / 1000000 := by
    intro i j
    have hq := Int.le_ceil ((1000000 : ℚ) * eightBoxCost i j)
    have hR : (1000000 : ℝ) * (eightBoxCost i j : ℝ) ≤ (⌈(1000000 : ℚ) * eightBoxCost i j⌉ : ℝ) := by
      exact_mod_cast hq
    linarith
  have hsum_u : (OddTwin.Certs.eightBoxCostUnits.sum : ℝ) =
      (⌈(1000000 : ℚ) * eightBoxCost 0 0⌉ : ℝ) + (⌈(1000000 : ℚ) * eightBoxCost 1 0⌉ : ℝ) +
      (⌈(1000000 : ℚ) * eightBoxCost 1 1⌉ : ℝ) + (⌈(1000000 : ℚ) * eightBoxCost 2 0⌉ : ℝ) +
      (⌈(1000000 : ℚ) * eightBoxCost 2 1⌉ : ℝ) + (⌈(1000000 : ℚ) * eightBoxCost 2 2⌉ : ℝ) +
      (⌈(1000000 : ℚ) * eightBoxCost 3 0⌉ : ℝ) + (⌈(1000000 : ℚ) * eightBoxCost 3 1⌉ : ℝ) +
      (⌈(1000000 : ℚ) * eightBoxCost 3 2⌉ : ℝ) + (⌈(1000000 : ℚ) * eightBoxCost 3 3⌉ : ℝ) := by
    unfold OddTwin.Certs.eightBoxCostUnits
    simp only [List.range_succ, List.range_zero, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.sum_cons, List.sum_nil,
      add_zero]
    push_cast; ring
  have h00' := h00 slope h hh; have h10' := h10 slope h hh; have h11' := h11 slope h hh
  have h20' := h20 slope h hh; have h21' := h21 slope h hh; have h22' := h22 slope h hh
  have h30' := h30 slope h hh; have h31' := h31 slope h hh; have h32' := h32 slope h hh
  have h33' := h33 slope h hh
  norm_num at h00' h10' h11' h20' h21' h22' h30' h31' h32' h33'
  have habs_tri :
      |roughDiscrepancy F κ n slope h (zK n 0) (zK n 0) +
        roughDiscrepancy F κ n slope h (zK n 1) (zK n 1) +
        roughDiscrepancy F κ n slope h (zK n 2) (zK n 2) +
        roughDiscrepancy F κ n slope h (zK n 3) (zK n 3) +
        2 * roughDiscrepancy F κ n slope h (zK n 1) (zK n 0) +
        2 * roughDiscrepancy F κ n slope h (zK n 2) (zK n 0) +
        2 * roughDiscrepancy F κ n slope h (zK n 2) (zK n 1) +
        2 * roughDiscrepancy F κ n slope h (zK n 3) (zK n 0) +
        2 * roughDiscrepancy F κ n slope h (zK n 3) (zK n 1) +
        2 * roughDiscrepancy F κ n slope h (zK n 3) (zK n 2)| ≤
      |roughDiscrepancy F κ n slope h (zK n 0) (zK n 0)| +
      |roughDiscrepancy F κ n slope h (zK n 1) (zK n 1)| +
      |roughDiscrepancy F κ n slope h (zK n 2) (zK n 2)| +
      |roughDiscrepancy F κ n slope h (zK n 3) (zK n 3)| +
      2 * |roughDiscrepancy F κ n slope h (zK n 1) (zK n 0)| +
      2 * |roughDiscrepancy F κ n slope h (zK n 2) (zK n 0)| +
      2 * |roughDiscrepancy F κ n slope h (zK n 2) (zK n 1)| +
      2 * |roughDiscrepancy F κ n slope h (zK n 3) (zK n 0)| +
      2 * |roughDiscrepancy F κ n slope h (zK n 3) (zK n 1)| +
      2 * |roughDiscrepancy F κ n slope h (zK n 3) (zK n 2)| := by
    rw [abs_le]; constructor <;>
      linarith [neg_abs_le (roughDiscrepancy F κ n slope h (zK n 0) (zK n 0)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 0) (zK n 0)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 1) (zK n 1)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 1) (zK n 1)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 2) (zK n 2)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 2) (zK n 2)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 3) (zK n 3)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 3) (zK n 3)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 1) (zK n 0)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 1) (zK n 0)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 2) (zK n 0)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 2) (zK n 0)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 2) (zK n 1)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 2) (zK n 1)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 3) (zK n 0)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 3) (zK n 0)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 3) (zK n 1)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 3) (zK n 1)),
        neg_abs_le (roughDiscrepancy F κ n slope h (zK n 3) (zK n 2)),
        le_abs_self (roughDiscrepancy F κ n slope h (zK n 3) (zK n 2))]
  rw [hsum_u]
  linarith [habs_tri, h00', h10', h11', h20', h21', h22', h30', h31', h32', h33',
    hceil 0 0, hceil 1 0, hceil 1 1, hceil 2 0, hceil 2 1,
    hceil 2 2, hceil 3 0, hceil 3 1, hceil 3 2, hceil 3 3]

/-- **End-to-End Proposition 4.2 from `AllOddBoxEngines F` (NO `eight_box_middle_bound`!)**:
For *every* fixed odd finite field `F` (`(2 : F) ≠ 0`), from `AllOddBoxEngines F` alone:
`OddTwin.E F ≤ ENNReal.ofReal (736158 / 1000000) < 1` plus uniform twin-prime and binary Goldbach
existence with density `≥ 263842/1000000 - 1/1000 > 1/6`. -/
theorem allOdd_eightBox_E_and_existence_of_box_engines {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (H : AllOddBoxEngines F) :
    OddTwin.E F ≤ ENNReal.ofReal eightBoxErrorBound ∧
    OddTwin.E F < ENNReal.ofReal 1 ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        0 < pairCount F n (1 : Fˣ) h ∧
        ∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n) ∧
      (∀ h : F[X], h - Polynomial.C (2 : F) * X ^ n ∈ V F n →
        0 < pairCount F n (-1 : Fˣ) h ∧
        ∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h)) :=
  allOdd_eightBox_E_and_existence h2 (allOdd_eightBox_transfer_of_box_engines (allOdd_card_ge_three h2) H)

end EightBoxClosure

/-! ## Section 4: Proposition 4.4 Safe-Cell Wiring & Quadrature Certificate Hooks -/

section QuadratureAndProp44Hooks

/-- **Proposition 4.4 Safe Stratified-Cell Wiring (ALL odd `3 ≤ |F|`)**:
Combines `CutoffRepair.safe_stratified_pre_region_valid`, `stratified_square_optimal_cost`, and
`allOdd_prop44_stratified_unsigned_vanish` into one theorem covering every point `(u, v)` of the
repaired `PreRegion` (zero off-diagonal cutoff, PSD, `d'`, or joint-semiprime obstruction!). -/
theorem allOdd_prop44_safe_cell_wiring {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {u v ε K_B m_c M_φ M_lam C₁ C₂ : ℝ} {k : ℕ}
    (hpre : OddTwin.Certs.Quadrature.UniversalPreBreach.PreRegion u v)
    (hk : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1 - 2 * u)
    (hε2 : 5 * ε < 6 * (1 - 2 * v) - (1 - 2 * u))
    (α_vec : Fin k → ℝ)
    (hMφ : 0 ≤ M_φ) (hMlam : 0 ≤ M_lam) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (φ : ℝ → ℝ) (hφ : ∀ t, |φ t| ≤ M_φ)
    (lam : ℕ → Multiset ℕ → ℝ) (hlam : ∀ n, 0 < n → ∀ t : Multiset ℕ, |lam n t| ≤ M_lam)
    (g : ℕ → Multiset ℕ → ℝ)
    (hg : ∀ n, 0 < n → ∀ m : Multiset ℕ, m.sum = n → (∀ d ∈ m, 0 < d) →
      |g n m| ≤ C₁ + C₂ * (2 : ℝ) ^ m.card) :
    let d_cut := 1 - 2 * u
    let A' := d_cut - ε
    let H := A' / (2 * (3 + 1 / (k : ℝ)))
    let Δ := H / (k : ℝ)
    let height : Fin k → ℝ := fun i => (((i : ℕ) : ℝ) + 1) * Δ
    let d : ℕ → ℝ := fun i => A' - 2 * H - 2 * ((i : ℝ) * Δ)
    let α : ℕ → ℝ := fun i => d i / ∑ j ∈ Finset.Icc 1 k, d j
    (0 < H ∧ H < (1 - 2 * v) - ε ∧ u + 2 * H < 1 / 2 ∧
      (∀ i : Fin k, height i ≤ H) ∧
      (∀ i : Fin k, 0 < safeCutoff d_cut ε H (height i)) ∧
      (∀ i : Fin k, safeCutoff d_cut ε H (height i) < u) ∧
      (∀ i : Fin k, 2 * safeCutoff d_cut ε H (height i) < 1 - v) ∧
      (∀ i j : Fin k,
        max (safeCutoff d_cut ε H (height i)) (safeCutoff d_cut ε H (height j)) +
          2 * (u + height i + height j) ≤ 1 - ε) ∧
      (PSDCutoff.safeCompletion d_cut ε m_c H height α_vec).PosSemidef ∧
      PSDCutoff.MatchesAdmitted (PSDCutoff.safeCompletion d_cut ε m_c H height α_vec) d_cut ε m_c height α_vec) ∧
    (∀ i ∈ Finset.Icc 1 k, 0 < d i) ∧
    (∑ i ∈ Finset.Icc 1 k, α i = 1) ∧
    (∑ i ∈ Finset.Icc 1 k, (α i) ^ 2 / Δ * (K_B / d i)) =
      4 * (3 + 1 / (k : ℝ)) * K_B / A' ^ 2 ∧
    (∀ i ∈ Finset.Icc 1 k,
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h
          (stratifiedSquareType n (Nat.floor (((H + (i : ℝ) * Δ) / 2) * (n : ℝ)))
            (d i) u u φ lam) (g n))) := by
  have hsafe := safe_stratified_pre_region_valid hpre k hk hε0 hε1 hε2 m_c α_vec
  have hA'pos : 0 < 1 - 2 * u - ε := by linarith only [hε1]
  have hopt := stratified_square_optimal_cost (A' := 1 - 2 * u - ε) (K_B := K_B) hA'pos hk
  refine ⟨hsafe, hopt.1, hopt.2.2.1, hopt.2.2.2, fun i hi => ?_⟩
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  set A' := 1 - 2 * u - ε
  set H := A' / (2 * (3 + 1 / (k : ℝ)))
  set Δ := H / (k : ℝ)
  have hHpos : 0 < H := hsafe.1
  have hΔpos : 0 < Δ := div_pos hHpos (Nat.cast_pos.mpr hk)
  have hhi_le : (i : ℝ) * Δ ≤ H := by
    dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hk)]
    nlinarith only [hHpos, show (i : ℝ) ≤ (k : ℝ) by exact_mod_cast hik]
  have hu2H : u + 2 * H < 1 / 2 := hsafe.2.2.1
  have hterm : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hΔpos.le
  have hR0 : 0 ≤ H + (i : ℝ) * Δ := by linarith only [hHpos, hterm]
  have hc_half : u + (H + (i : ℝ) * Δ) < 1 / 2 := by linarith only [hu2H, hhi_le]
  have hu0 : 0 ≤ u := by linarith only [hpre.1]
  exact allOdd_prop44_stratified_unsigned_vanish hq hR0
    (by linarith only [hu0, hR0]) hc_half le_rfl hMφ hMlam hC₁ hC₂ φ hφ lam hlam g hg

/-- **Pre-Breach Hook (`E(q) ≤ 0.00444 < 0.005 < 1`) Directly From the Positive-Part Formula**:
Wires `UniversalPreBreach.pre_lintegral_eq_positive_part` directly to
`AllOddExistenceBridge.allOdd_preBreach_00444_hook`.
Note: the unformalized numerical full-grid sum `≤ 2075 / 10^6` over `preSet` is kept explicit
because `OddTwin.Certs.Quadrature*` proves cell soundness/coverage, not the full grid sum. -/
theorem allOdd_preBreach_00444_from_positive_part {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0)
    (hpos_sum : (∫⁻ p in preSet,
        ENNReal.ofReal (positivePartLogarithmicIntegrand p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((2075 : ℝ) / 10 ^ 6))
    (hE_transfer : OddTwin.E F ≤
      ∫⁻ p in preSet,
        ENNReal.ofReal (oldBuchstabDensity UniversalLogGrid.globalKernel realBuchstab p.1 p.2) ∂volume) :
    OddTwin.E F ≤ ENNReal.ofReal ((444 : ℝ) / 10 ^ 5) ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        (1 - (5 : ℝ) / 1000) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        0 < pairCount F n (1 : Fˣ) h ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - Polynomial.C (2 : F) * X ^ n ∈ V F n →
        (1 - (5 : ℝ) / 1000) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        0 < pairCount F n (-1 : Fˣ) h ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) :=
  allOdd_preBreach_00444_hook h2 (pre_lintegral_eq_positive_part.trans_le hpos_sum) hE_transfer

/-- **Post-Breach Hook (`E(q) ≤ 0.00389 < 0.004 < 1`) + Old-Cap Checkpoint Summary**:
Combines `AllOddExistenceBridge.allOdd_postBreach_00389_hook`,
`OrderedUnion.old_cap_checkpoint_of_log_mesh`, and `CutoffRepair.repaired_conservative_margin_summary`.
Note: the unformalized `1536 × 192` full-grid log-mesh sum `≤ 1889404 / 10^9` is kept explicit. -/
theorem allOdd_postBreach_00389_and_cap_hook {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0)
    (hpost_mesh : (∫⁻ p in retainedSet,
        ENNReal.ofReal (outerDensity UniversalLogGrid.globalKernel logDensity p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((1889404 : ℝ) / 10 ^ 9))
    (hE_transfer : OddTwin.E F ≤
      ∫⁻ p in retainedSet,
        ENNReal.ofReal (oldBuchstabDensity UniversalLogGrid.globalKernel realBuchstab p.1 p.2) ∂volume) :
    OddTwin.E F ≤ ENNReal.ofReal ((389 : ℝ) / 10 ^ 5) ∧
    OddTwin.E F < ENNReal.ofReal ((4 : ℝ) / 1000) ∧
    (∫⁻ p in retainedSet, ENNReal.ofReal (oldCapDensity UniversalLogGrid.globalKernel p.1 p.2) ∂volume) ≤
      ENNReal.ofReal ((618152527872 : ℝ) / 10 ^ 14) ∧
    ((389 : ℚ) / 10 ^ 5 < 4 / 1000 ∧ (444 : ℚ) / 10 ^ 5 < 5 / 1000) ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        (1 - (4 : ℝ) / 1000) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        0 < pairCount F n (1 : Fˣ) h ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - Polynomial.C (2 : F) * X ^ n ∈ V F n →
        (1 - (4 : ℝ) / 1000) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        0 < pairCount F n (-1 : Fˣ) h ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) := by
  obtain ⟨hE, hlt, hex⟩ := allOdd_postBreach_00389_hook h2 hpost_mesh hE_transfer
  have hcap := old_cap_checkpoint_of_log_mesh UniversalLogGrid.globalKernel hpost_mesh
  have hsum := repaired_conservative_margin_summary
  exact ⟨hE, hlt, hcap, ⟨hsum.1, hsum.2.1⟩, hex⟩

/-- **Explicit Minimal Certificate Input for Proposition 4.5(1) (`E(q) ≤ 16477 / 10^6 < 1`)**:
Explicitly isolates the unformalized `520,710`-cell `N = 7200` stratified-square numerical sum
(which is NOT evaluated inside `OddTwin.Certs.Quadrature*`), alongside `AllOddTwoEngineCore F`
and the `M₀`-envelope transfer to that unformalized sum. -/
structure AllOddZeroAutoCertInputs (F : Type*) [Field F] [Fintype F] where
  /-- Elementary two-engine core (Prop 2.3 + Cor 2.4(1) + Prop 2.6). -/
  core : AllOddTwoEngineCore F
  /-- Unformalized `520,710`-cell `N = 7200` stratified-square quadrature envelope sum
  `≤ zeroAutoErrorBound = 16477 / 10^6`. -/
  envelope_sum_N7200 : ℝ
  envelope_sum_le : envelope_sum_N7200 ≤ zeroAutoErrorBound
  /-- Empirical-to-envelope bound connecting `D(Z_{M₀}, Z_{M₀})` (at `c = 428/1000`) to `envelope_sum_N7200`. -/
  middle_le_envelope :
    ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        |roughDiscrepancy F κ n slope h (markZc n (428 / 1000) (Set.Ico (6 / 25) (19 / 40)))
            (markZc n (428 / 1000) (Set.Ico (6 / 25) (19 / 40)))| ≤
          envelope_sum_N7200 + ε

/-- Direct assembly of `AllOddZeroAutoBridge F` and `allOdd_zeroAuto_E_and_existence` from
`AllOddZeroAutoCertInputs F`, keeping the unformalized `520,710`-cell sum transparently explicit. -/
theorem allOdd_zeroAuto_E_and_existence_of_cert_inputs {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (H : AllOddZeroAutoCertInputs F)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 - zeroAutoErrorBound) :
    OddTwin.E F ≤ ENNReal.ofReal (16477 / 1000000) ∧
    OddTwin.E F < ENNReal.ofReal 1 ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        (1 - (zeroAutoErrorBound + ε)) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (1 : Fˣ) h : ℝ) ∧
        0 < pairCount F n (1 : Fˣ) h ∧
        (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
      (∀ h : F[X], h - Polynomial.C (2 : F) * X ^ n ∈ V F n →
        (1 - (zeroAutoErrorBound + ε)) *
            ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n (-1 : Fˣ) h : ℝ) ∧
        0 < pairCount F n (-1 : Fˣ) h ∧
        (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) :=
  allOdd_zeroAuto_E_and_existence h2
    ⟨H.core, fun δ hδ => by
      obtain ⟨κ₀, hκ₀, hκ⟩ := H.middle_le_envelope δ hδ
      exact ⟨κ₀, hκ₀, fun κ h1 h2' => (hκ κ h1 h2').mono fun n hn slope h hh =>
        by linarith only [hn slope h hh, H.envelope_sum_le]⟩⟩
    hε hε'

end QuadratureAndProp44Hooks

end
end OddTwin.AllOddExistenceClosure
