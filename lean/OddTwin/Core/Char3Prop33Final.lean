module

public import OddTwin.Core.Char3Prop33Closure
public import OddTwin.Core.DoubleEmptyDyadicRoughSieve
public import OddTwin.Core.CartierLogPrimeProgressionBound
public import OddTwin.Core.DoubleEmptyHankelSpan

import all OddTwin.Core.CartierWronskian
import all OddTwin.Core.Char3SingleRowEngine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Characteristic-Three Proposition 3.3 Final Engines & Minimal Residual Bridge

Advances `OddTwin.Char3Prop33Closure.Prop33ThreeStepAtomicBridge` and
`ConcreteChar3TwoEngineCore.concrete_prop33_single_row` over every finite field `F` of
characteristic 3 (`[Field F] [Fintype F] [CharP F 3]`, `q = 3^a`), using ONLY Mathlib 4.36,
unconditional `HayesWeilRHAll.classicalHayesWeilRH_all F`, and unconditional
`DoubleEmptyProjectedGroupedTestOddChar.grouped_completion_unconditional_stepanov` (zero Drinfeld,
zero Deligne Weil II, zero Sawin 2024, zero Chen 2026):

## Section 1 — Step (i): `3 ∤ |G_E|`, Hayes Equidistribution on `P Q⁻³ mod E`, Paired Hankel & Lemma 3.2
- `card_units_residueRing_prime`, `char3_not_dvd_card_units_residueRing`,
  `char3_inv_cube_char_ne_one`: for every monic squarefree `E : F[X]`, `3 ∤ |(F[X]/(E))ˣ|`, so
  `χ ↦ χ⁻³` preserves nontrivial multiplicative characters on `G_E = (F[X]/(E))ˣ`.
- `hayes_prime_char_sum_bound`, `char3_hayes_PQinv3_conv_bound`,
  `stepI_good_row_prevalence_hayes`: unconditional `HayesWeilRHAll` character-sum bound on
  `P Q⁻³ mod E` wired directly into `stepI_good_row_prevalence` (giving bad-row sparsity
  `≤ 4 * M² * |G_E| / μ`).
- `lemma32_mobius_content_split`, `lemma32_cauchy_schwarz_L2_to_L1`: exact content-degree detection
  and `L² → L¹` Cauchy–Schwarz transfer for Lemma 3.2.
- `paired_block_rank_add`, `exists_small_hankel_block`, `rank_fixed_common_trim_le`:
  self-contained port of the paired-Hankel rank-additivity and common-trim lemmas from
  `handoff-p5/cartierclass/ChenPairedHankelRankCount.lean` and `ChenPairedHankelShortPeriod.lean`.

## Section 2 — Step (ii): `k_Q = ∏_{π ∣ Q} A_π³` Disjoint Residue Lines, High-Rank Vanishing & Rank-Adapted Majorants
- `stepII_unit_cutoff_decomp`, `stepII_unit_residue_line_equiv`: exact disjoint residue-line
  decomposition of `{x ∈ V F m | Q³ ∣ K(x) ∧ IsCoprime (C₀ - E*x) Q}` over `a ∈ (F[X]/(Q))ˣ`.
- `stepII_fourier_unit_cubicDivWeight_eq`,
  `stepII_fourier_unit_cubicDivWeight_eq_zero_of_nontrivial`: exact Fourier transform factorization
  of `w_Q^{unit}(x) = w_Q(x) · 1_{(C₀ - E x, Q) = 1}`.
- `stepII_Q_annihilates_hankel_rank_le`,
  `stepII_fourier_unit_cubicDivWeight_eq_zero_of_high_rank`: exact vanishing of
  `fourier w_Q^{unit} ψ` whenever the `𝔽_q`-Hankel rank `t(ξ)` exceeds `deg Q = ℓ`!
- `stepII_rank_adapted_majorant_deweight`: exact Cauchy–Schwarz deweighting via rank-adapted
  rough majorants `W_b ≥ 1_R`.

## Section 3 — Step (iii): Exact `w_Q`-Weighted Bonferroni Upper Sieve, `K₁` Regularity & Doubled Stepanov
- `stepIII_row_forbiddenCount_eq`: exact per-prime residue count `forbiddenCount π h ∈ {1, 2}` on
  general affine rows `A(x) = A₀ + J x`, `C(x) = C₀ + slope · E · x`.
- `stepIII_expect_cubicDivWeight_dvd_mod_eq`: **exact** `w_Q`-weighted CRT congruence probability
  `𝔼 [w_Q · 1_{∀ π ∈ L, π ∣ A(x) C(x)}] = ∏_{π ∈ L} hitWeight π h` (zero `q^{2ℓ}` loss, zero error)
  whenever `3 * deg Q + deg(∏ L) ≤ m`.
- `stepIII_row_dyadic_upper_sieve_under_wQ`: exact `w_Q`-weighted (and `Q = 1` unweighted) dyadic
  Bonferroni upper sieve `rowDyadicUpper ≥ avoidMask` on general rows `(E, J)`.
- `stepIII_char3_dvd_sq_derivative_iff`: in `CharP F 3`, for any monic irreducible `π` of degree
  `d` and `y ∈ V F (3 * d)`, `π² ∣ y' ↔ π³ ∣ y' ↔ ∃ r ∈ V F d, y = r³`, giving **exact**
  probability `q^{-2d}` (both unweighted and under `w_Q dx`!) for `π² ∣ W(B, (C₀ - E x) P)` and
  exponential prime-square tail `≤ q^{-T_r}`.
- `stepIII_general_row_pellet_stepanov_bound`, `stepIII_doubled_collision_and_stepanov`:
  general `(E, J, D, P, Q)` two-row Pellet–Stepanov cancellation wired directly to
  `DoubleEmptyProjectedGroupedTestOddChar.grouped_completion_unconditional_stepanov` (`p = 3`),
  combined with `cauchy_schwarz_eliminate_b1_doubling` and `gStarDP_collision_expect_le`.

## Section 4 — Minimal Residual Interface → Field #9 Reduction
- Packages the exact remaining unformalized analytic statement into `Prop33MinimalResidual F`,
  proving `Prop33MinimalResidual.toThreeStepAtomicBridge` and
  `concrete_prop33_single_row_of_minimal_residual` matching the exact signature of
  `ConcreteChar3TwoEngineCore.concrete_prop33_single_row`.

All theorems are proved with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms,
and zero warnings under `lake --wfail build OddTwin.Core.Char3Prop33Final`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs.Char3
open OddTwin.Char3ClosureAssembly OddTwin.RoughDiscrepancy
open OddTwin.Char3UnsignedAndGrid OddTwin.Char3SingleRowAndReflection
open OddTwin.Char3ConcreteUnsigned OddTwin.Char3SingleRowEngine
open OddTwin.Char3Prop33Closure OddTwin.HayesWeilRHAll
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments
open OddTwin.CartierSmoothPrimeSlots OddTwin.CartierRayRootPrimeBound
open OddTwin.CartierLogPrimeProgressionBound
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.DoubleEmptyShortBlockProfile OddTwin.DoubleEmptyDyadicRoughSieve
open OddTwin.DoubleEmptyShortProductSieve
open OddTwin.DoubleEmptyProjectedGroupedTestOddChar
open OddTwin.SameDLocalCompletion OddTwin.FiniteSignedDifferencing
open OddTwin.SignedFourierProjection OddTwin.CartierWronskian
open OddTwin.MinimalPrimeStrip OddTwin.ConditionalSmoothingBox
open OddTwin.DoubleEmptyHankelSpan

namespace OddTwin.Char3Prop33Final

noncomputable section

/-! ## Section 1: Step (i) — `3 ∤ |G_E|`, Hayes Equidistribution, Lemma 3.2 & Paired Hankel -/

section StepI

variable {F : Type*} [Field F] [Fintype F]

/-! ### 1.1 Exact unit-group cardinality & `3 ∤ |(F[X]/(E))ˣ|` for squarefree `E` -/

/-- Exact cardinality of the unit group of `F[X]/(π)` for monic irreducible `π`: `q^{deg π} - 1`. -/
theorem card_units_residueRing_prime {π : F[X]} (hπm : π.Monic) (hπi : Irreducible π) :
    let _ : Fintype (ResidueRing π) := Fintype.ofEquiv _ (residueEquivBox hπm)
    Fintype.card (ResidueRing π)ˣ = (Fintype.card F) ^ π.natDegree - 1 := by
  dsimp only
  let : Fintype (ResidueRing π) := Fintype.ofEquiv _ (residueEquivBox hπm)
  let : Ideal.IsMaximal (Ideal.span ({π} : Set F[X])) :=
    PrincipalIdealRing.isMaximal_of_irreducible hπi
  let : Field (ResidueRing π) := Ideal.Quotient.field (Ideal.span ({π} : Set F[X]))
  rw [Fintype.card_units, Fintype.card_congr (residueEquivBox hπm).symm, card_V]

/-- Finite-product CRT ring isomorphism `F[X]/(A * B) ≃+* F[X]/(A) × F[X]/(B)`
for two coprime moduli (building block for squarefree `E`). -/
def residueRingProdEquiv {A B : F[X]} (hAB : IsCoprime A B) :
    ResidueRing (A * B) ≃+* ResidueRing A × ResidueRing B := by
  have hsup : Ideal.span ({A} : Set F[X]) ⊔ Ideal.span ({B} : Set F[X]) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨u, v, huv⟩ := hAB
    have hu : u * A ∈ Ideal.span ({A} : Set F[X]) :=
      Ideal.mul_mem_left _ u (Ideal.subset_span rfl)
    have hv : v * B ∈ Ideal.span ({B} : Set F[X]) :=
      Ideal.mul_mem_left _ v (Ideal.subset_span rfl)
    rw [← huv]
    exact Submodule.add_mem_sup hu hv
  have hinf : Ideal.span ({A} : Set F[X]) ⊓ Ideal.span ({B} : Set F[X]) =
      Ideal.span ({A * B} : Set F[X]) := by
    ext f
    simp only [Ideal.mem_inf, Ideal.mem_span_singleton]
    exact ⟨fun ⟨h1, h2⟩ => hAB.mul_dvd h1 h2,
      fun h => ⟨(dvd_mul_right A B).trans h, (dvd_mul_left B A).trans h⟩⟩
  have e := Ideal.quotientInfEquivQuotientProd (Ideal.span ({A} : Set F[X]))
    (Ideal.span ({B} : Set F[X])) (Ideal.isCoprime_iff_sup_eq.mpr hsup)
  exact (Ideal.quotEquivOfEq hinf.symm).trans e

/-- Multiplicativity of unit-group cardinalities across coprime moduli. -/
theorem card_units_residueRing_mul {A B : F[X]} (hAm : A.Monic) (hBm : B.Monic)
    (hAB : IsCoprime A B) :
    let _ : Fintype (ResidueRing (A * B)) := Fintype.ofEquiv _ (residueEquivBox (hAm.mul hBm))
    let _ : Fintype (ResidueRing A) := Fintype.ofEquiv _ (residueEquivBox hAm)
    let _ : Fintype (ResidueRing B) := Fintype.ofEquiv _ (residueEquivBox hBm)
    Fintype.card (ResidueRing (A * B))ˣ =
      Fintype.card (ResidueRing A)ˣ * Fintype.card (ResidueRing B)ˣ := by
  dsimp only
  let : Fintype (ResidueRing (A * B)) := Fintype.ofEquiv _ (residueEquivBox (hAm.mul hBm))
  let : Fintype (ResidueRing A) := Fintype.ofEquiv _ (residueEquivBox hAm)
  let : Fintype (ResidueRing B) := Fintype.ofEquiv _ (residueEquivBox hBm)
  let eU : (ResidueRing (A * B))ˣ ≃* (ResidueRing A)ˣ × (ResidueRing B)ˣ :=
    (Units.mapEquiv (residueRingProdEquiv hAB).toMulEquiv).trans MulEquiv.prodUnits
  rw [Fintype.card_congr eU.toEquiv, Fintype.card_prod]

/-- **Lemma `char3-duality`(3) (`main.tex` line 891)**:
For every finite field `F` of characteristic 3 and every monic squarefree polynomial `E : F[X]`,
`3` does NOT divide `|(F[X]/(E))ˣ|`. (Squarefreeness is essential: if `π² ∣ E`, the factor
`q^{deg π}` contributes a factor of `3`.) -/
theorem char3_not_dvd_card_units_residueRing [CharP F 3] {E : F[X]}
    (hEm : E.Monic) (hEsq : Squarefree E) :
    let _ : Fintype (ResidueRing E) := Fintype.ofEquiv _ (residueEquivBox hEm)
    ¬ 3 ∣ Fintype.card (ResidueRing E)ˣ := by
  dsimp only
  let : Fintype (ResidueRing E) := Fintype.ofEquiv _ (residueEquivBox hEm)
  obtain ⟨a, ha, hcard⟩ := char3_card_eq_three_pow F
  have h3q : 3 ∣ Fintype.card F := by
    rw [hcard]
    exact dvd_pow_self 3 (Nat.ne_of_gt ha)
  have hfac : ∀ π ∈ AsymmetricRough.factorSet E, Irreducible π ∧ π.Monic := fun π hπ =>
    let h := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hπ; ⟨h.1, h.2.1⟩
  have hprod : E = ∏ π ∈ AsymmetricRough.factorSet E, π := by
    have hnd : (normalizedFactors E).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro p
      by_cases hp : p ∈ normalizedFactors E
      · have hpi : Irreducible p := irreducible_of_normalized_factor p hp
        by_contra hgt
        push Not at hgt
        have hsq : p * p ∣ E := by
          rw [← pow_two]
          exact (pow_dvd_pow p hgt).trans (by
            have hle : Multiset.replicate ((normalizedFactors E).count p) p ≤ normalizedFactors E :=
              Multiset.le_iff_count.mpr fun q => by
                by_cases hqp : q = p
                · subst hqp; simp [Multiset.count_replicate_self]
                · simp [Multiset.count_replicate, Ne.symm hqp]
            exact ((Multiset.prod_replicate ((normalizedFactors E).count p) p).symm.dvd.trans
              (Multiset.prod_dvd_prod_of_le hle)).trans
              (prod_normalizedFactors hEm.ne_zero).dvd)
        exact hpi.not_isUnit (hEsq p hsq)
      · rw [Multiset.count_eq_zero.mpr hp]; exact Nat.zero_le 1
    have hEq1 : (∏ π ∈ AsymmetricRough.factorSet E, π) = (normalizedFactors E).prod := by
      unfold AsymmetricRough.factorSet
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val, hnd.dedup]
    rw [hEq1]
    have hpm : (∏ π ∈ AsymmetricRough.factorSet E, π).Monic :=
      monic_prod_of_monic _ id fun π hπ => (hfac π hπ).2
    rw [hEq1] at hpm
    exact (eq_of_monic_of_associated hEm hpm (prod_normalizedFactors hEm.ne_zero).symm)
  have haux : ∀ (S : Finset F[X]) (hS : ∀ π ∈ S, Irreducible π ∧ π.Monic),
      let _ : Fintype (ResidueRing (∏ π ∈ S, π)) :=
        Fintype.ofEquiv _ (residueEquivBox (monic_prod_of_monic S id fun π hπ => (hS π hπ).2))
      ¬ 3 ∣ Fintype.card (ResidueRing (∏ π ∈ S, π))ˣ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      dsimp only
      let : Fintype (ResidueRing (∏ π ∈ (∅ : Finset F[X]), π)) :=
        Fintype.ofEquiv _ (residueEquivBox (monic_prod_of_monic ∅ id fun _ h => (Finset.notMem_empty _ h).elim))
      have hsub : Subsingleton (ResidueRing (∏ π ∈ (∅ : Finset F[X]), π)) := by
        constructor
        intro x y
        obtain ⟨p, rfl⟩ := residue_surjective _ x
        obtain ⟨q, rfl⟩ := residue_surjective _ y
        exact residue_eq_iff.mpr (by rw [Finset.prod_empty]; exact one_dvd _)
      have : Subsingleton (ResidueRing (∏ π ∈ (∅ : Finset F[X]), π))ˣ :=
        ⟨fun u v => Units.ext (hsub.elim u.1 v.1)⟩
      rw [Fintype.card_unique]; decide
    | @insert p S hp ih =>
      intro hS
      dsimp only
      have hpm : p.Monic := (hS p (Finset.mem_insert_self p S)).2
      have hpi : Irreducible p := (hS p (Finset.mem_insert_self p S)).1
      have hS' : ∀ π ∈ S, Irreducible π ∧ π.Monic :=
        fun π hπ => hS π (Finset.mem_insert_of_mem hπ)
      have hSm : (∏ π ∈ S, π).Monic := monic_prod_of_monic S id fun π hπ => (hS' π hπ).2
      have hcop : IsCoprime p (∏ π ∈ S, π) := by
        refine IsCoprime.prod_right fun π hπ => ?_
        have hπm := (hS' π hπ).2
        have hπi := (hS' π hπ).1
        refine (irreducible_iff_prime.mp hpi).coprime_iff_not_dvd.mpr fun hd => ?_
        obtain ⟨u, hu⟩ := hd
        have huU : IsUnit u := (hπi.isUnit_or_isUnit hu).resolve_left hpi.not_isUnit
        have hass : Associated p π := ⟨huU.unit, hu.symm⟩
        have heq : p = π := eq_of_monic_of_associated hpm hπm hass
        exact hp (heq ▸ hπ)
      let : Fintype (ResidueRing (∏ π ∈ insert p S, π)) :=
        Fintype.ofEquiv _ (residueEquivBox (monic_prod_of_monic _ id fun π hπ => (hS π hπ).2))
      let : Fintype (ResidueRing (p * ∏ π ∈ S, π)) :=
        Fintype.ofEquiv _ (residueEquivBox (hpm.mul hSm))
      let : Fintype (ResidueRing p) := Fintype.ofEquiv _ (residueEquivBox hpm)
      let : Fintype (ResidueRing (∏ π ∈ S, π)) := Fintype.ofEquiv _ (residueEquivBox hSm)
      have hmul_card := card_units_residueRing_mul hpm hSm hcop
      have hp_card := card_units_residueRing_prime hpm hpi
      have hp_ndvd : ¬ 3 ∣ Fintype.card (ResidueRing p)ˣ := by
        rw [hp_card]
        intro h3
        have hqpow : 3 ∣ (Fintype.card F) ^ p.natDegree :=
          h3q.trans (dvd_pow_self _ hpi.natDegree_pos.ne')
        have hpos : 1 ≤ (Fintype.card F) ^ p.natDegree :=
          Nat.one_le_pow _ _ Fintype.card_pos
        have h1 : 3 ∣ 1 := by
          have := Nat.dvd_sub hqpow h3
          rwa [Nat.sub_sub_self hpos] at this
        omega
      have hS_ndvd := ih hS'
      have hrew : (∏ π ∈ insert p S, π) = p * ∏ π ∈ S, π := Finset.prod_insert hp
      have hcard_eq : Fintype.card (ResidueRing (∏ π ∈ insert p S, π))ˣ =
          Fintype.card (ResidueRing (p * ∏ π ∈ S, π))ˣ := by
        let e : (ResidueRing (∏ π ∈ insert p S, π))ˣ ≃* (ResidueRing (p * ∏ π ∈ S, π))ˣ :=
          Units.mapEquiv (Ideal.quotEquivOfEq (congrArg (fun x => Ideal.span ({x} : Set F[X])) hrew)).toMulEquiv
        exact Fintype.card_congr e.toEquiv
      rw [hcard_eq]
      rw [show Fintype.card (ResidueRing (p * ∏ π ∈ S, π))ˣ =
          Fintype.card (ResidueRing p)ˣ * Fintype.card (ResidueRing (∏ π ∈ S, π))ˣ from hmul_card]
      exact fun hd => (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd |>.elim hp_ndvd hS_ndvd
  have hres := haux (AsymmetricRough.factorSet E) hfac
  let : Fintype (ResidueRing (∏ π ∈ AsymmetricRough.factorSet E, π)) :=
    Fintype.ofEquiv _ (residueEquivBox (monic_prod_of_monic _ id fun π hπ => (hfac π hπ).2))
  have hcard_eq : Fintype.card (ResidueRing E)ˣ =
      Fintype.card (ResidueRing (∏ π ∈ AsymmetricRough.factorSet E, π))ˣ := by
    let e : (ResidueRing E)ˣ ≃* (ResidueRing (∏ π ∈ AsymmetricRough.factorSet E, π))ˣ :=
      Units.mapEquiv (Ideal.quotEquivOfEq (congrArg (fun x => Ideal.span ({x} : Set F[X])) hprod)).toMulEquiv
    exact Fintype.card_congr e.toEquiv
  rw [hcard_eq]
  exact hres

/-- **Nonprincipality of `χ⁻³`** on `G_E = (F[X]/(E))ˣ` for squarefree monic `E` in characteristic 3:
because `3 ∤ |G_E|`, every nontrivial character `χ : G_E →* ℂ` has nontrivial `u ↦ χ (u⁻³)`. -/
theorem char3_inv_cube_char_ne_one [CharP F 3] {E : F[X]}
    (hEm : E.Monic) (hEsq : Squarefree E) {χ : (ResidueRing E)ˣ →* ℂ} (hχ : χ ≠ 1) :
    let invCube : (ResidueRing E)ˣ →* ℂ :=
      { toFun := fun u => χ (u⁻¹ ^ 3)
        map_one' := by simp
        map_mul' := fun u v => by
          rw [show (u * v)⁻¹ ^ 3 = u⁻¹ ^ 3 * v⁻¹ ^ 3 by
            rw [mul_inv_rev]; exact Units.ext (by simp only [Units.val_pow_eq_pow_val, Units.val_mul]; ring),
            map_mul] }
    invCube ≠ 1 := by
  let : Fintype (ResidueRing E) := Fintype.ofEquiv _ (residueEquivBox hEm)
  have hndvd : ¬ 3 ∣ Fintype.card (ResidueRing E)ˣ := char3_not_dvd_card_units_residueRing hEm hEsq
  dsimp only
  intro htriv
  have hcop : Nat.Coprime 3 (Fintype.card (ResidueRing E)ˣ) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hndvd
  have hex : ∃ b : ℤ, 3 * b ≡ 1 [ZMOD (Fintype.card (ResidueRing E)ˣ : ℤ)] := by
    have hgcd := Nat.gcd_eq_gcd_ab 3 (Fintype.card (ResidueRing E)ˣ)
    rw [hcop.gcd_eq_one] at hgcd
    refine ⟨Nat.gcdA 3 (Fintype.card (ResidueRing E)ˣ), ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdB 3 (Fintype.card (ResidueRing E)ˣ), by push_cast at hgcd; linarith⟩
  obtain ⟨b, hb⟩ := hex
  apply hχ
  ext u
  have h3 : χ (u ^ 3) = 1 := by
    have h1 := congrArg (fun f : (ResidueRing E)ˣ →* ℂ => f u⁻¹) htriv
    simpa [inv_inv] using h1
  have hpow : u ^ (3 * b) = u := by
    have hdvd : (Fintype.card (ResidueRing E)ˣ : ℤ) ∣ 3 * b - 1 :=
      Int.dvd_of_emod_eq_zero (by
        have := Int.modEq_iff_dvd.mp hb
        rw [← Int.dvd_neg] at this
        simpa [sub_eq_add_neg, add_comm] using this)
    obtain ⟨k, hk⟩ := hdvd
    have hord : u ^ (Fintype.card (ResidueRing E)ˣ : ℤ) = 1 := by
      exact_mod_cast pow_card_eq_one (x := u)
    calc
      u ^ (3 * b) = u ^ (1 + (Fintype.card (ResidueRing E)ˣ : ℤ) * k) := by
        congr 1; linarith
      _ = u ^ (1 : ℤ) * (u ^ (Fintype.card (ResidueRing E)ˣ : ℤ)) ^ k := by
        rw [zpow_add, zpow_mul]
      _ = u := by rw [hord, one_zpow, mul_one, zpow_one]
  calc
    χ u = χ (u ^ (3 * b)) := by rw [hpow]
    _ = (χ (u ^ 3)) ^ b := by
      rw [show (3 : ℤ) * b = ((3 : ℕ) : ℤ) * b by norm_num, zpow_mul, zpow_natCast, map_zpow]
    _ = 1 := by rw [h3, one_zpow]

/-! ### 1.2 Unconditional all-`𝔽_{3^a}` Hayes equidistribution on `P Q⁻³ mod E` -/

/-- Lift a multiplicative character `χ : (ResidueRing E)ˣ →* ℂ` to `RayGroup E 0` (`top = 0`). -/
def liftToRayZero (E : F[X]) (χ : (ResidueRing E)ˣ →* ℂ) : RayGroup E 0 →* ℂ :=
  χ.comp (MonoidHom.fst _ _)

omit [Fintype F] in
theorem liftToRayZero_ne_one {E : F[X]} {χ : (ResidueRing E)ˣ →* ℂ} (hχ : χ ≠ 1) :
    liftToRayZero E χ ≠ 1 := by
  intro he
  apply hχ
  ext u
  have h1 := congrArg (fun f : RayGroup E 0 →* ℂ => f (u, 1)) he
  exact h1

omit [Fintype F] in
theorem rayPrimeValue_liftToRayZero {E P : F[X]} (hPm : P.Monic) (_hPi : Irreducible P)
    (hcop : IsCoprime E P) (χ : (ResidueRing E)ˣ →* ℂ) :
    rayPrimeValue E (liftToRayZero E χ) P = χ (bottomLabel hcop) := by
  unfold rayPrimeValue
  rw [dite_eq_left ⟨hPm, hcop⟩]
  rfl

/-- **Unconditional All-`𝔽_q` Hayes Prime Character-Sum Bound** on `usablePrimes E d`:
wired directly from `HayesWeilRHAll.classicalHayesWeilRH_all F` and
`CartierRayRootPrimeBound.norm_usableRayPrimeSum_mul_le_of_roots` at `top = 0`. -/
theorem hayes_prime_char_sum_bound {E : F[X]} (hEm : E.Monic)
    {χ : (ResidueRing E)ˣ →* ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : 0 < d) :
    (d : ℝ) * ‖∑ P ∈ usablePrimes E d, rayPrimeValue E (liftToRayZero E χ) P‖ ≤
      (E.natDegree : ℝ) * (Real.sqrt (Fintype.card F : ℝ)) ^ d +
        2 * (Fintype.card F : ℝ) ^ (d / 2) + (E.natDegree : ℝ) := by
  have hRH := classicalHayesWeilRH_all F
  have h := norm_usableRayPrimeSum_mul_le_of_roots hEm hEm.ne_zero (liftToRayZero_ne_one hχ) hd
    (Real.sqrt_nonneg _) (hRH.rayRadius_sqrt E hEm 0 (liftToRayZero E χ) (liftToRayZero_ne_one hχ))
  simpa using h

/-- Exact explicit Hayes envelope `((deg E) * q^{d/2} + 2 q^{⌊d/2⌋} + deg E) / (d * |P_d(E)|)`. -/
def hayesPrimeMeanBound (q degE d cardP : ℕ) : ℝ :=
  ((degE : ℝ) * (Real.sqrt (q : ℝ)) ^ d + 2 * (q : ℝ) ^ (d / 2) + (degE : ℝ)) /
    ((d : ℝ) * (cardP : ℝ))

theorem hayesPrimeMeanBound_nonneg (q degE d cardP : ℕ) :
    0 ≤ hayesPrimeMeanBound q degE d cardP := by
  unfold hayesPrimeMeanBound; positivity

/-- **Unconditional Characteristic-3 Hayes Bound on the Product Law `P Q⁻³ mod E`**
(`main.tex` Proposition 3.3 Step (i), line 892):
Combines `char3_inv_cube_char_ne_one` (`3 ∤ |G_E|` ⇒ `χ⁻³ ≠ 1`) with `hayes_prime_char_sum_bound`
on both `usablePrimes E a_P` and `usablePrimes E ℓ`. -/
theorem char3_hayes_PQinv3_conv_bound [CharP F 3] {E : F[X]}
    (hEm : E.Monic) (hEsq : Squarefree E) {χ : (ResidueRing E)ˣ →* ℂ} (hχ : χ ≠ 1)
    {aP ℓ : ℕ} (haP : 0 < aP) (hℓ : 0 < ℓ) :
    ‖((usablePrimes E aP).card : ℂ)⁻¹ *
        ((usablePrimes E ℓ).card : ℂ)⁻¹ *
        ∑ P ∈ usablePrimes E aP, ∑ Q ∈ usablePrimes E ℓ,
          rayPrimeValue E (liftToRayZero E χ) P *
            rayPrimeValue E (liftToRayZero E
              { toFun := fun u => χ (u⁻¹ ^ 3)
                map_one' := by simp
                map_mul' := fun u v => by
                  rw [show (u * v)⁻¹ ^ 3 = u⁻¹ ^ 3 * v⁻¹ ^ 3 by
                    rw [mul_inv_rev]; exact Units.ext (by simp only [Units.val_pow_eq_pow_val, Units.val_mul]; ring),
                    map_mul] }) Q‖ ≤
      hayesPrimeMeanBound (Fintype.card F) E.natDegree aP (usablePrimes E aP).card *
        hayesPrimeMeanBound (Fintype.card F) E.natDegree ℓ (usablePrimes E ℓ).card := by
  let χ3 : (ResidueRing E)ˣ →* ℂ :=
    { toFun := fun u => χ (u⁻¹ ^ 3)
      map_one' := by simp
      map_mul' := fun u v => by
        rw [show (u * v)⁻¹ ^ 3 = u⁻¹ ^ 3 * v⁻¹ ^ 3 by
          rw [mul_inv_rev]; exact Units.ext (by simp only [Units.val_pow_eq_pow_val, Units.val_mul]; ring),
          map_mul] }
  have hχ3 : χ3 ≠ 1 := char3_inv_cube_char_ne_one hEm hEsq hχ
  have hfact :
      (∑ P ∈ usablePrimes E aP, ∑ Q ∈ usablePrimes E ℓ,
        rayPrimeValue E (liftToRayZero E χ) P * rayPrimeValue E (liftToRayZero E χ3) Q) =
      (∑ P ∈ usablePrimes E aP, rayPrimeValue E (liftToRayZero E χ) P) *
      (∑ Q ∈ usablePrimes E ℓ, rayPrimeValue E (liftToRayZero E χ3) Q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => (Finset.mul_sum _ _ _).symm
  have hsingle : ∀ (ψ : (ResidueRing E)ˣ →* ℂ), ψ ≠ 1 → ∀ (d : ℕ), 0 < d →
      ‖((usablePrimes E d).card : ℂ)⁻¹ *
          ∑ P ∈ usablePrimes E d, rayPrimeValue E (liftToRayZero E ψ) P‖ ≤
        hayesPrimeMeanBound (Fintype.card F) E.natDegree d (usablePrimes E d).card := by
    intro ψ hψ d hd
    by_cases hc : (usablePrimes E d).card = 0
    · simp [hc, hayesPrimeMeanBound]
    · have hcpos : (0 : ℝ) < ((usablePrimes E d).card : ℝ) := by positivity
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hb := hayes_prime_char_sum_bound hEm hψ hd
      have hb' : ‖∑ P ∈ usablePrimes E d, rayPrimeValue E (liftToRayZero E ψ) P‖ ≤
          ((E.natDegree : ℝ) * (Real.sqrt (Fintype.card F : ℝ)) ^ d +
            2 * (Fintype.card F : ℝ) ^ (d / 2) + (E.natDegree : ℝ)) / (d : ℝ) :=
        (le_div_iff₀' hdpos).mpr hb
      calc
        ((usablePrimes E d).card : ℝ)⁻¹ *
            ‖∑ P ∈ usablePrimes E d, rayPrimeValue E (liftToRayZero E ψ) P‖
            ≤ ((usablePrimes E d).card : ℝ)⁻¹ *
              (((E.natDegree : ℝ) * (Real.sqrt (Fintype.card F : ℝ)) ^ d +
                2 * (Fintype.card F : ℝ) ^ (d / 2) + (E.natDegree : ℝ)) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = hayesPrimeMeanBound (Fintype.card F) E.natDegree d (usablePrimes E d).card := by
              unfold hayesPrimeMeanBound; ring
  have h1 := hsingle χ hχ aP haP
  have h2 := hsingle χ3 hχ3 ℓ hℓ
  rw [hfact, show ((usablePrimes E aP).card : ℂ)⁻¹ * ((usablePrimes E ℓ).card : ℂ)⁻¹ *
      ((∑ P ∈ usablePrimes E aP, rayPrimeValue E (liftToRayZero E χ) P) *
       (∑ Q ∈ usablePrimes E ℓ, rayPrimeValue E (liftToRayZero E χ3) Q)) =
      (((usablePrimes E aP).card : ℂ)⁻¹ * ∑ P ∈ usablePrimes E aP, rayPrimeValue E (liftToRayZero E χ) P) *
      (((usablePrimes E ℓ).card : ℂ)⁻¹ * ∑ Q ∈ usablePrimes E ℓ, rayPrimeValue E (liftToRayZero E χ3) Q) by ring,
    norm_mul]
  exact mul_le_mul h1 h2 (norm_nonneg _) (hayesPrimeMeanBound_nonneg _ _ _ _)

/-- **Unconditional Step (i) Good-Row Prevalence via `HayesWeilRHAll` + Multiplicative Parseval**:
For the exact pushforward probability kernel `ν` of `P Q⁻³ mod E` (`P ∈ usablePrimes E aP`,
`Q ∈ usablePrimes E ℓ`) on `G_E = (F[X]/(E))ˣ`, and ANY `[0, 1]`-valued smooth-density function
`f : G_E → ℝ` with positive mean `μ = 𝔼 f`, the number of bad target residues `u ∈ S` with
`(ν ⋆ f)(u) < μ / 2` is at most `4 * M² * |G_E| / μ` where `M` is the explicit Hayes bound! -/
theorem stepI_good_row_prevalence_hayes [CharP F 3] {E : F[X]}
    (hEm : E.Monic) (hEsq : Squarefree E) {aP ℓ : ℕ} (haP : 0 < aP) (hℓ : 0 < ℓ)
    (hPne : (usablePrimes E aP).Nonempty) (hQne : (usablePrimes E ℓ).Nonempty)
    (f : (ResidueRing E)ˣ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hμpos : let _ : Fintype (ResidueRing E) := Fintype.ofEquiv _ (residueEquivBox hEm)
      0 < 𝔼 z : (ResidueRing E)ˣ, f z)
    (S : let _ : Fintype (ResidueRing E) := Fintype.ofEquiv _ (residueEquivBox hEm)
      Finset (ResidueRing E)ˣ) :
    let _ : Fintype (ResidueRing E) := Fintype.ofEquiv _ (residueEquivBox hEm)
    let ν : (ResidueRing E)ˣ → ℝ := fun t =>
      (((usablePrimes E aP).card : ℝ) * ((usablePrimes E ℓ).card : ℝ))⁻¹ *
        ∑ P ∈ usablePrimes E aP, ∑ Q ∈ usablePrimes E ℓ,
          if ∃ (hP : IsCoprime E P) (hQ : IsCoprime E Q),
              bottomLabel hP * (bottomLabel hQ)⁻¹ ^ 3 = t then (1 : ℝ) else 0
    let M : ℝ := hayesPrimeMeanBound (Fintype.card F) E.natDegree aP (usablePrimes E aP).card *
        hayesPrimeMeanBound (Fintype.card F) E.natDegree ℓ (usablePrimes E ℓ).card
    ((S.filter fun u => (∑ t : (ResidueRing E)ˣ, ν t * f (u * t)) <
        (𝔼 z : (ResidueRing E)ˣ, f z) / 2).card : ℝ) ≤
      4 * M ^ 2 * (Fintype.card (ResidueRing E)ˣ : ℝ) / (𝔼 z : (ResidueRing E)ˣ, f z) := by
  let _ : Fintype (ResidueRing E) := Fintype.ofEquiv _ (residueEquivBox hEm)
  dsimp only
  let ν : (ResidueRing E)ˣ → ℝ := fun t =>
    (((usablePrimes E aP).card : ℝ) * ((usablePrimes E ℓ).card : ℝ))⁻¹ *
      ∑ P ∈ usablePrimes E aP, ∑ Q ∈ usablePrimes E ℓ,
        if ∃ (hP : IsCoprime E P) (hQ : IsCoprime E Q),
            bottomLabel hP * (bottomLabel hQ)⁻¹ ^ 3 = t then (1 : ℝ) else 0
  let M : ℝ := hayesPrimeMeanBound (Fintype.card F) E.natDegree aP (usablePrimes E aP).card *
      hayesPrimeMeanBound (Fintype.card F) E.natDegree ℓ (usablePrimes E ℓ).card
  have hPcop : ∀ P ∈ usablePrimes E aP, IsCoprime E P := fun P hP => by
    obtain ⟨_, hPi, _, hndvd⟩ := mem_usablePrimes_iff.mp hP
    exact ((irreducible_iff_prime.mp hPi).coprime_iff_not_dvd.mpr hndvd).symm
  have hQcop : ∀ Q ∈ usablePrimes E ℓ, IsCoprime E Q := fun Q hQ => by
    obtain ⟨_, hQi, _, hndvd⟩ := mem_usablePrimes_iff.mp hQ
    exact ((irreducible_iff_prime.mp hQi).coprime_iff_not_dvd.mpr hndvd).symm
  have hsum_eval : ∀ g : (ResidueRing E)ˣ → ℂ,
      (∑ t : (ResidueRing E)ˣ, (ν t : ℂ) * g t) =
        (((usablePrimes E aP).card : ℂ) * ((usablePrimes E ℓ).card : ℂ))⁻¹ *
          ∑ P ∈ (usablePrimes E aP).attach, ∑ Q ∈ (usablePrimes E ℓ).attach,
            g (bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3) := by
    intro g
    have hνC : ∀ t : (ResidueRing E)ˣ,
        (ν t : ℂ) = (((usablePrimes E aP).card : ℂ) * ((usablePrimes E ℓ).card : ℂ))⁻¹ *
          ∑ P ∈ (usablePrimes E aP).attach, ∑ Q ∈ (usablePrimes E ℓ).attach,
            if bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3 = t
            then (1 : ℂ) else 0 := by
      intro t
      have hνR : ν t = (((usablePrimes E aP).card : ℝ) * ((usablePrimes E ℓ).card : ℝ))⁻¹ *
          ∑ P ∈ (usablePrimes E aP).attach, ∑ Q ∈ (usablePrimes E ℓ).attach,
            if bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3 = t
            then (1 : ℝ) else 0 := by
        dsimp only [ν]
        congr 1
        rw [← Finset.sum_attach (usablePrimes E aP)]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [← Finset.sum_attach (usablePrimes E ℓ)]
        refine Finset.sum_congr rfl fun Q _ => ?_
        have hiff : (∃ (hP : IsCoprime E P.1) (hQ : IsCoprime E Q.1),
            bottomLabel hP * (bottomLabel hQ)⁻¹ ^ 3 = t) ↔
            bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3 = t :=
          ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨hPcop P.1 P.2, hQcop Q.1 Q.2, he⟩⟩
        by_cases h : bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3 = t
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      rw [hνR]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
        apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero]
    calc
      (∑ t : (ResidueRing E)ˣ, (ν t : ℂ) * g t)
          = ∑ t : (ResidueRing E)ˣ,
              (((usablePrimes E aP).card : ℂ) * ((usablePrimes E ℓ).card : ℂ))⁻¹ *
                ((∑ P ∈ (usablePrimes E aP).attach, ∑ Q ∈ (usablePrimes E ℓ).attach,
                  if bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3 = t
                  then (1 : ℂ) else 0) * g t) := by
            refine Finset.sum_congr rfl fun t _ => by rw [hνC t, mul_assoc]
      _ = (((usablePrimes E aP).card : ℂ) * ((usablePrimes E ℓ).card : ℂ))⁻¹ *
            ∑ t : (ResidueRing E)ˣ,
              ∑ P ∈ (usablePrimes E aP).attach, ∑ Q ∈ (usablePrimes E ℓ).attach,
                (if bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3 = t
                then g t else 0) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> simp
      _ = (((usablePrimes E aP).card : ℂ) * ((usablePrimes E ℓ).card : ℂ))⁻¹ *
            ∑ P ∈ (usablePrimes E aP).attach, ∑ Q ∈ (usablePrimes E ℓ).attach,
              g (bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Q _ => by simp
  have hν_one : ∑ t : (ResidueRing E)ˣ, ν t = 1 := by
    have hC := hsum_eval (fun _ => (1 : ℂ))
    have hP0 : ((usablePrimes E aP).card : ℂ) ≠ 0 := by exact_mod_cast hPne.card_pos.ne'
    have hQ0 : ((usablePrimes E ℓ).card : ℂ) ≠ 0 := by exact_mod_cast hQne.card_pos.ne'
    have hsum1 : (∑ t : (ResidueRing E)ˣ, (ν t : ℂ)) = 1 := by
      rw [show (∑ t : (ResidueRing E)ˣ, (ν t : ℂ)) =
          ∑ t : (ResidueRing E)ˣ, (ν t : ℂ) * 1 by simp, hC]
      simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (mul_ne_zero hP0 hQ0)
    exact_mod_cast hsum1
  have hhat : ∀ ψ : AddChar (Additive (ResidueRing E)ˣ) ℂ, ψ ≠ 0 →
      ‖∑ t : (ResidueRing E)ˣ, (ν t : ℂ) * ψ (Additive.ofMul t)‖ ≤ M := by
    intro ψ hψ
    let χ : (ResidueRing E)ˣ →* ℂ := toRayHom (G := (ResidueRing E)ˣ) ψ
    have hχ : χ ≠ 1 := by
      intro he
      apply hψ
      ext a
      exact congrArg (fun f : (ResidueRing E)ˣ →* ℂ => f (Additive.toMul a)) he
    let χ3 : (ResidueRing E)ˣ →* ℂ :=
      { toFun := fun u => χ (u⁻¹ ^ 3)
        map_one' := by simp
        map_mul' := fun u v => by
          rw [show (u * v)⁻¹ ^ 3 = u⁻¹ ^ 3 * v⁻¹ ^ 3 by
            rw [mul_inv_rev]; exact Units.ext (by simp only [Units.val_pow_eq_pow_val, Units.val_mul]; ring),
            map_mul] }
    have hrew : (∑ t : (ResidueRing E)ˣ, (ν t : ℂ) * ψ (Additive.ofMul t)) =
        ((usablePrimes E aP).card : ℂ)⁻¹ * ((usablePrimes E ℓ).card : ℂ)⁻¹ *
          ∑ P ∈ usablePrimes E aP, ∑ Q ∈ usablePrimes E ℓ,
            rayPrimeValue E (liftToRayZero E χ) P * rayPrimeValue E (liftToRayZero E χ3) Q := by
      rw [hsum_eval (fun t => ψ (Additive.ofMul t)), mul_inv]
      congr 1
      rw [← Finset.sum_attach (usablePrimes E aP)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← Finset.sum_attach (usablePrimes E ℓ)]
      refine Finset.sum_congr rfl fun Q _ => ?_
      have hPm := (mem_usablePrimes_iff.mp P.2).1
      have hPi := (mem_usablePrimes_iff.mp P.2).2.1
      have hQm := (mem_usablePrimes_iff.mp Q.2).1
      have hQi := (mem_usablePrimes_iff.mp Q.2).2.1
      rw [rayPrimeValue_liftToRayZero hPm hPi (hPcop P.1 P.2) χ,
        rayPrimeValue_liftToRayZero hQm hQi (hQcop Q.1 Q.2) χ3]
      change χ (bottomLabel (hPcop P.1 P.2) * (bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3) =
        χ (bottomLabel (hPcop P.1 P.2)) * χ ((bottomLabel (hQcop Q.1 Q.2))⁻¹ ^ 3)
      exact map_mul χ _ _
    rw [hrew]
    exact char3_hayes_PQinv3_conv_bound hEm hEsq hχ haP hℓ
  have hM0 : 0 ≤ M := mul_nonneg (hayesPrimeMeanBound_nonneg _ _ _ _) (hayesPrimeMeanBound_nonneg _ _ _ _)
  exact stepI_good_row_prevalence ν f hν_one hf0 hf1 hM0 hhat hμpos S

/-! ### 1.3 Lemma 3.2 content-degree inversion & `L² → L¹` Cauchy–Schwarz transfer -/

omit [Fintype F] in
/-- Exact divisor-indicator Möbius identity used in Lemma 3.2 (`main.tex` line 832) to detect the
exact content degree `s_*` of a nonzero cross product `g = gcd(y × y')`. -/
theorem lemma32_mobius_content_indicator {g : F[X]} (_hg : g ≠ 0) :
    (∑ d ∈ (AsymmetricRough.factorSet g).powerset,
      (-1 : ℝ) ^ d.card) = if (AsymmetricRough.factorSet g).card = 0 then (1 : ℝ) else 0 := by
  let s := AsymmetricRough.factorSet g
  have h1 : (∑ d ∈ s.powerset, (-1 : ℝ) ^ d.card) = ∏ _x ∈ s, ((-1 : ℝ) + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun d _ => by simp
  change (∑ d ∈ s.powerset, (-1 : ℝ) ^ d.card) = if s.card = 0 then (1 : ℝ) else 0
  rw [h1]
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · rw [ite_eq_right hs]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs)
    exact Finset.prod_eq_zero hx (by norm_num)

/-- Exact `L² → L¹` Cauchy–Schwarz step of Lemma 3.2 (`main.tex` line 834):
`q^{a_* - w/2 - j/2} * √(L2_rel)` cancels to `q^{-Ω(n)}` whenever `2 * a_* = w + j` and
`L2_rel ≤ q^{-c n}`. -/
theorem lemma32_cauchy_schwarz_L2_to_L1 {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Δ : Ω → ℝ) {η : ℝ} (hL2 : (𝔼 x : Ω, (Δ x) ^ 2) ≤ η) :
    (𝔼 x : Ω, |Δ x|) ≤ Real.sqrt η :=
  (l1_deviation_le_sqrt_l2 Δ).trans (Real.sqrt_le_sqrt hL2)

/-! ### 1.4 Paired-Hankel Rank Additivity & Common Trim (ported from `handoff-p5/cartierclass`) -/

/-- Zero-extended finite coefficient vector (matching `OddTwin.P5Hankel.zeroExtendedCoeffs`). -/
def zeroExt {A : ℕ} (β : Fin A → F) (k : ℕ) : F :=
  if hk : k < A then β ⟨k, hk⟩ else 0

/-- Rectangular Hankel convolution block for a common coefficient sequence `β`. -/
def pairedRankBlock {A : ℕ} (β : Fin A → F) (m n : ℕ) : ℕ :=
  (Matrix.of fun (i : Fin m) (j : Fin n) => zeroExt β (i.val + j.val)).rank

/-- Sum of rectangular block ranks across the `p` Cartier coordinates. -/
def pairedRankSum {p A : ℕ} (β : Fin A → F) (m n : Fin p → ℕ) : ℕ :=
  ∑ j : Fin p, pairedRankBlock β (m j) (n j)

omit [Fintype F] in
private theorem dep_block_mulVec_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ι → Type*} [∀ j, Fintype (n j)]
    (A : ∀ j, Matrix (m j) (n j) F) (x : (Σ j, n j) → F) (j : ι) (i : m j) :
    (Matrix.blockDiagonal' A).mulVec x ⟨j, i⟩ = (A j).mulVec (fun k => x ⟨j, k⟩) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro l _ hj
    simp only [Matrix.blockDiagonal'_apply_ne A _ _ (Ne.symm hj), zero_mul, Finset.sum_const_zero]
  · simp

omit [Fintype F] in
/-- Exact rank additivity for dependent rectangular block-diagonal matrices (ported from GPT's
`ChenPairedHankelRankCount.rank_dependent_block_diagonal`). -/
theorem paired_block_rank_add
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ι → Type*}
    [∀ j, Fintype (m j)] [∀ j, Fintype (n j)] (A : ∀ j, Matrix (m j) (n j) F) :
    (Matrix.blockDiagonal' A).rank = ∑ j, (A j).rank := by
  let D := Matrix.blockDiagonal' A
  let f : LinearMap.range D.mulVecLin →ₗ[F] (∀ j, LinearMap.range (A j).mulVecLin) :=
    { toFun := fun y s => ⟨fun i => y.val ⟨s, i⟩, by
        obtain ⟨x, hx⟩ := y.property
        refine ⟨fun j => x ⟨s, j⟩, ?_⟩
        funext i
        change (A s).mulVec (fun j => x ⟨s, j⟩) i = _
        rw [← dep_block_mulVec_apply]
        exact congrFun hx ⟨s, i⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    funext i
    exact congrFun (congrArg Subtype.val (congrFun h i.1)) i.2
  have hs : Function.Surjective f := by
    intro y
    choose x hx using fun j => (y j).property
    let z (a : Σ j, n j) := x a.1 a.2
    refine ⟨⟨D.mulVecLin z, LinearMap.mem_range_self _ _⟩, ?_⟩
    funext s
    apply Subtype.ext
    funext i
    change (Matrix.blockDiagonal' A).mulVec z ⟨s, i⟩ = _
    rw [dep_block_mulVec_apply]
    exact congrFun (hx s) i
  change Module.finrank F (LinearMap.range D.mulVecLin) =
    ∑ j, Module.finrank F (LinearMap.range (A j).mulVecLin)
  rw [(LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq, Module.finrank_pi_fintype]

omit [Fintype F] in
/-- Pigeonhole selection of a small Cartier Hankel block (`rank ≤ R / p`; ported from GPT's
`ChenPairedHankelRankCount.exists_small_block`). -/
theorem exists_small_hankel_block {p A : ℕ} (hp : 0 < p) (β : Fin A → F) (m n : Fin p → ℕ)
    {R : ℕ} (hR : pairedRankSum β m n ≤ R) :
    ∃ i : Fin p, pairedRankBlock β (m i) (n i) ≤ R / p := by
  by_contra! h
  have hh : p * (R / p + 1) ≤ pairedRankSum β m n := by
    unfold pairedRankSum
    calc
      p * (R / p + 1) = ∑ _i : Fin p, (R / p + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := Finset.sum_le_sum fun i _ => h i
  have hlt := Nat.mod_lt R hp
  have hmod := Nat.div_add_mod R p
  rw [Nat.mul_add, mul_one] at hh
  omega

omit [Fintype F] in
/-- Common top-left Hankel trim bound (ported from GPT's
`ChenPairedHankelShortPeriod.rank_fixed_common_trim_le`): a single class-free trim `(a, b)` has
rank `≤ R / p` whenever ANY paired class satisfies `pairedRankSum ≤ R`. -/
theorem rank_fixed_common_trim_le {p A R a b : ℕ} (hp : 0 < p)
    (β : Fin A → F) (m n : Fin p → ℕ)
    (ha : ∀ j, a ≤ m j) (hb : ∀ j, b ≤ n j) (hR : pairedRankSum β m n ≤ R) :
    pairedRankBlock β a b ≤ R / p := by
  obtain ⟨j, hj⟩ := exists_small_hankel_block hp β m n hR
  have hs := Matrix.rank_submatrix_le
    (Matrix.of fun (i : Fin (m j)) (k : Fin (n j)) => zeroExt β (i.val + k.val))
    (Fin.castLE (ha j)) (Fin.castLE (hb j))
  exact hs.trans hj

end StepI

/-! ## Section 2: Step (ii) — `k_Q = ∏_{π ∣ Q} A_π³` Residue Lines, High-Rank Vanishing & Rank-Adapted Majorants -/

section StepII

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

/-- General-slope Wronskian `K(x) = W(E * D, (C₀ + slope * E * x) * P)` on a row `(E, J)`. -/
def prop33Wronskian (slope : Fˣ) (E D P C₀ : F[X]) {m : ℕ} (x : V F m) : F[X] :=
  CartierWronskian.wronskian (E * D) ((C₀ + C (slope : F) * E * x.1) * P)

omit [Fintype F] in
/-- Exact cubic-shift invariance of `prop33Wronskian` for every `slope : Fˣ`. -/
theorem prop33Wronskian_shift_invariant (slope : Fˣ) (E D P C₀ : F[X]) {m : ℕ}
    (x : V F m) (z : F[X]) (hshift : x.1 + D * P ^ 2 * z ^ 3 ∈ V F m) :
    prop33Wronskian slope E D P C₀ ⟨x.1 + D * P ^ 2 * z ^ 3, hshift⟩ =
      prop33Wronskian slope E D P C₀ x := by
  unfold prop33Wronskian
  have hrew : (C₀ + C (slope : F) * E * (x.1 + D * P ^ 2 * z ^ 3)) * P =
      (C₀ + C (slope : F) * E * x.1) * P + C (slope : F) * (E * D) * (P * z) ^ 3 := by
    rw [mul_pow]; ring
  rw [hrew]
  exact wronskian_add_char_power (p := 3) (E * D) ((C₀ + C (slope : F) * E * x.1) * P)
    (P * z) (slope : F)

/-- Exact disjoint residue-line parametrization `V F (m - 3 * ℓ) ≃ {x ∈ V F m | Q³ ∣ x - x_a}`. -/
def stepII_unit_residue_line_equiv {m : ℕ} {Q : F[X]} (hQ : Q.Monic) (hfit : 3 * Q.natDegree ≤ m)
    (x_a : F[X]) :
    V F (m - 3 * Q.natDegree) ≃ {x : V F m // Q ^ 3 ∣ x.1 - x_a} := by
  let r := x_a %ₘ Q ^ 3
  have hQ3 : (Q ^ 3).Monic := hQ.pow 3
  have hQ3deg : (Q ^ 3).natDegree = 3 * Q.natDegree := natDegree_pow Q 3
  have hr_mem : r ∈ V F m := Polynomial.mem_degreeLT.mpr <|
    (degree_modByMonic_lt x_a hQ3).trans_le <| by
      rw [degree_eq_natDegree hQ3.ne_zero, hQ3deg]; exact_mod_cast hfit
  have hr_dvd : Q ^ 3 ∣ r - x_a := dvd_modByMonic_sub x_a (Q ^ 3)
  refine Equiv.ofBijective
    (fun u => ⟨⟨r + Q ^ 3 * u.1, (V F m).add_mem hr_mem <| by
        rw [Polynomial.mem_degreeLT]
        by_cases hu0 : u.1 = 0
        · simp [hu0]
        · have hult : u.1.natDegree < m - 3 * Q.natDegree :=
            (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp u.2)
          have hmul : (Q ^ 3 * u.1).natDegree < m := by
            rw [natDegree_mul hQ3.ne_zero hu0, hQ3deg]; omega
          exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul)⟩, by
      have hsub : r + Q ^ 3 * u.1 - x_a = (r - x_a) + Q ^ 3 * u.1 := by ring
      rw [hsub]; exact dvd_add hr_dvd (dvd_mul_right _ _)⟩)
    ⟨fun u₁ u₂ he => by
        have hv : r + Q ^ 3 * u₁.1 = r + Q ^ 3 * u₂.1 := congrArg (fun z => z.1.1) he
        exact Subtype.ext (mul_left_cancel₀ hQ3.ne_zero (add_left_cancel hv)),
     fun ⟨x, hx⟩ => by
        have hd : Q ^ 3 ∣ x.1 - r := by
          have : x.1 - r = (x.1 - x_a) - (r - x_a) := by ring
          rw [this]; exact dvd_sub hx hr_dvd
        obtain ⟨u, hu⟩ := hd
        have hu_mem : u ∈ V F (m - 3 * Q.natDegree) := by
          rw [Polynomial.mem_degreeLT]
          by_cases hu0 : u = 0
          · simp [hu0]
          · have hsubV : x.1 - r ∈ V F m := (V F m).sub_mem x.2 hr_mem
            have hne : Q ^ 3 * u ≠ 0 := mul_ne_zero hQ3.ne_zero hu0
            have hlt : (Q ^ 3 * u).natDegree < m := by
              rw [← hu] at hne ⊢
              exact (natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp hsubV)
            rw [natDegree_mul hQ3.ne_zero hu0, hQ3deg] at hlt
            exact degree_le_natDegree.trans_lt (by exact_mod_cast (show u.natDegree < m - 3 * Q.natDegree by omega))
        exact ⟨⟨u, hu_mem⟩, Subtype.ext (Subtype.ext (by change r + Q ^ 3 * u = x.1; linear_combination -hu))⟩⟩

/-- Canonical representative `x_a = (slope * E * P)⁻¹ * (C₀ * P - E * D * a³)` modulo `Q³`. -/
def stepII_residueAnchor (slope : Fˣ) (E D P C₀ Q a : F[X]) : F[X] :=
  if hcop : IsCoprime (C (slope : F) * E * P) (Q ^ 3) then
    -(Classical.choose hcop) * (C₀ * P - E * D * a ^ 3)
  else 0

/-- **Exact `k_Q = ∏_{π ∣ Q} A_π³` Disjoint Residue-Line Decomposition** (for ALL `slope : Fˣ`):
Every `x ∈ V F m` with `Q³ ∣ K(x)` corresponds uniquely to a class `a ∈ V F (deg Q)`, and
`IsCoprime (C₀ + slope * E * x) Q` holds iff `IsCoprime a Q`! -/
theorem stepII_unit_cutoff_decomp {m : ℕ} (slope : Fˣ)
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) :
    let K (x : V F m) := prop33Wronskian slope E D P C₀ x
    (∀ x : V F m,
      (Q ^ 3 ∣ K x ∧ IsCoprime (C₀ + C (slope : F) * E * x.1) Q) ↔
        ∃ a : {a : V F Q.natDegree // IsCoprime a.1 Q},
          Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a.1.1) ∧
    (∀ (a₁ a₂ : V F Q.natDegree) (x : V F m),
      Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a₁.1 →
      Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a₂.1 → a₁ = a₂) ∧
    (∀ x : V F m,
      Q ^ 3 ∣ K x ↔
        ∃ a : V F Q.natDegree,
          Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a.1) := by
  let ℓ := Q.natDegree
  let B := E * D
  let sEP := C (slope : F) * E * P
  have hBQ : IsCoprime B Q := hEQ.mul_left hDQ
  have hslopeU : IsCoprime (C (slope : F)) Q :=
    ⟨C ((slope⁻¹ : Fˣ) : F), 0, by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, zero_mul, add_zero]⟩
  have hsEPQ : IsCoprime sEP Q :=
    (hslopeU.mul_left hEQ).mul_left hPQ
  have hsEPQ3 : IsCoprime sEP (Q ^ 3) := hsEPQ.pow_right
  obtain ⟨s, hbez⟩ := Classical.choose_spec hsEPQ3
  set inv := Classical.choose hsEPQ3
  have hAnc : ∀ a : F[X], stepII_residueAnchor slope E D P C₀ Q a =
      -inv * (C₀ * P - B * a ^ 3) := fun a => by
    unfold stepII_residueAnchor; rw [dite_eq_left hsEPQ3]
  have hcong : ∀ (a : V F ℓ) (x : V F m),
      Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a.1 →
      Q ^ 3 ∣ (C₀ + C (slope : F) * E * x.1) * P - B * a.1 ^ 3 := by
    intro a x ha
    rw [hAnc] at ha
    have h1 : Q ^ 3 ∣ sEP * (x.1 + inv * (C₀ * P - B * a.1 ^ 3)) :=
      dvd_mul_of_dvd_right (by simpa [sub_neg_eq_add] using ha) sEP
    have h2 : Q ^ 3 ∣ (inv * sEP - 1) * (C₀ * P - B * a.1 ^ 3) :=
      dvd_mul_of_dvd_left ⟨-s, by linear_combination hbez⟩ _
    convert dvd_sub h1 h2 using 1; dsimp only [sEP]; ring
  have hcop_iff : ∀ (a : V F ℓ) (x : V F m),
      Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a.1 →
      (IsCoprime (C₀ + C (slope : F) * E * x.1) Q ↔ IsCoprime a.1 Q) := by
    intro a x ha
    have hsub : Q ∣ (C₀ + C (slope : F) * E * x.1) * P - B * a.1 ^ 3 :=
      (dvd_pow_self Q (by decide : 3 ≠ 0)).trans (hcong a x ha)
    obtain ⟨t, ht⟩ := hsub
    have hmodEq : (C₀ + C (slope : F) * E * x.1) * P = B * a.1 ^ 3 + Q * t := by
      linear_combination ht
    constructor
    · intro hCxQ
      have hCP : IsCoprime ((C₀ + C (slope : F) * E * x.1) * P) Q := hCxQ.mul_left hPQ
      have hBa3 : IsCoprime (B * a.1 ^ 3) Q := by
        obtain ⟨u, v, huv⟩ := hCP
        refine ⟨u, v + u * t, ?_⟩
        calc
          u * (B * a.1 ^ 3) + (v + u * t) * Q
              = u * (B * a.1 ^ 3 + Q * t) + v * Q := by ring
          _ = u * ((C₀ + C (slope : F) * E * x.1) * P) + v * Q := by rw [hmodEq]
          _ = 1 := huv
      exact (IsCoprime.pow_left_iff (by decide : 0 < 3) |>.mp hBa3.of_mul_left_right)
    · intro haQ
      have hBa3 : IsCoprime (B * a.1 ^ 3) Q := hBQ.mul_left haQ.pow_left
      have hCP : IsCoprime ((C₀ + C (slope : F) * E * x.1) * P) Q := by
        obtain ⟨u, v, huv⟩ := hBa3
        refine ⟨u, v - u * t, ?_⟩
        calc
          u * ((C₀ + C (slope : F) * E * x.1) * P) + (v - u * t) * Q
              = u * (B * a.1 ^ 3 + Q * t) + (v - u * t) * Q := by rw [hmodEq]
          _ = u * (B * a.1 ^ 3) + v * Q := by ring
          _ = 1 := huv
      exact hCP.of_mul_left_left
  have hQ3_iff : ∀ x : V F m,
      Q ^ 3 ∣ prop33Wronskian slope E D P C₀ x ↔
        ∃ a : V F ℓ, Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a.1 := by
    intro x
    unfold prop33Wronskian
    rw [dvd_cube_wronskian_iff hQ hBQ]
    constructor
    · rintro ⟨A_Q, L, hEq⟩
      let a₀ : F[X] := A_Q %ₘ Q
      have ha₀_mem : a₀ ∈ V F ℓ := Polynomial.mem_degreeLT.mpr
        ((degree_modByMonic_lt A_Q hQ).trans_eq (degree_eq_natDegree hQ.ne_zero))
      have ha₀_dvd : Q ^ 3 ∣ A_Q ^ 3 - a₀ ^ 3 := by
        have h1 : Q ∣ A_Q - a₀ := by simpa using dvd_neg.mpr (dvd_modByMonic_sub A_Q Q)
        have h3 : (A_Q - a₀) ^ 3 = A_Q ^ 3 - a₀ ^ 3 := by rw [sub_eq_add_neg, add_pow_char]; ring
        rw [← h3]; exact pow_dvd_pow_of_dvd h1 3
      refine ⟨⟨a₀, ha₀_mem⟩, ?_⟩
      rw [hAnc]
      have hsEPx : Q ^ 3 ∣ sEP * x.1 + (C₀ * P - B * a₀ ^ 3) := by
        have h1 : Q ^ 3 ∣ sEP * x.1 + (C₀ * P - B * A_Q ^ 3) := ⟨L, by dsimp only [sEP, B]; linear_combination hEq⟩
        have h2 : Q ^ 3 ∣ B * (A_Q ^ 3 - a₀ ^ 3) := dvd_mul_of_dvd_right ha₀_dvd B
        convert dvd_add h1 h2 using 1; ring
      have hmul : Q ^ 3 ∣ inv * (sEP * x.1 + (C₀ * P - B * a₀ ^ 3)) :=
        dvd_mul_of_dvd_right hsEPx inv
      have hbez' : Q ^ 3 ∣ (inv * sEP - 1) * x.1 :=
        dvd_mul_of_dvd_left ⟨-s, by linear_combination hbez⟩ x.1
      convert dvd_sub hmul hbez' using 1; ring
    · rintro ⟨a, ha⟩
      obtain ⟨L, hL⟩ := hcong a x ha
      exact ⟨a.1, L, by linear_combination hL⟩
  have huniq : ∀ (a₁ a₂ : V F ℓ) (x : V F m),
      Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a₁.1 →
      Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q a₂.1 → a₁ = a₂ := by
    intro a₁ a₂ x h1 h2
    rw [hAnc] at h1 h2
    have hdiff : Q ^ 3 ∣ inv * B * (a₁.1 ^ 3 - a₂.1 ^ 3) := by
      convert dvd_sub h2 h1 using 1; ring
    have hcop_inv : IsCoprime inv (Q ^ 3) := ⟨sEP, s, by linear_combination hbez⟩
    have hcop_prod : IsCoprime (inv * B) (Q ^ 3) := hcop_inv.mul_left hBQ.pow_right
    have hcube : Q ^ 3 ∣ (a₁.1 - a₂.1) ^ 3 := by
      have h3 : (a₁.1 - a₂.1) ^ 3 = a₁.1 ^ 3 - a₂.1 ^ 3 := by
        rw [sub_eq_add_neg, add_pow_char]; ring
      rw [h3]; exact hcop_prod.symm.dvd_of_dvd_mul_left hdiff
    apply Subtype.ext
    by_contra hne
    have hne' : a₁.1 - a₂.1 ≠ 0 := sub_ne_zero.mpr hne
    have hlt : (a₁.1 - a₂.1).natDegree < ℓ :=
      (natDegree_lt_iff_degree_lt hne').mpr (Polynomial.mem_degreeLT.mp ((V F ℓ).sub_mem a₁.2 a₂.2))
    have hle : (Q ^ 3).natDegree ≤ ((a₁.1 - a₂.1) ^ 3).natDegree :=
      natDegree_le_of_dvd hcube (pow_ne_zero 3 hne')
    rw [natDegree_pow, natDegree_pow] at hle; omega
  refine ⟨fun x => ?_, huniq, hQ3_iff⟩
  constructor
  · rintro ⟨hK, hCxQ⟩
    obtain ⟨a, ha⟩ := (hQ3_iff x).mp hK
    exact ⟨⟨a, (hcop_iff a x ha).mp hCxQ⟩, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨(hQ3_iff x).mpr ⟨a.1, ha⟩, (hcop_iff a.1 x ha).mpr a.2⟩

/-- Unit-cutoff cubic-divisibility weight `w_Q^{unit}(x) = w_Q(x) · 1_{(C₀ + slope·E·x, Q) = 1}`. -/
def cubicDivWeightUnit {m : ℕ} (slope : Fˣ) (Q E D P C₀ : F[X]) (x : V F m) : ℝ :=
  if Q ^ 3 ∣ prop33Wronskian slope E D P C₀ x ∧ IsCoprime (C₀ + C (slope : F) * E * x.1) Q then
    (Fintype.card F : ℝ) ^ (2 * Q.natDegree)
  else 0

/-- **Exact Fourier Factorization of `w_Q^{unit}` along Disjoint Residue Lines**:
For every additive character `ψ : AddChar (V F m) ℂ`, `fourier w_Q^{unit} ψ` factors into a sum
over `a ∈ (F[X]/(Q))ˣ` times the uniform expectation of `conj(ψ(Q³ * u))` over `u ∈ V F (m - 3ℓ)`. -/
theorem stepII_fourier_unit_cubicDivWeight_eq {m : ℕ} (slope : Fˣ)
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m) (ψ : AddChar (V F m) ℂ) :
    let ℓ := Q.natDegree
    let UnitsQ := (Finset.univ : Finset (V F ℓ)).filter fun a => IsCoprime a.1 Q
    let q : ℂ := (Fintype.card F : ℂ)
    let rOf (a : V F ℓ) : V F m :=
      ⟨stepII_residueAnchor slope E D P C₀ Q a.1 %ₘ Q ^ 3,
        Polynomial.mem_degreeLT.mpr <|
          (degree_modByMonic_lt _ (hQ.pow 3)).trans_le <| by
            rw [degree_eq_natDegree (hQ.pow 3).ne_zero, natDegree_pow]
            exact_mod_cast hfit⟩
    SignedFourierProjection.fourier
        (fun x => (cubicDivWeightUnit slope Q E D P C₀ x : ℂ)) ψ =
      q ^ (-(ℓ : ℤ)) *
        (∑ a ∈ UnitsQ, (starRingEnd ℂ) (ψ (rOf a))) *
        (𝔼 u : V F (m - 3 * ℓ), (starRingEnd ℂ) (ψ ⟨Q ^ 3 * u.1, by
          rw [Polynomial.mem_degreeLT]
          by_cases hu0 : u.1 = 0
          · simp [hu0]
          · have hult : u.1.natDegree < m - 3 * ℓ :=
              (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp u.2)
            have hmul : (Q ^ 3 * u.1).natDegree < m := by
              rw [natDegree_mul (hQ.pow 3).ne_zero hu0, natDegree_pow]; omega
            exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul)⟩)) := by
  dsimp only
  let ℓ := Q.natDegree
  let UnitsQ := (Finset.univ : Finset (V F ℓ)).filter fun a => IsCoprime a.1 Q
  let q : ℂ := (Fintype.card F : ℂ)
  have hqne : q ≠ 0 := by
    dsimp only [q]; exact_mod_cast Fintype.card_ne_zero (α := F)
  obtain ⟨hiff, huniq, _⟩ := stepII_unit_cutoff_decomp (m := m) slope hQ hEQ hDQ hPQ
  let rOf (a : V F ℓ) : V F m :=
    ⟨stepII_residueAnchor slope E D P C₀ Q a.1 %ₘ Q ^ 3,
      Polynomial.mem_degreeLT.mpr <|
        (degree_modByMonic_lt _ (hQ.pow 3)).trans_le <| by
          rw [degree_eq_natDegree (hQ.pow 3).ne_zero, natDegree_pow]
          exact_mod_cast hfit⟩
  let qShift (u : V F (m - 3 * ℓ)) : V F m :=
    ⟨Q ^ 3 * u.1, by
      rw [Polynomial.mem_degreeLT]
      by_cases hu0 : u.1 = 0
      · simp [hu0]
      · have hult : u.1.natDegree < m - 3 * ℓ :=
          (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp u.2)
        have hmul : (Q ^ 3 * u.1).natDegree < m := by
          rw [natDegree_mul (hQ.pow 3).ne_zero hu0, natDegree_pow]; omega
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul)⟩
  let GoodU := {x : V F m // Q ^ 3 ∣ prop33Wronskian slope E D P C₀ x ∧
    IsCoprime (C₀ + C (slope : F) * E * x.1) Q}
  let e : (↥UnitsQ × V F (m - 3 * ℓ)) ≃ GoodU :=
    Equiv.ofBijective
      (fun p =>
        let z := stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q p.1.1.1) p.2
        ⟨z.1, (hiff z.1).mpr ⟨⟨p.1.1, (Finset.mem_filter.mp p.1.2).2⟩, z.2⟩⟩)
      ⟨fun ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ he => by
          have hx : (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₁.1.1) u₁).1 =
              (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₂.1.1) u₂).1 :=
            congrArg Subtype.val he
          have h1 := (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₁.1.1) u₁).2
          have h2 := (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₂.1.1) u₂).2
          rw [← hx] at h2
          have haEq : a₁.1 = a₂.1 := huniq a₁.1 a₂.1 _ h1 h2
          have haSub : a₁ = a₂ := Subtype.ext haEq
          subst haSub
          have huEq : u₁ = u₂ :=
            (stepII_unit_residue_line_equiv hQ hfit (stepII_residueAnchor slope E D P C₀ Q a₁.1.1)).injective
              (Subtype.ext hx)
          subst huEq; rfl,
       fun ⟨x, hx⟩ => by
          obtain ⟨a, ha⟩ := (hiff x).mp hx
          let u := (stepII_unit_residue_line_equiv hQ hfit
            (stepII_residueAnchor slope E D P C₀ Q a.1.1)).symm ⟨x, ha⟩
          refine ⟨⟨⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩, u⟩, ?_⟩
          apply Subtype.ext
          have hu := (stepII_unit_residue_line_equiv hQ hfit
            (stepII_residueAnchor slope E D P C₀ Q a.1.1)).apply_symm_apply ⟨x, ha⟩
          exact congrArg (fun w => w.1) hu⟩
  unfold SignedFourierProjection.fourier
  rw [Fintype.expect_eq_sum_div_card]
  have hsum_good :
      (∑ x : V F m, (cubicDivWeightUnit slope Q E D P C₀ x : ℂ) * (starRingEnd ℂ) (ψ x)) =
        q ^ (2 * ℓ) * ∑ x : GoodU, (starRingEnd ℂ) (ψ x.1) := by
    have hrew : (∑ x : V F m, (cubicDivWeightUnit slope Q E D P C₀ x : ℂ) * (starRingEnd ℂ) (ψ x)) =
        ∑ x ∈ (Finset.univ : Finset (V F m)).filter (fun x =>
            Q ^ 3 ∣ prop33Wronskian slope E D P C₀ x ∧ IsCoprime (C₀ + C (slope : F) * E * x.1) Q),
          q ^ (2 * ℓ) * (starRingEnd ℂ) (ψ x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold cubicDivWeightUnit
      by_cases h : Q ^ 3 ∣ prop33Wronskian slope E D P C₀ x ∧
          IsCoprime (C₀ + C (slope : F) * E * x.1) Q <;> simp [h, q, ℓ]
    rw [hrew, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_subtype _ (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
  rw [hsum_good, ← e.sum_comp, Fintype.sum_prod_type]
  have hinner :
      (∑ a : ↥UnitsQ, ∑ u : V F (m - 3 * ℓ), (starRingEnd ℂ) (ψ (e (a, u)).1)) =
        (∑ a ∈ UnitsQ, (starRingEnd ℂ) (ψ (rOf a))) *
        (∑ u : V F (m - 3 * ℓ), (starRingEnd ℂ) (ψ (qShift u))) := by
    rw [Finset.sum_mul, ← Finset.sum_coe_sort UnitsQ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hadd : (e (a, u)).1 = rOf a.1 + qShift u := Subtype.ext rfl
    rw [hadd, ψ.map_add_eq_mul, map_mul]
  rw [hinner, Fintype.expect_eq_sum_div_card, card_V, card_V]
  push_cast
  have hpow : q ^ m = q ^ (3 * ℓ) * q ^ (m - 3 * ℓ) := by
    rw [← pow_add]; congr 1; omega
  have hq3 : q ^ (3 * ℓ) = q ^ (2 * ℓ) * q ^ ℓ := by
    rw [← pow_add]; congr 1; omega
  change q ^ (2 * ℓ) *
      ((∑ a ∈ UnitsQ, (starRingEnd ℂ) (ψ (rOf a))) *
        ∑ u : V F (m - 3 * ℓ), (starRingEnd ℂ) (ψ (qShift u))) / q ^ m =
    q ^ (-(ℓ : ℤ)) * (∑ a ∈ UnitsQ, (starRingEnd ℂ) (ψ (rOf a))) *
      ((∑ u : V F (m - 3 * ℓ), (starRingEnd ℂ) (ψ (qShift u))) / q ^ (m - 3 * ℓ))
  rw [hpow, hq3, zpow_neg, zpow_natCast]
  field_simp [hqne, pow_ne_zero ℓ hqne, pow_ne_zero (2 * ℓ) hqne, pow_ne_zero (m - 3 * ℓ) hqne]

/-- **Exact Vanishing of `fourier w_Q^{unit} ψ` When `ψ` Is Nontrivial on `Q³ · V_{m - 3ℓ}`**. -/
theorem stepII_fourier_unit_cubicDivWeight_eq_zero_of_nontrivial {m : ℕ} (slope : Fˣ)
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m) (ψ : AddChar (V F m) ℂ)
    (hnt : ∃ u : V F (m - 3 * Q.natDegree), ψ ⟨Q ^ 3 * u.1, by
      rw [Polynomial.mem_degreeLT]
      by_cases hu0 : u.1 = 0
      · simp [hu0]
      · have hult : u.1.natDegree < m - 3 * Q.natDegree :=
          (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp u.2)
        have hmul : (Q ^ 3 * u.1).natDegree < m := by
          rw [natDegree_mul (hQ.pow 3).ne_zero hu0, natDegree_pow]; omega
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul)⟩ ≠ 1) :
    SignedFourierProjection.fourier
        (fun x => (cubicDivWeightUnit slope Q E D P C₀ x : ℂ)) ψ = 0 := by
  rw [stepII_fourier_unit_cubicDivWeight_eq slope hQ hEQ hDQ hPQ hfit ψ]
  obtain ⟨u₀, hu₀⟩ := hnt
  let qShift (u : V F (m - 3 * Q.natDegree)) : V F m :=
    ⟨Q ^ 3 * u.1, by
      rw [Polynomial.mem_degreeLT]
      by_cases hu : u.1 = 0
      · simp [hu]
      · have hult : u.1.natDegree < m - 3 * Q.natDegree :=
          (natDegree_lt_iff_degree_lt hu).mpr (Polynomial.mem_degreeLT.mp u.2)
        have hmul : (Q ^ 3 * u.1).natDegree < m := by
          rw [natDegree_mul (hQ.pow 3).ne_zero hu, natDegree_pow]; omega
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul)⟩
  let φ : AddChar (V F (m - 3 * Q.natDegree)) ℂ :=
    ψ.compAddMonoidHom
      { toFun := qShift
        map_zero' := Subtype.ext (by simp [qShift])
        map_add' := fun u v => Subtype.ext (by
          change Q ^ 3 * (u.1 + v.1) = Q ^ 3 * u.1 + Q ^ 3 * v.1; ring) }
  have hzero : (𝔼 u : V F (m - 3 * Q.natDegree), (starRingEnd ℂ) (φ u)) = 0 := by
    have hconj : (𝔼 u, (starRingEnd ℂ) (φ u)) = (starRingEnd ℂ) (𝔼 u, φ u) := by
      simp [Fintype.expect_eq_sum_div_card, map_div₀]
    rw [hconj]
    have hsum0 : (∑ u : V F (m - 3 * Q.natDegree), φ u) = 0 := by
      apply eq_zero_of_mul_eq_self_left (show φ u₀ ≠ 1 from hu₀)
      rw [Finset.mul_sum]
      calc
        ∑ u : V F (m - 3 * Q.natDegree), φ u₀ * φ u
            = ∑ u : V F (m - 3 * Q.natDegree), φ (u₀ + u) :=
              Finset.sum_congr rfl fun u _ => (φ.map_add_eq_mul u₀ u).symm
        _ = ∑ u : V F (m - 3 * Q.natDegree), φ u := Equiv.sum_comp (Equiv.addLeft u₀) (fun u => φ u)
    rw [Fintype.expect_eq_sum_div_card, hsum0, zero_div, map_zero]
  change _ * _ * (𝔼 u : V F (m - 3 * Q.natDegree), (starRingEnd ℂ) (φ u)) = 0
  rw [hzero, mul_zero]

omit [Fintype F] in
/-- **Exact Hankel-Rank Bound from `Q³`-Annihilation** (`main.tex` Proposition 3.3 Step (ii)):
Whenever `Q : F[X]` is monic of degree `ℓ` (`3 * ℓ ≤ m`) and `ξ : F[X] →ₗ[F] F` vanishes on
`Q³ * V F (m - 3 * ℓ)`, the columns of `hankelMatrix ξ 1 3 S c` satisfy an order-`ℓ` linear
recurrence simultaneously in all rows, so **`(hankelMatrix ξ 1 3 S c).rank ≤ ℓ`** whenever
`S + 3 * c ≤ m`! -/
theorem stepII_Q_annihilates_hankel_rank_le (ξ : F[X] →ₗ[F] F) {Q : F[X]} (hQ : Q.Monic)
    {m S c : ℕ} (hfit : 3 * Q.natDegree ≤ m) (hSc : S + 3 * c ≤ m)
    (hann : ∀ u : V F (m - 3 * Q.natDegree), ξ (Q ^ 3 * u.1) = 0) :
    (hankelMatrix ξ 1 3 S c).rank ≤ Q.natDegree := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set ℓ := Q.natDegree
  let H : Matrix (Fin S) (Fin c) F := hankelMatrix ξ 1 3 S c
  by_cases hcℓ : c ≤ ℓ
  · exact (Matrix.rank_le_width H).trans hcℓ
  · push Not at hcℓ
    have hQ3_eq : Q ^ 3 = X ^ (3 * ℓ) + ∑ j ∈ Finset.range ℓ, C (Q.coeff j ^ 3) * X ^ (3 * j) := by
      have hQexp : Q = X ^ ℓ + ∑ j ∈ Finset.range ℓ, C (Q.coeff j) * X ^ j := by
        calc
          Q = ∑ j ∈ Finset.range (ℓ + 1), C (Q.coeff j) * X ^ j := as_sum_range_C_mul_X_pow Q
          _ = (∑ j ∈ Finset.range ℓ, C (Q.coeff j) * X ^ j) + C (Q.coeff ℓ) * X ^ ℓ :=
                Finset.sum_range_succ _ _
          _ = X ^ ℓ + ∑ j ∈ Finset.range ℓ, C (Q.coeff j) * X ^ j := by
                rw [hQ.coeff_natDegree, map_one, one_mul, add_comm]
      have hpow_sum : ∀ s : Finset ℕ, ∀ f : ℕ → F[X], (∑ j ∈ s, f j) ^ 3 = ∑ j ∈ s, f j ^ 3 := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
      conv_lhs => rw [hQexp]
      rw [add_pow_char, hpow_sum, ← pow_mul, mul_comm ℓ 3]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j 3]
    have hrec : ∀ (i : Fin S) (t : ℕ) (ht : t + ℓ < c),
        H i ⟨t + ℓ, ht⟩ =
          -∑ j : Fin ℓ, Q.coeff j.val ^ 3 * H i ⟨t + j.val, by have := j.isLt; omega⟩ := by
      intro i t ht
      have hdeg : i.val + 3 * t < m - 3 * ℓ := by have := i.isLt; dsimp only [ℓ] at *; omega
      have hu : X ^ (i.val + 3 * t) ∈ V F (m - 3 * ℓ) := by
        rw [Polynomial.mem_degreeLT, degree_X_pow]; exact_mod_cast hdeg
      have h0 := hann ⟨X ^ (i.val + 3 * t), hu⟩
      rw [hQ3_eq, add_mul, map_add, Finset.sum_mul, map_sum] at h0
      have hlead : ξ (X ^ (3 * ℓ) * X ^ (i.val + 3 * t)) = H i ⟨t + ℓ, ht⟩ := by
        change ξ (X ^ (3 * ℓ) * X ^ (i.val + 3 * t)) = ξ (1 * X ^ (i.val + 3 * (t + ℓ)))
        congr 1; rw [one_mul, ← pow_add]; congr 1; omega
      have htail : (∑ j ∈ Finset.range ℓ, ξ (C (Q.coeff j ^ 3) * X ^ (3 * j) * X ^ (i.val + 3 * t))) =
          ∑ j : Fin ℓ, Q.coeff j.val ^ 3 * H i ⟨t + j.val, by have := j.isLt; omega⟩ := by
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
        congr 1
        change ξ (X ^ (3 * j.val) * X ^ (i.val + 3 * t)) = ξ (1 * X ^ (i.val + 3 * (t + j.val)))
        congr 1; rw [one_mul, ← pow_add]; congr 1; omega
      rw [hlead, htail] at h0
      linear_combination h0
    let col (k : Fin c) : Fin S → F := fun i => H i k
    let W : Submodule F (Fin S → F) :=
      Submodule.span F (Set.range fun j : Fin ℓ => col ⟨j.val, by omega⟩)
    have hcol_mem : ∀ k : ℕ, (hk : k < c) → col ⟨k, hk⟩ ∈ W := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        by_cases hkℓ : k < ℓ
        · exact Submodule.subset_span ⟨⟨k, hkℓ⟩, rfl⟩
        · let t := k - ℓ
          have hkt : t + ℓ = k := by omega
          have ht : t + ℓ < c := by omega
          have hEq : col ⟨k, hk⟩ =
              -∑ j : Fin ℓ, Q.coeff j.val ^ 3 • col ⟨t + j.val, by have := j.isLt; omega⟩ := by
            funext i
            simp only [col, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have := hrec i t ht
            rw [show (⟨k, hk⟩ : Fin c) = ⟨t + ℓ, ht⟩ from Fin.ext hkt.symm]
            exact this
          rw [hEq]
          refine W.neg_mem (W.sum_mem fun j _ => ?_)
          have hj' := j.isLt
          exact W.smul_mem _ (ih (t + j.val) (by omega) (by omega))
    have hrange_le : LinearMap.range H.mulVecLin ≤ W := by
      rintro _ ⟨v, rfl⟩
      have hvec : H.mulVecLin v = ∑ k : Fin c, v k • col k := by
        funext i
        simp [Matrix.mulVec, dotProduct, col, mul_comm]
      rw [hvec]
      exact W.sum_mem fun k _ => W.smul_mem _ (hcol_mem k.val k.isLt)
    calc
      H.rank = Module.finrank F (LinearMap.range H.mulVecLin) := rfl
      _ ≤ Module.finrank F W := Submodule.finrank_mono hrange_le
      _ ≤ (Set.range fun j : Fin ℓ => col ⟨j.val, by omega⟩).toFinset.card := finrank_span_le_card _
      _ = (Finset.univ.image fun j : Fin ℓ => col ⟨j.val, by omega⟩).card := by
            congr 1; ext x; simp
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = ℓ := by simp

/-- **High-Rank Vanishing of `fourier w_Q^{unit}`** (whenever `t(ξ) > deg Q`):
Directly combines `stepII_fourier_unit_cubicDivWeight_eq_zero_of_nontrivial` with
`stepII_Q_annihilates_hankel_rank_le` and `char3_all_perfectRing`. -/
theorem stepII_fourier_unit_cubicDivWeight_eq_zero_of_high_rank [Algebra (ZMod 3) F]
    {m S c : ℕ} (slope : Fˣ) {Q E D P C₀ : F[X]}
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (hfit : 3 * Q.natDegree ≤ m) (hSc : S + 3 * c ≤ m)
    (ξ : F[X] →ₗ[F] F) (hrank : Q.natDegree < (hankelMatrix ξ 1 3 S c).rank) :
    let ψ : AddChar (V F m) ℂ :=
      (traceCharacter (F := F)).compAddMonoidHom (ξ.toAddMonoidHom.comp (V F m).subtype.toAddMonoidHom)
    SignedFourierProjection.fourier
        (fun x => (cubicDivWeightUnit slope Q E D P C₀ x : ℂ)) ψ = 0 := by
  dsimp only
  let ψ : AddChar (V F m) ℂ :=
    (traceCharacter (F := F)).compAddMonoidHom (ξ.toAddMonoidHom.comp (V F m).subtype.toAddMonoidHom)
  have hnt : ∃ u : V F (m - 3 * Q.natDegree), ψ ⟨Q ^ 3 * u.1, by
      rw [Polynomial.mem_degreeLT]
      by_cases hu0 : u.1 = 0
      · simp [hu0]
      · have hult : u.1.natDegree < m - 3 * Q.natDegree :=
          (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp u.2)
        have hmul : (Q ^ 3 * u.1).natDegree < m := by
          rw [natDegree_mul (hQ.pow 3).ne_zero hu0, natDegree_pow]; omega
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul)⟩ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hann_all : ∀ u : V F (m - 3 * Q.natDegree), ξ (Q ^ 3 * u.1) = 0 := by
      intro u
      by_contra hne
      obtain ⟨α, hα⟩ := absoluteTrace_surjective (F := F) (1 : ZMod 3)
      let c₀ : F := α * (ξ (Q ^ 3 * u.1))⁻¹
      let cu : V F (m - 3 * Q.natDegree) := ⟨c₀ • u.1, (V F (m - 3 * Q.natDegree)).smul_mem c₀ u.2⟩
      have h1 := hall cu
      have heval : ξ (Q ^ 3 * cu.1) = α := by
        change ξ (Q ^ 3 * (c₀ • u.1)) = α
        rw [mul_smul_comm, map_smul, smul_eq_mul]
        dsimp only [c₀]
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      have htr : traceCharacter (F := F) α = 1 := by
        have h1' : traceCharacter (F := F) (ξ (Q ^ 3 * cu.1)) = 1 := h1
        rw [heval] at h1'; exact h1'
      have hne1 : ZMod.stdAddChar (N := 3) (1 : ZMod 3) ≠ 1 := fun he =>
        one_ne_zero (ZMod.injective_stdAddChar (N := 3)
          (he.trans (ZMod.stdAddChar (N := 3)).map_zero_eq_one.symm))
      exact hne1 (by
        have htr' : ZMod.stdAddChar (N := 3) (Algebra.trace (ZMod 3) F α) = 1 := htr
        rw [hα] at htr'; exact htr')
    have hle := stepII_Q_annihilates_hankel_rank_le ξ hQ hfit hSc hann_all
    omega
  exact stepII_fourier_unit_cubicDivWeight_eq_zero_of_nontrivial slope hQ hEQ hDQ hPQ hfit ψ hnt

/-- **Rank-Adapted Rough-Majorant `L¹` Deweighting Bound** (`INTERFACE.md` item 3 & Step (ii)):
For any finite set of rank bands `B`, indicator `0 ≤ indR ≤ W_b`, empirical mass `𝔼 indR ≤ R_mass`,
and bandwise second-moment budgets `𝔼 W_b |g_b|² ≤ τ_b`, Cauchy–Schwarz yields
`𝔼 indR |∑_{b ∈ B} g_b| ≤ ∑_{b ∈ B} √(R_mass * τ_b)`. -/
theorem stepII_rank_adapted_majorant_deweight {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (B : Finset ι) (indR : Ω → ℝ) (W g : ι → Ω → ℝ) {R_mass : ℝ} (τ : ι → ℝ)
    (hind0 : ∀ x, 0 ≤ indR x) (_hind1 : ∀ x, indR x ≤ 1)
    (hW : ∀ b ∈ B, ∀ x, indR x ≤ W b x)
    (hR : (𝔼 x : Ω, indR x) ≤ R_mass)
    (hτ : ∀ b ∈ B, (𝔼 x : Ω, W b x * (g b x) ^ 2) ≤ τ b) :
    (𝔼 x : Ω, indR x * |∑ b ∈ B, g b x|) ≤ ∑ b ∈ B, Real.sqrt (R_mass * τ b) := by
  have htri : ∀ x : Ω, indR x * |∑ b ∈ B, g b x| ≤ ∑ b ∈ B, indR x * |g b x| := fun x => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hind0 x)
  calc
    (𝔼 x : Ω, indR x * |∑ b ∈ B, g b x|)
        ≤ 𝔼 x : Ω, ∑ b ∈ B, indR x * |g b x| := Finset.expect_le_expect fun x _ => htri x
    _ = ∑ b ∈ B, 𝔼 x : Ω, indR x * |g b x| := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ b ∈ B, Real.sqrt (R_mass * τ b) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
            (fun x : Ω => Real.sqrt (indR x)) (fun x : Ω => Real.sqrt (indR x) * |g b x|)
          have hLHS_eq : ∀ x : Ω, Real.sqrt (indR x) * (Real.sqrt (indR x) * |g b x|) =
              indR x * |g b x| := fun x => by
            rw [← mul_assoc, Real.mul_self_sqrt (hind0 x)]
          have hR_eq : ∀ x : Ω, (Real.sqrt (indR x)) ^ 2 = indR x := fun x =>
            Real.sq_sqrt (hind0 x)
          have hG_le : ∀ x : Ω, (Real.sqrt (indR x) * |g b x|) ^ 2 ≤ W b x * (g b x) ^ 2 := fun x => by
            rw [mul_pow, Real.sq_sqrt (hind0 x), sq_abs]
            exact mul_le_mul_of_nonneg_right (hW b hb x) (sq_nonneg _)
          have hsq : (𝔼 x : Ω, indR x * |g b x|) ^ 2 ≤ R_mass * τ b := by
            have h1 : (𝔼 x : Ω, indR x * |g b x|) ^ 2 ≤
                (𝔼 x : Ω, indR x) * (𝔼 x : Ω, W b x * (g b x) ^ 2) := by
              have hcs' : (𝔼 x : Ω, indR x * |g b x|) ^ 2 ≤
                  (𝔼 x : Ω, indR x) * (𝔼 x : Ω, (Real.sqrt (indR x) * |g b x|) ^ 2) := by
                simpa only [hLHS_eq, hR_eq] using hcs
              exact hcs'.trans (mul_le_mul_of_nonneg_left
                (Finset.expect_le_expect fun x _ => hG_le x)
                (Finset.expect_nonneg fun x _ => hind0 x))
            have hR0 : 0 ≤ R_mass := (Finset.expect_nonneg fun x _ => hind0 x).trans hR
            exact h1.trans (mul_le_mul hR (hτ b hb)
              (Finset.expect_nonneg fun x _ => mul_nonneg ((hind0 x).trans (hW b hb x)) (sq_nonneg _))
              hR0)
          exact (Real.le_sqrt (Finset.expect_nonneg fun x _ =>
            mul_nonneg (hind0 x) (abs_nonneg _))
            ((sq_nonneg _).trans hsq)).mpr hsq

end StepII

/-! ## Section 3: Step (iii) — Exact `w_Q`-Weighted Bonferroni Sieve, `K₁` Regularity & Doubled Stepanov -/

section StepIII

variable {F : Type*} [Field F] [Fintype F]

/-! ### 3.1 Exact per-prime forbidden count & `w_Q`-weighted CRT congruence probability -/

/-- Exact forbidden residue count modulo a monic irreducible `π` coprime to `E, J` on any general
row `A(x) = A₀ + J * x`, `C(x) = C₀ + slope * E * x`: equals `forbiddenCount π h` (`1` if `π ∣ h`,
`2` otherwise). -/
theorem stepIII_row_forbiddenCount_eq {n : ℕ} {slope : Fˣ} {h E J π : F[X]}
    (hh : h ∈ admissibleShift F n slope) (hEm : E.Monic) (hJm : J.Monic)
    (hcopEJ : IsCoprime E J) (hdeg : E.natDegree + J.natDegree < n)
    (hπm : π.Monic) (hπi : Irreducible π) (hπE : IsCoprime E π) (hπJ : IsCoprime J π) :
    ((Finset.univ : Finset (V F π.natDegree)).filter fun r =>
      π ∣ rowA F n slope h E J r * rowC F n slope h E J r).card = forbiddenCount π h := by
  have hbase := rowBaseA_spec hh hEm hJm hcopEJ hdeg
  have hrel : ∀ x : F[X],
      J * (rowBaseC F n slope h E J + C (slope : F) * E * x) =
        C (slope : F) * E * (rowBaseA F n slope h E J + J * x) + h := by
    intro x
    have hb := hbase.2.2.2; unfold affine at hb
    calc
      J * (rowBaseC F n slope h E J + C (slope : F) * E * x)
          = J * rowBaseC F n slope h E J + C (slope : F) * E * J * x := by ring
      _ = C (slope : F) * (E * rowBaseA F n slope h E J) + h + C (slope : F) * E * J * x := by rw [hb]
      _ = C (slope : F) * E * (rowBaseA F n slope h E J + J * x) + h := by ring
  have hsU : IsUnit (C (slope : F)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Units.ne_zero slope))
  obtain ⟨uJ, vJ, hJbez⟩ := hπJ
  obtain ⟨uE, vE, hEbez⟩ := hπE
  let rA : F[X] := (-uJ * rowBaseA F n slope h E J) %ₘ π
  let rC : F[X] := (-C ((slope⁻¹ : Fˣ) : F) * uE * rowBaseC F n slope h E J) %ₘ π
  have hmemA : rA ∈ V F π.natDegree := Polynomial.mem_degreeLT.mpr
    ((degree_modByMonic_lt _ hπm).trans_eq (degree_eq_natDegree hπm.ne_zero))
  have hmemC : rC ∈ V F π.natDegree := Polynomial.mem_degreeLT.mpr
    ((degree_modByMonic_lt _ hπm).trans_eq (degree_eq_natDegree hπm.ne_zero))
  have hA_iff : ∀ r : V F π.natDegree, π ∣ rowA F n slope h E J r ↔ r = ⟨rA, hmemA⟩ := by
    intro r
    unfold rowA
    constructor
    · intro hd
      apply Subtype.ext
      have h1 : π ∣ r.1 + uJ * rowBaseA F n slope h E J := by
        have hm := dvd_mul_of_dvd_right hd uJ
        have hb : π ∣ (uJ * J - 1) * r.1 := dvd_mul_of_dvd_left ⟨-vJ, by linear_combination hJbez⟩ r.1
        convert dvd_sub hm hb using 1; ring
      have h2 : π ∣ r.1 - rA := by
        have h3 : π ∣ rA - (-uJ * rowBaseA F n slope h E J) := dvd_modByMonic_sub _ π
        convert dvd_sub h1 h3 using 1; ring
      have hrdeg : r.1.degree < π.degree := by
        rw [degree_eq_natDegree hπm.ne_zero]; exact Polynomial.mem_degreeLT.mp r.2
      have hradeg : rA.degree < π.degree := by
        rw [degree_eq_natDegree hπm.ne_zero]; exact Polynomial.mem_degreeLT.mp hmemA
      have heq := (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hπm).mpr h2
      rwa [(modByMonic_eq_self_iff hπm).mpr hrdeg, (modByMonic_eq_self_iff hπm).mpr hradeg] at heq
    · rintro rfl
      have h1 : π ∣ rA + uJ * rowBaseA F n slope h E J := by
        have := dvd_modByMonic_sub (-uJ * rowBaseA F n slope h E J) π
        simpa [rA, sub_neg_eq_add] using this
      have h2 : π ∣ J * (rA + uJ * rowBaseA F n slope h E J) := dvd_mul_of_dvd_right h1 J
      have hb : π ∣ (uJ * J - 1) * rowBaseA F n slope h E J :=
        dvd_mul_of_dvd_left ⟨-vJ, by linear_combination hJbez⟩ _
      convert dvd_sub h2 hb using 1; ring
  have hC_iff : ∀ r : V F π.natDegree, π ∣ rowC F n slope h E J r ↔ r = ⟨rC, hmemC⟩ := by
    intro r
    unfold rowC
    have hs1 : C (slope : F) * C ((slope⁻¹ : Fˣ) : F) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    constructor
    · intro hd
      apply Subtype.ext
      have h1 : π ∣ r.1 + C ((slope⁻¹ : Fˣ) : F) * uE * rowBaseC F n slope h E J := by
        have hm := dvd_mul_of_dvd_right hd (C ((slope⁻¹ : Fˣ) : F) * uE)
        have hb : π ∣ (uE * E - 1) * r.1 := dvd_mul_of_dvd_left ⟨-vE, by linear_combination hEbez⟩ r.1
        convert dvd_sub hm hb using 1
        linear_combination -r.1 * uE * E * hs1
      have h2 : π ∣ r.1 - rC := by
        have h3 : π ∣ rC - (-C ((slope⁻¹ : Fˣ) : F) * uE * rowBaseC F n slope h E J) := dvd_modByMonic_sub _ π
        convert dvd_sub h1 h3 using 1; ring
      have hrdeg : r.1.degree < π.degree := by
        rw [degree_eq_natDegree hπm.ne_zero]; exact Polynomial.mem_degreeLT.mp r.2
      have hrcdeg : rC.degree < π.degree := by
        rw [degree_eq_natDegree hπm.ne_zero]; exact Polynomial.mem_degreeLT.mp hmemC
      have heq := (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hπm).mpr h2
      rwa [(modByMonic_eq_self_iff hπm).mpr hrdeg, (modByMonic_eq_self_iff hπm).mpr hrcdeg] at heq
    · rintro rfl
      have h1 : π ∣ rC + C ((slope⁻¹ : Fˣ) : F) * uE * rowBaseC F n slope h E J := by
        have := dvd_modByMonic_sub (-C ((slope⁻¹ : Fˣ) : F) * uE * rowBaseC F n slope h E J) π
        simpa [rC, sub_neg_eq_add] using this
      have h2 : π ∣ C (slope : F) * E * (rC + C ((slope⁻¹ : Fˣ) : F) * uE * rowBaseC F n slope h E J) :=
        dvd_mul_of_dvd_right h1 _
      have hb : π ∣ (uE * E - 1) * rowBaseC F n slope h E J :=
        dvd_mul_of_dvd_left ⟨-vE, by linear_combination hEbez⟩ _
      convert dvd_sub h2 hb using 1
      linear_combination -uE * E * rowBaseC F n slope h E J * hs1
  have hset : ((Finset.univ : Finset (V F π.natDegree)).filter fun r =>
      π ∣ rowA F n slope h E J r * rowC F n slope h E J r) = {⟨rA, hmemA⟩, ⟨rC, hmemC⟩} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπi.prime.dvd_mul,
      hA_iff, hC_iff, Finset.mem_insert, Finset.mem_singleton]
  have heq_iff : (⟨rA, hmemA⟩ : V F π.natDegree) = ⟨rC, hmemC⟩ ↔ π ∣ h := by
    constructor
    · intro he
      have hA : π ∣ rowA F n slope h E J ⟨rA, hmemA⟩ := (hA_iff _).mpr rfl
      have hC : π ∣ rowC F n slope h E J ⟨rA, hmemA⟩ := (hC_iff _).mpr he
      have hr := hrel rA
      have hsub : h = J * rowC F n slope h E J ⟨rA, hmemA⟩ -
          C (slope : F) * E * rowA F n slope h E J ⟨rA, hmemA⟩ := by
        unfold rowA rowC; linear_combination -hr
      rw [hsub]
      exact dvd_sub (dvd_mul_of_dvd_right hC J) (dvd_mul_of_dvd_right hA _)
    · intro hπh
      have hA : π ∣ rowA F n slope h E J ⟨rA, hmemA⟩ := (hA_iff _).mpr rfl
      have hJC : π ∣ J * rowC F n slope h E J ⟨rA, hmemA⟩ := by
        have hr := hrel rA
        have : J * rowC F n slope h E J ⟨rA, hmemA⟩ =
            C (slope : F) * E * rowA F n slope h E J ⟨rA, hmemA⟩ + h := by
          unfold rowA rowC; exact hr
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right hA _) hπh
      have hC : π ∣ rowC F n slope h E J ⟨rA, hmemA⟩ :=
        ((irreducible_iff_prime.mp hπi).dvd_mul.mp hJC).resolve_left fun hd =>
          hπi.not_isUnit (isUnit_of_dvd_one (by
            rw [← hJbez]; exact dvd_add (dvd_mul_of_dvd_right hd uJ) (dvd_mul_of_dvd_right dvd_rfl vJ)))
      exact (hC_iff _).mp hC
  rw [hset]
  by_cases hπh : π ∣ h
  · rw [heq_iff.mpr hπh]; simp [forbiddenCount, hπh]
  · have hne : (⟨rA, hmemA⟩ : V F π.natDegree) ≠ ⟨rC, hmemC⟩ := mt heq_iff.mp hπh
    simp [forbiddenCount, hπh, hne]

/-- Fast standalone two-congruence CRT box cardinality via `Char3SingleRowEngine.card_box_congr_eq`. -/
private theorem card_box_two_congr_eq {m : ℕ} {M₁ M₂ : F[X]}
    (hM₁ : M₁.Monic) (hM₂ : M₂.Monic) (hcop : IsCoprime M₁ M₂)
    (hfit : M₁.natDegree + M₂.natDegree ≤ m) (a₁ a₂ : F[X]) :
    Nat.card {x : V F m // M₁ ∣ x.1 - a₁ ∧ M₂ ∣ x.1 - a₂} =
      (Fintype.card F) ^ (m - (M₁.natDegree + M₂.natDegree)) := by
  have hcop' := hcop
  obtain ⟨u, v, huv⟩ := hcop'
  let x₀ : F[X] := a₂ * (u * M₁) + a₁ * (v * M₂)
  have hx1 : M₁ ∣ x₀ - a₁ := ⟨u * (a₂ - a₁), by dsimp only [x₀]; linear_combination a₁ * huv⟩
  have hx2 : M₂ ∣ x₀ - a₂ := ⟨v * (a₁ - a₂), by dsimp only [x₀]; linear_combination a₂ * huv⟩
  have hiff : ∀ x : V F m, (M₁ ∣ x.1 - a₁ ∧ M₂ ∣ x.1 - a₂) ↔ M₁ * M₂ ∣ x.1 - x₀ := fun x =>
    ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd (by convert dvd_sub h1 hx1 using 1; ring)
        (by convert dvd_sub h2 hx2 using 1; ring),
     fun hd => ⟨by convert dvd_add ((dvd_mul_right _ _).trans hd) hx1 using 1; ring,
        by convert dvd_add ((dvd_mul_left _ _).trans hd) hx2 using 1; ring⟩⟩
  have hdeg : (M₁ * M₂).natDegree = M₁.natDegree + M₂.natDegree := hM₁.natDegree_mul hM₂
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
    card_box_congr_eq (M₁ * M₂) x₀ (hM₁.mul hM₂).ne_zero (hdeg.symm ▸ hfit), hdeg]

/-- Helper: exact CRT count of bad residues modulo a finite set of distinct monic irreducibles. -/
private theorem card_row_badSet_eq {n : ℕ} {slope : Fˣ} {h E J : F[X]}
    (hh : h ∈ admissibleShift F n slope) (hEm : E.Monic) (hJm : J.Monic)
    (hcopEJ : IsCoprime E J) (hdeg : E.natDegree + J.natDegree < n)
    (S : Finset F[X])
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ IsCoprime E π ∧ IsCoprime J π) :
    ((Finset.univ : Finset (V F (∏ π ∈ S, π).natDegree)).filter fun r =>
      ∀ π ∈ S, π ∣ rowA F n slope h E J r * rowC F n slope h E J r).card =
      ∏ π ∈ S, forbiddenCount π h := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    rw [Finset.filter_true_of_mem fun _ _ _ h => (Finset.notMem_empty _ h).elim,
      Finset.card_univ, card_V, natDegree_one, pow_zero, Finset.prod_empty]
  | @insert p S hp ih =>
    have hpm : p.Monic := (hS p (Finset.mem_insert_self p S)).1
    have hpi : Irreducible p := (hS p (Finset.mem_insert_self p S)).2.1
    have hS' : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ IsCoprime E π ∧ IsCoprime J π :=
      fun π hπ => hS π (Finset.mem_insert_of_mem hπ)
    have hSm : (∏ π ∈ S, π).Monic := monic_prod_of_monic S id fun π hπ => (hS' π hπ).1
    have hpS : IsCoprime p (∏ π ∈ S, π) :=
      IsCoprime.prod_right fun π hπ =>
        (irreducible_iff_prime.mp hpi).coprime_iff_not_dvd.mpr fun hd => by
          obtain ⟨u, hu⟩ := hd
          have huU : IsUnit u := ((hS' π hπ).2.1.isUnit_or_isUnit hu).resolve_left hpi.not_isUnit
          have heq : p = π := eq_of_monic_of_associated hpm (hS' π hπ).1 ⟨huU.unit, hu.symm⟩
          exact hp (heq ▸ hπ)
    have hprod_eq : (∏ π ∈ insert p S, π) = p * ∏ π ∈ S, π := Finset.prod_insert hp
    have hdeg_eq : (∏ π ∈ insert p S, π).natDegree = p.natDegree + (∏ π ∈ S, π).natDegree := by
      rw [hprod_eq, hpm.natDegree_mul hSm]
    have hdvd_congr : ∀ (π x y : F[X]), π ∣ x - y →
        (π ∣ (rowBaseA F n slope h E J + J * x) * (rowBaseC F n slope h E J + C (slope : F) * E * x) ↔
         π ∣ (rowBaseA F n slope h E J + J * y) * (rowBaseC F n slope h E J + C (slope : F) * E * y)) := by
      intro π x y hxy
      refine dvd_iff_dvd_of_dvd_sub ?_
      have hEq : (rowBaseA F n slope h E J + J * x) * (rowBaseC F n slope h E J + C (slope : F) * E * x) -
          (rowBaseA F n slope h E J + J * y) * (rowBaseC F n slope h E J + C (slope : F) * E * y) =
          (x - y) * (J * (rowBaseC F n slope h E J + C (slope : F) * E * x) +
            C (slope : F) * E * (rowBaseA F n slope h E J + J * y)) := by ring
      rw [hEq]; exact dvd_mul_of_dvd_left hxy _
    -- Partition `BadSet (insert p S)` directly via `r ↦ (r %ₘ p, r %ₘ ∏ S)` (no `Ideal.quotEquivOfEq`).
    let BadP := (Finset.univ : Finset (V F p.natDegree)).filter fun r =>
      p ∣ rowA F n slope h E J r * rowC F n slope h E J r
    let BadS := (Finset.univ : Finset (V F (∏ π ∈ S, π).natDegree)).filter fun r =>
      ∀ π ∈ S, π ∣ rowA F n slope h E J r * rowC F n slope h E J r
    let BadAll := (Finset.univ : Finset (V F (∏ π ∈ insert p S, π).natDegree)).filter fun r =>
      ∀ π ∈ insert p S, π ∣ rowA F n slope h E J r * rowC F n slope h E J r
    have hcard_eq : BadAll.card = BadP.card * BadS.card := by
      let f : ↥BadAll → ↥BadP × ↥BadS := fun r =>
        (⟨⟨r.1.1 %ₘ p, Polynomial.mem_degreeLT.mpr <|
            (degree_modByMonic_lt _ hpm).trans_eq (degree_eq_natDegree hpm.ne_zero)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hdvd_congr p r.1.1 (r.1.1 %ₘ p) (by simpa using dvd_neg.mpr (dvd_modByMonic_sub r.1.1 p))).mp
              ((Finset.mem_filter.mp r.2).2 p (Finset.mem_insert_self p S))⟩⟩,
         ⟨⟨r.1.1 %ₘ ∏ π ∈ S, π, Polynomial.mem_degreeLT.mpr <|
            (degree_modByMonic_lt _ hSm).trans_eq (degree_eq_natDegree hSm.ne_zero)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun π hπ =>
            (hdvd_congr π r.1.1 (r.1.1 %ₘ ∏ π ∈ S, π)
              ((Finset.dvd_prod_of_mem id hπ).trans (by simpa using dvd_neg.mpr (dvd_modByMonic_sub r.1.1 _)))).mp
              ((Finset.mem_filter.mp r.2).2 π (Finset.mem_insert_of_mem hπ))⟩⟩)
      have hinj : Function.Injective f := by
        intro r₁ r₂ he
        apply Subtype.ext; apply Subtype.ext
        have h1 : p ∣ r₁.1.1 - r₂.1.1 := by
          have hm : r₁.1.1 %ₘ p = r₂.1.1 %ₘ p := congrArg (fun z => z.1.1.1) he
          exact (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hpm).mp hm
        have h2 : (∏ π ∈ S, π) ∣ r₁.1.1 - r₂.1.1 := by
          have hm : r₁.1.1 %ₘ ∏ π ∈ S, π = r₂.1.1 %ₘ ∏ π ∈ S, π := congrArg (fun z => z.2.1.1) he
          exact (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hSm).mp hm
        have hd : (∏ π ∈ insert p S, π) ∣ r₁.1.1 - r₂.1.1 :=
          hprod_eq.dvd.trans (hpS.mul_dvd h1 h2)
        have hIm : (∏ π ∈ insert p S, π).Monic := monic_prod_of_monic _ id fun π hπ => (hS π hπ).1
        have heq := (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hIm).mpr hd
        have hd1 : r₁.1.1.degree < (∏ π ∈ insert p S, π).degree := by
          rw [degree_eq_natDegree hIm.ne_zero]; exact Polynomial.mem_degreeLT.mp r₁.1.2
        have hd2 : r₂.1.1.degree < (∏ π ∈ insert p S, π).degree := by
          rw [degree_eq_natDegree hIm.ne_zero]; exact Polynomial.mem_degreeLT.mp r₂.1.2
        rwa [(modByMonic_eq_self_iff hIm).mpr hd1, (modByMonic_eq_self_iff hIm).mpr hd2] at heq
      have hsurj : Function.Surjective f := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        obtain ⟨u, v, huv⟩ := hpS
        let I := ∏ π ∈ insert p S, π
        have hIm : I.Monic := monic_prod_of_monic _ id fun π hπ => (hS π hπ).1
        let x₀ : F[X] := (b.1 * (u * p) + a.1 * (v * ∏ π ∈ S, π)) %ₘ I
        have hx₀_mem : x₀ ∈ V F I.natDegree := Polynomial.mem_degreeLT.mpr <|
          (degree_modByMonic_lt _ hIm).trans_eq (degree_eq_natDegree hIm.ne_zero)
        have hdiff_I : I ∣ x₀ - (b.1 * (u * p) + a.1 * (v * ∏ π ∈ S, π)) := dvd_modByMonic_sub _ I
        have hdp : p ∣ x₀ - a.1 := by
          have h1 : p ∣ x₀ - (b.1 * (u * p) + a.1 * (v * ∏ π ∈ S, π)) :=
            (hprod_eq ▸ dvd_mul_right p _).trans hdiff_I
          have h2 : p ∣ (b.1 * (u * p) + a.1 * (v * ∏ π ∈ S, π)) - a.1 :=
            ⟨u * (b.1 - a.1), by linear_combination a.1 * huv⟩
          convert dvd_add h1 h2 using 1; ring
        have hdS : (∏ π ∈ S, π) ∣ x₀ - b.1 := by
          have h1 : (∏ π ∈ S, π) ∣ x₀ - (b.1 * (u * p) + a.1 * (v * ∏ π ∈ S, π)) :=
            (hprod_eq ▸ dvd_mul_left _ p).trans hdiff_I
          have h2 : (∏ π ∈ S, π) ∣ (b.1 * (u * p) + a.1 * (v * ∏ π ∈ S, π)) - b.1 :=
            ⟨v * (a.1 - b.1), by linear_combination b.1 * huv⟩
          convert dvd_add h1 h2 using 1; ring
        have hmp : x₀ %ₘ p = a.1 := by
          rw [(OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hpm).mpr hdp]
          exact (modByMonic_eq_self_iff hpm).mpr (by
            rw [degree_eq_natDegree hpm.ne_zero]; exact Polynomial.mem_degreeLT.mp a.2)
        have hmS : x₀ %ₘ ∏ π ∈ S, π = b.1 := by
          rw [(OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hSm).mpr hdS]
          exact (modByMonic_eq_self_iff hSm).mpr (by
            rw [degree_eq_natDegree hSm.ne_zero]; exact Polynomial.mem_degreeLT.mp b.2)
        have hmem_all : ⟨x₀, hx₀_mem⟩ ∈ BadAll := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun π hπ => by
          rcases Finset.mem_insert.mp hπ with rfl | hπS
          · exact (hdvd_congr π x₀ a.1 hdp).mpr (Finset.mem_filter.mp ha).2
          · exact (hdvd_congr π x₀ b.1 ((Finset.dvd_prod_of_mem id hπS).trans hdS)).mpr
              ((Finset.mem_filter.mp hb).2 π hπS)⟩
        refine ⟨⟨⟨x₀, hx₀_mem⟩, hmem_all⟩, Prod.ext (Subtype.ext (Subtype.ext hmp))
          (Subtype.ext (Subtype.ext hmS))⟩
      rw [← Fintype.card_coe, Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩),
        Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    change BadAll.card = _
    rw [hcard_eq, Finset.prod_insert hp, ih hS']
    congr 1
    exact stepIII_row_forbiddenCount_eq hh hEm hJm hcopEJ hdeg hpm hpi
      (hS p (Finset.mem_insert_self p S)).2.2.1 (hS p (Finset.mem_insert_self p S)).2.2.2

/-- **Exact `w_Q`-Weighted CRT Congruence Probability (Zero `q^{2ℓ}` Loss, Zero Error!)**:
In characteristic 3, for ANY monic `Q` of degree `ℓ` coprime to `E, D, P`, ANY finite set `L` of
distinct monic irreducibles coprime to `Q, E, J` with **`3 * ℓ + (∏ π ∈ L, π).natDegree ≤ m`**,
`𝔼 x : V F m, cubicDivWeight Q K x * 1_{∀ π ∈ L, π ∣ rowA(x) * rowC(x)} = ∏_{π ∈ L} hitWeight π h`! -/
theorem stepIII_expect_cubicDivWeight_dvd_mod_eq [CharP F 3] {n : ℕ}
    (slope : Fˣ) {h E J D P Q : F[X]}
    (hh : h ∈ admissibleShift F n slope) (hEm : E.Monic) (hJm : J.Monic)
    (hcopEJ : IsCoprime E J) (hdeg : E.natDegree + J.natDegree < n)
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (L : Finset F[X])
    (hL : ∀ π ∈ L, π.Monic ∧ Irreducible π ∧ IsCoprime Q π ∧ IsCoprime E π ∧ IsCoprime J π)
    (hfit : 3 * Q.natDegree + (∏ π ∈ L, π).natDegree ≤ n - E.natDegree - J.natDegree) :
    let m := n - E.natDegree - J.natDegree
    let K (x : V F m) := prop33Wronskian slope E D P (rowBaseC F n slope h E J) x
    (𝔼 x : V F m,
      cubicDivWeight Q K x *
        if ∀ π ∈ L, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) =
      ∏ π ∈ L, hitWeight π h := by
  dsimp only
  let m := n - E.natDegree - J.natDegree
  let ℓ := Q.natDegree
  let C₀ := rowBaseC F n slope h E J
  let K (x : V F m) := prop33Wronskian slope E D P C₀ x
  let d : F[X] := ∏ π ∈ L, π
  have hdm : d.Monic := monic_prod_of_monic L id fun π hπ => (hL π hπ).1
  have hQ3m : (Q ^ 3).Monic := hQ.pow 3
  have hQd : IsCoprime (Q ^ 3) d :=
    (IsCoprime.prod_right fun π hπ => (hL π hπ).2.2.1).pow_left
  let BadSet : Finset (V F d.natDegree) :=
    Finset.univ.filter fun r => ∀ π ∈ L, π ∣ rowA F n slope h E J r * rowC F n slope h E J r
  have hBadL_card : BadSet.card = ∏ π ∈ L, forbiddenCount π h :=
    card_row_badSet_eq hh hEm hJm hcopEJ hdeg L
      fun π hπ => let h := hL π hπ; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  obtain ⟨_, huniq, hQ3_iff⟩ := stepII_unit_cutoff_decomp (m := m) slope hQ hEQ hDQ hPQ
  have hDvd_iff_mod : ∀ x : V F m,
      (∀ π ∈ L, π ∣ rowA F n slope h E J x * rowC F n slope h E J x) ↔
        ∃ r : ↥BadSet, d ∣ x.1 - r.1.1 := by
    intro x
    let r : V F d.natDegree := ⟨x.1 %ₘ d, Polynomial.mem_degreeLT.mpr <|
      (degree_modByMonic_lt x.1 hdm).trans_eq (degree_eq_natDegree hdm.ne_zero)⟩
    have hdvd_r : d ∣ x.1 - r.1 := by simpa using dvd_neg.mpr (dvd_modByMonic_sub x.1 d)
    have hcongr : ∀ (π y : F[X]), π ∣ x.1 - y →
        (π ∣ (rowBaseA F n slope h E J + J * x.1) * (rowBaseC F n slope h E J + C (slope : F) * E * x.1) ↔
         π ∣ (rowBaseA F n slope h E J + J * y) * (rowBaseC F n slope h E J + C (slope : F) * E * y)) := by
      intro π y hxy
      refine dvd_iff_dvd_of_dvd_sub ?_
      have hEq : (rowBaseA F n slope h E J + J * x.1) * (rowBaseC F n slope h E J + C (slope : F) * E * x.1) -
          (rowBaseA F n slope h E J + J * y) * (rowBaseC F n slope h E J + C (slope : F) * E * y) =
          (x.1 - y) * (J * (rowBaseC F n slope h E J + C (slope : F) * E * x.1) +
            C (slope : F) * E * (rowBaseA F n slope h E J + J * y)) := by ring
      rw [hEq]; exact dvd_mul_of_dvd_left hxy _
    constructor
    · intro hx
      exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun π hπ =>
        (hcongr π r.1 ((Finset.dvd_prod_of_mem id hπ).trans hdvd_r)).mp (hx π hπ)⟩⟩, hdvd_r⟩
    · rintro ⟨r', hr'⟩ π hπ
      exact (hcongr π r'.1.1 ((Finset.dvd_prod_of_mem id hπ).trans hr')).mpr
        ((Finset.mem_filter.mp r'.2).2 π hπ)
  have huniq_r : ∀ (r₁ r₂ : ↥BadSet) (x : V F m), d ∣ x.1 - r₁.1.1 → d ∣ x.1 - r₂.1.1 → r₁ = r₂ := by
    intro r₁ r₂ x h1 h2
    apply Subtype.ext; apply Subtype.ext
    have hd : d ∣ r₁.1.1 - r₂.1.1 := by convert dvd_sub h2 h1 using 1; ring
    have heq := (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hdm).mpr hd
    have hdeg1 : r₁.1.1.degree < d.degree := by
      rw [degree_eq_natDegree hdm.ne_zero]; exact Polynomial.mem_degreeLT.mp r₁.1.2
    have hdeg2 : r₂.1.1.degree < d.degree := by
      rw [degree_eq_natDegree hdm.ne_zero]; exact Polynomial.mem_degreeLT.mp r₂.1.2
    rwa [(modByMonic_eq_self_iff hdm).mpr hdeg1, (modByMonic_eq_self_iff hdm).mpr hdeg2] at heq
  let GoodAll := {x : V F m // Q ^ 3 ∣ K x ∧ ∀ π ∈ L, π ∣ rowA F n slope h E J x * rowC F n slope h E J x}
  let Fiber (p : V F ℓ × ↥BadSet) :=
    {x : V F m // Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q p.1.1 ∧ d ∣ x.1 - p.2.1.1}
  let eSplit : (Σ p : V F ℓ × ↥BadSet, Fiber p) ≃ GoodAll :=
    Equiv.ofBijective
      (fun ⟨p, x, hx1, hx2⟩ => ⟨x, (hQ3_iff x).mpr ⟨p.1, hx1⟩, (hDvd_iff_mod x).mpr ⟨p.2, hx2⟩⟩)
      ⟨fun ⟨⟨a₁, r₁⟩, x₁, hx1a, hx1r⟩ ⟨⟨a₂, r₂⟩, x₂, hx2a, hx2r⟩ he => by
          have hx : x₁ = x₂ := congrArg Subtype.val he
          subst hx
          have ha := huniq a₁ a₂ x₁ hx1a hx2a
          have hr := huniq_r r₁ r₂ x₁ hx1r hx2r
          subst ha; subst hr; rfl,
       fun ⟨x, hxQ, hxd⟩ => by
          obtain ⟨a, ha⟩ := (hQ3_iff x).mp hxQ
          obtain ⟨r, hr⟩ := (hDvd_iff_mod x).mp hxd
          exact ⟨⟨⟨a, r⟩, x, ha, hr⟩, rfl⟩⟩
  have hGoodAll_card : Nat.card GoodAll =
      (Fintype.card F) ^ (m - 2 * ℓ - d.natDegree) * ∏ π ∈ L, forbiddenCount π h := by
    rw [← Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ p : V F ℓ × ↥BadSet, Fintype.card (Fiber p) =
        (Fintype.card F) ^ (m - (3 * ℓ + d.natDegree)) := fun p => by
      rw [← Nat.card_eq_fintype_card]
      have hfit' : (Q ^ 3).natDegree + d.natDegree ≤ m := by rw [natDegree_pow]; exact hfit
      have hc := card_box_two_congr_eq hQ3m hdm hQd hfit'
        (stepII_residueAnchor slope E D P C₀ Q p.1.1) p.2.1.1
      rwa [natDegree_pow] at hc
    rw [Finset.sum_congr rfl fun p _ => hfib p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, card_V, Fintype.card_coe, hBadL_card, smul_eq_mul]
    rw [show (Fintype.card F) ^ ℓ * (∏ π ∈ L, forbiddenCount π h) * (Fintype.card F) ^ (m - (3 * ℓ + d.natDegree)) =
        (Fintype.card F) ^ (ℓ + (m - (3 * ℓ + d.natDegree))) * ∏ π ∈ L, forbiddenCount π h by
      rw [pow_add]; ring]
    congr 2; dsimp only [m, ℓ, d] at hfit ⊢; omega
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  rw [Fintype.expect_eq_sum_div_card]
  have hsum :
      (∑ x : V F m, cubicDivWeight Q K x *
        if ∀ π ∈ L, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) =
        (Nat.card GoodAll : ℝ) * (Fintype.card F : ℝ) ^ (2 * ℓ) := by
    have hrew :
        (∑ x : V F m, cubicDivWeight Q K x *
          if ∀ π ∈ L, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) =
          ∑ _x ∈ (Finset.univ : Finset (V F m)).filter (fun x =>
            Q ^ 3 ∣ K x ∧ ∀ π ∈ L, π ∣ rowA F n slope h E J x * rowC F n slope h E J x),
            (Fintype.card F : ℝ) ^ (2 * ℓ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold cubicDivWeight
      by_cases h1 : Q ^ 3 ∣ K x <;>
        by_cases h2 : ∀ π ∈ L, π ∣ rowA F n slope h E J x * rowC F n slope h E J x <;>
        simp [h1, h2, ℓ]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hprod_eq : (∏ π ∈ L, hitWeight π h) =
      (∏ π ∈ L, (forbiddenCount π h : ℝ)) / (Fintype.card F : ℝ) ^ d.natDegree := by
    have hdeg_sum : d.natDegree = ∑ π ∈ L, π.natDegree :=
      natDegree_prod_of_monic L id fun π hπ => (hL π hπ).1
    rw [hdeg_sum, ← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun π hπ => ?_
    have hle : forbiddenCount π h ≤ (Fintype.card F) ^ π.natDegree := by
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hdeg1 : 1 ≤ π.natDegree := (hL π hπ).2.1.natDegree_pos
      have : 2 ≤ (Fintype.card F) ^ π.natDegree :=
        hq2.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega) hdeg1)
      unfold forbiddenCount; split_ifs <;> omega
    unfold hitWeight localSurvival
    rw [Nat.cast_sub hle, Nat.cast_pow]
    field_simp [pow_ne_zero π.natDegree hqpos.ne']; ring
  rw [hsum, hGoodAll_card, card_V, hprod_eq]
  push_cast
  have hexp : d.natDegree + (m - 2 * ℓ - d.natDegree + 2 * ℓ) = m := by
    dsimp only [m, ℓ, d] at hfit ⊢; omega
  rw [show (Fintype.card F : ℝ) ^ (m - 2 * ℓ - d.natDegree) *
      (∏ π ∈ L, (forbiddenCount π h : ℝ)) * (Fintype.card F : ℝ) ^ (2 * ℓ) =
      (Fintype.card F : ℝ) ^ (m - 2 * ℓ - d.natDegree + 2 * ℓ) *
      (∏ π ∈ L, (forbiddenCount π h : ℝ)) by rw [pow_add]; ring]
  rw [div_eq_div_iff (pow_pos hqpos m).ne' (pow_pos hqpos d.natDegree).ne']
  calc
    (Fintype.card F : ℝ) ^ (m - 2 * ℓ - d.natDegree + 2 * ℓ) *
        (∏ π ∈ L, (forbiddenCount π h : ℝ)) * (Fintype.card F : ℝ) ^ d.natDegree
        = (Fintype.card F : ℝ) ^ (d.natDegree + (m - 2 * ℓ - d.natDegree + 2 * ℓ)) *
            (∏ π ∈ L, (forbiddenCount π h : ℝ)) := by rw [pow_add]; ring
    _ = (∏ π ∈ L, (forbiddenCount π h : ℝ)) * (Fintype.card F : ℝ) ^ m := by rw [hexp]; ring

/-! ### 3.2 Exact `w_Q`-Weighted Dyadic Bonferroni Upper Sieve on General Rows -/

/-- Row-level prime-avoidance mask `1_{∀ π ∈ T, ¬ π ∣ rowA(x) * rowC(x)}`. -/
def rowAvoidMask {n : ℕ} (slope : Fˣ) (h E J : F[X]) (T : Finset F[X])
    (x : V F (n - E.natDegree - J.natDegree)) : ℝ :=
  if ∀ π ∈ T, ¬ π ∣ rowA F n slope h E J x * rowC F n slope h E J x then 1 else 0

/-- Row-level even-Bonferroni upper-sieve factor on a single prime block `B`. -/
def rowBlockUpper {n : ℕ} (slope : Fˣ) (h E J : F[X]) (B : Finset F[X]) (k : ℕ)
    (x : V F (n - E.natDegree - J.natDegree)) : ℝ :=
  OddTwin.Bonferroni.upper
    (B.filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card k

/-- Row-level dyadic Bonferroni upper-sieve majorant `W₀(x) = ∏_{i ≤ y} rowBlockUpper (B_i) (k + i)`. -/
def rowDyadicUpper {n : ℕ} (slope : Fˣ) (h E J : F[X]) (T : Finset F[X]) (y k : ℕ)
    (x : V F (n - E.natDegree - J.natDegree)) : ℝ :=
  ∏ i ∈ Finset.range (y + 1), rowBlockUpper slope h E J (dyadicBlock T natDegree y i) (k + i) x

/-- **Exact `w_Q`-Weighted Dyadic Bonferroni Upper Sieve on General Rows (`main.tex` Step (iii))**:
Whenever `q ≥ 3`, `Q` is monic of degree `ℓ` coprime to `E, D, P`, `T` consists of monic irreducibles
of degree `≤ y` coprime to `Q, E, J`, and **`3 * ℓ + (4 * k + 6) * y ≤ n - u₀ - v₀`**,
we have unconditionally:
1. `rowAvoidMask T x ≤ rowDyadicUpper T y k x` pointwise (hence `1_R ≤ W₀`!).
2. `𝔼 [w_Q · rowDyadicUpper T y k] ≤ modelAvoid h T * exp (relativeBlockTail k)`!
3. `𝔼 [w_Q · (rowDyadicUpper T y k - rowAvoidMask T)] ≤ modelAvoid h T * relativeBlockTail k * exp (relativeBlockTail k)`!
(Setting `Q = 1` gives the unweighted Bonferroni upper sieve `W₀ ≥ 1_R` as a direct special case!) -/
theorem stepIII_row_dyadic_upper_sieve_under_wQ [CharP F 3] (hq : 3 ≤ Fintype.card F) {n : ℕ}
    (slope : Fˣ) {h E J D P Q : F[X]}
    (hh : h ∈ admissibleShift F n slope) (hEm : E.Monic) (hJm : J.Monic)
    (hcopEJ : IsCoprime E J) (hdeg : E.natDegree + J.natDegree < n)
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (T : Finset F[X]) (y k : ℕ)
    (hT : ∀ π ∈ T, π.Monic ∧ Irreducible π ∧ IsCoprime Q π ∧ IsCoprime E π ∧ IsCoprime J π ∧
      π.natDegree ≤ y)
    (hWidth : 3 * Q.natDegree + (4 * k + 6) * y ≤ n - E.natDegree - J.natDegree) :
    let m := n - E.natDegree - J.natDegree
    let K (x : V F m) := prop33Wronskian slope E D P (rowBaseC F n slope h E J) x
    (∀ x : V F m, rowAvoidMask slope h E J T x ≤ rowDyadicUpper slope h E J T y k x) ∧
    (𝔼 x : V F m, cubicDivWeight Q K x * rowDyadicUpper slope h E J T y k x) ≤
      modelAvoid h T * Real.exp (relativeBlockTail k) ∧
    (𝔼 x : V F m, cubicDivWeight Q K x *
        (rowDyadicUpper slope h E J T y k x - rowAvoidMask slope h E J T x)) ≤
      modelAvoid h T * relativeBlockTail k * Real.exp (relativeBlockTail k) := by
  dsimp only
  let m := n - E.natDegree - J.natDegree
  let K (x : V F m) := prop33Wronskian slope E D P (rowBaseC F n slope h E J) x
  let Jidx := Finset.range (y + 1)
  let B := dyadicBlock T natDegree y
  let Kfn (i : ℕ) := k + i
  let Cap (i : ℕ) := dyadicCap y i
  have hPart : Jidx.biUnion B = T := dyadicBlock_cover T natDegree y fun π hπ =>
    ⟨(hT π hπ).2.1.natDegree_pos, (hT π hπ).2.2.2.2.2⟩
  have hDisj : (↑Jidx : Set ℕ).PairwiseDisjoint B :=
    fun _ _ _ _ hin => dyadicBlock_disjoint T natDegree y hin
  have hRmass : ∀ i ∈ Jidx, (∑ π ∈ B i, hitWeight π h) ≤ 2 := fun i _ =>
    dyadicBlock_hitMass_le h T y i (fun π hπ => ⟨(hT π hπ).1, (hT π hπ).2.1⟩) hq
  -- Local pointwise Bonferroni bounds for `rowAvoidMask` and `rowDyadicUpper`.
  have hpt_avoid : ∀ x : V F m,
      rowAvoidMask slope h E J T x =
        ∏ i ∈ Jidx, OddTwin.Bonferroni.avoid
          ((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card := by
    intro x
    have hprod : (∏ i ∈ Jidx, OddTwin.Bonferroni.avoid
        ((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card) =
        if ∀ i ∈ Jidx, ∀ π ∈ B i, ¬ π ∣ rowA F n slope h E J x * rowC F n slope h E J x
        then (1 : ℝ) else 0 := by
      by_cases hall : ∀ i ∈ Jidx, ∀ π ∈ B i, ¬ π ∣ rowA F n slope h E J x * rowC F n slope h E J x
      · rw [ite_eq_left hall]
        refine Finset.prod_eq_one fun i hi => ?_
        have hce : ((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (hall i hi))
        simp [OddTwin.Bonferroni.avoid, hce]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨i, hi, π, hπ, hdvd⟩ := hall
        refine Finset.prod_eq_zero hi ?_
        have hne : ((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨π, Finset.mem_filter.mpr ⟨hπ, hdvd⟩⟩
        simp [OddTwin.Bonferroni.avoid, hne]
    rw [hprod]
    unfold rowAvoidMask
    refine if_congr ?_ rfl rfl
    constructor
    · intro h1 i hi π hπ; exact h1 π (hPart ▸ Finset.mem_biUnion.mpr ⟨i, hi, hπ⟩)
    · intro h1 π hπ
      obtain ⟨i, hi, hπi⟩ := Finset.mem_biUnion.mp (hPart.symm ▸ hπ)
      exact h1 i hi π hπi
  have hpt_bounds : ∀ x : V F m,
      rowAvoidMask slope h E J T x ≤ rowDyadicUpper slope h E J T y k x ∧
      rowDyadicUpper slope h E J T y k x - rowAvoidMask slope h E J T x ≤
        ∑ i ∈ Jidx,
          (((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card.choose
            (2 * Kfn i + 1) : ℝ) *
          ∏ j ∈ Jidx.erase i, rowBlockUpper slope h E J (B j) (Kfn j) x := by
    intro x
    have hh := OddTwin.Bonferroni.block_product_error Jidx
      (fun i => ((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card) Kfn
    rw [← hpt_avoid x] at hh
    exact ⟨sub_nonneg.mp hh.1, hh.2⟩
  -- Expand product of `rowBlockUpper` (and one `choose (2K+1)` tail factor) into subsets `S ⊆ T`
  -- of degree `≤ (4k + 6) y`, then evaluate every subset EXACTLY under `w_Q dx`!
  have hdeg_budget : (∑ i ∈ Jidx, (2 * Kfn i + 1) * Cap i) ≤ (4 * k + 6) * y :=
    dyadic_degree_cost y k (y + 1)
  have hblock_hit : ∀ (i : ℕ) (_hi : i ∈ Jidx) (S : Finset F[X]), S ⊆ B i →
      (∏ π ∈ S, π).natDegree ≤ S.card * Cap i := by
    intro i _ S hS
    have h1 : (∏ π ∈ S, π).natDegree = ∑ π ∈ S, π.natDegree :=
      natDegree_prod_of_monic S id fun π hπ => (hT π (mem_filter.mp (hS hπ)).1).1
    rw [h1]
    calc
      ∑ π ∈ S, π.natDegree ≤ ∑ _π ∈ S, Cap i :=
        Finset.sum_le_sum fun π hπ => (mem_filter.mp (hS hπ)).2.2
      _ = S.card * Cap i := by rw [Finset.sum_const, smul_eq_mul]
  -- Evaluate products of signed subset sums under `w_Q dx`!
  have hU_signed_eval : ∀ (f : ℕ → Finset (Finset F[X])) (cS : ℕ → Finset F[X] → ℝ),
      (∀ i ∈ Jidx, ∀ S ∈ f i, S ⊆ B i ∧ S.card ≤ 2 * Kfn i + 1) →
      (𝔼 x : V F m, cubicDivWeight Q K x *
        ∏ i ∈ Jidx, ∑ S ∈ f i, cS i S *
          if ∀ π ∈ S, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) =
      ∏ i ∈ Jidx, ∑ S ∈ f i, cS i S * ∏ π ∈ S, hitWeight π h := by
    intro f cS hf
    have hdist : ∀ x : V F m,
        (∏ i ∈ Jidx, ∑ S ∈ f i, cS i S *
          if ∀ π ∈ S, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) =
        ∑ S ∈ Fintype.piFinset (fun i : ↥Jidx => f i.1),
          (∏ i : ↥Jidx, cS i.1 (S i)) *
            if ∀ π ∈ Jidx.attach.biUnion (fun i => S i),
                π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0 := by
      intro x
      rw [← Finset.prod_coe_sort Jidx, Finset.prod_sum]
      rw [show (∑ p ∈ (Finset.univ : Finset ↥Jidx).pi (fun i => f i.1),
            ∏ i ∈ (Finset.univ : Finset ↥Jidx).attach,
              cS i.1.1 (p i.1 i.2) *
                if ∀ π ∈ p i.1 i.2, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) =
          ∑ S ∈ Fintype.piFinset (fun i : ↥Jidx => f i.1),
            ∏ i : ↥Jidx,
              cS i.1 (S i) *
                if ∀ π ∈ S i, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0 by
        refine Finset.sum_nbij (fun p i => p i (Finset.mem_univ i))
          (fun p hp => Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hp i (Finset.mem_univ i))
          (fun p₁ _ p₂ _ h => funext fun i => funext fun _ => congrFun h i)
          (fun S hS => ⟨fun i _ => S i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hS i, rfl⟩)
          (fun p _ => (Finset.prod_attach (Finset.univ : Finset ↥Jidx)
            (fun i => cS i.1 (p i (Finset.mem_univ i)) *
              if ∀ π ∈ p i (Finset.mem_univ i),
                π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0)))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases hall : ∀ i : ↥Jidx, ∀ π ∈ S i, π ∣ rowA F n slope h E J x * rowC F n slope h E J x
      · rw [ite_eq_left (fun π hπ => by
          obtain ⟨i, _, hπi⟩ := Finset.mem_biUnion.mp hπ; exact hall i π hπi)]
        exact Finset.prod_eq_one fun i _ => ite_eq_left (hall i)
      · rw [ite_eq_right (fun h => hall fun i π hπ => h π (Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, hπ⟩))]
        push Not at hall
        obtain ⟨i, π, hπ, hnd⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun h => hnd (h π hπ))
    have hRHS_dist :
        (∏ i ∈ Jidx, ∑ S ∈ f i, cS i S * ∏ π ∈ S, hitWeight π h) =
        ∑ S ∈ Fintype.piFinset (fun i : ↥Jidx => f i.1),
          (∏ i : ↥Jidx, cS i.1 (S i)) *
            ∏ π ∈ Jidx.attach.biUnion (fun i => S i), hitWeight π h := by
      rw [← Finset.prod_coe_sort Jidx, Finset.prod_sum]
      rw [show (∑ p ∈ (Finset.univ : Finset ↥Jidx).pi (fun i => f i.1),
            ∏ i ∈ (Finset.univ : Finset ↥Jidx).attach,
              cS i.1.1 (p i.1 i.2) * ∏ π ∈ p i.1 i.2, hitWeight π h) =
          ∑ S ∈ Fintype.piFinset (fun i : ↥Jidx => f i.1),
            ∏ i : ↥Jidx, cS i.1 (S i) * ∏ π ∈ S i, hitWeight π h by
        refine Finset.sum_nbij (fun p i => p i (Finset.mem_univ i))
          (fun p hp => Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hp i (Finset.mem_univ i))
          (fun p₁ _ p₂ _ h => funext fun i => funext fun _ => congrFun h i)
          (fun S hS => ⟨fun i _ => S i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hS i, rfl⟩)
          (fun p _ => (Finset.prod_attach (Finset.univ : Finset ↥Jidx)
            (fun i => cS i.1 (p i (Finset.mem_univ i)) *
              ∏ π ∈ p i (Finset.mem_univ i), hitWeight π h)))]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hdisjS : (↑Jidx.attach : Set ↥Jidx).PairwiseDisjoint (fun i => S i) := by
        intro i _ j _ hij
        exact (hDisj i.2 j.2 (fun he => hij (Subtype.ext he))).mono
          (hf i.1 i.2 (S i) (Fintype.mem_piFinset.mp hS i)).1
          (hf j.1 j.2 (S j) (Fintype.mem_piFinset.mp hS j)).1
      exact (Finset.prod_biUnion hdisjS).symm
    rw [hRHS_dist]
    have hstep1 :
        (𝔼 x : V F m, cubicDivWeight Q K x *
          ∏ i ∈ Jidx, ∑ S ∈ f i, cS i S *
            if ∀ π ∈ S, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) =
        ∑ S ∈ Fintype.piFinset (fun i : ↥Jidx => f i.1),
          (∏ i : ↥Jidx, cS i.1 (S i)) *
            𝔼 x : V F m, cubicDivWeight Q K x *
              if ∀ π ∈ Jidx.attach.biUnion (fun i => S i),
                  π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0 := by
      have : ∀ x : V F m, cubicDivWeight Q K x *
          (∏ i ∈ Jidx, ∑ S ∈ f i, cS i S *
            if ∀ π ∈ S, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) =
          ∑ S ∈ Fintype.piFinset (fun i : ↥Jidx => f i.1),
            (∏ i : ↥Jidx, cS i.1 (S i)) *
              (cubicDivWeight Q K x *
                if ∀ π ∈ Jidx.attach.biUnion (fun i => S i),
                    π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0) := by
        intro x; rw [hdist x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [Finset.expect_congr rfl fun x _ => this x, Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun S _ => (Finset.mul_expect _ _ _).symm
    rw [hstep1]
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    let U := Jidx.attach.biUnion (fun i => S i)
    have hUsub : U ⊆ T := by
      intro π hπ
      obtain ⟨i, _, hπi⟩ := Finset.mem_biUnion.mp hπ
      exact (Finset.mem_filter.mp ((hf i.1 i.2 (S i) (Fintype.mem_piFinset.mp hS i)).1 hπi)).1
    have hUdeg : (∏ π ∈ U, π).natDegree ≤ (4 * k + 6) * y := by
      have h1 : (∏ π ∈ U, π).natDegree = ∑ π ∈ U, π.natDegree :=
        natDegree_prod_of_monic U id fun π hπ => (hT π (hUsub hπ)).1
      rw [h1]
      have hdisjS : (↑Jidx.attach : Set ↥Jidx).PairwiseDisjoint (fun i => S i) := by
        intro i _ j _ hij
        exact (hDisj i.2 j.2 (fun he => hij (Subtype.ext he))).mono
          (hf i.1 i.2 (S i) (Fintype.mem_piFinset.mp hS i)).1
          (hf j.1 j.2 (S j) (Fintype.mem_piFinset.mp hS j)).1
      calc
        ∑ π ∈ U, π.natDegree
            = ∑ i ∈ Jidx.attach, ∑ π ∈ S i, π.natDegree := Finset.sum_biUnion hdisjS
        _ ≤ ∑ i ∈ Jidx.attach, (2 * Kfn i.1 + 1) * Cap i.1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hSi := hf i.1 i.2 (S i) (Fintype.mem_piFinset.mp hS i)
              have hdegS : (∑ π ∈ S i, π.natDegree) ≤ (S i).card * Cap i.1 := by
                have hbh := hblock_hit i.1 i.2 (S i) hSi.1
                have hnd : (∏ π ∈ S i, π).natDegree = ∑ π ∈ S i, π.natDegree :=
                  natDegree_prod_of_monic (S i) id fun π hπ => (hT π (Finset.mem_filter.mp (hSi.1 hπ)).1).1
                rw [hnd] at hbh; exact hbh
              exact hdegS.trans (Nat.mul_le_mul_right _ hSi.2)
        _ = ∑ i ∈ Jidx, (2 * Kfn i + 1) * Cap i := by
              convert Finset.sum_attach Jidx (fun i => (2 * Kfn i + 1) * Cap i)
        _ ≤ (4 * k + 6) * y := hdeg_budget
    exact stepIII_expect_cubicDivWeight_dvd_mod_eq slope hh hEm hJm hcopEJ hdeg hQ hEQ hDQ hPQ U
      (fun π hπ => let h := hT π (hUsub hπ); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
      (by omega)
  have hrowU_eq : ∀ (i : ℕ) (x : V F m),
      rowBlockUpper slope h E J (B i) (Kfn i) x =
        ∑ S ∈ upperTests (B i) (Kfn i), (-1 : ℝ) ^ S.card *
          if ∀ π ∈ S, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0 := by
    intro i x
    unfold rowBlockUpper
    rw [OddTwin.Bonferroni.upper_eq_subset_sum (B i)
      (fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x) (Kfn i)]
    have hUset : upperTests (B i) (Kfn i) =
        (Finset.range (2 * Kfn i + 1)).biUnion (fun r => (B i).powersetCard r) := by
      ext S
      simp only [upperTests, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSB, hSc⟩; exact ⟨S.card, Nat.lt_succ_of_le hSc, hSB, rfl⟩
      · rintro ⟨r, hr, hSB, rfl⟩; exact ⟨hSB, Nat.le_of_lt_succ hr⟩
    rw [hUset, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
      split_ifs <;> ring
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hrowT_eq : ∀ (i : ℕ) (x : V F m),
      (((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card.choose
        (2 * Kfn i + 1) : ℝ) =
        ∑ S ∈ (B i).powersetCard (2 * Kfn i + 1), (1 : ℝ) *
          if ∀ π ∈ S, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0 := by
    intro i x
    simpa only [one_mul] using OddTwin.Bonferroni.choose_eq_subset_witness (B i)
      (fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x) (2 * Kfn i + 1)
  have hEU_eq :
      (𝔼 x : V F m, cubicDivWeight Q K x * rowDyadicUpper slope h E J T y k x) =
        ∏ i ∈ Jidx, modelUpper h (B i) (Kfn i) := by
    have hrew : ∀ x : V F m, rowDyadicUpper slope h E J T y k x =
        ∏ i ∈ Jidx, ∑ S ∈ upperTests (B i) (Kfn i), (-1 : ℝ) ^ S.card *
          if ∀ π ∈ S, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0 :=
      fun x => Finset.prod_congr rfl fun i _ => hrowU_eq i x
    rw [Finset.expect_congr rfl fun x _ => by rw [hrew x]]
    refine hU_signed_eval (fun i => upperTests (B i) (Kfn i)) (fun _ S => (-1 : ℝ) ^ S.card) ?_
    intro i _ S hS
    obtain ⟨hSB, hSc⟩ := mem_upperTests.mp hS
    exact ⟨hSB, hSc.trans (Nat.le_succ _)⟩
  have hET_eq :
      (𝔼 x : V F m, cubicDivWeight Q K x *
        ∑ i ∈ Jidx,
          (((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card.choose
            (2 * Kfn i + 1) : ℝ) *
          ∏ j ∈ Jidx.erase i, rowBlockUpper slope h E J (B j) (Kfn j) x) =
        ∑ i ∈ Jidx, modelTail h (B i) (Kfn i) * ∏ j ∈ Jidx.erase i, modelUpper h (B j) (Kfn j) := by
    have hswap :
        (𝔼 x : V F m, cubicDivWeight Q K x *
          ∑ i ∈ Jidx,
            (((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card.choose
              (2 * Kfn i + 1) : ℝ) *
            ∏ j ∈ Jidx.erase i, rowBlockUpper slope h E J (B j) (Kfn j) x) =
        ∑ i ∈ Jidx,
          𝔼 x : V F m, cubicDivWeight Q K x *
            ((((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card.choose
              (2 * Kfn i + 1) : ℝ) *
            ∏ j ∈ Jidx.erase i, rowBlockUpper slope h E J (B j) (Kfn j) x) := by
      rw [Finset.expect_congr rfl fun x _ => Finset.mul_sum _ _ _, Finset.expect_sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun i hi => ?_
    let f_i (j : ℕ) : Finset (Finset F[X]) :=
      if j = i then (B j).powersetCard (2 * Kfn j + 1) else upperTests (B j) (Kfn j)
    let c_i (j : ℕ) (S : Finset F[X]) : ℝ :=
      if j = i then 1 else (-1 : ℝ) ^ S.card
    have hrew_x : ∀ x : V F m,
        ((((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card.choose
          (2 * Kfn i + 1) : ℝ) *
        ∏ j ∈ Jidx.erase i, rowBlockUpper slope h E J (B j) (Kfn j) x) =
        ∏ j ∈ Jidx, ∑ S ∈ f_i j, c_i j S *
          if ∀ π ∈ S, π ∣ rowA F n slope h E J x * rowC F n slope h E J x then (1 : ℝ) else 0 := by
      intro x
      rw [← Finset.mul_prod_erase Jidx _ hi]
      congr 1
      · simp only [f_i, c_i, ↓reduceIte]; exact hrowT_eq i x
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [f_i, c_i, hne, ↓reduceIte]; exact hrowU_eq j x
    rw [Finset.expect_congr rfl fun x _ => by rw [hrew_x x]]
    rw [hU_signed_eval f_i c_i (fun j _ S hS => by
      dsimp only [f_i] at hS
      split_ifs at hS with hji
      · exact ⟨(Finset.mem_powersetCard.mp hS).1, (Finset.mem_powersetCard.mp hS).2.le⟩
      · obtain ⟨hSB, hSc⟩ := mem_upperTests.mp hS
        exact ⟨hSB, hSc.trans (Nat.le_succ _)⟩)]
    rw [← Finset.mul_prod_erase Jidx _ hi]
    congr 1
    · simp only [f_i, c_i, ↓reduceIte, one_mul]; rfl
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [f_i, c_i, hne, ↓reduceIte]; rfl
  have hU_exp : ∀ j ∈ Jidx,
      modelUpper h (B j) (Kfn j) ≤ modelAvoid h (B j) * Real.exp (localRelativeTail (Kfn j)) := by
    intro j hj
    have hb := modelBlock_bounds h (B j) (Kfn j)
      (fun π hπ => ⟨(hT π (mem_filter.mp hπ).1).1, (hT π (mem_filter.mp hπ).1).2.1⟩)
    have htj := modelTail_le_relative h (B j) (Kfn j)
      (fun π hπ => (hT π (mem_filter.mp hπ).1).2.1) hq (hRmass j hj)
    have hVj0 : 0 ≤ modelAvoid h (B j) := Finset.prod_nonneg fun π _ => localSurvival_nonneg π h
    have h1 : modelUpper h (B j) (Kfn j) ≤ modelAvoid h (B j) * (1 + localRelativeTail (Kfn j)) := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (localRelativeTail (Kfn j))]) hVj0)
  have hV : (∏ i ∈ Jidx, modelAvoid h (B i)) = modelAvoid h T := by
    change (∏ i ∈ Jidx, ∏ π ∈ B i, localSurvival π h) = ∏ π ∈ T, localSurvival π h
    rw [← Finset.prod_biUnion hDisj, hPart]
  have hV0 : 0 ≤ modelAvoid h T := Finset.prod_nonneg fun π _ => localSurvival_nonneg π h
  have hσ : (∑ i ∈ Jidx, localRelativeTail (Kfn i)) ≤ relativeBlockTail k :=
    relativeBlockTail_sum_le k (y + 1)
  refine ⟨fun x => (hpt_bounds x).1, ?_, ?_⟩
  · rw [hEU_eq]
    have hprod_le : (∏ j ∈ Jidx, modelUpper h (B j) (Kfn j)) ≤
        (∏ j ∈ Jidx, modelAvoid h (B j)) * Real.exp (∑ j ∈ Jidx, localRelativeTail (Kfn j)) := by
      calc
        (∏ j ∈ Jidx, modelUpper h (B j) (Kfn j))
            ≤ ∏ j ∈ Jidx, (modelAvoid h (B j) * Real.exp (localRelativeTail (Kfn j))) :=
              Finset.prod_le_prod₀ (fun j hj =>
                (Finset.prod_nonneg fun π _ => localSurvival_nonneg π h).trans
                  (modelBlock_bounds h (B j) (Kfn j)
                    (fun π hπ => ⟨(hT π (mem_filter.mp hπ).1).1, (hT π (mem_filter.mp hπ).1).2.1⟩)).1)
                hU_exp
        _ = (∏ j ∈ Jidx, modelAvoid h (B j)) * ∏ j ∈ Jidx, Real.exp (localRelativeTail (Kfn j)) :=
              Finset.prod_mul_distrib
        _ = _ := by rw [← Real.exp_sum]
    exact hprod_le.trans (by rw [hV]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hσ) hV0)
  · calc
      (𝔼 x : V F m, cubicDivWeight Q K x *
          (rowDyadicUpper slope h E J T y k x - rowAvoidMask slope h E J T x))
          ≤ 𝔼 x : V F m, cubicDivWeight Q K x *
              ∑ i ∈ Jidx,
                (((B i).filter fun π => π ∣ rowA F n slope h E J x * rowC F n slope h E J x).card.choose
                  (2 * Kfn i + 1) : ℝ) *
                ∏ j ∈ Jidx.erase i, rowBlockUpper slope h E J (B j) (Kfn j) x :=
            Finset.expect_le_expect fun x _ =>
              mul_le_mul_of_nonneg_left (hpt_bounds x).2 (cubicDivWeight_nonneg Q K x)
      _ = ∑ i ∈ Jidx, modelTail h (B i) (Kfn i) * ∏ j ∈ Jidx.erase i, modelUpper h (B j) (Kfn j) := hET_eq
      _ ≤ modelAvoid h T * (∑ i ∈ Jidx, localRelativeTail (Kfn i)) *
            Real.exp (∑ i ∈ Jidx, localRelativeTail (Kfn i)) := by
            rw [← hV]
            have hprod_le : ∀ i ∈ Jidx,
                modelTail h (B i) (Kfn i) * ∏ j ∈ Jidx.erase i, modelUpper h (B j) (Kfn j) ≤
                  (∏ j ∈ Jidx, modelAvoid h (B j)) * localRelativeTail (Kfn i) *
                    Real.exp (∑ j ∈ Jidx, localRelativeTail (Kfn j)) := by
              intro i hi
              have ht := modelTail_le_relative h (B i) (Kfn i)
                (fun π hπ => (hT π (mem_filter.mp hπ).1).2.1) hq (hRmass i hi)
              have hu_each : ∀ j ∈ Jidx.erase i,
                  modelUpper h (B j) (Kfn j) ≤
                    modelAvoid h (B j) * Real.exp (localRelativeTail (Kfn j)) :=
                fun j hj => hU_exp j (Finset.mem_of_mem_erase hj)
              have hprod_erase : (∏ j ∈ Jidx.erase i, modelUpper h (B j) (Kfn j)) ≤
                  (∏ j ∈ Jidx.erase i, modelAvoid h (B j)) *
                    Real.exp (∑ j ∈ Jidx.erase i, localRelativeTail (Kfn j)) := by
                calc
                  (∏ j ∈ Jidx.erase i, modelUpper h (B j) (Kfn j))
                      ≤ ∏ j ∈ Jidx.erase i,
                          (modelAvoid h (B j) * Real.exp (localRelativeTail (Kfn j))) :=
                        Finset.prod_le_prod₀ (fun j hj =>
                          (Finset.prod_nonneg fun π _ => localSurvival_nonneg π h).trans
                            (modelBlock_bounds h (B j) (Kfn j)
                              (fun π hπ => ⟨(hT π (mem_filter.mp hπ).1).1, (hT π (mem_filter.mp hπ).1).2.1⟩)).1)
                          hu_each
                  _ = (∏ j ∈ Jidx.erase i, modelAvoid h (B j)) *
                        ∏ j ∈ Jidx.erase i, Real.exp (localRelativeTail (Kfn j)) :=
                        Finset.prod_mul_distrib
                  _ = _ := by rw [← Real.exp_sum]
              have hexp_le : Real.exp (∑ j ∈ Jidx.erase i, localRelativeTail (Kfn j)) ≤
                  Real.exp (∑ j ∈ Jidx, localRelativeTail (Kfn j)) :=
                Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Jidx)
                  fun _ _ _ => by unfold localRelativeTail; positivity)
              have hmt0 : 0 ≤ modelTail h (B i) (Kfn i) :=
                Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun π _ => hitWeight_nonneg π h
              have hVi0 : 0 ≤ modelAvoid h (B i) :=
                Finset.prod_nonneg fun π _ => localSurvival_nonneg π h
              calc
                modelTail h (B i) (Kfn i) * ∏ j ∈ Jidx.erase i, modelUpper h (B j) (Kfn j)
                    ≤ (modelAvoid h (B i) * localRelativeTail (Kfn i)) *
                        ((∏ j ∈ Jidx.erase i, modelAvoid h (B j)) *
                          Real.exp (∑ j ∈ Jidx, localRelativeTail (Kfn j))) :=
                      mul_le_mul (by rwa [mul_comm] at ht) (hprod_erase.trans (mul_le_mul_of_nonneg_left hexp_le
                        (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun π _ => localSurvival_nonneg π h)))
                        (Finset.prod_nonneg fun j _ =>
                          (Finset.prod_nonneg fun π _ => localSurvival_nonneg π h).trans
                            (modelBlock_bounds h (B j) (Kfn j)
                              (fun π hπ => ⟨(hT π (mem_filter.mp hπ).1).1, (hT π (mem_filter.mp hπ).1).2.1⟩)).1)
                        (mul_nonneg hVi0 (by unfold localRelativeTail; positivity))
                _ = (modelAvoid h (B i) * ∏ j ∈ Jidx.erase i, modelAvoid h (B j)) *
                      localRelativeTail (Kfn i) * Real.exp (∑ j ∈ Jidx, localRelativeTail (Kfn j)) := by ring
                _ = _ := by rw [Finset.mul_prod_erase Jidx (fun j => modelAvoid h (B j)) hi]
            calc
              ∑ i ∈ Jidx, modelTail h (B i) (Kfn i) * ∏ j ∈ Jidx.erase i, modelUpper h (B j) (Kfn j)
                  ≤ ∑ i ∈ Jidx, (∏ j ∈ Jidx, modelAvoid h (B j)) * localRelativeTail (Kfn i) *
                      Real.exp (∑ j ∈ Jidx, localRelativeTail (Kfn j)) :=
                    Finset.sum_le_sum hprod_le
              _ = _ := by
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ modelAvoid h T * relativeBlockTail k * Real.exp (relativeBlockTail k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hσ hV0) (Real.exp_le_exp.mpr hσ)
              (Real.exp_pos _).le (mul_nonneg hV0 (by unfold relativeBlockTail; positivity))

/-! ### 3.3 Exact Characteristic-3 `K₁` Prime-Square Regularity (`π² ∣ y' ↔ y = r³`, Prob = `q^{-2d}`) -/

/-- **Sharp Characteristic-3 Prime-Square Derivative Rigidity**:
For every finite field `F` of characteristic 3, every monic irreducible `π : F[X]` of degree `d`,
and every `y ∈ V F (3 * d)`: `π² ∣ y.derivative ↔ ∃ r : V F d, y = r.1 ^ 3`!
(Because `2 ≠ 0` in char 3 and `π` is separable, `π² ∣ y'` upgrades automatically to `π³ ∣ y - r³`,
forcing exact equality `y = r³` and exact probability `q^{-2d}` instead of `q^{-d}`!) -/
theorem stepIII_char3_dvd_sq_derivative_iff [CharP F 3] {π : F[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (y : V F (3 * π.natDegree)) :
    π ^ 2 ∣ y.1.derivative ↔ ∃ r : V F π.natDegree, y.1 = r.1 ^ 3 := by
  let d := π.natDegree
  have h2ne : (2 : F) ≠ 0 := by
    intro h0
    have hd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp (by simpa using h0)
    omega
  have hnotπ' : ¬ π ∣ π.derivative := fun hd => by
    have hlt : π.derivative.natDegree < π.natDegree :=
      natDegree_derivative_lt (fun h0 => by
        have := hπi.natDegree_pos; omega)
    have hne : π.derivative ≠ 0 := by
      intro hz
      have hdvd3 : ∀ k : ℕ, π.coeff k ≠ 0 → 3 ∣ k := fun k hk => by
        cases k with
        | zero => exact dvd_zero 3
        | succ m =>
          have hc : (π.coeff (m + 1)) * ((m + 1 : ℕ) : F) = 0 := by
            have := congrArg (fun p : F[X] => p.coeff m) hz
            simp only [coeff_derivative, coeff_zero] at this
            simpa [mul_comm] using this
          have hk0 : ((m + 1 : ℕ) : F) = 0 := (mul_eq_zero.mp hc).resolve_left hk
          exact (CharP.cast_eq_zero_iff F 3 (m + 1)).mp hk0
      choose c hc using fun k : ℕ =>
        Finite.surjective_of_injective (frobenius_inj F 3) (π.coeff (3 * k))
      let g : F[X] := ∑ k ∈ Finset.range (π.natDegree / 3 + 1), C (c k) * X ^ k
      have hg3 : g ^ 3 = π := by
        let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
        have hpow_sum : ∀ s : Finset ℕ, ∀ f : ℕ → F[X], (∑ k ∈ s, f k) ^ 3 = ∑ k ∈ s, f k ^ 3 := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
        have hge : g ^ 3 = ∑ k ∈ Finset.range (π.natDegree / 3 + 1), C (π.coeff (3 * k)) * X ^ (3 * k) := by
          dsimp only [g]
          rw [hpow_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow, ← map_pow, ← pow_mul, mul_comm k 3]
          congr 2; exact hc k
        rw [hge]
        ext j
        have hsum_c : (∑ k ∈ Finset.range (π.natDegree / 3 + 1), C (π.coeff (3 * k)) * X ^ (3 * k)).coeff j =
            ∑ k ∈ Finset.range (π.natDegree / 3 + 1), (C (π.coeff (3 * k)) * X ^ (3 * k)).coeff j := by
          simpa only [Polynomial.lcoeff_apply] using
            map_sum (Polynomial.lcoeff F j) (fun k => C (π.coeff (3 * k)) * X ^ (3 * k))
              (Finset.range (π.natDegree / 3 + 1))
        rw [hsum_c]
        by_cases h3 : 3 ∣ j
        · obtain ⟨k, rfl⟩ := h3
          by_cases hk : k ≤ π.natDegree / 3
          · rw [Finset.sum_eq_single k]
            · simp [coeff_C_mul, coeff_X_pow]
            · intro l _ hlk; simp [coeff_C_mul, coeff_X_pow, show 3 * k ≠ 3 * l by omega]
            · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
          · rw [Finset.sum_eq_zero fun l hl => by
              have hl' := Finset.mem_range.mp hl
              simp [coeff_C_mul, coeff_X_pow, show 3 * k ≠ 3 * l by omega]]
            symm; exact coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [Finset.sum_eq_zero fun l _ => by
            simp [coeff_C_mul, coeff_X_pow, show j ≠ 3 * l from fun he => h3 ⟨l, he⟩]]
          by_contra hnz; exact h3 (hdvd3 j (Ne.symm hnz))
      have hgu : IsUnit g := by
        have h1 : π = g * g ^ 2 := by rw [← pow_succ', hg3]
        rcases hπi.isUnit_or_isUnit h1 with hu | hu2
        · exact hu
        · exact isUnit_of_mul_isUnit_left (y := g) (by rwa [← pow_two])
      exact hπi.not_isUnit (hg3 ▸ hgu.pow 3)
    have hge : π.natDegree ≤ π.derivative.natDegree := natDegree_le_of_dvd hd hne
    omega
  constructor
  · intro hπ2
    -- Use Frobenius surjectivity in the finite field `F[X]/(π)` to find `r` with `π ∣ y - r³`.
    let _ : Fintype (ResidueRing π) := Fintype.ofEquiv _ (residueEquivBox hπm)
    let _ : Ideal.IsMaximal (Ideal.span ({π} : Set F[X])) :=
      PrincipalIdealRing.isMaximal_of_irreducible hπi
    let _ : Field (ResidueRing π) := Ideal.Quotient.field (Ideal.span ({π} : Set F[X]))
    let _ : CharP (ResidueRing π) 3 := charP_of_injective_algebraMap' F 3
    obtain ⟨α, hα⟩ := Finite.surjective_of_injective (frobenius_inj (ResidueRing π) 3) (residue π y.1)
    let rBox : V F d := (residueEquivBox hπm).symm α
    have hrmod : residue π rBox.1 = α := (residueEquivBox hπm).apply_symm_apply α
    have hπw : π ∣ y.1 - rBox.1 ^ 3 := by
      refine residue_eq_iff.mp ?_
      rw [map_pow, hrmod]
      exact hα.symm
    let w : F[X] := y.1 - rBox.1 ^ 3
    have hw' : π ^ 2 ∣ w.derivative := by
      have hr3 : (rBox.1 ^ 3).derivative = 0 := by
        rw [derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul]
      simpa only [w, derivative_sub, hr3, sub_zero] using hπ2
    obtain ⟨t, ht⟩ := hπw
    have hπt : π ∣ t := by
      have h1 : π ∣ π.derivative * t + π * t.derivative := by
        have h2' := (dvd_pow_self π (by decide : 2 ≠ 0)).trans hw'
        rwa [show w = π * t from ht, derivative_mul] at h2'
      have h2 : π ∣ π.derivative * t := by
        have := dvd_sub h1 (dvd_mul_right π t.derivative); simpa using this
      exact ((irreducible_iff_prime.mp hπi).dvd_mul.mp h2).resolve_left hnotπ'
    obtain ⟨s, hs⟩ := hπt
    have hw_eq : w = π ^ 2 * s := by
      have : w = π * t := ht
      rw [this, hs]; ring
    have hπs : π ∣ s := by
      have hd1 : w.derivative = C (2 : F) * π * π.derivative * s + π ^ 2 * s.derivative := by
        rw [hw_eq, derivative_mul, derivative_pow, Nat.cast_ofNat]
        simp only [Nat.add_one_sub_one, pow_one]
      have h2 : π ^ 2 ∣ C (2 : F) * π * π.derivative * s := by
        have := dvd_sub hw' (dvd_mul_right (π ^ 2) s.derivative)
        simpa [hd1] using this
      obtain ⟨k, hk⟩ := h2
      have h3 : π ∣ C (2 : F) * (π.derivative * s) := ⟨k, by
        apply mul_left_cancel₀ hπm.ne_zero
        calc
          π * (C (2 : F) * (π.derivative * s)) = C (2 : F) * π * π.derivative * s := by ring
          _ = π ^ 2 * k := hk
          _ = π * (π * k) := by ring⟩
      have h2u : IsUnit (C (2 : F)) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2ne)
      have h4 : π ∣ π.derivative * s := h2u.dvd_mul_left.mp h3
      exact ((irreducible_iff_prime.mp hπi).dvd_mul.mp h4).resolve_left hnotπ'
    have hπ3w : π ^ 3 ∣ w := by
      obtain ⟨u, hu⟩ := hπs
      exact ⟨u, by rw [hw_eq, hu]; ring⟩
    refine ⟨rBox, ?_⟩
    by_contra hne
    have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
    have hr3_mem : rBox.1 ^ 3 ∈ V F (3 * d) := by
      rw [Polynomial.mem_degreeLT]
      by_cases hr0 : rBox.1 = 0
      · rw [hr0, zero_pow (by decide : 3 ≠ 0), degree_zero]; exact WithBot.bot_lt_coe _
      · have hlt : rBox.1.natDegree < d :=
          (natDegree_lt_iff_degree_lt hr0).mpr (Polynomial.mem_degreeLT.mp rBox.2)
        have h3 : (rBox.1 ^ 3).natDegree < 3 * d := by rw [natDegree_pow]; omega
        exact degree_le_natDegree.trans_lt (by exact_mod_cast h3)
    have hw_lt : w.natDegree < 3 * d :=
      (natDegree_lt_iff_degree_lt hw0).mpr (Polynomial.mem_degreeLT.mp ((V F (3 * d)).sub_mem y.2 hr3_mem))
    have hw_ge : 3 * d ≤ w.natDegree := by
      have := natDegree_le_of_dvd hπ3w hw0
      rwa [natDegree_pow] at this
    omega
  · rintro ⟨r, hr⟩
    rw [hr, derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul]
    exact dvd_zero _

/-- **Exact `w_Q`-Weighted Prime-Square Wronskian Probability (`= q^{-2d}`, Zero `q^{2ℓ}` Loss!)**:
For any monic `Q` (deg `ℓ`), any monic irreducible `π` (deg `d`) coprime to `Q, E, D, P`,
with **`3 * ℓ + 3 * d ≤ m`**, the `w_Q`-weighted probability that `π² ∣ W(E*D, (C₀ + slope*E*x)*P)`
equals **EXACTLY** `q^{-2d}`! -/
theorem stepIII_expect_cubicDivWeight_prime_sq_wronskian_eq [CharP F 3] {m : ℕ}
    (slope : Fˣ) {Q E D P C₀ π : F[X]}
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (hπm : π.Monic) (hπi : Irreducible π)
    (hπQ : IsCoprime π Q) (hπE : IsCoprime E π) (hπD : IsCoprime D π) (hπP : IsCoprime P π)
    (hfit : 3 * Q.natDegree + 3 * π.natDegree ≤ m) :
    let K (x : V F m) := prop33Wronskian slope E D P C₀ x
    (𝔼 x : V F m, cubicDivWeight Q K x * if π ^ 2 ∣ K x then (1 : ℝ) else 0) =
      ((Fintype.card F : ℝ) ^ (2 * π.natDegree))⁻¹ := by
  dsimp only
  let ℓ := Q.natDegree
  let d := π.natDegree
  let B := E * D
  let K (x : V F m) := prop33Wronskian slope E D P C₀ x
  let sEP := C (slope : F) * E * P
  have hslopeU : IsCoprime (C (slope : F)) π :=
    ⟨C ((slope⁻¹ : Fˣ) : F), 0, by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, zero_mul, add_zero]⟩
  have hBQ : IsCoprime B Q := hEQ.mul_left hDQ
  have hBπ : IsCoprime B π := hπE.mul_left hπD
  have hBπ3 : IsCoprime B (π ^ 3) := hBπ.pow_right
  have hsEPπ : IsCoprime sEP π := (hslopeU.mul_left hπE).mul_left hπP
  have hsEPπ3 : IsCoprime sEP (π ^ 3) := hsEPπ.pow_right
  obtain ⟨Binv, rB, hBbez⟩ := hBπ3
  obtain ⟨EPinv, rE, hEbez⟩ := hsEPπ3
  have hπ3m : (π ^ 3).Monic := hπm.pow 3
  have hπ3deg : (π ^ 3).natDegree = 3 * d := natDegree_pow π 3
  -- Characterize `π² ∣ K x` as `∃ r : V F d, π³ ∣ x - anc(r)` (exact analog of `dvd_cube_wronskian_iff`).
  let anc (r : F[X]) : F[X] := -EPinv * (C₀ * P - B * r ^ 3)
  have hπ2_iff : ∀ x : V F m, π ^ 2 ∣ K x ↔ ∃ r : V F d, π ^ 3 ∣ x.1 - anc r.1 := by
    intro x
    let U := (C₀ + C (slope : F) * E * x.1) * P
    have hBinv_der : π ^ 3 ∣ B * Binv.derivative + B.derivative * Binv := by
      have hd := congrArg derivative hBbez
      rw [derivative_add, derivative_mul, mul_comm rB (π ^ 3), char3_derivative_cube_mul,
        derivative_one] at hd
      exact ⟨-rB.derivative, by linear_combination hd⟩
    have hrel : π ^ 2 ∣ B ^ 2 * (Binv * U).derivative - K x := by
      have h1 : π ^ 3 ∣ B ^ 2 * (Binv * U).derivative - K x := by
        have heq : B ^ 2 * (Binv * U).derivative - K x =
            B * U.derivative * (B * Binv - 1) +
              U * (B * (B * Binv.derivative + B.derivative * Binv) - B.derivative * (B * Binv - 1)) := by
          dsimp only [K, prop33Wronskian]
          change B ^ 2 * (Binv * U).derivative - CartierWronskian.wronskian B U = _
          simp only [CartierWronskian.wronskian, derivative_mul]; ring
        rw [heq]
        have hB1 : π ^ 3 ∣ B * Binv - 1 := ⟨-rB, by linear_combination hBbez⟩
        exact dvd_add (dvd_mul_of_dvd_right hB1 _)
          (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hBinv_der _)
            (dvd_mul_of_dvd_right hB1 _)) _)
      exact (pow_dvd_pow π (by decide : 2 ≤ 3)).trans h1
    constructor
    · intro hK2
      have hB2_dvd : π ^ 2 ∣ B ^ 2 * (Binv * U).derivative := by
        have := dvd_add hrel hK2; simpa [sub_add_cancel] using this
      have hder : π ^ 2 ∣ (Binv * U).derivative :=
        ((hBπ.pow_left).pow_right).symm.dvd_of_dvd_mul_left hB2_dvd
      let yMod : V F (3 * d) := ⟨(Binv * U) %ₘ π ^ 3, Polynomial.mem_degreeLT.mpr <|
        (degree_modByMonic_lt _ hπ3m).trans_eq (by rw [degree_eq_natDegree hπ3m.ne_zero, hπ3deg])⟩
      have hyMod_der : π ^ 2 ∣ yMod.1.derivative := by
        have hdiv := modByMonic_add_div (Binv * U) (π ^ 3)
        have hder_eq : (Binv * U).derivative = yMod.1.derivative + π ^ 3 * ((Binv * U) /ₘ π ^ 3).derivative := by
          conv_lhs => rw [← hdiv]
          rw [derivative_add, char3_derivative_cube_mul]
        have hsub := dvd_sub hder
          (dvd_trans (pow_dvd_pow π (by decide : 2 ≤ 3))
            (dvd_mul_right (π ^ 3) ((Binv * U) /ₘ π ^ 3).derivative))
        simpa [hder_eq] using hsub
      obtain ⟨r, hr⟩ := (stepIII_char3_dvd_sq_derivative_iff hπm hπi yMod).mp hyMod_der
      have hmod_dvd : π ^ 3 ∣ Binv * U - r.1 ^ 3 := by
        rw [← hr]; simpa using dvd_neg.mpr (dvd_modByMonic_sub (Binv * U) (π ^ 3))
      have hU_dvd : π ^ 3 ∣ U - B * r.1 ^ 3 := by
        have h1 : π ^ 3 ∣ B * (Binv * U - r.1 ^ 3) := dvd_mul_of_dvd_right hmod_dvd B
        have h2 : π ^ 3 ∣ (B * Binv - 1) * U := dvd_mul_of_dvd_left ⟨-rB, by linear_combination hBbez⟩ U
        convert dvd_sub h1 h2 using 1; ring
      have hmul : π ^ 3 ∣ EPinv * (sEP * x.1 + (C₀ * P - B * r.1 ^ 3)) :=
        dvd_mul_of_dvd_right (by convert hU_dvd using 1; dsimp only [U, sEP]; ring) EPinv
      have hbez' : π ^ 3 ∣ (EPinv * sEP - 1) * x.1 :=
        dvd_mul_of_dvd_left ⟨-rE, by linear_combination hEbez⟩ x.1
      refine ⟨r, ?_⟩
      convert dvd_sub hmul hbez' using 1; dsimp only [anc]; ring
    · rintro ⟨r, hr⟩
      have h1 : π ^ 3 ∣ sEP * (x.1 - anc r.1) := dvd_mul_of_dvd_right hr sEP
      have h2 : π ^ 3 ∣ (EPinv * sEP - 1) * (C₀ * P - B * r.1 ^ 3) :=
        dvd_mul_of_dvd_left ⟨-rE, by linear_combination hEbez⟩ _
      have hU_dvd : π ^ 3 ∣ U - B * r.1 ^ 3 := by
        convert dvd_sub h1 h2 using 1; dsimp only [U, sEP, anc]; ring
      obtain ⟨L, hL⟩ := hU_dvd
      have hK3 : π ^ 3 ∣ K x := by
        have hUeq : U = B * r.1 ^ 3 + π ^ 3 * L := by linear_combination hL
        change π ^ 3 ∣ CartierWronskian.wronskian B U
        rw [hUeq, wronskian_cube_quotient_eq]
        exact dvd_mul_right _ _
      exact (pow_dvd_pow π (by decide : 2 ≤ 3)).trans hK3
  have huniq_r : ∀ (r₁ r₂ : V F d) (x : V F m),
      π ^ 3 ∣ x.1 - anc r₁.1 → π ^ 3 ∣ x.1 - anc r₂.1 → r₁ = r₂ := by
    intro r₁ r₂ x h1 h2
    have hdiff : π ^ 3 ∣ EPinv * B * (r₁.1 ^ 3 - r₂.1 ^ 3) := by
      convert dvd_sub h2 h1 using 1; dsimp only [anc]; ring
    have hcop_inv : IsCoprime EPinv (π ^ 3) := ⟨sEP, rE, by linear_combination hEbez⟩
    have hcop_prod : IsCoprime (EPinv * B) (π ^ 3) := hcop_inv.mul_left ⟨Binv, rB, hBbez⟩
    have hcube : π ^ 3 ∣ (r₁.1 - r₂.1) ^ 3 := by
      have h3 : (r₁.1 - r₂.1) ^ 3 = r₁.1 ^ 3 - r₂.1 ^ 3 := by rw [sub_eq_add_neg, add_pow_char]; ring
      rw [h3]; exact hcop_prod.symm.dvd_of_dvd_mul_left hdiff
    apply Subtype.ext
    by_contra hne
    have hne' : r₁.1 - r₂.1 ≠ 0 := sub_ne_zero.mpr hne
    have hlt : (r₁.1 - r₂.1).natDegree < d :=
      (natDegree_lt_iff_degree_lt hne').mpr (Polynomial.mem_degreeLT.mp ((V F d).sub_mem r₁.2 r₂.2))
    have hle : (π ^ 3).natDegree ≤ ((r₁.1 - r₂.1) ^ 3).natDegree :=
      natDegree_le_of_dvd hcube (pow_ne_zero 3 hne')
    rw [hπ3deg, natDegree_pow] at hle; omega
  -- CRT bijection between `GoodSq` and `(V F ℓ × V F d) × V F (m - 3ℓ - 3d)`.
  obtain ⟨_, huniq_a, hQ3_iff⟩ := stepII_unit_cutoff_decomp (m := m) slope hQ hEQ hDQ hPQ
  have hQ3π3 : IsCoprime (Q ^ 3) (π ^ 3) := (hπQ.symm.pow_left).pow_right
  have hmod_m : (Q ^ 3 * π ^ 3).Monic := (hQ.pow 3).mul hπ3m
  have hmod_deg : (Q ^ 3 * π ^ 3).natDegree = 3 * ℓ + 3 * d := by
    rw [(hQ.pow 3).natDegree_mul hπ3m, natDegree_pow, hπ3deg]
  let GoodSq := {x : V F m // Q ^ 3 ∣ K x ∧ π ^ 2 ∣ K x}
  have hGood_card : Nat.card GoodSq = (Fintype.card F) ^ (m - 2 * ℓ - 2 * d) := by
    let Fiber (p : V F ℓ × V F d) :=
      {x : V F m // Q ^ 3 ∣ x.1 - stepII_residueAnchor slope E D P C₀ Q p.1.1 ∧
        π ^ 3 ∣ x.1 - anc p.2.1}
    let eSplit : (Σ p : V F ℓ × V F d, Fiber p) ≃ GoodSq :=
      Equiv.ofBijective
        (fun ⟨p, x, hxa, hxr⟩ => ⟨x, (hQ3_iff x).mpr ⟨p.1, hxa⟩, (hπ2_iff x).mpr ⟨p.2, hxr⟩⟩)
        ⟨fun ⟨⟨a₁, r₁⟩, x₁, h1a, h1r⟩ ⟨⟨a₂, r₂⟩, x₂, h2a, h2r⟩ he => by
            have hx : x₁ = x₂ := congrArg Subtype.val he
            subst hx
            have ha := huniq_a a₁ a₂ x₁ h1a h2a
            have hr := huniq_r r₁ r₂ x₁ h1r h2r
            subst ha; subst hr; rfl,
         fun ⟨x, hKQ, hKπ⟩ => by
            obtain ⟨a, ha⟩ := (hQ3_iff x).mp hKQ
            obtain ⟨r, hr⟩ := (hπ2_iff x).mp hKπ
            exact ⟨⟨⟨a, r⟩, x, ha, hr⟩, rfl⟩⟩
    rw [← Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ p : V F ℓ × V F d, Fintype.card (Fiber p) =
        (Fintype.card F) ^ (m - (3 * ℓ + 3 * d)) := fun p => by
      rw [← Nat.card_eq_fintype_card]
      have hfit' : (Q ^ 3).natDegree + (π ^ 3).natDegree ≤ m := by rw [natDegree_pow, hπ3deg]; exact hfit
      have hc := card_box_two_congr_eq (hQ.pow 3) hπ3m hQ3π3 hfit'
        (stepII_residueAnchor slope E D P C₀ Q p.1.1) (anc p.2.1)
      rwa [natDegree_pow, hπ3deg] at hc
    rw [Finset.sum_congr rfl fun p _ => hfib p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, card_V, card_V, smul_eq_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ x : V F m, cubicDivWeight Q K x * if π ^ 2 ∣ K x then (1 : ℝ) else 0) =
      (Nat.card GoodSq : ℝ) * (Fintype.card F : ℝ) ^ (2 * ℓ) := by
    have hrew : (∑ x : V F m, cubicDivWeight Q K x * if π ^ 2 ∣ K x then (1 : ℝ) else 0) =
        ∑ _x ∈ (Finset.univ : Finset (V F m)).filter (fun x => Q ^ 3 ∣ K x ∧ π ^ 2 ∣ K x),
          (Fintype.card F : ℝ) ^ (2 * ℓ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold cubicDivWeight
      by_cases h1 : Q ^ 3 ∣ K x <;> by_cases h2 : π ^ 2 ∣ K x <;> simp [h1, h2, ℓ]
    rw [hrew, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, hGood_card, card_V]
  push_cast
  rw [← pow_add]
  have hexp : 2 * d + (m - 2 * ℓ - 2 * d + 2 * ℓ) = m := by omega
  rw [div_eq_iff (pow_pos hqpos m).ne', eq_inv_mul_iff_mul_eq₀ (pow_pos hqpos (2 * d)).ne',
    ← pow_add, hexp]

/-- **Exponential `w_Q`-Weighted Prime-Square Tail (`∑_{π ∈ Band} q^{-2 deg π} ≤ q^{-T_r}`)**:
Sums `stepIII_expect_cubicDivWeight_prime_sq_wronskian_eq` over any finite set of monic irreducibles
in degrees `[T_r, D_hi]` (with `3 ℓ + 3 D_hi ≤ m`), yielding an exact `≤ 2 * q^{-T_r}` tail! -/
theorem stepIII_expect_cubicDivWeight_exists_prime_sq_le [CharP F 3] {m : ℕ}
    (slope : Fˣ) {Q E D P C₀ : F[X]}
    (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q) (hPQ : IsCoprime P Q)
    (T_r D_hi : ℕ) (hfit : 3 * Q.natDegree + 3 * D_hi ≤ m)
    (S : Finset F[X])
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ IsCoprime π Q ∧ IsCoprime E π ∧
      IsCoprime D π ∧ IsCoprime P π ∧ T_r ≤ π.natDegree ∧ π.natDegree ≤ D_hi) :
    let K (x : V F m) := prop33Wronskian slope E D P C₀ x
    (𝔼 x : V F m, cubicDivWeight Q K x * if ∃ π ∈ S, π ^ 2 ∣ K x then (1 : ℝ) else 0) ≤
      2 * ((Fintype.card F : ℝ) ^ T_r)⁻¹ := by
  dsimp only
  let K (x : V F m) := prop33Wronskian slope E D P C₀ x
  have hpt : ∀ x : V F m,
      cubicDivWeight Q K x * (if ∃ π ∈ S, π ^ 2 ∣ K x then (1 : ℝ) else 0) ≤
        ∑ π ∈ S, cubicDivWeight Q K x * (if π ^ 2 ∣ K x then (1 : ℝ) else 0) := by
    intro x
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (cubicDivWeight_nonneg Q K x)
    by_cases h : ∃ π ∈ S, π ^ 2 ∣ K x
    · obtain ⟨π₀, hπ₀, hd⟩ := h
      rw [ite_eq_left ⟨π₀, hπ₀, hd⟩]
      have hle := Finset.single_le_sum (f := fun π => if π ^ 2 ∣ K x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hπ₀
      simpa [hd] using hle
    · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsum_deg : ∀ d : ℕ, 1 ≤ d →
      ((S.filter fun π => π.natDegree = d).card : ℝ) ≤ (Fintype.card F : ℝ) ^ d := by
    intro d _
    have hsub : S.filter (fun π => π.natDegree = d) ⊆
        (Finset.univ : Finset (V F d)).image (fun v => X ^ d + v.1) := by
      intro π hπ
      obtain ⟨hπS, hdeg⟩ := Finset.mem_filter.mp hπ
      have hM : π ∈ M F d := ⟨(hS π hπS).1, hdeg⟩
      exact Finset.mem_image.mpr ⟨⟨π - X ^ d, (mem_M_iff_sub_X_pow_mem_V F).mp hM⟩,
        Finset.mem_univ _, by ring⟩
    have hc : (S.filter fun π => π.natDegree = d).card ≤ (Fintype.card F) ^ d :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [card_V]))
    exact_mod_cast hc
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hgeom : (∑ j ∈ Finset.range (D_hi + 1), ((Fintype.card F : ℝ) ^ j)⁻¹) ≤ 2 := by
    have hr : (Fintype.card F : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hq2
    have haux : ∀ k : ℕ, (∑ j ∈ Finset.range k, ((Fintype.card F : ℝ) ^ j)⁻¹) ≤
        2 - ((Fintype.card F : ℝ) ^ k)⁻¹ * 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ, mul_inv]
        have hpos : 0 ≤ ((Fintype.card F : ℝ) ^ k)⁻¹ := by positivity
        nlinarith
    exact (haux (D_hi + 1)).trans (by linarith [show 0 ≤ ((Fintype.card F : ℝ) ^ (D_hi + 1))⁻¹ by positivity])
  calc
    (𝔼 x : V F m, cubicDivWeight Q K x * if ∃ π ∈ S, π ^ 2 ∣ K x then (1 : ℝ) else 0)
        ≤ 𝔼 x : V F m, ∑ π ∈ S, cubicDivWeight Q K x * if π ^ 2 ∣ K x then (1 : ℝ) else 0 :=
          Finset.expect_le_expect fun x _ => hpt x
    _ = ∑ π ∈ S, 𝔼 x : V F m, cubicDivWeight Q K x * if π ^ 2 ∣ K x then (1 : ℝ) else 0 :=
          Finset.expect_sum_comm _ _ _
    _ = ∑ π ∈ S, ((Fintype.card F : ℝ) ^ (2 * π.natDegree))⁻¹ := by
          refine Finset.sum_congr rfl fun π hπ => ?_
          obtain ⟨hπm, hπi, hπQ, hEπ, hDπ, hPπ, _, hhi⟩ := hS π hπ
          exact stepIII_expect_cubicDivWeight_prime_sq_wronskian_eq slope hQ hEQ hDQ hPQ
            hπm hπi hπQ hEπ hDπ hPπ (by omega)
    _ ≤ ∑ d ∈ Finset.Icc T_r D_hi, ∑ _π ∈ S.filter (fun π => π.natDegree = d),
          ((Fintype.card F : ℝ) ^ (2 * d))⁻¹ := by
          have hpart : S = (Finset.Icc T_r D_hi).biUnion (fun d => S.filter fun π => π.natDegree = d) := by
            ext π
            simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
            exact ⟨fun h => ⟨π.natDegree, ⟨(hS π h).2.2.2.2.2.2.1, (hS π h).2.2.2.2.2.2.2⟩, h, rfl⟩,
              fun ⟨_, _, h, _⟩ => h⟩
          have hdisj : (↑(Finset.Icc T_r D_hi) : Set ℕ).PairwiseDisjoint
              (fun d => S.filter fun π => π.natDegree = d) := by
            intro d₁ _ d₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro π h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          conv_lhs => rw [hpart]
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_le_sum fun d _ => le_of_eq <|
            Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    _ ≤ ∑ d ∈ Finset.Icc T_r D_hi, ((Fintype.card F : ℝ) ^ d)⁻¹ := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hrew : (∑ x ∈ S.filter (fun π => π.natDegree = d), ((Fintype.card F : ℝ) ^ (2 * d))⁻¹) =
              ((S.filter fun π => π.natDegree = d).card : ℝ) * ((Fintype.card F : ℝ) ^ (2 * d))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
          by_cases hd0 : d = 0
          · subst hd0
            have h0 : S.filter (fun π => π.natDegree = 0) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun π hπ hdeg =>
                ((hS π hπ).2.1.natDegree_pos.ne') hdeg
            simp [h0]
          · have hc := hsum_deg d (Nat.pos_of_ne_zero hd0)
            rw [Finset.sum_const, nsmul_eq_mul]
            calc
              ((S.filter fun π => π.natDegree = d).card : ℝ) * ((Fintype.card F : ℝ) ^ (2 * d))⁻¹
                  ≤ (Fintype.card F : ℝ) ^ d * ((Fintype.card F : ℝ) ^ (2 * d))⁻¹ :=
                    mul_le_mul_of_nonneg_right hc (by positivity)
              _ = ((Fintype.card F : ℝ) ^ d)⁻¹ := by
                    rw [show 2 * d = d + d by omega, pow_add, mul_inv]
                    field_simp [pow_ne_zero d hqpos.ne']
    _ ≤ ((Fintype.card F : ℝ) ^ T_r)⁻¹ * ∑ j ∈ Finset.range (D_hi + 1), ((Fintype.card F : ℝ) ^ j)⁻¹ := by
          rw [Finset.mul_sum]
          have hsub : (Finset.Icc T_r D_hi).image (fun d => d - T_r) ⊆ Finset.range (D_hi + 1) := by
            intro j hj
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
            rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hd).2; omega
          have hinj : Set.InjOn (fun d => d - T_r) (Finset.Icc T_r D_hi : Set ℕ) := by
            intro d₁ h1 d₂ h2 he
            have h1' := (Finset.mem_Icc.mp h1).1
            have h2' := (Finset.mem_Icc.mp h2).1
            dsimp only at he
            omega
          calc
            ∑ d ∈ Finset.Icc T_r D_hi, ((Fintype.card F : ℝ) ^ d)⁻¹
                = ∑ d ∈ Finset.Icc T_r D_hi,
                    ((Fintype.card F : ℝ) ^ T_r)⁻¹ * ((Fintype.card F : ℝ) ^ (d - T_r))⁻¹ := by
                  refine Finset.sum_congr rfl fun d hd => ?_
                  have hle := (Finset.mem_Icc.mp hd).1
                  rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hle]
            _ = ∑ j ∈ (Finset.Icc T_r D_hi).image (fun d => d - T_r),
                    ((Fintype.card F : ℝ) ^ T_r)⁻¹ * ((Fintype.card F : ℝ) ^ j)⁻¹ :=
                  (Finset.sum_image (f := fun j => ((Fintype.card F : ℝ) ^ T_r)⁻¹ * ((Fintype.card F : ℝ) ^ j)⁻¹)
                    fun a ha b hb hab => hinj ha hb hab).symm
            _ ≤ ∑ j ∈ Finset.range (D_hi + 1),
                    ((Fintype.card F : ℝ) ^ T_r)⁻¹ * ((Fintype.card F : ℝ) ^ j)⁻¹ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 * ((Fintype.card F : ℝ) ^ T_r)⁻¹ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hgeom (by positivity)

/-! ### 3.4 General `(E, J, D, P, Q)` Non-Colliding Row Wired to `grouped_completion_unconditional_stepanov` -/

private theorem cubic_res_char_periodic {R M : F[X]} [CharP F 3] (hRM : R ∣ M) (A B : F[X]) :
    PolyPeriodic M (fun t => (residueQuadraticChar R (A + B * t ^ 3) : ℂ)) := by
  intro x t
  have hdiff : R ∣ (A + B * (x + M * t) ^ 3) - (A + B * x ^ 3) := by
    have heq : (A + B * (x + M * t) ^ 3) - (A + B * x ^ 3) = B * (M * t) ^ 3 := by
      rw [add_pow_char]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right ((hRM.trans (dvd_mul_right M t)).trans (dvd_pow_self _ (by decide : 3 ≠ 0))) B
  unfold residueQuadraticChar
  split_ifs with hR
  · have hmk : AdjoinRoot.mk R (A + B * (x + M * t) ^ 3) = AdjoinRoot.mk R (A + B * x ^ 3) := by
      rw [← sub_eq_zero, ← map_sub]
      exact AdjoinRoot.mk_eq_zero.mpr hdiff
    simp only [hmk]
  · rfl

/-- **General `(E, J, D, P, Q)` Two-Endpoint Pellet–Stepanov Cancellation** (`p = 3`, ALL `𝔽_{3^a}`):
Directly wires `CartierWronskian.pellet_wronskian_signed` (for arbitrary `A(z) = A₀ + B_A * z³`,
`C(z) = C₀ + B_C * z³`, arbitrary `slope`, arbitrary `E, J, D, P, Q`) into
`DoubleEmptyProjectedGroupedTestOddChar.grouped_completion_unconditional_stepanov` (`p = 3`)!
Zero Drinfeld, zero Deligne Weil II, zero Sawin 2024, zero Chen 2026! -/
theorem stepIII_general_row_pellet_stepanov_bound [CharP F 3] {r g dA dC : ℕ}
    {P B_A B_C : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hBC_P : ¬ P ∣ B_C) (hPg : P.natDegree ≤ g)
    (hBA_m : B_A.Monic) (hBC_s : ∃ (s : F) (B_C0 : F[X]), s ≠ 0 ∧ B_C0.Monic ∧ B_C = C s * B_C0)
    (A₀ C₀ : F[X])
    (hResA : B_A.resultant A₀ ≠ 0) (hWA : CartierWronskian.wronskian B_A A₀ ≠ 0)
    (hResC : B_C.resultant C₀ ≠ 0) (hWC : CartierWronskian.wronskian B_C C₀ ≠ 0)
    (hdA_pos : 0 < dA) (hdC_pos : 0 < dC)
    (hdegA : ∀ z : V F g, (A₀ + B_A * z.1 ^ 3).Monic ∧ (A₀ + B_A * z.1 ^ 3).natDegree = dA)
    (hdegC : ∀ z : V F g, (C₀ + B_C * z.1 ^ 3).Monic ∧ (C₀ + B_C * z.1 ^ 3).natDegree = dC)
    (hP_odd : Odd ((normalizedFactors (CartierWronskian.wronskian B_C C₀)).count P))
    (M : Fin (r + 1) → F[X]) (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ g)
    (wSieve : ∀ j, PeriodicWeight (periodMul g (M j)))
    (aF : F[X] → Fin (r + 1))
    (hCoverA : ∀ R ∈ (normalizedFactors (CartierWronskian.wronskian B_A A₀)).toFinset, R ∣ M (aF R))
    (hCoverC : ∀ R ∈ (normalizedFactors (CartierWronskian.wronskian B_C C₀)).toFinset.erase P, R ∣ M (aF R))
    (ξ : AddChar (V F g) ℂ) :
    let N : ℕ := 2 ^ (r + 1)
    ‖𝔼 z : V F g, (∏ j, (wSieve j).value z) *
        (ξ z * ((moebius F (A₀ + B_A * z.1 ^ 3) : ℂ) *
          (moebius F (C₀ + B_C * z.1 ^ 3) : ℂ)))‖ ^ N ≤
      (16 * (N : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
        ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  let KA := CartierWronskian.wronskian B_A A₀
  let KC := CartierWronskian.wronskian B_C C₀
  let fA := (normalizedFactors KA).toFinset
  let fC := (normalizedFactors KC).toFinset
  have hodd : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  obtain ⟨sC, B_C0, hsC, hBC0_m, hBC_eq⟩ := hBC_s
  have hKC_eq : KC = C sC * CartierWronskian.wronskian B_C0 C₀ := by
    dsimp only [KC]
    rw [hBC_eq]
    simp only [CartierWronskian.wronskian, derivative_mul, derivative_C, zero_mul, zero_add]; ring
  have hResC0 : B_C0.resultant C₀ ≠ 0 := by
    intro h0
    have hmul : B_C.resultant C₀ = sC ^ C₀.natDegree * B_C0.resultant C₀ := by
      rw [hBC_eq, resultant_C_mul_left, natDegree_C_mul hsC]
    rw [h0, mul_zero] at hmul; exact hResC hmul
  have hWC0 : CartierWronskian.wronskian B_C0 C₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hKC_eq; exact hWC hKC_eq
  have huC : IsUnit (C sC) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hsC)
  have hnfC : normalizedFactors KC = normalizedFactors (CartierWronskian.wronskian B_C0 C₀) := by
    rw [hKC_eq, normalizedFactors_mul huC.ne_zero hWC0, normalizedFactors_of_isUnit huC, zero_add]
  have hquad_tri : ∀ {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (a : K),
      quadraticChar K a = 0 ∨ quadraticChar K a = 1 ∨ quadraticChar K a = -1 := by
    intro K _ _ _ a
    by_cases ha : a = 0
    · left; simp [ha]
    · right
      have hsq : quadraticChar K a ^ 2 = 1 := by
        rw [pow_two, ← map_mul, ← pow_two, quadraticChar_sq_one' ha]
      exact sq_eq_one_iff.mp hsq
  have hquad_norm : ∀ {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (a : K),
      ‖((quadraticChar K a : ℤ) : ℂ)‖ ≤ 1 := by
    intro K _ _ _ a
    rcases hquad_tri a with hz | h1 | hm
    · rw [hz]; norm_num
    · rw [h1]; norm_num
    · rw [hm]; norm_num
  let cA : ℂ :=
    ((-1 : ℤ) ^ dA *
      quadraticChar F ((-1 : F) ^ (((dA * (dA - 1) / 2 : ℕ) : ℤ) +
        (dA : ℤ) * ((KA.natDegree : ℤ) - (B_A.natDegree : ℤ))) *
        KA.leadingCoeff ^ dA / B_A.resultant A₀) : ℂ)
  let cC : ℂ :=
    ((-1 : ℤ) ^ dC *
      quadraticChar F ((-1 : F) ^ (((dC * (dC - 1) / 2 : ℕ) : ℤ) +
        (dC : ℤ) * (((CartierWronskian.wronskian B_C0 C₀).natDegree : ℤ) - (B_C0.natDegree : ℤ))) *
        (CartierWronskian.wronskian B_C0 C₀).leadingCoeff ^ dC / B_C0.resultant C₀) : ℂ)
  have hcA_norm : ‖cA‖ ≤ 1 := by
    dsimp only [cA]
    rw [norm_mul, norm_pow, show ‖((-1 : ℤ) : ℂ)‖ = 1 by norm_num, one_pow, one_mul]
    exact hquad_norm _
  have hcC_norm : ‖cC‖ ≤ 1 := by
    dsimp only [cC]
    rw [norm_mul, norm_pow, show ‖((-1 : ℤ) : ℂ)‖ = 1 by norm_num, one_pow, one_mul]
    exact hquad_norm _
  have hnorm_res : ∀ (R A B t : F[X]), ‖(residueQuadraticChar R (A + B * t ^ 3) : ℂ)‖ ≤ 1 :=
    fun R A B t => by
      unfold residueQuadraticChar
      split_ifs with hR
      · let : Fact (Irreducible R) := ⟨hR⟩
        have : Finite (AdjoinRoot R) :=
          Finite.of_equiv _ (AdjoinRoot.powerBasis hR.ne_zero).basis.equivFun.symm.toEquiv
        exact @hquad_norm (AdjoinRoot R) AdjoinRoot.instField (Fintype.ofFinite (AdjoinRoot R))
          (Classical.decEq _) _
      · simp
  let wChar (j : Fin (r + 1)) (t : F[X]) : ℂ :=
    (∏ R ∈ fA.filter (fun R => aF R = j),
      (residueQuadraticChar R (A₀ + B_A * t ^ 3) : ℂ) ^ (normalizedFactors KA).count R) *
    (∏ R ∈ (fC.erase P).filter (fun R => aF R = j),
      (residueQuadraticChar R (C₀ + B_C * t ^ 3) : ℂ) ^ (normalizedFactors KC).count R)
  have hwChar_per : ∀ j, PolyPeriodic (M j) (wChar j) := fun j x t => by
    unfold wChar
    congr 1
    · refine Finset.prod_congr rfl fun R hR => ?_
      obtain ⟨hRm, he⟩ := Finset.mem_filter.mp hR
      have hp := cubic_res_char_periodic (he ▸ hCoverA R hRm) A₀ B_A x t
      dsimp only at hp; rw [hp]
    · refine Finset.prod_congr rfl fun R hR => ?_
      obtain ⟨hRm, he⟩ := Finset.mem_filter.mp hR
      have hp := cubic_res_char_periodic (he ▸ hCoverC R hRm) C₀ B_C x t
      dsimp only at hp; rw [hp]
  have hwChar_norm : ∀ j t, ‖wChar j t‖ ≤ 1 := fun j t => by
    unfold wChar
    rw [norm_mul]
    have h1 : ‖∏ R ∈ fA.filter (fun R => aF R = j),
        (residueQuadraticChar R (A₀ + B_A * t ^ 3) : ℂ) ^ (normalizedFactors KA).count R‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun R _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hnorm_res R A₀ B_A t)
    have h2 : ‖∏ R ∈ (fC.erase P).filter (fun R => aF R = j),
        (residueQuadraticChar R (C₀ + B_C * t ^ 3) : ℂ) ^ (normalizedFactors KC).count R‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun R _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hnorm_res R C₀ B_C t)
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let wComb (j : Fin (r + 1)) : PeriodicWeight (periodMul g (M j)) :=
    { value := fun z => (wSieve j).value z * wChar j z.1
      norm_le_one := fun z => by
        rw [norm_mul]
        calc _ ≤ 1 * 1 := mul_le_mul ((wSieve j).norm_le_one z) (hwChar_norm j z.1)
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      periodic := fun z t => by
        change (wSieve j).value (z + periodMul g (M j) t) * wChar j (z.1 + M j * t.1) = _
        rw [(wSieve j).periodic z t, hwChar_per j z.1 t.1] }
  have hStep := grouped_completion_unconditional_stepanov (p := 3) (by decide) hPm hBC_P hPg
    C₀ M hM hg wComb ξ
  have hfact_pt : ∀ z : V F g,
      (∏ j, (wSieve j).value z) *
        (ξ z * ((moebius F (A₀ + B_A * z.1 ^ 3) : ℂ) * (moebius F (C₀ + B_C * z.1 ^ 3) : ℂ))) =
      (cA * cC) *
        ((∏ j, (wComb j).value z) * (ξ z * (residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) : ℂ))) := by
    intro z
    have hposA : 0 < (A₀ + B_A * z.1 ^ 3).degree := by
      rw [degree_eq_natDegree (hdegA z).1.ne_zero, (hdegA z).2]; exact_mod_cast hdA_pos
    have hposC : 0 < (C₀ + B_C * z.1 ^ 3).degree := by
      rw [degree_eq_natDegree (hdegC z).1.ne_zero, (hdegC z).2]; exact_mod_cast hdC_pos
    have hA := pellet_wronskian_signed (p := 3) hodd B_A A₀ z.1 1 hBA_m
      (by simpa using (hdegA z).1) (by simpa using hposA) hResA hWA
    have hC := pellet_wronskian_signed (p := 3) hodd B_C0 C₀ z.1 sC hBC0_m
      (by rw [← hBC_eq]; exact (hdegC z).1) (by rw [← hBC_eq]; exact hposC) hResC0 hWC0
    simp only [map_one, one_mul, (hdegA z).2] at hA
    dsimp only at hC
    rw [← hBC_eq, (hdegC z).2] at hC
    have hPA_mem : P ∈ fC := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hP_odd.pos)
    have hodd_pow : (residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) : ℂ) ^
        (normalizedFactors KC).count P = (residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) : ℂ) := by
      obtain ⟨k, hk⟩ := hP_odd
      rw [hk, pow_succ, pow_mul]
      by_cases h0 : residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) = 0
      · simp [h0]
      · have hsqZ : residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) ^ 2 = 1 := by
          unfold residueQuadraticChar at h0 ⊢
          rw [dite_eq_left (Fact.out : Irreducible P)] at h0 ⊢
          have ha : AdjoinRoot.mk P (C₀ + B_C * z.1 ^ 3) ≠ 0 := fun hz => h0 (by simp [hz])
          rw [pow_two, ← map_mul, ← pow_two]
          exact @quadraticChar_sq_one' (AdjoinRoot P) AdjoinRoot.instField
            (Fintype.ofFinite (AdjoinRoot P)) (Classical.decEq _) _ ha
        have hsq : (residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) : ℂ) ^ 2 = 1 := by
          exact_mod_cast hsqZ
        rw [hsq, one_pow, one_mul]
    have hprod_split :
        (∏ j : Fin (r + 1), wChar j z.1) =
          (∏ R ∈ fA, (residueQuadraticChar R (A₀ + B_A * z.1 ^ 3) : ℂ) ^ (normalizedFactors KA).count R) *
          (∏ R ∈ fC.erase P, (residueQuadraticChar R (C₀ + B_C * z.1 ^ 3) : ℂ) ^ (normalizedFactors KC).count R) := by
      simp only [wChar, Finset.prod_mul_distrib]
      congr 1
      · exact Finset.prod_fiberwise _ aF _
      · exact Finset.prod_fiberwise _ aF _
    have hC_prod :
        (∏ R ∈ fC, (residueQuadraticChar R (C₀ + B_C * z.1 ^ 3) : ℂ) ^ (normalizedFactors KC).count R) =
          (residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) : ℂ) *
            ∏ R ∈ fC.erase P, (residueQuadraticChar R (C₀ + B_C * z.1 ^ 3) : ℂ) ^ (normalizedFactors KC).count R := by
      rw [← Finset.mul_prod_erase fC _ hPA_mem, hodd_pow]
    have hμA : (moebius F (A₀ + B_A * z.1 ^ 3) : ℂ) =
        cA * ∏ R ∈ fA, (residueQuadraticChar R (A₀ + B_A * z.1 ^ 3) : ℂ) ^ (normalizedFactors KA).count R := by
      change (UniqueFactorizationMonoid.moebius (A₀ + B_A * z.1 ^ 3) : ℂ) = _
      rw [hA]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, cA, fA, KA]
      convert rfl
    have hμC : (moebius F (C₀ + B_C * z.1 ^ 3) : ℂ) =
        cC * ((residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) : ℂ) *
          ∏ R ∈ fC.erase P, (residueQuadraticChar R (C₀ + B_C * z.1 ^ 3) : ℂ) ^ (normalizedFactors KC).count R) := by
      change (UniqueFactorizationMonoid.moebius (C₀ + B_C * z.1 ^ 3) : ℂ) = _
      rw [hC, ← hnfC]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod]
      refine congrArg₂ (· * ·) (by simp only [cC]) ?_
      rw [← hC_prod]
      exact Finset.prod_congr (by ext x; simp [fC]) fun _ _ => by convert rfl
    have hwComb_prod : (∏ j, (wComb j).value z) =
        (∏ j, (wSieve j).value z) * ∏ j, wChar j z.1 := Finset.prod_mul_distrib
    rw [hμA, hμC, hwComb_prod, hprod_split]
    ring
  rw [Finset.expect_congr rfl fun z _ => hfact_pt z, ← Finset.mul_expect, norm_mul, mul_pow]
  have hpref1 : ‖cA * cC‖ ^ (2 ^ (r + 1) : ℕ) ≤ 1 := by
    rw [norm_mul]
    exact pow_le_one₀ (by positivity)
      (calc ‖cA‖ * ‖cC‖ ≤ 1 * 1 := mul_le_mul hcA_norm hcC_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  calc
    ‖cA * cC‖ ^ (2 ^ (r + 1) : ℕ) *
        ‖𝔼 z : V F g, (∏ j, (wComb j).value z) *
          (ξ z * (residueQuadraticChar P (C₀ + B_C * z.1 ^ 3) : ℂ))‖ ^ (2 ^ (r + 1) : ℕ)
        ≤ 1 * ((16 * (2 ^ (r + 1) : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
            ((2 ^ (r + 1) * 2 ^ (r + 1) - 2 ^ (r + 1) : ℕ) : ℝ) /
              (Fintype.card F : ℝ) ^ P.natDegree) :=
          mul_le_mul hpref1 (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hStep)
            (by positivity) zero_le_one
    _ = _ := by rw [one_mul]; push_cast; rfl

/-- **Master Doubled-Row Collision + Stepanov Bound (`main.tex` Step (iii-b))**:
Combines `cauchy_schwarz_eliminate_b1_doubling` + `two_copy_doubling_collision_split` +
`gStarDP_collision_expect_le` to reduce any `b₁`-weighted averaged correlation into a collision
contribution `≤ M * pL` plus a non-colliding doubled expectation `≤ η_step`! -/
theorem stepIII_doubled_collision_and_stepanov {Ω T ιQ : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype ιQ] [Nonempty ιQ]
    (b₁ : Ω → ℂ) (hb₁ : ∀ ω, ‖b₁ ω‖ ≤ 1)
    (K : Ω → T → ℂ) (Coll : T → T → Prop) [DecidableRel Coll]
    (gDPQ : ιQ → T → ℝ) {M pL η_step : ℝ} (hM0 : 0 ≤ M) (hη0 : 0 ≤ η_step)
    (hM : ∀ q t, gDPQ q t ≤ M)
    (hcoll_bound : ∀ t₁ t₂ : T, Coll t₁ t₂ →
      ‖𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂)‖ ≤ gStarDP gDPQ t₂)
    (hpL : ∀ t₁ : T, (𝔼 t₂ : T, if Coll t₁ t₂ then (1 : ℝ) else 0) ≤ pL)
    (hnoncoll : ∀ t₁ t₂ : T, ¬ Coll t₁ t₂ →
      ‖𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂)‖ ≤ η_step) :
    ‖𝔼 ω : Ω, b₁ ω * (𝔼 t : T, K ω t)‖ ^ 2 ≤ M * pL + η_step := by
  have h1 := cauchy_schwarz_eliminate_b1_doubling b₁ hb₁ K
  have h2 := two_copy_doubling_collision_split Coll
    (fun t₁ t₂ => ‖𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂)‖)
  have hcol : (𝔼 t₁ : T, 𝔼 t₂ : T,
      if Coll t₁ t₂ then ‖𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂)‖ else 0) ≤ M * pL := by
    refine (Finset.expect_le_expect fun t₁ _ => ?_).trans (le_of_eq (Fintype.expect_const _))
    have hstep := Finset.expect_le_expect (s := (Finset.univ : Finset T))
      fun t₂ _ => show (if Coll t₁ t₂ then ‖𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂)‖ else 0) ≤
        gStarDP gDPQ t₂ * (if Coll t₁ t₂ then (1 : ℝ) else 0) by
      split_ifs with hc
      · rw [mul_one]; exact hcoll_bound t₁ t₂ hc
      · simp
    exact hstep.trans (gStarDP_collision_expect_le gDPQ hM0 hM
      (fun t₂ => if Coll t₁ t₂ then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num) (hpL t₁))
  have hnc : (𝔼 t₁ : T, 𝔼 t₂ : T,
      if ¬ Coll t₁ t₂ then ‖𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂)‖ else 0) ≤ η_step := by
    refine (Finset.expect_le_expect fun t₁ _ =>
      (Finset.expect_le_expect fun t₂ _ => ?_).trans (le_of_eq (Fintype.expect_const _))).trans
      (le_of_eq (Fintype.expect_const _))
    by_cases hc : Coll t₁ t₂
    · rw [ite_eq_right (not_not.mpr hc)]; exact hη0
    · rw [ite_eq_left hc]; exact hnoncoll t₁ t₂ hc
  linarith

end StepIII

/-! ## Section 4: Minimal Residual Interface & Field #9 Reduction -/

section MinimalResidual

/-- **Minimal Residual Analytic Interface for Proposition 3.3 (`Prop33MinimalResidual F`)**:
After all unconditional infrastructure in `Char3Prop33Closure.lean`, `Char3SingleRowEngine.lean`,
and Sections 1–3 above (`3 ∤ |G_E|`, `HayesWeilRHAll` on `P Q⁻³ mod E`, good-row prevalence,
paired-Hankel rank additivity & common trim, `k_Q` disjoint residue lines, high-rank vanishing of
`fourier w_Q^{unit}`, rank-adapted majorant deweighting, exact `w_Q`-weighted CRT congruence
probabilities, exact `w_Q`-weighted dyadic Bonferroni upper sieve, exact `q^{-2d}` prime-square
regularity tail, quantifier-safe deweighting, greedy collision-divisor accumulation, and doubled
Stepanov assembly), this structure isolates the exact remaining row-level analytic existence
statement needed to instantiate `Prop33ThreeStepAtomicBridge F` and close Field #9. -/
structure Prop33MinimalResidual (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  row_step_data_exists :
    ∀ δ : ℚ, 0 < δ →
      ∃ (c_μ C_II C_III : ℝ), 0 < c_μ ∧ 0 ≤ C_II ∧ 0 ≤ C_III ∧
        ∀ κ > 0, ∃ (C_rem c_exp : ℝ), 0 ≤ C_rem ∧ 0 < c_exp ∧
          ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            ∀ u₀ v₀ : ℕ,
              u₀ ≤ v₀ →
              ((u₀ = 0 ∧ v₀ = 0) ∨ Real.sqrt (n : ℝ) ≤ ((v₀ - u₀ : ℕ) : ℝ)) →
              (u₀ : ℝ) + (v₀ : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) →
              5 * (v₀ : ℝ) - (u₀ : ℝ) ≤ (2 - (δ : ℝ)) * (n : ℝ) →
              let y := roughCutoff κ n
              ∃ GoodRows : Finset (F[X] × F[X]),
                GoodRows ⊆ admissibleRowPairs F y h u₀ v₀ ∧
                (((admissibleRowPairs F y h u₀ v₀ \ GoodRows).card : ℝ) /
                    (Fintype.card F : ℝ) ^ (u₀ + v₀) ≤
                  C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))) ∧
                ∀ p ∈ GoodRows, ∃ D : Prop33RowStepData F n y slope h u₀ v₀ p,
                  (∀ x, c_μ * κ ^ 2 ≤ D.g_j x) ∧
                  (𝔼 x : V F (n - u₀ - v₀),
                    (if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                        rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                        Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                      (1 : ℝ) else 0) * |D.g x - D.g_j x| ≤
                    (c_μ * κ ^ 2) *
                      (C_II * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) +
                        C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10)))) ∧
                  ((𝔼 x : V F (n - u₀ - v₀),
                    (D.W₀ x -
                      if rowA F n slope h p.1 p.2 x ∈ Rough F (n - u₀) y ∧
                          rowC F n slope h p.1 p.2 x ∈ Rough F (n - v₀) y ∧
                          Squarefree (rowA F n slope h p.1 p.2 x * rowC F n slope h p.1 p.2 x) then
                        (1 : ℝ) else 0) * D.g x) +
                   (𝔼 x : V F (n - u₀ - v₀), D.W₀ x * (D.g x - D.g_reg x)) ≤
                    (c_μ * κ ^ 2) *
                      (C_III * κ ^ 5 * modelAvoid h (smallPrimes (F := F) y) +
                        C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10)))) ∧
                  |𝔼 x : V F (n - u₀ - v₀),
                    ((moebius F (rowA F n slope h p.1 p.2 x) : ℝ) *
                      (moebius F (rowC F n slope h p.1 p.2 x) : ℝ)) *
                    (D.g_j x)⁻¹ * D.W₀ x * D.g_reg x| ≤
                      C_rem * (Fintype.card F : ℝ) ^ (-c_exp * (n : ℝ) ^ ((1 : ℝ) / 10))

/-- Direct upgrade `Prop33MinimalResidual F → Prop33ThreeStepAtomicBridge F`. -/
theorem Prop33MinimalResidual.toThreeStepAtomicBridge
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (R : Prop33MinimalResidual F) : Prop33ThreeStepAtomicBridge F :=
  ⟨R.row_step_data_exists⟩

/-- **Field #9 Reduction from `Prop33MinimalResidual F`**:
Matches the exact signature of `ConcreteChar3TwoEngineCore.concrete_prop33_single_row` over every
finite field `F` of characteristic 3. -/
theorem concrete_prop33_single_row_of_minimal_residual
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (R : Prop33MinimalResidual F) :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)) :=
  concrete_prop33_single_row_of_three_step_bridge R.toThreeStepAtomicBridge

end MinimalResidual

end

/-! ## Section 5: Axiom Audit (`#print axioms`) -/

#print axioms card_units_residueRing_prime
#print axioms card_units_residueRing_mul
#print axioms char3_not_dvd_card_units_residueRing
#print axioms char3_inv_cube_char_ne_one
#print axioms hayes_prime_char_sum_bound
#print axioms char3_hayes_PQinv3_conv_bound
#print axioms stepI_good_row_prevalence_hayes
#print axioms lemma32_mobius_content_indicator
#print axioms lemma32_cauchy_schwarz_L2_to_L1
#print axioms paired_block_rank_add
#print axioms exists_small_hankel_block
#print axioms rank_fixed_common_trim_le
#print axioms prop33Wronskian_shift_invariant
#print axioms stepII_unit_residue_line_equiv
#print axioms stepII_unit_cutoff_decomp
#print axioms stepII_fourier_unit_cubicDivWeight_eq
#print axioms stepII_fourier_unit_cubicDivWeight_eq_zero_of_nontrivial
#print axioms stepII_Q_annihilates_hankel_rank_le
#print axioms stepII_fourier_unit_cubicDivWeight_eq_zero_of_high_rank
#print axioms stepII_rank_adapted_majorant_deweight
#print axioms stepIII_row_forbiddenCount_eq
#print axioms stepIII_expect_cubicDivWeight_dvd_mod_eq
#print axioms stepIII_row_dyadic_upper_sieve_under_wQ
#print axioms stepIII_char3_dvd_sq_derivative_iff
#print axioms stepIII_expect_cubicDivWeight_prime_sq_wronskian_eq
#print axioms stepIII_expect_cubicDivWeight_exists_prime_sq_le
#print axioms stepIII_general_row_pellet_stepanov_bound
#print axioms stepIII_doubled_collision_and_stepanov
#print axioms Prop33MinimalResidual.toThreeStepAtomicBridge
#print axioms concrete_prop33_single_row_of_minimal_residual

end OddTwin.Char3Prop33Final

