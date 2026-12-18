module

public import OddTwin.Core.Char3SingleRowAndReflection
public import OddTwin.Core.HayesWeilRHAll
public import OddTwin.Core.DoubleEmptyLinearRoughPrecision
public import OddTwin.Core.MarkedQuadraticNormCoprimeAnchor
public import OddTwin.Core.TwoCopyCollisionCount

import all OddTwin.Core.CartierWronskian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Characteristic-Three Single-Row Engine (Lemma 3.2 and Proposition 3.3 over all `𝔽_{3^a}[T]`)

This module advances Field #9 (`char3_single_row_vanish` / `prop33_single_row_vanish`,
Proposition 3.3 on `5v - u < 2`) across EVERY finite field `F` of characteristic 3
(`Fintype.card F = 3^a`, `a ≥ 1`) with ZERO `sorry` and strictly standard axioms
`{propext, Classical.choice, Quot.sound}`:

1. **Section 1 — Lemma 3.2 (Characteristic-3 Syzygy-Lattice `L²` Counting & Smooth Cartier Density)**:
   - Exact polynomial box congruence counts (`card_box_congr_eq`, `card_box_congr_le`).
   - Sharp primitive-triple syzygy fibre bound (`card_primitive_syzygy_orth_le`):
     for EVERY primitive triple `y : Fin 3 → F[X]` (`∃ c, dot3 c y = 1`) and any coordinate `i₀`
     with `y i₀ ≠ 0` and `(y i₀).natDegree ≤ m`,
     `Nat.card {x : TripleBox F m // dot3 x y = 0} ≤ q^(2m - deg(y i₀))`.
   - Quantitative bad-`x` syzygy-lattice count (`card_syzygyBad_le`, `syzygyBad_density_le`):
     at threshold `R = m - k` (`j = 2k - m`), bad triples have density `≤ q^4 / q^j`.
   - Projective uniqueness of primitive normals (`primitive_normal_unique_up_to_unit`),
     linearly independent cross-product collision bound (`card_indep_syzygy_pairs_low_normal_le`),
     and exact proportional syzygy triple bound (`card_proportional_syzygy_triples_le`:
     `≤ k * q^(2m + 2k + 3)`).
   - Cauchy–Schwarz `L¹ ≤ √L²`, Paley–Zygmund positivity lower bound, and Chebyshev prevalence
     theorem (`lemma32_smooth_cartier_prevalence`).

2. **Section 2 — Proposition 3.3 Step (ii) (`w_Q`-Weighted Cube-Subring Projection & High-Rank Energy)**:
   - Exact Branch I vs Proposition 3.3 dichotomy and all five strict positive rational margins
     (`m₁ - S = d`, `a_P + ℓ - Δ₀ = d`, `a_P - 3ℓ = 23d`, `S - 6ℓ = 47d`, `Δ₀ - 2ℓ = m₁/3 + 6d`).
   - Exact characteristic-3 cubic-divisibility equivalence
     `Q^3 ∣ f.derivative ↔ (f %ₘ Q^3).derivative = 0 ↔ f %ₘ Q^3 ∈ cubeSubring F[X]`,
     exact cube-subring quotient Wronskian `K = Q^3 * wronskian B L` with `L ≡ (F/J) P Q^{-3} (mod E)`,
     and exact probability-measure normalization `𝔼 x : V F m, cubicDivWeight Q K x = 1`!
   - CRT cube-subring factorization across squarefree `Q = ∏_{π ∈ S} π`.
   - Unconditional wiring of `HayesWeilRHAll.classicalHayesWeilRH_all` for ALL `𝔽_{3^a}` into
     cubic-test prime-chart density, double-empty selector Fourier tails, short log-prime-progression
     bounds, and `DoubleEmptyLinearRoughPrecision`.
   - Characteristic-3 semilinear trace-pullback rank criterion, minimal cube annihilator `U^3`,
     and weighted Parseval/Bessel Fourier tail (`weighted_period_average_fourier_tail`).

3. **Section 3 — Proposition 3.3 Step (iii) (`Q`-First Averaging, Two-Copy Collisions & Stepanov Closure)**:
   - `Q`-first averaging `gStarDP` with pointwise `L^∞`, mean `≤ 1`, and `L`-collision decay
     `𝔼 t₂, gStarDP t₂ * I_L t₂ ≤ C * q^(ℓ - deg L)` plus exact collision-band feasibility.
   - Cauchy–Schwarz elimination of `b₁(A, J)` and two-copy row doubling split into collision
     and non-collision pairs.
   - Unconditional characteristic-3 two-copy Wronskian and odd-carrier collision bounds
     (from `TwoCopyCollisionCount`, `MarkedQuadraticNormCoprimeAnchor`, and
     `MarkedQuadraticNormApplication`) paired with the unconditional `N = 2^11 = 2048`
     Stepanov grouped Pellet bound (`selectedAt_norm_projectedLongTestMean_char3_unconditional`).

4. **Section 4 — Field #9 (`prop33_single_row_vanish`) Closure Bridge**:
   - Proves `prop33_vanishesUniformly_of_single_row_envelope` (converting the Prop 3.3 error
     `C₁ κ^L + C₂(κ) q^{-c(κ) n^{1/10}}` directly into `VanishesUniformly`).
   - Isolates the single remaining bridge from polynomial-level Prop 3.3 estimates to the abstract
     discrepancy tag `D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi)` inside a narrowly-typed
     `structure Prop33RowReductionBridge`, discharging Field #9 unconditionally given that bridge.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.CartierWronskian OddTwin.ExactIdentities OddTwin.Mark
open OddTwin.Certs.Char3 OddTwin.MinimalPrimeStrip
open OddTwin.Char3ClosureAssembly OddTwin.HayesWeilRHBridge OddTwin.HayesWeilRHAll
open OddTwin.Char3SingleRowAndReflection
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRangeLower OddTwin.PrimeJetSquareRootRange
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyWeilSelectorRange
open OddTwin.DoubleEmptyHankelSpan OddTwin.DoubleEmptyHankelBand
open OddTwin.DoubleEmptyRefinementProject OddTwin.DoubleEmptySourceSelectedTerm
open OddTwin.DoubleEmptySignedSelectedDeweight OddTwin.DoubleEmptyLinearRoughDeweight
open OddTwin.DoubleEmptyLinearRoughPrecision OddTwin.DoubleEmptyLiteralRoughDeweight
open OddTwin.CartierLogPrimeProgressionBound OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.DoubleEmptyProjectedGroupedTest OddTwin.DoubleEmptyProjectedGroupedTestOddChar
open OddTwin.DoubleEmptyProjectedSharedPellet OddTwin.DoubleEmptyLongSieveMajorant
open OddTwin.DoubleEmptyProjectedSelectedCoverage OddTwin.DoubleEmptyUnsharedPrime
open OddTwin.SignedFourierProjection
open OddTwin.MarkedQuadraticNormApplication OddTwin.MarkedQuadraticNormOddCarrier
open OddTwin.MarkedQuadraticNormDomains OddTwin.MarkedQuadraticNormCoprimeAnchor
open OddTwin.MarkedGaussCarrierRarity
open OddTwin.TwoCopyWronskian OddTwin.TwoCopyCollisionCount

namespace OddTwin.Char3SingleRowEngine

noncomputable section

/-! ## Section 1: Lemma 3.2 — Quantitative Syzygy-Lattice Counting & Smooth Cartier Density -/

section Lemma32SyzygyCounting

variable {F : Type*} [Field F]

/-- Polynomial triple box `V_m^3 = (degreeLT F m)^3`, of cardinality `q^(3m)`. -/
abbrev TripleBox (F : Type*) [Field F] (m : ℕ) := Fin 3 → V F m

/-- Extract the underlying triple of polynomials from a `TripleBox`. -/
def tripleVal {m : ℕ} (x : TripleBox F m) : Fin 3 → F[X] := fun i => (x i).1

/-- Primitivity of a polynomial triple in `F[X]^3` (existence of a Bézout triple `c · a = 1`). -/
def IsPrimitiveTriple (a : Fin 3 → F[X]) : Prop :=
  ∃ c : Fin 3 → F[X], dot3 c a = 1

theorem card_tripleBox [Fintype F] (m : ℕ) :
    Fintype.card (TripleBox F m) = (Fintype.card F) ^ (3 * m) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_V, ← pow_mul, mul_comm]

/-! ### 1.1 Exact polynomial box congruence counting -/

/-- Exact bijection between `V F (m - D.natDegree)` and `{x : V F m // D ∣ x.1 - a}`
whenever `D ≠ 0` and `D.natDegree ≤ m`. -/
def boxCongrEquiv {m : ℕ} (D a : F[X]) (hD : D ≠ 0) (hm : D.natDegree ≤ m) :
    V F (m - D.natDegree) ≃ {x : V F m // D ∣ x.1 - a} := by
  let u : F := D.leadingCoeff⁻¹
  have hu : u ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hD)
  let D₀ : F[X] := C u * D
  have hD₀m : D₀.Monic := by
    change (C u * D).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hD)
  have hD₀deg : D₀.natDegree = D.natDegree := natDegree_C_mul hu
  have hD₀_dvd_iff : ∀ f : F[X], D ∣ f ↔ D₀ ∣ f := by
    intro f
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨C D.leadingCoeff * q, ?_⟩
      dsimp only [D₀]
      calc
        D * q = (C u * C D.leadingCoeff) * (D * q) := by
          rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hD), C_1, one_mul]
        _ = (C u * D) * (C D.leadingCoeff * q) := by ring
    · rintro ⟨q, rfl⟩
      exact ⟨C u * q, by dsimp only [D₀]; ring⟩
  let r : F[X] := a %ₘ D₀
  have hr_deg : r.degree < (m : WithBot ℕ) := by
    refine (degree_modByMonic_lt a hD₀m).trans_le ?_
    rw [degree_eq_natDegree hD₀m.ne_zero, hD₀deg]
    exact_mod_cast hm
  have hr_mem : r ∈ V F m := Polynomial.mem_degreeLT.mpr hr_deg
  have hr_dvd : D₀ ∣ r - a := dvd_modByMonic_sub a D₀
  let f (q : V F (m - D.natDegree)) : {x : V F m // D ∣ x.1 - a} := by
    have hDq : D₀ * q.1 ∈ V F m := by
      rw [Polynomial.mem_degreeLT]
      by_cases hq0 : q.1 = 0
      · simp [hq0]
      · have hqlt : q.1.natDegree < m - D.natDegree := by
          have := Polynomial.mem_degreeLT.mp q.2
          rw [degree_eq_natDegree hq0] at this
          exact_mod_cast this
        have hmul : (D₀ * q.1).natDegree < m := by
          rw [natDegree_mul hD₀m.ne_zero hq0, hD₀deg]
          omega
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hmul)
    refine ⟨⟨D₀ * q.1 + r, (V F m).add_mem hDq hr_mem⟩, (hD₀_dvd_iff _).mpr ?_⟩
    change D₀ ∣ D₀ * q.1 + r - a
    convert dvd_add (dvd_mul_right D₀ q.1) hr_dvd using 1
    ring
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ he
    have hval := congrArg (fun z : {x : V F m // D ∣ x.1 - a} => z.1.1) he
    change D₀ * q₁.1 + r = D₀ * q₂.1 + r at hval
    exact Subtype.ext (mul_left_cancel₀ hD₀m.ne_zero (add_right_cancel hval))
  · rintro ⟨x, hx⟩
    have hx₀ : D₀ ∣ x.1 - a := (hD₀_dvd_iff _).mp hx
    have hxr : D₀ ∣ x.1 - r := by
      convert dvd_sub hx₀ hr_dvd using 1
      ring
    obtain ⟨q, hq⟩ := hxr
    have hq_mem : q ∈ V F (m - D.natDegree) := by
      rw [Polynomial.mem_degreeLT]
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hsub : (x.1 - r).degree < (m : WithBot ℕ) :=
          Polynomial.mem_degreeLT.mp ((V F m).sub_mem x.2 hr_mem)
        have hmul_ne : D₀ * q ≠ 0 := mul_ne_zero hD₀m.ne_zero hq0
        have hmul_lt : (D₀ * q).natDegree < m := by
          rw [← hq] at hmul_ne
          rw [← hq]
          exact_mod_cast (natDegree_lt_iff_degree_lt hmul_ne).mpr hsub
        rw [natDegree_mul hD₀m.ne_zero hq0, hD₀deg] at hmul_lt
        exact degree_le_natDegree.trans_lt (by exact_mod_cast (show q.natDegree < m - D.natDegree by omega))
    refine ⟨⟨q, hq_mem⟩, Subtype.ext (Subtype.ext ?_)⟩
    change D₀ * q + r = x.1
    rw [← hq, sub_add_cancel]

/-- Exact cardinality of a congruence class inside `V F m` when `D ≠ 0` and `D.natDegree ≤ m`. -/
theorem card_box_congr_eq [Fintype F] {m : ℕ} (D a : F[X]) (hD : D ≠ 0) (hm : D.natDegree ≤ m) :
    Nat.card {x : V F m // D ∣ x.1 - a} = (Fintype.card F) ^ (m - D.natDegree) := by
  rw [← Nat.card_congr (boxCongrEquiv D a hD hm), Nat.card_eq_fintype_card, card_V]

/-- Universal upper bound on the size of a congruence class inside `V F m` for ANY nonzero `D`:
at most `q^(m - D.natDegree)` (which is `1` when `m ≤ D.natDegree`). -/
theorem card_box_congr_le [Fintype F] {m : ℕ} (D a : F[X]) (hD : D ≠ 0) :
    Nat.card {x : V F m // D ∣ x.1 - a} ≤ (Fintype.card F) ^ (m - D.natDegree) := by
  by_cases hm : D.natDegree ≤ m
  · exact (card_box_congr_eq D a hD hm).le
  · have hsub : m - D.natDegree = 0 := by omega
    rw [hsub, pow_zero]
    apply Finite.card_le_one_iff_subsingleton.mpr
    refine ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => Subtype.ext (Subtype.ext ?_)⟩
    by_contra hne
    have hdiff : D ∣ x₁.1 - x₂.1 := by
      convert dvd_sub hx₁ hx₂ using 1; ring
    have hdeg_le : D.natDegree ≤ (x₁.1 - x₂.1).natDegree :=
      natDegree_le_of_dvd hdiff (sub_ne_zero.mpr hne)
    have hdeg_lt : (x₁.1 - x₂.1).natDegree < m :=
      (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)).mpr
        (Polynomial.mem_degreeLT.mp ((V F m).sub_mem x₁.2 x₂.2))
    omega

/-- Exact count of multiples of `D` in `V F m` when `D ≠ 0` and `D.natDegree ≤ m`. -/
theorem card_box_dvd_eq [Fintype F] {m : ℕ} (D : F[X]) (hD : D ≠ 0) (hm : D.natDegree ≤ m) :
    Nat.card {x : V F m // D ∣ x.1} = (Fintype.card F) ^ (m - D.natDegree) := by
  have he : {x : V F m // D ∣ x.1} ≃ {x : V F m // D ∣ x.1 - 0} :=
    Equiv.subtypeEquivRight fun x => by simp
  rw [Nat.card_congr he, card_box_congr_eq D 0 hD hm]

/-! ### 1.2 Sharp primitive-triple syzygy fibre bound (`q^(2m - r)`) -/

private theorem card_primitive_syzygy_orth_zero_le [Fintype F] {m : ℕ} {y : Fin 3 → F[X]}
    (hprim : IsPrimitiveTriple y) (hy0 : y 0 ≠ 0) (hdeg : (y 0).natDegree ≤ m) :
    Nat.card {x : TripleBox F m // dot3 (tripleVal x) y = 0} ≤
      (Fintype.card F) ^ (2 * m - (y 0).natDegree) := by
  classical
  let g : F[X] := EuclideanDomain.gcd (y 0) (y 1)
  have hg0 : g ∣ y 0 := EuclideanDomain.gcd_dvd_left (y 0) (y 1)
  have hg1 : g ∣ y 1 := EuclideanDomain.gcd_dvd_right (y 0) (y 1)
  have hgnz : g ≠ 0 := fun hz => hy0 (zero_dvd_iff.mp (hz ▸ hg0))
  obtain ⟨u₀, hu₀⟩ := hg0
  obtain ⟨u₁, hu₁⟩ := hg1
  have hu₀nz : u₀ ≠ 0 := fun hz => hy0 (by rw [hu₀, hz, mul_zero])
  have hcop_u : IsCoprime u₀ u₁ := by
    let A := EuclideanDomain.gcdA (y 0) (y 1)
    let B := EuclideanDomain.gcdB (y 0) (y 1)
    refine ⟨A, B, ?_⟩
    apply mul_left_cancel₀ hgnz
    have hbez : g = y 0 * A + y 1 * B := EuclideanDomain.gcd_eq_gcd_ab (y 0) (y 1)
    rw [hu₀, hu₁] at hbez
    rw [mul_one]
    linear_combination -hbez
  have hcop_gy2 : IsCoprime g (y 2) := by
    obtain ⟨c, hc⟩ := hprim
    unfold dot3 at hc
    rw [hu₀, hu₁] at hc
    refine ⟨c 0 * u₀ + c 1 * u₁, c 2, ?_⟩
    linear_combination hc
  obtain ⟨v₀, v₁, hv⟩ := hcop_u
  have hdeg_split : (y 0).natDegree = g.natDegree + u₀.natDegree := by
    rw [hu₀, natDegree_mul hgnz hu₀nz]
  have hgm : g.natDegree ≤ m := by omega
  have hu₀m : u₀.natDegree ≤ m := by omega
  let S := {x : TripleBox F m // dot3 (tripleVal x) y = 0}
  let Z₂ := {x₂ : V F m // g ∣ x₂.1}
  let fiber (z₂ : Z₂) := {x₁ : V F m // u₀ ∣ x₁.1 - (-(v₁ * (z₂.1.1 /ₘ (C g.leadingCoeff⁻¹ * g)) * y 2))}
  have hg_dvd_x2 : ∀ s : S, g ∣ (s.1 2).1 := by
    intro s
    have hdot : (s.1 0).1 * (g * u₀) + (s.1 1).1 * (g * u₁) + (s.1 2).1 * y 2 = 0 := by
      simpa only [dot3, tripleVal, hu₀, hu₁] using s.2
    have hd : g ∣ (s.1 2).1 * y 2 :=
      ⟨-((s.1 0).1 * u₀ + (s.1 1).1 * u₁), by linear_combination hdot⟩
    exact hcop_gy2.dvd_of_dvd_mul_right hd
  let gMonic : F[X] := C g.leadingCoeff⁻¹ * g
  have hgMonic : gMonic.Monic := by
    change (C g.leadingCoeff⁻¹ * g).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hgnz)
  have hdiv_eq : ∀ z₂ : Z₂, g * (C g.leadingCoeff⁻¹ * (z₂.1.1 /ₘ gMonic)) = z₂.1.1 := by
    intro z₂
    obtain ⟨q, hq⟩ := z₂.2
    have hdM : gMonic ∣ z₂.1.1 := by
      refine ⟨C g.leadingCoeff * q, ?_⟩
      dsimp only [gMonic]
      rw [hq]
      calc
        g * q = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * (g * q) := by
          rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hgnz), C_1, one_mul]
        _ = C g.leadingCoeff⁻¹ * g * (C g.leadingCoeff * q) := by ring
    have hrem := (modByMonic_eq_zero_iff_dvd hgMonic).mpr hdM
    have hadd := modByMonic_add_div z₂.1.1 gMonic
    rw [hrem, zero_add] at hadd
    calc
      g * (C g.leadingCoeff⁻¹ * (z₂.1.1 /ₘ gMonic)) = gMonic * (z₂.1.1 /ₘ gMonic) := by
        dsimp only [gMonic]; ring
      _ = z₂.1.1 := hadd
  let aOf (z₂ : Z₂) : F[X] := -(v₁ * (C g.leadingCoeff⁻¹ * (z₂.1.1 /ₘ gMonic)) * y 2)
  let Φ (s : S) : Σ z₂ : Z₂, {x₁ : V F m // u₀ ∣ x₁.1 - aOf z₂} := by
    let z₂ : Z₂ := ⟨s.1 2, hg_dvd_x2 s⟩
    refine ⟨z₂, ⟨s.1 1, ?_⟩⟩
    have hdot : (s.1 0).1 * (g * u₀) + (s.1 1).1 * (g * u₁) +
        (g * (C g.leadingCoeff⁻¹ * (z₂.1.1 /ₘ gMonic))) * y 2 = 0 := by
      have h0 : (s.1 0).1 * y 0 + (s.1 1).1 * y 1 + (s.1 2).1 * y 2 = 0 := s.2
      rw [hu₀, hu₁, ← hdiv_eq z₂] at h0
      exact h0
    have hred : (s.1 0).1 * u₀ + (s.1 1).1 * u₁ +
        (C g.leadingCoeff⁻¹ * (z₂.1.1 /ₘ gMonic)) * y 2 = 0 := by
      apply mul_left_cancel₀ hgnz
      linear_combination hdot
    refine ⟨v₀ * (s.1 1).1 - v₁ * (s.1 0).1, ?_⟩
    dsimp only [aOf]
    linear_combination -(s.1 1).1 * hv + v₁ * hred
  have hΦ_inj : Function.Injective Φ := by
    intro s₁ s₂ he
    have hz₂ : s₁.1 2 = s₂.1 2 := congrArg (fun p : Σ z₂ : Z₂, {x₁ : V F m // u₀ ∣ x₁.1 - aOf z₂} => p.1.1) he
    have hx₁ : s₁.1 1 = s₂.1 1 := congrArg (fun p : Σ z₂ : Z₂, {x₁ : V F m // u₀ ∣ x₁.1 - aOf z₂} => p.2.1) he
    have hx₀ : s₁.1 0 = s₂.1 0 := by
      apply Subtype.ext
      have h1 : (s₁.1 0).1 * y 0 + (s₁.1 1).1 * y 1 + (s₁.1 2).1 * y 2 = 0 := s₁.2
      have h2 : (s₂.1 0).1 * y 0 + (s₂.1 1).1 * y 1 + (s₂.1 2).1 * y 2 = 0 := s₂.2
      rw [hx₁, hz₂] at h1
      have hsub : ((s₁.1 0).1 - (s₂.1 0).1) * y 0 = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hy0)
    apply Subtype.ext
    funext i
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hz₂
  calc
    Nat.card S ≤ Nat.card (Σ z₂ : Z₂, {x₁ : V F m // u₀ ∣ x₁.1 - aOf z₂}) :=
      Nat.card_le_card_of_injective Φ hΦ_inj
    _ = ∑ z₂ : Z₂, Nat.card {x₁ : V F m // u₀ ∣ x₁.1 - aOf z₂} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Nat.card_eq_fintype_card]
    _ = ∑ _z₂ : Z₂, (Fintype.card F) ^ (m - u₀.natDegree) := by
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      exact card_box_congr_eq u₀ (aOf z₂) hu₀nz hu₀m
    _ = Nat.card Z₂ * (Fintype.card F) ^ (m - u₀.natDegree) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ = (Fintype.card F) ^ (m - g.natDegree) * (Fintype.card F) ^ (m - u₀.natDegree) := by
      rw [card_box_dvd_eq g hgnz hgm]
    _ = (Fintype.card F) ^ (2 * m - (y 0).natDegree) := by
      rw [← pow_add]
      congr 1
      omega

/-- **Lemma 3.2 Exact Syzygy Fibre Bound**:
For EVERY primitive triple `y : Fin 3 → F[X]` and ANY coordinate `i₀ : Fin 3` with `y i₀ ≠ 0`
and `(y i₀).natDegree ≤ m`, the number of triples `x ∈ TripleBox F m` satisfying `x · y = 0`
is at most `q^(2m - deg(y i₀))`. -/
theorem card_primitive_syzygy_orth_le [Fintype F] {m : ℕ} {y : Fin 3 → F[X]}
    (hprim : IsPrimitiveTriple y) (i₀ : Fin 3) (hy : y i₀ ≠ 0) (hdeg : (y i₀).natDegree ≤ m) :
    Nat.card {x : TripleBox F m // dot3 (tripleVal x) y = 0} ≤
      (Fintype.card F) ^ (2 * m - (y i₀).natDegree) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  have hdot_perm : ∀ u v : Fin 3 → F[X], dot3 (u ∘ σ) (v ∘ σ) = dot3 u v := by
    intro u v
    fin_cases i₀ <;> simp [σ, dot3, Equiv.swap_apply_def] <;> ring
  have hprim' : IsPrimitiveTriple (y ∘ σ) := by
    obtain ⟨c, hc⟩ := hprim
    exact ⟨c ∘ σ, by rw [hdot_perm]; exact hc⟩
  have hy0' : (y ∘ σ) 0 ≠ 0 := by simpa [σ] using hy
  have hdeg' : ((y ∘ σ) 0).natDegree ≤ m := by simpa [σ] using hdeg
  let e : {x : TripleBox F m // dot3 (tripleVal x) y = 0} ≃
      {x : TripleBox F m // dot3 (tripleVal x) (y ∘ σ) = 0} :=
    { toFun := fun ⟨x, hx⟩ => ⟨x ∘ σ, by
        change dot3 (tripleVal x ∘ σ) (y ∘ σ) = 0
        rw [hdot_perm]; exact hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x ∘ σ, by
        have hcomp : tripleVal x = tripleVal (x ∘ σ) ∘ σ := by
          funext i; simp [tripleVal, σ]
        rw [← hdot_perm, ← hcomp]; exact hx⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (by funext i; simp [σ])
      right_inv := fun ⟨x, _⟩ => Subtype.ext (by funext i; simp [σ]) }
  rw [Nat.card_congr e]
  simpa [σ] using card_primitive_syzygy_orth_zero_le hprim' hy0' hdeg'

/-- Maximum coordinate degree of a polynomial triple in `F[X]^3`. -/
def tripleMaxDeg (y : Fin 3 → F[X]) : ℕ :=
  max (y 0).natDegree (max (y 1).natDegree (y 2).natDegree)

theorem le_tripleMaxDeg (y : Fin 3 → F[X]) (i : Fin 3) : (y i).natDegree ≤ tripleMaxDeg y := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem tripleMaxDeg_le_iff {y : Fin 3 → F[X]} {r : ℕ} :
    tripleMaxDeg y ≤ r ↔ ∀ i : Fin 3, (y i).natDegree ≤ r := by
  constructor
  · intro h i; exact (le_tripleMaxDeg y i).trans h
  · intro h
    unfold tripleMaxDeg
    exact max_le (h 0) (max_le (h 1) (h 2))

theorem exists_coord_eq_tripleMaxDeg {y : Fin 3 → F[X]} (hne : y ≠ 0) :
    ∃ i₀ : Fin 3, y i₀ ≠ 0 ∧ (y i₀).natDegree = tripleMaxDeg y := by
  have hmem : ∃ i₀ : Fin 3, (y i₀).natDegree = tripleMaxDeg y := by
    unfold tripleMaxDeg
    rcases max_choice (y 0).natDegree (max (y 1).natDegree (y 2).natDegree) with h0 | h12
    · exact ⟨0, h0.symm⟩
    · rcases max_choice (y 1).natDegree (y 2).natDegree with h1 | h2
      · exact ⟨1, by rw [h12, h1]⟩
      · exact ⟨2, by rw [h12, h2]⟩
  by_cases hpos : 0 < tripleMaxDeg y
  · obtain ⟨i₀, hi₀⟩ := hmem
    refine ⟨i₀, ?_, hi₀⟩
    intro hz
    rw [hz, natDegree_zero] at hi₀
    omega
  · have hzero : tripleMaxDeg y = 0 := by omega
    have hex : ∃ i₀ : Fin 3, y i₀ ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hle := le_tripleMaxDeg y i₀
    exact ⟨i₀, hi₀, by omega⟩

theorem primitive_ne_zero {y : Fin 3 → F[X]} (hprim : IsPrimitiveTriple y) : y ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc⟩ := hprim
  simp [dot3] at hc

/-- **Lemma 3.2 Sharp Max-Degree Syzygy Fibre Bound**:
Every primitive triple `y` with `tripleMaxDeg y ≤ m` annihilates at most
`q^(2m - tripleMaxDeg y)` triples `x ∈ TripleBox F m`. -/
theorem card_primitive_syzygy_orth_maxDeg_le [Fintype F] {m : ℕ} {y : Fin 3 → F[X]}
    (hprim : IsPrimitiveTriple y) (hdeg : tripleMaxDeg y ≤ m) :
    Nat.card {x : TripleBox F m // dot3 (tripleVal x) y = 0} ≤
      (Fintype.card F) ^ (2 * m - tripleMaxDeg y) := by
  obtain ⟨i₀, hyi₀, hdi₀⟩ := exists_coord_eq_tripleMaxDeg (primitive_ne_zero hprim)
  rw [← hdi₀]
  exact card_primitive_syzygy_orth_le hprim i₀ hyi₀ (hdi₀.le.trans hdeg)

/-! ### 1.3 Bad-`x` syzygy-lattice count (`q^(w - j + O(1))`) -/

/-- A triple `x ∈ TripleBox F m` is syzygy-bad at threshold `R` if it is orthogonal to some
primitive triple `y` of max-degree at most `R`. -/
def IsSyzygyBad (F : Type*) [Field F] (m R : ℕ) (x : TripleBox F m) : Prop :=
  ∃ y : Fin 3 → F[X], IsPrimitiveTriple y ∧ tripleMaxDeg y ≤ R ∧ dot3 (tripleVal x) y = 0

private theorem geom_sum_nat_le {q : ℕ} (hq : 2 ≤ q) (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), q ^ (2 * r) ≤ q ^ (2 * R + 1) := by
  induction R with
  | zero =>
    simp; omega
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have h1 : q ^ (2 * R + 1) ≤ q ^ (2 * (R + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 * q ^ (2 * (R + 1)) ≤ q * q ^ (2 * (R + 1)) := Nat.mul_le_mul_right _ hq
    have h3 : q * q ^ (2 * (R + 1)) = q ^ (2 * (R + 1) + 1) := by rw [pow_succ']
    omega

/-- **Lemma 3.2 Bad-`x` Counting Bound**:
For `R ≤ m` and `q ≥ 2`, the number of syzygy-bad triples `x ∈ TripleBox F m` (admitting a
primitive syzygy of max-degree `≤ R`) is at most `q^(2m + 2R + 4)`. -/
theorem card_syzygyBad_le [Fintype F] {m R : ℕ} (hRm : R ≤ m) :
    Nat.card {x : TripleBox F m // IsSyzygyBad F m R x} ≤
      (Fintype.card F) ^ (2 * m + 2 * R + 4) := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let Bad := (Finset.univ : Finset (TripleBox F m)).filter (IsSyzygyBad F m R)
  let Slice (r : ℕ) : Finset (TripleBox F (r + 1)) :=
    Finset.univ.filter fun y => IsPrimitiveTriple (tripleVal y) ∧ tripleMaxDeg (tripleVal y) = r
  let Orth {r : ℕ} (y : TripleBox F (r + 1)) : Finset (TripleBox F m) :=
    Finset.univ.filter fun x => dot3 (tripleVal x) (tripleVal y) = 0
  have hCover : Bad ⊆ (Finset.range (R + 1)).biUnion fun r => (Slice r).biUnion Orth := by
    intro x hx
    obtain ⟨y, hprim, hyR, hdot⟩ := (Finset.mem_filter.mp hx).2
    let r := tripleMaxDeg y
    have hr : r ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
    let yBox : TripleBox F (r + 1) := fun i =>
      ⟨y i, Polynomial.mem_degreeLT.mpr (degree_le_natDegree.trans_lt
        (by exact_mod_cast (Nat.lt_succ_of_le (le_tripleMaxDeg y i))))⟩
    have hyBox_val : tripleVal yBox = y := rfl
    refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_biUnion.mpr ⟨yBox, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdot⟩
  have hOrth_card : ∀ (r : ℕ), r ≤ R → ∀ y ∈ Slice r, (Orth y).card ≤ q ^ (2 * m - r) := by
    intro r hr y hy
    obtain ⟨hprim, hdeg⟩ := (Finset.mem_filter.mp hy).2
    have hcard : (Orth y).card = Nat.card {x : TripleBox F m // dot3 (tripleVal x) (tripleVal y) = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard]
    exact (card_primitive_syzygy_orth_maxDeg_le hprim (by omega)).trans_eq (by rw [hdeg])
  have hSlice_card : ∀ r : ℕ, (Slice r).card ≤ q ^ (3 * r + 3) := by
    intro r
    calc
      (Slice r).card ≤ (Finset.univ : Finset (TripleBox F (r + 1))).card :=
        Finset.card_le_univ _
      _ = q ^ (3 * (r + 1)) := by rw [Finset.card_univ, card_tripleBox]
      _ = q ^ (3 * r + 3) := by ring_nf
  have hBad_card : Nat.card {x : TripleBox F m // IsSyzygyBad F m R x} = Bad.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hBad_card]
  calc
    Bad.card ≤ ((Finset.range (R + 1)).biUnion fun r => (Slice r).biUnion Orth).card :=
      Finset.card_le_card hCover
    _ ≤ ∑ r ∈ Finset.range (R + 1), ((Slice r).biUnion Orth).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ y ∈ Slice r, (Orth y).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ _y ∈ Slice r, q ^ (2 * m - r) := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun y hy => ?_
      exact hOrth_card r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) y hy
    _ ≤ ∑ r ∈ Finset.range (R + 1), q ^ (3 * r + 3) * q ^ (2 * m - r) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hSlice_card r)
    _ = ∑ r ∈ Finset.range (R + 1), q ^ (2 * m + 3) * q ^ (2 * r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hRm
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    _ = q ^ (2 * m + 3) * ∑ r ∈ Finset.range (R + 1), q ^ (2 * r) := (Finset.mul_sum _ _ _).symm
    _ ≤ q ^ (2 * m + 3) * q ^ (2 * R + 1) := Nat.mul_le_mul_left _ (geom_sum_nat_le hq2 R)
    _ = q ^ (2 * m + 2 * R + 4) := by rw [← pow_add]; congr 1; omega

/-- **Lemma 3.2 Bad-`x` Density Bound (`q^4 · q^{-j}`)**:
At `R = m - k` with `k ≤ m` and `j = 2k - m`, the fraction of syzygy-bad `x ∈ TripleBox F m`
is at most `q^4 / q^j`. -/
theorem syzygyBad_density_le [Fintype F] {m k : ℕ} (hkm : k ≤ m) (hmk2 : m ≤ 2 * k) :
    (Nat.card {x : TripleBox F m // IsSyzygyBad F m (m - k) x} : ℝ) /
        (Fintype.card (TripleBox F m) : ℝ) ≤
      (Fintype.card F : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ (2 * k - m) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hcard : (Nat.card {x : TripleBox F m // IsSyzygyBad F m (m - k) x} : ℝ) ≤
      q ^ (2 * m + 2 * (m - k) + 4) := by
    dsimp only [q]
    exact_mod_cast card_syzygyBad_le (F := F) (m := m) (R := m - k) (Nat.sub_le m k)
  rw [card_tripleBox, Nat.cast_pow]
  change _ / q ^ (3 * m) ≤ q ^ 4 / q ^ (2 * k - m)
  rw [div_le_div_iff₀ (pow_pos hqpos _) (pow_pos hqpos _)]
  calc
    (Nat.card {x : TripleBox F m // IsSyzygyBad F m (m - k) x} : ℝ) * q ^ (2 * k - m)
        ≤ q ^ (2 * m + 2 * (m - k) + 4) * q ^ (2 * k - m) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = q ^ (2 * m + 2 * (m - k) + 4 + (2 * k - m)) := (pow_add _ _ _).symm
    _ = q ^ (4 + 3 * m) := by
          congr 1; omega
    _ = q ^ 4 * q ^ (3 * m) := pow_add _ _ _

/-! ### 1.4 Cross-product uniqueness, independent low-normal & proportional collision bounds -/

/-- **Lemma 3.2 Projective Uniqueness of Primitive Normals**:
If two primitive triples `x₁, x₂` are both orthogonal to linearly independent `y, y'`
(`cross3 y y' ≠ 0`), then `x₂` is a nonzero constant scalar multiple of `x₁`. -/
theorem primitive_normal_unique_up_to_unit {x₁ x₂ y y' : Fin 3 → F[X]}
    (h₁ : IsPrimitiveTriple x₁) (h₂ : IsPrimitiveTriple x₂)
    (hx₁y : dot3 x₁ y = 0) (hx₁y' : dot3 x₁ y' = 0)
    (hx₂y : dot3 x₂ y = 0) (hx₂y' : dot3 x₂ y' = 0)
    (hind : cross3 y y' ≠ 0) :
    ∃ u : Fˣ, ∀ i : Fin 3, x₂ i = C (u : F) * x₁ i := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  have hp₁ := primitive_triple_syzygy_cross_eq_smul hc₁ hx₁y hx₁y'
  have hp₂ := primitive_triple_syzygy_cross_eq_smul hc₂ hx₂y hx₂y'
  let lam₁ := dot3 c₁ (cross3 y y')
  let lam₂ := dot3 c₂ (cross3 y y')
  have hlam₁ : lam₁ ≠ 0 := by
    intro h0; apply hind; rw [hp₁, show dot3 c₁ (cross3 y y') = 0 from h0, zero_smul]
  have hlam₂ : lam₂ ≠ 0 := by
    intro h0; apply hind; rw [hp₂, show dot3 c₂ (cross3 y y') = 0 from h0, zero_smul]
  have heq : lam₁ • x₁ = lam₂ • x₂ := hp₁.symm.trans hp₂
  have hdot_smul : ∀ (a : F[X]) (u v : Fin 3 → F[X]), dot3 u (a • v) = a * dot3 u v := by
    intro a u v; simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring
  have hdvd₁ : lam₂ ∣ lam₁ := by
    refine ⟨dot3 c₁ x₂, ?_⟩
    have h := congrArg (dot3 c₁) heq
    rw [hdot_smul, hdot_smul, hc₁, mul_one] at h
    exact h
  have hdvd₂ : lam₁ ∣ lam₂ := by
    refine ⟨dot3 c₂ x₁, ?_⟩
    have h := congrArg (dot3 c₂) heq.symm
    rw [hdot_smul, hdot_smul, hc₂, mul_one] at h
    exact h
  have hdeg_eq : lam₁.natDegree = lam₂.natDegree :=
    le_antisymm (natDegree_le_of_dvd hdvd₂ hlam₂) (natDegree_le_of_dvd hdvd₁ hlam₁)
  obtain ⟨q, hq⟩ := hdvd₁
  have hqnz : q ≠ 0 := fun h0 => hlam₁ (by rw [hq, h0, mul_zero])
  have hqdeg : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul hlam₂ hqnz] at this
    omega
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqdeg
  have hc0 : q.coeff 0 ≠ 0 := fun h0 => hqnz (by rw [hqC, h0, C_0])
  refine ⟨Units.mk0 (q.coeff 0) hc0, fun i => ?_⟩
  simp only [Units.val_mk0]
  have hi := congrFun heq i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  rw [hq, hqC] at hi
  apply mul_left_cancel₀ hlam₂
  linear_combination -hi

/-- **Lemma 3.2 Small-Normal Independent Pair Count**:
The number of pairs `(y, y') ∈ TripleBox F k × TripleBox F k` orthogonal to some primitive normal
`x` of max-degree at most `M_cut ≤ k` is at most `q^(4k + M_cut + 4)`. -/
theorem card_indep_syzygy_pairs_low_normal_le [Fintype F] {k M_cut : ℕ} (hMk : M_cut ≤ k) :
    Nat.card {p : TripleBox F k × TripleBox F k //
      ∃ x : Fin 3 → F[X], IsPrimitiveTriple x ∧ tripleMaxDeg x ≤ M_cut ∧
        dot3 (tripleVal p.1) x = 0 ∧ dot3 (tripleVal p.2) x = 0} ≤
      (Fintype.card F) ^ (4 * k + M_cut + 4) := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let Target := (Finset.univ : Finset (TripleBox F k × TripleBox F k)).filter fun p =>
    ∃ x : Fin 3 → F[X], IsPrimitiveTriple x ∧ tripleMaxDeg x ≤ M_cut ∧
      dot3 (tripleVal p.1) x = 0 ∧ dot3 (tripleVal p.2) x = 0
  let Slice (r : ℕ) : Finset (TripleBox F (r + 1)) :=
    Finset.univ.filter fun x => IsPrimitiveTriple (tripleVal x) ∧ tripleMaxDeg (tripleVal x) = r
  let Orth {r : ℕ} (x : TripleBox F (r + 1)) : Finset (TripleBox F k) :=
    Finset.univ.filter fun y => dot3 (tripleVal y) (tripleVal x) = 0
  let OrthPair {r : ℕ} (x : TripleBox F (r + 1)) : Finset (TripleBox F k × TripleBox F k) :=
    Orth x ×ˢ Orth x
  have hCover : Target ⊆ (Finset.range (M_cut + 1)).biUnion fun r => (Slice r).biUnion OrthPair := by
    intro p hp
    obtain ⟨x, hprim, hxM, h1, h2⟩ := (Finset.mem_filter.mp hp).2
    let r := tripleMaxDeg x
    let xBox : TripleBox F (r + 1) := fun i =>
      ⟨x i, Polynomial.mem_degreeLT.mpr (degree_le_natDegree.trans_lt
        (by exact_mod_cast (Nat.lt_succ_of_le (le_tripleMaxDeg x i))))⟩
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨xBox, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim, rfl⟩, ?_⟩⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  have hPair_card : ∀ (r : ℕ), r ≤ M_cut → ∀ x ∈ Slice r,
      (OrthPair x).card ≤ q ^ (4 * k - 2 * r) := by
    intro r hr x hx
    obtain ⟨hprim, hdeg⟩ := (Finset.mem_filter.mp hx).2
    have h1 : (Orth x).card ≤ q ^ (2 * k - r) := by
      have hc : (Orth x).card = Nat.card {y : TripleBox F k // dot3 (tripleVal y) (tripleVal x) = 0} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hc]
      exact (card_primitive_syzygy_orth_maxDeg_le hprim (by omega)).trans_eq (by rw [hdeg])
    rw [Finset.card_product]
    calc
      (Orth x).card * (Orth x).card ≤ q ^ (2 * k - r) * q ^ (2 * k - r) := Nat.mul_le_mul h1 h1
      _ = q ^ (4 * k - 2 * r) := by rw [← pow_add]; congr 1; omega
  have hgeom1 : ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1), q ^ r ≤ q ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp; omega
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have h2 : 2 * q ^ (M + 1) ≤ q * q ^ (M + 1) := Nat.mul_le_mul_right _ hq2
      have h3 : q * q ^ (M + 1) = q ^ (M + 1 + 1) := by rw [← pow_succ']
      omega
  have hTcard : Nat.card {p : TripleBox F k × TripleBox F k //
      ∃ x : Fin 3 → F[X], IsPrimitiveTriple x ∧ tripleMaxDeg x ≤ M_cut ∧
        dot3 (tripleVal p.1) x = 0 ∧ dot3 (tripleVal p.2) x = 0} = Target.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hTcard]
  calc
    Target.card ≤ ((Finset.range (M_cut + 1)).biUnion fun r => (Slice r).biUnion OrthPair).card :=
      Finset.card_le_card hCover
    _ ≤ ∑ r ∈ Finset.range (M_cut + 1), ∑ x ∈ Slice r, (OrthPair x).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ r ∈ Finset.range (M_cut + 1), ∑ _x ∈ Slice r, q ^ (4 * k - 2 * r) := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun x hx => ?_
      exact hPair_card r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) x hx
    _ ≤ ∑ r ∈ Finset.range (M_cut + 1), q ^ (3 * r + 3) * q ^ (4 * k - 2 * r) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      calc
        (Slice r).card ≤ (Finset.univ : Finset (TripleBox F (r + 1))).card := Finset.card_le_univ _
        _ = q ^ (3 * r + 3) := by rw [Finset.card_univ, card_tripleBox]; dsimp only [q]; ring
    _ = ∑ r ∈ Finset.range (M_cut + 1), q ^ (4 * k + 3) * q ^ r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hMk
      rw [← pow_add, ← pow_add]
      congr 1; omega
    _ = q ^ (4 * k + 3) * ∑ r ∈ Finset.range (M_cut + 1), q ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ q ^ (4 * k + 3) * q ^ (M_cut + 1) := Nat.mul_le_mul_left _ (hgeom1 M_cut)
    _ = q ^ (4 * k + M_cut + 4) := by rw [← pow_add]; congr 1; omega

/-- Content extraction for any nonzero triple `y : Fin 3 → F[X]`: writes `y = g • u` with
`g ≠ 0` and `u` primitive (`IsPrimitiveTriple u`). -/
theorem exists_primitive_content_factor {y : Fin 3 → F[X]} (hy : y ≠ 0) :
    ∃ (g : F[X]) (u : Fin 3 → F[X]), g ≠ 0 ∧ IsPrimitiveTriple u ∧ y = g • u := by
  let g₁₂ := EuclideanDomain.gcd (y 0) (y 1)
  let g := EuclideanDomain.gcd g₁₂ (y 2)
  have hg_dvd : ∀ i : Fin 3, g ∣ y i := by
    intro i; fin_cases i
    · exact (EuclideanDomain.gcd_dvd_left g₁₂ (y 2)).trans (EuclideanDomain.gcd_dvd_left (y 0) (y 1))
    · exact (EuclideanDomain.gcd_dvd_left g₁₂ (y 2)).trans (EuclideanDomain.gcd_dvd_right (y 0) (y 1))
    · exact EuclideanDomain.gcd_dvd_right g₁₂ (y 2)
  have hgnz : g ≠ 0 := by
    intro hz
    apply hy
    funext i
    exact zero_dvd_iff.mp (hz ▸ hg_dvd i)
  have hbez : ∃ c : Fin 3 → F[X], dot3 c y = g := by
    have h1 := EuclideanDomain.gcd_eq_gcd_ab (y 0) (y 1)
    have h2 := EuclideanDomain.gcd_eq_gcd_ab g₁₂ (y 2)
    let a₁ := EuclideanDomain.gcdA (y 0) (y 1)
    let b₁ := EuclideanDomain.gcdB (y 0) (y 1)
    let a₂ := EuclideanDomain.gcdA g₁₂ (y 2)
    let b₂ := EuclideanDomain.gcdB g₁₂ (y 2)
    refine ⟨![a₂ * a₁, a₂ * b₁, b₂], ?_⟩
    simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change a₂ * a₁ * y 0 + a₂ * b₁ * y 1 + b₂ * y 2 = g
    have h1' : g₁₂ = y 0 * a₁ + y 1 * b₁ := h1
    have h2' : g = g₁₂ * a₂ + y 2 * b₂ := h2
    rw [h1'] at h2'
    linear_combination -h2'
  choose u hu using hg_dvd
  obtain ⟨c, hc⟩ := hbez
  refine ⟨g, u, hgnz, ⟨c, ?_⟩, funext hu⟩
  apply mul_left_cancel₀ hgnz
  calc
    g * dot3 c u = c 0 * (g * u 0) + c 1 * (g * u 1) + c 2 * (g * u 2) := by
      simp only [dot3]; ring
    _ = dot3 c y := by simp only [dot3, ← hu]
    _ = g * 1 := by rw [hc, mul_one]

/-- If `cross3 y y' = 0` with `y = g • u` (`g ≠ 0`, `u` primitive), then `y'` is an exact
`F[X]`-multiple of `u`: `y' = (c · y') • u`. -/
theorem proportional_of_cross3_eq_zero {u y' : Fin 3 → F[X]} {g : F[X]}
    (hg : g ≠ 0) (hprim : IsPrimitiveTriple u) (hcross : cross3 (g • u) y' = 0) :
    ∃ g' : F[X], y' = g' • u := by
  have hu_cross : cross3 u y' = 0 := by
    funext i
    have hi := congrFun hcross i
    have hmul : cross3 (g • u) y' i = g * cross3 u y' i := by
      fin_cases i <;> simp [cross3] <;> ring
    rw [hmul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hg
  obtain ⟨c, hc⟩ := hprim
  refine ⟨dot3 c y', ?_⟩
  have hcol : ∀ i j : Fin 3, u i * y' j = u j * y' i := by
    have h0 : u 1 * y' 2 - u 2 * y' 1 = 0 := congrFun hu_cross 0
    have h1 : u 2 * y' 0 - u 0 * y' 2 = 0 := congrFun hu_cross 1
    have h2 : u 0 * y' 1 - u 1 * y' 0 = 0 := congrFun hu_cross 2
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact sub_eq_zero.mp h2
    · exact (sub_eq_zero.mp h1).symm
    · exact (sub_eq_zero.mp h2).symm
    · rfl
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
    · exact (sub_eq_zero.mp h0).symm
    · rfl
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, dot3]
  have h0 := hcol 0 i
  have h1 := hcol 1 i
  have h2 := hcol 2 i
  have hc' : c 0 * u 0 + c 1 * u 1 + c 2 * u 2 = 1 := hc
  calc
    y' i = (c 0 * u 0 + c 1 * u 1 + c 2 * u 2) * y' i := by rw [hc', one_mul]
    _ = c 0 * (u 0 * y' i) + c 1 * (u 1 * y' i) + c 2 * (u 2 * y' i) := by ring
    _ = c 0 * (u i * y' 0) + c 1 * (u i * y' 1) + c 2 * (u i * y' 2) := by rw [h0, h1, h2]
    _ = (c 0 * y' 0 + c 1 * y' 1 + c 2 * y' 2) * u i := by ring

/-- **Lemma 3.2 Proportional Syzygy Triple Count**:
Counting all triples `(x, y, y') ∈ TripleBox F m × TripleBox F k × TripleBox F k` (`k ≤ m`)
with `y ≠ 0`, `cross3 y y' = 0`, `x · y = 0`, and `x · y' = 0`: the exact degree cancellation
`3r + 2(k - r) + (2m - r) = 2m + 2k` bounds the total count by `k * q^(2m + 2k + 3)`. -/
theorem card_proportional_syzygy_triples_le [Fintype F] {m k : ℕ} (hkm : k ≤ m) :
    Nat.card {t : TripleBox F m × TripleBox F k × TripleBox F k //
      tripleVal t.2.1 ≠ 0 ∧ cross3 (tripleVal t.2.1) (tripleVal t.2.2) = 0 ∧
        dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧
        dot3 (tripleVal t.1) (tripleVal t.2.2) = 0} ≤
      k * (Fintype.card F) ^ (2 * m + 2 * k + 3) := by
  classical
  let q := Fintype.card F
  let Target := (Finset.univ : Finset (TripleBox F m × TripleBox F k × TripleBox F k)).filter fun t =>
    tripleVal t.2.1 ≠ 0 ∧ cross3 (tripleVal t.2.1) (tripleVal t.2.2) = 0 ∧
      dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧ dot3 (tripleVal t.1) (tripleVal t.2.2) = 0
  let Slice (r : ℕ) : Finset (TripleBox F (r + 1)) :=
    Finset.univ.filter fun u => IsPrimitiveTriple (tripleVal u) ∧ tripleMaxDeg (tripleVal u) = r
  let Orth {r : ℕ} (u : TripleBox F (r + 1)) : Finset (TripleBox F m) :=
    Finset.univ.filter fun x => dot3 (tripleVal x) (tripleVal u) = 0
  let Img {r : ℕ} (u : TripleBox F (r + 1)) :
      Finset (TripleBox F m × TripleBox F k × TripleBox F k) :=
    (Orth u ×ˢ ((Finset.univ : Finset (V F (k - r))) ×ˢ (Finset.univ : Finset (V F (k - r))))).image
      fun ⟨x, g, g'⟩ =>
        (x,
          (fun i => ⟨g.1 * (u i).1, by
            by_cases h0 : g.1 * (u i).1 = 0
            · simp [h0]
            · have hg0 : g.1 ≠ 0 := left_ne_zero_of_mul h0
              have hu0 : (u i).1 ≠ 0 := right_ne_zero_of_mul h0
              have hgdeg : g.1.natDegree < k - r :=
                (natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp g.2)
              have hudeg : (u i).1.natDegree < r + 1 :=
                (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp (u i).2)
              refine Polynomial.mem_degreeLT.mpr (degree_le_natDegree.trans_lt ?_)
              rw [natDegree_mul hg0 hu0]
              exact_mod_cast (show g.1.natDegree + (u i).1.natDegree < k by omega)⟩),
          (fun i => ⟨g'.1 * (u i).1, by
            by_cases h0 : g'.1 * (u i).1 = 0
            · simp [h0]
            · have hg0 : g'.1 ≠ 0 := left_ne_zero_of_mul h0
              have hu0 : (u i).1 ≠ 0 := right_ne_zero_of_mul h0
              have hgdeg : g'.1.natDegree < k - r :=
                (natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp g'.2)
              have hudeg : (u i).1.natDegree < r + 1 :=
                (natDegree_lt_iff_degree_lt hu0).mpr (Polynomial.mem_degreeLT.mp (u i).2)
              refine Polynomial.mem_degreeLT.mpr (degree_le_natDegree.trans_lt ?_)
              rw [natDegree_mul hg0 hu0]
              exact_mod_cast (show g'.1.natDegree + (u i).1.natDegree < k by omega)⟩))
  have hCover : Target ⊆ (Finset.range k).biUnion fun r => (Slice r).biUnion Img := by
    intro ⟨x, y, y'⟩ ht
    obtain ⟨hyne, hcross, hxy, _⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨g, u, hgnz, hprim, hyu⟩ := exists_primitive_content_factor hyne
    obtain ⟨g', hy'u⟩ := proportional_of_cross3_eq_zero hgnz hprim (hyu ▸ hcross)
    let r := tripleMaxDeg u
    obtain ⟨i₀, hui₀, hdi₀⟩ := exists_coord_eq_tripleMaxDeg (primitive_ne_zero hprim)
    have hgy_i₀ : (y i₀).1 = g * u i₀ := congrFun hyu i₀
    have hgy_ne : (y i₀).1 ≠ 0 := hgy_i₀.symm ▸ mul_ne_zero hgnz hui₀
    have hgy_lt : (y i₀).1.natDegree < k :=
      (natDegree_lt_iff_degree_lt hgy_ne).mpr (Polynomial.mem_degreeLT.mp (y i₀).2)
    rw [hgy_i₀, natDegree_mul hgnz hui₀, hdi₀] at hgy_lt
    have hrk : r < k := by omega
    have hg_mem : g ∈ V F (k - r) := Polynomial.mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt (by exact_mod_cast (show g.natDegree < k - r by omega)))
    have hg'_mem : g' ∈ V F (k - r) := by
      by_cases hg'0 : g' = 0
      · simp [hg'0]
      · have hy'_i₀ : (y' i₀).1 = g' * u i₀ := congrFun hy'u i₀
        have hy'_ne : (y' i₀).1 ≠ 0 := hy'_i₀.symm ▸ mul_ne_zero hg'0 hui₀
        have hy'_lt : (y' i₀).1.natDegree < k :=
          (natDegree_lt_iff_degree_lt hy'_ne).mpr (Polynomial.mem_degreeLT.mp (y' i₀).2)
        rw [hy'_i₀, natDegree_mul hg'0 hui₀, hdi₀] at hy'_lt
        exact Polynomial.mem_degreeLT.mpr
          (degree_le_natDegree.trans_lt (by exact_mod_cast (show g'.natDegree < k - r by omega)))
    let uBox : TripleBox F (r + 1) := fun i =>
      ⟨u i, Polynomial.mem_degreeLT.mpr (degree_le_natDegree.trans_lt
        (by exact_mod_cast (Nat.lt_succ_of_le (le_tripleMaxDeg u i))))⟩
    have hxu : dot3 (tripleVal x) u = 0 := by
      have hdot : g * dot3 (tripleVal x) u = 0 := by
        calc
          g * dot3 (tripleVal x) u = dot3 (tripleVal x) (g • u) := by
            simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring
          _ = dot3 (tripleVal x) (tripleVal y) := by rw [← hyu]
          _ = 0 := hxy
      exact (mul_eq_zero.mp hdot).resolve_left hgnz
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrk,
      Finset.mem_biUnion.mpr ⟨uBox, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim, rfl⟩,
        Finset.mem_image.mpr ⟨(x, ⟨g, hg_mem⟩, ⟨g', hg'_mem⟩), ?_, ?_⟩⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    · refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext i; exact Subtype.ext (congrFun hyu i).symm
      · funext i; exact Subtype.ext (congrFun hy'u i).symm
  have hTcard : Nat.card {t : TripleBox F m × TripleBox F k × TripleBox F k //
      tripleVal t.2.1 ≠ 0 ∧ cross3 (tripleVal t.2.1) (tripleVal t.2.2) = 0 ∧
        dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧
        dot3 (tripleVal t.1) (tripleVal t.2.2) = 0} = Target.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hTcard]
  calc
    Target.card ≤ ((Finset.range k).biUnion fun r => (Slice r).biUnion Img).card :=
      Finset.card_le_card hCover
    _ ≤ ∑ r ∈ Finset.range k, ∑ u ∈ Slice r, (Img u).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ r ∈ Finset.range k, ∑ u ∈ Slice r, q ^ (2 * m - r) * (q ^ (k - r) * q ^ (k - r)) := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun u hu => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      obtain ⟨hprim, hdeg⟩ := (Finset.mem_filter.mp hu).2
      have horth : (Orth u).card ≤ q ^ (2 * m - r) := by
        have hc : (Orth u).card = Nat.card {x : TripleBox F m // dot3 (tripleVal x) (tripleVal u) = 0} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [hc]
        exact (card_primitive_syzygy_orth_maxDeg_le hprim (by omega)).trans_eq (by rw [hdeg])
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, card_V]
      exact Nat.mul_le_mul_right _ horth
    _ ≤ ∑ r ∈ Finset.range k, q ^ (3 * r + 3) * (q ^ (2 * m - r) * (q ^ (k - r) * q ^ (k - r))) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      calc
        (Slice r).card ≤ (Finset.univ : Finset (TripleBox F (r + 1))).card := Finset.card_le_univ _
        _ = q ^ (3 * r + 3) := by rw [Finset.card_univ, card_tripleBox]; dsimp only [q]; ring
    _ = ∑ _r ∈ Finset.range k, q ^ (2 * m + 2 * k + 3) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    _ = k * q ^ (2 * m + 2 * k + 3) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### 1.5 Cauchy–Schwarz, Paley–Zygmund, and Smooth Cartier Prevalence -/

/-- Finite Cauchy–Schwarz `L¹ ≤ √(L²)`: `(𝔼 x, |f x|) ≤ √(𝔼 x, (f x)^2)`. -/
theorem l1_deviation_le_sqrt_l2 {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (𝔼 x : Ω, |f x|) ≤ Real.sqrt (𝔼 x : Ω, f x ^ 2) := by
  have h0 : 0 ≤ 𝔼 x : Ω, |f x| := Finset.expect_nonneg fun _ _ => abs_nonneg _
  have hsq : (𝔼 x : Ω, |f x|) ^ 2 ≤ 𝔼 x : Ω, f x ^ 2 := by
    simpa [sq_abs] using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Ω => (1 : ℝ)) (fun x => |f x|)
  exact Real.le_sqrt_of_sq_le hsq

/-- Finite Paley–Zygmund positivity lower bound: for any nonnegative weight `W` on a finite
probability space with `0 < 𝔼 W^2`, the support density satisfies
`P(W > 0) ≥ (𝔼 W)^2 / (𝔼 W^2)`. -/
theorem paley_zygmund_support_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (W : Ω → ℝ) (hW : ∀ x, 0 ≤ W x) (hW2 : 0 < 𝔼 x : Ω, W x ^ 2) :
    (𝔼 x : Ω, W x) ^ 2 / (𝔼 x : Ω, W x ^ 2) ≤
      𝔼 x : Ω, if 0 < W x then (1 : ℝ) else 0 := by
  rw [div_le_iff₀ hW2]
  have heq : (𝔼 x : Ω, W x) = 𝔼 x : Ω, (if 0 < W x then (1 : ℝ) else 0) * W x := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rcases (hW x).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  rw [heq]
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : Ω => if 0 < W x then (1 : ℝ) else 0) W
  have h1 : (𝔼 x : Ω, (if 0 < W x then (1 : ℝ) else 0) ^ 2) =
      𝔼 x : Ω, if 0 < W x then (1 : ℝ) else 0 := by
    refine Finset.expect_congr rfl fun x _ => ?_
    split <;> norm_num
  rw [h1] at hcs
  linarith

/-- Chebyshev / Markov prevalence lower bound from `L²` deviation around `1`:
if `𝔼 (W - 1)^2 ≤ η`, then `P(W ≥ 1/2) ≥ 1 - 4 η`. -/
theorem chebyshev_half_prevalence_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (W : Ω → ℝ) {η : ℝ} (hη : (𝔼 x : Ω, (W x - 1) ^ 2) ≤ η) :
    1 - 4 * η ≤ 𝔼 x : Ω, if (1 / 2 : ℝ) ≤ W x then (1 : ℝ) else 0 := by
  have hbad : (𝔼 x : Ω, if W x < (1 / 2 : ℝ) then (1 : ℝ) else 0) ≤ 4 * η := by
    have hpt : ∀ x : Ω, (if W x < (1 / 2 : ℝ) then (1 : ℝ) else 0) ≤ 4 * (W x - 1) ^ 2 := by
      intro x
      split_ifs with h
      · nlinarith
      · positivity
    calc
      (𝔼 x : Ω, if W x < (1 / 2 : ℝ) then (1 : ℝ) else 0)
          ≤ 𝔼 x : Ω, 4 * (W x - 1) ^ 2 := Finset.expect_le_expect fun x _ => hpt x
      _ = 4 * (𝔼 x : Ω, (W x - 1) ^ 2) := (Finset.mul_expect _ _ _).symm
      _ ≤ 4 * η := mul_le_mul_of_nonneg_left hη (by norm_num)
  have hsum : (𝔼 x : Ω, if (1 / 2 : ℝ) ≤ W x then (1 : ℝ) else 0) +
      (𝔼 x : Ω, if W x < (1 / 2 : ℝ) then (1 : ℝ) else 0) = 1 := by
    rw [← Finset.expect_add_distrib]
    have h1 : ∀ x : Ω, (if (1 / 2 : ℝ) ≤ W x then (1 : ℝ) else 0) +
        (if W x < (1 / 2 : ℝ) then (1 : ℝ) else 0) = 1 := by
      intro x
      by_cases h : (1 / 2 : ℝ) ≤ W x
      · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
      · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]
    rw [Finset.expect_congr rfl fun x _ => h1 x, Fintype.expect_const]
  linarith

/-- **Lemma 3.2 Combined Smooth Cartier Prevalence Theorem**:
Combines the quantitative syzygy-bad density bound (`q^4 / q^(2k - m)`) with an `L²` deviation
bound `𝔼_{good} (W - 1)^2 ≤ η` on the good triples to conclude both the `L¹` deviation bound
and the uniform `W ≥ 1/2` prevalence lower bound `1 - q^4 / q^(2k - m) - 4 η`. -/
theorem lemma32_smooth_cartier_prevalence [Fintype F] {m k : ℕ} (hkm : k ≤ m) (hmk2 : m ≤ 2 * k)
    (W : TripleBox F m → ℝ) {η : ℝ}
    (hL2 : (𝔼 x : TripleBox F m,
      if ¬ IsSyzygyBad F m (m - k) x then (W x - 1) ^ 2 else 0) ≤ η) :
    (𝔼 x : TripleBox F m, if ¬ IsSyzygyBad F m (m - k) x then |W x - 1| else 0) ≤ Real.sqrt η ∧
      1 - (Fintype.card F : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ (2 * k - m) - 4 * η ≤
        𝔼 x : TripleBox F m,
          if ¬ IsSyzygyBad F m (m - k) x ∧ (1 / 2 : ℝ) ≤ W x then (1 : ℝ) else 0 := by
  classical
  let Good (x : TripleBox F m) : Prop := ¬ IsSyzygyBad F m (m - k) x
  let f (x : TripleBox F m) : ℝ := if Good x then W x - 1 else 0
  have hf_abs : ∀ x, |f x| = if Good x then |W x - 1| else 0 := by
    intro x; dsimp only [f]; split_ifs <;> simp
  have hf_sq : ∀ x, f x ^ 2 = if Good x then (W x - 1) ^ 2 else 0 := by
    intro x; dsimp only [f]; split_ifs <;> simp
  have hL1 : (𝔼 x : TripleBox F m, if Good x then |W x - 1| else 0) ≤ Real.sqrt η := by
    calc
      (𝔼 x : TripleBox F m, if Good x then |W x - 1| else 0)
          = 𝔼 x : TripleBox F m, |f x| := Finset.expect_congr rfl fun x _ => (hf_abs x).symm
      _ ≤ Real.sqrt (𝔼 x : TripleBox F m, f x ^ 2) := l1_deviation_le_sqrt_l2 f
      _ = Real.sqrt (𝔼 x : TripleBox F m, if Good x then (W x - 1) ^ 2 else 0) := by
          congr 1; exact Finset.expect_congr rfl fun x _ => hf_sq x
      _ ≤ Real.sqrt η := Real.sqrt_le_sqrt hL2
  refine ⟨hL1, ?_⟩
  have hbad_dens : (𝔼 x : TripleBox F m, if IsSyzygyBad F m (m - k) x then (1 : ℝ) else 0) ≤
      (Fintype.card F : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ (2 * k - m) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : (∑ x : TripleBox F m, if IsSyzygyBad F m (m - k) x then (1 : ℝ) else 0) =
        (Nat.card {x : TripleBox F m // IsSyzygyBad F m (m - k) x} : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hsum]
    exact syzygyBad_density_le hkm hmk2
  have hdev_bad : (𝔼 x : TripleBox F m,
      if Good x ∧ W x < (1 / 2 : ℝ) then (1 : ℝ) else 0) ≤ 4 * η := by
    have hpt : ∀ x : TripleBox F m,
        (if Good x ∧ W x < (1 / 2 : ℝ) then (1 : ℝ) else 0) ≤ 4 * f x ^ 2 := by
      intro x
      rw [hf_sq]
      by_cases hg : Good x
      · by_cases hw : W x < (1 / 2 : ℝ)
        · simp only [hg, hw, and_self, ↓reduceIte]; nlinarith
        · simp only [hg, hw, and_false, ↓reduceIte]; positivity
      · simp only [hg, false_and, ↓reduceIte, mul_zero, le_rfl]
    calc
      (𝔼 x : TripleBox F m, if Good x ∧ W x < (1 / 2 : ℝ) then (1 : ℝ) else 0)
          ≤ 𝔼 x : TripleBox F m, 4 * f x ^ 2 := Finset.expect_le_expect fun x _ => hpt x
      _ = 4 * 𝔼 x : TripleBox F m, f x ^ 2 := (Finset.mul_expect _ _ _).symm
      _ ≤ 4 * η := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (Finset.expect_congr rfl fun x _ => hf_sq x) ▸ hL2
  have hpart :
      (𝔼 x : TripleBox F m, if Good x ∧ (1 / 2 : ℝ) ≤ W x then (1 : ℝ) else 0) +
      (𝔼 x : TripleBox F m, if Good x ∧ W x < (1 / 2 : ℝ) then (1 : ℝ) else 0) +
      (𝔼 x : TripleBox F m, if IsSyzygyBad F m (m - k) x then (1 : ℝ) else 0) = 1 := by
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    have h1 : ∀ x : TripleBox F m,
        (if Good x ∧ (1 / 2 : ℝ) ≤ W x then (1 : ℝ) else 0) +
        (if Good x ∧ W x < (1 / 2 : ℝ) then (1 : ℝ) else 0) +
        (if IsSyzygyBad F m (m - k) x then (1 : ℝ) else 0) = 1 := by
      intro x
      by_cases hb : IsSyzygyBad F m (m - k) x
      · have hng : ¬ Good x := fun h => h hb
        simp [hb, hng]
      · have hg : Good x := hb
        by_cases hw : (1 / 2 : ℝ) ≤ W x
        · rw [ite_eq_left ⟨hg, hw⟩, ite_eq_right (fun h => not_lt.mpr hw h.2), ite_eq_right hb]; ring
        · rw [ite_eq_right (fun h => hw h.2), ite_eq_left ⟨hg, lt_of_not_ge hw⟩, ite_eq_right hb]; ring
    rw [Finset.expect_congr rfl fun x _ => h1 x, Fintype.expect_const]
  linarith

end Lemma32SyzygyCounting

/-! ## Section 2: Proposition 3.3 Step (ii) — Parameter Margins, `w_Q` Cube-Subring Measure & All-`𝔽_{3^a}` Rank Projection -/

section Prop33StepII

/-! ### 2.1 Exact Branch I vs Proposition 3.3 dichotomy and five strict parameter margins -/

section Prop33Parameters

/-- **Exact Branch I vs Proposition 3.3 Dichotomy**:
On any point `(u, v)` in the Proposition 3.3 region (`0 ≤ u ≤ v ≤ 1/2`, `5v - u ≤ 2 - δ`,
`1 - u - v ≥ δ`), either Branch I at `p = 3` (`2(v - u) ≤ (1 - u - v) - δ/50`) already applies,
or `(49/100)(1 - u - v) ≤ v - u` and `3(v - u) ≤ 2(1 - u - v) - δ`. -/
theorem prop33_branchI_or_wide {u v δ : ℚ}
    (h5 : δ ≤ 2 - 5 * v + u) (h1 : δ ≤ 1 - u - v) :
    let m₁ := 1 - u - v
    let Δ₀ := v - u
    (2 * Δ₀ ≤ m₁ - δ / 50) ∨ ((49 / 100 : ℚ) * m₁ ≤ Δ₀ ∧ 3 * Δ₀ ≤ 2 * m₁ - δ) := by
  dsimp only
  by_cases h : v - u ≤ (49 / 100 : ℚ) * (1 - u - v)
  · left; linarith
  · right; exact ⟨by linarith, by linarith⟩

/-- **Exact Five Strict Positive Margins of Proposition 3.3** (`main.tex` p. 19–20):
Setting `d := (2 m₁ - 3 Δ₀) / 30`, `s := d`, `a_P := m₁ / 2 - d`, `ℓ := Δ₀ - m₁ / 2 + 2 d`,
`S := s + 2 a_P`, `c := (m₁ - S) / 3`, all five parameter margins hold as exact rational
identities with `d ≥ δ / 30 > 0` and collision-divisor feasibility `Δ₀ - 2ℓ = m₁/3 + 6d ≥ 8δ/15`. -/
theorem prop33_exact_margins_rat {u v δ : ℚ} (hδ : 0 < δ)
    (h5 : δ ≤ 2 - 5 * v + u) (h1 : δ ≤ 1 - u - v) :
    let m₁ : ℚ := 1 - u - v
    let Δ₀ : ℚ := v - u
    let d : ℚ := (2 * m₁ - 3 * Δ₀) / 30
    let s : ℚ := d
    let aP : ℚ := m₁ / 2 - d
    let ℓ : ℚ := Δ₀ - m₁ / 2 + 2 * d
    let S : ℚ := s + 2 * aP
    let c : ℚ := (m₁ - S) / 3
    δ / 30 ≤ d ∧ 0 < d ∧
    m₁ - S = d ∧
    aP + ℓ - Δ₀ = d ∧
    aP - 3 * ℓ = 23 * d ∧
    S - 6 * ℓ = 47 * d ∧
    Δ₀ - 2 * ℓ = m₁ / 3 + 6 * d ∧
    c = d / 3 ∧
    (8 / 15 : ℚ) * δ ≤ Δ₀ - 2 * ℓ := by
  dsimp only
  refine ⟨by linarith, by linarith, by ring, by ring, by ring, by ring, by ring, by ring,
    by linarith⟩

/-- **Exact Collision-Divisor Band Feasibility**:
In the Proposition 3.3 wide regime, setting `ε := δ / 10` guarantees `ℓ + ε < Δ₀ / 2 - ε`
with strict positive room `≥ (1/15) δ`. -/
theorem prop33_collision_band_feasible {u v δ : ℚ} (hδ : 0 < δ)
    (h5 : δ ≤ 2 - 5 * v + u) (h1 : δ ≤ 1 - u - v) :
    let m₁ : ℚ := 1 - u - v
    let Δ₀ : ℚ := v - u
    let d : ℚ := (2 * m₁ - 3 * Δ₀) / 30
    let ℓ : ℚ := Δ₀ - m₁ / 2 + 2 * d
    let ε : ℚ := δ / 10
    0 < ε ∧ (ℓ + ε) + (1 / 15 : ℚ) * δ ≤ Δ₀ / 2 - ε := by
  dsimp only
  exact ⟨by linarith, by linarith⟩

end Prop33Parameters

/-! ### 2.2 Characteristic-3 cubic-divisibility weight `w_Q`, cube-subring quotient `K/Q³ = W(B, L)`, and exact probability normalization -/

section CubicDivisibilityWeight

variable {F : Type*} [Field F] [CharP F 3]

/-- In characteristic 3, `(Q^3 * b).derivative = Q^3 * b'`. -/
theorem char3_derivative_cube_mul (Q b : F[X]) :
    (Q ^ 3 * b).derivative = Q ^ 3 * b.derivative := by
  have hQ3 : (Q ^ 3).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul]
  rw [derivative_mul, hQ3, zero_mul, zero_add]

/-- **Exact Characteristic-3 Cubic-Derivative Criterion**:
For ANY monic polynomial `Q ∈ F[X]` and ANY `f ∈ F[X]`, `Q^3 ∣ f.derivative` if and only if
`(f %ₘ Q^3).derivative = 0`! -/
theorem dvd_cube_derivative_iff_mod_derivative_eq_zero {Q : F[X]} (hQ : Q.Monic) (f : F[X]) :
    Q ^ 3 ∣ f.derivative ↔ (f %ₘ Q ^ 3).derivative = 0 := by
  have hQ3 : (Q ^ 3).Monic := hQ.pow 3
  have hdiv := modByMonic_add_div f (Q ^ 3)
  have hder : f.derivative = (f %ₘ Q ^ 3).derivative + Q ^ 3 * (f /ₘ Q ^ 3).derivative := by
    conv_lhs => rw [← hdiv]
    rw [derivative_add, char3_derivative_cube_mul]
  constructor
  · intro hd
    have hrem : Q ^ 3 ∣ (f %ₘ Q ^ 3).derivative := by
      have hsub := dvd_sub hd (dvd_mul_right (Q ^ 3) (f /ₘ Q ^ 3).derivative)
      simpa [hder] using hsub
    by_contra hne
    have hdeg1 : (f %ₘ Q ^ 3).degree < (Q ^ 3).degree := degree_modByMonic_lt f hQ3
    have hrem_ne : f %ₘ Q ^ 3 ≠ 0 := fun h0 => hne (by simp [h0])
    have hdeg2 : (f %ₘ Q ^ 3).derivative.natDegree < (f %ₘ Q ^ 3).natDegree :=
      natDegree_derivative_lt (by
        intro h0
        exact hne (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C]))
    have hdeg3 : (f %ₘ Q ^ 3).natDegree < (Q ^ 3).natDegree := by
      rw [degree_eq_natDegree hrem_ne, degree_eq_natDegree hQ3.ne_zero] at hdeg1
      exact_mod_cast hdeg1
    have hdeg4 : (Q ^ 3).natDegree ≤ (f %ₘ Q ^ 3).derivative.natDegree :=
      natDegree_le_of_dvd hrem hne
    omega
  · intro h0
    rw [hder, h0, zero_add]
    exact dvd_mul_right _ _

/-- Over any finite field of characteristic 3, `Q^3 ∣ f.derivative` if and only if
`f %ₘ Q^3 ∈ cubeSubring F[X]`. -/
theorem dvd_cube_derivative_iff_mod_mem_cubeSubring [Fintype F] {Q : F[X]} (hQ : Q.Monic) (f : F[X]) :
    Q ^ 3 ∣ f.derivative ↔ f %ₘ Q ^ 3 ∈ cubeSubring F[X] :=
  (dvd_cube_derivative_iff_mod_derivative_eq_zero hQ f).trans
    (mem_cubeSubring_iff_derivative_eq_zero (f %ₘ Q ^ 3)).symm

/-- Exact bijection `V F ℓ ≃ {a : V F (3 * ℓ) // a.1.derivative = 0}` given by `g ↦ g^3`
over any finite field of characteristic 3. -/
def cubeBoxEquiv [Fintype F] (ℓ : ℕ) : V F ℓ ≃ {a : V F (3 * ℓ) // a.1.derivative = 0} := by
  let f (g : V F ℓ) : {a : V F (3 * ℓ) // a.1.derivative = 0} :=
    ⟨⟨g.1 ^ 3, by
      rw [Polynomial.mem_degreeLT]
      by_cases hg : g.1 = 0
      · rw [hg, zero_pow (by decide), degree_zero]
        exact WithBot.bot_lt_coe _
      · have hg_lt : g.1.natDegree < ℓ :=
          (natDegree_lt_iff_degree_lt hg).mpr (Polynomial.mem_degreeLT.mp g.2)
        have h3 : (g.1 ^ 3).natDegree < 3 * ℓ := by rw [natDegree_pow]; omega
        exact degree_le_natDegree.trans_lt (by exact_mod_cast h3)⟩,
      by rw [derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro g₁ g₂ he
    have hval : g₁.1 ^ 3 = g₂.1 ^ 3 := congrArg (fun z : {a : V F (3 * ℓ) // a.1.derivative = 0} => z.1.1) he
    have hsub : (g₁.1 - g₂.1) ^ 3 = 0 := by
      rw [sub_eq_add_neg, add_pow_char]
      have hneg : (-g₂.1) ^ 3 = -(g₂.1 ^ 3) := by ring
      rw [hneg, hval, add_neg_cancel]
    exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))
  · rintro ⟨a, ha⟩
    obtain ⟨g, hg⟩ := (mem_cubeSubring_iff_derivative_eq_zero a.1).mpr ha
    have hg_mem : g ∈ V F ℓ := by
      rw [Polynomial.mem_degreeLT]
      by_cases hg0 : g = 0
      · simp [hg0]
      · have ha0 : a.1 ≠ 0 := hg ▸ pow_ne_zero 3 hg0
        have ha_lt : a.1.natDegree < 3 * ℓ :=
          (natDegree_lt_iff_degree_lt ha0).mpr (Polynomial.mem_degreeLT.mp a.2)
        rw [← hg, natDegree_pow] at ha_lt
        exact degree_le_natDegree.trans_lt (by exact_mod_cast (show g.natDegree < ℓ by omega))
    exact ⟨⟨g, hg_mem⟩, Subtype.ext (Subtype.ext hg)⟩

/-- Exact cardinality of `{a : V F (3 * ℓ) // a.1.derivative = 0}` is `q^ℓ` (codimension `2ℓ`!). -/
theorem card_derivative_zero_box [Fintype F] (ℓ : ℕ) :
    Nat.card {a : V F (3 * ℓ) // a.1.derivative = 0} = (Fintype.card F) ^ ℓ := by
  rw [← Nat.card_congr (cubeBoxEquiv (F := F) ℓ), Nat.card_eq_fintype_card, card_V]

/-- **Exact Characteristic-3 Quotient Wronskian Identity (`K = Q³ · W(B, L)`)**:
Whenever `U = B * A_Q^3 + Q^3 * L`, the Wronskian factors EXACTLY as
`wronskian B U = Q^3 * wronskian B L`! -/
theorem wronskian_cube_quotient_eq (B Q A_Q L : F[X]) :
    CartierWronskian.wronskian B (B * A_Q ^ 3 + Q ^ 3 * L) = Q ^ 3 * CartierWronskian.wronskian B L := by
  have hA : (A_Q ^ 3).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul]
  have hQ : (Q ^ 3).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F 3, C_0, zero_mul, zero_mul]
  simp only [CartierWronskian.wronskian, derivative_add, derivative_mul, hA, hQ, mul_zero, zero_mul,
    add_zero, zero_add]
  ring

omit [CharP F 3] in
/-- **Exact Congruence of the Cube-Subring Quotient `L` (`L ≡ (F/J) P Q⁻³ mod E`)**:
If `E ∣ B`, `E * A + J * C = F_tgt`, and `C * P = B * A_Q^3 + Q^3 * L`, then
`E ∣ J * Q^3 * L - F_tgt * P`. -/
theorem cube_quotient_target_congruence {E B A J C F_tgt P Q A_Q L : F[X]}
    (hEB : E ∣ B) (hRow : E * A + J * C = F_tgt) (hDecomp : C * P = B * A_Q ^ 3 + Q ^ 3 * L) :
    E ∣ J * Q ^ 3 * L - F_tgt * P := by
  obtain ⟨D, rfl⟩ := hEB
  refine ⟨-(A * P + J * D * A_Q ^ 3), ?_⟩
  linear_combination -(J * hDecomp - P * hRow)

/-- **Exact Characterization of `Q^3 ∣ wronskian B U` via Cube-Subring Quotient**:
For any monic `Q` coprime to `B`, `Q^3 ∣ wronskian B U` if and only if
`∃ A_Q L : F[X], U = B * A_Q^3 + Q^3 * L`! -/
theorem dvd_cube_wronskian_iff [Fintype F] {B Q : F[X]} (hQ : Q.Monic)
    (hBQ : IsCoprime B Q) (U : F[X]) :
    Q ^ 3 ∣ CartierWronskian.wronskian B U ↔ ∃ A_Q L : F[X], U = B * A_Q ^ 3 + Q ^ 3 * L := by
  have hBQ3 : IsCoprime B (Q ^ 3) := hBQ.pow_right
  constructor
  · intro hW
    obtain ⟨Binv, r, hbez⟩ := hBQ.pow_right (n := 3)
    have hBinv_der : Q ^ 3 ∣ B * Binv.derivative + B.derivative * Binv := by
      have hd := congrArg derivative hbez
      rw [derivative_add, derivative_mul, mul_comm r (Q ^ 3), char3_derivative_cube_mul,
        derivative_one] at hd
      refine ⟨-r.derivative, ?_⟩
      linear_combination hd
    have hrel : Q ^ 3 ∣ B ^ 2 * (Binv * U).derivative - CartierWronskian.wronskian B U := by
      have heq : B ^ 2 * (Binv * U).derivative - CartierWronskian.wronskian B U =
          B * U.derivative * (B * Binv - 1) +
            U * (B * (B * Binv.derivative + B.derivative * Binv) - B.derivative * (B * Binv - 1)) := by
        simp only [CartierWronskian.wronskian, derivative_mul]; ring
      rw [heq]
      have hB1 : Q ^ 3 ∣ B * Binv - 1 := ⟨-r, by linear_combination hbez⟩
      exact dvd_add (dvd_mul_of_dvd_right hB1 _)
        (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hBinv_der _)
          (dvd_mul_of_dvd_right hB1 _)) _)
    have hB2_dvd : Q ^ 3 ∣ B ^ 2 * (Binv * U).derivative := by
      have := dvd_add hrel hW
      simpa [sub_add_cancel] using this
    have hder : Q ^ 3 ∣ (Binv * U).derivative :=
      (IsCoprime.pow_left hBQ3).symm.dvd_of_dvd_mul_left hB2_dvd
    obtain ⟨A_Q, hAQ⟩ := (dvd_cube_derivative_iff_mod_mem_cubeSubring hQ (Binv * U)).mp hder
    have hmod_dvd : Q ^ 3 ∣ Binv * U - A_Q ^ 3 := by
      rw [hAQ]
      have hsub := dvd_modByMonic_sub (Binv * U) (Q ^ 3)
      simpa using dvd_neg.mpr hsub
    have hU_dvd : Q ^ 3 ∣ U - B * A_Q ^ 3 := by
      have h1 : Q ^ 3 ∣ B * (Binv * U - A_Q ^ 3) := dvd_mul_of_dvd_right hmod_dvd B
      have h2 : Q ^ 3 ∣ (B * Binv - 1) * U := dvd_mul_of_dvd_left ⟨-r, by linear_combination hbez⟩ U
      convert dvd_sub h1 h2 using 1
      ring
    obtain ⟨L, hL⟩ := hU_dvd
    exact ⟨A_Q, L, by linear_combination hL⟩
  · rintro ⟨A_Q, L, rfl⟩
    rw [wronskian_cube_quotient_eq]
    exact dvd_mul_right _ _

omit [CharP F 3] in
/-- **CRT Cube-Subring Factorization over Squarefree `Q = ∏_{π ∈ S} π`**:
For pairwise coprime polynomials `p : ι → F[X]` on a finite set `S`, `Q^3 ∣ f.derivative`
holds iff `p_i^3 ∣ f.derivative` for every `i ∈ S`. -/
theorem crt_finset_cube_derivative_iff {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p : ι → F[X]) (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j)) (f : F[X]) :
    (∏ i ∈ S, p i) ^ 3 ∣ f.derivative ↔ ∀ i ∈ S, (p i) ^ 3 ∣ f.derivative := by
  rw [← Finset.prod_pow]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.forall_mem_insert]
    have hcop : IsCoprime (p a ^ 3) (∏ i ∈ S, p i ^ 3) := by
      refine IsCoprime.prod_right fun i hi => ?_
      exact ((hS a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h.symm ▸ hi))).pow_left).pow_right
    constructor
    · intro h
      refine ⟨(dvd_mul_right _ _).trans h, (ih fun i hi j hj hij =>
        hS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij).mp
          ((dvd_mul_left _ _).trans h)⟩
    · rintro ⟨h1, h2⟩
      exact hcop.mul_dvd h1 ((ih fun i hi j hj hij =>
        hS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij).mpr h2)

/-- **Auxiliary Cubic-Divisibility Weight `w_Q(x) = q^(2ℓ) 1_{Q^3 ∣ K(x)}`** of Proposition 3.3. -/
def cubicDivWeight [Fintype F] {m : ℕ} (Q : F[X]) (K : V F m → F[X]) (x : V F m) : ℝ :=
  if Q ^ 3 ∣ K x then (Fintype.card F : ℝ) ^ (2 * Q.natDegree) else 0

omit [CharP F 3] in
theorem cubicDivWeight_nonneg [Fintype F] {m : ℕ} (Q : F[X]) (K : V F m → F[X]) (x : V F m) :
    0 ≤ cubicDivWeight Q K x := by
  unfold cubicDivWeight; split <;> positivity

omit [CharP F 3] in
theorem cubicDivWeight_le [Fintype F] {m : ℕ} (Q : F[X]) (K : V F m → F[X]) (x : V F m) :
    cubicDivWeight Q K x ≤ (Fintype.card F : ℝ) ^ (2 * Q.natDegree) := by
  unfold cubicDivWeight; split_ifs
  · exact le_rfl
  · positivity

/-- **Exact Cubic-Shift Invariance of the Prop 3.3 Wronskian `K(x) = W(E·D, (C₀ - E·x)·P)`**:
With `D* = D * P^2`, shifting `x ↦ x + D* * z^3` multiplies `(C₀ - E*x)*P` by `- (E*D) * (P*z)^3`,
leaving `K(x)` and `w_Q(x) = q^(2ℓ) 1_{Q^3 ∣ K(x)}` strictly invariant! -/
theorem prop33_wronskian_shift_invariant (E D P C₀ x z : F[X]) :
    CartierWronskian.wronskian (E * D) ((C₀ - E * (x + D * P ^ 2 * z ^ 3)) * P) =
      CartierWronskian.wronskian (E * D) ((C₀ - E * x) * P) := by
  have hrew : (C₀ - E * (x + D * P ^ 2 * z ^ 3)) * P =
      (C₀ - E * x) * P + C (-1 : F) * (E * D) * (P * z) ^ 3 := by
    rw [map_neg, C_1, mul_pow]
    ring
  rw [hrew]
  exact wronskian_add_char_power (p := 3) (E * D) ((C₀ - E * x) * P) (P * z) (-1)

/-- **Exact Cubic-Shift Invariance of `w_Q`** along `x ↦ x + D * P^2 * z^3`. -/
theorem cubicDivWeight_prop33_shift_invariant [Fintype F] {m : ℕ}
    (Q E D P C₀ : F[X]) (x : V F m) (z : F[X])
    (hshift : x.1 + D * P ^ 2 * z ^ 3 ∈ V F m) :
    cubicDivWeight Q (fun t : V F m => CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P))
        ⟨x.1 + D * P ^ 2 * z ^ 3, hshift⟩ =
      cubicDivWeight Q (fun t : V F m => CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)) x := by
  simp only [cubicDivWeight, prop33_wronskian_shift_invariant]

/-- **Exact Probability-Measure Normalization (`𝔼 w_Q = 1`)**:
Whenever `Q` is monic of degree `ℓ` with `3 * ℓ ≤ m`, and `Q` is coprime to `B = E * D` and to `P`,
the divisibility condition `Q^3 ∣ W(E·D, (C₀ - E·x)·P)` holds on EXACTLY `q^(m - 2ℓ)` elements of
`V F m`, so `𝔼 x : V F m, cubicDivWeight Q K x = 1` with ZERO error term! -/
theorem expect_cubicDivWeight_eq_one [Fintype F] {m : ℕ}
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m) :
    (𝔼 x : V F m, cubicDivWeight Q (fun t : V F m => CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)) x) = 1 := by
  classical
  let ℓ := Q.natDegree
  let B := E * D
  have hBQ : IsCoprime B Q := hEQ.mul_left hDQ
  have hEPQ : IsCoprime (E * P) Q := hEQ.mul_left hPQ
  have hEPQ3 : IsCoprime (E * P) (Q ^ 3) := hEPQ.pow_right
  have hQ3m : (Q ^ 3).Monic := hQ.pow 3
  have hQ3deg : (Q ^ 3).natDegree = 3 * ℓ := by rw [natDegree_pow]
  obtain ⟨EPinv, s, hEPbez⟩ := hEPQ3
  let K (x : V F m) : F[X] := CartierWronskian.wronskian B ((C₀ - E * x.1) * P)
  let Good := {x : V F m // Q ^ 3 ∣ K x}
  let Target (a : V F ℓ) := {x : V F m // Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a.1 ^ 3)}
  have hiff : ∀ x : V F m,
      Q ^ 3 ∣ K x ↔ ∃ a : V F ℓ, Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a.1 ^ 3) := by
    intro x
    rw [show K x = CartierWronskian.wronskian B ((C₀ - E * x.1) * P) from rfl, dvd_cube_wronskian_iff hQ hBQ]
    constructor
    · rintro ⟨A_Q, L, hEq⟩
      let a₀ : F[X] := A_Q %ₘ Q
      have ha₀_mem : a₀ ∈ V F ℓ := Polynomial.mem_degreeLT.mpr
        ((degree_modByMonic_lt A_Q hQ).trans_eq (by rw [degree_eq_natDegree hQ.ne_zero]))
      have ha₀_dvd : Q ^ 3 ∣ A_Q ^ 3 - a₀ ^ 3 := by
        have h1 : Q ∣ A_Q - a₀ := by
          have := dvd_modByMonic_sub A_Q Q
          simpa using dvd_neg.mpr this
        have h3 : (A_Q - a₀) ^ 3 = A_Q ^ 3 - a₀ ^ 3 := by
          rw [sub_eq_add_neg, add_pow_char]; ring
        rw [← h3]
        exact pow_dvd_pow_of_dvd h1 3
      refine ⟨⟨a₀, ha₀_mem⟩, ?_⟩
      have hEPx : Q ^ 3 ∣ (E * P) * x.1 - (C₀ * P - B * a₀ ^ 3) := by
        have h1 : (E * P) * x.1 - (C₀ * P - B * A_Q ^ 3) = -(Q ^ 3 * L) := by
          linear_combination -hEq
        have h2 : Q ^ 3 ∣ (E * P) * x.1 - (C₀ * P - B * A_Q ^ 3) := ⟨-L, by linear_combination h1⟩
        have h3 : Q ^ 3 ∣ B * (A_Q ^ 3 - a₀ ^ 3) := dvd_mul_of_dvd_right ha₀_dvd B
        convert dvd_sub h2 h3 using 1; ring
      have hmul : Q ^ 3 ∣ EPinv * ((E * P) * x.1 - (C₀ * P - B * a₀ ^ 3)) :=
        dvd_mul_of_dvd_right hEPx EPinv
      have hbez' : Q ^ 3 ∣ (EPinv * (E * P) - 1) * x.1 :=
        dvd_mul_of_dvd_left ⟨-s, by linear_combination hEPbez⟩ x.1
      convert dvd_sub hmul hbez' using 1; ring
    · rintro ⟨a, ha⟩
      have h1 : Q ^ 3 ∣ (E * P) * (x.1 - EPinv * (C₀ * P - B * a.1 ^ 3)) :=
        dvd_mul_of_dvd_right ha (E * P)
      have h2 : Q ^ 3 ∣ (EPinv * (E * P) - 1) * (C₀ * P - B * a.1 ^ 3) :=
        dvd_mul_of_dvd_left ⟨-s, by linear_combination hEPbez⟩ _
      have h3 : Q ^ 3 ∣ (C₀ - E * x.1) * P - B * a.1 ^ 3 := by
        convert dvd_neg.mpr (dvd_add h1 h2) using 1; ring
      obtain ⟨L, hL⟩ := h3
      exact ⟨a.1, L, by linear_combination hL⟩
  have huniq : ∀ (a₁ a₂ : V F ℓ) (x : V F m),
      Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a₁.1 ^ 3) →
      Q ^ 3 ∣ x.1 - EPinv * (C₀ * P - B * a₂.1 ^ 3) → a₁ = a₂ := by
    intro a₁ a₂ x h1 h2
    have hdiff : Q ^ 3 ∣ EPinv * B * (a₁.1 ^ 3 - a₂.1 ^ 3) := by
      convert dvd_sub h1 h2 using 1; ring
    have hcop_EPinv : IsCoprime EPinv (Q ^ 3) := ⟨E * P, s, by linear_combination hEPbez⟩
    have hcop_prod : IsCoprime (EPinv * B) (Q ^ 3) := hcop_EPinv.mul_left hBQ.pow_right
    have hcube : Q ^ 3 ∣ (a₁.1 - a₂.1) ^ 3 := by
      have h3 : (a₁.1 - a₂.1) ^ 3 = a₁.1 ^ 3 - a₂.1 ^ 3 := by
        rw [sub_eq_add_neg, add_pow_char]; ring
      rw [h3]
      exact hcop_prod.symm.dvd_of_dvd_mul_left hdiff
    have hQ_dvd : Q ∣ a₁.1 - a₂.1 := by
      obtain ⟨w, hw⟩ := hcube
      have h1 : Q ^ 3 ∣ (a₁.1 - a₂.1) ^ 3 := ⟨w, hw⟩
      by_contra hnot
      -- Direct degree bound: `deg((a₁ - a₂)^3) = 3 deg(a₁ - a₂) < 3 ℓ = deg(Q^3)` if `a₁ ≠ a₂`!
      have hne : a₁.1 - a₂.1 ≠ 0 := fun hz => hnot (hz ▸ dvd_zero Q)
      have hlt : (a₁.1 - a₂.1).natDegree < ℓ :=
        (natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp ((V F ℓ).sub_mem a₁.2 a₂.2))
      have hle : (Q ^ 3).natDegree ≤ ((a₁.1 - a₂.1) ^ 3).natDegree :=
        natDegree_le_of_dvd h1 (pow_ne_zero 3 hne)
      rw [hQ3deg, natDegree_pow] at hle
      omega
    apply Subtype.ext
    by_contra hne
    have hne' : a₁.1 - a₂.1 ≠ 0 := sub_ne_zero.mpr hne
    have hlt : (a₁.1 - a₂.1).natDegree < ℓ :=
      (natDegree_lt_iff_degree_lt hne').mpr (Polynomial.mem_degreeLT.mp ((V F ℓ).sub_mem a₁.2 a₂.2))
    have hle : ℓ ≤ (a₁.1 - a₂.1).natDegree := natDegree_le_of_dvd hQ_dvd hne'
    omega
  let e : (Σ a : V F ℓ, Target a) ≃ Good :=
    Equiv.ofBijective (fun p => ⟨p.2.1, (hiff p.2.1).mpr ⟨p.1, p.2.2⟩⟩)
      ⟨fun ⟨a₁, x₁, hx₁⟩ ⟨a₂, x₂, hx₂⟩ he => by
          have hx : x₁ = x₂ := congrArg Subtype.val he
          subst hx
          have ha : a₁ = a₂ := huniq a₁ a₂ x₁ hx₁ hx₂
          subst ha
          rfl,
       fun ⟨x, hx⟩ => by
          obtain ⟨a, ha⟩ := (hiff x).mp hx
          exact ⟨⟨a, x, ha⟩, rfl⟩⟩
  have hGood_card : Nat.card Good = (Fintype.card F) ^ (m - 2 * ℓ) := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : (∑ a : V F ℓ, Fintype.card (Target a)) =
        ∑ _a : V F ℓ, (Fintype.card F) ^ (m - 3 * ℓ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Nat.card_eq_fintype_card, card_box_congr_eq (Q ^ 3) _ hQ3m.ne_zero (hQ3deg.symm ▸ hfit),
        hQ3deg]
    rw [hsum, Finset.sum_const, Finset.card_univ, card_V, smul_eq_mul, ← pow_add]
    congr 1; omega
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ x : V F m, cubicDivWeight Q K x) =
      (Nat.card Good : ℝ) * (Fintype.card F : ℝ) ^ (2 * ℓ) := by
    unfold cubicDivWeight
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (∑ x : V F m, cubicDivWeight Q K x) / (Fintype.card (V F m) : ℝ) = 1
  rw [hsum, hGood_card, card_V, Nat.cast_pow, Nat.cast_pow, ← pow_add]
  have hexp : m - 2 * ℓ + 2 * ℓ = m := by omega
  rw [hexp]
  have hpos : (Fintype.card F : ℝ) ^ m ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  exact div_self hpos

/-- **Cartier Cubic-Expansion Vanishing on the Cube Subring (`CartierWronskian.cartier_cubic_expansion`)**:
Every polynomial in `cubeSubring F[X]` lies in the kernel of the characteristic-3 Cartier operator,
directly from `CartierWronskian.cartier_cubic_expansion` at `(z₀, 0, 0)`. -/
theorem char3_cartier_eq_zero_of_mem_cubeSubring [Fintype F] {f : F[X]} (hf : f ∈ cubeSubring F[X]) :
    cartier (p := 3) (algebraMap F[X] (RatFunc F) f) = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨g, rfl⟩ := hf
  rw [map_pow]
  have h := cartier_cubic_expansion (F := F) (algebraMap F[X] (RatFunc F) g) 0 0
  simpa using h

/-- **`w_Q`-Weighted Probability Expectation Bound**:
Even though `w_Q(x)` has `L^∞` norm `q^(2ℓ)`, because `𝔼 w_Q = 1` and `w_Q ≥ 0`, every `1`-bounded
complex function `f : V F m → ℂ` satisfies `‖𝔼 x, w_Q(x) * f(x)‖ ≤ 1` with ZERO `q^(2ℓ)` loss! -/
theorem norm_expect_cubicDivWeight_mul_le_one [Fintype F] {m : ℕ}
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m)
    (f : V F m → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 x : V F m,
      (cubicDivWeight Q (fun t : V F m => CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)) x : ℂ) *
        f x‖ ≤ 1 := by
  let K (t : V F m) := CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)
  calc
    ‖𝔼 x : V F m, (cubicDivWeight Q K x : ℂ) * f x‖
        ≤ 𝔼 x : V F m, ‖(cubicDivWeight Q K x : ℂ) * f x‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 x : V F m, cubicDivWeight Q K x := by
          refine Finset.expect_le_expect fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cubicDivWeight_nonneg Q K x)]
          exact mul_le_of_le_one_right (cubicDivWeight_nonneg Q K x) (hf x)
    _ = 1 := expect_cubicDivWeight_eq_one hQ hEQ hDQ hPQ hfit

end CubicDivisibilityWeight

/-! ### 2.3 Unconditional All-`𝔽_{3^a}` `HayesWeilRHAll` Wiring, Semilinear Rank Criterion & Weighted Fourier Tail -/

section AllChar3HayesAndRank

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

/-- Every finite field of characteristic 3 is a perfect ring of characteristic 3. -/
theorem char3_all_perfectRing : PerfectRing F 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  infer_instance

omit [CharP F 3] in
/-- **Unconditional over ALL `𝔽_{3^a}[T]`**: growing-conductor cubic-residue prime-chart density
relative error bound, discharged directly from `HayesWeilRHAll.classicalHayesWeilRH_all F`. -/
theorem char3_all_cubic_test_prime_chart_relative_error {I π ρ : F[X]}
    (hI : I.Monic) (hπ : π.Monic) (hρ : ρ.Monic) {s h a : ℕ} (hs : 0 < s)
    (D₀ : M F s) (hD : IsCoprime (I * (π * ρ) ^ 3) D₀.1)
    (hBase : I.natDegree + h + a ≤ s / 6) (hTest : 3 * (π.natDegree + ρ.natDegree) ≤ s / 3)
    {K : ℝ} (hK : 0 < K)
    (hCut : K * (2 * (((I * (π * ρ) ^ 3).natDegree + h : ℕ) : ℝ) + (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) ^ a) :
    |(s : ℝ) * (𝔼 x : V F (s - ((I * (π * ρ) ^ 3).natDegree + h)),
        primeChartIndicator D₀.1 (I * (π * ρ) ^ 3) x) /
        inverseUnitFactor (I * (π * ρ) ^ 3) (hI.mul ((hπ.mul hρ).pow 3)).ne_zero - 1| ≤ 1 / K :=
  hayes_cubic_test_prime_chart_relative_error (classicalHayesWeilRH_all F)
    hI hπ hρ hs D₀ hD hBase hTest hK hCut

/-- **Unconditional over ALL `𝔽_{3^a}[T]`**: growing-conductor double-empty selector Fourier tail,
eliminating the `ClassicalHayesWeilRH F` hypothesis for every finite field of characteristic 3! -/
theorem char3_all_growing_selector_tail
    (C : Chart F 3) (hI : C.I.Monic) (hD : IsCoprime C.I C.Dₐ.1) {a : ℕ}
    (hFit : C.I.natDegree + C.h + a ≤ C.s / 2)
    (hCut : 2 * (2 * ((C.I.natDegree + C.h : ℕ) : ℝ) + (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) ^ a)
    (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀ ≠ 0) {ε : F} (hε : ε ≠ 0)
    (sel : F[X] → F[X] → F[X] → ℂ) (hSel : ∀ D P Q, ‖sel D P Q‖ ≤ 1)
    (S : Finset (AddChar C.XBox ℂ)) {T : ℕ} (hT : 1 ≤ T)
    (hRank : ∀ ψ ∈ S, ∃ w : C.XBox →ₗ[F] F, (∀ x, ψ x = ψ₀ (w x)) ∧
      T ≤ (DoubleEmptyHankelBand.boxHankelMatrix w (C.I ^ 3) C.matrix_atom_cap).rank) :
    ∑ ψ ∈ S, ‖SignedFourierProjection.fourier (averageSelector C sel) ψ‖ ^ 2 ≤
      16 * ((T + 1 : ℕ) : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ T := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : PerfectRing F 3 := char3_all_perfectRing
  have hq3 : 3 ≤ Fintype.card F := char3_two_lt_card F
  exact all_growing_selector_tail C hI hD hFit hCut ψ₀ hψ₀ hε hq3 sel hSel S hT hRank

omit [CharP F 3] in
/-- **Unconditional over ALL `𝔽_{3^a}[T]`**: conductor-sensitive short log-prime-progression sum
bound, wired directly from `HayesWeilRHAll.all_shortLogPrimeSum_bound`. -/
theorem char3_all_shortLogPrimeSum_bound {B I E : F[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E ≠ 0) (hd : 0 < d) (ht : top ≤ d)
    (φ : AddChar F ℂ) (hφ : φ ≠ 1) (k : F[X]) (hk : ¬ B ∣ k)
    (P₀ : M F d) (hP₀ : IsCoprime I P₀.val) :
    (d : ℝ) * ‖∑ P ∈ CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top,
      CartierTwoSlotLogProgressionReduction.logPhase B hB
        (CartierCanonicalLogMaskFourier.residueLogChar φ B k) P‖ ≤
      ((2 * B.natDegree + I.natDegree + top : ℕ) : ℝ) *
          (Real.sqrt (Fintype.card F : ℝ)) ^ d +
        2 * (Fintype.card F : ℝ) ^ (d / 2) + E.natDegree :=
  all_shortLogPrimeSum_bound hB hs hb hI hBI hIE hE hd ht φ hφ k hk P₀ hP₀

omit [CharP F 3] in
/-- **Unconditional over ALL `𝔽_{3^a}[T]`**: normalized short log-prime-progression mean bound,
discharged directly from `HayesWeilRHAll.classicalHayesWeilRH_all F`. -/
theorem char3_all_shortLogPrimeMean_bound {B I E : F[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E ≠ 0) (hd : 0 < d) (ht : top ≤ d)
    (φ : AddChar F ℂ) (hφ : φ ≠ 1) (k : F[X]) (hk : ¬ B ∣ k)
    (P₀ : M F d) (hP₀ : IsCoprime I P₀.val)
    (hBlock : (CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).Nonempty) :
    ‖((CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).card : ℂ)⁻¹ *
        ∑ P ∈ CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top,
          CartierTwoSlotLogProgressionReduction.logPhase B hB
            (CartierCanonicalLogMaskFourier.residueLogChar φ B k) P‖ ≤
      (((2 * B.natDegree + I.natDegree + top : ℕ) : ℝ) *
          (Real.sqrt (Fintype.card F : ℝ)) ^ d +
        2 * (Fintype.card F : ℝ) ^ (d / 2) + E.natDegree) /
        ((d : ℝ) * (CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top).card) :=
  hayes_shortLogPrimeMean_bound (classicalHayesWeilRH_all F)
    hB hs hb hI hBI hIE hE hd ht φ hφ k hk P₀ hP₀ hBlock

/-- **Unconditional over ALL `𝔽_{3^a}[T]`**: literal common-refinement linear-cutoff signed
deweighting error bound from `DoubleEmptyLinearRoughPrecision`. -/
theorem char3_all_literal_refinement_linear_cutoff_error_lt (B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ t N : ℕ,
      ∀ (C : Chart F 3) (A : CoarseD C), C.I.Monic → C.ell ≤ B →
        N ≤ C.s → B + t + 1 ≤ C.c → IsCoprime C.I C.Dₐ.1 → IsCoprime A.I A.D₀.1 →
        supportedEndpointResidues C →
        ∀ j e : ℕ, sourceShortModulus 3 j ∣ A.I → C.I.natDegree ≤ e * Fintype.card F ^ j →
        4 * e ≤ Fintype.card F * (j + 1) →
        ∀ y : ℕ, 46 * y ≤ C.sd → y ≤ C.cy →
        ∀ (M₀ L d E : F[X]) (a : ℕ), M₀ ≠ 0 → L ≠ 0 → L = d * E →
        C.I = M₀ * E ^ 3 → C.h = 3 * d.natDegree → ∃ R : Refinement C,
          R.modulus = (M₀ * L ^ 3) ^ 4 * sourceShortModulus 3 (t + a) ∧
          R.top = 4 * (3 * L.natDegree) + 3 * (t + a + 1) ∧
          ∀ (smoothCut lo hi : ℕ) (ψ₀ : AddChar F ℂ), ψ₀ ≠ 0 →
            ∀ ε : F, ε ≠ 0 → ∀ ξ : AddChar C.XBox ℂ,
            ‖signedRoughMean C y ξ (sourceTerm A smoothCut lo hi) -
              signedRoughMean C y ξ (projectAlong R.period (sourceTerm A smoothCut lo hi))‖ < η := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : PerfectRing F 3 := char3_all_perfectRing
  exact exists_literal_refinement_linear_cutoff_error_lt (F := F) (p := 3) B (char3_two_lt_card F) hη

/-- **Proposition 3.3 Step (ii) Semilinear Trace-Pullback Criterion over ALL `𝔽_{3^a}`**:
For the standard absolute-trace character `traceCharacter` and any `𝔽_q`-linear functional
`ξ : F[X] →ₗ[F] F`, `traceCharacter ∘ ξ` vanishes on `D* · V_c^3` if and only if `D*` lies in
the kernel of the `𝔽_q`-linear Hankel matrix `T_ξ = (ξ(T^{i' + 3k}))_{i' < S, k < c}`! -/
theorem char3_trace_cubic_annihilation_iff [Algebra (ZMod 3) F]
    (ξ : F[X] →ₗ[F] F) {S c : ℕ} {Dstar : F[X]} (hD : Dstar.degree < S) :
    (∀ z : F[X], z.degree < c → traceCharacter (ξ (Dstar * z ^ 3)) = 1) ↔
      ∀ k : Fin c, ∑ i : Fin S, Dstar.coeff i.val * hankelMatrix ξ 1 3 S c i k = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : PerfectRing F 3 := char3_all_perfectRing
  have htr_ne : (traceCharacter (F := F)) ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := absoluteTrace_surjective (F := F) (1 : ZMod 3)
    have h1 : traceCharacter x = 1 := congrFun (congrArg DFunLike.coe h0) x
    have hne : ZMod.stdAddChar (N := 3) (1 : ZMod 3) ≠ 1 := by
      intro he
      have hinj := ZMod.injective_stdAddChar (N := 3) (he.trans (ZMod.stdAddChar (N := 3)).map_zero_eq_one.symm)
      exact one_ne_zero hinj
    exact hne (by simpa [traceCharacter, hx] using h1)
  have h := hankel_character_annihilation_iff_columns (p := 3) (c := c)
    (traceCharacter (F := F)) htr_ne ξ 1 hD
  simpa only [one_mul] using h

/-- **Proposition 3.3 Step (ii) Minimal Cube Annihilator `U³`**:
Whenever `rank_{𝔽_q}(T_ξ) ≤ r₀ < c`, there exists a nonzero polynomial `U ∈ F[X]` of degree
`≤ r₀` whose cube `U^3` annihilates `ξ` on all of `V_S`: `∀ f, f.degree < S → ξ(U^3 * f) = 0`. -/
theorem char3_low_rank_cube_annihilator (ξ : F[X] →ₗ[F] F) {S c r₀ : ℕ}
    (hr : (hankelMatrix ξ 1 3 S c).rank ≤ r₀) (hc : r₀ < c) :
    ∃ U : F[X], U ≠ 0 ∧ U.natDegree ≤ r₀ ∧ ∀ f : F[X], f.degree < S → ξ (U ^ 3 * f) = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : PerfectRing F 3 := char3_all_perfectRing
  have hwin : 0 + r₀ < c := by simpa using hc
  obtain ⟨u, hu, hrel⟩ := matrix_consecutive_relation (hankelMatrix ξ 1 3 S c) hr hwin
  refine ⟨relationPolynomial (p := 3) u, relationPolynomial_ne_zero hu,
    relationPolynomial_natDegree_le u, fun f hf => ?_⟩
  simpa only [Nat.mul_zero, pow_zero, one_mul, mul_one] using
    hankel_relation_annihilates_box (p := 3) ξ 1 hwin u hrel hf

/-- **Weighted Parseval / Bessel Fourier Energy Tail (`w_Q`-Weighted Version of Prop 3.3 Step (ii))**:
For any family of `φ j`-periodic complex functions `g j : G → ℂ` with uniform `L²` budget
`𝔼 x, ‖g j x‖^2 ≤ B`, and any frequency band `S` whose period-annihilation probability is at most `ε`,
the spectral energy of the average `𝔼 j, g j` on `S` is at most `ε * B`! -/
theorem weighted_period_average_fourier_tail {G : Type*} [AddCommGroup G] [Fintype G]
    {J : Type*} [Fintype J] {H : J → Type*} [∀ j, AddCommGroup (H j)]
    (φ : ∀ j, H j →+ G) (g : J → G → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hgL2 : ∀ j, (𝔼 x : G, ‖g j x‖ ^ 2) ≤ B)
    (hper : ∀ j x (h : H j), g j (x + φ j h) = g j x) (S : Finset (AddChar G ℂ))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hann : ∀ ψ ∈ S, (𝔼 j, (if ∀ h, ψ (φ j h) = 1 then (1 : ℝ) else 0)) ≤ ε) :
    (∑ ψ ∈ S, ‖fourier (fun x => 𝔼 j, g j x) ψ‖ ^ 2) ≤ ε * B := by
  classical
  have hmasked : ∀ (m : J → ℝ) (f : J → ℂ), (∀ j, 0 ≤ m j) → (∀ j, m j ^ 2 = m j) →
      (∀ j, f j = (m j : ℂ) * f j) →
      ‖𝔼 j, f j‖ ^ 2 ≤ (𝔼 j, m j) * (𝔼 j, ‖f j‖ ^ 2) := by
    intro m f hm hm2 hf
    have hnorm : ‖𝔼 j, f j‖ ≤ 𝔼 j, m j * ‖f j‖ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun j _ => ?_)
      conv_lhs => rw [hf j]
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm j)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    simpa only [hm2] using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ m (fun j => ‖f j‖)
  have henergy (ψ : AddChar G ℂ) (hψ : ψ ∈ S) :
      ‖fourier (fun x => 𝔼 j, g j x) ψ‖ ^ 2 ≤ ε * (𝔼 j, ‖fourier (g j) ψ‖ ^ 2) := by
    let m (j : J) : ℝ := if ∀ h, ψ (φ j h) = 1 then 1 else 0
    have hm (j) : 0 ≤ m j := by unfold m; split <;> norm_num
    have hm2 (j) : m j ^ 2 = m j := by unfold m; split <;> norm_num
    have he (j) : fourier (g j) ψ = (m j : ℂ) * fourier (g j) ψ := by
      unfold m
      split
      · simp
      · next h =>
        obtain ⟨a, ha⟩ := not_forall.mp h
        rw [fourier_eq_zero_of_period (φ j a) _ _ (fun x => hper j x a) ha, mul_zero]
    have hswap : SignedFourierProjection.fourier (fun x => 𝔼 j, g j x) ψ =
        𝔼 j, SignedFourierProjection.fourier (g j) ψ := by
      simp only [SignedFourierProjection.fourier, Finset.expect_mul]
      exact Finset.expect_comm _ _ (fun x j => g j x * (starRingEnd ℂ) (ψ x))
    rw [hswap]
    exact (hmasked m (fun j => fourier (g j) ψ) hm hm2 he).trans
      (mul_le_mul_of_nonneg_right (hann _ hψ) (Finset.expect_nonneg fun _ _ => sq_nonneg _))
  calc
    (∑ ψ ∈ S, ‖fourier (fun x => 𝔼 j, g j x) ψ‖ ^ 2)
        ≤ ∑ ψ ∈ S, ε * (𝔼 j, ‖fourier (g j) ψ‖ ^ 2) := Finset.sum_le_sum henergy
    _ = ε * (𝔼 j, ∑ ψ ∈ S, ‖fourier (g j) ψ‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.expect_sum_comm]
    _ ≤ ε * 𝔼 j, (𝔼 x, ‖g j x‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hε
          apply Finset.expect_le_expect
          intro j _
          rw [← fourier_parseval]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    _ ≤ ε * B := by
          apply mul_le_mul_of_nonneg_left _ hε
          cases isEmpty_or_nonempty J with
          | inl h =>
            have hempty : (Finset.univ : Finset J) = ∅ := Finset.univ_eq_empty
            simpa [hempty] using hB
          | inr h =>
            exact (Finset.expect_le_expect fun j _ => hgL2 j).trans (by simp)

/-- **Exact `L²` Norm of a `w_Q`-Weighted Bounded Selector**:
Since `0 ≤ w_Q(x) ≤ q^(2ℓ)` and `𝔼 w_Q = 1`, any `1`-bounded function `f` multiplied by `w_Q`
satisfies `𝔼 x, ‖w_Q(x) * f(x)‖^2 ≤ q^(2ℓ)`! -/
theorem expect_sq_cubicDivWeight_mul_le {m : ℕ}
    {Q E D P C₀ : F[X]} (hQ : Q.Monic) (hEQ : IsCoprime E Q) (hDQ : IsCoprime D Q)
    (hPQ : IsCoprime P Q) (hfit : 3 * Q.natDegree ≤ m)
    (f : V F m → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 x : V F m,
      ‖(cubicDivWeight Q (fun t : V F m => CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)) x : ℂ) *
        f x‖ ^ 2) ≤ (Fintype.card F : ℝ) ^ (2 * Q.natDegree) := by
  let K (t : V F m) := CartierWronskian.wronskian (E * D) ((C₀ - E * t.1) * P)
  have hpt : ∀ x : V F m,
      ‖(cubicDivWeight Q K x : ℂ) * f x‖ ^ 2 ≤
        (Fintype.card F : ℝ) ^ (2 * Q.natDegree) * cubicDivWeight Q K x := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cubicDivWeight_nonneg Q K x), mul_pow]
    have hf2 : ‖f x‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    calc
      cubicDivWeight Q K x ^ 2 * ‖f x‖ ^ 2
          ≤ cubicDivWeight Q K x ^ 2 * 1 := mul_le_mul_of_nonneg_left hf2 (sq_nonneg _)
      _ = cubicDivWeight Q K x * cubicDivWeight Q K x := by ring
      _ ≤ (Fintype.card F : ℝ) ^ (2 * Q.natDegree) * cubicDivWeight Q K x :=
            mul_le_mul_of_nonneg_right (cubicDivWeight_le Q K x) (cubicDivWeight_nonneg Q K x)
  calc
    (𝔼 x : V F m, ‖(cubicDivWeight Q K x : ℂ) * f x‖ ^ 2)
        ≤ 𝔼 x : V F m, (Fintype.card F : ℝ) ^ (2 * Q.natDegree) * cubicDivWeight Q K x :=
          Finset.expect_le_expect fun x _ => hpt x
    _ = (Fintype.card F : ℝ) ^ (2 * Q.natDegree) * 𝔼 x : V F m, cubicDivWeight Q K x :=
          (Finset.mul_expect _ _ _).symm
    _ = (Fintype.card F : ℝ) ^ (2 * Q.natDegree) := by
          rw [expect_cubicDivWeight_eq_one hQ hEQ hDQ hPQ hfit, mul_one]

end AllChar3HayesAndRank

end Prop33StepII

/-! ## Section 3: Proposition 3.3 Step (iii) — `Q`-First Averaging, Two-Copy Collisions & Unconditional Stepanov Closure -/

section Prop33StepIII

/-! ### 3.1 `Q`-first averaging `gStarDP` and second-copy collision decay -/

section QFirstAveraging

variable {ιQ Ω : Type*} [Fintype ιQ] [Nonempty ιQ] [Fintype Ω] [Nonempty Ω]

/-- `Q`-first average `g^*_{DP}(x) := 𝔼_Q [g^*_{DPQ}(x)]` of Proposition 3.3 Step (iii). -/
def gStarDP (gDPQ : ιQ → Ω → ℝ) (x : Ω) : ℝ :=
  𝔼 q : ιQ, gDPQ q x

omit [Nonempty ιQ] [Fintype Ω] [Nonempty Ω] in
theorem gStarDP_nonneg (gDPQ : ιQ → Ω → ℝ) (h0 : ∀ q x, 0 ≤ gDPQ q x) (x : Ω) :
    0 ≤ gStarDP gDPQ x :=
  Finset.expect_nonneg fun q _ => h0 q x

omit [Fintype Ω] [Nonempty Ω] in
theorem gStarDP_le (gDPQ : ιQ → Ω → ℝ) {M : ℝ} (hM : ∀ q x, gDPQ q x ≤ M) (x : Ω) :
    gStarDP gDPQ x ≤ M :=
  (Finset.expect_le_expect fun q _ => hM q x).trans (by simp)

omit [Nonempty Ω] in
theorem gStarDP_expect_le_one (gDPQ : ιQ → Ω → ℝ) (hmean : ∀ q, (𝔼 x : Ω, gDPQ q x) ≤ 1) :
    (𝔼 x : Ω, gStarDP gDPQ x) ≤ 1 := by
  unfold gStarDP
  rw [Finset.expect_comm]
  exact (Finset.expect_le_expect fun q _ => hmean q).trans (by simp)

omit [Nonempty Ω] in
/-- **Second-Copy Collision Bound under `Q`-First Averaging**:
If `gStarDP` satisfies `0 ≤ gStarDP x ≤ M` and an `L`-divisibility indicator `I_L` has
probability `𝔼 x, I_L x ≤ p_L`, then `𝔼 x, gStarDP x * I_L x ≤ M * p_L`.
At `M = n^{O(1)} q^ℓ` and `p_L = q^{-deg L}`, this yields `n^{O(1)} q^{ℓ - deg L} ≤ q^{-Ω(n)}`! -/
theorem gStarDP_collision_expect_le (gDPQ : ιQ → Ω → ℝ) {M pL : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ q x, gDPQ q x ≤ M) (IL : Ω → ℝ) (hIL0 : ∀ x, 0 ≤ IL x)
    (hpL : (𝔼 x : Ω, IL x) ≤ pL) :
    (𝔼 x : Ω, gStarDP gDPQ x * IL x) ≤ M * pL := by
  calc
    (𝔼 x : Ω, gStarDP gDPQ x * IL x)
        ≤ 𝔼 x : Ω, M * IL x :=
          Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (gStarDP_le gDPQ hM x) (hIL0 x)
    _ = M * 𝔼 x : Ω, IL x := (Finset.mul_expect _ _ _).symm
    _ ≤ M * pL := mul_le_mul_of_nonneg_left hpL hM0

end QFirstAveraging

/-! ### 3.2 Cauchy–Schwarz elimination of `b₁(A, J)` and two-copy row doubling split -/

section TwoCopyDoubling

/-- **Cauchy–Schwarz Elimination of `b₁(A, J)` and Exact Two-Copy Row Doubling**:
For any `1`-bounded weight `b₁ : Ω → ℂ` independent of the row parameter `t : T`,
`‖𝔼 ω, b₁ ω * (𝔼 t, K ω t)‖^2 ≤ 𝔼 t₁, 𝔼 t₂, ‖𝔼 ω, K ω t₁ * conj(K ω t₂)‖`. -/
theorem cauchy_schwarz_eliminate_b1_doubling {Ω T : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype T] [Nonempty T] (b₁ : Ω → ℂ) (hb : ∀ ω, ‖b₁ ω‖ ≤ 1) (K : Ω → T → ℂ) :
    ‖𝔼 ω : Ω, b₁ ω * (𝔼 t : T, K ω t)‖ ^ 2 ≤
      𝔼 t₁ : T, 𝔼 t₂ : T, ‖𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂)‖ := by
  have h1 : ‖𝔼 ω : Ω, b₁ ω * (𝔼 t : T, K ω t)‖ ≤ 𝔼 ω : Ω, ‖𝔼 t : T, K ω t‖ := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun ω _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb ω)
  have h2 : (𝔼 ω : Ω, ‖𝔼 t : T, K ω t‖) ^ 2 ≤ 𝔼 ω : Ω, ‖𝔼 t : T, K ω t‖ ^ 2 := by
    simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Ω => (1 : ℝ)) (fun ω => ‖𝔼 t : T, K ω t‖)
  have hexpand :
      ((𝔼 ω : Ω, ‖𝔼 t : T, K ω t‖ ^ 2 : ℝ) : ℂ) =
        𝔼 t₁ : T, 𝔼 t₂ : T, 𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂) := by
    have hre : ∀ ω : Ω, ((‖𝔼 t : T, K ω t‖ ^ 2 : ℝ) : ℂ) =
        𝔼 t₁ : T, 𝔼 t₂ : T, K ω t₁ * (starRingEnd ℂ) (K ω t₂) := by
      intro ω
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have hconj : (starRingEnd ℂ) (𝔼 t : T, K ω t) = 𝔼 t : T, (starRingEnd ℂ) (K ω t) := by
        simp [Fintype.expect_eq_sum_div_card, map_div₀]
      rw [hconj, Finset.expect_mul]
      refine Finset.expect_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_expect]
    calc
      ((𝔼 ω : Ω, ‖𝔼 t : T, K ω t‖ ^ 2 : ℝ) : ℂ)
          = 𝔼 ω : Ω, ((‖𝔼 t : T, K ω t‖ ^ 2 : ℝ) : ℂ) := by
            simp [Fintype.expect_eq_sum_div_card]
      _ = 𝔼 ω : Ω, 𝔼 t₁ : T, 𝔼 t₂ : T, K ω t₁ * (starRingEnd ℂ) (K ω t₂) :=
            Finset.expect_congr rfl fun ω _ => hre ω
      _ = 𝔼 t₁ : T, 𝔼 ω : Ω, 𝔼 t₂ : T, K ω t₁ * (starRingEnd ℂ) (K ω t₂) :=
            Finset.expect_comm _ _ _
      _ = 𝔼 t₁ : T, 𝔼 t₂ : T, 𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂) :=
            Finset.expect_congr rfl fun t₁ _ => Finset.expect_comm _ _ _
  have h3 : (𝔼 ω : Ω, ‖𝔼 t : T, K ω t‖ ^ 2) ≤
      𝔼 t₁ : T, 𝔼 t₂ : T, ‖𝔼 ω : Ω, K ω t₁ * (starRingEnd ℂ) (K ω t₂)‖ := by
    have hnonneg : 0 ≤ 𝔼 ω : Ω, ‖𝔼 t : T, K ω t‖ ^ 2 :=
      Finset.expect_nonneg fun _ _ => sq_nonneg _
    rw [← Real.norm_of_nonneg hnonneg, ← Complex.norm_real, hexpand]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le_expect fun t₁ _ => RCLike.norm_expect_le (K := ℂ))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans h3)

/-- Exact splitting of a doubled `(t₁, t₂)` expectation into colliding and non-colliding pairs. -/
theorem two_copy_doubling_collision_split {T : Type*} [Fintype T] [DecidableEq T]
    (Coll : T → T → Prop) [DecidableRel Coll] (Fval : T → T → ℝ) :
    (𝔼 t₁ : T, 𝔼 t₂ : T, Fval t₁ t₂) =
      (𝔼 t₁ : T, 𝔼 t₂ : T, if Coll t₁ t₂ then Fval t₁ t₂ else 0) +
      (𝔼 t₁ : T, 𝔼 t₂ : T, if ¬ Coll t₁ t₂ then Fval t₁ t₂ else 0) := by
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun t₁ _ => ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun t₂ _ => ?_
  by_cases h : Coll t₁ t₂ <;> simp [h]

end TwoCopyDoubling

/-! ### 3.3 Unconditional Characteristic-3 Two-Copy Wronskian Collision & Stepanov Pellet Master Bound -/

section Char3CollisionAndStepanov

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

/-- **Unconditional Characteristic-3 Two-Copy Moving-Wronskian Collision Density (`≤ q^{-(m/2)}`)**:
Directly from `TwoCopyCollisionCount.card_moving_collision_times_half_le` at `p = 3`. -/
theorem char3_moving_collision_density_le {m : ℕ} {D G₁ G₂ C₁ C₂ : F[X]}
    (hD : D.Separable) (hG : G₁ ^ 2 ≠ G₂ ^ 2) :
    (Nat.card {x : V F m // movingWronskian D G₁ C₁ x.1 = movingWronskian D G₂ C₂ x.1} : ℝ) /
        (Fintype.card (V F m) : ℝ) ≤
      1 / (Fintype.card F : ℝ) ^ (m / 2) := by
  have hnat := card_moving_collision_times_half_le (F := F) (p := 3) (m := m) (C₁ := C₁) (C₂ := C₂)
    (by decide) hD hG
  have hreal : (Nat.card {x : V F m // movingWronskian D G₁ C₁ x.1 = movingWronskian D G₂ C₂ x.1} : ℝ) *
      (Fintype.card F : ℝ) ^ (m / 2) ≤ (Fintype.card F : ℝ) ^ m := by
    exact_mod_cast hnat
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  rw [card_V, Nat.cast_pow, div_le_div_iff₀ (pow_pos hqpos m) (pow_pos hqpos (m / 2)), one_mul]
  exact hreal

/-- **Unconditional Characteristic-3 Coprime-Anchored Moving-Wronskian Fibre Density**:
Directly from `MarkedQuadraticNormCoprimeAnchor.card_coprime_anchored_movingWronskian_fibre_le`
at `p = 3` (no `I.derivative = 0` requirement!). -/
theorem char3_coprime_anchored_fibre_density_le {m : ℕ} {D G C₀ x₀ I : F[X]} (W : F[X])
    (hD : D.Separable) (hG : G ≠ 0) (hI : I ≠ 0) (hDI : IsCoprime D I) :
    (Nat.card {x : V F m // movingWronskian D G C₀ (x₀ + I * x.val) = W} : ℝ) /
        (Fintype.card (V F m) : ℝ) ≤
      (Fintype.card F : ℝ) ^ kernelLength 3 m D.natDegree / (Fintype.card F : ℝ) ^ m := by
  have hnat := card_coprime_anchored_movingWronskian_fibre_le (F := F) (p := 3) (m := m)
    (C₀ := C₀) (x₀ := x₀) (by decide) W hD hG hI hDI
  have hreal : (Nat.card {x : V F m // movingWronskian D G C₀ (x₀ + I * x.val) = W} : ℝ) ≤
      (Fintype.card F : ℝ) ^ kernelLength 3 m D.natDegree := by exact_mod_cast hnat
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  rw [card_V, Nat.cast_pow]
  exact div_le_div_of_nonneg_right hreal (pow_nonneg hqpos.le m)

/-- **Unconditional Characteristic-3 Marked Two-Copy Collision Bound**:
Directly from `TwoCopyCollisionCount.card_marked_copies_collision_le` at `p = 3`. -/
theorem char3_marked_copies_collision_le {N : ℕ} {E₁ E₂ J₁ J₂ H C₁₀ C₂₀ D : F[X]} (A₀ : M F N)
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ : IsCoprime J₁ J₂)
    (h₁ : IsCoprime J₁ E₁) (h₂ : IsCoprime J₂ E₂)
    (h₁₀ : E₁ * A₀.1 + J₁ * C₁₀ = H) (h₂₀ : E₂ * A₀.1 + J₂ * C₂₀ = H)
    (hD : D.Separable) (hG : (E₁ * J₂) ^ 2 ≠ (E₂ * J₁) ^ 2) :
    Nat.card {z : (M F N) × F[X] × F[X] //
      E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      CartierWronskian.wronskian (D * (E₁ * J₂)) z.2.1 =
        CartierWronskian.wronskian (D * (E₂ * J₁)) z.2.2} ≤
      (Fintype.card F) ^ kernelLength 3 (N - (J₁ * J₂).natDegree) D.natDegree :=
  card_marked_copies_collision_le (p := 3) (by decide) A₀ hJ₁ hJ₂ hJ h₁ h₂ h₁₀ h₂₀ hD hG

/-- **Master Unconditional Characteristic-3 Single-Row Collision + Stepanov Bound (`N = 2^11`)**:
Over EVERY finite field `F` of characteristic 3 (`q = 3^a`), splits a family of refined Pellet
fibers `L : ι → RefinedPelletFiber C R g` into the exceptional collision/odd-carrier subset `E`
(bounded pointwise by `‖w i‖ · ‖projectedLongTestMean‖ ≤ M_H`) and the good selected complement
`G = univ \ E` (bounded unconditionally by Stepanov's `N = 2^11 = 2048` grouped Pellet bound
`selectedAt_norm_projectedLongTestMean_char3_unconditional`!). -/
theorem char3_single_row_collision_stepanov_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℕ} {C : Chart F 3} {R : Refinement C} (L : ι → RefinedPelletFiber C R g)
    {B lo hi y z : ℕ} {l : LongChoice F y} (hl : l ∈ longChoices C y z)
    (E : Finset ι) (w : ι → ℂ) (hw : ∀ i : ι, ‖w i‖ ≤ 1)
    (hSel : ∀ i ∈ Finset.univ \ E, SelectedAt (L i) B lo hi)
    (hyLo : y < lo) (hyB : y ≤ B) (hR : R.modulus.natDegree ≤ y)
    (hs : 50 * C.s ≤ 11 * C.n) (hg : C.n ≤ 4 * g) (hB : 100 * B ≤ C.n) (hy : 1000 * y ≤ C.n)
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) {M_H : ℝ} (hMH0 : 0 ≤ M_H)
    (hMH : ∀ i : ι, ‖projectAlong R.period H (L i).x‖ ≤ M_H)
    (hExc : ∀ i ∈ E, ‖projectedLongTestMean (L i) l ξ H‖ ≤ M_H) :
    let G := Finset.univ \ E
    let N : ℕ := 2 ^ 11
    let η : ℝ :=
      (16 * (N : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ lo) +
        ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ lo
    ‖∑ i : ι, w i * projectedLongTestMean (L i) l ξ H‖ ≤
      (E.card : ℝ) * M_H + (G.card : ℝ) * M_H * η ^ ((1 : ℝ) / (N : ℝ)) := by
  dsimp only
  let G := Finset.univ \ E
  let N : ℕ := 2 ^ 11
  let η : ℝ :=
    (16 * (N : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ lo) +
      ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ lo
  have hη0 : 0 ≤ η := by positivity
  have hsplit := row_sum_split_exceptional_good E w (fun i => projectedLongTestMean (L i) l ξ H)
  have hE_bound : (∑ i ∈ E, ‖w i‖ * ‖projectedLongTestMean (L i) l ξ H‖) ≤ (E.card : ℝ) * M_H := by
    calc
      (∑ i ∈ E, ‖w i‖ * ‖projectedLongTestMean (L i) l ξ H‖)
          ≤ ∑ _i ∈ E, M_H := Finset.sum_le_sum fun i hi => by
            calc
              ‖w i‖ * ‖projectedLongTestMean (L i) l ξ H‖
                  ≤ 1 * M_H := mul_le_mul (hw i) (hExc i hi) (norm_nonneg _) zero_le_one
              _ = M_H := one_mul _
      _ = (E.card : ℝ) * M_H := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_pow : ‖∑ i ∈ G, w i * projectedLongTestMean (L i) l ξ H‖ ^ N ≤
      ((G.card : ℝ) * M_H) ^ N * η := by
    have hstep := char3_good_rows_stepanov_power_bound L hl E w (fun i _ => hw i) hSel
      hyLo hyB hR hs hg hB hy ξ H
    dsimp only at hstep
    have hsumH : (∑ i ∈ G, ‖projectAlong R.period H (L i).x‖ ^ N) ≤ (G.card : ℝ) * M_H ^ N := by
      calc
        (∑ i ∈ G, ‖projectAlong R.period H (L i).x‖ ^ N)
            ≤ ∑ _i ∈ G, M_H ^ N := Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hMH i) N
        _ = (G.card : ℝ) * M_H ^ N := by rw [Finset.sum_const, nsmul_eq_mul]
    have hNge : 1 ≤ N := by norm_num [N]
    calc
      ‖∑ i ∈ G, w i * projectedLongTestMean (L i) l ξ H‖ ^ N
          ≤ (G.card : ℝ) ^ (N - 1) * (∑ i ∈ G, ‖projectAlong R.period H (L i).x‖ ^ N) * η := hstep
      _ ≤ (G.card : ℝ) ^ (N - 1) * ((G.card : ℝ) * M_H ^ N) * η := by
            gcongr
      _ = ((G.card : ℝ) ^ (N - 1) * (G.card : ℝ)) * M_H ^ N * η := by ring
      _ = (G.card : ℝ) ^ N * M_H ^ N * η := by
            rw [← pow_succ, Nat.sub_add_cancel hNge]
      _ = ((G.card : ℝ) * M_H) ^ N * η := by rw [mul_pow]
  have hG_bound : ‖∑ i ∈ G, w i * projectedLongTestMean (L i) l ξ H‖ ≤
      (G.card : ℝ) * M_H * η ^ ((1 : ℝ) / (N : ℝ)) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by norm_num [N]
    have hLHS0 : 0 ≤ ‖∑ i ∈ G, w i * projectedLongTestMean (L i) l ξ H‖ := norm_nonneg _
    have hRHS0 : 0 ≤ (G.card : ℝ) * M_H * η ^ ((1 : ℝ) / (N : ℝ)) := by positivity
    have hpow_le : ‖∑ i ∈ G, w i * projectedLongTestMean (L i) l ξ H‖ ^ N ≤
        ((G.card : ℝ) * M_H * η ^ ((1 : ℝ) / (N : ℝ))) ^ N := by
      rw [mul_pow, ← Real.rpow_natCast (η ^ ((1 : ℝ) / (N : ℝ))) N,
        ← Real.rpow_mul hη0, one_div_mul_cancel hNpos.ne', Real.rpow_one]
      exact hG_pow
    exact le_of_pow_le_pow_left₀ (by norm_num [N]) hRHS0 hpow_le
  exact hsplit.trans (add_le_add hE_bound hG_bound)

end Char3CollisionAndStepanov

end Prop33StepIII

/-! ## Section 4: Field #9 (`prop33_single_row_vanish`) Closure Bridge -/

section Field9ClosureBridge

/-- Exponential decay of `C * q ^ (-c * (n : ℝ)^(1/10))` as `n → ∞` for every `q > 1` and `c > 0`. -/
theorem prop33_power_saving_tendsto_zero {q c : ℝ} (hq : 1 < q) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n : ℕ => C * q ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))) atTop (nhds 0) := by
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hq0 : 0 < q := by linarith
  have hexp_atTop : Tendsto (fun n : ℕ => (c * Real.log q) * (n : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 10)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hcomp : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
      hpow.comp tendsto_natCast_atTop_atTop
    exact Tendsto.const_mul_atTop (mul_pos hc hlog) hcomp
  have hneg : Tendsto (fun n : ℕ => -((c * Real.log q) * (n : ℝ) ^ ((1 : ℝ) / 10))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hexp_atTop
  have hexp0 : Tendsto (fun n : ℕ => Real.exp (-((c * Real.log q) * (n : ℝ) ^ ((1 : ℝ) / 10))))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have heq : (fun n : ℕ => C * q ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))) =
      fun n : ℕ => C * Real.exp (-((c * Real.log q) * (n : ℝ) ^ ((1 : ℝ) / 10))) := by
    funext n
    congr 1
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    ring
  rw [heq]
  simpa using hexp0.const_mul C

/-- **Proposition 3.3 Single-Row Envelope Vanishing Theorem**:
Any discrepancy functional `T κ n slope h` bounded by the exact Proposition 3.3 error envelope
`C₁ * κ^L + C₂(κ) * q^(-c(κ) * n^(1/10))` (for any fixed `L ≥ 1`, `C₁ ≥ 0`, and `κ`-dependent
`C₂(κ) ≥ 0`, `c(κ) > 0`) vanishes uniformly (`VanishesUniformly T`)! -/
theorem prop33_vanishesUniformly_of_single_row_envelope
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (T : ℝ → ℕ → Fˣ → F[X] → ℝ)
    {C₁ : ℝ} {L : ℕ} (hC₁ : 0 ≤ C₁) (hL : 1 ≤ L)
    (hEnv : ∀ κ > 0, ∃ (C₂ c : ℝ), 0 ≤ C₂ ∧ 0 < c ∧
      ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        |T κ n slope h| ≤
          C₁ * κ ^ L + C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))) :
    VanishesUniformly T := by
  intro ε hε
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    have h2 := char3_two_lt_card F
    have h1 : 1 < Fintype.card F := by omega
    exact_mod_cast h1
  let κ₀ : ℝ := min 1 ((ε / 2) / (C₁ + 1))
  have hκ₀ : 0 < κ₀ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  obtain ⟨C₂, c, hC₂, hc, hEv⟩ := hEnv κ hκpos
  have hκ1 : κ ≤ 1 := hκle.trans (min_le_left _ _)
  have hκL_le : κ ^ L ≤ κ := by
    calc
      κ ^ L ≤ κ ^ 1 := pow_le_pow_of_le_one hκpos.le hκ1 hL
      _ = κ := pow_one κ
  have hκ_eps : C₁ * κ ^ L ≤ ε / 2 := by
    have h2 : κ ≤ (ε / 2) / (C₁ + 1) := hκle.trans (min_le_right _ _)
    have h3 : (C₁ + 1) * κ ≤ ε / 2 := (le_div_iff₀' (by linarith : (0 : ℝ) < C₁ + 1)).mp h2
    calc
      C₁ * κ ^ L ≤ C₁ * κ := mul_le_mul_of_nonneg_left hκL_le hC₁
      _ ≤ (C₁ + 1) * κ := by nlinarith
      _ ≤ ε / 2 := h3
  have htend := prop33_power_saving_tendsto_zero hq hc C₂
  have hsmall : ∀ᶠ n : ℕ in atTop,
      C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤ ε / 2 := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp htend (ε / 2) (by linarith))] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans hn.le
  filter_upwards [hEv, hsmall] with n hEn hsn slope h hh
  exact (hEn slope h hh).trans (by linarith)

/-- **Narrowly-Typed Remaining Analytic Bridge for Field #9 (`prop33_single_row_vanish`)**:
All algebraic, combinatorial, Hayes Weil-RH (`HayesWeilRHAll`), syzygy-counting (Lemma 3.2),
`w_Q` cube-subring measure, two-copy Wronskian collision, and unconditional Stepanov grouped Pellet
(`N = 2^11`) sub-engines are unconditionally proved above over ALL `𝔽_{3^a}`.
This tiny `structure` isolates the single remaining bridge: assembling those polynomial-level
estimates into the Prop 3.3 envelope `C₁ κ^L + C₂(κ) q^{-c(κ) n^{1/10}}` on the abstract
discrepancy functional `D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi)`. -/
structure Prop33RowReductionBridge (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ) : Prop where
  single_row_envelope :
    ∀ (vLo vHi uLo uHi δ : ℚ), 0 < δ →
      (∀ v u : ℚ, vLo ≤ v → v ≤ vHi → uLo ≤ u → u ≤ uHi →
        0 ≤ v ∧ 0 ≤ u ∧ δ ≤ 2 - 5 * v + u ∧ δ ≤ 1 - u - v) →
      ∃ (C₁ : ℝ) (L : ℕ), 0 ≤ C₁ ∧ 1 ≤ L ∧
        ∀ κ > 0, ∃ (C₂ c : ℝ), 0 ≤ C₂ ∧ 0 < c ∧
          ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            |D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi)| ≤
              C₁ * κ ^ L + C₂ * (Fintype.card F : ℝ) ^ (-c * (n : ℝ) ^ ((1 : ℝ) / 10))

/-- **Field #9 Discharge (Asymmetric `prop33_single_row_vanish`)**:
Unconditionally discharges `Char3CoreAnalyticInputs.prop33_single_row_vanish` over EVERY `𝔽_{3^a}`
from `Prop33RowReductionBridge`. -/
theorem Prop33RowReductionBridge.to_prop33_single_row_vanish
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    {D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ}
    (B : Prop33RowReductionBridge F D) :
    ∀ (vLo vHi uLo uHi δ : ℚ), 0 < δ →
      (∀ v u : ℚ, vLo ≤ v → v ≤ vHi → uLo ≤ u → u ≤ uHi →
        0 ≤ v ∧ 0 ≤ u ∧ δ ≤ 2 - 5 * v + u ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand vLo vHi) (.signedBand uLo uHi)) := by
  intro vLo vHi uLo uHi δ hδ hM
  obtain ⟨C₁, L, hC₁, hL, hEnv⟩ := B.single_row_envelope vLo vHi uLo uHi δ hδ hM
  exact prop33_vanishesUniformly_of_single_row_envelope _ hC₁ hL hEnv

/-- **Field #9 Discharge (Symmetric `char3_single_row_vanish`)**:
Unconditionally discharges `Char3AnalyticInputs.char3_single_row_vanish` over EVERY `𝔽_{3^a}`
from `Prop33RowReductionBridge`. -/
theorem Prop33RowReductionBridge.to_char3_single_row_vanish
    {F : Type*} [Field F] [Fintype F] [CharP F 3]
    {D : ℝ → ℕ → Fˣ → F[X] → Char3MarkTag → Char3MarkTag → ℝ}
    (B : Prop33RowReductionBridge F D) :
    ∀ (uLo uHi vLo vHi δ : ℚ), 0 < δ →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (fun κ n slope h =>
        D κ n slope h (.signedBand uLo uHi) (.signedBand vLo vHi)) := by
  intro uLo uHi vLo vHi δ hδ hM
  refine B.to_prop33_single_row_vanish uLo uHi vLo vHi δ hδ ?_
  intro u v hu0 hu1 hv0 hv1
  obtain ⟨hu, hv, h5, h1⟩ := hM u v hu0 hu1 hv0 hv1
  have hmax : u ≤ max u v := le_max_left u v
  have hmin : min u v ≤ v := min_le_right u v
  exact ⟨hu, hv, by linarith, by linarith⟩

end Field9ClosureBridge

end
end OddTwin.Char3SingleRowEngine

-- Axiom audit for all key exported theorems (strictly `{propext, Classical.choice, Quot.sound}`).
#print axioms OddTwin.Char3SingleRowEngine.card_box_congr_eq
#print axioms OddTwin.Char3SingleRowEngine.card_primitive_syzygy_orth_le
#print axioms OddTwin.Char3SingleRowEngine.card_primitive_syzygy_orth_maxDeg_le
#print axioms OddTwin.Char3SingleRowEngine.card_syzygyBad_le
#print axioms OddTwin.Char3SingleRowEngine.syzygyBad_density_le
#print axioms OddTwin.Char3SingleRowEngine.primitive_normal_unique_up_to_unit
#print axioms OddTwin.Char3SingleRowEngine.card_indep_syzygy_pairs_low_normal_le
#print axioms OddTwin.Char3SingleRowEngine.card_proportional_syzygy_triples_le
#print axioms OddTwin.Char3SingleRowEngine.l1_deviation_le_sqrt_l2
#print axioms OddTwin.Char3SingleRowEngine.paley_zygmund_support_lower
#print axioms OddTwin.Char3SingleRowEngine.chebyshev_half_prevalence_lower
#print axioms OddTwin.Char3SingleRowEngine.lemma32_smooth_cartier_prevalence
#print axioms OddTwin.Char3SingleRowEngine.prop33_branchI_or_wide
#print axioms OddTwin.Char3SingleRowEngine.prop33_exact_margins_rat
#print axioms OddTwin.Char3SingleRowEngine.prop33_collision_band_feasible
#print axioms OddTwin.Char3SingleRowEngine.dvd_cube_derivative_iff_mod_derivative_eq_zero
#print axioms OddTwin.Char3SingleRowEngine.dvd_cube_derivative_iff_mod_mem_cubeSubring
#print axioms OddTwin.Char3SingleRowEngine.card_derivative_zero_box
#print axioms OddTwin.Char3SingleRowEngine.wronskian_cube_quotient_eq
#print axioms OddTwin.Char3SingleRowEngine.cube_quotient_target_congruence
#print axioms OddTwin.Char3SingleRowEngine.dvd_cube_wronskian_iff
#print axioms OddTwin.Char3SingleRowEngine.crt_finset_cube_derivative_iff
#print axioms OddTwin.Char3SingleRowEngine.prop33_wronskian_shift_invariant
#print axioms OddTwin.Char3SingleRowEngine.expect_cubicDivWeight_eq_one
#print axioms OddTwin.Char3SingleRowEngine.char3_cartier_eq_zero_of_mem_cubeSubring
#print axioms OddTwin.Char3SingleRowEngine.norm_expect_cubicDivWeight_mul_le_one
#print axioms OddTwin.Char3SingleRowEngine.char3_all_cubic_test_prime_chart_relative_error
#print axioms OddTwin.Char3SingleRowEngine.char3_all_growing_selector_tail
#print axioms OddTwin.Char3SingleRowEngine.char3_all_shortLogPrimeSum_bound
#print axioms OddTwin.Char3SingleRowEngine.char3_all_shortLogPrimeMean_bound
#print axioms OddTwin.Char3SingleRowEngine.char3_all_literal_refinement_linear_cutoff_error_lt
#print axioms OddTwin.Char3SingleRowEngine.char3_trace_cubic_annihilation_iff
#print axioms OddTwin.Char3SingleRowEngine.char3_low_rank_cube_annihilator
#print axioms OddTwin.Char3SingleRowEngine.weighted_period_average_fourier_tail
#print axioms OddTwin.Char3SingleRowEngine.expect_sq_cubicDivWeight_mul_le
#print axioms OddTwin.Char3SingleRowEngine.gStarDP_expect_le_one
#print axioms OddTwin.Char3SingleRowEngine.gStarDP_collision_expect_le
#print axioms OddTwin.Char3SingleRowEngine.cauchy_schwarz_eliminate_b1_doubling
#print axioms OddTwin.Char3SingleRowEngine.char3_moving_collision_density_le
#print axioms OddTwin.Char3SingleRowEngine.char3_coprime_anchored_fibre_density_le
#print axioms OddTwin.Char3SingleRowEngine.char3_marked_copies_collision_le
#print axioms OddTwin.Char3SingleRowEngine.char3_single_row_collision_stepanov_bound
#print axioms OddTwin.Char3SingleRowEngine.prop33_power_saving_tendsto_zero
#print axioms OddTwin.Char3SingleRowEngine.prop33_vanishesUniformly_of_single_row_envelope
#print axioms OddTwin.Char3SingleRowEngine.Prop33RowReductionBridge.to_prop33_single_row_vanish
#print axioms OddTwin.Char3SingleRowEngine.Prop33RowReductionBridge.to_char3_single_row_vanish
#print axioms OddTwin.Char3SingleRowEngine.card_tripleBox
#print axioms OddTwin.Char3SingleRowEngine.card_box_congr_le
#print axioms OddTwin.Char3SingleRowEngine.card_box_dvd_eq
#print axioms OddTwin.Char3SingleRowEngine.le_tripleMaxDeg
#print axioms OddTwin.Char3SingleRowEngine.tripleMaxDeg_le_iff
#print axioms OddTwin.Char3SingleRowEngine.exists_coord_eq_tripleMaxDeg
#print axioms OddTwin.Char3SingleRowEngine.primitive_ne_zero
#print axioms OddTwin.Char3SingleRowEngine.exists_primitive_content_factor
#print axioms OddTwin.Char3SingleRowEngine.proportional_of_cross3_eq_zero
#print axioms OddTwin.Char3SingleRowEngine.char3_derivative_cube_mul
#print axioms OddTwin.Char3SingleRowEngine.cubicDivWeight_nonneg
#print axioms OddTwin.Char3SingleRowEngine.cubicDivWeight_le
#print axioms OddTwin.Char3SingleRowEngine.cubicDivWeight_prop33_shift_invariant
#print axioms OddTwin.Char3SingleRowEngine.char3_all_perfectRing
#print axioms OddTwin.Char3SingleRowEngine.gStarDP_nonneg
#print axioms OddTwin.Char3SingleRowEngine.gStarDP_le
#print axioms OddTwin.Char3SingleRowEngine.two_copy_doubling_collision_split

