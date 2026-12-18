module

public import OddTwin.Core.Basic
public import OddTwin.Core.ExactIdentities
public import OddTwin.Core.HayesWeilRHAll
public import OddTwin.Core.Char3SingleRowAndReflection

import Mathlib.Tactic

/-!
# Proposition 2.6 Reflection Engine: Heath–Brown Identity, Ramanujan Divisor Telescoping,
Fourth-Moment AP Dispersion, and Unconditional Hayes–Weil / Kloosterman Wiring

This module advances Proposition 2.6 (`four_margin_reflection_vanish`, Field #12) and the
unconditional Hayes Weil-RH / Kloosterman dispersion infrastructure in Lean 4.36 with zero
`sorry` and zero custom axioms:

1. **Section 1 — Polynomial Dirichlet Convolution Algebra & Exact Möbius / Radical-Separation Identities**:
   - Defines `monicDivisors f` for arbitrary nonzero `f : F[X]` (not restricted to squarefree
     polynomials), proves `mem_monicDivisors_iff`, and develops the commutative Dirichlet
     convolution algebra (`dirConv`, `dirDelta`, `monicInd`, `dirPow`, commutativity,
     associativity, identity, and Möbius inversion `dirConv_moebiusM_monicInd`).
   - Proves the bilinear degree-splitting identity `sum_M_dirConv_mul`.
   - Proves exact polynomial Möbius sum vanishing `sum_M_moebius` (`∑_{f ∈ M F k} μ(f) = 0` for
     all `k ≥ 2`) and the exact radical-separation identity `sum_M_moebius_coprime_eq_smooth_sub`
     relating `∑_{d ∈ M F k, IsCoprime d M} μ(d)` to `M`-smooth counts in `M F k` and `M F (k - 1)`.
2. **Section 2 — Exact Heath–Brown Identity on `M F n` (Pure Algebra, 0 External Axioms)**:
   - Proves the binomial expansion `dirPow_sub_binomial` in the Dirichlet convolution algebra and
     the exact Heath–Brown identity `heath_brown_moebius_identity`:
     `μ(f) = ∑_{j=1}^K (-1)^(j-1) * choose K j * (μ_{≤ z}^{*j} * 1_M^{*(j-1)})(f)`
     for every monic polynomial `f` with `f.natDegree < K * (z + 1)`.
   - Derives the exact Type I / Type II bilinear degree-splitting form `heath_brown_bilinear_split`
     over `M F n`.
3. **Section 3 — Polynomial Ramanujan Sums & Exact Fourth-Moment Expansion of `reflectionKernelAtZero`
   (Lemma 2.5 Dispersion Engine)**:
   - Proves additivity, conjugation, periodicity, and divisor-scaling properties of
     `residueChar F ψ Q`, and establishes the exact polynomial Ramanujan sum formula
     `ramanujanSum_eq_sum_divisors`:
     `∑_{w ∈ U(Q)} e_Q(w * Δ) = ∑_{g ∣ Q, g ∣ Δ} μ(Q / g) * q^(deg g)`.
   - Defines the `Q`-independent 4-tuple numerator `fourTupleNumerator`, proves the exact
     divisibility equivalence `dvd_fourTupleNumerator_iff`, expands
     `∑_{w ∈ U(Q)} ‖reflectionInner H ψ Q w α‖^4` into Ramanujan sums, and proves the exact
     radical-separated divisor-telescoping identity `sum_M_ramanujanSum_coprime_eq_telescoped`
     and `reflectionKernelAtZero_eq_telescoped_sum`.
4. **Section 4 — Dyadic `(A, B)` Cauchy–Schwarz Dispersion, `L²–L∞` Balancing, Unconditional
   Hayes Weil-RH Upgrade (All Finite Fields), and Kloosterman / Four-Margin Reflection Bridge**:
   - Proves the exact fourth-moment bilinear dispersion inequalities
     `bilinear_apCentered_fourth_moment_dispersion` and `bilinear_apCentered_L2_Linf_dispersion`
     combining Cauchy–Schwarz with `ExactIdentities.ap_fourth_moment_identity`.
   - Upgrades `Char3SingleRowAndReflection`'s `ZMod 3`-only Hayes corollaries to ALL finite fields
     `F` unconditionally using `HayesWeilRHAll.classicalHayesWeilRH_all F`.
   - Wires the fourth-moment dispersion bound, `kloosterman_prod_over_primes_le`, and
     `reflection_vanishesUniformly_of_four_margin_envelope` into the Prop 2.6 four-margin power
     saving bridge.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Certs.Char3 OddTwin.Char3ClosureAssembly
open OddTwin.HayesWeilRHAll OddTwin.Char3SingleRowAndReflection
open OddTwin.PrimeJetRayLabels OddTwin.DoubleEmptyWeilSelectorRange
open OddTwin.CartierLogPrimeProgressionBound OddTwin.DoubleEmptyScaledPrimeSieve
open Cslib.NumberTheory

namespace OddTwin.Char3ReflectionEngine

noncomputable section

/-! ## Section 1: Polynomial Dirichlet Convolution Algebra & Exact Möbius Identities -/

section DirichletAlgebra

variable {F : Type*} [Field F]

/-- Product of a multiset of monic polynomials is monic. -/
theorem monic_multiset_prod {s : Multiset F[X]} (hs : ∀ p ∈ s, p.Monic) : s.prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul
      (ih fun p hp => hs p (Multiset.mem_cons_of_mem hp))

/-- All monic divisors of `f : F[X]` (empty when `f = 0`), constructed via submultisets of
`normalizedFactors f` (valid for arbitrary nonzero polynomials, including non-squarefree ones). -/
def monicDivisors (f : F[X]) : Finset F[X] :=
  if f = 0 then ∅ else ((normalizedFactors f).powerset.map Multiset.prod).toFinset

theorem mem_monicDivisors_iff {f d : F[X]} (hf : f ≠ 0) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  unfold monicDivisors
  rw [ite_eq_right hf, Multiset.mem_toFinset, Multiset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hle : s ≤ normalizedFactors f := Multiset.mem_powerset.mp hs
    have hmon : s.prod.Monic := monic_multiset_prod fun p hp =>
      ((Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_of_le hle hp)).2.1
    have hdvd : s.prod ∣ f :=
      (Multiset.prod_dvd_prod_of_le hle).trans (prod_normalizedFactors hf).dvd
    exact ⟨hmon, hdvd⟩
  · rintro ⟨hdm, hdf⟩
    have hle : normalizedFactors d ≤ normalizedFactors f :=
      (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hf).mp hdf
    refine ⟨normalizedFactors d, Multiset.mem_powerset.mpr hle, ?_⟩
    rw [prod_normalizedFactors_eq hdm.ne_zero, hdm.normalize_eq_self]

theorem monicDivisors_one : monicDivisors (1 : F[X]) = {1} := by
  ext d
  rw [mem_monicDivisors_iff one_ne_zero, mem_singleton]
  constructor
  · rintro ⟨hdm, hd1⟩
    exact Polynomial.eq_one_of_monic_natDegree_zero hdm
      (Nat.eq_zero_of_le_zero (by simpa using natDegree_le_of_dvd hd1 one_ne_zero))
  · rintro rfl
    exact ⟨monic_one, dvd_refl 1⟩

theorem div_monic_of_mem_monicDivisors {f d : F[X]} (hf : f.Monic) (hd : d ∈ monicDivisors f) :
    (f / d).Monic ∧ d * (f / d) = f ∧ f / d ∈ monicDivisors f := by
  obtain ⟨hdm, hdf⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hd
  have hmul : d * (f / d) = f := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdf
  have hqm : (f / d).Monic := hdm.of_mul_monic_left (hmul.symm ▸ hf)
  have hqdvd : f / d ∣ f := ⟨d, by rw [mul_comm, hmul]⟩
  exact ⟨hqm, hmul, (mem_monicDivisors_iff hf.ne_zero).mpr ⟨hqm, hqdvd⟩⟩

theorem div_div_monic_self {f d : F[X]} (hf : f.Monic) (hd : d ∈ monicDivisors f) :
    f / (f / d) = d := by
  obtain ⟨hqm, hmul, _⟩ := div_monic_of_mem_monicDivisors hf hd
  have hqdvd : f / d ∣ f := ⟨d, by rw [mul_comm, hmul]⟩
  apply mul_left_cancel₀ hqm.ne_zero
  rw [EuclideanDomain.mul_div_cancel' hqm.ne_zero hqdvd, mul_comm, hmul]

theorem div_div_eq_div_mul {f a b : F[X]} (ha : a.Monic) (hb : b.Monic) (hab : a * b ∣ f) :
    f / a / b = f / (a * b) := by
  have haf : a ∣ f := (dvd_mul_right a b).trans hab
  have hbf : b ∣ f / a := by
    obtain ⟨c, hc⟩ := hab
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ ha.ne_zero
    rw [EuclideanDomain.mul_div_cancel' ha.ne_zero haf, ← mul_assoc, hc]
  apply mul_left_cancel₀ (ha.mul hb).ne_zero
  rw [EuclideanDomain.mul_div_cancel' (ha.mul hb).ne_zero hab, mul_assoc,
    EuclideanDomain.mul_div_cancel' hb.ne_zero hbf,
    EuclideanDomain.mul_div_cancel' ha.ne_zero haf]

/-- Dirichlet convolution on monic polynomials over `F`, taking values in a commutative ring `R`. -/
def dirConv {R : Type*} [CommRing R] (g₁ g₂ : F[X] → R) (f : F[X]) : R :=
  if f.Monic then ∑ d ∈ monicDivisors f, g₁ d * g₂ (f / d) else 0

/-- Dirichlet identity `δ₁(f) = 1` if `f = 1`, else `0`. -/
def dirDelta {R : Type*} [CommRing R] (f : F[X]) : R :=
  if f = 1 then 1 else 0

/-- Constant-1 monic indicator `1_M(f) = 1` if `f.Monic`, else `0`. -/
def monicInd {R : Type*} [CommRing R] (f : F[X]) : R :=
  if f.Monic then 1 else 0

/-- Support predicate: arithmetic functions vanishing on non-monic polynomials. -/
def IsMonicSupported {R : Type*} [Zero R] (g : F[X] → R) : Prop :=
  ∀ f : F[X], ¬ f.Monic → g f = 0

theorem isMonicSupported_dirConv {R : Type*} [CommRing R] (g₁ g₂ : F[X] → R) :
    IsMonicSupported (dirConv g₁ g₂) := fun f hf => by
  simp [dirConv, hf]

theorem isMonicSupported_dirDelta {R : Type*} [CommRing R] :
    IsMonicSupported (dirDelta (F := F) (R := R)) := fun f hf => by
  have hne : f ≠ 1 := fun h => hf (h ▸ monic_one)
  simp [dirDelta, hne]

theorem isMonicSupported_monicInd {R : Type*} [CommRing R] :
    IsMonicSupported (monicInd (F := F) (R := R)) := fun f hf => by
  simp [monicInd, hf]

theorem dirConv_comm {R : Type*} [CommRing R] (g₁ g₂ : F[X] → R) :
    dirConv g₁ g₂ = dirConv g₂ g₁ := by
  funext f
  unfold dirConv
  by_cases hf : f.Monic
  · rw [ite_eq_left hf, ite_eq_left hf]
    refine Finset.sum_nbij' (fun d => f / d) (fun d => f / d)
      (fun d hd => (div_monic_of_mem_monicDivisors hf hd).2.2)
      (fun d hd => (div_monic_of_mem_monicDivisors hf hd).2.2)
      (fun d hd => div_div_monic_self hf hd)
      (fun d hd => div_div_monic_self hf hd)
      (fun d hd => by rw [div_div_monic_self hf hd, mul_comm])
  · simp [hf]

theorem dirConv_assoc {R : Type*} [CommRing R] (g₁ g₂ g₃ : F[X] → R) :
    dirConv (dirConv g₁ g₂) g₃ = dirConv g₁ (dirConv g₂ g₃) := by
  funext f
  unfold dirConv
  by_cases hf : f.Monic
  · rw [ite_eq_left hf, ite_eq_left hf]
    let T : Finset (F[X] × F[X]) :=
      (monicDivisors f ×ˢ monicDivisors f).filter fun p => p.1 * p.2 ∣ f
    have hL :
        (∑ d ∈ monicDivisors f,
            (if d.Monic then ∑ a ∈ monicDivisors d, g₁ a * g₂ (d / a) else 0) * g₃ (f / d)) =
          ∑ p ∈ T, g₁ p.1 * g₂ p.2 * g₃ (f / (p.1 * p.2)) := by
      have h1 :
          (∑ d ∈ monicDivisors f,
              (if d.Monic then ∑ a ∈ monicDivisors d, g₁ a * g₂ (d / a) else 0) * g₃ (f / d)) =
            ∑ d ∈ monicDivisors f, ∑ a ∈ monicDivisors d, g₁ a * g₂ (d / a) * g₃ (f / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm := ((mem_monicDivisors_iff hf.ne_zero).mp hd).1
        rw [ite_eq_left hdm, Finset.sum_mul]
      rw [h1, Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun x : Σ d : F[X], F[X] => (x.2, x.1 / x.2))
        (fun p : F[X] × F[X] => ⟨p.1 * p.2, p.1⟩)
        (fun x hx => ?_) (fun p hp => ?_) (fun x hx => ?_) (fun p hp => ?_) (fun x hx => ?_)
      · obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hdm, hdf⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hd
        obtain ⟨ham, had⟩ := (mem_monicDivisors_iff hdm.ne_zero).mp ha
        obtain ⟨hbm, hmul, _⟩ := div_monic_of_mem_monicDivisors hdm ha
        refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_monicDivisors_iff hf.ne_zero).mpr
          ⟨ham, had.trans hdf⟩, (mem_monicDivisors_iff hf.ne_zero).mpr
          ⟨hbm, dvd_trans ⟨x.2, by rw [mul_comm, hmul]⟩ hdf⟩⟩, ?_⟩
        rwa [hmul]
      · obtain ⟨hprod, hdvd⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hprod
        obtain ⟨hm1, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hp1
        obtain ⟨hm2, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hp2
        refine Finset.mem_sigma.mpr ⟨(mem_monicDivisors_iff hf.ne_zero).mpr ⟨hm1.mul hm2, hdvd⟩,
          (mem_monicDivisors_iff (hm1.mul hm2).ne_zero).mpr ⟨hm1, dvd_mul_right p.1 p.2⟩⟩
      · obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hdm, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hd
        obtain ⟨_, hmul, _⟩ := div_monic_of_mem_monicDivisors hdm ha
        exact Sigma.ext hmul (heq_of_eq rfl)
      · obtain ⟨hprod, _⟩ := mem_filter.mp hp
        obtain ⟨hp1, _⟩ := mem_product.mp hprod
        obtain ⟨hm1, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hp1
        exact Prod.ext rfl (by
          apply mul_left_cancel₀ hm1.ne_zero
          exact EuclideanDomain.mul_div_cancel' hm1.ne_zero (dvd_mul_right p.1 p.2))
      · obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hdm, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hd
        obtain ⟨_, hmul, _⟩ := div_monic_of_mem_monicDivisors hdm ha
        rw [hmul]
    have hR :
        (∑ a ∈ monicDivisors f,
            g₁ a * (if (f / a).Monic then ∑ b ∈ monicDivisors (f / a), g₂ b * g₃ (f / a / b) else 0)) =
          ∑ p ∈ T, g₁ p.1 * (g₂ p.2 * g₃ (f / (p.1 * p.2))) := by
      have h1 :
          (∑ a ∈ monicDivisors f,
              g₁ a * (if (f / a).Monic then ∑ b ∈ monicDivisors (f / a), g₂ b * g₃ (f / a / b) else 0)) =
            ∑ a ∈ monicDivisors f, ∑ b ∈ monicDivisors (f / a), g₁ a * (g₂ b * g₃ (f / a / b)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hqm := (div_monic_of_mem_monicDivisors hf ha).1
        rw [ite_eq_left hqm, Finset.mul_sum]
      rw [h1, Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun x : Σ a : F[X], F[X] => (x.1, x.2))
        (fun p : F[X] × F[X] => ⟨p.1, p.2⟩)
        (fun x hx => ?_) (fun p hp => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx => ?_)
      · obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hqm, hmul, _⟩ := div_monic_of_mem_monicDivisors hf ha
        obtain ⟨hbm, hbdvd⟩ := (mem_monicDivisors_iff hqm.ne_zero).mp hb
        have hab : x.1 * x.2 ∣ f := by
          obtain ⟨c, hc⟩ := hbdvd
          refine ⟨c, ?_⟩
          rw [mul_assoc, ← hc, hmul]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,
          (mem_monicDivisors_iff hf.ne_zero).mpr ⟨hbm, (dvd_mul_left x.2 x.1).trans hab⟩⟩, hab⟩
      · obtain ⟨hprod, hab⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hprod
        obtain ⟨hm1, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hp1
        obtain ⟨hm2, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hp2
        obtain ⟨hqm, hmul, _⟩ := div_monic_of_mem_monicDivisors hf hp1
        have hbdvd : p.2 ∣ f / p.1 := by
          obtain ⟨c, hc⟩ := hab
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ hm1.ne_zero
          rw [hmul, ← mul_assoc, hc]
        exact Finset.mem_sigma.mpr ⟨hp1, (mem_monicDivisors_iff hqm.ne_zero).mpr ⟨hm2, hbdvd⟩⟩
      · obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hx
        obtain ⟨ham, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp ha
        obtain ⟨hqm, hmul, _⟩ := div_monic_of_mem_monicDivisors hf ha
        obtain ⟨hbm, hbdvd⟩ := (mem_monicDivisors_iff hqm.ne_zero).mp hb
        have hab : x.1 * x.2 ∣ f := by
          obtain ⟨c, hc⟩ := hbdvd
          exact ⟨c, by rw [mul_assoc, ← hc, hmul]⟩
        rw [div_div_eq_div_mul ham hbm hab]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun p _ => by ring
  · simp [hf]

theorem dirConv_dirDelta_left {R : Type*} [CommRing R] (g : F[X] → R) (f : F[X]) :
    dirConv dirDelta g f = if f.Monic then g f else 0 := by
  unfold dirConv
  by_cases hf : f.Monic
  · rw [ite_eq_left hf, ite_eq_left hf]
    have h1 : (1 : F[X]) ∈ monicDivisors f :=
      (mem_monicDivisors_iff hf.ne_zero).mpr ⟨monic_one, one_dvd f⟩
    rw [Finset.sum_eq_single (1 : F[X])]
    · simp [dirDelta]
    · intro d _ hd1
      simp [dirDelta, hd1]
    · intro hnot
      exact absurd h1 hnot
  · simp [hf]

theorem dirConv_dirDelta_left_eq {R : Type*} [CommRing R] {g : F[X] → R}
    (hg : IsMonicSupported g) : dirConv dirDelta g = g := by
  funext f
  rw [dirConv_dirDelta_left]
  by_cases hf : f.Monic
  · simp [hf]
  · simp [hf, hg f hf]

theorem dirConv_dirDelta_right_eq {R : Type*} [CommRing R] {g : F[X] → R}
    (hg : IsMonicSupported g) : dirConv g dirDelta = g := by
  rw [dirConv_comm]
  exact dirConv_dirDelta_left_eq hg

theorem dirConv_add_left {R : Type*} [CommRing R] (g₁ g₂ h : F[X] → R) :
    dirConv (fun f => g₁ f + g₂ f) h = fun f => dirConv g₁ h f + dirConv g₂ h f := by
  funext f
  unfold dirConv
  split_ifs
  · simp_rw [add_mul, Finset.sum_add_distrib]
  · simp

theorem dirConv_add_right {R : Type*} [CommRing R] (g h₁ h₂ : F[X] → R) :
    dirConv g (fun f => h₁ f + h₂ f) = fun f => dirConv g h₁ f + dirConv g h₂ f := by
  funext f
  unfold dirConv
  split_ifs
  · simp_rw [mul_add, Finset.sum_add_distrib]
  · simp

theorem dirConv_sub_left {R : Type*} [CommRing R] (g₁ g₂ h : F[X] → R) :
    dirConv (fun f => g₁ f - g₂ f) h = fun f => dirConv g₁ h f - dirConv g₂ h f := by
  funext f
  unfold dirConv
  split_ifs
  · simp_rw [sub_mul, Finset.sum_sub_distrib]
  · simp

theorem dirConv_sub_right {R : Type*} [CommRing R] (g h₁ h₂ : F[X] → R) :
    dirConv g (fun f => h₁ f - h₂ f) = fun f => dirConv g h₁ f - dirConv g h₂ f := by
  funext f
  unfold dirConv
  split_ifs
  · simp_rw [mul_sub, Finset.sum_sub_distrib]
  · simp

theorem dirConv_const_mul_left {R : Type*} [CommRing R] (c : R) (g h : F[X] → R) :
    dirConv (fun f => c * g f) h = fun f => c * dirConv g h f := by
  funext f
  unfold dirConv
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

theorem dirConv_const_mul_right {R : Type*} [CommRing R] (c : R) (g h : F[X] → R) :
    dirConv g (fun f => c * h f) = fun f => c * dirConv g h f := by
  funext f
  unfold dirConv
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

theorem dirConv_finset_sum_right {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι)
    (g : F[X] → R) (h : ι → F[X] → R) (f : F[X]) :
    dirConv g (fun x => ∑ i ∈ S, h i x) f = ∑ i ∈ S, dirConv g (h i) f := by
  induction S using Finset.induction_on with
  | empty => simp [dirConv]
  | @insert a S ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a S, h i x) = fun x => h a x + ∑ i ∈ S, h i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum, dirConv_add_right]
    dsimp only
    rw [ih, Finset.sum_insert ha]

/-- `k`-fold Dirichlet convolution power `g^{*k}`. -/
def dirPow {R : Type*} [CommRing R] (g : F[X] → R) : ℕ → (F[X] → R)
  | 0 => dirDelta
  | k + 1 => dirConv (dirPow g k) g

theorem isMonicSupported_dirPow {R : Type*} [CommRing R] (g : F[X] → R) :
    ∀ k, IsMonicSupported (dirPow g k)
  | 0 => isMonicSupported_dirDelta
  | _ + 1 => isMonicSupported_dirConv _ _

theorem dirPow_add {R : Type*} [CommRing R] (g : F[X] → R) (a b : ℕ) :
    dirPow g (a + b) = dirConv (dirPow g a) (dirPow g b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero, dirPow, dirConv_dirDelta_right_eq (isMonicSupported_dirPow g a)]
  | succ b ih =>
    rw [Nat.add_succ, dirPow, ih, dirPow, dirConv_assoc]

/-- Monic-supported Möbius function `moebiusM f = if f.Monic then μ(f) else 0`. -/
def moebiusM {R : Type*} [CommRing R] (f : F[X]) : R :=
  if f.Monic then (moebius F f : R) else 0

theorem isMonicSupported_moebiusM {R : Type*} [CommRing R] :
    IsMonicSupported (moebiusM (F := F) (R := R)) := fun f hf => by
  simp [moebiusM, hf]

/-- **Exact Polynomial Möbius Inversion Identity (`μ * 1_M = δ₁`)** for ALL monic polynomials
(including non-squarefree ones). -/
theorem sum_monicDivisors_moebius {R : Type*} [CommRing R] {f : F[X]} (hf : f.Monic) :
    (∑ d ∈ monicDivisors f, (moebius F d : R)) = if f = 1 then 1 else 0 := by
  let S : Finset F[X] := AsymmetricRough.factorSet f
  have hS : ∀ p ∈ S, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf.ne_zero).mp hp
    ⟨h.1, h.2.1⟩
  let rad : F[X] := factorProduct S
  have hrad_m : rad.Monic := monic_prod_of_monic S id fun p hp => (hS p hp).2
  have hrad_norm : normalizedFactors rad = S.val := by
    rw [show rad = S.val.prod by simp [rad, factorProduct, Finset.prod_val],
      normalizedFactors_prod_eq _ fun p hp => (hS p hp).1]
    calc
      S.val.map normalize = S.val.map id :=
        Multiset.map_congr rfl fun p hp => (hS p hp).2.normalize_eq_self
      _ = S.val := Multiset.map_id _
  have hrad_sq : Squarefree rad :=
    (squarefree_iff_nodup_normalizedFactors hrad_m.ne_zero).mpr (hrad_norm.symm ▸ S.nodup)
  have hsq_sub : (monicDivisors f).filter Squarefree = squarefreeMonicDivisors rad := by
    ext d
    rw [mem_filter, mem_monicDivisors_iff hf.ne_zero, mem_squarefreeMonicDivisors hrad_sq]
    constructor
    · rintro ⟨⟨hdm, hdf⟩, hdsq⟩
      refine ⟨hdm, ?_⟩
      refine (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hrad_m.ne_zero).mpr ?_
      rw [hrad_norm]
      have hnd := (squarefree_iff_nodup_normalizedFactors hdm.ne_zero).mp hdsq
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hf.ne_zero).mp hdf
      exact (Multiset.le_iff_subset hnd).mpr fun p hp =>
        Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle hp)
    · rintro ⟨hdm, hdrad⟩
      have hradf : rad ∣ f := by
        refine (dvd_iff_normalizedFactors_le_normalizedFactors hrad_m.ne_zero hf.ne_zero).mpr ?_
        rw [hrad_norm]
        unfold S AsymmetricRough.factorSet
        rw [Multiset.toFinset_val]
        exact Multiset.dedup_le _
      exact ⟨⟨hdm, hdrad.trans hradf⟩, hrad_sq.squarefree_of_dvd hdrad⟩
  have hzero :
      (∑ d ∈ monicDivisors f, (moebius F d : R)) =
        ∑ d ∈ (monicDivisors f).filter Squarefree, (moebius F d : R) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hsq : Squarefree d
    · simp [hsq]
    · simp [hsq, moebius, UniqueFactorizationMonoid.moebius]
  have hfp_inj : Set.InjOn factorProduct (S.powerset : Set (Finset F[X])) := by
    intro A hA B hB hEq
    have hnorm : ∀ U : Finset F[X], U ⊆ S → normalizedFactors (factorProduct U) = U.val := fun U hU => by
      rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
        normalizedFactors_prod_eq _ fun p hp => (hS p (hU hp)).1]
      calc
        U.val.map normalize = U.val.map id :=
          Multiset.map_congr rfl fun p hp => (hS p (hU hp)).2.normalize_eq_self
        _ = U.val := Multiset.map_id _
    apply Finset.val_injective
    rw [← hnorm A (mem_powerset.mp hA), ← hnorm B (mem_powerset.mp hB), hEq]
  have hpowsum : (∑ d ∈ squarefreeMonicDivisors rad, (moebius F d : R)) =
      ∑ T ∈ S.powerset, (-1 : R) ^ T.card := by
    have himg : squarefreeMonicDivisors rad = S.powerset.image factorProduct := by
      unfold squarefreeMonicDivisors
      rw [hrad_norm, Finset.val_toFinset]
    rw [himg, Finset.sum_image hfp_inj]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := mem_powerset.mp hT
    have hTm : (factorProduct T).Monic := monic_prod_of_monic T id fun p hp => (hS p (hT' hp)).2
    have hTn : normalizedFactors (factorProduct T) = T.val := by
      rw [show factorProduct T = T.val.prod by simp [factorProduct, Finset.prod_val],
        normalizedFactors_prod_eq _ fun p hp => (hS p (hT' hp)).1]
      calc
        T.val.map normalize = T.val.map id :=
          Multiset.map_congr rfl fun p hp => (hS p (hT' hp)).2.normalize_eq_self
        _ = T.val := Multiset.map_id _
    have hTsq : Squarefree (factorProduct T) :=
      (squarefree_iff_nodup_normalizedFactors hTm.ne_zero).mpr (hTn.symm ▸ T.nodup)
    unfold moebius
    rw [hTsq.moebius_eq]
    have hcard : (UniqueFactorizationMonoid.factors (factorProduct T)).card = T.card := by
      simpa only [normalizedFactors, Multiset.card_map, Finset.card_def] using congrArg Multiset.card hTn
    rw [hcard]
    push_cast
    rfl
  have hS_empty : S = ∅ ↔ f = 1 := by
    constructor
    · intro hSe
      have hnf : normalizedFactors f = 0 := by
        by_contra hne
        obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpS : p ∈ S := Multiset.mem_toFinset.mpr hp
        rw [hSe] at hpS
        exact Finset.notMem_empty p hpS
      have hprod := prod_normalizedFactors_eq hf.ne_zero
      rw [hnf, Multiset.prod_zero, hf.normalize_eq_self] at hprod
      exact hprod.symm
    · rintro rfl
      simp [S, AsymmetricRough.factorSet]
  rw [hzero, hsq_sub, hpowsum]
  by_cases h1 : f = 1
  · rw [ite_eq_left h1, hS_empty.mpr h1]
    simp
  · rw [ite_eq_right h1]
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt hS_empty.mp h1)
    have hint := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
    have hcast := congrArg (Int.cast (R := R)) hint
    simpa using hcast

theorem dirConv_moebiusM_monicInd {R : Type*} [CommRing R] :
    dirConv (moebiusM (F := F) (R := R)) monicInd = dirDelta := by
  funext f
  unfold dirConv
  by_cases hf : f.Monic
  · rw [ite_eq_left hf]
    have hsum : (∑ d ∈ monicDivisors f, moebiusM d * monicInd (f / d)) =
        ∑ d ∈ monicDivisors f, (moebius F d : R) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdm := ((mem_monicDivisors_iff hf.ne_zero).mp hd).1
      have hqm := (div_monic_of_mem_monicDivisors hf hd).1
      simp [moebiusM, monicInd, hdm, hqm]
    rw [hsum, sum_monicDivisors_moebius hf, dirDelta]
  · have hne : f ≠ 1 := fun h => hf (h ▸ monic_one)
    simp [hf, dirDelta, hne]

/-- **Exact Bilinear Degree-Splitting Identity**: summing `(g₁ * g₂)(f) * W(f)` over `M F n`
equals the double sum over `a ≤ n`, `A ∈ M F a`, `B ∈ M F (n - a)` of `g₁(A) g₂(B) W(A * B)`. -/
theorem sum_M_dirConv_mul [Fintype F] {R : Type*} [CommRing R]
    (n : ℕ) (g₁ g₂ W : F[X] → R) :
    (∑ f : M F n, dirConv g₁ g₂ f.val * W f.val) =
      ∑ a ∈ range (n + 1), ∑ A : M F a, ∑ B : M F (n - a),
        g₁ A.val * g₂ B.val * W (A.val * B.val) := by
  have hL :
      (∑ f : M F n, dirConv g₁ g₂ f.val * W f.val) =
        ∑ f : M F n, ∑ d ∈ monicDivisors f.val, g₁ d * g₂ (f.val / d) * W f.val := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [dirConv, ite_eq_left f.2.1, Finset.sum_mul]
  rw [hL, Finset.sum_sigma']
  have hR :
      (∑ a ∈ range (n + 1), ∑ A : M F a, ∑ B : M F (n - a),
          g₁ A.val * g₂ B.val * W (A.val * B.val)) =
        ∑ x ∈ (range (n + 1)).sigma fun a => (Finset.univ : Finset (M F a × M F (n - a))),
          g₁ x.2.1.val * g₂ x.2.2.val * W (x.2.1.val * x.2.2.val) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_product']
    rfl
  rw [hR]
  let fwd : (Σ f : M F n, F[X]) → (Σ a : ℕ, M F a × M F (n - a)) := fun x =>
    if hx : x.2 ∈ monicDivisors x.1.val then
      let hdm := ((mem_monicDivisors_iff x.1.2.1.ne_zero).mp hx).1
      let hqm := (div_monic_of_mem_monicDivisors x.1.2.1 hx).1
      let hmul := (div_monic_of_mem_monicDivisors x.1.2.1 hx).2.1
      have hdeg : x.2.natDegree + (x.1.val / x.2).natDegree = n := by
        rw [← hdm.natDegree_mul hqm, hmul, x.1.2.2]
      ⟨x.2.natDegree, (⟨x.2, hdm, rfl⟩, ⟨x.1.val / x.2, hqm, by omega⟩)⟩
    else ⟨0, (⟨1, monic_one, natDegree_one⟩, ⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩)⟩
  let bwd : (Σ a : ℕ, M F a × M F (n - a)) → (Σ f : M F n, F[X]) := fun y =>
    if hy : y.1 ≤ n then
      ⟨⟨y.2.1.val * y.2.2.val, y.2.1.2.1.mul y.2.2.2.1, by
        rw [y.2.1.2.1.natDegree_mul y.2.2.2.1, y.2.1.2.2, y.2.2.2.2]; omega⟩, y.2.1.val⟩
    else ⟨⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩, 1⟩
  refine Finset.sum_nbij' fwd bwd (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
    (fun y hy => ?_) (fun x hx => ?_)
  · rcases x with ⟨f, d⟩
    obtain ⟨_, hxd⟩ := Finset.mem_sigma.mp hx
    have hle : d.natDegree ≤ n := by
      have h1 := natDegree_le_of_dvd ((mem_monicDivisors_iff f.2.1.ne_zero).mp hxd).2 f.2.1.ne_zero
      rw [f.2.2] at h1
      exact h1
    dsimp only [fwd]
    rw [dite_eq_left hxd]
    exact Finset.mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_univ _⟩
  · rcases y with ⟨a, ⟨A, B⟩⟩
    obtain ⟨hya, _⟩ := Finset.mem_sigma.mp hy
    have hle : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hya)
    dsimp only [bwd]
    rw [dite_eq_left hle]
    refine Finset.mem_sigma.mpr ⟨mem_univ _,
      (mem_monicDivisors_iff (A.2.1.mul B.2.1).ne_zero).mpr ⟨A.2.1, dvd_mul_right _ _⟩⟩
  · rcases x with ⟨f, d⟩
    obtain ⟨_, hxd⟩ := Finset.mem_sigma.mp hx
    have hle : d.natDegree ≤ n := by
      have h1 := natDegree_le_of_dvd ((mem_monicDivisors_iff f.2.1.ne_zero).mp hxd).2 f.2.1.ne_zero
      rw [f.2.2] at h1
      exact h1
    have hmul := (div_monic_of_mem_monicDivisors f.2.1 hxd).2.1
    dsimp only [fwd, bwd]
    rw [dite_eq_left hxd, dite_eq_left hle]
    exact Sigma.ext (Subtype.ext hmul) (heq_of_eq rfl)
  · rcases y with ⟨a, ⟨A, B⟩⟩
    obtain ⟨hya, _⟩ := Finset.mem_sigma.mp hy
    have hle : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hya)
    have hmem : A.val ∈ monicDivisors (A.val * B.val) :=
      (mem_monicDivisors_iff (A.2.1.mul B.2.1).ne_zero).mpr ⟨A.2.1, dvd_mul_right _ _⟩
    have hdeg : A.val.natDegree = a := A.2.2
    have hdiv : A.val * B.val / A.val = B.val := by
      apply mul_left_cancel₀ A.2.1.ne_zero
      exact EuclideanDomain.mul_div_cancel' A.2.1.ne_zero (dvd_mul_right _ _)
    dsimp only [fwd, bwd]
    rw [dite_eq_left hle, dite_eq_left hmem]
    have heq_sigma : ∀ (a' : ℕ) (_ : a' = a) (A' : M F a') (B' : M F (n - a')),
        A'.val = A.val → B'.val = B.val →
        (⟨a', (A', B')⟩ : Σ k : ℕ, M F k × M F (n - k)) = ⟨a, (A, B)⟩ := by
      rintro _ rfl A' B' hA' hB'
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hA') (Subtype.ext hB')))
    exact heq_sigma _ hdeg _ _ rfl hdiv
  · rcases x with ⟨f, d⟩
    obtain ⟨_, hxd⟩ := Finset.mem_sigma.mp hx
    have hmul := (div_monic_of_mem_monicDivisors f.2.1 hxd).2.1
    dsimp only [fwd]
    rw [dite_eq_left hxd]
    dsimp only
    rw [hmul]

/-- **Exact Polynomial Möbius Sum Over `M F k`**:
`∑_{f ∈ M F 0} μ(f) = 1`, `∑_{f ∈ M F 1} μ(f) = -q`, and `∑_{f ∈ M F k} μ(f) = 0` for all `k ≥ 2`! -/
theorem sum_M_moebius [Fintype F] {R : Type*} [CommRing R] :
    ∀ k : ℕ, (∑ f : M F k, (moebius F f.val : R)) =
      if k = 0 then 1 else if k = 1 then -(Fintype.card F : R) else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hconv : (∑ f : M F k, dirConv (moebiusM (F := F) (R := R)) monicInd f.val * (1 : R)) =
        if k = 0 then 1 else 0 := by
      simp_rw [dirConv_moebiusM_monicInd, mul_one, dirDelta]
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : (⟨1, monic_one, natDegree_one⟩ : M F 0) ∈ (Finset.univ : Finset (M F 0)) := mem_univ _
        rw [Finset.sum_eq_single ⟨1, monic_one, natDegree_one⟩]
        · simp
        · intro f _ hne
          have hne1 : f.val ≠ 1 := fun h => hne (Subtype.ext h)
          simp [hne1]
        · intro hnot; exact absurd h1 hnot
      · rw [ite_eq_right hk0]
        refine Finset.sum_eq_zero fun f _ => ?_
        have hne1 : f.val ≠ 1 := fun h => hk0 (by rw [← f.2.2, h, natDegree_one])
        simp [hne1]
    rw [sum_M_dirConv_mul (W := fun _ => (1 : R))] at hconv
    have hsimp :
        (∑ a ∈ range (k + 1), ∑ A : M F a, ∑ B : M F (k - a),
            moebiusM (F := F) (R := R) A.val * monicInd B.val * (1 : R)) =
          ∑ a ∈ range (k + 1), (Fintype.card F : R) ^ (k - a) * ∑ A : M F a, (moebius F A.val : R) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : ∀ A : M F a,
          (∑ B : M F (k - a), moebiusM (F := F) (R := R) A.val * monicInd B.val * (1 : R)) =
            (Fintype.card F : R) ^ (k - a) * (moebius F A.val : R) := fun A => by
        have hpt : ∀ B : M F (k - a),
            moebiusM (F := F) (R := R) A.val * monicInd B.val * (1 : R) = (moebius F A.val : R) :=
          fun B => by simp [moebiusM, monicInd, A.2.1, B.2.1]
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_M, Nat.cast_pow]
      simp_rw [hinner, ← Finset.mul_sum]
    rw [hsimp, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at hconv
    cases k with
    | zero =>
      simpa using hconv
    | succ k' =>
      cases k' with
      | zero =>
        rw [Finset.sum_range_one, Nat.sub_zero, pow_one, ih 0 (by omega)] at hconv
        simp only [ite_true, mul_one, show (1 : ℕ) ≠ 0 by decide, ite_false] at hconv ⊢
        linear_combination hconv
      | succ m =>
        have hprev :
            (∑ a ∈ range (m + 2), (Fintype.card F : R) ^ (m + 2 - a) *
                ∑ A : M F a, (moebius F A.val : R)) = 0 := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hrest :
              (∑ a ∈ range m, (Fintype.card F : R) ^ (m + 2 - (a + 1 + 1)) *
                  ∑ A : M F (a + 1 + 1), (moebius F A.val : R)) = 0 := by
            refine Finset.sum_eq_zero fun a ha => ?_
            have hlt : a + 1 + 1 < m + 2 := by have := mem_range.mp ha; omega
            rw [ih (a + 1 + 1) hlt]
            simp
          rw [hrest, zero_add, ih 0 (by omega), ih 1 (by omega)]
          simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
          have hpow : (Fintype.card F : R) ^ (m + 2 - 0) =
              (Fintype.card F : R) ^ (m + 2 - 1) * (Fintype.card F : R) := by
            rw [Nat.sub_zero, show m + 2 - 1 = m + 1 by omega, pow_succ]
          rw [hpow]
          ring
        rw [hprev, zero_add] at hconv
        simpa using hconv

/-- `M`-smoothness predicate on polynomials: every monic prime factor of `s` divides `M`. -/
def isSmooth (M s : F[X]) : Prop :=
  s.Monic ∧ ∀ p ∈ AsymmetricRough.factorSet s, p ∣ M

/-- Indicator of `M`-smooth monic polynomials. -/
def smoothInd {R : Type*} [CommRing R] (M f : F[X]) : R :=
  if isSmooth M f then 1 else 0

/-- Coprime-to-`M` Möbius function `1_{(f, M)=1} * μ(f)` on monic polynomials. -/
def coprimeMoebiusM {R : Type*} [CommRing R] (M f : F[X]) : R :=
  if f.Monic ∧ IsCoprime f M then (moebius F f : R) else 0

theorem isMonicSupported_coprimeMoebiusM {R : Type*} [CommRing R] (M : F[X]) :
    IsMonicSupported (coprimeMoebiusM (F := F) (R := R) M) := fun f hf => by
  simp [coprimeMoebiusM, hf]

/-- Fundamental radical-separation identity in the Dirichlet convolution ring:
`(1_{(·, M)=1} * μ) * 1_M = 1_{Smooth(M)}` for every nonzero `M : F[X]`. -/
theorem dirConv_coprimeMoebiusM_monicInd {R : Type*} [CommRing R] {M : F[X]} (_hM : M ≠ 0) :
    dirConv (coprimeMoebiusM (F := F) (R := R) M) monicInd = smoothInd M := by
  funext f
  unfold dirConv smoothInd
  by_cases hf : f.Monic
  · rw [ite_eq_left hf]
    let nfCop : Multiset F[X] := (normalizedFactors f).filter fun p => ¬ p ∣ M
    let u : F[X] := nfCop.prod
    have hu_m : u.Monic := monic_multiset_prod fun p hp =>
      ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_filter.mp hp).1).2.1
    have hu_norm : normalizedFactors u = nfCop := by
      rw [show u = nfCop.prod from rfl, normalizedFactors_prod_eq _ fun p hp =>
        ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_filter.mp hp).1).1]
      calc
        nfCop.map normalize = nfCop.map id :=
          Multiset.map_congr rfl fun p hp =>
            ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_filter.mp hp).1).2.1.normalize_eq_self
        _ = nfCop := Multiset.map_id _
    have hcop_iff : ∀ d ∈ monicDivisors f, IsCoprime d M ↔ d ∈ monicDivisors u := by
      intro d hd
      obtain ⟨hdm, hdf⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hd
      rw [mem_monicDivisors_iff hu_m.ne_zero]
      constructor
      · intro hcop
        refine ⟨hdm, (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hu_m.ne_zero).mpr ?_⟩
        rw [hu_norm]
        have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hf.ne_zero).mp hdf
        rw [Multiset.le_iff_count] at hle ⊢
        intro p
        by_cases hpM : p ∣ M
        · have h0 : (normalizedFactors d).count p = 0 :=
            Multiset.count_eq_zero_of_notMem fun hm => by
              have hpf := (Polynomial.mem_normalizedFactors_iff hdm.ne_zero).mp hm
              exact hpf.1.not_isUnit (hcop.isUnit_of_dvd' hpf.2.2 hpM)
          omega
        · dsimp only [nfCop]
          rw [Multiset.count_filter_of_pos (p := fun q => ¬ q ∣ M) hpM]
          exact hle p
      · rintro ⟨_, hdu⟩
        have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hu_m.ne_zero).mp hdu
        rw [hu_norm] at hle
        rw [← isRelPrime_iff_isCoprime]
        intro p hpd hpM
        by_contra hnu
        have hp0 : p ≠ 0 := fun hz => hdm.ne_zero (zero_dvd_iff.mp (hz ▸ hpd))
        obtain ⟨q, hqi, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp0
        let q' : F[X] := normalize q
        have hq'i : Irreducible q' := (normalize_associated q).symm.irreducible hqi
        have hq'd : q' ∣ d := (normalize_associated q).dvd_iff_dvd_left.mpr (hqp.trans hpd)
        have hq'M : q' ∣ M := (normalize_associated q).dvd_iff_dvd_left.mpr (hqp.trans hpM)
        have hq'm : q'.Monic := Polynomial.monic_normalize hqi.ne_zero
        have hq'mem : q' ∈ normalizedFactors d :=
          (Polynomial.mem_normalizedFactors_iff hdm.ne_zero).mpr ⟨hq'i, hq'm, hq'd⟩
        exact (Multiset.mem_filter.mp (Multiset.mem_of_le hle hq'mem)).2 hq'M
    have hsum_eq :
        (∑ d ∈ monicDivisors f, coprimeMoebiusM (F := F) (R := R) M d * monicInd (f / d)) =
          ∑ d ∈ monicDivisors u, (moebius F d : R) := by
      have hsub : monicDivisors u ⊆ monicDivisors f := by
        intro d hd
        obtain ⟨hdm, hdu⟩ := (mem_monicDivisors_iff hu_m.ne_zero).mp hd
        have huf : u ∣ f :=
          (dvd_iff_normalizedFactors_le_normalizedFactors hu_m.ne_zero hf.ne_zero).mpr
            (hu_norm ▸ Multiset.filter_le _ _)
        exact (mem_monicDivisors_iff hf.ne_zero).mpr ⟨hdm, hdu.trans huf⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdf := hsub hd
        have hdm := ((mem_monicDivisors_iff hf.ne_zero).mp hdf).1
        have hqm := (div_monic_of_mem_monicDivisors hf hdf).1
        have hcop := (hcop_iff d hdf).mpr hd
        simp [coprimeMoebiusM, monicInd, hdm, hqm, hcop]
      · intro d hdf hdnot
        have hncop : ¬ IsCoprime d M := fun hc => hdnot ((hcop_iff d hdf).mp hc)
        simp [coprimeMoebiusM, hncop]
    rw [hsum_eq, sum_monicDivisors_moebius hu_m]
    have hu1_iff : u = 1 ↔ isSmooth M f := by
      constructor
      · intro hu1
        refine ⟨hf, fun p hp => ?_⟩
        have hpmem : p ∈ normalizedFactors f := Multiset.mem_toFinset.mp hp
        by_contra hnotM
        have hpcop : p ∈ nfCop := Multiset.mem_filter.mpr ⟨hpmem, hnotM⟩
        have hnf1 : normalizedFactors u = 0 := by rw [hu1]; simp
        rw [hu_norm] at hnf1
        rw [hnf1] at hpcop
        exact Multiset.notMem_zero p hpcop
      · rintro ⟨_, hs⟩
        have hnf0 : nfCop = 0 := by
          by_contra hne
          obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
          obtain ⟨hpf, hnotM⟩ := Multiset.mem_filter.mp hp
          exact hnotM (hs p (Multiset.mem_toFinset.mpr hpf))
        dsimp only [u]
        rw [hnf0, Multiset.prod_zero]
    by_cases hs : isSmooth M f
    · rw [ite_eq_left (hu1_iff.mpr hs), ite_eq_left hs]
    · rw [ite_eq_right (mt hu1_iff.mp hs), ite_eq_right hs]
  · have hns : ¬ isSmooth M f := fun hs => hf hs.1
    simp [hf, hns]

/-- Convolving `dirConv_coprimeMoebiusM_monicInd` with `moebiusM` gives
`1_{(·, M)=1} * μ = 1_{Smooth(M)} * μ`. -/
theorem coprimeMoebiusM_eq_dirConv_smoothInd_moebiusM {R : Type*} [CommRing R]
    {M : F[X]} (hM : M ≠ 0) :
    coprimeMoebiusM (F := F) (R := R) M = dirConv (smoothInd M) moebiusM := by
  calc
    coprimeMoebiusM (F := F) (R := R) M
      = dirConv (coprimeMoebiusM (F := F) (R := R) M) dirDelta :=
        (dirConv_dirDelta_right_eq (isMonicSupported_coprimeMoebiusM M)).symm
    _ = dirConv (coprimeMoebiusM (F := F) (R := R) M) (dirConv monicInd moebiusM) := by
        rw [dirConv_comm monicInd moebiusM, dirConv_moebiusM_monicInd]
    _ = dirConv (dirConv (coprimeMoebiusM (F := F) (R := R) M) monicInd) moebiusM :=
        (dirConv_assoc _ _ _).symm
    _ = dirConv (smoothInd M) moebiusM := by
        rw [dirConv_coprimeMoebiusM_monicInd hM]

/-- Count of `N₀`-smooth monic polynomials of degree `k`. -/
def smoothCount [Fintype F] (N₀ : F[X]) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun s : OddTwin.M F k => isSmooth N₀ s.val).card

/-- Signed radical-separation weight `|Smooth(N₀) ∩ M_k| - q * |Smooth(N₀) ∩ M_{k-1}|`
(with second term `0` at `k = 0`). -/
def radicalSmoothWeight [Fintype F] {R : Type*} [CommRing R] (N₀ : F[X]) (k : ℕ) : R :=
  (smoothCount N₀ k : R) -
    if k = 0 then 0 else (Fintype.card F : R) * (smoothCount N₀ (k - 1) : R)

/-- **Exact Radical-Separation Identity for Coprime Möbius Sums Over `M F k`**:
For EVERY finite field `F`, EVERY nonzero polynomial `N₀ : F[X]`, and EVERY `k : ℕ`:
`∑_{d ∈ M F k, IsCoprime d N₀} μ(d) = radicalSmoothWeight N₀ k`. -/
theorem sum_M_moebius_coprime_eq_smooth_sub [Fintype F] {R : Type*} [CommRing R]
    {N₀ : F[X]} (hN₀ : N₀ ≠ 0) (k : ℕ) :
    (∑ d ∈ (Finset.univ : Finset (OddTwin.M F k)).filter (fun d => IsCoprime d.val N₀),
        (moebius F d.val : R)) = radicalSmoothWeight (F := F) (R := R) N₀ k := by
  unfold radicalSmoothWeight
  have hL :
      (∑ d ∈ (Finset.univ : Finset (OddTwin.M F k)).filter (fun d => IsCoprime d.val N₀),
          (moebius F d.val : R)) =
        ∑ d : OddTwin.M F k, coprimeMoebiusM (F := F) (R := R) N₀ d.val * (1 : R) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [coprimeMoebiusM, d.2.1]
  rw [hL, coprimeMoebiusM_eq_dirConv_smoothInd_moebiusM hN₀, sum_M_dirConv_mul (W := fun _ => (1 : R))]
  have hinner : ∀ a ∈ range (k + 1),
      (∑ A : OddTwin.M F a, ∑ B : OddTwin.M F (k - a),
          smoothInd (F := F) (R := R) N₀ A.val * moebiusM B.val * (1 : R)) =
        (smoothCount N₀ a : R) * ∑ B : OddTwin.M F (k - a), (moebius F B.val : R) := by
    intro a _
    have hA : ∀ A : OddTwin.M F a,
        (∑ B : OddTwin.M F (k - a), smoothInd (F := F) (R := R) N₀ A.val * moebiusM B.val * (1 : R)) =
          smoothInd (F := F) (R := R) N₀ A.val * ∑ B : OddTwin.M F (k - a), (moebius F B.val : R) := by
      intro A
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp [moebiusM, B.2.1]
    simp_rw [hA, ← Finset.sum_mul]
    congr 1
    unfold smoothInd smoothCount
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_congr rfl hinner]
  cases k with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, sum_M_moebius 0]
    simp
  | succ k' =>
    rw [Finset.sum_range_succ, Nat.sub_self, sum_M_moebius 0]
    simp only [ite_true, mul_one, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, show k' + 1 - k' = 1 by omega, sum_M_moebius 1]
    simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
    have hrest :
        (∑ a ∈ range k', (smoothCount N₀ a : R) * ∑ B : OddTwin.M F (k' + 1 - a), (moebius F B.val : R)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hge2 : k' + 1 - a ≠ 0 ∧ k' + 1 - a ≠ 1 := by
        have := mem_range.mp ha; omega
      rw [sum_M_moebius (k' + 1 - a), ite_eq_right hge2.1, ite_eq_right hge2.2, mul_zero]
    rw [hrest, zero_add]
    ring

end DirichletAlgebra

/-! ## Section 2: Exact Heath–Brown Identity on `M F n` (Pure Algebra, 0 External Axioms) -/

section HeathBrownIdentity

variable {F : Type*} [Field F]

/-- Degree-truncated Möbius function `μ_{≤ z}` on monic polynomials. -/
def moebiusTrunc {R : Type*} [CommRing R] (z : ℕ) (f : F[X]) : R :=
  if f.Monic ∧ f.natDegree ≤ z then (moebius F f : R) else 0

/-- Heath–Brown remainder `R_z := δ₁ - μ_{≤ z} * 1_M`. -/
def heathBrownRemainder {R : Type*} [CommRing R] (z : ℕ) (f : F[X]) : R :=
  dirDelta f - dirConv (moebiusTrunc (F := F) (R := R) z) monicInd f

/-- `R_z(f) = 0` for every monic polynomial `f` with `f.natDegree ≤ z`. -/
theorem heathBrownRemainder_eq_zero_of_natDegree_le {R : Type*} [CommRing R] (z : ℕ)
    {f : F[X]} (hf : f.Monic) (hdeg : f.natDegree ≤ z) :
    heathBrownRemainder (F := F) (R := R) z f = 0 := by
  unfold heathBrownRemainder dirConv
  rw [ite_eq_left hf]
  have hsum :
      (∑ d ∈ monicDivisors f, moebiusTrunc (F := F) (R := R) z d * monicInd (f / d)) =
        ∑ d ∈ monicDivisors f, (moebius F d : R) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdm, hdf⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hd
    have hqm := (div_monic_of_mem_monicDivisors hf hd).1
    have hdle : d.natDegree ≤ z := (natDegree_le_of_dvd hdf hf.ne_zero).trans hdeg
    simp [moebiusTrunc, monicInd, hdm, hqm, hdle]
  rw [hsum, sum_monicDivisors_moebius hf, dirDelta, sub_self]

/-- Any `K`-fold convolution power of a function vanishing on degree `≤ z` vanishes on all monic
polynomials of degree `< K * (z + 1)`. -/
theorem dirPow_eq_zero_of_vanish_le {R : Type*} [CommRing R] {g : F[X] → R} (z : ℕ)
    (hg : ∀ f : F[X], f.Monic → f.natDegree ≤ z → g f = 0) :
    ∀ (K : ℕ) (f : F[X]), f.Monic → f.natDegree < K * (z + 1) → dirPow g K f = 0 := by
  intro K
  induction K with
  | zero =>
    intro f _ hlt
    omega
  | succ K ih =>
    intro f hf hlt
    rw [dirPow, dirConv, ite_eq_left hf]
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hdm, _⟩ := (mem_monicDivisors_iff hf.ne_zero).mp hd
    obtain ⟨hqm, hmul, _⟩ := div_monic_of_mem_monicDivisors hf hd
    have hdeg_sum : d.natDegree + (f / d).natDegree = f.natDegree := by
      rw [← hdm.natDegree_mul hqm, hmul]
    by_cases hqle : (f / d).natDegree ≤ z
    · rw [hg (f / d) hqm hqle, mul_zero]
    · have hdlt : d.natDegree < K * (z + 1) := by
        rw [Nat.succ_mul] at hlt
        omega
      rw [ih d hdm hdlt, zero_mul]

/-- Exact binomial expansion of `(δ₁ - A)^{*K}` in the Dirichlet convolution ring. -/
theorem dirPow_sub_binomial {R : Type*} [CommRing R] (A : F[X] → R) :
    ∀ (K : ℕ) (f : F[X]),
      dirPow (fun x => dirDelta x - A x) K f =
        ∑ j ∈ range (K + 1), (-1 : R) ^ j * (K.choose j : R) * dirPow A j f := by
  intro K
  induction K with
  | zero =>
    intro f
    simp [dirPow]
  | succ K ih =>
    intro f
    rw [dirPow, dirConv_sub_right]
    dsimp only
    have h1 : dirConv (dirPow (fun x => dirDelta x - A x) K) dirDelta f =
        dirPow (fun x => dirDelta x - A x) K f :=
      congrFun (dirConv_dirDelta_right_eq (isMonicSupported_dirPow _ K)) f
    have h2 : dirConv (dirPow (fun x => dirDelta x - A x) K) A f =
        ∑ j ∈ range (K + 1), (-1 : R) ^ j * (K.choose j : R) * dirPow A (j + 1) f := by
      have heq : dirPow (fun x => dirDelta x - A x) K =
          fun x => ∑ j ∈ range (K + 1), (-1 : R) ^ j * (K.choose j : R) * dirPow A j x :=
        funext ih
      rw [heq, dirConv_comm, dirConv_finset_sum_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dirConv_const_mul_right]
      dsimp only
      rw [dirConv_comm, dirPow]
    rw [h1, ih f, h2]
    rw [Finset.sum_range_succ' (fun j => (-1 : R) ^ j * ((K + 1).choose j : R) * dirPow A j f)]
    rw [Finset.sum_range_succ' (fun j => (-1 : R) ^ j * (K.choose j : R) * dirPow A j f)]
    have hlast :
        (∑ j ∈ range (K + 1), (-1 : R) ^ j * (K.choose j : R) * dirPow A (j + 1) f) =
          (∑ j ∈ range K, (-1 : R) ^ j * (K.choose j : R) * dirPow A (j + 1) f) +
            (-1 : R) ^ K * (K.choose K : R) * dirPow A (K + 1) f :=
      Finset.sum_range_succ _ K
    have htop :
        (∑ j ∈ range (K + 1), (-1 : R) ^ (j + 1) * ((K + 1).choose (j + 1) : R) * dirPow A (j + 1) f) =
          (∑ j ∈ range K, (-1 : R) ^ (j + 1) * ((K + 1).choose (j + 1) : R) * dirPow A (j + 1) f) +
            (-1 : R) ^ (K + 1) * ((K + 1).choose (K + 1) : R) * dirPow A (K + 1) f :=
      Finset.sum_range_succ _ K
    rw [hlast, htop]
    have hmid :
        (∑ j ∈ range K, (-1 : R) ^ (j + 1) * ((K + 1).choose (j + 1) : R) * dirPow A (j + 1) f) =
          (∑ j ∈ range K, (-1 : R) ^ (j + 1) * (K.choose (j + 1) : R) * dirPow A (j + 1) f) -
          (∑ j ∈ range K, (-1 : R) ^ j * (K.choose j : R) * dirPow A (j + 1) f) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    rw [hmid]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, pow_succ]
    ring

/-- Multiplicativity of `dirPow` on a Dirichlet product: `(A * B)^{*j} = A^{*j} * B^{*j}`. -/
theorem dirPow_dirConv {R : Type*} [CommRing R] (A B : F[X] → R) :
    ∀ j : ℕ, dirPow (dirConv A B) j = dirConv (dirPow A j) (dirPow B j) := by
  intro j
  induction j with
  | zero =>
    rw [dirPow, dirPow, dirPow, dirConv_dirDelta_left_eq isMonicSupported_dirDelta]
  | succ j ih =>
    rw [dirPow, ih, dirPow, dirPow]
    calc
      dirConv (dirConv (dirPow A j) (dirPow B j)) (dirConv A B)
        = dirConv (dirPow A j) (dirConv (dirPow B j) (dirConv A B)) := dirConv_assoc _ _ _
      _ = dirConv (dirPow A j) (dirConv A (dirConv (dirPow B j) B)) := by
          congr 1
          rw [← dirConv_assoc, dirConv_comm (dirPow B j) A, dirConv_assoc]
      _ = dirConv (dirConv (dirPow A j) A) (dirConv (dirPow B j) B) := (dirConv_assoc _ _ _).symm

/-- **Exact Heath–Brown Identity for `moebius` on `F[X]` (Pure Algebra, 0 External Axioms)**:
For EVERY field `F`, EVERY `K ≥ 1`, EVERY truncation degree `z : ℕ`, and EVERY monic polynomial
`f : F[X]` with `f.natDegree < K * (z + 1)`:
`μ(f) = ∑_{j = 1}^K (-1)^(j - 1) * choose K j * (μ_{≤ z}^{*j} * 1_M^{*(j - 1)})(f)`. -/
theorem heath_brown_moebius_identity {R : Type*} [CommRing R] (K z : ℕ)
    {f : F[X]} (hf : f.Monic) (hdeg : f.natDegree < K * (z + 1)) :
    (moebius F f : R) =
      ∑ j ∈ Finset.Icc 1 K,
        (-1 : R) ^ (j - 1) * (K.choose j : R) *
          dirConv (dirPow (moebiusTrunc (F := F) (R := R) z) j) (dirPow monicInd (j - 1)) f := by
  let A : F[X] → R := dirConv (moebiusTrunc (F := F) (R := R) z) monicInd
  have hzero : dirConv (moebiusM (F := F) (R := R)) (dirPow (heathBrownRemainder z) K) f = 0 := by
    rw [dirConv, ite_eq_left hf]
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hqm, _, hqd⟩ := div_monic_of_mem_monicDivisors hf hd
    have hqdeg : (f / d).natDegree < K * (z + 1) :=
      lt_of_le_of_lt (natDegree_le_of_dvd ((mem_monicDivisors_iff hf.ne_zero).mp hqd).2 hf.ne_zero) hdeg
    rw [dirPow_eq_zero_of_vanish_le z (fun g hg hgd =>
      heathBrownRemainder_eq_zero_of_natDegree_le z hg hgd) K (f / d) hqm hqdeg, mul_zero]
  have hexp : dirConv (moebiusM (F := F) (R := R)) (dirPow (heathBrownRemainder z) K) f =
      (moebius F f : R) +
        ∑ j ∈ Finset.Icc 1 K,
          (-1 : R) ^ j * (K.choose j : R) *
            dirConv (dirPow (moebiusTrunc (F := F) (R := R) z) j) (dirPow monicInd (j - 1)) f := by
    have hbin : dirPow (heathBrownRemainder (F := F) (R := R) z) K =
        fun x => ∑ j ∈ range (K + 1), (-1 : R) ^ j * (K.choose j : R) * dirPow A j x :=
      funext (dirPow_sub_binomial A K)
    rw [hbin, dirConv_finset_sum_right, Finset.sum_range_succ']
    have h0 : dirConv (moebiusM (F := F) (R := R))
        (fun x => (-1 : R) ^ 0 * (K.choose 0 : R) * dirPow A 0 x) f = (moebius F f : R) := by
      rw [dirConv_const_mul_right, dirPow, dirConv_dirDelta_right_eq isMonicSupported_moebiusM]
      simp [moebiusM, hf]
    rw [h0, add_comm]
    congr 1
    have hIcc : Finset.Icc 1 K = (range K).image (· + 1) := by
      ext j
      simp only [Finset.mem_Icc, mem_image, mem_range]
      constructor
      · intro ⟨h1, hK⟩
        exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dirConv_const_mul_right]
    dsimp only
    rw [Nat.succ_sub_one]
    congr 1
    rw [dirPow_dirConv, show dirPow (monicInd (F := F) (R := R)) (i + 1) =
        dirConv (dirPow monicInd i) monicInd from rfl,
      dirConv_comm (dirPow monicInd i) monicInd]
    have hcancel :
        dirConv (moebiusM (F := F) (R := R))
          (dirConv (dirPow (moebiusTrunc z) (i + 1)) (dirConv monicInd (dirPow monicInd i))) =
          dirConv (dirPow (moebiusTrunc z) (i + 1)) (dirPow monicInd i) := by
      calc
        dirConv moebiusM (dirConv (dirPow (moebiusTrunc z) (i + 1)) (dirConv monicInd (dirPow monicInd i)))
          = dirConv (dirPow (moebiusTrunc z) (i + 1))
              (dirConv moebiusM (dirConv monicInd (dirPow monicInd i))) := by
            rw [← dirConv_assoc, dirConv_comm moebiusM (dirPow (moebiusTrunc z) (i + 1)),
              dirConv_assoc]
        _ = dirConv (dirPow (moebiusTrunc z) (i + 1))
              (dirConv (dirConv moebiusM monicInd) (dirPow monicInd i)) := by
            rw [dirConv_assoc]
        _ = dirConv (dirPow (moebiusTrunc z) (i + 1)) (dirPow monicInd i) := by
            rw [dirConv_moebiusM_monicInd, dirConv_dirDelta_left_eq (isMonicSupported_dirPow _ i)]
    exact congrFun hcancel f
  have hneg :
      (∑ j ∈ Finset.Icc 1 K,
          (-1 : R) ^ j * (K.choose j : R) *
            dirConv (dirPow (moebiusTrunc (F := F) (R := R) z) j) (dirPow monicInd (j - 1)) f) =
        -(∑ j ∈ Finset.Icc 1 K,
          (-1 : R) ^ (j - 1) * (K.choose j : R) *
            dirConv (dirPow (moebiusTrunc (F := F) (R := R) z) j) (dirPow monicInd (j - 1)) f) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow : (-1 : R) ^ j = -((-1 : R) ^ (j - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
      ring
    rw [hpow]
    ring
  rw [hexp, hneg] at hzero
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hzero)

/-- **Heath–Brown Bilinear Degree-Splitting Identity on `M F n`**:
For any `K, z, n` with `n < K * (z + 1)` and any test weight `W : F[X] → R`, `∑_{f ∈ M F n} μ(f) W(f)`
decomposes exactly into an alternating binomial combination of bilinear `(A, B)` sums over
`a + b = n`, `A ∈ M F a`, `B ∈ M F (n - a)` with `α_j = μ_{≤ z}^{*j}` and `β_j = 1_M^{*(j - 1)}`. -/
theorem heath_brown_bilinear_split [Fintype F] {R : Type*} [CommRing R]
    (K z n : ℕ) (hn : n < K * (z + 1)) (W : F[X] → R) :
    (∑ f : M F n, (moebius F f.val : R) * W f.val) =
      ∑ j ∈ Finset.Icc 1 K,
        (-1 : R) ^ (j - 1) * (K.choose j : R) *
          ∑ a ∈ range (n + 1), ∑ A : M F a, ∑ B : M F (n - a),
            dirPow (moebiusTrunc (F := F) (R := R) z) j A.val *
              dirPow (monicInd (F := F) (R := R)) (j - 1) B.val * W (A.val * B.val) := by
  have hpt : ∀ f : M F n,
      (moebius F f.val : R) * W f.val =
        ∑ j ∈ Finset.Icc 1 K,
          (-1 : R) ^ (j - 1) * (K.choose j : R) *
            (dirConv (dirPow (moebiusTrunc (F := F) (R := R) z) j)
              (dirPow monicInd (j - 1)) f.val * W f.val) := fun f => by
    rw [heath_brown_moebius_identity K z f.2.1 (f.2.2.symm ▸ hn), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, sum_M_dirConv_mul]

end HeathBrownIdentity

/-! ## Section 3: Polynomial Ramanujan Sums & Exact Fourth-Moment Expansion of `reflectionKernelAtZero` -/

section RamanujanAndFourthMoment

variable {F : Type*} [Field F]

theorem residueCoeff_add (Q A B : F[X]) :
    residueCoeff F Q (A + B) = residueCoeff F Q A + residueCoeff F Q B := by
  simp [residueCoeff, add_modByMonic]

theorem residueCoeff_neg (Q A : F[X]) :
    residueCoeff F Q (-A) = -residueCoeff F Q A := by
  simp [residueCoeff, neg_modByMonic]

theorem residueCoeff_zero (Q : F[X]) : residueCoeff F Q 0 = 0 := by
  simp [residueCoeff]

theorem residueCoeff_eq_of_dvd_sub {Q A B : F[X]} (hQ : Q.Monic) (hdvd : Q ∣ A - B) :
    residueCoeff F Q A = residueCoeff F Q B := by
  unfold residueCoeff
  rw [modByMonic_eq_of_dvd_sub hQ hdvd]

theorem residueChar_add (ψ : AddChar F ℂ) (Q A B : F[X]) :
    residueChar F ψ Q (A + B) = residueChar F ψ Q A * residueChar F ψ Q B := by
  unfold residueChar
  rw [residueCoeff_add, ψ.map_add_eq_mul]

theorem residueChar_zero (ψ : AddChar F ℂ) (Q : F[X]) :
    residueChar F ψ Q 0 = 1 := by
  unfold residueChar
  rw [residueCoeff_zero, ψ.map_zero_eq_one]

theorem residueChar_eq_of_dvd_sub (ψ : AddChar F ℂ) {Q A B : F[X]} (hQ : Q.Monic)
    (hdvd : Q ∣ A - B) :
    residueChar F ψ Q A = residueChar F ψ Q B := by
  unfold residueChar
  rw [residueCoeff_eq_of_dvd_sub hQ hdvd]

theorem conj_addChar_eq_neg [Fintype F] (ψ : AddChar F ℂ) (a : F) :
    conj (ψ a) = ψ (-a) := by
  have hunit : ‖ψ a‖ = 1 := by
    have hpow : (ψ a) ^ Fintype.card F = 1 := by
      obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := a)
      rw [← ψ.map_nsmul_eq_pow, hk, mul_nsmul, addOrderOf_nsmul_eq_zero,
        smul_zero, ψ.map_zero_eq_one]
    have hnorm : ‖ψ a‖ ^ Fintype.card F = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card F := Fintype.card_pos (α := F)
    have hnn : 0 ≤ ‖ψ a‖ := norm_nonneg _
    exact (pow_eq_one_iff_of_nonneg hnn hpos.ne').mp hnorm
  have hmul : ψ a * conj (ψ a) = 1 := by
    rw [Complex.mul_conj', hunit]
    simp
  have hmul' : ψ a * ψ (-a) = 1 := by
    rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one]
  have hne : ψ a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hmul'.symm)

theorem conj_residueChar [Fintype F] (ψ : AddChar F ℂ) (Q A : F[X]) :
    conj (residueChar F ψ Q A) = residueChar F ψ Q (-A) := by
  unfold residueChar
  rw [conj_addChar_eq_neg, residueCoeff_neg]

/-- Scaling invariance of `residueCoeff`: `residueCoeff F (d * g) (d * A) = residueCoeff F g A`
for any monic `d, g` with `0 < g.natDegree`. -/
theorem residueCoeff_mul_left {d g : F[X]} (hd : d.Monic) (hg : g.Monic) (hgpos : 0 < g.natDegree)
    (A : F[X]) :
    residueCoeff F (d * g) (d * A) = residueCoeff F g A := by
  have hmod : (d * A) %ₘ (d * g) = d * (A %ₘ g) := by
    have hrem_deg : (d * (A %ₘ g)).degree < (d * g).degree := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hd.ne_zero) (degree_modByMonic_lt A hg)
    have hdvd : d * g ∣ d * (A %ₘ g) - d * A := by
      obtain ⟨q, hq⟩ := dvd_modByMonic_sub A g
      refine ⟨q, ?_⟩
      calc
        d * (A %ₘ g) - d * A = d * (A %ₘ g - A) := by ring
        _ = d * (g * q) := by rw [hq]
        _ = d * g * q := by ring
    have hself := (modByMonic_eq_self_iff (hd.mul hg)).mpr hrem_deg
    exact (modByMonic_eq_of_dvd_sub (hd.mul hg) hdvd).symm.trans hself
  unfold residueCoeff
  rw [hmod, hd.natDegree_mul hg]
  have hr_le : (A %ₘ g).natDegree ≤ g.natDegree - 1 := by
    have hlt := natDegree_modByMonic_lt A hg (fun h1 => by rw [h1, natDegree_one] at hgpos; omega)
    omega
  rw [show d.natDegree + g.natDegree - 1 = d.natDegree + (g.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl hr_le, coeff_natDegree, hd.leadingCoeff, one_mul]

/-- Complete additive orthogonality over `V F d` modulo a monic `g ∈ M F d`:
`∑_{u ∈ V F d} residueChar F ψ g (u * Δ) = q^d` if `g ∣ Δ`, else `0`. -/
theorem sum_V_residueChar_eq_ite [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {d : ℕ} {g : F[X]} (hg : g ∈ M F d) (Δ : F[X]) :
    (∑ u : V F d, residueChar F ψ g (u.val * Δ)) =
      if g ∣ Δ then (Fintype.card F : ℂ) ^ d else 0 := by
  cases d with
  | zero =>
    have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg.1 hg.2
    subst hg1
    have hV0 : (Finset.univ : Finset (V F 0)) = {0} := by
      ext u
      simp only [mem_univ, mem_singleton, true_iff]
      exact Subtype.ext ((mem_V_zero_iff F).mp u.2)
    rw [hV0, Finset.sum_singleton]
    simp [residueChar_zero]
  | succ d' =>
    let χ : AddChar (V F (d' + 1)) ℂ :=
      ψ.compAddMonoidHom
        { toFun := fun u => residueCoeff F g (u.val * Δ)
          map_zero' := by simp [residueCoeff_zero]
          map_add' := fun a b => by
            change residueCoeff F g ((a.val + b.val) * Δ) = _
            rw [add_mul, residueCoeff_add] }
    have hχ_iff : χ = 0 ↔ g ∣ Δ := by
      rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
      constructor
      · intro hall
        by_contra hndvd
        let r : F[X] := Δ %ₘ g
        have hr0 : r ≠ 0 := mt (Polynomial.modByMonic_eq_zero_iff_dvd hg.1).mp hndvd
        have hgdeg : g.natDegree = d' + 1 := hg.2
        have hrlt : r.natDegree < d' + 1 := by
          have hlt := natDegree_modByMonic_lt Δ hg.1 (fun h1 => by rw [h1, natDegree_one] at hgdeg; omega)
          change (Δ %ₘ g).natDegree < d' + 1
          omega
        obtain ⟨c, hc⟩ := AddChar.ne_one_iff.mp hψ
        let a : F := c / r.leadingCoeff
        let j : ℕ := d' - r.natDegree
        have hjlt : j < d' + 1 := by omega
        let u : V F (d' + 1) := ⟨monomial j a, Polynomial.monomial_coe_mem_degreeLT ⟨j, hjlt⟩ a⟩
        have hrem : (u.val * Δ) %ₘ g = (u.val * r) %ₘ g := by
          have hrmod : r %ₘ g = r := (modByMonic_eq_self_iff hg.1).mpr (degree_modByMonic_lt Δ hg.1)
          rw [mul_modByMonic u.val Δ, mul_modByMonic u.val r, hrmod]
        have hdeg_ur : (u.val * r).degree < g.degree := by
          rw [degree_eq_natDegree hg.1.ne_zero, hg.2]
          apply lt_of_le_of_lt
            (degree_mul_le_of_le (degree_monomial_le _ _) degree_le_natDegree)
          rw [← Nat.cast_add, Nat.cast_lt]
          omega
        have hcoeff : residueCoeff F g (u.val * Δ) = c := by
          unfold residueCoeff
          rw [hrem, (modByMonic_eq_self_iff hg.1).mpr hdeg_ur, hg.2, Nat.add_sub_cancel]
          change (monomial j a * r).coeff d' = c
          rw [show d' = r.natDegree + j by omega, coeff_monomial_mul, coeff_natDegree]
          exact div_mul_cancel₀ c (leadingCoeff_ne_zero.mpr hr0)
        exact hc (by simpa [χ, hcoeff] using hall u)
      · intro hdvd u
        change ψ (residueCoeff F g (u.val * Δ)) = 1
        have h0 : g ∣ u.val * Δ - 0 := by simpa using dvd_mul_of_dvd_right hdvd u.val
        rw [residueCoeff_eq_of_dvd_sub hg.1 h0, residueCoeff_zero, ψ.map_zero_eq_one]
    change (∑ u : V F (d' + 1), χ u) = _
    rw [AddChar.sum_eq_ite]
    by_cases hdvd : g ∣ Δ
    · rw [ite_eq_left (hχ_iff.mpr hdvd), ite_eq_left hdvd, card_V, Nat.cast_pow]
    · rw [ite_eq_right (mt hχ_iff.mp hdvd), ite_eq_right hdvd]

/-- Polynomial Ramanujan sum `c_Q(Δ) = ∑_{w ∈ U(Q)} e_Q(w * Δ)`. -/
def ramanujanSum [Fintype F] {R₀ : ℕ} (ψ : AddChar F ℂ) (Q : M F R₀) (Δ : F[X]) : ℂ :=
  ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
    residueChar F ψ Q.val (w.val * Δ)

/-- Exact Möbius coprimality filter identity for `w` against a monic modulus `Q`. -/
theorem coprime_indicator_eq_sum_monicDivisors {R : Type*} [CommRing R] {Q : F[X]} (hQ : Q.Monic)
    (w : F[X]) :
    (if IsCoprime w Q then (1 : R) else 0) =
      ∑ d ∈ monicDivisors Q, if d ∣ w then (moebius F d : R) else 0 := by
  let g0 := EuclideanDomain.gcd w Q
  have hg0Q : g0 ∣ Q := EuclideanDomain.gcd_dvd_right w Q
  have hg0w : g0 ∣ w := EuclideanDomain.gcd_dvd_left w Q
  have hg0nz : g0 ≠ 0 := fun hz => hQ.ne_zero (zero_dvd_iff.mp (hz ▸ hg0Q))
  let G : F[X] := normalize g0
  have hGm : G.Monic := Polynomial.monic_normalize hg0nz
  have hGg : Associated G g0 := normalize_associated g0
  have hGQ : G ∣ Q := hGg.dvd_iff_dvd_left.mpr hg0Q
  have hGw : G ∣ w := hGg.dvd_iff_dvd_left.mpr hg0w
  have hfilt : (monicDivisors Q).filter (fun d => d ∣ w) = monicDivisors G := by
    ext d
    rw [mem_filter, mem_monicDivisors_iff hQ.ne_zero, mem_monicDivisors_iff hGm.ne_zero]
    constructor
    · rintro ⟨⟨hdm, hdQ⟩, hdw⟩
      exact ⟨hdm, hGg.dvd_iff_dvd_right.mpr (EuclideanDomain.dvd_gcd hdw hdQ)⟩
    · rintro ⟨hdm, hdG⟩
      exact ⟨⟨hdm, hdG.trans hGQ⟩, hdG.trans hGw⟩
  rw [← Finset.sum_filter, hfilt, sum_monicDivisors_moebius hGm]
  have hG1 : G = 1 ↔ IsCoprime w Q := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    constructor
    · intro h1
      exact hGg.isUnit_iff.mp (h1 ▸ isUnit_one)
    · intro hu
      exact Polynomial.eq_one_of_monic_natDegree_zero hGm
        (Polynomial.natDegree_eq_zero_of_isUnit (hGg.isUnit_iff.mpr hu))
  by_cases hc : IsCoprime w Q
  · rw [ite_eq_left hc, ite_eq_left (hG1.mpr hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt hG1.mp hc)]

/-- **Exact Polynomial Ramanujan Sum Identity**:
For EVERY finite field `F`, nontrivial `ψ : AddChar F ℂ`, monic `Q ∈ M F R₀`, and `Δ ∈ F[X]`:
`ramanujanSum ψ Q Δ = ∑_{g ∈ monicDivisors Q, g ∣ Δ} μ(Q / g) * q ^ (deg g)`. -/
theorem ramanujanSum_eq_sum_divisors [Fintype F] {R₀ : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : M F R₀) (Δ : F[X]) :
    ramanujanSum ψ Q Δ =
      ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ Δ),
        (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree := by
  have hQ : Q.val.Monic := Q.2.1
  have hQn : Q.val.natDegree = R₀ := Q.2.2
  have hexp : ramanujanSum ψ Q Δ =
      ∑ d ∈ monicDivisors Q.val,
        (moebius F d : ℂ) *
          ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => d ∣ w.val),
            residueChar F ψ Q.val (w.val * Δ) := by
    unfold ramanujanSum
    rw [Finset.sum_filter]
    have hpt : ∀ w : V F R₀,
        (if IsCoprime w.val Q.val then residueChar F ψ Q.val (w.val * Δ) else 0) =
          ∑ d ∈ monicDivisors Q.val,
            (if d ∣ w.val then (moebius F d : ℂ) * residueChar F ψ Q.val (w.val * Δ) else 0) := by
      intro w
      have h1 : (if IsCoprime w.val Q.val then residueChar F ψ Q.val (w.val * Δ) else 0) =
          (if IsCoprime w.val Q.val then (1 : ℂ) else 0) * residueChar F ψ Q.val (w.val * Δ) := by
        split_ifs <;> simp
      rw [h1, coprime_indicator_eq_sum_monicDivisors hQ w.val, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  have hinner : ∀ d ∈ monicDivisors Q.val,
      (∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => d ∣ w.val),
          residueChar F ψ Q.val (w.val * Δ)) =
        if Q.val / d ∣ Δ then (Fintype.card F : ℂ) ^ (Q.val / d).natDegree else 0 := by
    intro d hd
    obtain ⟨hdm, _⟩ := (mem_monicDivisors_iff hQ.ne_zero).mp hd
    obtain ⟨hqm, hmul, _⟩ := div_monic_of_mem_monicDivisors hQ hd
    let g := Q.val / d
    have hdeg_add : d.natDegree + g.natDegree = R₀ := by
      rw [← hdm.natDegree_mul hqm, hmul, hQn]
    have hbij :
        (∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => d ∣ w.val),
            residueChar F ψ Q.val (w.val * Δ)) =
          ∑ u : V F g.natDegree, residueChar F ψ g (u.val * Δ) := by
      symm
      refine Finset.sum_nbij'
        (fun u : V F g.natDegree =>
          ⟨d * u.val, Polynomial.mem_degreeLT.mpr (by
            by_cases hu : u.val = 0
            · simp [hu]
            · have hult : u.val.natDegree < g.natDegree := by
                have h := Polynomial.mem_degreeLT.mp u.2
                rwa [degree_eq_natDegree hu, Nat.cast_lt] at h
              rw [degree_eq_natDegree (mul_ne_zero hdm.ne_zero hu),
                natDegree_mul hdm.ne_zero hu, Nat.cast_lt]
              omega)⟩)
        (fun w : V F R₀ =>
          if hdw : d ∣ w.val then
            ⟨w.val / d, Polynomial.mem_degreeLT.mpr (by
              by_cases hw : w.val / d = 0
              · simp [hw]
              · have hmulw : d * (w.val / d) = w.val := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdw
                have hw0 : w.val ≠ 0 := by rw [← hmulw]; exact mul_ne_zero hdm.ne_zero hw
                have hwlt : w.val.natDegree < R₀ := by
                  have h := Polynomial.mem_degreeLT.mp w.2
                  rwa [degree_eq_natDegree hw0, Nat.cast_lt] at h
                have hdegw := congrArg Polynomial.natDegree hmulw
                rw [natDegree_mul hdm.ne_zero hw] at hdegw
                rw [degree_eq_natDegree hw, Nat.cast_lt]
                omega)⟩
          else 0)
        (fun u _ => mem_filter.mpr ⟨mem_univ _, dvd_mul_right d u.val⟩)
        (fun _ _ => mem_univ _)
        (fun u _ => by
          have hdvd : d ∣ d * u.val := dvd_mul_right d u.val
          simp only [dite_eq_left hdvd]
          exact Subtype.ext (mul_left_cancel₀ hdm.ne_zero
            (EuclideanDomain.mul_div_cancel' hdm.ne_zero hdvd)))
        (fun w hw => by
          have hdw : d ∣ w.val := (mem_filter.mp hw).2
          simp only [dite_eq_left hdw]
          exact Subtype.ext (EuclideanDomain.mul_div_cancel' hdm.ne_zero hdw))
        (fun u _ => ?_)
      dsimp only
      by_cases hg0 : g.natDegree = 0
      · have hu0 : u.val = 0 := by
          by_contra hu
          have h : u.val.degree < ((0 : ℕ) : WithBot ℕ) := by
            have h' := Polynomial.mem_degreeLT.mp u.2
            simpa only [hg0] using h'
          rw [degree_eq_natDegree hu] at h
          exact absurd h (by simp)
        simp [hu0, residueChar_zero]
      · have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero hg0
        unfold residueChar
        rw [← hmul, mul_assoc, residueCoeff_mul_left hdm hqm hgpos (u.val * Δ)]
    rw [hbij]
    exact sum_V_residueChar_eq_ite ψ hψ ⟨hqm, rfl⟩ Δ
  rw [hexp]
  have hstep :
      (∑ d ∈ monicDivisors Q.val,
          (moebius F d : ℂ) *
            ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => d ∣ w.val),
              residueChar F ψ Q.val (w.val * Δ)) =
        ∑ d ∈ monicDivisors Q.val,
          (moebius F d : ℂ) *
            if Q.val / d ∣ Δ then (Fintype.card F : ℂ) ^ (Q.val / d).natDegree else 0 :=
    Finset.sum_congr rfl fun d hd => by rw [hinner d hd]
  rw [hstep, Finset.sum_filter]
  refine Finset.sum_nbij' (fun d => Q.val / d) (fun g => Q.val / g)
    (fun d hd => (div_monic_of_mem_monicDivisors hQ hd).2.2)
    (fun g hg => (div_monic_of_mem_monicDivisors hQ hg).2.2)
    (fun d hd => div_div_monic_self hQ hd)
    (fun g hg => div_div_monic_self hQ hg)
    (fun d hd => by
      rw [div_div_monic_self hQ hd]
      split_ifs <;> simp)

/-- Pointwise divisor bound on the polynomial Ramanujan sum:
`‖ramanujanSum ψ Q Δ‖ ≤ ∑_{g ∣ Q, g ∣ Δ} q ^ (deg g)`. -/
theorem norm_ramanujanSum_le_sum_divisors [Fintype F] {R₀ : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : M F R₀) (Δ : F[X]) :
    ‖ramanujanSum ψ Q Δ‖ ≤
      ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ Δ),
        (Fintype.card F : ℝ) ^ g.natDegree := by
  rw [ramanujanSum_eq_sum_divisors ψ hψ Q Δ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hμ : ‖(moebius F (Q.val / g) : ℂ)‖ ≤ 1 := by
    unfold moebius
    by_cases hsq : Squarefree (Q.val / g)
    · rw [hsq.moebius_eq]
      push_cast
      rw [norm_pow, norm_neg, norm_one, one_pow]
    · simp [UniqueFactorizationMonoid.moebius, hsq]
  exact mul_le_of_le_one_left (by positivity) hμ

/-- Total non-dependent modular inverse `modInv A Q = bezoutLeft h` when `IsCoprime A Q`, else `0`. -/
def modInv (A Q : F[X]) : F[X] :=
  if h : IsCoprime A Q then bezoutLeft h else 0

theorem modInv_mul_sub_one_dvd {A Q : F[X]} (h : IsCoprime A Q) :
    Q ∣ modInv A Q * A - 1 := by
  unfold modInv
  rw [dite_eq_left h]
  have hbez : bezoutLeft h * A + bezoutRight h * Q = 1 := h.choose_spec.choose_spec
  exact ⟨-bezoutRight h, by linear_combination hbez⟩

/-- The `Q`-independent 4-tuple numerator polynomial
`𝒩(A₁, A₂, A₃, A₄; r₁, r₂, r₃, r₄) = r₁ A₂ A₃ A₄ + r₂ A₁ A₃ A₄ - r₃ A₁ A₂ A₄ - r₄ A₁ A₂ A₃`. -/
def fourTupleNumerator (A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]) : F[X] :=
  r₁ * A₂ * A₃ * A₄ + r₂ * A₁ * A₃ * A₄ - r₃ * A₁ * A₂ * A₄ - r₄ * A₁ * A₂ * A₃

/-- The modular 4-tuple frequency difference `Δ_Q = r₁ Ā₁ + r₂ Ā₂ - r₃ Ā₃ - r₄ Ā₄`. -/
def fourTupleDelta (Q A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]) : F[X] :=
  r₁ * modInv A₁ Q + r₂ * modInv A₂ Q - r₃ * modInv A₃ Q - r₄ * modInv A₄ Q

/-- **Exact `Q`-Independence Equivalence for Fourth-Moment Congruences**:
For any `Q` coprime to `A₁, A₂, A₃, A₄` and any divisor `g ∣ Q`:
`g ∣ (r₁ Ā₁ + r₂ Ā₂ - r₃ Ā₃ - r₄ Ā₄) ↔ g ∣ fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄`. -/
theorem dvd_fourTupleNumerator_iff {Q g A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]}
    (hgQ : g ∣ Q)
    (h1 : IsCoprime A₁ Q) (h2 : IsCoprime A₂ Q) (h3 : IsCoprime A₃ Q) (h4 : IsCoprime A₄ Q) :
    g ∣ fourTupleDelta Q A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ ↔
      g ∣ fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
  have hd1 : g ∣ modInv A₁ Q * A₁ - 1 := hgQ.trans (modInv_mul_sub_one_dvd h1)
  have hd2 : g ∣ modInv A₂ Q * A₂ - 1 := hgQ.trans (modInv_mul_sub_one_dvd h2)
  have hd3 : g ∣ modInv A₃ Q * A₃ - 1 := hgQ.trans (modInv_mul_sub_one_dvd h3)
  have hd4 : g ∣ modInv A₄ Q * A₄ - 1 := hgQ.trans (modInv_mul_sub_one_dvd h4)
  have hprod_diff :
      g ∣ A₁ * A₂ * A₃ * A₄ * fourTupleDelta Q A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ -
            fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
    have hEq :
        A₁ * A₂ * A₃ * A₄ * fourTupleDelta Q A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ -
            fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ =
          r₁ * A₂ * A₃ * A₄ * (modInv A₁ Q * A₁ - 1) +
          r₂ * A₁ * A₃ * A₄ * (modInv A₂ Q * A₂ - 1) -
          r₃ * A₁ * A₂ * A₄ * (modInv A₃ Q * A₃ - 1) -
          r₄ * A₁ * A₂ * A₃ * (modInv A₄ Q * A₄ - 1) := by
      unfold fourTupleDelta fourTupleNumerator
      ring
    rw [hEq]
    exact dvd_sub (dvd_sub (dvd_add
      (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
      (dvd_mul_of_dvd_right hd3 _)) (dvd_mul_of_dvd_right hd4 _)
  have hcop : IsCoprime g (A₁ * A₂ * A₃ * A₄) := by
    have hcQ : IsCoprime Q (A₁ * A₂ * A₃ * A₄) :=
      (((h1.symm.mul_right h2.symm).mul_right h3.symm).mul_right h4.symm)
    obtain ⟨a, b, hab⟩ := hcQ
    obtain ⟨c, hc⟩ := hgQ
    exact ⟨a * c, b, by rw [hc] at hab; linear_combination hab⟩
  constructor
  · intro hΔ
    have hm := dvd_mul_of_dvd_right hΔ (A₁ * A₂ * A₃ * A₄)
    have hsub := dvd_sub hm hprod_diff
    simpa [sub_sub_cancel] using hsub
  · intro hN
    have hm : g ∣ A₁ * A₂ * A₃ * A₄ * fourTupleDelta Q A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
      have hadd := dvd_add hprod_diff hN
      simpa [sub_add_cancel] using hadd
    exact hcop.dvd_of_dvd_mul_left hm

/-- **Exact Radical-Separated Divisor-Telescoping Identity for Summed Ramanujan Sums**:
For EVERY `R₀ : ℕ`, nonzero `M : F[X]`, and arbitrary `𝒩 : F[X]` (both `𝒩 = 0` and `𝒩 ≠ 0`):
`∑_{Q ∈ M F R₀, (Q, M) = 1} ∑_{g ∈ monicDivisors Q, g ∣ 𝒩} μ(Q / g) * q ^ deg g`
`= ∑_{d = 0}^{R₀} q ^ d * #{g ∈ M F d | (g, M) = 1 ∧ g ∣ 𝒩} * radicalSmoothWeight M (R₀ - d)`. -/
theorem sum_M_ramanujan_divisors_coprime_eq_telescoped [Fintype F]
    (R₀ : ℕ) {N₀ : F[X]} (hN₀ : N₀ ≠ 0) (𝒩 : F[X]) :
    (∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
        ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ 𝒩),
          (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree) =
      ∑ d ∈ range (R₀ + 1),
        (Fintype.card F : ℂ) ^ d *
          (((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card : ℂ) *
          radicalSmoothWeight (F := F) (R := ℂ) N₀ (R₀ - d) := by
  let g₁ : F[X] → ℂ := fun g =>
    if g.Monic ∧ IsCoprime g N₀ ∧ g ∣ 𝒩 then (Fintype.card F : ℂ) ^ g.natDegree else 0
  let g₂ : F[X] → ℂ := coprimeMoebiusM (F := F) (R := ℂ) N₀
  have hLHS :
      (∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
          ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ 𝒩),
            (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree) =
        ∑ Q : OddTwin.M F R₀, dirConv g₁ g₂ Q.val * (1 : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [mul_one, dirConv, ite_eq_left Q.2.1, Finset.sum_filter]
    by_cases hQN : IsCoprime Q.val N₀
    · rw [ite_eq_left hQN]
      refine Finset.sum_congr rfl fun g hg => ?_
      obtain ⟨hgm, hgQ⟩ := (mem_monicDivisors_iff Q.2.1.ne_zero).mp hg
      obtain ⟨hqm, hmul, _⟩ := div_monic_of_mem_monicDivisors Q.2.1 hg
      have hcop_g : IsCoprime g N₀ := by
        obtain ⟨a, b, hab⟩ := hQN
        obtain ⟨c, hc⟩ := hgQ
        exact ⟨a * c, b, by rw [hc] at hab; linear_combination hab⟩
      have hcop_e : IsCoprime (Q.val / g) N₀ := by
        obtain ⟨a, b, hab⟩ := hQN
        exact ⟨a * g, b, by rw [← hmul] at hab; linear_combination hab⟩
      dsimp only [g₁, g₂, coprimeMoebiusM]
      by_cases hgN : g ∣ 𝒩
      · simp [hgm, hqm, hcop_g, hcop_e, hgN, mul_comm]
      · simp [hgN]
    · rw [ite_eq_right hQN]
      symm
      refine Finset.sum_eq_zero fun g hg => ?_
      obtain ⟨_, hmul, _⟩ := div_monic_of_mem_monicDivisors Q.2.1 hg
      dsimp only [g₁, g₂, coprimeMoebiusM]
      by_cases h1 : g.Monic ∧ IsCoprime g N₀ ∧ g ∣ 𝒩
      · have hne : ¬ IsCoprime (Q.val / g) N₀ := fun he =>
          hQN (hmul ▸ h1.2.1.mul_left he)
        simp [h1, hne]
      · simp [h1]
  rw [hLHS, sum_M_dirConv_mul (W := fun _ => (1 : ℂ))]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hinner :
      (∑ A : OddTwin.M F d, ∑ B : OddTwin.M F (R₀ - d), g₁ A.val * g₂ B.val * (1 : ℂ)) =
        (∑ A : OddTwin.M F d, g₁ A.val) * (∑ B : OddTwin.M F (R₀ - d), g₂ B.val) := by
    simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hinner]
  have hA : (∑ A : OddTwin.M F d, g₁ A.val) =
      (Fintype.card F : ℂ) ^ d *
        (((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card : ℂ) := by
    dsimp only [g₁]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [A.2.1, A.2.2]
  have hB : (∑ B : OddTwin.M F (R₀ - d), g₂ B.val) = radicalSmoothWeight (F := F) (R := ℂ) N₀ (R₀ - d) := by
    rw [← sum_M_moebius_coprime_eq_smooth_sub (F := F) (R := ℂ) hN₀ (R₀ - d), Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [g₂, coprimeMoebiusM, B.2.1]
  rw [hA, hB]

/-- Inner coefficient `reflCoeff ψ α A r = if r = 0 then 0 else α A * ψ (-r_{H-1})`. -/
def reflCoeff [Fintype F] {a H : ℕ} (ψ : AddChar F ℂ) (α : M F a → ℂ)
    (A : M F a) (r : V F H) : ℂ :=
  if r = 0 then 0 else α A * ψ (-(r.val.coeff (H - 1)))

/-- 4-tuple coefficient product for expanding `‖reflectionInner H ψ Q w α‖^4`. -/
def refl4Coeff [Fintype F] {a H : ℕ} (ψ : AddChar F ℂ) (α : M F a → ℂ)
    (x₁ x₂ x₃ x₄ : M F a × V F H) : ℂ :=
  reflCoeff ψ α x₁.1 x₁.2 * reflCoeff ψ α x₂.1 x₂.2 *
    conj (reflCoeff ψ α x₃.1 x₃.2) * conj (reflCoeff ψ α x₄.1 x₄.2)

/-- Exact Ramanujan-sum expansion of the unit-residue fourth moment of `reflectionInner` at fixed `Q`. -/
theorem sum_unit_norm_reflectionInner_pow_four [Fintype F] {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (Q : M F R₀) (α : M F a → ℂ) :
    (∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        ((‖reflectionInner H ψ Q w.val α‖ ^ 4 : ℝ) : ℂ)) =
      ∑ x₁ ∈ ((Finset.univ : Finset (M F a)).filter (fun A => IsCoprime A.val Q.val)) ×ˢ
            (Finset.univ : Finset (V F H)),
      ∑ x₂ ∈ ((Finset.univ : Finset (M F a)).filter (fun A => IsCoprime A.val Q.val)) ×ˢ
            (Finset.univ : Finset (V F H)),
      ∑ x₃ ∈ ((Finset.univ : Finset (M F a)).filter (fun A => IsCoprime A.val Q.val)) ×ˢ
            (Finset.univ : Finset (V F H)),
      ∑ x₄ ∈ ((Finset.univ : Finset (M F a)).filter (fun A => IsCoprime A.val Q.val)) ×ˢ
            (Finset.univ : Finset (V F H)),
        refl4Coeff ψ α x₁ x₂ x₃ x₄ *
          ramanujanSum ψ Q (fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
            x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
  let S : Finset (M F a × V F H) :=
    ((Finset.univ : Finset (M F a)).filter (fun A => IsCoprime A.val Q.val)) ×ˢ
      (Finset.univ : Finset (V F H))
  have hrefl (w : F[X]) :
      reflectionInner H ψ Q w α =
        ∑ x ∈ S, reflCoeff ψ α x.1 x.2 *
          residueChar F ψ Q.val (w * (x.2.val * modInv x.1.val Q.val)) := by
    unfold reflectionInner
    rw [Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA : IsCoprime A.val Q.val
    · rw [dite_eq_left hA, ite_eq_left hA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold reflCoeff modInv
      rw [dite_eq_left hA]
      by_cases hr : r = 0
      · simp [hr]
      · simp only [ite_eq_right hr]
        rw [mul_assoc (α A), mul_assoc w]
    · simp [hA]
  have hconj (w : F[X]) :
      conj (reflectionInner H ψ Q w α) =
        ∑ x ∈ S, conj (reflCoeff ψ α x.1 x.2) *
          residueChar F ψ Q.val (w * (-(x.2.val * modInv x.1.val Q.val))) := by
    rw [hrefl w, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, conj_residueChar, mul_neg]
  have hpt (w : V F R₀) :
      ((‖reflectionInner H ψ Q w.val α‖ ^ 4 : ℝ) : ℂ) =
        ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
          refl4Coeff ψ α x₁ x₂ x₃ x₄ *
            residueChar F ψ Q.val (w.val * fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
              x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
    have hnorm4 :
        ((‖reflectionInner H ψ Q w.val α‖ ^ 4 : ℝ) : ℂ) =
          reflectionInner H ψ Q w.val α * reflectionInner H ψ Q w.val α *
            conj (reflectionInner H ψ Q w.val α) * conj (reflectionInner H ψ Q w.val α) := by
      have h2 : ((‖reflectionInner H ψ Q w.val α‖ ^ 2 : ℝ) : ℂ) =
          reflectionInner H ψ Q w.val α * conj (reflectionInner H ψ Q w.val α) := by
        rw [Complex.mul_conj']
        push_cast
        rfl
      have h4 : ((‖reflectionInner H ψ Q w.val α‖ ^ 4 : ℝ) : ℂ) =
          ((‖reflectionInner H ψ Q w.val α‖ ^ 2 : ℝ) : ℂ) *
            ((‖reflectionInner H ψ Q w.val α‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h4, h2]
      ring
    have h4prod (f₁ f₂ f₃ f₄ : (M F a × V F H) → ℂ) :
        (∑ x ∈ S, f₁ x) * (∑ x ∈ S, f₂ x) * (∑ x ∈ S, f₃ x) * (∑ x ∈ S, f₄ x) =
          ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃ * f₄ x₄ := by
      calc
        (∑ x ∈ S, f₁ x) * (∑ x ∈ S, f₂ x) * (∑ x ∈ S, f₃ x) * (∑ x ∈ S, f₄ x)
          = (∑ x₁ ∈ S, ∑ x₂ ∈ S, f₁ x₁ * f₂ x₂) * (∑ x₃ ∈ S, f₃ x₃) * (∑ x₄ ∈ S, f₄ x₄) := by
              rw [Finset.sum_mul_sum]
        _ = (∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃) * (∑ x₄ ∈ S, f₄ x₄) := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃ * f₄ x₄ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₃ _ => ?_
              rw [Finset.mul_sum]
    rw [hnorm4, hconj w.val, hrefl w.val, h4prod]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
      Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
    have hchar :
        residueChar F ψ Q.val (w.val * (x₁.2.val * modInv x₁.1.val Q.val)) *
        residueChar F ψ Q.val (w.val * (x₂.2.val * modInv x₂.1.val Q.val)) *
        residueChar F ψ Q.val (w.val * -(x₃.2.val * modInv x₃.1.val Q.val)) *
        residueChar F ψ Q.val (w.val * -(x₄.2.val * modInv x₄.1.val Q.val)) =
        residueChar F ψ Q.val (w.val * fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
          x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
      rw [← residueChar_add, ← residueChar_add, ← residueChar_add]
      congr 1
      unfold fourTupleDelta
      ring
    rw [← hchar]
    unfold refl4Coeff
    ring
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  rw [← Finset.mul_sum]
  rfl

/-- **Exact Radical-Separated Formula for `reflectionKernelAtZero`** (Lemma 2.5 Dispersion Engine):
Combines `sum_unit_norm_reflectionInner_pow_four`, `ramanujanSum_eq_sum_divisors`,
`dvd_fourTupleNumerator_iff`, and `sum_M_ramanujan_divisors_coprime_eq_telescoped` to express
`(q^(4(a+H)+R₀) * reflectionKernelAtZero H ψ α : ℂ)` completely in terms of the `Q`-independent
4-tuple numerator `fourTupleNumerator` and the radical-separated smooth weights
`radicalSmoothWeight (A₁ A₂ A₃ A₄) (R₀ - d)`! -/
theorem reflectionKernelAtZero_eq_telescoped_sum [Fintype F] {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ) :
    (((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α : ℝ) : ℂ) =
      ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
        refl4Coeff ψ α x₁ x₂ x₃ x₄ *
          ∑ d ∈ range (R₀ + 1),
            (Fintype.card F : ℂ) ^ d *
              (((Finset.univ : Finset (M F d)).filter (fun g =>
                IsCoprime g.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) ∧
                  g.val ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                    x₁.2.val x₂.2.val x₃.2.val x₄.2.val)).card : ℂ) *
              radicalSmoothWeight (F := F) (R := ℂ)
                (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) (R₀ - d) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (4 * (a + H) + R₀) := by
    have : 0 < Fintype.card F := Fintype.card_pos (α := F)
    positivity
  have hmul : (Fintype.card F : ℝ) ^ (4 * (a + H) + R₀) *
      reflectionKernelAtZero (R₀ := R₀) H ψ α =
      ∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        ‖reflectionInner H ψ Q w.val α‖ ^ 4 := by
    unfold reflectionKernelAtZero
    rw [← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
  rw [hmul, Complex.ofReal_sum]
  have hstep1 :
      (∑ Q : M F R₀,
          ((∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
              ‖reflectionInner H ψ Q w.val α‖ ^ 4 : ℝ) : ℂ)) =
        ∑ Q : M F R₀,
          ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
            if IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) then
              refl4Coeff ψ α x₁ x₂ x₃ x₄ *
                ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                  g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                    x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                  (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
            else 0 := by
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Complex.ofReal_sum, sum_unit_norm_reflectionInner_pow_four ψ Q α]
    have hfilt_prod :
        ((Finset.univ : Finset (M F a)).filter (fun A => IsCoprime A.val Q.val)) ×ˢ
          (Finset.univ : Finset (V F H)) =
        (Finset.univ : Finset (M F a × V F H)).filter (fun x => IsCoprime x.1.val Q.val) := by
      ext ⟨A, r⟩
      simp
    rw [hfilt_prod]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    by_cases h1 : IsCoprime x₁.1.val Q.val
    · rw [ite_eq_left h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases h2 : IsCoprime x₂.1.val Q.val
      · rw [ite_eq_left h2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x₃ _ => ?_
        by_cases h3 : IsCoprime x₃.1.val Q.val
        · rw [ite_eq_left h3, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x₄ _ => ?_
          have hcop_iff :
              IsCoprime x₄.1.val Q.val ↔
                IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := by
            rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
            exact ⟨fun h4 => ⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, fun h => h.2.symm⟩
          by_cases h4 : IsCoprime x₄.1.val Q.val
          · rw [ite_eq_left h4, ite_eq_left (hcop_iff.mp h4), ramanujanSum_eq_sum_divisors ψ hψ Q]
            congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext g
            simp only [mem_filter]
            refine and_congr_right fun hg => ?_
            have hgQ := ((mem_monicDivisors_iff Q.2.1.ne_zero).mp hg).2
            exact dvd_fourTupleNumerator_iff hgQ h1 h2 h3 h4
          · rw [ite_eq_right h4, ite_eq_right (mt hcop_iff.mpr h4)]
        · rw [ite_eq_right h3]
          symm
          refine Finset.sum_eq_zero fun x₄ _ => ?_
          have hQncop : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
            rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h
            exact h3 h.1.2.symm
          rw [ite_eq_right hQncop]
      · rw [ite_eq_right h2]
        symm
        refine Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun x₄ _ => ?_
        have hQncop : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
          rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h
          exact h2 h.1.1.2.symm
        rw [ite_eq_right hQncop]
    · rw [ite_eq_right h1]
      symm
      refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun x₄ _ => ?_
      have hQncop : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h
        exact h1 h.1.1.1.symm
      rw [ite_eq_right hQncop]
  rw [hstep1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  have hMnz : x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero x₁.1.2.1.ne_zero x₂.1.2.1.ne_zero) x₃.1.2.1.ne_zero)
      x₄.1.2.1.ne_zero
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  exact sum_M_ramanujan_divisors_coprime_eq_telescoped R₀ hMnz _

end RamanujanAndFourthMoment

/-! ## Section 4: Dyadic `(A, B)` Cauchy–Schwarz Dispersion, Unconditional Hayes Weil-RH (All `F`),
and Prop 2.6 Four-Margin Kloosterman Bridge -/

section DispersionAndProp26Wiring

variable {F : Type*} [Field F] [Fintype F]

/-- **Dyadic `(A, B)` Bilinear Fourth-Moment Dispersion Inequality**:
For any complex weight `β(Q, w)` over moduli `Q ∈ M F R₀` and unit residues `w ∈ U(Q)`, and any
left-factor sequence `α : M F a → ℂ`, two applications of Cauchy–Schwarz paired with
`ExactIdentities.ap_fourth_moment_identity` bound the 4th power of the bilinear AP sum by the
`L²` norm of `β`, the pair cardinality `|P|`, and `reflectionKernelAtZero H ψ α`. -/
theorem bilinear_apCentered_fourth_moment_dispersion {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    let U : M F R₀ → Finset (V F R₀) :=
      fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
    let P : Finset (M F R₀ × V F R₀) :=
      (Finset.univ.sigma U).map ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
    ‖∑ Q : M F R₀, ∑ w ∈ U Q, β Q w * apCentered H Q w.val α‖ ^ 4 ≤
      (∑ Q : M F R₀, ∑ w ∈ U Q, ‖β Q w‖ ^ 2) ^ 2 *
        (P.card : ℝ) * ((Fintype.card F : ℝ) ^ (4 * a + R₀) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α) := by
  dsimp only
  let U : M F R₀ → Finset (V F R₀) :=
    fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
  let e : (Σ _ : M F R₀, V F R₀) ↪ M F R₀ × V F R₀ :=
    ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  let P : Finset (M F R₀ × V F R₀) := (Finset.univ.sigma U).map e
  have hsumP :
      (∑ Q : M F R₀, ∑ w ∈ U Q, β Q w * apCentered H Q w.val α) =
        ∑ p ∈ P, β p.1 p.2 * apCentered H p.1 p.2.val α := by
    dsimp only [P]
    rw [Finset.sum_map, Finset.sum_sigma]
    rfl
  have hβ2 :
      (∑ Q : M F R₀, ∑ w ∈ U Q, ‖β Q w‖ ^ 2) = ∑ p ∈ P, ‖β p.1 p.2‖ ^ 2 := by
    dsimp only [P]
    rw [Finset.sum_map, Finset.sum_sigma]
    rfl
  have hAP4 :
      (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4) =
        (Fintype.card F : ℝ) ^ (4 * a + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α := by
    have heq : (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4) =
        ∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖ ^ 4 := by
      dsimp only [P]
      rw [Finset.sum_map, Finset.sum_sigma]
      rfl
    have hident := ap_fourth_moment_identity (F := F) (a := a) (R₀ := R₀) (H := H)
      ψ hψ α hHa hHR hH
    have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (4 * a + R₀) := by
      have : 0 < Fintype.card F := Fintype.card_pos (α := F)
      positivity
    rw [heq, hident, ← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
  have hcs1 :
      ‖∑ p ∈ P, β p.1 p.2 * apCentered H p.1 p.2.val α‖ ^ 2 ≤
        (∑ p ∈ P, ‖β p.1 p.2‖ ^ 2) * (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 2) :=
    cauchy_schwarz_row_doubling P (fun p => β p.1 p.2) (fun p => apCentered H p.1 p.2.val α)
  have hcs2 :
      (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 2) ^ 2 ≤
        (P.card : ℝ) * ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ))
      (fun p => ‖apCentered H p.1 p.2.val α‖ ^ 2)
    have h1 : (∑ p ∈ P, (1 : ℝ) * ‖apCentered H p.1 p.2.val α‖ ^ 2) =
        ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 2 := by simp
    have h2 : (∑ _p ∈ P, (1 : ℝ) ^ 2) = (P.card : ℝ) := by simp
    have h3 : (∑ p ∈ P, (‖apCentered H p.1 p.2.val α‖ ^ 2) ^ 2) =
        ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4 :=
      Finset.sum_congr rfl fun p _ => by ring
    rw [h1, h2, h3] at h
    exact h
  rw [hsumP, hβ2, ← hAP4]
  calc
    ‖∑ p ∈ P, β p.1 p.2 * apCentered H p.1 p.2.val α‖ ^ 4
      = (‖∑ p ∈ P, β p.1 p.2 * apCentered H p.1 p.2.val α‖ ^ 2) ^ 2 := by ring
    _ ≤ ((∑ p ∈ P, ‖β p.1 p.2‖ ^ 2) * (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∑ p ∈ P, ‖β p.1 p.2‖ ^ 2) ^ 2 * (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 2) ^ 2 :=
        mul_pow _ _ 2
    _ ≤ (∑ p ∈ P, ‖β p.1 p.2‖ ^ 2) ^ 2 * ((P.card : ℝ) * ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (∑ p ∈ P, ‖β p.1 p.2‖ ^ 2) ^ 2 * (P.card : ℝ) * ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4 := by
        ring

/-- **`L²–L∞` Balanced Fourth-Moment Dispersion Bound**:
Using `|P| ≤ q^(2 R₀)` and `‖β(Q, w)‖ ≤ B∞`, bounds the 4th power of the bilinear AP sum
purely in terms of `B∞`, `q^(4 a + 7 R₀)`, and `reflectionKernelAtZero H ψ α`. -/
theorem bilinear_apCentered_L2_Linf_dispersion {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ)
    {Bmax : ℝ} (_hBmax : 0 ≤ Bmax) (hβ : ∀ Q w, ‖β Q w‖ ≤ Bmax)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    let U : M F R₀ → Finset (V F R₀) :=
      fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
    ‖∑ Q : M F R₀, ∑ w ∈ U Q, β Q w * apCentered H Q w.val α‖ ^ 4 ≤
      Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
        reflectionKernelAtZero (R₀ := R₀) H ψ α := by
  dsimp only
  let U : M F R₀ → Finset (V F R₀) :=
    fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
  let e : (Σ _ : M F R₀, V F R₀) ↪ M F R₀ × V F R₀ :=
    ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  let P : Finset (M F R₀ × V F R₀) := (Finset.univ.sigma U).map e
  have hPcard : (P.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 * R₀) := by
    have hle : P.card ≤ (Fintype.card F) ^ (2 * R₀) := by
      dsimp only [P]
      rw [Finset.card_map, Finset.card_sigma]
      calc
        ∑ Q : M F R₀, (U Q).card ≤ ∑ _Q : M F R₀, Fintype.card (V F R₀) :=
          Finset.sum_le_sum fun Q _ => Finset.card_le_univ _
        _ = Fintype.card (M F R₀) * Fintype.card (V F R₀) := by simp
        _ = (Fintype.card F) ^ R₀ * (Fintype.card F) ^ R₀ := by rw [card_M, card_V]
        _ = (Fintype.card F) ^ (2 * R₀) := by rw [← pow_add, two_mul]
    exact_mod_cast hle
  have hβsum : (∑ Q : M F R₀, ∑ w ∈ U Q, ‖β Q w‖ ^ 2) ≤ Bmax ^ 2 * (P.card : ℝ) := by
    have heq : (∑ Q : M F R₀, ∑ w ∈ U Q, ‖β Q w‖ ^ 2) = ∑ p ∈ P, ‖β p.1 p.2‖ ^ 2 := by
      dsimp only [P]; rw [Finset.sum_map, Finset.sum_sigma]; rfl
    rw [heq]
    calc
      ∑ p ∈ P, ‖β p.1 p.2‖ ^ 2 ≤ ∑ _p ∈ P, Bmax ^ 2 :=
        Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hβ p.1 p.2) 2
      _ = (P.card : ℝ) * Bmax ^ 2 := by simp
      _ = Bmax ^ 2 * (P.card : ℝ) := mul_comm _ _
  have hK0 : 0 ≤ reflectionKernelAtZero (R₀ := R₀) H ψ α := by
    unfold reflectionKernelAtZero
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hmain := bilinear_apCentered_fourth_moment_dispersion ψ hψ α β hHa hHR hH
  refine hmain.trans ?_
  have hβsq : (∑ Q : M F R₀, ∑ w ∈ U Q, ‖β Q w‖ ^ 2) ^ 2 ≤ (Bmax ^ 2 * (P.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hβsum 2
  have hP3 : (P.card : ℝ) ^ 3 ≤ ((Fintype.card F : ℝ) ^ (2 * R₀)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hPcard 3
  have hpow : ((Fintype.card F : ℝ) ^ (2 * R₀)) ^ 3 * (Fintype.card F : ℝ) ^ (4 * a + R₀) =
      (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc
    (∑ Q : M F R₀, ∑ w ∈ U Q, ‖β Q w‖ ^ 2) ^ 2 * (P.card : ℝ) *
        ((Fintype.card F : ℝ) ^ (4 * a + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α)
      ≤ (Bmax ^ 2 * (P.card : ℝ)) ^ 2 * (P.card : ℝ) *
          ((Fintype.card F : ℝ) ^ (4 * a + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβsq (Nat.cast_nonneg _))
          (mul_nonneg (by positivity) hK0)
    _ = Bmax ^ 4 * ((P.card : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ (4 * a + R₀)) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α := by ring
    _ ≤ Bmax ^ 4 * (((Fintype.card F : ℝ) ^ (2 * R₀)) ^ 3 * (Fintype.card F : ℝ) ^ (4 * a + R₀)) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP3 (by positivity)) (by positivity))
          hK0
    _ = Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α := by rw [hpow]

/-! ### Unconditional Hayes Weil-RH Upgrade to EVERY Finite Field `F` -/

/-- **Unconditional over EVERY finite field `F`**: growing-conductor cubic-residue prime-chart
density relative error bound, upgrading `Char3SingleRowAndReflection.zmod3_cubic_test_prime_chart_relative_error`
from `ZMod 3` to arbitrary `F` via `HayesWeilRHAll.classicalHayesWeilRH_all F`. -/
theorem all_cubic_test_prime_chart_relative_error {I π ρ : F[X]}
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

/-- **Unconditional over EVERY finite field `F`**: normalized short log-prime-progression mean
bound, upgrading `Char3SingleRowAndReflection.zmod3_shortLogPrimeMean_bound` from `ZMod 3` to
arbitrary `F` via `HayesWeilRHAll.classicalHayesWeilRH_all F`. -/
theorem all_shortLogPrimeMean_bound {B I E : F[X]} {d top : ℕ}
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

/-- **Prop 2.6 Four-Margin Power Saving from Fourth-Moment Reflection Kernel + Kloosterman Bound**:
Combines `bilinear_apCentered_L2_Linf_dispersion` with `reflectionMargins_four_term_power_saving`:
whenever a fourth-moment kernel `reflectionKernelAtZero` satisfies the four-margin dispersion
envelope at `(u, v)` with `ReflectionMargins u v δ δ δ δ`, the normalized bilinear AP correlation
decays at least as fast as `q ^ (-(δ / 16) * n)` (fourth root of the 4-term envelope). -/
theorem prop26_bilinear_ap_power_saving {u v δ : ℚ} (hδ : 0 < δ)
    (hM : ReflectionMargins u v δ δ δ δ)
    {a R₀ H n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ)
    {Bmax C₁ C₂ C₃ C₄ : ℝ} (hBmax : 0 ≤ Bmax) (hβ : ∀ Q w, ‖β Q w‖ ≤ Bmax)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H)
    {normPow : ℝ} (hnp : 0 < normPow)
    (hKernel :
      Bmax ^ 4 * (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
        normPow ^ 4 *
          (C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2) * n)) +
           C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3) * n)) +
           C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4) * n)) +
           C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2) * n)))) :
    let U : M F R₀ → Finset (V F R₀) :=
      fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
    (‖∑ Q : M F R₀, ∑ w ∈ U Q, β Q w * apCentered H Q w.val α‖ / normPow) ^ 4 ≤
      (C₁ + C₂ + C₃ + C₄) * (Fintype.card F : ℝ) ^ (-(((δ : ℝ) / 4) * (n : ℝ))) := by
  dsimp only
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hdisp := bilinear_apCentered_L2_Linf_dispersion ψ hψ α β hBmax hβ hHa hHR hH
  have hpow := reflectionMargins_four_term_power_saving hδ hM hq hC₁ hC₂ hC₃ hC₄ n
  have h4 := hdisp.trans hKernel
  rw [div_pow]
  rw [div_le_iff₀ (pow_pos hnp 4)]
  calc
    ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        β Q w * apCentered H Q w.val α‖ ^ 4
      ≤ normPow ^ 4 *
          (C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2) * n)) +
           C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3) * n)) +
           C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4) * n)) +
           C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2) * n))) := h4
    _ ≤ normPow ^ 4 * ((C₁ + C₂ + C₃ + C₄) * (Fintype.card F : ℝ) ^ (-(((δ : ℝ) / 4) * n))) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg hnp.le 4)
    _ = (C₁ + C₂ + C₃ + C₄) * (Fintype.card F : ℝ) ^ (-(((δ : ℝ) / 4) * n)) * normPow ^ 4 := by
        ring

end DispersionAndProp26Wiring

end

end OddTwin.Char3ReflectionEngine
