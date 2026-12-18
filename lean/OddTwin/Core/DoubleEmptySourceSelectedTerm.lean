module

public import OddTwin.Core.DoubleEmptyLiteralRoughDeweight
public import OddTwin.Core.DoubleEmptyFixedPrimeInflation
import all OddTwin.Core.CartierWronskian

import Mathlib.Tactic

/-! An explicit selected source term on one double-empty subclass.
The prime inflation multiplier is constant on the subclass,
where P and the independently selected prime D have the product
law. This does not assert that a larger mixture is independent. -/

@[expose] public section

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset
open OddTwin.CartierWronskian (wronskian)
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyHankelSpan
open OddTwin.DoubleEmptyFixedDUnsharedChart OddTwin.DoubleEmptyUnsharedPrime
open OddTwin.DoubleEmptyRefinementProject OddTwin.DoubleEmptyLiteralRoughDeweight
open OddTwin.DoubleEmptyScaledPrimeSieve OddTwin.DoubleEmptyFixedPrimeInflation
open OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptySourceSelectedTerm

noncomputable section

variable {F : Type*} [Field F] {p : ℕ}

/-- The coarse D chart containing this fine chart. Divisibility and
the prescribed leading coefficients are kept separate. -/
structure CoarseD (C : Chart F p) where
  I : F[X]
  monic : I.Monic
  h : ℕ
  h_le : h≤C.h
  D₀ : M F C.s
  divides : I∣C.I
  congrCentre : I∣C.Dₐ.1-D₀.1
  topCentre : C.Dₐ.1-D₀.1 ∈ V F (C.s-h)

namespace CoarseD

variable {C : Chart F p} (A : CoarseD C)

def ell : ℕ := A.I.natDegree+A.h

/-- Every raw D in the fine chart belongs to the identified coarse
one; membership holds before any prime tests. -/
theorem fine_mem (d : C.DBox) :
    A.I∣C.D d-A.D₀.1 ∧ C.D d-A.D₀.1 ∈ V F (C.s-A.h) := by
  have ht := (C.conditionedD d).2.2
  have hd := (C.conditionedD d).2.1
  have he : C.D d-A.D₀.1=(C.D d-C.Dₐ.1)+(C.Dₐ.1-A.D₀.1) := by ring
  rw [he]
  exact ⟨dvd_add (A.divides.trans hd) A.congrCentre,
    (V F (C.s-A.h)).add_mem (Polynomial.degreeLT_mono (by have := A.h_le; omega) ht)
      A.topCentre⟩

end CoarseD

/-- The two smooth Wronskians are required to be nonzero. -/
def nonzeroSmooth (y : ℕ) (H : F[X]) : Prop :=
  H ≠ 0 ∧ ∀ π : F[X], π.Monic → Irreducible π → π ∣ H → π.natDegree ≤ y

/-- The source gate, expressed solely in D and the two invariant
Wronskians, with F and the degree windows fixed on the chart. -/
def selectedKernel [Fintype F] (G : F[X]) (smoothCut L U : ℕ) (D H K : F[X]) : ℂ :=
  if (nonzeroSmooth smoothCut H ∧ nonzeroSmooth smoothCut K ∧ ¬D ∣ H ∧ ¬D ∣ K ∧
      (∃ π ∈ primeBand L U, π ∣ H ∧ ¬π^2 ∣ H ∧ ¬π ∣ K ∧ ¬π ∣ D ∧ ¬π ∣ G))
  then 1 else 0

theorem norm_selectedKernel_le_one [Fintype F] (G : F[X]) (smoothCut L U : ℕ) (D H K : F[X]) :
    ‖selectedKernel G smoothCut L U D H K‖≤1 := by
  unfold selectedKernel
  split <;> simp

/-- The D-endpoint guard can be written entirely using its
Wronskian, since an irreducible separable D is coprime to D'. -/
theorem dvd_wronskian_iff_dvd_endpoint {D : F[X]} (hD : D.Separable) (P : F[X]) :
    D ∣ wronskian D P ↔ D ∣ P := by
  rw [wronskian]
  constructor
  · intro h
    have hd := dvd_sub (dvd_mul_right D P.derivative) h
    rw [sub_sub_cancel] at hd
    exact IsCoprime.dvd_of_dvd_mul_left hD hd
  · intro h
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

variable [Fintype F]

/-- With a prime D, this Wronskian-only gate is exactly the
selection using endpoint survival and actual unshared simplicity. -/
theorem selectedKernel_eq_source_indicator (C : Chart F p) (smoothCut L U : ℕ)
    (d : C.PrimeD) (x : C.XBox) :
    selectedKernel C.target smoothCut L U (C.D d.1)
      (wronskian (C.D d.1) (C.P x)) (wronskian (C.D d.1) (C.Q x)) =
    if nonzeroSmooth smoothCut (wronskian (C.D d.1) (C.P x)) ∧
      nonzeroSmooth smoothCut (wronskian (C.D d.1) (C.Q x)) ∧
      ¬C.D d.1 ∣ C.P x*C.Q x ∧
      HasUnsharedSimplePrime (primeBand L U) (C.D d.1) C.target (C.P x)
    then 1 else 0 := by
  have hd := PerfectField.separable_of_irreducible d.2
  simp only [selectedKernel, dvd_wronskian_iff_dvd_endpoint hd,
    Irreducible.prime d.2 |>.dvd_mul, not_or, and_assoc, HasUnsharedSimplePrime, Chart.Q]

omit [Fintype F] in
/-- Primes on the fixed modulus see a constant endpoint product
residue throughout the whole P chart. -/
theorem dvd_endpoint_product_iff_at_centre (C : Chart F p) {π : F[X]} (hπ : π∣C.I)
    (x : C.XBox) :
    π ∣ C.P x*C.Q x ↔ π ∣ C.Pₐ.1*(C.target-C.Pₐ.1) := by
  have hDiff : π ∣ C.P x*C.Q x-C.Pₐ.1*(C.target-C.Pₐ.1) := by
    have hEq : C.P x*C.Q x-C.Pₐ.1*(C.target-C.Pₐ.1)=
        C.I*(x.1*(C.target-2*C.Pₐ.1)-C.I*x.1^2) := by
      rw [Chart.Q,Chart.P]
      ring
    rw [hEq]
    exact dvd_mul_of_dvd_left hπ _
  constructor
  · intro h
    have hh := dvd_sub h hDiff
    rwa [sub_sub_cancel] at hh
  · intro h
    have hh := dvd_add hDiff h
    rwa [sub_add_cancel] at hh

/-- Whether the class can survive the tests at fixed modulus
primes. This includes the coarse admissibility and new-prime
tests on the refined class; no per-X dependence remains. -/
def supportedEndpointResidues (C : Chart F p) : Prop :=
  ∀ π ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors C.I C.hI,
    ¬π.1 ∣ C.Pₐ.1*(C.target-C.Pₐ.1)

omit [Fintype F] in
theorem supportedEndpointResidues_iff (C : Chart F p) (x : C.XBox) :
    supportedEndpointResidues C ↔ ∀ π ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors C.I C.hI,
      ¬π.1 ∣ C.P x*C.Q x := by
  unfold supportedEndpointResidues
  apply forall_congr'
  intro π
  apply imp_congr_right
  intro hπ
  have hDiv : π.1 ∣ C.I := ((Polynomial.mem_normalizedFactors_iff C.hI).mp
    ((OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors C.hI π).mp hπ)).2.2
  exact (not_congr (dvd_endpoint_product_iff_at_centre C hDiv x)).symm

/-- The additional fixed-modulus gate is a class constant, hence
does not spend a new period or create any dependence on P. -/
def supportedKernel (C : Chart F p) (smoothCut L U : ℕ) (D H K : F[X]) : ℂ :=
  if supportedEndpointResidues C then selectedKernel C.target smoothCut L U D H K else 0

theorem norm_supportedKernel_le_one (C : Chart F p) (smoothCut L U : ℕ) (D H K : F[X]) :
    ‖supportedKernel C smoothCut L U D H K‖≤1 := by
  unfold supportedKernel
  split
  · exact norm_selectedKernel_le_one C.target smoothCut L U D H K
  · simp

/-- The supported gate is the actual selected event with the
fixed-modulus tests, not a replacement residue average. -/
theorem supportedKernel_eq_source_indicator (C : Chart F p) (smoothCut L U : ℕ)
    (d : C.PrimeD) (x : C.XBox) :
    supportedKernel C smoothCut L U (C.D d.1)
      (wronskian (C.D d.1) (C.P x)) (wronskian (C.D d.1) (C.Q x)) =
    if (∀ π ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors C.I C.hI, ¬π.1 ∣ C.P x*C.Q x) ∧
      nonzeroSmooth smoothCut (wronskian (C.D d.1) (C.P x)) ∧
      nonzeroSmooth smoothCut (wronskian (C.D d.1) (C.Q x)) ∧
      ¬C.D d.1 ∣ C.P x*C.Q x ∧
      HasUnsharedSimplePrime (primeBand L U) (C.D d.1) C.target (C.P x)
    then 1 else 0 := by
  have he := supportedEndpointResidues_iff C x
  rw [supportedKernel,he]
  by_cases h : ∀ π ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors C.I C.hI, ¬π.1 ∣ C.P x*C.Q x
  · rw [ite_eq_left h,selectedKernel_eq_source_indicator]
    exact if_congr ⟨fun hh => ⟨h,hh⟩,fun hh => hh.2⟩ rfl rfl
  · rw [ite_eq_right h]
    symm
    exact ite_eq_right (fun hh => h hh.1)

/-- The density multiplier in the exact fine D chart relative to the
coarse D chart. It is a scalar for the entire P-subclass, not a
function varying over P or over choices of prime D. -/
def densityMultiplier {C : Chart F p} (A : CoarseD C) : ℝ :=
  (𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d) /
    (𝔼 d : V F (C.s-A.ell), primeChartIndicator A.D₀.1 A.I d)

omit [Fintype F] in
private theorem primeChartIndicator_nonneg {n : ℕ} (D I : F[X]) (x : V F n) :
    0≤primeChartIndicator D I x := by unfold primeChartIndicator; split <;> norm_num

theorem densityMultiplier_nonneg {C : Chart F p} (A : CoarseD C) : 0≤densityMultiplier A := by
  apply div_nonneg
  · exact expect_nonneg (fun _ _ => primeChartIndicator_nonneg _ _ _)
  · exact expect_nonneg (fun _ _ => primeChartIndicator_nonneg _ _ _)

/-- The actual finite refined term when the independently chosen
prime D is uniform in the fine chart and P is uniform in its own
affine chart. -/
def sourceTerm {C : Chart F p} (A : CoarseD C) (smoothCut L U : ℕ) (x : C.XBox) : ℂ :=
  (densityMultiplier A : ℂ)*averageSelector C (supportedKernel C smoothCut L U) x

/-- Averaging this selected term uses precisely the independent
uniform P and prime-D product law within the fixed subclass. -/
theorem expect_sourceTerm_eq_independent_product_average {C : Chart F p}
    (A : CoarseD C) (smoothCut L U : ℕ) :
    (𝔼 x : C.XBox, sourceTerm A smoothCut L U x) =
      (densityMultiplier A : ℂ) * (𝔼 xd : C.XBox × C.PrimeD,
        supportedKernel C smoothCut L U (C.D xd.2.1)
          (wronskian (C.D xd.2.1) (C.P xd.1)) (wronskian (C.D xd.2.1) (C.Q xd.1))) := by
  let f (x : C.XBox) (d : C.PrimeD) :=
    supportedKernel C smoothCut L U (C.D d.1)
      (wronskian (C.D d.1) (C.P x)) (wronskian (C.D d.1) (C.Q x))
  change (𝔼 x : C.XBox, (densityMultiplier A : ℂ)*(𝔼 d : C.PrimeD, f x d)) =
    (densityMultiplier A : ℂ)*(𝔼 xd : C.XBox × C.PrimeD, f xd.1 xd.2)
  rw [← mul_expect]
  congr 1
  rw [← univ_product_univ]
  exact (expect_product' _ _ f).symm

/-- The coarse value in the bound is the weighted uniform mean
over the actual finer monic class with its residue and top jets. -/
theorem sourceTerm_projection_eq_finer_mean {C : Chart F p} (A : CoarseD C)
    (R : Refinement C) (smoothCut L U : ℕ) (x : C.XBox) :
    letI : Fintype (R.finer x) := Fintype.ofFinite _
    projectAlong R.period (sourceTerm A smoothCut L U) x =
      (densityMultiplier A : ℂ)*(𝔼 P : R.finer x,
        Refinement.selectorOnMonics C (supportedKernel C smoothCut L U) P.1.1) := by
  let : Fintype (R.finer x) := Fintype.ofFinite _
  let sel := supportedKernel C smoothCut L U
  calc
    _ = (densityMultiplier A : ℂ)*projectAlong R.period (averageSelector C sel) x := by
      unfold projectAlong
      exact (mul_expect univ (fun y => averageSelector C sel (x+R.period y)) _).symm
    _ = _ := congrArg (fun z : ℂ => (densityMultiplier A : ℂ)*z)
      (R.selector_projection_eq_finer_mean sel x)

variable [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- Deweight a single actual selected term. The fixed finite budget
discharges both the same-class denominator and the ≤2 density
multiplier; the sufficient small-prime factor budget is literal.
All rough-sieve and rank-coverage guards are still explicit. -/
theorem eventually_fixed_budget_selected_term_deweights (B : ℕ) (hq : 3≤Fintype.card F) :
    ∃ N : ℕ, ∀ (C : Chart F p) (A : CoarseD C), C.I.Monic → C.ell≤B → A.ell≤B →
      N≤C.s → IsCoprime C.I C.Dₐ.1 → IsCoprime A.I A.D₀.1 →
      ∀ j e : ℕ, sourceShortModulus p j ∣ A.I → C.I.natDegree≤e*Fintype.card F^j →
      4*e≤Fintype.card F*(j+1) →
      ∀ (R : Refinement C) {J K : Type*} (S : SieveBands C J K)
        (t y smoothCut L U : ℕ) (ψ₀ : AddChar F ℂ), ψ₀≠0 → ∀ ε : F, ε≠0 →
        SieveGuards R t y ψ₀ S →
        (𝔼 x ∈ pairRoughSet C y,
          ‖sourceTerm A smoothCut L U x-projectAlong R.period (sourceTerm A smoothCut L U) x‖)≤
          2*S.bound y := by
  obtain ⟨N₁,hN₁⟩ := eventually_fixed_jet_pair_rough_deweight (F := F) (p := p) B hq
  obtain ⟨N₂,hN₂⟩ := eventually_bounded_chart_prime_inflation_le_two (F := F) B
  refine ⟨max N₁ N₂,fun C A hI hbC hbA hs hDc hDa j e hj he hcut R J K S t y sm L U ψ₀ hψ₀ ε hε hS => ?_⟩
  have hPhi : inverseUnitFactor C.I hI.ne_zero/inverseUnitFactor A.I A.monic.ne_zero≤4/3 :=
    source_inverse_unit_ratio_le A.monic hI A.divides (Fact.out : p.Prime).pos hj he hcut
  have hA : densityMultiplier A≤2 := hN₂ C.I A.I hI A.monic C.h A.h hbC hbA hPhi C.s
    ((le_max_right _ _).trans hs) C.Dₐ A.D₀ hDc hDa
  let g := averageSelector C (supportedKernel C sm L U)
  let α := densityMultiplier A
  have hG := hN₁ C hI hbC ((le_max_left _ _).trans hs) hDc R S t y ψ₀ hψ₀ ε hε
    (supportedKernel C sm L U) (norm_supportedKernel_le_one C sm L U) hS
  have hProject (x : C.XBox) :
      projectAlong R.period (sourceTerm A sm L U) x=(α : ℂ)*projectAlong R.period g x := by
    unfold projectAlong
    exact (mul_expect univ (fun v => g (x+R.period v)) (α : ℂ)).symm
  calc
    _ ≤ 𝔼 x ∈ pairRoughSet C y, 2*‖g x-projectAlong R.period g x‖ := by
      apply expect_le_expect
      intro x _
      rw [hProject]
      change ‖(α : ℂ)*g x-(α : ℂ)*projectAlong R.period g x‖≤_
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (densityMultiplier_nonneg A)]
      exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ = 2*(𝔼 x ∈ pairRoughSet C y, ‖g x-projectAlong R.period g x‖) := (mul_expect _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by norm_num)

end

end OddTwin.DoubleEmptySourceSelectedTerm
