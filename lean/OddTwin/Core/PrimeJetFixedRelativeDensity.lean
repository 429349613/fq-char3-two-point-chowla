module

public import OddTwin.Core.PrimeJetSquareRootRange
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic

/-! Unconditional relative comparison of the actual prime densities
when the total degree budget of the prescribed jets is fixed.
The proof uses only the already checked strict radius below q. -/

@[expose] public section

open scoped BigOperators Polynomial Classical Topology
open Polynomial Finset Filter
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetFixedClass OddTwin.PrimeJetRealBoundary
open OddTwin.PrimeJetRangeLower OddTwin.PrimeJetSquareRootRange OddTwin.DoubleEmptyScaledPrimeSieve

namespace OddTwin.PrimeJetFixedRelativeDensity

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local instance rayDualFintype {I : F[X]} {h : ℕ} [Finite (RayGroup I h)] :
    Fintype (AddChar (Additive (RayGroup I h)) ℂ) :=
  genericDualFintype (RayGroup I h)

omit [Fintype F] in
/-- Every ordinary character is represented by the additive dual
after changing notation on the ray group. -/
theorem rayCharOfAddChar_surjective (G : Type*) [CommGroup G] :
    Function.Surjective (rayCharOfAddChar (G := G)) := by
  intro χ
  let η : AddChar (Additive G) ℂ :=
    { toFun := fun a => χ (Additive.toMul a)
      map_zero_eq_one' := map_one χ
      map_add_eq_mul' := fun a b => map_mul χ (Additive.toMul a) (Additive.toMul b) }
  exact ⟨η,rfl⟩

/-- For one fixed ray group, finitely many nonprincipal root lists
turn the strict pointwise bound below q into a fixed radius below q. -/
theorem exists_rayRadius_lt_q {I : F[X]} (hI : I.Monic) (h : ℕ) :
    ∃ r : ℝ, 0≤r ∧ r<(Fintype.card F : ℝ) ∧ RayRadius I h r := by
  let G := RayGroup I h
  let : Fintype G := rayGroupFintype hI h
  let S : Finset (AddChar (Additive G) ℂ) := univ.erase 0
  let D (ψ : AddChar (Additive G) ℂ) : Finset ℝ :=
    ((rayLPolynomial (rayCharOfAddChar (G := G) ψ)).reverse.roots.toFinset).image (fun z => ‖z‖)
  let B := insert (0 : ℝ) (S.biUnion D)
  have hB : B.Nonempty := ⟨0,mem_insert_self _ _⟩
  let r := B.max' hB
  have h0 : 0≤r := le_max' _ _ (mem_insert_self _ _)
  have hLt (t : ℝ) (ht : t ∈ B) : t<(Fintype.card F : ℝ) := by
    rcases mem_insert.mp ht with rfl | ht
    · positivity
    · obtain ⟨ψ,hψ,hz⟩ := mem_biUnion.mp ht
      obtain ⟨z,hzroot,he⟩ := mem_image.mp hz
      rw [← he]
      have hχ : rayCharOfAddChar (G := G) ψ≠1 :=
        mt (rayCharOfAddChar_eq_one_iff (G := G) ψ).mp (mem_erase.mp hψ).1
      exact norm_rayInverseRoot_lt hI hχ (Multiset.mem_toFinset.mp hzroot)
  refine ⟨r,h0,hLt r (max'_mem _ _),fun χ hχ z hz => ?_⟩
  obtain ⟨ψ,rfl⟩ := rayCharOfAddChar_surjective G χ
  have hψ : ψ ∈ S := mem_erase.mpr
    ⟨mt (rayCharOfAddChar_eq_one_iff (G := G) ψ).mpr hχ,mem_univ _⟩
  exact le_max' _ _ (mem_insert_of_mem (mem_biUnion.mpr
    ⟨ψ,hψ,mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr hz,rfl⟩⟩))

/-- For a fixed ray group, any fixed radius below q gives vanishing
relative error. No quantitative separation from q is used. -/
theorem tendsto_fixed_relative_defect {I : F[X]} (h : ℕ)
    {r : ℝ} (hr₀ : 0≤r) (hr₁ : r<(Fintype.card F : ℝ)) :
    Tendsto (fun n : ℕ => primeRelativeDefect I h n r) atTop (𝓝 0) := by
  let q := (Fintype.card F : ℝ)
  let C := (Nat.card (RayGroup I h) : ℝ)
  let L := ((I.natDegree+h : ℕ) : ℝ)
  have hq : 1<q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ : 0<q := zero_lt_one.trans hq
  have hInv : q⁻¹<1 := (inv_lt_one₀ hq₀).mpr hq
  have hRat : r/q<1 := (div_lt_one hq₀).mpr hr₁
  have hDeg := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq₀.le) hInv).const_mul
    (I.natDegree : ℝ)
  have hTw := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr₀ hq₀.le) hRat).const_mul (C*L)
  have hLow := tendsto_fixed_proper_power_tail C hq
  have h := (hDeg.add hTw).add hLow
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro n
  dsimp only [primeRelativeDefect,primeClassDefect,q,C,L]
  rw [inv_pow,div_pow,div_eq_mul_inv (r^n)]
  ring

/-- Unconditional two-sided relative estimate in every admissible
chart of fixed modulus and digit length. The centre can vary with n. -/
theorem eventually_fixed_chart_relative_density {I : F[X]} (hI : I.Monic)
    (h : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n≥N, ∀ (D₀ : M F n), IsCoprime I D₀.1 →
      |(n : ℝ)*(𝔼 x : V F (n-(I.natDegree+h)), primeChartIndicator D₀.1 I x) /
        inverseUnitFactor I hI.ne_zero-1| ≤ δ := by
  obtain ⟨r,hr₀,hr₁,hR⟩ := exists_rayRadius_lt_q hI h
  have hT := tendsto_fixed_relative_defect (I := I) h hr₀ hr₁
  have hE : ∀ᶠ n in atTop, primeRelativeDefect I h n r<δ :=
    (tendsto_order.mp hT).2 _ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hE
  refine ⟨max N (I.natDegree+h)+1,fun n hn D₀ hD => ?_⟩
  have hA := le_max_left N (I.natDegree+h)
  have hB := le_max_right N (I.natDegree+h)
  exact (abs_prime_chart_relative_error_le_of_radius hI (by omega) (by omega) D₀ hD hr₀ hR).trans
    (hN n (by omega)).le

/-- Uniform over all monic moduli and digit lengths with bounded
total budget. This covers all finitely many fixed refinement levels
without requiring the actual residues or modulus to be fixed across
the outer argument. The bound on the budget itself must be fixed. -/
theorem eventually_bounded_jet_chart_relative_density (B : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ N : ℕ, ∀ (I : F[X]) (hI : I.Monic) (h : ℕ), I.natDegree+h≤B →
      ∀ n≥N, ∀ (D₀ : M F n), IsCoprime I D₀.1 →
      |(n : ℝ)*(𝔼 x : V F (n-(I.natDegree+h)), primeChartIndicator D₀.1 I x) /
        inverseUnitFactor I hI.ne_zero-1| ≤ δ := by
  let S := {I : V F (B+1) // I.1.Monic} × Fin (B+1)
  let : Fintype S := Fintype.ofFinite _
  have hEach (a : S) :
      ∃ N : ℕ, ∀ n≥N, ∀ (D₀ : M F n), IsCoprime a.1.1.1 D₀.1 →
        |(n : ℝ)*(𝔼 x : V F (n-(a.1.1.1.natDegree+(a.2 : ℕ))),
            primeChartIndicator D₀.1 a.1.1.1 x) /
          inverseUnitFactor a.1.1.1 a.1.2.ne_zero-1| ≤ δ :=
    eventually_fixed_chart_relative_density a.1.2 a.2 hδ
  choose N hN using hEach
  refine ⟨univ.sup N,fun I hI h hB n hn D₀ hD => ?_⟩
  have hV : I ∈ V F (B+1) := Polynomial.mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast (show I.natDegree<B+1 by omega)))
  let a : S := (⟨⟨I,hV⟩,hI⟩,⟨h,by omega⟩)
  have hNa : N a≤n := (Finset.le_sup (f := N) (mem_univ a)).trans hn
  exact hN a n hNa D₀ hD

end

end OddTwin.PrimeJetFixedRelativeDensity
