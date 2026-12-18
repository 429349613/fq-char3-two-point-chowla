module

public import OddTwin.Core.DoubleEmptySourceSelectedTerm
import all OddTwin.Core.DoubleEmptyUnsharedPrime

import Mathlib.Tactic

/-! Exact two-endpoint rough survival when the full test-prime
product fits in the free P box. This bounded test range uses the
proved anchored CRT count, not a growing rough block sieve. -/

@[expose] public section

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyUnsharedPrime
open OddTwin.DoubleEmptyFixedDUnsharedChart OddTwin.DoubleEmptyLiteralRoughDeweight
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.SignedFourierProjection
open OddTwin.MinimalPrimeStrip

namespace OddTwin.DoubleEmptyBoundedRoughCRT

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

/-- Complete set of canonical degree-bounded input residues. -/
def canonicalResidues (π : F[X]) : Finset F[X] :=
  (univ : Finset (V F π.natDegree)).map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_canonicalResidues_iff {π a : F[X]} :
    a ∈ canonicalResidues π ↔ a ∈ V F π.natDegree := by
  constructor
  · rintro ha
    obtain ⟨u,_,rfl⟩ := mem_map.mp ha
    exact u.2
  · intro ha
    exact mem_map.mpr ⟨⟨a,ha⟩,mem_univ _,rfl⟩

theorem card_canonicalResidues (π : F[X]) :
    (canonicalResidues π).card=Fintype.card F^π.natDegree := by
  rw [canonicalResidues,card_map,card_univ,card_V]

/-- Translate the forbidden endpoint residues 0 and G to δ and
δ+G in the synthetic monic coordinate. -/
def allowedResidues (π δ G : F[X]) : Finset F[X] :=
  canonicalResidues π \ {δ %ₘ π,(δ+G) %ₘ π}

def forbiddenCount (π G : F[X]) : ℕ := if π∣G then 1 else 2

/-- Local survival for both endpoints, counted in the actual
complete one-prime residue box. -/
def localSurvival (π G : F[X]) : ℝ :=
  (((Fintype.card F)^π.natDegree-forbiddenCount π G : ℕ) : ℝ)/(Fintype.card F : ℝ)^π.natDegree

omit [Fintype F] in
private theorem modByMonic_eq_shift_iff {π δ G : F[X]} (hπ : π.Monic) :
    δ %ₘ π=(δ+G) %ₘ π ↔ π∣G := by
  rw [modByMonic_eq_iff_dvd_sub hπ,show δ-(δ+G) = -G by ring,dvd_neg]

theorem card_allowedResidues {π : F[X]} (hπ : π.Monic) (δ G : F[X]) :
    (allowedResidues π δ G).card=Fintype.card F^π.natDegree-forbiddenCount π G := by
  have hmod (a : F[X]) : a%ₘπ ∈ canonicalResidues π :=
    mem_canonicalResidues_iff.mpr (Polynomial.mem_degreeLT.mpr
      ((degree_modByMonic_lt a hπ).trans_le degree_le_natDegree))
  have hsub : ({δ %ₘ π,(δ+G) %ₘ π} : Finset F[X])⊆canonicalResidues π :=
    fun a ha => by
      rcases mem_insert.mp ha with rfl | h
      · exact hmod _
      · rcases mem_singleton.mp h with rfl
        exact hmod _
  rw [allowedResidues,Finset.card_sdiff_of_subset hsub,card_canonicalResidues]
  congr 1
  by_cases h : π∣G
  · rw [(modByMonic_eq_shift_iff hπ).mpr h]
    simp [forbiddenCount,h]
  · have hn : δ%ₘπ ≠ (δ+G)%ₘπ := mt (modByMonic_eq_shift_iff hπ).mp h
    simp [forbiddenCount,h,hn]

theorem allowedResidues_canonical {π δ G a : F[X]} (hπ : π.Monic)
    (ha : a ∈ allowedResidues π δ G) : a %ₘ π = a := by
  apply (modByMonic_eq_self_iff hπ).mpr
  rw [degree_eq_natDegree hπ.ne_zero]
  exact Polynomial.mem_degreeLT.mp (mem_canonicalResidues_iff.mp (mem_sdiff.mp ha).1)

theorem mod_mem_allowedResidues_iff {π : F[X]} (hπ : π.Monic) (hπi : Irreducible π)
    (δ G Y : F[X]) :
    Y %ₘ π ∈ allowedResidues π δ G ↔ ¬π ∣ (Y-δ)*(G-(Y-δ)) := by
  have hY : Y%ₘπ ∈ canonicalResidues π :=
    mem_canonicalResidues_iff.mpr (Polynomial.mem_degreeLT.mpr
      ((degree_modByMonic_lt Y hπ).trans_le degree_le_natDegree))
  simp only [allowedResidues,mem_sdiff,hY,true_and,mem_insert,mem_singleton,not_or,
    modByMonic_eq_iff_dvd_sub hπ,hπi.prime.dvd_mul]
  rw [show Y-(δ+G) = -(G-(Y-δ)) by ring,dvd_neg]

/-- CRT count on the actual top-constrained X chart, with every
tested prime off the fixed multiplier. -/
theorem card_off_endpoint_avoid (C : Chart F p) (S : Finset F[X]) (hI : C.I.Monic)
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ IsCoprime C.I π)
    (hFit : (∏ π ∈ S, π).natDegree≤C.nx) :
    Nat.card {x : C.XBox // ∀ π ∈ S, ¬π ∣ C.P x*C.Q x} =
      (∏ π ∈ S, ((Fintype.card F)^π.natDegree-forbiddenCount π C.target)) *
        (Fintype.card F)^(C.nx-(∏ π ∈ S, π).natDegree) := by
  let n := C.n-C.h
  let T : F[X] := X^n
  let δ := T-C.Pₐ.1
  let W := ∏ π ∈ S, π
  have hM : W.Monic := monic_prod_of_monic S id (fun π hπ => (hS π hπ).1)
  have hD : (C.I*W).natDegree=C.I.natDegree+W.natDegree := hI.natDegree_mul hM
  have hn : (C.I*W).natDegree≤n := by
    rw [hD]
    dsimp only [n]
    have ht := C.balance
    have hshort := C.shortD
    change W.natDegree≤C.n-(C.I.natDegree+C.h) at hFit
    omega
  let e₀ := chartXEquivSourceBox C
  let e₁ := sourceBoxEquivMonic n C.I 0
  let e₂ : {Y : M F n // C.I ∣ Y.1-(T+0)} ≃ {Y : M F n // C.I ∣ Y.1-T} :=
    Equiv.subtypeEquivRight (fun Y => by rw [add_zero])
  let e := e₀.trans (e₁.trans e₂)
  have he (x : C.XBox) : (e x).1.1=T+C.I*x.1 := rfl
  have hLift (x : C.XBox) : (e x).1.1-δ=C.P x := by
    rw [he,Chart.P]
    dsimp only [δ]
    ring
  have ef : {x : C.XBox // ∀ π ∈ S, ¬π ∣ C.P x*C.Q x} ≃
      {Y : M F n // C.I ∣ Y.1-T ∧ ∀ π ∈ S, Y.1 %ₘ π ∈ allowedResidues π δ C.target} := by
    let R (Y : {Y : M F n // C.I ∣ Y.1-T}) := ∀ π ∈ S,
      Y.1.1 %ₘ π ∈ allowedResidues π δ C.target
    have e' : {x : C.XBox // ∀ π ∈ S, ¬π ∣ C.P x*C.Q x} ≃
        {Y : {Y : M F n // C.I ∣ Y.1-T} // R Y} := by
      apply e.subtypeEquiv
      intro x
      change (∀ π ∈ S, ¬π ∣ C.P x*C.Q x) ↔ ∀ π ∈ S,
        (e x).1.1 %ₘ π ∈ allowedResidues π δ C.target
      apply forall_congr'
      intro π
      apply imp_congr_right
      intro hπ
      rw [mod_mem_allowedResidues_iff (hS π hπ).1 (hS π hπ).2.1,hLift]
      rfl
    exact e'.trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun Y : M F n => C.I ∣ Y.1-T)
      (fun Y : M F n => ∀ π ∈ S, Y.1%ₘπ ∈ allowedResidues π δ C.target))
  rw [Nat.card_congr ef]
  have hc : Nat.card {Y : M F n // C.I ∣ Y.1-T ∧
      ∀ π ∈ S, Y.1 %ₘ π ∈ allowedResidues π δ C.target} =
        (∏ π ∈ S, (allowedResidues π δ C.target).card) *
          Fintype.card F^(n-(C.I*W).natDegree) := by
    simpa only [id_eq] using (card_anchored_choices n S id
      (fun π => allowedResidues π δ C.target) C.I T hI
      (fun π hπ => (hS π hπ).1) (fun π hπ => (hS π hπ).2.2)
      (fun π hπ ρ hρ hn => OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
        (hS π hπ).1 (hS π hπ).2.1 (hS ρ hρ).1 (hS ρ hρ).2.1 hn)
      (fun π hπ _ ha => allowedResidues_canonical (hS π hπ).1 ha) hn)
  rw [hc]
  change (∏ π ∈ S, (allowedResidues π δ C.target).card)*
    Fintype.card F^(n-(C.I*W).natDegree)=_
  have hnx : n-(C.I.natDegree+W.natDegree)=C.nx-W.natDegree := by
    dsimp only [n,Chart.nx,Chart.ell]
    omega
  rw [prod_congr rfl (fun π hπ => card_allowedResidues (hS π hπ).1 δ C.target),hD,hnx]

private theorem expect_indicator_card {Ω : Type*} [Fintype Ω] (P : Ω → Prop)
    [DecidablePred P] :
    (𝔼 x : Ω, if P x then (1 : ℝ) else 0)=(Nat.card {x // P x} : ℝ)/(Fintype.card Ω : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ← Fintype.card_subtype,← Nat.card_eq_fintype_card (α := {x // P x})]

/-- Exact product of the one- or two-residue factors in the
complete fitted P box. -/
theorem expect_off_endpoint_avoid (C : Chart F p) (S : Finset F[X]) (hI : C.I.Monic)
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ IsCoprime C.I π)
    (hFit : (∏ π ∈ S, π).natDegree≤C.nx) :
    (𝔼 x : C.XBox, if ∀ π ∈ S, ¬π ∣ C.P x*C.Q x then (1 : ℝ) else 0) =
      ∏ π ∈ S, localSurvival π C.target := by
  let q := (Fintype.card F : ℝ)
  let d := (∏ π ∈ S, π).natDegree
  have hq : 0<q := by positivity
  calc
    _ = (Nat.card {x : C.XBox // ∀ π ∈ S, ¬π ∣ C.P x*C.Q x} : ℝ)/(Fintype.card C.XBox : ℝ) :=
      expect_indicator_card (fun x : C.XBox => ∀ π ∈ S, ¬π ∣ C.P x*C.Q x)
    _ = (((∏ π ∈ S, ((Fintype.card F)^π.natDegree-forbiddenCount π C.target)) : ℕ) : ℝ) /
          q^d := by
      rw [card_off_endpoint_avoid C S hI hS hFit]
      change _/(Fintype.card (V F C.nx) : ℝ)=_
      rw [card_V,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
      have he : q^C.nx=q^(C.nx-d)*q^d := by rw [← pow_add,Nat.sub_add_cancel hFit]
      rw [he]
      have hq₁ : q^(C.nx-d)≠0 := (pow_pos hq _).ne'
      have hq₂ : q^d≠0 := (pow_pos hq _).ne'
      field_simp
      rfl
    _ = _ := by
      unfold localSurvival
      have hd : d = ∑ π ∈ S, π.natDegree := by
        simpa only [id_eq] using natDegree_prod_of_monic S id (fun π hπ => (hS π hπ).1)
      rw [prod_div_distrib,← Nat.cast_prod,prod_pow_eq_pow_sum,hd]

theorem localSurvival_pos (hq : 3≤Fintype.card F) {π : F[X]}
    (hπ : Irreducible π) (G : F[X]) : 0<localSurvival π G := by
  have hq' : 1≤Fintype.card F := by omega
  have hD : 1≤π.natDegree := hπ.natDegree_pos
  have hA : 3≤Fintype.card F^π.natDegree := by
    exact hq.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hq' hD))
  have hB : forbiddenCount π G≤2 := by unfold forbiddenCount; split <;> omega
  have hC : 0<Fintype.card F^π.natDegree-forbiddenCount π G := by omega
  exact div_pos (by exact_mod_cast hC) (by positivity)

/-- Only off-I primes need be tested when the fixed residue survives
the primes of I. The finite cutoff is the actual rough cutoff. -/
def offChartPrimes (C : Chart F p) (y : ℕ) : Finset F[X] :=
  (primeBand (F := F) 1 y).filter (fun π => IsCoprime C.I π)

theorem mem_pairRoughSet_iff_off (C : Chart F p) (y : ℕ) (hSupp : supportedEndpointResidues C)
    (x : C.XBox) :
    x ∈ pairRoughSet C y ↔ ∀ π ∈ offChartPrimes C y, ¬π ∣ C.P x*C.Q x := by
  simp only [pairRoughSet,mem_filter,mem_univ,true_and]
  constructor
  · intro h π hπ
    obtain ⟨hm,hi,_,hd⟩ := mem_primeBand_iff.mp (mem_filter.mp hπ).1
    exact h π hm hi hd
  · intro h π hM hi hD
    by_cases hc : IsCoprime C.I π
    · exact h π (mem_filter.mpr ⟨mem_primeBand_iff.mpr ⟨hM,hi,hi.natDegree_pos,hD⟩,hc⟩)
    · have hπI := hi.dvd_iff_not_isCoprime.mpr (fun hh => hc hh.symm)
      let π' : MonicPrime F := ⟨π,hM,hi⟩
      have hπ' : π' ∈ OddTwin.DiagonalPrimeSieveMass.labelledFactors C.I C.hI :=
        (OddTwin.DiagonalPrimeSieveMass.mem_labelledFactors C.hI π').mpr
          ((Polynomial.mem_normalizedFactors_iff C.hI).mpr ⟨hi,hM,hπI⟩)
      exact (supportedEndpointResidues_iff C x).mp hSupp _ hπ'

/-- For a fitted fixed cutoff, the actual rough set density has its
exact positive local product. -/
theorem pairRoughSet_density_eq_product (C : Chart F p) (y : ℕ)
    (hI : C.I.Monic) (hSupp : supportedEndpointResidues C)
    (hFit : (∏ π ∈ offChartPrimes C y, π).natDegree≤C.nx) :
    ((pairRoughSet C y).dens : ℝ) = ∏ π ∈ offChartPrimes C y, localSurvival π C.target := by
  rw [← expect_roughMask]
  refine Eq.trans ?_ (expect_off_endpoint_avoid C (offChartPrimes C y) hI ?_ hFit)
  · apply expect_congr rfl
    intro x _
    simp only [roughMask,Set.indicator,Finset.mem_coe,Pi.one_apply,mem_pairRoughSet_iff_off C y hSupp]
  · intro π hπ
    obtain ⟨hp,hc⟩ := mem_filter.mp hπ
    obtain ⟨hm,hi,_,_⟩ := mem_primeBand_iff.mp hp
    exact ⟨hm,hi,hc⟩

theorem pairRoughSet_density_pos_of_fit (C : Chart F p) (y : ℕ)
    (hI : C.I.Monic) (hSupp : supportedEndpointResidues C) (hq : 3≤Fintype.card F)
    (hFit : (∏ π ∈ offChartPrimes C y, π).natDegree≤C.nx) :
    0<((pairRoughSet C y).dens : ℝ) := by
  rw [pairRoughSet_density_eq_product C y hI hSupp hFit]
  exact prod_pos (fun _π hπ => localSurvival_pos hq (mem_primeBand_iff.mp (mem_filter.mp hπ).1).2.1 _)

/-- The full degree cost of a cutoff is independent of the row
and stays fixed when the cutoff is fixed. -/
def cutoffDegree (F : Type*) [Field F] [Fintype F] (y : ℕ) : ℕ :=
  (∏ π ∈ primeBand (F := F) 1 y, π).natDegree

theorem natDegree_test_le_cutoff (S : Finset F[X]) {y : ℕ}
    (hS : S⊆primeBand (F := F) 1 y) :
    (∏ π ∈ S, π).natDegree≤cutoffDegree F y := by
  apply Polynomial.natDegree_le_of_dvd (prod_dvd_prod_of_subset _ _ id hS)
  exact (monic_prod_of_monic _ id (fun π hπ => (mem_primeBand_iff.mp hπ).1)).ne_zero

omit [Fintype F] in
theorem sd_le_nx (C : Chart F p) : C.sd≤C.nx := by
  exact Nat.sub_le_sub_right (C.balance ▸ Nat.le_add_right _ _) C.ell

theorem localSurvival_nonneg (π G : F[X]) : 0≤localSurvival π G := by
  unfold localSurvival
  positivity

theorem localSurvival_le_one (π G : F[X]) : localSurvival π G≤1 := by
  apply (div_le_one₀ (by positivity : 0<(Fintype.card F : ℝ)^π.natDegree)).2
  exact_mod_cast Nat.sub_le (Fintype.card F^π.natDegree) (forbiddenCount π G)

theorem localSurvival_one_le {π : F[X]} (hπ : Irreducible π) (G : F[X]) :
    localSurvival π 1≤localSurvival π G := by
  have h1 : ¬π∣(1 : F[X]) := fun h => hπ.not_isUnit (isUnit_of_dvd_one h)
  have h2 : forbiddenCount π G≤2 := by unfold forbiddenCount; split <;> omega
  unfold localSurvival
  rw [show forbiddenCount π 1=2 by simp [forbiddenCount,h1]]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.sub_le_sub_left h2 (Fintype.card F^π.natDegree)

/-- A positive fixed-cutoff rough lower bound uniform in the
target and in the fitted multiplier/top chart. -/
def cutoffDensityFloor (F : Type*) [Field F] [Fintype F] (y : ℕ) : ℝ :=
  ∏ π ∈ primeBand (F := F) 1 y, localSurvival π 1

theorem cutoffDensityFloor_pos (hq : 3≤Fintype.card F) (y : ℕ) :
    0<cutoffDensityFloor F y :=
  prod_pos (fun _π hπ => localSurvival_pos hq (mem_primeBand_iff.mp hπ).2.1 1)

theorem cutoffDensityFloor_le (C : Chart F p) (y : ℕ) (hI : C.I.Monic)
    (hSupp : supportedEndpointResidues C) (hFit : cutoffDegree F y≤C.sd) :
    cutoffDensityFloor F y≤((pairRoughSet C y).dens : ℝ) := by
  have hs : offChartPrimes C y⊆primeBand (F := F) 1 y := filter_subset _ _
  rw [pairRoughSet_density_eq_product C y hI hSupp
    ((natDegree_test_le_cutoff _ hs).trans (hFit.trans (sd_le_nx C)))]
  unfold cutoffDensityFloor
  calc
    _ ≤ ∏ π ∈ offChartPrimes C y, localSurvival π 1 :=
      prod_le_prod_of_subset_of_le_one₀ hs (fun π _ => localSurvival_nonneg π 1)
        (fun π _ _ => localSurvival_le_one π 1)
    _ ≤ _ := prod_le_prod₀ (fun π _ => localSurvival_nonneg π 1)
      (fun π hπ => localSurvival_one_le (mem_primeBand_iff.mp (hs hπ)).2.1 C.target)

end

end OddTwin.DoubleEmptyBoundedRoughCRT
