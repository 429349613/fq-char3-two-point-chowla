module

public import OddTwin.Core.MarkedAffineGuardLoss

import Mathlib.Tactic

/-!
# Conditional many-period signed Pellet stitch

The fixed source row's remaining local factors may be assigned to any
positive number of short period groups. Only the existing explicit
complete split-character estimate is taken as an analytic hypothesis.
A shared even A factor is deleted in the same complete local residue
with at most one hit. No periodic decomposition of unrestricted
weights, or joint smooth-row prevalence, is asserted.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.CartierWronskian (residueQuadraticChar)
open OddTwin.MarkedRepairedCompletion
open OddTwin.SameDLocalCompletion (PolyPeriodic periodMul)
open OddTwin.FiniteSignedDifferencing (PeriodicWeight)
open OddTwin.SameDGroupedCube (norm_residueChar_le_one residueCharLift grouped_completion_of_local_split_bound)
open OddTwin.MarkedEvenLocalDeletion (retainedEvenConstant retainedEvenConstant_norm_le_one
  expect_even_residue_retain_or_delete)
open OddTwin.MarkedTwoPeriodPellet
open OddTwin.MarkedLiteralTwoPeriod (LiteralPair)
open OddTwin.MarkedAffineGuardLoss (physicalYMean physicalY_factored_exact literalTerm literalTerm_norm
  norm_moebius_le_one remove_literal_two_own_marks)

namespace OddTwin.MarkedGroupedPellet

@[expose] public section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p g : ℕ}

section Grouped

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

theorem cProd_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : F[X] → ι) (S : Finset F[X]) (R : ScaledPowerRow F p g) (t : F[X]) :
    (∏ j : ι, cProd R (S.filter (fun Q => k Q=j)) t) = cProd R S t := by
  simp only [cProd,ScaledPowerRow.characterProd,Int.cast_prod]
  exact Finset.prod_fiberwise S k _

def groupedSignedMean {ι : Type*} [Fintype ι] (R₀ R₁ R₂ : ScaledPowerRow F p g)
    (f : ι → F[X] → ℂ) (ξ : AddChar (V F g) ℂ) : ℂ :=
  𝔼 t : V F g, (∏ j, f j t.1) * (ξ t *
    ((UniqueFactorizationMonoid.moebius (R₀.eval t.1)^2 *
      (UniqueFactorizationMonoid.moebius (R₁.eval t.1) *
        UniqueFactorizationMonoid.moebius (R₂.eval t.1)) : ℤ) : ℂ))

/-- Conditional signed estimate with arbitrary grouped periods and any
number of active-prime copies in the A-squarefree Wronskian. The
complete split-character bound is supplied, not inferred. -/
theorem signed_pellet_grouped_surrogate {r : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (R₀ R₁ R₂ : ScaledPowerRow F p g) {P : F[X]}
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hslope : ¬ P ∣ R₁.slope) (hPg : P.natDegree ≤ g)
    (M : Fin (r+1) → F[X]) (assign : F[X] → Fin (r+1))
    (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ g)
    (hodd : Odd (R₁.exponent P))
    (h₀ : ∀ Q ∈ R₀.factors.erase P, Q ∣ M (assign Q))
    (h₁ : ∀ Q ∈ R₁.factors.erase P, Q ∣ M (assign Q))
    (h₂ : ∀ Q ∈ R₂.factors, Q ∣ M (assign Q))
    (f : Fin (r+1) → F[X] → ℂ) (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hb : ∀ j, normBoundOne (f j)) (ξ : AddChar (V F g) ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2^(r+1) →
      ‖𝔼 y : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval y) : ℂ)‖ ≤ η) :
    let N := 2^(r+1)
    let q := (Fintype.card F : ℝ)^P.natDegree
    ∃ S : ℂ, ‖S‖^N ≤ η + ((N*N-N : ℕ) : ℝ)/q ∧
      ‖groupedSignedMean R₀ R₁ R₂ f ξ-S‖ ≤ q⁻¹ := by
  classical
  let S₀ := R₀.factors.erase P
  let S₁ := R₁.factors.erase P
  let S₂ := R₂.factors
  let part (S : Finset F[X]) (j : Fin (r+1)) := S.filter (fun Q => assign Q=j)
  let W (j : Fin (r+1)) := groupWeight R₀ R₁ R₂ (part S₀ j) (part S₁ j) (part S₂ j) (f j)
  have hpart (S : Finset F[X]) (hS : ∀ Q ∈ S, Q ∣ M (assign Q)) (j : Fin (r+1))
      (Q : F[X]) (hQ : Q ∈ part S j) : Q ∣ M j := (mem_filter.mp hQ).2 ▸ hS Q (mem_filter.mp hQ).1
  have hW (j : Fin (r+1)) : PolyPeriodic (M j) (W j) :=
    groupWeight_periodic R₀ R₁ R₂ _ _ _ (M j) (f j) (hf j)
      (hpart S₀ h₀ j) (hpart S₁ h₁ j) (hpart S₂ h₂ j)
  have hN (j : Fin (r+1)) : normBoundOne (W j) := groupWeight_norm R₀ R₁ R₂ _ _ _ (f j) (hb j)
  let w (j : Fin (r+1)) : PeriodicWeight (periodMul g (M j)) := weightLift (M j) (W j) (hW j) (hN j)
  let G (t : V F g) : ℂ := (∏ j, W j t.1) * (ξ t * (residueQuadraticChar P (R₁.eval t.1) : ℂ))
  have hG (t : V F g) : ‖G t‖ ≤ 1 := by
    apply norm_mul_bound_one ?_ (norm_mul_bound_one (ξ.norm_apply t).le (norm_residueChar_le_one _ _))
    rw [norm_prod]
    exact prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hN j t.1)
  let C₀ : ℂ := (R₀.prefactor : ℂ)^2 * ((R₁.prefactor : ℂ) * (R₂.prefactor : ℂ))
  have hC : ‖C₀‖ ≤ 1 :=
    norm_mul_bound_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (prefactor_norm_le_one R₀))
      (norm_mul_bound_one (prefactor_norm_le_one R₁) (prefactor_norm_le_one R₂))
  let N := 2^(r+1)
  let q := (Fintype.card F : ℝ)^P.natDegree
  have hBound : ‖𝔼 t : V F g, G t‖^N ≤ η + ((N*N-N : ℕ) : ℝ)/q := by
    have h := grouped_completion_of_local_split_bound hp2 hPm hslope hPg R₁.anchor M hM hg w ξ hη hLocal
    simpa only [G,R₁.eval_eq_linearPower,w,weightLift,N,q] using h
  let e := R₀.exponent P
  let c := retainedEvenConstant P R₀.anchor R₀.slope e
  let E := 𝔼 t : V F g, G t * (residueQuadraticChar P (R₀.eval t.1) : ℂ)^(2*e)
  have he : ‖E-c*(𝔼 t : V F g, G t)‖ ≤ q⁻¹ := by
    simpa only [E,c,q,R₀.eval_eq_linearPower] using
      expect_even_residue_retain_or_delete hp2 hPm hPg e R₀.anchor G hG
  have hc : ‖c‖ ≤ 1 := retainedEvenConstant_norm_le_one P R₀.anchor R₀.slope e
  have hProd (t : F[X]) : (∏ j, W j t) =
      (∏ j, f j t) * (cProd R₀ S₀ t ^ 2 * (cProd R₁ S₁ t * cProd R₂ S₂ t)) := by
    simp only [W,groupWeight,prod_mul_distrib,Finset.prod_pow,part,cProd_partition]
  have hMean : groupedSignedMean R₀ R₁ R₂ f ξ = C₀*E := by
    unfold groupedSignedMean
    rw [show E = _ from rfl,mul_expect]
    apply expect_congr rfl
    intro t _
    rw [R₀.moebius_eq_prefactor_mul_characterProd hp2 t,
      R₁.moebius_eq_prefactor_mul_characterProd hp2 t,
      R₂.moebius_eq_prefactor_mul_characterProd hp2 t,
      charProd_with_active_any R₀ P, R₁.characterProd_erase_eq hodd]
    simp only [Int.cast_mul,Int.cast_pow,C₀,G,hProd,e]
    change (∏ j, f j t.1) * (ξ t *
      (((R₀.prefactor : ℂ) * ((residueQuadraticChar P (R₀.eval t.1) : ℂ)^R₀.exponent P *
        cProd R₀ S₀ t.1))^2 *
      (((R₁.prefactor : ℂ) * ((residueQuadraticChar P (R₁.eval t.1) : ℂ) * cProd R₁ S₁ t.1)) *
        ((R₂.prefactor : ℂ) * cProd R₂ S₂ t.1)))) = _
    rw [Nat.mul_comm 2 (R₀.exponent P),pow_mul]
    ring
  refine ⟨C₀*(c*(𝔼 t : V F g, G t)),?_,?_⟩
  · change ‖C₀*(c*(𝔼 t : V F g, G t))‖^N ≤ η + ((N*N-N : ℕ) : ℝ)/q
    rw [Complex.norm_mul C₀ (c*(𝔼 t : V F g, G t)),Complex.norm_mul c _]
    have hle : ‖C₀‖*(‖c‖*‖𝔼 t : V F g, G t‖) ≤ ‖𝔼 t : V F g, G t‖ := by
      calc
        _ ≤ 1*(‖c‖*‖𝔼 t : V F g, G t‖) := mul_le_mul_of_nonneg_right hC (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hc
    exact (pow_le_pow_left₀ (by positivity) hle N).trans hBound
  · rw [hMean,← mul_sub,Complex.norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hC).trans he

end Grouped

section PhysicalSource

variable {n u v r : ℕ}

theorem groupedMean_eq_actual (L : LiteralPair F n u v) (p : ℕ)
    [Fact p.Prime] [CharP F p] (hr : v+2*u ≤ n) (h : L.PelletGuards)
    (f : Fin (r+1) → F[X] → ℂ) (ξ : AddChar (V F (L.length p)) ℂ) :
    groupedSignedMean (L.rowA p h) (L.row₁ p hr h) (L.row₂ p hr h) f ξ =
      L.actualMean p (fun t => ∏ j, f j t) (fun _ => 1) ξ := by
  simp only [groupedSignedMean,LiteralPair.actualMean,L.rowA_eval,L.row₁_eval,L.row₂_eval,one_mul]

open scoped Classical in
/-- Fixed weighted source-level estimate for the physical Y signs and
an arbitrary number of period groups. Own-mark exclusions and the
shared A-local factor have explicit errors. The complete split-symbol
estimate and existence of covered rows remain separate hypotheses. -/
theorem physicalY_grouped_surrogate (L : LiteralPair F n u v) (p y : ℕ)
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hr : v+2*u ≤ n) (h : L.PelletGuards)
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬ P ∣ L.D*L.leftMarks) (hPg : P.natDegree ≤ L.length p)
    (M : Fin (r+1) → F[X]) (assign : F[X] → Fin (r+1))
    (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ L.length p)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₀ : ∀ Q ∈ (L.rowA p h).factors, Q ≠ P → Q ∣ M (assign Q))
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors, Q ≠ P → Q ∣ M (assign Q))
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M (assign Q))
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → y ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → y ≤ P.natDegree)
    (f : Fin (r+1) → F[X] → ℂ) (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hb : ∀ j, normBoundOne (f j)) (ξ : AddChar (V F (L.length p)) ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2^(r+1) →
      ‖𝔼 z : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval z) : ℂ)‖ ≤ η) :
    let N := 2^(r+1)
    let q := (Fintype.card F : ℝ)^P.natDegree
    let d := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
      ((Fintype.card F : ℝ)^(min (L.length p) y))⁻¹
    ∃ S : ℂ, ‖S‖^N ≤ η + ((N*N-N : ℕ) : ℝ)/q ∧
      ‖physicalYMean L p (fun t => ∏ j, f j t) (fun _ => 1) ξ-S‖ ≤ q⁻¹+d := by
  classical
  let f₀ (t : F[X]) := ∏ j, f j t
  have hb₀ : normBoundOne f₀ := by
    intro t
    change ‖∏ j, f j t‖ ≤ 1
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j t)
  let term := literalTerm L p f₀ (fun _ => 1) ξ
  let q := (Fintype.card F : ℝ)^P.natDegree
  let d := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
    ((Fintype.card F : ℝ)^(min (L.length p) y))⁻¹
  let N := 2^(r+1)
  let A := 𝔼 t : V F (L.length p), term t
  let B := 𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.1) ∧
    IsCoprime L.J₂.1 (L.U₂eval p t.1) then term t else 0
  let c := (UniqueFactorizationMonoid.moebius L.J₁.1 : ℂ)*(UniqueFactorizationMonoid.moebius L.J₂.1 : ℂ)
  have hc : ‖c‖ ≤ 1 := norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)
  let dec : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial
  have h₀' : ∀ Q ∈ @Finset.erase _ dec (L.rowA p h).factors P, Q ∣ M (assign Q) := by
    intro Q hQ
    obtain ⟨hne,hm⟩ := (@Finset.mem_erase _ dec Q P _).mp hQ
    exact h₀ Q hm hne
  have h₁' : ∀ Q ∈ @Finset.erase _ dec (L.row₁ p hr h).factors P, Q ∣ M (assign Q) := by
    intro Q hQ
    obtain ⟨hne,hm⟩ := (@Finset.mem_erase _ dec Q P _).mp hQ
    exact h₁ Q hm hne
  obtain ⟨S,hS,hErr⟩ := signed_pellet_grouped_surrogate hp2 (L.rowA p h) (L.row₁ p hr h) (L.row₂ p hr h)
    hPm (L.row₁_slope_of_no_denominator_divisibility p hr h hP) hPg M assign hM hg hodd h₀' h₁' h₂ f hf hb ξ
    hη hLocal
  change ‖S‖^N ≤ η + ((N*N-N : ℕ) : ℝ)/q at hS
  rw [groupedMean_eq_actual L p hr h f ξ] at hErr
  have hA : A = L.actualMean p f₀ (fun _ => 1) ξ := rfl
  have hBA : ‖B-A‖ ≤ d := remove_literal_two_own_marks L p y hG₁ hG₂ hrough₁ hrough₂ term
    (literalTerm_norm L p f₀ (fun _ => 1) hb₀ (by intro t; simp) ξ)
  have hBS : ‖B-S‖ ≤ q⁻¹+d := by
    rw [show B-S=(B-A)+(A-S) by abel]
    have he : ‖A-S‖ ≤ q⁻¹ := by simpa only [hA,q,f₀] using hErr
    exact (norm_add_le _ _).trans ((add_le_add hBA he).trans_eq (add_comm d q⁻¹))
  refine ⟨c*S,?_,?_⟩
  · change ‖c*S‖^N ≤ η + ((N*N-N : ℕ) : ℝ)/q
    rw [Complex.norm_mul c S]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg S) hc) N).trans hS
  · change ‖physicalYMean L p f₀ (fun _ => 1) ξ-c*S‖ ≤ q⁻¹+d
    rw [physicalY_factored_exact]
    change ‖c*B-c*S‖ ≤ q⁻¹+d
    rw [← mul_sub,Complex.norm_mul c (B-S)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hBS

end PhysicalSource

end
end
end OddTwin.MarkedGroupedPellet
