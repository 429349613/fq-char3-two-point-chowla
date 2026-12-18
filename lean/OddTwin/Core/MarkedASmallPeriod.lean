module

public import OddTwin.Core.MarkedASquarefreeGuard

import Mathlib.Tactic

/-!
# Absorb only low A-prime guards into short periods

Adding the low A-Wronskian prime tests does not change the original
squarefree-filtered signed average. The high A-prime tests are rare
local deletions. Thus the A-Wronskian itself need not be smooth:
only its low factors must be assigned to short periods.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.MarkedASquarefreeGuard
open OddTwin.MarkedAffineGuardLoss (physicalYMean)
open OddTwin.MarkedGroupedPellet (signed_pellet_grouped_surrogate)
open OddTwin.MarkedTwoPeriodPellet (normBoundOne norm_mul_bound_one)
open OddTwin.MarkedRepairedCompletion (ScaledPowerRow dvd_affine_power_add_period_iff)
open OddTwin.MarkedLiteralTwoPeriod (LiteralPair)
open OddTwin.SameDLocalCompletion (PolyPeriodic)
open OddTwin.SameDGroupedCube (residueCharLift)

namespace OddTwin.MarkedASmallPeriod

@[expose] public section

noncomputable section

variable {F : Type*} [Field F] {p g : ℕ}

def lowPrimes (R : ScaledPowerRow F p g) (y : ℕ) : Finset F[X] :=
  R.factors.filter (fun P => P.natDegree < y)

open scoped Classical in
def guardValue (R : ScaledPowerRow F p g) (S : Finset F[X]) (t : F[X]) : ℂ :=
  if ∀ Q ∈ S, ¬ Q ∣ R.eval t then 1 else 0

theorem guardValue_norm_le_one (R : ScaledPowerRow F p g) (S : Finset F[X]) :
    normBoundOne (guardValue R S) := by
  intro t
  unfold guardValue
  split_ifs <;> simp

theorem guardValue_periodic (R : ScaledPowerRow F p g) (S : Finset F[X])
    (M : F[X]) (hS : ∀ Q ∈ S, Q ∣ M) : PolyPeriodic M (guardValue R S) := by
  classical
  intro t u
  have he (Q : F[X]) (hQ : Q ∈ S) : Q ∣ R.eval (t+M*u) ↔ Q ∣ R.eval t := by
    rw [R.eval_eq_linearPower,R.eval_eq_linearPower]
    exact dvd_affine_power_add_period_iff (hS Q hQ) R.anchor R.slope t u
  have hg : (∀ Q ∈ S, ¬ Q ∣ R.eval (t+M*u)) ↔ ∀ Q ∈ S, ¬ Q ∣ R.eval t := by
    constructor <;> intro h Q hQ hd
    · exact h Q hQ ((he Q hQ).mpr hd)
    · exact h Q hQ ((he Q hQ).mp hd)
  change (if ∀ Q ∈ S, ¬ Q ∣ R.eval (t+M*u) then (1:ℂ) else 0) =
    (if ∀ Q ∈ S, ¬ Q ∣ R.eval t then (1:ℂ) else 0)
  by_cases ht : ∀ Q ∈ S, ¬ Q ∣ R.eval t
  · rw [ite_eq_left (hg.mpr ht),ite_eq_left ht]
  · rw [ite_eq_right (fun h => ht (hg.mp h)),ite_eq_right ht]

open scoped Classical in
theorem guardValue_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ScaledPowerRow F p g) (S : Finset F[X]) (assign : F[X] → ι) (t : F[X]) :
    (∏ j : ι, guardValue R (S.filter (fun Q => assign Q=j)) t) = guardValue R S t := by
  classical
  by_cases h : ∀ Q ∈ S, ¬ Q ∣ R.eval t
  · have he : guardValue R S t = 1 := ite_eq_left h
    rw [he]
    have h₁ (j : ι) : guardValue R (S.filter (fun Q => assign Q=j)) t = 1 := by
      unfold guardValue
      exact ite_eq_left (fun Q hQ => h Q (mem_filter.mp hQ).1)
    simp_rw [h₁,Finset.prod_const_one]
  · have hh := h
    push Not at hh
    obtain ⟨Q,hQ,hD⟩ := hh
    have hzero : guardValue R (S.filter (fun P => assign P=assign Q)) t = 0 := by
      unfold guardValue
      exact ite_eq_right fun he => he Q (mem_filter.mpr ⟨hQ,rfl⟩) hD
    have he : guardValue R S t = 0 := ite_eq_right h
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ (assign Q)) hzero

open scoped Classical in
theorem guardValue_lowPrimes_eq (R : ScaledPowerRow F p g) (y : ℕ) (t : F[X]) :
    guardValue R (lowPrimes R y) t = if smallGuard R y t then 1 else 0 := by
  unfold guardValue smallGuard
  congr 1
  apply propext
  constructor
  · intro h Q hQ hy
    exact h Q (mem_filter.mpr ⟨hQ,hy⟩)
  · intro h Q hQ
    exact h Q (mem_filter.mp hQ).1 (mem_filter.mp hQ).2

def addLowGuard {ι : Type*} [DecidableEq ι] (R : ScaledPowerRow F p g) (y : ℕ)
    (assign : F[X] → ι) (f : ι → F[X] → ℂ) (j : ι) (t : F[X]) : ℂ :=
  f j t * guardValue R ((lowPrimes R y).filter (fun Q => assign Q=j)) t

theorem addLowGuard_norm {ι : Type*} [DecidableEq ι] (R : ScaledPowerRow F p g) (y : ℕ)
    (assign : F[X] → ι) (f : ι → F[X] → ℂ) (hb : ∀ j, normBoundOne (f j)) (j : ι) :
    normBoundOne (addLowGuard R y assign f j) := by
  intro t
  exact norm_mul_bound_one (hb j t) (guardValue_norm_le_one R _ t)

theorem addLowGuard_periodic {ι : Type*} [DecidableEq ι] (R : ScaledPowerRow F p g) (y : ℕ)
    (assign : F[X] → ι) (f : ι → F[X] → ℂ) (M : ι → F[X])
    (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hLow : ∀ Q ∈ lowPrimes R y, Q ∣ M (assign Q)) (j : ι) :
    PolyPeriodic (M j) (addLowGuard R y assign f j) := by
  intro t u
  unfold addLowGuard
  rw [hf j]
  have hQ (Q : F[X]) (hQm : Q ∈ (lowPrimes R y).filter (fun Q => assign Q=j)) : Q ∣ M j :=
    (mem_filter.mp hQm).2 ▸ hLow Q (mem_filter.mp hQm).1
  rw [guardValue_periodic R _ (M j) hQ]

open scoped Classical in
theorem addLowGuard_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ScaledPowerRow F p g) (y : ℕ)
    (assign : F[X] → ι) (f : ι → F[X] → ℂ) (t : F[X]) :
    (∏ j, addLowGuard R y assign f j t) =
      (∏ j, f j t) * if smallGuard R y t then 1 else 0 := by
  simp only [addLowGuard,prod_mul_distrib,guardValue_partition,guardValue_lowPrimes_eq]

section Literal

variable [Fintype F] {n u v r : ℕ}

open scoped Classical in
theorem physicalY_addLowGuard_exact (L : LiteralPair F n u v) (p y : ℕ)
    [Fact p.Prime] [CharP F p] (h : L.PelletGuards)
    (assign : F[X] → Fin (r+1)) (f : Fin (r+1) → F[X] → ℂ)
    (ξ : AddChar (V F (L.length p)) ℂ) :
    physicalYMean L p (fun t => ∏ j, addLowGuard (L.rowA p h) y assign f j t) (fun _ => 1) ξ =
      physicalYMean L p (fun t => ∏ j, f j t) (fun _ => 1) ξ := by
  classical
  unfold physicalYMean
  apply expect_congr rfl
  intro t _
  dsimp only
  rw [addLowGuard_prod]
  by_cases hA : Squarefree (L.Aeval p t.1)
  · have hs : smallGuard (L.rowA p h) y t.1 :=
      ((row_squarefree_iff_split_guard (L.rowA p h) y t.1).mp (by rwa [L.rowA_eval])).1
    rw [ite_eq_left hs,mul_one]
  · simp [moebius_of_not_squarefree hA]

open scoped Classical in
/-- The physical-Y grouped estimate requires a cover only of the two
signed Wronskians and the *low* A-prime tests. No low-prime support is
assumed of the original bounded periodic weights. -/
theorem physicalY_grouped_only_low_A_cover (L : LiteralPair F n u v) (p yA yJ : ℕ)
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (hr : v+2*u ≤ n) (h : L.PelletGuards)
    (hDA : Squarefree (L.D*L.aMarks))
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬ P ∣ L.D*L.leftMarks) (hPg : P.natDegree ≤ L.length p)
    (M : Fin (r+1) → F[X]) (assign : F[X] → Fin (r+1))
    (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ L.length p)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors, Q ≠ P → Q ∣ M (assign Q))
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M (assign Q))
    (hLow : ∀ Q ∈ lowPrimes (L.rowA p h) yA, Q ∣ M (assign Q))
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → yJ ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → yJ ≤ P.natDegree)
    (f : Fin (r+1) → F[X] → ℂ) (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hb : ∀ j, normBoundOne (f j)) (ξ : AddChar (V F (L.length p)) ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2^(r+1) →
      ‖𝔼 z : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval z) : ℂ)‖ ≤ η) :
    let N := 2^(r+1)
    let q := (Fintype.card F : ℝ)^P.natDegree
    let dA := ((largePrimes (L.rowA p h) yA).card : ℝ)*
      ((Fintype.card F : ℝ)^(min (L.length p) yA))⁻¹
    let dJ := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
      ((Fintype.card F : ℝ)^(min (L.length p) yJ))⁻¹
    ∃ S : ℂ, ‖S‖^N ≤ η + ((N*N-N : ℕ) : ℝ)/q ∧
      ‖physicalYMean L p (fun t => ∏ j, f j t) (fun _ => 1) ξ-S‖ ≤ q⁻¹+dA+dJ := by
  classical
  let f' := addLowGuard (L.rowA p h) yA assign f
  have hb' := addLowGuard_norm (L.rowA p h) yA assign f hb
  have hf' := addLowGuard_periodic (L.rowA p h) yA assign f M hf hLow
  have hroughA (t : V F (L.length p)) (ht : (∏ j, f' j t.1) ≠ 0) : smallGuard (L.rowA p h) yA t.1 := by
    by_contra hn
    apply ht
    change (∏ j, addLowGuard (L.rowA p h) yA assign f j t.1) = 0
    rw [addLowGuard_prod,ite_eq_right hn,mul_zero]
  have hh := physicalY_grouped_without_A_cover L p yA yJ hp2 hr h hDA hPm hP hPg M assign
    hM hg hodd h₁ h₂ hG₁ hG₂ hrough₁ hrough₂ f' hf' hb' ξ hroughA hη hLocal
  dsimp only [f'] at hh
  rw [physicalY_addLowGuard_exact L p yA h assign f ξ] at hh
  exact hh

end Literal
end
end
end OddTwin.MarkedASmallPeriod
