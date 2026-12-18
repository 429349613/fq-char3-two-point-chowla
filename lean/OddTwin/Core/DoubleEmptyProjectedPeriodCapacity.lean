module

public import OddTwin.Core.DoubleEmptyProjectedSharedPellet
public import OddTwin.Core.MarkedPeriodCapacity

import Mathlib.Tactic

/-! The exact odd Pellet support cannot fit in a small number of complete
periods on a regular literal refined Cartier line. The mass statement is
only a bound by the explicit exceptional-row mass. -/

@[expose] public section

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyRefinementProject
open OddTwin.DoubleEmptyProjectedSharedPellet OddTwin.MarkedRepairedCompletion
open OddTwin.MarkedWronskianSharedBudget (repeatedHalfDegree)
open OddTwin.MarkedPeriodCapacity (distinct_prime_degree_le_short_periods_add_active)

namespace OddTwin.DoubleEmptyProjectedPeriodCapacity

noncomputable section

variable {F : Type*} [Field F]

/-- The normalized factors occurring to odd exponent, not all distinct factors. -/
def oddPelletPrimes (W : F[X]) : Finset F[X] :=
  (normalizedFactors W).toFinset.filter fun Q => Odd ((normalizedFactors W).count Q)

theorem mem_normalizedFactors_of_mem_oddPelletPrimes {W Q : F[X]}
    (hQ : Q ∈ oddPelletPrimes W) : Q ∈ normalizedFactors W :=
  Multiset.mem_toFinset.mp (mem_filter.mp hQ).1

theorem oddPelletPrimes_prime {W Q : F[X]} (hW : W ≠ 0) (hQ : Q ∈ oddPelletPrimes W) :
    Q.Monic ∧ Irreducible Q ∧ Q ∣ W := by
  have h := (mem_normalizedFactors_iff' hW).mp
    (mem_normalizedFactors_of_mem_oddPelletPrimes hQ)
  exact ⟨(normalize_eq_self_iff_monic h.1.ne_zero).mp h.2.1,h.1,h.2.2⟩

/-- Every non-odd degree is accounted for exactly by twice the repeated half. -/
theorem oddPelletPrimes_degree_add_repeat (W : F[X]) :
    (∑ Q ∈ oddPelletPrimes W, Q.natDegree) + 2*repeatedHalfDegree W = W.natDegree := by
  have hmult : (∑ Q ∈ (normalizedFactors W).toFinset,
        (normalizedFactors W).count Q*Q.natDegree) = W.natDegree := by
    calc
      _ = ((normalizedFactors W).map natDegree).sum := by
        rw [sum_multiset_map_count]
        simp only [nsmul_eq_mul,Nat.cast_id]
      _ = _ := sum_natDegree_normalizedFactors W
  rw [oddPelletPrimes,sum_filter,repeatedHalfDegree,mul_sum,← sum_add_distrib,← hmult]
  apply sum_congr rfl
  intro Q _
  let m := (normalizedFactors W).count Q
  change (if Odd m then Q.natDegree else 0)+2*(m/2*Q.natDegree)=m*Q.natDegree
  by_cases h : Odd m
  · have hm : m = 1+2*(m/2) := by
      have hm := Nat.odd_iff.mp h
      have := Nat.mod_add_div m 2
      omega
    rw [ite_eq_left h]
    calc
      _ = (1+2*(m/2))*Q.natDegree := by ring
      _ = _ := by rw [← hm]
  · have hm : m = 2*(m/2) := by
      have hm : m%2 ≠ 1 := fun he => h (Nat.odd_iff.mpr he)
      have := Nat.mod_add_div m 2
      omega
    rw [ite_eq_right h,zero_add,← mul_assoc,← hm]

theorem degree_le_short_periods_of_odd_cover {ι : Type*} (J : Finset ι)
    (W P : F[X]) (g : ℕ) (M : ι → F[X]) (hW : W ≠ 0)
    (hM : ∀ i ∈ J, ¬P∣M i) (hfit : ∀ i ∈ J, (M i).natDegree+P.natDegree≤g)
    (hcover : ∀ Q ∈ oddPelletPrimes W, Q≠P → ∃ i ∈ J, Q∣M i) :
    W.natDegree ≤ J.card*(g-P.natDegree)+P.natDegree+2*repeatedHalfDegree W := by
  rw [← oddPelletPrimes_degree_add_repeat W]
  exact Nat.add_le_add_right (distinct_prime_degree_le_short_periods_add_active J M
    (oddPelletPrimes W) P g hM hfit (fun Q hQ => (oddPelletPrimes_prime hW hQ).1)
    (fun Q hQ => (oddPelletPrimes_prime hW hQ).2.1) hcover) _

variable [Fintype F] [CharP F 3] {C : Chart F 3} {R : Refinement C} {g : ℕ}
local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

/-- Literal union of the two parity supports, leaving the distinguished local prime. -/
def oddFibreComplement (L : RefinedPelletFiber C R g) (P : F[X]) : Finset F[X] :=
  ((oddPelletPrimes L.rowP.W) ∪ (oddPelletPrimes L.rowQ.W)).erase P

def HasOddPeriodCoverage (L : RefinedPelletFiber C R g) (P : F[X]) (r : ℕ) : Prop :=
  ∃ M : Fin r → F[X], (∀ i, ¬P∣M i) ∧ (∀ i, (M i).natDegree+P.natDegree≤g) ∧
    ∀ Q ∈ oddFibreComplement L P, ∃ i, Q∣M i

/-- Even the weaker odd-support predicate is forced by the two actual Pellet period guards. -/
theorem hasOddPeriodCoverage_two_of_full (L : RefinedPelletFiber C R g) {P M₁ M₂ : F[X]}
    (hM₁ : ¬P∣M₁) (hM₂ : ¬P∣M₂)
    (hg₁ : M₁.natDegree+P.natDegree≤g) (hg₂ : M₂.natDegree+P.natDegree≤g)
    (h₁ : ∀ Q ∈ L.rowP.factors.erase P, Q∣M₁ ∨ Q∣M₂)
    (h₂ : ∀ Q ∈ L.rowQ.factors.erase P, Q∣M₁ ∨ Q∣M₂) :
    HasOddPeriodCoverage L P 2 := by
  let M : Fin 2 → F[X] := ![M₁,M₂]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hM₁
    · exact hM₂
  · intro i
    fin_cases i
    · exact hg₁
    · exact hg₂
  · intro Q hQ
    obtain ⟨hne,hqu⟩ := mem_erase.mp hQ
    have hm (X : ScaledPowerRow F 3 g) (h : Q ∈ oddPelletPrimes X.W) :
        Q ∈ X.factors := by
      rw [ScaledPowerRow.factors,Multiset.mem_toFinset]
      exact mem_normalizedFactors_of_mem_oddPelletPrimes h
    rcases mem_union.mp hqu with h | h
    · rcases h₁ Q (mem_erase.mpr ⟨hne,hm _ h⟩) with hd | hd
      · exact ⟨0,hd⟩
      · exact ⟨1,hd⟩
    · rcases h₂ Q (mem_erase.mpr ⟨hne,hm _ h⟩) with hd | hd
      · exact ⟨0,hd⟩
      · exact ⟨1,hd⟩

theorem firstDegree_le_of_oddCoverage (L : RefinedPelletFiber C R g) {P : F[X]} {r : ℕ}
    (hr : 0<r) (h : HasOddPeriodCoverage L P r) :
    L.rowP.W.natDegree ≤ r*g+2*repeatedHalfDegree L.rowP.W := by
  obtain ⟨M,hM,hfit,hc⟩ := h
  have hcap := degree_le_short_periods_of_odd_cover (Finset.univ : Finset (Fin r))
    L.rowP.W P g M L.WP (fun j _ => hM j) (fun j _ => hfit j)
    (fun Q hQ hne => by
      obtain ⟨j,hj⟩ := hc Q (mem_erase.mpr ⟨hne,mem_union_left _ hQ⟩)
      exact ⟨j,mem_univ _,hj⟩)
  rw [card_univ,Fintype.card_fin] at hcap
  have hPg : P.natDegree≤g := (Nat.le_add_left _ _).trans (hfit ⟨0,hr⟩)
  have ha : P.natDegree ≤ r*P.natDegree := by
    simpa using Nat.mul_le_mul_right P.natDegree (show 1≤r from hr)
  have hb : r*(g-P.natDegree)+P.natDegree ≤ r*g := by
    calc
      _ ≤ r*(g-P.natDegree)+r*P.natDegree := Nat.add_le_add_left ha _
      _ = _ := by rw [← mul_add,Nat.sub_add_cancel hPg]
  exact hcap.trans (Nat.add_le_add_right hb _)

/-- Near-full first Wronskian degree and small repeated half-degree. -/
def RegularFirst (L : RefinedPelletFiber C R g) (T : ℕ) : Prop :=
  C.n+C.s≤L.rowP.W.natDegree+T+1 ∧ repeatedHalfDegree L.rowP.W≤T

theorem no_small_odd_coverage (L : RefinedPelletFiber C R g) (P : F[X]) {r T : ℕ}
    (hr : 0<r) (hr₄ : r≤4) (hreg : RegularFirst L T) (hgap : C.n+9*T+3<7*C.s) :
    ¬HasOddPeriodCoverage L P r := by
  intro hc
  have hd := firstDegree_le_of_oddCoverage L hr hc
  have hg := L.width
  have hf : R.free≤C.n := by unfold Refinement.free; omega
  have hrg := Nat.mul_le_mul_right g hr₄
  obtain ⟨h₁,h₂⟩ := hreg
  omega

/-- An explicit floor-tolerant form for the manuscript's s ≈ n/5 regime. -/
theorem no_small_odd_coverage_near_fifth (L : RefinedPelletFiber C R g) (P : F[X])
    {r T B : ℕ} (hr : 0<r) (hr₄ : r≤4) (hreg : RegularFirst L T)
    (hround : C.n/5≤C.s+B) (hmargin : 35*B+45*T+43<2*C.n) :
    ¬HasOddPeriodCoverage L P r :=
  no_small_odd_coverage L P hr hr₄ hreg (by omega)

/-- For any actual family of refined fibres, all mass seen by a small number
of complete periods is confined to the explicit nonregular sector. -/
theorem odd_coverage_mass_le_nonregular {Ω : Type*} [Fintype Ω]
    (L : Ω → RefinedPelletFiber C R g) (P : Ω → F[X]) (w : Ω → ℝ) (hw : ∀ ω, 0≤w ω)
    {r T : ℕ} (hr : 0<r) (hr₄ : r≤4) (hgap : C.n+9*T+3<7*C.s) :
    (𝔼 ω, if HasOddPeriodCoverage (L ω) (P ω) r then w ω else 0) ≤
      𝔼 ω, if ¬RegularFirst (L ω) T then w ω else 0 := by
  apply expect_le_expect
  intro ω _
  by_cases hreg : RegularFirst (L ω) T
  · simp [hreg,no_small_odd_coverage (L ω) (P ω) hr hr₄ hreg hgap]
  · simp only [hreg,not_false_eq_true,ite_true]
    split
    · exact le_rfl
    · exact hw ω

end
end OddTwin.DoubleEmptyProjectedPeriodCapacity
