module

public import OddTwin.Core.DoubleEmptyProjectedPeriodCapacity
public import OddTwin.Core.DoubleEmptyLongSieveMajorant
public import OddTwin.Core.IncompleteActivePrime

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-! Greedy period allocation for the literal supports of both Wronskians
and one term of the checked dyadic roughness expansion. This only
supplies the degree and periodicity data, not a higher-cube Weil bound. -/

@[expose] public section

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.CartierWronskian OddTwin.ConditionalSmoothingBox
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyRefinementProject
open OddTwin.DoubleEmptyProjectedSharedPellet OddTwin.MarkedRepairedCompletion
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.DoubleEmptyLongSieveMajorant
open OddTwin.DoubleEmptyDyadicRoughSieve OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.MarkedWronskianSharedBudget (total_distinct_prime_degree_le_of_dvd)
open OddTwin.IncompleteActivePrime (period_products_of_degree_packing)

namespace OddTwin.DoubleEmptyProjectedPeriodPacking

noncomputable section

/-- Greedy finite packing. A maximal feasible bin with an unpacked item
has load at least `cap - b + 1`; integrality gives the `+ 1`. -/
theorem exists_bounded_finset_packing {α : Type*} (S : Finset α) (d : α → ℕ) {b cap r : ℕ}
    (hbc : b≤cap) (hItem : ∀ x ∈ S, 0<d x ∧ d x≤b)
    (hTot : (∑ x ∈ S, d x)≤r*(cap-b+1)) :
    ∃ T : Fin r → Finset α, (∀ i, T i⊆S ∧ (∑ x ∈ T i, d x)≤cap) ∧
      (∀ x ∈ S, ∃ i, x∈T i) ∧ Pairwise (fun i j => Disjoint (T i) (T j)) := by
  induction r generalizing S with
  | zero =>
      refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i⟩
      intro x hx
      have h := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hx
      have hh := (hItem x hx).1
      omega
  | succ r ih =>
      let candidates := S.powerset.filter (fun T => (∑ x ∈ T, d x)≤cap)
      obtain ⟨A,hA,hmax⟩ := candidates.exists_max_image Finset.card
        ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
      have hAS : A⊆S := mem_powerset.mp (mem_filter.mp hA).1
      have hCap : (∑ x ∈ A, d x)≤cap := (mem_filter.mp hA).2
      have hR : (∑ x ∈ S\A, d x)≤r*(cap-b+1) := by
        by_cases hn : (S\A).Nonempty
        · obtain ⟨x,hx⟩ := hn
          obtain ⟨hxS,hxA⟩ := mem_sdiff.mp hx
          have hxB := (hItem x hxS).2
          have hLoad : cap-b+1≤∑ x ∈ A, d x := by
            by_contra! hl
            have hIns : insert x A ∈ candidates := by
              refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxS hAS),?_⟩
              rw [sum_insert hxA]
              omega
            have h := hmax _ hIns
            rw [card_insert_of_notMem hxA] at h
            omega
          have hsum := sum_sdiff (f := d) hAS
          rw [Nat.succ_mul] at hTot
          omega
        · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
          exact Nat.zero_le _
      obtain ⟨U,hU,hCover,hDisj⟩ := ih (S\A)
        (fun x hx => hItem x (mem_sdiff.mp hx).1) hR
      refine ⟨Fin.cons A U,?_,?_,?_⟩
      · intro i
        refine Fin.cases ⟨hAS,hCap⟩ (fun j => ?_) i
        simpa only [Fin.cons_succ] using
          (show U j⊆S ∧ (∑ x ∈ U j, d x)≤cap from
            ⟨(hU j).1.trans sdiff_subset,(hU j).2⟩)
      · intro x hx
        by_cases hxa : x∈A
        · exact ⟨0,hxa⟩
        · obtain ⟨j,hj⟩ := hCover x (mem_sdiff.mpr ⟨hx,hxa⟩)
          exact ⟨j.succ,hj⟩
      · intro i j hne
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hne rfl).elim
        · exact (disjoint_sdiff : Disjoint A (S\A)).mono_right (hU _).1
        · exact (disjoint_sdiff : Disjoint A (S\A)).symm.mono_left (hU _).1
        · exact hDisj (fun h => hne (congrArg Fin.succ h))

/-- A greedy cover is also a degree-bounded assignment to labelled bins. -/
theorem exists_degree_packing {α : Type*} (S : Finset α) (d : α → ℕ) {b cap r : ℕ}
    (hr : 0<r) (hbc : b≤cap) (hItem : ∀ x ∈ S, 0<d x ∧ d x≤b)
    (hTot : (∑ x ∈ S, d x)≤r*(cap-b+1)) :
    ∃ a : α → Fin r, ∀ i, (∑ x ∈ S.filter (fun x => a x=i), d x)≤cap := by
  obtain ⟨T,hT,hCov,_⟩ := exists_bounded_finset_packing S d hbc hItem hTot
  let a (x : α) : Fin r := if h : x∈S then Classical.choose (hCov x h) else ⟨0,hr⟩
  refine ⟨a,fun i => ?_⟩
  apply le_trans _ (hT i).2
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
    have hh := Classical.choose_spec (hCov x hxs)
    have he : Classical.choose (hCov x hxs)=i := by simpa [a,hxs] using hxi
    rw [he] at hh
    exact hh
  · exact fun _ _ _ => Nat.zero_le _

variable {F : Type*} [Field F]
section RowFactor

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

/-- Factor support from Pellet's actual normalized factor multiset. -/
theorem row_factor_prime {p g : ℕ} (L : ScaledPowerRow F p g) {Q : F[X]} (hQ : Q∈L.factors) :
    Q.Monic ∧ Irreducible Q ∧ Q∣L.W := by
  have hh : Q∈normalizedFactors L.W := by
    rwa [ScaledPowerRow.factors,Multiset.mem_toFinset] at hQ
  have h := (mem_normalizedFactors_iff' L.wronskian_ne_zero).mp hh
  exact ⟨(normalize_eq_self_iff_monic h.1.ne_zero).mp h.2.1,h.1,h.2.2⟩

theorem row_factor_natDegree_pos {p g : ℕ} (L : ScaledPowerRow F p g) {Q : F[X]}
    (hQ : Q∈L.factors) : 0<Q.natDegree :=
  (row_factor_prime L hQ).2.1.natDegree_pos

theorem row_support_degree_le {p g : ℕ} (L : ScaledPowerRow F p g) :
    (∑ Q ∈ L.factors, Q.natDegree)≤L.W.natDegree :=
  total_distinct_prime_degree_le_of_dvd L.wronskian_ne_zero
    (fun _ h => (row_factor_prime L h).1) (fun _ h => (row_factor_prime L h).2.1)
    (fun _ h => (row_factor_prime L h).2.2)

end RowFactor

private theorem sum_nat_union_le {α : Type*} (d : α → ℕ) (S T : Finset α) :
    (∑ x ∈ S ∪ T, d x) ≤ (∑ x ∈ S, d x)+(∑ x ∈ T, d x) := by
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := d)
  omega

theorem natDegree_wronskian_le_add (D A : F[X]) :
    (wronskian D A).natDegree≤D.natDegree+A.natDegree := by
  rw [wronskian]
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add_left (A.natDegree_derivative_le.trans (Nat.sub_le _ _)) _))
    (natDegree_mul_le.trans (Nat.add_le_add_right (D.natDegree_derivative_le.trans (Nat.sub_le _ _)) _))

variable [Fintype F]

/-- The exact degree interval of each literal chosen Bonferroni factor. -/
theorem longChoice_prime_degree_le {p y z : ℕ} (C : Chart F p) {l : LongChoice F y}
    (hl : l∈longChoices C y z) {Q : F[X]} (hQ : Q∈longModulusFactors l) : Q.natDegree≤y := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hQ
  have hi' := (OddTwin.DoubleEmptyShortProductSieve.mem_upperTests.mp
    (mem_pi.mp hl i.1 i.2)).1 hi
  have hb := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi').1).1).1
  exact (OddTwin.DoubleEmptyUnsharedPrime.mem_primeBand_iff.mp hb).2.2.2

variable [CharP F 3] {C : Chart F 3} {R : Refinement C} {g : ℕ}

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

/-- Only the active prime is removed from the full Wronskian supports.
Even Pellet exponents cannot be discarded here, since their character can be zero. -/
def projectedPeriodSupport (L : RefinedPelletFiber C R g) (P : F[X]) {y : ℕ}
    (l : LongChoice F y) : Finset F[X] :=
  ((L.rowP.factors ∪ L.rowQ.factors).erase P) ∪ longModulusFactors l

theorem projectedPeriodSupport_prime (L : RefinedPelletFiber C R g) {P : F[X]} {y z : ℕ}
    {l : LongChoice F y} (hl : l∈longChoices C y z) (hPy : y<P.natDegree)
    {Q : F[X]} (hQ : Q∈projectedPeriodSupport L P l) : Q.Monic ∧ Irreducible Q ∧ Q≠P := by
  rcases mem_union.mp hQ with hW | hL
  · obtain ⟨hne,hW⟩ := mem_erase.mp hW
    rcases mem_union.mp hW with h | h
    · exact ⟨(row_factor_prime L.rowP h).1,(row_factor_prime L.rowP h).2.1,hne⟩
    · exact ⟨(row_factor_prime L.rowQ h).1,(row_factor_prime L.rowQ h).2.1,hne⟩
  · have hh := (longChoice_support C y z hl).1 Q hL
    exact ⟨hh.1,hh.2.1,fun he => not_lt_of_ge (he ▸ longChoice_prime_degree_le C hl hL) hPy⟩

theorem projectedPeriodSupport_degree_le (L : RefinedPelletFiber C R g) (P : F[X]) {y z : ℕ}
    {l : LongChoice F y} (hl : l∈longChoices C y z) :
    (∑ Q ∈ projectedPeriodSupport L P l, Q.natDegree)≤2*(C.n+C.s)+46*y := by
  have hL := (longChoice_support C y z hl).2
  rw [natDegree_prod_of_monic _ _ (fun Q hQ => ((longChoice_support C y z hl).1 Q hQ).1)] at hL
  have hW₁ : L.rowP.W.natDegree≤C.n+C.s := by
    have h := natDegree_wronskian_le_add (C.D L.d) (C.P L.x)
    have hP : (C.P L.x).natDegree=C.n := (C.conditionedP L.x).1.2.2
    rw [(C.D_monic_degree L.d).2,hP,add_comm] at h
    exact h
  have hW₂ : L.rowQ.W.natDegree≤C.n+C.s := by
    have h := natDegree_wronskian_le_add (C.D L.d) (Polynomial.C L.scale*C.Q L.x)
    rw [(C.D_monic_degree L.d).2,L.Q_monic.2,add_comm] at h
    exact h
  have hA := row_support_degree_le L.rowP
  have hB := row_support_degree_le L.rowQ
  have hAB : (∑ Q ∈ (L.rowP.factors ∪ L.rowQ.factors).erase P, Q.natDegree)≤
      (∑ Q ∈ L.rowP.factors, Q.natDegree)+(∑ Q ∈ L.rowQ.factors, Q.natDegree) :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (sum_nat_union_le _ _ _)
  have hU := sum_nat_union_le (fun Q : F[X] => Q.natDegree)
    ((L.rowP.factors ∪ L.rowQ.factors).erase P) (longModulusFactors l)
  unfold projectedPeriodSupport
  omega

/-- A genuine period allocation for both endpoint Pellet products and a
fixed literal roughness term. The same assignment is used for every occurrence
of a prime, including shared Wronskian primes. -/
theorem exists_projected_period_allocation (L : RefinedPelletFiber C R g)
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {B y z r : ℕ}
    {l : LongChoice F y} (hl : l∈longChoices C y z) (hPy : y<P.natDegree) (hyB : y≤B)
    (hsP : nonzeroSmooth B L.rowP.W) (hsQ : nonzeroSmooth B L.rowQ.W)
    (hr : 0<r) (hfit : B+P.natDegree≤g)
    (hTot : 2*(C.n+C.s)+46*y≤r*(g-P.natDegree-B+1)) :
    ∃ a : F[X] → Fin r, ∃ M : Fin r → F[X],
      (∀ i, ¬P∣M i ∧ (M i).natDegree+P.natDegree≤g) ∧
      ∀ Q ∈ projectedPeriodSupport L P l, Q∣M (a Q) := by
  let S := projectedPeriodSupport L P l
  have hs (Q : F[X]) (hQ : Q∈S) := projectedPeriodSupport_prime L hl hPy hQ
  have hsize (Q : F[X]) (hQ : Q∈S) : 0<Q.natDegree ∧ Q.natDegree≤B := by
    refine ⟨(hs Q hQ).2.1.natDegree_pos,?_⟩
    rcases mem_union.mp hQ with h | h
    · rcases mem_union.mp (mem_erase.mp h).2 with h | h
      · obtain ⟨hm,hi,hd⟩ := row_factor_prime L.rowP h
        exact hsP.2 Q hm hi hd
      · obtain ⟨hm,hi,hd⟩ := row_factor_prime L.rowQ h
        exact hsQ.2 Q hm hi hd
    · exact (longChoice_prime_degree_le C hl h).trans hyB
  have hdeg := (projectedPeriodSupport_degree_le L P hl).trans hTot
  obtain ⟨a,ha⟩ := exists_degree_packing S natDegree hr (show B≤g-P.natDegree by omega) hsize hdeg
  obtain ⟨M,hM,hCover⟩ := period_products_of_degree_packing hPm hPi S hs a
    (show P.natDegree≤g by omega) ha
  exact ⟨a,M,fun i => ⟨(hM i).1,by have := (hM i).2; omega⟩,hCover⟩

/-- A concrete finite number of complete periods under degree margins
compatible with `s ≈ n/5`, `g ≥ n/5` and small smooth/rough cutoffs.
This is a packing result, not a claim of a 16-step character estimate. -/
theorem exists_sixteen_projected_periods (L : RefinedPelletFiber C R g)
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {B y z : ℕ}
    {l : LongChoice F y} (hl : l∈longChoices C y z) (hPy : y<P.natDegree) (hyB : y≤B)
    (hsP : nonzeroSmooth B L.rowP.W) (hsQ : nonzeroSmooth B L.rowQ.W)
    (hs : 4*C.s≤C.n) (hg : C.n≤5*g) (hB : 100*B≤C.n)
    (hy : 460*y≤C.n) (hPB : P.natDegree≤B) :
    ∃ a : F[X] → Fin 16, ∃ M : Fin 16 → F[X],
      (∀ i, ¬P∣M i ∧ (M i).natDegree+P.natDegree≤g) ∧
      ∀ Q ∈ projectedPeriodSupport L P l, Q∣M (a Q) :=
  exists_projected_period_allocation L hPm hPi hl hPy hyB hsP hsQ (by decide)
    (by omega) (by omega)

end
end OddTwin.DoubleEmptyProjectedPeriodPacking
