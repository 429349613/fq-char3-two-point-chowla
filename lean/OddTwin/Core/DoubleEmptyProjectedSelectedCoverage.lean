module

public import OddTwin.Core.DoubleEmptyProjectedPeriodPacking

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-! The literal selected gate is covered by a fixed number of complete
periods in an explicit positive-width subchart. The coverage event
retains the actual unshared, simple active prime and the actual chosen
dyadic test. This is an exact statement about selection mass, not
positivity of that mass or a conditional signed correlation. -/

@[expose] public section

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.CartierWronskian
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyRefinementProject
open OddTwin.DoubleEmptyProjectedSharedPellet OddTwin.MarkedRepairedCompletion
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.DoubleEmptyLongSieveMajorant
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptyProjectedPeriodPacking

namespace OddTwin.DoubleEmptyProjectedSelectedCoverage

noncomputable section

variable {F : Type*} [Field F]

/-- Available length of the actual fine Cartier box in characteristic three. -/
def maximalCubeLength (C : Chart F 3) (R : Refinement C) : ℕ :=
  (R.free-(C.s+2*R.modulus.natDegree))/3

theorem maximalCubeLength_fit (C : Chart F 3) (R : Refinement C)
    (h : C.s+2*R.modulus.natDegree≤R.free) :
    C.s+2*R.modulus.natDegree+3*maximalCubeLength C R≤R.free := by
  unfold maximalCubeLength
  omega

theorem maximalCubeLength_quarter (C : Chart F 3) (R : Refinement C)
    (h : 4*(C.s+R.top+3*R.modulus.natDegree+2)≤C.n) :
    C.n≤4*maximalCubeLength C R ∧ C.s+2*R.modulus.natDegree+3*maximalCubeLength C R≤R.free := by
  unfold maximalCubeLength Refinement.free
  omega

theorem prime_dvd_C_mul_iff {Q W : F[X]} {a : F} (ha : a≠0) (hQ : Irreducible Q) :
    Q∣Polynomial.C a*W ↔ Q∣W := by
  have hu : IsUnit (Polynomial.C a) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  exact ⟨fun h => (hQ.prime.dvd_mul.mp h).resolve_left
    (fun hD => hQ.not_isUnit (isUnit_of_dvd_unit hD hu)),fun h => dvd_mul_of_dvd_right h _⟩

theorem nonzeroSmooth_C_mul_iff (B : ℕ) (W : F[X]) {a : F} (ha : a≠0) :
    nonzeroSmooth B (Polynomial.C a*W) ↔ nonzeroSmooth B W := by
  constructor
  · intro h
    exact ⟨fun he => h.1 (by simp [he]),fun Q hm hi hd =>
      h.2 Q hm hi ((prime_dvd_C_mul_iff ha hi).mpr hd)⟩
  · intro h
    exact ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr ha) h.1,fun Q hm hi hd =>
      h.2 Q hm hi ((prime_dvd_C_mul_iff ha hi).mp hd)⟩

variable [Fintype F] [CharP F 3] {C : Chart F 3} {R : Refinement C} {g : ℕ}

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

theorem rowQ_W_eq_scale (L : RefinedPelletFiber C R g) :
    L.rowQ.W=Polynomial.C L.scale*wronskian (C.D L.d) (C.Q L.x) := by
  change wronskian (C.D L.d) (Polynomial.C L.scale*C.Q L.x)=_
  simp only [wronskian,derivative_mul,derivative_C,zero_mul,zero_add]
  ring

/-- The smaller fixed count of eleven genuinely complete periods is
available when the literal finer box retains at least a quarter of n. -/
theorem exists_eleven_projected_periods (L : RefinedPelletFiber C R g)
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {B y z : ℕ}
    {l : LongChoice F y} (hl : l∈longChoices C y z) (hPy : y<P.natDegree) (hyB : y≤B)
    (hsP : nonzeroSmooth B L.rowP.W) (hsQ : nonzeroSmooth B L.rowQ.W)
    (hs : 50*C.s≤11*C.n) (hg : C.n≤4*g) (hB : 100*B≤C.n)
    (hy : 1000*y≤C.n) (hPB : P.natDegree≤B) :
    ∃ a : F[X] → Fin 11, ∃ M : Fin 11 → F[X],
      (∀ i, ¬P∣M i ∧ (M i).natDegree+P.natDegree≤g) ∧
      ∀ Q ∈ projectedPeriodSupport L P l, Q∣M (a Q) :=
  exists_projected_period_allocation L hPm hPi hl hPy hyB hsP hsQ (by decide)
    (by omega) (by omega)

/-- The actual source selection at the centre of the literal refined line. -/
def SelectedAt (L : RefinedPelletFiber C R g) (B lo hi : ℕ) : Prop :=
  selectedKernel C.target B lo hi (C.D L.d) (wronskian (C.D L.d) (C.P L.x))
    (wronskian (C.D L.d) (C.Q L.x))=1

/-- Complete grouped periods for the actual active unshared witness.
This does not use smoothness of a surrogate or assume signed cancellation. -/
def SelectedPeriodCoverage (L : RefinedPelletFiber C R g) (lo hi r : ℕ) {y : ℕ}
    (l : LongChoice F y) : Prop :=
  ∃ P ∈ primeBand lo hi,
    y<P.natDegree ∧ L.rowP.exponent P=1 ∧ P∉L.rowQ.factors ∧
    ¬P∣L.rowP.slope ∧ ¬P∣C.target ∧
    ∃ a : F[X] → Fin r, ∃ M : Fin r → F[X],
      (∀ i, ¬P∣M i ∧ (M i).natDegree+P.natDegree≤g) ∧
      ∀ Q ∈ projectedPeriodSupport L P l, Q∣M (a Q)

/-- All selected centres in this explicit subchart admit actual grouped
periods. The prime is not introduced by a second conditional sample. -/
theorem selectedAt_implies_eleven_coverage (L : RefinedPelletFiber C R g) {B lo hi y z : ℕ}
    {l : LongChoice F y} (hl : l∈longChoices C y z) (hSel : SelectedAt L B lo hi)
    (hyLo : y<lo) (hyB : y≤B) (hR : R.modulus.natDegree≤y)
    (hs : 50*C.s≤11*C.n) (hg : C.n≤4*g) (hB : 100*B≤C.n) (hy : 1000*y≤C.n) :
    SelectedPeriodCoverage L lo hi 11 l := by
  unfold SelectedAt selectedKernel at hSel
  split at hSel
  · rename_i h
    obtain ⟨hsP,hsQ,_,_,P,hP,hD,hD₂,hOther,hDP,hTarget⟩ := h
    obtain ⟨hPm,hPi,hlo,_⟩ := mem_primeBand_iff.mp hP
    have hPy : y<P.natDegree := hyLo.trans_le hlo
    have hQ' : nonzeroSmooth B L.rowQ.W := by
      rw [rowQ_W_eq_scale]
      exact (nonzeroSmooth_C_mul_iff B _ L.scale_ne_zero).mpr hsQ
    have hP' : nonzeroSmooth B L.rowP.W := hsP
    have hPB : P.natDegree≤B := hP'.2 P hPm hPi hD
    have he : L.rowP.exponent P=1 := by
      change (normalizedFactors (wronskian (C.D L.d) (C.P L.x))).count P=1
      exact count_normalizedFactors_eq hPi ((normalize_eq_self_iff_monic hPi.ne_zero).mpr hPm)
        (by rw [pow_one]; exact hD) hD₂
    have hOther' : P∉L.rowQ.factors := by
      intro hMem
      apply hOther
      have hd := (row_factor_prime L.rowQ hMem).2.2
      rw [rowQ_W_eq_scale] at hd
      exact (prime_dvd_C_mul_iff L.scale_ne_zero hPi).mp hd
    have hSlope : ¬P∣L.rowP.slope := by
      change ¬P∣C.D L.d*R.modulus^3
      intro h
      have hh := (hPi.prime.dvd_mul.mp h).resolve_left hDP
      have hdiv : P∣R.modulus := hPi.prime.dvd_of_dvd_pow hh
      exact (not_lt_of_ge ((natDegree_le_of_dvd hdiv R.modulus_ne_zero).trans hR)) hPy
    exact ⟨P,hP,hPy,he,hOther',hSlope,hTarget,
      exists_eleven_projected_periods L hPm hPi hl hPy hyB hP' hQ' hs hg hB hy hPB⟩
  · exact (zero_ne_one hSel).elim

/-- Coverage loses exactly zero of the selected weighted mass, for any
finitely supported normalization of the actual fibres. No independence
between the parameters or lower bound on selection is presumed. -/
theorem eleven_coverage_preserves_selected_mass {Ω : Type*} [Fintype Ω]
    (L : Ω → RefinedPelletFiber C R g) (w : Ω → ℝ) {B lo hi y z : ℕ}
    (l : Ω → LongChoice F y) (hl : ∀ ω, l ω∈longChoices C y z)
    (hyLo : y<lo) (hyB : y≤B) (hR : R.modulus.natDegree≤y)
    (hs : 50*C.s≤11*C.n) (hg : C.n≤4*g) (hB : 100*B≤C.n) (hy : 1000*y≤C.n) :
    (𝔼 ω, if SelectedAt (L ω) B lo hi ∧ SelectedPeriodCoverage (L ω) lo hi 11 (l ω)
       then w ω else 0) = 𝔼 ω, if SelectedAt (L ω) B lo hi then w ω else 0 := by
  apply expect_congr rfl
  intro ω _
  by_cases h : SelectedAt (L ω) B lo hi
  · simp [h,selectedAt_implies_eleven_coverage (L ω) (hl ω) h hyLo hyB hR hs hg hB hy]
  · simp [h]

end
end OddTwin.DoubleEmptyProjectedSelectedCoverage
