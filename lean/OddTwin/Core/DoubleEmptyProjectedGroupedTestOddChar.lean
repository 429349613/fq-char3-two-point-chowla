module

public import OddTwin.Core.DoubleEmptyProjectedGroupedTest
public import CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Odd-characteristic generalization and unconditional Stepanov discharge of `DoubleEmptyProjectedGroupedTest`

This module achieves two goals without altering any existing signature in
`OddTwin.Core.DoubleEmptyProjectedGroupedTest`:

1. **Unconditional Stepanov discharge of `hLocal`**: In `SameDGroupedCube.grouped_completion_of_local_split_bound`,
   the local analytic hypothesis `hLocal` is only ever invoked on `cubePolynomial P M h a`, which is
   always a monic split squarefree polynomial `∏ y ∈ U, (X - C y)` of degree `2^(r+1)` over the
   residue field `AdjoinRoot P` of cardinality `q^(deg P)` and odd characteristic `p ≠ 2`.
   Applying `FiniteField.abs_sum_quadraticChar_prod_sub_le` from `CslibFrontier` discharges `hLocal`
   completely unconditionally with `η = 16 * 2^(r+1) / √(q^(deg P))`.
   We apply this to eliminate `hLocal` from both the promoted characteristic-3
   `DoubleEmptyProjectedGroupedTest.projectedLongTestMean` (including the 11-period selected-coverage
   corollary) and the arbitrary odd-prime-characteristic generalization.

2. **Arbitrary odd prime characteristic `[Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)`**:
   We generalize `RefinedPelletFiber`, `refinedCubeShift`, `cubicRowHit`, `projectedPeriodSupport`,
   `testGroupWeight`, `projectedLongTestMean`, greedy period allocation, and the grouped completion
   estimate from `p = 3` to every odd prime `p ≠ 2`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.CartierWronskian OddTwin.ConditionalSmoothingBox
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyRefinementProject
open OddTwin.DoubleEmptyProjectedSharedPellet OddTwin.MarkedRepairedCompletion
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.DoubleEmptyLongSieveMajorant
open OddTwin.DoubleEmptyProjectedSelectedCoverage OddTwin.DoubleEmptyProjectedPeriodPacking
open OddTwin.DoubleEmptyLiteralRoughDeweight OddTwin.DoubleEmptyShortProductSieve
open OddTwin.DoubleEmptySignedSelectedDeweight OddTwin.SignedFourierProjection
open OddTwin.SameDLocalCompletion OddTwin.FiniteSignedDifferencing
open OddTwin.MarkedTwoPeriodPellet OddTwin.MarkedGroupedPellet OddTwin.SameDGroupedCube
open OddTwin.DoubleEmptyProjectedGroupedTest
open OddTwin.IncompleteActivePrime (period_products_of_degree_packing)

namespace OddTwin.DoubleEmptyProjectedGroupedTestOddChar

noncomputable section

/-! ## Section 1: Unconditional Stepanov discharge of `hLocal` -/

section StepanovDischarge

variable {F : Type*} [Field F] [Fintype F]

private theorem residueCharLift_eq_quadraticChar {P : F[X]}
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [DecidableEq (AdjoinRoot P)]
    (hPm : P.Monic) (a : AdjoinRoot P) :
    residueCharLift hPm (Fact.out : Irreducible P) a = quadraticChar (AdjoinRoot P) a := by
  have hPi : Irreducible P := Fact.out
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [residueCharLift_mk hPm hPi u, residueQuadraticChar, dite_eq_left hPi]
  congr!

private theorem card_adjoinRoot_eq_pow {P : F[X]} [Fintype (AdjoinRoot P)] (hPm : P.Monic) :
    Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree := by
  rw [← Fintype.card_congr (residueEquiv hPm), card_V]

omit [Fintype F] in
private theorem ringChar_adjoinRoot_ne_two {p : ℕ} [CharP F p] (hp2 : p ≠ 2)
    {P : F[X]} [Fact (Irreducible P)] :
    ringChar (AdjoinRoot P) ≠ 2 := by
  let _ : CharP (AdjoinRoot P) p := charP_of_injective_algebraMap' F p
  rw [ringChar.eq (AdjoinRoot P) p]
  exact hp2

/-- Unconditional Stepanov character-sum bound for any injective split `cubePolynomial`
over the residue field `AdjoinRoot P` in any odd prime characteristic `p ≠ 2`. -/
theorem stepanov_cubePolynomial_bound {p r g : ℕ} [CharP F p] (hp2 : p ≠ 2)
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (M : Fin (r + 1) → F[X]) (h : PeriodTuple g M)
    (hinj : Function.Injective (cubeResidue P M h)) (a : AdjoinRoot P) :
    ‖𝔼 u : AdjoinRoot P,
        (residueCharLift hPm (Fact.out : Irreducible P)
          ((cubePolynomial P M h a).eval u) : ℂ)‖ ≤
      (16 * (2 ^ (r + 1) : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) := by
  classical
  let K := AdjoinRoot P
  let roots : Finset K := Finset.univ.image (fun S : Finset (Fin (r + 1)) => a - cubeResidue P M h S)
  have hInjRoot : Function.Injective (fun S : Finset (Fin (r + 1)) => a - cubeResidue P M h S) :=
    fun S₁ S₂ he => hinj (sub_right_inj.mp he)
  have hCardRoots : roots.card = 2 ^ (r + 1) := by
    rw [Finset.card_image_of_injective _ hInjRoot, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hRootsNe : roots.Nonempty := Finset.card_pos.mp (by rw [hCardRoots]; positivity)
  have hEval (u : K) : (cubePolynomial P M h a).eval u = ∏ y ∈ roots, (u - y) := by
    rw [cubePolynomial, eval_prod, Finset.prod_image (fun x _ y _ hxy => hInjRoot hxy)]
    refine Finset.prod_congr rfl fun S _ => ?_
    simp [eval_sub, eval_X, eval_C]
  have hChar : ringChar K ≠ 2 := ringChar_adjoinRoot_ne_two hp2
  have hStep := FiniteField.abs_sum_quadraticChar_prod_sub_le (F := K) hChar hRootsNe
  have hCardK : (Fintype.card K : ℝ) = (Fintype.card F : ℝ) ^ P.natDegree := by
    exact_mod_cast card_adjoinRoot_eq_pow hPm
  have hCardPos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hSqrtPos : (0 : ℝ) < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hCardPos
  have hSumEq :
      (∑ u : K, (residueCharLift hPm (Fact.out : Irreducible P)
          ((cubePolynomial P M h a).eval u) : ℂ)) =
        Complex.ofReal (∑ u : K, (quadraticChar K (∏ y ∈ roots, (u - y)) : ℝ)) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hEval u, residueCharLift_eq_quadraticChar hPm, Complex.ofReal_intCast]
  rw [Fintype.expect_eq_sum_div_card, hSumEq, norm_div, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast, ← hCardK]
  calc
    |∑ u : K, (quadraticChar K (∏ y ∈ roots, (u - y)) : ℝ)| / (Fintype.card K : ℝ)
        ≤ (16 * (roots.card : ℝ) * Real.sqrt (Fintype.card K : ℝ)) / (Fintype.card K : ℝ) :=
          div_le_div_of_nonneg_right hStep hCardPos.le
    _ = (16 * (2 ^ (r + 1) : ℝ)) / Real.sqrt (Fintype.card K : ℝ) := by
          rw [hCardRoots, Nat.cast_pow, Nat.cast_ofNat]
          have hsq : Real.sqrt (Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ) =
              (Fintype.card K : ℝ) := Real.mul_self_sqrt hCardPos.le
          rw [div_eq_div_iff hCardPos.ne' hSqrtPos.ne']
          linear_combination 16 * (2 : ℝ) ^ (r + 1) * hsq

/-- Completely unconditional grouped signed-differencing completion bound in arbitrary odd prime
characteristic `p ≠ 2`, discharging `hLocal` via `CslibFrontier`'s Stepanov quadratic character
sum bound. -/
theorem grouped_completion_unconditional_stepanov {p r g : ℕ}
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {P B : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hB : ¬ P ∣ B) (hPg : P.natDegree ≤ g)
    (A : F[X]) (M : Fin (r + 1) → F[X])
    (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ g)
    (w : ∀ j, PeriodicWeight (periodMul g (M j))) (ξ : AddChar (V F g) ℂ) :
    ‖𝔼 z : V F g, (∏ j, (w j).value z) *
      (ξ z * (residueQuadraticChar P (A + B * z.1 ^ p) : ℂ))‖ ^ (2 ^ (r + 1) : ℕ) ≤
      (16 * (2 ^ (r + 1) : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
      ((2 ^ (r + 1) * 2 ^ (r + 1) - 2 ^ (r + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ P.natDegree := by
  classical
  have hPi : Irreducible P := Fact.out
  let f (x : V F g) : ℂ := (residueQuadraticChar P (A + B * x.1 ^ p) : ℂ)
  let bad := badCubeTuples (g := g) P M
  have hf (x : V F g) : ‖f x‖ ≤ 1 := norm_residueChar_le_one _ _
  let η : ℝ := (16 * (2 ^ (r + 1) : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree)
  have hη : 0 ≤ η := by positivity
  obtain ⟨a, ha⟩ := iterated_localSymbol_cube_eval (g := g) hp2 hPm hPi hB A M
  have hgood (h : PeriodTuple g M) (hh : h ∉ bad) :
      ‖𝔼 x, iteratedDifference (fun j => periodMul g (M j) (h j)) f x‖ ≤ η := by
    let Q := cubePolynomial P M h a
    let b : ℂ := (residueQuadraticChar P B : ℂ) ^ (2 ^ (r + 1) : ℕ)
    let c (y : AdjoinRoot P) : ℂ := (residueCharLift hPm hPi (Q.eval y) : ℂ)
    have hP (x : V F g) : iteratedDifference (fun j => periodMul g (M j) (h j)) f x =
        b * c (residueProjection g P x) := by
      rw [show f = _ from rfl, ha]
      simp only [Int.cast_mul, Int.cast_pow, b, c, Q]
    have hmean :
        (𝔼 x, iteratedDifference (fun j => periodMul g (M j) (h j)) f x) =
          b * 𝔼 y : AdjoinRoot P, c y := by
      calc
        _ = 𝔼 x, b * c (residueProjection g P x) := expect_congr rfl fun x _ => hP x
        _ = _ := by
          rw [← mul_expect,
            expect_comp_surjective_addHom _ (residueProjection_surjective hPm hPg) c]
    have hb : ‖b‖ ≤ 1 := by
      unfold b
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_residueChar_le_one P B)
    have hc : ‖𝔼 y, c y‖ ≤ η :=
      stepanov_cubePolynomial_bound hp2 hPm M h ((not_mem_badCubeTuples_iff P M h).mp hh) a
    rw [hmean, norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (by simpa only [one_mul] using hc)
  apply (finite_iterated_signed_differencing_twisted_of_good
    (fun j => periodMul g (M j)) w f hf ξ bad hη hgood).trans
  exact add_le_add le_rfl (badCubeTuples_density_le hPm hPi M hM hg)

/-- Unconditional Stepanov discharge for the promoted characteristic-3 theorem
`DoubleEmptyProjectedGroupedTest.norm_projectedLongTestMean_grouped`, removing `hLocal`. -/
theorem norm_projectedLongTestMean_char3_unconditional [CharP F 3]
    {g : ℕ} {C : Chart F 3} {R : Refinement C} (L : RefinedPelletFiber C R g) {r y z : ℕ}
    {l : LongChoice F y} (hl : l ∈ longChoices C y z)
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] (hPm : P.Monic)
    (hP : ¬P ∣ L.rowP.slope) (hodd : Odd (L.rowP.exponent P)) (hQ : P ∉ L.rowQ.factors)
    (a : F[X] → Fin (r + 1)) (M : Fin (r + 1) → F[X])
    (hM : ∀ i, ¬P ∣ M i) (hg : ∀ i, (M i).natDegree + P.natDegree ≤ g)
    (hCover : ∀ Q ∈ projectedPeriodSupport L P l, Q ∣ M (a Q))
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) :
    let N : ℕ := 2 ^ (r + 1)
    ‖projectedLongTestMean L l ξ H‖ ^ N ≤ ‖projectAlong R.period H L.x‖ ^ N *
      ((16 * (N : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
        ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : DecidableEq F := ScaledPowerRow.instDecidableEq
  let _ : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial
  let n : ℕ := 2 ^ (r + 1)
  let W := testGroupWeight L P l a
  let w (i : Fin (r + 1)) := weightLift (g := g) (M i) (W i)
    (testGroupWeight_periodic L a M hQ hCover i) (testGroupWeight_norm L P l a i)
  let ξ' := ξ.compAddMonoidHom L.shift
  let G (t : V F g) := (∏ j, W j t.1) * (ξ' t * (residueQuadraticChar P (L.rowP.eval t.1) : ℂ))
  let A₀ := ξ L.x * projectAlong R.period H L.x *
    ((L.rowP.prefactor : ℂ) * (L.rowQ.prefactor : ℂ))
  have hPg : P.natDegree ≤ g := (Nat.le_add_left _ _).trans (hg 0)
  have hEst : ‖𝔼 t, G t‖ ^ n ≤
      (16 * (n : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
        ((n * n - n : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree := by
    have hStep := grouped_completion_unconditional_stepanov (p := 3) (by decide) hPm hP hPg
      L.rowP.anchor M hM hg w ξ'
    simpa only [n, Nat.cast_pow, Nat.cast_ofNat, G, w, weightLift,
      ScaledPowerRow.eval_eq_linearPower] using hStep
  have hA₀ : ‖A₀‖ ≤ ‖projectAlong R.period H L.x‖ := by
    rw [show A₀ = _ from rfl, norm_mul, norm_mul, ξ.norm_apply, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_mul_bound_one (prefactor_norm_le_one L.rowP) (prefactor_norm_le_one L.rowQ))
  have he : projectedLongTestMean L l ξ H = A₀ * (𝔼 t, G t) := by
    unfold projectedLongTestMean
    rw [mul_expect]
    apply expect_congr rfl
    intro t _
    have hu : IsUnit (Polynomial.C L.scale) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr L.scale_ne_zero)
    have hμ : UniqueFactorizationMonoid.moebius (L.rowQ.eval t.1) =
        UniqueFactorizationMonoid.moebius (C.Q (L.x + L.shift t)) := by
      rw [L.rowQ_eval]
      exact (associated_unit_mul_left _ _ hu).moebius_eq
    rw [long_endpointResidueTest_eq_hitMask,
      show projectAlong R.period H (L.x + L.shift t) = projectAlong R.period H L.x
        from projected_refinedCubeShift C R L.d L.width L.x t H]
    simp only [signedEndpointProduct, OddTwin.moebius, ← L.rowP_eval, ← hμ,
      L.rowP.moebius_eq_prefactor_mul_characterProd (by decide) t,
      L.rowQ.moebius_eq_prefactor_mul_characterProd (by decide) t,
      L.rowP.characterProd_erase_eq hodd, Int.cast_mul, AddChar.map_add_eq_mul,
      G, W, testGroupWeight_prod L P hl a t, A₀, ξ', AddChar.compAddMonoidHom_apply, cProd]
    ring
  change ‖projectedLongTestMean L l ξ H‖ ^ n ≤ _
  rw [he, norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA₀ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hEst (by positivity))

/-- End-to-end unconditional Stepanov bound on every selected refined fiber in characteristic 3,
combining `selectedAt_implies_eleven_coverage` (`r = 10`, `N = 2^11 = 2048`) with
`norm_projectedLongTestMean_char3_unconditional`. -/
theorem selectedAt_norm_projectedLongTestMean_char3_unconditional [CharP F 3]
    {g : ℕ} {C : Chart F 3} {R : Refinement C} (L : RefinedPelletFiber C R g)
    {B lo hi y z : ℕ} {l : LongChoice F y} (hl : l ∈ longChoices C y z)
    (hSel : SelectedAt L B lo hi)
    (hyLo : y < lo) (hyB : y ≤ B) (hR : R.modulus.natDegree ≤ y)
    (hs : 50 * C.s ≤ 11 * C.n) (hg : C.n ≤ 4 * g) (hB : 100 * B ≤ C.n) (hy : 1000 * y ≤ C.n)
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) :
    ∃ P : F[X], P ∈ DoubleEmptyUnsharedPrime.primeBand lo hi ∧
      ‖projectedLongTestMean L l ξ H‖ ^ (2 ^ 11 : ℕ) ≤
        ‖projectAlong R.period H L.x‖ ^ (2 ^ 11 : ℕ) *
          ((16 * ((2 ^ 11 : ℕ) : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
            (((2 ^ 11 * 2 ^ 11 - 2 ^ 11 : ℕ) : ℝ)) /
              (Fintype.card F : ℝ) ^ P.natDegree) := by
  classical
  obtain ⟨P, hPband, _, hexp, hQ, hSlope, _, a, M, hMfit, hCover⟩ :=
    selectedAt_implies_eleven_coverage L hl hSel hyLo hyB hR hs hg hB hy
  obtain ⟨hPm, hPi, _, _⟩ := DoubleEmptyUnsharedPrime.mem_primeBand_iff.mp hPband
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let _ : Module.Finite F (AdjoinRoot P) := hPm.finite_adjoinRoot
  let _ : Finite (AdjoinRoot P) := Finite.of_injective _ (AdjoinRoot.powerBasisAux' hPm).equivFun.injective
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  refine ⟨P, hPband, ?_⟩
  have hodd : Odd (L.rowP.exponent P) := by rw [hexp]; exact odd_one
  exact norm_projectedLongTestMean_char3_unconditional (r := 10) L hl hPm hSlope hodd hQ a M
    (fun i => (hMfit i).1) (fun i => (hMfit i).2) hCover ξ H

end StepanovDischarge

/-! ## Section 2: Generalization to arbitrary odd prime characteristic `[CharP F p]` -/

section OddCharGeneralization

variable {F : Type*} [Field F] {p g : ℕ}

/-- Degree check for the `p`-th power Cartier shift inside a finer refinement chart. -/
theorem powerCoordinate_mem (C : Chart F p) (R : Refinement C) (d : C.DBox)
    (hp : 0 < p) (hWidth : C.s + (p - 1) * R.modulus.natDegree + p * g ≤ R.free) (z : V F g) :
    C.D d * R.modulus ^ (p - 1) * z.1 ^ p ∈ V F R.free := by
  by_cases hz : z.1 = 0
  · rw [hz, zero_pow hp.ne', mul_zero]
    exact (V F R.free).zero_mem
  have hz' : z.1.natDegree < g := by
    have hh := Polynomial.mem_degreeLT.mp z.2
    rw [degree_eq_natDegree hz] at hh
    exact_mod_cast hh
  have hpz : p * z.1.natDegree < p * g := Nat.mul_lt_mul_of_pos_left hz' hp
  have hd : (C.D d * R.modulus ^ (p - 1) * z.1 ^ p).natDegree <
      C.s + (p - 1) * R.modulus.natDegree + p * g := by
    have h₁ : (C.D d * R.modulus ^ (p - 1) * z.1 ^ p).natDegree ≤
        (C.D d * R.modulus ^ (p - 1)).natDegree + (z.1 ^ p).natDegree :=
      Polynomial.natDegree_mul_le
    have h₂ : (C.D d * R.modulus ^ (p - 1)).natDegree ≤
        (C.D d).natDegree + (R.modulus ^ (p - 1)).natDegree :=
      Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_pow] at h₁ h₂
    rw [(C.D_monic_degree d).2] at h₂
    omega
  apply Polynomial.mem_degreeLT.mpr
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hd.trans_le hWidth)

/-- Additive `p`-th power Cartier variable in arbitrary prime characteristic `p`. -/
def powerCoordinate [Fact p.Prime] [CharP F p] (C : Chart F p) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s + (p - 1) * R.modulus.natDegree + p * g ≤ R.free) : V F g →+ V F R.free where
  toFun z := ⟨C.D d * R.modulus ^ (p - 1) * z.1 ^ p,
    powerCoordinate_mem C R d (Fact.out : p.Prime).pos hWidth z⟩
  map_zero' := by
    apply Subtype.ext
    simp [(Fact.out : p.Prime).ne_zero]
  map_add' z t := by
    apply Subtype.ext
    change C.D d * R.modulus ^ (p - 1) * (z.1 + t.1) ^ p =
      C.D d * R.modulus ^ (p - 1) * z.1 ^ p + C.D d * R.modulus ^ (p - 1) * t.1 ^ p
    rw [add_pow_char, mul_add]

/-- A `p`-th power Cartier line entirely inside the fixed finer monic class. -/
def refinedPowerShift [Fact p.Prime] [CharP F p] (C : Chart F p) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s + (p - 1) * R.modulus.natDegree + p * g ≤ R.free) : V F g →+ C.XBox :=
  R.period.comp (powerCoordinate C R d hWidth)

theorem P_refinedPowerShift [Fact p.Prime] [CharP F p] (C : Chart F p) (R : Refinement C)
    (d : C.DBox) (hWidth : C.s + (p - 1) * R.modulus.natDegree + p * g ≤ R.free)
    (x : C.XBox) (z : V F g) :
    C.P (x + refinedPowerShift C R d hWidth z) = C.P x + C.D d * (R.modulus * z.1) ^ p := by
  have hModPow : R.modulus * R.modulus ^ (p - 1) = R.modulus ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  change C.Pₐ.1 + C.I * (x.1 + R.W * (C.D d * R.modulus ^ (p - 1) * z.1 ^ p)) = _
  unfold Refinement.modulus Chart.P at *
  calc
    C.Pₐ.1 + C.I * (x.1 + R.W * (C.D d * (C.I * R.W) ^ (p - 1) * z.1 ^ p))
        = (C.Pₐ.1 + C.I * x.1) + C.D d * ((C.I * R.W) * (C.I * R.W) ^ (p - 1)) * z.1 ^ p := by
            ring
    _ = (C.Pₐ.1 + C.I * x.1) + C.D d * (C.I * R.W) ^ p * z.1 ^ p := by rw [hModPow]
    _ = (C.Pₐ.1 + C.I * x.1) + C.D d * (C.I * R.W * z.1) ^ p := by rw [mul_pow]; ring

theorem Q_refinedPowerShift [Fact p.Prime] [CharP F p] (C : Chart F p) (R : Refinement C)
    (d : C.DBox) (hWidth : C.s + (p - 1) * R.modulus.natDegree + p * g ≤ R.free)
    (x : C.XBox) (z : V F g) :
    C.Q (x + refinedPowerShift C R d hWidth z) = C.Q x - C.D d * (R.modulus * z.1) ^ p := by
  unfold Chart.Q
  rw [P_refinedPowerShift]
  ring

theorem projected_refinedPowerShift [Fintype F] [Fact p.Prime] [CharP F p]
    (C : Chart F p) (R : Refinement C) (d : C.DBox)
    (hWidth : C.s + (p - 1) * R.modulus.natDegree + p * g ≤ R.free)
    (x : C.XBox) (z : V F g) (H : C.XBox → ℂ) :
    projectAlong R.period H (x + refinedPowerShift C R d hWidth z) =
      projectAlong R.period H x :=
  projectAlong_period R.period H x (powerCoordinate C R d hWidth z)

/-- Refined Pellet fiber on a `p`-th power Cartier line in arbitrary odd prime characteristic `p`. -/
structure RefinedPelletFiberOdd (C : Chart F p) (R : Refinement C) (g : ℕ) where
  d : C.DBox
  x : C.XBox
  scale : F
  scale_ne_zero : scale ≠ 0
  width : C.s + (p - 1) * R.modulus.natDegree + p * g ≤ R.free
  Q_monic : Polynomial.C scale * C.Q x ∈ M F C.n
  resP : (C.D d).resultant (C.P x) ≠ 0
  resQ : (C.D d).resultant (Polynomial.C scale * C.Q x) ≠ 0
  WP : wronskian (C.D d) (C.P x) ≠ 0
  WQ : wronskian (C.D d) (Polynomial.C scale * C.Q x) ≠ 0

namespace RefinedPelletFiberOdd

variable [Fact p.Prime] [CharP F p] {C : Chart F p} {R : Refinement C}
  (L : RefinedPelletFiberOdd C R g)

def shift : V F g →+ C.XBox := refinedPowerShift C R L.d L.width

theorem shift_value (z : V F g) :
    L.shift z = R.period (powerCoordinate C R L.d L.width z) := rfl

omit [Fact p.Prime] [CharP F p] in
theorem n_pos (C : Chart F p) : 0 < C.n := by
  have hs := C.hs0
  have hbal := C.balance
  omega

def qRoot [Fintype F] : F :=
  Classical.choose (Finite.surjective_of_injective (frobenius_inj F p) (-L.scale))

theorem qRoot_pow [Fintype F] : L.qRoot ^ p = -L.scale :=
  Classical.choose_spec (Finite.surjective_of_injective (frobenius_inj F p) (-L.scale))

theorem P_increment_mem (z : V F g) :
    C.P (L.x + L.shift z) - C.P L.x ∈ V F (C.n - R.top) := by
  rw [L.shift_value, ← R.finerEquiv_value]
  exact (R.finerEquiv L.x (powerCoordinate C R L.d L.width z)).2.2

def rowP : ScaledPowerRow F p g where
  denominator := C.D L.d
  anchor := C.P L.x
  multiplier := R.modulus
  deg := C.n
  deg_pos := n_pos C
  denominator_monic := (C.D_monic_degree L.d).1
  resultant_ne_zero := L.resP
  wronskian_ne_zero := L.WP
  in_monic_box z := by
    rw [← P_refinedPowerShift C R L.d L.width L.x z]
    exact (C.conditionedP (L.x + L.shift z)).1.2

def rowQ [Fintype F] : ScaledPowerRow F p g where
  denominator := C.D L.d
  anchor := Polynomial.C L.scale * C.Q L.x
  multiplier := Polynomial.C L.qRoot * R.modulus
  deg := C.n
  deg_pos := n_pos C
  denominator_monic := (C.D_monic_degree L.d).1
  resultant_ne_zero := L.resQ
  wronskian_ne_zero := L.WQ
  in_monic_box z := by
    have hInc := (V F (C.n - R.top)).smul_mem (-L.scale) (L.P_increment_mem z)
    have hMono := mem_monic_add_box (Nat.sub_le C.n R.top)
      (⟨Polynomial.C L.scale * C.Q L.x, L.Q_monic⟩ : M F C.n) hInc
    have he : C.D L.d * ((Polynomial.C L.qRoot * R.modulus) * z.1) ^ p =
        (-L.scale) • (C.P (L.x + L.shift z) - C.P L.x) := by
      change _ = (-L.scale) • (C.P (L.x + refinedPowerShift C R L.d L.width z) - C.P L.x)
      rw [P_refinedPowerShift, add_sub_cancel_left, Polynomial.smul_eq_C_mul]
      simp only [mul_pow, ← map_pow, L.qRoot_pow, map_neg]
      ring
    rw [he]
    exact hMono

theorem rowP_eval (z : V F g) : L.rowP.eval z.1 = C.P (L.x + L.shift z) :=
  (P_refinedPowerShift C R L.d L.width L.x z).symm

theorem rowQ_eval [Fintype F] (z : V F g) :
    L.rowQ.eval z.1 = Polynomial.C L.scale * C.Q (L.x + L.shift z) := by
  change Polynomial.C L.scale * C.Q L.x +
      C.D L.d * ((Polynomial.C L.qRoot * R.modulus) * z.1) ^ p = _
  change _ = Polynomial.C L.scale * C.Q (L.x + refinedPowerShift C R L.d L.width z)
  rw [Q_refinedPowerShift]
  simp only [mul_pow, ← map_pow, L.qRoot_pow, map_neg]
  ring

end RefinedPelletFiberOdd

variable [Fact p.Prime] [CharP F p]

theorem power_eval_difference_dvd (L : ScaledPowerRow F p g) {Q M : F[X]} (h : Q ∣ M)
    (x t : F[X]) : Q ∣ L.eval (x + M * t) - L.eval x := by
  have he : L.eval (x + M * t) - L.eval x = L.slope * (M * t) ^ p := by
    simp only [ScaledPowerRow.eval_eq_linearPower, add_pow_char]
    ring
  rw [he]
  exact dvd_mul_of_dvd_right ((h.trans (dvd_mul_right _ _)).trans
    (dvd_pow_self _ (Fact.out : p.Prime).ne_zero)) _

/-- Local roughness hit indicator on two affine `p`-th power rows. -/
def powerRowHit (L₁ L₂ : ScaledPowerRow F p g) (Q t : F[X]) : ℂ :=
  if Q ∣ L₁.eval t * L₂.eval t then 1 else 0

theorem powerRowHit_periodic (L₁ L₂ : ScaledPowerRow F p g) {Q M : F[X]} (h : Q ∣ M) :
    PolyPeriodic M (powerRowHit L₁ L₂ Q) := by
  intro x t
  unfold powerRowHit
  apply if_congr _ rfl rfl
  apply dvd_iff_dvd_of_dvd_sub
  rw [show L₁.eval (x + M * t) * L₂.eval (x + M * t) - L₁.eval x * L₂.eval x =
      (L₁.eval (x + M * t) - L₁.eval x) * L₂.eval (x + M * t) +
        L₁.eval x * (L₂.eval (x + M * t) - L₂.eval x) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (power_eval_difference_dvd L₁ h x t) _)
    (dvd_mul_of_dvd_right (power_eval_difference_dvd L₂ h x t) _)

omit [Fact p.Prime] [CharP F p] in
theorem powerRowHit_norm_le_one (L₁ L₂ : ScaledPowerRow F p g) (Q : F[X]) :
    normBoundOne (powerRowHit L₁ L₂ Q) := by
  intro t
  unfold powerRowHit
  split <;> simp

variable [Fintype F] {C : Chart F p} {R : Refinement C}

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

/-- Full nonactive period support for an odd-characteristic refined fiber and one dyadic test. -/
def projectedPeriodSupportOdd (L : RefinedPelletFiberOdd C R g) (P : F[X]) {y : ℕ}
    (l : LongChoice F y) : Finset F[X] :=
  ((L.rowP.factors ∪ L.rowQ.factors).erase P) ∪ longModulusFactors l

theorem projectedPeriodSupportOdd_prime (L : RefinedPelletFiberOdd C R g) {P : F[X]} {y z : ℕ}
    {l : LongChoice F y} (hl : l ∈ longChoices C y z) (hPy : y < P.natDegree)
    {Q : F[X]} (hQ : Q ∈ projectedPeriodSupportOdd L P l) :
    Q.Monic ∧ Irreducible Q ∧ Q ≠ P := by
  rcases mem_union.mp hQ with hW | hL
  · obtain ⟨hne, hW⟩ := mem_erase.mp hW
    rcases mem_union.mp hW with h | h
    · exact ⟨(row_factor_prime L.rowP h).1, (row_factor_prime L.rowP h).2.1, hne⟩
    · exact ⟨(row_factor_prime L.rowQ h).1, (row_factor_prime L.rowQ h).2.1, hne⟩
  · have hh := (longChoice_support C y z hl).1 Q hL
    exact ⟨hh.1, hh.2.1, fun he => not_lt_of_ge (he ▸ longChoice_prime_degree_le C hl hL) hPy⟩

theorem projectedPeriodSupportOdd_degree_le (L : RefinedPelletFiberOdd C R g) (P : F[X]) {y z : ℕ}
    {l : LongChoice F y} (hl : l ∈ longChoices C y z) :
    (∑ Q ∈ projectedPeriodSupportOdd L P l, Q.natDegree) ≤ 2 * (C.n + C.s) + 46 * y := by
  have hL := (longChoice_support C y z hl).2
  rw [natDegree_prod_of_monic _ _ (fun Q hQ => ((longChoice_support C y z hl).1 Q hQ).1)] at hL
  have hW₁ : L.rowP.W.natDegree ≤ C.n + C.s := by
    have h := natDegree_wronskian_le_add (C.D L.d) (C.P L.x)
    have hP : (C.P L.x).natDegree = C.n := (C.conditionedP L.x).1.2.2
    rw [(C.D_monic_degree L.d).2, hP, add_comm] at h
    exact h
  have hW₂ : L.rowQ.W.natDegree ≤ C.n + C.s := by
    have h := natDegree_wronskian_le_add (C.D L.d) (Polynomial.C L.scale * C.Q L.x)
    rw [(C.D_monic_degree L.d).2, L.Q_monic.2, add_comm] at h
    exact h
  have hA := row_support_degree_le L.rowP
  have hB := row_support_degree_le L.rowQ
  have hUnionLe : ∀ S T : Finset F[X],
      (∑ Q ∈ S ∪ T, Q.natDegree) ≤ (∑ Q ∈ S, Q.natDegree) + (∑ Q ∈ T, Q.natDegree) := by
    intro S T
    have := sum_union_inter (s₁ := S) (s₂ := T) (f := fun Q : F[X] => Q.natDegree)
    omega
  have hAB : (∑ Q ∈ (L.rowP.factors ∪ L.rowQ.factors).erase P, Q.natDegree) ≤
      (∑ Q ∈ L.rowP.factors, Q.natDegree) + (∑ Q ∈ L.rowQ.factors, Q.natDegree) :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (hUnionLe _ _)
  have hU := hUnionLe ((L.rowP.factors ∪ L.rowQ.factors).erase P) (longModulusFactors l)
  unfold projectedPeriodSupportOdd
  omega

/-- Greedy period allocation for arbitrary prime characteristic `p`. -/
theorem exists_projected_period_allocation_odd (L : RefinedPelletFiberOdd C R g)
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {B y z r : ℕ}
    {l : LongChoice F y} (hl : l ∈ longChoices C y z) (hPy : y < P.natDegree) (hyB : y ≤ B)
    (hsP : nonzeroSmooth B L.rowP.W) (hsQ : nonzeroSmooth B L.rowQ.W)
    (hr : 0 < r) (hfit : B + P.natDegree ≤ g)
    (hTot : 2 * (C.n + C.s) + 46 * y ≤ r * (g - P.natDegree - B + 1)) :
    ∃ a : F[X] → Fin r, ∃ M : Fin r → F[X],
      (∀ i, ¬P ∣ M i ∧ (M i).natDegree + P.natDegree ≤ g) ∧
      ∀ Q ∈ projectedPeriodSupportOdd L P l, Q ∣ M (a Q) := by
  let S := projectedPeriodSupportOdd L P l
  have hs (Q : F[X]) (hQ : Q ∈ S) := projectedPeriodSupportOdd_prime L hl hPy hQ
  have hsize (Q : F[X]) (hQ : Q ∈ S) : 0 < Q.natDegree ∧ Q.natDegree ≤ B := by
    refine ⟨(hs Q hQ).2.1.natDegree_pos, ?_⟩
    rcases mem_union.mp hQ with h | h
    · rcases mem_union.mp (mem_erase.mp h).2 with h | h
      · obtain ⟨hm, hi, hd⟩ := row_factor_prime L.rowP h
        exact hsP.2 Q hm hi hd
      · obtain ⟨hm, hi, hd⟩ := row_factor_prime L.rowQ h
        exact hsQ.2 Q hm hi hd
    · exact (longChoice_prime_degree_le C hl h).trans hyB
  have hdeg := (projectedPeriodSupportOdd_degree_le L P hl).trans hTot
  obtain ⟨a, ha⟩ := exists_degree_packing S natDegree hr (show B ≤ g - P.natDegree by omega)
    hsize hdeg
  obtain ⟨M, hM, hCover⟩ := period_products_of_degree_packing hPm hPi S hs a
    (show P.natDegree ≤ g by omega) ha
  exact ⟨a, M, fun i => ⟨(hM i).1, by have := (hM i).2; omega⟩, hCover⟩

theorem physicalHitOdd_eq_prod (L : RefinedPelletFiberOdd C R g) {y z : ℕ}
    {l : LongChoice F y} (hl : l ∈ longChoices C y z) (t : V F g) :
    (↑(hitMask C (longModulusFactors l) (L.x + L.shift t)) : ℂ) =
      ∏ Q ∈ longModulusFactors l, powerRowHit L.rowP L.rowQ Q t.1 := by
  rw [hitMask_eq_prod, Complex.ofReal_prod]
  apply prod_congr rfl
  intro Q hQ
  have hPi := ((longChoice_support C y z hl).1 Q hQ).2.1
  have hh : Q ∣ L.rowP.eval t.1 * L.rowQ.eval t.1 ↔
      Q ∣ C.P (L.x + L.shift t) * C.Q (L.x + L.shift t) := by
    rw [L.rowP_eval, L.rowQ_eval]
    rw [show C.P (L.x + L.shift t) * (Polynomial.C L.scale * C.Q (L.x + L.shift t)) =
      Polynomial.C L.scale * (C.P (L.x + L.shift t) * C.Q (L.x + L.shift t)) by ring]
    exact prime_dvd_C_mul_iff L.scale_ne_zero hPi
  simp only [hitMask, mem_singleton, forall_eq, powerRowHit, hh]
  split <;> simp

/-- Grouped nonactive weight for an odd-characteristic refined fiber. -/
def testGroupWeightOdd {ι : Type*} [DecidableEq ι] (L : RefinedPelletFiberOdd C R g)
    (P : F[X]) {y : ℕ} (l : LongChoice F y) (a : F[X] → ι) (i : ι) (t : F[X]) : ℂ :=
  cProd L.rowP ((L.rowP.factors.erase P).filter (fun Q => a Q = i)) t *
    (cProd L.rowQ (L.rowQ.factors.filter (fun Q => a Q = i)) t *
      ∏ Q ∈ (longModulusFactors l).filter (fun Q => a Q = i), powerRowHit L.rowP L.rowQ Q t)

theorem testGroupWeightOdd_periodic {ι : Type*} [DecidableEq ι] (L : RefinedPelletFiberOdd C R g)
    {P : F[X]} {y : ℕ} {l : LongChoice F y} (a : F[X] → ι) (M : ι → F[X])
    (hQ : P ∉ L.rowQ.factors) (h : ∀ Q ∈ projectedPeriodSupportOdd L P l, Q ∣ M (a Q)) (i : ι) :
    PolyPeriodic (M i) (testGroupWeightOdd L P l a i) := by
  intro x t
  unfold testGroupWeightOdd
  have h₁ (Q : F[X]) (hQ : Q ∈ (L.rowP.factors.erase P).filter (fun Q => a Q = i)) : Q ∣ M i := by
    obtain ⟨hq, he⟩ := mem_filter.mp hQ
    obtain ⟨hne, hm⟩ := mem_erase.mp hq
    rw [← he]
    exact h Q (mem_union_left _ (mem_erase.mpr ⟨hne, mem_union_left _ hm⟩))
  have h₂ (Q : F[X]) (hMem : Q ∈ L.rowQ.factors.filter (fun Q => a Q = i)) : Q ∣ M i := by
    obtain ⟨hm, he⟩ := mem_filter.mp hMem
    have hne : Q ≠ P := fun he => hQ (he ▸ hm)
    rw [← he]
    exact h Q (mem_union_left _ (mem_erase.mpr ⟨hne, mem_union_right _ hm⟩))
  have h₃ (Q : F[X]) (hQ : Q ∈ (longModulusFactors l).filter (fun Q => a Q = i)) : Q ∣ M i := by
    obtain ⟨hq, he⟩ := mem_filter.mp hQ
    rw [← he]
    exact h Q (mem_union_right _ hq)
  rw [cProd_periodic _ _ _ h₁ x t, cProd_periodic _ _ _ h₂ x t]
  congr 1
  congr 1
  exact prod_congr rfl (fun Q hQ => powerRowHit_periodic L.rowP L.rowQ (h₃ Q hQ) x t)

theorem testGroupWeightOdd_norm {ι : Type*} [DecidableEq ι] (L : RefinedPelletFiberOdd C R g)
    (P : F[X]) {y : ℕ} (l : LongChoice F y) (a : F[X] → ι) (i : ι) :
    normBoundOne (testGroupWeightOdd L P l a i) := by
  intro t
  unfold testGroupWeightOdd
  apply norm_mul_bound_one (cProd_norm_le_one _ _ _)
    (norm_mul_bound_one (cProd_norm_le_one _ _ _) ?_)
  rw [norm_prod]
  exact prod_le_one₀ (fun Q _ => norm_nonneg _)
    (fun Q _ => powerRowHit_norm_le_one L.rowP L.rowQ Q t)

theorem testGroupWeightOdd_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : RefinedPelletFiberOdd C R g) (P : F[X]) {y z : ℕ} {l : LongChoice F y}
    (hl : l ∈ longChoices C y z) (a : F[X] → ι) (t : V F g) :
    (∏ i, testGroupWeightOdd L P l a i t.1) = cProd L.rowP (L.rowP.factors.erase P) t.1 *
      (cProd L.rowQ L.rowQ.factors t.1 *
        (↑(hitMask C (longModulusFactors l) (L.x + L.shift t)) : ℂ)) := by
  simp only [testGroupWeightOdd, prod_mul_distrib, cProd_partition]
  rw [prod_fiberwise, ← physicalHitOdd_eq_prod L hl t]

/-- Signed mean of one literal dyadic test along an odd-characteristic refined fiber. -/
def projectedLongTestMeanOdd (L : RefinedPelletFiberOdd C R g) {y : ℕ} (l : LongChoice F y)
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) : ℂ :=
  𝔼 t : V F g, (↑(endpointResidueTest C (longModulusFactors l) (longResidueTest l)
      (L.x + L.shift t)) : ℂ) *
    (signedEndpointProduct C ξ (L.x + L.shift t) * projectAlong R.period H (L.x + L.shift t))

private theorem projectedLongTestMeanOdd_factor (hp2 : p ≠ 2)
    (L : RefinedPelletFiberOdd C R g) {r y z : ℕ} {l : LongChoice F y}
    (hl : l ∈ longChoices C y z) {P : F[X]} (hodd : Odd (L.rowP.exponent P))
    (a : F[X] → Fin (r + 1)) (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) :
    projectedLongTestMeanOdd L l ξ H =
      (ξ L.x * projectAlong R.period H L.x *
        ((L.rowP.prefactor : ℂ) * (L.rowQ.prefactor : ℂ))) *
      (𝔼 t : V F g, (∏ j, testGroupWeightOdd L P l a j t.1) *
        (ξ.compAddMonoidHom L.shift t * (residueQuadraticChar P (L.rowP.eval t.1) : ℂ))) := by
  unfold projectedLongTestMeanOdd
  rw [mul_expect]
  apply expect_congr rfl
  intro t _
  have hu : IsUnit (Polynomial.C L.scale) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr L.scale_ne_zero)
  have hμ : UniqueFactorizationMonoid.moebius (L.rowQ.eval t.1) =
      UniqueFactorizationMonoid.moebius (C.Q (L.x + L.shift t)) := by
    rw [L.rowQ_eval]
    exact (associated_unit_mul_left _ _ hu).moebius_eq
  rw [long_endpointResidueTest_eq_hitMask,
    show projectAlong R.period H (L.x + L.shift t) = projectAlong R.period H L.x
      from projected_refinedPowerShift C R L.d L.width L.x t H]
  simp only [signedEndpointProduct, OddTwin.moebius, ← L.rowP_eval, ← hμ,
    L.rowP.moebius_eq_prefactor_mul_characterProd hp2 t,
    L.rowQ.moebius_eq_prefactor_mul_characterProd hp2 t,
    L.rowP.characterProd_erase_eq hodd, Int.cast_mul, AddChar.map_add_eq_mul,
    testGroupWeightOdd_prod L P hl a t, AddChar.compAddMonoidHom_apply, cProd]
  ring

/-- Conditional odd-characteristic generalization of
`DoubleEmptyProjectedGroupedTest.norm_projectedLongTestMean_grouped`, valid for every
odd prime characteristic `[Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)` and any supplied local
character-sum bound `η`. -/
theorem norm_projectedLongTestMeanOdd_grouped (hp2 : p ≠ 2)
    (L : RefinedPelletFiberOdd C R g) {r y z : ℕ} {l : LongChoice F y}
    (hl : l ∈ longChoices C y z)
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] (hPm : P.Monic)
    (hP : ¬P ∣ L.rowP.slope) (hodd : Odd (L.rowP.exponent P)) (hQ : P ∉ L.rowQ.factors)
    (a : F[X] → Fin (r + 1)) (M : Fin (r + 1) → F[X])
    (hM : ∀ i, ¬P ∣ M i) (hg : ∀ i, (M i).natDegree + P.natDegree ≤ g)
    (hCover : ∀ Q ∈ projectedPeriodSupportOdd L P l, Q ∣ M (a Q))
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2 ^ (r + 1) →
      ‖𝔼 u : AdjoinRoot P,
        (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval u) : ℂ)‖ ≤ η) :
    let N := 2 ^ (r + 1)
    ‖projectedLongTestMeanOdd L l ξ H‖ ^ N ≤ ‖projectAlong R.period H L.x‖ ^ N *
      (η + ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree) := by
  let n : ℕ := 2 ^ (r + 1)
  let W := testGroupWeightOdd L P l a
  let w (i : Fin (r + 1)) := weightLift (g := g) (M i) (W i)
    (testGroupWeightOdd_periodic L a M hQ hCover i) (testGroupWeightOdd_norm L P l a i)
  let ξ' := ξ.compAddMonoidHom L.shift
  let G (t : V F g) := (∏ j, W j t.1) * (ξ' t * (residueQuadraticChar P (L.rowP.eval t.1) : ℂ))
  let A₀ := ξ L.x * projectAlong R.period H L.x *
    ((L.rowP.prefactor : ℂ) * (L.rowQ.prefactor : ℂ))
  have hPg : P.natDegree ≤ g := (Nat.le_add_left _ _).trans (hg 0)
  have hEst : ‖𝔼 t, G t‖ ^ n ≤
      η + ((n * n - n : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree := by
    simpa only [n, G, w, weightLift, ScaledPowerRow.eval_eq_linearPower] using
      grouped_completion_of_local_split_bound (p := p) hp2 hPm hP hPg
        L.rowP.anchor M hM hg w ξ' hη hLocal
  have hA₀ : ‖A₀‖ ≤ ‖projectAlong R.period H L.x‖ := by
    rw [show A₀ = _ from rfl, norm_mul, norm_mul, ξ.norm_apply, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_mul_bound_one (prefactor_norm_le_one L.rowP) (prefactor_norm_le_one L.rowQ))
  have he : projectedLongTestMeanOdd L l ξ H = A₀ * (𝔼 t, G t) :=
    projectedLongTestMeanOdd_factor hp2 L hl hodd a ξ H
  change ‖projectedLongTestMeanOdd L l ξ H‖ ^ n ≤ _
  rw [he, norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA₀ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hEst (by positivity))

/-- Unconditional odd-characteristic grouped completion theorem: valid for every odd prime
characteristic `[Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)` with ZERO `hLocal` hypothesis,
discharging the split-symbol estimate directly via `CslibFrontier`'s Stepanov bound. -/
theorem norm_projectedLongTestMeanOdd_unconditional (hp2 : p ≠ 2)
    (L : RefinedPelletFiberOdd C R g) {r y z : ℕ} {l : LongChoice F y}
    (hl : l ∈ longChoices C y z)
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] (hPm : P.Monic)
    (hP : ¬P ∣ L.rowP.slope) (hodd : Odd (L.rowP.exponent P)) (hQ : P ∉ L.rowQ.factors)
    (a : F[X] → Fin (r + 1)) (M : Fin (r + 1) → F[X])
    (hM : ∀ i, ¬P ∣ M i) (hg : ∀ i, (M i).natDegree + P.natDegree ≤ g)
    (hCover : ∀ Q ∈ projectedPeriodSupportOdd L P l, Q ∣ M (a Q))
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) :
    let N : ℕ := 2 ^ (r + 1)
    ‖projectedLongTestMeanOdd L l ξ H‖ ^ N ≤ ‖projectAlong R.period H L.x‖ ^ N *
      ((16 * (N : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
        ((N * N - N : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree) := by
  let n : ℕ := 2 ^ (r + 1)
  let W := testGroupWeightOdd L P l a
  let w (i : Fin (r + 1)) := weightLift (g := g) (M i) (W i)
    (testGroupWeightOdd_periodic L a M hQ hCover i) (testGroupWeightOdd_norm L P l a i)
  let ξ' := ξ.compAddMonoidHom L.shift
  let G (t : V F g) := (∏ j, W j t.1) * (ξ' t * (residueQuadraticChar P (L.rowP.eval t.1) : ℂ))
  let A₀ := ξ L.x * projectAlong R.period H L.x *
    ((L.rowP.prefactor : ℂ) * (L.rowQ.prefactor : ℂ))
  have hPg : P.natDegree ≤ g := (Nat.le_add_left _ _).trans (hg 0)
  have hEst : ‖𝔼 t, G t‖ ^ n ≤
      (16 * (n : ℝ)) / Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) +
        ((n * n - n : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree := by
    have hStep := grouped_completion_unconditional_stepanov (p := p) hp2 hPm hP hPg
      L.rowP.anchor M hM hg w ξ'
    simpa only [n, Nat.cast_pow, Nat.cast_ofNat, G, w, weightLift,
      ScaledPowerRow.eval_eq_linearPower] using hStep
  have hA₀ : ‖A₀‖ ≤ ‖projectAlong R.period H L.x‖ := by
    rw [show A₀ = _ from rfl, norm_mul, norm_mul, ξ.norm_apply, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_mul_bound_one (prefactor_norm_le_one L.rowP) (prefactor_norm_le_one L.rowQ))
  have he : projectedLongTestMeanOdd L l ξ H = A₀ * (𝔼 t, G t) :=
    projectedLongTestMeanOdd_factor hp2 L hl hodd a ξ H
  change ‖projectedLongTestMeanOdd L l ξ H‖ ^ n ≤ _
  rw [he, norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA₀ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hEst (by positivity))

end OddCharGeneralization

end
end OddTwin.DoubleEmptyProjectedGroupedTestOddChar
