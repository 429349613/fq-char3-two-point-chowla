module

public import OddTwin.Core.DoubleEmptyProjectedSelectedCoverage
public import OddTwin.Core.MarkedGroupedPellet

import Mathlib.Tactic

/-! One literal term of the dyadic roughness expansion on a refined
Cartier line, with both Pellet products and its rough test grouped by
the same genuine short periods. The only analytic hypothesis in the
final bound is the displayed complete split-symbol estimate. -/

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

namespace OddTwin.DoubleEmptyProjectedGroupedTest

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [CharP F 3] {g : ℕ}

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

omit [CharP F 3] [Fintype F] in
/-- The API for one actual short dyadic term uses remainders, but its
value is exactly the original factor test on both endpoints. -/
theorem long_endpointResidueTest_eq_hitMask {p y : ℕ} (C : Chart F p)
    (l : LongChoice F y) (x : C.XBox) :
    endpointResidueTest C (longModulusFactors l) (longResidueTest l) x=
      hitMask C (longModulusFactors l) x := by
  let M := ∏ Q ∈ longModulusFactors l, Q
  have h (Q : F[X]) (hQ : Q∈longModulusFactors l) :
      Q∣(C.P x%ₘM)*(C.Q x%ₘM) ↔ Q∣C.P x*C.Q x := by
    have hM : Q∣M := dvd_prod_of_mem id hQ
    apply dvd_iff_dvd_of_dvd_sub
    have hP : Q∣C.P x%ₘM-C.P x := hM.trans (dvd_modByMonic_sub _ _)
    have hQ' : Q∣C.Q x%ₘM-C.Q x := hM.trans (dvd_modByMonic_sub _ _)
    rw [show (C.P x%ₘM)*(C.Q x%ₘM)-C.P x*C.Q x =
      (C.P x%ₘM-C.P x)*(C.Q x%ₘM)+C.P x*(C.Q x%ₘM-C.Q x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right hQ' _)
  unfold endpointResidueTest longResidueTest hitMask
  apply if_congr _ rfl rfl
  exact ⟨fun H Q hQ => (h Q hQ).mp (H Q hQ),fun H Q hQ => (h Q hQ).mpr (H Q hQ)⟩

omit [Fintype F] in
theorem cubic_eval_difference_dvd (L : ScaledPowerRow F 3 g) {Q M : F[X]} (h : Q∣M)
    (x t : F[X]) : Q∣L.eval (x+M*t)-L.eval x := by
  have he : L.eval (x+M*t)-L.eval x=L.slope*(M*t)^3 := by
    simp only [ScaledPowerRow.eval_eq_linearPower,add_pow_char]
    ring
  rw [he]
  exact dvd_mul_of_dvd_right ((h.trans (dvd_mul_right _ _)).trans
    (dvd_pow_self _ (by decide : (3 : ℕ)≠0))) _

/-- One local roughness hit on the actual two affine endpoints. -/
def cubicRowHit (L₁ L₂ : ScaledPowerRow F 3 g) (Q t : F[X]) : ℂ :=
  if Q∣L₁.eval t*L₂.eval t then 1 else 0

omit [Fintype F] in
theorem cubicRowHit_periodic (L₁ L₂ : ScaledPowerRow F 3 g) {Q M : F[X]} (h : Q∣M) :
    PolyPeriodic M (cubicRowHit L₁ L₂ Q) := by
  intro x t
  unfold cubicRowHit
  apply if_congr _ rfl rfl
  apply dvd_iff_dvd_of_dvd_sub
  rw [show L₁.eval (x+M*t)*L₂.eval (x+M*t)-L₁.eval x*L₂.eval x =
      (L₁.eval (x+M*t)-L₁.eval x)*L₂.eval (x+M*t)+
        L₁.eval x*(L₂.eval (x+M*t)-L₂.eval x) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (cubic_eval_difference_dvd L₁ h x t) _)
    (dvd_mul_of_dvd_right (cubic_eval_difference_dvd L₂ h x t) _)

omit [Fintype F] [CharP F 3] in
theorem cubicRowHit_norm_le_one (L₁ L₂ : ScaledPowerRow F 3 g) (Q : F[X]) :
    normBoundOne (cubicRowHit L₁ L₂ Q) := by
  intro t
  unfold cubicRowHit
  split <;> simp

variable {C : Chart F 3} {R : Refinement C}

theorem physicalHit_eq_prod (L : RefinedPelletFiber C R g) {y z : ℕ}
    {l : LongChoice F y} (hl : l∈longChoices C y z) (t : V F g) :
    (↑(hitMask C (longModulusFactors l) (L.x+L.shift t)) : ℂ)=
      ∏ Q ∈ longModulusFactors l, cubicRowHit L.rowP L.rowQ Q t.1 := by
  rw [hitMask_eq_prod,Complex.ofReal_prod]
  apply prod_congr rfl
  intro Q hQ
  have hPi := ((longChoice_support C y z hl).1 Q hQ).2.1
  have hh : Q∣L.rowP.eval t.1*L.rowQ.eval t.1 ↔ Q∣C.P (L.x+L.shift t)*C.Q (L.x+L.shift t) := by
    rw [L.rowP_eval,L.rowQ_eval]
    rw [show C.P (L.x+L.shift t)*(Polynomial.C L.scale*C.Q (L.x+L.shift t)) =
      Polynomial.C L.scale*(C.P (L.x+L.shift t)*C.Q (L.x+L.shift t)) by ring]
    exact prime_dvd_C_mul_iff L.scale_ne_zero hPi
  simp only [hitMask,mem_singleton,forall_eq,cubicRowHit,hh]
  split <;> simp

/-- Group all nonactive local factors using one prime assignment.
Repeated factors are kept with their exact Pellet exponents. -/
def testGroupWeight {ι : Type*} [DecidableEq ι] (L : RefinedPelletFiber C R g)
    (P : F[X]) {y : ℕ} (l : LongChoice F y) (a : F[X] → ι) (i : ι) (t : F[X]) : ℂ :=
  cProd L.rowP ((L.rowP.factors.erase P).filter (fun Q => a Q=i)) t *
    (cProd L.rowQ (L.rowQ.factors.filter (fun Q => a Q=i)) t *
      ∏ Q ∈ (longModulusFactors l).filter (fun Q => a Q=i), cubicRowHit L.rowP L.rowQ Q t)

theorem testGroupWeight_periodic {ι : Type*} [DecidableEq ι] (L : RefinedPelletFiber C R g)
    {P : F[X]} {y : ℕ} {l : LongChoice F y} (a : F[X] → ι) (M : ι → F[X])
    (hQ : P∉L.rowQ.factors) (h : ∀ Q∈projectedPeriodSupport L P l, Q∣M (a Q)) (i : ι) :
    PolyPeriodic (M i) (testGroupWeight L P l a i) := by
  intro x t
  unfold testGroupWeight
  have h₁ (Q : F[X]) (hQ : Q ∈ (L.rowP.factors.erase P).filter (fun Q => a Q=i)) : Q∣M i := by
    obtain ⟨hq,he⟩ := mem_filter.mp hQ
    obtain ⟨hne,hm⟩ := mem_erase.mp hq
    rw [← he]
    exact h Q (mem_union_left _ (mem_erase.mpr ⟨hne,mem_union_left _ hm⟩))
  have h₂ (Q : F[X]) (hMem : Q ∈ L.rowQ.factors.filter (fun Q => a Q=i)) : Q∣M i := by
    obtain ⟨hm,he⟩ := mem_filter.mp hMem
    have hne : Q≠P := fun he => hQ (he ▸ hm)
    rw [← he]
    exact h Q (mem_union_left _ (mem_erase.mpr ⟨hne,mem_union_right _ hm⟩))
  have h₃ (Q : F[X]) (hQ : Q ∈ (longModulusFactors l).filter (fun Q => a Q=i)) : Q∣M i := by
    obtain ⟨hq,he⟩ := mem_filter.mp hQ
    rw [← he]
    exact h Q (mem_union_right _ hq)
  rw [cProd_periodic _ _ _ h₁ x t,cProd_periodic _ _ _ h₂ x t]
  congr 1
  congr 1
  exact prod_congr rfl (fun Q hQ => cubicRowHit_periodic L.rowP L.rowQ (h₃ Q hQ) x t)

theorem testGroupWeight_norm {ι : Type*} [DecidableEq ι] (L : RefinedPelletFiber C R g)
    (P : F[X]) {y : ℕ} (l : LongChoice F y) (a : F[X] → ι) (i : ι) :
    normBoundOne (testGroupWeight L P l a i) := by
  intro t
  unfold testGroupWeight
  apply norm_mul_bound_one (cProd_norm_le_one _ _ _) (norm_mul_bound_one (cProd_norm_le_one _ _ _) ?_)
  rw [norm_prod]
  exact prod_le_one₀ (fun Q _ => norm_nonneg _) (fun Q _ => cubicRowHit_norm_le_one L.rowP L.rowQ Q t)

theorem testGroupWeight_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (L : RefinedPelletFiber C R g)
    (P : F[X]) {y z : ℕ} {l : LongChoice F y} (hl : l∈longChoices C y z) (a : F[X] → ι)
    (t : V F g) :
    (∏ i, testGroupWeight L P l a i t.1) = cProd L.rowP (L.rowP.factors.erase P) t.1 *
      (cProd L.rowQ L.rowQ.factors t.1 *
        (↑(hitMask C (longModulusFactors l) (L.x+L.shift t)) : ℂ)) := by
  simp only [testGroupWeight,prod_mul_distrib,cProd_partition]
  rw [prod_fiberwise,← physicalHit_eq_prod L hl t]

/-- Signed mean of the single literal dyadic test, with the actual fine
projection retained. Its expansion coefficient can be attached outside. -/
def projectedLongTestMean (L : RefinedPelletFiber C R g) {y : ℕ} (l : LongChoice F y)
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) : ℂ :=
  𝔼 t : V F g, (↑(endpointResidueTest C (longModulusFactors l) (longResidueTest l)
      (L.x+L.shift t)) : ℂ) *
    (signedEndpointProduct C ξ (L.x+L.shift t)*projectAlong R.period H (L.x+L.shift t))

/-- The actual unshared signed chart is now reduced to the explicit
complete one-field split character estimate. It is still conditional
on that estimate, with the actual cube degree including all periods. -/
theorem norm_projectedLongTestMean_grouped (L : RefinedPelletFiber C R g) {r y z : ℕ}
    {l : LongChoice F y} (hl : l∈longChoices C y z)
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] (hPm : P.Monic)
    (hP : ¬P∣L.rowP.slope) (hodd : Odd (L.rowP.exponent P)) (hQ : P∉L.rowQ.factors)
    (a : F[X] → Fin (r+1)) (M : Fin (r+1) → F[X])
    (hM : ∀ i, ¬P∣M i) (hg : ∀ i, (M i).natDegree+P.natDegree≤g)
    (hCover : ∀ Q∈projectedPeriodSupport L P l, Q∣M (a Q))
    (ξ : AddChar C.XBox ℂ) (H : C.XBox → ℂ) {η : ℝ} (hη : 0≤η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree=2^(r+1) →
      ‖𝔼 u : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval u) : ℂ)‖≤η) :
    let N := 2^(r+1)
    ‖projectedLongTestMean L l ξ H‖^N ≤ ‖projectAlong R.period H L.x‖^N *
      (η+((N*N-N : ℕ) : ℝ)/(Fintype.card F : ℝ)^P.natDegree) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let n : ℕ := 2^(r+1)
  let W := testGroupWeight L P l a
  let w (i : Fin (r+1)) := weightLift (g := g) (M i) (W i)
    (testGroupWeight_periodic L a M hQ hCover i) (testGroupWeight_norm L P l a i)
  let ξ' := ξ.compAddMonoidHom L.shift
  let G (t : V F g) := (∏ j, W j t.1) * (ξ' t*(residueQuadraticChar P (L.rowP.eval t.1) : ℂ))
  let A₀ := ξ L.x*projectAlong R.period H L.x*((L.rowP.prefactor : ℂ)*(L.rowQ.prefactor : ℂ))
  have hPg : P.natDegree≤g := (Nat.le_add_left _ _).trans (hg 0)
  have hEst : ‖𝔼 t, G t‖^n ≤ η+((n*n-n : ℕ) : ℝ)/(Fintype.card F : ℝ)^P.natDegree := by
    simpa only [n,G,w,weightLift,ScaledPowerRow.eval_eq_linearPower] using
      grouped_completion_of_local_split_bound (p := 3) (by decide) hPm hP hPg
        L.rowP.anchor M hM hg w ξ' hη hLocal
  have hA₀ : ‖A₀‖ ≤ ‖projectAlong R.period H L.x‖ := by
    rw [show A₀ = _ from rfl,norm_mul,norm_mul,ξ.norm_apply,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_mul_bound_one (prefactor_norm_le_one L.rowP) (prefactor_norm_le_one L.rowQ))
  have he : projectedLongTestMean L l ξ H = A₀*(𝔼 t, G t) := by
    unfold projectedLongTestMean
    rw [mul_expect]
    apply expect_congr rfl
    intro t _
    have hu : IsUnit (Polynomial.C L.scale) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr L.scale_ne_zero)
    have hμ : UniqueFactorizationMonoid.moebius (L.rowQ.eval t.1) =
        UniqueFactorizationMonoid.moebius (C.Q (L.x+L.shift t)) := by
      rw [L.rowQ_eval]
      exact (associated_unit_mul_left _ _ hu).moebius_eq
    rw [long_endpointResidueTest_eq_hitMask,
      show projectAlong R.period H (L.x+L.shift t)=projectAlong R.period H L.x
        from projected_refinedCubeShift C R L.d L.width L.x t H]
    simp only [signedEndpointProduct,OddTwin.moebius,← L.rowP_eval,← hμ,
      L.rowP.moebius_eq_prefactor_mul_characterProd (by decide) t,
      L.rowQ.moebius_eq_prefactor_mul_characterProd (by decide) t,
      L.rowP.characterProd_erase_eq hodd,Int.cast_mul,AddChar.map_add_eq_mul,
      G,W,testGroupWeight_prod L P hl a t,A₀,ξ',AddChar.compAddMonoidHom_apply,cProd]
    ring
  change ‖projectedLongTestMean L l ξ H‖^n≤_
  rw [he,norm_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA₀ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hEst (by positivity))

end
end OddTwin.DoubleEmptyProjectedGroupedTest
