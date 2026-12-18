module

public import OddTwin.Core.MarkedEvenLocalDeletion
public import OddTwin.Core.MarkedRepairedCompletion

import Mathlib.Tactic

/-!
# Conditional two-period signed Pellet estimate on genuine power rows

An odd local factor of the first sign is kept for quadratic
differencing. The other factors are divided between two admissible
period moduli. The A-squarefree factor's possible sharing of the
active prime is handled exactly on a zero-slope line, or by a single
complete-residue deletion. No smoothness or weighted prevalence is
asserted here.
-/

open Polynomial Finset
open scoped BigOperators
open OddTwin.CartierWronskian (residueQuadraticChar)
open OddTwin.MarkedRepairedCompletion
open OddTwin.SameDLocalCompletion (PolyPeriodic periodMul pelletPrefactor)
open OddTwin.FiniteSignedDifferencing (PeriodicWeight)
open OddTwin.SameDGroupedCube (norm_residueChar_le_one)
open OddTwin.QuadraticParallelogram (two_period_residue_completion)
open OddTwin.MarkedEvenLocalDeletion (retainedEvenConstant retainedEvenConstant_norm_le_one
  expect_even_residue_retain_or_delete)

namespace OddTwin.MarkedTwoPeriodPellet

@[expose] public section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p g : ℕ}

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

def normBoundOne (f : F[X] → ℂ) : Prop := ∀ t, ‖f t‖ ≤ 1

theorem norm_mul_bound_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [Complex.norm_mul]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (by simpa only [one_mul] using hb)

def cProd (R : ScaledPowerRow F p g) (S : Finset F[X]) (t : F[X]) : ℂ :=
  (R.characterProd S t : ℂ)

theorem cProd_periodic (R : ScaledPowerRow F p g) (S : Finset F[X])
    (M : F[X]) (hM : ∀ Q ∈ S, Q ∣ M) : PolyPeriodic M (cProd R S) := by
  intro t e
  exact congrArg (fun z : ℤ => (z : ℂ)) (R.characterProd_periodic S M hM t e)

theorem cProd_norm_le_one (R : ScaledPowerRow F p g) (S : Finset F[X]) :
    normBoundOne (cProd R S) := by
  intro t
  simp only [cProd, ScaledPowerRow.characterProd, Int.cast_prod, norm_prod,
    ScaledPowerRow.characterTerm, Int.cast_pow, norm_pow]
  exact Finset.prod_le_one₀ (fun Q _ => pow_nonneg (norm_nonneg _) _)
    (fun Q _ => pow_le_one₀ (norm_nonneg _) (norm_residueChar_le_one Q (R.eval t)))

theorem prefactor_norm_le_one (R : ScaledPowerRow F p g) : ‖(R.prefactor : ℂ)‖ ≤ 1 := by
  unfold ScaledPowerRow.prefactor pelletPrefactor
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Complex.norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  rcases quadraticChar_isQuadratic F
    ((-1 : F) ^ (R.deg * (R.deg - 1) / 2 + R.deg * (R.denominator.natDegree + R.W.natDegree)) *
      R.W.leadingCoeff ^ R.deg / R.denominator.resultant R.anchor) with h | h | h
  all_goals simp [h]

open scoped Classical in
theorem cProd_split {S : Finset F[X]} (D : F[X]) (R : ScaledPowerRow F p g) (t : F[X]) :
    cProd R S t = cProd R (S.filter (fun Q => Q ∣ D)) t *
      cProd R (S.filter (fun Q => ¬ Q ∣ D)) t := by
  unfold cProd ScaledPowerRow.characterProd
  rw [← Int.cast_mul, Finset.prod_filter_mul_prod_filter_not]

theorem charProd_with_active_any (R : ScaledPowerRow F p g) (P t : F[X]) :
    R.characterProd R.factors t =
      residueQuadraticChar P (R.eval t)^R.exponent P *
        R.characterProd (R.factors.erase P) t := by
  by_cases hP : P ∈ R.factors
  · unfold ScaledPowerRow.characterProd
    rw [← Finset.mul_prod_erase _ _ hP]
    rfl
  · have hzero : R.exponent P = 0 := by
      unfold ScaledPowerRow.exponent
      exact Multiset.count_eq_zero_of_notMem fun h => hP (Multiset.mem_toFinset.mpr h)
    rw [hzero,pow_zero,one_mul,Finset.erase_eq_of_notMem hP]

def groupWeight (R₀ R₁ R₂ : ScaledPowerRow F p g) (S₀ S₁ S₂ : Finset F[X])
    (f : F[X] → ℂ) (t : F[X]) : ℂ :=
  f t * ((cProd R₀ S₀ t)^2 * (cProd R₁ S₁ t * cProd R₂ S₂ t))

theorem groupWeight_norm (R₀ R₁ R₂ : ScaledPowerRow F p g) (S₀ S₁ S₂ : Finset F[X])
    (f : F[X] → ℂ) (hf : normBoundOne f) :
    normBoundOne (groupWeight R₀ R₁ R₂ S₀ S₁ S₂ f) := by
  intro t
  apply norm_mul_bound_one (hf t)
  apply norm_mul_bound_one
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (cProd_norm_le_one R₀ S₀ t)
  · exact norm_mul_bound_one (cProd_norm_le_one R₁ S₁ t) (cProd_norm_le_one R₂ S₂ t)

theorem groupWeight_periodic (R₀ R₁ R₂ : ScaledPowerRow F p g) (S₀ S₁ S₂ : Finset F[X])
    (M : F[X]) (f : F[X] → ℂ) (hf : PolyPeriodic M f)
    (h₀ : ∀ Q ∈ S₀, Q ∣ M) (h₁ : ∀ Q ∈ S₁, Q ∣ M) (h₂ : ∀ Q ∈ S₂, Q ∣ M) :
    PolyPeriodic M (groupWeight R₀ R₁ R₂ S₀ S₁ S₂ f) := by
  intro t e
  unfold groupWeight
  rw [hf,cProd_periodic R₀ S₀ M h₀ t e,cProd_periodic R₁ S₁ M h₁ t e,cProd_periodic R₂ S₂ M h₂ t e]

def weightLift (M : F[X]) (f : F[X] → ℂ) (hf : PolyPeriodic M f) (hb : normBoundOne f) :
    PeriodicWeight (periodMul g M) where
  value x := f x.1
  norm_le_one x := hb x.1
  periodic x e := hf x.1 e.1

def literalSignedMean (R₀ R₁ R₂ : ScaledPowerRow F p g)
    (f₁ f₂ : F[X] → ℂ) (ξ : AddChar (V F g) ℂ) : ℂ :=
  𝔼 t : V F g, f₁ t.1 * (f₂ t.1 * (ξ t *
    ((UniqueFactorizationMonoid.moebius (R₀.eval t.1)^2 *
      (UniqueFactorizationMonoid.moebius (R₁.eval t.1) *
        UniqueFactorizationMonoid.moebius (R₂.eval t.1)) : ℤ) : ℂ)))

/-- A fixed conditional signed bound. The second copy has no factor at
P, but the A-squarefree Wronskian may share P with any multiplicity.
Each complementary factor may go to either one of the two independently
short periods. The reported surrogate differs by at most one complete
residue's mass, and has the elementary complete two-step bound. -/
theorem signed_pellet_two_period_surrogate [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (R₀ R₁ R₂ : ScaledPowerRow F p g)
    {P M₁ M₂ : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hslope : ¬ P ∣ R₁.slope)
    (hM₁ : ¬ P ∣ M₁) (hM₂ : ¬ P ∣ M₂)
    (hg₁ : M₁.natDegree + P.natDegree ≤ g) (hg₂ : M₂.natDegree + P.natDegree ≤ g)
    (hodd : Odd (R₁.exponent P))
    (h₀ : ∀ Q ∈ R₀.factors.erase P, Q ∣ M₁ ∨ Q ∣ M₂)
    (h₁ : ∀ Q ∈ R₁.factors.erase P, Q ∣ M₁ ∨ Q ∣ M₂)
    (h₂ : ∀ Q ∈ R₂.factors, Q ∣ M₁ ∨ Q ∣ M₂)
    (f₁ f₂ : F[X] → ℂ) (hf₁ : PolyPeriodic M₁ f₁) (hf₂ : PolyPeriodic M₂ f₂)
    (hb₁ : normBoundOne f₁) (hb₂ : normBoundOne f₂) (ξ : AddChar (V F g) ℂ) :
    let q := (Fintype.card F : ℝ)^P.natDegree
    ∃ S : ℂ, ‖S‖^4 ≤ (q-1)/q^2 ∧
      ‖literalSignedMean R₀ R₁ R₂ f₁ f₂ ξ-S‖ ≤ q⁻¹ := by
  classical
  let S₀ := R₀.factors.erase P
  let S₁ := R₁.factors.erase P
  let S₂ := R₂.factors
  let L (S : Finset F[X]) := S.filter (fun Q => Q ∣ M₁)
  let T (S : Finset F[X]) := S.filter (fun Q => ¬ Q ∣ M₁)
  let W₁ := groupWeight R₀ R₁ R₂ (L S₀) (L S₁) (L S₂) f₁
  let W₂ := groupWeight R₀ R₁ R₂ (T S₀) (T S₁) (T S₂) f₂
  have hL (S : Finset F[X]) (Q : F[X]) (hQ : Q ∈ L S) : Q ∣ M₁ := (mem_filter.mp hQ).2
  have hT (S : Finset F[X]) (hS : ∀ Q ∈ S, Q ∣ M₁ ∨ Q ∣ M₂)
      (Q : F[X]) (hQ : Q ∈ T S) : Q ∣ M₂ := (hS Q (mem_filter.mp hQ).1).resolve_left (mem_filter.mp hQ).2
  have hW₁ : PolyPeriodic M₁ W₁ :=
    groupWeight_periodic R₀ R₁ R₂ _ _ _ M₁ f₁ hf₁ (hL S₀) (hL S₁) (hL S₂)
  have hW₂ : PolyPeriodic M₂ W₂ :=
    groupWeight_periodic R₀ R₁ R₂ _ _ _ M₂ f₂ hf₂ (hT S₀ h₀) (hT S₁ h₁) (hT S₂ h₂)
  have hN₁ : normBoundOne W₁ := groupWeight_norm R₀ R₁ R₂ _ _ _ f₁ hb₁
  have hN₂ : normBoundOne W₂ := groupWeight_norm R₀ R₁ R₂ _ _ _ f₂ hb₂
  let w₁ : PeriodicWeight (periodMul g M₁) := weightLift M₁ W₁ hW₁ hN₁
  let w₂ : PeriodicWeight (periodMul g M₂) := weightLift M₂ W₂ hW₂ hN₂
  let r (t : V F g) : ℂ :=
    W₁ t.1 * (W₂ t.1 * (ξ t * (residueQuadraticChar P (R₁.eval t.1) : ℂ)))
  have hr (t : V F g) : ‖r t‖ ≤ 1 :=
    norm_mul_bound_one (hN₁ t.1) (norm_mul_bound_one (hN₂ t.1)
      (norm_mul_bound_one (ξ.norm_apply t).le (norm_residueChar_le_one P (R₁.eval t.1))))
  let C₀ : ℂ := (R₀.prefactor : ℂ)^2 * ((R₁.prefactor : ℂ) * (R₂.prefactor : ℂ))
  have hC : ‖C₀‖ ≤ 1 :=
    norm_mul_bound_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (prefactor_norm_le_one R₀))
      (norm_mul_bound_one (prefactor_norm_le_one R₁) (prefactor_norm_le_one R₂))
  let q := (Fintype.card F : ℝ)^P.natDegree
  have hq : 0 < q := pow_pos (by exact_mod_cast Fintype.card_pos) _
  have hb : ‖𝔼 t : V F g, r t‖^4 ≤ (q-1)/q^2 := by
    have h := two_period_residue_completion hp2 hPm hslope hM₁ hM₂ hg₁ hg₂ R₁.anchor w₁ w₂ ξ
    simpa only [r,R₁.eval_eq_linearPower,w₁,w₂,weightLift,q] using h
  let e := R₀.exponent P
  let c := retainedEvenConstant P R₀.anchor R₀.slope e
  let E := 𝔼 t : V F g, r t * (residueQuadraticChar P (R₀.eval t.1) : ℂ)^(2*e)
  have he : ‖E-c*(𝔼 t : V F g, r t)‖ ≤ q⁻¹ := by
    have hcap : P.natDegree ≤ g := by omega
    simpa only [E,c,q,R₀.eval_eq_linearPower] using
      expect_even_residue_retain_or_delete hp2 hPm hcap e R₀.anchor r hr
  have hc : ‖c‖ ≤ 1 := retainedEvenConstant_norm_le_one P R₀.anchor R₀.slope e
  have hmean : literalSignedMean R₀ R₁ R₂ f₁ f₂ ξ = C₀*E := by
    unfold literalSignedMean
    rw [show E = _ from rfl,mul_expect]
    apply expect_congr rfl
    intro t _
    rw [R₀.moebius_eq_prefactor_mul_characterProd hp2 t,
      R₁.moebius_eq_prefactor_mul_characterProd hp2 t,
      R₂.moebius_eq_prefactor_mul_characterProd hp2 t,
      charProd_with_active_any R₀ P, R₁.characterProd_erase_eq hodd]
    simp only [Int.cast_mul,Int.cast_pow,C₀,r,W₁,W₂,groupWeight,e]
    change f₁ t.1 * (f₂ t.1 * (ξ t *
      (((R₀.prefactor : ℂ) * ((residueQuadraticChar P (R₀.eval t.1) : ℂ)^R₀.exponent P *
        cProd R₀ S₀ t.1))^2 *
      (((R₁.prefactor : ℂ) * ((residueQuadraticChar P (R₁.eval t.1) : ℂ) * cProd R₁ S₁ t.1)) *
        ((R₂.prefactor : ℂ) * cProd R₂ S₂ t.1))))) = _
    rw [cProd_split (S := S₀) M₁ R₀,cProd_split (S := S₁) M₁ R₁,cProd_split (S := S₂) M₁ R₂]
    rw [Nat.mul_comm 2 (R₀.exponent P),pow_mul]
    dsimp only [L,T]
    ring
  refine ⟨C₀*(c*(𝔼 t : V F g, r t)),?_,?_⟩
  · change ‖C₀*(c*(𝔼 t : V F g, r t))‖^4 ≤ (q-1)/q^2
    rw [Complex.norm_mul C₀ (c*(𝔼 t : V F g, r t)),Complex.norm_mul c _]
    have hle : ‖C₀‖*(‖c‖*‖𝔼 t : V F g, r t‖) ≤ ‖𝔼 t : V F g, r t‖ := by
      calc
        _ ≤ 1*(‖c‖*‖𝔼 t : V F g, r t‖) := mul_le_mul_of_nonneg_right hC (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hc
    exact (pow_le_pow_left₀ (by positivity) hle 4).trans hb
  · rw [hmean,← mul_sub,Complex.norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hC).trans he

end
end
end OddTwin.MarkedTwoPeriodPellet
