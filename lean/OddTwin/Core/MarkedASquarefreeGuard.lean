module

public import OddTwin.Core.MarkedGroupedPellet

import all OddTwin.Core.CartierWronskian
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic

/-!
# The unchanged A-squarefree filter does not require a smooth Wronskian

On the genuine affine characteristic-power line, the squarefree test
on A is equivalent to avoiding the fixed Wronskian's prime factors.
The high-degree factors of this zero/one test can be removed against
any bounded weight with explicit small loss. If the weight already
vanishes off the low-prime rough A rows, no third smooth Wronskian
hypothesis is necessary.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.CartierWronskian (wronskian wronskian_add_char_power monic_resultant_add_mul)
open OddTwin.MarkedRepairedCompletion
open OddTwin.MarkedAffineGuardLoss (expect_remove_prime_guards)
open OddTwin.MarkedWronskianSharedBudget (coprime_denominator_wronskian total_distinct_prime_degree_le_of_dvd)
open OddTwin.MarkedLiteralTwoPeriod (LiteralPair)

namespace OddTwin.MarkedASquarefreeGuard

@[expose] public section

noncomputable section

variable {F : Type*} [Field F] {p g : ℕ}

theorem coprime_of_monic_resultant_ne_zero {B U : F[X]} (hB : B.Monic)
    (h : B.resultant U ≠ 0) : IsCoprime B U := by
  by_contra hC
  exact h (resultant_eq_zero_iff.mpr ⟨Or.inl hB.ne_zero,hC⟩)

theorem row_eval_coprime_denominator (R : ScaledPowerRow F p g) (t : F[X]) :
    IsCoprime R.denominator (R.eval t) := by
  apply coprime_of_monic_resultant_ne_zero R.denominator_monic
  rw [ScaledPowerRow.eval,monic_resultant_add_mul _ _ _ R.denominator_monic]
  exact R.resultant_ne_zero

theorem row_eval_wronskian [CharP F p] (R : ScaledPowerRow F p g) (t : F[X]) :
    wronskian R.denominator (R.eval t) = R.W := by
  simpa only [ScaledPowerRow.eval,ScaledPowerRow.W,C_1,one_mul] using
    wronskian_add_char_power (p := p) R.denominator R.anchor (R.multiplier*t) 1

theorem squarefree_iff_coprime_wr [PerfectField F] {B U : F[X]} (hBU : IsCoprime B U) :
    Squarefree U ↔ IsCoprime (wronskian B U) U := by
  rw [← PerfectField.separable_iff_squarefree,Polynomial.separable_def]
  constructor
  · intro hDU
    have hm : U ∣ -(B.derivative*U) := ⟨-B.derivative,by ring⟩
    have hh := coprime_of_affine_step_dvd (hBU.mul_left hDU.symm) hm
    simpa only [wronskian,sub_eq_add_neg] using hh
  · intro h
    have hh := coprime_of_affine_step_dvd h (dvd_mul_left U B.derivative)
    have he : wronskian B U+B.derivative*U = B*U.derivative := by
      rw [wronskian,sub_add_cancel]
    rw [he] at hh
    exact hh.of_mul_left_right.symm

theorem row_eval_squarefree_iff_coprime [PerfectField F] [CharP F p]
    (R : ScaledPowerRow F p g) (t : F[X]) :
    Squarefree (R.eval t) ↔ IsCoprime R.W (R.eval t) := by
  rw [← row_eval_wronskian R t]
  exact squarefree_iff_coprime_wr (row_eval_coprime_denominator R t)

section Core

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

theorem row_factor_props (R : ScaledPowerRow F p g) {P : F[X]} (hP : P ∈ R.factors) :
    P.Monic ∧ Irreducible P ∧ P ∣ R.W := by
  have h := (mem_normalizedFactors_iff' R.wronskian_ne_zero).mp (Multiset.mem_toFinset.mp hP)
  exact ⟨(normalize_eq_self_iff_monic h.1.ne_zero).mp h.2.1,h.1,h.2.2⟩

theorem coprime_rowW_iff_prime_guards (R : ScaledPowerRow F p g) (U : F[X]) :
    IsCoprime R.W U ↔ ∀ P ∈ R.factors, ¬ P ∣ U := by
  constructor
  · intro h P hP hd
    obtain ⟨_,hi,hPW⟩ := row_factor_props R hP
    exact hi.not_isUnit (h.isUnit_of_dvd' hPW hd)
  · intro h
    apply isCoprime_of_irreducible_dvd (fun h0 => R.wronskian_ne_zero h0.1)
    intro P hPi hPW hPU
    obtain ⟨Q,hQ,hA⟩ := exists_mem_normalizedFactors_of_dvd R.wronskian_ne_zero hPi hPW
    exact h Q (Multiset.mem_toFinset.mpr hQ) (hA.dvd'.trans hPU)

def smallGuard (R : ScaledPowerRow F p g) (y : ℕ) (t : F[X]) : Prop :=
  ∀ P ∈ R.factors, P.natDegree < y → ¬ P ∣ R.eval t

def largePrimes (R : ScaledPowerRow F p g) (y : ℕ) : Finset F[X] :=
  R.factors.filter (fun P => y ≤ P.natDegree)

theorem row_squarefree_iff_split_guard [PerfectField F] [CharP F p]
    (R : ScaledPowerRow F p g) (y : ℕ) (t : F[X]) :
    Squarefree (R.eval t) ↔ smallGuard R y t ∧ ∀ P ∈ largePrimes R y, ¬ P ∣ R.eval t := by
  rw [row_eval_squarefree_iff_coprime,coprime_rowW_iff_prime_guards]
  constructor
  · intro h
    exact ⟨fun P hP _ => h P hP,fun P hP => h P (mem_filter.mp hP).1⟩
  · intro h P hP
    by_cases hsmall : P.natDegree < y
    · exact h.1 P hP hsmall
    · exact h.2 P (mem_filter.mpr ⟨hP,le_of_not_gt hsmall⟩)

theorem largePrimes_degree_count (R : ScaledPowerRow F p g) (y : ℕ) :
    (largePrimes R y).card*y ≤ R.W.natDegree := by
  let S := largePrimes R y
  have hS (P : F[X]) (hP : P ∈ S) := row_factor_props R (mem_filter.mp hP).1
  have hl := total_distinct_prime_degree_le_of_dvd (S := S) R.wronskian_ne_zero
    (fun P hP => (hS P hP).1) (fun P hP => (hS P hP).2.1) (fun P hP => (hS P hP).2.2)
  have hm : ∑ P ∈ S, y ≤ ∑ P ∈ S, P.natDegree :=
    sum_le_sum fun P hP => (mem_filter.mp hP).2
  change S.card*y ≤ (wronskian R.denominator R.anchor).natDegree
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using hm.trans hl

variable [Fintype F]

open scoped Classical in
/-- Exact small-prime filter retained; all high factors of the A
Wronskian are removed up to their one-residue hit probabilities. -/
theorem expect_remove_large_A_squarefree [Fact p.Prime] [CharP F p]
    (R : ScaledPowerRow F p g) (y : ℕ) (hSlope : IsCoprime R.W R.slope)
    (f : V F g → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(𝔼 t : V F g, f t * (UniqueFactorizationMonoid.moebius (R.eval t.1)^2 : ℤ)) -
      (𝔼 t, if smallGuard R y t.1 then f t else 0)‖ ≤
      ((largePrimes R y).card : ℝ) * ((Fintype.card F : ℝ)^(min g y))⁻¹ := by
  classical
  let f₀ (t : V F g) := if smallGuard R y t.1 then f t else 0
  have hf₀ (t : V F g) : ‖f₀ t‖ ≤ 1 := by
    unfold f₀
    split_ifs
    · exact hf t
    · simp
  have hS (P : F[X]) (hP : P ∈ largePrimes R y) :
      P.Monic ∧ Irreducible P ∧ ¬ P ∣ R.slope ∧ y ≤ P.natDegree := by
    have hp := row_factor_props R (mem_filter.mp hP).1
    exact ⟨hp.1,hp.2.1,fun h => hp.2.1.not_isUnit (hSlope.isUnit_of_dvd' hp.2.2 h),(mem_filter.mp hP).2⟩
  have h := expect_remove_prime_guards (p := p) (g := g) (largePrimes R y)
    R.anchor R.slope hS f₀ hf₀
  have hmean : (𝔼 t : V F g, f t*(UniqueFactorizationMonoid.moebius (R.eval t.1)^2 : ℤ)) =
      𝔼 t : V F g, if ∀ P ∈ largePrimes R y, ¬ P ∣ R.anchor + R.slope*t.1^p then f₀ t else 0 := by
    apply expect_congr rfl
    intro t _
    rw [ScaledPowerRow.moebius_sq_eq_squarefree_indicator,row_squarefree_iff_split_guard R y]
    simp only [← R.eval_eq_linearPower]
    by_cases hsmall : smallGuard R y t.1 <;>
      by_cases hlarge : ∀ P ∈ largePrimes R y, ¬ P ∣ R.eval t.1 <;>
      simp [f₀,hsmall,hlarge]
  rw [hmean]
  exact h

open scoped Classical in
/-- In particular a bounded weight supported on the low-prime rough
A rows needs no extra A-Wronskian completion hypothesis. -/
theorem expect_remove_A_squarefree_under_roughness [Fact p.Prime] [CharP F p]
    (R : ScaledPowerRow F p g) (y : ℕ) (hSlope : IsCoprime R.W R.slope)
    (f : V F g → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hrough : ∀ t, f t ≠ 0 → smallGuard R y t.1) :
    ‖(𝔼 t : V F g, f t*(UniqueFactorizationMonoid.moebius (R.eval t.1)^2 : ℤ)) - 𝔼 t, f t‖ ≤
      ((largePrimes R y).card : ℝ)*((Fintype.card F : ℝ)^(min g y))⁻¹ := by
  have h := expect_remove_large_A_squarefree R y hSlope f hf
  have he : (𝔼 t : V F g, if smallGuard R y t.1 then f t else 0) = 𝔼 t, f t := by
    apply expect_congr rfl
    intro t _
    by_cases hz : f t = 0
    · simp [hz]
    · rw [ite_eq_left (hrough t hz)]
  rwa [he] at h

open scoped Classical in
theorem literal_A_squarefree_small_loss {n u v : ℕ}
    (L : LiteralPair F n u v) (p y : ℕ) [Fact p.Prime] [CharP F p]
    (h : L.PelletGuards) (hD : Squarefree (L.D*L.aMarks))
    (f : V F (L.length p) → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hrough : ∀ t, f t ≠ 0 → smallGuard (L.rowA p h) y t.1) :
    ‖(𝔼 t : V F (L.length p), f t*(UniqueFactorizationMonoid.moebius (L.Aeval p t.1)^2 : ℤ)) -
      𝔼 t, f t‖ ≤
      ((largePrimes (L.rowA p h) y).card : ℝ)*((Fintype.card F : ℝ)^(min (L.length p) y))⁻¹ := by
  have hS : (L.rowA p h).slope = L.D*L.aMarks := by
    rw [LiteralPair.rowA,LiteralPair.factorRow_slope,C_1,mul_one]
  have hSlope : IsCoprime (L.rowA p h).W (L.rowA p h).slope := by
    rw [hS]
    change IsCoprime (wronskian (L.D*L.aMarks) L.A.1) (L.D*L.aMarks)
    exact (coprime_denominator_wronskian hD
      (coprime_of_monic_resultant_ne_zero (L.Dmonic.mul L.aMarks_monic) h.resA)).symm
  simpa only [L.rowA_eval] using expect_remove_A_squarefree_under_roughness
    (L.rowA p h) y hSlope f hf hrough


end Core

section WithoutACover
variable [Fintype F]

open OddTwin.MarkedGroupedPellet (groupedSignedMean signed_pellet_grouped_surrogate)
open OddTwin.MarkedAffineGuardLoss (literalTerm literalTerm_norm physicalYMean physicalY_factored_exact
  remove_literal_two_own_marks norm_moebius_le_one)
open OddTwin.MarkedTwoPeriodPellet (normBoundOne norm_mul_bound_one)
open OddTwin.SameDLocalCompletion (PolyPeriodic)
open OddTwin.SameDGroupedCube (residueCharLift)

variable {n u v r : ℕ}

omit [Fintype F] in
def dummySquarefreeRow (p g : ℕ) [Fact p.Prime] : ScaledPowerRow F p g where
  denominator := 1
  anchor := X
  multiplier := 0
  deg := 1
  deg_pos := Nat.one_pos
  denominator_monic := monic_one
  resultant_ne_zero := by simp
  wronskian_ne_zero := by simp [wronskian]
  in_monic_box t := by
    have hp : p ≠ 0 := (Fact.out (p := p.Prime)).ne_zero
    simp only [zero_mul,zero_pow hp,mul_zero,add_zero]
    exact ⟨monic_X,natDegree_X⟩

omit [Fintype F] in
theorem dummySquarefreeRow_eval (p g : ℕ) [Fact p.Prime] (t : F[X]) :
    (dummySquarefreeRow (F := F) p g).eval t = X := by
  have hp : p ≠ 0 := (Fact.out (p := p.Prime)).ne_zero
  simp only [dummySquarefreeRow,ScaledPowerRow.eval,zero_mul,zero_pow hp,mul_zero,add_zero]

omit [Fintype F] in
theorem dummySquarefreeRow_factors (p g : ℕ) [Fact p.Prime] :
    (dummySquarefreeRow (F := F) p g).factors = ∅ := by
  simp [dummySquarefreeRow,ScaledPowerRow.factors,ScaledPowerRow.W,wronskian]

omit [Fintype F] in
theorem dummySquarefreeRow_mu_sq (p g : ℕ) [Fact p.Prime] (t : F[X]) :
    UniqueFactorizationMonoid.moebius ((dummySquarefreeRow (F := F) p g).eval t)^2 = 1 := by
  rw [dummySquarefreeRow_eval,irreducible_X.moebius_eq]
  norm_num

open scoped Classical in
/-- Actual physical marked signs with no A-Wronskian cover: its
squarefree filter is removed at the explicit high-prime sparse loss
under low-prime roughness support of the weight. Only the two signed
cofactor Wronskians must be covered by short groups. -/
theorem physicalY_grouped_without_A_cover (L : LiteralPair F n u v) (p yA yJ : ℕ)
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (hr : v+2*u ≤ n) (h : L.PelletGuards)
    (hDA : Squarefree (L.D*L.aMarks))
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬ P ∣ L.D*L.leftMarks) (hPg : P.natDegree ≤ L.length p)
    (M : Fin (r+1) → F[X]) (assign : F[X] → Fin (r+1))
    (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ L.length p)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors, Q ≠ P → Q ∣ M (assign Q))
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M (assign Q))
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → yJ ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → yJ ≤ P.natDegree)
    (f : Fin (r+1) → F[X] → ℂ) (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hb : ∀ j, normBoundOne (f j)) (ξ : AddChar (V F (L.length p)) ℂ)
    (hroughA : ∀ t : V F (L.length p), (∏ j, f j t.1) ≠ 0 →
      smallGuard (L.rowA p h) yA t.1)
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
  let f₀ (t : F[X]) := ∏ j, f j t
  have hb₀ : normBoundOne f₀ := by
    intro t
    change ‖∏ j, f j t‖ ≤ 1
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j t)
  let Z (t : V F (L.length p)) : ℂ := f₀ t.1 * (ξ t *
    ((UniqueFactorizationMonoid.moebius (L.U₁eval p t.1) * UniqueFactorizationMonoid.moebius (L.U₂eval p t.1) : ℤ) : ℂ))
  have hZ (t : V F (L.length p)) : ‖Z t‖ ≤ 1 := by
    simp only [Z,Int.cast_mul]
    exact norm_mul_bound_one (hb₀ t.1) (norm_mul_bound_one (ξ.norm_apply t).le
      (norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)))
  let dJ := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
    ((Fintype.card F : ℝ)^(min (L.length p) yJ))⁻¹
  let R := dummySquarefreeRow (F := F) p (L.length p)
  let dec : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial
  have h₀ : ∀ Q ∈ @Finset.erase _ dec R.factors P, Q ∣ M (assign Q) := by
    intro Q hQ
    have hh : Q ∈ R.factors := ((@Finset.mem_erase _ dec Q P _).mp hQ).2
    have he : R.factors = ∅ := dummySquarefreeRow_factors p (L.length p)
    rw [he] at hh
    exact False.elim (notMem_empty Q hh)
  have h₁' : ∀ Q ∈ @Finset.erase _ dec (L.row₁ p hr h).factors P, Q ∣ M (assign Q) := by
    intro Q hQ
    obtain ⟨hne,hm⟩ := (@Finset.mem_erase _ dec Q P _).mp hQ
    exact h₁ Q hm hne
  obtain ⟨S,hS,hErr⟩ := signed_pellet_grouped_surrogate hp2 R (L.row₁ p hr h) (L.row₂ p hr h)
    hPm (L.row₁_slope_of_no_denominator_divisibility p hr h hP) hPg M assign hM hg hodd h₀ h₁' h₂ f hf hb ξ
    hη hLocal
  have hEZ : groupedSignedMean R (L.row₁ p hr h) (L.row₂ p hr h) f ξ = 𝔼 t, Z t := by
    simp only [groupedSignedMean,Z,f₀,R,dummySquarefreeRow_mu_sq,one_mul,L.row₁_eval,L.row₂_eval]
  rw [hEZ] at hErr
  let term := literalTerm L p f₀ (fun _ => 1) ξ
  let q := (Fintype.card F : ℝ)^P.natDegree
  let dA := ((largePrimes (L.rowA p h) yA).card : ℝ)*
    ((Fintype.card F : ℝ)^(min (L.length p) yA))⁻¹
  let N := 2^(r+1)
  let A := 𝔼 t : V F (L.length p), term t
  let B := 𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.1) ∧
    IsCoprime L.J₂.1 (L.U₂eval p t.1) then term t else 0
  let c := (UniqueFactorizationMonoid.moebius L.J₁.1 : ℂ)*(UniqueFactorizationMonoid.moebius L.J₂.1 : ℂ)
  have hc : ‖c‖ ≤ 1 := norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)
  have hBA : ‖B-A‖ ≤ dJ := by
    have hd := remove_literal_two_own_marks L p yJ hG₁ hG₂ hrough₁ hrough₂ term
      (literalTerm_norm L p f₀ (fun _ => 1) hb₀ (by intro t; simp) ξ)
    simpa only [B,A,dJ] using hd
  have hAt : A = 𝔼 t : V F (L.length p), Z t*(UniqueFactorizationMonoid.moebius (L.Aeval p t.1)^2 : ℤ) := by
    unfold A
    apply expect_congr rfl
    intro t _
    simp only [term,literalTerm,Z,one_mul,Int.cast_pow,Int.cast_mul]
    ring
  have hAZ : ‖A-𝔼 t, Z t‖ ≤ dA := by
    rw [hAt]
    exact literal_A_squarefree_small_loss L p yA h hDA Z hZ (fun t ht =>
      hroughA t (fun hz => ht (by simp [Z,f₀,hz])))
  have hBS : ‖B-S‖ ≤ q⁻¹+dA+dJ := by
    rw [show B-S=(B-A)+(A-S) by abel]
    have hAS : ‖A-S‖ ≤ dA+q⁻¹ := by
      rw [show A-S=(A-(𝔼 t, Z t))+((𝔼 t, Z t)-S) by abel]
      exact (norm_add_le _ _).trans (add_le_add hAZ hErr)
    exact (norm_add_le _ _).trans ((add_le_add hBA hAS).trans_eq (by ring))
  refine ⟨c*S,?_,?_⟩
  · change ‖c*S‖^N ≤ η + ((N*N-N : ℕ) : ℝ)/q
    rw [Complex.norm_mul c S]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg S) hc) N).trans hS
  · change ‖physicalYMean L p f₀ (fun _ => 1) ξ-c*S‖ ≤ q⁻¹+dA+dJ
    rw [physicalY_factored_exact]
    change ‖c*B-c*S‖ ≤ q⁻¹+dA+dJ
    rw [← mul_sub,Complex.norm_mul c (B-S)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hBS

end WithoutACover

end
end
end OddTwin.MarkedASquarefreeGuard
