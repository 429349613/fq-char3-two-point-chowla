module

public import OddTwin.Core.Prop69Specialization
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Exact point counts on the actual finite-field midpoint curve

The quadratic character sum is proved by counting a literal hyperbola.
The conic, deleted points and axis overlap are actual finite sets.
-/

@[expose] public section

open Set Polynomial
open OddTwin.Prop69Incidence OddTwin.Prop69Specialization
open scoped BigOperators

namespace OddTwin.Prop69FiniteFieldMidpoint

variable (K : Type*) [Field K]

def squareRoots (a : K) : Set K := {x | x ^ 2 = a}

def squareFamily (f : K → K) : Set (K × K) := {z | z.1 ^ 2 = f z.2}

def nonzeroScalars : Set K := {0}ᶜ

def midpointAxis : Set (K × K) := {z | z.1 = 0 ∧ z.2 ≠ 0}

def midpointConic : Set (K × K) := {z | 2 * z.1 ^ 2 + 1 - 6 * z.2 ^ 2 = 0}

def zeroSecond : Set (K × K) := {z | z.2 = 0}

def midpointConicRetained : Set (K × K) := midpointConic K \ zeroSecond K

def midpointIncidence : Set (K × K) := midpointAxis K ∪ midpointConicRetained K

variable {K}

theorem three_ne_zero_of_char (h₃ : ringChar K ≠ 3) : (3 : K) ≠ 0 :=
  fun hz => h₃ (CharP.ringChar_of_prime_eq_zero (by decide : Nat.Prime 3) hz)

theorem six_ne_zero_of_char (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) : (6 : K) ≠ 0 := by
  rw [show (6 : K) = 2 * 3 by norm_num]
  exact mul_ne_zero (Ring.two_ne_zero h₂) (three_ne_zero_of_char h₃)

def squareFamilyEquiv (f : K → K) :
    squareFamily K f ≃ Σ u : K, squareRoots K (f u) where
  toFun z := ⟨z.val.2, ⟨z.val.1, z.property⟩⟩
  invFun z := ⟨(z.2.val, z.1), z.2.property⟩
  left_inv := fun z => by cases z; rfl
  right_inv := fun z => by cases z; rfl

/-- A pair satisfying \(y^2=x^2+a\) is specified by \(y-x\ne0\),
since the value of \(y+x\) is then \(a/(y-x)\). -/
def hyperbolaEquiv (h₂ : (2 : K) ≠ 0) {a : K} (ha : a ≠ 0) :
    squareFamily K (fun x => x ^ 2 + a) ≃ nonzeroScalars K where
  toFun z := ⟨z.val.1 - z.val.2, by
    intro h
    change z.val.1 - z.val.2 = 0 at h
    have he : z.val.1 ^ 2 = z.val.2 ^ 2 + a := z.property
    rw [sub_eq_zero.mp h] at he
    exact ha (by linear_combination -he)⟩
  invFun z := ⟨((z.val + a / z.val) / 2, (a / z.val - z.val) / 2), by
    have hz : z.val ≠ 0 := z.property
    change ((z.val + a / z.val) / 2) ^ 2 =
      ((a / z.val - z.val) / 2) ^ 2 + a
    field_simp [h₂, hz]; ring⟩
  left_inv z := by
    have he : z.val.1 ^ 2 = z.val.2 ^ 2 + a := z.property
    have hn : z.val.1 - z.val.2 ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h] at he
      exact ha (by linear_combination -he)
    have hs : a / (z.val.1 - z.val.2) = z.val.1 + z.val.2 :=
      (div_eq_iff hn).2 (by linear_combination -he)
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change ((z.val.1 - z.val.2) + a / (z.val.1 - z.val.2)) / 2 = z.val.1
      rw [hs]
      apply (div_eq_iff h₂).2
      ring
    · change (a / (z.val.1 - z.val.2) - (z.val.1 - z.val.2)) / 2 = z.val.2
      rw [hs]
      apply (div_eq_iff h₂).2
      ring
  right_inv z := by
    apply Subtype.ext
    change (z.val + a / z.val) / 2 - (a / z.val - z.val) / 2 = z.val
    rw [← sub_div]
    apply (div_eq_iff h₂).2
    ring

section Counts

variable [Fintype K] [DecidableEq K]

theorem squareRoots_count (h₂ : ringChar K ≠ 2) (a : K) :
    ((squareRoots K a).ncard : ℤ) = quadraticChar K a + 1 := by
  change (({x : K | x ^ 2 = a} : Set K).ncard : ℤ) = _
  rw [ncard_eq_toFinset_card']
  exact quadraticChar_card_sqrts h₂ a

theorem squareFamily_count (h₂ : ringChar K ≠ 2) (f : K → K) :
    ((squareFamily K f).ncard : ℤ) =
      (Fintype.card K : ℤ) + ∑ u : K, quadraticChar K (f u) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (squareFamilyEquiv f), Nat.card_sigma, Nat.cast_sum]
  simp only [Nat.card_coe_set_eq, squareRoots_count h₂, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

omit [DecidableEq K] in
theorem nonzeroScalars_count :
    ((nonzeroScalars K).ncard : ℤ) = (Fintype.card K : ℤ) - 1 := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (Set.ncard_compl_add_ncard ({0} : Set K))
  change ((nonzeroScalars K).ncard : ℤ) + ({(0 : K)} : Set K).ncard = (Nat.card K : ℤ) at h
  rw [ncard_singleton, Nat.card_eq_fintype_card, Nat.cast_one] at h
  omega

/-- The exact second-degree character sum, derived from the actual
\(q-1\) solutions to \((y-x)(y+x)=a\). -/
theorem quadraticChar_sum_square_add (h₂ : ringChar K ≠ 2) {a : K} (ha : a ≠ 0) :
    ∑ u : K, quadraticChar K (u ^ 2 + a) = -1 := by
  have h := congrArg (fun n : ℕ => (n : ℤ))
    (Nat.card_congr (hyperbolaEquiv (Ring.two_ne_zero h₂) ha))
  simp only [Nat.card_coe_set_eq] at h
  rw [squareFamily_count h₂, nonzeroScalars_count] at h
  omega

def midpointAxisEquiv : midpointAxis K ≃ nonzeroScalars K where
  toFun z := ⟨z.val.2, z.property.2⟩
  invFun z := ⟨(0, z.val), rfl, z.property⟩
  left_inv z := Subtype.ext (Prod.ext z.property.1.symm rfl)
  right_inv _ := rfl

omit [DecidableEq K] in
theorem midpointAxis_count :
    ((midpointAxis K).ncard : ℤ) = (Fintype.card K : ℤ) - 1 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (midpointAxisEquiv (K := K)), Nat.card_coe_set_eq]
  exact nonzeroScalars_count

omit [Fintype K] [DecidableEq K] in
theorem midpointConic_eq_squareFamily (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    midpointConic K = squareFamily K (fun u => 3 * (u ^ 2 + -(1 / 6 : K))) := by
  have h6 := six_ne_zero_of_char h₂ h₃
  have hD (u : K) : 2 * (3 * (u ^ 2 + -(1 / 6 : K))) = 6 * u ^ 2 - 1 := by
    field_simp [h6]; ring
  ext z
  change 2 * z.1 ^ 2 + 1 - 6 * z.2 ^ 2 = 0 ↔ z.1 ^ 2 = 3 * (z.2 ^ 2 + -(1 / 6 : K))
  constructor
  · intro h
    apply mul_left_cancel₀ (Ring.two_ne_zero h₂)
    rw [hD]
    linear_combination h
  · intro h
    have heq := congrArg ((2 : K) * ·) h
    rw [hD] at heq
    linear_combination heq

theorem midpointConic_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    ((midpointConic K).ncard : ℤ) = (Fintype.card K : ℤ) - quadraticChar K 3 := by
  have h6 := six_ne_zero_of_char h₂ h₃
  have ha : -(1 / 6 : K) ≠ 0 := neg_ne_zero.mpr (div_ne_zero one_ne_zero h6)
  rw [midpointConic_eq_squareFamily h₂ h₃, squareFamily_count h₂]
  simp only [map_mul]
  rw [← Finset.mul_sum, quadraticChar_sum_square_add h₂ ha]
  ring

def conicZeroEquiv (h₂ : ringChar K ≠ 2) :
    (midpointConic K ∩ zeroSecond K : Set (K × K)) ≃ squareRoots K (-(1 / 2 : K)) := by
  have h2 := Ring.two_ne_zero h₂
  have hneg : (2 : K) * -(1 / 2 : K) = -1 := by field_simp
  have hiff (x : K) : 2 * x ^ 2 + 1 = 0 ↔ x ^ 2 = -(1 / 2 : K) := by
    constructor
    · intro hz
      apply mul_left_cancel₀ h2
      rw [hneg]
      linear_combination hz
    · intro hz
      have h := congrArg ((2 : K) * ·) hz
      rw [hneg] at h
      linear_combination h
  refine
    { toFun := fun z => ⟨z.val.1, (hiff _).mp ?_⟩
      invFun := fun x => ⟨(x.val, 0), ?_, rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl z.property.2.symm)
      right_inv := fun _ => rfl }
  · have h : 2 * z.val.1 ^ 2 + 1 - 6 * z.val.2 ^ 2 = 0 := z.property.1
    rw [show z.val.2 = 0 from z.property.2] at h
    simpa using h
  · have h := (hiff _).mpr x.property
    change 2 * x.val ^ 2 + 1 - 6 * (0 : K) ^ 2 = 0
    simpa using h

theorem conicZero_count (h₂ : ringChar K ≠ 2) :
    (((midpointConic K ∩ zeroSecond K).ncard : ℕ) : ℤ) = 1 + quadraticChar K (-2) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (conicZeroEquiv h₂), Nat.card_coe_set_eq, squareRoots_count h₂]
  have h2 := Ring.two_ne_zero h₂
  have hz : (1 / 2 : K) ≠ 0 := div_ne_zero one_ne_zero h2
  have he : -(1 / 2 : K) = -2 * (1 / 2 : K) ^ 2 := by
    field_simp [h2]
  rw [he, map_mul, quadraticChar_sq_one' hz, mul_one, add_comm]

def axisConicOverlapEquiv (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (midpointAxis K ∩ midpointConicRetained K : Set (K × K)) ≃
      squareRoots K (1 / 6 : K) := by
  have h6 := six_ne_zero_of_char h₂ h₃
  have hs (u : K) : 1 - 6 * u ^ 2 = 0 ↔ u ^ 2 = 1 / 6 := by
    have h : (6 : K) * (1 / 6 : K) = 1 := by field_simp
    constructor
    · intro hu
      apply mul_left_cancel₀ h6
      rw [h]
      linear_combination -hu
    · intro hu
      have hh := congrArg ((6 : K) * ·) hu
      rw [h] at hh
      linear_combination -hh
  refine
    { toFun := fun z => ⟨z.val.2, (hs _).mp ?_⟩
      invFun := fun x => ⟨(0, x.val), ?_, ?_⟩
      left_inv := fun z => Subtype.ext (Prod.ext z.property.1.1.symm rfl)
      right_inv := fun _ => rfl }
  · have he : 2 * z.val.1 ^ 2 + 1 - 6 * z.val.2 ^ 2 = 0 := z.property.2.1
    rw [show z.val.1 = 0 from z.property.1.1] at he
    simpa using he
  · exact ⟨rfl, fun hz => (div_ne_zero (one_ne_zero : (1 : K) ≠ 0) h6)
      (by simpa [show x.val = 0 from hz] using x.property.symm)⟩
  · constructor
    · have h := (hs _).mpr x.property
      change 2 * (0 : K) ^ 2 + 1 - 6 * x.val ^ 2 = 0
      simpa using h
    · intro hz
      have he : x.val = 0 := hz
      have hx : x.val ^ 2 = (1 / 6 : K) := x.property
      rw [he, zero_pow (by decide : 2 ≠ 0)] at hx
      exact (div_ne_zero (one_ne_zero : (1 : K) ≠ 0) h6) hx.symm

theorem axisConicOverlap_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (((midpointAxis K ∩ midpointConicRetained K).ncard : ℕ) : ℤ) =
      1 + quadraticChar K 6 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (axisConicOverlapEquiv h₂ h₃), Nat.card_coe_set_eq,
    squareRoots_count h₂]
  have h6 := six_ne_zero_of_char h₂ h₃
  have hz : (1 / 6 : K) ≠ 0 := div_ne_zero one_ne_zero h6
  have he : (1 / 6 : K) = 6 * (1 / 6 : K) ^ 2 := by
    field_simp [h6]
  rw [he, map_mul, quadraticChar_sq_one' hz, mul_one, add_comm]

theorem midpointConicRetained_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    ((midpointConicRetained K).ncard : ℤ) =
      (Fintype.card K : ℤ) - 1 - quadraticChar K 3 - quadraticChar K (-2) := by
  have h := congrArg (fun n : ℕ => (n : ℤ))
    (Set.ncard_inter_add_ncard_sdiff_eq_ncard (midpointConic K) (zeroSecond K))
  rw [Nat.cast_add, conicZero_count h₂, midpointConic_count h₂ h₃] at h
  change 1 + quadraticChar K (-2) + ((midpointConicRetained K).ncard : ℤ) =
    (Fintype.card K : ℤ) - quadraticChar K 3 at h
  omega

theorem midpointIncidence_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    ((midpointIncidence K).ncard : ℤ) = 2 * (Fintype.card K : ℤ) - 3 -
      quadraticChar K 3 - quadraticChar K (-2) - quadraticChar K 6 := by
  have h := congrArg (fun n : ℕ => (n : ℤ))
    (Set.ncard_union_add_ncard_inter (midpointAxis K) (midpointConicRetained K))
  rw [Nat.cast_add, Nat.cast_add, axisConicOverlap_count h₂ h₃, midpointAxis_count,
    midpointConicRetained_count h₂ h₃] at h
  change ((midpointIncidence K).ncard : ℤ) + (1 + quadraticChar K 6) = _ at h
  omega

end Counts

def midpointCoordinatesEquiv (h₂ : (2 : K) ≠ 0) : (K × K) ≃ (K × K) where
  toFun z := (z.1 + z.2, 2 * z.2)
  invFun z := (z.1 - z.2 / 2, z.2 / 2)
  left_inv z := by
    have h : (2 * z.2) / 2 = z.2 := (div_eq_iff h₂).2 (mul_comm _ _)
    exact Prod.ext (by change z.1 + z.2 - 2 * z.2 / 2 = z.1; rw [h]; ring) h
  right_inv z := by
    have h : 2 * (z.2 / 2) = z.2 := (mul_comm _ _).trans (div_mul_cancel₀ _ h₂)
    exact Prod.ext (by change z.1 - z.2 / 2 + z.2 / 2 = z.1; ring) h

theorem mem_midpointIncidence_iff (h₂ : (2 : K) ≠ 0) (z : K × K) :
    z ∈ midpointIncidence K ↔
      z.2 ≠ 0 ∧ 2 * z.1 * (2 * z.1 ^ 2 + 1 - 6 * z.2 ^ 2) = 0 := by
  change (z.1 = 0 ∧ z.2 ≠ 0) ∨ ((2 * z.1 ^ 2 + 1 - 6 * z.2 ^ 2 = 0) ∧ z.2 ≠ 0) ↔ _
  simp only [mul_eq_zero, h₂, false_or]
  tauto

def midpointProjectionEquiv (h₂ : (2 : K) ≠ 0) :
    midpointIncidence K ≃ NonzeroCubicProjection (counterexampleShift K) :=
  (midpointCoordinatesEquiv h₂).subtypeEquiv fun z => by
    change z ∈ midpointIncidence K ↔
      2 * z.2 ≠ 0 ∧ (2 * z.2) ^ 3 -
        (counterexampleShift K).derivative.eval (z.1 + z.2) * (2 * z.2) +
        2 * (counterexampleShift K).eval (z.1 + z.2) = 0
    rw [counterexample_projection_midpoint, mem_midpointIncidence_iff h₂, mul_ne_zero_iff,
      and_iff_right h₂]

end OddTwin.Prop69FiniteFieldMidpoint
