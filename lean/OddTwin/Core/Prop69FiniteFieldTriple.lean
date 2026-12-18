module

public import OddTwin.Core.Prop69FiniteFieldCubicCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal triple-root strata of the finite-field cubic shift. -/

@[expose] public section

open Set Polynomial
open OddTwin.Prop69Specialization OddTwin.Prop69FiniteFieldMidpoint OddTwin.Prop69FiniteFieldCubicCount

namespace OddTwin.Prop69FiniteFieldTriple

variable {K : Type*} [Field K]

def tripleParam (r : K) : Coeff K := (-3 * r, 3 * r ^ 2, -r ^ 3)

def tripleLocus (K : Type*) [Field K] : Set (Coeff K) := range (tripleParam (K := K))

def rightTripleLocus (K : Type*) [Field K] : Set (Coeff K) := complementCoeffs K ⁻¹' tripleLocus K

theorem monicPoly_tripleParam (r : K) :
    monicPoly K (tripleParam r) = (X - C r) ^ 3 := by
  simp only [monicPoly, monicData, tripleParam, Cubic.toPoly, C_1, one_mul, C_neg, C_mul,
    C_pow, C_ofNat]
  ring

theorem tripleParam_injective (h₃ : (3 : K) ≠ 0) : Function.Injective (tripleParam (K := K)) := by
  intro r s h
  have he := congrArg (fun c : Coeff K => c.1) h
  change -3 * r = -3 * s at he
  exact mul_left_cancel₀ (neg_ne_zero.mpr h₃) he

theorem triple_preimage_count (h₃ : (3 : K) ≠ 0) (S : Set (Coeff K)) :
    (tripleLocus K ∩ S).ncard = ((tripleParam (K := K)) ⁻¹' S).ncard := by
  have he : tripleLocus K ∩ S = tripleParam '' (tripleParam ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨⟨r, rfl⟩, h⟩
      exact ⟨r, h, rfl⟩
    · rintro ⟨r, h, rfl⟩
      exact ⟨mem_range_self r, h⟩
  rw [he, ncard_image_of_injective _ (tripleParam_injective h₃)]

theorem tripleLocus_count [Fintype K] (h₃ : ringChar K ≠ 3) :
    (tripleLocus K).ncard = Fintype.card K := by
  rw [show tripleLocus K = tripleLocus K ∩ univ by simp,
    triple_preimage_count (three_ne_zero_of_char h₃), preimage_univ, ncard_univ, Nat.card_eq_fintype_card]

theorem tripleParam_rightDiscriminant_iff (r : K) :
    tripleParam r ∈ rightDiscriminant K ↔ 6 * r ^ 2 - 1 = 0 ∨ 3 * r ^ 2 + 4 = 0 := by
  change (monicData K (complementCoeffs K (tripleParam r))).discr = 0 ↔ _
  rw [← monicPoly_discr, monicPoly_complementCoeffs, monicPoly_tripleParam,
    counterexampleShift, OddTwin.Prop69AlgebraCert.cubic_triple_root_discriminant, mul_eq_zero, neg_eq_zero, sq_eq_zero_iff]

theorem triplePair_sum_iff (h₃ : (3 : K) ≠ 0) (r s : K) :
    (X - C r) ^ 3 + (X - C s) ^ 3 = counterexampleShift K ↔
      s = -r ∧ 6 * r ^ 2 = 1 := by
  have hc (x : K) : coeffs K ((X - C x) ^ 3) = tripleParam x := by
    rw [← monicPoly_tripleParam, coeffs_monicPoly]
  have hC₂ (x : K) : ((X - C x) ^ 3).coeff 2 = -3 * x :=
    congrArg (fun z : Coeff K => z.1) (hc x)
  have hC₁ (x : K) : ((X - C x) ^ 3).coeff 1 = 3 * x ^ 2 :=
    congrArg (fun z : Coeff K => z.2.1) (hc x)
  have hH₂ : (counterexampleShift K).coeff 2 = 0 := by
    unfold counterexampleShift
    rw [← C_ofNat]
    norm_num [coeff_add, coeff_C_mul_X_pow, coeff_X]
  have hH₁ : (counterexampleShift K).coeff 1 = 1 := by
    unfold counterexampleShift
    rw [← C_ofNat]
    norm_num [coeff_add, coeff_C_mul_X_pow, coeff_X]
  constructor
  · intro h
    have hc₂ := congrArg (fun F : K[X] => F.coeff 2) h
    rw [coeff_add, hC₂, hC₂, hH₂] at hc₂
    have hsum : 3 * (s + r) = 0 := by linear_combination -hc₂
    have hs : s = -r := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left h₃)
    have hc₁ := congrArg (fun F : K[X] => F.coeff 1) h
    rw [coeff_add, hC₁, hC₁, hs, hH₁] at hc₁
    exact ⟨hs, by linear_combination hc₁⟩
  · rintro ⟨hs, hr⟩
    rw [hs]
    have h : (X - C r) ^ 3 + (X - C (-r)) ^ 3 = 2 * X ^ 3 + C (6 * r ^ 2) * X := by
      simp only [C_neg, C_mul, C_pow, C_ofNat]
      ring
    rw [h, hr]
    simp [counterexampleShift]

theorem tripleParam_rightTriple_iff (h₃ : (3 : K) ≠ 0) (r : K) :
    tripleParam r ∈ rightTripleLocus K ↔ 6 * r ^ 2 = 1 := by
  change complementCoeffs K (tripleParam r) ∈ range (tripleParam (K := K)) ↔ _
  constructor
  · rintro ⟨s, hs⟩
    have hc := congrArg (monicPoly K) hs
    rw [monicPoly_complementCoeffs, monicPoly_tripleParam, monicPoly_tripleParam] at hc
    have he : (X - C r) ^ 3 + (X - C s) ^ 3 = counterexampleShift K := by
      linear_combination hc
    exact ((triplePair_sum_iff h₃ r s).mp he).2
  · intro hr
    refine ⟨-r, ?_⟩
    have h := (triplePair_sum_iff h₃ r (-r)).mpr ⟨rfl, hr⟩
    have hp : monicPoly K (tripleParam (-r)) =
        monicPoly K (complementCoeffs K (tripleParam r)) := by
      rw [monicPoly_complementCoeffs, monicPoly_tripleParam, monicPoly_tripleParam]
      linear_combination h
    have he := congrArg (coeffs K) hp
    simpa using he

private theorem scale_six {x : K} (h₆ : (6 : K) ≠ 0) :
    6 * x ^ 2 = 1 ↔ x ^ 2 = 1 / 6 := by
  rw [eq_div_iff h₆, mul_comm]

theorem tripleTriple_count [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (((tripleLocus K ∩ rightTripleLocus K).ncard : ℕ) : ℤ) = 1 + quadraticChar K 6 := by
  have h6 := six_ne_zero_of_char h₂ h₃
  have he : (tripleParam (K := K)) ⁻¹' rightTripleLocus K = squareRoots K (1 / 6) := by
    ext r
    change tripleParam r ∈ rightTripleLocus K ↔ r ^ 2 = 1 / 6
    rw [tripleParam_rightTriple_iff (three_ne_zero_of_char h₃), scale_six h6]
  rw [triple_preimage_count (three_ne_zero_of_char h₃), he, squareRoots_count h₂]
  have hscale : (1 / 6 : K) = 6 * (1 / 6 : K) ^ 2 := by field_simp
  rw [hscale, map_mul, quadraticChar_sq_one' (div_ne_zero one_ne_zero h6), mul_one, add_comm]

theorem tripleDiscriminant_count [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (((tripleLocus K ∩ rightDiscriminant K).ncard : ℕ) : ℤ) =
      2 + quadraticChar K 6 + quadraticChar K (-3) := by
  have h3 := three_ne_zero_of_char h₃
  have h6 := six_ne_zero_of_char h₂ h₃
  have hA : (6 : K) * (1 / 6 : K) = 1 := by field_simp
  have hB : (3 : K) * (-(4 / 3 : K)) = -4 := by field_simp
  have he : (tripleParam (K := K)) ⁻¹' rightDiscriminant K =
      squareRoots K (1 / 6) ∪ squareRoots K (-(4 / 3)) := by
    ext r
    change tripleParam r ∈ rightDiscriminant K ↔ r ^ 2 = 1 / 6 ∨ r ^ 2 = -(4 / 3)
    rw [tripleParam_rightDiscriminant_iff]
    have ha : 6 * r ^ 2 - 1 = 0 ↔ r ^ 2 = 1 / 6 := sub_eq_zero.trans (scale_six h6)
    have hb : 3 * r ^ 2 + 4 = 0 ↔ r ^ 2 = -(4 / 3 : K) := by
      constructor
      · intro h
        apply mul_left_cancel₀ h3
        rw [hB]
        linear_combination h
      · intro h
        have hh := congrArg ((3 : K) * ·) h
        rw [hB] at hh
        linear_combination hh
    rw [ha, hb]
  have hdis : Disjoint (squareRoots K (1 / 6)) (squareRoots K (-(4 / 3))) := by
    rw [disjoint_left]
    intro r ha hb
    have ha' : r ^ 2 = (1 / 6 : K) := ha
    have hb' : r ^ 2 = -(4 / 3 : K) := hb
    have hh := congrArg ((6 : K) * ·) (ha'.symm.trans hb')
    rw [hA] at hh
    have hh' : (6 : K) * (-(4 / 3 : K)) = -8 := by linear_combination 2 * hB
    rw [hh'] at hh
    have h9 : (3 : K) ^ 2 = 0 := by linear_combination hh
    exact (pow_ne_zero _ h3) h9
  have hscope₁ : quadraticChar K (1 / 6) = quadraticChar K 6 := by
    have hs : (1 / 6 : K) = 6 * (1 / 6 : K) ^ 2 := by field_simp
    rw [hs, map_mul, quadraticChar_sq_one' (div_ne_zero one_ne_zero h6), mul_one]
  have hscope₂ : quadraticChar K (-(4 / 3)) = quadraticChar K (-3) := by
    have hs : -(4 / 3 : K) = -3 * (2 / 3 : K) ^ 2 := by field_simp [h3]; ring
    rw [hs, map_mul, quadraticChar_sq_one' (div_ne_zero (Ring.two_ne_zero h₂) h3), mul_one]
  rw [triple_preimage_count h3, he, ncard_union_eq hdis, Nat.cast_add,
    squareRoots_count h₂, squareRoots_count h₂, hscope₁, hscope₂]
  ring

theorem discriminantTriple_count [Fintype K] [DecidableEq K]
    (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (((leftDiscriminant K ∩ rightTripleLocus K).ncard : ℕ) : ℤ) =
      2 + quadraticChar K 6 + quadraticChar K (-3) := by
  let e : Coeff K ≃ Coeff K := (complementCoeffs_involutive (K := K)).toPerm
  let E : (leftDiscriminant K ∩ rightTripleLocus K : Set (Coeff K)) ≃
      (tripleLocus K ∩ rightDiscriminant K : Set (Coeff K)) :=
    e.subtypeEquiv (fun x => by
      change (x ∈ leftDiscriminant K ∧ complementCoeffs K x ∈ tripleLocus K) ↔
        (complementCoeffs K x ∈ tripleLocus K ∧
          complementCoeffs K (complementCoeffs K x) ∈ leftDiscriminant K)
      rw [complementCoeffs_involutive]
      exact and_comm)
  rw [← Nat.card_coe_set_eq, Nat.card_congr E, Nat.card_coe_set_eq, tripleDiscriminant_count h₂ h₃]

end OddTwin.Prop69FiniteFieldTriple
