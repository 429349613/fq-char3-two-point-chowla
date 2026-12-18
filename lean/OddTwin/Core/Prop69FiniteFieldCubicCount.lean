module

public import OddTwin.Core.Prop69FiniteFieldMidpoint
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Literal discriminant-complement point counts in the cubic example

The discriminant criterion is proved over the ground field, by a
cleared depressed-cubic identity giving a rational repeated root.
The final counts are for actual coefficient triples, not for the
formal cell count or for an étale cohomology model.
-/

@[expose] public section

open Set Polynomial
open OddTwin.Prop69Incidence OddTwin.Prop69Specialization OddTwin.Prop69FiniteFieldMidpoint

namespace OddTwin.Prop69FiniteFieldCubicCount

variable (K : Type*) [Field K]

abbrev Coeff := K × K × K

def monicData (z : Coeff K) : Cubic K := ⟨1, z.1, z.2.1, z.2.2⟩

noncomputable def monicPoly (z : Coeff K) : K[X] := (monicData K z).toPoly

def coeffs (P : K[X]) : Coeff K := (P.coeff 2, P.coeff 1, P.coeff 0)

def complementCoeffs (z : Coeff K) : Coeff K := (-z.1, 1 - z.2.1, -z.2.2)

def leftDiscriminant : Set (Coeff K) := {z | (monicData K z).discr = 0}

def rightDiscriminant : Set (Coeff K) := complementCoeffs K ⁻¹' leftDiscriminant K

def cubicComplement : Set (Coeff K) := (leftDiscriminant K ∪ rightDiscriminant K)ᶜ

variable {K}

theorem monicPoly_degree (z : Coeff K) : (monicPoly K z).degree = 3 :=
  Cubic.degree_of_a_ne_zero (P := monicData K z) (by simp [monicData])

theorem monicPoly_monicOfDegree (z : Coeff K) : IsMonicOfDegree (monicPoly K z) 3 := by
  rw [isMonicOfDegree_iff]
  exact ⟨(natDegree_eq_of_degree_eq_some (monicPoly_degree z)).le, by
    simp [monicPoly, monicData]⟩

@[simp] theorem coeffs_monicPoly (z : Coeff K) : coeffs K (monicPoly K z) = z := by
  simp [coeffs, monicPoly, monicData]

theorem monicPoly_coeffs {F : K[X]} (hF : IsMonicOfDegree F 3) :
    monicPoly K (coeffs K F) = F := by
  ext n
  by_cases hn : 3 ≤ n
  · exact (monicPoly_monicOfDegree _).coeff_eq hF hn
  · have hn' : n < 3 := by omega
    interval_cases n <;> simp [monicPoly, monicData, coeffs]

theorem monicPoly_complementCoeffs (z : Coeff K) :
    monicPoly K (complementCoeffs K z) = counterexampleShift K - monicPoly K z := by
  simp [monicPoly, monicData, complementCoeffs, Cubic.toPoly, counterexampleShift, map_sub]
  ring

theorem complementCoeffs_involutive : Function.Involutive (complementCoeffs K) := by
  intro z
  ext <;> simp [complementCoeffs]

theorem monicPoly_discr (z : Coeff K) : (monicPoly K z).discr = (monicData K z).discr := by
  rw [discr_of_degree_eq_three (monicPoly_degree z)]
  simp [monicPoly, monicData, Cubic.discr]

private def depressedP (z : Coeff K) : K := 3 * z.2.1 - z.1 ^ 2

private def depressedQ (z : Coeff K) : K := 2 * z.1 ^ 3 - 9 * z.1 * z.2.1 + 27 * z.2.2

private theorem cleared_discr (z : Coeff K) :
    27 * (monicData K z).discr = -(4 * depressedP z ^ 3 + depressedQ z ^ 2) := by
  simp [Cubic.discr, monicData, depressedP, depressedQ]
  ring

private theorem cleared_eval (z : Coeff K) (r : K) :
    27 * (monicPoly K z).eval r =
      (3 * r + z.1) ^ 3 + 3 * depressedP z * (3 * r + z.1) + depressedQ z := by
  simp [monicPoly, monicData, Cubic.toPoly, depressedP, depressedQ]
  ring

private theorem cleared_derivative_eval (z : Coeff K) (r : K) :
    3 * (monicPoly K z).derivative.eval r = (3 * r + z.1) ^ 2 + depressedP z := by
  simp [monicPoly, monicData, Cubic.toPoly, depressedP, derivative_mul]
  ring

/-- The ordinary cubic discriminant vanishes exactly when a repeated
root exists in the ground field. In particular no algebraic closure
assumption or split-cubic hypothesis is needed. -/
theorem monicData_discr_zero_iff (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (z : Coeff K) :
    (monicData K z).discr = 0 ↔ ∃ r : K, RepeatedRootAt (monicPoly K z) r := by
  have h27 : (27 : K) ≠ 0 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num]
    exact pow_ne_zero _ h₃
  let P := depressedP z
  let Q := depressedQ z
  constructor
  · intro hd
    have hdis := cleared_discr z
    rw [hd, mul_zero] at hdis
    change 0 = -(4 * P ^ 3 + Q ^ 2) at hdis
    have hQ : 4 * P ^ 3 + Q ^ 2 = 0 := by linear_combination hdis
    have hV : ∃ v : K, v ^ 2 + P = 0 ∧ v ^ 3 + 3 * P * v + Q = 0 := by
      by_cases hp : P = 0
      · have hQ0 : Q ^ 2 = 0 := by simpa [hp] using hQ
        have hq := sq_eq_zero_iff.mp hQ0
        exact ⟨0, by simp [hp], by simp [hq]⟩
      · let v := -Q / (2 * P)
        have h2P : 2 * P ≠ 0 := mul_ne_zero h₂ hp
        have hv : (2 * P) * v = -Q :=
          (mul_comm _ _).trans (div_mul_cancel₀ _ h2P)
        have hv₂ : v ^ 2 + P = 0 := by
          apply mul_left_cancel₀ (pow_ne_zero 2 h2P)
          rw [mul_zero]
          calc
            _ = ((2 * P) * v) ^ 2 + 4 * P ^ 3 := by ring
            _ = 0 := by rw [hv]; linear_combination hQ
        refine ⟨v, hv₂, ?_⟩
        linear_combination v * hv₂ + hv
    obtain ⟨v, hv₁, hv₂⟩ := hV
    let r := (v - z.1) / 3
    have hr : 3 * r + z.1 = v := by
      unfold r
      rw [mul_comm, div_mul_cancel₀ _ h₃, sub_add_cancel]
    refine ⟨r, ?_, ?_⟩
    · refine (mul_eq_zero.mp ?_).resolve_left h27
      rw [cleared_eval, hr]
      exact hv₂
    · refine (mul_eq_zero.mp ?_).resolve_left h₃
      rw [cleared_derivative_eval, hr]
      exact hv₁
  · rintro ⟨r, he, hde⟩
    let v := 3 * r + z.1
    have h₁ : v ^ 2 + P = 0 := by
      rw [← cleared_derivative_eval z r, hde, mul_zero]
    have h₂' : v ^ 3 + 3 * P * v + Q = 0 := by
      rw [← cleared_eval z r, he, mul_zero]
    have hp : P = -v ^ 2 := by linear_combination h₁
    have hq : Q = 2 * v ^ 3 := by linear_combination h₂' - 3 * v * h₁
    refine (mul_eq_zero.mp ?_).resolve_left h27
    rw [cleared_discr]
    change -(4 * P ^ 3 + Q ^ 2) = 0
    rw [hp, hq]
    ring

/-- The literal coefficient triple transported to an arbitrary field extension. -/
def mapCoeffs {L : Type*} [Field L] (g : K →+* L) (z : Coeff K) : Coeff L :=
  (g z.1, g z.2.1, g z.2.2)

theorem monicPoly_mapCoeffs {L : Type*} [Field L] (g : K →+* L) (z : Coeff K) :
    monicPoly L (mapCoeffs g z) = (monicPoly K z).map g := by
  have he : monicData L (mapCoeffs g z) = (monicData K z).map g := by
    simp [monicData, mapCoeffs, Cubic.map]
  exact congrArg Cubic.toPoly he |>.trans Cubic.map_toPoly

/-- In characteristic different from two and three a repeated
root in any field extension comes from the ground field. -/
theorem monicPoly_repeatedRoot_descends {L : Type*} [Field L] (g : K →+* L)
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (z : Coeff K) {r : L}
    (hr : RepeatedRootAt ((monicPoly K z).map g) r) :
    ∃ x : K, g x = r ∧ RepeatedRootAt (monicPoly K z) x := by
  have hn (n : ℕ) : g (n : K) = (n : L) := map_natCast g n
  have hl₂ : (2 : L) ≠ 0 := fun h => h₂ (g.injective ((hn 2).trans (h.trans (map_zero g).symm)))
  have hl₃ : (3 : L) ≠ 0 := fun h => h₃ (g.injective ((hn 3).trans (h.trans (map_zero g).symm)))
  have he := monicPoly_mapCoeffs g z
  have hd := (monicData_discr_zero_iff hl₂ hl₃ (mapCoeffs g z)).2 ⟨r, he.symm ▸ hr⟩
  have hdk : (monicData K z).discr = 0 := by
    apply g.injective
    simpa [Cubic.discr, monicData, mapCoeffs, show g (4 : K) = 4 from hn 4,
      show g (27 : K) = 27 from hn 27, show g (18 : K) = 18 from hn 18] using hd
  obtain ⟨x, hx⟩ := (monicData_discr_zero_iff h₂ h₃ z).1 hdk
  have hxL : RepeatedRootAt ((monicPoly K z).map g) (g x) := by
    constructor
    · rw [eval_map_apply, hx.1, map_zero]
    · rw [derivative_map, eval_map_apply, hx.2, map_zero]
  have hg : g x = r := repeatedRoot_unique_of_monic_cubic
    (he ▸ monicPoly_monicOfDegree (mapCoeffs g z)) hxL hr
  exact ⟨x, hg, hx⟩

theorem mem_leftDiscriminant_iff (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (z : Coeff K) :
    z ∈ leftDiscriminant K ↔ ∃ r : K, RepeatedRootAt (monicPoly K z) r :=
  monicData_discr_zero_iff h₂ h₃ z

theorem mem_rightDiscriminant_iff (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (z : Coeff K) :
    z ∈ rightDiscriminant K ↔
      ∃ r : K, RepeatedRootAt (counterexampleShift K - monicPoly K z) r := by
  change complementCoeffs K z ∈ leftDiscriminant K ↔ _
  rw [mem_leftDiscriminant_iff h₂ h₃, monicPoly_complementCoeffs]

theorem mem_cubicComplement_iff (z : Coeff K) :
    z ∈ cubicComplement K ↔
      (monicPoly K z).discr ≠ 0 ∧ (counterexampleShift K - monicPoly K z).discr ≠ 0 := by
  change ¬ ((monicData K z).discr = 0 ∨ (monicData K (complementCoeffs K z)).discr = 0) ↔ _
  rw [not_or, ← monicPoly_discr, ← monicPoly_discr, monicPoly_complementCoeffs]

def repeatParam (z : K × K) : Coeff K :=
  (z.2 - 2 * z.1, z.1 ^ 2 - 2 * z.1 * z.2, z.1 ^ 2 * z.2)

theorem coeffs_repeatedCubic (r c : K) : coeffs K (repeatedCubic r c) = repeatParam (r, c) := by
  obtain ⟨h₂, h₁, h₀⟩ := repeatedCubic_coeffs r c
  exact Prod.ext h₂ (Prod.ext h₁ h₀)

theorem repeatParam_injective : Function.Injective (repeatParam (K := K)) := by
  intro z w he
  have h : repeatedCubic z.1 z.2 = repeatedCubic w.1 w.2 := by
    rw [← monicPoly_coeffs (repeatedCubic_isMonicOfDegree z.1 z.2),
      ← monicPoly_coeffs (repeatedCubic_isMonicOfDegree w.1 w.2),
      coeffs_repeatedCubic, coeffs_repeatedCubic]
    exact congrArg (monicPoly K) he
  have hr : z.1 = w.1 := repeatedRoot_unique_of_monic_cubic (repeatedCubic_isMonicOfDegree _ _)
    (repeatedCubic_has_repeated_root _ _) (h.symm ▸ repeatedCubic_has_repeated_root w.1 w.2)
  have hc := congrArg (fun p : Coeff K => p.1) he
  change z.2 - 2 * z.1 = w.2 - 2 * w.1 at hc
  exact Prod.ext hr (by linear_combination hc + 2 * hr)

/-- Each actual single discriminant has one and only one chart
point in \(K^2\). -/
noncomputable def leftDiscriminantEquiv (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    (K × K) ≃ leftDiscriminant K := by
  let f (z : K × K) : leftDiscriminant K :=
    ⟨repeatParam z, (mem_leftDiscriminant_iff h₂ h₃ _).2 ⟨z.1, by
      rw [← coeffs_repeatedCubic z.1 z.2, monicPoly_coeffs (repeatedCubic_isMonicOfDegree _ _)]
      exact repeatedCubic_has_repeated_root _ _⟩⟩
  apply Equiv.ofBijective f
  refine ⟨fun _ _ he => repeatParam_injective (congrArg Subtype.val he), ?_⟩
  intro z
  obtain ⟨r, hr⟩ := (mem_leftDiscriminant_iff h₂ h₃ z.val).1 z.property
  obtain ⟨c, hc⟩ := exists_eq_repeatedCubic (monicPoly_monicOfDegree _) hr
  refine ⟨(r, c), Subtype.ext ?_⟩
  change repeatParam (r, c) = z.val
  rw [← coeffs_repeatedCubic, ← hc, coeffs_monicPoly]

def rightDiscriminantEquivLeft : rightDiscriminant K ≃ leftDiscriminant K where
  toFun z := ⟨complementCoeffs K z.val, z.property⟩
  invFun z := ⟨complementCoeffs K z.val, by
    change complementCoeffs K (complementCoeffs K z.val) ∈ leftDiscriminant K
    rw [complementCoeffs_involutive]
    exact z.property⟩
  left_inv z := Subtype.ext (complementCoeffs_involutive z.val)
  right_inv z := Subtype.ext (complementCoeffs_involutive z.val)

/-- The actual coefficient intersection and the unmarked polynomial
incidence are inverse under the literal coefficient correspondence. -/
noncomputable def coeffIncidenceEquiv (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    (leftDiscriminant K ∩ rightDiscriminant K : Set (Coeff K)) ≃
      RepeatedCubicIncidence (counterexampleShift K) where
  toFun z := ⟨monicPoly K z.val, monicPoly_monicOfDegree _,
    cubicShift_sub_isMonicOfDegree counterexampleShift_isCubicShift (monicPoly_monicOfDegree _),
    (mem_leftDiscriminant_iff h₂ h₃ _).1 z.property.1,
    (mem_rightDiscriminant_iff h₂ h₃ _).1 z.property.2⟩
  invFun z := ⟨coeffs K z.val, by
    constructor
    · rw [mem_leftDiscriminant_iff h₂ h₃, monicPoly_coeffs z.property.1]
      exact z.property.2.2.1
    · rw [mem_rightDiscriminant_iff h₂ h₃, monicPoly_coeffs z.property.1]
      exact z.property.2.2.2⟩
  left_inv z := Subtype.ext (coeffs_monicPoly z.val)
  right_inv z := Subtype.ext (monicPoly_coeffs z.property.1)

section Counts

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem leftDiscriminant_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    ((leftDiscriminant K).ncard : ℤ) = (Fintype.card K : ℤ) ^ 2 := by
  rw [← Nat.card_coe_set_eq,
    ← Nat.card_congr (leftDiscriminantEquiv (Ring.two_ne_zero h₂) (three_ne_zero_of_char h₃)),
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul, pow_two]

omit [DecidableEq K] in
theorem rightDiscriminant_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    ((rightDiscriminant K).ncard : ℤ) = (Fintype.card K : ℤ) ^ 2 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (rightDiscriminantEquivLeft (K := K)),
    Nat.card_coe_set_eq, leftDiscriminant_count h₂ h₃]

theorem coeffIntersection_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (((leftDiscriminant K ∩ rightDiscriminant K).ncard : ℕ) : ℤ) =
      2 * (Fintype.card K : ℤ) - 3 - quadraticChar K 3 - quadraticChar K (-2) -
        quadraticChar K 6 := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (coeffIncidenceEquiv (Ring.two_ne_zero h₂) (three_ne_zero_of_char h₃)),
    ← Nat.card_congr (counterexampleIncidenceEquiv (K := K)),
    ← Nat.card_congr (midpointProjectionEquiv (Ring.two_ne_zero h₂)),
    Nat.card_coe_set_eq, midpointIncidence_count h₂ h₃]

/-- Exact unsigned point count, stated in the integers so no
truncating subtraction is hidden when using a quadratic character. -/
theorem cubicComplement_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    ((cubicComplement K).ncard : ℤ) =
      (Fintype.card K : ℤ) ^ 3 - 2 * (Fintype.card K : ℤ) ^ 2 + 2 * (Fintype.card K : ℤ) - 3 -
        quadraticChar K 3 - quadraticChar K (-2) - quadraticChar K 6 := by
  have ha := congrArg (fun n : ℕ => (n : ℤ))
    (ncard_compl_add_ncard (leftDiscriminant K ∪ rightDiscriminant K))
  have hb := congrArg (fun n : ℕ => (n : ℤ))
    (ncard_union_add_ncard_inter (leftDiscriminant K) (rightDiscriminant K))
  rw [Nat.cast_add, Nat.cast_add, coeffIntersection_count h₂ h₃,
    leftDiscriminant_count h₂ h₃, rightDiscriminant_count h₂ h₃] at hb
  rw [Nat.cast_add, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul,
    Nat.cast_mul] at ha
  change ((cubicComplement K).ncard : ℤ) +
    (((leftDiscriminant K ∪ rightDiscriminant K).ncard : ℕ) : ℤ) =
      (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) * (Fintype.card K : ℤ)) at ha
  linear_combination ha - hb

/-- The characteristic-at-least-five specialization for all finite fields,
not only the prime fields. -/
theorem cubicComplement_count_of_char_ge_five (hK : 5 ≤ ringChar K) :
    ((cubicComplement K).ncard : ℤ) =
      (Fintype.card K : ℤ) ^ 3 - 2 * (Fintype.card K : ℤ) ^ 2 + 2 * (Fintype.card K : ℤ) - 3 -
        quadraticChar K 3 - quadraticChar K (-2) - quadraticChar K 6 :=
  cubicComplement_count (by omega) (by omega)

end Counts

section PrimeExamples

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem cubicComplement_ZMod5 : (cubicComplement (ZMod 5)).ncard = 83 := by
  have h₂ : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h₃ : ringChar (ZMod 5) ≠ 3 := by rw [ZMod.ringChar_zmod_n]; decide
  have χ₃ : quadraticChar (ZMod 5) 3 = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := 3) (by decide), ZMod.card]
    decide
  have chi_neg_two : quadraticChar (ZMod 5) (-2) = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := -2) (by decide), ZMod.card]
    decide
  have χ₆ : quadraticChar (ZMod 5) 6 = 1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := 6) (by decide), ZMod.card]
    decide
  have h := cubicComplement_count h₂ h₃
  rw [ZMod.card, χ₃, chi_neg_two, χ₆] at h
  norm_num at h
  omega

theorem cubicComplement_ZMod7 : (cubicComplement (ZMod 7)).ncard = 259 := by
  have h₂ : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h₃ : ringChar (ZMod 7) ≠ 3 := by rw [ZMod.ringChar_zmod_n]; decide
  have χ₃ : quadraticChar (ZMod 7) 3 = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := 3) (by decide), ZMod.card]
    decide
  have chi_neg_two : quadraticChar (ZMod 7) (-2) = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := -2) (by decide), ZMod.card]
    decide
  have χ₆ : quadraticChar (ZMod 7) 6 = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := 6) (by decide), ZMod.card]
    decide
  have h := cubicComplement_count h₂ h₃
  rw [ZMod.card, χ₃, chi_neg_two, χ₆] at h
  norm_num at h
  omega

end PrimeExamples

end OddTwin.Prop69FiniteFieldCubicCount
