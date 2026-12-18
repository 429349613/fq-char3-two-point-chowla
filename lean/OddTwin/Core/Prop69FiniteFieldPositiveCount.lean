module

public import OddTwin.Core.Prop69FiniteFieldPositiveFactors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact finite-field point count at positive bidegree

The factorizations kept here have two monic linear factors and two
squarefree monic quadratic factors with sum of products equal to the
actual shift. The proof counts rational marks, not geometric pairs
of roots and not an étale Euler characteristic.
-/

@[expose] public section

open Set Polynomial
open OddTwin.Prop69Incidence OddTwin.Prop69Specialization
open OddTwin.Prop69FiniteFieldMidpoint OddTwin.Prop69FiniteFieldCubicCount
open OddTwin.Prop69FiniteFieldPositiveFactors

namespace OddTwin.Prop69FiniteFieldPositiveCount

variable {K : Type*} [Field K]

abbrev MarkedCoeff (K : Type*) := Coeff K × K × K

def rawMarks (K : Type*) [Field K] : Set (MarkedCoeff K) :=
  {m | (monicPoly K m.1).eval m.2.1 = 0 ∧
    (counterexampleShift K - monicPoly K m.1).eval m.2.2 = 0}

def badLeftMarks (K : Type*) [Field K] : Set (MarkedCoeff K) :=
  {m | m ∈ rawMarks K ∧ badRoot (monicPoly K m.1) m.2.1}

def badRightMarks (K : Type*) [Field K] : Set (MarkedCoeff K) :=
  {m | m ∈ rawMarks K ∧ badRoot (counterexampleShift K - monicPoly K m.1) m.2.2}

def goodMarks (K : Type*) [Field K] : Set (MarkedCoeff K) :=
  rawMarks K \ (badLeftMarks K ∪ badRightMarks K)

/-- Actual factorizations. The first pair specifies the roots of the
two monic linear factors, so the factors themselves are \(X-Cx\) and
\(X-Cy\). The quadratic factors need not split over the ground field. -/
def PositiveFactorizations (K : Type*) [Field K] :=
  {w : (K × K) × K[X] × K[X] // IsMonicOfDegree w.2.1 2 ∧ IsMonicOfDegree w.2.2 2 ∧
    Squarefree w.2.1 ∧ Squarefree w.2.2 ∧
    (X - C w.1.1) * w.2.1 + (X - C w.1.2) * w.2.2 = counterexampleShift K}

theorem linearQuadratic_monic (x : K) {Q : K[X]} (hQ : IsMonicOfDegree Q 2) :
    IsMonicOfDegree ((X - C x) * Q) 3 :=
  (show IsMonicOfDegree (X - C x) 1 from ⟨natDegree_X_sub_C x, monic_X_sub_C x⟩).mul hQ

theorem eval_linearQuadratic (x s u v : K) :
    ((X - C x) * monicQuadratic (u, v)).eval s = (s - x) * (v + (s ^ 2 + u * s)) := by
  rw [eval_mul, eval_sub, eval_X, eval_C, monicQuadratic_eval]
  ring

def rawOffset (p : K × K) (u : K) : K := p.2 ^ 2 + u * p.2

noncomputable def rawParamToMark (p : markEquation (counterexampleShift K) 1 rawOffset) :
    rawMarks K := by
  let F := (X - C p.val.1.1) * monicQuadratic p.val.2
  let c := coeffs K F
  have hF : IsMonicOfDegree F 3 := linearQuadratic_monic _ (monicQuadratic_monicOfDegree _)
  have hc : monicPoly K c = F := monicPoly_coeffs hF
  refine ⟨(c, p.val.1), ?_, ?_⟩
  · change (monicPoly K c).eval p.val.1.1 = 0
    rw [hc]
    simp [F]
  · change (counterexampleShift K - monicPoly K c).eval p.val.1.2 = 0
    rw [hc, eval_sub, sub_eq_zero]
    change (counterexampleShift K).eval p.val.1.2 =
      ((X - C p.val.1.1) * monicQuadratic (p.val.2.1, p.val.2.2)).eval p.val.1.2
    rw [eval_linearQuadratic]
    have h := p.property
    change (p.val.1.2 - p.val.1.1) ^ 1 * (p.val.2.2 + rawOffset p.val.1 p.val.2.1) = _ at h
    simpa only [pow_one, rawOffset] using h.symm

/-- Count all pairs of rational root marks before rejecting cofactors. -/
noncomputable def rawMarksEquiv :
    markEquation (counterexampleShift K) 1 rawOffset ≃ rawMarks K := by
  apply Equiv.ofBijective rawParamToMark
  constructor
  · intro p q hpq
    have he := congrArg Subtype.val hpq
    have hrs := congrArg (fun w : MarkedCoeff K => w.2) he
    change p.val.1 = q.val.1 at hrs
    have hc := congrArg (fun w : MarkedCoeff K => w.1) he
    change coeffs K ((X - C p.val.1.1) * monicQuadratic p.val.2) =
      coeffs K ((X - C q.val.1.1) * monicQuadratic q.val.2) at hc
    have hf := congrArg (monicPoly K) hc
    rw [monicPoly_coeffs (linearQuadratic_monic _ (monicQuadratic_monicOfDegree _)),
      monicPoly_coeffs (linearQuadratic_monic _ (monicQuadratic_monicOfDegree _))] at hf
    have hr := (Prod.mk.inj hrs).1
    rw [hr] at hf
    have hq := mul_left_cancel₀ (X_sub_C_ne_zero _) hf
    have huv := congrArg quadraticCoeffs hq
    simp only [quadraticCoeffs_monicQuadratic] at huv
    exact Subtype.ext (Prod.ext hrs huv)
  · intro m
    obtain ⟨Q, hQ, hF⟩ := cubic_root_cofactor (monicPoly_monicOfDegree m.val.1) m.property.1
    refine ⟨⟨(m.val.2, quadraticCoeffs Q), ?_⟩, Subtype.ext ?_⟩
    · have hG := m.property.2
      change (counterexampleShift K - monicPoly K m.val.1).eval m.val.2.2 = 0 at hG
      rw [eval_sub, sub_eq_zero, hF, ← monicQuadratic_quadraticCoeffs hQ, eval_linearQuadratic] at hG
      change (m.val.2.2 - m.val.2.1) ^ 1 *
        ((quadraticCoeffs Q).2 + rawOffset m.val.2 (quadraticCoeffs Q).1) = _
      rw [pow_one]
      exact hG.symm
    · change (coeffs K ((X - C m.val.2.1) * monicQuadratic (quadraticCoeffs Q)), m.val.2) = m.val
      rw [monicQuadratic_quadraticCoeffs hQ, ← hF, coeffs_monicPoly]

def badOffset (p : K × K) (_ : Unit) : K := p.2

noncomputable def badParamToMark (p : markEquation (counterexampleShift K) 2 badOffset) :
    badLeftMarks K := by
  let c := repeatParam (p.val.1.1, p.val.2.2)
  have hF : monicPoly K c = repeatedCubic p.val.1.1 p.val.2.2 := by
    change monicPoly K (repeatParam (p.val.1.1, p.val.2.2)) = _
    rw [← coeffs_repeatedCubic, monicPoly_coeffs (repeatedCubic_isMonicOfDegree _ _)]
  have hr : badRoot (monicPoly K c) (-p.val.2.2) := ⟨p.val.1.1, by simpa only [neg_neg] using hF⟩
  refine ⟨(c, -p.val.2.2, p.val.1.2), ⟨badRoot_isRoot hr, ?_⟩, hr⟩
  change (counterexampleShift K - monicPoly K c).eval p.val.1.2 = 0
  rw [eval_sub, sub_eq_zero, hF, repeatedCubic_eval]
  have h := p.property
  change (p.val.1.2 - p.val.1.1) ^ 2 * (p.val.2.2 + p.val.1.2) =
    (counterexampleShift K).eval p.val.1.2 at h
  rw [add_comm]
  exact h.symm

/-- A rejected left mark is specified by its unique repeated root and
the actual right rational root. -/
noncomputable def badLeftMarksEquiv :
    markEquation (counterexampleShift K) 2 badOffset ≃ badLeftMarks K := by
  apply Equiv.ofBijective badParamToMark
  constructor
  · intro p q he
    have hv := congrArg Subtype.val he
    have hc := congrArg (fun w : MarkedCoeff K => w.1) hv
    change repeatParam (p.val.1.1, p.val.2.2) = repeatParam (q.val.1.1, q.val.2.2) at hc
    have hrs := repeatParam_injective hc
    have hs := congrArg (fun w : MarkedCoeff K => w.2.2) hv
    change p.val.1.2 = q.val.1.2 at hs
    have hr₁ : p.val.1.1 = q.val.1.1 := (Prod.mk.inj hrs).1
    have hc₂ : p.val.2.2 = q.val.2.2 := (Prod.mk.inj hrs).2
    exact Subtype.ext (Prod.ext (Prod.ext hr₁ hs) (Prod.ext (Subsingleton.elim _ _) hc₂))
  · intro m
    obtain ⟨r, hr⟩ := m.property.2
    refine ⟨⟨((r, m.val.2.2), (), -m.val.2.1), ?_⟩, Subtype.ext ?_⟩
    · have h := m.property.1.2
      change (counterexampleShift K - monicPoly K m.val.1).eval m.val.2.2 = 0 at h
      rw [eval_sub, sub_eq_zero, hr, repeatedCubic_eval] at h
      change (m.val.2.2 - r) ^ 2 * (-m.val.2.1 + m.val.2.2) = _
      rw [add_comm]
      exact h.symm
    · change (repeatParam (r, -m.val.2.1), -(-m.val.2.1), m.val.2.2) = m.val
      rw [← coeffs_repeatedCubic, ← hr, coeffs_monicPoly, neg_neg]

def swapMark (m : MarkedCoeff K) : MarkedCoeff K :=
  (complementCoeffs K m.1, m.2.2, m.2.1)

theorem swapMark_involutive : Function.Involutive (swapMark (K := K)) := by
  intro m
  exact Prod.ext (complementCoeffs_involutive m.1) (Prod.ext rfl rfl)

theorem rawMarks_swap_iff (m : MarkedCoeff K) : swapMark m ∈ rawMarks K ↔ m ∈ rawMarks K := by
  change ((monicPoly K (complementCoeffs K m.1)).eval m.2.2 = 0 ∧
      (counterexampleShift K - monicPoly K (complementCoeffs K m.1)).eval m.2.1 = 0) ↔
    ((monicPoly K m.1).eval m.2.1 = 0 ∧ (counterexampleShift K - monicPoly K m.1).eval m.2.2 = 0)
  rw [monicPoly_complementCoeffs, sub_sub_cancel]
  exact and_comm

def badRightMarksEquivLeft : badRightMarks K ≃ badLeftMarks K :=
  swapMark_involutive.toPerm.subtypeEquiv fun m => by
    change m ∈ rawMarks K ∧ badRoot (counterexampleShift K - monicPoly K m.1) m.2.2 ↔
      swapMark m ∈ rawMarks K ∧ badRoot (monicPoly K (complementCoeffs K m.1)) m.2.2
    rw [rawMarks_swap_iff, monicPoly_complementCoeffs]

/-- If both marks are rejected, forgetting the marks is a bijection
onto the literal two-discriminant intersection. -/
noncomputable def bothBadMarksEquiv (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    (badLeftMarks K ∩ badRightMarks K : Set (MarkedCoeff K)) ≃
      (leftDiscriminant K ∩ rightDiscriminant K : Set (Coeff K)) := by
  let f (m : (badLeftMarks K ∩ badRightMarks K : Set (MarkedCoeff K))) :
      (leftDiscriminant K ∩ rightDiscriminant K : Set (Coeff K)) :=
    ⟨m.val.1, (mem_leftDiscriminant_iff h₂ h₃ _).2 (badRoot_repeated m.property.1.2),
      (mem_rightDiscriminant_iff h₂ h₃ _).2 (badRoot_repeated m.property.2.2)⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q e
    have he : p.val.1 = q.val.1 := congrArg Subtype.val e
    have hl : badRoot (monicPoly K p.val.1) q.val.2.1 := he.symm ▸ q.property.1.2
    have hr : badRoot (counterexampleShift K - monicPoly K p.val.1) q.val.2.2 :=
      he.symm ▸ q.property.2.2
    exact Subtype.ext (Prod.ext he
      (Prod.ext (badRoot_unique p.property.1.2 hl) (badRoot_unique p.property.2.2 hr)))
  · intro c
    obtain ⟨r, hr⟩ := repeated_has_badRoot (monicPoly_monicOfDegree c.val)
      ((mem_leftDiscriminant_iff h₂ h₃ _).1 c.property.1)
    obtain ⟨s, hs⟩ := repeated_has_badRoot
      (cubicShift_sub_isMonicOfDegree counterexampleShift_isCubicShift (monicPoly_monicOfDegree c.val))
      ((mem_rightDiscriminant_iff h₂ h₃ _).1 c.property.2)
    have hm : (c.val, r, s) ∈ rawMarks K := ⟨badRoot_isRoot hr, badRoot_isRoot hs⟩
    exact ⟨⟨(c.val, r, s), ⟨hm, hr⟩, ⟨hm, hs⟩⟩, rfl⟩

/-- The surviving rational marks are equivalent to the genuine four
polynomial variables on the bidegree-\((1,1)\) locus. -/
noncomputable def positiveFactorizationsEquivGoodMarks : PositiveFactorizations K ≃ goodMarks K := by
  let F (w : PositiveFactorizations K) : K[X] := (X - C w.val.1.1) * w.val.2.1
  let G (w : PositiveFactorizations K) : K[X] := (X - C w.val.1.2) * w.val.2.2
  have hF (w) : IsMonicOfDegree (F w) 3 := linearQuadratic_monic _ w.property.1
  have hcF (w) : monicPoly K (coeffs K (F w)) = F w := monicPoly_coeffs (hF w)
  have hcG (w) : counterexampleShift K - monicPoly K (coeffs K (F w)) = G w := by
    rw [hcF]
    have h : F w + G w = counterexampleShift K := w.property.2.2.2.2
    rw [← h]
    ring
  let f (w : PositiveFactorizations K) : goodMarks K := by
    refine ⟨(coeffs K (F w), w.val.1), ⟨?_, ?_⟩, ?_⟩
    · change (monicPoly K (coeffs K (F w))).eval w.val.1.1 = 0
      rw [hcF]
      simp [F]
    · change (counterexampleShift K - monicPoly K (coeffs K (F w))).eval w.val.1.2 = 0
      rw [hcG]
      simp [G]
    · rintro (h | h)
      · have hbad : badRoot (monicPoly K (coeffs K (F w))) w.val.1.1 := h.2
        rw [hcF] at hbad
        exact (badRoot_iff_rejected w.property.1 rfl).1 hbad w.property.2.2.1
      · have hbad : badRoot (counterexampleShift K - monicPoly K (coeffs K (F w))) w.val.1.2 := h.2
        rw [hcG] at hbad
        exact (badRoot_iff_rejected w.property.2.1 rfl).1 hbad w.property.2.2.2.1
  apply Equiv.ofBijective f
  constructor
  · intro p q e
    have he := congrArg Subtype.val e
    have hrs := congrArg (fun m : MarkedCoeff K => m.2) he
    change p.val.1 = q.val.1 at hrs
    have hcf := congrArg (fun m : MarkedCoeff K => m.1) he
    change coeffs K (F p) = coeffs K (F q) at hcf
    have hf := congrArg (monicPoly K) hcf
    rw [hcF, hcF] at hf
    have hg := congrArg (fun c => counterexampleShift K - monicPoly K c) hcf
    rw [hcG, hcG] at hg
    have hr := (Prod.mk.inj hrs).1
    have hs := (Prod.mk.inj hrs).2
    change (X - C p.val.1.1) * p.val.2.1 = (X - C q.val.1.1) * q.val.2.1 at hf
    change (X - C p.val.1.2) * p.val.2.2 = (X - C q.val.1.2) * q.val.2.2 at hg
    rw [hr] at hf
    rw [hs] at hg
    exact Subtype.ext (Prod.ext hrs (Prod.ext (mul_left_cancel₀ (X_sub_C_ne_zero _) hf)
      (mul_left_cancel₀ (X_sub_C_ne_zero _) hg)))
  · intro m
    let P := monicPoly K m.val.1
    let R := counterexampleShift K - P
    obtain ⟨Q1, hQ1, hL⟩ := cubic_root_cofactor (monicPoly_monicOfDegree m.val.1) m.property.1.1
    obtain ⟨Q2, hQ2, hR⟩ := cubic_root_cofactor
      (cubicShift_sub_isMonicOfDegree counterexampleShift_isCubicShift (monicPoly_monicOfDegree m.val.1))
      m.property.1.2
    have hbadL : ¬badRoot P m.val.2.1 := fun h => m.property.2 (Or.inl ⟨m.property.1, h⟩)
    have hbadR : ¬badRoot R m.val.2.2 := fun h => m.property.2 (Or.inr ⟨m.property.1, h⟩)
    have hsq1 := not_not.mp (mt (badRoot_iff_rejected hQ1 hL).mpr hbadL)
    have hsq2 := not_not.mp (mt (badRoot_iff_rejected hQ2 hR).mpr hbadR)
    have hsum : (X - C m.val.2.1) * Q1 + (X - C m.val.2.2) * Q2 = counterexampleShift K := by
      rw [← hL, ← hR]
      ring
    refine ⟨⟨(m.val.2, Q1, Q2), hQ1, hQ2, hsq1, hsq2, hsum⟩, Subtype.ext ?_⟩
    change (coeffs K ((X - C m.val.2.1) * Q1), m.val.2) = m.val
    rw [← hL, coeffs_monicPoly]

section Counts

variable [Fintype K] [DecidableEq K]

theorem rawMarks_count (h₂ : ringChar K ≠ 2) :
    ((rawMarks K).ncard : ℤ) =
      (Fintype.card K : ℤ) ^ 2 * ((Fintype.card K : ℤ) + 1 + quadraticChar K (-2)) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (rawMarksEquiv (K := K)),
    markEquation_count h₂ 1 one_ne_zero, Nat.card_eq_fintype_card, pow_two]

theorem badLeftMarks_count (h₂ : ringChar K ≠ 2) :
    ((badLeftMarks K).ncard : ℤ) =
      (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) + 1 + quadraticChar K (-2)) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (badLeftMarksEquiv (K := K)),
    markEquation_count h₂ 2 (by decide), show Nat.card Unit = 1 from Nat.card_unique, Nat.cast_one, mul_one]

theorem badRightMarks_count (h₂ : ringChar K ≠ 2) :
    ((badRightMarks K).ncard : ℤ) =
      (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) + 1 + quadraticChar K (-2)) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (badRightMarksEquivLeft (K := K)),
    Nat.card_coe_set_eq, badLeftMarks_count h₂]

theorem bothBadMarks_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (((badLeftMarks K ∩ badRightMarks K).ncard : ℕ) : ℤ) =
      2 * (Fintype.card K : ℤ) - 3 - quadraticChar K 3 - quadraticChar K (-2) - quadraticChar K 6 := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (bothBadMarksEquiv (Ring.two_ne_zero h₂) (three_ne_zero_of_char h₃)),
    Nat.card_coe_set_eq, coeffIntersection_count h₂ h₃]

/-- The literal number of positive-bidegree factorizations, with
irreducible quadratic choices included. -/
theorem positiveFactorizations_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (Nat.card (PositiveFactorizations K) : ℤ) =
      (Fintype.card K : ℤ) ^ 3 + (quadraticChar K (-2) - 1) * (Fintype.card K : ℤ) ^ 2 -
        2 * quadraticChar K (-2) * (Fintype.card K : ℤ) - 3 -
        quadraticChar K 3 - quadraticChar K (-2) - quadraticChar K 6 := by
  rw [Nat.card_congr (positiveFactorizationsEquivGoodMarks (K := K)), Nat.card_coe_set_eq]
  have hs : badLeftMarks K ∪ badRightMarks K ⊆ rawMarks K := fun _ h =>
    h.elim (·.1) (·.1)
  have h₁ := congrArg (fun n : ℕ => (n : ℤ)) (Set.ncard_sdiff_add_ncard_of_subset hs)
  have h₂' := congrArg (fun n : ℕ => (n : ℤ)) (Set.ncard_union_add_ncard_inter
    (badLeftMarks K) (badRightMarks K))
  rw [Nat.cast_add, rawMarks_count h₂] at h₁
  rw [Nat.cast_add, Nat.cast_add, badLeftMarks_count h₂, badRightMarks_count h₂,
    bothBadMarks_count h₂ h₃] at h₂'
  change ((goodMarks K).ncard : ℤ) + (((badLeftMarks K ∪ badRightMarks K).ncard : ℕ) : ℤ) = _ at h₁
  linear_combination h₁ - h₂'

theorem positiveFactorizations_count_of_char_ge_five (hK : 5 ≤ ringChar K) :
    (Nat.card (PositiveFactorizations K) : ℤ) =
      (Fintype.card K : ℤ) ^ 3 + (quadraticChar K (-2) - 1) * (Fintype.card K : ℤ) ^ 2 -
        2 * quadraticChar K (-2) * (Fintype.card K : ℤ) - 3 -
        quadraticChar K 3 - quadraticChar K (-2) - quadraticChar K 6 :=
  positiveFactorizations_count (by omega) (by omega)

end Counts

section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem positiveFactorizations_ZMod11 : Nat.card (PositiveFactorizations (ZMod 11)) = 1305 := by
  have hK : 5 ≤ ringChar (ZMod 11) := by rw [ZMod.ringChar_zmod_n]; decide
  have h₂ : ringChar (ZMod 11) ≠ 2 := by omega
  have chi₃ : quadraticChar (ZMod 11) 3 = 1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := 3) (by decide), ZMod.card]
    decide
  have chiNeg₂ : quadraticChar (ZMod 11) (-2) = 1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := -2) (by decide), ZMod.card]
    decide
  have chi₆ : quadraticChar (ZMod 11) 6 = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two h₂ (a := 6) (by decide), ZMod.card]
    decide
  have h := positiveFactorizations_count_of_char_ge_five hK
  rw [ZMod.card, chi₃, chiNeg₂, chi₆] at h
  norm_num at h
  omega

end

end OddTwin.Prop69FiniteFieldPositiveCount
