module

public import OddTwin.Core.Prop69FiniteFieldCubicCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational marks and quadratic cofactors in the positive-bidegree cubic

A rational root labels exactly one monic quadratic cofactor, including
irreducible quadratics. The unique rejected mark of a repeated cubic
is characterized by a genuine polynomial square. The finite-field
counting lemma separates coincident marks from distinct marks.
-/

@[expose] public section

open Set Polynomial
open OddTwin.Prop69Incidence OddTwin.Prop69Specialization
open OddTwin.Prop69FiniteFieldMidpoint OddTwin.Prop69FiniteFieldCubicCount

namespace OddTwin.Prop69FiniteFieldPositiveFactors

variable {K : Type*} [Field K]

/-- The ordinary degree-two monic chart, without a splitting condition. -/
noncomputable def monicQuadratic (z : K × K) : K[X] :=
  X ^ 2 + C z.1 * X + C z.2

def quadraticCoeffs (Q : K[X]) : K × K := (Q.coeff 1, Q.coeff 0)

@[simp]
theorem quadraticCoeffs_monicQuadratic (z : K × K) :
    quadraticCoeffs (monicQuadratic z) = z := by
  simp [quadraticCoeffs, monicQuadratic, coeff_X_pow]

theorem monicQuadratic_monicOfDegree (z : K × K) :
    IsMonicOfDegree (monicQuadratic z) 2 := by
  rw [isMonicOfDegree_iff]
  constructor
  · have hx : (X ^ 2 : K[X]).natDegree ≤ 2 := by simp
    have ha : (C z.1 * X).natDegree ≤ 2 := by
      simpa only [pow_one] using
        (natDegree_C_mul_X_pow_le z.1 1).trans (by decide : 1 ≤ 2)
    have hb : (C z.2).natDegree ≤ 2 := by simp
    exact natDegree_add_le_of_le (natDegree_add_le_of_le hx ha) hb
  · simp [monicQuadratic, coeff_X_pow]

theorem monicQuadratic_quadraticCoeffs {Q : K[X]} (hQ : IsMonicOfDegree Q 2) :
    monicQuadratic (quadraticCoeffs Q) = Q := by
  ext n
  by_cases hn : 2 ≤ n
  · exact (monicQuadratic_monicOfDegree _).coeff_eq hQ hn
  · have hn' : n < 2 := by omega
    interval_cases n <;> simp [monicQuadratic, quadraticCoeffs, coeff_X_pow]

theorem monicQuadratic_eval (z : K × K) (s : K) :
    (monicQuadratic z).eval s = s ^ 2 + z.1 * s + z.2 := by
  simp [monicQuadratic]

theorem cubic_root_cofactor {F : K[X]} (hF : IsMonicOfDegree F 3)
    {x : K} (hx : F.eval x = 0) :
    ∃ Q : K[X], IsMonicOfDegree Q 2 ∧ F = (X - C x) * Q := by
  obtain ⟨Q, he⟩ := dvd_iff_isRoot.mpr hx
  have hlin : IsMonicOfDegree (X - C x) 1 := ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
  exact ⟨Q, hlin.of_mul_left (show IsMonicOfDegree ((X - C x) * Q) (1 + 2) from he ▸ hF), he⟩

theorem cofactor_unique {F Q R : K[X]} {x : K}
    (hq : F = (X - C x) * Q) (hr : F = (X - C x) * R) : Q = R :=
  mul_left_cancel₀ (X_sub_C_ne_zero x) (hq.symm.trans hr)

/-- Any failure of squarefreeness of a monic quadratic is a genuine
square of a linear factor over the ground field. -/
theorem quadratic_not_squarefree_iff {Q : K[X]} (hQ : IsMonicOfDegree Q 2) :
    ¬Squarefree Q ↔ ∃ t : K, Q = (X - C t) ^ 2 := by
  constructor
  · intro h
    unfold Squarefree at h
    push Not at h
    obtain ⟨d, hd, hu⟩ := h
    have hdd : d ∣ Q := (dvd_mul_right d d).trans hd
    have hpos := natDegree_pos_of_not_isUnit_of_dvd_monic hQ.monic hu hdd
    have hd0 : d ≠ 0 := fun h0 => hQ.monic.ne_zero (zero_dvd_iff.mp (h0 ▸ hdd))
    have hle := natDegree_le_of_dvd hd hQ.monic.ne_zero
    rw [natDegree_mul hd0 hd0, hQ.natDegree_eq] at hle
    have hdeg : d.natDegree = 1 := by omega
    have ha : d.coeff 1 ≠ 0 := by
      rw [← hdeg, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hd0
    let r := -(d.coeff 0 / d.coeff 1)
    have hr : d.eval r = 0 := by
      nth_rw 1 [eq_X_add_C_of_natDegree_le_one hdeg.le]
      simp [r]
      field_simp [ha]; ring
    have hdr : X - C r ∣ d := dvd_iff_isRoot.mpr hr
    obtain ⟨R, he⟩ := dvd_trans (mul_dvd_mul hdr hdr) hd
    rw [← pow_two] at he
    have hlin : IsMonicOfDegree (X - C r) 1 := ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
    have hR : IsMonicOfDegree R 0 := (hlin.pow 2).of_mul_left (he ▸ hQ)
    have hc : R.coeff 0 = 1 := by
      rw [← hR.natDegree_eq, hR.monic.coeff_natDegree]
    have hone : R = 1 := by
      rw [eq_C_of_natDegree_eq_zero hR.natDegree_eq, hc, C_1]
    exact ⟨r, by rw [he, hone, mul_one]⟩
  · rintro ⟨t, rfl⟩ hs
    exact not_isUnit_X_sub_C t (hs (X - C t) (pow_two (X - C t) ▸ dvd_rfl))

/-- The rational marks at which the quadratic cofactor is rejected. -/
def badRoot (F : K[X]) (x : K) : Prop :=
  ∃ t : K, F = repeatedCubic t (-x)

theorem badRoot_isRoot {F : K[X]} {x : K} (hx : badRoot F x) : F.eval x = 0 := by
  obtain ⟨t, rfl⟩ := hx
  rw [repeatedCubic_eval, add_neg_cancel, mul_zero]

theorem badRoot_iff_rejected {F Q : K[X]} {x : K} (hQ : IsMonicOfDegree Q 2)
    (h : F = (X - C x) * Q) : badRoot F x ↔ ¬Squarefree Q := by
  rw [quadratic_not_squarefree_iff hQ]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, cofactor_unique h ?_⟩
    rw [ht, repeatedCubic, C_neg, ← sub_eq_add_neg, mul_comm]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [h, ht, repeatedCubic, C_neg, ← sub_eq_add_neg, mul_comm]

theorem repeated_has_badRoot {F : K[X]} (hF : IsMonicOfDegree F 3)
    (hr : ∃ t : K, RepeatedRootAt F t) : ∃ x : K, badRoot F x := by
  obtain ⟨t, ht⟩ := hr
  obtain ⟨c, hc⟩ := exists_eq_repeatedCubic hF ht
  exact ⟨-c, t, by simpa using hc⟩

theorem badRoot_repeated {F : K[X]} {x : K} (hx : badRoot F x) :
    ∃ t : K, RepeatedRootAt F t := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨t, repeatedCubic_has_repeated_root _ _⟩

theorem badRoot_unique {F : K[X]} {x y : K} (hx : badRoot F x) (hy : badRoot F y) :
    x = y := by
  obtain ⟨r, he⟩ := hx
  obtain ⟨s, hf⟩ := hy
  have hr : RepeatedRootAt F r := he ▸ repeatedCubic_has_repeated_root _ _
  have hs : RepeatedRootAt F s := hf ▸ repeatedCubic_has_repeated_root _ _
  have hF : IsMonicOfDegree F 3 := he ▸ repeatedCubic_isMonicOfDegree _ _
  have hrs := repeatedRoot_unique_of_monic_cubic hF hr hs
  have hcoeff := congrArg (fun P : K[X] => P.coeff 2) (he.symm.trans hf)
  rw [(repeatedCubic_coeffs _ _).1, (repeatedCubic_coeffs _ _).1] at hcoeff
  linear_combination -hcoeff - 2 * hrs

def shiftRoots (K : Type*) [Field K] : Set K := {x | (counterexampleShift K).eval x = 0}

theorem counterexampleShift_eval (x : K) :
    (counterexampleShift K).eval x = x * (2 * x ^ 2 + 1) := by
  simp [counterexampleShift]
  ring

theorem shiftRoots_count [Fintype K] [DecidableEq K] (h₂ : ringChar K ≠ 2) :
    ((shiftRoots K).ncard : ℤ) = 2 + quadraticChar K (-2) := by
  have h2 := Ring.two_ne_zero h₂
  have hd : (2 : K) * -(1 / 2 : K) = -1 := by field_simp
  have hE : shiftRoots K = {0} ∪ squareRoots K (-(1 / 2 : K)) := by
    ext x
    change (counterexampleShift K).eval x = 0 ↔ x = 0 ∨ x ^ 2 = -(1 / 2 : K)
    rw [counterexampleShift_eval, mul_eq_zero]
    have he : 2 * x ^ 2 + 1 = 0 ↔ x ^ 2 = -(1 / 2 : K) := by
      constructor
      · intro h
        apply mul_left_cancel₀ h2
        rw [hd]
        linear_combination h
      · intro h
        have e := congrArg ((2 : K) * ·) h
        rw [hd] at e
        linear_combination e
    rw [he]
  have hdj : Disjoint ({0} : Set K) (squareRoots K (-(1 / 2 : K))) := by
    rw [disjoint_left]
    intro x hx hy
    have hx0 : x = 0 := hx
    have hy' : x ^ 2 = -(1 / 2 : K) := hy
    rw [hx0, zero_pow (by decide : 2 ≠ 0)] at hy'
    exact (neg_ne_zero.mpr (div_ne_zero one_ne_zero h2)) hy'.symm
  have hχ : quadraticChar K (-(1 / 2 : K)) = quadraticChar K (-2) := by
    have he : -(1 / 2 : K) = -2 * (1 / 2 : K) ^ 2 := by field_simp
    rw [he, map_mul, quadraticChar_sq_one' (div_ne_zero one_ne_zero h2), mul_one]
  rw [hE, Set.ncard_union_eq hdj, Nat.cast_add, ncard_singleton, Nat.cast_one,
    squareRoots_count h₂, hχ]
  ring

def distinctMarks (K : Type*) : Set (K × K) := {u | u.1 ≠ u.2}

def distinctMarksEquiv : distinctMarks K ≃ (K × nonzeroScalars K) where
  toFun p := (p.val.1, ⟨p.val.2 - p.val.1, sub_ne_zero.mpr p.property.symm⟩)
  invFun p := ⟨(p.1, p.1 + p.2.val), by
    change p.1 ≠ p.1 + p.2.val
    intro h
    exact (show p.2.val ≠ 0 from p.2.property) (by linear_combination -h)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by change p.val.1 + (p.val.2 - p.val.1) = p.val.2; ring))
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change p.1 + p.2.val - p.1 = p.2.val
      ring

theorem distinctMarks_count [Fintype K] :
    ((distinctMarks K).ncard : ℤ) = (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 1) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (distinctMarksEquiv (K := K)), Nat.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card, Nat.card_coe_set_eq, nonzeroScalars_count]

/-- In both marked counting problems the final coordinate enters
linearly, multiplied by a positive power of the root difference. -/
def markEquation {Z : Type*} (H : K[X]) (n : ℕ) (off : K × K → Z → K) :
    Set ((K × K) × Z × K) :=
  {p | (p.1.2 - p.1.1) ^ n * (p.2.2 + off p.1 p.2.1) = H.eval p.1.2}

noncomputable def markEquationEquiv {Z : Type*} (n : ℕ) (hn : n ≠ 0)
    (off : K × K → Z → K) :
    markEquation (counterexampleShift K) n off ≃
      ((distinctMarks K × Z) ⊕ (shiftRoots K × Z × K)) := by
  classical
  let f (p : markEquation (counterexampleShift K) n off) :
      (distinctMarks K × Z) ⊕ (shiftRoots K × Z × K) :=
    if h : p.val.1.1 = p.val.1.2 then
      .inr (⟨p.val.1.2, by
        have hp := p.property
        change (p.val.1.2 - p.val.1.1) ^ n * (p.val.2.2 + off p.val.1 p.val.2.1) =
          (counterexampleShift K).eval p.val.1.2 at hp
        rw [h, sub_self, zero_pow hn, zero_mul] at hp
        exact hp.symm⟩, p.val.2)
    else .inl (⟨p.val.1, h⟩, p.val.2.1)
  let g (w : (distinctMarks K × Z) ⊕ (shiftRoots K × Z × K)) :
      markEquation (counterexampleShift K) n off :=
    match w with
    | .inl (p, z) =>
      ⟨(p.val, z, (counterexampleShift K).eval p.val.2 / ((p.val.2 - p.val.1) ^ n) -
        off p.val z), by
        have hd : (p.val.2 - p.val.1) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr p.property.symm)
        change (p.val.2 - p.val.1) ^ n *
          (((counterexampleShift K).eval p.val.2 / ((p.val.2 - p.val.1) ^ n) -
            off p.val z) + off p.val z) = _
        rw [sub_add_cancel, mul_comm, div_mul_cancel₀ _ hd]⟩
    | .inr (x, z, v) =>
      ⟨((x.val, x.val), z, v), by
        change (x.val - x.val) ^ n * (v + off (x.val, x.val) z) =
          (counterexampleShift K).eval x.val
        rw [sub_self, zero_pow hn, zero_mul]
        exact x.property.symm⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro p
    by_cases hp : p.val.1.1 = p.val.1.2
    · unfold f
      rw [dite_eq_left hp]
      exact Subtype.ext (Prod.ext (Prod.ext hp.symm rfl) rfl)
    · unfold f
      rw [dite_eq_right hp]
      have hd : (p.val.1.2 - p.val.1.1) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hp))
      have hv : (counterexampleShift K).eval p.val.1.2 / ((p.val.1.2 - p.val.1.1) ^ n) =
          p.val.2.2 + off p.val.1 p.val.2.1 :=
        (div_eq_iff hd).2 (by rw [mul_comm]; exact p.property.symm)
      apply Subtype.ext
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (counterexampleShift K).eval p.val.1.2 / ((p.val.1.2 - p.val.1.1) ^ n) -
        off p.val.1 p.val.2.1 = p.val.2.2
      rw [hv, add_sub_cancel_right]
  · rintro (⟨p, z⟩ | ⟨x, z, v⟩)
    · unfold f
      have hp : (g (.inl (p, z))).val.1.1 ≠ (g (.inl (p, z))).val.1.2 := p.property
      rw [dite_eq_right hp]
    · unfold f
      have hp : (g (.inr (x, z, v))).val.1.1 = (g (.inr (x, z, v))).val.1.2 := rfl
      rw [dite_eq_left hp]

theorem markEquation_count [Fintype K] [DecidableEq K] {Z : Type*} [Finite Z]
    (h₂ : ringChar K ≠ 2) (n : ℕ) (hn : n ≠ 0) (off : K × K → Z → K) :
    (Nat.card (markEquation (counterexampleShift K) n off) : ℤ) =
      (Fintype.card K : ℤ) * (Nat.card Z : ℤ) *
        ((Fintype.card K : ℤ) + 1 + quadraticChar K (-2)) := by
  rw [Nat.card_congr (markEquationEquiv n hn off), Nat.card_sum, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, distinctMarks_count, shiftRoots_count h₂,
    show Nat.card K = Fintype.card K from Nat.card_eq_fintype_card]
  ring

end OddTwin.Prop69FiniteFieldPositiveFactors
