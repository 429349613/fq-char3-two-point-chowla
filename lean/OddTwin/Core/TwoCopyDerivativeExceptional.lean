module

public import OddTwin.Core.TwoCopyCollisionCount
public import Mathlib.Algebra.Polynomial.Roots

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# A quadratic Frobenius-line exceptional-set bound

The derivative-zero test for a ratio of moving Wronskians is a quadratic
in the derivative-free component of the free monic-box coordinate. Its
leading coefficient is nonzero on coprime nonconstant separable marks
and a nonconstant separable smoothing multiplier.
-/

open Polynomial Finset
open scoped RatFunc
open OddTwin.CartierWronskian (wronskian rationalDerivative rationalDerivative_quotient rationalDerivative_pow)
open OddTwin.TwoCopyCollisionCount

namespace OddTwin.TwoCopyDerivativeExceptional

@[expose] public section

variable {F : Type*} [Field F]

abbrev numFrobSlots (p m : ℕ) : ℕ := kernelLength p m 0

abbrev FrobComplement (F : Type*) [Field F] (p m : ℕ) :=
  {x : V F m // contract p x.1 = 0}

theorem lt_numFrobSlots_iff_mul_lt {p m j : ℕ} (hp : 0 < p) :
    j < numFrobSlots p m ↔ j * p < m := by
  simp [kernelLength, Nat.lt_div_iff_mul_lt hp]

theorem contract_mem_box {p m : ℕ} (hp : 0 < p) {x : F[X]} (hx : x ∈ V F m) :
    contract p x ∈ V F (numFrobSlots p m) := by
  rw [Polynomial.mem_degreeLT, degree_lt_iff_coeff_zero] at hx ⊢
  intro j hj
  rw [coeff_contract hp.ne']
  exact hx _ (not_lt.mp (fun hi => (not_lt_of_ge hj) ((lt_numFrobSlots_iff_mul_lt hp).mpr hi)))

theorem expand_mem_box {p m : ℕ} (hp : 0 < p) {u : F[X]} (hu : u ∈ V F (numFrobSlots p m)) :
    expand F p u ∈ V F m := by
  have h : (1 : F[X]) * expand F p u ∈ V F m :=
    (mem_box_mul_expand_iff (D := (1 : F[X])) (x := u) (m := m) one_ne_zero hp).mpr
      (by simpa only [natDegree_one] using hu)
  simpa only [one_mul] using h

private theorem contract_sub (p : ℕ) (hp : 0 < p) (f g : F[X]) :
    contract p (f - g) = contract p f - contract p g := by
  ext i
  simp only [coeff_sub, coeff_contract hp.ne']

/-- The two coordinate subspaces split the entire additive box. -/
noncomputable def frobSplit {p m : ℕ} (hp : 0 < p) :
    V F m ≃ FrobComplement F p m × V F (numFrobSlots p m) where
  toFun x := by
    let z : V F (numFrobSlots p m) := ⟨contract p x.1, contract_mem_box hp x.2⟩
    let w : V F m := ⟨expand F p z.1, expand_mem_box hp z.2⟩
    exact ⟨⟨x - w, by
      change contract p (x.1 - expand F p (contract p x.1)) = 0
      rw [contract_sub p hp, contract_expand p hp.ne', sub_self]⟩, z⟩
  invFun v := v.1.1 + ⟨expand F p v.2.1, expand_mem_box hp v.2.2⟩
  left_inv x := by
    apply Subtype.ext
    change x.1 - expand F p (contract p x.1) + expand F p (contract p x.1) = x.1
    exact sub_add_cancel ..
  right_inv v := by
    have hz : contract p (v.1.1.1 + expand F p v.2.1) = v.2.1 := by
      rw [contract_add hp.ne', contract_expand p hp.ne', v.1.2, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change v.1.1.1 + expand F p v.2.1 -
        expand F p (contract p (v.1.1.1 + expand F p v.2.1)) = v.1.1.1
      rw [hz, add_sub_cancel_right]
    · apply Subtype.ext
      exact hz

theorem numFrobSlots_le {p m : ℕ} (hp : 0 < p) : numFrobSlots p m ≤ m := by
  rw [numFrobSlots, kernelLength, Nat.div_le_iff_le_mul_add_pred hp]
  have hmul : m ≤ p * m := by
    simpa only [one_mul] using (Nat.mul_le_mul_right m (Nat.one_le_of_lt hp))
  exact Nat.add_le_add_right ((Nat.sub_le m 0).trans hmul) _

private theorem card_V_nat (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Nat.card (V F m) = (Fintype.card F) ^ m := by
  rw [Nat.card_eq_fintype_card, card_V]

theorem card_frob_complement [Fintype F] {p m : ℕ} (hp : 0 < p) :
    Nat.card (FrobComplement F p m) = (Fintype.card F) ^ (m - numFrobSlots p m) := by
  have h := Nat.card_congr (frobSplit (F := F) (m := m) hp)
  rw [Nat.card_prod, card_V_nat, card_V_nat] at h
  have hpos : 0 < (Fintype.card F) ^ numFrobSlots p m := pow_pos Fintype.card_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [← h, ← pow_add, Nat.sub_add_cancel (numFrobSlots_le hp)]

noncomputable def derivativeCollision (A B : F[X]) : F[X] :=
  A.derivative * B - A * B.derivative

theorem derivative_ne_zero_of_separable_pos {D : F[X]} (hD : D.Separable) (hd : 0 < D.natDegree) :
    D.derivative ≠ 0 := by
  intro hz
  have hc := (Polynomial.separable_def D).mp hD
  rw [hz, isCoprime_zero_right] at hc
  exact hd.ne' (natDegree_eq_zero_of_isUnit hc)

theorem plain_derivativeCollision_ne_zero {G₁ G₂ : F[X]} (hG : IsCoprime G₁ G₂)
    (hG₁ : G₁.Separable) (hd : 0 < G₁.natDegree) : derivativeCollision G₁ G₂ ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have hdvd : G₁ ∣ G₁.derivative :=
    hG.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right G₁ G₂.derivative)
  exact (not_le_of_gt (natDegree_derivative_lt hd.ne'))
    (natDegree_le_of_dvd hdvd (derivative_ne_zero_of_separable_pos hG₁ hd))

noncomputable def frobSlope (D G : F[X]) : F[X] := G ^ 2 * D.derivative

theorem frobSlope_derivativeCollision_eq (D G₁ G₂ : F[X]) :
    derivativeCollision (frobSlope D G₁) (frobSlope D G₂) =
      2 * D.derivative ^ 2 * G₁ * G₂ * derivativeCollision G₁ G₂ := by
  simp only [derivativeCollision, frobSlope, pow_two, derivative_mul]
  ring

theorem frobSlope_derivativeCollision_ne_zero {D G₁ G₂ : F[X]}
    (hD : D.Separable) (hd : 0 < D.natDegree)
    (hG : IsCoprime G₁ G₂) (hG₁ : G₁.Separable) (hG₂ : G₂ ≠ 0)
    (ha : 0 < G₁.natDegree) (hodd : (2 : F) ≠ 0) :
    derivativeCollision (frobSlope D G₁) (frobSlope D G₂) ≠ 0 := by
  rw [frobSlope_derivativeCollision_eq]
  have htwo : (2 : F[X]) ≠ 0 := by
    rw [← Polynomial.C_ofNat]
    exact Polynomial.C_ne_zero.mpr hodd
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero htwo (pow_ne_zero _ (derivative_ne_zero_of_separable_pos hD hd)))
      hG₁.ne_zero) hG₂)
    (plain_derivativeCollision_ne_zero hG hG₁ ha)

theorem derivative_expand_zero {p : ℕ} [CharP F p] (u : F[X]) :
    (expand F p u).derivative = 0 := by
  rw [derivative_expand, CharP.cast_eq_zero F[X] p, zero_mul, mul_zero]

theorem movingWronskian_add_expand {p : ℕ} [CharP F p] (D G C u z : F[X]) :
    movingWronskian D G C (u + expand F p z) =
      movingWronskian D G C u + frobSlope D G * expand F p z := by
  rw [movingWronskian_eq, movingWronskian_eq, cofactorDifferential_add]
  have he : cofactorDifferential D (expand F p z) = D.derivative * expand F p z := by
    rw [cofactorDifferential, derivative_expand_zero, mul_zero, sub_zero]
  rw [he, frobSlope]
  ring

noncomputable def fibreQuadratic (L₁ L₂ B₁ B₂ : F[X]) : (F[X])[X] :=
  monomial 2 (derivativeCollision B₁ B₂) +
    monomial 1 (L₁.derivative * B₂ + B₁.derivative * L₂ - L₁ * B₂.derivative - B₁ * L₂.derivative) +
    monomial 0 (derivativeCollision L₁ L₂)

theorem eval_fibreQuadratic {L₁ L₂ B₁ B₂ z : F[X]} (hz : z.derivative = 0) :
    (fibreQuadratic L₁ L₂ B₁ B₂).eval z =
      derivativeCollision (L₁ + B₁ * z) (L₂ + B₂ * z) := by
  simp only [fibreQuadratic, eval_add, eval_monomial, derivativeCollision, derivative_add,
    derivative_mul, hz, mul_zero, add_zero]
  ring

theorem fibreQuadratic_ne_zero (L₁ L₂ B₁ B₂ : F[X])
    (h : derivativeCollision B₁ B₂ ≠ 0) : fibreQuadratic L₁ L₂ B₁ B₂ ≠ 0 := by
  intro he
  have hc := congrArg (fun q : (F[X])[X] => q.coeff 2) he
  exact h (by simpa [fibreQuadratic, coeff_monomial] using hc)

theorem fibreQuadratic_natDegree_le (L₁ L₂ B₁ B₂ : F[X]) :
    (fibreQuadratic L₁ L₂ B₁ B₂).natDegree ≤ 2 := by
  unfold fibreQuadratic
  compute_degree!

/-- For each fixed complementary coordinate, at most two free Frobenius
coordinates make the cross derivative vanish. -/
theorem card_one_frob_exceptional [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D G₁ G₂ C₁ C₂ : F[X]} (u : F[X])
    (hB : derivativeCollision (frobSlope D G₁) (frobSlope D G₂) ≠ 0) :
    Nat.card {z : V F (numFrobSlots p m) //
      derivativeCollision (movingWronskian D G₁ C₁ (u + expand F p z.1))
        (movingWronskian D G₂ C₂ (u + expand F p z.1)) = 0} ≤ 2 := by
  classical
  let L₁ := movingWronskian D G₁ C₁ u
  let L₂ := movingWronskian D G₂ C₂ u
  let Q := fibreQuadratic L₁ L₂ (frobSlope D G₁) (frobSlope D G₂)
  have hQ : Q ≠ 0 := fibreQuadratic_ne_zero L₁ L₂ _ _ hB
  let Z := {z : V F (numFrobSlots p m) //
    derivativeCollision (movingWronskian D G₁ C₁ (u + expand F p z.1))
      (movingWronskian D G₂ C₂ (u + expand F p z.1)) = 0}
  let f (z : Z) : ↥Q.roots.toFinset :=
    ⟨expand F p z.1.1, by
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hQ).mpr
      change (fibreQuadratic L₁ L₂ (frobSlope D G₁) (frobSlope D G₂)).eval _ = 0
      rw [eval_fibreQuadratic (derivative_expand_zero _), ← movingWronskian_add_expand,
        ← movingWronskian_add_expand]
      exact z.2⟩
  have hf : Function.Injective f := by
    intro z w hh
    have h := congrArg Subtype.val hh
    change expand F p z.1.1 = expand F p w.1.1 at h
    exact Subtype.ext (Subtype.ext (expand_injective hp h))
  calc
    _ ≤ Nat.card (↥Q.roots.toFinset) := Nat.card_le_card_of_injective f hf
    _ = Q.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots' _
    _ ≤ 2 := fibreQuadratic_natDegree_le _ _ _ _

/-- Summing all Frobenius translation classes costs no factor in the number
of degree bands. Dividing by the row size gives the fraction `2 q^{-ceil(m/p)}`. -/
theorem card_derivative_exceptional_le [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D G₁ G₂ C₁ C₂ : F[X]}
    (hB : derivativeCollision (frobSlope D G₁) (frobSlope D G₂) ≠ 0) :
    Nat.card {x : V F m //
      derivativeCollision (movingWronskian D G₁ C₁ x.1) (movingWronskian D G₂ C₂ x.1) = 0} ≤
      2 * (Fintype.card F) ^ (m - numFrobSlots p m) := by
  classical
  let I := FrobComplement F p m
  let J := V F (numFrobSlots p m)
  let P (u : I) (v : J) : Prop :=
    derivativeCollision (movingWronskian D G₁ C₁ (u.1.1 + expand F p v.1))
      (movingWronskian D G₂ C₂ (u.1.1 + expand F p v.1)) = 0
  let e := (frobSplit (F := F) (m := m) hp).subtypeEquivOfSubtype'
    (p := fun x : V F m =>
      derivativeCollision (movingWronskian D G₁ C₁ x.1) (movingWronskian D G₂ C₂ x.1) = 0)
  have he := e.trans (Equiv.subtypeProdEquivSigmaSubtype P)
  let : Fintype I := Fintype.ofFinite _
  rw [Nat.card_congr he, Nat.card_sigma]
  calc
    _ ≤ ∑ _u : I, 2 := Finset.sum_le_sum fun u _ => card_one_frob_exceptional hp u.1.1 hB
    _ = _ := by
      have hI : Fintype.card I = (Fintype.card F) ^ (m - numFrobSlots p m) :=
        Fintype.card_eq_nat_card.trans (card_frob_complement hp)
      rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, hI, mul_comm]


/-- The derivative test actually contains the p-th-power ratios. -/
theorem derivativeCollision_eq_zero_of_ratPow {p : ℕ} [CharP F p] {A B : F[X]} (hB : B ≠ 0)
    (z : F⟮X⟯)
    (h : algebraMap F[X] F⟮X⟯ A / algebraMap F[X] F⟮X⟯ B = z ^ p) :
    derivativeCollision A B = 0 := by
  have hd := congrArg rationalDerivative h
  rw [rationalDerivative_quotient, rationalDerivative_pow, CharP.cast_eq_zero F⟮X⟯ p,
    zero_mul, zero_mul] at hd
  have hz := (div_eq_zero_iff.mp hd).resolve_right
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hB))
  have he : derivativeCollision A B = wronskian B A := by
    simp only [derivativeCollision, wronskian]
    ring
  rw [he]
  apply RatFunc.algebraMap_injective F
  simpa only [map_zero] using hz

/-- Count any derivative-exception predicate on actual simultaneous marked rows. -/
theorem card_marked_derivative_test_le [Fintype F] {p N : ℕ} [CharP F p]
    (hp : 0 < p) {E₁ E₂ J₁ J₂ H C₁₀ C₂₀ D : F[X]} (A₀ : M F N)
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ : IsCoprime J₁ J₂)
    (h₁ : IsCoprime J₁ E₁) (h₂ : IsCoprime J₂ E₂)
    (h₁₀ : E₁ * A₀.1 + J₁ * C₁₀ = H) (h₂₀ : E₂ * A₀.1 + J₂ * C₂₀ = H)
    (hB : derivativeCollision (frobSlope D (E₁ * J₂)) (frobSlope D (E₂ * J₁)) ≠ 0)
    (Q : F[X] → F[X] → Prop) (hQ : ∀ A B, Q A B → derivativeCollision A B = 0) :
    Nat.card {z : (M F N) × F[X] × F[X] //
      E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      Q (wronskian (D * (E₁ * J₂)) z.2.1) (wronskian (D * (E₂ * J₁)) z.2.2)} ≤
      2 * (Fintype.card F) ^
        (N - (J₁ * J₂).natDegree - numFrobSlots p (N - (J₁ * J₂).natDegree)) := by
  classical
  let X := {z : (M F N) × F[X] × F[X] //
    E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      Q (wronskian (D * (E₁ * J₂)) z.2.1) (wronskian (D * (E₂ * J₁)) z.2.2)}
  let Y := {x : V F (N - (J₁ * J₂).natDegree) //
    derivativeCollision (movingWronskian D (E₁ * J₂) C₁₀ x.1)
      (movingWronskian D (E₂ * J₁) C₂₀ x.1) = 0}
  let e (z : X) := marked_copy_parameter A₀ z.1.1 hJ₁ hJ₂ hJ h₁ h₂ h₁₀ h₂₀ z.2.1 z.2.2.1
  let f (z : X) : Y := ⟨(e z).choose, by
    simp only [movingWronskian]
    rw [← (e z).choose_spec.2.1, ← (e z).choose_spec.2.2]
    exact hQ _ _ z.2.2.2⟩
  have hf : Function.Injective f := by
    intro z w he
    have heq := congrArg (fun x : Y => x.1.1) he
    change (e z).choose.1 = (e w).choose.1 at heq
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [(e z).choose_spec.1, (e w).choose_spec.1, heq]
    · apply Prod.ext
      · rw [(e z).choose_spec.2.1, (e w).choose_spec.2.1, heq]
      · rw [(e z).choose_spec.2.2, (e w).choose_spec.2.2, heq]
  exact (Nat.card_le_card_of_injective f hf).trans (card_derivative_exceptional_le hp hB)


noncomputable def ratioIsPower (p : ℕ) (A B : F[X]) : Prop :=
  B ≠ 0 ∧ ∃ z : F⟮X⟯,
    algebraMap F[X] F⟮X⟯ A / algebraMap F[X] F⟮X⟯ B = z ^ p

/-- Actual doubled rows whose Wronskians have a defined p-th-power ratio. -/
theorem card_marked_ratioPowers_le [Fintype F] {p N : ℕ} [CharP F p]
    (hp : 0 < p) {E₁ E₂ J₁ J₂ H C₁₀ C₂₀ D : F[X]} (A₀ : M F N)
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ : IsCoprime J₁ J₂)
    (h₁ : IsCoprime J₁ E₁) (h₂ : IsCoprime J₂ E₂)
    (h₁₀ : E₁ * A₀.1 + J₁ * C₁₀ = H) (h₂₀ : E₂ * A₀.1 + J₂ * C₂₀ = H)
    (hB : derivativeCollision (frobSlope D (E₁ * J₂)) (frobSlope D (E₂ * J₁)) ≠ 0) :
    Nat.card {z : (M F N) × F[X] × F[X] //
      E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      ratioIsPower p (wronskian (D * (E₁ * J₂)) z.2.1)
        (wronskian (D * (E₂ * J₁)) z.2.2)} ≤
      2 * (Fintype.card F) ^
        (N - (J₁ * J₂).natDegree - numFrobSlots p (N - (J₁ * J₂).natDegree)) := by
  refine card_marked_derivative_test_le hp A₀ hJ₁ hJ₂ hJ h₁ h₂ h₁₀ h₂₀ hB (ratioIsPower p) ?_
  rintro A B ⟨hB, z, h⟩
  exact derivativeCollision_eq_zero_of_ratPow hB z h

end
end OddTwin.TwoCopyDerivativeExceptional
