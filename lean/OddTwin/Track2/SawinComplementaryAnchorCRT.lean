module

public import OddTwin.Track2.SawinLongMark

@[expose] public section

open Polynomial
open OddTwin.SawinLongMark
open scoped BigOperators Classical

namespace OddTwin.SawinComplementaryAnchorCRT

variable {R : Type*} [CommRing R]

/-- Positive completion needs only a unit multiplier. The right-hand
residue itself may be nonunit, for example when the complementary anchor
has a prime dividing the shift. -/
theorem affine_divisibility_residue {U j h : R} (hU : IsCoprime U j) :
    ∃ b : R, ∀ A : R, j ∣ U * A + h ↔ j ∣ A - b := by
  obtain ⟨u, v, huv⟩ := hU
  refine ⟨-u*h, fun A => ?_⟩
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨u*B+v*A, ?_⟩
    linear_combination u*hB - A*huv
  · rintro ⟨B,hB⟩
    refine ⟨U*B+v*h,?_⟩
    linear_combination U*hB - h*huv

/-- Merge the fixed anchor class and an arbitrary tested residue modulo
the short modulus. Both residues may be nonunit. -/
theorem merge_congruence {j Q b r : R} (hjQ : IsCoprime j Q) :
    ∃ c : R, ∀ A : R, (j ∣ A-b ∧ Q ∣ A-r) ↔ j*Q ∣ A-c := by
  have Bezout := hjQ
  obtain ⟨u,v,huv⟩ := Bezout
  let c := b*v*Q+r*u*j
  have hcb : j ∣ c-b := ⟨u*(r-b), by dsimp [c]; linear_combination b*huv⟩
  have hcr : Q ∣ c-r := ⟨v*(b-r), by dsimp [c]; linear_combination r*huv⟩
  refine ⟨c,fun A => ?_⟩
  constructor
  · intro h
    apply hjQ.mul_dvd
    · simpa only [sub_sub_sub_cancel_right] using dvd_sub h.1 hcb
    · simpa only [sub_sub_sub_cancel_right] using dvd_sub h.2 hcr
  · intro h
    constructor
    · have hj : j ∣ j*Q := dvd_mul_right _ _
      simpa only [sub_add_sub_cancel] using dvd_add (hj.trans h) hcb
    · have hQ : Q ∣ j*Q := dvd_mul_left _ _
      simpa only [sub_add_sub_cancel] using dvd_add (hQ.trans h) hcr

variable {F : Type*} [Field F] [Fintype F]

/-- Exact fixed complementary-anchor fiber at any tested short residue.
The width counts the degree of j after gcd extraction, not the degree
of the old large anchor A. -/
theorem complementary_joint_fiber_card (a : ℕ) {j Q e h r : F[X]} (s : Fˣ)
    (hj : j.Monic) (hQ : Q.Monic) (hej : IsCoprime e j) (hjQ : IsCoprime j Q)
    (hwidth : j.natDegree+Q.natDegree ≤ a) :
    Fintype.card {A : OddTwin.M F a //
      j ∣ C (s : F) * e * A.1+h ∧ Q ∣ A.1-r} =
      Fintype.card F ^ (a-(j.natDegree+Q.natDegree)) := by
  have hs : IsUnit (C (s : F)) := isUnit_C.mpr s.isUnit
  have hu := (isCoprime_mul_unit_left_left hs e j).mpr hej
  obtain ⟨b,hb⟩ := affine_divisibility_residue (hU := hu) (h := h)
  obtain ⟨c,hc⟩ := merge_congruence (b := b) (r := r) hjQ
  have he (A : OddTwin.M F a) :
      (j ∣ C (s : F) * e * A.1+h ∧ Q ∣ A.1-r) ↔ j*Q ∣ A.1-c := by
    exact (and_congr (hb A.1) Iff.rfl).trans (hc A.1)
  rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
  have hm := hj.mul hQ
  have hdeg := hj.natDegree_mul hQ
  rw [← hdeg] at hwidth ⊢
  exact monic_class_card F hm c hwidth

omit [Fintype F] in
/-- The common divisor H of the two complementary anchors must divide h,
without any bound stricter than admissibility on the degree of h. -/
theorem common_anchor_dvd_shift {e j A C₀ h H : F[X]} (s : Fˣ)
    (hE : H ∣ e) (hJ : H ∣ j)
    (heq : C (s : F) * e * A+h = j*C₀) :
    H ∣ h := by
  have h1 : H ∣ C (s : F) * e * A := (dvd_mul_of_dvd_right hE _).trans (dvd_mul_right _ _)
  have h2 : H ∣ C (s : F) * e * A+h := by
    rw [heq]
    exact dvd_mul_of_dvd_left hJ C₀
  exact (dvd_add_right h1).mp h2

/-- Exact original q^n normalization at fixed H. The counts of both
smaller anchors lose q^r; the A congruence gains q^r; the net is q^-r. -/
theorem gcd_shell_normalization {q : ℝ} (hq : 0 < q) (n e d a r : ℕ)
    (hna : e+a=n) (hre : r≤e) (_hrd : r≤d) (hwa : d-r≤a) :
    q^(e-r)*q^(d-r)*q^(a-(d-r))/q^n = (q^r)⁻¹ := by
  rw [← pow_add, ← pow_add]
  have he : e-r+(d-r)+(a-(d-r)) = n-r := by omega
  rw [he, pow_sub₀ q hq.ne' (by omega)]
  field_simp [pow_ne_zero _ hq.ne']

#print axioms affine_divisibility_residue
#print axioms complementary_joint_fiber_card
#print axioms common_anchor_dvd_shift
#print axioms gcd_shell_normalization

end OddTwin.SawinComplementaryAnchorCRT
