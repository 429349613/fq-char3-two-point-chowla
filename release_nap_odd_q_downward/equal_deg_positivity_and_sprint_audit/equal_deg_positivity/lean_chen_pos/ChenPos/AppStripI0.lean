import ChenPos.AppStripDefs

/-!
# Appendix A Certified Upper Bound: I₀* < 2861/1000 (Author: nap)
Every M₀(s) query is certified against true real M0 via checkM0 + kernel decide.
-/

namespace ChenPos

def i0Certs : List (ℕ × ℕ × ℕ × ℕ) := [
  (699, 398, 563199, 65642), (321, 199, 478137, 68735), (585, 398, 385160, 72803),
  (264, 199, 282645, 78229), (471, 398, 168407, 85651), (207, 199, 39414, 96210),
  (299, 398, 0, 133111)
]

theorem i0Certs_ok : i0Certs.all (fun t => checkM0 t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide

private lemma UReal_le_cert {x t : ℝ} {sN sD lhiN u : ℕ}
    (hc : checkM0 sN sD lhiN u = true)
    (heq : (4998 / 10000 - x) / (2 * (zA : ℝ) * t) = (sN : ℝ) / (sD : ℝ)) :
    UReal x t ≤ (u : ℝ) / 100000 := by
  unfold UReal; rw [heq]; exact M0_le_of_check hc

def i0BoundQ : ℚ :=
  (568 / 1000) / (alphaA * zA) ^ 2 *
    TBoundQ [65642, 68735, 72803, 78229, 85651, 96210, 133111] H1A
      [H2A (tPt 0), H2A (tPt 1), H2A (tPt 2), H2A (tPt 3), H2A (tPt 4), H2A (tPt 5)]

private lemma H2A_eq_H2Real (x : ℚ) : (H2A x : ℝ) = H2Real (x : ℝ) := by
  have hd : max (0 : ℚ) DrampA = 0 := by norm_num [DrampA, etaA, cA, CA, AA, rpA, b3A, b4A]
  unfold H2A H2Real; rw [hd]; push_cast; ring

theorem I0Real_le_Q : I0Real ≤ (i0BoundQ : ℝ) := by
  have hlen : i0Certs.length = 7 := by decide
  have hm := fun k (hk : k < 7) =>
    (List.all_eq_true.mp i0Certs_ok) (i0Certs[k]'(by omega)) (List.getElem_mem (by omega))
  have h0 := UReal_le_cert (x := (tPt 0 : ℝ)) (t := (alphaA : ℝ)) (hm 0 (by omega))
    (by norm_num [i0Certs, tPt, BA, CA, alphaA, zA, AA])
  have h1 := UReal_le_cert (x := (tPt 1 : ℝ)) (t := (alphaA : ℝ)) (hm 1 (by omega))
    (by norm_num [i0Certs, tPt, BA, CA, alphaA, zA, AA])
  have h2 := UReal_le_cert (x := (tPt 2 : ℝ)) (t := (alphaA : ℝ)) (hm 2 (by omega))
    (by norm_num [i0Certs, tPt, BA, CA, alphaA, zA, AA])
  have h3 := UReal_le_cert (x := (tPt 3 : ℝ)) (t := (alphaA : ℝ)) (hm 3 (by omega))
    (by norm_num [i0Certs, tPt, BA, CA, alphaA, zA, AA])
  have h4 := UReal_le_cert (x := (tPt 4 : ℝ)) (t := (alphaA : ℝ)) (hm 4 (by omega))
    (by norm_num [i0Certs, tPt, BA, CA, alphaA, zA, AA])
  have h5 := UReal_le_cert (x := (tPt 5 : ℝ)) (t := (alphaA : ℝ)) (hm 5 (by omega))
    (by norm_num [i0Certs, tPt, BA, CA, alphaA, zA, AA])
  have h6 := UReal_le_cert (x := (AA : ℝ)) (t := (alphaA : ℝ)) (hm 6 (by omega))
    (by norm_num [i0Certs, AA, alphaA, zA])
  unfold I0Real TReal i0BoundQ TBoundQ
  have h5c : tPt 5 = CA := by norm_num [tPt, BA, CA]
  simp only [← H2A_eq_H2Real, h5c]; push_cast
  have hc0 : (0 : ℝ) ≤ (H1A : ℝ) - (H2A (tPt 0) : ℝ) := by
    norm_num [H1A, H2A, DrampA, etaA, m1A, gammaA, cA, BA, CA, AA, rA, l0A, rpA, b2A, b3A, b4A, tPt]
  have hc1 : (0 : ℝ) ≤ (H2A (tPt 0) : ℝ) - (H2A (tPt 1) : ℝ) := by norm_num [H2A, DrampA, etaA, cA, BA, CA, AA, rpA, b3A, b4A, tPt]
  have hc2 : (0 : ℝ) ≤ (H2A (tPt 1) : ℝ) - (H2A (tPt 2) : ℝ) := by norm_num [H2A, DrampA, etaA, cA, BA, CA, AA, rpA, b3A, b4A, tPt]
  have hc3 : (0 : ℝ) ≤ (H2A (tPt 2) : ℝ) - (H2A (tPt 3) : ℝ) := by norm_num [H2A, DrampA, etaA, cA, BA, CA, AA, rpA, b3A, b4A, tPt]
  have hc4 : (0 : ℝ) ≤ (H2A (tPt 3) : ℝ) - (H2A (tPt 4) : ℝ) := by norm_num [H2A, DrampA, etaA, cA, BA, CA, AA, rpA, b3A, b4A, tPt]
  have hc5 : (0 : ℝ) ≤ (H2A (tPt 4) : ℝ) - (H2A CA : ℝ) := by norm_num [H2A, DrampA, etaA, cA, BA, CA, AA, rpA, b3A, b4A, tPt]
  have hc6 : (0 : ℝ) ≤ (H2A CA : ℝ) := by norm_num [H2A, DrampA, etaA, cA, BA, CA, AA, rpA, b3A, b4A]
  rw [h5c] at h5
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h0 hc0) (mul_le_mul_of_nonneg_left h1 hc1))
    (mul_le_mul_of_nonneg_left h2 hc2)) (mul_le_mul_of_nonneg_left h3 hc3))
    (mul_le_mul_of_nonneg_left h4 hc4)) (mul_le_mul_of_nonneg_left h5 hc5))
    (mul_le_mul_of_nonneg_left h6 hc6)
  have hcoeff : (0 : ℝ) ≤ (568 / 1000 : ℝ) / ((alphaA : ℝ) * (zA : ℝ)) ^ 2 := by
    norm_num [alphaA, zA, AA]
  refine (mul_le_mul_of_nonneg_left hsum hcoeff).trans_eq ?_
  norm_num [i0Certs]
  exact Or.inl (by ring)

theorem I0Real_lt : I0Real < (2861 : ℝ) / 1000 := by
  have hq : i0BoundQ < 2861 / 1000 := by
    norm_num [i0BoundQ, TBoundQ, H1A, H2A, DrampA, etaA, m1A, gammaA, cA, BA, CA, AA, rA, l0A, rpA, b2A, b3A, b4A, tPt, alphaA, zA]
  exact I0Real_le_Q.trans_lt (by have := Rat.cast_lt (K := ℝ).mpr hq; push_cast at this; exact this)

end ChenPos
