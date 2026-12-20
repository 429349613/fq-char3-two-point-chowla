import ASGauss.ResInf

/-!
# `(F, F+1)` Diagonal Isotropy (Author: nap)
Proves `twin_diag_isotropy` and `twin_W_diag_isotropic`:
`W_diag = {(x, x) : deg x < (c+1)/2}` is totally isotropic for `Tr_{F+1}(x²) - Tr_F(x²)`.
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

/-- `(F, F+1)` diagonal isotropy: `Tr_{F+1}(P) - Tr_F(P) = 0` whenever `deg P < deg F` (`c ≥ 1`). -/
theorem twin_diag_isotropy {F P : K[X]} (hF : F.Monic) (hc : 1 ≤ F.natDegree)
    (hP : P.natDegree < F.natDegree) : polyTr (F + 1) P - polyTr F P = 0 := by
  have h1lt : (1 : K[X]).degree < F.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hF.ne_zero]
    exact_mod_cast (by omega : 0 < F.natDegree)
  have hF1 : (F + 1).Monic := hF.add_of_left h1lt
  have hdeg1 : (F + 1).natDegree = F.natDegree := by
    have := Polynomial.degree_add_eq_left_of_degree_lt h1lt
    rw [Polynomial.degree_eq_natDegree hF1.ne_zero, Polynomial.degree_eq_natDegree hF.ne_zero] at this
    exact_mod_cast this
  have hdiff : polyTr (F + 1) P - polyTr F P = -resInf (P * F.derivative) (F * (F + 1)) := by
    rw [polyTr, polyTr, show (F + 1).derivative = F.derivative by simp]
    have h1 : resInf (P * F.derivative) (F + 1) = resInf (P * F.derivative * F) (F * (F + 1)) := by
      rw [mul_comm F (F + 1), resInf_mul_right hF1 hF]
    have h2 : resInf (P * F.derivative) F = resInf (P * F.derivative * (F + 1)) (F * (F + 1)) :=
      (resInf_mul_right hF hF1).symm
    rw [h1, h2, sub_eq_add_neg, show -resInf (P * F.derivative * (F + 1)) (F * (F + 1)) =
        resInf (C (-1) * (P * F.derivative * (F + 1))) (F * (F + 1)) by rw [resInf_smul]; simp,
      ← resInf_add, show P * F.derivative * F + C (-1) * (P * F.derivative * (F + 1)) =
        C (-1) * (P * F.derivative) by simp; ring, resInf_smul]; simp
  rw [hdiff]
  suffices hz : resInf (P * F.derivative) (F * (F + 1)) = 0 by simp [hz]
  apply resInf_eq_zero_of_natDegree_lt (hF.mul hF1)
  rw [hF.natDegree_mul hF1, hdeg1]
  have hd : F.derivative.natDegree ≤ F.natDegree - 1 := Polynomial.natDegree_derivative_le F
  calc (P * F.derivative).natDegree + 1
      ≤ (P.natDegree + F.derivative.natDegree) + 1 := Nat.add_le_add_right Polynomial.natDegree_mul_le 1
    _ < F.natDegree + F.natDegree := by omega

/-- Corollary: `W_diag = {(x, x) : deg x < (c+1)/2}` is totally isotropic for `Tr_{F+1}(x²) - Tr_F(x²)`. -/
theorem twin_W_diag_isotropic {F x y : K[X]} (hF : F.Monic) (hc : 1 ≤ F.natDegree)
    (hx : x.natDegree < (F.natDegree + 1) / 2) (hy : y.natDegree < (F.natDegree + 1) / 2) :
    polyTr (F + 1) (x * y) - polyTr F (x * y) = 0 := by
  apply twin_diag_isotropy hF hc
  calc (x * y).natDegree ≤ x.natDegree + y.natDegree := Polynomial.natDegree_mul_le
    _ < F.natDegree := by omega

end

end ASGauss
