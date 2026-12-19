module

public import OddTwin.Track3.VerifiedTrack3
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Finite terminal for rank-two Frobenius. The two traces, the exact
quadratic-extension relation, and the classical rank-two trace bound
are explicit inputs; there is no assertion of a constructed sheaf. -/

@[expose] public section

open Polynomial
namespace OddTwin.KloostermanMobiusCorrelation
noncomputable section

theorem trace_two_square_sub_trace_mul {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace ^ 2 - (M * M).trace = 2 * M.det := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem kl2_charpoly_of_two_traces (M : Matrix (Fin 2) (Fin 2) ℂ) (t t₂ Q : ℝ)
    (h₁ : M.trace = -(t : ℂ)) (h₂ : (M * M).trace = -(t₂ : ℂ))
    (hrel : t ^ 2 + t₂ = 2 * Q) :
    M.charpoly = X ^ 2 + C (t : ℂ) * X + C (Q : ℂ) := by
  have h := trace_two_square_sub_trace_mul M
  rw [h₁, h₂] at h
  have hr : (t : ℂ) ^ 2 + (t₂ : ℂ) = 2 * (Q : ℂ) := by exact_mod_cast hrel
  have hd : M.det = (Q : ℂ) := by
    linear_combination (hr - h) / 2
  rw [Matrix.charpoly_fin_two, h₁, hd, map_neg, neg_mul, sub_neg_eq_add]

theorem norm_root_real_quadratic_of_discr_nonpos (t Q : ℝ)
    (ht : t ^ 2 ≤ 4 * Q) (z : ℂ)
    (hz : z ^ 2 + (t : ℂ) * z + (Q : ℂ) = 0) :
    ‖z‖ = Real.sqrt Q := by
  have hre : z.re * z.re - z.im * z.im + t * z.re + Q = 0 := by
    simpa only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] using
      congrArg Complex.re hz
  have him : z.im * (2 * z.re + t) = 0 := by
    have hi := congrArg Complex.im hz
    simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at hi
    linear_combination hi
  have hlin : 2 * z.re + t = 0 := by
    rcases mul_eq_zero.mp him with hi | hi
    · have hdisc : (2 * z.re + t) ^ 2 ≤ 0 := by
        rw [hi, mul_zero, sub_zero] at hre
        nlinarith only [hre, ht]
      exact sq_eq_zero_iff.mp (le_antisymm hdisc (sq_nonneg _))
    · exact hi
  have hnorm : ‖z‖ ^ 2 = Q := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination z.re * hlin - hre
  calc
    ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ = Real.sqrt Q := congrArg Real.sqrt hnorm

theorem kl2_roots_pure_of_two_traces (M : Matrix (Fin 2) (Fin 2) ℂ) (t t₂ Q : ℝ)
    (h₁ : M.trace = -(t : ℂ)) (h₂ : (M * M).trace = -(t₂ : ℂ))
    (hrel : t ^ 2 + t₂ = 2 * Q) (ht : t ^ 2 ≤ 4 * Q)
    (z : ℂ) (hz : M.charpoly.IsRoot z) :
    ‖z‖ = Real.sqrt Q := by
  rw [kl2_charpoly_of_two_traces M t t₂ Q h₁ h₂ hrel] at hz
  apply norm_root_real_quadratic_of_discr_nonpos t Q ht
  simpa [Polynomial.IsRoot] using hz

theorem kl2_trace_square_of_weil (t Q : ℝ) (hQ : 0 ≤ Q)
    (h : |t| ≤ 2 * Real.sqrt Q) : t ^ 2 ≤ 4 * Q := by
  have hmul := mul_le_mul h h (abs_nonneg t) (by positivity : 0 ≤ 2 * Real.sqrt Q)
  rw [← sq, ← sq, sq_abs, mul_pow, Real.sq_sqrt hQ] at hmul
  norm_num at hmul ⊢
  exact hmul

end
#print axioms trace_two_square_sub_trace_mul
#print axioms kl2_charpoly_of_two_traces
#print axioms norm_root_real_quadratic_of_discr_nonpos
#print axioms kl2_roots_pure_of_two_traces
#print axioms kl2_trace_square_of_weil
end OddTwin.KloostermanMobiusCorrelation
