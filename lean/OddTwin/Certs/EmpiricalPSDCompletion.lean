module

public import OddTwin.Certs.QuadratureOrderedUnionRepair
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# Sharp diagonal cost of a positive semidefinite cutoff completion

A completion may alter entries in the geometrically deletable strip.
Outside that strip the weighted entries must still be exact. No
rank-one or common-cutoff assumption is made on a candidate completion.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.PSDCutoff

open Matrix
open scoped Matrix BigOperators
noncomputable section

/-- Scalar two-variable quadratic, with off-diagonal coefficient c. -/
def quadratic (a b c x y : ℝ) : ℝ := a*x^2 + 2*c*x*y + b*y^2

/-- Discriminant obstruction for all real test vectors. -/
theorem quadratic_cross_sq_le (a b c : ℝ) (hb : 0 ≤ b)
    (h : ∀ x y : ℝ, 0 ≤ quadratic a b c x y) : c^2 ≤ a*b := by
  by_cases hb₀ : b = 0
  · subst b
    by_cases hc₀ : c = 0
    · simp [hc₀]
    · have hTest := h 1 (-(a+1)/(2*c))
      have he : quadratic a 0 c 1 (-(a+1)/(2*c)) = -1 := by
        unfold quadratic
        field_simp [hc₀]
        ring
      rw [he] at hTest
      linarith
  · have hb' : 0 < b := lt_of_le_of_ne hb (fun h => hb₀ h.symm)
    have hTest := h 1 (-c/b)
    have he : quadratic a b c 1 (-c/b) = (a*b-c^2)/b := by
      unfold quadratic
      field_simp [hb₀]
      ring
    rw [he] at hTest
    exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hb').1 hTest)

/-- A PSD matrix has its ordinary two-by-two principal-minor bound.
The index type need not be finite: only the selected two coordinates
are tested. -/
theorem psd_entry_cross_sq_le {ι : Type*} (B : Matrix ι ι ℝ)
    (hB : B.PosSemidef) (i j : ι) : (B i j)^2 ≤ B i i * B j j := by
  let e : Fin 2 → ι := ![i,j]
  let N := B.submatrix e e
  have hN : N.PosSemidef := hB.submatrix e
  have hsym : B j i = B i j := by simpa only [star_trivial] using hB.isHermitian.apply i j
  apply quadratic_cross_sq_le _ _ _ hB.diag_nonneg
  intro x y
  have hh := hN.dotProduct_mulVec_nonneg (![x,y] : Fin 2 → ℝ)
  have hs : star (![x,y] : Fin 2 → ℝ) = ![x,y] := by ext k; simp
  rw [hs] at hh
  simp only [N, e, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at hh
  unfold quadratic
  nlinarith only [hh]

/-- Exact weighted entries are retained whenever the pair cutoff has
passed. Below it there is no constraint on the completion entries. -/
def MatchesAdmitted {ι : Type*} (B : Matrix ι ι ℝ) (d ε m : ℝ) (height α : ι → ℝ) : Prop :=
  ∀ i j, pairCutoff d ε (height i) (height j) ≤ m → B i j = α i * α j

/-- An admitted mixed entry and admitted later diagonal force the
earlier diagonal back to at least its full source weight. -/
theorem admitted_pair_forces_diag {ι : Type*} (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (d ε m : ℝ) (height α : ι → ℝ) (hMatch : MatchesAdmitted B d ε m height α)
    (i j : ι) (hαj : 0 < α j)
    (hij : pairCutoff d ε (height i) (height j) ≤ m)
    (hjj : pairCutoff d ε (height j) (height j) ≤ m) :
    (α i)^2 ≤ B i i := by
  have h := psd_entry_cross_sq_le B hB i j
  rw [hMatch i j hij, hMatch j j hjj, mul_pow, ← pow_two (α j)] at h
  exact (mul_le_mul_iff_left₀ (pow_pos hαj 2)).1 h

/-- Any strictly ordered active band rules out preserving the earlier
zero diagonal in a PSD completion, even for positive test weights. -/
theorem ordered_band_forces_positive_diag {ι : Type*} (B : Matrix ι ι ℝ)
    (hB : B.PosSemidef) (d ε m : ℝ) (height α : ι → ℝ)
    (hMatch : MatchesAdmitted B d ε m height α)
    (i j : ι) (hαi : 0 < α i) (hαj : 0 < α j)
    (hh : height i < height j) (hpair : pairCutoff d ε (height i) (height j) ≤ m) :
    0 < B i i := by
  have hjj : pairCutoff d ε (height j) (height j) ≤ m := by
    unfold pairCutoff at hpair ⊢
    linarith only [hpair, hh]
  exact (pow_pos hαi 2).trans_le (admitted_pair_forces_diag B hB d ε m height α hMatch i j hαj hpair hjj)

/-- Rank-one completion with the old conservative common-height cutoff. -/
def safeAmplitude {ι : Type*} (d ε m H : ℝ) (height α : ι → ℝ) (i : ι) : ℝ :=
  if safeCutoff d ε H (height i) ≤ m then α i else 0

def safeCompletion {ι : Type*} (d ε m H : ℝ) (height α : ι → ℝ) : Matrix ι ι ℝ :=
  vecMulVec (safeAmplitude d ε m H height α) (safeAmplitude d ε m H height α)

theorem safe_completion_psd {ι : Type*} (d ε m H : ℝ) (height α : ι → ℝ) :
    (safeCompletion d ε m H height α).PosSemidef := by
  simpa only [safeCompletion, star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (safeAmplitude d ε m H height α)

theorem safe_completion_matches {ι : Type*} (d ε m H : ℝ) (height α : ι → ℝ)
    (hH : ∀ i, height i ≤ H) :
    MatchesAdmitted (safeCompletion d ε m H height α) d ε m height α := by
  intro i j hij
  have hi : safeCutoff d ε H (height i) ≤ m := by
    unfold pairCutoff at hij
    unfold safeCutoff
    linarith only [hH j, hij]
  have hj : safeCutoff d ε H (height j) ≤ m := by
    unfold pairCutoff at hij
    unfold safeCutoff
    linarith only [hH i, hij]
  simp only [safeCompletion, vecMulVec_apply, safeAmplitude, ite_eq_left hi, ite_eq_left hj]

/-- Sharp finite obstruction: the conservative common-height mask is
componentwise minimal on the diagonal among **all** PSD completions
with the exact admitted entries. In particular arbitrary common soft
cutoffs cannot improve any of these diagonal allocations. -/
theorem safe_completion_diagonal_minimal {ι : Type*} (d ε m H : ℝ)
    (height α : ι → ℝ) (top : ι) (htop : height top = H)
    (hH : ∀ i, height i ≤ H) (hα : 0 < α top)
    (B : Matrix ι ι ℝ) (hB : B.PosSemidef) (hMatch : MatchesAdmitted B d ε m height α) :
    ∀ i, safeCompletion d ε m H height α i i ≤ B i i := by
  intro i
  by_cases h : safeCutoff d ε H (height i) ≤ m
  · have hi : pairCutoff d ε (height i) (height top) ≤ m := by
      rw [htop]
      unfold safeCutoff at h
      unfold pairCutoff
      linarith
    have ht : pairCutoff d ε (height top) (height top) ≤ m := by
      unfold pairCutoff at hi ⊢
      rw [htop] at hi ⊢
      linarith only [hi, hH i]
    simpa only [safeCompletion, vecMulVec_apply, safeAmplitude, ite_eq_left h, pow_two] using
      admitted_pair_forces_diag B hB d ε m height α hMatch i top hα hi ht
  · simpa only [safeCompletion, vecMulVec_apply, safeAmplitude, ite_eq_right h, mul_zero] using
      (hB.diag_nonneg : 0 ≤ B i i)

/-- Allowing a multiplicative inflation L of the later diagonal and
relative mixed error δ still forces the displayed early diagonal.
The bound is saturated by a rank-one two-coordinate PSD matrix. -/
theorem soft_psd_early_diag_budget {ι : Type*} (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (i j : ι) (a b L δ : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hL : 0 < L) (hδ : δ ≤ 1)
    (hCross : (1 - δ) * a * b ≤ B i j) (hDiag : B j j ≤ L * b^2) :
    ((1 - δ)^2 / L) * a^2 ≤ B i i := by
  have hc₀ : 0 ≤ (1 - δ) * a * b :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ) ha) hb.le
  have hc : ((1 - δ) * a * b)^2 ≤ (B i j)^2 := by gcongr
  have h := hc.trans ((psd_entry_cross_sq_le B hB i j).trans
    (mul_le_mul_of_nonneg_left hDiag (hB.diag_nonneg : 0 ≤ B i i)))
  have he : (((1 - δ)^2 / L) * a^2) * (L * b^2) = ((1 - δ) * a * b)^2 := by
    field_simp [hL.ne']
  rw [← he] at h
  exact (mul_le_mul_iff_left₀ (mul_pos hL (pow_pos hb 2))).1 h

end
end OddTwin.Certs.Quadrature.OrderedUnion.PSDCutoff
