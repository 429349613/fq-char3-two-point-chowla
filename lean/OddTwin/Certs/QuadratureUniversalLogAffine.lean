module

public import OddTwin.Certs.QuadratureGlobalMark
public import OddTwin.Certs.QuadratureLogModel
import Mathlib.Tactic

/-!
# The logarithmic universal affine kernel

Only the knot positions and the branch test are shared with the
polynomial grid. All marks and both coefficients here come from
`UniversalLogGrid`. The global profile uses the source half-open
intervals, with the zero profile above the switch.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalLogGrid

open UniversalPolynomialGrid (D Q branchCrosses InMarkPiece)
open UniversalBridge Quadrature

/-- Exact logarithmic coefficients from the source script. -/
theorem model_coefficients :
    (aQ : ℝ) / (Q : ℝ) = 384491 / 1000000 ∧
      (bQ : ℝ) / (Q : ℝ) = 1472549 / 10000000 := by
  norm_num [aQ, bQ, Q]

private theorem le_maxFold_init (is : List ℕ) (f : ℕ → ℕ) (m : ℕ) :
    m ≤ is.foldl (fun b j => max b (f j)) m := by
  induction is generalizing m with
  | nil => simp
  | cons i is ih =>
    simpa only [List.foldl_cons] using le_trans (le_max_left m (f i)) (ih (max m (f i)))

private theorem le_maxFold_term (is : List ℕ) (f : ℕ → ℕ) (m i : ℕ) (hi : i ∈ is) :
    f i ≤ is.foldl (fun b j => max b (f j)) m := by
  induction is generalizing m with
  | nil => simp at hi
  | cons j is ih =>
    simp only [List.mem_cons] at hi
    rw [List.foldl_cons]
    rcases hi with rfl | hi
    · exact (le_max_right _ _).trans (le_maxFold_init is f _)
    · exact ih _ hi

private def branchCorners (i j : ℕ) (x X y Y : ℤ) : ℕ :=
  max
    (max (cornerNumerator Q D aQ bQ x y (phi i x) (phi j y)).natAbs
      (cornerNumerator Q D aQ bQ x Y (phi i x) (phi j Y)).natAbs)
    (max (cornerNumerator Q D aQ bQ X y (phi i X) (phi j y)).natAbs
      (cornerNumerator Q D aQ bQ X Y (phi i X) (phi j Y)).natAbs)

private theorem branch_corners_le_max (i j : ℕ) (x X y Y : ℤ) (hj : j < 13)
    (hactive : branchCrosses j y Y = true) :
    (branchCorners i j x X y Y : ℤ) ≤ maxCorners i x X y Y := by
  let f (k : ℕ) := if branchCrosses k y Y then branchCorners i k x X y Y else 0
  have hf : f j = branchCorners i j x X y Y := by simp [f, hactive]
  have h := le_maxFold_term (List.range 13) f 0 j (List.mem_range.mpr hj)
  rw [hf] at h
  have he : (List.range 13).foldl (fun b k => max b (f k)) 0 =
      (List.range 13).foldl (fun m k =>
        if branchCrosses k y Y then max m (branchCorners i k x X y Y) else m) 0 := by
    congr 1
    funext b k
    by_cases hk : branchCrosses k y Y = true <;> simp [f, hk]
  rw [he] at h
  exact Int.ofNat_le.mpr h

private theorem active_corner_bound (i j : ℕ) (x X y Y u v : ℤ) (hj : j < 13)
    (hactive : branchCrosses j y Y = true) (hu : u = x ∨ u = X) (hv : v = y ∨ v = Y) :
    ((cornerNumerator Q D aQ bQ u v (phi i u) (phi j v)).natAbs : ℤ) ≤ maxCorners i x X y Y := by
  apply le_trans _ (branch_corners_le_max i j x X y Y hj hactive)
  apply Int.ofNat_le.mpr
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

noncomputable def markSlope (i : ℕ) : ℝ :=
  if i < 12 then
    (((phis[i+1]?.getD 0) - (phis[i]?.getD 0) : ℤ) : ℝ) * 8640 / (Q : ℝ)
  else 0

noncomputable def markIntercept (i : ℕ) : ℝ :=
  if i < 12 then
    (((phis[i]?.getD 0) : ℤ) : ℝ) * 30 / (Q : ℝ) -
      markSlope i * (96 + (i : ℝ)) / 288
  else 0

noncomputable def modelMark (i : ℕ) (u : ℝ) : ℝ :=
  markSlope i * u + markIntercept i

noncomputable def modelKernel (i j : ℕ) (u v : ℝ) : ℝ :=
  u*v - (aQ : ℝ)/(Q : ℝ)*(u+v) + (bQ : ℝ)/(Q : ℝ) -
    (v-1/3)*modelMark i u - (u-1/3)*modelMark j v

/-- The real logarithmic mark is the exact interpolation of its own
source profile (not that of the polynomial envelope). -/
theorem modelMark_eq_source_interpolation {i : ℕ} (hi : i < 12) (u : ℝ) :
    modelMark i u =
      ((phis[i]?.getD 0 : ℝ) +
        ((phis[i + 1]?.getD 0 - phis[i]?.getD 0 : ℤ) : ℝ) *
          (288 * u - (96 + (i : ℝ)))) / 1000000 := by
  simp only [modelMark, markIntercept, markSlope, ite_eq_left hi]
  norm_num [Q]
  ring

theorem modelMark_integer (i : ℕ) (u : ℤ) :
    modelMark i ((u : ℝ) / (D : ℝ)) = (phi i u : ℝ) / ((Q : ℝ) * (D : ℝ)) := by
  by_cases h : i < 12
  · simp only [modelMark, markIntercept, markSlope, phi, ite_eq_left h, Int.cast_mul,
      Int.cast_add, Int.cast_sub, Int.cast_natCast]
    norm_num [Q,D]
    ring
  · simp [modelMark, markSlope, markIntercept, phi, h]

theorem modelKernel_bilinear (i j : ℕ) (u v : ℝ) :
    modelKernel i j u v =
      QuadratureGrid.realBilinear (1-markSlope i-markSlope j)
        (markSlope i/3-markIntercept j-(aQ : ℝ)/(Q : ℝ))
        (markSlope j/3-markIntercept i-(aQ : ℝ)/(Q : ℝ))
        ((bQ : ℝ)/(Q : ℝ)+(markIntercept i+markIntercept j)/3) u v := by
  unfold modelKernel QuadratureGrid.realBilinear modelMark
  ring

theorem modelKernel_integer (i j : ℕ) (u v : ℤ) :
    modelKernel i j ((u : ℝ) / (D : ℝ)) ((v : ℝ) / (D : ℝ)) =
      (cornerNumerator Q D aQ bQ u v (phi i u) (phi j v) : ℝ) /
        (3 * (Q : ℝ) * (D : ℝ)^2) := by
  unfold modelKernel
  rw [modelMark_integer, modelMark_integer]
  simp only [cornerNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  norm_num [Q,D,aQ,bQ]
  ring

theorem modelKernel_upper (i j : ℕ) (x X y Y : ℤ) (u v : ℝ)
    (hj : j < 13) (hactive : branchCrosses j y Y = true)
    (hx : (x : ℝ) / (D : ℝ) ≤ u) (hX : u ≤ (X : ℝ) / (D : ℝ))
    (hy : (y : ℝ) / (D : ℝ) ≤ v) (hY : v ≤ (Y : ℝ) / (D : ℝ)) :
    |modelKernel i j u v| ≤ (maxCorners i x X y Y : ℝ) / (3 * (Q : ℝ) * (D : ℝ)^2) := by
  have base :
      |modelKernel i j u v| ≤
        max (max |modelKernel i j ((x : ℝ)/D) ((y : ℝ)/D)|
          |modelKernel i j ((x : ℝ)/D) ((Y : ℝ)/D)|)
        (max |modelKernel i j ((X : ℝ)/D) ((y : ℝ)/D)|
          |modelKernel i j ((X : ℝ)/D) ((Y : ℝ)/D)|) := by
    simp only [modelKernel_bilinear]
    exact QuadratureGrid.real_bilinear_abs_upper _ _ _ _ _ _ _ _ _ _ hx hX hy hY
  have hden : 0 < (3 * (Q : ℝ) * (D : ℝ)^2) := by norm_num [Q,D]
  have corner (s t : ℤ) (hs : s = x ∨ s = X) (ht : t = y ∨ t = Y) :
      |modelKernel i j ((s : ℝ) / (D : ℝ)) ((t : ℝ) / (D : ℝ))| ≤
        (maxCorners i x X y Y : ℝ) / (3 * (Q : ℝ) * (D : ℝ)^2) := by
    rw [modelKernel_integer, abs_div, abs_of_pos hden]
    refine div_le_div_of_nonneg_right ?_ hden.le
    exact_mod_cast active_corner_bound i j x X y Y s t hj hactive hs ht
  exact base.trans (max_le (max_le (corner x y (.inl rfl) (.inl rfl))
    (corner x Y (.inl rfl) (.inr rfl))) (max_le (corner X y (.inr rfl) (.inl rfl))
    (corner X Y (.inr rfl) (.inr rfl))))

noncomputable def globalMark (u : ℝ) : ℝ := by
  classical
  exact if h : ∃ i, InMarkPiece i u then modelMark h.choose u else 0

noncomputable def globalKernel (u v : ℝ) : ℝ :=
  u*v - (aQ : ℝ)/(Q : ℝ)*(u+v) + (bQ : ℝ)/(Q : ℝ) -
    (v-1/3)*globalMark u - (u-1/3)*globalMark v

private theorem exactKnot_mono : StrictMono (fun i : ℕ => (exactKnot i : ℝ)) := by
  intro i j hij
  have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  simp [exactKnot]
  linarith

private theorem inMarkPiece_unique {u : ℝ} {i j : ℕ}
    (hi : InMarkPiece i u) (hj : InMarkPiece j u) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (not_lt_of_ge ((exactKnot_mono.monotone (Nat.succ_le_of_lt h)).trans hj.2.1) hi.2.2)
  · exact h
  · exact False.elim (not_lt_of_ge ((exactKnot_mono.monotone (Nat.succ_le_of_lt h)).trans hi.2.1) hj.2.2)

/-- The half-open selector returns precisely the logarithmic mark of the
unique indicated piece. -/
theorem globalMark_eq_of_halfOpen {i : ℕ} {u : ℝ} (hi : InMarkPiece i u) :
    globalMark u = modelMark i u := by
  classical
  have hex : ∃ k, InMarkPiece k u := ⟨i, hi⟩
  unfold globalMark
  rw [dite_eq_left hex, inMarkPiece_unique hex.choose_spec hi]

/-- The global logarithmic profile is exactly zero at and above the switch. -/
theorem globalMark_zero_of_switch_le {u : ℝ} (hu : 3 / 8 ≤ u) : globalMark u = 0 := by
  classical
  have h12 : (exactKnot 12 : ℝ) = 3 / 8 := by norm_num [exactKnot]
  have hnot : ¬ ∃ k, InMarkPiece k u := by
    rintro ⟨j, hj, _, hj'⟩
    have hle := exactKnot_mono.monotone (Nat.succ_le_of_lt hj)
    rw [h12] at hle
    exact (not_lt_of_ge (hle.trans hu)) hj'
  simp [globalMark, hnot]

theorem globalMark_eq_modelMark_of_piece {i : ℕ} {u : ℝ} (h : ExactPiece i u)
    (hn : ∀ k, u ≠ (exactKnot k : ℝ)) : globalMark u = modelMark i u := by
  rcases h with ⟨hi, hu, hU⟩ | ⟨rfl, hu⟩
  · exact globalMark_eq_of_halfOpen ⟨hi, hu, lt_of_le_of_ne hU (hn (i + 1))⟩
  · rw [globalMark_zero_of_switch_le hu]
    simp [modelMark, markSlope, markIntercept]

theorem globalKernel_eq_modelKernel {i j : ℕ} {u v : ℝ}
    (hi : ExactPiece i u) (hj : ExactPiece j v)
    (hu : ∀ k, u ≠ (exactKnot k : ℝ)) (hv : ∀ k, v ≠ (exactKnot k : ℝ)) :
    globalKernel u v = modelKernel i j u v := by
  rw [globalKernel, modelKernel, globalMark_eq_modelMark_of_piece hi hu,
    globalMark_eq_modelMark_of_piece hj hv]

end OddTwin.Certs.Quadrature.UniversalLogGrid
