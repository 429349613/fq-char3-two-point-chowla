module

public import OddTwin.Certs.QuadraturePWLModel
import Mathlib.Tactic

/-! Each selected affine branch is included in the integer corner maximum. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPolynomialGrid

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

def branchCorners (i j : ℕ) (x X y Y : ℤ) : ℕ :=
  max
    (max (cornerNumerator Q D aQ bQ x y (phi i x) (phi j y)).natAbs
      (cornerNumerator Q D aQ bQ x Y (phi i x) (phi j Y)).natAbs)
    (max (cornerNumerator Q D aQ bQ X y (phi i X) (phi j y)).natAbs
      (cornerNumerator Q D aQ bQ X Y (phi i X) (phi j Y)).natAbs)

theorem branch_corners_le_max (i j : ℕ) (x X y Y : ℤ) (hj : j < 13)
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

theorem active_corner_bound (i j : ℕ) (x X y Y u v : ℤ) (hj : j < 13)
    (hactive : branchCrosses j y Y = true) (hu : u = x ∨ u = X) (hv : v = y ∨ v = Y) :
    ((cornerNumerator Q D aQ bQ u v (phi i u) (phi j v)).natAbs : ℤ) ≤ maxCorners i x X y Y := by
  apply le_trans _ (branch_corners_le_max i j x X y Y hj hactive)
  apply Int.ofNat_le.mpr
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end OddTwin.Certs.Quadrature.UniversalPolynomialGrid
