module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Midpoint cancellation in the characteristic-five and -seven quadrature

The exact centered kernel, its endpoint majorants, and the integer scaling in
`eval_p57_exact`. These statements address individual cells and the midpoint
weight. They do not certify the entire grid or the prime-factor measure.
-/

@[expose] public section

namespace OddTwin.Certs.P57

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The unweighted two-variable bilinear kernel. -/
def kernel (a b u v : K) : K := u * v - a * (u + v) + b

/-- The affine correction making the centered kernel vanish at `v = m`. -/
def midpointWeight (a b m u : K) : K := kernel a b u m / (m - 1 / 3)

/-- The affine factor left in the centered numerator. -/
def centeredSlope (a b u : K) : K := (3 * a - 1) * u + (a - 3 * b)

def centeredKernel (a b m u v : K) : K :=
  kernel a b u v - midpointWeight a b m u * (v - 1 / 3)

/-- The exact factorization at the fixed vertical midpoint. -/
theorem centeredKernel_eq (a b m u v : K) (hm : 1 / 3 < m) :
    centeredKernel a b m u v = centeredSlope a b u * (v - m) / (3 * m - 1) := by
  have hm' : m - 1 / 3 ≠ 0 := ne_of_gt (sub_pos.mpr hm)
  have hm'' : 3 * m - 1 ≠ 0 := by
    apply ne_of_gt
    linarith
  have hcancel : midpointWeight a b m u * (m - 1 / 3) = kernel a b u m := by
    unfold midpointWeight
    exact div_mul_cancel₀ _ hm'
  apply (eq_div_iff hm'').2
  calc
    centeredKernel a b m u v * (3 * m - 1) =
        kernel a b u v * (3 * m - 1) -
          (3 * (v - 1 / 3)) * (midpointWeight a b m u * (m - 1 / 3)) := by
      unfold centeredKernel
      ring
    _ = centeredSlope a b u * (v - m) := by
      rw [hcancel]
      unfold kernel centeredSlope
      ring

/-- On a closed interval an affine function's absolute value is bounded by
the larger endpoint absolute value. This also covers a degenerate interval. -/
theorem abs_affine_upper (p q x X u : K) (hxu : x ≤ u) (huX : u ≤ X) :
    |p * u + q| ≤ max |p * x + q| |p * X + q| := by
  by_cases hp : 0 ≤ p
  · have h₁ := mul_le_mul_of_nonneg_left hxu hp
    have h₂ := mul_le_mul_of_nonneg_left huX hp
    apply abs_le.mpr
    constructor
    · have h₃ := (abs_le.mp
        (le_max_left |p * x + q| |p * X + q|)).1
      linarith
    · have h₃ := (abs_le.mp
        (le_max_right |p * x + q| |p * X + q|)).2
      linarith
  · have hp' := (le_of_not_ge hp)
    have h₁ := mul_le_mul_of_nonpos_left hxu hp'
    have h₂ := mul_le_mul_of_nonpos_left huX hp'
    apply abs_le.mpr
    constructor
    · have h₃ := (abs_le.mp
        (le_max_right |p * x + q| |p * X + q|)).1
      linarith
    · have h₃ := (abs_le.mp
        (le_max_left |p * x + q| |p * X + q|)).2
      linarith

/-- The product of endpoint bounds used in the centered-cell branch. -/
theorem centered_cell_bound (a b m x X y Y u v : K) (hm : 1 / 3 < m)
    (hxu : x ≤ u) (huX : u ≤ X) (hyv : y ≤ v) (hvY : v ≤ Y) :
    |centeredKernel a b m u v| ≤
      max |centeredSlope a b x| |centeredSlope a b X| *
        max |y - m| |Y - m| / (3 * m - 1) := by
  rw [centeredKernel_eq a b m u v hm, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 3 * m - 1)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply mul_le_mul
  · exact abs_affine_upper _ _ _ _ _ hxu huX
  · simpa [sub_eq_add_neg] using (abs_affine_upper 1 (-m) _ _ _ hyv hvY)
  · exact abs_nonneg _
  · exact (abs_nonneg _).trans (le_max_left _ _)

/-- The endpoint weight `phi_max` also bounds every interior weight in the row. -/
theorem midpointWeight_bound (a b m x X u : K) (hm : 1 / 3 < m)
    (hxu : x ≤ u) (huX : u ≤ X) :
    |midpointWeight a b m u| ≤ max |midpointWeight a b m x| |midpointWeight a b m X| := by
  have hm' : m - 1 / 3 ≠ 0 := ne_of_gt (sub_pos.mpr hm)
  have ha (t : K) : midpointWeight a b m t =
      ((m - a) / (m - 1 / 3)) * t + (b - a * m) / (m - 1 / 3) := by
    unfold midpointWeight kernel
    field_simp
    ring
  simp_rw [ha]
  exact abs_affine_upper _ _ _ _ _ hxu huX

end Field

/-- The un-absolute `c_u_Q * x_i + c_0_QD` in the original verifier. -/
def scaledSlope (Q D aQ bQ t : ℤ) : ℤ :=
  (3 * aQ - Q) * t + (aQ - 3 * bQ) * D

/-- The maximum over the two integer horizontal endpoint samples. -/
def maxU (Q D aQ bQ x X : ℤ) : ℤ :=
  max |scaledSlope Q D aQ bQ x| |scaledSlope Q D aQ bQ X|

/-- The maximum over the two integer vertical endpoint deviations. -/
def maxV (m y Y : ℤ) : ℤ := max |y - m| |Y - m|

theorem scaledSlope_eq (Q D aQ bQ t : ℤ) (hQ : 0 < Q) (hD : 0 < D) :
    centeredSlope ((aQ : ℚ) / Q) ((bQ : ℚ) / Q) ((t : ℚ) / D) =
      (scaledSlope Q D aQ bQ t : ℚ) / ((Q : ℚ) * D) := by
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ)
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  simp only [centeredSlope, scaledSlope, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  field_simp

/-- The integer-scaled product is the exact rational endpoint majorant. -/
theorem centered_majorant_scale (Q D aQ bQ m x X y Y : ℤ)
    (hQ : 0 < Q) (hD : 0 < D) (hm : 0 < 3 * m - D) :
    let a : ℚ := (aQ : ℚ) / Q
    let b : ℚ := (bQ : ℚ) / Q
    let w : ℤ → ℚ := fun t ↦ (t : ℚ) / D
    max |centeredSlope a b (w x)| |centeredSlope a b (w X)| *
      max |w y - w m| |w Y - w m| / (3 * w m - 1) =
      ((maxU Q D aQ bQ x X * maxV m y Y : ℤ) : ℚ) /
        ((Q : ℚ) * D * ((3 * m - D : ℤ) : ℚ)) := by
  dsimp only
  have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hm' : (0 : ℚ) < ((3 * m - D : ℤ) : ℚ) := by exact_mod_cast hm
  simp only [scaledSlope_eq _ _ _ _ _ hQ hD, abs_div, abs_of_pos (mul_pos hQ' hD')]
  rw [max_div_div_right (mul_pos hQ' hD').le]
  simp only [← sub_div, abs_div, abs_of_pos hD']
  rw [max_div_div_right hD'.le]
  have hmid : 3 * ((m : ℚ) / D) - 1 = ((3 * m - D : ℤ) : ℚ) / D := by
    push_cast
    field_simp
  rw [hmid]
  simp only [maxU, maxV, Int.cast_mul, Int.cast_max, Int.cast_abs, Int.cast_sub]
  field_simp

/-- The full unrounded numerator for a centered cell. `w` is the integer
wedge numerator, either polynomial or logarithmic. -/
def cellNumerator (D unit Q aQ bQ m x X y Y w : ℤ) : ℤ :=
  142 * maxU Q D aQ bQ x X * (X - x) * D * unit *
    maxV m y Y * w * (Y - y)

/-- The full positive denominator of the centered cell. `wden` is the
product of the two cutoff scales, or the single logarithmic scale. -/
def cellDenominator (Q D m d x y wden : ℤ) : ℤ :=
  15 * Q * (3 * m - D) * d ^ 2 * x * wden * y

theorem cell_denominator_pos (Q D m d x y wden : ℤ)
    (hQ : 0 < Q) (hm : 0 < 3 * m - D) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hwden : 0 < wden) :
    0 < cellDenominator Q D m d x y wden := by
  unfold cellDenominator
  positivity

/-- Multiplying the rational endpoint majorant by the area and density gives
exactly the integer fraction rounded by the verifier, for either wedge. -/
theorem centered_cell_scale (Q D aQ bQ m x X y Y d w wden unit : ℤ)
    (hQ : 0 < Q) (hD : 0 < D) (hm : 0 < 3 * m - D) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hwden : 0 < wden) :
    let a : ℚ := (aQ : ℚ) / Q
    let b : ℚ := (bQ : ℚ) / Q
    let co : ℤ → ℚ := fun t ↦ (t : ℚ) / D
    let B := max |centeredSlope a b (co x)| |centeredSlope a b (co X)| *
      max |co y - co m| |co Y - co m| / (3 * co m - 1)
    (unit : ℚ) * ((142 / 15) * ((co X - co x) * (co Y - co y)) * B *
      ((w : ℚ) / wden) / ((co d) ^ 2 * co x * co y)) =
        (cellNumerator D unit Q aQ bQ m x X y Y w : ℚ) /
          cellDenominator Q D m d x y wden := by
  dsimp only
  rw [centered_majorant_scale _ _ _ _ _ _ _ _ _ hQ hD hm]
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ)
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have hm' : ((3 * m - D : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hy)
  have hwden' : (wden : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hwden)
  simp only [cellNumerator, cellDenominator, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at hm' ⊢
  field_simp

/-- Integer numerator of the unweighted kernel at the midpoint, before
division by the grid and coefficient denominators. -/
def midpointNumerator (Q D aQ bQ m t : ℤ) : ℤ :=
  Q * t * m - aQ * D * (t + m) + bQ * D ^ 2

/-- The midpoint weight is exactly the scaled sample computed by the source. -/
theorem midpointWeight_scale (Q D aQ bQ m t : ℤ)
    (hQ : 0 < Q) (hD : 0 < D) (hm : 0 < 3 * m - D) :
    midpointWeight ((aQ : ℚ) / Q) ((bQ : ℚ) / Q) ((m : ℚ) / D) ((t : ℚ) / D) =
      (3 * (midpointNumerator Q D aQ bQ m t : ℚ)) /
        ((Q : ℚ) * D * ((3 * m - D : ℤ) : ℚ)) := by
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ)
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have hm' : ((3 * m - D : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have heq : (m : ℚ) / D - 1 / 3 = ((3 * m - D : ℤ) : ℚ) / (3 * D) := by
    push_cast
    field_simp
  unfold midpointWeight
  rw [heq]
  simp only [kernel, midpointNumerator, Int.cast_mul, Int.cast_add, Int.cast_sub,
    Int.cast_pow, Int.cast_ofNat] at hm' ⊢
  field_simp

/-- The arithmetic part of the corridor correction, for either value of the
analytic factor `A`. No bound on that factor is assumed here. -/
theorem correction_scale (Q D aQ bQ m x X : ℤ) (A : ℚ)
    (hQ : 0 < Q) (hD : 0 < D) (hm : 0 < 3 * m - D) (hx : 0 < x) :
    let a : ℚ := (aQ : ℚ) / Q
    let b : ℚ := (bQ : ℚ) / Q
    let co : ℤ → ℚ := fun t ↦ (t : ℚ) / D
    let phi := max |midpointWeight a b (co m) (co x)| |midpointWeight a b (co m) (co X)|
    let maxN := max |midpointNumerator Q D aQ bQ m x| |midpointNumerator Q D aQ bQ m X|
    8 * (co X - co x) * phi * A / (co x) =
      ((24 * (X - x) * maxN : ℤ) : ℚ) * A /
        ((Q : ℚ) * D * ((3 * m - D : ℤ) : ℚ) * x) := by
  dsimp only
  have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hm' : (0 : ℚ) < ((3 * m - D : ℤ) : ℚ) := by exact_mod_cast hm
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hden := mul_pos (mul_pos hQ' hD') hm'
  simp only [midpointWeight_scale _ _ _ _ _ _ hQ hD hm, abs_div, abs_of_pos hden,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 3)]
  rw [max_div_div_right hden.le, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 3)]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_max, Int.cast_abs, Int.cast_ofNat] at hm' ⊢
  field_simp
  ring

/-- Intersections of the lower sloping boundary with the left and right edges. -/
def leftEdge (alpha : ℚ) : ℚ := (1 + alpha) / (3 + 2 * alpha)
def rightEdge (alpha : ℚ) : ℚ := (3 - 5 * alpha) / (7 - 10 * alpha)
def wedgeLower (alpha x : ℚ) : ℚ := x + alpha * (1 - 2 * x)

/-- The exact list of `(alpha, L)` profiles in the main and breach verifiers. -/
def profiles : List (ℚ × ℚ) :=
  [(1 / 5, 385 / 1000), (3 / 13, 380 / 1000), (3 / 13, 383 / 1000),
   (5 / 21, 379 / 1000), (5 / 21, 383 / 1000),
   (1 / 7, 385 / 1000), (4 / 25, 381 / 1000), (4 / 25, 383 / 1000),
   (7 / 43, 381 / 1000), (7 / 43, 385 / 1000), (7 / 43, 386 / 1000)]

/-- Arithmetic margins of a tested profile, including a stronger
lower-bound margin to account for two grid floor operations. -/
def profileOK (alpha L : ℚ) : Prop :=
  let d := 1 - 2 * L
  let th := 2 * L - 3 / 4
  let delta := min (4 / 5 - 2 * L) ((5 / 4 - 3 * L) / 4)
  0 ≤ alpha ∧ alpha ≤ 1 / 2 ∧ leftEdge alpha < 3 / 8 ∧ 3 / 8 < L ∧
    L < rightEdge alpha ∧ L + 2 / 10^9 ≤ wedgeLower alpha (leftEdge alpha) ∧
    1 / 5 < d - th ∧ th < delta ∧ 4 * d + th < 1

instance (alpha L : ℚ) : Decidable (profileOK alpha L) := by
  unfold profileOK
  infer_instance

theorem profiles_checked : (profiles.all fun (alpha, L) ↦ decide (profileOK alpha L)) = true := by
  decide +kernel

private theorem floor_margin (D : ℤ) (r : ℚ) (hD : 0 < D) :
    r - 1 / (D : ℚ) < (⌊(D : ℚ) * r⌋ : ℚ) / D := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  apply (lt_div_iff₀ hD').2
  rw [show (r - 1 / (D : ℚ)) * D = (D : ℚ) * r - 1 by field_simp]
  linarith [Int.lt_floor_add_one ((D : ℚ) * r)]

/-- The lower vertical grid endpoint is still above the corridor end after
rounding both horizontal and vertical coordinates down. -/
theorem rounded_vertical_lower (D x : ℤ) (alpha r L : ℚ)
    (hD : 0 < D) (ha : 0 ≤ alpha) (ha' : alpha ≤ 1 / 2)
    (hx : ⌊(D : ℚ) * r⌋ ≤ x) (hL : L + 2 / (D : ℚ) ≤ wedgeLower alpha r) :
    L < (⌊(D : ℚ) * wedgeLower alpha ((x : ℚ) / D)⌋ : ℚ) / D := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hxQ : (⌊(D : ℚ) * r⌋ : ℚ) ≤ x := by exact_mod_cast hx
  have hstep : r - 1 / (D : ℚ) < (x : ℚ) / D :=
    (floor_margin D r hD).trans_le (div_le_div_of_nonneg_right hxQ hD'.le)
  have hmono := mul_le_mul_of_nonneg_left hstep.le (by linarith : 0 ≤ 1 - 2 * alpha)
  have hδ := mul_nonneg ha (by positivity : 0 ≤ 1 / (D : ℚ))
  have hs : wedgeLower alpha r - 1 / (D : ℚ) ≤ wedgeLower alpha ((x : ℚ) / D) := by
    unfold wedgeLower
    linarith
  calc
    L ≤ wedgeLower alpha r - 1 / (D : ℚ) - 1 / (D : ℚ) := by
      rw [show (2 : ℚ) / D = 1 / D + 1 / D by ring] at hL
      linarith
    _ ≤ wedgeLower alpha ((x : ℚ) / D) - 1 / (D : ℚ) := sub_le_sub_right hs _
    _ < _ := floor_margin D _ hD

/-- The source's integer floor midpoint remains in the vertical strip. -/
theorem floorMidpoint_bounds (lo hi : ℤ) (h : lo ≤ hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by
  constructor
  · exact (Int.le_ediv_iff_mul_le (by norm_num)).2 (by omega)
  · exact Int.ediv_le_of_le_mul (by norm_num) (by omega)

/-- A lower strip endpoint above one third forces the centered denominator to
be positive even with the floor midpoint. -/
theorem midpoint_den_positive (D lo hi : ℤ) (hD : 0 < D) (h : lo ≤ hi)
    (hlo : 1 / 3 < (lo : ℚ) / D) : 0 < 3 * ((lo + hi) / 2) - D := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hlo' := (lt_div_iff₀ hD').1 hlo
  have hm : (lo : ℚ) ≤ (((lo + hi) / 2 : ℤ) : ℚ) := by
    exact_mod_cast (floorMidpoint_bounds lo hi h).1
  have hp : (0 : ℚ) < 3 * (((lo + hi) / 2 : ℤ) : ℚ) - (D : ℚ) := by linarith
  exact_mod_cast hp

/-- Every tested corridor row has a positive midpoint denominator once its
upper and lower strip endpoints are ordered. -/
theorem tested_midpoint_den_positive (alpha L : ℚ) (hp : (alpha, L) ∈ profiles)
    (x hi : ℤ)
    (hx : ⌊(10^9 : ℚ) * leftEdge alpha⌋ ≤ x)
    (h : ⌊(10^9 : ℚ) * wedgeLower alpha ((x : ℚ) / 10^9)⌋ ≤ hi) :
    0 < 3 * ((⌊(10^9 : ℚ) * wedgeLower alpha ((x : ℚ) / 10^9)⌋ + hi) / 2) - 10^9 := by
  have hc : profileOK alpha L :=
    of_decide_eq_true ((List.all_eq_true.mp profiles_checked) (alpha, L) hp)
  rcases hc with ⟨ha, ha', _, hL, _, hmargin, _⟩
  have hr := rounded_vertical_lower (10^9) x alpha (leftEdge alpha) L
    (by norm_num) ha ha' hx hmargin
  apply midpoint_den_positive (10^9) _ _ (by norm_num) h
  linarith

end OddTwin.Certs.P57
