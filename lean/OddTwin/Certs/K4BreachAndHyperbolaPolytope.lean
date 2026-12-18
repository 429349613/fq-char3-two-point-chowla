module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational polytopes for the K4 breach and Möbius–hyperbola core

The barycentric and slice descriptions identify the actual half-plane
intersections from Sections 2, 6.1–6.2 and 6.5.  All areas are exact
shoelace areas; no analytic dispersion estimate is asserted here.
-/

@[expose] public section

namespace OddTwin.Certs.Polytope

abbrev Point := ℚ × ℚ

/-- Exact barycentric coordinates in an ordered triangle. -/
def Barycentric (a b c : Point) (u v x y z : ℚ) : Prop :=
  x + y + z = 1 ∧ u = x * a.1 + y * b.1 + z * c.1 ∧
    v = x * a.2 + y * b.2 + z * c.2

/-- Membership in the closed triangle with the listed three vertices. -/
def InTriangle (a b c : Point) (u v : ℚ) : Prop :=
  ∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ Barycentric a b c u v x y z

/-- Half-plane description of the ordered residual triangle. -/
def InRem (u v : ℚ) : Prop :=
  1 / 3 ≤ u ∧ u ≤ v ∧ v ≤ 4 * u - 1 ∧ 5 * v + 2 * u ≤ 3

/-- The actual breach in Theorem 6.2(3) uses strict cuts. -/
def InBreach (u v : ℚ) : Prop := InRem u v ∧ 9 < 14 * u + 8 * v ∧ 3 < u + 6 * v

/-- The weak inequalities give the closed breach triangle for the area calculation. -/
def InClosedBreach (u v : ℚ) : Prop := InRem u v ∧ 9 ≤ 14 * u + 8 * v ∧ 3 ≤ u + 6 * v

/-- The ABC region in the paper, with its strict added cut. -/
def InABC (u v : ℚ) : Prop := InRem u v ∧ 12 < 5 * u + 23 * v

/-- The enlarged three-killer region in Theorem 1.3(2). -/
def InEnlarged (u v : ℚ) : Prop := InRem u v ∧ 3 < u + 6 * v

def remA : Point := (1 / 3, 1 / 3)
def remB : Point := (4 / 11, 5 / 11)
def remC : Point := (3 / 7, 3 / 7)
def breachA : Point := (7 / 18, 4 / 9)
def breachB : Point := (15 / 38, 33 / 76)
def abcA : Point := (35 / 97, 43 / 97)
def enlargedA : Point := (9 / 25, 11 / 25)

/-- Exact equivalence between the half-planes and residual-triangle vertices. -/
theorem rem_vertices (u v : ℚ) : InRem u v ↔ InTriangle remA remB remC u v := by
  constructor
  · rintro ⟨_, huv, h₁, h₂⟩
    refine ⟨3 * (3 - 2 * u - 5 * v) / 2, 11 * (v - u), 7 * (4 * u - 1 - v) / 2,
      by linarith, by linarith, by linarith, ?_⟩
    norm_num [Barycentric, remA, remB, remC]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    norm_num [Barycentric, remA, remB, remC] at h
    rcases h with ⟨hs, hu, hv⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The closed breach triangle has exactly the three listed vertices. -/
theorem closed_breach_vertices (u v : ℚ) :
    InClosedBreach u v ↔ InTriangle breachA breachB remC u v := by
  constructor
  · rintro ⟨⟨_, _, _, h₀⟩, h₁, h₂⟩
    refine ⟨18 * (u + 6 * v - 3), 76 * (3 - 2 * u - 5 * v) / 3,
      7 * (14 * u + 8 * v - 9) / 3, by linarith, by linarith, by linarith, ?_⟩
    norm_num [Barycentric, breachA, breachB, remC]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    norm_num [Barycentric, breachA, breachB, remC] at h
    rcases h with ⟨hs, hu, hv⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Exactly the two barycentric coordinates for the strict cuts must be positive. -/
theorem breach_vertices (u v : ℚ) :
    InBreach u v ↔ ∃ x y z : ℚ, 0 < x ∧ 0 ≤ y ∧ 0 < z ∧
      Barycentric breachA breachB remC u v x y z := by
  constructor
  · rintro ⟨⟨_, _, _, h₀⟩, h₁, h₂⟩
    refine ⟨18 * (u + 6 * v - 3), 76 * (3 - 2 * u - 5 * v) / 3,
      7 * (14 * u + 8 * v - 9) / 3, by linarith, by linarith, by linarith, ?_⟩
    norm_num [Barycentric, breachA, breachB, remC]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    norm_num [Barycentric, breachA, breachB, remC] at h
    rcases h with ⟨hs, hu, hv⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Barycentric description of the ABC region, preserving its strict cut. -/
theorem abc_vertices (u v : ℚ) :
    InABC u v ↔ ∃ x y z : ℚ, 0 ≤ x ∧ 0 < y ∧ 0 ≤ z ∧
      Barycentric abcA remB remC u v x y z := by
  constructor
  · rintro ⟨⟨_, _, h₀, h₁⟩, h₂⟩
    refine ⟨97 * (3 - 2 * u - 5 * v) / 6, 11 * (5 * u + 23 * v - 12) / 3,
      7 * (4 * u - 1 - v) / 2, by linarith, by linarith, by linarith, ?_⟩
    norm_num [Barycentric, abcA, remB, remC]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    norm_num [Barycentric, abcA, remB, remC] at h
    rcases h with ⟨hs, hu, hv⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩

/-- Barycentric description of the enlarged three-killer region. -/
theorem enlarged_vertices (u v : ℚ) :
    InEnlarged u v ↔ ∃ x y z : ℚ, 0 ≤ x ∧ 0 < y ∧ 0 ≤ z ∧
      Barycentric enlargedA remB remC u v x y z := by
  constructor
  · rintro ⟨⟨_, _, h₀, h₁⟩, h₂⟩
    refine ⟨25 * (3 - 2 * u - 5 * v) / 2, 11 * (u + 6 * v - 3),
      7 * (4 * u - 1 - v) / 2, by linarith, by linarith, by linarith, ?_⟩
    norm_num [Barycentric, enlargedA, remB, remC]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    norm_num [Barycentric, enlargedA, remB, remC] at h
    rcases h with ⟨hs, hu, hv⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩

/-- Twice the oriented area contribution of a directed polygon edge. -/
def cross (a b : Point) : ℚ := a.1 * b.2 - a.2 * b.1

/-- Sum of the oriented area contributions for successive edges. -/
def edgeSum (first : Point) : Point → List Point → ℚ
  | prev, [] => cross prev first
  | prev, next :: rest => cross prev next + edgeSum first next rest

/-- Euclidean area of a simple polygon, by the rational shoelace formula. -/
def polygonArea : List Point → ℚ
  | [] => 0
  | first :: rest => |edgeSum first first rest| / 2

/-- Exact residual triangle, breach, ABC and enlarged-region areas. -/
theorem triangle_areas :
    polygonArea [remA, remB, remC] = 1 / 231 ∧
    polygonArea [breachA, breachB, remC] = 1 / 6384 ∧
    polygonArea [abcA, remB, remC] = 3 / 7469 ∧
    polygonArea [enlargedA, remB, remC] = 1 / 1925 := by
  norm_num [polygonArea, edgeSum, cross, remA, remB, remC, breachA, breachB, abcA, enlargedA]

/-- Exact proportions stated in Theorems 1.3 and 6.2. -/
theorem area_proportions :
    polygonArea [breachA, breachB, remC] / polygonArea [remA, remB, remC] = 11 / 304 ∧
    polygonArea [enlargedA, remB, remC] / polygonArea [remA, remB, remC] = 3 / 25 := by
  rw [triangle_areas.1, triangle_areas.2.1, triangle_areas.2.2.2]
  norm_num

/-- The breach extends to exactly the stated penetration, attained at `breachB`
on the closure (it is an infimum for the region with the strict cuts). -/
theorem breach_penetration :
    (∀ u v : ℚ, InClosedBreach u v → -(3 / 76) ≤ 5 * v + 2 * u - 3) ∧
    InClosedBreach breachB.1 breachB.2 ∧
    5 * breachB.2 + 2 * breachB.1 - 3 = -(3 / 76) := by
  constructor
  · intro u v h
    obtain ⟨x, y, z, hx, hy, hz, hb⟩ := (closed_breach_vertices u v).mp h
    norm_num [Barycentric, breachA, breachB, remC] at hb
    rcases hb with ⟨hs, hu, hv⟩
    linarith
  · norm_num [InClosedBreach, InRem, breachB]

/-- Geometry used in the first two pieces of Theorem 6.2(3). -/
theorem breach_piece_margins {u v : ℚ} (h : InBreach u v) :
    u < v ∧ 3 < 5 * v + 3 * u ∧ 2 < 2 * u + 3 * v ∧
    1 - u - v < (1 + v - u) / 4 ∧ v - u < 1 - u - v := by
  rcases h with ⟨⟨hu, huv, hv₀, hv₁⟩, h₁, h₂⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Normalized saving in the K4 bootstrap. -/
def tauFull (a h r j : ℚ) : ℚ := max 0 (min (4 * h) (min (2 * (a + h) - r) (r + h - a + j)))

/-- The full prefactor-versus-saving comparison, uniformly across the entire
factor-degree interval of the third breach piece. -/
theorem breach_saving {u v a : ℚ} (h : InBreach u v)
    (ha : (1 - u) / 2 ≤ a) (hA : a ≤ 1 - u - (u + v) / 3) :
    a + 4 * (1 - u - v) - (1 - u) < tauFull a (1 - u - v) (1 - v) 0 ∧
    1 - u - a < 1 - v := by
  rcases h with ⟨⟨hu, huv, hv₀, hv₁⟩, h₁, h₂⟩
  refine ⟨?_, by linarith⟩
  unfold tauFull
  exact lt_of_lt_of_le (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (le_max_right _ _)

/-- The ordered upper-triangle core after wing, strip and reflection clipping.
The reflection cut removes the region where both reflection margins are
strictly positive; its complement retains either weak inequality. -/
def InHyperbolaCore (u v : ℚ) : Prop :=
  0 ≤ u ∧ u ≤ v ∧ v ≤ 1 / 2 ∧ u + v ≤ 6 / 7 ∧
    (3 * u + 4 * v ≤ 3 ∨ 2 * u + 9 * v ≤ 5)

/-- Piecewise affine description of the upper edge of the six-vertex core. -/
def coreCeiling (u : ℚ) : ℚ :=
  if u ≤ 1 / 3 then 1 / 2
  else if u ≤ 7 / 19 then (3 - 3 * u) / 4
  else if u ≤ 19 / 49 then (5 - 2 * u) / 9
  else 6 / 7 - u

/-- Exact clipping equivalence, proved across the complete ordered domain. -/
theorem hyperbola_core_slices (u v : ℚ) :
    InHyperbolaCore u v ↔ 0 ≤ u ∧ u ≤ 3 / 7 ∧ u ≤ v ∧ v ≤ coreCeiling u := by
  unfold InHyperbolaCore coreCeiling
  by_cases h₀ : u ≤ 1 / 3
  · rw [ite_eq_left h₀]
    constructor
    · rintro ⟨hu, huv, hv, -, -⟩
      exact ⟨hu, by linarith, huv, hv⟩
    · rintro ⟨hu, -, huv, hv⟩
      exact ⟨hu, huv, hv, by linarith, Or.inl (by linarith)⟩
  rw [ite_eq_right h₀]
  have h₀' : 1 / 3 < u := lt_of_not_ge h₀
  by_cases h₁ : u ≤ 7 / 19
  · rw [ite_eq_left h₁]
    constructor
    · rintro ⟨hu, huv, -, -, hv | hv⟩ <;>
        exact ⟨hu, by linarith, huv, by linarith⟩
    · rintro ⟨hu, -, huv, hv⟩
      exact ⟨hu, huv, by linarith, by linarith, Or.inl (by linarith)⟩
  rw [ite_eq_right h₁]
  have h₁' : 7 / 19 < u := lt_of_not_ge h₁
  by_cases h₂ : u ≤ 19 / 49
  · rw [ite_eq_left h₂]
    constructor
    · rintro ⟨hu, huv, -, -, hv | hv⟩ <;>
        exact ⟨hu, by linarith, huv, by linarith⟩
    · rintro ⟨hu, -, huv, hv⟩
      exact ⟨hu, huv, by linarith, by linarith, Or.inr (by linarith)⟩
  rw [ite_eq_right h₂]
  have h₂' : 19 / 49 < u := lt_of_not_ge h₂
  constructor
  · rintro ⟨hu, huv, -, hv, -⟩
    exact ⟨hu, by linarith, huv, by linarith⟩
  · rintro ⟨hu, -, huv, hv⟩
    exact ⟨hu, huv, by linarith, by linarith, Or.inr (by linarith)⟩

/-- The polygon is ordered clockwise and closed by its diagonal edge. -/
def coreVertices : List Point :=
  [(0, 0), (0, 1 / 2), (1 / 3, 1 / 2), (7 / 19, 9 / 19), (19 / 49, 23 / 49), remC]

/-- The stated breakpoints are exact and are on the upper boundary. -/
theorem hyperbola_core_breakpoints :
    coreCeiling 0 = 1 / 2 ∧ coreCeiling (1 / 3) = 1 / 2 ∧
    coreCeiling (7 / 19) = 9 / 19 ∧ coreCeiling (19 / 49) = 23 / 49 ∧
    coreCeiling (3 / 7) = 3 / 7 := by
  norm_num [coreCeiling]

/-- Exact half-core, full core, eliminated area, and eliminated proportion. -/
theorem hyperbola_core_areas :
    polygonArea coreVertices = 4667 / 39102 ∧
    2 * polygonArea coreVertices = 4667 / 19551 ∧
    1 / 2 - 2 * polygonArea coreVertices = 10217 / 39102 ∧
    (1 / 2 - 2 * polygonArea coreVertices) / (1 / 2) = 10217 / 19551 := by
  norm_num [polygonArea, edgeSum, cross, coreVertices, remC]

end OddTwin.Certs.Polytope
