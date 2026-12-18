module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact rational margins for characteristic-three closure

Section 3.3 of *On Twin Primes and Goldbach Representations over Finite Fields*.
These statements certify the degree geometry, not the analytic cancellation.
-/

@[expose] public section

namespace OddTwin.Certs.Char3

/-- First minimal-prime cutoff. -/
def d₁ : ℚ := 61 / 200

/-- Second minimal-prime cutoff. -/
def d₂ : ℚ := 41 / 162

/-- The four margins in the fourth-moment reflection criterion. -/
def ReflectionMargins (u v a b c d : ℚ) : Prop :=
  a ≤ 2 * v + 3 * u - 2 ∧ b ≤ 4 * v + 3 * u - 3 ∧ c ≤ 9 * v + 2 * u - 5 ∧
    d ≤ 1 - 3 * v + 2 * u

/-- The first cutoff and the complementary-subset split have the stated exact margins. -/
theorem first_cutoff_constants :
    1 - 3 * d₁ = 17 / 200 ∧
    1 - d₁ - 2 * (17 / 50) = 3 / 200 ∧
    (2 : ℚ) - 5 * (17 / 50) = 3 / 10 ∧
    5 * d₁ = 305 / 200 ∧
    1 - (17 / 50) - d₁ = 71 / 200 ∧
    1 < 4 * d₁ ∧
    1 - 2 * d₁ = 39 / 100 ∧
    1 - 2 * d₁ < 79 / 200 ∧
    79 / 200 < 2 * d₁ ∧
    (79 : ℚ) / 200 < 1 / 2 ∧
    2 - 5 * (79 / 200 : ℚ) = 1 / 40 ∧
    (1 : ℚ) - 79 / 200 - 17 / 50 = 53 / 200 := by
  norm_num [d₁]

/-- Non-strict form of the two subrange 1a single-row margins. -/
theorem first_cutoff_margins {u v : ℚ} (hu₀ : 0 ≤ u) (hu : u ≤ 17 / 50)
    (hv : v ≤ d₁) :
    v + 2 * u ≤ 197 / 200 ∧ 5 * v - u ≤ 305 / 200 ∧ 71 / 200 ≤ 1 - u - v := by
  dsimp [d₁] at hv
  constructor
  · linarith
  constructor <;> linarith

/-- Margins for the signed marks obtained by restoring the discarded factorizations. -/
theorem first_restored_mark_margins {u v : ℚ} (hu₀ : 0 ≤ u) (hu : u ≤ 17 / 50)
    (hv₀ : 0 ≤ v) (hv : v ≤ 79 / 200) :
    1 / 40 ≤ 2 - 5 * max u v + min u v ∧ 53 / 200 ≤ 1 - u - v := by
  constructor
  · rcases le_total u v with h | h
    · rw [max_eq_right h, min_eq_left h]
      linarith
    · rw [max_eq_left h, min_eq_right h]
      linarith
  · linarith

/-- Exact constants from the second low-range cutoff. -/
theorem second_cutoff_constants :
    1 + (17 : ℚ) / 50 - 3 * d₂ = 392 / 675 ∧
    1 - d₂ - 2 * (10 / 27) = 1 / 162 ∧
    (2 : ℚ) - 5 * (10 / 27) = 4 / 27 ∧
    5 * d₂ - 17 / 50 = 1874 / 2025 ∧
    (1874 : ℚ) / 2025 < 2 ∧
    4 * d₂ = 82 / 81 ∧ 1 < 4 * d₂ := by
  norm_num [d₂]

/-- In subrange 1b the deletion and single-row inequalities both have slack. -/
theorem second_cutoff_margins {u : ℚ} (hu₀ : 17 / 50 < u) (hu : u ≤ 10 / 27) :
    d₂ + 2 * u ≤ 161 / 162 ∧ 5 * d₂ - u < 1874 / 2025 ∧
      2 - 5 * u ≥ 4 / 27 := by
  unfold d₂
  constructor
  · linarith
  constructor <;> linarith

/-- Closed rectangle used to reflect the restored high marks in subrange 1b. -/
def InReflectionRectangle (u v : ℚ) : Prop :=
  17 / 50 ≤ u ∧ u ≤ 10 / 27 ∧ 1 / 2 ≤ v ∧ v ≤ 11 / 20

/-- Each reflection expression is bounded below by its exact rectangle minimum. -/
theorem rectangle_margins {u v : ℚ} (h : InReflectionRectangle u v) :
    ReflectionMargins u v (1 / 50) (1 / 50) (9 / 50) (3 / 100) := by
  rcases h with ⟨hu, _, hv, hV⟩
  unfold ReflectionMargins
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The minima in `rectangle_margins` are attained on the indicated corners. -/
theorem rectangle_minimizers :
    InReflectionRectangle (17 / 50) (1 / 2) ∧
    InReflectionRectangle (17 / 50) (11 / 20) ∧
    (2 : ℚ) * (1 / 2) + 3 * (17 / 50) - 2 = 1 / 50 ∧
    (4 : ℚ) * (1 / 2) + 3 * (17 / 50) - 3 = 1 / 50 ∧
    (9 : ℚ) * (1 / 2) + 2 * (17 / 50) - 5 = 9 / 50 ∧
    (1 : ℚ) - 3 * (11 / 20) + 2 * (17 / 50) = 3 / 100 := by
  norm_num [InReflectionRectangle]

/-- The low/low pairing has uniform positive margins before the analytic argument. -/
theorem low_pair_margins {u v : ℚ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 10 / 27) :
    4 / 27 ≤ 2 - 5 * v + u ∧ 7 / 27 ≤ 1 - u - v := by
  constructor <;> linarith

/-- The closed ordered triangle of high marks in Section 3.3. -/
def InHighTriangle (u v : ℚ) : Prop := 10 / 27 ≤ u ∧ u ≤ v ∧ v ≤ 11 / 20

/-- The lower side of the split, including the dividing boundary. -/
def InHighLower (u v : ℚ) : Prop := InHighTriangle u v ∧ 1 / 486 ≤ 2 - 5 * v + u

/-- The upper side of the split, including the dividing boundary. -/
def InHighUpper (u v : ℚ) : Prop := InHighTriangle u v ∧ 2 - 5 * v + u ≤ 1 / 486

/-- The dividing boundary is retained on both sides, and the split covers the triangle. -/
theorem high_triangle_split (u v : ℚ) :
    InHighTriangle u v ↔ InHighLower u v ∨ InHighUpper u v := by
  constructor
  · intro h
    rcases le_total (1 / 486 : ℚ) (2 - 5 * v + u) with hl | hh
    · exact Or.inl ⟨h, hl⟩
    · exact Or.inr ⟨h, hh⟩
  · rintro (h | h) <;> exact h.1

/-- On the lower side the diagonal endpoint supplies all required bounds. -/
theorem high_lower_margins {u v : ℚ} (h : InHighLower u v) :
    v ≤ 971 / 1944 ∧
    1 / 486 ≤ 2 - 5 * v + u ∧ 1 / 972 ≤ 1 - u - v ∧ 1 / 1944 ≤ 1 / 2 - v := by
  rcases h with ⟨⟨_, huv, _⟩, hsplit⟩
  exact ⟨by linarith, hsplit, by linarith, by linarith⟩

/-- The lower-side diagonal endpoint attains its three nontrivial bounds. -/
theorem high_lower_endpoint :
    InHighLower (971 / 1944) (971 / 1944) ∧
    2 - 5 * (971 / 1944 : ℚ) + 971 / 1944 = 1 / 486 ∧
    (1 : ℚ) - 2 * (971 / 1944) = 1 / 972 ∧
    (1 : ℚ) / 2 - 971 / 1944 = 1 / 1944 := by
  norm_num [InHighLower, InHighTriangle]

/-- On the upper side all four reflection margins are strictly positive. -/
theorem high_upper_margins {u v : ℚ} (h : InHighUpper u v) :
    1151 / 2430 ≤ v ∧ ReflectionMargins u v (71 / 1215) (7 / 1215) (1 / 270)
      (49 / 540) := by
  rcases h with ⟨⟨hu, _, hv⟩, hsplit⟩
  unfold ReflectionMargins
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The upper-side minima are attained at the dividing-line and top-left endpoints. -/
theorem high_upper_minimizers :
    InHighUpper (10 / 27) (1151 / 2430) ∧ InHighUpper (10 / 27) (11 / 20) ∧
    (2 : ℚ) - 5 * (1151 / 2430) + 10 / 27 = 1 / 486 ∧
    (2 : ℚ) * (1151 / 2430) + 3 * (10 / 27) - 2 = 71 / 1215 ∧
    (4 : ℚ) * (1151 / 2430) + 3 * (10 / 27) - 3 = 7 / 1215 ∧
    (9 : ℚ) * (1151 / 2430) + 2 * (10 / 27) - 5 = 1 / 270 ∧
    (1 : ℚ) - 3 * (11 / 20) + 2 * (10 / 27) = 49 / 540 := by
  norm_num [InHighUpper, InHighTriangle]

/-- A common rational lower bound for the four high-side reflection margins. -/
theorem high_upper_uniform_margin {u v : ℚ} (h : InHighUpper u v) :
    ReflectionMargins u v (1 / 270) (1 / 270) (1 / 270) (1 / 270) := by
  rcases (high_upper_margins h).2 with ⟨ha, hb, hc, hd⟩
  exact ⟨by linarith, by linarith, hc, by linarith⟩

end OddTwin.Certs.Char3
