import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chen §19.3 Middle-Square Rectangle Definitions (Author: nap)
Exact rational formulas for the `0.01 × 0.01` rectangles (`24 ≤ j ≤ i ≤ 48`, `8i + 5j ≤ 600`),
together with exact `ℕ` integer-scaled numerators/denominators and bridge lemmas.
-/

namespace ChenPos

/-- Exact rational parameters of rectangle `(i, j)`. -/
def dYpQ (i : ℕ) : ℚ :=
  min (1 - 2 * ((i + 1 : ℚ) / 100)) ((1 + (i : ℚ) / 100) / 4) - 1 / 10000

def R1Q (i j : ℕ) : ℚ :=
  min ((1 - 2 * ((j + 1 : ℚ) / 100)) / 6) ((199 / 100 : ℚ) * dYpQ i)

def HQ (i j : ℕ) : ℚ := R1Q i j / 2

def dXpQ (i j : ℕ) : ℚ :=
  min ((j : ℚ) / 100) (1 - 2 * ((j + 1 : ℚ) / 100) - 2 * R1Q i j) - 1 / 10000

def JQ (a b : ℚ) : ℚ :=
  let c : ℚ := 46 / 100
  ((b - c) * |b - c| - (a - c) * |a - c|) / 2

def DQ (t d : ℚ) : ℚ := max (1 / t) ((568 / 1000 : ℚ) / d)

def rectRetained (i j : ℕ) : Bool :=
  decide (8 * i + 5 * j ≤ 600) && decide (dYpQ i < (j + 1 : ℚ) / 100)

/-- Exact §19.3 rectangle contribution (`0` if Rule-4 or `e ≤ dYp`). -/
def rectTermQ (i j : ℕ) : ℚ :=
  if rectRetained i j then
    let a : ℚ := (i : ℚ) / 100; let b : ℚ := ((i + 1 : ℚ) / 100)
    let l : ℚ := (j : ℚ) / 100; let e : ℚ := ((j + 1 : ℚ) / 100)
    JQ a b * JQ l e * DQ a (dXpQ i j) * DQ (1 - b) (dXpQ i j) * DQ l (dYpQ i) * 2 / R1Q i j
  else 0

/-- Exact safety predicate on an active rectangle (`8i + 5j ≤ 600`). -/
def rectSafeQ (i j : ℕ) : Prop :=
  let a : ℚ := (i : ℚ) / 100; let b : ℚ := ((i + 1 : ℚ) / 100)
  let l : ℚ := (j : ℚ) / 100; let e : ℚ := ((j + 1 : ℚ) / 100)
  let dy := dYpQ i; let r1 := R1Q i j; let dx := dXpQ i j
  0 < dy ∧ 0 < r1 ∧ HQ i j < dy ∧ 0 < dx ∧
  e + r1 < 1 / 2 ∧ dx < l ∧ dx + 2 * (e + r1) < 1 ∧ dy < (1 + a) / 4 ∧ dy + 2 * b < 1

-- Exact integer-scaled numerators (`dYp = dYpN/10⁴`, `R1 = R1N/3·10⁶`, `dXp = dXpN/1.5·10⁶`).
def dYpN (i : ℕ) : ℕ := min (10000 - 200 * (i + 1)) (25 * (100 + i)) - 1
def R1N (i j : ℕ) : ℕ := min (5000 * (100 - 2 * (j + 1))) (597 * dYpN i)
def dXpN (i j : ℕ) : ℕ := min (15000 * j) (1500000 - 30000 * (j + 1) - R1N i j) - 150
def JN (i : ℕ) : ℕ := if i ≤ 45 then 91 - 2 * i else 2 * i - 91

def rectNum (i j : ℕ) : ℕ :=
  let dx := dXpN i j; let dy := dYpN i
  JN i * JN j * max (100 * dx) (852000 * i) * max (100 * dx) (852000 * (99 - i)) *
    max (100 * dy) (5680 * j) * 6000000

def rectDen (i j : ℕ) : ℕ :=
  400000000 * i * dXpN i j * (99 - i) * dXpN i j * j * dYpN i * R1N i j

def checkSafeNat (i j : ℕ) : Bool :=
  let dy := dYpN i; let r1 := R1N i j; let dx := dXpN i j
  decide (24 ≤ j ∧ j ≤ i ∧ i ≤ 48 ∧ 8 * i + 5 * j ≤ 600 ∧
    0 < dy ∧ 0 < r1 ∧ r1 < 600 * dy ∧ 0 < dx ∧
    30000 * (j + 1) + r1 < 1500000 ∧
    dx < 15000 * j ∧ dx + 30000 * (j + 1) + r1 < 1500000 ∧
    dy < 25 * (100 + i) ∧ dy + 200 * (i + 1) < 10000)

def checkEntry (t : ℕ × ℕ × ℕ) : Bool :=
  let (i, j, u) := t
  checkSafeNat i j &&
  (if dYpN i < 100 * (j + 1) then decide (rectNum i j * 1000000000 ≤ u * rectDen i j)
   else decide (u = 0))

def checkEntries (xs : List (ℕ × ℕ × ℕ)) : Bool := xs.all checkEntry
def sumU (xs : List (ℕ × ℕ × ℕ)) : ℕ := (xs.map (fun t => t.2.2)).sum

def activePairs (lo hi : ℕ) : List (ℕ × ℕ) :=
  (List.range (hi + 1 - lo)).flatMap fun d =>
    let i := lo + d
    (List.range (i + 1 - 24)).filterMap fun k =>
      let j := 24 + k; if 8 * i + 5 * j ≤ 600 then some (i, j) else none

def countRetained (lo hi : ℕ) : ℕ :=
  ((activePairs lo hi).filter fun p => decide (dYpN p.1 < 100 * (p.2 + 1))).length

def groupSumQ (lo hi : ℕ) : ℚ :=
  ((activePairs lo hi).map fun p => rectTermQ p.1 p.2).sum

private lemma min_div_div_right_q {a b c : ℚ} (hc : 0 < c) : min (a / c) (b / c) = min a b / c := by
  simp only [min_def]; split_ifs with h1 h2 h2 <;> try rfl
  · exfalso; exact h2 ((div_le_div_iff_of_pos_right hc).mp h1)
  · exfalso; exact h1 ((div_le_div_iff_of_pos_right hc).mpr h2)

lemma dYpQ_eq {i : ℕ} (hi : i ≤ 48) : dYpQ i = (dYpN i : ℚ) / 10000 := by
  unfold dYpQ dYpN
  have h1 : (1 - 2 * ((i + 1 : ℚ) / 100)) = ((10000 - 200 * (i + 1) : ℕ) : ℚ) / 10000 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ((1 + (i : ℚ) / 100) / 4) = ((25 * (100 + i) : ℕ) : ℚ) / 10000 := by push_cast; ring
  have hm : min ((10000 - 200 * (i + 1) : ℕ) : ℚ) ((25 * (100 + i) : ℕ) : ℚ) =
      ((min (10000 - 200 * (i + 1)) (25 * (100 + i)) : ℕ) : ℚ) := by
    simp only [min_def, Nat.cast_le]; split_ifs <;> rfl
  rw [h1, h2, min_div_div_right_q (by norm_num : (0 : ℚ) < 10000), hm, Nat.cast_sub (by omega)]
  push_cast; ring

lemma R1Q_eq {i j : ℕ} (hi : i ≤ 48) (hj : j ≤ 48) : R1Q i j = (R1N i j : ℚ) / 3000000 := by
  unfold R1Q R1N; rw [dYpQ_eq hi]
  have h1 : ((1 - 2 * ((j + 1 : ℚ) / 100)) / 6) =
      ((5000 * (100 - 2 * (j + 1)) : ℕ) : ℚ) / 3000000 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ((199 / 100 : ℚ) * ((dYpN i : ℚ) / 10000)) = ((597 * dYpN i : ℕ) : ℚ) / 3000000 := by
    push_cast; ring
  have hm : min ((5000 * (100 - 2 * (j + 1)) : ℕ) : ℚ) ((597 * dYpN i : ℕ) : ℚ) =
      ((min (5000 * (100 - 2 * (j + 1))) (597 * dYpN i) : ℕ) : ℚ) := by
    by_cases h : 5000 * (100 - 2 * (j + 1)) ≤ 597 * dYpN i
    · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
    · have h' : 597 * dYpN i ≤ 5000 * (100 - 2 * (j + 1)) := Nat.le_of_not_ge h
      rw [min_eq_right h', min_eq_right (by exact_mod_cast h')]
  rw [h1, h2, min_div_div_right_q (by norm_num : (0 : ℚ) < 3000000), hm]

lemma dXpQ_eq {i j : ℕ} (hi : i ≤ 48) (hj : 1 ≤ j ∧ j ≤ 48)
    (hsub : 30000 * (j + 1) + R1N i j + 150 ≤ 1500000) :
    dXpQ i j = (dXpN i j : ℚ) / 1500000 := by
  unfold dXpQ dXpN; rw [R1Q_eq hi hj.2]
  have h1 : ((j : ℚ) / 100) = ((15000 * j : ℕ) : ℚ) / 1500000 := by push_cast; ring
  have h2 : (1 - 2 * ((j + 1 : ℚ) / 100) - 2 * ((R1N i j : ℚ) / 3000000)) =
      ((1500000 - 30000 * (j + 1) - R1N i j : ℕ) : ℚ) / 1500000 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hm : min ((15000 * j : ℕ) : ℚ) ((1500000 - 30000 * (j + 1) - R1N i j : ℕ) : ℚ) =
      ((min (15000 * j) (1500000 - 30000 * (j + 1) - R1N i j) : ℕ) : ℚ) := by
    simp only [min_def, Nat.cast_le]; split_ifs <;> rfl
  rw [h1, h2, min_div_div_right_q (by norm_num : (0 : ℚ) < 1500000), hm, Nat.cast_sub (by omega)]
  push_cast; ring

lemma JQ_eq {i : ℕ} (hi : i ≤ 48) : JQ ((i : ℚ) / 100) ((i + 1 : ℚ) / 100) = (JN i : ℚ) / 20000 := by
  unfold JQ JN; dsimp only
  by_cases h : i ≤ 45
  · have hiq : (i : ℚ) ≤ 45 := by exact_mod_cast h
    rw [ite_eq_left h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      Nat.cast_sub (by omega)]; push_cast; ring
  · have hiq : (46 : ℚ) ≤ i := by exact_mod_cast (by omega : 46 ≤ i)
    rw [ite_eq_right h, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      Nat.cast_sub (by omega)]; push_cast; ring

end ChenPos
