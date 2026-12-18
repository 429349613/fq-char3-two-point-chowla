module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact dual certificates for the K4 linear programs

An integer row of arity `n` has coefficients in slots `0, …, n - 1` and a right
side (or objective constant) in slot `n`. Clearing a rational row's denominators
by a positive factor preserves every inequality. All variables are nonnegative,
as in the source two-phase exact simplex. Certificates use natural numerators
and a positive natural denominator. The checker computes only with integers;
its soundness theorem applies to every rational feasible point.
-/

@[expose] public section

namespace OddTwin.Certs.K4LP

open scoped BigOperators

abbrev Row := Array ℤ
abbrev Table := Array Row

/-- The coefficient of a row, with absent coefficients understood as zero. -/
def coefficient (r : Row) (j : ℕ) : ℤ := (r[j]?).getD 0

/-- The row at the indicated dictionary index. -/
def row (m : Table) (i : ℕ) : Row := (m[i]?).getD #[]

/-- A single scaled objective or constraint system. -/
structure Problem where
  rows : List ℕ
  target : Row

/-- Integer numerators of the nonnegative dual multipliers and their common denominator.
The first component of a term is the global row index, not its local position. -/
structure BoundCert where
  denominator : ℕ
  terms : List (ℕ × ℕ)

/-- Natural-weighted combination of the indicated column. -/
def combined (m : Table) (terms : List (ℕ × ℕ)) (j : ℕ) : ℤ :=
  (terms.map fun t => (t.2 : ℤ) * coefficient (row m t.1) j).sum

/-- Integer-only weak duality checker. -/
def check (n : ℕ) (m : Table) (p : Problem) (d : BoundCert) : Bool :=
  decide (0 < d.denominator) &&
  d.terms.all (fun t => decide (t.1 ∈ p.rows)) &&
  (List.range n).all (fun j =>
    decide ((d.denominator : ℤ) * coefficient p.target j ≤ combined m d.terms j)) &&
  decide (combined m d.terms n + (d.denominator : ℤ) * coefficient p.target n ≤ 0)

/-- Evaluate the homogeneous part of an integer row on a rational vector. -/
noncomputable def linear {n : ℕ} (r : Row) (x : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (coefficient r j.val : ℚ) * x j

/-- Standard nonnegative feasibility for the source linear programs. -/
def Feasible {n : ℕ} (m : Table) (p : Problem) (x : Fin n → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i ∈ p.rows, linear (row m i) x ≤ coefficient (row m i) n

private theorem combined_cons (m : Table) (t : ℕ × ℕ) (ts : List (ℕ × ℕ)) (j : ℕ) :
    combined m (t :: ts) j = (t.2 : ℤ) * coefficient (row m t.1) j + combined m ts j := rfl

private theorem combined_le (n : ℕ) (m : Table) (p : Problem) (x : Fin n → ℚ)
    (hx : Feasible m p x) (terms : List (ℕ × ℕ)) (hterm : ∀ t ∈ terms, t.1 ∈ p.rows) :
    (∑ j : Fin n, (combined m terms j.val : ℚ) * x j) ≤ (combined m terms n : ℚ) := by
  induction terms with
  | nil => simp [combined]
  | cons t ts ih =>
    have hi := ih (fun w hw => hterm w (List.mem_cons_of_mem _ hw))
    have ht := hx.2 t.1 (hterm t (List.mem_cons_self))
    have hw : (0 : ℚ) ≤ t.2 := by positivity
    have htm := mul_le_mul_of_nonneg_left ht hw
    simp_rw [combined_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add htm hi

/-- A successful integer check proves non-positive affine objective for every
rational feasible vector, with no floating-point or unproved solver assumption. -/
theorem check_sound {n : ℕ} {m : Table} {p : Problem} {d : BoundCert}
    (h : check n m p d = true) (x : Fin n → ℚ) (hx : Feasible m p x) :
    linear p.target x + coefficient p.target n ≤ 0 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨⟨hd, hterm⟩, hcol⟩, hlast⟩
  have hden : 0 < (d.denominator : ℚ) := by exact_mod_cast hd
  have h₁ : (d.denominator : ℚ) * linear p.target x ≤
      ∑ j : Fin n, (combined m d.terms j.val : ℚ) * x j := by
    rw [linear, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hx.1 j)
    exact_mod_cast hcol j.val j.isLt
  have h₂ := combined_le n m p x hx d.terms hterm
  have h₃ : (combined m d.terms n : ℚ) +
      (d.denominator : ℚ) * coefficient p.target n ≤ 0 := by exact_mod_cast hlast
  have h₄ : (d.denominator : ℚ) *
      (linear p.target x + coefficient p.target n) ≤ 0 := by
    rw [mul_add]
    linarith
  exact nonpos_of_mul_nonpos_right h₄ hden


/-- Pad a source row with enough zeros to supply the whole working width. -/
def putWidth (width : ℕ) (a : Row) : List ℤ :=
  (a.toList ++ List.replicate width 0).take width

private theorem putWidth_length (width : ℕ) (a : Row) : (putWidth width a).length = width := by
  simp [putWidth]

private theorem putWidth_coeff (width : ℕ) (a : Row) {j : ℕ} (hj : j < width) :
    (putWidth width a)[j]?.getD 0 = coefficient a j := by
  unfold putWidth coefficient
  rw [List.getElem?_take_of_lt hj]
  by_cases h : j < a.size
  · rw [List.getElem?_append_left (by simpa using h)]
    simp
  · have hn : a.toList.length ≤ j := by simpa using Nat.le_of_not_gt h
    rw [List.getElem?_append_right hn]
    have h' : j - a.toList.length < width := lt_of_le_of_lt (Nat.sub_le ..) hj
    rw [List.getElem?_eq_getElem (by simpa)]
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- Form all weighted column sums in one pass, without looking up a row once per column. -/
def combineVector (width : ℕ) (m : Table) : List (ℕ × ℕ) → List ℤ
  | [] => List.replicate width 0
  | t :: ts => (putWidth width (row m t.1)).zipWith
      (fun a b => (t.2 : ℤ) * a + b) (combineVector width m ts)

private theorem combineVector_length (width : ℕ) (m : Table) (ts : List (ℕ × ℕ)) :
    (combineVector width m ts).length = width := by
  induction ts with
  | nil => simp [combineVector]
  | cons t ts ih => simp [combineVector, putWidth_length, ih]

private theorem combineVector_coeff (width : ℕ) (m : Table) (ts : List (ℕ × ℕ))
    {j : ℕ} (hj : j < width) :
    (combineVector width m ts)[j]?.getD 0 = combined m ts j := by
  induction ts with
  | nil => simp [combineVector, combined, hj]
  | cons t ts ih =>
    have ha : j < (putWidth width (row m t.1)).length := by rwa [putWidth_length]
    have hb : j < (combineVector width m ts).length := by rwa [combineVector_length]
    have hc : j < (combineVector width m (t :: ts)).length := by rwa [combineVector_length]
    have hp := putWidth_coeff width (row m t.1) hj
    simp only [List.getElem?_eq_getElem ha, Option.getD_some] at hp
    simp only [List.getElem?_eq_getElem hb, Option.getD_some] at ih
    rw [List.getElem?_eq_getElem hc]
    simp only [combineVector, List.getElem_zipWith, Option.getD_some, combined_cons, hp, ih]

/-- Test the homogeneous columns and then the last (affine) column. -/
def checkVector (d : ℤ) : ℕ → List ℤ → List ℤ → Bool
  | 0, c :: _, a :: _ => decide (a + d * c ≤ 0)
  | n + 1, c :: cs, a :: as => decide (d * c ≤ a) && checkVector d n cs as
  | _, _, _ => false

private theorem checkVector_spec (d : ℤ) (n : ℕ) (cs as : List ℤ)
    (h : checkVector d n cs as = true) :
    (∀ j < n, d * (cs[j]?).getD 0 ≤ (as[j]?).getD 0) ∧
    (as[n]?).getD 0 + d * (cs[n]?).getD 0 ≤ 0 := by
  induction n generalizing cs as with
  | zero =>
    cases cs with
    | nil => simp [checkVector] at h
    | cons c cs =>
      cases as with
      | nil => simp [checkVector] at h
      | cons a as => simpa [checkVector] using h
  | succ n ih =>
    cases cs with
    | nil => simp [checkVector] at h
    | cons c cs =>
      cases as with
      | nil => simp [checkVector] at h
      | cons a as =>
        simp only [checkVector, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hcols, hconst⟩ := ih cs as h.2
        constructor
        · intro j hj
          cases j with
          | zero => simpa using h.1
          | succ j => simpa using hcols j (Nat.lt_of_succ_lt_succ hj)
        · simpa using hconst

/-- Efficient reflected equivalent sufficient check. It uses one row lookup per
nonzero multiplier and compares the full combined vector sequentially. -/
def checkFast (n : ℕ) (m : Table) (p : Problem) (d : BoundCert) : Bool :=
  decide (0 < d.denominator) &&
  d.terms.all (fun t => decide (t.1 ∈ p.rows)) &&
  checkVector (d.denominator : ℤ) n (putWidth (n + 1) p.target) (combineVector (n + 1) m d.terms)

/-- The sequential integer check certifies every rational feasible point. -/
theorem checkFast_sound {n : ℕ} {m : Table} {p : Problem} {d : BoundCert}
    (h : checkFast n m p d = true) (x : Fin n → ℚ) (hx : Feasible m p x) :
    linear p.target x + coefficient p.target n ≤ 0 := by
  refine check_sound (d := d) ?_ x hx
  simp only [checkFast, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, ht⟩, hv⟩ := h
  obtain ⟨hcol, hlast⟩ := checkVector_spec _ _ _ _ hv
  simp only [List.all_eq_true, decide_eq_true_eq] at ht
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hd, ht⟩, ?_⟩, ?_⟩
  · intro j hj
    have hk := Nat.lt_succ_of_lt hj
    simpa only [putWidth_coeff _ _ hk, combineVector_coeff _ _ _ hk] using hcol j hj
  · have hk := Nat.lt_succ_self n
    simpa only [putWidth_coeff _ _ hk, combineVector_coeff _ _ _ hk] using hlast

end OddTwin.Certs.K4LP
