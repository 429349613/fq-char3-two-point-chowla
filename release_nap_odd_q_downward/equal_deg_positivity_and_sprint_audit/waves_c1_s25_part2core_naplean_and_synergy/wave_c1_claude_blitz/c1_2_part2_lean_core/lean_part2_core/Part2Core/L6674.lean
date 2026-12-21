import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pattern-level soundness of the (generalized) `L6674` deletion (Author: nap)

`hexagon:2612.01695v1` `L6674-6680` and its S23-3 generalization replace `-μ(X)` by `1 - μ(X)`
(via `lem:row-tworows-half`) and delete every `X` having a part below `d` (Rule 3).  What is
left is a purely combinatorial claim about factorization patterns, proved here:

a pattern is a finite family of parts `w i` (`i ∈ X`) of total mass `1`.  If every part is
`≥ d > 1/4` then `X` has at most three parts, and if moreover `#X` is odd then **no** marked
subset has mass in `[a, b]` whenever `1 - 2 d < a`, `0 < a` and `b ≤ 1/2`.  Consequently the
test `(1 - μ(X)) ∑_{S : m(S) ∈ [a, b]} coef(S)` vanishes identically on the surviving patterns,
for arbitrary coefficients on the marked subsets (e.g. `μ(S) (c - m(S))`), with either
convention on ties at mass `1/2`.

Everything is stated over an arbitrary linearly ordered field (`ℚ`, `ℝ`, ...).
-/

open Finset

namespace Part2Core

variable {ι : Type*} {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The mass of a marked subset `S` of a factorization pattern with parts `w`. -/
def mass (w : ι → 𝕜) (S : Finset ι) : 𝕜 := ∑ i ∈ S, w i

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem mass_empty (w : ι → 𝕜) : mass w ∅ = 0 := Finset.sum_empty

theorem card_mul_le_mass {w : ι → 𝕜} {d : 𝕜} {S : Finset ι} (hd : ∀ i ∈ S, d ≤ w i) :
    (S.card : 𝕜) * d ≤ mass w S := by
  have h := Finset.card_nsmul_le_sum S w d hd
  rwa [nsmul_eq_mul] at h

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem mass_sdiff_add [DecidableEq ι] {w : ι → 𝕜} {X S : Finset ι} (hS : S ⊆ X) :
    mass w (X \ S) + mass w S = mass w X :=
  Finset.sum_sdiff hS

/-- A pattern of total mass `1` all of whose parts are `≥ d > 1/4` has at most three parts
(`5 d > 1` is not even needed: `4 d > 1` suffices). -/
theorem card_le_three {w : ι → 𝕜} {d : 𝕜} {X : Finset ι} (hsum : mass w X = 1)
    (hd : ∀ i ∈ X, d ≤ w i) (hd4 : 1 / 4 < d) : X.card ≤ 3 := by
  by_contra hcon
  have h4 : (4 : 𝕜) ≤ (X.card : 𝕜) := by exact_mod_cast (by omega : 4 ≤ X.card)
  have h1 := card_mul_le_mass hd
  rw [hsum] at h1
  have h2 : (4 : 𝕜) * d ≤ (X.card : 𝕜) * d := mul_le_mul_of_nonneg_right h4 (by linarith)
  linarith

/-- **No mark in the strip.**  On a pattern of odd length with all parts `≥ d > 1/4`, no marked
subset has mass in `[a, b]` as soon as `1 - 2 d < a`, `0 < a` and `b ≤ 1/2`: one-part subsets
have mass `≤ 1 - 2 d` (or `1`), and subsets with at least two parts have mass `≥ 2 d > 1/2`. -/
theorem no_mark_of_odd [DecidableEq ι] {w : ι → 𝕜} {d a b : 𝕜} {X S : Finset ι}
    (hsum : mass w X = 1) (hd : ∀ i ∈ X, d ≤ w i) (hd4 : 1 / 4 < d) (hodd : Odd X.card)
    (ha0 : 0 < a) (ha : 1 - 2 * d < a) (hb : b ≤ 1 / 2) (hS : S ⊆ X) :
    ¬(a ≤ mass w S ∧ mass w S ≤ b) := by
  rintro ⟨h1, h2⟩
  have h3 := card_le_three hsum hd hd4
  have hadd := Finset.card_sdiff_add_card_eq_card hS
  have hmass := mass_sdiff_add (w := w) hS
  rw [hsum] at hmass
  have hk := card_mul_le_mass (w := w) (d := d) (S := S) fun i hi => hd i (hS hi)
  have hj := card_mul_le_mass (w := w) (d := d) (S := X \ S)
    fun i hi => hd i (Finset.sdiff_subset hi)
  have hodd' := Nat.odd_iff.mp hodd
  rcases Nat.lt_or_ge S.card 1 with hk0 | hk1
  · -- the empty mark has mass `0 < a`
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSe, mass_empty] at h1
    linarith
  rcases Nat.lt_or_ge S.card 2 with hk1' | hk2
  · -- exactly one part: its complement has `0` or `2` parts
    rcases (by omega : (X \ S).card = 0 ∨ (X \ S).card = 2) with hj0 | hj2
    · have hTe : X \ S = ∅ := Finset.card_eq_zero.mp hj0
      rw [hTe, mass_empty] at hmass
      linarith
    · rw [hj2, Nat.cast_ofNat] at hj
      linarith
  · -- at least two parts: mass `≥ 2 d > 1/2 ≥ b`
    have h2k : (2 : 𝕜) ≤ (S.card : 𝕜) := by exact_mod_cast hk2
    have h4 : (2 : 𝕜) * d ≤ (S.card : 𝕜) * d := mul_le_mul_of_nonneg_right h2k (by linarith)
    linarith

/-- **Generalized `L6674` deletion soundness.**  On every pattern with all parts `≥ d > 1/4`,
the odd-pattern test `(1 - μ(X)) ∑_{S ⊆ X, a ≤ m(S) ≤ b} coef(S)` vanishes identically when
`1 - 2 d < a`, `0 < a`, `b ≤ 1/2`, for arbitrary coefficients `coef` on the marked subsets. -/
theorem odd_pattern_test_eq_zero [DecidableEq ι] {w : ι → 𝕜} {d a b : 𝕜} {X : Finset ι}
    (hsum : mass w X = 1) (hd : ∀ i ∈ X, d ≤ w i) (hd4 : 1 / 4 < d)
    (ha0 : 0 < a) (ha : 1 - 2 * d < a) (hb : b ≤ 1 / 2) (coef : Finset ι → 𝕜) :
    (1 - (-1 : 𝕜) ^ X.card) *
      ∑ S ∈ X.powerset.filter (fun S => a ≤ mass w S ∧ mass w S ≤ b), coef S = 0 := by
  rcases Nat.even_or_odd X.card with hev | hodd
  · rw [hev.neg_one_pow, sub_self, zero_mul]
  · have hempty : X.powerset.filter (fun S => a ≤ mass w S ∧ mass w S ≤ b) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun S hS =>
        no_mark_of_odd hsum hd hd4 hodd ha0 ha hb (Finset.mem_powerset.mp hS)
    rw [hempty, Finset.sum_empty, mul_zero]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The algebraic hook of `lem:row-tworows-half`: the signed test `-μ(X) T` is the odd-pattern
test `(1 - μ(X)) T` minus the unsigned test `T`. -/
theorem signed_test_eq_odd_sub_unsigned (n : ℕ) (T : 𝕜) :
    -(-1 : 𝕜) ^ n * T = (1 - (-1 : 𝕜) ^ n) * T - T := by
  ring

/-- On the surviving patterns the signed strip test equals minus the unsigned one, which is the
form to which `lem:row-tworows-half` applies. -/
theorem signed_strip_test_eq_neg_unsigned [DecidableEq ι] {w : ι → 𝕜} {d a b : 𝕜}
    {X : Finset ι} (hsum : mass w X = 1) (hd : ∀ i ∈ X, d ≤ w i) (hd4 : 1 / 4 < d)
    (ha0 : 0 < a) (ha : 1 - 2 * d < a) (hb : b ≤ 1 / 2) (coef : Finset ι → 𝕜) :
    -(-1 : 𝕜) ^ X.card *
        ∑ S ∈ X.powerset.filter (fun S => a ≤ mass w S ∧ mass w S ≤ b), coef S =
      -∑ S ∈ X.powerset.filter (fun S => a ≤ mass w S ∧ mass w S ≤ b), coef S := by
  rw [signed_test_eq_odd_sub_unsigned,
    odd_pattern_test_eq_zero hsum hd hd4 ha0 ha hb coef, zero_sub]

/-- The S23-3 kill threshold `d_kill = (1 - a)/2 + ε/2`: for `ε > 0` and `a < 1/2 + ε` it
satisfies `d_kill > 1/4` and `1 - 2 d_kill = a - ε < a`. -/
theorem dkill_spec {a ε : 𝕜} (hε : 0 < ε) (ha : a < 1 / 2 + ε) :
    1 / 4 < (1 - a) / 2 + ε / 2 ∧ 1 - 2 * ((1 - a) / 2 + ε / 2) < a := by
  constructor <;> linarith

/-- Generalized `L6674` with the S23-3 threshold `d_kill = (1 - a)/2 + ε/2`. -/
theorem odd_pattern_test_eq_zero_dkill [DecidableEq ι] {w : ι → 𝕜} {a b ε : 𝕜}
    {X : Finset ι} (hsum : mass w X = 1) (hε : 0 < ε) (ha0 : 0 < a) (ha : a < 1 / 2 + ε)
    (hb : b ≤ 1 / 2) (hd : ∀ i ∈ X, (1 - a) / 2 + ε / 2 ≤ w i) (coef : Finset ι → 𝕜) :
    (1 - (-1 : 𝕜) ^ X.card) *
      ∑ S ∈ X.powerset.filter (fun S => a ≤ mass w S ∧ mass w S ≤ b), coef S = 0 :=
  odd_pattern_test_eq_zero hsum hd (dkill_spec hε ha).1 ha0 (dkill_spec hε ha).2 hb coef

/-- The form of the hypotheses certified by `ChenPosV2.l6674Safe_of_check`
(`1/4 < d_k` and `1 - 2 d_k ≤ a - ε` with `ε > 0`). -/
theorem odd_pattern_test_eq_zero_of_safe [DecidableEq ι] {w : ι → 𝕜} {a b ε dk : 𝕜}
    {X : Finset ι} (hsum : mass w X = 1) (hε : 0 < ε) (ha0 : 0 < a) (hdk : 1 / 4 < dk)
    (hsafe : 1 - 2 * dk ≤ a - ε) (hb : b ≤ 1 / 2) (hd : ∀ i ∈ X, dk ≤ w i)
    (coef : Finset ι → 𝕜) :
    (1 - (-1 : 𝕜) ^ X.card) *
      ∑ S ∈ X.powerset.filter (fun S => a ≤ mass w S ∧ mass w S ≤ b), coef S = 0 :=
  odd_pattern_test_eq_zero hsum hd hdk ha0 (by linarith) hb coef

/-- The original instance of `L6674-6680`: delete below `.26`, strip `[.49, 1/2]`. -/
theorem odd_pattern_test_eq_zero_paper [DecidableEq ι] {w : ι → 𝕜} {X : Finset ι}
    (hsum : mass w X = 1) (hd : ∀ i ∈ X, (26 : 𝕜) / 100 ≤ w i) (coef : Finset ι → 𝕜) :
    (1 - (-1 : 𝕜) ^ X.card) *
      ∑ S ∈ X.powerset.filter (fun S => (49 : 𝕜) / 100 ≤ mass w S ∧ mass w S ≤ 1 / 2),
        coef S = 0 :=
  odd_pattern_test_eq_zero hsum hd (by norm_num) (by norm_num) (by norm_num) le_rfl coef

end Part2Core
