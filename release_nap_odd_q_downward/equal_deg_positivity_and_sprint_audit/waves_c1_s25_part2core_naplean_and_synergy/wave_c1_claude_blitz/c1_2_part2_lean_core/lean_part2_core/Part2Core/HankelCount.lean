import Part2Core.HankelRec

/-!
# Entropy of low-rank Hankel strings (Author: nap)

The remark following `lem:odd-rec` in `hexagon:2612.01695v1` (L2891-2894): a string of
length `l₁ + l₂ - 1` whose Hankel matrix has rank `r < min l₁ l₂` has at most
`q^{2r + O(log N)}` possibilities.  We prove the clean bound `q^{2r+1}` over any finite
field with `q` elements (`card_hankel_rank_eq_le`).

By the first claim of the lemma such a string satisfies the recurrence of a monic `Q` of
degree `e ≤ r` at all exponents `i` with `i + r < l₁ + l₂ - 1`.  For a fixed `Q` the string
is determined by its first `e` and its last `r - e` entries (`eq_of_recurrence`,
`card_recurrent_le`), and there are at most `q^{r+1}` polynomials of degree `≤ r`.
-/

open Polynomial

open scoped Matrix

namespace Part2Core

variable {K : Type*} [Field K]

/-- Extension of a finite string by zero. -/
def extendSeq {n : ℕ} (a : Fin n → K) : ℕ → K := fun m => if h : m < n then a ⟨m, h⟩ else 0

theorem extendSeq_apply {n : ℕ} (a : Fin n → K) (m : Fin n) : extendSeq a m = a m := by
  show (if h : (m : ℕ) < n then a ⟨m, h⟩ else 0) = a m
  rw [dite_eq_left m.2]

/-- A monic recurrence solved for its top term. -/
theorem eq_neg_sum_of_resPair_eq_zero {a : ℕ → K} {Q : K[X]} (hQ : Q.Monic) {i : ℕ}
    (h : resPair a (X ^ i * Q) = 0) :
    a (i + Q.natDegree) = -∑ j ∈ Finset.range Q.natDegree, Q.coeff j * a (i + j) := by
  rw [resPair_X_pow_mul, Finset.sum_range_succ, hQ.coeff_natDegree, one_mul] at h
  linear_combination h

/-- Two strings of length `n` satisfying the recurrence of a monic `Q` of degree `e` at the
exponents `i` with `i + r < n` coincide as soon as they agree on the first `e` and on the
last `r - e` positions. -/
theorem eq_of_recurrence {a b : ℕ → K} {Q : K[X]} (hQ : Q.Monic) {n r : ℕ} (hr : r ≤ n)
    (ha : ∀ i, i + r < n → resPair a (X ^ i * Q) = 0)
    (hb : ∀ i, i + r < n → resPair b (X ^ i * Q) = 0)
    (hlow : ∀ m < Q.natDegree, a m = b m)
    (hhigh : ∀ m, n - r + Q.natDegree ≤ m → m < n → a m = b m) :
    ∀ m < n, a m = b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h1 : m < Q.natDegree
    · exact hlow m h1
    · by_cases h2 : n - r + Q.natDegree ≤ m
      · exact hhigh m h2 hm
      · have hi : m - Q.natDegree + r < n := by omega
        have hma : m - Q.natDegree + Q.natDegree = m := by omega
        have h3 : a (m - Q.natDegree + Q.natDegree) = b (m - Q.natDegree + Q.natDegree) := by
          rw [eq_neg_sum_of_resPair_eq_zero hQ (ha _ hi),
            eq_neg_sum_of_resPair_eq_zero hQ (hb _ hi)]
          refine neg_inj.mpr (Finset.sum_congr rfl fun j hj => ?_)
          have hj' := Finset.mem_range.mp hj
          rw [ih (m - Q.natDegree + j) (by omega) (by omega)]
        rw [hma] at h3
        exact h3

variable [Fintype K]

open Classical in
/-- For a fixed monic `Q` of degree `≤ r`, at most `q^r` strings of length `n ≥ r` satisfy
its recurrence at all exponents `i` with `i + r < n`. -/
theorem card_recurrent_le {Q : K[X]} (hQ : Q.Monic) {n r : ℕ} (he : Q.natDegree ≤ r)
    (hr : r ≤ n) :
    (Finset.univ.filter fun a : Fin n → K =>
      ∀ i, i + r < n → resPair (extendSeq a) (X ^ i * Q) = 0).card ≤ Fintype.card K ^ r := by
  have hcard : (Finset.univ : Finset (Fin r → K)).card = Fintype.card K ^ r := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun a (t : Fin r) =>
      if (t : ℕ) < Q.natDegree then extendSeq a t else extendSeq a (n - r + t))
    (fun a _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_filter] at ha hb
  have key : ∀ m < n, extendSeq a m = extendSeq b m := by
    refine eq_of_recurrence hQ hr ha.2 hb.2 (fun m hm => ?_) (fun m hm1 hm2 => ?_)
    · have h : (if m < Q.natDegree then extendSeq a m else extendSeq a (n - r + m)) =
          (if m < Q.natDegree then extendSeq b m else extendSeq b (n - r + m)) :=
        congrFun hab ⟨m, lt_of_lt_of_le hm he⟩
      rw [ite_eq_left hm, ite_eq_left hm] at h
      exact h
    · have hlt : m - (n - r) < r := by omega
      have hge : ¬m - (n - r) < Q.natDegree := by omega
      have h : (if m - (n - r) < Q.natDegree then extendSeq a (m - (n - r))
            else extendSeq a (n - r + (m - (n - r)))) =
          (if m - (n - r) < Q.natDegree then extendSeq b (m - (n - r))
            else extendSeq b (n - r + (m - (n - r)))) :=
        congrFun hab ⟨m - (n - r), hlt⟩
      rw [ite_eq_right hge, ite_eq_right hge] at h
      have hm' : n - r + (m - (n - r)) = m := by omega
      rw [hm'] at h
      exact h
  funext m
  have h := key m m.2
  rw [extendSeq_apply, extendSeq_apply] at h
  exact h

open Classical in
/-- **Entropy of low-rank Hankel strings** (L2891-2894): over a field with `q` elements, at
most `q^{2r+1}` strings `a` of length `l₁ + l₂ - 1` have a Hankel matrix
`(a (i+j))_{i<l₁, j<l₂}` of rank `r < min l₁ l₂`. -/
theorem card_hankel_rank_eq_le {l₁ l₂ r : ℕ} (h₁ : r < l₁) (h₂ : r < l₂) :
    (Finset.univ.filter fun a : Fin (l₁ + l₂ - 1) → K =>
      (hankel (extendSeq a) l₁ l₂).rank = r).card ≤ Fintype.card K ^ (2 * r + 1) := by
  have hsub : (Finset.univ.filter fun a : Fin (l₁ + l₂ - 1) → K =>
      (hankel (extendSeq a) l₁ l₂).rank = r) ⊆
      ((box K (r + 1)).filter fun Q => Q.Monic ∧ Q.natDegree ≤ r).biUnion fun Q =>
        Finset.univ.filter fun a : Fin (l₁ + l₂ - 1) → K =>
          ∀ i, i + r < l₁ + l₂ - 1 → resPair (extendSeq a) (X ^ i * Q) = 0 := by
    intro a ha
    have hrank : (hankel (extendSeq a) l₁ l₂).rank = r := (Finset.mem_filter.mp ha).2
    obtain ⟨Q, hQ, he, -, hrec⟩ :=
      exists_recurrence_of_rank_lt (extendSeq a) (l₁ := l₁) (l₂ := l₂) (by omega) (by omega)
    have hQr : Q.natDegree ≤ r := by omega
    have hQbox : Q ∈ box K (r + 1) :=
      mem_box.mpr (lt_of_le_of_lt degree_le_natDegree
        (by exact_mod_cast (by omega : Q.natDegree < r + 1)))
    exact Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQbox, hQ, hQr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hrec i (by omega)⟩⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_biUnion_le_card_mul _ _ (Fintype.card K ^ r) ?_) ?_
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    exact card_recurrent_le hQ.2.1 hQ.2.2 (by omega)
  · have h3 : ((box K (r + 1)).filter fun Q => Q.Monic ∧ Q.natDegree ≤ r).card ≤
        Fintype.card K ^ (r + 1) := by
      rw [← card_box (K := K) (r + 1)]
      exact Finset.card_filter_le _ _
    have h4 : Fintype.card K ^ (r + 1) * Fintype.card K ^ r = Fintype.card K ^ (2 * r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [← h4]
    exact Nat.mul_le_mul_right _ h3

end Part2Core
