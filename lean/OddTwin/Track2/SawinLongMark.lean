module

public import OddTwin.Track2.SawinPackedMarkInput
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace OddTwin.SawinLongMark

variable (F : Type*) [Field F] [Fintype F]

/-- A monic polynomial in a fixed residue class is uniquely determined by its
monic Euclidean quotient once the desired degree is at least the modulus degree. -/
noncomputable def monicClassEquiv {g : F[X]} (hg : g.Monic) (a : F[X])
    {d : ℕ} (hd : g.natDegree ≤ d) :
    {J : OddTwin.M F d // g ∣ (J : F[X]) - a} ≃ OddTwin.M F (d - g.natDegree) := by
  let map : {J : OddTwin.M F d // g ∣ (J : F[X]) - a} → OddTwin.M F (d - g.natDegree) :=
    fun J => ⟨J.1.1 /ₘ g, by
      have hgJ : g.degree ≤ J.1.1.degree := by
        rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree J.1.2.1.ne_zero, J.1.2.2]
        exact_mod_cast hd
      rw [Monic, leadingCoeff_divByMonic_of_monic hg hgJ, J.1.2.1.leadingCoeff],
      by rw [natDegree_divByMonic _ hg, J.1.2.2]⟩
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro J K h
    have hdiv : J.1.1 /ₘ g = K.1.1 /ₘ g :=
      congrArg (fun p : OddTwin.M F (d - g.natDegree) => p.1) h
    have hmod : J.1.1 %ₘ g = K.1.1 %ₘ g :=
      (modByMonic_eq_of_dvd_sub hg J.2).trans (modByMonic_eq_of_dvd_sub hg K.2).symm
    exact Subtype.ext (Subtype.ext (by
      rw [← modByMonic_add_div J.1.1 g, ← modByMonic_add_div K.1.1 g, hmod, hdiv]))
  · intro k
    let r := a %ₘ g
    let y := g * k.1 + r
    have hdeg : (g * k.1).natDegree = d := by
      rw [hg.natDegree_mul k.2.1, k.2.2, Nat.add_sub_of_le hd]
    have hr : r.degree < g.degree := degree_modByMonic_lt _ hg
    have hr' : r.degree < (g * k.1).degree := by
      rw [degree_eq_natDegree (hg.mul k.2.1).ne_zero, hdeg]
      exact hr.trans_le (degree_le_natDegree.trans (by exact_mod_cast hd))
    have hY : y ∈ OddTwin.M F d :=
      ⟨(hg.mul k.2.1).add_of_left hr', (natDegree_add_eq_left_of_degree_lt hr').trans hdeg⟩
    obtain ⟨w, hw⟩ := dvd_modByMonic_sub a g
    have hy : g ∣ y - a := by
      refine ⟨k.1 + w, ?_⟩
      dsimp [y, r]
      linear_combination hw
    have hdiv := div_modByMonic_unique k.1 r hg
      (f := y) ⟨by dsimp only [y]; ring, hr⟩
    exact ⟨⟨⟨y, hY⟩, hy⟩, Subtype.ext hdiv.1⟩

theorem monic_class_card {g : F[X]} (hg : g.Monic) (a : F[X])
    {d : ℕ} (hd : g.natDegree ≤ d) :
    Fintype.card {J : OddTwin.M F d // g ∣ (J : F[X]) - a} =
      Fintype.card F ^ (d - g.natDegree) := by
  rw [Fintype.card_congr (monicClassEquiv F hg a hd), OddTwin.card_M]

/-- Before tracing the marked factor, each monic complement contributes a
constant number of long-mark solutions when it is coprime to the modulus. -/
theorem weighted_long_class {g a C : F[X]} (hg : g.Monic) (ha : IsCoprime a g)
    {d : ℕ} (hd : g.natDegree ≤ d) (b : ℝ) :
    (∑ J : OddTwin.M F d, if g ∣ (J : F[X]) * C - a then b else 0) =
      if IsCoprime C g then (Fintype.card F : ℝ) ^ (d - g.natDegree) * b else 0 := by
  classical
  by_cases hc : IsCoprime C g
  · have hcCopy := hc
    obtain ⟨i, j, hij⟩ := hcCopy
    have hres (J : F[X]) : g ∣ J * C - a ↔ g ∣ J - a * i := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨i * k + j * J, ?_⟩
        linear_combination i * hk - J * hij
      · rintro ⟨k, hk⟩
        refine ⟨C * k - a * j, ?_⟩
        linear_combination C * hk + a * hij
    simp only [hres, ite_eq_left hc]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcount : (Finset.univ.filter (fun J : OddTwin.M F d => g ∣ (J : F[X]) - a * i)).card =
        Fintype.card F ^ (d - g.natDegree) := by
      rw [← Fintype.card_subtype]
      exact monic_class_card F hg (a * i) hd
    rw [hcount, Nat.cast_pow]
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro J _
    apply ite_eq_right
    rintro ⟨k, hk⟩
    apply hc
    obtain ⟨i, j, hij⟩ := ha
    refine ⟨i * J.1, j - i * k, ?_⟩
    linear_combination i * hk + hij

/-- The ordered divisor–complement model, after swapping the two sums. This
exact identity does not need squarefreeness of the modulus when d ≥ deg g. -/
theorem pair_progression_long_mark_eq {g a : F[X]} (hg : g.Monic) (ha : IsCoprime a g)
    {d k : ℕ} (hd : g.natDegree ≤ d) :
    (∑ C : OddTwin.M F k, ∑ J : OddTwin.M F d,
      if g ∣ (J : F[X]) * (C : F[X]) - a then (OddTwin.moebius F C : ℝ) else 0) =
      (Fintype.card F : ℝ) ^ (d - g.natDegree) *
        ∑ C : OddTwin.M F k, if IsCoprime (C : F[X]) g then (OddTwin.moebius F C : ℝ) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  rw [weighted_long_class F hg ha hd]
  split_ifs <;> simp

/-- Expand the actual Gamma sum as ordered monic divisor–complement pairs. -/
theorem gamma_expand_pairs (n d : ℕ) (hd : d ≤ n) (w : F[X] → ℝ) :
    (∑ Y : OddTwin.M F n, w Y * OddTwin.SawinPackedMarkInput.gamma F d Y) =
      ∑ C : OddTwin.M F (n - d), ∑ J : OddTwin.M F d,
        w ((J : F[X]) * C) * (OddTwin.moebius F C : ℝ) := by
  classical
  unfold OddTwin.SawinPackedMarkInput.gamma
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (OddTwin.M F n))),
    Finset.sum_comm (s := (Finset.univ : Finset (OddTwin.M F (n - d))))]
  apply Finset.sum_congr rfl
  intro J _
  let pairMap : OddTwin.M F (n - d) → {Y : OddTwin.M F n // (J : F[X]) ∣ (Y : F[X])} :=
    fun C => ⟨⟨(J : F[X]) * (C : F[X]), J.property.1.mul C.property.1,
      by rw [J.property.1.natDegree_mul C.property.1, J.property.2, C.property.2,
        Nat.add_sub_of_le hd]⟩, dvd_mul_right _ _⟩
  have hbij : Function.Bijective pairMap := by
    constructor
    · intro C C' h
      apply Subtype.ext
      exact mul_left_cancel₀ J.property.1.ne_zero
        (congrArg (fun Y : {Y : OddTwin.M F n // (J : F[X]) ∣ (Y : F[X])} => Y.1.1) h)
    · intro Y
      obtain ⟨C, hC⟩ := Y.property
      have hCm : C.Monic := J.property.1.of_mul_monic_left (hC ▸ Y.1.property.1)
      have hdeg : C.natDegree = n - d := by
        have hh := congrArg natDegree hC
        rw [Y.1.property.2, J.property.1.natDegree_mul hCm, J.property.2] at hh
        omega
      exact ⟨⟨C, hCm, hdeg⟩, Subtype.ext (Subtype.ext hC.symm)⟩
  let s := (Finset.univ : Finset (OddTwin.M F n)).filter
    (fun Y : OddTwin.M F n => (J : F[X]) ∣ (Y : F[X]))
  rw [← Finset.sum_filter]
  change (∑ Y ∈ s, w Y * (OddTwin.moebius F ((Y : F[X]) / J) : ℝ)) = _
  rw [Finset.sum_subtype s (p := fun Y : OddTwin.M F n => (J : F[X]) ∣ (Y : F[X])) (by simp [s])]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective pairMap hbij) _ _ ?_
  intro C
  change w ((J : F[X]) * (C : F[X])) * (OddTwin.moebius F C : ℝ) =
    w ((J : F[X]) * (C : F[X])) *
      (OddTwin.moebius F (((J : F[X]) * (C : F[X])) / (J : F[X])) : ℝ)
  rw [mul_div_cancel_left₀ _ J.property.1.ne_zero]

/-- The original arithmetic progression mark is constant over all unit residue
classes if d ≥ deg g, not just the auxiliary pair sum. -/
theorem atResidue_long_mark_eq (n d : ℕ) (hdn : d ≤ n)
    {g a : F[X]} (hg : g.Monic) (ha : IsCoprime a g) (hd : g.natDegree ≤ d) :
    OddTwin.SawinPackedMarkInput.atResidue F n d g a =
      (Fintype.card F : ℝ) ^ (d - g.natDegree) *
        ∑ C : OddTwin.M F (n - d),
          if IsCoprime (C : F[X]) g then (OddTwin.moebius F C : ℝ) else 0 := by
  let w (Y : F[X]) : ℝ := if g ∣ Y - a then 1 else 0
  calc
    _ = ∑ Y : OddTwin.M F n, w Y * OddTwin.SawinPackedMarkInput.gamma F d Y := by
      unfold OddTwin.SawinPackedMarkInput.atResidue
      simp only [w, ite_mul, one_mul, zero_mul]
    _ = ∑ C : OddTwin.M F (n - d), ∑ J : OddTwin.M F d,
      if g ∣ (J : F[X]) * (C : F[X]) - a then (OddTwin.moebius F C : ℝ) else 0 := by
      simpa only [w, ite_mul, one_mul, zero_mul] using gamma_expand_pairs F n d hdn w
    _ = _ := pair_progression_long_mark_eq F hg ha hd

omit [Fintype F] in
private theorem coprime_congruence {g x a : F[X]} (h : g ∣ x - a) :
    IsCoprime x g ↔ IsCoprime a g := by
  obtain ⟨k, hk⟩ := h
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨i, j + i * k, by linear_combination hij - i * hk⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨i, j - i * k, by linear_combination hij + i * hk⟩

/-- Each coprime monic is counted once when summing over unit residues, and
each noncoprime monic is counted zero times. -/
theorem sum_progressions_eq_coprime (n d : ℕ) {g : F[X]} (hg : g.Monic) :
    (∑ a ∈ (Finset.univ.filter (fun a : OddTwin.V F g.natDegree =>
      IsCoprime (a : F[X]) g)), OddTwin.SawinPackedMarkInput.atResidue F n d g a) =
      OddTwin.SawinPackedMarkInput.sumCoprime F n d g := by
  classical
  unfold OddTwin.SawinPackedMarkInput.atResidue OddTwin.SawinPackedMarkInput.sumCoprime
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Y _
  let s := (Finset.univ.filter
    (fun a : OddTwin.V F g.natDegree => IsCoprime (a : F[X]) g))
  let b := OddTwin.SawinPackedMarkInput.gamma F d (Y : F[X])
  change (∑ a ∈ s, if g ∣ (Y : F[X]) - a then b else 0) = _
  by_cases hY : IsCoprime (Y : F[X]) g
  · let r : OddTwin.V F g.natDegree :=
      ⟨(Y : F[X]) %ₘ g, Polynomial.mem_degreeLT.mpr
        ((degree_modByMonic_lt _ hg).trans_le degree_le_natDegree)⟩
    have hr : g ∣ (Y : F[X]) - (r : F[X]) := by
      obtain ⟨k, hk⟩ := dvd_modByMonic_sub (Y : F[X]) g
      refine ⟨-k, ?_⟩
      change (Y : F[X]) - (Y : F[X]) %ₘ g = _
      linear_combination -hk
    have hrs : r ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (coprime_congruence F hr).mp hY⟩
    rw [Finset.sum_eq_single_of_mem r hrs, ite_eq_left hr, ite_eq_left hY]
    intro a _ hne
    apply ite_eq_right
    intro ha
    have hmod : (a : F[X]) %ₘ g = a := (modByMonic_eq_self_iff hg).mpr
      (by simpa only [degree_eq_natDegree hg.ne_zero] using Polynomial.mem_degreeLT.mp a.property)
    exact hne (Subtype.ext (hmod.symm.trans (modByMonic_eq_of_dvd_sub hg ha).symm))
  · rw [ite_eq_right hY]
    apply Finset.sum_eq_zero
    intro a ha
    exact ite_eq_right fun hdvd =>
      hY ((coprime_congruence F hdvd).mpr (Finset.mem_filter.mp ha).2)

/-- The genuine zero-discrepancy, long-mark branch of the arithmetic estimate.
No external equidistribution theorem and no squarefreeness are required. -/
theorem long_mark_discrepancy_eq_zero (n d : ℕ) (hdn : d ≤ n)
    {g a : F[X]} (hg : g.Monic) (hgm : 0 < g.natDegree) (ha : IsCoprime a g)
    (hd : g.natDegree ≤ d) :
    OddTwin.SawinPackedMarkInput.discrepancy F n g.natDegree d g a = 0 := by
  classical
  let s := Finset.univ.filter (fun a : OddTwin.V F g.natDegree =>
    IsCoprime (a : F[X]) g)
  let b := (Fintype.card F : ℝ) ^ (d - g.natDegree) *
    ∑ C : OddTwin.M F (n - d),
      if IsCoprime (C : F[X]) g then (OddTwin.moebius F C : ℝ) else 0
  have hsum : OddTwin.SawinPackedMarkInput.sumCoprime F n d g = (s.card : ℝ) * b := by
    rw [← sum_progressions_eq_coprime F n d hg]
    change (∑ r ∈ s, OddTwin.SawinPackedMarkInput.atResidue F n d g r) = _
    calc
      _ = ∑ _r ∈ s, b := Finset.sum_congr rfl fun r hr =>
        atResidue_long_mark_eq F n d hdn hg (Finset.mem_filter.mp hr).2 hd
      _ = _ := by simp [nsmul_eq_mul]
  have hs : 0 < s.card := by
    apply Finset.card_pos.mpr
    let r : OddTwin.V F g.natDegree :=
      ⟨1, by simp [Polynomial.mem_degreeLT, hgm]⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCoprime_one_left⟩⟩
  have hs' : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  unfold OddTwin.SawinPackedMarkInput.discrepancy
  rw [atResidue_long_mark_eq F n d hdn hg ha hd, hsum]
  change b - (s.card : ℝ) * b / (s.card : ℝ) = 0
  rw [mul_div_cancel_left₀ _ hs', sub_self]

/-- Exactly the genuinely short-mark estimates needed for the two-block
application of Acta Thm. 1.7, with the elementary long branch factored out. -/
def ShortMarkProgressionBound : Prop :=
  ∀ (n m d : ℕ), 2 ≤ m → m ≤ n → d < m →
    ∀ (g a : F[X]), g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
      |OddTwin.SawinPackedMarkInput.discrepancy F n m d g a| ≤
        2 * ((OddTwin.Certs.SchurWeyl.actualSawinC1 ℚ m n d : ℝ) +
          (OddTwin.Certs.Section5.actualSawinC2 m n d : ℝ) *
            Real.sqrt (Fintype.card F : ℝ)) *
        (Fintype.card F : ℝ) ^ (((n - m : ℕ) : ℝ) / 2)

/-- After disposing of the elementary squarefree long-mark branch, the exact
remaining arithmetic input is the short mark condition. -/
theorem markProgressionBound_iff_short :
    OddTwin.SawinPackedMarkInput.MarkProgressionBound F ↔ ShortMarkProgressionBound F := by
  constructor
  · intro H n m d hm hmn hd g a hg hsq hdeg ha
    exact H n m d hm hmn (hd.le.trans hmn) g a hg hsq hdeg ha
  · intro H n m d hm hmn hd g a hg hsq hdeg ha
    by_cases hdm : d < m
    · exact H n m d hm hmn hdm g a hg hsq hdeg ha
    · have hz := long_mark_discrepancy_eq_zero F n d hd hg
          (by omega : 0 < g.natDegree) ha (by omega : g.natDegree ≤ d)
      rw [hdeg] at hz
      rw [hz, abs_zero]
      have hC₁ : (0 : ℝ) ≤ OddTwin.Certs.SchurWeyl.actualSawinC1 ℚ m n d := by
        exact_mod_cast OddTwin.Certs.SchurWeyl.actualSawinC1_nonnegative m n d hm hd
      positivity

#print axioms monic_class_card
#print axioms weighted_long_class
#print axioms pair_progression_long_mark_eq
#print axioms gamma_expand_pairs
#print axioms atResidue_long_mark_eq
#print axioms sum_progressions_eq_coprime
#print axioms long_mark_discrepancy_eq_zero
#print axioms markProgressionBound_iff_short

end OddTwin.SawinLongMark
