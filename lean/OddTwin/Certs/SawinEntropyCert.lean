module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sawin entropy certificate

The entropy function and the two residual regions are as in Lemma 5.2.
Both threshold comparisons use integer powers, not logarithmic approximations.
-/

@[expose] public section

namespace OddTwin.Certs

/-- The entropy threshold in the large-field argument. -/
noncomputable def sawinPsi (u v : ℝ) : ℝ :=
  (2 / v) *
    ((1 - v) * Real.binEntropy (u / (1 - v)) +
     (2 - v) * Real.binEntropy ((2 - 2 * v) / (2 - v)))

/-- The closed residual triangle on which the entropy estimate is used. -/
def entropyResidual (u v : ℝ) : Prop :=
  1 / 3 ≤ u ∧ u ≤ v ∧ v ≤ 4 * u - 1 ∧ v ≤ (3 - 2 * u) / 5

/-- The residual trapezoid for the general large-field threshold. -/
def entropyResidualLarge (u v : ℝ) : Prop :=
  entropyResidual u v ∧ 3 / 8 ≤ v

/-- The residual region after the characteristic-five Branch I cut. -/
def entropyResidualFive (u v : ℝ) : Prop :=
  entropyResidual u v ∧ 1 ≤ 5 * v - 3 * u

private noncomputable def entropyEdge (v : ℝ) := (1 + v) / 4

private lemma entropy_edge_ratio_mem (v : ℝ) (hv : v ∈ Set.Icc (3 / 8 : ℝ) (5 / 11)) :
    entropyEdge v / (1 - v) ∈ Set.Ioo ((2 : ℝ)⁻¹) 1 := by
  rcases hv with ⟨hv₁, hv₂⟩
  have h : 0 < 1 - v := by linarith
  constructor
  · change (2 : ℝ)⁻¹ < entropyEdge v / (1 - v)
    apply (lt_div_iff₀ h).2
    unfold entropyEdge
    linarith
  · change entropyEdge v / (1 - v) < 1
    apply (div_lt_iff₀ h).2
    unfold entropyEdge
    linarith

private lemma entropy_ratio_strictAnti {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    Real.binEntropy y / y < Real.binEntropy x / x := by
  have hy₀ : 0 < y := hx.trans hxy
  have hb : 0 < x / y := div_pos hx hy₀
  have ha : 0 < 1 - x / y := sub_pos.mpr ((div_lt_one hy₀).2 hxy)
  have hb' : (1 - x / y) + x / y = 1 := by ring
  have hconv := Real.strictConcave_binEntropy.2
    (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show y ∈ Set.Icc 0 1 from ⟨hy₀.le, hy⟩)
    hy₀.ne ha hb hb'
  simp only [smul_eq_mul, Real.binEntropy_zero, mul_zero, zero_add,
    div_mul_cancel₀ _ hy₀.ne'] at hconv
  apply (div_lt_div_iff₀ hy₀ hx).2
  have hh := mul_lt_mul_of_pos_right hconv hy₀
  linarith [show x / y * Real.binEntropy y * y = Real.binEntropy y * x by
    field_simp [hy₀.ne']]

private noncomputable def entropyFirst (v : ℝ) : ℝ :=
  ((1 - v) / v) * Real.binEntropy (entropyEdge v / (1 - v))

private noncomputable def entropySecond (v : ℝ) : ℝ :=
  Real.binEntropy (v / (2 - v)) / (v / (2 - v))

private lemma sawinPsi_edge (v : ℝ) (hv : v ∈ Set.Icc (3 / 8 : ℝ) (5 / 11)) :
    sawinPsi (entropyEdge v) v = 2 * (entropyFirst v + entropySecond v) := by
  rcases hv with ⟨hv₁, hv₂⟩
  have hv₀ : v ≠ 0 := by linarith
  have h₂ : 2 - v ≠ 0 := by linarith
  have hm : (2 - 2 * v) / (2 - v) = 1 - v / (2 - v) := by field_simp; ring
  rw [sawinPsi, hm, Real.binEntropy_one_sub, entropyFirst, entropySecond]
  field_simp

private lemma entropyFirst_strictAnti :
    StrictAntiOn entropyFirst (Set.Icc (3 / 8 : ℝ) (5 / 11)) := by
  intro x hx y hy hxy
  have hx₀ : 0 < x := by linarith [hx.1]
  have hy₀ : 0 < y := hx₀.trans hxy
  have hxd : 0 < 1 - x := by linarith [hx.2]
  have hyd : 0 < 1 - y := by linarith [hy.2]
  have hfac : (1 - y) / y < (1 - x) / x :=
    (div_lt_div_iff₀ hy₀ hx₀).2 (by nlinarith)
  have hx' := entropy_edge_ratio_mem x hx
  have hy' := entropy_edge_ratio_mem y hy
  have hrat : entropyEdge x / (1 - x) < entropyEdge y / (1 - y) := by
    apply (div_lt_div_iff₀ hxd hyd).2
    unfold entropyEdge
    nlinarith
  have hval := Real.binEntropy_strictAntiOn
    (show entropyEdge x / (1 - x) ∈ Set.Icc ((2 : ℝ)⁻¹) 1 from ⟨hx'.1.le, hx'.2.le⟩)
    (show entropyEdge y / (1 - y) ∈ Set.Icc ((2 : ℝ)⁻¹) 1 from ⟨hy'.1.le, hy'.2.le⟩)
    hrat
  have hHy := Real.binEntropy_pos ((by norm_num : (0 : ℝ) < 2⁻¹).trans hy'.1) hy'.2
  exact mul_lt_mul'' hfac hval (div_nonneg hyd.le hy₀.le) hHy.le

private lemma entropySecond_strictAnti :
    StrictAntiOn entropySecond (Set.Icc (3 / 8 : ℝ) (5 / 11)) := by
  intro x hx y hy hxy
  have hx₀ : 0 < x := by linarith [hx.1]
  have hxd : 0 < 2 - x := by linarith [hx.2]
  have hyd : 0 < 2 - y := by linarith [hy.2]
  apply entropy_ratio_strictAnti (div_pos hx₀ hxd)
  · apply (div_lt_div_iff₀ hxd hyd).2
    nlinarith
  · apply (div_le_iff₀ hyd).2
    linarith [hy.2]

private lemma entropy_edge_strictAnti :
    StrictAntiOn (fun v ↦ sawinPsi (entropyEdge v) v) (Set.Icc (3 / 8 : ℝ) (5 / 11)) := by
  intro x hx y hy hxy
  change sawinPsi (entropyEdge y) y < sawinPsi (entropyEdge x) x
  rw [sawinPsi_edge x hx, sawinPsi_edge y hy]
  exact mul_lt_mul_of_pos_left
    (add_lt_add (entropyFirst_strictAnti hx hy hxy) (entropySecond_strictAnti hx hy hxy))
    (by norm_num)

private lemma entropy_fixed_strict {u v : ℝ} (h : entropyResidual u v)
    (hv : v ∈ Set.Icc (3 / 8 : ℝ) (5 / 11)) (hu : entropyEdge v < u) :
    sawinPsi u v < sawinPsi (entropyEdge v) v := by
  have hv₀ : 0 < v := by linarith [hv.1]
  have hd : 0 < 1 - v := by linarith [hv.2]
  have hx := entropy_edge_ratio_mem v hv
  have hy₁ : entropyEdge v / (1 - v) < u / (1 - v) := by gcongr
  have hy₂ : u / (1 - v) < 1 := by
    apply (div_lt_iff₀ hd).2
    linarith [h.2.1, hv.2]
  have hval := Real.binEntropy_strictAntiOn
    (show entropyEdge v / (1 - v) ∈ Set.Icc ((2 : ℝ)⁻¹) 1 from ⟨hx.1.le, hx.2.le⟩)
    (show u / (1 - v) ∈ Set.Icc ((2 : ℝ)⁻¹) 1 from ⟨(hx.1.trans hy₁).le, hy₂.le⟩) hy₁
  unfold sawinPsi
  exact mul_lt_mul_of_pos_left
    (add_lt_add_left (mul_lt_mul_of_pos_left hval hd) _) (by positivity)

private lemma entropy_residual_strict {u v v₀ : ℝ} (h : entropyResidual u v)
    (hv₀ : v₀ ∈ Set.Icc (3 / 8 : ℝ) (5 / 11)) (hv : v₀ ≤ v)
    (hne : u ≠ entropyEdge v₀ ∨ v ≠ v₀) :
    sawinPsi u v < sawinPsi (entropyEdge v₀) v₀ := by
  have hv' : v ∈ Set.Icc (3 / 8 : ℝ) (5 / 11) := by
    constructor
    · exact hv₀.1.trans hv
    · linarith [h.2.2.1, h.2.2.2]
  have hu : entropyEdge v ≤ u := by unfold entropyEdge; linarith [h.2.2.1]
  rcases lt_or_eq_of_le hv with hvlt | hveq
  · have hle : sawinPsi u v ≤ sawinPsi (entropyEdge v) v := by
      rcases lt_or_eq_of_le hu with hult | hueq
      · exact (entropy_fixed_strict h hv' hult).le
      · rw [hueq]
    exact hle.trans_lt (entropy_edge_strictAnti hv₀ hv' hvlt)
  · subst v₀
    have hne' : u ≠ entropyEdge v := hne.resolve_right (not_not_intro rfl)
    exact entropy_fixed_strict h hv' (lt_of_le_of_ne hu hne'.symm)

private lemma entropy_bin_scaled {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hk : 0 < k) :
    b * Real.binEntropy ((a / k) / (b / k)) =
      b * Real.log b - a * Real.log a - (b - a) * Real.log (b - a) := by
  have hb : 0 < b := ha.trans hab
  have hab' : 0 < b - a := sub_pos.mpr hab
  have h₁ : (a / k) / (b / k) = a / b := by field_simp
  have h₂ : 1 - a / b = (b - a) / b := by field_simp
  rw [h₁]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [h₂,
    Real.log_div ha.ne' hb.ne', Real.log_div hab'.ne' hb.ne']
  field_simp
  ring

private lemma entropy_large_log :
    6 * sawinPsi (11 / 32) (3 / 8) =
      Real.log ((20 : ℝ)^20 * 52^52 / (11^11 * 9^9 * 40^40 * 12^12)) := by
  have h1 := entropy_bin_scaled (a := 11) (b := 20) (k := 32) (by norm_num) (by norm_num) (by norm_num)
  have h2 := entropy_bin_scaled (a := 40) (b := 52) (k := 32) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2
  have harg₁ : (11 / 32 : ℝ) / (1 - 3 / 8) = 11 / 20 := by norm_num
  have harg₂ : (2 - 2 * (3 / 8) : ℝ) / (2 - 3 / 8) = 10 / 13 := by norm_num
  rw [sawinPsi, harg₁, harg₂]
  rw [Real.log_div (by positivity) (by positivity)]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  norm_num
  linarith

private lemma entropy_five_log :
    7 * sawinPsi (6 / 17) (7 / 17) =
      Real.log (((10 : ℝ)^10 * 27^27 / (6^6 * 4^4 * 20^20 * 7^7)) ^ 2) := by
  have h1 := entropy_bin_scaled (a := 6) (b := 10) (k := 17) (by norm_num) (by norm_num) (by norm_num)
  have h2 := entropy_bin_scaled (a := 20) (b := 27) (k := 17) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2
  have harg₁ : (6 / 17 : ℝ) / (1 - 7 / 17) = 3 / 5 := by norm_num
  have harg₂ : (2 - 2 * (7 / 17) : ℝ) / (2 - 7 / 17) = 20 / 27 := by norm_num
  rw [sawinPsi, harg₁, harg₂, Real.log_pow]
  rw [Real.log_div (by positivity) (by positivity)]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  norm_num
  linarith

private lemma entropy_large_threshold : Real.exp (sawinPsi (11 / 32) (3 / 8)) < 1087 := by
  have h :
      ((20 : ℝ)^20 * 52^52 / (11^11 * 9^9 * 40^40 * 12^12)) < (1087 : ℝ)^6 := by
    norm_num
  have hlog := Real.log_lt_log (by positivity) h
  rw [← entropy_large_log, Real.log_pow] at hlog
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1087)).1
  norm_num at hlog
  linarith

private lemma entropy_five_threshold : Real.exp (sawinPsi (6 / 17) (7 / 17)) < 625 := by
  have h :
      (((10 : ℝ)^10 * 27^27 / (6^6 * 4^4 * 20^20 * 7^7)) ^ 2) < (625 : ℝ)^7 := by
    norm_num
  have hlog := Real.log_lt_log (by positivity) h
  rw [← entropy_five_log, Real.log_pow] at hlog
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 625)).1
  norm_num at hlog
  linarith

/-- Lemma 5.2(1): the unique maximizer on the large-field trapezoid and its threshold. -/
theorem sawin_entropy_large_maximum :
    entropyResidualLarge (11 / 32) (3 / 8) ∧
      Real.exp (sawinPsi (11 / 32) (3 / 8)) < 1087 ∧
      ∀ u v, entropyResidualLarge u v → (u ≠ 11 / 32 ∨ v ≠ 3 / 8) →
        Real.exp (sawinPsi u v) < Real.exp (sawinPsi (11 / 32) (3 / 8)) := by
  refine ⟨by norm_num [entropyResidualLarge, entropyResidual], entropy_large_threshold, ?_⟩
  intro u v h hne
  have he : entropyEdge (3 / 8) = 11 / 32 := by norm_num [entropyEdge]
  apply Real.exp_lt_exp.mpr
  rw [← he] at hne ⊢
  exact entropy_residual_strict h.1 (by norm_num) h.2 hne

/-- Lemma 5.2(2): the unique maximizer on the characteristic-five region and its threshold. -/
theorem sawin_entropy_five_maximum :
    entropyResidualFive (6 / 17) (7 / 17) ∧
      Real.exp (sawinPsi (6 / 17) (7 / 17)) < 625 ∧
      ∀ u v, entropyResidualFive u v → (u ≠ 6 / 17 ∨ v ≠ 7 / 17) →
        Real.exp (sawinPsi u v) < Real.exp (sawinPsi (6 / 17) (7 / 17)) := by
  refine ⟨by norm_num [entropyResidualFive, entropyResidual], entropy_five_threshold, ?_⟩
  intro u v h hne
  have hv : 7 / 17 ≤ v := by linarith [h.1.2.2.1, h.2]
  have he : entropyEdge (7 / 17) = 6 / 17 := by norm_num [entropyEdge]
  apply Real.exp_lt_exp.mpr
  rw [← he] at hne ⊢
  exact entropy_residual_strict h.1 (by norm_num) hv hne


open Finset

private def altChoose (m d t r : ℕ) : ℤ :=
  ∑ j ∈ range (d + 1), (-1 : ℤ)^(d - j) * m.choose j * (t + j).choose r

private theorem alternating_choose_reversed (n b : ℕ) :
    (∑ i ∈ range (b + 1), (-1 : ℤ)^(b - i) * (n + 1).choose i) = n.choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    have hs : (∑ i ∈ range (b + 1), (-1 : ℤ)^(b + 1 - i) * (n + 1).choose i) =
        -∑ i ∈ range (b + 1), (-1 : ℤ)^(b - i) * (n + 1).choose i := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [show b + 1 - i = (b - i) + 1 by omega, pow_succ]
      ring
    rw [hs, ih]
    simp [Nat.choose_succ_succ]

private theorem vandermonde_truncated (t j d r : ℕ) (hjd : j ≤ d) (hdr : d ≤ r) :
    (t + j).choose r = ∑ s ∈ range (d + 1), j.choose s * t.choose (r - s) := by
  rw [Nat.add_comm t j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Eq.symm
  apply sum_subset (range_mono (by omega))
  intro s hs hsn
  have hsn' : d < s := by simpa [mem_range] using hsn
  simp [Nat.choose_eq_zero_of_lt (hjd.trans_lt hsn')]

private theorem altChoose_positive_expansion (m d t r : ℕ) (hdm : d < m) (hdr : d ≤ r) :
    altChoose m d t r =
      ∑ s ∈ range (d + 1), (m.choose s : ℤ) * t.choose (r - s) * (m - s - 1).choose (d - s) := by
  unfold altChoose
  calc
    _ = ∑ j ∈ range (d + 1), ∑ s ∈ range (d + 1),
        (-1 : ℤ)^(d - j) * m.choose j * (j.choose s * t.choose (r - s)) := by
      apply sum_congr rfl
      intro j hj
      rw [vandermonde_truncated t j d r (by have := mem_range.mp hj; omega) hdr]
      push_cast
      rw [mul_sum]
    _ = ∑ s ∈ range (d + 1), ∑ j ∈ range (d + 1),
        (-1 : ℤ)^(d - j) * m.choose j * (j.choose s * t.choose (r - s)) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s hs
      have hsd : s ≤ d := by have := mem_range.mp hs; omega
      have hsub : Ico s (d + 1) ⊆ range (d + 1) := by
        intro j hj
        exact mem_range.mpr (mem_Ico.mp hj).2
      have hz (j : ℕ) (hr : j ∈ range (d + 1)) (hj : j ∉ Ico s (d + 1)) :
          (-1 : ℤ)^(d - j) * m.choose j * (j.choose s * t.choose (r - s)) = 0 := by
        have hj' : j < s := by
          by_contra! hsj
          exact hj (mem_Ico.mpr ⟨hsj, mem_range.mp hr⟩)
        simp [Nat.choose_eq_zero_of_lt hj']
      rw [← sum_subset hsub hz, sum_Ico_eq_sum_range, show d + 1 - s = d - s + 1 by omega]
      conv_rhs => rw [← alternating_choose_reversed (m - s - 1) (d - s), mul_sum]
      apply sum_congr rfl
      intro i hi
      have hms : m - s - 1 + 1 = m - s := by omega
      have hsis : s ≤ i + s := by omega
      have hidx : d - (s + i) = d - s - i := by omega
      have hc : ((m.choose (s + i)) : ℤ) * ((s + i).choose s : ℤ) =
          ((m.choose s) : ℤ) * ((m - s).choose i : ℤ) := by
        exact_mod_cast (show m.choose (s + i) * (s + i).choose s = m.choose s * (m - s).choose i by
          simpa using (Nat.choose_mul (n := m) (k := s + i) (s := s) (by omega)))
      rw [hms]
      rw [hidx]
      calc
        _ = (-1 : ℤ)^(d - s - i) * (t.choose (r - s) : ℤ) *
            ((m.choose (s + i) : ℤ) * ((s + i).choose s : ℤ)) := by ring
        _ = _ := by rw [hc]; ring

private theorem altChoose_nonneg (m d t r : ℕ) (hdm : d < m) (hdr : d ≤ r) :
    0 ≤ altChoose m d t r := by
  rw [altChoose_positive_expansion m d t r hdm hdr]
  exact sum_nonneg fun _ _ ↦ by positivity

private theorem altChoose_recurrence (m d t r : ℕ) :
    altChoose m (d + 1) t r + altChoose m d t r =
      ((m.choose (d + 1) : ℤ) * (t + (d + 1)).choose r) := by
  unfold altChoose
  rw [sum_range_succ]
  have hsum : (∑ i ∈ range (d + 1), (-1 : ℤ)^(d + 1 - i) * m.choose i * (t + i).choose r) =
      -∑ i ∈ range (d + 1), (-1 : ℤ)^(d - i) * m.choose i * (t + i).choose r := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show d + 1 - i = (d - i) + 1 by omega, pow_succ]
    ring
  rw [hsum]
  simp

/-- The arithmetic C1 candidate is the alternating sum in (5.2), less its boundary term. -/
def sawinC1Formula (n m d : ℕ) : ℤ :=
  if d < m then
    (∑ j ∈ range (d + 1), (-1 : ℤ)^(d - j) * m.choose j * (n - d + j + m - 2).choose (2 * m - 2)) -
      (if d = m - 1 then ((n - 1).choose (m - 1) : ℤ) else 0)
  else 0

/-- The arithmetic recurrence for the C1 expression in Lemma 5.1. -/
theorem sawin_c1_formula_recurrence (n m d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hdm : d + 1 < m) :
    sawinC1Formula n m (d + 1) + sawinC1Formula (n - 1) m d =
      (m.choose (d + 1) : ℤ) * (n + m - 2).choose (2 * m - 2) -
        (if d + 1 = m - 1 then ((n - 1).choose (m - 1) : ℤ) else 0) := by
  have hd : d < m := by omega
  have hdb : d ≠ m - 1 := by omega
  have harg (j : ℕ) : n - (d + 1) + j + m - 2 = (n - 1 - d + m - 2) + j := by omega
  have harg' (j : ℕ) : n - 1 - d + j + m - 2 = (n - 1 - d + m - 2) + j := by omega
  have htop : n - 1 - d + m - 2 + (d + 1) = n + m - 2 := by omega
  simp only [sawinC1Formula, hdm, hd, hdb, ite_true, ite_false, sub_zero]
  simp_rw [harg]
  simp_rw [harg']
  change altChoose m (d + 1) (n - 1 - d + m - 2) (2 * m - 2) -
      (if d + 1 = m - 1 then ((n - 1).choose (m - 1) : ℤ) else 0) +
      altChoose m d (n - 1 - d + m - 2) (2 * m - 2) = _
  rw [sub_add_eq_add_sub, altChoose_recurrence, htop]

/-- The alternating C1 expression in (5.2) is nonnegative and bounded by its leading term. -/
theorem sawin_c1_formula_bounds (n m d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hdm : d < m) :
    0 ≤ sawinC1Formula n m d ∧
      sawinC1Formula n m d ≤ (m.choose d : ℤ) * (n + m - 2).choose (2 * m - 2) := by
  have he : sawinC1Formula n m d =
      altChoose m d (n - d + m - 2) (2 * m - 2) -
        (if d = m - 1 then ((n - 1).choose (m - 1) : ℤ) else 0) := by
    rw [sawinC1Formula, ite_eq_left hdm, altChoose]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show n - d + j + m - 2 = n - d + m - 2 + j by omega]
  rw [he]
  constructor
  · by_cases hd : d = m - 1
    · rw [ite_eq_left hd]
      apply sub_nonneg.mpr
      have hdr : d ≤ 2 * m - 2 := by omega
      rw [altChoose_positive_expansion m d (n - d + m - 2) (2 * m - 2) hdm hdr]
      have hmem : d ∈ range (d + 1) := mem_range.mpr (by omega)
      have hle := single_le_sum
        (f := fun s ↦ (m.choose s : ℤ) * (n - d + m - 2).choose (2 * m - 2 - s) *
          (m - s - 1).choose (d - s))
        (fun _ _ ↦ by positivity) hmem
      have harg : n - d + m - 2 = n - 1 := by omega
      have harg2 : 2 * m - 2 - d = m - 1 := by omega
      rw [harg]
      rw [harg, harg2, Nat.sub_self, Nat.choose_zero_right, Int.natCast_one, mul_one] at hle
      refine le_trans ?_ hle
      apply le_mul_of_one_le_left (by positivity)
      exact_mod_cast (show 1 ≤ m.choose d from Nat.choose_pos hdm.le)
    · rw [ite_eq_right hd, sub_zero]
      exact altChoose_nonneg m d _ _ hdm (by omega)
  · refine sub_le_iff_le_add.mpr (le_trans ?_ (le_add_of_nonneg_right ?_))
    · cases d with
      | zero => simp [altChoose]
      | succ d =>
        have hr := altChoose_recurrence m d (n - (d + 1) + m - 2) (2 * m - 2)
        rw [show n - (d + 1) + m - 2 + (d + 1) = n + m - 2 by omega] at hr
        linarith [altChoose_nonneg m d (n - (d + 1) + m - 2) (2 * m - 2) (by omega) (by omega)]
    · split <;> positivity

/-- Finite convolution for the coefficient of the C2 generating function in Lemma 5.1. -/
def sawinC2Coefficient (m d k : ℕ) : ℕ :=
  ∑ j ∈ range m, if j = d ∧ m - 1 - j ≤ k then
    (m - 1).choose j * (2 * m - 2).multichoose (k - (m - 1 - j)) else 0

/-- Extracting the coefficient gives the binomial product in (5.2). -/
theorem sawin_c2_coefficient (n m d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hdn : d ≤ n) :
    sawinC2Coefficient m d (n - d) =
      if d < m then (m - 1).choose d * (n + m - 2).choose (2 * m - 3) else 0 := by
  unfold sawinC2Coefficient
  by_cases hd : d < m
  · rw [ite_eq_left hd]
    rw [sum_eq_single d]
    · rw [ite_eq_left ⟨rfl, by omega⟩, Nat.multichoose_eq]
      have ht : n - d - (m - 1 - d) + (2 * m - 2) - 1 = n + m - 2 := by omega
      rw [Nat.add_comm (2 * m - 2), ht]
      congr 1
      rw [← Nat.choose_symm (by omega : n - d - (m - 1 - d) ≤ n + m - 2)]
      congr 1
      omega
    · intro j _ hj
      simp [hj]
    · simp [mem_range.mpr hd]
  · rw [ite_eq_right hd]
    apply sum_eq_zero
    intro j hj
    have hjd : j ≠ d := by have := mem_range.mp hj; omega
    simp [hjd]

end OddTwin.Certs
