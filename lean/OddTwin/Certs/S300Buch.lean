module

public import OddTwin.Certs.QuadratureLogNet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp

/-!
# Log net and Buchstab cell envelope for the zero-automorphic baseline

The S300 verifier uses denominator 256 and retains the rational upper
endpoint rounded at scale `10^38`. This is not the extra `10^12` rounding
used by the post-breach quadrature. The first lemma below identifies the
same range-reduced enclosure at even anchors of the 512-grid.

The cell lemmas certify the branches of `buch(i,d)`, including the upper
bound on the entire real cell from the Buchstab equations. They do not
certify all 520,710 cells, their weighted median, or their aggregate sum.
-/

@[expose] public section

namespace OddTwin.Certs

/-- The denominator-256 anchor index, before converting back to a rational. -/
def s300LogGridIndex (num den : ℕ) : ℕ := (256 * num) / den

/-- S300's floor of the scaled rational is the same Euclidean integer index. -/
theorem s300_log_index_eq_floor (num den : ℕ) :
    (s300LogGridIndex num den : ℤ) = ⌊(256 : ℚ) * ((num : ℚ) / den)⌋ := by
  unfold s300LogGridIndex
  have H : (256 : ℚ) * ((num : ℚ) / den) = ((256 * num : ℕ) : ℚ) / den := by
    push_cast
    rw [mul_div_assoc]
  rw [H, Rat.floor_natCast_div_natCast]
  exact Int.natCast_ediv _ _

/-- Doubling the grid index leaves both the anchor and its binary range reduction unchanged. -/
theorem s300_log_box_eq_even_512 (j : ℕ) (hj : 256 ≤ j) :
    logGridBoxUpper (2 * j) =
      let k := j.log2 - 8
      let r : ℚ := (j : ℚ) / (256 * 2 ^ k)
      (⌈(10 ^ 38 : ℚ) * (atanhLogUpper r + (k : ℚ) * atanhLogUpper 2)⌉ : ℚ) / 10 ^ 38 := by
  have hj₀ : j ≠ 0 := by omega
  have hk : logGridShift (2 * j) = j.log2 - 8 := by
    unfold logGridShift
    rw [Nat.log2_two_mul hj₀]
    omega
  have hr : logGridReduced (2 * j) = (j : ℚ) / (256 * 2 ^ (j.log2 - 8)) := by
    unfold logGridReduced
    rw [hk]
    push_cast
    field_simp
    norm_num
  unfold logGridBoxUpper logGridRawUpper
  rw [hr, hk]

/-- Exact S300 logarithm bound: the 38-decimal anchor value plus the rational tangent increment. -/
def s300LogUpper (num den : ℕ) : ℚ :=
  let j := s300LogGridIndex num den
  let t : ℚ := (j : ℚ) / 256
  let x : ℚ := (num : ℚ) / den
  logGridBoxUpper (2 * j) + (x - t) / t

/-- Every S300 logarithm query is bounded by its denominator-256 tangent formula. -/
theorem log_le_s300_log_upper (num den : ℕ) (hd : 0 < den) (hn : den ≤ num) :
    Real.log ((num : ℝ) / den) ≤ (s300LogUpper num den : ℝ) := by
  let j := s300LogGridIndex num den
  have hj : 256 ≤ j := (Nat.le_div_iff_mul_le hd).2 (Nat.mul_le_mul_left 256 hn)
  have hj₂ : 512 ≤ 2 * j := by omega
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hn' : (0 : ℝ) < num := by exact_mod_cast hd.trans_le hn
  have he : ((2 * j : ℕ) : ℝ) / 512 = (j : ℝ) / 256 := by push_cast; ring
  have ha := (log_grid_rounded_interval (2 * j) hj₂).2
  rw [he] at ha
  have h := log_upper_tangent ((j : ℝ) / 256) ((num : ℝ) / den)
    (logGridBoxUpper (2 * j) : ℝ) (by positivity) (by positivity) ha
  unfold s300LogUpper
  push_cast
  exact h

/-- Exact implementation of all three branches of `buch(i,d)` from S300. -/
def s300Buch (i d : ℕ) : ℚ :=
  if i + 1 ≤ 2 * d then 1 / i
  else if 2 * d ≤ i ∧ i + 1 ≤ 3 * d then
    min (buchstabEnvelopeConstant / d) ((1 + s300LogUpper (i + 1 - d) d) / i)
  else max (1 / i) (buchstabEnvelopeConstant / d)

/-- The source's upper constant satisfies the required exact logarithmic comparison. -/
theorem buchstab_constant_neg_log_lt :
    - Real.log ((71 : ℝ) / 125) < 71 / 125 := by
  have hpos : (0 : ℝ) < 27 / 98 := by norm_num
  have hlt : (27 : ℝ) / 98 < 1 := by norm_num
  have h := Real.log_div_le_sum_range_add hpos.le hlt 3
  have hfrac : (1 + (27 : ℝ) / 98) / (1 - 27 / 98) = 125 / 71 := by norm_num
  rw [hfrac] at h
  have hneg : - Real.log ((71 : ℝ) / 125) = Real.log (125 / 71) := by
    rw [← Real.log_inv]
    norm_num
  rw [hneg]
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The constant bounds the explicit middle expression, by the log tangent inequality. -/
theorem buchstab_middle_cap (z : ℝ) (hz : 1 < z) :
    (1 + Real.log (z - 1)) / z < (71 : ℝ) / 125 := by
  let k : ℝ := 71 / 125
  have hk : 0 < k := by norm_num [k]
  have h := log_upper_tangent (1 / k) (z - 1) (Real.log (1 / k))
    (by positivity) (by linarith) le_rfl
  have hneg : Real.log (1 / k) < k := by
    dsimp [k]
    rw [one_div, Real.log_inv]
    exact buchstab_constant_neg_log_lt
  have he : (z - 1 - 1 / k) / (1 / k) = k * (z - 1) - 1 := by field_simp
  rw [he] at h
  change _ < k
  apply (div_lt_iff₀ (by linarith : 0 < z)).2
  have hstrict : Real.log (z - 1) < k + (k * (z - 1) - 1) :=
    h.trans_lt (add_lt_add_of_lt_of_le hneg le_rfl)
  calc
    _ < 1 + (k + (k * (z - 1) - 1)) := add_lt_add_of_le_of_lt le_rfl hstrict
    _ = k * z := by ring

/-- The three branches majorize the Buchstab density on the entire real cell,
from the two exact local pieces and the global Buchstab cap. -/
theorem s300_buchstab_cell_upper_of_cap (ω : ℝ → ℝ) (i d : ℕ) (x : ℝ)
    (hi : 0 < i) (hd : 0 < d) (hdx : (d : ℝ) ≤ x) (hix : (i : ℝ) ≤ x)
    (hxi : x ≤ (i : ℝ) + 1)
    (hShort : ∀ z : ℝ, 1 ≤ z → z ≤ 2 → ω z = 1 / z)
    (hMid : ∀ z : ℝ, 2 ≤ z → z ≤ 3 → ω z = (1 + Real.log (z - 1)) / z)
    (hCap : ∀ z : ℝ, 2 ≤ z → ω z ≤ (buchstabEnvelopeConstant : ℝ)) :
    ω (x / (d : ℝ)) / (d : ℝ) ≤ (s300Buch i d : ℝ) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hratio : (1 : ℝ) ≤ x / d := (le_div_iff₀ hd').2 (by simpa using hdx)
  have hsmall (h : x / (d : ℝ) ≤ 2) :
      ω (x / (d : ℝ)) / (d : ℝ) ≤ (1 : ℝ) / i := by
    rw [hShort _ hratio h, div_div, div_mul_cancel₀ x hd'.ne']
    exact one_div_le_one_div_of_le hi' hix
  have hlarge (h : 2 ≤ x / (d : ℝ)) :
      ω (x / (d : ℝ)) / (d : ℝ) ≤ (buchstabEnvelopeConstant : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right (hCap _ h) hd'.le
  unfold s300Buch
  by_cases h₁ : i + 1 ≤ 2 * d
  · have h₂ : (i : ℝ) + 1 ≤ 2 * d := by exact_mod_cast h₁
    rw [ite_eq_left h₁]
    push_cast
    exact hsmall ((div_le_iff₀ hd').2 (hxi.trans h₂))
  · rw [ite_eq_right h₁]
    by_cases hh : 2 * d ≤ i ∧ i + 1 ≤ 3 * d
    · have h₂ : (2 : ℝ) * d ≤ i := by exact_mod_cast hh.1
      have h₃ : (i : ℝ) + 1 ≤ 3 * d := by exact_mod_cast hh.2
      have hlow : (2 : ℝ) ≤ x / d := (le_div_iff₀ hd').2 (h₂.trans hix)
      have hupp : x / (d : ℝ) ≤ 3 := (div_le_iff₀ hd').2 (hxi.trans h₃)
      rw [ite_eq_left hh, Rat.cast_min]
      push_cast
      apply le_min (hlarge hlow)
      rw [hMid _ hlow hupp, div_div, div_mul_cancel₀ x hd'.ne']
      have hL : d ≤ i + 1 - d := by omega
      have hnum : x / (d : ℝ) - 1 ≤ ((i + 1 - d : ℕ) : ℝ) / d := by
        rw [Nat.cast_sub (by omega : d ≤ i+1), sub_div, div_self hd'.ne']
        push_cast
        have hz := (div_le_div_iff_of_pos_right hd').2 hxi
        linarith
      have hlog := (Real.log_le_log (by linarith : 0 < x / (d : ℝ) - 1) hnum).trans
        (log_le_s300_log_upper (i + 1 - d) d hd hL)
      have hlog₀ := Real.log_nonneg (by linarith : 1 ≤ x / (d : ℝ) - 1)
      exact div_le_div₀ (by linarith) (by linarith) hi' hix
    · rw [ite_eq_right hh, Rat.cast_max]
      push_cast
      rcases le_total (x / (d : ℝ)) 2 with hl | hr
      · exact (hsmall hl).trans (le_max_left _ _)
      · exact (hlarge hr).trans (le_max_right _ _)

/-- The local formulas, continuity, and integrated delay equation of the Buchstab profile.
These describe the analytic input to the finite verifier without assuming the desired cap. -/
structure S300BuchstabEquations (ω : ℝ → ℝ) : Prop where
  short : ∀ z : ℝ, 1 ≤ z → z ≤ 2 → ω z = 1 / z
  middle : ∀ z : ℝ, 2 ≤ z → z ≤ 3 → ω z = (1 + Real.log (z - 1)) / z
  continuous : ContinuousOn ω (Set.Ici 1)
  delay : ∀ z : ℝ, 3 ≤ z → z * ω z = 3 * ω 3 + ∫ t in (3 : ℝ)..z, ω (t - 1)

open MeasureTheory

/-- The middle-interval cap propagates to the whole tail by the Buchstab delay equation. -/
theorem buchstab_global_cap_of_equations (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω) :
    ∀ z : ℝ, 2 ≤ z → ω z < (buchstabEnvelopeConstant : ℝ) := by
  let K : ℝ := (buchstabEnvelopeConstant : ℝ)
  have hKm : K = (71 : ℝ) / 125 := by norm_num [K, buchstabEnvelopeConstant]
  have hMid (x : ℝ) (hlo : 2 ≤ x) (hhi : x ≤ 3) : ω x < K := by
    rw [hω.middle x hlo hhi, hKm]
    exact buchstab_middle_cap x (by linarith)
  have hStep (n : ℕ) : ∀ x : ℝ, 2 ≤ x → x ≤ 3 + (n : ℝ) → ω x < K := by
    induction n with
    | zero =>
      intro x hlo hhi
      exact hMid x hlo (by simpa using hhi)
    | succ n ih =>
      intro x hlo hhi
      by_cases hx : x ≤ 3
      · exact hMid x hlo hx
      · have h3 : 3 ≤ x := (lt_of_not_ge hx).le
        have hcont : ContinuousOn (fun t : ℝ ↦ ω (t - 1)) (Set.Icc 3 x) :=
          hω.continuous.comp (continuous_id.sub continuous_const).continuousOn (by
            intro t ht
            have ht' : 3 ≤ t := ht.1
            change (1 : ℝ) ≤ t - 1
            linarith)
        have hf : IntervalIntegrable (fun t : ℝ ↦ ω (t - 1)) volume 3 x :=
          hcont.intervalIntegrable_of_Icc h3
        have hg : IntervalIntegrable (fun _ : ℝ ↦ K) volume 3 x :=
          continuous_const.intervalIntegrable _ _
        have hI := intervalIntegral.integral_mono_on h3 hf hg (by
          intro t ht
          have htL : 3 ≤ t := ht.1
          have htU : t ≤ x := ht.2
          rw [Nat.cast_succ] at hhi
          exact (ih (t - 1) (by linarith) (by linarith)).le)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hI
        have hprod : x * ω x < x * K := calc
          x * ω x = 3 * ω 3 + ∫ t in (3 : ℝ)..x, ω (t - 1) := hω.delay x h3
          _ < 3 * K + (x - 3) * K := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left (hMid 3 (by norm_num) le_rfl) (by norm_num)) hI
          _ = x * K := by ring
        rw [mul_comm x (ω x), mul_comm x K] at hprod
        exact (mul_lt_mul_iff_left₀ (by linarith : 0 < x)).1 hprod
  intro z hz
  obtain ⟨n, hn⟩ := exists_nat_ge z
  exact hStep n z hz (by linarith)

/-- S300's exact rational three-branch value bounds the real density on the cell,
using only the defining Buchstab equations and no assumed numerical cap. -/
theorem s300_buchstab_cell_upper (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    (i d : ℕ) (x : ℝ) (hi : 0 < i) (hd : 0 < d) (hdx : (d : ℝ) ≤ x)
    (hix : (i : ℝ) ≤ x) (hxi : x ≤ (i : ℝ) + 1) :
    ω (x / (d : ℝ)) / (d : ℝ) ≤ (s300Buch i d : ℝ) :=
  s300_buchstab_cell_upper_of_cap ω i d x hi hd hdx hix hxi hω.short hω.middle
    (fun x hx ↦ (buchstab_global_cap_of_equations ω hω x hx).le)

/-- The rational verifier value majorizes the actual supremum of the Buchstab density
on the unit cell whenever the cell is in the support of that density. -/
theorem s300_buchstab_cell_sup (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω)
    (i d : ℕ) (hd : 0 < d) (hdi : d ≤ i) :
    sSup ((fun x : ℝ ↦ ω (x / (d : ℝ)) / (d : ℝ)) '' Set.Icc (i : ℝ) (i + 1)) ≤
      (s300Buch i d : ℝ) := by
  apply csSup_le
  · exact (Set.nonempty_Icc.mpr (by linarith : (i : ℝ) ≤ i + 1)).image _
  · rintro y ⟨x, hx, rfl⟩
    have hd' : (d : ℝ) ≤ i := by exact_mod_cast hdi
    exact s300_buchstab_cell_upper ω hω i d x (hd.trans_le hdi) hd (hd'.trans hx.1) hx.1 hx.2

end OddTwin.Certs
