module

public import OddTwin.Certs.S300Buch
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Method of steps for the real Buchstab profile

The finite iterates are globally continuous by construction. They agree
on increasing compact intervals, so their exact pointwise stabilization
gives the required profile, with no compactness or asymptotic assumption.
The value below 1 is chosen to be zero and is outside the delay domain.
-/

@[expose] public section

namespace OddTwin.Certs.BuchstabConstruction

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- A continuous numerator agreeing with the two local formulas. -/
def seedNumerator (x : ℝ) : ℝ := 1 + Real.log (max 1 (x - 1))

/-- The base profile, continuously extended over the entire real line. -/
def seed (x : ℝ) : ℝ := seedNumerator x / max 1 x

/-- The n-th global continuous iterate. Only values through 3+n are
retained; the rest of each iterate is an auxiliary extension. -/
def stage : ℕ → ℝ → ℝ
  | 0 => seed
  | n + 1 => fun x =>
      (seedNumerator (min x 3) + ∫ t in (3 : ℝ)..(max 3 x), stage n (t - 1)) / max 1 x

private theorem max_one_pos (x : ℝ) : 0 < max 1 x :=
  (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)

private theorem seed_numerator_continuous : Continuous seedNumerator := by
  have h : Continuous (fun x : ℝ => max 1 (x - 1)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  exact continuous_const.add (h.log (fun x => (max_one_pos (x - 1)).ne'))

/-- Every finite iterate is continuous even outside the interval where it
is already a solution of the delay equation. -/
theorem stage_continuous (n : ℕ) : Continuous (stage n) := by
  induction n with
  | zero =>
    exact seed_numerator_continuous.div (continuous_const.max continuous_id) (fun x => (max_one_pos x).ne')
  | succ n ih =>
    have hs : Continuous (fun t : ℝ => stage n (t - 1)) :=
      ih.comp (continuous_id.sub continuous_const)
    have hp : Continuous (fun x : ℝ => ∫ t in (3 : ℝ)..x, stage n (t - 1)) :=
      intervalIntegral.continuous_primitive (μ := volume) (fun a b => hs.intervalIntegrable a b) 3
    exact ((seed_numerator_continuous.comp (continuous_id.min continuous_const)).add
      (hp.comp (continuous_const.max continuous_id))).div
        (continuous_const.max continuous_id) (fun x => (max_one_pos x).ne')

theorem seed_short (x : ℝ) (h₁ : 1 ≤ x) (h₂ : x ≤ 2) :
    seed x = 1 / x := by
  unfold seed seedNumerator
  rw [max_eq_left (by linarith : x - 1 ≤ 1), Real.log_one, add_zero, max_eq_right h₁]

theorem seed_middle (x : ℝ) (h₂ : 2 ≤ x) :
    seed x = (1 + Real.log (x - 1)) / x := by
  unfold seed seedNumerator
  rw [max_eq_right (by linarith : 1 ≤ x - 1), max_eq_right (by linarith : 1 ≤ x)]

/-- The clamps make the exact base formula invariant on the initial range. -/
theorem stage_eq_seed (n : ℕ) (x : ℝ) (hx : x ≤ 3) : stage n x = seed x := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [stage, min_eq_left hx, max_eq_left hx, intervalIntegral.integral_same, add_zero, seed]

private theorem seed_numerator_three : seedNumerator 3 = 3 * seed 3 := by
  unfold seed
  rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 3)]
  ring

/-- Exact recurrence satisfied at each finite step above the cutoff. -/
theorem stage_succ_delay (n : ℕ) (x : ℝ) (hx : 3 ≤ x) :
    x * stage (n + 1) x = 3 * seed 3 + ∫ t in (3 : ℝ)..x, stage n (t - 1) := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : x ≠ 0 := by linarith
  simp only [stage, min_eq_right hx, max_eq_right hx, max_eq_right hx₁]
  rw [seed_numerator_three, mul_comm x, div_mul_cancel₀ _ hx₀]

/-- Successive iterates agree through the end of the earlier stage.
The integration argument only uses the previous interval after shifting
the integration variable down by 1. -/
theorem stage_succ_agrees (n : ℕ) :
    EqOn (stage (n + 1)) (stage n) (Icc (1 : ℝ) (3 + (n : ℝ))) := by
  induction n with
  | zero =>
    intro x hx
    have h : x ≤ (3 : ℝ) := by simpa using hx.2
    rw [stage_eq_seed _ _ h, stage_eq_seed _ _ h]
  | succ n ih =>
    intro x hx
    by_cases h : x ≤ 3
    · rw [stage_eq_seed _ _ h, stage_eq_seed _ _ h]
    · have h₃ : 3 ≤ x := le_of_not_ge h
      have hx' : x ≤ 3 + (n : ℝ) + 1 := by
        simpa only [Nat.cast_succ, add_assoc] using hx.2
      have hI : (∫ t in (3 : ℝ)..x, stage (n + 1) (t - 1)) =
          ∫ t in (3 : ℝ)..x, stage n (t - 1) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h₃]
        intro t ht
        exact ih ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hnew := stage_succ_delay (n + 1) x h₃
      have hold := stage_succ_delay n x h₃
      rw [hI] at hnew
      exact mul_left_cancel₀ (by linarith : x ≠ 0) (hnew.trans hold.symm)

/-- Agreement of any later stage on the whole earlier compact interval. -/
theorem stage_agrees_of_le {n m : ℕ} (h : n ≤ m) :
    EqOn (stage m) (stage n) (Icc (1 : ℝ) (3 + (n : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp [Set.EqOn]
  | succ k ih =>
    intro x hx
    have hcast : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k
    have hmem : x ∈ Icc (1 : ℝ) (3 + ((n + k : ℕ) : ℝ)) :=
      ⟨hx.1, hx.2.trans (by linarith)⟩
    exact (stage_succ_agrees (n+k) hmem).trans (ih hx)

/-- The exact stabilized Buchstab function. Below 1 we take the standard
zero extension, not the globally continuous auxiliary extension. -/
def realBuchstab (x : ℝ) : ℝ :=
  if 1 ≤ x then stage ⌈x⌉₊ x else 0

theorem real_buchstab_zero_below_one (x : ℝ) (hx : x < 1) : realBuchstab x = 0 := by
  simp only [realBuchstab, ite_eq_right (not_le_of_gt hx)]

/-- The point-dependent choice of stage agrees with each valid fixed
stage on its entire settled interval. -/
theorem real_buchstab_eq_stage (n : ℕ) :
    EqOn realBuchstab (stage n) (Icc (1 : ℝ) (3 + (n : ℝ))) := by
  intro x hx
  unfold realBuchstab
  rw [ite_eq_left hx.1]
  by_cases hn : n ≤ ⌈x⌉₊
  · exact stage_agrees_of_le hn hx
  · have hle : ⌈x⌉₊ ≤ n := by omega
    have hx' : x ∈ Icc (1 : ℝ) (3 + (⌈x⌉₊ : ℝ)) :=
      ⟨hx.1, (Nat.le_ceil x).trans (by linarith)⟩
    exact (stage_agrees_of_le hle hx').symm

theorem real_buchstab_eq_seed (x : ℝ) (h₁ : 1 ≤ x) (h₃ : x ≤ 3) :
    realBuchstab x = seed x := by
  exact real_buchstab_eq_stage 0 ⟨h₁, by simpa using h₃⟩

/-- Locally the limit is a single continuous finite stage, including
right-neighborhood continuity at the endpoint 1. -/
theorem real_buchstab_continuousOn : ContinuousOn realBuchstab (Ici 1) := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hx₃ : x < 3 + (n : ℝ) := by linarith
  have hm : Iio (3 + (n : ℝ)) ∈ 𝓝[Ici (1 : ℝ)] x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx₃)
  have he : realBuchstab =ᶠ[𝓝[Ici (1 : ℝ)] x] stage n := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ici (1 : ℝ)) (a := x), hm] with t h₁ h₃
    exact real_buchstab_eq_stage n ⟨h₁, h₃.le⟩
  exact ((stage_continuous n).continuousAt.continuousWithinAt).congr_of_eventuallyEq_of_mem he hx

/-- The stabilized profile satisfies the integral delay for every z≥3. -/
theorem real_buchstab_delay (z : ℝ) (hz : 3 ≤ z) :
    z * realBuchstab z = 3 * realBuchstab 3 + ∫ t in (3 : ℝ)..z, realBuchstab (t - 1) := by
  obtain ⟨n, hn⟩ := exists_nat_ge z
  have hAt : realBuchstab z = stage (n + 1) z :=
    real_buchstab_eq_stage _ ⟨by linarith, by rw [Nat.cast_succ]; linarith⟩
  have hAt3 : realBuchstab 3 = seed 3 := real_buchstab_eq_seed 3 (by norm_num) le_rfl
  have hI : (∫ t in (3 : ℝ)..z, realBuchstab (t - 1)) =
      ∫ t in (3 : ℝ)..z, stage n (t - 1) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hz]
    intro t ht
    exact real_buchstab_eq_stage _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hAt, hAt3, hI]
  exact stage_succ_delay n z hz

/-- Inhabitation of the actual S300 analytic interface, without extra
axioms or hypotheses. -/
theorem real_buchstab_equations : S300BuchstabEquations realBuchstab := by
  refine ⟨?_, ?_, real_buchstab_continuousOn, real_buchstab_delay⟩
  · intro x h₁ h₂
    exact (real_buchstab_eq_seed x h₁ (by linarith)).trans (seed_short x h₁ h₂)
  · intro x h₂ h₃
    exact (real_buchstab_eq_seed x (by linarith) h₃).trans (seed_middle x h₂)

theorem exists_s300_buchstab : ∃ ω : ℝ → ℝ, S300BuchstabEquations ω :=
  ⟨realBuchstab, real_buchstab_equations⟩

/-- Any solution of the stated equations agrees with the settled
finite iterate. This also proves uniqueness on the supported range. -/
theorem equation_solution_eq_stage (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω) (n : ℕ) :
    EqOn ω (stage n) (Icc (1 : ℝ) (3 + (n : ℝ))) := by
  have hbase (x : ℝ) (h₁ : 1 ≤ x) (h₃ : x ≤ 3) : ω x = seed x := by
    rcases le_total x 2 with h | h
    · exact (hω.short x h₁ h).trans (seed_short x h₁ h).symm
    · exact (hω.middle x h h₃).trans (seed_middle x h).symm
  induction n with
  | zero =>
    intro x hx
    exact hbase x hx.1 (by simpa using hx.2)
  | succ n ih =>
    intro x hx
    by_cases h : x ≤ 3
    · exact (hbase x hx.1 h).trans (stage_eq_seed _ _ h).symm
    · have h₃ : 3 ≤ x := le_of_not_ge h
      have hx' : x ≤ 3 + (n : ℝ) + 1 := by
        simpa only [Nat.cast_succ, add_assoc] using hx.2
      have hI : (∫ t in (3 : ℝ)..x, ω (t - 1)) =
          ∫ t in (3 : ℝ)..x, stage n (t - 1) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h₃]
        intro t ht
        exact ih ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdelay := hω.delay x h₃
      rw [hbase 3 (by norm_num) le_rfl, hI] at hdelay
      exact mul_left_cancel₀ (by linarith : x ≠ 0) (hdelay.trans (stage_succ_delay n x h₃).symm)

theorem real_buchstab_unique_on_support (ω : ℝ → ℝ) (hω : S300BuchstabEquations ω) :
    EqOn ω realBuchstab (Ici 1) := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_ge x
  have hm : x ∈ Icc (1 : ℝ) (3 + (n : ℝ)) := ⟨hx, by linarith⟩
  exact (equation_solution_eq_stage ω hω n hm).trans (real_buchstab_eq_stage n hm).symm

end
end OddTwin.Certs.BuchstabConstruction
