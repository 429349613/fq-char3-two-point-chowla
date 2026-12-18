module

public import OddTwin.Certs.AbelLayerCore
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! The exact piecewise-linear comparison-model ramps. The degree-unit
width is real; their boundaries need not be integer degrees. -/

@[expose] public section

namespace OddTwin.Certs.ModelLayers

open scoped BigOperators
noncomputable section

/-- The layer indexed from zero has its slope between iδ and (i+1)δ. -/
def ramp (δ : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  min 1 (max 0 (((i : ℝ) + 1) * δ - s) / δ)

def rampDiff (δ : ℝ) (i s : ℕ) : ℝ := ramp δ i (s : ℝ) - ramp δ i ((s : ℝ) + 1)

private theorem ramp_one_of_left {δ s : ℝ} (hδ : 0 < δ) (i : ℕ)
    (hs : s ≤ (i : ℝ) * δ) : ramp δ i s = 1 := by
  unfold ramp
  apply min_eq_left
  apply (le_div_iff₀ hδ).2
  rw [one_mul]
  exact (show δ ≤ ((i : ℝ) + 1) * δ - s by nlinarith only [hs]).trans (le_max_right _ _)

private theorem ramp_zero_of_right {δ s : ℝ} (i : ℕ)
    (hs : ((i : ℝ) + 1) * δ ≤ s) : ramp δ i s = 0 := by
  simp only [ramp, max_eq_left (sub_nonpos.mpr hs), zero_div, min_eq_right zero_le_one]

/-- Normalized F_i(s/n) exactly equals the degree-unit ramp of width nΔ. -/
theorem ramp_scale (n Δ s : ℝ) (i : ℕ) (hn : 0 < n) (hΔ : 0 < Δ) :
    ramp (n * Δ) i s = ramp Δ i (s / n) := by
  have he : ((i : ℝ) + 1) * (n * Δ) - s = n * (((i : ℝ) + 1) * Δ - s / n) := by
    field_simp [hn.ne']
  unfold ramp
  rw [he, mul_comm n (((i : ℝ) + 1) * Δ - s / n), ← zero_mul n,
    ← max_mul_of_nonneg 0 (((i : ℝ) + 1) * Δ - s / n) hn.le, zero_mul]
  congr 1
  field_simp [hn.ne', hΔ.ne']

theorem ramp_diff_nonneg (δ : ℝ) (hδ : 0 < δ) (i s : ℕ) :
    0 ≤ rampDiff δ i s := by
  apply sub_nonneg.mpr
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (max_le_max le_rfl (by linarith)) hδ.le)

private theorem ramp_telescope_form (δ : ℝ) (hδ : 0 < δ) (i : ℕ) (s : ℝ) :
    ramp δ i s =
      (max 0 (((i : ℝ) + 1) * δ - s) - max 0 ((i : ℝ) * δ - s)) / δ := by
  by_cases hl : s ≤ (i : ℝ) * δ
  · have hℓ := sub_nonneg.mpr hl
    have hᵤ : 0 ≤ ((i : ℝ) + 1) * δ - s := by nlinarith only [hl, hδ]
    rw [ramp_one_of_left hδ i hl, max_eq_right hℓ, max_eq_right hᵤ, eq_div_iff hδ.ne']
    ring
  · by_cases hu : ((i : ℝ) + 1) * δ ≤ s
    · have hℓ : (i : ℝ) * δ - s ≤ 0 := by nlinarith only [hu, hδ]
      simp only [ramp_zero_of_right i hu, max_eq_left (sub_nonpos.mpr hu), max_eq_left hℓ,
        sub_self, zero_div]
    · have hℓ : (i : ℝ) * δ - s ≤ 0 := sub_nonpos.mpr (le_of_not_ge hl)
      have hᵤ : 0 ≤ ((i : ℝ) + 1) * δ - s := sub_nonneg.mpr (le_of_not_ge hu)
      have hK : (((i : ℝ) + 1) * δ - s) / δ ≤ 1 :=
        (div_le_iff₀ hδ).2 (by nlinarith only [hℓ])
      simp only [ramp, max_eq_right hᵤ, max_eq_left hℓ, sub_zero, min_eq_right hK]

theorem sum_ramp_eq (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (s : ℝ) :
    (∑ i ∈ Finset.range k, ramp δ i s) =
      (max 0 ((k : ℝ) * δ - s) - max 0 (-s)) / δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ramp_telescope_form δ hδ k s, Nat.cast_succ]
    ring

/-- The total slope of the consecutive ramps is at most 1/δ over a unit
sampling interval, including when that interval straddles a boundary. -/
theorem sum_ramp_diff_le (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (s : ℕ) :
    (∑ i ∈ Finset.range k, rampDiff δ i s) ≤ 1 / δ := by
  unfold rampDiff
  rw [Finset.sum_sub_distrib, sum_ramp_eq k δ hδ, sum_ramp_eq k δ hδ,
    max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg s)),
    max_eq_left (neg_nonpos.mpr (show 0 ≤ (s : ℝ) + 1 by positivity))]
  simp only [sub_zero]
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hδ.le
  let g := (k : ℝ) * δ - (s : ℝ)
  change max 0 g - max 0 ((k : ℝ) * δ - ((s : ℝ) + 1)) ≤ 1
  rw [show (k : ℝ) * δ - ((s : ℝ) + 1) = g - 1 by dsimp [g]; ring]
  have hx : g - 1 ≤ max 0 (g - 1) := le_max_right _ _
  have hy : 0 ≤ max 0 (g - 1) := le_max_left _ _
  have h : max 0 g ≤ max 0 (g - 1) + 1 := max_le (by linarith) (by linarith)
  linarith

/-- The actual unit difference is nonzero only if its sampling interval
meets the interior of the ramp; equal endpoints cause no leakage. -/
theorem ramp_diff_support (δ : ℝ) (hδ : 0 < δ) (i s : ℕ) (hs : rampDiff δ i s ≠ 0) :
    (s : ℝ) < ((i : ℝ) + 1) * δ ∧ (i : ℝ) * δ < (s : ℝ) + 1 := by
  constructor
  · by_contra! h
    apply hs
    unfold rampDiff
    rw [ramp_zero_of_right i h, ramp_zero_of_right i (by linarith), sub_self]
  · by_contra! h
    apply hs
    unfold rampDiff
    rw [ramp_one_of_left hδ i (by linarith), ramp_one_of_left hδ i h, sub_self]

/-- Abel specification for the actual signed layers, whenever the upper
truncation is beyond the last nonzero ramp value. -/
theorem signed_ramp_eq_smooth (b : ℕ → ℝ) (t V i : ℕ) (δ : ℝ)
    (hEnd : ((i : ℝ) + 1) * δ ≤ (t : ℝ) + (V : ℝ)) :
    (∑ v ∈ Finset.range V, b v * ramp δ i ((t + v : ℕ) : ℝ)) =
      smooth (Finset.range V) (cumulative b) (rampDiff δ) i t := by
  rw [abel_cumulative b (fun s : ℕ => ramp δ i (s : ℝ)) t V]
  have hF : ramp δ i ((t + V : ℕ) : ℝ) = 0 :=
    ramp_zero_of_right i (by simpa only [Nat.cast_add] using hEnd)
  rw [hF, mul_zero, add_zero]
  simp only [smooth, rampDiff, Nat.cast_add, Nat.cast_one]

/-- The integer times whose forward r-window may meet an internal slope
boundary. The left endpoint is strict and the right endpoint is closed. -/
def boundaryTimes (times : Finset ℕ) (k : ℕ) (δ : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.Ico 1 k).biUnion (fun i =>
    times.filter (fun t : ℕ => (t : ℝ) < (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ (t : ℝ) + (r : ℝ)))

theorem boundary_times_subset (times : Finset ℕ) (k : ℕ) (δ : ℝ) (r : ℕ) :
    boundaryTimes times k δ r ⊆ times := by
  intro t ht
  obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.1 ht
  exact (Finset.mem_filter.1 hx).1

/-- An arbitrary real boundary can produce at most r integer time points. -/
theorem one_boundary_card_le (times : Finset ℕ) (b : ℝ) (r : ℕ) :
    (times.filter (fun t : ℕ => (t : ℝ) < b ∧ b ≤ (t : ℝ) + (r : ℝ))).card ≤ r := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  let s : Finset ℕ := times.filter (fun t : ℕ => (t : ℝ) < b ∧ b ≤ (t : ℝ) + (r : ℝ))
  have hh : s.map e ⊆ Finset.Ico (⌈b⌉ - (r : ℤ)) ⌈b⌉ := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨_, hu, hv⟩ := Finset.mem_filter.1 ht
    have hlt : (t : ℤ) < ⌈b⌉ := Int.lt_ceil.2 (by exact_mod_cast hu)
    have hle : ⌈b⌉ ≤ (t : ℤ) + (r : ℤ) := Int.ceil_le.2 (by exact_mod_cast hv)
    exact Finset.mem_Ico.2 ⟨by change ⌈b⌉ - (r : ℤ) ≤ (t : ℤ); omega, hlt⟩
  have h := Finset.card_le_card hh
  rw [Finset.card_map, Int.card_Ico,
    show ⌈b⌉ - (⌈b⌉ - (r : ℤ)) = (r : ℤ) by omega, Int.toNat_natCast] at h
  exact h

theorem boundary_times_card_le (times : Finset ℕ) (k : ℕ) (δ : ℝ) (r : ℕ) :
    (boundaryTimes times k δ r).card ≤ (k - 1) * r := by
  unfold boundaryTimes
  calc
    _ ≤ ∑ i ∈ Finset.Ico 1 k,
        (times.filter (fun t : ℕ => (t : ℝ) < (i : ℝ) * δ ∧ (i : ℝ) * δ ≤ (t : ℝ) + (r : ℝ))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.Ico 1 k, r := Finset.sum_le_sum (fun i _ => one_boundary_card_le times _ r)
    _ = _ := by simp [Nat.card_Ico]

/-- If the zero-degree atom's window is shorter than a layer, it is
not in any boundary strip and enjoys the separated estimate. -/
theorem zero_not_mem_boundary_times (times : Finset ℕ) (k r : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hrδ : (r : ℝ) < δ) :
    0 ∉ boundaryTimes times k δ r := by
  intro ht
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 ht
  have hOne : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hi).1
  have hL : δ ≤ (i : ℝ) * δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hδ.le
  have hR : (i : ℝ) * δ ≤ (r : ℝ) := by
    simpa only [Nat.cast_zero, zero_add] using (Finset.mem_filter.1 hx).2.2
  exact (not_le_of_gt hrδ) (hL.trans hR)

/-- Off the r-wide internal strips, the true sampled ramps are early
separated. The use of v<r absorbs the unit-width difference window. -/
theorem ramp_early_separated (times : Finset ℕ) (k t r : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (ht : t ∈ times) (hClean : t ∉ boundaryTimes times k δ r) :
    EarlySeparated (Finset.range k) (rampDiff δ) t r := by
  have hOrd (i j v w : ℕ) (hij : i < j) (hj : j < k) (hw : w < r) :
      rampDiff δ i (t + v) * rampDiff δ j (t + w) = 0 := by
    by_contra h
    have h₁ := (ramp_diff_support δ hδ i (t + v) (fun hh => h (by rw [hh, zero_mul]))).1
    have h₂ := (ramp_diff_support δ hδ j (t + w) (fun hh => h (by rw [hh, mul_zero]))).2
    have hL : (t : ℝ) < ((i : ℝ) + 1) * δ :=
      (show (t : ℝ) ≤ ((t + v : ℕ) : ℝ) by exact_mod_cast (Nat.le_add_right t v)).trans_lt h₁
    have hCast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
    have hR₁ := (mul_le_mul_of_nonneg_right hCast hδ.le).trans_lt h₂
    have hR₂ : ((t + w : ℕ) : ℝ) + 1 ≤ (t : ℝ) + (r : ℝ) := by
      exact_mod_cast (show (t + w) + 1 ≤ t + r by omega)
    have hBound : i+1 ∈ Finset.Ico 1 k :=
      Finset.mem_Ico.2 ⟨by omega, by omega⟩
    apply hClean
    exact Finset.mem_biUnion.2 ⟨i+1, hBound, Finset.mem_filter.2 ⟨ht,
      by simpa only [Nat.cast_add, Nat.cast_one] using And.intro hL (hR₁.le.trans hR₂)⟩⟩
  intro i hi j hj hij v w hv hw
  rcases lt_or_gt_of_ne hij with h | h
  · exact hOrd i j v w h (Finset.mem_range.1 hj) hw
  · rw [mul_comm]
    exact hOrd j i w v h (Finset.mem_range.1 hi) hv

end
end OddTwin.Certs.ModelLayers
