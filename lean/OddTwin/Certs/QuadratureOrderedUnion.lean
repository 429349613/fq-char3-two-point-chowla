module

public import OddTwin.Certs.EightBoxAndQuadratureCert
public import OddTwin.Certs.QuadraturePointwise
public import OddTwin.Certs.QuadratureUniversalIndex
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Ordered-union continuum coefficient and two orientations

The formal arithmetic of the proposed layer cutoffs is separated from
the prime-count comparison. We evaluate the real layer integral and
the finite layer limit, and identify the resulting two-orientation
continuum expression with the quadrature's actual `outerDensity`.
An explicit counterexample shows why the diagonal cutoff identity
alone does not justify the off-diagonal deletion in a square.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion

open MeasureTheory Filter Set
open UniversalBridge
open QuadratureGrid (logDensity logDensity_eq_positive_part)
open scoped BigOperators ENNReal Topology

/-- Maximum layer height used in equation (4.3). -/
noncomputable def layerHeight (d : ℝ) : ℝ := d / 5

/-- Uniform layer spacing for k layers. -/
noncomputable def layerStep (d : ℝ) (k : ℕ) : ℝ := layerHeight d / k

/-- The proposed smaller cutoff of a layer at height h, with margin ε. -/
def layerCutoff (d ε h : ℝ) : ℝ := d - ε - 4 * h

/-- Right-endpoint sum of the proposed cutoff profile. -/
noncomputable def finiteLayerMass (d ε : ℝ) (k : ℕ) : ℝ :=
  layerStep d k * ∑ i ∈ Finset.range k, layerCutoff d ε (layerStep d k * ((i : ℝ) + 1))

/-- The actual real interval integral of the cutoff profile. -/
noncomputable def continuumLayerMass (d ε : ℝ) : ℝ :=
  ∫ h in (0 : ℝ)..layerHeight d, layerCutoff d ε h

private theorem sum_range_cast_add_one (k : ℕ) :
    (∑ i ∈ Finset.range k, ((i : ℝ) + 1)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The finite layer proof has an exact, explicitly signed discretization error. -/
theorem finiteLayerMass_eq (d ε : ℝ) {k : ℕ} (hk : 0 < k) :
    finiteLayerMass d ε k = (3 / 25) * d^2 - ε * d / 5 - ((2 / 25) * d^2) / k := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [finiteLayerMass, layerCutoff, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast_add_one]
  unfold layerStep layerHeight
  field_simp
  ring

/-- The layer integral gives `3d²/25` at ε=0. -/
theorem continuumLayerMass_eq (d ε : ℝ) :
    continuumLayerMass d ε = (3 / 25) * d^2 - ε * d / 5 := by
  unfold continuumLayerMass layerCutoff
  have h₁ : IntervalIntegrable (fun _ : ℝ => d - ε) volume 0 (layerHeight d) :=
    continuous_const.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun h : ℝ => 4 * h) volume 0 (layerHeight d) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [layerHeight, sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- The exact cost at the normalized weights proportional to the layer
cutoffs. This algebra does not supply any estimate of the empirical square. -/
theorem normalized_weighted_cost {I : Type*} (S : Finset I) (d : I → ℝ) (K Δ : ℝ)
    (hS : S.Nonempty) (hd : ∀ i ∈ S, 0 < d i) (hΔ : 0 < Δ) :
    (∑ i ∈ S, ((d i / (∑ j ∈ S, d j))^2 / Δ) * (K / d i)) =
      K / (Δ * (∑ i ∈ S, d i)) := by
  let m := ∑ i ∈ S, d i
  have hm : 0 < m := Finset.sum_pos hd hS
  change (∑ i ∈ S, ((d i / m)^2 / Δ) * (K / d i)) = K / (Δ * m)
  calc
    _ = ∑ i ∈ S, K / (Δ * m^2) * d i := by
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [(hd i hi).ne', hm.ne', hΔ.ne']
    _ = _ := by
      rw [← Finset.mul_sum]
      change K / (Δ * m^2) * m = K / (Δ * m)
      field_simp [hm.ne', hΔ.ne']

/-- At each fixed ε the finite layer masses tend to the real integral. -/
theorem finiteLayerMass_tendsto (d ε : ℝ) :
    Tendsto (finiteLayerMass d ε) atTop (𝓝 (continuumLayerMass d ε)) := by
  rw [continuumLayerMass_eq]
  have hlim := (tendsto_const_nhds (x := (3 / 25 : ℝ) * d ^ 2 - ε * d / 5)).sub
    (tendsto_const_div_atTop_nhds_zero_nat ((2 / 25 : ℝ) * d ^ 2))
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact (finiteLayerMass_eq d ε hk).symm

theorem continuumLayerMass_pos {d ε : ℝ} (hd : 0 < d) (hε : ε < d / 5) :
    0 < continuumLayerMass d ε := by
  rw [continuumLayerMass_eq]
  nlinarith only [mul_pos hd (show 0 < (3 / 25 : ℝ) * d - ε / 5 by linarith)]

/-- The two-orientation multiplier at ε=0. -/
theorem two_orientation_prefactor {d : ℝ} (hd : 0 < d) :
    2 * (buchstabEnvelopeConstant : ℝ) / continuumLayerMass d 0 = 142 / (15 * d^2) := by
  rw [continuumLayerMass_eq]
  norm_num [buchstabEnvelopeConstant]
  field_simp [hd.ne']
  ring

/-- Taking the reciprocal cost at fixed ε is legitimate by its positive limit. -/
theorem finiteLayerPrefactor_tendsto {d ε : ℝ} (hd : 0 < d) (hε : ε < d / 5) :
    Tendsto (fun k => 2 * (buchstabEnvelopeConstant : ℝ) / finiteLayerMass d ε k) atTop
      (𝓝 (2 * (buchstabEnvelopeConstant : ℝ) / continuumLayerMass d ε)) :=
  tendsto_const_nhds.div (finiteLayerMass_tendsto d ε) (continuumLayerMass_pos hd hε).ne'

/-- The continuum multiplier has the claimed ε-down-to-zero limit.
The stronger two-sided neighborhood limit also holds. -/
theorem continuumLayerPrefactor_tendsto {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε => 2 * (buchstabEnvelopeConstant : ℝ) / continuumLayerMass d ε)
      (𝓝 0) (𝓝 (142 / (15 * d^2))) := by
  rw [← two_orientation_prefactor hd]
  have he : continuumLayerMass d = (fun ε : ℝ => (3 / 25) * d ^ 2 - ε * d / 5) :=
    funext (continuumLayerMass_eq d)
  have hm : Continuous (continuumLayerMass d) := by
    rw [he]
    fun_prop
  exact tendsto_const_nhds.div hm.continuousAt (continuumLayerMass_pos hd (by linarith)).ne'

/-- On the retained region both ratios in the exact density are at least one. -/
theorem retained_ratio_domain {u v : ℝ} (h : Retained u v) :
    0 < 1 - 2 * u ∧ 0 < 1 - 3 * u + v ∧
      1 ≤ v / (1 - 2 * u) ∧ 1 ≤ u / (1 - 3 * u + v) := by
  have hd : 0 < 1 - 2 * u := by linarith [h.2.1, h.2.2.2.1]
  have hdd : 0 < 1 - 3 * u + v := by linarith [h.2.1]
  exact ⟨hd, hdd, (le_div_iff₀ hd).mpr (by linarith [h.1, h.2.1]),
    (le_div_iff₀ hdd).mpr (by linarith [h.2.2.1])⟩

/-- The reported logarithmic bracket is exactly the modeled real bracket
on its retained domain, rather than just another logarithm upper bound. -/
theorem outerDensity_eq_exact_log_bracket (K : ℝ → ℝ → ℝ) {u v : ℝ} (h : Retained u v) :
    outerDensity K logDensity u v =
      ((142 / 15) * |K u v| *
        (1 + max 0 (Real.log (v / (1 - 2 * u) - 1)) +
          max 0 (Real.log (u / (1 - 3 * u + v) - 1)))) / ((1 - 2 * u)^2 * u * v) := by
  obtain ⟨_, _, h₁, h₂⟩ := retained_ratio_domain h
  rw [outerDensity, logDensity_eq_positive_part h₁, logDensity_eq_positive_part h₂]

/-- The contribution per orientation before multiplying by two. This
assumes the three allowed mark types in the density computation. -/
noncomputable def oneOrientationDensity (K : ℝ → ℝ → ℝ) (bump : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ((buchstabEnvelopeConstant : ℝ) / continuumLayerMass (1 - 2 * u) 0) *
    (|K u v| * (1 + bump (v / (1 - 2 * u)) + bump (u / (1 - 3 * u + v))) / (u * v))

/-- This is exactly the real two-orientation expression used in the quadrature. -/
theorem two_orientation_density_eq_outerDensity (K : ℝ → ℝ → ℝ) (bump : ℝ → ℝ)
    {u v : ℝ} (h : Retained u v) :
    2 * oneOrientationDensity K bump u v = outerDensity K bump u v := by
  obtain ⟨hd, _, _, _⟩ := retained_ratio_domain h
  have hp : 2 * ((buchstabEnvelopeConstant : ℝ) / continuumLayerMass (1 - 2 * u) 0) =
      142 / (15 * (1 - 2 * u)^2) := by
    rw [← mul_div_assoc]
    exact two_orientation_prefactor hd
  have hu : u ≠ 0 := by linarith [h.1]
  have hv : v ≠ 0 := by linarith [h.1, h.2.1]
  unfold oneOrientationDensity outerDensity
  rw [← mul_assoc, hp]
  field_simp [hd.ne', hu, hv]

/-- Both coordinate orientations of the retained region. -/
def unorderedRetainedSet : Set (ℝ × ℝ) := retainedSet ∪ Prod.swap ⁻¹' retainedSet

/-- The two orientations overlap only on the planar null diagonal. -/
theorem retained_orientations_aedisjoint :
    AEDisjoint volume retainedSet (Prod.swap ⁻¹' retainedSet) := by
  refine measure_mono_null ?_ diagonal_null
  intro p hp
  have h₁ : Retained p.1 p.2 := hp.1
  have h₂ : Retained p.2 p.1 := hp.2
  exact le_antisymm h₁.2.1 h₂.2.1

/-- Symmetrizing one orientation and integrating over the two regions
gives the ordered integral with exactly the quadrature's coefficient. -/
theorem lintegral_two_orientations (K : ℝ → ℝ → ℝ) (bump : ℝ → ℝ) :
    (∫⁻ p in unorderedRetainedSet,
      ENNReal.ofReal (oneOrientationDensity K bump (min p.1 p.2) (max p.1 p.2)) ∂volume) =
    (∫⁻ p in retainedSet, ENNReal.ofReal (outerDensity K bump p.1 p.2) ∂volume) := by
  let f (p : ℝ × ℝ) :=
    ENNReal.ofReal (oneOrientationDensity K bump (min p.1 p.2) (max p.1 p.2))
  have hₛ : MeasurePreserving (@Prod.swap ℝ ℝ) (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  have hf (p : ℝ × ℝ) : f p.swap = f p := by
    dsimp only [f, Prod.swap]
    rw [min_comm p.2 p.1, max_comm p.2 p.1]
  have hI : (∫⁻ p in Prod.swap ⁻¹' retainedSet, f p ∂volume) =
      ∫⁻ p in retainedSet, f p ∂volume := by
    simpa only [hf] using
      hₛ.setLIntegral_comp_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f retainedSet
  have hm : MeasurableSet (Prod.swap ⁻¹' retainedSet) :=
    measurable_swap measurableSet_retainedSet
  change (∫⁻ p in unorderedRetainedSet, f p ∂volume) = _
  rw [unorderedRetainedSet, Measure.restrict_union₀ retained_orientations_aedisjoint hm.nullMeasurableSet,
    lintegral_add_measure, hI, ← two_mul, ← lintegral_const_mul' 2 f (by simp)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_retainedSet] with p hp
  have h : Retained p.1 p.2 := hp
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  dsimp only [f]
  rw [min_eq_left h.2.1, max_eq_right h.2.1, htwo,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), two_orientation_density_eq_outerDensity K bump h]

/-- The single-layer identity uses `d = 1-2u` and not the distinct cutoff
`d' = 1-3u+v` occurring in the logarithmic bracket. -/
theorem diagonal_layer_cutoff_identity (u ε h : ℝ) :
    layerCutoff (1 - 2 * u) ε h + 2 * (u + 2 * h) = 1 - ε := by
  unfold layerCutoff
  ring

/-- Substituting the log-bracket cutoff instead would shift the diagonal
margin itself by v-u, except on the diagonal. -/
theorem alternate_layer_cutoff_identity (u v ε h : ℝ) :
    layerCutoff (1 - 3 * u + v) ε h + 2 * (u + 2 * h) = 1 - ε + (v - u) := by
  unfold layerCutoff
  ring

/-- The cutoff in a product of two truncation indicators is the maximum,
not the cutoff corresponding to the larger height. -/
theorem cross_cutoff_indicator (m u ε h j : ℝ) :
    (max (layerCutoff (1 - 2 * u) ε h) (layerCutoff (1 - 2 * u) ε j) ≤ m) ↔
      layerCutoff (1 - 2 * u) ε h ≤ m ∧ layerCutoff (1 - 2 * u) ε j ≤ m :=
  max_le_iff

/-- With the stated ordered-union cutoffs, a cross term uses the earlier
cutoff and therefore loses exactly twice the separation in heights. -/
theorem cross_cutoff_margin (u ε h j : ℝ) (hhj : h ≤ j) :
    max (layerCutoff (1 - 2 * u) ε h) (layerCutoff (1 - 2 * u) ε j) +
      2 * (u + h + j) = 1 - ε + 2 * (j - h) := by
  rw [max_eq_left (by unfold layerCutoff; linarith)]
  unfold layerCutoff
  ring

/-- A retained two-layer example where the earlier cutoff fails even the
unmargined cross-term deletion inequality at the stated union bound. -/
theorem cross_cutoff_counterexample :
    Retained (2 / 5) (41 / 100) ∧
      (19 / 1000 : ℝ) < 1 / 50 ∧ (39 / 1000 : ℝ) < 1 / 25 ∧
      (1 : ℝ) < max (layerCutoff (1 - 2 * (2 / 5)) (1 / 100) (1 / 50))
        (layerCutoff (1 - 2 * (2 / 5)) (1 / 100) (1 / 25)) +
        2 * ((2 / 5) + (19 / 1000) + (39 / 1000)) := by
  norm_num [Retained, layerCutoff, max_def]

/-- If the sufficient deletion test must hold for every pair at that
union bound, pairing with the highest layer forces the old upper
cutoff; the diagonal condition alone is strictly weaker. -/
theorem cross_cutoff_le_conservative {I : Type*} (u ε H : ℝ)
    (height cutoff : I → ℝ) (last : I) (hlast : height last = H)
    (hpair : ∀ i j,
      max (cutoff i) (cutoff j) + 2 * (u + height i + height j) ≤ 1 - ε) (i : I) :
    cutoff i ≤ (1 - 2 * u) - ε - 2 * H - 2 * height i := by
  linarith only [hpair i last, le_max_left (cutoff i) (cutoff last), hlast]

/-- The old cutoff is sufficient at the stated union bound for all pairs. -/
theorem conservative_cross_cutoff_margin (u ε H h j : ℝ) (hh : h ≤ H) (hj : j ≤ H) :
    max ((1 - 2 * u) - ε - 2 * H - 2 * h) ((1 - 2 * u) - ε - 2 * H - 2 * j) +
      2 * (u + h + j) ≤ 1 - ε := by
  by_cases hle : h ≤ j
  · rw [max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right (by linarith [le_of_not_ge hle])]
    linarith

/-- The retained geometry alone does not make one of the two log
contributions zero: the mixed mark type needs its own analytic argument. -/
theorem two_positive_bumps_example :
    Retained (41 / 100) (42 / 100) ∧
      (2 : ℝ) * (1 - 2 * (41 / 100)) < 42 / 100 ∧
      (2 : ℝ) * (1 - 3 * (41 / 100) + 42 / 100) < 41 / 100 := by
  norm_num [Retained]

end OddTwin.Certs.Quadrature.OrderedUnion
