module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measure-theoretic soundness of outer rectangle sums

A finite measurable cover need not be disjoint. At almost every retained
point, one covering piece supplies an upper bound; the sum of the
nonnegative constant indicators of all pieces dominates that bound.
Integrating the indicators gives the appropriate outer sum. No
measurability assumption on the integrand is needed for this inequality
between lower Lebesgue integrals.
-/

@[expose] public section

namespace OddTwin.Certs.Quadrature

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- An almost-everywhere choice of one measurable piece containing the point
and providing a valid upper bound is sufficient. Other overlapping pieces
need not bound the integrand at that point. -/
theorem lintegral_le_finite_cover_witness_restrict_sum {A I : Type*} [MeasurableSpace A]
    (μ : Measure A) (retained : Set A) (ids : Finset I)
    (piece : I → Set A) (upper : I → ℝ≥0∞) (f : A → ℝ≥0∞)
    (hMeas : ∀ i ∈ ids, MeasurableSet (piece i))
    (hWitness : ∀ᵐ x ∂μ.restrict retained, ∃ i ∈ ids, x ∈ piece i ∧ f x ≤ upper i) :
    (∫⁻ x in retained, f x ∂μ) ≤
      ∑ i ∈ ids, (μ.restrict retained) (piece i) * upper i := by
  classical
  let g : I → A → ℝ≥0∞ := fun i => (piece i).indicator (fun _ => upper i)
  have hg : ∀ i ∈ ids, Measurable (g i) := fun i hi =>
    measurable_const.indicator (hMeas i hi)
  have hDom : ∀ᵐ x ∂μ.restrict retained, f x ≤ ∑ i ∈ ids, g i x := by
    filter_upwards [hWitness] with x hx
    obtain ⟨i, hi, hxi, hUpper⟩ := hx
    have hgi : g i x = upper i := indicator_of_mem hxi _
    calc
      f x ≤ upper i := hUpper
      _ = g i x := hgi.symm
      _ ≤ ∑ j ∈ ids, g j x := Finset.single_le_sum (f := fun j => g j x) (fun _ _ => zero_le) hi
  calc
    (∫⁻ x in retained, f x ∂μ) ≤ ∫⁻ x in retained, ∑ i ∈ ids, g i x ∂μ :=
      lintegral_mono_ae hDom
    _ = ∑ i ∈ ids, ∫⁻ x in retained, g i x ∂μ :=
      lintegral_finsetSum ids hg
    _ = ∑ i ∈ ids, (μ.restrict retained) (piece i) * upper i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      exact (lintegral_indicator_const (hMeas i hi) (upper i)).trans (mul_comm _ _)

/-- A finite measurable cover with an almost-everywhere upper bound on each
piece gives the sum of the corresponding upper bounds times the piece
measures restricted to the retained set. Overlaps are allowed. -/
theorem lintegral_le_finite_cover_restrict_sum {A I : Type*} [MeasurableSpace A]
    (μ : Measure A) (retained : Set A) (ids : Finset I)
    (piece : I → Set A) (upper : I → ℝ≥0∞) (f : A → ℝ≥0∞)
    (hMeas : ∀ i ∈ ids, MeasurableSet (piece i))
    (hCover : ∀ᵐ x ∂μ.restrict retained, ∃ i ∈ ids, x ∈ piece i)
    (hBound : ∀ i ∈ ids, ∀ᵐ x ∂μ.restrict retained, x ∈ piece i → f x ≤ upper i) :
    (∫⁻ x in retained, f x ∂μ) ≤
      ∑ i ∈ ids, (μ.restrict retained) (piece i) * upper i := by
  apply lintegral_le_finite_cover_witness_restrict_sum μ retained ids piece upper f hMeas
  have hAll : ∀ᵐ x ∂μ.restrict retained, ∀ i ∈ ids, x ∈ piece i → f x ≤ upper i :=
    ids.eventually_all.mpr hBound
  filter_upwards [hCover, hAll] with x hx hxBound
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, hi, hxi, hxBound i hi hxi⟩

/-- The outer sum with whole-piece measures, under the weaker hypothesis
that a chosen covering piece bounds the value at almost every point. -/
theorem lintegral_le_finite_cover_witness_sum {A I : Type*} [MeasurableSpace A]
    (μ : Measure A) (retained : Set A) (ids : Finset I)
    (piece : I → Set A) (upper : I → ℝ≥0∞) (f : A → ℝ≥0∞)
    (hMeas : ∀ i ∈ ids, MeasurableSet (piece i))
    (hWitness : ∀ᵐ x ∂μ.restrict retained, ∃ i ∈ ids, x ∈ piece i ∧ f x ≤ upper i) :
    (∫⁻ x in retained, f x ∂μ) ≤ ∑ i ∈ ids, μ (piece i) * upper i := by
  refine (lintegral_le_finite_cover_witness_restrict_sum μ retained ids piece upper f
    hMeas hWitness).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_left (Measure.restrict_le_self (μ := μ) (s := retained) (piece i)) (upper i)

/-- An outer sum uses whole-piece measures, which can only increase the
restricted-measure majorant. -/
theorem lintegral_le_finite_cover_sum {A I : Type*} [MeasurableSpace A]
    (μ : Measure A) (retained : Set A) (ids : Finset I)
    (piece : I → Set A) (upper : I → ℝ≥0∞) (f : A → ℝ≥0∞)
    (hMeas : ∀ i ∈ ids, MeasurableSet (piece i))
    (hCover : ∀ᵐ x ∂μ.restrict retained, ∃ i ∈ ids, x ∈ piece i)
    (hBound : ∀ i ∈ ids, ∀ᵐ x ∂μ.restrict retained, x ∈ piece i → f x ≤ upper i) :
    (∫⁻ x in retained, f x ∂μ) ≤ ∑ i ∈ ids, μ (piece i) * upper i := by
  refine (lintegral_le_finite_cover_restrict_sum μ retained ids piece upper f
    hMeas hCover hBound).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_left (Measure.restrict_le_self (μ := μ) (s := retained) (piece i)) (upper i)

/-- A Fintype-indexed version of the outer sum, using ambient almost-everywhere
coverage and almost-everywhere bounds conditional on being in the region. -/
theorem lintegral_le_cover_sum {A I : Type*} [MeasurableSpace A] [Fintype I]
    (μ : Measure A) (retained : Set A) (piece : I → Set A)
    (upper : I → ℝ≥0∞) (f : A → ℝ≥0∞)
    (hRetained : MeasurableSet retained) (hMeas : ∀ i, MeasurableSet (piece i))
    (hCover : ∀ᵐ x ∂μ, x ∈ retained → ∃ i, x ∈ piece i)
    (hBound : ∀ i, ∀ᵐ x ∂μ, x ∈ retained → x ∈ piece i → f x ≤ upper i) :
    (∫⁻ x in retained, f x ∂μ) ≤ ∑ i, μ (piece i) * upper i := by
  apply lintegral_le_finite_cover_sum μ retained Finset.univ piece upper f
  · exact fun i _ => hMeas i
  · apply (ae_restrict_iff' hRetained).mpr
    filter_upwards [hCover] with x hx
    intro hxr
    obtain ⟨i, hi⟩ := hx hxr
    exact ⟨i, Finset.mem_univ _, hi⟩
  · exact fun i _ => (ae_restrict_iff' hRetained).mpr (hBound i)

/-- The closed real rectangle with horizontal edges (x,X) and vertical
edges (y,Y). Zero-width and reversed intervals are allowed. -/
def closedRectangle (x X y Y : ℝ) : Set (ℝ × ℝ) :=
  Icc x X ×ˢ Icc y Y

/-- Every closed rectangle used in the grid is measurable. -/
theorem measurableSet_closedRectangle (x X y Y : ℝ) :
    MeasurableSet (closedRectangle x X y Y) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The planar Lebesgue measure of a closed rectangle is the product of the
two nonnegative widths, with reversed intervals having zero width. -/
theorem volume_closedRectangle (x X y Y : ℝ) :
    volume (closedRectangle x X y Y) =
      ENNReal.ofReal (X - x) * ENNReal.ofReal (Y - y) := by
  change (volume : Measure ℝ).prod (volume : Measure ℝ) (Icc x X ×ˢ Icc y Y) = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

/-- With nonnegative horizontal width the exact real product can be taken
before coercing it to an extended nonnegative real. -/
theorem volume_closedRectangle_of_le {x X y Y : ℝ} (hx : x ≤ X) :
    volume (closedRectangle x X y Y) = ENNReal.ofReal ((X - x) * (Y - y)) := by
  rw [volume_closedRectangle, ENNReal.ofReal_mul (sub_nonneg.mpr hx)]

/-- An almost-everywhere finite rectangle cover of a measurable retained
region gives a Lebesgue integral upper bound by area times the supplied
per-cell upper values. Rectangles may overlap, and they may extend outside
the region. The bounds on (f) are needed only on the retained region. -/
theorem lintegral_le_finite_rectangular_sum {I : Type*} (ids : Finset I)
    (retained : Set (ℝ × ℝ)) (hRetained : MeasurableSet retained)
    (x X y Y : I → ℝ) (upper : I → ℝ≥0∞) (f : ℝ × ℝ → ℝ≥0∞)
    (hCover : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ retained →
      ∃ i ∈ ids, p ∈ closedRectangle (x i) (X i) (y i) (Y i))
    (hBound : ∀ i ∈ ids, ∀ p ∈ retained,
      p ∈ closedRectangle (x i) (X i) (y i) (Y i) → f p ≤ upper i) :
    (∫⁻ p in retained, f p ∂volume) ≤
      ∑ i ∈ ids, (ENNReal.ofReal (X i - x i) * ENNReal.ofReal (Y i - y i)) * upper i := by
  have hb (i : I) (hi : i ∈ ids) : ∀ᵐ p : ℝ × ℝ ∂volume.restrict retained,
      p ∈ closedRectangle (x i) (X i) (y i) (Y i) → f p ≤ upper i :=
    (ae_restrict_mem hRetained).mono (fun p hp => hBound i hi p hp)
  simpa only [volume_closedRectangle] using
    lintegral_le_finite_cover_sum volume retained ids
      (fun i => closedRectangle (x i) (X i) (y i) (Y i)) upper f
      (fun i _ => measurableSet_closedRectangle (x i) (X i) (y i) (Y i))
      ((ae_restrict_iff' hRetained).mpr hCover) hb

/-- The rectangle majorant with an almost-everywhere choice of a single
cell that both contains the point and bounds the integrand there. This
form permits overlapping outward-rounded strips with different exact
affine pieces and does not require an upper bound from the wrong piece. -/
theorem lintegral_le_finite_rectangular_witness_sum {I : Type*} (ids : Finset I)
    (retained : Set (ℝ × ℝ)) (hRetained : MeasurableSet retained)
    (x X y Y : I → ℝ) (upper : I → ℝ≥0∞) (f : ℝ × ℝ → ℝ≥0∞)
    (hWitness : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ retained →
      ∃ i ∈ ids, p ∈ closedRectangle (x i) (X i) (y i) (Y i) ∧ f p ≤ upper i) :
    (∫⁻ p in retained, f p ∂volume) ≤
      ∑ i ∈ ids, (ENNReal.ofReal (X i - x i) * ENNReal.ofReal (Y i - y i)) * upper i := by
  simpa only [volume_closedRectangle] using
    lintegral_le_finite_cover_witness_sum volume retained ids
      (fun i => closedRectangle (x i) (X i) (y i) (Y i)) upper f
      (fun i _ => measurableSet_closedRectangle (x i) (X i) (y i) (Y i))
      ((ae_restrict_iff' hRetained).mpr hWitness)

/-- The same outer-rectangle inequality with a type containing precisely the
finite family of cells being summed. -/
theorem lintegral_le_rectangular_sum {I : Type*} [Fintype I]
    (retained : Set (ℝ × ℝ)) (hRetained : MeasurableSet retained)
    (x X y Y : I → ℝ) (upper : I → ℝ≥0∞) (f : ℝ × ℝ → ℝ≥0∞)
    (hCover : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ retained →
      ∃ i, p ∈ closedRectangle (x i) (X i) (y i) (Y i))
    (hBound : ∀ i p, p ∈ retained →
      p ∈ closedRectangle (x i) (X i) (y i) (Y i) → f p ≤ upper i) :
    (∫⁻ p in retained, f p ∂volume) ≤
      ∑ i, (ENNReal.ofReal (X i - x i) * ENNReal.ofReal (Y i - y i)) * upper i := by
  apply lintegral_le_finite_rectangular_sum Finset.univ retained hRetained x X y Y upper f
  · filter_upwards [hCover] with p hp
    intro hpr
    obtain ⟨i, hi⟩ := hp hpr
    exact ⟨i, Finset.mem_univ _, hi⟩
  · exact fun i _ => hBound i

end OddTwin.Certs.Quadrature
