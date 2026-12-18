module

public import OddTwin.Core.CartierBalancedLogShort
public import OddTwin.Core.CartierUnweightedFiberCount
import Mathlib.Tactic

/-!
# Actual short anchor masks under a Frobenius-coordinate projection

Component residues modulo M and sufficiently many terminal component
coefficients determine the actual product anchors modulo M^p and at
the top of the monic box. The projection L1 error cannot increase
when the actual fixed anchor indicator is inserted. The logarithmic
class may be any fixed ambient coordinate family; the weighted
projection saving and the subsequent Cartier-test estimates are
separate arithmetic inputs.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierExactSourceSlice (mem_box_mul_iff)
open OddTwin.CartierBalancedLogShort (mem_V_mono)

noncomputable section

namespace OddTwin.CartierCoordinateShortWeight

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι]
variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p]

/-- Polynomial represented by actual Frobenius component polynomials. -/
def fromCoordinates (U z : ι → F[X]) : F[X] := ∑ i, U i*(z i)^p

/-- A coordinate test refines genuine polynomial short anchors.
For each component only the declared low residue and uniformly
truncated high positions are required. -/
theorem coordinate_difference_short {U y z : ι → F[X]} {M : F[X]} {m : ℕ}
    (cap : ι → ℕ) (hmod : ∀ i, M ∣ y i-z i) (htop : ∀ i, y i-z i ∈ V F (cap i))
    (hfit : ∀ i, cap i=0 ∨ (U i).natDegree+p*(cap i-1) < m) :
    M^p ∣ fromCoordinates (p := p) U y-fromCoordinates (p := p) U z ∧
      fromCoordinates (p := p) U y-fromCoordinates (p := p) U z ∈ V F m := by
  have hdiff : fromCoordinates (p := p) U y-fromCoordinates (p := p) U z =
      ∑ i, U i*(y i-z i)^p := by
    simp only [fromCoordinates,sub_pow_char, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  constructor
  · apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hmod i) p) _
  · refine (V F m).sum_mem fun i _ => ?_
    have hzero : cap i=0 → y i-z i=0 := fun hi =>
      (mem_V_zero_iff F).mp (hi ▸ htop i)
    by_cases h0 : y i-z i=0
    · rw [h0,zero_pow (Fact.out : Nat.Prime p).ne_zero,mul_zero]
      exact (V F m).zero_mem
    · have hl := (hfit i).resolve_left (fun h => h0 (hzero h))
      have hd := (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp (htop i))
      have hm := natDegree_mul_le_of_le (p := U i) le_rfl
        (natDegree_pow_le_of_le p (Nat.le_sub_one_of_lt hd))
      exact Polynomial.mem_degreeLT.mpr ((degree_le_of_natDegree_le hm).trans_lt (Nat.cast_lt.mpr hl))

/-- Literal short test for the monic product with the fixed X
and prescribed target K0. -/
def actualShortAnchor {l h : ℕ} (X : M F l) (K₀ : M F (l+h)) (I : F[X]) (m : ℕ) (Y : F[X]) : Prop :=
  I ∣ X.val*Y-K₀.val ∧ X.val*Y-K₀.val ∈ V F (l+m)

omit [Fact p.Prime] [CharP F p] [Fintype ι] in
/-- Equality of the two short polynomial data implies equality of
the actual anchor indicator for any fixed first factor. -/
theorem actualShortAnchor_congr {l h m : ℕ} (X : M F l) (K₀ : M F (l+h)) {I Y Z : F[X]}
    (hmod : I ∣ Y-Z) (htop : Y-Z ∈ V F m) :
    actualShortAnchor X K₀ I m Y ↔ actualShortAnchor X K₀ I m Z := by
  have hdiff : X.val*(Y-Z) ∈ V F (l+m) := by
    have hh := (mem_box_mul_iff X.property.1.ne_zero m).mpr htop
    rwa [X.property.2] at hh
  have hI : I ∣ X.val*(Y-Z) := dvd_mul_of_dvd_right hmod _
  have he : X.val*(Y-Z) = (X.val*Y-K₀.val)-(X.val*Z-K₀.val) := by ring
  rw [he] at hdiff hI
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by simpa only [sub_sub_cancel] using dvd_sub h₁ hI, by
      simpa only [sub_sub_cancel] using (V F (l+m)).sub_mem h₂ hdiff⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by simpa only [sub_add_cancel] using dvd_add hI h₁, by
      simpa only [sub_add_cancel] using (V F (l+m)).add_mem hdiff h₂⟩

/-- For the actual polynomial reconstructed from the dual-basis
coordinates, the actual short anchor is constant on refined
coordinate fibres. -/
theorem actualShortAnchor_of_same_coordinate_data {l h m : ℕ}
    (X : M F l) (K₀ : M F (l+h)) {U y z : ι → F[X]} {M : F[X]}
    (cap : ι → ℕ) (hmod : ∀ i, M ∣ y i-z i) (htop : ∀ i, y i-z i ∈ V F (cap i))
    (hfit : ∀ i, cap i=0 ∨ (U i).natDegree+p*(cap i-1) < m) :
    actualShortAnchor X K₀ (M^p) m (fromCoordinates (p := p) U y) ↔
      actualShortAnchor X K₀ (M^p) m (fromCoordinates (p := p) U z) := by
  have h := coordinate_difference_short (U := U) cap hmod htop hfit
  exact actualShortAnchor_congr X K₀ h.1 h.2

/-- Inserting the actual short anchor in a weight contracts the
unnormalized projection L1 error on any refining finite coordinate
partition. The weight may be w_h(Y) times the true unit indicator
minus one. Nothing in this theorem masks the Cartier or dot
product test, and no projection bound is assumed or inferred. -/
theorem anchored_projection_L1_le {α κ : Type*} [DecidableEq κ] {l h m : ℕ}
    (X : M F l) (K₀ : M F (l+h)) {U : ι → F[X]} {M : F[X]}
    (cap : ι → ℕ) (S : Finset α) (π : α → κ) (coord : α → ι → F[X]) (W : α → ℝ)
    (hfit : ∀ i, cap i=0 ∨ (U i).natDegree+p*(cap i-1) < m)
    (href : ∀ a ∈ S, ∀ b ∈ S, π a=π b →
      (∀ i, M ∣ coord a i-coord b i) ∧
      (∀ i, coord a i-coord b i ∈ V F (cap i))) :
    (∑ k ∈ S.image π,
      |∑ a ∈ ((S.filter (fun a => π a=k)).filter (fun a => actualShortAnchor X K₀ (M^p) m
        (fromCoordinates (p := p) U (coord a)))), W a|) ≤
    ∑ k ∈ S.image π, |∑ a ∈ S.filter (fun a => π a=k), W a| := by
  refine Finset.sum_le_sum fun k _ => ?_
  let T := S.filter (fun a => π a=k)
  let P (a : α) := actualShortAnchor X K₀ (M^p) m (fromCoordinates (p := p) U (coord a))
  by_cases hex : ∃ a ∈ T, P a
  · obtain ⟨a,ha,hPa⟩ := hex
    have hT : T.filter P=T := Finset.filter_eq_self.mpr (by
      intro b hb
      have haS := Finset.mem_filter.mp ha
      have hbS := Finset.mem_filter.mp hb
      have hr := href a haS.1 b hbS.1 (haS.2.trans hbS.2.symm)
      exact (actualShortAnchor_of_same_coordinate_data X K₀ cap hr.1 hr.2 hfit).mp hPa)
    change |∑ a ∈ T.filter P, W a| ≤ |∑ a ∈ T, W a|
    rw [hT]
  · have hT : T.filter P=∅ := Finset.filter_eq_empty_iff.mpr (by
      intro b hb hPb
      exact hex ⟨b,hb,hPb⟩)
    change |∑ a ∈ T.filter P, W a| ≤ |∑ a ∈ T, W a|
    rw [hT,Finset.sum_empty,abs_zero]
    exact abs_nonneg _

end OddTwin.CartierCoordinateShortWeight
