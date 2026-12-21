import ChenPosV2.PatternUnion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Chen §19.2 Majorant Square `W(Y)` (Author: nap)
- `W_nonneg`: `W(Y) ≥ 0`
- `W_expand`: exact expansion `W(Y) = ∑_{U ⊆ Y} wCoeff(U)`
- `W_supp_le`: `wCoeff(U) = 0` whenever `m(U) > 2 H + l` (`0 ≤ l < H`)
- `W_coeff_eq_mu_c_sub`: `wCoeff(U) = μ(U) (c - m(U))` whenever `m(U) ≤ l`
-/

open scoped BigOperators
open Finset

namespace ChenPos

variable {ι : Type*} [DecidableEq ι]

/-- Piecewise-linear cutoff `g(t)` equal to `1` on `(-∞, l]`, `0` on `[H, ∞)`. -/
def gRamp (l H t : ℚ) : ℚ :=
  if t ≤ l then 1 else if H ≤ t then 0 else (H - t) / (H - l)

/-- Auxiliary signed sum `A(Y) = ∑_{U ⊆ Y} μ(U) g(m(U))`. -/
def Afun (l H : ℚ) (Y : Finset ι) (w : ι → ℚ) : ℚ :=
  ∑ U ∈ Y.powerset, muFin U * gRamp l H (mass w U)

/-- Chen §19.2 nonnegative majorant square `W(Y)`. -/
def Wfun (c l H : ℚ) (Y : Finset ι) (w : ι → ℚ) : ℚ :=
  c * (Afun l H Y w) ^ 2 + ∑ x ∈ Y with w x ≤ l, w x * (Afun l H (Y.erase x) w) ^ 2

theorem W_nonneg {c l H : ℚ} {Y : Finset ι} {w : ι → ℚ}
    (hc : 0 ≤ c) (hw : ∀ i ∈ Y, 0 ≤ w i) : 0 ≤ Wfun c l H Y w :=
  add_nonneg (mul_nonneg hc (sq_nonneg _))
    (sum_nonneg fun x hx => mul_nonneg (hw x (mem_filter.mp hx).1) (sq_nonneg _))

/-- Coefficient of subset `U` in `A(Z)^2`. -/
def AsqCoeff (l H : ℚ) (Z : Finset ι) (w : ι → ℚ) (U : Finset ι) : ℚ :=
  ∑ p ∈ Z.powerset ×ˢ Z.powerset with p.1 ∪ p.2 = U,
    (muFin p.1 * gRamp l H (mass w p.1)) * (muFin p.2 * gRamp l H (mass w p.2))

/-- Coefficient of subset `U` in `W(Y)`. -/
def wCoeff (c l H : ℚ) (Y : Finset ι) (w : ι → ℚ) (U : Finset ι) : ℚ :=
  c * AsqCoeff l H Y w U +
    ∑ x ∈ U with w x ≤ l, w x * AsqCoeff l H (Y.erase x) w (U.erase x)

lemma Afun_sq_expand (l H : ℚ) (Z : Finset ι) (w : ι → ℚ) :
    (Afun l H Z w) ^ 2 = ∑ U ∈ Z.powerset, AsqCoeff l H Z w U := by
  rw [sq, Afun, sum_mul_sum, ← sum_product']; unfold AsqCoeff
  exact (sum_fiberwise_of_maps_to (g := fun p : Finset ι × Finset ι => p.1 ∪ p.2)
    (fun p hp => mem_powerset.mpr (union_subset (mem_powerset.mp (mem_product.mp hp).1)
      (mem_powerset.mp (mem_product.mp hp).2)))
    (fun p => (muFin p.1 * gRamp l H (mass w p.1)) * (muFin p.2 * gRamp l H (mass w p.2)))).symm

theorem W_expand (c l H : ℚ) (Y : Finset ι) (w : ι → ℚ) :
    Wfun c l H Y w = ∑ U ∈ Y.powerset, wCoeff c l H Y w U := by
  unfold Wfun wCoeff
  rw [Afun_sq_expand, mul_sum, sum_add_distrib]; congr 1
  simp only [Afun_sq_expand, mul_sum]
  trans ∑ x ∈ Y with w x ≤ l, ∑ U ∈ Y.powerset with x ∈ U,
      w x * AsqCoeff l H (Y.erase x) w (U.erase x)
  · refine sum_congr rfl fun x hx => sum_bij (fun V _ => insert x V) ?_ ?_ ?_ ?_
    · intro V hV; exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_filter.mp hx).1
        ((mem_powerset.mp hV).trans (erase_subset x Y))), mem_insert_self x V⟩
    · intro V₁ h₁ V₂ h₂ heq
      have h := congrArg (fun S => S.erase x) heq
      rwa [erase_insert (fun hm => notMem_erase x Y (mem_powerset.mp h₁ hm)),
           erase_insert (fun hm => notMem_erase x Y (mem_powerset.mp h₂ hm))] at h
    · intro U hU; exact ⟨U.erase x, mem_powerset.mpr (erase_subset_erase x
        (mem_powerset.mp (mem_filter.mp hU).1)), insert_erase (mem_filter.mp hU).2⟩
    · intro V hV; rw [erase_insert (fun hm => notMem_erase x Y (mem_powerset.mp hV hm))]
  · calc ∑ x ∈ Y with w x ≤ l, ∑ U ∈ Y.powerset with x ∈ U,
            w x * AsqCoeff l H (Y.erase x) w (U.erase x)
        = ∑ x ∈ Y, ∑ U ∈ Y.powerset,
            (if w x ≤ l ∧ x ∈ U then w x * AsqCoeff l H (Y.erase x) w (U.erase x) else 0) := by
          rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
          by_cases hx : w x ≤ l
          · rw [ite_eq_left hx, sum_filter]
            refine sum_congr rfl fun U _ => ?_
            by_cases hu : x ∈ U <;> simp [hx, hu]
          · rw [ite_eq_right hx]
            symm; refine sum_eq_zero fun U _ => by simp [hx]
      _ = ∑ U ∈ Y.powerset, ∑ x ∈ Y,
            (if w x ≤ l ∧ x ∈ U then w x * AsqCoeff l H (Y.erase x) w (U.erase x) else 0) :=
          Finset.sum_comm
      _ = ∑ U ∈ Y.powerset, ∑ x ∈ U with w x ≤ l,
            w x * AsqCoeff l H (Y.erase x) w (U.erase x) := by
          refine sum_congr rfl fun U hU => ?_
          rw [sum_filter]
          calc ∑ x ∈ Y, (if w x ≤ l ∧ x ∈ U then w x * AsqCoeff l H (Y.erase x) w (U.erase x) else 0)
              = ∑ x ∈ Y with x ∈ U, (if w x ≤ l then w x * AsqCoeff l H (Y.erase x) w (U.erase x) else 0) := by
                rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
                by_cases h1 : x ∈ U <;> by_cases h2 : w x ≤ l <;> simp [h1, h2]
            _ = ∑ x ∈ U, (if w x ≤ l then w x * AsqCoeff l H (Y.erase x) w (U.erase x) else 0) := by
                rw [filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hU)]

private lemma AsqCoeff_zero_of_ge {l H : ℚ} {Z U : Finset ι} {w : ι → ℚ}
    (hlH : l < H) (hw : ∀ i ∈ U, 0 ≤ w i) (hge : 2 * H ≤ mass w U) :
    AsqCoeff l H Z w U = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have hu : p.1 ∪ p.2 = U := (mem_filter.mp hp).2
  have hle : mass w U ≤ mass w p.1 + mass w p.2 := by
    unfold mass; rw [← hu]
    have hi : 0 ≤ ∑ i ∈ p.1 ∩ p.2, w i := sum_nonneg fun i hi =>
      hw i (hu ▸ mem_union_left _ (mem_inter.mp hi).1)
    linarith [sum_union_inter (s₁ := p.1) (s₂ := p.2) (f := w)]
  by_cases h1 : H ≤ mass w p.1
  · simp [gRamp, show ¬(mass w p.1 ≤ l) by linarith, h1]
  · simp [gRamp, show ¬(mass w p.2 ≤ l) by linarith, show H ≤ mass w p.2 by linarith]

theorem W_supp_le {c l H : ℚ} {Y U : Finset ι} {w : ι → ℚ}
    (hl0 : 0 ≤ l) (hlH : l < H) (hUY : U ⊆ Y) (hw : ∀ i ∈ Y, 0 ≤ w i)
    (hgt : 2 * H + l < mass w U) : wCoeff c l H Y w U = 0 := by
  unfold wCoeff
  rw [AsqCoeff_zero_of_ge hlH (fun i hi => hw i (hUY hi)) (by linarith), mul_zero, zero_add]
  refine sum_eq_zero fun x hx => ?_
  have ⟨hxU, hwx⟩ := mem_filter.mp hx
  have hme : mass w (U.erase x) = mass w U - w x := by
    unfold mass; linarith [add_sum_erase U w hxU]
  rw [AsqCoeff_zero_of_ge hlH (fun i hi => hw i (hUY (mem_of_mem_erase hi))) (by linarith),
    mul_zero]

private lemma AsqCoeff_eq_muFin_of_le {l H : ℚ} {Z U : Finset ι} {w : ι → ℚ}
    (hUZ : U ⊆ Z) (hw : ∀ i ∈ U, 0 ≤ w i) (hle : mass w U ≤ l) :
    AsqCoeff l H Z w U = muFin U := by
  have hfilt : (Z.powerset ×ˢ Z.powerset).filter (fun p => p.1 ∪ p.2 = U) =
      (U.powerset ×ˢ U.powerset).filter (fun p => p.1 ∪ p.2 = U) := by
    ext p; simp only [mem_filter, mem_product, mem_powerset]
    exact ⟨fun ⟨_, hu⟩ => ⟨⟨hu ▸ subset_union_left, hu ▸ subset_union_right⟩, hu⟩,
           fun ⟨⟨h1, h2⟩, hu⟩ => ⟨⟨h1.trans hUZ, h2.trans hUZ⟩, hu⟩⟩
  unfold AsqCoeff; rw [hfilt, ← sum_union_muFin U]
  refine sum_congr rfl fun p hp => ?_
  have hu := (mem_filter.mp hp).2
  have hm : ∀ S ⊆ U, mass w S ≤ l := fun S hS =>
    le_trans (sum_le_sum_of_subset_of_nonneg hS fun i hi _ => hw i hi) hle
  simp [gRamp, hm p.1 (hu ▸ subset_union_left), hm p.2 (hu ▸ subset_union_right)]

/-- Exact Chen §19.2 coefficient identity: `wCoeff(U) = μ(U) (c - m(U))` for `m(U) ≤ l`. -/
theorem W_coeff_eq_mu_c_sub {c l H : ℚ} {Y U : Finset ι} {w : ι → ℚ}
    (hUY : U ⊆ Y) (hw : ∀ i ∈ Y, 0 ≤ w i) (hle : mass w U ≤ l) :
    wCoeff c l H Y w U = muFin U * (c - mass w U) := by
  unfold wCoeff
  have hfilt : ({x ∈ U | w x ≤ l} : Finset ι) = U :=
    filter_eq_self.mpr fun x hx => le_trans (single_le_sum (fun i hi => hw i (hUY hi)) hx) hle
  rw [hfilt, AsqCoeff_eq_muFin_of_le hUY (fun i hi => hw i (hUY hi)) hle]
  have hsum : ∑ x ∈ U, w x * AsqCoeff l H (Y.erase x) w (U.erase x) =
      ∑ x ∈ U, w x * (-muFin U) := by
    refine sum_congr rfl fun x hx => ?_
    have hme : mass w (U.erase x) ≤ l :=
      le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset x U) fun i hi _ => hw i (hUY hi)) hle
    rw [AsqCoeff_eq_muFin_of_le (erase_subset_erase x hUY)
      (fun i hi => hw i (hUY (mem_of_mem_erase hi))) hme]
    have hmu : muFin (U.erase x) = -muFin U := by
      unfold muFin; conv_rhs => rw [(card_erase_add_one hx).symm, pow_succ]
      ring
    rw [hmu]
  rw [hsum, ← sum_mul]; unfold mass; ring

end ChenPos
