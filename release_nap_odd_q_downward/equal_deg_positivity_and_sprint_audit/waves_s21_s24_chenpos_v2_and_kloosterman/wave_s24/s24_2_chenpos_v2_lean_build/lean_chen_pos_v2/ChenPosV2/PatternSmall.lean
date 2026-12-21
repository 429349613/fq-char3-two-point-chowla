import ChenPosV2.PatternCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Chen §19.2 `Q + 2 D₄ = p` Identity (Author: nap)
Proves `Q + 2 D_4 = p` whenever `min w ≥ b_0 > 1/5` (covers `b_0 = 0.238` and boundary ties).
-/

open scoped BigOperators
open Finset

namespace ChenPos

variable {ι : Type*} [DecidableEq ι]

/-- Single-part half-weighted count `N₁`. -/
def N1val (X : Finset ι) (w : ι → ℚ) : ℚ := ∑ i ∈ X, halfWeight (w i)

/-- Two-part half-weighted count `N₂`. -/
def N2val (X : Finset ι) (w : ι → ℚ) : ℚ :=
  ∑ S ∈ X.powersetCard 2, halfWeight (mass w S)

/-- Four-part indicator `D₄`. -/
def D4ind (X : Finset ι) : ℚ := if X.card = 4 then 1 else 0

/-- Chen §19.2 linear form `Q = 2/3 - μ/3 - (N₁ + N₂)/3`. -/
def Qval (X : Finset ι) (w : ι → ℚ) : ℚ :=
  2 / 3 - muFin X / 3 - (N1val X w + N2val X w) / 3

/-- Exact Chen §19.2 identity `Q + 2 D₄ = p` for `min ≥ b₀ > 1/5` (incl. `(1/4)^4` and `(1/4,1/4,1/2)`). -/
theorem Q_plus_two_D4_eq_p {b0 : ℚ} {X : Finset ι} {w : ι → ℚ}
    (hb0 : (1 / 5 : ℚ) < b0) (hX : X.Nonempty)
    (hmin : ∀ i ∈ X, b0 ≤ w i) (hsum : mass w X = 1) :
    Qval X w + 2 * D4ind X = pInd X := by
  have hcard_le : X.card ≤ 4 := by
    have hlow : (X.card : ℚ) * b0 ≤ mass w X := by
      unfold mass; rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hmin
    rw [hsum] at hlow
    have : X.card < 5 := by exact_mod_cast (by nlinarith : (X.card : ℚ) < 5)
    omega
  have hcard_pos : 1 ≤ X.card := card_pos.mpr hX
  have hcases : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 ∨ X.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    have ha : w a = 1 := by simpa [mass] using hsum
    have hp2 : ({a} : Finset ι).powersetCard 2 = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp [Qval, D4ind, pInd, N1val, N2val, muFin, halfWeight, ha, hp2]; norm_num
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have hwa : w a + w b = 1 := by simpa [mass, hab] using hsum
    have hp2 : ({a, b} : Finset ι).powersetCard 2 = {{a, b}} := by
      ext S; simp only [mem_powersetCard, mem_singleton]
      exact ⟨fun ⟨hs, hc⟩ => eq_of_subset_of_card_le hs (by simp [hab, hc]),
             fun h => ⟨h ▸ Subset.rfl, by simp [h, hab]⟩⟩
    have hn1 : N1val {a, b} w = 1 := by
      simp only [N1val, sum_pair hab]
      rw [show w b = 1 - w a by linarith, halfWeight_add_compl]
    have hn2 : N2val {a, b} w = 0 := by
      simp only [N2val, hp2, sum_singleton, mass, sum_pair hab, hwa, halfWeight]; norm_num
    simp [Qval, D4ind, pInd, muFin, hn1, hn2, hab]; norm_num
  · have hn2 : N2val X w = ∑ i ∈ X, halfWeight (1 - w i) := by
      unfold N2val
      refine (sum_bij (fun i _ => X.erase i) ?_ ?_ ?_ ?_).symm
      · intro i hi; exact mem_powersetCard.mpr ⟨erase_subset i X, by rw [card_erase_of_mem hi, h3]⟩
      · intro i₁ hi₁ i₂ hi₂ heq; by_contra hne
        have : i₁ ∈ X.erase i₂ := mem_erase.mpr ⟨hne, hi₁⟩
        rw [← heq] at this; exact notMem_erase i₁ X this
      · intro S hS
        have ⟨hsub, hc⟩ := mem_powersetCard.mp hS
        obtain ⟨i, hi⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hsub, h3, hc] : (X \ S).card = 1)
        have hmem : i ∈ X \ S := hi ▸ mem_singleton_self i
        refine ⟨i, (mem_sdiff.mp hmem).1, ?_⟩
        ext j; simp only [mem_erase]
        refine ⟨fun ⟨hji, hjX⟩ => by
          by_contra hjS
          exact hji (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hjX, hjS⟩)),
          fun hjS => ⟨fun hji => (mem_sdiff.mp hmem).2 (hji ▸ hjS), hsub hjS⟩⟩
      · intro i hi; rw [show mass w (X.erase i) = 1 - w i by
          unfold mass at hsum ⊢; linarith [add_sum_erase X w hi]]
    have hsum12 : N1val X w + N2val X w = 3 := by
      rw [N1val, hn2, ← sum_add_distrib,
        sum_congr rfl fun i _ => halfWeight_add_compl (w i), sum_const, h3]; norm_num
    have hmu : muFin X = -1 := by unfold muFin; rw [h3]; norm_num
    simp [Qval, D4ind, pInd, hmu, h3, hsum12]; norm_num
  · have hn1 : N1val X w = 4 := by
      unfold N1val
      have hlt : ∀ i ∈ X, w i < (1 / 2 : ℚ) := fun i hi => by
        have hrest : (3 : ℚ) * b0 ≤ ∑ j ∈ X.erase i, w j := by
          have := sum_le_sum fun j (hj : j ∈ X.erase i) => hmin j (mem_of_mem_erase hj)
          rw [sum_const, card_erase_of_mem hi, h4] at this
          simpa [nsmul_eq_mul] using this
        unfold mass at hsum; linarith [add_sum_erase X w hi]
      have hsum_eq : ∑ i ∈ X, halfWeight (w i) = ∑ _i ∈ X, (1 : ℚ) :=
        sum_congr rfl fun i hi => by rw [halfWeight, ite_eq_left (hlt i hi)]
      rw [hsum_eq, sum_const, h4]; norm_num
    have h2n2 : 2 * N2val X w = 6 := by
      unfold N2val
      have hcompl : ∑ S ∈ X.powersetCard 2, halfWeight (mass w (X \ S)) =
          ∑ S ∈ X.powersetCard 2, halfWeight (mass w S) :=
        sum_bij (fun S _ => X \ S)
          (fun S hS => mem_powersetCard.mpr ⟨sdiff_subset, by
            rw [card_sdiff_of_subset (mem_powersetCard.mp hS).1, h4, (mem_powersetCard.mp hS).2]⟩)
          (fun S₁ h₁ S₂ h₂ heq => by
            have := congrArg (fun T => X \ T) heq
            rwa [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h₁).1,
                 Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h₂).1] at this)
          (fun T hT => ⟨X \ T, mem_powersetCard.mpr ⟨sdiff_subset, by
            rw [card_sdiff_of_subset (mem_powersetCard.mp hT).1, h4, (mem_powersetCard.mp hT).2]⟩,
            Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hT).1⟩)
          (fun _ _ => rfl)
      rw [two_mul]; conv_lhs => arg 2; rw [← hcompl]
      rw [← sum_add_distrib]
      have hpair : ∑ S ∈ X.powersetCard 2,
          (halfWeight (mass w S) + halfWeight (mass w (X \ S))) =
          ∑ _S ∈ X.powersetCard 2, (1 : ℚ) :=
        sum_congr rfl fun S hS => by
          rw [mass_sdiff (mem_powersetCard.mp hS).1 hsum, halfWeight_add_compl]
      rw [hpair, sum_const, card_powersetCard, h4, show Nat.choose 4 2 = 6 by decide]; norm_num
    have hmu : muFin X = 1 := by unfold muFin; rw [h4]; norm_num
    simp [Qval, D4ind, pInd, hmu, h4, hn1]; linarith

end ChenPos
