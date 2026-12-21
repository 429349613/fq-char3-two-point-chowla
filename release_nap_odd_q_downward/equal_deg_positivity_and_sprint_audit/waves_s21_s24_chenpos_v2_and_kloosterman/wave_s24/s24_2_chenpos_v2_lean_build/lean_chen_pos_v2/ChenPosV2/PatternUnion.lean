import ChenPosV2.PatternCore
import Mathlib.Tactic.LinearCombination

/-!
# Inclusion-Exclusion Identity for `μ(U₁) μ(U₂)` (Author: nap)
Proves `sum_union_muFin`: `∑_{U₁ ∪ U₂ = U} μ(U₁) μ(U₂) = μ(U)`.
-/

open scoped BigOperators
open Finset

namespace ChenPos

variable {ι : Type*} [DecidableEq ι]

/-- Exact inclusion-exclusion: `∑_{U₁ ∪ U₂ = U} μ(U₁) μ(U₂) = μ(U)`. -/
lemma sum_union_muFin (U : Finset ι) :
    ∑ p ∈ U.powerset ×ˢ U.powerset with p.1 ∪ p.2 = U, muFin p.1 * muFin p.2 = muFin U := by
  have h1 : ∀ f : Finset ι → Finset ι → ℚ,
      ∑ p ∈ U.powerset ×ˢ U.powerset with p.1 ∪ p.2 = U, f p.1 p.2 =
      ∑ A ∈ U.powerset, ∑ B ∈ (U \ A).powerset, f (A ∪ B) (U \ B) := by
    intro f
    rw [← sum_fiberwise_of_maps_to (t := U.powerset) (g := fun p : Finset ι × Finset ι => p.1 ∩ p.2)
      (fun p hp => mem_powerset.mpr (inter_subset_left.trans
        (mem_powerset.mp (mem_product.mp (mem_filter.mp hp).1).1)))]
    refine sum_congr rfl fun A hA => ?_
    have hAU := mem_powerset.mp hA
    refine sum_bij (fun p _ => p.1 \ A) ?_ ?_ ?_ ?_
    · intro p hp
      have h1U := mem_powerset.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      exact mem_powerset.mpr (sdiff_subset_sdiff h1U Subset.rfl)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1i := (mem_filter.mp hp₁).2; have h2i := (mem_filter.mp hp₂).2
      have h1u := (mem_filter.mp (mem_filter.mp hp₁).1).2
      have h2u := (mem_filter.mp (mem_filter.mp hp₂).1).2
      have hf1 : p₁.1 = A ∪ (p₁.1 \ A) := by
        ext x; constructor
        · intro hx; by_cases ha : x ∈ A
          · exact mem_union_left _ ha
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, ha⟩)
        · intro hx; rcases mem_union.mp hx with ha | hd
          · exact (mem_inter.mp (h1i.symm ▸ ha)).1
          · exact (mem_sdiff.mp hd).1
      have hf2 : p₂.1 = A ∪ (p₂.1 \ A) := by
        ext x; constructor
        · intro hx; by_cases ha : x ∈ A
          · exact mem_union_left _ ha
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, ha⟩)
        · intro hx; rcases mem_union.mp hx with ha | hd
          · exact (mem_inter.mp (h2i.symm ▸ ha)).1
          · exact (mem_sdiff.mp hd).1
      have hs1 : p₁.2 = U \ (p₁.1 \ A) := by
        ext x; constructor
        · intro hx; refine mem_sdiff.mpr ⟨h1u ▸ mem_union_right _ hx, fun hd => ?_⟩
          have ⟨hx1, hna⟩ := mem_sdiff.mp hd
          exact hna (h1i ▸ mem_inter.mpr ⟨hx1, hx⟩)
        · intro hx; have ⟨hxU, hnd⟩ := mem_sdiff.mp hx
          rcases mem_union.mp (h1u.symm ▸ hxU) with hx1 | hx2
          · by_contra hnx2
            exact hnd (mem_sdiff.mpr ⟨hx1, fun ha => hnx2 (mem_inter.mp (h1i.symm ▸ ha)).2⟩)
          · exact hx2
      have hs2 : p₂.2 = U \ (p₂.1 \ A) := by
        ext x; constructor
        · intro hx; refine mem_sdiff.mpr ⟨h2u ▸ mem_union_right _ hx, fun hd => ?_⟩
          have ⟨hx1, hna⟩ := mem_sdiff.mp hd
          exact hna (h2i ▸ mem_inter.mpr ⟨hx1, hx⟩)
        · intro hx; have ⟨hxU, hnd⟩ := mem_sdiff.mp hx
          rcases mem_union.mp (h2u.symm ▸ hxU) with hx1 | hx2
          · by_contra hnx2
            exact hnd (mem_sdiff.mpr ⟨hx1, fun ha => hnx2 (mem_inter.mp (h2i.symm ▸ ha)).2⟩)
          · exact hx2
      exact Prod.ext (by rw [hf1, hf2, heq]) (by rw [hs1, hs2, heq])
    · intro B hB; have hBU := mem_powerset.mp hB
      refine ⟨(A ∪ B, U \ B), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
        mem_powerset.mpr (union_subset hAU (hBU.trans sdiff_subset)),
        mem_powerset.mpr sdiff_subset⟩, ?_⟩, ?_⟩, ?_⟩
      · ext x; simp only [mem_union, mem_sdiff]
        constructor
        · intro h; rcases h with (ha | hb) | ⟨hu, _⟩
          · exact hAU ha
          · exact (mem_sdiff.mp (hBU hb)).1
          · exact hu
        · intro hx; by_cases hb : x ∈ B
          · exact Or.inl (Or.inr hb)
          · exact Or.inr ⟨hx, hb⟩
      · ext x; simp only [mem_inter, mem_union, mem_sdiff]
        exact ⟨fun ⟨h, _, hnb⟩ => h.resolve_right hnb,
               fun ha => ⟨Or.inl ha, hAU ha, fun hb => (mem_sdiff.mp (hBU hb)).2 ha⟩⟩
      · ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hna⟩ => h.resolve_left hna,
               fun hb => ⟨Or.inr hb, (mem_sdiff.mp (hBU hb)).2⟩⟩
    · intro p hp
      have hi := (mem_filter.mp hp).2; have hu := (mem_filter.mp (mem_filter.mp hp).1).2
      have h1eq : A ∪ (p.1 \ A) = p.1 := by
        ext x; constructor
        · intro hx; rcases mem_union.mp hx with ha | hd
          · exact (mem_inter.mp (hi.symm ▸ ha)).1
          · exact (mem_sdiff.mp hd).1
        · intro hx; by_cases ha : x ∈ A
          · exact mem_union_left _ ha
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, ha⟩)
      have h2eq : U \ (p.1 \ A) = p.2 := by
        ext x; constructor
        · intro hx; have ⟨hxU, hnd⟩ := mem_sdiff.mp hx
          rcases mem_union.mp (hu.symm ▸ hxU) with hx1 | hx2
          · by_contra hnx2
            exact hnd (mem_sdiff.mpr ⟨hx1, fun ha => hnx2 (mem_inter.mp (hi.symm ▸ ha)).2⟩)
          · exact hx2
        · intro hx; refine mem_sdiff.mpr ⟨hu ▸ mem_union_right _ hx, fun hd => ?_⟩
          exact (mem_sdiff.mp hd).2 (hi ▸ mem_inter.mpr ⟨(mem_sdiff.mp hd).1, hx⟩)
      rw [h1eq, h2eq]
  rw [h1 (fun a b => muFin a * muFin b)]
  have hterm : ∀ A ∈ U.powerset, ∀ B ∈ (U \ A).powerset,
      muFin (A ∪ B) * muFin (U \ B) = muFin U * muFin A := by
    intro A _ B hB
    have hBS := mem_powerset.mp hB
    have hdisj : Disjoint A B := disjoint_left.mpr fun x hxA hxB =>
      (mem_sdiff.mp (hBS hxB)).2 hxA
    rw [muFin_sdiff (hBS.trans sdiff_subset)]
    unfold muFin; rw [card_union_of_disjoint hdisj, pow_add]
    have hsq : (-1 : ℚ) ^ B.card * (-1 : ℚ) ^ B.card = 1 := muFin_sq B
    linear_combination (-1 : ℚ) ^ U.card * (-1 : ℚ) ^ A.card * hsq
  calc ∑ A ∈ U.powerset, ∑ B ∈ (U \ A).powerset, muFin (A ∪ B) * muFin (U \ B)
      = muFin U * ∑ A ∈ U.powerset, (∏ _i ∈ A, (-1 : ℚ)) * (∏ _i ∈ U \ A, (2 : ℚ)) := by
        rw [mul_sum]; refine sum_congr rfl fun A hA => ?_
        rw [sum_congr rfl (hterm A hA), sum_const, card_powerset, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, prod_const, prod_const]
        dsimp only [muFin]; ring
    _ = muFin U * ∏ _i ∈ U, ((-1 : ℚ) + 2) := by rw [Finset.prod_add]
    _ = muFin U := by rw [show (-1 : ℚ) + 2 = 1 by norm_num]; simp

end ChenPos
