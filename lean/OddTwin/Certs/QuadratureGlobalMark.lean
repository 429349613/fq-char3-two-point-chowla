module

public import OddTwin.Certs.QuadratureAffineReal
public import OddTwin.Certs.QuadratureUniversalBridgeAE
import Mathlib.Tactic

/-! The actual global mark chooses the unique half-open piece below the
switch and is zero above it. The more permissive exact-piece witness
may choose either endpoint only on a null set. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.UniversalPolynomialGrid

open UniversalBridge MeasureTheory

def InMarkPiece (i : ℕ) (u : ℝ) : Prop :=
  i < 12 ∧ (exactKnot i : ℝ) ≤ u ∧ u < (exactKnot (i+1) : ℝ)

noncomputable def globalMark (u : ℝ) : ℝ := by
  classical
  exact if h : ∃ i, InMarkPiece i u then modelMark h.choose u else 0

noncomputable def globalKernel (u v : ℝ) : ℝ :=
  u*v - (aQ : ℝ)/(Q : ℝ)*(u+v) + (bQ : ℝ)/(Q : ℝ) -
    (v-1/3)*globalMark u - (u-1/3)*globalMark v

private theorem exactKnot_mono : StrictMono (fun i : ℕ => (exactKnot i : ℝ)) := by
  intro i j hij
  have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  simp [exactKnot]
  linarith

private theorem inMarkPiece_unique {u : ℝ} {i j : ℕ}
    (hi : InMarkPiece i u) (hj : InMarkPiece j u) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (not_lt_of_ge ((exactKnot_mono.monotone (Nat.succ_le_of_lt h)).trans hj.2.1) hi.2.2)
  · exact h
  · exact False.elim (not_lt_of_ge ((exactKnot_mono.monotone (Nat.succ_le_of_lt h)).trans hi.2.1) hj.2.2)

theorem globalMark_eq_modelMark_of_piece {i : ℕ} {u : ℝ} (h : ExactPiece i u)
    (hn : ∀ k, u ≠ (exactKnot k : ℝ)) : globalMark u = modelMark i u := by
  classical
  rcases h with ⟨hi,hu,hU⟩ | ⟨rfl,hu⟩
  · have hi' : InMarkPiece i u := ⟨hi,hu,lt_of_le_of_ne hU (hn (i+1))⟩
    have hex : ∃ k, InMarkPiece k u := ⟨i,hi'⟩
    unfold globalMark
    rw [dite_eq_left hex, inMarkPiece_unique hex.choose_spec hi']
  · have h12 : (exactKnot 12 : ℝ) = 3/8 := by norm_num [exactKnot]
    have hnot : ¬ ∃ k, InMarkPiece k u := by
      rintro ⟨j,hj,_,hj'⟩
      have hle := exactKnot_mono.monotone (Nat.succ_le_of_lt hj)
      rw [h12] at hle
      exact (not_lt_of_ge (hle.trans hu)) hj'
    simp [globalMark, hnot, modelMark, markSlope, markIntercept]

theorem globalKernel_eq_modelKernel {i j : ℕ} {u v : ℝ}
    (hi : ExactPiece i u) (hj : ExactPiece j v)
    (hu : ∀ k, u ≠ (exactKnot k : ℝ)) (hv : ∀ k, v ≠ (exactKnot k : ℝ)) :
    globalKernel u v = modelKernel i j u v := by
  rw [globalKernel, modelKernel, globalMark_eq_modelMark_of_piece hi hu,
    globalMark_eq_modelMark_of_piece hj hv]

private theorem x_level_null (r : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p | p.1 = r} = 0 := by
  have he : {p : ℝ × ℝ | p.1 = r} = {r} ×ˢ (Set.univ : Set ℝ) := by ext p; simp
  rw [he]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ({r} ×ˢ (Set.univ : Set ℝ)) = 0
  rw [Measure.prod_prod]
  simp

private theorem y_level_null (r : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p | p.2 = r} = 0 := by
  have he : {p : ℝ × ℝ | p.2 = r} = (Set.univ : Set ℝ) ×ˢ {r} := by ext p; simp
  rw [he]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ((Set.univ : Set ℝ) ×ˢ {r}) = 0
  rw [Measure.prod_prod]
  simp

theorem ae_avoid_exactKnots :
    ∀ᵐ p : ℝ × ℝ ∂volume,
      (∀ i, p.1 ≠ (exactKnot i : ℝ)) ∧ (∀ i, p.2 ≠ (exactKnot i : ℝ)) := by
  have hx : ∀ᵐ p : ℝ × ℝ ∂volume, ∀ i, p.1 ≠ (exactKnot i : ℝ) := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa only [not_not] using x_level_null (exactKnot i : ℝ)
  have hy : ∀ᵐ p : ℝ × ℝ ∂volume, ∀ i, p.2 ≠ (exactKnot i : ℝ) := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa only [not_not] using y_level_null (exactKnot i : ℝ)
  filter_upwards [hx, hy] with p hp hq
  exact ⟨hp, hq⟩

end OddTwin.Certs.Quadrature.UniversalPolynomialGrid
