import ClosedGood

open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows
open OddGoldbach.Cost Polynomial Finset
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 3100000
set_option maxRecDepth 13000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v M K : Poly} {U V : Fin 𝓹 → Poly} {w z j h m l t r y d : ℕ}

variable {D : Poly}

def regular (B D : Poly) (r : ℕ) :=
  (vectors B.natDegree).filter fun u => Both B D u (slip r)

def missed (B D M : Poly) (z m t r : ℕ) :=
  (regular B D r).filter fun u => ¬Threshold B (D-u) M z m t r

theorem rare (A : Level B M w z h m l t r y d) (hD : dual B 0 D) :
    (missed B D M z m t r).card * 𝓺^(1699*r) ≤ 𝓺^B.natDegree := by
  have h₀ := A.split.head
  have h₁ := Nat.le_mul_of_pos_left M.natDegree char_pos
  have hz : top r+𝓹*(cut r+M.natDegree)+slip r ≤ z :=
    (A.split.order (b := 0)).2.2.2.2.2.1
  have ho := clean_omitted_bound A.base A.sqfree hD A.rough A.right A.room hz
    (by unfold cut save;omega)
  have he : (missed B D M z m t r).card =
      cleanOmitted B D m t z (top r) (cut r+M.natDegree) (slip r) (save r) := by
    unfold missed regular cleanOmitted rejected Threshold deviation
    rw [filter_filter]
  rw [he]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right order_pos
    (show 1699*r ≤ save r-(cut r+M.natDegree) by unfold cut save;omega))).trans ho

theorem regular_size (B D : Poly) (r : ℕ) :
    (regular B D r).card ≤ 𝓺^B.natDegree := by
  exact (card_le_card (filter_subset _ _)).trans_eq (card_vectors _)

theorem threshold_of_small (A : Level B M w z h m l t r y d) (hD : dual B 0 D)
    (hb : B.natDegree < 1699*r) (hu : u ∈ regular B D r) :
    Threshold B (D-u) M z m t r := by
  by_contra h
  have he : 1 ≤ (missed B D M z m t r).card :=
    card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
  have hr := rare A hD
  have hl := (Nat.mul_le_mul_right (𝓺^(1699*r)) he).trans hr
  rw [one_mul] at hl
  exact (not_le_of_gt (pow_lt_pow_right₀ order_gt_one hb)) hl

theorem small_class (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (hj : z=(w+z)/3+j) (hD : dual B 0 D)
    (hb : B.natDegree < 1699*r) (hu : u ∈ regular B D r)
    (hd : Matched B u (D-u) U V) (hp : paired B U V)
    (K : Poly) (S : Finset Poly) (hS : ∀ f ∈ S, f ∈ monicJet B u w ∧ primitiveLeft U f) :
    (∑ f ∈ S, Loss B (D-u) M K z h m t f ^ 2) / (𝓺:ℝ)^(2*z) ≤
      ((𝓺:ℝ)^(j+18*r))⁻¹ ∧
    (∑ f ∈ S, |Loss B (D-u) M K z h m t f|) * (𝓺:ℝ)^(10*r) ≤
      (𝓺:ℝ)^(w+freeLen w z h M.natDegree) := by
  obtain ⟨_,hu',hv'⟩ := mem_filter.mp hu
  exact class_bounds h3 A hj (hD.partner u) hd hp hu' hv' (threshold_of_small A hD hb hu) K S hS

#print axioms rare
#print axioms regular_size
#print axioms threshold_of_small
#print axioms small_class
end PaperThree.Lattice
end
