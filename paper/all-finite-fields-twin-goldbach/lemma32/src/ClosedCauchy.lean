import ClosedAverage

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

theorem average_l1 (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (hj : z=(w+z)/3+j) (hD : dual B 0 D)
    (K : Poly → Poly) (S : Poly → Finset Poly) (hS : Family B D w r S) :
    (∑ u ∈ regular B D r, ∑ f ∈ S u, |Loss B (D-u) M (K u) z h m t f|) *
      (𝓺:ℝ)^(7*r) ≤ (𝓺:ℝ)^(B.natDegree+w+freeLen w z h M.natDegree) := by
  have hsq := sq_sum_le_card_mul_sum_sq (s:=(regular B D r).sigma S)
    (f:=fun pair => |Loss B (D-pair.1) M (K pair.1) z h m t pair.2|)
  simp only [sq_abs,sum_sigma] at hsq
  have hc : (((regular B D r).sigma S).card:ℝ) ≤ (𝓺:ℝ)^(B.natDegree+w) := by
    exact_mod_cast family_size A hD S hS
  have hbd := average_square h3 A hj hD K S hS
  have hb := mul_le_mul_of_nonneg_right hsq (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^(j+16*r))
  rw [mul_assoc] at hb
  have hx := hb.trans (mul_le_mul hc hbd (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (𝓺:ℝ)^(j+16*r))
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hx (by positivity)).trans ?_
  rw [←pow_add,←pow_add,←pow_add]
  apply pow_le_pow_right₀ order_gt_one_real.le
  have hh := A.split.head
  have hl := A.split.low
  unfold freeLen
  rw [h3] at hh hl ⊢
  omega

theorem balanced_average (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (hj : z=(w+z)/3+j) (hD : dual B 0 D)
    (K : Poly → Poly) (S : Poly → Finset Poly) (hS : Family B D w r S) :
    (∑ u ∈ regular B D r, ∑ f ∈ S u, Loss B (D-u) M (K u) z h m t f ^ 2) /
      (𝓺:ℝ)^(B.natDegree+2*z) ≤ ((𝓺:ℝ)^(j+16*r))⁻¹ ∧
    (∑ u ∈ regular B D r, ∑ f ∈ S u, |Loss B (D-u) M (K u) z h m t f|) *
      (𝓺:ℝ)^(7*r) ≤ (𝓺:ℝ)^(B.natDegree+w+freeLen w z h M.natDegree) := by
  refine ⟨?_,average_l1 h3 A hj hD K S hS⟩
  rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact average_square h3 A hj hD K S hS

#print axioms average_l1
#print axioms balanced_average
end PaperThree.Lattice
end
