import ClosedBad
import ClosedRare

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

def Family (B D : Poly) (w r : ℕ) (S : Poly → Finset Poly) : Prop :=
  ∀ u ∈ regular B D r, ∃ U V, Matched B u (D-u) U V ∧ paired B U V ∧
    ∀ f ∈ S u, f ∈ monicJet B u w ∧ primitiveLeft U f

theorem family_squarefree (A : Level B M w z h m l t r y d) (hD : dual B 0 D)
    (S : Poly → Finset Poly)
    (hS : ∀ u ∈ regular B D r, ∀ f ∈ S u, f ∈ monicJet B u w ∧ Squarefree f) :
    Family B D w r S := by
  intro u hu
  obtain ⟨U,V,hd,hp⟩ := dual_bases A.base A.sqfree (hD.partner u)
  exact ⟨U,V,hd,hp,fun f hf => ⟨(hS u hu f hf).1,squarefree_primitive _ _ (hS u hu f hf).2⟩⟩

theorem family_size (A : Level B M w z h m l t r y d) (hD : dual B 0 D)
    (S : Poly → Finset Poly) (hS : Family B D w r S) :
    ((regular B D r).sigma S).card ≤ 𝓺^(B.natDegree+w) := by
  have hh := A.split.order (b:=B.natDegree)
  rw [card_sigma,pow_add]
  calc
    _ ≤ ∑ _ ∈ regular B D r, 𝓺^w := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨_,_,_,_,hs⟩ := hS u hu
      have hc := card_le_card (show S u ⊆ monicJet B u w from fun f hf => (hs f hf).1)
      rw [monic_jet_size A.base A.sqfree (hD.partner u) (mem_filter.mp hu).2.2 (by omega)] at hc
      exact hc
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (regular_size _ _ _)

theorem average_square (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (hj : z=(w+z)/3+j) (hD : dual B 0 D)
    (K : Poly → Poly) (S : Poly → Finset Poly) (hS : Family B D w r S) :
    (∑ u ∈ regular B D r, ∑ f ∈ S u, Loss B (D-u) M (K u) z h m t f ^ 2) *
      (𝓺:ℝ)^(j+16*r) ≤ (𝓺:ℝ)^(B.natDegree+2*z) := by
  let q := (𝓺:ℝ)
  let I := regular B D r
  let X (u : Poly) := (∑ f ∈ S u, Loss B (D-u) M (K u) z h m t f ^ 2) * q^(j+16*r)
  have hq : 1 ≤ q := order_gt_one_real.le
  have hr := A.split.pos
  have hz := A.split.deep
  have hg (u : Poly) (hu : u ∈ I) : X u ≤
      q^(2*z-2*r) + if ¬Threshold B (D-u) M z m t r then q^(2*z+66*r) else 0 := by
    obtain ⟨U,V,hd,hp,hs⟩ := hS u hu
    obtain ⟨_,hu',hv'⟩ := mem_filter.mp hu
    by_cases hh : Threshold B (D-u) M z m t r
    · rw [ite_eq_right (not_not.mpr hh),add_zero]
      have hh' := class_prime h3 A (hD.partner u) hd hp hu' hv' hh (K u) (S u) hs
      refine (mul_le_mul_of_nonneg_right hh' (by unfold q;positivity)).trans ?_
      unfold q
      rw [←pow_add]
      exact pow_le_pow_right₀ hq (by have := strong_exponent h3 A.split hj;omega)
    rw [ite_eq_left hh]
    refine le_trans ?_ (le_add_of_nonneg_left (by unfold q;positivity))
    have hh' := raw_bound h3 A hj (hD.partner u) hd hp hu' hv' (K u) (S u) hs
    unfold X q
    rw [pow_add _ j,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ hq (by omega)
  have hi : (I.card:ℝ) ≤ q^B.natDegree := by unfold q I;exact_mod_cast regular_size B D r
  have hbad : ((missed B D M z m t r).card:ℝ)*q^(1699*r) ≤ q^B.natDegree := by
    unfold q
    exact_mod_cast rare A hD
  have ht := sum_le_sum hg
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at ht
  rw [sum_mul]
  refine ht.trans ?_
  have hm : ((missed B D M z m t r).card:ℝ)*q^(2*z+66*r) ≤ q^B.natDegree*q^(2*z-2*r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hbad (by unfold q;positivity))
    rw [mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (Nat.cast_nonneg _)
  refine (add_le_add (mul_le_mul_of_nonneg_right hi (by unfold q;positivity)) hm).trans ?_
  rw [←pow_add,←two_mul]
  have hq₂ : (2:ℝ) ≤ q := by unfold q;exact_mod_cast (show 2 ≤ 𝓺 from order_gt_one)
  refine (mul_le_mul_of_nonneg_right hq₂ (by unfold q;positivity)).trans ?_
  rw [←pow_succ']
  exact pow_le_pow_right₀ hq (by omega)

#print axioms family_squarefree
#print axioms family_size
#print axioms average_square
end PaperThree.Lattice
end
