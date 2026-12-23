import ClosedPrim
import Closed32

/- Quantitative estimates with the stronger Cauchy normalization for
   every primitive left vector in a class with a short projection bound. -/
open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows
open OddGoldbach.Cost Polynomial Finset
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 3100000
set_option maxRecDepth 13000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v M K : Poly} {U V : Fin 𝓹 → Poly} {w z j h m l t r y d : ℕ}

def Threshold (B v M : Poly) (z m t r : ℕ) : Prop :=
  PolyProjected (monicJet B v z) (deviation B m t (B.natDegree+z))
    (B.natDegree+z-top r) (cut r+M.natDegree) ((𝓺:ℝ)^(z-save r))

def Loss (B v M K : Poly) (z h m t : ℕ) (f : Poly) :=
  classError B v M K z h (deviation B m t (B.natDegree+z)) f

lemma price_cap (A : Level B M w z h m l t r y d) :
    classBound w z h (slip r) (size z r) (cut r) d M ((price m:ℝ)^m)
      ((𝓺:ℝ)^(z-save r)) ≤
    (𝓺:ℝ)^(h+𝓹*M.natDegree+(r+(allowance w z h M.natDegree r+2))) := by
  have hb := A.split.squared (d:=d) (C:=(price m:ℝ)^m) (by exact_mod_cast A.digits)
    (by positivity) (by exact_mod_cast A.weight) (by exact_mod_cast A.divisor)
  have hp : (((w+slip r)/𝓹+1:ℕ):ℝ) ≤ (𝓺:ℝ)^r := by exact_mod_cast A.digits'
  rw [classBound,pow_add _ (h+𝓹*M.natDegree),pow_add _ r]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul hp hb (errorBound_nonneg _ _ _ _ _ (by positivity) (by positivity)) (by positivity)

theorem class_prime (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u (slip r)) (hv : Balanced B v (slip r))
    (ht : Threshold B v M z m t r) (K : Poly)
    (S : Finset Poly) (hS : ∀ f ∈ S, f ∈ monicJet B u w ∧ primitiveLeft U f) :
    (∑ f ∈ S, Loss B v M K z h m t f ^ 2) ≤
      (𝓺:ℝ)^(h+𝓹*M.natDegree+(r+(allowance w z h M.natDegree r+2))) := by
  obtain ⟨h₁,h₂,_,h₃,h₄,h₅,h₆,h₇⟩ := A.split.order (b := B.natDegree)
  have hy := A.room.residue
  have hc : IsCoprime B M := rough_small A.rough A.modulus (by omega)
  have hr : ∀ D : Poly, D.Monic → D.natDegree < cut r → IsCoprime D B :=
    fun D hm hd => (rough_small A.rough hm (by omega)).symm
  have hf (Y) (_ : Y ∈ monicJet B v z) :
      |deviation B m t (B.natDegree+z) Y| ≤ (price m:ℝ)^m := by
    have hpos : 1 ≤ (price m:ℝ)^m := one_le_pow₀ (by unfold price;push_cast;linarith)
    have hbd := right_unit_bounds (B:=B) A.right Y
    rw [deviation,abs_le]
    constructor <;> linarith [hbd.1,hbd.2]
  exact (primitive_class_square h3 A.base A.sqfree ha hd hp hu hv hS A.modulus hc
    (by omega) h₁ hr h₇ (by omega) h₃ h₄ ht (by positivity) hf K d).trans (price_cap A)

lemma strong_exponent (h3 : 𝓹 = 3) (H : Split w z h M.natDegree r)
    (hj : z=(w+z)/3+j) :
    h+𝓹*M.natDegree+(r+(allowance w z h M.natDegree r+2)) + (j+18*r) ≤ 2*z := by
  have he := H.finish
  have hm := H.main.2
  have hs := H.head
  have hz := H.deep
  have hr := H.pos
  rw [h3] at hs he ⊢
  rw [h3] at hm
  omega

theorem class_bounds (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (hj : z=(w+z)/3+j)
    (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u (slip r)) (hv : Balanced B v (slip r))
    (ht : Threshold B v M z m t r) (K : Poly)
    (S : Finset Poly) (hS : ∀ f ∈ S, f ∈ monicJet B u w ∧ primitiveLeft U f) :
    (∑ f ∈ S, Loss B v M K z h m t f ^ 2) / (𝓺:ℝ)^(2*z) ≤
      ((𝓺:ℝ)^(j+18*r))⁻¹ ∧
    (∑ f ∈ S, |Loss B v M K z h m t f|) * (𝓺:ℝ)^(10*r) ≤
      (𝓺:ℝ)^(w+freeLen w z h M.natDegree) := by
  have hb := class_prime h3 A ha hd hp hu hv ht K S hS
  have hq : 0 < (𝓺:ℝ) := order_pos_real
  have hq₁ : 1 ≤ (𝓺:ℝ) := order_gt_one_real.le
  constructor
  · rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ hq₁ (strong_exponent h3 A.split hj)
  have hs : (S.card:ℝ) ≤ (𝓺:ℝ)^w := by
    have hc := card_le_card (show S ⊆ monicJet B u w from fun f hf => (hS f hf).1)
    have h₀ := A.split.order (b:=B.natDegree)
    rw [monic_jet_size A.base A.sqfree ha hv (by omega)] at hc
    exact_mod_cast hc
  have hsq := sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun f => |Loss B v M K z h m t f|)
  simp only [sq_abs] at hsq
  have hm := hsq.trans (mul_le_mul hs hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul]
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  rw [←pow_add,←pow_add]
  apply pow_le_pow_right₀ hq₁
  have he := A.split.finish
  have hu₀ := A.split.order (b:=B.natDegree)
  have hz := A.split.deep
  omega

#print axioms price_cap
#print axioms class_prime
#print axioms strong_exponent
#print axioms class_bounds
end PaperThree.Lattice
end
