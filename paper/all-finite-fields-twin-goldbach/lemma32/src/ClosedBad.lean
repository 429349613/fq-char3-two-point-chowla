import ClosedBox

open OddTwin.Char3SingleRowEngine OddTwin.Char3SingleRowAndReflection
open PaperThree.Syzygy (events Event)
open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows
open OddGoldbach.Cost Polynomial Finset
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 3100000
set_option maxRecDepth 13000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v M K : Poly} {U V : Fin 𝓹 → Poly} {w z j h m l t r y d : ℕ}

theorem events_cost {e s : ℕ} (h₀ : e ≤ s) (h₁ : s ≤ 2*e) :
    (events 𝓚 s e).card ≤ (2*e+2) * 𝓺^(4*e+s+4) := by
  have hc := Syzygy.full_bound (F:=𝓚) h₀ (fun _ => (1:ℝ)) zero_le_one (fun _ _ => le_rfl)
  rw [sum_const,nsmul_eq_mul,mul_one,one_mul,Nat.cast_le] at hc
  exact hc.trans (Syzygy.raw_cost order_pos h₁)

lemma loss_row (A : Level B M w z h m l t r y d) (v K f : Poly) :
    Loss B v M K z h m t f ^ 2 ≤
      (((rightChoices B v M K z h f).card:ℝ)^2)*(𝓺:ℝ)^(2*r) := by
  have hf (Y) : |deviation B m t (B.natDegree+z) Y| ≤ (𝓺:ℝ)^r := by
    have hpos : 1 ≤ (𝓺:ℝ)^r := one_le_pow₀ order_gt_one_real.le
    have hw : (price m:ℝ)^m ≤ (𝓺:ℝ)^r := by exact_mod_cast A.weight
    have hbd := right_unit_bounds (B:=B) A.right Y
    rw [deviation,abs_le]
    constructor <;> linarith [hbd.1,hbd.2]
  let R := rightChoices B v M K z h f
  have hs : |Loss B v M K z h m t f| ≤ (R.card:ℝ)*(𝓺:ℝ)^r := by
    change |∑ g ∈ R, deviation B m t (B.natDegree+z) g| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=R) (fun g _ => hf g))
  rw [mul_comm 2 r,pow_mul,←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hs _

theorem raw_bound (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (hj : z=(w+z)/3+j)
    (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u (slip r)) (hv : Balanced B v (slip r))
    (K : Poly) (S : Finset Poly) (hS : ∀ f ∈ S, f ∈ monicJet B u w ∧ primitiveLeft U f) :
    (∑ f ∈ S, Loss B v M K z h m t f ^ 2) * (𝓺:ℝ)^j ≤
      (𝓺:ℝ)^(2*z+50*r) := by
  let k := length z (slip r)
  let s := length w (slip r)
  have h₀ : k ≤ s := by
    have := (A.split.order (b:=0)).2.1
    unfold s k length
    omega
  have h₁ : s ≤ 2*k := by
    have hr := A.split.pos
    have hh := A.split.low
    rw [h3] at hh
    unfold s k length
    omega
  have hk : k ≤ 𝓺^r := by
    have hd := A.digits
    unfold size at hd
    rw [h3] at hd
    exact hd
  have hk' : 2*k+2 ≤ 𝓺^(r+2) := by
    rw [pow_add]
    have h₁ : 4 ≤ 𝓺^2 := by nlinarith [order_ge]
    refine le_trans ?_ (Nat.mul_le_mul_left _ h₁)
    have hh : 1 ≤ 𝓺^r := Nat.pow_pos order_pos
    omega
  have hc : (∑ f ∈ S, ((rightChoices B v M K z h f).card:ℝ)^2) ≤
      (𝓺:ℝ)^(r+2)*(𝓺:ℝ)^(4*k+s+4) := by
    exact_mod_cast (triple_count h3 A.base A.sqfree ha hd hp hu hv S hS M K z h).trans
      ((events_cost h₀ h₁).trans (Nat.mul_le_mul_right _ hk'))
  refine le_trans (mul_le_mul_of_nonneg_right (sum_le_sum fun f _ => loss_row A v K f)
    (by positivity)) ?_
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)).trans ?_
  rw [←pow_add,←pow_add,←pow_add]
  apply pow_le_pow_right₀ order_gt_one_real.le
  have := A.split.pos
  unfold k s length slip
  omega

#print axioms events_cost
#print axioms loss_row
#print axioms raw_bound
end PaperThree.Lattice
end
