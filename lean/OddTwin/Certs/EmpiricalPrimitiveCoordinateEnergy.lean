module

public import OddTwin.Certs.EmpiricalPrimeDenominatorEnergy
public import OddTwin.Core.DiagonalPrimeSieveMass
import Mathlib.Tactic

/-! Exact primitive direction count for genuine squarefree denominator
coordinates. The unshared linear signs have complete autocorrelation
q^deg(p)·1_{p|w}−1, and inclusion-exclusion in the true free box is
dual to coprime coefficients in the complementary degree box. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PrimitiveCoordinateEnergy

open Polynomial Finset OddTwin
open OddTwin.OrthogonalPrimeSieve OddTwin.DiagonalPrimeSieveMass
open OddTwin.ConditionalSmoothingBox OddTwin.AsymmetricRough
open OddTwin.Certs.Quadrature.OrderedUnion.Empirical.ConditionalCoordinateEnergy
open scoped BigOperators Classical
noncomputable section

variable (F : Type*) [Field F] [Fintype F]

abbrev dsum (S : Finset (MonicPrime F)) : ℕ := ∑ p∈S,p.val.natDegree

def divisorBoxEquiv (n : ℕ) (D : F[X]) (hD : D.Monic) :
    V F (n-D.natDegree) ≃ {z : V F n // D∣z.val} where
  toFun z := ⟨⟨D*z.val,(mem_box_mul_iff hD.ne_zero).2 z.2⟩,dvd_mul_right _ _⟩
  invFun z := ⟨z.val.val /ₘ D,by
    have hm := modByMonic_add_div z.val.val D
    rw [(modByMonic_eq_zero_iff_dvd hD).2 z.2,zero_add] at hm
    exact (mem_box_mul_iff hD.ne_zero).1 (by rw [hm]; exact z.val.2)⟩
  left_inv z := Subtype.ext (mul_divByMonic_cancel_left _ hD)
  right_inv z := Subtype.ext (Subtype.ext (by
    have hm := modByMonic_add_div z.val.val D
    rwa [(modByMonic_eq_zero_iff_dvd hD).2 z.2,zero_add] at hm))

/-- Homogeneous divisibility keeps the zero vector in the high product
case; there is exactly one vector when the modulus exceeds the box. -/
theorem divisor_box_bit_sum (n : ℕ) (D : F[X]) (hD : D.Monic) :
    (∑ z : V F n, bit (D∣z.val))=(Fintype.card F:ℝ)^(n-D.natDegree) := by
  unfold bit
  rw [Finset.sum_boole,← Fintype.card_subtype,← Nat.card_eq_fintype_card,
    ← Nat.card_congr (divisorBoxEquiv F n D hD),Nat.card_eq_fintype_card,card_V,Nat.cast_pow]

omit [Fintype F] in
private theorem prod_divisibility_bits (S : Finset (MonicPrime F)) (z : F[X]) :
    (∏ p∈S,bit (p.val∣z))=bit ((∏ p∈S,p.val)∣z) := by
  by_cases hz : ∀ p∈S,p.val∣z
  · rw [show bit ((∏ p∈S,p.val)∣z)=1 from ite_eq_left ((primeSubset_prod_dvd_iff S z).2 hz)]
    exact prod_eq_one (fun p hp=>ite_eq_left (hz p hp))
  · rw [show bit ((∏ p∈S,p.val)∣z)=0 from ite_eq_right (fun hh=>hz ((primeSubset_prod_dvd_iff S z).1 hh))]
    push Not at hz
    obtain ⟨p,hp,hp'⟩ := hz
    exact prod_eq_zero hp (ite_eq_right hp')

private theorem weighted_prod_divisibility_bits (S : Finset (MonicPrime F)) (z : F[X]) :
    (∏ p∈S,(Fintype.card F:ℝ)^p.val.natDegree*bit (p.val∣z))=
      (Fintype.card F:ℝ)^(dsum F S)*bit ((∏ p∈S,p.val)∣z) := by
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_divisibility_bits F]

def primitiveDualCount (n : ℕ) (S : Finset (MonicPrime F)) : ℝ :=
  ∑ z : V F n,if ∀ p∈S,¬p.val∣z.val then 1 else 0

theorem primitive_dual_count_nonneg (n : ℕ) (S : Finset (MonicPrime F)) :
    0≤primitiveDualCount F n S := sum_nonneg (fun _ _=>by split <;> norm_num)

theorem primitive_dual_count_upper (n : ℕ) (S : Finset (MonicPrime F)) :
    primitiveDualCount F n S≤(Fintype.card F:ℝ)^n := by
  calc
    _ ≤ ∑ _z : V F n,(1:ℝ) := sum_le_sum (fun _ _=>by split <;> norm_num)
    _ = _ := by simp [card_V,nsmul_eq_mul]

theorem primitive_dual_count_eq_inclusion_exclusion (n : ℕ) (S : Finset (MonicPrime F)) :
    primitiveDualCount F n S =
      ∑ T∈S.powerset,(-1:ℝ)^T.card*(Fintype.card F:ℝ)^(n-dsum F T) := by
  have hh (z : V F n) :
      (if ∀ p∈S,¬p.val∣z.val then (1:ℝ) else 0) =
        ∏ p∈S,(1-bit (p.val∣z.val)) := by
    by_cases hz : ∀ p∈S,¬p.val∣z.val
    · rw [ite_eq_left hz]
      exact (prod_eq_one (fun p hp=>by simp [bit,hz p hp])).symm
    · rw [ite_eq_right hz]
      push Not at hz
      obtain ⟨p,hp,hp'⟩ := hz
      exact (prod_eq_zero hp (by simp [bit,hp'])).symm
  unfold primitiveDualCount
  have hh' (z : V F n) :
      (if ∀ p∈S,¬p.val∣z.val then (1:ℝ) else 0) =
        ∑ T∈S.powerset,(-1:ℝ)^T.card*bit ((∏ p∈T,p.val)∣z.val) := by
    rw [hh z,prod_sub (fun _=> (1:ℝ)) (fun p : MonicPrime F=>bit (p.val ∣ z.val)) S]
    simp only [prod_const_one,mul_one,prod_divisibility_bits F]
  simp_rw [hh']
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [← mul_sum,divisor_box_bit_sum F n _ (monic_prod_of_monic T _ (fun p _=>p.2.1)),
    natDegree_prod_of_monic T _ (fun p _=>p.2.1)]

/-- Actual direction autocorrelation factor; all local factors here are
unshared primitive linear quadratic signs in their respective fields. -/
def localDirectionProduct (S : Finset (MonicPrime F)) (w : F[X]) : ℝ :=
  ∏ p∈S,((Fintype.card F:ℝ)^p.val.natDegree*bit (p.val∣w)-1)

set_option maxHeartbeats 850000 in
/-- Exact net directional mass of a genuine squarefree primitive
denominator. Complementing the selected prime set gives the full
dual coefficient count, not a triangle bound over directions. -/
theorem primitive_direction_sum_exact (f : ℕ) (S : Finset (MonicPrime F)) :
    (∑ w : V F f,localDirectionProduct F S w.val) =
      (Fintype.card F:ℝ)^f*primitiveDualCount F (dsum F S-f) S := by
  let q := (Fintype.card F:ℝ)
  have hh (w : V F f) :
      localDirectionProduct F S w.val =
        ∑ T∈S.powerset,(-1:ℝ)^T.card*q^(dsum F (S\T))*bit ((∏ p∈S\T,p.val)∣w.val) := by
    unfold localDirectionProduct
    rw [prod_sub _ (fun _=>(1:ℝ)),show q=(Fintype.card F:ℝ) from rfl]
    simp only [prod_const_one,mul_one,weighted_prod_divisibility_bits F,mul_assoc]
  simp_rw [hh]
  rw [sum_comm,primitive_dual_count_eq_inclusion_exclusion F,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [← mul_sum,divisor_box_bit_sum F f _ (monic_prod_of_monic (S\T) _ (fun p _=>p.2.1)),
    natDegree_prod_of_monic (S\T) _ (fun p _=>p.2.1)]
  have hAdd : dsum F S=dsum F (S\T)+dsum F T :=
    (sum_sdiff (mem_powerset.1 hT)).symm
  have hExpo : dsum F (S\T)+(f-dsum F (S\T))=f+(dsum F S-f-dsum F T) := by omega
  change ((-1:ℝ)^T.card*q^(dsum F (S\T)))*q^(f-dsum F (S\T)) =
    q^f*((-1:ℝ)^T.card*q^(dsum F S-f-dsum F T))
  rw [mul_assoc,← pow_add,hExpo,pow_add]
  ring

/-- Divide the exact coprime-dual count by the true complete-period
cardinality: the active conditional variance spends at most q^-f. -/
theorem primitive_direction_normalized_upper (f : ℕ) (S : Finset (MonicPrime F))
    (hf : f≤dsum F S) :
    (∑ w : V F f,localDirectionProduct F S w.val)/
      ((Fintype.card F:ℝ)^f*(Fintype.card F:ℝ)^(dsum F S)) ≤
    1/(Fintype.card F:ℝ)^f := by
  let q := (Fintype.card F:ℝ)
  have hq : q≠0 := by dsimp [q]; positivity
  rw [primitive_direction_sum_exact F]
  change (q^f*primitiveDualCount F (dsum F S-f) S)/(q^f*q^(dsum F S))≤1/q^f
  calc
    _ = primitiveDualCount F (dsum F S-f) S/q^(dsum F S) := by field_simp [hq]
    _ ≤ q^(dsum F S-f)/q^(dsum F S) := div_le_div_of_nonneg_right
      (primitive_dual_count_upper F _ _) (by positivity)
    _ = _ := by
      have he : q^(dsum F S)=q^(dsum F S-f)*q^f := by rw [←pow_add,Nat.sub_add_cancel hf]
      rw [he]
      field_simp [hq]

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PrimitiveCoordinateEnergy

