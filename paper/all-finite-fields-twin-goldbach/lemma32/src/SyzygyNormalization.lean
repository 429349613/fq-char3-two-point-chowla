import SyzygyMoment

/-! Audit both normalizations in Lemma 3.2. The printed second moment and
the size required in the final Cauchy inequality have different exponents. -/
open scoped Classical Polynomial
open Polynomial OddTwin OddTwin.Char3SingleRowAndReflection OddTwin.Char3SingleRowEngine Finset
noncomputable section
namespace PaperThree.Syzygy
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
variable {F : Type*} [Field F] [Fintype F] {m k j q : ℕ}

theorem raw_cost (hq : 1 ≤ q) (hm : m ≤ 2*k) :
    cost q m k m ≤ (2*k+2)*q^(4*k+m+4) := by
  have ha : q^(2*m+2*k+3) ≤ q^(4*k+m+4) := pow_le_pow_right₀ hq (by omega)
  have hb : q^(3*m) ≤ q^(4*k+m+4) := pow_le_pow_right₀ hq (by omega)
  unfold cost
  have hc := Nat.mul_le_mul_left (2*k) ha
  exact (Nat.add_le_add (Nat.add_le_add hc hb) le_rfl).trans_eq (by ring)

theorem low_cost (hq : 1 ≤ q) (hkm : k ≤ m) (hj : 2*k=m+j) :
    cost q m k (2*k-2*j) ≤ (2*k+2)*q^(2*m+2*k+4) := by
  have ha : q^(2*m+2*k+3) ≤ q^(2*m+2*k+4) := pow_le_pow_right₀ hq (by omega)
  have hb : q^(3*m) ≤ q^(2*m+2*k+4) := pow_le_pow_right₀ hq (by omega)
  unfold cost
  have hc := Nat.mul_le_mul_left (2*k) ha
  rw [show 4*k+(2*k-2*j)+4=2*m+2*k+4 by omega]
  exact (Nat.add_le_add (Nat.add_le_add hc hb) le_rfl).trans_eq (by ring)

theorem printed (hkm : k ≤ m) (hj : 2*k=m+j)
    (W : Event F m k → ℝ) {B : ℝ} (hW : ∀ t ∈ events F m k, W t ≤ B^2) :
    let q := (Fintype.card F:ℝ)
    (∑ t ∈ events F m k,W t) / q^(3*m+2*(3*k)-(m+k)) ≤
      B^2*(2*k+2)*q^4 / q^(j+(2*m-k)) := by
  intro q
  have hq : 0 < q := by unfold q;positivity
  have h := full_bound hkm W (sq_nonneg B) hW
  have hf : 1 ≤ Fintype.card F := Fintype.card_pos
  have hs : (∑ t ∈ events F m k, W t) ≤ B^2*((2*k+2)*q^(4*k+m+4)) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold q
    exact_mod_cast raw_cost hf (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
  calc
    _ = B^2*(2*k+2)*q^((4*k+m+4)+(j+(2*m-k))) := by rw [pow_add]; ring
    _ = _ := by rw [show (4*k+m+4)+(j+(2*m-k))=4+(3*m+2*(3*k)-(m+k)) by omega,pow_add];ring

theorem L1_of_corrected (hj : 2*k=m+j)
    (X : Finset (TripleBox F m)) (T : TripleBox F m → ℝ)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : (∑ x ∈ X, (T x)^2) ≤ (Fintype.card F:ℝ)^(2*(3*k)-j)*ε^2) :
    (∑ x ∈ X, |T x|) ≤ (Fintype.card F:ℝ)^(3*m+3*k-(m+k))*ε := by
  have hc : (X.card:ℝ) ≤ (Fintype.card F:ℝ)^(3*m) := by
    exact_mod_cast (card_le_univ X).trans_eq (card_tripleBox m)
  have hz := sq_sum_le_card_mul_sum_sq (s:=X) (f:=fun x => |T x|)
  simp only [sq_abs] at hz
  have hh := hz.trans (mul_le_mul hc h (sum_nonneg fun i _ => sq_nonneg _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans_eq ?_
  rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,
    show 3*m+(2*(3*k)-j)=(3*m+3*k-(m+k))*2 by omega]

end PaperThree.Syzygy
end
#print axioms PaperThree.Syzygy.printed
#print axioms PaperThree.Syzygy.L1_of_corrected
