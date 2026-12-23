import SyzygyNormalization

/- An absolute bound in the weaker printed normalization. It applies
   with arbitrary restrictions on the triples and does not assert the
   stronger relative first moment required by the final Cauchy step. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin.Char3SingleRowAndReflection OddTwin.Char3SingleRowEngine
open PaperThree.Syzygy
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {F : Type*} [Field F] [Fintype F] {m k j e z w d a : ℕ}

def length (w e : ℕ) := (w+e)/3+1

lemma power_sq (q : ℕ) (hq : 3 ≤ q) (j : ℕ) : j^2 ≤ q^j := by
  cases j with
  | zero => simp
  | succ j =>
    cases j with
    | zero => norm_num;omega
    | succ j =>
      induction j with
      | zero => norm_num; nlinarith
      | succ j ih =>
        rw [pow_succ q (j+1+1)]
        refine le_trans ?_ (Nat.mul_le_mul ih hq)
        nlinarith [Nat.zero_le j,Nat.zero_le (j^2)]

theorem printed_general (hz : z = d/3+j) (hw : w+z=d) (ha : 3*a ≤ d)
    (he : e ≤ j) (hj : 0 < j) (hlo : 30*j ≤ d) (hhi : d ≤ j^2)
    (hq : 3 ≤ Fintype.card F) (S : Finset (Event F (length w e) (length z e)))
    (hS : S ⊆ events F (length w e) (length z e))
    (W : Event F (length w e) (length z e) → ℝ)
    (hW : ∀ t ∈ S, |W t| ≤ ((Fintype.card F:ℝ)^j)^2) :
    |∑ t ∈ S, W t| / (Fintype.card F:ℝ)^(w+2*z-a) ≤
      ((Fintype.card F:ℝ)^(2*j))⁻¹ := by
  let m := length w e
  let k := length z e
  let q := (Fintype.card F:ℝ)
  have hq₁ : (1:ℝ) ≤ q := by unfold q;exact_mod_cast (show 1 ≤ Fintype.card F by omega)
  have hq₀ : 0 < q := by linarith
  have hk : k ≤ m := by unfold k m length;omega
  have hkm : m ≤ 2*k := by unfold k m length;omega
  have hs : 2*k+2 ≤ Fintype.card F ^ j :=
    le_trans (show 2*k+2 ≤ d by unfold k length;omega) (hhi.trans (power_sq _ hq j))
  have hj₃ : 3 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num at hhi <;> omega
  have heq : 4*k+m+4+j*2+j+2*j ≤ w+2*z-a := by
    have hw' : 3*m ≤ w+e+3 := by unfold m length;omega
    have hz' : 3*k ≤ z+e+3 := by unfold k length;omega
    omega
  let G (t : Event F m k) := if t ∈ S then |W t| else 0
  have hg (t) (_ : t ∈ events F m k) : G t ≤ (q^j)^2 := by
    unfold G
    split
    · exact hW _ ‹_›
    · positivity
  have hs' : |∑ t ∈ S, W t| ≤ (q^j)^2 * ((q^j)*q^(4*k+m+4)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsum : (∑ t ∈ events F m k, G t) = ∑ t ∈ S, |W t| := by
      rw [show (∑ t ∈ events F m k, G t) =
         ∑ t ∈ (events F m k).filter (· ∈ S), |W t| from (sum_filter ..).symm,
         filter_mem_eq_inter,inter_eq_right.mpr hS]
    rw [←hsum]
    refine (full_bound hk G (sq_nonneg _) hg).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hc := (raw_cost (m:=m) (k:=k) (q:=Fintype.card F) (by omega) hkm).trans
      (Nat.mul_le_mul_right _ hs)
    unfold q
    exact_mod_cast hc
  rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans ?_
  change (q^j)^2 * (q^j*q^(4*k+m+4)) * q^(2*j) ≤ q^(w+2*z-a)
  rw [←pow_mul,←pow_add,←pow_add,←pow_add]
  exact pow_le_pow_right₀ hq₁ (by omega)

#print axioms power_sq
#print axioms printed_general
end PaperThree.Lattice
end
