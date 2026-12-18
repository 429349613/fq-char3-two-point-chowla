module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! Exact outward rounding checks. The typed fractions describe witness
prices; grid coverage and agreement with the source are separate obligations. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature

def ceilDiv (n d : ℤ) : ℤ := -(-n / d)

def ceilingCheck (n d w : ℤ) : Bool := decide (0 < d ∧ n ≤ w * d)

theorem ceilingCheck_sound {n d w : ℤ} (h : ceilingCheck n d w = true) :
    (n : ℚ) / (d : ℚ) ≤ (w : ℚ) := by
  unfold ceilingCheck at h
  obtain ⟨hd, hnd⟩ := of_decide_eq_true h
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  exact (div_le_iff₀ hdq).2 (by exact_mod_cast hnd)

theorem sum_of_checked_ceilings (cs : List (ℤ × ℤ × ℤ))
    (h : cs.all (fun (n,d,w) => ceilingCheck n d w) = true) :
    (cs.map (fun (n,d,_) => (n : ℚ) / (d : ℚ))).sum ≤
      (((cs.map (fun (_,_,w) => w)).sum : ℤ) : ℚ) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨n,d,w⟩ := c
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    exact add_le_add (ceilingCheck_sound h.1) (ih h.2)

def polynomialNum (unit dx dy maxK br : ℤ) : ℤ := 142 * dx * unit * maxK * br * dy
def polynomialDen (Q x y d dd : ℤ) : ℤ := 45 * Q * d ^ 2 * x * d * dd * y
def logarithmicDen (Q x y d L : ℤ) : ℤ := 45 * Q * d ^ 2 * x * L * y

def cornerNumerator (Q D aQ bQ u v pu pv : ℤ) : ℤ :=
  3 * Q * u * v - 3 * aQ * D * (u + v) + 3 * bQ * D ^ 2 -
    (3 * v - D) * pu - (3 * u - D) * pv

theorem corner_scale (Q D aQ bQ u v pu pv : ℤ) (hQ : 0 < Q) (hD : 0 < D) :
    let t : ℚ := (u : ℚ) / D
    let s : ℚ := (v : ℚ) / D
    let a : ℚ := (aQ : ℚ) / Q
    let b : ℚ := (bQ : ℚ) / Q
    let p : ℚ := (pu : ℚ) / ((Q : ℚ) * D)
    let q : ℚ := (pv : ℚ) / ((Q : ℚ) * D)
    t*s-a*(t+s)+b-(s-1/3)*p-(t-1/3)*q =
      (cornerNumerator Q D aQ bQ u v pu pv : ℚ) / (3 * Q * (D : ℚ)^2) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ)
  simp only [cornerNumerator, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  field_simp

end OddTwin.Certs.Quadrature
