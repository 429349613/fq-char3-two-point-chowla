module

public import OddTwin.Core.CartierActiveSlotNoLogCollision
public import OddTwin.Core.CartierCoordinateShortWeight
import Mathlib.Tactic

/-!
# Two genuine short prime blocks and the logarithmic character test

The ordinary product anchor is fixed on block pairs whose own finite
and leading data are fixed. The remaining logarithmic phase is a
multiplicative unit-truncated character of the actual polynomial
product. The exact finite sums therefore factor into two true prime
progression sums and one anchored residual sum. Bounds on the prime
progression sums themselves are explicit inputs, not consequences of
the unconditional prime counts.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierSmoothPrimeSlots (usablePrimes mem_usablePrimes_iff)
open OddTwin.CartierExactSourceSlice (mem_box_mul_iff)
open OddTwin.CartierCoordinateShortWeight (actualShortAnchor actualShortAnchor_congr)
open OddTwin.CartierActiveSlotNoLogCollision (exists_reduced_log_class_of_unit)

noncomputable section

namespace OddTwin.CartierTwoSlotLogProgressionReduction

variable {F : Type*} [Field F]

/-- The actual log phase modulo B on units, and zero on nonunits.
The choice of reduced class is immaterial for the periodic characters
used below. -/
def logPhase (B : F[X]) (hB : B.Monic) (ψ : AddChar F[X] ℂ) (K : F[X]) : ℂ :=
  if hu : IsCoprime B K then ψ (Classical.choose (exists_reduced_log_class_of_unit hB hu)).val else 0

/-- Evaluate the phase from any representative of the actual log
class, reduced or not. -/
theorem logPhase_eq_of_residue {B K c : F[X]} (hB : B.Monic) (ψ : AddChar F[X] ℂ)
    (hψ : ∀ x : F[X], B ∣ x → ψ x=1)
    (hu : IsCoprime B K) (hc : B ∣ K.derivative-c*K) :
    logPhase B hB ψ K = ψ c := by
  let d := Classical.choose (exists_reduced_log_class_of_unit hB hu)
  have hd := Classical.choose_spec (exists_reduced_log_class_of_unit hB hu)
  have hm : B ∣ K*(c-d.val) := by
    convert dvd_sub hd hc using 1
    ring
  have hv := hu.dvd_of_dvd_mul_left hm
  rw [logPhase, dite_eq_left hu]
  change ψ d.val = ψ c
  rw [show c=d.val+(c-d.val) by ring, ψ.map_add_eq_mul, hψ _ hv, mul_one]

private theorem log_residue_mul {B K L c d : F[X]} (hc : B ∣ K.derivative-c*K)
    (hd : B ∣ L.derivative-d*L) : B ∣ (K*L).derivative-(c+d)*(K*L) := by
  convert dvd_add (dvd_mul_of_dvd_left hc L) (dvd_mul_of_dvd_right hd K) using 1
  simp only [derivative_mul]
  ring

/-- The true phase of a product factors, including the actual unit
indicator on the denominator. -/
theorem logPhase_mul {B : F[X]} (hB : B.Monic) (ψ : AddChar F[X] ℂ)
    (hψ : ∀ x : F[X], B ∣ x → ψ x=1) (K L : F[X]) :
    logPhase B hB ψ (K*L) = logPhase B hB ψ K * logPhase B hB ψ L := by
  by_cases hK : IsCoprime B K
  · by_cases hL : IsCoprime B L
    · obtain ⟨c,hc⟩ := exists_reduced_log_class_of_unit hB hK
      obtain ⟨d,hd⟩ := exists_reduced_log_class_of_unit hB hL
      rw [logPhase_eq_of_residue hB ψ hψ (hK.mul_right hL) (log_residue_mul hc hd),
        logPhase_eq_of_residue hB ψ hψ hK hc, logPhase_eq_of_residue hB ψ hψ hL hd,
        ψ.map_add_eq_mul]
    · have hn : ¬ IsCoprime B (K*L) := fun h => hL (IsCoprime.mul_right_iff.mp h).2
      simp [logPhase, hn, hK, hL]
  · have hn : ¬ IsCoprime B (K*L) := fun h => hK (IsCoprime.mul_right_iff.mp h).1
    simp [logPhase, hn, hK]

/-- Modulus at most one for a bounded periodic character with the
true unit truncation. -/
theorem norm_logPhase_le {B : F[X]} (hB : B.Monic) (ψ : AddChar F[X] ℂ)
    (hψnorm : ∀ x, ‖ψ x‖≤1) (K : F[X]) : ‖logPhase B hB ψ K‖≤1 := by
  by_cases hK : IsCoprime B K
  · rw [logPhase, dite_eq_left hK]
    exact hψnorm _
  · simp [logPhase,hK]

section Blocks

variable [Fintype F]

/-- A genuine degree slot together with its actual short finite
and leading-place projections. -/
def shortPrimeBlock (E I : F[X]) {d : ℕ} (P₀ : M F d) (top : ℕ) : Finset F[X] :=
  (usablePrimes E d).filter fun P => I ∣ P-P₀.val ∧ P-P₀.val ∈ V F (d-top)

omit [Fintype F] in
/-- The literal monic product anchors are unchanged within either
fixed short prime block, for every monic residual of the specified
degree. In particular the residual condition may be fixed before
summing over the actual prime progressions. -/
theorem twoSlot_anchor_iff_of_blocks {l d e r top : ℕ} (X : M F l) (K₀ : M F (l+(d+e+r)))
    (P₀ P : M F d) (Q₀ Q : M F e) (Z : M F r) {I : F[X]}
    (htd : top ≤ d) (hte : top ≤ e)
    (hp : I ∣ P.val-P₀.val) (hpt : P.val-P₀.val ∈ V F (d-top))
    (hq : I ∣ Q.val-Q₀.val) (hqt : Q.val-Q₀.val ∈ V F (e-top)) :
    actualShortAnchor X K₀ I (d+e+r-top) (P.val*Q.val*Z.val) ↔
      actualShortAnchor X K₀ I (d+e+r-top) (P₀.val*Q₀.val*Z.val) := by
  have h1 : Q.val*(P.val-P₀.val) ∈ V F (d+e-top) := by
    have hh := (mem_box_mul_iff Q.property.1.ne_zero _).mpr hpt
    rwa [Q.property.2,show e+(d-top)=d+e-top by omega] at hh
  have h2 : P₀.val*(Q.val-Q₀.val) ∈ V F (d+e-top) := by
    have hh := (mem_box_mul_iff P₀.property.1.ne_zero _).mpr hqt
    rwa [P₀.property.2,show d+(e-top)=d+e-top by omega] at hh
  have h3 : P.val*Q.val-P₀.val*Q₀.val =
      Q.val*(P.val-P₀.val)+P₀.val*(Q.val-Q₀.val) := by ring
  have hv : P.val*Q.val-P₀.val*Q₀.val ∈ V F (d+e-top) := h3 ▸ (V F (d+e-top)).add_mem h1 h2
  have hi : I ∣ P.val*Q.val-P₀.val*Q₀.val := by
    rw [h3]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  have hh := (mem_box_mul_iff Z.property.1.ne_zero (d+e-top)).mpr hv
  rw [Z.property.2,show r+(d+e-top)=d+e+r-top by omega] at hh
  have hdiff : P.val*Q.val*Z.val-P₀.val*Q₀.val*Z.val =
      Z.val*(P.val*Q.val-P₀.val*Q₀.val) := by ring
  exact actualShortAnchor_congr X K₀ (hdiff ▸ dvd_mul_of_dvd_right hi _) (hdiff ▸ hh)

/-- Exact accepted two-slot correlation. The left side uses the
actual product anchors and unit-sensitive log phase on every pair.
The right side isolates the two genuine prime progression sums
and the fixed anchored residual phase. -/
theorem twoSlot_anchored_logPhase_sum {B E I : F[X]} (hB : B.Monic) (ψ : AddChar F[X] ℂ)
    (hψ : ∀ x : F[X], B ∣ x → ψ x=1)
    {l d e r top : ℕ} (X : M F l) (K₀ : M F (l+(d+e+r)))
    (P₀ : M F d) (Q₀ : M F e) (R : Finset (M F r)) (htd : top ≤ d) (hte : top ≤ e) :
    (∑ P ∈ shortPrimeBlock E I P₀ top, ∑ Q ∈ shortPrimeBlock E I Q₀ top, ∑ Z ∈ R,
      if actualShortAnchor X K₀ I (d+e+r-top) (P*Q*Z.val)
        then logPhase B hB ψ (X.val*(P*Q*Z.val)) else 0) =
      logPhase B hB ψ X.val *
      (∑ P ∈ shortPrimeBlock E I P₀ top, logPhase B hB ψ P) *
      (∑ Q ∈ shortPrimeBlock E I Q₀ top, logPhase B hB ψ Q) *
      (∑ Z ∈ R.filter (fun Z => actualShortAnchor X K₀ I (d+e+r-top) (P₀.val*Q₀.val*Z.val)),
        logPhase B hB ψ Z.val) := by
  let SP := shortPrimeBlock E I P₀ top
  let SQ := shortPrimeBlock E I Q₀ top
  let m := d+e+r-top
  let RP (Z : M F r) := actualShortAnchor X K₀ I m (P₀.val*Q₀.val*Z.val)
  let R₁ := R.filter RP
  let L := logPhase B hB ψ
  change (∑ P ∈ SP, ∑ Q ∈ SQ, ∑ Z ∈ R,
      if actualShortAnchor X K₀ I m (P*Q*Z.val) then L (X.val*(P*Q*Z.val)) else 0) =
        L X.val*(∑ P ∈ SP, L P)*(∑ Q ∈ SQ, L Q)*(∑ Z ∈ R₁, L Z.val)
  calc
    _ = ∑ P ∈ SP, ∑ Q ∈ SQ, ∑ Z ∈ R₁, L X.val * L P * L Q * L Z.val := by
      refine Finset.sum_congr rfl fun P hP => Finset.sum_congr rfl fun Q hQ => ?_
      have hp := Finset.mem_filter.mp hP
      have hq := Finset.mem_filter.mp hQ
      have hPm := mem_usablePrimes_iff.mp hp.1
      have hQm := mem_usablePrimes_iff.mp hq.1
      dsimp only [R₁]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Z _ => ?_
      have hm := twoSlot_anchor_iff_of_blocks X K₀ P₀ (⟨P,hPm.1,hPm.2.2.1⟩ : M F d)
        Q₀ (⟨Q,hQm.1,hQm.2.2.1⟩ : M F e) Z htd hte hp.2.1 hp.2.2 hq.2.1 hq.2.2
      change actualShortAnchor X K₀ I m (P*Q*Z.val) ↔ RP Z at hm
      rw [hm]
      split <;> simp only [L, logPhase_mul hB ψ hψ, mul_assoc]
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      calc
        _ = ∑ P ∈ SP, ∑ Z ∈ R₁, ∑ Q ∈ SQ, L X.val*L P*L Q*L Z.val :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ Z ∈ R₁, ∑ P ∈ SP, ∑ Q ∈ SQ, L X.val*L P*L Q*L Z.val :=
          Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Explicit sufficient arithmetic input for the two-slot bound.
Only the two individual *short progression* sums require prime
distribution; the residual contribution is bounded by the true
number of anchored residuals. -/
theorem norm_twoSlot_anchored_logPhase_sum_le {B E I : F[X]} (hB : B.Monic) (ψ : AddChar F[X] ℂ)
    (hψ : ∀ x : F[X], B ∣ x → ψ x=1) (hψnorm : ∀ x, ‖ψ x‖≤1)
    {l d e r top : ℕ} (X : M F l) (K₀ : M F (l+(d+e+r)))
    (P₀ : M F d) (Q₀ : M F e) (R : Finset (M F r)) (htd : top ≤ d) (hte : top ≤ e)
    {εP εQ : ℝ} (hεP : 0 ≤ εP) (hεQ : 0 ≤ εQ)
    (hP : ‖∑ P ∈ shortPrimeBlock E I P₀ top, logPhase B hB ψ P‖ ≤
      εP*(shortPrimeBlock E I P₀ top).card)
    (hQ : ‖∑ Q ∈ shortPrimeBlock E I Q₀ top, logPhase B hB ψ Q‖ ≤
      εQ*(shortPrimeBlock E I Q₀ top).card) :
    ‖∑ P ∈ shortPrimeBlock E I P₀ top, ∑ Q ∈ shortPrimeBlock E I Q₀ top, ∑ Z ∈ R,
      if actualShortAnchor X K₀ I (d+e+r-top) (P*Q*Z.val)
        then logPhase B hB ψ (X.val*(P*Q*Z.val)) else 0‖ ≤
    (εP*(shortPrimeBlock E I P₀ top).card) *
      (εQ*(shortPrimeBlock E I Q₀ top).card) *
      (R.filter (fun Z => actualShortAnchor X K₀ I (d+e+r-top) (P₀.val*Q₀.val*Z.val))).card := by
  let R₁ := R.filter (fun Z => actualShortAnchor X K₀ I (d+e+r-top) (P₀.val*Q₀.val*Z.val))
  have hR : ‖∑ Z ∈ R₁, logPhase B hB ψ Z.val‖ ≤ (R₁.card : ℝ) := by
    calc
      _ ≤ ∑ Z ∈ R₁, ‖logPhase B hB ψ Z.val‖ := norm_sum_le _ _
      _ ≤ ∑ _Z ∈ R₁, (1 : ℝ) := Finset.sum_le_sum fun Z _ => norm_logPhase_le hB ψ hψnorm Z.val
      _ = _ := by simp
  rw [twoSlot_anchored_logPhase_sum hB ψ hψ X K₀ P₀ Q₀ R htd hte]
  simp only [norm_mul]
  have hX := norm_logPhase_le hB ψ hψnorm X.val
  calc
    _ ≤ (1 : ℝ)*(εP*(shortPrimeBlock E I P₀ top).card) *
        (εQ*(shortPrimeBlock E I Q₀ top).card) * (R₁.card : ℝ) := by
      gcongr
    _ = _ := by rw [one_mul]

end Blocks

end OddTwin.CartierTwoSlotLogProgressionReduction
