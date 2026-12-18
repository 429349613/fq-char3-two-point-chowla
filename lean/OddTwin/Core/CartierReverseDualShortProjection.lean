module

public import OddTwin.Core.CartierCoordinateShortWeight
public import OddTwin.Core.CartierTwoSlotLogProgressionReduction
import all OddTwin.Core.CartierUnweightedCompletion
import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Exact ordinary and dual-coordinate short projections

On the genuine complementary logarithmic class, dual Cartier
extraction recovers each Frobenius coordinate. Ordinary differences
modulo M^p thus yield differences modulo M after extraction. The
cutoff of the polynomial part at infinity gives the exact matching
terminal coordinate lengths. The resulting equivalence preserves
actual short masks in the two-slot ordinary progression reduction.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical RatFunc
open OddTwin.CartierExactSourceSlice (incl mem_box_mul_iff)
open OddTwin.CartierWronskian (cartier cartierAddHom cartier_mul_pow)
open OddTwin.CartierUnweightedCompletion (exists_cartier_polynomial_in_box
  cartier_div_denominator_eq_polynomial)
open OddTwin.CartierFactoredAnchors (polarTest)
open OddTwin.CartierCoordinateShortWeight (fromCoordinates actualShortAnchor
  coordinate_difference_short)
open OddTwin.CartierBalancedLogShort (log_mul_zero_derivative_iff)

noncomputable section

namespace OddTwin.CartierReverseDualShortProjection

variable {F : Type*} [Field F]

/-- The paired logarithmic conditions imply the genuine finite
Cartier polar test. Neither input needs to be a unit. -/
theorem polar_of_paired_logs {B U Y c cs : F[X]}
    (hU : B ∣ U.derivative-c*U) (hY : B ∣ Y.derivative-cs*Y)
    (hpair : B ∣ B.derivative*cs-(B.derivative.derivative-c*B.derivative)) :
    B ∣ polarTest B (U*Y) := by
  have h : polarTest B (U*Y) =
      (B.derivative*U)*(Y.derivative-cs*Y)+
      (B.derivative*(U.derivative-c*U)*Y)+
      (B.derivative*cs-(B.derivative.derivative-c*B.derivative))*U*Y := by
    simp only [polarTest,derivative_mul]
    ring
  rw [h]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hY _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hU _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpair _) _)

private theorem log_sub {B c Y Z : F[X]} (hY : B ∣ Y.derivative-c*Y) (hZ : B ∣ Z.derivative-c*Z) :
    B ∣ (Y-Z).derivative-c*(Y-Z) := by
  convert dvd_sub hY hZ using 1
  simp only [derivative_sub]
  ring

theorem divByMonic_mem_difference_box {Q P : F[X]} (hQ : Q.Monic) {m : ℕ} (hP : P ∈ OddTwin.V F m) :
    P /ₘ Q ∈ OddTwin.V F (m-Q.natDegree) := by
  by_cases hq : Q.natDegree < m
  · by_cases hp : P=0
    · simp only [hp,zero_divByMonic,Submodule.zero_mem]
    · have hd := (natDegree_lt_iff_degree_lt hp).mpr (Polynomial.mem_degreeLT.mp hP)
      apply Polynomial.mem_degreeLT.mpr
      apply (degree_le_of_natDegree_le le_rfl).trans_lt
      rw [Nat.cast_lt,natDegree_divByMonic _ hQ]
      omega
  · have h0 : P /ₘ Q=0 := (divByMonic_eq_zero_iff hQ).mpr (by
      rw [degree_eq_natDegree hQ.ne_zero]
      exact (Polynomial.mem_degreeLT.mp hP).trans_le (by exact_mod_cast Nat.le_of_not_gt hq))
    rw [h0]
    exact (V F _).zero_mem

section Extraction

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]

/-- Extracting a dual coordinate imposes a quantitative terminal
cutoff, including the case where the polynomial part is zero. -/
theorem exists_bounded_dual_extraction {B U Y c cs : F[X]} {m : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hU : B ∣ U.derivative-c*U) (hY : B ∣ Y.derivative-cs*Y)
    (hpair : B ∣ B.derivative*cs-(B.derivative.derivative-c*B.derivative))
    (hm : Y ∈ OddTwin.V F m) :
    ∃ A ∈ OddTwin.V F ((U.natDegree+m-2*B.natDegree)/p),
      cartier (p := p) (incl (U*Y)/(incl B)^2) = incl A := by
  have hUY : U*Y ∈ OddTwin.V F (U.natDegree+m) := by
    by_cases h0 : U=0
    · rw [h0,zero_mul]
      exact (V F _).zero_mem
    · exact (mem_box_mul_iff h0 m).mpr hm
  have hd := divByMonic_mem_difference_box (hB.pow 2) hUY
  rw [hB.natDegree_pow] at hd
  obtain ⟨A,hA,hCart⟩ := exists_cartier_polynomial_in_box (p := p) hd
  exact ⟨A,hA,(cartier_div_denominator_eq_polynomial hB hs hb
    (polar_of_paired_logs hU hY hpair)).trans hCart⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Recover one coordinate using its true Cartier-dual partner. -/
theorem cartier_extract_coordinate (B : F[X]) (U V z : ι → F[X])
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) = if i=j then 1 else 0)
    (j : ι) :
    cartier (p := p) (incl (U j*fromCoordinates (p := p) V z)/(incl B)^2) = incl (z j) := by
  have hh := CartierBoundedDotProduct.cartier_factored_sum_eq_dot B U V
    (fun i => if i=j then 1 else 0) z hdual
  simpa only [fromCoordinates,ite_pow,one_pow,zero_pow (Fact.out : Nat.Prime p).ne_zero,
    mul_ite,ite_mul,one_mul,zero_mul,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    using hh

/-- Extract the coordinate of an actual polynomial difference, with
no separate reconstruction of the difference required. -/
theorem cartier_extract_coordinate_difference (B : F[X]) (U V y z : ι → F[X])
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) = if i=j then 1 else 0)
    (j : ι) :
    cartier (p := p)
      (incl (U j*(fromCoordinates (p := p) V y-fromCoordinates (p := p) V z))/(incl B)^2) =
        incl (y j-z j) := by
  rw [mul_sub,map_sub,sub_div]
  change cartierAddHom (p := p) (_-_) = _
  rw [map_sub]
  change cartier (p := p) _-cartier (p := p) _ = _
  rw [cartier_extract_coordinate B U V y hdual j,cartier_extract_coordinate B U V z hdual j,map_sub]

/-- The reverse finite projection on the actual paired class.
The quotient by M^p remains in the logarithmic lattice. -/
theorem coordinate_residue_of_ordinary_residue {B M c cs : F[X]} {U V y z : ι → F[X]}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hBM : IsCoprime B (M^p))
    (hU : ∀ j, B ∣ (U j).derivative-c*U j)
    (hY : B ∣ (fromCoordinates (p := p) V y).derivative-cs*fromCoordinates (p := p) V y)
    (hZ : B ∣ (fromCoordinates (p := p) V z).derivative-cs*fromCoordinates (p := p) V z)
    (hpair : B ∣ B.derivative*cs-(B.derivative.derivative-c*B.derivative))
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) = if i=j then 1 else 0)
    (hResidue : M^p ∣ fromCoordinates (p := p) V y-fromCoordinates (p := p) V z) :
    ∀ j, M ∣ y j-z j := by
  obtain ⟨Q,hQ⟩ := hResidue
  have hI' : (M^p).derivative=0 := by
    rw [derivative_pow,CharP.cast_eq_zero F p,C_0,zero_mul,zero_mul]
  have hL := log_sub hY hZ
  rw [hQ] at hL
  have hcong := (log_mul_zero_derivative_iff hBM hI').mp hL
  intro j
  have hbox : Q ∈ OddTwin.V F (Q.natDegree+1) := Polynomial.mem_degreeLT.mpr
    ((degree_le_of_natDegree_le le_rfl).trans_lt (by exact_mod_cast Nat.lt_succ_self Q.natDegree))
  obtain ⟨A,_,hA⟩ := exists_bounded_dual_extraction (p := p) hB hs hb (hU j) hcong hpair hbox
  have hs := cartier_extract_coordinate_difference B U V y z hdual j
  rw [hQ, show U j*(M^p*Q)=M^p*(U j*Q) by ring, map_mul,map_pow,mul_div_assoc,
    cartier_mul_pow,hA,← map_mul] at hs
  exact ⟨A,(RatFunc.algebraMap_injective F hs).symm⟩

/-- The reverse terminal projection, including the exact integer
shift determined by the degree of each dual test polynomial. -/
theorem coordinate_terminal_of_ordinary_terminal {B c cs : F[X]} {m : ℕ} {U V y z : ι → F[X]}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hU : ∀ j, B ∣ (U j).derivative-c*U j)
    (hY : B ∣ (fromCoordinates (p := p) V y).derivative-cs*fromCoordinates (p := p) V y)
    (hZ : B ∣ (fromCoordinates (p := p) V z).derivative-cs*fromCoordinates (p := p) V z)
    (hpair : B ∣ B.derivative*cs-(B.derivative.derivative-c*B.derivative))
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) = if i=j then 1 else 0)
    (hTop : fromCoordinates (p := p) V y-fromCoordinates (p := p) V z ∈ OddTwin.V F m) :
    ∀ j, y j-z j ∈ OddTwin.V F (((U j).natDegree+m-2*B.natDegree)/p) := by
  intro j
  obtain ⟨A,hA,hE⟩ := exists_bounded_dual_extraction (p := p) hB hs hb
    (hU j) (log_sub hY hZ) hpair hTop
  have hh := (cartier_extract_coordinate_difference B U V y z hdual j).symm.trans hE
  exact (RatFunc.algebraMap_injective F hh).symm ▸ hA

/-- Equality of the actual ordinary short projections is
equivalent to equality of the component projections at the precise
balanced dual cutoffs. No weight or prime distribution is used. -/
theorem ordinary_short_iff_dual_short {B M c cs : F[X]} {m : ℕ} {U V y z : ι → F[X]}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hBM : IsCoprime B (M^p))
    (hU : ∀ j, B ∣ (U j).derivative-c*U j)
    (hY : B ∣ (fromCoordinates (p := p) V y).derivative-cs*fromCoordinates (p := p) V y)
    (hZ : B ∣ (fromCoordinates (p := p) V z).derivative-cs*fromCoordinates (p := p) V z)
    (hpair : B ∣ B.derivative*cs-(B.derivative.derivative-c*B.derivative))
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) = if i=j then 1 else 0)
    (hdegree : ∀ j, (U j).natDegree+(V j).natDegree=2*B.natDegree+p-1) :
    (M^p ∣ fromCoordinates (p := p) V y-fromCoordinates (p := p) V z ∧
      fromCoordinates (p := p) V y-fromCoordinates (p := p) V z ∈ OddTwin.V F m) ↔
    ((∀ j, M ∣ y j-z j) ∧ (∀ j, y j-z j ∈ OddTwin.V F (((U j).natDegree+m-2*B.natDegree)/p))) := by
  constructor
  · exact fun h => ⟨coordinate_residue_of_ordinary_residue hB hs hb hBM hU hY hZ hpair hdual h.1,
      coordinate_terminal_of_ordinary_terminal hB hs hb hU hY hZ hpair hdual h.2⟩
  · rintro ⟨hr,ht⟩
    let cap (j : ι) := ((U j).natDegree+m-2*B.natDegree)/p
    refine coordinate_difference_short cap hr ht (fun j => ?_)
    by_cases h0 : cap j=0
    · exact Or.inl h0
    · right
      have hp := (Fact.out : Nat.Prime p).pos
      have hc₁ : p*(cap j-1)+p=p*cap j := by
        calc
          _ = p*((cap j-1)+1) := by ring
          _ = _ := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
      have hc₂ : p*cap j ≤ (U j).natDegree+m-2*B.natDegree := by
        dsimp only [cap]
        exact Nat.mul_div_le _ _
      have hc₃ : p ≤ p*(cap j) := by omega
      have hd := hdegree j
      change (V j).natDegree+p*(cap j-1)<m
      omega

end Extraction

section TwoSlots

open OddTwin.CartierTwoSlotLogProgressionReduction
  (shortPrimeBlock logPhase norm_twoSlot_anchored_logPhase_sum_le)

variable [Fintype F]

/-- The unit and the true complementary log test are retained
separately from ordinary and coordinate short projections. -/
def unitLogClass (B cs Y : F[X]) : Prop :=
  IsCoprime B Y ∧ B ∣ Y.derivative-cs*Y

/-- The actual short component tests at the exact extraction
cutoffs. -/
def dualShortMask {ι : Type*} (B M : F[X]) (m p : ℕ) (U y z : ι → F[X]) : Prop :=
  (∀ j, M ∣ y j-z j) ∧ (∀ j, y j-z j ∈ OddTwin.V F (((U j).natDegree+m-2*B.natDegree)/p))

omit [Fintype F] in
theorem actualShortAnchor_iff_reference_difference {l h : ℕ}
    (X : OddTwin.M F l) (K₀ : OddTwin.M F (l+h)) {I Y Y₀ : F[X]} {m : ℕ}
    (hK₀ : K₀.val=X.val*Y₀) (hIX : IsCoprime I X.val) :
    actualShortAnchor X K₀ I m Y ↔ I ∣ Y-Y₀ ∧ Y-Y₀ ∈ OddTwin.V F m := by
  unfold actualShortAnchor
  rw [hK₀, ← mul_sub]
  have he := mem_box_mul_iff (y := Y-Y₀) X.property.1.ne_zero m
  rw [X.property.2] at he
  exact and_congr ⟨hIX.dvd_of_dvd_mul_left,fun hd => dvd_mul_of_dvd_right hd _⟩ he

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the actual unit/complementary-log population, summing any
weights against the true short component mask is exactly the
same as summing against the literal ordinary product anchors.
Coordinate reconstruction is needed only on the retained rows. -/
theorem twoSlot_dual_short_log_mask_sum_eq_ordinary
    {B M c cs E : F[X]} {l d e r top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hBM : IsCoprime B (M^p)) (X : OddTwin.M F l) (K₀ : OddTwin.M F (l+(d+e+r)))
    (P₀ : OddTwin.M F d) (Q₀ : OddTwin.M F e) (R : Finset (OddTwin.M F r))
    (U V z : ι → F[X]) (coord : F[X] → F[X] → OddTwin.M F r → ι → F[X])
    (w : F[X] → F[X] → OddTwin.M F r → ℂ)
    (hK₀ : K₀.val=X.val*fromCoordinates (p := p) V z) (hIX : IsCoprime (M^p) X.val)
    (hU : ∀ j, B ∣ (U j).derivative-c*U j)
    (hZ : B ∣ (fromCoordinates (p := p) V z).derivative-cs*fromCoordinates (p := p) V z)
    (hpair : B ∣ B.derivative*cs-(B.derivative.derivative-c*B.derivative))
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) = if i=j then 1 else 0)
    (hdegree : ∀ j, (U j).natDegree+(V j).natDegree=2*B.natDegree+p-1)
    (hcoord : ∀ P ∈ shortPrimeBlock E (M^p) P₀ top, ∀ Q ∈ shortPrimeBlock E (M^p) Q₀ top,
      ∀ Z ∈ R, unitLogClass B cs (P*Q*Z.val) →
        fromCoordinates (p := p) V (coord P Q Z) = P*Q*Z.val) :
    (∑ P ∈ shortPrimeBlock E (M^p) P₀ top, ∑ Q ∈ shortPrimeBlock E (M^p) Q₀ top, ∑ Z ∈ R,
      if unitLogClass B cs (P*Q*Z.val) ∧ dualShortMask B M (d+e+r-top) p U (coord P Q Z) z
        then w P Q Z else 0) =
      ∑ P ∈ shortPrimeBlock E (M^p) P₀ top, ∑ Q ∈ shortPrimeBlock E (M^p) Q₀ top, ∑ Z ∈ R,
      if unitLogClass B cs (P*Q*Z.val) ∧
        actualShortAnchor X K₀ (M^p) (d+e+r-top) (P*Q*Z.val) then w P Q Z else 0 := by
  refine Finset.sum_congr rfl fun P hP => Finset.sum_congr rfl fun Q hQ =>
    Finset.sum_congr rfl fun Z hZR => ?_
  by_cases hlog : unitLogClass B cs (P*Q*Z.val)
  · have hy := hcoord P hP Q hQ Z hZR hlog
    have hY : B ∣ (fromCoordinates (p := p) V (coord P Q Z)).derivative-
        cs*fromCoordinates (p := p) V (coord P Q Z) := by
      rw [hy]
      exact hlog.2
    have hh := ordinary_short_iff_dual_short (m := d+e+r-top) hB hs hb hBM
      hU hY hZ hpair hdual hdegree
    rw [hy] at hh
    exact if_congr (and_congr Iff.rfl ((actualShortAnchor_iff_reference_difference X K₀ hK₀ hIX).trans hh).symm)
      rfl rfl
  · simp [hlog]

end TwoSlots

section Progression

open OddTwin.CartierTwoSlotLogProgressionReduction
  (shortPrimeBlock logPhase norm_twoSlot_anchored_logPhase_sum_le)

variable [Fintype F] {κ : Type*} [Fintype κ]

/-- The ordinary short-block estimate for any displayed finite
log-Fourier expansion of the actual weighted mask. This isolates
the true two prime progression inputs character by character. -/
theorem ordinary_twoSlot_anchored_weight_bound
    {B E I : F[X]} (hB : B.Monic) (ψ : κ → AddChar F[X] ℂ) (γ : κ → ℂ)
    (hψ : ∀ j, ∀ x : F[X], B ∣ x → ψ j x=1)
    (hψnorm : ∀ j, ∀ x, ‖ψ j x‖≤1)
    {l d e r top : ℕ} (X : OddTwin.M F l) (K₀ : OddTwin.M F (l+(d+e+r)))
    (P₀ : OddTwin.M F d) (Q₀ : OddTwin.M F e) (R : Finset (OddTwin.M F r)) (htd : top ≤ d) (hte : top ≤ e)
    (w : F[X] → F[X] → OddTwin.M F r → ℂ)
    (hw : ∀ P ∈ shortPrimeBlock E I P₀ top, ∀ Q ∈ shortPrimeBlock E I Q₀ top, ∀ Z ∈ R,
      w P Q Z = ∑ j, γ j * logPhase B hB (ψ j) (X.val*(P*Q*Z.val)))
    (εP εQ : κ → ℝ) (heP : ∀ j, 0 ≤ εP j) (heQ : ∀ j, 0 ≤ εQ j)
    (hP : ∀ j, ‖∑ P ∈ shortPrimeBlock E I P₀ top, logPhase B hB (ψ j) P‖ ≤
      εP j*(shortPrimeBlock E I P₀ top).card)
    (hQ : ∀ j, ‖∑ Q ∈ shortPrimeBlock E I Q₀ top, logPhase B hB (ψ j) Q‖ ≤
      εQ j*(shortPrimeBlock E I Q₀ top).card) :
    ‖∑ P ∈ shortPrimeBlock E I P₀ top, ∑ Q ∈ shortPrimeBlock E I Q₀ top, ∑ Z ∈ R,
      if actualShortAnchor X K₀ I (d+e+r-top) (P*Q*Z.val) then w P Q Z else 0‖ ≤
      ∑ j, ‖γ j‖ * ((εP j*(shortPrimeBlock E I P₀ top).card) *
        (εQ j*(shortPrimeBlock E I Q₀ top).card) *
        (R.filter (fun Z => actualShortAnchor X K₀ I (d+e+r-top) (P₀.val*Q₀.val*Z.val))).card) := by
  let A := shortPrimeBlock E I P₀ top
  let C := shortPrimeBlock E I Q₀ top
  let mask (P Q : F[X]) (Z : OddTwin.M F r) := actualShortAnchor X K₀ I (d+e+r-top) (P*Q*Z.val)
  let t (j : κ) (P Q : F[X]) (Z : OddTwin.M F r) : ℂ :=
    if mask P Q Z then logPhase B hB (ψ j) (X.val*(P*Q*Z.val)) else 0
  have hsum :
      (∑ P ∈ A, ∑ Q ∈ C, ∑ Z ∈ R, if mask P Q Z then w P Q Z else 0) =
        ∑ j, γ j*(∑ P ∈ A, ∑ Q ∈ C, ∑ Z ∈ R, t j P Q Z) := by
    calc
      _ = ∑ P ∈ A, ∑ Q ∈ C, ∑ Z ∈ R, ∑ j, γ j*t j P Q Z := by
        refine Finset.sum_congr rfl fun P hPa => Finset.sum_congr rfl fun Q hQa =>
          Finset.sum_congr rfl fun Z hZa => ?_
        by_cases hM : mask P Q Z
        · simp only [hM,ite_true,t,hw P hPa Q hQa Z hZa]
        · simp only [hM,ite_false,t,mul_zero,Finset.sum_const_zero]
      _ = ∑ P ∈ A, ∑ Q ∈ C, ∑ j, ∑ Z ∈ R, γ j*t j P Q Z :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ P ∈ A, ∑ j, ∑ Q ∈ C, ∑ Z ∈ R, γ j*t j P Q Z :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ P ∈ A, ∑ Q ∈ C, ∑ Z ∈ R, γ j*t j P Q Z := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  change ‖∑ P ∈ A, ∑ Q ∈ C, ∑ Z ∈ R, if mask P Q Z then w P Q Z else 0‖ ≤ _
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_twoSlot_anchored_logPhase_sum_le hB (ψ j) (hψ j) (hψnorm j)
      X K₀ P₀ Q₀ R htd hte (heP j) (heQ j) (hP j) (hQ j)) (norm_nonneg _)

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional progression bound for the actual terminal/residue
coordinate mask. The only arithmetic assumptions on the two prime
blocks are their individual true progression bounds and the
displayed Fourier expansion of the real unit/log-filtered weight.
The ordinary-to-coordinate transfer is lossless. -/
theorem twoSlot_dual_short_weight_bound_of_progressions
    {B M c cs E : F[X]} {l d e r top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hBM : IsCoprime B (M^p)) (X : OddTwin.M F l) (K₀ : OddTwin.M F (l+(d+e+r)))
    (P₀ : OddTwin.M F d) (Q₀ : OddTwin.M F e) (R : Finset (OddTwin.M F r))
    (htd : top ≤ d) (hte : top ≤ e)
    (U V z : ι → F[X]) (coord : F[X] → F[X] → OddTwin.M F r → ι → F[X])
    (w : F[X] → F[X] → OddTwin.M F r → ℂ)
    (hK₀ : K₀.val=X.val*fromCoordinates (p := p) V z) (hIX : IsCoprime (M^p) X.val)
    (hU : ∀ j, B ∣ (U j).derivative-c*U j)
    (hZ : B ∣ (fromCoordinates (p := p) V z).derivative-cs*fromCoordinates (p := p) V z)
    (hpair : B ∣ B.derivative*cs-(B.derivative.derivative-c*B.derivative))
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) = if i=j then 1 else 0)
    (hdegree : ∀ j, (U j).natDegree+(V j).natDegree=2*B.natDegree+p-1)
    (hcoord : ∀ P ∈ shortPrimeBlock E (M^p) P₀ top, ∀ Q ∈ shortPrimeBlock E (M^p) Q₀ top,
      ∀ Z ∈ R, unitLogClass B cs (P*Q*Z.val) →
        fromCoordinates (p := p) V (coord P Q Z) = P*Q*Z.val)
    (ψ : κ → AddChar F[X] ℂ) (γ : κ → ℂ)
    (hψ : ∀ j, ∀ t : F[X], B ∣ t → ψ j t=1) (hψnorm : ∀ j, ∀ t, ‖ψ j t‖≤1)
    (hw : ∀ P ∈ shortPrimeBlock E (M^p) P₀ top, ∀ Q ∈ shortPrimeBlock E (M^p) Q₀ top, ∀ Z ∈ R,
      (if unitLogClass B cs (P*Q*Z.val) then w P Q Z else 0) =
        ∑ j, γ j * logPhase B hB (ψ j) (X.val*(P*Q*Z.val)))
    (εP εQ : κ → ℝ) (heP : ∀ j, 0 ≤ εP j) (heQ : ∀ j, 0 ≤ εQ j)
    (hP : ∀ j, ‖∑ P ∈ shortPrimeBlock E (M^p) P₀ top, logPhase B hB (ψ j) P‖ ≤
      εP j*(shortPrimeBlock E (M^p) P₀ top).card)
    (hQ : ∀ j, ‖∑ Q ∈ shortPrimeBlock E (M^p) Q₀ top, logPhase B hB (ψ j) Q‖ ≤
      εQ j*(shortPrimeBlock E (M^p) Q₀ top).card) :
    ‖∑ P ∈ shortPrimeBlock E (M^p) P₀ top, ∑ Q ∈ shortPrimeBlock E (M^p) Q₀ top, ∑ Z ∈ R,
      if unitLogClass B cs (P*Q*Z.val) ∧ dualShortMask B M (d+e+r-top) p U (coord P Q Z) z
        then w P Q Z else 0‖ ≤
      ∑ j, ‖γ j‖ * ((εP j*(shortPrimeBlock E (M^p) P₀ top).card) *
        (εQ j*(shortPrimeBlock E (M^p) Q₀ top).card) *
        (R.filter (fun Z => actualShortAnchor X K₀ (M^p) (d+e+r-top) (P₀.val*Q₀.val*Z.val))).card) := by
  rw [twoSlot_dual_short_log_mask_sum_eq_ordinary hB hs hb hBM X K₀ P₀ Q₀ R U V z coord w
    hK₀ hIX hU hZ hpair hdual hdegree hcoord]
  let W (P Q : F[X]) (Z : OddTwin.M F r) :=
    if unitLogClass B cs (P*Q*Z.val) then w P Q Z else 0
  have hh :
      (∑ P ∈ shortPrimeBlock E (M^p) P₀ top, ∑ Q ∈ shortPrimeBlock E (M^p) Q₀ top, ∑ Z ∈ R,
        if unitLogClass B cs (P*Q*Z.val) ∧ actualShortAnchor X K₀ (M^p) (d+e+r-top) (P*Q*Z.val)
          then w P Q Z else 0) =
      ∑ P ∈ shortPrimeBlock E (M^p) P₀ top, ∑ Q ∈ shortPrimeBlock E (M^p) Q₀ top, ∑ Z ∈ R,
        if actualShortAnchor X K₀ (M^p) (d+e+r-top) (P*Q*Z.val) then W P Q Z else 0 := by
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ =>
      Finset.sum_congr rfl fun Z _ => ?_
    by_cases h₁ : unitLogClass B cs (P*Q*Z.val) <;>
      by_cases h₂ : actualShortAnchor X K₀ (M^p) (d+e+r-top) (P*Q*Z.val) <;>
      simp [W,h₁,h₂]
  rw [hh]
  exact ordinary_twoSlot_anchored_weight_bound hB ψ γ hψ hψnorm X K₀ P₀ Q₀ R htd hte W hw
    εP εQ heP heQ hP hQ

end Progression

end OddTwin.CartierReverseDualShortProjection

