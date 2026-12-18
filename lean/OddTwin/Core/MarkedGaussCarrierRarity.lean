module

public import OddTwin.Core.SquareSupportDegreeCount
public import OddTwin.Core.MarkedPeriodCapacity
public import OddTwin.Core.IncompleteLinearGauss

import Mathlib.Tactic

/-!
# An all-factor single-period Gauss cover is sparse

A degree-budgeted carrier contains the full prime support of a single
moving Wronskian. Count all carriers and all bounded-degree polynomials
they support, then use exact separable-differential fibers. This does
not assert cancellation on the complement or on odd-support-only
variants that delete even powers before forming the carrier.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical
open OddTwin.TwoCopySquareSupport (SupportedBox)
open OddTwin.SquareSupportDegreeCount (card_supportedBox_le_elementary)
open OddTwin.TwoCopyCollisionCount (cofactorDifferential cofactorDifferential_add
  kernelLength fibreEquivKernel card_kernel_box movingWronskian movingWronskian_eq)
open OddTwin.TwoCopyDerivativeExceptional (numFrobSlots)

namespace OddTwin.MarkedGaussCarrierRarity

@[expose] public section

noncomputable section

variable {F : Type*} [Field F]

/-- A nonzero carrier of bounded degree contains all irreducible factors. -/
def HasCarrier (W : F[X]) (R : ℕ) : Prop :=
  ∃ K : F[X], K ≠ 0 ∧ K.natDegree ≤ R ∧ ∀ P, Irreducible P → P ∣ W → P ∣ K

/-- The genuine single-period cover may be a very generous overcount:
only the first Wronskian must be covered and the active prime need not
be simple, unshared, or coprime to the period. -/
def HasSingleGaussCover (W : F[X]) (g margin : ℕ) : Prop :=
  ∃ P M : F[X], P.Monic ∧ M.Monic ∧
    P.natDegree + M.natDegree + margin ≤ 2*g ∧
    ∀ Q ∈ (normalizedFactors W).toFinset, Q ≠ P → Q ∣ M

theorem hasCarrier_of_singleGaussCover {W : F[X]} {g d : ℕ}
    (hW : W ≠ 0) (h : HasSingleGaussCover W g d) :
    HasCarrier W (2*g-d) := by
  rcases h with ⟨P,M,hP,hM,hdeg,hcover⟩
  have he := hP.natDegree_mul hM
  refine ⟨P*M,(hP.mul hM).ne_zero, by rw [he]; omega, ?_⟩
  intro Q hi hQ
  obtain ⟨S,hS,hAssoc⟩ := exists_mem_normalizedFactors_of_dvd hW hi hQ
  apply hAssoc.dvd.trans
  by_cases hs : S = P
  · exact hs ▸ dvd_mul_right P M
  · exact (hcover S (Multiset.mem_toFinset.mpr hS) hs).trans (dvd_mul_left M P)

theorem cofactorDifferential_anchored {D K x₀ x : F[X]} (hK : K.derivative = 0) :
    cofactorDifferential D (x₀+K*x) = cofactorDifferential D x₀ + K*cofactorDifferential D x := by
  simp only [cofactorDifferential,derivative_add,derivative_mul,hK,zero_mul,zero_add]
  ring

theorem movingWronskian_anchored {D G C₀ K x₀ x : F[X]} (hK : K.derivative = 0) :
    movingWronskian D G C₀ (x₀+K*x) =
      movingWronskian D G C₀ x₀ + (G^2*K)*cofactorDifferential D x := by
  rw [movingWronskian_eq,movingWronskian_eq,cofactorDifferential_anchored hK]
  ring

variable [Fintype F]

def supportEnvelope (q N R r : ℕ) : ℕ :=
  q * (N+1) ^ (∑ d : Fin (r+1), q^d.val) * 2^(R/(r+1)+N/(r+1))

def rowCarrierBudget (q g N R r : ℕ) : ℕ :=
  q^(R+1) * (supportEnvelope q N R r * q^g)

/-- Each nonempty fibre of a polynomial multiple of the separable
differential has exactly the original kernel cardinality. -/
theorem card_scaled_differential_fiber_le {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D A B W : F[X]} (hD : D.Separable) (hB : B ≠ 0) :
    Nat.card {x : V F m // A+B*cofactorDifferential D x.val = W} ≤
      (Fintype.card F)^kernelLength p m D.natDegree := by
  classical
  by_cases h : Nonempty {x : V F m // A+B*cofactorDifferential D x.val = W}
  · let x₀ := h.some
    have he (x : V F m) :
        A+B*cofactorDifferential D x.val = W ↔ cofactorDifferential D x.val =
          cofactorDifferential D x₀.val.val := by
      constructor
      · intro hx
        exact mul_left_cancel₀ hB (add_left_cancel (hx.trans x₀.property.symm))
      · intro hx
        rw [hx]
        exact x₀.property
    rw [Nat.card_congr (Equiv.subtypeEquivRight he),
      Nat.card_congr (fibreEquivKernel D (cofactorDifferential D x₀.val.val) x₀.val rfl),
      card_kernel_box hp D hD]
  · rw [Finite.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)]
    exact Nat.zero_le _

/-- Sum over all degree-capped carriers and the polynomials they support.
In particular, no choice of a carrier as a function of the row can
evade the bound. -/
theorem card_scaled_differential_carrier_le {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D A B : F[X]} (hD : D.Separable) (hB : B ≠ 0)
    (N R r : ℕ) (hW : ∀ x : V F m, (A+B*cofactorDifferential D x.val).natDegree ≤ N) :
    Nat.card {x : V F m // HasCarrier (A+B*cofactorDifferential D x.val) R} ≤
      rowCarrierBudget (Fintype.card F) (kernelLength p m D.natDegree) N R r := by
  classical
  let q := Fintype.card F
  let g := kernelLength p m D.natDegree
  let f (x : V F m) := A+B*cofactorDifferential D x.val
  let C := {K : V F (R+1) // K.val ≠ 0}
  let T (K : C) := SupportedBox F K.val.val (N+1)
  let U (K : C) (W : T K) := {x : V F m // f x = W.val.val}
  let X := {x : V F m // HasCarrier (f x) R}
  let Cpick (x : X) : C := ⟨⟨x.property.choose,
    Polynomial.mem_degreeLT.mpr ((degree_le_of_natDegree_le x.property.choose_spec.2.1).trans_lt
      (by exact_mod_cast Nat.lt_succ_self R))⟩,x.property.choose_spec.1⟩
  let Tpick (x : X) : T (Cpick x) := ⟨⟨f x.val,
    Polynomial.mem_degreeLT.mpr ((degree_le_of_natDegree_le (hW x.val)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self N))⟩,x.property.choose_spec.2.2⟩
  let code (x : X) : Σ K : C, Σ W : T K, U K W :=
    ⟨Cpick x,Tpick x,⟨x.val,rfl⟩⟩
  have hcode : Function.Injective code := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Σ K : C, Σ W : T K, U K W => z.2.2.val) he)
  have hC : Nat.card C ≤ q^(R+1) := by
    have hc := Nat.card_le_card_of_injective (fun K : C => K.val) Subtype.val_injective
    rwa [Nat.card_eq_fintype_card (α := V F (R+1)),card_V] at hc
  have hT (K : C) : Nat.card (T K) ≤ supportEnvelope q N R r := by
    have hK : K.val.val.natDegree ≤ R := by
      have hd := Polynomial.mem_degreeLT.mp K.val.property
      rw [degree_eq_natDegree K.property] at hd
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hd)
    refine (card_supportedBox_le_elementary K.property N r).trans ?_
    unfold supportEnvelope q
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (Nat.div_le_div_right hK) _))
  have hU (K : C) (W : T K) : Nat.card (U K W) ≤ q^g :=
    card_scaled_differential_fiber_le hp hD hB
  calc
    _ ≤ Nat.card (Σ K : C, Σ W : T K, U K W) := Nat.card_le_card_of_injective code hcode
    _ = ∑ K : C, ∑ W : T K, Nat.card (U K W) := by
      rw [Nat.card_sigma]
      exact sum_congr rfl (fun K _ => Nat.card_sigma)
    _ ≤ ∑ K : C, ∑ _W : T K, q^g := sum_le_sum (fun K _ => sum_le_sum (fun W _ => hU K W))
    _ = ∑ K : C, Nat.card (T K) * q^g := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
    _ ≤ ∑ _K : C, supportEnvelope q N R r * q^g :=
      sum_le_sum (fun K _ => Nat.mul_le_mul_right _ (hT K))
    _ = Nat.card C * (supportEnvelope q N R r * q^g) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hC

/-- The ambient-free count inside a coefficient class with a genuine
p-power anchor. Each variable runs only over the remaining box. -/
theorem card_anchored_wr_carrier_le {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D G C₀ K x₀ : F[X]}
    (hD : D.Separable) (hG : G ≠ 0) (hK : K ≠ 0) (hK' : K.derivative = 0)
    (N R r : ℕ)
    (hW : ∀ x : V F m, (movingWronskian D G C₀ (x₀+K*x.val)).natDegree ≤ N) :
    Nat.card {x : V F m // HasCarrier (movingWronskian D G C₀ (x₀+K*x.val)) R} ≤
      rowCarrierBudget (Fintype.card F) (kernelLength p m D.natDegree) N R r := by
  simp only [movingWronskian_anchored hK'] at hW ⊢
  exact card_scaled_differential_carrier_le hp hD (mul_ne_zero (pow_ne_zero _ hG) hK) N R r hW

theorem three_kernelLength_le_remaining {p m s : ℕ} (hp : 3 ≤ p) :
    3 * kernelLength p m s ≤ m-s+2 := by
  have h := OddTwin.MarkedPeriodCapacity.source_frobenius_length_le_three (m := m-s) hp
  simpa only [numFrobSlots,kernelLength,Nat.sub_zero] using h

/-- Exact degree arithmetic, before the small subexponential support
factor. The isolated saving is the smoothing degree plus the room
inside the single-period Gauss threshold. -/
theorem single_gauss_carrier_exponent {p m s d : ℕ} (hp : 3 ≤ p)
    (hs : s ≤ m) (hd : d ≤ 2*kernelLength p m s) :
    (2*kernelLength p m s-d)+kernelLength p m s+s+d ≤ m+2 := by
  have h := three_kernelLength_le_remaining (m := m) (s := s) hp
  omega

section Weighted

/-- Arbitrary bounded signed weights, arbitrary surviving guards and any
positive normalization floor; no prevalence is assumed for the weight.
Guarding can only reduce the absolute contribution of the counted set. -/
theorem norm_weighted_guarded_mean_div_floor_le_card {X : Type*} [Fintype X]
    (S guard : X → Prop) (w : X → ℂ) {B ρ floor : ℝ} {K : ℕ}
    (hB : 0 ≤ B) (hw : ∀ x, ‖w x‖ ≤ B) (hfloor : 0 < floor) (hρ : floor ≤ ρ)
    (hK : Nat.card {x // S x} ≤ K) :
    ‖𝔼 x : X, if S x ∧ guard x then w x else 0‖ / ρ ≤
      (B * (K : ℝ) / (Fintype.card X : ℝ)) / floor := by
  classical
  have hs : (𝔼 x : X, if S x then B else 0) =
      B * (Nat.card {x // S x} : ℝ) / (Fintype.card X : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,
      Nat.card_eq_fintype_card,Fintype.card_subtype,mul_comm B]
  have ha : ‖𝔼 x : X, if S x ∧ guard x then w x else 0‖ ≤
      B * (K : ℝ) / (Fintype.card X : ℝ) := by
    calc
      _ ≤ 𝔼 x : X, ‖if S x ∧ guard x then w x else 0‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 x : X, if S x then B else 0 := by
        apply expect_le_expect
        intro x _
        by_cases hx : S x <;> by_cases hg : guard x <;> simp [hx,hg,hB,hw]
      _ ≤ _ := by
        rw [hs]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) hB) (by positivity)
  exact (div_le_div_of_nonneg_right ha (hfloor.le.trans hρ)).trans
    (div_le_div_of_nonneg_left (by positivity) hfloor hρ)

/-- A guarded, weighted actual moving-Wronskian sum restricted to the
entire single-Gauss-cover sector. The carrier may vary with the point;
the weight may depend on the original signs, marks, or guard. -/
theorem norm_weighted_anchored_gauss_cover_le {p m d : ℕ} [CharP F p]
    (hp : 0 < p) {D G C₀ K x₀ : F[X]}
    (hD : D.Separable) (hG : G ≠ 0) (hK : K ≠ 0) (hK' : K.derivative = 0)
    (N r : ℕ)
    (hW : ∀ x : V F m, (movingWronskian D G C₀ (x₀+K*x.val)).natDegree ≤ N)
    (guard : V F m → Prop) (w : V F m → ℂ) {B ρ floor : ℝ}
    (hB : 0 ≤ B) (hw : ∀ x, ‖w x‖ ≤ B) (hfloor : 0 < floor) (hρ : floor ≤ ρ) :
    let g := kernelLength p m D.natDegree
    let W (x : V F m) := movingWronskian D G C₀ (x₀+K*x.val)
    ‖𝔼 x : V F m, if (W x ≠ 0 ∧ HasSingleGaussCover (W x) g d) ∧ guard x then w x else 0‖ / ρ ≤
      (B*(rowCarrierBudget (Fintype.card F) g N (2*g-d) r : ℝ)/(Fintype.card F : ℝ)^m)/floor := by
  let g := kernelLength p m D.natDegree
  let W (x : V F m) := movingWronskian D G C₀ (x₀+K*x.val)
  let S (x : V F m) := W x ≠ 0 ∧ HasSingleGaussCover (W x) g d
  let T (x : V F m) := HasCarrier (W x) (2*g-d)
  let embed (x : {x // S x}) : {x // T x} :=
    ⟨x.val,hasCarrier_of_singleGaussCover x.property.1 x.property.2⟩
  have hem : Function.Injective embed := fun _ _ he =>
    Subtype.ext (congrArg (fun x : {x // T x} => x.val) he)
  have hKS := (Nat.card_le_card_of_injective embed hem).trans
    (card_anchored_wr_carrier_le hp hD hG hK hK' N (2*g-d) r hW)
  have hh := norm_weighted_guarded_mean_div_floor_le_card S guard w hB hw hfloor hρ hKS
  simp only [card_V F m,Nat.cast_pow] at hh
  refine (le_of_eq (congrArg (fun a : ℂ => ‖a‖ / ρ) ?_)).trans hh
  apply expect_congr rfl
  intro t _
  by_cases ht : S t ∧ guard t
  · have ht' : (W t ≠ 0 ∧ HasSingleGaussCover (W t) g d) ∧ guard t := ht
    rw [ite_eq_left ht,ite_eq_left ht']
  · have ht' : ¬ ((W t ≠ 0 ∧ HasSingleGaussCover (W t) g d) ∧ guard t) := ht
    rw [ite_eq_right ht,ite_eq_right ht']

/-- An energy form for common weights which are not pointwise bounded
after expansion. It needs no independence of the guard or weight. -/
theorem norm_weighted_guarded_mean_sq_le_energy {X : Type*} [Fintype X]
    (S guard : X → Prop) (w : X → ℂ) {K : ℕ} (hK : Nat.card {x // S x} ≤ K) :
    ‖𝔼 x : X, if S x ∧ guard x then w x else 0‖^2 ≤
      (𝔼 x : X, ‖w x‖^2) * ((K : ℝ)/(Fintype.card X : ℝ)) := by
  classical
  let I (x : X) : ℝ := if S x then 1 else 0
  have hI : (𝔼 x, I x ^ 2) ≤ (K : ℝ)/(Fintype.card X : ℝ) := by
    have he (x : X) : I x ^ 2 = if S x then 1 else 0 := by
      by_cases hx : S x <;> simp [I,hx]
    simp only [he]
    rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      ← Fintype.card_subtype (p := S),← Nat.card_eq_fintype_card]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hK) (by positivity)
  have hmean : ‖𝔼 x : X, if S x ∧ guard x then w x else 0‖ ≤
      𝔼 x : X, ‖w x‖*I x := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect (fun x _ => ?_))
    by_cases hS : S x <;> by_cases hg : guard x <;> simp [I,hS,hg,norm_nonneg]
  have hs := expect_mul_sq_le_sq_mul_sq (s := (univ : Finset X)) (fun x => ‖w x‖) I
  exact ((pow_le_pow_left₀ (norm_nonneg _) hmean 2).trans hs).trans
    (mul_le_mul_of_nonneg_left hI (expect_nonneg (fun x _ => sq_nonneg ‖w x‖)))

end Weighted

section PelletBridge

open OddTwin.MarkedRepairedCompletion (ScaledPowerRow)
open OddTwin.MarkedASquarefreeGuard (row_factor_props)
local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

omit [Fintype F] in
/-- The actual normalized factor cover consumed by the signed
single-period result gives a carrier, irrespective of its weights. -/
theorem pellet_period_hasCarrier {p g R : ℕ} (row : ScaledPowerRow F p g)
    {P M : F[X]} (hP : P.Monic) (hM : M.Monic)
    (hPM : P.natDegree+M.natDegree ≤ R)
    (hcover : ∀ Q ∈ row.factors.erase P, Q ∣ M) : HasCarrier row.W R := by
  refine ⟨P*M,(hP.mul hM).ne_zero,(hP.natDegree_mul hM).trans_le hPM,?_⟩
  intro Q hi hQ
  obtain ⟨S,hS,ha⟩ := exists_mem_normalizedFactors_of_dvd row.wronskian_ne_zero hi hQ
  have hS' : S ∈ row.factors := Multiset.mem_toFinset.mpr hS
  apply ha.dvd.trans
  by_cases hs : S = P
  · exact hs ▸ dvd_mul_right P M
  · exact (hcover S (mem_erase.mpr ⟨hs,hS'⟩)).trans (dvd_mul_left M P)

end PelletBridge

end
end
end OddTwin.MarkedGaussCarrierRarity
