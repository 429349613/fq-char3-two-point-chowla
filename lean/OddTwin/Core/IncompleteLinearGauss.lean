module

public import OddTwin.Core.IncompleteActivePrime
public import OddTwin.Core.SignedFourierProjection
public import OddTwin.Core.LocalDerivativeJets
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.LinearAlgebra.Basis.VectorSpace

import Mathlib.Tactic

/-!
# Linear Gauss completion without a split-polynomial estimate

A single affine-linear quadratic symbol and arbitrary periodic weights
can be handled by additive completion and Gauss/Parseval. This is useful
when the total complementary period has sufficiently small degree. It
does not give a bound in the broad range covered only by differencing.
-/

open Finset
open scoped BigOperators Classical
open OddTwin.SignedFourierProjection
open OddTwin.IncompleteActivePrime (norm_expect_injective_addHom_le)

namespace OddTwin.IncompleteLinearGauss

@[expose] public section

noncomputable section

section Complete

variable {K : Type*} [Field K] [Fintype K]

theorem norm_gaussSum_le_sqrt_card (χ : MulChar K ℂ) (hc : χ ≠ 1) (ψ : AddChar K ℂ) :
    ‖gaussSum χ ψ‖ ≤ Real.sqrt (Fintype.card K) := by
  by_cases hp : ψ = 1
  · rw [hp,gaussSum_one_right hc,norm_zero]
    exact Real.sqrt_nonneg _
  · have he := gaussSum_mul_gaussSum_eq_card hc (AddChar.IsPrimitive.of_ne_one hp)
    rw [← star_gaussSum_eq] at he
    change gaussSum χ ψ * (starRingEnd ℂ) (gaussSum χ ψ) = _ at he
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
    have hreal : ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card K : ℝ) := by exact_mod_cast he
    exact Real.le_sqrt_of_sq_le hreal.le

theorem norm_expect_gauss_le (χ : MulChar K ℂ) (hc : χ ≠ 1) (ψ : AddChar K ℂ) :
    ‖𝔼 x : K, χ x * ψ x‖ ≤ Real.sqrt (Fintype.card K) / (Fintype.card K : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, ← gaussSum, Complex.norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_gaussSum_le_sqrt_card χ hc ψ) (by positivity)

theorem norm_expect_gauss_offset_le (χ : MulChar K ℂ) (hc : χ ≠ 1) (c : K) (ψ : AddChar K ℂ) :
    ‖𝔼 x : K, χ (c+x) * ψ x‖ ≤ Real.sqrt (Fintype.card K) / (Fintype.card K : ℝ) := by
  have he : (𝔼 x : K, χ (c+x) * ψ x) = ψ (-c) * (𝔼 x : K, χ x * ψ x) := by
    rw [mul_expect]
    refine Fintype.expect_equiv (Equiv.addLeft c) _ _ (fun x => ?_)
    change χ (c+x) * ψ x = ψ (-c) * (χ (c+x) * ψ (c+x))
    rw [mul_left_comm, ← ψ.map_add_eq_mul, neg_add_cancel_left]
  rw [he,Complex.norm_mul,ψ.norm_apply,one_mul]
  exact norm_expect_gauss_le χ hc ψ

end Complete

section Injective

variable {F K G : Type*} [Field F] [Field K] [Fintype K]
  [AddCommGroup G] [Module F G] [Fintype G] [Algebra F K]

theorem norm_expect_injective_linear_gauss_le (φ : G →ₗ[F] K) (hφ : Function.Injective φ)
    (χ : MulChar K ℂ) (hc : χ ≠ 1) (c : K) (ξ : AddChar G ℂ) :
    ‖𝔼 x : G, χ (c+φ x) * ξ x‖ ≤ Real.sqrt (Fintype.card K) / (Fintype.card G : ℝ) := by
  obtain ⟨ρ,hρ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  let ψ := ξ.compAddMonoidHom ρ.toAddMonoidHom
  have H (x : G) : ψ (φ x) = ξ x := by
    have hx := DFunLike.congr_fun hρ x
    change ρ (φ x)=x at hx
    simp [ψ,hx]
  have hc' (v : AddChar K ℂ) :
      ‖𝔼 x : K, (χ (c+x) * ψ x) * v x‖ ≤ Real.sqrt (Fintype.card K) / (Fintype.card K : ℝ) := by
    simpa only [AddChar.add_apply,mul_assoc] using norm_expect_gauss_offset_le χ hc c (ψ+v)
  have he := norm_expect_injective_addHom_le φ.toAddMonoidHom hφ (fun x => χ (c+x) * ψ x) hc'
  change ‖𝔼 x : G, χ (c+φ x)*ψ (φ x)‖ ≤ _ at he
  simp only [H] at he
  refine he.trans_eq ?_
  have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

section Periodic

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem fourier_l1_le_sqrt_card (v : H → ℂ) (hv : ∀ y, ‖v y‖ ≤ 1) :
    (∑ ψ : AddChar H ℂ, ‖fourier v ψ‖) ≤ Real.sqrt (Fintype.card H) := by
  apply Real.le_sqrt_of_sq_le
  have h2 : ∑ ψ : AddChar H ℂ, ‖fourier v ψ‖^2 ≤ 1 := by
    rw [fourier_parseval]
    simpa only [Fintype.expect_const] using
      (expect_le_expect (s := (univ : Finset H)) (g := fun _ => (1 : ℝ)) (fun y _ =>
        pow_le_one₀ (norm_nonneg _) (hv y)))
  have hC := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (AddChar H ℂ)))
    (fun _ => (1 : ℝ)) (fun ψ => ‖fourier v ψ‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, AddChar.card_eq] at hC
  exact hC.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_one _))

theorem norm_expect_periodic_gauss_le (φ : G →ₗ[F] K) (hφ : Function.Injective φ)
    (χ : MulChar K ℂ) (hc : χ ≠ 1) (c : K) (ξ : AddChar G ℂ)
    (τ : G →+ H) (v : H → ℂ) (hv : ∀ y, ‖v y‖ ≤ 1) :
    ‖𝔼 x : G, v (τ x) * (ξ x * χ (c+φ x))‖ ≤
      Real.sqrt (Fintype.card H) * (Real.sqrt (Fintype.card K) / (Fintype.card G : ℝ)) := by
  let g (ψ : AddChar H ℂ) (x : G) := χ (c+φ x) * (ξ + ψ.compAddMonoidHom τ) x
  have hG (ψ : AddChar H ℂ) : ‖𝔼 x, g ψ x‖ ≤ Real.sqrt (Fintype.card K)/(Fintype.card G : ℝ) :=
    norm_expect_injective_linear_gauss_le φ hφ χ hc c (ξ + ψ.compAddMonoidHom τ)
  have he : (𝔼 x : G, v (τ x) * (ξ x * χ (c+φ x))) =
      ∑ ψ : AddChar H ℂ, fourier v ψ * (𝔼 x : G, g ψ x) := by
    calc
      _ = 𝔼 x : G, ∑ ψ : AddChar H ℂ, fourier v ψ * g ψ x := by
        apply expect_congr rfl
        intro x _
        rw [← fourier_inversion v (τ x), sum_mul]
        apply sum_congr rfl
        intro ψ _
        simp only [g, AddChar.add_apply, AddChar.compAddMonoidHom_apply]
        ring
      _ = _ := by
        rw [expect_sum_comm]
        apply sum_congr rfl
        intro ψ _
        exact (mul_expect _ _ _).symm
  rw [he]
  calc
    _ ≤ ∑ ψ : AddChar H ℂ, ‖fourier v ψ * (𝔼 x, g ψ x)‖ := norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar H ℂ, ‖fourier v ψ‖ * (Real.sqrt (Fintype.card K)/(Fintype.card G : ℝ)) := by
      apply sum_le_sum
      intro ψ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hG ψ) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (fourier_l1_le_sqrt_card v hv) (by positivity)

end Periodic

end Injective

section Polynomial

open Polynomial
open OddTwin.LocalDerivativeJets (residueBox)
open OddTwin.SameDLocalCompletion
open OddTwin.MarkedAffineGuardLoss (residueProjection_injective_short)
open OddTwin.CartierWronskian (residueQuadraticChar)
open OddTwin.SameDGroupedCube (norm_residueChar_le_one)
open OddTwin.MarkedTwoPeriodPellet (normBoundOne)

variable {F : Type*} [Field F] [Fintype F]

/-- No split-polynomial or Weil input: a single active linear symbol
can be completed against a periodic weight at its Fourier L1 cost. -/
theorem norm_expect_incomplete_affine_symbol_periodic {p g : ℕ}
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {P M B : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hMm : M.Monic) (hB : ¬ P ∣ B) (hg : g ≤ P.natDegree)
    (A : F[X]) (w : F[X] → ℂ) (hw : PolyPeriodic M w) (hw₁ : normBoundOne w)
    (ξ : AddChar (V F g) ℂ) :
    ‖𝔼 t : V F g, w t.val * (ξ t * (residueQuadraticChar P (A+B*t.val^p) : ℂ))‖ ≤
      Real.sqrt ((Fintype.card F : ℝ)^M.natDegree) *
        (Real.sqrt ((Fintype.card F : ℝ)^P.natDegree) / (Fintype.card F : ℝ)^g) := by
  classical
  let _ : CharP (AdjoinRoot P) p :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective p
  let φ : V F g →ₗ[F] AdjoinRoot P := ((AdjoinRoot.mkₐ P).toLinearMap).comp (V F g).subtype
  have hφ : Function.Injective φ := residueProjection_injective_short hPm hg
  let τ : V F g →+ V F M.natDegree := ((residueBox M hMm).comp (V F g).subtype).toAddMonoidHom
  let W (u : V F M.natDegree) := w u.val
  have hW (x : V F g) : W (τ x) = w x.val := by
    change w ((residueBox M hMm x.val).val) = w x.val
    rw [OddTwin.LocalDerivativeJets.residueBox_val]
    have hx : M ∣ x.val - x.val %ₘ M := by
      simpa only [neg_sub] using dvd_neg.mpr (dvd_modByMonic_sub x.val M)
    obtain ⟨z,hz⟩ := hx
    have he : x.val = (x.val %ₘ M) + M*z := by
      linear_combination hz
    calc
      _ = w ((x.val %ₘ M)+M*z) := (hw _ _).symm
      _ = _ := congrArg w he.symm
  let χ : MulChar (AdjoinRoot P) ℂ := (quadraticChar (AdjoinRoot P)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
    Int.cast_injective).mpr (quadraticChar_ne_one (by rwa [ringChar.eq (AdjoinRoot P) p]))
  obtain ⟨a,ha⟩ := residueChar_affine_power_translate hp2 hPm (Fact.out : Irreducible P) hB A
  let c := -AdjoinRoot.mk P a.val
  let ζ : ℂ := (residueQuadraticChar P B : ℂ)
  have hloc (x : V F g) : (residueQuadraticChar P (A+B*x.val^p) : ℂ) = ζ * χ (c+φ x) := by
    have hmk : AdjoinRoot.mk P (x.val-a.val) = c+φ x := by
      change AdjoinRoot.mk P (x.val-a.val) = -AdjoinRoot.mk P a.val + AdjoinRoot.mk P x.val
      rw [map_sub,sub_eq_neg_add]
    rw [ha,Int.cast_mul,OddTwin.QuadraticParallelogram.residueChar_eq_quad_mk (P := P) (x.val-a.val),hmk]
    rfl
  have hG := norm_expect_periodic_gauss_le φ hφ χ hχ c ξ τ W (fun y => hw₁ y.val)
  have he :
      (𝔼 t : V F g, w t.val * (ξ t * (residueQuadraticChar P (A+B*t.val^p) : ℂ))) =
        ζ * 𝔼 t : V F g, W (τ t) * (ξ t * χ (c+φ t)) := by
    rw [mul_expect]
    apply expect_congr rfl
    intro t _
    rw [hloc,hW]
    ring
  have hc : Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree :=
    (Fintype.card_congr (residueEquiv hPm).symm).trans (card_V F _)
  rw [card_V F M.natDegree,card_V F g,hc,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow] at hG
  rw [he,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_residueChar_le_one P B)).trans hG

end Polynomial

section ActualGauss

open Polynomial UniqueFactorizationMonoid
open OddTwin.MarkedTwoPeriodPellet
open OddTwin.MarkedRepairedCompletion
open OddTwin.MarkedLiteralTwoPeriod (LiteralPair)
open OddTwin.SameDLocalCompletion (PolyPeriodic)
open OddTwin.CartierWronskian (residueQuadraticChar)
open OddTwin.MarkedASquarefreeGuard (largePrimes smallGuard literal_A_squarefree_small_loss
  row_squarefree_iff_split_guard)
open OddTwin.MarkedASmallPeriod (lowPrimes guardValue guardValue_norm_le_one guardValue_periodic
  guardValue_lowPrimes_eq)
open OddTwin.MarkedAffineGuardLoss (literalTerm literalTerm_norm physicalYMean physicalY_factored_exact
  remove_literal_two_own_marks norm_moebius_le_one)

variable {F : Type*} [Field F] [Fintype F] {p g : ℕ}

section TwoSigns

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

theorem two_signed_rows_single_period_gauss [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (R₁ R₂ : ScaledPowerRow F p g) {P M : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hMm : M.Monic) (hP : ¬ P ∣ R₁.slope) (hPg : g ≤ P.natDegree)
    (hodd : Odd (R₁.exponent P))
    (h₁ : ∀ Q ∈ R₁.factors.erase P, Q ∣ M)
    (h₂ : ∀ Q ∈ R₂.factors, Q ∣ M)
    (f : F[X] → ℂ) (hf : PolyPeriodic M f) (hb : normBoundOne f) (ξ : AddChar (V F g) ℂ) :
    ‖𝔼 t : V F g, f t.val * (ξ t *
        ((UniqueFactorizationMonoid.moebius (R₁.eval t.val) *
          UniqueFactorizationMonoid.moebius (R₂.eval t.val) : ℤ) : ℂ))‖ ≤
      Real.sqrt ((Fintype.card F : ℝ)^M.natDegree) *
        (Real.sqrt ((Fintype.card F : ℝ)^P.natDegree) / (Fintype.card F : ℝ)^g) := by
  let S₁ := R₁.factors.erase P
  let S₂ := R₂.factors
  let W (t : F[X]) := f t * (cProd R₁ S₁ t * cProd R₂ S₂ t)
  have hW : PolyPeriodic M W := by
    intro x z
    simp only [W, hf x z, cProd_periodic R₁ S₁ M h₁ x z,
      cProd_periodic R₂ S₂ M h₂ x z]
  have hN : normBoundOne W := fun t =>
    norm_mul_bound_one (hb t) (norm_mul_bound_one (cProd_norm_le_one R₁ S₁ t)
      (cProd_norm_le_one R₂ S₂ t))
  let G (t : V F g) : ℂ := W t.val * (ξ t * (residueQuadraticChar P (R₁.eval t.val) : ℂ))
  let C₀ : ℂ := (R₁.prefactor : ℂ)*(R₂.prefactor : ℂ)
  have hC : ‖C₀‖ ≤ 1 := norm_mul_bound_one (prefactor_norm_le_one R₁) (prefactor_norm_le_one R₂)
  have hMean : (𝔼 t : V F g, f t.val * (ξ t *
      ((UniqueFactorizationMonoid.moebius (R₁.eval t.val) *
        UniqueFactorizationMonoid.moebius (R₂.eval t.val) : ℤ) : ℂ))) =
      C₀ * (𝔼 t : V F g, G t) := by
    rw [mul_expect]
    apply expect_congr rfl
    intro t _
    rw [R₁.moebius_eq_prefactor_mul_characterProd hp2 t,
      R₂.moebius_eq_prefactor_mul_characterProd hp2 t, R₁.characterProd_erase_eq hodd]
    simp only [Int.cast_mul,C₀,G,W,cProd,S₁,S₂]
    ring
  have hBound := norm_expect_incomplete_affine_symbol_periodic hp2 hPm hMm hP hPg R₁.anchor W hW hN ξ
  rw [hMean,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hC).trans (by
    simpa only [G,R₁.eval_eq_linearPower] using hBound)

end TwoSigns

variable {n u v : ℕ}

/-- Literal physical marked signs in the controlled single-period
range, using only the elementary linear Gauss estimate. -/
theorem physicalY_incomplete_gauss_of_low_A_support
    (L : LiteralPair F n u v) (p yA yJ : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hr : v+2*u ≤ n) (h : L.PelletGuards) (hDA : Squarefree (L.D*L.aMarks))
    {P M : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hMm : M.Monic) (hP : ¬ P ∣ L.D*L.leftMarks) (hPg : L.length p ≤ P.natDegree)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors, Q ≠ P → Q ∣ M)
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M)
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → yJ ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → yJ ≤ P.natDegree)
    (f : F[X] → ℂ) (hf : PolyPeriodic M f) (hb : normBoundOne f)
    (ξ : AddChar (V F (L.length p)) ℂ)
    (hroughA : ∀ t : V F (L.length p), f t.val ≠ 0 →
      smallGuard (L.rowA p h) yA t.val) :
    let q := (Fintype.card F : ℝ)
    let dA := ((largePrimes (L.rowA p h) yA).card : ℝ)*(q ^ (min (L.length p) yA))⁻¹
    let dJ := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
      (q ^ (min (L.length p) yJ))⁻¹
    ‖physicalYMean L p f (fun _ => 1) ξ‖ ≤
      Real.sqrt (q^M.natDegree) * (Real.sqrt (q^P.natDegree) / q^L.length p) + (dA+dJ) := by
  classical
  let Z (t : V F (L.length p)) : ℂ := f t.val * (ξ t *
    ((UniqueFactorizationMonoid.moebius (L.U₁eval p t.val) *
      UniqueFactorizationMonoid.moebius (L.U₂eval p t.val) : ℤ) : ℂ))
  have hZ (t : V F (L.length p)) : ‖Z t‖ ≤ 1 := by
    simp only [Z,Int.cast_mul]
    exact norm_mul_bound_one (hb t.val) (norm_mul_bound_one (ξ.norm_apply t).le
      (norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)))
  have h₁' : ∀ Q ∈ @Finset.erase _ ScaledPowerRow.instDecidableEqPolynomial
      (L.row₁ p hr h).factors P, Q ∣ M := by
    intro Q hQ
    obtain ⟨hne,hm⟩ := (@Finset.mem_erase _ ScaledPowerRow.instDecidableEqPolynomial Q P _).mp hQ
    exact h₁ Q hm hne
  have hSign := two_signed_rows_single_period_gauss hp2 (L.row₁ p hr h) (L.row₂ p hr h)
    hPm hMm (L.row₁_slope_of_no_denominator_divisibility p hr h hP) hPg hodd h₁' h₂ f hf hb ξ
  let S : ℂ := 𝔼 t, Z t
  let term := literalTerm L p f (fun _ => 1) ξ
  let q := (Fintype.card F : ℝ)
  let dA := ((largePrimes (L.rowA p h) yA).card : ℝ)*(q ^ (min (L.length p) yA))⁻¹
  let dJ := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
    (q ^ (min (L.length p) yJ))⁻¹
  let A := 𝔼 t : V F (L.length p), term t
  let B := 𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.val) ∧
    IsCoprime L.J₂.1 (L.U₂eval p t.val) then term t else 0
  let c := (UniqueFactorizationMonoid.moebius L.J₁.1 : ℂ)*(UniqueFactorizationMonoid.moebius L.J₂.1 : ℂ)
  have hc : ‖c‖ ≤ 1 := norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)
  have hBA : ‖B-A‖ ≤ dJ := by
    have hd := remove_literal_two_own_marks L p yJ hG₁ hG₂ hrough₁ hrough₂ term
      (literalTerm_norm L p f (fun _ => 1) hb (by intro t; simp) ξ)
    simpa only [B,A,dJ,q] using hd
  have hAt : A = 𝔼 t : V F (L.length p), Z t*(UniqueFactorizationMonoid.moebius (L.Aeval p t.val)^2 : ℤ) := by
    unfold A
    apply expect_congr rfl
    intro t _
    simp only [term,literalTerm,Z,one_mul,Int.cast_pow,Int.cast_mul]
    ring
  have hAZ : ‖A-S‖ ≤ dA := by
    rw [hAt]
    exact literal_A_squarefree_small_loss L p yA h hDA Z hZ (fun t ht =>
      hroughA t (fun hz => ht (by simp [Z,hz])))
  have hBS : ‖B-S‖ ≤ dA+dJ := by
    rw [show B-S=(B-A)+(A-S) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hBA hAZ).trans_eq (add_comm _ _))
  rw [physicalY_factored_exact]
  change ‖c*B‖ ≤ _
  calc
    _ ≤ ‖B‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hc
    _ = ‖S+(B-S)‖ := by congr 1; abel
    _ ≤ ‖S‖ + ‖B-S‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (by simpa only [S,Z,L.row₁_eval,L.row₂_eval,q] using hSign) hBS

/-- Exact low A-period absorption, so the original weight need not
already have low-prime support. No external character estimate remains. -/
theorem physicalY_incomplete_gauss_only_low_A_cover
    (L : LiteralPair F n u v) (p yA yJ : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hr : v+2*u ≤ n) (h : L.PelletGuards) (hDA : Squarefree (L.D*L.aMarks))
    {P M : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hMm : M.Monic) (hP : ¬ P ∣ L.D*L.leftMarks) (hPg : L.length p ≤ P.natDegree)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors, Q ≠ P → Q ∣ M)
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M)
    (hLow : ∀ Q ∈ lowPrimes (L.rowA p h) yA, Q ∣ M)
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → yJ ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → yJ ≤ P.natDegree)
    (f : F[X] → ℂ) (hf : PolyPeriodic M f) (hb : normBoundOne f)
    (ξ : AddChar (V F (L.length p)) ℂ) :
    let q := (Fintype.card F : ℝ)
    let dA := ((largePrimes (L.rowA p h) yA).card : ℝ)*(q ^ (min (L.length p) yA))⁻¹
    let dJ := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
      (q ^ (min (L.length p) yJ))⁻¹
    ‖physicalYMean L p f (fun _ => 1) ξ‖ ≤
      Real.sqrt (q^M.natDegree) * (Real.sqrt (q^P.natDegree) / q^L.length p) + (dA+dJ) := by
  classical
  let A := L.rowA p h
  let f' (t : F[X]) := f t * guardValue A (lowPrimes A yA) t
  have hf' : PolyPeriodic M f' := by
    intro x z
    simp only [f',hf x z, guardValue_periodic A (lowPrimes A yA) M hLow x z]
  have hb' : normBoundOne f' := fun t =>
    norm_mul_bound_one (hb t) (guardValue_norm_le_one A _ t)
  have hsup (t : V F (L.length p)) (ht : f' t.val ≠ 0) : smallGuard A yA t.val := by
    by_contra hn
    apply ht
    simp only [f',guardValue_lowPrimes_eq,ite_eq_right hn,mul_zero]
  have he : physicalYMean L p f' (fun _ => 1) ξ = physicalYMean L p f (fun _ => 1) ξ := by
    unfold physicalYMean
    apply expect_congr rfl
    intro t _
    simp only [f',guardValue_lowPrimes_eq]
    by_cases hA : Squarefree (L.Aeval p t.val)
    · have hs : smallGuard A yA t.val :=
        ((row_squarefree_iff_split_guard A yA t.val).mp (by simpa only [A,L.rowA_eval] using hA)).1
      rw [ite_eq_left hs,mul_one]
    · simp [moebius_of_not_squarefree hA]
  have hbound := physicalY_incomplete_gauss_of_low_A_support L p yA yJ hp2 hr h hDA
    hPm hMm hP hPg hodd h₁ h₂ hG₁ hG₂ hrough₁ hrough₂ f' hf' hb' ξ hsup
  simpa only [he] using hbound

end ActualGauss

theorem controlled_third_field_numerical_bound :
    Real.sqrt ((3 : ℝ)^7) * (Real.sqrt ((3 : ℝ)^17)/(3 : ℝ)^14) +
      (((3 : ℝ)^14)⁻¹ + 2/(3 : ℝ)^3) < 1/5 := by
  rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ (3 : ℝ)^7),
    ← pow_add, show 7+17=24 by decide, show (3 : ℝ)^24 = ((3 : ℝ)^12)^2 by ring,
    Real.sqrt_sq (by positivity)]
  norm_num

end
end
end OddTwin.IncompleteLinearGauss
