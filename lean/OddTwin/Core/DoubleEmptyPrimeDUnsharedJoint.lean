module

public import OddTwin.Core.DoubleEmptyFixedDUnsharedChart
public import OddTwin.Core.PrimeJetFixedRelativeDensity

import Mathlib.Tactic

/-! Joint failure probability with the actual prime D denominator.
The exceptional primes D dividing the target cost only a degree
budget. The leading and finite jets of prime D need not be tested
at growing moduli. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptySelectorTail
open OddTwin.DoubleEmptyFixedDUnsharedChart OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.PrimeJetFixedRelativeDensity

namespace OddTwin.DoubleEmptyPrimeDUnsharedJoint

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

private theorem expect_indicator_eq_natCard_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    (𝔼 x : Ω, if P x then (1 : ℝ) else 0) = (Nat.card {x // P x} : ℝ)/(Nat.card Ω : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ← Fintype.card_subtype,← Nat.card_eq_fintype_card (α := {x // P x}),
    ← Nat.card_eq_fintype_card (α := Ω)]

/-- Exact actual prime-box denominator, before any further
conditioning on a property of D. -/
theorem chart_primeIndicator_expect_eq_card (C : Chart F p) :
    (𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d) =
      (Nat.card C.PrimeD : ℝ)/(Fintype.card F : ℝ)^C.sd := by
  change (𝔼 d : C.DBox, if Irreducible (C.D d) then (1 : ℝ) else 0) = _
  rw [expect_indicator_eq_natCard_div]
  change _/(Nat.card (V F C.sd) : ℝ) = _
  rw [Nat.card_eq_fintype_card (α := V F C.sd),card_V,Nat.cast_pow]

/-- Among the actual primes of the given chart, at most deg(F)/s
divide a nonzero target F. Membership in the arithmetic progression
only removes primes from the divisor list. -/
theorem chart_bad_primeD_card_mul_le (C : Chart F p) (hG : C.target≠0) :
    Nat.card {d : C.PrimeD // ¬IsCoprime (C.D d.1) C.target}*C.s ≤ C.target.natDegree := by
  let S := primesAtDegree (F := F) C.s
  let T := S.filter (fun D => D ∣ C.target)
  have hT :=
    excluded_prime_count_mul_lower_degree_le S hG (L := C.s) fun π hπ =>
      let hh := mem_primesAtDegree_iff.mp hπ
      ⟨hh.1,hh.2.2,hh.2.1.ge⟩
  let f (x : {d : C.PrimeD // ¬IsCoprime (C.D d.1) C.target}) : T := by
    let D := C.D x.1.1
    have hD := C.D_monic_degree x.1.1
    exact ⟨D, mem_filter.mpr ⟨mem_primesAtDegree_iff.mpr ⟨hD.1,hD.2,x.1.2⟩,
      x.1.2.dvd_iff_not_isCoprime.mpr x.2⟩⟩
  have hf : Function.Injective f := by
    intro x y hh
    have hD : C.D x.1.1=C.D y.1.1 := congrArg Subtype.val hh
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    unfold Chart.D at hD
    exact mul_left_cancel₀ C.hI (add_left_cancel hD)
  have hC := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := T),Fintype.card_coe] at hC
  exact (Nat.mul_le_mul_right _ hC).trans hT

/-- The exact same-class prime lower makes the fraction of excluded
D's negligible: at most twice the target degree divided by
q^(free width) times the inverse unit factor. -/
theorem chart_bad_primeD_probability_le (C : Chart F p) (hG : C.target≠0)
    (hBase : inverseUnitFactor C.I C.hI/(2*(C.s : ℝ)) ≤
      𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d) :
    (𝔼 d : C.PrimeD, if ¬IsCoprime (C.D d.1) C.target then (1 : ℝ) else 0) ≤
      2*(C.target.natDegree : ℝ) /
        (inverseUnitFactor C.I C.hI*(Fintype.card F : ℝ)^C.sd) := by
  let Φ := inverseUnitFactor C.I C.hI
  let W := (Fintype.card F : ℝ)^C.sd
  let N := (Nat.card C.PrimeD : ℝ)
  let Z := (Nat.card {d : C.PrimeD // ¬IsCoprime (C.D d.1) C.target} : ℝ)
  have hΦ : 0<Φ := inverseUnitFactor_pos C.I C.hI
  have hW : 0<W := by positivity
  have hs : 0<(C.s : ℝ) := by exact_mod_cast C.hs0
  rw [chart_primeIndicator_expect_eq_card] at hBase
  change Φ/(2*(C.s : ℝ))≤N/W at hBase
  have hN : 0<N := by
    have hpos : 0<N/W := (div_pos hΦ (by positivity)).trans_le hBase
    exact (div_pos_iff_of_pos_right hW).mp hpos
  have hMass : Φ*W≤N*(2*(C.s : ℝ)) :=
    (div_le_div_iff₀ (by positivity) hW).mp hBase
  have hD : Z*(C.s : ℝ)≤C.target.natDegree := by
    dsimp only [Z]
    exact_mod_cast chart_bad_primeD_card_mul_le C hG
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ← Fintype.card_subtype,← Nat.card_eq_fintype_card (α := {d : C.PrimeD // ¬IsCoprime (C.D d.1) C.target}),
    ← Nat.card_eq_fintype_card (α := C.PrimeD)]
  change Z/N≤2*(C.target.natDegree : ℝ)/(Φ*W)
  apply (div_le_div_iff₀ hN (mul_pos hΦ hW)).mpr
  calc
    _ ≤ Z*(N*(2*(C.s : ℝ))) := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = 2*(Z*(C.s : ℝ))*N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) hN.le

/-- Unshared-prime failure in the actual product law: uniform prime
D in the short class and uniform P in the source chart. This is
the sum of the explicit fixed-D Chebyshev bound and the fraction
of prime D's dividing the target. -/
theorem joint_unshared_failure_le (C : Chart F p) {L U₀ k : ℕ}
    {b : ℚ} (hb : 0<b) (hI : C.I.Monic) (hodd : (2 : F)≠0)
    (hG : C.target≠0) (hGdeg : C.target.natDegree≤C.n)
    (hL : 3≤L) (hLen : C.I.natDegree+C.h+6*U₀≤C.n) (hDyad : L*2^k≤U₀+1)
    (hMean : b≤(k : ℚ)/8 -
      ((C.I.natDegree+2*C.s+2*C.n : ℕ) : ℚ)/(L : ℚ)*((Fintype.card F : ℚ)^L)⁻¹)
    (hBase : inverseUnitFactor C.I C.hI/(2*(C.s : ℝ)) ≤
      𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d) :
    (𝔼 d : C.PrimeD, 𝔼 x : C.XBox,
      if ¬HasUnsharedSimplePrime (primeBand L U₀) (C.D d.1) C.target (C.P x) then (1 : ℝ) else 0) ≤
      (b : ℝ)⁻¹ + 2*(C.target.natDegree : ℝ)/
        (inverseUnitFactor C.I C.hI*(Fintype.card F : ℝ)^C.sd) := by
  let Φ := inverseUnitFactor C.I C.hI
  let W := (Fintype.card F : ℝ)^C.sd
  let N := (Nat.card C.PrimeD : ℝ)
  have hs : 0<(C.s : ℝ) := by exact_mod_cast C.hs0
  have hΦ : 0<Φ := inverseUnitFactor_pos C.I C.hI
  have hW : 0<W := by positivity
  have hPos : Φ/(2*(C.s : ℝ))≤N/W := by
    simpa only [chart_primeIndicator_expect_eq_card] using hBase
  have hN : 0<N := (div_pos_iff_of_pos_right hW).mp ((div_pos hΦ (by positivity)).trans_le hPos)
  have hN' : 0<Nat.card C.PrimeD := by
    dsimp only [N] at hN
    exact_mod_cast hN
  let : Nonempty C.PrimeD := Nat.card_pos_iff.mp hN' |>.1
  let A (d : C.PrimeD) : ℝ := 𝔼 x : C.XBox,
    if ¬HasUnsharedSimplePrime (primeBand L U₀) (C.D d.1) C.target (C.P x) then (1 : ℝ) else 0
  let E (d : C.PrimeD) : ℝ := if ¬IsCoprime (C.D d.1) C.target then 1 else 0
  have hA (d : C.PrimeD) : A d≤(b : ℝ)⁻¹+E d := by
    by_cases hd : IsCoprime (C.D d.1) C.target
    · have h := fixed_prime_D_chart_failure_le C d hb hI hodd hG hGdeg hd hL hLen hDyad hMean
      dsimp only [A,E]
      rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
        ← Fintype.card_subtype,← Nat.card_eq_fintype_card (α := {x : C.XBox //
          ¬HasUnsharedSimplePrime (primeBand L U₀) (C.D d.1) C.target (C.P x)}),
        ← Nat.card_eq_fintype_card (α := C.XBox),
        ite_eq_right (not_not.mpr hd),add_zero]
      have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      exact hh
    · have h₁ : A d≤1 := by
        calc
          _ ≤ 𝔼 _x : C.XBox, (1 : ℝ) := by
            apply expect_le_expect
            intro x _
            split <;> norm_num
          _ = 1 := Fintype.expect_const _
      have hbR : 0<(b : ℝ) := by exact_mod_cast hb
      exact h₁.trans (by
        simp only [E,ite_eq_left hd]
        linarith only [inv_nonneg.mpr hbR.le])
  change (𝔼 d : C.PrimeD, A d) ≤ _
  calc
    _ ≤ (𝔼 d : C.PrimeD, ((b : ℝ)⁻¹+E d)) := expect_le_expect (fun d _ => hA d)
    _ = (b : ℝ)⁻¹+(𝔼 d : C.PrimeD, E d) := by rw [expect_add_distrib,Fintype.expect_const]
    _ ≤ _ := add_le_add le_rfl (chart_bad_primeD_probability_le C hG hBase)

/-- In the finite bounded-budget range of the source, the
same-class lower for the denominator in the joint estimate is
unconditional and uniform in the actual reduced centre. -/
theorem eventually_bounded_budget_joint_prime_input (B : ℕ) :
    ∃ N : ℕ, ∀ (C : Chart F p), C.I.Monic → C.ell≤B → N≤C.s → IsCoprime C.I C.Dₐ.1 →
      inverseUnitFactor C.I C.hI/(2*(C.s : ℝ)) ≤
        𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d := by
  obtain ⟨N,hN⟩ := eventually_bounded_jet_chart_relative_density (F := F) B (by norm_num : 0<(1/2 : ℝ))
  refine ⟨N,fun C hI hB hn hD => ?_⟩
  have h := hN C.I hI C.h hB C.s hn C.Dₐ hD
  let A := 𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d
  let Φ := inverseUnitFactor C.I C.hI
  have hΦ : 0<Φ := inverseUnitFactor_pos C.I C.hI
  have hs : 0<(C.s : ℝ) := by exact_mod_cast C.hs0
  change |(C.s : ℝ)*A/Φ-1|≤1/2 at h
  have hA : (1/2 : ℝ)≤(C.s : ℝ)*A/Φ := by linarith only [(abs_le.mp h).1]
  have hp := (le_div_iff₀ hΦ).mp hA
  change Φ/(2*(C.s : ℝ))≤A
  apply (div_le_iff₀ (show 0<(2 : ℝ)*C.s by positivity)).mpr
  linarith only [hp]

end

end OddTwin.DoubleEmptyPrimeDUnsharedJoint
