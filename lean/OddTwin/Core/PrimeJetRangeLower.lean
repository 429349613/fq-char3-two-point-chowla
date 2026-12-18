module

public import OddTwin.Core.PrimeJetProgressionLower
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic

/-! Quantitative relative error for actual prime counts in a ray
chart. The nonprincipal reciprocal-root radius is an explicit
hypothesis that may vary with the conductor. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetInverseRoots
open OddTwin.PrimeJetMomentBounds OddTwin.PrimeJetFixedClass OddTwin.PrimeJetProgressionLower
open OddTwin.DoubleEmptyScaledPrimeSieve

namespace OddTwin.PrimeJetRangeLower

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Root-radius input for the actual ordinary ray L-polynomials.
This is a hypothesis, not an assertion of Weil RH. -/
def RayRadius (I : F[X]) (h : ℕ) (r : ℝ) : Prop :=
  ∀ χ : RayGroup I h →* ℂ, χ≠1 →
    ∀ a ∈ (rayLPolynomial χ).reverse.roots, ‖a‖≤r

omit [Fintype F] in
private theorem norm_multiset_pow_sum (S : Multiset ℂ) (n : ℕ) {r : ℝ}
    (hR : ∀ z ∈ S, ‖z‖≤r) :
    ‖(S.map (·^n)).sum‖ ≤ (S.card : ℝ)*r^n := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((T.card : ℝ)*r^n)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hR z (by simp)) n
    · exact ih fun a ha => hR a (Multiset.mem_cons_of_mem ha)

/-- Polynomial truncation bounds the number of actual reciprocal
roots, with multiplicity, by the declared length minus one. -/
theorem rayInverseRoots_card_le_sub_one {I : F[X]} {h : ℕ} (χ : RayGroup I h →* ℂ) :
    (rayLPolynomial χ).reverse.roots.card ≤ I.natDegree+h-1 := by
  refine (card_roots' _).trans ((reverse_natDegree_le _).trans ?_)
  unfold rayLPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hj; omega)

/-- The radius hypothesis gives an explicit bound on the actual
weighted moment before any prime powers are removed. -/
theorem norm_rayPrimeMoment_le_of_radius {I : F[X]} (hI : I.Monic) {h n : ℕ}
    {χ : RayGroup I h →* ℂ} (hχ : χ≠1) (hn : 0<n)
    {r : ℝ} (hr : 0≤r) (hR : RayRadius I h r) :
    ‖rayPrimeMoment I χ n‖ ≤ ((I.natDegree+h : ℕ) : ℝ)*r^n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [rayPrimeMoment_eq_inverseRoot_power_sum hI hχ j,norm_neg]
  exact (norm_multiset_pow_sum _ _ (hR χ hχ)).trans
    (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (rayInverseRoots_card_le_sub_one χ).trans (Nat.sub_le _ _))
      (pow_nonneg hr _))

/-- The degree-n prime part is included in the weighted prime-power
moment of the same label. -/
theorem prime_part_le_rayClassMoment {I : F[X]} {h n : ℕ}
    (g : RayGroup I h) (hn : 0<n) : n*(classPrimeSet I g n).card ≤ rayClassMoment I g n := by
  let S := completePrimes F n
  let w (P : F[X]) := if primePowerInClass I g P (n/P.natDegree) then P.natDegree else 0
  have hSum : ∑ _P ∈ classPrimeSet I g n, n = n*(classPrimeSet I g n).card := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  rw [← hSum]
  change (∑ _P ∈ classPrimeSet I g n, n) ≤ ∑ P ∈ S, w P
  calc
    _ = ∑ P ∈ classPrimeSet I g n, w P := by
      apply sum_congr rfl
      intro P hP
      obtain ⟨_,hD,hG⟩ := mem_filter.mp hP
      simp only [w,hD,Nat.div_self hn,ite_eq_left hG]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

omit [Fintype F] in
private theorem card_ray_dual_generic (G : Type*) [CommGroup G] [Fintype G] :
    Nat.card (AddChar (Additive G) ℂ)=Fintype.card G := by
  rw [Nat.card_eq_fintype_card,AddChar.card_eq,Fintype.card_additive]

local instance rayDualFintype {I : F[X]} {h : ℕ} [Finite (RayGroup I h)] :
    Fintype (AddChar (Additive (RayGroup I h)) ℂ) :=
  genericDualFintype (RayGroup I h)

/-- Absolute error on the weighted prime-power count in a given
ray label, after multiplication by the group size. -/
theorem abs_weighted_class_error_le_of_radius {I : F[X]} (hI : I.Monic) {h n : ℕ}
    (g : RayGroup I h) (hn : 0<n) {r : ℝ} (hr : 0≤r) (hR : RayRadius I h r) :
    |(Nat.card (RayGroup I h) : ℝ)*(rayClassMoment I g n : ℝ)-(Fintype.card F : ℝ)^n| ≤
      (I.natDegree : ℝ)+(Nat.card (RayGroup I h) : ℝ)*((I.natDegree+h : ℕ) : ℝ)*r^n := by
  let G := RayGroup I h
  let : Fintype G := rayGroupFintype hI h
  let : Finite (Additive G) := Finite.of_equiv G Additive.ofMul
  let S : Finset (AddChar (Additive G) ℂ) := univ.erase 0
  let f (ψ : AddChar (Additive G) ℂ) : ℂ :=
    rayCharOfAddChar ψ g⁻¹*rayPrimeMoment I (h := h) (rayCharOfAddChar (G := G) ψ) n
  let q := (Fintype.card F : ℝ)
  let C := (Fintype.card G : ℝ)
  let W := (rayClassMoment I g n : ℝ)
  let E := (omittedFrobeniusDegrees I n : ℝ)
  have hg := rayClassMoment_inversion g hn
  change (Fintype.card G : ℂ)*(rayClassMoment I g n : ℂ)=∑ ψ : AddChar (Additive G) ℂ, f ψ at hg
  have hsplit : (∑ ψ : AddChar (Additive G) ℂ, f ψ) = (∑ ψ ∈ S, f ψ)+f 0 :=
    (sum_erase_add univ f (mem_univ 0)).symm
  have hz : f 0=(Fintype.card F : ℂ)^n-(omittedFrobeniusDegrees I n : ℂ) := by
    simp only [f,rayCharOfAddChar_zero,MonoidHom.one_apply,one_mul,rayPrimeMoment_principal hn]
  rw [hsplit,hz] at hg
  have hComplex : ((C*W-q^n+E : ℝ) : ℂ)=(∑ ψ ∈ S, f ψ) := by
    dsimp only [q,C,W,E]
    push_cast
    linear_combination hg
  have hCard : (S.card : ℝ) ≤ C := by
    have h := card_le_univ S
    rw [← Nat.card_eq_fintype_card (α := AddChar (Additive G) ℂ),card_ray_dual_generic G] at h
    dsimp only [C]
    exact_mod_cast h
  have hBound : ‖(∑ ψ ∈ S, f ψ)‖ ≤ C*(((I.natDegree+h : ℕ) : ℝ)*r^n) := by
    calc
      _ ≤ ∑ ψ ∈ S, ‖f ψ‖ := norm_sum_le _ _
      _ ≤ ∑ _ψ ∈ S, ((I.natDegree+h : ℕ) : ℝ)*r^n := by
        apply sum_le_sum
        intro ψ hψ
        have hχ : rayCharOfAddChar (G := G) ψ ≠ 1 :=
          mt (rayCharOfAddChar_eq_one_iff (G := G) ψ).mp (mem_erase.mp hψ).1
        dsimp only [f]
        rw [norm_mul,show ‖rayCharOfAddChar (G := G) ψ g⁻¹‖=1 from ψ.norm_apply _,one_mul]
        exact norm_rayPrimeMoment_le_of_radius hI hχ hn hr hR
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCard (by positivity)
  rw [← hComplex,Complex.norm_real,Real.norm_eq_abs] at hBound
  have hE : E≤I.natDegree := by
    dsimp only [E]
    exact_mod_cast omittedFrobeniusDegrees_le hI.ne_zero hn
  have hE0 : 0≤E := by positivity
  rw [Nat.card_eq_fintype_card (α := G)]
  change |C*W-q^n|≤(I.natDegree : ℝ)+C*((I.natDegree+h : ℕ) : ℝ)*r^n
  have hA := abs_le.mp hBound
  apply abs_le.mpr
  constructor <;> linarith only [hA.1,hA.2,hE,hE0]

/-- Total absolute error on the ordinary degree-n prime count. The
three terms are bad-prime defect, nonprincipal roots and the removal
of proper prime powers, all with their respective normalization. -/
def primeClassDefect (I : F[X]) (h n : ℕ) (r : ℝ) : ℝ :=
  (I.natDegree : ℝ)+(Nat.card (RayGroup I h) : ℝ)*
    (((I.natDegree+h : ℕ) : ℝ)*r^n+(Fintype.card F : ℝ)^(n/2+1))

theorem abs_prime_class_error_le_of_radius {I : F[X]} (hI : I.Monic) {h n : ℕ}
    (g : RayGroup I h) (hn : 0<n) {r : ℝ} (hr : 0≤r) (hR : RayRadius I h r) :
    |(Nat.card (RayGroup I h) : ℝ)*(n : ℝ)*(classPrimeSet I g n).card-(Fintype.card F : ℝ)^n| ≤
      primeClassDefect I h n r := by
  let C := (Nat.card (RayGroup I h) : ℝ)
  let W := (rayClassMoment I g n : ℝ)
  let Z := (classPrimeSet I g n).card
  let q := (Fintype.card F : ℝ)
  have hMinus : (n : ℝ)*Z≤W := by
    dsimp only [Z,W]
    exact_mod_cast prime_part_le_rayClassMoment g hn
  have hPlus : W≤(n : ℝ)*Z+q^(n/2+1) := by
    dsimp only [Z,W,q]
    exact_mod_cast rayClassMoment_le_prime_part g hn
  have hC : 0≤C := Nat.cast_nonneg _
  have hA := abs_le.mp (abs_weighted_class_error_le_of_radius hI g hn hr hR)
  change |C*(n : ℝ)*Z-q^n| ≤ (I.natDegree : ℝ)+C*((I.natDegree+h : ℕ)*r^n+q^(n/2+1))
  apply abs_le.mpr
  constructor <;> linarith only [hA.1,hA.2,
    mul_le_mul_of_nonneg_left hMinus hC,mul_le_mul_of_nonneg_left hPlus hC,
    mul_nonneg hC (pow_nonneg (show 0≤q by positivity) (n/2+1))]

/-- Relative class defect. Its denominator is the full q^n main
mass before passing to the chart probability. -/
def primeRelativeDefect (I : F[X]) (h n : ℕ) (r : ℝ) : ℝ :=
  primeClassDefect I h n r/(Fintype.card F : ℝ)^n

/-- Literal D-chart density, divided by its same-class main term,
has this quantitative two-sided error. -/
theorem abs_prime_chart_relative_error_le_of_radius {I : F[X]} (hI : I.Monic) {n h : ℕ}
    (hn : 0<n) (hcap : I.natDegree+h≤n) (D₀ : M F n) (hD : IsCoprime I D₀.1)
    {r : ℝ} (hr : 0≤r) (hR : RayRadius I h r) :
    |(n : ℝ)*(𝔼 x : V F (n-(I.natDegree+h)), primeChartIndicator D₀.1 I x) /
        inverseUnitFactor I hI.ne_zero-1| ≤ primeRelativeDefect I h n r := by
  let C := (Nat.card (RayGroup I h) : ℝ)
  let q := (Fintype.card F : ℝ)
  let Φ := inverseUnitFactor I hI.ne_zero
  let m := n-h-I.natDegree
  let Z := (Nat.card (PrimeChartFibre D₀ I h) : ℝ)
  have hm : n-(I.natDegree+h)=m := by dsimp only [m]; omega
  have hq : 0<q := by positivity
  have hΦ : 0<Φ := inverseUnitFactor_pos I hI.ne_zero
  have hMain : C*(Φ*q^m)=q^n := by
    rw [← mul_assoc,ray_card_mul_inverseUnitFactor hI h,← pow_add]
    congr 1
    dsimp only [m]
    omega
  have hB := abs_prime_class_error_le_of_radius hI (labelOfDegree I h n ⟨D₀,hD⟩) hn hr hR
  rw [← card_primeChartFibre_eq_classPrimeSet hI hn hcap D₀ hD] at hB
  rw [hm,expect_primeChartIndicator_eq_count]
  change |(n : ℝ)*(Z/q^m)/Φ-1| ≤ primeClassDefect I h n r/q^n
  have hEq : (n : ℝ)*(Z/q^m)/Φ-1=(C*(n : ℝ)*Z-q^n)/q^n := by
    rw [← hMain]
    let : Finite (RayGroup I h) := (rayGroupFintype hI h).finite
    have hC : C≠0 := by
      dsimp only [C]
      exact_mod_cast (Nat.card_pos (α := RayGroup I h)).ne'
    field_simp
  rw [hEq,abs_div,abs_of_pos (pow_pos hq n)]
  exact div_le_div_of_nonneg_right hB (pow_nonneg hq.le n)

end

end OddTwin.PrimeJetRangeLower
