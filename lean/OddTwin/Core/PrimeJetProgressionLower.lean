module

public import OddTwin.Core.PrimeJetFixedClass
public import OddTwin.Core.DoubleEmptyScaledPrimeSieve

import Mathlib.Tactic

/-! Exact finite unit and chart normalization of the fixed-class
prime lower. The modulus and top width are fixed before n grows. -/

@[expose] public section

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetFixedClass OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.PrimeJetMomentBounds
open OddTwin.ShortFrequencyTruncation OddTwin.OrthogonalPrimeSieve OddTwin.DiagonalPrimeSieveMass

namespace OddTwin.PrimeJetProgressionLower

noncomputable section

variable {F : Type*} [Field F]

abbrev ReducedRemainders (I : F[X]) := {r : V F I.natDegree // IsCoprime I r.1}

/-- Euclidean division of reduced monics by the fixed monic modulus:
one unit remainder and one arbitrary monic quotient. -/
def reducedMonicQuotientEquiv {I : F[X]} (hI : I.Monic) {n : ℕ} (hn : I.natDegree≤n) :
    ReducedAt I n ≃ ReducedRemainders I × M F (n-I.natDegree) := by
  let toFun (f : ReducedAt I n) : ReducedRemainders I × M F (n-I.natDegree) := by
    let r := f.1.1 %ₘ I
    have hr : r ∈ V F I.natDegree := Polynomial.mem_degreeLT.mpr
      ((degree_modByMonic_lt _ hI).trans_le degree_le_natDegree)
    have hres : residue I r=residue I f.1.1 := residue_modByMonic I _
    have hc : IsCoprime I r := isUnit_residue_iff.mp (hres ▸ (isUnit_residue_iff.mpr f.2))
    have hdeg : I.degree≤f.1.1.degree := by
      rw [degree_eq_natDegree hI.ne_zero,degree_eq_natDegree f.1.2.1.ne_zero,f.1.2.2]
      exact_mod_cast hn
    have hm : (f.1.1 /ₘ I).Monic := by
      rw [Monic,leadingCoeff_divByMonic_of_monic hI hdeg,f.1.2.1.leadingCoeff]
    exact ⟨⟨⟨r,hr⟩,hc⟩,⟨f.1.1 /ₘ I,hm,by rw [natDegree_divByMonic _ hI,f.1.2.2]⟩⟩
  refine Equiv.ofBijective toFun ⟨?_,?_⟩
  · intro a b hab
    have h₁ : a.1.1 %ₘ I=b.1.1 %ₘ I :=
      congrArg (fun p : ReducedRemainders I × M F (n-I.natDegree) => p.1.1.1) hab
    have h₂ : a.1.1 /ₘ I=b.1.1 /ₘ I :=
      congrArg (fun p : ReducedRemainders I × M F (n-I.natDegree) => p.2.1) hab
    exact Subtype.ext (Subtype.ext (by
      rw [← modByMonic_add_div a.1.1 I,← modByMonic_add_div b.1.1 I,h₁,h₂]))
  · rintro ⟨r,z⟩
    let f := I*z.1+r.1.1
    have hdeg : (I*z.1).natDegree=n := by rw [hI.natDegree_mul z.2.1,z.2.2,Nat.add_sub_of_le hn]
    have hr : r.1.1.degree<I.degree := by
      rw [degree_eq_natDegree hI.ne_zero]
      exact Polynomial.mem_degreeLT.mp r.1.2
    have hr' : r.1.1.degree<(I*z.1).degree := by
      rw [degree_eq_natDegree (hI.mul z.2.1).ne_zero,hdeg]
      exact hr.trans_le (degree_le_natDegree.trans (by exact_mod_cast hn))
    have hm : f.Monic := (hI.mul z.2.1).add_of_left hr'
    have hdn : f.natDegree=n := (natDegree_add_eq_left_of_degree_lt hr').trans hdeg
    have hres : residue I f=residue I r.1.1 := by
      apply residue_eq_iff.mpr
      change I ∣ I*z.1+r.1.1-r.1.1
      rw [add_sub_cancel_right]
      exact dvd_mul_right _ _
    have hc : IsCoprime I f := isUnit_residue_iff.mp (hres ▸ (isUnit_residue_iff.mpr r.2))
    let ff : ReducedAt I n := ⟨⟨f,hm,hdn⟩,hc⟩
    have hdiv := div_modByMonic_unique z.1 r.1.1 hI
      (f := f) ⟨by dsimp only [f]; ring,hr⟩
    exact ⟨ff,Prod.ext (Subtype.ext (Subtype.ext hdiv.2)) (Subtype.ext hdiv.1)⟩

/-- At the minimal fitting degree the label count is exactly the
unit-remainder count times q^h, with no asymptotic. -/
theorem card_rayGroup_eq_unit_remainders [Fintype F] {I : F[X]} (hI : I.Monic) (h : ℕ) :
    Nat.card (RayGroup I h) = Nat.card (ReducedRemainders I)*Fintype.card F^h := by
  let n := I.natDegree+h
  let e : ReducedAt I n ≃ RayGroup I h := Equiv.ofBijective (labelOfDegree I h n)
    ⟨by
      intro a b he
      have hh : h≤n := by dsimp [n]; omega
      obtain ⟨hdiv,hsmall⟩ := (labelOfDegree_eq_iff hh a b).mp he
      apply Subtype.ext
      apply Subtype.ext
      apply sub_eq_zero.mp
      by_contra hz
      have hd := natDegree_le_of_dvd hdiv hz
      have hs := Polynomial.mem_degreeLT.mp hsmall
      rw [degree_eq_natDegree hz,show n-h=I.natDegree by dsimp [n]; omega] at hs
      exact (not_le_of_gt (by exact_mod_cast hs)) hd,
      labelOfDegree_surjective hI le_rfl⟩
  rw [← Nat.card_congr e,
    Nat.card_congr (reducedMonicQuotientEquiv hI (show I.natDegree≤n by dsimp [n]; omega)),
    Nat.card_prod,show n-I.natDegree=h by dsimp [n]; omega,
    Nat.card_eq_fintype_card (α := M F h),card_M]

variable [Fintype F]

/-- The complete coefficient box has its exact short divisibility
probability, as the full-direction case of the checked CRT fibre. -/
theorem expect_full_box_divisibility {I : F[X]} (hI : I.Monic) {s : ℕ}
    (hs : I.natDegree≤s) :
    (𝔼 x : V F s, if I ∣ x.1 then (1 : ℝ) else 0)=1/(Fintype.card F : ℝ)^I.natDegree := by
  let U : Submodule F (V F s) := ⊤
  let : Fintype U := Fintype.ofFinite _
  have hS : Function.Surjective ((residueLinear s hI).comp U.subtype) := by
    intro y
    obtain ⟨x,hx⟩ := residueLinear_surjective hI hs y
    exact ⟨⟨x,Submodule.mem_top⟩,hx⟩
  let e : U ≃ V F s := Submodule.topEquiv.toEquiv
  have hE := Fintype.expect_equiv e
    (fun x : U => if I ∣ x.1.1 then (1 : ℝ) else 0)
    (fun x : V F s => if I ∣ x.1 then (1 : ℝ) else 0) (fun _ => rfl)
  exact hE.symm.trans (by simpa only [zero_add] using expect_affine_divisibility U hI hS 0)

omit [Fintype F] in
theorem coprime_iff_avoids_fixed_factors {I : F[X]} (hI : I ≠ 0) (x : F[X]) :
    IsCoprime I x ↔ ∀ P ∈ labelledFactors I hI, ¬ P.1∣x := by
  constructor
  · intro h P hP hx
    have hpI := ((Polynomial.mem_normalizedFactors_iff hI).mp
      ((mem_labelledFactors hI P).mp hP)).2.2
    obtain ⟨a,b,hab⟩ := h
    have h := dvd_add (dvd_mul_of_dvd_right hpI a) (dvd_mul_of_dvd_right hx b)
    rw [hab] at h
    exact P.2.2.not_isUnit (isUnit_of_dvd_one h)
  · intro h
    by_contra hc
    have hN : ¬ IsUnit (gcd I x) := fun hu => hc ((gcd_isUnit_iff I x).mp hu)
    obtain ⟨P,hPm,hPi,hP⟩ := (gcd I x).exists_monic_irreducible_factor hN
    let P' : MonicPrime F := ⟨P,hPm,hPi⟩
    have hPmem : P' ∈ labelledFactors I hI :=
      (mem_labelledFactors hI P').mpr ((Polynomial.mem_normalizedFactors_iff hI).mpr
        ⟨hPi,hPm,hP.trans (gcd_dvd_left I x)⟩)
    exact h P' hPmem (hP.trans (gcd_dvd_right I x))

/-- Exact local Euler product for the unit remainder density of
an arbitrary monic modulus, including repeated prime factors. -/
theorem expect_coprime_remainder {I : F[X]} (hI : I.Monic) :
    (𝔼 x : V F I.natDegree, if IsCoprime I x.1 then (1 : ℝ) else 0) =
      ∏ P ∈ labelledFactors I hI.ne_zero, (1-reciprocalPrimeWeight P) := by
  let S := labelledFactors I hI.ne_zero
  let e (P : MonicPrime F) (x : V F I.natDegree) : ℝ := if P.1∣x.1 then 1 else 0
  let p (P : MonicPrime F) : ℝ := reciprocalPrimeWeight P
  have hHits (T : Finset (MonicPrime F)) (hT : T⊆S) :
      (𝔼 x : V F I.natDegree, ∏ P ∈ T, e P x)=∏ P ∈ T, p P := by
    let L := productLabel T
    have hLm : L.Monic := productLabel_monic T
    have hLI : L ∣ I := (primeSubset_prod_dvd_iff T I).mpr fun P hP =>
      ((Polynomial.mem_normalizedFactors_iff hI.ne_zero).mp
        ((mem_labelledFactors hI.ne_zero P).mp (hT hP))).2.2
    have hLe := natDegree_le_of_dvd hLI hI.ne_zero
    have hEq (x : V F I.natDegree) :
        (∏ P ∈ T, e P x)=if L∣x.1 then (1 : ℝ) else 0 := by
      by_cases hx : L∣x.1
      · rw [ite_eq_left hx]
        exact prod_eq_one (fun P hP => ite_eq_left ((primeSubset_prod_dvd_iff T x.1).mp hx P hP))
      · rw [ite_eq_right hx]
        have hh : ¬ ∀ P ∈ T, P.1∣x.1 := fun h => hx ((primeSubset_prod_dvd_iff T x.1).mpr h)
        push Not at hh
        obtain ⟨P,hP,hPx⟩ := hh
        exact prod_eq_zero hP (ite_eq_right hPx)
    calc
      _ = 𝔼 x : V F I.natDegree, if L ∣ x.1 then (1 : ℝ) else 0 :=
        expect_congr rfl (fun x _ => hEq x)
      _ = 1/(Fintype.card F : ℝ)^L.natDegree := expect_full_box_divisibility hLm hLe
      _ = _ := by simp only [L,productLabel_natDegree,p,reciprocalPrimeWeight,prod_div_distrib,
        prod_const_one,prod_pow_eq_pow_sum]
  have hExpected := expect_prod_affine_of_joint S e p (fun _ => -1) (fun _ => 1) hHits
  simp only [neg_one_mul,← sub_eq_add_neg,add_comm] at hExpected
  have hg (x : V F I.natDegree) :
      (if IsCoprime I x.1 then (1 : ℝ) else 0)= ∏ P ∈ S, (1-e P x) := by
    by_cases hx : IsCoprime I x.1
    · rw [ite_eq_left hx]
      symm
      apply prod_eq_one
      intro P hP
      simp only [e,ite_eq_right ((coprime_iff_avoids_fixed_factors hI.ne_zero x.1).mp hx P hP),sub_zero]
    · rw [ite_eq_right hx]
      symm
      have hx' : ¬ ∀ P ∈ S, ¬ P.1∣x.1 := fun h =>
        hx ((coprime_iff_avoids_fixed_factors hI.ne_zero x.1).mpr h)
      push Not at hx'
      obtain ⟨P,hP,hPx⟩ := hx'
      exact prod_eq_zero hP (by simp [e,hPx])
  exact (expect_congr rfl (fun x _ => hg x)).trans hExpected

/-- The exact equality between the class count main factor and the
inverse local survival factor appearing in the scaled prime sieve. -/
theorem ray_card_mul_inverseUnitFactor {I : F[X]} (hI : I.Monic) (h : ℕ) :
    (Nat.card (RayGroup I h) : ℝ)*inverseUnitFactor I hI.ne_zero =
      (Fintype.card F : ℝ)^(I.natDegree+h) := by
  have hC := expect_coprime_remainder hI
  let U := ReducedRemainders I
  let J := labelledFactors I hI.ne_zero
  let W := ∏ P ∈ J, (1-reciprocalPrimeWeight P)
  let q := (Fintype.card F : ℝ)
  have hW : 0<W := prod_pos (fun P _ => sub_pos.mpr (reciprocalPrimeWeight_lt_one P))
  have hq : 0<q := by positivity
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ← Fintype.card_subtype,← Nat.card_eq_fintype_card (α := U),card_V,Nat.cast_pow] at hC
  change (Nat.card U : ℝ)/q^I.natDegree=W at hC
  have hr := (div_eq_iff (pow_ne_zero _ hq.ne')).mp hC
  have hInv : inverseUnitFactor I hI.ne_zero=1/W := by
    change (∏ P ∈ J, 1/(1-reciprocalPrimeWeight P))=1/W
    rw [prod_div_distrib,prod_const_one]
  rw [card_rayGroup_eq_unit_remainders hI h,Nat.cast_mul,Nat.cast_pow,hInv,hr]
  change (W*q^I.natDegree)*q^h*(1/W)=q^(I.natDegree+h)
  rw [pow_add]
  field_simp

/-- Prime choices in the literal free coefficient chart. -/
abbrev PrimeChartFibre {n : ℕ} (D₀ : M F n) (I : F[X]) (h : ℕ) :=
  {x : V F (n-h-I.natDegree) // Irreducible (D₀.1+I*x.1)}

/-- Fixed-class prime cardinality is exactly the cardinality of the
actual uniform affine chart subsequently conditioned on primality. -/
theorem card_primeChartFibre_eq_classPrimeSet {I : F[X]} (hI : I.Monic)
    {n h : ℕ} (hn : 0<n) (hcap : I.natDegree+h≤n) (D₀ : M F n) (hD : IsCoprime I D₀.1) :
    Nat.card (PrimeChartFibre D₀ I h)=
      (classPrimeSet I (labelOfDegree I h n ⟨D₀,hD⟩) n).card := by
  let d : ReducedAt I n := ⟨D₀,hD⟩
  let g := labelOfDegree I h n d
  let S := classPrimeSet I g n
  let e := ConditionalSmoothingBox.conditionedEquiv (Nat.sub_le n h) D₀ I hI.ne_zero
  have hh : h≤n := by omega
  let toFun (x : PrimeChartFibre D₀ I h) : S := by
    let b := e x.1
    have hval : b.1.1=D₀.1+I*x.1.1 := rfl
    have hbI : IsCoprime I b.1.1 := isUnit_residue_iff.mp
      ((residue_eq_iff.mpr b.2.1) ▸ (isUnit_residue_iff.mpr hD))
    let f : ReducedAt I n := ⟨b.1,hbI⟩
    have hf : labelOfDegree I h n f=g := (labelOfDegree_eq_iff hh f d).mpr b.2
    have hprime : Irreducible b.1.1 := by rw [hval]; exact x.2
    have hdvd : b.1.1.natDegree ∣ n := by rw [b.1.2.2]
    have hp : b.1.1 ∈ completePrimes F n :=
      (mem_completePrimes hn).mpr ⟨b.1.2.1,hprime,hdvd⟩
    refine ⟨b.1.1,mem_filter.mpr ⟨hp,b.1.2.2,?_⟩⟩
    exact ⟨⟨b.1.2.1,hbI⟩,by simpa only [f,labelOfDegree,pow_one] using hf⟩
  have hInj : Function.Injective toFun := by
    intro x y hxy
    have hxy' := congrArg (fun z : S => z.1) hxy
    change D₀.1+I*x.1.1=D₀.1+I*y.1.1 at hxy'
    have he := hxy'
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hI.ne_zero (add_left_cancel he)))
  have hSurj : Function.Surjective toFun := by
    intro P
    obtain ⟨hIn,hDeg,hLabel⟩ := mem_filter.mp P.2
    obtain ⟨hm,hi,_⟩ := (mem_completePrimes hn).mp hIn
    obtain ⟨hPR,hPRL⟩ := hLabel
    let f : ReducedAt I n := ⟨⟨P.1,hm,hDeg⟩,hPR.2⟩
    have hf : labelOfDegree I h n f=g := by simpa only [f,labelOfDegree,pow_one] using hPRL
    let b : ConditionalSmoothingBox.Conditioned n D₀ I (n-h) :=
      ⟨f.1,(labelOfDegree_eq_iff hh f d).mp hf⟩
    obtain ⟨x,hx⟩ := e.surjective b
    have hxe : D₀.1+I*x.1=P.1 := congrArg
      (fun z : ConditionalSmoothingBox.Conditioned n D₀ I (n-h) => z.1.1) hx
    have hix : Irreducible (D₀.1+I*x.1) := hxe ▸ hi
    exact ⟨⟨x,hix⟩,Subtype.ext hxe⟩
  have hc := Nat.card_congr (Equiv.ofBijective toFun ⟨hInj,hSurj⟩)
  exact hc.trans (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])

theorem expect_primeChartIndicator_eq_count {n h : ℕ} (D₀ : M F n) (I : F[X]) :
    (𝔼 x : V F (n-h-I.natDegree), primeChartIndicator D₀.1 I x) =
      (Nat.card (PrimeChartFibre D₀ I h) : ℝ)/(Fintype.card F : ℝ)^(n-h-I.natDegree) := by
  simp only [primeChartIndicator]
  rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one,← Fintype.card_subtype,← Nat.card_eq_fintype_card (α := PrimeChartFibre D₀ I h),
    card_V,Nat.cast_pow]

omit [Fintype F] in
/-- A prime of larger degree than the modulus can occur only in a
reduced chart. This is exact, independent of the growing threshold. -/
theorem prime_chart_centre_coprime {I : F[X]} (hI : I.Monic) {n h : ℕ}
    (hdeg : I.natDegree<n) (D₀ : M F n) (x : V F (n-h-I.natDegree))
    (hx : Irreducible (D₀.1+I*x.1)) : IsCoprime I D₀.1 := by
  let f := (ConditionalSmoothingBox.conditionedEquiv (Nat.sub_le n h) D₀ I hI.ne_zero) x
  have hfn : (D₀.1+I*x.1).natDegree=n := f.1.2.2
  have hc : IsCoprime (D₀.1+I*x.1) I := by
    by_contra hh
    have hd := natDegree_le_of_dvd (hx.dvd_iff_not_isCoprime.mpr hh) hI.ne_zero
    exact (not_le_of_gt hdeg) (hfn ▸ hd)
  apply isUnit_residue_iff.mp
  exact (residue_eq_iff.mpr f.2.1) ▸ (isUnit_residue_iff.mpr hc.symm)

/-- Outside the reduced classes, the literal primality probability is
zero once the prime degree exceeds that of the modulus. -/
theorem expect_primeChartIndicator_eq_zero_of_not_coprime {I : F[X]} (hI : I.Monic) {n h : ℕ}
    (hdeg : I.natDegree<n) (D₀ : M F n) (hD : ¬IsCoprime I D₀.1) :
    (𝔼 x : V F (n-h-I.natDegree), primeChartIndicator D₀.1 I x)=0 := by
  calc
    _ = 𝔼 _x : V F (n-h-I.natDegree), (0 : ℝ) := by
      apply expect_congr rfl
      intro x _
      exact ite_eq_right (fun hx => hD (prime_chart_centre_coprime hI hdeg D₀ x hx))
    _ = 0 := by simp

/-- The exact eventually-positive lower input for the literal
monic prime chart. The threshold may depend on the fixed modulus
I and fixed digit width h. It is uniform only over the admissible
centres of those fixed classes. -/
theorem eventually_fixed_prime_chart_density {I : F[X]} (hI : I.Monic) (h : ℕ) :
    ∃ N : ℕ, ∀ n≥N, ∀ (D₀ : M F n), IsCoprime I D₀.1 →
      inverseUnitFactor I hI.ne_zero/(2*(n : ℝ)) ≤
        𝔼 x : V F (n-(I.natDegree+h)), primeChartIndicator D₀.1 I x := by
  obtain ⟨N,hN⟩ := eventually_fixed_class_prime_lower hI h
  refine ⟨max N (I.natDegree+h)+1,fun n hn D₀ hD => ?_⟩
  have hNn : N≤n := (le_max_left _ _).trans (Nat.le_of_lt hn)
  have hcap : I.natDegree+h≤n := (le_max_right _ _).trans (Nat.le_of_lt hn)
  have hn0 : 0<n := Nat.zero_lt_of_lt hn
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn0
  let C := (Nat.card (RayGroup I h) : ℝ)
  let q := (Fintype.card F : ℝ)
  let Φ := inverseUnitFactor I hI.ne_zero
  let m := n-h-I.natDegree
  let Z := (Nat.card (PrimeChartFibre D₀ I h) : ℝ)
  have hm : n-(I.natDegree+h)=m := by dsimp only [m]; omega
  have hq : 0<q := by positivity
  let : Finite (RayGroup I h) := (rayGroupFintype hI h).finite
  have hC : 0<C := by
    dsimp only [C]
    exact_mod_cast (Nat.card_pos (α := RayGroup I h))
  have hFlow := hN n hNn (labelOfDegree I h n ⟨D₀,hD⟩)
  rw [← card_primeChartFibre_eq_classPrimeSet hI hn0 hcap D₀ hD] at hFlow
  have hflow : q^n≤2*(C*(n : ℝ)*Z) := by
    dsimp only [q,C,Z]
    exact_mod_cast hFlow
  have hPhi : C*Φ=q^(I.natDegree+h) := ray_card_mul_inverseUnitFactor hI h
  have hsplit : I.natDegree+h+m=n := by dsimp only [m]; omega
  have hprod : C*(Φ*q^m)=q^n := by rw [← mul_assoc,hPhi,← pow_add,hsplit]
  have hZ : Φ*q^m≤2*(n : ℝ)*Z := (mul_le_mul_iff_right₀ hC).mp <| by
    rw [hprod]
    exact hflow.trans_eq (by ring)
  rw [hm,expect_primeChartIndicator_eq_count]
  change Φ/(2*(n : ℝ))≤Z/q^m
  exact (div_le_div_iff₀ (by positivity) (pow_pos hq _)).mpr (hZ.trans_eq (by ring))

end

end OddTwin.PrimeJetProgressionLower
