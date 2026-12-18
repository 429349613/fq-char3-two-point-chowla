module

public import OddTwin.Core.TwoCopyCollisionCount
import all OddTwin.Core.CartierWronskian
import all OddTwin.Core.LocalDerivativeJets
import Mathlib.Tactic

/-!
# Exact finite Wronskian image in a short Cartier slice

The bounded-surjectivity argument uses a polynomial primitive after
multiplication by a Frobenius power and successively lifts a congruence
modulo the separable denominator. It is algebraic and includes the strict
degree cutoff; it makes no smoothness or equidistribution claim.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical RatFunc
open OddTwin.CartierWronskian (wronskian cartier cartier_mul_pow cartier_add cartier_rationalDerivative
  rationalDerivative_quotient lastCoordinate)

noncomputable section

namespace OddTwin.CartierExactSourceSlice

variable {F : Type*} [Field F]

abbrev incl : F[X] →+* F⟮X⟯ := algebraMap F[X] F⟮X⟯

private theorem degree_lt_of_natDegree_lt {A : F[X]} {m : ℕ} (h : A.natDegree < m) :
    A.degree < (m : WithBot ℕ) :=
  (degree_le_of_natDegree_le le_rfl).trans_lt (Nat.cast_lt.mpr h)

section PolynomialPrimitive

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]

/-- A polynomial with zero Cartier coordinate has no coefficients at
the obstructed exponents. This reuses the established polynomial
Frobenius decomposition and its coefficient formula. -/
theorem coeff_zero_of_cartier_zero {A : F[X]} (hA : cartier (p := p) (incl A) = 0)
    (k : ℕ) (hk : ((k+1 : ℕ) : F) = 0) : A.coeff k = 0 := by
  obtain ⟨u, rfl⟩ := OddTwin.CartierWronskian.polynomialSplit_surjective (p := p) A
  have hu : u (lastCoordinate p) = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [← OddTwin.CartierWronskian.expansion_of_polynomials,
      OddTwin.CartierWronskian.cartier_expansion] at hA
    simpa only [map_zero] using hA
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hmod : (k%p+1)%p = 0 := by
    have hh := Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff F p _).mp hk)
    rw [Nat.add_mod k 1 p, Nat.mod_eq_of_lt hp] at hh
    exact hh
  have hrem : k%p+1 = p := by
    have hz := Nat.mod_lt k (by omega : 0 < p)
    by_contra h
    have hl : k%p+1 < p := by omega
    rw [Nat.mod_eq_of_lt hl] at hmod
    omega
  have hindex : p*(k/p)+(lastCoordinate p).val = k := by
    have h := Nat.mod_add_div k p
    change p*(k/p)+(p-1) = k
    omega
  rw [← hindex, OddTwin.CartierWronskian.polynomialSplit_coeff, hu, coeff_zero,
    zero_pow (by omega : p ≠ 0)]

/-- A strict polynomial degree cutoff on a Cartier-zero polynomial
gives a polynomial primitive with just one more available exponent. -/
theorem exists_bounded_polynomial_primitive {A : F[X]} {N : ℕ} (hA : A ∈ V F N)
    (hC : cartier (p := p) (incl A) = 0) :
    ∃ P ∈ V F (N+1), P.derivative = A := by
  let P := ∑ i ∈ range N, monomial (i+1) (A.coeff i / ((i+1 : ℕ) : F))
  refine ⟨P, (V F (N+1)).sum_mem (fun i hi => ?_), ?_⟩
  · rw [Polynomial.mem_degreeLT]
    exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.mp hi))
  · have ht (i : ℕ) :
        (monomial (i+1) (A.coeff i / ((i+1 : ℕ) : F))).derivative = monomial i (A.coeff i) := by
      rw [derivative_monomial, Nat.add_sub_cancel]
      by_cases h : ((i+1 : ℕ) : F) = 0
      · simp [h, coeff_zero_of_cartier_zero hC i h]
      · rw [div_mul_cancel₀ _ h]
    dsimp only [P]
    rw [derivative_sum]
    simp_rw [ht]
    ext i
    rw [finsetSum_coeff]
    by_cases hi : i ∈ range N
    · rw [Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hj
        simp [coeff_monomial, hj]
    · have hi' : N ≤ i := Nat.le_of_not_lt (fun h => hi (mem_range.mpr h))
      have hz : A.coeff i = 0 := by
        rw [Polynomial.mem_degreeLT, degree_lt_iff_coeff_zero] at hA
        exact hA i (by exact_mod_cast hi')
      rw [hz]
      exact Finset.sum_eq_zero fun j hj => by
        have hn : j ≠ i := fun h => hi (h ▸ hj)
        simp [coeff_monomial, hn]

end PolynomialPrimitive

section FrobeniusLift

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p]

/-- Frobenius is bijective modulo a finite-field monic separable
polynomial, including a product of distinct irreducibles. Choose a
root with canonical degree bound. -/
theorem exists_frobenius_lift_mod {B : F[X]} [Fintype F] (hB : B.Monic)
    (hs : B.Separable) (A : F[X]) :
    ∃ R ∈ V F B.natDegree, B ∣ A-R^p := by
  let _ : Finite (AdjoinRoot B) := Finite.of_injective _
    (AdjoinRoot.powerBasisAux' hB).equivFun.injective
  let powP := fun r : AdjoinRoot B => r^p
  have hpinj : Function.Injective powP := by
    intro a b he
    obtain ⟨a', rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨b', rfl⟩ := AdjoinRoot.mk_surjective b
    change AdjoinRoot.mk B a' ^ p = AdjoinRoot.mk B b' ^ p at he
    rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub, ← sub_pow_char] at he
    have hd := (AdjoinRoot.mk_eq_zero.mp he)
    rw [hs.squarefree.dvd_pow_iff_dvd (Fact.out : Nat.Prime p).ne_zero] at hd
    exact sub_eq_zero.mp (by rw [← map_sub]; exact AdjoinRoot.mk_eq_zero.mpr hd)
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hpinj (AdjoinRoot.mk B A)
  obtain ⟨R, hR⟩ := AdjoinRoot.mk_surjective r
  let S := R %ₘ B
  have hs' : AdjoinRoot.mk B S = AdjoinRoot.mk B R := by
    apply sub_eq_zero.mp
    rw [← map_sub, AdjoinRoot.mk_eq_zero]
    exact dvd_modByMonic_sub _ _
  refine ⟨S, ?_, ?_⟩
  · rw [Polynomial.mem_degreeLT, ← degree_eq_natDegree hB.ne_zero]
    exact degree_modByMonic_lt _ hB
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, hs', hR, ← hr, sub_self]

omit [Fact (Nat.Prime p)] in
private theorem dvd_successor_of_dvd_derivative {B A : F[X]} (hs : B.Separable) {k : ℕ}
    (hk : 0 < k) (hkp : k < p) (hA : B^k ∣ A) (hD : B^k ∣ A.derivative) :
    B^(k+1) ∣ A := by
  obtain ⟨Y, rfl⟩ := hA
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hC : ((j+1 : ℕ) : F) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j+1) hkp)
      ((CharP.cast_eq_zero_iff F p _).mp h)
  have hc : IsCoprime B (C ((j+1 : ℕ) : F)) := by
    refine ⟨0, C (((j+1 : ℕ) : F)⁻¹), ?_⟩
    rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hC, map_one]
  have hd : B^j * B ∣ B^j * (C ((j+1 : ℕ) : F)*B.derivative*Y + B*Y.derivative) := by
    convert hD using 1
    · rw [pow_succ]
    · rw [derivative_mul, derivative_pow, Nat.succ_sub_one, pow_succ (n := j)]
      ring
  rw [mul_dvd_mul_iff_left (pow_ne_zero _ hs.ne_zero)] at hd
  have hBY : B ∣ C ((j+1 : ℕ) : F)*B.derivative*Y := by
    simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_right B Y.derivative)
  have hY : B ∣ Y := (hc.mul_right hs).dvd_of_dvd_mul_left hBY
  rw [pow_succ]
  exact mul_dvd_mul_left _ hY

omit [Fact (Nat.Prime p)] in
/-- If the derivative is divisible by B^k, and A is already a
multiple of the separable B, successively lifting each digit below
the characteristic gives divisibility by B^(k+1). -/
theorem dvd_power_of_dvd_derivative {B A : F[X]} (hs : B.Separable) (hA : B ∣ A)
    (k : ℕ) (hk : k+1 < p) (hD : B^k ∣ A.derivative) : B^(k+1) ∣ A := by
  induction k with
  | zero => simpa only [zero_add, pow_one] using hA
  | succ k ih =>
    have hD' : B^k ∣ A.derivative :=
      (show B^k ∣ B^(k+1) by rw [pow_succ]; exact dvd_mul_right _ _).trans hD
    exact dvd_successor_of_dvd_derivative (k := k+1) hs (by omega) (by omega) (ih (by omega) hD') hD

end FrobeniusLift

section Image

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]

/-- Cartier vanishes on the rational differential with denominator B². -/
def CartierExact (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]
    (B Z : F[X]) : Prop :=
  cartier (p := p) (incl Z / (incl B)^2) = 0

omit [Fact p.Prime] [CharP F p] [PerfectRing F p] in
/-- An explicit upper bound for the Wronskian of a strict polynomial
box. The strict cutoff at infinity is part of the result. -/
theorem wronskian_mem_strict_box {B Y : F[X]} {d : ℕ}
    (hb : 0 < B.natDegree) (hd : 0 < d)
    (hY : Y ∈ V F (B.natDegree+d)) :
    wronskian B Y ∈ V F (2*B.natDegree+d-1) := by
  by_cases h0 : Y = 0
  · simp [h0, OddTwin.CartierWronskian.wronskian]
  have hy : Y.natDegree < B.natDegree+d :=
    (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hY)
  have h₁ := natDegree_mul_le_of_le (p := B) le_rfl (natDegree_derivative_le Y)
  have h₂ := natDegree_mul_le_of_le (q := Y) (natDegree_derivative_le B) le_rfl
  apply Polynomial.mem_degreeLT.mpr
  apply degree_lt_of_natDegree_lt
  rw [OddTwin.CartierWronskian.wronskian]
  exact (natDegree_sub_le _ _).trans_lt (max_lt (h₁.trans_lt (by omega)) (h₂.trans_lt (by omega)))

/-- Wronskians always satisfy exactness with the indicated denominator. -/
theorem wronskian_cartier_exact (B Y : F[X]) : CartierExact p B (wronskian B Y) := by
  unfold CartierExact
  rw [← rationalDerivative_quotient]
  exact cartier_rationalDerivative _

/-- The exact Wronskian image of a bounded polynomial box, with its
strict degree condition at infinity. This proves the local algebraic
image equality used in Chen's smooth numerator slice argument. -/
theorem wronskian_image_iff_strict_cartier_slice [Fintype F]
    {B Z : F[X]} (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) {d : ℕ} (hd : 0 < d) :
    (∃ Y ∈ V F (B.natDegree+d), wronskian B Y = Z) ↔
      Z ∈ V F (2*B.natDegree+d-1) ∧ CartierExact p B Z := by
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨wronskian_mem_strict_box hb hd hY, wronskian_cartier_exact B Y⟩
  · rintro ⟨hZ, hC⟩
    let b := B.natDegree
    have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    have hsplit₂ : p*b = (p-2)*b+2*b := calc
      _ = ((p-2)+2)*b := by rw [show p-2+2=p by omega]
      _ = _ := Nat.add_mul _ _ _
    have hsplit₁ : p*b = (p-1)*b+b := calc
      _ = ((p-1)+1)*b := by rw [show p-1+1=p by omega]
      _ = _ := by rw [Nat.add_mul, one_mul]
    have hmap : incl (Z*B^(p-2)) = (incl B)^p * (incl Z/(incl B)^2) := by
      rw [map_mul, map_pow, show (incl B)^p = (incl B)^(p-2)*(incl B)^2 by
        rw [← pow_add, show p-2+2=p by omega]]
      field_simp [RatFunc.algebraMap_ne_zero hB.ne_zero]
    have hCP : cartier (p := p) (incl (Z*B^(p-2))) = 0 := by
      rw [hmap, cartier_mul_pow]
      exact mul_eq_zero.mpr (Or.inr hC)
    have hb' : 0 < b := hb
    have hZdeg : Z.natDegree < 2*b+d-1 := by
      by_cases hz : Z = 0
      · rw [hz, natDegree_zero]
        omega
      · exact (natDegree_lt_iff_degree_lt hz).mpr (Polynomial.mem_degreeLT.mp hZ)
    have hP : Z*B^(p-2) ∈ V F (p*b+d-1) := by
      apply Polynomial.mem_degreeLT.mpr
      apply degree_lt_of_natDegree_lt
      have h := natDegree_mul_le_of_le (p := Z) le_rfl (natDegree_pow_le (p := B) (n := p-2))
      change _ ≤ Z.natDegree+(p-2)*b at h
      omega
    obtain ⟨A, hA, hA'⟩ := exists_bounded_polynomial_primitive hP hCP
    have hAA : A ∈ V F (p*b+d) := by
      rw [show p*b+d=p*b+d-1+1 by omega]
      exact hA
    obtain ⟨R, hR, hAR⟩ := exists_frobenius_lift_mod (p := p) hB hs A
    have hderiv : (A-R^p).derivative = Z*B^(p-2) := by
      rw [derivative_sub, derivative_pow, CharP.cast_eq_zero F p,C_0,zero_mul,zero_mul,sub_zero,hA']
    have hpow : B^(p-2+1) ∣ A-R^p :=
      dvd_power_of_dvd_derivative hs hAR (p-2) (by omega)
        (by rw [hderiv]; exact dvd_mul_left _ _)
    rw [show p-2+1=p-1 by omega] at hpow
    obtain ⟨Y,hY⟩ := hpow
    have hRR : R^p ∈ V F (p*b+d) := by
      rw [Polynomial.mem_degreeLT]
      apply degree_lt_of_natDegree_lt
      have hRdeg : R.natDegree < b := by
        by_cases hr : R = 0
        · simpa [hr] using hb'
        · exact (natDegree_lt_iff_degree_lt hr).mpr (Polynomial.mem_degreeLT.mp hR)
      exact (natDegree_pow_le.trans_lt (Nat.mul_lt_mul_of_pos_left hRdeg (by omega))).trans_le
        (Nat.le_add_right _ _)
    have hAY := (V F (p*b+d)).sub_mem hAA hRR
    rw [hY] at hAY
    have hYn : Y ∈ V F (b+d) := by
      by_cases hz : Y = 0
      · simp [hz]
      · have h := (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ hB.ne_zero) hz)).mpr
          (Polynomial.mem_degreeLT.mp hAY)
        rw [natDegree_mul (pow_ne_zero _ hB.ne_zero) hz, natDegree_pow] at h
        change (p-1)*b+Y.natDegree < p*b+d at h
        exact Polynomial.mem_degreeLT.mpr (degree_lt_of_natDegree_lt (by omega))
    refine ⟨Y,hYn,?_⟩
    have hcast : ((p-1 : ℕ) : F) = -1 := by
      rw [Nat.cast_sub (by omega), CharP.cast_eq_zero F p, Nat.cast_one, zero_sub]
    rw [hY, derivative_mul, derivative_pow, hcast, map_neg, map_one,
      show p-1-1=p-2 by omega] at hderiv
    have hBp : B^(p-1) = B^(p-2)*B := by
      rw [← pow_succ, show p-2+1=p-1 by omega]
    rw [hBp] at hderiv
    apply mul_left_cancel₀ (pow_ne_zero (p-2) hB.ne_zero)
    calc
      _ = (B^(p-2)*B)*Y.derivative + ((-1 : F[X])*B^(p-2)*B.derivative)*Y := by
        rw [OddTwin.CartierWronskian.wronskian]
        ring
      _ = _ := by linear_combination hderiv

end Image

section LiteralCRT

variable {n m : ℕ}

/-- The affine congruence/top-digit fibre with base U₀ and m free
coefficients after the multiplier I. -/
abbrev LiteralCRTBox (U₀ : V F n) (I : F[X]) (m : ℕ) :=
  {U : V F n // I ∣ U.val-U₀.val ∧ U.val-U₀.val ∈ V F (I.natDegree+m)}

theorem mem_box_mul_iff {I y : F[X]} (hI : I ≠ 0) (m : ℕ) :
    I*y ∈ V F (I.natDegree+m) ↔ y ∈ V F m := by
  simpa only [expand_one, TwoCopyCollisionCount.kernelLength, Nat.add_sub_cancel_left,
    Nat.sub_self, Nat.add_zero, Nat.div_one] using
      TwoCopyCollisionCount.mem_box_mul_expand_iff (m := I.natDegree+m) (x := y) hI
        (p := 1) Nat.one_pos

/-- The literal source congruence fibre is the affine image of an
unrestricted m-coordinate box. -/
def literalCRTBoxEquiv (U₀ : V F n) (I : F[X]) (hI : I ≠ 0)
    (hn : I.natDegree+m ≤ n) : V F m ≃ LiteralCRTBox U₀ I m := by
  let f (y : V F m) : LiteralCRTBox U₀ I m := by
    have hy := (mem_box_mul_iff hI m).mpr y.property
    have hy' : I*y.val ∈ V F n := by
      rw [Polynomial.mem_degreeLT] at hy ⊢
      exact hy.trans_le (by exact_mod_cast hn)
    have ha : U₀.val+I*y.val-U₀.val = I*y.val := by ring
    exact ⟨⟨U₀.val+I*y.val, (V F n).add_mem U₀.property hy'⟩,
      by change I ∣ U₀.val+I*y.val-U₀.val ∧ U₀.val+I*y.val-U₀.val ∈ V F (I.natDegree+m)
         rw [ha]
         exact ⟨dvd_mul_right _ _, hy⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hh := congrArg (fun U : LiteralCRTBox U₀ I m => U.val.val) h
    change U₀.val+I*x.val = U₀.val+I*y.val at hh
    exact Subtype.ext (mul_left_cancel₀ hI (add_left_cancel hh))
  · intro U
    obtain ⟨y,hy⟩ := U.property.1
    have hy' := (mem_box_mul_iff hI m).mp (hy ▸ U.property.2)
    refine ⟨⟨y,hy'⟩, Subtype.ext (Subtype.ext ?_)⟩
    change U₀.val+I*y=U.val.val
    linear_combination -hy

theorem literalCRTBoxEquiv_apply_val (U₀ : V F n) (I : F[X]) (hI : I ≠ 0)
    (hn : I.natDegree+m ≤ n) (y : V F m) :
    (literalCRTBoxEquiv U₀ I hI hn y).val.val = U₀.val + I*y.val := rfl

/-- A derivative-zero multiplier passes unchanged through the row
Wronskian, in particular when the modulus is a p-th power. -/
theorem wronskian_add_derivative_zero_mul (B U I Y : F[X]) (hI' : I.derivative = 0) :
    wronskian B (U+I*Y) = wronskian B U + I*wronskian B Y := by
  simp only [OddTwin.CartierWronskian.wronskian, derivative_add, derivative_mul, hI', zero_mul]
  ring

theorem literalCRT_Wronskian_apply (B : F[X]) (U₀ : V F n) (I : F[X]) (hI : I ≠ 0)
    (hI' : I.derivative=0) (hn : I.natDegree+m ≤ n) (y : V F m) :
    wronskian B (literalCRTBoxEquiv U₀ I hI hn y).val.val =
      wronskian B U₀.val+I*wronskian B y.val := by
  rw [literalCRTBoxEquiv_apply_val, wronskian_add_derivative_zero_mul _ _ _ _ hI']

section Exact

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p] [Fintype F]

/-- Exact affine image in the original CRT source coordinates. -/
theorem literalCRT_Wronskian_image_iff
    {B I K : F[X]} (U₀ : V F n) (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    {d : ℕ} (hd : 0 < d) (hI : I ≠ 0) (hI' : I.derivative=0) (hn : I.natDegree+(B.natDegree+d) ≤ n) :
    (∃ U : LiteralCRTBox U₀ I (B.natDegree+d), wronskian B U.val.val = K) ↔
      ∃ Z ∈ V F (2*B.natDegree+d-1), CartierExact p B Z ∧ K = wronskian B U₀.val+I*Z := by
  let e := literalCRTBoxEquiv U₀ I hI hn
  have hw (y : V F (B.natDegree+d)) :
      wronskian B (e y).val.val = wronskian B U₀.val+I*wronskian B y.val :=
    literalCRT_Wronskian_apply B U₀ I hI hI' hn y
  constructor
  · rintro ⟨U,hU⟩
    obtain ⟨y,rfl⟩ := e.surjective U
    rw [hw] at hU
    exact ⟨wronskian B y.val, wronskian_mem_strict_box hb hd y.property,
      wronskian_cartier_exact B y.val, hU.symm⟩
  · rintro ⟨Z,hz,hc,rfl⟩
    obtain ⟨y,hy,hy'⟩ := (wronskian_image_iff_strict_cartier_slice (p := p) hB hs hb hd).mpr ⟨hz,hc⟩
    exact ⟨e ⟨y,hy⟩, (hw ⟨y,hy⟩).trans (congrArg (fun t => wronskian B U₀.val+I*t) hy')⟩

/-- The literal source gives equal cardinality to every Cartier-slice
point, using the previously verified Wronskian kernel-box count. -/
theorem card_literalCRT_Wronskian_fibre
    {B I Z : F[X]} (U₀ : V F n) (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    {d : ℕ} (hd : 0 < d) (hI : I ≠ 0) (hI' : I.derivative=0) (hn : I.natDegree+(B.natDegree+d) ≤ n)
    (hZ : Z ∈ V F (2*B.natDegree+d-1)) (hC : CartierExact p B Z) :
    Nat.card {U : LiteralCRTBox U₀ I (B.natDegree+d) //
      wronskian B U.val.val = wronskian B U₀.val+I*Z} =
      (Fintype.card F)^((d+(p-1))/p) := by
  let e := literalCRTBoxEquiv U₀ I hI hn
  have he : {y : V F (B.natDegree+d) // TwoCopyCollisionCount.cofactorDifferential B y.val = -Z} ≃
      {U : LiteralCRTBox U₀ I (B.natDegree+d) //
        wronskian B U.val.val = wronskian B U₀.val+I*Z} := by
    refine e.subtypeEquiv fun y => ?_
    rw [literalCRT_Wronskian_apply B U₀ I hI hI' hn y]
    have hsign : TwoCopyCollisionCount.cofactorDifferential B y.val = -wronskian B y.val := by
      rw [TwoCopyCollisionCount.cofactorDifferential, OddTwin.CartierWronskian.wronskian]
      ring
    rw [hsign, neg_inj, add_right_inj, mul_right_inj' hI]
  obtain ⟨y,hy,hy'⟩ := (wronskian_image_iff_strict_cartier_slice (p := p) hB hs hb hd).mpr ⟨hZ,hC⟩
  have hdiff : TwoCopyCollisionCount.cofactorDifferential B (⟨y,hy⟩ : V F (B.natDegree+d)).val = -Z := by
    change TwoCopyCollisionCount.cofactorDifferential B y = -Z
    rw [← hy', TwoCopyCollisionCount.cofactorDifferential, OddTwin.CartierWronskian.wronskian]
    ring
  rw [← Nat.card_congr he, Nat.card_congr (TwoCopyCollisionCount.fibreEquivKernel B _ ⟨y,hy⟩ hdiff),
    TwoCopyCollisionCount.card_kernel_box (Fact.out : Nat.Prime p).pos B hs,
    TwoCopyCollisionCount.kernelLength, Nat.add_sub_cancel_left]

omit [Fintype F] in
private theorem cartierExact_sub_wronskian_iff (B K U : F[X]) :
    CartierExact p B (K-wronskian B U) ↔ CartierExact p B K := by
  unfold CartierExact
  rw [map_sub, sub_div]
  change (OddTwin.CartierWronskian.cartierAddHom (p := p))
    (incl K/(incl B)^2-incl (wronskian B U)/(incl B)^2) = 0 ↔ _
  rw [map_sub]
  change cartier (p := p) (incl K/(incl B)^2)-cartier (p := p) (incl (wronskian B U)/(incl B)^2) = 0 ↔ _
  have hw : cartier (p := p) (incl (wronskian B U)/(incl B)^2) = 0 := wronskian_cartier_exact B U
  rw [hw, sub_zero]

omit [Fintype F] in
private theorem cartierExact_power_mul_iff (B M Z : F[X]) (hM : M ≠ 0) :
    CartierExact p B (M^p*Z) ↔ CartierExact p B Z := by
  unfold CartierExact
  rw [map_mul, map_pow, mul_div_assoc, cartier_mul_pow, mul_eq_zero]
  exact or_iff_right (RatFunc.algebraMap_ne_zero hM)

/-- The image written directly as a Cartier-zero congruence class
with fixed top coefficients, rather than as an existential quotient. -/
theorem literalCRT_Wronskian_image_iff_short_slice
    {B M K : F[X]} (U₀ : V F n) (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    {d : ℕ} (hd : 0 < d) (hM : M ≠ 0) (hn : (M^p).natDegree+(B.natDegree+d) ≤ n) :
    (∃ U : LiteralCRTBox U₀ (M^p) (B.natDegree+d), wronskian B U.val.val = K) ↔
      CartierExact p B K ∧ M^p ∣ K-wronskian B U₀.val ∧
        K-wronskian B U₀.val ∈ V F ((M^p).natDegree+(2*B.natDegree+d-1)) := by
  have hI : M^p ≠ 0 := pow_ne_zero _ hM
  have hI' : (M^p).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F p, C_0, zero_mul, zero_mul]
  rw [literalCRT_Wronskian_image_iff U₀ hB hs hb hd hI hI' hn]
  constructor
  · rintro ⟨Z, hz, hc, rfl⟩
    have hdiff : wronskian B U₀.val+M^p*Z-wronskian B U₀.val = M^p*Z := by ring
    refine ⟨?_, by rw [hdiff]; exact dvd_mul_right _ _, ?_⟩
    · apply (cartierExact_sub_wronskian_iff B _ U₀.val).mp
      rw [hdiff]
      exact (cartierExact_power_mul_iff B M Z hM).mpr hc
    · rw [hdiff]
      exact (mem_box_mul_iff hI _).mpr hz
  · rintro ⟨hc, hdvd, hz⟩
    obtain ⟨Z,hZ⟩ := hdvd
    rw [hZ] at hz
    refine ⟨Z,(mem_box_mul_iff hI _).mp hz,?_ ,?_⟩
    · apply (cartierExact_power_mul_iff B M Z hM).mp
      rw [← hZ]
      exact (cartierExact_sub_wronskian_iff B K U₀.val).mpr hc
    · linear_combination hZ

end Exact

end LiteralCRT

section TopSplit

private theorem wronskian_natDegree_le_top {B Y : F[X]} {b j : ℕ}
    (hb : 0 < b) (hj : 0 < j) (hB : B.natDegree ≤ b) (hY : Y.natDegree ≤ j) :
    (wronskian B Y).natDegree ≤ b+j-1 := by
  have h₁ := natDegree_mul_le_of_le hB (natDegree_derivative_le Y)
  have h₂ := natDegree_mul_le_of_le (natDegree_derivative_le B) hY
  rw [OddTwin.CartierWronskian.wronskian]
  exact (natDegree_sub_le _ _).trans (max_le (h₁.trans (by omega)) (h₂.trans (by omega)))

private theorem top_wronskian_coeff_eq {B Y : F[X]} {b j : ℕ}
    (hb : 0 < b) (hj : 0 < j) (hB : B.natDegree ≤ b) (hY : Y.natDegree ≤ j) :
    (wronskian B Y).coeff (b+j-1) =
      B.coeff b * Y.coeff j * ((j : F)-(b : F)) := by
  have hB' : B.derivative.natDegree ≤ b-1 := (natDegree_derivative_le _).trans (by omega)
  have hY' : Y.derivative.natDegree ≤ j-1 := (natDegree_derivative_le _).trans (by omega)
  rw [OddTwin.CartierWronskian.wronskian, coeff_sub]
  rw [show b+j-1 = b+(j-1) by omega, coeff_mul_add_eq_of_natDegree_le hB hY']
  rw [show b+(j-1) = (b-1)+j by omega, coeff_mul_add_eq_of_natDegree_le hB' hY]
  rw [coeff_derivative, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ j),
    Nat.sub_add_cancel (by omega : 1 ≤ b)]
  rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  ring

/-- The source exponent of the highest available free Wronskian
coefficient. At most one position is skipped. -/
def topFreeSourceDegree (F : Type*) [Field F] (b d : ℕ) : ℕ :=
  if (((d-1 : ℕ) : F) = 0) then b+d-2 else b+d-1

/-- Index of the highest available free coefficient in the
unmultiplied Wronskian. -/
def topFreeWronskianDegree (F : Type*) [Field F] (b d : ℕ) : ℕ :=
  b+topFreeSourceDegree F b d-1

private theorem topFreeSourceDegree_spec {b d : ℕ} (hb : 0 < b) (hd : 2 ≤ d) :
    0 < topFreeSourceDegree F b d ∧ topFreeSourceDegree F b d < b+d ∧
      (topFreeSourceDegree F b d : F)-(b : F) ≠ 0 := by
  by_cases h : (((d-1 : ℕ) : F) = 0)
  · rw [topFreeSourceDegree, ite_eq_left h]
    refine ⟨by omega, by omega, ?_⟩
    have hcast : ((d-2 : ℕ) : F) = -1 := by
      have h' := h
      rw [show d-1=(d-2)+1 by omega, Nat.cast_add, Nat.cast_one] at h'
      exact eq_neg_of_add_eq_zero_left h'
    rw [show b+d-2=b+(d-2) by omega, Nat.cast_add, hcast]
    convert neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0) using 1
    ring
  · rw [topFreeSourceDegree, ite_eq_right h]
    refine ⟨by omega, by omega, ?_⟩
    rw [show b+d-1=b+(d-1) by omega, Nat.cast_add, add_sub_cancel_left]
    exact h

/-- All free Wronskian coefficients lie at or below the stated last
free index, and the monomial at the selected source exponent has a
nonzero coefficient there. This also covers the one skipped exponent. -/
theorem topFreeWronskianDegree_spec {B : F[X]} (hB : B.Monic) (hb : 0 < B.natDegree)
    {d : ℕ} (hd : 2 ≤ d) :
    (∀ Y ∈ V F (B.natDegree+d), (wronskian B Y).degree ≤
      (topFreeWronskianDegree F B.natDegree d : WithBot ℕ)) ∧
    (Polynomial.X : F[X])^(topFreeSourceDegree F B.natDegree d) ∈ V F (B.natDegree+d) ∧
    (wronskian B ((Polynomial.X : F[X])^(topFreeSourceDegree F B.natDegree d))).coeff
      (topFreeWronskianDegree F B.natDegree d) ≠ 0 := by
  let b := B.natDegree
  let j := topFreeSourceDegree F b d
  let k := topFreeWronskianDegree F b d
  obtain ⟨hj, hjd, hcoef⟩ := topFreeSourceDegree_spec (F := F) hb hd
  have hj' : 0 < j := hj
  refine ⟨?_, ?_, ?_⟩
  · intro Y hY
    by_cases hy : Y = 0
    · simp [hy, OddTwin.CartierWronskian.wronskian]
    have hyn : Y.natDegree ≤ b+d-1 :=
      Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hy).mpr (Polynomial.mem_degreeLT.mp hY))
    have htop := wronskian_natDegree_le_top hb (show 0 < b+d-1 by omega) le_rfl hyn
    change (wronskian B Y).degree ≤ (k : WithBot ℕ)
    by_cases h : ((d-1 : ℕ) : F) = 0
    · have hk : k+1=b+(b+d-1)-1 := by
        dsimp only [k, topFreeWronskianDegree, topFreeSourceDegree]
        rw [ite_eq_left h]
        omega
      have hc : (wronskian B Y).coeff (b+(b+d-1)-1) = 0 := by
        rw [top_wronskian_coeff_eq hb (show 0 < b+d-1 by omega) le_rfl hyn,
          show b+d-1=b+(d-1) by omega, Nat.cast_add, add_sub_cancel_left, h, mul_zero]
      rw [degree_le_iff_coeff_zero]
      intro a ha
      have ha' : k < a := by exact_mod_cast ha
      rcases (show k+1 ≤ a by omega).eq_or_lt with he | hlt
      · rw [← he, hk]
        exact hc
      · exact coeff_eq_zero_of_natDegree_lt (htop.trans_lt (by omega))
    · have hk : k=b+(b+d-1)-1 := by
        dsimp only [k, topFreeWronskianDegree, topFreeSourceDegree]
        rw [ite_eq_right h]
      rw [hk]
      exact degree_le_of_natDegree_le htop
  · change (Polynomial.X : F[X])^j ∈ V F (b+d)
    apply Polynomial.mem_degreeLT.mpr
    rw [degree_X_pow]
    exact Nat.cast_lt.mpr hjd
  · change (wronskian B ((Polynomial.X : F[X])^j)).coeff (b+j-1) ≠ 0
    rw [top_wronskian_coeff_eq hb hj' le_rfl (le_of_eq (natDegree_X_pow j)),
      ← leadingCoeff, hB.leadingCoeff, coeff_X_pow, ite_eq_left rfl, one_mul, one_mul]
    exact hcoef

/-- The two adjacent positions have the expected characteristic
interpretation: the selected quotient exponent at infinity is
integrable. -/
theorem topFreeWronskian_degree_not_obstructed {p : ℕ} [CharP F p] {b d : ℕ}
    (hb : 0 < b) (hd : 2 ≤ d) :
    ¬p ∣ (topFreeWronskianDegree F b d+1-2*b) := by
  let j := topFreeSourceDegree F b d
  have hj : b ≤ j := by
    dsimp only [j, topFreeSourceDegree]
    split <;> omega
  have hD : (j : F)-(b : F) ≠ 0 := (topFreeSourceDegree_spec hb hd).2.2
  have hidx : topFreeWronskianDegree F b d+1-2*b = j-b := by
    dsimp only [topFreeWronskianDegree, j]
    omega
  rw [hidx, ← CharP.cast_eq_zero_iff F p _, Nat.cast_sub hj]
  exact hD

end TopSplit

section LiteralTop

variable {n d : ℕ}

/-- The highest free output coefficient in a CRT source box is
shifted by the congruence modulus degree. -/
def literalTopIndex (B I : F[X]) (d : ℕ) : ℕ :=
  I.natDegree + topFreeWronskianDegree F B.natDegree d

/-- All the higher coefficients are fixed to their values at the
base point of the same short input class. -/
theorem literalCRT_higher_coeffs_fixed {B I : F[X]} (U₀ : V F n)
    (hB : B.Monic) (hb : 0 < B.natDegree) (hd : 2 ≤ d)
    (hI : I ≠ 0) (hI' : I.derivative=0) (hn : I.natDegree+(B.natDegree+d) ≤ n)
    (U : LiteralCRTBox U₀ I (B.natDegree+d)) {k : ℕ} (hk : literalTopIndex B I d < k) :
    (wronskian B U.val.val).coeff k = (wronskian B U₀.val).coeff k := by
  obtain ⟨y,rfl⟩ := (literalCRTBoxEquiv U₀ I hI hn).surjective U
  rw [literalCRT_Wronskian_apply _ _ _ _ hI', coeff_add]
  have hdeg : (I*wronskian B y.val).degree ≤ (literalTopIndex B I d : WithBot ℕ) := by
    convert degree_mul_le_of_le (p := I) (q := wronskian B y.val)
      (degree_le_of_natDegree_le le_rfl) ((topFreeWronskianDegree_spec hB hb hd).1 _ y.property) using 1
    simp only [literalTopIndex, Nat.cast_add]
  rw [(degree_le_iff_coeff_zero _ _).mp hdeg k (by exact_mod_cast hk), add_zero]

private def coefficientHom (B I : F[X]) (m k : ℕ) : V F m →+ F where
  toFun y := (I*wronskian B y.val).coeff k
  map_zero' := by simp [OddTwin.CartierWronskian.wronskian]
  map_add' x y := by
    change (I*wronskian B (x.val+y.val)).coeff k =
      (I*wronskian B x.val).coeff k+(I*wronskian B y.val).coeff k
    rw [show wronskian B (x.val+y.val) = wronskian B x.val+wronskian B y.val by
      simp only [OddTwin.CartierWronskian.wronskian, derivative_add]; ring, mul_add, coeff_add]

/-- Every value of the actual highest free coefficient occurs equally
often in the literal constrained source. There is only one coefficient
of loss, including when the candidate exponent at infinity first
skips a position. -/
theorem card_literalCRT_top_coefficient_fibre [Fintype F] {B I : F[X]} (U₀ : V F n)
    (hB : B.Monic) (hb : 0 < B.natDegree) (hd : 2 ≤ d)
    (hI : I ≠ 0) (hI' : I.derivative=0) (hn : I.natDegree+(B.natDegree+d) ≤ n)
    (c : F) :
    Nat.card {U : LiteralCRTBox U₀ I (B.natDegree+d) //
      (wronskian B U.val.val).coeff (literalTopIndex B I d) = c} =
      (Fintype.card F)^(B.natDegree+d-1) := by
  let m := B.natDegree+d
  let j := topFreeSourceDegree F B.natDegree d
  let k := literalTopIndex B I d
  let t := topFreeWronskianDegree F B.natDegree d
  let f := coefficientHom B I m k
  let Y₀ : V F m := ⟨Polynomial.X^j, (topFreeWronskianDegree_spec hB hb hd).2.1⟩
  have hNZ : f Y₀ ≠ 0 := by
    have hdW : (wronskian B Y₀.val).natDegree ≤ t :=
      natDegree_le_of_degree_le ((topFreeWronskianDegree_spec hB hb hd).1 _ Y₀.property)
    change (I*wronskian B Y₀.val).coeff (I.natDegree+t) ≠ 0
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl hdW, ← leadingCoeff]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hI) (topFreeWronskianDegree_spec hB hb hd).2.2
  have hf : Function.Surjective f := by
    intro a
    let y : V F m := ⟨C (a/f Y₀)*Y₀.val, by
      simpa only [Polynomial.smul_eq_C_mul] using (V F m).smul_mem (a/f Y₀) Y₀.property⟩
    refine ⟨y,?_⟩
    have hsc : wronskian B (C (a/f Y₀)*Y₀.val) = C (a/f Y₀)*wronskian B Y₀.val := by
      simp only [OddTwin.CartierWronskian.wronskian, derivative_C_mul]
      ring
    change (I*wronskian B (C (a/f Y₀)*Y₀.val)).coeff k = a
    rw [hsc, show I*(C (a/f Y₀)*wronskian B Y₀.val) =
      C (a/f Y₀)*(I*wronskian B Y₀.val) by ring, coeff_C_mul]
    exact div_mul_cancel₀ _ hNZ
  let a := c-(wronskian B U₀.val).coeff k
  have he : {y : V F m // f y = a} ≃
      {U : LiteralCRTBox U₀ I m // (wronskian B U.val.val).coeff k = c} := by
    refine (literalCRTBoxEquiv U₀ I hI hn).subtypeEquiv fun y => ?_
    rw [literalCRT_Wronskian_apply _ _ _ _ hI', coeff_add]
    change f y = c-(wronskian B U₀.val).coeff k ↔ (wronskian B U₀.val).coeff k+f y = c
    constructor <;> intro hh <;> linear_combination hh
  obtain ⟨y,hy⟩ := hf a
  rw [← Nat.card_congr he, Nat.card_congr (OddTwin.LocalDerivativeJets.addFiberEquivKer f y hy)]
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective hf
  rw [Nat.card_eq_fintype_card (α := F), Nat.card_eq_fintype_card (α := V F m), card_V] at hcard
  have hpow : (Fintype.card F)^(m-1) * Fintype.card F = (Fintype.card F)^m := by
    rw [← pow_succ, Nat.sub_add_cancel (by dsimp [m]; omega)]
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hcard.trans hpow.symm)

/-- In a uniform literal source box, making its highest free output
coefficient nonzero costs exactly the factor q/(q−1), rather than
an unspecified top-digit loss. -/
theorem proportion_literalCRT_top_coefficient_nonzero [Fintype F] {B I : F[X]} (U₀ : V F n)
    (hB : B.Monic) (hb : 0 < B.natDegree) (hd : 2 ≤ d)
    (hI : I ≠ 0) (hI' : I.derivative=0) (hn : I.natDegree+(B.natDegree+d) ≤ n) :
    (Nat.card {U : LiteralCRTBox U₀ I (B.natDegree+d) //
      (wronskian B U.val.val).coeff (literalTopIndex B I d) ≠ 0} : ℚ) /
      (Nat.card (LiteralCRTBox U₀ I (B.natDegree+d)) : ℚ) =
      ((Fintype.card F : ℚ)-1)/(Fintype.card F : ℚ) := by
  classical
  let m := B.natDegree+d
  let Ω := LiteralCRTBox U₀ I m
  let P (U : Ω) := (wronskian B U.val.val).coeff (literalTopIndex B I d) = 0
  let : Fintype Ω := Fintype.ofEquiv (V F m) (literalCRTBoxEquiv U₀ I hI hn)
  have hzero : Nat.card {U : Ω // P U} = (Fintype.card F)^(m-1) :=
    card_literalCRT_top_coefficient_fibre U₀ hB hb hd hI hI' hn 0
  have hΩ : Nat.card Ω = (Fintype.card F)^m := by
    rw [← Nat.card_congr (literalCRTBoxEquiv U₀ I hI hn), Nat.card_eq_fintype_card, card_V]
  have hnon : Nat.card {U : Ω // ¬P U} = Nat.card Ω-Nat.card {U : Ω // P U} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  change (Nat.card {U : Ω // ¬P U} : ℚ)/(Nat.card Ω : ℚ) = _
  rw [hnon, hΩ, hzero, Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le _ _))]
  simp only [Nat.cast_pow]
  let q : ℚ := Fintype.card F
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp : q^m = q^(m-1)*q := by
    rw [← pow_succ, Nat.sub_add_cancel (by dsimp [m]; omega)]
  change (q^m-q^(m-1))/q^m = (q-1)/q
  rw [hp, show q^(m-1)*q-q^(m-1)=q^(m-1)*(q-1) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hq)

/-- If the fixed higher coefficients vanish, any nonzero choice of
the highest free coefficient fixes the degree exactly. -/
theorem literalCRT_natDegree_eq_of_top_nonzero {B I : F[X]} (U₀ : V F n)
    (hB : B.Monic) (hb : 0 < B.natDegree) (hd : 2 ≤ d)
    (hI : I ≠ 0) (hI' : I.derivative=0) (hn : I.natDegree+(B.natDegree+d) ≤ n)
    (hfixed : ∀ k, literalTopIndex B I d < k → (wronskian B U₀.val).coeff k = 0)
    (U : LiteralCRTBox U₀ I (B.natDegree+d))
    (htop : (wronskian B U.val.val).coeff (literalTopIndex B I d) ≠ 0) :
    (wronskian B U.val.val).natDegree = literalTopIndex B I d := by
  apply le_antisymm _ (le_natDegree_of_ne_zero htop)
  apply natDegree_le_of_degree_le
  rw [degree_le_iff_coeff_zero]
  intro k hk
  have hk' : literalTopIndex B I d < k := by exact_mod_cast hk
  rw [literalCRT_higher_coeffs_fixed U₀ hB hb hd hI hI' hn U hk', hfixed k hk']

end LiteralTop

section LeadingCompatibility

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]

/-- If a Cartier-zero numerator has degree at least twice the
denominator degree, its leading polynomial term at infinity is
integrable. This also covers a surviving fixed top digit rather than
the highest free digit. -/
theorem cartierExact_leading_degree_not_obstructed [Fintype F] {B Z : F[X]}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hdeg : 2*B.natDegree ≤ Z.natDegree) (hC : CartierExact p B Z) :
    ¬p ∣ Z.natDegree+1-2*B.natDegree := by
  intro hbad
  let b := B.natDegree
  let d := Z.natDegree+2-2*b
  have hd : 2 ≤ d := by dsimp only [d, b]; omega
  have hz : Z ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hZ : Z ∈ V F (2*b+d-1) := by
    apply Polynomial.mem_degreeLT.mpr
    apply degree_lt_of_natDegree_lt
    dsimp only [d, b]
    omega
  obtain ⟨Y,hY,hWy⟩ := (wronskian_image_iff_strict_cartier_slice (p := p) hB hs hb
    (by omega : 0 < d)).mpr ⟨hZ,hC⟩
  have ht := (topFreeWronskianDegree_spec hB hb hd).1 Y hY
  rw [hWy, degree_eq_natDegree hz] at ht
  have hobs : ((d-1 : ℕ) : F) = 0 := by
    apply (CharP.cast_eq_zero_iff F p _).mpr
    convert hbad using 1
    dsimp only [d,b]
    omega
  have hk : topFreeWronskianDegree F b d + 1 = Z.natDegree := by
    rw [topFreeWronskianDegree, topFreeSourceDegree, ite_eq_left hobs]
    dsimp only [d,b]
    omega
  have ht' : Z.natDegree ≤ topFreeWronskianDegree F b d := by exact_mod_cast ht
  omega

section Offset

variable {n d : ℕ} [Fintype F]

omit [Fintype F] in
private theorem wronskian_add_eq (B U C₀ : F[X]) :
    wronskian B (U+C₀) = wronskian B U+wronskian B C₀ := by
  simp only [OddTwin.CartierWronskian.wronskian, derivative_add]
  ring

/-- Affine exact image for a fixed common offset, for example the
monicizing leading monomial or an offset b_i^p G in a double-empty
critical numerator. No degree hypothesis on the offset is necessary. -/
theorem literalCRT_offset_Wronskian_image_iff_short_slice
    {B M K : F[X]} (U₀ : V F n) (C₀ : F[X]) (hB : B.Monic) (hs : B.Separable)
    (hb : 0 < B.natDegree) (hd : 0 < d) (hM : M ≠ 0)
    (hn : (M^p).natDegree+(B.natDegree+d) ≤ n) :
    (∃ U : LiteralCRTBox U₀ (M^p) (B.natDegree+d), wronskian B (U.val.val+C₀) = K) ↔
      CartierExact p B K ∧ M^p ∣ K-wronskian B (U₀.val+C₀) ∧
        K-wronskian B (U₀.val+C₀) ∈ V F ((M^p).natDegree+(2*B.natDegree+d-1)) := by
  have he :
      (∃ U : LiteralCRTBox U₀ (M^p) (B.natDegree+d), wronskian B (U.val.val+C₀) = K) ↔
      (∃ U : LiteralCRTBox U₀ (M^p) (B.natDegree+d), wronskian B U.val.val = K-wronskian B C₀) := by
    simp_rw [wronskian_add_eq, eq_sub_iff_add_eq]
  rw [he, literalCRT_Wronskian_image_iff_short_slice U₀ hB hs hb hd hM hn,
    cartierExact_sub_wronskian_iff]
  rw [show K-wronskian B C₀-wronskian B U₀.val=K-wronskian B (U₀.val+C₀) by rw [wronskian_add_eq]; ring]

/-- Uniform pushforward for the same fixed offset in the genuine
source, such as a particular double-empty critical numerator. -/
theorem card_literalCRT_offset_Wronskian_fibre
    {B I Z : F[X]} (U₀ : V F n) (C₀ : F[X]) (hB : B.Monic) (hs : B.Separable)
    (hb : 0 < B.natDegree) (hd : 0 < d) (hI : I ≠ 0) (hI' : I.derivative=0)
    (hn : I.natDegree+(B.natDegree+d) ≤ n)
    (hZ : Z ∈ V F (2*B.natDegree+d-1)) (hC : CartierExact p B Z) :
    Nat.card {U : LiteralCRTBox U₀ I (B.natDegree+d) //
      wronskian B (U.val.val+C₀) = wronskian B (U₀.val+C₀)+I*Z} =
      (Fintype.card F)^((d+(p-1))/p) := by
  have he (U : LiteralCRTBox U₀ I (B.natDegree+d)) :
      (wronskian B (U.val.val+C₀) = wronskian B (U₀.val+C₀)+I*Z) ↔
      (wronskian B U.val.val = wronskian B U₀.val+I*Z) := by
    rw [wronskian_add_eq, wronskian_add_eq]
    constructor <;> intro h <;> linear_combination h
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact card_literalCRT_Wronskian_fibre U₀ hB hs hb hd hI hI' hn hZ hC

end Offset

end LeadingCompatibility

section MonicNormalization

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]

/-- Scaling the numerator by a nonzero field constant preserves
the exact Cartier condition. -/
theorem cartierExact_const_mul_iff (B Z : F[X]) {a : F} (ha : a ≠ 0) :
    CartierExact p B (C a*Z) ↔ CartierExact p B Z := by
  have hC : incl (Polynomial.C a) = algebraMap F F⟮X⟯ a :=
    (IsScalarTower.algebraMap_apply F F[X] F⟮X⟯ a).symm
  have hroot : (frobeniusEquiv F p).symm a ≠ 0 := by
    intro h
    exact ha ((frobeniusEquiv F p).symm.injective (h.trans (map_zero _).symm))
  unfold CartierExact
  rw [map_mul, hC, mul_div_assoc, OddTwin.CartierWronskian.cartier_const_mul, mul_eq_zero]
  have hr := (algebraMap F F⟮X⟯).injective.ne hroot
  rw [map_zero] at hr
  exact or_iff_right hr

/-- After choosing a nonzero leading coefficient, scaling to monic
does not change the degree or the exact Cartier condition. -/
theorem normalize_monic_cartierExact {B Z : F[X]} (hZ : Z ≠ 0) (hC : CartierExact p B Z) :
    let K := C (Z.leadingCoeff⁻¹)*Z
    K.Monic ∧ K.natDegree = Z.natDegree ∧ CartierExact p B K := by
  have hl : Z.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hZ
  have hn : Z.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hl
  exact ⟨by rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl],
    natDegree_C_mul hn, (cartierExact_const_mul_iff B Z hn).mpr hC⟩

end MonicNormalization


/-- For a separable denominator, the critical numerator is a unit
modulo the denominator exactly when the original source is. -/
theorem isCoprime_wronskian_iff_source {B U : F[X]} (hs : B.Separable) :
    IsCoprime B (wronskian B U) ↔ IsCoprime B U := by
  rw [OddTwin.CartierWronskian.wronskian]
  constructor
  · rintro ⟨a,b,hab⟩
    refine ⟨a+b*U.derivative,-b*B.derivative,?_⟩
    rw [← hab]
    ring
  · intro h
    obtain ⟨a,b,hab⟩ := hs.mul_right h
    refine ⟨a+b*U.derivative,-b,?_⟩
    rw [← hab]
    ring

/-- Restricting the numerator to units at B already forces the input
to be a unit at any fixed factor E of B. -/
theorem source_coprime_of_wronskian_coprime {B E U : F[X]}
    (hs : B.Separable) (hE : E ∣ B) (hW : IsCoprime B (wronskian B U)) :
    IsCoprime E U := ((isCoprime_wronskian_iff_source hs).mp hW).of_isCoprime_of_dvd_left hE

end OddTwin.CartierExactSourceSlice
