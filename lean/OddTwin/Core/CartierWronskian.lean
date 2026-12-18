module

public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Cartier and Wronskian identities

This module uses the usual polynomial derivative and its extension to the
rational function field. The Cartier operator is defined by a proved unique
Frobenius-coordinate decomposition, not assumed as an input.
-/

public section

open scoped Polynomial RatFunc nonZeroDivisors
noncomputable section
open Polynomial

namespace OddTwin.CartierWronskian

section Wronskian

variable {R : Type*} [CommRing R]

/-- The Wronskian, with the sign convention of the paper. -/
def wronskian (B U : R[X]) : R[X] :=
  B * U.derivative - B.derivative * U

/-- Equation (2.13), valid without any restriction on the derivative of the shift. -/
theorem wronskian_quadratic_derivative
    (E₀ J D A C₀ R₀ h t : R[X]) (lam : R)
    (shift : J * C₀ - C lam * E₀ * A = h) :
    wronskian ((E₀ + J * t) * D) ((C₀ + C lam * A * t) * R₀) =
      wronskian (E₀ * D) (C₀ * R₀) +
        (C lam * wronskian (E₀ * D) (A * R₀) + wronskian (J * D) (C₀ * R₀)) * t +
        C lam * wronskian (J * D) (A * R₀) * t ^ 2 - D * R₀ * h * t.derivative := by
  rw [← shift]
  simp only [wronskian, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

end Wronskian

section RationalDerivative

variable {F : Type*} [Field F]

private abbrev includePolynomial : F[X] →+* F⟮X⟯ := algebraMap F[X] F⟮X⟯

private def polynomialDual (F : Type*) [Field F] : F[X] →+* DualNumber F⟮X⟯ where
  toFun f := ⟨includePolynomial f, includePolynomial f.derivative⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · exact map_add includePolynomial f g
    · change includePolynomial (f + g).derivative =
        includePolynomial f.derivative + includePolynomial g.derivative
      rw [derivative_add, map_add]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · exact map_mul includePolynomial f g
    · change includePolynomial (f * g).derivative =
        includePolynomial f * includePolynomial g.derivative +
          includePolynomial f.derivative * includePolynomial g
      rw [derivative_mul, map_add, map_mul, map_mul, add_comm]

private theorem polynomialDual_isUnit (q : F[X]⁰) :
    IsUnit (polynomialDual F q) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
  exact RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero q.property)

private noncomputable def rationalDual (F : Type*) [Field F] :
    F⟮X⟯ →+* DualNumber F⟮X⟯ :=
  IsLocalization.lift (M := F[X]⁰) polynomialDual_isUnit

private theorem rationalDual_algebraMap (f : F[X]) :
    rationalDual F (includePolynomial f) = polynomialDual F f :=
  IsLocalization.lift_eq polynomialDual_isUnit f

private theorem rationalDual_fst (z : F⟮X⟯) :
    (rationalDual F z).fst = z := by
  let projection : DualNumber F⟮X⟯ →+* F⟮X⟯ :=
    (TrivSqZeroExt.fstHom F⟮X⟯ F⟮X⟯ F⟮X⟯).toRingHom
  have h : projection.comp (rationalDual F) = RingHom.id F⟮X⟯ := by
    apply IsLocalization.ringHom_ext (M := F[X]⁰)
    refine RingHom.ext fun f => ?_
    change (rationalDual F (includePolynomial f)).fst = includePolynomial f
    rw [rationalDual_algebraMap]
    rfl
  exact DFunLike.congr_fun h z

/-- The derivative on the rational function field, extended by the localization
universal property using dual numbers. -/
noncomputable def rationalDerivative (z : F⟮X⟯) : F⟮X⟯ :=
  (rationalDual F z).snd

@[simp] theorem rationalDerivative_algebraMap (f : F[X]) :
    rationalDerivative (algebraMap F[X] F⟮X⟯ f) = algebraMap F[X] F⟮X⟯ f.derivative := by
  rw [rationalDerivative, rationalDual_algebraMap]
  rfl

@[simp] theorem rationalDerivative_zero :
    rationalDerivative (0 : F⟮X⟯) = 0 := by
  simp [rationalDerivative]

@[simp] theorem rationalDerivative_one :
    rationalDerivative (1 : F⟮X⟯) = 0 := by
  simp [rationalDerivative]

theorem rationalDerivative_add (u v : F⟮X⟯) :
    rationalDerivative (u + v) = rationalDerivative u + rationalDerivative v := by
  simp [rationalDerivative]

theorem rationalDerivative_mul (u v : F⟮X⟯) :
    rationalDerivative (u * v) = u * rationalDerivative v + rationalDerivative u * v := by
  simp only [rationalDerivative, map_mul, DualNumber.snd_mul, rationalDual_fst]

/-- Differentiation as an additive homomorphism. -/
noncomputable def rationalDerivativeAddHom : F⟮X⟯ →+ F⟮X⟯ where
  toFun := rationalDerivative
  map_zero' := rationalDerivative_zero
  map_add' := rationalDerivative_add

theorem rationalDerivative_pow (z : F⟮X⟯) (n : ℕ) :
    rationalDerivative (z ^ n) = (n : F⟮X⟯) * z ^ (n - 1) * rationalDerivative z := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (n := n + 1), rationalDerivative_mul, ih]
      simp only [Nat.add_one_sub_one, Nat.cast_succ, pow_succ]
      ring

@[simp] theorem rationalDerivative_X :
    rationalDerivative (RatFunc.X : F⟮X⟯) = 1 := by
  rw [← RatFunc.algebraMap_X, rationalDerivative_algebraMap, derivative_X, map_one]

@[simp] theorem rationalDerivative_natCast (n : ℕ) :
    rationalDerivative (n : F⟮X⟯) = 0 := by
  rw [← map_natCast includePolynomial n, rationalDerivative_algebraMap, derivative_natCast,
    map_zero]

theorem rationalDerivative_inv (z : F⟮X⟯) :
    rationalDerivative z⁻¹ = -rationalDerivative z / z ^ 2 := by
  by_cases h : z = 0
  · simp [h]
  · have hp := rationalDerivative_mul z z⁻¹
    rw [mul_inv_cancel₀ h, rationalDerivative_one] at hp
    apply (eq_div_iff (pow_ne_zero 2 h)).2
    calc
      rationalDerivative z⁻¹ * z ^ 2 = (z * rationalDerivative z⁻¹) * z := by ring
      _ = (-(rationalDerivative z * z⁻¹)) * z := by
        rw [eq_neg_of_add_eq_zero_left hp.symm]
      _ = -rationalDerivative z := by
        rw [neg_mul, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The Wronskian is the numerator of the derivative of a quotient. -/
theorem rationalDerivative_quotient (B U : F[X]) :
    rationalDerivative (algebraMap F[X] F⟮X⟯ U / algebraMap F[X] F⟮X⟯ B) =
      algebraMap F[X] F⟮X⟯ (wronskian B U) / (algebraMap F[X] F⟮X⟯ B) ^ 2 := by
  by_cases hB : B = 0
  · simp [hB]
  · have h : includePolynomial B ≠ 0 := RatFunc.algebraMap_ne_zero hB
    rw [div_eq_mul_inv, rationalDerivative_mul, rationalDerivative_inv]
    simp only [rationalDerivative_algebraMap, wronskian, map_sub, map_mul]
    field_simp
    ring

end RationalDerivative

section Cartier

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]

private def polynomialSplit (u : Fin p → F[X]) : F[X] :=
  ∑ i : Fin p, X ^ (i : ℕ) * (u i) ^ p

omit [PerfectRing F p] in
private theorem polynomialSplit_coeff (u : Fin p → F[X]) (j : Fin p) (n : ℕ) :
    (polynomialSplit u).coeff (p * n + j) = ((u j).coeff n) ^ p := by
  classical
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  rw [polynomialSplit, finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_X_pow_mul' _ _ _, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel,
      ← map_frobenius_expand p, coeff_map, coeff_expand_mul' hp]
    rfl
  · intro i _ hij
    rw [coeff_X_pow_mul' _ _ _]
    split_ifs with hi
    · rw [← map_frobenius_expand p, coeff_map, coeff_expand hp]
      have hd : ¬p ∣ p * n + (j : ℕ) - (i : ℕ) := by
        intro hd
        have he := congrArg (· % p) (Nat.sub_add_cancel hi)
        rw [Nat.add_mod _ (i : ℕ), Nat.mod_eq_zero_of_dvd hd, zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt i.isLt, Nat.add_mod (p * n) (j : ℕ),
          Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt] at he
        exact hij (Fin.ext he)
      rw [ite_eq_right hd, map_zero]
    · rfl
  · simp

private theorem polynomialSplit_injective :
    Function.Injective (polynomialSplit (F := F) (p := p)) := by
  intro u v h
  funext j
  ext n
  apply (frobeniusEquiv F p).injective
  change (u j).coeff n ^ p = (v j).coeff n ^ p
  rw [← polynomialSplit_coeff u j n, ← polynomialSplit_coeff v j n, h]

private theorem polynomialSplit_surjective :
    Function.Surjective (polynomialSplit (F := F) (p := p)) := by
  classical
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  intro f
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    obtain ⟨u, rfl⟩ := ihf
    obtain ⟨v, rfl⟩ := ihg
    refine ⟨fun i => u i + v i, ?_⟩
    simp only [polynomialSplit, add_pow_expChar, mul_add, Finset.sum_add_distrib]
  | monomial n a =>
    let j : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
    let w : F[X] := C ((frobeniusEquiv F p).symm a) * X ^ (n / p)
    refine ⟨fun i => if i = j then w else 0, ?_⟩
    rw [polynomialSplit, Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, ← C_mul_X_pow_eq_monomial]
      simp only [w, mul_pow, ← C_pow, frobeniusEquiv_symm_pow_p, ← pow_mul]
      rw [mul_left_comm, ← pow_add]
      congr 2
      simpa [j, Nat.mul_comm] using Nat.mod_add_div n p
    · intro i _ hij
      rw [ite_eq_right hij, zero_pow hp.ne', mul_zero]
    · simp

/-- The Frobenius-coordinate expansion in the rational function field. -/
noncomputable def expansion (u : Fin p → F⟮X⟯) : F⟮X⟯ :=
  ∑ i : Fin p, RatFunc.X ^ (i : ℕ) * (u i) ^ p

omit [PerfectRing F p] in
private theorem expansion_add (u v : Fin p → F⟮X⟯) :
    expansion (u + v) = expansion u + expansion v := by
  simp only [expansion, Pi.add_apply, add_pow_expChar, mul_add, Finset.sum_add_distrib]

omit [Fact p.Prime] [CharP F p] [PerfectRing F p] in
private theorem expansion_mul_pow (H : F⟮X⟯) (u : Fin p → F⟮X⟯) :
    expansion (fun i => H * u i) = H ^ p * expansion u := by
  simp only [expansion, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fact p.Prime] [CharP F p] [PerfectRing F p] in
private theorem expansion_of_polynomials (u : Fin p → F[X]) :
    expansion (fun i => includePolynomial (u i)) =
      includePolynomial (polynomialSplit u) := by
  simp only [expansion, polynomialSplit, map_sum, map_mul, map_pow, RatFunc.algebraMap_X]

private theorem expansion_surjective :
    Function.Surjective (expansion (F := F) (p := p)) := by
  intro z
  induction z using RatFunc.induction_on with
  | f α β hβ =>
    obtain ⟨u, hu⟩ := polynomialSplit_surjective (p := p) (α * β ^ (p - 1))
    refine ⟨fun j => (includePolynomial β)⁻¹ * includePolynomial (u j), ?_⟩
    rw [expansion_mul_pow, expansion_of_polynomials, hu, map_mul, map_pow]
    have h : includePolynomial β ≠ 0 := RatFunc.algebraMap_ne_zero hβ
    have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Nat.succ_sub_one, inv_pow, pow_succ, div_eq_mul_inv]
    field_simp

private theorem expansion_injective :
    Function.Injective (expansion (F := F) (p := p)) := by
  classical
  intro u v huv
  let d : F[X] := (∏ j, (u j).denom) * ∏ j, (v j).denom
  have hd : includePolynomial d ≠ 0 := RatFunc.algebraMap_ne_zero <|
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => RatFunc.denom_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => RatFunc.denom_ne_zero _)
  have hclear (w : Fin p → F⟮X⟯) (hw : ∀ j, (w j).denom ∣ d) :
      ∃ a : Fin p → F[X], ∀ j, includePolynomial (a j) = includePolynomial d * w j := by
    have h (j : Fin p) : ∃ a : F[X], includePolynomial a = includePolynomial d * w j := by
      obtain ⟨c, hc⟩ := hw j
      refine ⟨c * (w j).num, ?_⟩
      have hnd : includePolynomial (w j).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
      conv_rhs => rw [← (w j).num_div_denom]
      rw [hc, map_mul, map_mul]
      field_simp
    exact Classical.axiomOfChoice h
  obtain ⟨a, ha⟩ := hclear u fun j =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  obtain ⟨b, hb⟩ := hclear v fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have he : expansion (fun j => includePolynomial (a j)) =
      expansion (fun j => includePolynomial (b j)) := by
    simp only [ha, hb, expansion_mul_pow, huv]
  rw [expansion_of_polynomials, expansion_of_polynomials] at he
  have hab := polynomialSplit_injective (RatFunc.algebraMap_injective F he)
  funext j
  apply mul_left_cancel₀ hd
  rw [← ha j, ← hb j, hab]

/-- Every rational function has a unique expansion in the powers
`1,T,…,T^(p-1)` with coefficients that are `p`th powers. -/
theorem expansion_bijective :
    Function.Bijective (expansion (F := F) (p := p)) :=
  ⟨expansion_injective, expansion_surjective⟩

/-- The coordinate equivalence induced by the unique expansion. -/
noncomputable def expansionEquiv : (Fin p → F⟮X⟯) ≃ F⟮X⟯ :=
  Equiv.ofBijective expansion expansion_bijective

/-- The maximal exponent below the characteristic. -/
def lastCoordinate (p : ℕ) [Fact p.Prime] : Fin p :=
  ⟨p - 1, Nat.sub_lt (Fact.out (p := p.Prime) |>.pos) (by decide)⟩

/-- The last coordinate in (2.8). -/
noncomputable def cartier (z : F⟮X⟯) : F⟮X⟯ :=
  (expansionEquiv (F := F) (p := p)).symm z (lastCoordinate p)

theorem cartier_expansion (u : Fin p → F⟮X⟯) :
    cartier (expansion u) = u (lastCoordinate p) :=
  congrFun (Equiv.symm_apply_apply (expansionEquiv (F := F) (p := p)) u) _

theorem cartier_add (z w : F⟮X⟯) :
    cartier (p := p) (z + w) = cartier (p := p) z + cartier (p := p) w := by
  obtain ⟨a, rfl⟩ := expansion_surjective (p := p) z
  obtain ⟨b, rfl⟩ := expansion_surjective (p := p) w
  rw [← expansion_add, cartier_expansion, cartier_expansion, cartier_expansion]
  rfl

@[simp] theorem cartier_zero : cartier (p := p) (0 : F⟮X⟯) = 0 := by
  have h : expansion (0 : Fin p → F⟮X⟯) = 0 := by
    have hp : p ≠ 0 := Fact.out (p := p.Prime) |>.ne_zero
    simp [expansion, zero_pow hp]
  calc
    cartier (p := p) 0 = cartier (expansion (0 : Fin p → F⟮X⟯)) := congrArg _ h.symm
    _ = 0 := cartier_expansion _

/-- Cartier kills the lower Frobenius monomials and extracts the highest one. -/
theorem cartier_monomial (j : Fin p) (z : F⟮X⟯) :
    cartier (p := p) (RatFunc.X ^ (j : ℕ) * z ^ p) =
      if j = lastCoordinate p then z else 0 := by
  classical
  let u : Fin p → F⟮X⟯ := fun i => if i = j then z else 0
  have hp : p ≠ 0 := Fact.out (p := p.Prime) |>.ne_zero
  have h : expansion u = RatFunc.X ^ (j : ℕ) * z ^ p := by
    rw [expansion, Finset.sum_eq_single j]
    · simp [u]
    · intro i _ hij
      simp [u, hij, zero_pow hp]
    · simp
  rw [← h, cartier_expansion]
  simp [u, eq_comm]

theorem cartier_mul_pow (H Z : F⟮X⟯) :
    cartier (p := p) (H ^ p * Z) = H * cartier (p := p) Z := by
  obtain ⟨u, rfl⟩ := expansion_surjective (p := p) Z
  rw [← expansion_mul_pow, cartier_expansion, cartier_expansion]

theorem cartier_const_mul (a : F) (Z : F⟮X⟯) :
    cartier (p := p) ((algebraMap F F⟮X⟯) a * Z) =
      (algebraMap F F⟮X⟯) ((frobeniusEquiv F p).symm a) * cartier (p := p) Z := by
  rw [← cartier_mul_pow, ← map_pow, frobeniusEquiv_symm_pow_p]


/-- Cartier as an additive homomorphism. -/
noncomputable def cartierAddHom : F⟮X⟯ →+ F⟮X⟯ where
  toFun := cartier (p := p)
  map_zero' := cartier_zero
  map_add' := cartier_add

omit [Fact p.Prime] [PerfectRing F p] in
private theorem rationalDerivative_pow_char (z : F⟮X⟯) :
    rationalDerivative (z ^ p) = 0 := by
  rw [rationalDerivative_pow, CharP.cast_eq_zero F⟮X⟯ p, zero_mul, zero_mul]

omit [Fact p.Prime] [PerfectRing F p] in
private theorem rationalDerivative_monomial (j : ℕ) (z : F⟮X⟯) :
    rationalDerivative (RatFunc.X ^ j * z ^ p) =
      (j : F⟮X⟯) * RatFunc.X ^ (j - 1) * z ^ p := by
  rw [rationalDerivative_mul, rationalDerivative_pow_char (p := p), mul_zero, zero_add,
    rationalDerivative_pow, rationalDerivative_X, mul_one]

/-- The image of differentiation is contained in the kernel of Cartier. -/
theorem cartier_rationalDerivative (W : F⟮X⟯) :
    cartier (p := p) (rationalDerivative W) = 0 := by
  classical
  obtain ⟨u, rfl⟩ := expansion_surjective (p := p) W
  change cartierAddHom (p := p)
    (rationalDerivativeAddHom (∑ j : Fin p, RatFunc.X ^ j.val * u j ^ p)) = 0
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  change cartier (p := p) (rationalDerivative (RatFunc.X ^ (j : ℕ) * u j ^ p)) = 0
  rw [rationalDerivative_monomial]
  by_cases hj : (j : ℕ) = 0
  · simp [hj]
  · let i : Fin p := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
    have hi : i ≠ lastCoordinate p := by
      intro h
      have h' := congrArg Fin.val h
      change (j : ℕ) - 1 = p - 1 at h'
      have hlt := j.isLt
      omega
    let a : F⟮X⟯ := algebraMap F F⟮X⟯ ((frobeniusEquiv F p).symm (j.val : F))
    have ha : (j.val : F⟮X⟯) = a ^ p := by
      rw [show a = _ from rfl, ← map_pow, frobeniusEquiv_symm_pow_p, map_natCast]
    rw [ha, show a ^ p * RatFunc.X ^ (j.val - 1) * u j ^ p =
      RatFunc.X ^ i.val * (a * u j) ^ p by simp only [i, mul_pow]; ring]
    rw [cartier_monomial, ite_eq_right hi]

/-- A rational function has vanishing Cartier coordinate if and only if it is a
rational derivative. There is no separability assumption on that function. -/
theorem cartier_eq_zero_iff_derivative (Z : F⟮X⟯) :
    cartier (p := p) Z = 0 ↔ Z ∈ Set.range (rationalDerivative (F := F)) := by
  classical
  constructor
  · obtain ⟨u, rfl⟩ := expansion_surjective (p := p) Z
    intro hu
    rw [cartier_expansion] at hu
    let antiderivative (j : Fin p) : F⟮X⟯ :=
      if j = lastCoordinate p then 0
      else (RatFunc.X ^ (j.val + 1) * u j ^ p) * ((j.val + 1 : ℕ) : F⟮X⟯)⁻¹
    refine ⟨∑ j, antiderivative j, ?_⟩
    change rationalDerivativeAddHom (∑ j, antiderivative j) = expansion u
    rw [map_sum, expansion]
    apply Finset.sum_congr rfl
    intro j _
    change rationalDerivative (antiderivative j) = RatFunc.X ^ j.val * u j ^ p
    by_cases hj : j = lastCoordinate p
    · subst j
      have hp : p ≠ 0 := Fact.out (p := p.Prime) |>.ne_zero
      simp [antiderivative, hu, zero_pow hp]
    · have hjp : j.val + 1 < p := by
        have hlt := j.isLt
        have hneq : j.val ≠ p - 1 := fun h => hj (Fin.ext h)
        omega
      have hne : ((j.val + 1 : ℕ) : F⟮X⟯) ≠ 0 := by
        intro h
        have hd := (CharP.cast_eq_zero_iff F⟮X⟯ p _).mp h
        exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hjp) hd
      simp only [antiderivative, ite_eq_right hj, rationalDerivative_mul, rationalDerivative_inv,
        rationalDerivative_natCast, neg_zero, zero_div, mul_zero, zero_add]
      rw [rationalDerivative_pow_char (p := p), rationalDerivative_pow, rationalDerivative_X]
      simp only [mul_zero, mul_one, zero_add, Nat.add_sub_cancel]
      field_simp
  · rintro ⟨W, rfl⟩
    exact cartier_rationalDerivative W

end Cartier

section Trace

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]

/-- The characteristic-three inverse Frobenius in the paper's explicit form. -/
def inverseCubicFrobenius (a : ℕ) (x : F) : F :=
  x ^ 3 ^ (a - 1)

omit [Algebra (ZMod 3) F] in
theorem inverseCubicFrobenius_cube (a : ℕ) (ha : 1 ≤ a) (hq : Fintype.card F = 3 ^ a)
    (x : F) : inverseCubicFrobenius a x ^ 3 = x := by
  rw [inverseCubicFrobenius, ← pow_mul, ← pow_succ, Nat.sub_add_cancel ha, ← hq,
    FiniteField.pow_card]

/-- The trace remains onto, even when the degree of the extension is divisible by three. -/
theorem absoluteTrace_surjective : Function.Surjective (Algebra.trace (ZMod 3) F) :=
  Algebra.trace_surjective _ _

/-- The absolute trace is invariant under cubic Frobenius. -/
theorem absoluteTrace_cube (x : F) :
    Algebra.trace (ZMod 3) F (x ^ 3) = Algebra.trace (ZMod 3) F x := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) F) x

/-- The pullback identity at the trace level; composing with the standard
additive character gives equation (3.2). -/
theorem cubic_trace_pullback {J : Type*} (s : Finset J)
    (a : ℕ) (ha : 1 ≤ a) (hq : Fintype.card F = 3 ^ a) (c z : J → F) :
    Algebra.trace (ZMod 3) F (∑ j ∈ s, c j * z j ^ 3) =
      Algebra.trace (ZMod 3) F (∑ j ∈ s, inverseCubicFrobenius a (c j) * z j) := by
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← absoluteTrace_cube (inverseCubicFrobenius a (c j) * z j),
    mul_pow, inverseCubicFrobenius_cube a ha hq]

/-- The paper's standard additive character of the coefficient field. -/
noncomputable def traceCharacter : AddChar F ℂ :=
  (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Algebra.trace (ZMod 3) F).toAddMonoidHom

/-- Equation (3.2), with all finite coefficient vectors allowed. -/
theorem cubic_character_pullback {J : Type*} (s : Finset J)
    (a : ℕ) (ha : 1 ≤ a) (hq : Fintype.card F = 3 ^ a) (c z : J → F) :
    traceCharacter (∑ j ∈ s, c j * z j ^ 3) =
      traceCharacter (∑ j ∈ s, inverseCubicFrobenius a (c j) * z j) :=
  congrArg (ZMod.stdAddChar (N := 3)) (cubic_trace_pullback s a ha hq c z)

/-- All additive characters of a finite vector space are obtained uniquely
from a linear functional followed by the absolute-trace character. -/
theorem traceCharacter_dual_bijective (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] :
    Function.Bijective (fun f : V →ₗ[F] F => traceCharacter.compAddMonoidHom f.toAddMonoidHom) := by
  classical
  let b := Module.finBasis F V
  let equiv : (V →ₗ[F] F) ≃ V := (b.constr F).symm.toEquiv.trans b.equivFun.symm.toEquiv
  let _ : Fintype (V →ₗ[F] F) := Fintype.ofEquiv V equiv.symm
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  constructor
  · intro f g he
    ext x
    apply sub_eq_zero.mp
    apply (traceForm_nondegenerate (ZMod 3) F).1
    intro y
    have hy := ZMod.injective_stdAddChar
      (congrArg (fun χ : AddChar V ℂ => χ (y • x)) he)
    change Algebra.trace (ZMod 3) F (f (y • x)) =
      Algebra.trace (ZMod 3) F (g (y • x)) at hy
    rw [f.map_smul, g.map_smul, smul_eq_mul, smul_eq_mul] at hy
    rw [Algebra.traceForm_apply, sub_mul, map_sub, mul_comm (f x), mul_comm (g x), hy, sub_self]
  · exact Fintype.card_congr equiv

end Trace

section UnitCharacters

open UniqueFactorizationMonoid

variable {F : Type*} [Field F] [Fintype F]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq F[X] := Classical.decEq _

/-- The exact order of the unit group of a squarefree polynomial quotient
is the product of the orders of the residue-field unit groups. -/
theorem squarefree_quotient_units_card (E : F[X]) (hm : E.Monic) (hs : Squarefree E) :
    Nat.card (F[X] ⧸ Ideal.span {E})ˣ =
      ∏ f ∈ (normalizedFactors E).toFinset, (Fintype.card F ^ f.natDegree - 1) := by
  let S := (normalizedFactors E).toFinset
  let I (i : S) : Ideal F[X] := Ideal.span {i.val}
  have prop (i : S) : Irreducible i.val ∧ i.val.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
        (Multiset.mem_toFinset.mp i.property)).imp_right And.left
  have hc : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    change IsCoprime (Ideal.span {i.val}) (Ideal.span {j.val})
    rw [Ideal.isCoprime_span_singleton_iff]
    by_contra hn
    have hd := (prop i).1.dvd_iff_not_isCoprime.mpr hn
    have hass := ((prop i).1.dvd_irreducible_iff_associated (prop j).1).mp hd
    exact hij (Subtype.ext (eq_of_monic_of_associated (prop i).2 (prop j).2 hass))
  have hprod : ∏ i : S, i.val = E := by
    calc
      (∏ i : S, i.val) = S.prod id := Finset.prod_coe_sort S id
      _ = S.val.prod := (Finset.prod_val S).symm
      _ = (normalizedFactors E).prod := by
        have hnodup := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
        simp only [S, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      _ = E := by simpa [hm.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors E
  have hi : ∏ i : S, I i = ⨅ i : S, I i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I)
      (fun _ _ _ _ hij => hc hij)
  have hspan : Ideal.span {E} = ⨅ i : S, I i := by
    rw [← hi, ← hprod, ← Ideal.prod_span_singleton]
  let crt : (F[X] ⧸ Ideal.span {E}) ≃+* ∀ i : S, AdjoinRoot i.val :=
    (Ideal.quotEquivOfEq hspan).trans (Ideal.quotientInfRingEquivPiQuotient I hc)
  rw [Nat.card_congr ((Units.mapEquiv crt.toMulEquiv).trans MulEquiv.piUnits).toEquiv,
    Nat.card_pi]
  change (∏ i : S, Nat.card (AdjoinRoot i.val)ˣ) = ∏ f ∈ S, (_ : ℕ)
  rw [← Finset.prod_coe_sort S (fun f => Fintype.card F ^ f.natDegree - 1)]
  apply Finset.prod_congr rfl
  intro i _
  let _ : Fact (Irreducible i.val) := ⟨(prop i).1⟩
  let _ : Module.Finite F (AdjoinRoot i.val) := (prop i).2.finite_adjoinRoot
  rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  congr 2
  exact finrank_quotient_span_eq_natDegree

/-- No unit-group order for a squarefree modulus in characteristic three is
divisible by three, even when the modulus has arbitrarily many factors. -/
theorem squarefree_quotient_units_coprime_three (a : ℕ) (ha : 1 ≤ a)
    (hq : Fintype.card F = 3 ^ a) (E : F[X]) (hm : E.Monic) (hs : Squarefree E) :
    (Nat.card (F[X] ⧸ Ideal.span {E})ˣ).Coprime 3 := by
  rw [squarefree_quotient_units_card E hm hs, Nat.coprime_prod_left_iff]
  intro i hi
  have hp : 0 < i.natDegree := ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
    (Multiset.mem_toFinset.mp hi)).1.natDegree_pos
  rw [Nat.coprime_comm, (by decide : Nat.Prime 3).coprime_iff_not_dvd, hq]
  have hpow : 3 ∣ (3 ^ a) ^ i.natDegree :=
    dvd_pow (dvd_pow (dvd_refl 3) (by omega : a ≠ 0)) hp.ne'
  have hpos : 0 < (3 ^ a) ^ i.natDegree := Nat.pow_pos (Nat.pow_pos (by decide))
  omega

/-- Raising a nonprincipal Dirichlet character to the negative third power
permutes all nonprincipal characters of the squarefree modulus. -/
theorem squarefree_characters_negCube_bijective (a : ℕ) (ha : 1 ≤ a)
    (hq : Fintype.card F = 3 ^ a) (E : F[X]) (hm : E.Monic) (hs : Squarefree E) :
    ∃ e : {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℂ // χ ≠ 1} ≃
        {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℂ // χ ≠ 1},
      ∀ χ, (e χ).val = χ.val ^ (-3 : ℤ) := by
  let R := F[X] ⧸ Ideal.span {E}
  let _ : Finite R := Finite.of_injective _ (AdjoinRoot.powerBasisAux' hm).equivFun.injective
  have hc : (Nat.card (MulChar R ℂ)).Coprime 3 := by
    rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]
    exact squarefree_quotient_units_coprime_three a ha hq E hm hs
  let e := (powCoprime hc).trans (Equiv.inv (MulChar R ℂ))
  have he (χ : MulChar R ℂ) : e χ = χ ^ (-3 : ℤ) := by
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    rfl
  have h1 : e 1 = 1 := by rw [he, one_zpow]
  refine ⟨e.subtypeEquiv (fun χ => ?_), fun χ => he χ.val⟩
  constructor
  · intro h hm
    exact h (e.injective (hm.trans h1.symm))
  · intro h hm
    exact h (hm ▸ h1)

end UnitCharacters


section Resultant

variable {F : Type*} [Field F]

private theorem monic_resultant_padding
    (f g : F[X]) (hm : f.Monic) (n : ℕ) (hn : g.natDegree ≤ n) :
    resultant f g f.natDegree n = resultant f g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg f g _ _ k le_rfl, ← leadingCoeff, hm.leadingCoeff, one_pow, one_mul]

/-- The monic first argument makes the resultant unchanged under reduction
of the second argument modulo the first. -/
theorem monic_resultant_add_mul (f g t : F[X]) (hm : f.Monic) :
    resultant f (g + f * t) = resultant f g := by
  let n := t.natDegree + f.natDegree + g.natDegree + (g + f * t).natDegree
  rw [← monic_resultant_padding f (g + f * t) hm n (by dsimp [n]; omega),
    ← monic_resultant_padding f g hm n (by dsimp [n]; omega)]
  exact resultant_add_mul_right f g t _ n (by dsimp [n]; omega) le_rfl

/-- Reduction modulo the monic second entry relates the Wronskian
resultant to the two ordinary resultants. -/
theorem wronskian_resultant_mul (B U : F[X]) (hm : U.Monic) :
    resultant U (wronskian B U) = resultant U B * resultant U U.derivative := by
  have h : wronskian B U = B * U.derivative + U * (-B.derivative) := by
    rw [wronskian]
    ring
  rw [h, monic_resultant_add_mul U _ _ hm,
    ← monic_resultant_padding U (B * U.derivative) hm _ natDegree_mul_le,
    resultant_mul_right _ _ _ _ le_rfl]

/-- Algebraic discriminant step in Pellet's formula. The exponent uses the
sum of the two degrees, which has the same parity as their difference. -/
theorem wronskian_discriminant (B U : F[X]) (hm : U.Monic) (hdeg : 0 < U.degree)
    (hRes : resultant B U ≠ 0) :
    U.discr = (-1 : F) ^ (U.natDegree * (U.natDegree - 1) / 2 +
        U.natDegree * (B.natDegree + (wronskian B U).natDegree)) *
        resultant (wronskian B U) U / resultant B U := by
  let a := U.natDegree * (U.natDegree - 1) / 2
  let b := U.natDegree * B.natDegree
  let c := U.natDegree * (wronskian B U).natDegree
  have hmul := wronskian_resultant_mul B U hm
  have hder := resultant_deriv hdeg
  rw [monic_resultant_padding U U.derivative hm _ (natDegree_derivative_le U),
    hm.leadingCoeff, mul_one] at hder
  rw [resultant_comm U (wronskian B U), resultant_comm U B, hder] at hmul
  change (-1 : F) ^ c * resultant (wronskian B U) U =
    (-1 : F) ^ b * resultant B U * ((-1 : F) ^ a * U.discr) at hmul
  apply (eq_div_iff hRes).mpr
  rw [Nat.mul_add, pow_add, pow_add]
  change U.discr * resultant B U =
    (-1 : F) ^ a * ((-1 : F) ^ b * (-1 : F) ^ c) * resultant (wronskian B U) U
  have hsq (k : ℕ) : (-1 : F) ^ k * (-1 : F) ^ k = 1 := by
    rw [← mul_pow]
    simp
  calc
    U.discr * resultant B U =
      ((-1 : F) ^ a * (-1 : F) ^ a) * ((-1 : F) ^ b * (-1 : F) ^ b) *
        (U.discr * resultant B U) := by rw [hsq, hsq, one_mul, one_mul]
    _ = ((-1 : F) ^ a * (-1 : F) ^ b) *
          ((-1 : F) ^ b * resultant B U * ((-1 : F) ^ a * U.discr)) := by ring
    _ = (-1 : F) ^ a * ((-1 : F) ^ b * (-1 : F) ^ c) *
          resultant (wronskian B U) U := by rw [← hmul]; ring

variable {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] in
/-- Perturbing a numerator by the denominator times a `p`th power leaves its
Wronskian invariant. -/
theorem wronskian_add_char_power (B U z : F[X]) (s : F) :
    wronskian B (U + C s * B * z ^ p) = wronskian B U := by
  have h : (z ^ p).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F p, C_0, zero_mul, zero_mul]
  simp only [wronskian, derivative_add, derivative_mul, derivative_C, h, zero_mul,
    zero_add, mul_zero, add_zero]
  ring

/-- The factor (R^{p-2}) in the passage from the original to the invariant
Wronskian of equation (2.14). -/
theorem wronskian_scaled_char_power (B U R : F[X]) :
    wronskian (B * R ^ (p - 1)) U = R ^ (p - 2) * wronskian B (U * R) := by
  have hp : 2 ≤ p := Fact.out (p := p.Prime) |>.two_le
  have hsub : p - 1 - 1 = p - 2 := by omega
  have hcast : ((p - 1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), CharP.cast_eq_zero F p, Nat.cast_one, zero_sub]
  have hpow : R ^ (p - 1) = R ^ (p - 2) * R := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  simp only [wronskian, derivative_mul, derivative_pow, hcast, hsub, map_neg, C_1, neg_mul, one_mul]
  rw [hpow]
  ring

end Resultant

section ResidueResultants

open UniqueFactorizationMonoid

variable {F : Type*} [Field F] [Fintype F]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq F[X] := Classical.decEq _

/-- For a monic irreducible modulus the resultant is the field norm of
the residue. -/
theorem irreducible_resultant_eq_norm (f g : F[X])
    (hf : f.Monic) (hi : Irreducible f) :
    f.resultant g = Algebra.norm F (AdjoinRoot.mk f g) := by
  classical
  let _ : Fact (Irreducible f) := ⟨hi⟩
  let _ : Module.Finite F (AdjoinRoot f) := hf.finite_adjoinRoot
  let L := AdjoinRoot f
  let E := AlgebraicClosure F
  let μ : F →+* E := algebraMap F E
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  have hpb : minpoly F pb.gen = f :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hf
  let e : (L →ₐ[F] E) ≃ {x : E // x ∈ (f.map μ).roots} :=
    pb.liftEquiv'.trans (Equiv.subtypeEquivProp (congrArg (fun h : F[X] =>
      fun x : E => x ∈ (h.map μ).roots) hpb))
  have he (σ : L →ₐ[F] E) : (e σ).val = σ (AdjoinRoot.root f) := rfl
  apply μ.injective
  rw [← resultant_map_map, ← natDegree_map_eq_of_injective μ.injective f,
    resultant_eq_prod_eval _ _ _ (natDegree_map_le) (IsAlgClosed.splits _),
    (hf.map μ).leadingCoeff, one_pow, one_mul]
  change _ = algebraMap F E (Algebra.norm F (AdjoinRoot.mk f g))
  rw [Algebra.norm_eq_prod_embeddings]
  have hsep : (f.map μ).Separable := .map (PerfectField.separable_of_irreducible hi)
  have hnodup : ((f.map μ).roots).Nodup := nodup_roots hsep
  have htransport :
      (∏ σ : L →ₐ[F] E, σ (AdjoinRoot.mk f g)) =
        ∏ x : {x : E // x ∈ (f.map μ).roots}, (g.map μ).eval x.val := by
    apply Fintype.prod_equiv e
    intro σ
    rw [he, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_def, eval₂_eq_eval_map]
  rw [htransport, Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hnodup]
  intro x
  rfl

omit [Fintype F] in
/-- The factorization of the resultant into its irreducible residue factors,
including their multiplicities and the leading coefficient. -/
theorem resultant_normalizedFactors (K U : F[X]) (hK : K ≠ 0) :
    K.resultant U = K.leadingCoeff ^ U.natDegree *
      ∏ P ∈ (normalizedFactors K).toFinset,
        P.resultant U ^ (normalizedFactors K).count P := by
  classical
  let m := normalizedFactors K
  have hprod : m.prod = ∏ P ∈ m.toFinset, P ^ m.count P := Finset.prod_multiset_count _
  have hK' : C K.leadingCoeff * (∏ P ∈ m.toFinset, P ^ m.count P) = K := by
    rw [← hprod]
    exact leadingCoeff_mul_prod_normalizedFactors K
  have HM (P : F[X]) (hP : P ∈ m.toFinset) : P.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hK).mp (Multiset.mem_toFinset.mp hP)).2.1
  have hm : (∏ P ∈ m.toFinset, P ^ m.count P).Monic :=
    monic_prod_of_monic _ _ fun P hP => (HM P hP).pow _
  have hd : (C K.leadingCoeff * (∏ P ∈ m.toFinset, P ^ m.count P)).natDegree =
      (∏ P ∈ m.toFinset, P ^ m.count P).natDegree :=
    natDegree_C_mul (leadingCoeff_ne_zero.mpr hK)
  conv_lhs => rw [← hK']
  rw [hd, resultant_C_mul_left, resultant_prod_left _ _ _ _ ?_ le_rfl]
  · congr 1
    apply Finset.prod_congr rfl
    intro P hP
    rw [resultant_pow_left _ _ _ _ (by simp [(HM P hP).leadingCoeff]) le_rfl]
  · exact Finset.prod_ne_zero_iff.mpr fun P hP => leadingCoeff_ne_zero.mpr ((HM P hP).pow _).ne_zero

end ResidueResultants

section Discriminants

open scoped Matrix
open Equiv
open UniqueFactorizationMonoid

variable {F : Type*} [Field F]

private def discrSign (n : ℕ) : F := (-1) ^ (n * (n - 1) / 2)

private theorem discrSign_sq (n : ℕ) :
    (discrSign (F := F) n) ^ 2 = 1 := by
  rw [discrSign, pow_right_comm]
  simp

private theorem sign_resultant_deriv (f : F[X]) (hf : f.Monic) :
    f.resultant f.derivative = discrSign f.natDegree * f.discr := by
  by_cases hp : 0 < f.natDegree
  · have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp hp)
    rwa [monic_resultant_padding f _ hf _ (natDegree_derivative_le f),
      hf.leadingCoeff, mul_one] at h
  · have hf1 := hf.natDegree_eq_zero.mp (by omega)
    subst f
    have h1 : (1 : F[X]).discr = 1 := by rw [← C_1, discr_C]
    simp [discrSign, h1]

private theorem triangle_add (m n : ℕ) :
    (m + n) * (m + n - 1) / 2 = m * (m - 1) / 2 + n * (n - 1) / 2 + m * n := by
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n =>
      have hdiv (k : ℕ) : 2 ∣ k * (k - 1) := k.even_mul_pred_self.two_dvd
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
      calc
        _ = (m.succ + n.succ) * (m.succ + n.succ - 1) :=
          Nat.div_mul_cancel (hdiv _)
        _ = m.succ * (m.succ - 1) + n.succ * (n.succ - 1) + m.succ * n.succ * 2 := by
          rw [Nat.succ_sub_one, Nat.succ_sub_one,
            show m.succ + n.succ - 1 = m + n + 1 by omega]
          simp only [Nat.succ_eq_add_one]
          ring
        _ = _ := by
          rw [Nat.add_mul (_ + _) _ 2, Nat.add_mul (_ / 2) (_ / 2) 2,
            Nat.div_mul_cancel (hdiv m.succ), Nat.div_mul_cancel (hdiv n.succ)]

private theorem resultant_mul_derivative (f g : F[X]) (hf : f.Monic) (hg : g.Monic) :
    (f * g).resultant (f * g).derivative =
      f.resultant f.derivative * g.resultant g.derivative * f.resultant g * g.resultant f := by
  have hL : f.resultant (f * g).derivative = f.resultant (f.derivative * g) := by
    rw [derivative_mul, monic_resultant_add_mul _ _ _ hf]
  have hR : g.resultant (f * g).derivative = g.resultant (f * g.derivative) := by
    rw [derivative_mul, add_comm, mul_comm f.derivative g, monic_resultant_add_mul _ _ _ hg]
  have hup (h a b : F[X]) (hm : h.Monic) :
      h.resultant (a * b) = h.resultant a * h.resultant b := by
    rw [← monic_resultant_padding h (a * b) hm _ natDegree_mul_le,
      resultant_mul_right h a b _ le_rfl]
  rw [show (f * g).natDegree = f.natDegree + g.natDegree from hf.natDegree_mul hg,
    resultant_mul_left _ _ _ _ le_rfl, hL, hR, hup f _ _ hf, hup g _ _ hg]
  ring

/-- The discriminant of a product of monic polynomials. The equality does
not require that the polynomials be coprime. -/
theorem discr_monic_mul (f g : F[X]) (hf : f.Monic) (hg : g.Monic) :
    (f * g).discr = f.discr * g.discr * f.resultant g ^ 2 := by
  have H := resultant_mul_derivative f g hf hg
  rw [sign_resultant_deriv _ (hf.mul hg), sign_resultant_deriv _ hf,
    sign_resultant_deriv _ hg, resultant_comm g f, hf.natDegree_mul hg] at H
  let S := discrSign (F := F) (f.natDegree + g.natDegree)
  have hs : S = discrSign f.natDegree * discrSign g.natDegree *
      (-1 : F) ^ (g.natDegree * f.natDegree) := by
    unfold S discrSign
    rw [triangle_add, pow_add, pow_add, Nat.mul_comm f.natDegree g.natDegree]
  apply (mul_left_cancel₀ (a := S) (by simp [S, discrSign]))
  calc
    S * (f * g).discr = (discrSign f.natDegree * f.discr) *
        (discrSign g.natDegree * g.discr) * f.resultant g *
          ((-1 : F) ^ (g.natDegree * f.natDegree) * f.resultant g) := H
    _ = S * (f.discr * g.discr * f.resultant g ^ 2) := by rw [hs]; ring

private theorem rotation_pow_eq_pow_succ {G : Type*} [Group G] {n : ℕ}
    (g : G) (h : g ^ n = 1) (i : Fin n) :
    g ^ (finRotate n i).val = g ^ (i.val + 1) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with hi
    · rw [hi, Fin.val_last, pow_zero, h]
    · rfl

variable [Fintype F]
local instance : DecidableEq F := Classical.decEq _

/-- On a monic irreducible polynomial, the quadratic character of the
discriminant is the sign of the Frobenius cycle on its roots. -/
theorem irreducible_discr_quadraticChar (f : F[X]) (hf : f.Monic) (hi : Irreducible f)
    (hodd : ringChar F ≠ 2) :
    quadraticChar F f.discr = (-1 : ℤ) ^ (f.natDegree - 1) := by
  classical
  let _ : Fact (Irreducible f) := ⟨hi⟩
  let L := AdjoinRoot f
  let _ : Module.Finite F L := hf.finite_adjoinRoot
  let _ : Finite L := Finite.of_injective _ (AdjoinRoot.powerBasisAux' hf).equivFun.injective
  let E := AlgebraicClosure L
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  have hmin : minpoly F pb.gen = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic hf
  have hdim : pb.dim = f.natDegree := AdjoinRoot.powerBasis_dim hi.ne_zero
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F L
  let incl := IsScalarTower.toAlgHom F L E
  let e0 (i : Fin pb.dim) : L →ₐ[F] E := incl.comp (σ ^ i.val).toAlgHom
  have he0 : Function.Bijective e0 := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, AlgHom.card, pb.finrank]
    refine ⟨?_, rfl⟩
    intro i j h
    have h' : σ ^ i.val = σ ^ j.val := by
      ext z
      exact incl.injective (DFunLike.congr_fun h z)
    let i' : Fin (Module.finrank F L) := ⟨i.val, by rw [pb.finrank]; exact i.isLt⟩
    let j' : Fin (Module.finrank F L) := ⟨j.val, by rw [pb.finrank]; exact j.isLt⟩
    have hh : i' = j' :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L).injective h'
    exact Fin.ext (congrArg (fun k : Fin (Module.finrank F L) => k.val) hh)
  let e := Equiv.ofBijective e0 he0
  let r (i : Fin pb.dim) : E := e i pb.gen
  let V := Matrix.vandermonde r
  have hsign : f.discr = Algebra.discr F pb.basis := by
    rw [Algebra.discr_powerBasis_eq_norm, hmin, pb.finrank, hdim,
      show pb.gen = AdjoinRoot.root f from rfl, AdjoinRoot.aeval_eq,
      ← irreducible_resultant_eq_norm f _ hf hi, sign_resultant_deriv f hf]
    simp [discrSign, ← mul_assoc, ← mul_pow]
  have hdisc : algebraMap F E f.discr = V.det ^ 2 := by
    rw [hsign, Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F E pb.basis e,
      Algebra.embeddingsMatrixReindex_eq_vandermonde, Matrix.det_transpose]
  have hD : V.det ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hdisc
    apply Algebra.discr_not_zero_of_basis F pb.basis
    exact (algebraMap F E).injective (by simpa only [← hsign, map_zero] using hdisc)
  have hσ : σ ^ pb.dim = 1 := by
    rw [← pb.finrank, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F L]
    exact pow_orderOf_eq_one _
  have hrot (i : Fin pb.dim) : r (finRotate pb.dim i) = r i ^ Fintype.card F := by
    change incl ((σ ^ (finRotate pb.dim i).val) pb.gen) =
      incl ((σ ^ i.val) pb.gen) ^ Fintype.card F
    rw [rotation_pow_eq_pow_succ σ hσ i, pow_succ']
    change incl (σ ((σ ^ i.val) pb.gen)) = incl ((σ ^ i.val) pb.gen) ^ Fintype.card F
    rw [show (σ : L → L) = (· ^ Fintype.card F) from
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic F L, map_pow]
  let Φ := (FiniteField.frobeniusAlgHom F E).toRingHom
  have hvm : Φ.mapMatrix V = V.submatrix (finRotate pb.dim) id := by
    ext i j
    change (r i ^ j.val) ^ Fintype.card F = r (finRotate pb.dim i) ^ j.val
    rw [hrot, pow_right_comm]
  have hpow : V.det ^ Fintype.card F = (-1 : E) ^ (pb.dim - 1) * V.det := by
    change Φ V.det = _
    rw [Φ.map_det, hvm, Matrix.det_permute, sign_finRotate, Units.val_pow_eq_pow_val]
    push_cast
    rfl
  have hcast : ((quadraticChar F f.discr : ℤ) : E) = (-1 : E) ^ (pb.dim - 1) := by
    apply mul_right_cancel₀ hD
    calc
      _ = ((algebraMap F E f.discr) ^ (Fintype.card F / 2)) * V.det := by
        rw [← map_pow, ← quadraticChar_eq_pow_of_char_ne_two' hodd, map_intCast]
      _ = V.det ^ Fintype.card F := by
        rw [hdisc, ← pow_mul, ← pow_succ,
          Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hodd),
          Nat.sub_add_cancel Fintype.card_pos]
      _ = _ := hpow
  have hchar : ringChar E ≠ 2 := by
    let _ : CharP E (ringChar F) := charP_of_injective_algebraMap' F (ringChar F)
    rw [ringChar.eq E (ringChar F)]
    exact hodd
  apply Int.cast_injOn_of_ringChar_ne_two hchar
  · have hd := quadraticChar_isQuadratic F f.discr
    rcases hd with h | h | h <;> simp [h]
  · rcases Nat.even_or_odd (f.natDegree - 1) with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]
  simpa only [hdim, Int.cast_pow, Int.cast_neg, Int.cast_one] using hcast

end Discriminants

section Pellet

open UniqueFactorizationMonoid

variable {F : Type*} [Field F] [Fintype F]

local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq F[X] := Classical.decEq _

omit [Fintype F] in
private theorem isCoprime_monic_factors_prod (f : F[X]) (hf : Irreducible f ∧ f.Monic)
    (t : Multiset F[X]) (ht : ∀ g ∈ t, Irreducible g ∧ g.Monic) (hn : f ∉ t) :
    IsCoprime f t.prod := by
  induction t using Multiset.induction_on with
  | empty => exact isCoprime_one_right
  | cons g t ih =>
    rw [Multiset.mem_cons, not_or] at hn
    have hg := ht g (Multiset.mem_cons_self _ _)
    have hfg : IsCoprime f g := by
      by_contra hc
      have hd := hf.1.dvd_iff_not_isCoprime.mpr hc
      exact hn.1 (eq_of_monic_of_associated hf.2 hg.2
        ((hf.1.dvd_irreducible_iff_associated hg.1).mp hd))
    rw [Multiset.prod_cons]
    exact hfg.mul_right (ih (fun a ha => ht a (Multiset.mem_cons_of_mem ha)) hn.2)

private theorem quadraticChar_monic_discr_product (t : Multiset F[X]) (hn : t.Nodup)
    (ht : ∀ f ∈ t, Irreducible f ∧ f.Monic) (hodd : ringChar F ≠ 2) :
    quadraticChar F t.prod.discr = (-1 : ℤ) ^ (t.prod.natDegree + t.card) := by
  induction t using Multiset.induction_on with
  | empty =>
      have hd : (1 : F[X]).discr = 1 := by rw [← C_1, discr_C]
      simp [hd]
  | cons f t ih =>
      rw [Multiset.nodup_cons] at hn
      have hft := ht f (Multiset.mem_cons_self _ _)
      have ht' (g : F[X]) (hg : g ∈ t) := ht g (Multiset.mem_cons_of_mem hg)
      have hm : t.prod.Monic := by
        simpa using monic_multiset_prod_of_monic t id (fun g hg => (ht' g hg).2)
      have hc : IsCoprime f t.prod := isCoprime_monic_factors_prod f hft t ht' hn.1
      have hr : f.resultant t.prod ≠ 0 := resultant_ne_zero _ _ hc
      rw [Multiset.prod_cons, Multiset.card_cons, discr_monic_mul _ _ hft.2 hm,
        map_mul, map_mul, quadraticChar_sq_one' hr, mul_one,
        irreducible_discr_quadraticChar _ hft.2 hft.1 hodd,
        ih hn.2 ht', hft.2.natDegree_mul hm, ← pow_add]
      have hd : 0 < f.natDegree := hft.1.natDegree_pos
      have hsum : f.natDegree + t.prod.natDegree + (t.card + 1) =
          (f.natDegree - 1 + (t.prod.natDegree + t.card)) + 2 := by omega
      rw [hsum, pow_add (-1 : ℤ) (f.natDegree - 1 + (t.prod.natDegree + t.card)) 2]
      norm_num

/-- Pellet's Möbius/discriminant identity for every monic polynomial in
odd characteristic, including the non-squarefree case. -/
theorem monic_moebius_discr (f : F[X]) (hf : f.Monic) (hodd : ringChar F ≠ 2) :
    moebius f = (-1 : ℤ) ^ f.natDegree * quadraticChar F f.discr := by
  classical
  by_cases hs : Squarefree f
  · have hn := (squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hs
    have hfm : (normalizedFactors f).prod = f := by
      simpa [hf.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors f
    have hχ := quadraticChar_monic_discr_product _ hn
      (fun p hp => ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hp).imp_right And.left)
      hodd
    rw [hfm] at hχ
    have hcard : (normalizedFactors f).card = (factors f).card := by simp [normalizedFactors]
    rw [hs.moebius_eq, ← hcard, hχ, pow_add, ← mul_assoc, ← mul_pow]
    simp
  · have hsep : ¬f.Separable := fun h => hs h.squarefree
    have hres : f.resultant f.derivative = 0 :=
      resultant_eq_zero_iff.mpr ⟨Or.inl hf.ne_zero, hsep⟩
    rw [sign_resultant_deriv f hf, mul_eq_zero] at hres
    have hdisc := hres.resolve_left (by simp [discrSign])
    simp [moebius_of_not_squarefree hs, hdisc]

private theorem quadraticChar_norm_eq {L : Type*} [Field L] [Fintype L] [Algebra F L]
    (hodd : ringChar F ≠ 2) (z : L) :
    quadraticChar F (Algebra.norm F z) = quadraticChar L z := by
  let _ : DecidableEq L := Classical.decEq _
  let _ : CharP L (ringChar F) := charP_of_injective_algebraMap' F (ringChar F)
  have hL : ringChar L ≠ 2 := by simpa only [ringChar.eq L (ringChar F)] using hodd
  have hFpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hQ := Module.card_eq_pow_finrank (K := F) (V := L)
  let q := Fintype.card F
  let d := Module.finrank F L
  let E := ∑ i ∈ Finset.range d, q ^ i
  have hE : E * (q / 2) = Fintype.card L / 2 := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [mul_assoc, mul_comm (q / 2) 2,
      Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hodd),
      mul_comm (Fintype.card L / 2) 2,
      Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hL), hQ]
    exact geom_sum_mul_of_one_le hFpos d
  apply Int.cast_injOn_of_ringChar_ne_two hL
  · rcases quadraticChar_isQuadratic F (Algebra.norm F z) with h | h | h <;> simp [h]
  · rcases quadraticChar_isQuadratic L z with h | h | h <;> simp [h]
  have hN := FiniteField.algebraMap_norm_eq_pow_sum F L z
  rw [Nat.card_eq_fintype_card] at hN
  rw [← map_intCast (algebraMap F L), quadraticChar_eq_pow_of_char_ne_two' hodd,
    map_pow, hN, ← pow_mul, hE, quadraticChar_eq_pow_of_char_ne_two' hL]

/-- Quadratic residue character modulo a monic prime polynomial.
The value at a reducible polynomial is unused and set to zero. -/
noncomputable def residueQuadraticChar (P U : F[X]) : ℤ :=
  open scoped Classical in
  if h : Irreducible P then
    letI : Fact (Irreducible P) := ⟨h⟩
    letI : Module.Finite F (AdjoinRoot P) :=
      (AdjoinRoot.powerBasis h.ne_zero).finite
    letI : Finite (AdjoinRoot P) := Finite.of_injective _
      (AdjoinRoot.powerBasis h.ne_zero).basis.equivFun.injective
    letI : Fintype (AdjoinRoot P) := Fintype.ofFinite _
    letI : DecidableEq (AdjoinRoot P) := Classical.decEq _
    quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P U)
  else 0

theorem quadraticChar_resultant (P U : F[X]) (hm : P.Monic) (hi : Irreducible P)
    (hodd : ringChar F ≠ 2) :
    quadraticChar F (P.resultant U) = residueQuadraticChar P U := by
  classical
  rw [irreducible_resultant_eq_norm P U hm hi, residueQuadraticChar, dite_eq_left hi]
  let _ : Fact (Irreducible P) := ⟨hi⟩
  let _ : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let _ : Finite (AdjoinRoot P) := Finite.of_injective _
    (AdjoinRoot.powerBasis hi.ne_zero).basis.equivFun.injective
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let _ : DecidableEq (AdjoinRoot P) := Classical.decEq _
  exact quadraticChar_norm_eq (F := F) (L := AdjoinRoot P) hodd (AdjoinRoot.mk P U)

/-- Equation (2.14) for a monic perturbation (U=C+s B z^p).
The coefficient uses the sum of degrees instead of their difference,
which does not change the sign. The product counts each monic prime
factor with its true multiplicity. -/
theorem pellet_wronskian_identity {p : ℕ} [CharP F p]
    (hodd : ringChar F ≠ 2) (B C₀ z : F[X]) (s : F)
    (hmB : B.Monic) (hmU : (C₀ + C s * B * z ^ p).Monic)
    (hdeg : 0 < (C₀ + C s * B * z ^ p).degree)
    (hRes : B.resultant C₀ ≠ 0) (hW : wronskian B C₀ ≠ 0) :
    let U := C₀ + C s * B * z ^ p
    let K := wronskian B C₀
    moebius U =
      (-1 : ℤ) ^ U.natDegree *
        quadraticChar F ((-1 : F) ^ (U.natDegree * (U.natDegree - 1) / 2 +
          U.natDegree * (B.natDegree + K.natDegree)) * K.leadingCoeff ^ U.natDegree /
            B.resultant C₀) *
        ∏ P ∈ (normalizedFactors K).toFinset,
          residueQuadraticChar P U ^ (normalizedFactors K).count P := by
  dsimp only
  let U := C₀ + C s * B * z ^ p
  let K := wronskian B C₀
  have hK : wronskian B U = K := wronskian_add_char_power B C₀ z s
  have hB : B.resultant U = B.resultant C₀ := by
    rw [show U = C₀ + B * (C s * z ^ p) from by dsimp [U]; ring,
      monic_resultant_add_mul _ _ _ hmB]
  let D : F := (-1 : F) ^ (U.natDegree * (U.natDegree - 1) / 2 +
    U.natDegree * (B.natDegree + K.natDegree)) * K.leadingCoeff ^ U.natDegree / B.resultant C₀
  have hD : U.discr = D * (∏ P ∈ (normalizedFactors K).toFinset,
      P.resultant U ^ (normalizedFactors K).count P) := by
    rw [wronskian_discriminant B U hmU hdeg (by rwa [hB]), hK, hB,
      resultant_normalizedFactors K U hW]
    dsimp only [D]
    ring
  have hχ : quadraticChar F U.discr = quadraticChar F D *
      ∏ P ∈ (normalizedFactors K).toFinset,
        residueQuadraticChar P U ^ (normalizedFactors K).count P := by
    rw [hD, map_mul, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro P hP
    have hP' := (Polynomial.mem_normalizedFactors_iff hW).mp (Multiset.mem_toFinset.mp hP)
    rw [map_pow, quadraticChar_resultant _ _ hP'.2.1 hP'.1 hodd]
  change moebius U = (-1 : ℤ) ^ U.natDegree * quadraticChar F D *
    ∏ P ∈ (normalizedFactors K).toFinset, residueQuadraticChar P U ^ (normalizedFactors K).count P
  rw [monic_moebius_discr U hmU hodd, hχ, mul_assoc]

end Pellet

section SignedPellet

open UniqueFactorizationMonoid

variable {F : Type*} [Field F] [Fintype F]

local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq F[X] := Classical.decEq _

omit [Fintype F] in
private theorem neg_one_degree_sign (a c b k : ℕ) :
    (-1 : F) ^ (a + c * (b + k)) =
      (-1 : F) ^ ((a : ℤ) + (c : ℤ) * ((k : ℤ) - (b : ℤ))) := by
  rw [← zpow_natCast]
  push_cast
  rw [show (a : ℤ) + (c : ℤ) * ((b : ℤ) + (k : ℤ)) =
      ((a : ℤ) + (c : ℤ) * ((k : ℤ) - (b : ℤ))) + 2 * ((c : ℤ) * (b : ℤ)) by ring,
    zpow_add₀ (by simp), zpow_mul, show (-1 : F) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
    mul_one]

/-- Equation (2.14) with its signed degree difference as printed in the paper. -/
theorem pellet_wronskian_signed {p : ℕ} [CharP F p]
    (hodd : ringChar F ≠ 2) (B C₀ z : F[X]) (s : F)
    (hmB : B.Monic) (hmU : (C₀ + C s * B * z ^ p).Monic)
    (hdeg : 0 < (C₀ + C s * B * z ^ p).degree)
    (hRes : B.resultant C₀ ≠ 0) (hW : wronskian B C₀ ≠ 0) :
    let U := C₀ + C s * B * z ^ p
    let K := wronskian B C₀
    moebius U =
      (-1 : ℤ) ^ U.natDegree *
        quadraticChar F ((-1 : F) ^ (((U.natDegree * (U.natDegree - 1) / 2 : ℕ) : ℤ) +
          (U.natDegree : ℤ) * ((K.natDegree : ℤ) - (B.natDegree : ℤ))) *
          K.leadingCoeff ^ U.natDegree / B.resultant C₀) *
        ∏ P ∈ (normalizedFactors K).toFinset,
          residueQuadraticChar P U ^ (normalizedFactors K).count P := by
  simpa only [neg_one_degree_sign] using pellet_wronskian_identity hodd B C₀ z s hmB hmU hdeg hRes hW

end SignedPellet

section ExplicitCubic

variable {F : Type*} [Field F] [Finite F] [CharP F 3]

/-- Equation (3.1) as an explicit sum of three rational-function cubes. -/
theorem cartier_cubic_expansion (z₀ z₁ z₂ : F⟮X⟯) :
    cartier (p := 3) (z₀ ^ 3 + RatFunc.X * z₁ ^ 3 + RatFunc.X ^ 2 * z₂ ^ 3) = z₂ := by
  simpa [expansion, Fin.sum_univ_three, lastCoordinate] using
    cartier_expansion (F := F) (p := 3) ![z₀, z₁, z₂]

end ExplicitCubic

end OddTwin.CartierWronskian
