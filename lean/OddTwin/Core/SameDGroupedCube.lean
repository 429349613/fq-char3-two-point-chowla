module

public import OddTwin.Core.SameDLocalCompletion
public import OddTwin.Core.FiniteSignedCube
public import OddTwin.Core.FiniteSignedProjection

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Actual local polynomial of the signed differencing cube

The arithmetic steps here are exact: the bad-tuple density, the complete
residue projection, and the simple-root split polynomial all use the
actual same-D prime and period coefficients. An analytic bound on the
resulting complete character sum is kept separate.
-/

open Polynomial Finset
open scoped BigOperators NNRat
open OddTwin.SameDLocalCompletion
open OddTwin.FiniteSignedDifferencing
open OddTwin.CartierWronskian (residueQuadraticChar)

namespace OddTwin.SameDGroupedCube

@[expose] public section

variable {F : Type*} [Field F]

noncomputable def residueCharLift [Fintype F] {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) : AdjoinRoot P →* ℤ where
  toFun a := residueQuadraticChar P ((residueEquiv hPm).symm a).1
  map_one' := by
    classical
    have ha : AdjoinRoot.mk P (((residueEquiv hPm).symm 1).1) = 1 :=
      (residueEquiv hPm).apply_symm_apply 1
    exact (residueChar_congr (P := P) (U' := 1) (AdjoinRoot.mk_eq_mk.mp (ha.trans (map_one _).symm))).trans
      (by simp only [residueQuadraticChar, dite_eq_left hPi, map_one])
  map_mul' a b := by
    have ha : AdjoinRoot.mk P (((residueEquiv hPm).symm a).1) = a :=
      (residueEquiv hPm).apply_symm_apply a
    have hb : AdjoinRoot.mk P (((residueEquiv hPm).symm b).1) = b :=
      (residueEquiv hPm).apply_symm_apply b
    have hab : AdjoinRoot.mk P (((residueEquiv hPm).symm (a*b)).1) = a*b :=
      (residueEquiv hPm).apply_symm_apply (a*b)
    have hmk : AdjoinRoot.mk P (((residueEquiv hPm).symm (a*b)).1) =
        AdjoinRoot.mk P ((((residueEquiv hPm).symm a).1) * (((residueEquiv hPm).symm b).1)) := by
      rw [hab, map_mul, ha, hb]
    exact (residueChar_congr (AdjoinRoot.mk_eq_mk.mp hmk)).trans (residueChar_mul_call P _ _)

theorem residueCharLift_mk [Fintype F] {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (z : F[X]) :
    residueCharLift hPm hPi (AdjoinRoot.mk P z) = residueQuadraticChar P z :=
  residueChar_congr (AdjoinRoot.mk_eq_mk.mp
    ((residueEquiv hPm).apply_symm_apply (AdjoinRoot.mk P z)))

theorem residueProjection_sum_period {r g : ℕ} (P : F[X]) (M : Fin r → F[X])
    (h : PeriodTuple g M) (S : Finset (Fin r)) :
    residueProjection g P (∑ j ∈ S, periodMul g (M j) (h j)) = cubeResidue P M h S := by
  rw [map_sum]
  rfl

noncomputable def cubePolynomial {r g : ℕ} (P : F[X]) (M : Fin r → F[X])
    (h : PeriodTuple g M) (a : AdjoinRoot P) : (AdjoinRoot P)[X] :=
  ∏ S : Finset (Fin r), (X - C (a - cubeResidue P M h S))

theorem cubePolynomial_natDegree {r g : ℕ} (P : F[X]) (M : Fin r → F[X])
    (h : PeriodTuple g M) (a : AdjoinRoot P) [Fact (Irreducible P)] :
    (cubePolynomial P M h a).natDegree = 2 ^ r := by
  rw [cubePolynomial, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_finset, Fintype.card_fin]

theorem cubePolynomial_separable {r g : ℕ} (P : F[X]) (M : Fin r → F[X])
    (h : PeriodTuple g M) (a : AdjoinRoot P) [Fact (Irreducible P)]
    (hinj : Function.Injective (cubeResidue P M h)) :
    (cubePolynomial P M h a).Separable := by
  rw [cubePolynomial, separable_prod_X_sub_C_iff]
  exact fun x y hh => hinj (sub_right_inj.mp hh)

/-- The signed cube product is literally a complete local symbol of a
split polynomial (with a scalar factor independent of the input). -/
theorem iterated_localSymbol_cube_eval [Fintype F] {p r g : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {P B : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hB : ¬ P ∣ B) (A : F[X]) (M : Fin r → F[X]) :
    ∃ a : AdjoinRoot P, ∀ (h : PeriodTuple g M) (x : V F g),
      iteratedDifference (fun j => periodMul g (M j) (h j))
        (fun z : V F g => (residueQuadraticChar P (A + B * z.1 ^ p) : ℂ)) x =
      ((residueQuadraticChar P B ^ (2 ^ r) *
          residueCharLift hPm hPi ((cubePolynomial P M h a).eval (residueProjection g P x)) : ℤ) : ℂ) := by
  obtain ⟨u, hu⟩ := residueChar_affine_power_translate hp2 hPm hPi hB A
  let a := AdjoinRoot.mk P u.1
  refine ⟨a, ?_⟩
  intro h x
  have e : (fun z : V F g => (residueQuadraticChar P (A + B * z.1 ^ p) : ℂ)) =
      fun z : V F g => ((residueQuadraticChar P (A + B * z.1 ^ p) : ℝ) : ℂ) := by
    funext z
    norm_cast
  rw [e, iteratedDifference_ofReal_eq_subset_cube]
  norm_cast
  have hx (S : Finset (Fin r)) :
      residueQuadraticChar P (A + B * (x + ∑ j ∈ S, periodMul g (M j) (h j)).1 ^ p) =
        residueQuadraticChar P B *
          residueCharLift hPm hPi ((X - C (a - cubeResidue P M h S)).eval (residueProjection g P x)) := by
    rw [hu]
    congr 1
    rw [← residueCharLift_mk hPm hPi]
    congr 1
    rw [eval_sub, eval_X, eval_C]
    change residueProjection g P (x + ∑ j ∈ S, periodMul g (M j) (h j)) - a =
      residueProjection g P x - (a - cubeResidue P M h S)
    rw [map_add, residueProjection_sum_period]
    abel
  simp_rw [hx, prod_mul_distrib, prod_const, card_univ, Fintype.card_finset, Fintype.card_fin,
    cubePolynomial, eval_prod, map_prod]

noncomputable def badCubeTuples [Fintype F] {r g : ℕ} (P : F[X]) (M : Fin r → F[X]) :
    Finset (PeriodTuple g M) := open scoped Classical in
  univ.filter fun h => ¬ Function.Injective (cubeResidue P M h)

theorem not_mem_badCubeTuples_iff [Fintype F] {r g : ℕ} (P : F[X]) (M : Fin r → F[X])
    (h : PeriodTuple g M) :
    h ∉ badCubeTuples P M ↔ Function.Injective (cubeResidue P M h) := by
  classical
  simp [badCubeTuples]

/-- A union bound over the ordered distinct cube vertex pairs. The
number in the denominator is the true residue field cardinality. -/
theorem badCubeTuples_density_le [Fintype F] {r g : ℕ} {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (M : Fin r → F[X])
    (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ g) :
    ((badCubeTuples (g := g) P M).dens : ℝ) ≤
      ((2 ^ r * 2 ^ r - 2 ^ r : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree := by
  classical
  let Vtx := Finset (Fin r)
  let T := PeriodTuple g M
  let S := (univ : Finset Vtx).offDiag
  let hit (z : Vtx × Vtx) : Finset T :=
    univ.filter fun h => cubeResidue P M h z.1 = cubeResidue P M h z.2
  have hbad : badCubeTuples (g := g) P M = S.biUnion hit := by
    ext h
    simp only [badCubeTuples, mem_filter, mem_univ, true_and, mem_biUnion, S, hit,
      mem_offDiag, Prod.exists]
    constructor
    · intro hn
      by_contra hno
      apply hn
      intro x y he
      by_contra hne
      exact hno ⟨x,y,hne,he⟩
    · rintro ⟨x, y, hn, he⟩ hi
      exact hn (hi he)
  have hhit (z : Vtx × Vtx) (hz : z ∈ S) : ((hit z).dens : ℝ) =
      1 / (Fintype.card F : ℝ) ^ P.natDegree := by
    have hn := card_distinct_cube_collision_mul_prime_card (g := g) hPm hPi M hM hg (mem_offDiag.mp hz).2.2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card] at hn
    have hn' : ((hit z).card : ℝ) * (Fintype.card F : ℝ) ^ P.natDegree = (Fintype.card T : ℝ) := by
      exact_mod_cast hn
    have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    field_simp [hT, hF]
    exact hn'
  rw [hbad]
  calc
    _ ≤ ∑ z ∈ S, ((hit z).dens : ℝ) := density_biUnion_le_sum S hit
    _ = ∑ _z ∈ S, (1 / (Fintype.card F : ℝ) ^ P.natDegree) := sum_congr rfl hhit
    _ = _ := by
      simp only [S, sum_const, nsmul_eq_mul, offDiag_card, card_univ, Vtx,
        Fintype.card_finset, Fintype.card_fin, mul_one_div]


theorem norm_residueChar_le_one [Fintype F] (P U : F[X]) :
    ‖(residueQuadraticChar P U : ℂ)‖ ≤ 1 := by
  classical
  by_cases hi : Irreducible P
  · simp only [residueQuadraticChar, dite_eq_left hi]
    let _ : Fact (Irreducible P) := ⟨hi⟩
    let _ : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let _ : Finite (AdjoinRoot P) := Finite.of_injective _
      (AdjoinRoot.powerBasis hi.ne_zero).basis.equivFun.injective
    let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
    let _ : DecidableEq (AdjoinRoot P) := Classical.decEq _
    rcases quadraticChar_isQuadratic (AdjoinRoot P) (AdjoinRoot.mk P U) with h | h | h <;> simp [h]
  · simp [residueQuadraticChar, hi]

/-- Exact reduction for genuinely grouped periods and an arbitrary
additive twist. The only local analytic input is an upper bound for the
complete symbol of a separable polynomial of the displayed degree. No
joint smooth selection or incomplete character estimate is assumed. -/
theorem grouped_completion_of_local_split_bound [Fintype F] {p r g : ℕ}
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {P B : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hB : ¬ P ∣ B) (hPg : P.natDegree ≤ g)
    (A : F[X]) (M : Fin (r+1) → F[X])
    (hM : ∀ j, ¬ P ∣ M j) (hg : ∀ j, (M j).natDegree + P.natDegree ≤ g)
    (w : ∀ j, PeriodicWeight (periodMul g (M j))) (ξ : AddChar (V F g) ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2 ^ (r+1) →
      ‖𝔼 y : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval y) : ℂ)‖ ≤ η) :
    ‖𝔼 z : V F g, (∏ j, (w j).value z) *
      (ξ z * (residueQuadraticChar P (A + B * z.1 ^ p) : ℂ))‖ ^ (2 ^ (r+1) : ℕ) ≤
      η + ((2 ^ (r+1) * 2 ^ (r+1) - 2 ^ (r+1) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree := by
  classical
  have hPi : Irreducible P := Fact.out
  let f (x : V F g) : ℂ := (residueQuadraticChar P (A + B * x.1 ^ p) : ℂ)
  let bad := badCubeTuples (g := g) P M
  have hf (x : V F g) : ‖f x‖ ≤ 1 := norm_residueChar_le_one _ _
  obtain ⟨a, ha⟩ := iterated_localSymbol_cube_eval (g := g) hp2 hPm hPi hB A M
  have hgood (h : PeriodTuple g M) (hh : h ∉ bad) :
      ‖𝔼 x, iteratedDifference (fun j => periodMul g (M j) (h j)) f x‖ ≤ η := by
    let Q := cubePolynomial P M h a
    let b : ℂ := (residueQuadraticChar P B : ℂ) ^ (2 ^ (r+1) : ℕ)
    let c (y : AdjoinRoot P) : ℂ := (residueCharLift hPm hPi (Q.eval y) : ℂ)
    have hP (x : V F g) : iteratedDifference (fun j => periodMul g (M j) (h j)) f x =
        b * c (residueProjection g P x) := by
      rw [show f = _ from rfl, ha]
      simp only [Int.cast_mul, Int.cast_pow, b, c, Q]
    have hmean :
       (𝔼 x, iteratedDifference (fun j => periodMul g (M j) (h j)) f x) =
        b * 𝔼 y : AdjoinRoot P, c y := by
      calc
        _ = 𝔼 x, b * c (residueProjection g P x) := expect_congr rfl fun x _ => hP x
        _ = _ := by rw [← mul_expect, expect_comp_surjective_addHom _ (residueProjection_surjective hPm hPg) c]
    have hb : ‖b‖ ≤ 1 := by
      unfold b
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_residueChar_le_one P B)
    have hc : ‖𝔼 y, c y‖ ≤ η := hLocal Q
      (cubePolynomial_separable P M h a ((not_mem_badCubeTuples_iff P M h).mp hh))
      (cubePolynomial_natDegree P M h a)
    rw [hmean, norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (by simpa only [one_mul] using hc)
  apply (finite_iterated_signed_differencing_twisted_of_good
    (fun j => periodMul g (M j)) w f hf ξ bad hη hgood).trans
  exact add_le_add le_rfl (badCubeTuples_density_le hPm hPi M hM hg)


end
end OddTwin.SameDGroupedCube
