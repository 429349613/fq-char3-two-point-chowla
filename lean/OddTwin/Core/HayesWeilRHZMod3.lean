module

public import OddTwin.Core.Char3ClosureAssembly
public import OddTwin.Core.PrimeJetInverseRoots
public import HayesCharacters.MomentClosure

import Mathlib.Tactic

/-!
# Unconditional `ClassicalHayesWeilRH` bridge from `HayesCharacters`

Bridges `HayesCharacters.MomentBounds.FullBoxHayesWeilLe` (and unconditionally
`HayesCharacters.weilHayes_moment_bound` over `ZMod 3`, ported from Ruiyi Zhang's
Apache-2.0 Stepanov–Bombieri + Lang-tower proof) directly to
`OddTwin.Char3ClosureAssembly.ClassicalHayesWeilRH`.

All theorems depend strictly on `{propext, Classical.choice, Quot.sound}` with
zero `sorry` and zero custom axioms.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial
open Polynomial Finset
open OddTwin OddTwin.PrimeJetRayLabels OddTwin.PrimeJetInverseRoots
open OddTwin.PrimeJetRangeLower OddTwin.PrimeJetSquareRootRange OddTwin.DoubleEmptyScaledPrimeSieve
open OddTwin.Char3ClosureAssembly
open HayesCharacters HayesCharacters.MomentBounds

namespace OddTwin.HayesWeilRHBridge

noncomputable section

section GenericBridge

variable {F : Type*} [Field F] [Fintype F]

private theorem topConstant_eq_constant (h : ℕ) (x : ResidueRing ((X : F[X]) ^ (h + 1))) :
    topConstant h x = HayesCharacters.MomentBounds.constant F h x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change topConstant h (residue ((X : F[X]) ^ (h + 1)) f) =
    HayesCharacters.MomentBounds.constant F h (truncMk F h f)
  rw [topConstant_residue, constant_mk]

/-- Canonical multiplicative equivalence between `OddTwin`'s `TopGroup` and `HayesCharacters`'s `Top`. -/
def topGroupEquiv (h : ℕ) :
    OddTwin.PrimeJetRayLabels.TopGroup F h ≃* HayesCharacters.MomentBounds.Top F h where
  toFun u := ⟨u.1, by
    change Units.map (HayesCharacters.MomentBounds.constant F h).toMonoidHom u.1 = 1
    apply Units.ext
    change HayesCharacters.MomentBounds.constant F h (u.1 : ResidueRing ((X : F[X]) ^ (h + 1))) = 1
    rw [← topConstant_eq_constant]
    exact congrArg Units.val u.2⟩
  invFun u := ⟨u.1, by
    change Units.map (topConstant (F := F) h).toMonoidHom u.1 = 1
    apply Units.ext
    change topConstant (F := F) h (u.1 : ResidueRing ((X : F[X]) ^ (h + 1))) = 1
    rw [topConstant_eq_constant]
    exact congrArg Units.val u.2⟩
  left_inv u := Subtype.ext rfl
  right_inv u := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Canonical multiplicative equivalence between `RayGroup I h` and the `FullBoxChar` domain. -/
def rayGroupEquivFullBox (I : F[X]) (h : ℕ) :
    RayGroup I h ≃* (Residue F I)ˣ × Top F h :=
  MulEquiv.prodCongr (MulEquiv.refl _) (topGroupEquiv h)

/-- Convert a multiplicative `RayGroup` character to a `HayesCharacters.MomentBounds.FullBoxChar`. -/
def toFullBoxChar {I : F[X]} {h : ℕ} (χ : RayGroup I h →* ℂ) : FullBoxChar F I h where
  toFun x := χ ((rayGroupEquivFullBox I h).symm (Additive.toMul x))
  map_zero_eq_one' := by
    change χ ((rayGroupEquivFullBox I h).symm 1) = 1
    rw [map_one, map_one]
  map_add_eq_mul' x y := by
    change χ ((rayGroupEquivFullBox I h).symm (Additive.toMul x * Additive.toMul y)) = _
    rw [map_mul, map_mul]

theorem toFullBoxChar_ne_one {I : F[X]} {h : ℕ} {χ : RayGroup I h →* ℂ} (hχ : χ ≠ 1) :
    toFullBoxChar χ ≠ 1 := by
  intro heq
  apply hχ
  ext g
  have h1 : toFullBoxChar χ (Additive.ofMul (rayGroupEquivFullBox I h g)) =
      (1 : FullBoxChar F I h) (Additive.ofMul (rayGroupEquivFullBox I h g)) :=
    congrArg (fun φ : FullBoxChar F I h => φ (Additive.ofMul (rayGroupEquivFullBox I h g))) heq
  simpa [toFullBoxChar] using h1

theorem fullBoxValue_toFullBoxChar_eq {I : F[X]} {h n : ℕ}
    (χ : RayGroup I h →* ℂ) {P : F[X]} (hPm : P.Monic) (hPd : P.natDegree = n) :
    fullBoxValue F (toFullBoxChar χ) P =
      if hc : IsCoprime I P then
        χ (labelOfDegree I h n ⟨⟨P, hPm, hPd⟩, hc⟩)
      else 0 := by
  classical
  unfold fullBoxValue
  rw [dite_eq_left hPm]
  by_cases hc : IsCoprime I P
  · have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {I}) P) :=
      isUnit_residue_iff.mpr hc
    rw [dite_eq_left hu, dite_eq_left hc]
    change χ ((rayGroupEquivFullBox I h).symm (hu.unit, topClass F h P hPm)) = _
    congr 1
  · have hu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {I}) P) :=
      fun h' => hc (isUnit_residue_iff.mp h')
    rw [dite_eq_right hu, dite_eq_right hc]

theorem sum_monics_fullBoxValue_eq_rayCoefficient {I : F[X]} {h n : ℕ}
    (χ : RayGroup I h →* ℂ) :
    ∑ P ∈ monics F n, fullBoxValue F (toFullBoxChar χ) P = rayCoefficient I h χ n := by
  classical
  let _ : Fintype (ReducedAt I n) := Fintype.ofFinite _
  have hmem : ∀ P : F[X], P ∈ monics F n ↔ P ∈ M F n := fun P =>
    HayesCharacters.ArithmeticEuler.mem_monics_iff
  have hsum :
      ∑ P ∈ monics F n, fullBoxValue F (toFullBoxChar χ) P =
        ∑ P ∈ (monics F n).filter (fun P => IsCoprime I P),
          fullBoxValue F (toFullBoxChar χ) P := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro P hP hnot
    obtain ⟨hPm, hPd⟩ := (hmem P).mp hP
    rw [fullBoxValue_toFullBoxChar_eq χ hPm hPd]
    have hnc : ¬ IsCoprime I P := fun hc => hnot (Finset.mem_filter.mpr ⟨hP, hc⟩)
    rw [dite_eq_right hnc]
  rw [hsum, rayCoefficient]
  refine Finset.sum_bij (fun P hP =>
    ⟨⟨P, ((hmem P).mp (Finset.mem_filter.mp hP).1).1,
         ((hmem P).mp (Finset.mem_filter.mp hP).1).2⟩,
     (Finset.mem_filter.mp hP).2⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro P₁ _ P₂ _ hEq
    exact congrArg (fun z : ReducedAt I n => z.1.1) hEq
  · intro z _
    refine ⟨z.1.1, Finset.mem_filter.mpr ⟨(hmem z.1.1).mpr z.1.2, z.2⟩, ?_⟩
    exact Subtype.ext (Subtype.ext rfl)
  · intro P hP
    have hPm : P.Monic := ((hmem P).mp (Finset.mem_filter.mp hP).1).1
    have hPd : P.natDegree = n := ((hmem P).mp (Finset.mem_filter.mp hP).1).2
    have hc : IsCoprime I P := (Finset.mem_filter.mp hP).2
    rw [fullBoxValue_toFullBoxChar_eq χ hPm hPd, dite_eq_left hc]

private theorem inverseRootPolynomial_filter_ne_zero (roots : List ℂ) :
    inverseRootPolynomial (roots.filter (fun α => decide (α ≠ 0))) =
      inverseRootPolynomial roots := by
  induction roots with
  | nil => simp [inverseRootPolynomial]
  | cons a rs ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, inverseRootPolynomial, List.map_cons, List.prod_cons, map_zero, zero_mul,
        sub_zero, one_mul]
      exact ih
    · simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte,
        inverseRootPolynomial, List.map_cons, List.prod_cons]
      rw [show (List.map (fun α => 1 - C α * X) (rs.filter (fun α => decide (α ≠ 0)))).prod =
        inverseRootPolynomial (rs.filter (fun α => decide (α ≠ 0))) from rfl, ih]
      rfl

private theorem norm_le_of_mem_reverse_roots_inverseRootPolynomial
    {r : ℝ} (roots : List ℂ) (hr : ∀ α ∈ roots, ‖α‖ ≤ r)
    {a : ℂ} (ha : a ∈ (inverseRootPolynomial roots).reverse.roots) : ‖a‖ ≤ r := by
  let rs := roots.filter (fun α => decide (α ≠ 0))
  have hP : inverseRootPolynomial roots = inverseRootPolynomial rs :=
    (inverseRootPolynomial_filter_ne_zero roots).symm
  let S : Multiset ℂ := rs
  let Q : ℂ[X] := (S.map (fun b => X - C b)).prod
  have hQrev : Q.reverse = inverseRootPolynomial rs := by
    rw [reverse_prod_X_sub_C]
    simp [inverseRootFactors, inverseRootPolynomial, S]
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Q, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C,
      zero_sub]
    intro hz
    rw [Multiset.prod_eq_zero_iff] at hz
    obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.mp hz
    have hbrs : b ∈ rs := hb
    have hne : b ≠ 0 := of_decide_eq_true (List.mem_filter.mp hbrs).2
    exact hne (neg_eq_zero.mp hb0)
  have hrevrev : (inverseRootPolynomial roots).reverse = Q := by
    rw [hP, ← hQrev]
    have hdeg_le : Q.reverse.natDegree ≤ Q.natDegree := by
      simpa [Polynomial.reverse] using Polynomial.natDegree_reflect_le (p := Q) (N := Q.natDegree)
    have hdeg_ge : Q.natDegree ≤ Q.reverse.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
      exact hQ0
    have hdeg : Q.reverse.natDegree = Q.natDegree := le_antisymm hdeg_le hdeg_ge
    change Polynomial.reflect Q.reverse.natDegree (Polynomial.reflect Q.natDegree Q) = Q
    rw [hdeg, Polynomial.reflect_reflect]
  rw [hrevrev] at ha
  have hQne : Q ≠ 0 := fun hz => hQ0 (by simp [hz])
  have heval : Q.eval a = 0 := (Polynomial.mem_roots hQne).mp ha
  simp only [Q, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    at heval
  rw [Multiset.prod_eq_zero_iff] at heval
  obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp heval
  have hab : a = b := sub_eq_zero.mp hba
  subst hab
  exact hr a (List.mem_filter.mp hb).1

/-- Any `FullBoxHayesWeilLe F` theorem (or weaker bound with arbitrary root count) immediately
discharges `OddTwin.Char3ClosureAssembly.ClassicalHayesWeilRH F`. -/
theorem classicalHayesWeilRH_of_fullBoxBound
    (hWeil : ∀ (M : HayesCharacters.Poly F), M.Monic → ∀ (ell : ℕ) (χ : FullBoxChar F M ell), χ ≠ 1 →
      ∃ roots : List ℂ,
        (∀ α ∈ roots, ‖α‖ ≤ Real.sqrt (Fintype.card F : ℝ)) ∧
        ∀ n, (inverseRootPolynomial roots).coeff n =
          ∑ P ∈ monics F n, fullBoxValue F χ P) :
    ClassicalHayesWeilRH F where
  rayRadius_sqrt := by
    intro I hI h χ hχ a ha
    obtain ⟨roots, hrad, hcoeff⟩ := hWeil I hI h (toFullBoxChar χ) (toFullBoxChar_ne_one hχ)
    have hPoly : rayLPolynomial χ = inverseRootPolynomial roots := by
      ext n
      rw [coeff_rayLPolynomial hI hχ n, hcoeff n, sum_monics_fullBoxValue_eq_rayCoefficient]
    rw [hPoly] at ha
    exact norm_le_of_mem_reverse_roots_inverseRootPolynomial roots hrad ha

theorem classicalHayesWeilRH_of_fullBoxHayesWeilLe (hWeil : FullBoxHayesWeilLe F) :
    ClassicalHayesWeilRH F :=
  classicalHayesWeilRH_of_fullBoxBound fun M hM ell χ hχ => by
    obtain ⟨roots, _, hrad, hcoeff⟩ := hWeil M hM ell χ hχ
    exact ⟨roots, hrad, hcoeff⟩

end GenericBridge

section ZMod3Unconditional

/-- **Unconditional `ClassicalHayesWeilRH (ZMod 3)`**: zero external axioms, proved directly
from the Stepanov–Bombieri + Lang-tower theorem `HayesCharacters.weilHayes_moment_bound`. -/
theorem classicalHayesWeilRH_zmod3 : ClassicalHayesWeilRH (ZMod 3) :=
  classicalHayesWeilRH_of_fullBoxBound fun M hM ell χ hχ => by
    obtain ⟨roots, _, hrad, hcoeff⟩ := HayesCharacters.weilHayes_moment_bound M hM ell χ hχ
    refine ⟨roots, ?_, hcoeff⟩
    intro α hα
    simpa only [ZMod.card, Nat.cast_ofNat] using hrad α hα

/-- Unconditional growing-conductor prime-chart lower bound over `𝔽₃[T]`. -/
theorem zmod3_growing_prime_chart_lower {I : (ZMod 3)[X]} (hI : I.Monic) {n h a : ℕ}
    (hn : 0 < n) (D₀ : M (ZMod 3) n) (hD : IsCoprime I D₀.1)
    (hFit : I.natDegree + h + a ≤ n / 2)
    (hCut : 2 * (2 * ((I.natDegree + h : ℕ) : ℝ) + (Fintype.card (ZMod 3) : ℝ)) ≤
      (Fintype.card (ZMod 3) : ℝ) ^ a) :
    inverseUnitFactor I hI.ne_zero / (2 * (n : ℝ)) ≤
      𝔼 x : V (ZMod 3) (n - (I.natDegree + h)), primeChartIndicator D₀.1 I x :=
  hayes_implies_growing_prime_chart_lower classicalHayesWeilRH_zmod3 hI hn D₀ hD hFit hCut

/-- Unconditional conductor-sensitive logarithmic prime-progression bound over `𝔽₃[T]`. -/
theorem zmod3_shortLogPrimeSum_bound {B I E : (ZMod 3)[X]} {d top : ℕ}
    (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree) (hI : I.Monic)
    (hBI : IsCoprime B I) (hIE : I ∣ E) (hE : E ≠ 0) (hd : 0 < d) (ht : top ≤ d)
    (φ : AddChar (ZMod 3) ℂ) (hφ : φ ≠ 1) (k : (ZMod 3)[X]) (hk : ¬ B ∣ k)
    (P₀ : M (ZMod 3) d) (hP₀ : IsCoprime I P₀.val) :
    (d : ℝ) * ‖∑ P ∈ OddTwin.CartierTwoSlotLogProgressionReduction.shortPrimeBlock E I P₀ top,
      OddTwin.CartierTwoSlotLogProgressionReduction.logPhase B hB
        (OddTwin.CartierCanonicalLogMaskFourier.residueLogChar φ B k) P‖ ≤
      ((2 * B.natDegree + I.natDegree + top : ℕ) : ℝ) *
          (Real.sqrt (Fintype.card (ZMod 3) : ℝ)) ^ d +
        2 * (Fintype.card (ZMod 3) : ℝ) ^ (d / 2) + E.natDegree :=
  hayes_implies_shortLogPrimeSum_bound classicalHayesWeilRH_zmod3
    hB hs hb hI hBI hIE hE hd ht φ hφ k hk P₀ hP₀

end ZMod3Unconditional

end

end OddTwin.HayesWeilRHBridge
