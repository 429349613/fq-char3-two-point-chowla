/-
Generalized moment bounds, label-count reduction, and ring-equivalence transport
for full-box Hayes characters over arbitrary finite fields.
-/
module

public import HayesCharacters.BoxEuler
public import HayesCharacters.HayesExtension
public import HayesCharacters.Core.NormFiber
public import HayesCharacters.FullBoxNonzeroRoots
public import HayesCharacters.WeilHayesF3Le
public import HayesCharacters.TameCharacterSumCore

@[expose] public section

open Polynomial
open scoped BigOperators
open HayesCharacters.ArithmeticEuler

namespace HayesCharacters.MomentBounds

noncomputable section
open Classical

private theorem list_sum_eq_grouped_general (roots : List ℂ) (r : ℕ) :
    (roots.map (fun a => a ^ r)).sum =
      ∑ a ∈ roots.toFinset, (roots.count a : ℂ) * a ^ r := by
  classical
  let s : Multiset ℂ := roots
  let F : Multiset ℂ →+ ℂ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun a => a ^ r))
  have h := congrArg F (Multiset.toFinset_sum_count_nsmul_eq s)
  rw [map_sum] at h
  simp only [map_nsmul, nsmul_eq_mul, F, AddMonoidHom.comp_apply,
    Multiset.coe_sumAddMonoidHom, Multiset.coe_mapAddMonoidHom,
    Multiset.map_singleton, Multiset.sum_singleton, s, List.toFinset_coe,
    Multiset.coe_count, Multiset.map_coe, Multiset.sum_coe] at h
  exact h.symm

/-- Generalized inverse-root radius bound from extension prime-power moments over any finite field `K`. -/
theorem fullBox_radius_of_extension_moments_general {K : Type*} [Field K] [Fintype K]
    {M : Poly K} {ell : ℕ} (χ : FullBoxChar K M ell)
    (roots : List ℂ)
    (hcoeff : ∀ n, (inverseRootPolynomial roots).coeff n =
      ∑ P ∈ monics K n, fullBoxValue K χ P)
    {s : ℕ} (hs : 0 < s) {C : ℝ} {N : ℕ}
    (h : ∀ r ≥ N,
      ‖ArithmeticEuler.primePowerCoeff (fullBoxValue K χ) (s * r)‖ ≤
        C * (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r)) :
    ∀ a ∈ roots, ‖a‖ ≤ Real.sqrt (Fintype.card K : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro a ha
  apply norm_le_of_extension_power_sum roots (Real.sqrt_pos.2 hqpos) hs.ne'
      (C := C) (N := max N 1) _ ha
  intro r hr
  have hr0 : 0 < r := (le_max_right N 1).trans hr
  have hrN : N ≤ r := (le_max_left N 1).trans hr
  rw [← list_sum_eq_grouped_general, List.map_map]
  simp only [Function.comp_def, ← pow_mul]
  have hm := fullBox_log_derivative χ roots hcoeff (s * r) (Nat.mul_pos hs hr0)
  rw [← norm_neg ((roots.map (fun x => x ^ (s * r))).sum), ← hm]
  exact h r hrN

/-- Eventual square-root moment bounds along positive extension strides over any finite field `K`. -/
def FullBoxMomentsGeneral (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ (M : Poly K), M.Monic →
    ∀ (ell : ℕ) (χ : FullBoxChar K M ell), χ ≠ 1 →
      ∃ s : ℕ, 0 < s ∧ ∃ (C : ℝ) (N : ℕ), ∀ r ≥ N,
        ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra K E),
          Module.finrank K E = s * r ∧
          ‖∑ x : E, fullBoxValue K χ (ArithmeticEuler.normLinear (K := K) x)‖ ≤
            C * (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r)

/-- Generalized radius bound from extension norm sums. -/
theorem fullBox_radius_of_norm_sums_general {K : Type} [Field K] [Fintype K]
    {M : Poly K} {ell : ℕ} (χ : FullBoxChar K M ell)
    (roots : List ℂ)
    (hcoeff : ∀ n, (inverseRootPolynomial roots).coeff n =
      ∑ P ∈ monics K n, fullBoxValue K χ P)
    {s : ℕ} (hs : 0 < s) {C : ℝ} {N : ℕ}
    (h : ∀ r ≥ N,
      ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra K E),
        Module.finrank K E = s * r ∧
        ‖∑ x : E, fullBoxValue K χ (ArithmeticEuler.normLinear (K := K) x)‖ ≤
          C * (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r)) :
    ∀ a ∈ roots, ‖a‖ ≤ Real.sqrt (Fintype.card K : ℝ) := by
  apply fullBox_radius_of_extension_moments_general χ roots hcoeff hs (C := C) (N := max N 1)
  intro r hr
  have hrN : N ≤ r := (le_max_left N 1).trans hr
  obtain ⟨E, instF, instFin, instAlg, hfin, hbound⟩ := h r hrN
  letI : Field E := instF
  letI : Fintype E := instFin
  letI : Algebra K E := instAlg
  have hsum := sum_normLinear (K := K) (L := E) (fullBoxValue K χ)
    (fun _ _ => fullBoxValue_mul_monic χ) (fullBoxValue_one χ)
  rw [hfin] at hsum
  rw [← hsum]
  exact hbound

/-- From generalized full-box moments to `FullBoxHayesWeilLe K`. -/
theorem fullBoxHayesWeilLe_of_allMoments_general {K : Type} [Field K] [Fintype K]
    (h : FullBoxMomentsGeneral K) : FullBoxHayesWeilLe K := by
  classical
  intro M hM ell χ hχ
  obtain ⟨roots, hlength, _, hcoeff⟩ := fullBox_nonzero_inverse_roots_with_length hM χ hχ
  obtain ⟨s, hs, C, N, hmoment⟩ := h M hM ell χ hχ
  refine ⟨roots, hlength.trans (Nat.sub_le _ _),
    fullBox_radius_of_norm_sums_general χ roots hcoeff hs hmoment, hcoeff⟩

private theorem fullBox_sum_eq_torsor_fibre_sum_general {E H : Type*} [Fintype E] [Fintype H]
    (val : E → ℂ) (Bad : Finset E) (ev : E → H) (ψ : H → ℂ)
    (hbad : ∀ x ∈ Bad, val x = 0)
    (hgood : ∀ x : E, x ∉ Bad → val x = ψ (ev x)) :
    (∑ h : H, ((Finset.univ \ Bad).filter (fun x => ev x = h)).card) =
      Fintype.card E - Bad.card ∧
    (∑ x : E, val x) =
      ∑ h : H, ψ h * (((Finset.univ \ Bad).filter (fun x => ev x = h)).card : ℂ) := by
  classical
  let U : Finset E := Finset.univ \ Bad
  have hU_card : U.card = Fintype.card E - Bad.card := by
    have hdisj : Disjoint U Bad := Finset.sdiff_disjoint
    have hunion : U ∪ Bad = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ Bad)
    have hsum : U.card + Bad.card = Fintype.card E := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  have hpart : (∑ h : H, (U.filter (fun x => ev x = h)).card) = U.card :=
    (Finset.card_eq_sum_card_fiberwise (s := U) (t := Finset.univ) (f := ev)
      (fun _ _ => Finset.mem_univ _)).symm
  refine ⟨hpart.trans hU_card, ?_⟩
  have hres : (∑ x : E, val x) = ∑ x ∈ U, val x := by
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    intro x _ hxU
    have hxBad : x ∈ Bad := by
      by_contra hnot
      exact hxU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
    exact hbad x hxBad
  rw [hres, ← Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.univ) (g := ev)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hconst : ∀ x ∈ U.filter (fun x => ev x = h), val x = ψ h := by
    intro x hxF
    obtain ⟨hxU, hev⟩ := Finset.mem_filter.mp hxF
    rw [hgood x (Finset.mem_sdiff.mp hxU).2, hev]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Uniform square-root label-count interface over an arbitrary finite field `K`. -/
def FullBoxLabelCountsGeneral (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ (M : Poly K), M.Monic →
    ∀ (ell : ℕ) (χ : FullBoxChar K M ell), χ ≠ 1 →
      ∃ (s N : ℕ) (B : ℕ) (A : ℝ), 0 < s ∧ 0 ≤ A ∧
        ∀ r ≥ N,
          ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra K E)
            (H : Type) (_ : Fintype H)
            (bad : Finset E) (label : E → H) (weight : H → ℂ),
            Module.finrank K E = s * r ∧
            0 < Fintype.card H ∧
            (∑ h : H, weight h) = 0 ∧
            (∀ h, ‖weight h‖ ≤ 1) ∧ bad.card ≤ B ∧
            (∀ x ∈ bad, fullBoxValue K χ (ArithmeticEuler.normLinear (K := K) x) = 0) ∧
            (∀ x ∉ bad, fullBoxValue K χ (ArithmeticEuler.normLinear (K := K) x) = weight (label x)) ∧
            (∀ h, (Fintype.card H : ℝ) *
              (((Finset.univ \ bad).filter (fun x => label x = h)).card : ℝ) ≤
              (Fintype.card E : ℝ) + A * (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r))

/-- Reduction from generalized label counts to `FullBoxMomentsGeneral K`. -/
theorem fullBoxMomentsGeneral_of_label_counts {K : Type} [Field K] [Fintype K]
    (h : FullBoxLabelCountsGeneral K) : FullBoxMomentsGeneral K := by
  classical
  intro M hM ell χ hχ
  obtain ⟨s, N, B, A, hs, hA, hcounts⟩ := h M hM ell χ hχ
  refine ⟨s, hs, 2 * (A + (B : ℝ)), N, ?_⟩
  intro r hr
  obtain ⟨E, instF, instFin, instAlg, H, instH, bad, label, weight,
    hfin, hm, hz, hn, hB, hbad, hgood, hu⟩ := hcounts r hr
  letI : Field E := instF
  letI : Fintype E := instFin
  letI : Algebra K E := instAlg
  letI : Fintype H := instH
  refine ⟨E, instF, instFin, instAlg, hfin, ?_⟩
  let counts (i : H) := ((Finset.univ \ bad).filter (fun x => label x = i)).card
  let R := (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r)
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := K))
  have hR : 1 ≤ R := one_le_pow₀ (by simpa using Real.sqrt_le_sqrt hq1)
  obtain ⟨hp, heq⟩ := fullBox_sum_eq_torsor_fibre_sum_general _ bad label weight hbad hgood
  have hpart : (∑ i : H, (counts i : ℝ)) = (Fintype.card E : ℝ) - (bad.card : ℝ) := by
    rw [← Nat.cast_sum, show (∑ i : H, counts i) = Fintype.card E - bad.card from hp,
      Nat.cast_sub (Finset.card_le_univ bad)]
  have hbound := TameCharacterSums.tame_moment_bound_of_uniform_upper weight hz hn counts
    (Fintype.card E) bad.card (A * R) hm
    (mul_nonneg hA (zero_le_one.trans hR)) hpart hu
  have hbadR : (bad.card : ℝ) ≤ (B : ℝ) * R := calc
    _ ≤ (B : ℝ) := by exact_mod_cast hB
    _ = (B : ℝ) * 1 := by rw [mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg B)
  rw [heq]
  calc
    _ ≤ 2 * (A * R + (bad.card : ℝ)) := hbound
    _ ≤ 2 * (A * R + (B : ℝ) * R) := by gcongr
    _ = _ := by change _ = 2 * (A + (B : ℝ)) * R; ring

/-! ### Universe-polymorphic transport of `FullBoxHayesWeilLe` along a ring isomorphism -/

private def residueEquivOfRingEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (M : Poly K) :
    Residue K M ≃+* Residue L (M.map e.toRingHom) :=
  Ideal.quotientEquiv (Ideal.span {M}) (Ideal.span {M.map e.toRingHom})
    (Polynomial.mapEquiv e) (by
      rw [Ideal.map_span, Set.image_singleton]
      rfl)

private theorem residueEquivOfRingEquiv_mk {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (M P : Poly K) :
    residueEquivOfRingEquiv e M (Ideal.Quotient.mk (Ideal.span {M}) P) =
      Ideal.Quotient.mk (Ideal.span {M.map e.toRingHom}) (P.map e.toRingHom) := rfl

private def truncEquivOfRingEquiv {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (e : K ≃+* L) (ell : ℕ) :
    Truncated K ell ≃+* Truncated L ell :=
  (residueEquivOfRingEquiv e ((X : Poly K) ^ (ell + 1))).trans
    (Ideal.quotEquivOfEq (by rw [Polynomial.map_pow, Polynomial.map_X]))

private theorem truncEquivOfRingEquiv_mk {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (e : K ≃+* L) (ell : ℕ) (P : Poly K) :
    truncEquivOfRingEquiv e ell (truncMk K ell P) = truncMk L ell (P.map e.toRingHom) := rfl

private theorem constant_truncEquivOfRingEquiv {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (e : K ≃+* L) (ell : ℕ) (x : Truncated K ell) :
    constant L ell (truncEquivOfRingEquiv e ell x) = e (constant K ell x) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncEquivOfRingEquiv_mk, constant_mk, constant_mk, Polynomial.coeff_map]
  rfl

private def topEquivOfRingEquiv {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (e : K ≃+* L) (ell : ℕ) :
    Top K ell ≃* Top L ell where
  toFun u := ⟨Units.map (truncEquivOfRingEquiv e ell).toMonoidHom u.val, by
    show Units.map (constant L ell).toMonoidHom _ = 1
    apply Units.ext
    change constant L ell (truncEquivOfRingEquiv e ell u.val.val) = 1
    rw [constant_truncEquivOfRingEquiv, constant_top K ell u, map_one]⟩
  invFun v := ⟨Units.map (truncEquivOfRingEquiv e ell).symm.toMonoidHom v.val, by
    show Units.map (constant K ell).toMonoidHom _ = 1
    apply Units.ext
    apply e.injective
    change e (constant K ell ((truncEquivOfRingEquiv e ell).symm v.val.val)) = e 1
    rw [← constant_truncEquivOfRingEquiv e ell, RingEquiv.apply_symm_apply, constant_top L ell v, map_one]⟩
  left_inv u := Subtype.ext (Units.ext (RingEquiv.symm_apply_apply (truncEquivOfRingEquiv e ell) u.val.val))
  right_inv v := Subtype.ext (Units.ext (RingEquiv.apply_symm_apply (truncEquivOfRingEquiv e ell) v.val.val))
  map_mul' a b := Subtype.ext (map_mul _ _ _)

private theorem reverse_map_ringEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (P : Poly K) :
    (P.map e.toRingHom).reverse = P.reverse.map e.toRingHom := by
  have hdeg : (P.map e.toRingHom).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective e.injective P
  ext k
  rw [Polynomial.coeff_reverse, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_reverse, hdeg]

private theorem topEquivOfRingEquiv_topClass {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (e : K ≃+* L) (ell : ℕ) (P : Poly K) (hP : P.Monic) :
    topEquivOfRingEquiv e ell (topClass K ell P hP) =
      topClass L ell (P.map e.toRingHom) (hP.map e.toRingHom) := by
  apply Subtype.ext
  apply Units.ext
  change truncEquivOfRingEquiv e ell (topClass K ell P hP).val.val =
    (topClass L ell (P.map e.toRingHom) (hP.map e.toRingHom)).val.val
  simp only [topClass, topOfConstOne_val, truncEquivOfRingEquiv_mk, reverse_map_ringEquiv]

/-- Transport `FullBoxHayesWeilLe` across any ring isomorphism `e : K ≃+* L` (universe-polymorphic). -/
theorem fullBoxHayesWeilLe_of_ringEquiv {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (e : K ≃+* L) (hL : FullBoxHayesWeilLe L) : FullBoxHayesWeilLe K := by
  classical
  intro M hM ell χ hχ
  let M' : Poly L := M.map e.toRingHom
  have hM' : M'.Monic := hM.map e.toRingHom
  let eG : (Residue K M)ˣ × Top K ell ≃* (Residue L M')ˣ × Top L ell :=
    MulEquiv.prodCongr (Units.mapEquiv (residueEquivOfRingEquiv e M).toMulEquiv)
      (topEquivOfRingEquiv e ell)
  let χ' : FullBoxChar L M' ell :=
    { toFun := fun x => χ (Additive.ofMul (eG.symm (Additive.toMul x)))
      map_zero_eq_one' := by
        change χ (Additive.ofMul (eG.symm 1)) = 1
        rw [map_one]
        exact χ.map_zero_eq_one
      map_add_eq_mul' := fun x y => by
        change χ (Additive.ofMul (eG.symm (Additive.toMul x * Additive.toMul y))) = _
        rw [map_mul]
        exact χ.map_add_eq_mul _ _ }
  have hχ' : χ' ≠ 1 := by
    intro heq
    apply hχ
    ext a
    have h1 := congrArg (fun φ : FullBoxChar L M' ell => φ (Additive.ofMul (eG (Additive.toMul a)))) heq
    simpa [χ'] using h1
  obtain ⟨roots, hlen, hrad, hcoeff⟩ := hL M' hM' ell χ' hχ'
  have hdeg : M'.natDegree = M.natDegree := hM.natDegree_map e.toRingHom
  have hcard : Fintype.card K = Fintype.card L := Fintype.card_congr e.toEquiv
  refine ⟨roots, by rwa [hdeg] at hlen, by simpa [hcard] using hrad, fun n => ?_⟩
  rw [hcoeff n]
  symm
  refine Finset.sum_bij (fun P _ => P.map e.toRingHom) ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hPm, hPd⟩ := ArithmeticEuler.mem_monics_iff.mp hP
    exact ArithmeticEuler.mem_monics_iff.mpr ⟨hPm.map e.toRingHom, by rw [hPm.natDegree_map, hPd]⟩
  · intro P₁ _ P₂ _ hEq
    exact Polynomial.map_injective e.toRingHom e.injective hEq
  · intro Q hQ
    obtain ⟨hQm, hQd⟩ := ArithmeticEuler.mem_monics_iff.mp hQ
    refine ⟨Q.map e.symm.toRingHom, ArithmeticEuler.mem_monics_iff.mpr
      ⟨hQm.map e.symm.toRingHom, by rw [hQm.natDegree_map, hQd]⟩, ?_⟩
    rw [Polynomial.map_map]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id L := by
      ext x; exact e.apply_symm_apply x
    rw [hcomp, Polynomial.map_id]
  · intro P hP
    obtain ⟨hPm, _⟩ := ArithmeticEuler.mem_monics_iff.mp hP
    have hPm' : (P.map e.toRingHom).Monic := hPm.map e.toRingHom
    unfold fullBoxValue
    dsimp only
    rw [dite_eq_left hPm, dite_eq_left hPm']
    have hu_iff : IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P) ↔
        IsUnit (Ideal.Quotient.mk (Ideal.span {M'}) (P.map e.toRingHom)) := by
      rw [← residueEquivOfRingEquiv_mk e M P]
      exact ⟨fun h => h.map (residueEquivOfRingEquiv e M).toRingHom, fun h => by
        have h1 := h.map (residueEquivOfRingEquiv e M).symm.toRingHom
        change IsUnit ((residueEquivOfRingEquiv e M).symm
          ((residueEquivOfRingEquiv e M) (Ideal.Quotient.mk (Ideal.span {M}) P))) at h1
        rwa [RingEquiv.symm_apply_apply] at h1⟩
    by_cases hu : IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P)
    · have hu' : IsUnit (Ideal.Quotient.mk (Ideal.span {M'}) (P.map e.toRingHom)) := hu_iff.mp hu
      rw [dite_eq_left hu, dite_eq_left hu']
      change χ (Additive.ofMul (hu.unit, topClass K ell P hPm)) =
        χ (Additive.ofMul (eG.symm (hu'.unit, topClass L ell (P.map e.toRingHom) hPm')))
      congr 2
      apply eG.injective
      rw [eG.apply_symm_apply]
      apply Prod.ext
      · apply Units.ext
        change residueEquivOfRingEquiv e M hu.unit.val = hu'.unit.val
        rw [IsUnit.unit_spec hu, IsUnit.unit_spec hu', residueEquivOfRingEquiv_mk]
      · exact topEquivOfRingEquiv_topClass e ell P hPm
    · have hu' : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {M'}) (P.map e.toRingHom)) :=
        fun h => hu (hu_iff.mpr h)
      rw [dite_eq_right hu, dite_eq_right hu']

end
end HayesCharacters.MomentBounds
