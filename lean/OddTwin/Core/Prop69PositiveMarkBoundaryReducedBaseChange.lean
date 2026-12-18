module

public import OddTwin.Core.Prop69PositiveMarkProperBaseChange
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Flat.Basic

/-!
# The base-changed closed boundary is reduced over reduced scalar rings

Over a finite field K of cardinality q, the q-power map on every
K-algebra is K-linear. For reduced algebras A and B it is injective.
The actual q-power map on A ⊗[K] B is their tensor product, so it is
injective and the tensor algebra is reduced. Applying this on the
actual affine cover proves the claim for the base-changed closed
boundary, in particular over an algebraic closure of K.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open OddTwin.Prop69SchemeFrobenius OddTwin.Prop69AffineProjectiveClosure
open OddTwin.Prop69PositiveMarkCompactification OddTwin.Prop69PositiveMarkProperBaseChange

namespace OddTwin.Prop69PositiveMarkBoundaryReducedBaseChange

noncomputable section

universe u

section Tensor

variable {K A B : Type u} [Field K] [Fintype K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]
variable (p n : ℕ) [hK : ExpChar K p] (hq : p ^ n = Fintype.card K)

/-- The genuine q-power map is linear over the finite scalar field. -/
def qPowerAlgHom : A →ₐ[K] A where
  __ := scalarPower p n (algebraMap K A)
  commutes' x := by
    change (algebraMap K A x) ^ (p ^ n) = algebraMap K A x
    rw [← map_pow, hq, FiniteField.pow_card]

@[simp] theorem qPowerAlgHom_apply (a : A) :
    qPowerAlgHom p n hq a = a ^ (p ^ n) := rfl

theorem qPowerAlgHom_injective [_root_.IsReduced A] :
    Function.Injective (qPowerAlgHom (A := A) p n hq) := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Function.injective_of_subsingleton _
  · let _ : Nontrivial A := h
    let _ : ExpChar A p := expChar_of_injective_ringHom (algebraMap K A).injective p
    exact iterateFrobenius_inj A p n

theorem tensor_qPower_eq :
    TensorProduct.map (qPowerAlgHom (A := A) p n hq).toLinearMap
        (qPowerAlgHom (A := B) p n hq).toLinearMap =
      (qPowerAlgHom (A := A ⊗[K] B) p n hq).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  rw [TensorProduct.map_tmul]
  change (a ^ (p ^ n)) ⊗ₜ[K] (b ^ (p ^ n)) = (a ⊗ₜ[K] b) ^ (p ^ n)
  exact (Algebra.TensorProduct.tmul_pow a b _).symm

include hK hq in
theorem reduced_tensor_of_finite_field [_root_.IsReduced A] [_root_.IsReduced B] :
    _root_.IsReduced (A ⊗[K] B) := by
  have h := TensorProduct.map_injective_of_flat_flat (qPowerAlgHom (A := A) p n hq).toLinearMap
    (qPowerAlgHom (A := B) p n hq).toLinearMap
    (qPowerAlgHom_injective (A := A) p n hq) (qPowerAlgHom_injective (A := B) p n hq)
  rw [tensor_qPower_eq] at h
  have hq' : 1 < p ^ n := by rw [hq]; exact Fintype.one_lt_card
  refine (isReduced_iff_pow_one_lt _ hq').mpr (fun x hx => h ?_)
  change x ^ (p ^ n) = 0 ^ (p ^ n)
  rw [hx, zero_pow (expChar_pow_pos K p n).ne']

end Tensor

section ReducedScheme

variable {K L : Type u} [Field K] [Fintype K] [CommRing L] [Algebra K L]
variable [redL : _root_.IsReduced L] (p n : ℕ) [hK : ExpChar K p] (hq : p ^ n = Fintype.card K)
variable {X : Scheme.{u}}

include redL hK hq in
/-- A reduced affine scheme stays reduced after a reduced scalar base
change from a finite field. This uses the literal affine fiber product. -/
theorem reduced_affine_baseChange [IsAffine X] [AlgebraicGeometry.IsReduced X]
    (f : X ⟶ Spec (CommRingCat.of K)) :
    AlgebraicGeometry.IsReduced (pullback f (scalarExtension K L)) := by
  let R := Γ(X, (⊤ : X.Opens))
  let c : CommRingCat.of K ⟶ R := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let _ : Algebra K R := c.hom.toAlgebra
  let _ : _root_.IsReduced R := AlgebraicGeometry.IsReduced.component_reduced (X := X) _
  have hc : X.isoSpec.inv ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [← Scheme.isoSpec_inv_naturality f, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let e := pullbackOver (scalarExtension K L) X.isoSpec.inv hc
  let _ : IsIso e := by
    unfold e pullbackOver
    infer_instance
  let _ : _root_.IsReduced (R ⊗[K] L) := reduced_tensor_of_finite_field p n hq
  have h : AlgebraicGeometry.IsReduced
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap K R))) (scalarExtension K L)) :=
    ObjectProperty.prop_of_iso (AlgebraicGeometry.IsReduced ·)
      (pullbackSpecIso K R L).symm inferInstance
  exact ObjectProperty.prop_of_iso (AlgebraicGeometry.IsReduced ·) (asIso e) h

include redL hK hq in
/-- Every reduced scheme over the finite field remains reduced on
base change to a reduced scalar algebra. -/
theorem reduced_scheme_baseChange [AlgebraicGeometry.IsReduced X]
    (f : X ⟶ Spec (CommRingCat.of K)) :
    AlgebraicGeometry.IsReduced (pullback f (scalarExtension K L)) := by
  let 𝒰 := X.affineCover
  refine (AlgebraicGeometry.IsReduced.iff_of_openCover _
    (𝒰.pullback₁ (pullback.fst f (scalarExtension K L)))).mpr fun i => ?_
  let j : X.affineCover.I₀ := i
  let _ : IsAffine (X.affineCover.X j) := Scheme.isAffine_affineCover X j
  let _ : AlgebraicGeometry.IsReduced (X.affineCover.X j) :=
    isReduced_of_isOpenImmersion (X.affineCover.f j)
  have hred : AlgebraicGeometry.IsReduced (pullback (X.affineCover.f j ≫ f) (scalarExtension K L)) :=
    reduced_affine_baseChange p n hq (X.affineCover.f j ≫ f)
  let e := (pullbackOver_isPullback (scalarExtension K L)
    (f := X.affineCover.f j ≫ f) (g := f) (X.affineCover.f j) rfl).isoPullback
  exact ObjectProperty.prop_of_iso (AlgebraicGeometry.IsReduced ·) e hred

end ReducedScheme

section Boundary

variable {X : Scheme.{u}}

/-- The reduced induced closed subscheme is actually reduced. -/
theorem vanishingIdeal_subscheme_reduced (Z : TopologicalSpace.Closeds X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  refine (AlgebraicGeometry.IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr fun i => ?_
  let U : X.affineOpens := i
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, U.val) ⧸ I.ideal U)))
  rw [AlgebraicGeometry.affine_isReduced_iff, ← Ideal.isRadical_iff_quotient_reduced]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem compactBoundary_reduced (K : Type u) [CommRing K] :
    AlgebraicGeometry.IsReduced (CompactBoundary K) :=
  vanishingIdeal_subscheme_reduced _

variable (K L : Type u) [Field K] [Fintype K] [CommRing L] [Algebra K L]
variable [redL : _root_.IsReduced L] (p n : ℕ) [hK : ExpChar K p] (hq : p ^ n = Fintype.card K)

include redL hK hq in
/-- The literal pulled-back closed boundary, not a second reduction of
that boundary, is reduced over every reduced scalar algebra. -/
theorem actualBoundaryL_reduced : AlgebraicGeometry.IsReduced (BoundaryL K L) := by
  let _ := compactBoundary_reduced K
  exact reduced_scheme_baseChange p n hq (compactBoundaryImmersion K ≫ compactToBase K)

end Boundary

end

end OddTwin.Prop69PositiveMarkBoundaryReducedBaseChange
