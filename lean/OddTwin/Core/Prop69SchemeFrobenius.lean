module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius on a scheme over a field of exponential characteristic p

The actual sheaf endomorphism is given by p-power iteration, with
identity underlying continuous map. Locality follows on each stalk by
writing an element as a germ. No projective gluing or cohomological
trace theorem is used.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace OddTwin.Prop69SchemeFrobenius

noncomputable section

universe u

variable {K R : Type u} [Field K] [CommRing R] (p n : ℕ) [ExpChar K p]

/-- Power ring hom on any ring receiving the scalar field. Empty open
sections can be the zero ring, so the construction does not require
every section ring to have exact exponential characteristic p. -/
def scalarPower (a : K →+* R) : R →+* R where
  toFun x := x ^ (p ^ n)
  map_one' := one_pow _
  map_zero' := zero_pow (expChar_pow_pos K p n).ne'
  map_mul' x y := mul_pow x y _
  map_add' x y := by
    rcases subsingleton_or_nontrivial R with h | h
    · exact Subsingleton.elim _ _
    · let _ : Nontrivial R := h
      let _ : ExpChar R p := expChar_of_injective_ringHom a.injective p
      exact (iterateFrobenius R p n).map_add x y

@[simp] theorem scalarPower_apply (a : K →+* R) (x : R) :
    scalarPower p n a x = x ^ (p ^ n) := rfl

variable {X Y : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of K))

/-- The scalar structure on each section ring, from the actual structure morphism. -/
def sectionScalar (U : X.Opens) : K →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ π.appTop ≫
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom

def powerOnPresheaf : X.presheaf ⟶ X.presheaf where
  app U := CommRingCat.ofHom (scalarPower p n (sectionScalar π U.unop))
  naturality U V f := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (X.presheaf.map f).hom a ^ (p ^ n) =
      (X.presheaf.map f).hom (a ^ (p ^ n))
    exact ((X.presheaf.map f).hom.map_pow a _).symm

abbrev powerOnPresheafedSpace : X.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 _
  c := powerOnPresheaf p n π

set_option backward.isDefEq.respectTransparency false in
theorem powerOnStalk (x : X) (a : X.presheaf.stalk x) :
    (powerOnPresheafedSpace p n π).stalkMap x a = a ^ (p ^ n) := by
  obtain ⟨U,hU,b,rfl⟩ := X.presheaf.exists_germ_eq a
  exact (PresheafedSpace.stalkMap_germ_apply
    (powerOnPresheafedSpace p n π) U x hU b).trans
    ((X.presheaf.germ U x hU).hom.map_pow b _)

/-- The actual Frobenius iterate of the scheme over the field;
this is the absolute map (not the relative base-change map). -/
def schemeFrobenius : X ⟶ X :=
  ⟨⟨powerOnPresheafedSpace p n π, fun x => ⟨fun a ha => by
    exact (isUnit_pow_iff (expChar_pow_pos K p n).ne').mp
      ((powerOnStalk p n π x a) ▸ ha)⟩⟩⟩

@[simp] theorem schemeFrobenius_base : (schemeFrobenius p n π).base = 𝟙 _ := rfl

@[simp] theorem schemeFrobenius_point (x : X) : schemeFrobenius p n π x = x := rfl

@[simp] theorem schemeFrobenius_app (U : X.Opens) (a : Γ(X, U)) :
    (schemeFrobenius p n π).app U a = a ^ (p ^ n) := rfl

@[simp] theorem schemeFrobenius_appTop (a : Γ(X, (⊤ : X.Opens))) :
    (schemeFrobenius p n π).appTop a = a ^ (p ^ n) := rfl

@[simp] theorem schemeFrobenius_stalk (x : X) (a : X.presheaf.stalk x) :
    (schemeFrobenius p n π).stalkMap x a = a ^ (p ^ n) :=
  powerOnStalk p n π x a

set_option backward.isDefEq.respectTransparency false in
/-- Naturality for all actual scheme morphisms. The given scalar maps
are only used to justify the power operation, not for the resulting action. -/
theorem schemeFrobenius_natural (ρ : Y ⟶ Spec (CommRingCat.of K)) (f : X ⟶ Y) :
    schemeFrobenius p n π ≫ f = f ≫ schemeFrobenius p n ρ := by
  have hbase : (schemeFrobenius p n π ≫ f).base = (f ≫ schemeFrobenius p n ρ).base := rfl
  apply Scheme.Hom.ext hbase
  intro U
  let gX : Γ(X, f ⁻¹ᵁ U) ⟶ Γ(X, f ⁻¹ᵁ U) :=
    CommRingCat.ofHom (scalarPower p n (sectionScalar π (f ⁻¹ᵁ U)))
  let gY : Γ(Y, U) ⟶ Γ(Y, U) :=
    CommRingCat.ofHom (scalarPower p n (sectionScalar ρ U))
  change f.app U ≫ gX ≫ X.presheaf.map (𝟙 (op (f ⁻¹ᵁ U))) = gY ≫ f.app U
  rw [X.presheaf.map_id, Category.comp_id]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (f.app U).hom a ^ (p ^ n) = (f.app U).hom (a ^ (p ^ n))
  exact ((f.app U).hom.map_pow a _).symm

variable (R) in
/-- The general scheme morphism agrees exactly with the literal affine
Spec of the original iterated ring Frobenius. -/
theorem schemeFrobenius_affine [ExpChar R p] (φ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) :
    schemeFrobenius p n φ = Spec.map (CommRingCat.ofHom (iterateFrobenius R p n)) := by
  apply ext_to_Spec
  have he : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (schemeFrobenius p n φ).appTop =
      CommRingCat.ofHom (iterateFrobenius R p n) ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) ^ (p ^ n) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (a ^ (p ^ n))
    exact ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.map_pow a _).symm
  exact he.trans (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (iterateFrobenius R p n)))

/-- For the power q of a finite field of cardinality q, the constructed
scheme Frobenius is an endomorphism over that finite base field. -/
theorem schemeFrobenius_over_finite_field [Fintype K] (hq : p ^ n = Fintype.card K) :
    schemeFrobenius p n π ≫ π = π := by
  rw [schemeFrobenius_natural p n π (𝟙 _) π, schemeFrobenius_affine (R := K) p n]
  have he : iterateFrobenius K p n = RingHom.id K := by
    apply RingHom.ext
    intro a
    rw [iterateFrobenius_def, hq]
    exact FiniteField.pow_card a
  rw [he, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

end

end OddTwin.Prop69SchemeFrobenius
