module

public import OddTwin.Core.Prop69ActualAffineLiftDescent
public import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
public import Mathlib.CategoryTheory.Sites.Types

/-!
# Single affine covers and gluing on the actual pro-étale site

A surjective quasi-compact weakly étale arrow is a singleton cover.
On an affine arrow we can test agreement of sections on the literal
tensor-product double overlap in the small site.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69ActualAffineLiftDescent
open scoped TensorProduct

namespace OddTwin.Prop69ProetaleAffineSingletonGlue

noncomputable section
universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Scheme.{u}}

abbrev forgetProSite (X : Scheme.{u}) := Scheme.ProEt.forget X ⋙ Over.forget X

theorem proSite_hom_ext {V W : X.ProEt} {f g : V ⟶ W} (h : f.left = g.left) : f = g :=
  (forgetProSite X).map_injective h

theorem pro_singleton_cover {V W : X.ProEt} (f : V ⟶ W)
    [WeaklyEtale f.left] [Surjective f.left] [AlgebraicGeometry.QuasiCompact f.left] :
    Sieve.generate (Presieve.singleton f) ∈ Scheme.ProEt.topology X W := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_singleton]
  exact Scheme.Hom.singleton_mem_propQCPrecoverage (P := @WeaklyEtale) (f := f.left)
    inferInstance

theorem sheaf_singleton_exists (F : Sheaf (Scheme.ProEt.topology X) Ab.{v})
    {V W : X.ProEt} (f : V ⟶ W)
    (hf : Sieve.generate (Presieve.singleton f) ∈ Scheme.ProEt.topology X W)
    (x : F.obj.obj (op V))
    (hx : ∀ {U : X.ProEt} (a b : U ⟶ V), a ≫ f = b ≫ f →
      F.obj.map a.op x = F.obj.map b.op x) :
    ∃ y : F.obj.obj (op W), F.obj.map f.op y = x := by
  let P := F.obj ⋙ forget Ab.{v}
  have hP : Presheaf.IsSheaf (Scheme.ProEt.topology X) P :=
    ((sheafCompose (Scheme.ProEt.topology X) (forget Ab.{v})).obj F).property
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).mp hP) _ hf
  have ht := (Presieve.isSheafFor_iff_generate (P := P) _).2 hs
  exact ((Presieve.isSheafFor_singleton.mp ht) x hx).exists

theorem sheaf_singleton_injective (F : Sheaf (Scheme.ProEt.topology X) Ab.{v})
    {V W : X.ProEt} (f : V ⟶ W)
    (hf : Sieve.generate (Presieve.singleton f) ∈ Scheme.ProEt.topology X W) :
    Function.Injective (F.obj.map f.op) := by
  let P := F.obj ⋙ forget Ab.{v}
  have hP : Presheaf.IsSheaf (Scheme.ProEt.topology X) P :=
    ((sheafCompose (Scheme.ProEt.topology X) (forget Ab.{v})).obj F).property
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).mp hP) _ hf
  exact Presieve.isSeparatedFor_singleton.mp ((Presieve.isSheafFor_iff_generate (P := P) _).2 hs).isSeparatedFor

section Affine

variable (R P T : Type u) [CommRing R] [CommRing P] [CommRing T]
  [Algebra R P] [Algebra R T] [Algebra P T] [IsScalarTower R P T]

theorem affineBase_comp : affineBase R T = affineBase P T ≫ affineBase R P := by
  rw [affineBase, affineBase, affineBase, ← Spec.map_comp]
  congr 1
  ext r
  exact IsScalarTower.algebraMap_apply R P T r

theorem weaklyEtale_affineBase_comp [WeaklyEtale (affineBase R P)] [WeaklyEtale (affineBase P T)] :
    WeaklyEtale (affineBase R T) := by
  rw [affineBase_comp R P T]
  infer_instance

theorem weaklyEtale_tensor_right {B C : Type u} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [WeaklyEtale (affineBase R B)] :
    WeaklyEtale (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C).toRingHom)) := by
  have h := pullbackSpecIso_inv_snd R B C
  change (pullbackSpecIso R B C).inv ≫ pullback.snd (affineBase R B) (affineBase R C) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C).toRingHom) at h
  rw [← h]
  infer_instance

theorem surjective_tensor_right {B C : Type u} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Surjective (affineBase R B)] :
    Surjective (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C).toRingHom)) := by
  have h := pullbackSpecIso_inv_snd R B C
  change (pullbackSpecIso R B C).inv ≫ pullback.snd (affineBase R B) (affineBase R C) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C).toRingHom) at h
  rw [← h]
  have : Surjective (pullback.snd (affineBase R B) (affineBase R C)) :=
    MorphismProperty.pullback_snd (P := @Surjective) _ _ inferInstance
  infer_instance

variable [WeaklyEtale (affineBase R P)] [WeaklyEtale (affineBase R T)]
  [WeaklyEtale (affineBase R (T ⊗[P] T))]

def affineCoverArrow : affineTest R T ⟶ affineTest R P :=
  affineArrow R ((Algebra.ofId P T).restrictScalars R)

def doubleProj1 : affineTest R (T ⊗[P] T) ⟶ affineTest R T :=
  affineArrow R ((Algebra.TensorProduct.includeLeft : T →ₐ[P] T ⊗[P] T).restrictScalars R)

def doubleProj2 : affineTest R (T ⊗[P] T) ⟶ affineTest R T :=
  affineArrow R ((Algebra.TensorProduct.includeRight : T →ₐ[P] T ⊗[P] T).restrictScalars R)

/-- The literal affine tensor overlap satisfies the needed lifting property
even for a nonaffine test on the small pro-étale site. -/
theorem affineDoubleOverlap_lift {W : (Spec (CommRingCat.of R)).ProEt}
    (a b : W ⟶ affineTest R T) (h : a ≫ affineCoverArrow R P T = b ≫ affineCoverArrow R P T) :
    ∃ c : W ⟶ affineTest R (T ⊗[P] T),
      c ≫ doubleProj1 R P T = a ∧ c ≫ doubleProj2 R P T = b := by
  have h₀ : a.left ≫ affineBase P T = b.left ≫ affineBase P T := by
    exact congrArg (fun e => e.left) h
  let c₀ := pullback.lift a.left b.left h₀ ≫ (pullbackSpecIso P T T).hom
  have h₁ : c₀ ≫ (doubleProj1 R P T).left = a.left := by
    change (pullback.lift a.left b.left h₀ ≫ (pullbackSpecIso P T T).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[P] T))) = a.left
    rw [Category.assoc, pullbackSpecIso_hom_fst']
    exact pullback.lift_fst a.left b.left h₀
  have h₂ : c₀ ≫ (doubleProj2 R P T).left = b.left := by
    change (pullback.lift a.left b.left h₀ ≫ (pullbackSpecIso P T T).hom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : T →ₐ[P] T ⊗[P] T).toRingHom) = b.left
    have h' := pullbackSpecIso_hom_snd P T T
    change (pullbackSpecIso P T T).hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : T →ₐ[P] T ⊗[P] T).toRingHom) =
      pullback.snd (affineBase P T) (affineBase P T) at h'
    rw [Category.assoc, h']
    exact pullback.lift_snd a.left b.left h₀
  have hc : c₀ ≫ affineBase R (T ⊗[P] T) = W.hom := by
    rw [affineBase_comp R T (T ⊗[P] T), ← Category.assoc]
    change (c₀ ≫ (doubleProj1 R P T).left) ≫ affineBase R T = W.hom
    rw [h₁]
    exact a.w
  let c : W ⟶ affineTest R (T ⊗[P] T) := MorphismProperty.Over.homMk c₀ hc trivial
  exact ⟨c, proSite_hom_ext h₁, proSite_hom_ext h₂⟩

theorem affineSingleton_amalgamate
    (F : Sheaf (Scheme.ProEt.topology (Spec (CommRingCat.of R))) Ab.{v})
    (hcover : Sieve.generate (Presieve.singleton (affineCoverArrow R P T)) ∈
      Scheme.ProEt.topology (Spec (CommRingCat.of R)) (affineTest R P))
    (x : F.obj.obj (op (affineTest R T)))
    (hx : F.obj.map (doubleProj1 R P T).op x = F.obj.map (doubleProj2 R P T).op x) :
    ∃ y : F.obj.obj (op (affineTest R P)), F.obj.map (affineCoverArrow R P T).op y = x := by
  apply sheaf_singleton_exists F _ hcover x
  intro W a b h
  obtain ⟨c,h₁,h₂⟩ := affineDoubleOverlap_lift R P T a b h
  rw [← h₁, ← h₂, op_comp, op_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx]

end Affine
end
end OddTwin.Prop69ProetaleAffineSingletonGlue
