module

public import OddTwin.Core.Prop69ProetaleAffineSingletonGlue

/-! Literal affine tests over a fixed affine weakly étale chart of an
arbitrary scheme, including tensor-product overlap and arrow laws. -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open OddTwin.Prop69ActualAffineLiftDescent OddTwin.Prop69ProetaleAffineSingletonGlue
open scoped TensorProduct

namespace OddTwin.Prop69ProetaleAffineChart

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {X : Scheme.{u}} {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U]
variable (b : Spec (CommRingCat.of R) ⟶ X) [WeaklyEtale b]

def chartTest (S : Type u) [CommRing S] [Algebra R S] [WeaklyEtale (affineBase R S)] : X.ProEt :=
  Scheme.ProEt.mk (affineBase R S ≫ b)

variable [WeaklyEtale (affineBase R S)] [WeaklyEtale (affineBase R T)]

def chartArrow (f : S →ₐ[R] T) : chartTest b T ⟶ chartTest b S :=
  MorphismProperty.Over.homMk (affineArrow R f).left (by
    have hw : (affineArrow R f).left ≫ affineBase R S = affineBase R T := (affineArrow R f).w
    change (affineArrow R f).left ≫ (affineBase R S ≫ b) = affineBase R T ≫ b
    rw [← Category.assoc, hw]) trivial

theorem chartArrow_comp [WeaklyEtale (affineBase R U)] (f : S →ₐ[R] T) (g : T →ₐ[R] U) :
    chartArrow b g ≫ chartArrow b f = chartArrow b (g.comp f) :=
  proSite_hom_ext (congrArg (fun a => a.left) (affineArrow_comp R f g))

variable (P : Type u) [CommRing P] [Algebra R P] [Algebra P T] [IsScalarTower R P T]
variable [WeaklyEtale (affineBase R P)] [WeaklyEtale (affineBase R (T ⊗[P] T))]

def chartCoverArrow : chartTest b T ⟶ chartTest b P :=
  chartArrow b ((Algebra.ofId P T).restrictScalars R)

def chartDouble1 : chartTest b (T ⊗[P] T) ⟶ chartTest b T :=
  chartArrow b ((Algebra.TensorProduct.includeLeft : T →ₐ[P] T ⊗[P] T).restrictScalars R)

def chartDouble2 : chartTest b (T ⊗[P] T) ⟶ chartTest b T :=
  chartArrow b ((Algebra.TensorProduct.includeRight : T →ₐ[P] T ⊗[P] T).restrictScalars R)

theorem chartDoubleOverlap_lift {W : X.ProEt} (a c : W ⟶ chartTest b T)
    (h : a ≫ chartCoverArrow b P = c ≫ chartCoverArrow b P) :
    ∃ d : W ⟶ chartTest b (T ⊗[P] T), d ≫ chartDouble1 b P = a ∧ d ≫ chartDouble2 b P = c := by
  have h₀ : a.left ≫ affineBase P T = c.left ≫ affineBase P T :=
    congrArg (fun e => e.left) h
  let d₀ := pullback.lift a.left c.left h₀ ≫ (pullbackSpecIso P T T).hom
  have h₁ : d₀ ≫ (chartDouble1 b P).left = a.left := by
    change (pullback.lift a.left c.left h₀ ≫ (pullbackSpecIso P T T).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[P] T))) = a.left
    rw [Category.assoc, pullbackSpecIso_hom_fst']
    exact pullback.lift_fst a.left c.left h₀
  have h₂ : d₀ ≫ (chartDouble2 b P).left = c.left := by
    change (pullback.lift a.left c.left h₀ ≫ (pullbackSpecIso P T T).hom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : T →ₐ[P] T ⊗[P] T).toRingHom) = c.left
    have h' := pullbackSpecIso_hom_snd P T T
    change (pullbackSpecIso P T T).hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : T →ₐ[P] T ⊗[P] T).toRingHom) =
      pullback.snd (affineBase P T) (affineBase P T) at h'
    rw [Category.assoc, h']
    exact pullback.lift_snd a.left c.left h₀
  have hd : d₀ ≫ (affineBase R (T ⊗[P] T) ≫ b) = W.hom := by
    calc
      d₀ ≫ (affineBase R (T ⊗[P] T) ≫ b)
          = d₀ ≫ ((affineBase T (T ⊗[P] T) ≫ affineBase R T) ≫ b) := by
            rw [affineBase_comp R T (T ⊗[P] T)]
      _ = (d₀ ≫ (chartDouble1 b P).left) ≫ (affineBase R T ≫ b) := by
            simp only [Category.assoc]
            rfl
      _ = a.left ≫ (affineBase R T ≫ b) := by rw [h₁]
      _ = W.hom := a.w
  let d : W ⟶ chartTest b (T ⊗[P] T) := MorphismProperty.Over.homMk d₀ hd trivial
  exact ⟨d,proSite_hom_ext h₁,proSite_hom_ext h₂⟩

open Opposite

theorem chartSingleton_amalgamate
    (F : Sheaf (Scheme.ProEt.topology X) Ab.{u+1})
    (hcover : Sieve.generate (Presieve.singleton (chartCoverArrow b P : chartTest b T ⟶ _)) ∈
      Scheme.ProEt.topology X (chartTest b P))
    (x : F.obj.obj (op (chartTest b T)))
    (hx : F.obj.map (chartDouble1 b P).op x = F.obj.map (chartDouble2 b P).op x) :
    ∃ y : F.obj.obj (op (chartTest b P)), F.obj.map (chartCoverArrow b P).op y = x := by
  apply sheaf_singleton_exists F _ hcover x
  intro W a c h
  obtain ⟨d,h₁,h₂⟩ := chartDoubleOverlap_lift b P a c h
  rw [← h₁, ← h₂, op_comp, op_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx]

end
end OddTwin.Prop69ProetaleAffineChart
