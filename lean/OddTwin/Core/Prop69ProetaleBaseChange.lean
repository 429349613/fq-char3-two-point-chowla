module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# The actual small pro-étale base-change functor

This is the restriction of ordinary scheme pullback to weakly étale
test objects. It preserves finite limits and covers. These statements
hold for any scheme morphism, not only for weakly étale morphisms.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

namespace OddTwin.Prop69ProetaleBaseChange

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : Scheme.{u}}

/-- Test objects are pulled back as literal schemes. -/
def baseChange (f : X ⟶ Y) : Y.ProEt ⥤ X.ProEt :=
  MorphismProperty.Over.pullback (P := @WeaklyEtale) ⊤ f

/-- Forgetting a base-changed test object gives usual slice base change. -/
def baseChangeForget (f : X ⟶ Y) :
    baseChange f ⋙ Scheme.ProEt.forget X ≅ Scheme.ProEt.forget Y ⋙ Over.pullback f :=
  MorphismProperty.Over.pullbackCompForgetIso (P := @WeaklyEtale) (Q := ⊤) f

instance baseChange_preservesFiniteLimits (f : X ⟶ Y) : PreservesFiniteLimits (baseChange f) := by
  let G := Scheme.ProEt.forget X
  have : PreservesFiniteLimits (baseChange f ⋙ G) :=
    preservesFiniteLimits_of_natIso (baseChangeForget f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (baseChange f) G

instance baseChange_flat (f : X ⟶ Y) : RepresentablyFlat (baseChange f) :=
  flat_of_preservesFiniteLimits _

theorem topology_eq_restricted (X : Scheme.{u}) :
    Scheme.ProEt.topology X =
      (Scheme.ProEt.forget X).restrictedTopology (Scheme.proetaleTopology.over X) :=
  MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology (S := X)
    Scheme.proetalePrecoverage Scheme.proetalePrecoverage_le_precoverage_weaklyEtale

instance baseChangeForget_continuous (f : X ⟶ Y) :
    (baseChange f ⋙ Scheme.ProEt.forget X).IsContinuous
      (Scheme.ProEt.topology Y) (Scheme.proetaleTopology.over X) :=
  Functor.isContinuous_comp' (baseChangeForget f).symm _
    (Scheme.proetaleTopology.over Y) _

theorem baseChange_coverPreserving (f : X ⟶ Y) :
    CoverPreserving (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (baseChange f) := by
  constructor
  intro U S h
  rw [topology_eq_restricted]
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  rw [← Sieve.functorPushforward_comp]
  exact (CoverPreserving.of_isContinuous (baseChange f ⋙ Scheme.ProEt.forget X)
    (Scheme.ProEt.topology Y) (Scheme.proetaleTopology.over X)).cover_preserve h

instance baseChange_continuous (f : X ⟶ Y) :
    (baseChange f).IsContinuous (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) :=
  Functor.isContinuous_iff_coverPreserving.mpr (baseChange_coverPreserving f)

/-- Composition of literal test pullbacks. -/
def baseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    baseChange (f ≫ g) ≅ baseChange g ⋙ baseChange f :=
  MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) f g

@[simp] theorem baseChange_obj_left (f : X ⟶ Y) (U : Y.ProEt) :
    ((baseChange f).obj U).left = pullback U.hom f := rfl

@[simp] theorem baseChange_obj_hom (f : X ⟶ Y) (U : Y.ProEt) :
    ((baseChange f).obj U).hom = pullback.snd U.hom f := rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)] theorem baseChange_map_fst (f : X ⟶ Y) {U V : Y.ProEt}
    (a : U ⟶ V) :
    ((baseChange f).map a).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ a.left := by
  simp only [baseChange, MorphismProperty.Over.pullback_map_left]
  exact pullback.lift_fst _ _ _

end
end OddTwin.Prop69ProetaleBaseChange
