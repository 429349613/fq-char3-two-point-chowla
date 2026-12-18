module

public import OddTwin.Core.Prop69ProetaleBaseChange
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-!
# Exact inverse image and pullback on pro-étale cohomology

The inverse image sheaf functor is the left adjoint to restriction
along ordinary test base change. At any target test object its
presheaf Kan extension is a filtered colimit. This direct argument
also covers the large small pro-étale site (objects in Type (u+1)
and homs in Type u). Cohomology is mapped by the induced exact
functor on Ext, not by computing cohomology of a scalar scheme
with an underived direct image.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

namespace OddTwin.Prop69ProetaleBaseChange

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency.types false

section LargeKan

variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
variable (G : C ⥤ D)

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise left Kan extension, with the larger object universe made explicit. -/
def largeAbLanEvaluationIso (V : D) :
    G.lan ⋙ (evaluation D Ab.{u+1}).obj V ≅
      (Functor.whiskeringLeft _ _ Ab.{u+1}).obj (CostructuredArrow.proj G V) ⋙ colim :=
  NatIso.ofComponents (fun P =>
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G P V)
      (colimit.isColimit _)) (fun {P Q} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G P V).hom_ext
      intro T
      have h₁ := fun (R : C ⥤ Ab.{u+1}) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G R V) (colimit.isColimit _) T
      have h₂ := congr_app (G.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
      rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
        ι_colimMap, Functor.whiskerLeft_app]
      rfl)

variable [RepresentablyFlat G]

/-- Filtered Kan extension preserves finite limits of abelian presheaves
even when the object universe is strictly above the hom universe. -/
theorem largeAbLan_preservesFiniteLimits :
    PreservesFiniteLimits (G.op.lan : (Cᵒᵖ ⥤ Ab.{u+1}) ⥤ Dᵒᵖ ⥤ Ab.{u+1}) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
  intro V
  have : IsFiltered (CostructuredArrow G.op V) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence G (unop V))
  have : PreservesFilteredColimitsOfSize.{u,u+1} (forget Ab.{u+1}) :=
    preservesFilteredColimitsOfSize_shrink.{u+1,u+1,u,u+1} (forget Ab.{u+1})
  exact preservesLimitsOfShape_of_natIso (largeAbLanEvaluationIso G.op V).symm

end LargeKan

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Ordinary direct image is only used to express the coefficient morphism
and the adjunction. It is not substituted for derived direct image. -/
def directImage :
    Sheaf (Scheme.ProEt.topology X) Ab.{u+1} ⥤ Sheaf (Scheme.ProEt.topology Y) Ab.{u+1} :=
  (baseChange f).sheafPushforwardContinuous Ab.{u+1} _ _

/-- The literal inverse image on abelian sheaves on the small pro-étale site. -/
def inverseImage :
    Sheaf (Scheme.ProEt.topology Y) Ab.{u+1} ⥤ Sheaf (Scheme.ProEt.topology X) Ab.{u+1} :=
  (baseChange f).sheafPullback Ab.{u+1} _ _

def inverseImageAdj : inverseImage f ⊣ directImage f :=
  (baseChange f).sheafAdjunctionContinuous Ab.{u+1} _ _

instance inverseImage_preservesFiniteLimits : PreservesFiniteLimits (inverseImage f) := by
  let F := baseChange f
  have : PreservesFiniteLimits (F.op.lan : (_ ⥤ Ab.{u+1}) ⥤ _ ⥤ Ab.{u+1}) :=
    largeAbLan_preservesFiniteLimits F
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits F Ab.{u+1} _ _

instance inverseImage_preservesFiniteColimits : PreservesFiniteColimits (inverseImage f) := by
  have : (inverseImage f).IsLeftAdjoint := (inverseImageAdj f).isLeftAdjoint
  infer_instance

instance inverseImage_additive : (inverseImage f).Additive :=
  (inverseImage f).additive_of_preserves_binary_products

/-- Inverse image preserves the constant abelian sheaf, via the
adjunctions to evaluation at literal terminal objects. -/
def inverseImageConstant :
    constantSheaf (Scheme.ProEt.topology Y) Ab.{u+1} ⋙ inverseImage f ≅
      constantSheaf (Scheme.ProEt.topology X) Ab.{u+1} :=
  ((constantSheafAdj (Scheme.ProEt.topology Y) Ab.{u+1} terminalIsTerminal).comp
    (inverseImageAdj f)).leftAdjointUniq
    (constantSheafAdj (Scheme.ProEt.topology X) Ab.{u+1}
      (isLimitOfHasTerminalOfPreservesLimit (baseChange f)))

variable {F : Sheaf (Scheme.ProEt.topology Y) Ab.{u+1}}
variable {F' : Sheaf (Scheme.ProEt.topology X) Ab.{u+1}}

/-- Given the genuine inverse-image map of coefficients, the induced
map on pro-étale cohomology in any degree. -/
def cohomologyPullbackFromInverse (α : (inverseImage f).obj F ⟶ F') (n : ℕ) :
    F.H n →+ F'.H n :=
  ((Ext.mk₀ α).postcomp _ (add_zero n)).comp
    (((Ext.mk₀ ((inverseImageConstant f).inv.app (AddCommGrpCat.of (ULift ℤ)))).precomp _
      (zero_add n)).comp ((inverseImage f).mapExtAddHom _ _ n))

/-- The same map with a coefficient morphism expressed on the sites
via direct-image comparison. The inverse image is then used before
passing to Ext. -/
def cohomologyPullback (α : F ⟶ (directImage f).obj F') (n : ℕ) :
    F.H n →+ F'.H n :=
  cohomologyPullbackFromInverse f ((inverseImageAdj f).homEquiv _ _ |>.symm α) n

end
end OddTwin.Prop69ProetaleBaseChange
