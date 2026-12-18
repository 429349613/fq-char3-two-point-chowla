module
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! A single section belongs to the image of a pointwise injective map
of sheaves precisely when its sieve of local lifts covers. -/
@[expose] public section
open CategoryTheory Opposite
namespace OddTwin.SheafSectionImageSieve
universe u v w
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {F G : Sheaf J (Type w)} (f : F ⟶ G)

theorem lift_iff_cover (hf : ∀ V, Function.Injective (f.hom.app V))
    {U : Cᵒᵖ} (s : G.obj.obj U) :
    (∃ x : F.obj.obj U, f.hom.app U x = s) ↔ Presheaf.imageSieve f.hom s ∈ J U.unop := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [Presheaf.imageSieve_app]
    exact J.top_mem _
  · intro hs
    have H := (isSheaf_iff_isSheaf_of_type J F.obj).1 F.property _ hs
    let t : Presieve.FamilyOfElements F.obj (Presheaf.imageSieve f.hom s).arrows :=
      fun _ g hg => Presheaf.localPreimage f.hom s g hg
    have ht : t.Compatible := by
      intro Y₁ Y₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ e
      apply hf
      have eq₁ := NatTrans.naturality_apply f.hom g₁.op (t f₁ hf₁)
      have eq₂ := NatTrans.naturality_apply f.hom g₂.op (t f₂ hf₂)
      have eq₃ := congr(G.obj.map g₁.op $(Presheaf.app_localPreimage f.hom s _ hf₁))
      have eq₄ := congr(G.obj.map g₂.op $(Presheaf.app_localPreimage f.hom s _ hf₂))
      refine eq₁.trans (eq₃.trans (Eq.trans ?_ (eq₄.symm.trans eq₂.symm)))
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      simp only [← op_comp, e]
    refine ⟨H.amalgamate t ht, ?_⟩
    apply (((isSheaf_iff_isSheaf_of_type J G.obj).1 G.property).isSeparated _ hs).ext
    intro Y g hg
    rw [← NatTrans.naturality_apply, H.valid_glue ht]
    exact Presheaf.app_localPreimage f.hom s g hg

end OddTwin.SheafSectionImageSieve
