module

public import OddTwin.Core.Prop69BoundaryDeckKernel
public import OddTwin.Core.Prop69DeckEigensheaf

/-! Functorial sign of the inclusion into ordinary cohomology of the
boundary model. This is not an assertion that the induced inclusion
is mono on cohomology, nor the compact-support trace theorem. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OddTwin.Prop69DerivedBoundarySigns

noncomputable section
universe u

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
variable [HasKernels C] (F : C ⥤ D) [F.Additive] {S : C} (s : S ⟶ S)

theorem map_antiInclusion_eigen :
    F.map (kernel.ι (s + 𝟙 S)) ≫ F.map s = - F.map (kernel.ι (s + 𝟙 S)) := by
  rw [← F.map_comp,OddTwin.Prop69DeckEigensheaf.antiInvariant_ι_comp,F.map_neg]

open OddTwin.Prop69BoundaryDeckKernel in
/-- All cohomological degrees of the actual boundary-vanishing
coefficients preserve the sign relation. -/
theorem boundaryCohomology_anti
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y) (s : Y ⟶ Y) (t : Z ⟶ Z)
    (hs : s ≫ f = f) (hi : t ≫ i = i ≫ s) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    let J := Scheme.ProEt.topology X
    let F₀ : Sheaf J Ab.{u} ⥤ Sheaf J Ab.{u+1} :=
      sheafCompose J AddCommGrpCat.uliftFunctor.{u+1,u}
    let F₁ : Sheaf J Ab.{u+1} ⥤ Ab.{u+1} := Sheaf.functorH.{u+1,u+1,u,u+1} J n
    let σ := boundaryKernelDeck f i s t hs hi ℓ
    (F₀ ⋙ F₁).map (kernel.ι (σ + 𝟙 _)) ≫ (F₀ ⋙ F₁).map σ =
      -(F₀ ⋙ F₁).map (kernel.ι (σ + 𝟙 _)) := by
  intro J F₀ F₁ σ
  let : F₀.Additive := { 
    map_add := by
      intro A B g₁ g₂
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      exact AddCommGrpCat.uliftFunctor.{u+1,u}.map_add (f := g₁.hom.app U) (g := g₂.hom.app U) }
  let : F₁.Additive := by dsimp only [F₁]; infer_instance
  exact map_antiInclusion_eigen (F₀ ⋙ F₁) σ

end
end OddTwin.Prop69DerivedBoundarySigns
