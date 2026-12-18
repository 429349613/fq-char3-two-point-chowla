module

public import OddTwin.Core.Prop69BoundaryFrobeniusAction

/-! Integral scalar compatibility of the actual proper boundary-sign
Frobenius, before and after ordinary cohomology. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69BoundaryDeckKernel OddTwin.Prop69IntegralBoundarySplit
open OddTwin.Prop69BoundaryFrobeniusAction OddTwin.Prop69ProperCohomologySplit

namespace OddTwin.Prop69BoundaryScalarFrobenius

noncomputable section
universe u

section Generic

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)
variable (s d : Y ⟶ Y) (t e : Z ⟶ Z)
variable (hs : s ≫ f = f) (hd : d ≫ f = f)
variable (ht : t ≫ i = i ≫ s) (he : e ≫ i = i ≫ d)
variable (hc : s ≫ d = d ≫ s)
variable (ℓ : ℕ) [Fact ℓ.Prime] (c : ℤ_[ℓ])

def scalarOnSign : boundarySignSheaf f i d e hd he ℓ ⟶ boundarySignSheaf f i d e hd he ℓ :=
  kernel.lift _ (kernel.ι _ ≫ scalarOnBoundary ℓ f i c) (by
    let σ := scalarOnBoundary ℓ f i c
    let δ := boundaryKernelDeck f i d e hd he ℓ
    let k := kernel.ι (δ + 𝟙 (boundaryKernel f i ℓ))
    change (k ≫ σ) ≫ (δ + 𝟙 _) = 0
    have hh : σ ≫ (δ + 𝟙 _) = (δ + 𝟙 _) ≫ σ := by
      simp only [Preadditive.comp_add,Preadditive.add_comp,Category.comp_id,Category.id_comp]
      rw [scalar_boundary_deck ℓ f i d e hd he c]
    calc
      _ = k ≫ σ ≫ (δ + 𝟙 _) := Category.assoc _ _ _
      _ = k ≫ (δ + 𝟙 _) ≫ σ := congrArg (fun a => k ≫ a) hh
      _ = (k ≫ (δ + 𝟙 _)) ≫ σ := (Category.assoc _ _ _).symm
      _ = 0 := by rw [show k ≫ (δ + 𝟙 _) = 0 from kernel.condition _,zero_comp])

theorem scalarOnSign_ι :
    scalarOnSign f i d e hd he ℓ c ≫ kernel.ι _ = kernel.ι _ ≫ scalarOnBoundary ℓ f i c :=
  kernel.lift_ι _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem scalar_signEndo_commutes :
    scalarOnSign f i d e hd he ℓ c ≫ signEndo f i s d t e hs hd ht he hc ℓ =
      signEndo f i s d t e hs hd ht he hc ℓ ≫ scalarOnSign f i d e hd he ℓ c := by
  apply (cancel_mono (kernel.ι (boundaryKernelDeck f i d e hd he ℓ + 𝟙 _))).mp
  simp only [Category.assoc,scalarOnSign_ι,signEndo_ι]
  rw [← Category.assoc,scalarOnSign_ι,← Category.assoc,signEndo_ι,
    Category.assoc,Category.assoc,scalar_boundary_deck ℓ f i s t hs ht c]

end Generic

section Literal

open OddTwin.Prop69PositiveMarkCompactification OddTwin.Prop69PositiveMarkCompactFrobenius

variable (K : Type u) [Field K] [Fintype K] (p n : ℕ) [ExpChar K p]
variable (hq : p^n = Fintype.card K) (ℓ : ℕ) [Fact ℓ.Prime]

def literalCohomologyScalar (j : ℕ) (c : ℤ_[ℓ]) :=
  (modelCohomology (Spec (CommRingCat.of K)) j).map
    (scalarOnSign (compactToBase K) (compactBoundaryImmersion K) (compactDeck K)
      (compactBoundaryDeck K) (compactDeck_over_base K) (compactBoundaryDeck_commutes K) ℓ c)

set_option backward.isDefEq.respectTransparency false in
/-- The arithmetic Frobenius endomorphism commutes with every
integral scalar on the checked ordinary cohomology groups. -/
theorem literalCohomologyScalar_frobenius (j : ℕ) (c : ℤ_[ℓ]) :
    literalCohomologyScalar K ℓ j c ≫ literalProperCohomologyFrobenius K p n hq ℓ j =
      literalProperCohomologyFrobenius K p n hq ℓ j ≫ literalCohomologyScalar K ℓ j c := by
  unfold literalCohomologyScalar literalProperCohomologyFrobenius literalFrobeniusOnSign
  let F := modelCohomology (Spec (CommRingCat.of K)) j
  rw [← F.map_comp,← F.map_comp,scalar_signEndo_commutes]

end Literal
end
end OddTwin.Prop69BoundaryScalarFrobenius
