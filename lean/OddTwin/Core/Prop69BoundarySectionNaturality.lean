module

public import OddTwin.Core.Prop69ActualBoundarySectionIso
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Naturality of actual finite zero-extension sections under change of
pro-étale test. These are pointwise topological section models. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69BoundaryDeckKernel OddTwin.Prop69TopologicalZeroExtension
open OddTwin.Prop69ActualBoundaryZeroExtension

namespace OddTwin.Prop69BoundarySectionNaturality

noncomputable section
universe u

section Topology

variable {S T A : Type*} [TopologicalSpace S] [TopologicalSpace T]
variable [TopologicalSpace A] [Zero A] {U : Set T}

theorem zeroExtension_preimage (b : C(S,T)) (g : C(U,A)) :
    zeroExtension (g.comp (b.restrictPreimage U)) = (zeroExtension g) ∘ b := by
  funext x
  by_cases hx : b x ∈ U
  · rw [zeroExtension_inside _ (show x ∈ b ⁻¹' U from hx)]
    exact (zeroExtension_inside g hx).symm
  · rw [zeroExtension_outside _ (show x ∉ b ⁻¹' U from hx)]
    exact (zeroExtension_outside g hx).symm

theorem nearComplement_preimage (b : C(S,T)) (g : C(U,A)) (hg : nearComplement g) :
    nearComplement (g.comp (b.restrictPreimage U)) := by
  obtain ⟨W,hW,hsub,hvan⟩ := hg
  refine ⟨b ⁻¹' W, hW.preimage b.continuous, ?_, ?_⟩
  · intro x hx
    exact hsub hx
  · intro x hx
    exact hvan (b.restrictPreimage U x) hx

end Topology

variable {X Y Z U V : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)
variable (a : U ⟶ X) (a' : V ⟶ X) (b : V ⟶ U) (hb : b ≫ a = a')

theorem boundaryPullback_range :
    Set.range (boundaryPullback f i a) =
      (pullback.snd a f) ⁻¹' Set.range i := by
  let m := pullback.map a (i ≫ f) a f (𝟙 U) i (𝟙 X) (by simp) (by simp)
  have hm : boundaryPullback f i a = m := by
    apply pullback.hom_ext <;> simp [boundaryPullback,m]
  rw [hm]
  simp [m,Scheme.Pullback.range_map]

def changeTest : pullback a' f ⟶ pullback a f :=
  pullback.map a' f a f b (𝟙 Y) (𝟙 X) (by simp [hb]) (by simp)

@[reassoc (attr := simp)]
theorem changeTest_snd :
    changeTest f a a' b hb ≫ pullback.snd a f = pullback.snd a' f := by
  simp [changeTest]

theorem testInterior_preimage :
    (changeTest f a a' b hb) ⁻¹' testInterior f i a = testInterior f i a' := by
  rw [testInterior,testInterior,Set.preimage_compl,
    boundaryPullback_range, boundaryPullback_range, Set.preimage_preimage]
  change ((changeTest f a a' b hb ≫ pullback.snd a f) ⁻¹' Set.range i)ᶜ = _
  rw [changeTest_snd]

end
end OddTwin.Prop69BoundarySectionNaturality
