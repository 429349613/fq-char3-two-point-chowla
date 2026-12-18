module

public import OddTwin.Core.Prop69ProperSpaceBoundarySections

/-! Local constant lifts of finite boundary sections on every actual test.
This is not the (generally false) assertion that every boundary section
extends globally. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OddTwin.Prop69PositiveMarkProperBaseChange

namespace OddTwin.Prop69DiscreteBoundaryLocalLifts

noncomputable section

open Set Topology

variable {T Z A : Type*} [TopologicalSpace T] [TopologicalSpace Z] [TopologicalSpace A]
variable [DiscreteTopology A] [Zero A]

theorem closedEmbedding_local_const (j : Z → T) (hj : IsClosedEmbedding j)
    (g : C(Z,A)) (x : T) :
    ∃ W : Set T, IsOpen W ∧ x ∈ W ∧ ∃ c : A, ∀ z, j z ∈ W → g z = c := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨z₀,rfl⟩ := hx
    let V : Set Z := g ⁻¹' {g z₀}
    have hV : IsOpen V := (isOpen_discrete _).preimage g.continuous
    obtain ⟨W,hW,hWV⟩ := hj.isEmbedding.isInducing.isOpen_iff.mp hV
    refine ⟨W,hW,?_,g z₀,?_⟩
    · have hz : z₀ ∈ V := by rfl
      simpa only [← hWV, Set.mem_preimage] using hz
    · intro z hz
      have hz' : z ∈ j ⁻¹' W := hz
      rw [hWV] at hz'
      exact hz'
  · refine ⟨(Set.range j)ᶜ,hj.isClosed_range.isOpen_compl,hx,0,?_⟩
    intro z hz
    exact (hz ⟨z,rfl⟩).elim

universe u

variable {X Zs : Scheme.{u}} (i : Zs ⟶ X) [IsClosedImmersion i]
variable (V : X.ProEt)

theorem proper_test_local_const
    (g : C((pullback V.hom i : Scheme),A)) (x : V.left) :
    ∃ W : Set V.left, IsOpen W ∧ x ∈ W ∧
      ∃ c : A, ∀ z, pullback.fst V.hom i z ∈ W → g z = c :=
  closedEmbedding_local_const _ (pullback.fst V.hom i).isClosedEmbedding g x

end
end OddTwin.Prop69DiscreteBoundaryLocalLifts
