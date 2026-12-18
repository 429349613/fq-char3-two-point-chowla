module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousOn

/-! Local zero extension on actual topological spaces, a pointwise ingredient
of the finite-coefficient boundary comparison. -/

@[expose] public section

open Set

namespace OddTwin.Prop69TopologicalZeroExtension

noncomputable section

variable {T A : Type*} [TopologicalSpace T] [TopologicalSpace A] [Zero A]
variable {U : Set T}

def zeroExtension (f : C(U, A)) (x : T) : A := by
  classical
  exact if hx : x ∈ U then f ⟨x,hx⟩ else 0

@[simp] theorem zeroExtension_inside (f : C(U, A)) {x : T} (hx : x ∈ U) :
    zeroExtension f x = f ⟨x,hx⟩ := by
  classical
  simp [zeroExtension,hx]

@[simp] theorem zeroExtension_outside (f : C(U, A)) {x : T} (hx : x ∉ U) :
    zeroExtension f x = 0 := by
  classical
  simp [zeroExtension,hx]

theorem zeroExtension_continuousOn_open (f : C(U, A)) :
    ContinuousOn (zeroExtension f) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : U.domRestrict (zeroExtension f) = f := by
    funext x
    exact zeroExtension_inside f x.2
  rw [he]
  exact f.continuous

def nearComplement (f : C(U, A)) : Prop :=
  ∃ W : Set T, IsOpen W ∧ Uᶜ ⊆ W ∧ ∀ x : U, x.1 ∈ W → f x = 0

theorem continuous_zeroExtension (hU : IsOpen U) (f : C(U, A))
    (hf : nearComplement f) : Continuous (zeroExtension f) := by
  obtain ⟨W,hW,hsub,hvan⟩ := hf
  have hzero : ∀ x ∈ W, zeroExtension f x = 0 := by
    intro x hx
    by_cases hu : x ∈ U
    · rw [zeroExtension_inside f hu]
      exact hvan ⟨x,hu⟩ hx
    · exact zeroExtension_outside f hu
  have hW' : ContinuousOn (zeroExtension f) W := continuous_const.continuousOn.congr hzero
  have hcov : U ∪ W = Set.univ := by
    ext x
    by_cases hu : x ∈ U
    · simp [hu]
    · have hw : x ∈ W := hsub hu
      simp [hw]
  exact continuousOn_univ.mp (hcov ▸ (zeroExtension_continuousOn_open f).union_of_isOpen hW' hU hW)

theorem nearComplement_of_continuous_zeroExtension [DiscreteTopology A]
    (f : C(U,A)) (hf : Continuous (zeroExtension f)) : nearComplement f := by
  refine ⟨(zeroExtension f) ⁻¹' {0}, (isOpen_discrete _).preimage hf, ?_, ?_⟩
  · intro x hx
    exact zeroExtension_outside f hx
  · intro x hx
    change zeroExtension f x.1 = 0 at hx
    rwa [zeroExtension_inside f x.2] at hx

/-- On a genuine open set with discrete coefficients, continuity of zero
extension is equivalent to vanishing on a neighborhood of its complement. -/
theorem continuous_zeroExtension_iff [DiscreteTopology A] (hU : IsOpen U) (f : C(U,A)) :
    Continuous (zeroExtension f) ↔ nearComplement f :=
  ⟨nearComplement_of_continuous_zeroExtension f, continuous_zeroExtension hU f⟩

def restrictOpen (g : C(T,A)) : C(U,A) :=
  ⟨g ∘ Subtype.val, g.continuous.comp continuous_subtype_val⟩

theorem zeroExtension_restrict (g : C(T,A)) (hg : ∀ x ∉ U, g x = 0) :
    zeroExtension (restrictOpen (U := U) g) = g := by
  funext x
  by_cases hx : x ∈ U
  · exact zeroExtension_inside _ hx
  · exact (zeroExtension_outside _ hx).trans (hg x hx).symm

end
end OddTwin.Prop69TopologicalZeroExtension
