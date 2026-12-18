module

public import OddTwin.Core.Prop69FiniteTorsorTranslationAlgebra
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The split finite torsor on affine tests

A continuous finite-valued section on the spectrum of a test algebra
is exactly an algebra homomorphism from the literal finite product.
This pins down the split local representative and the image of each
coordinate idempotent. No descent of the entire torsor is asserted.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry PrimeSpectrum TopologicalSpace
open OddTwin.Prop69FiniteTorsorTranslationAlgebra
open scoped BigOperators

namespace OddTwin.Prop69AffineFiniteTorsorSplitModel

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {S B A : Type u} [CommRing S] [CommRing B] [Algebra S B]
  [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- The clopen partition determines an actual algebra morphism out of
the split finite product. -/
def algebraMapOfSection (g : C(PrimeSpectrum B,A)) : (A → S) →ₐ[S] B :=
  (Pi.evalAlgHom S (fun _ : A => B) 0).comp
    (((translationAlg g).restrictScalars S).comp
      (AlgHom.pi fun a => (Algebra.ofId S B).comp (Pi.evalAlgHom S (fun _ : A => S) a)))

@[simp] theorem algebraMapOfSection_apply (g : C(PrimeSpectrum B,A)) (x : A → S) :
    algebraMapOfSection g x = ∑ a, fiberIdempotent g a * algebraMap S B (x a) := by
  change (∑ a, fiberIdempotent g a * algebraMap S B (x (0+a))) = _
  simp only [zero_add]

/-- The component label on the spectrum of the literal finite product. -/
def componentLabel : C(PrimeSpectrum (A → S),A) :=
  ⟨fun p => ((PrimeSpectrum.sigmaToPiHomeo (fun _ : A => S)).symm p).1,
    (continuous_sigma_iff.mpr (fun _ => continuous_const)).comp
      (PrimeSpectrum.sigmaToPiHomeo (fun _ : A => S)).symm.continuous⟩

omit [DiscreteTopology A] [AddCommGroup A] in
theorem componentLabel_eq_iff (p : PrimeSpectrum (A → S)) (a : A) :
    componentLabel (S := S) p = a ↔ p ∈ basicOpen (Pi.single (M := fun _ : A => S) a 1) := by
  let e := PrimeSpectrum.sigmaToPiHomeo (fun _ : A => S)
  obtain ⟨⟨j, q⟩, rfl⟩ := e.surjective p
  have hl : componentLabel (S := S) (e ⟨j,q⟩) = j :=
    congrArg Sigma.fst (e.symm_apply_apply ⟨j,q⟩)
  rw [hl]
  change j = a ↔ Pi.single (M := fun _ : A => S) a 1 j ∉ q.asIdeal
  by_cases h : j = a
  · subst j
    simp only [Pi.single_eq_same, true_iff]
    exact q.asIdeal.one_notMem
  · simp [h]

/-- The section is read off from the map on the affine spectrum. -/
def sectionOfAlgebraMap (g : (A → S) →ₐ[S] B) : C(PrimeSpectrum B,A) :=
  componentLabel.comp ⟨PrimeSpectrum.comap g.toRingHom, PrimeSpectrum.continuous_comap _⟩

omit [AddCommGroup A] in
theorem fiberIdempotent_sectionOfAlgebraMap (g : (A → S) →ₐ[S] B) (a : A) :
    fiberIdempotent (sectionOfAlgebraMap g) a = g (Pi.single a 1) := by
  have hd : IsIdempotentElem (Pi.single (M := fun _ : A => S) a 1) := by
    change Pi.single _ _ * Pi.single _ _ = _
    funext j
    by_cases h : j = a <;> simp [h]
  apply basicOpen_injOn_isIdempotentElem (fiberIdempotent_idem _ _) (hd.map g)
  ext p
  change p ∈ basicOpen (fiberIdempotent (sectionOfAlgebraMap g) a) ↔
    Pi.single (M := fun _ : A => S) a 1 ∉ (PrimeSpectrum.comap g.toRingHom p).asIdeal
  rw [mem_fiberIdempotent_basicOpen]
  exact componentLabel_eq_iff (PrimeSpectrum.comap g.toRingHom p) a

@[simp] theorem algebraMapOfSection_single (g : C(PrimeSpectrum B,A)) (a : A) :
    algebraMapOfSection (S := S) g (Pi.single (M := fun _ : A => S) a (1:S)) = fiberIdempotent g a := by
  rw [algebraMapOfSection_apply]
  calc
    _ = fiberIdempotent g a * algebraMap S B (Pi.single (M := fun _ : A => S) a 1 a) := by
      apply Finset.sum_eq_single a
      · intro j _ hj
        simp [hj]
      · simp
    _ = _ := by simp

/-- The actual affine split-model equivalence, with opposite direction
on algebras. -/
def affineSplitSectionEquiv : C(PrimeSpectrum B,A) ≃ ((A → S) →ₐ[S] B) where
  toFun := algebraMapOfSection
  invFun := sectionOfAlgebraMap
  left_inv g := by
    ext p
    have hh : p ∈ basicOpen (fiberIdempotent g (g p)) :=
      (mem_fiberIdempotent_basicOpen g _ p).2 rfl
    have he : fiberIdempotent (sectionOfAlgebraMap (algebraMapOfSection (S := S) g)) (g p) =
        fiberIdempotent g (g p) := by rw [fiberIdempotent_sectionOfAlgebraMap, algebraMapOfSection_single]
    exact (mem_fiberIdempotent_basicOpen (sectionOfAlgebraMap (algebraMapOfSection (S := S) g)) _ p).1 (he ▸ hh)
  right_inv f := by
    apply AlgHom.ext
    intro x
    have hx : (∑ a, algebraMap S (A → S) (x a) * Pi.single a 1) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hx]
    conv_rhs => rw [← hx]
    simp only [map_sum, map_mul, AlgHom.commutes, algebraMapOfSection_single,
      fiberIdempotent_sectionOfAlgebraMap]

/-- The structural morphism of the actual affine split finite cover. -/
def splitProjection : Spec (CommRingCat.of (A → S)) ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (A → S)))

def splitSchemeMap (f : (A → S) →ₐ[S] B) :
    { g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (A → S)) //
      g ≫ splitProjection (S := S) (A := A) = Spec.map (CommRingCat.ofHom (algebraMap S B)) } :=
  ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    rw [splitProjection, ← Spec.map_comp]
    congr 1
    ext s
    exact f.commutes s⟩

omit [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup A] [Fintype A] [DecidableEq A] in
theorem splitSchemeMap_bijective : Function.Bijective (splitSchemeMap (S := S) (B := B) (A := A)) := by
  constructor
  · intro x y h
    have hh : Spec.map (CommRingCat.ofHom x.toRingHom) =
        Spec.map (CommRingCat.ofHom y.toRingHom) := congrArg Subtype.val h
    have hm := Spec.map_injective hh
    apply AlgHom.ext
    intro a
    exact congrArg (fun k : CommRingCat.of (A → S) ⟶ CommRingCat.of B => k.hom a) hm
  · intro g
    obtain ⟨m, hm⟩ := Spec.map_surjective g.val
    have hc : Spec.map (CommRingCat.ofHom (algebraMap S (A → S)) ≫ m) =
        Spec.map (CommRingCat.ofHom (algebraMap S B)) := by
      rw [Spec.map_comp, hm]
      exact g.property
    have hh := Spec.map_injective hc
    let f : (A → S) →ₐ[S] B :=
      { toRingHom := m.hom
        commutes' := fun s => congrArg (fun k : CommRingCat.of S ⟶ CommRingCat.of B => k.hom s) hh }
    exact ⟨f, Subtype.ext hm⟩

/-- On each affine test, the split torsor is represented by
`Spec (A → S)` with the coordinate projection to `Spec S`. -/
def affineSplitSchemeEquiv :
    C(PrimeSpectrum B,A) ≃
      { g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (A → S)) //
        g ≫ splitProjection (S := S) (A := A) = Spec.map (CommRingCat.ofHom (algebraMap S B)) } :=
  (affineSplitSectionEquiv (S := S)).trans (Equiv.ofBijective _ splitSchemeMap_bijective)

end
end OddTwin.Prop69AffineFiniteTorsorSplitModel
