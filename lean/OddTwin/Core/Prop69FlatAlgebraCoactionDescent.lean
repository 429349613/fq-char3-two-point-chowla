module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Etale.Descent

/-!
# Effective flat descent of an explicitly supplied algebra coaction

For an algebra coaction over `R → S`, take the subalgebra fixed by
the coaction and the unit insertion. Flat base change commutes with
that algebra equalizer. Its base change is identified with the
original algebra using the coaction and counit. Faithfully flat
descent then gives finite and étale properties when the coacting
algebra is finite étale over `S`.

This is an algebraic effectivity step for actual coaction data. It
does not construct those data for a pro-étale torsor.
-/

@[expose] public section

open scoped TensorProduct

namespace OddTwin.Prop69FlatAlgebraCoactionDescent

noncomputable section
universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (R : Type u) (S : Type v) (B : Type w)
variable [CommRing R] [CommRing S] [CommRing B]
variable [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- The multiplication counit for extension and restriction of scalars. -/
def scalarCounit : S ⊗[R] B →ₐ[S] B :=
  Algebra.TensorProduct.lift (Algebra.ofId S B) (AlgHom.id R B) (fun _ _ => Commute.all _ _)

@[simp] theorem scalarCounit_tmul (s : S) (b : B) :
    scalarCounit R S B (s ⊗ₜ[R] b) = algebraMap S B s * b := rfl

/-- The unit before extension of scalars, as an actual algebra map. -/
def scalarUnit : B →ₐ[R] S ⊗[R] B := Algebra.TensorProduct.includeRight

omit [Algebra S B] [IsScalarTower R S B] in
@[simp] theorem scalarUnit_apply (b : B) : scalarUnit R S B b = 1 ⊗ₜ[R] b := rfl

theorem scalarCounit_natural {D : Type*} [CommRing D] [Algebra R D] [Algebra S D]
    [IsScalarTower R S D] (h : B →ₐ[S] D) :
    (scalarCounit R S D).comp (Algebra.TensorProduct.map (AlgHom.id S S) (h.restrictScalars R)) =
      h.comp (scalarCounit R S B) := by
  apply AlgHom.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul s b =>
    change algebraMap S D s * h b = h (algebraMap S B s * b)
    rw [map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra S B] [IsScalarTower R S B] in
theorem scalarCounit_comp_doubleUnit :
    (scalarCounit R S (S ⊗[R] B)).comp
      (Algebra.TensorProduct.map (AlgHom.id S S) (scalarUnit R S B)) =
    AlgHom.id S (S ⊗[R] B) := by
  apply AlgHom.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul s b =>
    change (algebraMap S (S ⊗[R] B) s) * (1 ⊗ₜ[R] b) = s ⊗ₜ[R] b
    rw [Algebra.TensorProduct.algebraMap_apply]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {R S B}

/-- The actual fixed subalgebra of an explicit coaction. -/
def fixedAlgebra (ρ : B →ₐ[S] S ⊗[R] B) : Subalgebra R B :=
  AlgHom.equalizer (ρ.restrictScalars R) (scalarUnit R S B)

/-- The corresponding equalizer after scalar extension. -/
def extendedEqualizer (ρ : B →ₐ[S] S ⊗[R] B) : Subalgebra S (S ⊗[R] B) :=
  AlgHom.equalizer
    (Algebra.TensorProduct.map (AlgHom.id S S) (ρ.restrictScalars R))
    (Algebra.TensorProduct.map (AlgHom.id S S) (scalarUnit R S B))

variable (ρ : B →ₐ[S] S ⊗[R] B)

/-- The concrete coaction identities, expressed using actual algebra
maps on the double tensor product. -/
structure CoactionLaws : Prop where
  counit (b : B) : scalarCounit R S B (ρ b) = b
  coassoc (b : B) : (ρ b) ∈ extendedEqualizer ρ

def coactionIntoEqualizer (h : CoactionLaws ρ) : B →ₐ[S] extendedEqualizer ρ :=
  ρ.codRestrict (extendedEqualizer ρ) h.coassoc

def counitFromEqualizer : extendedEqualizer ρ →ₐ[S] B :=
  (scalarCounit R S B).comp (extendedEqualizer ρ).val

theorem counit_comp_coactionIntoEqualizer (h : CoactionLaws ρ) :
    (counitFromEqualizer ρ).comp (coactionIntoEqualizer ρ h) = AlgHom.id S B :=
  AlgHom.ext h.counit

theorem coactionIntoEqualizer_comp_counit (h : CoactionLaws ρ) :
    (coactionIntoEqualizer ρ h).comp (counitFromEqualizer ρ) = AlgHom.id S (extendedEqualizer ρ) := by
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  change ρ (scalarCounit R S B a.val) = a.val
  have h₁ := DFunLike.congr_fun (scalarCounit_natural R S B ρ) a.val
  have h₂ := DFunLike.congr_fun (scalarCounit_comp_doubleUnit R S B) a.val
  have hm : (Algebra.TensorProduct.map (AlgHom.id S S) (ρ.restrictScalars R)) a.val =
      (Algebra.TensorProduct.map (AlgHom.id S S) (scalarUnit R S B)) a.val := a.property
  exact h₁.symm.trans ((congrArg (scalarCounit R S (S ⊗[R] B)) hm).trans h₂)

/-- The algebra equalizer obtained from the coaction is split by the
original algebra, with the given coaction and counit as inverse maps. -/
def equalizerEquivOriginal (h : CoactionLaws ρ) : extendedEqualizer ρ ≃ₐ[S] B :=
  AlgEquiv.ofAlgHom (counitFromEqualizer ρ) (coactionIntoEqualizer ρ h)
    (counit_comp_coactionIntoEqualizer ρ h) (coactionIntoEqualizer_comp_counit ρ h)

variable [Module.Flat R S]

/-- Effective algebra descent for the given coaction: the original
algebra is the base change of its fixed subalgebra. -/
def fixedBaseChangeEquiv (h : CoactionLaws ρ) :
    S ⊗[R] fixedAlgebra ρ ≃ₐ[S] B :=
  (AlgHom.tensorEqualizerEquiv S S (ρ.restrictScalars R) (scalarUnit R S B)).trans
    (equalizerEquivOriginal ρ h)

@[simp] theorem fixedBaseChangeEquiv_tmul (h : CoactionLaws ρ)
    (s : S) (b : fixedAlgebra ρ) :
    fixedBaseChangeEquiv ρ h (s ⊗ₜ[R] b) = algebraMap S B s * b.val := by
  change scalarCounit R S B
    ((AlgHom.tensorEqualizerEquiv S S (ρ.restrictScalars R) (scalarUnit R S B)) (s ⊗ₜ[R] b)).val = _
  rw [AlgHom.tensorEqualizerEquiv_apply, AlgHom.coe_tensorEqualizer,
    Algebra.TensorProduct.map_tmul]
  rfl

omit [Module.Flat R S] in
theorem fixedAlgebra_finite_etale [Module.FaithfullyFlat R S]
    [Module.Finite S B] [Algebra.Etale S B] (h : CoactionLaws ρ) :
    Module.Finite R (fixedAlgebra ρ) ∧ Algebra.Etale R (fixedAlgebra ρ) := by
  let e := fixedBaseChangeEquiv ρ h
  let : Module.Finite S (S ⊗[R] fixedAlgebra ρ) := Module.Finite.equiv e.symm.toLinearEquiv
  let : Algebra.Etale S (S ⊗[R] fixedAlgebra ρ) := Algebra.Etale.of_equiv e.symm
  exact ⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S,
    Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat S⟩

end
end OddTwin.Prop69FlatAlgebraCoactionDescent
