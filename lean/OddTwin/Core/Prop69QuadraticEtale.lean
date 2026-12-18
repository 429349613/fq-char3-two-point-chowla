module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Tactic.Ring

/-! The degree-two standard étale algebra on the open where the Kummer
discriminant is invertible. The equation and generator are kept literal. -/

@[expose] public section

open Polynomial
open scoped TensorProduct

namespace OddTwin.Prop69QuadraticEtale

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The literal Kummer polynomial. -/
def equation (d : R) : R[X] := X ^ 2 - C d

theorem equation_monic (d : R) : (equation d).Monic :=
  monic_X_pow_sub_C d (by decide : (2 : ℕ) ≠ 0)

theorem equation_natDegree [Nontrivial R] (d : R) : (equation d).natDegree = 2 := by
  exact natDegree_X_pow_sub_C d

theorem equation_aeval (d : R) (x : S) :
    aeval x (equation d) = x ^ 2 - algebraMap R S d := by
  simp [equation]

theorem equation_derivative (d : R) :
    derivative (equation d) = C (2 : R) * X := by
  simp [equation]
  rw [show (2 : R) = 1 + 1 by ring, map_add, map_one]

/-- The ordinary monic quadratic quotient; there is no added generator
besides the square root over the discriminant-invertible base. -/
abbrev KummerAlgebra (d : R) := AdjoinRoot (equation d)

abbrev root (d : R) : KummerAlgebra d := AdjoinRoot.root (equation d)

theorem root_sq (d : R) : root d ^ 2 = algebraMap R (KummerAlgebra d) d := by
  apply sub_eq_zero.mp
  rw [← equation_aeval, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

theorem root_isUnit (d : R) (hd : IsUnit d) : IsUnit (root d) := by
  apply isUnit_of_dvd_unit (show root d ∣ algebraMap R (KummerAlgebra d) d from
    ⟨root d, (root_sq d).symm.trans (pow_two _ )⟩) (hd.map (algebraMap _ _))

/-- An explicit Bézout witness for the derivative of the Kummer polynomial.
The standard étale presentation does not require any further localization. -/
noncomputable def standardPair (d : R) (h₂ : IsUnit (2 : R)) (hd : IsUnit d) :
    StandardEtalePair R where
  f := equation d
  monic_f := equation_monic d
  g := 1
  cond := by
    let i₂ : R := ↑(h₂.unit⁻¹)
    let id : R := ↑(hd.unit⁻¹)
    have h₂i : (2 : R) * i₂ = 1 := by simp [i₂]
    have hdi : d * id = 1 := by simp [id]
    refine ⟨C i₂ * C id * X, -C id, 0, ?_⟩
    rw [equation_derivative, equation, pow_zero]
    calc
      C (2 : R) * X * (C i₂ * C id * X) + (X ^ 2 - C d) * -C id =
          C ((2 : R) * i₂) * C id * X ^ 2 - X ^ 2 * C id + C (d * id) := by
        simp only [map_mul]; ring
      _ = 1 := by simp [h₂i,hdi]

set_option backward.isDefEq.respectTransparency false in
/-- The standard étale presentation of the actual quadratic quotient. -/
noncomputable def standardPresentation (d : R) (h₂ : IsUnit (2 : R)) (hd : IsUnit d) :
    StandardEtalePresentation R (KummerAlgebra d) := by
  let P := standardPair d h₂ hd
  have hf : aeval (root d) P.f = 0 := by
    simpa only [P,standardPair] using
      (AdjoinRoot.aeval_eq (equation d)).trans (AdjoinRoot.mk_self (f := equation d))
  have hg : IsUnit (aeval (root d) P.g) := by simp [P,standardPair]
  have hm : P.HasMap (root d) := ⟨hf,hg⟩
  have hx : (equation d).eval₂ (Algebra.ofId R P.Ring) P.X = 0 := by
    simpa only [P,standardPair,aeval_def,Algebra.toRingHom_ofId] using P.hasMap_X.1
  let inv : KummerAlgebra d →ₐ[R] P.Ring :=
    AdjoinRoot.liftAlgHom (equation d) (Algebra.ofId R P.Ring) P.X hx
  have hinv : inv (root d) = P.X :=
    AdjoinRoot.liftAlgHom_root (equation d) (Algebra.ofId R P.Ring) P.X hx
  refine ⟨P,root d,hm,?_⟩
  have h₁ : inv.comp (P.lift (root d) hm) = AlgHom.id R P.Ring := by
    apply StandardEtalePair.hom_ext
    rw [AlgHom.comp_apply, StandardEtalePair.lift_X, AlgHom.id_apply, hinv]
  have h₂' : (P.lift (root d) hm).comp inv = AlgHom.id R (KummerAlgebra d) := by
    apply AdjoinRoot.algHom_ext
    change P.lift (root d) hm (inv (root d)) = root d
    rw [hinv,StandardEtalePair.lift_X]
  exact ⟨Function.LeftInverse.injective (fun x => DFunLike.congr_fun h₁ x),
    Function.RightInverse.surjective (fun x => DFunLike.congr_fun h₂' x)⟩

theorem isStandardEtale (d : R) (h₂ : IsUnit (2 : R)) (hd : IsUnit d) :
    Algebra.IsStandardEtale R (KummerAlgebra d) :=
  ⟨⟨standardPresentation d h₂ hd⟩⟩

theorem etale (d : R) (h₂ : IsUnit (2 : R)) (hd : IsUnit d) :
    Algebra.Etale R (KummerAlgebra d) := by
  let := isStandardEtale d h₂ hd
  infer_instance

theorem module_finite (d : R) : Module.Finite R (KummerAlgebra d) :=
  (equation_monic d).finite_adjoinRoot

theorem module_free (d : R) : Module.Free R (KummerAlgebra d) :=
  (equation_monic d).free_adjoinRoot

theorem finrank_eq_two [Nontrivial R] (d : R) :
    Module.finrank R (KummerAlgebra d) = 2 := by
  exact (AdjoinRoot.powerBasis' (equation_monic d)).finrank.trans (equation_natDegree d)

/-- Evaluation of the quadratic quotient is represented by actual roots,
in *any* base algebra, not just on geometric points. -/
noncomputable def homEquiv (d : R) :
    (KummerAlgebra d →ₐ[R] S) ≃ {x : S // x ^ 2 = algebraMap R S d} where
  toFun f := ⟨f (root d), by rw [← map_pow, root_sq, AlgHom.commutes]⟩
  invFun x := AdjoinRoot.liftAlgHom (equation d) (Algebra.ofId R S) x.val
    (by change aeval x.val (equation d) = 0; rw [equation_aeval, x.property, sub_self])
  left_inv f := by ext; simp
  right_inv x := Subtype.ext (by simp)

abbrev Base (d : R) := Localization.Away d

abbrev inverted (d : R) : Base d := algebraMap R (Base d) d

abbrev OpenKummerAlgebra (d : R) := KummerAlgebra (inverted d)

theorem openKummer_isStandardEtale (d : R) (h₂ : IsUnit (2 : R)) :
    Algebra.IsStandardEtale (Base d) (OpenKummerAlgebra d) :=
  isStandardEtale (inverted d) (by simpa only [map_ofNat] using h₂.map (algebraMap R (Base d)))
    (IsLocalization.Away.algebraMap_isUnit d)

theorem openKummer_etale (d : R) (h₂ : IsUnit (2 : R)) :
    Algebra.Etale (Base d) (OpenKummerAlgebra d) := by
  let := openKummer_isStandardEtale d h₂
  infer_instance

open AlgebraicGeometry in
/-- The finite étale covering morphism on the discriminant principal open. -/
noncomputable def projection (d : R) :
    Spec (CommRingCat.of (OpenKummerAlgebra d)) ⟶ Spec (CommRingCat.of (Base d)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Base d) (OpenKummerAlgebra d)))

open AlgebraicGeometry in
theorem projection_etale (d : R) (h₂ : IsUnit (2 : R)) : Etale (projection d) :=
  (HasRingHomProperty.Spec_iff (P := @Etale) (Q := @RingHom.Etale)).mpr
    (RingHom.etale_algebraMap.mpr (openKummer_etale d h₂))

open AlgebraicGeometry in
theorem projection_finite (d : R) : IsFinite (projection d) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (module_finite (inverted d)))

end

end OddTwin.Prop69QuadraticEtale
