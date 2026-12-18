module

public import OddTwin.Certs.SchurWeylInduced
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Induction from a character: a monomial basis criterion

The induced character representation is realized by actual
Frobenius reciprocity. When the images of its generators give a
monomial basis indexed by left cosets, the morphism is an isomorphism.
The proof constructs a linear inverse; it does not compare dimensions.
-/

public section

open CategoryTheory Function Representation
open scoped TensorProduct MonoidAlgebra

namespace OddTwin.Certs.SchurWeyl

noncomputable section

variable {K H G V : Type} [Field K] [Group H] [Group G] [AddCommGroup V] [Module K V]

/-- The generator represented by g tensored with one in the character
line. -/
def characterInductionGenerator (φ : H →* G) (χ : H →* Kˣ) (g : G) :
    IndV φ (characterLine χ) :=
  IndV.mk φ (characterLine χ) g 1

/-- The induced quotient identifies representatives in a left coset,
with the appropriate character multiplier. -/
theorem characterInductionGenerator_mul (φ : H →* G) (χ : H →* Kˣ) (s : H) (g : G) :
    (χ s : K) • characterInductionGenerator φ χ (φ s * g) =
      characterInductionGenerator φ χ g := by
  let ρ : Representation K H K[G] := (leftRegular K G).comp φ
  have h := Coinvariants.mk_self_apply (ρ.tprod (characterLine χ)) s
    ((MonoidAlgebra.single g (1 : K)) ⊗ₜ[K] (1 : K))
  simp only [tprod_apply, TensorProduct.map_tmul, ρ, MonoidHom.coe_comp, Function.comp_apply,
    ofMulAction_single, smul_eq_mul, characterLine_apply, mul_one] at h
  have hlin := map_smul (IndV.mk φ (characterLine χ) (φ s * g)) (χ s : K) (1 : K)
  rw [smul_eq_mul, mul_one] at hlin
  unfold characterInductionGenerator
  exact hlin.symm.trans h

/-- Frobenius reciprocity extends an eigenvector for the restricted
character to a morphism from the actual induced representation. -/
def characterInductionMorphism (φ : H →* G) (χ : H →* Kˣ)
    (ρ : Representation K G V) (v : characterEigenspace (ρ.comp φ) χ) :
    Rep.ind φ (Rep.of (characterLine χ)) ⟶ Rep.of ρ :=
  (Rep.indResHomEquiv φ (Rep.of (characterLine χ)) (Rep.of ρ)).symm
    ((characterHomEquiv (ρ.comp φ) χ).symm v)

/-- The inducing vector is the image of the identity generator. -/
theorem characterInductionMorphism_one (φ : H →* G) (χ : H →* Kˣ)
    (ρ : Representation K G V) (v : characterEigenspace (ρ.comp φ) χ) :
    characterInductionMorphism φ χ ρ v (characterInductionGenerator φ χ (1 : G)) =
      v.val := by
  let f := characterInductionMorphism φ χ ρ v
  have hf := (Rep.indResHomEquiv φ (Rep.of (characterLine χ)) (Rep.of ρ)).apply_symm_apply
    ((characterHomEquiv (ρ.comp φ) χ).symm v)
  have h := congrArg (fun a : Rep.of (characterLine χ) ⟶ Rep.of (ρ.comp φ) => a (1 : K)) hf
  change f (characterInductionGenerator φ χ (1 : G)) =
    ((characterHomEquiv (ρ.comp φ) χ).symm v) 1 at h
  have hv := congrArg Subtype.val ((characterHomEquiv (ρ.comp φ) χ).apply_symm_apply v)
  rw [characterHomEquiv_val] at hv
  exact h.trans hv

/-- The image of a general generator is the inverse group action
on the inducing vector. -/
theorem characterInductionMorphism_apply (φ : H →* G) (χ : H →* Kˣ)
    (ρ : Representation K G V) (v : characterEigenspace (ρ.comp φ) χ) (g : G) :
    characterInductionMorphism φ χ ρ v (characterInductionGenerator φ χ g) =
      ρ g⁻¹ v.val := by
  let f := characterInductionMorphism φ χ ρ v
  have hg : (Rep.ind φ (Rep.of (characterLine χ))).ρ g⁻¹
      (characterInductionGenerator φ χ (1 : G)) = characterInductionGenerator φ χ g := by
    change (Representation.ind φ (characterLine χ)) g⁻¹
      (IndV.mk φ (characterLine χ) 1 1) = IndV.mk φ (characterLine χ) g 1
    rw [ind_mk, inv_inv, one_mul]
  rw [← hg]
  exact (Rep.hom_comm_apply f g⁻¹ _).trans
    (congrArg (ρ g⁻¹) (characterInductionMorphism_one φ χ ρ v))

/-- An induced-character morphism that sends its generators to nonzero
scalar multiples of a coset-indexed basis is an actual representation
isomorphism. Coset exhaustiveness and the coset fiber relation are
explicit hypotheses on the indexing function. -/
def characterInductionMonomialIso {ι : Type} (φ : H →* G) (χ : H →* Kˣ)
    (ρ : Representation K G V) (B : Module.Basis ι K V)
    (f : Rep.ind φ (Rep.of (characterLine χ)) ⟶ Rep.of ρ)
    (index : G → ι) (weight : G → Kˣ) (hsurj : Surjective index)
    (hfiber : ∀ g h, index g = index h → ∃ s : H, g = φ s * h)
    (hf : ∀ g, f (characterInductionGenerator φ χ g) = (weight g : K) • B (index g)) :
    Rep.ind φ (Rep.of (characterLine χ)) ≅ Rep.of ρ := by
  let u := characterInductionGenerator φ χ
  let rep := Function.surjInv hsurj
  have hrep (a : ι) : index (rep a) = a := Function.surjInv_eq hsurj a
  let F : IndV φ (characterLine χ) →ₗ[K] V := f.hom.toLinearMap
  let inv : V →ₗ[K] IndV φ (characterLine χ) :=
    B.constr K (fun a => ((weight (rep a))⁻¹ : Kˣ) • u (rep a))
  have hF (g : G) : F (u g) = (weight g : K) • B (index g) := hf g
  have hInv (a : ι) : inv (B a) = ((weight (rep a))⁻¹ : Kˣ) • u (rep a) := by
    exact B.constr_basis K _ a
  have right : F.comp inv = LinearMap.id := by
    apply B.ext
    intro a
    change F (inv (B a)) = B a
    rw [hInv, Units.smul_def, map_smul, hF, hrep, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have left : inv.comp F = LinearMap.id := by
    apply IndV.hom_ext
    intro g
    apply LinearMap.ext_ring
    change inv (F (u g)) = u g
    let h := rep (index g)
    have hi : index h = index g := hrep (index g)
    obtain ⟨s, hs⟩ := hfiber g h hi.symm
    have hrel : (χ s : K) • u g = u h := by
      rw [hs]
      exact characterInductionGenerator_mul φ χ s h
    have hw : (χ s : K) * (weight g : K) = (weight h : K) := by
      have he := congrArg (B.coord (index g)) (congrArg F hrel)
      rw [map_smul, hF g, hF h, hi, smul_smul] at he
      simpa [Module.Basis.coord_apply, smul_eq_mul] using he
    have hc : (weight g : K) * ((weight h)⁻¹ : Kˣ) * (χ s : K) = 1 := by
      calc
        _ = ((χ s : K) * (weight g : K)) * ((weight h)⁻¹ : Kˣ) := by ring
        _ = _ := by rw [hw, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hF, map_smul, hInv, Units.smul_def]
    change (weight g : K) • (((weight h)⁻¹ : Kˣ) : K) • u h = u g
    rw [← hrel, smul_smul, smul_smul, hc, one_smul]
  exact Rep.mkIso (.mk (LinearEquiv.ofLinearMap F inv right left) f.hom.isIntertwining')

end
end OddTwin.Certs.SchurWeyl
