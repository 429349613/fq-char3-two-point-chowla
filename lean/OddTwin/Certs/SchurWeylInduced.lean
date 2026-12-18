module

public import OddTwin.Certs.SchurWeylBridge
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RepresentationTheory.Induced

/-!
# Two-block induced representation bridge

The tensor of the exterior and symmetric finite coordinate spaces is
identified with the signed/unsigned two-block fixed space. Frobenius
reciprocity then identifies that space with the Hom model for the
induced character and the sign-twisted ambient tensor representation.
-/

public section

open Equiv
open CategoryTheory
open scoped TensorProduct

namespace OddTwin.Certs.SchurWeyl

noncomputable section

section MixedBlocks

variable {K A : Type*} [Field K] [CharZero K] [LinearOrder A] [Fintype A]

/-- Coordinate functions on a pair of words, alternating in the first
word and symmetric in the second. -/
def mixedBlocks (K A : Type*) [Field K] (d k : ℕ) :
    Submodule K (((Fin d → A) × (Fin k → A)) → K) where
  carrier := {v | (∀ s u w, v (permuteWord s u, w) =
      (signCharacter K (Fin d) s : K) * v (u, w)) ∧
      (∀ t u w, v (u, permuteWord t w) = v (u, w))}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    constructor
    · intro s a b
      change u (permuteWord s a, b) + v (permuteWord s a, b) =
        (signCharacter K (Fin d) s : K) * (u (a, b) + v (a, b))
      rw [hu.1, hv.1, mul_add]
    · intro t a b
      change u (a, permuteWord t b) + v (a, permuteWord t b) = u (a, b) + v (a, b)
      rw [hu.2, hv.2]
  smul_mem' := by
    intro r v hv
    constructor
    · intro s a b
      change r * v (permuteWord s a, b) = (signCharacter K (Fin d) s : K) * (r * v (a, b))
      rw [hv.1]
      ring
    · intro t a b
      change r * v (a, permuteWord t b) = r * v (a, b)
      rw [hv.2]

omit [CharZero K] [LinearOrder A] [Fintype A] in
theorem mem_mixedBlocks {d k : ℕ} (v : ((Fin d → A) × (Fin k → A)) → K) :
    v ∈ mixedBlocks K A d k ↔
      (∀ s u w, v (permuteWord s u, w) =
        (signCharacter K (Fin d) s : K) * v (u, w)) ∧
      (∀ t u w, v (u, permuteWord t w) = v (u, w)) := by rfl

private def leftSection {d k : ℕ} (v : mixedBlocks K A d k) (w : Fin k → A) :
    twistedWords (A := A) (signCharacter K (Fin d)) :=
  ⟨fun u => v.val (u, w), (mem_twistedWords _ _).mpr
    (fun s u => ((mem_mixedBlocks _).mp v.property).1 s u w)⟩

/-- The simultaneous block basis is indexed by the Cartesian product of
subset and weak-composition indices. -/
def mixedCoordinates (d k : ℕ) :
    mixedBlocks K A d k ≃ₗ[K] ((ExteriorIndex A d × WeakContent A k) → K) where
  toFun v p := v.val (exteriorWord p.1, contentWord p.2)
  invFun f := by
    let alt (w : Fin k → A) : twistedWords (A := A) (signCharacter K (Fin d)) :=
      (alternatingCoordinates d).symm (fun s => f (s, wordContent w))
    refine ⟨fun p => (alt p.2).val p.1, ?_⟩
    rw [mem_mixedBlocks]
    constructor
    · intro s u w
      exact (mem_twistedWords _ _).mp (alt w).property s u
    · intro t u w
      have hc := wordContent_permuteWord t w
      change (alt (permuteWord t w)).val u = (alt w).val u
      simp only [alt, hc]
  left_inv v := by
    apply Subtype.ext
    funext p
    let u := p.1
    let w := p.2
    have hrep (a : Fin d → A) : v.val (a, contentWord (wordContent w)) = v.val (a, w) := by
      have hc := congrArg Subtype.val (wordContent_contentWord (wordContent w))
      rw [wordContent_val, wordContent_val] at hc
      obtain ⟨t, ht⟩ := (same_content_iff (contentWord (wordContent w)) w).mp hc
      conv_rhs => rw [← ht]
      exact ((mem_mixedBlocks _).mp v.property).2 t a (contentWord (wordContent w)) |>.symm
    change ((alternatingCoordinates d).symm
        (fun s => v.val (exteriorWord s, contentWord (wordContent w)))).val u = v.val (u, w)
    have he : (fun s => v.val (exteriorWord s, contentWord (wordContent w))) =
        alternatingCoordinates d (leftSection v w) := by
      funext s
      rw [alternatingCoordinates_apply]
      exact hrep (exteriorWord s)
    rw [he, LinearEquiv.symm_apply_apply]
    rfl
  right_inv f := by
    funext p
    let g (s : ExteriorIndex A d) := f (s, wordContent (contentWord p.2))
    change ((alternatingCoordinates d).symm g).val (exteriorWord p.1) = f p
    rw [← alternatingCoordinates_apply, LinearEquiv.apply_symm_apply]
    change f (p.1, wordContent (contentWord p.2)) = f p
    rw [wordContent_contentWord]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mixedCoordinates_apply (d k : ℕ) (v : mixedBlocks K A d k)
    (p : ExteriorIndex A d × WeakContent A k) :
    mixedCoordinates d k v p = v.val (exteriorWord p.1, contentWord p.2) := by rfl

/-- Splitting the two blocks agrees with the tensor of their Reynolds
ranges, not merely with a numerical dimension formula. -/
def mixedTensorEquiv (d k : ℕ) :
    mixedBlocks K A d k ≃ₗ[K]
      (twistedWords (A := A) (signCharacter K (Fin d)) ⊗[K]
        twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ)) := by
  classical
  let b := (Pi.basisFun K (ExteriorIndex A d)).tensorProduct
    (Pi.basisFun K (WeakContent A k))
  exact (mixedCoordinates d k).trans
    (b.equivFun.symm.trans (TensorProduct.congr (alternatingCoordinates d).symm
      (symmetricCoordinates k).symm))

end MixedBlocks

section CharacterHom

universe w
variable {K V : Type w} {G : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- The one-dimensional representation given by a unit-valued character. -/
def characterLine (χ : G →* Kˣ) : Representation K G K where
  toFun g := (χ g : K) • LinearMap.id
  map_one' := by rw [map_one, Units.val_one, one_smul]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change (χ (g * h) : K) * x = (χ g : K) * ((χ h : K) * x)
    rw [map_mul, Units.val_mul, mul_assoc]

theorem characterLine_apply (χ : G →* Kˣ) (g : G) (x : K) :
    characterLine χ g x = (χ g : K) * x := by rfl

/-- Eigenspace for a character in an arbitrary group representation. -/
def characterEigenspace (ρ : Representation K G V) (χ : G →* Kˣ) : Submodule K V where
  carrier := {v | ∀ g, ρ g v = (χ g : K) • v}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv g
    rw [map_add, hu g, hv g, smul_add]
  smul_mem' := by
    intro r v hv g
    rw [map_smul, hv g, smul_comm]

theorem mem_characterEigenspace (ρ : Representation K G V) (χ : G →* Kˣ) (v : V) :
    v ∈ characterEigenspace ρ χ ↔ ∀ g, ρ g v = (χ g : K) • v := by rfl

/-- Evaluation at one identifies maps from the character line with the
corresponding eigenspace. -/
def characterHomEquiv (ρ : Representation K G V) (χ : G →* Kˣ) :
    (Rep.of (characterLine χ) ⟶ Rep.of ρ) ≃ₗ[K] characterEigenspace ρ χ where
  toFun f := ⟨f 1, by
    rw [mem_characterEigenspace]
    intro g
    have h := Rep.hom_comm_apply f g (1 : K)
    change f.hom.toLinearMap ((χ g : K) • (1 : K)) = ρ g (f.hom.toLinearMap 1) at h
    rw [f.hom.toLinearMap.map_smul] at h
    exact h.symm⟩
  invFun v := Rep.ofHom ⟨LinearMap.toSpanSingleton K V v.val, by
    intro g
    apply LinearMap.ext
    intro x
    change ((χ g : K) • x) • v.val = ρ g (x • v.val)
    rw [map_smul, (mem_characterEigenspace _ _ _).mp v.property, smul_assoc, smul_comm (χ g : K)]⟩
  left_inv f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change x • f.hom.toLinearMap 1 = f.hom.toLinearMap x
    rw [← f.hom.toLinearMap.map_smul]
    simp
  right_inv v := Subtype.ext (one_smul K v.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem characterHomEquiv_val (ρ : Representation K G V) (χ : G →* Kˣ)
    (f : Rep.of (characterLine χ) ⟶ Rep.of ρ) :
    (characterHomEquiv ρ χ f).val = f (1 : K) := by rfl

end CharacterHom

section InductionBridge

variable {K : Type} [Field K]

/-- The representation on tensor-word coordinates. -/
@[expose] def coordinateRepresentation (K I A : Type) [Field K] :
    Representation K (Perm I) ((I → A) → K) where
  toFun s :=
    { toFun := fun v w => v (permuteWord s.symm w)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext w
    change v (permuteWord (1 : Perm I) w) = v w
    rw [permuteWord_one]
  map_mul' s t := by
    apply LinearMap.ext
    intro v
    funext w
    change v (permuteWord (s * t).symm w) =
      v (permuteWord t.symm (permuteWord s.symm w))
    rw [show (s * t).symm = t.symm * s.symm by rfl, permuteWord_mul]

theorem coordinateRepresentation_apply {I A : Type} (g : Perm I) (v : (I → A) → K) (w : I → A) :
    coordinateRepresentation K I A g v w = v (permuteWord g.symm w) := rfl

/-- Twisting any representation by a unit-valued scalar character. -/
def twistRepresentation {G V : Type} [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (χ : G →* Kˣ) : Representation K G V where
  toFun g := (χ g : K) • ρ g
  map_one' := by rw [map_one χ, map_one ρ, Units.val_one, one_smul]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    change (χ (g * h) : K) • ρ (g * h) v = (χ g : K) • ρ g ((χ h : K) • ρ h v)
    rw [map_mul χ, map_mul ρ, Units.val_mul, mul_apply_eq_comp, map_smul, mul_smul]

theorem twistRepresentation_apply {G V : Type} [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (χ : G →* Kˣ) (g : G) (v : V) :
    twistRepresentation ρ χ g v = (χ g : K) • ρ g v := by rfl

/-- The inducing line is trivial on the first block and sign on the
second. -/
def inducingCharacter (K : Type) [Field K] (d k : ℕ) :
    Perm (Fin d) × Perm (Fin k) →* Kˣ :=
  (signCharacter K (Fin k)).comp (MonoidHom.snd _ _)

theorem inducingCharacter_apply (d k : ℕ) (g : Perm (Fin d) × Perm (Fin k)) :
    inducingCharacter K d k g = signCharacter K (Fin k) g.2 := by rfl

/-- The sign-twisted ambient tensor-word representation. -/
def ambientSignedRepresentation (K A : Type) [Field K] (d k : ℕ) :
    Representation K (Perm (Fin d ⊕ Fin k)) (((Fin d ⊕ Fin k) → A) → K) :=
  twistRepresentation (coordinateRepresentation K (Fin d ⊕ Fin k) A)
    (signCharacter K (Fin d ⊕ Fin k))

theorem ambientSignedRepresentation_apply {A : Type} (d k : ℕ) (s : Perm (Fin d ⊕ Fin k))
    (v : ((Fin d ⊕ Fin k) → A) → K) (w : (Fin d ⊕ Fin k) → A) :
    ambientSignedRepresentation K A d k s v w =
      (signCharacter K (Fin d ⊕ Fin k) s : K) * v (permuteWord s.symm w) := by rfl

private theorem restricted_eigen_iff {A : Type} (d k : ℕ) (v : ((Fin d ⊕ Fin k) → A) → K) :
    v ∈ characterEigenspace ((ambientSignedRepresentation K A d k).comp (twoBlockHom _ _))
      (inducingCharacter K d k) ↔
      (fun p => v (Sum.elim p.1 p.2)) ∈ mixedBlocks K A d k := by
  rw [mem_characterEigenspace, mem_mixedBlocks]
  constructor
  · intro h
    have he (s : Perm (Fin d)) (t : Perm (Fin k)) (u : Fin d → A) (w : Fin k → A) :
        v (Sum.elim (permuteWord s u) (permuteWord t w)) =
          (signCharacter K (Fin d) s : K) * v (Sum.elim u w) := by
      have ha := congrFun (h (s.symm, t.symm)) (Sum.elim u w)
      change (signCharacter K (Fin d ⊕ Fin k) (twoBlockHom _ _ (s.symm, t.symm)) : K) *
        v (permuteWord (twoBlockHom _ _ (s.symm, t.symm)).symm (Sum.elim u w)) =
          (signCharacter K (Fin k) t.symm : K) * v (Sum.elim u w) at ha
      rw [signCharacter_twoBlock, Units.val_mul, twoBlockHom_symm, Equiv.symm_symm,
        Equiv.symm_symm, permuteWord_twoBlock, signCharacter_symm, signCharacter_symm] at ha
      let a := (signCharacter K (Fin d) s : K)
      let b := (signCharacter K (Fin k) t : K)
      let u₀ := v (Sum.elim u w)
      let u₁ := v (Sum.elim (permuteWord s u) (permuteWord t w))
      have hb : b ≠ 0 := Units.ne_zero _
      have hcancel : a * u₁ = u₀ := by
        apply mul_left_cancel₀ hb
        calc
          b * (a * u₁) = a * b * u₁ := by ring
          _ = b * u₀ := ha
      change u₁ = a * u₀
      rw [← hcancel, ← mul_assoc, show a * a = 1 from signCharacter_mul_self s, one_mul]
    exact ⟨fun s u w => by simpa using he s 1 u w, fun t u w => by simpa using he 1 t u w⟩
  · intro h
    rintro ⟨s, t⟩
    funext z
    let u (i : Fin d) := z (Sum.inl i)
    let w (j : Fin k) := z (Sum.inr j)
    have hz : Sum.elim u w = z := by funext i; cases i <;> rfl
    rw [← hz]
    change (signCharacter K (Fin d ⊕ Fin k) (twoBlockHom _ _ (s, t)) : K) *
      v (permuteWord (twoBlockHom _ _ (s, t)).symm (Sum.elim u w)) =
        (signCharacter K (Fin k) t : K) * v (Sum.elim u w)
    rw [signCharacter_twoBlock, Units.val_mul, twoBlockHom_symm, permuteWord_twoBlock]
    have hR : v (Sum.elim (permuteWord s.symm u) (permuteWord t.symm w)) =
        v (Sum.elim (permuteWord s.symm u) w) := h.2 t.symm _ w
    have hL : v (Sum.elim (permuteWord s.symm u) w) =
        (signCharacter K (Fin d) s : K) * v (Sum.elim u w) := by
      simpa only [signCharacter_symm] using h.1 s.symm u w
    rw [hR, hL]
    let a := (signCharacter K (Fin d) s : K)
    let b := (signCharacter K (Fin k) t : K)
    let u₀ := v (Sum.elim u w)
    change a * b * (a * u₀) = b * u₀
    calc
      _ = (a * a) * (b * u₀) := by ring
      _ = _ := by rw [show a * a = 1 from signCharacter_mul_self s, one_mul]

/-- Splitting ambient words into the two blocks realizes the
character eigenspace of the restricted signed representation. -/
def restrictedEigenEquiv {A : Type} (d k : ℕ) :
    characterEigenspace ((ambientSignedRepresentation K A d k).comp (twoBlockHom _ _))
      (inducingCharacter K d k) ≃ₗ[K] mixedBlocks K A d k where
  toFun v := ⟨fun p => v.val (Sum.elim p.1 p.2), (restricted_eigen_iff d k v.val).mp v.property⟩
  invFun v := by
    let u (z : (Fin d ⊕ Fin k) → A) := v.val (z ∘ Sum.inl, z ∘ Sum.inr)
    refine ⟨u, (restricted_eigen_iff d k u).mpr ?_⟩
    exact v.property
  left_inv v := by
    apply Subtype.ext
    funext z
    change v.val (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) = v.val z
    exact congrArg v.val (by funext i; cases i <;> rfl)
  right_inv v := by
    apply Subtype.ext
    funext p
    cases p
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictedEigenEquiv_val {A : Type} (d k : ℕ)
    (v : characterEigenspace ((ambientSignedRepresentation K A d k).comp (twoBlockHom _ _))
      (inducingCharacter K d k)) (p : (Fin d → A) × (Fin k → A)) :
    (restrictedEigenEquiv d k v).val p = v.val (Sum.elim p.1 p.2) := by rfl

variable {A : Type} [CharZero K] [LinearOrder A] [Fintype A]

/-- Frobenius reciprocity for the induced two-block character identifies
the ambient sign-twisted Hom space with the alternating tensor factor
times the symmetric tensor factor. -/
def inducedWordHomEquiv (d k : ℕ) :
    (Rep.ind (twoBlockHom (Fin d) (Fin k)) (Rep.of (characterLine (inducingCharacter K d k))) ⟶
      Rep.of (ambientSignedRepresentation K A d k)) ≃ₗ[K]
      (twistedWords (A := A) (signCharacter K (Fin d)) ⊗[K]
        twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ)) :=
  (Rep.indResHomEquiv (twoBlockHom _ _)
      (Rep.of (characterLine (inducingCharacter K d k))) (Rep.of (ambientSignedRepresentation K A d k))).trans
    ((characterHomEquiv _ _).trans
      ((restrictedEigenEquiv d k).trans (mixedTensorEquiv d k)))

end InductionBridge

end
end OddTwin.Certs.SchurWeyl
