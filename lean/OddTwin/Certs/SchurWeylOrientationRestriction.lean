module

public import OddTwin.Certs.SchurWeylInducedOrientation

/-!
# Restriction on an explicitly relabelled two-block alphabet

The restriction of the actual induced character to a new two-block
Young subgroup is represented by changing letters independently in the
two blocks of the alternating word representation.
-/

public section

open CategoryTheory Equiv Representation

namespace OddTwin.Certs.SchurWeyl

noncomputable section

variable {K A B : Type} [Field K]

/-- Relabelling the alphabet of an alternating word coordinate function. -/
def relabelAlternating (e : A ≃ B) (k : ℕ) :
    twistedWords (A := A) (signCharacter K (Fin k)) ≃ₗ[K]
      twistedWords (A := B) (signCharacter K (Fin k)) where
  toFun v := ⟨fun w => v.val (e.symm ∘ w), by
    rw [mem_twistedWords]
    intro s w
    have h : e.symm ∘ permuteWord s w = permuteWord s (e.symm ∘ w) := by
      funext i
      simp only [Function.comp_apply, permuteWord_apply]
    rw [h]
    exact (mem_twistedWords _ _).mp v.property s _⟩
  invFun v := ⟨fun w => v.val (e ∘ w), by
    rw [mem_twistedWords]
    intro s w
    have h : e ∘ permuteWord s w = permuteWord s (e ∘ w) := by
      funext i
      simp only [Function.comp_apply, permuteWord_apply]
    rw [h]
    exact (mem_twistedWords _ _).mp v.property s _⟩
  left_inv v := by
    apply Subtype.ext
    funext w
    change v.val (e.symm ∘ (e ∘ w)) = v.val w
    exact congrArg v.val (funext fun i => e.symm_apply_apply (w i))
  right_inv v := by
    apply Subtype.ext
    funext w
    change v.val (e ∘ (e.symm ∘ w)) = v.val w
    exact congrArg v.val (funext fun i => e.apply_symm_apply (w i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabelAlternating_apply (e : A ≃ B) (k : ℕ)
    (v : twistedWords (A := A) (signCharacter K (Fin k))) (w : Fin k → B) :
    (relabelAlternating e k v).val w = v.val (e.symm ∘ w) := by rfl

/-- Relabelling commutes with the alphabet action after conjugating
the permutation. -/
theorem relabelAlternating_natural (e : A ≃ B) (k : ℕ) (s : Perm B)
    (v : twistedWords (A := A) (signCharacter K (Fin k))) :
    relabelAlternating e k (letterPermutation K A k (e.symm.permCongr s) v) =
      letterPermutation K B k s (relabelAlternating e k v) := by
  apply Subtype.ext
  funext w
  rw [relabelAlternating_apply, letterPermutation_apply, letterPermutation_apply,
    relabelAlternating_apply]
  apply congrArg v.val
  funext i
  simp [Equiv.permCongr_def]

/-- A block inclusion using a specified identification of the new
alphabet with the original slots. -/
def relabelYoungMap {d k p r : ℕ} (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :
    Perm (Fin p) × Perm (Fin r) →* Perm (Fin d ⊕ Fin k) :=
  e.permCongrHom.toMonoidHom.comp (twoBlockHom (Fin p) (Fin r))

variable [CharZero K]

/-- The actual induced representation restricted to the relabelled
Young subgroup is the alternating word representation for the two new
alphabet blocks, with their ordinary blockwise action. -/
def inducedOrientationYoungRestrictIso (K : Type) [Field K] [CharZero K] {d k p r : ℕ}
    (e : (Fin p ⊕ Fin r) ≃ (Fin d ⊕ Fin k)) :
    Rep.res (relabelYoungMap e) (wordInducedCharacter K d k) ≅
      Rep.res (twoBlockHom (Fin p) (Fin r)) (Rep.of (letterPermutation K (Fin p ⊕ Fin r) k)) := by
  let ψ := relabelYoungMap e
  let ρ := (letterPermutation K (Fin d ⊕ Fin k) k).comp ψ
  let σ := (letterPermutation K (Fin p ⊕ Fin r) k).comp (twoBlockHom (Fin p) (Fin r))
  let f : Representation.Equiv ρ σ :=
    .mk (relabelAlternating e.symm k) fun st => by
      apply LinearMap.ext
      intro v
      change relabelAlternating e.symm k
          (letterPermutation K (Fin d ⊕ Fin k) k (e.permCongr (twoBlockHom (Fin p) (Fin r) st)) v) =
        letterPermutation K (Fin p ⊕ Fin r) k (twoBlockHom (Fin p) (Fin r) st)
          (relabelAlternating e.symm k v)
      exact relabelAlternating_natural e.symm k (twoBlockHom (Fin p) (Fin r) st) v
  exact (inducedOrientationRestrictIso K d k ψ).trans (Rep.mkIso f)

end
end OddTwin.Certs.SchurWeyl
