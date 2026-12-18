module

public import OddTwin.Certs.SchurWeylInvariants
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Removed signed-block fixed space

The ambient alphabet permutations act by changing letters on the
alternating word model. Their fixed space is a line in degrees zero
and one (when there is a word) and zero in higher degrees.
-/

public section

open Equiv Function Representation

namespace OddTwin.Certs.SchurWeyl

noncomputable section

/-- The permutation action on the letters in an alternating word
coordinate function. -/
def letterPermutation (K A : Type*) [Field K] (k : ℕ) :
    Representation K (Perm A) (twistedWords (A := A) (signCharacter K (Fin k))) where
  toFun s :=
    { toFun := fun v => ⟨fun w => v.val (s.symm ∘ w), by
        rw [mem_twistedWords]
        intro t w
        have h : s.symm ∘ permuteWord t w = permuteWord t (s.symm ∘ w) := by
          funext p
          simp only [Function.comp_apply, permuteWord_apply]
        rw [h]
        exact (mem_twistedWords _ _).mp v.property t (s.symm ∘ w)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext w
    rfl
  map_mul' _ _ := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext w
    rfl

variable {K A : Type*} [Field K]

theorem letterPermutation_apply (k : ℕ) (s : Perm A)
    (v : twistedWords (A := A) (signCharacter K (Fin k))) (w : Fin k → A) :
    (letterPermutation K A k s v).val w = v.val (s.symm ∘ w) := by rfl

/-- An alphabet permutation fixes all coordinates exactly when each
word coordinate is unchanged under relabelling. -/
theorem letterInvariants_word_eq (k : ℕ) (v : (letterPermutation K A k).invariants)
    (s : Perm A) (w : Fin k → A) : v.val.val (s.symm ∘ w) = v.val.val w := by
  have h := (Representation.mem_invariants _ _).mp v.property s
  have h' := congrFun (congrArg Subtype.val h) w
  rw [letterPermutation_apply] at h'
  exact h'

private theorem oneSlot_word_transitive {k : ℕ} (hk : k ≤ 1) (u w : Fin k → A) :
    ∃ s : Perm A, s.symm ∘ u = w := by
  classical
  by_cases h0 : k = 0
  · subst k
    exact ⟨1, funext fun i => Fin.elim0 i⟩
  · have h1 : k = 1 := by omega
    subst k
    refine ⟨Equiv.swap (u 0) (w 0), ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left]

/-- With zero or one slot, evaluation at any word gives the whole
alphabet-invariant alternating coordinate. -/
def letterInvariantSmallEquiv {k : ℕ} (hk : k ≤ 1) (u : Fin k → A) :
    (letterPermutation K A k).invariants ≃ₗ[K] K where
  toFun v := v.val.val u
  invFun c := by
    let v : twistedWords (A := A) (signCharacter K (Fin k)) := ⟨fun _ => c, by
      rw [mem_twistedWords]
      intro t w
      have ht : t = 1 := by
        ext i
        change (t i).val = i.val
        have hi := i.isLt
        have hti := (t i).isLt
        omega
      rw [ht, map_one, Units.val_one, one_mul]⟩
    refine ⟨v, (Representation.mem_invariants _ _).mpr ?_⟩
    intro s
    apply Subtype.ext
    funext w
    exact letterPermutation_apply k s v w
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    funext w
    change v.val.val u = v.val.val w
    obtain ⟨s, hs⟩ := oneSlot_word_transitive hk u w
    have h := letterInvariants_word_eq k v s u
    rw [hs] at h
    exact h.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The removed signed block is one-dimensional in degrees zero and
one, provided an underlying word exists. -/
theorem letterInvariant_finrank_small {k : ℕ} (hk : k ≤ 1) (u : Fin k → A) :
    Module.finrank K (letterPermutation K A k).invariants = 1 :=
  (letterInvariantSmallEquiv hk u).finrank_eq.trans (Module.finrank_self K)

variable [CharZero K]

/-- A transposition of two selected letters fixes the support while
negating the coordinate. Thus the removed signed block contributes no
fixed vector in exterior degree at least two. -/
theorem letterInvariant_eq_bot (k : ℕ) (hk : 2 ≤ k) :
    (letterPermutation K A k).invariants = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro v hv
  apply Subtype.ext
  funext w
  change v.val w = 0
  by_cases hw : Injective w
  · let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro he
      have h := congrArg Fin.val he
      change 0 = 1 at h
      omega
    let s := Equiv.swap (w i) (w j)
    let t := Equiv.swap i j
    have hs : s.symm ∘ w = permuteWord t w := by
      funext p
      rw [Function.comp_apply, permuteWord_apply]
      dsimp only [s, t]
      rw [Equiv.symm_swap, Equiv.symm_swap]
      by_cases hpi : p = i
      · subst p
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hpj : p = j
        · subst p
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hpi hpj,
            Equiv.swap_apply_of_ne_of_ne (fun h => hpi (hw h)) (fun h => hpj (hw h))]
    have hf := letterInvariants_word_eq k ⟨v, hv⟩ s w
    change v.val (s.symm ∘ w) = v.val w at hf
    rw [hs] at hf
    have ha := (mem_twistedWords _ _).mp v.property t w
    have ht : (signCharacter K (Fin k) t : K) = -1 := signCharacter_swap_val hij
    rw [ht, neg_one_mul, hf] at ha
    have hz : (2 : K) * v.val w = 0 := by linear_combination ha
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · exact alternating_apply_eq_zero v w hw

theorem letterInvariant_finrank_large (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank K (letterPermutation K A k).invariants = 0 := by
  rw [letterInvariant_eq_bot k hk, finrank_bot]

end
end OddTwin.Certs.SchurWeyl
