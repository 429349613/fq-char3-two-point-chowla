module

public import OddTwin.Certs.SchurWeylReynolds
public import OddTwin.Certs.SchurWeylRemovedWedge

/-!
# Oriented subset vectors and their monomial alphabet action

A word gives a normalized alternating coordinate vector. Its alphabet
action and the sign of a slot reordering are computed explicitly.
An injective word is a unit times the coordinate basis vector of
its underlying subset.
-/

public section

open Equiv Function

namespace OddTwin.Certs.SchurWeyl

noncomputable section

section Raw

variable {K A : Type*} [Field K] [CharZero K] [DecidableEq A]

/-- The normalized signed orbit vector of a word. -/
def orientationVector {k : ℕ} (e : Fin k → A) :
    twistedWords (A := A) (signCharacter K (Fin k)) :=
  (Fintype.card (Perm (Fin k)) : K) •
    ⟨average (signCharacter K (Fin k)) (fun w => if w = e then 1 else 0),
      average_mem _ _⟩

/-- The normalized alternating word vector has a signed permutation
sum as its coefficient. -/
theorem orientationVector_apply {k : ℕ} (e w : Fin k → A) :
    (orientationVector (K := K) e).val w =
      ∑ s : Perm (Fin k),
        if permuteWord s.symm w = e then (signCharacter K (Fin k) s : K) else 0 := by
  change (Fintype.card (Perm (Fin k)) : K) *
    average (signCharacter K (Fin k)) (fun u => if u = e then 1 else 0) w = _
  rw [average_apply, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

/-- If an injective word admits a specified reordering to the
orientation, its coefficient is precisely that permutation sign. -/
theorem orientationVector_apply_of_perm {k : ℕ} (e w : Fin k → A) (hw : Injective w)
    (s : Perm (Fin k)) (hs : permuteWord s.symm w = e) :
    (orientationVector (K := K) e).val w = (signCharacter K (Fin k) s : K) := by
  rw [orientationVector_apply, Finset.sum_eq_single s, ite_eq_left hs]
  · intro t _ hts
    have hn : permuteWord t.symm w ≠ e := by
      intro ht
      apply hts
      apply Equiv.ext
      intro i
      apply hw
      have hx := congrFun (ht.trans hs.symm) i
      simpa only [permuteWord_apply, Equiv.symm_symm] using hx
    rw [ite_eq_right hn]
  · simp

/-- An orientation vector has zero coefficient off its support. -/
theorem orientationVector_apply_of_range_ne {k : ℕ} (e w : Fin k → A)
    (h : Set.range w ≠ Set.range e) : (orientationVector (K := K) e).val w = 0 := by
  rw [orientationVector_apply]
  apply Finset.sum_eq_zero
  intro s _
  have hn (hs : permuteWord s.symm w = e) : False := by
    apply h
    rw [← hs, permuteWord_range]
  rw [ite_eq_right hn]

/-- Alphabet reindexing acts on the underlying oriented word. -/
theorem letterPermutation_orientationVector {k : ℕ} (s : Perm A) (e : Fin k → A) :
    letterPermutation K A k s (orientationVector e) = orientationVector (s ∘ e) := by
  apply Subtype.ext
  funext w
  rw [letterPermutation_apply, orientationVector_apply, orientationVector_apply]
  apply Finset.sum_congr rfl
  intro t _
  have h : permuteWord t.symm (s.symm ∘ w) = e ↔ permuteWord t.symm w = s ∘ e := by
    constructor
    · intro hh
      funext i
      have hv := congrArg s (congrFun hh i)
      simpa only [permuteWord_apply, Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        using hv
    · intro hh
      funext i
      have hv := congrArg s.symm (congrFun hh i)
      simpa only [permuteWord_apply, Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
        using hv
  by_cases hp : permuteWord t.symm (s.symm ∘ w) = e
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hr => hp (h.mpr hr))]

/-- Reordering the orientation multiplies the vector by the slot sign. -/
theorem orientationVector_permuteWord {k : ℕ} (t : Perm (Fin k)) (e : Fin k → A) :
    orientationVector (K := K) (permuteWord t e) =
      (signCharacter K (Fin k) t : K) • orientationVector e := by
  apply Subtype.ext
  funext w
  change (orientationVector (K := K) (permuteWord t e)).val w =
    (signCharacter K (Fin k) t : K) * (orientationVector (K := K) e).val w
  rw [orientationVector_apply, orientationVector_apply, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight t)
  intro s
  change (if permuteWord s.symm w = permuteWord t e then (signCharacter K (Fin k) s : K) else 0) =
    (signCharacter K (Fin k) t : K) *
      (if permuteWord (s * t).symm w = e then (signCharacter K (Fin k) (s * t) : K) else 0)
  have hst : (s * t).symm = t.symm * s.symm := by rfl
  have he : permuteWord s.symm w = permuteWord t e ↔ permuteWord (s * t).symm w = e := by
    constructor
    · intro h
      have hh := congrArg (permuteWord t.symm) h
      rw [← permuteWord_mul, ← permuteWord_mul, ← hst,
        show t.symm * t = 1 from inv_mul_cancel t, permuteWord_one] at hh
      exact hh
    · intro h
      have hh := congrArg (permuteWord t) h
      rw [← permuteWord_mul, hst, ← mul_assoc,
        show t * t.symm = 1 from mul_inv_cancel t, one_mul] at hh
      exact hh
  have hv : (signCharacter K (Fin k) t : K) * (signCharacter K (Fin k) (s * t) : K) =
      (signCharacter K (Fin k) s : K) := by
    rw [map_mul, Units.val_mul, mul_left_comm, signCharacter_mul_self, mul_one]
  by_cases hs : permuteWord s.symm w = permuteWord t e
  · rw [ite_eq_left hs, ite_eq_left (he.mp hs), hv]
  · rw [ite_eq_right hs, ite_eq_right (fun hr => hs (he.mpr hr)), mul_zero]

/-- The subset of alphabet letters of an injective word. -/
def orientationSupport {k : ℕ} (e : Fin k → A) (he : Injective e) : ExteriorIndex A k :=
  ⟨Finset.univ.image e, by rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]⟩

theorem orientationSupport_range {k : ℕ} (e : Fin k → A) (he : Injective e) :
    ((orientationSupport e he).val : Set A) = Set.range e := by
  ext a
  simp [orientationSupport, Set.mem_range]

end Raw

section Basis

variable {K A : Type*} [Field K] [CharZero K] [Fintype A] [LinearOrder A]

/-- The coordinate basis underlying the oriented subset construction. -/
def orientationBasis (K A : Type*) [Field K] [CharZero K] [Fintype A] [LinearOrder A] (k : ℕ) :
    Module.Basis (ExteriorIndex A k) K (twistedWords (A := A) (signCharacter K (Fin k))) :=
  (Pi.basisFun K (ExteriorIndex A k)).map (alternatingCoordinates k).symm

theorem orientationBasis_apply {k : ℕ} (s : ExteriorIndex A k) :
    orientationBasis K A k s = exteriorVector s := by
  rw [orientationBasis, Module.Basis.map_apply, Pi.basisFun_apply, alternatingCoordinates_symm_single]

omit [Fintype A] in
private theorem orientation_perm_exists {k : ℕ} (e : Fin k → A) (he : Injective e) :
    ∃ s : Perm (Fin k), permuteWord s (exteriorWord (orientationSupport e he)) = e :=
  permuteWord_for_inj_range (exteriorWord_injective _) he
    ((exteriorWord_range _).trans (orientationSupport_range e he))

/-- The unit comparing an injective orientation with the increasing
orientation of its support. -/
def orientationUnit {k : ℕ} (e : Fin k → A) (he : Injective e) : Kˣ :=
  signCharacter K (Fin k) (orientation_perm_exists e he).choose.symm

/-- An injective oriented word is its subset basis vector times the
nonzero unit of its orientation. -/
theorem orientationVector_eq_basis {k : ℕ} (e : Fin k → A) (he : Injective e) :
    orientationVector (K := K) e = (orientationUnit (K := K) e he : K) •
      orientationBasis K A k (orientationSupport e he) := by
  classical
  let S := orientationSupport e he
  change orientationVector (K := K) e = (orientationUnit (K := K) e he : K) • orientationBasis K A k S
  apply (alternatingCoordinates k).injective
  rw [map_smul, orientationBasis_apply, ← alternatingCoordinates_symm_single,
    LinearEquiv.apply_symm_apply]
  funext T
  rw [alternatingCoordinates_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hT : T = S
  · subst T
    rw [ite_eq_left rfl, mul_one]
    let t := (orientation_perm_exists e he).choose
    have ht : permuteWord t (exteriorWord S) = e := (orientation_perm_exists e he).choose_spec
    have ht' : permuteWord t.symm.symm (exteriorWord S) = e := by rw [Equiv.symm_symm, ht]
    exact orientationVector_apply_of_perm e (exteriorWord S) (exteriorWord_injective S) t.symm ht'
  · have hn : Set.range (exteriorWord T) ≠ Set.range e := by
      intro h
      rw [exteriorWord_range, ← orientationSupport_range e he] at h
      exact hT (Subtype.ext (Finset.coe_injective h))
    rw [ite_eq_right hT, mul_zero, orientationVector_apply_of_range_ne e _ hn]

end Basis

end
end OddTwin.Certs.SchurWeyl
