module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Finite permutation-tensor model for the Schur–Weyl computation

Signed and unsigned word coordinates are transported to bases indexed by
subsets and weak compositions.
-/

public section

open Equiv
open scoped TensorProduct
open Function

namespace OddTwin.Certs.SchurWeyl

noncomputable section

/-- The action on words induced by permuting the tensor positions. -/
def permuteWord {I A : Type*} (s : Perm I) (w : I → A) : I → A :=
  w ∘ s.symm

@[simp] theorem permuteWord_one {I A : Type*} (w : I → A) :
    permuteWord (1 : Perm I) w = w := by rfl

theorem permuteWord_mul {I A : Type*} (s t : Perm I) (w : I → A) :
    permuteWord (s * t) w = permuteWord s (permuteWord t w) := by rfl

theorem permuteWord_apply {I A : Type*} (s : Perm I) (w : I → A) (i : I) :
    permuteWord s w i = w (s.symm i) := by rfl

/-- The two-block permutation inclusion, using a disjoint union of slots. -/
def twoBlockHom (I J : Type*) : Perm I × Perm J →* Perm (I ⊕ J) where
  toFun st := sumCongr st.1 st.2
  map_one' := by ext x; cases x <;> rfl
  map_mul' s t := by ext x; cases x <;> rfl

theorem twoBlockHom_eq_sumCongrHom (I J : Type*) :
    twoBlockHom I J = Perm.sumCongrHom I J := by rfl

theorem twoBlockHom_apply_inr {I J : Type*} (s : Perm I) (t : Perm J) (j : J) :
    twoBlockHom I J (s, t) (Sum.inr j) = Sum.inr (t j) := by rfl

theorem permuteWord_twoBlock {I J A : Type*} (s : Perm I) (t : Perm J) (u : I → A) (w : J → A) :
    permuteWord (twoBlockHom I J (s, t)) (Sum.elim u w) =
      Sum.elim (permuteWord s u) (permuteWord t w) := by
  funext i
  cases i <;> rfl

theorem twoBlockHom_symm {I J : Type*} (s : Perm I) (t : Perm J) :
    (twoBlockHom I J (s, t)).symm = twoBlockHom I J (s.symm, t.symm) := by rfl

/-- The ambient sign character restricts to the product of the block signs. -/
theorem sign_twoBlock {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (s : Perm I) (t : Perm J) :
    Perm.sign (twoBlockHom I J (s, t)) = Perm.sign s * Perm.sign t :=
  Perm.sign_sumCongr s t

/-- The permutation sign, transported to the units of the coefficient field. -/
def signCharacter (K I : Type*) [Field K] [Fintype I] [DecidableEq I] : Perm I →* Kˣ :=
  (Units.map (Int.castRingHom K).toMonoidHom).comp Perm.sign

section Sign
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem signCharacter_symm (s : Perm I) :
    signCharacter K I s.symm = signCharacter K I s := by
  simp [signCharacter]

theorem signCharacter_twoBlock [Fintype J] [DecidableEq J] (s : Perm I) (t : Perm J) :
    signCharacter K (I ⊕ J) (twoBlockHom I J (s, t)) =
      signCharacter K I s * signCharacter K J t := by
  simp only [signCharacter, MonoidHom.comp_apply, sign_twoBlock, map_mul]

theorem signCharacter_permCongr [Fintype J] [DecidableEq J] (e : I ≃ J) (s : Perm I) :
    signCharacter K J (e.permCongr s) = signCharacter K I s := by
  simp [signCharacter]

theorem signCharacter_mul_self (s : Perm I) :
    (signCharacter K I s : K) * (signCharacter K I s : K) = 1 := by
  change (Int.castRingHom K) (Perm.sign s : ℤ) * (Int.castRingHom K) (Perm.sign s : ℤ) = 1
  rw [← map_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, map_one]

end Sign

section WordEigenspaces

variable {K I A : Type*} [Field K]

/-- Coordinate functions transforming under the specified character of the permutation group. -/
def twistedWords (χ : Perm I →* Kˣ) : Submodule K ((I → A) → K) where
  carrier := {v | ∀ s w, v (permuteWord s w) = (χ s : K) * v w}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv s w
    change u (permuteWord s w) + v (permuteWord s w) = (χ s : K) * (u w + v w)
    rw [hu s w, hv s w, mul_add]
  smul_mem' := by
    intro c v hv s w
    change c * v (permuteWord s w) = (χ s : K) * (c * v w)
    rw [hv s w]
    ring

theorem mem_twistedWords (χ : Perm I →* Kˣ) (v : (I → A) → K) :
    v ∈ twistedWords χ ↔ ∀ s w, v (permuteWord s w) = (χ s : K) * v w := by rfl

end WordEigenspaces

section Content
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

/-- Multiplicity of a letter in a finite word. -/
def content (w : I → A) (a : A) : ℕ :=
  Fintype.card {i : I // w i = a}

theorem sum_content (w : I → A) : ∑ a, content w a = Fintype.card I := by
  change (∑ a, Fintype.card {i : I // w i = a}) = _
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv w)

omit [Fintype A] in
theorem content_permuteWord (s : Perm I) (w : I → A) :
    content (permuteWord s w) = content w := by
  funext a
  exact Fintype.card_congr (s.symm.subtypeEquiv (fun _ => Iff.rfl))

omit [Fintype A] in
/-- Two words are in the same permutation orbit if and only if their contents coincide. -/
theorem same_content_iff (v w : I → A) :
    content v = content w ↔ ∃ s : Perm I, permuteWord s v = w := by
  constructor
  · intro h
    let e (a : A) : {i : I // v i = a} ≃ {i : I // w i = a} :=
      Fintype.equivOfCardEq (congrFun h a)
    refine ⟨Equiv.ofFiberEquiv e, ?_⟩
    funext i
    change v ((Equiv.ofFiberEquiv e).symm i) = w i
    have hi := Equiv.ofFiberEquiv_map e ((Equiv.ofFiberEquiv e).symm i)
    rw [Equiv.apply_symm_apply] at hi
    exact hi.symm
  · rintro ⟨s, rfl⟩
    exact (content_permuteWord s v).symm

end Content

/-- Weak compositions indexed by a finite alphabet. -/
abbrev WeakContent (A : Type*) [Fintype A] (k : ℕ) :=
  {m : A → ℕ // ∑ a, m a = k}

section SymmetricBasis

variable {K A : Type*} [Field K] [Fintype A] [DecidableEq A]

/-- The weak composition of the letters of a word. -/
def wordContent {k : ℕ} (w : Fin k → A) : WeakContent A k :=
  ⟨content w, (sum_content w).trans (Fintype.card_fin k)⟩

private def contentSlots {k : ℕ} (m : WeakContent A k) : Fin k ≃ Σ a : A, Fin (m.val a) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using m.property.symm)

/-- A word with the specified weak composition. -/
def contentWord {k : ℕ} (m : WeakContent A k) : Fin k → A :=
  fun i => (contentSlots m i).1

theorem wordContent_val {k : ℕ} (w : Fin k → A) :
    (wordContent w).val = content w := by rfl

theorem wordContent_permuteWord {k : ℕ} (s : Perm (Fin k)) (w : Fin k → A) :
    wordContent (permuteWord s w) = wordContent w :=
  Subtype.ext (content_permuteWord s w)

theorem wordContent_contentWord {k : ℕ} (m : WeakContent A k) :
    wordContent (contentWord m) = m := by
  apply Subtype.ext
  funext a
  change Fintype.card {i : Fin k // contentWord m i = a} = m.val a
  let e : {i : Fin k // contentWord m i = a} ≃ Fin (m.val a) :=
    ((contentSlots m).subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype a)
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- The basis coordinates of a symmetric tensor are its values on the weak compositions. -/
def symmetricCoordinates (k : ℕ) :
    twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ) ≃ₗ[K] (WeakContent A k → K) where
  toFun v m := v.val (contentWord m)
  invFun f := ⟨fun w => f (wordContent w), by
    rw [mem_twistedWords]
    intro s w
    simp [wordContent_permuteWord]⟩
  left_inv v := by
    apply Subtype.ext
    funext w
    change v.val (contentWord (wordContent w)) = v.val w
    have hc := congrArg Subtype.val (wordContent_contentWord (wordContent w))
    obtain ⟨s, hs⟩ := (same_content_iff (contentWord (wordContent w)) w).mp hc
    have hv := (mem_twistedWords _ _).mp v.property s (contentWord (wordContent w))
    simpa only [hs, MonoidHom.one_apply, Units.val_one, one_mul] using hv.symm
  right_inv f := by
    funext m
    change f (wordContent (contentWord m)) = f m
    rw [wordContent_contentWord]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SymmetricBasis

/-- Subsets with a specified cardinality index alternating coordinates. -/
abbrev ExteriorIndex (A : Type*) (k : ℕ) := {s : Finset A // s.card = k}

section AlternatingBasis

variable {K A : Type*} [Field K] [CharZero K] [LinearOrder A]

/-- The increasing word enumerating the given subset. -/
def exteriorWord {k : ℕ} (s : ExteriorIndex A k) : Fin k → A :=
  fun i => (s.val.orderIsoOfFin s.property i).val

theorem exteriorWord_apply {k : ℕ} (s : ExteriorIndex A k) (i : Fin k) :
    exteriorWord s i = (s.val.orderIsoOfFin s.property i).val := by rfl

theorem exteriorWord_injective {k : ℕ} (s : ExteriorIndex A k) :
    Injective (exteriorWord s) :=
  Subtype.val_injective.comp (s.val.orderIsoOfFin s.property).injective

theorem exteriorWord_range {k : ℕ} (s : ExteriorIndex A k) :
    Set.range (exteriorWord s) = (s.val : Set A) := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact (s.val.orderIsoOfFin s.property i).property
  · intro ha
    let b : s.val := ⟨a, ha⟩
    exact ⟨(s.val.orderIsoOfFin s.property).symm b,
      congrArg Subtype.val ((s.val.orderIsoOfFin s.property).apply_symm_apply b)⟩

omit [Field K] [CharZero K] [LinearOrder A] in
theorem permuteWord_range {I B : Type*} (s : Perm I) (w : I → B) :
    Set.range (permuteWord s w) = Set.range w := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨s.symm i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨s i, by simp [permuteWord]⟩

private theorem permuteWord_inj {I A : Type*} {w : I → A} (hw : Injective w)
    {s t : Perm I} (h : permuteWord s w = permuteWord t w) : s = t := by
  have hs : s.symm = t.symm := Equiv.ext (fun i => hw (congrFun h i))
  exact congrArg Equiv.symm hs

theorem permuteWord_for_inj_range {I A : Type*} {u w : I → A}
    (hu : Injective u) (hw : Injective w) (h : Set.range u = Set.range w) :
    ∃ s : Perm I, permuteWord s u = w := by
  let e : Set.range u ≃ Set.range w :=
    (Equiv.refl A).subtypeEquiv (fun a => by
      change a ∈ Set.range u ↔ a ∈ Set.range w
      rw [h])
  let s : Perm I := (Equiv.ofInjective u hu).trans (e.trans (Equiv.ofInjective w hw).symm)
  have hs (i : I) : w (s i) = u i :=
    Equiv.apply_ofInjective_symm hw (e (Equiv.ofInjective u hu i))
  refine ⟨s, ?_⟩
  funext i
  have hi := hs (s.symm i)
  rw [Equiv.apply_symm_apply] at hi
  exact hi.symm

private def wordSupport {k : ℕ} (w : Fin k → A) (hw : Injective w) : ExteriorIndex A k :=
  ⟨Finset.univ.image w, by rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]⟩

private theorem wordSupport_range {k : ℕ} (w : Fin k → A) (hw : Injective w) :
    ((wordSupport w hw).val : Set A) = Set.range w := by
  ext a
  simp [wordSupport, Set.mem_range]

private theorem wordSupport_exteriorWord {k : ℕ} (s : ExteriorIndex A k) :
    wordSupport (exteriorWord s) (exteriorWord_injective s) = s := by
  apply Subtype.ext
  apply Finset.coe_injective
  rw [wordSupport_range, exteriorWord_range]

private theorem wordSupport_permute {k : ℕ} (t : Perm (Fin k)) (w : Fin k → A) (hw : Injective w) :
    wordSupport (permuteWord t w) (hw.comp t.symm.injective) = wordSupport w hw := by
  apply Subtype.ext
  apply Finset.coe_injective
  exact (wordSupport_range (permuteWord t w) (hw.comp t.symm.injective)).trans
    ((permuteWord_range t w).trans (wordSupport_range w hw).symm)

private theorem orientation_exists {k : ℕ} (w : Fin k → A) (hw : Injective w) :
    ∃ s : Perm (Fin k), permuteWord s (exteriorWord (wordSupport w hw)) = w :=
  permuteWord_for_inj_range (exteriorWord_injective _) hw
    ((exteriorWord_range _).trans (wordSupport_range w hw))

private def orientation {k : ℕ} (w : Fin k → A) (hw : Injective w) : Perm (Fin k) :=
  (orientation_exists w hw).choose

private theorem orientation_spec {k : ℕ} (w : Fin k → A) (hw : Injective w) :
    permuteWord (orientation w hw) (exteriorWord (wordSupport w hw)) = w :=
  (orientation_exists w hw).choose_spec

omit [CharZero K] in
private theorem signCharacter_swap {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (h : i ≠ j) : (signCharacter K I (Equiv.swap i j) : K) = -1 := by
  change (Int.castRingHom K) (Perm.sign (Equiv.swap i j) : ℤ) = -1
  rw [Perm.sign_swap h]
  simp

omit [CharZero K] in
theorem signCharacter_swap_val {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (h : i ≠ j) : (signCharacter K I (Equiv.swap i j) : K) = -1 :=
  signCharacter_swap h

omit [LinearOrder A] in
/-- An alternating coordinate with repeated letters is zero. -/
theorem alternating_apply_eq_zero {k : ℕ}
    (v : twistedWords (A := A) (signCharacter K (Fin k))) (w : Fin k → A)
    (hw : ¬ Injective w) : v.val w = 0 := by
  classical
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hw
  have hfix : permuteWord (Equiv.swap i j) w = w := by
    funext p
    simp only [permuteWord_apply, Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · subst p; exact hij.symm
    · subst p; exact hij
    · rfl
  have hv := (mem_twistedWords _ _).mp v.property (Equiv.swap i j) w
  rw [hfix, signCharacter_swap hne, neg_one_mul] at hv
  have hz : (2 : K) * v.val w = 0 := by linear_combination hv
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private def extendAlternating {k : ℕ} (f : ExteriorIndex A k → K) (w : Fin k → A) : K :=
  if h : Injective w then (signCharacter K (Fin k) (orientation w h) : K) * f (wordSupport w h) else 0

omit [CharZero K] in
private theorem extendAlternating_equivariant {k : ℕ} (f : ExteriorIndex A k → K) :
    extendAlternating f ∈ twistedWords (A := A) (signCharacter K (Fin k)) := by
  classical
  rw [mem_twistedWords]
  intro t w
  unfold extendAlternating
  by_cases hw : Injective w
  · have htw : Injective (permuteWord t w) := hw.comp t.symm.injective
    rw [dite_eq_left htw, dite_eq_left hw]
    have hs := wordSupport_permute t w hw
    have ho : orientation (permuteWord t w) htw = t * orientation w hw := by
      apply permuteWord_inj (exteriorWord_injective (wordSupport (permuteWord t w) htw))
      rw [orientation_spec, permuteWord_mul, hs, orientation_spec]
    rw [ho, hs, map_mul, Units.val_mul, mul_assoc]
  · have htw : ¬ Injective (permuteWord t w) := by
      intro h
      apply hw
      have he : (permuteWord t w) ∘ t = w := by funext i; simp [permuteWord]
      rw [← he]
      exact h.comp t.injective
    rw [dite_eq_right htw, dite_eq_right hw, mul_zero]

omit [CharZero K] in
private theorem extendAlternating_exteriorWord {k : ℕ} (f : ExteriorIndex A k → K)
    (s : ExteriorIndex A k) : extendAlternating f (exteriorWord s) = f s := by
  unfold extendAlternating
  rw [dite_eq_left (exteriorWord_injective s)]
  have hs := wordSupport_exteriorWord s
  have ho : orientation (exteriorWord s) (exteriorWord_injective s) = 1 := by
    apply permuteWord_inj (exteriorWord_injective (wordSupport (exteriorWord s) (exteriorWord_injective s)))
    rw [orientation_spec, permuteWord_one, hs]
  rw [ho, hs, map_one, Units.val_one, one_mul]

/-- Alternating functions on words are determined by values on increasing words. -/
def alternatingCoordinates (k : ℕ) :
    twistedWords (A := A) (signCharacter K (Fin k)) ≃ₗ[K] (ExteriorIndex A k → K) where
  toFun v s := v.val (exteriorWord s)
  invFun f := ⟨extendAlternating f, extendAlternating_equivariant f⟩
  left_inv v := by
    classical
    apply Subtype.ext
    funext w
    change extendAlternating (fun s => v.val (exteriorWord s)) w = v.val w
    unfold extendAlternating
    by_cases hw : Injective w
    · rw [dite_eq_left hw]
      have hv := (mem_twistedWords _ _).mp v.property
        (orientation w hw) (exteriorWord (wordSupport w hw))
      rw [orientation_spec] at hv
      exact hv.symm
    · rw [dite_eq_right hw, alternating_apply_eq_zero v w hw]
  right_inv f := funext (extendAlternating_exteriorWord f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem alternatingCoordinates_apply (k : ℕ)
    (v : twistedWords (A := A) (signCharacter K (Fin k))) (s : ExteriorIndex A k) :
    alternatingCoordinates k v s = v.val (exteriorWord s) := by rfl

/-- The alternating coordinate vector normalized to one on its increasing word. -/
def exteriorVector {k : ℕ} (s : ExteriorIndex A k) :
    twistedWords (A := A) (signCharacter K (Fin k)) :=
  (alternatingCoordinates k).symm (Pi.single s 1)

theorem exteriorVector_apply_exteriorWord {k : ℕ} (s t : ExteriorIndex A k) :
    (exteriorVector (K := K) s).val (exteriorWord t) = (Pi.single s (1 : K) : ExteriorIndex A k → K) t := by
  rw [← alternatingCoordinates_apply, exteriorVector, LinearEquiv.apply_symm_apply]

theorem alternatingCoordinates_symm_single (k : ℕ) (s : ExteriorIndex A k) :
    (alternatingCoordinates (K := K) k).symm (Pi.single s 1) = exteriorVector s := by rfl

end AlternatingBasis

section TensorBridge

variable {K I A : Type*} [Field K] [Fintype I] [Fintype A]

/-- Coefficient coordinates in the actual finite tensor power, using the
tensor products of the standard coordinate vectors. -/
def tensorCoordinates : (⨂[K] _ : I, A → K) ≃ₗ[K] ((I → A) → K) :=
  (Basis.piTensorProduct (fun _ : I => Pi.basisFun K A)).equivFun

theorem tensorCoordinates_tprod (v : I → A → K) (w : I → A) :
    tensorCoordinates (PiTensorProduct.tprod K v) w = ∏ i, v i (w i) := by
  simp [tensorCoordinates, Module.Basis.equivFun_apply,
    Basis.piTensorProduct_repr_tprod_apply]

/-- Permuting tensor factors transports to inverse reindexing of the word
coordinates. -/
theorem tensorCoordinates_reindex (s : Perm I) (x : ⨂[K] _ : I, A → K) (w : I → A) :
    tensorCoordinates (PiTensorProduct.reindex K (fun _ : I => A → K) s x) w =
      tensorCoordinates x (permuteWord s.symm w) := by
  let ev (w : I → A) : ((I → A) → K) →ₗ[K] K := LinearMap.proj w
  have h :
      (ev w).comp (tensorCoordinates.toLinearMap.comp
        (PiTensorProduct.reindex K (fun _ : I => A → K) s).toLinearMap) =
      (ev (permuteWord s.symm w)).comp tensorCoordinates.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change tensorCoordinates
        (PiTensorProduct.reindex K (fun _ : I => A → K) s (PiTensorProduct.tprod K v)) w =
      tensorCoordinates (PiTensorProduct.tprod K v) (permuteWord s.symm w)
    rw [PiTensorProduct.reindex_tprod, tensorCoordinates_tprod, tensorCoordinates_tprod]
    apply Fintype.prod_equiv s.symm
    intro i
    simp [permuteWord]
  exact DFunLike.congr_fun h x

end TensorBridge

section WeightCharacters

variable {K I A : Type*} [Field K] [Fintype I]

/-- Diagonal weight of a tensor basis word. -/
def wordWeight (lam : A → K) (w : I → A) : K :=
  ∏ i, lam (w i)

theorem wordWeight_eq_prod (lam : A → K) (w : I → A) :
    wordWeight lam w = ∏ i, lam (w i) := by rfl

/-- Diagonal weights multiply under concatenation of disjoint blocks. -/
theorem wordWeight_sumElim {J : Type*} [Fintype J]
    (lam : A → K) (u : I → A) (v : J → A) :
    wordWeight lam (Sum.elim u v) = wordWeight lam u * wordWeight lam v := by
  rw [wordWeight, wordWeight, wordWeight, Fintype.prod_sum_type]
  rfl

theorem wordWeight_permuteWord (lam : A → K) (s : Perm I) (w : I → A) :
    wordWeight lam (permuteWord s w) = wordWeight lam w := by
  apply Fintype.prod_equiv s.symm
  intro i
  rfl

/-- The tensor diagonal operator restricted to an eigenspace of the slot permutations. -/
def twistedDiagonal (χ : Perm I →* Kˣ) (lam : A → K) :
    Module.End K (twistedWords (A := A) χ) where
  toFun v := ⟨fun w => wordWeight lam w * v.val w, by
    rw [mem_twistedWords]
    intro s w
    rw [wordWeight_permuteWord, (mem_twistedWords _ _).mp v.property]
    ring⟩
  map_add' v u := by
    apply Subtype.ext
    funext w
    exact mul_add _ _ _
  map_smul' b v := by
    apply Subtype.ext
    funext w
    change wordWeight lam w * (b * v.val w) = b * (wordWeight lam w * v.val w)
    ring

variable [Fintype A] [DecidableEq A]

/-- Weight of the word in terms of its letter multiplicities. -/
theorem wordWeight_content (lam : A → K) (w : I → A) :
    wordWeight lam w = ∏ a, lam a ^ content w a := by
  calc
    _ = ∏ x : Σ a : A, {i : I // w i = a}, lam (w x.2.val) :=
      (Fintype.prod_equiv (Equiv.sigmaFiberEquiv w) _ _ fun _ => rfl).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro a _
      calc
        _ = ∏ _x : {i : I // w i = a}, lam a :=
          Finset.prod_congr rfl (fun x _ => congrArg lam x.property)
        _ = _ := by simp only [Finset.prod_const, Finset.card_univ, content]

instance weakContentFinite (k : ℕ) : Finite (WeakContent A k) :=
  Finite.of_surjective wordContent (fun m => ⟨contentWord m, wordContent_contentWord m⟩)

noncomputable instance weakContentFintype (k : ℕ) : Fintype (WeakContent A k) :=
  Fintype.ofFinite _

/-- Each weak-composition coordinate is an eigenline for diagonal
coefficient-space operators. -/
theorem symmetric_diagonal_apply (k : ℕ) (lam : A → K)
    (v : twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ)) (m : WeakContent A k) :
    symmetricCoordinates k (twistedDiagonal _ lam v) m =
      (∏ a, lam a ^ m.val a) * symmetricCoordinates k v m := by
  change wordWeight lam (contentWord m) * v.val (contentWord m) = _
  have h := congrArg Subtype.val (wordContent_contentWord m)
  rw [wordWeight_content]
  change content (contentWord m) = m.val at h
  simp only [h]
  rfl

private theorem trace_diagonalFun {J : Type*} [Fintype J] [DecidableEq J]
    (w : J → K) (f : Module.End K (J → K))
    (hf : ∀ v j, f v j = w j * v j) :
    LinearMap.trace K (J → K) f = ∑ j, w j := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K J), Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  simp [hf]

/-- Trace formula for the symmetric block. -/
theorem symmetric_trace (k : ℕ) (lam : A → K) :
    LinearMap.trace K (twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ))
      (twistedDiagonal _ lam) = ∑ m : WeakContent A k, ∏ a, lam a ^ m.val a := by
  classical
  rw [← LinearMap.trace_conj' _ (symmetricCoordinates k)]
  apply trace_diagonalFun
  intro v m
  rw [LinearEquiv.conj_apply]
  change symmetricCoordinates k (twistedDiagonal _ lam ((symmetricCoordinates k).symm v)) m = _
  rw [symmetric_diagonal_apply, LinearEquiv.apply_symm_apply]

omit [Fintype A] [DecidableEq A] in
theorem wordWeight_exteriorWord [LinearOrder A] (lam : A → K) {k : ℕ}
    (s : ExteriorIndex A k) :
    wordWeight lam (exteriorWord s) = ∏ a ∈ s.val, lam a := by
  rw [wordWeight, ← Finset.prod_coe_sort s.val lam]
  exact Fintype.prod_equiv (s.val.orderIsoOfFin s.property).toEquiv _ _ (fun _ => rfl)

section AlternatingWeights

variable [CharZero K] [LinearOrder A]

omit [DecidableEq A] [Fintype A] in
/-- Each subset coordinate is an eigenline, with the product of its
distinct letter weights. -/
theorem alternating_diagonal_apply (k : ℕ) (lam : A → K)
    (v : twistedWords (A := A) (signCharacter K (Fin k))) (s : ExteriorIndex A k) :
    alternatingCoordinates k (twistedDiagonal _ lam v) s =
      (∏ a ∈ s.val, lam a) * alternatingCoordinates k v s := by
  rw [alternatingCoordinates_apply, alternatingCoordinates_apply]
  change wordWeight lam (exteriorWord s) * v.val (exteriorWord s) = _
  rw [wordWeight_exteriorWord]

/-- Trace formula for the alternating block. -/
theorem alternating_trace (k : ℕ) (lam : A → K) :
    LinearMap.trace K (twistedWords (A := A) (signCharacter K (Fin k)))
      (twistedDiagonal _ lam) = ∑ s : ExteriorIndex A k, ∏ a ∈ s.val, lam a := by
  classical
  rw [← LinearMap.trace_conj' _ (alternatingCoordinates k)]
  apply trace_diagonalFun
  intro v s
  rw [LinearEquiv.conj_apply]
  change alternatingCoordinates k (twistedDiagonal _ lam ((alternatingCoordinates k).symm v)) s = _
  rw [alternating_diagonal_apply, LinearEquiv.apply_symm_apply]

end AlternatingWeights
end WeightCharacters

/-- The product of the ambient and inducing signs is sign on only the first block. -/
theorem sign_twist_twoBlock {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (s : Perm I) (t : Perm J) :
    (signCharacter K (I ⊕ J) (twoBlockHom I J (s, t)) : K) *
      (signCharacter K J t : K) = (signCharacter K I s : K) := by
  rw [signCharacter_twoBlock, Units.val_mul, mul_assoc, signCharacter_mul_self, mul_one]

/-- The character of the alternating block tensored with the symmetric block. -/
theorem twoBlock_tensor_trace {K A : Type*} [Field K] [CharZero K] [Fintype A]
    [DecidableEq A] [LinearOrder A] (d k : ℕ) (lam : A → K) :
    LinearMap.trace K
      (twistedWords (A := A) (signCharacter K (Fin d)) ⊗[K]
        twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ))
      (TensorProduct.map (twistedDiagonal _ lam) (twistedDiagonal _ lam)) =
    (∑ s : ExteriorIndex A d, ∏ a ∈ s.val, lam a) *
      ∑ m : WeakContent A k, ∏ a, lam a ^ m.val a := by
  rw [LinearMap.trace_tensorProduct', alternating_trace, symmetric_trace]

end
end OddTwin.Certs.SchurWeyl
