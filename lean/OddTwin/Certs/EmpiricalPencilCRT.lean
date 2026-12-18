module

public import OddTwin.Certs.EmpiricalPencilMoment
import Mathlib.Tactic

/-! Canonical residue and difference-mask descriptions for the coprime
part of the genuine fixed-shift signed covariance. The accepted difference
classes are counted exactly before imposing the rough source restrictions.
No average over the empirical shift is taken. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PencilCRT

open Polynomial Finset OddTwin MinimalPrimeStrip MarkEnergy PencilMoment
open scoped BigOperators Classical

noncomputable section

variable (F : Type*) [Field F]

/-- Canonical residue for two prescribed polynomial residues. Existence
uses Bézout; the choice of Bézout coefficients does not affect this
degree-bounded representative. -/
def crtCandidate (A B a b : F[X]) (hcop : IsCoprime A B) : F[X] :=
  (Classical.choose (crt_two hcop a b)) %ₘ (A*B)

theorem crtCandidate_spec (A B a b : F[X]) (hcop : IsCoprime A B) (u : F[X]) :
    (A ∣ u-a) ∧ (B ∣ u-b) ↔ A*B ∣ u-crtCandidate F A B a b hcop := by
  let r := Classical.choose (crt_two hcop a b)
  have hr := Classical.choose_spec (crt_two hcop a b) u
  have hd := dvd_modByMonic_sub r (A*B)
  rw [hr]
  constructor
  · intro h
    change A*B ∣ u-r %ₘ (A*B)
    convert dvd_sub h hd using 1; ring
  · intro h
    change A*B ∣ u-r %ₘ (A*B) at h
    convert dvd_add h hd using 1; ring

theorem crtCandidate_degree (A B a b : F[X]) (hcop : IsCoprime A B)
    (hA : A.Monic) (hB : B.Monic) :
    (crtCandidate F A B a b hcop).degree < (A*B).degree :=
  degree_modByMonic_lt _ (hA.mul hB)

/-- In the strict product-degree window a polynomial of lower degree
can satisfy the two congruences only by being the CRT representative. -/
theorem high_crt_candidate_iff (A B a b u : F[X]) (hcop : IsCoprime A B)
    (hA : A.Monic) (hB : B.Monic) (hu : u.degree < (A*B).degree) :
    (A ∣ u-a) ∧ (B ∣ u-b) ↔ u=crtCandidate F A B a b hcop := by
  rw [crtCandidate_spec F A B a b hcop u]
  constructor
  · intro h
    have he := Polynomial.modByMonic_eq_of_dvd_sub (hA.mul hB) h
    rw [(modByMonic_eq_self_iff (hA.mul hB)).2 hu,
      (modByMonic_eq_self_iff (hA.mul hB)).2 (crtCandidate_degree F A B a b hcop hA hB)] at he
    exact he
  · intro h
    rw [h,sub_self]
    exact dvd_zero _

/-- In the fixed-h difference parametrization, the first right product
is 0 modulo D₁, and the second is the first plus K. -/
def rightCandidate (D₁ D₂ K : F[X]) (hcop : IsCoprime D₁ D₂) : F[X] :=
  crtCandidate F D₁ D₂ 0 (-K) hcop

theorem rightCandidate_dvd (D₁ D₂ K : F[X]) (hcop : IsCoprime D₁ D₂) :
    (D₁ ∣ rightCandidate F D₁ D₂ K hcop) ∧
      (D₂ ∣ rightCandidate F D₁ D₂ K hcop+K) := by
  let r := crtCandidate F D₁ D₂ 0 (-K) hcop
  have hd : D₁*D₂ ∣ r-r := by rw [sub_self]; exact dvd_zero _
  have h := (crtCandidate_spec F D₁ D₂ 0 (-K) hcop r).2 hd
  simpa only [rightCandidate,sub_zero,sub_neg_eq_add,r] using h

/-- Both right products lie in the same monic degree-n box. This
characterizes the unique first polynomial compatible with their
prescribed difference and coprime right divisors. -/
theorem high_right_candidate_iff (n : ℕ) (D₁ D₂ K : F[X]) (Y : M F n)
    (hcop : IsCoprime D₁ D₂) (hD₁ : D₁.Monic) (hD₂ : D₂.Monic)
    (hdeg : n < (D₁*D₂).natDegree) :
    (D₁ ∣ Y.val) ∧ (D₂ ∣ Y.val+K) ↔ Y.val=rightCandidate F D₁ D₂ K hcop := by
  have h : Y.val.degree < (D₁*D₂).degree := by
    rw [degree_eq_natDegree Y.2.1.ne_zero,Y.2.2,degree_eq_natDegree (hD₁.mul hD₂).ne_zero]
    exact_mod_cast hdeg
  simpa only [rightCandidate,sub_zero,sub_neg_eq_add] using
    high_crt_candidate_iff F D₁ D₂ 0 (-K) Y.val hcop hD₁ hD₂ h

/-- In the high-degree window the acceptance test requires the top
R−n−1 slots to vanish and the degree-n coefficient to be one.
The higher slots ≥R vanish automatically for a canonical residue. -/
theorem right_candidate_monability_iff (n : ℕ) (D₁ D₂ K : F[X])
    (hcop : IsCoprime D₁ D₂) (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) :
    let r := rightCandidate F D₁ D₂ K hcop
    r ∈ M F n ↔ r.coeff n=1 ∧
      ∀ k, n<k → k<(D₁*D₂).natDegree → r.coeff k=0 := by
  let r := rightCandidate F D₁ D₂ K hcop
  have hR : r.degree < (D₁*D₂).degree := crtCandidate_degree F D₁ D₂ 0 (-K) hcop hD₁ hD₂
  rw [degree_eq_natDegree (hD₁.mul hD₂).ne_zero] at hR
  change r ∈ M F n ↔ r.coeff n=1 ∧ ∀ k, n<k → k<(D₁*D₂).natDegree → r.coeff k=0
  rw [mem_M_iff_sub_X_pow_mem_V,Polynomial.mem_degreeLT,Polynomial.degree_lt_iff_coeff_zero]
  constructor
  · intro h
    refine ⟨?_,fun k hk _ => ?_⟩
    · have he := h n le_rfl
      exact sub_eq_zero.mp (by simpa [coeff_X_pow] using he)
    · have he := h k hk.le
      simpa [coeff_sub,coeff_X_pow,ne_of_gt hk,Ne.symm (ne_of_gt hk)] using he
  · rintro ⟨hn,hk⟩ k hk'
    by_cases he : k=n
    · subst k
      simp [coeff_X_pow,hn]
    · have hk₁ : n<k := lt_of_le_of_ne hk' (Ne.symm he)
      have hc : r.coeff k=0 := by
        by_cases hf : k<(D₁*D₂).natDegree
        · exact hk k hk₁ hf
        · exact coeff_eq_zero_of_degree_lt
            (hR.trans_le (by exact_mod_cast le_of_not_gt hf))
      simp [coeff_X_pow,he,hc]

/-- The difference of the right products, retaining both original
monic mark degrees. The leading degree-n terms cancel. -/
def rightDifference (n d₁ d₂ : ℕ) (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (J : M F d₁ × M F d₂) : V F n := by
  have hY₁ : D₁.val*J.1.val ∈ M F n := by
    refine ⟨D₁.2.1.mul J.1.2.1,?_⟩
    rw [D₁.2.1.natDegree_mul J.1.2.1,D₁.2.2,J.1.2.2]
    omega
  have hY₂ : D₂.val*J.2.val ∈ M F n := by
    refine ⟨D₂.2.1.mul J.2.2.1,?_⟩
    rw [D₂.2.1.natDegree_mul J.2.2.1,D₂.2.2,J.2.2.2]
    omega
  refine ⟨D₂.val*J.2.val-D₁.val*J.1.val,?_⟩
  have he₁ := (mem_M_iff_sub_X_pow_mem_V F).1 hY₁
  have he₂ := (mem_M_iff_sub_X_pow_mem_V F).1 hY₂
  convert (V F n).sub_mem he₂ he₁ using 1; ring

theorem right_difference_injective (n d₁ d₂ : ℕ)
    (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hlen : d₁+d₂≤n)
    (hcop : IsCoprime D₁.val D₂.val) :
    Function.Injective (rightDifference F n d₁ d₂ D₁ D₂ hd₁ hd₂) := by
  intro J J' hh
  have h : D₂.val*J.2.val-D₁.val*J.1.val =
      D₂.val*J'.2.val-D₁.val*J'.1.val :=
    congrArg (fun z : V F n => z.val) hh
  have he : D₂.val*(J.2.val-J'.2.val)=D₁.val*(J.1.val-J'.1.val) := by
    linear_combination h
  have hd' : D₂.val ∣ J.1.val-J'.1.val :=
    hcop.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_right D₂.val _)
  have ht₁ := (mem_M_iff_sub_X_pow_mem_V F).1 J.1.2
  have ht₂ := (mem_M_iff_sub_X_pow_mem_V F).1 J'.1.2
  have hsmall : J.1.val-J'.1.val ∈ V F d₁ := by
    convert (V F d₁).sub_mem ht₁ ht₂ using 1; ring
  have hsmall' : (J.1.val-J'.1.val).degree < D₂.val.degree := by
    rw [degree_eq_natDegree D₂.2.1.ne_zero,D₂.2.2]
    exact (Polynomial.mem_degreeLT.1 hsmall).trans_le (by exact_mod_cast (show d₁≤n-d₂ by omega))
  have hzero₁ : J.1.val-J'.1.val=0 := by
    by_contra hne
    exact D₂.2.1.not_dvd_of_degree_lt hne hsmall' hd'
  rw [hzero₁,mul_zero] at he
  have hzero₂ : J.2.val-J'.2.val=0 := (mul_eq_zero.mp he).resolve_left D₂.2.1.ne_zero
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero₁)) (Subtype.ext (sub_eq_zero.mp hzero₂))


private theorem monic_right_product (n d : ℕ) (D : M F (n-d)) (J : M F d) (hd : d≤n) :
    D.val*J.val ∈ M F n := by
  refine ⟨D.2.1.mul J.2.1,?_⟩
  rw [D.2.1.natDegree_mul J.2.1,D.2.2,J.2.2]
  omega

private theorem monic_add_box (n : ℕ) (Y : F[X]) (K : V F n) (hY : Y∈M F n) :
    Y+K.val ∈ M F n := by
  apply (mem_M_iff_sub_X_pow_mem_V F).2
  have h := (mem_M_iff_sub_X_pow_mem_V F).1 hY
  convert (V F n).add_mem h K.2 using 1; ring

/-- If a degree-n monic candidate is divisible by the right product,
monic division reconstructs a monic mark of its exact original degree. -/
theorem right_mark_quotient (n d : ℕ) (D : M F (n-d)) (Y : M F n)
    (hd : d≤n) (hdiv : D.val ∣ Y.val) :
    Y.val /ₘ D.val ∈ M F d ∧ D.val*(Y.val /ₘ D.val)=Y.val := by
  have hmul := modByMonic_add_div Y.val D.val
  rw [(modByMonic_eq_zero_iff_dvd D.2.1).2 hdiv,zero_add] at hmul
  have hm : (Y.val /ₘ D.val).Monic := D.2.1.of_mul_monic_left (hmul.symm ▸ Y.2.1)
  have hdeg := D.2.1.natDegree_mul hm
  rw [hmul,D.2.2,Y.2.2] at hdeg
  exact ⟨⟨hm,by omega⟩,hmul⟩

/-- An actual pair of pencil shifts has these ordinary congruences in
the translated additive shift variable. In the high product-degree
window their intersection has this sole possible CRT candidate before
testing the rough original marks. -/
theorem high_pencil_shift_crt_candidate_iff
    (n d₁ d₂ : ℕ) (slope : Fˣ) (X₁ X₂ : M F n)
    (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hcop : IsCoprime D₁.val D₂.val) (hhigh : n<(n-d₁)+(n-d₂)) (v : V F n) :
    let t := C (1-(slope : F))*X^n
    (D₁.val ∣ affine F slope (t+v.val) X₁.val) ∧
      (D₂.val ∣ affine F slope (t+v.val) X₂.val) ↔
      v.val=crtCandidate F D₁.val D₂.val (-(t+C (slope : F)*X₁.val))
        (-(t+C (slope : F)*X₂.val)) hcop := by
  let t := C (1-(slope : F))*X^n
  have hdeg : v.val.degree < (D₁.val*D₂.val).degree := by
    rw [degree_eq_natDegree (D₁.2.1.mul D₂.2.1).ne_zero,
      D₁.2.1.natDegree_mul D₂.2.1,D₁.2.2,D₂.2.2]
    exact (Polynomial.mem_degreeLT.1 v.2).trans (by exact_mod_cast hhigh)
  have he (A : F[X]) : affine F slope (t+v.val) A =
      v.val-(-(t+C (slope : F)*A)) := by unfold affine; ring
  change ((D₁.val ∣ affine F slope (t+v.val) X₁.val) ∧
    (D₂.val ∣ affine F slope (t+v.val) X₂.val)) ↔ _
  rw [he X₁.val,he X₂.val]
  exact high_crt_candidate_iff F D₁.val D₂.val _ _ v.val hcop D₁.2.1 D₂.2.1 hdeg

private theorem rightCandidate_mem_product_box (D₁ D₂ K : F[X]) (hcop : IsCoprime D₁ D₂)
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) :
    rightCandidate F D₁ D₂ K hcop ∈ V F (D₁*D₂).natDegree := by
  rw [Polynomial.mem_degreeLT,←degree_eq_natDegree (hD₁.mul hD₂).ne_zero]
  exact crtCandidate_degree F D₁ D₂ 0 (-K) hcop hD₁ hD₂

/-- Linearity of the canonical right-residue map in the difference K.
This follows from uniqueness, so it does not rely on a compatible
computational choice of Bézout coefficients for different K. -/
def rightCandidateLinear (D₁ D₂ : F[X]) (hcop : IsCoprime D₁ D₂)
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) : F[X] →ₗ[F] F[X] where
  toFun K := rightCandidate F D₁ D₂ K hcop
  map_add' K L := by
    let r := fun x => rightCandidate F D₁ D₂ x hcop
    have h₁ := rightCandidate_dvd F D₁ D₂ K hcop
    have h₂ := rightCandidate_dvd F D₁ D₂ L hcop
    have hsmall := (V F (D₁*D₂).natDegree).add_mem
      (rightCandidate_mem_product_box F D₁ D₂ K hcop hD₁ hD₂)
      (rightCandidate_mem_product_box F D₁ D₂ L hcop hD₁ hD₂)
    have hdeg := Polynomial.mem_degreeLT.1 hsmall
    rw [←degree_eq_natDegree (hD₁.mul hD₂).ne_zero] at hdeg
    symm
    apply (high_crt_candidate_iff F D₁ D₂ 0 (-(K+L)) (r K+r L) hcop hD₁ hD₂ hdeg).1
    refine ⟨?_,?_⟩
    · rw [sub_zero]; exact dvd_add h₁.1 h₂.1
    · rw [sub_neg_eq_add]
      convert dvd_add h₁.2 h₂.2 using 1; ring
  map_smul' c K := by
    let r := fun x => rightCandidate F D₁ D₂ x hcop
    have h := rightCandidate_dvd F D₁ D₂ K hcop
    have hsmall := (V F (D₁*D₂).natDegree).smul_mem c
      (rightCandidate_mem_product_box F D₁ D₂ K hcop hD₁ hD₂)
    have hdeg := Polynomial.mem_degreeLT.1 hsmall
    rw [←degree_eq_natDegree (hD₁.mul hD₂).ne_zero] at hdeg
    symm
    apply (high_crt_candidate_iff F D₁ D₂ 0 (-(c • K)) (c • r K) hcop hD₁ hD₂ hdeg).1
    refine ⟨?_,?_⟩
    · rw [sub_zero,Polynomial.smul_eq_C_mul]; exact h.1.mul_left _
    · rw [sub_neg_eq_add,←smul_add,Polynomial.smul_eq_C_mul]
      exact h.2.mul_left _

/-- Nonzero top-degree functional imposed by the monic test.
In addition to the zero constraints above n, accepted differences
must have value one at this digit. -/
def rightTopFunctional (n : ℕ) (D₁ D₂ : F[X]) (hcop : IsCoprime D₁ D₂)
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) : V F n →ₗ[F] F where
  toFun K := (rightCandidate F D₁ D₂ K.val hcop).coeff n
  map_add' K L := by
    have h := (rightCandidateLinear F D₁ D₂ hcop hD₁ hD₂).map_add K.val L.val
    change rightCandidate F D₁ D₂ (K.val+L.val) hcop =
      rightCandidate F D₁ D₂ K.val hcop+rightCandidate F D₁ D₂ L.val hcop at h
    change (rightCandidate F D₁ D₂ (K.val+L.val) hcop).coeff n = _
    rw [h,coeff_add]
  map_smul' c K := by
    have h := (rightCandidateLinear F D₁ D₂ hcop hD₁ hD₂).map_smul c K.val
    change rightCandidate F D₁ D₂ (c • K.val) hcop = c • rightCandidate F D₁ D₂ K.val hcop at h
    change (rightCandidate F D₁ D₂ (c • K.val) hcop).coeff n = _
    rw [h,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]


section Finite

variable [Fintype F]

/-- This image is the affine allowable difference set, before applying
any roughness, squarefree cross-condition, signed mark or fixed-h filter. -/
def validRightDifferences (n d₁ d₂ : ℕ) (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) : Finset (V F n) :=
  Finset.univ.image (rightDifference F n d₁ d₂ D₁ D₂ hd₁ hd₂)

/-- Exactly q^(d₁+d₂) of q^n differences fit two long coprime right
products. This is a statement in the difference variable, not a
shift-average estimate and not a cancellation statement. -/
theorem valid_right_differences_card (n d₁ d₂ : ℕ) (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hlen : d₁+d₂≤n)
    (hcop : IsCoprime D₁.val D₂.val) :
    (validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂).card =
      (Fintype.card F)^(d₁+d₂) := by
  rw [validRightDifferences,Finset.card_image_of_injective _
    (right_difference_injective F n d₁ d₂ D₁ D₂ hd₁ hd₂ hlen hcop),
    Finset.card_univ,Fintype.card_prod,OddTwin.card_M,OddTwin.card_M,pow_add]

/-- Exact codimension loss against the whole coefficient box. -/
theorem valid_right_differences_fraction (n d₁ d₂ : ℕ)
    (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hlen : d₁+d₂≤n)
    (hcop : IsCoprime D₁.val D₂.val) :
    ((validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂).card : ℝ)/(Fintype.card F : ℝ)^n =
      1/(Fintype.card F : ℝ)^(n-(d₁+d₂)) := by
  rw [valid_right_differences_card F n d₁ d₂ D₁ D₂ hd₁ hd₂ hlen hcop,Nat.cast_pow]
  let q : ℝ := Fintype.card F
  have hq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change q^(d₁+d₂)/q^n=1/q^(n-(d₁+d₂))
  have he : q^n=q^(d₁+d₂)*q^(n-(d₁+d₂)) := by rw [←pow_add,Nat.add_sub_of_le hlen]
  rw [he]
  field_simp [hq]

/-- Exact equivalence between the full monic-mark difference image and
the high CRT top-digit test. The two original mark quotients are recovered
without selecting any extra values once the candidate fits. -/
theorem valid_right_differences_iff_candidate
    (n d₁ d₂ : ℕ) (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hhigh : n<(n-d₁)+(n-d₂))
    (hcop : IsCoprime D₁.val D₂.val) (K : V F n) :
    K ∈ validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂ ↔
      rightCandidate F D₁.val D₂.val K.val hcop ∈ M F n := by
  let r := rightCandidate F D₁.val D₂.val K.val hcop
  have hdeg : n<(D₁.val*D₂.val).natDegree := by
    rwa [D₁.2.1.natDegree_mul D₂.2.1,D₁.2.2,D₂.2.2]
  constructor
  · intro hk
    obtain ⟨J,_,hJ⟩ := Finset.mem_image.1 hk
    let Y : M F n := ⟨D₁.val*J.1.val,monic_right_product F n d₁ D₁ J.1 hd₁⟩
    have he : D₂.val*J.2.val-D₁.val*J.1.val=K.val :=
      congrArg (fun k : V F n => k.val) hJ
    have hY₂ : Y.val+K.val=D₂.val*J.2.val := by
      change D₁.val*J.1.val+K.val=D₂.val*J.2.val
      linear_combination -he
    have hh := (high_right_candidate_iff F n D₁.val D₂.val K.val Y hcop
      D₁.2.1 D₂.2.1 hdeg).1 ⟨dvd_mul_right _ _,hY₂ ▸ dvd_mul_right D₂.val J.2.val⟩
    exact hh ▸ Y.2
  · intro hr
    let Y₁ : M F n := ⟨r,hr⟩
    let Y₂ : M F n := ⟨r+K.val,monic_add_box F n r K hr⟩
    have hD := rightCandidate_dvd F D₁.val D₂.val K.val hcop
    have hJ₁ := right_mark_quotient F n d₁ D₁ Y₁ hd₁ hD.1
    have hJ₂ := right_mark_quotient F n d₂ D₂ Y₂ hd₂ hD.2
    let J : M F d₁ × M F d₂ :=
      (⟨Y₁.val /ₘ D₁.val,hJ₁.1⟩,⟨Y₂.val /ₘ D₂.val,hJ₂.1⟩)
    refine Finset.mem_image.2 ⟨J,Finset.mem_univ _,Subtype.ext ?_⟩
    change D₂.val*(Y₂.val /ₘ D₂.val)-D₁.val*(Y₁.val /ₘ D₁.val)=K.val
    rw [hJ₁.2,hJ₂.2]
    change r+K.val-r=K.val
    ring

/-- There is no diagonal at all in this difference image when both
coprime right products have combined degree greater than n. -/
theorem zero_not_valid_right_difference
    (n d₁ d₂ : ℕ) (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hhigh : n<(n-d₁)+(n-d₂))
    (hcop : IsCoprime D₁.val D₂.val) :
    (0 : V F n) ∉ validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂ := by
  intro h
  have hm := (valid_right_differences_iff_candidate F n d₁ d₂ D₁ D₂ hd₁ hd₂ hhigh
    hcop 0).1 h
  let r := rightCandidate F D₁.val D₂.val 0 hcop
  have hr : r∈M F n := hm
  have hd := rightCandidate_dvd F D₁.val D₂.val 0 hcop
  have hD₂ : D₂.val∣r := by simpa only [r,add_zero] using hd.2
  have hle := natDegree_le_of_dvd (hcop.mul_dvd hd.1 hD₂) hr.1.ne_zero
  rw [D₁.2.1.natDegree_mul D₂.2.1,D₁.2.2,D₂.2.2,hr.2] at hle
  omega


/-- Keeping the two original marks rough is a restriction of the
monic difference image, with no multiplicity gain or hidden loss. -/
def roughRightDifferences (n d₁ d₂ y : ℕ) (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) : Finset (V F n) :=
  (Finset.univ : Finset (Rough F d₁ y × Rough F d₂ y)).image
    (fun J => rightDifference F n d₁ d₂ D₁ D₂ hd₁ hd₂
      (⟨J.1.val,J.1.2.1⟩,⟨J.2.val,J.2.2.1⟩))

theorem rough_right_differences_card (n d₁ d₂ y : ℕ)
    (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hlen : d₁+d₂≤n)
    (hcop : IsCoprime D₁.val D₂.val) :
    (roughRightDifferences F n d₁ d₂ y D₁ D₂ hd₁ hd₂).card =
      Fintype.card (Rough F d₁ y)*Fintype.card (Rough F d₂ y) := by
  rw [roughRightDifferences,Finset.card_image_of_injective,Finset.card_univ,Fintype.card_prod]
  intro J J' h
  have he := right_difference_injective F n d₁ d₂ D₁ D₂ hd₁ hd₂ hlen hcop h
  exact Prod.ext (Subtype.ext (congrArg (fun z : M F d₁ × M F d₂ => z.1.val) he))
    (Subtype.ext (congrArg (fun z : M F d₁ × M F d₂ => z.2.val) he))

theorem right_top_functional_on_valid_difference (n d₁ d₂ : ℕ)
    (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hhigh : n<(n-d₁)+(n-d₂))
    (hcop : IsCoprime D₁.val D₂.val) (K : V F n)
    (hK : K∈validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂) :
    rightTopFunctional F n D₁.val D₂.val hcop D₁.2.1 D₂.2.1 K=1 := by
  have h := (valid_right_differences_iff_candidate F n d₁ d₂ D₁ D₂ hd₁ hd₂ hhigh hcop K).1 hK
  exact ((right_candidate_monability_iff F n D₁.val D₂.val K.val hcop D₁.2.1 D₂.2.1).1 h).1

private theorem right_top_functional_surj (n d₁ d₂ : ℕ)
    (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hhigh : n<(n-d₁)+(n-d₂))
    (hcop : IsCoprime D₁.val D₂.val) :
    Function.Surjective (rightTopFunctional F n D₁.val D₂.val hcop D₁.2.1 D₂.2.1) := by
  have hm (a : ℕ) : (X : F[X])^a ∈ M F a := ⟨monic_X_pow _,natDegree_X_pow _⟩
  let J : M F d₁ × M F d₂ := (⟨X^d₁,hm d₁⟩,⟨X^d₂,hm d₂⟩)
  let K := rightDifference F n d₁ d₂ D₁ D₂ hd₁ hd₂ J
  have hK : K∈validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂ :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h := right_top_functional_on_valid_difference F n d₁ d₂ D₁ D₂ hd₁ hd₂ hhigh hcop K hK
  intro c
  refine ⟨c • K,?_⟩
  rw [LinearMap.map_smul,h,smul_eq_mul,mul_one]

/-- A genuine nontrivial additive character is constant on the
entire accepted difference set. Thus a uniform square-root bound
for all nonzero frequencies of the hard CRT mask is impossible.
This identity is exact for any weights supported on the set. -/
theorem high_crt_nontrivial_character_constant (n d₁ d₂ : ℕ)
    (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hhigh : n<(n-d₁)+(n-d₂))
    (hcop : IsCoprime D₁.val D₂.val) (ψ : AddChar F ℂ) (hψ : ψ≠1)
    (a : V F n→ℂ) :
    let χ := ψ.compAddMonoidHom
      (rightTopFunctional F n D₁.val D₂.val hcop D₁.2.1 D₂.2.1).toAddMonoidHom
    χ≠1 ∧
      (∑ K ∈ validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂, χ K*a K) =
        ψ (1:F)*(∑ K ∈ validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂,a K) := by
  let f := rightTopFunctional F n D₁.val D₂.val hcop D₁.2.1 D₂.2.1
  let χ := ψ.compAddMonoidHom f.toAddMonoidHom
  have hf : Function.Surjective f :=
    right_top_functional_surj F n d₁ d₂ D₁ D₂ hd₁ hd₂ hhigh hcop
  refine ⟨?_,?_⟩
  · intro h
    apply hψ
    ext x
    obtain ⟨K,hK⟩ := hf x
    have he := DFunLike.congr_fun h K
    have he' : ψ (f K)=1 := by simpa only [χ,AddChar.compAddMonoidHom_apply,
      LinearMap.toAddMonoidHom_coe,one_apply] using he
    simpa only [hK,one_apply] using he'
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun K hK => ?_)
    have hk : f K=1 :=
      right_top_functional_on_valid_difference F n d₁ d₂ D₁ D₂ hd₁ hd₂ hhigh hcop K hK
    change ψ (f K)*a K=ψ 1*a K
    rw [hk]


/-- The nontrivial mode of the full CRT difference mask attains the
trivial absolute cardinality bound. No cancellation for that mode
can be inferred from the codimension of the difference set. -/
theorem high_crt_mask_has_maximal_nontrivial_mode (n d₁ d₂ : ℕ)
    (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hhigh : n<(n-d₁)+(n-d₂))
    (hcop : IsCoprime D₁.val D₂.val) (ψ : AddChar F ℂ) (hψ : ψ≠1) :
    ∃ χ : AddChar (V F n) ℂ, χ≠1 ∧
      ‖∑ K ∈ validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂, χ K‖ =
        (Fintype.card F : ℝ)^(d₁+d₂) := by
  let χ := ψ.compAddMonoidHom
    (rightTopFunctional F n D₁.val D₂.val hcop D₁.2.1 D₂.2.1).toAddMonoidHom
  let S := validRightDifferences F n d₁ d₂ D₁ D₂ hd₁ hd₂
  have h := high_crt_nontrivial_character_constant F n d₁ d₂ D₁ D₂ hd₁ hd₂ hhigh hcop ψ hψ
    (fun _ => (1:ℂ))
  change χ≠1 ∧ (∑ K ∈ S, χ K*1)=ψ 1*(∑ _K ∈ S,(1:ℂ)) at h
  have he : ∑ K ∈ S, χ K = ψ 1*(S.card:ℂ) := by simpa only [mul_one,Finset.sum_const,nsmul_eq_mul] using h.2
  refine ⟨χ,h.1,?_⟩
  change ‖∑ K ∈ S, χ K‖ = _
  rw [he,norm_mul,AddChar.norm_apply,one_mul,Complex.norm_natCast]
  rw [valid_right_differences_card F n d₁ d₂ D₁ D₂ hd₁ hd₂ (by omega) hcop, Nat.cast_pow]


end Finite

section FixedH

variable [Fintype F]

abbrev ActualPencilPair (n d₁ d₂ y : ℕ) := PencilRow F n d₁ y × PencilRow F n d₂ y

/-- The exact fixed-h block with prescribed ordered right products.
Any additional source restrictions are already in S₁,S₂. -/
def fixedRightBlock (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y) :
    Finset (ActualPencilPair F n d₁ d₂ y) :=
  (coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h).filter (fun z => z.1.2.1=D₁ ∧ z.2.2.1=D₂)

def fixedRowDifference (n d₁ d₂ y : ℕ) (hd₁ : d₁≤n) (hd₂ : d₂≤n)
    (z : ActualPencilPair F n d₁ d₂ y) : V F n :=
  rightDifference F n d₁ d₂ ⟨z.1.2.1.val,z.1.2.1.2.1⟩ ⟨z.2.2.1.val,z.2.2.1.2.1⟩
    hd₁ hd₂ (⟨z.1.2.2.val,z.1.2.2.2.1⟩,⟨z.2.2.2.val,z.2.2.2.2.1⟩)

omit [Fintype F] in
private theorem fixed_right_block_fields
    (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (z : ActualPencilPair F n d₁ d₂ y)
    (hz : z ∈ fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂) :
    z.1.2.1=D₁ ∧ z.2.2.1=D₂ ∧
      rowShift F n d₁ y slope z.1=h ∧ rowShift F n d₂ y slope z.2=h := by
  obtain ⟨hD₁,hD₂⟩ := (Finset.mem_filter.1 hz).2
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1
  exact ⟨hD₁,hD₂,(Finset.mem_filter.1 h₁).2,(Finset.mem_filter.1 h₂).2⟩

omit [Fintype F] in
private theorem genuine_right_at_shift (n d y : ℕ) (slope : Fˣ) (h : F[X])
    (z : PencilRow F n d y) (hz : rowShift F n d y slope z=h) :
    affine F slope h z.1.val = z.2.1.val*z.2.2.val := by
  rw [←hz,mul_comm]
  exact pencil_affine_recovers_marked_product F n d y slope ⟨z.1.val,z.1.2.1⟩
    ⟨z.2.1.val,z.2.1.2.1⟩ z.2.2

omit [Fintype F] in
private theorem affine_inverse_explicit (slope : Fˣ) (h X : F[X]) :
    C (↑slope⁻¹ : F)*(affine F slope h X-h)=X := by
  unfold affine
  rw [add_sub_cancel_right,←mul_assoc,←map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,Polynomial.C_1,one_mul]

omit [Fintype F] in
/-- Every fixed-h coprime row pair is reconstructed from its actual
difference K. No roughness check is removed: these formulas are used
only on existing source rows, or as candidates when testing membership. -/
theorem fixed_right_block_reconstructs
    (n d₁ d₂ y : ℕ) (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hhigh : n<(n-d₁)+(n-d₂))
    (slope : Fˣ) (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (hcop : IsCoprime D₁.val D₂.val) (z : ActualPencilPair F n d₁ d₂ y)
    (hz : z ∈ fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂) :
    let K := (fixedRowDifference F n d₁ d₂ y hd₁ hd₂ z).val
    let r := rightCandidate F D₁.val D₂.val K hcop
    z.1.1.val=C (↑slope⁻¹ : F)*(r-h) ∧ z.2.1.val=C (↑slope⁻¹ : F)*(r+K-h) ∧
      z.1.2.2.val=r /ₘ D₁.val ∧ z.2.2.2.val=(r+K) /ₘ D₂.val := by
  let K := (fixedRowDifference F n d₁ d₂ y hd₁ hd₂ z).val
  let r := rightCandidate F D₁.val D₂.val K hcop
  obtain ⟨hD₁,hD₂,hh₁,hh₂⟩ := fixed_right_block_fields F n d₁ d₂ y slope S₁ S₂ h D₁ D₂ z hz
  have hY₁ := genuine_right_at_shift F n d₁ y slope h z.1 hh₁
  have hY₂ := genuine_right_at_shift F n d₂ y slope h z.2 hh₂
  rw [hD₁] at hY₁
  rw [hD₂] at hY₂
  have hK : K = D₂.val*z.2.2.2.val-D₁.val*z.1.2.2.val := by
    change z.2.2.1.val*z.2.2.2.val-z.1.2.1.val*z.1.2.2.val=_
    rw [hD₁,hD₂]
  let Y : M F n := ⟨D₁.val*z.1.2.2.val,
    monic_right_product F n d₁ ⟨D₁.val,D₁.2.1⟩ ⟨z.1.2.2.val,z.1.2.2.2.1⟩ hd₁⟩
  have hY₂' : Y.val+K=D₂.val*z.2.2.2.val := by
    change D₁.val*z.1.2.2.val+K=D₂.val*z.2.2.2.val
    rw [hK]
    ring
  have hdeg : n<(D₁.val*D₂.val).natDegree := by
    rwa [D₁.2.1.1.natDegree_mul D₂.2.1.1,D₁.2.1.2,D₂.2.1.2]
  have hY : Y.val=r := (high_right_candidate_iff F n D₁.val D₂.val K Y hcop
    D₁.2.1.1 D₂.2.1.1 hdeg).1 ⟨dvd_mul_right _ _,by rw [hY₂']; exact dvd_mul_right _ _⟩
  have hY₁' : affine F slope h z.1.1.val=r := hY₁.trans hY
  have hY₂'' : affine F slope h z.2.1.val=r+K :=
    hY₂.trans (hY₂'.symm.trans (congrArg (fun b : F[X] => b+K) hY))
  change z.1.1.val=C (↑slope⁻¹ : F)*(r-h) ∧ z.2.1.val=C (↑slope⁻¹ : F)*(r+K-h) ∧
    z.1.2.2.val=r /ₘ D₁.val ∧ z.2.2.2.val=(r+K) /ₘ D₂.val
  refine ⟨?_,?_,?_,?_⟩
  · rw [←hY₁',affine_inverse_explicit]
  · rw [←hY₂'',affine_inverse_explicit]
  · rw [←hY,show Y.val=D₁.val*z.1.2.2.val from rfl,
      mul_divByMonic_cancel_left _ D₁.2.1.1]
  · rw [←hY,hY₂',mul_divByMonic_cancel_left _ D₂.2.1.1]

omit [Fintype F] in
/-- A fixed-h difference cell in a coprime-right high-degree block
contains at most one genuine ordered pair of rows. -/
theorem fixed_right_block_fibre_card_le_one
    (n d₁ d₂ y : ℕ) (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hhigh : n<(n-d₁)+(n-d₂))
    (slope : Fˣ) (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (hcop : IsCoprime D₁.val D₂.val) (K : V F n) :
    ((fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂).filter
      (fun z => fixedRowDifference F n d₁ d₂ y hd₁ hd₂ z=K)).card ≤ 1 := by
  refine Finset.card_le_one.2 (fun a ha b hb => ?_)
  obtain ⟨ha',hKa⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb',hKb⟩ := Finset.mem_filter.1 hb
  have hrec (z : ActualPencilPair F n d₁ d₂ y)
      (hz : z∈fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂)
      (hk : fixedRowDifference F n d₁ d₂ y hd₁ hd₂ z=K) :
      let r := rightCandidate F D₁.val D₂.val K.val hcop
      z.1.1.val=C (↑slope⁻¹ : F)*(r-h) ∧ z.2.1.val=C (↑slope⁻¹ : F)*(r+K.val-h) ∧
        z.1.2.2.val=r /ₘ D₁.val ∧ z.2.2.2.val=(r+K.val) /ₘ D₂.val := by
    have he := fixed_right_block_reconstructs F n d₁ d₂ y hd₁ hd₂ hhigh
      slope S₁ S₂ h D₁ D₂ hcop z hz
    dsimp only at he ⊢
    simpa only [hk] using he
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := hrec a ha' hKa
  obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := hrec b hb' hKb
  obtain ⟨hDa₁,hDa₂,-⟩ := fixed_right_block_fields F n d₁ d₂ y slope S₁ S₂ h D₁ D₂ a ha'
  obtain ⟨hDb₁,hDb₂,-⟩ := fixed_right_block_fields F n d₁ d₂ y slope S₁ S₂ h D₁ D₂ b hb'
  exact Prod.ext
    (Prod.ext (Subtype.ext (ha₁.trans hb₁.symm))
      (Prod.ext (hDa₁.trans hDb₁.symm) (Subtype.ext (ha₃.trans hb₃.symm))))
    (Prod.ext (Subtype.ext (ha₂.trans hb₂.symm))
      (Prod.ext (hDa₂.trans hDb₂.symm) (Subtype.ext (ha₄.trans hb₄.symm))))

/-- Exact sum over the admissible difference box with no change to the
source coefficients. Its inner fibre is empty or one row in the high
product-degree window. In particular the raw codimension is not
an extra gain on top of the original pair of monic mark boxes. -/
theorem fixed_right_block_sum_by_difference
    (n d₁ d₂ y : ℕ) (hd₁ : d₁≤n) (hd₂ : d₂≤n)
    (slope : Fˣ) (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (a : ActualPencilPair F n d₁ d₂ y→ℝ) :
    ∑ z ∈ fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂, a z =
      ∑ K ∈ validRightDifferences F n d₁ d₂ ⟨D₁.val,D₁.2.1⟩ ⟨D₂.val,D₂.2.1⟩ hd₁ hd₂,
        ∑ z ∈ (fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂).filter
          (fun z => fixedRowDifference F n d₁ d₂ y hd₁ hd₂ z=K), a z := by
  refine (Finset.sum_fiberwise_of_maps_to (fun z hz => ?_) a).symm
  obtain ⟨hD₁,hD₂,-⟩ := fixed_right_block_fields F n d₁ d₂ y slope S₁ S₂ h D₁ D₂ z hz
  refine Finset.mem_image.2 ⟨(⟨z.1.2.2.val,z.1.2.2.2.1⟩,⟨z.2.2.2.val,z.2.2.2.2.1⟩),
    Finset.mem_univ _,?_⟩
  apply Subtype.ext
  change D₂.val*z.2.2.2.val-D₁.val*z.1.2.2.val =
    z.2.2.1.val*z.2.2.2.val-z.1.2.1.val*z.1.2.2.val
  rw [hD₁,hD₂]

omit [Fintype F] in
private theorem rough_right_moebius_abs_one (N y : ℕ) (D : Rough F N y) :
    |(moebius F D.val : ℝ)|=1 := by
  change |(UniqueFactorizationMonoid.moebius D.val : ℝ)|=1
  rw [D.2.2.1.moebius_eq]
  push_cast
  rw [abs_pow]
  norm_num

omit [Fintype F] in
/-- The source right-mark sign is the Möbius value of its original
complement D, constant at fixed D. On any block with nonnegative
remaining amplitude it gives exactly no within-block cancellation.
Additional left or allocated signs are not dropped by this identity. -/
theorem fixed_right_block_moebius_abs_exact
    (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (a : ActualPencilPair F n d₁ d₂ y→ℝ)
    (ha : ∀ z ∈ fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂, 0≤a z) :
    |∑ z ∈ fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂,
      (moebius F z.1.2.1.val : ℝ)*(moebius F z.2.2.1.val : ℝ)*a z| =
        ∑ z ∈ fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂,a z := by
  let B := fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂
  have hB : 0≤∑ z ∈ B,a z := Finset.sum_nonneg ha
  have he : ∑ z ∈ B, (moebius F z.1.2.1.val : ℝ)*(moebius F z.2.2.1.val : ℝ)*a z =
      (moebius F D₁.val : ℝ)*(moebius F D₂.val : ℝ)*(∑ z ∈ B,a z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    obtain ⟨hD₁,hD₂,-⟩ := fixed_right_block_fields F n d₁ d₂ y slope S₁ S₂ h D₁ D₂ z hz
    rw [hD₁,hD₂]
  change |∑ z ∈ B, (moebius F z.1.2.1.val : ℝ)*(moebius F z.2.2.1.val : ℝ)*a z| = _
  rw [he,abs_mul,abs_mul,rough_right_moebius_abs_one F _ _ D₁,
    rough_right_moebius_abs_one F _ _ D₂,abs_of_nonneg hB,one_mul,one_mul]

/-- Exact re-indexing of the coprime fixed-shift signed contribution.
The remaining arithmetic question is cancellation over the ordered
right complements against their true fixed-h conditional mass.
Neither a shift average nor signed cancellation inside a CRT singleton
is a substitute. The arbitrary residual coefficient retains all other
signs and restrictions from the source. -/
theorem coprime_fixed_shift_moebius_conditional_sum
    (n d₁ d₂ y : ℕ) (hd₁ : d₁≤n) (hd₂ : d₂≤n)
    (slope : Fˣ) (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (a : ActualPencilPair F n d₁ d₂ y→ℝ) :
    ∑ z ∈ coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h,
        (moebius F z.1.2.1.val : ℝ)*(moebius F z.2.2.1.val : ℝ)*a z =
      ∑ D ∈ (Finset.univ : Finset (Rough F (n-d₁) y × Rough F (n-d₂) y)).filter
          (fun D => IsCoprime D.1.val D.2.val),
        (moebius F D.1.val : ℝ)*(moebius F D.2.val : ℝ) *
          ∑ K ∈ validRightDifferences F n d₁ d₂ ⟨D.1.val,D.1.2.1⟩ ⟨D.2.val,D.2.2.1⟩ hd₁ hd₂,
            ∑ z ∈ (fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D.1 D.2).filter
              (fun z => fixedRowDifference F n d₁ d₂ y hd₁ hd₂ z=K), a z := by
  let P := coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h
  let T := (Finset.univ : Finset (Rough F (n-d₁) y × Rough F (n-d₂) y)).filter
    (fun D => IsCoprime D.1.val D.2.val)
  let f (z : ActualPencilPair F n d₁ d₂ y) := (z.1.2.1,z.2.2.1)
  let g (z : ActualPencilPair F n d₁ d₂ y) :=
    (moebius F z.1.2.1.val : ℝ)*(moebius F z.2.2.1.val : ℝ)*a z
  have hmap (z : ActualPencilPair F n d₁ d₂ y) (hz : z∈P) : f z∈T :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 hz).2⟩
  change (∑ z ∈ P,g z) = ∑ D ∈ T, _
  rw [← Finset.sum_fiberwise_of_maps_to hmap g]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  have hF : P.filter (fun z=>f z=D) = fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D.1 D.2 := by
    ext z
    simp [P,f,fixedRightBlock,Prod.ext_iff]
  rw [hF,←fixed_right_block_sum_by_difference F n d₁ d₂ y hd₁ hd₂ slope S₁ S₂ h D.1 D.2 a,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  obtain ⟨hD₁,hD₂,-⟩ := fixed_right_block_fields F n d₁ d₂ y slope S₁ S₂ h D.1 D.2 z hz
  unfold g
  rw [hD₁,hD₂]


end FixedH

end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PencilCRT
