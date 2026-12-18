module

public import OddTwin.Certs.EmpiricalPencilCRT
import all OddTwin.Certs.EmpiricalK4BandScope
import OddTwin.Core.DoubleEmptyUnsharedPrime
import Mathlib.Tactic

/-! Exact separation and Fourier identification for the genuine fixed-shift
coprime-right covariance. Separating two independent copies does not make
a right-divisor conditional mass depend only on its degree. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.CrossDSigned

open Polynomial Finset OddTwin MinimalPrimeStrip MarkEnergy PencilMoment PencilCRT
open scoped BigOperators Classical

noncomputable section

variable (F : Type*) [Field F]

/-- One-copy row fibre, with the original fixed shift and original
right complement, keeping the entire supplied source restriction. -/
def fixedRightRows (n d y : ℕ) (slope : Fˣ) (S : Finset (PencilRow F n d y))
    (h : F[X]) (D : Rough F (n-d) y) : Finset (PencilRow F n d y) :=
  S.filter (fun z => rowShift F n d y slope z=h ∧ z.2.1=D)

def rightConditionalAmplitude (n d y : ℕ) (slope : Fˣ) (S : Finset (PencilRow F n d y))
    (h : F[X]) (a : PencilRow F n d y→ℝ) (D : Rough F (n-d) y) : ℝ :=
  ∑ z ∈ fixedRightRows F n d y slope S h D,a z

/-- At an individual fixed h, the genuine covariance with one-copy
weights is a product of one-copy row fibres at each coprime D pair.
The CRT variable is just another parametrization of this product. -/
theorem fixed_right_block_eq_product (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (hcop : IsCoprime D₁.val D₂.val) :
    fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂ =
      fixedRightRows F n d₁ y slope S₁ h D₁ ×ˢ fixedRightRows F n d₂ y slope S₂ h D₂ := by
  ext z
  simp only [fixedRightBlock,coprimeAtShift,fixedRightRows,Finset.mem_filter,Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨⟨hs₁,hh₁⟩,⟨hs₂,hh₂⟩⟩,_⟩,hD₁,hD₂⟩
    exact ⟨⟨hs₁,hh₁,hD₁⟩,⟨hs₂,hh₂,hD₂⟩⟩
  · rintro ⟨⟨hs₁,hh₁,hD₁⟩,⟨hs₂,hh₂,hD₂⟩⟩
    refine ⟨⟨⟨⟨hs₁,hh₁⟩,⟨hs₂,hh₂⟩⟩,?_⟩,hD₁,hD₂⟩
    rw [hD₁,hD₂]
    exact hcop

theorem fixed_right_block_separable_amplitude (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (hcop : IsCoprime D₁.val D₂.val)
    (a₁ : PencilRow F n d₁ y→ℝ) (a₂ : PencilRow F n d₂ y→ℝ) :
    ∑ z ∈ fixedRightBlock F n d₁ d₂ y slope S₁ S₂ h D₁ D₂, a₁ z.1*a₂ z.2 =
      rightConditionalAmplitude F n d₁ y slope S₁ h a₁ D₁ *
        rightConditionalAmplitude F n d₂ y slope S₂ h a₂ D₂ := by
  rw [fixed_right_block_eq_product F n d₁ d₂ y slope S₁ S₂ h D₁ D₂ hcop,
    Finset.sum_product]
  unfold rightConditionalAmplitude
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change (∑ t ∈ fixedRightRows F n d₂ y slope S₂ h D₂, a₁ z*a₂ t) = _
  rw [Finset.mul_sum]

variable [Fintype F]

/-- The original right-complement sign factors out after grouping a
single genuine source sum. The arithmetic remains the dependence on D
of the actual conditional amplitude at this same fixed h. -/
theorem original_right_sign_conditional_sum (n d y : ℕ) (slope : Fˣ)
    (S : Finset (PencilRow F n d y)) (h : F[X]) (a : PencilRow F n d y→ℝ) :
    pencilSignedSum F n d y slope S (fun z => (moebius F z.2.1.val : ℝ)*a z) h =
      ∑ D : Rough F (n-d) y,(moebius F D.val : ℝ)*
        rightConditionalAmplitude F n d y slope S h a D := by
  let P := S.filter (fun z => rowShift F n d y slope z=h)
  let f (z : PencilRow F n d y) := z.2.1
  let g (z : PencilRow F n d y) := (moebius F z.2.1.val : ℝ)*a z
  have hm (z : PencilRow F n d y) (_ : z∈P) : f z ∈ (Finset.univ : Finset (Rough F (n-d) y)) :=
    Finset.mem_univ _
  change (∑ z ∈ P,g z)=_
  rw [←Finset.sum_fiberwise_of_maps_to hm g]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  have he : P.filter (fun z=>f z=D)=fixedRightRows F n d y slope S h D := by
    ext z
    simp [P,f,fixedRightRows,and_assoc]
  rw [he,rightConditionalAmplitude,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  unfold g
  rw [(Finset.mem_filter.1 hz).2.2]

/-- Exact coprime contribution of independent original marked copies.
What is separable is A₁,h(D₁)·A₂,h(D₂), not replacement of either A
by a constant on degrees, and not unrestricted coprimality. -/
theorem coprime_original_sign_product_conditional_sum
    (n d₁ d₂ y : ℕ) (hd₁ : d₁≤n) (hd₂ : d₂≤n)
    (slope : Fˣ) (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (a₁ : PencilRow F n d₁ y→ℝ) (a₂ : PencilRow F n d₂ y→ℝ) :
    ∑ z ∈ coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h,
      (moebius F z.1.2.1.val : ℝ)*a₁ z.1*((moebius F z.2.2.1.val : ℝ)*a₂ z.2) =
        ∑ D ∈ (Finset.univ : Finset (Rough F (n-d₁) y × Rough F (n-d₂) y)).filter
            (fun D => IsCoprime D.1.val D.2.val),
          (moebius F D.1.val : ℝ)*rightConditionalAmplitude F n d₁ y slope S₁ h a₁ D.1 *
            ((moebius F D.2.val : ℝ)*rightConditionalAmplitude F n d₂ y slope S₂ h a₂ D.2) := by
  calc
    _ = ∑ z ∈ coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h,
        (moebius F z.1.2.1.val : ℝ)*(moebius F z.2.2.1.val : ℝ)*(a₁ z.1*a₂ z.2) := by
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [coprime_fixed_shift_moebius_conditional_sum F n d₁ d₂ y hd₁ hd₂ slope S₁ S₂ h
        (fun z=>a₁ z.1*a₂ z.2)]
      refine Finset.sum_congr rfl (fun D hD => ?_)
      rw [←fixed_right_block_sum_by_difference F n d₁ d₂ y hd₁ hd₂ slope S₁ S₂ h D.1 D.2
        (fun z=>a₁ z.1*a₂ z.2),
        fixed_right_block_separable_amplitude F n d₁ d₂ y slope S₁ S₂ h D.1 D.2
          (Finset.mem_filter.1 hD).2 a₁ a₂]
      ring

omit [Fintype F] in
private theorem row_shift_difference_box (n d y : ℕ) (slope : Fˣ) (hd : d≤n)
    (h : F[X]) (hh : h∈admissibleShift F n slope) (z : PencilRow F n d y) :
    rowShift F n d y slope z-h ∈ V F n := by
  have hY : z.2.2.val*z.2.1.val ∈ M F n := by
    refine ⟨z.2.2.2.1.1.mul z.2.1.2.1.1,?_⟩
    rw [z.2.2.2.1.1.natDegree_mul z.2.1.2.1.1,z.2.2.2.1.2,z.2.1.2.1.2]
    omega
  have hY' := (mem_M_iff_sub_X_pow_mem_V F).1 hY
  have hX' := (mem_M_iff_sub_X_pow_mem_V F).1 z.1.2.1
  have hdiff : rowShift F n d y slope z-h =
      (z.2.2.val*z.2.1.val-X^n) -
        (slope : F) • (z.1.val-X^n) - (h-C (1-(slope : F))*X^n) := by
    rw [Polynomial.smul_eq_C_mul]
    unfold rowShift pencilShift
    simp only [map_sub,Polynomial.C_1]
    ring
  rw [hdiff]
  exact (V F n).sub_mem ((V F n).sub_mem hY' ((V F n).smul_mem (slope : F) hX')) hh.2

omit [Fintype F] in
private theorem residueChar_additive (ψ : AddChar F ℂ) (Q X Y : F[X]) :
    residueChar F ψ Q (X+Y)=residueChar F ψ Q X*residueChar F ψ Q Y := by
  simp [residueChar,residueCoeff,add_modByMonic,ψ.map_add_eq_mul]

/-- An actual affine equality is a full degree-n Fourier delta.
The same admissible leading digit is used for all unit slopes,
including slopes different from one. -/
theorem actual_shift_character_delta (ψ : AddChar F ℂ) (hψ : ψ≠1)
    (n d y : ℕ) (hn : 0<n) (hd : d≤n) (slope : Fˣ)
    (h : F[X]) (hh : h∈admissibleShift F n slope) (z : PencilRow F n d y) :
    (if rowShift F n d y slope z=h then (1:ℂ) else 0) =
      ((Fintype.card F : ℂ)^n)⁻¹ *
        ∑ ℓ : V F n,residueChar F ψ (X^n) (ℓ.val*(rowShift F n d y slope z-h)) := by
  have hQ : (X : F[X])^n∈M F n := ⟨monic_X_pow _,natDegree_X_pow _⟩
  have ht : (rowShift F n d y slope z)%ₘ(X^n) = h%ₘ(X^n) ↔ rowShift F n d y slope z=h := by
    rw [modByMonic_eq_iff_dvd_sub hQ.1]
    constructor
    · intro he
      by_contra hne
      apply hQ.1.not_dvd_of_degree_lt (sub_ne_zero.mpr hne) _ he
      rw [degree_X_pow]
      exact Polynomial.mem_degreeLT.1 (row_shift_difference_box F n d y slope hd h hh z)
    · intro he
      rw [he,sub_self]
      exact dvd_zero _
  have he := K4Scope.full_residue_orthogonality F ψ hψ (X^n) (rowShift F n d y slope z) h n hn hQ
  simpa only [ht] using he

/-- The exact remaining signed character sum at this prescribed h.
The finite sum S may retain every source selection and squarefree
restriction, and a retains all source amplitude and other signs. -/
theorem fixed_h_signed_character_sum
    (ψ : AddChar F ℂ) (hψ : ψ≠1) (n d y : ℕ) (hn : 0<n) (hd : d≤n)
    (slope : Fˣ) (S : Finset (PencilRow F n d y)) (h : F[X]) (hh : h∈admissibleShift F n slope)
    (a : PencilRow F n d y→ℂ) :
    (∑ z ∈ S.filter (fun z=>rowShift F n d y slope z=h),
        (moebius F z.2.1.val : ℂ)*a z) =
      ((Fintype.card F : ℂ)^n)⁻¹ *
        ∑ ℓ : V F n,residueChar F ψ (X^n) (-(ℓ.val*h)) *
          ∑ z ∈ S,(moebius F z.2.1.val : ℂ)*a z *
            residueChar F ψ (X^n) (ℓ.val*rowShift F n d y slope z) := by
  classical
  let w (z : PencilRow F n d y) : ℂ := (moebius F z.2.1.val : ℂ)*a z
  rw [Finset.sum_filter]
  change (∑ z ∈ S, if rowShift F n d y slope z=h then w z else 0) = _
  have he (z : PencilRow F n d y) :
      (if rowShift F n d y slope z=h then w z else 0) =
        ((Fintype.card F : ℂ)^n)⁻¹ * ∑ ℓ : V F n,
          w z * residueChar F ψ (X^n) (ℓ.val*(rowShift F n d y slope z-h)) := by
    calc
      _ = w z*(if rowShift F n d y slope z=h then (1:ℂ) else 0) := by split <;> simp
      _ = _ := by
        rw [actual_shift_character_delta F ψ hψ n d y hn hd slope h hh z,mul_left_comm,Finset.mul_sum]
  let q : ℂ := Fintype.card F
  calc
    _ = ∑ z ∈ S, (q^n)⁻¹ *
        ∑ ℓ : V F n, w z*residueChar F ψ (X^n) (ℓ.val*(rowShift F n d y slope z-h)) :=
      Finset.sum_congr rfl (fun z _ => he z)
    _ = (q^n)⁻¹ * ∑ z ∈ S,
        ∑ ℓ : V F n, w z*residueChar F ψ (X^n) (ℓ.val*(rowShift F n d y slope z-h)) :=
      (Finset.mul_sum ..).symm
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [mul_sub,sub_eq_add_neg,residueChar_additive]
      ring

section CrossSquarefree

open OddTwin.AsymmetricRough

/-- Only right internal squarefreeness is imposed. This is an
independent constraint on (D,J), not a constraint on X. -/
def rightSquarefreeBox (n d y : ℕ) : Finset (PencilRow F n d y) :=
  Finset.univ.filter (fun z=>Squarefree (z.2.2.val*z.2.1.val))

def rightSquarefreeAtShift (n d y : ℕ) (slope : Fˣ) (h : F[X]) :=
  (rightSquarefreeBox F n d y).filter (fun z=>rowShift F n d y slope z=h)

def crossOverlapRows (n d y : ℕ) (slope : Fˣ) (h : F[X]) :=
  (rightSquarefreeAtShift F n d y slope h).filter
    (fun z=>¬Squarefree (z.1.val*(z.2.2.val*z.2.1.val)))

/-- Exact agreement of the original source with the independent
right box after excluding the genuine shared-prime cases. -/
theorem actual_shift_eq_right_box_minus_overlap
    (n d y : ℕ) (slope : Fˣ) (h : F[X]) (h0 : h≠0) :
    (actualRoughRows F n d y slope).filter (fun z=>rowShift F n d y slope z=h) =
      (rightSquarefreeAtShift F n d y slope h).filter
        (fun z=>Squarefree (z.1.val*(z.2.2.val*z.2.1.val))) := by
  ext z
  simp only [actualRoughRows,rightSquarefreeAtShift,rightSquarefreeBox,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨_,hs⟩,he⟩
    exact ⟨⟨hs.of_mul_right,he⟩,hs⟩
  · rintro ⟨⟨_,he⟩,hs⟩
    exact ⟨⟨he ▸ h0,hs⟩,he⟩

private theorem exists_shared_right_prime
    (n d y : ℕ) (slope : Fˣ) (h : F[X]) (h0 : h≠0)
    (z : PencilRow F n d y) (hz : z∈crossOverlapRows F n d y slope h) :
    ∃ p ∈ (factorSet h).filter (fun p=>y<p.natDegree),
      p ∣ z.2.1.val ∨ p ∣ z.2.2.val := by
  obtain ⟨hrow,hbad⟩ := Finset.mem_filter.1 hz
  obtain ⟨hY,hshift⟩ := Finset.mem_filter.1 hrow
  have hsq := (Finset.mem_filter.1 hY).2
  have hnot : ¬ IsRelPrime z.1.val (z.2.2.val*z.2.1.val) := by
    intro he
    exact hbad (squarefree_mul_iff.2 ⟨he,z.1.2.2.1,hsq⟩)
  have hP : ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p∣z.1.val ∧
      p∣z.2.2.val*z.2.1.val := by
    by_contra hno
    apply hnot
    intro f hf hf'
    by_contra hunit
    obtain ⟨p,hpm,hpi,hpd⟩ := f.exists_monic_irreducible_factor hunit
    exact hno ⟨p,hpm,hpi,hpd.trans hf,hpd.trans hf'⟩
  obtain ⟨p,hpm,hpi,hpX,hpY⟩ := hP
  have hh : p∣h := by
    rw [←hshift]
    change p∣z.2.2.val*z.2.1.val-C (slope : F)*z.1.val
    exact dvd_sub hpY (hpX.mul_left _)
  refine ⟨p,Finset.mem_filter.2 ⟨(mem_factorSet h0).2 ⟨hpi,hpm,hh⟩,
    z.1.2.2.2 p ⟨hpm,hpi⟩ hpX⟩,?_⟩
  exact (hpi.prime.dvd_mul.1 hpY).symm

private theorem rough_divisible_monic_box_card (N y : ℕ) (p : F[X])
    (hp : p.Monic) (hy : y<p.natDegree) :
    ((Finset.univ : Finset (Rough F N y)).filter (fun z=>p∣z.val)).card ≤
      (Fintype.card F)^(N-(y+1)) := by
  let S := (Finset.univ : Finset (Rough F N y)).filter (fun z=>p∣z.val)
  by_cases hdeg : p.natDegree≤N
  · let f (z : S) : {Z : M F N // p∣Z.val-0} :=
      ⟨⟨z.val.val,z.val.2.1⟩,by rw [sub_zero]; exact (Finset.mem_filter.1 z.2).2⟩
    have hf : Function.Injective f := by
      intro a b he
      exact Subtype.ext (Subtype.ext
        (congrArg (fun z : {Z : M F N // p∣Z.val-0} => z.val.val) he))
    have hc := Nat.card_le_card_of_injective f hf
    rw [card_monic_congr N p 0 hp hdeg,Nat.card_eq_fintype_card,Fintype.card_coe] at hc
    exact hc.trans (pow_le_pow_right₀ (by exact Fintype.card_pos) (by omega))
  · have hempty : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro z hz
      have h := natDegree_le_of_dvd (Finset.mem_filter.1 hz).2 z.2.1.1.ne_zero
      rw [z.2.1.2] at h
      exact hdeg h
    change S.card≤_
    rw [hempty,Finset.card_empty]
    exact Nat.zero_le _

private theorem rough_card_le_monic_box (N y : ℕ) :
    Fintype.card (Rough F N y) ≤ (Fintype.card F)^N := by
  rw [← OddTwin.card_M F N]
  let f (z : Rough F N y) : M F N := ⟨z.val,z.2.1⟩
  exact Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext (congrArg
    (fun v : M F N => v.val) h))

omit [Fintype F] in
/-- A fixed-h relaxed affine row is uniquely specified by its right
mark and complement, even before the cross-squarefree check. -/
theorem fixed_shift_distinct_by_right (n d y : ℕ) (slope : Fˣ) (h : F[X])
    {z z' : PencilRow F n d y}
    (hz : rowShift F n d y slope z=h) (hz' : rowShift F n d y slope z'=h)
    (he : z.2=z'.2) : z=z' := by
  have hh := hz.trans hz'.symm
  change z.2.2.val*z.2.1.val-C (slope : F)*z.1.val =
    z'.2.2.val*z'.2.1.val-C (slope : F)*z'.1.val at hh
  rw [he] at hh
  have hX : C (slope : F)*z.1.val=C (slope : F)*z'.1.val := by linear_combination -hh
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ (C_ne_zero.mpr slope.ne_zero) hX)) he

private theorem overlap_one_prime_card
    (n d y : ℕ) (slope : Fˣ) (h p : F[X]) (hp : p.Monic) (hy : y<p.natDegree)
    (hd : y<d) (hN : y<n-d) :
    ((crossOverlapRows F n d y slope h).filter
      (fun z=>p∣z.2.1.val ∨ p∣z.2.2.val)).card ≤
      2*(Fintype.card F)^(n-(y+1)) := by
  let B := (crossOverlapRows F n d y slope h).filter
    (fun z : PencilRow F n d y=>p∣z.2.1.val ∨ p∣z.2.2.val)
  let A₁ := (Finset.univ : Finset (Rough F (n-d) y)).filter (fun D=>p∣D.val)
  let A₂ := (Finset.univ : Finset (Rough F d y)).filter (fun J=>p∣J.val)
  let T₁ := A₁ ×ˢ (Finset.univ : Finset (Rough F d y))
  let T₂ := (Finset.univ : Finset (Rough F (n-d) y)) ×ˢ A₂
  let T := T₁∪T₂
  let f (z : B) : ↥T :=
    ⟨z.val.2,by
      have he := (Finset.mem_filter.1 z.2).2
      rcases he with h | h
      · exact Finset.mem_union.2 (.inl (Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩))
      · exact Finset.mem_union.2 (.inr (Finset.mem_product.2
          ⟨Finset.mem_univ _,Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩⟩))⟩
  have hf (z : B) : rowShift F n d y slope z.val=h :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 z.2).1).1).2
  have hinj : Function.Injective f := by
    intro z z' he
    exact Subtype.ext (fixed_shift_distinct_by_right F n d y slope h (hf z) (hf z')
      (congrArg (fun v : ↥T => v.val) he))
  have hc := Fintype.card_le_of_injective f hinj
  have hc' : B.card≤(T₁∪T₂).card := by simpa only [T,Fintype.card_coe] using hc
  have h₁ : T₁.card≤(Fintype.card F)^(n-(y+1)) := by
    unfold T₁
    rw [Finset.card_product,Finset.card_univ]
    refine (Nat.mul_le_mul (rough_divisible_monic_box_card F (n-d) y p hp hy)
      (rough_card_le_monic_box F d y)).trans_eq ?_
    rw [←pow_add]
    congr 1
    omega
  have h₂ : T₂.card≤(Fintype.card F)^(n-(y+1)) := by
    unfold T₂
    rw [Finset.card_product,Finset.card_univ]
    refine (Nat.mul_le_mul (rough_card_le_monic_box F (n-d) y)
      (rough_divisible_monic_box_card F d y p hp hy)).trans_eq ?_
    rw [←pow_add]
    congr 1
    omega
  exact hc'.trans ((Finset.card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans_eq (two_mul _).symm))

/-- Uniform exponential cost of discarding genuine cross-squarefree
failures at the prescribed nonzero h. No relaxation of the internal
right squarefree or the individual rough supports is involved. -/
theorem cross_overlap_card_bound
    (n d y : ℕ) (slope : Fˣ) (h : F[X]) (h0 : h≠0) (hd : y<d) (hN : y<n-d) :
    (crossOverlapRows F n d y slope h).card ≤
      2*(h.natDegree/(y+1))*(Fintype.card F)^(n-(y+1)) := by
  let B := crossOverlapRows F n d y slope h
  let T := (factorSet h).filter (fun p=>y<p.natDegree)
  let Bp (p : F[X]) := B.filter (fun z=>p∣z.2.1.val ∨ p∣z.2.2.val)
  have hcov : B⊆T.biUnion Bp := by
    intro z hz
    obtain ⟨p,hp,h'⟩ := exists_shared_right_prime F n d y slope h h0 z hz
    exact Finset.mem_biUnion.2 ⟨p,hp,Finset.mem_filter.2 ⟨hz,h'⟩⟩
  have hTp (p : F[X]) (hp : p∈T) : p.Monic ∧ Irreducible p ∧ p∣h ∧ y<p.natDegree := by
    have he := (mem_factorSet h0).1 (Finset.mem_filter.1 hp).1
    exact ⟨he.2.1,he.1,he.2.2,(Finset.mem_filter.1 hp).2⟩
  have hT : T.card≤h.natDegree/(y+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2
    have heq : T.filter (fun p=>p∣h)=T := Finset.filter_eq_self.2 fun p hp=>(hTp p hp).2.2.1
    have he := OddTwin.DoubleEmptyUnsharedPrime.excluded_prime_count_mul_lower_degree_le
      T h0 (L:=y+1) (fun p hp => ⟨(hTp p hp).1,(hTp p hp).2.1,(hTp p hp).2.2.2⟩)
    simpa only [heq] using he
  calc
    _ ≤ (T.biUnion Bp).card := Finset.card_le_card hcov
    _ ≤ ∑ p ∈ T,(Bp p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ T,2*(Fintype.card F)^(n-(y+1)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact overlap_one_prime_card F n d y slope h p (hTp p hp).1 (hTp p hp).2.2.2 hd hN
    _ = T.card*(2*(Fintype.card F)^(n-(y+1))) := by simp
    _ ≤ _ := (Nat.mul_le_mul_right _ hT).trans_eq (by ring)

/-- Uniform explicit cost for replacing the source cross-squarefree
condition by the separable right-internal-squarefree support. All
signed coefficients are kept, even on the relaxed side of this comparison. -/
theorem actual_right_box_error
    (n d y : ℕ) (slope : Fˣ) (h : F[X]) (h0 : h≠0) (hd : y<d) (hN : y<n-d)
    (w : PencilRow F n d y→ℂ) (B : ℝ) (hB : 0≤B)
    (hw : ∀ z ∈ rightSquarefreeAtShift F n d y slope h, ‖w z‖≤B) :
    ‖(∑ z ∈ rightSquarefreeAtShift F n d y slope h,w z) -
      ∑ z ∈ (actualRoughRows F n d y slope).filter (fun z=>rowShift F n d y slope z=h), w z‖ ≤
      2*(h.natDegree/(y+1) : ℕ)*(Fintype.card F : ℝ)^(n-(y+1))*B := by
  let R := rightSquarefreeAtShift F n d y slope h
  let Bbad := crossOverlapRows F n d y slope h
  let good (z : PencilRow F n d y) := Squarefree (z.1.val*(z.2.2.val*z.2.1.val))
  have he := Finset.sum_filter_add_sum_filter_not R good w
  rw [actual_shift_eq_right_box_minus_overlap F n d y slope h h0]
  change ‖(∑ z ∈ R,w z)-(∑ z ∈ R.filter good,w z)‖ ≤ _
  rw [←he,add_sub_cancel_left]
  have hcard : (Bbad.card:ℝ) ≤
      2*(h.natDegree/(y+1) : ℕ)*(Fintype.card F : ℝ)^(n-(y+1)) := by
    exact_mod_cast cross_overlap_card_bound F n d y slope h h0 hd hN
  calc
    _ ≤ ∑ _z ∈ Bbad,B :=
      norm_sum_le_of_le _ (fun z hz => hw z (Finset.mem_filter.1 hz).1)
    _ = (Bbad.card : ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB

/-- On the independent right-squarefree box, a one-copy source weight
that separates between X and (D,J) gives this exact Fourier product.
The right factor remains a signed Möbius bilinear sum. No replacement
of its true selection coefficient B by a degree function is made. -/
theorem separate_right_box_frequency (ψ : AddChar F ℂ) (n d y : ℕ) (slope : Fˣ)
    (A : Rough F n y→ℂ) (B : Rough F (n-d) y × Rough F d y→ℂ) (ℓ : V F n) :
    ∑ z ∈ rightSquarefreeBox F n d y,
        (moebius F z.2.1.val : ℂ)*(A z.1*B z.2) *
          residueChar F ψ (X^n) (ℓ.val*rowShift F n d y slope z) =
      (∑ x : Rough F n y,A x * residueChar F ψ (X^n) (-(ℓ.val*(C (slope : F)*x.val)))) *
        ∑ DJ ∈ (Finset.univ : Finset (Rough F (n-d) y × Rough F d y)).filter
          (fun DJ=>Squarefree (DJ.2.val*DJ.1.val)),
            (moebius F DJ.1.val : ℂ)*B DJ*residueChar F ψ (X^n) (ℓ.val*(DJ.2.val*DJ.1.val)) := by
  let R := (Finset.univ : Finset (Rough F (n-d) y × Rough F d y)).filter
    (fun DJ=>Squarefree (DJ.2.val*DJ.1.val))
  have hR : rightSquarefreeBox F n d y =
      (Finset.univ : Finset (Rough F n y)) ×ˢ R := by
    ext z
    simp [R,rightSquarefreeBox]
  rw [hR,Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun DJ _ => ?_)
  change ((moebius F DJ.1.val : ℂ)*(A x*B DJ))*
    residueChar F ψ (X^n) (ℓ.val*(DJ.2.val*DJ.1.val-C (slope : F)*x.val)) = _
  rw [mul_sub,sub_eq_add_neg,residueChar_additive]
  ring


end CrossSquarefree

end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.CrossDSigned
