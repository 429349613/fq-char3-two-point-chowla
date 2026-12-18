module

public import OddTwin.Certs.EmpiricalK4BandScope
public import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic

/-! Exact aggregate Fourier energy for the original hard mark in
the actual monic completion box. It does not estimate the
correlation of these coefficients with the signed cofactor. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.MarkEnergy

open Polynomial OddTwin K4Scope RoughBudget OddTwin.AsymmetricRough
open scoped Classical BigOperators ComplexConjugate

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

private theorem residue_norm_eq_one (ψ : AddChar F ℂ) (Q x : F[X]) :
    ‖residueChar F ψ Q x‖ = 1 := by simp [residueChar]

private theorem residue_conj (ψ : AddChar F ℂ) (Q x : F[X]) :
    conj (residueChar F ψ Q x) = residueChar F ψ Q (-x) := by
  let z := residueChar F ψ Q x
  have hz : ‖z‖ = 1 := residue_norm_eq_one F ψ Q x
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  have h₁ : z * conj z = 1 := by rw [Complex.mul_conj',hz,Complex.ofReal_one,one_pow]
  have h₂ : z * residueChar F ψ Q (-x) = 1 := by
    unfold z residueChar residueCoeff
    rw [← ψ.map_add_eq_mul,neg_modByMonic,coeff_neg,add_neg_cancel,ψ.map_zero_eq_one]
  exact mul_left_cancel₀ hne (h₁.trans h₂.symm)

/-- Pointwise weighted Fourier inversion on the monic subbox. -/
theorem marked_fourier_inverse (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Q : F[X]) (d R : ℕ) (hQ : Q ∈ M F R) (hd : d<R)
    (w : M F d → ℂ) (J : M F d) :
    ∑ ℓ : V F R, residueChar F ψ Q (-(ℓ.val*J.val)) * markedFourier F ψ Q d w ℓ.val =
      ((Fintype.card F : ℂ)^R) * w J := by
  classical
  have hQdeg : Q.degree=(R : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.1.ne_zero,hQ.2]
  have hself (K : M F d) : K.val%ₘQ=K.val := by
    apply (modByMonic_eq_self_iff hQ.1).2
    rw [hQdeg,degree_eq_natDegree K.2.1.ne_zero,K.2.2]
    exact_mod_cast hd
  have he (K : M F d) : K.val%ₘQ=J.val%ₘQ ↔ K=J := by
    rw [hself K,hself J]
    exact Subtype.val_inj
  have hinv := weighted_original_mark_completion F ψ hψ Q J.val d R
    (Nat.zero_le d |>.trans_lt hd) hQ w
  simp only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hinv
  rw [hinv,← mul_assoc,mul_inv_cancel₀
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),one_mul]

/-- Full finite Parseval for the actual weighted monic mark. -/
theorem marked_fourier_parseval (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Q : F[X]) (d R : ℕ) (hQ : Q ∈ M F R) (hd : d<R) (w : M F d → ℂ) :
    ∑ ℓ : V F R, ‖markedFourier F ψ Q d w ℓ.val‖^2 =
      (Fintype.card F : ℝ)^R * ∑ J : M F d, ‖w J‖^2 := by
  classical
  let A (ℓ : V F R) := markedFourier F ψ Q d w ℓ.val
  apply Complex.ofReal_injective
  push_cast
  change (∑ ℓ : V F R, (‖A ℓ‖ : ℂ)^2) =
    (Fintype.card F : ℂ)^R * ∑ J : M F d, (‖w J‖ : ℂ)^2
  calc
    _ = ∑ ℓ : V F R, A ℓ * conj (A ℓ) :=
      Finset.sum_congr rfl (fun ℓ _ => by rw [Complex.mul_conj'])
    _ = ∑ ℓ : V F R, ∑ J : M F d,
        conj (w J)*(residueChar F ψ Q (-(ℓ.val*J.val))*A ℓ) := by
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      conv_lhs => arg 2; unfold A markedFourier
      rw [map_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [map_mul,residue_conj]
      ring
    _ = ∑ J : M F d, conj (w J) *
         ∑ ℓ : V F R, residueChar F ψ Q (-(ℓ.val*J.val))*A ℓ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun J _ => (Finset.mul_sum ..).symm)
    _ = _ := by
      unfold A
      simp_rw [marked_fourier_inverse F ψ hψ Q d R hQ hd w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [← Complex.mul_conj']
      ring

/-- A monic polynomial character on the inherited short frequency
box is constant in the monic argument, by exact short orthogonality
and the equality case of the unit-circle bound. -/
private theorem monic_char_on_short_box (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Q : F[X]) (d R : ℕ) (hQ : Q ∈ M F R) (hd : d<R)
    (J : M F d) (ℓ : V F (R-d)) :
    residueChar F ψ Q (ℓ.val*J.val) = ψ (ℓ.val.coeff (R-d-1)) := by
  classical
  let z (k : V F (R-d)) :=
    ψ (-(k.val.coeff (R-d-1)))*residueChar F ψ Q (k.val*J.val)
  have hNorm (k : V F (R-d)) : ‖z k‖=1 := by simp [z,residue_norm_eq_one]
  have hQdeg : Q.degree=(R : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.1.ne_zero,hQ.2]
  have hself : J.val%ₘQ=J.val := by
    apply (modByMonic_eq_self_iff hQ.1).2
    rw [hQdeg,degree_eq_natDegree J.2.1.ne_zero,J.2.2]
    exact_mod_cast hd
  have horth := monic_box_orthogonality_of_nontrivial_char F ψ hψ (x:=J.val) hQ hd
  simp only [hself,J.2,ite_true] at horth
  let q : ℂ := (Fintype.card F : ℂ)^(R-d)
  change (1 : ℂ) = q⁻¹ * ∑ k : V F (R-d), z k at horth
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hS : (∑ k : V F (R-d), z k) = (Fintype.card F : ℂ)^(R-d) := by
    change _ = q
    calc
      _ = q*(q⁻¹*(∑ k : V F (R-d), z k)) := by rw [← mul_assoc,mul_inv_cancel₀ hq,one_mul]
      _ = _ := by rw [← horth,mul_one]
  have hre (k : V F (R-d)) : (z k).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (hNorm k)
  have hReS : (∑ k : V F (R-d), (z k).re) = (Fintype.card F : ℝ)^(R-d) := by
    have h := congrArg Complex.re hS
    have he : (Fintype.card F : ℂ)^(R-d) = (((Fintype.card F : ℝ)^(R-d) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [he,Complex.ofReal_re] at h
    simpa using h
  have hz : (∑ k : V F (R-d), (1-(z k).re))=0 := by
    rw [Finset.sum_sub_distrib,hReS]
    simp [card_V]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hre k))).1 hz ℓ (by simp)
  have hls : (z ℓ).re = 1 := (sub_eq_zero.mp hzero).symm
  have him : (z ℓ).im=0 := by
    have hq := Complex.normSq_eq_norm_sq (z ℓ)
    rw [hNorm ℓ,one_pow,Complex.normSq_apply,hls] at hq
    nlinarith only [hq,sq_nonneg (z ℓ).im]
  have h1 : z ℓ=1 := Complex.ext (by simpa using hls) (by simpa using him)
  have hψm : ψ (ℓ.val.coeff (R-d-1))*ψ (-(ℓ.val.coeff (R-d-1)))=1 := by
    rw [← ψ.map_add_eq_mul,add_neg_cancel,ψ.map_zero_eq_one]
  dsimp only [z] at h1
  calc
    _ = (ψ (ℓ.val.coeff (R-d-1))*ψ (-(ℓ.val.coeff (R-d-1)))) *
        residueChar F ψ Q (ℓ.val*J.val) := by rw [hψm,one_mul]
    _ = _ := by rw [mul_assoc,h1,mul_one]

/-- Exact short-box energy, for every complex weight on the marked
box. Only the constant (mean) component appears in these modes. -/
theorem marked_fourier_short_energy (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Q : F[X]) (d R : ℕ) (hQ : Q ∈ M F R) (hd : d<R) (w : M F d → ℂ) :
    ∑ ℓ : V F (R-d), ‖markedFourier F ψ Q d w ℓ.val‖^2 =
      (Fintype.card F : ℝ)^(R-d) * ‖∑ J : M F d, w J‖^2 := by
  classical
  have he (ℓ : V F (R-d)) :
      markedFourier F ψ Q d w ℓ.val =
        (∑ J : M F d, w J)*ψ (ℓ.val.coeff (R-d-1)) := by
    unfold markedFourier
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun J _ => by rw [monic_char_on_short_box F ψ hψ Q d R hQ hd J ℓ])
  simp [he,card_V,nsmul_eq_mul]

/-- The actual extra frequencies omitted by the unweighted
top-digit completion. -/
def longMarkedEnergy (ψ : AddChar F ℂ) (Q : F[X]) (d R : ℕ) (w : M F d → ℂ) : ℝ := by
  classical
  exact ∑ ℓ ∈ (Finset.univ : Finset (V F R)).filter (fun ℓ => ℓ.val ∉ V F (R-d)),
    ‖markedFourier F ψ Q d w ℓ.val‖^2

private def shortEmbedding (R d : ℕ) : V F (R-d) ↪ V F R where
  toFun ℓ := ⟨ℓ.val,Polynomial.mem_degreeLT.2
    ((Polynomial.mem_degreeLT.1 ℓ.2).trans_le (by exact_mod_cast Nat.sub_le R d))⟩
  inj' a b he := Subtype.ext (congrArg (fun l : V F R => l.val) he)

theorem marked_long_energy_add_short (ψ : AddChar F ℂ)
    (Q : F[X]) (d R : ℕ) (w : M F d → ℂ) :
    longMarkedEnergy F ψ Q d R w + (∑ ℓ : V F (R-d), ‖markedFourier F ψ Q d w ℓ.val‖^2) =
      ∑ ℓ : V F R, ‖markedFourier F ψ Q d w ℓ.val‖^2 := by
  classical
  let S : Finset (V F R) := Finset.univ
  have he : (Finset.univ : Finset (V F (R-d))).map (shortEmbedding F R d) =
      S.filter (fun ℓ => ℓ.val ∈ V F (R-d)) := by
    ext ℓ
    constructor
    · intro h
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,k.2⟩
    · intro h
      refine Finset.mem_map.2 ⟨⟨ℓ.val,(Finset.mem_filter.1 h).2⟩,Finset.mem_univ _,?_⟩
      exact Subtype.ext rfl
  let f (ℓ : V F R) := ‖markedFourier F ψ Q d w ℓ.val‖^2
  change (∑ ℓ ∈ S.filter (fun ℓ => ℓ.val ∉ V F (R-d)), f ℓ) +
    (∑ ℓ : V F (R-d), f (shortEmbedding F R d ℓ)) = ∑ ℓ ∈ S, f ℓ
  rw [← Finset.sum_map,he,add_comm]
  exact Finset.sum_filter_add_sum_filter_not S (fun ℓ => ℓ.val ∈ V F (R-d)) f

/-- At zero frequency the hard weight projects onto its full-box
mean. Consequently the centered weight has zero inherited short
energy, not merely a nonzero extra mode. -/
theorem mean_zero_mark_all_energy_long
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : F[X]) (d R : ℕ)
    (hQ : Q ∈ M F R) (hd : d<R) (w : M F d → ℂ) (hw : (∑ J : M F d, w J)=0) :
    longMarkedEnergy F ψ Q d R w =
      (Fintype.card F : ℝ)^R * ∑ J : M F d, ‖w J‖^2 := by
  have he := marked_long_energy_add_short F ψ Q d R w
  rw [marked_fourier_short_energy F ψ hψ Q d R hQ hd w,hw,
    norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero,
    marked_fourier_parseval F ψ hψ Q d R hQ hd w] at he
  exact he

private def hardSupport (d y : ℕ) : Finset (M F d) := Finset.univ.filter (fun J => J.val ∈ Rough F d y)

private theorem hardSupport_card (d y : ℕ) :
    (hardSupport F d y).card = Fintype.card (Rough F d y) := by
  classical
  let e : (hardSupport F d y : Type _) ≃ Rough F d y :=
    { toFun := fun J => ⟨J.val.val, (Finset.mem_filter.1 J.2).2⟩
      invFun := fun J => ⟨⟨J.val,J.2.1⟩,Finset.mem_filter.2 ⟨Finset.mem_univ _,J.2⟩⟩
      left_inv := fun J => Subtype.ext (Subtype.ext rfl)
      right_inv := fun J => Subtype.ext rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

private theorem hard_support_cauchy (d y : ℕ) (w : M F d → ℂ)
    (hw : ∀ J : M F d, J.val ∉ Rough F d y → w J=0) :
    ‖∑ J : M F d, w J‖^2 ≤ (Fintype.card (Rough F d y) : ℝ) * ∑ J : M F d, ‖w J‖^2 := by
  classical
  let S := hardSupport F d y
  have hzero (J : M F d) (hJ : J ∉ S) : w J = 0 := by
    apply hw
    intro he
    exact hJ (Finset.mem_filter.2 ⟨Finset.mem_univ _,he⟩)
  have hsum : (∑ J : M F d, w J) = ∑ J ∈ S, w J :=
    (Finset.sum_subset (Finset.subset_univ S) (fun J _ hJ => hzero J hJ)).symm
  have hs : (∑ J ∈ S, ‖w J‖)^2 ≤ (S.card : ℝ) * ∑ J ∈ S, ‖w J‖^2 := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun J => ‖w J‖)
        (f := fun _ => (1 : ℝ)) (g := fun J => ‖w J‖^2) S
        (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun J _ => by simp))
  rw [hsum]
  calc
    _ ≤ (∑ J ∈ S, ‖w J‖)^2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ _ := hs.trans (by
      rw [show S.card=Fintype.card (Rough F d y) from hardSupport_card F d y]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _))
        (Nat.cast_nonneg _))

/-- Any actual hard-mark weight is overwhelmingly long in the
relevant Hilbert norm. This is uniform in the modulus and in the
weight, not just a witness of nonzero long support. -/
theorem hard_mark_long_energy_lower (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Q : F[X]) (d R y : ℕ) (hQ : Q ∈ M F R) (hd : d<R) (hy : y<d)
    (w : M F d → ℂ)
    (hw : ∀ J : M F d, J.val ∉ Rough F d y → w J=0) :
    (1-1/(y+1 : ℝ)) * (∑ ℓ : V F R, ‖markedFourier F ψ Q d w ℓ.val‖^2) ≤
      longMarkedEnergy F ψ Q d R w := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  let L := longMarkedEnergy F ψ Q d R w
  let S := ∑ ℓ : V F (R-d), ‖markedFourier F ψ Q d w ℓ.val‖^2
  let E := ∑ ℓ : V F R, ‖markedFourier F ψ Q d w ℓ.val‖^2
  have hzero : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hh : L+S=E := marked_long_energy_add_short F ψ Q d R w
  have hShort : S ≤ roughMass F d y * E := by
    dsimp only [S,E]
    rw [marked_fourier_short_energy F ψ hψ Q d R hQ hd w,
      marked_fourier_parseval F ψ hψ Q d R hQ hd w]
    calc
      _ ≤ q^(R-d)*((Fintype.card (Rough F d y) : ℝ)*∑ J : M F d, ‖w J‖^2) :=
        mul_le_mul_of_nonneg_left (hard_support_cauchy F d y w hw) (pow_nonneg hq.le _)
      _ = _ := by
        have he : q^R = q^(R-d)*q^d := by rw [← pow_add,Nat.sub_add_cancel hd.le]
        unfold roughMass
        change _ = ((Fintype.card (Rough F d y) : ℝ)/q^d) * (q^R*∑ J : M F d, ‖w J‖^2)
        rw [he]
        field_simp [hq.ne']
  have hden := rough_mass_le_inv_cutoff F d y hy
  have hS := hShort.trans (mul_le_mul_of_nonneg_right hden hzero)
  change (1-1/(y+1 : ℝ))*E ≤ L
  linarith only [hh,hS]

section ShiftPencil

open OddTwin.MinimalPrimeStrip

/-- Center an actual hard mark relative to the weaker rough box,
not relative to a fictitious population without roughness. -/
def roughMarkMean (d y : ℕ) (w : Rough F d y → ℝ) : ℝ :=
  (∑ J : Rough F d y, w J)/(Fintype.card (Rough F d y) : ℝ)

def centeredRoughMark (d y : ℕ) (w : Rough F d y → ℝ) (J : Rough F d y) : ℝ :=
  w J - roughMarkMean F d y w

theorem centered_rough_mark_sum_zero (d y : ℕ) (w : Rough F d y → ℝ) :
    (∑ J : Rough F d y, centeredRoughMark F d y w J) = 0 := by
  classical
  let q := Fintype.card (Rough F d y)
  by_cases h : q=0
  · have _ : IsEmpty (Rough F d y) := (Fintype.card_eq_zero_iff.1 h)
    simp
  · unfold centeredRoughMark roughMarkMean
    rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hq : (Fintype.card (Rough F d y) : ℝ)≠0 := Nat.cast_ne_zero.2 h
    field_simp [hq]
    ring

private theorem centered_rough_abs_le_one (d y : ℕ) (w : Rough F d y → ℝ)
    (hw : ∀ J, 0 ≤ w J ∧ w J ≤ 1) (J : Rough F d y) :
    |centeredRoughMark F d y w J| ≤ 1 := by
  have hq : (0 : ℝ) < Fintype.card (Rough F d y) := by
    have _ : Nonempty (Rough F d y) := ⟨J⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  have hmean₀ : 0 ≤ roughMarkMean F d y w :=
    div_nonneg (Finset.sum_nonneg fun K _ => (hw K).1) hq.le
  have hmean₁ : roughMarkMean F d y w ≤ 1 := by
    apply (div_le_iff₀ hq).2
    have h := Finset.sum_le_sum (s := Finset.univ) (fun K _ => (hw K).2)
    simpa using h
  apply abs_le.2
  unfold centeredRoughMark
  exact ⟨by linarith only [(hw J).1,hmean₁],by linarith only [(hw J).2,hmean₀]⟩

/-- This projection centers within the rough mark box, with zero
extension to the full monic space. Its constant part retains the
weaker roughness rather than dropping it. -/
def centeredRoughFourierWeight (d y : ℕ) (w : Rough F d y → ℝ) (J : M F d) : ℂ := by
  classical
  exact if hJ : J.val ∈ Rough F d y then (centeredRoughMark F d y w ⟨J.val,hJ⟩ : ℂ) else 0

theorem centered_rough_fourier_weight_sum_zero (d y : ℕ) (w : Rough F d y → ℝ) :
    (∑ J : M F d, centeredRoughFourierWeight F d y w J) = 0 := by
  classical
  let S := hardSupport F d y
  have he : (∑ J ∈ S, centeredRoughFourierWeight F d y w J) =
      ∑ J : M F d, centeredRoughFourierWeight F d y w J := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro J _ hJ
    have h : J.val ∉ Rough F d y := fun h => hJ (Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩)
    simp [centeredRoughFourierWeight,h]
  rw [← he,← Finset.sum_attach]
  let e : (S : Type _) ≃ Rough F d y :=
    { toFun := fun J => ⟨J.val.val, (Finset.mem_filter.1 J.2).2⟩
      invFun := fun J => ⟨⟨J.val,J.2.1⟩,Finset.mem_filter.2 ⟨Finset.mem_univ _,J.2⟩⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  calc
    _ = ∑ J ∈ S.attach, (centeredRoughMark F d y w (e J) : ℂ) := by
      refine Finset.sum_congr rfl (fun J _ => ?_)
      simp [centeredRoughFourierWeight,(Finset.mem_filter.1 J.2).2,e]
    _ = ∑ J : Rough F d y, (centeredRoughMark F d y w J : ℂ) :=
      by rw [Finset.attach_eq_univ]; exact e.sum_comp (fun J : Rough F d y => (centeredRoughMark F d y w J : ℂ))
    _ = _ := by rw [← Complex.ofReal_sum,centered_rough_mark_sum_zero,Complex.ofReal_zero]

/-- Thus centering a hard mark *within the actual weaker rough
population* removes all inherited short modes exactly. -/
theorem centered_rough_mark_only_long_modes
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : F[X])
    (d R y : ℕ) (hQ : Q ∈ M F R) (hd : d<R) (w : Rough F d y → ℝ) :
    longMarkedEnergy F ψ Q d R (centeredRoughFourierWeight F d y w) =
      (Fintype.card F : ℝ)^R * ∑ J : M F d, ‖centeredRoughFourierWeight F d y w J‖^2 :=
  mean_zero_mark_all_energy_long F ψ hψ Q d R hQ hd _ (centered_rough_fourier_weight_sum_zero F d y w)

/-- Genuine affine shift pencil with fixed X and fixed product
D=WC, and variable original mark J. -/
def pencilShift (n d y : ℕ) (slope : Fˣ) (X : M F n) (D : M F (n-d))
    (J : Rough F d y) : F[X] :=
  J.val*D.val - Polynomial.C (slope : F)*X.val

omit [Fintype F] in
theorem pencil_shift_injective (n d y : ℕ) (slope : Fˣ) (X : M F n) (D : M F (n-d)) :
    Function.Injective (pencilShift F n d y slope X D) := by
  intro J J' hh
  apply Subtype.ext
  change J.val*D.val - C (slope : F)*X.val = J'.val*D.val-C (slope : F)*X.val at hh
  exact mul_right_cancel₀ D.2.1.ne_zero (add_right_cancel (by simpa only [sub_eq_add_neg] using hh))

omit [Fintype F] in
/-- Every nonzero member of the pencil is admissible for the same
slope. This includes the case of a nonzero leading shift digit. -/
theorem nonzero_pencil_shift_admissible (n d y : ℕ) (slope : Fˣ)
    (X : M F n) (D : M F (n-d)) (hd : d ≤ n) (J : Rough F d y)
    (h : pencilShift F n d y slope X D J ≠ 0) :
    pencilShift F n d y slope X D J ∈ admissibleShift F n slope := by
  refine ⟨h,?_⟩
  have hY : J.val*D.val ∈ M F n := by
    refine ⟨J.2.1.1.mul D.2.1,?_⟩
    rw [J.2.1.1.natDegree_mul D.2.1,J.2.1.2,D.2.2,Nat.add_sub_of_le hd]
  have hY' := (mem_M_iff_sub_X_pow_mem_V F).1 hY
  have hX' := (mem_M_iff_sub_X_pow_mem_V F).1 X.2
  have hs :
      pencilShift F n d y slope X D J - C (1-(slope : F)) * Polynomial.X^n =
        (J.val*D.val-Polynomial.X^n) - (slope : F) • (X.val-Polynomial.X^n) := by
    rw [← C_mul']
    simp only [pencilShift,map_sub,C_1,sub_mul,one_mul]
    ring
  rw [hs]
  exact (V F n).sub_mem hY' ((V F n).smul_mem (slope : F) hX')

omit [Fintype F] in
/-- Exact change of variables from the original rough marks to
their affine shifts, with all finite weights retained. -/
theorem pencil_mark_sum_eq_shift_sum (n d y : ℕ) (slope : Fˣ)
    (X : M F n) (D : M F (n-d)) (S : Finset (Rough F d y)) (w : Rough F d y → ℝ) :
    (∑ J ∈ S, w J) =
      ∑ h ∈ S.image (pencilShift F n d y slope X D),
        ∑ J ∈ S.filter (fun J => pencilShift F n d y slope X D J=h), w J := by
  exact (Finset.sum_fiberwise_of_maps_to (fun J hJ =>
    Finset.mem_image_of_mem (pencilShift F n d y slope X D) hJ) w).symm

/-- On the whole actual (unthinned) pencil the added centered
hard-mark weight cancels exactly as a signed aggregate in shift. -/
theorem centered_rough_pencil_sum_zero (n d y : ℕ) (slope : Fˣ)
    (X : M F n) (D : M F (n-d)) (w : Rough F d y → ℝ) :
    (∑ h ∈ (Finset.univ : Finset (Rough F d y)).image (pencilShift F n d y slope X D),
        ∑ J ∈ (Finset.univ : Finset (Rough F d y)).filter
          (fun J => pencilShift F n d y slope X D J=h), centeredRoughMark F d y w J) = 0 := by
  rw [← pencil_mark_sum_eq_shift_sum]
  exact centered_rough_mark_sum_zero F d y w

private theorem rough_box_divisible_card_le (d y : ℕ) (p : F[X]) (hp : p.Monic)
    (hy : y < p.natDegree) :
    ((Finset.univ : Finset (Rough F d y)).filter (fun J => p ∣ J.val)).card ≤
      (Fintype.card F)^(d-(y+1)) := by
  classical
  let S := (Finset.univ : Finset (Rough F d y)).filter (fun J => p ∣ J.val)
  by_cases hpd : p.natDegree ≤ d
  · let f (J : S) : {J : M F d // p ∣ J.val-0} :=
      ⟨⟨J.val.val,J.val.2.1⟩,by simpa only [sub_zero] using (Finset.mem_filter.1 J.2).2⟩
    have hcard := Nat.card_le_card_of_injective f (fun J K h =>
      Subtype.ext (Subtype.ext (congrArg (fun Z : {J : M F d // p ∣ J.val-0} => Z.val.val) h)))
    rw [card_monic_congr d p 0 hp hpd,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
    exact hcard.trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
  · have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 (fun J hJ =>
      hpd (J.2.1.2 ▸ natDegree_le_of_dvd (Finset.mem_filter.1 hJ).2 J.2.1.1.ne_zero))
    change S.card ≤ _
    simp [he]

/-- Omitting the zero shift and any prescribed rough divisor
collisions costs at most the number of those full-box events.
This is a uniform *mean over the pencil*, not cancellation at
a chosen shift. -/
theorem centered_pencil_coprimality_cost (n d y : ℕ) (slope : Fˣ)
    (X : M F n) (D : M F (n-d)) (P : Finset F[X]) (w : Rough F d y → ℝ)
    (hP : ∀ p ∈ P, p.Monic ∧ y < p.natDegree)
    (hw : ∀ J, 0 ≤ w J ∧ w J ≤ 1) :
    let S := (Finset.univ : Finset (Rough F d y)).filter (fun J =>
      pencilShift F n d y slope X D J ≠ 0 ∧ ∀ p ∈ P, ¬ p ∣ J.val)
    |∑ h ∈ S.image (pencilShift F n d y slope X D),
      ∑ J ∈ S.filter (fun J => pencilShift F n d y slope X D J=h),
        centeredRoughMark F d y w J| ≤
      (P.card : ℝ)*(Fintype.card F : ℝ)^(d-(y+1))+1 := by
  classical
  dsimp only
  let Z := (Finset.univ : Finset (Rough F d y)).filter (fun J => pencilShift F n d y slope X D J=0)
  let C (p : F[X]) := (Finset.univ : Finset (Rough F d y)).filter (fun J => p ∣ J.val)
  let B := Z ∪ P.biUnion C
  let S := (Finset.univ : Finset (Rough F d y)).filter (fun J =>
    pencilShift F n d y slope X D J ≠ 0 ∧ ∀ p ∈ P, ¬ p ∣ J.val)
  have hS : S = Finset.univ \ B := by
    ext J
    simp [S,B,Z,C,not_or]
  change |∑ h ∈ S.image (pencilShift F n d y slope X D),
    ∑ J ∈ S.filter (fun J => pencilShift F n d y slope X D J=h),
      centeredRoughMark F d y w J| ≤ _
  rw [← pencil_mark_sum_eq_shift_sum,hS]
  have he := Finset.sum_sdiff (s₁ := B)
    (f := centeredRoughMark F d y w) (Finset.subset_univ B)
  rw [centered_rough_mark_sum_zero] at he
  have hsum : (∑ J ∈ Finset.univ \ B, centeredRoughMark F d y w J) =
      -(∑ J ∈ B, centeredRoughMark F d y w J) := by linarith only [he]
  rw [hsum,abs_neg]
  have hZ : Z.card ≤ 1 := Finset.card_le_one.2 fun J hJ K hK =>
    pencil_shift_injective F n d y slope X D
      ((Finset.mem_filter.1 hJ).2.trans (Finset.mem_filter.1 hK).2.symm)
  have hC (p) (hp : p ∈ P) : (C p).card ≤ (Fintype.card F)^(d-(y+1)) :=
    rough_box_divisible_card_le F d y p (hP p hp).1 (hP p hp).2
  have hB : B.card ≤ 1+P.card*(Fintype.card F)^(d-(y+1)) := by
    calc
      _ ≤ Z.card+(P.biUnion C).card := Finset.card_union_le Z (P.biUnion C)
      _ ≤ 1+∑ p ∈ P,(C p).card := Nat.add_le_add hZ (Finset.card_biUnion_le (s := P) (t := C))
      _ ≤ _ := by
        apply Nat.add_le_add_left
        simpa using (Finset.sum_le_sum hC)
  calc
    _ ≤ ∑ _J ∈ B, (1 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun J _ =>
        centered_rough_abs_le_one F d y w hw J))
    _ = (B.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (by omega : B.card ≤ P.card*(Fintype.card F)^(d-(y+1))+1)

omit [Fintype F] in
/-- The prescribed divisors really suffice to give squarefree
actual affine pairs when they include the factor labels of XD.
The nonzero-shift condition is handled separately. -/
theorem rough_pencil_product_squarefree (n d y : ℕ)
    (X : Rough F n y) (D : Rough F (n-d) y) (J : Rough F d y)
    (hXD : Squarefree (X.val*D.val))
    (hJ : ∀ p ∈ factorSet X.val ∪ factorSet D.val, ¬ p ∣ J.val) :
    Squarefree (X.val*(J.val*D.val)) := by
  have hrel : IsRelPrime (X.val*D.val) J.val := by
    intro c hcD hcJ
    by_contra hc
    obtain ⟨p,hpm,hpi,hpc⟩ := c.exists_monic_irreducible_factor hc
    have hp : p ∣ X.val*D.val := hpc.trans hcD
    rcases hpi.prime.dvd_mul.1 hp with hX | hD
    · apply hJ p _ (hpc.trans hcJ)
      exact Finset.mem_union.2 (.inl ((mem_factorSet X.2.1.1.ne_zero).2 ⟨hpi,hpm,hX⟩))
    · apply hJ p _ (hpc.trans hcJ)
      exact Finset.mem_union.2 (.inr ((mem_factorSet D.2.1.1.ne_zero).2 ⟨hpi,hpm,hD⟩))
  have he := squarefree_mul_iff.2 ⟨hrel,hXD,J.2.2.1⟩
  simpa only [mul_assoc,mul_comm D.val J.val] using he

omit [Fintype F] in
/-- The marked product which generates the pencil is the actual
affine image, not an independent second sample. -/
theorem pencil_affine_recovers_marked_product (n d y : ℕ) (slope : Fˣ)
    (X : M F n) (D : M F (n-d)) (J : Rough F d y) :
    affine F slope (pencilShift F n d y slope X D J) X.val = J.val*D.val := by
  unfold affine pencilShift
  ring

/-- Literal selected-cofactor pencil in the rough empirical sample.
All retained shifts are admissible and all paired polynomials are
squarefree and weakly rough. The centered hard weight has only the
explicit omitted-collision bound in its signed *shift aggregate*. -/
theorem centered_actual_rough_pencil_bound
    (n d y : ℕ) (slope : Fˣ) (X : Rough F n y) (D : Rough F (n-d) y)
    (hd : d ≤ n) (hXD : Squarefree (X.val*D.val)) (w : Rough F d y → ℝ)
    (hw : ∀ J, 0 ≤ w J ∧ w J ≤ 1) :
    let X₀ : M F n := ⟨X.val,X.2.1⟩
    let D₀ : M F (n-d) := ⟨D.val,D.2.1⟩
    let P := factorSet X.val ∪ factorSet D.val
    let S := (Finset.univ : Finset (Rough F d y)).filter (fun J =>
      pencilShift F n d y slope X₀ D₀ J ≠ 0 ∧ ∀ p ∈ P, ¬ p ∣ J.val)
    (∀ J ∈ S, pencilShift F n d y slope X₀ D₀ J ∈ admissibleShift F n slope ∧
      affine F slope (pencilShift F n d y slope X₀ D₀ J) X.val ∈ Rough F n y ∧
      Squarefree (X.val * affine F slope (pencilShift F n d y slope X₀ D₀ J) X.val)) ∧
    |∑ h ∈ S.image (pencilShift F n d y slope X₀ D₀),
      ∑ J ∈ S.filter (fun J => pencilShift F n d y slope X₀ D₀ J=h),
        centeredRoughMark F d y w J| ≤
      ((n/(y+1)+(n-d)/(y+1) : ℕ) : ℝ)*(Fintype.card F : ℝ)^(d-(y+1))+1 := by
  classical
  dsimp only
  let X₀ : M F n := ⟨X.val,X.2.1⟩
  let D₀ : M F (n-d) := ⟨D.val,D.2.1⟩
  let P := factorSet X.val ∪ factorSet D.val
  let S := (Finset.univ : Finset (Rough F d y)).filter (fun J =>
    pencilShift F n d y slope X₀ D₀ J ≠ 0 ∧ ∀ p ∈ P, ¬ p ∣ J.val)
  change (∀ J ∈ S, _) ∧ |∑ h ∈ S.image (pencilShift F n d y slope X₀ D₀),
      ∑ J ∈ S.filter (fun J => pencilShift F n d y slope X₀ D₀ J=h),
        centeredRoughMark F d y w J| ≤ _
  constructor
  · intro J hJ
    obtain ⟨hz,hp⟩ := (Finset.mem_filter.1 hJ).2
    have hsame : affine F slope (pencilShift F n d y slope X₀ D₀ J) X.val = J.val*D.val :=
      pencil_affine_recovers_marked_product F n d y slope X₀ D₀ J
    have hsq := rough_pencil_product_squarefree F n d y X D J hXD hp
    rw [hsame]
    refine ⟨nonzero_pencil_shift_admissible F n d y slope X₀ D₀ hd J hz, ?_, hsq⟩
    refine ⟨⟨J.2.1.1.mul D.2.1.1,?_⟩,hsq.of_mul_right,?_⟩
    · rw [J.2.1.1.natDegree_mul D.2.1.1,J.2.1.2,D.2.1.2,Nat.add_sub_of_le hd]
    · intro p hp hdiv
      rcases hp.2.prime.dvd_mul.1 hdiv with he | he
      · exact J.2.2.2 p hp he
      · exact D.2.2.2 p hp he
  · have hP (p : F[X]) (hp : p ∈ P) : p.Monic ∧ y<p.natDegree := by
      rcases Finset.mem_union.1 hp with hx | hD
      · obtain ⟨hi,hm,hdv⟩ := (mem_factorSet X.2.1.1.ne_zero).1 hx
        exact ⟨hm,X.2.2.2 p ⟨hm,hi⟩ hdv⟩
      · obtain ⟨hi,hm,hdv⟩ := (mem_factorSet D.2.1.1.ne_zero).1 hD
        exact ⟨hm,D.2.2.2 p ⟨hm,hi⟩ hdv⟩
    have hcount : P.card ≤ n/(y+1)+(n-d)/(y+1) :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add (rough_factor_labels_le F n y X) (rough_factor_labels_le F (n-d) y D))
    refine (centered_pencil_coprimality_cost F n d y slope X₀ D₀ P w hP hw).trans ?_
    gcongr

end ShiftPencil

end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.MarkEnergy
