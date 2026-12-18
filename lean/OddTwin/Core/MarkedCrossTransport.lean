module

public import OddTwin.Core.SameDLocalCompletion
public import OddTwin.Core.CommonSmoothingShift
public import OddTwin.Core.ConditionalSmoothingBox

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Actual two-copy cross transport and its narrower valid repair

Cross multiplying produces a common-slope comparison, but the
transported denominator DG shares a forced factor with each numerator.
Using D alone is algebraically valid only on the shorter invariant
shift subspace. The degree cost and the change of the signed weight
are accounted for separately.
-/

open Polynomial UniqueFactorizationMonoid
open OddTwin.CartierWronskian (wronskian wronskian_add_char_power monic_resultant_add_mul)
open OddTwin.SameDLocalCompletion (sameD_step_mem residueEquiv card_residue_fibre)
open OddTwin.ConditionalSmoothingBox (mem_monic_add_box)

namespace OddTwin.MarkedCrossTransport

@[expose] public section

variable {F : Type*} [Field F]

theorem wronskian_common_factor (B U H : F[X]) :
    wronskian (B * H) (U * H) = H ^ 2 * wronskian B U := by
  simp only [wronskian, derivative_mul]
  ring

theorem transported_wronskians (D G₁ G₂ C₁ C₂ : F[X]) :
    wronskian (D * (G₁ * G₂)) (C₁ * G₂) = G₂ ^ 2 * wronskian (D * G₁) C₁ ∧
    wronskian (D * (G₁ * G₂)) (C₂ * G₁) = G₁ ^ 2 * wronskian (D * G₂) C₂ := by
  constructor
  · simpa only [mul_assoc] using wronskian_common_factor (D * G₁) C₁ G₂
  · simpa only [mul_assoc, mul_comm G₂ G₁] using wronskian_common_factor (D * G₂) C₂ G₁

theorem transported_resultant_left_zero {D G₁ G₂ C₁ : F[X]}
    (hDG : D * (G₁ * G₂) ≠ 0) (hG₂ : ¬ IsUnit G₂) :
    (D * (G₁ * G₂)).resultant (C₁ * G₂) = 0 := by
  refine resultant_eq_zero_iff.mpr ⟨Or.inl hDG, fun hc => hG₂ (hc.isUnit_of_dvd' ?_ ?_)⟩
  · exact (dvd_mul_left G₂ G₁).trans (dvd_mul_left _ D)
  · exact dvd_mul_left _ _

theorem transported_resultants_zero {D G₁ G₂ C₁ C₂ : F[X]}
    (hDG : D * (G₁ * G₂) ≠ 0) (hG₁ : ¬ IsUnit G₁) (hG₂ : ¬ IsUnit G₂) :
    (D * (G₁ * G₂)).resultant (C₁ * G₂) = 0 ∧
    (D * (G₁ * G₂)).resultant (C₂ * G₁) = 0 := by
  exact ⟨transported_resultant_left_zero hDG hG₂,
    by
      have hn : D * (G₂ * G₁) ≠ 0 := by rwa [mul_comm G₂ G₁]
      have h : (D * (G₂ * G₁)).resultant (C₂ * G₁) = 0 := transported_resultant_left_zero hn hG₁
      rwa [mul_comm G₂ G₁] at h⟩

theorem actual_transported_difference {E₁ E₂ J₁ J₂ H A C₁ C₂ : F[X]}
    (h₁ : E₁ * A + J₁ * C₁ = H) (h₂ : E₂ * A + J₂ * C₂ = H) :
    C₁ * (E₂ * J₁) - C₂ * (E₁ * J₂) = (E₂ - E₁) * H := by
  linear_combination E₂ * h₁ - E₁ * h₂

theorem transported_same_affine_slope (G₁ G₂ C₁ C₂ x : F[X]) :
    (C₁ - G₁ * x) * G₂ = C₁ * G₂ - (G₁ * G₂) * x ∧
    (C₂ - G₂ * x) * G₁ = C₂ * G₁ - (G₁ * G₂) * x := by
  constructor <;> ring

theorem matched_cofactors_coprime_own_denominators
    {E₁ E₂ J₁ J₂ H A C₁ C₂ : F[X]}
    (h₁ : E₁ * A + J₁ * C₁ = H) (h₂ : E₂ * A + J₂ * C₂ = H)
    (hE₁ : IsCoprime E₁ H) (hE₂ : IsCoprime E₂ H)
    (hJ₁ : IsCoprime J₁ ((E₂ - E₁) * H)) (hJ₂ : IsCoprime J₂ ((E₂ - E₁) * H)) :
    IsCoprime (E₁ * J₂) C₁ ∧ IsCoprime (E₂ * J₁) C₂ := by
  have hE₁C : IsCoprime E₁ C₁ := by
    obtain ⟨a,b,h⟩ := hE₁
    refine ⟨a + b*A, b*J₁, ?_⟩
    linear_combination h + b*h₁
  have hE₂C : IsCoprime E₂ C₂ := by
    obtain ⟨a,b,h⟩ := hE₂
    refine ⟨a + b*A, b*J₂, ?_⟩
    linear_combination h + b*h₂
  have hd := actual_transported_difference h₁ h₂
  have hJ₂C : IsCoprime J₂ C₁ := by
    obtain ⟨a,b,h⟩ := hJ₂
    refine ⟨a - b*E₁*C₂, b*E₂*J₁, ?_⟩
    linear_combination h + b*hd
  have hJ₁C : IsCoprime J₁ C₂ := by
    obtain ⟨a,b,h⟩ := hJ₁
    refine ⟨a + b*E₂*C₁, -b*E₁*J₂, ?_⟩
    linear_combination h + b*hd
  exact ⟨hE₁C.mul_left hJ₂C, hE₂C.mul_left hJ₁C⟩

/-- Removing the cross factors does not turn two distinct monic slopes
into an affine translate over the base field, even on the first two
rows of any nontrivial coefficient box. -/
theorem no_base_field_affine_comparison {m : ℕ} (hm : 0 < m)
    {G₁ G₂ C₁ C₂ : F[X]} (hG₁ : G₁.Monic) (hG₂ : G₂.Monic) (hne : G₁ ≠ G₂) :
    ¬ ∃ a : F, ∃ H : F[X], ∀ x : V F m, C₂ - G₂ * x.1 = C a * (C₁ - G₁ * x.1) + H := by
  rintro ⟨a, H, h⟩
  have h₀ := h 0
  have hone : (1 : F[X]) ∈ V F m := by
    rw [Polynomial.mem_degreeLT, degree_one]
    exact_mod_cast hm
  have h₁ := h ⟨1, hone⟩
  change C₂ - G₂ * 0 = C a * (C₁ - G₁ * 0) + H at h₀
  change C₂ - G₂ * 1 = C a * (C₁ - G₁ * 1) + H at h₁
  have hSlope : G₂ = C a * G₁ := by linear_combination h₀ - h₁
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, C_0, zero_mul] at hSlope
    exact hG₂.ne_zero hSlope
  have hLead := congrArg leadingCoeff hSlope
  rw [hG₂.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hG₁.leadingCoeff, mul_one] at hLead
  exact hne (by simpa only [← hLead, C_1, one_mul] using hSlope.symm)

open scoped Classical in
theorem transported_moebius_product {G₁ G₂ C₁ C₂ : F[X]}
    (h₁ : IsCoprime C₁ G₂) (h₂ : IsCoprime C₂ G₁) :
    UniqueFactorizationMonoid.moebius (C₁ * G₂) * UniqueFactorizationMonoid.moebius (C₂ * G₁) =
      (UniqueFactorizationMonoid.moebius C₁ * UniqueFactorizationMonoid.moebius C₂) * (UniqueFactorizationMonoid.moebius G₁ * UniqueFactorizationMonoid.moebius G₂) := by
  rw [h₁.isRelPrime.moebius_mul, h₂.isRelPrime.moebius_mul]
  ring

theorem ordinary_transported_resultants_ne_zero {D G₁ G₂ C₁ C₂ : F[X]}
    (hDG₁ : IsCoprime D G₁) (hDG₂ : IsCoprime D G₂)
    (hDC₁ : IsCoprime D C₁) (hDC₂ : IsCoprime D C₂) :
    D.resultant (C₁ * G₂) ≠ 0 ∧ D.resultant (C₂ * G₁) ≠ 0 := by
  constructor
  · exact fun h => (resultant_eq_zero_iff.mp h).2 (hDC₁.mul_right hDG₂)
  · exact fun h => (resultant_eq_zero_iff.mp h).2 (hDC₂.mul_right hDG₁)

theorem ordinary_shift_inside_transport_iff {p : ℕ} {G D z : F[X]}
    (hp : 0 < p) (hG : Squarefree G) (hGD : IsCoprime G D) :
    G ∣ D * z ^ p ↔ G ∣ z := by
  constructor
  · intro h
    exact (hG.dvd_pow_iff_dvd hp.ne').mp (hGD.dvd_of_dvd_mul_left h)
  · rintro ⟨t, rfl⟩
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne') _) _

theorem repaired_step_identity {p : ℕ} (hp : 0 < p) (D G t : F[X]) :
    G * (D * G ^ (p - 1) * t ^ p) = D * (G * t) ^ p := by
  rw [mul_pow]
  have hG : G * G ^ (p - 1) = G ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp]
  calc
    _ = D * (G * G ^ (p - 1)) * t ^ p := by ring
    _ = _ := by rw [hG, mul_assoc]

/-- All legal ordinary D-power steps pulled back to the original x-box
are exactly the narrower D G^(p−1) power steps. -/
theorem ordinary_step_parameter_iff {p : ℕ} (hp : 0 < p) {D G u : F[X]}
    (hG : Squarefree G) (hGD : IsCoprime G D) :
    (∃ z : F[X], G * u = D * z ^ p) ↔ ∃ t : F[X], u = D * G ^ (p - 1) * t ^ p := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨t, rfl⟩ := (ordinary_shift_inside_transport_iff hp hG hGD).mp ⟨u, hz.symm⟩
    exact ⟨t, mul_left_cancel₀ hG.ne_zero (hz.trans (repaired_step_identity hp D G t).symm)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨G * t, repaired_step_identity hp D G t⟩

/-- Exact threshold, including its converse. No choice of nonzero
ordinary same-D power shift can remove the (p−1)deg G loss. -/
theorem exists_nonzero_repaired_step_iff {p m : ℕ} (hp : 0 < p) {D G : F[X]}
    (hDn : D ≠ 0) (hG : Squarefree G) (hGD : IsCoprime G D) :
    (∃ u : V F m, u.1 ≠ 0 ∧ ∃ z : F[X], G * u.1 = D * z ^ p) ↔
      D.natDegree + (p - 1) * G.natDegree < m := by
  have hDn' := mul_ne_zero hDn (pow_ne_zero (p - 1) hG.ne_zero)
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨t, ht⟩ := (ordinary_step_parameter_iff hp hG hGD).mp h
    have ht' : t ≠ 0 := by
      intro hz
      rw [hz, zero_pow hp.ne', mul_zero] at ht
      exact hu ht
    have hd := (natDegree_lt_iff_degree_lt hu).mpr (Polynomial.mem_degreeLT.mp u.2)
    rw [ht, natDegree_mul hDn' (pow_ne_zero p ht'), natDegree_mul hDn (pow_ne_zero _ hG.ne_zero),
      natDegree_pow, natDegree_pow] at hd
    omega
  · intro h
    let u : V F m := ⟨D * G ^ (p - 1), by
      apply Polynomial.mem_degreeLT.mpr
      apply (natDegree_lt_iff_degree_lt hDn').mp
      rw [natDegree_mul hDn (pow_ne_zero _ hG.ne_zero), natDegree_pow]
      exact h⟩
    refine ⟨u, hDn', (ordinary_step_parameter_iff hp hG hGD).mpr ⟨1, ?_⟩⟩
    simp only [u, one_pow, mul_one]

theorem repaired_transported_pair {p : ℕ} (hp : 0 < p) (D G₁ G₂ C₁ C₂ x t : F[X]) :
    let G := G₁ * G₂
    let step := D * G ^ (p - 1) * t ^ p
    (C₁ - G₁ * (x + step)) * G₂ = (C₁ - G₁*x) * G₂ - D * (G*t) ^ p ∧
    (C₂ - G₂ * (x + step)) * G₁ = (C₂ - G₂*x) * G₁ - D * (G*t) ^ p := by
  dsimp only
  have h := repaired_step_identity hp D (G₁ * G₂) t
  constructor <;> linear_combination -h

theorem ordinary_wronskian_repaired_invariant {p : ℕ} [CharP F p] (D P z : F[X]) :
    wronskian D (P - D * z ^ p) = wronskian D P := by
  simpa only [C_neg, C_1, neg_one_mul, neg_mul, sub_eq_add_neg, one_mul] using
    (wronskian_add_char_power (p := p) D P z (-1))

theorem ordinary_resultant_repaired_invariant {p : ℕ} {D : F[X]} (hD : D.Monic) (P z : F[X]) :
    D.resultant (P - D * z ^ p) = D.resultant P := by
  rw [show P - D * z ^ p = P + D * (-(z ^ p)) by ring]
  exact monic_resultant_add_mul D P _ hD

/-- Cross-cleanliness loss for a prime away from the affine slope is
exactly q^-deg P as soon as the ambient x-box can complete that residue. -/
theorem card_affine_prime_divides [Fintype F] {m : ℕ} {P G C₀ : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hPG : ¬ P ∣ G) (hm : P.natDegree ≤ m) :
    Nat.card {x : V F m // P ∣ C₀ - G * x.1} =
      Fintype.card F ^ (m - P.natDegree) := by
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let g := AdjoinRoot.mk P G
  have hg : g ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hPG
  let a := AdjoinRoot.mk P C₀ / g
  have e (x : V F m) : P ∣ C₀ - G * x.1 ↔ AdjoinRoot.mk P x.1 = a := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, sub_eq_zero]
    dsimp only [a]
    rw [eq_div_iff hg]
    rw [mul_comm g]
    exact eq_comm
  rw [Nat.card_congr (Equiv.subtypeEquivRight e)]
  exact card_residue_fibre hPm hm a

theorem equal_marks_repaired_degree_room {p a s n : ℕ} (hp : 0 < p) :
    s + (p - 1) * (4 * a) < n - 3 * a ↔ s + (4 * p - 1) * a < n := by
  have h : (p - 1) * (4 * a) + 3 * a = (4 * p - 1) * a := by
    calc
      _ = (4 * (p - 1) + 3) * a := by ring
      _ = _ := by rw [show 4 * (p - 1) + 3 = 4 * p - 1 by omega]
  omega

open OddTwin.TwoCopyDerivativeExceptional (numFrobSlots lt_numFrobSlots_iff_mul_lt)

theorem mul_pth_mem_box_iff {p m : ℕ} (hp : 0 < p) {B t : F[X]} (hB : B ≠ 0) :
    B * t ^ p ∈ V F m ↔ t ∈ V F (numFrobSlots p (m - B.natDegree)) := by
  by_cases ht : t = 0
  · simp [ht, zero_pow hp.ne']
  rw [Polynomial.mem_degreeLT, Polynomial.mem_degreeLT,
    ← natDegree_lt_iff_degree_lt (mul_ne_zero hB (pow_ne_zero _ ht)),
    ← natDegree_lt_iff_degree_lt ht, natDegree_mul hB (pow_ne_zero _ ht),
    natDegree_pow, Nat.mul_comm p t.natDegree, lt_numFrobSlots_iff_mul_lt hp]
  omega

/-- Exact parametrization of the ordinary D-power shifts that actually
stay in the cross-multiplied residue class, with no concealed enlargement
of the row. -/
noncomputable def repairedStepEquiv {p m : ℕ} [Fact p.Prime] [CharP F p] {D G : F[X]}
    (hD : D ≠ 0) (hG : Squarefree G) (hGD : IsCoprime G D) :
    V F (numFrobSlots p (m - (D * G ^ (p - 1)).natDegree)) ≃
      {u : V F m // ∃ z : F[X], G * u.1 = D * z ^ p} := by
  have hp := (Fact.out (p := p.Prime)).pos
  let B := D * G ^ (p - 1)
  have hB : B ≠ 0 := mul_ne_zero hD (pow_ne_zero _ hG.ne_zero)
  let f (t : V F (numFrobSlots p (m - B.natDegree))) :
      {u : V F m // ∃ z : F[X], G * u.1 = D * z ^ p} :=
    ⟨⟨B * t.1 ^ p, sameD_step_mem hp B t⟩, ⟨G * t.1, repaired_step_identity hp D G t.1⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v huv
    have h := congrArg (fun x : {u : V F m // ∃ z : F[X], G * u.1 = D * z ^ p} => x.1.1) huv
    exact Subtype.ext (frobenius_inj F[X] p (mul_left_cancel₀ hB h))
  · intro u
    obtain ⟨t, ht⟩ := (ordinary_step_parameter_iff hp hG hGD).mp u.2
    have hm : B * t ^ p ∈ V F m := ht ▸ u.1.2
    refine ⟨⟨t, (mul_pth_mem_box_iff hp hB).mp hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact ht.symm

theorem card_repairedSteps [Fintype F] {p m : ℕ} [Fact p.Prime] [CharP F p] {D G : F[X]}
    (hD : D ≠ 0) (hG : Squarefree G) (hGD : IsCoprime G D) :
    Nat.card {u : V F m // ∃ z : F[X], G * u.1 = D * z ^ p} =
      Fintype.card F ^ numFrobSlots p (m - (D.natDegree + (p - 1) * G.natDegree)) := by
  rw [← Nat.card_congr (repairedStepEquiv hD hG hGD), Nat.card_eq_fintype_card, card_V,
    natDegree_mul hD (pow_ne_zero _ hG.ne_zero), natDegree_pow]


open scoped Classical in
/-- In the clean squarefree case the two transported signs retain the
stripped product up to an invertible fixed sign. -/
theorem stripped_moebius_product_eq {G₁ G₂ C₁ C₂ : F[X]}
    (h₁ : IsCoprime C₁ G₂) (h₂ : IsCoprime C₂ G₁) (hG₁ : Squarefree G₁) (hG₂ : Squarefree G₂) :
    UniqueFactorizationMonoid.moebius C₁ * UniqueFactorizationMonoid.moebius C₂ =
      (UniqueFactorizationMonoid.moebius (C₁ * G₂) * UniqueFactorizationMonoid.moebius (C₂ * G₁)) *
        (UniqueFactorizationMonoid.moebius G₁ * UniqueFactorizationMonoid.moebius G₂) := by
  have hsq (Q : F[X]) (hQ : Squarefree Q) : UniqueFactorizationMonoid.moebius Q ^ 2 = 1 := by
    rw [hQ.moebius_eq, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [transported_moebius_product h₁ h₂]
  calc
    _ = (UniqueFactorizationMonoid.moebius C₁ * UniqueFactorizationMonoid.moebius C₂) *
        (UniqueFactorizationMonoid.moebius G₁ ^ 2 * UniqueFactorizationMonoid.moebius G₂ ^ 2) := by
      rw [hsq G₁ hG₁, hsq G₂ hG₂, mul_one, mul_one]
    _ = _ := by ring

/-- Cross multiplication lands in one residue class; equivalently,
varying the actual x-coordinate covers that entire monic class once. -/
noncomputable def transportedAffineEquiv {N : ℕ} (P₀ : M F N) (G : F[X]) (hG : G.Monic) :
    V F (N - G.natDegree) ≃ {P : M F N // G ∣ P.1 - P₀.1} := by
  let f (x : V F (N - G.natDegree)) : {P : M F N // G ∣ P.1 - P₀.1} := by
    have hx : -(G * x.1) ∈ V F N := (V F N).neg_mem
      ((OddTwin.ConditionalSmoothingBox.mem_box_mul_iff hG.ne_zero).mpr x.2)
    refine ⟨⟨P₀.1 - G * x.1, by
      rw [sub_eq_add_neg]
      exact mem_monic_add_box le_rfl P₀ hx⟩, ?_⟩
    change G ∣ P₀.1 - G * x.1 - P₀.1
    refine ⟨-x.1, by ring⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he := congrArg (fun P : {P : M F N // G ∣ P.1 - P₀.1} => P.1.1) h
    change P₀.1 - G * x.1 = P₀.1 - G * y.1 at he
    exact Subtype.ext (mul_left_cancel₀ hG.ne_zero (sub_right_inj.mp he))
  · intro P
    obtain ⟨x,hx⟩ := P.2
    have hdeg : P.1.1 - P₀.1 ∈ V F N := by
      have hDP : P.1.1.degree = (N : WithBot ℕ) := by
        rw [degree_eq_natDegree P.1.2.1.ne_zero, P.1.2.2]
      rw [Polynomial.mem_degreeLT, ← hDP]
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree P.1.2.1.ne_zero, degree_eq_natDegree P₀.2.1.ne_zero, P.1.2.2, P₀.2.2]
      · exact P.1.2.1.ne_zero
      · exact P.1.2.1.leadingCoeff.trans P₀.2.1.leadingCoeff.symm
    have hxdeg : x ∈ V F (N - G.natDegree) :=
      (OddTwin.ConditionalSmoothingBox.mem_box_mul_iff hG.ne_zero).mp (hx ▸ hdeg)
    refine ⟨⟨-x, (V F _).neg_mem hxdeg⟩, Subtype.ext (Subtype.ext ?_)⟩
    change P₀.1 - G * (-x) = P.1.1
    linear_combination -hx

theorem card_transported_affine_coset [Fintype F] {N : ℕ} (P₀ : M F N) (G : F[X]) (hG : G.Monic) :
    Nat.card {P : M F N // G ∣ P.1 - P₀.1} = Fintype.card F ^ (N - G.natDegree) := by
  rw [← Nat.card_congr (transportedAffineEquiv P₀ G hG), Nat.card_eq_fintype_card, card_V]


end
end OddTwin.MarkedCrossTransport
