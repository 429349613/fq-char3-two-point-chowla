module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.FieldDivision
public import OddTwin.Core.Prop69AlgebraCert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cubic repeated-root incidence in Proposition 6.9

The unmarked incidence of two cubics having repeated roots is explicitly equivalent to the
nonzero-difference part of the projection curve. This is an algebraic equivalence of types,
not an assertion about Euler characteristics.
-/

@[expose] public section

namespace OddTwin.Prop69Incidence

open Polynomial

variable {K : Type*} [Field K]

/-- A root at which the formal derivative also vanishes. -/
def RepeatedRootAt (F : K[X]) (r : K) : Prop :=
  F.eval r = 0 ∧ F.derivative.eval r = 0

/-- A repeated root is equivalent to divisibility by the square of its linear factor. -/
theorem repeatedRootAt_iff_sq_dvd {F : K[X]} {r : K} :
    RepeatedRootAt F r ↔ (X - C r) ^ 2 ∣ F := by
  constructor
  · rintro ⟨hr, hder⟩
    obtain ⟨p, rfl⟩ := dvd_iff_isRoot.mpr hr
    have hp : p.eval r = 0 := by
      simpa [derivative_mul] using hder
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hp
    exact ⟨q, by rw [pow_two, mul_assoc]⟩
  · rintro ⟨p, rfl⟩
    simp [RepeatedRootAt, pow_two, derivative_mul]

/-- A monic cubic with a specified repeated root and one remaining linear factor. -/
noncomputable def repeatedCubic (r c : K) : K[X] := (X - C r) ^ 2 * (X + C c)

/-- Every cubic in the explicit repeated-root parametrization is monic of degree three. -/
theorem repeatedCubic_isMonicOfDegree (r c : K) :
    IsMonicOfDegree (repeatedCubic r c) 3 := by
  have hr : IsMonicOfDegree (X - C r) 1 := ⟨natDegree_X_sub_C r, monic_X_sub_C r⟩
  have hc : IsMonicOfDegree (X + C c) 1 := ⟨natDegree_X_add_C c, monic_X_add_C c⟩
  exact (hr.pow 2).mul hc

/-- The repeated root in the explicit cubic parametrization. -/
theorem repeatedCubic_has_repeated_root (r c : K) :
    RepeatedRootAt (repeatedCubic r c) r :=
  repeatedRootAt_iff_sq_dvd.mpr (dvd_mul_right _ _)

/-- Every monic cubic with a repeated root admits the explicit parametrization. -/
theorem exists_eq_repeatedCubic {F : K[X]} {r : K}
    (hF : IsMonicOfDegree F 3) (hr : RepeatedRootAt F r) :
    ∃ c : K, F = repeatedCubic r c := by
  obtain ⟨q, hq⟩ := repeatedRootAt_iff_sq_dvd.mp hr
  have hlin : IsMonicOfDegree (X - C r) 1 := ⟨natDegree_X_sub_C r, monic_X_sub_C r⟩
  have hfac : IsMonicOfDegree ((X - C r) ^ 2 * q) 3 := hq ▸ hF
  have hqlin : IsMonicOfDegree q 1 := (hlin.pow 2).of_mul_left hfac
  refine ⟨q.coeff 0, hq.trans ?_⟩
  exact congrArg ((X - C r) ^ 2 * ·) (hqlin.monic.eq_X_add_C hqlin.natDegree_eq)

/-- Evaluation at an arbitrary point in the repeated-root cubic chart. -/
theorem repeatedCubic_eval (r c s : K) :
    (repeatedCubic r c).eval s = (s - r) ^ 2 * (s + c) := by
  simp [repeatedCubic]

/-- The formal derivative evaluated in the repeated-root cubic chart. -/
theorem repeatedCubic_derivative_eval (r c s : K) :
    (repeatedCubic r c).derivative.eval s = 2 * (s - r) * (s + c) + (s - r) ^ 2 := by
  simp only [repeatedCubic, pow_two, derivative_mul, derivative_sub, derivative_X, derivative_C,
    sub_zero, derivative_add, add_zero, eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_one]
  ring

/-- Eliminating the remaining linear coefficient from the value and derivative. -/
theorem repeatedCubic_projection_identity (r c s : K) :
    (s - r) * (repeatedCubic r c).derivative.eval s =
      (s - r) ^ 3 + 2 * (repeatedCubic r c).eval s := by
  rw [repeatedCubic_derivative_eval, repeatedCubic_eval]
  ring

/-- A monic cubic cannot have two different repeated roots, even in the triple-root case. -/
theorem repeatedRoot_unique_of_monic_cubic {F : K[X]} {r s : K}
    (hF : IsMonicOfDegree F 3) (hr : RepeatedRootAt F r) (hs : RepeatedRootAt F s) :
    r = s := by
  obtain ⟨c, rfl⟩ := exists_eq_repeatedCubic hF hr
  have he := hs.1
  have hd := hs.2
  rw [repeatedCubic_eval] at he
  rw [repeatedCubic_derivative_eval] at hd
  by_contra hne
  have hdiff : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hpow : (s - r) ^ 2 ≠ 0 := pow_ne_zero _ hdiff
  have hc : s + c = 0 := (mul_eq_zero.mp he).resolve_left hpow
  rw [hc, mul_zero, zero_add] at hd
  exact hpow hd

/-- The shift hypotheses for degree three and the slope `−1`. This formulation
also permits cancellation of the leading coefficient in characteristic two. -/
structure IsCubicShift (H : K[X]) : Prop where
  natDegree_le : H.natDegree ≤ 3
  coeff_three : H.coeff 3 = 2
  squarefree : Squarefree H

/-- The complement of a monic cubic under the shift is again a monic cubic. -/
theorem cubicShift_sub_isMonicOfDegree {H F : K[X]}
    (hH : IsCubicShift H) (hF : IsMonicOfDegree F 3) :
    IsMonicOfDegree (H - F) 3 := by
  rw [isMonicOfDegree_iff]
  refine ⟨natDegree_sub_le_of_le hH.natDegree_le hF.natDegree_eq.le, ?_⟩
  rw [coeff_sub, hH.coeff_three, (isMonicOfDegree_iff _ _).mp hF |>.2]
  ring

/-- The unmarked left polynomial in a pair `F + G = H` of repeated-root monic cubics. -/
def RepeatedCubicIncidence (H : K[X]) : Type _ :=
  {F : K[X] // IsMonicOfDegree F 3 ∧ IsMonicOfDegree (H - F) 3 ∧
    (∃ r : K, RepeatedRootAt F r) ∧ (∃ s : K, RepeatedRootAt (H - F) s)}

/-- The affine projection equation, with `s` the right repeated root and
`d = s − r` the nonzero difference of the roots. -/
def NonzeroCubicProjection (H : K[X]) : Type _ :=
  {p : K × K // p.2 ≠ 0 ∧ p.2 ^ 3 - H.derivative.eval p.1 * p.2 + 2 * H.eval p.1 = 0}

/-- The left cubic reconstructed from a projected point; its repeated root is `s − d`
and its other linear factor is `T + H(s)/d² − s`. -/
noncomputable def reconstructCubic (H : K[X]) (s d : K) : K[X] :=
  repeatedCubic (s - d) (H.eval s / d ^ 2 - s)

/-- The reconstructed left cubic has exactly the required evaluation at the right root. -/
theorem reconstructCubic_eval_at_right (H : K[X]) (s d : K) (hd : d ≠ 0) :
    (reconstructCubic H s d).eval s = H.eval s := by
  rw [reconstructCubic, repeatedCubic_eval]
  rw [show s - (s - d) = d by ring, show s + (H.eval s / d ^ 2 - s) = H.eval s / d ^ 2 by ring]
  field_simp

/-- The projected equation forces agreement of the derivatives at the right root. -/
theorem reconstructCubic_derivative_eval_at_right (H : K[X]) (p : NonzeroCubicProjection H) :
    (reconstructCubic H p.val.1 p.val.2).derivative.eval p.val.1 =
      H.derivative.eval p.val.1 := by
  rcases p with ⟨⟨s, d⟩, hd, hp⟩
  change (reconstructCubic H s d).derivative.eval s = _
  change d ^ 3 - H.derivative.eval s * d + 2 * H.eval s = 0 at hp
  have hrel := repeatedCubic_projection_identity (s - d) (H.eval s / d ^ 2 - s) s
  change (s - (s - d)) * (reconstructCubic H s d).derivative.eval s =
    (s - (s - d)) ^ 3 + 2 * (reconstructCubic H s d).eval s at hrel
  rw [show s - (s - d) = d by ring, reconstructCubic_eval_at_right H s d hd] at hrel
  apply mul_left_cancel₀ hd
  linear_combination hrel + hp

/-- The reconstructed complement has a repeated root at the right coordinate. -/
theorem reconstructCubic_right_repeated_root (H : K[X]) (p : NonzeroCubicProjection H) :
    RepeatedRootAt (H - reconstructCubic H p.val.1 p.val.2) p.val.1 := by
  simp [RepeatedRootAt, derivative_sub, reconstructCubic_eval_at_right H _ _ p.property.1,
    reconstructCubic_derivative_eval_at_right H p]

/-- The explicit reconstruction map into the cubic incidence. -/
noncomputable def projectionToIncidence {H : K[X]} (hH : IsCubicShift H)
    (p : NonzeroCubicProjection H) : RepeatedCubicIncidence H :=
  let s := p.val.1
  let d := p.val.2
  let F := reconstructCubic H s d
  have hF : IsMonicOfDegree F 3 := repeatedCubic_isMonicOfDegree _ _
  ⟨F, hF, cubicShift_sub_isMonicOfDegree hH hF,
    ⟨s - d, repeatedCubic_has_repeated_root _ _⟩, ⟨s, reconstructCubic_right_repeated_root H p⟩⟩

/-- Repeated-root uniqueness makes the reconstruction map injective. -/
theorem projectionToIncidence_injective {H : K[X]} (hH : IsCubicShift H) :
    Function.Injective (projectionToIncidence hH) := by
  intro p q hpq
  have hF : reconstructCubic H p.val.1 p.val.2 = reconstructCubic H q.val.1 q.val.2 :=
    congrArg Subtype.val hpq
  have hrl : RepeatedRootAt (reconstructCubic H p.val.1 p.val.2) (p.val.1 - p.val.2) :=
    repeatedCubic_has_repeated_root _ _
  have hrr : RepeatedRootAt (reconstructCubic H p.val.1 p.val.2) (q.val.1 - q.val.2) := by
    rw [hF]
    exact repeatedCubic_has_repeated_root _ _
  have hr := repeatedRoot_unique_of_monic_cubic (repeatedCubic_isMonicOfDegree _ _) hrl hrr
  have hsl := reconstructCubic_right_repeated_root H p
  have hsr : RepeatedRootAt (H - reconstructCubic H p.val.1 p.val.2) q.val.1 := by
    rw [hF]
    exact reconstructCubic_right_repeated_root H q
  have hs := repeatedRoot_unique_of_monic_cubic
    (cubicShift_sub_isMonicOfDegree hH (repeatedCubic_isMonicOfDegree _ _)) hsl hsr
  apply Subtype.ext
  refine Prod.ext hs ?_
  linear_combination hs - hr

/-- Solving for the other linear factor makes the reconstruction map surjective. -/
theorem projectionToIncidence_surjective {H : K[X]} (hH : IsCubicShift H) :
    Function.Surjective (projectionToIncidence hH) := by
  rintro ⟨F, hF, _hG, ⟨r, hr⟩, ⟨s, hs⟩⟩
  have hrs : s ≠ r := by
    intro hEq
    subst s
    have h1 := repeatedRootAt_iff_sq_dvd.mp hr
    have h2 := repeatedRootAt_iff_sq_dvd.mp hs
    have hdvd := dvd_add h1 h2
    rw [show F + (H - F) = H by ring] at hdvd
    exact not_isUnit_X_sub_C r (hH.squarefree _ (by rwa [← pow_two]))
  let d := s - r
  have hd : d ≠ 0 := sub_ne_zero.mpr hrs
  obtain ⟨c, hFc⟩ := exists_eq_repeatedCubic hF hr
  have heval : F.eval s = H.eval s := by
    have h := hs.1
    rw [eval_sub] at h
    exact (sub_eq_zero.mp h).symm
  have hder : F.derivative.eval s = H.derivative.eval s := by
    have h := hs.2
    rw [derivative_sub, eval_sub] at h
    exact (sub_eq_zero.mp h).symm
  have hproj : d ^ 3 - H.derivative.eval s * d + 2 * H.eval s = 0 := by
    have hrel := repeatedCubic_projection_identity r c s
    rw [← hFc, heval, hder] at hrel
    change d * H.derivative.eval s = d ^ 3 + 2 * H.eval s at hrel
    linear_combination -hrel
  refine ⟨⟨(s, d), hd, hproj⟩, Subtype.ext ?_⟩
  have hsc : H.eval s / d ^ 2 = s + c := by
    have hf := heval
    rw [hFc, repeatedCubic_eval] at hf
    change d ^ 2 * (s + c) = H.eval s at hf
    apply (div_eq_iff (pow_ne_zero _ hd)).mpr
    rw [mul_comm, hf]
  change reconstructCubic H s d = F
  rw [reconstructCubic, show s - d = r by dsimp [d]; ring, hsc,
    show s + c - s = c by ring, ← hFc]

/-- The genuine repeated-root incidence is in bijection with the nonzero-difference projection
curve, for every squarefree cubic shift with the stipulated leading coefficient. -/
noncomputable def cubicIncidenceEquiv (H : K[X]) (hH : IsCubicShift H) :
    NonzeroCubicProjection H ≃ RepeatedCubicIncidence H :=
  Equiv.ofBijective (projectionToIncidence hH)
    ⟨projectionToIncidence_injective hH, projectionToIncidence_surjective hH⟩

/-- The forward map of the equivalence is the explicit reconstructed cubic. -/
theorem cubicIncidenceEquiv_apply (H : K[X]) (hH : IsCubicShift H)
    (p : NonzeroCubicProjection H) :
    (cubicIncidenceEquiv H hH p).val = reconstructCubic H p.val.1 p.val.2 :=
  rfl

/-- The three lower coefficients in the repeated-root cubic parametrization. -/
theorem repeatedCubic_coeffs (r c : K) :
    (repeatedCubic r c).coeff 2 = c - 2 * r ∧
    (repeatedCubic r c).coeff 1 = r ^ 2 - 2 * r * c ∧
    (repeatedCubic r c).coeff 0 = r ^ 2 * c := by
  have hE : repeatedCubic r c =
      X ^ 3 + C (c - 2 * r) * X ^ 2 + C (r ^ 2 - 2 * r * c) * X + C (r ^ 2 * c) := by
    simp only [repeatedCubic, map_sub, map_mul, map_pow, Polynomial.C_ofNat]
    ring
  rw [hE]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

/-- The repeated root is recovered rationally on the two constructible charts of the cubic
discriminant locus. On the zero-denominator chart the cubic is a triple root. -/
theorem repeatedRoot_rational_charts [CharZero K] {F : K[X]} {r : K}
    (hF : IsMonicOfDegree F 3) (hr : RepeatedRootAt F r) :
    let A := F.coeff 2
    let B := F.coeff 1
    let D := A ^ 2 - 3 * B
    (D = 0 → F = (X - C r) ^ 3 ∧ r = -A / 3) ∧
    (D ≠ 0 → r = (9 * F.coeff 0 - A * B) / (2 * D)) := by
  obtain ⟨c, rfl⟩ := exists_eq_repeatedCubic hF hr
  obtain ⟨h2, h1, h0⟩ := repeatedCubic_coeffs r c
  dsimp only
  rw [h2, h1, h0, show (c - 2 * r) ^ 2 - 3 * (r ^ 2 - 2 * r * c) = (c + r) ^ 2 by ring]
  constructor
  · intro hz
    have hcr : c + r = 0 := by
      by_contra h
      exact pow_ne_zero 2 h hz
    have hc : c = -r := eq_neg_of_add_eq_zero_left hcr
    constructor
    · rw [repeatedCubic, hc, C_neg, ← sub_eq_add_neg]
      ring
    · rw [hc]
      field_simp
      ring
  · intro hn
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn)).mpr
    ring

/-- The one-variable cubic defining the projection fiber above `s`. -/
noncomputable def projectionFiberCubic (H : K[X]) (s : K) : Cubic K :=
  ⟨1, 0, -H.derivative.eval s, 2 * H.eval s⟩

/-- Its discriminant is the expression used to locate the exceptional fibers. -/
theorem projectionFiberCubic_discr (H : K[X]) (s : K) :
    (projectionFiberCubic H s).discr = 4 * (H.derivative.eval s) ^ 3 - 108 * (H.eval s) ^ 2 := by
  unfold projectionFiberCubic Cubic.discr
  dsimp only
  ring

/-- Membership in the roots of the projection cubic is precisely the defining fiber equation. -/
theorem mem_projectionFiberCubic_roots (H : K[X]) (s d : K) :
    d ∈ (projectionFiberCubic H s).roots ↔
      d ^ 3 - H.derivative.eval s * d + 2 * H.eval s = 0 := by
  have hP : (projectionFiberCubic H s).a ≠ 0 := one_ne_zero
  rw [Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero hP)]
  simp [projectionFiberCubic, sub_eq_add_neg, neg_mul]

/-- The `d = 0` points removed from the projection curve occur exactly over the roots of `H`. -/
theorem zero_mem_projectionFiberCubic_roots_iff [CharZero K] (H : K[X]) (s : K) :
    0 ∈ (projectionFiberCubic H s).roots ↔ H.eval s = 0 := by
  rw [mem_projectionFiberCubic_roots]
  simp

/-- A squarefree shift precludes a triple-root fiber. The vanishing degree-two coefficient
would force the triple root to be zero and then force both `H(s)` and `H′(s)` to vanish. -/
theorem projectionFiberCubic_not_triple [CharZero K] {H : K[X]} (hH : Squarefree H) (s d : K) :
    (projectionFiberCubic H s).toPoly ≠ (X - C d) ^ 3 := by
  intro hEq
  have hP : (X - C d) ^ 3 =
      (Cubic.toPoly ⟨1, -(d + d + d), d * d + d * d + d * d, -(d * d * d)⟩ : K[X]) := by
    rw [← Cubic.prod_X_sub_C_eq]
    ring
  have hC := (Cubic.toPoly_injective _ _).mp (hEq.trans hP)
  have hb := congrArg Cubic.b hC
  change (0 : K) = -(d + d + d) at hb
  have hd₀ : 3 * d = 0 := by linear_combination hb
  have hd : d = 0 := (mul_eq_zero.mp hd₀).resolve_left (by norm_num)
  subst d
  have hc := congrArg Cubic.c hC
  have hv := congrArg Cubic.d hC
  change -H.derivative.eval s = 0 * 0 + 0 * 0 + 0 * 0 at hc
  change 2 * H.eval s = -(0 * 0 * 0) at hv
  have hhder : H.derivative.eval s = 0 := by simpa using hc
  have hheval : H.eval s = 0 := by simpa using hv
  have hdiv := repeatedRootAt_iff_sq_dvd.mp (show RepeatedRootAt H s from ⟨hheval, hhder⟩)
  exact not_isUnit_X_sub_C s (hH _ (by rwa [← pow_two]))

open scoped Classical in
/-- Over a splitting field, a projection fiber has exactly three distinct roots at a
nonexceptional value and exactly two at a discriminant zero. These are the full fibers,
before deleting the points with `d = 0`. -/
theorem projectionFiberCubic_distinct_root_count [CharZero K] {H : K[X]}
    (hH : Squarefree H) (s : K) (hS : (projectionFiberCubic H s).toPoly.Splits) :
    (projectionFiberCubic H s).roots.toFinset.card =
      if (projectionFiberCubic H s).discr = 0 then 2 else 3 := by
  let P := projectionFiberCubic H s
  have hPa : P.a ≠ 0 := one_ne_zero
  have hSplit : (P.toPoly.map (RingHom.id K)).Splits := by simpa using hS
  have hN : P.discr ≠ 0 ↔ P.roots.Nodup := by
    simpa only [Cubic.roots, Cubic.map_toPoly, Polynomial.map_id] using
      (Cubic.discr_ne_zero_iff_roots_nodup (φ := RingHom.id K) hPa hSplit)
  have hcard : P.roots.card = 3 := by
    simpa only [Cubic.roots, Cubic.map_toPoly, Polynomial.map_id] using
      (Cubic.splits_iff_card_roots (φ := RingHom.id K) hPa).mp hSplit
  change P.roots.toFinset.card = _
  by_cases hD : P.discr = 0
  · rw [ite_eq_left hD]
    have hle := Multiset.toFinset_card_le P.roots
    have hneq : P.roots.toFinset.card ≠ 3 := by
      intro he
      exact (hN.mpr (Multiset.toFinset_card_eq_card_iff_nodup.mp (he.trans hcard.symm))) hD
    have hnzero : P.roots ≠ 0 := by
      intro h
      rw [h, Multiset.card_zero] at hcard
      omega
    have hpos : 0 < P.roots.toFinset.card := by
      obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hnzero
      exact Finset.card_pos.mpr ⟨d, Multiset.mem_toFinset.mpr hd⟩
    have hn1 : P.roots.toFinset.card ≠ 1 := by
      intro h
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h
      have hrep : P.roots = Multiset.replicate 3 d := by
        rw [← hcard, Multiset.eq_replicate_card]
        intro r hr
        have hr' := Multiset.mem_toFinset.mpr hr
        rw [hd, Finset.mem_singleton] at hr'
        exact hr'
      have hmon : P.toPoly.Monic := by
        rw [Monic.def, Cubic.leadingCoeff_of_a_ne_zero hPa]
        rfl
      have hprod := hS.eq_prod_roots_of_monic hmon
      change P.toPoly = (P.roots.map (fun a ↦ X - C a)).prod at hprod
      rw [hrep, Multiset.map_replicate, Multiset.prod_replicate] at hprod
      exact projectionFiberCubic_not_triple hH s d hprod
    omega
  · rw [ite_eq_right hD, Multiset.toFinset_card_of_nodup (hN.mp hD), hcard]

end OddTwin.Prop69Incidence
