module

public import OddTwin.Core.Basic
public import OddTwin.Core.TwoCopyWronskian
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Constructions

import all OddTwin.Core.CartierWronskian -- Unfold the canonical Wronskian to match signs.
import Mathlib.Tactic.Ring

/-!
# Local derivative jets over finite fields

The derivative of the digit `a * π^(k+1)` contributes
`(k+1) * a * π' * π^k` modulo `π^(k+1)`.
If `π` is separable and the specified integers are nonzero in the field,
each such residue coordinate can be prescribed independently of the earlier ones.

For the row Wronskian, reduction of `D*y` modulo `π^(e+1)` transfers this
surjectivity to the entire box of sufficiently many free coefficients,
provided `D` is coprime to `π`. The resulting finite counts are unsigned.
-/

@[expose] public section

open Polynomial
open OddTwin.CartierWronskian (wronskian rationalDerivative rationalDerivative_quotient)
open OddTwin.TwoCopyWronskian (wronskian_cofactor_shift)
open scoped Classical RatFunc

noncomputable section

namespace OddTwin.LocalDerivativeJets

variable {F : Type*} [Field F]

private theorem degree_monic_pow {π : F[X]} (hπ : π.Monic) (e : ℕ) :
    (π ^ e).degree = ((e * π.natDegree : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (hπ.pow e).ne_zero, hπ.natDegree_pow]

private theorem exists_lowDegree_mul_congr {π B : F[X]} (hπ : π.Monic)
    (hB : IsCoprime π B) (T : F[X]) :
    ∃ a : F[X], a.degree < (π.natDegree : WithBot ℕ) ∧ π ∣ T - B * a := by
  obtain ⟨u, v, huv⟩ := hB
  let b := v * T
  let a := b %ₘ π
  refine ⟨a, ?_, ?_⟩
  · simpa only [degree_eq_natDegree hπ.ne_zero] using degree_modByMonic_lt b hπ
  · have h₁ : π ∣ T - B * b := by
      refine ⟨u * T, ?_⟩
      calc
        T - B * b = (u * π + v * B) * T - B * b := by rw [huv, one_mul]
        _ = π * (u * T) := by dsimp [b]; ring
    have h₂ : π ∣ B * (b - a) := by
      apply dvd_mul_of_dvd_right
      exact dvd_neg.mp (by simpa only [neg_sub] using dvd_modByMonic_sub b π)
    convert dvd_add h₁ h₂ using 1
    ring

/-- The leading contribution of the `(k+1)`-st base-`π` digit to the derivative. -/
theorem derivative_digit_congr (π a : F[X]) (k : ℕ) :
    π ^ (k + 1) ∣ (a * π ^ (k + 1)).derivative -
      π ^ k * (C (k + 1 : F) * π.derivative * a) := by
  refine ⟨a.derivative, ?_⟩
  rw [derivative_mul, derivative_pow_succ]
  ring

/-- Prescribe the first `e` coordinates of the derivative modulo a power of a
separable monic polynomial, using a polynomial of degree less than
`(e+1) * deg(π)`. The hypothesis explicitly excludes vanishing digit
multipliers in the field. -/
theorem exists_derivative_congr_pow {π : F[X]} (hπ : π.Monic) (hs : π.Separable)
    (e : ℕ) (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0) (T : F[X]) :
    ∃ y : F[X], y.degree < (((e + 1) * π.natDegree : ℕ) : WithBot ℕ) ∧
      π ^ e ∣ T - y.derivative := by
  induction e with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simp
    · simp
  | succ e ih =>
    obtain ⟨y, hy, t, ht⟩ := ih (fun k hk hke => hc k hk (hke.trans e.le_succ))
    have hne : (e + 1 : F) ≠ 0 := by
      simpa using hc (e + 1) (Nat.succ_pos e) le_rfl
    have hu : IsCoprime π (C (e + 1 : F)) := by
      refine ⟨0, C ((e + 1 : F)⁻¹), ?_⟩
      simp only [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hne, map_one]
    let B := C (e + 1 : F) * π.derivative
    have hB : IsCoprime π B := hu.mul_right hs
    obtain ⟨a, ha, hta⟩ := exists_lowDegree_mul_congr hπ hB t
    refine ⟨y + a * π ^ (e+1), ?_, ?_⟩
    · apply (degree_add_le _ _).trans_lt (max_lt _ _)
      · have hle : (e + 1) * π.natDegree ≤ (e + 1 + 1) * π.natDegree :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        exact hy.trans_le (by exact_mod_cast hle)
      · by_cases h0 : a = 0
        · rw [h0, zero_mul, degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_eq_natDegree h0, degree_monic_pow hπ, ← Nat.cast_add,
            Nat.cast_lt]
          rw [degree_eq_natDegree h0, Nat.cast_lt] at ha
          calc
            _ < π.natDegree + (e + 1) * π.natDegree :=
              Nat.add_lt_add_right ha _
            _ = _ := by ring
    · have hlead : π ^ (e+1) ∣ π ^ e * (t - B * a) := by
        rw [pow_succ]
        exact mul_dvd_mul dvd_rfl hta
      have hdiff := derivative_digit_congr π a e
      rw [derivative_add, ← sub_sub, ht]
      convert dvd_sub hlead hdiff using 1
      dsimp [B]
      ring

/-- The row Wronskian, viewed as a linear function of the variable polynomial. -/
def rowWronskian (D : F[X]) : F[X] →ₗ[F] F[X] where
  toFun x := D.derivative * x - D * x.derivative
  map_add' x y := by rw [derivative_add]; ring
  map_smul' c x := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, derivative_mul, derivative_C,
      zero_mul, zero_add]
    ring

/-- Substituting `x = D*y` clears the denominator in
`W_D(x) = -D² (x/D)'`. -/
theorem rowWronskian_mul (D y : F[X]) :
    rowWronskian D (D * y) = -(D ^ 2) * y.derivative := by
  change D.derivative * (D * y) - D * (D * y).derivative = _
  rw [derivative_mul]
  ring

/-- Under the rational-function embedding the row Wronskian is
`-D²(x/D)'`, for a nonzero denominator. -/
theorem rowWronskian_ratFunc {D : F[X]} (hD : D ≠ 0) (x : F[X]) :
    algebraMap F[X] F⟮X⟯ (rowWronskian D x) =
      -((algebraMap F[X] F⟮X⟯ D) ^ 2) *
        rationalDerivative (algebraMap F[X] F⟮X⟯ x / algebraMap F[X] F⟮X⟯ D) := by
  have hW : rowWronskian D x = -wronskian D x := by
    change D.derivative * x - D * x.derivative = _
    rw [wronskian]
    ring
  have hmap : algebraMap F[X] F⟮X⟯ D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  rw [hW, map_neg, rationalDerivative_quotient]
  field_simp

/-- Congruent inputs modulo `π^(e+1)` have congruent Wronskian values
modulo `π^e`. -/
theorem pow_dvd_rowWronskian_sub_of_dvd {π D x y : F[X]} (e : ℕ)
    (h : π ^ (e + 1) ∣ x - y) : π ^ e ∣ rowWronskian D x - rowWronskian D y := by
  rw [← map_sub]
  change π ^ e ∣ D.derivative * (x-y) - D * (x-y).derivative
  have h₀ := (pow_dvd_pow π (Nat.le_succ e)).trans h
  have h₁ : π ^ e ∣ (x - y).derivative := by
    simpa only [Nat.add_sub_cancel] using pow_sub_one_dvd_derivative_of_pow_dvd h
  exact dvd_sub (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _)

/-- Reduction modulo a monic polynomial, with range in the residue box. -/
def residueBox (Q : F[X]) (hQ : Q.Monic) : F[X] →ₗ[F] V F Q.natDegree :=
  (modByMonicHom Q).codRestrict (V F Q.natDegree) fun z =>
    Polynomial.mem_degreeLT.mpr (by
      rw [modByMonicHom_apply, ← degree_eq_natDegree hQ.ne_zero]
      exact degree_modByMonic_lt z hQ)

/-- Coercion from the residue box gives the ordinary monic remainder. -/
@[simp] theorem residueBox_val (Q : F[X]) (hQ : Q.Monic) (z : F[X]) :
    (residueBox Q hQ z).val = z %ₘ Q := by
  simp [residueBox]

/-- The row Wronskian followed by reduction modulo `Q`. -/
def wronskianJet (D Q : F[X]) (hQ : Q.Monic) (n : ℕ) : V F n →ₗ[F] V F Q.natDegree :=
  (residueBox Q hQ).comp ((rowWronskian D).comp (V F n).subtype)

/-- The jet value is the monic remainder of the row Wronskian. -/
@[simp] theorem wronskianJet_val {D Q : F[X]} (hQ : Q.Monic) {n : ℕ} (x : V F n) :
    (wronskianJet D Q hQ n x).val = (rowWronskian D x.val) %ₘ Q := by
  simp [wronskianJet]

/-- Equality of jets is equivalent to the corresponding Wronskian congruence. -/
theorem wronskianJet_eq_residueBox_iff {D Q : F[X]} (hQ : Q.Monic) {n : ℕ}
    (x : V F n) (A : F[X]) :
    wronskianJet D Q hQ n x = residueBox Q hQ A ↔ Q ∣ rowWronskian D x.val - A := by
  rw [← Subtype.coe_inj, wronskianJet_val, residueBox_val, ← sub_eq_zero, ← sub_modByMonic,
    modByMonic_eq_zero_iff_dvd hQ]

/-- The vanishing Wronskian jet is exactly divisibility by the modulus. -/
theorem wronskianJet_eq_zero_iff {D Q : F[X]} (hQ : Q.Monic) {n : ℕ} (x : V F n) :
    wronskianJet D Q hQ n x = 0 ↔ Q ∣ rowWronskian D x.val := by
  simpa using wronskianJet_eq_residueBox_iff (D := D) hQ x 0

/-- For a separable monic modulus coprime to `D`, the row Wronskian jet
onto residues modulo `π^e` is surjective whenever the box reaches
`(e+1) * deg(π)` and every digit multiplier through `e` is nonzero. -/
theorem wronskianJet_surjective {π D : F[X]} (hπ : π.Monic) (hs : π.Separable)
    (hD : IsCoprime π D) {e n : ℕ}
    (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0)
    (hlen : (e+1) * π.natDegree ≤ n) :
    Function.Surjective (wronskianJet D (π ^ e) (hπ.pow e) n) := by
  intro z
  have hcop : IsCoprime (π ^ e) (D ^ 2) := hD.pow
  obtain ⟨u, v, huv⟩ := hcop
  let T := -(v * z.val)
  have hz : π ^ e ∣ -(D ^ 2) * T - z.val := by
    refine ⟨-(u * z.val), ?_⟩
    calc
      _ = (u * π ^ e + v * D ^ 2) * z.val - z.val - u * π ^ e * z.val := by
        dsimp [T]
        ring
      _ = _ := by rw [huv]; ring
  obtain ⟨y, _, hy⟩ := exists_derivative_congr_pow hπ hs e hc T
  let x : V F n := ⟨(D * y) %ₘ (π ^ (e+1)), Polynomial.mem_degreeLT.mpr (by
    have hdeg := degree_modByMonic_lt (D * y) (hπ.pow (e+1))
    rw [degree_monic_pow hπ] at hdeg
    exact hdeg.trans_le (by exact_mod_cast hlen))⟩
  refine ⟨x, Subtype.ext ?_⟩
  rw [wronskianJet_val]
  have hx : π ^ e ∣ rowWronskian D x.val - rowWronskian D (D * y) :=
    pow_dvd_rowWronskian_sub_of_dvd e (dvd_modByMonic_sub (D * y) (π ^ (e+1)))
  have hy' : π ^ e ∣ rowWronskian D (D * y) - z.val := by
    rw [rowWronskian_mul]
    convert dvd_add hz (dvd_mul_of_dvd_right hy (D ^ 2)) using 1
    ring
  have hsum : π ^ e ∣ rowWronskian D x.val - z.val := by
    convert dvd_add hx hy' using 1
    ring
  have hmod : z.val %ₘ (π ^ e) = z.val :=
    (modByMonic_eq_self_iff (hπ.pow e)).mpr (by
      rw [degree_eq_natDegree (hπ.pow e).ne_zero]
      exact Polynomial.mem_degreeLT.mp z.property)
  exact (modByMonic_eq_of_dvd_sub (hπ.pow e) hsum).trans hmod

/-- The image of a surjective jet onto residues modulo `π^e` has exactly
`e * deg(π)` dimensions over the coefficient field. -/
theorem finrank_wronskianJet_range {π D : F[X]} (hπ : π.Monic) (hs : π.Separable)
    (hD : IsCoprime π D) {e n : ℕ}
    (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0)
    (hlen : (e+1) * π.natDegree ≤ n) :
    Module.finrank F (LinearMap.range (wronskianJet D (π ^ e) (hπ.pow e) n)) =
      e * π.natDegree := by
  rw [LinearMap.range_eq_top.mpr (wronskianJet_surjective hπ hs hD hc hlen), finrank_top,
    (Polynomial.degreeLTEquiv F _).finrank_eq, Module.finrank_fin_fun, hπ.natDegree_pow]

private def addFiberEquivKer {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    {z : H} (a : G) (ha : f a = z) : {g : G // f g = z} ≃ f.ker where
  toFun x := ⟨x.val - a, AddMonoidHom.mem_ker.mpr (by rw [map_sub, x.property, ha, sub_self])⟩
  invFun k := ⟨k.val + a, by rw [map_add, AddMonoidHom.mem_ker.mp k.property, zero_add, ha]⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (add_sub_cancel_right _ _)

section Count

variable [Fintype F]

private theorem natCard_box (n : ℕ) : Nat.card (V F n) = (Fintype.card F) ^ n := by
  rw [Nat.card_eq_fintype_card, card_V]

/-- Every affine jet fiber has the same cardinality. A sufficient degree
box is essential: this theorem makes no assertion for shorter boxes. -/
theorem card_wronskian_fiber {π D : F[X]} (hπ : π.Monic) (hs : π.Separable)
    (hD : IsCoprime π D) {e n : ℕ}
    (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0)
    (hlen : (e+1) * π.natDegree ≤ n) (A : F[X]) :
    Nat.card {x : V F n // π ^ e ∣ rowWronskian D x.val - A} =
      (Fintype.card F) ^ (n - e * π.natDegree) := by
  let f := (wronskianJet D (π ^ e) (hπ.pow e) n).toAddMonoidHom
  let z := residueBox (π ^ e) (hπ.pow e) A
  have hf : Function.Surjective f := wronskianJet_surjective hπ hs hD hc hlen
  obtain ⟨a, ha⟩ := hf z
  have heq : Nat.card {x : V F n // π ^ e ∣ rowWronskian D x.val - A} = Nat.card f.ker := by
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight ?_).trans (addFiberEquivKer f a ha)
    intro x
    exact (wronskianJet_eq_residueBox_iff (D := D) (hπ.pow e) x A).symm
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective hf
  change Nat.card f.ker * Nat.card (V F (π ^ e).natDegree) = Nat.card (V F n) at hcard
  have hpow : (Fintype.card F) ^ (π ^ e).natDegree =
      (Fintype.card F) ^ (e * π.natDegree) :=
    congrArg (fun d : ℕ => (Fintype.card F) ^ d) (hπ.natDegree_pow e)
  rw [natCard_box, natCard_box, hpow] at hcard
  have hed : e * π.natDegree ≤ n := (Nat.mul_le_mul_right _ (Nat.le_succ e)).trans hlen
  rw [heq]
  apply Nat.mul_right_cancel (pow_pos (Fintype.card_pos (α := F)) (e * π.natDegree))
  calc
    _ = (Fintype.card F) ^ n := hcard
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hed]

/-- Exact rational proportion of a prescribed affine jet fiber in a full
coefficient box. -/
theorem proportion_wronskian_fiber {π D : F[X]} (hπ : π.Monic) (hs : π.Separable)
    (hD : IsCoprime π D) {e n : ℕ}
    (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0)
    (hlen : (e+1) * π.natDegree ≤ n) (A : F[X]) :
    (Nat.card {x : V F n // π ^ e ∣ rowWronskian D x.val - A} : ℚ) /
      (Nat.card (V F n) : ℚ) = ((Fintype.card F : ℚ) ^ (e * π.natDegree))⁻¹ := by
  rw [card_wronskian_fiber hπ hs hD hc hlen A, natCard_box]
  simp only [Nat.cast_pow]
  let q : ℚ := Fintype.card F
  change q ^ (n - e * π.natDegree) / q ^ n = (q ^ (e * π.natDegree))⁻¹
  have hed : e * π.natDegree ≤ n := (Nat.mul_le_mul_right _ (Nat.le_succ e)).trans hlen
  have hn : q ^ n = q ^ (n - e * π.natDegree) * q ^ (e * π.natDegree) := by
    rw [← pow_add, Nat.sub_add_cancel hed]
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hn, div_mul_eq_div_div, div_self (pow_ne_zero _ hq), one_div]

omit [Fintype F] in
private theorem one_digit_nonzero (k : ℕ) (hk : 0 < k) (hk' : k ≤ 1) : (k : F) ≠ 0 := by
  have h : k = 1 := by omega
  simp [h]

omit [Fintype F] in
private theorem two_digits_nonzero (htwo : (2 : F) ≠ 0) (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2) :
    (k : F) ≠ 0 := by
  have h : k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl
  · simp
  · simpa using htwo

/-- A given monic irreducible `π` divides a prescribed affine row
Wronskian with exact proportion `q^(-deg π)` in the full coefficient box. -/
theorem proportion_simple_factor {π D : F[X]} (hπ : π.Monic) (hirr : Irreducible π)
    (hD : ¬ π ∣ D) {n : ℕ} (hlen : 2 * π.natDegree ≤ n) (A : F[X]) :
    (Nat.card {x : V F n // π ∣ rowWronskian D x.val - A} : ℚ) /
      (Nat.card (V F n) : ℚ) = ((Fintype.card F : ℚ) ^ π.natDegree)⁻¹ := by
  have hs : π.Separable := PerfectField.separable_iff_squarefree.mpr hirr.squarefree
  have hcop := (hirr.isCoprime_or_dvd D).resolve_right hD
  simpa only [pow_one, one_mul] using
    proportion_wronskian_fiber hπ hs hcop (e := 1) one_digit_nonzero hlen A

/-- In odd characteristic a given monic irreducible square divides a
prescribed affine row Wronskian with exact proportion `q^(-2 deg π)`
when the free coefficient length is at least `3 deg π`. -/
theorem proportion_repeated_factor {π D : F[X]} (hπ : π.Monic) (hirr : Irreducible π)
    (hD : ¬ π ∣ D) (htwo : (2 : F) ≠ 0) {n : ℕ} (hlen : 3 * π.natDegree ≤ n) (A : F[X]) :
    (Nat.card {x : V F n // π ^ 2 ∣ rowWronskian D x.val - A} : ℚ) /
      (Nat.card (V F n) : ℚ) = ((Fintype.card F : ℚ) ^ (2 * π.natDegree))⁻¹ := by
  have hs : π.Separable := PerfectField.separable_iff_squarefree.mpr hirr.squarefree
  have hcop := (hirr.isCoprime_or_dvd D).resolve_right hD
  exact proportion_wronskian_fiber hπ hs hcop (e := 2) (two_digits_nonzero htwo) hlen A

/-- Exact proportion for the actual cofactor row `W(DG, C₀-Gx)` away
from the factors of `DG`; the initial cofactor `C₀` is arbitrary. -/
theorem proportion_cofactor_wronskian {π D G : F[X]} (hπ : π.Monic) (hs : π.Separable)
    (hD : IsCoprime π D) (hG : IsCoprime π G) {e n : ℕ}
    (hc : ∀ k : ℕ, 0 < k → k ≤ e → (k : F) ≠ 0)
    (hlen : (e+1) * π.natDegree ≤ n) (C₀ : F[X]) :
    (Nat.card {x : V F n // π ^ e ∣ wronskian (D*G) (C₀ - G*x.val)} : ℚ) /
      (Nat.card (V F n) : ℚ) = ((Fintype.card F : ℚ) ^ (e * π.natDegree))⁻¹ := by
  let W₀ := wronskian (D*G) C₀
  have hcopG : IsCoprime (π ^ e) (G ^ 2) := hG.pow
  obtain ⟨A, _, hA⟩ := exists_lowDegree_mul_congr (hπ.pow e) hcopG (-W₀)
  have hbase : π ^ e ∣ W₀ + G ^ 2 * A := by
    convert dvd_neg.mpr hA using 1
    ring
  have heq (x : V F n) :
      (π ^ e ∣ wronskian (D*G) (C₀-G*x.val)) ↔ (π ^ e ∣ rowWronskian D x.val - A) := by
    rw [wronskian_cofactor_shift]
    change (π ^ e ∣ W₀ + G ^ 2 * rowWronskian D x.val) ↔ _
    constructor
    · intro h
      apply hcopG.dvd_of_dvd_mul_left
      convert dvd_sub h hbase using 1
      ring
    · intro h
      convert dvd_add hbase (dvd_mul_of_dvd_right h (G ^ 2)) using 1
      ring
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq)]
  exact proportion_wronskian_fiber hπ hs hD hc hlen A

/-- Exact first-power divisibility proportion for the cofactor row
away from the factors of both its multipliers. -/
theorem proportion_simple_cofactor_factor {π D G : F[X]} (hπ : π.Monic)
    (hirr : Irreducible π) (hD : ¬ π ∣ D) (hG : ¬ π ∣ G)
    {n : ℕ} (hlen : 2 * π.natDegree ≤ n) (C₀ : F[X]) :
    (Nat.card {x : V F n // π ∣ wronskian (D*G) (C₀ - G*x.val)} : ℚ) /
      (Nat.card (V F n) : ℚ) = ((Fintype.card F : ℚ) ^ π.natDegree)⁻¹ := by
  simpa only [pow_one, one_mul] using
    proportion_cofactor_wronskian hπ (PerfectField.separable_iff_squarefree.mpr hirr.squarefree)
      ((hirr.isCoprime_or_dvd D).resolve_right hD) ((hirr.isCoprime_or_dvd G).resolve_right hG)
      (e := 1) one_digit_nonzero hlen C₀

/-- Exact square-divisibility proportion for a cofactor row, in odd
characteristic and away from the factors of both its multipliers. -/
theorem proportion_repeated_cofactor_factor {π D G : F[X]} (hπ : π.Monic)
    (hirr : Irreducible π) (hD : ¬ π ∣ D) (hG : ¬ π ∣ G) (htwo : (2 : F) ≠ 0)
    {n : ℕ} (hlen : 3 * π.natDegree ≤ n) (C₀ : F[X]) :
    (Nat.card {x : V F n // π ^ 2 ∣ wronskian (D*G) (C₀ - G*x.val)} : ℚ) /
      (Nat.card (V F n) : ℚ) = ((Fintype.card F : ℚ) ^ (2 * π.natDegree))⁻¹ :=
  proportion_cofactor_wronskian hπ (PerfectField.separable_iff_squarefree.mpr hirr.squarefree)
    ((hirr.isCoprime_or_dvd D).resolve_right hD) ((hirr.isCoprime_or_dvd G).resolve_right hG)
    (e := 2) (two_digits_nonzero htwo) hlen C₀

end Count

end OddTwin.LocalDerivativeJets
