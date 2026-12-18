module

public import OddTwin.Core.CartierReverseDualShortProjection
import all OddTwin.Core.Basic
import Mathlib.Tactic

/-!
# Canonical finite Fourier expansion of the actual unit/log mask

This supplies the elementary expansion input of the conditional
short-progression estimate for the literal indicator weight.
The principal character is included. No nonprincipal prime
progression estimate is asserted.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierReverseDualShortProjection (unitLogClass)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase logPhase_mul logPhase_eq_of_residue)
open OddTwin.CartierActiveSlotNoLogCollision (exists_reduced_log_class_of_unit)

noncomputable section

namespace OddTwin.CartierCanonicalLogMaskFourier

variable {F : Type*} [Field F]

/-- The genuine additive character of the residue modulo B,
indexed by a test polynomial k. -/
def residueLogChar (φ : AddChar F ℂ) (B k : F[X]) : AddChar F[X] ℂ :=
  φ.compAddMonoidHom {
    toFun := fun x => residueCoeff F B (k*x)
    map_zero' := by simp [residueCoeff]
    map_add' := fun x y => by simp only [mul_add,residueCoeff,add_modByMonic,coeff_add] }

/-- Periodicity is actual divisibility modulo the full B. -/
theorem residueLogChar_period (φ : AddChar F ℂ) {B : F[X]} (hB : B.Monic) (k : F[X]) :
    ∀ x, B ∣ x → residueLogChar φ B k x=1 := by
  intro x hx
  change φ ((k*x %ₘ B).coeff (B.natDegree-1)) = 1
  rw [(modByMonic_eq_zero_iff_dvd hB).mpr (dvd_mul_of_dvd_right hx k)]
  simp

/-- The zero index really is the principal residue character. -/
theorem residueLogChar_zero (φ : AddChar F ℂ) (B : F[X]) :
    residueLogChar φ B 0 = 1 := by
  ext x
  change φ ((0*x %ₘ B).coeff (B.natDegree-1)) = 1
  simp

variable [Fintype F]

theorem norm_residueLogChar (φ : AddChar F ℂ) (B k x : F[X]) :
    ‖residueLogChar φ B k x‖=1 := by
  change ‖φ (residueCoeff F B (k*x))‖=1
  exact AddChar.norm_apply _ _

/-- Complete residue orthogonality on V_b. The normalization is
exact, not a distribution assumption on prime logarithms. -/
theorem residueLogChar_orthogonality (φ : AddChar F ℂ) (hφ : φ ≠ 1)
    {B : F[X]} (hB : B.Monic) (hb : 0 < B.natDegree) (x : F[X]) :
    (if B ∣ x then (1 : ℂ) else 0) =
      ((Fintype.card F : ℂ)^B.natDegree)⁻¹ *
        ∑ k : V F B.natDegree, residueLogChar φ B k.val x := by
  let y := x %ₘ B
  let C : AddChar (V F B.natDegree) ℂ := φ.compAddMonoidHom (OddTwin.pairing F B y B.natDegree)
  have hy : y.degree < (B.natDegree : WithBot ℕ) := by
    rw [← degree_eq_natDegree hB.ne_zero]
    exact degree_modByMonic_lt x hB
  have hC : C=0 ↔ B ∣ x := by
    have hT := OddTwin.char_pairing_is_trivial_iff F φ hφ B y (d := 0) ⟨hB,rfl⟩ hb hy
    rw [AddChar.one_eq_zero, mem_V_zero_iff F] at hT
    exact hT.trans (modByMonic_eq_zero_iff_dvd hB)
  have hchar (k : V F B.natDegree) : residueLogChar φ B k.val x=C k := by
    change φ ((k.val*x %ₘ B).coeff (B.natDegree-1)) = φ ((k.val*y %ₘ B).coeff (B.natDegree-1))
    have hy' : y %ₘ B=y := (modByMonic_eq_self_iff hB).mpr (degree_modByMonic_lt x hB)
    have hr : (k.val*y) %ₘ B = (k.val*x) %ₘ B := by
      rw [mul_modByMonic _ y,mul_modByMonic _ x,hy']
    rw [hr]
  simp_rw [hchar]
  rw [AddChar.sum_eq_ite]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h : B ∣ x <;> simp [h,hC,card_V,hq]

/-- Exact Fourier coefficients for the true complementary log
indicator on units, with a fixed unit first factor X. -/
def unitLogFourierCoeff (φ : AddChar F ℂ) (B xlog cs k : F[X]) : ℂ :=
  ((Fintype.card F : ℂ)^B.natDegree)⁻¹ *
    residueLogChar φ B k (-(xlog+cs))

/-- The actual unit/log mask is the canonical finite Fourier sum
required in the conditional two-slot bridge. Off the units, every
log phase vanishes. -/
theorem unitLogClass_canonical_fourier (φ : AddChar F ℂ) (hφ : φ ≠ 1)
    {B X xlog cs Y : F[X]} (hB : B.Monic) (hb : 0 < B.natDegree)
    (hX : IsCoprime B X) (hXlog : B ∣ X.derivative-xlog*X) :
    (if unitLogClass B cs Y then (1 : ℂ) else 0) =
      ∑ k : V F B.natDegree,
        unitLogFourierCoeff φ B xlog cs k.val *
          logPhase B hB (residueLogChar φ B k.val) (X*Y) := by
  by_cases hY : IsCoprime B Y
  · obtain ⟨d,hd⟩ := exists_reduced_log_class_of_unit hB hY
    have hc : unitLogClass B cs Y ↔ B ∣ d.val-cs := by
      have he : Y.derivative-cs*Y = (Y.derivative-d.val*Y)+Y*(d.val-cs) := by ring
      change IsCoprime B Y ∧ B ∣ Y.derivative-cs*Y ↔ _
      rw [he]
      constructor
      · rintro ⟨_,hh⟩
        have hj := dvd_sub hh hd
        rw [add_sub_cancel_left] at hj
        exact hY.dvd_of_dvd_mul_left hj
      · intro hh
        exact ⟨hY,dvd_add hd (dvd_mul_of_dvd_right hh _)⟩
    rw [hc, residueLogChar_orthogonality φ hφ hB hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    let χ := residueLogChar φ B k.val
    have hp : ∀ x, B ∣ x → χ x=1 := residueLogChar_period φ hB k.val
    change ((Fintype.card F : ℂ)^B.natDegree)⁻¹*χ (d.val-cs) =
      (((Fintype.card F : ℂ)^B.natDegree)⁻¹*χ (-(xlog+cs))) * logPhase B hB χ (X*Y)
    rw [logPhase_mul hB χ hp X Y,logPhase_eq_of_residue hB χ hp hX hXlog,
      logPhase_eq_of_residue hB χ hp hY hd]
    rw [show d.val-cs=(-(xlog+cs)+xlog)+d.val by ring, χ.map_add_eq_mul,χ.map_add_eq_mul]
    ring
  · have hn : ¬ IsCoprime B (X*Y) := fun h => hY (IsCoprime.mul_right_iff.mp h).2
    simp [unitLogClass,hY,logPhase,hn]

/-- Removing the principal residue character subtracts exactly the
unit baseline, not an unconditional term. This is the centered
weight requiring only nonprincipal prime progression estimates. -/
theorem unitLogClass_centered_canonical_fourier (φ : AddChar F ℂ) (hφ : φ ≠ 1)
    {B X xlog cs Y : F[X]} (hB : B.Monic) (hb : 0 < B.natDegree)
    (hX : IsCoprime B X) (hXlog : B ∣ X.derivative-xlog*X) :
    ((if unitLogClass B cs Y then (1 : ℂ) else 0) -
      if IsCoprime B Y then ((Fintype.card F : ℂ)^B.natDegree)⁻¹ else 0) =
      ∑ k ∈ (Finset.univ : Finset (V F B.natDegree)).erase 0,
        unitLogFourierCoeff φ B xlog cs k.val *
          logPhase B hB (residueLogChar φ B k.val) (X*Y) := by
  let g (k : V F B.natDegree) :=
    unitLogFourierCoeff φ B xlog cs k.val * logPhase B hB (residueLogChar φ B k.val) (X*Y)
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (V F B.natDegree)) g
    (Finset.mem_univ 0)
  have hzero : g 0 = (if IsCoprime B Y then ((Fintype.card F : ℂ)^B.natDegree)⁻¹ else 0) := by
    have hχ : residueLogChar φ B (0 : V F B.natDegree).val=1 := residueLogChar_zero φ B
    dsimp only [g,unitLogFourierCoeff]
    rw [hχ]
    by_cases hY : IsCoprime B Y
    · have hXY := hX.mul_right hY
      simp [logPhase,hY,hXY]
    · have hXY : ¬ IsCoprime B (X*Y) := fun h => hY (IsCoprime.mul_right_iff.mp h).2
      simp [logPhase,hY,hXY]
  rw [unitLogClass_canonical_fourier φ hφ hB hb hX hXlog]
  change (∑ k, g k) - _ = ∑ k ∈ (Finset.univ : Finset (V F B.natDegree)).erase 0, g k
  rw [← hsplit,hzero,add_sub_cancel_right]

end OddTwin.CartierCanonicalLogMaskFourier
