module

public import OddTwin.Core.MarkedTwoPeriodPellet

import Mathlib.Tactic

/-!
# Literal marked same-D rows in the two-period signed estimate

The residue parameter has exactly the paper's free degree
m = n-v-2u and t-length numFrobSlots p (m-deg D).
Both copies share the actual A-step. The two Y/J numerators are monic
and keep the original nonzero field slope lambda; no cross
multiplication or extra top-coefficient freedom is introduced.
-/

open Polynomial Finset
open scoped BigOperators
open OddTwin.CartierWronskian (wronskian)
open OddTwin.ConditionalSmoothingBox
open OddTwin.SameDLocalCompletion (sameD_monic_factor_step source_sameD_copy_equations PolyPeriodic)
open OddTwin.TwoCopyDerivativeExceptional (numFrobSlots)
open OddTwin.MarkedRepairedCompletion
open OddTwin.MarkedTwoPeriodPellet (normBoundOne literalSignedMean signed_pellet_two_period_surrogate)

namespace OddTwin.MarkedLiteralTwoPeriod

@[expose] public section

noncomputable section

variable {F : Type*} [Field F]

/-- Only the finite algebraic source. No distribution is imposed on its
marks, offset, or common smoothing prime. -/
structure LiteralPair (F : Type*) [Field F] (n u v : ℕ) where
  E₁ : M F v
  E₂ : M F v
  J₁ : M F u
  J₂ : M F u
  A : M F (n-v)
  U₁ : M F (n-u)
  U₂ : M F (n-u)
  D : F[X]
  Dmonic : D.Monic
  lam : F
  lam_ne_zero : lam ≠ 0
  offset : F[X]
  left_mark : J₁.1*U₁.1 = C lam*E₁.1*A.1 + offset
  right_mark : J₂.1*U₂.1 = C lam*E₂.1*A.1 + offset
  hu : u < n
  hv : v < n
  hroom : v+2*u ≤ n

namespace LiteralPair

variable {n u v : ℕ}

def aMarks (L : LiteralPair F n u v) : F[X] := L.J₁.1*L.J₂.1
def leftMarks (L : LiteralPair F n u v) : F[X] := L.E₁.1*L.J₂.1
def rightMarks (L : LiteralPair F n u v) : F[X] := L.E₂.1*L.J₁.1

abbrev length (L : LiteralPair F n u v) (p : ℕ) : ℕ := numFrobSlots p (n-v-2*u-L.D.natDegree)

def Aeval (L : LiteralPair F n u v) (p : ℕ) (t : F[X]) : F[X] :=
  L.A.1 + L.J₁.1*L.J₂.1*L.D*t^p

def U₁eval (L : LiteralPair F n u v) (p : ℕ) (t : F[X]) : F[X] :=
  L.U₁.1 + C L.lam*(L.D*L.leftMarks)*t^p

def U₂eval (L : LiteralPair F n u v) (p : ℕ) (t : F[X]) : F[X] :=
  L.U₂.1 + C L.lam*(L.D*L.rightMarks)*t^p

theorem literal_mark_equations (L : LiteralPair F n u v) (p : ℕ) (t : F[X]) :
    L.J₁.1 * L.U₁eval p t = C L.lam * L.E₁.1 * L.Aeval p t + L.offset ∧
    L.J₂.1 * L.U₂eval p t = C L.lam * L.E₂.1 * L.Aeval p t + L.offset :=
  source_sameD_copy_equations p L.lam L.E₁.1 L.E₂.1 L.J₁.1 L.J₂.1 L.D
    L.A.1 L.U₁.1 L.U₂.1 L.offset t L.left_mark L.right_mark

theorem aMarks_monic (L : LiteralPair F n u v) : L.aMarks.Monic := L.J₁.2.1.mul L.J₂.2.1
theorem leftMarks_monic (L : LiteralPair F n u v) : L.leftMarks.Monic := L.E₁.2.1.mul L.J₂.2.1
theorem rightMarks_monic (L : LiteralPair F n u v) : L.rightMarks.Monic := L.E₂.2.1.mul L.J₁.2.1

theorem aMarks_cap (L : LiteralPair F n u v) : L.aMarks.natDegree + (n-v-2*u) ≤ n-v := by
  rw [aMarks, Monic.natDegree_mul L.J₁.2.1 L.J₂.2.1, L.J₁.2.2, L.J₂.2.2]
  have hroom := L.hroom
  omega

theorem leftMarks_cap (L : LiteralPair F n u v) (hrow : v+2*u ≤ n) :
    L.leftMarks.natDegree + (n-v-2*u) ≤ n-u := by
  rw [leftMarks, Monic.natDegree_mul L.E₁.2.1 L.J₂.2.1, L.E₁.2.2, L.J₂.2.2]
  omega

theorem rightMarks_cap (L : LiteralPair F n u v) (hrow : v+2*u ≤ n) :
    L.rightMarks.natDegree + (n-v-2*u) ≤ n-u := by
  rw [rightMarks, Monic.natDegree_mul L.E₂.2.1 L.J₁.2.1, L.E₂.2.2, L.J₁.2.2]
  omega

/-- The genuine Pellet guards, stated directly in the literal three
anchor/denominator pairs. -/
structure PelletGuards (L : LiteralPair F n u v) : Prop where
  resA : (L.D*L.aMarks).resultant L.A.1 ≠ 0
  res₁ : (L.D*L.leftMarks).resultant L.U₁.1 ≠ 0
  res₂ : (L.D*L.rightMarks).resultant L.U₂.1 ≠ 0
  wrA : wronskian (L.D*L.aMarks) L.A.1 ≠ 0
  wr₁ : wronskian (L.D*L.leftMarks) L.U₁.1 ≠ 0
  wr₂ : wronskian (L.D*L.rightMarks) L.U₂.1 ≠ 0

/-- The exact source row constructor for an arbitrary scalar field
slope. Choosing one p-th root does not enlarge a coefficient box. -/
def factorRow {p m c : ℕ} [Fact p.Prime] (D G : F[X]) (s a : F) (hroot : a^p=s)
    (U : M F c) (hcap : G.natDegree+m ≤ c) (hc : 0 < c)
    (hD : D.Monic) (hG : G.Monic) (hRes : (D*G).resultant U.1 ≠ 0)
    (hW : wronskian (D*G) U.1 ≠ 0) : ScaledPowerRow F p (numFrobSlots p (m-D.natDegree)) where
  denominator := D*G
  anchor := U.1
  multiplier := C a
  deg := c
  deg_pos := hc
  denominator_monic := hD.mul hG
  resultant_ne_zero := hRes
  wronskian_ne_zero := hW
  in_monic_box t := by
    have he : (D*G)*(C a*t.1)^p = C s*(D*G)*t.1^p := by
      rw [mul_pow,← map_pow,hroot]; ring
    rw [he]
    exact sameD_monic_factor_step (Fact.out (p := p.Prime)).pos D G s U hcap t

theorem factorRow_eval {p m c : ℕ} [Fact p.Prime] (D G : F[X]) (s a : F) (hroot : a^p=s)
    (U : M F c) (hcap : G.natDegree+m ≤ c) (hc : 0 < c)
    (hD : D.Monic) (hG : G.Monic) (hRes : (D*G).resultant U.1 ≠ 0)
    (hW : wronskian (D*G) U.1 ≠ 0) (t : F[X]) :
    (factorRow D G s a hroot U hcap hc hD hG hRes hW).eval t =
      U.1 + C s*(D*G)*t^p := by
  change U.1 + (D*G)*(C a*t)^p = _
  rw [mul_pow,← map_pow,hroot]
  ring

theorem factorRow_slope {p m c : ℕ} [Fact p.Prime] (D G : F[X]) (s a : F) (hroot : a^p=s)
    (U : M F c) (hcap : G.natDegree+m ≤ c) (hc : 0 < c)
    (hD : D.Monic) (hG : G.Monic) (hRes : (D*G).resultant U.1 ≠ 0)
    (hW : wronskian (D*G) U.1 ≠ 0) :
    (factorRow D G s a hroot U hcap hc hD hG hRes hW).slope = (D*G)*C s := by
  change (D*G)*(C a)^p = _
  rw [← map_pow,hroot]

variable [Fintype F]

theorem exists_root (p : ℕ) [Fact p.Prime] [CharP F p] (s : F) : ∃ a : F, a^p=s :=
  Finite.surjective_of_injective (frobenius_inj F p) s

def rowA (L : LiteralPair F n u v) (p : ℕ) [Fact p.Prime] (h : L.PelletGuards) :
    ScaledPowerRow F p (L.length p) :=
  factorRow L.D L.aMarks 1 1 (one_pow p) L.A L.aMarks_cap (by have := L.hv; omega)
    L.Dmonic L.aMarks_monic h.resA h.wrA

def row₁ (L : LiteralPair F n u v) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hr : v+2*u ≤ n) (h : L.PelletGuards) : ScaledPowerRow F p (L.length p) :=
  factorRow L.D L.leftMarks L.lam (Classical.choose (exists_root p L.lam))
    (Classical.choose_spec (exists_root p L.lam)) L.U₁ (L.leftMarks_cap hr)
    (by have := L.hu; omega) L.Dmonic L.leftMarks_monic h.res₁ h.wr₁

def row₂ (L : LiteralPair F n u v) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hr : v+2*u ≤ n) (h : L.PelletGuards) : ScaledPowerRow F p (L.length p) :=
  factorRow L.D L.rightMarks L.lam (Classical.choose (exists_root p L.lam))
    (Classical.choose_spec (exists_root p L.lam)) L.U₂ (L.rightMarks_cap hr)
    (by have := L.hu; omega) L.Dmonic L.rightMarks_monic h.res₂ h.wr₂

omit [Fintype F] in
theorem rowA_eval (L : LiteralPair F n u v) (p : ℕ) [Fact p.Prime]
    (h : L.PelletGuards) (t : F[X]) :
    (L.rowA p h).eval t = L.Aeval p t := by
  rw [rowA,factorRow_eval,Aeval,aMarks,C_1,one_mul]
  ring

theorem row₁_eval (L : LiteralPair F n u v) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hr : v+2*u ≤ n) (h : L.PelletGuards) (t : F[X]) :
    (L.row₁ p hr h).eval t = L.U₁eval p t := by
  rw [row₁,factorRow_eval]
  rfl

theorem row₂_eval (L : LiteralPair F n u v) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hr : v+2*u ≤ n) (h : L.PelletGuards) (t : F[X]) :
    (L.row₂ p hr h).eval t = L.U₂eval p t := by
  rw [row₂,factorRow_eval]
  rfl

theorem row₁_slope_of_no_denominator_divisibility (L : LiteralPair F n u v) (p : ℕ)
    [Fact p.Prime] [CharP F p] (hr : v+2*u ≤ n) (h : L.PelletGuards) {P : F[X]}
    (hP : ¬ P ∣ L.D*L.leftMarks) : ¬ P ∣ (L.row₁ p hr h).slope := by
  rw [row₁,factorRow_slope]
  intro hd
  exact hP ((isUnit_C.mpr L.lam_ne_zero.isUnit).dvd_mul_right.mp hd)

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

def actualMean (L : LiteralPair F n u v) (p : ℕ)
    (f₁ f₂ : F[X] → ℂ) (ξ : AddChar (V F (L.length p)) ℂ) : ℂ :=
  𝔼 t : V F (L.length p), f₁ t.1 * (f₂ t.1 * (ξ t *
    ((UniqueFactorizationMonoid.moebius (L.Aeval p t.1)^2 *
      (UniqueFactorizationMonoid.moebius (L.U₁eval p t.1) *
        UniqueFactorizationMonoid.moebius (L.U₂eval p t.1)) : ℤ) : ℂ)))

theorem actualMean_eq (L : LiteralPair F n u v) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hr : v+2*u ≤ n) (h : L.PelletGuards)
    (f₁ f₂ : F[X] → ℂ) (ξ : AddChar (V F (L.length p)) ℂ) :
    literalSignedMean (L.rowA p h) (L.row₁ p hr h) (L.row₂ p hr h) f₁ f₂ ξ =
      L.actualMean p f₁ f₂ ξ := by
  simp only [literalSignedMean,actualMean,L.rowA_eval,L.row₁_eval,L.row₂_eval]

/-- The conditional bound on the literal original normalized marked
numerators, with their genuine A-squarefree filter and arbitrary
additive twist. The hypotheses are exactly two short covers of the
nonactive conductor factors and fixed periodic bounded weights. -/
theorem actual_sameD_two_period_surrogate (L : LiteralPair F n u v)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hr : v+2*u ≤ n) (h : L.PelletGuards)
    {P M₁ M₂ : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬ P ∣ L.D*L.leftMarks)
    (hM₁ : ¬ P ∣ M₁) (hM₂ : ¬ P ∣ M₂)
    (hg₁ : M₁.natDegree + P.natDegree ≤ L.length p)
    (hg₂ : M₂.natDegree + P.natDegree ≤ L.length p)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₀ : ∀ Q ∈ (L.rowA p h).factors.erase P, Q ∣ M₁ ∨ Q ∣ M₂)
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors.erase P, Q ∣ M₁ ∨ Q ∣ M₂)
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M₁ ∨ Q ∣ M₂)
    (f₁ f₂ : F[X] → ℂ) (hf₁ : PolyPeriodic M₁ f₁) (hf₂ : PolyPeriodic M₂ f₂)
    (hb₁ : normBoundOne f₁) (hb₂ : normBoundOne f₂)
    (ξ : AddChar (V F (L.length p)) ℂ) :
    let q := (Fintype.card F : ℝ)^P.natDegree
    ∃ S : ℂ, ‖S‖^4 ≤ (q-1)/q^2 ∧ ‖L.actualMean p f₁ f₂ ξ-S‖ ≤ q⁻¹ := by
  have hh := signed_pellet_two_period_surrogate hp2 (L.rowA p h) (L.row₁ p hr h) (L.row₂ p hr h)
    hPm (L.row₁_slope_of_no_denominator_divisibility p hr h hP) hM₁ hM₂ hg₁ hg₂
    hodd h₀ h₁ h₂ f₁ f₂ hf₁ hf₂ hb₁ hb₂ ξ
  rwa [L.actualMean_eq p hr h f₁ f₂ ξ] at hh

end LiteralPair
end
end
end OddTwin.MarkedLiteralTwoPeriod
