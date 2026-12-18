module

public import OddTwin.Core.Basic
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Tactic

/-!
# Exact count of monic squarefree polynomials

The nonsquarefree monics of degree n+2 are in bijection with F times
the monics of degree n. Remove the constant coefficient from the
(nonconstant) monic square part and divide it by X, keeping the
squarefree part unchanged.
-/

open Polynomial UniqueFactorizationMonoid

namespace OddTwin.SquarefreeMonicCount

@[expose] public section

variable {F : Type*} [Field F]

structure SquareDecomp (A : F[X]) where
  core : F[X]
  root : F[X]
  core_monic : core.Monic
  root_monic : root.Monic
  core_squarefree : Squarefree core
  eq_mul_sq : A = core * root ^ 2

theorem squareDecomp_nonempty {A : F[X]} (hA : A.Monic) :
    Nonempty (SquareDecomp A) := by
  classical
  generalize hdeg : A.natDegree = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hs : Squarefree A
    · exact ⟨⟨A, 1, hA, monic_one, hs, by simp⟩⟩
    · have hr : ∃ r : F[X], r * r ∣ A ∧ ¬ IsUnit r := by
        simp only [Squarefree, not_forall] at hs
        obtain ⟨r, hd, hu⟩ := hs
        exact ⟨r, hd, hu⟩
      obtain ⟨r, hrA, hrU⟩ := hr
      have hrn : r ≠ 0 := by
        intro hz
        rw [hz, zero_mul, zero_dvd_iff] at hrA
        exact hA.ne_zero hrA
      obtain ⟨P, hP⟩ := exists_mem_normalizedFactors hrn hrU
      obtain ⟨hPi, hPm, hPr⟩ := (Polynomial.mem_normalizedFactors_iff hrn).mp hP
      obtain ⟨g, hg⟩ := (mul_dvd_mul hPr hPr).trans hrA
      have hgm : g.Monic := (hPm.mul hPm).of_mul_monic_left (hg ▸ hA)
      have hgd : g.natDegree < n := by
        have hpos := hPi.natDegree_pos
        rw [hg, natDegree_mul (mul_ne_zero hPm.ne_zero hPm.ne_zero) hgm.ne_zero,
          natDegree_mul hPm.ne_zero hPm.ne_zero] at hdeg
        omega
      obtain ⟨d⟩ := ih g.natDegree hgd hgm rfl
      refine ⟨⟨d.core, P * d.root, d.core_monic, hPm.mul d.root_monic,
        d.core_squarefree, ?_⟩⟩
      calc
        _ = P * P * g := hg
        _ = P * P * (d.core * d.root ^ 2) := congrArg (fun x => P * P * x) d.eq_mul_sq
        _ = _ := by ring

instance (A : F[X]) : Subsingleton (SquareDecomp A) := by
  classical
  constructor
  intro a b
  have hEq := congrArg normalizedFactors (a.eq_mul_sq.symm.trans b.eq_mul_sq)
  rw [normalizedFactors_mul a.core_monic.ne_zero (pow_ne_zero _ a.root_monic.ne_zero),
    normalizedFactors_mul b.core_monic.ne_zero (pow_ne_zero _ b.root_monic.ne_zero),
    normalizedFactors_pow, normalizedFactors_pow] at hEq
  have ha := Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors a.core_monic.ne_zero).mp a.core_squarefree)
  have hb := Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors b.core_monic.ne_zero).mp b.core_squarefree)
  have hcounts (P : F[X]) :
      (normalizedFactors a.core).count P = (normalizedFactors b.core).count P ∧
      (normalizedFactors a.root).count P = (normalizedFactors b.root).count P := by
    have hh := congrArg (Multiset.count P) hEq
    simp only [Multiset.count_add, Multiset.count_nsmul, two_mul] at hh
    have h₁ := ha P
    have h₂ := hb P
    omega
  have hCore := congrArg Multiset.prod (Multiset.ext.mpr (fun P => (hcounts P).1))
  have hRoot := congrArg Multiset.prod (Multiset.ext.mpr (fun P => (hcounts P).2))
  rw [prod_normalizedFactors_eq a.core_monic.ne_zero, prod_normalizedFactors_eq b.core_monic.ne_zero,
    a.core_monic.normalize_eq_self, b.core_monic.normalize_eq_self] at hCore
  rw [prod_normalizedFactors_eq a.root_monic.ne_zero, prod_normalizedFactors_eq b.root_monic.ne_zero,
    a.root_monic.normalize_eq_self, b.root_monic.normalize_eq_self] at hRoot
  cases a
  cases b
  cases hCore
  cases hRoot
  rfl

noncomputable def decompose {A : F[X]} (hA : A.Monic) : SquareDecomp A :=
  Classical.choice (squareDecomp_nonempty hA)

theorem squarePart_natDegree_pos_of_not_squarefree {A : F[X]} (d : SquareDecomp A)
    (hn : ¬ Squarefree A) : 0 < d.root.natDegree := by
  by_contra hh
  have hOne := d.root_monic.natDegree_eq_zero.mp (by omega : d.root.natDegree = 0)
  rw [d.eq_mul_sq, hOne, one_pow, mul_one] at hn
  exact hn d.core_squarefree

theorem monic_shiftX_add_constant {B : F[X]} (hB : B.Monic) (c : F) :
    (B * X + C c).Monic ∧ (B * X + C c).natDegree = B.natDegree + 1 := by
  have hd : (C c).degree < (B * X).degree := by
    have hBX := degree_eq_natDegree (mul_ne_zero hB.ne_zero X_ne_zero)
    rw [natDegree_mul hB.ne_zero X_ne_zero, natDegree_X] at hBX
    exact (degree_C_le : (C c).degree ≤ 0).trans_lt (by rw [hBX]; exact_mod_cast Nat.succ_pos _)
  refine ⟨(hB.mul monic_X).add_of_left hd, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt hd, natDegree_mul hB.ne_zero X_ne_zero, natDegree_X]

theorem monic_divX_of_pos {B : F[X]} (hB : B.Monic) (hBp : 0 < B.natDegree) : B.divX.Monic := by
  have hn : B.divX ≠ 0 := by
    intro hz
    have he := divX_mul_X_add B
    rw [hz, zero_mul, zero_add] at he
    have hEq := congrArg natDegree he
    rw [natDegree_C] at hEq
    omega
  have hd : (C (B.coeff 0)).degree < (B.divX * X).degree := by
    have hBX := degree_eq_natDegree (mul_ne_zero hn X_ne_zero)
    rw [natDegree_mul hn X_ne_zero, natDegree_X] at hBX
    exact (degree_C_le : (C (B.coeff 0)).degree ≤ 0).trans_lt
      (by rw [hBX]; exact_mod_cast Nat.succ_pos _)
  have he := hB.leadingCoeff
  rw [← divX_mul_X_add B, add_comm (B.divX * X) (C (B.coeff 0)), leadingCoeff_add_of_degree_lt hd,
    leadingCoeff_mul, leadingCoeff_X, mul_one] at he
  exact he

abbrev NonSquarefreeMonic (F : Type*) [Field F] (n : ℕ) :=
  {A : M F n // ¬ Squarefree A.1}

noncomputable def removeSquareDigit (n : ℕ) (A : NonSquarefreeMonic F (n + 2)) :
    F × M F n := by
  let d := decompose A.1.2.1
  have hpos := squarePart_natDegree_pos_of_not_squarefree d A.2
  have hQ := monic_divX_of_pos d.root_monic hpos
  refine ⟨d.root.coeff 0, ⟨d.core * d.root.divX ^ 2, d.core_monic.mul (hQ.pow 2), ?_⟩⟩
  have h := congrArg natDegree d.eq_mul_sq
  rw [A.1.2.2, natDegree_mul d.core_monic.ne_zero (pow_ne_zero _ d.root_monic.ne_zero), natDegree_pow] at h
  rw [natDegree_mul d.core_monic.ne_zero (pow_ne_zero _ hQ.ne_zero), natDegree_pow,
    natDegree_divX_eq_natDegree_tsub_one]
  omega

noncomputable def addSquareDigit (n : ℕ) (z : F × M F n) :
    NonSquarefreeMonic F (n + 2) := by
  let d := decompose z.2.2.1
  let B := d.root * X + C z.1
  have hB := monic_shiftX_add_constant d.root_monic z.1
  refine ⟨⟨d.core * B ^ 2, d.core_monic.mul (hB.1.pow 2), ?_⟩, ?_⟩
  · have h := congrArg natDegree d.eq_mul_sq
    rw [z.2.2.2, natDegree_mul d.core_monic.ne_zero (pow_ne_zero _ d.root_monic.ne_zero), natDegree_pow] at h
    rw [natDegree_mul d.core_monic.ne_zero (pow_ne_zero _ hB.1.ne_zero), natDegree_pow]
    change d.core.natDegree + 2 * B.natDegree = _
    rw [show B.natDegree = d.root.natDegree + 1 from hB.2]
    omega
  · intro hs
    have hd : B * B ∣ d.core * B ^ 2 := ⟨d.core, by ring⟩
    have hu : IsUnit B := hs B hd
    have hz := natDegree_eq_zero_of_isUnit hu
    have he : B.natDegree = d.root.natDegree + 1 := hB.2
    omega

noncomputable def nonsquarefreeMonicEquiv (n : ℕ) : NonSquarefreeMonic F (n + 2) ≃ F × M F n where
  toFun := removeSquareDigit n
  invFun := addSquareDigit n
  left_inv A := by
    let d := decompose A.1.2.1
    let z := removeSquareDigit n A
    have hpos := squarePart_natDegree_pos_of_not_squarefree d A.2
    let e : SquareDecomp z.2.1 := ⟨d.core, d.root.divX, d.core_monic,
      monic_divX_of_pos d.root_monic hpos, d.core_squarefree, rfl⟩
    have hE : decompose z.2.2.1 = e := Subsingleton.elim _ _
    apply Subtype.ext
    apply Subtype.ext
    change (decompose z.2.2.1).core * ((decompose z.2.2.1).root * X + C z.1) ^ 2 = A.1.1
    rw [hE]
    change d.core * (d.root.divX * X + C (d.root.coeff 0)) ^ 2 = A.1.1
    rw [divX_mul_X_add, ← d.eq_mul_sq]
  right_inv z := by
    let d := decompose z.2.2.1
    let B := d.root * X + C z.1
    let A := addSquareDigit n z
    let e : SquareDecomp A.1.1 := ⟨d.core, B, d.core_monic,
      (monic_shiftX_add_constant d.root_monic z.1).1, d.core_squarefree, rfl⟩
    have hE : decompose A.1.2.1 = e := Subsingleton.elim _ _
    have hBX : B.divX = d.root := by
      ext i
      simp only [coeff_divX, B, coeff_add, coeff_mul_X, coeff_C_succ, add_zero]
    have hBc : B.coeff 0 = z.1 := by simp [B]
    apply Prod.ext
    · change (decompose A.1.2.1).root.coeff 0 = z.1
      rw [hE]
      exact hBc
    · apply Subtype.ext
      change (decompose A.1.2.1).core * (decompose A.1.2.1).root.divX ^ 2 = z.2.1
      rw [hE]
      change d.core * B.divX ^ 2 = z.2.1
      rw [hBX, ← d.eq_mul_sq]

theorem card_nonsquarefreeMonic [Fintype F] (n : ℕ) :
    Nat.card (NonSquarefreeMonic F (n + 2)) = Fintype.card F ^ (n + 1) := by
  rw [Nat.card_congr (nonsquarefreeMonicEquiv n (F := F)), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_M, pow_succ, mul_comm]

theorem card_squarefreeMonic [Fintype F] (n : ℕ) :
    Nat.card {A : M F (n + 2) // Squarefree A.1} =
      Fintype.card F ^ (n + 2) - Fintype.card F ^ (n + 1) := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun A : M F (n + 2) => Squarefree A.1))
  rw [Nat.card_sum, show {A : M F (n + 2) // ¬ Squarefree A.1} = NonSquarefreeMonic F (n+2) from rfl,
    card_nonsquarefreeMonic, Nat.card_eq_fintype_card (α := ↥(M F (n + 2))), card_M] at h
  omega


theorem squarefree_of_monic_natDegree_le_one {A : F[X]} (hA : A.Monic) (hdeg : A.natDegree ≤ 1) :
    Squarefree A := by
  by_contra hns
  let d := decompose hA
  have hpos := squarePart_natDegree_pos_of_not_squarefree d hns
  have h := congrArg natDegree d.eq_mul_sq
  rw [natDegree_mul d.core_monic.ne_zero (pow_ne_zero _ d.root_monic.ne_zero), natDegree_pow] at h
  omega

theorem card_squarefreeMonic_low [Fintype F] {n : ℕ} (hn : n ≤ 1) :
    Nat.card {A : M F n // Squarefree A.1} = Fintype.card F ^ n := by
  let e : {A : M F n // Squarefree A.1} ≃ M F n := {
    toFun := Subtype.val
    invFun := fun A => ⟨A, squarefree_of_monic_natDegree_le_one A.2.1 (A.2.2.symm ▸ hn)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_M]


end
end OddTwin.SquarefreeMonicCount
