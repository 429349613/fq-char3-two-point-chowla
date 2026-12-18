module

public import OddTwin.Core.ConditionalSmoothingBox
public import OddTwin.Core.CartierWronskian
public import OddTwin.Core.TwoCopyDerivativeExceptional
import all OddTwin.Core.CartierWronskian

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Signed completion at one short prime

Uniformity here is exact. A prime character is summed over a full
residue box while an arbitrary bounded or unbounded weight is periodic
modulo an independent short polynomial. The final sum is zero, not
merely a bound on an unsigned exception.
-/

open Polynomial Finset
open scoped BigOperators
open OddTwin.ConditionalSmoothingBox (mem_box_mul_iff)
open OddTwin.CartierWronskian (residueQuadraticChar wronskian pellet_wronskian_identity)

namespace OddTwin.SameDLocalCompletion

@[expose] public section

variable {F : Type*} [Field F]

/-- Canonical degree-bounded representatives in a polynomial residue ring. -/
noncomputable def residueEquiv {P : F[X]} (hP : P.Monic) :
    V F P.natDegree ≃ AdjoinRoot P := by
  refine Equiv.ofBijective (fun v : V F P.natDegree => AdjoinRoot.mk P v.1) ⟨?_, ?_⟩
  · intro x y h
    have hd : P ∣ x.1 - y.1 := AdjoinRoot.mk_eq_mk.mp h
    have hl : (x.1 - y.1).degree < P.degree := by
      rw [degree_eq_natDegree hP.ne_zero]
      exact Polynomial.mem_degreeLT.mp ((V F _).sub_mem x.2 y.2)
    refine Subtype.ext (sub_eq_zero.mp ?_)
    by_contra hn
    exact hP.not_dvd_of_degree_lt hn hl hd
  · intro a
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective a
    refine ⟨⟨x %ₘ P, ?_⟩, AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub x P)⟩
    rw [Polynomial.mem_degreeLT, ← degree_eq_natDegree hP.ne_zero]
    exact degree_modByMonic_lt x hP

/-- Each residue class in a larger coefficient box has one free quotient box. -/
noncomputable def residueFibreEquiv {P : F[X]} (hP : P.Monic)
    {g : ℕ} (hg : P.natDegree ≤ g) (a : AdjoinRoot P) :
    V F (g - P.natDegree) ≃ {x : V F g // AdjoinRoot.mk P x.1 = a} := by
  let r := (residueEquiv hP).symm a
  have hr : r.1 ∈ V F g := by
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.mem_degreeLT.mp r.2).trans_le (by exact_mod_cast hg)
  have hra : AdjoinRoot.mk P r.1 = a := (residueEquiv hP).apply_symm_apply a
  let f (x : V F (g - P.natDegree)) : {x : V F g // AdjoinRoot.mk P x.1 = a} :=
    ⟨⟨r.1 + P * x.1, (V F g).add_mem hr ((mem_box_mul_iff hP.ne_zero).mpr x.2)⟩, by
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, hra]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he := congrArg (fun u : {x : V F g // AdjoinRoot.mk P x.1 = a} => u.1.1) h
    change r.1 + P * x.1 = r.1 + P * y.1 at he
    exact Subtype.ext (mul_left_cancel₀ hP.ne_zero (add_left_cancel he))
  · intro x
    have hd : P ∣ x.1.1 - r.1 := AdjoinRoot.mk_eq_mk.mp (x.2.trans hra.symm)
    obtain ⟨u, hu⟩ := hd
    have hbox : u ∈ V F (g - P.natDegree) :=
      (mem_box_mul_iff hP.ne_zero).mp (hu ▸ (V F g).sub_mem x.1.2 hr)
    refine ⟨⟨u, hbox⟩, Subtype.ext (Subtype.ext ?_)⟩
    change r.1 + P * u = x.1.1
    linear_combination -hu

theorem card_residue_fibre [Fintype F] {P : F[X]} (hP : P.Monic)
    {g : ℕ} (hg : P.natDegree ≤ g) (a : AdjoinRoot P) :
    Nat.card {x : V F g // AdjoinRoot.mk P x.1 = a} = Fintype.card F ^ (g - P.natDegree) := by
  rw [← Nat.card_congr (residueFibreEquiv hP hg a), Nat.card_eq_fintype_card, card_V]

/-- Complete residue projection as an additive hom for the finite
differencing/expectation bridge. -/
noncomputable def residueProjection (g : ℕ) (P : F[X]) : V F g →+ AdjoinRoot P where
  toFun x := AdjoinRoot.mk P x.1
  map_zero' := map_zero _
  map_add' x y := map_add (AdjoinRoot.mk P) x.1 y.1

theorem residueProjection_surjective {g : ℕ} {P : F[X]} (hP : P.Monic) (hg : P.natDegree ≤ g) :
    Function.Surjective (residueProjection g P) := by
  intro a
  let x := residueFibreEquiv hP hg a 0
  exact ⟨x.1, x.2⟩


/-- The complete local sum for a genuine nonzero-slope prime character. -/
theorem sum_residueChar_affine_power_eq_zero [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {P B M : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hB : ¬ P ∣ B) (hM : ¬ P ∣ M) (A z : F[X]) :
    ∑ t : V F P.natDegree, residueQuadraticChar P (A + B * (z + M * t.1) ^ p) = 0 := by
  classical
  simp only [residueQuadraticChar, dite_eq_left hPi]
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let _ : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hPi.ne_zero).finite
  let _ : Finite (AdjoinRoot P) := Finite.of_injective _
    (AdjoinRoot.powerBasis hPi.ne_zero).basis.equivFun.injective
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let _ : DecidableEq (AdjoinRoot P) := Classical.decEq _
  let _ : CharP (AdjoinRoot P) p := charP_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective p
  let e : V F P.natDegree ≃ AdjoinRoot P :=
    (residueEquiv hPm).trans <|
      (Equiv.mulLeft₀ (AdjoinRoot.mk P M) (AdjoinRoot.mk_eq_zero.not.mpr hM)).trans <|
      (Equiv.addLeft (AdjoinRoot.mk P z)).trans <|
      (Equiv.ofBijective (frobenius (AdjoinRoot P) p)
        ⟨frobenius_inj _ _, Finite.surjective_of_injective (frobenius_inj _ _)⟩).trans <|
      (Equiv.mulLeft₀ (AdjoinRoot.mk P B) (AdjoinRoot.mk_eq_zero.not.mpr hB)).trans <|
      Equiv.addLeft (AdjoinRoot.mk P A)
  have he (t : V F P.natDegree) : e t = AdjoinRoot.mk P (A + B * (z + M * t.1) ^ p) := by
    simp only [map_add, map_mul, map_pow]; rfl
  simp_rw [← he]
  rw [Equiv.sum_comp]
  exact quadraticChar_sum_zero (F := AdjoinRoot P) (by rw [ringChar.eq (AdjoinRoot P) p]; exact hp2)

/-- Periodicity for arbitrary polynomial arguments, restricted to a coefficient box
only when summing. -/
def PolyPeriodic {R : Type*} (M : F[X]) (f : F[X] → R) : Prop :=
  ∀ x t : F[X], f (x + M * t) = f x

theorem sum_periodic_times_residueChar_eq_zero [Fintype F] {p g : ℕ}
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {P B M : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hB : ¬ P ∣ B) (hM : ¬ P ∣ M) (hg : M.natDegree + P.natDegree ≤ g)
    (A : F[X]) (f : F[X] → ℤ) (hf : PolyPeriodic M f) :
    ∑ x : V F g, f x.1 * residueQuadraticChar P (A + B * x.1 ^ p) = 0 := by
  classical
  let G := V F g
  let H := V F P.natDegree
  let s (x : G) : ℤ := f x.1 * residueQuadraticChar P (A + B * x.1 ^ p)
  have hMn : M ≠ 0 := fun h => hM (h ▸ dvd_zero _)
  let u (t : H) : G := ⟨M * t.1, (mem_box_mul_iff hMn).mpr (by
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.mem_degreeLT.mp t.2).trans_le (by exact_mod_cast (show P.natDegree ≤ g - M.natDegree by omega)))⟩
  have hx (x : G) : ∑ t : H, s (x + u t) = 0 := by
    change ∑ t : H, f (x.1 + M * t.1) *
      residueQuadraticChar P (A + B * (x.1 + M * t.1) ^ p) = 0
    simp_rw [hf x.1]
    rw [← mul_sum, sum_residueChar_affine_power_eq_zero hp2 hPm hPi hB hM, mul_zero]
  have ht (t : H) : ∑ x : G, s (x + u t) = ∑ x : G, s x :=
    Equiv.sum_comp (Equiv.addRight (u t)) s
  have hsum : ∑ _t : H, ∑ x : G, s x = 0 := by
    calc
      _ = ∑ t : H, ∑ x : G, s (x + u t) := sum_congr rfl fun t _ => (ht t).symm
      _ = ∑ x : G, ∑ t : H, s (x + u t) := sum_comm
      _ = 0 := by simp_rw [hx, sum_const_zero]
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card H : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hsum).resolve_left hcard

/-- A residue character depends only on the corresponding residue class. -/
theorem residueChar_congr [Fintype F] {P U U' : F[X]} (h : P ∣ U - U') :
    residueQuadraticChar P U = residueQuadraticChar P U' := by
  classical
  by_cases hi : Irreducible P
  · simp only [residueQuadraticChar, dite_eq_left hi, AdjoinRoot.mk_eq_mk.mpr h]
  · simp only [residueQuadraticChar, dite_eq_right hi]

theorem odd_power_residueChar [Fintype F] (P U : F[X]) {k : ℕ} (hk : Odd k) :
    residueQuadraticChar P U ^ k = residueQuadraticChar P U := by
  classical
  have hk0 : k ≠ 0 := by obtain ⟨j, hj⟩ := hk; omega
  by_cases hi : Irreducible P
  · simp only [residueQuadraticChar, dite_eq_left hi]
    let _ : Fact (Irreducible P) := ⟨hi⟩
    let _ : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let _ : Finite (AdjoinRoot P) := Finite.of_injective _
      (AdjoinRoot.powerBasis hi.ne_zero).basis.equivFun.injective
    let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
    let _ : DecidableEq (AdjoinRoot P) := Classical.decEq _
    rcases quadraticChar_isQuadratic (AdjoinRoot P) (AdjoinRoot.mk P U) with h | h | h <;>
      simp only [h, zero_pow hk0, one_pow, hk.neg_one_pow]
  · simp only [residueQuadraticChar, dite_eq_right hi, zero_pow hk0]

theorem residueChar_affine_power_periodic [Fintype F] (A B M P : F[X]) (p : ℕ) (hM : P ∣ M) :
    PolyPeriodic M (fun x => residueQuadraticChar P (A + B * x ^ p)) := by
  intro x t
  apply residueChar_congr
  apply AdjoinRoot.mk_eq_mk.mp
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_eq_zero.mpr hM, zero_mul, add_zero]

theorem residueChar_mul_call [Fintype F] (P A B : F[X]) :
    residueQuadraticChar P (A * B) = residueQuadraticChar P A * residueQuadraticChar P B := by
  classical
  by_cases hi : Irreducible P
  · simp only [residueQuadraticChar, dite_eq_left hi, map_mul]
  · simp only [residueQuadraticChar, dite_eq_right hi, zero_mul]

theorem residueChar_pow_call [Fintype F] (P A : F[X]) {k : ℕ} (hk : k ≠ 0) :
    residueQuadraticChar P (A ^ k) = residueQuadraticChar P A ^ k := by
  classical
  by_cases hi : Irreducible P
  · simp only [residueQuadraticChar, dite_eq_left hi, map_pow]
  · simp only [residueQuadraticChar, dite_eq_right hi, zero_pow hk]

/-- Pull an affine local argument through the p-power map. The
multiplicative character becomes a translate of the ordinary quadratic
character at P, times the constant character of its slope. -/
theorem residueChar_affine_power_translate [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {P B : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hB : ¬ P ∣ B) (A : F[X]) :
    ∃ r : V F P.natDegree, ∀ z : F[X], residueQuadraticChar P (A + B * z ^ p) =
      residueQuadraticChar P B * residueQuadraticChar P (z - r.1) := by
  classical
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let _ : Finite (AdjoinRoot P) := Finite.of_equiv (V F P.natDegree) (residueEquiv hPm)
  let _ : CharP (AdjoinRoot P) p := charP_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective p
  let b := AdjoinRoot.mk P B
  have hb : b ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hB
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective (frobenius_inj (AdjoinRoot P) p)
    ((-(AdjoinRoot.mk P A)) / b)
  let r := (residueEquiv hPm).symm a
  have hr : AdjoinRoot.mk P r.1 = a := (residueEquiv hPm).apply_symm_apply a
  refine ⟨r, ?_⟩
  intro z
  have hcon : P ∣ (A + B * z ^ p) - (B * (z - r.1) ^ p) := by
    apply AdjoinRoot.mk_eq_mk.mp
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_sub, hr,
      ← frobenius_def p (AdjoinRoot.mk P z - a), map_sub, ha, frobenius_def]
    change AdjoinRoot.mk P A + b * (AdjoinRoot.mk P z) ^ p =
      b * ((AdjoinRoot.mk P z) ^ p - (-(AdjoinRoot.mk P A)) / b)
    field_simp [hb]
    ring
  have hp := Fact.out (p := p.Prime)
  rw [residueChar_congr hcon, residueChar_mul_call, residueChar_pow_call _ _ hp.ne_zero,
    odd_power_residueChar _ _ (hp.odd_of_ne_two hp2)]


open OddTwin.TwoCopyDerivativeExceptional (numFrobSlots lt_numFrobSlots_iff_mul_lt)
open OddTwin.ConditionalSmoothingBox (mem_monic_add_box)

/-- This is the exact paper shift: no larger denominator and no further
degree loss is introduced. -/
theorem sameD_step_mem {p m : ℕ} (hp : 0 < p) (D : F[X])
    (z : V F (numFrobSlots p (m - D.natDegree))) :
    D * z.1 ^ p ∈ V F m := by
  by_cases hD : D = 0
  · simpa only [hD, zero_mul] using (V F m).zero_mem
  by_cases hz : z.1 = 0
  · simpa only [hz, zero_pow hp.ne', mul_zero] using (V F m).zero_mem
  have hdeg : z.1.natDegree < numFrobSlots p (m - D.natDegree) :=
    (natDegree_lt_iff_degree_lt hz).mpr (Polynomial.mem_degreeLT.mp z.2)
  have hcap := (lt_numFrobSlots_iff_mul_lt hp).mp hdeg
  rw [Polynomial.mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hD (pow_ne_zero _ hz)),
    natDegree_mul hD (pow_ne_zero _ hz), natDegree_pow, Nat.mul_comm p (z.1.natDegree)]
  omega

theorem sameD_monic_factor_step {p m c : ℕ} (hp : 0 < p)
    (D G : F[X]) (s : F) (U : M F c) (hc : G.natDegree + m ≤ c)
    (z : V F (numFrobSlots p (m - D.natDegree))) :
    U.1 + C s * (D * G) * z.1 ^ p ∈ M F c := by
  have hx := sameD_step_mem hp D z
  have he : C s * (D * G) * z.1 ^ p = (C s * G) * (D * z.1 ^ p) := by ring
  rw [he]
  apply mem_monic_add_box le_rfl U
  by_cases hn : C s * G = 0
  · simpa only [hn, zero_mul] using (V F c).zero_mem
  apply (mem_box_mul_iff hn).mpr
  have hd : (C s * G).natDegree ≤ G.natDegree := by
    simpa only [natDegree_C, zero_add] using (natDegree_mul_le (p := C s) (q := G))
  rw [Polynomial.mem_degreeLT]
  exact (Polynomial.mem_degreeLT.mp hx).trans_le (by exact_mod_cast
    (show m ≤ c - (C s * G).natDegree by omega))


/-- Multiplication by a period polynomial maps its allowable short box
additively into the full coefficient box. -/
noncomputable def periodMul (g : ℕ) (M : F[X]) : V F (g - M.natDegree) →+ V F g where
  toFun x := ⟨M * x.1, by
    by_cases hM : M = 0
    · simpa only [hM, zero_mul] using (V F g).zero_mem
    · exact (mem_box_mul_iff hM).mpr x.2⟩
  map_zero' := Subtype.ext (mul_zero M)
  map_add' x y := Subtype.ext (mul_add M x.1 y.1)

abbrev PeriodTuple {ι : Type*} (g : ℕ) (M : ι → F[X]) :=
  ∀ j : ι, V F (g - (M j).natDegree)

noncomputable def cubeResidue {ι : Type*} {g : ℕ} (P : F[X]) (M : ι → F[X])
    (h : PeriodTuple g M) (S : Finset ι) : AdjoinRoot P :=
  ∑ j ∈ S, AdjoinRoot.mk P (M j * (h j).1)

theorem cubeResidue_update_away {ι : Type*} [DecidableEq ι] {g : ℕ} (P : F[X]) (M : ι → F[X])
    (h : PeriodTuple g M) {S : Finset ι} {j : ι} (hj : j ∉ S) (u : V F (g - (M j).natDegree)) :
    cubeResidue P M (Function.update h j u) S = cubeResidue P M h S := by
  unfold cubeResidue
  apply sum_congr rfl
  intro i hi
  have hne : i ≠ j := fun e => hj (by rwa [← e])
  rw [Function.update_of_ne hne]

theorem cubeResidue_update_at {ι : Type*} [DecidableEq ι] {g : ℕ} (P : F[X]) (M : ι → F[X])
    (h : PeriodTuple g M) {S : Finset ι} {j : ι} (hj : j ∈ S) (u : V F (g - (M j).natDegree)) :
    cubeResidue P M (Function.update h j u) S =
      cubeResidue P M h (S.erase j) + AdjoinRoot.mk P (M j * u.1) := by
  have hj' : j ∉ S.erase j := notMem_erase j S
  rw [← cubeResidue_update_away P M h hj' u]
  unfold cubeResidue
  rw [← sum_erase_add S (fun i => AdjoinRoot.mk P (M i * (Function.update h j u i).1)) hj]
  rw [Function.update_self]

/-- With all other shifts fixed, two different cube vertices collide
in exactly one residue of the distinguished short shift parameter. -/
theorem card_collision_one_coordinate [Fintype F] {ι : Type*} [DecidableEq ι] {g : ℕ}
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (M : ι → F[X])
    {S T : Finset ι} {j : ι} (hjS : j ∈ S) (hjT : j ∉ T)
    (hM : ¬ P ∣ M j) (hg : (M j).natDegree + P.natDegree ≤ g) (h : PeriodTuple g M) :
    Nat.card {u : V F (g - (M j).natDegree) //
      cubeResidue P M (Function.update h j u) S = cubeResidue P M (Function.update h j u) T} =
      Fintype.card F ^ (g - (M j).natDegree - P.natDegree) := by
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let a := AdjoinRoot.mk P (M j)
  have ha : a ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hM
  let r := (cubeResidue P M h T - cubeResidue P M h (S.erase j)) / a
  have he (u : V F (g - (M j).natDegree)) :
      cubeResidue P M (Function.update h j u) S = cubeResidue P M (Function.update h j u) T ↔
      AdjoinRoot.mk P u.1 = r := by
    rw [cubeResidue_update_at P M h hjS u, cubeResidue_update_away P M h hjT u, map_mul]
    dsimp only [r, a] at *
    rw [eq_div_iff ha]
    constructor
    · intro hu
      linear_combination hu
    · intro hu
      linear_combination hu
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact card_residue_fibre hPm (by omega) r

/-- Global count, from the exact one-coordinate count in every slice. -/
theorem card_collision_mul_prime_card [Fintype F] {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (M : ι → F[X])
    {S T : Finset ι} {j : ι} (hjS : j ∈ S) (hjT : j ∉ T)
    (hM : ¬ P ∣ M j) (hg : (M j).natDegree + P.natDegree ≤ g) :
    Nat.card {h : PeriodTuple g M // cubeResidue P M h S = cubeResidue P M h T} *
        Fintype.card F ^ P.natDegree =
      Nat.card (PeriodTuple g M) := by
  classical
  let H (i : ι) : Type _ := ↥(V F (g - (M i).natDegree))
  let I := ∀ i : {k : ι // k ≠ j}, H i.1
  let e : PeriodTuple g M ≃ I × H j := (Equiv.piSplitAt j H).trans (Equiv.prodComm _ _)
  let W (i : I) (u : H j) := cubeResidue P M (e.symm (i,u)) S = cubeResidue P M (e.symm (i,u)) T
  have heq (i : I) (u : H j) : e.symm (i, u) = Function.update (e.symm (i, 0)) j u := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hk]
  let e' := (e.subtypeEquivOfSubtype'
    (p := fun h : PeriodTuple g M => cubeResidue P M h S = cubeResidue P M h T)).trans
      (Equiv.subtypeProdEquivSigmaSubtype W)
  have hW (i : I) : Nat.card {u : H j // W i u} =
      Fintype.card F ^ (g - (M j).natDegree - P.natDegree) := by
    have he' (u : H j) : W i u ↔
        cubeResidue P M (Function.update (e.symm (i, 0)) j u) S =
          cubeResidue P M (Function.update (e.symm (i, 0)) j u) T := by
      unfold W
      rw [heq i u]
    rw [Nat.card_congr (Equiv.subtypeEquivRight he')]
    exact card_collision_one_coordinate hPm hPi M hjS hjT hM hg (e.symm (i, 0))
  rw [Nat.card_congr e', Nat.card_sigma, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := I), Nat.card_eq_fintype_card (α := H j), card_V]
  simp only [hW, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (show P.natDegree ≤ g - (M j).natDegree by omega)]

/-- Any distinct cube vertices have collision fraction exactly q to the
minus degree of the prime, provided every period fits the short box. -/
theorem card_distinct_cube_collision_mul_prime_card [Fintype F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (M : ι → F[X]) (hM : ∀ j, ¬ P ∣ M j)
    (hg : ∀ j, (M j).natDegree + P.natDegree ≤ g)
    {S T : Finset ι} (hST : S ≠ T) :
    Nat.card {h : PeriodTuple g M // cubeResidue P M h S = cubeResidue P M h T} *
        Fintype.card F ^ P.natDegree =
      Nat.card (PeriodTuple g M) := by
  classical
  by_cases hsub : S ⊆ T
  · have he : ¬ T ⊆ S := fun h => hST (Subset.antisymm hsub h)
    obtain ⟨j, hjT, hjS⟩ := not_subset.mp he
    simp_rw [eq_comm (a := cubeResidue P M _ S)]
    exact card_collision_mul_prime_card hPm hPi M hjT hjS (hM j) (hg j)
  · obtain ⟨j, hjS, hjT⟩ := not_subset.mp hsub
    exact card_collision_mul_prime_card hPm hPi M hjS hjT (hM j) (hg j)


noncomputable section

local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq F[X] := Classical.decEq _

noncomputable def pelletPrefactor [Fintype F] (B A K : F[X]) (c : ℕ) : ℤ :=
  (-1 : ℤ) ^ c *
    quadraticChar F ((-1 : F) ^ (c * (c - 1) / 2 + c * (B.natDegree + K.natDegree)) *
      K.leadingCoeff ^ c / B.resultant A)

open UniqueFactorizationMonoid in
/-- Exact same-D signed row cancellation on a finite short-conductor line.
The multiplier of each perturbation is its own denominator times a
nonzero scalar. Every prime of either Wronskian other than P must divide
M, and the additional weight can include any M-periodic sieve term. -/
theorem sum_sameD_pellet_short_eq_zero [Fintype F] {p g c₁ c₂ : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {P M B₁ B₂ C₁ C₂ K₁ K₂ : F[X]} (s₁ s₂ : F)
    (hPm : P.Monic) (hPi : Irreducible P) (hSlope : ¬ P ∣ C s₁ * B₁)
    (hM : ¬ P ∣ M) (hg : M.natDegree + P.natDegree ≤ g)
    (hB₁ : B₁.Monic) (hB₂ : B₂.Monic)
    (hRes₁ : B₁.resultant C₁ ≠ 0) (hRes₂ : B₂.resultant C₂ ≠ 0)
    (hK₁ : wronskian B₁ C₁ = K₁) (hK₂ : wronskian B₂ C₂ = K₂)
    (hK₁n : K₁ ≠ 0) (hK₂n : K₂ ≠ 0)
    (hC₁ : ∀ z : V F g, (C₁ + C s₁ * B₁ * z.1 ^ p).Monic)
    (hC₂ : ∀ z : V F g, (C₂ + C s₂ * B₂ * z.1 ^ p).Monic)
    (hPos₁ : ∀ z : V F g, 0 < (C₁ + C s₁ * B₁ * z.1 ^ p).degree)
    (hPos₂ : ∀ z : V F g, 0 < (C₂ + C s₂ * B₂ * z.1 ^ p).degree)
    (hDeg₁ : ∀ z : V F g, (C₁ + C s₁ * B₁ * z.1 ^ p).natDegree = c₁)
    (hDeg₂ : ∀ z : V F g, (C₂ + C s₂ * B₂ * z.1 ^ p).natDegree = c₂)
    (hOdd : Odd ((normalizedFactors K₁).count P))
    (hOther₁ : ∀ Q ∈ (normalizedFactors K₁).toFinset.erase P, Q ∣ M)
    (hOther₂ : ∀ Q ∈ (normalizedFactors K₂).toFinset, Q ∣ M)
    (f : F[X] → ℤ) (hf : PolyPeriodic M f) :
    ∑ z : V F g, f z.1 * (UniqueFactorizationMonoid.moebius (C₁ + C s₁ * B₁ * z.1 ^ p) *
      UniqueFactorizationMonoid.moebius (C₂ + C s₂ * B₂ * z.1 ^ p)) = 0 := by
  have hoddF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp2
  let S₁ := (normalizedFactors K₁).toFinset
  let S₂ := (normalizedFactors K₂).toFinset
  let L₁ (Q z : F[X]) := residueQuadraticChar Q (C₁ + C s₁ * B₁ * z ^ p) ^ (normalizedFactors K₁).count Q
  let L₂ (Q z : F[X]) := residueQuadraticChar Q (C₂ + C s₂ * B₂ * z ^ p) ^ (normalizedFactors K₂).count Q
  let A₁ := pelletPrefactor B₁ C₁ K₁ c₁
  let A₂ := pelletPrefactor B₂ C₂ K₂ c₂
  let G (z : F[X]) : ℤ :=
    f z * (A₁ * A₂) * (∏ Q ∈ S₁.erase P, L₁ Q z) * (∏ Q ∈ S₂, L₂ Q z)
  have hG : PolyPeriodic M G := by
    intro x t
    have hprod₁ :
        (∏ Q ∈ S₁.erase P, L₁ Q (x + M * t)) = (∏ Q ∈ S₁.erase P, L₁ Q x) := by
      apply prod_congr rfl
      intro Q hQ
      exact congrArg (fun a : ℤ => a ^ (normalizedFactors K₁).count Q)
        (residueChar_affine_power_periodic C₁ (C s₁ * B₁) M Q p (hOther₁ Q hQ) x t)
    have hprod₂ :
        (∏ Q ∈ S₂, L₂ Q (x + M * t)) = (∏ Q ∈ S₂, L₂ Q x) := by
      apply prod_congr rfl
      intro Q hQ
      exact congrArg (fun a : ℤ => a ^ (normalizedFactors K₂).count Q)
        (residueChar_affine_power_periodic C₂ (C s₂ * B₂) M Q p (hOther₂ Q hQ) x t)
    dsimp only [G]
    rw [hf, hprod₁, hprod₂]
  have hP : P ∈ S₁ := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by
    obtain ⟨j, hj⟩ := hOdd
    omega))
  calc
    _ = ∑ z : V F g, G z.1 * residueQuadraticChar P (C₁ + C s₁ * B₁ * z.1 ^ p) := by
      apply sum_congr rfl
      intro z _
      have e₁ := pellet_wronskian_identity hoddF B₁ C₁ z.1 s₁ hB₁ (hC₁ z)
        (hPos₁ z) hRes₁ (hK₁ ▸ hK₁n)
      have e₂ := pellet_wronskian_identity hoddF B₂ C₂ z.1 s₂ hB₂ (hC₂ z)
        (hPos₂ z) hRes₂ (hK₂ ▸ hK₂n)
      dsimp only at e₁ e₂
      rw [hDeg₁ z, hK₁] at e₁
      rw [hDeg₂ z, hK₂] at e₂
      change UniqueFactorizationMonoid.moebius _ = A₁ * ∏ Q ∈ S₁, L₁ Q z.1 at e₁
      change UniqueFactorizationMonoid.moebius _ = A₂ * ∏ Q ∈ S₂, L₂ Q z.1 at e₂
      rw [e₁, e₂, ← mul_prod_erase S₁ (fun Q => L₁ Q z.1) hP]
      have hL : L₁ P z.1 = residueQuadraticChar P (C₁ + C s₁ * B₁ * z.1 ^ p) :=
        odd_power_residueChar P _ hOdd
      rw [hL]
      simp only [G]
      ring
    _ = 0 := sum_periodic_times_residueChar_eq_zero hp2 hPm hPi hSlope hM hg C₁ G hG


/-- The common A-step gives exactly the paper's two monic cofactor
steps with B₁=D E₁ J₂ and B₂=D E₂ J₁. -/
theorem source_sameD_copy_equations (p : ℕ) (lam : F)
    (E₁ E₂ J₁ J₂ D A U₁ U₂ H z : F[X])
    (h₁ : J₁ * U₁ = C lam * E₁ * A + H) (h₂ : J₂ * U₂ = C lam * E₂ * A + H) :
    J₁ * (U₁ + C lam * (D * (E₁ * J₂)) * z ^ p) =
      C lam * E₁ * (A + J₁ * J₂ * D * z ^ p) + H ∧
    J₂ * (U₂ + C lam * (D * (E₂ * J₁)) * z ^ p) =
      C lam * E₂ * (A + J₁ * J₂ * D * z ^ p) + H := by
  constructor
  · linear_combination h₁
  · linear_combination h₂

open UniqueFactorizationMonoid in
/-- Apply exact completion at the actual paper box size and the doubled
source denominators. This gives a signed zero whenever the complementary
conductor fits; it does not assert that the conductor fits generically. -/
theorem sum_actual_sameD_pellet_short_eq_zero [Fintype F] {p m c₁ c₂ : ℕ}
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {P M D E₁ E₂ J₁ J₂ K₁ K₂ : F[X]} (U₁ : OddTwin.M F c₁) (U₂ : OddTwin.M F c₂) (s₁ s₂ : F)
    (hPm : P.Monic) (hPi : Irreducible P) (hSlope : ¬ P ∣ C s₁ * (D * (E₁ * J₂)))
    (hM : ¬ P ∣ M) (hg : M.natDegree + P.natDegree ≤ numFrobSlots p (m - D.natDegree))
    (hD : D.Monic) (hE₁ : E₁.Monic) (hE₂ : E₂.Monic) (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic)
    (hCap₁ : (E₁ * J₂).natDegree + m ≤ c₁) (hCap₂ : (E₂ * J₁).natDegree + m ≤ c₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hRes₁ : (D * (E₁ * J₂)).resultant U₁.1 ≠ 0)
    (hRes₂ : (D * (E₂ * J₁)).resultant U₂.1 ≠ 0)
    (hK₁ : wronskian (D * (E₁ * J₂)) U₁.1 = K₁)
    (hK₂ : wronskian (D * (E₂ * J₁)) U₂.1 = K₂)
    (hK₁n : K₁ ≠ 0) (hK₂n : K₂ ≠ 0)
    (hOdd : Odd ((normalizedFactors K₁).count P))
    (hOther₁ : ∀ Q ∈ (normalizedFactors K₁).toFinset.erase P, Q ∣ M)
    (hOther₂ : ∀ Q ∈ (normalizedFactors K₂).toFinset, Q ∣ M)
    (f : F[X] → ℤ) (hf : PolyPeriodic M f) :
    ∑ z : V F (numFrobSlots p (m - D.natDegree)),
      f z.1 * (UniqueFactorizationMonoid.moebius (U₁.1 + C s₁ * (D * (E₁ * J₂)) * z.1 ^ p) *
        UniqueFactorizationMonoid.moebius (U₂.1 + C s₂ * (D * (E₂ * J₁)) * z.1 ^ p)) = 0 := by
  have hp := (Fact.out (p := p.Prime)).pos
  have hStep₁ (z : V F (numFrobSlots p (m - D.natDegree))) :=
    sameD_monic_factor_step hp D (E₁ * J₂) s₁ U₁ hCap₁ z
  have hStep₂ (z : V F (numFrobSlots p (m - D.natDegree))) :=
    sameD_monic_factor_step hp D (E₂ * J₁) s₂ U₂ hCap₂ z
  refine sum_sameD_pellet_short_eq_zero hp2 s₁ s₂ hPm hPi hSlope hM hg
    (hD.mul (hE₁.mul hJ₂)) (hD.mul (hE₂.mul hJ₁)) hRes₁ hRes₂ hK₁ hK₂ hK₁n hK₂n
    (fun z => (hStep₁ z).1) (fun z => (hStep₂ z).1) ?_ ?_
    (fun z => (hStep₁ z).2) (fun z => (hStep₂ z).2) hOdd hOther₁ hOther₂ f hf
  · intro z
    rw [degree_eq_natDegree (hStep₁ z).1.ne_zero, (hStep₁ z).2]
    exact_mod_cast hc₁
  · intro z
    rw [degree_eq_natDegree (hStep₂ z).1.ne_zero, (hStep₂ z).2]
    exact_mod_cast hc₂

end

end
end OddTwin.SameDLocalCompletion
