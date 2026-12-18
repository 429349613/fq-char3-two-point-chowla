module

public import OddTwin.Core.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Finite short congruence counts and strip summation

For pairwise coprime marked and sieve moduli of total degree at most `n`,
each simultaneous residue pattern has an exact cardinality in the monic box.
The last section bounds a whole near-diagonal band, rather than a fixed pair
of degrees. These results do not assert off-diagonal signed cancellation.
-/

open Polynomial Finset
open scoped BigOperators Classical

namespace OddTwin.MinimalPrimeStrip

@[expose] public section

section Polynomial

variable {F : Type*} [Field F]

theorem modByMonic_eq_iff_dvd_sub {D x a : F[X]} (hD : D.Monic) :
    x %ₘ D = a %ₘ D ↔ D ∣ x - a := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hD, sub_modByMonic, sub_eq_zero]

/-- A residue class has exactly the parametrization by its monic quotient,
at every degree at least that of the modulus. -/
noncomputable def monicCongrEquiv (n : ℕ) (D a : F[X]) (hD : D.Monic)
    (hn : D.natDegree ≤ n) : M F (n - D.natDegree) ≃ {X : M F n // D ∣ X.1 - a} := by
  let r := a %ₘ D
  have hr : r.degree < (n : WithBot ℕ) := by
    refine (degree_modByMonic_lt a hD).trans_le ?_
    rw [degree_eq_natDegree hD.ne_zero]
    exact_mod_cast hn
  have hdvd : D ∣ r - a := dvd_modByMonic_sub a D
  let f (k : M F (n - D.natDegree)) : {X : M F n // D ∣ X.1 - a} := by
    have hm : (D * k.1).Monic := hD.mul k.2.1
    have hk : (D * k.1).natDegree = n := by
      rw [hD.natDegree_mul k.2.1, k.2.2]
      omega
    have hn' : r.degree < (D * k.1).degree := by
      rwa [degree_eq_natDegree hm.ne_zero, hk]
    refine ⟨⟨D * k.1 + r, hm.add_of_left hn', ?_⟩, ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt hn', hk]
    · change D ∣ D * k.1 + r - a
      convert dvd_add (dvd_mul_right D k.1) hdvd using 1; ring
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro k l e
    have h := congrArg (fun x : {X : M F n // D ∣ X.1 - a} => x.1.1) e
    change D * k.1 + r = D * l.1 + r at h
    exact Subtype.ext (mul_left_cancel₀ hD.ne_zero (add_right_cancel h))
  · rintro ⟨X, hX⟩
    have hr' : r.degree < X.1.degree := by
      rwa [degree_eq_natDegree X.2.1.ne_zero, X.2.2]
    have hxr : D ∣ X.1 - r := by
      convert dvd_sub hX hdvd using 1; ring
    obtain ⟨k, hk⟩ := hxr
    have hmul : (D * k).Monic := hk ▸ X.2.1.sub_of_left hr'
    have hkm : k.Monic := hD.of_mul_monic_left hmul
    have hkn : k.natDegree = n - D.natDegree := by
      have h := congrArg natDegree hk
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa using hr'),
        X.2.2, hD.natDegree_mul hkm] at h
      omega
    refine ⟨⟨k, hkm, hkn⟩, Subtype.ext (Subtype.ext ?_)⟩
    change D * k + r = X.1
    rw [← hk, sub_add_cancel]

theorem card_monic_congr [Fintype F] (n : ℕ) (D a : F[X]) (hD : D.Monic)
    (hn : D.natDegree ≤ n) :
    Nat.card {X : M F n // D ∣ X.1 - a} = (Fintype.card F) ^ (n - D.natDegree) := by
  rw [← Nat.card_congr (monicCongrEquiv n D a hD hn), Nat.card_eq_fintype_card, card_M]

/-- Elementary CRT in a form convenient for divisibility over one monic box. -/
theorem crt_two {A B : F[X]} (hAB : IsCoprime A B) (a b : F[X]) :
    ∃ r : F[X], ∀ X : F[X], (A ∣ X - a) ∧ (B ∣ X - b) ↔ A * B ∣ X - r := by
  obtain ⟨s, t, hst⟩ := hAB
  let r := a + s * A * (b - a)
  have hrA : A ∣ r - a := ⟨s * (b - a), by dsimp [r]; ring⟩
  have hrB : B ∣ r - b := ⟨- t * (b - a), by dsimp [r]; linear_combination (b - a) * hst⟩
  refine ⟨r, fun X => ⟨?_, ?_⟩⟩
  · rintro ⟨ha, hb⟩
    apply IsCoprime.mul_dvd ⟨s, t, hst⟩
    · convert dvd_sub ha hrA using 1; ring
    · convert dvd_sub hb hrB using 1; ring
  · intro hx
    refine ⟨?_, ?_⟩
    · convert dvd_add ((dvd_mul_right A B).trans hx) hrA using 1; ring
    · convert dvd_add ((dvd_mul_left B A).trans hx) hrB using 1; ring

theorem crt_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) (p a : ι → F[X])
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j)) :
    ∃ r : F[X], ∀ X : F[X], (∀ i ∈ S, p i ∣ X - a i) ↔ (∏ i ∈ S, p i) ∣ X - r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ => by simp⟩
  | @insert i S hi ih =>
      obtain ⟨r, hr⟩ := ih fun j hj k hk h => hS j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) h
      have hc : IsCoprime (p i) (∏ j ∈ S, p j) := by
        exact IsCoprime.prod_right fun j hj =>
          hS i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun h => hi (h.symm ▸ hj))
      obtain ⟨w, hw⟩ := crt_two hc (a i) r
      refine ⟨w, fun X => ?_⟩
      rw [forall_mem_insert, hr, prod_insert hi, hw]

/-- A fixed residue at the marked modulus and a complete sieve residue pattern
can be solved together without loss of a residue class. -/
theorem crt_anchored {ι : Type*} [DecidableEq ι] (S : Finset ι) (p a : ι → F[X])
    (D r : F[X]) (hD : ∀ i ∈ S, IsCoprime D (p i))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j)) :
    ∃ w : F[X], ∀ X : F[X], (D ∣ X - r) ∧ (∀ i ∈ S, p i ∣ X - a i) ↔
      D * (∏ i ∈ S, p i) ∣ X - w := by
  obtain ⟨rS, hrS⟩ := crt_finset S p a hS
  obtain ⟨w, hw⟩ := crt_two (IsCoprime.prod_right hD) r rS
  exact ⟨w, fun X => by rw [hrS, hw]⟩

theorem card_anchored_pattern [Fintype F] {ι : Type*} [DecidableEq ι]
    (n : ℕ) (S : Finset ι) (p a : ι → F[X]) (D r : F[X])
    (hDm : D.Monic) (hpm : ∀ i ∈ S, (p i).Monic)
    (hD : ∀ i ∈ S, IsCoprime D (p i))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hn : (D * ∏ i ∈ S, p i).natDegree ≤ n) :
    Nat.card {X : M F n // D ∣ X.1 - r ∧ ∀ i ∈ S, p i ∣ X.1 - a i} =
      (Fintype.card F) ^ (n - (D * ∏ i ∈ S, p i).natDegree) := by
  obtain ⟨w, hw⟩ := crt_anchored S p a D r hD hS
  have hm : (D * ∏ i ∈ S, p i).Monic := hDm.mul (monic_prod_of_monic S p hpm)
  have he := Equiv.subtypeEquivRight (fun X : M F n => hw X.1)
  rw [Nat.card_congr he, card_monic_congr n _ _ hm hn]

/-- Each allowed canonical pattern is a distinct fibre of the CRT map. -/
theorem card_anchored_choices [Fintype F] {ι : Type*} [DecidableEq ι]
    (n : ℕ) (S : Finset ι) (p : ι → F[X]) (R : ι → Finset F[X]) (D r : F[X])
    (hDm : D.Monic) (hpm : ∀ i ∈ S, (p i).Monic)
    (hD : ∀ i ∈ S, IsCoprime D (p i))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hR : ∀ i ∈ S, ∀ a ∈ R i, a %ₘ p i = a)
    (hn : (D * ∏ i ∈ S, p i).natDegree ≤ n) :
    Nat.card {X : M F n // D ∣ X.1 - r ∧ ∀ i ∈ S, X.1 %ₘ p i ∈ R i} =
      (∏ i ∈ S, (R i).card) * (Fintype.card F) ^ (n - (D * ∏ i ∈ S, p i).natDegree) := by
  classical
  let C := ∀ i : ↥S, ↥(R i.1)
  let B (a : C) := {X : M F n // D ∣ X.1 - r ∧ ∀ i : ↥S, p i.1 ∣ X.1 - (a i).1}
  have he :
      {X : M F n // D ∣ X.1 - r ∧ ∀ i ∈ S, X.1 %ₘ p i ∈ R i} ≃ Σ a : C, B a := by
    refine
      { toFun := fun X => ⟨fun i => ⟨X.1.1 %ₘ p i.1, X.2.2 i.1 i.2⟩,
          X.1, X.2.1, fun i => by simpa only [neg_sub] using dvd_neg.mpr (dvd_modByMonic_sub X.1.1 (p i.1))⟩
        invFun := fun ⟨a, X⟩ => ⟨X.1, X.2.1, fun i hi => ?_⟩
        left_inv := fun X => Subtype.ext rfl
        right_inv := ?_ }
    · rw [modByMonic_eq_of_dvd_sub (hpm i hi) (X.2.2 ⟨i, hi⟩), hR i hi _ (a ⟨i, hi⟩).2]
      exact (a ⟨i, hi⟩).2
    · intro z
      rcases z with ⟨a, X⟩
      have ha : (fun i : ↥S => (⟨X.1.1 %ₘ p i.1, by
          rw [modByMonic_eq_of_dvd_sub (hpm i.1 i.2) (X.2.2 i), hR i.1 i.2 _ (a i).2]
          exact (a i).2⟩ : ↥(R i.1))) = a := by
        funext i
        apply Subtype.ext
        exact (modByMonic_eq_of_dvd_sub (hpm i.1 i.2) (X.2.2 i)).trans (hR i.1 i.2 _ (a i).2)
      exact Sigma.subtype_ext ha rfl
  have hC : Fintype.card C = ∏ i ∈ S, (R i).card := by
    change Fintype.card (∀ i : ↥S, ↥(R i.1)) = _
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe, ← attach_eq_univ]
    exact Finset.prod_attach S (fun i => (R i).card)
  have hB (a : C) :
      Nat.card (B a) = (Fintype.card F) ^ (n - (D * ∏ i ∈ S, p i).natDegree) := by
    let aa (i : ι) : F[X] := if hi : i ∈ S then (a ⟨i, hi⟩).1 else 0
    have e : B a ≃ {X : M F n // D ∣ X.1 - r ∧ ∀ i ∈ S, p i ∣ X.1 - aa i} := by
      refine Equiv.subtypeEquivRight fun X => and_congr_right (fun _ => ⟨?_, ?_⟩)
      · intro ha i hi
        simpa [aa, hi] using ha ⟨i, hi⟩
      · intro ha i
        simpa [aa, i.2] using ha i.1 i.2
    rw [Nat.card_congr e, card_anchored_pattern n _ _ _ _ _ hDm hpm hD hS hn]
  let (a : C) : Fintype (B a) := Fintype.ofFinite _
  calc
    _ = ∑ a : C, Fintype.card (B a) := by
      rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = ∑ _a : C, (Fintype.card F) ^ (n - (D * ∏ i ∈ S, p i).natDegree) := by
      exact sum_congr rfl fun a _ => Nat.card_eq_fintype_card.symm.trans (hB a)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hC, Nat.cast_id]

/-- The nonzero affine slope gives one canonical right-event residue. -/
noncomputable def affineResidue (slope : Fˣ) (h : F[X]) : F[X] :=
  -(C ((slope⁻¹ : Fˣ) : F) * h)

theorem dvd_affine_iff_ordinary (slope : Fˣ) (h X p : F[X]) :
    p ∣ affine F slope h X ↔ p ∣ X - affineResidue slope h := by
  have heq : affine F slope h X = C (slope : F) * (X - affineResidue slope h) := by
    simp only [affine, affineResidue, sub_neg_eq_add, mul_add, ← mul_assoc, ← map_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  rw [heq, (Polynomial.isUnit_C.mpr slope.isUnit).dvd_mul_left]

theorem crt_marked_affine (slope : Fˣ) (h E J : F[X]) (hEJ : IsCoprime E J) :
    ∃ r : F[X], ∀ X : F[X], (E ∣ X) ∧ (J ∣ affine F slope h X) ↔ E * J ∣ X - r := by
  simpa only [sub_zero, ← dvd_affine_iff_ordinary] using
    crt_two hEJ 0 (affineResidue slope h)

/-- The collection of bad canonical residues has one or two elements. -/
noncomputable def badResidues (slope : Fˣ) (h p : F[X]) : Finset F[X] := by
  classical
  exact {0, affineResidue slope h %ₘ p}

theorem affineResidue_dvd_iff (slope : Fˣ) (h p : F[X]) :
    p ∣ affineResidue slope h ↔ p ∣ h := by
  rw [affineResidue, dvd_neg, (Polynomial.isUnit_C.mpr (slope⁻¹).isUnit).dvd_mul_left]

theorem badResidues_card (slope : Fˣ) (h p : F[X]) (hp : p.Monic) :
    (badResidues slope h p).card = if p ∣ h then 1 else 2 := by
  classical
  have ho : affineResidue slope h %ₘ p = 0 ↔ p ∣ h :=
    (modByMonic_eq_zero_iff_dvd hp).trans (affineResidue_dvd_iff slope h p)
  by_cases hph : p ∣ h
  · simp [badResidues, hph, ho.mpr hph]
  · have hne : (0 : F[X]) ≠ affineResidue slope h %ₘ p := Ne.symm (fun hz => hph (ho.mp hz))
    simp [badResidues, hph, hne]

theorem badResidues_canonical (slope : Fˣ) (h p : F[X]) (hp : p.Monic) (a : F[X])
    (ha : a ∈ badResidues slope h p) : a %ₘ p = a := by
  classical
  rcases (show a = 0 ∨ a = affineResidue slope h %ₘ p by simpa [badResidues] using ha) with h0 | h1
  · simp [h0]
  · rw [h1, modByMonic_eq_self_iff hp]
    exact degree_modByMonic_lt _ hp

theorem mem_badResidues_iff (slope : Fˣ) (h X p : F[X]) (hp : p.Monic) :
    X %ₘ p ∈ badResidues slope h p ↔ p ∣ X ∨ p ∣ affine F slope h X := by
  classical
  rw [dvd_affine_iff_ordinary]
  simp only [badResidues, mem_insert, mem_singleton, modByMonic_eq_iff_dvd_sub hp,
    modByMonic_eq_zero_iff_dvd hp]

/-- An intersection of actual affine bad-prime events is counted exactly
once the marked progression and its small-prime pattern fit in the monic box. -/
theorem card_marked_bad_intersection [Fintype F] {ι : Type*} [DecidableEq ι]
    (n : ℕ) (S : Finset ι) (p : ι → F[X]) (slope : Fˣ) (h E J : F[X])
    (hEm : E.Monic) (hJm : J.Monic) (hEJ : IsCoprime E J)
    (hpm : ∀ i ∈ S, (p i).Monic)
    (hD : ∀ i ∈ S, IsCoprime (E * J) (p i))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hn : (E * J * ∏ i ∈ S, p i).natDegree ≤ n) :
    Nat.card {X : M F n // (E ∣ X.1) ∧ (J ∣ affine F slope h X.1) ∧
      ∀ i ∈ S, p i ∣ X.1 ∨ p i ∣ affine F slope h X.1} =
      (∏ i ∈ S, if p i ∣ h then 1 else 2) *
        (Fintype.card F) ^ (n - (E * J * ∏ i ∈ S, p i).natDegree) := by
  classical
  obtain ⟨r, hr⟩ := crt_marked_affine slope h E J hEJ
  have he :
      {X : M F n // (E ∣ X.1) ∧ (J ∣ affine F slope h X.1) ∧
          ∀ i ∈ S, p i ∣ X.1 ∨ p i ∣ affine F slope h X.1} ≃
        {X : M F n // E * J ∣ X.1 - r ∧ ∀ i ∈ S, X.1 %ₘ p i ∈ badResidues slope h (p i)} := by
    refine Equiv.subtypeEquivRight fun X => ?_
    rw [← and_assoc, hr]
    exact and_congr_right fun _ => ⟨fun hx i hi => (mem_badResidues_iff slope h _ _ (hpm i hi)).mpr (hx i hi),
      fun hx i hi => (mem_badResidues_iff slope h _ _ (hpm i hi)).mp (hx i hi)⟩
  rw [Nat.card_congr he, card_anchored_choices n S p _ _ _ (hEm.mul hJm) hpm hD hS
    (fun i hi a ha => badResidues_canonical slope h _ (hpm i hi) a ha) hn]
  congr 1
  exact prod_congr rfl (fun i hi => badResidues_card slope h _ (hpm i hi))

noncomputable def badProbability [Fintype F] (h p : F[X]) : ℝ :=
  ((if p ∣ h then 1 else 2 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ p.natDegree

/-- Exact finite independence of a small bad-prime pattern, conditional on the
two marked divisibility constraints. -/
theorem card_marked_bad_intersection_real [Fintype F] {ι : Type*} [DecidableEq ι]
    (n : ℕ) (S : Finset ι) (p : ι → F[X]) (slope : Fˣ) (h E J : F[X])
    (hEm : E.Monic) (hJm : J.Monic) (hEJ : IsCoprime E J)
    (hpm : ∀ i ∈ S, (p i).Monic)
    (hD : ∀ i ∈ S, IsCoprime (E * J) (p i))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j))
    (hn : (E * J * ∏ i ∈ S, p i).natDegree ≤ n) :
    (Nat.card {X : M F n // (E ∣ X.1) ∧ (J ∣ affine F slope h X.1) ∧
      ∀ i ∈ S, p i ∣ X.1 ∨ p i ∣ affine F slope h X.1} : ℝ) =
      (Fintype.card F : ℝ) ^ (n - (E * J).natDegree) * ∏ i ∈ S, badProbability h (p i) := by
  rw [card_marked_bad_intersection n S p slope h E J hEm hJm hEJ hpm hD hS hn,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  simp only [badProbability, prod_div_distrib, prod_pow_eq_pow_sum]
  have hp := monic_prod_of_monic S p hpm
  have hd : (E * J * ∏ i ∈ S, p i).natDegree =
      (E * J).natDegree + ∑ i ∈ S, (p i).natDegree := by
    rw [(hEm.mul hJm).natDegree_mul hp, natDegree_prod_of_monic S p hpm]
  have hexp : n - (E * J).natDegree =
      (n - (E * J * ∏ i ∈ S, p i).natDegree) + ∑ i ∈ S, (p i).natDegree := by
    rw [hd] at hn ⊢
    omega
  rw [hexp, pow_add]
  have hq : (Fintype.card F : ℝ) ≠ 0 := by positivity
  field_simp

/-- Evaluate a whole expanded finite sieve against the actual marked affine
source. The moduli may vary across the expansion; only the degree cap and
coprimality within each selected subset are used. -/
theorem sum_marked_expansion [Fintype F] {ι : Type*} [DecidableEq ι]
    (n : ℕ) (G : Finset (Finset ι)) (p : ι → F[X]) (w : Finset ι → ℝ)
    (slope : Fˣ) (h E J : F[X]) (hEm : E.Monic) (hJm : J.Monic)
    (hEJ : IsCoprime E J)
    (hpm : ∀ L ∈ G, ∀ i ∈ L, (p i).Monic)
    (hD : ∀ L ∈ G, ∀ i ∈ L, IsCoprime (E * J) (p i))
    (hS : ∀ L ∈ G, ∀ i ∈ L, ∀ j ∈ L, i ≠ j → IsCoprime (p i) (p j))
    (hn : ∀ L ∈ G, (E * J * ∏ i ∈ L, p i).natDegree ≤ n) :
    (∑ X : M F n, ∑ L ∈ G,
      if (E ∣ X.1) ∧ (J ∣ affine F slope h X.1) ∧
        (∀ i ∈ L, p i ∣ X.1 ∨ p i ∣ affine F slope h X.1) then w L else 0) =
      (Fintype.card F : ℝ)^ (n - (E * J).natDegree) *
        ∑ L ∈ G, w L * ∏ i ∈ L, badProbability h (p i) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun L hL => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  rw [card_marked_bad_intersection_real n L p slope h E J hEm hJm hEJ (hpm L hL)
    (hD L hL) (hS L hL) (hn L hL)]
  ring

/-- Squarefree product support enforces coprimality of the two fixed marks. -/
theorem marked_coprime_of_source {X Y E J : F[X]} (hXY : Squarefree (X * Y))
    (hE : E ∣ X) (hJ : J ∣ Y) : IsCoprime E J :=
  IsCoprime.mono hE hJ (isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hXY).1)

/-- On actual rough pairs, any small prime is coprime to both selected factors,
as needed for the short CRT calculation. -/
theorem small_coprime_marks {n y : ℕ} {X Y E J p : F[X]}
    (hX : X ∈ Rough F n y) (hY : Y ∈ Rough F n y)
    (hE : E ∣ X) (hJ : J ∣ Y) (hpm : p.Monic) (hpi : Irreducible p)
    (hd : p.natDegree ≤ y) : IsCoprime (E * J) p := by
  rw [isCoprime_comm, hpi.coprime_iff_not_dvd]
  intro h
  rcases hpi.prime.dvd_mul.mp h with hpE | hpJ
  · exact (not_lt_of_ge hd) (hX.2.2 p ⟨hpm, hpi⟩ (hpE.trans hE))
  · exact (not_lt_of_ge hd) (hY.2.2 p ⟨hpm, hpi⟩ (hpJ.trans hJ))


theorem rough_degree_zero_or_above {y n : ℕ} {X : F[X]} (h : X ∈ Rough F n y) :
    n = 0 ∨ y < n := by
  by_cases h0 : n = 0
  · exact Or.inl h0
  · have hU : ¬IsUnit X := fun hu => h0 (h.1.2.symm.trans (natDegree_eq_zero_of_isUnit hu))
    obtain ⟨p, hpm, hpi, hpX⟩ := X.exists_monic_irreducible_factor hU
    have hy := h.2.2 p ⟨hpm,hpi⟩ hpX
    exact Or.inr (hy.trans_le (h.1.2 ▸ natDegree_le_of_dvd hpX h.1.1.ne_zero))


/-- Elementary prime-polynomial counting upper bound, obtained by taking the
product of distinct degree-`a` irreducibles inside `T^(q^a)-T`. -/
theorem prime_family_card_mul_degree_le [Fintype F] (a : ℕ) (ha : 0 < a)
    (S : Finset F[X]) (hS : ∀ p ∈ S, p ∈ P F a) :
    S.card * a ≤ (Fintype.card F) ^ a := by
  classical
  let f : F[X] := X ^ (Fintype.card F) ^ a - X
  have hdvd : (∏ p ∈ S, p) ∣ f := by
    refine Finset.prod_dvd_of_coprime (fun p hp z hz hpz => ?_) (fun p hp => ?_)
    · have hp' := hS p hp
      have hz' := hS z hz
      refine hp'.2.coprime_iff_not_dvd.mpr fun h => hpz ?_
      exact (eq_of_monic_of_dvd_of_natDegree_le hp'.1.1 hz'.1.1 h
        (hz'.1.2.trans hp'.1.2.symm).le).symm
    · have hp' := hS p hp
      have ha' : p.natDegree ∣ a := by rw [hp'.1.2]
      have hd := (hp'.2.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := a)).mp ha'
      simpa [f, Nat.card_eq_fintype_card] using hd
  have hq : 1 < (Fintype.card F) ^ a := Nat.one_lt_pow ha.ne' Fintype.one_lt_card
  have hf : f.natDegree = (Fintype.card F) ^ a := natDegree_X_pow_sub_X hq
  have hn : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq
  have hdeg : (∏ p ∈ S, p).natDegree = S.card * a := by
    rw [natDegree_prod_of_monic S (fun p : F[X] => p) (fun p hp => (hS p hp).1.1)]
    have h : (∑ p ∈ S, p.natDegree) = ∑ _p ∈ S, a := sum_congr rfl (fun p hp => (hS p hp).1.2)
    rw [h, sum_const, nsmul_eq_mul, Nat.cast_id]
  exact hdeg.symm.le.trans ((natDegree_le_of_dvd hdvd hn).trans_eq hf)

theorem card_monic_primes_mul_degree_le [Fintype F] (a : ℕ) (ha : 0 < a) :
    Nat.card (P F a) * a ≤ (Fintype.card F) ^ a := by
  classical
  let u : Finset (M F a) := univ.filter (fun f => Irreducible f.1)
  let S : Finset F[X] := u.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS : ∀ p ∈ S, p ∈ P F a := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    exact ⟨q.2, (mem_filter.mp hq).2⟩
  have hC : S.card = Nat.card (P F a) := by
    have he : ({f : M F a // Irreducible f.1}) ≃ P F a :=
      { toFun := fun f => ⟨f.1.1, f.1.2, f.2⟩
        invFun := fun f => ⟨⟨f.1, f.2.1⟩, f.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_map _
  exact hC ▸ prime_family_card_mul_degree_le a ha S hS

end Polynomial

section DegreeBand

/-- Integral degrees above the cutoff in the full band around a marked degree. -/
def nearCut (y m W a : ℕ) : Finset ℕ := Icc (y + 1) m ∩ Icc (a - W) (a + W)

/-- A short near-diagonal strip lets the marked modulus plus all sieve
degrees fit in degree `n`. Both unmarked complements remain above `y` under
the corresponding strict short-mark hypothesis. -/
theorem short_strip_degree_support {a b mL mR y W cap n : ℕ}
    (ha : a ∈ Icc (y + 1) mL) (hb : b ∈ nearCut y mR W a)
    (hn : 2 * mL + W + cap ≤ n) (hcomp : mL + W + y < n) :
    a + b + cap ≤ n ∧ y < n - a ∧ y < n - b := by
  have h1 := (mem_Icc.mp ha).2
  have h2 := (mem_Icc.mp (mem_inter.mp hb).2).2
  omega

theorem zero_selected_excluded {a y W : ℕ} (ha : y < a) (hW : W ≤ y) :
    0 ∉ Icc (a - W) (a + W) := by
  intro h
  have h1 := (mem_Icc.mp h).1
  omega


theorem nearCut_card_le (y m W a : ℕ) : (nearCut y m W a).card ≤ 2 * W + 1 := by
  calc
    _ ≤ (Icc (a - W) (a + W)).card := card_le_card inter_subset_right
    _ ≤ _ := by rw [Nat.card_Icc]; omega

theorem nearCut_weighted_bound (y m W a : ℕ) (B : ℕ → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hB : ∀ b ∈ Icc (y + 1) m, B b ≤ K) :
    (∑ b ∈ nearCut y m W a, B b) ≤ (2 * (W : ℝ) + 1) * K := by
  calc
    _ ≤ ∑ _b ∈ nearCut y m W a, K := sum_le_sum fun b hb => hB b (mem_inter.mp hb).1
    _ = ((nearCut y m W a).card : ℝ) * K := by simp
    _ ≤ _ := by exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearCut_card_le y m W a) hK

theorem abs_summed_strip_bound (y mL mR W : ℕ) (T : ℕ → ℕ → ℝ)
    (A B : ℕ → ℝ) (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : ∀ a ∈ Icc (y + 1) mL, 0 ≤ A a) (hB : ∀ b ∈ Icc (y + 1) mR, B b ≤ K)
    (hT : ∀ a ∈ Icc (y + 1) mL, ∀ b ∈ nearCut y mR W a, |T a b| ≤ C * A a * B b) :
    |∑ a ∈ Icc (y + 1) mL, ∑ b ∈ nearCut y mR W a, T a b| ≤
      (C * (2 * (W : ℝ) + 1) * K) * ∑ a ∈ Icc (y + 1) mL, A a := by
  calc
    _ ≤ ∑ a ∈ Icc (y + 1) mL, ∑ b ∈ nearCut y mR W a, |T a b| := by
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a ∈ Icc (y + 1) mL, (C * A a) * ((2 * (W : ℝ) + 1) * K) := by
      refine sum_le_sum fun a ha => ?_
      calc
        _ ≤ ∑ b ∈ nearCut y mR W a, C * A a * B b := sum_le_sum (hT a ha)
        _ = (C * A a) * ∑ b ∈ nearCut y mR W a, B b := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (nearCut_weighted_bound y mR W a B K hK hB)
          (mul_nonneg hC (hA a ha))
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)

/-- Exact harmonic-mass form of the normalized strip bound. Any independent
relative-sieve constant may be inserted by multiplying the cell weights. -/
theorem normalized_harmonic_strip_bound (n y mL mR W : ℕ) (T : ℕ → ℕ → ℝ)
    (hy : 0 < y)
    (hT : ∀ a ∈ Icc (y + 1) mL, ∀ b ∈ nearCut y mR W a,
      |T a b| ≤ (n : ℝ)^2 / (y : ℝ)^2 * (a : ℝ)⁻¹ * (y : ℝ)⁻¹) :
    |∑ a ∈ Icc (y + 1) mL, ∑ b ∈ nearCut y mR W a, T a b| ≤
      ((n : ℝ)^2 / (y : ℝ)^3 * (2 * (W : ℝ) + 1)) *
        ∑ a ∈ Icc (y + 1) mL, (a : ℝ)⁻¹ := by
  have hm := abs_summed_strip_bound y mL mR W T (fun a => (a : ℝ)⁻¹)
    (fun _ => (y : ℝ)⁻¹) ((y : ℝ)⁻¹) ((n : ℝ)^2 / (y : ℝ)^2)
    (by positivity) (by positivity) (fun _ _ => by positivity) (fun _ _ => le_rfl) hT
  convert hm using 1
  have hne : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp

end DegreeBand

end
end OddTwin.MinimalPrimeStrip
