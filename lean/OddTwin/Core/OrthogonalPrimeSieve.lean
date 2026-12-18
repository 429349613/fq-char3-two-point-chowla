module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import OddTwin.Core.ShortFrequencyTruncation
public import OddTwin.Core.AsymmetricRough

import Mathlib.Tactic

/-!
# Finite optimal upper sieve via orthogonal centered indicators

Only exact joint hits for unions of two retained sets are used. The
orthogonal basis diagonalizes the optimal upper-bound sieve without
a separately assumed Möbius inversion formula.
-/

open Finset
open scoped BigOperators NNRat

namespace OddTwin.OrthogonalPrimeSieve

@[expose] public section

variable {X ι : Type*}

theorem expect_prod_affine_of_joint [Fintype X] [DecidableEq ι]
    (S : Finset ι) (e : ι → X → ℝ) (p a b : ι → ℝ)
    (hHits : ∀ R ⊆ S, (𝔼 x : X, ∏ i ∈ R, e i x) = ∏ i ∈ R, p i) :
    (𝔼 x : X, ∏ i ∈ S, (a i * e i x + b i)) = ∏ i ∈ S, (a i * p i + b i) := by
  calc
    _ = 𝔼 x : X, ∑ R ∈ S.powerset,
        ((∏ i ∈ R, a i) * ∏ i ∈ R, e i x) * ∏ i ∈ S \ R, b i := by
      apply expect_congr rfl
      intro x _
      rw [Finset.prod_add]
      simp only [prod_mul_distrib]
    _ = ∑ R ∈ S.powerset, ((∏ i ∈ R, a i) * ∏ i ∈ R, p i) * ∏ i ∈ S \ R, b i := by
      rw [expect_sum_comm]
      apply sum_congr rfl
      intro R hR
      rw [← expect_mul, ← mul_expect, hHits R (mem_powerset.mp hR)]
    _ = _ := by
      rw [Finset.prod_add]
      simp only [prod_mul_distrib]

noncomputable def centered (p : ι → ℝ) (e : ι → X → ℝ) (R : Finset ι) (x : X) : ℝ :=
  ∏ i ∈ R, (e i x - p i)

noncomputable def variance (p : ι → ℝ) (R : Finset ι) : ℝ :=
  ∏ i ∈ R, p i * (1 - p i)

noncomputable def primeValue (p : ι → ℝ) (R : Finset ι) : ℝ :=
  ∏ i ∈ R, -p i

theorem expect_centered_mul [Fintype X] [DecidableEq ι]
    (R T : Finset ι) (e : ι → X → ℝ) (p : ι → ℝ)
    (hBit : ∀ i x, e i x = 0 ∨ e i x = 1)
    (hHits : ∀ S ⊆ R ∪ T, (𝔼 x : X, ∏ i ∈ S, e i x) = ∏ i ∈ S, p i) :
    (𝔼 x : X, centered p e R x * centered p e T x) = if R = T then variance p R else 0 := by
  classical
  let a (i : ι) := if i ∈ R ∩ T then 1 - 2 * p i else 1
  let b (i : ι) := if i ∈ R ∩ T then p i ^ 2 else -p i
  have ha (x : X) :
      centered p e R x * centered p e T x = ∏ i ∈ R ∪ T, (a i * e i x + b i) := by
    change (∏ i ∈ R, (e i x - p i)) * (∏ i ∈ T, (e i x - p i)) = _
    rw [← prod_union_inter]
    let c (i : ι) := e i x - p i
    change (∏ i ∈ R ∪ T, c i) * (∏ i ∈ R ∩ T, c i) = _
    have hI : (R ∪ T) ∩ (R ∩ T) = R ∩ T :=
      inter_eq_right.mpr fun i hi => mem_union_left _ (mem_inter.mp hi).1
    have hPeriod :
        (∏ i ∈ R ∪ T, if i ∈ R ∩ T then c i else 1) = ∏ i ∈ R ∩ T, c i := by
      change (∏ i ∈ R ∪ T, (R ∩ T).piecewise c (fun _ => 1) i) = _
      rw [prod_piecewise, hI, prod_const_one, mul_one]
    rw [← hPeriod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ R ∩ T
    · rcases hBit i x with hz | ho
      · simp only [a, b, c, ite_eq_left hi, hz]; ring
      · simp only [a, b, c, ite_eq_left hi, ho]; ring
    · simp only [a, b, c, ite_eq_right hi, one_mul, mul_one, sub_eq_add_neg]
  calc
    _ = 𝔼 x : X, ∏ i ∈ R ∪ T, (a i * e i x + b i) :=
      expect_congr rfl fun x _ => ha x
    _ = ∏ i ∈ R ∪ T, (a i * p i + b i) := expect_prod_affine_of_joint _ e p a b hHits
    _ = _ := by
      by_cases h : R = T
      · subst T
        rw [ite_eq_left rfl]
        simp only [union_idempotent, inter_self, variance, a, b]
        apply prod_congr rfl
        intro i hi
        simp only [ite_eq_left hi]
        ring
      · rw [ite_eq_right h]
        have hmiss : ∃ i ∈ R ∪ T, i ∉ R ∩ T := by
          by_contra hn
          push Not at hn
          apply h
          ext i
          exact ⟨fun hi => (mem_inter.mp (hn i (mem_union_left _ hi))).2,
            fun hi => (mem_inter.mp (hn i (mem_union_right _ hi))).1⟩
        obtain ⟨i, hi, hni⟩ := hmiss
        exact prod_eq_zero hi (by simp only [a, b, ite_eq_right hni, one_mul, add_neg_cancel])

/-- Optimal elementary L² test for a finite collection of orthogonal
functions which take prescribed constants on the distinguished event. -/
theorem expect_indicator_upper_of_orthogonal [Fintype X] [DecidableEq ι]
    (T : Finset ι) (u : ι → X → ℝ) (c v : ι → ℝ)
    (Q : X → Prop) [DecidablePred Q]
    (hV : ∀ i ∈ T, 0 < v i)
    (hC : ∀ i ∈ T, ∀ x, Q x → u i x = c i)
    (hOrth : ∀ i ∈ T, ∀ j ∈ T, (𝔼 x : X, u i x * u j x) = if i = j then v i else 0)
    (hPos : 0 < ∑ i ∈ T, c i ^ 2 / v i) :
    (𝔼 x : X, if Q x then (1 : ℝ) else 0) ≤ 1 / ∑ i ∈ T, c i ^ 2 / v i := by
  classical
  let a (i : ι) := c i / v i
  let G := ∑ i ∈ T, c i ^ 2 / v i
  let w (x : X) := ∑ i ∈ T, a i * u i x
  have hEq (x : X) (hx : Q x) : w x = G := by
    unfold w G
    apply sum_congr rfl
    intro i hi
    rw [hC i hi x hx]
    dsimp only [a]
    ring
  have hs : (𝔼 x : X, w x ^ 2) = G := by
    calc
      _ = 𝔼 x : X, ∑ i ∈ T, ∑ j ∈ T, (a i * a j) * (u i x * u j x) := by
        apply expect_congr rfl
        intro x _
        unfold w
        rw [pow_two, sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = ∑ i ∈ T, ∑ j ∈ T, (a i * a j) * (𝔼 x : X, u i x * u j x) := by
        simp_rw [expect_sum_comm, ← mul_expect]
      _ = _ := by
        unfold G
        apply sum_congr rfl
        intro i hi
        calc
          _ = ∑ j ∈ T, (a i * a j) * (if i = j then v i else 0) :=
            sum_congr rfl fun j hj => by rw [hOrth i hi j hj]
          _ = _ := by
            rw [sum_eq_single_of_mem i hi]
            · simp only [ite_true]
              dsimp only [a]
              field_simp [(hV i hi).ne']
            · intro j hj hji
              simp only [ite_eq_right (Ne.symm hji), mul_zero]
  have hBound (x : X) : (if Q x then (1 : ℝ) else 0) * G ^ 2 ≤ w x ^ 2 := by
    by_cases hx : Q x
    · simp only [ite_eq_left hx, one_mul, hEq x hx, le_refl]
    · simpa only [ite_eq_right hx, zero_mul] using sq_nonneg (w x)
  have h := expect_le_expect (s := (univ : Finset X)) fun x _ => hBound x
  rw [← expect_mul, hs] at h
  calc
    _ ≤ G / G ^ 2 := (le_div_iff₀ (pow_pos hPos 2)).mpr h
    _ = _ := by change G / G ^ 2 = 1 / G; field_simp [hPos.ne']

theorem centered_prime_expect_le [Fintype X] [DecidableEq ι]
    (T : Finset (Finset ι)) (e : ι → X → ℝ) (p : ι → ℝ)
    (Q : X → Prop) [DecidablePred Q] (hT : ∅ ∈ T)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (hBit : ∀ i x, e i x = 0 ∨ e i x = 1)
    (hOn : ∀ R ∈ T, ∀ i ∈ R, ∀ x, Q x → e i x = 0)
    (hHits : ∀ R ∈ T, ∀ S ∈ T, ∀ J ⊆ R ∪ S, (𝔼 x : X, ∏ i ∈ J, e i x) = ∏ i ∈ J, p i) :
    (𝔼 x : X, if Q x then (1 : ℝ) else 0) ≤
      1 / ∑ R ∈ T, ∏ i ∈ R, (p i / (1 - p i)) := by
  have hV (R : Finset ι) : 0 < variance p R :=
    prod_pos fun i _ => mul_pos (hp0 i) (sub_pos.mpr (hp1 i))
  have hCV (R : Finset ι) : primeValue p R ^ 2 / variance p R =
      ∏ i ∈ R, (p i / (1 - p i)) := by
    unfold primeValue variance
    rw [← prod_pow, ← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    field_simp [(hp0 i).ne', (sub_pos.mpr (hp1 i)).ne']
  have hG : 0 < ∑ R ∈ T, primeValue p R ^ 2 / variance p R := by
    apply sum_pos' (fun R _ => div_nonneg (sq_nonneg _) (hV R).le)
    exact ⟨∅, hT, by simp only [primeValue, variance, prod_empty, one_pow, div_one, zero_lt_one]⟩
  have hC (R : Finset ι) (hR : R ∈ T) (x : X) (hx : Q x) : centered p e R x = primeValue p R := by
    unfold centered primeValue
    apply prod_congr rfl
    intro i hi
    rw [hOn R hR i hi x hx, zero_sub]
  have h := expect_indicator_upper_of_orthogonal T (centered p e) (primeValue p) (variance p) Q
    (fun R _ => hV R) hC (fun R hR S hS => expect_centered_mul R S e p hBit (hHits R hR S hS)) hG
  simpa only [hCV] using h

section PolynomialSieve

variable {F : Type*} [Field F] [Fintype F]

open Polynomial
open OddTwin.AsymmetricRough (smallPrimes mem_smallPrimes)
open OddTwin.ShortFrequencyTruncation (residueLinear expect_affine_divisibility
  exists_removedPrimes_restricted_residue_surjective)

noncomputable def eligiblePrimes (j : ℕ) (S : Finset F[X]) : Finset (MonicPrime F) := by
  classical
  exact ((smallPrimes (F := F) j \ S).attach).image fun z =>
    let h := mem_smallPrimes.mp (mem_sdiff.mp z.2).1
    ⟨z.1, h.1, h.2.1⟩

theorem mem_eligiblePrimes {j : ℕ} {S : Finset F[X]} {P : MonicPrime F} :
    P ∈ eligiblePrimes j S ↔ P.1.natDegree ≤ j ∧ P.1 ∉ S := by
  classical
  constructor
  · intro h
    obtain ⟨z, _, e⟩ := mem_image.mp h
    have he := congrArg Subtype.val e
    change z.1 = P.1 at he
    rw [← he]
    exact ⟨(mem_smallPrimes.mp (mem_sdiff.mp z.2).1).2.2, (mem_sdiff.mp z.2).2⟩
  · rintro ⟨hP, hS⟩
    have hx : P.1 ∈ smallPrimes j \ S := mem_sdiff.mpr ⟨mem_smallPrimes.mpr ⟨P.2.1, P.2.2, hP⟩, hS⟩
    exact mem_image.mpr ⟨⟨P.1, hx⟩, mem_attach _ _, Subtype.ext rfl⟩

noncomputable def eligibleSubsets (j : ℕ) (S : Finset F[X]) : Finset (Finset (MonicPrime F)) := by
  classical
  exact (eligiblePrimes j S).powerset.filter fun R => (∑ P ∈ R, P.1.natDegree) ≤ j

theorem mem_eligibleSubsets {j : ℕ} {S : Finset F[X]} {R : Finset (MonicPrime F)} :
    R ∈ eligibleSubsets j S ↔ R ⊆ eligiblePrimes j S ∧ (∑ P ∈ R, P.1.natDegree) ≤ j := by
  classical
  simp only [eligibleSubsets, mem_filter, mem_powerset]

noncomputable def diagonalMass (j : ℕ) (S : Finset F[X]) : ℝ :=
  ∑ R ∈ eligibleSubsets j S, ∏ P ∈ R, 1 / ((Fintype.card F : ℝ) ^ P.1.natDegree - 1)

omit [Fintype F] in
theorem monicPrime_coprime_of_ne {P Q : MonicPrime F} (h : P ≠ Q) : IsCoprime P.1 Q.1 := by
  refine P.2.2.coprime_iff_not_dvd.mpr ?_
  intro hd
  exact h (Subtype.ext (eq_of_monic_of_associated P.2.1 Q.2.1
    ((P.2.2.dvd_irreducible_iff_associated Q.2.2).mp hd)))

omit [Fintype F] in
theorem primeSubset_prod_dvd_iff (T : Finset (MonicPrime F)) (A : F[X]) :
    (∏ P ∈ T, P.1) ∣ A ↔ ∀ P ∈ T, P.1 ∣ A := by
  classical
  have hc (P Q : MonicPrime F) (_ : P ∈ T) (_ : Q ∈ T) (h : P ≠ Q) :=
    monicPrime_coprime_of_ne h
  obtain ⟨r, hr⟩ := OddTwin.MinimalPrimeStrip.crt_finset T (fun P => P.1) (fun _ => 0)
    (fun P hP Q hQ h => hc P Q hP hQ h)
  have hzero : (∏ P ∈ T, P.1) ∣ r := by
    have h := (hr 0).mp (by simp)
    simpa only [zero_sub, dvd_neg] using h
  constructor
  · intro h
    have hx : (∏ P ∈ T, P.1) ∣ A - r := dvd_sub h hzero
    simpa only [sub_zero] using (hr A).mpr hx
  · intro h
    have hx := (hr A).mp (by simpa only [sub_zero] using h)
    simpa only [sub_add_cancel] using dvd_add hx hzero

open scoped Classical in
/-- Optimal finite upper sieve for the actual affine direction after the
short-frequency deletion, allowing any further finite set of excluded
monic primes. -/
theorem actual_affine_orthogonal_prime_upper {s b j : ℕ} (U : Submodule F (V F s)) [Fintype U]
    (S : Finset F[X]) (hSP : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hCRT : ∀ L : F[X], ∀ hL : L.Monic, L.natDegree ≤ b → (∀ P ∈ S, ¬ P ∣ L) →
      Function.Surjective ((residueLinear s hL).comp U.subtype))
    (A₀ : M F s) (hjs : j < s) (hjb : j + j ≤ b) :
    (𝔼 x : U, if Irreducible (A₀.1 + x.1.1) then (1 : ℝ) else 0) ≤ 1 / diagonalMass j S := by
  classical
  let T := eligibleSubsets j S
  let f (x : U) := A₀.1 + x.1.1
  let e (P : MonicPrime F) (x : U) : ℝ := if P.1 ∣ f x then 1 else 0
  let q := (Fintype.card F : ℝ)
  let p (P : MonicPrime F) : ℝ := 1 / q ^ P.1.natDegree
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hp0 (P : MonicPrime F) : 0 < p P := one_div_pos.mpr (pow_pos (by linarith) _)
  have hp1 (P : MonicPrime F) : p P < 1 := by
    apply (div_lt_iff₀ (pow_pos (show 0 < q by linarith) _)).mpr
    simpa only [one_mul] using one_lt_pow₀ hq P.2.2.natDegree_pos.ne'
  have hT : ∅ ∈ T := mem_eligibleSubsets.mpr ⟨empty_subset _, by simp⟩
  have hBit (P : MonicPrime F) (x : U) : e P x = 0 ∨ e P x = 1 := by
    by_cases h : P.1 ∣ f x <;> simp [e, h]
  have hOn (R : Finset (MonicPrime F)) (hR : R ∈ T) (P : MonicPrime F) (hP : P ∈ R)
      (x : U) (hx : Irreducible (f x)) : e P x = 0 := by
    have hdeg := (mem_eligiblePrimes.mp ((mem_eligibleSubsets.mp hR).1 hP)).1
    have hm : f x ∈ M F s := OddTwin.ConditionalSmoothingBox.mem_monic_add_box le_rfl A₀ x.1.2
    apply ite_eq_right
    intro hd
    have he := eq_of_monic_of_associated P.2.1 hm.1 ((P.2.2.dvd_irreducible_iff_associated hx).mp hd)
    rw [he, hm.2] at hdeg
    omega
  have hHits (R : Finset (MonicPrime F)) (hR : R ∈ T) (V : Finset (MonicPrime F)) (hV : V ∈ T)
      (J : Finset (MonicPrime F)) (hJ : J ⊆ R ∪ V) :
      (𝔼 x : U, ∏ P ∈ J, e P x) = ∏ P ∈ J, p P := by
    let L : F[X] := ∏ P ∈ J, P.1
    have hLm : L.Monic := monic_prod_of_monic _ _ fun P _ => P.2.1
    have hLdeg : L.natDegree = ∑ P ∈ J, P.1.natDegree :=
      natDegree_prod_of_monic _ _ fun P _ => P.2.1
    have hLshort : L.natDegree ≤ b := by
      rw [hLdeg]
      refine (sum_le_sum_of_subset hJ).trans ?_
      have hb₀ := sum_union_inter (s₁ := R) (s₂ := V) (f := fun P : MonicPrime F => P.1.natDegree)
      have hR' := (mem_eligibleSubsets.mp hR).2
      have hV' := (mem_eligibleSubsets.mp hV).2
      omega
    have hLS (Q : F[X]) (hQ : Q ∈ S) : ¬ Q ∣ L := by
      have hqP := hSP Q hQ
      apply hqP.2.coprime_iff_not_dvd.mp
      apply IsCoprime.prod_right
      intro P hP
      apply hqP.2.coprime_iff_not_dvd.mpr
      intro h
      have he := eq_of_monic_of_associated hqP.1 P.2.1 ((hqP.2.dvd_irreducible_iff_associated P.2.2).mp h)
      have hPs : P ∈ eligiblePrimes j S := (mem_union.mp (hJ hP)).elim
        (fun z => (mem_eligibleSubsets.mp hR).1 z) (fun z => (mem_eligibleSubsets.mp hV).1 z)
      exact (mem_eligiblePrimes.mp hPs).2 (he ▸ hQ)
    have hI (x : U) : (∏ P ∈ J, e P x) = if L ∣ f x then (1 : ℝ) else 0 := by
      by_cases hx : L ∣ f x
      · rw [ite_eq_left hx]
        have h := (primeSubset_prod_dvd_iff J (f x)).mp hx
        rw [prod_eq_one]
        intro P hP
        exact ite_eq_left (h P hP)
      · rw [ite_eq_right hx]
        have h : ¬ ∀ P ∈ J, P.1 ∣ f x := fun hz => hx ((primeSubset_prod_dvd_iff J (f x)).mpr hz)
        push Not at h
        obtain ⟨P, hP, hPdiv⟩ := h
        exact prod_eq_zero hP (ite_eq_right hPdiv)
    calc
      _ = 𝔼 x : U, if L ∣ f x then (1 : ℝ) else 0 := expect_congr rfl fun x _ => hI x
      _ = 1 / q ^ L.natDegree := expect_affine_divisibility U hLm (hCRT L hLm hLshort hLS) A₀.1
      _ = _ := by
        simp only [p, prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum, hLdeg]
  have h := centered_prime_expect_le T e p (fun x => Irreducible (f x)) hT hp0 hp1 hBit hOn hHits
  have he (P : MonicPrime F) :
      p P / (1 - p P) = 1 / (q ^ P.1.natDegree - 1) := by
    have hqn := (pow_pos (show 0 < q by linarith) P.1.natDegree).ne'
    have hqd := (sub_pos.mpr (one_lt_pow₀ hq P.2.2.natDegree_pos.ne')).ne'
    dsimp [p]
    field_simp [hqn, hqd]
  simpa only [diagonalMass, he, T, q, f] using h

open scoped Classical in
/-- Any further finite set of monic primes can be excluded after the
annihilator deletion. CRT surjectivity is preserved on the smaller
eligible family. -/
theorem exists_deletedPrimes_optimal_upper {s b j k : ℕ}
    (U : Submodule F (V F s)) [Fintype U] (hW : Module.finrank F U.dualAnnihilator ≤ k)
    (hcap : (k + 1) * b ≤ s)
    (E : Finset F[X]) (hE : ∀ P ∈ E, P.Monic ∧ Irreducible P)
    (A₀ : M F s) (hjs : j < s) (hjb : j + j ≤ b) :
    ∃ S : Finset F[X], S.card ≤ k ∧ (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧
      (𝔼 x : U, if Irreducible (A₀.1 + x.1.1) then (1 : ℝ) else 0) ≤ 1 / diagonalMass j (S ∪ E) := by
  classical
  obtain ⟨S, hS, hSP, hCRT⟩ := exists_removedPrimes_restricted_residue_surjective U hW hcap
  have hh (P : F[X]) (hP : P ∈ S ∪ E) : P.Monic ∧ Irreducible P :=
    (mem_union.mp hP).elim (hSP P) (hE P)
  exact ⟨S, hS, hSP, actual_affine_orthogonal_prime_upper U (S ∪ E) hh
    (fun L hL hLb hA => hCRT L hL hLb fun P hP => hA P (mem_union_left _ hP)) A₀ hjs hjb⟩

noncomputable def reciprocalPrimeWeight (P : MonicPrime F) : ℝ :=
  1 / (Fintype.card F : ℝ) ^ P.1.natDegree

noncomputable def reciprocalSubsetMass (j : ℕ) (S : Finset F[X]) : ℝ :=
  ∑ R ∈ eligibleSubsets j S, ∏ P ∈ R, reciprocalPrimeWeight P

noncomputable def removedEligible (j : ℕ) (S : Finset F[X]) : Finset (MonicPrime F) :=
  open scoped Classical in (eligiblePrimes j ∅).filter fun P => P.1 ∈ S

noncomputable def removalPenalty (j : ℕ) (S : Finset F[X]) : ℝ :=
  ∏ P ∈ removedEligible j S, (1 + reciprocalPrimeWeight P)

theorem reciprocalPrimeWeight_pos (P : MonicPrime F) : 0 < reciprocalPrimeWeight P :=
  one_div_pos.mpr (pow_pos (by exact_mod_cast (Fintype.card_pos (α := F))) _)

theorem reciprocalSubsetMass_le_diagonalMass (j : ℕ) (S : Finset F[X]) :
    reciprocalSubsetMass j S ≤ diagonalMass j S := by
  unfold reciprocalSubsetMass diagonalMass
  apply sum_le_sum
  intro R _
  apply Finset.prod_le_prod₀ (fun P _ => (reciprocalPrimeWeight_pos P).le)
  intro P _
  unfold reciprocalPrimeWeight
  apply one_div_le_one_div_of_le
  · have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
    exact sub_pos.mpr (one_lt_pow₀ hq P.2.2.natDegree_pos.ne')
  · linarith

set_option maxHeartbeats 600000 in
/-- Explicit multiplicative removal loss. Squarefree configurations are
split into their retained and removed parts, with no independence
assumed. The exact total unrestricted low-degree squarefree weight
appears in the numerator. -/
theorem reciprocalSubsetMass_le_diagonalMass_mul_removalPenalty (j : ℕ) (S : Finset F[X]) :
    reciprocalSubsetMass j (∅ : Finset F[X]) ≤ diagonalMass j S * removalPenalty j S := by
  classical
  let E := removedEligible j S
  let T := eligibleSubsets j S
  let T₀ := eligibleSubsets j (∅ : Finset F[X])
  let w (R : Finset (MonicPrime F)) := ∏ P ∈ R, reciprocalPrimeWeight P
  let f (R : Finset (MonicPrime F)) := (R \ E, R ∩ E)
  let C := T ×ˢ E.powerset
  have hf (R : Finset (MonicPrime F)) (hR : R ∈ T₀) : f R ∈ C := by
    obtain ⟨hRe, hRd⟩ := mem_eligibleSubsets.mp hR
    apply mem_product.mpr
    refine ⟨mem_eligibleSubsets.mpr ⟨?_, (sum_le_sum_of_subset (sdiff_subset : R \ E ⊆ R)).trans hRd⟩,
      mem_powerset.mpr inter_subset_right⟩
    intro P hP
    obtain ⟨hPR, hPE⟩ := mem_sdiff.mp hP
    have hPe := hRe hPR
    refine mem_eligiblePrimes.mpr ⟨(mem_eligiblePrimes.mp hPe).1, ?_⟩
    intro hPS
    exact hPE (mem_filter.mpr ⟨hPe, hPS⟩)
  have hInj : Set.InjOn f (T₀ : Set (Finset (MonicPrime F))) := by
    intro R _ V _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simpa only [f, sdiff_union_inter] using congrArg₂ (· ∪ ·) h₁ h₂
  have hIC : T₀.image f ⊆ C := by
    intro z hz
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hz
    exact hf R hR
  have hSplit (R : Finset (MonicPrime F)) :
      w R = w (f R).1 * w (f R).2 := by
    dsimp only [f, w]
    rw [mul_comm, prod_inter_mul_prod_sdiff]
  have hSum : reciprocalSubsetMass j (∅ : Finset F[X]) ≤
      reciprocalSubsetMass j S * removalPenalty j S := by
    calc
      _ = ∑ R ∈ T₀, w (f R).1 * w (f R).2 := sum_congr rfl fun R _ => hSplit R
      _ = ∑ z ∈ T₀.image f, w z.1 * w z.2 :=
        (Finset.sum_image (f := fun z : Finset (MonicPrime F) × Finset (MonicPrime F) => w z.1 * w z.2)
          (s := T₀) (g := f) hInj).symm
      _ ≤ ∑ z ∈ C, w z.1 * w z.2 :=
        sum_le_sum_of_subset_of_nonneg hIC (fun z _ _ =>
          mul_nonneg (prod_nonneg fun _ _ => (reciprocalPrimeWeight_pos _).le)
            (prod_nonneg fun _ _ => (reciprocalPrimeWeight_pos _).le))
      _ = _ := by
        rw [show C = T ×ˢ E.powerset from rfl, sum_product]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        change (∑ R ∈ T, w R) * ∑ R ∈ E.powerset, w R =
          (∑ R ∈ T, w R) * removalPenalty j S
        rw [removalPenalty, Finset.prod_one_add]
  refine hSum.trans (mul_le_mul_of_nonneg_right (reciprocalSubsetMass_le_diagonalMass j S) ?_)
  exact prod_nonneg fun P _ => by linarith [reciprocalPrimeWeight_pos P]

theorem diagonalMass_ge_reciprocalSubsetMass_div_removalPenalty (j : ℕ) (S : Finset F[X]) :
    reciprocalSubsetMass j (∅ : Finset F[X]) / removalPenalty j S ≤ diagonalMass j S := by
  apply (div_le_iff₀ ?_).mpr (reciprocalSubsetMass_le_diagonalMass_mul_removalPenalty j S)
  exact prod_pos fun P _ => by linarith [reciprocalPrimeWeight_pos P]


end PolynomialSieve

end
end OddTwin.OrthogonalPrimeSieve
