module

public import OddTwin.Core.MinimalPrimeStrip
public import OddTwin.Core.SameDLocalCompletion
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.Tactic

/-!
# Exact truncation of polynomial residue frequencies

The top coefficient of the remainder of xA modulo a monic L encodes
the proper rational residue frequency A/L. At conductor length within
the input box it detects every nonzero residue. Monic denominator
clearing preserves the frequency exactly.
-/

open Polynomial Finset
open scoped BigOperators NNRat
open OddTwin.MinimalPrimeStrip (modByMonic_eq_iff_dvd_sub)

namespace OddTwin.ShortFrequencyTruncation

@[expose] public section

variable {F : Type*} [Field F]

noncomputable def coefficientFrequency (s : ℕ) (L A : F[X]) :
    Module.Dual F (V F s) where
  toFun x := (x.1 * A %ₘ L).coeff (L.natDegree - 1)
  map_add' x y := by
    change ((x.1 + y.1) * A %ₘ L).coeff _ = _ + _
    simp only [add_mul, add_modByMonic, coeff_add]
  map_smul' c x := by
    change ((c • x.1) * A %ₘ L).coeff _ = c • _
    simp only [smul_mul_assoc, smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply]

@[simp] theorem coefficientFrequency_apply (s : ℕ) (L A : F[X]) (x : V F s) :
    coefficientFrequency s L A x = (x.1 * A %ₘ L).coeff (L.natDegree - 1) := rfl

/-- The numerator can be varied linearly as well as the input x. -/
noncomputable def numeratorFrequency (s : ℕ) (L : F[X]) : F[X] →ₗ[F] Module.Dual F (V F s) where
  toFun A := coefficientFrequency s L A
  map_add' a b := by
    ext x
    simp only [coefficientFrequency_apply, LinearMap.add_apply, mul_add, add_modByMonic, coeff_add]
  map_smul' c A := by
    ext x
    simp only [coefficientFrequency_apply, RingHom.id_apply, LinearMap.smul_apply,
      mul_smul_comm, smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply]

@[simp] theorem numeratorFrequency_apply (s : ℕ) (L A : F[X]) :
    numeratorFrequency s L A = coefficientFrequency s L A := rfl

theorem monic_remainder_mul_scale (x : F[X]) {L E : F[X]} (hL : L.Monic) (hE : E.Monic) :
    (x * E) %ₘ (L * E) = (x %ₘ L) * E := by
  have hdeg : ((x %ₘ L) * E).degree < (L * E).degree := by
    rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_of_lt_of_le (by simp [hE.ne_zero]) (degree_modByMonic_lt x hL) le_rfl
  refine (div_modByMonic_unique (x /ₘ L) ((x %ₘ L) * E) (hL.mul hE) ⟨?_, hdeg⟩).2
  linear_combination E * (modByMonic_add_div x L)

theorem coefficientFrequency_scale (s : ℕ) {L E : F[X]} (A : F[X])
    (hL : L.Monic) (hLpos : 0 < L.natDegree) (hE : E.Monic) :
    coefficientFrequency s (L * E) (A * E) = coefficientFrequency s L A := by
  ext x
  have hn : (L * E).natDegree - 1 = (L.natDegree - 1) + E.natDegree := by
    rw [natDegree_mul hL.ne_zero hE.ne_zero]
    omega
  have hdeg : ((x.1 * A) %ₘ L).natDegree ≤ L.natDegree - 1 := by
    by_cases he : ((x.1 * A) %ₘ L) = 0
    · simp [he]
    · have hd := degree_modByMonic_lt (x.1 * A) hL
      rw [degree_eq_natDegree hL.ne_zero, ← natDegree_lt_iff_degree_lt he] at hd
      omega
  rw [coefficientFrequency_apply, coefficientFrequency_apply, ← mul_assoc, monic_remainder_mul_scale _ hL hE,
    hn, coeff_mul_add_eq_of_natDegree_le hdeg le_rfl, coeff_natDegree, hE.leadingCoeff, mul_one]

theorem coefficientFrequency_eq_zero_of_dvd {s : ℕ} {L A : F[X]} (hL : L.Monic) (hLA : L ∣ A) :
    coefficientFrequency s L A = 0 := by
  ext x
  rw [coefficientFrequency_apply, (modByMonic_eq_zero_iff_dvd hL).mpr (dvd_mul_of_dvd_right hLA _),
    coeff_zero, LinearMap.zero_apply]

/-- A nonzero residue is detected by one explicit shortest monomial. -/
theorem coefficientFrequency_eq_zero_iff {s : ℕ} {L A : F[X]} (hL : L.Monic)
    (hcap : L.natDegree ≤ s) :
    coefficientFrequency s L A = 0 ↔ L ∣ A := by
  refine ⟨?_, coefficientFrequency_eq_zero_of_dvd hL⟩
  intro h
  by_contra hc
  let R := A %ₘ L
  have hR : R ≠ 0 := (modByMonic_eq_zero_iff_dvd hL).not.mpr hc
  have hd₀ : R.natDegree < L.natDegree := by
    have hd := degree_modByMonic_lt A hL
    rw [degree_eq_natDegree hL.ne_zero, ← natDegree_lt_iff_degree_lt hR] at hd
    exact hd
  let t := L.natDegree - 1 - R.natDegree
  have ht : t < s := by dsimp [t]; omega
  let x : V F s := ⟨X ^ t, by
    rw [Polynomial.mem_degreeLT, degree_X_pow]
    exact_mod_cast ht⟩
  have hxdeg : ((X : F[X]) ^ t * R).natDegree = L.natDegree - 1 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hR, natDegree_X_pow]
    dsimp [t]
    omega
  have hxlt : ((X : F[X]) ^ t * R).degree < L.degree := by
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hR), hxdeg,
      degree_eq_natDegree hL.ne_zero]
    exact_mod_cast (show L.natDegree - 1 < L.natDegree by omega)
  have hdvd : L ∣ (X : F[X]) ^ t * A - (X : F[X]) ^ t * R := by
    refine ⟨X ^ t * (A /ₘ L), ?_⟩
    change X ^ t * A - X ^ t * (A %ₘ L) = _
    linear_combination -(X : F[X]) ^ t * (modByMonic_add_div A L)
  have he : ((X : F[X]) ^ t * A) %ₘ L = (X : F[X]) ^ t * R :=
    ((modByMonic_eq_iff_dvd_sub hL).mpr hdvd).trans ((modByMonic_eq_self_iff hL).mpr hxlt)
  have hz := congrArg (fun f : Module.Dual F (V F s) => f x) h
  rw [coefficientFrequency_apply, LinearMap.zero_apply] at hz
  change (((X : F[X]) ^ t * A) %ₘ L).coeff (L.natDegree - 1) = 0 at hz
  rw [he, ← hxdeg, coeff_natDegree] at hz
  exact leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) hR) hz

/-- Over a box long enough for the product denominator, a frequency with
a P-pole cannot be a combination of frequencies without a P-pole. -/
theorem coefficientFrequency_not_sum_of_dvd_denominator
    {ι : Type*} [Fintype ι] {s : ℕ} {P L A : F[X]}
    (hPi : Irreducible P) (hPL : P ∣ L) (hPA : ¬ P ∣ A) (hLm : L.Monic)
    (hLp : 0 < L.natDegree) (E B : ι → F[X]) (c : ι → F)
    (hEm : ∀ i, (E i).Monic) (hEp : ∀ i, 0 < (E i).natDegree) (hPE : ∀ i, ¬ P ∣ E i)
    (hcap : L.natDegree + ∑ i, (E i).natDegree ≤ s) :
    coefficientFrequency s L A ≠ ∑ i, c i • coefficientFrequency s (E i) (B i) := by
  classical
  let T := ∏ i, E i
  let Tᵢ (i : ι) := L * ∏ j ∈ univ.erase i, E j
  let Q := L * T
  have hTm : T.Monic := monic_prod_of_monic _ _ (fun i _ => hEm i)
  have hQm := hLm.mul hTm
  have hTᵢm (i : ι) : (Tᵢ i).Monic := hLm.mul (monic_prod_of_monic _ _ (fun j _ => hEm j))
  have hDeg : Q.natDegree ≤ s := by
    dsimp only [Q,T]
    rw [natDegree_mul hLm.ne_zero hTm.ne_zero, natDegree_prod_of_monic _ _ (fun i _ => hEm i)]
    exact hcap
  have hEi (i : ι) : E i * Tᵢ i = Q := by
    unfold Tᵢ Q T
    rw [← mul_assoc, mul_comm (E i) L, mul_assoc, mul_prod_erase _ _ (mem_univ i)]
  have hscale : coefficientFrequency s Q (A * T) = coefficientFrequency s L A :=
    coefficientFrequency_scale s A hLm hLp hTm
  have hscaleᵢ (i : ι) : coefficientFrequency s Q (B i * Tᵢ i) = coefficientFrequency s (E i) (B i) := by
    rw [← hEi i]
    exact coefficientFrequency_scale s (B i) (hEm i) (hEp i) (hTᵢm i)
  intro he
  let N := A * T - ∑ i, c i • (B i * Tᵢ i)
  have hN : coefficientFrequency s Q N = 0 := by
    change numeratorFrequency s Q N = 0
    dsimp only [N]
    rw [map_sub, map_sum, sub_eq_zero]
    simpa only [map_smul, numeratorFrequency_apply, hscale, hscaleᵢ] using he
  have hPdN : P ∣ N := hPL.trans (dvd_mul_right L T) |>.trans ((coefficientFrequency_eq_zero_iff hQm hDeg).mp hN)
  have hPdSum : P ∣ ∑ i, c i • (B i * Tᵢ i) := by
    apply dvd_sum
    intro i _
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hPL.trans (dvd_mul_right _ _)) _) _
  have hPdAT : P ∣ A * T := by
    simpa only [N, sub_add_cancel] using dvd_add hPdN hPdSum
  have hPdT : P ∣ T := (hPi.prime.dvd_mul.mp hPdAT).resolve_left hPA
  have hAvoid (S : Finset ι) : ¬ P ∣ ∏ i ∈ S, E i := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact fun h => hPi.not_isUnit (isUnit_iff_dvd_one.mpr h)
    | insert i S hi ih =>
      rw [prod_insert hi]
      exact fun h => (hPi.prime.dvd_mul.mp h).elim (hPE i) ih
  exact hAvoid univ hPdT


/-- Reduced residue frequencies of conductor degree ≤ b avoiding a set
of already removed monic primes. -/
def ShortSet {s : ℕ} (W : Submodule F (Module.Dual F (V F s)))
    (b : ℕ) (S : Finset F[X]) : Set (Module.Dual F (V F s)) :=
  {f | f ∈ W ∧ ∃ L A : F[X], L.Monic ∧ 0 < L.natDegree ∧ L.natDegree ≤ b ∧
    IsCoprime L A ∧ (∀ P ∈ S, ¬ P ∣ L) ∧ f = coefficientFrequency s L A}

theorem shortSet_anti {s b : ℕ} {W : Submodule F (Module.Dual F (V F s))}
    {S T : Finset F[X]} (hST : S ⊆ T) :
    ShortSet W b T ⊆ ShortSet W b S := by
  rintro f ⟨hf, L, A, hLm, hLp, hLb, hLA, havoid, he⟩
  exact ⟨hf, L, A, hLm, hLp, hLb, hLA, fun P hP => havoid P (hST hP), he⟩

theorem span_shortSet_le {s : ℕ} (W : Submodule F (Module.Dual F (V F s)))
    (b : ℕ) (S : Finset F[X]) :
    Submodule.span F (ShortSet W b S) ≤ W :=
  Submodule.span_le.mpr (fun _ hf => hf.1)

open scoped Classical in
/-- A new prime separates one short frequency from the entire span of
remaining short frequencies. The cap is (k+1)b, not merely kb, because
the excluded frequency's own denominator must be cleared as well. -/
theorem shortSet_delete_one {s b k : ℕ} [FiniteDimensional F (V F s)]
    (W : Submodule F (Module.Dual F (V F s))) (hW : Module.finrank F W ≤ k)
    (hcap : (k + 1) * b ≤ s) (S : Finset F[X])
    (hNonempty : (ShortSet W b S).Nonempty) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P ∉ S ∧
      Submodule.span F (ShortSet W b (insert P S)) < Submodule.span F (ShortSet W b S) := by
  classical
  obtain ⟨f, hOld⟩ := hNonempty
  have hData := hOld
  obtain ⟨_, L, A, hLm, hLp, hLb, hLA, hS, hf⟩ := hData
  have hnU : ¬ IsUnit L := fun h => hLp.ne' (natDegree_eq_zero_of_isUnit h)
  obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hLm.ne_zero hnU
  obtain ⟨hPi, hPm, hPL⟩ := (Polynomial.mem_normalizedFactors_iff hLm.ne_zero).mp hP
  have hPA : ¬ P ∣ A := fun h => hPi.not_isUnit (hLA.isUnit_of_dvd' hPL h)
  refine ⟨P, hPm, hPi, fun h => hS P h hPL, ?_⟩
  let Y := ShortSet W b (insert P S)
  refine lt_of_le_of_ne (Submodule.span_mono (shortSet_anti (subset_insert P S))) ?_
  intro he
  have hNew : f ∈ Submodule.span F Y := by
    rw [show Submodule.span F Y = Submodule.span F (ShortSet W b S) from he]
    exact Submodule.subset_span hOld
  obtain ⟨u, hu, huSpan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq F Y
  have hIn : f ∈ Submodule.span F (Set.range u) := by rwa [huSpan]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hIn
  choose E B hEm hEp hEb hEB hAvoid hEq using fun i => (hu i).2
  have hE : ∀ i, ¬ P ∣ E i := fun i => hAvoid i P (mem_insert_self _ _)
  have huCap : Module.finrank F (Submodule.span F Y) ≤ k :=
    (Submodule.finrank_mono (span_shortSet_le W b (insert P S))).trans hW
  have hSum : (∑ i, (E i).natDegree) ≤ Module.finrank F (Submodule.span F Y) * b := by
    calc
      _ ≤ ∑ _i : Fin (Module.finrank F (Submodule.span F Y)), b := sum_le_sum fun i _ => hEb i
      _ = _ := by simp
  have hBudget : L.natDegree + ∑ i, (E i).natDegree ≤ s := by
    calc
      _ ≤ b + k * b := add_le_add hLb (hSum.trans (Nat.mul_le_mul_right b huCap))
      _ = (k + 1) * b := by ring
      _ ≤ s := hcap
  apply coefficientFrequency_not_sum_of_dvd_denominator hPi hPL hPA hLm hLp E B c hEm hEp hE hBudget
  rw [← hf, ← hc]
  exact sum_congr rfl (fun i _ => by rw [hEq i])

/-- In a k-dimensional annihilator, at most k primes must be removed
to make every remaining short proper residue frequency absent. -/
theorem exists_removedPrimes_no_short {s b k : ℕ} [FiniteDimensional F (V F s)]
    (W : Submodule F (Module.Dual F (V F s))) (hW : Module.finrank F W ≤ k)
    (hcap : (k + 1) * b ≤ s) :
    ∃ S : Finset F[X], S.card ≤ k ∧ (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧
      ShortSet W b S = ∅ := by
  classical
  have aux : ∀ (n : ℕ) (S : Finset F[X]), (∀ P ∈ S, P.Monic ∧ Irreducible P) →
      Module.finrank F (Submodule.span F (ShortSet W b S)) ≤ n →
      ∃ T : Finset F[X], S ⊆ T ∧ T.card ≤ S.card + n ∧
        (∀ P ∈ T, P.Monic ∧ Irreducible P) ∧ ShortSet W b T = ∅ := by
    intro n
    induction n with
    | zero =>
      intro S hS hn
      refine ⟨S, Subset.rfl, by simp, hS, ?_⟩
      by_contra hne
      obtain ⟨P, _, _, _, hlt⟩ := shortSet_delete_one W hW hcap S (Set.nonempty_iff_ne_empty.mpr hne)
      have hh := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    | succ n ih =>
      intro S hS hn
      by_cases hs : ShortSet W b S = ∅
      · exact ⟨S, Subset.rfl, by omega, hS, hs⟩
      obtain ⟨P, hPm, hPi, hPn, hlt⟩ := shortSet_delete_one W hW hcap S (Set.nonempty_iff_ne_empty.mpr hs)
      have hRank := Submodule.finrank_lt_finrank_of_lt hlt
      have hRank' : Module.finrank F (Submodule.span F (ShortSet W b (insert P S))) ≤ n := by omega
      have hS' (q : F[X]) (hq : q ∈ insert P S) : q.Monic ∧ Irreducible q :=
        (mem_insert.mp hq).elim (fun h => h ▸ ⟨hPm, hPi⟩) (hS q)
      obtain ⟨T, hST, hCard, hT, hnil⟩ := ih (insert P S) hS' hRank'
      refine ⟨T, (subset_insert P S).trans hST, ?_, hT, hnil⟩
      rw [card_insert_of_notMem hPn] at hCard
      omega
  obtain ⟨S, _, hCard, hS, hnil⟩ := aux k ∅ (by simp)
    ((Submodule.finrank_mono (span_shortSet_le W b ∅)).trans hW)
  exact ⟨S, by simpa only [card_empty, zero_add] using hCard, hS, hnil⟩


/-- Reduce a nonzero frequency without increasing its conductor, by
choosing a representation of minimal monic denominator degree. -/
theorem exists_reduced_frequency {s : ℕ} {L A : F[X]} (hL : L.Monic)
    (hNZ : coefficientFrequency s L A ≠ 0) :
    ∃ D B : F[X], D.Monic ∧ 0 < D.natDegree ∧ D ∣ L ∧ IsCoprime D B ∧
      coefficientFrequency s D B = coefficientFrequency s L A := by
  classical
  let Ok (d : ℕ) : Prop := ∃ Q B : F[X], Q.Monic ∧ Q.natDegree = d ∧ Q ∣ L ∧
    coefficientFrequency s Q B = coefficientFrequency s L A
  have h0 : ∃ d, Ok d := ⟨L.natDegree, L, A, hL, rfl, dvd_refl _, rfl⟩
  obtain ⟨Q, B, hQm, hQdeg, hQL, hFreq⟩ := Nat.find_spec h0
  have hQpos : 0 < Q.natDegree := by
    by_contra hh
    have hOne : Q = 1 := hQm.natDegree_eq_zero.mp (by omega)
    have hdiv : Q ∣ B := hOne ▸ one_dvd B
    exact hNZ (hFreq.symm.trans (coefficientFrequency_eq_zero_of_dvd hQm hdiv))
  refine ⟨Q, B, hQm, hQpos, hQL, ?_, hFreq⟩
  by_contra hQC
  let C₀ := EuclideanDomain.gcd Q B
  have hC₀u : ¬ IsUnit C₀ := fun h => hQC (EuclideanDomain.gcd_isUnit_iff.mp h)
  have hC₀Q : C₀ ∣ Q := EuclideanDomain.gcd_dvd_left _ _
  have hC₀B : C₀ ∣ B := EuclideanDomain.gcd_dvd_right _ _
  have hC₀n : C₀ ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hC₀Q
    exact hQm.ne_zero hC₀Q
  obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hC₀n hC₀u
  obtain ⟨hPi, hPm, hPC⟩ := (Polynomial.mem_normalizedFactors_iff hC₀n).mp hP
  obtain ⟨D, hD⟩ := hPC.trans hC₀Q
  obtain ⟨B', hB'⟩ := hPC.trans hC₀B
  have hPpos : 0 < P.natDegree := hPi.natDegree_pos
  have hDm : D.Monic := hPm.of_mul_monic_left (hD ▸ hQm)
  have hDpos : 0 < D.natDegree := by
    by_contra hh
    have hOne : D = 1 := hDm.natDegree_eq_zero.mp (by omega)
    have hQB : Q ∣ B := by rw [hD, hOne, mul_one, hB']; exact dvd_mul_right _ _
    exact hNZ (hFreq.symm.trans (coefficientFrequency_eq_zero_of_dvd hQm hQB))
  have hDdeg : D.natDegree < Nat.find h0 := by
    rw [hD, natDegree_mul hPm.ne_zero hDm.ne_zero] at hQdeg
    omega
  have hDQ : D ∣ Q := by rw [hD]; exact dvd_mul_left _ _
  have hEq : coefficientFrequency s D B' = coefficientFrequency s Q B := by
    rw [hD, hB', mul_comm P D, mul_comm P B']
    exact (coefficientFrequency_scale s B' hDm hDpos hPm).symm
  exact (not_lt_of_ge (Nat.find_min' h0 ⟨D, B', hDm, rfl, hDQ.trans hQL, hEq.trans hFreq⟩)) hDdeg

/-- Linear remainder on a finite polynomial box. -/
noncomputable def residueLinear (s : ℕ) {L : F[X]} (hL : L.Monic) :
    V F s →ₗ[F] V F L.natDegree :=
  ((modByMonicHom L).codRestrict (V F L.natDegree) fun x => by
    rw [Polynomial.mem_degreeLT, modByMonicHom_apply, ← degree_eq_natDegree hL.ne_zero]
    exact degree_modByMonic_lt x hL).comp (V F s).subtype

@[simp] theorem residueLinear_val {s : ℕ} {L : F[X]} (hL : L.Monic) (x : V F s) :
    (residueLinear s hL x).1 = x.1 %ₘ L := rfl

theorem residueLinear_surjective {s : ℕ} {L : F[X]} (hL : L.Monic) (hcap : L.natDegree ≤ s) :
    Function.Surjective (residueLinear s hL) := by
  intro a
  let z : V F s := ⟨a.1, Polynomial.mem_degreeLT.mpr
    ((Polynomial.mem_degreeLT.mp a.2).trans_le (by exact_mod_cast hcap))⟩
  refine ⟨z, Subtype.ext ?_⟩
  rw [residueLinear_val]
  apply (modByMonic_eq_self_iff hL).mpr
  rw [degree_eq_natDegree hL.ne_zero]
  exact Polynomial.mem_degreeLT.mp a.2

theorem residueFrequency_factor {s : ℕ} {L A : F[X]} (hL : L.Monic) :
    coefficientFrequency s L A = (coefficientFrequency L.natDegree L A).comp (residueLinear s hL) := by
  ext x
  simp only [coefficientFrequency_apply, LinearMap.comp_apply, residueLinear_val]
  have he : (x.1 * A) %ₘ L = ((x.1 %ₘ L) * A) %ₘ L := by
    apply (modByMonic_eq_iff_dvd_sub hL).mpr
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (by
      simpa only [neg_sub] using dvd_neg.mpr (dvd_modByMonic_sub x.1 L)) _
  rw [he]

theorem residueFrequency_surjective {L : F[X]} (hL : L.Monic) :
    Function.Surjective ((numeratorFrequency L.natDegree L).comp (V F L.natDegree).subtype) := by
  let _ : FiniteDimensional F (V F L.natDegree) :=
    Module.Finite.of_basis (Polynomial.degreeLT.basis F L.natDegree)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
  intro x y h
  have hz : coefficientFrequency L.natDegree L (x.1 - y.1) = 0 := by
    change numeratorFrequency L.natDegree L (x.1 - y.1) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  have hd := (coefficientFrequency_eq_zero_iff hL le_rfl).mp hz
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  apply hL.not_dvd_of_degree_lt hn _ hd
  rw [degree_eq_natDegree hL.ne_zero]
  exact Polynomial.mem_degreeLT.mp ((V F L.natDegree).sub_mem x.2 y.2)

/-- No reduced short annihilator frequency implies actual surjectivity
of the restricted residue map. -/
theorem restricted_residue_surjective_of_no_short {s b : ℕ}
    {U : Submodule F (V F s)} {S : Finset F[X]}
    (hNil : ShortSet U.dualAnnihilator b S = ∅)
    {L : F[X]} (hL : L.Monic) (hLb : L.natDegree ≤ b) (hLs : L.natDegree ≤ s)
    (hS : ∀ P ∈ S, ¬ P ∣ L) :
    Function.Surjective ((residueLinear s hL).comp U.subtype) := by
  classical
  let R := LinearMap.range ((residueLinear s hL).comp U.subtype)
  by_contra hfail
  have hR : R ≠ ⊤ := fun hh => hfail (LinearMap.range_eq_top.mp hh)
  have hAnn : R.dualAnnihilator ≠ ⊥ := fun h => hR (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  obtain ⟨f, hf, hfNe⟩ := R.dualAnnihilator.ne_bot_iff.mp hAnn
  obtain ⟨A, hA⟩ := residueFrequency_surjective hL f
  have hA' : coefficientFrequency L.natDegree L A.1 = f := hA
  have hC : coefficientFrequency s L A.1 = f.comp (residueLinear s hL) := by
    rw [residueFrequency_factor hL, hA']
  have hfn : coefficientFrequency s L A.1 ≠ 0 := by
    intro h
    apply hfNe
    ext a
    obtain ⟨x, hx⟩ := residueLinear_surjective hL hLs a
    rw [← hx]
    have he := congrArg (fun k : Module.Dual F (V F s) => k x) (hC.symm.trans h)
    exact he
  have hAnnU : coefficientFrequency s L A.1 ∈ U.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [hC]
    apply (Submodule.mem_dualAnnihilator f).mp hf
    exact ⟨⟨x,hx⟩, rfl⟩
  obtain ⟨D, B, hDm, hDp, hDL, hDB, hFreq⟩ := exists_reduced_frequency hL hfn
  have hSh : coefficientFrequency s L A.1 ∈ ShortSet U.dualAnnihilator b S :=
    ⟨hAnnU, D, B, hDm, hDp, (natDegree_le_of_dvd hDL hL.ne_zero).trans hLb,
      hDB, fun P hp hd => hS P hp (hd.trans hDL), hFreq.symm⟩
  rwa [hNil] at hSh

/-- Finite affine CRT preprocessing: all short coprime moduli have
surjective projection on the direction of the affine row after deletion
of at most the codimension-many exceptional primes. -/
theorem exists_removedPrimes_restricted_residue_surjective {s b k : ℕ}
    (U : Submodule F (V F s)) (hW : Module.finrank F U.dualAnnihilator ≤ k)
    (hcap : (k + 1) * b ≤ s) :
    ∃ S : Finset F[X], S.card ≤ k ∧ (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧
      ∀ L : F[X], ∀ hL : L.Monic, L.natDegree ≤ b → (∀ P ∈ S, ¬ P ∣ L) →
        Function.Surjective ((residueLinear s hL).comp U.subtype) := by
  let _ : FiniteDimensional F (V F s) := Module.Finite.of_basis (Polynomial.degreeLT.basis F s)
  obtain ⟨S, hS, hSP, hNil⟩ := exists_removedPrimes_no_short U.dualAnnihilator hW hcap
  refine ⟨S, hS, hSP, fun L hL hb havoid =>
    restricted_residue_surjective_of_no_short hNil hL hb (hb.trans ?_) havoid⟩
  have hh : b ≤ (k + 1) * b := by
    simpa only [one_mul] using Nat.mul_le_mul_right b (show 1 ≤ k + 1 by omega)
  exact hh.trans hcap


/-- Every fibre of a surjective linear map is a translate of its kernel. -/
noncomputable def affineKernelEquiv {X Y : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] (f : X →ₗ[F] Y) (hf : Function.Surjective f) (a : Y) :
    f.ker ≃ {x : X // f x = a} := by
  let z := (hf a).choose
  have hz : f z = a := (hf a).choose_spec
  exact {
    toFun := fun x => ⟨x.1 + z, by rw [map_add, LinearMap.mem_ker.mp x.2, zero_add, hz]⟩
    invFun := fun x => ⟨x.1 - z, by rw [LinearMap.mem_ker, map_sub, x.2, hz, sub_self]⟩
    left_inv := fun x => Subtype.ext (add_sub_cancel_right x.1 z)
    right_inv := fun x => Subtype.ext (sub_add_cancel x.1 z) }

theorem card_affine_residue_fibre [Fintype F] {s : ℕ} (U : Submodule F (V F s))
    {L : F[X]} (hL : L.Monic) (hsurj : Function.Surjective ((residueLinear s hL).comp U.subtype))
    (A₀ a : F[X]) :
    Nat.card {x : U // L ∣ A₀ + x.1.1 - a} =
      Fintype.card F ^ (Module.finrank F U - L.natDegree) := by
  let _ : FiniteDimensional F (V F s) := Module.Finite.of_basis (Polynomial.degreeLT.basis F s)
  let f := (residueLinear s hL).comp U.subtype
  let y : V F L.natDegree := ⟨(a - A₀) %ₘ L, by
    rw [Polynomial.mem_degreeLT, ← degree_eq_natDegree hL.ne_zero]
    exact degree_modByMonic_lt _ hL⟩
  have he (x : U) : L ∣ A₀ + x.1.1 - a ↔ f x = y := by
    rw [show A₀ + x.1.1 - a = x.1.1 - (a - A₀) by ring, ← modByMonic_eq_iff_dvd_sub hL]
    constructor
    · intro hv
      apply Subtype.ext
      exact hv
    · intro hv
      exact congrArg (fun u : V F L.natDegree => u.1) hv
  let eF (r : V F L.natDegree) : f.ker ≃ {x : U // f x = r} :=
    affineKernelEquiv (F := F) (X := ↥U) (Y := ↥(V F L.natDegree)) f hsurj r
  let eTotal : U ≃ (Σ r : V F L.natDegree, {x : U // f x = r}) := {
    toFun := fun x => ⟨f x, x, rfl⟩
    invFun := fun z => z.2.1
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨r,x,hr⟩
      subst r
      rfl }
  let _ : Fintype U := Fintype.ofFinite _
  have hcount : Fintype.card F ^ Module.finrank F U = Fintype.card F ^ L.natDegree * Nat.card f.ker := by
    calc
      _ = Nat.card U := by rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := ↥U)]
      _ = Nat.card (Σ r : V F L.natDegree, {x : U // f x = r}) := Nat.card_congr eTotal
      _ = ∑ r : V F L.natDegree, Nat.card {x : U // f x = r} := Nat.card_sigma
      _ = ∑ _r : V F L.natDegree, Nat.card f.ker :=
        sum_congr rfl fun r _ => (Nat.card_congr (eF r)).symm
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, card_V]
  have hDim : L.natDegree ≤ Module.finrank F U := by
    have h := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥U) (V₂ := ↥(V F L.natDegree)) f
    have hRange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hRange, finrank_top, Module.finrank_eq_card_basis
      (Polynomial.degreeLT.basis F L.natDegree), Fintype.card_fin] at h
    omega
  let e : f.ker ≃ {x : U // f x = y} := affineKernelEquiv (F := F) (X := ↥U) (Y := ↥(V F L.natDegree)) f hsurj y
  calc
    _ = Nat.card {x : U // f x = y} := Nat.card_congr (Equiv.subtypeEquivRight he)
    _ = Nat.card f.ker := (Nat.card_congr e).symm
    _ = _ := by
      have hq : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hq L.natDegree)
      rw [← hcount, ← pow_add, Nat.add_sub_of_le hDim]

open scoped Classical in
/-- Normalized exact affine probability, in the representation used by
finite sieve expansions. -/
theorem expect_affine_divisibility [Fintype F] {s : ℕ} (U : Submodule F (V F s)) [Fintype U]
    {L : F[X]} (hL : L.Monic) (hsurj : Function.Surjective ((residueLinear s hL).comp U.subtype))
    (A₀ : F[X]) :
    (𝔼 x : U, if L ∣ A₀ + x.1.1 then (1 : ℝ) else 0) =
      1 / (Fintype.card F : ℝ) ^ L.natDegree := by
  classical
  let _ : FiniteDimensional F (V F s) := Module.Finite.of_basis (Polynomial.degreeLT.basis F s)
  let f := (residueLinear s hL).comp U.subtype
  have hcard := card_affine_residue_fibre U hL hsurj A₀ 0
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  simp only [sub_zero] at hcard
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    hcard, Module.card_eq_pow_finrank (K := F) (V := ↥U), Nat.cast_pow, Nat.cast_pow]
  have h := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥U) (V₂ := ↥(V F L.natDegree)) f
  have hRange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hRange, finrank_top, Module.finrank_eq_card_basis
      (Polynomial.degreeLT.basis F L.natDegree), Fintype.card_fin] at h
  have hd : L.natDegree ≤ Module.finrank F U := by omega
  have he : (Fintype.card F : ℝ) ^ Module.finrank F U =
      (Fintype.card F : ℝ) ^ (Module.finrank F U - L.natDegree) * (Fintype.card F : ℝ) ^ L.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [he]
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hq]


open scoped Classical in
/-- Actual affine-polynomial Λ² upper-sieve interface. Every joint
divisibility modulus (an lcm) stays within the exact degree cap. No
optimal-weight or asymptotic estimate is built into the statement. -/
theorem affine_prime_upper_lambda_square [Fintype F] {s b j : ℕ}
    (U : Submodule F (V F s)) [Fintype U] (S : Finset F[X])
    (hSP : ∀ P ∈ S, Irreducible P)
    (hCRT : ∀ L : F[X], ∀ hL : L.Monic, L.natDegree ≤ b → (∀ P ∈ S, ¬ P ∣ L) →
        Function.Surjective ((residueLinear s hL).comp U.subtype))
    (A₀ : M F s) (T : Finset F[X]) (hT₁ : 1 ∈ T) (hjs : j < s) (hjb : j + j ≤ b)
    (hTm : ∀ d ∈ T, d.Monic) (hTd : ∀ d ∈ T, d.natDegree ≤ j)
    (hTS : ∀ d ∈ T, ∀ P ∈ S, ¬ P ∣ d)
    (lam : F[X] → ℝ) (hLam : lam 1 = 1) :
    (𝔼 x : U, if Irreducible (A₀.1 + x.1.1) then (1 : ℝ) else 0) ≤
      ∑ d ∈ T, ∑ e ∈ T, lam d * lam e * (1 / (Fintype.card F : ℝ) ^ (lcm d e).natDegree) := by
  classical
  let f (x : U) := A₀.1 + x.1.1
  let I (d : F[X]) (x : U) : ℝ := if d ∣ f x then 1 else 0
  let W (x : U) := ∑ d ∈ T, lam d * I d x
  have hW (x : U) : (if Irreducible (f x) then (1 : ℝ) else 0) ≤ W x ^ 2 := by
    by_cases hx : Irreducible (f x)
    · have hfx : f x ∈ M F s := OddTwin.ConditionalSmoothingBox.mem_monic_add_box le_rfl A₀ x.1.2
      have hOnly (d : F[X]) (hd : d ∈ T) (hd1 : d ≠ 1) : ¬ d ∣ f x := by
        intro h
        rcases hx.dvd_iff.mp h with h | h
        · exact hd1 ((hTm d hd).eq_one_of_isUnit h)
        · have he := eq_of_monic_of_associated hfx.1 (hTm d hd) h
          have hd' := hTd d hd
          rw [← he, hfx.2] at hd'
          omega
      rw [ite_eq_left hx]
      have he : W x = 1 := by
        unfold W
        rw [sum_eq_single_of_mem 1 hT₁]
        · simp only [I, one_dvd, ite_true, hLam, mul_one]
        · intro d hd hne
          simp only [I, ite_eq_right (hOnly d hd hne), mul_zero]
      rw [he, one_pow]
    · rw [ite_eq_right hx]
      exact sq_nonneg _
  have hI (x : U) (d e : F[X]) : I d x * I e x = I (lcm d e) x := by
    by_cases hd : d ∣ f x <;> by_cases he : e ∣ f x <;>
      simp [I, _root_.lcm_dvd_iff, hd, he]
  have hExp (x : U) : W x ^ 2 =
      ∑ d ∈ T, ∑ e ∈ T, (lam d * lam e) * I (lcm d e) x := by
    unfold W
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    rw [← hI]
    ring
  have hExact (d e : F[X]) (hd : d ∈ T) (he : e ∈ T) :
      (𝔼 x : U, I (lcm d e) x) = 1 / (Fintype.card F : ℝ) ^ (lcm d e).natDegree := by
    have hde : lcm d e ≠ 0 := lcm_ne_zero_iff.mpr ⟨(hTm d hd).ne_zero, (hTm e he).ne_zero⟩
    have hdeM : (lcm d e).Monic := by rw [← normalize_lcm d e]; exact monic_normalize hde
    have hdeD : (lcm d e).natDegree ≤ b :=
      (natDegree_le_of_dvd (lcm_dvd_mul d e) (mul_ne_zero (hTm d hd).ne_zero (hTm e he).ne_zero)).trans
        (natDegree_mul_le.trans ((Nat.add_le_add (hTd d hd) (hTd e he)).trans hjb))
    have hdeS (P : F[X]) (hp : P ∈ S) : ¬ P ∣ lcm d e :=
      (hSP P hp).prime.not_dvd_lcm (hTS d hd P hp) (hTS e he P hp)
    exact expect_affine_divisibility U hdeM (hCRT _ hdeM hdeD hdeS) A₀.1
  calc
    _ ≤ 𝔼 x : U, W x ^ 2 := expect_le_expect (fun x _ => hW x)
    _ = 𝔼 x : U, ∑ d ∈ T, ∑ e ∈ T, (lam d * lam e) * I (lcm d e) x :=
      expect_congr rfl (fun x _ => hExp x)
    _ = ∑ d ∈ T, ∑ e ∈ T, (lam d * lam e) * (𝔼 x : U, I (lcm d e) x) := by
      simp_rw [expect_sum_comm, ← mul_expect]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      rw [hExact d e hd he]


end
end OddTwin.ShortFrequencyTruncation
