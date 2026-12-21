module

public import OddTwin.Core.Char3Prop26Closure
public import OddTwin.Core.Char3UnsignedClosure
public import OddTwin.Core.Char3Prop33Closure

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Characteristic-Three End-to-End Closure Part B: Lemma 2.5(2), Prop 2.6, and Field #11 Peeling

This module proves Lemma 2.5(2) over every finite field. In characteristic three
the block-sieve envelope and the two empirical peeling estimates remain hypotheses.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Certs.Char3 OddTwin.Char3ClosureAssembly
open OddTwin.RoughDiscrepancy OddTwin.Char3ConcreteUnsigned OddTwin.Char3UnsignedClosure
open OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.Char3Prop33Closure
open Cslib.NumberTheory

namespace OddTwin.Char3Prop26Final

noncomputable section

/-! ## Section 1: Unconditional Lemma 2.5(2) (`StrongReflectionDiffBound F`) -/

section Lemma25StrongUnconditional

/-! ### 1.0 Local Normalization & Divisor Helpers -/

private theorem nf_and_deg_normalize {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    normalizedFactors (normalize f) = normalizedFactors f ∧ (normalize f).natDegree = f.natDegree := by
  have hassoc : Associated (normalize f) f := normalize_associated f
  have hnf : normalizedFactors (normalize f) = normalizedFactors f := by
    have hgm : (normalize f).Monic := Polynomial.monic_normalize hf
    exact le_antisymm
      ((dvd_iff_normalizedFactors_le_normalizedFactors hgm.ne_zero hf).mp hassoc.dvd)
      ((dvd_iff_normalizedFactors_le_normalizedFactors hf hgm.ne_zero).mp hassoc.symm.dvd)
  have hdeg : (normalize f).natDegree = f.natDegree := by
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hfu : normalize f * C c = f := by simpa [hc] using hu
    conv_rhs => rw [← hfu]
    rw [natDegree_mul_C hcU.ne_zero]
  exact ⟨hnf, hdeg⟩

private theorem mem_sqfreeMonicDiv_iff {F : Type*} [Field F] {f d : F[X]} (hf : f ≠ 0) :
    d ∈ squarefreeMonicDivisors f ↔ d.Monic ∧ Squarefree d ∧ d ∣ f := by
  classical
  have hfs_prop : ∀ p ∈ AsymmetricRough.factorSet f, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf).mp hp; ⟨h.1, h.2.1⟩
  have hnorm_U : ∀ U : Finset F[X], U ⊆ AsymmetricRough.factorSet f →
      normalizedFactors (factorProduct U) = U.val := fun U hU => by
    rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
      normalizedFactors_prod_eq _ (fun p hp => (hfs_prop p (hU hp)).1)]
    calc U.val.map normalize = U.val.map id :=
          Multiset.map_congr rfl fun p hp => (hfs_prop p (hU hp)).2.normalize_eq_self
      _ = U.val := Multiset.map_id _
  constructor
  · intro hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    have hS' := Finset.mem_powerset.mp hS
    have hSm : ∀ p ∈ S, p.Monic := fun p hp => (hfs_prop p (hS' hp)).2
    have hmon : (factorProduct S).Monic := monic_prod_of_monic S id hSm
    have hsq : Squarefree (factorProduct S) := by
      rw [squarefree_iff_nodup_normalizedFactors hmon.ne_zero, hnorm_U S hS']
      exact S.nodup
    have hdvd : factorProduct S ∣ f := by
      have hd1 : factorProduct S ∣ ∏ p ∈ AsymmetricRough.factorSet f, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hS'
      have hd2 : (∏ p ∈ AsymmetricRough.factorSet f, p) ∣ normalize f := by
        have hsub : AsymmetricRough.factorSet (normalize f) ⊆ AsymmetricRough.factorSet f := by
          intro p hp; show p ∈ (normalizedFactors f).toFinset
          rw [← (nf_and_deg_normalize hf).1]; exact hp
        have hprod := eq_prod_prime_pow_of_subset
          (fun p hp => ⟨(hfs_prop p hp).2, (hfs_prop p hp).1⟩) (Polynomial.monic_normalize hf) hsub
        rw [← hprod]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        have hc : 1 ≤ (normalizedFactors (normalize f)).count p := by
          rw [(nf_and_deg_normalize hf).1]
          exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
        simpa only [pow_one] using pow_dvd_pow p hc
      exact hd1.trans (hd2.trans (normalize_associated f).dvd)
    exact ⟨hmon, hsq, hdvd⟩
  · rintro ⟨hdm, hdsq, hdf⟩
    have hsub : AsymmetricRough.factorSet d ⊆ AsymmetricRough.factorSet f := fun p hp => by
      obtain ⟨hpi, hpm, hpd⟩ := (AsymmetricRough.mem_factorSet hdm.ne_zero).mp hp
      exact (AsymmetricRough.mem_factorSet hf).mpr ⟨hpi, hpm, hpd.trans hdf⟩
    refine Finset.mem_image.mpr ⟨AsymmetricRough.factorSet d, Finset.mem_powerset.mpr hsub, ?_⟩
    exact prod_factorSet_eq hdm hdsq

private theorem exists_irred_dvd_of_not_coprime {F : Type*} [Field F] {a b : F[X]}
    (hnot : ¬ IsCoprime a b) (ha : a ≠ 0) :
    ∃ p : F[X], Irreducible p ∧ p ∣ a ∧ p ∣ b := by
  let g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hgu : ¬ IsUnit g := fun hu => hnot (by
    obtain ⟨u, huEq⟩ := hu
    have h1 := EuclideanDomain.gcd_eq_gcd_ab a b
    refine ⟨EuclideanDomain.gcdA a b * ((u⁻¹ : F[X]ˣ) : F[X]),
      EuclideanDomain.gcdB a b * ((u⁻¹ : F[X]ˣ) : F[X]), ?_⟩
    have : g * ((u⁻¹ : F[X]ˣ) : F[X]) = 1 := by rw [← huEq, Units.mul_inv]
    calc _ = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * ((u⁻¹ : F[X]ˣ) : F[X]) := by ring
      _ = g * ((u⁻¹ : F[X]ˣ) : F[X]) := by rw [← h1]
      _ = 1 := this)
  obtain ⟨p, hpi, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hgne
  exact ⟨p, hpi, hpg.trans (EuclideanDomain.gcd_dvd_left a b),
    hpg.trans (EuclideanDomain.gcd_dvd_right a b)⟩

/-! ### 1.1 Discrete Roots-of-Unity Extraction & Subexponential `log`-Power Prefactors -/

/-- Exact discrete Fourier orthogonality on `Fin M`: for `M > 0`, `k < M`, `i < M`,
`(M : ℂ)⁻¹ * ∑ m : Fin M, exp(2πi m (k - i) / M) = if k = i then 1 else 0`. -/
theorem discrete_fourier_orth {M : ℕ} (hM : 0 < M) (k i : ℕ) (hk : k < M) (hi : i < M) :
    ((M : ℂ)⁻¹) * ∑ m : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * ((k : ℂ) - (i : ℂ))) / (M : ℂ)) =
      if k = i then 1 else 0 := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hki : k = i
  · subst hki
    simp [hMne]
  · rw [ite_eq_right hki]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (i : ℂ)) / (M : ℂ))
    have hω_pow : ∀ m : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * ((k : ℂ) - (i : ℂ))) / (M : ℂ)) =
          ω ^ m := fun m => by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hωM : ω ^ M = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hEq : (M : ℂ) * (2 * Real.pi * Complex.I * ((k : ℂ) - (i : ℂ)) / (M : ℂ)) =
          (((k : ℤ) - (i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hMne]; push_cast; ring
      have hexp1 : Complex.exp ((((k : ℤ) - (i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) - (i : ℤ))
      rw [hEq, hexp1]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEq : ((k : ℂ) - (i : ℂ)) = (n : ℂ) * (M : ℂ) := by
        have h' : 2 * Real.pi * Complex.I * (((k : ℂ) - (i : ℂ)) / (M : ℂ)) =
            2 * Real.pi * Complex.I * (n : ℂ) := by
          calc
            2 * Real.pi * Complex.I * (((k : ℂ) - (i : ℂ)) / (M : ℂ))
              = 2 * Real.pi * Complex.I * ((k : ℂ) - (i : ℂ)) / (M : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
        have h'' := mul_left_cancel₀ h2piI h'
        exact (div_eq_iff hMne).mp h''
      have hEqZ : (k : ℤ) - (i : ℤ) = n * (M : ℤ) := by
        exact_mod_cast hEq
      have hdvd : (M : ℤ) ∣ (k : ℤ) - (i : ℤ) := ⟨n, by linarith⟩
      have hlt : |(k : ℤ) - (i : ℤ)| < (M : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hnz : (k : ℤ) - (i : ℤ) ≠ 0 := by omega
      have hle : (M : ℤ) ≤ |(k : ℤ) - (i : ℤ)| := by
        refine Int.le_of_dvd (abs_pos.mpr hnz) ?_
        rcases le_or_gt 0 ((k : ℤ) - (i : ℤ)) with h | h
        · simpa [abs_of_nonneg h] using hdvd
        · simpa [abs_of_neg h] using dvd_neg.mpr hdvd
      omega
    have hsum : (∑ m : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * ((k : ℂ) - (i : ℂ))) / (M : ℂ))) =
        ∑ m ∈ range M, ω ^ m := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => hω_pow m.val
    rw [hsum, geom_sum_eq hωne, hωM, sub_self, zero_div, mul_zero]

/-- Exact discrete Fourier orthogonality for signed integer shifts `a : ℤ` with `|a| < M`. -/
theorem discrete_fourier_orth_int {M : ℕ} (hM : 0 < M) (a : ℤ) (ha : |a| < (M : ℤ)) :
    ((M : ℂ)⁻¹) * ∑ m : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * (a : ℂ)) / (M : ℂ)) =
      if a = 0 then 1 else 0 := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases ha0 : a = 0
  · subst ha0; simp [hMne]
  · rw [ite_eq_right ha0]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ))
    have hω_pow : ∀ m : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (a : ℂ)) / (M : ℂ)) = ω ^ m := fun m => by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hωM : ω ^ M = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hEq : (M : ℂ) * (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ)) =
          (a : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hMne]
      rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEq : (a : ℂ) = (n : ℂ) * (M : ℂ) := by
        have h' : 2 * Real.pi * Complex.I * ((a : ℂ) / (M : ℂ)) =
            2 * Real.pi * Complex.I * (n : ℂ) := by
          calc
            2 * Real.pi * Complex.I * ((a : ℂ) / (M : ℂ))
              = 2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
        exact (div_eq_iff hMne).mp (mul_left_cancel₀ h2piI h')
      have hEqZ : a = n * (M : ℤ) := by exact_mod_cast hEq
      have hdvd : (M : ℤ) ∣ a := ⟨n, by linarith⟩
      have hle : (M : ℤ) ≤ |a| := by
        refine Int.le_of_dvd (abs_pos.mpr ha0) ?_
        rcases le_or_gt 0 a with h | h
        · simpa [abs_of_nonneg h] using hdvd
        · simpa [abs_of_neg h] using dvd_neg.mpr hdvd
      omega
    have hsum : (∑ m : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * (a : ℂ)) / (M : ℂ))) =
        ∑ m ∈ range M, ω ^ m := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => hω_pow m.val
    rw [hsum, geom_sum_eq hωne, hωM, sub_self, zero_div, mul_zero]

/-- Exact finite-sum extraction of `smoothCount D i` for ANY nonzero `D : F[X]`, ANY `i : ℕ`,
and ANY `ρ > 0`, with `M := i * (D.natDegree + 1) + 1`. -/
theorem smoothCount_eq_discrete_fourier {F : Type*} [Field F] [Fintype F]
    {D : F[X]} (hD : D ≠ 0) (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    let M : ℕ := i * (D.natDegree + 1) + 1
    let z (m : Fin M) : ℂ :=
      (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (M : ℂ))
    ((smoothCount (F := F) D i : ℕ) : ℂ) =
      (M : ℂ)⁻¹ * ∑ m : Fin M,
        (z m)⁻¹ ^ i *
          ∏ π ∈ AsymmetricRough.factorSet D, ∑ e ∈ range (i + 1), (z m) ^ (e * π.natDegree) := by
  classical
  dsimp only
  set K : ℕ := i * (D.natDegree + 1) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  let S : Finset F[X] := AsymmetricRough.factorSet D
  have hS : ∀ π ∈ S, π.Monic ∧ Irreducible π := fun π hπ =>
    let h := (AsymmetricRough.mem_factorSet hD).mp hπ; ⟨h.2.1, h.1⟩
  let z (m : Fin K) : ℂ :=
    (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))
  have hexp : ∀ m : Fin K,
      (∏ π ∈ S, ∑ k ∈ range (i + 1), (z m) ^ (k * π.natDegree)) =
        ∑ e : ↥S → Fin (i + 1), (z m) ^ (∑ π : ↥S, (e π).val * π.1.natDegree) := fun m => by
    have h1 : (∏ π ∈ S, ∑ k ∈ range (i + 1), (z m) ^ (k * π.natDegree)) =
        ∏ π : ↥S, ∑ k : Fin (i + 1), (z m) ^ (k.val * π.1.natDegree) := by
      rw [← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun _ _ => (Fin.sum_univ_eq_sum_range _ _).symm
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
  have hdeg_sum_le : ∀ e : ↥S → Fin (i + 1),
      (∑ π : ↥S, (e π).val * π.1.natDegree) < K := fun e => by
    have h1 : (∑ π : ↥S, (e π).val * π.1.natDegree) ≤ ∑ π : ↥S, i * π.1.natDegree :=
      Finset.sum_le_sum fun π _ => Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (e π).2)
    have h2 : (∑ π : ↥S, π.1.natDegree) ≤ D.natDegree := by
      rw [Finset.sum_coe_sort S (fun π => π.natDegree)]
      have hsub : AsymmetricRough.factorSet (normalize D) ⊆ S := by
        intro π hπ; show π ∈ (normalizedFactors D).toFinset
        rw [← (nf_and_deg_normalize hD).1]; exact hπ
      have h3 := natDegree_eq_sum_count_mul_natDegree
        (fun π hπ => hS π hπ) (Polynomial.monic_normalize hD) hsub
      rw [(nf_and_deg_normalize hD).2, (nf_and_deg_normalize hD).1] at h3
      rw [h3]
      refine Finset.sum_le_sum fun π hπ => ?_
      have hc : 1 ≤ (normalizedFactors D).count π :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hπ)
      exact Nat.le_mul_of_pos_left _ hc
    have h4 : (∑ π : ↥S, i * π.1.natDegree) = i * ∑ π : ↥S, π.1.natDegree :=
      (Finset.mul_sum _ _ _).symm
    have h5 : i * (∑ π : ↥S, π.1.natDegree) ≤ i * D.natDegree := Nat.mul_le_mul_left i h2
    have h6 : i * D.natDegree ≤ i * (D.natDegree + 1) := Nat.mul_le_mul_left i (Nat.le_succ _)
    omega
  have hi_lt : i < K := by
    have h1 : i ≤ i * (D.natDegree + 1) := Nat.le_mul_of_pos_right i (Nat.succ_pos _)
    omega
  have hRHS :
      (K : ℂ)⁻¹ * ∑ m : Fin K,
          (z m)⁻¹ ^ i * ∏ π ∈ S, ∑ k ∈ range (i + 1), (z m) ^ (k * π.natDegree) =
        ∑ e : ↥S → Fin (i + 1), if (∑ π : ↥S, (e π).val * π.1.natDegree) = i then (1 : ℂ) else 0 := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    set k : ℕ := ∑ π : ↥S, (e π).val * π.1.natDegree
    have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hterm : ∀ m : Fin K,
        (K : ℂ)⁻¹ * ((z m)⁻¹ ^ i * (z m) ^ k) =
          (ρ : ℂ) ^ ((k : ℤ) - (i : ℤ)) *
            ((K : ℂ)⁻¹ *
              Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * ((k : ℂ) - (i : ℂ))) / (K : ℂ))) := fun m => by
      dsimp only [z]
      rw [inv_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_inv,
        ← Complex.exp_neg]
      have h1 : (ρ : ℂ) ^ i = (ρ : ℂ) ^ (i : ℤ) := (zpow_natCast _ _).symm
      have h2 : (ρ : ℂ) ^ k = (ρ : ℂ) ^ (k : ℤ) := (zpow_natCast _ _).symm
      rw [h1, h2, ← zpow_neg]
      calc
        (K : ℂ)⁻¹ * ((ρ : ℂ) ^ (-(i : ℤ)) *
            Complex.exp (-((i : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ)))) *
            ((ρ : ℂ) ^ (k : ℤ) *
              Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ)))))
          = ((ρ : ℂ) ^ (k : ℤ) * (ρ : ℂ) ^ (-(i : ℤ))) *
              ((K : ℂ)⁻¹ * (Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))) *
               Complex.exp (-((i : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ)))))) := by ring
        _ = (ρ : ℂ) ^ ((k : ℤ) - (i : ℤ)) *
              ((K : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * ((k : ℂ) - (i : ℂ))) / (K : ℂ))) := by
            rw [← zpow_add₀ hρne, ← sub_eq_add_neg, ← Complex.exp_add]
            congr 3; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [discrete_fourier_orth hKpos k i (hdeg_sum_le e) hi_lt]
    by_cases hki : k = i <;> simp [hki]
  rw [hRHS, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let Eset := (Finset.univ : Finset (↥S → Fin (i + 1))).filter
    (fun e => (∑ π : ↥S, (e π).val * π.1.natDegree) = i)
  let Mset := (Finset.univ : Finset (OddTwin.M F i)).filter (fun s => AsymmetricRough.factorSet s.val ⊆ S)
  have hsm_eq : smoothCount (F := F) D i = Mset.card := by
    unfold smoothCount
    congr 1; ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, S]
    constructor
    · intro h p hp
      have hpi := (AsymmetricRough.mem_factorSet s.2.1.ne_zero).mp hp
      exact (AsymmetricRough.mem_factorSet hD).mpr ⟨hpi.1, hpi.2.1, h.2 p hp⟩
    · intro h
      exact ⟨s.2.1, fun p hp => ((AsymmetricRough.mem_factorSet hD).mp (h hp)).2.2⟩
  rw [hsm_eq]
  change Mset.card = Eset.card
  refine Finset.card_bij
    (fun s hs => fun π : ↥S =>
      ⟨(normalizedFactors s.val).count π.1, by
        have hle : (normalizedFactors s.val).count π.1 * π.1.natDegree ≤ s.val.natDegree := by
          have hEq := natDegree_eq_sum_count_mul_natDegree (fun p hp => hS p hp) s.2.1
            (Finset.mem_filter.mp hs).2
          rw [hEq]
          exact Finset.single_le_sum (f := fun p => (normalizedFactors s.val).count p * p.natDegree)
            (fun _ _ => Nat.zero_le _) π.2
        have hpdeg := (hS π.1 π.2).2.natDegree_pos
        have h1 : (normalizedFactors s.val).count π.1 ≤ (normalizedFactors s.val).count π.1 * π.1.natDegree :=
          Nat.le_mul_of_pos_right _ hpdeg
        rw [s.2.2] at hle; omega⟩)
    ?_ ?_ ?_
  · intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.sum_coe_sort S (fun π => (normalizedFactors s.val).count π * π.natDegree)]
    have hEq := natDegree_eq_sum_count_mul_natDegree (fun p hp => hS p hp) s.2.1
      (Finset.mem_filter.mp hs).2
    exact hEq.symm.trans s.2.2
  · intro s₁ hs₁ s₂ hs₂ hEq
    apply Subtype.ext
    have h1 := eq_prod_prime_pow_of_subset (fun p hp => hS p hp) s₁.2.1 (Finset.mem_filter.mp hs₁).2
    have h2 := eq_prod_prime_pow_of_subset (fun p hp => hS p hp) s₂.2.1 (Finset.mem_filter.mp hs₂).2
    rw [← h1, ← h2]
    refine Finset.prod_congr rfl fun π hπ => ?_
    have := congrArg Fin.val (congrFun hEq ⟨π, hπ⟩)
    simp only at this
    rw [this]
  · intro e he
    let f : F[X] := ∏ π : ↥S, π.1 ^ (e π).val
    let ef : F[X] → ℕ := fun π => if h : π ∈ S then (e ⟨π, h⟩).val else 0
    have hf_eq : f = ∏ π ∈ S, π ^ ef π := by
      dsimp only [f, ef]
      rw [← Finset.prod_coe_sort S (fun π => π ^ (if h : π ∈ S then (e ⟨π, h⟩).val else 0))]
      exact Finset.prod_congr rfl fun π _ => by simp [π.2]
    obtain ⟨hfm, hfc⟩ := normalizedFactors_prod_prime_pow_count (fun p hp => hS p hp) ef
    rw [← hf_eq] at hfm hfc
    have hfdeg : f.natDegree = i := by
      rw [hf_eq, natDegree_prod_of_monic S _ (fun π hπ => (hS π hπ).1.pow _)]
      have hsum_eq : (∑ π ∈ S, (π ^ ef π).natDegree) = ∑ π : ↥S, (e π).val * π.1.natDegree := by
        rw [← Finset.sum_coe_sort S (fun π => (π ^ ef π).natDegree)]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [natDegree_pow]; simp [ef, π.2]
      rw [hsum_eq]
      exact (Finset.mem_filter.mp he).2
    have hfsub : AsymmetricRough.factorSet f ⊆ S := by
      intro π hπ
      have hcpos : 0 < (normalizedFactors f).count π := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hπ)
      rw [hfc π] at hcpos
      by_contra hnot
      simp [hnot] at hcpos
    refine ⟨⟨f, hfm, hfdeg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfsub⟩, ?_⟩
    funext π
    apply Fin.ext
    simp only [hfc π.1, ite_eq_left π.2, ef, dite_eq_left π.2]

/-- Elementary geometric truncation bound: for `‖z‖ ≤ ρ < 1` and `d ≥ 1`,
`‖∑ e ∈ range (i + 1), z ^ (e * d)‖ ≤ 2 / (1 - ρ)`. -/
theorem norm_geom_trunc_le {z : ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hz : ‖z‖ ≤ ρ)
    (i : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ‖∑ e ∈ range (i + 1), z ^ (e * d)‖ ≤ 2 / (1 - ρ) := by
  have hzd : ‖z ^ d‖ ≤ ρ := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz d).trans (pow_le_of_le_one hρ0 hρ1.le (by omega))
  have hne : z ^ d ≠ 1 := fun h => by
    have : ‖z ^ d‖ = 1 := by rw [h, norm_one]
    linarith
  have hrew : (∑ e ∈ range (i + 1), z ^ (e * d)) = ∑ e ∈ range (i + 1), (z ^ d) ^ e :=
    Finset.sum_congr rfl fun e _ => by rw [mul_comm, pow_mul]
  rw [hrew, geom_sum_eq hne, norm_div]
  have hnum : ‖(z ^ d) ^ (i + 1) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    have : ‖z ^ d‖ ^ (i + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hzd.trans hρ1.le)
    linarith
  have hden : 1 - ρ ≤ ‖z ^ d - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z ^ d)
    rw [norm_one, norm_sub_rev] at this
    linarith
  exact div_le_div₀ (by norm_num) hnum (by linarith) hden

/-- Radius parameter `ρ(a) = 1 - 1 / max 2 (log (a + 2))` and circle radius `r₀(a) = 20 * max 2 (log (a + 2))`. -/
def reflRho (a : ℕ) : ℝ := 1 - (max 2 (Real.log ((a : ℝ) + 2)))⁻¹
def reflR0 (a : ℕ) : ℝ := 20 * max 2 (Real.log ((a : ℝ) + 2))

theorem reflRho_bounds (a : ℕ) : (1 / 2 : ℝ) ≤ reflRho a ∧ reflRho a < 1 := by
  have hm : (2 : ℝ) ≤ max 2 (Real.log ((a : ℝ) + 2)) := le_max_left _ _
  have hinv_le : (max 2 (Real.log ((a : ℝ) + 2)))⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hm
  have hinv_pos : 0 < (max 2 (Real.log ((a : ℝ) + 2)))⁻¹ := inv_pos.mpr (by linarith)
  unfold reflRho
  exact ⟨by linarith, by linarith⟩

theorem norm_geom_trunc_reflRho_le {z : ℂ} {a i d : ℕ} (hd : 1 ≤ d) (hz : ‖z‖ ≤ reflRho a) :
    ‖∑ e ∈ range (i + 1), z ^ (e * d)‖ ≤ reflR0 a / 10 := by
  have ⟨hlo, hhi⟩ := reflRho_bounds a
  have h := norm_geom_trunc_le (by linarith) hhi hz i hd
  have h1sub : 1 - reflRho a = (max 2 (Real.log ((a : ℝ) + 2)))⁻¹ := by unfold reflRho; ring
  rw [h1sub, div_inv_eq_mul] at h
  refine h.trans_eq ?_
  unfold reflR0; ring

/-- Subexponential bound `(reflRho a)⁻¹ ^ i ≤ C * q^(ε * a)` for ALL `a, i : ℕ` with `i ≤ a`. -/
theorem reflRho_inv_pow_le {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a i : ℕ, i ≤ a → (reflRho a)⁻¹ ^ i ≤ C * q ^ (ε * (a : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let A : ℕ := Nat.ceil (Real.exp (2 / (ε * Real.log q)))
  refine ⟨(2 : ℝ) ^ A, by positivity, fun a i hia => ?_⟩
  have ⟨hlo, hhi⟩ := reflRho_bounds a
  by_cases ha : a ≤ A
  · have h1 : (reflRho a)⁻¹ ≤ 2 := by
      have : (reflRho a)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlo
      norm_num at this; exact this
    have h2 : (reflRho a)⁻¹ ^ i ≤ (2 : ℝ) ^ A :=
      (pow_le_pow_left₀ (by positivity) h1 i).trans (pow_le_pow_right₀ (by norm_num) (hia.trans ha))
    have h3 : (1 : ℝ) ≤ q ^ (ε * (a : ℝ)) := Real.one_le_rpow hq.le (by positivity)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) A]
  · have hAa : A ≤ a := by omega
    have hexp_le : Real.exp (2 / (ε * Real.log q)) ≤ (a : ℝ) + 2 :=
      (Nat.le_ceil _).trans (by exact_mod_cast (hAa.trans (Nat.le_add_right a 2)))
    have hlog_ge : 2 / (ε * Real.log q) ≤ Real.log ((a : ℝ) + 2) := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h
    have hm_ge : 2 / (ε * Real.log q) ≤ max 2 (Real.log ((a : ℝ) + 2)) :=
      hlog_ge.trans (le_max_right _ _)
    set t : ℝ := (max 2 (Real.log ((a : ℝ) + 2)))⁻¹
    have ht0 : 0 < t := inv_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    have ht_half : t ≤ 1 / 2 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
    have ht_le : 2 * t ≤ ε * Real.log q := by
      have h1 : t ≤ ε * Real.log q / 2 := by
        simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 2 / (ε * Real.log q)) hm_ge
      linarith
    have hinv_exp : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
      have hpos : 0 < 1 - t := by linarith
      rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
      have h1 : 1 - 2 * t ≤ Real.exp (-2 * t) := by linarith [Real.add_one_le_exp (-2 * t)]
      -- Wait: `1 - 2t ≤ 1 - t` is backwards! Use `1 + 2t ≤ exp(2t)` and `(1-t)(1+2t) = 1 + t - 2t² ≥ 1` for `t ≤ 1/2`!
      have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
      have h3 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
      have h4 : 1 ≤ (1 - t) * Real.exp (2 * t) := h2.trans (mul_le_mul_of_nonneg_left h3 hpos.le)
      calc
        Real.exp (-(2 * t)) = (Real.exp (2 * t))⁻¹ := Real.exp_neg (2 * t)
        _ ≤ 1 - t := (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have hrho_eq : reflRho a = 1 - t := rfl
    calc
      (reflRho a)⁻¹ ^ i ≤ (Real.exp (2 * t)) ^ i :=
        pow_le_pow_left₀ (by positivity) (hrho_eq ▸ hinv_exp) i
      _ = Real.exp ((i : ℝ) * (2 * t)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((a : ℝ) * (ε * Real.log q)) := by
        refine Real.exp_le_exp.mpr ?_
        have hiaR : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast hia
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
      _ = q ^ (ε * (a : ℝ)) := by rw [Real.rpow_def_of_pos hq0]; ring_nf
      _ ≤ (2 : ℝ) ^ A * q ^ (ε * (a : ℝ)) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hq0.le _) (one_le_pow₀ (by norm_num))

/-- Elementary subexponential bound `(reflR0 a) ^ (factorSet f).card ≤ C * q^(ε * a)` for ALL
`a : ℕ` and ALL nonzero `f : F[X]` with `f.natDegree ≤ a`. -/
theorem reflR0_pow_omega_le {F : Type*} [Field F] [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (f : F[X]), f ≠ 0 → f.natDegree ≤ a →
      (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤
        C * (Fintype.card F : ℝ) ^ (ε * (a : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := by positivity
  -- Use `M_K : (log x)^K / x → 0`, or even simpler: `x^(1/2)`!
  -- Wait: `q^(D-1) ≤ q * r₀^(1/ε₁)`, so `2 * q^(D-1) * log r₀ ≤ 2 * q * r₀^(1/ε₁ + 1) ≤ ε₁ * log q * a`
  -- using `(2 * q / (ε₁ * log q)) * (20 * log(a+2))^m ≤ a`, proved via `log u ≤ u / m`!
  let m : ℕ := Nat.ceil (1 / ε₁) + 1
  have hm_ge : 1 / ε₁ ≤ (m : ℝ) - 1 := by
    have := Nat.le_ceil (1 / ε₁); dsimp only [m]; push_cast; linarith
  have hm_pos : 0 < m := Nat.succ_pos _
  let K : ℝ := 2 * q / (ε₁ * Real.log q) * (40 : ℝ) ^ m * (2 * (m : ℝ)) ^ m
  have hKpos : 0 < K := by positivity
  -- For any `x ≥ 1`, `log x = 2m * log (x^(1/(2m))) ≤ 2m * x^(1/(2m))`, so `(log x)^m ≤ (2m)^m * sqrt x`.
  have hlog_pow_le : ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ m ≤ (2 * (m : ℝ)) ^ m * Real.sqrt x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 : Real.log (x ^ (2 * (m : ℝ))⁻¹) ≤ x ^ (2 * (m : ℝ))⁻¹ := by
      have hp : 0 < x ^ (2 * (m : ℝ))⁻¹ := Real.rpow_pos_of_pos hx0 _
      linarith [Real.log_le_sub_one_of_pos hp]
    rw [Real.log_rpow hx0] at h1
    have h2 : Real.log x ≤ (2 * (m : ℝ)) * x ^ (2 * (m : ℝ))⁻¹ := by
      have hm2 : 0 < 2 * (m : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left h1 hm2.le
      have hcancel : (2 * (m : ℝ)) * ((2 * (m : ℝ))⁻¹ * Real.log x) = Real.log x := by
        field_simp [hm2.ne']
      linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have h3 : (Real.log x) ^ m ≤ ((2 * (m : ℝ)) * x ^ (2 * (m : ℝ))⁻¹) ^ m :=
      pow_le_pow_left₀ hlog_nn h2 m
    refine h3.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (x ^ (2 * (m : ℝ))⁻¹) m, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    congr 2; have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hmne]
  let A : ℕ := max 4 (Nat.ceil (2 * K ^ 2))
  let CA : ℝ := (reflR0 A) ^ A
  have hr0_ge1 : ∀ a : ℕ, 1 ≤ reflR0 a := fun a => by
    unfold reflR0; linarith [le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2))]
  have hCA_ge1 : 1 ≤ CA := one_le_pow₀ (hr0_ge1 A)
  refine ⟨CA, by linarith, fun a f hf hdeg => ?_⟩
  by_cases ha : a ≤ A
  · have hω : (AsymmetricRough.factorSet f).card ≤ a := by
      calc
        (AsymmetricRough.factorSet f).card
          ≤ ∑ p ∈ AsymmetricRough.factorSet f, p.natDegree := by
            rw [Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum fun p hp => ((AsymmetricRough.mem_factorSet hf).mp hp).1.natDegree_pos
        _ ≤ f.natDegree := by
            have hS : ∀ p ∈ AsymmetricRough.factorSet f, p.Monic ∧ Irreducible p := fun p hp =>
              let h := (AsymmetricRough.mem_factorSet hf).mp hp; ⟨h.2.1, h.1⟩
            have hsub : AsymmetricRough.factorSet (normalize f) ⊆ AsymmetricRough.factorSet f := by
              intro p hp; show p ∈ (normalizedFactors f).toFinset
              rw [← (nf_and_deg_normalize hf).1]; exact hp
            have hEq := natDegree_eq_sum_count_mul_natDegree hS (Polynomial.monic_normalize hf) hsub
            rw [(nf_and_deg_normalize hf).2, (nf_and_deg_normalize hf).1] at hEq
            rw [hEq]
            exact Finset.sum_le_sum fun p hp =>
              Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp))
        _ ≤ a := hdeg
    have hr0_mono : reflR0 a ≤ reflR0 A := by
      unfold reflR0
      gcongr
    have hpow : (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤ CA :=
      (pow_le_pow_left₀ (by linarith [hr0_ge1 a]) hr0_mono _).trans
        (pow_le_pow_right₀ (hr0_ge1 A) (hω.trans ha))
    exact hpow.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hq1.le (by positivity)))
  · have hAa : A ≤ a := by omega
    have ha4 : 4 ≤ a := (le_max_left _ _).trans hAa
    have hlog_ge1 : 1 ≤ Real.log ((a : ℝ) + 2) := by
      have he1 : Real.exp 1 ≤ (a : ℝ) + 2 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have haR : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
        linarith
      have := Real.log_le_log (Real.exp_pos 1) he1; rwa [Real.log_exp] at this
    set L : ℝ := max 2 (Real.log ((a : ℝ) + 2))
    have hL_le : L ≤ 2 * Real.log ((a : ℝ) + 2) := max_le (by linarith) (by linarith)
    set r0 : ℝ := reflR0 a
    have hr0_eq : r0 = 20 * L := rfl
    have hr0_ge40 : 40 ≤ r0 := by unfold r0 reflR0; linarith [le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2))]
    let D : ℕ := Nat.ceil (Real.log r0 / (ε₁ * Real.log q)) + 1
    have hD_pos : 0 < D := Nat.succ_pos _
    have hr0_le_qD : r0 ≤ q ^ (ε₁ * (D : ℝ)) := by
      have hα : 0 < ε₁ * Real.log q := mul_pos hε₁ hlogq
      have hc : Real.log r0 / (ε₁ * Real.log q) ≤ (D : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have h1 : Real.log r0 ≤ ε₁ * Real.log q * (D : ℝ) := by
        have := (div_le_iff₀ hα).mp hc; linarith
      calc
        r0 = Real.exp (Real.log r0) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (ε₁ * Real.log q * (D : ℝ)) := Real.exp_le_exp.mpr h1
        _ = q ^ (ε₁ * (D : ℝ)) := by rw [Real.rpow_def_of_pos hq0]; congr 1; ring
    let S := AsymmetricRough.factorSet f
    let Ssmall := S.filter fun p => p.natDegree < D
    let Sbig := S.filter fun p => ¬ p.natDegree < D
    have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
      let h := (AsymmetricRough.mem_factorSet hf).mp hp; ⟨h.2.1, h.1⟩
    have hpart : S.card = Ssmall.card + Sbig.card := by
      have := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S (fun p => p.natDegree < D))
      rw [Finset.filter_union_filter_not_eq] at this
      exact this
    have hbig : r0 ^ Sbig.card ≤ q ^ (ε₁ * (a : ℝ)) := by
      calc
        r0 ^ Sbig.card = ∏ _p ∈ Sbig, r0 := by simp
        _ ≤ ∏ p ∈ Sbig, q ^ (ε₁ * (p.natDegree : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun p hp => ?_
            have hpD : D ≤ p.natDegree := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
            exact hr0_le_qD.trans (Real.rpow_le_rpow_of_exponent_le hq1.le
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hpD) hε₁.le))
        _ = q ^ (ε₁ * ((∑ p ∈ Sbig, p.natDegree : ℕ) : ℝ)) := by
            rw [← Real.rpow_sum_of_pos hq0, ← Finset.mul_sum, ← Nat.cast_sum]
        _ ≤ q ^ (ε₁ * (a : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hq1.le (mul_le_mul_of_nonneg_left ?_ hε₁.le)
            have hsum_le : (∑ p ∈ Sbig, p.natDegree) ≤ f.natDegree := by
              have hsub : AsymmetricRough.factorSet (normalize f) ⊆ S := by
                intro p hp; show p ∈ (normalizedFactors f).toFinset
                rw [← (nf_and_deg_normalize hf).1]; exact hp
              have hEq := natDegree_eq_sum_count_mul_natDegree hS (Polynomial.monic_normalize hf) hsub
              rw [(nf_and_deg_normalize hf).2, (nf_and_deg_normalize hf).1] at hEq
              rw [hEq]
              calc
                ∑ p ∈ Sbig, p.natDegree ≤ ∑ p ∈ S, p.natDegree :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                _ ≤ ∑ p ∈ S, (normalizedFactors f).count p * p.natDegree :=
                  Finset.sum_le_sum fun p hp =>
                    Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp))
            exact_mod_cast hsum_le.trans hdeg
    have hcard_small : (Ssmall.card : ℝ) ≤ 2 * q ^ (D - 1) := by
      have hsub : Ssmall ⊆ (Finset.Icc 1 (D - 1)).biUnion (fun d => (Finset.univ : Finset (M F d)).image Subtype.val) := by
        intro p hp
        have ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
        have ⟨hpm, hpi⟩ := hS p hpS
        refine Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hpi.natDegree_pos, by omega⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨⟨p, hpm, rfl⟩, Finset.mem_univ _, rfl⟩
      have hnat : Ssmall.card ≤ ∑ d ∈ Finset.Icc 1 (D - 1), (Fintype.card F) ^ d := by
        calc
          Ssmall.card ≤ ((Finset.Icc 1 (D - 1)).biUnion _).card := Finset.card_le_card hsub
          _ ≤ ∑ d ∈ Finset.Icc 1 (D - 1), ((Finset.univ : Finset (M F d)).image Subtype.val).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ d ∈ Finset.Icc 1 (D - 1), (Fintype.card F) ^ d :=
            Finset.sum_le_sum fun d _ => (Finset.card_image_le).trans_eq (by
              rw [Finset.card_univ, card_M])
      have hcast : (Ssmall.card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (D - 1), q ^ d := by
        simpa only [q, Nat.cast_sum, Nat.cast_pow] using (Nat.cast_le (α := ℝ).mpr hnat)
      have hgeom : (∑ d ∈ Finset.Icc 1 (D - 1), q ^ d) ≤ ∑ d ∈ range D, q ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hd).2; omega))
          (fun _ _ _ => by positivity)
      have hgs : (∑ d ∈ range D, q ^ d) = (q ^ D - 1) / (q - 1) := geom_sum_eq hq1.ne' D
      have hq2 : (2 : ℝ) ≤ q := by
        have h2 : 2 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
        exact Nat.cast_le (α := ℝ).mpr h2
      have hlast : (q ^ D - 1) / (q - 1) ≤ 2 * q ^ (D - 1) := by
        rw [div_le_iff₀ (by linarith)]
        have hpow : q ^ D = q * q ^ (D - 1) := by
          conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ']
        have : q ^ D ≤ 2 * (q - 1) * q ^ (D - 1) := by rw [hpow]; nlinarith [pow_nonneg hq0.le (D - 1)]
        linarith
      exact hcast.trans (hgeom.trans (hgs ▸ hlast))
    have hqD_le : q ^ (D - 1) ≤ q * r0 ^ (1 / ε₁) := by
      have hDsub : ((D - 1 : ℕ) : ℝ) < Real.log r0 / (ε₁ * Real.log q) + 1 := by
        have h1 : D - 1 = Nat.ceil (Real.log r0 / (ε₁ * Real.log q)) := rfl
        rw [h1]
        exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) (mul_pos hε₁ hlogq).le)
      calc
        q ^ (D - 1) = q ^ ((D - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ q ^ (Real.log r0 / (ε₁ * Real.log q) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le hDsub.le
        _ = q * q ^ (Real.log r0 / (ε₁ * Real.log q)) := by rw [Real.rpow_add hq0, Real.rpow_one, mul_comm]
        _ = q * r0 ^ (1 / ε₁) := by
          congr 1
          rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos (by linarith : 0 < r0)]
          congr 1; field_simp [hlogq.ne', hε₁.ne']
    have hsmall : r0 ^ Ssmall.card ≤ q ^ (ε₁ * (a : ℝ)) := by
      have hlog_r0_le : Real.log r0 ≤ r0 := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < r0)]
      have hlog_prod : (Ssmall.card : ℝ) * Real.log r0 ≤ ε₁ * Real.log q * (a : ℝ) := by
        have h1 : (Ssmall.card : ℝ) * Real.log r0 ≤ (2 * q) * (r0 ^ (1 / ε₁) * r0) := by
          calc
            (Ssmall.card : ℝ) * Real.log r0
              ≤ (2 * q ^ (D - 1)) * Real.log r0 := mul_le_mul_of_nonneg_right hcard_small (Real.log_nonneg (by linarith))
            _ ≤ (2 * (q * r0 ^ (1 / ε₁))) * r0 := mul_le_mul (by linarith) hlog_r0_le (Real.log_nonneg (by linarith)) (by positivity)
            _ = (2 * q) * (r0 ^ (1 / ε₁) * r0) := by ring
        have h2 : r0 ^ (1 / ε₁) * r0 ≤ r0 ^ m := by
          rw [← Real.rpow_add_one (by linarith : r0 ≠ 0), ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h3 : r0 ^ m ≤ (40 : ℝ) ^ m * (2 * (m : ℝ)) ^ m * Real.sqrt ((a : ℝ) + 2) := by
          have hr_le : r0 ≤ 40 * Real.log ((a : ℝ) + 2) := by rw [hr0_eq]; linarith
          calc
            r0 ^ m ≤ (40 * Real.log ((a : ℝ) + 2)) ^ m := pow_le_pow_left₀ (by linarith) hr_le m
            _ = (40 : ℝ) ^ m * (Real.log ((a : ℝ) + 2)) ^ m := mul_pow _ _ _
            _ ≤ (40 : ℝ) ^ m * ((2 * (m : ℝ)) ^ m * Real.sqrt ((a : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left (hlog_pow_le ((a : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) a])) (by positivity)
            _ = (40 : ℝ) ^ m * (2 * (m : ℝ)) ^ m * Real.sqrt ((a : ℝ) + 2) := by ring
        have hsqrt_le : K * Real.sqrt ((a : ℝ) + 2) ≤ (a : ℝ) := by
          have ha_ge : 2 * K ^ 2 ≤ (a : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 (Nat.ceil (2 * K ^ 2))).trans hAa)
          have hsq : (K * Real.sqrt ((a : ℝ) + 2)) ^ 2 ≤ (a : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have ha4R : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
            nlinarith
          nlinarith [mul_nonneg hKpos.le (Real.sqrt_nonneg ((a : ℝ) + 2)), Nat.cast_nonneg (α := ℝ) a]
        have hα : 0 < ε₁ * Real.log q := mul_pos hε₁ hlogq
        have hdiv_le : (2 * q) * (r0 ^ (1 / ε₁) * r0) ≤ ε₁ * Real.log q * (a : ℝ) := by
          calc
            (2 * q) * (r0 ^ (1 / ε₁) * r0)
              ≤ (2 * q) * r0 ^ m := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ (2 * q) * ((40 : ℝ) ^ m * (2 * (m : ℝ)) ^ m * Real.sqrt ((a : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = (ε₁ * Real.log q) * (K * Real.sqrt ((a : ℝ) + 2)) := by
              dsimp only [K]; field_simp [hα.ne']
            _ ≤ (ε₁ * Real.log q) * (a : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le hα.le
        exact h1.trans hdiv_le
      calc
        r0 ^ Ssmall.card = Real.exp ((Ssmall.card : ℝ) * Real.log r0) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < r0)]; ring_nf
        _ ≤ Real.exp (ε₁ * Real.log q * (a : ℝ)) := Real.exp_le_exp.mpr hlog_prod
        _ = q ^ (ε₁ * (a : ℝ)) := by rw [Real.rpow_def_of_pos hq0]; ring_nf
    rw [hpart, pow_add]
    calc
      r0 ^ Ssmall.card * r0 ^ Sbig.card ≤ q ^ (ε₁ * (a : ℝ)) * q ^ (ε₁ * (a : ℝ)) :=
        mul_le_mul hsmall hbig (by positivity) (by positivity)
      _ = q ^ (ε * (a : ℝ)) := by
        rw [← Real.rpow_add hq0]; congr 1; dsimp only [ε₁]; ring
      _ ≤ CA * q ^ (ε * (a : ℝ)) := le_mul_of_one_le_left (Real.rpow_nonneg hq0.le _) hCA_ge1

/-! ### 1.2 Discrete 6th-Root-of-Unity Independent Probability Decoupling -/

/-- Primitive 6th root of unity `ζ_m = exp(2πi m / 6)`. -/
def sixthRoot (m : Fin 6) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / 6)

theorem norm_sixthRoot (m : Fin 6) : ‖sixthRoot m‖ = 1 := by
  unfold sixthRoot
  have h : 2 * Real.pi * Complex.I * (m.val : ℂ) / 6 = ((2 * Real.pi * m.val / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem sixthRoot_inv_eq_conj (m : Fin 6) : (sixthRoot m)⁻¹ = conj (sixthRoot m) := by
  have h1 : sixthRoot m * conj (sixthRoot m) = 1 := by
    rw [Complex.mul_conj', norm_sixthRoot]; norm_num
  exact eq_inv_of_mul_eq_one_right h1 |>.symm

theorem sum_sixthRoot_pow_int (k : ℤ) :
    (∑ m : Fin 6, (sixthRoot m) ^ k) = if (6 : ℤ) ∣ k then 6 else 0 := by
  by_cases hd : (6 : ℤ) ∣ k
  · rw [ite_eq_left hd]
    obtain ⟨n, rfl⟩ := hd
    have hterm : ∀ m : Fin 6, (sixthRoot m) ^ (6 * n : ℤ) = 1 := fun m => by
      unfold sixthRoot
      rw [← Complex.exp_int_mul]
      have hEq : ((6 * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / 6) =
          ((n * (m.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      have hexp1 := Complex.exp_int_mul_two_pi_mul_I (n * (m.val : ℤ))
      rw [hEq, hexp1]
    simp [hterm]
  · rw [ite_eq_right hd]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 6)
    have hω_pow : ∀ m : Fin 6, (sixthRoot m) ^ k = ω ^ m.val := fun m => by
      unfold sixthRoot; dsimp only [ω]
      rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]; congr 1; ring
    have hω6 : ω ^ 6 = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hEq : ((6 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / 6) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEq : (k : ℂ) / 6 = (n : ℂ) := mul_left_cancel₀ h2piI (by
        calc
          2 * Real.pi * Complex.I * ((k : ℂ) / 6)
            = 2 * Real.pi * Complex.I * (k : ℂ) / 6 := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring)
      have hEqZ : k = 6 * n := by
        have : (k : ℂ) = 6 * (n : ℂ) := by
          have := (div_eq_iff (by norm_num : (6 : ℂ) ≠ 0)).mp hEq; linear_combination this
        exact_mod_cast this
      exact hd ⟨n, hEqZ⟩
    have hsum : (∑ m : Fin 6, (sixthRoot m) ^ k) = ∑ m ∈ range 6, ω ^ m := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => hω_pow m
    rw [hsum, geom_sum_eq hωne, hω6, sub_self, zero_div]

/-- Nonnegative probability weights on `Fin 6`: `p(m) = (1 + 2 Re((w/r₀) ζ_m⁻¹)) / 6`. -/
def sixthProb (r₀ : ℝ) (w : ℂ) (m : Fin 6) : ℝ :=
  (1 + 2 * ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹).re) / 6

theorem sixthProb_nonneg {r₀ : ℝ} {w : ℂ} (hr₀ : 0 < r₀) (hw : ‖w‖ ≤ r₀ / 2) (m : Fin 6) :
    0 ≤ sixthProb r₀ w m := by
  unfold sixthProb
  have hnorm : ‖(w / (r₀ : ℂ)) * (sixthRoot m)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀.le, norm_inv,
      norm_sixthRoot, inv_one, mul_one]
    exact (div_le_iff₀ hr₀).mpr (by linarith)
  have hre : -((1 : ℝ) / 2) ≤ ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹).re := by
    have := Complex.abs_re_le_norm ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹)
    rw [abs_le] at this; linarith
  linarith

theorem sum_sixthProb_eq_one (r₀ : ℝ) (w : ℂ) :
    (∑ m : Fin 6, sixthProb r₀ w m) = 1 := by
  have hc : ((∑ m : Fin 6, sixthProb r₀ w m : ℝ) : ℂ) = 1 := by
    push_cast
    unfold sixthProb
    have hre : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + conj z := fun z => by
      exact_mod_cast (Complex.add_conj z).symm
    have hterm : ∀ m : Fin 6,
        (((1 + 2 * ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹).re) / 6 : ℝ) : ℂ) =
          (1 + (w / (r₀ : ℂ)) * (sixthRoot m) ^ (-1 : ℤ) +
            conj (w / (r₀ : ℂ)) * (sixthRoot m) ^ (1 : ℤ)) / 6 := fun m => by
      have hadd := hre ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹)
      have hc : conj ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹) = conj (w / (r₀ : ℂ)) * sixthRoot m := by
        rw [map_mul, sixthRoot_inv_eq_conj m, Complex.conj_conj]
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, hadd, hc,
        zpow_neg_one, zpow_one]
      norm_num; ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_sixthRoot_pow_int (-1), sum_sixthRoot_pow_int 1]
    norm_num
  exact_mod_cast hc

/-- **Exact Moments of the Discrete 6th-Root-of-Unity Distribution**:
For `k ∈ {0, 1, 2, 3, 4}`, `E[(r₀ ζ_m)^k] = 1` (`k=0`), `w` (`k=1`), and `0` (`k=2,3,4`). -/
theorem sixthProb_moment_eq {r₀ : ℝ} (hr₀ : 0 < r₀) (w : ℂ) {k : ℕ} (hk : k ≤ 4) :
    (∑ m : Fin 6, (sixthProb r₀ w m : ℂ) * ((r₀ : ℂ) * sixthRoot m) ^ k) =
      if k = 0 then 1 else if k = 1 then w else 0 := by
  have hr₀ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hre : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + conj z := fun z => by
    exact_mod_cast (Complex.add_conj z).symm
  have hterm : ∀ m : Fin 6,
      (sixthProb r₀ w m : ℂ) * ((r₀ : ℂ) * sixthRoot m) ^ k =
        (r₀ : ℂ) ^ k / 6 *
          ((sixthRoot m) ^ (k : ℤ) +
            (w / (r₀ : ℂ)) * (sixthRoot m) ^ ((k : ℤ) - 1) +
            conj (w / (r₀ : ℂ)) * (sixthRoot m) ^ ((k : ℤ) + 1)) := fun m => by
    unfold sixthProb
    have hadd := hre ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹)
    have hc : conj ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹) = conj (w / (r₀ : ℂ)) * sixthRoot m := by
      rw [map_mul, sixthRoot_inv_eq_conj m, Complex.conj_conj]
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, hadd, hc, mul_pow]
    have h1 : (sixthRoot m)⁻¹ * (sixthRoot m) ^ k = (sixthRoot m) ^ ((k : ℤ) - 1) := by
      have hne : sixthRoot m ≠ 0 := Complex.exp_ne_zero _
      rw [← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hne]; congr 1
    have h2 : sixthRoot m * (sixthRoot m) ^ k = (sixthRoot m) ^ ((k : ℤ) + 1) := by
      have hne : sixthRoot m ≠ 0 := Complex.exp_ne_zero _
      rw [← zpow_natCast (sixthRoot m) k, ← zpow_one_add₀ hne, add_comm]
    have h3 : (sixthRoot m) ^ k = (sixthRoot m) ^ (k : ℤ) := (zpow_natCast _ _).symm
    calc
      (1 + ((w / (r₀ : ℂ)) * (sixthRoot m)⁻¹ + conj (w / (r₀ : ℂ)) * sixthRoot m)) / (6 : ℂ) *
          ((r₀ : ℂ) ^ k * (sixthRoot m) ^ k)
        = (r₀ : ℂ) ^ k / 6 *
            ((sixthRoot m) ^ k + (w / (r₀ : ℂ)) * ((sixthRoot m)⁻¹ * (sixthRoot m) ^ k) +
              conj (w / (r₀ : ℂ)) * (sixthRoot m * (sixthRoot m) ^ k)) := by ring
      _ = _ := by rw [h1, h2, h3]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_sixthRoot_pow_int (k : ℤ), sum_sixthRoot_pow_int ((k : ℤ) - 1),
    sum_sixthRoot_pow_int ((k : ℤ) + 1)]
  interval_cases k
  · norm_num [hr₀ne]
  · simp only [Nat.cast_one, sub_self, ite_true]
    norm_num [hr₀ne]; field_simp [hr₀ne]
  · simp only [Nat.cast_ofNat]; norm_num [hr₀ne]
  · simp only [Nat.cast_ofNat]; norm_num [hr₀ne]
  · simp only [Nat.cast_ofNat]; norm_num [hr₀ne]

/-- **Product Decoupling Identity over Any Finite Set `P` of Primes**:
For any four subsets `S₁, S₂, S₃, S₄ ⊆ P`, the independent 6th-root expectation of
`∏_{π ∈ S₁} ξ_π · ∏_{π ∈ S₂} ξ_π · ∏_{π ∈ S₃} ξ_π · ∏_{π ∈ S₄} ξ_π`
equals `∏_{π ∈ S₁ ∪ S₂ ∪ S₃ ∪ S₄} w π` if `S₁, S₂, S₃, S₄` are pairwise disjoint, and `0` otherwise. -/
theorem expect_prod_sixth_four {P : Type*} [Fintype P] [DecidableEq P]
    {r₀ : ℝ} (hr₀ : 0 < r₀) (w : P → ℂ) (S₁ S₂ S₃ S₄ : Finset P) :
    (∑ m : P → Fin 6,
        ((∏ π : P, sixthProb r₀ (w π) (m π) : ℝ) : ℂ) *
          ((∏ π ∈ S₁, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₂, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₃, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₄, ((r₀ : ℂ) * sixthRoot (m π))))) =
      if Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
          Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ then
        ∏ π ∈ S₁ ∪ S₂ ∪ S₃ ∪ S₄, w π
      else 0 := by
  let cnt (π : P) : ℕ :=
    (if π ∈ S₁ then 1 else 0) + (if π ∈ S₂ then 1 else 0) +
    (if π ∈ S₃ then 1 else 0) + (if π ∈ S₄ then 1 else 0)
  have hcnt_le : ∀ π : P, cnt π ≤ 4 := fun π => by
    dsimp only [cnt]; split_ifs <;> omega
  have hrew : ∀ m : P → Fin 6,
      ((∏ π : P, sixthProb r₀ (w π) (m π) : ℝ) : ℂ) *
          ((∏ π ∈ S₁, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₂, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₃, ((r₀ : ℂ) * sixthRoot (m π))) *
           (∏ π ∈ S₄, ((r₀ : ℂ) * sixthRoot (m π)))) =
        ∏ π : P, ((sixthProb r₀ (w π) (m π) : ℂ) * ((r₀ : ℂ) * sixthRoot (m π)) ^ cnt π) := fun m => by
    have hS : ∀ S : Finset P,
        (∏ π ∈ S, ((r₀ : ℂ) * sixthRoot (m π))) =
          ∏ π : P, ((r₀ : ℂ) * sixthRoot (m π)) ^ (if π ∈ S then 1 else 0) := fun S => by
      have hrew_p : (∏ π : P, ((r₀ : ℂ) * sixthRoot (m π)) ^ (if π ∈ S then 1 else 0)) =
          ∏ π ∈ (Finset.univ : Finset P).filter (· ∈ S), ((r₀ : ℂ) * sixthRoot (m π)) := by
        rw [Finset.prod_filter]
        exact Finset.prod_congr rfl fun π _ => by split_ifs <;> simp
      rw [hrew_p]
      congr 1; ext π; simp
    rw [hS S₁, hS S₂, hS S₃, hS S₄, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun π _ => ?_
    dsimp only [cnt]; simp only [pow_add]
  simp_rw [hrew]
  have hps := Fintype.prod_sum (fun (π : P) (m : Fin 6) =>
    (sixthProb r₀ (w π) m : ℂ) * ((r₀ : ℂ) * sixthRoot m) ^ cnt π)
  rw [← hps]
  have hfac : ∀ π : P,
      (∑ m : Fin 6, (sixthProb r₀ (w π) m : ℂ) * ((r₀ : ℂ) * sixthRoot m) ^ cnt π) =
        if cnt π = 0 then 1 else if cnt π = 1 then w π else 0 := fun π =>
    sixthProb_moment_eq hr₀ (w π) (hcnt_le π)
  simp_rw [hfac]
  have hdisj_iff :
      (Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
        Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄) ↔ ∀ π : P, cnt π ≤ 1 := by
    simp only [Finset.disjoint_left, cnt]
    constructor
    · rintro ⟨h12, h13, h14, h23, h24, h34⟩ π
      by_cases p1 : π ∈ S₁ <;> by_cases p2 : π ∈ S₂ <;> by_cases p3 : π ∈ S₃ <;> by_cases p4 : π ∈ S₄ <;>
        simp_all
    · intro hall
      refine ⟨fun π h1 h2 => ?_, fun π h1 h3 => ?_, fun π h1 h4 => ?_,
        fun π h2 h3 => ?_, fun π h2 h4 => ?_, fun π h3 h4 => ?_⟩ <;>
        (have hle := hall π; by_cases p1 : π ∈ S₁ <;> by_cases p2 : π ∈ S₂ <;> by_cases p3 : π ∈ S₃ <;> by_cases p4 : π ∈ S₄ <;> simp_all)
  by_cases hd : Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
      Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄
  · rw [ite_eq_left hd]
    have hall := hdisj_iff.mp hd
    have hprod_eq : (∏ π : P, if cnt π = 0 then (1 : ℂ) else if cnt π = 1 then w π else 0) =
        ∏ π ∈ (Finset.univ : Finset P).filter (fun π => cnt π = 1), w π := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun π _ => ?_
      have hc := hall π
      by_cases h0 : cnt π = 0
      · simp [h0]
      · have h1 : cnt π = 1 := by omega
        simp [h1]
    rw [hprod_eq]
    congr 1; ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hbool : ∀ a b c d : Bool,
        ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) ≤ 1) →
        (((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) = 1) ↔
          (((a = true ∨ b = true) ∨ c = true) ∨ d = true)) := by decide
    have hc := hall π
    have hb := hbool (decide (π ∈ S₁)) (decide (π ∈ S₂)) (decide (π ∈ S₃)) (decide (π ∈ S₄))
      (by simpa only [cnt, decide_eq_true_eq] using hc)
    simpa only [cnt, decide_eq_true_eq] using hb
  · rw [ite_eq_right hd]
    have ⟨π, hπ⟩ : ∃ π : P, 2 ≤ cnt π := by
      by_contra h; push Not at h
      exact hd (hdisj_iff.mpr fun π => Nat.lt_succ_iff.mp (h π))
    exact Finset.prod_eq_zero (Finset.mem_univ π) (by
      have h0 : cnt π ≠ 0 := by omega
      have h1 : cnt π ≠ 1 := by omega
      simp [h0, h1])

/-! ### 1.3 Divisor-Inversion Telescoping, Inclusion–Exclusion, Complement Reversal, and `F₀ Q` Orthogonalization -/

section TelescopingAndOrtho

variable {F : Type*} [Field F]

/-- Monic divisor count `d_k(X)` indexed by `k : ℤ` (`0` for `k < 0`). -/
def dAll [Fintype F] (X : F[X]) (k : ℤ) : ℕ :=
  if _h : 0 ≤ k then ((Finset.univ : Finset (M F k.toNat)).filter (fun g => g.val ∣ X)).card else 0

/-- Coprime monic divisor count `d_k^{(D)}(X)` indexed by `k : ℤ` (`0` for `k < 0`). -/
def dCoprime [Fintype F] (D X : F[X]) (k : ℤ) : ℕ :=
  if _h : 0 ≤ k then
    ((Finset.univ : Finset (M F k.toNat)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card
  else 0

/-- Summed Ramanujan difference `δ_ℓ(X) = q^{-ℓ} * ∑_{Q ∈ M F ℓ} c_Q(X)`. -/
def deltaEll [Fintype F] (X : F[X]) (ℓ : ℕ) : ℂ :=
  ((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
    ∑ Q : M F ℓ, ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ X),
      (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree

/-- **Exact Ramanujan Sum Telescoping over `r ∈ Icc L B`**:
`∑_{r ∈ Icc L B} q^{-r} ∑_{Q ∈ M_r, (Q, D)=1} c_Q(X) = ∑_{i ≤ B} q^{-i} B_i(D) (d_{B-i}^{(D)}(X) - d_{L-i-1}^{(D)}(X))`. -/
theorem sum_ramanujan_coprime_Icc_eq [Fintype F] {D : F[X]} (hD : D ≠ 0) (X : F[X])
    {L B : ℕ} (hLB : L ≤ B) :
    (∑ r ∈ Finset.Icc L B,
        ((Fintype.card F : ℂ) ^ r)⁻¹ *
          ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val D),
            ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ X),
              (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree) =
      ∑ i ∈ range (B + 1),
        ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
          ((dCoprime D X ((B : ℤ) - (i : ℤ)) : ℂ) -
           (dCoprime D X ((L : ℤ) - (i : ℤ) - 1) : ℂ)) := by
  have hqne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Rewrite each `r`-term as `∑_{i ∈ range (B+1)} q^{-i} B_i(D) (d_{r-i}^{(D)}(X) - d_{r-i-1}^{(D)}(X))`.
  have hr_eq : ∀ r ∈ Finset.Icc L B,
      ((Fintype.card F : ℂ) ^ r)⁻¹ *
          ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val D),
            ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ X),
              (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree =
        ∑ i ∈ range (B + 1),
          ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
            ((dCoprime D X ((r : ℤ) - (i : ℤ)) : ℂ) -
             (dCoprime D X ((r : ℤ) - (i : ℤ) - 1) : ℂ)) := by
    intro r hr
    have hrB : r ≤ B := (Finset.mem_Icc.mp hr).2
    rw [sum_M_ramanujan_divisors_coprime_eq_telescoped r hD X, Finset.mul_sum]
    have h1 :
        (∑ d ∈ range (r + 1),
            ((Fintype.card F : ℂ) ^ r)⁻¹ *
              ((Fintype.card F : ℂ) ^ d *
                (((Finset.univ : Finset (M F d)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card : ℂ) *
                radicalSmoothWeight (F := F) (R := ℂ) D (r - d))) =
          (∑ i ∈ range (r + 1),
              ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
                (dCoprime D X ((r : ℤ) - (i : ℤ)) : ℂ)) -
          (∑ i ∈ range (r + 1),
              ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
                (dCoprime D X ((r : ℤ) - (i : ℤ) - 1) : ℂ)) := by
      have hrew1 :
          (∑ d ∈ range (r + 1),
              ((Fintype.card F : ℂ) ^ r)⁻¹ *
                ((Fintype.card F : ℂ) ^ d *
                  (((Finset.univ : Finset (M F d)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card : ℂ) *
                  radicalSmoothWeight (F := F) (R := ℂ) D (r - d))) =
            (∑ d ∈ range (r + 1),
                ((Fintype.card F : ℂ) ^ (r - d))⁻¹ * (smoothCount (F := F) D (r - d) : ℂ) *
                  (dCoprime D X (d : ℤ) : ℂ)) -
            (∑ d ∈ range (r + 1),
                if r - d = 0 then (0 : ℂ) else
                  ((Fintype.card F : ℂ) ^ (r - d - 1))⁻¹ * (smoothCount (F := F) D (r - d - 1) : ℂ) *
                    (dCoprime D X (d : ℤ) : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hdc : dCoprime D X (d : ℤ) =
            ((Finset.univ : Finset (M F d)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card := by
          unfold dCoprime; simp
        rw [hdc]
        unfold radicalSmoothWeight
        have hpow : (Fintype.card F : ℂ) ^ r = (Fintype.card F : ℂ) ^ d * (Fintype.card F : ℂ) ^ (r - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdr]
        by_cases h0 : r - d = 0
        · simp only [h0, ite_true, sub_zero, pow_zero, inv_one, one_mul]
          rw [hpow, h0, pow_zero, mul_one]; field_simp [pow_ne_zero d hqne]
        · rw [ite_eq_right h0, ite_eq_right h0]
          have hpow2 : (Fintype.card F : ℂ) ^ (r - d) =
              (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (r - d - 1) := by
            rw [← pow_succ', show r - d - 1 + 1 = r - d by omega]
          rw [hpow, hpow2]
          field_simp [hqne, pow_ne_zero d hqne, pow_ne_zero (r - d - 1) hqne]
      rw [hrew1]
      congr 1
      · refine Finset.sum_nbij' (fun d => r - d) (fun i => r - i)
          (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
          (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
          (fun d hd => by have := Finset.mem_range.mp hd; omega)
          (fun i hi => by have := Finset.mem_range.mp hi; omega)
          (fun d hd => by
            have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            have hsubZ : (d : ℤ) = (r : ℤ) - ((r - d : ℕ) : ℤ) := by omega
            rw [hsubZ])
      · rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, ite_true, add_zero]
        rw [Finset.sum_range_succ]
        have hlast : dCoprime D X ((r : ℤ) - (r : ℤ) - 1) = 0 := by unfold dCoprime; simp
        rw [hlast, Nat.cast_zero, mul_zero, add_zero]
        cases r with
        | zero => simp
        | succ r' =>
          refine Finset.sum_nbij' (fun d => r' - d) (fun i => r' - i)
            (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
            (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
            (fun d hd => by have := Finset.mem_range.mp hd; omega)
            (fun i hi => by have := Finset.mem_range.mp hi; omega)
            (fun d hd => by
              have hdr : d ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              have hne : r' + 1 - d ≠ 0 := by omega
              have hsubZ : ((r' + 1 : ℕ) : ℤ) - ((r' - d : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
              rw [ite_eq_right hne, show r' + 1 - d - 1 = r' - d by omega, hsubZ])
    rw [h1, ← Finset.sum_sub_distrib]
    have hsub_eq :
        (∑ i ∈ range (r + 1),
            (((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
                (dCoprime D X ((r : ℤ) - (i : ℤ)) : ℂ) -
              ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
                (dCoprime D X ((r : ℤ) - (i : ℤ) - 1) : ℂ))) =
          ∑ i ∈ range (r + 1),
            ((Fintype.card F : ℂ) ^ i)⁻¹ * (smoothCount (F := F) D i : ℂ) *
              ((dCoprime D X ((r : ℤ) - (i : ℤ)) : ℂ) -
               (dCoprime D X ((r : ℤ) - (i : ℤ) - 1) : ℂ)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub_eq]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrB)) fun i _ hnot => ?_
    have hi_gt : r < i := by have := mt Finset.mem_range.mpr hnot; omega
    have h1' : dCoprime D X ((r : ℤ) - (i : ℤ)) = 0 := by
      unfold dCoprime; rw [dite_eq_right (by omega)]
    have h2' : dCoprime D X ((r : ℤ) - (i : ℤ) - 1) = 0 := by
      unfold dCoprime; rw [dite_eq_right (by omega)]
    simp [h1', h2']
  rw [Finset.sum_congr rfl hr_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  -- Telescope `∑_{r ∈ Icc L B} (f(r) - f(r-1)) = f(B) - f(L-1)`.
  let f : ℤ → ℂ := fun k => (dCoprime D X k : ℂ)
  have htele : ∀ n : ℕ, L ≤ n →
      (∑ r ∈ Finset.Icc L n, (f ((r : ℤ) - (i : ℤ)) - f ((r : ℤ) - (i : ℤ) - 1))) =
        f ((n : ℤ) - (i : ℤ)) - f ((L : ℤ) - (i : ℤ) - 1) := by
    intro n hLn
    induction n, hLn using Nat.le_induction with
    | base => simp
    | succ k hLk ih =>
      rw [show Finset.Icc L (k + 1) = insert (k + 1) (Finset.Icc L k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
      have : ((k + 1 : ℕ) : ℤ) - (i : ℤ) - 1 = (k : ℤ) - (i : ℤ) := by push_cast; ring
      rw [this]; ring
  exact htele B hLB

/-- **Exact Inclusion–Exclusion**: for `D ≠ 0`, `X ≠ 0`, `k : ℤ`,
`dCoprime D X k = ∑_{F ∈ sqfreeMonicDivisors (gcd D X)} μ(F) * dAll (X / F) (k - deg F)`. -/
theorem dCoprime_eq_sum_moebius_dAll [Fintype F] {D X : F[X]} (hD : D ≠ 0) (_hX : X ≠ 0) (k : ℤ) :
    (dCoprime D X k : ℂ) =
      ∑ E ∈ squarefreeMonicDivisors (EuclideanDomain.gcd D X),
        (moebius F E : ℂ) * (dAll (X / E) (k - (E.natDegree : ℤ)) : ℂ) := by
  let G := EuclideanDomain.gcd D X
  have hGne : G ≠ 0 := fun hz => hD (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left D X))
  by_cases hk : 0 ≤ k
  · have hLHS : (dCoprime D X k : ℂ) =
        ∑ g ∈ (Finset.univ : Finset (M F k.toNat)).filter (fun g => g.val ∣ X),
          ∑ E ∈ (squarefreeMonicDivisors G).filter (fun E => E ∣ g.val), (moebius F E : ℂ) := by
      unfold dCoprime
      rw [dite_eq_left hk, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [Finset.sum_filter (s := (Finset.univ : Finset (M F k.toNat)))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hgX : g.val ∣ X
      · rw [ite_eq_left hgX]
        have hcop_iff : IsCoprime g.val D ↔ IsCoprime g.val G := by
          constructor
          · intro h; obtain ⟨a, b, hab⟩ := h
            obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left D X
            exact ⟨a, b * c, by rw [hc] at hab; linear_combination hab⟩
          · intro h
            by_contra hnot
            obtain ⟨p, hpi, hpg, hpD⟩ := exists_irred_dvd_of_not_coprime hnot g.2.1.ne_zero
            have hpX : p ∣ X := hpg.trans hgX
            have hpG : p ∣ G := EuclideanDomain.dvd_gcd hpD hpX
            obtain ⟨a, b, hab⟩ := h
            have hpu : IsUnit p := isUnit_of_dvd_one (by
              rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hpg a) (dvd_mul_of_dvd_right hpG b))
            exact hpi.not_isUnit hpu
        have hinc :
            (∑ E ∈ (squarefreeMonicDivisors G).filter (fun E => E ∣ g.val), (moebius F E : ℂ)) =
              if IsCoprime g.val G then (1 : ℂ) else 0 := by
          have h := coprime_indicator_eq_sum_monicDivisors (R := ℂ) (Polynomial.monic_normalize hGne) g.val
          have hcop_n : IsCoprime g.val (normalize G) ↔ IsCoprime g.val G := by
            obtain ⟨u, hu⟩ := normalize_associated G
            constructor
            · rintro ⟨a, b, hab⟩
              exact ⟨a, b * ((u⁻¹ : F[X]ˣ) : F[X]), by
                have h1 : normalize G = G * ((u⁻¹ : F[X]ˣ) : F[X]) := by
                  calc normalize G = normalize G * ((u : F[X]) * ((u⁻¹ : F[X]ˣ) : F[X])) := by
                        rw [Units.mul_inv, mul_one]
                    _ = (normalize G * (u : F[X])) * ((u⁻¹ : F[X]ˣ) : F[X]) := by ring
                    _ = G * ((u⁻¹ : F[X]ˣ) : F[X]) := by rw [hu]
                rw [h1] at hab; linear_combination hab⟩
            · rintro ⟨a, b, hab⟩
              exact ⟨a, b * (u : F[X]), by rw [← hu] at hab; linear_combination hab⟩
          have hEq_set : (squarefreeMonicDivisors G).filter (fun E => E ∣ g.val) =
              (monicDivisors (normalize G)).filter (fun E => Squarefree E ∧ E ∣ g.val) := by
            ext d
            simp only [Finset.mem_filter, mem_monicDivisors_iff (Polynomial.monic_normalize hGne).ne_zero]
            constructor
            · rintro ⟨hd, hdg⟩
              obtain ⟨hdm, hdsq, hdG⟩ := (mem_sqfreeMonicDiv_iff hGne).mp hd
              exact ⟨⟨hdm, (normalize_associated G).dvd_iff_dvd_right.mpr hdG⟩, hdsq, hdg⟩
            · rintro ⟨⟨hdm, hdG⟩, hdsq, hdg⟩
              exact ⟨(mem_sqfreeMonicDiv_iff hGne).mpr
                ⟨hdm, hdsq, (normalize_associated G).dvd_iff_dvd_right.mp hdG⟩, hdg⟩
          rw [hEq_set]
          have hzero :
              (∑ d ∈ (monicDivisors (normalize G)).filter (fun d => d ∣ g.val), (moebius F d : ℂ)) =
                ∑ d ∈ (monicDivisors (normalize G)).filter (fun d => Squarefree d ∧ d ∣ g.val),
                  (moebius F d : ℂ) := by
            symm
            refine Finset.sum_subset (fun d hd => by
              simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2⟩) fun d hd hnot => ?_
            have hnsq : ¬ Squarefree d := fun hsq => hnot (by
              simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hsq, hd.2⟩)
            have hm0 : moebius F d = 0 := by
              unfold moebius; exact moebius_of_not_squarefree hnsq
            simp [hm0]
          rw [← hzero, Finset.sum_filter, ← h]
          exact ite_congr (propext (by rw [hcop_n, isCoprime_comm])) (fun _ => rfl) (fun _ => rfl)
        rw [hinc]
        by_cases hcp : IsCoprime g.val D
        · simp [hcp, hgX, hcop_iff.mp hcp]
        · simp [hcp, hgX, mt hcop_iff.mpr hcp]
      · rw [ite_eq_right hgX, ite_eq_right (fun h => hgX h.2)]
    rw [hLHS, Finset.sum_filter]
    have hpush : ∀ a : M F k.toNat,
        (if a.val ∣ X then ∑ E ∈ (squarefreeMonicDivisors G).filter (fun E => E ∣ a.val), (moebius F E : ℂ) else 0) =
          ∑ E ∈ squarefreeMonicDivisors G, if a.val ∣ X ∧ E ∣ a.val then (moebius F E : ℂ) else 0 := fun a => by
      rw [Finset.sum_filter]; by_cases h : a.val ∣ X <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ => hpush a)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E hE => ?_
    obtain ⟨hEm, _, hEG⟩ := (mem_sqfreeMonicDiv_iff hGne).mp hE
    have hEX : E ∣ X := hEG.trans (EuclideanDomain.gcd_dvd_right D X)
    have hrew : (∑ g : M F k.toNat,
        if g.val ∣ X ∧ E ∣ g.val then (moebius F E : ℂ) else 0) =
        (moebius F E : ℂ) *
          (((Finset.univ : Finset (M F k.toNat)).filter (fun g => E ∣ g.val ∧ g.val ∣ X)).card : ℂ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h1 : g.val ∣ X <;> by_cases h2 : E ∣ g.val <;> simp [h1, h2]
    rw [hrew]; congr 1
    by_cases hle : E.natDegree ≤ k.toNat
    · have hksub : 0 ≤ k - (E.natDegree : ℤ) := by omega
      unfold dAll; rw [dite_eq_left hksub]
      have htoNat : (k - (E.natDegree : ℤ)).toNat = k.toNat - E.natDegree := by omega
      rw [htoNat]; congr 1
      refine Finset.card_bij (fun g hg => ⟨g.val / E, by
        have hEg := (Finset.mem_filter.mp hg).2.1
        have hmul := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEg
        have hqm : (g.val / E).Monic := hEm.of_mul_monic_left (hmul.symm ▸ g.2.1)
        refine ⟨hqm, ?_⟩
        have hdeg := congrArg natDegree hmul
        rw [hEm.natDegree_mul hqm, g.2.2] at hdeg; omega⟩)
        ?_ ?_ ?_
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hEg := (Finset.mem_filter.mp hg).2.1
        have hgX := (Finset.mem_filter.mp hg).2.2
        obtain ⟨c, hc⟩ := hgX
        refine ⟨c, ?_⟩
        have h1 := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
        have h2 := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEg
        exact mul_left_cancel₀ hEm.ne_zero (by rw [h1, ← mul_assoc, h2, hc])
      · intro g₁ hg₁ g₂ hg₂ hEq
        apply Subtype.ext
        have h1 := EuclideanDomain.mul_div_cancel' hEm.ne_zero (Finset.mem_filter.mp hg₁).2.1
        have h2 := EuclideanDomain.mul_div_cancel' hEm.ne_zero (Finset.mem_filter.mp hg₂).2.1
        have hval : g₁.val / E = g₂.val / E := congrArg Subtype.val hEq
        rw [← h1, ← h2, hval]
      · intro q hq
        have hmulm : (E * q.val).Monic := hEm.mul q.2.1
        have hmuld : (E * q.val).natDegree = k.toNat := by
          rw [hEm.natDegree_mul q.2.1, q.2.2]; omega
        refine ⟨⟨E * q.val, hmulm, hmuld⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right E q.val, ?_⟩
          have h1 := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
          rw [← h1]
          exact mul_dvd_mul_left E (Finset.mem_filter.mp hq).2
        · apply Subtype.ext
          exact mul_left_cancel₀ hEm.ne_zero
            (EuclideanDomain.mul_div_cancel' hEm.ne_zero (dvd_mul_right E q.val))
    · have hksub : ¬ 0 ≤ k - (E.natDegree : ℤ) := by omega
      unfold dAll; rw [dite_eq_right hksub, Nat.cast_zero]
      have hempty : ((Finset.univ : Finset (M F k.toNat)).filter (fun g => E ∣ g.val ∧ g.val ∣ X)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g _ ⟨hEg, _⟩
        have := natDegree_le_of_dvd hEg g.2.1.ne_zero
        rw [g.2.2] at this; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · unfold dCoprime; rw [dite_eq_right hk, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun E _ => ?_
    unfold dAll; rw [dite_eq_right (by omega), Nat.cast_zero, mul_zero]

/-- **Complementary-Divisor Symmetry**: for ANY nonzero `X : F[X]` and ANY `k : ℤ`,
`dAll X k = dAll X (X.natDegree - k)`. -/
theorem dAll_complement_eq [Fintype F] {X : F[X]} (hX : X ≠ 0) (k : ℤ) :
    dAll X k = dAll X ((X.natDegree : ℤ) - k) := by
  let Xm := normalize X
  have hXmm : Xm.Monic := Polynomial.monic_normalize hX
  have hXmdeg : Xm.natDegree = X.natDegree := (nf_and_deg_normalize hX).2
  have hdvd_iff : ∀ d : F[X], d ∣ X ↔ d ∣ Xm := fun d => (normalize_associated X).dvd_iff_dvd_right.symm
  by_cases h0 : 0 ≤ k
  · by_cases h1 : k ≤ (X.natDegree : ℤ)
    · unfold dAll
      rw [dite_eq_left h0, dite_eq_left (by omega : 0 ≤ (X.natDegree : ℤ) - k)]
      refine Finset.card_bij (fun g hg => ⟨Xm / g.val, by
        have hgXm := (hdvd_iff g.val).mp (Finset.mem_filter.mp hg).2
        have hmul := EuclideanDomain.mul_div_cancel' g.2.1.ne_zero hgXm
        have hqm : (Xm / g.val).Monic := g.2.1.of_mul_monic_left (hmul.symm ▸ hXmm)
        refine ⟨hqm, ?_⟩
        have hdeg := congrArg natDegree hmul
        rw [g.2.1.natDegree_mul hqm, g.2.2, hXmdeg] at hdeg; omega⟩)
        ?_ ?_ ?_
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdvd_iff _).mpr ?_⟩
        have hgXm := (hdvd_iff g.val).mp (Finset.mem_filter.mp hg).2
        exact ⟨g.val, by rw [mul_comm, EuclideanDomain.mul_div_cancel' g.2.1.ne_zero hgXm]⟩
      · intro g₁ hg₁ g₂ hg₂ hEq
        apply Subtype.ext
        have h1' := EuclideanDomain.mul_div_cancel' g₁.2.1.ne_zero ((hdvd_iff g₁.val).mp (Finset.mem_filter.mp hg₁).2)
        have h2' := EuclideanDomain.mul_div_cancel' g₂.2.1.ne_zero ((hdvd_iff g₂.val).mp (Finset.mem_filter.mp hg₂).2)
        have hqne : Xm / g₁.val ≠ 0 := fun hz => hXmm.ne_zero (by rw [← h1', hz, mul_zero])
        have hval := congrArg Subtype.val hEq
        simp only at hval
        exact mul_right_cancel₀ hqne (by
          calc g₁.val * (Xm / g₁.val) = Xm := h1'
            _ = g₂.val * (Xm / g₂.val) := h2'.symm
            _ = g₂.val * (Xm / g₁.val) := by rw [← hval])
      · intro q hq
        have hqXm := (hdvd_iff q.val).mp (Finset.mem_filter.mp hq).2
        have hmul := EuclideanDomain.mul_div_cancel' q.2.1.ne_zero hqXm
        have hgm : (Xm / q.val).Monic := q.2.1.of_mul_monic_left (hmul.symm ▸ hXmm)
        have hgd : (Xm / q.val).natDegree = k.toNat := by
          have hdeg := congrArg natDegree hmul
          rw [q.2.1.natDegree_mul hgm, q.2.2, hXmdeg] at hdeg; omega
        refine ⟨⟨Xm / q.val, hgm, hgd⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdvd_iff _).mpr ⟨q.val, by rw [mul_comm, hmul]⟩⟩
        · apply Subtype.ext
          have hmul2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero ⟨q.val, by rw [mul_comm, hmul]⟩
          exact mul_left_cancel₀ hgm.ne_zero (by rw [hmul2, mul_comm, hmul])
    · unfold dAll
      rw [dite_eq_left h0, dite_eq_right (by omega : ¬ 0 ≤ (X.natDegree : ℤ) - k)]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hgX
      have := natDegree_le_of_dvd hgX hX
      rw [g.2.2] at this; omega
  · unfold dAll
    rw [dite_eq_right h0, dite_eq_left (by omega : 0 ≤ (X.natDegree : ℤ) - k)]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g _ hgX
    have := natDegree_le_of_dvd hgX hX
    rw [g.2.2] at this; omega

/-- **Exact `D = 1` Identity**: `deltaEll X ℓ = dAll X ℓ - dAll X (ℓ - 1)`. -/
theorem deltaEll_eq_dAll_sub [Fintype F] (X : F[X]) (ℓ : ℕ) :
    deltaEll X ℓ = (dAll X (ℓ : ℤ) : ℂ) - (dAll X ((ℓ : ℤ) - 1) : ℂ) := by
  have hqne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold deltaEll
  have hcop : (Finset.univ : Finset (M F ℓ)).filter (fun Q => IsCoprime Q.val (1 : F[X])) = Finset.univ := by
    ext Q; simp [isCoprime_one_right]
  rw [← hcop, sum_M_ramanujan_divisors_coprime_eq_telescoped ℓ (one_ne_zero : (1 : F[X]) ≠ 0) X,
    Finset.mul_sum]
  have hsc : ∀ k : ℕ, smoothCount (F := F) (1 : F[X]) k = if k = 0 then 1 else 0 := fun k => by
    unfold smoothCount
    have hfs1 : AsymmetricRough.factorSet (1 : F[X]) = ∅ := by simp [AsymmetricRough.factorSet]
    cases k with
    | zero =>
      simp only [ite_true]
      have h1 : ((Finset.univ : Finset (M F 0)).filter (fun s => isSmooth (1 : F[X]) s.val)) =
          {⟨1, monic_one, natDegree_one⟩} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Subtype.ext (eq_one_of_monic_natDegree_zero s.2.1 s.2.2),
          fun h => by subst h; unfold isSmooth; simp [hfs1]⟩
      rw [h1, Finset.card_singleton]
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      have h1 : ((Finset.univ : Finset (M F (k + 1))).filter (fun s => isSmooth (1 : F[X]) s.val)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s _ hsm
        have hsub : AsymmetricRough.factorSet s.val ⊆ ∅ := by
          intro p hp
          have hdvd : p ∣ (1 : F[X]) := hsm.2 p hp
          exact absurd (isUnit_of_dvd_one hdvd) ((AsymmetricRough.mem_factorSet s.2.1.ne_zero).mp hp).1.not_isUnit
        have hs1 : s.val = 1 :=
          (eq_prod_prime_pow_of_subset (S := ∅) (fun _ h => absurd h (Finset.notMem_empty _))
            s.2.1 hsub).symm.trans (by simp)
        have := s.2.2; rw [hs1, natDegree_one] at this; omega
      rw [h1, Finset.card_empty]
  have hrad : ∀ k : ℕ, radicalSmoothWeight (F := F) (R := ℂ) (1 : F[X]) k =
      if k = 0 then 1 else if k = 1 then -(Fintype.card F : ℂ) else 0 := fun k => by
    unfold radicalSmoothWeight
    cases k with
    | zero => simp [hsc]
    | succ k =>
      cases k with
      | zero => simp [hsc]
      | succ k => simp [hsc]
  cases ℓ with
  | zero =>
    have h1 : ((Finset.univ : Finset (M F 0)).filter (fun g => g.val ∣ X)).card = 1 := by
      have hset : ((Finset.univ : Finset (M F 0)).filter (fun g => g.val ∣ X)) = {⟨1, monic_one, natDegree_one⟩} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Subtype.ext (eq_one_of_monic_natDegree_zero g.2.1 g.2.2), fun h => by rw [h]; exact one_dvd X⟩
      rw [hset, Finset.card_singleton]
    have hcop1 : ((Finset.univ : Finset (M F 0)).filter (fun g => IsCoprime g.val (1 : F[X]) ∧ g.val ∣ X)).card = 1 := by
      convert h1 using 2; ext g; simp [isCoprime_one_right]
    have hd0 : dAll X ((0 : ℕ) : ℤ) = 1 := by unfold dAll; simp [h1]
    have hdm1 : dAll X (((0 : ℕ) : ℤ) - 1) = 0 := by unfold dAll; simp
    rw [Finset.sum_range_one, pow_zero, inv_one, one_mul, Nat.sub_self, hrad 0, ite_eq_left rfl,
      mul_one, hcop1, Nat.cast_one, hd0, hdm1]; norm_num
  | succ ℓ' =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : (∑ d ∈ range ℓ',
        ((Fintype.card F : ℂ) ^ (ℓ' + 1))⁻¹ *
          ((Fintype.card F : ℂ) ^ d *
            (((Finset.univ : Finset (M F d)).filter (fun g => IsCoprime g.val 1 ∧ g.val ∣ X)).card : ℂ) *
            radicalSmoothWeight (F := F) (R := ℂ) (1 : F[X]) (ℓ' + 1 - d))) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have := Finset.mem_range.mp hd
      rw [hrad]; simp [show ℓ' + 1 - d ≠ 0 by omega, show ℓ' + 1 - d ≠ 1 by omega]
    rw [hzero, zero_add]
    have h1 : ℓ' + 1 - ℓ' = 1 := by omega
    rw [h1, Nat.sub_self, hrad 1, hrad 0]
    simp only [Nat.one_ne_zero, ite_false, ite_true, isCoprime_one_right, true_and]
    have hd1 : dAll X ((ℓ' + 1 : ℕ) : ℤ) = ((Finset.univ : Finset (M F (ℓ' + 1))).filter (fun g => g.val ∣ X)).card := by
      unfold dAll; rw [dite_eq_left (by omega : (0 : ℤ) ≤ ((ℓ' + 1 : ℕ) : ℤ)), Int.toNat_natCast]
    have hd2 : dAll X (((ℓ' + 1 : ℕ) : ℤ) - 1) = ((Finset.univ : Finset (M F ℓ')).filter (fun g => g.val ∣ X)).card := by
      unfold dAll
      have h0 : (0 : ℤ) ≤ ((ℓ' + 1 : ℕ) : ℤ) - 1 := by omega
      rw [dite_eq_left h0, show (((ℓ' + 1 : ℕ) : ℤ) - 1).toNat = ℓ' by omega]
    rw [hd1, hd2, pow_succ]
    field_simp [pow_ne_zero ℓ' hqne, hqne]
    ring

/-- **Signed Telescoping into `δ_ℓ(X)`** valid for ALL `x₀ y₀ : ℤ`! -/
theorem dAll_sub_eq_signed_sum_deltaEll [Fintype F] (X : F[X]) (x₀ y₀ : ℤ) :
    (dAll X (y₀ - 1) : ℂ) - (dAll X (x₀ - 1) : ℂ) =
      if x₀ ≤ y₀ then ∑ ℓ ∈ Finset.Ico x₀.toNat y₀.toNat, deltaEll X ℓ
      else - ∑ ℓ ∈ Finset.Ico y₀.toNat x₀.toNat, deltaEll X ℓ := by
  have hpref : ∀ m : ℕ, (∑ ℓ ∈ range m, deltaEll X ℓ) = (dAll X ((m : ℤ) - 1) : ℂ) := fun m => by
    induction m with
    | zero => unfold dAll; simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, deltaEll_eq_dAll_sub]
      push_cast; ring
  have hd_toNat : ∀ z : ℤ, dAll X (z - 1) = dAll X ((z.toNat : ℤ) - 1) := fun z => by
    by_cases hz : 0 ≤ z
    · congr 1; omega
    · unfold dAll; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hIco : ∀ a b : ℕ, a ≤ b →
      (∑ ℓ ∈ Finset.Ico a b, deltaEll X ℓ) = (dAll X ((b : ℤ) - 1) : ℂ) - (dAll X ((a : ℤ) - 1) : ℂ) := by
    intro a b hab
    have hsplit : range b = range a ∪ Finset.Ico a b := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (range a) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := Finset.mem_range.mp hx1; have := (Finset.mem_Ico.mp hx2).1; omega
    have := Finset.sum_union hdisj (f := deltaEll X)
    rw [← hsplit, hpref b, hpref a] at this
    linear_combination -this
  rw [hd_toNat y₀, hd_toNat x₀]
  by_cases hxy : x₀ ≤ y₀
  · rw [ite_eq_left hxy, hIco x₀.toNat y₀.toNat (Int.toNat_le_toNat hxy)]
  · rw [ite_eq_right hxy, hIco y₀.toNat x₀.toNat (Int.toNat_le_toNat (by omega))]; ring

/-- **Exact Orthogonalization onto `W mod F₀ Q` (`main.tex` line 604)**:
For monic `F₀`, monic `Q`, arbitrary `X₁ : F[X]`, and nontrivial `ψ ≠ 1`:
`1_{F₀ ∣ X₁} * q^{-deg Q} * c_Q(X₁ / F₀) = |F₀ Q|⁻¹ * ∑_{W mod F₀ Q, (W, Q)=1} e_{F₀ Q}(W * X₁)`. -/
theorem ortho_F0_Q [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {F₀ Q : F[X]} (hF₀ : F₀.Monic) (hQ : Q.Monic) (X₁ : F[X]) :
    (if F₀ ∣ X₁ then
      ((Fintype.card F : ℂ) ^ Q.natDegree)⁻¹ *
        ∑ g ∈ (monicDivisors Q).filter (fun g => g ∣ X₁ / F₀),
          (moebius F (Q / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
     else 0) =
      ((Fintype.card F : ℂ) ^ (F₀ * Q).natDegree)⁻¹ *
        ∑ W ∈ (Finset.univ : Finset (V F (F₀ * Q).natDegree)).filter (fun W => IsCoprime W.val Q),
          residueChar F ψ (F₀ * Q) (W.val * X₁) := by
  let L := F₀ * Q
  have hLm : L.Monic := hF₀.mul hQ
  have hLdeg : L.natDegree = F₀.natDegree + Q.natDegree := hF₀.natDegree_mul hQ
  have hqne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Bijection `V F (deg Q) × V F (deg F₀) ≃ V F (deg L)` given by `(w, a) ↦ w + Q * a` (mod `L`? No, reduce `w` mod `Q`!).
  let emb (p : V F Q.natDegree × V F F₀.natDegree) : V F L.natDegree :=
    ⟨p.1.val + Q * p.2.val, Polynomial.mem_degreeLT.mpr (by
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.mem_degreeLT.mp p.1.2).trans_le (by exact_mod_cast (by omega : Q.natDegree ≤ L.natDegree))
      · by_cases ha : p.2.val = 0
        · simp [ha]
        · have halt : p.2.val.natDegree < F₀.natDegree := by
            have := Polynomial.mem_degreeLT.mp p.2.2; rwa [degree_eq_natDegree ha, Nat.cast_lt] at this
          rw [degree_eq_natDegree (mul_ne_zero hQ.ne_zero ha), natDegree_mul hQ.ne_zero ha, Nat.cast_lt]
          omega)⟩
  have hbij : (∑ W ∈ (Finset.univ : Finset (V F L.natDegree)).filter (fun W => IsCoprime W.val Q),
      residueChar F ψ L (W.val * X₁)) =
      ∑ w ∈ (Finset.univ : Finset (V F Q.natDegree)).filter (fun w => IsCoprime w.val Q),
        ∑ a : V F F₀.natDegree, residueChar F ψ L ((w.val + Q * a.val) * X₁) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => emb p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨s, t, hst⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      exact ⟨s, t - s * p.2.val, by dsimp only [emb]; linear_combination hst⟩
    · intro p₁ _ p₂ _ hEq
      have hval : p₁.1.val + Q * p₁.2.val = p₂.1.val + Q * p₂.2.val := congrArg Subtype.val hEq
      have h1 : p₁.1.val = p₂.1.val := by
        have hm1 : p₁.1.val %ₘ Q = p₁.1.val := (modByMonic_eq_self_iff hQ).mpr (by
          rw [degree_eq_natDegree hQ.ne_zero]; exact Polynomial.mem_degreeLT.mp p₁.1.2)
        have hm2 : p₂.1.val %ₘ Q = p₂.1.val := (modByMonic_eq_self_iff hQ).mpr (by
          rw [degree_eq_natDegree hQ.ne_zero]; exact Polynomial.mem_degreeLT.mp p₂.1.2)
        have hq1 : (Q * p₁.2.val) %ₘ Q = 0 := (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q _)
        have hq2 : (Q * p₂.2.val) %ₘ Q = 0 := (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q _)
        have := congrArg (· %ₘ Q) hval
        rw [add_modByMonic, add_modByMonic, hm1, hm2, hq1, hq2, add_zero, add_zero] at this
        exact this
      have h2 : p₁.2.val = p₂.2.val := mul_left_cancel₀ hQ.ne_zero (by linear_combination hval - h1)
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro W hW
      have hw_mem : W.val %ₘ Q ∈ V F Q.natDegree := Polynomial.mem_degreeLT.mpr (by
        have := degree_modByMonic_lt W.val hQ; rwa [degree_eq_natDegree hQ.ne_zero] at this)
      have ha_mem : W.val /ₘ Q ∈ V F F₀.natDegree := Polynomial.mem_degreeLT.mpr (by
        by_cases hq0 : W.val /ₘ Q = 0
        · simp [hq0]
        · have hdiv := (modByMonic_add_div W.val Q).symm
          have hrem_lt : (W.val %ₘ Q).degree < (Q * (W.val /ₘ Q)).degree :=
            (degree_modByMonic_lt W.val hQ).trans_le (by
              rw [degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree (mul_ne_zero hQ.ne_zero hq0),
                natDegree_mul hQ.ne_zero hq0]; exact_mod_cast Nat.le_add_right _ _)
          have hWne : W.val ≠ 0 := fun h0 => hq0 (by rw [h0, zero_divByMonic])
          have hWlt : W.val.natDegree < L.natDegree := by
            have := Polynomial.mem_degreeLT.mp W.2; rwa [degree_eq_natDegree hWne, Nat.cast_lt] at this
          have hdegW : W.val.natDegree = Q.natDegree + (W.val /ₘ Q).natDegree := by
            conv_lhs => rw [hdiv]
            rw [natDegree_add_eq_right_of_degree_lt hrem_lt, natDegree_mul hQ.ne_zero hq0]
          rw [degree_eq_natDegree hq0, Nat.cast_lt]; omega)
      have hcop_w : IsCoprime (W.val %ₘ Q) Q := by
        obtain ⟨s, t, hst⟩ := (Finset.mem_filter.mp hW).2
        have hdiv := (modByMonic_add_div W.val Q).symm
        exact ⟨s, t + s * (W.val /ₘ Q), by rw [hdiv] at hst; linear_combination hst⟩
      refine ⟨(⟨W.val %ₘ Q, hw_mem⟩, ⟨W.val /ₘ Q, ha_mem⟩),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop_w⟩, Finset.mem_univ _⟩,
        Subtype.ext (modByMonic_add_div W.val Q)⟩
  rw [hbij]
  have hrc_cancel : ∀ P : F[X], residueCoeff F (F₀ * Q) (Q * P) = residueCoeff F F₀ P := fun P => by
    by_cases hF0 : F₀.natDegree = 0
    · have hF1 : F₀ = 1 := eq_one_of_monic_natDegree_zero hF₀ hF0
      subst hF1
      unfold residueCoeff
      rw [one_mul, (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q P), coeff_zero,
        modByMonic_one, coeff_zero]
    · have hFpos : 0 < F₀.natDegree := Nat.pos_of_ne_zero hF0
      have h1 := residueCoeff_mul_left hQ hF₀ hFpos P
      rwa [mul_comm Q F₀] at h1
  have hinner : ∀ w : V F Q.natDegree,
      (∑ a : V F F₀.natDegree, residueChar F ψ L ((w.val + Q * a.val) * X₁)) =
        if F₀ ∣ X₁ then
          (Fintype.card F : ℂ) ^ F₀.natDegree * residueChar F ψ Q (w.val * (X₁ / F₀))
        else 0 := fun w => by
    have hsplit : ∀ a : V F F₀.natDegree,
        residueChar F ψ L ((w.val + Q * a.val) * X₁) =
          residueChar F ψ L (w.val * X₁) * residueChar F ψ F₀ (a.val * X₁) := fun a => by
      have hEq : (w.val + Q * a.val) * X₁ = w.val * X₁ + Q * (a.val * X₁) := by ring
      rw [hEq, residueChar_add]
      congr 1
      unfold residueChar
      rw [hrc_cancel]
    simp_rw [hsplit, ← Finset.mul_sum]
    rw [sum_V_residueChar_eq_ite ψ hψ ⟨hF₀, rfl⟩ X₁]
    by_cases hd : F₀ ∣ X₁
    · rw [ite_eq_left hd, ite_eq_left hd]
      have hXeq : X₁ = F₀ * (X₁ / F₀) := (EuclideanDomain.mul_div_cancel' hF₀.ne_zero hd).symm
      have hrcQ : residueChar F ψ L (w.val * X₁) = residueChar F ψ Q (w.val * (X₁ / F₀)) := by
        by_cases hQ0 : Q.natDegree = 0
        · have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQ hQ0
          subst hQ1
          unfold residueChar residueCoeff
          dsimp only [L]
          rw [mul_one, (modByMonic_eq_zero_iff_dvd hF₀).mpr (dvd_mul_of_dvd_right hd w.val),
            coeff_zero, modByMonic_one, coeff_zero]
        · have hQpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQ0
          conv_lhs => rw [hXeq, show w.val * (F₀ * (X₁ / F₀)) = F₀ * (w.val * (X₁ / F₀)) by ring]
          unfold residueChar
          rw [residueCoeff_mul_left hF₀ hQ hQpos]
      rw [hrcQ, mul_comm]
    · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]
  simp_rw [hinner]
  by_cases hd : F₀ ∣ X₁
  · simp only [ite_eq_left hd, ← Finset.mul_sum]
    have hram :
        (∑ w ∈ (Finset.univ : Finset (V F Q.natDegree)).filter (fun w => IsCoprime w.val Q),
            residueChar F ψ Q (w.val * (X₁ / F₀))) =
          ∑ g ∈ (monicDivisors Q).filter (fun g => g ∣ X₁ / F₀),
            (moebius F (Q / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree :=
      ramanujanSum_eq_sum_divisors ψ hψ ⟨Q, hQ, rfl⟩ (X₁ / F₀)
    rw [hram, hLdeg, pow_add]
    field_simp [pow_ne_zero F₀.natDegree hqne, pow_ne_zero Q.natDegree hqne]
  · simp [hd]

end TelescopingAndOrtho

/-! ### 1.4 Four-Row Exponent Closure and Row `L^∞` / `L²` Bounds -/

/-- **12-Case Exact Linear Exponent Closure (`main.tex` line 609)**:
Applying `L²` to the two rows of largest `s_ν` (`s₁ ≥ s₂ ≥ s₃ ≥ s₄`) and `L^∞` to the remaining two
rows always gives total normalized exponent `≤ -min(a, 2H) ≤ -τ`. -/
theorem four_row_exponent_le {a H τ i g v₀ f₀ u₁ u₂ u₃ u₄ s₁ s₂ s₃ s₄ d₁ d₂ ℓ : ℚ}
    (hH : 0 ≤ H) (_hHa : H ≤ a) (_hτ0 : 0 ≤ τ) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (hi : 0 ≤ i) (_hg : 0 ≤ g) (_hv0 : 0 ≤ v₀) (hvg : v₀ ≤ g) (hf0 : 0 ≤ f₀)
    (hu1 : 0 ≤ u₁) (hu2 : 0 ≤ u₂) (_hu3 : 0 ≤ u₃) (_hu4 : 0 ≤ u₄)
    (hs4 : 0 ≤ s₄) (hs43 : s₄ ≤ s₃) (hs32 : s₃ ≤ s₂) (hs21 : s₂ ≤ s₁)
    (hs1a : s₁ ≤ a - u₁) (_hs2a : s₂ ≤ a - u₂) (_hs3a : s₃ ≤ a - u₃) (_hs4a : s₄ ≤ a - u₄)
    (h2v : 2 * v₀ ≤ s₁ + s₂ + s₃ + s₄) (hvS1 : v₀ ≤ s₂ + s₃ + s₄)
    (_hgS1 : g ≤ s₂ + s₃ + s₄)
    (hd1 : d₁ ≤ s₂ + s₃ + s₄ - g) (hd2 : d₂ ≤ s₁ + s₃ + s₄ - g)
    (hℓ : ℓ ≤ a + H + i) :
    -i + ℓ + v₀ - 2 * H - s₁ - s₂ - u₁ - u₂ - min s₃ (a - H) - min s₄ (a - H) -
      (1 / 2) * min (f₀ + ℓ - d₁) (a + H - s₁ - 2 * u₁) -
      (1 / 2) * min (f₀ + ℓ - d₂) (a + H - s₂ - 2 * u₂) ≤ -τ := by
  have hs1le : s₁ ≤ a := by linarith
  have hs2le : s₂ ≤ a := by linarith
  have hs3le : s₃ ≤ a := by linarith
  have hs4le : s₄ ≤ a := by linarith
  rcases le_total (f₀ + ℓ - d₁) (a + H - s₁ - 2 * u₁) with hm1 | hm1 <;>
  rcases le_total (f₀ + ℓ - d₂) (a + H - s₂ - 2 * u₂) with hm2 | hm2 <;>
  rcases le_total s₃ (a - H) with h3 | h3 <;>
  rcases le_total s₄ (a - H) with h4 | h4 <;>
  simp only [min_eq_left, min_eq_right, hm1, hm2, h3, h4] <;>
  linarith

section RowZBounds

variable {F : Type*} [Field F]

/-- Monic divisor-vanishing characterization of `residueCoeff`: for monic `M` of degree `N`,
`P ∈ V F N`, and `h ≤ N`, `residueCoeff F M (P * X^k) = 0` for all `k < h` iff `P ∈ V F (N - h)`. -/
theorem mem_V_sub_of_residueCoeff_X_pow_eq_zero {M P : F[X]} (hM : M.Monic) {h : ℕ}
    (hP : P ∈ V F M.natDegree) (hh : h ≤ M.natDegree)
    (hzero : ∀ k < h, residueCoeff F M (P * X ^ k) = 0) :
    P ∈ V F (M.natDegree - h) := by
  by_contra hnot
  have hP0 : P ≠ 0 := fun hz => hnot (hz ▸ (V F (M.natDegree - h)).zero_mem)
  have hPlt : P.natDegree < M.natDegree := by
    have := Polynomial.mem_degreeLT.mp hP; rwa [degree_eq_natDegree hP0, Nat.cast_lt] at this
  have hPge : M.natDegree - h ≤ P.natDegree := by
    by_contra hlt
    exact hnot (Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hP0, Nat.cast_lt]; omega))
  let k : ℕ := M.natDegree - 1 - P.natDegree
  have hk : k < h := by omega
  have hdeg_lt : (P * X ^ k).degree < M.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hP0 (monic_X_pow k).ne_zero),
      natDegree_mul hP0 (monic_X_pow k).ne_zero, natDegree_X_pow,
      degree_eq_natDegree hM.ne_zero, Nat.cast_lt]
    omega
  have hrc : residueCoeff F M (P * X ^ k) = P.leadingCoeff := by
    unfold residueCoeff
    rw [(modByMonic_eq_self_iff hM).mpr hdeg_lt,
      show M.natDegree - 1 = P.natDegree + k by omega, coeff_mul_X_pow, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hP0 (hrc.symm.trans (hzero k hk))

/-- Exact `X^h` shift identity for `residueCoeff`: for monic `M` with `h ≤ M.natDegree` and
`k < h`, `residueCoeff F M ((M /ₘ X^h) * X^k) = if k = h - 1 then 1 else 0`. -/
theorem residueCoeff_divByMonic_X_pow {M : F[X]} (hM : M.Monic) {h k : ℕ}
    (hh : h ≤ M.natDegree) (hk : k < h) :
    residueCoeff F M ((M /ₘ X ^ h) * X ^ k) = if k = h - 1 then 1 else 0 := by
  have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
  have hqdeg : (M /ₘ X ^ h).natDegree = M.natDegree - h := by
    have hdiv := (modByMonic_add_div M (X ^ h)).symm
    have hrem : (M %ₘ X ^ h).degree < ((M.natDegree : ℕ) : WithBot ℕ) :=
      (degree_modByMonic_lt M hXh).trans_le (by rw [degree_X_pow]; exact_mod_cast hh)
    by_cases hq0 : M /ₘ X ^ h = 0
    · rw [hq0, mul_zero, add_zero] at hdiv
      have hlt1 : (M %ₘ X ^ h).degree < ((M.natDegree : ℕ) : WithBot ℕ) :=
        (degree_modByMonic_lt M hXh).trans_le (by rw [degree_X_pow]; exact_mod_cast hh)
      have : M.degree < ((M.natDegree : ℕ) : WithBot ℕ) := by
        calc M.degree = (M %ₘ X ^ h).degree := congrArg Polynomial.degree hdiv
          _ < ((M.natDegree : ℕ) : WithBot ℕ) := hlt1
      rw [degree_eq_natDegree hM.ne_zero] at this
      exact absurd this (lt_irrefl _)
    · have hrlt : (M %ₘ X ^ h).degree < (X ^ h * (M /ₘ X ^ h)).degree :=
        (degree_modByMonic_lt M hXh).trans_le (by
          rw [degree_X_pow, degree_eq_natDegree (mul_ne_zero hXh.ne_zero hq0),
            natDegree_mul hXh.ne_zero hq0, natDegree_X_pow]; exact_mod_cast Nat.le_add_right _ _)
      have hdeg := congrArg natDegree hdiv
      rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hXh.ne_zero hq0, natDegree_X_pow] at hdeg
      omega
  have hqm : (M /ₘ X ^ h).Monic := by
    have hdiv := (modByMonic_add_div M (X ^ h)).symm
    have hrem : (M %ₘ X ^ h).degree < M.degree :=
      (degree_modByMonic_lt M hXh).trans_le (by
        rw [degree_X_pow, degree_eq_natDegree hM.ne_zero]; exact_mod_cast hh)
    have hmul : (X ^ h * (M /ₘ X ^ h)).Monic := by
      have : X ^ h * (M /ₘ X ^ h) = M - M %ₘ X ^ h := by linear_combination -hdiv
      rw [this]; exact hM.sub_of_left hrem
    exact hXh.of_mul_monic_left hmul
  have hdeg_lt : ((M /ₘ X ^ h) * X ^ k).degree < M.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hqm.ne_zero (monic_X_pow k).ne_zero),
      natDegree_mul hqm.ne_zero (monic_X_pow k).ne_zero, hqdeg, natDegree_X_pow,
      degree_eq_natDegree hM.ne_zero, Nat.cast_lt]
    omega
  unfold residueCoeff
  rw [(modByMonic_eq_self_iff hM).mpr hdeg_lt]
  by_cases hkeq : k = h - 1
  · rw [ite_eq_left hkeq, show M.natDegree - 1 = (M.natDegree - h) + k by omega,
      coeff_mul_X_pow, ← hqdeg, coeff_natDegree, hqm.leadingCoeff]
  · rw [ite_eq_right hkeq]
    have hlt_top : ((M /ₘ X ^ h) * X ^ k).degree < ((M.natDegree - 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree (mul_ne_zero hqm.ne_zero (monic_X_pow k).ne_zero),
        natDegree_mul hqm.ne_zero (monic_X_pow k).ne_zero, hqdeg, natDegree_X_pow, Nat.cast_lt]
      omega
    exact coeff_eq_zero_of_degree_lt hlt_top

/-- Single-row exponential sum `Z_ν(Y)` from Lemma 2.5(2) (`main.tex` lines 606–608). -/
def rowZ [Fintype F] {b h : ℕ} (ψ : AddChar F ℂ) (g L c θ : F[X]) (a H : ℕ)
    (β : M F b → ℂ) (Y : F[X]) : ℂ :=
  ∑ B ∈ (Finset.univ : Finset (M F b)).filter (fun B => IsCoprime B.val L),
    β B * ∑ r ∈ (Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0),
      ψ (-(r.val.coeff (h - 1))) *
        residueChar F ψ L (c * Y * r.val * modInv B.val L) *
        residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)

/-- **Unconditional Row `L^∞` Bound (`main.tex` line 608)**:
For monic `g ∈ M F s`, monic `L` (`0 < deg L`), `¬ L ∣ c * Y`, `H ≤ a`, `b + s = a - u`, `h = H - u`,
`ψ ≠ 1`, and `∀ B, ‖β B‖ ≤ Bmax`:
`‖rowZ ψ g L c θ a H β Y‖ ≤ Bmax * (1 + Cdiv * q^(ε₁ * (deg L + a - H + deg θ + 1))) * q^(a - u - min s (a - H))`. -/
theorem rowZ_linf_bound [Fintype F] {b h a H u s : ℕ}
    (hHa : H ≤ a) (hbs : b + s = a - u) (hhu : h = H - u) (hua : u ≤ H)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {g L : F[X]} (hgm : g.Monic) (hgd : g.natDegree = s)
    (hLm : L.Monic) (hLpos : 0 < L.natDegree) {c Y : F[X]} (hLndvd : ¬ L ∣ c * Y) (θ : F[X])
    (β : M F b → ℂ) {Bmax : ℝ} (hBmax : 0 ≤ Bmax) (hβ : ∀ B, ‖β B‖ ≤ Bmax)
    {Cdiv ε₁ : ℝ} (hCdiv : 0 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y‖ ≤
      Bmax * (1 + Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) *
        (Fintype.card F : ℝ) ^ (a - u - min s (a - H)) := by
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq0 : 0 < q := by linarith
  by_cases hh0 : h = 0
  · subst hh0
    have hempty : (Finset.univ : Finset (V F 0)).filter (fun r => r.val ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro r _; simp [(mem_V_zero_iff F).mp r.2]
    unfold rowZ; simp only [hempty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity
  have hhpos : 0 < h := Nat.pos_of_ne_zero hh0
  have hsu : s + b = a - u := by omega
  have hsb_ge_h : h ≤ s + b := by omega
  have hsb_sub_h : s + b - h = a - H := by omega
  let S_B := (Finset.univ : Finset (M F b)).filter (fun B => IsCoprime B.val L)
  -- Separate `r ≠ 0` as full `∑_{r ∈ V F h}` minus `r = 0`.
  have hsplit_r : rowZ (b := b) (h := h) ψ g L c θ a H β Y =
      (∑ B ∈ S_B, β B * ∑ r : V F h,
          ψ (-(r.val.coeff (h - 1))) *
            residueChar F ψ L (c * Y * r.val * modInv B.val L) *
            residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)) -
      (∑ B ∈ S_B, β B) := by
    unfold rowZ
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    have h0mem : (0 : V F h) ∈ (Finset.univ : Finset (V F h)) := Finset.mem_univ _
    have hf0 : ψ (-((0 : V F h).val.coeff (h - 1))) *
        residueChar F ψ L (c * Y * (0 : V F h).val * modInv B.val L) *
        residueChar F ψ (g * B.val) (X ^ (a - H) * θ * (0 : V F h).val) = 1 := by
      simp [residueChar_zero, ψ.map_zero_eq_one]
    have hfeq : (Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0) =
        (Finset.univ : Finset (V F h)).erase 0 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h hz => h (congrArg Subtype.val hz), fun h hz => h (Subtype.ext hz)⟩
    rw [hfeq, ← Finset.add_sum_erase Finset.univ _ h0mem, hf0]; ring
  rw [hsplit_r]
  have h0_bound : ‖∑ B ∈ S_B, β B‖ ≤ Bmax * q ^ (a - u - min s (a - H)) := by
    calc
      ‖∑ B ∈ S_B, β B‖ ≤ ∑ _B ∈ S_B, Bmax := (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => hβ B)
      _ = (S_B.card : ℝ) * Bmax := by simp
      _ ≤ (Fintype.card (M F b) : ℝ) * Bmax :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S_B) hBmax
      _ = Bmax * q ^ b := by rw [card_M, Nat.cast_pow, mul_comm]
      _ ≤ Bmax * q ^ (a - u - min s (a - H)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by omega)) hBmax
  -- Evaluate the inner character sum over `r ∈ V F h` by orthogonality.
  let GoodB := S_B.filter fun B =>
    ∀ r : V F h,
      residueCoeff F L (c * Y * modInv B.val L * r.val) +
      residueCoeff F (g * B.val) (X ^ (a - H) * θ * r.val) -
      r.val.coeff (h - 1) = 0
  have hfull_eq :
      ‖∑ B ∈ S_B, β B * ∑ r : V F h,
          ψ (-(r.val.coeff (h - 1))) *
            residueChar F ψ L (c * Y * r.val * modInv B.val L) *
            residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)‖ ≤
        Bmax * (GoodB.card : ℝ) * q ^ h := by
    have hinner : ∀ B ∈ S_B,
        (∑ r : V F h,
            ψ (-(r.val.coeff (h - 1))) *
              residueChar F ψ L (c * Y * r.val * modInv B.val L) *
              residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)) =
          if B ∈ GoodB then (Fintype.card F : ℂ) ^ h else 0 := fun B hB => by
      let χ : AddChar (V F h) ℂ :=
        ψ.compAddMonoidHom
          { toFun := fun r =>
              residueCoeff F L (c * Y * modInv B.val L * r.val) +
              residueCoeff F (g * B.val) (X ^ (a - H) * θ * r.val) -
              r.val.coeff (h - 1)
            map_zero' := by simp [residueCoeff_zero]
            map_add' := fun r₁ r₂ => by
              change residueCoeff F L (c * Y * modInv B.val L * (r₁.val + r₂.val)) +
                residueCoeff F (g * B.val) (X ^ (a - H) * θ * (r₁.val + r₂.val)) -
                (r₁.val + r₂.val).coeff (h - 1) = _
              rw [mul_add, mul_add, residueCoeff_add, residueCoeff_add, coeff_add]; ring }
      have hsum_χ : (∑ r : V F h,
          ψ (-(r.val.coeff (h - 1))) *
            residueChar F ψ L (c * Y * r.val * modInv B.val L) *
            residueChar F ψ (g * B.val) (X ^ (a - H) * θ * r.val)) = ∑ r : V F h, χ r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hm1 : c * Y * r.val * modInv B.val L = c * Y * modInv B.val L * r.val := by ring
        rw [hm1]; unfold residueChar
        change _ = ψ (residueCoeff F L _ + residueCoeff F (g * B.val) _ - r.val.coeff (h - 1))
        rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_add_eq_mul]; ring
      rw [hsum_χ, AddChar.sum_eq_ite]
      have htriv : χ = 0 ↔ B ∈ GoodB := by
        rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
        simp only [GoodB, Finset.mem_filter, hB, true_and]
        constructor
        · intro hall r
          by_contra hnz
          obtain ⟨α, hα⟩ := AddChar.ne_one_iff.mp hψ
          let t : F := α / (residueCoeff F L (c * Y * modInv B.val L * r.val) +
            residueCoeff F (g * B.val) (X ^ (a - H) * θ * r.val) - r.val.coeff (h - 1))
          have hlin : χ (⟨C t * r.val, by simpa only [Algebra.smul_def, Polynomial.algebraMap_eq] using (V F h).smul_mem t r.2⟩) = ψ α := by
            change ψ (residueCoeff F L (c * Y * modInv B.val L * (C t * r.val)) +
              residueCoeff F (g * B.val) (X ^ (a - H) * θ * (C t * r.val)) -
              (C t * r.val).coeff (h - 1)) = ψ α
            have hrc_C : ∀ (M P : F[X]), M.Monic → residueCoeff F M (C t * P) = t * residueCoeff F M P := by
              intro M P hM; unfold residueCoeff
              have hdiv := (modByMonic_add_div P M).symm
              have hlt : (C t * (P %ₘ M)).degree < M.degree := by
                by_cases ht : t = 0
                · rw [ht, map_zero, zero_mul, degree_zero, degree_eq_natDegree hM.ne_zero]
                  exact WithBot.bot_lt_coe _
                · rw [degree_mul, degree_C ht, zero_add]; exact degree_modByMonic_lt P hM
              have hmod : (C t * P) %ₘ M = C t * (P %ₘ M) := by
                rw [show C t * P = M * (C t * (P /ₘ M)) + C t * (P %ₘ M) by
                  calc C t * P = C t * (P %ₘ M + M * (P /ₘ M)) := by rw [← hdiv]
                    _ = M * (C t * (P /ₘ M)) + C t * (P %ₘ M) := by ring,
                  add_modByMonic, (modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M _),
                  zero_add, (modByMonic_eq_self_iff hM).mpr hlt]
              rw [hmod, coeff_C_mul]
            rw [show c * Y * modInv B.val L * (C t * r.val) = C t * (c * Y * modInv B.val L * r.val) by ring,
              show X ^ (a - H) * θ * (C t * r.val) = C t * (X ^ (a - H) * θ * r.val) by ring,
              hrc_C L _ hLm, hrc_C (g * B.val) _ (hgm.mul B.2.1), coeff_C_mul]
            congr 1; dsimp only [t]; field_simp [hnz]
          exact hα (hlin.symm.trans (hall _))
        · intro hall r
          exact ψ.map_zero_eq_one ▸ congrArg ψ (hall r)
      by_cases hm : B ∈ GoodB
      · rw [ite_eq_left (htriv.mpr hm), ite_eq_left hm, card_V, Nat.cast_pow]
      · rw [ite_eq_right (mt htriv.mp hm), ite_eq_right hm]
    calc
      ‖∑ B ∈ S_B, β B * ∑ r : V F h, _‖
        = ‖∑ B ∈ S_B, β B * (if B ∈ GoodB then (Fintype.card F : ℂ) ^ h else 0)‖ := by
          congr 1; exact Finset.sum_congr rfl fun B hB => by rw [hinner B hB]
      _ = ‖∑ B ∈ GoodB, β B * (Fintype.card F : ℂ) ^ h‖ := by
          congr 1
          simp_rw [mul_ite, mul_zero]
          rw [← Finset.sum_filter (s := S_B)]
          refine Finset.sum_congr (by ext B; simp [GoodB, S_B]) (fun _ _ => rfl)
      _ ≤ ∑ B ∈ GoodB, ‖β B * (Fintype.card F : ℂ) ^ h‖ := norm_sum_le _ _
      _ ≤ ∑ _B ∈ GoodB, Bmax * q ^ h := Finset.sum_le_sum fun B _ => by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (hβ B) (by positivity)
      _ = Bmax * (GoodB.card : ℝ) * q ^ h := by simp; ring
  -- Bound `GoodB.card` via `B ∣ cY + L * K'` with `cY ≠ 0` and `K' + Q_θ ∈ M/V`.
  let cY : F[X] := (c * Y) %ₘ L
  have hcY_ne : cY ≠ 0 := fun hz => hLndvd ((modByMonic_eq_zero_iff_dvd hLm).mp hz)
  let Qθ : F[X] := (X ^ (a - H) * θ) /ₘ g
  let Rθ : F[X] := (X ^ (a - H) * θ) %ₘ g
  let Kset : Finset F[X] :=
    if s < a - H then
      (Finset.univ : Finset (M F (a - H - s))).image (fun K => K.val - Qθ)
    else
      {(if s = a - H then (1 : F[X]) else 0) - Qθ}
  have hKset_card : (Kset.card : ℝ) ≤ q ^ (a - H - min s (a - H)) := by
    dsimp only [Kset]
    by_cases hs_lt : s < a - H
    · rw [ite_eq_left hs_lt, min_eq_left hs_lt.le]
      have h1 : (((Finset.univ : Finset (M F (a - H - s))).image (fun K : M F (a - H - s) => K.val - Qθ)).card : ℝ) ≤
          (Fintype.card (M F (a - H - s)) : ℝ) := by exact_mod_cast Finset.card_image_le
      rwa [card_M, Nat.cast_pow] at h1
    · rw [ite_eq_right hs_lt, Finset.card_singleton, Nat.cast_one,
        min_eq_right (Nat.le_of_not_lt hs_lt), Nat.sub_self, pow_zero]
  have hGood_sub : GoodB.image Subtype.val ⊆ Kset.biUnion (fun K => monicDivisors (cY + L * K)) := by
    intro Bval hBval
    obtain ⟨B, hBgood, rfl⟩ := Finset.mem_image.mp hBval
    obtain ⟨hBS, hBchar⟩ := Finset.mem_filter.mp hBgood
    have hBcop : IsCoprime B.val L := (Finset.mem_filter.mp hBS).2
    let ξ : F[X] := (c * Y * modInv B.val L) %ₘ L
    let ρ : F[X] := (X ^ (a - H) * θ) %ₘ (g * B.val)
    let qθ : F[X] := (X ^ (a - H) * θ) /ₘ (g * B.val)
    have hGBm : (g * B.val).Monic := hgm.mul B.2.1
    have hGBLm : (g * B.val * L).Monic := hGBm.mul hLm
    have hGBd : (g * B.val).natDegree = s + b := by rw [hgm.natDegree_mul B.2.1, hgd, B.2.2]
    have hGBLd : (g * B.val * L).natDegree = s + b + L.natDegree := by
      rw [hGBm.natDegree_mul hLm, hGBd]
    have hξ_lt : ξ.degree < L.degree := degree_modByMonic_lt _ hLm
    have hρ_lt : ρ.degree < (g * B.val).degree := degree_modByMonic_lt _ hGBm
    let P : F[X] := g * B.val * ξ + L * ρ - (g * B.val * L) /ₘ X ^ h
    have hP_memV : P ∈ V F (g * B.val * L).natDegree := Polynomial.mem_degreeLT.mpr (by
      rw [← degree_eq_natDegree hGBLm.ne_zero]
      refine (degree_sub_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
      · by_cases hξ0 : ξ = 0
        · rw [hξ0, mul_zero, degree_zero, degree_eq_natDegree hGBLm.ne_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree (mul_ne_zero hGBm.ne_zero hξ0), natDegree_mul hGBm.ne_zero hξ0]
          have := (show ξ.degree < (L.natDegree : WithBot ℕ) by rwa [degree_eq_natDegree hLm.ne_zero] at hξ_lt)
          rw [degree_eq_natDegree hξ0, Nat.cast_lt] at this
          rw [degree_eq_natDegree hGBLm.ne_zero, Nat.cast_lt]; omega
      · by_cases hρ0 : ρ = 0
        · rw [hρ0, mul_zero, degree_zero, degree_eq_natDegree hGBLm.ne_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree (mul_ne_zero hLm.ne_zero hρ0), natDegree_mul hLm.ne_zero hρ0]
          have := (show ρ.degree < ((g * B.val).natDegree : WithBot ℕ) by rwa [degree_eq_natDegree hGBm.ne_zero] at hρ_lt)
          rw [degree_eq_natDegree hρ0, Nat.cast_lt] at this
          rw [degree_eq_natDegree hGBLm.ne_zero, Nat.cast_lt]; omega
      · have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
        have hlt_q : ((g * B.val * L) /ₘ X ^ h).degree < (g * B.val * L).degree := by
          have hdiv := (modByMonic_add_div (g * B.val * L) (X ^ h)).symm
          by_cases hq0 : (g * B.val * L) /ₘ X ^ h = 0
          · rw [hq0, degree_zero, degree_eq_natDegree hGBLm.ne_zero]; exact WithBot.bot_lt_coe _
          · have hrlt : ((g * B.val * L) %ₘ X ^ h).degree < (X ^ h * ((g * B.val * L) /ₘ X ^ h)).degree :=
              (degree_modByMonic_lt _ hXh).trans_le (by
                rw [degree_X_pow, degree_eq_natDegree (mul_ne_zero hXh.ne_zero hq0),
                  natDegree_mul hXh.ne_zero hq0, natDegree_X_pow]; exact_mod_cast Nat.le_add_right _ _)
            have hdeg := congrArg natDegree hdiv
            rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hXh.ne_zero hq0, natDegree_X_pow] at hdeg
            rw [degree_eq_natDegree hq0, degree_eq_natDegree hGBLm.ne_zero, Nat.cast_lt]; omega
        exact hlt_q)
    have hP_zero : ∀ k < h, residueCoeff F (g * B.val * L) (P * X ^ k) = 0 := fun k hk => by
      have hXk : (X ^ k : F[X]) ∈ V F h := Polynomial.mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast hk)
      have hc := hBchar ⟨X ^ k, hXk⟩
      have h1 : residueCoeff F (g * B.val * L) (g * B.val * ξ * X ^ k) =
          residueCoeff F L (c * Y * modInv B.val L * X ^ k) := by
        rw [show g * B.val * ξ * X ^ k = g * B.val * (ξ * X ^ k) by ring,
          residueCoeff_mul_left hGBm hLm hLpos]
        refine residueCoeff_eq_of_dvd_sub hLm ?_
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left (dvd_modByMonic_sub (c * Y * modInv B.val L) L) (X ^ k)
      have h2 : residueCoeff F (g * B.val * L) (L * ρ * X ^ k) =
          residueCoeff F (g * B.val) (X ^ (a - H) * θ * X ^ k) := by
        rw [mul_comm (g * B.val) L, show L * ρ * X ^ k = L * (ρ * X ^ k) by ring,
          residueCoeff_mul_left hLm hGBm (by omega)]
        refine residueCoeff_eq_of_dvd_sub hGBm ?_
        rw [← sub_mul]
        exact dvd_mul_of_dvd_left (dvd_modByMonic_sub (X ^ (a - H) * θ) (g * B.val)) (X ^ k)
      have h3 : residueCoeff F (g * B.val * L) (((g * B.val * L) /ₘ X ^ h) * X ^ k) =
          (X ^ k : F[X]).coeff (h - 1) := by
        rw [residueCoeff_divByMonic_X_pow hGBLm (by omega) hk, coeff_X_pow]
        by_cases hkeq : k = h - 1
        · simp [hkeq]
        · simp [hkeq, Ne.symm hkeq]
      dsimp only [P]
      rw [sub_mul, add_mul, show residueCoeff F (g * B.val * L) (g * B.val * ξ * X ^ k + L * ρ * X ^ k -
        (g * B.val * L) /ₘ X ^ h * X ^ k) =
          residueCoeff F (g * B.val * L) (g * B.val * ξ * X ^ k) +
          residueCoeff F (g * B.val * L) (L * ρ * X ^ k) -
          residueCoeff F (g * B.val * L) ((g * B.val * L) /ₘ X ^ h * X ^ k) by
        rw [sub_eq_add_neg, residueCoeff_add, residueCoeff_add, residueCoeff_neg, sub_eq_add_neg]]
      rw [h1, h2, h3]; exact hc
    have hP_small : P ∈ V F (a - H + L.natDegree) := by
      have := mem_V_sub_of_residueCoeff_X_pow_eq_zero hGBLm hP_memV (by omega) hP_zero
      rwa [show (g * B.val * L).natDegree - h = a - H + L.natDegree by omega] at this
    -- Extract `K` from `L ∣ B * ξ - cY` and set `K' := K - B * qθ`.
    have hBξ_sub : L ∣ B.val * ξ - cY := by
      have hd1 : L ∣ B.val * (ξ - c * Y * modInv B.val L) := dvd_mul_of_dvd_right (dvd_modByMonic_sub _ L) _
      have hd2 : L ∣ c * Y * (B.val * modInv B.val L - 1) := by
        have hm := modInv_mul_sub_one_dvd hBcop
        rw [mul_comm (modInv B.val L) B.val] at hm
        exact dvd_mul_of_dvd_right hm _
      have hd3 : L ∣ c * Y - cY := by simpa using dvd_neg.mpr (dvd_modByMonic_sub (c * Y) L)
      convert dvd_add (dvd_add hd1 hd2) hd3 using 1; ring
    obtain ⟨K, hKeq⟩ := hBξ_sub
    let K' : F[X] := K - B.val * qθ
    have hK'_dvd : B.val ∣ cY + L * K' := by
      refine ⟨ξ - L * qθ, ?_⟩
      dsimp only [K']
      linear_combination -hKeq
    have hK'_ne : cY + L * K' ≠ 0 := fun hz => hcY_ne (by
      have h1 : L ∣ cY := by
        have : cY = -(L * K') := by linear_combination hz
        rw [this]; exact dvd_neg.mpr (dvd_mul_right L K')
      exact modByMonic_eq_zero_iff_dvd hLm |>.mpr (by
        have h2 : L ∣ c * Y - cY := by simpa using dvd_neg.mpr (dvd_modByMonic_sub (c * Y) L)
        simpa [cY] using dvd_add h2 h1))
    -- Show `K' ∈ Kset`.
    have hK'_mem : K' ∈ Kset := by
      have hP_rew : P = g * cY + L * (g * K' + X ^ (a - H) * θ - g * (B.val /ₘ X ^ h)) -
          (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h := by
        -- Wait: write `g * B * L = X^h * (L * g * (B /ₘ X^h)) + L * g * (B %ₘ X^h)`!
        have hBdiv : B.val = B.val %ₘ X ^ h + X ^ h * (B.val /ₘ X ^ h) := (modByMonic_add_div B.val (X ^ h)).symm
        have hdivL : (g * B.val * L) /ₘ X ^ h =
            L * g * (B.val /ₘ X ^ h) + (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h := by
          have h1 : g * B.val * L =
              X ^ h * (L * g * (B.val /ₘ X ^ h)) + L * (g * (B.val %ₘ X ^ h)) := by
            conv_lhs => rw [hBdiv]
            ring
          have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
          have huniq := (modByMonic_add_div (L * (g * (B.val %ₘ X ^ h))) (X ^ h)).symm
          have htot : g * B.val * L = (L * (g * (B.val %ₘ X ^ h))) %ₘ X ^ h +
              X ^ h * (L * g * (B.val /ₘ X ^ h) + (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h) := by
            calc g * B.val * L = X ^ h * (L * g * (B.val /ₘ X ^ h)) + L * (g * (B.val %ₘ X ^ h)) := h1
              _ = X ^ h * (L * g * (B.val /ₘ X ^ h)) +
                    ((L * (g * (B.val %ₘ X ^ h))) %ₘ X ^ h +
                     X ^ h * ((L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h)) := by rw [← huniq]
              _ = _ := by ring
          have hlt := degree_modByMonic_lt (L * (g * (B.val %ₘ X ^ h))) hXh
          have hdiv_uniq : ∀ (a b q r : F[X]), b.Monic → a = r + b * q → r.degree < b.degree → a /ₘ b = q :=
            fun a b q r hb heq hr => by
              have hmod : a %ₘ b = r := by
                rw [heq, add_comm, add_modByMonic, (modByMonic_eq_zero_iff_dvd hb).mpr (dvd_mul_right b q),
                  zero_add, (modByMonic_eq_self_iff hb).mpr hr]
              have hsum := modByMonic_add_div a b
              rw [hmod] at hsum
              exact mul_left_cancel₀ hb.ne_zero (by linear_combination hsum + heq)
          exact hdiv_uniq _ _ _ _ hXh htot hlt
        have hρ_eq : ρ = X ^ (a - H) * θ - g * B.val * qθ := by
          have := modByMonic_add_div (X ^ (a - H) * θ) (g * B.val); linear_combination this
        dsimp only [P, K']
        rw [hdivL, hρ_eq]
        linear_combination g * hKeq
      have hrem_deg : ((L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h).degree < ((s + L.natDegree : ℕ) : WithBot ℕ) := by
        have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
        by_cases hz : (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h = 0
        · simp [hz]
        · have hdiv := (modByMonic_add_div (L * (g * (B.val %ₘ X ^ h))) (X ^ h)).symm
          have hnum_lt : (L * (g * (B.val %ₘ X ^ h))).degree < ((L.natDegree + s + h : ℕ) : WithBot ℕ) := by
            by_cases hbr0 : B.val %ₘ X ^ h = 0
            · simp [hbr0]
            · have hbrlt : (B.val %ₘ X ^ h).natDegree < h := by
                have := degree_modByMonic_lt B.val hXh
                rwa [degree_X_pow, degree_eq_natDegree hbr0, Nat.cast_lt] at this
              rw [degree_eq_natDegree (mul_ne_zero hLm.ne_zero (mul_ne_zero hgm.ne_zero hbr0)),
                natDegree_mul hLm.ne_zero (mul_ne_zero hgm.ne_zero hbr0),
                natDegree_mul hgm.ne_zero hbr0, hgd, Nat.cast_lt]; omega
          have hrlt : ((L * (g * (B.val %ₘ X ^ h))) %ₘ X ^ h).degree <
              (X ^ h * ((L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h)).degree :=
            (degree_modByMonic_lt _ hXh).trans_le (by
              rw [degree_X_pow, degree_eq_natDegree (mul_ne_zero hXh.ne_zero hz),
                natDegree_mul hXh.ne_zero hz, natDegree_X_pow]; exact_mod_cast Nat.le_add_right _ _)
          have hdeg := congrArg natDegree hdiv
          rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hXh.ne_zero hz, natDegree_X_pow] at hdeg
          have hnl : (L * (g * (B.val %ₘ X ^ h))).natDegree < L.natDegree + s + h := by
            have hbrne : B.val %ₘ X ^ h ≠ 0 := fun h0 => hz (by rw [h0, mul_zero, mul_zero, zero_divByMonic])
            have hne := mul_ne_zero hLm.ne_zero (mul_ne_zero hgm.ne_zero hbrne)
            rwa [degree_eq_natDegree hne, Nat.cast_lt] at hnum_lt
          rw [degree_eq_natDegree hz, Nat.cast_lt]; omega
      have hgcY_deg : (g * cY).degree < ((s + L.natDegree : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hgm.ne_zero hcY_ne), natDegree_mul hgm.ne_zero hcY_ne, hgd]
        have hclt : cY.natDegree < L.natDegree := by
          have := degree_modByMonic_lt (c * Y) hLm
          rwa [degree_eq_natDegree hLm.ne_zero, degree_eq_natDegree hcY_ne, Nat.cast_lt] at this
        exact_mod_cast (by omega : s + cY.natDegree < s + L.natDegree)
      have hLmul_deg : (L * (g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ)).degree <
          ((max (a - H) s + L.natDegree : ℕ) : WithBot ℕ) := by
        have hEq : L * (g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ) =
            P - g * cY + (L * (g * (B.val %ₘ X ^ h))) /ₘ X ^ h := by
          have hθ : X ^ (a - H) * θ = Rθ + g * Qθ := (modByMonic_add_div (X ^ (a - H) * θ) g).symm
          rw [hP_rew]; rw [hθ]; ring
        rw [hEq]
        refine (degree_add_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · exact (Polynomial.mem_degreeLT.mp hP_small).trans_le (by exact_mod_cast (by omega : a - H + L.natDegree ≤ max (a - H) s + L.natDegree))
        · exact hgcY_deg.trans_le (by exact_mod_cast (by omega : s + L.natDegree ≤ max (a - H) s + L.natDegree))
        · exact hrem_deg.trans_le (by exact_mod_cast (by omega : s + L.natDegree ≤ max (a - H) s + L.natDegree))
      have hW_deg : (g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ).degree < ((max (a - H) s : ℕ) : WithBot ℕ) := by
        by_cases hW0 : g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ = 0
        · simp [hW0]
        · rw [degree_eq_natDegree (mul_ne_zero hLm.ne_zero hW0), natDegree_mul hLm.ne_zero hW0, Nat.cast_lt] at hLmul_deg
          rw [degree_eq_natDegree hW0, Nat.cast_lt]; omega
      have hRθ_deg : Rθ.degree < ((max (a - H) s : ℕ) : WithBot ℕ) :=
        (degree_modByMonic_lt _ hgm).trans_le (by rw [degree_eq_natDegree hgm.ne_zero, hgd]; exact_mod_cast le_max_right _ _)
      have hdiff_deg : (g * (K' - B.val /ₘ X ^ h + Qθ)).degree < ((max (a - H) s : ℕ) : WithBot ℕ) := by
        rw [show g * (K' - B.val /ₘ X ^ h + Qθ) = (g * (K' - B.val /ₘ X ^ h + Qθ) + Rθ) - Rθ by ring]
        exact (degree_sub_le _ _).trans_lt (max_lt hW_deg hRθ_deg)
      dsimp only [Kset]
      by_cases hs_lt : s < a - H
      · rw [ite_eq_left hs_lt]
        have hmax : max (a - H) s = a - H := max_eq_left hs_lt.le
        rw [hmax] at hdiff_deg
        have hqB : B.val /ₘ X ^ h ∈ M F (a - H - s) := by
          have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
          have hrem : (B.val %ₘ X ^ h).degree < B.val.degree :=
            (degree_modByMonic_lt B.val hXh).trans_le (by
              rw [degree_X_pow, degree_eq_natDegree B.2.1.ne_zero, B.2.2]; exact_mod_cast (by omega))
          have hdiv := (modByMonic_add_div B.val (X ^ h)).symm
          have hmulm : (X ^ h * (B.val /ₘ X ^ h)).Monic := by
            rw [show X ^ h * (B.val /ₘ X ^ h) = B.val - B.val %ₘ X ^ h by linear_combination -hdiv]
            exact B.2.1.sub_of_left hrem
          have hqm := hXh.of_mul_monic_left hmulm
          refine ⟨hqm, ?_⟩
          have hrlt : (B.val %ₘ X ^ h).degree < (X ^ h * (B.val /ₘ X ^ h)).degree :=
            (degree_modByMonic_lt B.val hXh).trans_le (by
              rw [degree_X_pow, degree_eq_natDegree hmulm.ne_zero, natDegree_mul hXh.ne_zero hqm.ne_zero,
                natDegree_X_pow]; exact_mod_cast Nat.le_add_right _ _)
          have hdeg := congrArg natDegree hdiv
          rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hXh.ne_zero hqm.ne_zero,
            natDegree_X_pow, B.2.2] at hdeg
          omega
        have hδ_lt : (K' - B.val /ₘ X ^ h + Qθ).degree < ((a - H - s : ℕ) : WithBot ℕ) := by
          by_cases hz : K' - B.val /ₘ X ^ h + Qθ = 0
          · simp [hz]
          · rw [degree_eq_natDegree (mul_ne_zero hgm.ne_zero hz), natDegree_mul hgm.ne_zero hz, hgd, Nat.cast_lt] at hdiff_deg
            rw [degree_eq_natDegree hz, Nat.cast_lt]; omega
        have hKq_M : K' + Qθ ∈ M F (a - H - s) := by
          rw [mem_M_iff_sub_X_pow_mem_V]
          rw [show K' + Qθ - X ^ (a - H - s) = (K' - B.val /ₘ X ^ h + Qθ) + (B.val /ₘ X ^ h - X ^ (a - H - s)) by ring]
          exact (V F (a - H - s)).add_mem (Polynomial.mem_degreeLT.mpr hδ_lt)
            ((mem_M_iff_sub_X_pow_mem_V _).mp hqB)
        exact Finset.mem_image.mpr ⟨⟨K' + Qθ, hKq_M⟩, Finset.mem_univ _, by ring⟩
      · rw [ite_eq_right hs_lt, Finset.mem_singleton]
        have hmax : max (a - H) s = s := max_eq_right (Nat.le_of_not_lt hs_lt)
        rw [hmax] at hdiff_deg
        have hzero : K' - B.val /ₘ X ^ h + Qθ = 0 := by
          by_contra hne
          rw [degree_eq_natDegree (mul_ne_zero hgm.ne_zero hne), natDegree_mul hgm.ne_zero hne, hgd, Nat.cast_lt] at hdiff_deg
          omega
        have hqval : B.val /ₘ X ^ h = if s = a - H then (1 : F[X]) else 0 := by
          have hXh : (X ^ h : F[X]).Monic := monic_X_pow h
          by_cases hseq : s = a - H
          · rw [ite_eq_left hseq]
            have hbh : b = h := by omega
            have hsub : B.val - X ^ h ∈ V F h := by
              rw [← hbh]; exact (mem_M_iff_sub_X_pow_mem_V _).mp B.2
            have htot : B.val = (B.val - X ^ h) + X ^ h * 1 := by ring
            have hlt : (B.val - X ^ h).degree < (X ^ h : F[X]).degree := by
              rw [degree_X_pow]; exact Polynomial.mem_degreeLT.mp hsub
            have hmod : B.val %ₘ X ^ h = B.val - X ^ h := by
              have hstep : (X ^ h * 1 + (B.val - X ^ h)) %ₘ X ^ h = B.val - X ^ h := by
                rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hXh).mpr (dvd_mul_right _ _),
                  zero_add, (modByMonic_eq_self_iff hXh).mpr hlt]
              have heqB : B.val = X ^ h * 1 + (B.val - X ^ h) := by ring
              calc B.val %ₘ X ^ h = (X ^ h * 1 + (B.val - X ^ h)) %ₘ X ^ h := congrArg (· %ₘ X ^ h) heqB
                _ = B.val - X ^ h := hstep
            have hsum := modByMonic_add_div B.val (X ^ h)
            rw [hmod] at hsum
            exact mul_left_cancel₀ hXh.ne_zero (by linear_combination hsum - htot)
          · rw [ite_eq_right hseq]
            have hbh : b < h := by omega
            have hlt : B.val.degree < (X ^ h : F[X]).degree := by
              rw [degree_X_pow, degree_eq_natDegree B.2.1.ne_zero, B.2.2]; exact_mod_cast hbh
            exact (divByMonic_eq_zero_iff hXh).mpr hlt
        linear_combination hzero + hqval
    refine Finset.mem_biUnion.mpr ⟨K', hK'_mem, ?_⟩
    exact (mem_monicDivisors_iff hK'_ne).mpr ⟨B.2.1, hK'_dvd⟩
  -- Bound `deg (cY + L * K)` for every `K ∈ Kset`.
  have hK_div_le : ∀ K ∈ Kset, ((monicDivisors (cY + L * K)).card : ℝ) ≤
      Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ)) := by
    intro K hK
    by_cases hz : cY + L * K = 0
    · rw [hz]
      have h0 : (monicDivisors (0 : F[X])).card = 0 := by simp [monicDivisors]
      rw [h0, Nat.cast_zero]; positivity
    · refine (hdiv (cY + L * K) hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left ?_ hε₁)) hCdiv)
      have hQθ_le : Qθ.natDegree ≤ a - H + θ.natDegree := by
        by_cases hq0 : Qθ = 0
        · simp [hq0]
        · have hdivQ := (modByMonic_add_div (X ^ (a - H) * θ) g).symm
          have hrlt : Rθ.degree < (g * Qθ).degree :=
            (degree_modByMonic_lt _ hgm).trans_le (by
              rw [degree_eq_natDegree hgm.ne_zero, degree_eq_natDegree (mul_ne_zero hgm.ne_zero hq0),
                natDegree_mul hgm.ne_zero hq0]; exact_mod_cast Nat.le_add_right _ _)
          have hdeg := congrArg natDegree hdivQ
          rw [natDegree_add_eq_right_of_degree_lt hrlt, natDegree_mul hgm.ne_zero hq0] at hdeg
          have hθ_ne : θ ≠ 0 := fun h0 => hq0 (by simp [Qθ, h0])
          rw [natDegree_mul (monic_X_pow _).ne_zero hθ_ne, natDegree_X_pow] at hdeg
          omega
      have hK_deg : K.natDegree ≤ a - H + θ.natDegree + 1 := by
        dsimp only [Kset] at hK
        by_cases hs_lt : s < a - H
        · rw [ite_eq_left hs_lt] at hK
          obtain ⟨M0, _, rfl⟩ := Finset.mem_image.mp hK
          exact (natDegree_sub_le _ _).trans (max_le (by rw [M0.2.2]; omega) (by omega))
        · rw [ite_eq_right hs_lt, Finset.mem_singleton] at hK
          subst hK
          refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
          split_ifs <;> simp
      have hcY_deg : cY.natDegree < L.natDegree := by
        have := degree_modByMonic_lt (c * Y) hLm
        rwa [degree_eq_natDegree hLm.ne_zero, degree_eq_natDegree hcY_ne, Nat.cast_lt] at this
      have htot_deg : (cY + L * K).natDegree ≤ L.natDegree + (a - H) + θ.natDegree + 1 := by
        refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
        by_cases hK0 : K = 0
        · simp [hK0]
        · rw [natDegree_mul hLm.ne_zero hK0]; omega
      exact_mod_cast htot_deg
  have hGood_card : (GoodB.card : ℝ) ≤
      Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ)) *
        q ^ (a - H - min s (a - H)) := by
    have hinj : (GoodB.image Subtype.val).card = GoodB.card :=
      Finset.card_image_of_injective GoodB Subtype.val_injective
    have hnat : GoodB.card ≤ ∑ K ∈ Kset, (monicDivisors (cY + L * K)).card := by
      rw [← hinj]
      exact (Finset.card_le_card hGood_sub).trans Finset.card_biUnion_le
    calc
      (GoodB.card : ℝ) ≤ ∑ K ∈ Kset, ((monicDivisors (cY + L * K)).card : ℝ) := by
        simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ).mpr hnat)
      _ ≤ ∑ _K ∈ Kset, Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hK_div_le
      _ = (Kset.card : ℝ) * (Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) := by
        simp
      _ ≤ q ^ (a - H - min s (a - H)) *
            (Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hKset_card (by positivity)
      _ = _ := by ring
  have hpow_comb : q ^ (a - H - min s (a - H)) * q ^ h = q ^ (a - u - min s (a - H)) := by
    rw [← pow_add]; congr 1; omega
  calc
    ‖(∑ B ∈ S_B, β B * ∑ r : V F h, _) - (∑ B ∈ S_B, β B)‖
      ≤ ‖∑ B ∈ S_B, β B * ∑ r : V F h, _‖ + ‖∑ B ∈ S_B, β B‖ := norm_sub_le _ _
    _ ≤ Bmax * (GoodB.card : ℝ) * q ^ h + Bmax * q ^ (a - u - min s (a - H)) :=
        add_le_add hfull_eq h0_bound
    _ ≤ Bmax * (Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ)) *
          q ^ (a - H - min s (a - H))) * q ^ h + Bmax * q ^ (a - u - min s (a - H)) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGood_card hBmax) (by positivity)) le_rfl
    _ = Bmax * (Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) *
          (q ^ (a - H - min s (a - H)) * q ^ h) + Bmax * q ^ (a - u - min s (a - H)) := by ring
    _ = Bmax * (1 + Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.natDegree + 1 : ℕ) : ℝ))) *
          q ^ (a - u - min s (a - H)) := by rw [hpow_comb]; ring

/-- **Unconditional Row `L²` Bound (`main.tex` line 608)**:
For monic `g, L` (`c ≠ 0`), `L_ν = L / gcd(L, c)` of degree `ℓ_ν = deg L - deg gcd(L, c)`,
`ψ ≠ 1`, and `∀ B, ‖β B‖ ≤ Bmax`:
`q^{-deg L} * ∑_{Y ∈ V F (deg L)} ‖rowZ Y‖² ≤ 2 * Bmax² * (b + 1) * τ(L_ν) * q^(2(b+h) - min ℓ_ν (b+h))`. -/
theorem rowZ_l2_bound [Fintype F] {b h a H : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (g : F[X]) {L c : F[X]} (hLm : L.Monic) (θ : F[X])
    (β : M F b → ℂ) {Bmax : ℝ} (hBmax : 0 ≤ Bmax) (hβ : ∀ B, ‖β B‖ ≤ Bmax) :
    let ℓν : ℕ := L.natDegree - (EuclideanDomain.gcd L c).natDegree
    let Lν : F[X] := normalize (L / EuclideanDomain.gcd L c)
    ((Fintype.card F : ℝ) ^ L.natDegree)⁻¹ *
        ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 ≤
      2 * Bmax ^ 2 * ((b : ℝ) + 1) * ((monicDivisors Lν).card : ℝ) *
        (Fintype.card F : ℝ) ^ (2 * (b + h) - min ℓν (b + h)) := by
  dsimp only
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let G := EuclideanDomain.gcd L c
  have hGne : G ≠ 0 := fun hz => hLm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left L c))
  let Lν : F[X] := normalize (L / G)
  have hLνm : Lν.Monic := Polynomial.monic_normalize (fun hz => hLm.ne_zero (by
    have := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L c)
    rw [hz, mul_zero] at this; exact this.symm))
  have hLνd : Lν.natDegree = L.natDegree - G.natDegree := by
    rw [(nf_and_deg_normalize (fun hz => hLm.ne_zero (by
      have := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L c)
      rw [hz, mul_zero] at this; exact this.symm))).2]
    have hmul := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L c)
    have hqne : L / G ≠ 0 := fun hz => hLm.ne_zero (by rw [hz, mul_zero] at hmul; exact hmul.symm)
    have hdeg := congrArg natDegree hmul
    rw [natDegree_mul hGne hqne] at hdeg; omega
  set ℓν : ℕ := L.natDegree - G.natDegree
  -- Expand `∑_{Y ∈ V F (deg L)} ‖rowZ Y‖²` via orthogonality.
  let S := ((Finset.univ : Finset (M F b)).filter (fun B => IsCoprime B.val L)) ×ˢ
    ((Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0))
  let γ (p : M F b × V F h) : ℂ :=
    β p.1 * ψ (-(p.2.val.coeff (h - 1))) * residueChar F ψ (g * p.1.val) (X ^ (a - H) * θ * p.2.val)
  have hγ_le : ∀ p : M F b × V F h, ‖γ p‖ ≤ Bmax := fun p => by
    have hna : ∀ x : F, ‖ψ x‖ = 1 := fun x => by
      have h0 : Fintype.card F • x = 0 := by
        have hpow : (Multiplicative.ofAdd x) ^ Fintype.card (Multiplicative F) = 1 := pow_card_eq_one
        have hcard : Fintype.card (Multiplicative F) = Fintype.card F :=
          Fintype.card_congr Multiplicative.toAdd
        rw [hcard, ← ofAdd_nsmul] at hpow
        exact Multiplicative.ofAdd.injective hpow
      have hpow : (ψ x) ^ Fintype.card F = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, h0, AddChar.map_zero_eq_one]
      exact Complex.norm_eq_one_of_pow_eq_one hpow (Fintype.card_ne_zero (α := F))
    dsimp only [γ]
    rw [norm_mul, norm_mul, hna _, residueChar, hna _, mul_one, mul_one]
    exact hβ p.1
  have hrow_rew : ∀ Y : F[X],
      rowZ (b := b) (h := h) ψ g L c θ a H β Y =
        ∑ p ∈ S, γ p * residueChar F ψ L (Y * (c * p.2.val * modInv p.1.val L)) := fun Y => by
    unfold rowZ
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [γ]
    have hEq : Y * (c * r.val * modInv B.val L) = c * Y * r.val * modInv B.val L := by ring
    rw [hEq]; ring
  have hEq_C : ((∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ L.natDegree *
        ∑ p₁ ∈ S, ∑ p₂ ∈ S,
          if Lν ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val then γ p₁ * conj (γ p₂) else 0 := by
    have hnorm2 : ∀ Y : V F L.natDegree,
        ((‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 : ℝ) : ℂ) =
          ∑ p₁ ∈ S, ∑ p₂ ∈ S, γ p₁ * conj (γ p₂) *
            residueChar F ψ L (Y.val * (c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L))) := fun Y => by
      have h2 : ((‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 : ℝ) : ℂ) =
          rowZ (b := b) (h := h) ψ g L c θ a H β Y.val *
            conj (rowZ (b := b) (h := h) ψ g L c θ a H β Y.val) := by
        rw [Complex.mul_conj']; push_cast; rfl
      rw [h2, hrow_rew Y.val, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [map_mul, conj_residueChar]
      have hadd : residueChar F ψ L (Y.val * (c * p₁.2.val * modInv p₁.1.val L)) *
          residueChar F ψ L (-(Y.val * (c * p₂.2.val * modInv p₂.1.val L))) =
          residueChar F ψ L (Y.val * (c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L))) := by
        rw [← residueChar_add]; congr 1; ring
      calc _ = γ p₁ * conj (γ p₂) * (residueChar F ψ L (Y.val * (c * p₁.2.val * modInv p₁.1.val L)) *
              residueChar F ψ L (-(Y.val * (c * p₂.2.val * modInv p₂.1.val L)))) := by ring
        _ = _ := by rw [hadd]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm2]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rw [← Finset.mul_sum, sum_V_residueChar_eq_ite ψ hψ ⟨hLm, rfl⟩]
    have hcop1 : IsCoprime p₁.1.val L := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have hcop2 : IsCoprime p₂.1.val L := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    have hdvd_iff : L ∣ c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L) ↔
        Lν ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val := by
      have h1 : L ∣ c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L) ↔
          L ∣ c * (p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val) := by
        have hm1 : L ∣ p₁.1.val * modInv p₁.1.val L - 1 := by
          simpa only [mul_comm] using modInv_mul_sub_one_dvd hcop1
        have hm2 : L ∣ p₂.1.val * modInv p₂.1.val L - 1 := by
          simpa only [mul_comm] using modInv_mul_sub_one_dvd hcop2
        have hrel : L ∣ (p₁.1.val * p₂.1.val) * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L) -
            (p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val) := by
          convert dvd_sub (dvd_mul_of_dvd_right hm1 (p₁.2.val * p₂.1.val))
            (dvd_mul_of_dvd_right hm2 (p₂.2.val * p₁.1.val)) using 1; ring
        have hcrel : L ∣ (p₁.1.val * p₂.1.val) * (c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L)) -
            c * (p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val) := by
          convert dvd_mul_of_dvd_right hrel c using 1; ring
        constructor
        · intro hd
          convert dvd_sub (dvd_mul_of_dvd_right hd (p₁.1.val * p₂.1.val)) hcrel using 1; ring
        · intro hd
          have hmul : L ∣ (p₁.1.val * p₂.1.val) * (c * (p₁.2.val * modInv p₁.1.val L - p₂.2.val * modInv p₂.1.val L)) := by
            convert dvd_add hd hcrel using 1; ring
          exact (hcop1.mul_left hcop2).symm.dvd_of_dvd_mul_left hmul
      rw [h1]
      have hLG := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L c)
      have hcG := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_right L c)
      have hcop_red : IsCoprime (L / G) (c / G) := by
        by_contra hnot
        have hLqne : L / G ≠ 0 := fun hz => hLm.ne_zero (by rw [hz, mul_zero] at hLG; exact hLG.symm)
        obtain ⟨p, hpi, hpL, hpc⟩ := exists_irred_dvd_of_not_coprime hnot hLqne
        have hpG : G * p ∣ G := EuclideanDomain.dvd_gcd
          (hLG ▸ mul_dvd_mul_left G hpL) (hcG ▸ mul_dvd_mul_left G hpc)
        have hpu : IsUnit p := isUnit_of_dvd_one (by
          obtain ⟨t, ht⟩ := hpG
          have : p * t = 1 := mul_left_cancel₀ hGne (by linear_combination -ht)
          exact ⟨t, this.symm⟩)
        exact hpi.not_isUnit hpu
      have h2 : L ∣ c * (p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val) ↔
          L / G ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val := by
        conv_lhs => rw [← hLG, ← hcG]
        rw [mul_assoc, mul_dvd_mul_iff_left hGne]
        exact ⟨fun hd => hcop_red.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd _⟩
      rw [h2]
      exact (normalize_associated (L / G)).dvd_iff_dvd_left.symm
    by_cases hd : Lν ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val
    · rw [ite_eq_left (hdvd_iff.mpr hd), ite_eq_left hd]; ring
    · rw [ite_eq_right (mt hdvd_iff.mp hd), ite_eq_right hd, mul_zero, mul_zero]
  -- Cancel `q^deg L` and bound the pair count `C_pair`.
  let PairSet := (S ×ˢ S).filter fun x => Lν ∣ x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val
  have hLHS_le : ((Fintype.card F : ℝ) ^ L.natDegree)⁻¹ *
      ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 ≤
        Bmax ^ 2 * (PairSet.card : ℝ) := by
    have hqL_pos : 0 < q ^ L.natDegree := pow_pos hq0 _
    have hsum_nn : 0 ≤ ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbound : ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 ≤
        q ^ L.natDegree * (Bmax ^ 2 * (PairSet.card : ℝ)) := by
      have h1 : (∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2) =
          ‖((∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hsum_nn]
      rw [h1, hEq_C, norm_mul, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ hqL_pos.le
      have hflat : (∑ p₁ ∈ S, ∑ p₂ ∈ S,
          if Lν ∣ p₁.2.val * p₂.1.val - p₂.2.val * p₁.1.val then γ p₁ * conj (γ p₂) else 0) =
          ∑ x ∈ PairSet, γ x.1 * conj (γ x.2) := by
        rw [← Finset.sum_product', Finset.sum_filter]
      rw [hflat]
      calc
        ‖∑ x ∈ PairSet, γ x.1 * conj (γ x.2)‖
          ≤ ∑ x ∈ PairSet, ‖γ x.1 * conj (γ x.2)‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ PairSet, Bmax ^ 2 := Finset.sum_le_sum fun x _ => by
            rw [norm_mul, Complex.norm_conj]
            calc ‖γ x.1‖ * ‖γ x.2‖ ≤ Bmax * Bmax := mul_le_mul (hγ_le _) (hγ_le _) (norm_nonneg _) hBmax
              _ = Bmax ^ 2 := by ring
        _ = Bmax ^ 2 * (PairSet.card : ℝ) := by simp; ring
    have := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hqL_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hqL_pos.ne', one_mul] at this
  -- Split `PairSet` into diagonal (`r₁ B₂ = r₂ B₁`) and off-diagonal (`r₁ B₂ ≠ r₂ B₁`).
  let Diag := PairSet.filter fun x => x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val = 0
  let Off := PairSet.filter fun x => x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val ≠ 0
  have hsplit : PairSet.card ≤ Diag.card + Off.card := by
    have := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not PairSet PairSet
      (fun x => x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val = 0))
    rw [Finset.filter_union_filter_not_eq] at this; exact this.le
  -- Bound `Diag.card ≤ (b + 1) * q^(b + h)`.
  have hDiag : Diag.card ≤ (b + 1) * (Fintype.card F) ^ (b + h) := by
    let Fiber (e : ℕ) := Diag.filter fun x => (EuclideanDomain.gcd x.1.1.val x.1.2.val).natDegree = e
    have hpart : Diag.card ≤ ∑ e ∈ range (b + 1), (Fiber e).card := by
      rw [← Finset.card_biUnion (fun e₁ _ e₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      refine Finset.card_le_card fun x hx => Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr ?_,
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      have hdvd := EuclideanDomain.gcd_dvd_left x.1.1.val x.1.2.val
      have := natDegree_le_of_dvd hdvd x.1.1.2.1.ne_zero
      rw [x.1.1.2.2] at this; omega
    have hF_le : ∀ e ∈ range (b + 1), (Fiber e).card ≤ (Fintype.card F) ^ (b + h) := fun e he => by
      have heb : e ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      by_cases heh : e < h
      · -- Map `x ↦ (d, B₀, r₀, d')` where `B₁ = d B₀`, `r₁ = d r₀`, `B₂ = d' B₀` (`r₂ = d' r₀` forced!).
        let φ (x : (M F b × V F h) × (M F b × V F h)) :
            M F e × M F (b - e) × V F (h - e) × M F e :=
          let d := normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)
          if h1 : d.natDegree = e ∧ d ∣ x.1.1.val ∧ d ∣ x.1.2.val ∧
              (x.1.1.val / d).natDegree = b - e ∧ (x.1.1.val / d).Monic ∧
              x.1.2.val / d ∈ V F (h - e) ∧
              x.2.1.val / (x.1.1.val / d) ∈ M F e then
            (⟨d, Polynomial.monic_normalize (fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))), h1.1⟩,
             ⟨x.1.1.val / d, h1.2.2.2.2.1, h1.2.2.2.1⟩,
             ⟨x.1.2.val / d, h1.2.2.2.2.2.1⟩,
             ⟨x.2.1.val / (x.1.1.val / d), h1.2.2.2.2.2.2⟩)
          else
            (⟨X ^ e, monic_X_pow e, natDegree_X_pow e⟩,
             ⟨X ^ (b - e), monic_X_pow _, natDegree_X_pow _⟩, 0,
             ⟨X ^ e, monic_X_pow e, natDegree_X_pow e⟩)
        have hok : ∀ x ∈ Fiber e,
            let d := normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)
            d.natDegree = e ∧ d ∣ x.1.1.val ∧ d ∣ x.1.2.val ∧
            (x.1.1.val / d).natDegree = b - e ∧ (x.1.1.val / d).Monic ∧
            x.1.2.val / d ∈ V F (h - e) ∧
            x.2.1.val / (x.1.1.val / d) ∈ M F e ∧
            (x.1.1.val / d) ∣ x.2.1.val := fun x hx => by
          obtain ⟨hxd, hxe⟩ := Finset.mem_filter.mp hx
          have hr1ne : x.1.2.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxd).1).1).1).2).2
          have hgeq : x.1.2.val * x.2.1.val = x.2.2.val * x.1.1.val := sub_eq_zero.mp (Finset.mem_filter.mp hxd).2
          let g0 := EuclideanDomain.gcd x.1.1.val x.1.2.val
          have hg0ne : g0 ≠ 0 := fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
          let d := normalize g0
          have hdm : d.Monic := Polynomial.monic_normalize hg0ne
          have hdd : d.natDegree = e := (nf_and_deg_normalize hg0ne).2.trans hxe
          have hdB1 : d ∣ x.1.1.val := (normalize_associated g0).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
          have hdr1 : d ∣ x.1.2.val := (normalize_associated g0).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
          have hB1m := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdB1
          have hr1m := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdr1
          have hB0m : (x.1.1.val / d).Monic := hdm.of_mul_monic_left (hB1m.symm ▸ x.1.1.2.1)
          have hB0d : (x.1.1.val / d).natDegree = b - e := by
            have := congrArg natDegree hB1m; rw [hdm.natDegree_mul hB0m, hdd, x.1.1.2.2] at this; omega
          have hr0ne : x.1.2.val / d ≠ 0 := fun hz => hr1ne (by rw [hz, mul_zero] at hr1m; exact hr1m.symm)
          have hr0V : x.1.2.val / d ∈ V F (h - e) := Polynomial.mem_degreeLT.mpr (by
            have hr1lt : x.1.2.val.natDegree < h := by
              have := Polynomial.mem_degreeLT.mp x.1.2.2; rwa [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
            have := congrArg natDegree hr1m; rw [natDegree_mul hdm.ne_zero hr0ne, hdd] at this
            rw [degree_eq_natDegree hr0ne, Nat.cast_lt]; omega)
          have hcop : IsCoprime (x.1.1.val / d) (x.1.2.val / d) := by
            by_contra hnot
            obtain ⟨p, hpi, hpB, hpr⟩ := exists_irred_dvd_of_not_coprime hnot hB0m.ne_zero
            have hpG : d * p ∣ g0 := EuclideanDomain.dvd_gcd
              (hB1m ▸ mul_dvd_mul_left d hpB) (hr1m ▸ mul_dvd_mul_left d hpr)
            have hpG' : d * p ∣ d := hpG.trans (normalize_associated g0).symm.dvd
            obtain ⟨t, ht⟩ := hpG'
            exact hpi.not_isUnit (isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hdm.ne_zero (by linear_combination -ht)).symm⟩)
          have hB0_dvd : x.1.1.val / d ∣ x.2.1.val := by
            have hmul : (x.1.1.val / d) ∣ (x.1.2.val / d) * x.2.1.val := by
              refine ⟨x.2.2.val, mul_left_cancel₀ hdm.ne_zero ?_⟩
              calc d * ((x.1.2.val / d) * x.2.1.val) = x.1.2.val * x.2.1.val := by rw [← mul_assoc, hr1m]
                _ = x.2.2.val * x.1.1.val := hgeq
                _ = x.2.2.val * (d * (x.1.1.val / d)) := by rw [hB1m]
                _ = d * ((x.1.1.val / d) * x.2.2.val) := by ring
            exact hcop.dvd_of_dvd_mul_left hmul
          have hd'mul := EuclideanDomain.mul_div_cancel' hB0m.ne_zero hB0_dvd
          have hd'm : (x.2.1.val / (x.1.1.val / d)).Monic := hB0m.of_mul_monic_left (hd'mul.symm ▸ x.2.1.2.1)
          have hd'd : (x.2.1.val / (x.1.1.val / d)).natDegree = e := by
            have := congrArg natDegree hd'mul; rw [hB0m.natDegree_mul hd'm, hB0d, x.2.1.2.2] at this; omega
          exact ⟨hdd, hdB1, hdr1, hB0d, hB0m, hr0V, ⟨hd'm, hd'd⟩, hB0_dvd⟩
        have hinj : Set.InjOn φ (Fiber e : Set _) := fun x₁ hx₁ x₂ hx₂ hEq => by
          have o₁ := hok x₁ hx₁; have o₂ := hok x₂ hx₂
          dsimp only [φ] at hEq
          rw [dite_eq_left ⟨o₁.1, o₁.2.1, o₁.2.2.1, o₁.2.2.2.1, o₁.2.2.2.2.1, o₁.2.2.2.2.2.1, o₁.2.2.2.2.2.2.1⟩,
              dite_eq_left ⟨o₂.1, o₂.2.1, o₂.2.2.1, o₂.2.2.2.1, o₂.2.2.2.2.1, o₂.2.2.2.2.2.1, o₂.2.2.2.2.2.2.1⟩] at hEq
          have hdEq : normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
              normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun t => t.1.val) hEq
          have hB0Eq : x₁.1.1.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
              x₂.1.1.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun t => t.2.1.val) hEq
          have hr0Eq : x₁.1.2.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
              x₂.1.2.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun t => t.2.2.1.val) hEq
          have hd'Eq : x₁.2.1.val / (x₁.1.1.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val)) =
              x₂.2.1.val / (x₂.1.1.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val)) := congrArg (fun t => t.2.2.2.val) hEq
          have hB1 : x₁.1.1.val = x₂.1.1.val := by
            have e1 := EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize (fun hz => x₁.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _)))).ne_zero o₁.2.1
            have e2 := EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize (fun hz => x₂.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _)))).ne_zero o₂.2.1
            rw [← e1, ← e2]; exact congrArg₂ (· * ·) hdEq hB0Eq
          have hr1 : x₁.1.2.val = x₂.1.2.val := by
            have e1 := EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize (fun hz => x₁.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _)))).ne_zero o₁.2.2.1
            have e2 := EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize (fun hz => x₂.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _)))).ne_zero o₂.2.2.1
            rw [← e1, ← e2]; exact congrArg₂ (· * ·) hdEq hr0Eq
          have hB2 : x₁.2.1.val = x₂.2.1.val := by
            have e1 := EuclideanDomain.mul_div_cancel' o₁.2.2.2.2.1.ne_zero o₁.2.2.2.2.2.2.2
            have e2 := EuclideanDomain.mul_div_cancel' o₂.2.2.2.2.1.ne_zero o₂.2.2.2.2.2.2.2
            rw [← e1, ← e2]; exact congrArg₂ (· * ·) hB0Eq hd'Eq
          have hr2 : x₁.2.2.val = x₂.2.2.val := by
            have e1 : x₁.1.2.val * x₁.2.1.val = x₁.2.2.val * x₁.1.1.val := sub_eq_zero.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
            have e2 : x₂.1.2.val * x₂.2.1.val = x₂.2.2.val * x₂.1.1.val := sub_eq_zero.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
            rw [hB1, hr1, hB2] at e1
            exact mul_right_cancel₀ x₂.1.1.2.1.ne_zero (e1.symm.trans e2)
          exact Prod.ext (Prod.ext (Subtype.ext hB1) (Subtype.ext hr1)) (Prod.ext (Subtype.ext hB2) (Subtype.ext hr2))
        calc (Fiber e).card ≤ Fintype.card (M F e × M F (b - e) × V F (h - e) × M F e) :=
              Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
          _ = (Fintype.card F) ^ (b + h) := by
              simp only [Fintype.card_prod, card_M, card_V, ← pow_add]; congr 1; omega
      · have hempty : Fiber e = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx hxe
          have hr1ne : x.1.2.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2).2
          have hdvd := EuclideanDomain.gcd_dvd_right x.1.1.val x.1.2.val
          have hle := natDegree_le_of_dvd hdvd hr1ne
          have hlt : x.1.2.val.natDegree < h := by
            have := Polynomial.mem_degreeLT.mp x.1.2.2; rwa [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
          omega
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    calc Diag.card ≤ ∑ e ∈ range (b + 1), (Fiber e).card := hpart
      _ ≤ ∑ _e ∈ range (b + 1), (Fintype.card F) ^ (b + h) := Finset.sum_le_sum hF_le
      _ = (b + 1) * (Fintype.card F) ^ (b + h) := by simp
  -- Bound `Off.card ≤ (b + 1) * τ(Lν) * q^(2(b + h) - ℓν)`.
  have hOff : Off.card ≤ (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - ℓν) := by
    by_cases hℓ_ge : b + h ≤ ℓν
    · have hempty : Off = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x hx hne
        have hdvd := (Finset.mem_filter.mp hx).2
        have hle := natDegree_le_of_dvd hdvd hne
        have hlt : (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val).natDegree < b + h := by
          have hmem : x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val ∈ V F (b + h) := by
            refine (V F (b + h)).sub_mem ?_ ?_
            · by_cases hr : x.1.2.val = 0
              · simp [hr]
              · have := Polynomial.mem_degreeLT.mp x.1.2.2
                rw [degree_eq_natDegree hr, Nat.cast_lt] at this
                rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr x.2.1.2.1.ne_zero),
                  natDegree_mul hr x.2.1.2.1.ne_zero, x.2.1.2.2, Nat.cast_lt]; omega
            · by_cases hr : x.2.2.val = 0
              · simp [hr]
              · have := Polynomial.mem_degreeLT.mp x.2.2.2
                rw [degree_eq_natDegree hr, Nat.cast_lt] at this
                rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr x.1.1.2.1.ne_zero),
                  natDegree_mul hr x.1.1.2.1.ne_zero, x.1.1.2.2, Nat.cast_lt]; omega
          have := Polynomial.mem_degreeLT.mp hmem; rwa [degree_eq_natDegree hne, Nat.cast_lt] at this
        rw [hLνd] at hle; omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · have hℓ_lt : ℓν < b + h := Nat.lt_of_not_ge hℓ_ge
      -- Partition `Off` by `(e, m)` where `e = deg d` (`d = normalize gcd B₁ r₁`) and `m = normalize gcd d Lν`.
      let Fiber (e : ℕ) (m : F[X]) := Off.filter fun x =>
        (EuclideanDomain.gcd x.1.1.val x.1.2.val).natDegree = e ∧
        normalize (EuclideanDomain.gcd (normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)) Lν) = m
      have hpart : Off.card ≤ ∑ e ∈ range (b + 1), ∑ m ∈ monicDivisors Lν, (Fiber e m).card := by
        calc Off.card ≤ ((range (b + 1)).biUnion fun e => (monicDivisors Lν).biUnion fun m => Fiber e m).card := by
              refine Finset.card_le_card fun x hx => ?_
              have hd_ne : EuclideanDomain.gcd x.1.1.val x.1.2.val ≠ 0 :=
                fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
              have hdeg_le : (EuclideanDomain.gcd x.1.1.val x.1.2.val).natDegree ≤ b := by
                have := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left x.1.1.val x.1.2.val) x.1.1.2.1.ne_zero
                rwa [x.1.1.2.2] at this
              let gm := EuclideanDomain.gcd (normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)) Lν
              have hgm_ne : gm ≠ 0 := fun hz => hLνm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right _ _))
              refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (by omega),
                Finset.mem_biUnion.mpr ⟨normalize gm, (mem_monicDivisors_iff hLνm.ne_zero).mpr
                  ⟨Polynomial.monic_normalize hgm_ne,
                   (normalize_associated gm).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)⟩,
                  Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩⟩
          _ ≤ ∑ e ∈ range (b + 1), ((monicDivisors Lν).biUnion fun m => Fiber e m).card := Finset.card_biUnion_le
          _ ≤ ∑ e ∈ range (b + 1), ∑ m ∈ monicDivisors Lν, (Fiber e m).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      have hF_le : ∀ e ∈ range (b + 1), ∀ m ∈ monicDivisors Lν,
          (Fiber e m).card ≤ (Fintype.card F) ^ (2 * (b + h) - ℓν) := fun e he m hm => by
        have heb : e ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        obtain ⟨hmm, hmL⟩ := (mem_monicDivisors_iff hLνm.ne_zero).mp hm
        by_cases hme : m.natDegree ≤ e
        · by_cases heh : e < h
          · -- For each `(d, B₀, r₀, k)` with `m ∣ d`, `(d/m) ∣ k`, `B₂` lies in a unique class mod `B₀`.
            let Dset := (Finset.univ : Finset (M F e)).filter fun d => m ∣ d.val
            let R0set := (Finset.univ : Finset (V F (h - e)))
            let B0set := (Finset.univ : Finset (M F (b - e)))
            let Kset (d : F[X]) := (Finset.univ : Finset (V F (b + h - ℓν))).filter fun k => (d / m) ∣ k.val
            let B2set (B0 r0 k : F[X]) (d : F[X]) :=
              (Finset.univ : Finset (M F b)).filter fun B2 => B0 ∣ r0 * B2.val - (Lν * k) / d
            -- Direct bound: `∑ d ∈ Dset, ∑ B0, ∑ r0, ∑ k ∈ Kset d, (B2set ...).card`.
            have hD_card : Dset.card ≤ (Fintype.card F) ^ (e - m.natDegree) := by
              have h1 : Dset.card ≤ ((Finset.univ : Finset (V F e)).filter (fun r => m ∣ r.val - (-X ^ e))).card := by
                refine Finset.card_le_card_of_injOn (fun d => ⟨d.val - X ^ e, (mem_M_iff_sub_X_pow_mem_V _).mp d.2⟩)
                  (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simp only [sub_neg_eq_add, sub_add_cancel]; exact (Finset.mem_filter.mp hd).2⟩)
                  (fun d₁ _ d₂ _ hEq => Subtype.ext (by
                    have := congrArg Subtype.val hEq; dsimp only at this; linear_combination this))
              exact h1.trans (card_V_dvd_sub_le hmm.ne_zero (-X ^ e) e)
            have hK_card : ∀ d ∈ Dset, (Kset d.val).card ≤ (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) := by
              intro d hd
              have hmd : m ∣ d.val := (Finset.mem_filter.mp hd).2
              have hq_mul := EuclideanDomain.mul_div_cancel' hmm.ne_zero hmd
              have hqm : (d.val / m).Monic := hmm.of_mul_monic_left (hq_mul.symm ▸ d.2.1)
              have hqd : (d.val / m).natDegree = e - m.natDegree := by
                have := congrArg natDegree hq_mul; rw [hmm.natDegree_mul hqm, d.2.2] at this; omega
              have hsub : Kset d.val ⊆ (Finset.univ : Finset (V F (b + h - ℓν))).filter (fun k => (d.val / m) ∣ k.val - 0) :=
                fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩
              exact ((Finset.card_le_card hsub).trans (card_V_dvd_sub_le hqm.ne_zero 0 _)).trans_eq (by rw [hqd])
            have hB2_card : ∀ (B0 : M F (b - e)) (r0 : F[X]), IsCoprime B0.val r0 → ∀ (c0 : F[X]),
                ((Finset.univ : Finset (M F b)).filter fun B2 => B0.val ∣ r0 * B2.val - c0).card ≤
                  (Fintype.card F) ^ e := by
              intro B0 r0 hcop c0
              obtain ⟨s, t, hst⟩ := hcop
              have hsub : ((Finset.univ : Finset (M F b)).filter fun B2 => B0.val ∣ r0 * B2.val - c0).card ≤
                  ((Finset.univ : Finset (V F b)).filter fun v => B0.val ∣ v.val - (t * c0 - X ^ b)).card := by
                refine Finset.card_le_card_of_injOn (fun B2 => ⟨B2.val - X ^ b, (mem_M_iff_sub_X_pow_mem_V _).mp B2.2⟩)
                  (fun B2 hB2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hB2).2
                    refine ⟨s * B2.val + t * w, ?_⟩
                    dsimp only
                    linear_combination t * hw - B2.val * hst⟩)
                  (fun B₁ _ B₂ _ hEq => Subtype.ext (by
                    have := congrArg Subtype.val hEq; dsimp only at this; linear_combination this))
              have hbd := hsub.trans (card_V_dvd_sub_le B0.2.1.ne_zero (t * c0 - X ^ b) b)
              rw [B0.2.2] at hbd
              have heq : b - (b - e) = e := by omega
              rwa [heq] at hbd
            have hfib_le : (Fiber e m).card ≤
                Dset.card * (B0set.card * (R0set.card *
                  ((Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) * (Fintype.card F) ^ e))) := by
              -- Partition `Fiber e m` by `(d, B0, r0, k)` using `d = normalize gcd(B1, r1)`, `k = (r1 B2 - r2 B1) / Lν`.
              let proj (x : (M F b × V F h) × (M F b × V F h)) :
                  (M F e × M F (b - e) × V F (h - e)) × F[X] :=
                let d := normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)
                let k := (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν
                if h1 : d.natDegree = e ∧ (x.1.1.val / d).Monic ∧ (x.1.1.val / d).natDegree = b - e ∧
                    x.1.2.val / d ∈ V F (h - e) then
                  ((⟨d, Polynomial.monic_normalize (fun hz => x.1.1.2.1.ne_zero
                      (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))), h1.1⟩,
                    ⟨x.1.1.val / d, h1.2.1, h1.2.2.1⟩,
                    ⟨x.1.2.val / d, h1.2.2.2⟩), k)
                else
                  ((⟨X ^ e, monic_X_pow e, natDegree_X_pow e⟩,
                    ⟨X ^ (b - e), monic_X_pow _, natDegree_X_pow _⟩, 0), 0)
              let Target := (Dset ×ˢ (B0set ×ˢ R0set)).biUnion fun t =>
                (Kset t.1.val).image fun k => (t, k.val)
              have hT_card : Target.card ≤
                  Dset.card * (B0set.card * (R0set.card * (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)))) := by
                calc Target.card
                    ≤ ∑ t ∈ Dset ×ˢ (B0set ×ˢ R0set), ((Kset t.1.val).image fun k => (t, k.val)).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ t ∈ Dset ×ˢ (B0set ×ˢ R0set), (Kset t.1.val).card :=
                      Finset.sum_le_sum fun _ _ => Finset.card_image_le
                  _ ≤ ∑ _t ∈ Dset ×ˢ (B0set ×ˢ R0set), (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) :=
                      Finset.sum_le_sum fun t ht => hK_card t.1 (Finset.mem_product.mp ht).1
                  _ = Dset.card * (B0set.card * (R0set.card * (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)))) := by
                      simp [Finset.card_product, mul_assoc]
              have hok : ∀ x ∈ Fiber e m,
                  let d := normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)
                  let k := (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν
                  d.Monic ∧ d.natDegree = e ∧ m ∣ d ∧ d ∣ x.1.1.val ∧ d ∣ x.1.2.val ∧
                  (x.1.1.val / d).Monic ∧ (x.1.1.val / d).natDegree = b - e ∧
                  x.1.2.val / d ∈ V F (h - e) ∧ IsCoprime (x.1.1.val / d) (x.1.2.val / d) ∧
                  k ∈ V F (b + h - ℓν) ∧ (d / m) ∣ k ∧ Lν * k = x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val ∧
                  d ∣ Lν * k ∧ (x.1.1.val / d) ∣ (x.1.2.val / d) * x.2.1.val - (Lν * k) / d := by
                intro x hx
                obtain ⟨hxoff, hxe, hxm⟩ := Finset.mem_filter.mp hx
                obtain ⟨hxpair, hΔne⟩ := Finset.mem_filter.mp hxoff
                obtain ⟨hxS, hLΔ⟩ := Finset.mem_filter.mp hxpair
                have hr1ne : x.1.2.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hxS).1).2).2
                let g0 := EuclideanDomain.gcd x.1.1.val x.1.2.val
                have hg0ne : g0 ≠ 0 := fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
                let d := normalize g0
                have hdm : d.Monic := Polynomial.monic_normalize hg0ne
                have hdd : d.natDegree = e := (nf_and_deg_normalize hg0ne).2.trans hxe
                have hmd : m ∣ d := hxm ▸ (normalize_associated (EuclideanDomain.gcd d Lν)).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left d Lν)
                have hdB1 : d ∣ x.1.1.val := (normalize_associated g0).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
                have hdr1 : d ∣ x.1.2.val := (normalize_associated g0).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
                have hB1m := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdB1
                have hr1m := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdr1
                have hB0m : (x.1.1.val / d).Monic := hdm.of_mul_monic_left (hB1m.symm ▸ x.1.1.2.1)
                have hB0d : (x.1.1.val / d).natDegree = b - e := by
                  have := congrArg natDegree hB1m; rw [hdm.natDegree_mul hB0m, hdd, x.1.1.2.2] at this; omega
                have hr0ne : x.1.2.val / d ≠ 0 := fun hz => hr1ne (by rw [hz, mul_zero] at hr1m; exact hr1m.symm)
                have hr0V : x.1.2.val / d ∈ V F (h - e) := Polynomial.mem_degreeLT.mpr (by
                  have hr1lt : x.1.2.val.natDegree < h := by
                    have := Polynomial.mem_degreeLT.mp x.1.2.2; rwa [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
                  have := congrArg natDegree hr1m; rw [natDegree_mul hdm.ne_zero hr0ne, hdd] at this
                  rw [degree_eq_natDegree hr0ne, Nat.cast_lt]; omega)
                have hcop : IsCoprime (x.1.1.val / d) (x.1.2.val / d) := by
                  by_contra hnot
                  obtain ⟨p, hpi, hpB, hpr⟩ := exists_irred_dvd_of_not_coprime hnot hB0m.ne_zero
                  have hpG : d * p ∣ g0 := EuclideanDomain.dvd_gcd
                    (hB1m ▸ mul_dvd_mul_left d hpB) (hr1m ▸ mul_dvd_mul_left d hpr)
                  obtain ⟨t, ht⟩ := hpG.trans (normalize_associated g0).symm.dvd
                  exact hpi.not_isUnit (isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hdm.ne_zero (by linear_combination -ht)).symm⟩)
                let k := (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν
                have hLk : Lν * k = x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val :=
                  EuclideanDomain.mul_div_cancel' hLνm.ne_zero hLΔ
                have hkne : k ≠ 0 := fun hz => hΔne (by rw [hz, mul_zero] at hLk; exact hLk.symm)
                have hkV : k ∈ V F (b + h - ℓν) := Polynomial.mem_degreeLT.mpr (by
                  have hΔmem : x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val ∈ V F (b + h) := by
                    refine (V F (b + h)).sub_mem ?_ ?_
                    · have := Polynomial.mem_degreeLT.mp x.1.2.2
                      rw [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
                      rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr1ne x.2.1.2.1.ne_zero),
                        natDegree_mul hr1ne x.2.1.2.1.ne_zero, x.2.1.2.2, Nat.cast_lt]; omega
                    · by_cases hr2 : x.2.2.val = 0
                      · simp [hr2]
                      · have := Polynomial.mem_degreeLT.mp x.2.2.2
                        rw [degree_eq_natDegree hr2, Nat.cast_lt] at this
                        rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr2 x.1.1.2.1.ne_zero),
                          natDegree_mul hr2 x.1.1.2.1.ne_zero, x.1.1.2.2, Nat.cast_lt]; omega
                  have hΔlt : (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val).natDegree < b + h := by
                    have := Polynomial.mem_degreeLT.mp hΔmem; rwa [degree_eq_natDegree hΔne, Nat.cast_lt] at this
                  have hdeg := congrArg natDegree hLk
                  rw [natDegree_mul hLνm.ne_zero hkne, hLνd] at hdeg
                  rw [degree_eq_natDegree hkne, Nat.cast_lt]; omega)
                have hdLk : d ∣ Lν * k := hLk.symm ▸ dvd_sub (dvd_mul_of_dvd_left hdr1 _) (dvd_mul_of_dvd_right hdB1 _)
                have hdmk : (d / m) ∣ k := by
                  have hd_mul := EuclideanDomain.mul_div_cancel' hmm.ne_zero hmd
                  have hL_mul := EuclideanDomain.mul_div_cancel' hmm.ne_zero hmL
                  have hcop_dm : IsCoprime (d / m) (Lν / m) := by
                    by_contra hnot
                    have hqne : d / m ≠ 0 := fun hz => hdm.ne_zero (by rw [hz, mul_zero] at hd_mul; exact hd_mul.symm)
                    obtain ⟨p, hpi, hpd, hpL⟩ := exists_irred_dvd_of_not_coprime hnot hqne
                    have hpG : m * p ∣ EuclideanDomain.gcd d Lν := EuclideanDomain.dvd_gcd
                      (hd_mul ▸ mul_dvd_mul_left m hpd) (hL_mul ▸ mul_dvd_mul_left m hpL)
                    obtain ⟨t, ht⟩ := hpG.trans (hxm ▸ (normalize_associated (EuclideanDomain.gcd d Lν)).symm.dvd)
                    exact hpi.not_isUnit (isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hmm.ne_zero (by linear_combination -ht)).symm⟩)
                  have hmul : (d / m) ∣ (Lν / m) * k := by
                    obtain ⟨w, hw⟩ := hdLk
                    refine ⟨w, mul_left_cancel₀ hmm.ne_zero ?_⟩
                    calc m * ((Lν / m) * k) = Lν * k := by rw [← mul_assoc, hL_mul]
                      _ = d * w := hw
                      _ = m * (d / m) * w := by rw [hd_mul]
                      _ = m * ((d / m) * w) := by ring
                  exact hcop_dm.dvd_of_dvd_mul_left hmul
                have hB0_dvd : (x.1.1.val / d) ∣ (x.1.2.val / d) * x.2.1.val - (Lν * k) / d := by
                  refine ⟨x.2.2.val, mul_left_cancel₀ hdm.ne_zero ?_⟩
                  have hdm_div := EuclideanDomain.mul_div_cancel' hdm.ne_zero hdLk
                  calc d * ((x.1.2.val / d) * x.2.1.val - (Lν * k) / d)
                      = x.1.2.val * x.2.1.val - Lν * k := by rw [mul_sub, ← mul_assoc, hr1m, hdm_div]
                    _ = x.2.2.val * x.1.1.val := by linear_combination -hLk
                    _ = x.2.2.val * (d * (x.1.1.val / d)) := by rw [hB1m]
                    _ = d * ((x.1.1.val / d) * x.2.2.val) := by ring
                exact ⟨hdm, hdd, hmd, hdB1, hdr1, hB0m, hB0d, hr0V, hcop, hkV, hdmk, hLk, hdLk, hB0_dvd⟩
              have hpartT : (Fiber e m).card ≤ ∑ y ∈ Target, ((Fiber e m).filter fun x => proj x = y).card := by
                rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
                  hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
                refine Finset.card_le_card fun x hx => ?_
                have o := hok x hx
                refine Finset.mem_biUnion.mpr ⟨proj x, ?_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
                dsimp only [proj]
                rw [dite_eq_left ⟨o.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.1⟩]
                refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.2.2.1⟩,
                   Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
                  Finset.mem_image.mpr ⟨⟨_, o.2.2.2.2.2.2.2.2.2.1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.2.2.2.2.2.2.2.2.2.2.1⟩, rfl⟩⟩
              have hfib_y : ∀ y ∈ Target, ((Fiber e m).filter fun x => proj x = y).card ≤ (Fintype.card F) ^ e := by
                intro y hy
                obtain ⟨⟨d, B0, r0⟩, ht, hy_img⟩ := Finset.mem_biUnion.mp hy
                obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy_img
                by_cases hcop : IsCoprime B0.val r0.val
                · refine (Finset.card_le_card_of_injOn (fun x => x.2.1)
                    (fun x hx => by
                      obtain ⟨hxF, hxp⟩ := Finset.mem_filter.mp hx
                      have o := hok x hxF
                      dsimp only [proj] at hxp
                      rw [dite_eq_left ⟨o.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.1⟩] at hxp
                      have hdEq : normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val) = d.val :=
                        congrArg (fun z => z.1.1.val) hxp
                      have hB0Eq : x.1.1.val / normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val) = B0.val :=
                        congrArg (fun z => z.1.2.1.val) hxp
                      have hr0Eq : x.1.2.val / normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val) = r0.val :=
                        congrArg (fun z => z.1.2.2.val) hxp
                      have hkEq : (x.1.2.val * x.2.1.val - x.2.2.val * x.1.1.val) / Lν = k.val :=
                        congrArg Prod.snd hxp
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                        rw [← hdEq, ← hB0Eq, ← hr0Eq, ← hkEq]; exact o.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
                    (fun x₁ hx₁ x₂ hx₂ hB2Eq => by
                      obtain ⟨h1F, h1p⟩ := Finset.mem_filter.mp hx₁
                      obtain ⟨h2F, h2p⟩ := Finset.mem_filter.mp hx₂
                      have o₁ := hok x₁ h1F; have o₂ := hok x₂ h2F
                      dsimp only [proj] at h1p h2p
                      rw [dite_eq_left ⟨o₁.2.1, o₁.2.2.2.2.2.1, o₁.2.2.2.2.2.2.1, o₁.2.2.2.2.2.2.2.1⟩] at h1p
                      rw [dite_eq_left ⟨o₂.2.1, o₂.2.2.2.2.2.1, o₂.2.2.2.2.2.2.1, o₂.2.2.2.2.2.2.2.1⟩] at h2p
                      have hEqp := h1p.trans h2p.symm
                      have hdEq : normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
                          normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun z => z.1.1.val) hEqp
                      have hB0Eq : x₁.1.1.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
                          x₂.1.1.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun z => z.1.2.1.val) hEqp
                      have hr0Eq : x₁.1.2.val / normalize (EuclideanDomain.gcd x₁.1.1.val x₁.1.2.val) =
                          x₂.1.2.val / normalize (EuclideanDomain.gcd x₂.1.1.val x₂.1.2.val) := congrArg (fun z => z.1.2.2.val) hEqp
                      have hkEq : (x₁.1.2.val * x₁.2.1.val - x₁.2.2.val * x₁.1.1.val) / Lν =
                          (x₂.1.2.val * x₂.2.1.val - x₂.2.2.val * x₂.1.1.val) / Lν := congrArg Prod.snd hEqp
                      have hB1 : x₁.1.1.val = x₂.1.1.val := by
                        have e1 := EuclideanDomain.mul_div_cancel' o₁.1.ne_zero o₁.2.2.2.1
                        have e2 := EuclideanDomain.mul_div_cancel' o₂.1.ne_zero o₂.2.2.2.1
                        rw [← e1, ← e2]; exact congrArg₂ (· * ·) hdEq hB0Eq
                      have hr1 : x₁.1.2.val = x₂.1.2.val := by
                        have e1 := EuclideanDomain.mul_div_cancel' o₁.1.ne_zero o₁.2.2.2.2.1
                        have e2 := EuclideanDomain.mul_div_cancel' o₂.1.ne_zero o₂.2.2.2.2.1
                        rw [← e1, ← e2]; exact congrArg₂ (· * ·) hdEq hr0Eq
                      have hr2 : x₁.2.2.val = x₂.2.2.val := by
                        have e1 := o₁.2.2.2.2.2.2.2.2.2.2.2.1
                        have e2 := o₂.2.2.2.2.2.2.2.2.2.2.2.1
                        have hEqB2 : x₁.2.1.val = x₂.2.1.val := congrArg Subtype.val hB2Eq
                        have hdiff : x₁.2.2.val * x₂.1.1.val = x₂.2.2.val * x₂.1.1.val := by
                          linear_combination e1 - e2 - Lν * hkEq + x₁.1.2.val * hEqB2 +
                            x₂.2.1.val * hr1 - x₁.2.2.val * hB1
                        exact mul_right_cancel₀ x₂.1.1.2.1.ne_zero hdiff
                      exact Prod.ext (Prod.ext (Subtype.ext hB1) (Subtype.ext hr1))
                        (Prod.ext hB2Eq (Subtype.ext hr2)))).trans (hB2_card B0 r0.val hcop ((Lν * k.val) / d.val))
                · have hempty : (Fiber e m).filter (fun x => proj x = ((d, B0, r0), k.val)) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]; intro x hxF hxp
                    have o := hok x hxF
                    dsimp only [proj] at hxp
                    rw [dite_eq_left ⟨o.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.1⟩] at hxp
                    have hB0Eq := congrArg (fun z => z.1.2.1.val) hxp
                    have hr0Eq := congrArg (fun z => z.1.2.2.val) hxp
                    exact hcop (hB0Eq ▸ hr0Eq ▸ o.2.2.2.2.2.2.2.2.1)
                  rw [hempty, Finset.card_empty]; exact Nat.zero_le _
              calc (Fiber e m).card ≤ ∑ y ∈ Target, ((Fiber e m).filter fun x => proj x = y).card := hpartT
                _ ≤ ∑ _y ∈ Target, (Fintype.card F) ^ e := Finset.sum_le_sum hfib_y
                _ = Target.card * (Fintype.card F) ^ e := by simp
                _ ≤ (Dset.card * (B0set.card * (R0set.card * (Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree))))) * (Fintype.card F) ^ e :=
                    Nat.mul_le_mul_right _ hT_card
                _ = Dset.card * (B0set.card * (R0set.card * ((Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) * (Fintype.card F) ^ e))) := by
                    ring
            have hpow_le : (Fintype.card F) ^ (e - m.natDegree) *
                ((Fintype.card F) ^ (b - e) * ((Fintype.card F) ^ (h - e) *
                  ((Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) * (Fintype.card F) ^ e))) ≤
                (Fintype.card F) ^ (2 * (b + h) - ℓν) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
              exact Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)
            calc (Fiber e m).card ≤ _ := hfib_le
              _ ≤ (Fintype.card F) ^ (e - m.natDegree) *
                  ((Fintype.card F) ^ (b - e) * ((Fintype.card F) ^ (h - e) *
                    ((Fintype.card F) ^ (b + h - ℓν - (e - m.natDegree)) * (Fintype.card F) ^ e))) := by
                  simp only [B0set, R0set, Finset.card_univ, card_M, card_V]
                  exact Nat.mul_le_mul_right _ hD_card
              _ ≤ _ := hpow_le
          · have hempty : Fiber e m = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro x hx ⟨hxe, _⟩
              have hr1ne : x.1.2.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2).2
              have hle := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right x.1.1.val x.1.2.val) hr1ne
              have hlt : x.1.2.val.natDegree < h := by
                have := Polynomial.mem_degreeLT.mp x.1.2.2; rwa [degree_eq_natDegree hr1ne, Nat.cast_lt] at this
              omega
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · have hempty : Fiber e m = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x _ ⟨hxe, hxm⟩
            have hd_ne : EuclideanDomain.gcd x.1.1.val x.1.2.val ≠ 0 :=
              fun hz => x.1.1.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
            have hdn_ne : normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val) ≠ 0 :=
              (Polynomial.monic_normalize hd_ne).ne_zero
            have hgm_ne : EuclideanDomain.gcd (normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)) Lν ≠ 0 :=
              fun hz => hdn_ne (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
            have h1 := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left (normalize (EuclideanDomain.gcd x.1.1.val x.1.2.val)) Lν) hdn_ne
            rw [(nf_and_deg_normalize hd_ne).2, hxe] at h1
            exact hme (by rw [← hxm, (nf_and_deg_normalize hgm_ne).2]; exact h1)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      calc Off.card ≤ ∑ e ∈ range (b + 1), ∑ m ∈ monicDivisors Lν, (Fiber e m).card := hpart
        _ ≤ ∑ _e ∈ range (b + 1), ∑ _m ∈ monicDivisors Lν, (Fintype.card F) ^ (2 * (b + h) - ℓν) :=
            Finset.sum_le_sum fun e he => Finset.sum_le_sum fun m hm => hF_le e he m hm
        _ = (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - ℓν) := by simp [mul_assoc]
  -- Combine `Diag` and `Off`.
  have h1le_τ : 1 ≤ (monicDivisors Lν).card :=
    Finset.card_pos.mpr ⟨1, (mem_monicDivisors_iff hLνm.ne_zero).mpr ⟨monic_one, one_dvd _⟩⟩
  have hpair_le : PairSet.card ≤ 2 * (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) := by
    have hD_le : (b + 1) * (Fintype.card F) ^ (b + h) ≤
        (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) := by
      have hp : (Fintype.card F) ^ (b + h) ≤ (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) :=
        Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)
      calc (b + 1) * (Fintype.card F) ^ (b + h)
          ≤ (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (b + h) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1le_τ)
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    have hO_le : (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - ℓν) ≤
        (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega))
    calc PairSet.card ≤ Diag.card + Off.card := hsplit
      _ ≤ (b + 1) * (Fintype.card F) ^ (b + h) + (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - ℓν) :=
          Nat.add_le_add hDiag hOff
      _ ≤ (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) +
          (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) :=
          Nat.add_le_add hD_le hO_le
      _ = 2 * (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) := by ring
  calc ((Fintype.card F : ℝ) ^ L.natDegree)⁻¹ *
          ∑ Y : V F L.natDegree, ‖rowZ (b := b) (h := h) ψ g L c θ a H β Y.val‖ ^ 2
      ≤ Bmax ^ 2 * (PairSet.card : ℝ) := hLHS_le
    _ ≤ Bmax ^ 2 * ((2 * (b + 1) * (monicDivisors Lν).card * (Fintype.card F) ^ (2 * (b + h) - min ℓν (b + h)) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hpair_le) (sq_nonneg _)
    _ = 2 * Bmax ^ 2 * ((b : ℝ) + 1) * ((monicDivisors Lν).card : ℝ) *
          (Fintype.card F : ℝ) ^ (2 * (b + h) - min ℓν (b + h)) := by push_cast; ring

end RowZBounds

/-! ### Section 1.5: Unconditional `StrongReflectionDiffBound F` (Lemma 2.5(2)) -/

section StrongDiffUnconditional

variable {F : Type*} [Field F]

/-- Elementary `lcm` of two polynomials, normalized to be monic when both are nonzero.
Defined directly via `EuclideanDomain.gcd` to avoid `GCDMonoid.lcm` instance diamonds. -/
noncomputable def lcm2 (a b : F[X]) : F[X] :=
  normalize (a * b / EuclideanDomain.gcd a b)

theorem lcm2_monic {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) : (lcm2 a b).Monic := by
  unfold lcm2
  have hgne : EuclideanDomain.gcd a b ≠ 0 :=
    fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  refine Polynomial.monic_normalize fun hz => ?_
  rw [hz, mul_zero] at hmul
  exact mul_ne_zero ha hb hmul.symm

theorem dvd_lcm2_left {a b : F[X]} (ha : a ≠ 0) : a ∣ lcm2 a b := by
  unfold lcm2
  refine (normalize_associated _).dvd_iff_dvd_right.mpr ?_
  set g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hgb := EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_right a b)
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  refine ⟨b / g, mul_left_cancel₀ hgne ?_⟩
  calc g * (a * b / g) = a * b := hmul
    _ = a * (g * (b / g)) := by rw [hgb]
    _ = g * (a * (b / g)) := by ring

theorem dvd_lcm2_right {a b : F[X]} (hb : b ≠ 0) : b ∣ lcm2 a b := by
  unfold lcm2
  refine (normalize_associated _).dvd_iff_dvd_right.mpr ?_
  set g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => hb (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right a b))
  have hga := EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_left a b)
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  refine ⟨a / g, mul_left_cancel₀ hgne ?_⟩
  calc g * (a * b / g) = a * b := hmul
    _ = (g * (a / g)) * b := by rw [hga]
    _ = g * (b * (a / g)) := by ring

theorem lcm2_dvd_of_dvd {a b D : F[X]} (ha : a ≠ 0) (_hb : b ≠ 0) (hda : a ∣ D) (hdb : b ∣ D) :
    lcm2 a b ∣ D := by
  unfold lcm2
  refine (normalize_associated _).dvd_iff_dvd_left.mpr ?_
  set g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hga := EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_left a b)
  have hgb := EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_right a b)
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  have hcop : IsCoprime (a / g) (b / g) := by
    by_contra hnot
    have hqne : a / g ≠ 0 := fun hz => ha (by rw [hz, mul_zero] at hga; exact hga.symm)
    obtain ⟨p, hpi, hpa, hpb⟩ := exists_irred_dvd_of_not_coprime hnot hqne
    have hpg : g * p ∣ g := EuclideanDomain.dvd_gcd
      (hga ▸ mul_dvd_mul_left g hpa) (hgb ▸ mul_dvd_mul_left g hpb)
    obtain ⟨r, hr⟩ := hpg
    exact hpi.not_isUnit (isUnit_of_dvd_one ⟨r, (mul_left_cancel₀ hgne (by linear_combination -hr)).symm⟩)
  obtain ⟨k, hk⟩ := hda
  have hgd_mul : g * ((a / g) * k) = D := by rw [← mul_assoc, hga, hk]
  have hbg_dvd : b / g ∣ (a / g) * k := by
    obtain ⟨m, hm⟩ := hdb
    exact ⟨m, mul_left_cancel₀ hgne (by calc g * (a / g * k) = D := hgd_mul
      _ = b * m := hm
      _ = (g * (b / g)) * m := by rw [hgb]
      _ = g * (b / g * m) := by ring)⟩
  obtain ⟨c, hc⟩ := hcop.symm.dvd_of_dvd_mul_left hbg_dvd
  have hprod : a * b / g = a * (b / g) := mul_left_cancel₀ hgne (by
    calc g * (a * b / g) = a * b := hmul
      _ = a * (g * (b / g)) := by rw [hgb]
      _ = g * (a * (b / g)) := by ring)
  rw [hprod]
  exact ⟨c, by rw [hk, hc]; ring⟩

theorem natDegree_lcm2_add_gcd {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (lcm2 a b).natDegree + (normalize (EuclideanDomain.gcd a b)).natDegree = a.natDegree + b.natDegree := by
  unfold lcm2
  set g := EuclideanDomain.gcd a b
  have hgne : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left a b))
  have hmul := EuclideanDomain.mul_div_cancel' hgne (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) b)
  have hqne : a * b / g ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul; exact mul_ne_zero ha hb hmul.symm
  rw [(nf_and_deg_normalize hqne).2, (nf_and_deg_normalize hgne).2]
  have hdeg := congrArg natDegree hmul
  rw [natDegree_mul hgne hqne, natDegree_mul ha hb] at hdeg
  omega

/-- Elementary `lcm` of four polynomials, normalized to be monic. -/
noncomputable def lcm4 (A₁ A₂ A₃ A₄ : F[X]) : F[X] :=
  lcm2 (lcm2 A₁ A₂) (lcm2 A₃ A₄)

theorem lcm4_monic {A₁ A₂ A₃ A₄ : F[X]} (h₁ : A₁ ≠ 0) (h₂ : A₂ ≠ 0) (h₃ : A₃ ≠ 0) (h₄ : A₄ ≠ 0) :
    (lcm4 A₁ A₂ A₃ A₄).Monic :=
  lcm2_monic (lcm2_monic h₁ h₂).ne_zero (lcm2_monic h₃ h₄).ne_zero

theorem dvd_lcm4_all {A₁ A₂ A₃ A₄ : F[X]} (h₁ : A₁ ≠ 0) (h₂ : A₂ ≠ 0) (h₃ : A₃ ≠ 0) (h₄ : A₄ ≠ 0) :
    A₁ ∣ lcm4 A₁ A₂ A₃ A₄ ∧ A₂ ∣ lcm4 A₁ A₂ A₃ A₄ ∧
    A₃ ∣ lcm4 A₁ A₂ A₃ A₄ ∧ A₄ ∣ lcm4 A₁ A₂ A₃ A₄ :=
  ⟨(dvd_lcm2_left h₁).trans (dvd_lcm2_left (lcm2_monic h₁ h₂).ne_zero),
   (dvd_lcm2_right h₂).trans (dvd_lcm2_left (lcm2_monic h₁ h₂).ne_zero),
   (dvd_lcm2_left h₃).trans (dvd_lcm2_right (lcm2_monic h₃ h₄).ne_zero),
   (dvd_lcm2_right h₄).trans (dvd_lcm2_right (lcm2_monic h₃ h₄).ne_zero)⟩

theorem lcm4_dvd_of_dvd_all {A₁ A₂ A₃ A₄ D : F[X]}
    (h₁₀ : A₁ ≠ 0) (h₂₀ : A₂ ≠ 0) (h₃₀ : A₃ ≠ 0) (h₄₀ : A₄ ≠ 0)
    (h₁ : A₁ ∣ D) (h₂ : A₂ ∣ D) (h₃ : A₃ ∣ D) (h₄ : A₄ ∣ D) :
    lcm4 A₁ A₂ A₃ A₄ ∣ D :=
  lcm2_dvd_of_dvd (lcm2_monic h₁₀ h₂₀).ne_zero (lcm2_monic h₃₀ h₄₀).ne_zero
    (lcm2_dvd_of_dvd h₁₀ h₂₀ h₁ h₂) (lcm2_dvd_of_dvd h₃₀ h₄₀ h₃ h₄)

theorem isCoprime_lcm4_iff {Q A₁ A₂ A₃ A₄ : F[X]}
    (h₁₀ : A₁ ≠ 0) (h₂₀ : A₂ ≠ 0) (h₃₀ : A₃ ≠ 0) (h₄₀ : A₄ ≠ 0) :
    IsCoprime Q (lcm4 A₁ A₂ A₃ A₄) ↔ IsCoprime Q (A₁ * A₂ * A₃ * A₄) := by
  constructor
  · intro h
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h₁₀ h₂₀ h₃₀ h₄₀
    have hc : ∀ {A : F[X]}, A ∣ lcm4 A₁ A₂ A₃ A₄ → IsCoprime Q A := fun hd => by
      obtain ⟨s, t, hst⟩ := h; obtain ⟨c, hc⟩ := hd
      exact ⟨s, t * c, by rw [hc] at hst; linear_combination hst⟩
    exact (((hc d1).mul_right (hc d2)).mul_right (hc d3)).mul_right (hc d4)
  · intro h
    by_cases hQ0 : Q = 0
    · subst hQ0
      have hu : IsUnit (A₁ * A₂ * A₃ * A₄) := by simpa [isCoprime_zero_left] using h
      have hu1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
      have hu2 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
      have hu3 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
      have hu4 := isUnit_of_mul_isUnit_right hu
      exact isCoprime_zero_left.mpr (isUnit_of_dvd_one (lcm4_dvd_of_dvd_all h₁₀ h₂₀ h₃₀ h₄₀
        hu1.dvd hu2.dvd hu3.dvd hu4.dvd))
    · by_contra hnot
      obtain ⟨p, hpi, hpQ, hpD⟩ := exists_irred_dvd_of_not_coprime hnot hQ0
      have hpm : p ∣ A₁ * A₂ * A₃ * A₄ :=
        hpD.trans (lcm4_dvd_of_dvd_all h₁₀ h₂₀ h₃₀ h₄₀
          ⟨A₂ * A₃ * A₄, by ring⟩ ⟨A₁ * A₃ * A₄, by ring⟩
          ⟨A₁ * A₂ * A₄, by ring⟩ ⟨A₁ * A₂ * A₃, by ring⟩)
      obtain ⟨s, t, hst⟩ := h
      exact hpi.not_isUnit (isUnit_of_dvd_one (by
        rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpQ s) (dvd_mul_of_dvd_right hpm t)))

theorem lcm4_dvd_prod4 {A₁ A₂ A₃ A₄ : F[X]}
    (h₁₀ : A₁ ≠ 0) (h₂₀ : A₂ ≠ 0) (h₃₀ : A₃ ≠ 0) (h₄₀ : A₄ ≠ 0) :
    lcm4 A₁ A₂ A₃ A₄ ∣ A₁ * A₂ * A₃ * A₄ :=
  lcm4_dvd_of_dvd_all h₁₀ h₂₀ h₃₀ h₄₀
    ⟨A₂ * A₃ * A₄, by ring⟩ ⟨A₁ * A₃ * A₄, by ring⟩
    ⟨A₁ * A₂ * A₄, by ring⟩ ⟨A₁ * A₂ * A₃, by ring⟩

/-- Linear-vs-exponential helper: `∀ m, m + 1 ≤ C * q^(ε * m)`. -/
theorem nat_add_one_le_mul_rpow [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, (m : ℝ) + 1 ≤ C * (Fintype.card F : ℝ) ^ (ε * (m : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hlog : 0 < ε * Real.log q := mul_pos hε (Real.log_pos hq1)
  refine ⟨max 1 (1 / (ε * Real.log q)), le_max_left _ _, fun m => ?_⟩
  have hexp : ε * (m : ℝ) * Real.log q + 1 ≤ Real.exp (ε * (m : ℝ) * Real.log q) := by
    linarith [Real.add_one_le_exp (ε * (m : ℝ) * Real.log q)]
  have hrp : q ^ (ε * (m : ℝ)) = Real.exp (ε * (m : ℝ) * Real.log q) := by
    rw [Real.rpow_def_of_pos hq0]; ring_nf
  rw [hrp]
  have h1 : 1 ≤ max 1 (1 / (ε * Real.log q)) := le_max_left _ _
  have h2 : 1 / (ε * Real.log q) ≤ max 1 (1 / (ε * Real.log q)) := le_max_right _ _
  have h3 : (m : ℝ) ≤ max 1 (1 / (ε * Real.log q)) * (ε * (m : ℝ) * Real.log q) := by
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg m) hlog.le)
    have hlogne : Real.log q ≠ 0 := (Real.log_pos hq1).ne'
    have hsimp : 1 / (ε * Real.log q) * ((m : ℝ) * (ε * Real.log q)) = (m : ℝ) := by
      field_simp [hε.ne', hlogne]
    linarith [show max 1 (1 / (ε * Real.log q)) * ((m : ℝ) * (ε * Real.log q)) =
      max 1 (1 / (ε * Real.log q)) * (ε * (m : ℝ) * Real.log q) by ring]
  nlinarith [Real.exp_pos (ε * (m : ℝ) * Real.log q)]

/-- Number of 4-tuples `(A₁, A₂, A₃, A₄) ∈ M(a₁) × M(a₂) × M(a₃) × M(a₄)` with
`deg (lcm4 A₁ A₂ A₃ A₄) = d` is at most `Cdiv⁴ * q^(d + 4 ε₁ d)`. -/
theorem card_A4_with_lcm_deg_eq [Fintype F] {a₁ a₂ a₃ a₄ d : ℕ}
    {Cdiv ε₁ : ℝ} (_hCdiv : 0 ≤ Cdiv) (_hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    (((Finset.univ : Finset (M F a₁ × M F a₂ × M F a₃ × M F a₄)).filter
        (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = d)).card : ℝ) ≤
      Cdiv ^ 4 * (Fintype.card F : ℝ) ^ (4 * ε₁ * (d : ℝ)) * (Fintype.card F : ℝ) ^ d := by
  let S := (Finset.univ : Finset (M F a₁ × M F a₂ × M F a₃ × M F a₄)).filter
    (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = d)
  let Fiber (D : M F d) := S.filter fun A => lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val = D.val
  have hpart : S.card ≤ ∑ D : M F d, (Fiber D).card := by
    rw [← Finset.card_biUnion (fun D₁ _ D₂ _ hne => Finset.disjoint_left.mpr fun A h1 h2 =>
      hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
    refine Finset.card_le_card fun A hA => ?_
    have hDm : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).Monic :=
      lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
    exact Finset.mem_biUnion.mpr ⟨⟨_, hDm, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hA, rfl⟩⟩
  have hfib : ∀ D : M F d, (Fiber D).card ≤ (monicDivisors D.val).card ^ 4 := fun D => by
    let φ (A : M F a₁ × M F a₂ × M F a₃ × M F a₄) : F[X] × F[X] × F[X] × F[X] :=
      (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val)
    have hsub : (Fiber D).image φ ⊆
        monicDivisors D.val ×ˢ (monicDivisors D.val ×ˢ (monicDivisors D.val ×ˢ monicDivisors D.val)) := by
      intro x hx
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      have hEq : lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val = D.val := (Finset.mem_filter.mp hA).2
      obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
      rw [hEq] at d1 d2 d3 d4
      refine Finset.mem_product.mpr ⟨(mem_monicDivisors_iff D.2.1.ne_zero).mpr ⟨A.1.2.1, d1⟩,
        Finset.mem_product.mpr ⟨(mem_monicDivisors_iff D.2.1.ne_zero).mpr ⟨A.2.1.2.1, d2⟩,
          Finset.mem_product.mpr ⟨(mem_monicDivisors_iff D.2.1.ne_zero).mpr ⟨A.2.2.1.2.1, d3⟩,
            (mem_monicDivisors_iff D.2.1.ne_zero).mpr ⟨A.2.2.2.2.1, d4⟩⟩⟩⟩
    have hinj : Function.Injective φ := fun A₁ A₂ hEq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hEq))
        (Prod.ext (Subtype.ext (congrArg (fun t => t.2.1) hEq))
          (Prod.ext (Subtype.ext (congrArg (fun t => t.2.2.1) hEq))
            (Subtype.ext (congrArg (fun t => t.2.2.2) hEq))))
    calc (Fiber D).card = ((Fiber D).image φ).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (monicDivisors D.val ×ˢ (monicDivisors D.val ×ˢ (monicDivisors D.val ×ˢ monicDivisors D.val))).card :=
          Finset.card_le_card hsub
      _ = (monicDivisors D.val).card ^ 4 := by simp [Finset.card_product]; ring
  calc (S.card : ℝ)
      ≤ ∑ D : M F d, ((Fiber D).card : ℝ) := by exact_mod_cast hpart
    _ ≤ ∑ D : M F d, ((monicDivisors D.val).card : ℝ) ^ 4 :=
        Finset.sum_le_sum fun D _ => by exact_mod_cast hfib D
    _ ≤ ∑ _D : M F d, (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (d : ℝ))) ^ 4 :=
        Finset.sum_le_sum fun D _ => by
          have hd := hdiv D.val D.2.1.ne_zero
          rw [D.2.2] at hd
          exact pow_le_pow_left₀ (by positivity) hd 4
    _ = (Fintype.card F : ℝ) ^ d * (Cdiv ^ 4 * ((Fintype.card F : ℝ) ^ (ε₁ * (d : ℝ))) ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, card_M, nsmul_eq_mul, Nat.cast_pow, mul_pow]
    _ = Cdiv ^ 4 * (Fintype.card F : ℝ) ^ (4 * ε₁ * (d : ℝ)) * (Fintype.card F : ℝ) ^ d := by
        have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
        rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ _) 4, ← Real.rpow_mul hq0.le]
        rw [show ε₁ * (d : ℝ) * (4 : ℕ) = 4 * ε₁ * (d : ℝ) by push_cast; ring]; ring

/-- Single-step `lcm` extension bound used for `θ = 0` in `Q ∣ D'`:
given monic `Lprev, G`, `Lnext = lcm2 Lprev G`, `u` coprime to `G`, and `h : ℕ`,
each fixed residue `w₀ ∈ V F (deg Lprev)` extends to at most `q ^ ((deg Lnext - deg Lprev) - h)`
residues `w ∈ V F (deg Lnext)` satisfying `w %ₘ Lprev = w₀` and `(u * w) %ₘ G ∈ V F (deg G - h)`. -/
private theorem card_lcm_step_ext_le [Fintype F] {Lprev G u : F[X]}
    (hLm : Lprev.Monic) (hGm : G.Monic) (hcop : IsCoprime u G) (h : ℕ) (w₀ : F[X]) :
    let Lnext := lcm2 Lprev G
    ((Finset.univ : Finset (V F Lnext.natDegree)).filter fun w =>
        w.val %ₘ Lprev = w₀ ∧ (u * w.val) %ₘ G ∈ V F (G.natDegree - h)).card ≤
      (Fintype.card F) ^ ((Lnext.natDegree - Lprev.natDegree) - h) := by
  dsimp only
  set Lnext := lcm2 Lprev G
  have hLnm : Lnext.Monic := lcm2_monic hLm.ne_zero hGm.ne_zero
  have hLp_dvd : Lprev ∣ Lnext := dvd_lcm2_left hLm.ne_zero
  have hG_dvd : G ∣ Lnext := dvd_lcm2_right hGm.ne_zero
  set g0 := EuclideanDomain.gcd Lprev G
  let d' := normalize g0
  have hd'ne : g0 ≠ 0 :=
    fun hz => hLm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hd'm : d'.Monic := Polynomial.monic_normalize hd'ne
  have hd'Lp : d' ∣ Lprev := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hd'G : d' ∣ G := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hdeg_lcm : Lnext.natDegree + d'.natDegree = Lprev.natDegree + G.natDegree :=
    natDegree_lcm2_add_gcd hLm.ne_zero hGm.ne_zero
  -- Inject `w ↦ (u * w) %ₘ G` into `{r ∈ V F (deg G - h) : d' ∣ r - u * w₀}`.
  let S := (Finset.univ : Finset (V F Lnext.natDegree)).filter fun w =>
    w.val %ₘ Lprev = w₀ ∧ (u * w.val) %ₘ G ∈ V F (G.natDegree - h)
  let T := (Finset.univ : Finset (V F (G.natDegree - h))).filter fun r => d' ∣ r.val - u * w₀
  have hcard_le : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun w => if hm : (u * w.val) %ₘ G ∈ V F (G.natDegree - h) then ⟨(u * w.val) %ₘ G, hm⟩ else 0)
      (fun w hw => by
        obtain ⟨hwL, hwG⟩ := (Finset.mem_filter.mp hw).2
        simp only [dite_eq_left hwG]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : G ∣ (u * w.val) %ₘ G - u * w.val := dvd_modByMonic_sub (u * w.val) G
        have h2 : Lprev ∣ w.val - w₀ := by
          have d := dvd_neg.mpr (dvd_modByMonic_sub w.val Lprev)
          rw [hwL] at d; simpa using d
        have h3 : d' ∣ u * (w.val - w₀) := dvd_mul_of_dvd_right (hd'Lp.trans h2) u
        convert dvd_add (hd'G.trans h1) h3 using 1; ring)
      (fun w₁ hw₁ w₂ hw₂ hEq => by
        obtain ⟨h1L, h1G⟩ := (Finset.mem_filter.mp hw₁).2
        obtain ⟨h2L, h2G⟩ := (Finset.mem_filter.mp hw₂).2
        simp only [dite_eq_left h1G, dite_eq_left h2G] at hEq
        have hrEq : (u * w₁.val) %ₘ G = (u * w₂.val) %ₘ G := congrArg Subtype.val hEq
        have hGd : G ∣ u * (w₁.val - w₂.val) := by
          have d1 := dvd_modByMonic_sub (u * w₁.val) G
          have d2 := dvd_modByMonic_sub (u * w₂.val) G
          rw [hrEq] at d1
          convert dvd_sub d2 d1 using 1; ring
        have hGw : G ∣ w₁.val - w₂.val := hcop.symm.dvd_of_dvd_mul_left hGd
        have hLw : Lprev ∣ w₁.val - w₂.val := by
          have d1 := dvd_modByMonic_sub w₁.val Lprev
          have d2 := dvd_modByMonic_sub w₂.val Lprev
          rw [h1L] at d1; rw [h2L] at d2
          convert dvd_sub d2 d1 using 1; ring
        have hLnw : Lnext ∣ w₁.val - w₂.val := lcm2_dvd_of_dvd hLm.ne_zero hGm.ne_zero hLw hGw
        have hdiff_V : w₁.val - w₂.val ∈ V F Lnext.natDegree := (V F Lnext.natDegree).sub_mem w₁.2 w₂.2
        have hzero : w₁.val - w₂.val = 0 := by
          by_contra hne
          have h1 := natDegree_le_of_dvd hLnw hne
          have h2 := Polynomial.mem_degreeLT.mp hdiff_V
          rw [degree_eq_natDegree hne, Nat.cast_lt] at h2; omega
        exact Subtype.ext (sub_eq_zero.mp hzero))
  have hT := card_V_dvd_sub_le hd'm.ne_zero (u * w₀) (G.natDegree - h)
  exact (hcard_le.trans hT).trans_eq (by congr 1; omega)

/-- **Exact `θ = 0` Dual-Character Counting Bound for `Q ∣ D'` (`main.tex` line 604)**:
Given `A'₁..A'₄` with `A'_ν ∈ M(a - u_ν)`, `D' = lcm4 A'₁..A'₄`, `G ∈ M_k` with `G ∣ D'`,
`h_ν = H - u_ν`, `G_ν = normalize (G / gcd G (D'/A'_ν))`, and `u_ν` coprime to `G_ν`,
the count of `w ∈ V F k` satisfying `(w * u_ν) %ₘ G_ν ∈ V(deg G_ν - h_ν)` for all 4 rows
is at most `q ^ max (a - H) (k - 2 * H + u₁ + u₂ + u₃ + u₄)`. -/
theorem card_four_row_w_zero_le [Fintype F] {a H u₁ u₂ u₃ u₄ k : ℕ}
    (hHa : H ≤ a) (hu1 : u₁ ≤ H) (hu2 : u₂ ≤ H) (hu3 : u₃ ≤ H) (hu4 : u₄ ≤ H)
    {G G₁ G₂ G₃ G₄ v₁ v₂ v₃ v₄ : F[X]}
    (_hGm : G.Monic) (hGk : G.natDegree = k)
    (hG1m : G₁.Monic) (hG2m : G₂.Monic) (hG3m : G₃.Monic) (hG4m : G₄.Monic)
    (hG1a : G₁.natDegree ≤ a - u₁) (hG2a : G₂.natDegree ≤ a - u₂)
    (hG3a : G₃.natDegree ≤ a - u₃) (hG4a : G₄.natDegree ≤ a - u₄)
    (hlcm : lcm4 G₁ G₂ G₃ G₄ = G)
    (hc1 : IsCoprime v₁ G₁) (hc2 : IsCoprime v₂ G₂) (hc3 : IsCoprime v₃ G₃) (hc4 : IsCoprime v₄ G₄) :
    ((Finset.univ : Finset (V F k)).filter fun w =>
        (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
        (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
        (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)) ∧
        (v₄ * w.val) %ₘ G₄ ∈ V F (G₄.natDegree - (H - u₄))).card ≤
      (Fintype.card F) ^ (max (a - H) (k + (u₁ + u₂ + u₃ + u₄) - 2 * H)) := by
  let L0 : F[X] := 1
  let L1 : F[X] := lcm2 L0 G₁
  let L2 : F[X] := lcm2 L1 G₂
  let L3 : F[X] := lcm2 L2 G₃
  let L4 : F[X] := lcm2 L3 G₄
  have hL1m : L1.Monic := lcm2_monic one_ne_zero hG1m.ne_zero
  have hL2m : L2.Monic := lcm2_monic hL1m.ne_zero hG2m.ne_zero
  have hL3m : L3.Monic := lcm2_monic hL2m.ne_zero hG3m.ne_zero
  have hL4m : L4.Monic := lcm2_monic hL3m.ne_zero hG4m.ne_zero
  have hL4_eq : L4 = G := by
    rw [← hlcm]
    refine eq_of_monic_of_associated hL4m (lcm4_monic hG1m.ne_zero hG2m.ne_zero hG3m.ne_zero hG4m.ne_zero) ?_
    have dL1 : G₁ ∣ L1 := dvd_lcm2_right hG1m.ne_zero
    have dL2 : G₁ ∣ L2 ∧ G₂ ∣ L2 :=
      ⟨dL1.trans (dvd_lcm2_left hL1m.ne_zero), dvd_lcm2_right hG2m.ne_zero⟩
    have dL3 : G₁ ∣ L3 ∧ G₂ ∣ L3 ∧ G₃ ∣ L3 :=
      ⟨dL2.1.trans (dvd_lcm2_left hL2m.ne_zero),
       dL2.2.trans (dvd_lcm2_left hL2m.ne_zero), dvd_lcm2_right hG3m.ne_zero⟩
    have dL4 : G₁ ∣ L4 ∧ G₂ ∣ L4 ∧ G₃ ∣ L4 ∧ G₄ ∣ L4 :=
      ⟨dL3.1.trans (dvd_lcm2_left hL3m.ne_zero),
       dL3.2.1.trans (dvd_lcm2_left hL3m.ne_zero),
       dL3.2.2.trans (dvd_lcm2_left hL3m.ne_zero), dvd_lcm2_right hG4m.ne_zero⟩
    obtain ⟨g1, g2, g3, g4⟩ := dvd_lcm4_all hG1m.ne_zero hG2m.ne_zero hG3m.ne_zero hG4m.ne_zero
    have b1 : L1 ∣ lcm4 G₁ G₂ G₃ G₄ := lcm2_dvd_of_dvd one_ne_zero hG1m.ne_zero (one_dvd _) g1
    have b2 : L2 ∣ lcm4 G₁ G₂ G₃ G₄ := lcm2_dvd_of_dvd hL1m.ne_zero hG2m.ne_zero b1 g2
    have b3 : L3 ∣ lcm4 G₁ G₂ G₃ G₄ := lcm2_dvd_of_dvd hL2m.ne_zero hG3m.ne_zero b2 g3
    have b4 : L4 ∣ lcm4 G₁ G₂ G₃ G₄ := lcm2_dvd_of_dvd hL3m.ne_zero hG4m.ne_zero b3 g4
    exact associated_of_dvd_dvd b4
      (lcm4_dvd_of_dvd_all hG1m.ne_zero hG2m.ne_zero hG3m.ne_zero hG4m.ne_zero dL4.1 dL4.2.1 dL4.2.2.1 dL4.2.2.2)
  have hL4d : L4.natDegree = k := by rw [hL4_eq, hGk]
  -- Define nested filtered sets `S₀, S₁, S₂, S₃, S₄`.
  let S0 : Finset (V F L0.natDegree) := Finset.univ
  let S1 : Finset (V F L1.natDegree) := Finset.univ.filter fun w => (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁))
  let S2 : Finset (V F L2.natDegree) := Finset.univ.filter fun w =>
    (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
    (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂))
  let S3 : Finset (V F L3.natDegree) := Finset.univ.filter fun w =>
    (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
    (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
    (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃))
  let S4 : Finset (V F L4.natDegree) := Finset.univ.filter fun w =>
    (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
    (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
    (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)) ∧
    (v₄ * w.val) %ₘ G₄ ∈ V F (G₄.natDegree - (H - u₄))
  have hstep : ∀ {Lp Gi ui : F[X]} {hi : ℕ} (hLpm : Lp.Monic) (hGim : Gi.Monic) (hco : IsCoprime ui Gi)
      (P : F[X] → Prop) [DecidablePred P] (hPmod : ∀ w : F[X], P w → P (w %ₘ Lp)),
      let Ln := lcm2 Lp Gi
      ((Finset.univ : Finset (V F Ln.natDegree)).filter fun w => P w.val ∧ (ui * w.val) %ₘ Gi ∈ V F (Gi.natDegree - hi)).card ≤
        ((Finset.univ : Finset (V F Lp.natDegree)).filter fun w => P w.val).card *
          (Fintype.card F) ^ ((Ln.natDegree - Lp.natDegree) - hi) := by
    intro Lp Gi ui hi hLpm hGim hco P _ hPmod Ln
    let SP := (Finset.univ : Finset (V F Lp.natDegree)).filter fun w => P w.val
    let SN := (Finset.univ : Finset (V F Ln.natDegree)).filter fun w => P w.val ∧ (ui * w.val) %ₘ Gi ∈ V F (Gi.natDegree - hi)
    have hsub : SN.card ≤ ∑ w₀ ∈ SP,
        ((Finset.univ : Finset (V F Ln.natDegree)).filter fun w => w.val %ₘ Lp = w₀.val ∧ (ui * w.val) %ₘ Gi ∈ V F (Gi.natDegree - hi)).card := by
      rw [← Finset.card_biUnion (fun a _ b _ hne => Finset.disjoint_left.mpr fun w h1 h2 =>
        hne (Subtype.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)))]
      refine Finset.card_le_card fun w hw => ?_
      obtain ⟨hwP, hwG⟩ := (Finset.mem_filter.mp hw).2
      have hmem : w.val %ₘ Lp ∈ V F Lp.natDegree := Polynomial.mem_degreeLT.mpr (by
        rw [← degree_eq_natDegree hLpm.ne_zero]; exact degree_modByMonic_lt w.val hLpm)
      exact Finset.mem_biUnion.mpr ⟨⟨w.val %ₘ Lp, hmem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPmod w.val hwP⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hwG⟩⟩
    calc SN.card ≤ ∑ w₀ ∈ SP, _ := hsub
      _ ≤ ∑ _w₀ ∈ SP, (Fintype.card F) ^ ((Ln.natDegree - Lp.natDegree) - hi) :=
          Finset.sum_le_sum fun w₀ _ => card_lcm_step_ext_le hLpm hGim hco hi w₀.val
      _ = SP.card * (Fintype.card F) ^ ((Ln.natDegree - Lp.natDegree) - hi) := by simp
  have hmod_inv : ∀ {Lp Ln Gi ui : F[X]} {hi : ℕ} (_hLpm : Lp.Monic) (hGim : Gi.Monic),
      Gi ∣ Lp → ∀ w : F[X], (ui * w) %ₘ Gi ∈ V F (Gi.natDegree - hi) →
        (ui * (w %ₘ Lp)) %ₘ Gi ∈ V F (Gi.natDegree - hi) := by
    intro Lp Ln Gi ui hi _ hGim hGLp w hw
    have hEq : (ui * (w %ₘ Lp)) %ₘ Gi = (ui * w) %ₘ Gi :=
      modByMonic_eq_of_dvd_sub hGim (by
        have h := dvd_mul_of_dvd_right (hGLp.trans (dvd_modByMonic_sub w Lp)) ui
        convert h using 1; ring)
    rwa [hEq]
  have h1 := hstep (Lp := L0) (Gi := G₁) (ui := v₁) (hi := H - u₁) monic_one hG1m hc1 (fun _ => True) (fun _ _ => trivial)
  have h2 := hstep (Lp := L1) (Gi := G₂) (ui := v₂) (hi := H - u₂) hL1m hG2m hc2
    (fun w => (v₁ * w) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)))
    (hmod_inv (Ln := L1) hL1m hG1m (dvd_lcm2_right hG1m.ne_zero))
  have d1L2 : G₁ ∣ L2 := (dvd_lcm2_right hG1m.ne_zero).trans (dvd_lcm2_left hL1m.ne_zero)
  have d2L2 : G₂ ∣ L2 := dvd_lcm2_right hG2m.ne_zero
  have h3 := hstep (Lp := L2) (Gi := G₃) (ui := v₃) (hi := H - u₃) hL2m hG3m hc3
    (fun w => (v₁ * w) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧ (v₂ * w) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)))
    (fun w hw => ⟨hmod_inv (Ln := L2) hL2m hG1m d1L2 w hw.1, hmod_inv (Ln := L2) hL2m hG2m d2L2 w hw.2⟩)
  have d1L3 : G₁ ∣ L3 := d1L2.trans (dvd_lcm2_left hL2m.ne_zero)
  have d2L3 : G₂ ∣ L3 := d2L2.trans (dvd_lcm2_left hL2m.ne_zero)
  have d3L3 : G₃ ∣ L3 := dvd_lcm2_right hG3m.ne_zero
  have h4 := hstep (Lp := L3) (Gi := G₄) (ui := v₄) (hi := H - u₄) hL3m hG4m hc4
    (fun w => (v₁ * w) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
              (v₂ * w) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
              (v₃ * w) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)))
    (fun w hw => ⟨hmod_inv (Ln := L3) hL3m hG1m d1L3 w hw.1,
                  hmod_inv (Ln := L3) hL3m hG2m d2L3 w hw.2.1,
                  hmod_inv (Ln := L3) hL3m hG3m d3L3 w hw.2.2⟩)
  have hS0 : ((Finset.univ : Finset (V F L0.natDegree)).filter fun _ => True).card = 1 := by
    simp [L0, card_V]
  have hchain : S4.card ≤ (Fintype.card F) ^
      (((L1.natDegree - L0.natDegree) - (H - u₁)) +
       ((L2.natDegree - L1.natDegree) - (H - u₂)) +
       ((L3.natDegree - L2.natDegree) - (H - u₃)) +
       ((L4.natDegree - L3.natDegree) - (H - u₄))) := by
    have h4' : S4.card ≤ S3.card * (Fintype.card F) ^ ((L4.natDegree - L3.natDegree) - (H - u₄)) := by
      have hL : S4 = (Finset.univ : Finset (V F L4.natDegree)).filter fun w =>
          ((v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
           (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
           (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃))) ∧
          (v₄ * w.val) %ₘ G₄ ∈ V F (G₄.natDegree - (H - u₄)) := by
        ext w; simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      rw [hL]; exact h4
    have h3' : S3.card ≤ S2.card * (Fintype.card F) ^ ((L3.natDegree - L2.natDegree) - (H - u₃)) := by
      have hL : S3 = (Finset.univ : Finset (V F L3.natDegree)).filter fun w =>
          ((v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
           (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂))) ∧
          (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)) := by
        ext w; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      rw [hL]; exact h3
    have h2' : S2.card ≤ S1.card * (Fintype.card F) ^ ((L2.natDegree - L1.natDegree) - (H - u₂)) := h2
    have h1' : S1.card ≤ 1 * (Fintype.card F) ^ ((L1.natDegree - L0.natDegree) - (H - u₁)) := by
      have h := h1; simp only [hS0, true_and] at h; exact h
    calc S4.card ≤ S3.card * _ := h4'
      _ ≤ (S2.card * _) * _ := Nat.mul_le_mul_right _ h3'
      _ ≤ ((S1.card * _) * _) * _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2')
      _ ≤ (((1 * _) * _) * _) * _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1'))
      _ = _ := by rw [one_mul, ← pow_add, ← pow_add, ← pow_add]
  have hS4_eq : ((Finset.univ : Finset (V F k)).filter fun w =>
        (v₁ * w.val) %ₘ G₁ ∈ V F (G₁.natDegree - (H - u₁)) ∧
        (v₂ * w.val) %ₘ G₂ ∈ V F (G₂.natDegree - (H - u₂)) ∧
        (v₃ * w.val) %ₘ G₃ ∈ V F (G₃.natDegree - (H - u₃)) ∧
        (v₄ * w.val) %ₘ G₄ ∈ V F (G₄.natDegree - (H - u₄))).card = S4.card := by
    have : k = L4.natDegree := hL4d.symm
    subst this; rfl
  -- Exponent inequality: `∑ (b_ν - h_ν)_+ ≤ max (a - H) (k + u_* - 2H)`.
  have hmono : ∀ {A B : F[X]}, A.Monic → B.Monic → A ∣ B → A.natDegree ≤ B.natDegree :=
    fun _ hB hd => natDegree_le_of_dvd hd hB.ne_zero
  have hd01 : L0.natDegree ≤ L1.natDegree := hmono monic_one hL1m (dvd_lcm2_left one_ne_zero)
  have hd12 : L1.natDegree ≤ L2.natDegree := hmono hL1m hL2m (dvd_lcm2_left hL1m.ne_zero)
  have hd23 : L2.natDegree ≤ L3.natDegree := hmono hL2m hL3m (dvd_lcm2_left hL2m.ne_zero)
  have hd34 : L3.natDegree ≤ L4.natDegree := hmono hL3m hL4m (dvd_lcm2_left hL3m.ne_zero)
  have hdiff_le : ∀ {Lp Gi : F[X]}, Lp.Monic → Gi.Monic →
      (lcm2 Lp Gi).natDegree - Lp.natDegree ≤ Gi.natDegree := fun {Lp Gi} hLpm hGim => by
    have h1 : (lcm2 Lp Gi).natDegree ≤ (Lp * Gi).natDegree :=
      natDegree_le_of_dvd (lcm2_dvd_of_dvd hLpm.ne_zero hGim.ne_zero (dvd_mul_right Lp Gi) (dvd_mul_left Gi Lp))
        (mul_ne_zero hLpm.ne_zero hGim.ne_zero)
    rw [hLpm.natDegree_mul hGim] at h1; omega
  have hb1 : L1.natDegree - L0.natDegree ≤ a - u₁ := (hdiff_le monic_one hG1m).trans hG1a
  have hb2 : L2.natDegree - L1.natDegree ≤ a - u₂ := (hdiff_le hL1m hG2m).trans hG2a
  have hb3 : L3.natDegree - L2.natDegree ≤ a - u₃ := (hdiff_le hL2m hG3m).trans hG3a
  have hb4 : L4.natDegree - L3.natDegree ≤ a - u₄ := (hdiff_le hL3m hG4m).trans hG4a
  have hL0d : L0.natDegree = 0 := natDegree_one
  have hexp :
      ((L1.natDegree - L0.natDegree) - (H - u₁)) +
      ((L2.natDegree - L1.natDegree) - (H - u₂)) +
      ((L3.natDegree - L2.natDegree) - (H - u₃)) +
      ((L4.natDegree - L3.natDegree) - (H - u₄)) ≤
      max (a - H) (k + (u₁ + u₂ + u₃ + u₄) - 2 * H) := by
    omega
  rw [hS4_eq]
  exact hchain.trans (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hexp)

/-- **Exact One-Row `θ ≠ 0` Dual-Character Counting Bound (`Q ∣ D'`)**:
For fixed monic `G_ν` (`deg G_ν ≤ a_ν`), `θ ∈ V F j \ {0}` (`j ≤ 2 * H`), `H ≤ a`, `a_ν - h_ν = a - H`:
`#{(E, η) ∈ M(a_ν - deg G_ν) × V(deg G_ν) : (η * E + X^(a-H) * θ) %ₘ (G_ν * E) ∈ V(a - H)} ≤ Cdiv * q^(a - H + ε₁ * (a + H))`. -/
theorem card_one_row_theta_ne_zero_le [Fintype F] {a H aν hν j gν : ℕ}
    (hHa : H ≤ a) (hj : j ≤ 2 * H) (hgν : gν ≤ aν) (_hdif : aν - hν = a - H) (_hhν : hν ≤ aν)
    {Gν θ : F[X]} (_hGm : Gν.Monic) (hGd : Gν.natDegree = gν)
    (hθV : θ ∈ V F j) (hθne : θ ≠ 0)
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    (((Finset.univ : Finset (M F (aν - gν) × V F gν)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)).card : ℝ) ≤
      Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) * (Fintype.card F : ℝ) ^ (a - H) := by
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let S := (Finset.univ : Finset (M F (aν - gν) × V F gν)).filter fun p =>
    (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)
  -- For every `p = (E, η) ∈ S`, let `rem := (η * E + X^(a-H) * θ) %ₘ (Gν * E) ∈ V(a - H)`.
  -- Then `E ∣ X^(a-H) * θ - rem`, and `rem` uniquely determines `η ∈ V(gν)`!
  have hrem_props : ∀ p ∈ S,
      let rem := (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val)
      rem ∈ V F (a - H) ∧ p.1.val ∣ X ^ (a - H) * θ - rem ∧
      X ^ (a - H) * θ - rem ≠ 0 ∧ (X ^ (a - H) * θ - rem).natDegree < a + H := by
    intro p hp
    let rem := (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val)
    have hremV : rem ∈ V F (a - H) := (Finset.mem_filter.mp hp).2
    have hdvd : p.1.val ∣ X ^ (a - H) * θ - rem := by
      have h1 : Gν * p.1.val ∣ rem - (p.2.val * p.1.val + X ^ (a - H) * θ) :=
        dvd_modByMonic_sub _ (Gν * p.1.val)
      have h2 : p.1.val ∣ rem - (p.2.val * p.1.val + X ^ (a - H) * θ) :=
        (dvd_mul_left p.1.val Gν).trans h1
      have h3 : p.1.val ∣ p.2.val * p.1.val := dvd_mul_left p.1.val p.2.val
      convert dvd_neg.mpr (dvd_add h2 h3) using 1; ring
    have hθ_ne_prod : X ^ (a - H) * θ ≠ 0 := mul_ne_zero (monic_X_pow _).ne_zero hθne
    have hθ_deg : a - H ≤ (X ^ (a - H) * θ).natDegree := by
      rw [natDegree_mul (monic_X_pow _).ne_zero hθne, natDegree_X_pow]; omega
    have hθ_lt : (X ^ (a - H) * θ).natDegree < a + H := by
      have hlt : θ.natDegree < j := by
        have := Polynomial.mem_degreeLT.mp hθV; rwa [degree_eq_natDegree hθne, Nat.cast_lt] at this
      rw [natDegree_mul (monic_X_pow _).ne_zero hθne, natDegree_X_pow]; omega
    have hne : X ^ (a - H) * θ - rem ≠ 0 := by
      intro hz
      have hEq : rem = X ^ (a - H) * θ := (sub_eq_zero.mp hz).symm
      rw [hEq] at hremV
      have := Polynomial.mem_degreeLT.mp hremV
      rw [degree_eq_natDegree hθ_ne_prod, Nat.cast_lt] at this; omega
    have hdeg_lt : (X ^ (a - H) * θ - rem).natDegree < a + H := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt hθ_lt ?_)
      by_cases hr0 : rem = 0
      · rw [hr0, natDegree_zero]; omega
      · have := Polynomial.mem_degreeLT.mp hremV
        rw [degree_eq_natDegree hr0, Nat.cast_lt] at this; omega
    exact ⟨hremV, hdvd, hne, hdeg_lt⟩
  have hη_uniq : ∀ (E : M F (aν - gν)) (p₁ p₂ : V F gν),
      (p₁.val * E.val + X ^ (a - H) * θ) %ₘ (Gν * E.val) =
      (p₂.val * E.val + X ^ (a - H) * θ) %ₘ (Gν * E.val) → p₁ = p₂ := by
    intro E p₁ p₂ hEq
    have h1 := dvd_modByMonic_sub (p₁.val * E.val + X ^ (a - H) * θ) (Gν * E.val)
    have h2 := dvd_modByMonic_sub (p₂.val * E.val + X ^ (a - H) * θ) (Gν * E.val)
    rw [hEq] at h1
    have hdiff : Gν * E.val ∣ (p₁.val - p₂.val) * E.val := by
      convert dvd_sub h2 h1 using 1; ring
    have hG_dvd : Gν ∣ p₁.val - p₂.val := by
      obtain ⟨t, ht⟩ := hdiff
      exact ⟨t, mul_right_cancel₀ E.2.1.ne_zero (by linear_combination ht)⟩
    have hmem : p₁.val - p₂.val ∈ V F gν := (V F gν).sub_mem p₁.2 p₂.2
    have hzero : p₁.val - p₂.val = 0 := by
      by_contra hne
      have hle := natDegree_le_of_dvd hG_dvd hne
      have hlt := Polynomial.mem_degreeLT.mp hmem
      rw [degree_eq_natDegree hne, Nat.cast_lt] at hlt; rw [hGd] at hle; omega
    exact Subtype.ext (sub_eq_zero.mp hzero)
  by_cases hcase : a - H ≤ aν - gν
  · -- Case `deg E ≥ a - H`: map `p ↦ (rem, E)` with `E ∣ X^(a-H) θ - rem` (`≤ τ(...)` choices per `rem`).
    have hcard : S.card ≤ ∑ rem : V F (a - H), (monicDivisors (X ^ (a - H) * θ - rem.val)).card := by
      let φ (p : M F (aν - gν) × V F gν) : V F (a - H) × F[X] :=
        let rem := (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val)
        if hr : rem ∈ V F (a - H) then (⟨rem, hr⟩, p.1.val) else (0, p.1.val)
      let Target := (Finset.univ : Finset (V F (a - H))).biUnion fun rem =>
        (monicDivisors (X ^ (a - H) * θ - rem.val)).image fun E => (rem, E)
      have hT : Target.card ≤ ∑ rem : V F (a - H), (monicDivisors (X ^ (a - H) * θ - rem.val)).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      refine (Finset.card_le_card_of_injOn φ ?_ ?_).trans hT
      · intro p hp
        obtain ⟨hrV, hdvd, hne, _⟩ := hrem_props p hp
        dsimp only [φ]; rw [dite_eq_left hrV]
        exact Finset.mem_biUnion.mpr ⟨⟨_, hrV⟩, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨p.1.val, (mem_monicDivisors_iff hne).mpr ⟨p.1.2.1, hdvd⟩, rfl⟩⟩
      · intro p₁ h1 p₂ h2 hEq
        obtain ⟨hr1, _, _, _⟩ := hrem_props p₁ h1
        obtain ⟨hr2, _, _, _⟩ := hrem_props p₂ h2
        dsimp only [φ] at hEq; rw [dite_eq_left hr1, dite_eq_left hr2] at hEq
        have hEEq : p₁.1 = p₂.1 := Subtype.ext (congrArg Prod.snd hEq)
        have hremEq : (p₁.2.val * p₁.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₁.1.val) =
            (p₂.2.val * p₂.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₂.1.val) :=
          congrArg (fun t => t.1.val) hEq
        rw [← hEEq] at hremEq
        exact Prod.ext hEEq (hη_uniq p₁.1 p₁.2 p₂.2 hremEq)
    calc (S.card : ℝ)
        ≤ ∑ rem : V F (a - H), ((monicDivisors (X ^ (a - H) * θ - rem.val)).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ ∑ _rem : V F (a - H), Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun rem _ => by
            by_cases hz : X ^ (a - H) * θ - rem.val = 0
            · rw [hz, show (monicDivisors (0 : F[X])).card = 0 by simp [monicDivisors], Nat.cast_zero]
              positivity
            · refine (hdiv _ hz).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left ?_ hε₁)) (by linarith))
              have hlt : θ.natDegree < j := by
                have := Polynomial.mem_degreeLT.mp hθV; rwa [degree_eq_natDegree hθne, Nat.cast_lt] at this
              have hdeg : (X ^ (a - H) * θ - rem.val).natDegree ≤ a + H := by
                refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
                · rw [natDegree_mul (monic_X_pow _).ne_zero hθne, natDegree_X_pow]; omega
                · by_cases hr0 : rem.val = 0
                  · rw [hr0, natDegree_zero]; omega
                  · have := Polynomial.mem_degreeLT.mp rem.2
                    rw [degree_eq_natDegree hr0, Nat.cast_lt] at this; omega
              exact_mod_cast hdeg
      _ = q ^ (a - H) * (Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ))) := by simp [card_V, q]
      _ = Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (a - H) := by ring
  · -- Case `deg E < a - H`: for each `E`, `rem` has `≤ q^(a - H - (aν - gν))` choices (`card_V_dvd_sub_le`).
    have hcard : S.card ≤ ∑ E : M F (aν - gν),
        ((Finset.univ : Finset (V F (a - H))).filter fun rem => E.val ∣ rem.val - X ^ (a - H) * θ).card := by
      have hpart : S.card ≤ ∑ E : M F (aν - gν), (S.filter fun p => p.1 = E).card := by
        rw [← Finset.card_biUnion (fun E₁ _ E₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        exact Finset.card_le_card fun p hp => Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      refine hpart.trans (Finset.sum_le_sum fun E _ => ?_)
      refine Finset.card_le_card_of_injOn
        (fun p => if hr : (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)
          then ⟨_, hr⟩ else 0)
        (fun p hp => by
          obtain ⟨hpS, hPE⟩ := Finset.mem_filter.mp hp
          obtain ⟨hrV, hdvd, _, _⟩ := hrem_props p hpS
          simp only [dite_eq_left hrV]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hPE]; simpa using dvd_neg.mpr hdvd)
        (fun p₁ h1 p₂ h2 hEq => by
          obtain ⟨h1S, h1E⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2S, h2E⟩ := Finset.mem_filter.mp h2
          obtain ⟨hr1, _, _, _⟩ := hrem_props p₁ h1S
          obtain ⟨hr2, _, _, _⟩ := hrem_props p₂ h2S
          simp only [dite_eq_left hr1, dite_eq_left hr2] at hEq
          have hEEq : p₁.1 = p₂.1 := h1E.trans h2E.symm
          have hremEq : (p₁.2.val * p₁.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₁.1.val) =
              (p₂.2.val * p₂.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₂.1.val) := congrArg Subtype.val hEq
          rw [← hEEq] at hremEq
          exact Prod.ext hEEq (hη_uniq p₁.1 p₁.2 p₂.2 hremEq))
    have hnat : S.card ≤ (Fintype.card F) ^ (a - H) := by
      calc S.card ≤ ∑ E : M F (aν - gν), _ := hcard
        _ ≤ ∑ _E : M F (aν - gν), (Fintype.card F) ^ (a - H - (aν - gν)) :=
            Finset.sum_le_sum fun E _ =>
              (card_V_dvd_sub_le E.2.1.ne_zero (X ^ (a - H) * θ) (a - H)).trans_eq (by rw [E.2.2])
        _ = (Fintype.card F) ^ (a - H) := by
            simp only [Finset.sum_const, Finset.card_univ, card_M, smul_eq_mul, ← pow_add]
            congr 1; omega
    calc (S.card : ℝ) ≤ q ^ (a - H) := by dsimp only [q]; exact_mod_cast hnat
      _ = 1 * q ^ (a - H) := by ring
      _ ≤ (Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ))) * q ^ (a - H) :=
          mul_le_mul_of_nonneg_right
            (by calc (1 : ℝ) = 1 * 1 := by ring
                  _ ≤ Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) :=
                    mul_le_mul hCdiv (Real.one_le_rpow hq1 (by positivity)) (by norm_num) (by linarith))
            (by positivity)

/-- **Exact `r`-box Character Orthogonality**:
For monic `A` of degree `aν`, `hν ≤ aν`, and `Z : F[X]`,
`∑_{r ∈ V F hν} residueChar F ψ A (Z * r) = q^hν` if `Z %ₘ A ∈ V F (aν - hν)`, else `0`. -/
theorem sum_V_residueChar_mul_eq_ite [Fintype F] {aν hν : ℕ} (hhν : hν ≤ aν)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {A : F[X]} (hAm : A.Monic) (hAd : A.natDegree = aν) (Z : F[X]) :
    (∑ r : V F hν, residueChar F ψ A (Z * r.val)) =
      if Z %ₘ A ∈ V F (aν - hν) then (Fintype.card F : ℂ) ^ hν else 0 := by
  let χ : AddChar (V F hν) ℂ :=
    ψ.compAddMonoidHom
      { toFun := fun r => residueCoeff F A (Z * r.val)
        map_zero' := by simp [residueCoeff_zero]
        map_add' := fun r₁ r₂ => by
          change residueCoeff F A (Z * (r₁.val + r₂.val)) = _
          rw [mul_add, residueCoeff_add] }
  have hiff : χ = 0 ↔ Z %ₘ A ∈ V F (aν - hν) := by
    rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
    constructor
    · intro hall
      have hzero : ∀ k < hν, residueCoeff F A ((Z %ₘ A) * X ^ k) = 0 := fun k hk => by
        by_contra hnz
        obtain ⟨α, hα⟩ := AddChar.ne_one_iff.mp hψ
        let t : F := α / residueCoeff F A ((Z %ₘ A) * X ^ k)
        have hmemV : C t * X ^ k ∈ V F hν := by
          simpa only [Algebra.smul_def, Polynomial.algebraMap_eq] using
            (V F hν).smul_mem t (Polynomial.mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast hk))
        have h1 : residueCoeff F A (Z * (C t * X ^ k)) = residueCoeff F A (C t * ((Z %ₘ A) * X ^ k)) := by
          refine residueCoeff_eq_of_dvd_sub hAm ?_
          rw [show Z * (C t * X ^ k) - C t * ((Z %ₘ A) * X ^ k) = C t * X ^ k * (Z - Z %ₘ A) by ring]
          exact dvd_mul_of_dvd_right (by simpa using dvd_neg.mpr (dvd_modByMonic_sub Z A)) _
        have hrc_C : residueCoeff F A (C t * ((Z %ₘ A) * X ^ k)) = t * residueCoeff F A ((Z %ₘ A) * X ^ k) := by
          unfold residueCoeff
          have hdiv := (modByMonic_add_div ((Z %ₘ A) * X ^ k) A).symm
          have hlt : (C t * (((Z %ₘ A) * X ^ k) %ₘ A)).degree < A.degree := by
            by_cases ht : t = 0
            · rw [ht, map_zero, zero_mul, degree_zero, degree_eq_natDegree hAm.ne_zero]; exact WithBot.bot_lt_coe _
            · rw [degree_mul, degree_C ht, zero_add]; exact degree_modByMonic_lt _ hAm
          have hmod : (C t * ((Z %ₘ A) * X ^ k)) %ₘ A = C t * (((Z %ₘ A) * X ^ k) %ₘ A) := by
            rw [show C t * ((Z %ₘ A) * X ^ k) = A * (C t * (((Z %ₘ A) * X ^ k) /ₘ A)) +
                C t * (((Z %ₘ A) * X ^ k) %ₘ A) by
                  calc C t * ((Z %ₘ A) * X ^ k)
                      = C t * (((Z %ₘ A) * X ^ k) %ₘ A + A * (((Z %ₘ A) * X ^ k) /ₘ A)) := by rw [← hdiv]
                    _ = _ := by ring,
              add_modByMonic, (modByMonic_eq_zero_iff_dvd hAm).mpr (dvd_mul_right _ _),
              zero_add, (modByMonic_eq_self_iff hAm).mpr hlt]
          rw [hmod, coeff_C_mul]
        have heval : χ ⟨C t * X ^ k, hmemV⟩ = ψ α := by
          change ψ (residueCoeff F A (Z * (C t * X ^ k))) = ψ α
          rw [h1, hrc_C]; congr 1; dsimp only [t]; field_simp [hnz]
        exact hα (heval.symm.trans (hall _))
      have hV0 : Z %ₘ A ∈ V F A.natDegree := Polynomial.mem_degreeLT.mpr (by
        rw [← degree_eq_natDegree hAm.ne_zero]; exact degree_modByMonic_lt Z hAm)
      have := mem_V_sub_of_residueCoeff_X_pow_eq_zero hAm hV0 (by omega) hzero
      rwa [hAd] at this
    · intro hmem r
      change ψ (residueCoeff F A (Z * r.val)) = 1
      have hEq : residueCoeff F A (Z * r.val) = residueCoeff F A ((Z %ₘ A) * r.val) :=
        residueCoeff_eq_of_dvd_sub hAm (by
          rw [← sub_mul]; exact dvd_mul_of_dvd_left (by simpa using dvd_neg.mpr (dvd_modByMonic_sub Z A)) _)
      rw [hEq]
      have hlt : ((Z %ₘ A) * r.val).degree < ((A.natDegree - 1 : ℕ) : WithBot ℕ) := by
        by_cases hz1 : Z %ₘ A = 0
        · simp [hz1]
        · by_cases hz2 : r.val = 0
          · simp [hz2]
          · have d1 : (Z %ₘ A).natDegree < aν - hν := by
              have := Polynomial.mem_degreeLT.mp hmem; rwa [degree_eq_natDegree hz1, Nat.cast_lt] at this
            have d2 : r.val.natDegree < hν := by
              have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz2, Nat.cast_lt] at this
            rw [degree_eq_natDegree (mul_ne_zero hz1 hz2), natDegree_mul hz1 hz2, Nat.cast_lt]; omega
      have hltA : ((Z %ₘ A) * r.val).degree < A.degree := by
        rw [degree_eq_natDegree hAm.ne_zero]
        exact hlt.trans_le (by exact_mod_cast Nat.sub_le A.natDegree 1)
      unfold residueCoeff
      rw [(modByMonic_eq_self_iff hAm).mpr hltA, coeff_eq_zero_of_degree_lt hlt, ψ.map_zero_eq_one]
  change (∑ r : V F hν, χ r) = _
  rw [AddChar.sum_eq_ite]
  by_cases hm : Z %ₘ A ∈ V F (aν - hν)
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, card_V, Nat.cast_pow]
  · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]

/-- Exact 4-tuple reduced numerator `∑_ν ε_ν r_ν (D / A_ν)` with `D = lcm4 A₁ A₂ A₃ A₄`. -/
noncomputable def reducedNum (A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]) : F[X] :=
  let D := lcm4 A₁ A₂ A₃ A₄
  r₁ * (D / A₁) + r₂ * (D / A₂) - r₃ * (D / A₃) - r₄ * (D / A₄)

private noncomputable def qGpart (D' Aν G : F[X]) : F[X] :=
  G / normalize (EuclideanDomain.gcd G (D' / Aν))

private noncomputable def qVpart (D' Aν G : F[X]) : F[X] :=
  (D' / Aν) / normalize (EuclideanDomain.gcd G (D' / Aν))

private noncomputable def qEpart (Aν Gν : F[X]) : F[X] := Aν / Gν

private theorem qdvd_part_one [Fintype F] {a H : ℕ} {ψ : AddChar F ℂ}
    {D' Aν G : F[X]} {aν : ℕ} (hDm : D'.Monic) (hAm : Aν.Monic) (hGm : G.Monic)
    (hAd : Aν.natDegree = aν) (hAD : Aν ∣ D') (hGD : G ∣ D') :
    let Gν := qGpart D' Aν G
    let vν := qVpart D' Aν G
    let Eν := qEpart Aν Gν
    Gν.Monic ∧ Gν ∣ Aν ∧ Gν ∣ G ∧ IsCoprime vν Gν ∧
    Eν ∈ M F (aν - Gν.natDegree) ∧ Gν * Eν = Aν ∧
    (∀ (r w θ : F[X]),
      residueChar F ψ G (w * (r * (D' / Aν))) *
        residueChar F ψ D' (X ^ (a - H) * θ * (r * (D' / Aν))) =
      residueChar F ψ Aν (((vν * w) * Eν + X ^ (a - H) * θ) * r)) := by
  dsimp only
  let g0 := normalize (EuclideanDomain.gcd G (D' / Aν))
  have hg0raw : EuclideanDomain.gcd G (D' / Aν) ≠ 0 :=
    fun hz => hGm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hg0m : g0.Monic := Polynomial.monic_normalize hg0raw
  have hg0G : g0 ∣ G := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hg0DA : g0 ∣ D' / Aν := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hDA_mul : Aν * (D' / Aν) = D' := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
  have hDAm : (D' / Aν).Monic := hAm.of_mul_monic_left (hDA_mul.symm ▸ hDm)
  have hG_mul : g0 * qGpart D' Aν G = G := EuclideanDomain.mul_div_cancel' hg0m.ne_zero hg0G
  have hDA_g : g0 * qVpart D' Aν G = D' / Aν := EuclideanDomain.mul_div_cancel' hg0m.ne_zero hg0DA
  have hGνm : (qGpart D' Aν G).Monic := hg0m.of_mul_monic_left (hG_mul.symm ▸ hGm)
  have hvm : (qVpart D' Aν G).Monic := hg0m.of_mul_monic_left (hDA_g.symm ▸ hDAm)
  have hGνG : qGpart D' Aν G ∣ G := ⟨g0, by rw [mul_comm]; exact hG_mul.symm⟩
  have hcop : IsCoprime (qVpart D' Aν G) (qGpart D' Aν G) := by
    by_contra hnot
    obtain ⟨p, hpi, hp1, hp2⟩ := exists_irred_dvd_of_not_coprime hnot hvm.ne_zero
    have hpg : g0 * p ∣ EuclideanDomain.gcd G (D' / Aν) := EuclideanDomain.dvd_gcd
      (hG_mul ▸ mul_dvd_mul_left g0 hp2) (hDA_g ▸ mul_dvd_mul_left g0 hp1)
    have hpg' : g0 * p ∣ g0 := hpg.trans (normalize_associated _).symm.dvd
    obtain ⟨t, ht⟩ := hpg'
    exact hpi.not_isUnit (isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hg0m.ne_zero (by linear_combination -ht)).symm⟩)
  have hGνA : qGpart D' Aν G ∣ Aν := by
    have hmul : qGpart D' Aν G ∣ Aν * qVpart D' Aν G := by
      obtain ⟨t, ht⟩ := hGD
      refine ⟨t, mul_left_cancel₀ hg0m.ne_zero ?_⟩
      calc g0 * (Aν * qVpart D' Aν G) = Aν * (g0 * qVpart D' Aν G) := by ring
        _ = Aν * (D' / Aν) := by rw [hDA_g]
        _ = D' := hDA_mul
        _ = G * t := ht
        _ = g0 * (qGpart D' Aν G * t) := by rw [← mul_assoc, hG_mul]
    exact hcop.symm.dvd_of_dvd_mul_right hmul
  have hEmul : qGpart D' Aν G * qEpart Aν (qGpart D' Aν G) = Aν :=
    EuclideanDomain.mul_div_cancel' hGνm.ne_zero hGνA
  have hEm : (qEpart Aν (qGpart D' Aν G)).Monic := hGνm.of_mul_monic_left (hEmul.symm ▸ hAm)
  have hEd : (qEpart Aν (qGpart D' Aν G)).natDegree = aν - (qGpart D' Aν G).natDegree := by
    have := congrArg natDegree hEmul
    rw [hGνm.natDegree_mul hEm, hAd] at this; omega
  have hrc_zero_of_deg0 : ∀ (M N : F[X]), M.Monic → M.natDegree = 0 → residueCoeff F M N = 0 := by
    intro M N hM h0; rw [eq_one_of_monic_natDegree_zero hM h0]
    unfold residueCoeff; rw [modByMonic_one, coeff_zero]
  have hchar : ∀ (r w θ : F[X]),
      residueChar F ψ G (w * (r * (D' / Aν))) *
        residueChar F ψ D' (X ^ (a - H) * θ * (r * (D' / Aν))) =
      residueChar F ψ Aν (((qVpart D' Aν G * w) * qEpart Aν (qGpart D' Aν G) + X ^ (a - H) * θ) * r) := by
    intro r w θ
    have h1 : residueChar F ψ G (w * (r * (D' / Aν))) =
        residueChar F ψ (qGpart D' Aν G) (qVpart D' Aν G * w * r) := by
      unfold residueChar; congr 1
      by_cases hGpos : 0 < (qGpart D' Aν G).natDegree
      · have hEqN : w * (r * (D' / Aν)) = g0 * (qVpart D' Aν G * w * r) := by
          calc w * (r * (D' / Aν)) = w * (r * (g0 * qVpart D' Aν G)) := by rw [hDA_g]
            _ = g0 * (qVpart D' Aν G * w * r) := by ring
        have hmul_rc := residueCoeff_mul_left hg0m hGνm hGpos (qVpart D' Aν G * w * r)
        rwa [hG_mul, ← hEqN] at hmul_rc
      · have h0 : (qGpart D' Aν G).natDegree = 0 := by omega
        rw [hrc_zero_of_deg0 _ _ hGνm h0]
        unfold residueCoeff
        rw [(modByMonic_eq_zero_iff_dvd hGm).mpr (by
          have h1eq : qGpart D' Aν G = 1 := eq_one_of_monic_natDegree_zero hGνm h0
          have hGg0 : G = g0 := by rw [← hG_mul, h1eq, mul_one]
          rw [hGg0, ← hDA_g]; exact ⟨w * r * qVpart D' Aν G, by ring⟩), coeff_zero]
    have h2 : residueChar F ψ (qGpart D' Aν G) (qVpart D' Aν G * w * r) =
        residueChar F ψ Aν ((qVpart D' Aν G * w) * qEpart Aν (qGpart D' Aν G) * r) := by
      unfold residueChar; congr 1
      by_cases hGpos : 0 < (qGpart D' Aν G).natDegree
      · have hEqN : (qVpart D' Aν G * w) * qEpart Aν (qGpart D' Aν G) * r =
            qEpart Aν (qGpart D' Aν G) * (qVpart D' Aν G * w * r) := by ring
        have hmul_rc := (residueCoeff_mul_left hEm hGνm hGpos (qVpart D' Aν G * w * r)).symm
        rwa [mul_comm (qEpart Aν (qGpart D' Aν G)), hEmul, ← hEqN] at hmul_rc
      · have h0 : (qGpart D' Aν G).natDegree = 0 := by omega
        rw [hrc_zero_of_deg0 _ _ hGνm h0]
        unfold residueCoeff
        rw [(modByMonic_eq_zero_iff_dvd hAm).mpr (by
          have h1eq : qGpart D' Aν G = 1 := eq_one_of_monic_natDegree_zero hGνm h0
          have hAE : qEpart Aν (qGpart D' Aν G) = Aν := by
            calc qEpart Aν (qGpart D' Aν G) = 1 * qEpart Aν (qGpart D' Aν G) := (one_mul _).symm
              _ = qGpart D' Aν G * qEpart Aν (qGpart D' Aν G) := by rw [h1eq]
              _ = Aν := hEmul
          rw [hAE]; exact ⟨qVpart D' Aν G * w * r, by ring⟩), coeff_zero]
    have h3 : residueChar F ψ D' (X ^ (a - H) * θ * (r * (D' / Aν))) =
        residueChar F ψ Aν (X ^ (a - H) * θ * r) := by
      unfold residueChar; congr 1
      by_cases hApos : 0 < Aν.natDegree
      · have hEqN : X ^ (a - H) * θ * (r * (D' / Aν)) = (D' / Aν) * (X ^ (a - H) * θ * r) := by ring
        have hmul_rc := residueCoeff_mul_left hDAm hAm hApos (X ^ (a - H) * θ * r)
        rwa [mul_comm (D' / Aν) Aν, hDA_mul, ← hEqN] at hmul_rc
      · have h0 : Aν.natDegree = 0 := by omega
        rw [hrc_zero_of_deg0 _ _ hAm h0]
        unfold residueCoeff
        rw [(modByMonic_eq_zero_iff_dvd hDm).mpr (by
          have h1eq : Aν = 1 := eq_one_of_monic_natDegree_zero hAm h0
          have hDAeq : D' = D' / Aν := by
            calc D' = Aν * (D' / Aν) := hDA_mul.symm
              _ = 1 * (D' / Aν) := by rw [h1eq]
              _ = D' / Aν := one_mul _
          calc D' ∣ D' / Aν * (X ^ (a - H) * θ * r) := by rw [← hDAeq]; exact dvd_mul_right _ _
            _ = X ^ (a - H) * θ * (r * (D' / Aν)) := by ring), coeff_zero]
    rw [h1, h2, h3, ← residueChar_add]; congr 1; ring
  exact ⟨hGνm, hGνA, hGνG, hcop, ⟨hEm, hEd⟩, hEmul, hchar⟩

private theorem qdvd_lcm4_G_eq [Fintype F] {A₁ A₂ A₃ A₄ G : F[X]}
    (hm1 : A₁.Monic) (hm2 : A₂.Monic) (hm3 : A₃.Monic) (hm4 : A₄.Monic) (hGm : G.Monic)
    (hGD : G ∣ lcm4 A₁ A₂ A₃ A₄) :
    let D' := lcm4 A₁ A₂ A₃ A₄
    lcm4 (qGpart D' A₁ G) (qGpart D' A₂ G) (qGpart D' A₃ G) (qGpart D' A₄ G) = G := by
  classical
  dsimp only
  set D' := lcm4 A₁ A₂ A₃ A₄
  have hDm : D'.Monic := lcm4_monic hm1.ne_zero hm2.ne_zero hm3.ne_zero hm4.ne_zero
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all hm1.ne_zero hm2.ne_zero hm3.ne_zero hm4.ne_zero
  have hGν_prop : ∀ {A : F[X]}, A.Monic → A ∣ D' → (qGpart D' A G).Monic ∧ qGpart D' A G ∣ G :=
    fun {A} hAm hAD => by
      let g0 := normalize (EuclideanDomain.gcd G (D' / A))
      have hg0raw : EuclideanDomain.gcd G (D' / A) ≠ 0 :=
        fun hz => hGm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hg0m : g0.Monic := Polynomial.monic_normalize hg0raw
      have hg0G : g0 ∣ G := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hG_mul : g0 * qGpart D' A G = G := EuclideanDomain.mul_div_cancel' hg0m.ne_zero hg0G
      exact ⟨hg0m.of_mul_monic_left (hG_mul.symm ▸ hGm), ⟨g0, by rw [mul_comm]; exact hG_mul.symm⟩⟩
  have hp1 := hGν_prop hm1 d1D
  have hp2 := hGν_prop hm2 d2D
  have hp3 := hGν_prop hm3 d3D
  have hp4 := hGν_prop hm4 d4D
  set L := lcm4 (qGpart D' A₁ G) (qGpart D' A₂ G) (qGpart D' A₃ G) (qGpart D' A₄ G)
  have hLm : L.Monic := lcm4_monic hp1.1.ne_zero hp2.1.ne_zero hp3.1.ne_zero hp4.1.ne_zero
  have hLG : L ∣ G := lcm4_dvd_of_dvd_all hp1.1.ne_zero hp2.1.ne_zero hp3.1.ne_zero hp4.1.ne_zero
    hp1.2 hp2.2 hp3.2 hp4.2
  refine eq_of_monic_of_associated hLm hGm (associated_of_dvd_dvd hLG ?_)
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hGm.ne_zero hLm.ne_zero, Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ normalizedFactors G
  · have hD_le := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors hGm.ne_zero hDm.ne_zero).mp hGD) p
    let maxExp (i : F[X]) : ℕ :=
      max (max ((normalizedFactors A₁).count i) ((normalizedFactors A₂).count i))
          (max ((normalizedFactors A₃).count i) ((normalizedFactors A₄).count i))
    have hD_dvd_max : D' ∣ ∏ i ∈ AsymmetricRough.factorSet D', i ^ maxExp i := by
      have hA_le : ∀ {A : F[X]}, A.Monic → A ∣ D' →
          (∀ i, (normalizedFactors A).count i ≤ maxExp i) →
          A ∣ ∏ i ∈ AsymmetricRough.factorSet D', i ^ maxExp i := fun {A} hAm hAD hle => by
        have hsub : AsymmetricRough.factorSet A ⊆ AsymmetricRough.factorSet D' := fun i hi => by
          obtain ⟨hi1, hi2, hi3⟩ := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hi
          exact (AsymmetricRough.mem_factorSet hDm.ne_zero).mpr ⟨hi1, hi2, hi3.trans hAD⟩
        have hAeq := eq_prod_prime_pow_of_subset (fun i hi => by
          obtain ⟨hi1, hi2, _⟩ := (AsymmetricRough.mem_factorSet hDm.ne_zero).mp hi; exact ⟨hi2, hi1⟩) hAm hsub
        rw [← hAeq]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow i (hle i)
      exact lcm4_dvd_of_dvd_all hm1.ne_zero hm2.ne_zero hm3.ne_zero hm4.ne_zero
        (hA_le hm1 d1D fun i => (le_max_left _ _).trans (le_max_left _ _))
        (hA_le hm2 d2D fun i => (le_max_right _ _).trans (le_max_left _ _))
        (hA_le hm3 d3D fun i => (le_max_left _ _).trans (le_max_right _ _))
        (hA_le hm4 d4D fun i => (le_max_right _ _).trans (le_max_right _ _))
    have hcD := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors hDm.ne_zero
        (monic_prod_of_monic _ _ fun i hi => ((AsymmetricRough.mem_factorSet hDm.ne_zero).mp hi).2.1.pow _).ne_zero).mp hD_dvd_max) p
    have hp_in_D : p ∈ AsymmetricRough.factorSet D' :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le (Multiset.count_pos.mpr hp) hD_le))
    have hfp : ∀ S : Finset F[X], (∀ i ∈ S, Irreducible i ∧ i.Monic) →
        (normalizedFactors (∏ i ∈ S, i ^ maxExp i)).count p = if p ∈ S then maxExp p else 0 := by
      intro S hS
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have hm_s : (∏ i ∈ s, i ^ maxExp i).Monic :=
          monic_prod_of_monic _ _ fun i hi => (hS i (Finset.mem_cons_of_mem hi)).2.pow _
        rw [Finset.prod_cons, normalizedFactors_mul (pow_ne_zero _ (hS a (Finset.mem_cons_self _ _)).2.ne_zero) hm_s.ne_zero,
          Multiset.count_add, ih (fun i hi => hS i (Finset.mem_cons_of_mem hi))]
        have hpa : (normalizedFactors (a ^ maxExp a)).count p = if p = a then maxExp a else 0 := by
          rw [normalizedFactors_pow, normalizedFactors_irreducible (hS a (Finset.mem_cons_self _ _)).1,
            (hS a (Finset.mem_cons_self _ _)).2.normalize_eq_self,
            Multiset.count_nsmul, Multiset.count_singleton]
          split_ifs <;> simp
        rw [hpa]
        by_cases hEq : p = a
        · subst hEq; simp [ha]
        · simp [hEq]
    rw [hfp _ (fun i hi => let h := (AsymmetricRough.mem_factorSet hDm.ne_zero).mp hi; ⟨h.1, h.2.1⟩)] at hcD
    simp only [hp_in_D, ↓reduceIte] at hcD
    have hge_of_eq : ∀ {A : F[X]}, A.Monic → A ∣ D' → qGpart D' A G ∣ L →
        (normalizedFactors D').count p ≤ (normalizedFactors A).count p →
        (normalizedFactors G).count p ≤ (normalizedFactors L).count p := fun {A} hAm hAD hGνL hle => by
      have hmulDA := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
      have hDAm : (D' / A).Monic := hAm.of_mul_monic_left (hmulDA.symm ▸ hDm)
      have hcntDA : (normalizedFactors (D' / A)).count p = 0 := by
        have h := congrArg (fun m => (normalizedFactors m).count p) hmulDA
        rw [normalizedFactors_mul hAm.ne_zero hDAm.ne_zero, Multiset.count_add] at h; omega
      let g0 := normalize (EuclideanDomain.gcd G (D' / A))
      have hg0raw : EuclideanDomain.gcd G (D' / A) ≠ 0 :=
        fun hz => hGm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hg0m : g0.Monic := Polynomial.monic_normalize hg0raw
      have hg0G : g0 ∣ G := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hg0DA : g0 ∣ D' / A := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have hcnt_g0 : (normalizedFactors g0).count p = 0 :=
        Nat.eq_zero_of_le_zero ((Multiset.le_iff_count.mp
          ((dvd_iff_normalizedFactors_le_normalizedFactors hg0m.ne_zero hDAm.ne_zero).mp hg0DA) p).trans hcntDA.le)
      have hmulG : g0 * qGpart D' A G = G := EuclideanDomain.mul_div_cancel' hg0m.ne_zero hg0G
      have hGνm : (qGpart D' A G).Monic := hg0m.of_mul_monic_left (hmulG.symm ▸ hGm)
      have hcnt_Gν : (normalizedFactors (qGpart D' A G)).count p = (normalizedFactors G).count p := by
        have h := congrArg (fun m => (normalizedFactors m).count p) hmulG
        rw [normalizedFactors_mul hg0m.ne_zero hGνm.ne_zero, Multiset.count_add, hcnt_g0, zero_add] at h
        exact h
      have hleL := Multiset.le_iff_count.mp
        ((dvd_iff_normalizedFactors_le_normalizedFactors hGνm.ne_zero hLm.ne_zero).mp hGνL) p
      omega
    obtain ⟨l1, l2, l3, l4⟩ := dvd_lcm4_all hp1.1.ne_zero hp2.1.ne_zero hp3.1.ne_zero hp4.1.ne_zero
    rcases le_max_iff.mp hcD with h12 | h34
    · rcases le_max_iff.mp h12 with h1' | h2'
      · exact hge_of_eq hm1 d1D l1 h1'
      · exact hge_of_eq hm2 d2D l2 h2'
    · rcases le_max_iff.mp h34 with h3' | h4'
      · exact hge_of_eq hm3 d3D l3 h3'
      · exact hge_of_eq hm4 d4D l4 h4'
  · rw [Multiset.count_eq_zero.mpr hp]; exact Nat.zero_le _

private theorem qdvd_θ0_iff {Aν Gν vν Eν : F[X]} {a H aν hν : ℕ} (hGm : Gν.Monic) (hGE : Gν * Eν = Aν)
    (hAm : Aν.Monic) (hAd : Aν.natDegree = aν) (hHa : H ≤ a) (hhν : hν ≤ aν) (hdif : aν - hν = a - H)
    (w : F[X]) :
    ((vν * w) * Eν + X ^ (a - H) * 0) %ₘ Aν ∈ V F (a - H) ↔
    (vν * w) %ₘ Gν ∈ V F (Gν.natDegree - hν) := by
  rw [mul_zero, add_zero, ← hGE]
  have hEm : Eν.Monic := hGm.of_mul_monic_left (hGE.symm ▸ hAm)
  have hmod : ((vν * w) * Eν) %ₘ (Gν * Eν) = ((vν * w) %ₘ Gν) * Eν := by
    have hdiv := (modByMonic_add_div (vν * w) Gν).symm
    have htot : (vν * w) * Eν = (Gν * Eν) * ((vν * w) /ₘ Gν) + ((vν * w) %ₘ Gν) * Eν := by
      calc (vν * w) * Eν = ((vν * w) %ₘ Gν + Gν * ((vν * w) /ₘ Gν)) * Eν := by rw [← hdiv]
        _ = _ := by ring
    have hlt : (((vν * w) %ₘ Gν) * Eν).degree < (Gν * Eν).degree := by
      by_cases hr0 : (vν * w) %ₘ Gν = 0
      · rw [hr0, zero_mul, degree_zero, degree_eq_natDegree (mul_ne_zero hGm.ne_zero hEm.ne_zero)]
        exact WithBot.bot_lt_coe _
      · have hrlt : ((vν * w) %ₘ Gν).natDegree < Gν.natDegree := by
          have := degree_modByMonic_lt (vν * w) hGm
          rwa [degree_eq_natDegree hGm.ne_zero, degree_eq_natDegree hr0, Nat.cast_lt] at this
        rw [degree_eq_natDegree (mul_ne_zero hr0 hEm.ne_zero),
          degree_eq_natDegree (mul_ne_zero hGm.ne_zero hEm.ne_zero),
          natDegree_mul hr0 hEm.ne_zero, natDegree_mul hGm.ne_zero hEm.ne_zero, Nat.cast_lt]; omega
    rw [htot, add_modByMonic, (modByMonic_eq_zero_iff_dvd (hGm.mul hEm)).mpr (dvd_mul_right _ _),
      zero_add, (modByMonic_eq_self_iff (hGm.mul hEm)).mpr hlt]
  rw [hmod]
  have hdeg_add : Gν.natDegree + Eν.natDegree = aν := by rw [← hGm.natDegree_mul hEm, hGE, hAd]
  by_cases hr0 : (vν * w) %ₘ Gν = 0
  · simp [hr0]
  · rw [Polynomial.mem_degreeLT, Polynomial.mem_degreeLT,
      degree_eq_natDegree (mul_ne_zero hr0 hEm.ne_zero),
      natDegree_mul hr0 hEm.ne_zero, degree_eq_natDegree hr0, Nat.cast_lt, Nat.cast_lt]
    omega

private theorem qdvd_dual_bound [Fintype F] {a H g u₁ u₂ u₃ u₄ j k : ℕ}
    (hHa : H ≤ a) (hu1 : u₁ ≤ H) (hu2 : u₂ ≤ H) (hu3 : u₃ ≤ H) (hu4 : u₄ ≤ H)
    (hdD_pos : a - H + j < 4 * a - g - (u₁ + u₂ + u₃ + u₄))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (A : M F (a - u₁) × M F (a - u₂) × M F (a - u₃) × M F (a - u₄))
    (hDd : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g - (u₁ + u₂ + u₃ + u₄))
    (G : M F k) (hGD : G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) :
    let uStar := u₁ + u₂ + u₃ + u₄
    let dD := 4 * a - g - uStar
    let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
    let q : ℝ := Fintype.card F
    (((Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter
        (fun r => G.val ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∧
          reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a - j))).card : ℝ) ≤
      q ^ (4 * H - uStar) / q ^ (k + j) *
        ((∑ w : V F k, if
            (qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - (H - u₁)) ∧
            (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - (H - u₂)) ∧
            (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - (H - u₃)) ∧
            (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - (H - u₄))
          then (1 : ℝ) else 0) +
         (∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
          ∑ w : V F k, if
            ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
            ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
            ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
            ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
          then (1 : ℝ) else 0)) := by
  classical
  dsimp only
  set uStar := u₁ + u₂ + u₃ + u₄
  set dD := 4 * a - g - uStar
  set D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hDm : D'.Monic := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
  have hp1 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.1.2.1 G.2.1 A.1.2.2 d1D hGD
  have hp2 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.1.2.1 G.2.1 A.2.1.2.2 d2D hGD
  have hp3 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.1.2.1 G.2.1 A.2.2.1.2.2 d3D hGD
  have hp4 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.2.2.1 G.2.1 A.2.2.2.2.2 d4D hGD
  let h1 := H - u₁; let h2 := H - u₂; let h3 := H - u₃; let h4 := H - u₄
  let a1 := a - u₁; let a2 := a - u₂; let a3 := a - u₃; let a4 := a - u₄
  let Rset := (Finset.univ : Finset (V F h1 × V F h2 × V F h3 × V F h4)).filter
    (fun r => G.val ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∧
      reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a - j))
  have hX_mem : ∀ r : V F h1 × V F h2 × V F h3 × V F h4,
      reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a) := fun r => by
    have hterm : ∀ {Aν rν : F[X]} {aν hν : ℕ}, Aν.Monic → Aν.natDegree = aν → Aν ∣ D' →
        hν ≤ aν → aν - hν = a - H → rν ∈ V F hν → rν * (D' / Aν) ∈ V F (dD + H - a) := by
      intro Aν rν aν hν hAm hAd hAD hhle hdif hr
      by_cases hr0 : rν = 0
      · simp [hr0]
      · have hmul := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
        have hDAm : (D' / Aν).Monic := hAm.of_mul_monic_left (hmul.symm ▸ hDm)
        have hDAd : (D' / Aν).natDegree = dD - aν := by
          have := congrArg natDegree hmul; rw [hAm.natDegree_mul hDAm, hAd, hDd] at this; omega
        have hA_le : aν ≤ dD := by
          have := natDegree_le_of_dvd hAD hDm.ne_zero; rwa [hAd, hDd] at this
        have hrlt : rν.natDegree < hν := by
          have := Polynomial.mem_degreeLT.mp hr; rwa [degree_eq_natDegree hr0, Nat.cast_lt] at this
        rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hr0 hDAm.ne_zero),
          natDegree_mul hr0 hDAm.ne_zero, hDAd, Nat.cast_lt]; omega
    unfold reducedNum
    exact (V F _).sub_mem ((V F _).sub_mem ((V F _).add_mem
      (hterm A.1.2.1 A.1.2.2 d1D (by omega) (by omega) r.1.2)
      (hterm A.2.1.2.1 A.2.1.2.2 d2D (by omega) (by omega) r.2.1.2))
      (hterm A.2.2.1.2.1 A.2.2.1.2.2 d3D (by omega) (by omega) r.2.2.1.2))
      (hterm A.2.2.2.2.1 A.2.2.2.2.2 d4D (by omega) (by omega) r.2.2.2.2)
  have hθ_orth : ∀ (X₁ : F[X]), X₁ ∈ V F (dD + H - a) →
      (∑ θ : V F j, residueChar F ψ D' (X ^ (a - H) * θ.val * X₁)) =
        if X₁ ∈ V F (dD + H - a - j) then (Fintype.card F : ℂ) ^ j else 0 := fun X₁ hX₁ => by
    let χ : AddChar (V F j) ℂ :=
      ψ.compAddMonoidHom
        { toFun := fun θ => residueCoeff F D' (X ^ (a - H) * θ.val * X₁)
          map_zero' := by simp [residueCoeff_zero]
          map_add' := fun θ₁ θ₂ => by
            change residueCoeff F D' (X ^ (a - H) * (θ₁.val + θ₂.val) * X₁) = _
            rw [mul_add, add_mul, residueCoeff_add] }
    have hiff : χ = 0 ↔ X₁ ∈ V F (dD + H - a - j) := by
      rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
      constructor
      · intro hall
        by_contra hnot
        have hX0 : X₁ ≠ 0 := fun hz => hnot (hz ▸ (V F _).zero_mem)
        have hXlt : X₁.natDegree < dD + H - a := by
          have := Polynomial.mem_degreeLT.mp hX₁; rwa [degree_eq_natDegree hX0, Nat.cast_lt] at this
        have hXge : dD + H - a - j ≤ X₁.natDegree := by
          by_contra hlt; push Not at hlt
          exact hnot (Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hX0, Nat.cast_lt]; exact hlt))
        let tdeg : ℕ := dD - 1 - (a - H) - X₁.natDegree
        have htdeg_lt : tdeg < j := by omega
        obtain ⟨α, hα⟩ := AddChar.ne_one_iff.mp hψ
        let c0 : F := α / X₁.leadingCoeff
        have hmem : C c0 * X ^ tdeg ∈ V F j := by
          simpa only [Algebra.smul_def, Polynomial.algebraMap_eq] using
            (V F j).smul_mem c0 (Polynomial.mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast htdeg_lt))
        have hdeg_prod : (X ^ (a - H) * (C c0 * X ^ tdeg) * X₁).degree < D'.degree := by
          by_cases hc0 : c0 = 0
          · rw [hc0, map_zero, zero_mul, mul_zero, zero_mul, degree_zero, degree_eq_natDegree hDm.ne_zero]
            exact WithBot.bot_lt_coe _
          · have hne1 : X ^ (a - H) * (C c0 * X ^ tdeg) * X₁ ≠ 0 :=
              mul_ne_zero (mul_ne_zero (monic_X_pow _).ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) (monic_X_pow _).ne_zero)) hX0
            rw [degree_eq_natDegree hne1, natDegree_mul (mul_ne_zero (monic_X_pow _).ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) (monic_X_pow _).ne_zero)) hX0,
              natDegree_mul (monic_X_pow _).ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) (monic_X_pow _).ne_zero),
              natDegree_mul (C_ne_zero.mpr hc0) (monic_X_pow _).ne_zero, natDegree_X_pow, natDegree_C,
              natDegree_X_pow, degree_eq_natDegree hDm.ne_zero, hDd, Nat.cast_lt]; omega
        have hrc : residueCoeff F D' (X ^ (a - H) * (C c0 * X ^ tdeg) * X₁) = α := by
          unfold residueCoeff
          rw [(modByMonic_eq_self_iff hDm).mpr hdeg_prod, hDd,
            show X ^ (a - H) * (C c0 * X ^ tdeg) * X₁ = (C c0 * X₁) * X ^ ((a - H) + tdeg) by ring,
            show dD - 1 = X₁.natDegree + ((a - H) + tdeg) by omega,
            coeff_mul_X_pow, coeff_C_mul, coeff_natDegree]
          dsimp only [c0]; field_simp [leadingCoeff_ne_zero.mpr hX0]
        exact hα ((congrArg ψ hrc).symm.trans (hall ⟨C c0 * X ^ tdeg, hmem⟩))
      · intro hmem θ
        change ψ (residueCoeff F D' (X ^ (a - H) * θ.val * X₁)) = 1
        have hlt : (X ^ (a - H) * θ.val * X₁).degree < ((D'.natDegree - 1 : ℕ) : WithBot ℕ) := by
          by_cases hθ0 : θ.val = 0
          · simp [hθ0]
          · by_cases hX0 : X₁ = 0
            · simp [hX0]
            · have dθ : θ.val.natDegree < j := by
                have := Polynomial.mem_degreeLT.mp θ.2; rwa [degree_eq_natDegree hθ0, Nat.cast_lt] at this
              have dX : X₁.natDegree < dD + H - a - j := by
                have := Polynomial.mem_degreeLT.mp hmem; rwa [degree_eq_natDegree hX0, Nat.cast_lt] at this
              rw [degree_eq_natDegree (mul_ne_zero (mul_ne_zero (monic_X_pow _).ne_zero hθ0) hX0),
                natDegree_mul (mul_ne_zero (monic_X_pow _).ne_zero hθ0) hX0,
                natDegree_mul (monic_X_pow _).ne_zero hθ0, natDegree_X_pow, hDd, Nat.cast_lt]; omega
        have hltD : (X ^ (a - H) * θ.val * X₁).degree < D'.degree := by
          rw [degree_eq_natDegree hDm.ne_zero]; exact hlt.trans_le (by exact_mod_cast Nat.sub_le _ 1)
        unfold residueCoeff
        rw [(modByMonic_eq_self_iff hDm).mpr hltD, coeff_eq_zero_of_degree_lt hlt, ψ.map_zero_eq_one]
    change (∑ θ : V F j, χ θ) = _
    rw [AddChar.sum_eq_ite]
    by_cases hm : X₁ ∈ V F (dD + H - a - j)
    · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, card_V, Nat.cast_pow]
    · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
  have hEq_C : ((Fintype.card F : ℂ) ^ (k + j)) * (Rset.card : ℂ) =
      ∑ θ : V F j, ∑ w : V F k,
        (∑ r1 : V F h1, residueChar F ψ A.1.val (((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) * r1.val)) *
        (∑ r2 : V F h2, residueChar F ψ A.2.1.val (((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) * r2.val)) *
        (∑ r3 : V F h3, residueChar F ψ A.2.2.1.val (((qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val)) * r3.val)) *
        (∑ r4 : V F h4, residueChar F ψ A.2.2.2.val (((qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val)) * r4.val)) := by
    have hLHS : ((Fintype.card F : ℂ) ^ (k + j)) * (Rset.card : ℂ) =
        ∑ r : V F h1 × V F h2 × V F h3 × V F h4,
          (∑ w : V F k, residueChar F ψ G.val (w.val * reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
              r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val)) *
          (∑ θ : V F j, residueChar F ψ D' (X ^ (a - H) * θ.val *
            reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
              r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val)) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sum_V_residueChar_eq_ite ψ hψ G.2 _, hθ_orth _ (hX_mem r)]
      by_cases hc1 : G.val ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val <;>
      by_cases hc2 : reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a - j) <;>
      simp [hc1, hc2, pow_add]
    rw [hLHS]
    have hfact : ∀ r : V F h1 × V F h2 × V F h3 × V F h4,
        (∑ w : V F k, residueChar F ψ G.val (w.val * reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val)) *
        (∑ θ : V F j, residueChar F ψ D' (X ^ (a - H) * θ.val *
          reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val)) =
        ∑ θ : V F j, ∑ w : V F k,
          residueChar F ψ A.1.val (((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) * r.1.val) *
          residueChar F ψ A.2.1.val (((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) * r.2.1.val) *
          residueChar F ψ A.2.2.1.val (((qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val)) * r.2.2.1.val) *
          residueChar F ψ A.2.2.2.val (((qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val)) * r.2.2.2.val) := fun r => by
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun w _ => ?_
      rw [← hp1.2.2.2.2.2.2 r.1.val w.val θ.val, ← hp2.2.2.2.2.2.2 r.2.1.val w.val θ.val,
          ← hp3.2.2.2.2.2.2 r.2.2.1.val (-w.val) (-θ.val), ← hp4.2.2.2.2.2.2 r.2.2.2.val (-w.val) (-θ.val)]
      have heqG : residueChar F ψ G.val (w.val * reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) =
          residueChar F ψ G.val (w.val * (r.1.val * (D' / A.1.val))) *
          residueChar F ψ G.val (w.val * (r.2.1.val * (D' / A.2.1.val))) *
          residueChar F ψ G.val ((-w.val) * (r.2.2.1.val * (D' / A.2.2.1.val))) *
          residueChar F ψ G.val ((-w.val) * (r.2.2.2.val * (D' / A.2.2.2.val))) := by
        rw [← residueChar_add, ← residueChar_add, ← residueChar_add]; congr 1; unfold reducedNum; ring
      have heqD : residueChar F ψ D' (X ^ (a - H) * θ.val * reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) =
          residueChar F ψ D' (X ^ (a - H) * θ.val * (r.1.val * (D' / A.1.val))) *
          residueChar F ψ D' (X ^ (a - H) * θ.val * (r.2.1.val * (D' / A.2.1.val))) *
          residueChar F ψ D' (X ^ (a - H) * (-θ.val) * (r.2.2.1.val * (D' / A.2.2.1.val))) *
          residueChar F ψ D' (X ^ (a - H) * (-θ.val) * (r.2.2.2.val * (D' / A.2.2.2.val))) := by
        rw [← residueChar_add, ← residueChar_add, ← residueChar_add]; congr 1; unfold reducedNum; ring
      rw [heqG, heqD]; ring
    rw [Finset.sum_congr rfl fun r _ => hfact r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h4prod :
        ∀ (f₁ : V F h1 → ℂ) (f₂ : V F h2 → ℂ) (f₃ : V F h3 → ℂ) (f₄ : V F h4 → ℂ),
        (∑ r : V F h1 × V F h2 × V F h3 × V F h4, f₁ r.1 * f₂ r.2.1 * f₃ r.2.2.1 * f₄ r.2.2.2) =
          (∑ r₁, f₁ r₁) * (∑ r₂, f₂ r₂) * (∑ r₃, f₃ r₃) * (∑ r₄, f₄ r₄) := by
      intro f₁ f₂ f₃ f₄
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact h4prod
      (fun r1 => residueChar F ψ A.1.val (((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) * r1.val))
      (fun r2 => residueChar F ψ A.2.1.val (((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) * r2.val))
      (fun r3 => residueChar F ψ A.2.2.1.val (((qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val)) * r3.val))
      (fun r4 => residueChar F ψ A.2.2.2.val (((qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val)) * r4.val))
  have hneg_mem : ∀ {Aν : F[X]}, Aν.Monic → ∀ (P : F[X]),
      (-P) %ₘ Aν ∈ V F (a - H) ↔ P %ₘ Aν ∈ V F (a - H) := fun {Aν} hAm P => by
    have hEq : (-P) %ₘ Aν = -(P %ₘ Aν) := by
      have hsub : Aν ∣ (-P) - (-(P %ₘ Aν)) := by
        have := dvd_modByMonic_sub P Aν; convert this using 1; ring
      have hlt : (-(P %ₘ Aν)).degree < Aν.degree := by rw [degree_neg]; exact degree_modByMonic_lt P hAm
      exact (modByMonic_eq_of_dvd_sub hAm hsub).trans ((modByMonic_eq_self_iff hAm).mpr hlt)
    rw [hEq]; exact ⟨fun h => by simpa using (V F _).neg_mem h, fun h => (V F _).neg_mem h⟩
  have hsum_split :
      (∑ θ : V F j, ∑ w : V F k, if
        ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
        then (1 : ℝ) else 0) =
      (∑ w : V F k, if
        (qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - h1) ∧
        (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - h2) ∧
        (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - h3) ∧
        (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - h4)
        then (1 : ℝ) else 0) +
      (∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0), ∑ w : V F k, if
        ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
        then (1 : ℝ) else 0) := by
    have h0eq : ∀ w : V F k,
        (((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * (0 : V F j).val) %ₘ A.1.val ∈ V F (a - H) ∧
         ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * (0 : V F j).val) %ₘ A.2.1.val ∈ V F (a - H) ∧
         ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (0 : V F j).val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
         ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (0 : V F j).val) %ₘ A.2.2.2.val ∈ V F (a - H)) ↔
        ((qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - h1) ∧
         (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - h2) ∧
         (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - h3) ∧
         (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - h4)) := fun w => by
      have hz0 : (0 : V F j).val = 0 := rfl
      rw [hz0,
        qdvd_θ0_iff hp1.1 hp1.2.2.2.2.2.1 A.1.2.1 A.1.2.2 hHa (show h1 ≤ a1 by dsimp only [h1, a1]; omega) (show a1 - h1 = a - H by dsimp only [h1, a1]; omega) w.val,
        qdvd_θ0_iff hp2.1 hp2.2.2.2.2.2.1 A.2.1.2.1 A.2.1.2.2 hHa (show h2 ≤ a2 by dsimp only [h2, a2]; omega) (show a2 - h2 = a - H by dsimp only [h2, a2]; omega) w.val,
        qdvd_θ0_iff hp3.1 hp3.2.2.2.2.2.1 A.2.2.1.2.1 A.2.2.1.2.2 hHa (show h3 ≤ a3 by dsimp only [h3, a3]; omega) (show a3 - h3 = a - H by dsimp only [h3, a3]; omega) w.val,
        qdvd_θ0_iff hp4.1 hp4.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2 hHa (show h4 ≤ a4 by dsimp only [h4, a4]; omega) (show a4 - h4 = a - H by dsimp only [h4, a4]; omega) w.val]
    have hfeq : (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0) =
        (Finset.univ : Finset (V F j)).erase 0 := by
      ext θ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h hz => h (congrArg Subtype.val hz), fun h hz => h (Subtype.ext hz)⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : V F j)), hfeq]
    congr 1; refine Finset.sum_congr rfl fun w _ => by simp only [h0eq w]
  have hnorm : q ^ (k + j) * (Rset.card : ℝ) ≤ q ^ (4 * H - uStar) *
      ((∑ w : V F k, if
          (qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - (H - u₁)) ∧
          (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - (H - u₂)) ∧
          (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - (H - u₃)) ∧
          (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - (H - u₄))
        then (1 : ℝ) else 0) +
       (∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
        ∑ w : V F k, if
          ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
          ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
          ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
          ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
        then (1 : ℝ) else 0)) := by
    have hnormL : q ^ (k + j) * (Rset.card : ℝ) = ‖((Fintype.card F : ℂ) ^ (k + j)) * (Rset.card : ℂ)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    rw [hnormL, hEq_C, ← hsum_split]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun θ _ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [sum_V_residueChar_mul_eq_ite (by omega : h1 ≤ a1) hψ A.1.2.1 A.1.2.2,
        sum_V_residueChar_mul_eq_ite (by omega : h2 ≤ a2) hψ A.2.1.2.1 A.2.1.2.2,
        sum_V_residueChar_mul_eq_ite (by omega : h3 ≤ a3) hψ A.2.2.1.2.1 A.2.2.1.2.2,
        sum_V_residueChar_mul_eq_ite (by omega : h4 ≤ a4) hψ A.2.2.2.2.1 A.2.2.2.2.2]
    rw [show a1 - h1 = a - H by omega, show a2 - h2 = a - H by omega,
        show a3 - h3 = a - H by omega, show a4 - h4 = a - H by omega]
    have h3neg : ((qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val)) %ₘ A.2.2.1.val ∈ V F (a - H) ↔
        ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) := by
      rw [show (qVpart D' A.2.2.1.val G.val * (-w.val)) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * (-θ.val) =
        -((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) by ring]
      exact hneg_mem A.2.2.1.2.1 _
    have h4neg : ((qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val)) %ₘ A.2.2.2.val ∈ V F (a - H) ↔
        ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H) := by
      rw [show (qVpart D' A.2.2.2.val G.val * (-w.val)) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * (-θ.val) =
        -((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) by ring]
      exact hneg_mem A.2.2.2.2.1 _
    rw [h3neg, h4neg]
    by_cases c1 : ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) <;>
    by_cases c2 : ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) <;>
    by_cases c3 : ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) <;>
    by_cases c4 : ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
    · simp only [c1, c2, c3, c4, and_self, ite_true, mul_one, norm_mul, norm_pow, Complex.norm_natCast]
      rw [← pow_add, ← pow_add, ← pow_add, show h1 + h2 + h3 + h4 = 4 * H - uStar by omega]
    all_goals simp [c1, c2, c3, c4]
  have hqkj : 0 < q ^ (k + j) := pow_pos hq0 _
  calc (Rset.card : ℝ) = (q ^ (k + j))⁻¹ * (q ^ (k + j) * (Rset.card : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hqkj.ne', one_mul]
    _ ≤ (q ^ (k + j))⁻¹ * (q ^ (4 * H - uStar) * _) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

private theorem qdvd_row_theta_ne_zero_le [Fintype F] {a H j aν hν : ℕ} {Gval Gν θ : F[X]}
    (hHa : H ≤ a) (hj : j ≤ 2 * H) {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hhν : hν ≤ aν) (hdif : aν - hν = a - H) (hGne : Gval ≠ 0) (hGν : Gν ∈ monicDivisors Gval)
    (hθm : θ ∈ V F j) (hθne : θ ≠ 0) :
    (((Finset.univ : Finset (M F (aν - Gν.natDegree) × V F Gν.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)).card : ℝ) ≤
      Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) * (Fintype.card F : ℝ) ^ (a - H) := by
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  obtain ⟨hGm, _⟩ := (mem_monicDivisors_iff hGne).mp hGν
  by_cases hle : Gν.natDegree ≤ aν
  · exact card_one_row_theta_ne_zero_le hHa hj hle hdif hhν hGm rfl hθm hθne hCdiv hε₁ hdiv
  · have hsub : ((Finset.univ : Finset (M F (aν - Gν.natDegree) × V F Gν.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)).card ≤
        Fintype.card (V F (a - H)) := by
      refine Finset.card_le_card_of_injOn
        (fun p => if hr : (p.2.val * p.1.val + X ^ (a - H) * θ) %ₘ (Gν * p.1.val) ∈ V F (a - H)
          then ⟨_, hr⟩ else 0)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp1 p₂ hp2 hEq => by
          have e1 : p₁.1 = p₂.1 := Subtype.ext (by
            have h1' := eq_one_of_monic_natDegree_zero p₁.1.2.1 (by rw [p₁.1.2.2]; omega)
            have h2' := eq_one_of_monic_natDegree_zero p₂.1.2.1 (by rw [p₂.1.2.2]; omega)
            exact h1'.trans h2'.symm)
          have hr1 := (Finset.mem_filter.mp hp1).2
          have hr2 := (Finset.mem_filter.mp hp2).2
          dsimp only at hEq; rw [dite_eq_left hr1, dite_eq_left hr2] at hEq
          have hremEq : (p₁.2.val * p₁.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₁.1.val) =
              (p₂.2.val * p₂.1.val + X ^ (a - H) * θ) %ₘ (Gν * p₂.1.val) := congrArg Subtype.val hEq
          have h1val : p₁.1.val = 1 := eq_one_of_monic_natDegree_zero p₁.1.2.1 (by rw [p₁.1.2.2]; omega)
          rw [← e1, h1val, mul_one, mul_one, mul_one] at hremEq
          have hd := dvd_sub (dvd_modByMonic_sub (p₂.2.val + X ^ (a - H) * θ) Gν)
            (dvd_modByMonic_sub (p₁.2.val + X ^ (a - H) * θ) Gν)
          rw [hremEq] at hd
          have hGd : Gν ∣ p₁.2.val - p₂.2.val := by convert hd using 1; ring
          have hηEq : p₁.2 = p₂.2 := Subtype.ext (sub_eq_zero.mp (by
            by_contra hne
            have hl := natDegree_le_of_dvd hGd hne
            have hu := Polynomial.mem_degreeLT.mp ((V F Gν.natDegree).sub_mem p₁.2.2 p₂.2.2)
            rw [degree_eq_natDegree hne, Nat.cast_lt] at hu; omega))
          exact Prod.ext e1 hηEq)
    calc _ ≤ (Fintype.card (V F (a - H)) : ℝ) := by exact_mod_cast hsub
      _ = 1 * q ^ (a - H) := by rw [card_V, Nat.cast_pow, one_mul]
      _ ≤ Cdiv * q ^ (ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (a - H) :=
          mul_le_mul_of_nonneg_right
            (by calc (1 : ℝ) = 1 * 1 := by ring
                  _ ≤ _ := mul_le_mul hCdiv (Real.one_le_rpow hq1 (by positivity)) (by norm_num) (by linarith))
            (by positivity)

theorem q_dvd_Dprime_sum_bound [Fintype F] {a H g u₁ u₂ u₃ u₄ j ℓ k : ℕ}
    (_hH : 0 < H) (hHa : H ≤ a)
    (hu1 : u₁ ≤ H) (hu2 : u₂ ≤ H) (hu3 : u₃ ≤ H) (hu4 : u₄ ≤ H)
    (hj : j ≤ 2 * H) (hkℓ : k ≤ ℓ)
    (hdD_pos : a - H + j < 4 * a - g - (u₁ + u₂ + u₃ + u₄))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let uStar := u₁ + u₂ + u₃ + u₄
    let dD := 4 * a - g - uStar
    let S_A := (Finset.univ : Finset (M F (a - u₁) × M F (a - u₂) × M F (a - u₃) × M F (a - u₄))).filter
      (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = dD)
    ((Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ ℓ) *
      (∑ A ∈ S_A,
        let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D'),
          ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D'),
            (((Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter
              (fun r => G.val ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∧
                reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F (dD + H - a - j))).card : ℝ)) ≤
      Cdiv ^ 8 * (Fintype.card F : ℝ) ^ (4 * (a + H)) *
        (Fintype.card F : ℝ) ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
        ((Fintype.card F : ℝ) ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
            ((max (a - H) (k + uStar - 2 * H) : ℕ) : ℤ)) +
          (Fintype.card F : ℝ) ^ (-4 * (H : ℤ) - (uStar : ℤ))) := by
  classical
  dsimp only
  set uStar := u₁ + u₂ + u₃ + u₄
  set dD := 4 * a - g - uStar
  let a1 := a - u₁; let a2 := a - u₂; let a3 := a - u₃; let a4 := a - u₄
  let h1 := H - u₁; let h2 := H - u₂; let h3 := H - u₃; let h4 := H - u₄
  let S_A := (Finset.univ : Finset (M F a1 × M F a2 × M F a3 × M F a4)).filter
    (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = dD)
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hQ_card : ∀ (D' : F[X]), D' ≠ 0 → D'.natDegree = dD → ∀ (G : F[X]),
      (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G ∣ Q.val ∧ Q.val ∣ D')).card : ℝ) ≤
        Cdiv * q ^ (ε₁ * (dD : ℝ)) := fun D' hDne hDd G => by
    have hsub : ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G ∣ Q.val ∧ Q.val ∣ D')).image Subtype.val ⊆
        monicDivisors D' := fun Qval hQ => by
      obtain ⟨Q, hQm, rfl⟩ := Finset.mem_image.mp hQ
      exact (mem_monicDivisors_iff hDne).mpr ⟨Q.2.1, (Finset.mem_filter.mp hQm).2.2⟩
    have hnat : ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G ∣ Q.val ∧ Q.val ∣ D')).card ≤
        (monicDivisors D').card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact (by exact_mod_cast hnat : _ ≤ ((monicDivisors D').card : ℝ)).trans
      ((hdiv D' hDne).trans_eq (by rw [hDd]))
  have hQ_card_free : ∀ (G : M F k),
      (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val)).card : ℝ) ≤ q ^ (ℓ - k) := fun G => by
    have hsub : ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val)).card ≤
        (Finset.univ : Finset (M F (ℓ - k))).card := by
      refine Finset.card_le_card_of_injOn
        (fun Q => if hd : G.val ∣ Q.val then
          ⟨Q.val / G.val, by
            have hmul := EuclideanDomain.mul_div_cancel' G.2.1.ne_zero hd
            have hqm : (Q.val / G.val).Monic := G.2.1.of_mul_monic_left (hmul.symm ▸ Q.2.1)
            have hdeg := congrArg natDegree hmul
            rw [G.2.1.natDegree_mul hqm, G.2.2, Q.2.2] at hdeg
            exact ⟨hqm, by omega⟩⟩
          else ⟨X ^ (ℓ - k), monic_X_pow _, natDegree_X_pow _⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun Q₁ h1 Q₂ h2 hEq => by
          have d1 := (Finset.mem_filter.mp h1).2
          have d2 := (Finset.mem_filter.mp h2).2
          dsimp only at hEq; rw [dite_eq_left d1, dite_eq_left d2] at hEq
          have hv : Q₁.val / G.val = Q₂.val / G.val := congrArg Subtype.val hEq
          exact Subtype.ext (by
            rw [← EuclideanDomain.mul_div_cancel' G.2.1.ne_zero d1,
                ← EuclideanDomain.mul_div_cancel' G.2.1.ne_zero d2, hv]))
    exact (by exact_mod_cast hsub : _ ≤ (Fintype.card (M F (ℓ - k)) : ℝ)).trans_eq (by rw [card_M, Nat.cast_pow])
  let Z0 (A : M F a1 × M F a2 × M F a3 × M F a4) (G : M F k) : ℝ :=
    let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
    ∑ w : V F k, if
      (qVpart D' A.1.val G.val * w.val) %ₘ (qGpart D' A.1.val G.val) ∈ V F ((qGpart D' A.1.val G.val).natDegree - h1) ∧
      (qVpart D' A.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.1.val G.val) ∈ V F ((qGpart D' A.2.1.val G.val).natDegree - h2) ∧
      (qVpart D' A.2.2.1.val G.val * w.val) %ₘ (qGpart D' A.2.2.1.val G.val) ∈ V F ((qGpart D' A.2.2.1.val G.val).natDegree - h3) ∧
      (qVpart D' A.2.2.2.val G.val * w.val) %ₘ (qGpart D' A.2.2.2.val G.val) ∈ V F ((qGpart D' A.2.2.2.val G.val).natDegree - h4)
    then (1 : ℝ) else 0
  let Z1 (A : M F a1 × M F a2 × M F a3 × M F a4) (G : M F k) : ℝ :=
    let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
    ∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
      ∑ w : V F k, if
        ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
        ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
      then (1 : ℝ) else 0
  have hθ0_total :
      (q ^ k / q ^ ℓ) *
        (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
          (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
            (q ^ (4 * H - uStar) / q ^ (k + j) * Z0 A G)) ≤
      Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
        q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) + ((max (a - H) (k + uStar - 2 * H) : ℕ) : ℤ)) := by
    have hA_card := card_A4_with_lcm_deg_eq (F := F) (a₁ := a1) (a₂ := a2) (a₃ := a3) (a₄ := a4) (d := dD)
      (by linarith) hε₁ hdiv
    have hinner : ∀ A ∈ S_A,
        (∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
          (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
            (q ^ (4 * H - uStar) / q ^ (k + j) * Z0 A G)) ≤
        Cdiv ^ 2 * q ^ (2 * ε₁ * (dD : ℝ)) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
          q ^ (max (a - H) (k + uStar - 2 * H)) := fun A hA => by
      set D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      have hDm : D'.Monic := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
      have hDd : D'.natDegree = dD := (Finset.mem_filter.mp hA).2
      obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
      have hG_cnt : (((Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D')).card : ℝ) ≤
          Cdiv * q ^ (ε₁ * (dD : ℝ)) := by
        have hsub : ((Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D')).image Subtype.val ⊆ monicDivisors D' := by
          intro Gv hG; obtain ⟨G, hGm, rfl⟩ := Finset.mem_image.mp hG
          exact (mem_monicDivisors_iff hDm.ne_zero).mpr ⟨G.2.1, (Finset.mem_filter.mp hGm).2⟩
        have hnat : ((Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D')).card ≤ (monicDivisors D').card := by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]; exact Finset.card_le_card hsub
        exact (by exact_mod_cast hnat : _ ≤ ((monicDivisors D').card : ℝ)).trans ((hdiv D' hDm.ne_zero).trans_eq (by rw [hDd]))
      have hZ0_le : ∀ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D'),
          Z0 A G ≤ q ^ (max (a - H) (k + uStar - 2 * H)) := fun G hGF => by
        have hGD : G.val ∣ D' := (Finset.mem_filter.mp hGF).2
        have hp1 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.1.2.1 G.2.1 A.1.2.2 d1D hGD
        have hp2 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.1.2.1 G.2.1 A.2.1.2.2 d2D hGD
        have hp3 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.1.2.1 G.2.1 A.2.2.1.2.2 d3D hGD
        have hp4 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.2.2.1 G.2.1 A.2.2.2.2.2 d4D hGD
        have hlcm := qdvd_lcm4_G_eq A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1 G.2.1 hGD
        have hbd := card_four_row_w_zero_le (F := F) hHa hu1 hu2 hu3 hu4 G.2.1 G.2.2
          hp1.1 hp2.1 hp3.1 hp4.1
          (show (qGpart D' A.1.val G.val).natDegree ≤ a - u₁ by
            have := natDegree_le_of_dvd hp1.2.1 A.1.2.1.ne_zero; rwa [A.1.2.2] at this)
          (show (qGpart D' A.2.1.val G.val).natDegree ≤ a - u₂ by
            have := natDegree_le_of_dvd hp2.2.1 A.2.1.2.1.ne_zero; rwa [A.2.1.2.2] at this)
          (show (qGpart D' A.2.2.1.val G.val).natDegree ≤ a - u₃ by
            have := natDegree_le_of_dvd hp3.2.1 A.2.2.1.2.1.ne_zero; rwa [A.2.2.1.2.2] at this)
          (show (qGpart D' A.2.2.2.val G.val).natDegree ≤ a - u₄ by
            have := natDegree_le_of_dvd hp4.2.1 A.2.2.2.2.1.ne_zero; rwa [A.2.2.2.2.2] at this)
          hlcm hp1.2.2.2.1 hp2.2.2.2.1 hp3.2.2.2.1 hp4.2.2.2.1
        dsimp only [Z0]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp only [q]; exact_mod_cast hbd
      calc _ ≤ ∑ _G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ D'),
              (Cdiv * q ^ (ε₁ * (dD : ℝ))) * (q ^ (4 * H - uStar) / q ^ (k + j) * q ^ (max (a - H) (k + uStar - 2 * H))) :=
            Finset.sum_le_sum fun G hG =>
              mul_le_mul (hQ_card D' hDm.ne_zero hDd G.val)
                (mul_le_mul_of_nonneg_left (hZ0_le G hG) (by positivity))
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
                (by positivity)
        _ ≤ (Cdiv * q ^ (ε₁ * (dD : ℝ))) *
              ((Cdiv * q ^ (ε₁ * (dD : ℝ))) * (q ^ (4 * H - uStar) / q ^ (k + j) * q ^ (max (a - H) (k + uStar - 2 * H)))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hG_cnt (by positivity)
        _ = Cdiv ^ 2 * (q ^ (ε₁ * (dD : ℝ)) * q ^ (ε₁ * (dD : ℝ))) *
              (q ^ (4 * H - uStar) / q ^ (k + j)) * q ^ (max (a - H) (k + uStar - 2 * H)) := by ring
        _ = Cdiv ^ 2 * q ^ (2 * ε₁ * (dD : ℝ)) *
              (q ^ (4 * H - uStar) / q ^ (k + j)) * q ^ (max (a - H) (k + uStar - 2 * H)) := by
            rw [← Real.rpow_add hq0, show ε₁ * (dD : ℝ) + ε₁ * (dD : ℝ) = 2 * ε₁ * (dD : ℝ) by ring]
    calc _ ≤ (q ^ k / q ^ ℓ) * ((S_A.card : ℝ) * (Cdiv ^ 2 * q ^ (2 * ε₁ * (dD : ℝ)) *
              (q ^ (4 * H - uStar) / q ^ (k + j)) * q ^ (max (a - H) (k + uStar - 2 * H)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum hinner).trans_eq (by simp)
      _ ≤ (q ^ k / q ^ ℓ) * ((Cdiv ^ 4 * q ^ (4 * ε₁ * (dD : ℝ)) * q ^ dD) *
              (Cdiv ^ 2 * q ^ (2 * ε₁ * (dD : ℝ)) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
                q ^ (max (a - H) (k + uStar - 2 * H)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_card (by positivity)) (by positivity)
      _ = Cdiv ^ 6 * q ^ (6 * ε₁ * (dD : ℝ)) *
            ((q ^ k / q ^ ℓ) * q ^ dD * (q ^ (4 * H - uStar) / q ^ (k + j)) *
              q ^ (max (a - H) (k + uStar - 2 * H))) := by
            have : q ^ (4 * ε₁ * (dD : ℝ)) * q ^ (2 * ε₁ * (dD : ℝ)) = q ^ (6 * ε₁ * (dD : ℝ)) := by
              rw [← Real.rpow_add hq0]; congr 1; ring
            rw [← this]; ring
      _ ≤ Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
            q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) + ((max (a - H) (k + uStar - 2 * H) : ℕ) : ℤ)) := by
            have hc68 : Cdiv ^ 6 ≤ Cdiv ^ 8 := pow_le_pow_right₀ hCdiv (by norm_num)
            have heps : q ^ (6 * ε₁ * (dD : ℝ)) ≤ q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
              have hdle : (dD : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : dD ≤ 4 * a)
              have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
              have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
              have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
              push_cast; nlinarith
            have hmain : (q ^ k / q ^ ℓ) * q ^ dD * (q ^ (4 * H - uStar) / q ^ (k + j)) *
                q ^ (max (a - H) (k + uStar - 2 * H)) =
                q ^ (4 * (a + H)) * q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
                  ((max (a - H) (k + uStar - 2 * H) : ℕ) : ℤ)) := by
              have hgu : g + uStar ≤ 4 * a := by omega
              have huH : uStar ≤ 4 * H := by omega
              have hdD_z : (dD : ℤ) = 4 * (a : ℤ) - (g : ℤ) - (uStar : ℤ) := by
                change ((4 * a - g - uStar : ℕ) : ℤ) = _; omega
              have h4H_z : ((4 * H - uStar : ℕ) : ℤ) = 4 * (H : ℤ) - (uStar : ℤ) := by omega
              have hz : ∀ n : ℕ, (q ^ n : ℝ) = q ^ (n : ℤ) := fun n => (zpow_natCast q n).symm
              rw [hz k, hz ℓ, hz dD, hz (4 * H - uStar), hz (k + j), hz (max (a - H) (k + uStar - 2 * H)), hz (4 * (a + H))]
              rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg, ← zpow_neg]
              simp only [← zpow_add₀ hq0.ne']
              congr 1; push_cast; rw [hdD_z, h4H_z]; ring
            rw [hmain]
            calc Cdiv ^ 6 * q ^ (6 * ε₁ * (dD : ℝ)) * _
                ≤ Cdiv ^ 8 * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) * _ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hc68 heps (by positivity) (by positivity)) (by positivity)
              _ = _ := by ring
  have hθnz_total :
      (q ^ k / q ^ ℓ) *
        (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
          (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
            (q ^ (4 * H - uStar) / q ^ (k + j) * Z1 A G)) ≤
      Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
        q ^ (-4 * (H : ℤ) - (uStar : ℤ)) := by
    have hdropQ : ∀ A ∈ S_A, ∀ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
        (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) ≤ q ^ (ℓ - k) :=
      fun A _ G _ => by
        have hsub : (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) ⊆
            (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val) :=
          fun Q hQ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2.1⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hQ_card_free G)
    let Good (G₁ G₂ G₃ G₄ : F[X]) (θ : V F j) : ℝ :=
      (((Finset.univ : Finset (M F (a1 - G₁.natDegree) × V F G₁.natDegree)).filter fun p =>
          (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₁ * p.1.val) ∈ V F (a - H)).card : ℝ) *
      (((Finset.univ : Finset (M F (a2 - G₂.natDegree) × V F G₂.natDegree)).filter fun p =>
          (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₂ * p.1.val) ∈ V F (a - H)).card : ℝ) *
      (((Finset.univ : Finset (M F (a3 - G₃.natDegree) × V F G₃.natDegree)).filter fun p =>
          (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₃ * p.1.val) ∈ V F (a - H)).card : ℝ) *
      (((Finset.univ : Finset (M F (a4 - G₄.natDegree) × V F G₄.natDegree)).filter fun p =>
          (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₄ * p.1.val) ∈ V F (a - H)).card : ℝ)
    let rowPred (A : M F a1 × M F a2 × M F a3 × M F a4) (G : M F k) (θ : V F j) (w : V F k) : Prop :=
      let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      ((qVpart D' A.1.val G.val * w.val) * qEpart A.1.val (qGpart D' A.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.1.val ∈ V F (a - H) ∧
      ((qVpart D' A.2.1.val G.val * w.val) * qEpart A.2.1.val (qGpart D' A.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.1.val ∈ V F (a - H) ∧
      ((qVpart D' A.2.2.1.val G.val * w.val) * qEpart A.2.2.1.val (qGpart D' A.2.2.1.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.1.val ∈ V F (a - H) ∧
      ((qVpart D' A.2.2.2.val G.val * w.val) * qEpart A.2.2.2.val (qGpart D' A.2.2.2.val G.val) + X ^ (a - H) * θ.val) %ₘ A.2.2.2.val ∈ V F (a - H)
    have hsum_Z1 : (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), Z1 A G) ≤
        ∑ G : M F k, ∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
          ∑ G₁ ∈ monicDivisors G.val, ∑ G₂ ∈ monicDivisors G.val, ∑ G₃ ∈ monicDivisors G.val, ∑ G₄ ∈ monicDivisors G.val,
            Good G₁ G₂ G₃ G₄ θ := by
      have hswap : (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), Z1 A G) =
          ∑ G : M F k, ∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
            ∑ A ∈ S_A.filter (fun A => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
              ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0 := by
        have hfl : ∀ A ∈ S_A, (∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), Z1 A G) =
            ∑ G : M F k, if G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val then Z1 A G else 0 :=
          fun A _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl hfl, Finset.sum_comm]
        refine Finset.sum_congr rfl fun G _ => ?_
        have hpush : ∀ A ∈ S_A, (if G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val then Z1 A G else 0) =
            ∑ θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
              if G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val then
                ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0 else 0 := fun A _ => by
          by_cases h : G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          · simp only [h, ite_true, Z1, rowPred]
          · simp only [h, ite_false, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ => (Finset.sum_filter _ _).symm
      rw [hswap]
      refine Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun θ _ => ?_
      let SA_G := S_A.filter fun A => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      let Fiber (G₁ G₂ G₃ G₄ : F[X]) := SA_G.filter fun A =>
        let D' := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        qGpart D' A.1.val G.val = G₁ ∧ qGpart D' A.2.1.val G.val = G₂ ∧
        qGpart D' A.2.2.1.val G.val = G₃ ∧ qGpart D' A.2.2.2.val G.val = G₄
      have hpartG : (∑ A ∈ SA_G, ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0) ≤
          ∑ G₁ ∈ monicDivisors G.val, ∑ G₂ ∈ monicDivisors G.val, ∑ G₃ ∈ monicDivisors G.val, ∑ G₄ ∈ monicDivisors G.val,
            ∑ A ∈ Fiber G₁ G₂ G₃ G₄, ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0 := by
        let fG (A : M F a1 × M F a2 × M F a3 × M F a4) : ℝ := ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0
        have hf_eq : (∑ A ∈ SA_G, fG A) =
            ∑ x ∈ (monicDivisors G.val ×ˢ (monicDivisors G.val ×ˢ (monicDivisors G.val ×ˢ monicDivisors G.val))),
              ∑ A ∈ Fiber x.1 x.2.1 x.2.2.1 x.2.2.2, fG A := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext A; simp only [Finset.mem_biUnion, Finset.mem_product, Fiber, Finset.mem_filter]
            constructor
            · intro hA
              have hGD : G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val := (Finset.mem_filter.mp hA).2
              have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
              obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
              have p1 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.1.2.1 G.2.1 A.1.2.2 d1 hGD
              have p2 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.1.2.1 G.2.1 A.2.1.2.2 d2 hGD
              have p3 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.1.2.1 G.2.1 A.2.2.1.2.2 d3 hGD
              have p4 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm A.2.2.2.2.1 G.2.1 A.2.2.2.2.2 d4 hGD
              exact ⟨(_, _, _, _),
                ⟨(mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨p1.1, p1.2.2.1⟩,
                 (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨p2.1, p2.2.2.1⟩,
                 (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨p3.1, p3.2.2.1⟩,
                 (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨p4.1, p4.2.2.1⟩⟩,
                hA, rfl, rfl, rfl, rfl⟩
            · rintro ⟨_, _, hA, _⟩; exact hA
          · intro x₁ _ x₂ _ hne; exact Finset.disjoint_left.mpr fun A h1 h2 => by
              have e1 := (Finset.mem_filter.mp h1).2
              have e2 := (Finset.mem_filter.mp h2).2
              exact hne (Prod.ext (e1.1.symm.trans e2.1) (Prod.ext (e1.2.1.symm.trans e2.2.1)
                (Prod.ext (e1.2.2.1.symm.trans e2.2.2.1) (e1.2.2.2.symm.trans e2.2.2.2))))
        refine hf_eq.le.trans_eq ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun G₁ _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun G₂ _ => ?_
        rw [Finset.sum_product]
      refine hpartG.trans (Finset.sum_le_sum fun G₁ hG₁ => Finset.sum_le_sum fun G₂ hG₂ =>
        Finset.sum_le_sum fun G₃ hG₃ => Finset.sum_le_sum fun G₄ hG₄ => ?_)
      let R1 := (Finset.univ : Finset (M F (a1 - G₁.natDegree) × V F G₁.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₁ * p.1.val) ∈ V F (a - H)
      let R2 := (Finset.univ : Finset (M F (a2 - G₂.natDegree) × V F G₂.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₂ * p.1.val) ∈ V F (a - H)
      let R3 := (Finset.univ : Finset (M F (a3 - G₃.natDegree) × V F G₃.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₃ * p.1.val) ∈ V F (a - H)
      let R4 := (Finset.univ : Finset (M F (a4 - G₄.natDegree) × V F G₄.natDegree)).filter fun p =>
        (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (G₄ * p.1.val) ∈ V F (a - H)
      have hGood_eq : Good G₁ G₂ G₃ G₄ θ = ((R1 ×ˢ (R2 ×ˢ (R3 ×ˢ R4))).card : ℝ) := by
        dsimp only [Good]
        rw [Finset.card_product, Finset.card_product, Finset.card_product]
        push_cast; ring
      rw [hGood_eq]
      let PairS := ((Fiber G₁ G₂ G₃ G₄) ×ˢ (Finset.univ : Finset (V F k))).filter fun x => rowPred x.1 G θ x.2
      have hLHS_eq : (∑ A ∈ Fiber G₁ G₂ G₃ G₄, ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0) = (PairS.card : ℝ) := by
        have hstep1 : (∑ A ∈ Fiber G₁ G₂ G₃ G₄, ∑ w : V F k, if rowPred A G θ w then (1 : ℝ) else 0) =
            ∑ x ∈ (Fiber G₁ G₂ G₃ G₄) ×ˢ (Finset.univ : Finset (V F k)),
              if rowPred x.1 G θ x.2 then (1 : ℝ) else 0 := by
          rw [Finset.sum_product]
        rw [hstep1, ← Finset.sum_filter]
        simp [PairS]
      rw [hLHS_eq]
      by_cases hG_lcm : lcm4 G₁ G₂ G₃ G₄ = G.val
      · obtain ⟨hG1m, _⟩ := (mem_monicDivisors_iff G.2.1.ne_zero).mp hG₁
        obtain ⟨hG2m, _⟩ := (mem_monicDivisors_iff G.2.1.ne_zero).mp hG₂
        obtain ⟨hG3m, _⟩ := (mem_monicDivisors_iff G.2.1.ne_zero).mp hG₃
        obtain ⟨hG4m, _⟩ := (mem_monicDivisors_iff G.2.1.ne_zero).mp hG₄
        let mkPair {aν : ℕ} (Gν : F[X]) (hGνm : Gν.Monic) (Aν : M F aν) (vν w : F[X]) :
            M F (aν - Gν.natDegree) × V F Gν.natDegree :=
          if h : Aν.val / Gν ∈ M F (aν - Gν.natDegree) then
            (⟨Aν.val / Gν, h⟩, ⟨(vν * w) %ₘ Gν, Polynomial.mem_degreeLT.mpr (by
              rw [← degree_eq_natDegree hGνm.ne_zero]; exact degree_modByMonic_lt _ hGνm)⟩)
          else (⟨X ^ (aν - Gν.natDegree), monic_X_pow _, natDegree_X_pow _⟩, 0)
        let φ (x : (M F a1 × M F a2 × M F a3 × M F a4) × V F k) :=
          let D' := lcm4 x.1.1.val x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.val
          (mkPair G₁ hG1m x.1.1 (qVpart D' x.1.1.val G.val) x.2.val,
           mkPair G₂ hG2m x.1.2.1 (qVpart D' x.1.2.1.val G.val) x.2.val,
           mkPair G₃ hG3m x.1.2.2.1 (qVpart D' x.1.2.2.1.val G.val) x.2.val,
           mkPair G₄ hG4m x.1.2.2.2 (qVpart D' x.1.2.2.2.val G.val) x.2.val)
        have hnat : PairS.card ≤ (R1 ×ˢ (R2 ×ˢ (R3 ×ˢ R4))).card := by
          refine Finset.card_le_card_of_injOn φ ?_ ?_
          · intro x hx
            obtain ⟨hxP, hc1, hc2, hc3, hc4⟩ := Finset.mem_filter.mp hx
            have hxF := (Finset.mem_product.mp hxP).1
            obtain ⟨hxSA, hEq1, hEq2, hEq3, hEq4⟩ := Finset.mem_filter.mp hxF
            have hGD := (Finset.mem_filter.mp hxSA).2
            set D' := lcm4 x.1.1.val x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.val
            have hDm := lcm4_monic x.1.1.2.1.ne_zero x.1.2.1.2.1.ne_zero x.1.2.2.1.2.1.ne_zero x.1.2.2.2.2.1.ne_zero
            obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all x.1.1.2.1.ne_zero x.1.2.1.2.1.ne_zero x.1.2.2.1.2.1.ne_zero x.1.2.2.2.2.1.ne_zero
            have p1 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm x.1.1.2.1 G.2.1 x.1.1.2.2 d1 hGD
            have p2 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm x.1.2.1.2.1 G.2.1 x.1.2.1.2.2 d2 hGD
            have p3 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm x.1.2.2.1.2.1 G.2.1 x.1.2.2.1.2.2 d3 hGD
            have p4 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm x.1.2.2.2.2.1 G.2.1 x.1.2.2.2.2.2 d4 hGD
            have hmk_mem : ∀ {aν : ℕ} {Gν : F[X]} (hGνm : Gν.Monic) (Aν : M F aν) (vν : F[X]),
                Aν.val / Gν ∈ M F (aν - Gν.natDegree) → Gν * (Aν.val / Gν) = Aν.val →
                ((vν * x.2.val) * (Aν.val / Gν) + X ^ (a - H) * θ.val) %ₘ Aν.val ∈ V F (a - H) →
                mkPair Gν hGνm Aν vν x.2.val ∈
                  (Finset.univ : Finset (M F (aν - Gν.natDegree) × V F Gν.natDegree)).filter fun p =>
                    (p.2.val * p.1.val + X ^ (a - H) * θ.val) %ₘ (Gν * p.1.val) ∈ V F (a - H) := by
              intro aν Gν hGνm Aν vν hEM hGE hmc
              dsimp only [mkPair]; rw [dite_eq_left hEM]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hGE]
              have hEqm : (((vν * x.2.val) %ₘ Gν) * (Aν.val / Gν) + X ^ (a - H) * θ.val) %ₘ Aν.val =
                  ((vν * x.2.val) * (Aν.val / Gν) + X ^ (a - H) * θ.val) %ₘ Aν.val :=
                modByMonic_eq_of_dvd_sub Aν.2.1 (by
                  have hsub := dvd_modByMonic_sub (vν * x.2.val) Gν
                  have hmul : Gν * (Aν.val / Gν) ∣ ((vν * x.2.val) %ₘ Gν - vν * x.2.val) * (Aν.val / Gν) :=
                    mul_dvd_mul_right hsub _
                  rw [hGE] at hmul
                  convert hmul using 1; ring)
              rwa [hEqm]
            exact Finset.mem_product.mpr
              ⟨hmk_mem hG1m x.1.1 _ (hEq1 ▸ p1.2.2.2.2.1) (hEq1 ▸ p1.2.2.2.2.2.1) (hEq1 ▸ hc1),
               Finset.mem_product.mpr
                ⟨hmk_mem hG2m x.1.2.1 _ (hEq2 ▸ p2.2.2.2.2.1) (hEq2 ▸ p2.2.2.2.2.2.1) (hEq2 ▸ hc2),
                 Finset.mem_product.mpr
                  ⟨hmk_mem hG3m x.1.2.2.1 _ (hEq3 ▸ p3.2.2.2.2.1) (hEq3 ▸ p3.2.2.2.2.2.1) (hEq3 ▸ hc3),
                   hmk_mem hG4m x.1.2.2.2 _ (hEq4 ▸ p4.2.2.2.2.1) (hEq4 ▸ p4.2.2.2.2.2.1) (hEq4 ▸ hc4)⟩⟩⟩
          · intro x₁ hx₁ x₂ hx₂ hEq
            have hf1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).1)
            have hf2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₂).1).1)
            have hGD1 := (Finset.mem_filter.mp hf1.1).2
            have hGD2 := (Finset.mem_filter.mp hf2.1).2
            have hDm1 := lcm4_monic x₁.1.1.2.1.ne_zero x₁.1.2.1.2.1.ne_zero x₁.1.2.2.1.2.1.ne_zero x₁.1.2.2.2.2.1.ne_zero
            have hDm2 := lcm4_monic x₂.1.1.2.1.ne_zero x₂.1.2.1.2.1.ne_zero x₂.1.2.2.1.2.1.ne_zero x₂.1.2.2.2.2.1.ne_zero
            obtain ⟨d11, d12, d13, d14⟩ := dvd_lcm4_all x₁.1.1.2.1.ne_zero x₁.1.2.1.2.1.ne_zero x₁.1.2.2.1.2.1.ne_zero x₁.1.2.2.2.2.1.ne_zero
            obtain ⟨d21, d22, d23, d24⟩ := dvd_lcm4_all x₂.1.1.2.1.ne_zero x₂.1.2.1.2.1.ne_zero x₂.1.2.2.1.2.1.ne_zero x₂.1.2.2.2.2.1.ne_zero
            have p11 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm1 x₁.1.1.2.1 G.2.1 x₁.1.1.2.2 d11 hGD1
            have p12 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm1 x₁.1.2.1.2.1 G.2.1 x₁.1.2.1.2.2 d12 hGD1
            have p13 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm1 x₁.1.2.2.1.2.1 G.2.1 x₁.1.2.2.1.2.2 d13 hGD1
            have p14 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm1 x₁.1.2.2.2.2.1 G.2.1 x₁.1.2.2.2.2.2 d14 hGD1
            have p21 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm2 x₂.1.1.2.1 G.2.1 x₂.1.1.2.2 d21 hGD2
            have p22 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm2 x₂.1.2.1.2.1 G.2.1 x₂.1.2.1.2.2 d22 hGD2
            have p23 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm2 x₂.1.2.2.1.2.1 G.2.1 x₂.1.2.2.1.2.2 d23 hGD2
            have p24 := qdvd_part_one (a := a) (H := H) (ψ := ψ) hDm2 x₂.1.2.2.2.2.1 G.2.1 x₂.1.2.2.2.2.2 d24 hGD2
            dsimp only [φ, mkPair] at hEq
            rw [dite_eq_left (hf1.2.1 ▸ p11.2.2.2.2.1), dite_eq_left (hf1.2.2.1 ▸ p12.2.2.2.2.1),
                dite_eq_left (hf1.2.2.2.1 ▸ p13.2.2.2.2.1), dite_eq_left (hf1.2.2.2.2 ▸ p14.2.2.2.2.1),
                dite_eq_left (hf2.2.1 ▸ p21.2.2.2.2.1), dite_eq_left (hf2.2.2.1 ▸ p22.2.2.2.2.1),
                dite_eq_left (hf2.2.2.2.1 ▸ p23.2.2.2.2.1), dite_eq_left (hf2.2.2.2.2 ▸ p24.2.2.2.2.1)] at hEq
            have hA1 : x₁.1.1 = x₂.1.1 := Subtype.ext (by
              have he : x₁.1.1.val / G₁ = x₂.1.1.val / G₁ := congrArg (fun z => z.1.1.val) hEq
              have e1 : G₁ * (x₁.1.1.val / G₁) = x₁.1.1.val := hf1.2.1 ▸ p11.2.2.2.2.2.1
              have e2 : G₁ * (x₂.1.1.val / G₁) = x₂.1.1.val := hf2.2.1 ▸ p21.2.2.2.2.2.1
              rw [← e1, ← e2, he])
            have hA2 : x₁.1.2.1 = x₂.1.2.1 := Subtype.ext (by
              have he : x₁.1.2.1.val / G₂ = x₂.1.2.1.val / G₂ := congrArg (fun z => z.2.1.1.val) hEq
              have e1 : G₂ * (x₁.1.2.1.val / G₂) = x₁.1.2.1.val := hf1.2.2.1 ▸ p12.2.2.2.2.2.1
              have e2 : G₂ * (x₂.1.2.1.val / G₂) = x₂.1.2.1.val := hf2.2.2.1 ▸ p22.2.2.2.2.2.1
              rw [← e1, ← e2, he])
            have hA3 : x₁.1.2.2.1 = x₂.1.2.2.1 := Subtype.ext (by
              have he : x₁.1.2.2.1.val / G₃ = x₂.1.2.2.1.val / G₃ := congrArg (fun z => z.2.2.1.1.val) hEq
              have e1 : G₃ * (x₁.1.2.2.1.val / G₃) = x₁.1.2.2.1.val := hf1.2.2.2.1 ▸ p13.2.2.2.2.2.1
              have e2 : G₃ * (x₂.1.2.2.1.val / G₃) = x₂.1.2.2.1.val := hf2.2.2.2.1 ▸ p23.2.2.2.2.2.1
              rw [← e1, ← e2, he])
            have hA4 : x₁.1.2.2.2 = x₂.1.2.2.2 := Subtype.ext (by
              have he : x₁.1.2.2.2.val / G₄ = x₂.1.2.2.2.val / G₄ := congrArg (fun z => z.2.2.2.1.val) hEq
              have e1 : G₄ * (x₁.1.2.2.2.val / G₄) = x₁.1.2.2.2.val := hf1.2.2.2.2 ▸ p14.2.2.2.2.2.1
              have e2 : G₄ * (x₂.1.2.2.2.val / G₄) = x₂.1.2.2.2.val := hf2.2.2.2.2 ▸ p24.2.2.2.2.2.1
              rw [← e1, ← e2, he])
            have hAeq : x₁.1 = x₂.1 := Prod.ext hA1 (Prod.ext hA2 (Prod.ext hA3 hA4))
            have hgd_row : ∀ {Gν vν : F[X]}, IsCoprime vν Gν →
                (vν * x₁.2.val) %ₘ Gν = (vν * x₂.2.val) %ₘ Gν → Gν ∣ x₁.2.val - x₂.2.val := fun {Gν vν} hcop he => by
              have h1 := dvd_modByMonic_sub (vν * x₁.2.val) Gν
              have h2 := dvd_modByMonic_sub (vν * x₂.2.val) Gν
              rw [he] at h1
              exact hcop.symm.dvd_of_dvd_mul_left (by convert dvd_sub h2 h1 using 1; ring)
            have hη1 : (qVpart (lcm4 x₁.1.1.val x₁.1.2.1.val x₁.1.2.2.1.val x₁.1.2.2.2.val) x₁.1.1.val G.val * x₁.2.val) %ₘ G₁ =
                (qVpart (lcm4 x₂.1.1.val x₂.1.2.1.val x₂.1.2.2.1.val x₂.1.2.2.2.val) x₂.1.1.val G.val * x₂.2.val) %ₘ G₁ :=
              congrArg (fun z => z.1.2.val) hEq
            have hη2 : (qVpart (lcm4 x₁.1.1.val x₁.1.2.1.val x₁.1.2.2.1.val x₁.1.2.2.2.val) x₁.1.2.1.val G.val * x₁.2.val) %ₘ G₂ =
                (qVpart (lcm4 x₂.1.1.val x₂.1.2.1.val x₂.1.2.2.1.val x₂.1.2.2.2.val) x₂.1.2.1.val G.val * x₂.2.val) %ₘ G₂ :=
              congrArg (fun z => z.2.1.2.val) hEq
            have hη3 : (qVpart (lcm4 x₁.1.1.val x₁.1.2.1.val x₁.1.2.2.1.val x₁.1.2.2.2.val) x₁.1.2.2.1.val G.val * x₁.2.val) %ₘ G₃ =
                (qVpart (lcm4 x₂.1.1.val x₂.1.2.1.val x₂.1.2.2.1.val x₂.1.2.2.2.val) x₂.1.2.2.1.val G.val * x₂.2.val) %ₘ G₃ :=
              congrArg (fun z => z.2.2.1.2.val) hEq
            have hη4 : (qVpart (lcm4 x₁.1.1.val x₁.1.2.1.val x₁.1.2.2.1.val x₁.1.2.2.2.val) x₁.1.2.2.2.val G.val * x₁.2.val) %ₘ G₄ =
                (qVpart (lcm4 x₂.1.1.val x₂.1.2.1.val x₂.1.2.2.1.val x₂.1.2.2.2.val) x₂.1.2.2.2.val G.val * x₂.2.val) %ₘ G₄ :=
              congrArg (fun z => z.2.2.2.2.val) hEq
            rw [← hAeq] at hη1 hη2 hη3 hη4
            have hG_dvd_diff : G.val ∣ x₁.2.val - x₂.2.val :=
              hG_lcm ▸ lcm4_dvd_of_dvd_all hG1m.ne_zero hG2m.ne_zero hG3m.ne_zero hG4m.ne_zero
                (hgd_row (hf1.2.1 ▸ p11.2.2.2.1) hη1) (hgd_row (hf1.2.2.1 ▸ p12.2.2.2.1) hη2)
                (hgd_row (hf1.2.2.2.1 ▸ p13.2.2.2.1) hη3) (hgd_row (hf1.2.2.2.2 ▸ p14.2.2.2.1) hη4)
            have hw_eq : x₁.2 = x₂.2 := Subtype.ext (sub_eq_zero.mp (by
              by_contra hne
              have h1 := natDegree_le_of_dvd hG_dvd_diff hne
              have h2 := Polynomial.mem_degreeLT.mp ((V F k).sub_mem x₁.2.2 x₂.2.2)
              rw [degree_eq_natDegree hne, Nat.cast_lt] at h2; rw [G.2.2] at h1; omega))
            exact Prod.ext hAeq hw_eq
        exact_mod_cast hnat
      · have hempty : Fiber G₁ G₂ G₃ G₄ = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro A hA ⟨e1, e2, e3, e4⟩
          have hGD := (Finset.mem_filter.mp hA).2
          have h := qdvd_lcm4_G_eq A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1 G.2.1 hGD
          dsimp only at h; rw [e1, e2, e3, e4] at h; exact hG_lcm h
        have hPempty : PairS = ∅ := by simp [PairS, hempty]
        rw [hPempty, Finset.card_empty, Nat.cast_zero]
        exact Nat.cast_nonneg _
    have hGood_le : ∀ (G : M F k) (θ : V F j), θ.val ≠ 0 →
        ∀ G₁ ∈ monicDivisors G.val, ∀ G₂ ∈ monicDivisors G.val,
        ∀ G₃ ∈ monicDivisors G.val, ∀ G₄ ∈ monicDivisors G.val,
        Good G₁ G₂ G₃ G₄ θ ≤ Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)) :=
      fun G θ hθne G₁ hG1 G₂ hG2 G₃ hG3 G₄ hG4 => by
        have r1 := qdvd_row_theta_ne_zero_le hHa hj hCdiv hε₁ hdiv (by omega : h1 ≤ a1) (by omega) G.2.1.ne_zero hG1 θ.2 hθne
        have r2 := qdvd_row_theta_ne_zero_le hHa hj hCdiv hε₁ hdiv (by omega : h2 ≤ a2) (by omega) G.2.1.ne_zero hG2 θ.2 hθne
        have r3 := qdvd_row_theta_ne_zero_le hHa hj hCdiv hε₁ hdiv (by omega : h3 ≤ a3) (by omega) G.2.1.ne_zero hG3 θ.2 hθne
        have r4 := qdvd_row_theta_ne_zero_le hHa hj hCdiv hε₁ hdiv (by omega : h4 ≤ a4) (by omega) G.2.1.ne_zero hG4 θ.2 hθne
        have h12 := mul_le_mul r1 r2 (Nat.cast_nonneg _) (by positivity)
        have h34 := mul_le_mul r3 r4 (Nat.cast_nonneg _) (by positivity)
        have h1234 := mul_le_mul h12 h34 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
        have hGood_assoc : Good G₁ G₂ G₃ G₄ θ ≤
            Cdiv ^ 4 * (q ^ (ε₁ * ((a + H : ℕ) : ℝ))) ^ 4 * (q ^ (a - H)) ^ 4 := by
          dsimp only [Good]
          calc _ = (_ * _) * (_ * _) := by ring
            _ ≤ _ := h1234
            _ = Cdiv ^ 4 * (q ^ (ε₁ * ((a + H : ℕ) : ℝ))) ^ 4 * (q ^ (a - H)) ^ 4 := by ring
        refine hGood_assoc.trans_eq ?_
        have hpow : (q ^ (ε₁ * ((a + H : ℕ) : ℝ))) ^ 4 = q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ _) 4, ← Real.rpow_mul hq0.le]
          congr 1; push_cast; ring
        have hnatp : (q ^ (a - H)) ^ 4 = q ^ (4 * (a - H)) := by
          rw [← pow_mul, show (a - H) * 4 = 4 * (a - H) by ring]
        rw [hpow, hnatp]
    calc _ ≤ (q ^ k / q ^ ℓ) * (q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
              ∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), Z1 A G) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun A hA => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun G hG => ?_
            have h1 := hdropQ A hA G hG
            have hnn : 0 ≤ Z1 A G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            calc _ ≤ q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j) * Z1 A G) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = _ := by ring
      _ ≤ (q ^ k / q ^ ℓ) * (q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
              (q ^ k * q ^ j * (Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ))) *
                (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            refine hsum_Z1.trans ((?_ : _ ≤ q ^ k * (q ^ j * ((Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ))) *
              (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)))))).trans_eq (by ring))
            calc _ ≤ ∑ G : M F k, ∑ _θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
                      ((monicDivisors G.val).card : ℝ) ^ 4 *
                        (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H))) := by
                    refine Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun θ hθ => ?_
                    have hθne := (Finset.mem_filter.mp hθ).2
                    refine (Finset.sum_le_sum fun G₁ h1 => Finset.sum_le_sum fun G₂ h2 =>
                      Finset.sum_le_sum fun G₃ h3 => Finset.sum_le_sum fun G₄ h4 =>
                        hGood_le G θ hθne G₁ h1 G₂ h2 G₃ h3 G₄ h4).trans_eq ?_
                    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
                      Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ ∑ _G : M F k, q ^ j * ((Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ))) *
                      (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)))) := by
                    refine Finset.sum_le_sum fun G _ => ?_
                    have hτ : ((monicDivisors G.val).card : ℝ) ^ 4 ≤ Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ)) := by
                      have hd := hdiv G.val G.2.1.ne_zero; rw [G.2.2] at hd
                      have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 4
                      rw [mul_pow, ← Real.rpow_natCast (q ^ _) 4, ← Real.rpow_mul hq0.le] at hp
                      exact hp.trans_eq (by congr 2; push_cast; ring)
                    have hθc_nat : ((Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0)).card ≤ Fintype.card F ^ j :=
                      (Finset.card_le_univ _).trans_eq (card_V F j)
                    have hθc : (((Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0)).card : ℝ) ≤ q ^ j := by
                      dsimp only [q]; exact_mod_cast hθc_nat
                    have hsum_eq : (∑ _θ ∈ (Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0),
                          ((monicDivisors G.val).card : ℝ) ^ 4 *
                            (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)))) =
                        (((Finset.univ : Finset (V F j)).filter (fun θ => θ.val ≠ 0)).card : ℝ) *
                          (((monicDivisors G.val).card : ℝ) ^ 4 *
                            (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)))) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                    have hKnn : 0 ≤ Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H)) :=
                      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hq0.le _)) (pow_nonneg hq0.le _)
                    refine hsum_eq.le.trans ?_
                    exact mul_le_mul hθc (mul_le_mul_of_nonneg_right hτ hKnn)
                      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hKnn) (pow_nonneg hq0.le _)
              _ = q ^ k * (q ^ j * ((Cdiv ^ 4 * q ^ (4 * ε₁ * (k : ℝ))) *
                    (Cdiv ^ 4 * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a - H))))) := by
                  rw [Finset.sum_const, Finset.card_univ, card_M, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
            q ^ (-4 * (H : ℤ) - (uStar : ℤ)) := by
            have heps : q ^ (4 * ε₁ * (k : ℝ)) * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ)) ≤
                q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) := by
              rw [← Real.rpow_add hq0]
              refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
              have hkl : (k : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hkℓ
              have haH : (0 : ℝ) ≤ ((a + H : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
            have hmain : (q ^ k / q ^ ℓ) * (q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
                (q ^ k * q ^ j * q ^ (4 * (a - H)))) = q ^ (4 * (a + H)) * q ^ (-4 * (H : ℤ) - (uStar : ℤ)) := by
              have huH : uStar ≤ 4 * H := by omega
              have h4H_z : ((4 * H - uStar : ℕ) : ℤ) = 4 * (H : ℤ) - (uStar : ℤ) := by omega
              have hlk_z : ((ℓ - k : ℕ) : ℤ) = (ℓ : ℤ) - (k : ℤ) := by omega
              have haH_z : ((4 * (a - H) : ℕ) : ℤ) = 4 * (a : ℤ) - 4 * (H : ℤ) := by omega
              have hz : ∀ n : ℕ, (q ^ n : ℝ) = q ^ (n : ℤ) := fun n => (zpow_natCast q n).symm
              rw [hz k, hz ℓ, hz (ℓ - k), hz (4 * H - uStar), hz (k + j), hz j, hz (4 * (a - H)), hz (4 * (a + H))]
              rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg, ← zpow_neg]
              simp only [← zpow_add₀ hq0.ne']
              congr 1; rw [h4H_z, hlk_z, haH_z]; push_cast; ring
            calc _ = Cdiv ^ 8 * (q ^ (4 * ε₁ * (k : ℝ)) * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ))) *
                      ((q ^ k / q ^ ℓ) * (q ^ (ℓ - k) * (q ^ (4 * H - uStar) / q ^ (k + j)) *
                        (q ^ k * q ^ j * q ^ (4 * (a - H))))) := by ring
              _ = Cdiv ^ 8 * (q ^ (4 * ε₁ * (k : ℝ)) * q ^ (4 * ε₁ * ((a + H : ℕ) : ℝ))) *
                    (q ^ (4 * (a + H)) * q ^ (-4 * (H : ℤ) - (uStar : ℤ))) := by rw [hmain]
              _ ≤ Cdiv ^ 8 * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
                    (q ^ (4 * (a + H)) * q ^ (-4 * (H : ℤ) - (uStar : ℤ))) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps (by positivity)) (by positivity)
              _ = _ := by ring
  calc (q ^ k / q ^ ℓ) *
          (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
            ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val), _)
      ≤ (q ^ k / q ^ ℓ) *
          (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
            (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
              (q ^ (4 * H - uStar) / q ^ (k + j) * (Z0 A G + Z1 A G))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun G hG => ?_) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (qdvd_dual_bound hHa hu1 hu2 hu3 hu4 hdD_pos hψ A (Finset.mem_filter.mp hA).2 G (Finset.mem_filter.mp hG).2)
          (Nat.cast_nonneg _)
    _ = ((q ^ k / q ^ ℓ) *
          ∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
            (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
              (q ^ (4 * H - uStar) / q ^ (k + j) * Z0 A G)) +
        ((q ^ k / q ^ ℓ) *
          ∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
            (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
              (q ^ (4 * H - uStar) / q ^ (k + j) * Z1 A G)) := by
        have hstep0 :
            (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
              (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
                (q ^ (4 * H - uStar) / q ^ (k + j) * (Z0 A G + Z1 A G))) =
            (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
              (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
                (q ^ (4 * H - uStar) / q ^ (k + j) * Z0 A G)) +
            (∑ A ∈ S_A, ∑ G ∈ (Finset.univ : Finset (M F k)).filter (fun G => G.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val),
              (((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)).card : ℝ) *
                (q ^ (4 * H - uStar) / q ^ (k + j) * Z1 A G)) := by
          symm
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun G _ => by ring
        rw [hstep0, mul_add]
    _ ≤ _ + _ := add_le_add hθ0_total hθnz_total
    _ = _ := by ring


/-! ### Section 1.5 Part B: `q_ndvd_Dprime_sum_bound` and Unconditional `StrongReflectionDiffBound F` -/

/-- Leading coefficient preservation: for monic `U` of degree `u < H` and `r ∈ V F (H - u)`,
`(U * r).coeff (H - 1) = r.coeff (H - u - 1)`. -/
theorem coeff_mul_monic_top {U r : F[X]} {H u : ℕ}
    (hUm : U.Monic) (hUd : U.natDegree = u) (huH : u < H) (hr : r ∈ V F (H - u)) :
    (U * r).coeff (H - 1) = r.coeff (H - u - 1) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hrlt : r.natDegree < H - u := by
    have := Polynomial.mem_degreeLT.mp hr
    rwa [degree_eq_natDegree hr0, Nat.cast_lt] at this
  have hsplit : U * r = r * X ^ u + (U - X ^ u) * r := by ring
  rw [hsplit, coeff_add, show H - 1 = (H - u - 1) + u by omega, coeff_mul_X_pow]
  have hzero : ((U - X ^ u) * r).coeff (H - u - 1 + u) = 0 := by
    refine coeff_eq_zero_of_degree_lt ?_
    have hUsub : (U - X ^ u).degree < (u : WithBot ℕ) := by
      have hM : U ∈ M F u := ⟨hUm, hUd⟩
      exact Polynomial.mem_degreeLT.mp ((mem_M_iff_sub_X_pow_mem_V (F := F)).mp hM)
    by_cases hU0 : U - X ^ u = 0
    · simp [hU0]
    · have hUlt : (U - X ^ u).natDegree < u := by
        rwa [degree_eq_natDegree hU0, Nat.cast_lt] at hUsub
      rw [degree_eq_natDegree (mul_ne_zero hU0 hr0), natDegree_mul hU0 hr0, Nat.cast_lt]; omega
  rw [hzero, add_zero]

/-- Elementary sorting of 4 naturals: returns a permutation `π : Equiv.Perm (Fin 4)`
with `s (π 0) ≥ s (π 1) ≥ s (π 2) ≥ s (π 3)`. -/
private theorem exists_perm4_antitone (s : Fin 4 → ℕ) :
    ∃ π : Equiv.Perm (Fin 4),
      s (π 1) ≤ s (π 0) ∧ s (π 2) ≤ s (π 1) ∧ s (π 3) ≤ s (π 2) := by
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i => OrderDual.toDual (s i))
  have hm := Tuple.monotone_sort (fun i => OrderDual.toDual (s i))
  refine ⟨σ, ?_, ?_, ?_⟩
  · exact hm (by decide : (0 : Fin 4) ≤ 1)
  · exact hm (by decide : (1 : Fin 4) ≤ 2)
  · exact hm (by decide : (2 : Fin 4) ≤ 3)

/-- `L²`–`L²`–`L^∞`–`L^∞` Hölder inequality for four complex functions on a finite set. -/
private theorem norm_sum_mul4_le_l2_l2_linf_linf {α : Type*} (S : Finset α)
    (f₀ f₁ f₂ f₃ : α → ℂ) {M₂ M₃ : ℝ} (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hb₂ : ∀ y ∈ S, ‖f₂ y‖ ≤ M₂) (hb₃ : ∀ y ∈ S, ‖f₃ y‖ ≤ M₃) :
    ‖∑ y ∈ S, f₀ y * f₁ y * f₂ y * f₃ y‖ ≤
      M₂ * M₃ * Real.sqrt (∑ y ∈ S, ‖f₀ y‖ ^ 2) * Real.sqrt (∑ y ∈ S, ‖f₁ y‖ ^ 2) := by
  have h1 : ‖∑ y ∈ S, f₀ y * f₁ y * f₂ y * f₃ y‖ ≤
      M₂ * M₃ * ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ := by
    calc ‖∑ y ∈ S, f₀ y * f₁ y * f₂ y * f₃ y‖
        ≤ ∑ y ∈ S, ‖f₀ y * f₁ y * f₂ y * f₃ y‖ := norm_sum_le _ _
      _ = ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ * (‖f₂ y‖ * ‖f₃ y‖) := by
          refine Finset.sum_congr rfl fun y _ => by simp only [norm_mul]; ring
      _ ≤ ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ * (M₂ * M₃) :=
          Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (mul_le_mul (hb₂ y hy) (hb₃ y hy) (norm_nonneg _) hM₂)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M₂ * M₃ * ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ := by rw [← Finset.sum_mul]; ring
  have hcs : ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ ≤
      Real.sqrt (∑ y ∈ S, ‖f₀ y‖ ^ 2) * Real.sqrt (∑ y ∈ S, ‖f₁ y‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun y => ‖f₀ y‖) (fun y => ‖f₁ y‖)
    have hsum_nn : 0 ≤ ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖
        = Real.sqrt ((∑ y ∈ S, ‖f₀ y‖ * ‖f₁ y‖) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt ((∑ y ∈ S, ‖f₀ y‖ ^ 2) * (∑ y ∈ S, ‖f₁ y‖ ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ y ∈ S, ‖f₀ y‖ ^ 2) * Real.sqrt (∑ y ∈ S, ‖f₁ y‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  exact h1.trans ((mul_le_mul_of_nonneg_left hcs (mul_nonneg hM₂ hM₃)).trans_eq (by ring))

/-- **Radical of a monic polynomial**, normalized to be monic and squarefree. -/
noncomputable def polyRad (f : F[X]) : F[X] :=
  ∏ p ∈ AsymmetricRough.factorSet f, p

theorem polyRad_monic (f : F[X]) : (polyRad f).Monic :=
  monic_prod_of_monic _ _ fun p hp => by
    classical
    by_cases hf : f = 0
    · simp [AsymmetricRough.factorSet, hf] at hp
    · exact ((AsymmetricRough.mem_factorSet hf).mp hp).2.1

theorem polyRad_squarefree {f : F[X]} (hf : f ≠ 0) : Squarefree (polyRad f) := by
  classical
  unfold polyRad
  have hS : ∀ p ∈ AsymmetricRough.factorSet f, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf).mp hp; ⟨h.1, h.2.1⟩
  have hrec : ∀ S : Finset F[X], (∀ p ∈ S, Irreducible p ∧ p.Monic) → Squarefree (∏ p ∈ S, p) := by
    intro S hS'
    induction S using Finset.cons_induction with
    | empty => simp
    | cons p s hp ih =>
      rw [Finset.prod_cons]
      have ⟨hpi, hpm⟩ := hS' p (Finset.mem_cons_self _ _)
      have hsr := ih (fun q hq => hS' q (Finset.mem_cons_of_mem hq))
      have hcop : IsCoprime p (∏ q ∈ s, q) := by
        refine IsCoprime.prod_right fun q hq => ?_
        have ⟨hqi, hqm⟩ := hS' q (Finset.mem_cons_of_mem hq)
        by_contra hnot
        obtain ⟨r, hri, hrp, hrq⟩ := exists_irred_dvd_of_not_coprime hnot hpm.ne_zero
        have heq1 : normalize r = p :=
          eq_of_monic_of_associated (Polynomial.monic_normalize hri.ne_zero) hpm
            ((normalize_associated r).trans (hri.associated_of_dvd hpi hrp))
        have heq2 : normalize r = q :=
          eq_of_monic_of_associated (Polynomial.monic_normalize hri.ne_zero) hqm
            ((normalize_associated r).trans (hri.associated_of_dvd hqi hrq))
        exact hp ((heq1.symm.trans heq2) ▸ hq)
      exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hpi.squarefree, hsr⟩
  exact hrec _ hS

theorem polyRad_dvd {f : F[X]} (hf : f ≠ 0) : polyRad f ∣ f := by
  classical
  unfold polyRad
  have hsub : AsymmetricRough.factorSet f ⊆ AsymmetricRough.factorSet f := fun _ h => h
  have hfm : (normalize f).Monic := Polynomial.monic_normalize hf
  have hfs : AsymmetricRough.factorSet (normalize f) = AsymmetricRough.factorSet f := by
    unfold AsymmetricRough.factorSet
    rw [(nf_and_deg_normalize hf).1]
  have heq := eq_prod_prime_pow_of_subset (fun p hp => by
    obtain ⟨h1, h2, _⟩ := (AsymmetricRough.mem_factorSet hf).mp (hfs ▸ hp); exact ⟨h2, h1⟩) hfm (hfs ▸ hsub)
  have hdvd : (∏ p ∈ AsymmetricRough.factorSet f, p) ∣ normalize f := by
    rw [← heq, hfs]
    refine Finset.prod_dvd_prod_of_dvd (fun p => p)
      (fun p => p ^ (normalizedFactors (normalize f)).count p) fun p hp => ?_
    have hcnt : 1 ≤ (normalizedFactors (normalize f)).count p := by
      rw [(nf_and_deg_normalize hf).1]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
    simpa only [pow_one] using pow_dvd_pow p hcnt
  exact hdvd.trans (normalize_associated f).dvd

theorem factorSet_polyRad {f : F[X]} (hf : f ≠ 0) :
    AsymmetricRough.factorSet (polyRad f) = AsymmetricRough.factorSet f := by
  classical
  ext p
  rw [AsymmetricRough.mem_factorSet (polyRad_monic f).ne_zero, AsymmetricRough.mem_factorSet hf]
  constructor
  · rintro ⟨hpi, hpm, hd⟩
    unfold polyRad at hd
    obtain ⟨q, hq, hpq⟩ := hpi.prime.exists_mem_finset_dvd hd
    have hq' := (AsymmetricRough.mem_factorSet hf).mp hq
    have heq : p = q := eq_of_monic_of_associated hpm hq'.2.1 (hpi.associated_of_dvd hq'.1 hpq)
    exact ⟨hpi, hpm, heq ▸ hq'.2.2⟩
  · rintro ⟨hpi, hpm, hd⟩
    have hmem : p ∈ AsymmetricRough.factorSet f := (AsymmetricRough.mem_factorSet hf).mpr ⟨hpi, hpm, hd⟩
    exact ⟨hpi, hpm, Finset.dvd_prod_of_mem _ hmem⟩

/-- Monic irreducible factorization split: for monic `A` and nonzero `M`,
`A = g * B` uniquely with `isSmooth M g` and `IsCoprime B M`. -/
private theorem exists_smooth_coprime_split {A M : F[X]} (hAm : A.Monic) (_hM : M ≠ 0) :
    ∃ g B : F[X], g.Monic ∧ B.Monic ∧ g * B = A ∧
      isSmooth M g ∧ IsCoprime B M := by
  classical
  let Sg := (AsymmetricRough.factorSet A).filter (· ∣ M)
  let Sb := (AsymmetricRough.factorSet A).filter (fun p => ¬ p ∣ M)
  let g := ∏ p ∈ Sg, p ^ (normalizedFactors A).count p
  let B := ∏ p ∈ Sb, p ^ (normalizedFactors A).count p
  have hgm : g.Monic := monic_prod_of_monic _ _ fun p hp =>
    ((AsymmetricRough.mem_factorSet hAm.ne_zero).mp (Finset.mem_filter.mp hp).1).2.1.pow _
  have hBm : B.Monic := monic_prod_of_monic _ _ fun p hp =>
    ((AsymmetricRough.mem_factorSet hAm.ne_zero).mp (Finset.mem_filter.mp hp).1).2.1.pow _
  have hmul : g * B = A := by
    have hdisj : Disjoint Sg Sb := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Sg ∪ Sb = AsymmetricRough.factorSet A := Finset.filter_union_filter_not_eq _ _
    have heq := eq_prod_prime_pow_of_subset (fun p hp => by
      obtain ⟨h1, h2, _⟩ := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hp; exact ⟨h2, h1⟩)
      hAm (subset_refl _)
    rw [show g * B = ∏ p ∈ Sg ∪ Sb, p ^ (normalizedFactors A).count p from (Finset.prod_union hdisj).symm,
      hunion, heq]
  have hsm : isSmooth M g := by
    refine ⟨hgm, fun p hp => ?_⟩
    obtain ⟨hpi, hpm, hpg⟩ := (AsymmetricRough.mem_factorSet hgm.ne_zero).mp hp
    obtain ⟨q, hq, hpq⟩ := hpi.prime.exists_mem_finset_dvd hpg
    have ⟨hqA, hqM⟩ := Finset.mem_filter.mp hq
    have hq' := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hqA
    have heq : p = q := eq_of_monic_of_associated hpm hq'.2.1 (hpi.associated_of_dvd hq'.1 (hpi.prime.dvd_of_dvd_pow hpq))
    exact heq ▸ hqM
  have hcop : IsCoprime B M := by
    by_contra hnot
    obtain ⟨p, hpi, hpB, hpM⟩ := exists_irred_dvd_of_not_coprime hnot hBm.ne_zero
    obtain ⟨q, hq, hpq⟩ := hpi.prime.exists_mem_finset_dvd hpB
    have ⟨hqA, hqnot⟩ := Finset.mem_filter.mp hq
    have hq' := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hqA
    have hpm : (normalize p).Monic := Polynomial.monic_normalize hpi.ne_zero
    have heq : normalize p = q := eq_of_monic_of_associated hpm hq'.2.1
      (((normalize_associated p).irreducible_iff.mpr hpi).associated_of_dvd hq'.1
        ((normalize_associated p).dvd_iff_dvd_left.mpr (hpi.prime.dvd_of_dvd_pow hpq)))
    exact hqnot (heq ▸ (normalize_associated p).dvd_iff_dvd_left.mpr hpM)
  exact ⟨g, B, hgm, hBm, hmul, hsm, hcop⟩

/-- **Exact `C`-radical degree inequalities**: for `g₁..g₄` monic, `G_lcm = lcm4 g₁..g₄`,
`C = (g₁ * g₂ * g₃ * g₄) / G_lcm`, `R_C = polyRad C`:
1. `(R_C).natDegree ≤ C.natDegree`
2. `2 * (R_C).natDegree ≤ s₁ + s₂ + s₃ + s₄`
3. For every `ν`, `(R_C).natDegree ≤ ∑_{μ ≠ ν} s_μ` and `C.natDegree ≤ ∑_{μ ≠ ν} s_μ`. -/
private theorem radC_degree_ineqs {g₁ g₂ g₃ g₄ : F[X]}
    (h1 : g₁.Monic) (h2 : g₂.Monic) (h3 : g₃.Monic) (h4 : g₄.Monic) :
    let G := lcm4 g₁ g₂ g₃ g₄
    let C := (g₁ * g₂ * g₃ * g₄) / G
    let R := polyRad C
    R.natDegree ≤ C.natDegree ∧
    2 * R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree + g₄.natDegree ∧
    R.natDegree ≤ g₂.natDegree + g₃.natDegree + g₄.natDegree ∧
    R.natDegree ≤ g₁.natDegree + g₃.natDegree + g₄.natDegree ∧
    R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₄.natDegree ∧
    R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree ∧
    C.natDegree ≤ g₂.natDegree + g₃.natDegree + g₄.natDegree ∧
    C.natDegree ≤ g₁.natDegree + g₃.natDegree + g₄.natDegree ∧
    C.natDegree ≤ g₁.natDegree + g₂.natDegree + g₄.natDegree ∧
    C.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree := by
  classical
  dsimp only
  set G := lcm4 g₁ g₂ g₃ g₄
  have hGm : G.Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hGdvd : G ∣ g₁ * g₂ * g₃ * g₄ := lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  set C := (g₁ * g₂ * g₃ * g₄) / G
  have hmul : G * C = g₁ * g₂ * g₃ * g₄ := EuclideanDomain.mul_div_cancel' hGm.ne_zero hGdvd
  have hCm : C.Monic := hGm.of_mul_monic_left (hmul.symm ▸ (((h1.mul h2).mul h3).mul h4))
  set R := polyRad C
  have hRC_dvd : R ∣ C := polyRad_dvd hCm.ne_zero
  have hRC_deg : R.natDegree ≤ C.natDegree := natDegree_le_of_dvd hRC_dvd hCm.ne_zero
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hC_drop : ∀ {a b c d : F[X]}, a.Monic → b.Monic → c.Monic → d.Monic →
      a ∣ G → G * C = a * b * c * d → C.natDegree ≤ b.natDegree + c.natDegree + d.natDegree := by
    intro a b c d ha hb hc hd haG heq
    obtain ⟨k, hk⟩ := haG
    have hdvd : C ∣ b * c * d := ⟨k, mul_left_cancel₀ ha.ne_zero (by
      calc a * (b * c * d) = a * b * c * d := by ring
        _ = G * C := heq.symm
        _ = a * k * C := by rw [hk]
        _ = a * (C * k) := by ring)⟩
    have hle := natDegree_le_of_dvd hdvd (mul_ne_zero (mul_ne_zero hb.ne_zero hc.ne_zero) hd.ne_zero)
    rwa [natDegree_mul (mul_ne_zero hb.ne_zero hc.ne_zero) hd.ne_zero, natDegree_mul hb.ne_zero hc.ne_zero] at hle
  have hC1 := hC_drop h1 h2 h3 h4 d1 hmul
  have hC2 := hC_drop h2 h1 h3 h4 d2 (by rw [hmul]; ring)
  have hC3 := hC_drop h3 h1 h2 h4 d3 (by rw [hmul]; ring)
  have hC4 := hC_drop h4 h1 h2 h3 d4 (by rw [hmul]; ring)
  have hR1 : R.natDegree ≤ g₂.natDegree + g₃.natDegree + g₄.natDegree := hRC_deg.trans hC1
  have hR2 : R.natDegree ≤ g₁.natDegree + g₃.natDegree + g₄.natDegree := hRC_deg.trans hC2
  have hR3 : R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₄.natDegree := hRC_deg.trans hC3
  have hR4 : R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree := hRC_deg.trans hC4
  -- `2 * deg R ≤ deg g₁ + deg g₂ + deg g₃ + deg g₄`: every `p ∈ factorSet C` appears with count ≥ 2!
  have h2R : 2 * R.natDegree ≤ g₁.natDegree + g₂.natDegree + g₃.natDegree + g₄.natDegree := by
    have hRdeg_eq : R.natDegree = ∑ p ∈ AsymmetricRough.factorSet C, p.natDegree := by
      unfold R polyRad
      have hprod_deg : ∀ S : Finset F[X], (∀ p ∈ S, p.Monic) →
          (∏ p ∈ S, p).natDegree = ∑ p ∈ S, p.natDegree := by
        intro S hS; induction S using Finset.cons_induction with
        | empty => simp
        | cons p s hp ih =>
          rw [Finset.prod_cons, Finset.sum_cons,
            (hS p (Finset.mem_cons_self _ _)).natDegree_mul
              (monic_prod_of_monic _ _ fun q hq => hS q (Finset.mem_cons_of_mem hq)),
            ih (fun q hq => hS q (Finset.mem_cons_of_mem hq))]
      exact hprod_deg _ (fun p hp => ((AsymmetricRough.mem_factorSet hCm.ne_zero).mp hp).2.1)
    have hprod_deg : g₁.natDegree + g₂.natDegree + g₃.natDegree + g₄.natDegree =
        ((normalizedFactors (g₁ * g₂ * g₃ * g₄)).map Polynomial.natDegree).sum := by
      have hm := (((h1.mul h2).mul h3).mul h4)
      have hlist : (g₁ * g₂ * g₃ * g₄).natDegree = g₁.natDegree + g₂.natDegree + g₃.natDegree + g₄.natDegree := by
        rw [((h1.mul h2).mul h3).natDegree_mul h4, (h1.mul h2).natDegree_mul h3, h1.natDegree_mul h2]
      rw [← hlist]
      have hsum_nf : ∀ f : F[X], f.Monic → f.natDegree = ((normalizedFactors f).map Polynomial.natDegree).sum := fun f hfm => by
        have hms : ∀ s : Multiset F[X], (∀ p ∈ s, p.Monic) →
            s.prod.Monic ∧ s.prod.natDegree = (s.map Polynomial.natDegree).sum := fun s hs => by
          induction s using Multiset.induction_on with
          | empty => simp [monic_one]
          | cons a t ih =>
            have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
            have ha := hs a (Multiset.mem_cons_self _ _)
            rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
            exact ⟨ha.mul ht.1, by rw [ha.natDegree_mul ht.1, ht.2]⟩
        have hsn := hms (normalizedFactors f) fun p hp =>
          ((AsymmetricRough.mem_factorSet hfm.ne_zero).mp (Multiset.mem_toFinset.mpr hp)).2.1
        have h : (normalizedFactors f).prod = f :=
          eq_of_monic_of_associated hsn.1 hfm (prod_normalizedFactors hfm.ne_zero)
        exact (congrArg Polynomial.natDegree h).symm.trans hsn.2
      exact hsum_nf _ hm
    have hcnt2 : ∀ p ∈ AsymmetricRough.factorSet C, 2 ≤ (normalizedFactors (g₁ * g₂ * g₃ * g₄)).count p := by
      intro p hp
      obtain ⟨hpi, hpm, hpC⟩ := (AsymmetricRough.mem_factorSet hCm.ne_zero).mp hp
      have hcp : 1 ≤ (normalizedFactors C).count p := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
      have hmul_c := congrArg (fun m => (normalizedFactors m).count p) hmul
      rw [normalizedFactors_mul hGm.ne_zero hCm.ne_zero, Multiset.count_add] at hmul_c
      have hcntG : 1 ≤ (normalizedFactors G).count p := by
        -- `p ∣ C → p ∣ g₁*g₂*g₃*g₄ → p ∣ g_ν → p ∣ G`!
        have hpprod : p ∣ g₁ * g₂ * g₃ * g₄ := hpC.trans (⟨G, by linear_combination -hmul⟩ : C ∣ g₁ * g₂ * g₃ * g₄)
        have hpdG : p ∣ G := by
          rcases hpi.prime.dvd_mul.mp hpprod with h123 | h4d
          · rcases hpi.prime.dvd_mul.mp h123 with h12 | h3d
            · rcases hpi.prime.dvd_mul.mp h12 with h1d | h2d
              · exact h1d.trans d1
              · exact h2d.trans d2
            · exact h3d.trans d3
          · exact h4d.trans d4
        have hle := Multiset.le_iff_count.mp
          ((dvd_iff_normalizedFactors_le_normalizedFactors hpm.ne_zero hGm.ne_zero).mp hpdG) p
        rw [normalizedFactors_irreducible hpi, hpm.normalize_eq_self, Multiset.count_singleton_self] at hle
        exact hle
      omega
    rw [hRdeg_eq, hprod_deg, show 2 * ∑ p ∈ AsymmetricRough.factorSet C, p.natDegree =
      ∑ p ∈ AsymmetricRough.factorSet C, 2 * p.natDegree from (Finset.mul_sum _ _ _)]
    have hsum_ge : ∀ (s : Multiset F[X]) (S : Finset F[X]),
        (∀ p ∈ S, 2 ≤ s.count p) → (∑ p ∈ S, 2 * p.natDegree) ≤ (s.map Polynomial.natDegree).sum := by
      intro s S hS
      have hcf : ∀ (q : F[X]) (T : Finset F[X]),
          (∑ p ∈ T, Multiset.replicate 2 p).count q = if q ∈ T then 2 else 0 := by
        intro q T
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.sum_cons, Multiset.count_add, Multiset.count_replicate, ih]
          by_cases hqa : q = a
          · subst hqa; simp [ha]
          · simp [hqa, Ne.symm hqa]
      have hdisj : (∑ p ∈ S, Multiset.replicate 2 p) ≤ s := by
        rw [Multiset.le_iff_count]; intro q; rw [hcf q S]
        split_ifs with hq
        · exact hS q hq
        · exact Nat.zero_le _
      obtain ⟨rem, hrem⟩ := Multiset.le_iff_exists_add.mp (Multiset.map_le_map hdisj)
      have hlhs : ∀ T : Finset F[X],
          ((∑ p ∈ T, Multiset.replicate 2 p).map Polynomial.natDegree).sum =
            ∑ p ∈ T, 2 * p.natDegree := fun T => by
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_cons,
            Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
      rw [hrem, Multiset.sum_add, hlhs S]; exact Nat.le_add_right _ _
    exact hsum_ge _ _ hcnt2
  exact ⟨hRC_deg, h2R, hR1, hR2, hR3, hR4, hC1, hC2, hC3, hC4⟩


/-! ### Completed `lcm4_eq_of_dvd`, `sqfree_div_split_four`, and `q_ndvd_profile_bound` helpers -/

private theorem lcm4_eq_of_dvd {F : Type*} [Field F] {a b c d a' b' c' d' : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0) (hd' : d' ≠ 0)
    (h1 : a ∣ lcm4 a' b' c' d') (h2 : b ∣ lcm4 a' b' c' d')
    (h3 : c ∣ lcm4 a' b' c' d') (h4 : d ∣ lcm4 a' b' c' d')
    (h1' : a' ∣ lcm4 a b c d) (h2' : b' ∣ lcm4 a b c d)
    (h3' : c' ∣ lcm4 a b c d) (h4' : d' ∣ lcm4 a b c d) :
    lcm4 a b c d = lcm4 a' b' c' d' :=
  eq_of_monic_of_associated (lcm4_monic ha hb hc hd) (lcm4_monic ha' hb' hc' hd')
    (associated_of_dvd_dvd
      (lcm4_dvd_of_dvd_all ha hb hc hd h1 h2 h3 h4)
      (lcm4_dvd_of_dvd_all ha' hb' hc' hd' h1' h2' h3' h4'))

private theorem lcm4_swap23 {F : Type*} [Field F] {a b c d : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    lcm4 a c b d = lcm4 a b c d := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all ha hb hc hd
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all ha hc hb hd
  exact lcm4_eq_of_dvd ha hc hb hd ha hb hc hd d1 d3 d2 d4 e1 e3 e2 e4

private theorem lcm4_swap24 {F : Type*} [Field F] {a b c d : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    lcm4 a d c b = lcm4 a b c d := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all ha hb hc hd
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all ha hd hc hb
  exact lcm4_eq_of_dvd ha hd hc hb ha hb hc hd d1 d4 d3 d2 e1 e4 e3 e2

private theorem lcm4_rot12 {F : Type*} [Field F] {a b c d : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    lcm4 b c a d = lcm4 a b c d := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all ha hb hc hd
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hb hc ha hd
  exact lcm4_eq_of_dvd hb hc ha hd ha hb hc hd d2 d3 d1 d4 e3 e1 e2 e4

private theorem lcm4_rot34 {F : Type*} [Field F] {a b c d : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    lcm4 c d a b = lcm4 a b c d := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all ha hb hc hd
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hc hd ha hb
  exact lcm4_eq_of_dvd hc hd ha hb ha hb hc hd d3 d4 d1 d2 e3 e4 e1 e2

private theorem isCoprime_of_dvd_coprime {F : Type*} [Field F] {a b c : F[X]}
    (h : IsCoprime a c) (hb : b ∣ a) : IsCoprime b c := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨k, hk⟩ := hb
  exact ⟨s * k, t, by rw [hk] at hst; linear_combination hst⟩

private theorem lcm4_count_le_max {F : Type*} [Field F] {a b c d q : F[X]}
    (ha : a.Monic) (hb : b.Monic) (hc : c.Monic) (hd : d.Monic) :
    (normalizedFactors (lcm4 a b c d)).count q ≤
      max (max ((normalizedFactors a).count q) ((normalizedFactors b).count q))
        (max ((normalizedFactors c).count q) ((normalizedFactors d).count q)) := by
  classical
  let maxf (i : F[X]) := max (max ((normalizedFactors a).count i) ((normalizedFactors b).count i))
    (max ((normalizedFactors c).count i) ((normalizedFactors d).count i))
  have hmP := (((ha.mul hb).mul hc).mul hd)
  have hDm := lcm4_monic ha.ne_zero hb.ne_zero hc.ne_zero hd.ne_zero
  have hsubD : ∀ {x : F[X]}, x.Monic → x ∣ a * b * c * d →
      (∀ i, (normalizedFactors x).count i ≤ maxf i) →
      x ∣ ∏ i ∈ AsymmetricRough.factorSet (a * b * c * d), i ^ maxf i := fun {x} hxm hxP hle => by
    have hsub : AsymmetricRough.factorSet x ⊆ AsymmetricRough.factorSet (a * b * c * d) := fun i hi => by
      obtain ⟨i1, i2, i3⟩ := (AsymmetricRough.mem_factorSet hxm.ne_zero).mp hi
      exact (AsymmetricRough.mem_factorSet hmP.ne_zero).mpr ⟨i1, i2, i3.trans hxP⟩
    have hxeq := eq_prod_prime_pow_of_subset (fun i hi => by
      obtain ⟨i1, i2, _⟩ := (AsymmetricRough.mem_factorSet hmP.ne_zero).mp hi; exact ⟨i2, i1⟩) hxm hsub
    rw [← hxeq]
    exact Finset.prod_dvd_prod_of_dvd (f := fun i => i ^ (normalizedFactors x).count i)
      (g := fun i => i ^ maxf i) fun i _ => pow_dvd_pow i (hle i)
  have hDd : lcm4 a b c d ∣ ∏ i ∈ AsymmetricRough.factorSet (a * b * c * d), i ^ maxf i :=
    lcm4_dvd_of_dvd_all ha.ne_zero hb.ne_zero hc.ne_zero hd.ne_zero
      (hsubD ha ⟨b * c * d, by ring⟩ fun i => (le_max_left _ _).trans (le_max_left _ _))
      (hsubD hb ⟨a * c * d, by ring⟩ fun i => (le_max_right _ _).trans (le_max_left _ _))
      (hsubD hc ⟨a * b * d, by ring⟩ fun i => (le_max_left _ _).trans (le_max_right _ _))
      (hsubD hd ⟨a * b * c, by ring⟩ fun i => (le_max_right _ _).trans (le_max_right _ _))
  have hcntD := Multiset.le_iff_count.mp
    ((dvd_iff_normalizedFactors_le_normalizedFactors hDm.ne_zero
      (monic_prod_of_monic _ _ fun i hi => ((AsymmetricRough.mem_factorSet hmP.ne_zero).mp hi).2.1.pow _).ne_zero).mp hDd) q
  have hfp : ∀ S : Finset F[X], (∀ i ∈ S, Irreducible i ∧ i.Monic) →
      (normalizedFactors (∏ i ∈ S, i ^ maxf i)).count q = if q ∈ S then maxf q else 0 := by
    intro S hS; induction S using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      have hms : (∏ i ∈ s, i ^ maxf i).Monic :=
        monic_prod_of_monic _ _ fun i hi => (hS i (Finset.mem_cons_of_mem hi)).2.pow _
      rw [Finset.prod_cons, normalizedFactors_mul (pow_ne_zero _ (hS x (Finset.mem_cons_self _ _)).2.ne_zero) hms.ne_zero,
        Multiset.count_add, ih (fun i hi => hS i (Finset.mem_cons_of_mem hi)),
        normalizedFactors_pow, normalizedFactors_irreducible (hS x (Finset.mem_cons_self _ _)).1,
        (hS x (Finset.mem_cons_self _ _)).2.normalize_eq_self, Multiset.count_nsmul, Multiset.count_singleton]
      by_cases hqx : q = x
      · subst hqx; simp [hx]
      · simp [hqx]
  rw [hfp _ (fun i hi => let h := (AsymmetricRough.mem_factorSet hmP.ne_zero).mp hi; ⟨h.1, h.2.1⟩)] at hcntD
  split_ifs at hcntD <;> omega

private theorem isCoprime_U_quot_lcm4 {F : Type*} [Field F]
    {D Uν Aν b c d : F[X]} (hDm : D.Monic) (hUm' : Uν.Monic) (hAm' : Aν.Monic)
    (hbm : b.Monic) (hcm : c.Monic) (hdm : d.Monic)
    (hAD : Aν ∣ D) (hcb : IsCoprime Uν b) (hcc : IsCoprime Uν c) (hcd : IsCoprime Uν d)
    (hDeq : D = lcm4 Aν b c d) : IsCoprime Uν (D / Aν) := by
  classical
  by_contra hnot
  obtain ⟨p, hpi, hpU, hpQ⟩ := exists_irred_dvd_of_not_coprime hnot hUm'.ne_zero
  set q := normalize p
  have hqpi : Irreducible q := (normalize_associated p).irreducible_iff.mpr hpi
  have hqm : q.Monic := Polynomial.monic_normalize hpi.ne_zero
  have hqU : q ∣ Uν := (normalize_associated p).dvd_iff_dvd_left.mpr hpU
  have hqQ : q ∣ D / Aν := (normalize_associated p).dvd_iff_dvd_left.mpr hpQ
  have hq_not_bcd : ¬ q ∣ b ∧ ¬ q ∣ c ∧ ¬ q ∣ d := by
    refine ⟨fun h => hqpi.not_isUnit (isUnit_of_dvd_one ?_),
      fun h => hqpi.not_isUnit (isUnit_of_dvd_one ?_),
      fun h => hqpi.not_isUnit (isUnit_of_dvd_one ?_)⟩
    · obtain ⟨s, t, hst⟩ := hcb; rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hqU s) (dvd_mul_of_dvd_right h t)
    · obtain ⟨s, t, hst⟩ := hcc; rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hqU s) (dvd_mul_of_dvd_right h t)
    · obtain ⟨s, t, hst⟩ := hcd; rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hqU s) (dvd_mul_of_dvd_right h t)
  have hcnt_zero : ∀ {x : F[X]}, ¬ q ∣ x → (normalizedFactors x).count q = 0 := fun {x} hnd => by
    by_contra hne
    exact hnd (dvd_of_mem_normalizedFactors (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
  have hle_max : (normalizedFactors D).count q ≤ (normalizedFactors Aν).count q := by
    have hcntD := hDeq ▸ lcm4_count_le_max hAm' hbm hcm hdm (q := q)
    rw [hcnt_zero hq_not_bcd.1, hcnt_zero hq_not_bcd.2.1, hcnt_zero hq_not_bcd.2.2] at hcntD
    omega
  have hmul := EuclideanDomain.mul_div_cancel' hAm'.ne_zero hAD
  have hQm : (D / Aν).Monic := hAm'.of_mul_monic_left (hmul.symm ▸ hDm)
  have hcnt_mul := congrArg (fun m => (normalizedFactors m).count q) hmul
  rw [normalizedFactors_mul hAm'.ne_zero hQm.ne_zero, Multiset.count_add] at hcnt_mul
  have hqQ_pos : 1 ≤ (normalizedFactors (D / Aν)).count q := by
    have h := Multiset.le_iff_count.mp ((dvd_iff_normalizedFactors_le_normalizedFactors hqm.ne_zero hQm.ne_zero).mp hqQ) q
    rwa [normalizedFactors_irreducible hqpi, hqm.normalize_eq_self, Multiset.count_singleton_self] at h
  omega

private theorem lcm4_pair_dvd_C {F : Type*} [Field F]
    {D C p a b c d : F[X]} (hDm : D.Monic) (hCm : C.Monic)
    (hpi : Irreducible p) (ha : a.Monic) (hb : b.Monic) (hc : c.Monic) (hd : d.Monic)
    (hDeq : lcm4 a b c d = D) (hDCeq : D * C = a * b * c * d)
    (hpa : p ∣ a) (hpb : p ∣ b) : p ∣ C := by
  classical
  set q := normalize p
  have hqpi : Irreducible q := (normalize_associated p).irreducible_iff.mpr hpi
  have hqm : q.Monic := Polynomial.monic_normalize hpi.ne_zero
  have hqa : q ∣ a := (normalize_associated p).dvd_iff_dvd_left.mpr hpa
  have hqb : q ∣ b := (normalize_associated p).dvd_iff_dvd_left.mpr hpb
  have hv_pos : ∀ {x : F[X]}, x.Monic → q ∣ x → 1 ≤ (normalizedFactors x).count q := fun {x} hxm hqx => by
    have h := Multiset.le_iff_count.mp ((dvd_iff_normalizedFactors_le_normalizedFactors hqm.ne_zero hxm.ne_zero).mp hqx) q
    rwa [normalizedFactors_irreducible hqpi, hqm.normalize_eq_self, Multiset.count_singleton_self] at h
  have hva := hv_pos ha hqa
  have hvb := hv_pos hb hqb
  have hD_le_M : (normalizedFactors D).count q ≤
      max (max ((normalizedFactors a).count q) ((normalizedFactors b).count q))
        (max ((normalizedFactors c).count q) ((normalizedFactors d).count q)) :=
    hDeq ▸ lcm4_count_le_max ha hb hc hd
  have hcnt_mul := congrArg (fun m => (normalizedFactors m).count q) hDCeq
  rw [normalizedFactors_mul hDm.ne_zero hCm.ne_zero,
    normalizedFactors_mul ((ha.mul hb).mul hc).ne_zero hd.ne_zero,
    normalizedFactors_mul (ha.mul hb).ne_zero hc.ne_zero,
    normalizedFactors_mul ha.ne_zero hb.ne_zero] at hcnt_mul
  simp only [Multiset.count_add] at hcnt_mul
  have hqC : 1 ≤ (normalizedFactors C).count q := by omega
  have hqdC : q ∣ C := by
    have h1' : Multiset.replicate 1 q ≤ normalizedFactors C := by
      rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
      split_ifs with hx
      · subst hx; exact hqC
      · exact Nat.zero_le _
    simpa using (dvd_iff_normalizedFactors_le_normalizedFactors hqm.ne_zero hCm.ne_zero).mpr
      (by rwa [normalizedFactors_irreducible hqpi, hqm.normalize_eq_self])
  exact (normalize_associated p).symm.dvd.trans hqdC

private theorem sqfree_div_split_U {F : Type*} [Field F]
    {A₁ A₂ A₃ A₄ E : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hEm : E.Monic) (hEsq : Squarefree E)
    (hED : E ∣ lcm4 A₁ A₂ A₃ A₄) :
    let D := lcm4 A₁ A₂ A₃ A₄
    let C := (A₁ * A₂ * A₃ * A₄) / D
    ∃ (F₀ U₁ U₂ U₃ U₄ A'₁ A'₂ A'₃ A'₄ : F[X]),
      F₀.Monic ∧ U₁.Monic ∧ U₂.Monic ∧ U₃.Monic ∧ U₄.Monic ∧
      A'₁.Monic ∧ A'₂.Monic ∧ A'₃.Monic ∧ A'₄.Monic ∧
      F₀ ∣ polyRad C ∧ Squarefree F₀ ∧
      Squarefree U₁ ∧ Squarefree U₂ ∧ Squarefree U₃ ∧ Squarefree U₄ ∧
      E = F₀ * U₁ * U₂ * U₃ * U₄ ∧
      A₁ = U₁ * A'₁ ∧ A₂ = U₂ * A'₂ ∧ A₃ = U₃ * A'₃ ∧ A₄ = U₄ * A'₄ ∧
      D = U₁ * U₂ * U₃ * U₄ * lcm4 A'₁ A'₂ A'₃ A'₄ ∧
      (A'₁ * A'₂ * A'₃ * A'₄) / lcm4 A'₁ A'₂ A'₃ A'₄ = C ∧
      IsCoprime (U₁ * U₂ * U₃ * U₄) C ∧
      IsCoprime U₁ A₂ ∧ IsCoprime U₁ A₃ ∧ IsCoprime U₁ A₄ ∧
      IsCoprime U₂ A₁ ∧ IsCoprime U₂ A₃ ∧ IsCoprime U₂ A₄ ∧
      IsCoprime U₃ A₁ ∧ IsCoprime U₃ A₂ ∧ IsCoprime U₃ A₄ ∧
      IsCoprime U₄ A₁ ∧ IsCoprime U₄ A₂ ∧ IsCoprime U₄ A₃ := by
  classical
  dsimp only
  set D := lcm4 A₁ A₂ A₃ A₄
  have hDm : D.Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hDC : D ∣ A₁ * A₂ * A₃ * A₄ := lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  set C := (A₁ * A₂ * A₃ * A₄) / D
  have hmulDC : D * C = A₁ * A₂ * A₃ * A₄ := EuclideanDomain.mul_div_cancel' hDm.ne_zero hDC
  have hCm : C.Monic := hDm.of_mul_monic_left (hmulDC.symm ▸ (((h1.mul h2).mul h3).mul h4))
  let F₀ : F[X] := normalize (EuclideanDomain.gcd E (polyRad C))
  have hF₀raw : EuclideanDomain.gcd E (polyRad C) ≠ 0 :=
    fun hz => hEm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hF₀m : F₀.Monic := Polynomial.monic_normalize hF₀raw
  have hF₀E : F₀ ∣ E := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hF₀R : F₀ ∣ polyRad C := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hF₀sq : Squarefree F₀ := hEsq.squarefree_of_dvd hF₀E
  let E' : F[X] := E / F₀
  have hmulE : F₀ * E' = E := EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF₀E
  have hE'm : E'.Monic := hF₀m.of_mul_monic_left (hmulE.symm ▸ hEm)
  have hE'sq : Squarefree E' := hEsq.squarefree_of_dvd ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
  have hE'C : IsCoprime E' C := by
    by_contra hnot
    obtain ⟨p, hpi, hpE', hpC⟩ := exists_irred_dvd_of_not_coprime hnot hE'm.ne_zero
    have hpR : p ∣ polyRad C := by
          have hpi_n : Irreducible (normalize p) := (normalize_associated p).irreducible_iff.mpr hpi
          have hmem : normalize p ∈ AsymmetricRough.factorSet C :=
            (AsymmetricRough.mem_factorSet hCm.ne_zero).mpr
              ⟨hpi_n, Polynomial.monic_normalize hpi.ne_zero,
                (normalize_associated p).dvd_iff_dvd_left.mpr hpC⟩
          exact (normalize_associated p).symm.dvd.trans (Finset.dvd_prod_of_mem _ hmem)
    have hE'E : E' ∣ E := ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
    have hpF₀ : p ∣ F₀ :=
      (EuclideanDomain.dvd_gcd (hpE'.trans hE'E) hpR).trans (normalize_associated _).symm.dvd
    have hpsq : p * p ∣ E := hmulE ▸ mul_dvd_mul hpF₀ hpE'
    exact hpi.not_isUnit (hEsq p hpsq)
  let U₁ := normalize (EuclideanDomain.gcd E' A₁)
  let U₂ := normalize (EuclideanDomain.gcd E' A₂)
  let U₃ := normalize (EuclideanDomain.gcd E' A₃)
  let U₄ := normalize (EuclideanDomain.gcd E' A₄)
  have hUprop : ∀ {A : F[X]}, A.Monic →
      let U := normalize (EuclideanDomain.gcd E' A)
      U.Monic ∧ U ∣ E' ∧ U ∣ A ∧ IsCoprime U C ∧ Squarefree U := fun {A} _ => by
    have hraw : EuclideanDomain.gcd E' A ≠ 0 :=
      fun hz => hE'm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hUm : (normalize (EuclideanDomain.gcd E' A)).Monic := Polynomial.monic_normalize hraw
    have hUE : normalize (EuclideanDomain.gcd E' A) ∣ E' :=
      (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
    have hUA : normalize (EuclideanDomain.gcd E' A) ∣ A :=
      (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
    exact ⟨hUm, hUE, hUA, isCoprime_of_dvd_coprime hE'C hUE, hE'sq.squarefree_of_dvd hUE⟩
  obtain ⟨hU1m, hU1E, hU1A, hU1C, hU1sq⟩ := hUprop h1
  obtain ⟨hU2m, hU2E, hU2A, hU2C, hU2sq⟩ := hUprop h2
  obtain ⟨hU3m, hU3E, hU3A, hU3C, hU3sq⟩ := hUprop h3
  obtain ⟨hU4m, hU4E, hU4A, hU4C, hU4sq⟩ := hUprop h4
  have hpair_C : ∀ {p a b c d : F[X]}, Irreducible p → a.Monic → b.Monic → c.Monic → d.Monic →
      lcm4 a b c d = D → D * C = a * b * c * d → p ∣ a → p ∣ b → p ∣ C :=
    fun hpi ha hb hc hd hDeq hDCeq hpa hpb => lcm4_pair_dvd_C hDm hCm hpi ha hb hc hd hDeq hDCeq hpa hpb
  have hcop_UA : ∀ {U A : F[X]}, U.Monic → A.Monic → U ∣ E' →
      (∀ p, Irreducible p → p ∣ U → p ∣ A → p ∣ C) → IsCoprime U A := fun {U A} hUm _ hUE htoC => by
    by_contra hnot
    obtain ⟨p, hpi, hpU, hpA⟩ := exists_irred_dvd_of_not_coprime hnot hUm.ne_zero
    obtain ⟨s, t, hst⟩ := hE'C
    exact hpi.not_isUnit (isUnit_of_dvd_one (by
      rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right (hpU.trans hUE) s) (dvd_mul_of_dvd_right (htoC p hpi hpU hpA) t)))
  have h12 : IsCoprime U₁ A₂ := hcop_UA hU1m h2 hU1E fun p hpi hp1 hp2 => hpair_C hpi h1 h2 h3 h4 rfl hmulDC (hp1.trans hU1A) hp2
  have h13 : IsCoprime U₁ A₃ := hcop_UA hU1m h3 hU1E fun p hpi hp1 hp3 => hpair_C hpi h1 h3 h2 h4 (lcm4_swap23 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) (hp1.trans hU1A) hp3
  have h14 : IsCoprime U₁ A₄ := hcop_UA hU1m h4 hU1E fun p hpi hp1 hp4 => hpair_C hpi h1 h4 h3 h2 (lcm4_swap24 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) (hp1.trans hU1A) hp4
  have h21 : IsCoprime U₂ A₁ := hcop_UA hU2m h1 hU2E fun p hpi hp2 hp1 => hpair_C hpi h1 h2 h3 h4 rfl hmulDC hp1 (hp2.trans hU2A)
  have h23 : IsCoprime U₂ A₃ := hcop_UA hU2m h3 hU2E fun p hpi hp2 hp3 => hpair_C hpi h2 h3 h1 h4 (lcm4_rot12 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) (hp2.trans hU2A) hp3
  have h24 : IsCoprime U₂ A₄ := hcop_UA hU2m h4 hU2E fun p hpi hp2 hp4 => hpair_C hpi h2 h4 h1 h3 (by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all h2.ne_zero h4.ne_zero h1.ne_zero h3.ne_zero
    exact lcm4_eq_of_dvd h2.ne_zero h4.ne_zero h1.ne_zero h3.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero d2 d4 d1 d3 e3 e1 e4 e2) (by rw [hmulDC]; ring) (hp2.trans hU2A) hp4
  have h31 : IsCoprime U₃ A₁ := hcop_UA hU3m h1 hU3E fun p hpi hp3 hp1 => hpair_C hpi h1 h3 h2 h4 (lcm4_swap23 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) hp1 (hp3.trans hU3A)
  have h32 : IsCoprime U₃ A₂ := hcop_UA hU3m h2 hU3E fun p hpi hp3 hp2 => hpair_C hpi h2 h3 h1 h4 (lcm4_rot12 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) hp2 (hp3.trans hU3A)
  have h34 : IsCoprime U₃ A₄ := hcop_UA hU3m h4 hU3E fun p hpi hp3 hp4 => hpair_C hpi h3 h4 h1 h2 (lcm4_rot34 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) (hp3.trans hU3A) hp4
  have h41 : IsCoprime U₄ A₁ := hcop_UA hU4m h1 hU4E fun p hpi hp4 hp1 => hpair_C hpi h1 h4 h3 h2 (lcm4_swap24 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) hp1 (hp4.trans hU4A)
  have h42 : IsCoprime U₄ A₂ := hcop_UA hU4m h2 hU4E fun p hpi hp4 hp2 => hpair_C hpi h2 h4 h1 h3 (by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all h2.ne_zero h4.ne_zero h1.ne_zero h3.ne_zero
    exact lcm4_eq_of_dvd h2.ne_zero h4.ne_zero h1.ne_zero h3.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero d2 d4 d1 d3 e3 e1 e4 e2) (by rw [hmulDC]; ring) hp2 (hp4.trans hU4A)
  have h43 : IsCoprime U₄ A₃ := hcop_UA hU4m h3 hU4E fun p hpi hp4 hp3 => hpair_C hpi h3 h4 h1 h2 (lcm4_rot34 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero) (by rw [hmulDC]; ring) hp3 (hp4.trans hU4A)
  -- `U₁, U₂, U₃, U₄` are pairwise coprime and `U₁ * U₂ * U₃ * U₄ = E'`.
  have hu12 : IsCoprime U₁ U₂ := (isCoprime_of_dvd_coprime h12.symm hU2A).symm
  have hu13 : IsCoprime U₁ U₃ := (isCoprime_of_dvd_coprime h13.symm hU3A).symm
  have hu14 : IsCoprime U₁ U₄ := (isCoprime_of_dvd_coprime h14.symm hU4A).symm
  have hu23 : IsCoprime U₂ U₃ := (isCoprime_of_dvd_coprime h23.symm hU3A).symm
  have hu24 : IsCoprime U₂ U₄ := (isCoprime_of_dvd_coprime h24.symm hU4A).symm
  have hu34 : IsCoprime U₃ U₄ := (isCoprime_of_dvd_coprime h34.symm hU4A).symm
  set U := U₁ * U₂ * U₃ * U₄
  have hUm : U.Monic := ((hU1m.mul hU2m).mul hU3m).mul hU4m
  have hUE' : U ∣ E' := by
    have h12E : U₁ * U₂ ∣ E' := hu12.mul_dvd hU1E hU2E
    have h123E : U₁ * U₂ * U₃ ∣ E' := (hu13.mul_left hu23).mul_dvd h12E hU3E
    exact ((hu14.mul_left hu24).mul_left hu34).mul_dvd h123E hU4E
  have hE'U : E' ∣ U := by
    have hE'E : E' ∣ E := ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
    have hE'prod : E' ∣ A₁ * A₂ * A₃ * A₄ := hE'E.trans (hED.trans hDC)
    have hsub : AsymmetricRough.factorSet E' ⊆ AsymmetricRough.factorSet U := fun p hp => by
      obtain ⟨hpi, hpm, hpE'⟩ := (AsymmetricRough.mem_factorSet hE'm.ne_zero).mp hp
      have hpP := hpE'.trans hE'prod
      have hpU : p ∣ U := by
        rcases hpi.prime.dvd_mul.mp hpP with h123 | h4d
        · rcases hpi.prime.dvd_mul.mp h123 with h12d | h3d
          · rcases hpi.prime.dvd_mul.mp h12d with h1d | h2d
            · exact (EuclideanDomain.dvd_gcd hpE' h1d).trans ((normalize_associated _).symm.dvd.trans (⟨U₂ * U₃ * U₄, by ring⟩ : U₁ ∣ U))
            · exact (EuclideanDomain.dvd_gcd hpE' h2d).trans ((normalize_associated _).symm.dvd.trans (⟨U₁ * U₃ * U₄, by ring⟩ : U₂ ∣ U))
          · exact (EuclideanDomain.dvd_gcd hpE' h3d).trans ((normalize_associated _).symm.dvd.trans (⟨U₁ * U₂ * U₄, by ring⟩ : U₃ ∣ U))
        · exact (EuclideanDomain.dvd_gcd hpE' h4d).trans ((normalize_associated _).symm.dvd.trans (⟨U₁ * U₂ * U₃, by ring⟩ : U₄ ∣ U))
      exact (AsymmetricRough.mem_factorSet hUm.ne_zero).mpr ⟨hpi, hpm, hpU⟩
    rw [← prod_factorSet_eq hE'm hE'sq]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (polyRad_dvd hUm.ne_zero)
  have hU_eq_E' : E' = U := eq_of_monic_of_associated hE'm hUm (associated_of_dvd_dvd hE'U hUE')
  have hE_eq : E = F₀ * U₁ * U₂ * U₃ * U₄ := by rw [← hmulE, hU_eq_E']; dsimp only [U]; ring
  -- Define `A'_ν = A_ν / U_ν`.
  let A'₁ := A₁ / U₁; let A'₂ := A₂ / U₂; let A'₃ := A₃ / U₃; let A'₄ := A₄ / U₄
  have hA1 : A₁ = U₁ * A'₁ := (EuclideanDomain.mul_div_cancel' hU1m.ne_zero hU1A).symm
  have hA2 : A₂ = U₂ * A'₂ := (EuclideanDomain.mul_div_cancel' hU2m.ne_zero hU2A).symm
  have hA3 : A₃ = U₃ * A'₃ := (EuclideanDomain.mul_div_cancel' hU3m.ne_zero hU3A).symm
  have hA4 : A₄ = U₄ * A'₄ := (EuclideanDomain.mul_div_cancel' hU4m.ne_zero hU4A).symm
  have hA'1m : A'₁.Monic := hU1m.of_mul_monic_left (hA1 ▸ h1)
  have hA'2m : A'₂.Monic := hU2m.of_mul_monic_left (hA2 ▸ h2)
  have hA'3m : A'₃.Monic := hU3m.of_mul_monic_left (hA3 ▸ h3)
  have hA'4m : A'₄.Monic := hU4m.of_mul_monic_left (hA4 ▸ h4)
  -- Show `D = U * lcm4 A'₁..A'₄`.
  set D' := lcm4 A'₁ A'₂ A'₃ A'₄
  have hD'm : D'.Monic := lcm4_monic hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero hA'4m.ne_zero
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  obtain ⟨d1D', d2D', d3D', d4D'⟩ := dvd_lcm4_all hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero hA'4m.ne_zero
  have hD_dvd : D ∣ U * D' := lcm4_dvd_of_dvd_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    (by rw [hA1]; exact mul_dvd_mul ⟨U₂ * U₃ * U₄, by dsimp only [U]; ring⟩ d1D')
    (by rw [hA2]; exact mul_dvd_mul ⟨U₁ * U₃ * U₄, by dsimp only [U]; ring⟩ d2D')
    (by rw [hA3]; exact mul_dvd_mul ⟨U₁ * U₂ * U₄, by dsimp only [U]; ring⟩ d3D')
    (by rw [hA4]; exact mul_dvd_mul ⟨U₁ * U₂ * U₃, by dsimp only [U]; ring⟩ d4D')
  have hE'E_all : E' ∣ E := ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
  have hUD_dvd : U ∣ D := by rw [← hU_eq_E']; exact hE'E_all.trans hED
  have hD'_dvd : D' ∣ D / U := by
    have hmulUD := EuclideanDomain.mul_div_cancel' hUm.ne_zero hUD_dvd
    have hrow : ∀ {Ua Ub Uc U1 A1 A1' : F[X]}, Ua.Monic → Ub.Monic → Uc.Monic → U1.Monic →
        A1 = U1 * A1' → U = Ua * Ub * Uc * U1 →
        Ua ∣ D → Ub ∣ D → Uc ∣ D → A1 ∣ D →
        IsCoprime Ua Ub → IsCoprime Ua Uc → IsCoprime Ub Uc →
        IsCoprime Ua A1 → IsCoprime Ub A1 → IsCoprime Uc A1 → A1' ∣ D / U :=
      fun {Ua Ub Uc U1 A1 A1'} _ _ _ _ hAeq hUeq hDa hDb hDc hD1 hab hac hbc ha1 hb1 hc1 => by
        have hUab : Ua * Ub ∣ D := hab.mul_dvd hDa hDb
        have hUabc : Ua * Ub * Uc ∣ D := (hac.mul_left hbc).mul_dvd hUab hDc
        have hAll : (Ua * Ub * Uc) * A1 ∣ D := ((ha1.mul_left hb1).mul_left hc1).mul_dvd hUabc hD1
        have hEqUA : (Ua * Ub * Uc) * A1 = U * A1' := by rw [hAeq, hUeq]; ring
        rw [hEqUA, ← hmulUD] at hAll
        exact (mul_dvd_mul_iff_left hUm.ne_zero).mp hAll
    have hE'E : E' ∣ E := ⟨F₀, by rw [mul_comm]; exact hmulE.symm⟩
    have hE'D : E' ∣ D := hE'E.trans hED
    have hr1 : A'₁ ∣ D / U := hrow hU2m hU3m hU4m hU1m hA1 (by dsimp only [U]; ring)
      (hU2E.trans hE'D) (hU3E.trans hE'D) (hU4E.trans hE'D)
      d1D hu23 hu24 hu34 h21 h31 h41
    have hr2 : A'₂ ∣ D / U := hrow hU1m hU3m hU4m hU2m hA2 (by dsimp only [U]; ring)
      (hU1E.trans hE'D) (hU3E.trans hE'D) (hU4E.trans hE'D)
      d2D hu13 hu14 hu34 h12 h32 h42
    have hr3 : A'₃ ∣ D / U := hrow hU1m hU2m hU4m hU3m hA3 (by dsimp only [U]; ring)
      (hU1E.trans hE'D) (hU2E.trans hE'D) (hU4E.trans hE'D)
      d3D hu12 hu14 hu24 h13 h23 h43
    have hr4 : A'₄ ∣ D / U := hrow hU1m hU2m hU3m hU4m hA4 rfl
      (hU1E.trans hE'D) (hU2E.trans hE'D) (hU3E.trans hE'D)
      d4D hu12 hu13 hu23 h14 h24 h34
    exact lcm4_dvd_of_dvd_all hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero hA'4m.ne_zero hr1 hr2 hr3 hr4
  have hD_eq : D = U * D' := eq_of_monic_of_associated hDm (hUm.mul hD'm)
    (associated_of_dvd_dvd hD_dvd (by
      rw [← EuclideanDomain.mul_div_cancel' hUm.ne_zero hUD_dvd]
      exact mul_dvd_mul_left U hD'_dvd))
  -- Show `(A'₁ * A'₂ * A'₃ * A'₄) / D' = C`.
  have hDC'_eq : D' * C = A'₁ * A'₂ * A'₃ * A'₄ := mul_left_cancel₀ hUm.ne_zero (by
    calc U * (D' * C) = (U * D') * C := by ring
      _ = D * C := by rw [← hD_eq]
      _ = A₁ * A₂ * A₃ * A₄ := hmulDC
      _ = U * (A'₁ * A'₂ * A'₃ * A'₄) := by rw [hA1, hA2, hA3, hA4]; dsimp only [U]; ring)
  have hC_eq : (A'₁ * A'₂ * A'₃ * A'₄) / D' = C := mul_left_cancel₀ hD'm.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hD'm.ne_zero ⟨C, hDC'_eq.symm⟩, hDC'_eq])
  have hUC : IsCoprime U C := ((hU1C.mul_left hU2C).mul_left hU3C).mul_left hU4C
  exact ⟨F₀, U₁, U₂, U₃, U₄, A'₁, A'₂, A'₃, A'₄,
    hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4, hD_eq, hC_eq, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩

private theorem dvd_r1_of_dvd_reducedNum {F : Type*} [Field F]
    {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ U : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hUm : U.Monic) (hUD : U ∣ lcm4 A₁ A₂ A₃ A₄)
    (hUX : U ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (h12 : IsCoprime U A₂) (h13 : IsCoprime U A₃) (h14 : IsCoprime U A₄)
    (hDeq : lcm4 A₁ A₂ A₃ A₄ = lcm4 A₁ A₂ A₃ A₄) : U ∣ r₁ := by
  have hDm : (lcm4 A₁ A₂ A₃ A₄).Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hc := isCoprime_U_quot_lcm4 hDm hUm h1 h2 h3 h4 d1D h12 h13 h14 hDeq
  refine hc.dvd_of_dvd_mul_right ?_
  have hU_other : ∀ {Aμ : F[X]}, IsCoprime U Aμ → Aμ.Monic → Aμ ∣ lcm4 A₁ A₂ A₃ A₄ → U ∣ lcm4 A₁ A₂ A₃ A₄ / Aμ :=
    fun hcop hAm hAD => hcop.dvd_of_dvd_mul_left (by rwa [EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD])
  have heq : r₁ * (lcm4 A₁ A₂ A₃ A₄ / A₁) = reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ -
      r₂ * (lcm4 A₁ A₂ A₃ A₄ / A₂) + r₃ * (lcm4 A₁ A₂ A₃ A₄ / A₃) + r₄ * (lcm4 A₁ A₂ A₃ A₄ / A₄) := by
    unfold reducedNum; ring
  rw [heq]
  exact dvd_add (dvd_add (dvd_sub hUX (dvd_mul_of_dvd_right (hU_other h12 h2 d2D) _))
    (dvd_mul_of_dvd_right (hU_other h13 h3 d3D) _))
    (dvd_mul_of_dvd_right (hU_other h14 h4 d4D) _)

set_option maxHeartbeats 400000 in
private theorem sqfree_div_split_r {F : Type*} [Field F]
    {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ U₁ U₂ U₃ U₄ A'₁ A'₂ A'₃ A'₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hU1m : U₁.Monic) (hU2m : U₂.Monic) (hU3m : U₃.Monic) (hU4m : U₄.Monic)
    (hA'1m : A'₁.Monic) (hA'2m : A'₂.Monic) (hA'3m : A'₃.Monic) (hA'4m : A'₄.Monic)
    (hA1 : A₁ = U₁ * A'₁) (hA2 : A₂ = U₂ * A'₂) (hA3 : A₃ = U₃ * A'₃) (hA4 : A₄ = U₄ * A'₄)
    (hD_eq : lcm4 A₁ A₂ A₃ A₄ = U₁ * U₂ * U₃ * U₄ * lcm4 A'₁ A'₂ A'₃ A'₄)
    (hU1D : U₁ ∣ lcm4 A₁ A₂ A₃ A₄) (hU2D : U₂ ∣ lcm4 A₁ A₂ A₃ A₄)
    (hU3D : U₃ ∣ lcm4 A₁ A₂ A₃ A₄) (hU4D : U₄ ∣ lcm4 A₁ A₂ A₃ A₄)
    (hU1X : U₁ ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (hU2X : U₂ ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (hU3X : U₃ ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (hU4X : U₄ ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄)
    (h12 : IsCoprime U₁ A₂) (h13 : IsCoprime U₁ A₃) (h14 : IsCoprime U₁ A₄)
    (h21 : IsCoprime U₂ A₁) (h23 : IsCoprime U₂ A₃) (h24 : IsCoprime U₂ A₄)
    (h31 : IsCoprime U₃ A₁) (h32 : IsCoprime U₃ A₂) (h34 : IsCoprime U₃ A₄)
    (h41 : IsCoprime U₄ A₁) (h42 : IsCoprime U₄ A₂) (h43 : IsCoprime U₄ A₃) :
    U₁ ∣ r₁ ∧ U₂ ∣ r₂ ∧ U₃ ∣ r₃ ∧ U₄ ∣ r₄ ∧
    reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ =
      (U₁ * U₂ * U₃ * U₄) * reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) := by
  have hrot12 : lcm4 A₁ A₂ A₃ A₄ = lcm4 A₂ A₁ A₃ A₄ := by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e2, e1, e3, e4⟩ := dvd_lcm4_all h2.ne_zero h1.ne_zero h3.ne_zero h4.ne_zero
    exact lcm4_eq_of_dvd h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero h2.ne_zero h1.ne_zero h3.ne_zero h4.ne_zero
      e1 e2 e3 e4 d2 d1 d3 d4
  have hswap23 : lcm4 A₁ A₂ A₃ A₄ = lcm4 A₃ A₁ A₂ A₄ := by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e3, e1, e2, e4⟩ := dvd_lcm4_all h3.ne_zero h1.ne_zero h2.ne_zero h4.ne_zero
    exact lcm4_eq_of_dvd h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero h3.ne_zero h1.ne_zero h2.ne_zero h4.ne_zero
      e1 e2 e3 e4 d3 d1 d2 d4
  have hswap24 : lcm4 A₁ A₂ A₃ A₄ = lcm4 A₄ A₁ A₂ A₃ := by
    obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
    obtain ⟨e4, e1, e2, e3⟩ := dvd_lcm4_all h4.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero
    exact lcm4_eq_of_dvd h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero h4.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero
      e1 e2 e3 e4 d4 d1 d2 d3
  have hU1r : U₁ ∣ r₁ := dvd_r1_of_dvd_reducedNum h1 h2 h3 h4 hU1m hU1D hU1X h12 h13 h14 rfl
  have hU2r : U₂ ∣ r₂ := dvd_r1_of_dvd_reducedNum h2 h1 h3 h4 hU2m
    (hrot12 ▸ hU2D)
    (by
      have heq : reducedNum A₂ A₁ A₃ A₄ r₂ r₁ r₃ r₄ = reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
        dsimp only [reducedNum]; rw [← hrot12]; ring
      rwa [heq]) h21 h23 h24 rfl
  have hU3r : U₃ ∣ r₃ := dvd_r1_of_dvd_reducedNum h3 h1 h2 h4 hU3m
    (hswap23 ▸ hU3D)
    (by
      have heq : reducedNum A₃ A₁ A₂ A₄ (-r₃) r₁ (-r₂) r₄ = reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
        dsimp only [reducedNum]; rw [← hswap23]; ring
      rwa [heq]) h31 h32 h34 rfl |> fun h => dvd_neg.mp h
  have hU4r : U₄ ∣ r₄ := dvd_r1_of_dvd_reducedNum h4 h1 h2 h3 hU4m
    (hswap24 ▸ hU4D)
    (by
      have heq : reducedNum A₄ A₁ A₂ A₃ (-r₄) r₁ (-r₂) r₃ = reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
        dsimp only [reducedNum]; rw [← hswap24]; ring
      rwa [heq]) h41 h42 h43 rfl |> fun h => dvd_neg.mp h
  obtain ⟨d1D, d2D, d3D, d4D⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  obtain ⟨d1D', d2D', d3D', d4D'⟩ := dvd_lcm4_all hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero hA'4m.ne_zero
  have hq : ∀ {A A' Uv Ur : F[X]}, A ≠ 0 → A' ≠ 0 → A = Uv * A' →
      A ∣ lcm4 A₁ A₂ A₃ A₄ → A' ∣ lcm4 A'₁ A'₂ A'₃ A'₄ →
      lcm4 A₁ A₂ A₃ A₄ = Uv * Ur * lcm4 A'₁ A'₂ A'₃ A'₄ →
      lcm4 A₁ A₂ A₃ A₄ / A = Ur * (lcm4 A'₁ A'₂ A'₃ A'₄ / A') :=
    fun {A A' Uv Ur} hAne hA'ne hAeq hAD hA'D' hDeq => mul_left_cancel₀ hAne (by
      calc A * (lcm4 A₁ A₂ A₃ A₄ / A) = lcm4 A₁ A₂ A₃ A₄ := EuclideanDomain.mul_div_cancel' hAne hAD
        _ = Uv * Ur * lcm4 A'₁ A'₂ A'₃ A'₄ := hDeq
        _ = Uv * Ur * (A' * (lcm4 A'₁ A'₂ A'₃ A'₄ / A')) := by rw [EuclideanDomain.mul_div_cancel' hA'ne hA'D']
        _ = (Uv * A') * (Ur * (lcm4 A'₁ A'₂ A'₃ A'₄ / A')) := by ring
        _ = A * (Ur * (lcm4 A'₁ A'₂ A'₃ A'₄ / A')) := by rw [← hAeq])
  have hq1 := hq (Uv := U₁) (Ur := U₂ * U₃ * U₄) h1.ne_zero hA'1m.ne_zero hA1 d1D d1D' (by rw [hD_eq]; ring)
  have hq2 := hq (Uv := U₂) (Ur := U₁ * U₃ * U₄) h2.ne_zero hA'2m.ne_zero hA2 d2D d2D' (by rw [hD_eq]; ring)
  have hq3 := hq (Uv := U₃) (Ur := U₁ * U₂ * U₄) h3.ne_zero hA'3m.ne_zero hA3 d3D d3D' (by rw [hD_eq]; ring)
  have hq4 := hq (Uv := U₄) (Ur := U₁ * U₂ * U₃) h4.ne_zero hA'4m.ne_zero hA4 d4D d4D' (by rw [hD_eq]; ring)
  refine ⟨hU1r, hU2r, hU3r, hU4r, ?_⟩
  have hr1 : r₁ = U₁ * (r₁ / U₁) := (EuclideanDomain.mul_div_cancel' hU1m.ne_zero hU1r).symm
  have hr2 : r₂ = U₂ * (r₂ / U₂) := (EuclideanDomain.mul_div_cancel' hU2m.ne_zero hU2r).symm
  have hr3 : r₃ = U₃ * (r₃ / U₃) := (EuclideanDomain.mul_div_cancel' hU3m.ne_zero hU3r).symm
  have hr4 : r₄ = U₄ * (r₄ / U₄) := (EuclideanDomain.mul_div_cancel' hU4m.ne_zero hU4r).symm
  dsimp only [reducedNum]
  conv_lhs => rw [hq1, hq2, hq3, hq4, hr1, hr2, hr3, hr4]
  ring

private theorem sqfree_div_split_four {F : Type*} [Field F]
    {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ E : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hEm : E.Monic) (hEsq : Squarefree E)
    (hED : E ∣ lcm4 A₁ A₂ A₃ A₄)
    (hEX : E ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄) :
    let D := lcm4 A₁ A₂ A₃ A₄
    let C := (A₁ * A₂ * A₃ * A₄) / D
    ∃ (F₀ U₁ U₂ U₃ U₄ A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ : F[X]),
      F₀.Monic ∧ U₁.Monic ∧ U₂.Monic ∧ U₃.Monic ∧ U₄.Monic ∧
      A'₁.Monic ∧ A'₂.Monic ∧ A'₃.Monic ∧ A'₄.Monic ∧
      F₀ ∣ polyRad C ∧ Squarefree F₀ ∧
      Squarefree U₁ ∧ Squarefree U₂ ∧ Squarefree U₃ ∧ Squarefree U₄ ∧
      E = F₀ * U₁ * U₂ * U₃ * U₄ ∧
      A₁ = U₁ * A'₁ ∧ A₂ = U₂ * A'₂ ∧ A₃ = U₃ * A'₃ ∧ A₄ = U₄ * A'₄ ∧
      r₁ = U₁ * r'₁ ∧ r₂ = U₂ * r'₂ ∧ r₃ = U₃ * r'₃ ∧ r₄ = U₄ * r'₄ ∧
      D = U₁ * U₂ * U₃ * U₄ * lcm4 A'₁ A'₂ A'₃ A'₄ ∧
      (A'₁ * A'₂ * A'₃ * A'₄) / lcm4 A'₁ A'₂ A'₃ A'₄ = C ∧
      F₀ ∣ reducedNum A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ ∧
      reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ / E =
        reducedNum A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ / F₀ ∧
      IsCoprime (U₁ * U₂ * U₃ * U₄) C ∧
      IsCoprime U₁ A₂ ∧ IsCoprime U₁ A₃ ∧ IsCoprime U₁ A₄ ∧
      IsCoprime U₂ A₁ ∧ IsCoprime U₂ A₃ ∧ IsCoprime U₂ A₄ ∧
      IsCoprime U₃ A₁ ∧ IsCoprime U₃ A₂ ∧ IsCoprime U₃ A₄ ∧
      IsCoprime U₄ A₁ ∧ IsCoprime U₄ A₂ ∧ IsCoprime U₄ A₃ := by
  dsimp only
  obtain ⟨F₀, U₁, U₂, U₃, U₄, A'₁, A'₂, A'₃, A'₄,
    hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4, hD_eq, hC_eq, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩ :=
    sqfree_div_split_U h1 h2 h3 h4 hEm hEsq hED
  have hUm : (U₁ * U₂ * U₃ * U₄).Monic := ((hU1m.mul hU2m).mul hU3m).mul hU4m
  obtain ⟨hU1r, hU2r, hU3r, hU4r, hX_eq⟩ := sqfree_div_split_r h1 h2 h3 h4 hU1m hU2m hU3m hU4m
    hA'1m hA'2m hA'3m hA'4m hA1 hA2 hA3 hA4 hD_eq
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₂ * U₃ * U₄, by ring⟩) hED)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₃ * U₄, by ring⟩) hED)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₂ * U₄, by ring⟩) hED)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₂ * U₃, by ring⟩) hED)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₂ * U₃ * U₄, by ring⟩) hEX)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₃ * U₄, by ring⟩) hEX)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₂ * U₄, by ring⟩) hEX)
    (dvd_trans (hE_eq ▸ ⟨F₀ * U₁ * U₂ * U₃, by ring⟩) hEX)
    h12 h13 h14 h21 h23 h24 h31 h32 h34 h41 h42 h43
  have hF0X' : F₀ ∣ reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) :=
    (mul_dvd_mul_iff_left hUm.ne_zero).mp (by
      rw [← hX_eq, show (U₁ * U₂ * U₃ * U₄) * F₀ = E by rw [hE_eq]; ring]; exact hEX)
  have hXdiv : reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ / E =
      reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) / F₀ :=
    mul_left_cancel₀ hEm.ne_zero (by
      rw [EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX, hX_eq,
        show E = (U₁ * U₂ * U₃ * U₄) * F₀ by rw [hE_eq]; ring,
        show (U₁ * U₂ * U₃ * U₄) * F₀ * (reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) / F₀) =
          (U₁ * U₂ * U₃ * U₄) * (F₀ * (reducedNum A'₁ A'₂ A'₃ A'₄ (r₁ / U₁) (r₂ / U₂) (r₃ / U₃) (r₄ / U₄) / F₀)) by ring,
        EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF0X'])
  exact ⟨F₀, U₁, U₂, U₃, U₄, A'₁, A'₂, A'₃, A'₄, r₁ / U₁, r₂ / U₂, r₃ / U₃, r₄ / U₄,
    hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4,
    (EuclideanDomain.mul_div_cancel' hU1m.ne_zero hU1r).symm,
    (EuclideanDomain.mul_div_cancel' hU2m.ne_zero hU2r).symm,
    (EuclideanDomain.mul_div_cancel' hU3m.ne_zero hU3r).symm,
    (EuclideanDomain.mul_div_cancel' hU4m.ne_zero hU4r).symm,
    hD_eq, hC_eq, hF0X', hXdiv, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩


/-! ### `q_ndvd_profile_bound` exact building blocks -/

/-- Exact `V F J` residue-character orthogonality for `X₁ ∈ V F (dD + H - a)`. -/
private theorem sum_V_theta_eq_ite [Fintype F] {a H dD J : ℕ}
    (hHa : H ≤ a) (hJ : J ≤ dD + H - a)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {D' X₁ : F[X]}
    (hDm : D'.Monic) (hDd : D'.natDegree = dD) (hX₁ : X₁ ∈ V F (dD + H - a)) :
    (∑ θ : V F J, residueChar F ψ D' (X ^ (a - H) * θ.val * X₁)) =
      if X₁ ∈ V F (dD + H - a - J) then (Fintype.card F : ℂ) ^ J else 0 := by
  let χ : AddChar (V F J) ℂ :=
    ψ.compAddMonoidHom
      { toFun := fun θ => residueCoeff F D' (X ^ (a - H) * θ.val * X₁)
        map_zero' := by simp [residueCoeff_zero]
        map_add' := fun θ₁ θ₂ => by
          change residueCoeff F D' (X ^ (a - H) * (θ₁.val + θ₂.val) * X₁) = _
          rw [mul_add, add_mul, residueCoeff_add] }
  have hsum : (∑ θ : V F J, residueChar F ψ D' (X ^ (a - H) * θ.val * X₁)) = ∑ θ : V F J, χ θ := rfl
  rw [hsum, AddChar.sum_eq_ite]
  have hiff : χ = 0 ↔ X₁ ∈ V F (dD + H - a - J) := by
    constructor
    · intro h1
      have hrcC : ∀ (c : F) (P : F[X]), residueCoeff F D' (C c * P) = c * residueCoeff F D' P := fun c P => by
        unfold residueCoeff
        have hd : D' ∣ C c * P - C c * (P %ₘ D') := by
          have := dvd_mul_of_dvd_right (dvd_modByMonic_sub P D') (C c)
          exact by convert dvd_neg.mpr this using 1; ring
        have hlt : (C c * (P %ₘ D')).degree < D'.degree := by
          by_cases hc : c = 0
          · simp only [hc, map_zero, zero_mul, degree_zero]
            exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hDm.ne_zero)
          · rw [degree_C_mul hc]; exact degree_modByMonic_lt P hDm
        rw [modByMonic_eq_of_dvd_sub hDm hd, (modByMonic_eq_self_iff hDm).mpr hlt, coeff_C_mul]
      have hrc0 : ∀ k < J, residueCoeff F D' (X₁ * X ^ (a - H + k)) = 0 := fun k hk => by
        have hψ0 : ∀ m : ℕ, m < J → ∀ c : F,
            ψ (c * residueCoeff F D' (X₁ * X ^ (a - H + m))) = 1 := fun m hm c => by
          let θc : V F J := ⟨C c * X ^ m, Polynomial.mem_degreeLT.mpr (by
            by_cases hc : c = 0
            · simp [hc]
            · rw [degree_C_mul_X_pow m hc]; exact_mod_cast hm)⟩
          have h := congrFun (congrArg DFunLike.coe h1) θc
          change ψ (residueCoeff F D' (X ^ (a - H) * (C c * X ^ m) * X₁)) = 1 at h
          have heq : X ^ (a - H) * (C c * X ^ m) * X₁ = C c * (X₁ * X ^ (a - H + m)) := by
            rw [pow_add]; ring
          rw [heq, hrcC] at h; exact h
        by_contra hne
        obtain ⟨x, hx⟩ : ∃ x : F, ψ x ≠ 1 := by
          by_contra hall; push Not at hall; exact hψ (DFunLike.ext _ _ hall)
        have h2 := hψ0 k hk (x * (residueCoeff F D' (X₁ * X ^ (a - H + k)))⁻¹)
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one] at h2; exact hx h2
      have hsub : X ^ (a - H) * X₁ ∈ V F (dD - J) := by
        rw [← hDd]
        refine mem_V_sub_of_residueCoeff_X_pow_eq_zero hDm ?_ (by omega) ?_
        · rw [hDd]
          by_cases hz : X₁ = 0
          · simp [hz]
          · have hlt : X₁.natDegree < dD + H - a := by
              have := Polynomial.mem_degreeLT.mp hX₁; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
            refine Polynomial.mem_degreeLT.mpr ?_
            rw [degree_eq_natDegree (mul_ne_zero (monic_X_pow _).ne_zero hz),
              natDegree_mul (monic_X_pow _).ne_zero hz, natDegree_X_pow, Nat.cast_lt]; omega
        · intro k hk
          have heq : X ^ (a - H) * X₁ * X ^ k = X₁ * X ^ (a - H + k) := by rw [pow_add]; ring
          rw [heq]; exact hrc0 k hk
      by_cases hz : X₁ = 0
      · simp [hz]
      · refine Polynomial.mem_degreeLT.mpr ?_
        have hlt := Polynomial.mem_degreeLT.mp hsub
        rw [degree_eq_natDegree (mul_ne_zero (monic_X_pow _).ne_zero hz),
          natDegree_mul (monic_X_pow _).ne_zero hz, natDegree_X_pow, Nat.cast_lt] at hlt
        rw [degree_eq_natDegree hz, Nat.cast_lt]; omega
    · intro hmem
      ext θ
      change ψ (residueCoeff F D' (X ^ (a - H) * θ.val * X₁)) = 1
      have hdeg : (X ^ (a - H) * θ.val * X₁).degree < ((dD - 1 : ℕ) : WithBot ℕ) := by
        by_cases h0 : X ^ (a - H) * θ.val * X₁ = 0
        · simp [h0]
        · have hθ0 : θ.val ≠ 0 := fun h => h0 (by simp [h])
          have hX0 : X₁ ≠ 0 := fun h => h0 (by simp [h])
          have hθlt : θ.val.natDegree < J := by
            have := Polynomial.mem_degreeLT.mp θ.2; rwa [degree_eq_natDegree hθ0, Nat.cast_lt] at this
          have hXlt : X₁.natDegree < dD + H - a - J := by
            have := Polynomial.mem_degreeLT.mp hmem; rwa [degree_eq_natDegree hX0, Nat.cast_lt] at this
          rw [degree_eq_natDegree h0,
            natDegree_mul (mul_ne_zero (monic_X_pow _).ne_zero hθ0) hX0,
            natDegree_mul (monic_X_pow _).ne_zero hθ0, natDegree_X_pow, Nat.cast_lt]; omega
      have hDlt : (X ^ (a - H) * θ.val * X₁).degree < D'.degree :=
        hdeg.trans_le (by rw [degree_eq_natDegree hDm.ne_zero, hDd]; exact_mod_cast Nat.sub_le dD 1)
      have hrc : residueCoeff F D' (X ^ (a - H) * θ.val * X₁) = 0 := by
        unfold residueCoeff
        rw [(modByMonic_eq_self_iff hDm).mpr hDlt, hDd]
        exact coeff_eq_zero_of_degree_lt hdeg
      rw [hrc, ψ.map_zero_eq_one]
  by_cases hm : X₁ ∈ V F (dD + H - a - J)
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, card_V, Nat.cast_pow]
  · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]

/-- Bijection `W ↦ (W * Bprod) %ₘ L` on `{W ∈ V F (deg L) : IsCoprime W Q}` when `Q ∣ L` and
`IsCoprime Bprod L`. -/
private theorem sum_V_coprime_mul_bij [Fintype F] {L Q Bprod : F[X]}
    (hLm : L.Monic) (hQL : Q ∣ L) (hBL : IsCoprime Bprod L) (f : V F L.natDegree → ℂ) :
    (∑ W ∈ (Finset.univ : Finset (V F L.natDegree)).filter (fun W => IsCoprime W.val Q),
        f ⟨(W.val * Bprod) %ₘ L, Polynomial.mem_degreeLT.mpr (by
          rw [← degree_eq_natDegree hLm.ne_zero]; exact degree_modByMonic_lt _ hLm)⟩) =
      ∑ Y ∈ (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q), f Y := by
  let S := (Finset.univ : Finset (V F L.natDegree)).filter (fun W => IsCoprime W.val Q)
  have hBQ : IsCoprime Bprod Q := isCoprime_of_dvd_coprime hBL.symm hQL |>.symm
  have hinv_eq : L ∣ Bprod * modInv Bprod L - 1 := by
    have h1 := modInv_mul_sub_one_dvd hBL
    simpa only [mul_comm] using h1
  have hcop_mod : ∀ {P : F[X]}, IsCoprime P Q → IsCoprime (P %ₘ L) Q := fun {P} hPQ => by
    obtain ⟨k, hk⟩ := hQL
    obtain ⟨s, t, hst⟩ := hPQ
    have hsub := dvd_modByMonic_sub P L
    obtain ⟨m, hm⟩ := hsub
    exact ⟨s, t - s * k * m, by
      have hPm : P %ₘ L - P = Q * (k * m) := by rw [← mul_assoc, ← hk]; exact hm
      have hP : P = P %ₘ L - Q * (k * m) := by linear_combination -hPm
      rw [hP] at hst; linear_combination hst⟩
  refine Finset.sum_nbij'
    (fun W => ⟨(W.val * Bprod) %ₘ L, Polynomial.mem_degreeLT.mpr (by
      rw [← degree_eq_natDegree hLm.ne_zero]; exact degree_modByMonic_lt _ hLm)⟩)
    (fun Y => ⟨(Y.val * modInv Bprod L) %ₘ L, Polynomial.mem_degreeLT.mpr (by
      rw [← degree_eq_natDegree hLm.ne_zero]; exact degree_modByMonic_lt _ hLm)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro W hW; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop_mod ((Finset.mem_filter.mp hW).2.mul_left hBQ)⟩
  · intro Y hY
    have hIQ : IsCoprime (modInv Bprod L) Q := by
      obtain ⟨m, hm⟩ := hinv_eq; obtain ⟨k, hk⟩ := hQL
      have hm' : Bprod * modInv Bprod L - 1 = Q * (k * m) := by rw [← mul_assoc, ← hk]; exact hm
      exact ⟨Bprod, -k * m, by linear_combination hm'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop_mod ((Finset.mem_filter.mp hY).2.mul_left hIQ)⟩
  · intro W _
    apply Subtype.ext
    have h1 : L ∣ (W.val * Bprod) %ₘ L * modInv Bprod L - W.val := by
      have hs := dvd_modByMonic_sub (W.val * Bprod) L
      calc L ∣ ((W.val * Bprod) %ₘ L - W.val * Bprod) * modInv Bprod L + W.val * (Bprod * modInv Bprod L - 1) :=
            dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hinv_eq _)
        _ = (W.val * Bprod) %ₘ L * modInv Bprod L - W.val := by ring
    exact (modByMonic_eq_of_dvd_sub hLm h1).trans
      ((modByMonic_eq_self_iff hLm).mpr (by rw [degree_eq_natDegree hLm.ne_zero]; exact Polynomial.mem_degreeLT.mp W.2))
  · intro Y _
    apply Subtype.ext
    have h1 : L ∣ (Y.val * modInv Bprod L) %ₘ L * Bprod - Y.val := by
      have hs := dvd_modByMonic_sub (Y.val * modInv Bprod L) L
      calc L ∣ ((Y.val * modInv Bprod L) %ₘ L - Y.val * modInv Bprod L) * Bprod + Y.val * (Bprod * modInv Bprod L - 1) :=
            dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hinv_eq _)
        _ = (Y.val * modInv Bprod L) %ₘ L * Bprod - Y.val := by ring
    exact (modByMonic_eq_of_dvd_sub hLm h1).trans
      ((modByMonic_eq_self_iff hLm).mpr (by rw [degree_eq_natDegree hLm.ne_zero]; exact Polynomial.mem_degreeLT.mp Y.2))

/-- Residue-character invariance modulo `L` when `Y ≡ W * (B * Brest) (mod L)`. -/
private theorem residueChar_mod_mul_inv [Fintype F] (ψ : AddChar F ℂ)
    {L B Brest W c r : F[X]} (hLm : L.Monic) (hBL : IsCoprime B L) :
    residueChar F ψ L (W * (c * r * Brest)) =
      residueChar F ψ L (c * ((W * (B * Brest)) %ₘ L) * r * modInv B L) := by
  have h1 : L ∣ B * modInv B L - 1 := by
    simpa only [mul_comm] using modInv_mul_sub_one_dvd hBL
  have h2 : L ∣ (W * (B * Brest)) %ₘ L - W * (B * Brest) := dvd_modByMonic_sub _ L
  have hd : L ∣ (W * (c * r * Brest)) - (c * ((W * (B * Brest)) %ₘ L) * r * modInv B L) := by
    have hcomb : L ∣ -(c * r * modInv B L * ((W * (B * Brest)) %ₘ L - W * (B * Brest))) -
        (W * c * r * Brest * (B * modInv B L - 1)) :=
      dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right h2 _)) (dvd_mul_of_dvd_right h1 _)
    convert hcomb using 1; ring
  unfold residueChar residueCoeff
  rw [modByMonic_eq_of_dvd_sub hLm hd]

/-- Exact sign-flip match for rows 3 and 4:
`∑_{r ≠ 0} conj(ψ(-r.coeff(h-1))) * e_L(-c Y r B⁻¹) * e_{g B}(-X^(a-H) θ r) =
 ∑_{r ≠ 0} ψ(-r.coeff(h-1)) * e_L(c Y r B⁻¹) * e_{g B}(X^(a-H) θ r)`. -/
private theorem sum_V_ne_zero_conj_eq [Fintype F] {h a H : ℕ} (ψ : AddChar F ℂ)
    (g B L c θ Y : F[X]) :
    (∑ r ∈ (Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0),
        conj (ψ (-(r.val.coeff (h - 1)))) *
          residueChar F ψ L (-(c * Y * r.val * modInv B L)) *
          residueChar F ψ (g * B) (-(X ^ (a - H) * θ * r.val))) =
      ∑ r ∈ (Finset.univ : Finset (V F h)).filter (fun r => r.val ≠ 0),
        ψ (-(r.val.coeff (h - 1))) *
          residueChar F ψ L (c * Y * r.val * modInv B L) *
          residueChar F ψ (g * B) (X ^ (a - H) * θ * r.val) := by
  have hconj_ψ : ∀ x : F, conj (ψ (-x)) = ψ x := fun x => by
    have hna : ‖ψ (-x)‖ = 1 := by
      have h0 : Fintype.card F • (-x) = 0 := by
        have hpow : (Multiplicative.ofAdd (-x)) ^ Fintype.card (Multiplicative F) = 1 := pow_card_eq_one
        have hcard : Fintype.card (Multiplicative F) = Fintype.card F :=
          Fintype.card_congr Multiplicative.toAdd
        rw [hcard, ← ofAdd_nsmul] at hpow
        exact Multiplicative.ofAdd.injective hpow
      have hpow : (ψ (-x)) ^ Fintype.card F = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, h0, AddChar.map_zero_eq_one]
      exact Complex.norm_eq_one_of_pow_eq_one hpow (Fintype.card_ne_zero (α := F))
    have hmul : ψ (-x) * conj (ψ (-x)) = 1 := by rw [Complex.mul_conj', hna]; norm_num
    have hmul2 : ψ (-x) * ψ x = 1 := by rw [← ψ.map_add_eq_mul, neg_add_cancel, ψ.map_zero_eq_one]
    exact mul_left_cancel₀ (by intro h; rw [h, zero_mul] at hmul; norm_num at hmul) (hmul.trans hmul2.symm)
  refine Finset.sum_nbij' (fun r => -r) (fun r => -r)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr (Finset.mem_filter.mp hr).2⟩)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr (Finset.mem_filter.mp hr).2⟩)
    (fun r _ => neg_neg r) (fun r _ => neg_neg r) (fun r _ => ?_)
  change conj (ψ (-(r.val.coeff (h - 1)))) * _ * _ = ψ (-((-r.val).coeff (h - 1))) * _ * _
  rw [hconj_ψ, coeff_neg, neg_neg]
  change ψ (r.val.coeff (h - 1)) * residueChar F ψ L (-(c * Y * r.val * modInv B L)) *
      residueChar F ψ (g * B) (-(X ^ (a - H) * θ * r.val)) =
    ψ (r.val.coeff (h - 1)) * residueChar F ψ L (c * Y * (-r.val) * modInv B L) *
      residueChar F ψ (g * B) (X ^ (a - H) * θ * (-r.val))
  have hL : -(c * Y * r.val * modInv B L) = c * Y * (-r.val) * modInv B L := by ring
  have hG : -(X ^ (a - H) * θ * r.val) = X ^ (a - H) * θ * (-r.val) := by ring
  rw [hL, hG]

/-- Disjointness and `lcm4` factorization when `A'_ν = g_ν * B_ν` with `B_ν` pairwise coprime and
coprime to `g₁ * g₂ * g₃ * g₄`. -/
private theorem lcm4_smooth_coprime_eq {F : Type*} [Field F]
    {g₁ g₂ g₃ g₄ B₁ B₂ B₃ B₄ : F[X]}
    (hg1 : g₁.Monic) (hg2 : g₂.Monic) (hg3 : g₃.Monic) (hg4 : g₄.Monic)
    (hB1 : B₁.Monic) (hB2 : B₂.Monic) (hB3 : B₃.Monic) (hB4 : B₄.Monic)
    (hB12 : IsCoprime B₁ B₂) (hB13 : IsCoprime B₁ B₃) (hB14 : IsCoprime B₁ B₄)
    (hB23 : IsCoprime B₂ B₃) (hB24 : IsCoprime B₂ B₄) (hB34 : IsCoprime B₃ B₄)
    (hc1 : IsCoprime B₁ (g₁ * g₂ * g₃ * g₄)) (hc2 : IsCoprime B₂ (g₁ * g₂ * g₃ * g₄))
    (hc3 : IsCoprime B₃ (g₁ * g₂ * g₃ * g₄)) (hc4 : IsCoprime B₄ (g₁ * g₂ * g₃ * g₄)) :
    lcm4 (g₁ * B₁) (g₂ * B₂) (g₃ * B₃) (g₄ * B₄) =
      lcm4 g₁ g₂ g₃ g₄ * B₁ * B₂ * B₃ * B₄ := by
  set G := lcm4 g₁ g₂ g₃ g₄
  have hGm : G.Monic := lcm4_monic hg1.ne_zero hg2.ne_zero hg3.ne_zero hg4.ne_zero
  have hGD : G ∣ g₁ * g₂ * g₃ * g₄ := lcm4_dvd_prod4 hg1.ne_zero hg2.ne_zero hg3.ne_zero hg4.ne_zero
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all hg1.ne_zero hg2.ne_zero hg3.ne_zero hg4.ne_zero
  have h1 : lcm4 (g₁ * B₁) (g₂ * B₂) (g₃ * B₃) (g₄ * B₄) ∣ G * B₁ * B₂ * B₃ * B₄ :=
    lcm4_dvd_of_dvd_all (mul_ne_zero hg1.ne_zero hB1.ne_zero) (mul_ne_zero hg2.ne_zero hB2.ne_zero)
      (mul_ne_zero hg3.ne_zero hB3.ne_zero) (mul_ne_zero hg4.ne_zero hB4.ne_zero)
      (by rw [show G * B₁ * B₂ * B₃ * B₄ = (G * B₂ * B₃ * B₄) * B₁ by ring]
          exact mul_dvd_mul (d1.trans ⟨B₂ * B₃ * B₄, by ring⟩) dvd_rfl)
      (by rw [show G * B₁ * B₂ * B₃ * B₄ = (G * B₁ * B₃ * B₄) * B₂ by ring]
          exact mul_dvd_mul (d2.trans ⟨B₁ * B₃ * B₄, by ring⟩) dvd_rfl)
      (by rw [show G * B₁ * B₂ * B₃ * B₄ = (G * B₁ * B₂ * B₄) * B₃ by ring]
          exact mul_dvd_mul (d3.trans ⟨B₁ * B₂ * B₄, by ring⟩) dvd_rfl)
      (by rw [show G * B₁ * B₂ * B₃ * B₄ = (G * B₁ * B₂ * B₃) * B₄ by ring]
          exact mul_dvd_mul (d4.trans ⟨B₁ * B₂ * B₃, by ring⟩) dvd_rfl)
  set L := lcm4 (g₁ * B₁) (g₂ * B₂) (g₃ * B₃) (g₄ * B₄)
  have hLm : L.Monic := lcm4_monic (mul_ne_zero hg1.ne_zero hB1.ne_zero) (mul_ne_zero hg2.ne_zero hB2.ne_zero)
    (mul_ne_zero hg3.ne_zero hB3.ne_zero) (mul_ne_zero hg4.ne_zero hB4.ne_zero)
  obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all (mul_ne_zero hg1.ne_zero hB1.ne_zero)
    (mul_ne_zero hg2.ne_zero hB2.ne_zero) (mul_ne_zero hg3.ne_zero hB3.ne_zero) (mul_ne_zero hg4.ne_zero hB4.ne_zero)
  have hG_L : G ∣ L := lcm4_dvd_of_dvd_all hg1.ne_zero hg2.ne_zero hg3.ne_zero hg4.ne_zero
    ((dvd_mul_right g₁ B₁).trans e1) ((dvd_mul_right g₂ B₂).trans e2)
    ((dvd_mul_right g₃ B₃).trans e3) ((dvd_mul_right g₄ B₄).trans e4)
  have hB1_L : B₁ ∣ L := (dvd_mul_left B₁ g₁).trans e1
  have hB2_L : B₂ ∣ L := (dvd_mul_left B₂ g₂).trans e2
  have hB3_L : B₃ ∣ L := (dvd_mul_left B₃ g₃).trans e3
  have hB4_L : B₄ ∣ L := (dvd_mul_left B₄ g₄).trans e4
  have hBG1 : IsCoprime G B₁ := (isCoprime_of_dvd_coprime hc1.symm hGD)
  have hBG2 : IsCoprime G B₂ := (isCoprime_of_dvd_coprime hc2.symm hGD)
  have hBG3 : IsCoprime G B₃ := (isCoprime_of_dvd_coprime hc3.symm hGD)
  have hBG4 : IsCoprime G B₄ := (isCoprime_of_dvd_coprime hc4.symm hGD)
  have h2 : G * B₁ * B₂ * B₃ * B₄ ∣ L :=
    (((hBG4.mul_left hB14).mul_left hB24).mul_left hB34).mul_dvd
      (((hBG3.mul_left hB13).mul_left hB23).mul_dvd
        ((hBG2.mul_left hB12).mul_dvd (hBG1.mul_dvd hG_L hB1_L) hB2_L) hB3_L) hB4_L
  exact eq_of_monic_of_associated hLm ((((hGm.mul hB1).mul hB2).mul hB3).mul hB4) (associated_of_dvd_dvd h1 h2)



/-! ### `q_ndvd_inner_Y_bound` and `q_ndvd_fixed_g_bound` -/

private theorem q_ndvd_inner_Y_bound [Fintype F]
    {a H τ j i g v₀ f₀ ℓ : ℕ} (hHa : H ≤ a) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (_hj : j < τ) (hvg : v₀ ≤ g) (hℓ_hi : ℓ ≤ a + H + i)
    (u s : Fin 4 → ℕ)
    (hu_le : ∀ ν, u ν < H) (hs_le : ∀ ν, s ν ≤ a - u ν)
    (h2v : 2 * v₀ ≤ s 0 + s 1 + s 2 + s 3)
    (hvS : ∀ ν : Fin 4, v₀ ≤ (s 0 + s 1 + s 2 + s 3) - s ν)
    (hgS : ∀ ν : Fin 4, g ≤ (s 0 + s 1 + s 2 + s 3) - s ν)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {F₀ Q : F[X]} (hF₀m : F₀.Monic) (hF₀d : F₀.natDegree = f₀)
    (hQm : Q.Monic) (hQd : Q.natDegree = ℓ)
    (gpoly : Fin 4 → F[X])
    (hgm : ∀ ν, (gpoly ν).Monic) (hgd : ∀ ν, (gpoly ν).natDegree = s ν)
    (hGlcm_deg : (lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)).natDegree = (s 0 + s 1 + s 2 + s 3) - g)
    (hQndvd : ¬ Q ∣ lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3))
    {J : ℕ} (hJj : J ≤ j + 1) (θ : V F J)
    (β : ∀ ν : Fin 4, M F (a - u ν - s ν) → ℂ)
    {Bmax Cdiv ε₁ : ℝ} (hBmax : 0 ≤ Bmax) (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hβ : ∀ ν B, ‖β ν B‖ ≤ Bmax)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let L := F₀ * Q
    let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
    let q : ℝ := Fintype.card F
    ‖∑ Y ∈ (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q),
        ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β ν) Y.val‖ ≤
      Bmax ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
        q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
        q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) -
          ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) - (τ : ℤ)) *
        q ^ (f₀ + ℓ) := by
  dsimp only
  set L := F₀ * Q
  set G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
  set S₀ := s 0 + s 1 + s 2 + s 3
  set uStar := u 0 + u 1 + u 2 + u 3
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hLm : L.Monic := hF₀m.mul hQm
  have hLd : L.natDegree = f₀ + ℓ := by rw [hF₀m.natDegree_mul hQm, hF₀d, hQd]
  have hℓpos : 1 ≤ ℓ := by
    by_contra h0
    have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQm (by rw [hQd]; omega)
    exact hQndvd (hQ1 ▸ one_dvd _)
  have hLpos : 0 < L.natDegree := by rw [hLd]; omega
  have hGm : G_lcm.Monic := lcm4_monic (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
  obtain ⟨dg0, dg1, dg2, dg3⟩ := dvd_lcm4_all (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
  have hdvd_G : ∀ ν : Fin 4, gpoly ν ∣ G_lcm := fun ν => by fin_cases ν <;> assumption
  let S_Y := (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q)
  have hLndvd : ∀ ν : Fin 4, ∀ Y ∈ S_Y, ¬ L ∣ (G_lcm / gpoly ν) * Y.val := fun ν Y hY hd => by
    have hQdvd : Q ∣ (G_lcm / gpoly ν) * Y.val := (dvd_mul_left Q F₀).trans hd
    have hQc : Q ∣ G_lcm / gpoly ν := (Finset.mem_filter.mp hY).2.symm.dvd_of_dvd_mul_right hQdvd
    have hcG : G_lcm / gpoly ν ∣ G_lcm :=
      ⟨gpoly ν, (EuclideanDomain.mul_div_cancel' (hgm ν).ne_zero (hdvd_G ν)).symm.trans (mul_comm _ _)⟩
    exact hQndvd (hQc.trans hcG)
  have hθd : θ.val.natDegree ≤ j := by
    by_cases hz : θ.val = 0
    · simp [hz]
    · have := Polynomial.mem_degreeLT.mp θ.2
      rw [degree_eq_natDegree hz, Nat.cast_lt] at this; omega
  -- Permute `Fin 4` so `s (σ 0) ≥ s (σ 1) ≥ s (σ 2) ≥ s (σ 3)`.
  obtain ⟨σ, h10, h21, h32⟩ := exists_perm4_antitone s
  let Z (ν : Fin 4) (Y : V F L.natDegree) : ℂ :=
    rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β ν) Y.val
  have hperm_prod : ∀ Y : V F L.natDegree,
      (∏ ν : Fin 4, Z ν Y) = Z (σ 0) Y * Z (σ 1) Y * Z (σ 2) Y * Z (σ 3) Y := fun Y => by
    rw [← Equiv.prod_comp σ (fun ν => Z ν Y), Fin.prod_univ_four]
  have hS0_perm : s (σ 0) + s (σ 1) + s (σ 2) + s (σ 3) = S₀ := by
    have := Equiv.sum_comp σ s; rw [Fin.sum_univ_four, Fin.sum_univ_four] at this; exact this
  have hu_perm : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = uStar := by
    have := Equiv.sum_comp σ u; rw [Fin.sum_univ_four, Fin.sum_univ_four] at this; exact this
  -- `L^∞` bounds on `σ 2` and `σ 3`.
  let M_inf (ν : Fin 4) : ℝ :=
    Bmax * (2 * Cdiv) * q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
      q ^ (a - u ν - min (s ν) (a - H))
  have hlinf : ∀ ν : Fin 4, ∀ Y ∈ S_Y, ‖Z ν Y‖ ≤ M_inf ν := fun ν Y hY => by
    have h1 := rowZ_linf_bound (b := a - u ν - s ν) (h := H - u ν) (a := a) (H := H) (u := u ν) (s := s ν)
      hHa (by have := hs_le ν; omega) rfl (hu_le ν).le hψ (hgm ν) (hgd ν) hLm hLpos
      (hLndvd ν Y hY) θ.val (β ν) hBmax (hβ ν) (by linarith) hε₁ hdiv
    have h2 : 1 + Cdiv * q ^ (ε₁ * ((L.natDegree + (a - H) + θ.val.natDegree + 1 : ℕ) : ℝ)) ≤
        2 * Cdiv * q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) := by
      have hexp : q ^ (ε₁ * ((L.natDegree + (a - H) + θ.val.natDegree + 1 : ℕ) : ℝ)) ≤
          q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left (by exact_mod_cast (by rw [hLd]; omega : _ ≤ _)) hε₁)
      have h1le : (1 : ℝ) ≤ Cdiv * q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hCdiv (Real.one_le_rpow hq1 (by positivity))
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hBmax) (by positivity)).trans_eq (by dsimp only [M_inf]; ring))
  -- `L²` bounds on `σ 0` and `σ 1`.
  let d_of (ν : Fin 4) : ℕ := (EuclideanDomain.gcd L (G_lcm / gpoly ν)).natDegree
  have hd_le : ∀ ν : Fin 4, d_of ν ≤ S₀ - g - s ν := fun ν => by
    have hmul := EuclideanDomain.mul_div_cancel' (hgm ν).ne_zero (hdvd_G ν)
    have hcm : (G_lcm / gpoly ν).Monic := (hgm ν).of_mul_monic_left (hmul.symm ▸ hGm)
    have h1 : d_of ν ≤ (G_lcm / gpoly ν).natDegree :=
      natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right L _) hcm.ne_zero
    have hdeg := congrArg natDegree hmul
    rw [(hgm ν).natDegree_mul hcm, hgd ν, hGlcm_deg] at hdeg
    have hgSν := hgS ν
    omega
  have hl2 : ∀ ν : Fin 4,
      Real.sqrt (∑ Y ∈ S_Y, ‖Z ν Y‖ ^ 2) ≤
        Bmax * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) *
          q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) *
          Real.sqrt (q ^ (f₀ + ℓ)) *
          q ^ (a + H - s ν - 2 * u ν) *
          q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of ν) (a + H - s ν - 2 * u ν) : ℕ) : ℝ)) := fun ν => by
    have hsub : (∑ Y ∈ S_Y, ‖Z ν Y‖ ^ 2) ≤ ∑ Y : V F L.natDegree, ‖Z ν Y‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hraw := rowZ_l2_bound (b := a - u ν - s ν) (h := H - u ν) (a := a) (H := H)
      (c := G_lcm / gpoly ν) hψ (gpoly ν) hLm θ.val (β ν) hBmax (hβ ν)
    dsimp only at hraw
    have hqL_pos : 0 < q ^ L.natDegree := pow_pos hq0 _
    have hsum_le : (∑ Y : V F L.natDegree, ‖Z ν Y‖ ^ 2) ≤
        q ^ L.natDegree * (2 * Bmax ^ 2 * (((a - u ν - s ν : ℕ) : ℝ) + 1) *
          ((monicDivisors (normalize (L / EuclideanDomain.gcd L (G_lcm / gpoly ν)))).card : ℝ) *
          q ^ (2 * ((a - u ν - s ν) + (H - u ν)) - min (L.natDegree - d_of ν) ((a - u ν - s ν) + (H - u ν)))) := by
      have := mul_le_mul_of_nonneg_left hraw hqL_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hqL_pos.ne', one_mul] at this
    have hGne : EuclideanDomain.gcd L (G_lcm / gpoly ν) ≠ 0 :=
      fun hz => hLm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hLνne : normalize (L / EuclideanDomain.gcd L (G_lcm / gpoly ν)) ≠ 0 := by
      refine (Polynomial.monic_normalize (fun hz => hLm.ne_zero ?_)).ne_zero
      have hmul := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L _)
      rw [hz, mul_zero] at hmul; exact hmul.symm
    have hLνd : (normalize (L / EuclideanDomain.gcd L (G_lcm / gpoly ν))).natDegree ≤ f₀ + ℓ := by
      rw [(nf_and_deg_normalize (fun hz => hLm.ne_zero (by
        have hmul := EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L _)
        rw [hz, mul_zero] at hmul; exact hmul.symm))).2]
      have hle := natDegree_le_of_dvd
        ⟨EuclideanDomain.gcd L (G_lcm / gpoly ν),
          (EuclideanDomain.mul_div_cancel' hGne (EuclideanDomain.gcd_dvd_left L _)).symm.trans (mul_comm _ _)⟩
        hLm.ne_zero
      omega
    have hτLν : ((monicDivisors (normalize (L / EuclideanDomain.gcd L (G_lcm / gpoly ν)))).card : ℝ) ≤
        Cdiv * q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) :=
      (hdiv _ hLνne).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hLνd) hε₁))
        (by linarith))
    have hble : ((a - u ν - s ν : ℕ) : ℝ) + 1 ≤ (a : ℝ) + 1 := by exact_mod_cast (by omega : _ ≤ a + 1)
    have hbh : (a - u ν - s ν) + (H - u ν) = a + H - s ν - 2 * u ν := by
      have := hs_le ν; have := hu_le ν; omega
    set Mν := a + H - s ν - 2 * u ν
    set mν := min (f₀ + ℓ - d_of ν) Mν
    have hsq_le : (∑ Y ∈ S_Y, ‖Z ν Y‖ ^ 2) ≤
        (Bmax * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) *
          q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) *
          Real.sqrt (q ^ (f₀ + ℓ)) *
          q ^ Mν *
          q ^ (-(1 / 2 : ℝ) * (mν : ℝ))) ^ 2 := by
      have hstep1 := (hsub.trans hsum_le)
      rw [show q ^ L.natDegree = q ^ (f₀ + ℓ) by rw [hLd],
        show 2 * ((a - u ν - s ν) + (H - u ν)) - min (L.natDegree - d_of ν) ((a - u ν - s ν) + (H - u ν)) =
          2 * Mν - mν by dsimp only [Mν, mν]; rw [hLd, hbh]] at hstep1
      have hrhs_sq :
          (Bmax * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) *
            q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) *
            Real.sqrt (q ^ (f₀ + ℓ)) *
            q ^ Mν *
            q ^ (-(1 / 2 : ℝ) * (mν : ℝ))) ^ 2 =
          q ^ (f₀ + ℓ) * (2 * Bmax ^ 2 * ((a : ℝ) + 1) *
            (Cdiv * q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ))) * q ^ (2 * Mν - mν)) := by
        have hs1 : Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) ^ 2 = 2 * ((a : ℝ) + 1) * Cdiv :=
          Real.sq_sqrt (by positivity)
        have hs2 : Real.sqrt (q ^ (f₀ + ℓ)) ^ 2 = q ^ (f₀ + ℓ) := Real.sq_sqrt (by positivity)
        have he1 : (q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2)) ^ 2 = q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
        have he2 : (q ^ (-(1 / 2 : ℝ) * (mν : ℝ))) ^ 2 = q ^ (-(mν : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
        have hm_le : mν ≤ 2 * Mν := (min_le_right _ _).trans (by omega)
        have hpM : (q ^ Mν) ^ 2 * q ^ (-(mν : ℝ)) = q ^ (2 * Mν - mν) := by
          rw [← pow_mul, ← Real.rpow_natCast q (Mν * 2), ← Real.rpow_add hq0, ← Real.rpow_natCast q (2 * Mν - mν)]
          congr 1; rw [Nat.cast_sub hm_le]; push_cast; ring
        calc _ = Bmax ^ 2 * (Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) ^ 2) *
                ((q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2)) ^ 2) *
                (Real.sqrt (q ^ (f₀ + ℓ)) ^ 2) *
                ((q ^ Mν) ^ 2 * (q ^ (-(1 / 2 : ℝ) * (mν : ℝ))) ^ 2) := by ring
          _ = Bmax ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) * q ^ (f₀ + ℓ) * q ^ (2 * Mν - mν) := by
                rw [hs1, hs2, he1, he2, hpM]
          _ = _ := by ring
      rw [hrhs_sq]
      exact hstep1.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    have hrhs_nn : 0 ≤ Bmax * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) *
        q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) * Real.sqrt (q ^ (f₀ + ℓ)) *
        q ^ Mν * q ^ (-(1 / 2 : ℝ) * (mν : ℝ)) := by positivity
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hrhs_nn)
  -- Apply `L²`–`L²`–`L^∞`–`L^∞` Hölder!
  have hholder : ‖∑ Y ∈ S_Y, ∏ ν : Fin 4, Z ν Y‖ ≤
      M_inf (σ 2) * M_inf (σ 3) *
        Real.sqrt (∑ Y ∈ S_Y, ‖Z (σ 0) Y‖ ^ 2) * Real.sqrt (∑ Y ∈ S_Y, ‖Z (σ 1) Y‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun Y _ => hperm_prod Y]
    exact norm_sum_mul4_le_l2_l2_linf_linf S_Y (Z (σ 0)) (Z (σ 1)) (Z (σ 2)) (Z (σ 3))
      (by positivity) (by positivity) (hlinf (σ 2)) (hlinf (σ 3))
  have hcomb := hholder.trans (mul_le_mul
    (mul_le_mul (mul_le_mul le_rfl le_rfl (by positivity) (by positivity)) (hl2 (σ 0)) (Real.sqrt_nonneg _) (by positivity))
    (hl2 (σ 1)) (Real.sqrt_nonneg _) (by positivity))
  -- Apply `four_row_exponent_le` to the sorted exponents!
  have hexp_Q :
      -(i : ℚ) + (ℓ : ℚ) + (v₀ : ℚ) - 2 * (H : ℚ) - (s (σ 0) : ℚ) - (s (σ 1) : ℚ) -
        (u (σ 0) : ℚ) - (u (σ 1) : ℚ) - min (s (σ 2) : ℚ) ((a : ℚ) - (H : ℚ)) -
        min (s (σ 3) : ℚ) ((a : ℚ) - (H : ℚ)) -
        (1 / 2) * min ((f₀ : ℚ) + (ℓ : ℚ) - (d_of (σ 0) : ℚ)) ((a : ℚ) + (H : ℚ) - (s (σ 0) : ℚ) - 2 * (u (σ 0) : ℚ)) -
        (1 / 2) * min ((f₀ : ℚ) + (ℓ : ℚ) - (d_of (σ 1) : ℚ)) ((a : ℚ) + (H : ℚ) - (s (σ 1) : ℚ) - 2 * (u (σ 1) : ℚ)) ≤
      -(τ : ℚ) := by
    refine four_row_exponent_le (a := (a : ℚ)) (H := (H : ℚ)) (τ := (τ : ℚ))
      (i := (i : ℚ)) (g := (g : ℚ)) (v₀ := (v₀ : ℚ)) (f₀ := (f₀ : ℚ))
      (u₁ := (u (σ 0) : ℚ)) (u₂ := (u (σ 1) : ℚ)) (u₃ := (u (σ 2) : ℚ)) (u₄ := (u (σ 3) : ℚ))
      (s₁ := (s (σ 0) : ℚ)) (s₂ := (s (σ 1) : ℚ)) (s₃ := (s (σ 2) : ℚ)) (s₄ := (s (σ 3) : ℚ))
      (d₁ := (d_of (σ 0) : ℚ)) (d₂ := (d_of (σ 1) : ℚ)) (ℓ := (ℓ : ℚ))
      (Nat.cast_nonneg _) (by exact_mod_cast hHa) (Nat.cast_nonneg _)
      (by exact_mod_cast hτa) (by exact_mod_cast hτ2H) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hvg) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by exact_mod_cast h32) (by exact_mod_cast h21) (by exact_mod_cast h10)
      (by have := hs_le (σ 0); have := hu_le (σ 0); have h0 : ((s (σ 0) + u (σ 0) : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by have := hs_le (σ 1); have := hu_le (σ 1); have h0 : ((s (σ 1) + u (σ 1) : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by have := hs_le (σ 2); have := hu_le (σ 2); have h0 : ((s (σ 2) + u (σ 2) : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by have := hs_le (σ 3); have := hu_le (σ 3); have h0 : ((s (σ 3) + u (σ 3) : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by exact_mod_cast (by omega : 2 * v₀ ≤ s (σ 0) + s (σ 1) + s (σ 2) + s (σ 3)))
      (by have := hvS (σ 0); exact_mod_cast (by omega : v₀ ≤ s (σ 1) + s (σ 2) + s (σ 3)))
      (by have := hgS (σ 0); exact_mod_cast (by omega : g ≤ s (σ 1) + s (σ 2) + s (σ 3)))
      (by have := hd_le (σ 0); have := hgS (σ 0); have h0 : ((d_of (σ 0) + g : ℕ) : ℚ) ≤ ((s (σ 1) + s (σ 2) + s (σ 3) : ℕ) : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by have := hd_le (σ 1); have := hgS (σ 1); have h0 : ((d_of (σ 1) + g : ℕ) : ℚ) ≤ ((s (σ 0) + s (σ 2) + s (σ 3) : ℕ) : ℚ) := Nat.cast_le.mpr (by omega); push_cast at h0; linarith)
      (by exact_mod_cast hℓ_hi)
  have hexp_R :
      ((a - u (σ 2) - min (s (σ 2)) (a - H) : ℕ) : ℝ) +
      ((a - u (σ 3) - min (s (σ 3)) (a - H) : ℕ) : ℝ) +
      ((a + H - s (σ 0) - 2 * u (σ 0) : ℕ) : ℝ) +
      ((a + H - s (σ 1) - 2 * u (σ 1) : ℕ) : ℝ) -
      (1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 0)) (a + H - s (σ 0) - 2 * u (σ 0)) : ℕ) : ℝ) -
      (1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 1)) (a + H - s (σ 1) - 2 * u (σ 1)) : ℕ) : ℝ) ≤
      (((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ) : ℤ) : ℝ) := by
    have hR : (-(i : ℝ) + (ℓ : ℝ) + (v₀ : ℝ) - 2 * (H : ℝ) - (s (σ 0) : ℝ) - (s (σ 1) : ℝ) -
        (u (σ 0) : ℝ) - (u (σ 1) : ℝ) - min (s (σ 2) : ℝ) ((a : ℝ) - (H : ℝ)) -
        min (s (σ 3) : ℝ) ((a : ℝ) - (H : ℝ)) -
        (1 / 2) * min ((f₀ : ℝ) + (ℓ : ℝ) - (d_of (σ 0) : ℝ)) ((a : ℝ) + (H : ℝ) - (s (σ 0) : ℝ) - 2 * (u (σ 0) : ℝ)) -
        (1 / 2) * min ((f₀ : ℝ) + (ℓ : ℝ) - (d_of (σ 1) : ℝ)) ((a : ℝ) + (H : ℝ) - (s (σ 1) : ℝ) - 2 * (u (σ 1) : ℝ))) ≤
        -(τ : ℝ) := by
      have hcast := Rat.cast_le (K := ℝ).mpr hexp_Q
      push_cast at hcast
      exact hcast
    have hcast_min : ∀ x y : ℕ, ((min x y : ℕ) : ℝ) = min (x : ℝ) (y : ℝ) := fun x y => by
      rcases le_total x y with h | h <;> simp [h]
    have hsub1 : ∀ x y : ℕ, y ≤ x → ((x - y : ℕ) : ℝ) = (x : ℝ) - (y : ℝ) := fun x y h => Nat.cast_sub h
    have hd0 : d_of (σ 0) ≤ f₀ + ℓ := by
      have h1 := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left L (G_lcm / gpoly (σ 0))) hLm.ne_zero
      change d_of (σ 0) ≤ L.natDegree at h1; omega
    have hd1 : d_of (σ 1) ≤ f₀ + ℓ := by
      have h1 := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left L (G_lcm / gpoly (σ 1))) hLm.ne_zero
      change d_of (σ 1) ≤ L.natDegree at h1; omega
    have hm2 : min (s (σ 2)) (a - H) ≤ a - u (σ 2) := (min_le_left _ _).trans (hs_le (σ 2))
    have hm3 : min (s (σ 3)) (a - H) ≤ a - u (σ 3) := (min_le_left _ _).trans (hs_le (σ 3))
    have hsu0 : s (σ 0) + 2 * u (σ 0) ≤ a + H := by have := hs_le (σ 0); have := hu_le (σ 0); omega
    have hsu1 : s (σ 1) + 2 * u (σ 1) ≤ a + H := by have := hs_le (σ 1); have := hu_le (σ 1); omega
    have hu_sum : (u (σ 0) : ℝ) + (u (σ 1) : ℝ) + (u (σ 2) : ℝ) + (u (σ 3) : ℝ) = (uStar : ℝ) := by
      exact_mod_cast hu_perm
    simp only [hsub1 _ _ hm2, hsub1 _ _ ((hu_le (σ 2)).le.trans hHa), hsub1 _ _ hm3,
      hsub1 _ _ ((hu_le (σ 3)).le.trans hHa),
      show a + H - s (σ 0) - 2 * u (σ 0) = a + H - (s (σ 0) + 2 * u (σ 0)) by omega,
      show a + H - s (σ 1) - 2 * u (σ 1) = a + H - (s (σ 1) + 2 * u (σ 1)) by omega,
      hcast_min, hsub1 _ _ hsu0, hsub1 _ _ hsu1,
      hsub1 (f₀ + ℓ) _ hd0, hsub1 (f₀ + ℓ) _ hd1, hsub1 a H hHa]
    push_cast at hR ⊢
    rw [show (a : ℝ) + (H : ℝ) - ((s (σ 0) : ℝ) + 2 * (u (σ 0) : ℝ)) =
        (a : ℝ) + (H : ℝ) - (s (σ 0) : ℝ) - 2 * (u (σ 0) : ℝ) by ring,
      show (a : ℝ) + (H : ℝ) - ((s (σ 1) : ℝ) + 2 * (u (σ 1) : ℝ)) =
        (a : ℝ) + (H : ℝ) - (s (σ 1) : ℝ) - 2 * (u (σ 1) : ℝ) by ring]
    linarith
  have hrpow_le :
      q ^ (a - u (σ 2) - min (s (σ 2)) (a - H)) *
      q ^ (a - u (σ 3) - min (s (σ 3)) (a - H)) *
      q ^ (a + H - s (σ 0) - 2 * u (σ 0)) *
      q ^ (a + H - s (σ 1) - 2 * u (σ 1)) *
      q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 0)) (a + H - s (σ 0) - 2 * u (σ 0)) : ℕ) : ℝ)) *
      q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 1)) (a + H - s (σ 1) - 2 * u (σ 1)) : ℕ) : ℝ)) ≤
      q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) := by
    rw [← Real.rpow_natCast q (a - u (σ 2) - _), ← Real.rpow_natCast q (a - u (σ 3) - _),
      ← Real.rpow_natCast q (a + H - s (σ 0) - _), ← Real.rpow_natCast q (a + H - s (σ 1) - _),
      ← Real.rpow_intCast q]
    simp only [← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  refine hcomb.trans ?_
  have hsq_r : Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) =
      2 * ((a : ℝ) + 1) * Cdiv := Real.mul_self_sqrt (by positivity)
  have hsq_L : Real.sqrt (q ^ (f₀ + ℓ)) * Real.sqrt (q ^ (f₀ + ℓ)) = q ^ (f₀ + ℓ) :=
    Real.mul_self_sqrt (by positivity)
  have heps_r : q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
      q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
      q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) * q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) =
      q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) := by
    simp only [← Real.rpow_add hq0]; congr 1; ring
  calc _ = Bmax ^ 4 * (2 * Cdiv) ^ 2 *
          (Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv) * Real.sqrt (2 * ((a : ℝ) + 1) * Cdiv)) *
          (q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
           q ^ (ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ)) *
           q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2) * q ^ (ε₁ * ((f₀ + ℓ : ℕ) : ℝ) / 2)) *
          (q ^ (a - u (σ 2) - min (s (σ 2)) (a - H)) *
           q ^ (a - u (σ 3) - min (s (σ 3)) (a - H)) *
           q ^ (a + H - s (σ 0) - 2 * u (σ 0)) *
           q ^ (a + H - s (σ 1) - 2 * u (σ 1)) *
           q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 0)) (a + H - s (σ 0) - 2 * u (σ 0)) : ℕ) : ℝ)) *
           q ^ (-(1 / 2 : ℝ) * ((min (f₀ + ℓ - d_of (σ 1)) (a + H - s (σ 1) - 2 * u (σ 1)) : ℕ) : ℝ))) *
          (Real.sqrt (q ^ (f₀ + ℓ)) * Real.sqrt (q ^ (f₀ + ℓ))) := by ring
    _ = Bmax ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
          q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
          _ * q ^ (f₀ + ℓ) := by rw [hsq_r, heps_r, hsq_L]
    _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)


/-! ### `q_ndvd_fixed_g_bound` -/

private theorem prod_sixthProb_eq_one {P : Type*} [Fintype P] (r₀ : ℝ) (w : P → ℂ) :
    (∑ m : P → Fin 6, ∏ π : P, sixthProb r₀ (w π) (m π)) = 1 := by
  have h := (Fintype.prod_sum (fun (π : P) (k : Fin 6) => sixthProb r₀ (w π) k)).symm
  rw [h]
  exact Finset.prod_eq_one fun π _ => sum_sixthProb_eq_one r₀ (w π)

private theorem prod_sixthProb_nonneg {P : Type*} [Fintype P] {r₀ : ℝ} {w : P → ℂ}
    (hr₀ : 0 < r₀) (hw : ∀ π : P, ‖w π‖ ≤ r₀ / 2) (m : P → Fin 6) :
    0 ≤ ∏ π : P, sixthProb r₀ (w π) (m π) :=
  Finset.prod_nonneg fun π _ => sixthProb_nonneg hr₀ (hw π) (m π)

/-- `factorSet` of a product of nonzero polynomials equals the union of their `factorSet`s. -/
private theorem factorSet_mul_eq {F : Type*} [Field F] {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    AsymmetricRough.factorSet (a * b) = AsymmetricRough.factorSet a ∪ AsymmetricRough.factorSet b := by
  classical
  ext p
  simp only [AsymmetricRough.factorSet, normalizedFactors_mul ha hb, Multiset.mem_toFinset,
    Finset.mem_union, Multiset.mem_add]

/-- Disjoint `factorSet`s for coprime nonzero polynomials. -/
private theorem disjoint_factorSet_of_isCoprime {F : Type*} [Field F] {a b : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : IsCoprime a b) :
    Disjoint (AsymmetricRough.factorSet a) (AsymmetricRough.factorSet b) := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  obtain ⟨hpi, _, hda⟩ := (AsymmetricRough.mem_factorSet ha).mp hpa
  obtain ⟨_, _, hdb⟩ := (AsymmetricRough.mem_factorSet hb).mp hpb
  obtain ⟨s, t, hst⟩ := hcop
  exact hpi.not_isUnit (isUnit_of_dvd_one (by
    rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hda s) (dvd_mul_of_dvd_right hdb t)))

/-- Conversely, disjoint `factorSet`s of nonzero polynomials imply `IsCoprime`. -/
private theorem isCoprime_of_disjoint_factorSet {F : Type*} [Field F] {a b : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hdisj : Disjoint (AsymmetricRough.factorSet a) (AsymmetricRough.factorSet b)) :
    IsCoprime a b := by
  by_contra hnot
  obtain ⟨p, hpi, hpa, hpb⟩ := exists_irred_dvd_of_not_coprime hnot ha
  have hmem : ∀ {x : F[X]}, x ≠ 0 → p ∣ x → normalize p ∈ AsymmetricRough.factorSet x :=
    fun {x} hx hpx => (AsymmetricRough.mem_factorSet hx).mpr
      ⟨(normalize_associated p).irreducible_iff.mpr hpi, Polynomial.monic_normalize hpi.ne_zero,
        (normalize_associated p).dvd_iff_dvd_left.mpr hpx⟩
  exact Finset.disjoint_left.mp hdisj (hmem ha hpa) (hmem hb hpb)

/-- Monic irreducibles of degree `1 ≤ deg ≤ a`. -/
private def monicIrredsUpTo (F : Type*) [Field F] [Fintype F] (a : ℕ) : Finset F[X] := by
  classical
  exact (Finset.Icc 1 a).biUnion fun d =>
    ((Finset.univ : Finset (M F d)).filter (fun p => Irreducible p.val)).image Subtype.val

private theorem factorSet_subset_monicIrredsUpTo {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {B : F[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ a) :
    AsymmetricRough.factorSet B ⊆ monicIrredsUpTo F a := by
  classical
  intro p hp
  obtain ⟨hpi, hpm, hpB⟩ := (AsymmetricRough.mem_factorSet hBm.ne_zero).mp hp
  have hle : p.natDegree ≤ a := (natDegree_le_of_dvd hpB hBm.ne_zero).trans hBd
  unfold monicIrredsUpTo
  refine Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hpi.natDegree_pos, hle⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨⟨p, hpm, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩, rfl⟩

/-- Factorization of `residueChar F ψ D' (X^(a-H) * θ * reducedNum A'₀..A'₃ r'₀..r'₃)` into
the product of the four single-row residue characters `e_{A'_ν}(ε_ν * X^(a-H) * θ * r'_ν)`. -/
private theorem residueChar_reducedNum_split [Fintype F] {a H : ℕ} (ψ : AddChar F ℂ)
    {A₀ A₁ A₂ A₃ : F[X]} (h0 : A₀.Monic) (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic)
    (hp0 : 0 < A₀.natDegree) (hp1 : 0 < A₁.natDegree) (hp2 : 0 < A₂.natDegree) (hp3 : 0 < A₃.natDegree)
    (θ r₀ r₁ r₂ r₃ : F[X]) :
    let D' := lcm4 A₀ A₁ A₂ A₃
    residueChar F ψ D' (X ^ (a - H) * θ * reducedNum A₀ A₁ A₂ A₃ r₀ r₁ r₂ r₃) =
      residueChar F ψ A₀ (X ^ (a - H) * θ * r₀) *
      residueChar F ψ A₁ (X ^ (a - H) * θ * r₁) *
      residueChar F ψ A₂ (-(X ^ (a - H) * θ * r₂)) *
      residueChar F ψ A₃ (-(X ^ (a - H) * θ * r₃)) := by
  dsimp only
  set D' := lcm4 A₀ A₁ A₂ A₃
  obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all h0.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero
  have hDm : D'.Monic := lcm4_monic h0.ne_zero h1.ne_zero h2.ne_zero h3.ne_zero
  have hrow : ∀ {A : F[X]}, A.Monic → 0 < A.natDegree → A ∣ D' → ∀ (P : F[X]),
      residueChar F ψ D' (P * (D' / A)) = residueChar F ψ A P := fun {A} hAm hAp hAD P => by
    have hmul := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
    have hQm : (D' / A).Monic := hAm.of_mul_monic_left (hmul.symm ▸ hDm)
    unfold residueChar
    congr 1
    have hEq : D' = (D' / A) * A := by rw [mul_comm]; exact hmul.symm
    rw [show P * (D' / A) = (D' / A) * P by ring]
    conv_lhs => arg 2; rw [hEq]
    exact residueCoeff_mul_left hQm hAm hAp P
  have hsum : X ^ (a - H) * θ * reducedNum A₀ A₁ A₂ A₃ r₀ r₁ r₂ r₃ =
      (X ^ (a - H) * θ * r₀) * (D' / A₀) +
      (X ^ (a - H) * θ * r₁) * (D' / A₁) +
      (-(X ^ (a - H) * θ * r₂)) * (D' / A₂) +
      (-(X ^ (a - H) * θ * r₃)) * (D' / A₃) := by unfold reducedNum; ring
  rw [hsum, residueChar_add, residueChar_add, residueChar_add,
    hrow h0 hp0 d0, hrow h1 hp1 d1, hrow h2 hp2 d2, hrow h3 hp3 d3]




set_option maxHeartbeats 800000 in
private theorem q_ndvd_B_term_eq [Fintype F]
    {a H g u₁ u₂ u₃ u₄ s₁ s₂ s₃ s₄ f₀ ℓ J : ℕ}
    (hHa : H ≤ a)
    (hu1 : u₁ < H) (hu2 : u₂ < H) (hu3 : u₃ < H) (hu4 : u₄ < H)
    (hs1 : s₁ ≤ a - u₁) (hs2 : s₂ ≤ a - u₂) (hs3 : s₃ ≤ a - u₃) (hs4 : s₄ ≤ a - u₄)
    (hdD_pos : J ≤ (4 * a - g - (u₁ + u₂ + u₃ + u₄)) + H - a)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : M F a → ℂ)
    {F₀ Q : F[X]} (hF₀m : F₀.Monic) (hF₀d : F₀.natDegree = f₀) (hQm : Q.Monic) (hQd : Q.natDegree = ℓ)
    {U₀ U₁ U₂ U₃ g₀ g₁ g₂ g₃ : F[X]}
    (hU0m : U₀.Monic) (hU1m : U₁.Monic) (hU2m : U₂.Monic) (hU3m : U₃.Monic)
    (hU0d : U₀.natDegree = u₁) (hU1d : U₁.natDegree = u₂) (hU2d : U₂.natDegree = u₃) (hU3d : U₃.natDegree = u₄)
    (hg0m : g₀.Monic) (hg1m : g₁.Monic) (hg2m : g₂.Monic) (hg3m : g₃.Monic)
    (hg0d : g₀.natDegree = s₁) (hg1d : g₁.natDegree = s₂) (hg2d : g₂.natDegree = s₃) (hg3d : g₃.natDegree = s₄)
    (hGlcm_deg : (lcm4 g₀ g₁ g₂ g₃).natDegree = (s₁ + s₂ + s₃ + s₄) - g)
    (hg_le_S0 : g ≤ s₁ + s₂ + s₃ + s₄)
    {B₀ : M F (a - u₁ - s₁)} {B₁ : M F (a - u₂ - s₂)}
    {B₂ : M F (a - u₃ - s₃)} {B₃ : M F (a - u₄ - s₄)}
    (hB12 : IsCoprime B₀.val B₁.val) (hB13 : IsCoprime B₀.val B₂.val) (hB14 : IsCoprime B₀.val B₃.val)
    (hB23 : IsCoprime B₁.val B₂.val) (hB24 : IsCoprime B₁.val B₃.val) (hB34 : IsCoprime B₂.val B₃.val)
    (hBc0 : IsCoprime B₀.val (g₀ * g₁ * g₂ * g₃)) (hBc1 : IsCoprime B₁.val (g₀ * g₁ * g₂ * g₃))
    (hBc2 : IsCoprime B₂.val (g₀ * g₁ * g₂ * g₃)) (hBc3 : IsCoprime B₃.val (g₀ * g₁ * g₂ * g₃))
    (hBL0 : IsCoprime B₀.val (F₀ * Q)) (hBL1 : IsCoprime B₁.val (F₀ * Q))
    (hBL2 : IsCoprime B₂.val (F₀ * Q)) (hBL3 : IsCoprime B₃.val (F₀ * Q)) :
    let G_lcm := lcm4 g₀ g₁ g₂ g₃
    let L := F₀ * Q
    let dD' := 4 * a - g - (u₁ + u₂ + u₃ + u₄)
    let S_Y := (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q)
    let GoodR4 := (Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter fun r =>
      r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
    let A₀_M : M F a := ⟨U₀ * g₀ * B₀.val, (hU0m.mul hg0m).mul B₀.2.1, by
      rw [(hU0m.mul hg0m).natDegree_mul B₀.2.1, hU0m.natDegree_mul hg0m, hU0d, hg0d, B₀.2.2]; omega⟩
    let A₁_M : M F a := ⟨U₁ * g₁ * B₁.val, (hU1m.mul hg1m).mul B₁.2.1, by
      rw [(hU1m.mul hg1m).natDegree_mul B₁.2.1, hU1m.natDegree_mul hg1m, hU1d, hg1d, B₁.2.2]; omega⟩
    let A₂_M : M F a := ⟨U₂ * g₂ * B₂.val, (hU2m.mul hg2m).mul B₂.2.1, by
      rw [(hU2m.mul hg2m).natDegree_mul B₂.2.1, hU2m.natDegree_mul hg2m, hU2d, hg2d, B₂.2.2]; omega⟩
    let A₃_M : M F a := ⟨U₃ * g₃ * B₃.val, (hU3m.mul hg3m).mul B₃.2.1, by
      rw [(hU3m.mul hg3m).natDegree_mul B₃.2.1, hU3m.natDegree_mul hg3m, hU3d, hg3d, B₃.2.2]; omega⟩
    let liftR {uν : ℕ} (Uν : F[X]) (hUm : Uν.Monic) (hUd : Uν.natDegree = uν) (huν : uν < H) (r : V F (H - uν)) : V F H :=
      ⟨Uν * r.val, Polynomial.mem_degreeLT.mpr (by
        by_cases hz : r.val = 0
        · simp [hz]
        · have hlt : r.val.natDegree < H - uν := by
            have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
          rw [degree_eq_natDegree (mul_ne_zero hUm.ne_zero hz), natDegree_mul hUm.ne_zero hz, hUd, Nat.cast_lt]; omega)⟩
    (∑ r ∈ GoodR4,
      let X' := reducedNum (g₀ * B₀.val) (g₁ * B₁.val) (g₂ * B₂.val) (g₃ * B₃.val)
        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
        refl4Coeff ψ α
          (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
          (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) *
        (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
          ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
            (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
      else 0) =
    ((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹ *
      ∑ θ : V F J, ∑ Y ∈ S_Y,
        (α A₀_M * ∑ r ∈ (Finset.univ : Finset (V F (H - u₁))).filter (fun r => r.val ≠ 0),
            ψ (-(r.val.coeff (H - u₁ - 1))) *
            residueChar F ψ L ((G_lcm / g₀) * Y.val * r.val * modInv B₀.val L) *
            residueChar F ψ (g₀ * B₀.val) (X ^ (a - H) * θ.val * r.val)) *
        (α A₁_M * ∑ r ∈ (Finset.univ : Finset (V F (H - u₂))).filter (fun r => r.val ≠ 0),
            ψ (-(r.val.coeff (H - u₂ - 1))) *
            residueChar F ψ L ((G_lcm / g₁) * Y.val * r.val * modInv B₁.val L) *
            residueChar F ψ (g₁ * B₁.val) (X ^ (a - H) * θ.val * r.val)) *
        (conj (α A₂_M) * ∑ r ∈ (Finset.univ : Finset (V F (H - u₃))).filter (fun r => r.val ≠ 0),
            ψ (-(r.val.coeff (H - u₃ - 1))) *
            residueChar F ψ L ((G_lcm / g₂) * Y.val * r.val * modInv B₂.val L) *
            residueChar F ψ (g₂ * B₂.val) (X ^ (a - H) * θ.val * r.val)) *
        (conj (α A₃_M) * ∑ r ∈ (Finset.univ : Finset (V F (H - u₄))).filter (fun r => r.val ≠ 0),
            ψ (-(r.val.coeff (H - u₄ - 1))) *
            residueChar F ψ L ((G_lcm / g₃) * Y.val * r.val * modInv B₃.val L) *
            residueChar F ψ (g₃ * B₃.val) (X ^ (a - H) * θ.val * r.val)) := by
  classical
  dsimp only
  set G_lcm := lcm4 g₀ g₁ g₂ g₃
  set L := F₀ * Q
  set dD' := 4 * a - g - (u₁ + u₂ + u₃ + u₄)
  set A'₀ := g₀ * B₀.val; set A'₁ := g₁ * B₁.val
  set A'₂ := g₂ * B₂.val; set A'₃ := g₃ * B₃.val
  set D' := lcm4 A'₀ A'₁ A'₂ A'₃
  let A₀_M : M F a := ⟨U₀ * g₀ * B₀.val, (hU0m.mul hg0m).mul B₀.2.1, by
    rw [(hU0m.mul hg0m).natDegree_mul B₀.2.1, hU0m.natDegree_mul hg0m, hU0d, hg0d, B₀.2.2]; omega⟩
  let A₁_M : M F a := ⟨U₁ * g₁ * B₁.val, (hU1m.mul hg1m).mul B₁.2.1, by
    rw [(hU1m.mul hg1m).natDegree_mul B₁.2.1, hU1m.natDegree_mul hg1m, hU1d, hg1d, B₁.2.2]; omega⟩
  let A₂_M : M F a := ⟨U₂ * g₂ * B₂.val, (hU2m.mul hg2m).mul B₂.2.1, by
    rw [(hU2m.mul hg2m).natDegree_mul B₂.2.1, hU2m.natDegree_mul hg2m, hU2d, hg2d, B₂.2.2]; omega⟩
  let A₃_M : M F a := ⟨U₃ * g₃ * B₃.val, (hU3m.mul hg3m).mul B₃.2.1, by
    rw [(hU3m.mul hg3m).natDegree_mul B₃.2.1, hU3m.natDegree_mul hg3m, hU3d, hg3d, B₃.2.2]; omega⟩
  let S_Y := (Finset.univ : Finset (V F L.natDegree)).filter fun Y => IsCoprime Y.val Q
  let R0 := (Finset.univ : Finset (V F (H - u₁))).filter fun r => r.val ≠ 0
  let R1 := (Finset.univ : Finset (V F (H - u₂))).filter fun r => r.val ≠ 0
  let R2 := (Finset.univ : Finset (V F (H - u₃))).filter fun r => r.val ≠ 0
  let R3 := (Finset.univ : Finset (V F (H - u₄))).filter fun r => r.val ≠ 0
  have hqC_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLm : L.Monic := hF₀m.mul hQm
  have hLd : L.natDegree = f₀ + ℓ := by rw [hF₀m.natDegree_mul hQm, hF₀d, hQd]
  have hGm : G_lcm.Monic := lcm4_monic hg0m.ne_zero hg1m.ne_zero hg2m.ne_zero hg3m.ne_zero
  have hD'_eq : D' = G_lcm * B₀.val * B₁.val * B₂.val * B₃.val :=
    lcm4_smooth_coprime_eq hg0m hg1m hg2m hg3m B₀.2.1 B₁.2.1 B₂.2.1 B₃.2.1
      hB12 hB13 hB14 hB23 hB24 hB34 hBc0 hBc1 hBc2 hBc3
  have hA'm0 : A'₀.Monic := hg0m.mul B₀.2.1
  have hA'm1 : A'₁.Monic := hg1m.mul B₁.2.1
  have hA'm2 : A'₂.Monic := hg2m.mul B₂.2.1
  have hA'm3 : A'₃.Monic := hg3m.mul B₃.2.1
  have hA'd0 : A'₀.natDegree = a - u₁ := by rw [hg0m.natDegree_mul B₀.2.1, hg0d, B₀.2.2]; omega
  have hA'd1 : A'₁.natDegree = a - u₂ := by rw [hg1m.natDegree_mul B₁.2.1, hg1d, B₁.2.2]; omega
  have hA'd2 : A'₂.natDegree = a - u₃ := by rw [hg2m.natDegree_mul B₂.2.1, hg2d, B₂.2.2]; omega
  have hA'd3 : A'₃.natDegree = a - u₄ := by rw [hg3m.natDegree_mul B₃.2.1, hg3d, B₃.2.2]; omega
  have hDm : D'.Monic := lcm4_monic hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
  have hDd : D'.natDegree = dD' := by
    rw [hD'_eq, ((((hGm.mul B₀.2.1).mul B₁.2.1).mul B₂.2.1).natDegree_mul B₃.2.1),
      (((hGm.mul B₀.2.1).mul B₁.2.1).natDegree_mul B₂.2.1),
      ((hGm.mul B₀.2.1).natDegree_mul B₁.2.1), hGm.natDegree_mul B₀.2.1,
      hGlcm_deg, B₀.2.2, B₁.2.2, B₂.2.2, B₃.2.2]
    omega
  obtain ⟨dg0, dg1, dg2, dg3⟩ := dvd_lcm4_all hg0m.ne_zero hg1m.ne_zero hg2m.ne_zero hg3m.ne_zero
  obtain ⟨dA0, dA1, dA2, dA3⟩ := dvd_lcm4_all hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
  have hq0 : D' / A'₀ = (G_lcm / g₀) * (B₁.val * B₂.val * B₃.val) := mul_left_cancel₀ hA'm0.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hA'm0.ne_zero dA0, show lcm4 A'₀ A'₁ A'₂ A'₃ = D' from rfl, hD'_eq]
    have := EuclideanDomain.mul_div_cancel' hg0m.ne_zero dg0
    dsimp only [A'₀]; linear_combination -B₀.val * B₁.val * B₂.val * B₃.val * this)
  have hq1 : D' / A'₁ = (G_lcm / g₁) * (B₀.val * B₂.val * B₃.val) := mul_left_cancel₀ hA'm1.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hA'm1.ne_zero dA1, show lcm4 A'₀ A'₁ A'₂ A'₃ = D' from rfl, hD'_eq]
    have := EuclideanDomain.mul_div_cancel' hg1m.ne_zero dg1
    dsimp only [A'₁]; linear_combination -B₀.val * B₁.val * B₂.val * B₃.val * this)
  have hq2 : D' / A'₂ = (G_lcm / g₂) * (B₀.val * B₁.val * B₃.val) := mul_left_cancel₀ hA'm2.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hA'm2.ne_zero dA2, show lcm4 A'₀ A'₁ A'₂ A'₃ = D' from rfl, hD'_eq]
    have := EuclideanDomain.mul_div_cancel' hg2m.ne_zero dg2
    dsimp only [A'₂]; linear_combination -B₀.val * B₁.val * B₂.val * B₃.val * this)
  have hq3 : D' / A'₃ = (G_lcm / g₃) * (B₀.val * B₁.val * B₂.val) := mul_left_cancel₀ hA'm3.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hA'm3.ne_zero dA3, show lcm4 A'₀ A'₁ A'₂ A'₃ = D' from rfl, hD'_eq]
    have := EuclideanDomain.mul_div_cancel' hg3m.ne_zero dg3
    dsimp only [A'₃]; linear_combination -B₀.val * B₁.val * B₂.val * B₃.val * this)
  have hterm_deg : ∀ {Aν rν : F[X]} {uν : ℕ}, Aν.Monic → Aν.natDegree = a - uν → Aν ∣ D' →
      rν ∈ V F (H - uν) → uν < H → rν * (D' / Aν) ∈ V F (dD' + H - a) := by
    intro Aν rν uν hAm hAd hAD hr huν
    by_cases hz : rν = 0
    · simp [hz]
    · have hmul := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
      have hQm : (D' / Aν).Monic := hAm.of_mul_monic_left (hmul.symm ▸ hDm)
      have hqd : (D' / Aν).natDegree = dD' - (a - uν) := by
        have hd := congrArg natDegree hmul; rw [hAm.natDegree_mul hQm, hAd, hDd] at hd; omega
      have hrl : rν.natDegree < H - uν := by
        have := Polynomial.mem_degreeLT.mp hr; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
      have hA_le : a - uν ≤ dD' := by rw [← hAd, ← hDd]; exact natDegree_le_of_dvd hAD hDm.ne_zero
      refine Polynomial.mem_degreeLT.mpr ?_
      rw [degree_eq_natDegree (mul_ne_zero hz hQm.ne_zero), natDegree_mul hz hQm.ne_zero, hqd, Nat.cast_lt]
      omega
  have hBprod_L : IsCoprime (B₀.val * B₁.val * B₂.val * B₃.val) L :=
    ((hBL0.mul_left hBL1).mul_left hBL2).mul_left hBL3
  -- Rewrite every `(r0, r1, r2, r3)` summand as an average over `(θ, Y)`.
  let liftR {uν : ℕ} (Uν : F[X]) (hUm : Uν.Monic) (hUd : Uν.natDegree = uν) (huν : uν < H) (r : V F (H - uν)) : V F H :=
    ⟨Uν * r.val, Polynomial.mem_degreeLT.mpr (by
      by_cases hz : r.val = 0
      · simp [hz]
      · have hlt : r.val.natDegree < H - uν := by
          have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
        rw [degree_eq_natDegree (mul_ne_zero hUm.ne_zero hz), natDegree_mul hUm.ne_zero hz, hUd, Nat.cast_lt]; omega)⟩
  have hsum_eq : ∀ (r : V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄)),
      r.1.val ≠ 0 → r.2.1.val ≠ 0 → r.2.2.1.val ≠ 0 → r.2.2.2.val ≠ 0 →
      let X' := reducedNum A'₀ A'₁ A'₂ A'₃ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      (if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
        refl4Coeff ψ α
          (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
          (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) *
        (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
          ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
            (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
      else 0) =
      ((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹ *
        ∑ θ : V F J, ∑ Y ∈ S_Y,
          (α A₀_M * (ψ (-(r.1.val.coeff (H - u₁ - 1))) *
            residueChar F ψ L ((G_lcm / g₀) * Y.val * r.1.val * modInv B₀.val L) *
            residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.1.val))) *
          (α A₁_M * (ψ (-(r.2.1.val.coeff (H - u₂ - 1))) *
            residueChar F ψ L ((G_lcm / g₁) * Y.val * r.2.1.val * modInv B₁.val L) *
            residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.2.1.val))) *
          (conj (α A₂_M) * (conj (ψ (-(r.2.2.1.val.coeff (H - u₃ - 1)))) *
            residueChar F ψ L (-((G_lcm / g₂) * Y.val * r.2.2.1.val * modInv B₂.val L)) *
            residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r.2.2.1.val)))) *
          (conj (α A₃_M) * (conj (ψ (-(r.2.2.2.val.coeff (H - u₄ - 1)))) *
            residueChar F ψ L (-((G_lcm / g₃) * Y.val * r.2.2.2.val * modInv B₃.val L)) *
            residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r.2.2.2.val)))) := fun r hr0 hr1 hr2 hr3 => by
    dsimp only
    set X' := reducedNum A'₀ A'₁ A'₂ A'₃ r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
    have hX'V : X' ∈ V F (dD' + H - a) := by
      unfold X' reducedNum
      exact (V F _).sub_mem ((V F _).sub_mem
        ((V F _).add_mem (hterm_deg hA'm0 hA'd0 dA0 r.1.2 hu1) (hterm_deg hA'm1 hA'd1 dA1 r.2.1.2 hu2))
        (hterm_deg hA'm2 hA'd2 dA2 r.2.2.1.2 hu3))
        (hterm_deg hA'm3 hA'd3 dA3 r.2.2.2.2 hu4)
    have hθ := sum_V_theta_eq_ite hHa hdD_pos hψ hDm hDd hX'V
    have hF0Q := ortho_F0_Q ψ hψ hF₀m hQm X'
    rw [hQd, hLd] at hF0Q
    have hprod_ind :
        (if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
            ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
              (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
         else 0) =
        ((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹ *
          ∑ θ : V F J, ∑ W ∈ S_Y,
            residueChar F ψ D' (X ^ (a - H) * θ.val * X') * residueChar F ψ L (W.val * X') := by
      have h1 : (∑ θ : V F J, ∑ W ∈ S_Y, residueChar F ψ D' (X ^ (a - H) * θ.val * X') * residueChar F ψ L (W.val * X')) =
          (∑ θ : V F J, residueChar F ψ D' (X ^ (a - H) * θ.val * X')) *
          (∑ W ∈ S_Y, residueChar F ψ L (W.val * X')) := (Finset.sum_mul_sum _ _ _ _).symm
      rw [h1, hθ]
      have h2 : ((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * (∑ W ∈ S_Y, residueChar F ψ L (W.val * X')) =
          if F₀ ∣ X' then
            ((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
              ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree
          else 0 := by
        have hcast_sum : ∀ (d : ℕ) (hd : (F₀ * Q).natDegree = d),
            (∑ W ∈ (Finset.univ : Finset (V F (F₀ * Q).natDegree)).filter (fun W => IsCoprime W.val Q),
              residueChar F ψ (F₀ * Q) (W.val * X')) =
            ∑ W ∈ (Finset.univ : Finset (V F d)).filter (fun W => IsCoprime W.val Q),
              residueChar F ψ (F₀ * Q) (W.val * X') := fun d hd => by subst hd; rfl
        have := hF0Q.symm
        rw [← hcast_sum (f₀ + ℓ) (by rw [← hLd])] at this
        exact this
      calc _ = (if X' ∈ V F (dD' + H - a - J) then (1 : ℂ) else 0) *
              (if F₀ ∣ X' then
                ((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                    (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree
               else 0) := by
              by_cases hA : X' ∈ V F (dD' + H - a - J) <;> by_cases hB : F₀ ∣ X' <;> simp [hA, hB]
        _ = (((Fintype.card F : ℂ) ^ J)⁻¹ * (if X' ∈ V F (dD' + H - a - J) then (Fintype.card F : ℂ) ^ J else 0)) *
              (((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * (∑ W ∈ S_Y, residueChar F ψ L (W.val * X'))) := by
              rw [h2]; congr 1; by_cases hA : X' ∈ V F (dD' + H - a - J) <;> simp [hA]
        _ = _ := by ring
    have hcoeff : refl4Coeff ψ α
          (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
          (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) =
        α A₀_M * α A₁_M * conj (α A₂_M) * conj (α A₃_M) *
        (ψ (-(r.1.val.coeff (H - u₁ - 1))) * ψ (-(r.2.1.val.coeff (H - u₂ - 1))) *
         conj (ψ (-(r.2.2.1.val.coeff (H - u₃ - 1)))) * conj (ψ (-(r.2.2.2.val.coeff (H - u₄ - 1))))) := by
      unfold refl4Coeff reflCoeff
      dsimp only [liftR]
      rw [ite_eq_right (show liftR U₀ hU0m hU0d hu1 r.1 ≠ 0 from fun hz => mul_ne_zero hU0m.ne_zero hr0 (congrArg Subtype.val hz)),
        ite_eq_right (show liftR U₁ hU1m hU1d hu2 r.2.1 ≠ 0 from fun hz => mul_ne_zero hU1m.ne_zero hr1 (congrArg Subtype.val hz)),
        ite_eq_right (show liftR U₂ hU2m hU2d hu3 r.2.2.1 ≠ 0 from fun hz => mul_ne_zero hU2m.ne_zero hr2 (congrArg Subtype.val hz)),
        ite_eq_right (show liftR U₃ hU3m hU3d hu4 r.2.2.2 ≠ 0 from fun hz => mul_ne_zero hU3m.ne_zero hr3 (congrArg Subtype.val hz)),
        coeff_mul_monic_top hU0m hU0d hu1 r.1.2, coeff_mul_monic_top hU1m hU1d hu2 r.2.1.2,
        coeff_mul_monic_top hU2m hU2d hu3 r.2.2.1.2, coeff_mul_monic_top hU3m hU3d hu4 r.2.2.2.2,
        map_mul, map_mul]
      ring
    have hmul_if :
        (if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
          refl4Coeff ψ α
            (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
            (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) *
          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
            ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
              (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree) else 0) =
        refl4Coeff ψ α
          (A₀_M, liftR U₀ hU0m hU0d hu1 r.1) (A₁_M, liftR U₁ hU1m hU1d hu2 r.2.1)
          (A₂_M, liftR U₂ hU2m hU2d hu3 r.2.2.1) (A₃_M, liftR U₃ hU3m hU3d hu4 r.2.2.2) *
        (if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
            ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
              (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree) else 0) := by
      split_ifs <;> simp
    rw [hmul_if, hprod_ind, hcoeff]
    have hswap : ∀ θ : V F J,
        (∑ W ∈ S_Y, residueChar F ψ D' (X ^ (a - H) * θ.val * X') * residueChar F ψ L (W.val * X')) =
        ∑ Y ∈ S_Y,
          (residueChar F ψ L ((G_lcm / g₀) * Y.val * r.1.val * modInv B₀.val L) *
           residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.1.val)) *
          (residueChar F ψ L ((G_lcm / g₁) * Y.val * r.2.1.val * modInv B₁.val L) *
           residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.2.1.val)) *
          (residueChar F ψ L (-((G_lcm / g₂) * Y.val * r.2.2.1.val * modInv B₂.val L)) *
           residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r.2.2.1.val))) *
          (residueChar F ψ L (-((G_lcm / g₃) * Y.val * r.2.2.2.val * modInv B₃.val L)) *
           residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r.2.2.2.val))) := fun θ => by
      have hDsplit := residueChar_reducedNum_split (a := a) (H := H) ψ hA'm0 hA'm1 hA'm2 hA'm3
        (by omega) (by omega) (by omega) (by omega) θ.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      have hLbij := sum_V_coprime_mul_bij hLm (dvd_mul_left Q F₀) hBprod_L
        (fun Y =>
          (residueChar F ψ L ((G_lcm / g₀) * Y.val * r.1.val * modInv B₀.val L) *
           residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.1.val)) *
          (residueChar F ψ L ((G_lcm / g₁) * Y.val * r.2.1.val * modInv B₁.val L) *
           residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.2.1.val)) *
          (residueChar F ψ L (-((G_lcm / g₂) * Y.val * r.2.2.1.val * modInv B₂.val L)) *
           residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r.2.2.1.val))) *
          (residueChar F ψ L (-((G_lcm / g₃) * Y.val * r.2.2.2.val * modInv B₃.val L)) *
           residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r.2.2.2.val))))
      refine (Finset.sum_congr rfl fun W _ => ?_).trans hLbij
      have hLsplit : residueChar F ψ L (W.val * X') =
          residueChar F ψ L ((G_lcm / g₀) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.1.val * modInv B₀.val L) *
          residueChar F ψ L ((G_lcm / g₁) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.1.val * modInv B₁.val L) *
          residueChar F ψ L (-((G_lcm / g₂) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.2.1.val * modInv B₂.val L)) *
          residueChar F ψ L (-((G_lcm / g₃) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.2.2.val * modInv B₃.val L)) := by
        have h0 := residueChar_mod_mul_inv ψ (L := L) (B := B₀.val) (Brest := B₁.val * B₂.val * B₃.val) (W := W.val) (c := G_lcm / g₀) (r := r.1.val) hLm hBL0
        have h1 := residueChar_mod_mul_inv ψ (L := L) (B := B₁.val) (Brest := B₀.val * B₂.val * B₃.val) (W := W.val) (c := G_lcm / g₁) (r := r.2.1.val) hLm hBL1
        have h2 := residueChar_mod_mul_inv ψ (L := L) (B := B₂.val) (Brest := B₀.val * B₁.val * B₃.val) (W := W.val) (c := G_lcm / g₂) (r := -r.2.2.1.val) hLm hBL2
        have h3 := residueChar_mod_mul_inv ψ (L := L) (B := B₃.val) (Brest := B₀.val * B₁.val * B₂.val) (W := W.val) (c := G_lcm / g₃) (r := -r.2.2.2.val) hLm hBL3
        have hXeq : W.val * X' =
            W.val * ((G_lcm / g₀) * r.1.val * (B₁.val * B₂.val * B₃.val)) +
            W.val * ((G_lcm / g₁) * r.2.1.val * (B₀.val * B₂.val * B₃.val)) +
            W.val * ((G_lcm / g₂) * (-r.2.2.1.val) * (B₀.val * B₁.val * B₃.val)) +
            W.val * ((G_lcm / g₃) * (-r.2.2.2.val) * (B₀.val * B₁.val * B₂.val)) := by
          unfold X' reducedNum; dsimp only; rw [hq0, hq1, hq2, hq3]; ring
        rw [hXeq, residueChar_add, residueChar_add, residueChar_add, h0, h1, h2, h3]
        have hp0 : B₀.val * (B₁.val * B₂.val * B₃.val) = B₀.val * B₁.val * B₂.val * B₃.val := by ring
        have hp1 : B₁.val * (B₀.val * B₂.val * B₃.val) = B₀.val * B₁.val * B₂.val * B₃.val := by ring
        have hp2 : B₂.val * (B₀.val * B₁.val * B₃.val) = B₀.val * B₁.val * B₂.val * B₃.val := by ring
        have hp3 : B₃.val * (B₀.val * B₁.val * B₂.val) = B₀.val * B₁.val * B₂.val * B₃.val := by ring
        have hn2 : (G_lcm / g₂) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * (-r.2.2.1.val) * modInv B₂.val L =
            -((G_lcm / g₂) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.2.1.val * modInv B₂.val L) := by ring
        have hn3 : (G_lcm / g₃) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * (-r.2.2.2.val) * modInv B₃.val L =
            -((G_lcm / g₃) * ((W.val * (B₀.val * B₁.val * B₂.val * B₃.val)) %ₘ L) * r.2.2.2.val * modInv B₃.val L) := by ring
        rw [hp0, hp1, hp2, hp3, hn2, hn3]
      rw [hLsplit, hDsplit]; ring
    simp_rw [hswap]
    set P : ℂ := α A₀_M * α A₁_M * conj (α A₂_M) * conj (α A₃_M) *
      (ψ (-(r.1.val.coeff (H - u₁ - 1))) * ψ (-(r.2.1.val.coeff (H - u₂ - 1))) *
       conj (ψ (-(r.2.2.1.val.coeff (H - u₃ - 1)))) * conj (ψ (-(r.2.2.2.val.coeff (H - u₄ - 1)))))
    have hpull : ∀ (c₁ c₂ s : ℂ), P * (c₁ * c₂ * s) = c₁ * c₂ * (P * s) := fun _ _ _ => by ring
    rw [hpull]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => by dsimp only [P]; ring
  -- Now swap `∑ r` inside `∑ θ, ∑ Y`, factor as product of 4 sums, and apply `sum_V_ne_zero_conj_eq` on rows 2 and 3!
  have hsum_swap :
      (∑ r ∈ (Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter
        (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0),
        ∑ θ : V F J, ∑ Y ∈ S_Y,
          (α A₀_M * (ψ (-(r.1.val.coeff (H - u₁ - 1))) *
            residueChar F ψ L ((G_lcm / g₀) * Y.val * r.1.val * modInv B₀.val L) *
            residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.1.val))) *
          (α A₁_M * (ψ (-(r.2.1.val.coeff (H - u₂ - 1))) *
            residueChar F ψ L ((G_lcm / g₁) * Y.val * r.2.1.val * modInv B₁.val L) *
            residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.2.1.val))) *
          (conj (α A₂_M) * (conj (ψ (-(r.2.2.1.val.coeff (H - u₃ - 1)))) *
            residueChar F ψ L (-((G_lcm / g₂) * Y.val * r.2.2.1.val * modInv B₂.val L)) *
            residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r.2.2.1.val)))) *
          (conj (α A₃_M) * (conj (ψ (-(r.2.2.2.val.coeff (H - u₄ - 1)))) *
            residueChar F ψ L (-((G_lcm / g₃) * Y.val * r.2.2.2.val * modInv B₃.val L)) *
            residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r.2.2.2.val))))) =
      ∑ θ : V F J, ∑ Y ∈ S_Y,
        (α A₀_M * ∑ r ∈ R0, ψ (-(r.val.coeff (H - u₁ - 1))) * residueChar F ψ L ((G_lcm / g₀) * Y.val * r.val * modInv B₀.val L) * residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r.val)) *
        (α A₁_M * ∑ r ∈ R1, ψ (-(r.val.coeff (H - u₂ - 1))) * residueChar F ψ L ((G_lcm / g₁) * Y.val * r.val * modInv B₁.val L) * residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r.val)) *
        (conj (α A₂_M) * ∑ r ∈ R2, ψ (-(r.val.coeff (H - u₃ - 1))) * residueChar F ψ L ((G_lcm / g₂) * Y.val * r.val * modInv B₂.val L) * residueChar F ψ A'₂ (X ^ (a - H) * θ.val * r.val)) *
        (conj (α A₃_M) * ∑ r ∈ R3, ψ (-(r.val.coeff (H - u₄ - 1))) * residueChar F ψ L ((G_lcm / g₃) * Y.val * r.val * modInv B₃.val L) * residueChar F ψ A'₃ (X ^ (a - H) * θ.val * r.val)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hprod_eq : (Finset.univ : Finset (V F (H - u₁) × V F (H - u₂) × V F (H - u₃) × V F (H - u₄))).filter
        (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0) =
        R0 ×ˢ (R1 ×ˢ (R2 ×ˢ R3)) := by
      ext ⟨r0, r1, r2, r3⟩; simp [R0, R1, R2, R3]
    rw [hprod_eq, Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hconj2 := sum_V_ne_zero_conj_eq (h := H - u₃) (a := a) (H := H) ψ g₂ B₂.val L (G_lcm / g₂) θ.val Y.val
    have hconj3 := sum_V_ne_zero_conj_eq (h := H - u₄) (a := a) (H := H) ψ g₃ B₃.val L (G_lcm / g₃) θ.val Y.val
    rw [← hconj2, ← hconj3]
    have hfac4 : ∀ (s₀ : Finset (V F (H - u₁))) (s₁ : Finset (V F (H - u₂)))
        (s₂ : Finset (V F (H - u₃))) (s₃ : Finset (V F (H - u₄)))
        (f₀ : V F (H - u₁) → ℂ) (f₁ : V F (H - u₂) → ℂ) (f₂ : V F (H - u₃) → ℂ) (f₃ : V F (H - u₄) → ℂ),
        (∑ x₀ ∈ s₀, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ x₃ ∈ s₃, f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃) =
          (∑ x₀ ∈ s₀, f₀ x₀) * (∑ x₁ ∈ s₁, f₁ x₁) * (∑ x₂ ∈ s₂, f₂ x₂) * (∑ x₃ ∈ s₃, f₃ x₃) :=
      fun s₀ s₁ s₂ s₃ f₀ f₁ f₂ f₃ => by
        have h1 : ∀ x₀ x₁ x₂, (∑ x₃ ∈ s₃, f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃) =
            f₀ x₀ * f₁ x₁ * f₂ x₂ * ∑ x₃ ∈ s₃, f₃ x₃ := fun _ _ _ => (Finset.mul_sum _ _ _).symm
        simp_rw [h1]
        have h2 : ∀ x₀ x₁, (∑ x₂ ∈ s₂, f₀ x₀ * f₁ x₁ * f₂ x₂ * ∑ x₃ ∈ s₃, f₃ x₃) =
            f₀ x₀ * f₁ x₁ * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃ := fun x₀ x₁ => by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [h2]
        have h3 : ∀ x₀, (∑ x₁ ∈ s₁, f₀ x₀ * f₁ x₁ * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃) =
            f₀ x₀ * (∑ x₁ ∈ s₁, f₁ x₁) * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃ := fun x₀ => by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [h3, ← Finset.sum_mul]
    exact (hfac4 R0 R1 R2 R3
      (fun r0 => α A₀_M * (ψ (-(r0.val.coeff (H - u₁ - 1))) * residueChar F ψ L ((G_lcm / g₀) * Y.val * r0.val * modInv B₀.val L) * residueChar F ψ A'₀ (X ^ (a - H) * θ.val * r0.val)))
      (fun r1 => α A₁_M * (ψ (-(r1.val.coeff (H - u₂ - 1))) * residueChar F ψ L ((G_lcm / g₁) * Y.val * r1.val * modInv B₁.val L) * residueChar F ψ A'₁ (X ^ (a - H) * θ.val * r1.val)))
      (fun r2 => conj (α A₂_M) * (conj (ψ (-(r2.val.coeff (H - u₃ - 1)))) * residueChar F ψ L (-((G_lcm / g₂) * Y.val * r2.val * modInv B₂.val L)) * residueChar F ψ A'₂ (-(X ^ (a - H) * θ.val * r2.val))))
      (fun r3 => conj (α A₃_M) * (conj (ψ (-(r3.val.coeff (H - u₄ - 1)))) * residueChar F ψ L (-((G_lcm / g₃) * Y.val * r3.val * modInv B₃.val L)) * residueChar F ψ A'₃ (-(X ^ (a - H) * θ.val * r3.val))))).trans
      (congrArg₂ (· * ·)
        (congrArg₂ (· * ·)
          (congrArg₂ (· * ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
          (Finset.mul_sum _ _ _).symm)
        (Finset.mul_sum _ _ _).symm)
  rw [Finset.sum_congr rfl fun r hr => by
    have h := (Finset.mem_filter.mp hr).2
    exact hsum_eq r h.1 h.2.1 h.2.2.1 h.2.2.2]
  simp_rw [← Finset.mul_sum]
  rw [hsum_swap]


/-! ### `smoothCount_le_rpow_reflRho` and `q_ndvd_fixed_g_bound` -/

private theorem reflR0_mono {a b : ℕ} (h : a ≤ b) : reflR0 a ≤ reflR0 b := by
  unfold reflR0
  have hlog : Real.log ((a : ℝ) + 2) ≤ Real.log ((b : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
  exact mul_le_mul_of_nonneg_left (max_le_max_left 2 hlog) (by norm_num)

private theorem smoothCount_le_rpow_reflRho {F : Type*} [Field F] [Fintype F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : ℕ) (M : F[X]) (s : ℕ),
      M ≠ 0 → s ≤ a → M.natDegree ≤ 4 * a →
      ((smoothCount (F := F) M s : ℕ) : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ (ε * (a : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  obtain ⟨C₁, hC₁, hρ⟩ := reflRho_inv_pow_le hq1 (show 0 < ε / 2 by linarith)
  obtain ⟨C₂, hC₂, hr0⟩ := reflR0_pow_omega_le (F := F) (show 0 < ε / 8 by linarith)
  refine ⟨max 1 (C₁ * C₂), le_max_left _ _, fun a M s hM hsa hMd => ?_⟩
  have hρb := reflRho_bounds a
  have hρpos : 0 < reflRho a := by linarith [hρb.1]
  have hF := smoothCount_eq_discrete_fourier (F := F) hM s hρpos
  dsimp only at hF
  set K : ℕ := s * (M.natDegree + 1) + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hnorm_eq : ((smoothCount (F := F) M s : ℕ) : ℝ) =
      ‖((smoothCount (F := F) M s : ℕ) : ℂ)‖ := by simp
  rw [hnorm_eq, hF, norm_mul, norm_inv, Complex.norm_natCast]
  have hm_le : ∀ m : Fin K,
      ‖((reflRho a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ)))⁻¹ ^ s *
          ∏ π ∈ AsymmetricRough.factorSet M,
            ∑ e ∈ range (s + 1),
              ((reflRho a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))) ^
                (e * π.natDegree)‖ ≤
        C₁ * C₂ * q ^ (ε * (a : ℝ)) := fun m => by
    set zm : ℂ := (reflRho a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))
    have hzm_norm : ‖zm‖ = reflRho a := by
      dsimp only [zm]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
      have he : ‖Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ))‖ = 1 := by
        rw [show (2 * Real.pi * Complex.I * (m.val : ℂ) / (K : ℂ) : ℂ) =
          ((2 * Real.pi * (m.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [he, mul_one]
    rw [norm_mul, norm_pow, norm_inv, hzm_norm, norm_prod]
    have h1 : (reflRho a)⁻¹ ^ s ≤ C₁ * q ^ ((ε / 2) * (a : ℝ)) := hρ a s hsa
    have h2 : (∏ π ∈ AsymmetricRough.factorSet M,
          ‖∑ e ∈ range (s + 1), zm ^ (e * π.natDegree)‖) ≤
        reflR0 (4 * a) ^ (AsymmetricRough.factorSet M).card := by
      calc (∏ π ∈ AsymmetricRough.factorSet M, ‖∑ e ∈ range (s + 1), zm ^ (e * π.natDegree)‖)
          ≤ ∏ _π ∈ AsymmetricRough.factorSet M, reflR0 (4 * a) := by
            gcongr with π hπ
            have hpi := ((AsymmetricRough.mem_factorSet hM).mp hπ).1
            have hb := norm_geom_trunc_reflRho_le (a := a) (i := s) hpi.natDegree_pos hzm_norm.le
            have hr0_pos : 0 ≤ reflR0 a := by
              unfold reflR0; have := le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2)); linarith
            exact hb.trans (by linarith [reflR0_mono (by omega : a ≤ 4 * a)])
        _ = reflR0 (4 * a) ^ (AsymmetricRough.factorSet M).card := Finset.prod_const _
    have h3 : reflR0 (4 * a) ^ (AsymmetricRough.factorSet M).card ≤ C₂ * q ^ ((ε / 2) * (a : ℝ)) := by
      have hb := hr0 (4 * a) M hM hMd
      refine hb.trans_eq ?_
      dsimp only [q]; congr 2; push_cast; ring
    calc (reflRho a)⁻¹ ^ s * ∏ π ∈ AsymmetricRough.factorSet M, _
        ≤ (C₁ * q ^ ((ε / 2) * (a : ℝ))) * (C₂ * q ^ ((ε / 2) * (a : ℝ))) :=
          mul_le_mul h1 (h2.trans h3) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * (q ^ ((ε / 2) * (a : ℝ)) * q ^ ((ε / 2) * (a : ℝ))) := by ring
      _ = C₁ * C₂ * q ^ (ε * (a : ℝ)) := by
          rw [← Real.rpow_add hq0]; congr 2; ring
  calc (K : ℝ)⁻¹ * ‖∑ m : Fin K, _‖
      ≤ (K : ℝ)⁻¹ * ∑ m : Fin K, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (K : ℝ)⁻¹ * ∑ _m : Fin K, (C₁ * C₂ * q ^ (ε * (a : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hm_le m) (by positivity)
    _ = C₁ * C₂ * q ^ (ε * (a : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
    _ ≤ max 1 (C₁ * C₂) * q ^ (ε * (a : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

set_option maxHeartbeats 800000 in
private theorem q_ndvd_fixed_g_bound [Fintype F]
    {a H τ j i g v₀ f₀ ℓ J : ℕ}
    (hHa : H ≤ a) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (hj : j < τ) (_hi_le_a : i ≤ a) (hvg : v₀ ≤ g) (hℓ_hi : ℓ ≤ a + H + i)
    (hJj : J ≤ j + 1)
    (u s : Fin 4 → ℕ)
    (hu_le : ∀ ν, u ν < H) (hs_le : ∀ ν, s ν ≤ a - u ν)
    (hdD_pos : J ≤ (4 * a - g - (u 0 + u 1 + u 2 + u 3)) + H - a)
    (h2v : 2 * v₀ ≤ s 0 + s 1 + s 2 + s 3)
    (hvS : ∀ ν : Fin 4, v₀ ≤ (s 0 + s 1 + s 2 + s 3) - s ν)
    (hgS : ∀ ν : Fin 4, g ≤ (s 0 + s 1 + s 2 + s 3) - s ν)
    (hg_le_S0 : g ≤ s 0 + s 1 + s 2 + s 3)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : M F a → ℂ)
    {F₀ Q : F[X]} (hF₀m : F₀.Monic) (hF₀d : F₀.natDegree = f₀)
    (hQm : Q.Monic) (hQd : Q.natDegree = ℓ)
    (U gpoly : Fin 4 → F[X])
    (hUm : ∀ ν, (U ν).Monic) (hUd : ∀ ν, (U ν).natDegree = u ν)
    (hgm : ∀ ν, (gpoly ν).Monic) (hgd : ∀ ν, (gpoly ν).natDegree = s ν)
    (hGlcm_deg : (lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)).natDegree = (s 0 + s 1 + s 2 + s 3) - g)
    (hQndvd : ¬ Q ∣ lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3))
    (hF₀_dvd_G : F₀ ∣ lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3))
    (_hU_cop : ∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (U ν) (U μ))
    {B_α Cdiv Cρ Cr0 ε₁ : ℝ}
    (hBα : 0 ≤ B_α) (hCdiv : 1 ≤ Cdiv) (hCρ : 0 < Cρ) (hCr0 : 0 < Cr0) (hε₁ : 0 ≤ ε₁)
    (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hρ : (reflRho a)⁻¹ ^ i ≤ Cρ * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)))
    (hr0 : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ a →
      (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤ Cr0 * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ))) :
    let uStar := u 0 + u 1 + u 2 + u 3
    let dD' := 4 * a - g - uStar
    let U_all := U 0 * U 1 * U 2 * U 3
    let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
    let U_other (ν : Fin 4) : F[X] := ∏ μ ∈ (Finset.univ : Finset (Fin 4)).filter (· ≠ ν), U μ
    let AllB4 :=
      ((Finset.univ : Finset (M F (a - u 0 - s 0))).filter (fun B => IsCoprime B.val (U_other 0 * G_lcm * Q))) ×ˢ
      (((Finset.univ : Finset (M F (a - u 1 - s 1))).filter (fun B => IsCoprime B.val (U_other 1 * G_lcm * Q))) ×ˢ
       (((Finset.univ : Finset (M F (a - u 2 - s 2))).filter (fun B => IsCoprime B.val (U_other 2 * G_lcm * Q))) ×ˢ
        ((Finset.univ : Finset (M F (a - u 3 - s 3))).filter (fun B => IsCoprime B.val (U_other 3 * G_lcm * Q)))))
    let GoodB4 := AllB4.filter fun B =>
      IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
      IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val
    let GoodR4 := (Finset.univ : Finset (V F (H - u 0) × V F (H - u 1) × V F (H - u 2) × V F (H - u 3))).filter fun r =>
      r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
    let mkA (ν : Fin 4) (B : F[X]) (hBm : B.Monic) (hBd : B.natDegree = a - u ν - s ν) : M F a :=
      ⟨U ν * gpoly ν * B, ((hUm ν).mul (hgm ν)).mul hBm, by
        rw [((hUm ν).mul (hgm ν)).natDegree_mul hBm, (hUm ν).natDegree_mul (hgm ν), hUd ν, hgd ν, hBd]
        have := hu_le ν; have := hs_le ν; omega⟩
    let mkR (ν : Fin 4) (r : V F (H - u ν)) : V F H :=
      ⟨U ν * r.val, Polynomial.mem_degreeLT.mpr (by
        by_cases hz : r.val = 0
        · simp [hz]
        · have hlt : r.val.natDegree < H - u ν := by
            have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
          rw [degree_eq_natDegree (mul_ne_zero (hUm ν).ne_zero hz), natDegree_mul (hUm ν).ne_zero hz, hUd ν, Nat.cast_lt]
          have := hu_le ν; omega)⟩
    let q : ℝ := Fintype.card F
    ‖∑ B ∈ GoodB4,
        (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) *
        ∑ r ∈ GoodR4,
          let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
            refl4Coeff ψ α
              (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
              (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
              (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
            (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
              ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0‖ ≤
      Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
        q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
        q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) := by
  classical
  dsimp only
  set uStar := u 0 + u 1 + u 2 + u 3
  set dD' := 4 * a - g - uStar
  set U_all := U 0 * U 1 * U 2 * U 3
  set G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
  set L := F₀ * Q
  let U_other (ν : Fin 4) : F[X] := ∏ μ ∈ (Finset.univ : Finset (Fin 4)).filter (· ≠ ν), U μ
  let AllB4 :=
    ((Finset.univ : Finset (M F (a - u 0 - s 0))).filter (fun B => IsCoprime B.val (U_other 0 * G_lcm * Q))) ×ˢ
    (((Finset.univ : Finset (M F (a - u 1 - s 1))).filter (fun B => IsCoprime B.val (U_other 1 * G_lcm * Q))) ×ˢ
     (((Finset.univ : Finset (M F (a - u 2 - s 2))).filter (fun B => IsCoprime B.val (U_other 2 * G_lcm * Q))) ×ˢ
      ((Finset.univ : Finset (M F (a - u 3 - s 3))).filter (fun B => IsCoprime B.val (U_other 3 * G_lcm * Q)))))
  let GoodB4 := AllB4.filter fun B =>
    IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
    IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val
  let GoodR4 := (Finset.univ : Finset (V F (H - u 0) × V F (H - u 1) × V F (H - u 2) × V F (H - u 3))).filter fun r =>
    r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
  let mkA (ν : Fin 4) (B : F[X]) (hBm : B.Monic) (hBd : B.natDegree = a - u ν - s ν) : M F a :=
    ⟨U ν * gpoly ν * B, ((hUm ν).mul (hgm ν)).mul hBm, by
      rw [((hUm ν).mul (hgm ν)).natDegree_mul hBm, (hUm ν).natDegree_mul (hgm ν), hUd ν, hgd ν, hBd]
      have := hu_le ν; have := hs_le ν; omega⟩
  let mkR (ν : Fin 4) (r : V F (H - u ν)) : V F H :=
    ⟨U ν * r.val, Polynomial.mem_degreeLT.mpr (by
      by_cases hz : r.val = 0
      · simp [hz]
      · have hlt : r.val.natDegree < H - u ν := by
          have := Polynomial.mem_degreeLT.mp r.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
        rw [degree_eq_natDegree (mul_ne_zero (hUm ν).ne_zero hz), natDegree_mul (hUm ν).ne_zero hz, hUd ν, Nat.cast_lt]
        have := hu_le ν; omega)⟩
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hqC_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hUall_m : U_all.Monic := (((hUm 0).mul (hUm 1)).mul (hUm 2)).mul (hUm 3)
  have hGm : G_lcm.Monic := lcm4_monic (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
  have hLm : L.Monic := hF₀m.mul hQm
  have hLd : L.natDegree = f₀ + ℓ := by rw [hF₀m.natDegree_mul hQm, hF₀d, hQd]
  have hUG_m : (U_all * G_lcm).Monic := hUall_m.mul hGm
  have hUG_d : (U_all * G_lcm).natDegree = 4 * a - g - (4 * a - uStar - (s 0 + s 1 + s 2 + s 3)) := by
    rw [hUall_m.natDegree_mul hGm, hGlcm_deg,
      (((hUm 0).mul (hUm 1)).mul (hUm 2)).natDegree_mul (hUm 3),
      ((hUm 0).mul (hUm 1)).natDegree_mul (hUm 2),
      (hUm 0).natDegree_mul (hUm 1), hUd 0, hUd 1, hUd 2, hUd 3]
    have h0 := hs_le 0; have h1 := hs_le 1; have h2 := hs_le 2; have h3 := hs_le 3
    have hu0 := hu_le 0; have hu1 := hu_le 1; have hu2 := hu_le 2; have hu3 := hu_le 3
    omega
  -- Fixed primes `P_fix := factorSet (U_all * G_lcm * Q)` and free primes `P_all`.
  let P_fix : Finset F[X] := AsymmetricRough.factorSet (U_all * G_lcm * Q)
  let P_all : Finset F[X] := monicIrredsUpTo F a \ P_fix
  let M_F : ℕ := i * (4 * a - g + 1) + 1
  have hMF_pos : (0 : ℝ) < (M_F : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hρb := reflRho_bounds a
  have hρpos : 0 < reflRho a := by linarith [hρb.1]
  let r₀ : ℝ := reflR0 a
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀, reflR0]; have := le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2)); linarith
  let z (m : Fin M_F) : ℂ :=
    (reflRho a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (M_F : ℂ))
  let w (m : Fin M_F) (π : F[X]) : ℂ :=
    ∑ e ∈ range (i + 1), (z m) ^ (e * π.natDegree)
  have hzm_norm : ∀ m : Fin M_F, ‖z m‖ = reflRho a := fun m => by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
    have he : ‖Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (M_F : ℂ))‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I * (m.val : ℂ) / (M_F : ℂ) : ℂ) =
        ((2 * Real.pi * (m.val : ℝ) / (M_F : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, mul_one]
  have hw_le_r10 : ∀ (m : Fin M_F) (π : F[X]), Irreducible π → ‖w m π‖ ≤ r₀ / 10 := fun m π hpi =>
    norm_geom_trunc_reflRho_le (a := a) (i := i) hpi.natDegree_pos (hzm_norm m).le
  have hP_all_irred : ∀ π : ↥P_all, Irreducible π.1 := fun π => by
    have hmem := (Finset.mem_sdiff.mp π.2).1
    unfold monicIrredsUpTo at hmem
    obtain ⟨_, _, hmem'⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem'
    rw [← hpeq]; exact (Finset.mem_filter.mp hp).2
  have hw_le_half : ∀ (m : Fin M_F) (π : ↥P_all), ‖w m π.1‖ ≤ r₀ / 2 := fun m π =>
    (hw_le_r10 m π.1 (hP_all_irred π)).trans (by linarith)
  -- `S_of B` maps `B : F[X]` to its free prime factors inside `↥P_all`.
  let S_of (B : F[X]) : Finset ↥P_all :=
    P_all.attach.filter fun π => π.1 ∈ AsymmetricRough.factorSet B
  let P_prob (m : Fin M_F) (ms : ↥P_all → Fin 6) : ℝ :=
    ∏ π : ↥P_all, sixthProb r₀ (w m π.1) (ms π)
  let ξ_prod (ms : ↥P_all → Fin 6) (B : F[X]) : ℂ :=
    ∏ π ∈ S_of B, ((r₀ : ℂ) * sixthRoot (ms π))
  let ξ_root (ms : ↥P_all → Fin 6) (B : F[X]) : ℂ :=
    ∏ π ∈ S_of B, sixthRoot (ms π)
  -- Helper: coprimality to `gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3` and `F₀ * Q` from `IsCoprime B (U_other ν * G_lcm * Q)`.
  have hB_cop_g : ∀ {ν : Fin 4} {B : F[X]}, IsCoprime B (U_other ν * G_lcm * Q) →
      IsCoprime B (gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3) := fun {ν B} hcop => by
    have hG : IsCoprime B G_lcm := hcop.of_mul_right_left.of_mul_right_right
    obtain ⟨dg0, dg1, dg2, dg3⟩ := dvd_lcm4_all (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
    have hc : ∀ {x : F[X]}, x ∣ G_lcm → IsCoprime B x := fun hd => (isCoprime_of_dvd_coprime hG.symm hd).symm
    exact (((hc dg0).mul_right (hc dg1)).mul_right (hc dg2)).mul_right (hc dg3)
  have hB_cop_L : ∀ {ν : Fin 4} {B : F[X]}, IsCoprime B (U_other ν * G_lcm * Q) →
      IsCoprime B L := fun {ν B} hcop => by
    have hG : IsCoprime B G_lcm := hcop.of_mul_right_left.of_mul_right_right
    have hQ : IsCoprime B Q := hcop.of_mul_right_right
    have hF₀ : IsCoprime B F₀ := (isCoprime_of_dvd_coprime hG.symm hF₀_dvd_G).symm
    exact hF₀.mul_right hQ
  have hB_cop_Q : ∀ {ν : Fin 4} {B : F[X]}, IsCoprime B (U_other ν * G_lcm * Q) →
      IsCoprime B Q := fun hcop => hcop.of_mul_right_right
  have hB_cop_U : ∀ {ν μ : Fin 4} {B : F[X]}, ν ≠ μ → IsCoprime B (U_other ν * G_lcm * Q) →
      IsCoprime B (U μ) := fun {ν μ B} hne hcop => by
    have hU : IsCoprime B (U_other ν) := hcop.of_mul_right_left.of_mul_right_left
    have hd : U μ ∣ U_other ν := Finset.dvd_prod_of_mem U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩)
    exact (isCoprime_of_dvd_coprime hU.symm hd).symm
  -- Inner sum for a fixed `B ∈ GoodB4` expressed via `q_ndvd_B_term_eq`.
  let R_set (ν : Fin 4) := (Finset.univ : Finset (V F (H - u ν))).filter (fun r => r.val ≠ 0)
  let innerSum (θ : V F J) (Y : V F L.natDegree) (B0 : M F (a - u 0 - s 0)) (B1 : M F (a - u 1 - s 1))
      (B2 : M F (a - u 2 - s 2)) (B3 : M F (a - u 3 - s 3)) : ℂ :=
    (α (mkA 0 B0.val B0.2.1 B0.2.2) * ∑ r ∈ R_set 0,
      ψ (-(r.val.coeff (H - u 0 - 1))) *
      residueChar F ψ L ((G_lcm / gpoly 0) * Y.val * r.val * modInv B0.val L) *
      residueChar F ψ (gpoly 0 * B0.val) (X ^ (a - H) * θ.val * r.val)) *
    (α (mkA 1 B1.val B1.2.1 B1.2.2) * ∑ r ∈ R_set 1,
      ψ (-(r.val.coeff (H - u 1 - 1))) *
      residueChar F ψ L ((G_lcm / gpoly 1) * Y.val * r.val * modInv B1.val L) *
      residueChar F ψ (gpoly 1 * B1.val) (X ^ (a - H) * θ.val * r.val)) *
    (conj (α (mkA 2 B2.val B2.2.1 B2.2.2)) * ∑ r ∈ R_set 2,
      ψ (-(r.val.coeff (H - u 2 - 1))) *
      residueChar F ψ L ((G_lcm / gpoly 2) * Y.val * r.val * modInv B2.val L) *
      residueChar F ψ (gpoly 2 * B2.val) (X ^ (a - H) * θ.val * r.val)) *
    (conj (α (mkA 3 B3.val B3.2.1 B3.2.2)) * ∑ r ∈ R_set 3,
      ψ (-(r.val.coeff (H - u 3 - 1))) *
      residueChar F ψ L ((G_lcm / gpoly 3) * Y.val * r.val * modInv B3.val L) *
      residueChar F ψ (gpoly 3 * B3.val) (X ^ (a - H) * θ.val * r.val))
  let S_Y := (Finset.univ : Finset (V F L.natDegree)).filter (fun Y => IsCoprime Y.val Q)
  -- Express `smoothCount` for every `B ∈ GoodB4` via discrete Fourier + sixth-root decoupling.
  have hexpand_B : ∀ B ∈ GoodB4,
      (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) =
        (M_F : ℂ)⁻¹ * ∑ m : Fin M_F,
          ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
          ∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
            (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val) := by
    intro B hB
    obtain ⟨hBall, hc12, hc13, hc14, hc23, hc24, hc34⟩ := Finset.mem_filter.mp hB
    obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
    obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
    obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
    have hcQ0 := hB_cop_Q (Finset.mem_filter.mp hb0).2
    have hcQ1 := hB_cop_Q (Finset.mem_filter.mp hb1).2
    have hcQ2 := hB_cop_Q (Finset.mem_filter.mp hb2).2
    have hcQ3 := hB_cop_Q (Finset.mem_filter.mp hb3).2
    set Dtot := U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val
    have hDtot_m : Dtot.Monic := (((hUG_m.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1
    have hDtot_deg : Dtot.natDegree = 4 * a - g := by
      dsimp only [Dtot]
      rw [((((hUG_m.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).natDegree_mul B.2.2.2.2.1),
        (((hUG_m.mul B.1.2.1).mul B.2.1.2.1).natDegree_mul B.2.2.1.2.1),
        ((hUG_m.mul B.1.2.1).natDegree_mul B.2.1.2.1),
        hUG_m.natDegree_mul B.1.2.1, hUG_d, B.1.2.2, B.2.1.2.2, B.2.2.1.2.2, B.2.2.2.2.2]
      have h0 := hs_le 0; have h1 := hs_le 1; have h2 := hs_le 2; have h3 := hs_le 3
      have hu0 := hu_le 0; have hu1 := hu_le 1; have hu2 := hu_le 2; have hu3 := hu_le 3
      omega
    have hF := smoothCount_eq_discrete_fourier (F := F) hDtot_m.ne_zero i hρpos
    dsimp only at hF
    rw [hDtot_deg] at hF
    rw [hF]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdisj_S : Disjoint (S_of B.1.val) (S_of B.2.1.val) ∧ Disjoint (S_of B.1.val) (S_of B.2.2.1.val) ∧
        Disjoint (S_of B.1.val) (S_of B.2.2.2.val) ∧ Disjoint (S_of B.2.1.val) (S_of B.2.2.1.val) ∧
        Disjoint (S_of B.2.1.val) (S_of B.2.2.2.val) ∧ Disjoint (S_of B.2.2.1.val) (S_of B.2.2.2.val) := by
      have hd : ∀ {x y : F[X]}, x ≠ 0 → y ≠ 0 → IsCoprime x y → Disjoint (S_of x) (S_of y) :=
        fun hx hy hc => Finset.disjoint_left.mpr fun π h1 h2 =>
          Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime hx hy hc)
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact ⟨hd B.1.2.1.ne_zero B.2.1.2.1.ne_zero hc12, hd B.1.2.1.ne_zero B.2.2.1.2.1.ne_zero hc13,
        hd B.1.2.1.ne_zero B.2.2.2.2.1.ne_zero hc14, hd B.2.1.2.1.ne_zero B.2.2.1.2.1.ne_zero hc23,
        hd B.2.1.2.1.ne_zero B.2.2.2.2.1.ne_zero hc24, hd B.2.2.1.2.1.ne_zero B.2.2.2.2.1.ne_zero hc34⟩
    have hexp6 := expect_prod_sixth_four hr₀_pos (fun π : ↥P_all => w m π.1)
      (S_of B.1.val) (S_of B.2.1.val) (S_of B.2.2.1.val) (S_of B.2.2.2.val)
    rw [ite_eq_left hdisj_S] at hexp6
    rw [show (∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) * _) =
        ∏ π ∈ S_of B.1.val ∪ S_of B.2.1.val ∪ S_of B.2.2.1.val ∪ S_of B.2.2.2.val, w m π.1 from hexp6]
    have hprod_eq : (∏ π ∈ AsymmetricRough.factorSet Dtot, w m π) =
        (∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
        ∏ π ∈ S_of B.1.val ∪ S_of B.2.1.val ∪ S_of B.2.2.1.val ∪ S_of B.2.2.2.val, w m π.1 := by
      have hU_eq : (∏ π ∈ S_of B.1.val ∪ S_of B.2.1.val ∪ S_of B.2.2.1.val ∪ S_of B.2.2.2.val, w m π.1) =
          ∏ π ∈ (AsymmetricRough.factorSet (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) \ P_fix), w m π := by
        let T := AsymmetricRough.factorSet (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) \ P_fix
        refine Finset.prod_bij (fun π _ => π.1) ?_ ?_ ?_ ?_
        · intro π hπ
          have hmem : π.1 ∈ AsymmetricRough.factorSet B.1.val ∨ π.1 ∈ AsymmetricRough.factorSet B.2.1.val ∨
              π.1 ∈ AsymmetricRough.factorSet B.2.2.1.val ∨ π.1 ∈ AsymmetricRough.factorSet B.2.2.2.val := by
            simp only [Finset.mem_union] at hπ
            rcases hπ with ((h | h) | h) | h
            · exact Or.inl (Finset.mem_filter.mp h).2
            · exact Or.inr (Or.inl (Finset.mem_filter.mp h).2)
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp h).2))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mp h).2))
          refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp π.2).2⟩
          rw [factorSet_mul_eq (((B.1.2.1.mul B.2.1.2.1).mul B.2.2.1.2.1).ne_zero) B.2.2.2.2.1.ne_zero,
            factorSet_mul_eq ((B.1.2.1.mul B.2.1.2.1).ne_zero) B.2.2.1.2.1.ne_zero,
            factorSet_mul_eq B.1.2.1.ne_zero B.2.1.2.1.ne_zero]
          rcases hmem with h | h | h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h
        · intro π₁ _ π₂ _ h; exact Subtype.ext h
        · intro p hp
          obtain ⟨hpB, hpnot⟩ := Finset.mem_sdiff.mp hp
          rw [factorSet_mul_eq (((B.1.2.1.mul B.2.1.2.1).mul B.2.2.1.2.1).ne_zero) B.2.2.2.2.1.ne_zero,
            factorSet_mul_eq ((B.1.2.1.mul B.2.1.2.1).ne_zero) B.2.2.1.2.1.ne_zero,
            factorSet_mul_eq B.1.2.1.ne_zero B.2.1.2.1.ne_zero] at hpB
          have hpin : p ∈ P_all := by
            refine Finset.mem_sdiff.mpr ⟨?_, hpnot⟩
            simp only [Finset.mem_union] at hpB
            rcases hpB with ((h | h) | h) | h
            · exact factorSet_subset_monicIrredsUpTo B.1.2.1 (by rw [B.1.2.2]; omega) h
            · exact factorSet_subset_monicIrredsUpTo B.2.1.2.1 (by rw [B.2.1.2.2]; omega) h
            · exact factorSet_subset_monicIrredsUpTo B.2.2.1.2.1 (by rw [B.2.2.1.2.2]; omega) h
            · exact factorSet_subset_monicIrredsUpTo B.2.2.2.2.1 (by rw [B.2.2.2.2.2]; omega) h
          refine ⟨⟨p, hpin⟩, ?_, rfl⟩
          simp only [Finset.mem_union, S_of, Finset.mem_filter, Finset.mem_attach, true_and] at hpB ⊢
          exact hpB
        · intro _ _; rfl
      rw [hU_eq, ← Finset.prod_union (by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_sdiff.mp hp2).2 (by
          dsimp only [P_fix]
          rw [factorSet_mul_eq hUG_m.ne_zero hQm.ne_zero]
          exact Finset.mem_union_left _ hp1))]
      congr 1
      ext p
      have hfd : AsymmetricRough.factorSet Dtot =
          AsymmetricRough.factorSet (U_all * G_lcm) ∪
          AsymmetricRough.factorSet (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by
        dsimp only [Dtot]
        rw [show U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val =
            (U_all * G_lcm) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) by ring]
        exact factorSet_mul_eq hUG_m.ne_zero ((((B.1.2.1.mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1).ne_zero)
      rw [hfd, Finset.mem_union, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hpf : p ∈ P_fix
          · have hnotQ : p ∉ AsymmetricRough.factorSet Q := by
              intro hpQ
              have hcB := ((hcQ0.mul_left hcQ1).mul_left hcQ2).mul_left hcQ3
              exact Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime
                ((((B.1.2.1.mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1).ne_zero) hQm.ne_zero hcB) h hpQ
            dsimp only [P_fix] at hpf
            rw [factorSet_mul_eq hUG_m.ne_zero hQm.ne_zero, Finset.mem_union] at hpf
            exact Or.inl (hpf.resolve_right hnotQ)
          · exact Or.inr ⟨h, hpf⟩
      · rintro (h | ⟨h, _⟩); exact Or.inl h; exact Or.inr h
    rw [hprod_eq]; ring
  -- Also prove that for `B ∈ AllB4 \ GoodB4`, the sixth-root expectation is `0`!
  have hvanish_bad : ∀ B ∈ AllB4, B ∉ GoodB4 → ∀ m : Fin M_F,
      (∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
        (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val)) = 0 := by
    intro B hBall hBnot m
    have hexp6 := expect_prod_sixth_four hr₀_pos (fun π : ↥P_all => w m π.1)
      (S_of B.1.val) (S_of B.2.1.val) (S_of B.2.2.1.val) (S_of B.2.2.2.val)
    rw [show (∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) * _) = _ from hexp6]
    refine ite_eq_right ?_
    intro ⟨h12, h13, h14, h23, h24, h34⟩
    obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
    obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
    obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
    have hcop_pair : ∀ {ν μ : Fin 4} {x : M F (a - u ν - s ν)} {z : M F (a - u μ - s μ)},
        ν ≠ μ →
        IsCoprime x.val (U_other ν * G_lcm * Q) →
        IsCoprime z.val (U_other μ * G_lcm * Q) →
        Disjoint (S_of x.val) (S_of z.val) → IsCoprime x.val z.val :=
      fun {ν μ x z} hne hcx hcz hdisj => by
        refine isCoprime_of_disjoint_factorSet x.2.1.ne_zero z.2.1.ne_zero ?_
        rw [Finset.disjoint_left]
        intro p hpx hpz
        have hnot_GQ : p ∉ AsymmetricRough.factorSet (G_lcm * Q) := by
          intro hpgq
          have hc : IsCoprime x.val (G_lcm * Q) := by
            rw [show U_other ν * G_lcm * Q = U_other ν * (G_lcm * Q) by ring] at hcx
            exact hcx.of_mul_right_right
          exact Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime x.2.1.ne_zero (hGm.mul hQm).ne_zero hc) hpx hpgq
        have hnot_U : p ∉ AsymmetricRough.factorSet U_all := by
          intro hpu
          have hmem : p ∈ AsymmetricRough.factorSet (U 0) ∨ p ∈ AsymmetricRough.factorSet (U 1) ∨
              p ∈ AsymmetricRough.factorSet (U 2) ∨ p ∈ AsymmetricRough.factorSet (U 3) := by
            dsimp only [U_all] at hpu
            rw [factorSet_mul_eq (((hUm 0).mul (hUm 1)).mul (hUm 2)).ne_zero (hUm 3).ne_zero,
              factorSet_mul_eq ((hUm 0).mul (hUm 1)).ne_zero (hUm 2).ne_zero,
              factorSet_mul_eq (hUm 0).ne_zero (hUm 1).ne_zero] at hpu
            simp only [Finset.mem_union] at hpu
            rcases hpu with ((h | h) | h) | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          have hcontra : ∀ idx : Fin 4, p ∈ AsymmetricRough.factorSet (U idx) → False := fun idx hpi => by
            by_cases hidx : idx = ν
            · have hne' : μ ≠ idx := hidx ▸ hne.symm
              exact Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime z.2.1.ne_zero (hUm idx).ne_zero
                (hB_cop_U hne' hcz)) hpz hpi
            · exact Finset.disjoint_left.mp (disjoint_factorSet_of_isCoprime x.2.1.ne_zero (hUm idx).ne_zero
                (hB_cop_U (Ne.symm hidx) hcx)) hpx hpi
          rcases hmem with h | h | h | h
          · exact hcontra 0 h
          · exact hcontra 1 h
          · exact hcontra 2 h
          · exact hcontra 3 h
        have hp_not_fix : p ∉ P_fix := by
          dsimp only [P_fix]
          rw [show U_all * G_lcm * Q = U_all * (G_lcm * Q) by ring,
            factorSet_mul_eq hUall_m.ne_zero (hGm.mul hQm).ne_zero, Finset.mem_union]
          rintro (h | h); exact hnot_U h; exact hnot_GQ h
        have hp_in : p ∈ P_all := Finset.mem_sdiff.mpr
          ⟨factorSet_subset_monicIrredsUpTo x.2.1 (by rw [x.2.2]; omega) hpx, hp_not_fix⟩
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨p, hp_in⟩, hpx⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨p, hp_in⟩, hpz⟩)
    exact hBnot (Finset.mem_filter.mpr ⟨hBall,
      hcop_pair (by decide) (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp hb1).2 h12,
      hcop_pair (by decide) (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp hb2).2 h13,
      hcop_pair (by decide) (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp hb3).2 h14,
      hcop_pair (by decide) (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2 h23,
      hcop_pair (by decide) (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb3).2 h24,
      hcop_pair (by decide) (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hb3).2 h34⟩)
  have hnorm_ξ : ∀ (ms : ↥P_all → Fin 6) (B : F[X]), B ≠ 0 → B.natDegree ≤ a →
      ‖ξ_prod ms B‖ ≤ Cr0 * q ^ (ε₁ * (a : ℝ)) := fun ms B hBne hBd => by
    dsimp only [ξ_prod]
    rw [norm_prod]
    have h1 : (∏ π ∈ S_of B, ‖(r₀ : ℂ) * sixthRoot (ms π)‖) = r₀ ^ (S_of B).card := by
      have hterm : ∀ π ∈ S_of B, ‖(r₀ : ℂ) * sixthRoot (ms π)‖ = r₀ := fun π _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        have hs6 : ‖sixthRoot (ms π)‖ = 1 := by
          unfold sixthRoot
          rw [show (2 * Real.pi * Complex.I * ((ms π).val : ℂ) / 6 : ℂ) =
            ((2 * Real.pi * ((ms π).val : ℝ) / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hs6, mul_one]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hcard : (S_of B).card ≤ (AsymmetricRough.factorSet B).card := by
      have hsub : (S_of B).image Subtype.val ⊆ AsymmetricRough.factorSet B := fun p hp => by
        obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hπ).2
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hr0_ge1 : 1 ≤ r₀ := by
      dsimp only [r₀, reflR0]; have := le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2)); linarith
    rw [h1]
    exact (pow_le_pow_right₀ hr0_ge1 hcard).trans (hr0 B hBne hBd)
  -- Define row coefficients `β ν ms B` folding in the single-row coprimality filter and `ξ_prod`.
  let β_row (ms : ↥P_all → Fin 6) (ν : Fin 4) (B : M F (a - u ν - s ν)) : ℂ :=
    (if ν.val < 2 then α (mkA ν B.val B.2.1 B.2.2) else conj (α (mkA ν B.val B.2.1 B.2.2))) *
    (if IsCoprime B.val (U_other ν * G_lcm * Q) then ξ_prod ms B.val else 0)
  have hβ_le : ∀ (ms : ↥P_all → Fin 6) (ν : Fin 4) (B : M F (a - u ν - s ν)),
      ‖β_row ms ν B‖ ≤ B_α * Cr0 * q ^ (ε₁ * (a : ℝ)) := fun ms ν B => by
    dsimp only [β_row]
    rw [norm_mul]
    have h1 : ‖if ν.val < 2 then α (mkA ν B.val B.2.1 B.2.2) else conj (α (mkA ν B.val B.2.1 B.2.2))‖ ≤ B_α := by
      split_ifs
      · exact hα _
      · rw [Complex.norm_conj]; exact hα _
    have h2 : ‖if IsCoprime B.val (U_other ν * G_lcm * Q) then ξ_prod ms B.val else 0‖ ≤ Cr0 * q ^ (ε₁ * (a : ℝ)) := by
      split_ifs
      · exact hnorm_ξ ms B.val B.2.1.ne_zero (by rw [B.2.2]; omega)
      · rw [norm_zero]; positivity
    exact (mul_le_mul h1 h2 (norm_nonneg _) hBα).trans_eq (by ring)
  -- Factor `∑ B ∈ AllB4, (∏ ξ_prod ms B) * innerSum θ Y B` into `∏ ν, rowZ ... (β_row ms ν) Y.val`.
  have hfactor_B : ∀ (ms : ↥P_all → Fin 6) (θ : V F J) (Y : V F L.natDegree),
      (∑ B ∈ AllB4,
        (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val) *
          innerSum θ Y B.1 B.2.1 B.2.2.1 B.2.2.2) =
      ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val := by
    intro ms θ Y
    have hrow_eq : ∀ ν : Fin 4,
        rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val =
          ∑ B ∈ (Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val (U_other ν * G_lcm * Q)),
            ξ_prod ms B.val *
              ((if ν.val < 2 then α (mkA ν B.val B.2.1 B.2.2) else conj (α (mkA ν B.val B.2.1 B.2.2))) *
                ∑ r ∈ R_set ν,
                  ψ (-(r.val.coeff (H - u ν - 1))) *
                  residueChar F ψ L ((G_lcm / gpoly ν) * Y.val * r.val * modInv B.val L) *
                  residueChar F ψ (gpoly ν * B.val) (X ^ (a - H) * θ.val * r.val)) := fun ν => by
      unfold rowZ
      rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val L))
        (fun B => IsCoprime B.val (U_other ν * G_lcm * Q))]
      have hzero : (∑ B ∈ ((Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val L)).filter
          (fun B => ¬ IsCoprime B.val (U_other ν * G_lcm * Q)),
          β_row ms ν B * ∑ r ∈ R_set ν,
            ψ (-(r.val.coeff (H - u ν - 1))) *
            residueChar F ψ L ((G_lcm / gpoly ν) * Y.val * r.val * modInv B.val L) *
            residueChar F ψ (gpoly ν * B.val) (X ^ (a - H) * θ.val * r.val)) = 0 :=
        Finset.sum_eq_zero fun B hB => by
          have hn := (Finset.mem_filter.mp hB).2; dsimp only [β_row]; rw [ite_eq_right hn, mul_zero, zero_mul]
      rw [hzero, add_zero]
      have hfilt : ((Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val L)).filter
          (fun B => IsCoprime B.val (U_other ν * G_lcm * Q)) =
          (Finset.univ : Finset (M F (a - u ν - s ν))).filter (fun B => IsCoprime B.val (U_other ν * G_lcm * Q)) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hB_cop_L h, h⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hc := (Finset.mem_filter.mp hB).2
      dsimp only [β_row]; rw [ite_eq_left hc]; ring
    rw [Fin.prod_univ_four, hrow_eq 0, hrow_eq 1, hrow_eq 2, hrow_eq 3]
    dsimp only [AllB4]
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hfac4B : ∀ (s₀ : Finset (M F (a - u 0 - s 0))) (s₁ : Finset (M F (a - u 1 - s 1)))
        (s₂ : Finset (M F (a - u 2 - s 2))) (s₃ : Finset (M F (a - u 3 - s 3)))
        (f₀ : M F (a - u 0 - s 0) → ℂ) (f₁ : M F (a - u 1 - s 1) → ℂ)
        (f₂ : M F (a - u 2 - s 2) → ℂ) (f₃ : M F (a - u 3 - s 3) → ℂ),
        (∑ x₀ ∈ s₀, f₀ x₀) * (∑ x₁ ∈ s₁, f₁ x₁) * (∑ x₂ ∈ s₂, f₂ x₂) * (∑ x₃ ∈ s₃, f₃ x₃) =
          ∑ x₀ ∈ s₀, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ x₃ ∈ s₃, f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃ :=
      fun s₀ s₁ s₂ s₃ f₀ f₁ f₂ f₃ => by
        symm
        have h1 : ∀ x₀ x₁ x₂, (∑ x₃ ∈ s₃, f₀ x₀ * f₁ x₁ * f₂ x₂ * f₃ x₃) =
            f₀ x₀ * f₁ x₁ * f₂ x₂ * ∑ x₃ ∈ s₃, f₃ x₃ := fun _ _ _ => (Finset.mul_sum _ _ _).symm
        simp_rw [h1]
        have h2 : ∀ x₀ x₁, (∑ x₂ ∈ s₂, f₀ x₀ * f₁ x₁ * f₂ x₂ * ∑ x₃ ∈ s₃, f₃ x₃) =
            f₀ x₀ * f₁ x₁ * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃ := fun x₀ x₁ => by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [h2]
        have h3 : ∀ x₀, (∑ x₁ ∈ s₁, f₀ x₀ * f₁ x₁ * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃) =
            f₀ x₀ * (∑ x₁ ∈ s₁, f₁ x₁) * (∑ x₂ ∈ s₂, f₂ x₂) * ∑ x₃ ∈ s₃, f₃ x₃ := fun x₀ => by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [h3, ← Finset.sum_mul]
    rw [hfac4B]
    refine Finset.sum_congr rfl fun B0 _ => Finset.sum_congr rfl fun B1 _ =>
      Finset.sum_congr rfl fun B2 _ => Finset.sum_congr rfl fun B3 _ => ?_
    dsimp only [innerSum]
    simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
      show ¬ (2 : Fin 4).val < 2 by decide, show ¬ (3 : Fin 4).val < 2 by decide,
      ite_true, ite_false]
    ring
  -- Put everything together: apply `hexpand_B` and `q_ndvd_B_term_eq` on `GoodB4`, extend to `AllB4`
  -- BEFORE swapping `∑ ms` outside `∑ B`, then swap `∑ B` inside and apply `hfactor_B`!
  have hLHS_rew :
      (∑ B ∈ GoodB4,
        (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) *
        ∑ r ∈ GoodR4,
          let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
            refl4Coeff ψ α
              (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
              (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
              (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
            (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
              ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0) =
      (M_F : ℂ)⁻¹ * (((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹) *
        ∑ m : Fin M_F,
          ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
          ∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
            ∑ θ : V F J, ∑ Y ∈ S_Y,
              ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val := by
    let tailB (B : M F (a - u 0 - s 0) × M F (a - u 1 - s 1) × M F (a - u 2 - s 2) × M F (a - u 3 - s 3)) : ℂ :=
      ∑ θ : V F J, ∑ Y ∈ S_Y, innerSum θ Y B.1 B.2.1 B.2.2.1 B.2.2.2
    have hgood_eq : ∀ B ∈ GoodB4,
        (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) *
          (∑ r ∈ GoodR4,
            let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
              r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
            if X' ∈ V F (dD' + H - a - J) ∧ F₀ ∣ X' then
              refl4Coeff ψ α
                (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
                (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
                (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
                (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
              (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                ∑ d ∈ (monicDivisors Q).filter (fun d => d ∣ X' / F₀),
                  (moebius F (Q / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0) =
        (M_F : ℂ)⁻¹ * (((Fintype.card F : ℂ) ^ (f₀ + ℓ))⁻¹ * ((Fintype.card F : ℂ) ^ J)⁻¹) *
          ∑ m : Fin M_F,
            ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
            ((∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
              (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val)) *
              tailB B) := by
      intro B hB
      obtain ⟨hBall, hc12, hc13, hc14, hc23, hc24, hc34⟩ := Finset.mem_filter.mp hB
      obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
      obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
      obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
      have hterm := q_ndvd_B_term_eq hHa (hu_le 0) (hu_le 1) (hu_le 2) (hu_le 3)
        (hs_le 0) (hs_le 1) (hs_le 2) (hs_le 3) hdD_pos hψ α hF₀m hF₀d hQm hQd
        (hUm 0) (hUm 1) (hUm 2) (hUm 3) (hUd 0) (hUd 1) (hUd 2) (hUd 3)
        (hgm 0) (hgm 1) (hgm 2) (hgm 3) (hgd 0) (hgd 1) (hgd 2) (hgd 3)
        hGlcm_deg hg_le_S0 hc12 hc13 hc14 hc23 hc24 hc34
        (hB_cop_g (Finset.mem_filter.mp hb0).2) (hB_cop_g (Finset.mem_filter.mp hb1).2)
        (hB_cop_g (Finset.mem_filter.mp hb2).2) (hB_cop_g (Finset.mem_filter.mp hb3).2)
        (hB_cop_L (Finset.mem_filter.mp hb0).2) (hB_cop_L (Finset.mem_filter.mp hb1).2)
        (hB_cop_L (Finset.mem_filter.mp hb2).2) (hB_cop_L (Finset.mem_filter.mp hb3).2)
      dsimp only at hterm
      rw [hexpand_B B hB, hterm]
      have : ∀ x y z : ℂ, (M_F : ℂ)⁻¹ * x * (y * z) = (M_F : ℂ)⁻¹ * y * (x * z) := fun x y z => by ring
      rw [this]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl hgood_eq, ← Finset.mul_sum]
    congr 1
    have hext : (∑ B ∈ GoodB4,
        ∑ m : Fin M_F,
          ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
          ((∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
            (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val)) *
            tailB B)) =
      ∑ B ∈ AllB4,
        ∑ m : Fin M_F,
          ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
          ((∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) *
            (ξ_prod ms B.1.val * ξ_prod ms B.2.1.val * ξ_prod ms B.2.2.1.val * ξ_prod ms B.2.2.2.val)) *
            tailB B) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun B hBall hBnot =>
        Finset.sum_eq_zero fun m _ => by rw [hvanish_bad B hBall hBnot m, zero_mul, mul_zero]
    rw [hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ms _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [tailB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => by
      simp_rw [← mul_assoc]; exact hfactor_B ms θ Y
  -- Now bound `‖hLHS_rew‖` by triangle inequality + `q_ndvd_inner_Y_bound`!
  rw [hLHS_rew, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv,
    Complex.norm_natCast, norm_pow, norm_pow, Complex.norm_natCast]
  have hpref_bound : ∀ m : Fin M_F,
      ‖(z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π‖ ≤
        Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) := fun m => by
    rw [norm_mul, norm_pow, norm_inv, hzm_norm m, norm_prod]
    have hw_f : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ a →
        (∏ π ∈ AsymmetricRough.factorSet f, ‖w m π‖) ≤ Cr0 * q ^ (ε₁ * (a : ℝ)) := fun f hf hfd => by
      have h1 : (∏ π ∈ AsymmetricRough.factorSet f, ‖w m π‖) ≤ r₀ ^ (AsymmetricRough.factorSet f).card := by
        calc _ ≤ ∏ _π ∈ AsymmetricRough.factorSet f, r₀ := by
              gcongr with π hπ
              exact (hw_le_r10 m π ((AsymmetricRough.mem_factorSet hf).mp hπ).1).trans (by linarith)
          _ = r₀ ^ (AsymmetricRough.factorSet f).card := Finset.prod_const _
      exact h1.trans (hr0 f hf hfd)
    have hsub_G : AsymmetricRough.factorSet G_lcm ⊆
        AsymmetricRough.factorSet (gpoly 0) ∪ AsymmetricRough.factorSet (gpoly 1) ∪
        AsymmetricRough.factorSet (gpoly 2) ∪ AsymmetricRough.factorSet (gpoly 3) := by
      have hdvd : G_lcm ∣ gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3 :=
        lcm4_dvd_prod4 (hgm 0).ne_zero (hgm 1).ne_zero (hgm 2).ne_zero (hgm 3).ne_zero
      intro p hp
      obtain ⟨hpi, hpm, hpd⟩ := (AsymmetricRough.mem_factorSet hGm.ne_zero).mp hp
      have hp' := (AsymmetricRough.mem_factorSet ((((hgm 0).mul (hgm 1)).mul (hgm 2)).mul (hgm 3)).ne_zero).mpr ⟨hpi, hpm, hpd.trans hdvd⟩
      rw [factorSet_mul_eq (((hgm 0).mul (hgm 1)).mul (hgm 2)).ne_zero (hgm 3).ne_zero,
        factorSet_mul_eq ((hgm 0).mul (hgm 1)).ne_zero (hgm 2).ne_zero,
        factorSet_mul_eq (hgm 0).ne_zero (hgm 1).ne_zero] at hp'
      exact hp'
    have hsub_UG : AsymmetricRough.factorSet (U_all * G_lcm) ⊆
        AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3) ∪
        AsymmetricRough.factorSet (gpoly 0) ∪ AsymmetricRough.factorSet (gpoly 1) ∪
        AsymmetricRough.factorSet (gpoly 2) ∪ AsymmetricRough.factorSet (gpoly 3) := by
      rw [factorSet_mul_eq hUall_m.ne_zero hGm.ne_zero]
      dsimp only [U_all]
      rw [factorSet_mul_eq (((hUm 0).mul (hUm 1)).mul (hUm 2)).ne_zero (hUm 3).ne_zero,
        factorSet_mul_eq ((hUm 0).mul (hUm 1)).ne_zero (hUm 2).ne_zero,
        factorSet_mul_eq (hUm 0).ne_zero (hUm 1).ne_zero]
      intro p hp
      simp only [Finset.mem_union] at hp ⊢
      rcases hp with h | h
      · tauto
      · have := hsub_G h; simp only [Finset.mem_union] at this; tauto
    have hr0_ge1 : 1 ≤ r₀ := by
      dsimp only [r₀, reflR0]; have := le_max_left (2 : ℝ) (Real.log ((a : ℝ) + 2)); linarith
    have hcard_le : (AsymmetricRough.factorSet (U_all * G_lcm)).card ≤
        (AsymmetricRough.factorSet (U 0)).card + (AsymmetricRough.factorSet (U 1)).card +
        (AsymmetricRough.factorSet (U 2)).card + (AsymmetricRough.factorSet (U 3)).card +
        (AsymmetricRough.factorSet (gpoly 0)).card + (AsymmetricRough.factorSet (gpoly 1)).card +
        (AsymmetricRough.factorSet (gpoly 2)).card + (AsymmetricRough.factorSet (gpoly 3)).card := by
      refine (Finset.card_le_card hsub_UG).trans ?_
      have c1 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3) ∪
        AsymmetricRough.factorSet (gpoly 0) ∪ AsymmetricRough.factorSet (gpoly 1) ∪
        AsymmetricRough.factorSet (gpoly 2)) (AsymmetricRough.factorSet (gpoly 3))
      have c2 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3) ∪
        AsymmetricRough.factorSet (gpoly 0) ∪ AsymmetricRough.factorSet (gpoly 1)) (AsymmetricRough.factorSet (gpoly 2))
      have c3 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3) ∪
        AsymmetricRough.factorSet (gpoly 0)) (AsymmetricRough.factorSet (gpoly 1))
      have c4 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2) ∪ AsymmetricRough.factorSet (U 3)) (AsymmetricRough.factorSet (gpoly 0))
      have c5 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1) ∪
        AsymmetricRough.factorSet (U 2)) (AsymmetricRough.factorSet (U 3))
      have c6 := Finset.card_union_le (AsymmetricRough.factorSet (U 0) ∪ AsymmetricRough.factorSet (U 1))
        (AsymmetricRough.factorSet (U 2))
      have c7 := Finset.card_union_le (AsymmetricRough.factorSet (U 0)) (AsymmetricRough.factorSet (U 1))
      omega
    have hprod_UG : (∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), ‖w m π‖) ≤
        Cr0 ^ 8 * q ^ (8 * ε₁ * (a : ℝ)) := by
      have h1 : (∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), ‖w m π‖) ≤
          r₀ ^ (AsymmetricRough.factorSet (U_all * G_lcm)).card := by
        calc _ ≤ ∏ _π ∈ AsymmetricRough.factorSet (U_all * G_lcm), r₀ := by
              gcongr with π hπ
              exact (hw_le_r10 m π ((AsymmetricRough.mem_factorSet hUG_m.ne_zero).mp hπ).1).trans (by linarith)
          _ = r₀ ^ (AsymmetricRough.factorSet (U_all * G_lcm)).card := Finset.prod_const _
      have h2 := pow_le_pow_right₀ hr0_ge1 hcard_le
      simp only [pow_add] at h2
      have hU0 := hr0 (U 0) (hUm 0).ne_zero (by rw [hUd 0]; have := hu_le 0; omega)
      have hU1 := hr0 (U 1) (hUm 1).ne_zero (by rw [hUd 1]; have := hu_le 1; omega)
      have hU2 := hr0 (U 2) (hUm 2).ne_zero (by rw [hUd 2]; have := hu_le 2; omega)
      have hU3 := hr0 (U 3) (hUm 3).ne_zero (by rw [hUd 3]; have := hu_le 3; omega)
      have hg0 := hr0 (gpoly 0) (hgm 0).ne_zero (by rw [hgd 0]; have := hs_le 0; omega)
      have hg1 := hr0 (gpoly 1) (hgm 1).ne_zero (by rw [hgd 1]; have := hs_le 1; omega)
      have hg2 := hr0 (gpoly 2) (hgm 2).ne_zero (by rw [hgd 2]; have := hs_le 2; omega)
      have hg3 := hr0 (gpoly 3) (hgm 3).ne_zero (by rw [hgd 3]; have := hs_le 3; omega)
      refine (h1.trans h2).trans ?_
      calc _ ≤ (Cr0 * q ^ (ε₁ * (a : ℝ))) ^ 8 := by
            have := mul_le_mul (mul_le_mul (mul_le_mul hU0 hU1 (by positivity) (by positivity))
              (mul_le_mul hU2 hU3 (by positivity) (by positivity)) (by positivity) (by positivity))
              (mul_le_mul (mul_le_mul hg0 hg1 (by positivity) (by positivity))
                (mul_le_mul hg2 hg3 (by positivity) (by positivity)) (by positivity) (by positivity))
              (by positivity) (by positivity)
            linarith [show r₀ ^ (AsymmetricRough.factorSet (U 0)).card * r₀ ^ (AsymmetricRough.factorSet (U 1)).card *
              r₀ ^ (AsymmetricRough.factorSet (U 2)).card * r₀ ^ (AsymmetricRough.factorSet (U 3)).card *
              r₀ ^ (AsymmetricRough.factorSet (gpoly 0)).card * r₀ ^ (AsymmetricRough.factorSet (gpoly 1)).card *
              r₀ ^ (AsymmetricRough.factorSet (gpoly 2)).card * r₀ ^ (AsymmetricRough.factorSet (gpoly 3)).card =
              (r₀ ^ (AsymmetricRough.factorSet (U 0)).card * r₀ ^ (AsymmetricRough.factorSet (U 1)).card *
                (r₀ ^ (AsymmetricRough.factorSet (U 2)).card * r₀ ^ (AsymmetricRough.factorSet (U 3)).card)) *
              (r₀ ^ (AsymmetricRough.factorSet (gpoly 0)).card * r₀ ^ (AsymmetricRough.factorSet (gpoly 1)).card *
                (r₀ ^ (AsymmetricRough.factorSet (gpoly 2)).card * r₀ ^ (AsymmetricRough.factorSet (gpoly 3)).card)) by ring,
              show (Cr0 * q ^ (ε₁ * (a : ℝ))) * (Cr0 * q ^ (ε₁ * (a : ℝ))) *
                ((Cr0 * q ^ (ε₁ * (a : ℝ))) * (Cr0 * q ^ (ε₁ * (a : ℝ)))) *
                ((Cr0 * q ^ (ε₁ * (a : ℝ))) * (Cr0 * q ^ (ε₁ * (a : ℝ))) *
                ((Cr0 * q ^ (ε₁ * (a : ℝ))) * (Cr0 * q ^ (ε₁ * (a : ℝ))))) =
                (Cr0 * q ^ (ε₁ * (a : ℝ))) ^ 8 by ring]
        _ = Cr0 ^ 8 * q ^ (8 * ε₁ * (a : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (q ^ _) 8, ← Real.rpow_mul hq0.le]
            congr 2; push_cast; ring
    refine (mul_le_mul hρ hprod_UG (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq ?_
    calc (Cρ * q ^ (ε₁ * (a : ℝ))) * (Cr0 ^ 8 * q ^ (8 * ε₁ * (a : ℝ)))
        = Cρ * Cr0 ^ 8 * (q ^ (ε₁ * (a : ℝ)) * q ^ (8 * ε₁ * (a : ℝ))) := by ring
      _ = Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) := by rw [← Real.rpow_add hq0]; congr 2; ring
  let Y_bd : ℝ := (B_α * Cr0 * q ^ (ε₁ * (a : ℝ))) ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
    q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
    q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) *
    q ^ (f₀ + ℓ)
  have hY_bd : ∀ (ms : ↥P_all → Fin 6) (θ : V F J),
      ‖∑ Y ∈ S_Y, ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val‖ ≤ Y_bd :=
    fun ms θ => q_ndvd_inner_Y_bound hHa hτa hτ2H hj hvg hℓ_hi u s hu_le hs_le h2v hvS hgS hψ
      hF₀m hF₀d hQm hQd gpoly hgm hgd hGlcm_deg hQndvd hJj θ (β_row ms)
      (by positivity) hCdiv hε₁ (hβ_le ms) hdiv
  have hθ_bd : ∀ ms : ↥P_all → Fin 6,
      ‖∑ θ : V F J, ∑ Y ∈ S_Y, ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val‖ ≤
        q ^ J * Y_bd := fun ms => by
    calc _ ≤ ∑ θ : V F J, ‖∑ Y ∈ S_Y, _‖ := norm_sum_le _ _
      _ ≤ ∑ _θ : V F J, Y_bd := Finset.sum_le_sum fun θ _ => hY_bd ms θ
      _ = q ^ J * Y_bd := by rw [Finset.sum_const, Finset.card_univ, card_V, nsmul_eq_mul, Nat.cast_pow]
  have hms_bd : ∀ m : Fin M_F,
      ‖∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) * ∑ θ : V F J, ∑ Y ∈ S_Y, _‖ ≤ q ^ J * Y_bd := fun m => by
    calc _ ≤ ∑ ms : ↥P_all → Fin 6, ‖(P_prob m ms : ℂ) * _‖ := norm_sum_le _ _
      _ = ∑ ms : ↥P_all → Fin 6, P_prob m ms * ‖_‖ := Finset.sum_congr rfl fun ms _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (prod_sixthProb_nonneg hr₀_pos (hw_le_half m) ms)]
      _ ≤ ∑ ms : ↥P_all → Fin 6, P_prob m ms * (q ^ J * Y_bd) :=
          Finset.sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left (hθ_bd ms)
            (prod_sixthProb_nonneg hr₀_pos (hw_le_half m) ms)
      _ = (∑ ms : ↥P_all → Fin 6, P_prob m ms) * (q ^ J * Y_bd) := (Finset.sum_mul _ _ _).symm
      _ = q ^ J * Y_bd := by
          have hone : (∑ ms : ↥P_all → Fin 6, P_prob m ms) = 1 := by
            dsimp only [P_prob]
            convert prod_sixthProb_eq_one r₀ (fun π : ↥P_all => w m π.1)
          rw [hone, one_mul]
  have hm_bd : ‖∑ m : Fin M_F, ((z m)⁻¹ ^ i * ∏ π ∈ AsymmetricRough.factorSet (U_all * G_lcm), w m π) *
        ∑ ms : ↥P_all → Fin 6, (P_prob m ms : ℂ) * ∑ θ : V F J, ∑ Y ∈ S_Y,
          ∏ ν : Fin 4, rowZ (b := a - u ν - s ν) (h := H - u ν) ψ (gpoly ν) L (G_lcm / gpoly ν) θ.val a H (β_row ms ν) Y.val‖ ≤
      (M_F : ℝ) * (Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) * (q ^ J * Y_bd)) := by
    calc _ ≤ ∑ m : Fin M_F, ‖_ * _‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin M_F, (Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) * (q ^ J * Y_bd)) :=
          Finset.sum_le_sum fun m _ => by
            rw [norm_mul]
            exact mul_le_mul (hpref_bound m) (hms_bd m) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfin := mul_le_mul_of_nonneg_left hm_bd (show 0 ≤ (M_F : ℝ)⁻¹ * ((q ^ (f₀ + ℓ))⁻¹ * (q ^ J)⁻¹) by positivity)
  refine hfin.trans_eq ?_
  dsimp only [Y_bd]
  have hMF_ne : (M_F : ℝ) ≠ 0 := hMF_pos.ne'
  have hqL_ne : q ^ (f₀ + ℓ) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hqJ_ne : q ^ J ≠ 0 := pow_ne_zero _ hq0.ne'
  have hexp_q : q ^ (9 * ε₁ * (a : ℝ)) * (q ^ (ε₁ * (a : ℝ))) ^ 4 *
      q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) =
      q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (q ^ (ε₁ * (a : ℝ))) 4, ← Real.rpow_mul hq0.le,
      ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 1; push_cast; ring
  calc (M_F : ℝ)⁻¹ * ((q ^ (f₀ + ℓ))⁻¹ * (q ^ J)⁻¹) *
        ((M_F : ℝ) * (Cρ * Cr0 ^ 8 * q ^ (9 * ε₁ * (a : ℝ)) *
          (q ^ J * ((B_α * Cr0 * q ^ (ε₁ * (a : ℝ))) ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
            q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
            q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) *
            q ^ (f₀ + ℓ)))))
      = ((M_F : ℝ)⁻¹ * (M_F : ℝ)) * ((q ^ (f₀ + ℓ))⁻¹ * q ^ (f₀ + ℓ)) * ((q ^ J)⁻¹ * q ^ J) *
        (Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
          (q ^ (9 * ε₁ * (a : ℝ)) * (q ^ (ε₁ * (a : ℝ))) ^ 4 *
            q ^ (2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ))) *
          q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hMF_ne, inv_mul_cancel₀ hqL_ne, inv_mul_cancel₀ hqJ_ne, hexp_q]; ring


/-! ### Low-branch `Q ∣ D'` bound (`strong_diff_low_dvd`) -/

private noncomputable def canonF0 {F : Type*} [Field F]
    (A : F[X] × F[X] × F[X] × F[X]) (E : F[X]) : F[X] :=
  let D := lcm4 A.1 A.2.1 A.2.2.1 A.2.2.2
  let C := (A.1 * A.2.1 * A.2.2.1 * A.2.2.2) / D
  normalize (EuclideanDomain.gcd E (polyRad C))

private noncomputable def canonU {F : Type*} [Field F]
    (A : F[X] × F[X] × F[X] × F[X]) (E : F[X]) (ν : Fin 4) : F[X] :=
  let E' := E / canonF0 A E
  match ν with
  | 0 => normalize (EuclideanDomain.gcd E' A.1)
  | 1 => normalize (EuclideanDomain.gcd E' A.2.1)
  | 2 => normalize (EuclideanDomain.gcd E' A.2.2.1)
  | 3 => normalize (EuclideanDomain.gcd E' A.2.2.2)

private noncomputable def canonD' {F : Type*} [Field F]
    (A : F[X] × F[X] × F[X] × F[X]) (E : F[X]) : F[X] :=
  lcm4 (A.1 / canonU A E 0) (A.2.1 / canonU A E 1)
       (A.2.2.1 / canonU A E 2) (A.2.2.2 / canonU A E 3)

private theorem canon_split_spec {F : Type*} [Field F] [Fintype F]
    {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ E : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hEm : E.Monic) (hEsq : Squarefree E)
    (hED : E ∣ lcm4 A₁ A₂ A₃ A₄)
    (hEX : E ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄) :
    let Ap := (A₁, A₂, A₃, A₄)
    let F₀ := canonF0 Ap E
    let U₁ := canonU Ap E 0; let U₂ := canonU Ap E 1
    let U₃ := canonU Ap E 2; let U₄ := canonU Ap E 3
    let A'₁ := A₁ / U₁; let A'₂ := A₂ / U₂; let A'₃ := A₃ / U₃; let A'₄ := A₄ / U₄
    let r'₁ := r₁ / U₁; let r'₂ := r₂ / U₂; let r'₃ := r₃ / U₃; let r'₄ := r₄ / U₄
    let D' := canonD' Ap E
    let C := (A₁ * A₂ * A₃ * A₄) / lcm4 A₁ A₂ A₃ A₄
    F₀.Monic ∧ U₁.Monic ∧ U₂.Monic ∧ U₃.Monic ∧ U₄.Monic ∧
    A'₁.Monic ∧ A'₂.Monic ∧ A'₃.Monic ∧ A'₄.Monic ∧
    F₀ ∣ polyRad C ∧ Squarefree F₀ ∧
    Squarefree U₁ ∧ Squarefree U₂ ∧ Squarefree U₃ ∧ Squarefree U₄ ∧
    E = F₀ * U₁ * U₂ * U₃ * U₄ ∧
    A₁ = U₁ * A'₁ ∧ A₂ = U₂ * A'₂ ∧ A₃ = U₃ * A'₃ ∧ A₄ = U₄ * A'₄ ∧
    r₁ = U₁ * r'₁ ∧ r₂ = U₂ * r'₂ ∧ r₃ = U₃ * r'₃ ∧ r₄ = U₄ * r'₄ ∧
    lcm4 A₁ A₂ A₃ A₄ = U₁ * U₂ * U₃ * U₄ * D' ∧
    (A'₁ * A'₂ * A'₃ * A'₄) / D' = C ∧
    F₀ ∣ reducedNum A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ ∧
    reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ / E =
      reducedNum A'₁ A'₂ A'₃ A'₄ r'₁ r'₂ r'₃ r'₄ / F₀ ∧
    IsCoprime (U₁ * U₂ * U₃ * U₄) C ∧
    IsCoprime U₁ A₂ ∧ IsCoprime U₁ A₃ ∧ IsCoprime U₁ A₄ ∧
    IsCoprime U₂ A₁ ∧ IsCoprime U₂ A₃ ∧ IsCoprime U₂ A₄ ∧
    IsCoprime U₃ A₁ ∧ IsCoprime U₃ A₂ ∧ IsCoprime U₃ A₄ ∧
    IsCoprime U₄ A₁ ∧ IsCoprime U₄ A₂ ∧ IsCoprime U₄ A₃ := by
  dsimp only
  obtain ⟨F₀, U₁, U₂, U₃, U₄, A'₁, A'₂, A'₃, A'₄, r'₁, r'₂, r'₃, r'₄,
    hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4, hr1, hr2, hr3, hr4,
    hD_eq, hC_eq, hF0X', hXdiv, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩ :=
    sqfree_div_split_four h1 h2 h3 h4 hEm hEsq hED hEX
  set D := lcm4 A₁ A₂ A₃ A₄
  have hDm : D.Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  set C := (A₁ * A₂ * A₃ * A₄) / D
  have hCm : C.Monic := hDm.of_mul_monic_left
    ((EuclideanDomain.mul_div_cancel' hDm.ne_zero (lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero)).symm ▸
      (((h1.mul h2).mul h3).mul h4))
  have hE'C : IsCoprime (U₁ * U₂ * U₃ * U₄) (polyRad C) := by
    by_contra hnot
    obtain ⟨p, hpi, hpU, hpR⟩ := exists_irred_dvd_of_not_coprime hnot (((hU1m.mul hU2m).mul hU3m).mul hU4m).ne_zero
    have hpC : p ∣ C := hpR.trans (polyRad_dvd hCm.ne_zero)
    obtain ⟨s, t, hst⟩ := hUC
    exact hpi.not_isUnit (isUnit_of_dvd_one (by
      rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpU s) (dvd_mul_of_dvd_right hpC t)))
  have hF₀_eq : canonF0 (A₁, A₂, A₃, A₄) E = F₀ := by
    unfold canonF0; dsimp only
    have hraw : EuclideanDomain.gcd E (polyRad C) ≠ 0 :=
      fun hz => hEm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
    refine eq_of_monic_of_associated (Polynomial.monic_normalize hraw) hF₀m (associated_of_dvd_dvd ?_ ?_)
    · have hdE : normalize (EuclideanDomain.gcd E (polyRad C)) ∣ E :=
        (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hdR : normalize (EuclideanDomain.gcd E (polyRad C)) ∣ polyRad C :=
        (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have hdE' : normalize (EuclideanDomain.gcd E (polyRad C)) ∣ F₀ * (U₁ * U₂ * U₃ * U₄) := by
        refine hdE.trans ?_; rw [hE_eq]; exact ⟨1, by ring⟩
      exact (isCoprime_of_dvd_coprime hE'C.symm hdR).dvd_of_dvd_mul_right hdE'
    · exact (EuclideanDomain.dvd_gcd (hE_eq ▸ ⟨U₁ * U₂ * U₃ * U₄, by ring⟩) hF₀R).trans (normalize_associated _).symm.dvd
  have hEdiv : E / F₀ = U₁ * U₂ * U₃ * U₄ := mul_left_cancel₀ hF₀m.ne_zero (by
    rw [EuclideanDomain.mul_div_cancel' hF₀m.ne_zero (hE_eq ▸ ⟨U₁ * U₂ * U₃ * U₄, by ring⟩), hE_eq]; ring)
  have hU_eq : ∀ {Uν Aν Ub Uc Ud : F[X]}, Uν.Monic → Aν.Monic →
      U₁ * U₂ * U₃ * U₄ = Uν * (Ub * Uc * Ud) →
      Uν ∣ Aν → IsCoprime Ub Aν → IsCoprime Uc Aν → IsCoprime Ud Aν →
      normalize (EuclideanDomain.gcd (E / F₀) Aν) = Uν :=
    fun {Uν Aν Ub Uc Ud} hUm _ hUfac hUA hcb hcc hcd => by
      have hEFne : E / F₀ ≠ 0 := by rw [hEdiv]; exact (((hU1m.mul hU2m).mul hU3m).mul hU4m).ne_zero
      have hraw : EuclideanDomain.gcd (E / F₀) Aν ≠ 0 :=
        fun hz => hEFne (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      refine eq_of_monic_of_associated (Polynomial.monic_normalize hraw) hUm (associated_of_dvd_dvd ?_ ?_)
      · have hdE : normalize (EuclideanDomain.gcd (E / F₀) Aν) ∣ Uν * (Ub * Uc * Ud) := by
          rw [← hUfac, ← hEdiv]
          exact (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
        have hdA : normalize (EuclideanDomain.gcd (E / F₀) Aν) ∣ Aν :=
          (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
        exact (isCoprime_of_dvd_coprime ((hcb.mul_left hcc).mul_left hcd).symm hdA).dvd_of_dvd_mul_right hdE
      · exact (EuclideanDomain.dvd_gcd (by rw [hEdiv, hUfac]; exact dvd_mul_right _ _) hUA).trans (normalize_associated _).symm.dvd
  have hU1_eq : canonU (A₁, A₂, A₃, A₄) E 0 = U₁ := by
    unfold canonU; dsimp only; rw [hF₀_eq]
    exact hU_eq hU1m h1 (by ring) ⟨A'₁, hA1⟩ h21 h31 h41
  have hU2_eq : canonU (A₁, A₂, A₃, A₄) E 1 = U₂ := by
    unfold canonU; dsimp only; rw [hF₀_eq]
    exact hU_eq hU2m h2 (by ring) ⟨A'₂, hA2⟩ h12 h32 h42
  have hU3_eq : canonU (A₁, A₂, A₃, A₄) E 2 = U₃ := by
    unfold canonU; dsimp only; rw [hF₀_eq]
    exact hU_eq hU3m h3 (by ring) ⟨A'₃, hA3⟩ h13 h23 h43
  have hU4_eq : canonU (A₁, A₂, A₃, A₄) E 3 = U₄ := by
    unfold canonU; dsimp only; rw [hF₀_eq]
    exact hU_eq hU4m h4 (by ring) ⟨A'₄, hA4⟩ h14 h24 h34
  have hA'1_eq : A₁ / U₁ = A'₁ := mul_left_cancel₀ hU1m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU1m.ne_zero ⟨A'₁, hA1⟩, hA1])
  have hA'2_eq : A₂ / U₂ = A'₂ := mul_left_cancel₀ hU2m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU2m.ne_zero ⟨A'₂, hA2⟩, hA2])
  have hA'3_eq : A₃ / U₃ = A'₃ := mul_left_cancel₀ hU3m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU3m.ne_zero ⟨A'₃, hA3⟩, hA3])
  have hA'4_eq : A₄ / U₄ = A'₄ := mul_left_cancel₀ hU4m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU4m.ne_zero ⟨A'₄, hA4⟩, hA4])
  have hr'1_eq : r₁ / U₁ = r'₁ := mul_left_cancel₀ hU1m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU1m.ne_zero ⟨r'₁, hr1⟩, hr1])
  have hr'2_eq : r₂ / U₂ = r'₂ := mul_left_cancel₀ hU2m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU2m.ne_zero ⟨r'₂, hr2⟩, hr2])
  have hr'3_eq : r₃ / U₃ = r'₃ := mul_left_cancel₀ hU3m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU3m.ne_zero ⟨r'₃, hr3⟩, hr3])
  have hr'4_eq : r₄ / U₄ = r'₄ := mul_left_cancel₀ hU4m.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hU4m.ne_zero ⟨r'₄, hr4⟩, hr4])
  rw [hF₀_eq, hU1_eq, hU2_eq, hU3_eq, hU4_eq]
  unfold canonD'
  rw [hU1_eq, hU2_eq, hU3_eq, hU4_eq, hA'1_eq, hA'2_eq, hA'3_eq, hA'4_eq, hr'1_eq, hr'2_eq, hr'3_eq, hr'4_eq]
  exact ⟨hF₀m, hU1m, hU2m, hU3m, hU4m, hA'1m, hA'2m, hA'3m, hA'4m,
    hF₀R, hF₀sq, hU1sq, hU2sq, hU3sq, hU4sq, hE_eq,
    hA1, hA2, hA3, hA4, hr1, hr2, hr3, hr4,
    hD_eq, hC_eq, hF0X', hXdiv, hUC,
    h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩

private theorem polyRad_dvd_of_dvd {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, Irreducible p → p ∣ a → p ∣ b) : polyRad a ∣ b := by
  classical
  have hsub : AsymmetricRough.factorSet a ⊆ AsymmetricRough.factorSet b := fun p hp => by
    obtain ⟨hpi, hpm, hpa⟩ := (AsymmetricRough.mem_factorSet ha).mp hp
    exact (AsymmetricRough.mem_factorSet hb).mpr ⟨hpi, hpm, h p hpi hpa⟩
  unfold polyRad
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (polyRad_dvd hb)

private theorem addChar_norm_eq_one [Fintype F] (ψ : AddChar F ℂ) (x : F) : ‖ψ x‖ = 1 := by
  have hnsmul : (Fintype.card F) • x = 0 := by
    have h1 : (∑ y : F, (y + x)) = ∑ y : F, y :=
      Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at h1
    exact add_left_cancel (h1.trans (add_zero _).symm)
  have hpow : ψ x ^ Fintype.card F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hnsmul]
    exact AddChar.map_zero_eq_one ψ
  have hn : ‖ψ x‖ ^ Fintype.card F = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn

private theorem refl4Coeff_norm_le [Fintype F] {a H : ℕ} (ψ : AddChar F ℂ) (α : M F a → ℂ)
    {B_α : ℝ} (hBα : 0 ≤ B_α) (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (x₁ x₂ x₃ x₄ : M F a × V F H) :
    ‖refl4Coeff ψ α x₁ x₂ x₃ x₄‖ ≤ B_α ^ 4 := by
  have hrow : ∀ x : M F a × V F H, ‖reflCoeff ψ α x.1 x.2‖ ≤ B_α := fun x => by
    unfold reflCoeff
    split_ifs
    · rw [norm_zero]; exact hBα
    · rw [norm_mul, addChar_norm_eq_one, mul_one]; exact hα x.1
  unfold refl4Coeff
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  have h12 : ‖reflCoeff ψ α x₁.1 x₁.2‖ * ‖reflCoeff ψ α x₂.1 x₂.2‖ ≤ B_α * B_α :=
    mul_le_mul (hrow x₁) (hrow x₂) (norm_nonneg _) hBα
  have h34 : ‖reflCoeff ψ α x₃.1 x₃.2‖ * ‖reflCoeff ψ α x₄.1 x₄.2‖ ≤ B_α * B_α :=
    mul_le_mul (hrow x₃) (hrow x₄) (norm_nonneg _) hBα
  calc ‖reflCoeff ψ α x₁.1 x₁.2‖ * ‖reflCoeff ψ α x₂.1 x₂.2‖ * ‖reflCoeff ψ α x₃.1 x₃.2‖ * ‖reflCoeff ψ α x₄.1 x₄.2‖
      = (‖reflCoeff ψ α x₁.1 x₁.2‖ * ‖reflCoeff ψ α x₂.1 x₂.2‖) * (‖reflCoeff ψ α x₃.1 x₃.2‖ * ‖reflCoeff ψ α x₄.1 x₄.2‖) := by ring
    _ ≤ (B_α * B_α) * (B_α * B_α) := mul_le_mul h12 h34 (by positivity) (by positivity)
    _ = B_α ^ 4 := by ring

private theorem abs_moebius_le_one (p : F[X]) : |(moebius F p : ℝ)| ≤ 1 := by
  unfold moebius
  by_cases hsq : Squarefree p
  · rw [hsq.moebius_eq]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]; simp

private theorem norm_moebius_le_one (p : F[X]) : ‖(moebius F p : ℂ)‖ ≤ 1 := by
  have : ‖(moebius F p : ℂ)‖ = |(moebius F p : ℝ)| := by simp
  rw [this]; exact abs_moebius_le_one p

set_option maxHeartbeats 800000 in
private theorem strong_diff_low_dvd_bound [Fintype F]
    {a H B τ j i g e ℓ : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (_hτ0 : 0 < τ) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (hBτ : B + τ ≤ 2 * (a + H))
    (hj : j < τ) (hgi : g + i < τ)
    (hℓ_lo : min ((3 * a + H - B - j : ℕ) - (i : ℤ) - (e : ℤ))
        ((3 * a + H - B - j : ℕ) - (g : ℤ) + (i : ℤ)) ≤ (ℓ : ℤ))
    (hℓ_le_3a : ℓ ≤ 3 * a)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : M F a → ℂ)
    {B_α Cdiv Csm ε₁ : ℝ}
    (hBα : 0 ≤ B_α) (hCdiv : 1 ≤ Cdiv) (hCsm : 1 ≤ Csm) (hε₁ : 0 ≤ ε₁)
    (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hsm : ∀ (a' : ℕ) (M : F[X]) (s : ℕ), M ≠ 0 → s ≤ a' → M.natDegree ≤ 4 * a' →
      ((smoothCount (F := F) M s : ℕ) : ℝ) ≤ Csm * (Fintype.card F : ℝ) ^ (ε₁ * (a' : ℝ))) :
    let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
      (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
    let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
      (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
    let q : ℝ := Fintype.card F
    ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
      ∑ A ∈ A_g,
        let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        (smoothCount (F := F) D i : ℂ) *
        ∑ r ∈ R_all,
          let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
              X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0‖ ≤
      B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  let L_j := 3 * a + H - B - j
  have hLj_add : a - H + τ ≤ L_j + j := by dsimp only [L_j]; omega
  let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
    (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
  let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
    (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
  -- Index tuple `Big` of all valid `(A, r, E, Q, d)`.
  let Big : Finset ((M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X] × M F ℓ × F[X]) :=
    A_g.biUnion fun A => R_all.biUnion fun r =>
      let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
      if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
          X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
        ((squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e)).biUnion fun E =>
          ((Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E)).biUnion fun Q =>
            ((monicDivisors Q.val).filter (fun d => d ∣ X / E)).image fun d => (A, r, E, Q, d)
      else ∅
  -- Step 1: triangle inequality into `∑ t ∈ Big, q^d.natDegree`.
  have htri :
      ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
        ∑ A ∈ A_g,
          let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          (smoothCount (F := F) D i : ℂ) *
          ∑ r ∈ R_all,
            let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
              r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
            if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
              refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
              ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                (moebius F E : ℂ) *
                  (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                    ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                      ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                        (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0‖ ≤
      (q ^ i)⁻¹ * (B_α ^ 4 * (Csm * q ^ (ε₁ * (a : ℝ))) * (q ^ ℓ)⁻¹) *
        ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree := by
    have hsum_big : (∑ t ∈ Big, q ^ t.2.2.2.2.natDegree) =
        ∑ A ∈ A_g, ∑ r ∈ R_all,
          let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
              X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
              ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E), q ^ d.natDegree
          else 0 := by
      dsimp only [Big]
      rw [Finset.sum_biUnion (fun A₁ _ A₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
        simp only [Finset.mem_biUnion] at h1 h2
        obtain ⟨r₁, _, h1⟩ := h1; obtain ⟨r₂, _, h2⟩ := h2
        split_ifs at h1 with hc1
        · split_ifs at h2 with hc2
          · simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
            obtain ⟨_, _, _, _, _, _, rfl⟩ := h1
            obtain ⟨_, _, _, _, _, _, hEq⟩ := h2
            exact hne (congrArg Prod.fst hEq).symm
          · simp at h2
        · simp at h1)]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
        split_ifs at h1 with hc1
        · simp only [Finset.mem_biUnion, Finset.mem_image] at h1
          obtain ⟨_, _, _, _, _, _, rfl⟩ := h1
          split_ifs at h2 with hc2
          · simp only [Finset.mem_biUnion, Finset.mem_image] at h2
            obtain ⟨_, _, _, _, _, _, hEq⟩ := h2
            exact hne (congrArg (fun z => z.2.1) hEq).symm
          · simp at h2
        · simp at h1)]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hc
      · rw [Finset.sum_biUnion (fun E₁ _ E₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
          obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, hEq⟩ := h2
          exact hne (congrArg (fun z => z.2.2.1) hEq).symm)]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.sum_biUnion (fun Q₁ _ Q₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hEq⟩ := h2
          exact hne (congrArg (fun z => z.2.2.2.1) hEq).symm)]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [Finset.sum_image (fun d₁ _ d₂ _ hEq => congrArg (fun z => z.2.2.2.2) hEq)]
      · simp
    rw [hsum_big, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hassoc : (q ^ i)⁻¹ * (B_α ^ 4 * (Csm * q ^ (ε₁ * (a : ℝ))) * (q ^ ℓ)⁻¹) * ∑ A ∈ A_g, ∑ r ∈ R_all,
          (if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
              ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                  q ^ d.natDegree
           else 0) =
        (q ^ i)⁻¹ * (B_α ^ 4 * (Csm * q ^ (ε₁ * (a : ℝ))) * (q ^ ℓ)⁻¹ * ∑ A ∈ A_g, ∑ r ∈ R_all,
          (if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
              ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                  q ^ d.natDegree
           else 0)) := by ring
    rw [hassoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA => ?_)
    have hDm : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).Monic :=
      lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
    have hDd : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g :=
      (Finset.mem_filter.mp hA).2
    have hsm_A : ((smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℕ) : ℝ) ≤
        Csm * q ^ (ε₁ * (a : ℝ)) :=
      hsm a _ i hDm.ne_zero (by omega) (by omega)
    rw [norm_mul, Complex.norm_natCast, Finset.mul_sum]
    refine (mul_le_mul hsm_A (norm_sum_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    refine (Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum fun r _ => ?_)
    dsimp only
    split_ifs with hc
    · rw [norm_mul]
      have hrc := refl4Coeff_norm_le ψ α hBα hα (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2)
      have hE_bd :
          ‖∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter
                (fun E => E.natDegree = e),
              (moebius F E : ℂ) * (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                  ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                    (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)‖ ≤
          (q ^ ℓ)⁻¹ *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter
                (fun E => E.natDegree = e),
              ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                  q ^ d.natDegree := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun E _ => ?_)
        rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        have hQ_bd : ∀ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
            ‖∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree‖ ≤
            ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
              q ^ d.natDegree := fun Q _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => by
            rw [norm_mul, norm_pow, Complex.norm_natCast]
            exact (mul_le_mul_of_nonneg_right (norm_moebius_le_one _) (by positivity)).trans_eq (one_mul _))
        refine (mul_le_mul (norm_moebius_le_one E)
          (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hQ_bd)) (by positivity))
          (by positivity) zero_le_one).trans_eq (one_mul _)
      calc Csm * q ^ (ε₁ * (a : ℝ)) * (‖refl4Coeff _ _ _ _ _ _‖ * ‖_‖)
          ≤ Csm * q ^ (ε₁ * (a : ℝ)) * (B_α ^ 4 * ((q ^ ℓ)⁻¹ * _)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hrc hE_bd (norm_nonneg _) (by positivity)) (by positivity)
        _ = _ := by ring
    · rw [norm_zero, mul_zero, mul_zero]
  -- Step 2: partition `Big` by `u : Fin 4 → Fin (a + 1)` and `k : Fin (3 * a + 1)`.
  let Uk (u : Fin 4 → Fin (a + 1)) (k : Fin (3 * a + 1)) : ℝ :=
    let uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
    let dD' := 4 * a - g - uStar
    if (∀ ν, (u ν).val < H) ∧ uStar ≤ e ∧ e - uStar ≤ g ∧ k.val ≤ ℓ ∧ a - H + j < dD' then
      (q ^ k.val / q ^ ℓ) * q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ))) *
      ∑ A' ∈ (Finset.univ : Finset (M F (a - (u 0).val) × M F (a - (u 1).val) ×
          M F (a - (u 2).val) × M F (a - (u 3).val))).filter
          (fun A' => (lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val).natDegree = dD'),
        let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
        ∑ G ∈ (Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D'),
          ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D'),
            (((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                V F (H - (u 2).val) × V F (H - (u 3).val))).filter
              (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                  r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                  r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).card : ℝ)
    else 0
  let Fiber (u : Fin 4 → Fin (a + 1)) (k : Fin (3 * a + 1)) :=
    Big.filter fun t =>
      let Ap := (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val)
      t.2.2.2.2.natDegree = k.val ∧
      (∀ ν : Fin 4, (canonU Ap t.2.2.1 ν).natDegree = (u ν).val)
  have hBig_le : (q ^ ℓ)⁻¹ * (∑ t ∈ Big, q ^ t.2.2.2.2.natDegree) ≤
      ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1), Uk u k := by
    have hmem_unpack : ∀ t ∈ Big,
        let A := t.1; let r := t.2.1; let E := t.2.2.1; let Q := t.2.2.2.1; let d := t.2.2.2.2
        let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
        A ∈ A_g ∧ r ∈ R_all ∧ X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
        E.Monic ∧ Squarefree E ∧ E ∣ D ∧ E ∣ X ∧ E.natDegree = e ∧
        Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E ∧
        d.Monic ∧ d ∣ Q.val ∧ d ∣ X / E := fun t ht => by
      simp only [Big, Finset.mem_biUnion] at ht
      obtain ⟨A, hA, r, hr, hif⟩ := ht
      split_ifs at hif with hc
      · simp only [Finset.mem_biUnion, Finset.mem_image] at hif
        obtain ⟨E, hE, Q, hQ, d, hd, rfl⟩ := hif
        have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
        have hgne : EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
            (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ≠ 0 :=
          fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
        have hE1 := (mem_sqfreeMonicDiv_iff hgne).mp (Finset.mem_filter.mp hE).1
        have hdm := (mem_monicDivisors_iff Q.2.1.ne_zero).mp (Finset.mem_filter.mp hd).1
        exact ⟨hA, hr, hc.1, hc.2.1, hE1.1, hE1.2.1,
          hE1.2.2.trans (EuclideanDomain.gcd_dvd_left _ _),
          hE1.2.2.trans (EuclideanDomain.gcd_dvd_right _ _),
          (Finset.mem_filter.mp hE).2, (Finset.mem_filter.mp hQ).2,
          hdm.1, hdm.2, (Finset.mem_filter.mp hd).2⟩
      · simp at hif
    have hcov : (q ^ ℓ)⁻¹ * (∑ t ∈ Big, q ^ t.2.2.2.2.natDegree) =
        ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
          (q ^ k.val / q ^ ℓ) * ((Fiber u k).card : ℝ) := by
      have hterm : ∀ t ∈ Big, q ^ t.2.2.2.2.natDegree =
          ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
            if t ∈ Fiber u k then q ^ k.val else 0 := fun t ht => by
        obtain ⟨hA, hr, _, _, hEm, hEsq, hED, hEX, _, _, _, hdQ, _⟩ := hmem_unpack t ht
        have hrnz := (Finset.mem_filter.mp hr).2
        have hsp := canon_split_spec t.1.1.2.1 t.1.2.1.2.1 t.1.2.2.1.2.1 t.1.2.2.2.2.1 hEm hEsq hED hEX
        obtain ⟨_, hU0m, hU1m, hU2m, hU3m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hr0, hr1, hr2, hr3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp
        have hU_lt : ∀ ν : Fin 4, (canonU (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val) t.2.2.1 ν).natDegree < H := fun ν => by
          have hrow : ∀ {Uν rν : F[X]} (r'ν : F[X]), Uν.Monic → rν ≠ 0 → rν ∈ V F H → rν = Uν * r'ν → Uν.natDegree < H :=
            fun r'ν _ hrne hrV hreq => by
              have hlt := Polynomial.mem_degreeLT.mp hrV
              rw [degree_eq_natDegree hrne, Nat.cast_lt] at hlt
              exact lt_of_le_of_lt (natDegree_le_of_dvd ⟨r'ν, hreq⟩ hrne) hlt
          fin_cases ν
          · exact hrow _ hU0m hrnz.1 t.2.1.1.2 hr0
          · exact hrow _ hU1m hrnz.2.1 t.2.1.2.1.2 hr1
          · exact hrow _ hU2m hrnz.2.2.1 t.2.1.2.2.1.2 hr2
          · exact hrow _ hU3m hrnz.2.2.2 t.2.1.2.2.2.2 hr3
        let u₀ : Fin 4 → Fin (a + 1) := fun ν => ⟨(canonU (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val) t.2.2.1 ν).natDegree,
          by have := hU_lt ν; omega⟩
        have hkd : t.2.2.2.2.natDegree ≤ ℓ := by
          have := natDegree_le_of_dvd hdQ t.2.2.2.1.2.1.ne_zero; rwa [t.2.2.2.1.2.2] at this
        let k₀ : Fin (3 * a + 1) := ⟨t.2.2.2.2.natDegree, by omega⟩
        rw [Finset.sum_eq_single u₀]
        · rw [Finset.sum_eq_single k₀]
          · simp [Fiber, ht, u₀, k₀]
          · intro k _ hne; simp only [Fiber, Finset.mem_filter, ht, true_and]
            exact ite_eq_right fun h => hne (Fin.ext h.1.symm)
          · intro h; exact absurd (Finset.mem_univ k₀) h
        · intro u _ hne
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [Fiber, Finset.mem_filter, ht, true_and]
          exact ite_eq_right fun h => hne (funext fun ν => Fin.ext (h.2 ν).symm)
        · intro h; exact absurd (Finset.mem_univ u₀) h
      calc (q ^ ℓ)⁻¹ * ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree
          = (q ^ ℓ)⁻¹ * ∑ t ∈ Big, ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
              if t ∈ Fiber u k then q ^ k.val else 0 := by rw [Finset.sum_congr rfl hterm]
        _ = (q ^ ℓ)⁻¹ * ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
              ∑ t ∈ Big, if t ∈ Fiber u k then q ^ k.val else 0 := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1),
              (q ^ k.val / q ^ ℓ) * ((Fiber u k).card : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter, show Big.filter (· ∈ Fiber u k) = Fiber u k by
              ext t; simp [Fiber], Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
    refine hcov.le.trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => ?_)
    dsimp only [Uk]
    by_cases hne : (Fiber u k).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨ht₀B, hk0, hu0⟩ := Finset.mem_filter.mp ht₀
      obtain ⟨hA0, hr0, hX0ne, hX0V, hE0m, hE0sq, hE0D, hE0X, hE0d, hQ0d, _, hd0Q, _⟩ := hmem_unpack t₀ ht₀B
      have hr0nz := (Finset.mem_filter.mp hr0).2
      have hsp0 := canon_split_spec t₀.1.1.2.1 t₀.1.2.1.2.1 t₀.1.2.2.1.2.1 t₀.1.2.2.2.2.1 hE0m hE0sq hE0D hE0X
      obtain ⟨hF₀0m, hU00m, hU01m, hU02m, hU03m, hA'00m, hA'01m, hA'02m, hA'03m,
        hF₀0R, _, _, _, _, _, hE0eq, hA01, hA02, hA03, hA04, hr01, hr02, hr03, hr04,
        hD0eq, hC0eq, hF₀0X', hX0div, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp0
      set Ap0 := (t₀.1.1.val, t₀.1.2.1.val, t₀.1.2.2.1.val, t₀.1.2.2.2.val)
      set uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
      set dD' := 4 * a - g - uStar
      have hu_lt : ∀ ν : Fin 4, (u ν).val < H := fun ν => by
        rw [← hu0 ν]
        have hrow : ∀ {Uν rν : F[X]} (r'ν : F[X]), Uν.Monic → rν ≠ 0 → rν ∈ V F H → rν = Uν * r'ν → Uν.natDegree < H :=
          fun r'ν _ hrne hrV hreq => by
            have hlt := Polynomial.mem_degreeLT.mp hrV
            rw [degree_eq_natDegree hrne, Nat.cast_lt] at hlt
            exact lt_of_le_of_lt (natDegree_le_of_dvd ⟨r'ν, hreq⟩ hrne) hlt
        fin_cases ν
        · exact hrow _ hU00m hr0nz.1 t₀.2.1.1.2 hr01
        · exact hrow _ hU01m hr0nz.2.1 t₀.2.1.2.1.2 hr02
        · exact hrow _ hU02m hr0nz.2.2.1 t₀.2.1.2.2.1.2 hr03
        · exact hrow _ hU03m hr0nz.2.2.2 t₀.2.1.2.2.2.2 hr04
      have he_eq0 : (canonF0 Ap0 t₀.2.2.1).natDegree + uStar = e := by
        have hd := congrArg natDegree hE0eq
        rw [(((hF₀0m.mul hU00m).mul hU01m).mul hU02m).natDegree_mul hU03m,
          ((hF₀0m.mul hU00m).mul hU01m).natDegree_mul hU02m,
          (hF₀0m.mul hU00m).natDegree_mul hU01m, hF₀0m.natDegree_mul hU00m,
          hu0 0, hu0 1, hu0 2, hu0 3, hE0d] at hd
        dsimp only [uStar]; omega
      have hD0m : (lcm4 t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val).Monic :=
        lcm4_monic t₀.1.1.2.1.ne_zero t₀.1.2.1.2.1.ne_zero t₀.1.2.2.1.2.1.ne_zero t₀.1.2.2.2.2.1.ne_zero
      have hD'0m : (canonD' Ap0 t₀.2.2.1).Monic :=
        lcm4_monic hA'00m.ne_zero hA'01m.ne_zero hA'02m.ne_zero hA'03m.ne_zero
      have hC0m : ((t₀.1.1.val * t₀.1.2.1.val * t₀.1.2.2.1.val * t₀.1.2.2.2.val) /
          lcm4 t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val).Monic :=
        hD0m.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' hD0m.ne_zero
          (lcm4_dvd_prod4 t₀.1.1.2.1.ne_zero t₀.1.2.1.2.1.ne_zero t₀.1.2.2.1.2.1.ne_zero t₀.1.2.2.2.2.1.ne_zero)).symm ▸
          (((t₀.1.1.2.1.mul t₀.1.2.1.2.1).mul t₀.1.2.2.1.2.1).mul t₀.1.2.2.2.2.1))
      have hC0d : ((t₀.1.1.val * t₀.1.2.1.val * t₀.1.2.2.1.val * t₀.1.2.2.2.val) /
          lcm4 t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val).natDegree = g := by
        have hm := EuclideanDomain.mul_div_cancel' hD0m.ne_zero
          (lcm4_dvd_prod4 t₀.1.1.2.1.ne_zero t₀.1.2.1.2.1.ne_zero t₀.1.2.2.1.2.1.ne_zero t₀.1.2.2.2.2.1.ne_zero)
        have hd := congrArg natDegree hm
        rw [hD0m.natDegree_mul hC0m, (Finset.mem_filter.mp hA0).2,
          ((t₀.1.1.2.1.mul t₀.1.2.1.2.1).mul t₀.1.2.2.1.2.1).natDegree_mul t₀.1.2.2.2.2.1,
          (t₀.1.1.2.1.mul t₀.1.2.1.2.1).natDegree_mul t₀.1.2.2.1.2.1,
          t₀.1.1.2.1.natDegree_mul t₀.1.2.1.2.1, t₀.1.1.2.2, t₀.1.2.1.2.2, t₀.1.2.2.1.2.2, t₀.1.2.2.2.2.2] at hd
        omega
      have hf_le_g : e - uStar ≤ g := by
        have h1 : (canonF0 Ap0 t₀.2.2.1).natDegree ≤ (polyRad _).natDegree :=
          natDegree_le_of_dvd hF₀0R (polyRad_monic _).ne_zero
        have h2 : (polyRad _).natDegree ≤ g :=
          (natDegree_le_of_dvd (polyRad_dvd hC0m.ne_zero) hC0m.ne_zero).trans_eq hC0d
        omega
      have hkℓ : k.val ≤ ℓ := by
        rw [← hk0]; have := natDegree_le_of_dvd hd0Q t₀.2.2.2.1.2.1.ne_zero; rwa [t₀.2.2.2.1.2.2] at this
      have hD'0d : (canonD' Ap0 t₀.2.2.1).natDegree = dD' := by
        have hd := congrArg natDegree hD0eq
        rw [(((hU00m.mul hU01m).mul hU02m).mul hU03m).natDegree_mul hD'0m,
          ((hU00m.mul hU01m).mul hU02m).natDegree_mul hU03m,
          (hU00m.mul hU01m).natDegree_mul hU02m, hU00m.natDegree_mul hU01m,
          hu0 0, hu0 1, hu0 2, hu0 3, (Finset.mem_filter.mp hA0).2] at hd
        dsimp only [dD', uStar]; omega
      have hX'0ne : reducedNum (t₀.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
          (t₀.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3)
          (t₀.2.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.2.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
          (t₀.2.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.2.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3) ≠ 0 := by
        intro hz
        have hq0 : reducedNum t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val
            t₀.2.1.1.val t₀.2.1.2.1.val t₀.2.1.2.2.1.val t₀.2.1.2.2.2.val / t₀.2.2.1 = 0 := by
          rw [hX0div, hz, EuclideanDomain.zero_div]
        have := EuclideanDomain.mul_div_cancel' hE0m.ne_zero hE0X
        rw [hq0, mul_zero] at this; exact hX0ne this.symm
      have hX'0V : reducedNum (t₀.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
          (t₀.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3)
          (t₀.2.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.2.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
          (t₀.2.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.2.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3) ∈
            V F (dD' + H - a - j) := by
        have hXeq : reducedNum t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val
            t₀.2.1.1.val t₀.2.1.2.1.val t₀.2.1.2.2.1.val t₀.2.1.2.2.2.val =
            (canonU Ap0 t₀.2.2.1 0 * canonU Ap0 t₀.2.2.1 1 * canonU Ap0 t₀.2.2.1 2 * canonU Ap0 t₀.2.2.1 3) *
            reducedNum (t₀.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
              (t₀.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3)
              (t₀.2.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.2.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
              (t₀.2.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.2.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3) := by
          have h1 := EuclideanDomain.mul_div_cancel' hE0m.ne_zero hE0X
          have h2 := EuclideanDomain.mul_div_cancel' hF₀0m.ne_zero hF₀0X'
          calc _ = t₀.2.2.1 * (reducedNum t₀.1.1.val t₀.1.2.1.val t₀.1.2.2.1.val t₀.1.2.2.2.val
                  t₀.2.1.1.val t₀.2.1.2.1.val t₀.2.1.2.2.1.val t₀.2.1.2.2.2.val / t₀.2.2.1) := h1.symm
            _ = (canonU Ap0 t₀.2.2.1 0 * canonU Ap0 t₀.2.2.1 1 * canonU Ap0 t₀.2.2.1 2 * canonU Ap0 t₀.2.2.1 3) *
                  (canonF0 Ap0 t₀.2.2.1 * (reducedNum (t₀.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
                    (t₀.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3)
                    (t₀.2.1.1.val / canonU Ap0 t₀.2.2.1 0) (t₀.2.1.2.1.val / canonU Ap0 t₀.2.2.1 1)
                    (t₀.2.1.2.2.1.val / canonU Ap0 t₀.2.2.1 2) (t₀.2.1.2.2.2.val / canonU Ap0 t₀.2.2.1 3) / canonF0 Ap0 t₀.2.2.1)) := by
                dsimp only [Ap0]; rw [hX0div]
                conv_lhs => arg 1; rw [hE0eq]
                ring
            _ = _ := by rw [h2]
        have hlt := Polynomial.mem_degreeLT.mp hX0V
        rw [hXeq, degree_eq_natDegree (mul_ne_zero (((hU00m.mul hU01m).mul hU02m).mul hU03m).ne_zero hX'0ne),
          natDegree_mul (((hU00m.mul hU01m).mul hU02m).mul hU03m).ne_zero hX'0ne,
          ((hU00m.mul hU01m).mul hU02m).natDegree_mul hU03m,
          (hU00m.mul hU01m).natDegree_mul hU02m, hU00m.natDegree_mul hU01m,
          hu0 0, hu0 1, hu0 2, hu0 3, Nat.cast_lt] at hlt
        refine Polynomial.mem_degreeLT.mpr ?_
        rw [degree_eq_natDegree hX'0ne, Nat.cast_lt]; dsimp only [dD', uStar]; omega
      have hdD_pos : a - H + j < dD' := by
        have hlt := Polynomial.mem_degreeLT.mp hX'0V
        rw [degree_eq_natDegree hX'0ne, Nat.cast_lt] at hlt; omega
      have hcond : (∀ ν, (u ν).val < H) ∧ uStar ≤ e ∧ e - uStar ≤ g ∧ k.val ≤ ℓ ∧ a - H + j < dD' :=
        ⟨hu_lt, by omega, hf_le_g, hkℓ, hdD_pos⟩
      rw [ite_eq_left hcond]
      -- Now inject `Fiber u k` into `(U_0..U_3, A', G, Q, r', F₀)`!
      let S_A := (Finset.univ : Finset (M F (a - (u 0).val) × M F (a - (u 1).val) ×
          M F (a - (u 2).val) × M F (a - (u 3).val))).filter
        (fun A' => (lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val).natDegree = dD')
      let S_U := (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val))
      let Target := S_U ×ˢ S_A.biUnion fun A' =>
        let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
        (monicDivisors D').biUnion fun F₀ =>
          ((Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D')).biUnion fun G =>
            ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D')).biUnion fun Q =>
              ((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                  V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                    r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                  reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                    r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).image
                fun r' => (A', F₀, G, Q, r')
      have hcard_le : (Fiber u k).card ≤ Target.card := by
        let φ (t : (M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X] × M F ℓ × F[X]) :
            (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val) ×
            ((M F (a - (u 0).val) × M F (a - (u 1).val) × M F (a - (u 2).val) × M F (a - (u 3).val)) ×
              F[X] × M F k.val × M F ℓ ×
              (V F (H - (u 0).val) × V F (H - (u 1).val) × V F (H - (u 2).val) × V F (H - (u 3).val))) :=
          let Ap := (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val)
          let mkM {n : ℕ} (p : F[X]) : M F n :=
            if h : p ∈ M F n then ⟨p, h⟩ else ⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩
          let mkV {n : ℕ} (p : F[X]) : V F n :=
            if h : p ∈ V F n then ⟨p, h⟩ else 0
          ((mkM (canonU Ap t.2.2.1 0), mkM (canonU Ap t.2.2.1 1),
            mkM (canonU Ap t.2.2.1 2), mkM (canonU Ap t.2.2.1 3)),
           ((mkM (t.1.1.val / canonU Ap t.2.2.1 0), mkM (t.1.2.1.val / canonU Ap t.2.2.1 1),
             mkM (t.1.2.2.1.val / canonU Ap t.2.2.1 2), mkM (t.1.2.2.2.val / canonU Ap t.2.2.1 3)),
            canonF0 Ap t.2.2.1, mkM t.2.2.2.2, t.2.2.2.1,
            (mkV (t.2.1.1.val / canonU Ap t.2.2.1 0), mkV (t.2.1.2.1.val / canonU Ap t.2.2.1 1),
             mkV (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2), mkV (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3))))
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro t ht
          obtain ⟨htB, htk, htu⟩ := Finset.mem_filter.mp ht
          obtain ⟨hA, hr, hXne, hXV, hEm, hEsq, hED, hEX, _, hQd, hdm, hdQ, hdX⟩ := hmem_unpack t htB
          have hrnz := (Finset.mem_filter.mp hr).2
          have hsp := canon_split_spec t.1.1.2.1 t.1.2.1.2.1 t.1.2.2.1.2.1 t.1.2.2.2.2.1 hEm hEsq hED hEX
          obtain ⟨hF₀m, hU0m, hU1m, hU2m, hU3m, hA'0m, hA'1m, hA'2m, hA'3m,
            hF₀R, _, _, _, _, _, hEeq_t, hA1, hA2, hA3, hA4, hr1, hr2, hr3, hr4,
            hDeq, hCeq_t, hF₀X', hXdiv, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp
          set Ap := (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val)
          have hUmem : ∀ ν : Fin 4, canonU Ap t.2.2.1 ν ∈ M F (u ν).val := fun ν => by
            fin_cases ν; exact ⟨hU0m, htu 0⟩; exact ⟨hU1m, htu 1⟩; exact ⟨hU2m, htu 2⟩; exact ⟨hU3m, htu 3⟩
          have hA'mem0 : t.1.1.val / canonU Ap t.2.2.1 0 ∈ M F (a - (u 0).val) := ⟨hA'0m, by
            have := congrArg natDegree hA1; rw [hU0m.natDegree_mul hA'0m, htu 0, t.1.1.2.2] at this; omega⟩
          have hA'mem1 : t.1.2.1.val / canonU Ap t.2.2.1 1 ∈ M F (a - (u 1).val) := ⟨hA'1m, by
            have := congrArg natDegree hA2; rw [hU1m.natDegree_mul hA'1m, htu 1, t.1.2.1.2.2] at this; omega⟩
          have hA'mem2 : t.1.2.2.1.val / canonU Ap t.2.2.1 2 ∈ M F (a - (u 2).val) := ⟨hA'2m, by
            have := congrArg natDegree hA3; rw [hU2m.natDegree_mul hA'2m, htu 2, t.1.2.2.1.2.2] at this; omega⟩
          have hA'mem3 : t.1.2.2.2.val / canonU Ap t.2.2.1 3 ∈ M F (a - (u 3).val) := ⟨hA'3m, by
            have := congrArg natDegree hA4; rw [hU3m.natDegree_mul hA'3m, htu 3, t.1.2.2.2.2.2] at this; omega⟩
          have hr'mem : ∀ {Uν rν : F[X]} {uν : ℕ}, Uν.Monic → Uν.natDegree = uν →
              rν ≠ 0 → rν ∈ V F H → rν = Uν * (rν / Uν) → rν / Uν ∈ V F (H - uν) :=
            fun {Uν rν uν} hUm hUd hrne hrV hreq => by
              have hqne : rν / Uν ≠ 0 := fun hz => by rw [hz, mul_zero] at hreq; exact hrne hreq
              have hlt := Polynomial.mem_degreeLT.mp hrV
              rw [hreq, degree_eq_natDegree (mul_ne_zero hUm.ne_zero hqne), natDegree_mul hUm.ne_zero hqne, hUd, Nat.cast_lt] at hlt
              exact Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hqne, Nat.cast_lt]; omega)
          have hr'0 := hr'mem hU0m (htu 0) hrnz.1 t.2.1.1.2 hr1
          have hr'1 := hr'mem hU1m (htu 1) hrnz.2.1 t.2.1.2.1.2 hr2
          have hr'2 := hr'mem hU2m (htu 2) hrnz.2.2.1 t.2.1.2.2.1.2 hr3
          have hr'3 := hr'mem hU3m (htu 3) hrnz.2.2.2 t.2.1.2.2.2.2 hr4
          have hdm_mem : t.2.2.2.2 ∈ M F k.val := ⟨hdm, htk⟩
          have hD'm : (canonD' Ap t.2.2.1).Monic := lcm4_monic hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
          have hD'd : (canonD' Ap t.2.2.1).natDegree = dD' := by
            have hd := congrArg natDegree hDeq
            rw [(((hU0m.mul hU1m).mul hU2m).mul hU3m).natDegree_mul hD'm,
              ((hU0m.mul hU1m).mul hU2m).natDegree_mul hU3m,
              (hU0m.mul hU1m).natDegree_mul hU2m, hU0m.natDegree_mul hU1m,
              htu 0, htu 1, htu 2, htu 3, (Finset.mem_filter.mp hA).2] at hd
            dsimp only [dD', uStar]; omega
          have hDm := lcm4_monic t.1.1.2.1.ne_zero t.1.2.1.2.1.ne_zero t.1.2.2.1.2.1.ne_zero t.1.2.2.2.2.1.ne_zero
          have hCm : ((t.1.1.val * t.1.2.1.val * t.1.2.2.1.val * t.1.2.2.2.val) /
              lcm4 t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val).Monic :=
            hDm.of_mul_monic_left ((EuclideanDomain.mul_div_cancel' hDm.ne_zero
              (lcm4_dvd_prod4 t.1.1.2.1.ne_zero t.1.2.1.2.1.ne_zero t.1.2.2.1.2.1.ne_zero t.1.2.2.2.2.1.ne_zero)).symm ▸
              (((t.1.1.2.1.mul t.1.2.1.2.1).mul t.1.2.2.1.2.1).mul t.1.2.2.2.2.1))
          have hF₀D' : canonF0 Ap t.2.2.1 ∈ monicDivisors (canonD' Ap t.2.2.1) := by
            refine (mem_monicDivisors_iff hD'm.ne_zero).mpr ⟨hF₀m, hF₀R.trans ?_⟩
            refine polyRad_dvd_of_dvd hCm.ne_zero hD'm.ne_zero fun p hpi hpC => ?_
            have hpP : p ∣ (t.1.1.val / canonU Ap t.2.2.1 0) * (t.1.2.1.val / canonU Ap t.2.2.1 1) *
                (t.1.2.2.1.val / canonU Ap t.2.2.1 2) * (t.1.2.2.2.val / canonU Ap t.2.2.1 3) := by
              rw [← hCeq_t] at hpC
              exact hpC.trans (by
                have hm := EuclideanDomain.mul_div_cancel' hD'm.ne_zero
                  (lcm4_dvd_prod4 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero)
                exact ⟨canonD' Ap t.2.2.1, hm.symm.trans (mul_comm _ _)⟩)
            obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
            rcases hpi.prime.dvd_mul.mp hpP with h123 | h4d
            · rcases hpi.prime.dvd_mul.mp h123 with h12d | h3d
              · rcases hpi.prime.dvd_mul.mp h12d with h1d | h2d
                · exact h1d.trans e1
                · exact h2d.trans e2
              · exact h3d.trans e3
            · exact h4d.trans e4
          have hdX' : t.2.2.2.2 ∣ reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
              (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
              (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
              (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) := by
            rw [hXdiv] at hdX
            exact hdX.trans ⟨canonF0 Ap t.2.2.1, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF₀X']⟩
          have hX'V : reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
              (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
              (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
              (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) ∈
                V F (dD' + H - a - j) := by
            have hX'ne : reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
                (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
                (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
                (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) ≠ 0 := fun hz => by
              have h0 : reducedNum t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val
                  t.2.1.1.val t.2.1.2.1.val t.2.1.2.2.1.val t.2.1.2.2.2.val / t.2.2.1 = 0 := by
                rw [hXdiv, hz, EuclideanDomain.zero_div]
              have := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
              rw [h0, mul_zero] at this; exact hXne this.symm
            have hXeq : reducedNum t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val
                t.2.1.1.val t.2.1.2.1.val t.2.1.2.2.1.val t.2.1.2.2.2.val =
                (canonU Ap t.2.2.1 0 * canonU Ap t.2.2.1 1 * canonU Ap t.2.2.1 2 * canonU Ap t.2.2.1 3) *
                reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
                  (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
                  (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
                  (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) := by
              have h1 := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
              have h2 := EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF₀X'
              calc _ = t.2.2.1 * (reducedNum t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val
                      t.2.1.1.val t.2.1.2.1.val t.2.1.2.2.1.val t.2.1.2.2.2.val / t.2.2.1) := h1.symm
                _ = (canonU Ap t.2.2.1 0 * canonU Ap t.2.2.1 1 * canonU Ap t.2.2.1 2 * canonU Ap t.2.2.1 3) *
                      (canonF0 Ap t.2.2.1 * (reducedNum (t.1.1.val / canonU Ap t.2.2.1 0) (t.1.2.1.val / canonU Ap t.2.2.1 1)
                        (t.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.1.2.2.2.val / canonU Ap t.2.2.1 3)
                        (t.2.1.1.val / canonU Ap t.2.2.1 0) (t.2.1.2.1.val / canonU Ap t.2.2.1 1)
                        (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) / canonF0 Ap t.2.2.1)) := by
                    dsimp only [Ap]; rw [hXdiv]
                    conv_lhs => arg 1; rw [hEeq_t]
                    ring
                _ = _ := by rw [h2]
            have hlt := Polynomial.mem_degreeLT.mp hXV
            rw [hXeq, degree_eq_natDegree (mul_ne_zero (((hU0m.mul hU1m).mul hU2m).mul hU3m).ne_zero hX'ne),
              natDegree_mul (((hU0m.mul hU1m).mul hU2m).mul hU3m).ne_zero hX'ne,
              ((hU0m.mul hU1m).mul hU2m).natDegree_mul hU3m,
              (hU0m.mul hU1m).natDegree_mul hU2m, hU0m.natDegree_mul hU1m,
              htu 0, htu 1, htu 2, htu 3, Nat.cast_lt] at hlt
            refine Polynomial.mem_degreeLT.mpr ?_
            rw [degree_eq_natDegree hX'ne, Nat.cast_lt]; dsimp only [dD', uStar]; omega
          dsimp only [Target, φ]
          let mkM' {n : ℕ} (p : F[X]) : M F n :=
            if h : p ∈ M F n then ⟨p, h⟩ else ⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩
          let mkV' {n : ℕ} (p : F[X]) : V F n :=
            if h : p ∈ V F n then ⟨p, h⟩ else 0
          have hm0 : mkM' (t.1.1.val / canonU Ap t.2.2.1 0) = ⟨t.1.1.val / canonU Ap t.2.2.1 0, hA'mem0⟩ := dite_eq_left hA'mem0
          have hm1 : mkM' (t.1.2.1.val / canonU Ap t.2.2.1 1) = ⟨t.1.2.1.val / canonU Ap t.2.2.1 1, hA'mem1⟩ := dite_eq_left hA'mem1
          have hm2 : mkM' (t.1.2.2.1.val / canonU Ap t.2.2.1 2) = ⟨t.1.2.2.1.val / canonU Ap t.2.2.1 2, hA'mem2⟩ := dite_eq_left hA'mem2
          have hm3 : mkM' (t.1.2.2.2.val / canonU Ap t.2.2.1 3) = ⟨t.1.2.2.2.val / canonU Ap t.2.2.1 3, hA'mem3⟩ := dite_eq_left hA'mem3
          have hmd : mkM' t.2.2.2.2 = ⟨t.2.2.2.2, hdm_mem⟩ := dite_eq_left hdm_mem
          have hv0 : mkV' (t.2.1.1.val / canonU Ap t.2.2.1 0) = ⟨t.2.1.1.val / canonU Ap t.2.2.1 0, hr'0⟩ := dite_eq_left hr'0
          have hv1 : mkV' (t.2.1.2.1.val / canonU Ap t.2.2.1 1) = ⟨t.2.1.2.1.val / canonU Ap t.2.2.1 1, hr'1⟩ := dite_eq_left hr'1
          have hv2 : mkV' (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2) = ⟨t.2.1.2.2.1.val / canonU Ap t.2.2.1 2, hr'2⟩ := dite_eq_left hr'2
          have hv3 : mkV' (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3) = ⟨t.2.1.2.2.2.val / canonU Ap t.2.2.1 3, hr'3⟩ := dite_eq_left hr'3
          change ((mkM' _, mkM' _, mkM' _, mkM' _),
            ((mkM' (t.1.1.val / canonU Ap t.2.2.1 0), mkM' (t.1.2.1.val / canonU Ap t.2.2.1 1),
              mkM' (t.1.2.2.1.val / canonU Ap t.2.2.1 2), mkM' (t.1.2.2.2.val / canonU Ap t.2.2.1 3)),
             canonF0 Ap t.2.2.1, mkM' t.2.2.2.2, t.2.2.2.1,
             (mkV' (t.2.1.1.val / canonU Ap t.2.2.1 0), mkV' (t.2.1.2.1.val / canonU Ap t.2.2.1 1),
              mkV' (t.2.1.2.2.1.val / canonU Ap t.2.2.1 2), mkV' (t.2.1.2.2.2.val / canonU Ap t.2.2.1 3)))) ∈ _
          rw [hm0, hm1, hm2, hm3, hmd, hv0, hv1, hv2, hv3]
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
          refine Finset.mem_biUnion.mpr
            ⟨(⟨t.1.1.val / canonU Ap t.2.2.1 0, hA'mem0⟩, ⟨t.1.2.1.val / canonU Ap t.2.2.1 1, hA'mem1⟩,
              ⟨t.1.2.2.1.val / canonU Ap t.2.2.1 2, hA'mem2⟩, ⟨t.1.2.2.2.val / canonU Ap t.2.2.1 3, hA'mem3⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'd⟩, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨canonF0 Ap t.2.2.1, hF₀D', ?_⟩
          refine Finset.mem_biUnion.mpr ⟨⟨t.2.2.2.2, hdm_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdQ.trans hQd⟩, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨t.2.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdQ, hQd⟩, ?_⟩
          exact Finset.mem_image.mpr
            ⟨(⟨t.2.1.1.val / canonU Ap t.2.2.1 0, hr'0⟩, ⟨t.2.1.2.1.val / canonU Ap t.2.2.1 1, hr'1⟩,
              ⟨t.2.1.2.2.1.val / canonU Ap t.2.2.1 2, hr'2⟩, ⟨t.2.1.2.2.2.val / canonU Ap t.2.2.1 3, hr'3⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdX', hX'V⟩, rfl⟩
        · intro t₁ ht₁ t₂ ht₂ hEq
          obtain ⟨ht₁B, htk1, htu1⟩ := Finset.mem_filter.mp ht₁
          obtain ⟨ht₂B, htk2, htu2⟩ := Finset.mem_filter.mp ht₂
          obtain ⟨_, hr1, _, _, hE1m, hE1sq, hE1D, hE1X, _, _, hd1m, _, _⟩ := hmem_unpack t₁ ht₁B
          obtain ⟨_, hr2, _, _, hE2m, hE2sq, hE2D, hE2X, _, _, hd2m, _, _⟩ := hmem_unpack t₂ ht₂B
          have hsp1 := canon_split_spec t₁.1.1.2.1 t₁.1.2.1.2.1 t₁.1.2.2.1.2.1 t₁.1.2.2.2.2.1 hE1m hE1sq hE1D hE1X
          have hsp2 := canon_split_spec t₂.1.1.2.1 t₂.1.2.1.2.1 t₂.1.2.2.1.2.1 t₂.1.2.2.2.2.1 hE2m hE2sq hE2D hE2X
          have hval : ∀ {n : ℕ} (p : F[X]), p ∈ M F n → (if h : p ∈ M F n then (⟨p, h⟩ : M F n) else ⟨X ^ n, monic_X_pow n, natDegree_X_pow n⟩).val = p :=
            fun p hp => by rw [dite_eq_left hp]
          have hvalV : ∀ {n : ℕ} (p : F[X]), p ∈ V F n → (if h : p ∈ V F n then (⟨p, h⟩ : V F n) else 0).val = p :=
            fun p hp => by rw [dite_eq_left hp]
          obtain ⟨_, h1U0, h1U1, h1U2, h1U3, h1A0, h1A1, h1A2, h1A3, _, _, _, _, _, _, h1E,
            h1Ae0, h1Ae1, h1Ae2, h1Ae3, h1re0, h1re1, h1re2, h1re3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp1
          obtain ⟨_, h2U0, h2U1, h2U2, h2U3, h2A0, h2A1, h2A2, h2A3, _, _, _, _, _, _, h2E,
            h2Ae0, h2Ae1, h2Ae2, h2Ae3, h2re0, h2re1, h2re2, h2re3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsp2
          have hUn1 : ∀ ν : Fin 4, canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 ν ∈ M F (u ν).val := fun ν => by
            fin_cases ν; exact ⟨h1U0, htu1 0⟩; exact ⟨h1U1, htu1 1⟩; exact ⟨h1U2, htu1 2⟩; exact ⟨h1U3, htu1 3⟩
          have hUn2 : ∀ ν : Fin 4, canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 ν ∈ M F (u ν).val := fun ν => by
            fin_cases ν; exact ⟨h2U0, htu2 0⟩; exact ⟨h2U1, htu2 1⟩; exact ⟨h2U2, htu2 2⟩; exact ⟨h2U3, htu2 3⟩
          dsimp only [φ] at hEq
          have hU0e : canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 0 =
              canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 0 := by
            have := congrArg (fun z => z.1.1.val) hEq; rwa [hval _ (hUn1 0), hval _ (hUn2 0)] at this
          have hU1e : canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 1 =
              canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 1 := by
            have := congrArg (fun z => z.1.2.1.val) hEq; rwa [hval _ (hUn1 1), hval _ (hUn2 1)] at this
          have hU2e : canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 2 =
              canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 2 := by
            have := congrArg (fun z => z.1.2.2.1.val) hEq; rwa [hval _ (hUn1 2), hval _ (hUn2 2)] at this
          have hU3e : canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 3 =
              canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 3 := by
            have := congrArg (fun z => z.1.2.2.2.val) hEq; rwa [hval _ (hUn1 3), hval _ (hUn2 3)] at this
          have hF0e : canonF0 (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 =
              canonF0 (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 :=
            congrArg (fun z => z.2.2.1) hEq
          have hEe : t₁.2.2.1 = t₂.2.2.1 := by rw [h1E, h2E, hF0e, hU0e, hU1e, hU2e, hU3e]
          have hQe : t₁.2.2.2.1 = t₂.2.2.2.1 := congrArg (fun z => z.2.2.2.2.1) hEq
          have hde : t₁.2.2.2.2 = t₂.2.2.2.2 := by
            have := congrArg (fun z => z.2.2.2.1.val) hEq; rwa [hval _ ⟨hd1m, htk1⟩, hval _ ⟨hd2m, htk2⟩] at this
          have hA1m1 : t₁.1.1.val / canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 0 ∈ M F (a - (u 0).val) :=
            ⟨h1A0, by have := congrArg natDegree h1Ae0; rw [h1U0.natDegree_mul h1A0, htu1 0, t₁.1.1.2.2] at this; omega⟩
          have hA1m2 : t₂.1.1.val / canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 0 ∈ M F (a - (u 0).val) :=
            ⟨h2A0, by have := congrArg natDegree h2Ae0; rw [h2U0.natDegree_mul h2A0, htu2 0, t₂.1.1.2.2] at this; omega⟩
          have hA2m1 : t₁.1.2.1.val / canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 1 ∈ M F (a - (u 1).val) :=
            ⟨h1A1, by have := congrArg natDegree h1Ae1; rw [h1U1.natDegree_mul h1A1, htu1 1, t₁.1.2.1.2.2] at this; omega⟩
          have hA2m2 : t₂.1.2.1.val / canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 1 ∈ M F (a - (u 1).val) :=
            ⟨h2A1, by have := congrArg natDegree h2Ae1; rw [h2U1.natDegree_mul h2A1, htu2 1, t₂.1.2.1.2.2] at this; omega⟩
          have hA3m1 : t₁.1.2.2.1.val / canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 2 ∈ M F (a - (u 2).val) :=
            ⟨h1A2, by have := congrArg natDegree h1Ae2; rw [h1U2.natDegree_mul h1A2, htu1 2, t₁.1.2.2.1.2.2] at this; omega⟩
          have hA3m2 : t₂.1.2.2.1.val / canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 2 ∈ M F (a - (u 2).val) :=
            ⟨h2A2, by have := congrArg natDegree h2Ae2; rw [h2U2.natDegree_mul h2A2, htu2 2, t₂.1.2.2.1.2.2] at this; omega⟩
          have hA4m1 : t₁.1.2.2.2.val / canonU (t₁.1.1.val, t₁.1.2.1.val, t₁.1.2.2.1.val, t₁.1.2.2.2.val) t₁.2.2.1 3 ∈ M F (a - (u 3).val) :=
            ⟨h1A3, by have := congrArg natDegree h1Ae3; rw [h1U3.natDegree_mul h1A3, htu1 3, t₁.1.2.2.2.2.2] at this; omega⟩
          have hA4m2 : t₂.1.2.2.2.val / canonU (t₂.1.1.val, t₂.1.2.1.val, t₂.1.2.2.1.val, t₂.1.2.2.2.val) t₂.2.2.1 3 ∈ M F (a - (u 3).val) :=
            ⟨h2A3, by have := congrArg natDegree h2Ae3; rw [h2U3.natDegree_mul h2A3, htu2 3, t₂.1.2.2.2.2.2] at this; omega⟩
          have hr'm : ∀ {Uν rν : F[X]} {uν : ℕ}, Uν.Monic → Uν.natDegree = uν →
              rν ≠ 0 → rν ∈ V F H → rν = Uν * (rν / Uν) → rν / Uν ∈ V F (H - uν) :=
            fun {Uν rν uν} hUm hUd hrne hrV hreq => by
              have hqne : rν / Uν ≠ 0 := fun hz => by rw [hz, mul_zero] at hreq; exact hrne hreq
              have hlt := Polynomial.mem_degreeLT.mp hrV
              rw [hreq, degree_eq_natDegree (mul_ne_zero hUm.ne_zero hqne), natDegree_mul hUm.ne_zero hqne, hUd, Nat.cast_lt] at hlt
              exact Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hqne, Nat.cast_lt]; omega)
          have hr1nz := (Finset.mem_filter.mp hr1).2; have hr2nz := (Finset.mem_filter.mp hr2).2
          have hAe : t₁.1 = t₂.1 := Prod.ext
            (Subtype.ext (by
              have e := congrArg (fun z => z.2.1.1.val) hEq; rw [hval _ hA1m1, hval _ hA1m2] at e
              calc t₁.1.1.val = _ := h1Ae0
                _ = _ := by rw [e, hU0e]
                _ = t₂.1.1.val := h2Ae0.symm))
            (Prod.ext
              (Subtype.ext (by
                have e := congrArg (fun z => z.2.1.2.1.val) hEq; rw [hval _ hA2m1, hval _ hA2m2] at e
                calc t₁.1.2.1.val = _ := h1Ae1
                  _ = _ := by rw [e, hU1e]
                  _ = t₂.1.2.1.val := h2Ae1.symm))
              (Prod.ext
                (Subtype.ext (by
                  have e := congrArg (fun z => z.2.1.2.2.1.val) hEq; rw [hval _ hA3m1, hval _ hA3m2] at e
                  calc t₁.1.2.2.1.val = _ := h1Ae2
                    _ = _ := by rw [e, hU2e]
                    _ = t₂.1.2.2.1.val := h2Ae2.symm))
                (Subtype.ext (by
                  have e := congrArg (fun z => z.2.1.2.2.2.val) hEq; rw [hval _ hA4m1, hval _ hA4m2] at e
                  calc t₁.1.2.2.2.val = _ := h1Ae3
                    _ = _ := by rw [e, hU3e]
                    _ = t₂.1.2.2.2.val := h2Ae3.symm))))
          have hre : t₁.2.1 = t₂.2.1 := Prod.ext
            (Subtype.ext (by
              have e := congrArg (fun z => z.2.2.2.2.2.1.val) hEq
              rw [hvalV _ (hr'm h1U0 (htu1 0) hr1nz.1 t₁.2.1.1.2 h1re0),
                  hvalV _ (hr'm h2U0 (htu2 0) hr2nz.1 t₂.2.1.1.2 h2re0)] at e
              calc t₁.2.1.1.val = _ := h1re0
                _ = _ := by rw [e, hU0e]
                _ = t₂.2.1.1.val := h2re0.symm))
            (Prod.ext
              (Subtype.ext (by
                have e := congrArg (fun z => z.2.2.2.2.2.2.1.val) hEq
                rw [hvalV _ (hr'm h1U1 (htu1 1) hr1nz.2.1 t₁.2.1.2.1.2 h1re1),
                    hvalV _ (hr'm h2U1 (htu2 1) hr2nz.2.1 t₂.2.1.2.1.2 h2re1)] at e
                calc t₁.2.1.2.1.val = _ := h1re1
                  _ = _ := by rw [e, hU1e]
                  _ = t₂.2.1.2.1.val := h2re1.symm))
              (Prod.ext
                (Subtype.ext (by
                  have e := congrArg (fun z => z.2.2.2.2.2.2.2.1.val) hEq
                  rw [hvalV _ (hr'm h1U2 (htu1 2) hr1nz.2.2.1 t₁.2.1.2.2.1.2 h1re2),
                      hvalV _ (hr'm h2U2 (htu2 2) hr2nz.2.2.1 t₂.2.1.2.2.1.2 h2re2)] at e
                  calc t₁.2.1.2.2.1.val = _ := h1re2
                    _ = _ := by rw [e, hU2e]
                    _ = t₂.2.1.2.2.1.val := h2re2.symm))
                (Subtype.ext (by
                  have e := congrArg (fun z => z.2.2.2.2.2.2.2.2.val) hEq
                  rw [hvalV _ (hr'm h1U3 (htu1 3) hr1nz.2.2.2 t₁.2.1.2.2.2.2 h1re3),
                      hvalV _ (hr'm h2U3 (htu2 3) hr2nz.2.2.2 t₂.2.1.2.2.2.2 h2re3)] at e
                  calc t₁.2.1.2.2.2.val = _ := h1re3
                    _ = _ := by rw [e, hU3e]
                    _ = t₂.2.1.2.2.2.val := h2re3.symm))))
          exact Prod.ext hAe (Prod.ext hre (Prod.ext hEe (Prod.ext hQe hde)))
      have hTarget_le : (Target.card : ℝ) ≤ q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ))) *
          ∑ A' ∈ S_A, let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
          ∑ G ∈ (Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D'),
            ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D'),
              (((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                  V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                    r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                  reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                    r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).card : ℝ) := by
        dsimp only [Target]
        rw [Finset.card_product, Nat.cast_mul]
        have hSU : (S_U.card : ℝ) = q ^ uStar := by
          dsimp only [S_U, q]
          simp only [Finset.card_univ, Fintype.card_prod, card_M, Nat.cast_pow, ← pow_add]
          congr 1; dsimp only [uStar]; omega
        rw [hSU, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0.le uStar)
        have hbi_le :
            ((S_A.biUnion fun A' =>
              let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
              (monicDivisors D').biUnion fun F₀ =>
                ((Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D')).biUnion fun G =>
                  ((Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D')).biUnion fun Q =>
                    ((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                        V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                      (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                          r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                        reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                          r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).image
                      fun r' => (A', F₀, G, Q, r')).card : ℝ) ≤
            ∑ A' ∈ S_A,
            ((monicDivisors (lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val)).card : ℝ) *
              ∑ G ∈ (Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val),
                ∑ _Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val),
                  (((Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                      V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                    (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                        r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                      reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                        r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))).card : ℝ) := by
          calc _ ≤ ∑ A' ∈ S_A, ((((monicDivisors _).biUnion _).card : ℕ) : ℝ) := by
                  exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ A' ∈ S_A, _ := Finset.sum_le_sum fun A' _ => by
                let D' := lcm4 A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                let sG := (Finset.univ : Finset (M F k.val)).filter (fun G => G.val ∣ D')
                let sQ (G : M F k.val) := (Finset.univ : Finset (M F ℓ)).filter (fun Q => G.val ∣ Q.val ∧ Q.val ∣ D')
                let sR (G : M F k.val) := (Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) ×
                    V F (H - (u 2).val) × V F (H - (u 3).val))).filter
                  (fun r' => G.val ∣ reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                      r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∧
                    reducedNum A'.1.val A'.2.1.val A'.2.2.1.val A'.2.2.2.val
                      r'.1.val r'.2.1.val r'.2.2.1.val r'.2.2.2.val ∈ V F (dD' + H - a - j))
                have h1 : (((monicDivisors D').biUnion fun F₀ => sG.biUnion fun G => (sQ G).biUnion fun Q =>
                    (sR G).image fun r' => (A', F₀, G, Q, r')).card : ℕ) ≤
                    ∑ _F₀ ∈ monicDivisors D', ∑ G ∈ sG, ∑ _Q ∈ sQ G, (sR G).card :=
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))
                have h2 : (((monicDivisors D').biUnion fun F₀ => sG.biUnion fun G => (sQ G).biUnion fun Q =>
                    (sR G).image fun r' => (A', F₀, G, Q, r')).card : ℝ) ≤
                    ∑ _F₀ ∈ monicDivisors D', ∑ G ∈ sG, ∑ _Q ∈ sQ G, ((sR G).card : ℝ) := by exact_mod_cast h1
                exact h2.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        refine hbi_le.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun A' hA' => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        have hD'm := lcm4_monic A'.1.2.1.ne_zero A'.2.1.2.1.ne_zero A'.2.2.1.2.1.ne_zero A'.2.2.2.2.1.ne_zero
        have hD'd := (Finset.mem_filter.mp hA').2
        exact (hdiv _ hD'm.ne_zero).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq1 (by
            rw [hD'd]
            have hle : (dD' : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by dsimp only [dD']; omega : dD' ≤ 4 * a)
            nlinarith))
          (by linarith))
      exact (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ).mpr hcard_le).trans hTarget_le)
        (div_nonneg (pow_nonneg hq0.le _) (pow_nonneg hq0.le _))).trans_eq (by rw [← mul_assoc, ← mul_assoc])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, mul_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hq0.le _) (pow_nonneg hq0.le _))
            (pow_nonneg hq0.le _)) (mul_nonneg (by linarith) (Real.rpow_nonneg hq0.le _)))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      · exact le_rfl
  -- Step 3: bound each `Uk u k` by `q_dvd_Dprime_sum_bound`!
  have hUk_le : ∀ (u : Fin 4 → Fin (a + 1)) (k : Fin (3 * a + 1)),
      Uk u k ≤ Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
        q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))) := fun u k => by
    dsimp only [Uk]
    split_ifs with hcond
    · obtain ⟨hu_lt, hu_le_e, hf_le_g, hkℓ, hdD_pos⟩ := hcond
      set uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
      have hqd := q_dvd_Dprime_sum_bound (F := F) (a := a) (H := H) (g := g)
        (u₁ := (u 0).val) (u₂ := (u 1).val) (u₃ := (u 2).val) (u₄ := (u 3).val)
        (j := j) (ℓ := ℓ) (k := k.val)
        hH hHa (hu_lt 0).le (hu_lt 1).le (hu_lt 2).le (hu_lt 3).le (by omega) hkℓ hdD_pos
        hψ hCdiv hε₁ hdiv
      dsimp only at hqd
      have h1 := mul_le_mul_of_nonneg_right hqd (show 0 ≤ q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ))) by positivity)
      have he1 : -(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
          ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ) + (uStar : ℤ) ≤ (i : ℤ) - (τ : ℤ) := by
        have hmax_le : ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ) =
            max ((a - H : ℕ) : ℤ) ((k.val + uStar - 2 * H : ℕ) : ℤ) := by
          rcases le_total (a - H) (k.val + uStar - 2 * H) with h | h <;> simp [h]
        rw [hmax_le]
        by_cases hbr : a - H ≤ k.val + uStar - 2 * H
        · rw [max_eq_right (by exact_mod_cast hbr)]; omega
        · rw [max_eq_left (by omega)]
          have hmin := hℓ_lo
          rcases min_le_iff.mp hmin with hx | hy <;> omega
      have he2 : -4 * (H : ℤ) - (uStar : ℤ) + (uStar : ℤ) ≤ (i : ℤ) - (τ : ℤ) := by omega
      have hpow_sum : q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
            ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ)) * q ^ uStar +
          q ^ (-4 * (H : ℤ) - (uStar : ℤ)) * q ^ uStar ≤
          q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))) := by
        rw [← zpow_natCast q uStar, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
        have h1' : q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
            ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ) + (uStar : ℤ)) ≤ q ^ ((i : ℤ) - (τ : ℤ)) :=
          zpow_le_zpow_right₀ hq1 he1
        have h2' : q ^ (-4 * (H : ℤ) - (uStar : ℤ) + (uStar : ℤ)) ≤ q ^ ((i : ℤ) - (τ : ℤ)) :=
          zpow_le_zpow_right₀ hq1 he2
        calc q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
                ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ) + (uStar : ℤ)) +
              q ^ (-4 * (H : ℤ) - (uStar : ℤ) + (uStar : ℤ))
            ≤ q ^ ((i : ℤ) - (τ : ℤ)) + q ^ ((i : ℤ) - (τ : ℤ)) := add_le_add h1' h2'
          _ = q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))) := by
              rw [show (i : ℤ) - (τ : ℤ) = (i : ℤ) + -(τ : ℤ) by ring, zpow_add₀ hq0.ne']; ring
      have heps : q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) * q ^ (4 * ε₁ * (a : ℝ)) ≤
          q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hq0]
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        have hℓR : (ℓ : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hℓ_le_3a
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
      calc _ = (q ^ k.val / q ^ ℓ * ∑ A' ∈ _, _) * (q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ)))) := by ring
        _ ≤ (Cdiv ^ 8 * q ^ (4 * (a + H)) * q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) *
              (q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
                  ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ)) +
                q ^ (-4 * (H : ℤ) - (uStar : ℤ)))) *
            (q ^ uStar * (Cdiv * q ^ (4 * ε₁ * (a : ℝ)))) := h1
        _ = Cdiv ^ 9 * (q ^ (24 * ε₁ * ((a + H : ℕ) : ℝ) + 4 * ε₁ * (ℓ : ℝ)) * q ^ (4 * ε₁ * (a : ℝ))) *
            q ^ (4 * (a + H)) *
            (q ^ (-(g : ℤ) - 2 * (uStar : ℤ) - (j : ℤ) - (ℓ : ℤ) +
                  ((max (a - H) (k.val + uStar - 2 * H) : ℕ) : ℤ)) * q ^ uStar +
              q ^ (-4 * (H : ℤ) - (uStar : ℤ)) * q ^ uStar) := by ring
        _ ≤ Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
            (q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ)))) := by gcongr
        _ = Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
            q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))) := by ring
    · positivity
  have htot := htri.trans_eq (by ring :
    (q ^ i)⁻¹ * (B_α ^ 4 * (Csm * q ^ (ε₁ * (a : ℝ))) * (q ^ ℓ)⁻¹) * ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree =
      (q ^ i)⁻¹ * B_α ^ 4 * Csm * q ^ (ε₁ * (a : ℝ)) * ((q ^ ℓ)⁻¹ * ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree))
  refine htot.trans ?_
  have hsum_uk : (∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1), Uk u k) ≤
      ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        (Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
          q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ)))) := by
    calc _ ≤ ∑ _u : Fin 4 → Fin (a + 1), ∑ _k : Fin (3 * a + 1), _ :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ => hUk_le u k
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]; ring
  calc (q ^ i)⁻¹ * B_α ^ 4 * Csm * q ^ (ε₁ * (a : ℝ)) * ((q ^ ℓ)⁻¹ * ∑ t ∈ Big, q ^ t.2.2.2.2.natDegree)
      ≤ (q ^ i)⁻¹ * B_α ^ 4 * Csm * q ^ (ε₁ * (a : ℝ)) * ∑ u : Fin 4 → Fin (a + 1), ∑ k : Fin (3 * a + 1), Uk u k :=
        mul_le_mul_of_nonneg_left hBig_le (by positivity)
    _ ≤ (q ^ i)⁻¹ * B_α ^ 4 * Csm * q ^ (ε₁ * (a : ℝ)) *
          (((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
            (Cdiv ^ 9 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) *
              q ^ (i : ℤ) * (2 * q ^ (-(τ : ℤ))))) :=
        mul_le_mul_of_nonneg_left hsum_uk (by positivity)
    _ = ((q ^ i)⁻¹ * q ^ i) * B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        (q ^ (ε₁ * (a : ℝ)) * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ))) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) := by
        rw [zpow_natCast]; ring
    _ = B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        q ^ (ε₁ * (a : ℝ) + 40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) := by
        rw [inv_mul_cancel₀ (pow_ne_zero i hq0.ne'), one_mul, ← Real.rpow_add hq0]
    _ ≤ B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
        q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) := by
        have hεle : q ^ (ε₁ * (a : ℝ) + 40 * ε₁ * ((a + H : ℕ) : ℝ)) ≤ q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H])
        gcongr

/-! ### Low-branch `¬ Q ∣ D'` bound (`strong_diff_low_ndvd`) -/

private noncomputable def canonSmoothPart {F : Type*} [Field F] (M A : F[X]) : F[X] := by
  classical
  exact ∏ p ∈ (AsymmetricRough.factorSet A).filter (· ∈ AsymmetricRough.factorSet M),
    p ^ (normalizedFactors A).count p

private theorem canonSmoothPart_spec {F : Type*} [Field F] {M A : F[X]}
    (hM : M ≠ 0) (hAm : A.Monic) :
    let g := canonSmoothPart M A
    let B := A / g
    g.Monic ∧ B.Monic ∧ A = g * B ∧
    AsymmetricRough.factorSet g ⊆ AsymmetricRough.factorSet M ∧
    IsCoprime B M ∧
    (∀ (g' B' : F[X]), g'.Monic → B'.Monic → A = g' * B' →
      AsymmetricRough.factorSet g' ⊆ AsymmetricRough.factorSet M → IsCoprime B' M →
      g' = g ∧ B' = B) := by
  classical
  dsimp only
  obtain ⟨g, B, hgm, hBm, hAgB, hgsub, hBM⟩ := exists_smooth_coprime_split hAm hM
  have hcanon_eq : ∀ (g' B' : F[X]), g'.Monic → B'.Monic → A = g' * B' →
      AsymmetricRough.factorSet g' ⊆ AsymmetricRough.factorSet M → IsCoprime B' M →
      g' = canonSmoothPart M A ∧ B' = A / canonSmoothPart M A := fun g' B' hg'm hB'm hAeq hg'sub hB'M => by
    have hg'_eq : g' = canonSmoothPart M A := by
      unfold canonSmoothPart
      have hS_A : ∀ p ∈ AsymmetricRough.factorSet A, p.Monic ∧ Irreducible p := fun p hp =>
        let h := (AsymmetricRough.mem_factorSet hAm.ne_zero).mp hp; ⟨h.2.1, h.1⟩
      have hnfA : normalizedFactors A = normalizedFactors g' + normalizedFactors B' := by
        rw [hAeq, normalizedFactors_mul hg'm.ne_zero hB'm.ne_zero]
      have hdisj : Disjoint (AsymmetricRough.factorSet B') (AsymmetricRough.factorSet M) :=
        disjoint_factorSet_of_isCoprime hB'm.ne_zero hM hB'M
      have hfilt : (AsymmetricRough.factorSet A).filter (· ∈ AsymmetricRough.factorSet M) =
          AsymmetricRough.factorSet g' := by
        ext p
        rw [Finset.mem_filter, hAeq, factorSet_mul_eq hg'm.ne_zero hB'm.ne_zero, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hpm⟩
          · exact h1
          · exact absurd hpm (Finset.disjoint_left.mp hdisj h2)
        · intro hp; exact ⟨Or.inl hp, hg'sub hp⟩
      rw [hfilt]
      have hcnt : ∀ p ∈ AsymmetricRough.factorSet g',
          (normalizedFactors A).count p = (normalizedFactors g').count p := fun p hp => by
        rw [hnfA, Multiset.count_add]
        have hz : (normalizedFactors B').count p = 0 := Multiset.count_eq_zero.mpr fun hmem =>
          Finset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mpr hmem) (hg'sub hp)
        omega
      rw [Finset.prod_congr rfl fun p hp => by rw [hcnt p hp]]
      exact (eq_prod_prime_pow_of_subset (fun p hp => hS_A p (by
        rw [hAeq, factorSet_mul_eq hg'm.ne_zero hB'm.ne_zero]; exact Finset.mem_union_left _ hp))
        hg'm (Finset.Subset.refl _)).symm
    have hB'_eq : B' = A / canonSmoothPart M A :=
      mul_left_cancel₀ (hg'_eq ▸ hg'm).ne_zero (by
        rw [EuclideanDomain.mul_div_cancel' (hg'_eq ▸ hg'm).ne_zero ⟨B', by rw [← hg'_eq, hAeq]⟩, ← hg'_eq, hAeq])
    exact ⟨hg'_eq, hB'_eq⟩
  have hgsub' : AsymmetricRough.factorSet g ⊆ AsymmetricRough.factorSet M := fun p hp =>
    let ⟨hpi, hpm, _⟩ := (AsymmetricRough.mem_factorSet hgm.ne_zero).mp hp
    (AsymmetricRough.mem_factorSet hM).mpr ⟨hpi, hpm, hgsub.2 p hp⟩
  obtain ⟨hg_eq, hB_eq⟩ := hcanon_eq g B hgm hBm hAgB.symm hgsub' hBM
  have hB_eq' : B = A / g := by rw [hg_eq]; exact hB_eq
  rw [← hg_eq, ← hB_eq']
  exact ⟨hgm, hBm, hAgB.symm, hgsub', hBM, fun g' B' hg'm hB'm hAeq hg'sub hB'M => by
    obtain ⟨e1, e2⟩ := hcanon_eq g' B' hg'm hB'm hAeq hg'sub hB'M
    exact ⟨e1.trans hg_eq.symm, e2.trans hB_eq.symm⟩⟩

private theorem canon_validG_helper {F : Type*} [Field F]
    {A0 A1 A2 A3 U0 U1 U2 U3 g0 g1 g2 g3 F0 R0 Cbig D' Q : F[X]} {g : ℕ}
    (hF0m : F0.Monic) (hF0R : F0 ∣ R0) (hF0sq : Squarefree F0)
    (hU0m : U0.Monic) (hU1m : U1.Monic) (hU2m : U2.Monic) (hU3m : U3.Monic)
    (hU0sq : Squarefree U0) (hU1sq : Squarefree U1) (hU2sq : Squarefree U2) (hU3sq : Squarefree U3)
    (hA'0m : (A0 / U0).Monic) (hA'1m : (A1 / U1).Monic) (hA'2m : (A2 / U2).Monic) (hA'3m : (A3 / U3).Monic)
    (hA0s : A0 = U0 * (A0 / U0)) (hA1s : A1 = U1 * (A1 / U1))
    (hA2s : A2 = U2 * (A2 / U2)) (hA3s : A3 = U3 * (A3 / U3))
    (hCeq : ((A0 / U0) * (A1 / U1) * (A2 / U2) * (A3 / U3)) / D' = Cbig)
    (hD'def : D' = lcm4 (A0 / U0) (A1 / U1) (A2 / U2) (A3 / U3))
    (hUC : IsCoprime (U0 * U1 * U2 * U3) Cbig)
    (h12 : IsCoprime U0 A1) (h13 : IsCoprime U0 A2) (h14 : IsCoprime U0 A3)
    (h21 : IsCoprime U1 A0) (h23 : IsCoprime U1 A2) (h24 : IsCoprime U1 A3)
    (h31 : IsCoprime U2 A0) (h32 : IsCoprime U2 A1) (h34 : IsCoprime U2 A3)
    (h41 : IsCoprime U3 A0) (h42 : IsCoprime U3 A1) (h43 : IsCoprime U3 A2)
    (hCbig_m : Cbig.Monic) (hCbig_d : Cbig.natDegree = g)
    (hR0def : R0 = polyRad Cbig) (hR0m : R0.Monic) (hR0sq : Squarefree R0)
    (hQm : Q.Monic) (hQndvd : ¬ Q ∣ D')
    (hg0m : g0.Monic) (hg1m : g1.Monic) (hg2m : g2.Monic) (hg3m : g3.Monic)
    (hB0m : ((A0 / U0) / g0).Monic) (hB1m : ((A1 / U1) / g1).Monic)
    (hB2m : ((A2 / U2) / g2).Monic) (hB3m : ((A3 / U3) / g3).Monic)
    (heq0 : A0 / U0 = g0 * ((A0 / U0) / g0)) (heq1 : A1 / U1 = g1 * ((A1 / U1) / g1))
    (heq2 : A2 / U2 = g2 * ((A2 / U2) / g2)) (heq3 : A3 / U3 = g3 * ((A3 / U3) / g3))
    (hfs0 : AsymmetricRough.factorSet g0 ⊆ AsymmetricRough.factorSet (Cbig * Q))
    (hfs1 : AsymmetricRough.factorSet g1 ⊆ AsymmetricRough.factorSet (Cbig * Q))
    (hfs2 : AsymmetricRough.factorSet g2 ⊆ AsymmetricRough.factorSet (Cbig * Q))
    (hfs3 : AsymmetricRough.factorSet g3 ⊆ AsymmetricRough.factorSet (Cbig * Q))
    (hbc0 : IsCoprime ((A0 / U0) / g0) (Cbig * Q)) (hbc1 : IsCoprime ((A1 / U1) / g1) (Cbig * Q))
    (hbc2 : IsCoprime ((A2 / U2) / g2) (Cbig * Q)) (hbc3 : IsCoprime ((A3 / U3) / g3) (Cbig * Q)) :
    let U : Fin 4 → F[X] := ![U0, U1, U2, U3]
    let gpoly : Fin 4 → F[X] := ![g0, g1, g2, g3]
    R0.Monic ∧ R0.natDegree = R0.natDegree ∧ Squarefree R0 ∧
    F0 ∈ monicDivisors R0 ∧ F0.natDegree = F0.natDegree ∧ Squarefree F0 ∧
    (∀ ν : Fin 4, (U ν).Monic ∧ (U ν).natDegree = (U ν).natDegree ∧ Squarefree (U ν)) ∧
    (∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (U ν) (U μ)) ∧
    (∀ ν : Fin 4, (gpoly ν).Monic ∧ (gpoly ν).natDegree = (gpoly ν).natDegree ∧
      AsymmetricRough.factorSet (gpoly ν) ⊆ AsymmetricRough.factorSet (R0 * Q)) ∧
    (∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (U ν) (gpoly μ)) ∧
    let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
    let C := (gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3) / G_lcm
    G_lcm.natDegree = (g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree) - g ∧
    polyRad C = R0 ∧
    IsCoprime (U 0 * U 1 * U 2 * U 3) C ∧
    ¬ Q ∣ G_lcm ∧
    F0 ∣ G_lcm ∧
    2 * R0.natDegree ≤ g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree ∧
    (∀ ν : Fin 4, R0.natDegree ≤ (g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree) - (gpoly ν).natDegree) ∧
    (∀ ν : Fin 4, g ≤ (g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree) - (gpoly ν).natDegree) ∧
    g ≤ g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree := by
  classical
  have hfs_eq : AsymmetricRough.factorSet (Cbig * Q) = AsymmetricRough.factorSet (R0 * Q) := by
    rw [factorSet_mul_eq hCbig_m.ne_zero hQm.ne_zero, factorSet_mul_eq hR0m.ne_zero hQm.ne_zero,
      hR0def, factorSet_polyRad hCbig_m.ne_zero]
  set A'0 := A0 / U0; set A'1 := A1 / U1; set A'2 := A2 / U2; set A'3 := A3 / U3
  set B0 := A'0 / g0; set B1 := A'1 / g1; set B2 := A'2 / g2; set B3 := A'3 / g3
  have hD'm : D'.Monic := hD'def ▸ lcm4_monic hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
  have hDC' : D' * Cbig = A'0 * A'1 * A'2 * A'3 := by
    rw [← hCeq]; exact EuclideanDomain.mul_div_cancel' hD'm.ne_zero
      (hD'def ▸ lcm4_dvd_prod4 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero)
  have hBpair : ∀ {x y : F[X]}, x.Monic → y.Monic → IsCoprime x (Cbig * Q) →
      (∀ p, Irreducible p → p ∣ x → p ∣ y → p ∣ Cbig) → IsCoprime x y :=
    fun hxm _ hxCQ htoC => by
      by_contra hnot
      obtain ⟨p, hpi, hpx, hpy⟩ := exists_irred_dvd_of_not_coprime hnot hxm.ne_zero
      obtain ⟨s1, t1, hst⟩ := hxCQ.of_mul_right_left
      exact hpi.not_isUnit (isUnit_of_dvd_one (by
        rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpx s1) (dvd_mul_of_dvd_right (htoC p hpi hpx hpy) t1)))
  have hdB0 : B0 ∣ A'0 := ⟨g0, by rw [mul_comm]; exact heq0⟩
  have hdB1 : B1 ∣ A'1 := ⟨g1, by rw [mul_comm]; exact heq1⟩
  have hdB2 : B2 ∣ A'2 := ⟨g2, by rw [mul_comm]; exact heq2⟩
  have hdB3 : B3 ∣ A'3 := ⟨g3, by rw [mul_comm]; exact heq3⟩
  have hc12 := hBpair hB0m hB1m hbc0 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'0m hA'1m hA'2m hA'3m hD'def.symm hDC' (hx.trans hdB0) (hy.trans hdB1)
  have hc13 := hBpair hB0m hB2m hbc0 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'0m hA'2m hA'1m hA'3m
      ((lcm4_swap23 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB0) (hy.trans hdB2)
  have hc14 := hBpair hB0m hB3m hbc0 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'0m hA'3m hA'2m hA'1m
      ((lcm4_swap24 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB0) (hy.trans hdB3)
  have hc23 := hBpair hB1m hB2m hbc1 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'1m hA'2m hA'0m hA'3m
      ((lcm4_rot12 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB1) (hy.trans hdB2)
  have hc24 := hBpair hB1m hB3m hbc1 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'1m hA'3m hA'0m hA'2m (by
      obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
      obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hA'1m.ne_zero hA'3m.ne_zero hA'0m.ne_zero hA'2m.ne_zero
      exact (lcm4_eq_of_dvd hA'1m.ne_zero hA'3m.ne_zero hA'0m.ne_zero hA'2m.ne_zero
        hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero d2 d4 d1 d3 e3 e1 e4 e2).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB1) (hy.trans hdB3)
  have hc34 := hBpair hB2m hB3m hbc2 fun p hpi hx hy =>
    lcm4_pair_dvd_C hD'm hCbig_m hpi hA'2m hA'3m hA'0m hA'1m
      ((lcm4_rot34 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero).trans hD'def.symm)
      (by rw [hDC']; ring) (hx.trans hdB2) (hy.trans hdB3)
  have hBc : ∀ {Bx : F[X]}, Bx.Monic → IsCoprime Bx (Cbig * Q) → IsCoprime Bx (g0 * g1 * g2 * g3) :=
    fun hBm hBCQ => by
      have hc_g : ∀ {gp : F[X]}, gp.Monic → AsymmetricRough.factorSet gp ⊆ AsymmetricRough.factorSet (Cbig * Q) → IsCoprime _ gp :=
        fun hgm hsub => isCoprime_of_disjoint_factorSet hBm.ne_zero hgm.ne_zero
          (Finset.disjoint_of_subset_right hsub (disjoint_factorSet_of_isCoprime hBm.ne_zero (hCbig_m.mul hQm).ne_zero hBCQ))
      exact (((hc_g hg0m hfs0).mul_right (hc_g hg1m hfs1)).mul_right
        (hc_g hg2m hfs2)).mul_right (hc_g hg3m hfs3)
  have hlcm_eq := lcm4_smooth_coprime_eq hg0m hg1m hg2m hg3m hB0m hB1m hB2m hB3m
    hc12 hc13 hc14 hc23 hc24 hc34 (hBc hB0m hbc0) (hBc hB1m hbc1) (hBc hB2m hbc2) (hBc hB3m hbc3)
  have hD_fac : D' = (B0 * B1 * B2 * B3) * lcm4 g0 g1 g2 g3 := by
    rw [hD'def, heq0, heq1, heq2, heq3, hlcm_eq]; ring
  have hBm : (B0 * B1 * B2 * B3).Monic := ((hB0m.mul hB1m).mul hB2m).mul hB3m
  have hGm : (lcm4 g0 g1 g2 g3).Monic := lcm4_monic hg0m.ne_zero hg1m.ne_zero hg2m.ne_zero hg3m.ne_zero
  have hD_prod : lcm4 g0 g1 g2 g3 * Cbig = g0 * g1 * g2 * g3 :=
    mul_left_cancel₀ hBm.ne_zero (by
      calc (B0 * B1 * B2 * B3) * (lcm4 g0 g1 g2 g3 * Cbig)
          = D' * Cbig := by rw [hD_fac]; ring
        _ = A'0 * A'1 * A'2 * A'3 := hDC'
        _ = (B0 * B1 * B2 * B3) * (g0 * g1 * g2 * g3) := by rw [heq0, heq1, heq2, heq3]; ring)
  have hCg_eq : (g0 * g1 * g2 * g3) / lcm4 g0 g1 g2 g3 = Cbig :=
    mul_left_cancel₀ hGm.ne_zero (by rw [EuclideanDomain.mul_div_cancel' hGm.ne_zero ⟨Cbig, hD_prod.symm⟩, hD_prod])
  have hrad := radC_degree_ineqs hg0m hg1m hg2m hg3m
  dsimp only at hrad; rw [hCg_eq] at hrad
  obtain ⟨_, h2R, hR1, hR2, hR3, hR4, hC1, hC2, hC3, hC4⟩ := hrad
  rw [hCbig_d] at hC1 hC2 hC3 hC4
  have hGdeg : (lcm4 g0 g1 g2 g3).natDegree = (g0.natDegree + g1.natDegree + g2.natDegree + g3.natDegree) - g := by
    have hd := congrArg natDegree hD_prod
    rw [hGm.natDegree_mul hCbig_m, hCbig_d,
      ((hg0m.mul hg1m).mul hg2m).natDegree_mul hg3m,
      (hg0m.mul hg1m).natDegree_mul hg2m, hg0m.natDegree_mul hg1m] at hd
    omega
  have hF0_dvd_G : F0 ∣ lcm4 g0 g1 g2 g3 := (hR0def ▸ hF0R).trans
    (polyRad_dvd_of_dvd hCbig_m.ne_zero hGm.ne_zero fun p hpi hpC => by
      have hp4 : p ∣ g0 * g1 * g2 * g3 := hpC.trans ⟨lcm4 g0 g1 g2 g3, hD_prod.symm.trans (mul_comm _ _)⟩
      obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hg0m.ne_zero hg1m.ne_zero hg2m.ne_zero hg3m.ne_zero
      rcases hpi.prime.dvd_mul.mp hp4 with h123 | h4d
      · rcases hpi.prime.dvd_mul.mp h123 with h12d | h3d
        · rcases hpi.prime.dvd_mul.mp h12d with h1d | h2d
          · exact h1d.trans e1
          · exact h2d.trans e2
        · exact h3d.trans e3
      · exact h4d.trans e4)
  have hG_dvd_D' : lcm4 g0 g1 g2 g3 ∣ D' := ⟨B0 * B1 * B2 * B3, by rw [hD_fac, mul_comm]⟩
  have hd0 : g0 ∣ A0 := dvd_trans ⟨B0, heq0⟩ ⟨U0, by rw [hA0s, mul_comm]⟩
  have hd1 : g1 ∣ A1 := dvd_trans ⟨B1, heq1⟩ ⟨U1, by rw [hA1s, mul_comm]⟩
  have hd2 : g2 ∣ A2 := dvd_trans ⟨B2, heq2⟩ ⟨U2, by rw [hA2s, mul_comm]⟩
  have hd3 : g3 ∣ A3 := dvd_trans ⟨B3, heq3⟩ ⟨U3, by rw [hA3s, mul_comm]⟩
  refine ⟨hR0m, rfl, hR0sq, (mem_monicDivisors_iff hR0m.ne_zero).mpr ⟨hF0m, hF0R⟩, rfl, hF0sq,
    fun ν => by fin_cases ν <;> first | exact ⟨hU0m, rfl, hU0sq⟩ | exact ⟨hU1m, rfl, hU1sq⟩ | exact ⟨hU2m, rfl, hU2sq⟩ | exact ⟨hU3m, rfl, hU3sq⟩,
    fun ν μ hne => by
      fin_cases ν <;> fin_cases μ <;> first
        | exact absurd rfl hne
        | exact (isCoprime_of_dvd_coprime h12.symm ⟨_, hA1s⟩).symm
        | exact (isCoprime_of_dvd_coprime h13.symm ⟨_, hA2s⟩).symm
        | exact (isCoprime_of_dvd_coprime h14.symm ⟨_, hA3s⟩).symm
        | exact (isCoprime_of_dvd_coprime h21.symm ⟨_, hA0s⟩).symm
        | exact (isCoprime_of_dvd_coprime h23.symm ⟨_, hA2s⟩).symm
        | exact (isCoprime_of_dvd_coprime h24.symm ⟨_, hA3s⟩).symm
        | exact (isCoprime_of_dvd_coprime h31.symm ⟨_, hA0s⟩).symm
        | exact (isCoprime_of_dvd_coprime h32.symm ⟨_, hA1s⟩).symm
        | exact (isCoprime_of_dvd_coprime h34.symm ⟨_, hA3s⟩).symm
        | exact (isCoprime_of_dvd_coprime h41.symm ⟨_, hA0s⟩).symm
        | exact (isCoprime_of_dvd_coprime h42.symm ⟨_, hA1s⟩).symm
        | exact (isCoprime_of_dvd_coprime h43.symm ⟨_, hA2s⟩).symm,
    fun ν => by fin_cases ν <;> first
      | exact ⟨hg0m, rfl, hfs_eq ▸ hfs0⟩ | exact ⟨hg1m, rfl, hfs_eq ▸ hfs1⟩
      | exact ⟨hg2m, rfl, hfs_eq ▸ hfs2⟩ | exact ⟨hg3m, rfl, hfs_eq ▸ hfs3⟩,
    fun ν μ hne => by
      fin_cases ν <;> fin_cases μ <;> first
        | exact absurd rfl hne
        | exact (isCoprime_of_dvd_coprime h12.symm hd1).symm
        | exact (isCoprime_of_dvd_coprime h13.symm hd2).symm
        | exact (isCoprime_of_dvd_coprime h14.symm hd3).symm
        | exact (isCoprime_of_dvd_coprime h21.symm hd0).symm
        | exact (isCoprime_of_dvd_coprime h23.symm hd2).symm
        | exact (isCoprime_of_dvd_coprime h24.symm hd3).symm
        | exact (isCoprime_of_dvd_coprime h31.symm hd0).symm
        | exact (isCoprime_of_dvd_coprime h32.symm hd1).symm
        | exact (isCoprime_of_dvd_coprime h34.symm hd3).symm
        | exact (isCoprime_of_dvd_coprime h41.symm hd0).symm
        | exact (isCoprime_of_dvd_coprime h42.symm hd1).symm
        | exact (isCoprime_of_dvd_coprime h43.symm hd2).symm,
    hGdeg, by change polyRad ((g0 * g1 * g2 * g3) / lcm4 g0 g1 g2 g3) = R0; rw [hCg_eq, hR0def],
    by change IsCoprime (U0 * U1 * U2 * U3) ((g0 * g1 * g2 * g3) / lcm4 g0 g1 g2 g3); rw [hCg_eq]; exact hUC,
    fun h => hQndvd (h.trans hG_dvd_D'), hF0_dvd_G,
    by rw [hR0def]; exact h2R,
    fun ν => by fin_cases ν <;> rw [hR0def] <;> first
      | exact hR1.trans_eq (by change _ = _ - g0.natDegree; omega)
      | exact hR2.trans_eq (by change _ = _ - g1.natDegree; omega)
      | exact hR3.trans_eq (by change _ = _ - g2.natDegree; omega)
      | exact hR4.trans_eq (by change _ = _ - g3.natDegree; omega),
    fun ν => by fin_cases ν <;> first
      | exact hC1.trans_eq (by change _ = _ - g0.natDegree; omega)
      | exact hC2.trans_eq (by change _ = _ - g1.natDegree; omega)
      | exact hC3.trans_eq (by change _ = _ - g2.natDegree; omega)
      | exact hC4.trans_eq (by change _ = _ - g3.natDegree; omega),
    hC1.trans (by omega)⟩

set_option maxHeartbeats 1200000 in
private theorem strong_diff_low_ndvd_bound [Fintype F]
    {a H B τ j i g e ℓ : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (_hτ0 : 0 < τ) (hτa : τ ≤ a) (hτ2H : τ ≤ 2 * H)
    (hBτ : B + τ ≤ 2 * (a + H))
    (hj : j < τ) (hgi : g + i < τ)
    (hℓ_hi : ℓ ≤ a + H + i)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : M F a → ℂ)
    {B_α Cdiv Csm Cρ Cr0 ε₁ : ℝ}
    (hBα : 0 ≤ B_α) (hCdiv : 1 ≤ Cdiv) (hCsm : 1 ≤ Csm) (hCρ : 0 < Cρ) (hCr0 : 0 < Cr0) (hε₁ : 0 ≤ ε₁)
    (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hsm : ∀ (a' : ℕ) (M : F[X]) (s : ℕ), M ≠ 0 → s ≤ a' → M.natDegree ≤ 4 * a' →
      ((smoothCount (F := F) M s : ℕ) : ℝ) ≤ Csm * (Fintype.card F : ℝ) ^ (ε₁ * (a' : ℝ)))
    (hρ : (reflRho a)⁻¹ ^ i ≤ Cρ * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)))
    (hr0 : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ a →
      (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤ Cr0 * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ))) :
    let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
      (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
    let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
      (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
    let q : ℝ := Fintype.card F
    ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
      ∑ A ∈ A_g,
        let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        (smoothCount (F := F) D i : ℂ) *
        ∑ r ∈ R_all,
          let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
              X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter
                      (fun Q => ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0‖ ≤
      2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
        ((a + 1 : ℕ) : ℝ) ^ 10 *
        q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hi_le_a : i ≤ a := by omega
  have hℓ_le_3a : ℓ ≤ 3 * a := by omega
  let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
    (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
  let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
    (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
  -- Move `∑ Q : M F ℓ` to the outside and apply the triangle inequality over `Q`.
  let InnerQ (Q : M F ℓ) : ℂ :=
    ∑ A ∈ A_g,
      let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
      (smoothCount (F := F) D i : ℂ) *
      ∑ r ∈ R_all,
        let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
        if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
            X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
          refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
          ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter
              (fun E => E.natDegree = e ∧ ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
            (moebius F E : ℂ) *
              (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                  (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
        else 0
  have hswapQ :
      (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        ∑ r ∈ R_all,
          if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter
                      (fun Q => ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0) =
      ∑ Q : M F ℓ, InnerQ Q := by
    dsimp only [InnerQ]
    trans ∑ A ∈ A_g, ∑ Q : M F ℓ,
        (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        ∑ r ∈ R_all,
          if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter
                  (fun E => E.natDegree = e ∧ ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                    (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hc
      · rw [← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun E _ => ?_
        by_cases he : E.natDegree = e
        · simp only [he, true_and, ite_true]
          refine Finset.sum_congr rfl fun Q _ => by
            by_cases hQ : Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E
            · simp [hQ]
            · simp [hQ, Finset.mul_sum]
        · simp [he]
      · simp
    · exact Finset.sum_comm
  -- Bound each `‖InnerQ Q‖` by grouping over `(v₀, f₀, u, s, R, F₀, U, gpoly)`!
  have hInnerQ_le : ∀ Q : M F ℓ,
      ‖InnerQ Q‖ ≤
        2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
          ((a + 1 : ℕ) : ℝ) ^ 10 *
          q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (i : ℤ) * q ^ (-(ℓ : ℤ)) * q ^ (-(τ : ℤ)) := fun Q => by
    -- Partition by `(v₀, f₀, u, s)` where `v₀ ≤ g < τ ≤ a`, `f₀ ≤ v₀ ≤ a`, `u ν < H ≤ a`, `s ν ≤ a - u ν`.
    let validG (v₀ f₀ : ℕ) (u s : Fin 4 → ℕ) (R : F[X]) (F₀ : F[X]) (U gpoly : Fin 4 → F[X]) : Prop :=
      R.Monic ∧ R.natDegree = v₀ ∧ Squarefree R ∧
      F₀ ∈ monicDivisors R ∧ F₀.natDegree = f₀ ∧ Squarefree F₀ ∧
      (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν ∧ Squarefree (U ν)) ∧
      (∀ ν μ, ν ≠ μ → IsCoprime (U ν) (U μ)) ∧
      (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν ∧
        AsymmetricRough.factorSet (gpoly ν) ⊆ AsymmetricRough.factorSet (R * Q.val)) ∧
      (∀ ν μ, ν ≠ μ → IsCoprime (U ν) (gpoly μ)) ∧
      let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
      let C := (gpoly 0 * gpoly 1 * gpoly 2 * gpoly 3) / G_lcm
      G_lcm.natDegree = (s 0 + s 1 + s 2 + s 3) - g ∧
      polyRad C = R ∧
      IsCoprime (U 0 * U 1 * U 2 * U 3) C ∧
      ¬ Q.val ∣ G_lcm ∧
      F₀ ∣ G_lcm ∧
      2 * v₀ ≤ s 0 + s 1 + s 2 + s 3 ∧
      (∀ ν : Fin 4, v₀ ≤ (s 0 + s 1 + s 2 + s 3) - s ν) ∧
      (∀ ν : Fin 4, g ≤ (s 0 + s 1 + s 2 + s 3) - s ν) ∧
      g ≤ s 0 + s 1 + s 2 + s 3
    let U_other (U : Fin 4 → F[X]) (ν : Fin 4) : F[X] :=
      ∏ μ ∈ (Finset.univ : Finset (Fin 4)).filter (· ≠ ν), U μ
    let sliceSum (u s : Fin 4 → ℕ) (F₀ : F[X]) (U gpoly : Fin 4 → F[X]) : ℂ :=
      let uStar := u 0 + u 1 + u 2 + u 3
      let dD' := 4 * a - g - uStar
      let U_all := U 0 * U 1 * U 2 * U 3
      let G_lcm := lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3)
      let AllB4 :=
        ((Finset.univ : Finset (M F (a - u 0 - s 0))).filter (fun B => IsCoprime B.val (U_other U 0 * G_lcm * Q.val))) ×ˢ
        (((Finset.univ : Finset (M F (a - u 1 - s 1))).filter (fun B => IsCoprime B.val (U_other U 1 * G_lcm * Q.val))) ×ˢ
         (((Finset.univ : Finset (M F (a - u 2 - s 2))).filter (fun B => IsCoprime B.val (U_other U 2 * G_lcm * Q.val))) ×ˢ
          ((Finset.univ : Finset (M F (a - u 3 - s 3))).filter (fun B => IsCoprime B.val (U_other U 3 * G_lcm * Q.val)))))
      let GoodB4 := AllB4.filter fun B =>
        IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
        IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val
      let GoodR4 := (Finset.univ : Finset (V F (H - u 0) × V F (H - u 1) × V F (H - u 2) × V F (H - u 3))).filter fun r =>
        r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
      (moebius F (F₀ * U_all) : ℂ) *
      ∑ B ∈ GoodB4,
        (smoothCount (F := F) (U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) i : ℂ) *
        ∑ r ∈ GoodR4,
          let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if hU : (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν) ∧ (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν) ∧
              (∀ ν, u ν < H) ∧ (∀ ν, s ν ≤ a - u ν) then
            let mkA (ν : Fin 4) (Bv : F[X]) (hBm : Bv.Monic) (hBd : Bv.natDegree = a - u ν - s ν) : M F a :=
              ⟨U ν * gpoly ν * Bv, ((hU.1 ν).1.mul (hU.2.1 ν).1).mul hBm, by
                rw [((hU.1 ν).1.mul (hU.2.1 ν).1).natDegree_mul hBm, (hU.1 ν).1.natDegree_mul (hU.2.1 ν).1,
                  (hU.1 ν).2, (hU.2.1 ν).2, hBd]; have := hU.2.2.1 ν; have := hU.2.2.2 ν; omega⟩
            let mkR (ν : Fin 4) (rv : V F (H - u ν)) : V F H :=
              ⟨U ν * rv.val, Polynomial.mem_degreeLT.mpr (by
                by_cases hz : rv.val = 0
                · simp [hz]
                · have hlt : rv.val.natDegree < H - u ν := by
                    have := Polynomial.mem_degreeLT.mp rv.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
                  rw [degree_eq_natDegree (mul_ne_zero (hU.1 ν).1.ne_zero hz), natDegree_mul (hU.1 ν).1.ne_zero hz,
                    (hU.1 ν).2, Nat.cast_lt]; have := hU.2.2.1 ν; omega)⟩
            if X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then
              refl4Coeff ψ α
                (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
                (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
                (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
                (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
              (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X' / F₀),
                  (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0
          else 0
    -- Each valid slice with `j + 1 ≤ dD' + H - a` is bounded by `2 * q_ndvd_fixed_g_bound`!
    have hslice_le : ∀ (v₀ f₀ : ℕ) (u s : Fin 4 → ℕ) (R F₀ : F[X]) (U gpoly : Fin 4 → F[X]),
        v₀ ≤ g → f₀ ≤ v₀ → (∀ ν, u ν < H) → (∀ ν, s ν ≤ a - u ν) →
        validG v₀ f₀ u s R F₀ U gpoly →
        ‖sliceSum u s F₀ U gpoly‖ ≤
          2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
            q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
            q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) - (τ : ℤ)) := by
      intro v₀ f₀ u s R F₀ U gpoly hv₀g hf₀v hu_lt hs_le hval
      obtain ⟨hRm, hRd, _, hF₀R, hF₀d, _, hUp, hUcop, hgp, _, hGdeg, _, _, hQndvd, hF₀G, h2v, hvS, hgS, hgS0⟩ := hval
      have hF₀m : F₀.Monic := ((mem_monicDivisors_iff hRm.ne_zero).mp hF₀R).1
      set uStar := u 0 + u 1 + u 2 + u 3
      set dD' := 4 * a - g - uStar
      by_cases hdD : j + 1 ≤ dD' + H - a
      · have hU_cond : (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν) ∧ (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν) ∧
            (∀ ν, u ν < H) ∧ (∀ ν, s ν ≤ a - u ν) :=
          ⟨fun ν => ⟨(hUp ν).1, (hUp ν).2.1⟩, fun ν => ⟨(hgp ν).1, (hgp ν).2.1⟩, hu_lt, hs_le⟩
        have hsub_eq : ∀ (X' : F[X]) (z : ℂ),
            (if X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then z else 0) =
            (if X' ∈ V F (dD' + H - a - j) ∧ F₀ ∣ X' then z else 0) -
            (if X' ∈ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then z else 0) := fun X' z => by
          have hsubV : X' ∈ V F (dD' + H - a - (j + 1)) → X' ∈ V F (dD' + H - a - j) := fun h =>
            Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp h)
              (WithBot.coe_le_coe.mpr (Nat.sub_le_sub_left (Nat.le_succ j) _)))
          by_cases h1 : X' ∈ V F (dD' + H - a - j)
          · by_cases h2 : X' ∈ V F (dD' + H - a - (j + 1))
            · by_cases h3 : F₀ ∣ X' <;> simp [h1, h2, h3]
            · by_cases h3 : F₀ ∣ X' <;> simp [h1, h2, h3]
          · have h2 : X' ∉ V F (dD' + H - a - (j + 1)) := fun h => h1 (hsubV h)
            simp [h1, h2]
        have hbdJ := fun (J : ℕ) (hJj : J ≤ j + 1) =>
          q_ndvd_fixed_g_bound (F := F) (a := a) (H := H) (τ := τ) (j := j) (i := i) (g := g)
            (v₀ := v₀) (f₀ := f₀) (ℓ := ℓ) (J := J)
            hHa hτa hτ2H hj hi_le_a (hv₀g.trans le_rfl) hℓ_hi hJj u s hu_lt hs_le
            (by omega) h2v hvS hgS hgS0 hψ α hF₀m hF₀d Q.2.1 Q.2.2 U gpoly
            (fun ν => (hUp ν).1) (fun ν => (hUp ν).2.1) (fun ν => (hgp ν).1) (fun ν => (hgp ν).2.1)
            hGdeg hQndvd hF₀G hUcop hBα hCdiv hCρ hCr0 hε₁ hα hdiv hρ hr0
        have hsplit_s : ‖sliceSum u s F₀ U gpoly‖ ≤
            Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
              q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
              q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) - (τ : ℤ)) +
            Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
              q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀ + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀ + ℓ : ℕ) : ℝ)) *
              q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀ : ℤ) - (ℓ : ℤ) - ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) - (τ : ℤ)) := by
          dsimp only [sliceSum]
          rw [norm_mul]
          calc ‖(moebius F (F₀ * (U 0 * U 1 * U 2 * U 3)) : ℂ)‖ * ‖_‖
              ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right (norm_moebius_le_one _) (norm_nonneg _)
            _ = ‖_‖ := one_mul _
            _ ≤ _ + _ := by
                have hrew_br : ∀ B ∈ ((((Finset.univ : Finset (M F (a - u 0 - s 0))).filter (fun B => IsCoprime B.val (U_other U 0 * lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3) * Q.val))) ×ˢ
                  (((Finset.univ : Finset (M F (a - u 1 - s 1))).filter (fun B => IsCoprime B.val (U_other U 1 * lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3) * Q.val))) ×ˢ
                   (((Finset.univ : Finset (M F (a - u 2 - s 2))).filter (fun B => IsCoprime B.val (U_other U 2 * lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3) * Q.val))) ×ˢ
                    ((Finset.univ : Finset (M F (a - u 3 - s 3))).filter (fun B => IsCoprime B.val (U_other U 3 * lcm4 (gpoly 0) (gpoly 1) (gpoly 2) (gpoly 3) * Q.val)))))).filter
                    (fun B => IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
                      IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val)),
                    ∀ r ∈ (Finset.univ : Finset (V F (H - u 0) × V F (H - u 1) × V F (H - u 2) × V F (H - u 3))).filter
                      (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0),
                    (if hU : (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν) ∧ (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν) ∧
                        (∀ ν, u ν < H) ∧ (∀ ν, s ν ≤ a - u ν) then
                      let mkA (ν : Fin 4) (Bv : F[X]) (hBm : Bv.Monic) (hBd : Bv.natDegree = a - u ν - s ν) : M F a :=
                        ⟨U ν * gpoly ν * Bv, ((hU.1 ν).1.mul (hU.2.1 ν).1).mul hBm, by
                          rw [((hU.1 ν).1.mul (hU.2.1 ν).1).natDegree_mul hBm, (hU.1 ν).1.natDegree_mul (hU.2.1 ν).1,
                            (hU.1 ν).2, (hU.2.1 ν).2, hBd]; have := hU.2.2.1 ν; have := hU.2.2.2 ν; omega⟩
                      let mkR (ν : Fin 4) (rv : V F (H - u ν)) : V F H :=
                        ⟨U ν * rv.val, Polynomial.mem_degreeLT.mpr (by
                          by_cases hz : rv.val = 0
                          · simp [hz]
                          · have hlt : rv.val.natDegree < H - u ν := by
                              have := Polynomial.mem_degreeLT.mp rv.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
                            rw [degree_eq_natDegree (mul_ne_zero (hU.1 ν).1.ne_zero hz), natDegree_mul (hU.1 ν).1.ne_zero hz,
                              (hU.1 ν).2, Nat.cast_lt]; have := hU.2.2.1 ν; omega)⟩
                      let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
                        r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                      if X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then
                        refl4Coeff ψ α
                          (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
                          (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
                          (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
                          (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
                        (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                          ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X' / F₀),
                            (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                      else 0
                    else 0) =
                    (let mkA (ν : Fin 4) (Bv : F[X]) (hBm : Bv.Monic) (hBd : Bv.natDegree = a - u ν - s ν) : M F a :=
                        ⟨U ν * gpoly ν * Bv, ((hU_cond.1 ν).1.mul (hU_cond.2.1 ν).1).mul hBm, by
                          rw [((hU_cond.1 ν).1.mul (hU_cond.2.1 ν).1).natDegree_mul hBm, (hU_cond.1 ν).1.natDegree_mul (hU_cond.2.1 ν).1,
                            (hU_cond.1 ν).2, (hU_cond.2.1 ν).2, hBd]; have := hU_cond.2.2.1 ν; have := hU_cond.2.2.2 ν; omega⟩
                     let mkR (ν : Fin 4) (rv : V F (H - u ν)) : V F H :=
                        ⟨U ν * rv.val, Polynomial.mem_degreeLT.mpr (by
                          by_cases hz : rv.val = 0
                          · simp [hz]
                          · have hlt : rv.val.natDegree < H - u ν := by
                              have := Polynomial.mem_degreeLT.mp rv.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
                            rw [degree_eq_natDegree (mul_ne_zero (hU_cond.1 ν).1.ne_zero hz), natDegree_mul (hU_cond.1 ν).1.ne_zero hz,
                              (hU_cond.1 ν).2, Nat.cast_lt]; have := hU_cond.2.2.1 ν; omega)⟩
                     let X' := reducedNum (gpoly 0 * B.1.val) (gpoly 1 * B.2.1.val) (gpoly 2 * B.2.2.1.val) (gpoly 3 * B.2.2.2.val)
                       r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                     let z := refl4Coeff ψ α
                        (mkA 0 B.1.val B.1.2.1 B.1.2.2, mkR 0 r.1)
                        (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2, mkR 1 r.2.1)
                        (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkR 2 r.2.2.1)
                        (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2, mkR 3 r.2.2.2) *
                      (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                        ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X' / F₀),
                          (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                     (if X' ∈ V F (dD' + H - a - j) ∧ F₀ ∣ X' then z else 0) -
                     (if X' ∈ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X' then z else 0)) := fun B _ r _ => by
                  rw [dite_eq_left hU_cond, hsub_eq]
                rw [Finset.sum_congr rfl fun B hB => by
                  rw [Finset.sum_congr rfl (hrew_br B hB), Finset.sum_sub_distrib, mul_sub]]
                rw [Finset.sum_sub_distrib]
                exact (norm_sub_le _ _).trans (add_le_add (hbdJ j (by omega)) (hbdJ (j + 1) le_rfl))
        exact hsplit_s.trans_eq (by ring)
      · -- Empty slice: `V (dD' + H - a - j) ⊆ V 0 = {0}` and `0 ∈ V (dD' + H - a - (j + 1))`!
        have hzero : sliceSum u s F₀ U gpoly = 0 := by
          dsimp only [sliceSum]
          have hemp : ∀ X' : F[X], ¬ (X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1))) := fun X' ⟨h1, h2⟩ => by
            have h0 : dD' + H - a - j = 0 := by omega
            rw [h0] at h1
            have hz : X' = 0 := by
              have := Polynomial.mem_degreeLT.mp h1
              simpa [WithBot.coe_zero] using this
            exact h2 (hz ▸ (V F _).zero_mem)
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun B _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_))
          by_cases hU : (∀ ν, (U ν).Monic ∧ (U ν).natDegree = u ν) ∧ (∀ ν, (gpoly ν).Monic ∧ (gpoly ν).natDegree = s ν) ∧
              (∀ ν, u ν < H) ∧ (∀ ν, s ν ≤ a - u ν)
          · exact (dite_eq_left hU).trans (ite_eq_right fun hc => absurd ⟨hc.1, hc.2.1⟩ (hemp _))
          · exact dite_eq_right hU
        rw [hzero, norm_zero]; positivity
    -- Partition `InnerQ Q` into `∑ v₀, ∑ f₀, ∑ u, ∑ s, ∑ R, ∑ F₀, ∑ U, ∑ gpoly, sliceSum` via bijection!
    -- For cleanliness, build the exact finite index set `Slices` of `(v₀, f₀, u, s, R, F₀, U, gpoly)`
    -- and verify the exact sum equality `InnerQ Q = ∑ sl ∈ Slices, sliceSum sl`.
    let Slices_deg (v₀ : Fin (a + 1)) (f₀ : Fin (a + 1)) (u : Fin 4 → Fin (a + 1)) (s : Fin 4 → Fin (a + 1)) : ℂ :=
      if v₀.val ≤ g ∧ f₀.val ≤ v₀.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
          (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val) then
        ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
          ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
            ∑ U ∈ ((Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val))),
              ∑ gp ∈ ((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                  (fun gp =>
                    let Uf : Fin 4 → F[X] := ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val]
                    let gf : Fin 4 → F[X] := ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
                    validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀ Uf gf)),
                let Uf : Fin 4 → F[X] := ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val]
                let gf : Fin 4 → F[X] := ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
                sliceSum (fun ν => (u ν).val) (fun ν => (s ν).val) F₀ Uf gf
      else 0
    have hnorm_Slices : ∀ (v₀ f₀ : Fin (a + 1)) (u s : Fin 4 → Fin (a + 1)),
        ‖Slices_deg v₀ f₀ u s‖ ≤
          2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
            q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (i : ℤ) * q ^ (-(ℓ : ℤ)) * q ^ (-(τ : ℤ)) := by
      intro v₀ f₀ u s
      dsimp only [Slices_deg]
      split_ifs with hcond
      · obtain ⟨hv₀g, hf₀v, he_eq, hu_lt, hs_le⟩ := hcond
        set uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
        -- Do the triangle inequality directly over `R, F₀, U, gp`:
        have hbd_each : ∀ (R : M F v₀.val) (F₀ : F[X])
            (U : M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)
            (gp : M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val),
            let Uf : Fin 4 → F[X] := ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val]
            let gf : Fin 4 → F[X] := ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
            validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀ Uf gf →
            ‖sliceSum (fun ν => (u ν).val) (fun ν => (s ν).val) F₀ Uf gf‖ ≤
            2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
              q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) *
              q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) :=
          fun R F₀ U gp hvg =>
            hslice_le v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
              ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
              hv₀g hf₀v hu_lt hs_le hvg
        have hRQ_card : ∀ (R : M F v₀.val) (sν : ℕ), sν ≤ a →
            (((Finset.univ : Finset (M F sν)).filter
              (fun g => AsymmetricRough.factorSet g.val ⊆ AsymmetricRough.factorSet (R.val * Q.val))).card : ℝ) ≤
            Csm * q ^ (ε₁ * (a : ℝ)) := fun R sν hsν => by
          have hRQ_ne : R.val * Q.val ≠ 0 := (R.2.1.mul Q.2.1).ne_zero
          have hRQ_d : (R.val * Q.val).natDegree ≤ 4 * a := by
            rw [R.2.1.natDegree_mul Q.2.1, R.2.2, Q.2.2]; omega
          have hcard_le : ((Finset.univ : Finset (M F sν)).filter
              (fun g => AsymmetricRough.factorSet g.val ⊆ AsymmetricRough.factorSet (R.val * Q.val))).card ≤
              smoothCount (F := F) (R.val * Q.val) sν :=
            Finset.card_le_card fun g hg => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, g.2.1, fun p hp =>
                ((AsymmetricRough.mem_factorSet hRQ_ne).mp ((Finset.mem_filter.mp hg).2 hp)).2.2⟩
          exact (Nat.cast_le (α := ℝ).mpr hcard_le).trans (hsm a (R.val * Q.val) sν hRQ_ne hsν hRQ_d)
        calc ‖∑ R ∈ _, ∑ F₀ ∈ _, ∑ U ∈ _, ∑ gp ∈ _, _‖
            ≤ ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
              ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
              ∑ U ∈ (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)),
              ∑ gp ∈ (Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter _,
                (2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                  q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) *
                  q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun R _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun F₀ _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun gp hgp =>
                      hbd_each R F₀ U gp (Finset.mem_filter.mp hgp).2))))
          _ ≤ q ^ v₀.val * (Cdiv * q ^ (ε₁ * (a : ℝ))) * q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 *
              (2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) *
                q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))) := by
              have hgp_le : ∀ (R : M F v₀.val) (F₀ : F[X])
                  (U : M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val),
                  (((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                    (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val])).card : ℝ) ≤
                  (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 := fun R F₀ U => by
                let Sm (ν : Fin 4) := (Finset.univ : Finset (M F (s ν).val)).filter
                  (fun g => AsymmetricRough.factorSet g.val ⊆ AsymmetricRough.factorSet (R.val * Q.val))
                have hsub : ((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                    (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val])) ⊆
                    Sm 0 ×ˢ (Sm 1 ×ˢ (Sm 2 ×ˢ Sm 3)) := fun gp hgp => by
                  have h := (Finset.mem_filter.mp hgp).2.2.2.2.2.2.2.2.2.1
                  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 0).2.2⟩,
                    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 1).2.2⟩,
                      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 2).2.2⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 3).2.2⟩⟩⟩⟩
                have hc : (((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                    (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val])).card : ℝ) ≤
                    ((Sm 0).card : ℝ) * (((Sm 1).card : ℝ) * (((Sm 2).card : ℝ) * ((Sm 3).card : ℝ))) :=
                  (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans_eq (by
                    simp only [Finset.card_product, Nat.cast_mul])
                have h0 := hRQ_card R (s 0).val (by have := hs_le 0; omega)
                have h1 := hRQ_card R (s 1).val (by have := hs_le 1; omega)
                have h2 := hRQ_card R (s 2).val (by have := hs_le 2; omega)
                have h3 := hRQ_card R (s 3).val (by have := hs_le 3; omega)
                have hM0nn : (0 : ℝ) ≤ Csm * q ^ (ε₁ * (a : ℝ)) := by positivity
                exact hc.trans ((mul_le_mul h0 (mul_le_mul h1 (mul_le_mul h2 h3 (Nat.cast_nonneg _) hM0nn)
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hM0nn)
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hM0nn).trans_eq (by ring))
              have hF0_le : ∀ R : M F v₀.val,
                  (((monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val)).card : ℝ) ≤
                  Cdiv * q ^ (ε₁ * (a : ℝ)) := fun R =>
                (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
                  ((hdiv R.val R.2.1.ne_zero).trans (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hq1 (by rw [R.2.2]; nlinarith [Nat.cast_le (α := ℝ).mpr (hv₀g.trans (by omega : g ≤ a))]))
                    (by linarith)))
              have hR_le : (((Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val)).card : ℝ) ≤ q ^ v₀.val :=
                (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans_eq
                  (by rw [Finset.card_univ, card_M, Nat.cast_pow])
              have hU_eq : ((Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)).card : ℝ) = q ^ uStar := by
                dsimp only [uStar, q]
                simp only [Finset.card_univ, Fintype.card_prod, card_M, Nat.cast_pow, ← pow_add]
                congr 1; omega
              simp only [Finset.sum_const, nsmul_eq_mul]
              let K : ℝ := 2 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) *
                q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))
              have hKnn : 0 ≤ K := by dsimp only [K]; positivity
              have hM4nn : 0 ≤ (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 := by positivity
              have hqUnn : 0 ≤ q ^ uStar := pow_nonneg hq0.le uStar
              have hstep_sum :
                  (∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                    ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
                      ∑ U ∈ (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)),
                        (((Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                          (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                            ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val])).card : ℝ) * K) ≤
                  q ^ v₀.val * (Cdiv * q ^ (ε₁ * (a : ℝ))) * q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K := by
                calc _ ≤ ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                          ∑ _F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
                            (q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K) :=
                      Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun F₀ _ =>
                        (Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_right (hgp_le R F₀ U) hKnn).trans_eq
                          (by rw [Finset.sum_const, nsmul_eq_mul, hU_eq]; ring)
                  _ = ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                          (((monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val)).card : ℝ) *
                            (q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K) :=
                      Finset.sum_congr rfl fun R _ => by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ _R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                          (Cdiv * q ^ (ε₁ * (a : ℝ))) * (q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K) :=
                      Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_right (hF0_le R)
                        (mul_nonneg (mul_nonneg hqUnn hM4nn) hKnn)
                  _ = (((Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val)).card : ℝ) *
                        ((Cdiv * q ^ (ε₁ * (a : ℝ))) * (q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ q ^ v₀.val * (Cdiv * q ^ (ε₁ * (a : ℝ))) * q ^ uStar * (Csm * q ^ (ε₁ * (a : ℝ))) ^ 4 * K :=
                      (mul_le_mul_of_nonneg_right hR_le
                        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hqUnn hM4nn) hKnn))).trans_eq (by ring)
              exact hstep_sum
          _ ≤ _ := by
              have hz_eq : q ^ v₀.val * q ^ uStar *
                  q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ)) =
                  q ^ (4 * (a + H)) * q ^ (i : ℤ) * q ^ (-(ℓ : ℤ)) * q ^ (-(τ : ℤ)) := by
                rw [← zpow_natCast q v₀.val, ← zpow_natCast q uStar, ← zpow_natCast q (4 * (a + H))]
                repeat rw [← zpow_add₀ hq0.ne']
                congr 1; push_cast; ring
              have heps_le : q ^ (ε₁ * (a : ℝ)) * (q ^ (ε₁ * (a : ℝ))) ^ 4 *
                  q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ)) ≤
                  q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast (q ^ (ε₁ * (a : ℝ))) 4, ← Real.rpow_mul hq0.le,
                  ← Real.rpow_add hq0, ← Real.rpow_add hq0]
                refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
                have hR1 : (f₀.val : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hf₀v.trans (hv₀g.trans (by omega : g ≤ a)))
                have hR2 : (ℓ : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hℓ_le_3a
                have hR3 : ((a - H : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a H
                have hR4 : (j : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : j ≤ a)
                have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
                push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
              calc _ = 2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                    (q ^ (ε₁ * (a : ℝ)) * (q ^ (ε₁ * (a : ℝ))) ^ 4 *
                      q ^ (13 * ε₁ * (a : ℝ) + 2 * ε₁ * ((f₀.val + ℓ + (a - H) + j + 2 : ℕ) : ℝ) + ε₁ * ((f₀.val + ℓ : ℕ) : ℝ))) *
                    (q ^ v₀.val * q ^ uStar *
                      q ^ ((4 * (a + H) : ℤ) + (i : ℤ) - (v₀.val : ℤ) - (ℓ : ℤ) - (uStar : ℤ) - (τ : ℤ))) := by ring
                _ ≤ _ := by
                    rw [hz_eq]
                    have hnn : 0 ≤ 2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) := by positivity
                    have hz_nn : 0 ≤ q ^ (4 * (a + H)) * q ^ (i : ℤ) * q ^ (-(ℓ : ℤ)) * q ^ (-(τ : ℤ)) := by positivity
                    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps_le hnn) hz_nn).trans_eq (by ring)
      · rw [norm_zero]; positivity
    -- Connect `InnerQ Q` to `∑ v₀, ∑ f₀, ∑ u, ∑ s, Slices_deg v₀ f₀ u s` by exact canonical bijection!
    have hInner_eq : InnerQ Q =
        ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
          Slices_deg v₀ f₀ u s := by
      -- Flatten LHS to a sum over `LHS_set` of `(A, r, E)` and RHS to `RHS_set` of `(v₀, f₀, u, s, R, F₀, U, gp, B, r')`,
      -- then prove `Finset.sum_bij` between them!
      let LHS_set := A_g.biUnion fun A => R_all.biUnion fun r =>
        let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
        if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧ X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
          ((squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter
            (fun E => E.natDegree = e ∧ ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E)).image
            fun E => (A, r, E)
        else ∅
      let termL (t : (M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X]) : ℂ :=
        let A := t.1; let r := t.2.1; let E := t.2.2
        let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
        (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
        (moebius F E : ℂ) *
        (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
          ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
            (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
      have hLHS_flat : InnerQ Q = ∑ t ∈ LHS_set, termL t := by
        dsimp only [InnerQ, LHS_set]
        rw [Finset.sum_biUnion (fun A₁ _ A₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_biUnion] at h1 h2
          obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
          split_ifs at h1' with c1 <;> split_ifs at h2' with c2
          · simp only [Finset.mem_image] at h1' h2'
            obtain ⟨_, _, rfl⟩ := h1'; obtain ⟨_, _, hEq⟩ := h2'
            exact hne (congrArg Prod.fst hEq).symm
          · simp at h2'
          · simp at h1'
          · simp at h1')]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          split_ifs at h1 with c1 <;> split_ifs at h2 with c2
          · simp only [Finset.mem_image] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hEq⟩ := h2
            exact hne (congrArg (fun z => z.2.1) hEq).symm
          · simp at h2
          · simp at h1
          · simp at h1)]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hc
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_image (fun E₁ _ E₂ _ hEq => congrArg (fun z => z.2.2) hEq)]
          refine Finset.sum_congr rfl fun E _ => by dsimp only [termL]; ring
        · simp
      -- Flatten RHS using `LHS_set` directly as the bijection image of valid tuples!
      -- Even simpler: prove `LHS_set = RHS_set_img` by exact forward & backward membership,
      -- then each `sliceSum` equals `∑ t ∈ LHS_set.filter (mapsTo sl), termL t`!
      let mkKey (t : (M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X]) :
          F[X] × F[X] × (F[X] × F[X] × F[X] × F[X]) × (F[X] × F[X] × F[X] × F[X]) :=
        let Ap := (t.1.1.val, t.1.2.1.val, t.1.2.2.1.val, t.1.2.2.2.val)
        let D := lcm4 t.1.1.val t.1.2.1.val t.1.2.2.1.val t.1.2.2.2.val
        let C := (t.1.1.val * t.1.2.1.val * t.1.2.2.1.val * t.1.2.2.2.val) / D
        let U0 := canonU Ap t.2.2 0; let U1 := canonU Ap t.2.2 1
        let U2 := canonU Ap t.2.2 2; let U3 := canonU Ap t.2.2 3
        let M_cq := C * Q.val
        (polyRad C, canonF0 Ap t.2.2, (U0, U1, U2, U3),
          (canonSmoothPart M_cq (t.1.1.val / U0), canonSmoothPart M_cq (t.1.2.1.val / U1),
           canonSmoothPart M_cq (t.1.2.2.1.val / U2), canonSmoothPart M_cq (t.1.2.2.2.val / U3)))
      let keyMatch (v₀ f₀ : ℕ) (u s : Fin 4 → ℕ) (R F₀ : F[X]) (U gp : Fin 4 → F[X])
          (t : (M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H) × F[X]) : Prop :=
        t ∈ LHS_set ∧ mkKey t = (R, F₀, (U 0, U 1, U 2, U 3), (gp 0, gp 1, gp 2, gp 3))
      have hpart : ∀ (v₀ f₀ : Fin (a + 1)) (u s : Fin 4 → Fin (a + 1))
          (R : M F v₀.val) (F₀ : F[X])
          (U : M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)
          (gp : M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val),
          v₀.val ≤ g → f₀.val ≤ v₀.val →
          f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e →
          (∀ ν, (u ν).val < H) → (∀ ν, (s ν).val ≤ a - (u ν).val) →
          validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
            ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val] →
          sliceSum (fun ν => (u ν).val) (fun ν => (s ν).val) F₀
            ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val] =
          ∑ t ∈ LHS_set.filter (fun t =>
            mkKey t = (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
              (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val))), termL t := by
        intro v₀ f₀ u s R F₀ U gp hv₀g hf₀v he_eq hu_lt hs_le hvg
        obtain ⟨hRm, hRd, hRsq, hF₀R, hF₀d, hF₀sq, hUp, hUcop, hgp, hUg_cop,
          hGdeg, hradC, hU_C_cop, hQndvd, hF₀G, h2v, hvS, hgS, hgS0⟩ := hvg
        set Uf : Fin 4 → F[X] := ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val]
        set gf : Fin 4 → F[X] := ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]
        set U_all := Uf 0 * Uf 1 * Uf 2 * Uf 3
        set G_lcm := lcm4 (gf 0) (gf 1) (gf 2) (gf 3)
        set C := (gf 0 * gf 1 * gf 2 * gf 3) / G_lcm
        have hGm : G_lcm.Monic := lcm4_monic (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero
        have hDC_g : G_lcm * C = gf 0 * gf 1 * gf 2 * gf 3 :=
          EuclideanDomain.mul_div_cancel' hGm.ne_zero
            (lcm4_dvd_prod4 (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero)
        have hCm : C.Monic := hGm.of_mul_monic_left (hDC_g.symm ▸ ((((hgp 0).1.mul (hgp 1).1).mul (hgp 2).1).mul (hgp 3).1))
        have hF₀m : F₀.Monic := ((mem_monicDivisors_iff hRm.ne_zero).mp hF₀R).1
        have hF₀dvdR : F₀ ∣ R.val := ((mem_monicDivisors_iff hRm.ne_zero).mp hF₀R).2
        have hUall_m : U_all.Monic := (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).mul (hUp 3).1
        have hU_cond : (∀ ν, (Uf ν).Monic ∧ (Uf ν).natDegree = (u ν).val) ∧
            (∀ ν, (gf ν).Monic ∧ (gf ν).natDegree = (s ν).val) ∧
            (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val) :=
          ⟨fun ν => ⟨(hUp ν).1, (hUp ν).2.1⟩, fun ν => ⟨(hgp ν).1, (hgp ν).2.1⟩, hu_lt, hs_le⟩
        have hfs_CQ : AsymmetricRough.factorSet (C * Q.val) = AsymmetricRough.factorSet (R.val * Q.val) := by
          rw [factorSet_mul_eq hCm.ne_zero Q.2.1.ne_zero, factorSet_mul_eq hRm.ne_zero Q.2.1.ne_zero,
            ← hradC, factorSet_polyRad hCm.ne_zero]
        have hU_cop_g : ∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (Uf ν) (gf μ) := hUg_cop
        have hU_cop_U : ∀ ν μ : Fin 4, ν ≠ μ → IsCoprime (Uf ν) (Uf μ) := hUcop
        have hE_m : (F₀ * U_all).Monic := hF₀m.mul hUall_m
        have hUpd : ∀ ν : Fin 4, (Uf ν).natDegree = (u ν).val := fun ν => (hUp ν).2.1
        have hgpd : ∀ ν : Fin 4, (gf ν).natDegree = (s ν).val := fun ν => (hgp ν).2.1
        have hE_sq : Squarefree (F₀ * U_all) := by
          have hFU : IsCoprime F₀ U_all :=
            isCoprime_of_dvd_coprime hU_C_cop.symm (hF₀dvdR.trans (hradC ▸ polyRad_dvd hCm.ne_zero))
          have hU012_3 : IsCoprime (Uf 0 * Uf 1 * Uf 2) (Uf 3) :=
            (((hUcop 0 3 (by decide)).mul_left (hUcop 1 3 (by decide))).mul_left (hUcop 2 3 (by decide)))
          have hU01_2 : IsCoprime (Uf 0 * Uf 1) (Uf 2) :=
            (hUcop 0 2 (by decide)).mul_left (hUcop 1 2 (by decide))
          have hUall_sq : Squarefree U_all :=
            (squarefree_mul_iff.mpr ⟨hU012_3.isRelPrime,
              squarefree_mul_iff.mpr ⟨hU01_2.isRelPrime,
                squarefree_mul_iff.mpr ⟨(hUcop 0 1 (by decide)).isRelPrime, (hUp 0).2.2, (hUp 1).2.2⟩,
                (hUp 2).2.2⟩,
              (hUp 3).2.2⟩)
          exact squarefree_mul_iff.mpr ⟨hFU.isRelPrime, hF₀sq, hUall_sq⟩
        have hE_d : (F₀ * U_all).natDegree = e := by
          rw [hF₀m.natDegree_mul hUall_m, hF₀d,
            (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
            ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
            (hUp 0).1.natDegree_mul (hUp 1).1, hUpd 0, hUpd 1, hUpd 2, hUpd 3]
          rw [← he_eq]; ring
        -- Biject `(B, r')` satisfying `X' ∈ V_j \ V_{j+1} ∧ F₀ ∣ X'` with `LHS_set.filter (mkKey t = ...)`!
        set uStar := (u 0).val + (u 1).val + (u 2).val + (u 3).val
        set dD' := 4 * a - g - uStar
        let GoodB4 :=
          (((Finset.univ : Finset (M F (a - (u 0).val - (s 0).val))).filter (fun B => IsCoprime B.val (U_other Uf 0 * G_lcm * Q.val))) ×ˢ
           (((Finset.univ : Finset (M F (a - (u 1).val - (s 1).val))).filter (fun B => IsCoprime B.val (U_other Uf 1 * G_lcm * Q.val))) ×ˢ
            (((Finset.univ : Finset (M F (a - (u 2).val - (s 2).val))).filter (fun B => IsCoprime B.val (U_other Uf 2 * G_lcm * Q.val))) ×ˢ
             ((Finset.univ : Finset (M F (a - (u 3).val - (s 3).val))).filter (fun B => IsCoprime B.val (U_other Uf 3 * G_lcm * Q.val)))))).filter fun B =>
            IsCoprime B.1.val B.2.1.val ∧ IsCoprime B.1.val B.2.2.1.val ∧ IsCoprime B.1.val B.2.2.2.val ∧
            IsCoprime B.2.1.val B.2.2.1.val ∧ IsCoprime B.2.1.val B.2.2.2.val ∧ IsCoprime B.2.2.1.val B.2.2.2.val
        let GoodR4 := (Finset.univ : Finset (V F (H - (u 0).val) × V F (H - (u 1).val) × V F (H - (u 2).val) × V F (H - (u 3).val))).filter fun r =>
          r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0
        let mkA (ν : Fin 4) (Bv : F[X]) (hBm : Bv.Monic) (hBd : Bv.natDegree = a - (u ν).val - (s ν).val) : M F a :=
          ⟨Uf ν * gf ν * Bv, ((hUp ν).1.mul (hgp ν).1).mul hBm, by
            rw [((hUp ν).1.mul (hgp ν).1).natDegree_mul hBm, (hUp ν).1.natDegree_mul (hgp ν).1,
              hUpd ν, hgpd ν, hBd]; have := hu_lt ν; have := hs_le ν; omega⟩
        let mkR (ν : Fin 4) (rv : V F (H - (u ν).val)) : V F H :=
          ⟨Uf ν * rv.val, Polynomial.mem_degreeLT.mpr (by
            by_cases hz : rv.val = 0
            · simp [hz]
            · have hlt : rv.val.natDegree < H - (u ν).val := by
                have := Polynomial.mem_degreeLT.mp rv.2; rwa [degree_eq_natDegree hz, Nat.cast_lt] at this
              rw [degree_eq_natDegree (mul_ne_zero (hUp ν).1.ne_zero hz), natDegree_mul (hUp ν).1.ne_zero hz,
                hUpd ν, Nat.cast_lt]; have := hu_lt ν; omega)⟩
        let dom := (GoodB4 ×ˢ GoodR4).filter fun br =>
          let X' := reducedNum (gf 0 * br.1.1.val) (gf 1 * br.1.2.1.val) (gf 2 * br.1.2.2.1.val) (gf 3 * br.1.2.2.2.val)
            br.2.1.val br.2.2.1.val br.2.2.2.1.val br.2.2.2.2.val
          X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X'
        have hD_big_of : ∀ B ∈ GoodB4,
            let D' := G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val
            lcm4 (gf 0 * B.1.val) (gf 1 * B.2.1.val) (gf 2 * B.2.2.1.val) (gf 3 * B.2.2.2.val) = D' ∧
            lcm4 (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val) (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val) =
              U_all * D' := fun B hB => by
          obtain ⟨hBall, hc12, hc13, hc14, hc23, hc24, hc34⟩ := Finset.mem_filter.mp hB
          obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
          obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
          obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
          have hBc : ∀ {ν : Fin 4} {Bv : F[X]}, IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) →
              IsCoprime Bv (gf 0 * gf 1 * gf 2 * gf 3) := fun hcop => by
            have hG : IsCoprime _ G_lcm := hcop.of_mul_right_left.of_mul_right_right
            obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero
            have hc' : ∀ {x : F[X]}, x ∣ G_lcm → IsCoprime _ x := fun hd => (isCoprime_of_dvd_coprime hG.symm hd).symm
            exact (((hc' d0).mul_right (hc' d1)).mul_right (hc' d2)).mul_right (hc' d3)
          have hBU : ∀ {ν μ : Fin 4} {Bv : F[X]}, ν ≠ μ → IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) →
              IsCoprime (Uf μ) Bv := fun {ν μ Bv} hne hcop => by
            have hU : IsCoprime Bv (U_other Uf ν) := hcop.of_mul_right_left.of_mul_right_left
            have hd : Uf μ ∣ U_other Uf ν := Finset.dvd_prod_of_mem Uf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩)
            exact isCoprime_of_dvd_coprime hU.symm hd
          have hD'eq := lcm4_smooth_coprime_eq (hgp 0).1 (hgp 1).1 (hgp 2).1 (hgp 3).1 B.1.2.1 B.2.1.2.1 B.2.2.1.2.1 B.2.2.2.2.1
            hc12 hc13 hc14 hc23 hc24 hc34
            (hBc (Finset.mem_filter.mp hb0).2) (hBc (Finset.mem_filter.mp hb1).2)
            (hBc (Finset.mem_filter.mp hb2).2) (hBc (Finset.mem_filter.mp hb3).2)
          refine ⟨hD'eq, ?_⟩
          have hcopUA : ∀ {ν μ : Fin 4} {Bμ : F[X]}, ν ≠ μ → IsCoprime (Uf ν) Bμ → IsCoprime (Uf ν) (gf μ * Bμ) :=
            fun hne hcb => (hU_cop_g _ _ hne).mul_right hcb
          have hc12' := hcopUA (ν := 0) (μ := 1) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb1).2)
          have hc13' := hcopUA (ν := 0) (μ := 2) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb2).2)
          have hc14' := hcopUA (ν := 0) (μ := 3) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb3).2)
          have hc21' := hcopUA (ν := 1) (μ := 0) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb0).2)
          have hc23' := hcopUA (ν := 1) (μ := 2) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb2).2)
          have hc24' := hcopUA (ν := 1) (μ := 3) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb3).2)
          have hc31' := hcopUA (ν := 2) (μ := 0) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb0).2)
          have hc32' := hcopUA (ν := 2) (μ := 1) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb1).2)
          have hc34' := hcopUA (ν := 2) (μ := 3) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb3).2)
          have hc41' := hcopUA (ν := 3) (μ := 0) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb0).2)
          have hc42' := hcopUA (ν := 3) (μ := 1) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb1).2)
          have hc43' := hcopUA (ν := 3) (μ := 2) (by decide) (hBU (by decide) (Finset.mem_filter.mp hb2).2)
          have hAm0 := (hUp 0).1.mul ((hgp 0).1.mul B.1.2.1)
          have hAm1 := (hUp 1).1.mul ((hgp 1).1.mul B.2.1.2.1)
          have hAm2 := (hUp 2).1.mul ((hgp 2).1.mul B.2.2.1.2.1)
          have hAm3 := (hUp 3).1.mul ((hgp 3).1.mul B.2.2.2.2.1)
          set D' := lcm4 (gf 0 * B.1.val) (gf 1 * B.2.1.val) (gf 2 * B.2.2.1.val) (gf 3 * B.2.2.2.val)
          have hD'm := lcm4_monic ((hgp 0).1.mul B.1.2.1).ne_zero ((hgp 1).1.mul B.2.1.2.1).ne_zero
            ((hgp 2).1.mul B.2.2.1.2.1).ne_zero ((hgp 3).1.mul B.2.2.2.2.1).ne_zero
          obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all hAm0.ne_zero hAm1.ne_zero hAm2.ne_zero hAm3.ne_zero
          obtain ⟨e0, e1, e2, e3⟩ := dvd_lcm4_all ((hgp 0).1.mul B.1.2.1).ne_zero ((hgp 1).1.mul B.2.1.2.1).ne_zero
            ((hgp 2).1.mul B.2.2.1.2.1).ne_zero ((hgp 3).1.mul B.2.2.2.2.1).ne_zero
          have hDm' := lcm4_monic hAm0.ne_zero hAm1.ne_zero hAm2.ne_zero hAm3.ne_zero
          let D_big := lcm4 (Uf 0 * (gf 0 * B.1.val)) (Uf 1 * (gf 1 * B.2.1.val)) (Uf 2 * (gf 2 * B.2.2.1.val)) (Uf 3 * (gf 3 * B.2.2.2.val))
          have hUD_dvd : U_all ∣ D_big :=
            (((hU_cop_U 0 3 (by decide)).mul_left (hU_cop_U 1 3 (by decide))).mul_left (hU_cop_U 2 3 (by decide))).mul_dvd
              (((hU_cop_U 0 2 (by decide)).mul_left (hU_cop_U 1 2 (by decide))).mul_dvd
                ((hU_cop_U 0 1 (by decide)).mul_dvd ((dvd_mul_right _ _).trans d0) ((dvd_mul_right _ _).trans d1))
                ((dvd_mul_right _ _).trans d2))
              ((dvd_mul_right _ _).trans d3)
          have hD_dvd_UD' : D_big ∣ U_all * D' :=
            lcm4_dvd_of_dvd_all hAm0.ne_zero hAm1.ne_zero hAm2.ne_zero hAm3.ne_zero
              (mul_dvd_mul ⟨Uf 1 * Uf 2 * Uf 3, by dsimp only [U_all]; ring⟩ e0)
              (mul_dvd_mul ⟨Uf 0 * Uf 2 * Uf 3, by dsimp only [U_all]; ring⟩ e1)
              (mul_dvd_mul ⟨Uf 0 * Uf 1 * Uf 3, by dsimp only [U_all]; ring⟩ e2)
              (mul_dvd_mul ⟨Uf 0 * Uf 1 * Uf 2, by dsimp only [U_all]; ring⟩ e3)
          have hD'_dvd_quot : D' ∣ D_big / U_all := by
            have hmulU := EuclideanDomain.mul_div_cancel' hUall_m.ne_zero hUD_dvd
            have hrow : ∀ {Ua Ub Uc U1 A1' : F[X]}, Ua.Monic → Ub.Monic → Uc.Monic → U1.Monic → A1'.Monic →
                U_all = Ua * Ub * Uc * U1 → Ua ∣ D_big → Ub ∣ D_big → Uc ∣ D_big → U1 * A1' ∣ D_big →
                IsCoprime Ua Ub → IsCoprime Ua Uc → IsCoprime Ub Uc →
                IsCoprime Ua (U1 * A1') → IsCoprime Ub (U1 * A1') → IsCoprime Uc (U1 * A1') → A1' ∣ D_big / U_all :=
              fun {Ua Ub Uc U1 A1'} _ _ _ _ _ hUeq ha hb hc h1 hab hac hbc ha1 hb1 hc1 => by
                have hAll := ((ha1.mul_left hb1).mul_left hc1).mul_dvd
                  ((hac.mul_left hbc).mul_dvd (hab.mul_dvd ha hb) hc) h1
                rw [show Ua * Ub * Uc * (U1 * A1') = U_all * A1' by rw [hUeq]; ring, ← hmulU] at hAll
                exact (mul_dvd_mul_iff_left hUall_m.ne_zero).mp hAll
            exact lcm4_dvd_of_dvd_all ((hgp 0).1.mul B.1.2.1).ne_zero ((hgp 1).1.mul B.2.1.2.1).ne_zero
              ((hgp 2).1.mul B.2.2.1.2.1).ne_zero ((hgp 3).1.mul B.2.2.2.2.1).ne_zero
              (hrow (hUp 1).1 (hUp 2).1 (hUp 3).1 (hUp 0).1 ((hgp 0).1.mul B.1.2.1) (by dsimp only [U_all]; ring)
                ((dvd_mul_right _ _).trans d1) ((dvd_mul_right _ _).trans d2) ((dvd_mul_right _ _).trans d3) d0
                (hU_cop_U 1 2 (by decide)) (hU_cop_U 1 3 (by decide)) (hU_cop_U 2 3 (by decide))
                ((hU_cop_U 1 0 (by decide)).mul_right hc21') ((hU_cop_U 2 0 (by decide)).mul_right hc31') ((hU_cop_U 3 0 (by decide)).mul_right hc41'))
              (hrow (hUp 0).1 (hUp 2).1 (hUp 3).1 (hUp 1).1 ((hgp 1).1.mul B.2.1.2.1) (by dsimp only [U_all]; ring)
                ((dvd_mul_right _ _).trans d0) ((dvd_mul_right _ _).trans d2) ((dvd_mul_right _ _).trans d3) d1
                (hU_cop_U 0 2 (by decide)) (hU_cop_U 0 3 (by decide)) (hU_cop_U 2 3 (by decide))
                ((hU_cop_U 0 1 (by decide)).mul_right hc12') ((hU_cop_U 2 1 (by decide)).mul_right hc32') ((hU_cop_U 3 1 (by decide)).mul_right hc42'))
              (hrow (hUp 0).1 (hUp 1).1 (hUp 3).1 (hUp 2).1 ((hgp 2).1.mul B.2.2.1.2.1) (by dsimp only [U_all]; ring)
                ((dvd_mul_right _ _).trans d0) ((dvd_mul_right _ _).trans d1) ((dvd_mul_right _ _).trans d3) d2
                (hU_cop_U 0 1 (by decide)) (hU_cop_U 0 3 (by decide)) (hU_cop_U 1 3 (by decide))
                ((hU_cop_U 0 2 (by decide)).mul_right hc13') ((hU_cop_U 1 2 (by decide)).mul_right hc23') ((hU_cop_U 3 2 (by decide)).mul_right hc43'))
              (hrow (hUp 0).1 (hUp 1).1 (hUp 2).1 (hUp 3).1 ((hgp 3).1.mul B.2.2.2.2.1) rfl
                ((dvd_mul_right _ _).trans d0) ((dvd_mul_right _ _).trans d1) ((dvd_mul_right _ _).trans d2) d3
                (hU_cop_U 0 1 (by decide)) (hU_cop_U 0 2 (by decide)) (hU_cop_U 1 2 (by decide))
                ((hU_cop_U 0 3 (by decide)).mul_right hc14') ((hU_cop_U 1 3 (by decide)).mul_right hc24') ((hU_cop_U 2 3 (by decide)).mul_right hc34'))
          rw [show Uf 0 * gf 0 * B.1.val = Uf 0 * (gf 0 * B.1.val) by ring,
            show Uf 1 * gf 1 * B.2.1.val = Uf 1 * (gf 1 * B.2.1.val) by ring,
            show Uf 2 * gf 2 * B.2.2.1.val = Uf 2 * (gf 2 * B.2.2.1.val) by ring,
            show Uf 3 * gf 3 * B.2.2.2.val = Uf 3 * (gf 3 * B.2.2.2.val) by ring]
          have hEqU : D_big = U_all * D' := eq_of_monic_of_associated hDm' (hUall_m.mul hD'm) (associated_of_dvd_dvd hD_dvd_UD' (by
            rw [← EuclideanDomain.mul_div_cancel' hUall_m.ne_zero hUD_dvd]; exact mul_dvd_mul_left U_all hD'_dvd_quot))
          dsimp only [D_big, D'] at hEqU
          exact hEqU.trans (congrArg (U_all * ·) hD'eq)
        have hLHS_dom : sliceSum (fun ν => (u ν).val) (fun ν => (s ν).val) F₀ Uf gf =
            ∑ br ∈ dom, termL ((mkA 0 br.1.1.val br.1.1.2.1 br.1.1.2.2,
              mkA 1 br.1.2.1.val br.1.2.1.2.1 br.1.2.1.2.2,
              mkA 2 br.1.2.2.1.val br.1.2.2.1.2.1 br.1.2.2.1.2.2,
              mkA 3 br.1.2.2.2.val br.1.2.2.2.2.1 br.1.2.2.2.2.2),
              (mkR 0 br.2.1, mkR 1 br.2.2.1, mkR 2 br.2.2.2.1, mkR 3 br.2.2.2.2), F₀ * U_all) := by
          dsimp only [sliceSum, dom]
          conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [dite_eq_left hU_cond]
          dsimp only
          by_cases hc :
              let X' := reducedNum (gf 0 * B.1.val) (gf 1 * B.2.1.val) (gf 2 * B.2.2.1.val) (gf 3 * B.2.2.2.val)
                r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
              X' ∈ V F (dD' + H - a - j) ∧ X' ∉ V F (dD' + H - a - (j + 1)) ∧ F₀ ∣ X'
          · rw [ite_eq_left hc, ite_eq_left hc]
            obtain ⟨hD'eq, hD_big⟩ := hD_big_of B hB
            have hX_div_eq : reducedNum (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val)
                (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val)
                (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) / (F₀ * U_all) =
              reducedNum (gf 0 * B.1.val) (gf 1 * B.2.1.val) (gf 2 * B.2.2.1.val) (gf 3 * B.2.2.2.val)
                r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / F₀ := by
              set A'0 := gf 0 * B.1.val; set A'1 := gf 1 * B.2.1.val
              set A'2 := gf 2 * B.2.2.1.val; set A'3 := gf 3 * B.2.2.2.val
              set D' := lcm4 A'0 A'1 A'2 A'3
              have hA'm0 : A'0.Monic := (hgp 0).1.mul B.1.2.1
              have hA'm1 : A'1.Monic := (hgp 1).1.mul B.2.1.2.1
              have hA'm2 : A'2.Monic := (hgp 2).1.mul B.2.2.1.2.1
              have hA'm3 : A'3.Monic := (hgp 3).1.mul B.2.2.2.2.1
              have hDeq : lcm4 (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val)
                  (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val) = U_all * D' := by
                rw [hD_big, hD'eq]
              obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
              obtain ⟨e0, e1, e2, e3⟩ := dvd_lcm4_all ((hUp 0).1.mul hA'm0).ne_zero ((hUp 1).1.mul hA'm1).ne_zero
                ((hUp 2).1.mul hA'm2).ne_zero ((hUp 3).1.mul hA'm3).ne_zero
              have hq : ∀ {Uν A'ν Urest : F[X]}, Uν.Monic → A'ν.Monic → A'ν ∣ D' →
                  Uν * A'ν ∣ U_all * D' → Uν * Urest = U_all →
                  (U_all * D') / (Uν * A'ν) = Urest * (D' / A'ν) :=
                fun {Uν A'ν Urest} hUm hAm hAD hUAD hUr => mul_left_cancel₀ (hUm.mul hAm).ne_zero (by
                  rw [EuclideanDomain.mul_div_cancel' (hUm.mul hAm).ne_zero hUAD]
                  have := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
                  calc U_all * D' = (Uν * Urest) * (A'ν * (D' / A'ν)) := by rw [hUr, this]
                    _ = Uν * A'ν * (Urest * (D' / A'ν)) := by ring)
              have hq0 := hq (Urest := Uf 1 * Uf 2 * Uf 3) (hUp 0).1 hA'm0 d0 (by rw [← hDeq]; simpa only [mul_assoc] using e0) (by dsimp only [U_all]; ring)
              have hq1 := hq (Urest := Uf 0 * Uf 2 * Uf 3) (hUp 1).1 hA'm1 d1 (by rw [← hDeq]; simpa only [mul_assoc] using e1) (by dsimp only [U_all]; ring)
              have hq2 := hq (Urest := Uf 0 * Uf 1 * Uf 3) (hUp 2).1 hA'm2 d2 (by rw [← hDeq]; simpa only [mul_assoc] using e2) (by dsimp only [U_all]; ring)
              have hq3 := hq (Urest := Uf 0 * Uf 1 * Uf 2) (hUp 3).1 hA'm3 d3 (by rw [← hDeq]; simpa only [mul_assoc] using e3) (by dsimp only [U_all]; ring)
              have hXeq : reducedNum (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val)
                  (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val)
                  (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) =
                U_all * reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val := by
                dsimp only [reducedNum]
                conv_lhs =>
                  rw [hDeq, show Uf 0 * gf 0 * B.1.val = Uf 0 * A'0 by ring,
                    show Uf 1 * gf 1 * B.2.1.val = Uf 1 * A'1 by ring,
                    show Uf 2 * gf 2 * B.2.2.1.val = Uf 2 * A'2 by ring,
                    show Uf 3 * gf 3 * B.2.2.2.val = Uf 3 * A'3 by ring,
                    hq0, hq1, hq2, hq3]
                dsimp only [U_all]; ring
              rw [hXeq]
              exact mul_left_cancel₀ hE_m.ne_zero (by
                have hFX' : F₀ ∣ reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val := hc.2.2
                have hdE : F₀ * U_all ∣ U_all * reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val := by
                  rw [mul_comm F₀ U_all]; exact mul_dvd_mul_left U_all hFX'
                rw [EuclideanDomain.mul_div_cancel' hE_m.ne_zero hdE,
                  show F₀ * U_all * (reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / F₀) =
                    U_all * (F₀ * (reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / F₀)) by ring,
                  EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hFX'])
            dsimp only [termL, mkA, mkR]
            rw [hD_big, hX_div_eq,
              show U_all * (G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) =
                U_all * G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val by ring]
            dsimp only [U_all, G_lcm]
            ring
          · rw [ite_eq_right hc, ite_eq_right hc]; ring
        rw [hLHS_dom]
        refine Finset.sum_bij (fun br _ =>
          ((mkA 0 br.1.1.val br.1.1.2.1 br.1.1.2.2,
            mkA 1 br.1.2.1.val br.1.2.1.2.1 br.1.2.1.2.2,
            mkA 2 br.1.2.2.1.val br.1.2.2.1.2.1 br.1.2.2.1.2.2,
            mkA 3 br.1.2.2.2.val br.1.2.2.2.2.1 br.1.2.2.2.2.2),
           (mkR 0 br.2.1, mkR 1 br.2.2.1, mkR 2 br.2.2.2.1, mkR 3 br.2.2.2.2), F₀ * U_all))
          ?_ ?_ ?_ (fun _ _ => rfl)
        · -- `mapsTo`
          intro ⟨B, r⟩ hbr
          obtain ⟨hBR, hX'in, hX'out, hF₀X'⟩ := Finset.mem_filter.mp hbr
          obtain ⟨hB, hr⟩ := Finset.mem_product.mp hBR
          obtain ⟨hBall, hc12, hc13, hc14, hc23, hc24, hc34⟩ := Finset.mem_filter.mp hB
          obtain ⟨hb0, hb123⟩ := Finset.mem_product.mp hBall
          obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hb123
          obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
          obtain ⟨hr0, hr1, hr2, hr3⟩ := (Finset.mem_filter.mp hr).2
          obtain ⟨hD'eq, hD_big⟩ := hD_big_of B hB
          have hBc : ∀ {ν : Fin 4} {Bv : F[X]}, IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) →
              IsCoprime Bv (gf 0 * gf 1 * gf 2 * gf 3) ∧ IsCoprime Bv C ∧ IsCoprime Bv Q.val := fun hcop => by
            have hG : IsCoprime _ G_lcm := hcop.of_mul_right_left.of_mul_right_right
            have hQ : IsCoprime _ Q.val := hcop.of_mul_right_right
            obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero
            have hc' : ∀ {x : F[X]}, x ∣ G_lcm → IsCoprime _ x := fun hd => (isCoprime_of_dvd_coprime hG.symm hd).symm
            have hcg := (((hc' d0).mul_right (hc' d1)).mul_right (hc' d2)).mul_right (hc' d3)
            have hC_dvd : C ∣ gf 0 * gf 1 * gf 2 * gf 3 := ⟨G_lcm, hDC_g.symm.trans (mul_comm _ _)⟩
            exact ⟨hcg, (isCoprime_of_dvd_coprime hcg.symm hC_dvd).symm, hQ⟩
          have hb0c := hBc (Finset.mem_filter.mp hb0).2
          have hb1c := hBc (Finset.mem_filter.mp hb1).2
          have hb2c := hBc (Finset.mem_filter.mp hb2).2
          have hb3c := hBc (Finset.mem_filter.mp hb3).2
          set A'0 := gf 0 * B.1.val; set A'1 := gf 1 * B.2.1.val
          set A'2 := gf 2 * B.2.2.1.val; set A'3 := gf 3 * B.2.2.2.val
          set D' := G_lcm * B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val
          set X' := reducedNum A'0 A'1 A'2 A'3 r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          have hX'ne : X' ≠ 0 := fun hz => hX'out (hz ▸ (V F _).zero_mem)
          have hD'd : D'.natDegree = dD' := by
            dsimp only [D']
            rw [(((hGm.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).natDegree_mul B.2.2.2.2.1,
              ((hGm.mul B.1.2.1).mul B.2.1.2.1).natDegree_mul B.2.2.1.2.1,
              (hGm.mul B.1.2.1).natDegree_mul B.2.1.2.1, hGm.natDegree_mul B.1.2.1,
              hGdeg, B.1.2.2, B.2.1.2.2, B.2.2.1.2.2, B.2.2.2.2.2]
            have := hu_lt 0; have := hu_lt 1; have := hu_lt 2; have := hu_lt 3
            have := hs_le 0; have := hs_le 1; have := hs_le 2; have := hs_le 3
            have := hgS0; have := hHa; have := hgi; have := hτa
            dsimp only [dD', uStar] at hGdeg ⊢; dsimp only at hgS0 hGdeg; omega
          have hDd : (U_all * D').natDegree = 4 * a - g := by
            have hD'm := (((hGm.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1
            rw [hUall_m.natDegree_mul hD'm, hD'd,
              (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
              ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
              (hUp 0).1.natDegree_mul (hUp 1).1, hUpd 0, hUpd 1, hUpd 2, hUpd 3]
            have := hu_lt 0; have := hu_lt 1; have := hu_lt 2; have := hu_lt 3
            have := hs_le 0; have := hs_le 1; have := hs_le 2; have := hs_le 3
            have := hgS0; have := hHa; have := hgi; have := hτa
            dsimp only [dD', uStar] at hGdeg ⊢; dsimp only at hgS0 hGdeg; omega
          have hXeq : reducedNum (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3)
              (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) = U_all * X' := by
            have hA'm0 : A'0.Monic := (hgp 0).1.mul B.1.2.1
            have hA'm1 : A'1.Monic := (hgp 1).1.mul B.2.1.2.1
            have hA'm2 : A'2.Monic := (hgp 2).1.mul B.2.2.1.2.1
            have hA'm3 : A'3.Monic := (hgp 3).1.mul B.2.2.2.2.1
            have hDeq : lcm4 (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3) = U_all * D' := by
              have := hD_big; simpa only [mul_assoc] using this
            obtain ⟨d0, d1, d2, d3⟩ := dvd_lcm4_all hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
            obtain ⟨e0, e1, e2, e3⟩ := dvd_lcm4_all ((hUp 0).1.mul hA'm0).ne_zero ((hUp 1).1.mul hA'm1).ne_zero
              ((hUp 2).1.mul hA'm2).ne_zero ((hUp 3).1.mul hA'm3).ne_zero
            have hq : ∀ {Uν A'ν Urest : F[X]}, Uν.Monic → A'ν.Monic → A'ν ∣ D' →
                Uν * A'ν ∣ U_all * D' → Uν * Urest = U_all →
                (U_all * D') / (Uν * A'ν) = Urest * (D' / A'ν) :=
              fun {Uν A'ν Urest} hUm hAm hAD hUAD hUr => mul_left_cancel₀ (hUm.mul hAm).ne_zero (by
                rw [EuclideanDomain.mul_div_cancel' (hUm.mul hAm).ne_zero hUAD]
                have := EuclideanDomain.mul_div_cancel' hAm.ne_zero hAD
                calc U_all * D' = (Uν * Urest) * (A'ν * (D' / A'ν)) := by rw [hUr, this]
                  _ = Uν * A'ν * (Urest * (D' / A'ν)) := by ring)
            dsimp only [reducedNum]
            conv_lhs =>
              rw [hDeq,
                hq (Urest := Uf 1 * Uf 2 * Uf 3) (hUp 0).1 hA'm0 (hD'eq ▸ d0) (hDeq ▸ e0) (by dsimp only [U_all]; ring),
                hq (Urest := Uf 0 * Uf 2 * Uf 3) (hUp 1).1 hA'm1 (hD'eq ▸ d1) (hDeq ▸ e1) (by dsimp only [U_all]; ring),
                hq (Urest := Uf 0 * Uf 1 * Uf 3) (hUp 2).1 hA'm2 (hD'eq ▸ d2) (hDeq ▸ e2) (by dsimp only [U_all]; ring),
                hq (Urest := Uf 0 * Uf 1 * Uf 2) (hUp 3).1 hA'm3 (hD'eq ▸ d3) (hDeq ▸ e3) (by dsimp only [U_all]; ring)]
            dsimp only [X', reducedNum]; rw [hD'eq]; dsimp only [U_all]; ring
          have hXne : U_all * X' ≠ 0 := mul_ne_zero hUall_m.ne_zero hX'ne
          have hX_in : U_all * X' ∈ V F ((4 * a - g) + H - a - j) := by
            have hlt := Polynomial.mem_degreeLT.mp hX'in
            rw [degree_eq_natDegree hX'ne, Nat.cast_lt] at hlt
            refine Polynomial.mem_degreeLT.mpr ?_
            rw [degree_eq_natDegree hXne, natDegree_mul hUall_m.ne_zero hX'ne,
              (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
              ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
              (hUp 0).1.natDegree_mul (hUp 1).1, hUpd 0, hUpd 1, hUpd 2, hUpd 3, Nat.cast_lt]
            have := hu_lt 0; have := hu_lt 1; have := hu_lt 2; have := hu_lt 3
            have := hgS0; dsimp only [dD', uStar] at hlt; omega
          have hX_out : U_all * X' ∉ V F ((4 * a - g) + H - a - (j + 1)) := fun hin => by
            have hlt := Polynomial.mem_degreeLT.mp hin
            rw [degree_eq_natDegree hXne, natDegree_mul hUall_m.ne_zero hX'ne,
              (((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
              ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
              (hUp 0).1.natDegree_mul (hUp 1).1, hUpd 0, hUpd 1, hUpd 2, hUpd 3, Nat.cast_lt] at hlt
            exact hX'out (Polynomial.mem_degreeLT.mpr (by
              rw [degree_eq_natDegree hX'ne, Nat.cast_lt]
              have := hu_lt 0; have := hu_lt 1; have := hu_lt 2; have := hu_lt 3
              have := hgS0; dsimp only [dD', uStar]; omega))
          have hC_big : (Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3)) / (U_all * D') = C := by
            have hD'm := (((hGm.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1
            exact mul_left_cancel₀ (hUall_m.mul hD'm).ne_zero (by
              have hd : U_all * D' ∣ _ := ⟨C, by
                calc Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3)
                    = U_all * (gf 0 * gf 1 * gf 2 * gf 3) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by
                        dsimp only [U_all, A'0, A'1, A'2, A'3]; ring
                  _ = U_all * (G_lcm * C) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by rw [← hDC_g]
                  _ = U_all * D' * C := by dsimp only [D']; ring⟩
              rw [EuclideanDomain.mul_div_cancel' (hUall_m.mul hD'm).ne_zero hd]
              calc Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3)
                  = U_all * (gf 0 * gf 1 * gf 2 * gf 3) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by
                      dsimp only [U_all, A'0, A'1, A'2, A'3]; ring
                _ = U_all * (G_lcm * C) * (B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val) := by rw [← hDC_g]
                _ = U_all * D' * C := by dsimp only [D']; ring)
          -- Verify `mkKey` matches `(R.val, F₀, U, gp)` and `¬ Q.val ∣ canonD'`.
          have hE_D : F₀ * U_all ∣ U_all * D' := by
            have hFD' : F₀ ∣ D' := hF₀G.trans (⟨B.1.val * B.2.1.val * B.2.2.1.val * B.2.2.2.val, by dsimp only [D']; ring⟩)
            rw [mul_comm F₀ U_all]; exact mul_dvd_mul_left U_all hFD'
          have hE_X : F₀ * U_all ∣ U_all * X' := by
            rw [mul_comm F₀ U_all]; exact mul_dvd_mul_left U_all hF₀X'
          have hsp := canon_split_spec (mkA 0 B.1.val B.1.2.1 B.1.2.2).2.1 (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).2.1
            (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).2.1 (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).2.1
            hE_m hE_sq (by simpa only [mkA, hD_big] using hE_D)
            (by dsimp only [mkA, mkR]; rw [show Uf 0 * gf 0 * B.1.val = Uf 0 * A'0 by dsimp only [A'0]; ring,
              show Uf 1 * gf 1 * B.2.1.val = Uf 1 * A'1 by dsimp only [A'1]; ring,
              show Uf 2 * gf 2 * B.2.2.1.val = Uf 2 * A'2 by dsimp only [A'2]; ring,
              show Uf 3 * gf 3 * B.2.2.2.val = Uf 3 * A'3 by dsimp only [A'3]; ring, hXeq]; exact hE_X)
          have hF0_eq : canonF0 ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) = F₀ := by
            unfold canonF0; dsimp only [mkA]
            rw [show lcm4 (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val) (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val) = U_all * D' from hD_big,
              show Uf 0 * gf 0 * B.1.val * (Uf 1 * gf 1 * B.2.1.val) * (Uf 2 * gf 2 * B.2.2.1.val) * (Uf 3 * gf 3 * B.2.2.2.val) =
                Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3) by dsimp only [A'0, A'1, A'2, A'3]; ring,
              hC_big, hradC]
            have hFU : IsCoprime U_all R.val := by
              rw [← hradC]
              by_contra hnot
              obtain ⟨p, hpi, hpU, hpR⟩ := exists_irred_dvd_of_not_coprime hnot hUall_m.ne_zero
              obtain ⟨s1, t1, hst⟩ := hU_C_cop
              exact hpi.not_isUnit (isUnit_of_dvd_one (by
                rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpU s1) (dvd_mul_of_dvd_right (hpR.trans (polyRad_dvd hCm.ne_zero)) t1)))
            have hraw : EuclideanDomain.gcd (F₀ * U_all) R.val ≠ 0 :=
              fun hz => hE_m.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
            refine eq_of_monic_of_associated (Polynomial.monic_normalize hraw) hF₀m (associated_of_dvd_dvd ?_ ?_)
            · have hd1 := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left (F₀ * U_all) R.val)
              have hd2 := (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right (F₀ * U_all) R.val)
              exact (isCoprime_of_dvd_coprime hFU.symm hd2).dvd_of_dvd_mul_right hd1
            · exact (EuclideanDomain.dvd_gcd (dvd_mul_right _ _) hF₀dvdR).trans (normalize_associated _).symm.dvd
          have hEdiv : (F₀ * U_all) / F₀ = U_all :=
            mul_left_cancel₀ hF₀m.ne_zero (EuclideanDomain.mul_div_cancel' hF₀m.ne_zero (dvd_mul_right F₀ U_all))
          have hU_eq : ∀ {ν : Fin 4} {Bv : F[X]} {Urest : F[X]}, Uf ν * Urest = U_all →
              IsCoprime Urest (Uf ν * gf ν * Bv) →
              normalize (EuclideanDomain.gcd U_all (Uf ν * gf ν * Bv)) = Uf ν := fun {ν Bv Urest} hUr hcr => by
            have hraw : EuclideanDomain.gcd U_all (Uf ν * gf ν * Bv) ≠ 0 :=
              fun hz => hUall_m.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
            refine eq_of_monic_of_associated (Polynomial.monic_normalize hraw) (hUp ν).1 (associated_of_dvd_dvd ?_ ?_)
            · have hd1 := (normalize_associated (EuclideanDomain.gcd U_all (Uf ν * gf ν * Bv))).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left U_all (Uf ν * gf ν * Bv))
              have hd2 := (normalize_associated (EuclideanDomain.gcd U_all (Uf ν * gf ν * Bv))).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right U_all (Uf ν * gf ν * Bv))
              exact (isCoprime_of_dvd_coprime hcr.symm hd2).dvd_of_dvd_mul_right (hd1.trans (dvd_of_eq hUr.symm))
            · exact (EuclideanDomain.dvd_gcd (hUr ▸ dvd_mul_right _ _) (by rw [mul_assoc]; exact dvd_mul_right _ _)).trans
                (normalize_associated _).symm.dvd
          have hBU' : ∀ {ν μ : Fin 4} {Bv : F[X]}, ν ≠ μ → IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) →
              IsCoprime (Uf μ) Bv := fun {ν μ Bv} hne hcop => by
            have hU : IsCoprime Bv (U_other Uf ν) := hcop.of_mul_right_left.of_mul_right_left
            exact isCoprime_of_dvd_coprime hU.symm (Finset.dvd_prod_of_mem Uf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩))
          have hU0e : canonU ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) 0 = Uf 0 := by
            unfold canonU; dsimp only; rw [hF0_eq, hEdiv]
            exact hU_eq (Urest := Uf 1 * Uf 2 * Uf 3) (by dsimp only [U_all]; ring) (by
              simpa only [mul_assoc] using ((((hU_cop_U 1 0 (by decide)).mul_left (hU_cop_U 2 0 (by decide))).mul_left (hU_cop_U 3 0 (by decide))).mul_right
                ((((hU_cop_g 1 0 (by decide)).mul_left (hU_cop_g 2 0 (by decide))).mul_left (hU_cop_g 3 0 (by decide))).mul_right
                  (((hBU' (ν := 0) (μ := 1) (by decide) (Finset.mem_filter.mp hb0).2).mul_left
                      (hBU' (ν := 0) (μ := 2) (by decide) (Finset.mem_filter.mp hb0).2)).mul_left
                    (hBU' (ν := 0) (μ := 3) (by decide) (Finset.mem_filter.mp hb0).2)))))
          have hU1e : canonU ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) 1 = Uf 1 := by
            unfold canonU; dsimp only; rw [hF0_eq, hEdiv]
            exact hU_eq (Urest := Uf 0 * Uf 2 * Uf 3) (by dsimp only [U_all]; ring) (by
              simpa only [mul_assoc] using ((((hU_cop_U 0 1 (by decide)).mul_left (hU_cop_U 2 1 (by decide))).mul_left (hU_cop_U 3 1 (by decide))).mul_right
                ((((hU_cop_g 0 1 (by decide)).mul_left (hU_cop_g 2 1 (by decide))).mul_left (hU_cop_g 3 1 (by decide))).mul_right
                  (((hBU' (ν := 1) (μ := 0) (by decide) (Finset.mem_filter.mp hb1).2).mul_left
                      (hBU' (ν := 1) (μ := 2) (by decide) (Finset.mem_filter.mp hb1).2)).mul_left
                    (hBU' (ν := 1) (μ := 3) (by decide) (Finset.mem_filter.mp hb1).2)))))
          have hU2e : canonU ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) 2 = Uf 2 := by
            unfold canonU; dsimp only; rw [hF0_eq, hEdiv]
            exact hU_eq (Urest := Uf 0 * Uf 1 * Uf 3) (by dsimp only [U_all]; ring) (by
              simpa only [mul_assoc] using ((((hU_cop_U 0 2 (by decide)).mul_left (hU_cop_U 1 2 (by decide))).mul_left (hU_cop_U 3 2 (by decide))).mul_right
                ((((hU_cop_g 0 2 (by decide)).mul_left (hU_cop_g 1 2 (by decide))).mul_left (hU_cop_g 3 2 (by decide))).mul_right
                  (((hBU' (ν := 2) (μ := 0) (by decide) (Finset.mem_filter.mp hb2).2).mul_left
                      (hBU' (ν := 2) (μ := 1) (by decide) (Finset.mem_filter.mp hb2).2)).mul_left
                    (hBU' (ν := 2) (μ := 3) (by decide) (Finset.mem_filter.mp hb2).2)))))
          have hU3e : canonU ((mkA 0 B.1.val B.1.2.1 B.1.2.2).val, (mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2).val,
              (mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2).val, (mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2).val) (F₀ * U_all) 3 = Uf 3 := by
            unfold canonU; dsimp only; rw [hF0_eq, hEdiv]
            exact hU_eq (Urest := Uf 0 * Uf 1 * Uf 2) (by dsimp only [U_all]; ring) (by
              simpa only [mul_assoc] using ((((hU_cop_U 0 3 (by decide)).mul_left (hU_cop_U 1 3 (by decide))).mul_left (hU_cop_U 2 3 (by decide))).mul_right
                ((((hU_cop_g 0 3 (by decide)).mul_left (hU_cop_g 1 3 (by decide))).mul_left (hU_cop_g 2 3 (by decide))).mul_right
                  (((hBU' (ν := 3) (μ := 0) (by decide) (Finset.mem_filter.mp hb3).2).mul_left
                      (hBU' (ν := 3) (μ := 1) (by decide) (Finset.mem_filter.mp hb3).2)).mul_left
                    (hBU' (ν := 3) (μ := 2) (by decide) (Finset.mem_filter.mp hb3).2)))))
          have hdivU : ∀ (ν : Fin 4) (Bv : F[X]), (Uf ν * gf ν * Bv) / Uf ν = gf ν * Bv := fun ν Bv =>
            mul_left_cancel₀ (hUp ν).1.ne_zero (by rw [EuclideanDomain.mul_div_cancel' (hUp ν).1.ne_zero (by rw [mul_assoc]; exact dvd_mul_right _ _)]; ring)
          have hQ_ndvd_D' : ¬ Q.val ∣ D' := fun hQD' => by
            have hQB := ((hb0c.2.2.mul_left hb1c.2.2).mul_left hb2c.2.2).mul_left hb3c.2.2
            exact hQndvd (hQB.symm.dvd_of_dvd_mul_right (by convert hQD' using 1; dsimp only [D']; ring))
          have hkey : mkKey ((mkA 0 B.1.val B.1.2.1 B.1.2.2, mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2,
              mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2),
              (mkR 0 r.1, mkR 1 r.2.1, mkR 2 r.2.2.1, mkR 3 r.2.2.2), F₀ * U_all) =
              (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val), (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) := by
            unfold mkKey; dsimp only
            rw [hU0e, hU1e, hU2e, hU3e, hF0_eq]
            have hCQ_eq : (Uf 0 * gf 0 * B.1.val * (Uf 1 * gf 1 * B.2.1.val) * (Uf 2 * gf 2 * B.2.2.1.val) *
                (Uf 3 * gf 3 * B.2.2.2.val)) / lcm4 (Uf 0 * gf 0 * B.1.val) (Uf 1 * gf 1 * B.2.1.val)
                  (Uf 2 * gf 2 * B.2.2.1.val) (Uf 3 * gf 3 * B.2.2.2.val) = C := by
              rw [hD_big, show Uf 0 * gf 0 * B.1.val * (Uf 1 * gf 1 * B.2.1.val) * (Uf 2 * gf 2 * B.2.2.1.val) * (Uf 3 * gf 3 * B.2.2.2.val) =
                Uf 0 * A'0 * (Uf 1 * A'1) * (Uf 2 * A'2) * (Uf 3 * A'3) by dsimp only [A'0, A'1, A'2, A'3]; ring]
              exact hC_big
            rw [hCQ_eq, hradC]
            have hg_eq : ∀ (ν : Fin 4) (Bv : F[X]), Bv.Monic → IsCoprime Bv C → IsCoprime Bv Q.val →
                canonSmoothPart (C * Q.val) (gf ν * Bv) = gf ν := fun ν Bv hBm hBC hBQ =>
              ((canonSmoothPart_spec (hCm.mul Q.2.1).ne_zero ((hgp ν).1.mul hBm)).2.2.2.2.2
                (gf ν) Bv (hgp ν).1 hBm rfl (hfs_CQ ▸ (hgp ν).2.2) (hBC.mul_right hBQ)).1.symm
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
            dsimp only [mkA]
            rw [hdivU 0, hdivU 1, hdivU 2, hdivU 3,
              hg_eq 0 B.1.val B.1.2.1 hb0c.2.1 hb0c.2.2,
              hg_eq 1 B.2.1.val B.2.1.2.1 hb1c.2.1 hb1c.2.2,
              hg_eq 2 B.2.2.1.val B.2.2.1.2.1 hb2c.2.1 hb2c.2.2,
              hg_eq 3 B.2.2.2.val B.2.2.2.2.1 hb3c.2.1 hb3c.2.2]
            rfl
          refine Finset.mem_filter.mpr ⟨?_, hkey⟩
          dsimp only [LHS_set]
          refine Finset.mem_biUnion.mpr ⟨(mkA 0 B.1.val B.1.2.1 B.1.2.2, mkA 1 B.2.1.val B.2.1.2.1 B.2.1.2.2,
              mkA 2 B.2.2.1.val B.2.2.1.2.1 B.2.2.1.2.2, mkA 3 B.2.2.2.val B.2.2.2.2.1 B.2.2.2.2.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hD_big, hDd]⟩,
            Finset.mem_biUnion.mpr ⟨(mkR 0 r.1, mkR 1 r.2.1, mkR 2 r.2.2.1, mkR 3 r.2.2.2),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨mul_ne_zero (hUp 0).1.ne_zero hr0, mul_ne_zero (hUp 1).1.ne_zero hr1,
                 mul_ne_zero (hUp 2).1.ne_zero hr2, mul_ne_zero (hUp 3).1.ne_zero hr3⟩⟩, ?_⟩⟩
          have hcond_L : reducedNum (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3)
              (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) ≠ 0 ∧
              reducedNum (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3)
                (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum (Uf 0 * A'0) (Uf 1 * A'1) (Uf 2 * A'2) (Uf 3 * A'3)
                (Uf 0 * r.1.val) (Uf 1 * r.2.1.val) (Uf 2 * r.2.2.1.val) (Uf 3 * r.2.2.2.val) ∉ V F ((4 * a - g) + H - a - (j + 1)) := by
            rw [hXeq]; exact ⟨hXne, hX_in, hX_out⟩
          rw [ite_eq_left (by simpa only [mkA, mkR, mul_assoc] using hcond_L)]
          have hDm' := hUall_m.mul ((((hGm.mul B.1.2.1).mul B.2.1.2.1).mul B.2.2.1.2.1).mul B.2.2.2.2.1)
          have hgne : EuclideanDomain.gcd (U_all * D') (U_all * X') ≠ 0 :=
            fun hz => hDm'.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
          refine Finset.mem_image.mpr ⟨F₀ * U_all, Finset.mem_filter.mpr ⟨?_, hE_d, ?_⟩, rfl⟩
          · rw [show lcm4 _ _ _ _ = U_all * D' from hD_big, show reducedNum _ _ _ _ _ _ _ _ = U_all * X' by simpa only [mkA, mkR, mul_assoc] using hXeq]
            exact (mem_sqfreeMonicDiv_iff hgne).mpr ⟨hE_m, hE_sq, EuclideanDomain.dvd_gcd hE_D hE_X⟩
          · unfold canonD'; dsimp only [mkA]
            rw [hU0e, hU1e, hU2e, hU3e, hdivU 0, hdivU 1, hdivU 2, hdivU 3, hD'eq]
            exact hQ_ndvd_D'
        · -- `injOn`
          intro ⟨B₁, r₁⟩ _ ⟨B₂, r₂⟩ _ hEq
          have hmul_inj : ∀ {c x y : F[X]}, c ≠ 0 → c * x = c * y → x = y := fun hc h => mul_left_cancel₀ hc h
          have hB1 := hmul_inj ((hUp 0).1.mul (hgp 0).1).ne_zero (congrArg (fun z => z.1.1.val) hEq)
          have hB2 := hmul_inj ((hUp 1).1.mul (hgp 1).1).ne_zero (congrArg (fun z => z.1.2.1.val) hEq)
          have hB3 := hmul_inj ((hUp 2).1.mul (hgp 2).1).ne_zero (congrArg (fun z => z.1.2.2.1.val) hEq)
          have hB4 := hmul_inj ((hUp 3).1.mul (hgp 3).1).ne_zero (congrArg (fun z => z.1.2.2.2.val) hEq)
          have hr1 := hmul_inj (hUp 0).1.ne_zero (congrArg (fun z => z.2.1.1.val) hEq)
          have hr2 := hmul_inj (hUp 1).1.ne_zero (congrArg (fun z => z.2.1.2.1.val) hEq)
          have hr3 := hmul_inj (hUp 2).1.ne_zero (congrArg (fun z => z.2.1.2.2.1.val) hEq)
          have hr4 := hmul_inj (hUp 3).1.ne_zero (congrArg (fun z => z.2.1.2.2.2.val) hEq)
          exact Prod.ext (Prod.ext (Subtype.ext hB1) (Prod.ext (Subtype.ext hB2) (Prod.ext (Subtype.ext hB3) (Subtype.ext hB4))))
            (Prod.ext (Subtype.ext hr1) (Prod.ext (Subtype.ext hr2) (Prod.ext (Subtype.ext hr3) (Subtype.ext hr4))))
        · -- `surjOn`
          intro ⟨A, r, E⟩ ht
          obtain ⟨htL, hkey⟩ := Finset.mem_filter.mp ht
          simp only [LHS_set, Finset.mem_biUnion] at htL
          obtain ⟨A0, hA0, r0, hr0, hif⟩ := htL
          split_ifs at hif with hc
          · simp only [Finset.mem_image] at hif
            obtain ⟨E0, hE0, hEq0⟩ := hif
            rcases Prod.mk.inj hEq0.symm with ⟨rfl, hEq1⟩
            rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
            have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
            have hgne : EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ≠ 0 :=
              fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
            have hE1 := (mem_sqfreeMonicDiv_iff hgne).mp (Finset.mem_filter.mp hE0).1
            have hED := hE1.2.2.trans (EuclideanDomain.gcd_dvd_left _ _)
            have hEX := hE1.2.2.trans (EuclideanDomain.gcd_dvd_right _ _)
            have hsp := canon_split_spec A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1 hE1.1 hE1.2.1 hED hEX
            obtain ⟨_, _, _, _, _, hA'0m, hA'1m, hA'2m, hA'3m, _, _, _, _, _, _, hE_eq_s,
              hA0_s, hA1_s, hA2_s, hA3_s, hr0_s, hr1_s, hr2_s, hr3_s,
              hD_eq_s, hC_eq_s, hF0X'_s, hXdiv_s, _,
              h12s, h13s, h14s, h21s, h23s, h24s, h31s, h32s, h34s, h41s, h42s, h43s⟩ := hsp
            unfold mkKey at hkey; dsimp only at hkey
            have hF0e : canonF0 (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E = F₀ := congrArg (fun z => z.2.1) hkey
            have hU0e : canonU (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E 0 = Uf 0 := congrArg (fun z => z.2.2.1.1) hkey
            have hU1e : canonU (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E 1 = Uf 1 := congrArg (fun z => z.2.2.1.2.1) hkey
            have hU2e : canonU (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E 2 = Uf 2 := congrArg (fun z => z.2.2.1.2.2.1) hkey
            have hU3e : canonU (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E 3 = Uf 3 := congrArg (fun z => z.2.2.1.2.2.2) hkey
            rw [hF0e, hU0e, hU1e, hU2e, hU3e] at hE_eq_s hF0X'_s hXdiv_s
            rw [hU0e, hU1e, hU2e, hU3e] at hC_eq_s
            rw [hU0e] at hA'0m hA0_s hr0_s h12s h13s h14s
            rw [hU1e] at hA'1m hA1_s hr1_s h21s h23s h24s
            rw [hU2e] at hA'2m hA2_s hr2_s h31s h32s h34s
            rw [hU3e] at hA'3m hA3_s hr3_s h41s h42s h43s
            set Cbig := (A.1.val * A.2.1.val * A.2.2.1.val * A.2.2.2.val) / lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            have hCbig_m : Cbig.Monic := hDm.of_mul_monic_left
              ((EuclideanDomain.mul_div_cancel' hDm.ne_zero (lcm4_dvd_prod4 A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero)).symm ▸
                (((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).mul A.2.2.2.2.1))
            have hge0 : canonSmoothPart (Cbig * Q.val) (A.1.val / Uf 0) = gf 0 := hU0e ▸ congrArg (fun z => z.2.2.2.1) hkey
            have hge1 : canonSmoothPart (Cbig * Q.val) (A.2.1.val / Uf 1) = gf 1 := hU1e ▸ congrArg (fun z => z.2.2.2.2.1) hkey
            have hge2 : canonSmoothPart (Cbig * Q.val) (A.2.2.1.val / Uf 2) = gf 2 := hU2e ▸ congrArg (fun z => z.2.2.2.2.2.1) hkey
            have hge3 : canonSmoothPart (Cbig * Q.val) (A.2.2.2.val / Uf 3) = gf 3 := hU3e ▸ congrArg (fun z => z.2.2.2.2.2.2) hkey
            have hsp0 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'0m
            have hsp1 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'1m
            have hsp2 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'2m
            have hsp3 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'3m
            set B0 := (A.1.val / Uf 0) / gf 0; set B1 := (A.2.1.val / Uf 1) / gf 1
            set B2 := (A.2.2.1.val / Uf 2) / gf 2; set B3 := (A.2.2.2.val / Uf 3) / gf 3
            have hB0p : B0 ∈ M F (a - (u 0).val - (s 0).val) := ⟨by dsimp only [B0]; rw [← hge0]; exact hsp0.2.1, by
              have h1 := congrArg natDegree hA0_s
              have h2 := congrArg natDegree (by simpa only [B0, hge0] using hsp0.2.2.1 : A.1.val / Uf 0 = gf 0 * B0)
              rw [(hUp 0).1.natDegree_mul hA'0m, hUpd 0, A.1.2.2] at h1
              rw [(hgp 0).1.natDegree_mul (by dsimp only [B0]; rw [← hge0]; exact hsp0.2.1), hgpd 0] at h2
              have := hu_lt 0; have := hs_le 0; have := hHa; omega⟩
            have hB1p : B1 ∈ M F (a - (u 1).val - (s 1).val) := ⟨by dsimp only [B1]; rw [← hge1]; exact hsp1.2.1, by
              have h1 := congrArg natDegree hA1_s
              have h2 := congrArg natDegree (by simpa only [B1, hge1] using hsp1.2.2.1 : A.2.1.val / Uf 1 = gf 1 * B1)
              rw [(hUp 1).1.natDegree_mul hA'1m, hUpd 1, A.2.1.2.2] at h1
              rw [(hgp 1).1.natDegree_mul (by dsimp only [B1]; rw [← hge1]; exact hsp1.2.1), hgpd 1] at h2
              have := hu_lt 1; have := hs_le 1; have := hHa; omega⟩
            have hB2p : B2 ∈ M F (a - (u 2).val - (s 2).val) := ⟨by dsimp only [B2]; rw [← hge2]; exact hsp2.2.1, by
              have h1 := congrArg natDegree hA2_s
              have h2 := congrArg natDegree (by simpa only [B2, hge2] using hsp2.2.2.1 : A.2.2.1.val / Uf 2 = gf 2 * B2)
              rw [(hUp 2).1.natDegree_mul hA'2m, hUpd 2, A.2.2.1.2.2] at h1
              rw [(hgp 2).1.natDegree_mul (by dsimp only [B2]; rw [← hge2]; exact hsp2.2.1), hgpd 2] at h2
              have := hu_lt 2; have := hs_le 2; have := hHa; omega⟩
            have hB3p : B3 ∈ M F (a - (u 3).val - (s 3).val) := ⟨by dsimp only [B3]; rw [← hge3]; exact hsp3.2.1, by
              have h1 := congrArg natDegree hA3_s
              have h2 := congrArg natDegree (by simpa only [B3, hge3] using hsp3.2.2.1 : A.2.2.2.val / Uf 3 = gf 3 * B3)
              rw [(hUp 3).1.natDegree_mul hA'3m, hUpd 3, A.2.2.2.2.2] at h1
              rw [(hgp 3).1.natDegree_mul (by dsimp only [B3]; rw [← hge3]; exact hsp3.2.1), hgpd 3] at h2
              have := hu_lt 3; have := hs_le 3; have := hHa; omega⟩
            have hr'm : ∀ {Uν rν : F[X]} {uν : ℕ}, Uν.Monic → Uν.natDegree = uν →
                rν ≠ 0 → rν ∈ V F H → rν = Uν * (rν / Uν) → rν / Uν ∈ V F (H - uν) ∧ rν / Uν ≠ 0 :=
              fun {Uν rν uν} hUm hUd hrne hrV hreq => by
                have hqne : rν / Uν ≠ 0 := fun hz => by rw [hz, mul_zero] at hreq; exact hrne hreq
                have hlt := Polynomial.mem_degreeLT.mp hrV
                rw [hreq, degree_eq_natDegree (mul_ne_zero hUm.ne_zero hqne), natDegree_mul hUm.ne_zero hqne, hUd, Nat.cast_lt] at hlt
                exact ⟨Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hqne, Nat.cast_lt]; omega), hqne⟩
            have hrnz := (Finset.mem_filter.mp hr0).2
            have hr0p := hr'm (hUp 0).1 (hUp 0).2.1 hrnz.1 r.1.2 hr0_s
            have hr1p := hr'm (hUp 1).1 (hUp 1).2.1 hrnz.2.1 r.2.1.2 hr1_s
            have hr2p := hr'm (hUp 2).1 (hUp 2).2.1 hrnz.2.2.1 r.2.2.1.2 hr2_s
            have hr3p := hr'm (hUp 3).1 (hUp 3).2.1 hrnz.2.2.2 r.2.2.2.2 hr3_s
            -- Show `B ∈ GoodB4` using `Cbig = (A'0*A'1*A'2*A'3)/D'` and `lcm4_pair_dvd_C`!
            have hCbig_eq : (A.1.val / Uf 0 * (A.2.1.val / Uf 1) * (A.2.2.1.val / Uf 2) * (A.2.2.2.val / Uf 3)) /
                lcm4 (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3) = Cbig := by
              simpa only [canonD', hU0e, hU1e, hU2e, hU3e] using hC_eq_s
            have hBm_all : B0.Monic ∧ B1.Monic ∧ B2.Monic ∧ B3.Monic := ⟨hB0p.1, hB1p.1, hB2p.1, hB3p.1⟩
            have hB_cop_CQ : IsCoprime B0 (Cbig * Q.val) ∧ IsCoprime B1 (Cbig * Q.val) ∧
                IsCoprime B2 (Cbig * Q.val) ∧ IsCoprime B3 (Cbig * Q.val) :=
              ⟨by dsimp only [B0]; rw [← hge0]; exact hsp0.2.2.2.2.1,
               by dsimp only [B1]; rw [← hge1]; exact hsp1.2.2.2.2.1,
               by dsimp only [B2]; rw [← hge2]; exact hsp2.2.2.2.2.1,
               by dsimp only [B3]; rw [← hge3]; exact hsp3.2.2.2.2.1⟩
            have hD'm := lcm4_monic hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero
            have hDC' := EuclideanDomain.mul_div_cancel' hD'm.ne_zero
              (lcm4_dvd_prod4 hA'0m.ne_zero hA'1m.ne_zero hA'2m.ne_zero hA'3m.ne_zero)
            rw [hCbig_eq] at hDC'
            have hpair : ∀ {a b c d x y : F[X]}, a.Monic → b.Monic → c.Monic → d.Monic →
                lcm4 a b c d = lcm4 (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3) →
                lcm4 (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3) * Cbig = a * b * c * d →
                x.Monic → x ∣ a → y ∣ b → IsCoprime x (Cbig * Q.val) → IsCoprime x y :=
              fun ha hb hc hd hL hDC hxm hxa hyb hxCQ => by
                by_contra hnot
                obtain ⟨p, hpi, hpx, hpy⟩ := exists_irred_dvd_of_not_coprime hnot hxm.ne_zero
                have hpC := lcm4_pair_dvd_C hD'm hCbig_m hpi ha hb hc hd hL hDC (hpx.trans hxa) (hpy.trans hyb)
                obtain ⟨s1, t1, hst⟩ := hxCQ.of_mul_right_left
                exact hpi.not_isUnit (isUnit_of_dvd_one (by
                  rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpx s1) (dvd_mul_of_dvd_right hpC t1)))
            have hA'm0 := hA'0m; have hA'm1 := hA'1m; have hA'm2 := hA'2m; have hA'm3 := hA'3m
            have hdB0 : B0 ∣ A.1.val / Uf 0 := ⟨gf 0, by rw [mul_comm]; dsimp only [B0]; rw [← hge0]; exact hsp0.2.2.1⟩
            have hdB1 : B1 ∣ A.2.1.val / Uf 1 := ⟨gf 1, by rw [mul_comm]; dsimp only [B1]; rw [← hge1]; exact hsp1.2.2.1⟩
            have hdB2 : B2 ∣ A.2.2.1.val / Uf 2 := ⟨gf 2, by rw [mul_comm]; dsimp only [B2]; rw [← hge2]; exact hsp2.2.2.1⟩
            have hdB3 : B3 ∣ A.2.2.2.val / Uf 3 := ⟨gf 3, by rw [mul_comm]; dsimp only [B3]; rw [← hge3]; exact hsp3.2.2.1⟩
            have hB12 := hpair hA'm0 hA'm1 hA'm2 hA'm3 rfl hDC' hB0p.1 hdB0 hdB1 hB_cop_CQ.1
            have hB13 := hpair hA'm0 hA'm2 hA'm1 hA'm3 (lcm4_swap23 hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero)
              (by rw [hDC']; ring) hB0p.1 hdB0 hdB2 hB_cop_CQ.1
            have hB14 := hpair hA'm0 hA'm3 hA'm2 hA'm1 (lcm4_swap24 hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero)
              (by rw [hDC']; ring) hB0p.1 hdB0 hdB3 hB_cop_CQ.1
            have hB23 := hpair hA'm1 hA'm2 hA'm0 hA'm3 (lcm4_rot12 hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero)
              (by rw [hDC']; ring) hB1p.1 hdB1 hdB2 hB_cop_CQ.2.1
            have hB24 := hpair hA'm1 hA'm3 hA'm0 hA'm2 (by
              obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero
              obtain ⟨e1, e2, e3, e4⟩ := dvd_lcm4_all hA'm1.ne_zero hA'm3.ne_zero hA'm0.ne_zero hA'm2.ne_zero
              exact lcm4_eq_of_dvd hA'm1.ne_zero hA'm3.ne_zero hA'm0.ne_zero hA'm2.ne_zero
                hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero d2 d4 d1 d3 e3 e1 e4 e2)
              (by rw [hDC']; ring) hB1p.1 hdB1 hdB3 hB_cop_CQ.2.1
            have hB34 := hpair hA'm2 hA'm3 hA'm0 hA'm1 (lcm4_rot34 hA'm0.ne_zero hA'm1.ne_zero hA'm2.ne_zero hA'm3.ne_zero)
              (by rw [hDC']; ring) hB2p.1 hdB2 hdB3 hB_cop_CQ.2.2.1
            have hB_filt : ∀ {ν : Fin 4} {Bv : F[X]} {Av : F[X]}, Bv.Monic → Bv ∣ Av →
                IsCoprime Bv (Cbig * Q.val) →
                (∀ μ : Fin 4, μ ≠ ν → IsCoprime (Uf μ) Av) →
                IsCoprime Bv (U_other Uf ν * G_lcm * Q.val) := fun {ν Bv Av} hBm hdBA hBCQ hUAv => by
              have hBU : IsCoprime Bv (U_other Uf ν) := by
                dsimp only [U_other]
                exact IsCoprime.prod_right fun μ hμ =>
                  isCoprime_of_dvd_coprime (hUAv μ (Finset.mem_filter.mp hμ).2).symm hdBA
              have hBG : IsCoprime Bv G_lcm := by
                refine isCoprime_of_disjoint_factorSet hBm.ne_zero hGm.ne_zero ?_
                have hdG : AsymmetricRough.factorSet G_lcm ⊆ AsymmetricRough.factorSet (Cbig * Q.val) := by
                  intro p hp
                  obtain ⟨hpi, hpm, hpd⟩ := (AsymmetricRough.mem_factorSet hGm.ne_zero).mp hp
                  have hp4 : p ∣ gf 0 * gf 1 * gf 2 * gf 3 := hpd.trans (lcm4_dvd_prod4 (hgp 0).1.ne_zero (hgp 1).1.ne_zero (hgp 2).1.ne_zero (hgp 3).1.ne_zero)
                  have hsub : polyRad Cbig = R.val := congrArg Prod.fst hkey
                  have hfs_eq : AsymmetricRough.factorSet (Cbig * Q.val) = AsymmetricRough.factorSet (R.val * Q.val) := by
                    rw [factorSet_mul_eq hCbig_m.ne_zero Q.2.1.ne_zero, factorSet_mul_eq hRm.ne_zero Q.2.1.ne_zero,
                      ← hsub, factorSet_polyRad hCbig_m.ne_zero]
                  rw [hfs_eq]
                  rcases hpi.prime.dvd_mul.mp hp4 with h123 | h4d
                  · rcases hpi.prime.dvd_mul.mp h123 with h12d | h3d
                    · rcases hpi.prime.dvd_mul.mp h12d with h1d | h2d
                      · exact (hgp 0).2.2 ((AsymmetricRough.mem_factorSet (hgp 0).1.ne_zero).mpr ⟨hpi, hpm, h1d⟩)
                      · exact (hgp 1).2.2 ((AsymmetricRough.mem_factorSet (hgp 1).1.ne_zero).mpr ⟨hpi, hpm, h2d⟩)
                    · exact (hgp 2).2.2 ((AsymmetricRough.mem_factorSet (hgp 2).1.ne_zero).mpr ⟨hpi, hpm, h3d⟩)
                  · exact (hgp 3).2.2 ((AsymmetricRough.mem_factorSet (hgp 3).1.ne_zero).mpr ⟨hpi, hpm, h4d⟩)
                exact Finset.disjoint_of_subset_right hdG (disjoint_factorSet_of_isCoprime hBm.ne_zero (hCbig_m.mul Q.2.1).ne_zero hBCQ)
              exact (hBU.mul_right hBG).mul_right hBCQ.of_mul_right_right
            have hdB0A : B0 ∣ A.1.val := hdB0.trans ⟨Uf 0, hA0_s.trans (mul_comm _ _)⟩
            have hdB1A : B1 ∣ A.2.1.val := hdB1.trans ⟨Uf 1, hA1_s.trans (mul_comm _ _)⟩
            have hdB2A : B2 ∣ A.2.2.1.val := hdB2.trans ⟨Uf 2, hA2_s.trans (mul_comm _ _)⟩
            have hdB3A : B3 ∣ A.2.2.2.val := hdB3.trans ⟨Uf 3, hA3_s.trans (mul_comm _ _)⟩
            have hB0f := hB_filt (ν := 0) hB0p.1 hdB0A hB_cop_CQ.1
              (fun μ hμ => by fin_cases μ; exact absurd rfl hμ; exact h21s; exact h31s; exact h41s)
            have hB1f := hB_filt (ν := 1) hB1p.1 hdB1A hB_cop_CQ.2.1
              (fun μ hμ => by fin_cases μ; exact h12s; exact absurd rfl hμ; exact h32s; exact h42s)
            have hB2f := hB_filt (ν := 2) hB2p.1 hdB2A hB_cop_CQ.2.2.1
              (fun μ hμ => by fin_cases μ; exact h13s; exact h23s; exact absurd rfl hμ; exact h43s)
            have hB3f := hB_filt (ν := 3) hB3p.1 hdB3A hB_cop_CQ.2.2.2
              (fun μ hμ => by fin_cases μ; exact h14s; exact h24s; exact h34s; exact absurd rfl hμ)
            let Btup := ((⟨B0, hB0p⟩ : M F (a - (u 0).val - (s 0).val)),
              (⟨B1, hB1p⟩ : M F (a - (u 1).val - (s 1).val)),
              (⟨B2, hB2p⟩ : M F (a - (u 2).val - (s 2).val)),
              (⟨B3, hB3p⟩ : M F (a - (u 3).val - (s 3).val)))
            let rtup := ((⟨r.1.val / Uf 0, hr0p.1⟩ : V F (H - (u 0).val)),
              (⟨r.2.1.val / Uf 1, hr1p.1⟩ : V F (H - (u 1).val)),
              (⟨r.2.2.1.val / Uf 2, hr2p.1⟩ : V F (H - (u 2).val)),
              (⟨r.2.2.2.val / Uf 3, hr3p.1⟩ : V F (H - (u 3).val)))
            have hBtup_mem : Btup ∈ GoodB4 :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0f⟩,
                Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB1f⟩,
                  Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB2f⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB3f⟩⟩⟩⟩,
                hB12, hB13, hB14, hB23, hB24, hB34⟩
            have hrtup_mem : rtup ∈ GoodR4 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0p.2, hr1p.2, hr2p.2, hr3p.2⟩
            have hX'in_out :
                reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
                  (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) ∈ V F (dD' + H - a - j) ∧
                reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
                  (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) ∉ V F (dD' + H - a - (j + 1)) := by
              have hA0eq : gf 0 * B0 = A.1.val / Uf 0 := (hge0 ▸ hsp0.2.2.1).symm
              have hA1eq : gf 1 * B1 = A.2.1.val / Uf 1 := (hge1 ▸ hsp1.2.2.1).symm
              have hA2eq : gf 2 * B2 = A.2.2.1.val / Uf 2 := (hge2 ▸ hsp2.2.2.1).symm
              have hA3eq : gf 3 * B3 = A.2.2.2.val / Uf 3 := (hge3 ▸ hsp3.2.2.1).symm
              have hXdiv_eq : reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val =
                  U_all * reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
                    (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) := by
                rw [hA0eq, hA1eq, hA2eq, hA3eq, ← EuclideanDomain.mul_div_cancel' hE1.1.ne_zero hEX, hXdiv_s, hE_eq_s]
                calc F₀ * Uf 0 * Uf 1 * Uf 2 * Uf 3 *
                      (reducedNum (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3)
                        (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) / F₀)
                    = U_all * (F₀ * (reducedNum (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3)
                        (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) / F₀)) := by
                          dsimp only [U_all]; ring
                  _ = U_all * reducedNum (A.1.val / Uf 0) (A.2.1.val / Uf 1) (A.2.2.1.val / Uf 2) (A.2.2.2.val / Uf 3)
                        (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) := by
                          rw [EuclideanDomain.mul_div_cancel' hF₀m.ne_zero hF0X'_s]
              have hX'ne : reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
                  (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) ≠ 0 :=
                fun hz => hc.1 (by rw [hXdiv_eq, hz, mul_zero])
              have hUd : U_all.natDegree = uStar := by
                rw [(((hUp 0).1.mul (hUp 1).1).mul (hUp 2).1).natDegree_mul (hUp 3).1,
                  ((hUp 0).1.mul (hUp 1).1).natDegree_mul (hUp 2).1,
                  (hUp 0).1.natDegree_mul (hUp 1).1, (hUp 0).2.1, (hUp 1).2.1, (hUp 2).2.1, (hUp 3).2.1]
              constructor
              · have hlt := Polynomial.mem_degreeLT.mp hc.2.1
                rw [hXdiv_eq, degree_eq_natDegree (mul_ne_zero hUall_m.ne_zero hX'ne),
                  natDegree_mul hUall_m.ne_zero hX'ne, hUd, Nat.cast_lt] at hlt
                exact Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree hX'ne, Nat.cast_lt]; dsimp only [dD']; omega)
              · intro hin
                have hlt := Polynomial.mem_degreeLT.mp hin
                rw [degree_eq_natDegree hX'ne, Nat.cast_lt] at hlt
                exact hc.2.2 (Polynomial.mem_degreeLT.mpr (by
                  rw [hXdiv_eq, degree_eq_natDegree (mul_ne_zero hUall_m.ne_zero hX'ne),
                    natDegree_mul hUall_m.ne_zero hX'ne, hUd, Nat.cast_lt]; dsimp only [dD'] at hlt; omega))
            have hF0X' : F₀ ∣ reducedNum (gf 0 * B0) (gf 1 * B1) (gf 2 * B2) (gf 3 * B3)
                (r.1.val / Uf 0) (r.2.1.val / Uf 1) (r.2.2.1.val / Uf 2) (r.2.2.2.val / Uf 3) := by
              rw [show gf 0 * B0 = A.1.val / Uf 0 from (hge0 ▸ hsp0.2.2.1).symm,
                show gf 1 * B1 = A.2.1.val / Uf 1 from (hge1 ▸ hsp1.2.2.1).symm,
                show gf 2 * B2 = A.2.2.1.val / Uf 2 from (hge2 ▸ hsp2.2.2.1).symm,
                show gf 3 * B3 = A.2.2.2.val / Uf 3 from (hge3 ▸ hsp3.2.2.1).symm]
              exact hF0X'_s
            refine ⟨(Btup, rtup), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBtup_mem, hrtup_mem⟩, hX'in_out.1, hX'in_out.2, hF0X'⟩, ?_⟩
            have hAe : (mkA 0 B0 hB0p.1 hB0p.2, mkA 1 B1 hB1p.1 hB1p.2, mkA 2 B2 hB2p.1 hB2p.2, mkA 3 B3 hB3p.1 hB3p.2) = A :=
              Prod.ext (Subtype.ext (by dsimp only [mkA]; rw [mul_assoc, (by simpa only [B0, hge0] using hsp0.2.2.1 : A.1.val / Uf 0 = gf 0 * B0).symm]; exact hA0_s.symm))
                (Prod.ext (Subtype.ext (by dsimp only [mkA]; rw [mul_assoc, (by simpa only [B1, hge1] using hsp1.2.2.1 : A.2.1.val / Uf 1 = gf 1 * B1).symm]; exact hA1_s.symm))
                  (Prod.ext (Subtype.ext (by dsimp only [mkA]; rw [mul_assoc, (by simpa only [B2, hge2] using hsp2.2.2.1 : A.2.2.1.val / Uf 2 = gf 2 * B2).symm]; exact hA2_s.symm))
                    (Subtype.ext (by dsimp only [mkA]; rw [mul_assoc, (by simpa only [B3, hge3] using hsp3.2.2.1 : A.2.2.2.val / Uf 3 = gf 3 * B3).symm]; exact hA3_s.symm))))
            have hre : (mkR 0 rtup.1, mkR 1 rtup.2.1, mkR 2 rtup.2.2.1, mkR 3 rtup.2.2.2) = r :=
              Prod.ext (Subtype.ext hr0_s.symm)
                (Prod.ext (Subtype.ext hr1_s.symm)
                  (Prod.ext (Subtype.ext hr2_s.symm) (Subtype.ext hr3_s.symm)))
            have hEe : F₀ * U_all = E := by
              rw [hE_eq_s]; dsimp only [U_all]; ring
            exact Prod.ext hAe (Prod.ext hre hEe)
          · simp at hif
      -- Combine `hpart` across all `(v₀, f₀, u, s, R, F₀, U, gp)`!
      rw [hLHS_flat]
      have hterm_eq : ∀ t ∈ LHS_set, termL t =
          ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
            if v₀.val ≤ g ∧ f₀.val ≤ v₀.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
                (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val) then
              ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
                  ∑ U ∈ (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)),
                    ∑ gp ∈ (Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                        (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                          ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                      if mkKey t = (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                          (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL t else 0
            else 0 := by
        intro ⟨A, r, E⟩ ht
        have ht0 := ht
        simp only [LHS_set, Finset.mem_biUnion] at ht
        obtain ⟨A0, hA0, r0, hr0, hif⟩ := ht
        split_ifs at hif with hc
        · simp only [Finset.mem_image] at hif
          obtain ⟨E0, hE0, hEq0⟩ := hif
          rcases Prod.mk.inj hEq0.symm with ⟨rfl, hEq1⟩
          rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
          have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
          have hgne : EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ≠ 0 :=
            fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
          have hE1 := (mem_sqfreeMonicDiv_iff hgne).mp (Finset.mem_filter.mp hE0).1
          have hEd := (Finset.mem_filter.mp hE0).2.1
          have hQndvd := (Finset.mem_filter.mp hE0).2.2
          have hED := hE1.2.2.trans (EuclideanDomain.gcd_dvd_left _ _)
          have hEX := hE1.2.2.trans (EuclideanDomain.gcd_dvd_right _ _)
          have hsp := canon_split_spec A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1 hE1.1 hE1.2.1 hED hEX
          obtain ⟨hF0m_s, hU0m_s, hU1m_s, hU2m_s, hU3m_s, hA'0_s, hA'1_s, hA'2_s, hA'3_s,
            hF0R_s, hF0sq_s, hU0sq_s, hU1sq_s, hU2sq_s, hU3sq_s, hEeq_s,
            hA0eq_s, hA1eq_s, hA2eq_s, hA3eq_s, hr0eq_s, hr1eq_s, hr2eq_s, hr3eq_s,
            _, hCeq_s, _, _, hUC_s,
            h12_s, h13_s, h14_s, h21_s, h23_s, h24_s, h31_s, h32_s, h34_s, h41_s, h42_s, h43_s⟩ := hsp
          set Ap := (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val)
          set Cbig := (A.1.val * A.2.1.val * A.2.2.1.val * A.2.2.2.val) / lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
          have hCbig_m : Cbig.Monic := hDm.of_mul_monic_left
            ((EuclideanDomain.mul_div_cancel' hDm.ne_zero (lcm4_dvd_prod4 A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero)).symm ▸
              (((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).mul A.2.2.2.2.1))
          have hCbig_d : Cbig.natDegree = g := by
            have hm := EuclideanDomain.mul_div_cancel' hDm.ne_zero
              (lcm4_dvd_prod4 A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero)
            have hd := congrArg natDegree hm
            rw [hDm.natDegree_mul hCbig_m, (Finset.mem_filter.mp hA0).2,
              ((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).natDegree_mul A.2.2.2.2.1,
              (A.1.2.1.mul A.2.1.2.1).natDegree_mul A.2.2.1.2.1,
              A.1.2.1.natDegree_mul A.2.1.2.1, A.1.2.2, A.2.1.2.2, A.2.2.1.2.2, A.2.2.2.2.2] at hd
            omega
          let R0 := polyRad Cbig
          let F00 := canonF0 Ap E
          let U00 := canonU Ap E 0; let U01 := canonU Ap E 1
          let U02 := canonU Ap E 2; let U03 := canonU Ap E 3
          let g00 := canonSmoothPart (Cbig * Q.val) (A.1.val / U00)
          let g01 := canonSmoothPart (Cbig * Q.val) (A.2.1.val / U01)
          let g02 := canonSmoothPart (Cbig * Q.val) (A.2.2.1.val / U02)
          let g03 := canonSmoothPart (Cbig * Q.val) (A.2.2.2.val / U03)
          have hR0m : R0.Monic := polyRad_monic Cbig
          have hR0sq : Squarefree R0 := polyRad_squarefree hCbig_m.ne_zero
          have hR0_le : R0.natDegree ≤ g :=
            (natDegree_le_of_dvd (polyRad_dvd hCbig_m.ne_zero) hCbig_m.ne_zero).trans_eq hCbig_d
          have hF0_le : F00.natDegree ≤ R0.natDegree := natDegree_le_of_dvd hF0R_s hR0m.ne_zero
          have hrnz := (Finset.mem_filter.mp hr0).2
          have hu_lt_f : ∀ ν : Fin 4, (canonU Ap E ν).natDegree < H := fun ν => by
            have hr' : ∀ {Uν rν r'ν : F[X]}, Uν.Monic → rν ≠ 0 → rν ∈ V F H → rν = Uν * r'ν → Uν.natDegree < H :=
              fun {Uν rν r'ν} _ hrne hrV hreq => by
                have hlt := Polynomial.mem_degreeLT.mp hrV; rw [degree_eq_natDegree hrne, Nat.cast_lt] at hlt
                exact lt_of_le_of_lt (natDegree_le_of_dvd ⟨r'ν, hreq⟩ hrne) hlt
            fin_cases ν
            · exact hr' hU0m_s hrnz.1 r.1.2 hr0eq_s
            · exact hr' hU1m_s hrnz.2.1 r.2.1.2 hr1eq_s
            · exact hr' hU2m_s hrnz.2.2.1 r.2.2.1.2 hr2eq_s
            · exact hr' hU3m_s hrnz.2.2.2 r.2.2.2.2 hr3eq_s
          have hsp0 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'0_s
          have hsp1 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'1_s
          have hsp2 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'2_s
          have hsp3 := canonSmoothPart_spec (hCbig_m.mul Q.2.1).ne_zero hA'3_s
          have hA'd0 : (A.1.val / U00).natDegree = a - U00.natDegree := by
            have h := congrArg natDegree hA0eq_s
            rw [hU0m_s.natDegree_mul hA'0_s, A.1.2.2] at h; dsimp only [U00, Ap] at h ⊢; omega
          have hA'd1 : (A.2.1.val / U01).natDegree = a - U01.natDegree := by
            have h := congrArg natDegree hA1eq_s
            rw [hU1m_s.natDegree_mul hA'1_s, A.2.1.2.2] at h; dsimp only [U01, Ap] at h ⊢; omega
          have hA'd2 : (A.2.2.1.val / U02).natDegree = a - U02.natDegree := by
            have h := congrArg natDegree hA2eq_s
            rw [hU2m_s.natDegree_mul hA'2_s, A.2.2.1.2.2] at h; dsimp only [U02, Ap] at h ⊢; omega
          have hA'd3 : (A.2.2.2.val / U03).natDegree = a - U03.natDegree := by
            have h := congrArg natDegree hA3eq_s
            rw [hU3m_s.natDegree_mul hA'3_s, A.2.2.2.2.2] at h; dsimp only [U03, Ap] at h ⊢; omega
          have hs0_le : g00.natDegree ≤ a - U00.natDegree :=
            (natDegree_le_of_dvd ⟨_, hsp0.2.2.1⟩ hA'0_s.ne_zero).trans_eq hA'd0
          have hs1_le : g01.natDegree ≤ a - U01.natDegree :=
            (natDegree_le_of_dvd ⟨_, hsp1.2.2.1⟩ hA'1_s.ne_zero).trans_eq hA'd1
          have hs2_le : g02.natDegree ≤ a - U02.natDegree :=
            (natDegree_le_of_dvd ⟨_, hsp2.2.2.1⟩ hA'2_s.ne_zero).trans_eq hA'd2
          have hs3_le : g03.natDegree ≤ a - U03.natDegree :=
            (natDegree_le_of_dvd ⟨_, hsp3.2.2.1⟩ hA'3_s.ne_zero).trans_eq hA'd3
          let v₀t : Fin (a + 1) := ⟨R0.natDegree, by omega⟩
          let f₀t : Fin (a + 1) := ⟨F00.natDegree, by omega⟩
          let ut : Fin 4 → Fin (a + 1) := fun ν => ⟨(canonU Ap E ν).natDegree, by have := hu_lt_f ν; omega⟩
          let st : Fin 4 → Fin (a + 1) := ![⟨g00.natDegree, by omega⟩, ⟨g01.natDegree, by omega⟩,
            ⟨g02.natDegree, by omega⟩, ⟨g03.natDegree, by omega⟩]
          have hkey_self : mkKey (A, r, E) = (R0, F00, (U00, U01, U02, U03), (g00, g01, g02, g03)) := rfl
          have hvalid_self : validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val)
              R0 F00 ![U00, U01, U02, U03] ![g00, g01, g02, g03] := by
            have hraw := canon_validG_helper hF0m_s hF0R_s hF0sq_s
              hU0m_s hU1m_s hU2m_s hU3m_s hU0sq_s hU1sq_s hU2sq_s hU3sq_s
              hA'0_s hA'1_s hA'2_s hA'3_s hA0eq_s hA1eq_s hA2eq_s hA3eq_s
              hCeq_s rfl hUC_s
              h12_s h13_s h14_s h21_s h23_s h24_s h31_s h32_s h34_s h41_s h42_s h43_s
              hCbig_m hCbig_d rfl hR0m hR0sq Q.2.1 hQndvd
              hsp0.1 hsp1.1 hsp2.1 hsp3.1 hsp0.2.1 hsp1.2.1 hsp2.2.1 hsp3.2.1
              hsp0.2.2.1 hsp1.2.2.1 hsp2.2.2.1 hsp3.2.2.1
              hsp0.2.2.2.1 hsp1.2.2.2.1 hsp2.2.2.2.1 hsp3.2.2.2.1
              hsp0.2.2.2.2.1 hsp1.2.2.2.2.1 hsp2.2.2.2.2.1 hsp3.2.2.2.2.1
            have hu_eq : (fun ν : Fin 4 => (ut ν).val) = (fun ν : Fin 4 => (![U00, U01, U02, U03] ν).natDegree) := by
              funext ν; fin_cases ν <;> rfl
            have hs_eq : (fun ν : Fin 4 => (st ν).val) = (fun ν : Fin 4 => (![g00, g01, g02, g03] ν).natDegree) := by
              funext ν; fin_cases ν <;> rfl
            rw [hu_eq, hs_eq]
            exact hraw
          have he_sum : f₀t.val + (ut 0).val + (ut 1).val + (ut 2).val + (ut 3).val = e := by
            have hd := congrArg natDegree hEeq_s
            rw [(((hF0m_s.mul hU0m_s).mul hU1m_s).mul hU2m_s).natDegree_mul hU3m_s,
              ((hF0m_s.mul hU0m_s).mul hU1m_s).natDegree_mul hU2m_s,
              (hF0m_s.mul hU0m_s).natDegree_mul hU1m_s, hF0m_s.natDegree_mul hU0m_s, hEd] at hd
            exact hd.symm
          let Rt : M F v₀t.val := ⟨R0, hR0m, rfl⟩
          let Ut : M F (ut 0).val × M F (ut 1).val × M F (ut 2).val × M F (ut 3).val :=
            (⟨U00, hU0m_s, rfl⟩, ⟨U01, hU1m_s, rfl⟩, ⟨U02, hU2m_s, rfl⟩, ⟨U03, hU3m_s, rfl⟩)
          let gpt : M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val :=
            (⟨g00, hsp0.1, rfl⟩, ⟨g01, hsp1.1, rfl⟩, ⟨g02, hsp2.1, rfl⟩, ⟨g03, hsp3.1, rfl⟩)
          have hRt_mem : Rt ∈ (Finset.univ : Finset (M F v₀t.val)).filter (fun R => Squarefree R.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR0sq⟩
          have hF00_mem : F00 ∈ (monicDivisors Rt.val).filter (fun F₀ => F₀.natDegree = f₀t.val) :=
            Finset.mem_filter.mpr ⟨(mem_monicDivisors_iff hR0m.ne_zero).mpr ⟨hF0m_s, hF0R_s⟩, rfl⟩
          have hgpt_mem : gpt ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
              (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) Rt.val F00
                ![Ut.1.val, Ut.2.1.val, Ut.2.2.1.val, Ut.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid_self⟩
          let termInner (R : F[X]) (F₀ : F[X]) (U : F[X] × F[X] × F[X] × F[X]) (gp : F[X] × F[X] × F[X] × F[X]) : ℂ :=
            if mkKey (A, r, E) = (R, F₀, U, gp) then termL (A, r, E) else 0
          have h_gp :
              (∑ gp ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
                  (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) Rt.val F00
                    ![Ut.1.val, Ut.2.1.val, Ut.2.2.1.val, Ut.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                if mkKey (A, r, E) = (Rt.val, F00, (Ut.1.val, Ut.2.1.val, Ut.2.2.1.val, Ut.2.2.2.val),
                    (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0) =
              termL (A, r, E) := by
            rw [Finset.sum_eq_single_of_mem gpt hgpt_mem]
            · exact ite_eq_left hkey_self
            · intro gp _ hne
              refine ite_eq_right fun h => hne ?_
              have h := hkey_self.symm.trans h
              exact Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.2.1) h).symm)
                (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.2.2.1) h).symm)
                  (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.2.2.2.1) h).symm)
                    (Subtype.ext (congrArg (fun z => z.2.2.2.2.2.2) h).symm)))
          have h_U :
              (∑ U ∈ (Finset.univ : Finset (M F (ut 0).val × M F (ut 1).val × M F (ut 2).val × M F (ut 3).val)),
                ∑ gp ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
                    (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) Rt.val F00
                      ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                  if mkKey (A, r, E) = (Rt.val, F00, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                      (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0) =
              termL (A, r, E) := by
            rw [Finset.sum_eq_single_of_mem Ut (Finset.mem_univ _)]
            · exact h_gp
            · intro U _ hne
              refine Finset.sum_eq_zero fun gp _ => ite_eq_right fun h => hne ?_
              have h := hkey_self.symm.trans h
              exact Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.1.1) h).symm)
                (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.1.2.1) h).symm)
                  (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.1.2.2.1) h).symm)
                    (Subtype.ext (congrArg (fun z => z.2.2.1.2.2.2) h).symm)))
          have h_F0 :
              (∑ F₀ ∈ (monicDivisors Rt.val).filter (fun F₀ => F₀.natDegree = f₀t.val),
                ∑ U ∈ (Finset.univ : Finset (M F (ut 0).val × M F (ut 1).val × M F (ut 2).val × M F (ut 3).val)),
                  ∑ gp ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
                      (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) Rt.val F₀
                        ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                    if mkKey (A, r, E) = (Rt.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                        (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0) =
              termL (A, r, E) := by
            rw [Finset.sum_eq_single_of_mem F00 hF00_mem]
            · exact h_U
            · intro F₀ _ hne
              refine Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ => ite_eq_right fun h => hne ?_
              exact (congrArg (fun z => z.2.1) (hkey_self.symm.trans h)).symm
          have hinner_single :
              (∑ R ∈ (Finset.univ : Finset (M F v₀t.val)).filter (fun R => Squarefree R.val),
                ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀t.val),
                  ∑ U ∈ (Finset.univ : Finset (M F (ut 0).val × M F (ut 1).val × M F (ut 2).val × M F (ut 3).val)),
                    ∑ gp ∈ (Finset.univ : Finset (M F (st 0).val × M F (st 1).val × M F (st 2).val × M F (st 3).val)).filter
                        (fun gp => validG v₀t.val f₀t.val (fun ν => (ut ν).val) (fun ν => (st ν).val) R.val F₀
                          ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                      if mkKey (A, r, E) = (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                          (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0) =
              termL (A, r, E) := by
            rw [Finset.sum_eq_single_of_mem Rt hRt_mem]
            · exact h_F0
            · intro R _ hne
              refine Finset.sum_eq_zero fun F₀ _ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
                ite_eq_right fun h => hne (Subtype.ext (congrArg Prod.fst (hkey_self.symm.trans h)).symm)
          let S_s (v₀ f₀ : Fin (a + 1)) (u s : Fin 4 → Fin (a + 1)) : ℂ :=
            if v₀.val ≤ g ∧ f₀.val ≤ v₀.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
                (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val) then
              ∑ R ∈ (Finset.univ : Finset (M F v₀.val)).filter (fun R => Squarefree R.val),
                ∑ F₀ ∈ (monicDivisors R.val).filter (fun F₀ => F₀.natDegree = f₀.val),
                  ∑ U ∈ (Finset.univ : Finset (M F (u 0).val × M F (u 1).val × M F (u 2).val × M F (u 3).val)),
                    ∑ gp ∈ (Finset.univ : Finset (M F (s 0).val × M F (s 1).val × M F (s 2).val × M F (s 3).val)).filter
                        (fun gp => validG v₀.val f₀.val (fun ν => (u ν).val) (fun ν => (s ν).val) R.val F₀
                          ![U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val] ![gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val]),
                      if mkKey (A, r, E) = (R.val, F₀, (U.1.val, U.2.1.val, U.2.2.1.val, U.2.2.2.val),
                          (gp.1.val, gp.2.1.val, gp.2.2.1.val, gp.2.2.2.val)) then termL (A, r, E) else 0
            else 0
          have h_s : ∑ s : Fin 4 → Fin (a + 1), S_s v₀t f₀t ut s = termL (A, r, E) := by
            rw [Finset.sum_eq_single_of_mem st (Finset.mem_univ _)]
            · dsimp only [S_s]
              rw [ite_eq_left ⟨hR0_le, hF0_le, he_sum, hu_lt_f, fun ν => by fin_cases ν <;> assumption⟩]
              exact hinner_single
            · intro s _ hne
              dsimp only [S_s]
              by_cases hc_s : v₀t.val ≤ g ∧ f₀t.val ≤ v₀t.val ∧ f₀t.val + (ut 0).val + (ut 1).val + (ut 2).val + (ut 3).val = e ∧
                  (∀ ν, (ut ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (ut ν).val)
              · rw [ite_eq_left hc_s]
                refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun F₀ _ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
                  ite_eq_right fun h => hne ?_
                have h := hkey_self.symm.trans h
                have h0 : g00 = gp.1.val := congrArg (fun z => z.2.2.2.1) h
                have h1 : g01 = gp.2.1.val := congrArg (fun z => z.2.2.2.2.1) h
                have h2 : g02 = gp.2.2.1.val := congrArg (fun z => z.2.2.2.2.2.1) h
                have h3 : g03 = gp.2.2.2.val := congrArg (fun z => z.2.2.2.2.2.2) h
                funext ν; fin_cases ν
                · exact Fin.ext (by change (s 0).val = g00.natDegree; rw [← gp.1.2.2, ← h0])
                · exact Fin.ext (by change (s 1).val = g01.natDegree; rw [← gp.2.1.2.2, ← h1])
                · exact Fin.ext (by change (s 2).val = g02.natDegree; rw [← gp.2.2.1.2.2, ← h2])
                · exact Fin.ext (by change (s 3).val = g03.natDegree; rw [← gp.2.2.2.2.2, ← h3])
              · rw [ite_eq_right hc_s]
          have h_u : ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1), S_s v₀t f₀t u s = termL (A, r, E) := by
            rw [Finset.sum_eq_single_of_mem ut (Finset.mem_univ _)]
            · exact h_s
            · intro u _ hne
              refine Finset.sum_eq_zero fun s _ => ?_
              dsimp only [S_s]
              by_cases hc_u : v₀t.val ≤ g ∧ f₀t.val ≤ v₀t.val ∧ f₀t.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
                  (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val)
              · rw [ite_eq_left hc_u]
                refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun F₀ _ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
                  ite_eq_right fun h => hne ?_
                have h := hkey_self.symm.trans h
                have h0 : U00 = U.1.val := congrArg (fun z => z.2.2.1.1) h
                have h1 : U01 = U.2.1.val := congrArg (fun z => z.2.2.1.2.1) h
                have h2 : U02 = U.2.2.1.val := congrArg (fun z => z.2.2.1.2.2.1) h
                have h3 : U03 = U.2.2.2.val := congrArg (fun z => z.2.2.1.2.2.2) h
                funext ν; fin_cases ν
                · exact Fin.ext (by change (u 0).val = U00.natDegree; rw [← U.1.2.2, ← h0])
                · exact Fin.ext (by change (u 1).val = U01.natDegree; rw [← U.2.1.2.2, ← h1])
                · exact Fin.ext (by change (u 2).val = U02.natDegree; rw [← U.2.2.1.2.2, ← h2])
                · exact Fin.ext (by change (u 3).val = U03.natDegree; rw [← U.2.2.2.2.2, ← h3])
              · rw [ite_eq_right hc_u]
          have h_f0 : ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1), S_s v₀t f₀ u s = termL (A, r, E) := by
            rw [Finset.sum_eq_single_of_mem f₀t (Finset.mem_univ _)]
            · exact h_u
            · intro f₀ _ hne
              refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s _ => ?_
              dsimp only [S_s]
              by_cases hc_f : v₀t.val ≤ g ∧ f₀.val ≤ v₀t.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
                  (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val)
              · rw [ite_eq_left hc_f]
                exact Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun F₀ hF₀ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
                  ite_eq_right fun h => hne (Fin.ext (by rw [← (Finset.mem_filter.mp hF₀).2]; exact (congrArg (fun z => z.2.1.natDegree) (hkey_self.symm.trans h)).symm))
              · rw [ite_eq_right hc_f]
          have h_v0 : ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1), S_s v₀ f₀ u s = termL (A, r, E) := by
            rw [Finset.sum_eq_single_of_mem v₀t (Finset.mem_univ _)]
            · exact h_f0
            · intro v₀ _ hne
              refine Finset.sum_eq_zero fun f₀ _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s _ => ?_
              dsimp only [S_s]
              by_cases hc_v : v₀.val ≤ g ∧ f₀.val ≤ v₀.val ∧ f₀.val + (u 0).val + (u 1).val + (u 2).val + (u 3).val = e ∧
                  (∀ ν, (u ν).val < H) ∧ (∀ ν, (s ν).val ≤ a - (u ν).val)
              · rw [ite_eq_left hc_v]
                exact Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun F₀ _ => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun gp _ =>
                  ite_eq_right fun h => hne (Fin.ext (by rw [← R.2.2]; exact (congrArg (fun z => z.1.natDegree) (hkey_self.symm.trans h)).symm))
              · rw [ite_eq_right hc_v]
          exact h_v0.symm
        · simp at hif
      rw [Finset.sum_congr rfl hterm_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₀ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f₀ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [Slices_deg]
      split_ifs with hcond
      · obtain ⟨hv₀g, hf₀v, he_eq, hu_lt, hs_le⟩ := hcond
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun F₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun gp hgp => ?_
        rw [← Finset.sum_filter]
        exact (hpart v₀ f₀ u s R F₀ U gp hv₀g hf₀v he_eq hu_lt hs_le (Finset.mem_filter.mp hgp).2).symm
      · simp
    rw [hInner_eq]
    calc ‖∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
            Slices_deg v₀ f₀ u s‖
        ≤ ∑ v₀ : Fin (a + 1), ∑ f₀ : Fin (a + 1), ∑ u : Fin 4 → Fin (a + 1), ∑ s : Fin 4 → Fin (a + 1),
            ‖Slices_deg v₀ f₀ u s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))
      _ ≤ ∑ _v₀ : Fin (a + 1), ∑ _f₀ : Fin (a + 1), ∑ _u : Fin 4 → Fin (a + 1), ∑ _s : Fin 4 → Fin (a + 1), _ :=
          Finset.sum_le_sum fun v₀ _ => Finset.sum_le_sum fun f₀ _ =>
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun s _ => hnorm_Slices v₀ f₀ u s
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]; ring
  rw [show (∑ A ∈ A_g,
        (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        ∑ r ∈ R_all,
          if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter
                (fun E => E.natDegree = e),
              (moebius F E : ℂ) *
                (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter
                      (fun Q => ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
          else 0) = ∑ Q : M F ℓ, InnerQ Q from hswapQ,
    norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc (q ^ i)⁻¹ * ‖∑ Q : M F ℓ, InnerQ Q‖
      ≤ (q ^ i)⁻¹ * ∑ Q : M F ℓ, ‖InnerQ Q‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (q ^ i)⁻¹ * ∑ _Q : M F ℓ, _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => hInnerQ_le Q) (by positivity)
    _ = ((q ^ i)⁻¹ * q ^ i) * (q ^ ℓ * q ^ (-(ℓ : ℤ))) *
        (2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
          ((a + 1 : ℕ) : ℝ) ^ 10 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ))) := by
        rw [Finset.sum_const, Finset.card_univ, card_M, nsmul_eq_mul, Nat.cast_pow, zpow_natCast]; ring
    _ = _ := by
        rw [inv_mul_cancel₀ (pow_ne_zero i hq0.ne'), one_mul,
          ← zpow_natCast q ℓ, ← zpow_add₀ hq0.ne', add_neg_cancel, zpow_zero, one_mul]

/-! ### High branch + final assembly of `strongReflectionDiffBound_unconditional` -/

private theorem fourTupleNumerator_eq_C_mul_reducedNum {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic) :
    let D := lcm4 A₁ A₂ A₃ A₄
    let C := (A₁ * A₂ * A₃ * A₄) / D
    fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ = C * reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
  dsimp only
  set D := lcm4 A₁ A₂ A₃ A₄
  have hDm : D.Monic := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hDC : D * ((A₁ * A₂ * A₃ * A₄) / D) = A₁ * A₂ * A₃ * A₄ :=
    EuclideanDomain.mul_div_cancel' hDm.ne_zero (lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero)
  obtain ⟨d1, d2, d3, d4⟩ := dvd_lcm4_all h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hq : ∀ {A R : F[X]}, A ≠ 0 → A ∣ D → A * R = A₁ * A₂ * A₃ * A₄ →
      R = ((A₁ * A₂ * A₃ * A₄) / D) * (D / A) := fun {A R} hAne hAD hAR =>
    mul_left_cancel₀ hAne (by
      calc A * R = A₁ * A₂ * A₃ * A₄ := hAR
        _ = D * ((A₁ * A₂ * A₃ * A₄) / D) := hDC.symm
        _ = A * (D / A) * ((A₁ * A₂ * A₃ * A₄) / D) := by rw [EuclideanDomain.mul_div_cancel' hAne hAD]
        _ = A * (((A₁ * A₂ * A₃ * A₄) / D) * (D / A)) := by ring)
  have e1 := hq h1.ne_zero d1 (by ring : A₁ * (A₂ * A₃ * A₄) = _)
  have e2 := hq h2.ne_zero d2 (by ring : A₂ * (A₁ * A₃ * A₄) = _)
  have e3 := hq h3.ne_zero d3 (by ring : A₃ * (A₁ * A₂ * A₄) = _)
  have e4 := hq h4.ne_zero d4 (by ring : A₄ * (A₁ * A₂ * A₃) = _)
  unfold fourTupleNumerator reducedNum; dsimp only
  calc r₁ * A₂ * A₃ * A₄ + r₂ * A₁ * A₃ * A₄ - r₃ * A₁ * A₂ * A₄ - r₄ * A₁ * A₂ * A₃
      = ((A₁ * A₂ * A₃ * A₄) / D) * (r₁ * (D / A₁) + r₂ * (D / A₂) - r₃ * (D / A₃) - r₄ * (D / A₄)) := by
        linear_combination r₁ * e1 + r₂ * e2 - r₃ * e3 - r₄ * e4

private theorem dvd_fourTupleNumerator_iff {Q A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hcop : IsCoprime Q (A₁ * A₂ * A₃ * A₄)) {d : F[X]} (hdQ : d ∣ Q) :
    d ∣ fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ ↔ d ∣ reducedNum A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ := by
  have hDm := lcm4_monic h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero
  have hC_dvd : ((A₁ * A₂ * A₃ * A₄) / lcm4 A₁ A₂ A₃ A₄) ∣ A₁ * A₂ * A₃ * A₄ :=
    ⟨lcm4 A₁ A₂ A₃ A₄, (EuclideanDomain.mul_div_cancel' hDm.ne_zero
      (lcm4_dvd_prod4 h1.ne_zero h2.ne_zero h3.ne_zero h4.ne_zero)).symm.trans (mul_comm _ _)⟩
  have hcQC : IsCoprime Q ((A₁ * A₂ * A₃ * A₄) / lcm4 A₁ A₂ A₃ A₄) :=
    (isCoprime_of_dvd_coprime hcop.symm hC_dvd).symm
  have hcdC : IsCoprime d ((A₁ * A₂ * A₃ * A₄) / lcm4 A₁ A₂ A₃ A₄) :=
    isCoprime_of_dvd_coprime hcQC hdQ
  rw [fourTupleNumerator_eq_C_mul_reducedNum h1 h2 h3 h4]
  exact ⟨fun h => hcdC.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

private theorem mem_V_reducedNum_exact_deg {a H g j : ℕ}
    {A₁ : M F a} {A₂ : M F a} {A₃ : M F a} {A₄ : M F a}
    (hDd : (lcm4 A₁.val A₂.val A₃.val A₄.val).natDegree = 4 * a - g)
    (hHa : H ≤ a) (hg : g ≤ 4 * a) (hj_lt : j + 1 < 3 * a + H) (r₁ r₂ r₃ r₄ : F[X]) :
    let X := reducedNum A₁.val A₂.val A₃.val A₄.val r₁ r₂ r₃ r₄
    (fourTupleNumerator A₁.val A₂.val A₃.val A₄.val r₁ r₂ r₃ r₄ ∈ V F (3 * a + H - j) ∧
     fourTupleNumerator A₁.val A₂.val A₃.val A₄.val r₁ r₂ r₃ r₄ ∉ V F (3 * a + H - (j + 1))) ↔
    (a - H + j < 4 * a - g ∧
     X ≠ 0 ∧
     X ∈ V F ((4 * a - g) + H - a - j) ∧
     X ∉ V F ((4 * a - g) + H - a - (j + 1)) ∧
     X.natDegree = (4 * a - g) + H - a - j - 1) := by
  dsimp only
  set D := lcm4 A₁.val A₂.val A₃.val A₄.val
  have hDm := lcm4_monic A₁.2.1.ne_zero A₂.2.1.ne_zero A₃.2.1.ne_zero A₄.2.1.ne_zero
  set C := (A₁.val * A₂.val * A₃.val * A₄.val) / D
  have hmulDC := EuclideanDomain.mul_div_cancel' hDm.ne_zero
    (lcm4_dvd_prod4 A₁.2.1.ne_zero A₂.2.1.ne_zero A₃.2.1.ne_zero A₄.2.1.ne_zero)
  have hCm : C.Monic := hDm.of_mul_monic_left (hmulDC.symm ▸ (((A₁.2.1.mul A₂.2.1).mul A₃.2.1).mul A₄.2.1))
  have hCd : C.natDegree = g := by
    have hd := congrArg natDegree hmulDC
    rw [hDm.natDegree_mul hCm, hDd,
      ((A₁.2.1.mul A₂.2.1).mul A₃.2.1).natDegree_mul A₄.2.1,
      (A₁.2.1.mul A₂.2.1).natDegree_mul A₃.2.1,
      A₁.2.1.natDegree_mul A₂.2.1, A₁.2.2, A₂.2.2, A₃.2.2, A₄.2.2] at hd
    omega
  set X := reducedNum A₁.val A₂.val A₃.val A₄.val r₁ r₂ r₃ r₄
  rw [fourTupleNumerator_eq_C_mul_reducedNum A₁.2.1 A₂.2.1 A₃.2.1 A₄.2.1]
  by_cases hz : X = 0
  · refine ⟨fun ⟨_, hnot⟩ => absurd (by
      dsimp only [X] at hz; rw [hz, mul_zero]; exact (V F _).zero_mem) hnot, fun ⟨_, hne, _⟩ => absurd hz hne⟩
  · constructor
    · rintro ⟨hin, hout⟩
      rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hCm.ne_zero hz),
        natDegree_mul hCm.ne_zero hz, hCd, Nat.cast_lt] at hin hout
      have hpos : a - H + j < 4 * a - g := by omega
      have hXd : X.natDegree = (4 * a - g) + H - a - j - 1 := by omega
      refine ⟨hpos, hz, ?_, ?_, hXd⟩
      · rw [Polynomial.mem_degreeLT, degree_eq_natDegree hz, Nat.cast_lt]; omega
      · rw [Polynomial.mem_degreeLT, degree_eq_natDegree hz, Nat.cast_lt]; omega
    · rintro ⟨_, _, _, _, hXd⟩
      constructor
      · rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hCm.ne_zero hz),
          natDegree_mul hCm.ne_zero hz, hCd, Nat.cast_lt]; omega
      · rw [Polynomial.mem_degreeLT, degree_eq_natDegree (mul_ne_zero hCm.ne_zero hz),
          natDegree_mul hCm.ne_zero hz, hCd, Nat.cast_lt]; omega

private theorem poly_count_bound [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ, ((4 * a + 1 : ℕ) : ℝ) ≤ C * (Fintype.card F : ℝ) ^ (ε * (a : ℝ)) := by
  obtain ⟨C, hC, h⟩ := nat_add_one_le_mul_rpow (F := F) (show 0 < ε / 4 by linarith)
  refine ⟨C, hC, fun a => ?_⟩
  have ha := h (4 * a)
  rw [show ε / 4 * ((4 * a : ℕ) : ℝ) = ε * (a : ℝ) by push_cast; ring] at ha
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using ha

private theorem dCoprime_le_card_monicDivisors [Fintype F] {D X : F[X]} (hX : X ≠ 0) (k : ℤ) :
    (dCoprime D X k : ℝ) ≤ ((monicDivisors X).card : ℝ) := by
  unfold dCoprime
  split_ifs with hk
  · have hsub : ((Finset.univ : Finset (M F k.toNat)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).image Subtype.val ⊆
        monicDivisors X := fun p hp => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
      exact (mem_monicDivisors_iff hX).mpr ⟨g.2.1, (Finset.mem_filter.mp hg).2.2⟩
    have hnat : ((Finset.univ : Finset (M F k.toNat)).filter (fun g => IsCoprime g.val D ∧ g.val ∣ X)).card ≤
        (monicDivisors X).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  · simp

private theorem strong_diff_j_bound_high [Fintype F]
    {a H B τ j i g : ℕ}
    (hHa : H ≤ a) (hBτ : B + τ ≤ 2 * (a + H))
    (hi : i ≤ B) (hg : g ≤ 4 * a) (hgi : τ ≤ g + i)
    {ψ : AddChar F ℂ} (α : M F a → ℂ)
    {B_α Cdiv Csm ε₁ : ℝ}
    (hBα : 0 ≤ B_α) (hCdiv : 1 ≤ Cdiv) (hCsm : 1 ≤ Csm) (hε₁ : 0 ≤ ε₁)
    (hα : ∀ A : M F a, ‖α A‖ ≤ B_α)
    (hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (hsm : ∀ (a' : ℕ) (M : F[X]) (s : ℕ), M ≠ 0 → s ≤ a' → M.natDegree ≤ 4 * a' →
      ((smoothCount (F := F) M s : ℕ) : ℝ) ≤ Csm * (Fintype.card F : ℝ) ^ (ε₁ * (a' : ℝ))) :
    let L_j := 3 * a + H - B - j
    let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
      (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
    let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
      (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
    let q : ℝ := Fintype.card F
    ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
      ∑ A ∈ A_g,
        let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
        (smoothCount (F := F) D i : ℂ) *
        ∑ r ∈ R_all,
          let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
              X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ((dCoprime D X ((B : ℤ) - (i : ℤ)) : ℂ) -
             (dCoprime D X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
          else 0‖ ≤
      2 * B_α ^ 4 * Csm * Cdiv ^ 5 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hA_card := card_A4_with_lcm_deg_eq (F := F) (a₁ := a) (a₂ := a) (a₃ := a) (a₄ := a) (d := 4 * a - g)
    (by linarith : 0 ≤ Cdiv) hε₁ hdiv
  have hB4a : B ≤ 4 * a := by omega
  have hterm_le : ∀ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
      (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
      ‖(smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
        ∑ r ∈ (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
            (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0),
          let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
          if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
              X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
            refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
            ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
             (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X (((3 * a + H - B - j : ℕ) : ℤ) - (i : ℤ) - 1) : ℂ))
          else 0‖ ≤
        (Csm * q ^ (4 * ε₁ * (a : ℝ))) * (q ^ (4 * H) * (B_α ^ 4 * (2 * Cdiv * q ^ (4 * ε₁ * (a : ℝ))))) := fun A hA => by
    have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
    have hDd := (Finset.mem_filter.mp hA).2
    have hsm_le : ((smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℕ) : ℝ) ≤
        Csm * q ^ (4 * ε₁ * (a : ℝ)) :=
      (hsm (4 * a) _ i hDm.ne_zero (by omega) (by omega)).trans_eq (by congr 2; push_cast; ring)
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul hsm_le ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ?_
    have hr_le : ∀ r ∈ (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
        (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0),
        ‖if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
            reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
            reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
          refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
          ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ((B : ℤ) - (i : ℤ)) : ℂ) -
           (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
              (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) (((3 * a + H - B - j : ℕ) : ℤ) - (i : ℤ) - 1) : ℂ))
         else (0 : ℂ)‖ ≤ B_α ^ 4 * (2 * Cdiv * q ^ (4 * ε₁ * (a : ℝ))) := fun r _ => by
      split_ifs with hc
      · rw [norm_mul]
        refine mul_le_mul (refl4Coeff_norm_le ψ α hBα hα _ _ _ _) ?_ (norm_nonneg _) (by positivity)
        have hXd : (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val).natDegree ≤ 4 * a := by
          have hlt := Polynomial.mem_degreeLT.mp hc.2.1
          rw [degree_eq_natDegree hc.1, Nat.cast_lt] at hlt; omega
        have hd_bd : ∀ k : ℤ, ‖(dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
            (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) k : ℂ)‖ ≤
            Cdiv * q ^ (4 * ε₁ * (a : ℝ)) := fun k => by
          rw [Complex.norm_natCast]
          exact (dCoprime_le_card_monicDivisors hc.1 k).trans
            ((hdiv _ hc.1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq1 (by
                have hXdR : ((reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val).natDegree : ℝ) ≤ 4 * (a : ℝ) := by
                  exact_mod_cast hXd
                nlinarith)) (by linarith)))
        exact (norm_sub_le _ _).trans ((add_le_add (hd_bd _) (hd_bd _)).trans_eq (by ring))
      · rw [norm_zero]; positivity
    refine (Finset.sum_le_sum hr_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans_eq (by
      simp only [Finset.card_univ, Fintype.card_prod, card_V, Nat.cast_mul, Nat.cast_pow]; dsimp only [q]; ring)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc (q ^ i)⁻¹ * ‖∑ A ∈ _, _‖
      ≤ (q ^ i)⁻¹ * ∑ A ∈ _, ‖_‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (q ^ i)⁻¹ * (((Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter _).card *
          ((Csm * q ^ (4 * ε₁ * (a : ℝ))) * (q ^ (4 * H) * (B_α ^ 4 * (2 * Cdiv * q ^ (4 * ε₁ * (a : ℝ))))))) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])) (by positivity)
    _ ≤ (q ^ i)⁻¹ * ((Cdiv ^ 4 * q ^ (4 * ε₁ * ((4 * a - g : ℕ) : ℝ)) * q ^ (4 * a - g)) *
          ((Csm * q ^ (4 * ε₁ * (a : ℝ))) * (q ^ (4 * H) * (B_α ^ 4 * (2 * Cdiv * q ^ (4 * ε₁ * (a : ℝ))))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_card (by positivity)) (by positivity)
    _ = 2 * B_α ^ 4 * Csm * Cdiv ^ 5 *
        (q ^ (4 * ε₁ * ((4 * a - g : ℕ) : ℝ)) * q ^ (4 * ε₁ * (a : ℝ)) * q ^ (4 * ε₁ * (a : ℝ))) *
        ((q ^ i)⁻¹ * q ^ (4 * a - g) * q ^ (4 * H)) := by ring
    _ ≤ 2 * B_α ^ 4 * Csm * Cdiv ^ 5 * q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * (q ^ (4 * (a + H)) * q ^ (-(τ : ℤ))) := by
        have heps : q ^ (4 * ε₁ * ((4 * a - g : ℕ) : ℝ)) * q ^ (4 * ε₁ * (a : ℝ)) * q ^ (4 * ε₁ * (a : ℝ)) ≤
            q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
          refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
          have : ((4 * a - g : ℕ) : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : 4 * a - g ≤ 4 * a)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
        have hz : (q ^ i)⁻¹ * q ^ (4 * a - g) * q ^ (4 * H) ≤ q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
          rw [← zpow_natCast q i, ← zpow_neg, ← zpow_natCast q (4 * a - g), ← zpow_natCast q (4 * H),
            ← zpow_natCast q (4 * (a + H))]
          repeat rw [← zpow_add₀ hq0.ne']
          exact zpow_le_zpow_right₀ hq1 (by omega)
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem strongReflectionDiffBound_unconditional (F : Type*) [Field F] [Fintype F] :
    StrongReflectionDiffBound F := by
  refine ⟨fun {ε} hε => ?_⟩
  let ε₁ : ℝ := ε / 200
  have hε₁ : 0 < ε₁ := by dsimp only [ε₁]; linarith
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  obtain ⟨Cdiv0, hCdiv0, hdiv0⟩ := card_monicDivisors_le_rpow (F := F) hε₁
  let Cdiv : ℝ := max 1 Cdiv0
  have hCdiv : 1 ≤ Cdiv := le_max_left _ _
  have hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)) :=
    fun f hf => (hdiv0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Csm, hCsm, hsm⟩ := smoothCount_le_rpow_reflRho (F := F) hε₁
  obtain ⟨Cρ0, hCρ0, hρ0⟩ := reflRho_inv_pow_le hq1 hε₁
  let Cρ : ℝ := max 1 Cρ0
  have hCρ : 1 ≤ Cρ := le_max_left _ _
  have hρ : ∀ (a i : ℕ), i ≤ a → (reflRho a)⁻¹ ^ i ≤ Cρ * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)) :=
    fun a i hia => (hρ0 a i hia).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Cr00, hCr00, hr00⟩ := reflR0_pow_omega_le (F := F) hε₁
  let Cr0 : ℝ := max 1 Cr00
  have hCr0 : 1 ≤ Cr0 := le_max_left _ _
  have hr0 : ∀ (a : ℕ) (f : F[X]), f ≠ 0 → f.natDegree ≤ a →
      (reflR0 a) ^ (AsymmetricRough.factorSet f).card ≤ Cr0 * (Fintype.card F : ℝ) ^ (ε₁ * (a : ℝ)) :=
    fun a f hf hfd => (hr00 a f hf hfd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Cp, hCp, hp⟩ := poly_count_bound (F := F) hε₁
  refine ⟨32 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * Cp ^ 16, by positivity, ?_⟩
  intro a R₀ H B τ hH hHa hτ0 hτmin hBeq hBτ ψ hψ α B_α hBα hα
  have hτa : τ ≤ a := hτmin.trans (min_le_left _ _)
  have hτ2H : τ ≤ 2 * H := hτmin.trans (min_le_right _ _)
  have hB2a : 2 * a ≤ B := hBeq ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hB4a : B ≤ 4 * a := by omega
  let q : ℝ := Fintype.card F
  have hqC_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Rewrite each `j < τ` difference sum using `reflectionKernel_eq_filtered_ramanujan_sum` + `sum_ramanujan_coprime_Icc_eq`!
  have hdiff_j : ∀ j ∈ Finset.range τ,
      (∑ r ∈ Finset.Icc (3 * a + H - B - j) B,
        (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) ≤
      32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
        ((4 * a + 1 : ℕ) : ℝ) ^ 15 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := fun j hj_mem => by
    have hj : j < τ := Finset.mem_range.mp hj_mem
    set L_j := 3 * a + H - B - j
    have hLB : L_j ≤ B := by dsimp only [L_j]; omega
    have hLj_le : L_j ≤ a + H := by dsimp only [L_j]; omega
    have hLj_add : a - H + τ ≤ L_j + j := by dsimp only [L_j]; omega
    let R_all := (Finset.univ : Finset (V F H × V F H × V F H × V F H)).filter
      (fun r => r.1.val ≠ 0 ∧ r.2.1.val ≠ 0 ∧ r.2.2.1.val ≠ 0 ∧ r.2.2.2.val ≠ 0)
    -- Express `q^{4(a+H)} * LHS` in `ℂ` as `∑ g ∈ range (4a+1), ∑ i ∈ range (B+1), ...`.
    have hLHS_C :
        ((q ^ (4 * (a + H)) * ∑ r ∈ Finset.Icc L_j B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) : ℝ) : ℂ) =
        ∑ g ∈ range (4 * a + 1), ∑ i ∈ range (B + 1),
          ((Fintype.card F : ℂ) ^ i)⁻¹ *
          ∑ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
              (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
            let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            (smoothCount (F := F) D i : ℂ) *
            ∑ r ∈ R_all,
              let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
              if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                  X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                ((dCoprime D X ((B : ℤ) - (i : ℤ)) : ℂ) -
                 (dCoprime D X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
              else 0 := by
      have hr_eq : ∀ r ∈ Finset.Icc L_j B,
          ((q ^ (4 * (a + H)) * (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) : ℝ) : ℂ) =
          ∑ A : M F a × M F a × M F a × M F a, ∑ r4 : V F H × V F H × V F H × V F H,
            if fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
               fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) then
              refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
              (((Fintype.card F : ℂ) ^ r)⁻¹ *
                ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)),
                  ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val),
                    (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0 := fun r _ => by
        have h1 := reflectionKernel_eq_filtered_ramanujan_sum (R₀ := r) (J := j) hH hHa (by omega) ψ hψ α
        have h2 := reflectionKernel_eq_filtered_ramanujan_sum (R₀ := r) (J := j + 1) hH hHa (by omega) ψ hψ α
        have hsub : ((q ^ (4 * (a + H)) * (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) : ℝ) : ℂ) =
            ((Fintype.card F : ℂ) ^ r)⁻¹ *
              ((((Fintype.card F : ℝ) ^ (4 * (a + H) + r) * reflectionKernel (R₀ := r) H j ψ α : ℝ) : ℂ) -
               (((Fintype.card F : ℝ) ^ (4 * (a + H) + r) * reflectionKernel (R₀ := r) H (j + 1) ψ α : ℝ) : ℂ)) := by
          dsimp only [q]
          push_cast
          rw [pow_add]
          field_simp [pow_ne_zero r hqC_ne]
        rw [hsub, h1, h2]
        simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        have h4eq : ∀ (f : (M F a × V F H) → (M F a × V F H) → (M F a × V F H) → (M F a × V F H) → ℂ),
            (∑ x1, ∑ x2, ∑ x3, ∑ x4, f x1 x2 x3 x4) =
            ∑ A : M F a × M F a × M F a × M F a, ∑ r4 : V F H × V F H × V F H × V F H,
              f (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) := fun f => by
          let e : ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H)) ≃
              ((M F a × M F a × M F a × M F a) × (V F H × V F H × V F H × V F H)) :=
            { toFun := fun ⟨⟨a1, r1⟩, ⟨a2, r2⟩, ⟨a3, r3⟩, ⟨a4, r4⟩⟩ => ⟨⟨a1, a2, a3, a4⟩, ⟨r1, r2, r3, r4⟩⟩
              invFun := fun ⟨⟨a1, a2, a3, a4⟩, ⟨r1, r2, r3, r4⟩⟩ => ⟨⟨a1, r1⟩, ⟨a2, r2⟩, ⟨a3, r3⟩, ⟨a4, r4⟩⟩
              left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
          have h1 := Fintype.sum_equiv e
            (fun t => f t.1 t.2.1 t.2.2.1 t.2.2.2)
            (fun p => f (p.1.1, p.2.1) (p.1.2.1, p.2.2.1) (p.1.2.2.1, p.2.2.2.1) (p.1.2.2.2, p.2.2.2.2))
            fun ⟨⟨a1, r1⟩, ⟨a2, r2⟩, ⟨a3, r3⟩, ⟨a4, r4⟩⟩ => rfl
          simpa only [Fintype.sum_prod_type] using h1
        rw [h4eq]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun r4 _ => ?_
        have hVsub : fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - (j + 1)) →
            fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) :=
          fun h => Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp h)
            (WithBot.coe_le_coe.mpr (Nat.sub_le_sub_left (Nat.le_succ j) _)))
        by_cases h1m : fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j)
        · by_cases h2m : fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - (j + 1))
          · simp [h1m, h2m]
          · simp only [h1m, h2m, not_false_eq_true, and_self, ite_true, ite_false, sub_zero]
            simp_rw [← Finset.mul_sum]
            rw [mul_left_comm]
            refine congrArg _ (congrArg _ ?_)
            refine Finset.sum_congr ?_ fun Q hQ => ?_
            · ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact (isCoprime_lcm4_iff A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero).symm
            · congr 1; ext d; simp only [Finset.mem_filter]
              refine and_congr_right fun hdQ => dvd_fourTupleNumerator_iff A.1.2.1 A.2.1.2.1 A.2.2.1.2.1 A.2.2.2.2.1
                ((isCoprime_lcm4_iff A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero).mp (Finset.mem_filter.mp hQ).2)
                ((mem_monicDivisors_iff Q.2.1.ne_zero).mp hdQ).2
        · have h2n : _ ∉ V F (3 * a + H - (j + 1)) := fun h => h1m (hVsub h)
          simp [h1m, h2n]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      conv_lhs => arg 2; ext r; rw [← Complex.ofReal_mul]
      rw [Finset.sum_congr rfl hr_eq]
      rw [Finset.sum_comm]
      have hpartA : ∀ (f : (M F a × M F a × M F a × M F a) → ℂ),
          (∑ A : M F a × M F a × M F a × M F a, f A) =
          ∑ g ∈ range (4 * a + 1),
            ∑ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
              (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g), f A := fun f => by
        rw [← Finset.sum_biUnion]
        · congr 1; ext A; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
          have hle : (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree ≤ 4 * a := by
            have := natDegree_le_of_dvd (lcm4_dvd_prod4 A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero)
              ((((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).mul A.2.2.2.2.1).ne_zero)
            rw [((A.1.2.1.mul A.2.1.2.1).mul A.2.2.1.2.1).natDegree_mul A.2.2.2.2.1,
              (A.1.2.1.mul A.2.1.2.1).natDegree_mul A.2.2.1.2.1,
              A.1.2.1.natDegree_mul A.2.1.2.1, A.1.2.2, A.2.1.2.2, A.2.2.1.2.2, A.2.2.2.2.2] at this
            omega
          exact ⟨4 * a - (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree, by omega, by omega⟩
        · intro g1 hg1 g2 hg2 hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro A h1 h2
          have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
          have := Finset.mem_range.mp hg1; have := Finset.mem_range.mp hg2; omega
      have hswapA :
          (∑ A : M F a × M F a × M F a × M F a, ∑ r ∈ Finset.Icc L_j B, ∑ r4 : V F H × V F H × V F H × V F H,
            if fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
               fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) then
              refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
              (((Fintype.card F : ℂ) ^ r)⁻¹ *
                ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)),
                  ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val),
                    (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
            else 0) =
          ∑ g ∈ range (4 * a + 1), ∑ i ∈ range (B + 1), ((Fintype.card F : ℂ) ^ i)⁻¹ *
            ∑ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
                (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
              (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
              ∑ r ∈ R_all,
                let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                    X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                  refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                  ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                   (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
                else 0 := by
        rw [hpartA]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hg_le : g ≤ 4 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
        have hA_eq : ∀ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
            (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
            (∑ r ∈ Finset.Icc L_j B, ∑ r4 : V F H × V F H × V F H × V F H,
              if fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
                 fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) then
                refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
                (((Fintype.card F : ℂ) ^ r)⁻¹ *
                  ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)),
                    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val),
                      (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
              else 0) =
            ∑ i ∈ range (B + 1), ((Fintype.card F : ℂ) ^ i)⁻¹ *
              ((smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                ∑ r4 ∈ R_all,
                  let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val
                  if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                      X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                    refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
                    ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                     (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
                  else 0) := fun A hA => by
          have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
          have hDd := (Finset.mem_filter.mp hA).2
          rw [Finset.sum_comm]
          have hdrop : ∀ r4 : V F H × V F H × V F H × V F H, r4 ∉ R_all →
              (∑ r ∈ Finset.Icc L_j B,
                if fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
                   fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) then
                  refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
                  (((Fintype.card F : ℂ) ^ r)⁻¹ *
                    ∑ Q ∈ (Finset.univ : Finset (M F r)).filter (fun Q => IsCoprime Q.val (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)),
                      ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val),
                        (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                else 0) = 0 :=
            fun r4 hnot => Finset.sum_eq_zero fun r _ => by
              have hzero : refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) = 0 := by
                have hnot' : r4.1 = 0 ∨ r4.2.1 = 0 ∨ r4.2.2.1 = 0 ∨ r4.2.2.2 = 0 := by
                  simp only [R_all, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hnot
                  rcases hnot with h | h | h | h
                  · exact Or.inl (Subtype.ext h)
                  · exact Or.inr (Or.inl (Subtype.ext h))
                  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
                  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
                unfold refl4Coeff reflCoeff
                rcases hnot' with h | h | h | h <;> simp [h]
              simp [hzero]
          rw [← Finset.sum_subset (Finset.subset_univ R_all) (fun r4 _ hn => hdrop r4 hn)]
          trans ∑ r4 ∈ R_all, ∑ i ∈ range (B + 1),
              let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val
              if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧ X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                ((Fintype.card F : ℂ) ^ i)⁻¹ * ((smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                  (refl4Coeff ψ α (A.1, r4.1) (A.2.1, r4.2.1) (A.2.2.1, r4.2.2.1) (A.2.2.2, r4.2.2.2) *
                    ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                     (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))))
              else 0
          · refine Finset.sum_congr rfl fun r4 _ => ?_
            have hiff := mem_V_reducedNum_exact_deg (H := H) (j := j) hDd hHa hg_le (by omega) r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val
            dsimp only at hiff
            by_cases hc : reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ≠ 0 ∧
                reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
                reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1))
            · have hc' : fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
                  fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1)) := by
                refine hiff.mpr ⟨?_, hc.1, hc.2.1, hc.2.2, ?_⟩
                · have hlt := Polynomial.mem_degreeLT.mp hc.2.1; rw [degree_eq_natDegree hc.1, Nat.cast_lt] at hlt; omega
                · have hlt1 := Polynomial.mem_degreeLT.mp hc.2.1; rw [degree_eq_natDegree hc.1, Nat.cast_lt] at hlt1
                  have hlt2 := hc.2.2; rw [Polynomial.mem_degreeLT, degree_eq_natDegree hc.1, Nat.cast_lt] at hlt2; omega
              simp_rw [ite_eq_left hc', ite_eq_left hc]
              rw [← Finset.mul_sum, sum_ramanujan_coprime_Icc_eq hDm.ne_zero _ hLB, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            · have hc' : ¬ (fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∈ V F (3 * a + H - j) ∧
                  fourTupleNumerator A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r4.1.val r4.2.1.val r4.2.2.1.val r4.2.2.2.val ∉ V F (3 * a + H - (j + 1))) :=
                fun h => let x := hiff.mp h; hc ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩
              simp [hc, hc']
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r4 _ => by dsimp only; split_ifs <;> ring
        rw [Finset.sum_congr rfl hA_eq, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      exact hswapA
    have hgi_bd : ∀ g ∈ range (4 * a + 1), ∀ i ∈ range (B + 1),
        ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
          ∑ A ∈ (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
              (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g),
            (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
            ∑ r ∈ R_all,
              let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
              if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                  X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                 (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
              else 0‖ ≤
        32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
          ((4 * a + 1 : ℕ) : ℝ) ^ 13 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
      intro g hg_m i hi_m
      have hg_le : g ≤ 4 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg_m)
      have hi_le : i ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_m)
      by_cases hhigh : τ ≤ g + i
      · have hh := strong_diff_j_bound_high (j := j) (ψ := ψ) hHa hBτ hi_le hg_le hhigh α hBα hCdiv hCsm hε₁.le hα hdiv hsm
        refine hh.trans ?_
        have hC1 : (1 : ℝ) ≤ Csm ^ 3 := one_le_pow₀ hCsm
        have hC2 : (1 : ℝ) ≤ Cdiv ^ 4 := one_le_pow₀ hCdiv
        have hC3 : (1 : ℝ) ≤ Cr0 ^ 12 := one_le_pow₀ hCr0
        have hP1 : (1 : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) ^ 13 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4 * a + 1))
        have hE1 : q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) ≤ q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) (a + H)])
        have hconst : 2 * B_α ^ 4 * Csm * Cdiv ^ 5 ≤
            32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * ((4 * a + 1 : ℕ) : ℝ) ^ 13 := by
          have : B_α ^ 4 * Csm * Cdiv ^ 5 ≤ B_α ^ 4 * (Csm * Csm ^ 3) * Cρ * Cr0 ^ 12 * (Cdiv ^ 5 * Cdiv ^ 4) * ((4 * a + 1 : ℕ) : ℝ) ^ 13 := by
            calc B_α ^ 4 * Csm * Cdiv ^ 5
                = B_α ^ 4 * (Csm * 1) * 1 * 1 * (Cdiv ^ 5 * 1) * 1 := by ring
              _ ≤ B_α ^ 4 * (Csm * Csm ^ 3) * Cρ * Cr0 ^ 12 * (Cdiv ^ 5 * Cdiv ^ 4) * ((4 * a + 1 : ℕ) : ℝ) ^ 13 := by gcongr
          have hthis : B_α ^ 4 * Csm * Cdiv ^ 5 ≤
              B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * ((4 * a + 1 : ℕ) : ℝ) ^ 13 :=
            this.trans_eq (by ring)
          have hXnn : 0 ≤ B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * ((4 * a + 1 : ℕ) : ℝ) ^ 13 := by positivity
          linarith
        gcongr
      · have hgi : g + i < τ := by omega
        let A_g := (Finset.univ : Finset (M F a × M F a × M F a × M F a)).filter
          (fun A => (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val).natDegree = 4 * a - g)
        have hrew_el :
            (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
              ∑ r ∈ R_all,
                let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                    X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                  refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                  ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                   (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
                else 0) =
            ∑ e ∈ range (B - i + 1),
              let x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
              let y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
              (if x₀ ≤ y₀ then (1 : ℂ) else -1) *
              ∑ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat,
                ∑ A ∈ A_g,
                  let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  (smoothCount (F := F) D i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (X / E) ℓ
                    else 0 := by
          have hinner_eq : ∀ A ∈ A_g, ∀ r ∈ R_all,
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 →
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) →
              reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) →
              ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                  (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ((B : ℤ) - (i : ℤ)) : ℂ) -
               (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                  (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val) ((L_j : ℤ) - (i : ℤ) - 1) : ℂ)) =
              ∑ e ∈ range (B - i + 1),
                let x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
                let y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
                (if x₀ ≤ y₀ then (1 : ℂ) else -1) *
                ∑ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat,
                  ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                      (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
                    (moebius F E : ℂ) * deltaEll (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E) ℓ := by
            intro A hA r _ hXne hXV hXnV
            set D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
            set X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
            have hDm := lcm4_monic A.1.2.1.ne_zero A.2.1.2.1.ne_zero A.2.2.1.2.1.ne_zero A.2.2.2.2.1.ne_zero
            have hDd := (Finset.mem_filter.mp hA).2
            have hXd : X.natDegree = (4 * a - g) + H - a - j - 1 := by
              have h1 := Polynomial.mem_degreeLT.mp hXV; rw [degree_eq_natDegree hXne, Nat.cast_lt] at h1
              have h2 := hXnV; rw [Polynomial.mem_degreeLT, degree_eq_natDegree hXne, Nat.cast_lt] at h2; omega
            have hXpos : a - H + j < 4 * a - g := by
              have h1 := Polynomial.mem_degreeLT.mp hXV; rw [degree_eq_natDegree hXne, Nat.cast_lt] at h1; omega
            rw [dCoprime_eq_sum_moebius_dAll hDm.ne_zero hXne ((B : ℤ) - (i : ℤ)),
                dCoprime_eq_sum_moebius_dAll hDm.ne_zero hXne ((L_j : ℤ) - (i : ℤ) - 1),
                ← Finset.sum_sub_distrib]
            have hsq_eq : (∑ E ∈ squarefreeMonicDivisors (EuclideanDomain.gcd D X),
                ((moebius F E : ℂ) * (dAll (X / E) ((B : ℤ) - (i : ℤ) - (E.natDegree : ℤ)) : ℂ) -
                 (moebius F E : ℂ) * (dAll (X / E) ((L_j : ℤ) - (i : ℤ) - 1 - (E.natDegree : ℤ)) : ℂ))) =
                ∑ e ∈ range (B - i + 1),
                  ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                    (moebius F E : ℂ) * ((dAll (X / E) ((B : ℤ) - (i : ℤ) - (e : ℤ)) : ℂ) -
                      (dAll (X / E) ((L_j : ℤ) - (i : ℤ) - 1 - (e : ℤ)) : ℂ)) := by
              have hGne : EuclideanDomain.gcd D X ≠ 0 :=
                fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
              rw [← Finset.sum_subset (Finset.filter_subset (fun E => E.natDegree ≤ B - i) _) fun E hE hnot => by
                have hgt : B - i < E.natDegree := by
                  simp only [Finset.mem_filter, hE, true_and, not_le] at hnot; exact hnot
                have hz1 : dAll (X / E) ((B : ℤ) - (i : ℤ) - (E.natDegree : ℤ)) = 0 := by
                  unfold dAll; rw [dite_eq_right (by omega)]
                have hz2 : dAll (X / E) ((L_j : ℤ) - (i : ℤ) - 1 - (E.natDegree : ℤ)) = 0 := by
                  unfold dAll; rw [dite_eq_right (by omega)]
                simp [hz1, hz2]]
              rw [show (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree ≤ B - i) =
                  (range (B - i + 1)).biUnion (fun e =>
                    (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e)) by
                ext E; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
                exact ⟨fun h => ⟨E.natDegree, by omega, h.1, rfl⟩, fun ⟨e, he, hE, hed⟩ => ⟨hE, by omega⟩⟩]
              rw [Finset.sum_biUnion fun e1 _ e2 _ hne => Finset.disjoint_left.mpr fun E h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
              refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun E hE => by
                rw [(Finset.mem_filter.mp hE).2]; ring
            rw [hsq_eq]
            refine Finset.sum_congr rfl fun e _ => ?_
            set x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
            set y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
            have hE_eq : ∀ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                (moebius F E : ℂ) * ((dAll (X / E) ((B : ℤ) - (i : ℤ) - (e : ℤ)) : ℂ) -
                  (dAll (X / E) ((L_j : ℤ) - (i : ℤ) - 1 - (e : ℤ)) : ℂ)) =
                (if x₀ ≤ y₀ then (1 : ℂ) else -1) *
                  ∑ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat, (moebius F E : ℂ) * deltaEll (X / E) ℓ := by
              intro E hE
              have hGne : EuclideanDomain.gcd D X ≠ 0 :=
                fun hz => hDm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
              have hEm : E.Monic := ((mem_sqfreeMonicDiv_iff hGne).mp (Finset.mem_filter.mp hE).1).1
              have hEX : E ∣ X := ((mem_sqfreeMonicDiv_iff hGne).mp (Finset.mem_filter.mp hE).1).2.2.trans (EuclideanDomain.gcd_dvd_right _ _)
              have hEd : E.natDegree = e := (Finset.mem_filter.mp hE).2
              have hmul := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
              have hQne : X / E ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul; exact hXne hmul.symm
              have hQd : (X / E).natDegree = X.natDegree - e := by
                have hd := congrArg natDegree hmul
                rw [natDegree_mul hEm.ne_zero hQne, hEd] at hd; omega
              have hcomp := dAll_complement_eq hQne ((B : ℤ) - (i : ℤ) - (e : ℤ))
              have heX : e ≤ X.natDegree := by
                have := natDegree_le_of_dvd hEX hXne; rwa [hEd] at this
              rw [show ((X / E).natDegree : ℤ) - ((B : ℤ) - (i : ℤ) - (e : ℤ)) = y₀ - 1 by
                dsimp only [y₀, L_j]; rw [hQd, hXd]; omega] at hcomp
              rw [hcomp, show (L_j : ℤ) - (i : ℤ) - 1 - (e : ℤ) = x₀ - 1 by dsimp only [x₀]; ring,
                dAll_sub_eq_signed_sum_deltaEll (X / E) x₀ y₀]
              rw [← Finset.mul_sum]
              by_cases hle : x₀ ≤ y₀
              · rw [ite_eq_left hle, ite_eq_left hle, min_eq_left hle, max_eq_right hle, one_mul]
              · rw [ite_eq_right hle, ite_eq_right hle, min_eq_right (le_of_not_ge hle),
                  max_eq_left (le_of_not_ge hle)]; ring
            rw [Finset.sum_congr rfl hE_eq, ← Finset.mul_sum, Finset.sum_comm]
          have h1 : (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                ∑ r ∈ R_all,
                  let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                  if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                      X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                    refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                    ((dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((B : ℤ) - (i : ℤ)) : ℂ) -
                     (dCoprime (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X ((L_j : ℤ) - (i : ℤ) - 1) : ℂ))
                  else 0) =
              ∑ A ∈ A_g, ∑ r ∈ R_all, ∑ e ∈ range (B - i + 1),
                let x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
                let y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
                (if x₀ ≤ y₀ then (1 : ℂ) else -1) *
                  ∑ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat,
                    (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                      (if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
                          reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
                          reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                        refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                        ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                            (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
                          (moebius F E : ℂ) * deltaEll (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E) ℓ
                       else 0) :=
            Finset.sum_congr rfl fun A hA => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
              dsimp only
              split_ifs with hc
              · rw [hinner_eq A hA r hr hc.1 hc.2.1 hc.2.2, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => ?_
                dsimp only
                rw [show ∀ a b c d : ℂ, a * (b * (c * d)) = c * (a * (b * d)) from fun _ _ _ _ => by ring]
                exact congrArg _ ((congrArg _ (Finset.mul_sum _ _ _)).trans (Finset.mul_sum _ _ _))
              · simp
          rw [h1]
          trans ∑ e ∈ range (B - i + 1),
              (if (L_j : ℤ) - (i : ℤ) - (e : ℤ) ≤ (L_j : ℤ) - (g : ℤ) + (i : ℤ) then (1 : ℂ) else -1) *
              ∑ ℓ ∈ Finset.Ico (min ((L_j : ℤ) - (i : ℤ) - (e : ℤ)) ((L_j : ℤ) - (g : ℤ) + (i : ℤ))).toNat
                  (max ((L_j : ℤ) - (i : ℤ) - (e : ℤ)) ((L_j : ℤ) - (g : ℤ) + (i : ℤ))).toNat,
                ∑ A ∈ A_g, ∑ r ∈ R_all,
                  (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                    (if reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
                        reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
                        reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val)
                          (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val))).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val / E) ℓ
                     else 0)
          · rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp_rw [← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
          · refine Finset.sum_congr rfl fun e _ => by
              congr 1; refine Finset.sum_congr rfl fun ℓ _ =>
                Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
        rw [hrew_el, Finset.mul_sum]
        have he_bd : ∀ e ∈ range (B - i + 1),
            ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
              ((if (L_j : ℤ) - (i : ℤ) - (e : ℤ) ≤ (L_j : ℤ) - (g : ℤ) + (i : ℤ) then (1 : ℂ) else -1) *
              ∑ ℓ ∈ Finset.Ico (min ((L_j : ℤ) - (i : ℤ) - (e : ℤ)) ((L_j : ℤ) - (g : ℤ) + (i : ℤ))).toNat
                  (max ((L_j : ℤ) - (i : ℤ) - (e : ℤ)) ((L_j : ℤ) - (g : ℤ) + (i : ℤ))).toNat,
                ∑ A ∈ A_g,
                  let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  (smoothCount (F := F) D i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (X / E) ℓ
                    else 0)‖ ≤
            32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
              ((4 * a + 1 : ℕ) : ℝ) ^ 12 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
          intro e he
          have he_le : e ≤ B - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
          set x₀ : ℤ := (L_j : ℤ) - (i : ℤ) - (e : ℤ)
          set y₀ : ℤ := (L_j : ℤ) - (g : ℤ) + (i : ℤ)
          have hsgn : ‖if x₀ ≤ y₀ then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
          rw [mul_left_comm, norm_mul, hsgn, one_mul, Finset.mul_sum]
          refine (norm_sum_le _ _).trans ?_
          have hℓ_bd : ∀ ℓ ∈ Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat,
              ‖((Fintype.card F : ℂ) ^ i)⁻¹ *
                ∑ A ∈ A_g,
                  let D := lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val
                  (smoothCount (F := F) D i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd D X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (X / E) ℓ
                    else 0‖ ≤
              32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                ((4 * a + 1 : ℕ) : ℝ) ^ 11 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
            intro ℓ hℓ
            have hℓ_lo : min x₀ y₀ ≤ (ℓ : ℤ) := by have := (Finset.mem_Ico.mp hℓ).1; omega
            have hℓ_hi_Z : (ℓ : ℤ) < max x₀ y₀ := by have := (Finset.mem_Ico.mp hℓ).2; omega
            have hℓ_hi : ℓ ≤ a + H + i := by
              have hx : x₀ ≤ (a + H + i : ℕ) := by dsimp only [x₀]; omega
              have hy : y₀ ≤ (a + H + i : ℕ) := by dsimp only [y₀]; omega
              have := max_le hx hy; omega
            have hℓ_le_3a : ℓ ≤ 3 * a := by omega
            have hdvd := strong_diff_low_dvd_bound (B := B) (e := e) (ℓ := ℓ) hH hHa hτ0 hτa hτ2H hBτ hj hgi hℓ_lo hℓ_le_3a
              hψ α hBα hCdiv hCsm hε₁.le hα hdiv hsm
            have hndvd := strong_diff_low_ndvd_bound (B := B) (e := e) (ℓ := ℓ) hH hHa hτ0 hτa hτ2H hBτ hj hgi hℓ_hi
              hψ α hBα hCdiv hCsm (by linarith) (by linarith) hε₁.le hα hdiv hsm (hρ a i (by omega)) (hr0 a)
            -- Split `deltaEll (X / E) ℓ` by `Q.val ∣ canonD' A E` vs `¬ Q.val ∣ canonD' A E`.
            have hsplit_Q :
                (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) * deltaEll (X / E) ℓ
                    else 0) =
                (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) *
                          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                            ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                              ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                                (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                    else 0) +
                (∑ A ∈ A_g, (smoothCount (F := F) (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) i : ℂ) *
                  ∑ r ∈ R_all,
                    let X := reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val
                    if X ≠ 0 ∧ X ∈ V F ((4 * a - g) + H - a - j) ∧
                        X ∉ V F ((4 * a - g) + H - a - (j + 1)) then
                      refl4Coeff ψ α (A.1, r.1) (A.2.1, r.2.1) (A.2.2.1, r.2.2.1) (A.2.2.2, r.2.2.2) *
                      ∑ E ∈ (squarefreeMonicDivisors (EuclideanDomain.gcd (lcm4 A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val) X)).filter (fun E => E.natDegree = e),
                        (moebius F E : ℂ) *
                          (((Fintype.card F : ℂ) ^ ℓ)⁻¹ *
                            ∑ Q ∈ (Finset.univ : Finset (M F ℓ)).filter (fun Q => ¬ Q.val ∣ canonD' (A.1.val, A.2.1.val, A.2.2.1.val, A.2.2.2.val) E),
                              ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ X / E),
                                (moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree)
                    else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1; refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hc : reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ≠ 0 ∧
                  reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∈ V F ((4 * a - g) + H - a - j) ∧
                  reducedNum A.1.val A.2.1.val A.2.2.1.val A.2.2.2.val r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val ∉ V F ((4 * a - g) + H - a - (j + 1))
              · simp only [ite_eq_left hc]
                rw [← mul_add, ← Finset.sum_add_distrib]
                congr 1; refine Finset.sum_congr rfl fun E _ => ?_
                rw [← mul_add, ← mul_add, Finset.sum_filter_add_sum_filter_not]; rfl
              · simp [ite_eq_right hc]
            rw [hsplit_Q, mul_add]
            refine (norm_add_le _ _).trans ((add_le_add hdvd hndvd).trans ?_)
            have hP_a1 : ((a + 1 : ℕ) : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ 4 * a + 1)
            have hP_3a1 : ((3 * a + 1 : ℕ) : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * a + 1 ≤ 4 * a + 1)
            have hP1 : (1 : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * a + 1)
            have hE40 : q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) ≤ q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hq1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) (a + H)])
            have ht1 :
                B_α ^ 4 * Csm * Cdiv ^ 9 * ((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) *
                  q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * (2 * q ^ (-(τ : ℤ))) ≤
                2 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                  ((4 * a + 1 : ℕ) : ℝ) ^ 11 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
              have hC1 : (1 : ℝ) ≤ Csm ^ 3 := one_le_pow₀ hCsm
              have hC3 : (1 : ℝ) ≤ Cr0 ^ 12 := one_le_pow₀ hCr0
              have hP6 : (1 : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) ^ 6 := one_le_pow₀ hP1
              calc _ = 2 * B_α ^ 4 * (Csm * 1) * 1 * 1 * Cdiv ^ 9 *
                      (((a + 1 : ℕ) : ℝ) ^ 4 * ((3 * a + 1 : ℕ) : ℝ) * 1) *
                      q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by ring
                _ ≤ 2 * B_α ^ 4 * (Csm * Csm ^ 3) * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                      (((4 * a + 1 : ℕ) : ℝ) ^ 4 * ((4 * a + 1 : ℕ) : ℝ) * ((4 * a + 1 : ℕ) : ℝ) ^ 6) *
                      q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by gcongr
                _ = _ := by ring
            have ht2 :
                2 * Cdiv * Csm ^ 4 * Cρ * Cr0 ^ 12 * B_α ^ 4 * (2 * Cdiv) ^ 2 * (2 * ((a : ℝ) + 1) * Cdiv) *
                  ((a + 1 : ℕ) : ℝ) ^ 10 *
                  q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) ≤
                16 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                  ((4 * a + 1 : ℕ) : ℝ) ^ 11 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
              have hC2 : (1 : ℝ) ≤ Cdiv ^ 5 := one_le_pow₀ hCdiv
              have ha1_eq : (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) := by push_cast; ring
              calc _ = 16 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * (Cdiv ^ 4 * 1) *
                      ((a + 1 : ℕ) : ℝ) ^ 11 *
                      q ^ (40 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by rw [ha1_eq]; ring
                _ ≤ 16 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * (Cdiv ^ 4 * Cdiv ^ 5) *
                      ((4 * a + 1 : ℕ) : ℝ) ^ 11 *
                      q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by gcongr
                _ = _ := by ring
            have hnonneg : 0 ≤ B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
                ((4 * a + 1 : ℕ) : ℝ) ^ 11 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by positivity
            dsimp only [q] at ht1 ht2 hnonneg ⊢; linarith
          refine (Finset.sum_le_sum hℓ_bd).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_ℓ : ((Finset.Ico (min x₀ y₀).toNat (max x₀ y₀).toNat).card : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by
            have hle_max : (max x₀ y₀).toNat ≤ 4 * a + 1 := by
              have hx : x₀ ≤ (a + H + i : ℕ) := by dsimp only [x₀]; omega
              have hy : y₀ ≤ (a + H + i : ℕ) := by dsimp only [y₀]; omega
              have := max_le hx hy; omega
            rw [Nat.card_Ico]; exact_mod_cast (by omega : (max x₀ y₀).toNat - (min x₀ y₀).toNat ≤ 4 * a + 1)
          exact (mul_le_mul_of_nonneg_right hcard_ℓ (by positivity)).trans_eq (by ring)
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum he_bd).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        have hcard_e : ((B - i + 1 : ℕ) : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B - i + 1 ≤ 4 * a + 1)
        exact (mul_le_mul_of_nonneg_right hcard_e (by positivity)).trans_eq (by ring)
    have hnorm_le : q ^ (4 * (a + H)) * ∑ r ∈ Finset.Icc L_j B,
        (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) ≤
        32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
          ((4 * a + 1 : ℕ) : ℝ) ^ 15 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) := by
      have hre : q ^ (4 * (a + H)) * ∑ r ∈ Finset.Icc L_j B,
          (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) ≤
          ‖((q ^ (4 * (a + H)) * ∑ r ∈ Finset.Icc L_j B,
            (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      refine hre.trans ?_
      rw [hLHS_C]
      refine (norm_sum_le _ _).trans ?_
      have hg_bd : ∀ g ∈ range (4 * a + 1),
          ‖∑ i ∈ range (B + 1), _‖ ≤
            32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
              ((4 * a + 1 : ℕ) : ℝ) ^ 14 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (4 * (a + H)) * q ^ (-(τ : ℤ)) :=
        fun g hg => by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hgi_bd g hg)).trans ?_)
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          have hcard_i : ((B + 1 : ℕ) : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B + 1 ≤ 4 * a + 1)
          exact (mul_le_mul_of_nonneg_right hcard_i (by positivity)).trans_eq (by ring)
      refine (Finset.sum_le_sum hg_bd).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; ring_nf; rfl
    have hqpow_pos : (0 : ℝ) < q ^ (4 * (a + H)) := pow_pos hq0 _
    exact le_of_mul_le_mul_left (hnorm_le.trans_eq (by ring)) hqpow_pos
  -- Sum `hdiff_j` over `j ∈ range τ` and apply `poly_count_bound`!
  refine (Finset.sum_le_sum hdiff_j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have hτ_le : (τ : ℝ) ≤ ((4 * a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : τ ≤ 4 * a + 1)
  have hpoly16 : ((4 * a + 1 : ℕ) : ℝ) ^ 16 ≤ Cp ^ 16 * q ^ (16 * ε₁ * (a : ℝ)) := by
    calc ((4 * a + 1 : ℕ) : ℝ) ^ 16
        ≤ (Cp * q ^ (ε₁ * (a : ℝ))) ^ 16 := pow_le_pow_left₀ (by positivity) (hp a) 16
      _ = Cp ^ 16 * (q ^ (ε₁ * (a : ℝ))) ^ 16 := mul_pow _ _ _
      _ = Cp ^ 16 * q ^ (16 * ε₁ * (a : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ (ε₁ * (a : ℝ))) 16, ← Real.rpow_mul hq0.le]
          congr 2; push_cast; ring
  have heps : q ^ (16 * ε₁ * (a : ℝ)) * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) ≤ q ^ (ε * ((a + H : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hq0]
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    dsimp only [ε₁]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) H]
  calc (τ : ℝ) * (32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
          ((4 * a + 1 : ℕ) : ℝ) ^ 15 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)))
      ≤ ((4 * a + 1 : ℕ) : ℝ) * (32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 *
          ((4 * a + 1 : ℕ) : ℝ) ^ 15 * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ))) := by gcongr
    _ = 32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * ((4 * a + 1 : ℕ) : ℝ) ^ 16 *
          q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by ring
    _ ≤ 32 * B_α ^ 4 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * (Cp ^ 16 * q ^ (16 * ε₁ * (a : ℝ))) *
          q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by gcongr
    _ = B_α ^ 4 * (32 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * Cp ^ 16) *
          (q ^ (16 * ε₁ * (a : ℝ)) * q ^ (45 * ε₁ * ((a + H : ℕ) : ℝ))) * q ^ (-(τ : ℤ)) := by ring
    _ ≤ B_α ^ 4 * (32 * Csm ^ 4 * Cρ * Cr0 ^ 12 * Cdiv ^ 9 * Cp ^ 16) *
          q ^ (ε * ((a + H : ℕ) : ℝ)) * q ^ (-(τ : ℤ)) := by gcongr

/-- **UNCONDITIONAL Lemma 2.5(2) Strong Fourth-Moment Reflection Bound** (`Char3Prop26Closure`). -/
theorem lemma25_strong_reflection_bound_unconditional [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
      (∀ A : M F a, ‖α A‖ ≤ B_α) →
      reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
        B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) :=
  lemma25_strong_reflection_bound_of_diff_bound (strongReflectionDiffBound_unconditional F) hε

/-- **UNCONDITIONAL Strong Type-II Bilinear Dispersion Bound (`A_* ≥ 0`)**. -/
theorem heath_brown_typeII_strong_dispersion_unconditional [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → H ≤ R₀ → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
      ∀ (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ) {B_α Bmax : ℝ},
      0 ≤ B_α → 0 ≤ Bmax → (∀ A, ‖α A‖ ≤ B_α) → (∀ Q w, ‖β Q w‖ ≤ Bmax) →
      ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          β Q w * apCentered H Q w.val α‖ ^ 4 ≤
        Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (Fintype.card F : ℝ) ^ (-(τ : ℤ)) :=
  heath_brown_typeII_strong_dispersion_saving (strongReflectionDiffBound_unconditional F) hε

end StrongDiffUnconditional

end Lemma25StrongUnconditional

/-! ## Section 2: Proposition 2.6 (`concrete_prop26_reflection`) -/

section Prop26ClosureFinal

/-!
### Remark on `Prop26BlockSieveBridge F` (`Char3Prop26Closure.lean`)

The pre-existing structure `Prop26BlockSieveBridge F` in `Char3Prop26Closure.lean` is strictly
stronger than `VanishesUniformly` (and strictly stronger than the paper's Lemma 2.1(1) block-sieve
replacement in `main.tex` lines 639–658):
1. It quantifies `∀ κ > 0` instead of `∃ κ₀ > 0, ∀ κ ∈ (0, κ₀]`.
2. Its right-hand side omits the `O_L(κ^L)` block-sieve tail and the `q^{ε n}` subexponential slack
   (demanding exponential decay in `n` for EVERY fixed `κ > 0`, whereas the actual tail only
   vanishes as `κ ↓ 0`).

Below we prove unconditionally:
- `prop26_reflection_degree_params`: full Proposition 2.6 parameter margins (`main.tex` eq. 2.17–2.21,
  plus `c₀ - H₀ ≥ R₀ / 2 + δ / 6`, `R₀ - H₀ ≥ (4 + 5 δ) / 13`, and `v ≤ 1 - δ / 3`).
- `modelMeasure_ZRaw_pair_vanishes`: uniform vanishing of the comparison term
  `modelMeasure κ n (ZRawType n J g) * modelMeasure κ n (ZRawType n I f)` whenever `uHi, vHi ≤ 1 - δ`.
- `prop26_analytic_building_blocks`: packaged unconditional Type-I, zero-frequency Möbius, weak
  Type-II, and (via `strongReflectionDiffBound_unconditional`) strong Type-II reflection bounds.
- `prop26_vanishesUniformly_of_honest_envelope`: exact `VanishesUniformly` deduction from an honest
  `O_L(κ^L) + 4-margin q^{-(margin - ε_s) n}` envelope.
The conditional theorem `concrete_prop26_reflection_of_block_sieve` supplies
Field #12 from `Prop26HonestBlockSieveBridge F`. Its hypothesis uses all
bounded weights on the stated supports. Proposition 2.6 in the paper is
stated on an ordered high region for bounded piecewise-linear product weights.
The extension to this interface remains an analytic obligation.
-/

/-- **Unconditional Proposition 2.6 Degree & Margin Algebra** (`main.tex` lines 632–657):
extends `reflection_four_margin_parameter_algebra` with the zero-frequency survival margins
`c₀ - H₀ ≥ R₀ / 2 + δ / 6`, `R₀ - H₀ ≥ (4 + 5 δ) / 13`, and `v ≤ 1 - δ / 3` whenever `u ≤ 1`. -/
theorem prop26_reflection_degree_params {u v δ : ℚ} (hδ : 0 < δ) (hu1 : u ≤ 1)
    (hM : ReflectionMargins u v δ δ δ δ) :
    let c₀ : ℚ := 1 - u
    let R₀ : ℚ := 1 - v
    let H₀ : ℚ := 1 - u - v
    let L : ℚ := max (c₀ - R₀) (2 * H₀ + R₀ - c₀) + δ / 12
    (R₀ - 3 * H₀ ≥ δ ∧ c₀ - 4 * H₀ ≥ δ ∧ 4 * c₀ - 3 * R₀ - 6 * H₀ ≥ δ ∧ 3 * R₀ - 2 * c₀ ≥ δ) ∧
    (H₀ + δ / 12 ≤ L ∧ 3 * L ≤ c₀ - 3 * δ / 4) ∧
    (v ≤ 1 - δ / 3 ∧ R₀ / 2 + δ / 6 ≤ c₀ - H₀ ∧ (4 + 5 * δ) / 13 ≤ R₀ - H₀) ∧
    (0 ≤ H₀ →
      H₀ + R₀ / 2 + 5 * δ / 12 ≤ c₀ - L ∧
      ∀ a : ℚ, L ≤ a → a ≤ c₀ / 2 →
        H₀ + δ / 12 ≤ a ∧ c₀ - a ≤ R₀ - δ / 12 ∧
        δ / 12 ≤ a - (2 * H₀ + R₀ - c₀) ∧
        δ ≤ R₀ - 3 * H₀ + c₀ - 2 * a ∧
        δ / 2 ≤ c₀ - a - 2 * H₀ ∧
        δ ≤ c₀ - 4 * H₀) := by
  obtain ⟨h1, h2, h3⟩ := reflection_four_margin_parameter_algebra hδ hM
  obtain ⟨hm1, _, hm3, hm4⟩ := hM
  refine ⟨h1, h2, ⟨by linarith, by linarith, by linarith⟩, h3⟩

/-- **Unconditional Uniform Vanishing of the `modelMeasure` Product on `ZRawType` Pairs**
whenever `uHi ≤ 1 - δ` and `vHi ≤ 1 - δ` (`δ > 0`) and `|f| ≤ 1`, `|g| ≤ 1`. -/
theorem modelMeasure_ZRaw_pair_vanishes (F : Type*) [Field F] [Fintype F]
    {uLo uHi vLo vHi δ : ℚ} (hδ : 0 < δ) (huHi : uHi ≤ 1 - δ) (hvHi : vHi ≤ 1 - δ)
    (I J : Set ℝ) (f g : ℝ → ℝ)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hJ : ∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ))
    (hf : ∀ t ∈ I, |f t| ≤ 1) (hg : ∀ t ∈ J, |g t| ≤ 1) :
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (ZRawType n J g) * modelMeasure κ n (ZRawType n I f)) := by
  have h1 := modelMeasure_ZRawType_vanishes (F := F) hδ huHi I f hI hf
  have h2 := modelMeasure_ZRawType_vanishes (F := F) hδ hvHi J g hJ hg
  intro ε hε
  obtain ⟨κ₁, hκ₁, hb₁⟩ := h1 (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨κ₂, hκ₂, hb₂⟩ := h2 (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκpos hκle => ?_⟩
  filter_upwards [hb₁ κ hκpos (hκle.trans (min_le_left _ _)),
    hb₂ κ hκpos (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hadm
  rw [abs_mul]
  calc |modelMeasure κ n (ZRawType n J g)| * |modelMeasure κ n (ZRawType n I f)|
      ≤ Real.sqrt ε * Real.sqrt ε :=
        mul_le_mul (hn₂ slope h hadm) (hn₁ slope h hadm) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = ε := Real.mul_self_sqrt hε.le

/-- Field #12 specific comparison-term vanishing on `(char3THighType n, char3ZL1bType n)`. -/
theorem modelMeasure_char3THigh_ZL1b_vanishes (F : Type*) [Field F] [Fintype F] :
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (ZRawType n (Set.Ico (1 / 2 : ℝ) (11 / 20)) OddTwin.Mark.tieWeight) *
        modelMeasure κ n (ZRawType n (Set.Ioc (17 / 50 : ℝ) (10 / 27)) id)) :=
  modelMeasure_ZRaw_pair_vanishes F (uLo := 17 / 50) (uHi := 10 / 27) (vLo := 1 / 2) (vHi := 11 / 20)
    (δ := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
    (Set.Ioc (17 / 50) (10 / 27)) (Set.Ico (1 / 2) (11 / 20)) id OddTwin.Mark.tieWeight
    (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
    (fun t ht => by norm_num; exact ⟨ht.1, ht.2.le⟩)
    (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
    (fun t _ => by unfold OddTwin.Mark.tieWeight; split_ifs <;> norm_num)

/-- **Unconditional Packaged Analytic Building Blocks for Proposition 2.6** over every finite
field `F` (combining `ZRawType_eq_complement_divisor_sum`, `zero_frequency_moebius_sum_bound`,
`heath_brown_typeI_kloosterman_saving`, `heath_brown_typeII_weak_dispersion_saving`, and the
now-UNCONDITIONAL `heath_brown_typeII_strong_dispersion_unconditional`!). -/
theorem prop26_analytic_building_blocks (F : Type*) [Field F] [Fintype F] :
    (∀ {n y : ℕ} (I : Set ℝ) (f : ℝ → ℝ) {X : F[X]}, X ∈ Rough F n y →
      ZRawType n I f (AsymmetricRough.factorDegreeType X) =
        ∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ∈ I then
            f ((E.natDegree : ℝ) / (n : ℝ)) * (moebius F (X / E) : ℝ) else 0) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {N₀ : F[X]}, N₀.Monic → ∀ c' : ℕ,
      ‖∑ C ∈ (Finset.univ : Finset (M F c')).filter (fun C => IsCoprime C.val N₀),
          (moebius F C.val : ℂ)‖ ≤
        C * (Fintype.card F : ℝ) ^ (ε * ((c' + N₀.natDegree : ℕ) : ℝ))) ∧
    (∀ {R₀ k : ℕ}, k < R₀ → ∀ {Q : F[X]}, Q ∈ M F R₀ → Squarefree Q →
      ∀ {ψ : AddChar F ℂ}, ψ ≠ 1 → ∀ {w₀ : F[X]}, IsCoprime w₀ Q → ∀ H : ℕ,
      ‖∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
          ψ (-(t.val.coeff (H - 1))) *
            ∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q),
              residueChar F ψ Q ((w₀ * t.val) * polyModInv Q B.val)‖ ≤
        (2 : ℝ) ^ (AsymmetricRough.factorSet Q).card * ((monicDivisors Q).card : ℝ) *
          (Fintype.card F : ℝ) ^ H * Real.sqrt ((Fintype.card F : ℝ) ^ R₀)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {a R₀ H : ℕ}, 0 < H → H ≤ a → H ≤ R₀ →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ) {B_α Bmax : ℝ},
      0 ≤ B_α → 0 ≤ Bmax → (∀ A, ‖α A‖ ≤ B_α) → (∀ Q w, ‖β Q w‖ ≤ Bmax) →
      ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          β Q w * apCentered H Q w.val α‖ ^ 4 ≤
        Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) *
          (1 + (Fintype.card F : ℝ) ^ ((R₀ : ℤ) - 2 * ((a + H : ℕ) : ℤ)))) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → H ≤ R₀ → 0 < τ → τ ≤ min a (2 * H) →
      max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
      ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ) {B_α Bmax : ℝ},
      0 ≤ B_α → 0 ≤ Bmax → (∀ A, ‖α A‖ ≤ B_α) → (∀ Q w, ‖β Q w‖ ≤ Bmax) →
      ‖∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          β Q w * apCentered H Q w.val α‖ ^ 4 ≤
        Bmax ^ 4 * B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (4 * a + 7 * R₀) * (Fintype.card F : ℝ) ^ (-(τ : ℤ))) :=
  ⟨fun I f _ hX => ZRawType_eq_complement_divisor_sum I f hX,
   fun hε => zero_frequency_moebius_sum_bound hε,
   fun hk _Q hQ hQsq _ψ hψ _w₀ hw₀ H => heath_brown_typeI_kloosterman_saving hk hQ hQsq hψ hw₀ H,
   fun hε => heath_brown_typeII_weak_dispersion_saving hε,
   fun hε => heath_brown_typeII_strong_dispersion_unconditional hε⟩

/-- **Unconditional `VanishesUniformly` Deduction from an Honest `O_L(κ^L) + q^{ε_s n}` Envelope**. -/
theorem prop26_vanishesUniformly_of_honest_envelope {F : Type*} [Field F] [Fintype F]
    {uLo uHi vLo vHi δ : ℚ} (hδ : 0 < δ)
    (hRect : ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
      ReflectionMargins u v δ δ δ δ)
    (D : ℝ → ℕ → Fˣ → F[X] → ℝ)
    (henv : ∀ {ε_s : ℝ}, 0 < ε_s → ∃ (L : ℕ) (C_κ κ₀ : ℝ), 1 ≤ L ∧ 0 ≤ C_κ ∧ 0 < κ₀ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
          ∀ᶠ n in Filter.atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
            ∃ u v : ℚ, uLo ≤ u ∧ u ≤ uHi ∧ vLo ≤ v ∧ v ≤ vHi ∧
              |D κ n slope h| ≤
                C_κ * κ ^ L +
                C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2 - ε_s) * n)) +
                C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3 - ε_s) * n)) +
                C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 - ε_s) * n)) +
                C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 - ε_s) * n))) :
    VanishesUniformly (F := F) D := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq1
  obtain ⟨L, C_κ, κ₀, hL1, hCκ, hκ₀, hB⟩ := henv (ε_s := (δ : ℝ) / 8) (by positivity)
  intro ε hε
  let κ₁ : ℝ := min (min κ₀ 1) (ε / (2 * (C_κ + 1)))
  have hκ₁_pos : 0 < κ₁ := lt_min (lt_min hκ₀ zero_lt_one) (by positivity)
  refine ⟨κ₁, hκ₁_pos, fun κ hκpos hκle => ?_⟩
  have hκ_le0 : κ ≤ κ₀ := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_le1 : κ ≤ 1 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_eps : κ ≤ ε / (2 * (C_κ + 1)) := hκle.trans (min_le_right _ _)
  have htail : C_κ * κ ^ L ≤ ε / 2 := by
    have hpow : κ ^ L ≤ κ := by
      calc κ ^ L ≤ κ ^ 1 := pow_le_pow_of_le_one hκpos.le hκ_le1 hL1
        _ = κ := pow_one κ
    have h1 : C_κ * κ ≤ (C_κ + 1) * (ε / (2 * (C_κ + 1))) :=
      mul_le_mul (by linarith) hκ_eps hκpos.le (by linarith)
    have h2 : (C_κ + 1) * (ε / (2 * (C_κ + 1))) = ε / 2 := by field_simp [show C_κ + 1 ≠ 0 by linarith]
    calc C_κ * κ ^ L ≤ C_κ * κ := mul_le_mul_of_nonneg_left hpow hCκ
      _ ≤ ε / 2 := h1.trans_eq h2
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, hev⟩ := hB κ hκpos hκ_le0
  let Ctot : ℝ := C₁ + C₂ + C₃ + C₄ + 1
  have hCtot : 0 < Ctot := by linarith
  let N₀ : ℕ := Nat.ceil (8 * Real.log (2 * Ctot / ε) / ((δ : ℝ) * Real.log (Fintype.card F : ℝ)))
  filter_upwards [hev, Filter.eventually_ge_atTop N₀] with n hn hnN slope h hadm
  obtain ⟨u, v, hu1, hu2, hv1, hv2, hDle⟩ := hn slope h hadm
  obtain ⟨m1, m2, m3, m4⟩ := hRect u v hu1 hu2 hv1 hv2
  have hm1 : (δ : ℝ) ≤ 2 * (v : ℝ) + 3 * (u : ℝ) - 2 := by exact_mod_cast m1
  have hm2 : (δ : ℝ) ≤ 4 * (v : ℝ) + 3 * (u : ℝ) - 3 := by exact_mod_cast m2
  have hm3 : (δ : ℝ) ≤ 9 * (v : ℝ) + 2 * (u : ℝ) - 5 := by exact_mod_cast m3
  have hm4 : (δ : ℝ) ≤ 1 - 3 * (v : ℝ) + 2 * (u : ℝ) := by exact_mod_cast m4
  have hexp_le : (Fintype.card F : ℝ) ^ (-((δ : ℝ) / 8 * (n : ℝ))) ≤ ε / (2 * Ctot) := by
    have hnR : 8 * Real.log (2 * Ctot / ε) / ((δ : ℝ) * Real.log (Fintype.card F : ℝ)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hnN)
    have hmul : Real.log (2 * Ctot / ε) ≤ (δ : ℝ) / 8 * (n : ℝ) * Real.log (Fintype.card F : ℝ) := by
      have hdpos : 0 < (δ : ℝ) * Real.log (Fintype.card F : ℝ) := mul_pos hδR hlogq
      have := (div_le_iff₀ hdpos).mp hnR; linarith
    have he := Real.exp_le_exp.mpr (neg_le_neg hmul)
    rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)] at he
    have hrp : (Fintype.card F : ℝ) ^ (-((δ : ℝ) / 8 * (n : ℝ))) =
        Real.exp (-((δ : ℝ) / 8 * (n : ℝ) * Real.log (Fintype.card F : ℝ))) := by
      rw [Real.rpow_def_of_pos hq0]; congr 1; ring
    exact hrp.le.trans he
  have hterm : ∀ {M : ℝ}, (δ : ℝ) / 8 ≤ M →
      (Fintype.card F : ℝ) ^ (-(M * (n : ℝ))) ≤ ε / (2 * Ctot) := fun {M} hM =>
    (Real.rpow_le_rpow_of_exponent_le hq1.le
      (neg_le_neg (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg n)))).trans hexp_le
  have hsum :
      C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2 - (δ : ℝ) / 8) * n)) +
      C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3 - (δ : ℝ) / 8) * n)) +
      C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 - (δ : ℝ) / 8) * n)) +
      C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 - (δ : ℝ) / 8) * n)) ≤
        ε / 2 := by
    have t1 := mul_le_mul_of_nonneg_left (hterm (by linarith : (δ : ℝ) / 8 ≤ 2 * (v : ℝ) + 3 * (u : ℝ) - 2 - (δ : ℝ) / 8)) hC₁
    have t2 := mul_le_mul_of_nonneg_left (hterm (by linarith : (δ : ℝ) / 8 ≤ 4 * (v : ℝ) + 3 * (u : ℝ) - 3 - (δ : ℝ) / 8)) hC₂
    have t3 := mul_le_mul_of_nonneg_left (hterm (by linarith : (δ : ℝ) / 8 ≤ (9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 - (δ : ℝ) / 8)) hC₃
    have t4 := mul_le_mul_of_nonneg_left (hterm (by linarith : (δ : ℝ) / 8 ≤ (1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 - (δ : ℝ) / 8)) hC₄
    have hfin : (C₁ + C₂ + C₃ + C₄) * (ε / (2 * Ctot)) ≤ ε / 2 := by
      have hle : C₁ + C₂ + C₃ + C₄ ≤ Ctot := by dsimp only [Ctot]; linarith
      calc (C₁ + C₂ + C₃ + C₄) * (ε / (2 * Ctot))
          ≤ Ctot * (ε / (2 * Ctot)) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ε / 2 := by field_simp [hCtot.ne']
    linarith
  linarith

/-- **Small-cutoff bridge for Proposition 2.6 (Lemma 2.1(1) Block-Sieve Replacement)**:
unlike the pre-existing `Prop26BlockSieveBridge F`, this quantifies `∃ κ₀ > 0, ∀ κ ∈ (0, κ₀]`
and carries the true `O_L(κ^L)` block-sieve tail and `q^{ε_s n}` subexponential slack.
Both endpoint pairs are ordered before requesting a point of the rectangle.
It receives our unconditional Lemma 2.5(2) strong reflection bound
`lemma25_strong_reflection_bound_unconditional`. -/
structure Prop26HonestBlockSieveBridge (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  honest_four_margin_envelope :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      uLo ≤ uHi → vLo ≤ vHi → 0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ {a R₀ H τ : ℕ}, 0 < H → H ≤ a → 0 < τ → τ ≤ min a (2 * H) →
          max R₀ (max (3 * a + H - R₀) (2 * a)) + τ ≤ 2 * (a + H) →
          ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (α : M F a → ℂ) {B_α : ℝ}, 0 ≤ B_α →
          (∀ A : M F a, ‖α A‖ ≤ B_α) →
          reflectionKernelAtZero (R₀ := R₀) H ψ α ≤
            B_α ^ 4 * C * (Fintype.card F : ℝ) ^ (ε * ((a + H : ℕ) : ℝ)) *
              (Fintype.card F : ℝ) ^ (-(τ : ℤ))) →
      ∀ {ε_s : ℝ}, 0 < ε_s → ∃ (L : ℕ) (C_κ κ₀ : ℝ), 1 ≤ L ∧ 0 ≤ C_κ ∧ 0 < κ₀ ∧
        ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
          ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
            ∀ᶠ n in Filter.atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
              ∃ u v : ℚ, uLo ≤ u ∧ u ≤ uHi ∧ vLo ≤ v ∧ v ≤ vHi ∧
                |directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f)| ≤
                  C_κ * κ ^ L +
                  C₁ * (Fintype.card F : ℝ) ^ (-((2 * (v : ℝ) + 3 * (u : ℝ) - 2 - ε_s) * n)) +
                  C₂ * (Fintype.card F : ℝ) ^ (-((4 * (v : ℝ) + 3 * (u : ℝ) - 3 - ε_s) * n)) +
                  C₃ * (Fintype.card F : ℝ) ^ (-(((9 * (v : ℝ) + 2 * (u : ℝ) - 5) / 4 - ε_s) * n)) +
                  C₄ * (Fintype.card F : ℝ) ^ (-(((1 - 3 * (v : ℝ) + 2 * (u : ℝ)) / 2 - ε_s) * n))

/-- **Field #12 (`ConcreteChar3ReducedClosureCore.concrete_prop26_reflection`)** closed from the
UNCONDITIONAL `lemma25_strong_reflection_bound_unconditional` and `Prop26HonestBlockSieveBridge F`. -/
theorem concrete_prop26_reflection_of_block_sieve (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (hSieve : Prop26HonestBlockSieveBridge F) :
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        ReflectionMargins u v δ δ δ δ) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n J g) (ZRawType n I f)) := by
  intro uLo uHi vLo vHi δ I J f g hδ hI hJ hf hg hRect
  refine reflection_of_ordered_support hI hJ fun hu hv => ?_
  refine prop26_vanishesUniformly_of_honest_envelope hδ hRect _ ?_
  intro ε_s hε_s
  exact hSieve.honest_four_margin_envelope uLo uHi vLo vHi δ I J f g
    hu hv hδ hI hJ hf hg hRect
    (fun {ε} hε => lemma25_strong_reflection_bound_unconditional hε) hε_s

end Prop26ClosureFinal

/-! ## Section 3: Field #11 (`char3_min_prime_deletion`) — Corollary 2.3(1) Peeling -/

section Field11MinPrimePeeling

/-!
### Remark on Pure Algebraic Peeling Obstructions

By the already-proved theorems `Char3UnsignedClosure.minDeleted1a_not_in_peeling_span` and
`Char3UnsignedClosure.minDeleted1b_not_in_peeling_span`, neither `minDeleted1aType` nor
`minDeleted1bType` lies in the linear span of the four unsigned marks together with `[0, d]`-supported
`ZRaw` marks (`d₁ = 61/200`, `d₂ = 41/162`). Hence Field #11 cannot be deduced purely algebraically
from `concrete_prop33_single_row`; it genuinely requires the minimal-prime cofactor peeling of
Corollary 2.3(1) (`main.tex` lines 509–540).

Also note an exact numerical sharpening over `main.tex` eq. (2.11):
- For Subrange 1a (`d₁ = 61/200`, `u ∈ (0, 17/50]`), `d₁ + 2u ≤ 197/200 = 1 - 3/200`. While the
  sufficient condition `d₁ < (1 + u) / 4` of `main.tex` eq. (2.11) fails for small `u` (since
  `61/200 = 0.305 > 0.25`), the actual Proposition 3.3 margins `2 - 5 max(u, v) + min(u, v) ≥ 39/100`
  and `1 - u - v ≥ 39/100` hold for ALL `0 ≤ u ≤ v ≤ 61/200`!
- For Subrange 1b (`d₂ = 41/162`, `u ∈ (17/50, 10/27]`), `d₂ + 2u ≤ 161/162 = 1 - 1/162`, and the
  `v > u` branch is completely EMPTY because `41/162 < 17/50`.
-/

/-- Unconditional Subrange 1a Corollary 2.3(1) & Prop 3.3 parameter verification. -/
theorem minDeleted1a_cor23_params {u v : ℚ}
    (hu0 : 0 ≤ u) (huHi : u ≤ 17 / 50) (_hv0 : 0 ≤ v) (hvHi : v ≤ 61 / 200) :
    ((61 / 200 : ℚ) + 2 * u ≤ 1 - 3 / 200) ∧
    (u ≤ v → (39 / 100 : ℚ) ≤ 2 - 5 * max u v + min u v ∧ (39 / 100 : ℚ) ≤ 1 - u - v) ∧
    (v ≤ u → (3 / 200 : ℚ) ≤ 1 - 2 * u - v) := by
  refine ⟨by linarith, fun huv => ?_, fun hvu => by linarith⟩
  rw [max_eq_right huv, min_eq_left huv]
  exact ⟨by linarith, by linarith⟩

/-- Unconditional Subrange 1b Corollary 2.3(1) parameter verification (`v > u` is empty!). -/
theorem minDeleted1b_cor23_params {u v : ℚ}
    (huLo : 17 / 50 ≤ u) (huHi : u ≤ 10 / 27) (hvHi : v ≤ 41 / 162) :
    ((41 / 162 : ℚ) + 2 * u ≤ 1 - 1 / 162) ∧
    ¬ (u < v) ∧
    ((1 / 162 : ℚ) ≤ 1 - 2 * u - v) :=
  ⟨by linarith, by linarith, by linarith⟩

/-- Quantitative `κ^3 / δ^5` decay of `|modelMeasure κ n (ZRawType n I f)|` for `uHi ≤ 1 - δ`,
beating `modelMeasure_abs_tagWeight_le`'s `20 / κ^2` bound! -/
theorem abs_modelMeasure_ZRawType_le_cube {uLo uHi δ : ℚ} (hδ : 0 < δ) (huHi : uHi ≤ 1 - δ)
    (I : Set ℝ) (f : ℝ → ℝ)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) (hf : ∀ t ∈ I, |f t| ≤ 1)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ_d24 : κ ≤ (δ : ℝ) / 24) (hκ_half : κ ≤ 1 / 2)
    {n : ℕ} (hn4 : 4 ≤ n) (hn_ge : 4 / κ ≤ (n : ℝ)) :
    |modelMeasure κ n (ZRawType n I f)| ≤ 8192 * κ ^ 3 / (δ : ℝ) ^ 5 := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have huHiR : (uHi : ℝ) ≤ 1 - (δ : ℝ) := by exact_mod_cast huHi
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hκn_ge4 : 4 ≤ κ * (n : ℝ) := by have := (div_le_iff₀ hκ0).mp hn_ge; linarith
  have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) :=
    roughCutoff_eq_floor (by linarith) hn_pos
  set y := roughCutoff κ n
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
  have hy_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
  have hy1 : 1 ≤ y := by
    have h4 : (3 : ℝ) < (y : ℝ) := by linarith
    have : 3 ≤ y := by exact_mod_cast h4.le
    omega
  let k : ℕ := Nat.floor ((δ : ℝ) / (2 * κ)) - 2
  have hfl_ge12 : 12 ≤ Nat.floor ((δ : ℝ) / (2 * κ)) := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  have hk_ge10 : 10 ≤ k := by dsimp only [k]; omega
  have hk_le : (k : ℝ) ≤ (δ : ℝ) / (2 * κ) - 2 := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : 2 ≤ Nat.floor ((δ : ℝ) / (2 * κ)))]
    have := Nat.floor_le (show 0 ≤ (δ : ℝ) / (2 * κ) by positivity)
    push_cast; linarith
  have hk_ge : (δ : ℝ) / (4 * κ) ≤ (k : ℝ) := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : 2 ≤ Nat.floor ((δ : ℝ) / (2 * κ)))]
    have hlt := Nat.sub_one_lt_floor ((δ : ℝ) / (2 * κ))
    have h3 : (3 : ℝ) ≤ (δ : ℝ) / (4 * κ) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hsplit : (δ : ℝ) / (2 * κ) = (δ : ℝ) / (4 * κ) + (δ : ℝ) / (4 * κ) := by field_simp; ring
    push_cast; linarith
  have hfac_ge4 : ((δ : ℝ) / (8 * κ)) ^ 4 ≤ (Nat.factorial k : ℝ) := by
    have hnat : k * (k - 1) * (k - 2) * (k - 3) ≤ Nat.factorial k := by
      have h1 : Nat.factorial k = k * Nat.factorial (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]; rw [Nat.sub_add_cancel (by omega)]
      have h2 : Nat.factorial (k - 1) = (k - 1) * Nat.factorial (k - 2) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]; rw [show k - 2 + 1 = k - 1 by omega]
      have h3 : Nat.factorial (k - 2) = (k - 2) * Nat.factorial (k - 3) := by
        conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, Nat.factorial_succ]; rw [show k - 3 + 1 = k - 2 by omega]
      have h4 : Nat.factorial (k - 3) = (k - 3) * Nat.factorial (k - 4) := by
        conv_lhs => rw [show k - 3 = (k - 4) + 1 by omega, Nat.factorial_succ]; rw [show k - 4 + 1 = k - 3 by omega]
      have hpos : 1 ≤ Nat.factorial (k - 4) := Nat.factorial_pos _
      rw [h1, h2, h3, h4]
      calc k * ((k - 1) * ((k - 2) * ((k - 3) * Nat.factorial (k - 4))))
          = k * (k - 1) * (k - 2) * (k - 3) * Nat.factorial (k - 4) := by ring
        _ ≥ k * (k - 1) * (k - 2) * (k - 3) * 1 := Nat.mul_le_mul_left _ hpos
        _ = _ := mul_one _
    have hhalf : (k : ℝ) / 2 ≤ ((k - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ k)]
      have hkR : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge10
      push_cast; linarith
    have hk_half : (δ : ℝ) / (8 * κ) ≤ ((k - 3 : ℕ) : ℝ) := by
      have : ((δ : ℝ) / (4 * κ)) / 2 = (δ : ℝ) / (8 * κ) := by ring
      linarith
    have h4le : ((k - 3 : ℕ) : ℝ) ^ 4 ≤ (Nat.factorial k : ℝ) := by
      have hc : (k - 3) ^ 4 ≤ k * (k - 1) * (k - 2) * (k - 3) := by
        calc (k - 3) ^ 4 = (k - 3) * (k - 3) * (k - 3) * (k - 3) := by ring
          _ ≤ k * (k - 1) * (k - 2) * (k - 3) := by gcongr <;> omega
      exact_mod_cast hc.trans hnat
    exact (pow_le_pow_left₀ (by positivity) hk_half 4).trans h4le
  rw [modelMeasure_ZRawType_eq_cauchy_product]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hterm : ∀ d ∈ Finset.range (n + 1),
      |(if (d : ℝ) / (n : ℝ) ∈ I then f ((d : ℝ) / (n : ℝ)) else 0) *
          roughPartMass y d * signedRoughPartMass y (n - d)| ≤
        roughPartMass y d / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ)) := by
    intro d hd
    have hd_le : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    by_cases hmem : (d : ℝ) / (n : ℝ) ∈ I
    · rw [ite_eq_left hmem, abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ roughPartMass y d from partMass_nonneg _ d)]
      have hdn : (δ : ℝ) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
        have h1 : (d : ℝ) ≤ (1 - (δ : ℝ)) * (n : ℝ) := (div_le_iff₀ hnR).mp ((hI _ hmem).2.trans huHiR)
        rw [Nat.cast_sub hd_le]; nlinarith
      have hl_ge1 : 1 ≤ n - d := by
        have : (0 : ℝ) < ((n - d : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hδR hnR) hdn
        exact_mod_cast this
      have hky_le : k * y + y + 1 ≤ n - d := by
        have hR : ((k * y + y + 1 : ℕ) : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
          push_cast
          have h1 : ((k : ℝ) + 1) * (y : ℝ) ≤ ((δ : ℝ) / (2 * κ) - 1) * (κ * (n : ℝ)) :=
            mul_le_mul (by linarith) hy_le (Nat.cast_nonneg y) (by
              have : (1 : ℝ) ≤ (δ : ℝ) / (2 * κ) := by rw [le_div_iff₀ (by positivity)]; linarith
              linarith)
          have h2 : ((δ : ℝ) / (2 * κ) - 1) * (κ * (n : ℝ)) = ((δ : ℝ) / 2 - κ) * (n : ℝ) := by
            field_simp [hκ0.ne']
          have h3 : (1 : ℝ) ≤ ((δ : ℝ) / 2) * (n : ℝ) := by nlinarith
          nlinarith
        exact_mod_cast hR
      have hS := (abs_signedRoughPartMass_le hy1 hl_ge1 hky_le).trans
        (div_le_div_of_nonneg_left zero_le_one (mul_pos (mul_pos hδR hnR) hfacpos)
          (mul_le_mul_of_nonneg_right hdn hfacpos.le))
      have hf1 := hf _ hmem
      have hP0 : 0 ≤ roughPartMass y d := partMass_nonneg _ d
      calc |f ((d : ℝ) / (n : ℝ))| * roughPartMass y d * |signedRoughPartMass y (n - d)|
          ≤ 1 * roughPartMass y d * (1 / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ))) := by gcongr
        _ = roughPartMass y d / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ)) := by ring
    · rw [ite_eq_right hmem, zero_mul, zero_mul, abs_zero]
      have : 0 ≤ roughPartMass y d := partMass_nonneg _ d; positivity
  have hsum_P := sum_roughPartMass_le y n
  have hP_le : 1 + (n : ℝ) / ((y : ℝ) + 1) ≤ 2 / κ := by
    have hdiv : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by rw [div_le_div_iff₀ (by positivity) hκ0]; nlinarith
    have h1 : (1 : ℝ) ≤ 1 / κ := by rw [le_div_iff₀ hκ0]; linarith
    linarith [show 1 / κ + 1 / κ = 2 / κ by ring]
  rw [abs_mul, abs_of_pos hnR]
  calc (n : ℝ) * |∑ d ∈ Finset.range (n + 1), _|
      ≤ (n : ℝ) * ∑ d ∈ Finset.range (n + 1),
          roughPartMass y d / (((δ : ℝ) * (n : ℝ)) * (Nat.factorial k : ℝ)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) hnR.le
    _ = (∑ d ∈ Finset.range (n + 1), roughPartMass y d) / ((δ : ℝ) * (Nat.factorial k : ℝ)) := by
        rw [← Finset.sum_div]; field_simp [hnR.ne', hδR.ne', hfacpos.ne']
    _ ≤ (2 / κ) / ((δ : ℝ) * ((δ : ℝ) / (8 * κ)) ^ 4) :=
        div_le_div₀ (by positivity) (hsum_P.trans hP_le) (by positivity)
          (mul_le_mul_of_nonneg_left hfac_ge4 hδR.le)
    _ = 8192 * κ ^ 3 / (δ : ℝ) ^ 5 := by
        field_simp [hκ0.ne', hδR.ne']; ring

/-- **Unconditional Uniform Vanishing of the `modelMeasure` Comparison Term for BOTH
`(.minDeleted1a, .signedZL1a)` and `(.minDeleted1b, .signedZL1b)`**. -/
theorem modelMeasure_minDeleted_pair_vanishes (F : Type*) [Field F] [Fintype F] :
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (minDeleted1aType n) * modelMeasure κ n (char3ZL1aType n)) ∧
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (minDeleted1bType n) * modelMeasure κ n (char3ZL1bType n)) := by
  have hgen : ∀ (tag : ConcreteChar3MarkTag) {uLo uHi δ : ℚ} (hδ : 0 < δ) (huHi : uHi ≤ 1 - δ)
      (I : Set ℝ) (f : ℝ → ℝ),
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) → (∀ t ∈ I, |f t| ≤ 1) →
      VanishesUniformly (F := F) (fun κ n _ _ =>
        modelMeasure κ n (tagWeight n tag) * modelMeasure κ n (ZRawType n I f)) := by
    intro tag uLo uHi δ hδ huHi I f hI hf ε hε
    have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    let κ₀ : ℝ := min (min (1 / 2) ((δ : ℝ) / 24)) (ε * (δ : ℝ) ^ 5 / 163840)
    have hκ₀ : 0 < κ₀ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
    refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
    have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hκ_d24 : κ ≤ (δ : ℝ) / 24 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hκ_eps : κ ≤ ε * (δ : ℝ) ^ 5 / 163840 := hκle.trans (min_le_right _ _)
    filter_upwards [Filter.eventually_ge_atTop (max 4 (Nat.ceil (4 / κ)))] with n hn _ _ _
    have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
    have hn_ge : 4 / κ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have htag : |modelMeasure κ n (tagWeight n tag)| ≤ 20 / κ ^ 2 := by
      have h1 : |modelMeasure κ n (tagWeight n tag)| ≤ modelMeasure κ n (fun m => |tagWeight n tag m|) := by
        unfold modelMeasure
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        have hlw : 0 ≤ lambdaWeight n m :=
          mul_nonneg (Nat.cast_nonneg n) (Finset.prod_nonneg fun _ _ =>
            inv_nonneg.mpr (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
        rw [abs_mul, abs_of_nonneg hlw]
      exact h1.trans (modelMeasure_abs_tagWeight_le hκpos (by linarith) (by omega) tag)
    have hZ := abs_modelMeasure_ZRawType_le_cube hδ huHi I f hI hf hκpos hκ_d24 hκ_half hn4 hn_ge
    rw [abs_mul]
    calc |modelMeasure κ n (tagWeight n tag)| * |modelMeasure κ n (ZRawType n I f)|
        ≤ (20 / κ ^ 2) * (8192 * κ ^ 3 / (δ : ℝ) ^ 5) :=
          mul_le_mul htag hZ (abs_nonneg _) (by positivity)
      _ = 163840 * κ / (δ : ℝ) ^ 5 := by field_simp [hκpos.ne', hδR.ne']; ring
      _ ≤ ε := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (δ : ℝ) ^ 5)).mpr
            (by linarith [show 163840 * (ε * (δ : ℝ) ^ 5 / 163840) = ε * (δ : ℝ) ^ 5 by ring] :
              163840 * κ ≤ ε * (δ : ℝ) ^ 5)
          exact this
  have hcongr : ∀ {f g : ℝ → ℕ → Fˣ → F[X] → ℝ}, (∀ κ n s h, f κ n s h = g κ n s h) →
      VanishesUniformly (F := F) g → VanishesUniformly (F := F) f := by
    intro f g heq hg ε hε
    obtain ⟨κ₀, hκ₀, hb⟩ := hg ε hε
    exact ⟨κ₀, hκ₀, fun κ h1 h2 => (hb κ h1 h2).mono fun n hn s h ha => by rw [heq]; exact hn s h ha⟩
  constructor
  · have h := hgen .minDeleted1a (uLo := 0) (uHi := 17 / 50) (δ := 33 / 50) (by norm_num) (by norm_num)
      (Set.Ioc 0 (17 / 50)) id (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
      (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
    exact hcongr (fun κ n _ _ => by rw [char3ZL1aType_eq_ZRawType]; rfl) h
  · have h := hgen .minDeleted1b (uLo := 17 / 50) (uHi := 10 / 27) (δ := 17 / 27) (by norm_num) (by norm_num)
      (Set.Ioc (17 / 50) (10 / 27)) id (fun t ht => by norm_num; exact ⟨ht.1.le, ht.2⟩)
      (fun t ht => by rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2])
    exact hcongr (fun κ n _ _ => by rw [char3ZL1bType_eq_ZRawType]; rfl) h

/-- **Exact Minimal-Prime Cofactor Tie-Splitting** (`main.tex` line 531):
for any `X ∈ Rough F n y` with `minFactorSet X` nonempty (where all primes in `minFactorSet X`
share the minimal degree `v`), splitting `f (factorDegreeType X)` equally across `E ∈ minFactorSet X`
produces a weight `b(v, X / E)` independent of `E` and `Y`! -/
theorem minPrime_cofactor_tie_split {F : Type*} [Field F] {n y : ℕ}
    (f : Multiset ℕ → ℝ) {X : F[X]} (hX : X ∈ Rough F n y)
    (hmin_ne : ∃ d ∈ (AsymmetricRough.factorSet X).image Polynomial.natDegree, True) :
    let dmin := ((AsymmetricRough.factorSet X).image Polynomial.natDegree).min'
      (let ⟨d, hd, _⟩ := hmin_ne; ⟨d, hd⟩)
    let minF := (AsymmetricRough.factorSet X).filter (fun p => p.natDegree = dmin)
    0 < minF.card ∧
    (∀ E ∈ minF, E.Monic ∧ Irreducible E ∧ E ∣ X ∧ E.natDegree = dmin ∧
      AsymmetricRough.factorDegreeType X = dmin ::ₘ AsymmetricRough.factorDegreeType (X / E)) ∧
    f (AsymmetricRough.factorDegreeType X) =
      ∑ E ∈ minF, ((minF.card : ℝ)⁻¹ * f (dmin ::ₘ AsymmetricRough.factorDegreeType (X / E))) := by
  classical
  dsimp only
  obtain ⟨d₀, hd₀, _⟩ := hmin_ne
  set dmin := ((AsymmetricRough.factorSet X).image Polynomial.natDegree).min' ⟨d₀, hd₀⟩
  set minF := (AsymmetricRough.factorSet X).filter (fun p => p.natDegree = dmin)
  have hne : minF.Nonempty := by
    have hm : dmin ∈ (AsymmetricRough.factorSet X).image Polynomial.natDegree := Finset.min'_mem _ _
    obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp hm
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpd⟩⟩
  have hpos : 0 < minF.card := Finset.card_pos.mpr hne
  have hprop : ∀ E ∈ minF, E.Monic ∧ Irreducible E ∧ E ∣ X ∧ E.natDegree = dmin ∧
      AsymmetricRough.factorDegreeType X = dmin ::ₘ AsymmetricRough.factorDegreeType (X / E) := by
    intro E hE
    obtain ⟨hEmem, hEd⟩ := Finset.mem_filter.mp hE
    obtain ⟨hEi, hEm, hEX⟩ := (AsymmetricRough.mem_factorSet hX.1.1.ne_zero).mp hEmem
    refine ⟨hEm, hEi, hEX, hEd, ?_⟩
    have hmul : E * (X / E) = X := EuclideanDomain.mul_div_cancel' hEm.ne_zero hEX
    have hQm : (X / E).Monic := hEm.of_mul_monic_left (hmul.symm ▸ hX.1.1)
    unfold AsymmetricRough.factorDegreeType
    conv_lhs => rw [← hmul]
    rw [normalizedFactors_mul hEm.ne_zero hQm.ne_zero, normalizedFactors_irreducible hEi,
      hEm.normalize_eq_self, Multiset.singleton_add, Multiset.map_cons, hEd]
  refine ⟨hpos, hprop, ?_⟩
  have hsum : (∑ E ∈ minF, ((minF.card : ℝ)⁻¹ * f (dmin ::ₘ AsymmetricRough.factorDegreeType (X / E)))) =
      ∑ _E ∈ minF, ((minF.card : ℝ)⁻¹ * f (AsymmetricRough.factorDegreeType X)) :=
    Finset.sum_congr rfl fun E hE => by rw [(hprop E hE).2.2.2.2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]

/-- **Exact Two-Copy Cauchy–Schwarz Eliminating Arbitrary Cofactor Weight `b(A)`** (`main.tex` line 534). -/
theorem two_copy_cauchy_schwarz {α β : Type*} (S : Finset α) (T : α → Finset β)
    (b : α → ℝ) (w : α → β → ℝ) :
    (∑ A ∈ S, b A * ∑ p ∈ T A, w A p) ^ 2 ≤
      (∑ A ∈ S, b A ^ 2) * ∑ A ∈ S, ∑ p₁ ∈ T A, ∑ p₂ ∈ T A, w A p₁ * w A p₂ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S b (fun A => ∑ p ∈ T A, w A p)
  refine hcs.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [sq, Finset.sum_mul_sum]

/-- **Exact Two-Copy Off-Diagonal Affine Parametrization & Common-Divisor Constraint**
(`main.tex` lines 535–536):
For `E₁ * A + J₁ * C₁ = F₀` and `E₂ * A + J₂ * C₂ = F₀`:
1. Any common divisor `L ∣ J₁` and `L ∣ J₂` satisfies `L ∣ (E₁ - E₂) * A`, hence `L ∣ E₁ - E₂` whenever
   `IsCoprime L A`!
2. Elimination identity: `E₁ * J₂ * C₂ - E₂ * J₁ * C₁ = F₀ * (E₁ - E₂)`.
3. When `IsCoprime J₁ J₂`, any two solutions `(A, C₁, C₂)` and `(A₀, C₁₀, C₂₀)` satisfy
   `A = A₀ + J₁ * J₂ * x`, `C₁ = C₁₀ - E₁ * J₂ * x`, `C₂ = C₂₀ - E₂ * J₁ * x` for a unique `x : F[X]`! -/
theorem off_diagonal_affine_param {F : Type*} [Field F]
    {E₁ E₂ J₁ J₂ F₀ A C₁ C₂ A₀ C₁₀ C₂₀ : F[X]}
    (h1 : E₁ * A + J₁ * C₁ = F₀) (h2 : E₂ * A + J₂ * C₂ = F₀)
    (h1₀ : E₁ * A₀ + J₁ * C₁₀ = F₀) (h2₀ : E₂ * A₀ + J₂ * C₂₀ = F₀) :
    (∀ L : F[X], L ∣ J₁ → L ∣ J₂ → L ∣ (E₁ - E₂) * A ∧ (IsCoprime L A → L ∣ E₁ - E₂)) ∧
    (E₁ * J₂ * C₂ - E₂ * J₁ * C₁ = F₀ * (E₁ - E₂)) ∧
    (J₁ ≠ 0 → J₂ ≠ 0 → IsCoprime J₁ J₂ → IsCoprime J₁ E₁ → IsCoprime J₂ E₂ →
      ∃! x : F[X],
        A = A₀ + J₁ * J₂ * x ∧ C₁ = C₁₀ - E₁ * J₂ * x ∧ C₂ = C₂₀ - E₂ * J₁ * x) := by
  refine ⟨fun L hL1 hL2 => ?_, by linear_combination E₁ * h2 - E₂ * h1, fun hJ1 hJ2 hcop hcop1 hcop2 => ?_⟩
  · have hd : L ∣ (E₁ - E₂) * A := by
      have heq : (E₁ - E₂) * A = J₂ * C₂ - J₁ * C₁ := by linear_combination h1 - h2
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_left hL2 _) (dvd_mul_of_dvd_left hL1 _)
    exact ⟨hd, fun hLA => hLA.dvd_of_dvd_mul_right hd⟩
  · have hJ1d : J₁ ∣ A - A₀ := hcop1.dvd_of_dvd_mul_left ⟨C₁₀ - C₁, by linear_combination h1 - h1₀⟩
    have hJ2d : J₂ ∣ A - A₀ := hcop2.dvd_of_dvd_mul_left ⟨C₂₀ - C₂, by linear_combination h2 - h2₀⟩
    obtain ⟨x, hx⟩ := hcop.mul_dvd hJ1d hJ2d
    refine ⟨x, ⟨by linear_combination hx, ?_, ?_⟩, fun y hy => ?_⟩
    · exact mul_left_cancel₀ hJ1 (by linear_combination h1 - h1₀ - E₁ * hx)
    · exact mul_left_cancel₀ hJ2 (by linear_combination h2 - h2₀ - E₂ * hx)
    · exact mul_left_cancel₀ (mul_ne_zero hJ1 hJ2) (by rw [← hx, hy.1]; ring)

/-- **Smooth Cartier-Shift Parameters in Characteristic `3` (`main.tex` line 537)**:
for `0 < δ`, `0 < ε < δ / 96`, and `d + 2u ≤ 1 - δ`:
setting `s = ⌊δ n / 8⌋`, `r = ⌊δ n / 24⌋` (`p = 3`) satisfies `r > u₁ - u₂` and
`1 - u₁ - u₂ - v ≥ δ` whenever `v ≤ d`, `u₂ ≤ u₁ ≤ u`, `u₁ - u₂ ≤ ε n`. -/
theorem char3_cartier_shift_params {δ ε : ℝ} (hδ : 0 < δ) (hε : ε < δ / 96) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let s := Nat.floor (δ * (n : ℝ) / 8)
      let r := Nat.floor (δ * (n : ℝ) / 24)
      ε * (n : ℝ) < (r : ℝ) ∧ 3 * r ≤ s ∧ (s : ℝ) ≤ δ * (n : ℝ) / 8 := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (48 / δ))] with n hn
  have hdn : 48 ≤ δ * (n : ℝ) := by
    have := (Nat.le_ceil (48 / δ)).trans (Nat.cast_le (α := ℝ).mpr hn)
    have := (div_le_iff₀ hδ).mp this; linarith
  have hfl := Nat.sub_one_lt_floor (δ * (n : ℝ) / 24)
  have hfl_le : (Nat.floor (δ * (n : ℝ) / 24) : ℝ) ≤ δ * (n : ℝ) / 24 :=
    Nat.floor_le (by positivity)
  have h3r_le : 3 * Nat.floor (δ * (n : ℝ) / 24) ≤ Nat.floor (δ * (n : ℝ) / 8) := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    push_cast; linarith
  refine ⟨by nlinarith, h3r_le, Nat.floor_le (by positivity)⟩

/-- **Minimal Atomic Bridge for Field #11 (`Char3MinPrimePeelingBridge F`)**:
after our unconditional:
- `minDeleted1a_not_in_peeling_span` / `minDeleted1b_not_in_peeling_span` (obstructions),
- `minDeleted1a_cor23_params` / `minDeleted1b_cor23_params` (`v > u` EMPTY for 1b!),
- `modelMeasure_minDeleted_pair_vanishes` (BOTH 1a and 1b comparison terms unconditionally `o*(1)`),
- `minPrime_cofactor_tie_split` + `two_copy_cauchy_schwarz` + `off_diagonal_affine_param` +
  `char3_cartier_shift_params`,
this structure isolates ONLY:
1. the `v > u` cofactor-weighted Prop 3.3 bound for Subrange 1a (given `concrete_prop33_single_row`), and
2. the `v ≤ u` smooth-Cartier-shift + Pellet two-copy off-diagonal bound in characteristic `3`
   (`main.tex` lines 536–538). -/
structure Char3MinPrimePeelingBridge (F : Type*) [Field F] [Fintype F] [CharP F 3] : Prop where
  minDeleted1a_empirical_vanishes :
    (∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
      0 < δ →
      (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
      (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
      (∀ t ∈ I, |f t| ≤ 1) →
      (∀ t ∈ J, |g t| ≤ 1) →
      (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
        0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
      VanishesUniformly (F := F) (fun κ n slope h =>
        directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g))) →
    VanishesUniformly (F := F) (fun κ n slope h =>
      tagDDir F κ n slope h .minDeleted1a .signedZL1a +
        modelMeasure κ n (minDeleted1aType n) * modelMeasure κ n (char3ZL1aType n))
  minDeleted1b_empirical_vanishes :
    VanishesUniformly (F := F) (fun κ n slope h =>
      tagDDir F κ n slope h .minDeleted1b .signedZL1b +
        modelMeasure κ n (minDeleted1bType n) * modelMeasure κ n (char3ZL1bType n))

/-- **Field #11 (`ConcreteChar3ReducedClosureCore.char3_min_prime_deletion`)** closed from
`concrete_prop33_single_row`, our unconditional `modelMeasure_minDeleted_pair_vanishes`, and
`Char3MinPrimePeelingBridge F`. -/
theorem char3_min_prime_deletion_of_bridges (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (hProp33 :
      ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ),
        0 < δ →
        (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) →
        (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) →
        (∀ t ∈ I, |f t| ≤ 1) →
        (∀ t ∈ J, |g t| ≤ 1) →
        (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
          0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) →
        VanishesUniformly (F := F) (fun κ n slope h =>
          directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)))
    (hPeel : Char3MinPrimePeelingBridge F) :
    VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h .minDeleted1a .signedZL1a) ∧
    VanishesUniformly (F := F) (fun κ n slope h => tagDDir F κ n slope h .minDeleted1b .signedZL1b) := by
  obtain ⟨hm1a, hm1b⟩ := modelMeasure_minDeleted_pair_vanishes F
  have hsub : ∀ {a b : ℝ → ℕ → Fˣ → F[X] → ℝ},
      VanishesUniformly (F := F) (fun κ n s h => a κ n s h + b κ n s h) →
      VanishesUniformly (F := F) b → VanishesUniformly (F := F) a := by
    intro a b hab hb ε hε
    obtain ⟨κ₁, hκ₁, e1⟩ := hab (ε / 2) (by linarith)
    obtain ⟨κ₂, hκ₂, e2⟩ := hb (ε / 2) (by linarith)
    refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκpos hκle => ?_⟩
    filter_upwards [e1 κ hκpos (hκle.trans (min_le_left _ _)),
      e2 κ hκpos (hκle.trans (min_le_right _ _))] with n h1 h2 s h hadm
    have := abs_sub (a κ n s h + b κ n s h) (b κ n s h)
    rw [add_sub_cancel_right] at this
    linarith [h1 s h hadm, h2 s h hadm]
  exact ⟨hsub (hPeel.minDeleted1a_empirical_vanishes hProp33) hm1a,
    hsub hPeel.minDeleted1b_empirical_vanishes hm1b⟩

end Field11MinPrimePeeling

end

end OddTwin.Char3Prop26Final

/-! ## Axiom Audits -/

#print axioms OddTwin.Char3Prop26Final.strongReflectionDiffBound_unconditional
#print axioms OddTwin.Char3Prop26Final.lemma25_strong_reflection_bound_unconditional
#print axioms OddTwin.Char3Prop26Final.heath_brown_typeII_strong_dispersion_unconditional
#print axioms OddTwin.Char3Prop26Final.prop26_reflection_degree_params
#print axioms OddTwin.Char3Prop26Final.modelMeasure_ZRaw_pair_vanishes
#print axioms OddTwin.Char3Prop26Final.modelMeasure_char3THigh_ZL1b_vanishes
#print axioms OddTwin.Char3Prop26Final.prop26_analytic_building_blocks
#print axioms OddTwin.Char3Prop26Final.prop26_vanishesUniformly_of_honest_envelope
#print axioms OddTwin.Char3Prop26Final.concrete_prop26_reflection_of_block_sieve
#print axioms OddTwin.Char3Prop26Final.minDeleted1a_cor23_params
#print axioms OddTwin.Char3Prop26Final.minDeleted1b_cor23_params
#print axioms OddTwin.Char3Prop26Final.abs_modelMeasure_ZRawType_le_cube
#print axioms OddTwin.Char3Prop26Final.modelMeasure_minDeleted_pair_vanishes
#print axioms OddTwin.Char3Prop26Final.minPrime_cofactor_tie_split
#print axioms OddTwin.Char3Prop26Final.two_copy_cauchy_schwarz
#print axioms OddTwin.Char3Prop26Final.off_diagonal_affine_param
#print axioms OddTwin.Char3Prop26Final.char3_cartier_shift_params
#print axioms OddTwin.Char3Prop26Final.char3_min_prime_deletion_of_bridges
