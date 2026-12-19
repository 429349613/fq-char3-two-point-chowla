module

public import OddTwin.Track2.SawinDeconvolutionCounting
public import OddTwin.Core.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.GCongr

@[expose] public section

open Polynomial UniqueFactorizationMonoid OddTwin.SawinDivisorChart OddTwin.SawinDeconvolutionCounting
open scoped BigOperators Classical

namespace OddTwin.SawinDeconvolutionBudget

variable {F : Type*} [Field F]

private theorem prime_slot {f : F[X]} (hf : f.Monic) (i : PrimeIndex f) :
    Irreducible i.1 ∧ i.1.Monic := by
  have h := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_toFinset.mp i.2)
  exact ⟨h.1, h.2.1⟩

private theorem pairwise_prime_slot {f : F[X]} (hf : f.Monic)
    {i j : PrimeIndex f} (h : i ≠ j) : IsRelPrime i.1 j.1 := by
  apply (prime_slot hf i).1.isRelPrime_iff_not_dvd.mpr
  exact fun hdiv => h (Subtype.ext (normalizedFactors_eq_of_dvd f i.1
    (Multiset.mem_toFinset.mp i.2) j.1 (Multiset.mem_toFinset.mp j.2) hdiv))

theorem selected_degree_sum_le {f T : F[X]} (hf : f.Monic) (hT : T ≠ 0) :
    (∑ i ∈ supportSelected f T, i.1.natDegree) ≤ T.natDegree := by
  have hdvd : (∏ i ∈ supportSelected f T, i.1) ∣ T :=
    Finset.prod_dvd_of_isRelPrime (fun i _ j _ h => pairwise_prime_slot hf h)
      (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [← Polynomial.natDegree_prod_of_monic (supportSelected f T) (fun i => i.1)
    (fun i _ => (prime_slot hf i).2)]
  exact natDegree_le_of_dvd hdvd hT

variable [Fintype F]

abbrev LowMonic (F : Type*) [Field F] (D : ℕ) :=
  Σ d : Fin (D + 1), OddTwin.M F d.val

theorem low_selected_card_le {f : F[X]} (hf : f.Monic) (T : F[X]) (D : ℕ) :
    ((supportSelected f T).filter fun i => i.1.natDegree ≤ D).card ≤
      Fintype.card (LowMonic F D) := by
  let s := (supportSelected f T).filter (fun i => i.1.natDegree ≤ D)
  let map : s → LowMonic F D := fun i =>
    ⟨⟨i.1.1.natDegree, Nat.lt_succ_of_le (Finset.mem_filter.mp i.2).2⟩,
      ⟨i.1.1, (prime_slot hf i.1).2, rfl⟩⟩
  have hi : Function.Injective map := by
    intro a b hab
    exact Subtype.ext (Subtype.ext
      (congrArg (fun z : LowMonic F D => z.2.1) hab))
  simpa using Fintype.card_le_of_injective map hi

/-- Split the selected short-sieve primes into bounded-degree and higher-degree
slots. The first term depends only on the field and the arbitrary cutoff D. -/
theorem selected_card_le_small_add_degree {f T : F[X]} (hf : f.Monic) (hT : T ≠ 0)
    (D : ℕ) :
    ((supportSelected f T).card : ℝ) ≤ (Fintype.card (LowMonic F D) : ℝ) +
      (T.natDegree : ℝ) / (D + 1 : ℝ) := by
  let s := supportSelected f T
  let lo := s.filter (fun i => i.1.natDegree ≤ D)
  let hi := s.filter (fun i => ¬ i.1.natDegree ≤ D)
  have hcards : lo.card + hi.card = s.card := Finset.card_filter_add_card_filter_not (s := s) _
  have hlow : (lo.card : ℝ) ≤ Fintype.card (LowMonic F D) := by
    exact_mod_cast low_selected_card_le hf T D
  have hh : (D + 1) * hi.card ≤ T.natDegree := by
    calc
      _ = ∑ _i ∈ hi, (D + 1) := by simp [mul_comm]
      _ ≤ ∑ i ∈ hi, i.1.natDegree := Finset.sum_le_sum fun i hi' =>
        Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi').2)
      _ ≤ ∑ i ∈ s, i.1.natDegree := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ _ := selected_degree_sum_le hf hT
  have hhigh : (hi.card : ℝ) ≤ (T.natDegree : ℝ) / (D + 1 : ℝ) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < D + 1)).2
    rw [mul_comm]
    exact_mod_cast hh
  change (s.card : ℝ) ≤ _
  rw [← hcards, Nat.cast_add]
  exact add_le_add hlow hhigh

/-- Uniform subexponential cardinality of the allowed monic divisor charts.
An arbitrary epsilon absorbs high-degree selected primes, and the low-degree
exception contributes only a constant depending on epsilon and the field. -/
theorem log_exponent_box_uniform_subexp (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (f T : F[X]), f.Monic → T ≠ 0 →
       f.natDegree ≤ n → T.natDegree ≤ n →
       Real.log (sieveExponentBox f T).card ≤ ε * (n : ℝ) + A := by
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let C := δ - 1 - Real.log δ
  have hC : 0 ≤ C := by
    dsimp [C]
    linarith [Real.log_le_sub_one_of_pos hδ]
  obtain ⟨D, hD⟩ := exists_nat_gt (C / δ)
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hCD : C / ((D : ℝ) + 1) ≤ δ := by
    apply (div_le_iff₀ hDpos).2
    have hh := (div_lt_iff₀ hδ).mp hD
    nlinarith
  refine ⟨C * Fintype.card (LowMonic F D), by positivity, ?_⟩
  intro n f T hf hT hfn hTn
  have hfnR : (f.natDegree : ℝ) ≤ n := by exact_mod_cast hfn
  have hTnR : (T.natDegree : ℝ) ≤ n := by exact_mod_cast hTn
  calc
    _ ≤ δ * f.natDegree + C * (supportSelected f T).card :=
      log_exponent_box_card_le hf T hδ
    _ ≤ δ * f.natDegree + C *
        (Fintype.card (LowMonic F D) + (T.natDegree : ℝ) / ((D : ℝ) + 1)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (selected_card_le_small_add_degree hf hT D) hC)
    _ = δ * f.natDegree + (C / ((D : ℝ) + 1)) * T.natDegree +
        C * Fintype.card (LowMonic F D) := by ring
    _ ≤ δ * (n : ℝ) + δ * (n : ℝ) + C * Fintype.card (LowMonic F D) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfnR hδ.le)
        (mul_le_mul hCD hTnR (Nat.cast_nonneg _) hδ.le)) le_rfl
    _ = _ := by dsimp [δ]; ring

/-- The actual divisor count admits the uniform q^{epsilon*n} bound used
to absorb short deconvolution tuples in the Sawin application. -/
theorem monic_divisors_subexponential (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (f T : F[X]), f.Monic → T ≠ 0 →
      f.natDegree ≤ n → T.natDegree ≤ n →
      (Nat.card (RestrictedMonicDivisors f T) : ℝ) ≤
        B * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  have hμ : 0 < ε * Real.log q := mul_pos hε (Real.log_pos hq)
  obtain ⟨A, -, hA⟩ := log_exponent_box_uniform_subexp (F := F) _ hμ
  refine ⟨Real.exp A, Real.exp_pos _, ?_⟩
  intro n f T hf hT hfn hTn
  have hc : Nat.card (RestrictedMonicDivisors f T) = (sieveExponentBox f T).card :=
    (card_selected_monic_divisors hf T).trans (card_exponent_box f T).symm
  rw [hc]
  by_cases hbox : (sieveExponentBox f T).card = 0
  · rw [hbox, Nat.cast_zero]
    positivity
  have hpos : (0 : ℝ) < (sieveExponentBox f T).card :=
    Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr hbox)
  calc
    _ = Real.exp (Real.log (sieveExponentBox f T).card) := (Real.exp_log hpos).symm
    _ ≤ Real.exp ((ε * Real.log q) * (n : ℝ) + A) :=
      Real.exp_le_exp.mpr (hA n f T hf hT hfn hTn)
    _ = Real.exp A * q ^ (ε * (n : ℝ)) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hq0, mul_comm _ (Real.exp A)]
      congr 2
      ring

#print axioms selected_degree_sum_le
#print axioms low_selected_card_le
#print axioms selected_card_le_small_add_degree
#print axioms log_exponent_box_uniform_subexp
#print axioms monic_divisors_subexponential

end OddTwin.SawinDeconvolutionBudget
