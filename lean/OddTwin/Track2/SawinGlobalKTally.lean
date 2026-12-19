module

public import OddTwin.Track2.SawinDeconvolutionBudget
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Polynomial UniqueFactorizationMonoid OddTwin.SawinDivisorChart OddTwin.SawinDeconvolutionCounting
open OddTwin.SawinDeconvolutionBudget
open scoped BigOperators Classical

namespace OddTwin.SawinGlobalKTally

variable {F : Type*} [Field F] [Fintype F]

/-- The global exponent budget, not tied to the divisors of one preselected f. -/
noncomputable def budgetVectors (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range (n + 1)).filter fun k => (∑ i, k i) ≤ n

/-- A finite geometric-series count for all nonnegative exponent vectors
of bounded total weight. No asymptotic stars-and-bars theorem is assumed. -/
theorem card_budgetVectors_mul_pow_le (ι : Type*) [Fintype ι] [DecidableEq ι]
    (n : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ((budgetVectors ι n).card : ℝ) * z ^ n ≤ (1 / (1 - z)) ^ Fintype.card ι := by
  let all := Fintype.piFinset fun _ : ι => Finset.range (n + 1)
  let s := budgetVectors ι n
  have hgeom : (∑ j ∈ Finset.range (n + 1), z ^ j) ≤ 1 / (1 - z) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - z), geom_sum_mul_neg]
    linarith [pow_nonneg hz.le (n + 1)]
  calc
    _ = ∑ _k ∈ s, z ^ n := by simp [s, nsmul_eq_mul]
    _ ≤ ∑ k ∈ s, ∏ i, z ^ k i := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hz.le hz1.le (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k ∈ all, ∏ i, z ^ k i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => pow_nonneg hz.le _
    _ = ∏ _i : ι, ∑ j ∈ Finset.range (n + 1), z ^ j :=
      (Finset.prod_univ_sum (fun _ : ι => Finset.range (n + 1)) (fun _ j => z ^ j)).symm
    _ ≤ ∏ _i : ι, (1 / (1 - z)) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz.le _) (fun _ _ => hgeom)
    _ = _ := by simp

/-- This is the actual global long-K index set: there is no fixed dividend.
Its finite members are monic, degree-bounded, and have only prime factors
dividing the prescribed T. -/
abbrev GlobalK (T : F[X]) (n : ℕ) :=
  {K : F[X] // K.Monic ∧ K.natDegree ≤ n ∧ ∀ p ∈ normalizedFactors K, p ∣ T}

noncomputable instance (T : F[X]) (n : ℕ) : Fintype (GlobalK T n) :=
  Fintype.ofInjective
    (fun K : GlobalK T n => (⟨⟨K.1.natDegree, Nat.lt_succ_of_le K.2.2.1⟩,
      ⟨K.1, K.2.1, rfl⟩⟩ : LowMonic F n))
    (fun _ _ h => Subtype.ext (congrArg (fun z : LowMonic F n => z.2.1) h))

omit [Fintype F] in
private theorem factors_subset {T : F[X]} (hT : T.Monic) {n : ℕ} (K : GlobalK T n) :
    (normalizedFactors K.1).toFinset ⊆ (normalizedFactors T).toFinset := by
  intro p hp
  have hp' := Multiset.mem_toFinset.mp hp
  obtain ⟨hp₁, hp₂, -⟩ := (Polynomial.mem_normalizedFactors_iff K.2.1.ne_zero).mp hp'
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hT.ne_zero).mpr
    ⟨hp₁, hp₂, K.2.2.2 p hp'⟩)

theorem global_K_card_le_budget {T : F[X]} (hT : T.Monic) (n : ℕ) :
    Fintype.card (GlobalK T n) ≤ (budgetVectors (PrimeIndex T) n).card := by
  let k (K : GlobalK T n) (i : PrimeIndex T) := (normalizedFactors K.1).count i.1
  have hsum (K : GlobalK T n) : (∑ i : PrimeIndex T, k K i) ≤ n := by
    unfold k
    rw [Finset.sum_coe_sort (normalizedFactors T).toFinset
      (fun p : F[X] => (normalizedFactors K.1).count p)]
    rw [Multiset.sum_count_eq_card
      (fun p hp => factors_subset hT K (Multiset.mem_toFinset.mpr hp))]
    exact (multiset_length_le_degree K.2.1).trans K.2.2.1
  let map : GlobalK T n → budgetVectors (PrimeIndex T) n := fun K => by
    refine ⟨k K, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hsum K⟩⟩
    intro i
    apply Finset.mem_range.mpr
    have h := Finset.single_le_sum (f := k K) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (h.trans (hsum K))
  have hmap : Function.Injective map := by
    intro K L h
    have hk : k K = k L := congrArg Subtype.val h
    apply Subtype.ext
    calc
      _ = (normalizedFactors K.1).prod := by
        rw [prod_normalizedFactors_eq K.2.1.ne_zero, K.2.1.normalize_eq_self]
      _ = ∏ i : PrimeIndex T, i.1 ^ k K i := by
        rw [Finset.prod_coe_sort (normalizedFactors T).toFinset
          (fun p : F[X] => p ^ (normalizedFactors K.1).count p)]
        exact Finset.prod_multiset_count_of_subset _ _ (factors_subset hT K)
      _ = ∏ i : PrimeIndex T, i.1 ^ k L i := by rw [hk]
      _ = (normalizedFactors L.1).prod := by
        rw [Finset.prod_coe_sort (normalizedFactors T).toFinset
          (fun p : F[X] => p ^ (normalizedFactors L.1).count p)]
        exact (Finset.prod_multiset_count_of_subset _ _ (factors_subset hT L)).symm
      _ = _ := by rw [prod_normalizedFactors_eq L.2.1.ne_zero, L.2.1.normalize_eq_self]
  simpa using Fintype.card_le_of_injective map hmap

omit [Fintype F] in
private theorem all_slots_selected {T : F[X]} :
    supportSelected T T = (Finset.univ : Finset (PrimeIndex T)) := by
  ext i
  simp only [supportSelected, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp i.2)

/-- This is the global subexponential count required after changing the order
of summation in the high-K estimate. K is not constrained to divide a preselected f. -/
theorem global_K_card_le_subexponential (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (T : F[X]), T.Monic → T.natDegree ≤ n →
      (Fintype.card (GlobalK T n) : ℝ) ≤ B * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  let δ := ε * Real.log q / 2
  have hδ : 0 < δ := div_pos (mul_pos hε (Real.log_pos hq)) (by norm_num)
  let z := Real.exp (-δ)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)
  let C := -Real.log (1 - z)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  obtain ⟨D, hD⟩ := exists_nat_gt (C / δ)
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hCD : C / ((D : ℝ) + 1) ≤ δ := by
    apply (div_le_iff₀ hDpos).2
    have hh := (div_lt_iff₀ hδ).mp hD
    nlinarith
  let A := C * Fintype.card (LowMonic F D)
  refine ⟨Real.exp A, Real.exp_pos _, ?_⟩
  intro n T hT hTn
  let r := Fintype.card (PrimeIndex T)
  let S := Fintype.card (GlobalK T n)
  have hSpos : (0 : ℝ) < S := by
    have hnon : Nonempty (GlobalK T n) :=
      ⟨⟨1, monic_one, by simp, by simp⟩⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hnon)
  have hr : (r : ℝ) ≤ (Fintype.card (LowMonic F D) : ℝ) +
      (T.natDegree : ℝ) / ((D : ℝ) + 1) := by
    have hh := selected_card_le_small_add_degree hT hT.ne_zero D
    simpa only [all_slots_selected, Finset.card_univ, r] using hh
  have hthin : (S : ℝ) * z ^ n ≤ (1 / (1 - z)) ^ r := by
    apply le_trans _ (card_budgetVectors_mul_pow_le (PrimeIndex T) n hz hz1)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz.le _)
    exact_mod_cast global_K_card_le_budget hT n
  have hlog := Real.log_le_log (mul_pos hSpos (pow_pos hz _)) hthin
  rw [Real.log_mul hSpos.ne' (pow_ne_zero _ hz.ne'), Real.log_pow,
    Real.log_pow, one_div, Real.log_inv] at hlog
  have hzlog : Real.log z = -δ := Real.log_exp _
  rw [hzlog] at hlog
  change Real.log (S : ℝ) + (n : ℝ) * -δ ≤ (r : ℝ) * C at hlog
  have hrC : (r : ℝ) * C ≤ A + δ * (n : ℝ) := by
    have ht := mul_le_mul_of_nonneg_right hr hC
    have hTnR : (T.natDegree : ℝ) ≤ n := by exact_mod_cast hTn
    have hC0 : 0 ≤ C / ((D : ℝ) + 1) := div_nonneg hC hDpos.le
    have hu := mul_le_mul hCD hTnR (Nat.cast_nonneg _) hδ.le
    calc
      _ ≤ ((Fintype.card (LowMonic F D) : ℝ) + (T.natDegree : ℝ) / ((D : ℝ) + 1)) * C := ht
      _ = A + C / ((D : ℝ) + 1) * T.natDegree := by dsimp [A]; ring
      _ ≤ _ := add_le_add le_rfl hu
  have hfinal : Real.log (S : ℝ) ≤ (ε * Real.log q) * (n : ℝ) + A := by
    dsimp [δ] at hlog hrC
    linarith
  change (S : ℝ) ≤ Real.exp A * q ^ (ε * (n : ℝ))
  calc
    _ = Real.exp (Real.log (S : ℝ)) := (Real.exp_log hSpos).symm
    _ ≤ Real.exp ((ε * Real.log q) * (n : ℝ) + A) := Real.exp_le_exp.mpr hfinal
    _ = _ := by
      rw [Real.exp_add, Real.rpow_def_of_pos hq0, mul_comm _ (Real.exp A)]
      congr 2
      ring

#print axioms card_budgetVectors_mul_pow_le
#print axioms global_K_card_le_budget
#print axioms global_K_card_le_subexponential

end OddTwin.SawinGlobalKTally
