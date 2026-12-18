module

public import OddTwin.Core.TwoCopySquareSupport
public import OddTwin.Core.AsymmetricRough
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Data.Nat.Choose.Bounds

import Mathlib.Tactic

/-!
# Degree-split count for polynomials in a fixed prime support

Small prime exponents are encoded coordinatewise. The total exponent of
large primes has a separate degree budget, encoded by stars and bars.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical
open OddTwin.AsymmetricRough (factorSet mem_factorSet)
open OddTwin.TwoCopySquareSupport (SupportedBox)

namespace OddTwin.SquareSupportDegreeCount

@[expose] public section

section StarsAndBars

variable {T : Type*} [Fintype T]

/-- Nonnegative slots with a bound on their total sum. -/
abbrev BudgetVectors (T : Type*) [Fintype T] (k : ℕ) :=
  {z : T → ℕ // (∑ i, z i) ≤ k}

private noncomputable def padVector {k : ℕ} (v : BudgetVectors T k) : Sym (Option T) k := by
  refine ⟨(∑ i : T, Multiset.replicate (v.1 i) (some i)) +
    Multiset.replicate (k - ∑ i, v.1 i) none, ?_⟩
  simp only [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
  have h := v.2
  omega

private theorem padVector_injective (k : ℕ) : Function.Injective (padVector (T := T) (k := k)) := by
  classical
  intro u v h
  apply Subtype.ext
  funext i
  have hc := congrArg (fun a : Sym (Option T) k => a.1.count (some i)) h
  change Multiset.count (some i)
    ((∑ j : T, Multiset.replicate (u.1 j) (some j)) +
      Multiset.replicate (k - ∑ j, u.1 j) none) =
    Multiset.count (some i)
    ((∑ j : T, Multiset.replicate (v.1 j) (some j)) +
      Multiset.replicate (k - ∑ j, v.1 j) none) at hc
  have hNone : (none : Option T) ≠ some i := fun hh => by cases hh
  simpa only [Multiset.count_add, Multiset.count_sum', Multiset.count_replicate,
    Option.some.injEq, hNone, ite_false, Nat.add_zero, sum_ite_eq', mem_univ, ite_true] using hc

theorem card_budgetVectors_le_choose (T : Type*) [Fintype T] (k : ℕ) :
    Nat.card (BudgetVectors T k) ≤ (Nat.card T + k).choose k := by
  classical
  calc
    _ ≤ Nat.card (Sym (Option T) k) := Nat.card_le_card_of_injective _ (padVector_injective k)
    _ = _ := by
      rw [Sym.natCard_sym_eq_choose, Finite.card_option]
      congr 1
      omega

end StarsAndBars

section Polynomial

variable {F : Type*} [Field F]

/-- No degree-capped vector which is supported on a nonzero polynomial's
prime factors can be zero. Indeed, a prime of `KT+1` is missing. -/
theorem supportedBox_ne_zero {K : F[X]} (hK : K ≠ 0) {N : ℕ}
    (f : SupportedBox F K N) : f.1.1 ≠ 0 := by
  intro hz
  have hdeg : (K * X).natDegree = K.natDegree + 1 := by
    rw [natDegree_mul hK X_ne_zero, natDegree_X]
  have hD : (K * X + 1).natDegree = K.natDegree + 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hdeg]), hdeg]
  have hn : ¬ IsUnit (K * X + 1) := by
    intro hu
    have he := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨p, hpm, hpi, hp⟩ := (K * X + 1).exists_monic_irreducible_factor hn
  have hpK : p ∣ K := f.2 p hpi (by rw [hz]; exact dvd_zero _)
  have hh := dvd_sub hp (dvd_mul_of_dvd_left hpK X)
  rw [add_sub_cancel_left] at hh
  exact hpi.not_isUnit (isUnit_of_dvd_one hh)

noncomputable def smallSlots (K : F[X]) (r : ℕ) : Finset F[X] :=
  (factorSet K).filter (fun p => p.natDegree ≤ r)

noncomputable def largeSlots (K : F[X]) (r : ℕ) : Finset F[X] :=
  (factorSet K).filter (fun p => r < p.natDegree)

private theorem support_factors_of_supported {K : F[X]} (hK : K ≠ 0) {N : ℕ}
    (f : SupportedBox F K N) :
    ∀ p ∈ normalizedFactors f.1.1, p ∈ factorSet K := by
  classical
  intro p hp
  have hh := (Polynomial.mem_normalizedFactors_iff (supportedBox_ne_zero hK f)).mp hp
  exact (mem_factorSet hK).mpr ⟨hh.1, hh.2.1, f.2 p hh.1 hh.2.2⟩

private theorem sum_degree_times_count {K f : F[X]} (hKf :
    ∀ p ∈ normalizedFactors f, p ∈ factorSet K) :
    (∑ p ∈ factorSet K, (normalizedFactors f).count p * p.natDegree) = f.natDegree := by
  classical
  calc
    _ = ∑ p ∈ (normalizedFactors f).toFinset, (normalizedFactors f).count p * p.natDegree := by
      symm
      refine sum_subset (fun p hp => hKf p (Multiset.mem_toFinset.mp hp)) ?_
      intro p _ h
      rw [Multiset.count_eq_zero_of_notMem (fun hp => h (Multiset.mem_toFinset.mpr hp)), zero_mul]
    _ = ((normalizedFactors f).map natDegree).sum := by
      rw [sum_multiset_map_count]
      simp only [nsmul_eq_mul, Nat.cast_id]
    _ = _ := sum_natDegree_normalizedFactors f

private theorem degree_in_box {K : F[X]} (hK : K ≠ 0) {N : ℕ} (f : SupportedBox F K (N + 1)) :
    f.1.1.natDegree ≤ N := by
  have hd := (natDegree_lt_iff_degree_lt (supportedBox_ne_zero hK f)).mpr
    ((Polynomial.mem_degreeLT).mp f.1.2)
  omega

private theorem exp_le_degree {K : F[X]} (hK : K ≠ 0) {N : ℕ} (f : SupportedBox F K (N + 1))
    {p : F[X]} (hp : p ∈ factorSet K) :
    (normalizedFactors f.1.1).count p ≤ N := by
  classical
  have hpi := (mem_factorSet hK).mp hp |>.1
  have hc : (normalizedFactors f.1.1).count p ≤
      (normalizedFactors f.1.1).count p * p.natDegree := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left _ (show 1 ≤ p.natDegree from hpi.natDegree_pos)
  have hs := single_le_sum (f := fun p : F[X] => (normalizedFactors f.1.1).count p * p.natDegree)
    (fun _ _ => Nat.zero_le _) hp
  exact hc.trans (hs.trans ((sum_degree_times_count (support_factors_of_supported hK f)).le.trans
    (degree_in_box hK f)))

private theorem exp_large_sum_le_div {K : F[X]} (hK : K ≠ 0) {N : ℕ} (f : SupportedBox F K (N + 1))
    (r : ℕ) :
    (∑ p : ↥(largeSlots K r), (normalizedFactors f.1.1).count p.1) ≤ N / (r + 1) := by
  classical
  have he : (∑ p : ↥(largeSlots K r), (normalizedFactors f.1.1).count p.1) =
      ∑ p ∈ largeSlots K r, (normalizedFactors f.1.1).count p := by
    rw [← attach_eq_univ]
    exact Finset.sum_attach _ (fun p => (normalizedFactors f.1.1).count p)
  rw [he, Nat.le_div_iff_mul_le (Nat.succ_pos _), sum_mul]
  calc
    _ ≤ ∑ p ∈ largeSlots K r, (normalizedFactors f.1.1).count p * p.natDegree :=
      sum_le_sum fun p hp => Nat.mul_le_mul_left _ ((mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ factorSet K, (normalizedFactors f.1.1).count p * p.natDegree :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ ≤ _ := (sum_degree_times_count (support_factors_of_supported hK f)).le.trans (degree_in_box hK f)

/-- Sharp finite degree-split gate: small coordinates are bounded by the
full degree, while all large coordinates share one smaller total budget. -/
theorem card_supportedBox_le_split [Fintype F] {K : F[X]} (hK : K ≠ 0) (N r : ℕ) :
    Nat.card (SupportedBox F K (N + 1)) ≤
      (Fintype.card F) * (N + 1) ^ (smallSlots K r).card *
        ((largeSlots K r).card + N / (r + 1)).choose (N / (r + 1)) := by
  classical
  let S := ↥(smallSlots K r)
  let T := ↥(largeSlots K r)
  let k := N / (r + 1)
  let code (f : SupportedBox F K (N + 1)) :
      F × (S → Fin (N + 1)) × BudgetVectors T k :=
    ⟨f.1.1.leadingCoeff,
      (fun p => ⟨(normalizedFactors f.1.1).count p.1,
        Nat.lt_succ_of_le (exp_le_degree hK f (mem_filter.mp p.2).1)⟩),
      ⟨(fun p => (normalizedFactors f.1.1).count p.1), exp_large_sum_le_div hK f r⟩⟩
  have hcode : Function.Injective code := by
    intro f g he
    have hl : f.1.1.leadingCoeff = g.1.1.leadingCoeff := congrArg Prod.fst he
    have hcount : ∀ p : F[X], (normalizedFactors f.1.1).count p = (normalizedFactors g.1.1).count p := by
      intro p
      by_cases hp : p ∈ factorSet K
      · by_cases hd : p.natDegree ≤ r
        · have hs : p ∈ smallSlots K r := mem_filter.mpr ⟨hp, hd⟩
          exact congrArg (fun v : F × (S → Fin (N + 1)) × BudgetVectors T k =>
            (v.2.1 ⟨p, hs⟩).val) he
        · have ht : p ∈ largeSlots K r := mem_filter.mpr ⟨hp, not_le.mp hd⟩
          exact congrArg (fun v : F × (S → Fin (N + 1)) × BudgetVectors T k =>
            v.2.2.1 ⟨p, ht⟩) he
      · rw [Multiset.count_eq_zero_of_notMem (fun hh => hp (support_factors_of_supported hK f p hh)),
          Multiset.count_eq_zero_of_notMem (fun hh => hp (support_factors_of_supported hK g p hh))]
    have hn : normalizedFactors f.1.1 = normalizedFactors g.1.1 := Multiset.ext.mpr hcount
    apply Subtype.ext
    apply Subtype.ext
    calc
      f.1.1 = C f.1.1.leadingCoeff * (normalizedFactors f.1.1).prod :=
        (leadingCoeff_mul_prod_normalizedFactors _).symm
      _ = C g.1.1.leadingCoeff * (normalizedFactors g.1.1).prod := by rw [hl, hn]
      _ = g.1.1 := leadingCoeff_mul_prod_normalizedFactors _
  have hfin : Finite (BudgetVectors T k) := by
    let v := padVector (T := T) (k := k)
    exact Finite.of_injective v (padVector_injective k)
  have hs : Nat.card (S → Fin (N + 1)) = (N + 1) ^ (smallSlots K r).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have ht : Nat.card T = (largeSlots K r).card := Nat.card_eq_finsetCard _
  calc
    _ ≤ Nat.card (F × (S → Fin (N + 1)) × BudgetVectors T k) :=
      Nat.card_le_card_of_injective _ hcode
    _ = (Fintype.card F) * (N + 1) ^ (smallSlots K r).card *
          Nat.card (BudgetVectors T k) := by
      rw [Nat.card_prod, Nat.card_prod, hs, ← Nat.mul_assoc, Nat.card_eq_fintype_card (α := F)]
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      simpa only [ht] using card_budgetVectors_le_choose T k)

theorem card_supportedBox_le_split_pow_two [Fintype F] {K : F[X]} (hK : K ≠ 0) (N r : ℕ) :
    Nat.card (SupportedBox F K (N + 1)) ≤
      (Fintype.card F) * (N + 1) ^ (smallSlots K r).card *
        2 ^ ((largeSlots K r).card + N / (r + 1)) :=
  (card_supportedBox_le_split hK N r).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))


theorem smallSlots_card_le_monic_sum [Fintype F] {K : F[X]} (hK : K ≠ 0) (r : ℕ) :
    (smallSlots K r).card ≤ ∑ d : Fin (r + 1), (Fintype.card F) ^ d.1 := by
  classical
  let S := ↥(smallSlots K r)
  let f (p : S) : Σ d : Fin (r + 1), M F d.1 :=
    ⟨⟨p.1.natDegree, Nat.lt_succ_of_le (mem_filter.mp p.2).2⟩,
      ⟨p.1, (mem_factorSet hK).mp (mem_filter.mp p.2).1 |>.2.1, rfl⟩⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun z : Σ d : Fin (r + 1), M F d.1 => z.2.1) h)
  calc
    _ = Nat.card S := (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (Σ d : Fin (r + 1), M F d.1) := Nat.card_le_card_of_injective f hf
    _ = _ := by simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, card_M]

theorem largeSlots_card_le_degree_div {K : F[X]} (r : ℕ) :
    (largeSlots K r).card ≤ K.natDegree / (r + 1) := by
  classical
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  have hg : ∀ p ∈ normalizedFactors K, p ∈ factorSet K := by
    exact fun p hp => Multiset.mem_toFinset.mpr hp
  calc
    _ = ∑ _p ∈ largeSlots K r, (r + 1)  := by simp
    _ ≤ ∑ p ∈ largeSlots K r, (normalizedFactors K).count p * p.natDegree := by
      refine sum_le_sum fun p hp => ?_
      have hh : 1 ≤ (normalizedFactors K).count p :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
      calc
        (r + 1) ≤ 1 * p.natDegree := by simpa only [one_mul] using Nat.succ_le_of_lt (mem_filter.mp hp).2
        _ ≤ _ := Nat.mul_le_mul_right _ hh
    _ ≤ ∑ p ∈ factorSet K, (normalizedFactors K).count p * p.natDegree :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ = _ := sum_degree_times_count hg

/-- Degree-only form of the split bound. Taking `r` about half the base-field
logarithm of the ambient degree makes this bound subexponential when the
box and support degrees grow linearly. -/
theorem card_supportedBox_le_elementary [Fintype F] {K : F[X]} (hK : K ≠ 0) (N r : ℕ) :
    Nat.card (SupportedBox F K (N + 1)) ≤
      (Fintype.card F) * (N + 1) ^ (∑ d : Fin (r + 1), (Fintype.card F) ^ d.1) *
        2 ^ (K.natDegree / (r + 1) + N / (r + 1)) := by
  refine (card_supportedBox_le_split_pow_two hK N r).trans (Nat.mul_le_mul ?_ ?_)
  · exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (smallSlots_card_le_monic_sum hK r))
  · exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (largeSlots_card_le_degree_div (K := K) r) _)


/-- End-to-end finite count on a fixed Frobenius line with nonzero
support certificate. The degree limit on the moving polynomial supplies
the capacity of the coefficient box. -/
theorem card_moving_square_line_le_elementary [Fintype F] {p m N : ℕ} [CharP F p]
    (hp : 0 < p) {D G₁ G₂ C₁ C₂ x : F[X]}
    (hB : TwoCopyDerivativeExceptional.frobSlope D G₁ ≠ 0)
    (hN : ∀ z : V F m,
      TwoCopyCollisionCount.movingWronskian D G₁ C₁ (x + expand F p z.1) ∈ V F (N + 1))
    (hK : TwoCopySquareSupport.fixedSquareSupport
      (TwoCopyCollisionCount.movingWronskian D G₁ C₁ x)
      (TwoCopyCollisionCount.movingWronskian D G₂ C₂ x)
      (TwoCopyDerivativeExceptional.frobSlope D G₁)
      (TwoCopyDerivativeExceptional.frobSlope D G₂) ≠ 0)
    (r : ℕ) :
    Nat.card {z : V F m //
      TwoCopyDerivativeExceptional.ratioIsPower 2
        (TwoCopyCollisionCount.movingWronskian D G₁ C₁ (x + expand F p z.1))
        (TwoCopyCollisionCount.movingWronskian D G₂ C₂ (x + expand F p z.1))} ≤
      (Fintype.card F) * (N + 1) ^ (∑ d : Fin (r + 1), (Fintype.card F) ^ d.1) *
      2 ^ ((TwoCopySquareSupport.fixedSquareSupport
        (TwoCopyCollisionCount.movingWronskian D G₁ C₁ x)
        (TwoCopyCollisionCount.movingWronskian D G₂ C₂ x)
        (TwoCopyDerivativeExceptional.frobSlope D G₁)
        (TwoCopyDerivativeExceptional.frobSlope D G₂)).natDegree / (r + 1) + N / (r + 1)) :=
  (TwoCopySquareSupport.card_moving_square_frob_line_le_supported hp D G₁ G₂ C₁ C₂ x hB hN).trans
    (card_supportedBox_le_elementary hK N r)

end Polynomial
end
end OddTwin.SquareSupportDegreeCount
