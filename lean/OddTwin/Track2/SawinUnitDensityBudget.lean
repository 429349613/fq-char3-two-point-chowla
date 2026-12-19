module

public import OddTwin.Track2.SawinDeconvolutionBudget
public import OddTwin.Track2.SawinCoprimeMainFactor
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

open Polynomial UniqueFactorizationMonoid OddTwin.SawinDivisorChart OddTwin.SawinDeconvolutionBudget
open OddTwin.SawinPackedMarkInput
open scoped BigOperators Classical

namespace OddTwin.SawinUnitDensityBudget

variable {F : Type*} [Field F] [Fintype F]

/-- Euler-factor unit density. Its identification with the exact unit
remainder box is the existing CRT normalization input, not assumed as an axiom. -/
noncomputable def unitEulerDensity (g : F[X]) : ℝ :=
  ∏ p : PrimeIndex g, (1 - (Fintype.card F : ℝ) ^ (-(p.1.natDegree : ℝ)))

omit [Fintype F] in
private theorem slotDegree_pos {g : F[X]} (hg : g.Monic)
    (p : PrimeIndex g) : 0 < p.1.natDegree := by
  have h := (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp
    (Multiset.mem_toFinset.mp p.2)
  exact h.2.1.natDegree_pos_of_not_isUnit h.1.not_isUnit

omit [Fintype F] in
private theorem all_primeSlots (g : F[X]) :
    supportSelected g g = (Finset.univ : Finset (PrimeIndex g)) := by
  ext p
  simp [supportSelected, dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp p.2)]

/-- The inverse Euler density incurs only a subexponential factor, uniformly
over monic moduli up to degree n. -/
theorem unitEulerDensity_inv_subexp (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (g : F[X]), g.Monic → g.natDegree ≤ n →
      (unitEulerDensity g)⁻¹ ≤ B * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  let a := 1 - q⁻¹
  have ha : 0 < a := by
    dsimp [a]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have ha1 : a ≤ 1 := sub_le_self _ (inv_nonneg.mpr hq0.le)
  let c := -Real.log a
  have hc : 0 ≤ c := neg_nonneg.mpr (Real.log_nonpos ha.le ha1)
  have hqε : 0 < ε * Real.log q := mul_pos hε (Real.log_pos hq)
  obtain ⟨D, hD⟩ := exists_nat_gt (c / (ε * Real.log q))
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hCD : c / ((D : ℝ) + 1) ≤ ε * Real.log q := by
    apply (div_le_iff₀ hDpos).2
    nlinarith [(div_lt_iff₀ hqε).mp hD]
  let A := c * Fintype.card (LowMonic F D)
  refine ⟨Real.exp A, Real.exp_pos _, ?_⟩
  intro n g hg hgn
  let r := Fintype.card (PrimeIndex g)
  have hslot (p : PrimeIndex g) :
      a ≤ 1 - q ^ (-(p.1.natDegree : ℝ)) := by
    have hp : (1 : ℝ) ≤ p.1.natDegree := by exact_mod_cast (Nat.succ_le_of_lt (slotDegree_pos hg p))
    have e : q ^ (-(p.1.natDegree : ℝ)) ≤ q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hp)
    rw [Real.rpow_neg_one] at e
    exact sub_le_sub_left e _
  have hrho : a ^ r ≤ unitEulerDensity g := by
    calc
      _ = ∏ _p : PrimeIndex g, a := by simp [r]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => ha.le) (fun p _ => hslot p)
  have hpos : 0 < unitEulerDensity g := (pow_pos ha _).trans_le hrho
  have hlog : Real.log ((unitEulerDensity g)⁻¹) ≤ (r : ℝ) * c := by
    rw [Real.log_inv]
    have ht := Real.log_le_log (pow_pos ha r) hrho
    rw [Real.log_pow] at ht
    dsimp [c]
    linarith
  have hr : (r : ℝ) ≤ (Fintype.card (LowMonic F D) : ℝ) +
      (g.natDegree : ℝ) / ((D : ℝ) + 1) := by
    have h := selected_card_le_small_add_degree hg hg.ne_zero D
    simpa only [all_primeSlots, Finset.card_univ, r] using h
  have hgain : (r : ℝ) * c ≤ A + (Real.log q) * (ε * (n : ℝ)) := by
    have hgnR : (g.natDegree : ℝ) ≤ n := by exact_mod_cast hgn
    have hh := mul_le_mul hCD hgnR (Nat.cast_nonneg _) hqε.le
    calc
      _ ≤ ((Fintype.card (LowMonic F D) : ℝ) + (g.natDegree : ℝ) / ((D : ℝ) + 1)) * c :=
        mul_le_mul_of_nonneg_right hr hc
      _ = A + (c / ((D : ℝ) + 1)) * g.natDegree := by dsimp [A]; ring
      _ ≤ _ := by nlinarith only [hh]
  calc
    _ = Real.exp (Real.log ((unitEulerDensity g)⁻¹)) := (Real.exp_log (inv_pos.mpr hpos)).symm
    _ ≤ Real.exp (A + (Real.log q) * (ε * (n : ℝ))) :=
      Real.exp_le_exp.mpr (hlog.trans hgain)
    _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hq0]

/-- Transfer the subexponential Euler loss to the inverse of the actual
totient, given the exact (existing) finite CRT unit-box identity. -/
theorem inv_totient_subexp_of_CRT
    (CRT : ∀ g : F[X], g.Monic →
      (totient F g.natDegree g : ℝ) =
        (Fintype.card F : ℝ) ^ g.natDegree * unitEulerDensity g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (g : F[X]), g.Monic → g.natDegree ≤ n →
      (totient F g.natDegree g : ℝ)⁻¹ ≤
        B * (Fintype.card F : ℝ) ^ (-(g.natDegree : ℝ) + ε * (n : ℝ)) := by
  obtain ⟨B, hB, hA⟩ := unitEulerDensity_inv_subexp (F := F) ε hε
  refine ⟨B, hB, ?_⟩
  intro n g hg hgn
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [CRT g hg, mul_inv_rev, Real.rpow_add hq, Real.rpow_neg hq.le, Real.rpow_natCast]
  calc
    _ ≤ (B * q ^ (ε * (n : ℝ))) * (q ^ g.natDegree)⁻¹ :=
      mul_le_mul_of_nonneg_right (hA n g hg hgn) (inv_nonneg.mpr (pow_nonneg hq.le _))
    _ = _ := by ring

#print axioms unitEulerDensity_inv_subexp
#print axioms inv_totient_subexp_of_CRT

end OddTwin.SawinUnitDensityBudget
