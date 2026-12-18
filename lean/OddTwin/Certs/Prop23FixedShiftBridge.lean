module

public import OddTwin.Certs.EmpiricalSharedDenominatorCoordinates
public import OddTwin.Certs.EmpiricalPrimeDenominatorEnergy
public import OddTwin.Certs.EmpiricalPrimitiveCoordinateEnergy
public import OddTwin.Certs.EmpiricalAnchoredTiltedCylinder
public import OddTwin.Core.MarkedGroupedPellet
public import OddTwin.Core.MarkScope
import Mathlib.Tactic

/-!
# Prop 2.3 Fixed-Shift Bridge: Block Energy, Greedy Period Packing,
Overfull Denominator Correlation, and Rank-Adapted Signed Deweighting

This module formalizes the exact algebraic, combinatorial, and energy repair
lemmas addressing the three documented obstacles for Proposition 2.3 at every
prescribed nonzero shift `h`:

1. **Quadratic mark-class growth**: mass-weighted Cauchy--Schwarz and dyadic
   geometric aggregation eliminate any `#Γ` factor once either an `L²` block
   saving or a Prop 2.3 per-cell saving `κ^L w(γ) + E` is supplied.
2. **Oversized periods & growing denominators**:
   - Deterministic greedy coprime period packing partitions any `B`-smooth
     finite prime set of total degree `≤ D_tot` into at most `D_tot/(B+1) + 1`
     coprime monic periods of degree `≤ 2B`, supplying the exact grouped-period
     hypotheses of `OddTwin.MarkedGroupedPellet.signed_pellet_grouped_surrogate`
     (resolving the `r = 2` capacity obstruction of `MarkedPeriodCapacity`).
   - Cauchy--Schwarz on `SharedDenominatorCoordinates` gives a fixed-shift
     correlation bound for overfull denominators `deg(G) + a + b = n + k` (`k > 0`),
     yielding an unconditional exponential fixed-`h` saving `q^(-(n-k)/2)` for
     coprime irreducible quadratic characters beyond the fitted CRT cylinder.
3. **Rank-adapted signed deweighting & subset-dependent weights**:
   - Inserting a rank-adapted majorant `W_b ≥ 1_R` per rank band recovers the
     exact linear rough density `ρ` (repairing the naive `√ρ` loss from direct
     Cauchy--Schwarz against `1_R`), and cleanly transfers arbitrary bounded
     subset-dependent weights (such as `μ(S)(1 - c - Σ(S))` after eq. (2.5))
     without exposing the `j`-dependent Fourier `L¹` norm to the main `ρ`-scale
     deweighting or sieve remainders.
-/

@[expose] public section
namespace OddTwin.Certs.Prop23FixedShiftBridge

open Polynomial Finset OddTwin
open OddTwin.Certs.Quadrature.OrderedUnion.Empirical.DenominatorCoordinates
open OddTwin.Certs.Quadrature.OrderedUnion.Empirical.SharedDenominatorCoordinates
open OddTwin.Certs.Quadrature.OrderedUnion.Empirical.ConditionalCoordinateEnergy
open OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PrimeDenominatorEnergy
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Mass-Weighted Block Cauchy--Schwarz & Dyadic Aggregation -/

section BlockAggregation

variable {ι : Type*}

/-- Mass-weighted Cauchy--Schwarz across an arbitrary finite family of mark
cells (e.g., `O(k²)` cells in a closed parity rectangle). -/
theorem weighted_cell_sum_le_sqrt_energy (Γ : Finset ι)
    (c w δ : ι → ℝ) (hw : ∀ γ ∈ Γ, 0 ≤ w γ) :
    |∑ γ ∈ Γ, c γ * w γ * δ γ| ≤
      Real.sqrt (∑ γ ∈ Γ, (c γ) ^ 2 * w γ) *
        Real.sqrt (∑ γ ∈ Γ, w γ * (δ γ) ^ 2) := by
  have h1 : |∑ γ ∈ Γ, c γ * w γ * δ γ| ≤
      ∑ γ ∈ Γ, (|c γ| * Real.sqrt (w γ)) * (Real.sqrt (w γ) * |δ γ|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun γ hγ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hw γ hγ)]
    have hsq : Real.sqrt (w γ) * Real.sqrt (w γ) = w γ := Real.mul_self_sqrt (hw γ hγ)
    exact le_of_eq (by
      calc
        |c γ| * w γ * |δ γ| = |c γ| * (Real.sqrt (w γ) * Real.sqrt (w γ)) * |δ γ| := by rw [hsq]
        _ = |c γ| * Real.sqrt (w γ) * (Real.sqrt (w γ) * |δ γ|) := by ring)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Γ
    (fun γ => |c γ| * Real.sqrt (w γ)) (fun γ => Real.sqrt (w γ) * |δ γ|)
  refine h1.trans (hcs.trans_eq ?_)
  congr 1
  · congr 1
    refine sum_congr rfl fun γ hγ => ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw γ hγ)]
  · congr 1
    refine sum_congr rfl fun γ hγ => ?_
    rw [mul_pow, Real.sq_sqrt (hw γ hγ), sq_abs]

/-- If total cell mass `∑ w(γ) ≤ W` (independent of `#Γ`) and the mass-weighted
mean-square discrepancy satisfies `∑ w(γ) δ(γ)² ≤ ε² W`, then the weighted sum
is `≤ C W ε` with no `#Γ` growth factor. -/
theorem weighted_cell_sum_le_of_mean_square_saving (Γ : Finset ι)
    (c w δ : ι → ℝ) (C W ε : ℝ)
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hw : ∀ γ ∈ Γ, 0 ≤ w γ) (hc : ∀ γ ∈ Γ, |c γ| ≤ C)
    (hMass : ∑ γ ∈ Γ, w γ ≤ W)
    (hEnergy : ∑ γ ∈ Γ, w γ * (δ γ) ^ 2 ≤ ε ^ 2 * W) :
    |∑ γ ∈ Γ, c γ * w γ * δ γ| ≤ C * W * ε := by
  have hcw : ∑ γ ∈ Γ, (c γ) ^ 2 * w γ ≤ C ^ 2 * W := by
    calc
      ∑ γ ∈ Γ, (c γ) ^ 2 * w γ ≤ ∑ γ ∈ Γ, C ^ 2 * w γ := by
        refine sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_right ?_ (hw γ hγ)
        rw [← sq_abs (c γ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc γ hγ) 2
      _ = C ^ 2 * ∑ γ ∈ Γ, w γ := by rw [← mul_sum]
      _ ≤ C ^ 2 * W := mul_le_mul_of_nonneg_left hMass (sq_nonneg C)
  calc
    |∑ γ ∈ Γ, c γ * w γ * δ γ|
        ≤ Real.sqrt (∑ γ ∈ Γ, (c γ) ^ 2 * w γ) *
            Real.sqrt (∑ γ ∈ Γ, w γ * (δ γ) ^ 2) :=
          weighted_cell_sum_le_sqrt_energy Γ c w δ hw
    _ ≤ Real.sqrt (C ^ 2 * W) * Real.sqrt (ε ^ 2 * W) :=
          mul_le_mul (Real.sqrt_le_sqrt hcw) (Real.sqrt_le_sqrt hEnergy)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (C * Real.sqrt W) * (ε * Real.sqrt W) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC,
            Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
    _ = C * (Real.sqrt W * Real.sqrt W) * ε := by ring
    _ = C * W * ε := by rw [Real.mul_self_sqrt hW]

/-- Exact Prop 2.3 cell-summation budget separating the mass-controlled term
`N * A * W` (independent of `#Γ`) from the stretched-exponential term
`N * (#Γ) * E`. -/
theorem prop23_cell_sum_total_bound (Γ : Finset ι)
    (c w δ : ι → ℝ) (C N A W E : ℝ)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hc : ∀ γ ∈ Γ, |c γ| ≤ C)
    (hCell : ∀ γ ∈ Γ, |δ γ| ≤ A * w γ + E)
    (hMass : ∑ γ ∈ Γ, w γ ≤ W) :
    |N * ∑ γ ∈ Γ, c γ * δ γ| ≤ C * N * (A * W + (Γ.card : ℝ) * E) := by
  rw [abs_mul, abs_of_nonneg hN]
  have hsum : |∑ γ ∈ Γ, c γ * δ γ| ≤ C * (A * W + (Γ.card : ℝ) * E) := by
    calc
      |∑ γ ∈ Γ, c γ * δ γ| ≤ ∑ γ ∈ Γ, |c γ * δ γ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ γ ∈ Γ, C * (A * w γ + E) := by
        refine sum_le_sum fun γ hγ => ?_
        rw [abs_mul]
        exact mul_le_mul (hc γ hγ) (hCell γ hγ) (abs_nonneg _) hC
      _ = C * (A * ∑ γ ∈ Γ, w γ + (Γ.card : ℝ) * E) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ C * (A * W + (Γ.card : ℝ) * E) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        linarith [mul_le_mul_of_nonneg_left hMass hA]
  calc
    N * |∑ γ ∈ Γ, c γ * δ γ| ≤ N * (C * (A * W + (Γ.card : ℝ) * E)) :=
      mul_le_mul_of_nonneg_left hsum hN
    _ = C * N * (A * W + (Γ.card : ℝ) * E) := by ring

/-- Dyadic geometric bucket aggregation: when bucket `j` at scale `η / 2^j` has
adaptive contribution `≤ K * (η / 2^j)`, the total over any number `J` of dyadic
buckets is uniformly bounded by `2 * K * η`. -/
theorem dyadic_adaptive_cell_sum_le (J : ℕ) (f : ℕ → ℝ) (K η : ℝ)
    (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hb : ∀ j ∈ range J, |f j| ≤ K * (η * ((1 / 2 : ℝ) ^ j))) :
    |∑ j ∈ range J, f j| ≤ 2 * K * η := by
  have hgeom : ∑ j ∈ range J, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
    have hval : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
    linarith
  calc
    |∑ j ∈ range J, f j| ≤ ∑ j ∈ range J, |f j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range J, K * (η * ((1 / 2 : ℝ) ^ j)) := sum_le_sum hb
    _ = K * η * ∑ j ∈ range J, ((1 / 2 : ℝ) ^ j) := by
      simp_rw [← mul_assoc, ← mul_sum]
    _ ≤ K * η * 2 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hK hη)
    _ = 2 * K * η := by ring

end BlockAggregation

/-! ## Section 2: Deterministic Greedy Coprime Period Packing -/

section GreedyPeriodPacking

variable {F : Type*} [Field F]

/-- Greedy bin-packing of a list of polynomials into bins of total degree `≤ 2B`.
Each closed bin has degree strictly greater than `B` whenever every item has
degree `≤ B`. -/
def packList (B : ℕ) : List F[X] → F[X] → List F[X]
  | [], curr => [curr]
  | Q :: rest, curr =>
    if curr.natDegree + Q.natDegree ≤ 2 * B then
      packList B rest (curr * Q)
    else
      curr :: packList B rest Q

private theorem packList_spec (B : ℕ) (P : F[X]) (L : List F[X]) (curr : F[X])
    (hcurrM : curr.Monic) (hcurrP : ¬ P ∣ curr) (hcurrD : curr.natDegree ≤ 2 * B)
    (hLM : ∀ Q ∈ L, Q.Monic) (hLP : ∀ Q ∈ L, ¬ P ∣ Q) (hLD : ∀ Q ∈ L, Q.natDegree ≤ B)
    (hPprime : Prime P) :
    let bins := packList B L curr
    bins ≠ [] ∧
    (∀ M ∈ bins, M.Monic ∧ ¬ P ∣ M ∧ M.natDegree ≤ 2 * B) ∧
    (∀ Q ∈ L, ∃ M ∈ bins, Q ∣ M) ∧
    (∃ M ∈ bins, curr ∣ M) ∧
    (bins.length - 1) * (B + 1) ≤ curr.natDegree + (L.map Polynomial.natDegree).sum := by
  induction L generalizing curr with
  | nil =>
    refine ⟨by simp [packList], ?_, ?_, ?_, ?_⟩
    · intro M hM
      simp only [packList, List.mem_singleton] at hM
      subst hM
      exact ⟨hcurrM, hcurrP, hcurrD⟩
    · intro Q hQ
      simp at hQ
    · exact ⟨curr, by simp [packList], dvd_rfl⟩
    · simp [packList]
  | cons Q rest ih =>
    have hQM : Q.Monic := hLM Q (by simp)
    have hQP : ¬ P ∣ Q := hLP Q (by simp)
    have hQD : Q.natDegree ≤ B := hLD Q (by simp)
    have hrestM : ∀ R ∈ rest, R.Monic := fun R hR => hLM R (by simp [hR])
    have hrestP : ∀ R ∈ rest, ¬ P ∣ R := fun R hR => hLP R (by simp [hR])
    have hrestD : ∀ R ∈ rest, R.natDegree ≤ B := fun R hR => hLD R (by simp [hR])
    dsimp only [packList]
    split_ifs with hfit
    · have hcQ_monic : (curr * Q).Monic := hcurrM.mul hQM
      have hcQ_not_dvd : ¬ P ∣ curr * Q := fun h =>
        (hPprime.dvd_mul.mp h).elim hcurrP hQP
      have hcQ_deg : (curr * Q).natDegree = curr.natDegree + Q.natDegree :=
        hcurrM.natDegree_mul hQM
      obtain ⟨hne, hbins, hcov, hcurrdvd, hlen⟩ :=
        ih (curr * Q) hcQ_monic hcQ_not_dvd (hcQ_deg.trans_le hfit) hrestM hrestP hrestD
      refine ⟨hne, hbins, ?_, ?_, ?_⟩
      · intro R hR
        rcases List.mem_cons.mp hR with rfl | hR'
        · obtain ⟨M, hM, hd⟩ := hcurrdvd
          exact ⟨M, hM, (dvd_mul_left R curr).trans hd⟩
        · exact hcov R hR'
      · obtain ⟨M, hM, hd⟩ := hcurrdvd
        exact ⟨M, hM, (dvd_mul_right curr Q).trans hd⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [hcQ_deg] at hlen
        omega
    · have hQ2B : Q.natDegree ≤ 2 * B := by omega
      obtain ⟨hne, hbins, hcov, hQdvd, hlen⟩ :=
        ih Q hQM hQP hQ2B hrestM hrestP hrestD
      have hcurr_gt : B + 1 ≤ curr.natDegree := by omega
      have hlen_pos : 1 ≤ (packList B rest Q).length :=
        List.length_pos_iff.mpr hne
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hM'
        · exact ⟨hcurrM, hcurrP, hcurrD⟩
        · exact hbins M hM'
      · intro R hR
        rcases List.mem_cons.mp hR with rfl | hR'
        · obtain ⟨M, hM, hd⟩ := hQdvd
          exact ⟨M, List.mem_cons_of_mem _ hM, hd⟩
        · obtain ⟨M, hM, hd⟩ := hcov R hR'
          exact ⟨M, List.mem_cons_of_mem _ hM, hd⟩
      · exact ⟨curr, List.mem_cons_self, dvd_rfl⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hstep : (packList B rest Q).length * (B + 1) =
            (B + 1) + ((packList B rest Q).length - 1) * (B + 1) := by
          have : (packList B rest Q).length = 1 + ((packList B rest Q).length - 1) := by omega
          conv_lhs => rw [this]
          ring
        rw [Nat.add_sub_cancel, hstep]
        omega

/-- **Greedy Coprime Period Packing**: Any finite set `S` of monic irreducibles
disjoint from a monic irreducible `P`, with individual degrees `≤ B` and total
degree `≤ D_tot`, can be covered by `r + 1 ≤ D_tot / (B + 1) + 1` monic periods
`M : Fin (r + 1) → F[X]` coprime to `P` of degree `≤ 2B`.
In particular, whenever `3B ≤ g` and `deg P ≤ B`, every period satisfies
`deg (M j) + deg P ≤ g`, directly supplying the grouped-period hypotheses of
`OddTwin.MarkedGroupedPellet.signed_pellet_grouped_surrogate`. -/
theorem greedy_period_packing_exists (P : F[X]) (hPi : Irreducible P)
    (S : Finset F[X]) (B D_tot : ℕ)
    (hSM : ∀ Q ∈ S, Q.Monic) (hSP : ∀ Q ∈ S, ¬ P ∣ Q)
    (hSB : ∀ Q ∈ S, Q.natDegree ≤ B)
    (hStot : ∑ Q ∈ S, Q.natDegree ≤ D_tot) :
    ∃ (r : ℕ) (M : Fin (r + 1) → F[X]) (assign : F[X] → Fin (r + 1)),
      r + 1 ≤ D_tot / (B + 1) + 1 ∧
      (∀ j, (M j).Monic ∧ ¬ P ∣ M j ∧ (M j).natDegree ≤ 2 * B) ∧
      (∀ Q ∈ S, Q ∣ M (assign Q)) := by
  let L := S.toList
  have hLM : ∀ Q ∈ L, Q.Monic := fun Q hQ => hSM Q (mem_toList.mp hQ)
  have hLP : ∀ Q ∈ L, ¬ P ∣ Q := fun Q hQ => hSP Q (mem_toList.mp hQ)
  have hLD : ∀ Q ∈ L, Q.natDegree ≤ B := fun Q hQ => hSB Q (mem_toList.mp hQ)
  have hLsum : (L.map Polynomial.natDegree).sum = ∑ Q ∈ S, Q.natDegree := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  obtain ⟨hne, hbins, hcov, _, hlen⟩ :=
    packList_spec B P L 1 monic_one (fun h => hPi.not_isUnit (isUnit_of_dvd_one h))
      (by simp) hLM hLP hLD hPi.prime
  let bins := packList B L 1
  have hpos : 0 < bins.length := List.length_pos_iff.mpr hne
  let r := bins.length - 1
  have hr_eq : r + 1 = bins.length := Nat.sub_add_cancel hpos
  let M : Fin (r + 1) → F[X] := fun j => bins.get ⟨j.val, by omega⟩
  have hM_mem (j : Fin (r + 1)) : M j ∈ bins := List.get_mem bins ⟨j.val, by omega⟩
  have hcov_fin (Q : F[X]) (hQ : Q ∈ S) : ∃ j : Fin (r + 1), Q ∣ M j := by
    obtain ⟨N, hN, hdvd⟩ := hcov Q (mem_toList.mpr hQ)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hN
    have hi : i.val < bins.length := i.isLt
    exact ⟨⟨i.val, by omega⟩, hdvd⟩
  let assign : F[X] → Fin (r + 1) := fun Q =>
    if hQ : Q ∈ S then Classical.choose (hcov_fin Q hQ) else ⟨0, Nat.succ_pos r⟩
  refine ⟨r, M, assign, ?_, fun j => hbins (M j) (hM_mem j), ?_⟩
  · have hlen' : r * (B + 1) ≤ D_tot := by
      have h1 : (1 : F[X]).natDegree = 0 := natDegree_one
      rw [h1, zero_add, hLsum] at hlen
      exact hlen.trans hStot
    have hr_div : r ≤ D_tot / (B + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos B)).mpr hlen'
    omega
  · intro Q hQ
    simp only [assign, dite_eq_left hQ]
    exact Classical.choose_spec (hcov_fin Q hQ)

/-- Under the smoothness fit `3 * B ≤ g` and `P.natDegree ≤ B`, every greedy
period `M j` automatically satisfies the projection-width condition
`(M j).natDegree + P.natDegree ≤ g`. -/
theorem greedy_period_fit_of_three_B_le {P M : F[X]} {B g : ℕ}
    (hM : M.natDegree ≤ 2 * B) (hP : P.natDegree ≤ B) (hfit : 3 * B ≤ g) :
    M.natDegree + P.natDegree ≤ g := by
  omega

end GreedyPeriodPacking

/-! ## Section 3: Fixed-Shift Overfull Denominator Energy Bridge -/

section OverfullDenominatorBridge

variable (F : Type*) [Field F] [Fintype F]

/-- Shared-denominator conditional mean on the left side over the free lower box. -/
def sharedLeftMean (n g a b k : ℕ) (G : M F g) (D₁ : M F a) (D₂ : M F b)
    (L : F[X] → ℝ) (C : V F g) (H : V F k) : ℝ :=
  (∑ U : V F ((n - g) - b), sharedLeftTest F n g a G D₁ L C
    ((D₂.val * sideCoordinate F (n - g) b k D₂ H U) %ₘ D₁.val)) /
    (Fintype.card F : ℝ) ^ ((n - g) - b)

/-- Shared-denominator conditional mean on the right side over the free lower box. -/
def sharedRightMean (n g a b k : ℕ) (G : M F g) (D₁ : M F a) (D₂ : M F b)
    (slope : Fˣ) (h : F[X]) (R : F[X] → ℝ) (C : V F g) (H : V F k) : ℝ :=
  (∑ V₀ : V F ((n - g) - a), sharedRightTest F n g b G D₂ slope h R C
    ((D₁.val * sideCoordinate F (n - g) a k D₁ (-H) V₀) %ₘ D₂.val)) /
    (Fintype.card F : ℝ) ^ ((n - g) - a)

/-- Cauchy--Schwarz over `(C, H) ∈ V_g × V_k` on the exact fixed-shift shared
denominator identity `shared_fixed_shift_coordinate_mean`. -/
theorem shared_fixed_shift_abs_le_sqrt_energy (n g a b k : ℕ) (hg : g ≤ n)
    (G : M F g) (D₁ : M F a) (D₂ : M F b)
    (ha : a ≤ n - g) (hb : b ≤ n - g) (he : a + b = (n - g) + k)
    (hc : IsCoprime D₁.val D₂.val) (slope : Fˣ) (h : F[X]) (L R : F[X] → ℝ) :
    |(∑ X₀ : V F n, L ((X ^ n + X₀.val) %ₘ (G.val * D₁.val)) *
      R ((affine F slope h (X ^ n + X₀.val)) %ₘ (G.val * D₂.val))) /
      (Fintype.card F : ℝ) ^ n| ≤
      Real.sqrt ((∑ C : V F g, ∑ H : V F k,
        (sharedLeftMean F n g a b k G D₁ D₂ L C H) ^ 2) / (Fintype.card F : ℝ) ^ (g + k)) *
      Real.sqrt ((∑ C : V F g, ∑ H : V F k,
        (sharedRightMean F n g a b k G D₁ D₂ slope h R C H) ^ 2) / (Fintype.card F : ℝ) ^ (g + k)) := by
  let q := (Fintype.card F : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hgk : 0 < q ^ (g + k) := pow_pos hq _
  let l (p : V F g × V F k) := sharedLeftMean F n g a b k G D₁ D₂ L p.1 p.2
  let r (p : V F g × V F k) := sharedRightMean F n g a b k G D₁ D₂ slope h R p.1 p.2
  rw [shared_fixed_shift_coordinate_mean F n g a b k hg G D₁ D₂ ha hb he hc slope h L R]
  change |(∑ C : V F g, ∑ H : V F k, l (C, H) * r (C, H)) / q ^ (g + k)| ≤
    Real.sqrt ((∑ C : V F g, ∑ H : V F k, (l (C, H)) ^ 2) / q ^ (g + k)) *
      Real.sqrt ((∑ C : V F g, ∑ H : V F k, (r (C, H)) ^ 2) / q ^ (g + k))
  rw [abs_div, abs_of_pos hgk, Real.sqrt_div (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_div (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    div_mul_div_comm, Real.mul_self_sqrt hgk.le]
  apply div_le_div_of_nonneg_right _ hgk.le
  rw [← Fintype.sum_prod_type (fun p : V F g × V F k => l p * r p),
    ← Fintype.sum_prod_type (fun p : V F g × V F k => (l p) ^ 2),
    ← Fintype.sum_prod_type (fun p : V F g × V F k => (r p) ^ 2)]
  calc
    |∑ p : V F g × V F k, l p * r p|
        ≤ ∑ p : V F g × V F k, |l p| * |r p| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => le_of_eq (abs_mul _ _))
    _ ≤ Real.sqrt (∑ p : V F g × V F k, |l p| ^ 2) *
          Real.sqrt (∑ p : V F g × V F k, |r p| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt univ (fun p => |l p|) (fun p => |r p|)
    _ = _ := by simp only [sq_abs]

/-- **Overfull Fixed-Shift Exponential Saving**: Whenever the left and right
mean-square conditional energies obey the free-box bounds `C_L / q^((n-g)-b)`
and `C_R / q^((n-g)-a)` with overfill `a + b = (n - g) + k` (`k ≥ 0`), the
fixed-`h` correlation saves `q^(-(n - g - k)/2)` beyond the CRT threshold. -/
theorem overfull_fixed_shift_saving_of_box_energies (n g a b k : ℕ) (hg : g ≤ n)
    (G : M F g) (D₁ : M F a) (D₂ : M F b)
    (ha : a ≤ n - g) (hb : b ≤ n - g) (he : a + b = (n - g) + k)
    (hc : IsCoprime D₁.val D₂.val) (slope : Fˣ) (h : F[X]) (L R : F[X] → ℝ)
    (C_L C_R : ℝ) (hCL : 0 ≤ C_L) (hCR : 0 ≤ C_R)
    (hEL : (∑ C : V F g, ∑ H : V F k,
        (sharedLeftMean F n g a b k G D₁ D₂ L C H) ^ 2) / (Fintype.card F : ℝ) ^ (g + k) ≤
      C_L / (Fintype.card F : ℝ) ^ ((n - g) - b))
    (hER : (∑ C : V F g, ∑ H : V F k,
        (sharedRightMean F n g a b k G D₁ D₂ slope h R C H) ^ 2) / (Fintype.card F : ℝ) ^ (g + k) ≤
      C_R / (Fintype.card F : ℝ) ^ ((n - g) - a)) :
    |(∑ X₀ : V F n, L ((X ^ n + X₀.val) %ₘ (G.val * D₁.val)) *
      R ((affine F slope h (X ^ n + X₀.val)) %ₘ (G.val * D₂.val))) /
      (Fintype.card F : ℝ) ^ n| ≤
      Real.sqrt (C_L * C_R) / Real.sqrt ((Fintype.card F : ℝ) ^ ((n - g) - k)) := by
  let q := (Fintype.card F : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hexp : ((n - g) - b) + ((n - g) - a) = (n - g) - k := by omega
  calc
    _ ≤ Real.sqrt (C_L / q ^ ((n - g) - b)) * Real.sqrt (C_R / q ^ ((n - g) - a)) :=
      (shared_fixed_shift_abs_le_sqrt_energy F n g a b k hg G D₁ D₂ ha hb he hc slope h L R).trans
        (mul_le_mul (Real.sqrt_le_sqrt hEL) (Real.sqrt_le_sqrt hER)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = Real.sqrt ((C_L / q ^ ((n - g) - b)) * (C_R / q ^ ((n - g) - a))) :=
      (Real.sqrt_mul (div_nonneg hCL (by positivity)) _).symm
    _ = Real.sqrt ((C_L * C_R) / q ^ ((n - g) - k)) := by
      congr 1
      rw [div_mul_div_comm, ← pow_add, hexp]
    _ = Real.sqrt (C_L * C_R) / Real.sqrt (q ^ ((n - g) - k)) :=
      Real.sqrt_div (mul_nonneg hCL hCR) _

omit [Fintype F] in
private theorem adjoinRoot_mk_modByMonic {P : F[X]} (_hP : P.Monic) (f : F[X]) :
    AdjoinRoot.mk P (f %ₘ P) = AdjoinRoot.mk P f := by
  apply AdjoinRoot.mk_eq_mk.mpr
  exact dvd_modByMonic_sub f P

/-- **Unconditional Fixed-Shift Overfull Irreducible Quadratic-Character Bound**:
For ANY two coprime monic irreducibles `P₁, P₂` with `deg P₁ ≤ n`, `deg P₂ ≤ n`,
and `deg P₁ + deg P₂ = n + k` (strictly exceeding the CRT box whenever `k > 0`),
at EVERY prescribed shift `h` and unit slope `slope`, the normalized quadratic
character correlation obeys the unconditional bound `1 / √(q^(n - k))`. -/
theorem overfull_coprime_prime_linear_fixed_shift_bound
    (n k : ℕ) (P₁ P₂ : F[X])
    [Fact (Irreducible P₁)] [Fact (Irreducible P₂)]
    [Fintype (AdjoinRoot P₁)] [Fintype (AdjoinRoot P₂)]
    (hP₁ : P₁.Monic) (hP₂ : P₂.Monic)
    (ha : P₁.natDegree ≤ n) (hb : P₂.natDegree ≤ n)
    (he : P₁.natDegree + P₂.natDegree = n + k)
    (hcop : IsCoprime P₁ P₂)
    (h₂₁ : ringChar (AdjoinRoot P₁) ≠ 2) (h₂₂ : ringChar (AdjoinRoot P₂) ≠ 2)
    (slope : Fˣ) (h : F[X]) :
    |(∑ z : V F n,
        (quadraticChar (AdjoinRoot P₁) (AdjoinRoot.mk P₁ (X ^ n + z.val)) : ℝ) *
        (quadraticChar (AdjoinRoot P₂) (AdjoinRoot.mk P₂ (affine F slope h (X ^ n + z.val))) : ℝ)) /
      (Fintype.card F : ℝ) ^ n| ≤
      1 / Real.sqrt ((Fintype.card F : ℝ) ^ (n - k)) := by
  let q := (Fintype.card F : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  let D₁ : M F P₁.natDegree := ⟨P₁, hP₁, rfl⟩
  let D₂ : M F P₂.natDegree := ⟨P₂, hP₂, rfl⟩
  let L (f : F[X]) : ℝ := (quadraticChar (AdjoinRoot P₁) (AdjoinRoot.mk P₁ f) : ℝ)
  let R (f : F[X]) : ℝ := (quadraticChar (AdjoinRoot P₂) (AdjoinRoot.mk P₂ f) : ℝ)
  have hLmod (f : F[X]) : L (f %ₘ P₁) = L f := by
    simp only [L, adjoinRoot_mk_modByMonic F hP₁ f]
  have hRmod (f : F[X]) : R (f %ₘ P₂) = R f := by
    simp only [R, adjoinRoot_mk_modByMonic F hP₂ f]
  have h1 : AdjoinRoot.mk P₁ P₂ ≠ 0 := by
    intro hz
    have hd : P₁ ∣ P₂ := AdjoinRoot.mk_eq_zero.mp hz
    exact (Fact.out : Irreducible P₁).not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hd)
  have h2 : AdjoinRoot.mk P₂ (C (slope : F) * P₁) ≠ 0 := by
    intro hz
    have hd : P₂ ∣ C (slope : F) * P₁ := AdjoinRoot.mk_eq_zero.mp hz
    have hunit : IsUnit (C (slope : F)) := isUnit_C.mpr slope.isUnit
    have hd' : P₂ ∣ P₁ := (hunit.dvd_mul_left).mp hd
    exact (Fact.out : Irreducible P₂).not_isUnit (hcop.symm.isUnit_of_dvd' dvd_rfl hd')
  have hLeftMean (H : V F k) :
      leftCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ L H =
        (∑ z : V F (n - P₂.natDegree),
          linearQuadratic (AdjoinRoot.mk P₁ P₂) (AdjoinRoot.mk P₁ (X ^ n))
            (AdjoinRoot.mk P₁ (sideCoordinate F n P₂.natDegree k D₂ H z))) /
          q ^ (n - P₂.natDegree) := by
    unfold leftCoordinateMean leftTestCoordinate
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [hLmod]
    simp only [L, linearQuadratic, map_add, map_mul, add_comm]
    rfl
  have hRightMean (H : V F k) :
      rightCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ slope h R H =
        (∑ z : V F (n - P₁.natDegree),
          linearQuadratic (AdjoinRoot.mk P₂ (C (slope : F) * P₁))
            (AdjoinRoot.mk P₂ (C (slope : F) * X ^ n + h))
            (AdjoinRoot.mk P₂ (sideCoordinate F n P₁.natDegree k D₁ (-H) z))) /
          q ^ (n - P₁.natDegree) := by
    unfold rightCoordinateMean rightTestCoordinate
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [hRmod]
    simp only [R, linearQuadratic, affine, mul_add, map_add, map_mul]
    congr 2
    ring
  have hEL_eq :
      (∑ H : V F k, (leftCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ L H) ^ 2) / q ^ k =
        1 / q ^ (n - P₂.natDegree) - 1 / q ^ P₁.natDegree := by
    simp_rw [hLeftMean]
    exact actual_prime_linear_coordinate_energy F n P₂.natDegree k hP₁ D₂ hb he h₂₁
      (AdjoinRoot.mk P₁ P₂) (AdjoinRoot.mk P₁ (X ^ n)) h1
  have hER_eq :
      (∑ H : V F k, (rightCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ slope h R H) ^ 2) / q ^ k =
        1 / q ^ (n - P₁.natDegree) - 1 / q ^ P₂.natDegree := by
    simp_rw [hRightMean]
    have hneg :
        (∑ H : V F k,
          ((∑ z : V F (n - P₁.natDegree),
            linearQuadratic (AdjoinRoot.mk P₂ (C (slope : F) * P₁))
              (AdjoinRoot.mk P₂ (C (slope : F) * X ^ n + h))
              (AdjoinRoot.mk P₂ (sideCoordinate F n P₁.natDegree k D₁ (-H) z))) /
            q ^ (n - P₁.natDegree)) ^ 2) =
        (∑ H : V F k,
          ((∑ z : V F (n - P₁.natDegree),
            linearQuadratic (AdjoinRoot.mk P₂ (C (slope : F) * P₁))
              (AdjoinRoot.mk P₂ (C (slope : F) * X ^ n + h))
              (AdjoinRoot.mk P₂ (sideCoordinate F n P₁.natDegree k D₁ H z))) /
            q ^ (n - P₁.natDegree)) ^ 2) :=
      Equiv.sum_comp (Equiv.neg (V F k)) (fun H =>
        ((∑ z : V F (n - P₁.natDegree),
          linearQuadratic (AdjoinRoot.mk P₂ (C (slope : F) * P₁))
            (AdjoinRoot.mk P₂ (C (slope : F) * X ^ n + h))
            (AdjoinRoot.mk P₂ (sideCoordinate F n P₁.natDegree k D₁ H z))) /
          q ^ (n - P₁.natDegree)) ^ 2)
    rw [hneg]
    exact actual_prime_linear_coordinate_energy F n P₁.natDegree k hP₂ D₁ ha
      (by omega) h₂₂ (AdjoinRoot.mk P₂ (C (slope : F) * P₁))
      (AdjoinRoot.mk P₂ (C (slope : F) * X ^ n + h)) h2
  have hEL :
      (∑ H : V F k, (leftCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ L H) ^ 2) / q ^ k ≤
        1 / q ^ (n - P₂.natDegree) := by
    rw [hEL_eq]
    linarith [show (0 : ℝ) ≤ 1 / q ^ P₁.natDegree by positivity]
  have hER :
      (∑ H : V F k, (rightCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ slope h R H) ^ 2) / q ^ k ≤
        1 / q ^ (n - P₁.natDegree) := by
    rw [hER_eq]
    linarith [show (0 : ℝ) ≤ 1 / q ^ P₂.natDegree by positivity]
  have hcs := fixed_shift_coordinate_abs_le_conditional_energy F n P₁.natDegree P₂.natDegree k
    D₁ D₂ ha hb he hcop slope h L R
  have hsum_eq :
      (∑ z : V F n, L (X ^ n + z.val) * R (affine F slope h (X ^ n + z.val))) =
        ∑ z : V F n, L ((X ^ n + z.val) %ₘ D₁.val) * R ((affine F slope h (X ^ n + z.val)) %ₘ D₂.val) :=
    sum_congr rfl fun z _ => by rw [hLmod, hRmod]
  have hexp : (n - P₂.natDegree) + (n - P₁.natDegree) = n - k := by omega
  have hqk : 0 < q ^ k := pow_pos hq k
  change |(∑ z : V F n, L (X ^ n + z.val) * R (affine F slope h (X ^ n + z.val))) / q ^ n| ≤
    1 / Real.sqrt (q ^ (n - k))
  rw [hsum_eq]
  calc
    _ ≤ (Real.sqrt (∑ H : V F k, (leftCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ L H) ^ 2) *
          Real.sqrt (∑ H : V F k, (rightCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ slope h R H) ^ 2)) /
          q ^ k := hcs
    _ = Real.sqrt ((∑ H : V F k, (leftCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ L H) ^ 2) / q ^ k) *
          Real.sqrt ((∑ H : V F k, (rightCoordinateMean F n P₁.natDegree P₂.natDegree k D₁ D₂ slope h R H) ^ 2) / q ^ k) := by
        rw [Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
          Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
          div_mul_div_comm, Real.mul_self_sqrt hqk.le]
    _ ≤ Real.sqrt (1 / q ^ (n - P₂.natDegree)) * Real.sqrt (1 / q ^ (n - P₁.natDegree)) :=
        mul_le_mul (Real.sqrt_le_sqrt hEL) (Real.sqrt_le_sqrt hER)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 / q ^ (n - P₂.natDegree)) * (1 / q ^ (n - P₁.natDegree))) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt (1 / q ^ (n - k)) := by
        congr 1
        rw [div_mul_div_comm, one_mul, ← pow_add, hexp]
    _ = 1 / Real.sqrt (q ^ (n - k)) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

end OverfullDenominatorBridge

/-! ## Section 4: Rank-Adapted Majorant Signed Deweighting & Subset Weights -/

section RankAdaptedDeweighting

variable {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]

/-- **Rank-Adapted Majorant `L¹` Deweighting** (repairing the naive `√ρ` loss of
`main.tex` line 439): When each rank band `g_b` admits a rough majorant
`W_b ≥ 1_R` whose weighted second moment satisfies `𝔼[W_b |g_b|²] ≤ M_b ρ τ_b`
with `ρ = 𝔼[1_R]`, Cauchy--Schwarz preserves the **exact linear factor `ρ`**. -/
theorem rank_adapted_majorant_l1_deweight (B : Finset ι)
    (rough : Ω → ℝ) (g : Ω → ℝ) (gb : ι → Ω → ℝ) (W : ι → Ω → ℝ)
    (M τ : ι → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ)
    (hrough0 : ∀ x, 0 ≤ rough x) (hrough1 : ∀ x, rough x ≤ 1)
    (hroughMean : (𝔼 x : Ω, rough x) = ρ)
    (hdecomp : ∀ x, g x = ∑ b ∈ B, gb b x)
    (hMaj : ∀ b ∈ B, ∀ x, rough x ≤ W b x)
    (_hM : ∀ b ∈ B, 0 ≤ M b) (_hτ : ∀ b ∈ B, 0 ≤ τ b)
    (hL2 : ∀ b ∈ B, (𝔼 x : Ω, W b x * (gb b x) ^ 2) ≤ M b * ρ * τ b) :
    (𝔼 x : Ω, rough x * |g x|) ≤ ρ * ∑ b ∈ B, Real.sqrt (M b * τ b) := by
  have hband (b : ι) (hb : b ∈ B) :
      (𝔼 x : Ω, rough x * |gb b x|) ≤ ρ * Real.sqrt (M b * τ b) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcs_sum := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset Ω)
      (fun x => Real.sqrt (rough x)) (fun x => Real.sqrt (rough x) * |gb b x|)
    have hcs : (𝔼 x : Ω, rough x * |gb b x|) ≤
        Real.sqrt (𝔼 x : Ω, rough x) * Real.sqrt (𝔼 x : Ω, rough x * (gb b x) ^ 2) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        Fintype.expect_eq_sum_div_card,
        Real.sqrt_div (sum_nonneg fun x _ => hrough0 x),
        Real.sqrt_div (sum_nonneg fun x _ => mul_nonneg (hrough0 x) (sq_nonneg _)),
        div_mul_div_comm, Real.mul_self_sqrt hcard_pos.le]
      apply div_le_div_of_nonneg_right _ hcard_pos.le
      calc
        ∑ x : Ω, rough x * |gb b x|
            = ∑ x : Ω, Real.sqrt (rough x) * (Real.sqrt (rough x) * |gb b x|) := by
              refine sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, Real.mul_self_sqrt (hrough0 x)]
        _ ≤ Real.sqrt (∑ x : Ω, (Real.sqrt (rough x)) ^ 2) *
              Real.sqrt (∑ x : Ω, (Real.sqrt (rough x) * |gb b x|) ^ 2) := hcs_sum
        _ = Real.sqrt (∑ x : Ω, rough x) *
              Real.sqrt (∑ x : Ω, rough x * (gb b x) ^ 2) := by
              congr 1
              · congr 1
                exact sum_congr rfl fun x _ => Real.sq_sqrt (hrough0 x)
              · congr 1
                refine sum_congr rfl fun x _ => ?_
                rw [mul_pow, Real.sq_sqrt (hrough0 x), sq_abs]
    have hleW : (𝔼 x : Ω, rough x * (gb b x) ^ 2) ≤ 𝔼 x : Ω, W b x * (gb b x) ^ 2 :=
      Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (hMaj b hb x) (sq_nonneg _)
    have hcs' : (𝔼 x : Ω, rough x * |gb b x|) ≤
        Real.sqrt ρ * Real.sqrt (𝔼 x : Ω, rough x * (gb b x) ^ 2) := by
      rwa [hroughMean] at hcs
    calc
      (𝔼 x : Ω, rough x * |gb b x|)
          ≤ Real.sqrt ρ * Real.sqrt (M b * ρ * τ b) :=
            hcs'.trans (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (hleW.trans (hL2 b hb))) (Real.sqrt_nonneg _))
      _ = Real.sqrt ρ * (Real.sqrt ρ * Real.sqrt (M b * τ b)) := by
            congr 1
            rw [show M b * ρ * τ b = ρ * (M b * τ b) by ring, Real.sqrt_mul hρ]
      _ = (Real.sqrt ρ * Real.sqrt ρ) * Real.sqrt (M b * τ b) := by ring
      _ = ρ * Real.sqrt (M b * τ b) := by rw [Real.mul_self_sqrt hρ]
  have _ := hrough1
  calc
    (𝔼 x : Ω, rough x * |g x|)
        ≤ 𝔼 x : Ω, ∑ b ∈ B, rough x * |gb b x| := by
          refine Finset.expect_le_expect fun x _ => ?_
          rw [hdecomp x, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hrough0 x)
    _ = ∑ b ∈ B, 𝔼 x : Ω, rough x * |gb b x| := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ b ∈ B, ρ * Real.sqrt (M b * τ b) := sum_le_sum hband
    _ = ρ * ∑ b ∈ B, Real.sqrt (M b * τ b) := by rw [← mul_sum]

omit [Nonempty Ω] in
/-- **Signed Deweighting with Arbitrary Bounded Subset-Dependent Weights**:
Combines the good-row inversion `a(x) = 1 / g_proj(x)` (`‖a‖_∞ ≤ γ⁻¹`),
rank-adapted `L¹` deweighting (`ε_deweight * ρ`), pointwise block upper-sieve
replacement `W₀ ≥ 1_R` (`δ_sieve * ρ`), and the `j`-dependent Pellet/Fourier
bound `ε_pellet`. Crucially, any bounded subset-dependent weight `c_S` (such as
`μ(S)(1 - c - Σ(S))` after eq. (2.5)) passes cleanly through, and `j`-dependent
Fourier norms enter only `ε_pellet`. -/
theorem signed_deweighting_with_subset_weight
    (c_S : ℝ) (C : ℝ) (hc : |c_S| ≤ C)
    (rough W₀ F g gProj a : Ω → ℝ)
    (γ Gmax ρ ε_deweight δ_sieve ε_pellet : ℝ)
    (hC : 0 ≤ C) (hγ : 0 < γ) (hGmax : 0 ≤ Gmax)
    (hrough0 : ∀ x, 0 ≤ rough x)
    (hW₀ : ∀ x, rough x ≤ W₀ x)
    (hF : ∀ x, |F x| ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hgMax : ∀ x, g x ≤ Gmax)
    (ha0 : ∀ x, 0 ≤ a x) (haMax : ∀ x, a x ≤ γ⁻¹)
    (hinv : ∀ x, a x * gProj x = 1)
    (hDeweight : (𝔼 x : Ω, rough x * |g x - gProj x|) ≤ ε_deweight * ρ)
    (hSieve : (𝔼 x : Ω, (W₀ x - rough x)) ≤ δ_sieve * ρ)
    (hPellet : |𝔼 x : Ω, W₀ x * F x * a x * g x| ≤ ε_pellet) :
    |c_S * (𝔼 x : Ω, rough x * F x)| ≤
      C * (γ⁻¹ * ε_deweight * ρ + γ⁻¹ * Gmax * δ_sieve * ρ + ε_pellet) := by
  have h1 : |𝔼 x : Ω, (rough x * F x - rough x * F x * a x * g x)| ≤ γ⁻¹ * ε_deweight * ρ := by
    have hpt (x : Ω) :
        |rough x * F x - rough x * F x * a x * g x| ≤ γ⁻¹ * (rough x * |g x - gProj x|) := by
      have hid : rough x * F x - rough x * F x * a x * g x =
          -(rough x * F x * a x * (g x - gProj x)) := by
        have h1x := hinv x
        linear_combination -(rough x * F x) * h1x
      rw [hid, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hrough0 x), abs_of_nonneg (ha0 x)]
      have hFa : |F x| * a x ≤ 1 * γ⁻¹ :=
        mul_le_mul (hF x) (haMax x) (ha0 x) zero_le_one
      have hFa' : rough x * |F x| * a x ≤ γ⁻¹ * rough x := by
        nlinarith [hrough0 x, hFa]
      calc
        rough x * |F x| * a x * |g x - gProj x|
            ≤ (γ⁻¹ * rough x) * |g x - gProj x| :=
              mul_le_mul_of_nonneg_right hFa' (abs_nonneg _)
        _ = γ⁻¹ * (rough x * |g x - gProj x|) := by ring
    calc
      |𝔼 x : Ω, (rough x * F x - rough x * F x * a x * g x)|
          ≤ 𝔼 x : Ω, |rough x * F x - rough x * F x * a x * g x| :=
            by simpa only [Real.norm_eq_abs] using
              (RCLike.norm_expect_le (K := ℝ) (s := univ)
                (f := fun x : Ω => rough x * F x - rough x * F x * a x * g x))
      _ ≤ 𝔼 x : Ω, γ⁻¹ * (rough x * |g x - gProj x|) :=
            Finset.expect_le_expect fun x _ => hpt x
      _ = γ⁻¹ * 𝔼 x : Ω, rough x * |g x - gProj x| := by
            rw [← Finset.mul_expect]
      _ ≤ γ⁻¹ * (ε_deweight * ρ) :=
            mul_le_mul_of_nonneg_left hDeweight (inv_nonneg.mpr hγ.le)
      _ = γ⁻¹ * ε_deweight * ρ := by ring
  have h2 : |𝔼 x : Ω, (rough x * F x * a x * g x - W₀ x * F x * a x * g x)| ≤
      γ⁻¹ * Gmax * δ_sieve * ρ := by
    have hpt (x : Ω) :
        |rough x * F x * a x * g x - W₀ x * F x * a x * g x| ≤
          γ⁻¹ * Gmax * (W₀ x - rough x) := by
      have hid : rough x * F x * a x * g x - W₀ x * F x * a x * g x =
          -((W₀ x - rough x) * (F x * a x * g x)) := by ring
      have hdiff0 : 0 ≤ W₀ x - rough x := sub_nonneg.mpr (hW₀ x)
      rw [hid, abs_neg, abs_mul, abs_of_nonneg hdiff0, abs_mul, abs_mul,
        abs_of_nonneg (ha0 x), abs_of_nonneg (hg0 x)]
      have hFag : |F x| * a x * g x ≤ γ⁻¹ * Gmax := by
        have h1' : |F x| * a x ≤ γ⁻¹ := by
          simpa only [one_mul] using mul_le_mul (hF x) (haMax x) (ha0 x) zero_le_one
        exact mul_le_mul h1' (hgMax x) (hg0 x) (inv_nonneg.mpr hγ.le)
      calc
        (W₀ x - rough x) * (|F x| * a x * g x)
            ≤ (W₀ x - rough x) * (γ⁻¹ * Gmax) :=
              mul_le_mul_of_nonneg_left hFag hdiff0
        _ = γ⁻¹ * Gmax * (W₀ x - rough x) := by ring
    calc
      |𝔼 x : Ω, (rough x * F x * a x * g x - W₀ x * F x * a x * g x)|
          ≤ 𝔼 x : Ω, |rough x * F x * a x * g x - W₀ x * F x * a x * g x| :=
            by simpa only [Real.norm_eq_abs] using
              (RCLike.norm_expect_le (K := ℝ) (s := univ)
                (f := fun x : Ω => rough x * F x * a x * g x - W₀ x * F x * a x * g x))
      _ ≤ 𝔼 x : Ω, γ⁻¹ * Gmax * (W₀ x - rough x) :=
            Finset.expect_le_expect fun x _ => hpt x
      _ = γ⁻¹ * Gmax * 𝔼 x : Ω, (W₀ x - rough x) := by
            rw [← Finset.mul_expect]
      _ ≤ γ⁻¹ * Gmax * (δ_sieve * ρ) :=
            mul_le_mul_of_nonneg_left hSieve (mul_nonneg (inv_nonneg.mpr hγ.le) hGmax)
      _ = γ⁻¹ * Gmax * δ_sieve * ρ := by ring
  have htri : |𝔼 x : Ω, rough x * F x| ≤
      γ⁻¹ * ε_deweight * ρ + γ⁻¹ * Gmax * δ_sieve * ρ + ε_pellet := by
    have hsplit : (𝔼 x : Ω, rough x * F x) =
        (𝔼 x : Ω, (rough x * F x - rough x * F x * a x * g x)) +
        (𝔼 x : Ω, (rough x * F x * a x * g x - W₀ x * F x * a x * g x)) +
        (𝔼 x : Ω, W₀ x * F x * a x * g x) := by
      simp only [Finset.expect_sub_distrib]
      ring
    rw [hsplit]
    calc
      |(𝔼 x : Ω, (rough x * F x - rough x * F x * a x * g x)) +
          (𝔼 x : Ω, (rough x * F x * a x * g x - W₀ x * F x * a x * g x)) +
          (𝔼 x : Ω, W₀ x * F x * a x * g x)|
          ≤ |(𝔼 x : Ω, (rough x * F x - rough x * F x * a x * g x)) +
              (𝔼 x : Ω, (rough x * F x * a x * g x - W₀ x * F x * a x * g x))| +
            |𝔼 x : Ω, W₀ x * F x * a x * g x| := abs_add_le _ _
      _ ≤ |𝔼 x : Ω, (rough x * F x - rough x * F x * a x * g x)| +
          |𝔼 x : Ω, (rough x * F x * a x * g x - W₀ x * F x * a x * g x)| +
          |𝔼 x : Ω, W₀ x * F x * a x * g x| := by
            linarith [abs_add_le
              (𝔼 x : Ω, (rough x * F x - rough x * F x * a x * g x))
              (𝔼 x : Ω, (rough x * F x * a x * g x - W₀ x * F x * a x * g x))]
      _ ≤ γ⁻¹ * ε_deweight * ρ + γ⁻¹ * Gmax * δ_sieve * ρ + ε_pellet := by
            linarith
  rw [abs_mul]
  exact mul_le_mul hc htri (abs_nonneg _) hC

end RankAdaptedDeweighting

end
end OddTwin.Certs.Prop23FixedShiftBridge
