module

public import OddTwin.Track2.SawinShortMarkPointwise
public import OddTwin.Track2.SawinCRTResidue
public import OddTwin.Track2.SawinOuterCounting

@[expose] public section

open Polynomial
open OddTwin.SawinCRTResidue OddTwin.SawinOuterCounting
open OddTwin.SawinPackedMarkInput OddTwin.SawinLongMark OddTwin.SawinShortMarkPointwise
open OddTwin.Certs OddTwin.Certs.Section5
open scoped BigOperators Classical

namespace OddTwin.SawinLawfulShell

variable {F : Type*} [Field F] [Fintype F]

/-- An actual deconvolved degree-cell row, before identifying the unit residue.
The coefficient represents the fixed outer sieve signs; no inner weight is permitted. -/
noncomputable def shell (n N a d : ℕ) (T K W h : F[X])
    (outer : Finset (OddTwin.M F a)) (coef : OddTwin.M F a → ℝ) : ℝ :=
  (∑ A ∈ outer, coef A * ∑ Y : OddTwin.M F N,
    if (A.1 * W) ∣ (T * K) * Y.1 - h then gamma F d Y.1 else 0) /
      (Fintype.card F : ℝ) ^ n

/-- A real aggregate over all retained outer monic factors, after the actual
CRT and monic count. Valid for every h satisfying the row conditions, with
no requirement that h have degree less than n. -/
theorem shell_bound (HActa : ShortMarkProgressionBound F)
    {M : ℝ} (hM : M < Real.log (Fintype.card F : ℝ)) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (n N a d : ℕ) (T K W h : F[X]),
      ∀ (outer : Finset (OddTwin.M F a)) (coef : OddTwin.M F a → ℝ),
      let m := a + W.natDegree
      N ≤ n → 2 ≤ m → m < N → d < m →
      W.Monic → Squarefree W → IsCoprime h W →
      (∀ A ∈ outer, Squarefree A.1 ∧ IsCoprime A.1 W ∧
        IsCoprime h A.1 ∧ IsCoprime T (A.1 * W) ∧ IsCoprime K (A.1 * W) ∧ |coef A| ≤ 1) →
      1 / 3 ≤ 1 - (m : ℝ) / N →
      sawinPsi ((d : ℝ) / N) (1 - (m : ℝ) / N) ≤ M →
      |shell n N a d T K W h outer coef| ≤
        2 * (1 + 2 * (N : ℝ) * Real.sqrt (Fintype.card F : ℝ)) *
          Real.exp (-(Real.log (Fintype.card F : ℝ) - M) / 6 * (N : ℝ)) +
        B * (Fintype.card F : ℝ) ^ (-(N : ℝ) / 4) := by
  obtain ⟨B, hB, hp⟩ := shortMark_pointwise_after_normalization HActa hM
  refine ⟨B,hB,?_⟩
  intro n N a d T K W h outer coef m hN hm hmn hd hWm hWsq hhW hout hv hψ
  let q : ℝ := Fintype.card F
  let R : ℝ := 2 * (1 + 2 * (N : ℝ) * Real.sqrt q) *
    Real.exp (-(Real.log q - M) / 6 * (N : ℝ)) + B * q ^ (-(N : ℝ) / 4)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hcard : (outer.card : ℝ) ≤ q ^ a := by
    have hc := Finset.card_le_univ outer
    rw [OddTwin.card_M] at hc
    dsimp [q]
    exact_mod_cast hc
  let z (A : OddTwin.M F a) := coef A * ∑ Y : OddTwin.M F N,
    if (A.1 * W) ∣ (T * K) * Y.1 - h then gamma F d Y.1 else 0
  have hz : ∀ A ∈ outer, ‖z A‖ ≤ q ^ (N - m) * R := by
    intro A hA
    obtain ⟨hAsq,hAW,hhA,hT,hK,hcoef⟩ := hout A hA
    obtain ⟨b,hb,he⟩ := product_modulus_unit_residue hhA hhW hT hK
    have hdeg : (A.1 * W).natDegree = m := by
      rw [A.2.1.natDegree_mul hWm, A.2.2]
    have hg := hp N m d hm hmn hd (A.1 * W) b
      (A.2.1.mul hWm) (squarefree_assembled hAsq hWsq hAW) hdeg hb hv hψ
    change |atResidue F N d (A.1 * W) b| / q ^ (N - m) ≤ R at hg
    have hg' := (div_le_iff₀ (pow_pos hq0 (N - m))).mp hg
    have hz' : z A = coef A * atResidue F N d (A.1 * W) b := by
      unfold z atResidue
      simp_rw [he]
    rw [hz', Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ 1 * |atResidue F N d (A.1 * W) b| :=
        mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ ≤ q ^ (N - m) * R := by simpa only [one_mul, mul_comm] using hg'
  have hs := absorb_outer_cofactors outer z hq hR n N a W.natDegree hN hmn.le hcard hz
  rw [Real.norm_eq_abs] at hs
  unfold shell
  change |(∑ i ∈ outer, z i) / q ^ n| ≤ R
  rw [abs_div, abs_of_nonneg (pow_nonneg hq0.le _)]
  exact hs

#print axioms shell_bound

end OddTwin.SawinLawfulShell
