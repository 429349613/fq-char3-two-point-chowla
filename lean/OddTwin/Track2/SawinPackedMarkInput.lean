module

public import OddTwin.Certs.Section5LargeOddAssembly
import Mathlib.Tactic.FieldSimp

/-!
Precise arithmetic interface for the application of Sawin, Acta Math. 233
(2024), Theorem 1.7 to the two-block mark. This is narrower than Sawin's theorem
and distinct from the downstream all-shifts SawinProgressionInput.
-/

@[expose] public section

open Polynomial Filter
open scoped BigOperators Classical ENNReal

namespace OddTwin.SawinPackedMarkInput

variable (F : Type*) [Field F] [Fintype F]

/-- A finite sum over the monic degree-d divisors, each counted once. -/
noncomputable def gamma (d : ℕ) (Y : F[X]) : ℝ :=
  ∑ J : OddTwin.M F d, if (J : F[X]) ∣ Y then (OddTwin.moebius F (Y / J) : ℝ) else 0

/-- Number of unit residues modulo monic g, enumerated by representatives of degree < m. -/
noncomputable def totient (m : ℕ) (g : F[X]) : ℕ :=
  (Finset.univ.filter (fun r : OddTwin.V F m => IsCoprime (r : F[X]) g)).card

noncomputable def atResidue (n d : ℕ) (g a : F[X]) : ℝ :=
  ∑ Y : OddTwin.M F n, if g ∣ (Y : F[X]) - a then gamma F d Y else 0

noncomputable def sumCoprime (n d : ℕ) (g : F[X]) : ℝ :=
  ∑ Y : OddTwin.M F n, if IsCoprime (Y : F[X]) g then gamma F d Y else 0

noncomputable def discrepancy (n m d : ℕ) (g a : F[X]) : ℝ :=
  atResidue F n d g a - sumCoprime F n d g / (totient F m g : ℝ)

/-- Sawin's progression inequality specialized to the induced representation for gamma.
This is a proposition to prove, not a hypothesis assumed globally. -/
def MarkProgressionBound : Prop :=
  ∀ (n m d : ℕ), 2 ≤ m → m ≤ n → d ≤ n →
    ∀ (g a : F[X]), g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
      |discrepancy F n m d g a| ≤
        2 * ((OddTwin.Certs.SchurWeyl.actualSawinC1 ℚ m n d : ℝ) +
          (OddTwin.Certs.Section5.actualSawinC2 m n d : ℝ) *
            Real.sqrt (Fintype.card F : ℝ)) *
        (Fintype.card F : ℝ) ^ (((n - m : ℕ) : ℝ) / 2)

/-- Algebraic link from the raw progression bound to the exact normalized quantity
in Section5LargeOddAssembly. Does not assert the all-shifts geometric/sieve reduction. -/
theorem normalized_of_markProgressionBound (H : MarkProgressionBound F)
    {n m d : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ n)
    {g a : F[X]} (hgm : g.Monic) (hgs : Squarefree g) (hdeg : g.natDegree = m)
    (ha : IsCoprime a g) :
    |discrepancy F n m d g a| / (Fintype.card F : ℝ) ^ (n - m : ℕ) ≤
      OddTwin.Certs.Section5.sawinNormalizedError (Fintype.card F : ℝ) n m d := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hb := H n m d hm hmn hd g a hgm hgs hdeg ha
  apply (div_le_div_of_nonneg_right hb (by positivity)).trans
  unfold OddTwin.Certs.Section5.sawinNormalizedError
  change _ / (q ^ (n - m : ℕ)) ≤ _
  rw [← Real.rpow_natCast, mul_div_assoc, ← Real.rpow_sub hq]
  have he : (((n - m : ℕ) : ℝ) / 2 - (↑(n - m) : ℝ)) = -((↑(n - m) : ℝ)) / 2 := by ring
  rw [he]

/-- The current downstream bridge is already implied by E = 0, for any region.
Together with the verified positive margin this gives a precise equivalence. -/
theorem reduction_of_E_eq_zero (R : ℝ → ℝ → Prop) (hE : OddTwin.E F = 0) :
    OddTwin.Certs.Section5.SawinProgressionInput F R := by
  constructor
  intro ε hε
  refine ⟨0, le_rfl, ?_⟩
  have hlt : OddTwin.E F < ENNReal.ofReal ε := by rwa [hE, ENNReal.ofReal_pos]
  have hev : ∀ᶠ n in atTop, OddTwin.uniformRelativeError F n < ENNReal.ofReal ε :=
    Filter.eventually_lt_of_limsup_lt hlt
  filter_upwards [hev] with n hn slope h hh
  have hle : ENNReal.ofReal (OddTwin.relativeError F n slope h) ≤
      OddTwin.uniformRelativeError F n := by
    unfold OddTwin.uniformRelativeError
    exact le_iSup_of_le slope (le_iSup_of_le ⟨h, hh⟩ le_rfl)
  simpa using ((ENNReal.ofReal_lt_ofReal_iff hε).mp (hle.trans_lt hn)).le

theorem large_reduction_iff_E_eq_zero (hq : 1087 ≤ Fintype.card F) :
    OddTwin.Certs.Section5.SawinProgressionInput F
      OddTwin.Certs.entropyResidualLarge ↔ OddTwin.E F = 0 :=
  ⟨OddTwin.Certs.Section5.theorem_5_3_large_odd F hq, reduction_of_E_eq_zero F _⟩

theorem five_reduction_iff_E_eq_zero (hq : Fintype.card F = 625) :
    OddTwin.Certs.Section5.SawinProgressionInput F
      OddTwin.Certs.entropyResidualFive ↔ OddTwin.E F = 0 :=
  ⟨OddTwin.Certs.Section5.theorem_5_3_char_five_625 F hq, reduction_of_E_eq_zero F _⟩

#print axioms normalized_of_markProgressionBound
#print axioms reduction_of_E_eq_zero
#print axioms large_reduction_iff_E_eq_zero
#print axioms five_reduction_iff_E_eq_zero

end OddTwin.SawinPackedMarkInput
