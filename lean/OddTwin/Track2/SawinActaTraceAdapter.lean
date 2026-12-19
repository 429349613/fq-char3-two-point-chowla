module

public import OddTwin.Track2.SawinLongMark
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open Polynomial
open OddTwin.SawinPackedMarkInput OddTwin.SawinLongMark
open scoped BigOperators Classical

namespace OddTwin.SawinActaTraceAdapter

variable (F : Type*) [Field F] [Fintype F]

/-- The conclusion of Acta Thm. 1.7 on the selected two-block representations,
with their *actual* trace values and constants as inputs. It says nothing about
the proof of Acta's geometric estimate. -/
def ActaTraceBound
    (traceWeight : ℕ → ℕ → F[X] → ℂ) (C₁ C₂ : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ (N m d : ℕ), 2 ≤ m → m ≤ N → d < m →
    ∀ (g a : F[X]), g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
      ‖(∑ Y : OddTwin.M F N, if g ∣ (Y : F[X]) - a then traceWeight N d Y else 0) -
        (∑ Y : OddTwin.M F N, if IsCoprime (Y : F[X]) g then traceWeight N d Y else 0) /
          (totient F m g : ℂ)‖ ≤
        2 * (C₁ N m d + C₂ N m d * Real.sqrt (Fintype.card F : ℝ)) *
          (Fintype.card F : ℝ) ^ (((N - m : ℕ) : ℝ) / 2)

/-- Exact arithmetic adapter after proving the separate ordering-orbit trace
identification and the scalar-extension/Schur–Weyl constant identities.
The two blocks contribute the constant sign (-1)^(N-d), which drops from the
absolute value. No averaging across residues or shifts enters this passage. -/
theorem shortMark_of_ActaTraceBound
    (w : ℕ → ℕ → F[X] → ℂ) (C₁ C₂ : ℕ → ℕ → ℕ → ℝ)
    (Htrace : ∀ (N d : ℕ), d ≤ N → ∀ Y : OddTwin.M F N,
      w N d Y = (-1 : ℂ) ^ (N - d) * (gamma F d Y : ℂ))
    (HC₁ : ∀ (N m d : ℕ), 2 ≤ m → m ≤ N → d < m →
      C₁ N m d = (OddTwin.Certs.SchurWeyl.actualSawinC1 ℚ m N d : ℝ))
    (HC₂ : ∀ (N m d : ℕ), 2 ≤ m → m ≤ N → d < m →
      C₂ N m d = (OddTwin.Certs.Section5.actualSawinC2 m N d : ℝ))
    (HActa : ActaTraceBound F w C₁ C₂) :
    ShortMarkProgressionBound F := by
  intro N m d hm hmN hd g a hg hsq hdeg ha
  let s : ℂ := (-1 : ℂ) ^ (N - d)
  have hs : ‖s‖ = 1 := by simp [s, norm_pow]
  have h₁ :
      (∑ Y : OddTwin.M F N, if g ∣ (Y : F[X]) - a then w N d Y else 0) =
        s * (atResidue F N d g a : ℂ) := by
    unfold atResidue
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Y _
    split_ifs <;> simp [s, Htrace N d (hd.le.trans hmN) Y]
  have h₂ :
      (∑ Y : OddTwin.M F N, if IsCoprime (Y : F[X]) g then w N d Y else 0) =
        s * (sumCoprime F N d g : ℂ) := by
    unfold sumCoprime
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Y _
    split_ifs <;> simp [s, Htrace N d (hd.le.trans hmN) Y]
  have h := HActa N m d hm hmN hd g a hg hsq hdeg ha
  rw [h₁, h₂, mul_div_assoc, ← mul_sub, norm_mul, hs, one_mul,
    HC₁ N m d hm hmN hd, HC₂ N m d hm hmN hd] at h
  have he : (discrepancy F N m d g a : ℂ) =
      (atResidue F N d g a : ℂ) - (sumCoprime F N d g : ℂ) / (totient F m g : ℂ) := by
    simp [discrepancy]
  rw [← he, Complex.norm_real] at h
  exact h

#print axioms shortMark_of_ActaTraceBound

end OddTwin.SawinActaTraceAdapter
