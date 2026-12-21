import ChenPos.AppStripCheck
import ChenPos.RampDefs

/-!
# Appendix A Real Integrals `I₀*..I₃*` & Strip Bound Definitions (Author: nap)
Defines `UReal`, `H2Real`, `TReal`, `J1Real`, `J2Real`, `LReal`, `I0Real..I3Real`,
and `stripBoundReal` over `ℝ` using true `M0` and `Real.log`.
-/

open scoped BigOperators
open Finset Real

namespace ChenPos

noncomputable def UReal (x t : ℝ) : ℝ := M0 ((4998 / 10000 - x) / (2 * (zA : ℝ) * t))
noncomputable def H2Real (x : ℝ) : ℝ := ((cA : ℝ) - x) ^ 2 / 2 + (rpA : ℝ) ^ 2 / 24
def tPt (k : ℕ) : ℚ := BA + (k : ℚ) * (CA - BA) / 5

noncomputable def TReal (U : ℝ → ℝ) (J : ℝ) (H : ℝ → ℝ) : ℝ :=
  (J - H (tPt 0 : ℝ)) * U (tPt 0 : ℝ) +
  (H (tPt 0 : ℝ) - H (tPt 1 : ℝ)) * U (tPt 1 : ℝ) +
  (H (tPt 1 : ℝ) - H (tPt 2 : ℝ)) * U (tPt 2 : ℝ) +
  (H (tPt 2 : ℝ) - H (tPt 3 : ℝ)) * U (tPt 3 : ℝ) +
  (H (tPt 3 : ℝ) - H (tPt 4 : ℝ)) * U (tPt 4 : ℝ) +
  (H (tPt 4 : ℝ) - H (tPt 5 : ℝ)) * U (tPt 5 : ℝ) +
  H (CA : ℝ) * U (AA : ℝ)

noncomputable def J1Real (t : ℝ) : ℝ :=
  TReal (fun x => UReal (x + t * (zA : ℝ)) (max t (betaA : ℝ))) (2 * (m1A : ℝ)) (fun x => (cA : ℝ) - x)

noncomputable def J2Real (t : ℝ) : ℝ :=
  (2 * (gammaA : ℝ) + 1) * UReal ((BA : ℝ) + 2 * t * (zA : ℝ)) (max t 1) +
  |1 - (etaA : ℝ)| * UReal ((CA : ℝ) + (rpA : ℝ) + 2 * t * (zA : ℝ)) (max t 1) +
  (etaA : ℝ) * UReal ((AA : ℝ) + 2 * t * (zA : ℝ)) (max t 1)

noncomputable def LReal (x lv : ℝ) : ℝ := if x ≤ lv then x / lv else 1 + Real.log (x / lv)

noncomputable def I0Real : ℝ :=
  (568 / 1000 : ℝ) / ((alphaA : ℝ) * (zA : ℝ)) ^ 2 * TReal (fun x => UReal x (alphaA : ℝ)) (H1A : ℝ) H2Real

noncomputable def I1Real : ℝ :=
  (568 / 1000 : ℝ) / (zA : ℝ) *
    ((∑ k ∈ Finset.range 5, ((betaA : ℝ) / 5) / (betaA : ℝ) ^ 2 * J1Real ((k + 1 : ℝ) * (betaA : ℝ) / 5)) +
     (∑ k ∈ Finset.range 5,
       (1 / ((betaA : ℝ) + (k : ℝ) * ((alphaA : ℝ) - (betaA : ℝ)) / 5) -
        1 / ((betaA : ℝ) + (k + 1 : ℝ) * ((alphaA : ℝ) - (betaA : ℝ)) / 5)) *
       J1Real ((betaA : ℝ) + (k + 1 : ℝ) * ((alphaA : ℝ) - (betaA : ℝ)) / 5)))

noncomputable def I2Real : ℝ :=
  (568 / 1000 : ℝ) *
    ((∑ k ∈ Finset.range 5, (((k + 1 : ℝ) / 5) ^ 2 - ((k : ℝ) / 5) ^ 2) / 2 * J2Real ((k + 1 : ℝ) / 5)) +
     (∑ k ∈ Finset.range 5,
       Real.log ((1 + (k + 1 : ℝ) * ((betaA : ℝ) - 1) / 5) / (1 + (k : ℝ) * ((betaA : ℝ) - 1) / 5)) *
       J2Real (1 + (k + 1 : ℝ) * ((betaA : ℝ) - 1) / 5)))

noncomputable def I3Real : ℝ :=
  (568 / 1000 : ℝ) *
    ((2 * (gammaA : ℝ) + 1) * min (16 * (1 - Real.log 2) ^ 2) (UReal ((BA : ℝ) + 3 * (zA : ℝ)) 1) *
        LReal (zA : ℝ) (rA : ℝ) +
     (|1 - (etaA : ℝ)| + (etaA : ℝ)) *
        (M0 (3 / 2) * LReal ((zA : ℝ) / 2) (rpA : ℝ) + 16 * (1 - Real.log 2) ^ 2 * Real.log 2))

noncomputable def stripBoundReal : ℝ :=
  (I0Real + I1Real + I2Real + I3Real) * (568 / 1000 : ℝ) ^ 2 / (dA : ℝ) ^ 2 * (1 / 100) *
    (495 / 1000 - (cA : ℝ))

def TBoundQ (us : List ℕ) (J : ℚ) (hs : List ℚ) : ℚ :=
  match us, hs with
  | [u0,u1,u2,u3,u4,u5,u6], [h0,h1,h2,h3,h4,h5] =>
    (J - h0) * (u0 : ℚ) / 100000 + (h0 - h1) * (u1 : ℚ) / 100000 +
    (h1 - h2) * (u2 : ℚ) / 100000 + (h2 - h3) * (u3 : ℚ) / 100000 +
    (h3 - h4) * (u4 : ℚ) / 100000 + (h4 - h5) * (u5 : ℚ) / 100000 +
    h5 * (u6 : ℚ) / 100000
  | _, _ => 0

end ChenPos
