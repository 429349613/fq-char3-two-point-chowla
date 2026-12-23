module

public import OddTwin.Core.Basic
public import OddTwin.Core.MainTheoremAssembly
public import OddTwin.Core.Char3ClosureAssembly
public import OddTwin.Certs.Section5DrinfeldFree
public import OddTwin.Track4.O41ToO30PureDrinfeldBridge

/-!
# Unified Layered Master Closure for Theorem 1.1

Author: nap

This module packages the three independent dependency layers of the Theorem 1.1
formalization into a single top-level audit entry point with zero custom `axiom`
declarations, zero `sorry`, zero `admit`, and zero `native_decide`.

## Epistemic Boundary (What Is Proved vs. What Remains Typed Input)

1. **Layer 1 — Zero External Classical Megatheorems (`theorem_1_1_zero_external_layer`)**:
   Uses neither Sawin (2024) nor Drinfeld (1983/1988).
   - Characteristic 3 (`CharP F 3`): given the explicit typed discrepancy/analytic
     interface `OddTwin.Char3ClosureAssembly.Char3AnalyticInputs F`, yields
     `OddTwin.E F = 0`, exact `1 ± ε` Hardy–Littlewood asymptotics, uniform positivity
     of `pairCount`, and asymptotic existence of twin primes (`slope = 1`) and
     same-degree binary Goldbach representations (`slope = -1`).
   - All-odd 8-box bridge: given `OddTwin.E F ≤ ENNReal.ofReal eightBoxErrorBound`,
     yields the `0.263842 - ε` uniform lower bound and asymptotic existence for
     both twin primes and same-degree binary Goldbach.
   - All-odd zero-automorphic baseline bridge: given
     `OddTwin.E F ≤ ENNReal.ofReal zeroAutoErrorBound`, certifies
     `98352 / 100000 < 1 - zeroAutoErrorBound` (`> 98.352%`), `E F < 1`, the
     `1 - (zeroAutoErrorBound + ε)` lower bound, and asymptotic existence.

2. **Layer 2 — Single Classical Input: Sawin (2024), Zero Drinfeld (`theorem_1_1_part3_sawin_only`)**:
   Delegates directly to `OddTwin.Certs.Section5DrinfeldFree.exact_asymptotics_part3_drinfeld_free`.
   - `q ≥ 1087` with `SawinProgressionInput F zeroAutoResidualLarge`, or
   - `q = 625` with `SawinProgressionInput F zeroAutoResidualFive`,
   yields `OddTwin.E F = 0` together with exact `1 ± ε` asymptotics and asymptotic
   existence for twin primes and same-degree binary Goldbach.
   Layer 2 has zero `PGL2Deleted` and zero `Drinfeld` dependency anywhere in its
   statement or proof cone.

3. **Layer 3 — Single Classical Input: Drinfeld (1983/1988) (`theorem_1_1_drinfeld_layer`)**:
   - Unconditional in-tree Lemma 3.3 horocycle multiplicity bound
     `OddTwin.Track4.O41ToO30PureDrinfeldBridge.horocycle_multiplicity_bound`.
   - Pure single-point classical automorphic interface
     `ClassicalDrinfeldHeckeBound → OddspecCuspIncidenceStmt ∧ Fqgl2ExactDoubleCuspKloostermanBoundStmt`
     (via `classicalDrinfeld_implies_O41_and_O30`, covering both O41 and O30).
   - Conditional quantitative bridges inherited from `OddTwin.MainTheoremAssembly`:
     `twin_and_goldbach_of_postBreach_bridge` (`1 - postBreachLogBound > 99.811%`,
     `E F < 1890 / 10^6`, `E F < 4 / 1000`), `twin_and_goldbach_of_char5_bridge`
     (`p = 5`), and `twin_and_goldbach_of_char7_bridge` (`p = 7`).

Analytic-to-discrepancy and classical interfaces (`Char3AnalyticInputs`,
`SawinProgressionInput`, `ClassicalDrinfeldHeckeBound`, and the `hBridge` upper
bounds on `OddTwin.E F`) remain explicit typed hypotheses rather than unformalized
axioms. In particular, `O41ToO30PureDrinfeldBridge` proves the O41/O30 Kloosterman
bounds from `ClassicalDrinfeldHeckeBound` and does not by itself derive the `hBridge`
bounds on `OddTwin.E F`. The legacy `postBreachLogBound`, `char5ErrorBound`, and
`char7ErrorBound` thresholds are inherited verbatim from `OddTwin.MainTheoremAssembly`.
-/

@[expose] public section

open Filter Polynomial
open scoped ENNReal

namespace OddTwin.UnifiedMainTheoremClosure

universe u

/-- Statement type of Layer 1 (zero Sawin, zero Drinfeld external megatheorems). -/
abbrev ZeroExternalLayerStmt : Prop :=
  (∀ (F : Type u) [Field F] [Fintype F] [CharP F 3],
    OddTwin.Char3ClosureAssembly.Char3AnalyticInputs F →
    OddTwin.E F = 0 ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        relativeError F n slope h < ε ∧
        (1 - ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
          (pairCount F n slope h : ℝ) ∧
        (pairCount F n slope h : ℝ) ≤
          (1 + ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2)) ∧
    (∀ᶠ n in atTop, ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
      0 < pairCount F n slope h) ∧
    (∀ᶠ n in atTop,
      (∀ h : F[X], h ≠ 0 → h ∈ V F n →
        ∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n) ∧
      (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
        ∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) ∧
  (∀ (F : Type u) [Field F] [Fintype F],
    2 < Fintype.card F → (2 : F) ≠ 0 →
    OddTwin.E F ≤ ENNReal.ofReal OddTwin.MainTheoremAssembly.eightBoxErrorBound →
    ∀ {ε : ℝ}, 0 < ε → ε < (263842 : ℝ) / 1000000 →
      ∀ᶠ n in atTop,
        (∀ h : F[X], h ≠ 0 → h ∈ V F n →
          ((263842 : ℝ) / 1000000 - ε) *
              ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (1 : Fˣ) h : ℝ) ∧
          (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
        (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
          ((263842 : ℝ) / 1000000 - ε) *
              ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (-1 : Fˣ) h : ℝ) ∧
          (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))) ∧
  ((98352 : ℝ) / 100000 < 1 - OddTwin.MainTheoremAssembly.zeroAutoErrorBound ∧
    ∀ (F : Type u) [Field F] [Fintype F],
      2 < Fintype.card F → (2 : F) ≠ 0 →
      OddTwin.E F ≤ ENNReal.ofReal OddTwin.MainTheoremAssembly.zeroAutoErrorBound →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 - OddTwin.MainTheoremAssembly.zeroAutoErrorBound →
        OddTwin.E F < ENNReal.ofReal 1 ∧
        ∀ᶠ n in atTop,
          (∀ h : F[X], h ≠ 0 → h ∈ V F n →
            (1 - (OddTwin.MainTheoremAssembly.zeroAutoErrorBound + ε)) *
                ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
              (pairCount F n (1 : Fˣ) h : ℝ) ∧
            (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
          (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
            (1 - (OddTwin.MainTheoremAssembly.zeroAutoErrorBound + ε)) *
                ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
              (pairCount F n (-1 : Fˣ) h : ℝ) ∧
            (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h)))

/-- Statement type of Layer 2 (Sawin 2024 alone, zero `PGL2Deleted` / zero Drinfeld). -/
abbrev Part3SawinOnlyStmt : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F],
    ((1087 ≤ Fintype.card F ∧
        OddTwin.Certs.Section5.SawinProgressionInput F
          OddTwin.Certs.Section5DrinfeldFree.zeroAutoResidualLarge) ∨
      (Fintype.card F = 625 ∧
        OddTwin.Certs.Section5.SawinProgressionInput F
          OddTwin.Certs.Section5DrinfeldFree.zeroAutoResidualFive)) →
    ∀ {ε : ℝ}, 0 < ε →
      OddTwin.E F = 0 ∧
      ∀ᶠ n in atTop,
        (∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
          relativeError F n slope h < ε ∧
          (1 - ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n slope h : ℝ) ∧
          (pairCount F n slope h : ℝ) ≤
            (1 + ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2)) ∧
        (∀ h : F[X], h ≠ 0 → h ∈ V F n →
          (1 - ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (1 : Fˣ) h : ℝ) ∧
          (pairCount F n (1 : Fˣ) h : ℝ) ≤
            (1 + ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ∧
          0 < pairCount F n (1 : Fˣ) h ∧
          (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
        (∀ h : F[X], h ∈ admissibleShift F n (-1 : Fˣ) →
          (1 - ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (-1 : Fˣ) h : ℝ) ∧
          (pairCount F n (-1 : Fˣ) h : ℝ) ≤
            (1 + ε) * ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ∧
          0 < pairCount F n (-1 : Fˣ) h ∧
          (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))

/-- Statement type of Layer 3 (unconditional horocycle multiplicity bound, single-point
Drinfeld 1983/1988 interface for O41 & O30, and quantitative conditional bridges). -/
abbrev DrinfeldLayerStmt : Prop :=
  (∀ (F : Type u) [Field F] [Fintype F] (Q : F[X]), Q.Monic →
    ∀ (k : ℕ) (l : Fin k → F),
      OddTwin.Track4.O41ToO30PureDrinfeldBridge.horocycleCount F Q k l ≤
        (Fintype.card F) ^ 5 * (Fintype.card F) ^ (k - Q.natDegree)) ∧
  (OddTwin.Track4.O41ToO30PureDrinfeldBridge.ClassicalDrinfeldHeckeBound →
    OddTwin.Track4.O41ToO30PureDrinfeldBridge.OddspecCuspIncidenceStmt ∧
    OddTwin.Track4.O41ToO30PureDrinfeldBridge.Fqgl2ExactDoubleCuspKloostermanBoundStmt) ∧
  ((99811 : ℝ) / 100000 < 1 - OddTwin.MainTheoremAssembly.postBreachLogBound ∧
    ∀ (F : Type u) [Field F] [Fintype F],
      2 < Fintype.card F → (2 : F) ≠ 0 →
      OddTwin.E F ≤ ENNReal.ofReal OddTwin.MainTheoremAssembly.postBreachLogBound →
        OddTwin.E F < ENNReal.ofReal ((1890 : ℝ) / 10 ^ 6) ∧
        OddTwin.E F < ENNReal.ofReal ((4 : ℝ) / 1000) ∧
        (∀ᶠ n in atTop,
          (∀ h : F[X], h ≠ 0 → h ∈ V F n →
            (1 - (1890 : ℝ) / 10 ^ 6) *
                ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
              (pairCount F n (1 : Fˣ) h : ℝ) ∧
            (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
          (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
            (1 - (1890 : ℝ) / 10 ^ 6) *
                ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
              (pairCount F n (-1 : Fˣ) h : ℝ) ∧
            (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h)))) ∧
  (∀ (F : Type u) [Field F] [Fintype F],
    2 < Fintype.card F → (2 : F) ≠ 0 →
    OddTwin.E F ≤ ENNReal.ofReal OddTwin.MainTheoremAssembly.char5ErrorBound →
      OddTwin.E F < ENNReal.ofReal ((12 : ℝ) / 10 ^ 6) ∧
      (∀ᶠ n in atTop,
        (∀ h : F[X], h ≠ 0 → h ∈ V F n →
          (1 - (119 : ℝ) / 10 ^ 7) *
              ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (1 : Fˣ) h : ℝ) ∧
          (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
        (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
          (1 - (119 : ℝ) / 10 ^ 7) *
              ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (-1 : Fˣ) h : ℝ) ∧
          (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h)))) ∧
  (∀ (F : Type u) [Field F] [Fintype F],
    2 < Fintype.card F → (2 : F) ≠ 0 →
    OddTwin.E F ≤ ENNReal.ofReal OddTwin.MainTheoremAssembly.char7ErrorBound →
      OddTwin.E F < ENNReal.ofReal ((73 : ℝ) / 10 ^ 6) ∧
      (∀ᶠ n in atTop,
        (∀ h : F[X], h ≠ 0 → h ∈ V F n →
          (1 - (723 : ℝ) / 10 ^ 7) *
              ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (1 : Fˣ) h : ℝ) ∧
          (∃ f : F[X], f ∈ P F n ∧ f + h ∈ P F n)) ∧
        (∀ h : F[X], h - C (2 : F) * X ^ n ∈ V F n →
          (1 - (723 : ℝ) / 10 ^ 7) *
              ((Fintype.card F : ℝ) ^ n * singularSeries F h / (n : ℝ) ^ 2) ≤
            (pairCount F n (-1 : Fˣ) h : ℝ) ∧
          (∃ f g : F[X], f ∈ P F n ∧ g ∈ P F n ∧ f + g = h))))

/-- **Layer 1 — Zero External Classical Megatheorems.**
Bundles characteristic-3 exact `1 ± ε` asymptotics and uniform twin-prime / binary
Goldbach existence (from `Char3ClosureAssembly.Char3AnalyticInputs`), the all-odd
8-box existence bridge (`0.263842 - ε`), and the all-odd zero-automorphic baseline
bridge (`> 98.352%`). -/
theorem theorem_1_1_zero_external_layer : ZeroExternalLayerStmt.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ _ H
    have hE : OddTwin.E F = 0 := OddTwin.Char3ClosureAssembly.char3_E_eq_zero F H
    have hq : 2 < Fintype.card F := OddTwin.Char3ClosureAssembly.char3_two_lt_card F
    have h2 : (2 : F) ≠ 0 := by
      intro h20
      have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp (by simpa using h20)
      omega
    have hEle : OddTwin.E F ≤ ENNReal.ofReal 0 := by simp [hE]
    have htw := OddTwin.MainTheoremAssembly.asymptotic_twin_primes_of_E_le
      F hq le_rfl (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) + 1 / 2 < 1 by norm_num) hEle
    have hgb := OddTwin.MainTheoremAssembly.asymptotic_goldbach_of_E_le
      F hq h2 le_rfl (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) + 1 / 2 < 1 by norm_num) hEle
    refine ⟨hE,
      fun hε => OddTwin.MainTheoremAssembly.exact_asymptotics_of_E_eq_zero F hq hε hE,
      OddTwin.Char3ClosureAssembly.char3_uniform_existence_of_E_eq_zero F hE, ?_⟩
    filter_upwards [htw, hgb] with n hnt hng
    exact ⟨fun h hne hV => (hnt h hne hV).2.2, fun h hhV => (hng h hhV).2.2⟩
  · intro F _ _ hq h2 hBridge _ hε hε'
    exact OddTwin.MainTheoremAssembly.twin_and_goldbach_of_eightBox_bridge F hq h2 hBridge hε hε'
  · unfold OddTwin.MainTheoremAssembly.zeroAutoErrorBound
    norm_num
  · intro F _ _ hq h2 hBridge _ hε hε'
    exact OddTwin.MainTheoremAssembly.twin_and_goldbach_of_zeroAuto_bridge F hq h2 hBridge hε hε'

/-- **Layer 2 — Single Classical Input: Sawin (2024), Zero Drinfeld.**
Direct wrapper around `OddTwin.Certs.Section5DrinfeldFree.exact_asymptotics_part3_drinfeld_free`
covering `q ≥ 1087` and `q = 625` with zero `PGL2Deleted` / zero `Drinfeld` dependency. -/
theorem theorem_1_1_part3_sawin_only : Part3SawinOnlyStmt.{u} :=
  fun F _ _ hcase _ hε =>
    OddTwin.Certs.Section5DrinfeldFree.exact_asymptotics_part3_drinfeld_free F hcase hε

/-- **Layer 3 — Single Classical Input: Drinfeld (1983/1988).**
Pairs the unconditional in-tree horocycle multiplicity bound and the single-point
`ClassicalDrinfeldHeckeBound → O41 ∧ O30` bridge with the quantitative post-breach
(`> 99.811%`, `E F < 0.004`), characteristic-5, and characteristic-7 bridges from
`OddTwin.MainTheoremAssembly`. -/
theorem theorem_1_1_drinfeld_layer : DrinfeldLayerStmt.{u} := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro F _ _ Q hQm k l
    exact OddTwin.Track4.O41ToO30PureDrinfeldBridge.horocycle_multiplicity_bound Q hQm k l
  · exact OddTwin.Track4.O41ToO30PureDrinfeldBridge.classicalDrinfeld_implies_O41_and_O30
  · unfold OddTwin.MainTheoremAssembly.postBreachLogBound
    norm_num
  · intro F _ _ hq h2 hBridge
    exact OddTwin.MainTheoremAssembly.twin_and_goldbach_of_postBreach_bridge F hq h2 hBridge
  · intro F _ _ hq h2 hBridge
    exact OddTwin.MainTheoremAssembly.twin_and_goldbach_of_char5_bridge F hq h2 hBridge
  · intro F _ _ hq h2 hBridge
    exact OddTwin.MainTheoremAssembly.twin_and_goldbach_of_char7_bridge F hq h2 hBridge

/-- **Unified Master Closure for Theorem 1.1.**
Packages Layer 1 (zero external classical megatheorems), Layer 2 (Sawin 2024 alone,
zero Drinfeld), and Layer 3 (Drinfeld 1983/1988 alone + quantitative bridges). -/
theorem theorem_1_1_unified_master_closure :
    ZeroExternalLayerStmt.{u} ∧ Part3SawinOnlyStmt.{u} ∧ DrinfeldLayerStmt.{u} :=
  ⟨theorem_1_1_zero_external_layer,
    theorem_1_1_part3_sawin_only,
    theorem_1_1_drinfeld_layer⟩

#print axioms theorem_1_1_zero_external_layer
#print axioms theorem_1_1_part3_sawin_only
#print axioms theorem_1_1_drinfeld_layer
#print axioms theorem_1_1_unified_master_closure

end OddTwin.UnifiedMainTheoremClosure
