import OddTwin.AllFiniteFields
import Mathlib

/-!
Regression checks for the two reflection envelope interfaces.
Run from the Lean project root after building OddTwin.
-/

open OddTwin OddTwin.Certs.Char3 OddTwin.Char3ClosureAssembly
open OddTwin.RoughDiscrepancy OddTwin.Char3ConcreteUnsigned
open OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open OddTwin.Char3Prop33Final OddTwin.Char3UnsignedClosure

namespace ReflectionInterfaces

variable {F : Type*} [Field F] [Fintype F]

-- Both orientations must close without any analytic estimate.
example (J : Set ℝ) (g : ℝ → ℝ) (hJ : ∀ t ∈ J, (0 : ℝ) ≤ t ∧ t ≤ 1) :
    VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (ZRawType n J g) (ZRawType n ∅ id)) := by
  refine reflection_of_ordered_support (uLo := 1) (uHi := 0) (vLo := 0) (vHi := 1)
    (by simp) (by simpa using hJ) ?_
  intro h _
  norm_num at h

example (I : Set ℝ) (f : ℝ → ℝ) (hI : ∀ t ∈ I, (0 : ℝ) ≤ t ∧ t ≤ 1) :
    VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (ZRawType n ∅ id) (ZRawType n I f)) := by
  refine reflection_of_ordered_support (uLo := 0) (uHi := 1) (vLo := 1) (vHi := 0)
    (by simpa using hI) (by simp) ?_
  intro _ h
  norm_num at h

-- The paper uses weak endpoint inequalities. No positive width is needed.
example {a b c d δ : ℚ} (hab : a ≤ b) (hcd : c ≤ d)
    (hr : ∀ u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d → ReflectionMargins u v δ δ δ δ) :
    ∃ u v, a ≤ u ∧ u ≤ b ∧ c ≤ v ∧ v ≤ d ∧ ReflectionMargins u v δ δ δ δ :=
  ⟨a, c, le_rfl, hab, le_rfl, hcd, hr a c le_rfl hab le_rfl hcd⟩

-- Exact algebra of the four exponent ceilings after subtracting A_*.
example (a H R c : ℚ) :
    let x := a + 4 * H - c
    2 * (a + H) - R - x = a - (2 * H + R - c) ∧
    2 * (a + H) - (3 * a + H - R) - x = R - 3 * H + c - 2 * a ∧
    2 * H - x = c - a - 2 * H ∧ a - x = c - 4 * H := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

variable [CharP F 3]

-- Applying both projections on a singleton catches missing or strict order guards.
#check fun (B : Prop26BlockSieveBridge F) =>
  B.discrepancy_four_margin_envelope (1/2) (1/2) (1/2) (1/2) (1/2)
    {1/2} {1/2} id id le_rfl le_rfl
#check fun (B : Prop26HonestBlockSieveBridge F) =>
  B.honest_four_margin_envelope (1/2) (1/2) (1/2) (1/2) (1/2)
    {1/2} {1/2} id id le_rfl le_rfl

-- Both projections must retain the same small-cutoff tail and exponent slack.
example (h : Prop26BlockSieveBridge F) : Prop26HonestBlockSieveBridge F :=
  ⟨h.discrepancy_four_margin_envelope⟩

example (h : Prop26HonestBlockSieveBridge F) : Prop26BlockSieveBridge F :=
  ⟨h.honest_four_margin_envelope⟩

-- A consumer must still work with the original, unrestricted rectangle signature.
theorem conditionalEndpoint (row : Prop33MinimalResidual F)
    (block : Prop26HonestBlockSieveBridge F) (peel : Char3MinPrimePeelingBridge F) :
    OddTwin.E F = 0 := by
  have A := concrete_prop33_single_row_of_minimal_residual row
  exact concrete_char3_E_eq_zero_of_reduced_core F
    ⟨A, concrete_prop26_reflection_of_block_sieve F block, char3_min_prime_deletion_of_bridges F A peel⟩

#print axioms reflection_of_ordered_support
#print axioms concrete_prop26_reflection_of_bridges
#print axioms concrete_prop26_reflection_of_block_sieve
#print axioms conditionalEndpoint

end ReflectionInterfaces
