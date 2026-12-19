module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace OddTwin.SawinPrimeFreeLedger

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exact oriented accounting. In production use directedRoughDiscrepancy
at one fixed F, κ, n, slope and shift. P is p₁, Z₀ is the whole signed
central half, Z is the trimmed mark, and G is the free correction.
None of these summands is presumed small. -/
theorem directed_prime_to_free_ledger
    (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (P Z₀ Z G : V) :
    D P P - (D Z Z - D G Z - D Z G) =
      (D (P-Z₀) Z₀ + D Z₀ (P-Z₀) + D (P-Z₀) (P-Z₀)) +
      (D (Z₀-Z) Z₀ + D Z (Z₀-Z)) + (D G Z + D Z G) := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- Exact smaller ledger for the symmetric production pairing. -/
theorem symmetric_prime_to_free_ledger
    (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, D x y = D y x) (P Z₀ Z G : V) :
    D P P - (D Z Z - 2*D G Z) =
      (2*D (P-Z₀) Z₀ + D (P-Z₀) (P-Z₀)) +
      D (Z₀-Z) (Z₀+Z) + 2*D G Z := by
  simp only [map_add, map_sub, LinearMap.sub_apply]
  rw [symm Z₀ P, symm Z Z₀]
  ring

/-- Exact middle-band removal using the symmetric discrepancy and the
production small-mark estimate with p₁ itself. P=Z₀+R, Z₀=L+M+H. -/
theorem symmetric_small_half_ledger
    (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, D x y = D y x)
    (Z₀ R L M H : V) (h : Z₀ = L + M + H) :
    D Z₀ Z₀ - D M M =
      (2*D (Z₀+R) L - 2*D R L - D L L) + (D H H + 2*D M H) := by
  rw [h]
  simp only [map_add, LinearMap.add_apply, symm H L, symm M L, symm H M]
  ring

/-- The chosen large-field below-3/8 correction; no arbitrary constant
adaptation or interpolation is needed when k₀=0 and c=1/3. -/
noncomputable def belowReweight (ε u : ℝ) : ℝ :=
  if (1/3 : ℝ) ≤ u ∧ u ≤ (3/8 : ℝ)-ε then (u-(1/3 : ℝ))/2 else 0

noncomputable def chosenFreeKernel (ε u v : ℝ) : ℝ :=
  (u-(1/3 : ℝ))*(v-(1/3 : ℝ)) -
    belowReweight ε u*(v-(1/3 : ℝ)) - belowReweight ε v*(u-(1/3 : ℝ))

theorem chosenFreeKernel_below_corner {ε u v : ℝ}
    (hu : (1/3 : ℝ) ≤ u ∧ u ≤ (3/8 : ℝ)-ε)
    (hv : (1/3 : ℝ) ≤ v ∧ v ≤ (3/8 : ℝ)-ε) :
    chosenFreeKernel ε u v = 0 := by
  simp only [chosenFreeKernel, belowReweight, ite_eq_left hu, ite_eq_left hv]
  ring

#print axioms directed_prime_to_free_ledger
#print axioms symmetric_prime_to_free_ledger
#print axioms symmetric_small_half_ledger
#print axioms chosenFreeKernel_below_corner

end OddTwin.SawinPrimeFreeLedger
