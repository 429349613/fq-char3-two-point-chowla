module

public import OddTwin.Core.Basic
import Mathlib.Tactic.LinearCombination

/-! An exact statement of the operator-norm input in the current manuscript,
Prop. 2.7. This declares the input and proves its modular-inverse interface;
it does not assert the spectral bound. -/

@[expose] public section

open Polynomial
open scoped BigOperators Classical

namespace P5Bridge.DrinfeldGL2

noncomputable section
open Classical

variable (F : Type*) [Field F]

/-- The selected representative of the inverse of `x` modulo `c`. -/
def modularInverse (x c : F[X]) : F[X] :=
  if h : IsCoprime x c then h.choose else 0

theorem inverse_spec {x c : F[X]} (h : IsCoprime x c) :
    c ∣ modularInverse F x c * x - 1 := by
  rw [modularInverse, dite_eq_left h]
  refine ⟨-h.choose_spec.choose, ?_⟩
  have hbez := h.choose_spec.choose_spec
  linear_combination hbez

variable [Fintype F]

/-- Unnormalized `∑^* e_c(a x + b/x)` in the manuscript conventions. -/
def kloosterman (ψ : AddChar F ℂ) {d : ℕ} (c : OddTwin.M F d)
    (a b : F[X]) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (OddTwin.V F d)).filter (fun x => IsCoprime x.val c.val),
    OddTwin.residueChar F ψ c.val (a * x.val + b * modularInverse F x.val c.val)

/-- The nonzero additive box for the rows. Column box includes zero. -/
abbrev NonzeroBox (i : ℕ) := {m : OddTwin.V F i // m.val ≠ 0}

def dispersionEntry (ψ : AddChar F ℂ) {r i j : ℕ}
    (d : ℕ) (Q : OddTwin.M F r) (H : F[X])
    (m : NonzeroBox F i) (l : OddTwin.V F j) : ℂ :=
  ∑ c ∈ (Finset.univ : Finset (OddTwin.M F d)).filter (fun c => Q.val ∣ c.val),
    kloosterman F ψ c (H*m.val.val) l.val

/-- At full level degree, the geometric kernel has just one modulus. -/
theorem dispersionEntry_single (ψ : AddChar F ℂ) {d i j : ℕ}
    (Q : OddTwin.M F d) (H : F[X])
    (m : NonzeroBox F i) (l : OddTwin.V F j) :
    dispersionEntry F ψ d Q H m l = kloosterman F ψ Q (H*m.val.val) l.val := by
  have hfilter :
      (Finset.univ : Finset (OddTwin.M F d)).filter (fun c => Q.val ∣ c.val) = {Q} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      exact Subtype.ext (Polynomial.eq_of_monic_of_dvd_of_natDegree_le Q.property.1
        c.property.1 hc (by rw [c.property.2, Q.property.2]))
    · rintro rfl
      exact dvd_refl _
  rw [dispersionEntry, hfilter, Finset.sum_singleton]

/-- Exact Prop. 2.7, with an independent level degree `r` as used in its applications.
The squared inequality below is the operator norm on counting-measure ℓ²,
with `C` the square of the implicit positive constant. -/
def ExactDoubleCuspPGL2KloostermanBound
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] : Prop :=
  Odd (Fintype.card F) →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (r d i j : ℕ) (Q : OddTwin.M F r) (H : F[X]),
      H ≠ 0 → IsCoprime Q.val H → r ≤ d → 1 ≤ i →
      i + j + H.natDegree ≤ 2*d →
      ∀ f : OddTwin.V F j → ℂ,
        (∑ m : NonzeroBox F i,
            ‖∑ l : OddTwin.V F j,
              dispersionEntry F (OddTwin.canonicalChar F p) d Q H m l * f l‖^2)
          ≤ C * (Fintype.card F : ℝ) ^
              (2 * ((d : ℝ) + (((i-r : ℕ) : ℝ) + ((j-r : ℕ) : ℝ))/2 + ε*d)) *
            (∑ l : OddTwin.V F j, ‖f l‖^2)

end

end P5Bridge.DrinfeldGL2

#print axioms P5Bridge.DrinfeldGL2.inverse_spec
#print axioms P5Bridge.DrinfeldGL2.ExactDoubleCuspPGL2KloostermanBound

#print axioms P5Bridge.DrinfeldGL2.dispersionEntry_single
