module

public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace OddTwin.SawinCRTResidue

variable {R : Type*} [CommRing R]

/-- Rearrange the post-deconvolution progression and retain the unit condition
on the right-hand residue. The two coprimality hypotheses are independent. -/
theorem divide_short_factor_congruence {g U h : R}
    (hU : IsCoprime U g) (hh : IsCoprime h g) :
    ∃ a : R, IsCoprime a g ∧ ∀ y : R, g ∣ U * y - h ↔ g ∣ y - a := by
  obtain ⟨u, v, huv⟩ := hU
  have hu : IsCoprime u g := ⟨U, v, by linear_combination huv⟩
  refine ⟨h * u, hh.mul_left hu, fun y => ?_⟩
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨u * b + v * y, ?_⟩
    linear_combination u * hb - y * huv
  · rintro ⟨b, hb⟩
    refine ⟨U * b - v * h, ?_⟩
    linear_combination U * hb + h * huv

/-- After keeping coprimality of the two retained blocks with the shift,
the assembled AW modulus sees a unit residue. -/
theorem product_modulus_unit_residue {A W T K h : R}
    (ha : IsCoprime h A) (hw : IsCoprime h W)
    (ht : IsCoprime T (A * W)) (hk : IsCoprime K (A * W)) :
    ∃ a : R, IsCoprime a (A * W) ∧
      ∀ y : R, (A * W) ∣ (T * K) * y - h ↔ (A * W) ∣ y - a :=
  divide_short_factor_congruence (ht.mul_left hk) (ha.mul_right hw)

/-- The assembled modulus is squarefree once the retained rough block and
the short squarefree sieve block are known to be coprime. -/
theorem squarefree_assembled [IsCancelMulZero R] [DecompositionMonoid R] {A W : R}
    (hA : Squarefree A) (hW : Squarefree W) (hAW : IsCoprime A W) :
    Squarefree (A * W) :=
  squarefree_mul_iff.mpr ⟨hAW.isRelPrime, hA, hW⟩

#print axioms divide_short_factor_congruence
#print axioms product_modulus_unit_residue
#print axioms squarefree_assembled

end OddTwin.SawinCRTResidue
