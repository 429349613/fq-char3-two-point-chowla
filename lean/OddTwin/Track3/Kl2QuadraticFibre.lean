module

public import OddTwin.Track3.VerifiedTrack3
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Concrete trace/norm fibre counts in odd characteristic. The
extension is represented in the standard basis (1, √d), and the
two fibres are counted via the two discriminant square classes. -/

@[expose] public section

open Finset
namespace OddTwin.KloostermanMobiusCorrelation
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def squareFibre (D : F) : Finset F :=
  univ.filter fun r => r ^ 2 = D

def splitFibre (s n : F) : Finset (F × F) :=
  univ.filter fun z => z.1 + z.2 = s ∧ z.1 * z.2 = n

def quadCoordinateFibre (d s n : F) : Finset (F × F) :=
  univ.filter fun z => 2 * z.1 = s ∧ z.1 * z.1 - d * z.2 * z.2 = n

theorem card_splitFibre (h2 : (2 : F) ≠ 0) (s n : F) :
    (splitFibre s n).card = (squareFibre (s ^ 2 - 4*n)).card := by
  classical
  refine card_bij (fun z _ => z.1 - z.2) ?_ ?_ ?_
  · intro z hz
    simp only [splitFibre, mem_filter, mem_univ, true_and] at hz
    simp only [squareFibre, mem_filter, mem_univ, true_and]
    rw [← hz.1, ← hz.2]
    ring
  · intro z hz w hw he
    simp only [splitFibre, mem_filter, mem_univ, true_and] at hz hw
    apply Prod.ext
    · apply mul_left_cancel₀ h2
      linear_combination hz.1 - hw.1 + he
    · apply mul_left_cancel₀ h2
      linear_combination hz.1 - hw.1 - he
  · intro r hr
    simp only [squareFibre, mem_filter, mem_univ, true_and] at hr
    refine ⟨((s+r)/2,(s-r)/2), ?_, ?_⟩
    · simp only [splitFibre, mem_filter, mem_univ, true_and]
      constructor
      · field_simp [h2]
        ring
      · field_simp [h2]
        linear_combination -hr
    · field_simp [h2]
      ring

theorem card_quadCoordinateFibre (h2 : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) (s n : F) :
    (quadCoordinateFibre d s n).card =
      (squareFibre ((s ^ 2 - 4*n)/d)).card := by
  classical
  refine card_bij (fun z _ => 2*z.2) ?_ ?_ ?_
  · intro z hz
    simp only [quadCoordinateFibre, mem_filter, mem_univ, true_and] at hz
    simp only [squareFibre, mem_filter, mem_univ, true_and]
    apply (eq_div_iff hd).2
    linear_combination (2*z.1+s)*hz.1 - 4*hz.2
  · intro z hz w hw he
    simp only [quadCoordinateFibre, mem_filter, mem_univ, true_and] at hz hw
    exact Prod.ext (mul_left_cancel₀ h2 (hz.1.trans hw.1.symm)) (mul_left_cancel₀ h2 he)
  · intro r hr
    simp only [squareFibre, mem_filter, mem_univ, true_and] at hr
    have hr' := (eq_div_iff hd).1 hr
    refine ⟨(s/2,r/2), ?_, ?_⟩
    · simp only [quadCoordinateFibre, mem_filter, mem_univ, true_and]
      constructor
      · field_simp [h2]
      · field_simp [h2]
        linear_combination -hr'
    · field_simp [h2]

theorem card_squareFibre_add_div_nonsquare (hchar : ringChar F ≠ 2)
    {d : F} (hd : ¬ IsSquare d) (D : F) :
    (squareFibre D).card + (squareFibre (D/d)).card = 2 := by
  have hχd : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hd
  have hd0 : d ≠ 0 := fun h => hd (h.symm ▸ IsSquare.zero)
  have hχ : quadraticChar F (D/d) = -quadraticChar F D := by
    have he : quadraticChar F (D/d) * (-1) = quadraticChar F D := by
      rw [← hχd, ← map_mul, div_mul_cancel₀ _ hd0]
    omega
  have h₁ : ((squareFibre D).card : ℤ) = quadraticChar F D + 1 := by
    simpa [squareFibre, Set.toFinset_ofPred] using quadraticChar_card_sqrts hchar D
  have h₂' : ((squareFibre (D/d)).card : ℤ) = quadraticChar F (D/d) + 1 := by
    simpa [squareFibre, Set.toFinset_ofPred] using quadraticChar_card_sqrts hchar (D/d)
  omega

/-- The exact complementary count in the standard coordinates of F(√d). -/
theorem complementary_split_quad_norm_count (hchar : ringChar F ≠ 2)
    (h2 : (2 : F) ≠ 0) {d : F} (hd : ¬ IsSquare d) (s n : F) :
    (splitFibre s n).card + (quadCoordinateFibre d s n).card = 2 := by
  have hd0 : d ≠ 0 := fun h => hd (h.symm ▸ IsSquare.zero)
  rw [card_splitFibre h2, card_quadCoordinateFibre h2 hd0]
  exact card_squareFibre_add_div_nonsquare hchar hd _

/-- The coordinates used for the second count are Mathlib's exact norm and trace. -/
theorem quadCoordinateFibre_eq_normTrace (d s n : F) :
    quadCoordinateFibre d s n = univ.filter (fun z : F × F =>
      QuadraticAlgebra.trace (⟨z.1,z.2⟩ : QuadraticAlgebra F d 0) = s ∧
      QuadraticAlgebra.norm (⟨z.1,z.2⟩ : QuadraticAlgebra F d 0) = n) := by
  simp [quadCoordinateFibre, QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]

end
#print axioms card_splitFibre
#print axioms card_quadCoordinateFibre
#print axioms card_squareFibre_add_div_nonsquare
#print axioms complementary_split_quad_norm_count
#print axioms quadCoordinateFibre_eq_normTrace
end OddTwin.KloostermanMobiusCorrelation
