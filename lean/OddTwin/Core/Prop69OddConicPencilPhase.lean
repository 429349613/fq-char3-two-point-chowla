module
public import OddTwin.Core.Prop69OddQuarticConicPencil

@[expose] public section
open Polynomial
namespace OddTwin.Prop69OddQuarticConicPencil
variable {K : Type*} [Field K]

def pencilVertical (x t : K) : K := 2*((2*x-1)-t*(2*x+1))

noncomputable def pencilPhase (x : K) : K[X] :=
  C ((2*x-1)^3) + C (36*x^2+(2*x-1)^3-(2*x+1)^3)*X - C ((2*x+1)^3)*X^2

theorem pencilPhase_eval (x t : K) :
    (pencilPhase x).eval t = 36*x^2*t+(1+t)*((2*x-1)^3-t*(2*x+1)^3) := by
  simp [pencilPhase]
  ring

theorem pencilPhase_ne_zero (h₂ : (2:K)≠0) (x : K) : pencilPhase x ≠ 0 := by
  intro h
  have h₀ := congrArg (fun p : K[X] => p.coeff 0) h
  norm_num only [pencilPhase,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_zero] at h₀
  have h₁ : 2*x-1=0 := by
    by_contra hn
    exact pow_ne_zero 3 hn (by simpa using h₀)
  have ht := congrArg (fun p : K[X] => p.coeff 2) h
  norm_num only [pencilPhase,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_zero] at ht
  have h₂' : 2*x+1=0 := by
    by_contra hn
    exact pow_ne_zero 3 hn (by simpa using ht)
  exact h₂ (by linear_combination h₂'-h₁)

theorem pencilPhase_degree_le (x : K) : (pencilPhase x).natDegree ≤ 2 := by
  unfold pencilPhase
  compute_degree!

theorem pencilPhase_root_count [Fintype K] [DecidableEq K] (h₂ : (2:K)≠0) (x : K) :
    ((Finset.univ : Finset K).filter (fun t => (pencilPhase x).eval t=0)).card ≤ 2 := by
  refine le_trans ?_ (pencilPhase_degree_le x)
  apply card_le_degree_of_subset_roots
  intro t ht
  exact (mem_roots (pencilPhase_ne_zero h₂ x)).mpr (Finset.mem_filter.mp ht).2

/-- Literal diagonalization of the affine conic pencil after the y shift. -/
theorem pencil_completed (x t y w : K) (ht : 1+t≠0) :
    conicPlus x (y-3*x*(1-t)/(1+t)) w +
      t*conicMinus x (y-3*x*(1-t)/(1+t)) w =
      (1+t)*y^2+pencilVertical x t*w^2+(pencilPhase x).eval t/(1+t) := by
  rw [pencilPhase_eval]
  unfold conicPlus conicMinus pencilVertical
  field_simp [ht]
  ring

theorem pencil_horizontal_exception (x y w : K) :
    conicPlus x y w + (-1)*conicMinus x y w =
      12*x*y + pencilVertical x (-1)*w^2 + ((2*x-1)^3+(2*x+1)^3) := by
  unfold conicPlus conicMinus pencilVertical
  ring

theorem pencilVertical_zero_unique (h₂ : (2:K)≠0) {x t u : K}
    (ht : pencilVertical x t=0) (hu : pencilVertical x u=0) : t=u := by
  unfold pencilVertical at ht hu
  have ht' := (mul_eq_zero.mp ht).resolve_left h₂
  have hu' := (mul_eq_zero.mp hu).resolve_left h₂
  have hx : 2*x+1 ≠ 0 := by
    intro hx
    rw [hx,mul_zero,sub_zero] at ht'
    exact h₂ (by linear_combination hx-ht')
  exact (mul_right_cancel₀ hx) (by linear_combination -ht'+hu')

theorem conic_row_zero_parameter (y w : K) :
    conicPlus 0 y w = conicMinus 0 y w := by
  unfold conicPlus conicMinus
  ring

end OddTwin.Prop69OddQuarticConicPencil
