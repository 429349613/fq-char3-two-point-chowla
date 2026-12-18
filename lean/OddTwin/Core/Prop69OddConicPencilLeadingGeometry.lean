module
public import OddTwin.Core.Prop69OddConicPencilPhase

@[expose] public section
namespace OddTwin.Prop69OddQuarticConicPencil
open Polynomial
variable {K : Type*} [Field K]

theorem pencilPhase_expanded (x t : K) :
    (pencilPhase x).eval t =
      (2*x-1)^3+(12*x^2-2)*t-(2*x+1)^3*t^2 := by
  rw [pencilPhase_eval]
  ring

theorem pencil_discriminant_factor (x : K) :
    (12*x^2-2)^2+4*(2*x-1)^3*(2*x+1)^3 =
      16*x^4*(16*x^2-3) := by ring

def phaseChartX (v : K) : K := (v+3/v)/8
def phaseChartT (v : K) : K := (v-1)^3/(v+1)^3

/-- Rational parametrization of the critical rank-two phase. -/
theorem phaseChart_on_curve (h₂ : (2:K)≠0) (v : K) (hv : v≠0) (hneg : v+1≠0) :
    (pencilPhase (phaseChartX v)).eval (phaseChartT v) = 0 := by
  have h8 : (8:K) ≠ 0 := by
    rw [show (8:K)=2^3 by norm_num]
    exact pow_ne_zero _ h₂
  rw [pencilPhase_expanded]
  unfold phaseChartX phaseChartT
  field_simp [h8,hneg,hv]
  ring

/-- The rank-two weight factors as −2 times an explicit square. -/
theorem phaseChart_weight (h₂ : (2:K)≠0) (v : K) (hv : v≠0) (hneg : v+1≠0) :
    phaseChartT v*(1+phaseChartT v)*pencilVertical (phaseChartX v) (phaseChartT v) =
      (-2)*(((v-1)^2*(v^2+3))/(v+1)^4)^2 := by
  have h8 : (8:K) ≠ 0 := by
    rw [show (8:K)=2^3 by norm_num]
    exact pow_ne_zero _ h₂
  unfold phaseChartX phaseChartT pencilVertical
  field_simp [h8,hneg,hv]
  ring

theorem phaseChart_character [Fintype K] [DecidableEq K] (h₂ : (2:K)≠0)
    (v : K) (hv : v≠0) (hneg : v+1≠0) (hpos : v-1≠0) (hquad : v^2+3≠0) :
    quadraticChar K (phaseChartT v*(1+phaseChartT v)*
      pencilVertical (phaseChartX v) (phaseChartT v)) = quadraticChar K (-2) := by
  rw [phaseChart_weight h₂ v hv hneg,map_mul,
    quadraticChar_sq_one' (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hpos) hquad)
      (pow_ne_zero 4 hneg)),mul_one]

def verticalParam (x : K) : K := (2*x-1)/(2*x+1)

theorem verticalParam_zero (x : K) (hx : 2*x+1≠0) :
    pencilVertical x (verticalParam x) = 0 := by
  unfold pencilVertical verticalParam
  rw [div_mul_cancel₀ _ hx,sub_self,mul_zero]

theorem verticalParam_phase (x : K) (hx : 2*x+1≠0) :
    (pencilPhase x).eval (verticalParam x) = 4*x^2*verticalParam x := by
  rw [pencilPhase_expanded]
  unfold verticalParam
  field_simp [hx]
  ring

/-- The precise obstruction for the two w=0 boundary quadratics to share
a root, in the shifted-pair coordinates used by the Hasse transfer. -/
theorem boundary_coincidence_factor (x : K) :
    ((6*x)^2-(2*x-1)^3-(2*x+1)^3)^2 + 4*(6*x)^2*(2*x-1)^3 =
      16*x^4*(16*x^2-3) := by ring

theorem phase_complete_discriminant (x t : K) :
    (2*(2*x+1)^3*t-(12*x^2-2))^2-16*x^4*(16*x^2-3) =
      -4*(2*x+1)^3*(pencilPhase x).eval t := by
  rw [pencilPhase_expanded]
  ring

def phaseChartZ (v : K) : K := (v-3/v)/2

theorem phaseChart_linear_relation (h₂ : (2:K)≠0) (v : K) (hv : v≠0) (hneg : v+1≠0) :
    2*(2*phaseChartX v+1)^3*phaseChartT v-(12*(phaseChartX v)^2-2) =
      4*(phaseChartX v)^2*phaseChartZ v := by
  have h8 : (8:K) ≠ 0 := by
    rw [show (8:K)=2^3 by norm_num]
    exact pow_ne_zero _ h₂
  unfold phaseChartX phaseChartT phaseChartZ
  field_simp [h₂,h8,hneg,hv]
  ring

/-- Every nondegenerate phase root comes from the rational chart over the
actual scalar field, without choosing a square root in an extension. -/
theorem phaseChart_surjective_good (h₂ : (2:K)≠0) (h₃ : (3:K)≠0)
    {x t : K} (hx : x≠0) (hplus : 2*x+1≠0) (ht : (pencilPhase x).eval t=0) :
    ∃ v : K, v≠0 ∧ v+1≠0 ∧ phaseChartX v=x ∧ phaseChartT v=t := by
  have h4 : (4:K)≠0 := by
    rw [show (4:K)=2^2 by norm_num]
    exact pow_ne_zero _ h₂
  have h8 : (8:K) ≠ 0 := by
    rw [show (8:K)=2^3 by norm_num]
    exact pow_ne_zero _ h₂
  let z := (2*(2*x+1)^3*t-(12*x^2-2))/(4*x^2)
  let v := 4*x+z
  have hz₀ : (4*x^2)*z = 2*(2*x+1)^3*t-(12*x^2-2) :=
    mul_div_cancel₀ _ (mul_ne_zero h4 (pow_ne_zero _ hx))
  have hz : z^2=16*x^2-3 := by
    have he := phase_complete_discriminant x t
    rw [ht,mul_zero,sub_eq_zero,← hz₀] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero h4 (pow_ne_zero 2 hx)))
    linear_combination he
  have hvp : v*(4*x-z)=3 := by dsimp [v]; linear_combination -hz
  have hv : v≠0 := by intro h; rw [h,zero_mul] at hvp; exact h₃ hvp.symm
  have hdiv : 3/v=4*x-z := (div_eq_iff hv).mpr (by rw [mul_comm,hvp])
  have hX : phaseChartX v=x := by
    rw [phaseChartX,hdiv]
    apply (div_eq_iff h8).mpr
    dsimp [v]
    ring
  have hneg : v+1≠0 := by
    intro hh
    have hh' : v= -1 := eq_neg_of_add_eq_zero_left hh
    have he : phaseChartX (-1:K) = -1/2 := by
      unfold phaseChartX
      field_simp [h₂,h8]
      ring
    rw [hh',he] at hX
    exact hplus (by rw [← hX]; field_simp [h₂]; ring)
  have hZ : phaseChartZ v=z := by
    rw [phaseChartZ,hdiv]
    apply (div_eq_iff h₂).mpr
    dsimp [v]
    ring
  have hT := phaseChart_linear_relation h₂ v hv hneg
  rw [hX,hZ,hz₀] at hT
  refine ⟨v,hv,hneg,hX,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero h₂ (pow_ne_zero 3 hplus))
  linear_combination hT

end OddTwin.Prop69OddQuarticConicPencil
