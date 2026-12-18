module

public import OddTwin.Certs.QuadratureAssembly
import Mathlib.Tactic

/-! Real pointwise bounds on the nonnegative density inside each cell. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature

noncomputable def outerDensity (K : ℝ → ℝ → ℝ) (bump : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ((142 / 15) * |K u v| *
    (1 + bump (v / (1 - 2*u)) + bump (u / (1 - 3*u + v)))) / ((1 - 2*u)^2*u*v)

theorem outer_density_cell_upper (K : ℝ → ℝ → ℝ) (bump : ℝ → ℝ)
    (x X y Y u v d dd M B : ℝ) (hbump : Monotone bump) (hnonneg : ∀ w, 0 ≤ bump w)
    (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ u) (hyv : y ≤ v)
    (huX : u ≤ X) (hvY : v ≤ Y) (hd : 0 < d) (hdd : 0 < dd)
    (hdlo : d ≤ 1 - 2*X) (hddlo : dd ≤ 1 - 3*X + y)
    (hK : |K u v| ≤ M) (hB : 1 + bump (Y/d) + bump (X/dd) ≤ B) :
    outerDensity K bump u v ≤ ((142 / 15) * M * B) / (d^2*x*y) := by
  have hu := hx.trans_le hxu
  have hv := hy.trans_le hyv
  obtain ⟨hR1,hR2⟩ := QuadratureGrid.cell_ratio_upper hu.le hv.le huX hvY hyv hd hdd hdlo hddlo
  have hbr : 1 + bump (v / (1 - 2*u)) + bump (u / (1 - 3*u + v)) ≤ B := by
    linarith [hbump hR1, hbump hR2]
  have hM : 0 ≤ M := (abs_nonneg _).trans hK
  have hq : 0 ≤ 1 + bump (v / (1 - 2*u)) + bump (u / (1 - 3*u + v)) :=
    add_nonneg (add_nonneg zero_le_one (hnonneg _)) (hnonneg _)
  have hD : d ≤ 1 - 2*u := by linarith
  have hsq : d^2 ≤ (1 - 2*u)^2 := pow_le_pow_left₀ hd.le hD 2
  have hden : d^2*x*y ≤ (1 - 2*u)^2*u*v :=
    mul_le_mul
      (mul_le_mul hsq hxu hx.le (sq_nonneg _))
      hyv hy.le (mul_nonneg (sq_nonneg _) hu.le)
  have hdp : 0 < d^2*x*y := by positivity
  have hnew : 0 < (1 - 2*u)^2*u*v := hdp.trans_le hden
  have hpos : 0 ≤ (142 / 15 : ℝ) * M * B :=
    mul_nonneg (mul_nonneg (by positivity) hM) (hq.trans hbr)
  unfold outerDensity
  refine (div_le_div_of_nonneg_right ?_ hnew.le).trans
    (div_le_div_of_nonneg_left hpos hdp hden)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) hbr hq
    (mul_nonneg (by positivity) hM)

end OddTwin.Certs.Quadrature
