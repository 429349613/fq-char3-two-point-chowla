module

public import OddTwin.Certs.QuadratureRounding
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Common scale cancellation from geometric rectangle cost to integer
price. This lemma itself makes no claim about any particular cell. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature

theorem exact_rectangular_price_scaling (D Q dx dy maxK br L d x y : ℚ)
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hL : L ≠ 0) (hd : d ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (((142/15) * (maxK/(3*Q*D^2)) * (br/L)) /
       ((d/D)^2*(x/D)*(y/D))) * (dx/D) * (dy/D) =
      (142*dx*maxK*br*dy)/(45*Q*d^2*x*L*y) := by
  field_simp
  ring

theorem exact_rectangular_price_scaling_real (D Q dx dy maxK br L d x y : ℝ)
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hL : L ≠ 0) (hd : d ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (((142/15) * (maxK/(3*Q*D^2)) * (br/L)) /
       ((d/D)^2*(x/D)*(y/D))) * (dx/D) * (dy/D) =
      (142*dx*maxK*br*dy)/(45*Q*d^2*x*L*y) := by
  field_simp
  ring

end OddTwin.Certs.Quadrature
