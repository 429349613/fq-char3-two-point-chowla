module
public import OddTwin.Core.Prop69TernaryQuarticTransform

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldOffDiagonalReduction OddTwin.Prop69FiniteFieldDiagonalMobius
open OddTwin.Prop69TernaryQuarticTransform OddTwin.Prop69FiniteFieldPositiveFactors

namespace OddTwin.Prop69OddQuarticConicPencil
variable {K : Type*} [Field K]

def conicPlus (x y w : K) : K :=
  (y+3*x)^2+(2*x-1)^3+2*(2*x-1)*w^2

def conicMinus (x y w : K) : K :=
  (y-3*x)^2-(2*x+1)^3-2*(2*x+1)*w^2

/-- The actual off-diagonal quartic, after simultaneous scale and center
changes. The discarded prefactor is always a nonzero square. -/
theorem pairedQuartic_conicPencil (h₂ : (2:K) ≠ 0) (d x y : K) (hd : d≠0) :
    pairedQuartic (d*(x+1/2)) (d*(x-1/2)) (d*(y+3*x)) =
      d^4*(conicPlus x y d⁻¹*conicMinus x y d⁻¹) := by
  have hr : d*(x+1/2)-d*(x-1/2)=d := by field_simp; ring
  have hs : d*(x-1/2)-d*(x+1/2)=-d := by
    calc
      _ = -(d*(x+1/2)-d*(x-1/2)) := by abel
      _ = _ := congrArg Neg.neg hr
  rw [pairedQuartic,hr,hs]
  unfold conicPlus conicMinus shiftEval
  field_simp [h₂,hd]
  ring

theorem difference_center_coordinates (h₂ : (2:K) ≠ 0) (d x : K) :
    d*(x-1/2)+d = d*(x+1/2) := by
  field_simp
  ring

variable [Fintype K] [DecidableEq K]

noncomputable def conicRow (x w : K) : ℤ :=
  ∑ y : K, quadraticChar K (conicPlus x y w*conicMinus x y w)

theorem paired_character_conicPencil (h₂ : (2:K) ≠ 0) (d x y : K) (hd : d≠0) :
    quadraticChar K (pairedQuartic (d*(x+1/2)) (d*(x-1/2)) (d*(y+3*x))) =
      quadraticChar K (conicPlus x y d⁻¹*conicMinus x y d⁻¹) := by
  rw [pairedQuartic_conicPencil h₂ d x y hd,map_mul,
    show d^4=(d^2)^2 by ring,quadraticChar_sq_one' (pow_ne_zero 2 hd),one_mul]

/-- The actual mark sum is the sum of a diagonal two-conic pencil over
the nonzero reciprocal scale. No topology or Gauss bound is assumed. -/
theorem off_diagonal_conicPencil (h₂ : ringChar K ≠ 2) :
    offDiagonalOpenMobiusSum h₂ =
      ∑ x : K, ∑ w : {w : K // w≠0}, conicRow x w.val := by
  classical
  rw [off_diagonal_quartic_sum h₂]
  let _ : Fintype (distinctMarks K) := Fintype.ofFinite _
  let g (p : {d : K // d≠0} × K) : ℤ :=
    ∑ u : K, quadraticChar K (pairedQuartic (p.2+p.1.val) p.2 u)
  have hg : (∑ p : distinctMarks K, ∑ u : K,
      quadraticChar K (pairedQuartic p.val.1 p.val.2 u)) =
      ∑ p : {d : K // d≠0} × K, g p :=
    (differenceEquiv (K := K)).symm.sum_comp
      (fun p => ∑ u : K, quadraticChar K (pairedQuartic p.val.1 p.val.2 u)) |>.symm
  rw [hg,Fintype.sum_prod_type]
  let I : {d : K // d≠0} ≃ {w : K // w≠0} :=
    { toFun := fun d => ⟨d.val⁻¹,inv_ne_zero d.property⟩
      invFun := fun w => ⟨w.val⁻¹,inv_ne_zero w.property⟩
      left_inv := fun d => Subtype.ext (inv_inv d.val)
      right_inv := fun w => Subtype.ext (inv_inv w.val) }
  rw [Finset.sum_comm (f := fun (x : K) (w : {w : K // w≠0}) => conicRow x w.val)]
  rw [← I.sum_comp (fun w => ∑ x : K, conicRow x w.val)]
  apply Finset.sum_congr rfl
  intro d _
  let E := (Equiv.subRight (1/2:K)).trans (Equiv.mulLeft₀ d.val d.property)
  rw [← Equiv.sum_comp E (fun s : K => g (d,s))]
  apply Finset.sum_congr rfl
  intro x _
  let E' := (Equiv.addRight (3*x)).trans (Equiv.mulLeft₀ d.val d.property)
  unfold g conicRow
  rw [← Equiv.sum_comp E' (fun u : K =>
    quadraticChar K (pairedQuartic ((E x)+d.val) (E x) u))]
  apply Finset.sum_congr rfl
  intro y _
  change quadraticChar K
    (pairedQuartic (d.val*(x-1/2)+d.val) (d.val*(x-1/2)) (d.val*(y+3*x))) = _
  rw [difference_center_coordinates (Ring.two_ne_zero h₂)]
  exact paired_character_conicPencil (Ring.two_ne_zero h₂) d.val x y d.property

end OddTwin.Prop69OddQuarticConicPencil
