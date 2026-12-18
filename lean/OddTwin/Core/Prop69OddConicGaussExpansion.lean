module
public import OddTwin.Core.Prop69OddConicGaussBasics

@[expose] public section
open scoped BigOperators
namespace OddTwin.Prop69OddQuarticConicPencil
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def completedConicRow (x : K) : ℤ :=
  ∑ y : K, ∑ w : K, quadraticChar K (conicPlus x y w*conicMinus x y w)

noncomputable def pencilAdditiveRow (x a t : K) : ℂ :=
  ∑ y : K, ∑ w : K, psi K (a*(conicPlus x y w+t*conicMinus x y w))

theorem complexQuadChar_square (a : K) (ha : a ≠ 0) :
    complexQuadChar a * complexQuadChar a = 1 := by
  rw [← map_mul,← pow_two,complexQuadChar_apply,quadraticChar_sq_one' ha,Int.cast_one]

theorem gauss_pair_expansion (h₂ : ringChar K ≠ 2) (f g : K) :
    gauss K ^ 2 * complexQuadChar (f*g) =
      ∑ a : K, ∑ t : K, if a=0 then 0 else
        complexQuadChar t * psi K (a*(f+t*g)) := by
  classical
  have hf := shifted_gauss h₂ f
  have hg := shifted_gauss h₂ g
  rw [map_mul,show gauss K ^ 2 * (complexQuadChar f*complexQuadChar g) =
    (complexQuadChar f*gauss K)*(complexQuadChar g*gauss K) by ring,← hf,← hg]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a=0
  · subst a
    simp
  · simp only [ha,ite_false]
    rw [Finset.mul_sum]
    have hu := Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun b : K =>
      (complexQuadChar a*psi K (a*f))*(complexQuadChar b*psi K (b*g)))
    rw [← hu]
    apply Finset.sum_congr rfl
    intro t _
    change (complexQuadChar a*psi K (a*f))*
      (complexQuadChar (a*t)*psi K ((a*t)*g)) = _
    rw [map_mul (complexQuadChar : MulChar K ℂ) a t]
    have hh : a*(f+t*g)=a*f+(a*t)*g := by ring
    rw [hh,AddChar.map_add_eq_mul]
    calc
      _ = (complexQuadChar a*complexQuadChar a)*
          (complexQuadChar t*(psi K (a*f)*psi K (a*t*g))) := by ring
      _ = _ := by rw [complexQuadChar_square a ha,one_mul]

/-- Sum the pointwise Gauss product identity and complete the two-dimensional
additive pencil before any absolute-value estimate. -/
theorem completedConicRow_gauss (h₂ : ringChar K ≠ 2) (x : K) :
    gauss K ^ 2 * (completedConicRow x : ℂ) =
      ∑ t : K, ∑ a : K, if a=0 then 0 else
        complexQuadChar t * pencilAdditiveRow x a t := by
  classical
  let f (y w a t : K) : ℂ := if a=0 then 0 else
    complexQuadChar t*psi K (a*(conicPlus x y w+t*conicMinus x y w))
  unfold completedConicRow
  push_cast
  simp_rw [Finset.mul_sum,← complexQuadChar_apply,gauss_pair_expansion h₂]
  change (∑ y : K, ∑ w : K, ∑ a : K, ∑ t : K, f y w a t) = _
  have h₁ (y : K) : (∑ w : K, ∑ a : K, ∑ t : K, f y w a t) =
      ∑ a : K, ∑ w : K, ∑ t : K, f y w a t := Finset.sum_comm
  simp_rw [h₁]
  rw [Finset.sum_comm]
  have h₂' (a y : K) : (∑ w : K, ∑ t : K, f y w a t) =
      ∑ t : K, ∑ w : K, f y w a t := Finset.sum_comm
  simp_rw [h₂']
  have h₃ (a : K) : (∑ y : K, ∑ t : K, ∑ w : K, f y w a t) =
      ∑ t : K, ∑ y : K, ∑ w : K, f y w a t := Finset.sum_comm
  simp_rw [h₃]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a=0
  · simp [f,ha]
  · simp only [f,ha,ite_false,pencilAdditiveRow,Finset.mul_sum]

end OddTwin.Prop69OddQuarticConicPencil
