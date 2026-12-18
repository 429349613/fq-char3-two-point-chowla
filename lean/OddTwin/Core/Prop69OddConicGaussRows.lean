module
public import OddTwin.Core.Prop69OddConicGaussExpansion

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69FiniteFieldMidpoint
namespace OddTwin.Prop69OddQuarticConicPencil
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem pencilAdditiveRow_completed (x a t : K) (ht : 1+t≠0) :
    pencilAdditiveRow x a t =
      (∑ y : K, psi K (y^2*(a*(1+t)))) *
        (∑ w : K, psi K (w^2*(a*pencilVertical x t))) *
        psi K (a*((pencilPhase x).eval t/(1+t))) := by
  unfold pencilAdditiveRow
  let c := 3*x*(1-t)/(1+t)
  rw [← Equiv.sum_comp (Equiv.subRight c) (fun y : K =>
    ∑ w : K, psi K (a*(conicPlus x y w+t*conicMinus x y w)))]
  have he (y w : K) :
      psi K (a*(conicPlus x ((Equiv.subRight c) y) w+t*conicMinus x ((Equiv.subRight c) y) w)) =
      psi K (y^2*(a*(1+t)))*psi K (w^2*(a*pencilVertical x t))*
        psi K (a*((pencilPhase x).eval t/(1+t))) := by
    change psi K (a*(conicPlus x (y-c) w+t*conicMinus x (y-c) w)) = _
    rw [pencil_completed x t y w ht,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [he]
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem pencilAdditiveRow_horizontal (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3)
    {x a : K} (hx : x ≠ 0) (ha : a ≠ 0) : pencilAdditiveRow x a (-1)=0 := by
  have h12 : (12:K) ≠ 0 := by
    rw [show (12:K)=(2:K)*6 by norm_num]
    exact mul_ne_zero (Ring.two_ne_zero h₂) (six_ne_zero_of_char h₂ h₃)
  have hh : a*12*x≠0 := mul_ne_zero (mul_ne_zero ha h12) hx
  unfold pencilAdditiveRow
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  have he (y : K) : psi K (a*(conicPlus x y w+(-1)*conicMinus x y w)) =
      psi K (y*(a*12*x)) *
      psi K (a*(pencilVertical x (-1)*w^2+((2*x-1)^3+(2*x+1)^3))) := by
    rw [pencil_horizontal_exception,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.sum_mul,additive_sum,ite_eq_right hh,zero_mul]

private theorem nonzero_additive_sum (c : K) :
    (∑ a : K, if a=0 then (0:ℂ) else psi K (a*c)) =
      (if c=0 then (Fintype.card K : ℂ) else 0)-1 := by
  classical
  have hh (a : K) : (if a=0 then (0:ℂ) else psi K (a*c)) =
      psi K (a*c)-(if a=0 then 1 else 0) := by
    by_cases ha : a=0 <;> simp [ha]
  simp_rw [hh]
  rw [Finset.sum_sub_distrib,additive_sum]
  simp

theorem completed_pencil_parameter (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3)
    {x : K} (hx : x ≠ 0) (t : K) :
    (∑ a : K, if a=0 then 0 else complexQuadChar t*pencilAdditiveRow x a t) =
      gauss K^2*(pencilContribution x t : ℂ) := by
  classical
  by_cases ht : 1+t=0
  · have htt : t= -1 := by linear_combination ht
    rw [pencilContribution,ite_eq_left ht,Int.cast_zero,mul_zero,htt]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a=0
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha,pencilAdditiveRow_horizontal h₂ h₃ hx ha,mul_zero]
  · rw [pencilContribution,ite_eq_right ht]
    let P := 1+t
    let R := pencilVertical x t
    let C := (pencilPhase x).eval t/(1+t)
    let q : ℂ := Fintype.card K
    by_cases hv : pencilVertical x t=0
    · rw [ite_eq_left hv]
      have he (a : K) :
          (if a=0 then 0 else complexQuadChar t*pencilAdditiveRow x a t) =
            (gauss K*q*complexQuadChar (t*P)) *
              (complexQuadChar a*psi K (a*C)) := by
        by_cases ha : a=0
        · subst a
          simp
        · rw [ite_eq_right ha,pencilAdditiveRow_completed x a t ht,
            square_additive_sum h₂ (mul_ne_zero ha ht)]
          simp only [hv,mul_zero,AddChar.map_zero_eq_one,Finset.sum_const,
            Finset.card_univ,Nat.smul_one_eq_cast]
          change complexQuadChar t*(complexQuadChar (a*P)*gauss K*q*psi K (a*C)) = _
          simp only [map_mul]
          ring
      simp_rw [he]
      rw [← Finset.mul_sum,shifted_gauss h₂]
      rw [Int.cast_mul,Int.cast_natCast,← complexQuadChar_apply]
      change gauss K*q*complexQuadChar (t*P)*(complexQuadChar C*gauss K) =
        gauss K^2*(q*complexQuadChar (t*P*C))
      simp only [map_mul]
      ring
    · rw [ite_eq_right hv]
      have he (a : K) :
          (if a=0 then 0 else complexQuadChar t*pencilAdditiveRow x a t) =
            (gauss K^2*complexQuadChar (t*P*R))*
              (if a=0 then 0 else psi K (a*C)) := by
        by_cases ha : a=0
        · simp [ha]
        · rw [ite_eq_right ha,ite_eq_right ha,pencilAdditiveRow_completed x a t ht,
            square_additive_sum h₂ (mul_ne_zero ha ht),
            square_additive_sum h₂ (mul_ne_zero ha hv)]
          change complexQuadChar t*
              (complexQuadChar (a*P)*gauss K*(complexQuadChar (a*R)*gauss K)*
                psi K (a*C)) = _
          simp only [map_mul]
          calc
            _ = (complexQuadChar a*complexQuadChar a)*
                (gauss K^2*(complexQuadChar t*complexQuadChar P*complexQuadChar R)*
                  psi K (a*C)) := by ring
            _ = _ := by rw [complexQuadChar_square a ha,one_mul]
      simp_rw [he]
      rw [← Finset.mul_sum,nonzero_additive_sum]
      have hc : C=0 ↔ (pencilPhase x).eval t=0 := by dsimp [C]; simp [div_eq_mul_inv,ht]
      rw [show (if C=0 then q else 0) = if (pencilPhase x).eval t=0 then q else 0 by
        simp only [hc]]
      push_cast
      simp only [← complexQuadChar_apply]
      ring

/-- Actual completed conic row equals its explicit integer pencil sum. -/
theorem completedConicRow_exact (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3)
    {x : K} (hx : x ≠ 0) :
    completedConicRow x = ∑ t : K, pencilContribution x t := by
  have he := completedConicRow_gauss h₂ x
  simp_rw [completed_pencil_parameter h₂ h₃ hx] at he
  rw [← Finset.mul_sum] at he
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 (gauss_nonzero h₂)) he

end OddTwin.Prop69OddQuarticConicPencil
