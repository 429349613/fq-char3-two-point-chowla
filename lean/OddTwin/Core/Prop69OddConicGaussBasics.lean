module
public import OddTwin.Core.Prop69OddConicPencilTermBounds
public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import Mathlib.NumberTheory.GaussSum

@[expose] public section
open scoped BigOperators
namespace OddTwin.Prop69OddQuarticConicPencil
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def complexQuadChar : MulChar K ℂ :=
  (quadraticChar K).ringHomComp (Int.castRingHom ℂ)

@[simp] theorem complexQuadChar_apply (t : K) : complexQuadChar t = (quadraticChar K t : ℂ) := rfl

noncomputable abbrev psi (K : Type*) [Field K] [Fintype K] : AddChar K ℂ :=
  AddChar.FiniteField.primitiveChar_to_Complex K

noncomputable abbrev gauss (K : Type*) [Field K] [Fintype K] [DecidableEq K] : ℂ :=
  gaussSum complexQuadChar (psi K)

private theorem complexQuadChar_not_one (h₂ : ringChar K ≠ 2) :
    (complexQuadChar : MulChar K ℂ) ≠ 1 := by
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' h₂
  intro h
  have hx := congrArg (fun χ : MulChar K ℂ => χ u.val) h
  simp only [complexQuadChar_apply,hu,Int.cast_neg,Int.cast_one,MulChar.one_apply_coe] at hx
  norm_num at hx

theorem gauss_nonzero (h₂ : ringChar K ≠ 2) : gauss K ≠ 0 := by
  exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (complexQuadChar_not_one h₂) (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K)

theorem additive_sum (a : K) : (∑ x : K, psi K (x*a)) =
    if a=0 then (Fintype.card K : ℂ) else 0 := by
  classical
  simpa only [apply_ite,Nat.cast_zero] using AddChar.sum_mulShift a (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K)

theorem shifted_gauss (h₂ : ringChar K ≠ 2) (a : K) :
    (∑ x : K, complexQuadChar x*psi K (x*a)) = complexQuadChar a*gauss K := by
  classical
  by_cases ha : a=0
  · subst a
    simp only [mul_zero,AddChar.map_zero_eq_one,mul_one,complexQuadChar_apply,quadraticChar_zero,
      Int.cast_zero,zero_mul]
    exact_mod_cast quadraticChar_sum_zero (F := K) h₂
  · let u := Units.mk0 a ha
    have he := gaussSum_mulShift_eq complexQuadChar (psi K) u
    have hχ : complexQuadChar.IsQuadratic (R := K) := by
      intro t
      rcases quadraticChar_isQuadratic K t with h | h | h <;> simp [h]
    rw [hχ.inv] at he
    simp only [gaussSum,AddChar.mulShift_apply] at he
    simpa only [u,Units.val_mk0,mul_comm a,gaussSum] using he

theorem square_additive_sum (h₂ : ringChar K ≠ 2) {a : K} (ha : a≠0) :
    (∑ x : K, psi K (x^2*a)) = complexQuadChar a*gauss K := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun x : K => x^2)]
  have h (t : K) : (∑ x ∈ Finset.univ.filter (fun x : K => x^2=t), psi K (x^2*a)) =
      (1+complexQuadChar t)*psi K (t*a) := by
    have hs : (∑ x ∈ Finset.univ.filter (fun x : K => x^2=t), psi K (x^2*a)) =
        ∑ _x ∈ Finset.univ.filter (fun x : K => x^2=t), psi K (t*a) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [hs,Finset.sum_const,nsmul_eq_mul]
    congr 1
    rw [← Set.toFinset_ofPred,complexQuadChar_apply]
    exact_mod_cast (quadraticChar_card_sqrts h₂ t).trans (add_comm _ _)
  simp_rw [h,add_mul,Finset.sum_add_distrib,one_mul]
  rw [additive_sum,ite_eq_right ha,zero_add,shifted_gauss h₂]

end OddTwin.Prop69OddQuarticConicPencil
