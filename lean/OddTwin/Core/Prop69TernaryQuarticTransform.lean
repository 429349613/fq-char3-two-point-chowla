module
public import OddTwin.Core.Prop69FiniteFieldOffDiagonalReduction

@[expose] public section

open scoped BigOperators
open OddTwin.Prop69FiniteFieldOffDiagonalReduction

namespace OddTwin.Prop69TernaryQuarticTransform
variable {K : Type*} [Field K] [CharP K 3]

theorem shift_ternary (x : K) : shiftEval x=x-x^3 := by
  have h : (3:K)=0 := CharP.cast_eq_zero K 3
  unfold shiftEval
  linear_combination x^3*h

theorem shift_add (x y : K) : shiftEval (x+y)=shiftEval x+shiftEval y := by
  simp only [shift_ternary]
  have h : (3:K)=0 := CharP.cast_eq_zero K 3
  linear_combination -(x^2*y+x*y^2)*h

/-- Exact completed coordinates for the ternary quartic. The square variable
is sent to the sum of the two linear-factor values, and the difference is
a translated additive cubic. -/
theorem paired_quartic_ternary (s d u : K) (hd : d≠0) :
    pairedQuartic (s+d) s u =
      (((2*d*u^2-shiftEval d)^2-(shiftEval (s-d))^2))/d^2 := by
  have h : (3:K)=0 := CharP.cast_eq_zero K 3
  have hfour : (4:K)=1 := by linear_combination h
  have hsub : s-(s+d) = -d := by ring
  have hadd : s+d-s=d := by ring
  have hneg : shiftEval (-d) = -shiftEval d := by rw [shift_ternary,shift_ternary]; ring
  unfold pairedQuartic
  rw [hsub,hadd,hfour,h,zero_mul,zero_sub,one_mul,one_mul,shift_add]
  rw [sub_eq_add_neg s d,shift_add,hneg]
  field_simp [hd]
  ring_nf
  have htwo : (2:K) = -1 := by linear_combination h
  rw [hfour,htwo]
  ring

variable [Fintype K] [DecidableEq K]

theorem paired_character_ternary (s d u : K) (hd : d≠0) :
    quadraticChar K (pairedQuartic (s+d) s u) =
      quadraticChar K ((2*d*u^2-shiftEval d)^2-(shiftEval (s-d))^2) := by
  rw [paired_quartic_ternary s d u hd, div_eq_mul_inv, ← inv_pow, map_mul]
  rw [map_pow,quadraticChar_sq_one (inv_ne_zero hd),mul_one]

/-- Completion of the whole ordered row at fixed nonzero mark difference. -/
theorem summed_shift_row (d : K) (hd : d ≠ 0) :
    (∑ s : K, ∑ u : K, quadraticChar K (pairedQuartic (s+d) s u)) =
      ∑ u : K, ∑ t : K, quadraticChar K
        ((2*d*u^2-shiftEval d)^2-(shiftEval t)^2) := by
  simp_rw [paired_character_ternary _ _ _ hd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact (Equiv.subRight d).sum_comp (fun t : K => quadraticChar K
    ((2*d*u^2-shiftEval d)^2-(shiftEval t)^2))

noncomputable def firstCorrelation (k : K) : ℤ :=
  ∑ t : K, quadraticChar K (k^2-(shiftEval t)^2)

/-- Exact fiber multiplicities for replacing the square variable by k. -/
theorem weighted_shift_row (d : K) (hd : d ≠ 0) :
    (∑ s : K, ∑ u : K, quadraticChar K (pairedQuartic (s+d) s u)) =
      ∑ k : K, (1+quadraticChar K ((k+shiftEval d)/(2*d)))*firstCorrelation k := by
  classical
  have h₃ : ringChar K = 3 := ringChar.eq K 3
  have h₂ : ringChar K ≠ 2 := by rw [h₃]; decide
  have h2d : 2*d ≠ 0 := mul_ne_zero (Ring.two_ne_zero h₂) hd
  rw [summed_shift_row d hd]
  change (∑ u : K, firstCorrelation (2*d*u^2-shiftEval d)) = _
  rw [← Finset.sum_fiberwise Finset.univ (fun u : K => 2*d*u^2-shiftEval d)]
  apply Finset.sum_congr rfl
  intro k _
  let U : Finset K := Finset.univ.filter (fun u : K => 2*d*u^2-shiftEval d=k)
  have hU : (U.card : ℤ) = 1+quadraticChar K ((k+shiftEval d)/(2*d)) := by
    have hfilter : U = {x : K | x^2=(k+shiftEval d)/(2*d)}.toFinset := by
      ext u
      simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_toFinset,Set.mem_ofPred_eq]
      rw [eq_div_iff h2d,sub_eq_iff_eq_add,mul_comm (u^2)]
    rw [hfilter,quadraticChar_card_sqrts h₂,add_comm]
  change (∑ u ∈ U, firstCorrelation (2*d*u^2-shiftEval d)) = _
  calc
    _ = ∑ _u ∈ U, firstCorrelation k := by
      apply Finset.sum_congr rfl
      intro u hu
      have he : 2*d*u^2-shiftEval d = k := (Finset.mem_filter.mp hu).2
      rw [he]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hU]

open OddTwin.Prop69FiniteFieldPositiveFactors OddTwin.Prop69FiniteFieldDiagonalMobius

/-- Distinct ordered marks in difference-first form. -/
def differenceEquiv : distinctMarks K ≃ ({d : K // d ≠ 0} × K) where
  toFun p := (⟨p.val.1-p.val.2,sub_ne_zero.mpr p.property⟩,p.val.2)
  invFun p := ⟨(p.2+p.1.val,p.2),by
    change p.2+p.1.val ≠ p.2
    intro h
    exact p.1.property (by linear_combination h)⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (by change p.val.2+(p.val.1-p.val.2)=p.val.1; ring) rfl
  right_inv p := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change p.2+p.1.val-p.2=p.1.val
    ring

noncomputable def secondCorrelation (k : K) : ℤ :=
  ∑ d : {d : K // d ≠ 0}, quadraticChar K ((k+shiftEval d.val)/(2*d.val))

/-- The literal off-diagonal Möbius sum separates into two one-dimensional
correlation factors after completing the common square coordinate. -/
theorem off_diagonal_separated (h₂ : ringChar K ≠ 2) :
    offDiagonalOpenMobiusSum h₂ =
      ∑ k : K, ((Fintype.card {d : K // d ≠ 0} : ℤ)+secondCorrelation k)*
        firstCorrelation k := by
  classical
  rw [off_diagonal_quartic_sum h₂]
  let _ : Fintype (distinctMarks K) := Fintype.ofFinite _
  let g (p : {d : K // d ≠ 0} × K) : ℤ :=
    ∑ u : K, quadraticChar K (pairedQuartic (p.2+p.1.val) p.2 u)
  have hs : (∑ p : distinctMarks K, ∑ u : K,
      quadraticChar K (pairedQuartic p.val.1 p.val.2 u)) =
      ∑ p : {d : K // d ≠ 0} × K, g p :=
    (differenceEquiv (K := K)).symm.sum_comp
      (fun p => ∑ u : K, quadraticChar K (pairedQuartic p.val.1 p.val.2 u)) |>.symm
  rw [hs,Fintype.sum_prod_type]
  change (∑ d : {d : K // d ≠ 0}, ∑ s : K, ∑ u : K,
    quadraticChar K (pairedQuartic (s+d.val) s u)) = _
  have hr (d : {d : K // d ≠ 0}) := weighted_shift_row d.val d.property
  simp_rw [hr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const]
  simp [secondCorrelation]

end OddTwin.Prop69TernaryQuarticTransform
