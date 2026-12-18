module
public import OddTwin.Core.Prop69TernaryShiftTrace
public import OddTwin.Core.Prop69TernaryTraceKernels
public import OddTwin.Core.Prop69TernaryQuarticSecondMoment

@[expose] public section
open scoped BigOperators
open OddTwin.Prop69TernaryTraceKernels OddTwin.Prop69FiniteFieldMidpoint
open OddTwin.Prop69FiniteFieldOffDiagonalReduction
namespace OddTwin.Prop69TernaryQuarticTransform

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3] [Algebra (ZMod 3) K]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def firstWeight (z : K) : ℤ := quadraticChar K (1-z^2)

noncomputable def normalizedFirst (k : K) : ℤ :=
  ∑ z : K, if traceMul z k=0 then firstWeight z else 0

theorem firstCorrelation_normalized (k : K) (hk : k ≠ 0) :
    firstCorrelation k = 3*normalizedFirst k := by
  classical
  rw [firstCorrelation_trace_zero]
  unfold normalizedFirst
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero]
  congr 1
  let f (z : K) : ℤ := if ternaryTrace z=0 then quadraticChar K (k^2-z^2) else 0
  have hf := Equiv.sum_comp (Equiv.mulLeft₀ k hk) f
  have hl : (∑ z : K, f z) = ∑ z ∈ Finset.univ.filter
      (fun z : K => ternaryTrace z=0), quadraticChar K (k^2-z^2) := by
    simp only [f,Finset.sum_ite,Finset.sum_const_zero,add_zero]
  rw [← hl,← hf,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  change f (k*z) = if traceMul z k=0 then firstWeight z else 0
  unfold f firstWeight
  rw [traceMul_apply,mul_comm z k]
  congr 1
  rw [show k^2-(k*z)^2=k^2*(1-z^2) by ring,map_mul,quadraticChar_sq_one' hk,one_mul]

omit [Algebra (ZMod 3) K] in
theorem firstWeight_sum :
    (∑ z : K, firstWeight z) = -(quadraticChar K (-1)) := by
  unfold firstWeight
  simp_rw [show ∀ z : K, 1-z^2 = (-1)*(z^2+(-1)) by intro z; ring,map_mul]
  rw [← Finset.mul_sum,quadraticChar_sum_square_add char_three_ne_two (neg_ne_zero.mpr one_ne_zero)]
  ring

noncomputable def incidence (a b : K) : Finset K :=
  Finset.univ.filter fun x => traceMul a x=0 ∧ traceMul b x=0

omit [DecidableEq K] [CharP K 3] in
private theorem incidence_card_independent (a b : K) (ha : a ≠ 0)
    (hab : ∀ c : ZMod 3, b ≠ c • a) :
    (incidence a b).card*9 = Fintype.card K := by
  classical
  have h := tracePair_kernel_card ha hab
  rw [Nat.card_eq_fintype_card (α := K)] at h
  have he : (incidence a b).card = Nat.card ((tracePair a b).toAddMonoidHom.ker) := by
    unfold incidence
    rw [← Set.toFinset_ofPred,Set.toFinset_card,← Nat.card_eq_fintype_card]
    change Nat.card {x : K // traceMul a x=0 ∧ traceMul b x=0} = _
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    change _ ↔ (traceMul a x,traceMul b x)=(0,0)
    simp
  rw [he]
  exact h

omit [DecidableEq K] [CharP K 3] in
private theorem incidence_card_le_rank_one (a b : K) (ha : a ≠ 0) :
    (incidence a b).card*3 ≤ Fintype.card K := by
  classical
  let U := Finset.univ.filter (fun x : K => traceMul a x=0)
  have hle : (incidence a b).card ≤ U.card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩
  have he : U.card = Nat.card ((traceMul a).toAddMonoidHom.ker) := by
    unfold U
    rw [← Set.toFinset_ofPred,Set.toFinset_card,← Nat.card_eq_fintype_card]
    rfl
  rw [← Nat.card_eq_fintype_card,← traceMul_kernel_card ha,← he]
  omega

omit [Fintype K] [DecidableEq K] [CharP K 3] in
private theorem independent_unless_three (a b : K)
    (h₀ : b ≠ 0) (h₁ : b ≠ a) (h₂ : b ≠ -a) :
    ∀ c : ZMod 3, b ≠ c • a := by
  intro c
  fin_cases c
  · change b ≠ (0:ZMod 3) • a
    simpa using h₀
  · change b ≠ (1:ZMod 3) • a
    simpa using h₁
  · have h : (2:ZMod 3) = -1 := by decide
    change b ≠ (2:ZMod 3) • a
    simpa [h] using h₂

private def indicator (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

omit [CharP K 3] in
private theorem incidence_error (a b : K) :
    |9*((incidence a b).card : ℤ)-(Fintype.card K : ℤ)| ≤
      8*(Fintype.card K : ℤ)*indicator (a=0) +
      2*(Fintype.card K : ℤ)*(indicator (b=0)+indicator (b=a)+indicator (b= -a)) := by
  classical
  let q : ℤ := Fintype.card K
  have hq : 0 ≤ q := by positivity
  have hn : (0:ℤ) ≤ (incidence a b).card := by positivity
  change |9*((incidence a b).card : ℤ)-q| ≤ _
  have hi (p : Prop) [Decidable p] : 0 ≤ indicator p := by unfold indicator; split <;> decide
  by_cases ha : a=0
  · have hU : ((incidence a b).card:ℤ) ≤ q := by
      dsimp [q]
      exact_mod_cast Finset.card_le_univ (incidence a b)
    rw [abs_le,show indicator (a=0)=1 by simp [indicator,ha],mul_one]
    constructor <;> linarith [mul_nonneg (show 0 ≤ 2*q by omega)
      (show 0 ≤ indicator (b=0)+indicator (b=a)+indicator (b= -a) by
        linarith [hi (b=0),hi (b=a),hi (b= -a)])]
  · by_cases h : b=0 ∨ b=a ∨ b= -a
    · have hU : ((incidence a b).card:ℤ)*3 ≤ q := by
        dsimp [q]
        exact_mod_cast incidence_card_le_rank_one a b ha
      have hsum : 1 ≤ indicator (b=0)+indicator (b=a)+indicator (b= -a) := by
        rcases h with h | h | h
        · have : indicator (b=0)=1 := by simp [indicator,h]
          linarith [hi (b=a),hi (b= -a)]
        · have : indicator (b=a)=1 := by simp [indicator,h]
          linarith [hi (b=0),hi (b= -a)]
        · have : indicator (b= -a)=1 := by simp [indicator,h]
          linarith [hi (b=0),hi (b=a)]
      have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*q by omega)
      rw [abs_le,show indicator (a=0)=0 by simp [indicator,ha],mul_zero,zero_add]
      constructor <;> linarith
    · push Not at h
      have hU : ((incidence a b).card:ℤ)*9 = q := by
        dsimp [q]
        exact_mod_cast incidence_card_independent a b ha (independent_unless_three a b h.1 h.2.1 h.2.2)
      change |9*((incidence a b).card : ℤ)-q| ≤ _
      rw [mul_comm (9:ℤ),hU,sub_self,abs_zero]
      simp [indicator,ha,h.1,h.2.1,h.2.2]

omit [CharP K 3] in
private theorem normalizedFirst_expand :
    (∑ k : K, (normalizedFirst k)^2) =
      ∑ a : K, ∑ b : K, firstWeight a*firstWeight b*((incidence a b).card : ℤ) := by
  classical
  unfold normalizedFirst
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have he (k : K) : (if traceMul a k=0 then firstWeight a else 0)*
      (if traceMul b k=0 then firstWeight b else 0) =
      if traceMul a k=0 ∧ traceMul b k=0 then firstWeight a*firstWeight b else 0 := by
    by_cases ha : traceMul a k=0 <;> by_cases hb : traceMul b k=0 <;> simp only [ha,hb,ite_true,ite_false,true_and,false_and,and_false,mul_zero,zero_mul]
  simp_rw [he]
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  exact mul_comm _ _

omit [CharP K 3] [Algebra (ZMod 3) K] in
private theorem firstWeight_abs_le (z : K) : |firstWeight z| ≤ 1 := by
  unfold firstWeight
  rcases quadraticChar_isQuadratic K (1-z^2) with h | h | h <;> rw [h] <;> decide

private theorem normalizedFirst_scaled_bound :
    9*(∑ k : K, (normalizedFirst k)^2) ≤ 15*(Fintype.card K : ℤ)^2 := by
  classical
  let q : ℤ := Fintype.card K
  have hq : 0 ≤ q := by positivity
  have hq₁ : 1 ≤ q := by
    have h : (0:ℤ)<q := by positivity
    omega
  let E (a b : K) := 8*q*indicator (a=0) +
    2*q*(indicator (b=0)+indicator (b=a)+indicator (b= -a))
  have hp (a b : K) :
      9*(firstWeight a*firstWeight b*((incidence a b).card:ℤ)) ≤
      q*(firstWeight a*firstWeight b)+E a b := by
    let n : ℤ := (incidence a b).card
    let A := firstWeight a*firstWeight b
    have he : |9*n-q| ≤ E a b := incidence_error a b
    have hA : |A| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (firstWeight_abs_le a) (firstWeight_abs_le b)
        (abs_nonneg _) (by decide)).trans (by decide)
    have hB : (9*n-q)*A ≤ E a b := calc
      _ ≤ |(9*n-q)*A| := le_abs_self _
      _ = |9*n-q| * |A| := abs_mul _ _
      _ ≤ |9*n-q| * 1 := mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      _ = |9*n-q| := mul_one _
      _ ≤ _ := he
    change 9*(A*n) ≤ q*A+E a b
    linarith
  have hiSum (a : K) : (∑ b : K, indicator (b=a)) = 1 := by simp [indicator]
  have hE (a : K) : (∑ b : K, E a b) = q*(8*q*indicator (a=0))+6*q := by
    unfold E
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Finset.mul_sum]
    simp only [Finset.sum_add_distrib,hiSum]
    change q*(8*q*indicator (a=0))+2*q*(1+1+1) = _
    ring
  have hErr : (∑ a : K, ∑ b : K, E a b) = 14*q^2 := by
    simp_rw [hE]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hiSum,
      Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    change q*(8*q*1)+q*(6*q) = _
    ring
  have hmain : (∑ a : K, ∑ b : K, q*(firstWeight a*firstWeight b)) =
      q*(∑ z : K, firstWeight z)^2 := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [normalizedFirst_expand]
  simp_rw [Finset.mul_sum]
  calc
    _ ≤ ∑ a : K, ∑ b : K, (q*(firstWeight a*firstWeight b)+E a b) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hp a b
    _ = q*(∑ z : K, firstWeight z)^2 + 14*q^2 := by
      simp_rw [Finset.sum_add_distrib]
      rw [hmain,hErr]
    _ ≤ _ := by
      rw [firstWeight_sum,neg_sq,quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
      change q*1+14*q^2 ≤ 15*q^2
      nlinarith [mul_nonneg hq (show 0 ≤ q-1 by omega)]

omit [CharP K 3] [Algebra (ZMod 3) K] in
private theorem firstCorrelation_abs_le (k : K) :
    |firstCorrelation k| ≤ (Fintype.card K : ℤ) := by
  unfold firstCorrelation
  calc
    _ ≤ ∑ t : K, |quadraticChar K (k^2-(shiftEval t)^2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : K, (1:ℤ) := by
      apply Finset.sum_le_sum
      intro t _
      rcases quadraticChar_isQuadratic K (k^2-(shiftEval t)^2) with h | h | h <;>
        rw [h] <;> decide
    _ = _ := by simp

theorem firstCorrelation_moment_bound :
    (∑ k : K, (firstCorrelation k)^2) ≤ 16*(Fintype.card K : ℤ)^2 := by
  classical
  let q : ℤ := Fintype.card K
  have hp (k : K) : (firstCorrelation k)^2 ≤
      9*(normalizedFirst k)^2+if k=0 then q^2 else 0 := by
    by_cases hk : k=0
    · rw [ite_eq_left hk]
      have h := firstCorrelation_abs_le k
      have hs := mul_le_mul h h (abs_nonneg _) (by positivity : 0 ≤ q)
      have hsq : (firstCorrelation k)^2 ≤ q^2 := by
        simpa only [← pow_two,sq_abs] using hs
      nlinarith [sq_nonneg (normalizedFirst k)]
    · rw [firstCorrelation_normalized k hk,ite_eq_right hk]
      ring_nf
      exact le_refl _
  calc
    _ ≤ ∑ k : K, (9*(normalizedFirst k)^2+if k=0 then q^2 else 0) :=
      Finset.sum_le_sum fun k _ => hp k
    _ = 9*(∑ k : K, (normalizedFirst k)^2)+q^2 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp
    _ ≤ _ := by linarith [normalizedFirst_scaled_bound (K := K)]

end OddTwin.Prop69TernaryQuarticTransform
