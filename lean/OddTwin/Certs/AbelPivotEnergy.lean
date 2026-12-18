module

public import OddTwin.Certs.AbelLayerRough
import Mathlib.Tactic

/-! Abel energy of a genuine pivot difference. This is a model-side
squared norm after a right-prime pivot, distinct from the previously
proved off-diagonal overlap. It is not an empirical norm comparison. -/

@[expose] public section
namespace OddTwin.Certs.ModelLayers.PivotEnergy

open Finset
open scoped BigOperators Classical

noncomputable section

def clip (s : ℝ) : ℝ := min 1 (max 0 s)

private theorem clip_nonneg (s : ℝ) : 0≤clip s := le_min zero_le_one (le_max_left _ _)
private theorem clip_le_one (s : ℝ) : clip s≤1 := min_le_left _ _
private theorem clip_mono : Monotone clip := fun _ _ h=>min_le_min le_rfl (max_le_max le_rfl h)

private theorem clip_zero (s : ℝ) (hs : s≤0) : clip s=0 := by simp [clip,max_eq_left hs]
private theorem clip_one (s : ℝ) (hs : 1≤s) : clip s=1 := by
  simp [clip,max_eq_right (zero_le_one.trans hs),min_eq_left hs]

private theorem min_max_eq_pos_sub (δ x : ℝ) (hδ : 0≤δ) :
    min δ (max 0 x) = max 0 x - max 0 (x-δ) := by
  by_cases hx : x≤0
  · simp [max_eq_left hx,max_eq_left (show x-δ≤0 by linarith),min_eq_right hδ]
  by_cases h : x≤δ
  · simp [max_eq_right (le_of_not_ge hx),max_eq_left (sub_nonpos.2 h),min_eq_right h]
  · rw [max_eq_right (le_of_not_ge hx),max_eq_right (sub_nonneg.2 (le_of_not_ge h)),
      min_eq_left (le_of_not_ge h)]
    ring

private theorem ramp_scale_pos_parts (δ : ℝ) (hδ : 0<δ) (i : ℕ) (s : ℝ) :
    δ*ramp δ i s = max 0 (((i:ℝ)+1)*δ-s)-max 0 ((i:ℝ)*δ-s) := by
  rw [ramp,mul_min_of_nonneg _ _ hδ.le,mul_one,← mul_div_assoc,mul_comm δ,
    mul_div_cancel_right₀ _ hδ.ne',min_max_eq_pos_sub δ _ hδ.le]
  congr 2
  ring

/-- The sampled slope is an exact difference of two monotone clipped
steps, even when a single integer step straddles a kink. -/
theorem ramp_diff_as_clipped_steps (δ : ℝ) (hδ : 0<δ) (i s : ℕ) :
    δ*rampDiff δ i s =
      clip (((i:ℝ)+1)*δ-(s:ℝ))-clip ((i:ℝ)*δ-(s:ℝ)) := by
  unfold rampDiff
  rw [mul_sub,ramp_scale_pos_parts δ hδ,ramp_scale_pos_parts δ hδ]
  simp only [clip,min_max_eq_pos_sub 1 _ zero_le_one]
  have h₁ : ((i:ℝ)+1)*δ-((s:ℝ)+1)=((i:ℝ)+1)*δ-(s:ℝ)-1 := by ring
  have h₂ : (i:ℝ)*δ-((s:ℝ)+1)=(i:ℝ)*δ-(s:ℝ)-1 := by ring
  rw [h₁,h₂]
  ring

private theorem unit_telescope (g : ℕ→ℝ) (B a : ℕ) :
    ∑ t∈range B,(g (t+a)-g (t+a+1))=g a-g (B+a) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ,ih,show B+1+a=B+a+1 by omega]
    ring

private theorem antitone_bounded_shift_sum (g : ℕ→ℝ) (_hg : Antitone g)
    (h0 : ∀ j,0≤g j) (h1 : ∀ j,g j≤1) (B w : ℕ) :
    ∑ t∈range B,(g t-g (t+w))≤w := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hh :
        ∑ t∈range B,(g t-g (t+(w+1))) =
          (∑ t∈range B,(g t-g (t+w)))+(∑ t∈range B,(g (t+w)-g (t+w+1))) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      rw [show t+(w+1)=t+w+1 by omega]
      ring
    rw [hh,unit_telescope,Nat.cast_succ]
    linarith only [ih,h1 w,h0 (B+w)]

/-- Total variation bound for translating the actual sampled slope by
w lattice places. Neither a tail width nor the layer index costs a factor. -/
theorem ramp_diff_shift_lone (δ : ℝ) (hδ : 0<δ) (B i v w : ℕ) :
    ∑ t∈range B,|rampDiff δ i (t+v)-rampDiff δ i (t+w+v)|≤2*(w:ℝ)/δ := by
  let g (u : ℝ) (t : ℕ) := clip (u-((t+v:ℕ):ℝ))
  have hA (u : ℝ) : Antitone (g u) := by
    intro s t hs
    apply clip_mono
    push_cast
    have hst : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs
    linarith
  let U := ((i:ℝ)+1)*δ
  let L := (i:ℝ)*δ
  have hs (t : ℕ) :
      δ*|rampDiff δ i (t+v)-rampDiff δ i (t+w+v)|≤
        (g U t-g U (t+w))+(g L t-g L (t+w)) := by
    have hmul : δ*|rampDiff δ i (t+v)-rampDiff δ i (t+w+v)| =
        |δ*rampDiff δ i (t+v)-δ*rampDiff δ i (t+w+v)| := by
      rw [← mul_sub,abs_mul,abs_of_nonneg hδ.le]
    rw [hmul,ramp_diff_as_clipped_steps δ hδ,ramp_diff_as_clipped_steps δ hδ]
    have hup : 0≤g U t-g U (t+w) := sub_nonneg.2 (hA _ (Nat.le_add_right t w))
    have hlo : 0≤g L t-g L (t+w) := sub_nonneg.2 (hA _ (Nat.le_add_right t w))
    change |(g U t-g L t)-(g U (t+w)-g L (t+w))|≤_
    exact abs_le.2 ⟨by linarith,by linarith⟩
  apply (le_div_iff₀ hδ).2
  rw [mul_comm,mul_sum]
  calc
    _ ≤ ∑ t∈range B,((g U t-g U (t+w))+(g L t-g L (t+w))) := sum_le_sum (fun t _=>hs t)
    _ = _+_ := sum_add_distrib
    _ ≤ (w:ℝ)+(w:ℝ) := add_le_add
      (antitone_bounded_shift_sum (g U) (hA _) (fun _=>clip_nonneg _) (fun _=>clip_le_one _) B w)
      (antitone_bounded_shift_sum (g L) (hA _) (fun _=>clip_nonneg _) (fun _=>clip_le_one _) B w)
    _ = _ := by ring

private theorem ramp_diff_upper (δ : ℝ) (hδ : 0<δ) (i t : ℕ) :
    rampDiff δ i t≤1/δ :=
  (single_le_sum (f:=fun k=>rampDiff δ k t) (fun k _=>ramp_diff_nonneg _ hδ k _)
    (mem_range.2 (Nat.lt_succ_self i))).trans (sum_ramp_diff_le (i+1) δ hδ t)

private theorem early_scaled_ramp_diff (δ : ℝ) (hδ : 0<δ) (i s : ℕ)
    (hs : (s:ℝ)+1≤δ) : δ*rampDiff δ i s = if i=0 then 1 else 0 := by
  rw [ramp_diff_as_clipped_steps δ hδ]
  by_cases hi : i=0
  · subst i
    simp only [Nat.cast_zero,zero_add,one_mul,zero_mul,zero_sub,ite_true]
    rw [clip_one _ (by linarith),clip_zero _ (by linarith [Nat.cast_nonneg (α := ℝ) s]),sub_zero]
  · have hi' : (1:ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hi
    have h₁ : 1≤((i:ℝ)+1)*δ-(s:ℝ) := by nlinarith only [hi',hδ,hs]
    have h₂ : 1≤(i:ℝ)*δ-(s:ℝ) := by nlinarith only [hi',hδ,hs]
    rw [clip_one _ h₁,clip_one _ h₂,sub_self,ite_eq_right hi]

def difference (vs : Finset ℕ) (C : ℕ→ℝ) (δ : ℝ) (i t w : ℕ) : ℝ :=
  smooth vs C (rampDiff δ) i t-smooth vs C (rampDiff δ) i (t+w)

private theorem smoothed_slope_upper (vs : Finset ℕ) (C : ℕ→ℝ) (δ : ℝ) (hδ : 0<δ)
    (hC : ∀ v∈vs,0≤C v) (i t : ℕ) : smooth vs C (rampDiff δ) i t≤(∑ v∈vs,C v)/δ := by
  unfold smooth
  rw [div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using ramp_diff_upper δ hδ i (t+v)) (hC v hv)

theorem difference_abs_point (vs : Finset ℕ) (C : ℕ→ℝ) (δ : ℝ) (hδ : 0<δ)
    (hC : ∀ v∈vs,0≤C v) (Q : ℝ) (hQ : ∑ v∈vs,C v≤Q) (i t w : ℕ) :
    |difference vs C δ i t w|≤Q/δ := by
  unfold difference
  have hleft := (smoothed_slope_upper vs C δ hδ hC i t).trans (div_le_div_of_nonneg_right hQ hδ.le)
  have hright := (smoothed_slope_upper vs C δ hδ hC i (t+w)).trans (div_le_div_of_nonneg_right hQ hδ.le)
  have hleft₀ := smooth_nonneg vs C (rampDiff δ) hC i (fun v=>ramp_diff_nonneg δ hδ i v) t
  have hright₀ := smooth_nonneg vs C (rampDiff δ) hC i (fun v=>ramp_diff_nonneg δ hδ i v) (t+w)
  exact abs_le.2 ⟨by linarith,by linarith⟩

theorem difference_abs_sum (vs : Finset ℕ) (C : ℕ→ℝ) (δ : ℝ) (hδ : 0<δ)
    (hC : ∀ v∈vs,0≤C v) (Q : ℝ) (hQ : ∑ v∈vs,C v≤Q) (B i w : ℕ) :
    ∑ t∈range B,|difference vs C δ i t w|≤2*(w:ℝ)*Q/δ := by
  have hh (t : ℕ) : |difference vs C δ i t w|≤
      ∑ v∈vs,C v*|rampDiff δ i (t+v)-rampDiff δ i (t+w+v)| := by
    unfold difference smooth
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun v hv=>?_))
    rw [← mul_sub,abs_mul,abs_of_nonneg (hC v hv)]
  calc
    _ ≤ ∑ t∈range B,∑ v∈vs,C v*|rampDiff δ i (t+v)-rampDiff δ i (t+w+v)| :=
      sum_le_sum (fun t _=>hh t)
    _ = ∑ v∈vs,C v*(∑ t∈range B,|rampDiff δ i (t+v)-rampDiff δ i (t+w+v)|) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ v∈vs,C v*(2*(w:ℝ)/δ) := sum_le_sum
      (fun v hv=>mul_le_mul_of_nonneg_left (ramp_diff_shift_lone δ hδ B i v w) (hC v hv))
    _ = (∑ v∈vs,C v)*(2*(w:ℝ)/δ) := by rw [sum_mul]
    _ ≤ Q*(2*(w:ℝ)/δ) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by ring

/-- Exact atom control. The two slopes agree on all early cumulative
coefficients, even in the first layer and at a lattice endpoint. -/
theorem difference_atom_abs (vs : Finset ℕ) (C : ℕ→ℝ) (δ : ℝ) (hδ : 0<δ)
    (hC : ∀ v∈vs,0≤C v) (i w r : ℕ) (hr : 0<r)
    (hEarly : ((r+w:ℕ):ℝ)≤δ) (y Q : ℝ) (hm : firstMoment vs C≤y*Q) :
    |difference vs C δ i 0 w|≤(y*Q/(r:ℝ))/δ := by
  have hh (v : ℕ) (hv : v∈vs) :
      |C v * (rampDiff δ i v-rampDiff δ i (w+v))| ≤ if r≤v then C v/δ else 0 := by
    by_cases hl : r≤v
    · rw [ite_eq_left hl,abs_mul,abs_of_nonneg (hC v hv),div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (hC v hv)
      have h1 := ramp_diff_upper δ hδ i v
      have h2 := ramp_diff_upper δ hδ i (w+v)
      have h1' := ramp_diff_nonneg δ hδ i v
      have h2' := ramp_diff_nonneg δ hδ i (w+v)
      rw [← one_div]
      exact abs_le.2 ⟨by linarith,by linarith⟩
    · have hvw : ((w+v:ℕ):ℝ)+1≤δ := by
        have hx : w+v+1≤r+w := by omega
        exact (by exact_mod_cast hx : ((w+v:ℕ):ℝ)+1≤((r+w:ℕ):ℝ)).trans hEarly
      have hvδ : (v:ℝ)+1≤δ := by
        push_cast at hvw
        linarith only [hvw, (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
      have he : rampDiff δ i v=rampDiff δ i (w+v) :=
        mul_left_cancel₀ hδ.ne' ((early_scaled_ramp_diff δ hδ i v hvδ).trans
          (early_scaled_ramp_diff δ hδ i (w+v) hvw).symm)
      simp [hl,he]
  unfold difference smooth
  simp only [zero_add,← sum_sub_distrib,← mul_sub]
  calc
    _ ≤ ∑ v∈vs,|C v*(rampDiff δ i v-rampDiff δ i (w+v))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v∈vs,if r≤v then C v/δ else 0 := sum_le_sum hh
    _ = tailMass vs C r/δ := by rw [← sum_filter]; simp [tailMass,late,div_eq_mul_inv,sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (tail_mass_markov vs C r hr hC y Q hm) hδ.le

/-- Actual signed ramp pivot in Abel coordinates. The same b-coefficients
and the same two translated ramps are retained. -/
theorem signed_pivot_eq_difference (b : ℕ→ℝ) (t w V i : ℕ) (δ : ℝ)
    (hEnd : ((i:ℝ)+1)*δ≤(t:ℝ)+(V:ℝ)) :
    (∑ v∈range V,b v*(ramp δ i ((t+v:ℕ):ℝ)-ramp δ i ((t+w+v:ℕ):ℝ))) =
      difference (range V) (cumulative b) δ i t w := by
  have hEnd' : ((i:ℝ)+1)*δ≤((t+w:ℕ):ℝ)+(V:ℝ) := by
    push_cast
    linarith only [hEnd, (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,signed_ramp_eq_smooth b t V i δ hEnd,
    signed_ramp_eq_smooth b (t+w) V i δ hEnd']
  rfl

set_option maxHeartbeats 700000 in
/-- The exact rough-list model pivot-norm estimate: the positive-degree
part pays just the translated width, and the degree-zero atom is
controlled separately by the first moment. -/
theorem rough_model_pivot_energy (vs : Finset ℕ) (C p : ℕ→ℝ) (δ : ℝ) (hδ : 0<δ)
    (hC : ∀ v∈vs,0≤C v) (Q : ℝ) (hQ₀ : 0≤Q) (hQ : ∑ v∈vs,C v≤Q)
    (B i w r y : ℕ) (hr : 0<r) (hEarly : ((r+w:ℕ):ℝ)≤δ)
    (hm : firstMoment vs C≤(y:ℝ)*Q) (hp : RoughModelRecurrence y p) :
    ∑ t∈range B,p t*(difference vs C δ i t w)^2 ≤
      (Q/δ)^2 * (2*(w:ℝ)/((y:ℝ)+1) + ((y:ℝ)/(r:ℝ))^2) := by
  let d (t : ℕ) := difference vs C δ i t w
  let k := 1/((y:ℝ)+1)
  let U := Q/δ
  have hU : 0≤U := by dsimp [U]; positivity
  have hk : 0≤k := by dsimp [k]; positivity
  have hpoint (t : ℕ) : |d t|≤U := difference_abs_point vs C δ hδ hC Q hQ i t w
  have hL : ∑ t∈range B,|d t|≤2*(w:ℝ)*Q/δ :=
    difference_abs_sum vs C δ hδ hC Q hQ B i w
  have hSq : ∑ t∈range B,(d t)^2≤U*(2*(w:ℝ)*Q/δ) := by
    calc
      _ ≤ ∑ t∈range B,U*|d t| := by
        apply sum_le_sum
        intro t _
        rw [← sq_abs (d t),pow_two]
        exact mul_le_mul_of_nonneg_right (hpoint t) (abs_nonneg _)
      _ = U*(∑ t∈range B,|d t|) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL hU
  have hAtom : (d 0)^2≤(((y:ℝ)*Q/(r:ℝ))/δ)^2 := by
    rw [← sq_abs (d 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (difference_atom_abs vs C δ hδ hC i w r hr hEarly _ _ hm) 2
  have hp' := rough_model_coeff_bounds y p hp
  have hper (t : ℕ) :
      p t*(d t)^2≤k*(d t)^2 + (if t=0 then (d 0)^2 else 0) := by
    by_cases ht : t=0
    · subst t
      simp only [hp.initial,one_mul,ite_true]
      exact le_add_of_nonneg_left (mul_nonneg hk (sq_nonneg _))
    · rw [ite_eq_right ht,add_zero]
      exact mul_le_mul_of_nonneg_right ((hp' t).2 ht) (sq_nonneg _)
  have hA : (∑ t∈range B, if t=0 then (d 0)^2 else 0)≤(d 0)^2 := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · exact sq_nonneg _
  change (∑ t∈range B,p t*(d t)^2)≤U^2*(2*(w:ℝ)/((y:ℝ)+1)+((y:ℝ)/(r:ℝ))^2)
  calc
    _ ≤ ∑ t∈range B,(k*(d t)^2+(if t=0 then (d 0)^2 else 0)) := sum_le_sum (fun t _=>hper t)
    _ = k*(∑ t∈range B,(d t)^2)+(∑ t∈range B,if t=0 then (d 0)^2 else 0) := by
      rw [sum_add_distrib,mul_sum]
    _ ≤ k*(U*(2*(w:ℝ)*Q/δ))+(((y:ℝ)*Q/(r:ℝ))/δ)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hSq hk) (hA.trans hAtom)
    _ = _ := by dsimp [k,U]; ring

/-- Normalized model bound at the source layer scale δ=nΔ. -/
theorem normalized_rough_model_pivot_energy (vs : Finset ℕ) (C p : ℕ→ℝ)
    (n Δ Q : ℝ) (hn : 0<n) (hΔ : 0<Δ) (hQ₀ : 0<Q)
    (hC : ∀ v∈vs,0≤C v) (hQ : ∑ v∈vs,C v≤Q)
    (B i w r y : ℕ) (hr : 0<r) (hEarly : ((r+w:ℕ):ℝ)≤n*Δ)
    (hm : firstMoment vs C≤(y:ℝ)*Q) (hp : RoughModelRecurrence y p) :
    (n/Q)*(∑ t∈range B,p t*(difference vs C (n*Δ) i t w)^2) ≤
      (Q/(n*Δ^2))*(2*(w:ℝ)/((y:ℝ)+1) + ((y:ℝ)/(r:ℝ))^2) := by
  calc
    _ ≤ (n/Q)*((Q/(n*Δ))^2*(2*(w:ℝ)/((y:ℝ)+1)+((y:ℝ)/(r:ℝ))^2)) :=
      mul_le_mul_of_nonneg_left
        (rough_model_pivot_energy vs C p (n*Δ) (mul_pos hn hΔ) hC Q hQ₀.le hQ B i w r y hr hEarly hm hp)
        (by positivity)
    _ = _ := by
      field_simp [hn.ne',hΔ.ne',hQ₀.ne']

end
end OddTwin.Certs.ModelLayers.PivotEnergy

