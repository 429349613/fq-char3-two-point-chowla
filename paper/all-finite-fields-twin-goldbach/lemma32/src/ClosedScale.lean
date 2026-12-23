import ClosedWindow

/- Fixed constants and explicit real schedules for the cubic windows. -/
open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows Polynomial Finset
open OddTwin.Char3SingleRowEngine OddTwin.Char3SingleRowAndReflection
open PaperThree.Syzygy (events Event)
open Filter
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v : Poly} {U V : Fin 𝓹 → Poly} {w z d j e h m t a : ℕ}

theorem normalize_slots (hh : Fit m t h) :
    (∑ Y ∈ monics h, rightWeight m t h Y) = (𝓺:ℝ)^h := by
  unfold rightWeight
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sample_sub hh residual_monics),
    sum_const,nsmul_eq_mul,rightScale]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (right_pos hh).ne')

lemma eventually_linear (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, x ≤ r*n := by
  filter_upwards [eventually_ge_atTop ⌈x/r⌉₊] with n hn
  rw [mul_comm,←div_le_iff₀ hr]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hn)

variable {c C α θ ξ : ℝ}

theorem schedule (hC : 0 < C) (hθ : 0 < θ) (hα : 0 < α)
    (hξ : ξ < α) (hc : 60*α ≤ c) (h : ℕ) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ b d j e : ℕ, c*n ≤ d → ((b+d:ℕ):ℝ) ≤ C*n →
      α*n ≤ j → (j:ℝ) ≤ 2*α*n → (e:ℝ) ≤ ξ*n →
      let z := d/3+j
      let t := (b+z)/blockSize m
      0 < j ∧ 30*j ≤ d ∧ d ≤ j^2 ∧ e+h ≤ j ∧ price m*m ≤ j ∧
      Fit m t (b+z) ∧ (cap m t:ℝ) ≤ θ*n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C/θ)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hmp : 2*C < (m:ℝ)*θ := (div_lt_iff₀ hθ).mp hm
  refine ⟨m,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_linear C (show 0 < α^2 by positivity),
    eventually_linear h (sub_pos.mpr hξ),eventually_linear ((price m * m:ℕ):ℝ) hα,
    eventually_linear ((blockSize m ^ 2:ℕ):ℝ) hα]
    with n hn hd0 he0 hp0 hb0 b d j e hd hd' hj hj' he z t
  have hn' : 0 < (n:ℝ) := by positivity
  have hj0 : 0 < j := by exact_mod_cast (mul_pos hα hn').trans_le hj
  have hj1 : 30*j ≤ d := by
    have h : 30*(j:ℝ) ≤ d := by linarith [mul_le_mul_of_nonneg_right hc hn'.le]
    exact_mod_cast h
  have hj2 : d ≤ j^2 := by
    have h : (d:ℝ) ≤ (j:ℝ)^2 := by
      have ha := pow_le_pow_left₀ (mul_pos hα hn').le hj 2
      rw [mul_pow] at ha
      push_cast at hd'
      linarith [mul_le_mul_of_nonneg_right hd0 hn'.le,Nat.cast_nonneg (α:=ℝ) b]
    exact_mod_cast h
  have he' : e+h ≤ j := by
    have h1 : (e:ℝ)+h ≤ j := by linarith
    exact_mod_cast h1
  have hb : blockSize m ^ 2 ≤ j := by exact_mod_cast hb0.trans hj
  have ht : Fit m t (b+z) := fit _ _ (by unfold z;omega)
  refine ⟨hj0,hj1,hj2,he',by exact_mod_cast hp0.trans hj,ht,?_⟩
  have hcap : (m:ℝ)*cap m t ≤ 2*((b+d:ℕ):ℝ) := by
    exact_mod_cast (Cost.cap_mul m t).trans (Nat.mul_le_mul_left 2
      (ht.floor.trans (show b+z ≤ b+d by unfold z;omega)))
  apply le_of_mul_le_mul_left _ hm'
  linarith only [hcap,hd',mul_le_mul_of_nonneg_right hmp.le hn'.le]

#print axioms normalize_slots
#print axioms eventually_linear
#print axioms schedule
end PaperThree.Lattice
end
