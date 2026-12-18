module

public import OddTwin.Core.PrimeJetMomentBounds
public import Mathlib.Algebra.Ring.GeomSum

import Mathlib.Tactic

/-! Strict boundary exclusion away from the real order-two twist.
Finite geometric sums suffice: compare the coefficient of the
unbounded linear term in the rotated partial sums. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetInverseRoots
open OddTwin.PrimeJetMomentBounds

namespace OddTwin.PrimeJetBoundary

noncomputable section

/-- A complex sequence whose positive-degree partial sums have a
specified linear main term and a uniformly bounded error. -/
def LinearPartial (f : ℕ → ℂ) (m : ℂ) : Prop :=
  ∃ B : ℝ, ∀ N : ℕ, ‖(∑ k ∈ range N, f (k+1)) - (N : ℂ)*m‖ ≤ B

namespace LinearPartial

theorem congr_pos {f g : ℕ → ℂ} {m : ℂ} (h : LinearPartial f m) (he : ∀ n, 0<n → f n=g n) :
    LinearPartial g m := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun N => ?_⟩
  exact (by simp only [← he _ (Nat.succ_pos _)]; exact hB N)

theorem add {f g : ℕ → ℂ} {m u : ℂ} (hf : LinearPartial f m) (hg : LinearPartial g u) :
    LinearPartial (fun n => f n+g n) (m+u) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  refine ⟨B+C,fun N => ?_⟩
  rw [sum_add_distrib,mul_add,show
    (∑ k ∈ range N, f (k+1)) + (∑ k ∈ range N, g (k+1)) - ((N : ℂ)*m+(N : ℂ)*u) =
    ((∑ k ∈ range N, f (k+1))-(N : ℂ)*m)+((∑ k ∈ range N, g (k+1))-(N : ℂ)*u) by ring]
  exact (norm_add_le _ _).trans (add_le_add (hB N) (hC N))

theorem scale {f : ℕ → ℂ} {m : ℂ} (hf : LinearPartial f m) (a : ℂ) :
    LinearPartial (fun n => a*f n) (a*m) := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨‖a‖*B,fun N => ?_⟩
  rw [← mul_sum,show (N : ℂ)*(a*m)=a*((N : ℂ)*m) by ring,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (hB N) (norm_nonneg _)

theorem neg {f : ℕ → ℂ} {m : ℂ} (hf : LinearPartial f m) :
    LinearPartial (fun n => -f n) (-m) := by simpa only [neg_one_mul] using hf.scale (-1)

theorem multiset_sum {ι : Type*} (S : Multiset ι) (f : ι → ℕ → ℂ) (m : ι → ℂ)
    (h : ∀ a ∈ S, LinearPartial (f a) (m a)) :
    LinearPartial (fun n => (S.map fun a => f a n).sum) (S.map m).sum := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | cons a S ih =>
    simpa only [Multiset.map_cons,Multiset.sum_cons] using
      (h a (Multiset.mem_cons_self _ _)).add (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

/-- A bounded geometric progression contributes linear main only at
the resonant phase 1; every other partial sum is bounded. -/
theorem geometric (a : ℂ) (ha : ‖a‖≤1) :
    LinearPartial (fun n => a^n) (if a=1 then 1 else 0) := by
  by_cases he : a=1
  · subst a
    exact ⟨0,by simp [nsmul_eq_mul]⟩
  · rw [ite_eq_right he]
    have hne : 0<‖a-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    refine ⟨2/‖a-1‖,fun N => ?_⟩
    rw [mul_zero,sub_zero]
    apply (le_div_iff₀ hne).mpr
    rw [← norm_mul]
    have hs : (∑ k ∈ range N, a^(k+1))*(a-1)=a*(a^N-1) := by
      simp only [pow_succ',← mul_sum,mul_assoc,geom_sum_mul]
    rw [hs,norm_mul]
    calc
      _ ≤ ‖a‖*(‖a^N‖+‖(1 : ℂ)‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ 1*(1+(1:ℝ)) := mul_le_mul ha (by
        rw [norm_pow,norm_one]
        exact add_le_add (pow_le_one₀ (norm_nonneg _) ha) le_rfl) (by positivity) zero_le_one
      _ = 2 := by norm_num

/-- A geometrically bounded error contributes no linear main term. -/
theorem of_geometric_error {f : ℕ → ℂ} {r K : ℝ} (hr0 : 0≤r) (hr : r<1) (hK : 0≤K)
    (hf : ∀ n, 0<n → ‖f n‖≤K*r^n) : LinearPartial f 0 := by
  refine ⟨K/(1-r),fun N => ?_⟩
  rw [mul_zero,sub_zero]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range N, K*r^k := by
      apply sum_le_sum
      intro k _
      refine (hf (k+1) (Nat.succ_pos _)).trans ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (pow_nonneg hr0 _) hr.le) hK
    _ = K*(∑ k ∈ range N, r^k) := (mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [div_eq_mul_inv,← one_div]
      apply mul_le_mul_of_nonneg_left _ hK
      apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hr0 _)

/-- A pointwise nonnegative real part cannot have a partial sum
with a strictly negative linear main term. -/
theorem re_main_nonneg {f : ℕ → ℂ} {m : ℂ} (hf : LinearPartial f m)
    (hpos : ∀ n, 0<n → 0≤(f n).re) : 0≤m.re := by
  obtain ⟨B,hB⟩ := hf
  by_contra! hm
  obtain ⟨N,hN⟩ := exists_nat_gt (B/(-m.re))
  have hN' := (div_lt_iff₀ (neg_pos.mpr hm)).mp hN
  have h0 : 0≤(∑ k ∈ range N, f (k+1)).re := by
    rw [Complex.re_sum]
    exact sum_nonneg fun k _ => hpos _ (Nat.succ_pos _)
  have he := (Complex.re_le_norm ((∑ k ∈ range N, f (k+1))-(N : ℂ)*m)).trans (hB N)
  rw [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at he
  nlinarith

end LinearPartial

section Arithmetic

variable {F : Type*} [Field F] [Fintype F]

/-- Normalize a moment by q^n and rotate by z^n. -/
def rotatedRayMoment (I : F[X]) {h : ℕ} (χ : RayGroup I h →* ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  (z/(Fintype.card F : ℂ))^n*rayPrimeMoment I χ n

/-- The number of inverse roots at the indicated resonant phase,
including multiplicity. -/
def resonanceCount {I : F[X]} {h : ℕ} (χ : RayGroup I h →* ℂ) (z : ℂ) : ℕ :=
  ((rayLPolynomial χ).reverse.roots.filter
    (fun a => (z/(Fintype.card F : ℂ))*a=1)).card

private theorem multiset_sum_indicators {ι : Type*} (S : Multiset ι) (P : ι → Prop) :
    (S.map fun a => if P a then (1 : ℂ) else 0).sum = ((S.filter P).card : ℂ) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih]
      by_cases ha : P a
      · simp [ha,add_comm]
      · simp [ha]

/-- With χ nonprincipal, the only linear terms of a normalized
partial sum are minus its resonant inverse roots. -/
theorem nonprincipal_linearPartial {I : F[X]} (hI : I.Monic)
    {h : ℕ} {χ : RayGroup I h →* ℂ} (hχ : χ≠1) {z : ℂ} (hz : ‖z‖≤1) :
    LinearPartial (rotatedRayMoment I χ z) (-(resonanceCount χ z : ℂ)) := by
  let q := (Fintype.card F : ℂ)
  let S := (rayLPolynomial χ).reverse.roots
  let g (a : ℂ) (n : ℕ) := ((z/q)*a)^n
  have hq : 0<(Fintype.card F : ℝ) := by positivity
  have hg (a : ℂ) (ha : a ∈ S) :
      LinearPartial (g a) (if (z/q)*a=1 then 1 else 0) := by
    apply LinearPartial.geometric
    rw [norm_mul,norm_div,show ‖q‖=(Fintype.card F : ℝ) from Complex.norm_natCast _]
    have hqA := norm_rayInverseRoot_le hI hχ ha
    apply (show ‖z‖/(Fintype.card F : ℝ)*‖a‖≤1 from ?_)
    rw [div_mul_eq_mul_div]
    exact (div_le_one hq).mpr (mul_le_of_le_one_left (norm_nonneg _) hz |>.trans hqA)
  have hp := (LinearPartial.multiset_sum S g (fun a => if (z/q)*a=1 then 1 else 0) hg).neg
  rw [multiset_sum_indicators] at hp
  apply hp.congr_pos
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [rotatedRayMoment,rayPrimeMoment_eq_inverseRoot_power_sum hI hχ,mul_neg]
  congr 1
  change (S.map fun a => ((z/q)*a)^(k+1)).sum = (z/q)^(k+1)*(S.map fun a => a^(k+1)).sum
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,mul_add,ih,mul_pow]

/-- The fixed bad-prime defect does not affect the linear main term
of a rotated principal moment sum. -/
theorem principal_linearPartial {I : F[X]} (hI : I.Monic)
    {h : ℕ} {z : ℂ} (hz : ‖z‖=1) :
    LinearPartial (rotatedRayMoment I (1 : RayGroup I h →* ℂ) z) (if z=1 then 1 else 0) := by
  let q := (Fintype.card F : ℂ)
  let e (n : ℕ) := -(z/q)^n*(omittedFrobeniusDegrees I n : ℂ)
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : q≠0 := by dsimp only [q]; exact_mod_cast Fintype.card_ne_zero
  have hqr : 0<(Fintype.card F : ℝ) := zero_lt_one.trans hq
  have hE : LinearPartial e 0 := by
    apply LinearPartial.of_geometric_error (r := 1/(Fintype.card F : ℝ)) (K := I.natDegree)
    · positivity
    · exact (div_lt_one hqr).mpr hq
    · positivity
    · intro n hn
      rw [show e n=-(z/q)^n*(omittedFrobeniusDegrees I n : ℂ) from rfl,norm_mul,norm_neg,norm_pow,norm_div,
        hz,show ‖q‖=(Fintype.card F : ℝ) from Complex.norm_natCast _,Complex.norm_natCast,mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast omittedFrobeniusDegrees_le hI.ne_zero hn) (by positivity)
  have he := (LinearPartial.geometric z hz.le).add hE
  rw [add_zero] at he
  apply he.congr_pos
  intro n hn
  rw [rotatedRayMoment,rayPrimeMoment_principal hn,mul_sub]
  change z^n + (-(z/q)^n*(omittedFrobeniusDegrees I n : ℂ)) =
    (z/q)^n*q^n-(z/q)^n*(omittedFrobeniusDegrees I n : ℂ)
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hq0)]
  ring

/-- The three-character prime inequality, normalized and rotated
in the exact form used in the partial-sum argument. -/
theorem rotated_trig_nonneg {I : F[X]} (hI : I.Monic)
    {h n : ℕ} (χ : RayGroup I h →* ℂ) {z : ℂ} (hz : ‖z‖=1) (hn : 0<n) :
    0≤(3*rotatedRayMoment I (1 : RayGroup I h →* ℂ) 1 n +
      4*rotatedRayMoment I χ z n + rotatedRayMoment I (χ^2) (z^2) n).re := by
  have he : 3*rotatedRayMoment I (1 : RayGroup I h →* ℂ) 1 n +
      4*rotatedRayMoment I χ z n + rotatedRayMoment I (χ^2) (z^2) n =
      (3*rayPrimeMoment I (1 : RayGroup I h →* ℂ) n+4*z^n*rayPrimeMoment I χ n+
        (z^2)^n*rayPrimeMoment I (χ^2) n)/((Fintype.card F)^n : ℕ) := by
    simp only [rotatedRayMoment,Nat.cast_pow,div_eq_mul_inv]
    ring
  rw [he,Complex.div_natCast_re]
  exact div_nonneg (rayPrimeMoment_trig_nonneg hI χ hz hn) (by positivity)

/-- The full boundary exclusion except the unavoidable real order-two
case. A boundary inverse root forces χ²=1 and phase ±1; no statement
about that case is hidden in the finite positivity argument. -/
theorem boundary_inverseRoot_forces_real_twist {I : F[X]} (hI : I.Monic)
    {h : ℕ} {χ : RayGroup I h →* ℂ} (hχ : χ≠1)
    {a : ℂ} (ha : a ∈ (rayLPolynomial χ).reverse.roots)
    (haq : ‖a‖=(Fintype.card F : ℝ)) :
    χ^2=1 ∧ (((Fintype.card F : ℂ)/a)^2=1) := by
  let q := (Fintype.card F : ℂ)
  let z := q/a
  have hq : 0<(Fintype.card F : ℝ) := by positivity
  have ha0 : a≠0 := norm_pos_iff.mp (haq ▸ hq)
  have hq0 : q≠0 := by dsimp only [q]; exact_mod_cast Fintype.card_ne_zero
  have hz : ‖z‖=1 := by
    rw [show z=q/a from rfl,norm_div,haq,show ‖q‖=(Fintype.card F : ℝ) from Complex.norm_natCast _,
      div_self hq.ne']
  have hz2 : ‖z^2‖=1 := by rw [norm_pow,hz,one_pow]
  have hza : (z/q)*a=1 := by
    dsimp only [z]
    field_simp
  have hR : 1≤resonanceCount χ z := by
    have hmem : a ∈ ((rayLPolynomial χ).reverse.roots.filter (fun b => (z/q)*b=1)) :=
      Multiset.mem_filter.mpr ⟨ha,hza⟩
    apply Multiset.card_pos.mpr
    intro hzero
    rw [hzero] at hmem
    exact Multiset.notMem_zero _ hmem
  have hR' : 1 ≤ (resonanceCount χ z : ℝ) := by exact_mod_cast hR
  have h₀ := (principal_linearPartial (h := h) hI (z := 1) norm_one).scale (3 : ℂ)
  have h₁ := (nonprincipal_linearPartial hI hχ hz.le).scale (4 : ℂ)
  simp only [ite_true,mul_one] at h₀
  have hbase := h₀.add h₁
  have hp (n : ℕ) (hn : 0<n) := rotated_trig_nonneg hI χ hz hn
  by_cases hsq : χ^2=1
  · refine ⟨hsq,?_⟩
    by_contra hphase
    have h₂ := principal_linearPartial (h := h) hI hz2
    rw [ite_eq_right hphase,← hsq] at h₂
    have hh := (hbase.add h₂).re_main_nonneg (fun n hn => hp n hn)
    simp only [add_zero,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,
      Complex.neg_re,Complex.natCast_re] at hh
    linarith
  · have h₂ := nonprincipal_linearPartial hI hsq hz2.le
    have hh := (hbase.add h₂).re_main_nonneg (fun n hn => hp n hn)
    simp only [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,
      Complex.neg_re,Complex.natCast_re] at hh
    linarith [show (0 : ℝ)≤(resonanceCount (χ^2) (z^2) : ℝ) from by positivity]

end Arithmetic

end

end OddTwin.PrimeJetBoundary
