module

public import OddTwin.Core.QuadraticParallelogram
import Mathlib.Tactic

/-! A one-sided denominator conditional mean uses its actual free
coefficient coset. Its square energy is an autocorrelation average
over the true direction subgroup, not over the prescribed outer shift. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.ConditionalCoordinateEnergy

open Finset OddTwin.QuadraticParallelogram
open scoped BigOperators Classical
noncomputable section

variable {H P K : Type*} [Fintype H] [AddGroup P] [Fintype P]
  [AddGroup K] [Fintype K]

def coordinateMean (e : H×P ≃ K) (f : K→ℝ) (j : H) : ℝ :=
  (∑ p : P,f (e (j,p)))/(Fintype.card P:ℝ)

private theorem raw_coordinate_square (e : H×P ≃ K) (φ : P→+K)
    (f : K→ℝ) (hstep : ∀ j p w,e (j,p+w)=e (j,p)+φ w) :
    (∑ j : H,(∑ p : P,f (e (j,p)))^2) =
      ∑ w : P,∑ x : K,f (x+φ w)*f x := by
  have hrow (j : H) (p : P) :
      (∑ t : P,f (e (j,p))*f (e (j,t))) =
        ∑ w : P,f (e (j,p)+φ w)*f (e (j,p)) := by
    calc
      _ = ∑ w : P,f (e (j,p))*f (e (j,p+w)) :=
        (Equiv.sum_comp (Equiv.addLeft p) (fun t=>f (e (j,p))*f (e (j,t)))).symm
      _ = _ := by
        apply sum_congr rfl
        intro w _
        rw [hstep,mul_comm]
  calc
    _ = ∑ j : H,∑ p : P,∑ t : P,f (e (j,p))*f (e (j,t)) := by
      simp_rw [pow_two,sum_mul_sum]
    _ = ∑ j : H,∑ p : P,∑ w : P,f (e (j,p)+φ w)*f (e (j,p)) :=
      sum_congr rfl (fun j _=>sum_congr rfl (fun p _=>hrow j p))
    _ = ∑ j : H,∑ w : P,∑ p : P,f (e (j,p)+φ w)*f (e (j,p)) :=
      sum_congr rfl (fun j _=>sum_comm)
    _ = ∑ w : P,∑ j : H,∑ p : P,f (e (j,p)+φ w)*f (e (j,p)) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [← Fintype.sum_prod_type (fun z : H×P=>f (e z+φ w)*f (e z))]
      exact e.sum_comp (fun x=>f (x+φ w)*f x)

/-- Exact physical-coordinate autocorrelation identity, including the
two distinct denominators of the conditional norm. -/
theorem coordinate_mean_energy_exact (e : H×P ≃ K) (φ : P→+K)
    (f : K→ℝ) (hstep : ∀ j p w,e (j,p+w)=e (j,p)+φ w) :
    (∑ j : H,(coordinateMean e f j)^2)/(Fintype.card H:ℝ) =
      (∑ w : P,∑ x : K,f (x+φ w)*f x) / ((Fintype.card P:ℝ)*(Fintype.card K:ℝ)) := by
  have hcard : (Fintype.card K:ℝ)=(Fintype.card H:ℝ)*(Fintype.card P:ℝ) := by
    exact_mod_cast ((Fintype.card_congr e).symm.trans (Fintype.card_prod H P))
  simp only [coordinateMean,div_pow,← sum_div]
  rw [div_div,raw_coordinate_square e φ f hstep,hcard]
  ring_nf

section Quadratic

variable {F : Type*} [Field F] [Fintype F]

def linearQuadratic (a b x : F) : ℝ := (quadraticChar F (a*x+b):ℝ)

private theorem linear_quadratic_translate (a b x t : F) :
    linearQuadratic a b (x+t)*linearQuadratic a b x =
      (auto (a*t) (a*x+b):ℝ) := by
  unfold linearQuadratic auto
  rw [Int.cast_mul]
  congr 2
  ring

/-- Exact complete autocorrelation of the literal one-coordinate
quadratic sign, with arbitrary nonzero scale and translation. -/
theorem linear_quadratic_autocorrelation (a b t : F) (ha : a≠0) (h₂ : ringChar F≠2) :
    (∑ x : F,linearQuadratic a b (x+t)*linearQuadratic a b x) =
      if t=0 then (Fintype.card F:ℝ)-1 else -1 := by
  let e : F ≃ F := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  calc
    _ = ∑ x : F,(auto (a*t) (e x):ℝ) := sum_congr rfl (fun x _=>linear_quadratic_translate a b x t)
    _ = ∑ x : F,(auto (a*t) x:ℝ) := e.sum_comp (fun x=>(auto (a*t) x:ℝ))
    _ = _ := by
      rw [← Int.cast_sum]
      by_cases ht : t=0
      · subst t
        rw [mul_zero,sum_auto_zero,ite_eq_left rfl,Int.cast_sub,Int.cast_natCast,Int.cast_one]
      · rw [sum_auto_ne_zero h₂ (mul_ne_zero ha ht),ite_eq_right ht,Int.cast_neg,Int.cast_one]

theorem linear_quadratic_coordinate_energy (e : H×P ≃ F) (φ : P→+F)
    (hφ : Function.Injective φ) (hstep : ∀ j p w,e (j,p+w)=e (j,p)+φ w)
    (a b : F) (ha : a≠0) (h₂ : ringChar F≠2) :
    (∑ j : H,(coordinateMean e (linearQuadratic a b) j)^2)/(Fintype.card H:ℝ) =
      1/(Fintype.card P:ℝ)-1/(Fintype.card F:ℝ) := by
  have hp : (Fintype.card P:ℝ)≠0 := by positivity
  have hF : (Fintype.card F:ℝ)≠0 := by positivity
  rw [coordinate_mean_energy_exact e φ (linearQuadratic a b) hstep]
  simp_rw [linear_quadratic_autocorrelation a b _ ha h₂]
  have hzero (w : P) : φ w=0↔w=0 :=
    ⟨fun h=>hφ (h.trans (map_zero φ).symm),fun h=>h ▸ map_zero φ⟩
  simp_rw [hzero]
  have he : ∑ w : P,(if w=0 then (Fintype.card F:ℝ)-1 else -1) =
      (Fintype.card F:ℝ)-(Fintype.card P:ℝ) := by
    rw [← sum_erase_add _ _ (mem_univ (0:P)),ite_eq_left rfl]
    have hh (w : P) (hw : w∈(univ : Finset P).erase 0) :
        (if w=0 then (Fintype.card F:ℝ)-1 else -1)=-1 := ite_eq_right (mem_erase.1 hw).1
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ (0:P)),
      card_univ,Nat.cast_sub (show 1≤Fintype.card P from Fintype.card_pos),Nat.cast_one]
    ring
  rw [he]
  field_simp [hp,hF]

def pairedQuadratic (a b x : F) : ℝ := (quadraticChar F ((x-a)*(x-b)):ℝ)

def pairedAutoPolynomial (a b t x : F) : F :=
  (x-a)*(x-b)*(x+t-a)*(x+t-b)

theorem paired_quadratic_autocorrelation_integrand (a b t x : F) :
    pairedQuadratic a b (x+t)*pairedQuadratic a b x =
      (quadraticChar F (pairedAutoPolynomial a b t x):ℝ) := by
  unfold pairedQuadratic pairedAutoPolynomial
  rw [← Int.cast_mul,← map_mul]
  congr 2
  ring

/-- Exactly the potentially repeated-root shifts of the quartic form. -/
def badPairedShift (a b : F) : Finset F := {0,a-b,b-a}

omit [Fintype F] in
theorem paired_autocorrelation_distinct_roots (a b t : F) (hab : a≠b)
    (ht : t∉badPairedShift a b) :
    Function.Injective (fun i : Fin 4=> (![a,b,a-t,b-t] : Fin 4→F) i) := by
  have ht₀ : t≠0 := fun h=>ht (by simp [badPairedShift,h])
  have ht₁ : t≠a-b := fun h=>ht (by simp [badPairedShift,h])
  have ht₂ : t≠b-a := fun h=>ht (by simp [badPairedShift,h])
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first
    | exact hab hij
    | exact hab hij.symm
    | exact ht₀ (by linear_combination hij)
    | exact ht₁ (by linear_combination hij)
    | exact ht₁ (by linear_combination -hij)
    | exact ht₂ (by linear_combination hij)
    | exact ht₂ (by linear_combination -hij)

private theorem paired_quadratic_abs_le_one (a b x : F) :
    |pairedQuadratic a b x|≤1 := by
  unfold pairedQuadratic
  by_cases hx : (x-a)*(x-b)=0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with h|h <;> simp [h]

/-- The input B is just the complete four-distinct-root estimate. Every
possibly degenerate shift is charged exactly as an exceptional
coordinate, and there are at most three in the true directional image. -/
theorem paired_quadratic_coordinate_energy_upper (e : H×P ≃ F) (φ : P→+F)
    (hφ : Function.Injective φ) (hstep : ∀ j p w,e (j,p+w)=e (j,p)+φ w)
    (a b : F) (B : ℝ) (hB : 0≤B)
    (hquartic : ∀ t : F,t∉badPairedShift a b→
      (∑ x : F,(quadraticChar F (pairedAutoPolynomial a b t x):ℝ))≤B) :
    (∑ j : H,(coordinateMean e (pairedQuadratic a b) j)^2)/(Fintype.card H:ℝ) ≤
      3/(Fintype.card P:ℝ)+B/(Fintype.card F:ℝ) := by
  rw [coordinate_mean_energy_exact e φ (pairedQuadratic a b) hstep]
  let q := (Fintype.card F:ℝ)
  let N := (Fintype.card P:ℝ)
  let W := (univ : Finset P).filter fun w=>φ w∈badPairedShift a b
  have hq : 0<q := by dsimp [q]; positivity
  have hN : 0<N := by dsimp [N]; positivity
  have hcard : W.card≤3 := by
    have hM : Set.MapsTo φ (↑W : Set P) (↑(badPairedShift a b) : Set F) := by
      intro w hw
      exact (mem_filter.1 hw).2
    exact (card_le_card_of_injOn φ hM hφ.injOn).trans (show (badPairedShift a b).card≤3 from card_le_three)
  have ht (w : P) :
      (∑ x : F,pairedQuadratic a b (x+φ w)*pairedQuadratic a b x) ≤
        B + (if w∈W then q else 0) := by
    by_cases hw : φ w∈badPairedShift a b
    · have hw' : w∈W := mem_filter.2 ⟨mem_univ _,hw⟩
      have hqbound : (∑ x : F,pairedQuadratic a b (x+φ w)*pairedQuadratic a b x)≤q := by
        calc
          _ ≤ ∑ _x : F,(1:ℝ) := by
            apply sum_le_sum
            intro x _
            rw [← one_mul (1:ℝ)]
            exact (le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_mul (paired_quadratic_abs_le_one _ _ _) (paired_quadratic_abs_le_one _ _ _)
                (abs_nonneg _) zero_le_one)
          _ = _ := by simp [q,nsmul_eq_mul]
      rw [ite_eq_left hw']
      linarith only [hqbound,hB]
    · have hw' : w∉W := fun hy=>hw ((mem_filter.1 hy).2)
      rw [ite_eq_right hw',add_zero]
      simp_rw [paired_quadratic_autocorrelation_integrand]
      exact hquartic (φ w) hw
  have hh :
      ∑ w : P,∑ x : F,pairedQuadratic a b (x+φ w)*pairedQuadratic a b x ≤ N*B+3*q := by
    calc
      _ ≤ ∑ w : P,(B+(if w∈W then q else 0)) := sum_le_sum fun w _=>ht w
      _ = N*B+(W.card:ℝ)*q := by
        rw [sum_add_distrib,← sum_filter]
        simp [N,nsmul_eq_mul]
      _ ≤ _ := by
        have hh₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (W.card:ℝ)≤3) hq.le
        linarith only [hh₀]
  change (∑ w : P,∑ x : F,pairedQuadratic a b (x+φ w)*pairedQuadratic a b x)/(N*q)≤3/N+B/q
  calc
    _ ≤ (N*B+3*q)/(N*q) := div_le_div_of_nonneg_right hh (mul_nonneg hN.le hq.le)
    _ = _ := by field_simp [hN.ne',hq.ne']; ring

end Quadratic

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.ConditionalCoordinateEnergy

