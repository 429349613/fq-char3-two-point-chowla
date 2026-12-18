module

public import OddTwin.Core.DoubleEmptyLinearRoughDeweight

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The checked linear-stream replacement can use one fixed rank
threshold for any prescribed precision and the literal common finer
class. This only bounds replacement for a fixed-budget source term. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyHankelSpan
open OddTwin.DoubleEmptyRefinementProject OddTwin.DoubleEmptyLiteralRoughDeweight
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.DoubleEmptySignedSelectedDeweight
open OddTwin.DoubleEmptyLinearRoughDeweight OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptyLinearRoughPrecision

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

theorem linearRankCost_nonneg (b : ℕ) : 0≤linearRankCost F b := by unfold linearRankCost; positivity

/-- The rank envelope is summable independently of the column
count of the physical chart or of the rough cutoff. -/
theorem summable_linearRankCost (hq : 3≤Fintype.card F) : Summable (linearRankCost F) := by
  let q := (Fintype.card F : ℝ)
  let v := Real.sqrt q
  let r := v⁻¹
  have hq' : 3≤(Fintype.card F : ℝ) := by exact_mod_cast hq
  change 3≤q at hq'
  have hq₀ : 0<q := by linarith
  have hv₀ : 0<v := Real.sqrt_pos.mpr hq₀
  have hv₁ : 1<v := by
    change 1<Real.sqrt q
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr₀ : 0<r := inv_pos.mpr hv₀
  have hr : ‖r‖<1 := by rw [Real.norm_eq_abs,abs_of_pos hr₀]; exact (inv_lt_one₀ hv₀).mpr hv₁
  let c := 4*Real.sqrt (6:ℝ)*2^6
  have hBase : Summable (fun (b:ℕ) => ((b+1 : ℕ) : ℝ)^7*r^(b+1)) :=
    (summable_nat_add_iff (f := fun b : ℕ => (b:ℝ)^7*r^b) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 7 hr)
  have hMaj : Summable (fun (b:ℕ) => c*((b+1 : ℕ) : ℝ)^7*r^b) := by
    apply (hBase.mul_left (c/r)).congr
    intro b
    rw [pow_succ]
    field_simp
    ring
  apply Summable.of_nonneg_of_le (fun b => linearRankCost_nonneg (F := F) b) _ hMaj
  intro b
  have hR : (r^b)^2=1/q^b := by
    rw [← pow_mul,mul_comm b 2,pow_mul]
    have hR₂ : r^2=1/q := by dsimp only [r,v]; rw [inv_pow,Real.sq_sqrt hq₀.le,one_div]
    rw [hR₂,div_pow,one_pow]
  let x := (((2*b : ℕ) : ℝ)+1)
  let z := ((b+1 : ℕ) : ℝ)
  have hx₀ : 0≤x := by dsimp only [x]; positivity
  have hz₀ : 0≤z := by dsimp only [z]; positivity
  have hx : x≤2*z := by dsimp only [x,z]; push_cast; linarith
  have hExact : linearRankCost F b=4*Real.sqrt 6*x^6*z*r^b := by
    change Real.sqrt (6*x^12*(16*z^2/q^b))=_
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    simp only [mul_pow]
    rw [hR,Real.sq_sqrt (by norm_num : 0≤(6:ℝ)),← pow_mul]
    ring
  rw [hExact]
  calc
    _ ≤ 4*Real.sqrt 6*(2*z)^6*z*r^b := by
      gcongr
    _ = _ := by unfold c z; rw [mul_pow]; ring

/-- One rank threshold works for every later column count, with
the worst remaining finite band sum below the prescribed precision. -/
theorem exists_uniform_linear_rank_tail (hq : 3≤Fintype.card F) {η : ℝ} (hη : 0<η) :
    ∃ t : ℕ, ∀ c : ℕ, 2*(∑ b ∈ Ico (t+1) (c+1), linearRankCost F b)<η := by
  obtain ⟨S,hS⟩ := (summable_iff_vanishing_norm.mp (summable_linearRankCost hq))
    (η/2) (by positivity)
  let t := S.sup id
  refine ⟨t,fun c => ?_⟩
  have hd : Disjoint (Ico (t+1) (c+1)) S := by
    apply disjoint_left.mpr
    intro b hb hS'
    have ht₁ : b≤t := le_sup (f := id) hS'
    have ht₂ := (mem_Ico.mp hb).1
    omega
  have h := hS _ hd
  rw [Real.norm_of_nonneg (sum_nonneg (fun b _ => linearRankCost_nonneg (F := F) b))] at h
  linarith

variable [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- A fixed-rank literal common refinement makes the signed
replacement as accurate as desired, for all supported linear
rough cutoffs meeting the explicit free widths. The D prime jet
budget is fixed and the residual signed correlation is untouched. -/
theorem exists_literal_refinement_linear_cutoff_error_lt (B : ℕ)
    (hq : 3≤Fintype.card F) {η : ℝ} (hη : 0<η) :
    ∃ t N : ℕ,
      ∀ (C : Chart F p) (A : CoarseD C), C.I.Monic → C.ell≤B →
      N≤C.s → B+t+1≤C.c → IsCoprime C.I C.Dₐ.1 → IsCoprime A.I A.D₀.1 →
      supportedEndpointResidues C →
      ∀ j e : ℕ, sourceShortModulus p j∣A.I → C.I.natDegree≤e*Fintype.card F^j →
      4*e≤Fintype.card F*(j+1) →
      ∀ y : ℕ, 46*y≤C.sd → y≤C.cy →
      ∀ (M₀ L d E : F[X]) (a : ℕ), M₀≠0 → L≠0 → L=d*E →
      C.I=M₀*E^p → C.h=p*d.natDegree → ∃ R : Refinement C,
        R.modulus=(M₀*L^p)^(p+1)*sourceShortModulus p (t+a) ∧
        R.top=(p+1)*(p*L.natDegree)+p*(t+a+1) ∧
        ∀ (smoothCut lo hi : ℕ) (ψ₀ : AddChar F ℂ), ψ₀≠0 →
          ∀ ε : F, ε≠0 → ∀ ξ : AddChar C.XBox ℂ,
          ‖signedRoughMean C y ξ (sourceTerm A smoothCut lo hi)-
            signedRoughMean C y ξ (projectAlong R.period (sourceTerm A smoothCut lo hi))‖<η := by
  obtain ⟨t,ht⟩ := exists_uniform_linear_rank_tail hq hη
  obtain ⟨N,hN⟩ := eventually_linear_cutoff_signed_selected_deweights (p := p) B hq
  let J := (sourceShortModulus (F := F) p t).natDegree
  refine ⟨t,max N (B+p+J),
    fun C A hI hB hs hc hDc hDa hSupp j e hj he hcut y hy hyCol M₀ L d E a
      hM₀ hL₀ hL hCI hH => ?_⟩
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp hs
  have hCols : t<C.cy := by unfold Chart.cy; omega
  have hWidth : p≤C.sd-J := by unfold Chart.sd; omega
  obtain ⟨R,hM,hTop,hDiv,hLow⟩ := exists_literal_refinement C M₀ L d E
    (j := t) (a := a) hM₀ hL₀ hL hCI hH
  exact ⟨R,hM,hTop,fun sm lo hi ψ₀ hψ₀ ε hε ξ =>
    (hN C A hI hB hN₁ hDc hDa hSupp j e hj he hcut R y t hy hyCol hWidth hCols hDiv hLow
      sm lo hi ψ₀ hψ₀ ε hε ξ).trans_lt (ht C.cy)⟩

end

end OddTwin.DoubleEmptyLinearRoughPrecision
