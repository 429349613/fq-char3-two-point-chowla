module

public import OddTwin.Core.DoubleEmptyBoundedRoughCRT

import all OddTwin.Core.DoubleEmptyUnsharedPrime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Degree costs and rough survival for the literal full-CRT test.
The positive density floor is polynomial even for a varying cutoff;
the degree cost is exponential in the cutoff. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyUnsharedPrime
open OddTwin.DoubleEmptyHankelSpan OddTwin.DoubleEmptyBoundedRoughCRT
open OddTwin.DoubleEmptyLiteralRoughDeweight OddTwin.DoubleEmptySourceSelectedTerm
open OddTwin.MinimalPrimeStrip

namespace OddTwin.DoubleEmptyRoughCutoffGrowth

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

/-- Each degree contributes at most the degree of its Frobenius polynomial. -/
theorem primeDegreeMass_le (d : ℕ) (hd : 1≤d) :
    (primesAtDegree (F := F) d).card*d≤Fintype.card F^d :=
  prime_family_card_mul_degree_le d (by omega) _ fun _π hπ =>
    let ⟨hm,he,hi⟩ := mem_primesAtDegree_iff.mp hπ
    ⟨⟨hm,he⟩,hi⟩

private theorem sum_primeBand_degreewise {R : Type*} [AddCommMonoid R] (y : ℕ) (w : ℕ → R) :
    (∑ π ∈ primeBand (F := F) 1 y, w π.natDegree) =
      ∑ d ∈ Ico 1 (y+1), (primesAtDegree (F := F) d).card • w d := by
  have hd : ((Ico 1 (y+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (primesAtDegree (F := F)) := by
    intro a _ b _ h
    exact disjoint_left.mpr (fun _ ha hb => h ((mem_primesAtDegree_iff.mp ha).2.1.symm.trans
      (mem_primesAtDegree_iff.mp hb).2.1))
  rw [primeBand,sum_biUnion hd]
  apply sum_congr rfl
  intro d _
  rw [← sum_const]
  exact sum_congr rfl (fun _ hπ => congrArg w (mem_primesAtDegree_iff.mp hπ).2.1)

theorem cutoffDegree_eq_degreeSum (y : ℕ) :
    cutoffDegree F y=∑ d ∈ Ico 1 (y+1), (primesAtDegree (F := F) d).card*d := by
  unfold cutoffDegree
  rw [natDegree_prod_of_monic _ (fun π : F[X] => π) (fun π hπ => (mem_primeBand_iff.mp hπ).1)]
  simpa only [nsmul_eq_mul,Nat.cast_id] using sum_primeBand_degreewise (F := F) y (fun d => d)

/-- At most q^(y+1) free digits are needed for all cutoff primes. -/
theorem cutoffDegree_le_pow (y : ℕ) : cutoffDegree F y≤(Fintype.card F)^(y+1) := by
  rw [cutoffDegree_eq_degreeSum]
  have hq : 2≤Fintype.card F := Fintype.one_lt_card
  calc
    _ ≤ ∑ d ∈ Ico 1 (y+1), (Fintype.card F)^d :=
      sum_le_sum (fun d hd => primeDegreeMass_le d (mem_Ico.mp hd).1)
    _ ≤ ∑ d ∈ range (y+1), (Fintype.card F)^d :=
      sum_le_sum_of_subset_of_nonneg
        (fun _ hd => mem_range.mpr (mem_Ico.mp hd).2) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := geom_sum_nat_le_pow hq _

/-- The cutoff product already needs at least q^y/2 digits in the
global chart, using only the degree-y primes. -/
theorem cutoffDegree_half_pow_le {y : ℕ} (hy : 3≤y) :
    (Fintype.card F)^y≤2*cutoffDegree F y := by
  rw [cutoffDegree_eq_degreeSum]
  have hterm := single_le_sum (f := fun d => (primesAtDegree (F := F) d).card*d)
    (fun _ _ => Nat.zero_le _) (mem_Ico.mpr (show 1≤y ∧ y<y+1 by omega))
  exact (prime_count_ge_half_power hy).trans (Nat.mul_le_mul_left _ hterm)

/-- Removing the primes of the old chart spends at most the
degree of its actual multiplier. -/
theorem cutoffDegree_le_off_add_chart (C : Chart F p) (y : ℕ) :
    cutoffDegree F y≤(∏ π ∈ offChartPrimes C y, π).natDegree+C.I.natDegree := by
  let T := primeBand (F := F) 1 y
  let S := offChartPrimes C y
  let R := T.filter (fun π => ¬IsCoprime C.I π)
  have hR (π : F[X]) (hπ : π ∈ R) :
      π.Monic ∧ Irreducible π ∧ π∣C.I := by
    obtain ⟨hT,hc⟩ := mem_filter.mp hπ
    obtain ⟨hm,hi,_,_⟩ := mem_primeBand_iff.mp hT
    exact ⟨hm,hi,hi.dvd_iff_not_isCoprime.mpr (fun h => hc h.symm)⟩
  have hP : (∏ π ∈ R, π)∣C.I := by
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hab
      exact OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
        (hR a ha).1 (hR a ha).2.1 (hR b hb).1 (hR b hb).2.1 hab
    · exact fun π hπ => (hR π hπ).2.2
  have hMn : (∏ π ∈ R, π).Monic :=
    monic_prod_of_monic R id (fun π hπ => (hR π hπ).1)
  have hMs : (∏ π ∈ S, π).Monic := monic_prod_of_monic S id (fun π hπ =>
    (mem_primeBand_iff.mp (mem_filter.mp hπ).1).1)
  have hProd : (∏ π ∈ S, π)*(∏ π ∈ R, π)=∏ π ∈ T, π :=
    prod_filter_mul_prod_filter_not T (fun π => IsCoprime C.I π) id
  change (∏ π ∈ T, π).natDegree≤_
  rw [← hProd,hMs.natDegree_mul hMn]
  exact Nat.add_le_add_left (Polynomial.natDegree_le_of_dvd hP C.hI) _

/-- A necessary degree budget for the literal off-chart full CRT.
This is a width obstruction, not a statement about other sieves. -/
theorem offChart_fullCRTFit_impossible (C : Chart F p) {y : ℕ} (hy : 3≤y)
    (hTooLarge : 2*(C.nx+C.I.natDegree)<(Fintype.card F)^y) :
    ¬(∏ π ∈ offChartPrimes C y, π).natDegree≤C.nx := by
  intro hFit
  have h := (cutoffDegree_half_pow_le (F := F) hy).trans
    (Nat.mul_le_mul_left 2 ((cutoffDegree_le_off_add_chart C y).trans
      (Nat.add_le_add_right hFit C.I.natDegree)))
  exact (not_lt_of_ge h) hTooLarge

/-- Even the actual off-chart CRT cannot fit past this logarithm
of the original P degree, regardless of the chart multiplier. -/
theorem offChart_fullCRTFit_le_natLog (C : Chart F p) {y : ℕ} (hy : 3≤y)
    (hFit : (∏ π ∈ offChartPrimes C y, π).natDegree≤C.nx) :
    y≤Nat.log (Fintype.card F) (2*C.n) := by
  have hn : C.nx+C.I.natDegree≤C.n := by
    have hc := C.balance
    have hD := C.shortD
    unfold Chart.nx Chart.ell
    omega
  have hp : (Fintype.card F)^y≤2*(C.nx+C.I.natDegree) := by
    by_contra! ht
    exact offChart_fullCRTFit_impossible C hy ht hFit
  exact Nat.le_log_of_pow_le Fintype.one_lt_card (hp.trans (Nat.mul_le_mul_left _ hn))

/-- A conservative explicit degree bound for the literal short
p-power lcm; each short monic occurs in the finite coefficient box. -/
theorem sourceShortModulus_degree_le (p t : ℕ) :
    (sourceShortModulus (F := F) p t).natDegree≤p*t*(Fintype.card F)^(t+1) := by
  let S := shortMonics (F := F) t
  let : NormalizedGCDMonoid F[X] := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have hM : (∏ π ∈ S, π).Monic :=
    monic_prod_of_monic S id (fun π hπ => (mem_shortMonics.mp hπ).1)
  have hd : (S.lcm id).natDegree≤(∏ π ∈ S, π).natDegree :=
    Polynomial.natDegree_le_of_dvd (lcm_dvd_prod S id) hM.ne_zero
  have hc : S.card≤(Fintype.card F)^(t+1) := by
    unfold S shortMonics
    apply (card_filter_le _ _).trans
    exact card_image_le.trans (by simp)
  have hsum : (∏ π ∈ S, π).natDegree≤S.card*t := by
    rw [natDegree_prod_of_monic S (fun π : F[X] => π) (fun π hπ => (mem_shortMonics.mp hπ).1)]
    calc
      _ ≤ ∑ _π ∈ S, t := sum_le_sum (fun _ hπ => (mem_shortMonics.mp hπ).2)
      _ = _ := by simp
  change ((S.lcm id)^p).natDegree≤_
  rw [natDegree_pow]
  calc
    _ ≤ p*(S.card*t) := Nat.mul_le_mul_left _ (hd.trans hsum)
    _ ≤ p*((Fintype.card F)^(t+1)*t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by ring

private theorem localSurvival_log_lower {π : F[X]} (hπ : Irreducible π)
    (hq : 3≤Fintype.card F) :
    -(6/(Fintype.card F : ℝ)^π.natDegree)≤Real.log (localSurvival π 1) := by
  let v := (Fintype.card F : ℝ)^π.natDegree
  have hq₁ : 1≤Fintype.card F := by omega
  have hnat : 3≤Fintype.card F^π.natDegree :=
    hq.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hq₁ hπ.natDegree_pos))
  have hv : 3≤v := by dsimp only [v]; exact_mod_cast hnat
  have hv₀ : 0<v := by linarith
  have hv₂ : 0<v-2 := by linarith
  have hnd : ¬π∣(1 : F[X]) := fun h => hπ.not_isUnit (isUnit_of_dvd_one h)
  have hlocal : localSurvival π 1 = (v-2)/v := by
    unfold localSurvival forbiddenCount
    rw [ite_eq_right hnd,Nat.cast_sub (show 2≤Fintype.card F^π.natDegree by omega),
      Nat.cast_pow,Nat.cast_ofNat]
  rw [hlocal]
  have hb : 2/(v-2)≤6/v := (div_le_div_iff₀ hv₂ hv₀).2 (by linarith)
  calc
    _ ≤ -(2/(v-2)) := neg_le_neg hb
    _ = 1-((v-2)/v)⁻¹ := by rw [inv_div]; field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos (div_pos hv₂ hv₀)

private theorem reciprocal_step (n : ℕ) :
    (1:ℝ)/(n+1 : ℕ)≤2*(Real.log ((n:ℝ)+2)-Real.log ((n:ℝ)+1)) := by
  let x := (n:ℝ)+1
  have hx : 1≤x := by
    dsimp only [x]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx₀ : 0<x := by linarith
  have hx₁ : 0<x+1 := by linarith
  have hb := Real.one_sub_inv_le_log_of_pos (div_pos hx₁ hx₀)
  rw [inv_div,Real.log_div hx₁.ne' hx₀.ne'] at hb
  push_cast
  change (1:ℝ)/x≤2*(Real.log ((n:ℝ)+2)-Real.log x)
  have hxEq : (n:ℝ)+2=x+1 := by dsimp only [x]; ring
  rw [hxEq]
  calc
    _ ≤ 2/(x+1) := (div_le_div_iff₀ hx₀ hx₁).2 (by linarith)
    _ = 2*(1-x/(x+1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)

private theorem harmonic_le_two_log (y : ℕ) :
    (∑ d ∈ Ico 1 (y+1), (1:ℝ)/d)≤2*Real.log ((y:ℝ)+1) := by
  induction y with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega : 1≤n+1)]
    have h := add_le_add ih (reciprocal_step n)
    push_cast at h ⊢
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    linarith only [h]

/-- Even as the cutoff grows, the exact positive rough survival
floor loses at most the displayed fixed polynomial in y. -/
theorem cutoffDensityFloor_inv_poly_le (hq : 3≤Fintype.card F) (y : ℕ) :
    (1:ℝ)/((y:ℝ)+1)^12≤cutoffDensityFloor F y := by
  let q := (Fintype.card F : ℝ)
  have hρ := cutoffDensityFloor_pos hq y
  have hy : 0<(y:ℝ)+1 := by positivity
  apply (Real.log_le_log_iff (by positivity) hρ).1
  rw [Real.log_div one_ne_zero (pow_pos hy 12).ne',Real.log_one,zero_sub,Real.log_pow]
  have hMass :
      (∑ π ∈ primeBand (F := F) 1 y, (1:ℝ)/q^π.natDegree)≤2*Real.log ((y:ℝ)+1) := by
    rw [sum_primeBand_degreewise y (fun d => (1:ℝ)/q^d)]
    refine (sum_le_sum fun d hd => ?_).trans (harmonic_le_two_log y)
    have hd₀ : 0<(d:ℝ) := by
      exact_mod_cast (show 0<d from (mem_Ico.mp hd).1)
    have hc : ((primesAtDegree (F := F) d).card : ℝ)*d≤q^d := by
      dsimp only [q]
      exact_mod_cast primeDegreeMass_le (F := F) d (mem_Ico.mp hd).1
    rw [nsmul_eq_mul,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) hd₀).2
    simpa only [one_mul] using hc
  unfold cutoffDensityFloor
  rw [Real.log_prod (fun π hπ => (localSurvival_pos hq (mem_primeBand_iff.mp hπ).2.1 1).ne')]
  have hs :
      (∑ π ∈ primeBand (F := F) 1 y, -(6/(q^π.natDegree)))≤
        ∑ π ∈ primeBand (F := F) 1 y, Real.log (localSurvival π 1) :=
    sum_le_sum fun _ hπ => localSurvival_log_lower (mem_primeBand_iff.mp hπ).2.1 hq
  have he :
      (∑ π ∈ primeBand (F := F) 1 y, -(6/(q^π.natDegree))) =
        -6*(∑ π ∈ primeBand (F := F) 1 y, (1:ℝ)/q^π.natDegree) := by
    rw [mul_sum]
    exact sum_congr rfl (fun π _ => by ring)
  rw [he] at hs
  norm_num only [Nat.cast_ofNat]
  linarith only [hs,hMass]

/-- The uniform polynomial floor for the actual rough endpoint
set in a supported chart, whenever the complete CRT fits. -/
theorem pairRoughSet_density_inv_poly_le (C : Chart F p) (y : ℕ)
    (hI : C.I.Monic) (hSupp : supportedEndpointResidues C)
    (hq : 3≤Fintype.card F) (hFit : cutoffDegree F y≤C.sd) :
    (1:ℝ)/((y:ℝ)+1)^12≤((pairRoughSet C y).dens : ℝ) :=
  (cutoffDensityFloor_inv_poly_le hq y).trans (cutoffDensityFloor_le C y hI hSupp hFit)

end

end OddTwin.DoubleEmptyRoughCutoffGrowth
