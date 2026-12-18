module

public import OddTwin.Core.DoubleEmptyShortBlockProfile
public import OddTwin.Core.DoubleEmptyRoughCutoffGrowth

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A quantitative dyadic block sieve for the free actual two-endpoint
chart at a linear cutoff. It uses CRT only on selected short products. -/

@[expose] public section

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset Function
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyUnsharedPrime
open OddTwin.DoubleEmptyBoundedRoughCRT OddTwin.DoubleEmptyRoughCutoffGrowth
open OddTwin.DoubleEmptyShortProductSieve OddTwin.DoubleEmptyShortBlockProfile
open OddTwin.DoubleEmptyLiteralRoughDeweight OddTwin.DoubleEmptySourceSelectedTerm
open OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptyDyadicRoughSieve

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

theorem hitWeight_nonneg (π G : F[X]) : 0≤hitWeight π G :=
  sub_nonneg.mpr (localSurvival_le_one π G)

theorem hitWeight_le_two_div {π : F[X]} (hπ : Irreducible π) (G : F[X])
    (hq : 3≤Fintype.card F) : hitWeight π G≤2/(Fintype.card F : ℝ)^π.natDegree := by
  have hq₁ : 1≤Fintype.card F := by omega
  have hP : 3≤Fintype.card F^π.natDegree :=
    hq.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hq₁ hπ.natDegree_pos))
  have hN : forbiddenCount π G≤2 := by unfold forbiddenCount; split <;> omega
  have hcast : (forbiddenCount π G : ℝ)≤2 := by exact_mod_cast hN
  have hv : (Fintype.card F : ℝ)^π.natDegree≠0 := by positivity
  unfold hitWeight localSurvival
  rw [Nat.cast_sub (hN.trans (by omega)),Nat.cast_pow]
  have he : 1-(((Fintype.card F : ℝ)^π.natDegree-(forbiddenCount π G : ℝ))/
      (Fintype.card F : ℝ)^π.natDegree) =
      (forbiddenCount π G : ℝ)/(Fintype.card F : ℝ)^π.natDegree := by field_simp; ring
  rw [he]
  exact div_le_div_of_nonneg_right hcast (by positivity)

theorem hitWeight_le_two_thirds {π : F[X]} (hπ : Irreducible π) (G : F[X])
    (hq : 3≤Fintype.card F) : hitWeight π G≤(2/3:ℝ) := by
  have hq₁ : 1≤Fintype.card F := by omega
  have hn : 3≤Fintype.card F^π.natDegree :=
    hq.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hq₁ hπ.natDegree_pos))
  exact (hitWeight_le_two_div hπ G hq).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn))

private theorem log_one_sub_ge_neg_three {u : ℝ} (hu : 0≤u) (hU : u≤2/3) :
    -3*u≤Real.log (1-u) := by
  have hp : 0<1-u := by linarith
  have hq : u/(1-u)≤3*u := (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg hu (show 0≤2-3*u by linarith)])
  calc
    _ ≤ -(u/(1-u)) := by linarith
    _ = 1-(1-u)⁻¹ := by field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos hp

/-- A block with total hit mass at most two has a uniform local
survival constant. This comparison does not require any CRT fit. -/
theorem modelAvoid_ge_exp_neg_six (G : F[X]) (B : Finset F[X])
    (hB : ∀ π ∈ B, Irreducible π) (hq : 3≤Fintype.card F)
    (hMass : (∑ π ∈ B, hitWeight π G)≤2) : Real.exp (-6)≤modelAvoid G B := by
  have hv : 0<modelAvoid G B := prod_pos (fun π hπ => localSurvival_pos hq (hB π hπ) G)
  apply (Real.log_le_log_iff (Real.exp_pos _) hv).mp
  rw [Real.log_exp,modelAvoid,Real.log_prod (fun π hπ => (localSurvival_pos hq (hB π hπ) G).ne')]
  have hS : (∑ π ∈ B, -3*hitWeight π G)≤∑ π ∈ B, Real.log (localSurvival π G) := by
    apply sum_le_sum
    intro π hπ
    have hh := log_one_sub_ge_neg_three (hitWeight_nonneg π G) (hitWeight_le_two_thirds (hB π hπ) G hq)
    have he : 1-hitWeight π G=localSurvival π G := by unfold hitWeight; ring
    rwa [he] at hh
  rw [← mul_sum] at hS
  linarith only [hS,hMass]

/-- A nonnegative generating product bounds the distinguished
odd tail coefficient, with no factorial estimate required. -/
theorem modelTail_le_exp_four (G : F[X]) (B : Finset F[X]) (k : ℕ)
    (hMass : (∑ π ∈ B, hitWeight π G)≤2) :
    modelTail G B k≤Real.exp 4/(2:ℝ)^(2*k+1) := by
  let r := 2*k+1
  let u (π : F[X]) := hitWeight π G
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^r)).2
  calc
    _ = ∑ L ∈ B.powersetCard r, ∏ π ∈ L, (2*u π) := by
      unfold modelTail
      rw [mul_comm,mul_sum]
      apply sum_congr rfl
      intro L hL
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hL).2]
    _ ≤ ∑ L ∈ B.powerset, ∏ π ∈ L, (2*u π) :=
      sum_le_sum_of_subset_of_nonneg
        (fun L hL => mem_powerset.mpr (mem_powersetCard.mp hL).1)
        (fun L _ _ => prod_nonneg fun π _ => mul_nonneg (by norm_num) (hitWeight_nonneg π G))
    _ = ∏ π ∈ B, (2*u π+1) := by
      rw [prod_add]
      simp only [prod_const_one,mul_one]
    _ ≤ ∏ π ∈ B, Real.exp (2*u π) :=
      prod_le_prod₀ (fun π _ => by dsimp only [u]; linarith [hitWeight_nonneg π G])
        (fun π _ => Real.add_one_le_exp _)
    _ = Real.exp (2*∑ π ∈ B, u π) := by rw [mul_sum,Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hMass])

def localRelativeTail (k : ℕ) : ℝ := (3:ℝ)^10/(2:ℝ)^(2*k+1)

theorem modelTail_le_relative (G : F[X]) (B : Finset F[X]) (k : ℕ)
    (hB : ∀ π ∈ B, Irreducible π) (hq : 3≤Fintype.card F)
    (hMass : (∑ π ∈ B, hitWeight π G)≤2) :
    modelTail G B k≤localRelativeTail k*modelAvoid G B := by
  have h10 : Real.exp 10≤(3:ℝ)^10 := by
    rw [show (10:ℝ)=((10:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    _ ≤ Real.exp 4/(2:ℝ)^(2*k+1) := modelTail_le_exp_four G B k hMass
    _ = (Real.exp 10/(2:ℝ)^(2*k+1))*Real.exp (-6) := by
      rw [div_mul_eq_mul_div,← Real.exp_add]
      norm_num
    _ ≤ localRelativeTail k*Real.exp (-6) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h10 (by positivity)) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (modelAvoid_ge_exp_neg_six G B hB hq hMass)
        (by unfold localRelativeTail; positivity)

def dyadicCap (y i : ℕ) : ℕ := y/2^i

theorem dyadicCap_succ (y i : ℕ) : dyadicCap y (i+1)=dyadicCap y i/2 := by
  unfold dyadicCap
  rw [pow_succ,Nat.div_div_eq_div_mul]

theorem dyadicCap_antitone (y : ℕ) : Antitone (dyadicCap y) := by
  intro a b hab
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0<2) hab) (by positivity)

def dyadicBlock {α : Type*} (T : Finset α) (deg : α → ℕ) (y i : ℕ) : Finset α :=
  T.filter (fun π => dyadicCap y (i+1)<deg π ∧ deg π≤dyadicCap y i)

theorem dyadicBlock_disjoint {α : Type*} (T : Finset α) (deg : α → ℕ) (y : ℕ) :
    Pairwise (Disjoint on dyadicBlock T deg y) := by
  intro i j hin
  apply Finset.disjoint_left.mpr
  intro π hi hj
  obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hin with h | h
  · exact (not_lt_of_ge (hj₂.trans (dyadicCap_antitone y (by omega)))) hi₁
  · exact (not_lt_of_ge (hi₂.trans (dyadicCap_antitone y (by omega)))) hj₁

private theorem dyadicBlock_prefix {α : Type*} [DecidableEq α] (T : Finset α) (deg : α → ℕ) (y m : ℕ) :
    (range m).biUnion (dyadicBlock T deg y) =
      T.filter (fun π => dyadicCap y m<deg π ∧ deg π≤y) := by
  induction m with
  | zero =>
    rw [range_zero,biUnion_empty,eq_comm]
    apply filter_eq_empty_iff.mpr
    intro π _ hh
    have h := hh.1
    have h' := hh.2
    simp only [dyadicCap,pow_zero,Nat.div_one] at h
    omega
  | succ m ih =>
    rw [range_add_one,biUnion_insert,ih]
    have hDown : dyadicCap y (m+1)≤dyadicCap y m := dyadicCap_antitone y (by omega)
    have hUp : dyadicCap y m≤y := Nat.div_le_self _ _
    ext π
    simp only [dyadicBlock,mem_union,mem_filter]
    constructor
    · rintro (⟨hπ,hlo,hhi⟩ | ⟨hπ,hlo,hhi⟩)
      · exact ⟨hπ,hlo,hhi.trans hUp⟩
      · exact ⟨hπ,hDown.trans_lt hlo,hhi⟩
    · rintro ⟨hπ,hlo,hhi⟩
      by_cases h : deg π≤dyadicCap y m
      · exact Or.inl ⟨hπ,hlo,h⟩
      · exact Or.inr ⟨hπ,by omega,hhi⟩

theorem dyadicBlock_cover {α : Type*} [DecidableEq α] (T : Finset α) (deg : α → ℕ) (y : ℕ)
    (hT : ∀ π ∈ T, 0<deg π ∧ deg π≤y) :
    (range (y+1)).biUnion (dyadicBlock T deg y)=T := by
  have hc : dyadicCap y (y+1)=0 := by
    apply Nat.div_eq_of_lt
    exact (Nat.lt_pow_self (n := y) (a := 2) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [dyadicBlock_prefix,hc]
  exact filter_true_of_mem hT

theorem dyadic_degree_cost (y k m : ℕ) :
    (∑ i ∈ range m, (2*(k+i)+1)*dyadicCap y i)≤(4*k+6)*y := by
  have hCap (i : ℕ) : (dyadicCap y i : ℝ)≤(y:ℝ)*(1/2:ℝ)^i := by
    have h := (le_div_iff₀ (show 0<(2:ℝ)^i by positivity)).2
      (show (dyadicCap y i : ℝ)*(2:ℝ)^i≤(y:ℝ) by exact_mod_cast Nat.div_mul_le_self y (2^i))
    rwa [one_div,inv_pow,← div_eq_mul_inv]
  have h := OddTwin.Bonferroni.dyadic_degree_allowance (2*(k:ℝ)) (y:ℝ)
    (by positivity) (by positivity) m (fun i => (dyadicCap y i : ℝ)) (fun i _ => hCap i)
  have h' : (↑(∑ i ∈ range m, (2*(k+i)+1)*dyadicCap y i) : ℝ)≤↑((4*k+6)*y) := by
    push_cast
    convert h using 1
    · apply sum_congr rfl
      intro i _
      ring
    · ring
  exact_mod_cast h'

private theorem sum_primeBand_weight (a b : ℕ) (w : ℕ → ℝ) :
    (∑ π ∈ primeBand (F := F) a b, w π.natDegree) =
      ∑ d ∈ Ico a (b+1), ((primesAtDegree (F := F) d).card : ℝ)*w d := by
  have hd : ((Ico a (b+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (primesAtDegree (F := F)) := by
    intro d _ e _ h
    exact disjoint_left.mpr (fun _ hd he => h ((mem_primesAtDegree_iff.mp hd).2.1.symm.trans
      (mem_primesAtDegree_iff.mp he).2.1))
  rw [primeBand,sum_biUnion hd]
  apply sum_congr rfl
  intro d _
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun _ hπ => congrArg w (mem_primesAtDegree_iff.mp hπ).2.1)

/-- The total hit mass per dyadic degree interval is at most two
by the checked degreewise Frobenius count. -/
theorem dyadicBlock_hitMass_le (G : F[X]) (T : Finset F[X]) (y i : ℕ)
    (hT : ∀ π ∈ T, π.Monic ∧ Irreducible π) (hq : 3≤Fintype.card F) :
    (∑ π ∈ dyadicBlock T natDegree y i, hitWeight π G)≤2 := by
  let q := (Fintype.card F : ℝ)
  let b := dyadicCap y i
  let a := b/2+1
  let S := dyadicBlock T natDegree y i
  have hS : S⊆primeBand (F := F) a b := by
    intro π hπ
    obtain ⟨hπT,hlo,hhi⟩ := mem_filter.mp hπ
    rw [dyadicCap_succ] at hlo
    exact mem_primeBand_iff.mpr ⟨(hT π hπT).1,(hT π hπT).2,by change b/2+1≤_; omega,hhi⟩
  have ha : 0<(a:ℝ) := by dsimp only [a]; positivity
  have hCard : (Ico a (b+1)).card≤a := by
    rw [Nat.card_Ico]
    dsimp only [a]
    omega
  calc
    _ ≤ ∑ π ∈ S, (2:ℝ)/q^π.natDegree :=
      sum_le_sum (fun π hπ => hitWeight_le_two_div (hT π (mem_filter.mp hπ).1).2 G hq)
    _ ≤ ∑ π ∈ primeBand (F := F) a b, (2:ℝ)/q^π.natDegree :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ = ∑ d ∈ Ico a (b+1), ((primesAtDegree (F := F) d).card : ℝ)*(2/q^d) :=
      sum_primeBand_weight (F := F) a b (fun d => (2:ℝ)/q^d)
    _ ≤ ∑ d ∈ Ico a (b+1), (2:ℝ)/a := by
      refine sum_le_sum fun d hd => ?_
      have haD : a≤d := (mem_Ico.mp hd).1
      have hD : 0<(d:ℝ) := ha.trans_le (by exact_mod_cast haD)
      have hN : ((primesAtDegree (F := F) d).card : ℝ)*d≤q^d := by
        dsimp only [q]
        exact_mod_cast primeDegreeMass_le (F := F) d (by dsimp only [a] at haD; omega)
      calc
        _ ≤ (2:ℝ)/d := by
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ (by positivity) hD).2
          nlinarith only [hN]
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ha (by exact_mod_cast haD)
    _ = (((Ico a (b+1)).card : ℕ) : ℝ)*(2/a) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ ha).2 (by nlinarith only [(show ((Ico a (b+1)).card : ℝ)≤a by exact_mod_cast hCard)])

private theorem modelUpper_le_exp (G : F[X]) (B : Finset F[X]) (k : ℕ)
    (hB : ∀ π ∈ B, π.Monic ∧ Irreducible π) (hq : 3≤Fintype.card F)
    (hMass : (∑ π ∈ B, hitWeight π G)≤2) :
    modelUpper G B k≤modelAvoid G B*Real.exp (localRelativeTail k) := by
  have hv : 0≤modelAvoid G B := prod_nonneg (fun π _ => localSurvival_nonneg π G)
  have hE := modelTail_le_relative G B k (fun π hπ => (hB π hπ).2) hq hMass
  have hU := (modelBlock_bounds G B k hB).2
  calc
    _ ≤ modelAvoid G B+localRelativeTail k*modelAvoid G B := by linarith only [hE,hU]
    _ = modelAvoid G B*(localRelativeTail k+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hv

private theorem model_exp_estimates {ι : Type*} [DecidableEq ι]
    (G : F[X]) (J : Finset ι) (B : ι → Finset F[X]) (k : ι → ℕ)
    (hB : ∀ i ∈ J, ∀ π ∈ B i, π.Monic ∧ Irreducible π) (hq : 3≤Fintype.card F)
    (hMass : ∀ i ∈ J, (∑ π ∈ B i, hitWeight π G)≤2) :
    let v (i : ι) := modelAvoid G (B i)
    let u (i : ι) := modelUpper G (B i) (k i)
    let e (i : ι) := modelTail G (B i) (k i)
    let σ := ∑ i ∈ J, localRelativeTail (k i)
    (∏ i ∈ J, u i)≤(∏ i ∈ J, v i)*Real.exp σ ∧
      (∑ i ∈ J, e i*∏ j ∈ J.erase i, u j)≤(∏ i ∈ J, v i)*σ*Real.exp σ := by
  dsimp only
  let v (i : ι) := modelAvoid G (B i)
  let u (i : ι) := modelUpper G (B i) (k i)
  let e (i : ι) := modelTail G (B i) (k i)
  let δ (i : ι) := localRelativeTail (k i)
  let σ := ∑ i ∈ J, δ i
  let V := ∏ i ∈ J, v i
  have hV₀ (i : ι) : 0≤v i := prod_nonneg (fun π _ => localSurvival_nonneg π G)
  have hU₀ (i : ι) (hi : i ∈ J) : 0≤u i :=
    (hV₀ i).trans (modelBlock_bounds G (B i) (k i) (hB i hi)).1
  have hδ₀ (i : ι) : 0≤δ i := by dsimp only [δ,localRelativeTail]; positivity
  have hU (i : ι) (hi : i ∈ J) : u i≤v i*Real.exp (δ i) :=
    modelUpper_le_exp G (B i) (k i) (hB i hi) hq (hMass i hi)
  have hE (i : ι) (hi : i ∈ J) : e i≤δ i*v i :=
    modelTail_le_relative G (B i) (k i) (fun π hπ => (hB i hi π hπ).2) hq (hMass i hi)
  change (∏ i ∈ J, u i)≤V*Real.exp σ ∧
    (∑ i ∈ J, e i*∏ j ∈ J.erase i, u j)≤V*σ*Real.exp σ
  constructor
  · calc
      _ ≤ ∏ i ∈ J, v i*Real.exp (δ i) := prod_le_prod₀ hU₀ hU
      _ = _ := by rw [prod_mul_distrib,← Real.exp_sum]
  · calc
      _ ≤ ∑ i ∈ J, V*δ i*Real.exp σ := by
        apply sum_le_sum
        intro i hi
        have hSub : J.erase i⊆J := erase_subset _ _
        have hExp : (∑ j ∈ J.erase i, δ j)≤σ :=
          sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => hδ₀ j)
        have hPart :
            (∏ j ∈ J.erase i, u j)≤(∏ j ∈ J.erase i, v j)*Real.exp σ := by
          calc
            _ ≤ ∏ j ∈ J.erase i, v j*Real.exp (δ j) :=
              prod_le_prod₀ (fun j hj => hU₀ j (hSub hj)) (fun j hj => hU j (hSub hj))
            _ = (∏ j ∈ J.erase i, v j)*Real.exp (∑ j ∈ J.erase i, δ j) := by
              rw [prod_mul_distrib,← Real.exp_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
              (prod_nonneg fun j _ => hV₀ j)
        calc
          _ ≤ (δ i*v i)*((∏ j ∈ J.erase i, v j)*Real.exp σ) :=
            mul_le_mul (hE i hi) hPart (prod_nonneg fun j hj => hU₀ j (hSub hj))
              (mul_nonneg (hδ₀ i) (hV₀ i))
          _ = (v i*(∏ j ∈ J.erase i, v j))*δ i*Real.exp σ := by ring
          _ = _ := by rw [mul_prod_erase J v hi]
      _ = _ := by rw [← sum_mul,← mul_sum]

/-- Uniform upper bound on the sum of the relative errors for
dyadic truncation at twice k plus twice the block index. -/
def relativeBlockTail (k : ℕ) : ℝ := (3:ℝ)^10/(2:ℝ)^(2*k)

theorem relativeBlockTail_sum_le (k m : ℕ) :
    (∑ i ∈ range m, localRelativeTail (k+i))≤relativeBlockTail k := by
  let a := localRelativeTail k
  have ha : 0≤a := by dsimp only [a,localRelativeTail]; positivity
  have hterm (i : ℕ) : localRelativeTail (k+i)=a*(1/4:ℝ)^i := by
    unfold a localRelativeTail
    rw [show 2*(k+i)+1=(2*k+1)+2*i by omega,pow_add,pow_mul,div_pow,one_pow]
    norm_num only [Nat.reducePow]
    field_simp
  have hGeom (n : ℕ) :
      (∑ i ∈ range n, (1/4:ℝ)^i)=(4/3)*(1-(1/4:ℝ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  have h2 : (∑ i ∈ range m, (1/4:ℝ)^i)≤2 := by rw [hGeom]; nlinarith [show 0≤(1/4:ℝ)^m by positivity]
  calc
    _ = a*∑ i ∈ range m, (1/4:ℝ)^i := by simp only [hterm,mul_sum]
    _ ≤ a*2 := mul_le_mul_of_nonneg_left h2 ha
    _ = _ := by
      unfold a localRelativeTail relativeBlockTail
      rw [pow_succ]
      field_simp
      simp only [pow_succ,mul_comm]

/-- The actual polynomial short-product upper weight. It is also
useful on a subset of primes, for example with a long-degree cutoff. -/
def dyadicUpper (C : Chart F p) (T : Finset F[X]) (y k : ℕ) (x : C.XBox) : ℝ :=
  blockUpper C (range (y+1)) (dyadicBlock T natDegree y) (fun i => k+i) x

/-- Exact short-product transfer and quantitative relative lower
and upper comparison, with margin (4*k+6)*y in the free P box.
No assumption on the complete product of cutoff primes is made. -/
theorem dyadic_short_sieve (C : Chart F p) (T : Finset F[X]) (y k : ℕ) (hI : C.I.Monic)
    (hT : ∀ π ∈ T, π.Monic ∧ Irreducible π ∧ IsCoprime C.I π ∧ π.natDegree≤y)
    (hq : 3≤Fintype.card F) (hWidth : (4*k+6)*y≤C.nx) :
    (∀ x, avoidMask C T x≤dyadicUpper C T y k x) ∧
      (𝔼 x, dyadicUpper C T y k x)≤modelAvoid C.target T*Real.exp (relativeBlockTail k) ∧
      |(𝔼 x, avoidMask C T x)-modelAvoid C.target T|≤
        modelAvoid C.target T*relativeBlockTail k*Real.exp (relativeBlockTail k) := by
  let J := range (y+1)
  let B := dyadicBlock T natDegree y
  let K (i : ℕ) := k+i
  let D i := dyadicCap y i
  let σ := ∑ i ∈ J, localRelativeTail (K i)
  let V := modelAvoid C.target T
  have hPart : J.biUnion B=T := dyadicBlock_cover T natDegree y (fun π hπ =>
    ⟨(hT π hπ).2.1.natDegree_pos,(hT π hπ).2.2.2⟩)
  have hDisj : (↑J : Set ℕ).PairwiseDisjoint B :=
    fun _ _ _ _ hin => dyadicBlock_disjoint T natDegree y hin
  have hb (i : ℕ) (_hi : i∈J) (π : F[X]) (hπ : π∈B i) :
      π.Monic ∧ Irreducible π ∧ IsCoprime C.I π :=
    let h := hT π (mem_filter.mp hπ).1
    ⟨h.1,h.2.1,h.2.2.1⟩
  have hd (i : ℕ) (_hi : i∈J) (π : F[X]) (hπ : π∈B i) : π.natDegree≤D i :=
    (mem_filter.mp hπ).2.2
  have hw : (∑ i ∈ J, (2*K i+1)*D i)≤C.nx := (dyadic_degree_cost y k (y+1)).trans hWidth
  have hR (i : ℕ) (_hi : i∈J) : (∑ π ∈ B i, hitWeight π C.target)≤2 :=
    dyadicBlock_hitMass_le C.target T y i (fun π hπ => ⟨(hT π hπ).1,(hT π hπ).2.1⟩) hq
  have hModel := model_exp_estimates C.target J B K
    (fun i hi π hπ => ⟨(hb i hi π hπ).1,(hb i hi π hπ).2.1⟩) hq hR
  have hV : (∏ i ∈ J, modelAvoid C.target (B i))=V := by
    change (∏ i ∈ J, ∏ π ∈ B i, localSurvival π C.target)=∏ π ∈ T, localSurvival π C.target
    rw [← prod_biUnion hDisj,hPart]
  have hV₀ : 0≤V := prod_nonneg (fun π _ => localSurvival_nonneg π C.target)
  have hσ : σ≤relativeBlockTail k := relativeBlockTail_sum_le k (y+1)
  change (∀ x, avoidMask C T x≤blockUpper C J B K x) ∧ _ ∧ _
  refine ⟨fun x => hPart ▸ (block_bounds C J B K x hDisj).1,?_,?_⟩
  · change (𝔼 x, blockUpper C J B K x)≤_
    rw [expect_blockUpper C J B K D hI hDisj hb hd hw]
    exact hModel.1.trans (by rw [hV]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hσ) hV₀)
  · have h := abs_avoid_sub_model_le C J B K D hI hDisj hb hd hw
    rw [hPart] at h
    exact h.trans (hModel.2.trans (by
      rw [hV]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hσ hV₀) (Real.exp_le_exp.mpr hσ)
        (Real.exp_pos _).le (mul_nonneg hV₀ (by unfold relativeBlockTail; positivity))))

/-- In particular the literal y-rough two-endpoint set has
positive density comparable to its exact local product whenever
46*y fits the free P width. Thus this reaches linear y with a
small fixed proportionality, not only logarithmic y. -/
theorem pairRoughSet_density_linear (C : Chart F p) (y : ℕ) (hI : C.I.Monic)
    (hSupp : supportedEndpointResidues C) (hq : 3≤Fintype.card F) (hWidth : 46*y≤C.nx) :
    let V := modelAvoid C.target (offChartPrimes C y)
    V/2≤((pairRoughSet C y).dens : ℝ) ∧ ((pairRoughSet C y).dens : ℝ)≤3*V/2 ∧
      (𝔼 x, dyadicUpper C (offChartPrimes C y) y 10 x)≤3*V := by
  dsimp only
  let T := offChartPrimes C y
  let V := modelAvoid C.target T
  have hT (π : F[X]) (hπ : π∈T) : π.Monic ∧ Irreducible π ∧ IsCoprime C.I π ∧ π.natDegree≤y :=
    let ⟨hm,hi,_,hd⟩ := mem_primeBand_iff.mp (mem_filter.mp hπ).1
    ⟨hm,hi,(mem_filter.mp hπ).2,hd⟩
  obtain ⟨_,hU,hE⟩ := dyadic_short_sieve C T y 10 hI hT hq hWidth
  have hδ : relativeBlockTail 10≤1 := by norm_num [relativeBlockTail]
  have hExp : Real.exp (relativeBlockTail 10)≤3 :=
    (Real.exp_le_exp.mpr hδ).trans Real.exp_one_lt_three.le
  have hSmall : relativeBlockTail 10*Real.exp (relativeBlockTail 10)≤1/2 :=
    (mul_le_mul_of_nonneg_left hExp (by unfold relativeBlockTail; positivity)).trans
      (by norm_num [relativeBlockTail])
  have hV₀ : 0≤V := prod_nonneg (fun π _ => localSurvival_nonneg π C.target)
  have hρ : (𝔼 x, avoidMask C T x)=((pairRoughSet C y).dens : ℝ) := by
    rw [← expect_roughMask]
    apply expect_congr rfl
    intro x _
    simp only [roughMask,Set.indicator,Pi.one_apply,Finset.mem_coe,avoidMask]
    exact if_congr (mem_pairRoughSet_iff_off C y hSupp x).symm rfl rfl
  rw [hρ, mul_assoc] at hE
  have h := abs_le.mp (hE.trans (mul_le_mul_of_nonneg_left hSmall hV₀))
  refine ⟨by linarith only [h.1],by linarith only [h.2],?_⟩
  refine hU.trans ?_
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hExp hV₀

end

end OddTwin.DoubleEmptyDyadicRoughSieve
