module

public import OddTwin.Core.MarkedASmallPeriod
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incomplete active-prime completion

The mixed character bound on the complete field is an explicit input.
The loss of completing a short additive subspace is exact.
-/

open Finset
open scoped BigOperators Classical NNRat

namespace OddTwin.IncompleteActivePrime

@[expose] public section

noncomputable section

section Completion

variable {K : Type*} [AddCommGroup K] [Fintype K]

theorem subgroup_completion_identity (S : AddSubgroup K) (f : K → ℂ) :
    (𝔼 x : K, if x ∈ S then f x else 0) =
      𝔼 ψ : AddChar (K ⧸ S) ℂ, 𝔼 x : K, f x * ψ (QuotientAddGroup.mk' S x) := by
  have he (x : K) : (𝔼 ψ : AddChar (K ⧸ S) ℂ, ψ (QuotientAddGroup.mk' S x)) =
      (if x ∈ S then (1 : ℂ) else 0) := by
    rw [AddChar.expect_apply_eq_ite, QuotientAddGroup.mk'_apply]
    simp only [QuotientAddGroup.eq_zero_iff]
  calc
    _ = 𝔼 x : K, f x * (𝔼 ψ : AddChar (K ⧸ S) ℂ, ψ (QuotientAddGroup.mk' S x)) := by
      apply expect_congr rfl
      intro x _
      rw [he,mul_ite,mul_one,mul_zero]
    _ = _ := by simp_rw [mul_expect]; exact expect_comm _ _ _

theorem norm_expect_subgroup_le (S : AddSubgroup K) [Fintype S] (f : K → ℂ) {η : ℝ}
    (h : ∀ ψ : AddChar K ℂ, ‖𝔼 x : K, f x * ψ x‖ ≤ η) :
    ‖𝔼 x : S, f x.val‖ ≤ ((Fintype.card K : ℝ)/(Fintype.card S : ℝ))*η := by
  have H : ‖𝔼 x : K, if x ∈ S then f x else 0‖ ≤ η := by
    rw [subgroup_completion_identity]
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    simpa only [AddChar.compAddMonoidHom_apply,Fintype.expect_const] using
      (expect_le_expect (s := (univ : Finset (AddChar (K ⧸ S) ℂ))) (g := fun _ => η) fun ψ _ =>
        h (ψ.compAddMonoidHom (QuotientAddGroup.mk' S)))
  have hs : (𝔼 x : K, if x ∈ S then f x else 0) =
      ((Fintype.card S : ℂ)/(Fintype.card K : ℂ))*(𝔼 x : S, f x.val) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
      ← sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    have hS : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hK : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have he : (univ : Finset K).subtype (fun x => x ∈ S) = (univ : Finset S) := by
      ext x
      simp
    rw [he]
    field_simp
  rw [hs,Complex.norm_mul,Complex.norm_div,Complex.norm_natCast,Complex.norm_natCast] at H
  have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = ((Fintype.card K : ℝ)/(Fintype.card S : ℝ)) *
      (((Fintype.card S : ℝ)/(Fintype.card K : ℝ))*‖𝔼 x : S, f x.val‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

/-- Additive completion through the exact image of an injective projection. -/
theorem norm_expect_injective_addHom_le {G : Type*} [AddCommGroup G] [Fintype G]
    (φ : G →+ K) (hφ : Function.Injective φ) (f : K → ℂ) {η : ℝ}
    (h : ∀ ψ : AddChar K ℂ, ‖𝔼 x : K, f x * ψ x‖ ≤ η) :
    ‖𝔼 x : G, f (φ x)‖ ≤ ((Fintype.card K : ℝ)/(Fintype.card G : ℝ))*η := by
  let e : G ≃ φ.range := Equiv.ofBijective φ.rangeRestrict
    ⟨fun x y he => hφ (congrArg Subtype.val he), φ.rangeRestrict_surjective⟩
  have he : (𝔼 x : G, f (φ x)) = 𝔼 y : φ.range, f y.val :=
    Fintype.expect_equiv e _ _ fun _ => rfl
  rw [he,Fintype.card_congr e]
  exact norm_expect_subgroup_le φ.range f h

end Completion

section ShortCubes

open Polynomial
open OddTwin.SameDLocalCompletion
open OddTwin.SameDGroupedCube
open OddTwin.MarkedAffineGuardLoss (residueProjection_injective_short)
open OddTwin.FiniteSignedDifferencing
open OddTwin.CartierWronskian (residueQuadraticChar)

variable {F : Type*} [Field F] [Fintype F]

theorem card_short_collision_one_coordinate {ι : Type*} [DecidableEq ι] {g : ℕ}
    {P : F[X]} (hPm : P.Monic) [Fact (Irreducible P)] (M : ι → F[X])
    {S T : Finset ι} {j : ι} (hjS : j ∈ S) (hjT : j ∉ T)
    (hM : ¬ P ∣ M j) (hg : g ≤ P.natDegree) (h : PeriodTuple g M) :
    Nat.card {u : V F (g - (M j).natDegree) //
      cubeResidue P M (Function.update h j u) S = cubeResidue P M (Function.update h j u) T} ≤ 1 := by
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun a b => Subtype.ext ((residueProjection_injective_short hPm
    ((Nat.sub_le _ _).trans hg)) ?_)⟩
  have ha := a.property
  have hb := b.property
  rw [cubeResidue_update_at P M h hjS, cubeResidue_update_away P M h hjT, map_mul] at ha hb
  exact mul_left_cancel₀ (AdjoinRoot.mk_eq_zero.not.mpr hM) (add_left_cancel (ha.trans hb.symm))

theorem card_short_collision_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {g b : ℕ}
    {P : F[X]} (hPm : P.Monic) [Fact (Irreducible P)] (M : ι → F[X])
    {S T : Finset ι} {j : ι} (hjS : j ∈ S) (hjT : j ∉ T)
    (hM : ¬ P ∣ M j) (hg : g ≤ P.natDegree) (hb : b ≤ g - (M j).natDegree) :
    Nat.card {h : PeriodTuple g M // cubeResidue P M h S = cubeResidue P M h T} *
        Fintype.card F ^ b ≤ Nat.card (PeriodTuple g M) := by
  classical
  let H (i : ι) : Type _ := ↥(V F (g - (M i).natDegree))
  let I := ∀ i : {k : ι // k ≠ j}, H i.1
  let e : PeriodTuple g M ≃ I × H j := (Equiv.piSplitAt j H).trans (Equiv.prodComm _ _)
  let W (i : I) (u : H j) := cubeResidue P M (e.symm (i,u)) S = cubeResidue P M (e.symm (i,u)) T
  have heq (i : I) (u : H j) : e.symm (i, u) = Function.update (e.symm (i, 0)) j u := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hk]
  let e' := (e.subtypeEquivOfSubtype'
    (p := fun h : PeriodTuple g M => cubeResidue P M h S = cubeResidue P M h T)).trans
      (Equiv.subtypeProdEquivSigmaSubtype W)
  have hW (i : I) : Nat.card {u : H j // W i u} ≤ 1 := by
    have he' (u : H j) : W i u ↔
        cubeResidue P M (Function.update (e.symm (i, 0)) j u) S =
          cubeResidue P M (Function.update (e.symm (i, 0)) j u) T := by
      unfold W
      rw [heq i u]
    rw [Nat.card_congr (Equiv.subtypeEquivRight he')]
    exact card_short_collision_one_coordinate hPm M hjS hjT hM hg (e.symm (i, 0))
  rw [Nat.card_congr e', Nat.card_sigma, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := I), Nat.card_eq_fintype_card (α := H j), card_V]
  have hle : (∑ i : I, Nat.card {u : H j // W i u}) ≤ Fintype.card I := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] using
      (sum_le_sum fun i (_ : i ∈ univ) => hW i)
  exact Nat.mul_le_mul hle (Nat.pow_le_pow_right Fintype.card_pos hb)

theorem card_distinct_short_collision_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g b : ℕ} {P : F[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    (M : ι → F[X]) (hM : ∀ j, ¬ P ∣ M j) (hg : g ≤ P.natDegree)
    (hb : ∀ j, b ≤ g - (M j).natDegree) {S T : Finset ι} (hST : S ≠ T) :
    Nat.card {h : PeriodTuple g M // cubeResidue P M h S = cubeResidue P M h T} *
        Fintype.card F ^ b ≤ Nat.card (PeriodTuple g M) := by
  classical
  by_cases hsub : S ⊆ T
  · have he : ¬ T ⊆ S := fun h => hST (Subset.antisymm hsub h)
    obtain ⟨j, hjT, hjS⟩ := not_subset.mp he
    simp_rw [eq_comm (a := cubeResidue P M _ S)]
    exact card_short_collision_mul hPm M hjT hjS (hM j) hg (hb j)
  · obtain ⟨j, hjS, hjT⟩ := not_subset.mp hsub
    exact card_short_collision_mul hPm M hjS hjT (hM j) hg (hb j)


/-- No complete shift image is assumed. A collision fixes one value
of a short coefficient direction, so it may occur at most once. -/
theorem badCubeTuples_density_le_short {r g b : ℕ} {P : F[X]}
    (hPm : P.Monic) [Fact (Irreducible P)] (M : Fin r → F[X])
    (hM : ∀ j, ¬ P ∣ M j) (hg : g ≤ P.natDegree)
    (hb : ∀ j, b ≤ g - (M j).natDegree) :
    ((badCubeTuples (g := g) P M).dens : ℝ) ≤
      ((2 ^ r * 2 ^ r - 2 ^ r : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ b := by
  classical
  let Vtx := Finset (Fin r)
  let T := PeriodTuple g M
  let S := (univ : Finset Vtx).offDiag
  let hit (z : Vtx × Vtx) : Finset T :=
    univ.filter fun h => cubeResidue P M h z.1 = cubeResidue P M h z.2
  have hbad : badCubeTuples (g := g) P M = S.biUnion hit := by
    ext h
    simp only [badCubeTuples, mem_filter, mem_univ, true_and, mem_biUnion, S, hit,
      mem_offDiag, Prod.exists]
    constructor
    · intro hn
      by_contra hno
      apply hn
      intro x y he
      by_contra hne
      exact hno ⟨x,y,hne,he⟩
    · rintro ⟨x, y, hn, he⟩ hi
      exact hn (hi he)
  have hhit (z : Vtx × Vtx) (hz : z ∈ S) : ((hit z).dens : ℝ) ≤
      1 / (Fintype.card F : ℝ) ^ b := by
    have hn := card_distinct_short_collision_mul hPm M hM hg hb (mem_offDiag.mp hz).2.2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card] at hn
    have hn' : ((hit z).card : ℝ) * (Fintype.card F : ℝ) ^ b ≤ (Fintype.card T : ℝ) := by
      exact_mod_cast hn
    have hT : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
    have hF : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    exact (div_le_div_iff₀ hT (pow_pos hF _)).mpr (by simpa only [one_mul] using hn')
  rw [hbad]
  calc
    _ ≤ ∑ z ∈ S, ((hit z).dens : ℝ) := density_biUnion_le_sum S hit
    _ ≤ ∑ _z ∈ S, (1 / (Fintype.card F : ℝ) ^ b) := sum_le_sum hhit
    _ = _ := by
      simp only [S, sum_const, nsmul_eq_mul, offDiag_card, card_univ, Vtx,
        Fintype.card_finset, Fintype.card_fin, mul_one_div]

/-- Incomplete grouped completion of the literal active prime. The
explicit input is now a *twisted* complete split-character estimate.
The output pays the exact field/image cardinality ratio and short
direction collision loss, instead of a false complete projection. -/
theorem grouped_incomplete_of_twisted_split_bound {p r g b : ℕ}
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {P B : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hB : ¬ P ∣ B) (hPg : g ≤ P.natDegree)
    (A : F[X]) (M : Fin (r+1) → F[X])
    (hM : ∀ j, ¬ P ∣ M j) (hb : ∀ j, b ≤ g - (M j).natDegree)
    (w : ∀ j, PeriodicWeight (periodMul g (M j))) (ξ : AddChar (V F g) ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2 ^ (r+1) →
      ∀ ψ : AddChar (AdjoinRoot P) ℂ,
        ‖𝔼 y : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval y) : ℂ) * ψ y‖ ≤ η) :
    ‖𝔼 z : V F g, (∏ j, (w j).value z) *
      (ξ z * (residueQuadraticChar P (A + B * z.1 ^ p) : ℂ))‖ ^ (2 ^ (r+1) : ℕ) ≤
      ((Fintype.card F : ℝ)^P.natDegree / (Fintype.card F : ℝ)^g)*η +
        ((2 ^ (r+1) * 2 ^ (r+1) - 2 ^ (r+1) : ℕ) : ℝ) / (Fintype.card F : ℝ)^b := by
  classical
  have hPi : Irreducible P := Fact.out
  let f (x : V F g) : ℂ := (residueQuadraticChar P (A + B * x.1 ^ p) : ℂ)
  let bad := badCubeTuples (g := g) P M
  let E := ((Fintype.card F : ℝ)^P.natDegree / (Fintype.card F : ℝ)^g)*η
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hf (x : V F g) : ‖f x‖ ≤ 1 := norm_residueChar_le_one _ _
  obtain ⟨a, ha⟩ := iterated_localSymbol_cube_eval (g := g) hp2 hPm hPi hB A M
  have hgood (h : PeriodTuple g M) (hh : h ∉ bad) :
      ‖𝔼 x, iteratedDifference (fun j => periodMul g (M j) (h j)) f x‖ ≤ E := by
    let Q := cubePolynomial P M h a
    let c₀ : ℂ := (residueQuadraticChar P B : ℂ) ^ (2 ^ (r+1) : ℕ)
    let c (y : AdjoinRoot P) : ℂ := (residueCharLift hPm hPi (Q.eval y) : ℂ)
    have hp (x : V F g) : iteratedDifference (fun j => periodMul g (M j) (h j)) f x =
        c₀ * c (residueProjection g P x) := by
      rw [show f = _ from rfl, ha]
      simp only [Int.cast_mul, Int.cast_pow, c₀, c, Q]
    have hmean :
       (𝔼 x, iteratedDifference (fun j => periodMul g (M j) (h j)) f x) =
        c₀ * 𝔼 x : V F g, c (residueProjection g P x) := by
      calc
        _ = 𝔼 x, c₀ * c (residueProjection g P x) := expect_congr rfl fun x _ => hp x
        _ = _ := (mul_expect _ _ _).symm
    have hc₀ : ‖c₀‖ ≤ 1 := by
      unfold c₀
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_residueChar_le_one P B)
    have hc := norm_expect_injective_addHom_le (residueProjection g P)
      (residueProjection_injective_short hPm hPg) c (hLocal Q
      (cubePolynomial_separable P M h a ((not_mem_badCubeTuples_iff P M h).mp hh))
      (cubePolynomial_natDegree P M h a))
    have hcard : Fintype.card (AdjoinRoot P) = (Fintype.card F)^P.natDegree :=
      (Fintype.card_congr (residueEquiv hPm).symm).trans (card_V F _)
    rw [hcard,card_V,Nat.cast_pow,Nat.cast_pow] at hc
    rw [hmean,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc₀).trans hc
  apply (finite_iterated_signed_differencing_twisted_of_good
    (fun j => periodMul g (M j)) w f hf ξ bad hE hgood).trans
  exact add_le_add le_rfl (badCubeTuples_density_le_short hPm M hM hPg hb)


/-- An even local symbol at the oversized prime is still a single-hit
guard. Its correct incomplete-box loss is q^(-g), not q^(-deg P). -/
theorem expect_even_short_residue_retain_or_delete {p g : ℕ}
    [Fact p.Prime] [CharP F p] {P B : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hg : g ≤ P.natDegree) (e : ℕ)
    (A : F[X]) (f : V F g → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(𝔼 x, f x*(residueQuadraticChar P (A+B*x.1^p) : ℂ)^(2*e)) -
      OddTwin.MarkedEvenLocalDeletion.retainedEvenConstant P A B e*(𝔼 x, f x)‖ ≤
        ((Fintype.card F : ℝ)^g)⁻¹ := by
  classical
  rw [OddTwin.MarkedEvenLocalDeletion.retainedEvenConstant]
  by_cases hB : P ∣ B
  · rw [ite_eq_left hB]
    simp_rw [OddTwin.MarkedEvenLocalDeletion.residue_even_zero_slope (p := p) (e := e) hB A]
    rw [← expect_mul, mul_comm (𝔼 x, f x), sub_self,norm_zero]
    positivity
  · rw [ite_eq_right hB,one_mul]
    by_cases he : e = 0
    · simp [he]
    rw [← expect_sub_distrib]
    calc
      _ ≤ 𝔼 x, ‖f x*(residueQuadraticChar P (A+B*x.1^p) : ℂ)^(2*e)-f x‖ :=
        RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 x : V F g, if P ∣ A+B*x.1^p then (1:ℝ) else 0 := by
        apply expect_le_expect
        intro x _
        rw [← Int.cast_pow, OddTwin.QuadraticParallelogram.residueChar_eq_quad_mk,
          OddTwin.MarkedEvenLocalDeletion.quadraticChar_even_pow (Nat.pos_of_ne_zero he)]
        simp only [AdjoinRoot.mk_eq_zero]
        by_cases hx : P ∣ A+B*x.1^p
        · rw [ite_eq_left hx,ite_eq_left hx,Int.cast_zero,mul_zero,zero_sub,norm_neg]
          exact hf x
        · rw [ite_eq_right hx,ite_eq_right hx,Int.cast_one,mul_one,sub_self,norm_zero]
      _ ≤ _ := by
        simpa only [min_eq_left hg] using
          OddTwin.MarkedAffineGuardLoss.affinePower_hit_probability hPm hB A (p := p) (g := g)

end ShortCubes

section Actual

open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.MarkedRepairedCompletion
open OddTwin.MarkedTwoPeriodPellet
open OddTwin.MarkedGroupedPellet (cProd_partition)
open OddTwin.SameDLocalCompletion
open OddTwin.FiniteSignedDifferencing
open OddTwin.SameDGroupedCube
open OddTwin.CartierWronskian (residueQuadraticChar)

variable {F : Type*} [Field F] [Fintype F] {p g r b : ℕ}

section TwoSigns

local instance : DecidableEq F := ScaledPowerRow.instDecidableEq
local instance : DecidableEq F[X] := ScaledPowerRow.instDecidableEqPolynomial

/-- The incomplete arithmetic applies to the literal two signed
Pellet rows. The auxiliary squarefree A-test can be treated separately. -/
theorem two_signed_rows_incomplete [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (R₁ R₂ : ScaledPowerRow F p g) {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬ P ∣ R₁.slope) (hPg : g ≤ P.natDegree)
    (M : Fin (r+1) → F[X]) (assign : F[X] → Fin (r+1))
    (hM : ∀ j, ¬ P ∣ M j) (hroom : ∀ j, b ≤ g - (M j).natDegree)
    (hodd : Odd (R₁.exponent P))
    (h₁ : ∀ Q ∈ R₁.factors.erase P, Q ∣ M (assign Q))
    (h₂ : ∀ Q ∈ R₂.factors, Q ∣ M (assign Q))
    (f : Fin (r+1) → F[X] → ℂ) (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hb : ∀ j, normBoundOne (f j)) (ξ : AddChar (V F g) ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2 ^ (r+1) →
      ∀ ψ : AddChar (AdjoinRoot P) ℂ,
        ‖𝔼 y : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval y) : ℂ) * ψ y‖ ≤ η) :
    ‖𝔼 t : V F g, (∏ j, f j t.val) * (ξ t *
        ((UniqueFactorizationMonoid.moebius (R₁.eval t.val) * UniqueFactorizationMonoid.moebius (R₂.eval t.val) : ℤ) : ℂ))‖ ^ (2^(r+1) : ℕ) ≤
      ((Fintype.card F : ℝ)^P.natDegree / (Fintype.card F : ℝ)^g)*η +
        ((2 ^ (r+1) * 2 ^ (r+1) - 2 ^ (r+1) : ℕ) : ℝ) / (Fintype.card F : ℝ)^b := by
  let S₁ := R₁.factors.erase P
  let S₂ := R₂.factors
  let part (S : Finset F[X]) (j : Fin (r+1)) := S.filter (fun Q => assign Q=j)
  let W (j : Fin (r+1)) (t : F[X]) :=
    f j t * (cProd R₁ (part S₁ j) t * cProd R₂ (part S₂ j) t)
  have hpart (S : Finset F[X]) (hS : ∀ Q ∈ S, Q ∣ M (assign Q)) (j : Fin (r+1))
      (Q : F[X]) (hQ : Q ∈ part S j) : Q ∣ M j := (mem_filter.mp hQ).2 ▸ hS Q (mem_filter.mp hQ).1
  have hW (j : Fin (r+1)) : PolyPeriodic (M j) (W j) := by
    intro x z
    simp only [W, hf j x z, cProd_periodic R₁ _ (M j) (hpart S₁ h₁ j) x z,
      cProd_periodic R₂ _ (M j) (hpart S₂ h₂ j) x z]
  have hN (j : Fin (r+1)) : normBoundOne (W j) := fun t =>
    norm_mul_bound_one (hb j t) (norm_mul_bound_one (cProd_norm_le_one R₁ _ t)
      (cProd_norm_le_one R₂ _ t))
  let w (j : Fin (r+1)) : PeriodicWeight (periodMul g (M j)) := weightLift (M j) (W j) (hW j) (hN j)
  let G (t : V F g) : ℂ := (∏ j, W j t.val) * (ξ t * (residueQuadraticChar P (R₁.eval t.val) : ℂ))
  let C₀ : ℂ := (R₁.prefactor : ℂ)*(R₂.prefactor : ℂ)
  have hC : ‖C₀‖ ≤ 1 := norm_mul_bound_one (prefactor_norm_le_one R₁) (prefactor_norm_le_one R₂)
  have hProd (t : F[X]) : (∏ j, W j t) =
      (∏ j, f j t) * (cProd R₁ S₁ t * cProd R₂ S₂ t) := by
    simp only [W,prod_mul_distrib,part,cProd_partition]
  have hMean : (𝔼 t : V F g, (∏ j, f j t.val) * (ξ t *
      ((UniqueFactorizationMonoid.moebius (R₁.eval t.val) * UniqueFactorizationMonoid.moebius (R₂.eval t.val) : ℤ) : ℂ))) =
      C₀ * (𝔼 t : V F g, G t) := by
    rw [mul_expect]
    apply expect_congr rfl
    intro t _
    rw [R₁.moebius_eq_prefactor_mul_characterProd hp2 t,
      R₂.moebius_eq_prefactor_mul_characterProd hp2 t, R₁.characterProd_erase_eq hodd]
    simp only [Int.cast_mul,C₀,G,hProd,cProd,S₁,S₂]
    ring
  have hBound := grouped_incomplete_of_twisted_split_bound hp2 hPm hP hPg
    R₁.anchor M hM hroom w ξ hη hLocal
  have he : ‖C₀ * (𝔼 t, G t)‖ ≤ ‖𝔼 t, G t‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hC
  rw [hMean]
  exact (pow_le_pow_left₀ (norm_nonneg _) he _).trans (by
    simpa only [w,weightLift,G,R₁.eval_eq_linearPower] using hBound)


end TwoSigns

omit [Fintype F] in
/-- A finite bin assignment translates exactly to genuine period
products. The bound is on total distinct-prime degree in each bin. -/
theorem period_products_of_degree_packing {ι : Type*} [DecidableEq ι]
    {P : F[X]} (hP : P.Monic) (hPi : Irreducible P)
    (S : Finset F[X]) (hS : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q ∧ Q ≠ P)
    (assign : F[X] → ι) (hbg : b ≤ g)
    (hpack : ∀ i, ∑ Q ∈ S.filter (fun Q => assign Q=i), Q.natDegree ≤ g-b) :
    ∃ M : ι → F[X], (∀ i, ¬ P ∣ M i ∧ b ≤ g-(M i).natDegree) ∧
      ∀ Q ∈ S, Q ∣ M (assign Q) := by
  let M (i : ι) := ∏ Q ∈ S.filter (fun Q => assign Q=i), Q
  refine ⟨M,fun i => ⟨?_,?_⟩,?_⟩
  · have hc (Q : F[X]) (hQ : Q ∈ S.filter (fun Q => assign Q=i)) : IsCoprime P Q := by
      rcases hS Q (mem_filter.mp hQ).1 with ⟨hm,hi,hne⟩
      refine hPi.coprime_iff_not_dvd.mpr ?_
      intro hd
      exact hne (eq_of_monic_of_associated hP hm (hPi.associated_of_dvd hi hd)).symm
    exact fun hd => hPi.not_isUnit ((IsCoprime.prod_right hc).isUnit_of_dvd' dvd_rfl hd)
  · have he : (M i).natDegree = ∑ Q ∈ S.filter (fun Q => assign Q=i), Q.natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ fun Q hQ => (hS Q (mem_filter.mp hQ).1).1
    have h := hpack i
    rw [he]
    omega
  · intro Q hQ
    exact Finset.dvd_prod_of_mem (fun Q : F[X] => Q) (mem_filter.mpr ⟨hQ,rfl⟩)

open OddTwin.MarkedLiteralTwoPeriod (LiteralPair)
open OddTwin.MarkedASquarefreeGuard (largePrimes smallGuard literal_A_squarefree_small_loss)
open OddTwin.MarkedAffineGuardLoss (literalTerm literalTerm_norm physicalYMean physicalY_factored_exact
  remove_literal_two_own_marks norm_moebius_le_one)

variable {n u v : ℕ}

/-- Source-level incomplete alternative: retain the genuine signed
physical Y polynomials. Low A guards and own marks have the same
support meaning and sparse errors as in the complete route. -/
theorem physicalY_grouped_incomplete_without_A_cover
    (L : LiteralPair F n u v) (p yA yJ : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hr : v+2*u ≤ n) (h : L.PelletGuards) (hDA : Squarefree (L.D*L.aMarks))
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬ P ∣ L.D*L.leftMarks) (hPg : L.length p ≤ P.natDegree)
    (M : Fin (r+1) → F[X]) (assign : F[X] → Fin (r+1))
    (hM : ∀ j, ¬ P ∣ M j) (hroom : ∀ j, b ≤ L.length p - (M j).natDegree)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors, Q ≠ P → Q ∣ M (assign Q))
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M (assign Q))
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → yJ ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → yJ ≤ P.natDegree)
    (f : Fin (r+1) → F[X] → ℂ) (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hb : ∀ j, normBoundOne (f j)) (ξ : AddChar (V F (L.length p)) ℂ)
    (hroughA : ∀ t : V F (L.length p), (∏ j, f j t.1) ≠ 0 →
      smallGuard (L.rowA p h) yA t.1)
    {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2^(r+1) →
      ∀ ψ : AddChar (AdjoinRoot P) ℂ,
        ‖𝔼 z : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval z) : ℂ) * ψ z‖ ≤ η) :
    let N := 2^(r+1)
    let q := (Fintype.card F : ℝ)
    let dA := ((largePrimes (L.rowA p h) yA).card : ℝ)*(q ^ (min (L.length p) yA))⁻¹
    let dJ := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
      (q ^ (min (L.length p) yJ))⁻¹
    ∃ S : ℂ, ‖S‖^N ≤ (q ^ P.natDegree / q ^ L.length p)*η + ((N*N-N : ℕ) : ℝ)/q ^ b ∧
      ‖physicalYMean L p (fun t => ∏ j, f j t) (fun _ => 1) ξ - S‖ ≤ dA+dJ := by
  classical
  let f₀ (t : F[X]) := ∏ j, f j t
  have hb₀ : normBoundOne f₀ := by
    intro t
    change ‖∏ j, f j t‖ ≤ 1
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j t)
  let Z (t : V F (L.length p)) : ℂ := f₀ t.1 * (ξ t *
    ((UniqueFactorizationMonoid.moebius (L.U₁eval p t.1) * UniqueFactorizationMonoid.moebius (L.U₂eval p t.1) : ℤ) : ℂ))
  have hZ (t : V F (L.length p)) : ‖Z t‖ ≤ 1 := by
    simp only [Z,Int.cast_mul]
    exact norm_mul_bound_one (hb₀ t.1) (norm_mul_bound_one (ξ.norm_apply t).le
      (norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)))
  have h₁' : ∀ Q ∈ @Finset.erase _ ScaledPowerRow.instDecidableEqPolynomial
      (L.row₁ p hr h).factors P, Q ∣ M (assign Q) := by
    intro Q hQ
    obtain ⟨hne,hm⟩ := (@Finset.mem_erase _ ScaledPowerRow.instDecidableEqPolynomial Q P _).mp hQ
    exact h₁ Q hm hne
  have hSign := two_signed_rows_incomplete hp2 (L.row₁ p hr h) (L.row₂ p hr h)
    hPm (L.row₁_slope_of_no_denominator_divisibility p hr h hP) hPg M assign hM hroom
    hodd h₁' h₂ f hf hb ξ hη hLocal
  let S : ℂ := 𝔼 t, Z t
  let term := literalTerm L p f₀ (fun _ => 1) ξ
  let q := (Fintype.card F : ℝ)
  let dA := ((largePrimes (L.rowA p h) yA).card : ℝ)*(q ^ (min (L.length p) yA))⁻¹
  let dJ := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
    (q ^ (min (L.length p) yJ))⁻¹
  let N := 2^(r+1)
  let A := 𝔼 t : V F (L.length p), term t
  let B := 𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.1) ∧
    IsCoprime L.J₂.1 (L.U₂eval p t.1) then term t else 0
  let c := (UniqueFactorizationMonoid.moebius L.J₁.1 : ℂ)*(UniqueFactorizationMonoid.moebius L.J₂.1 : ℂ)
  have hc : ‖c‖ ≤ 1 := norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)
  have hBA : ‖B-A‖ ≤ dJ := by
    have hd := remove_literal_two_own_marks L p yJ hG₁ hG₂ hrough₁ hrough₂ term
      (literalTerm_norm L p f₀ (fun _ => 1) hb₀ (by intro t; simp) ξ)
    simpa only [B,A,dJ,q] using hd
  have hAt : A = 𝔼 t : V F (L.length p), Z t*(UniqueFactorizationMonoid.moebius (L.Aeval p t.1)^2 : ℤ) := by
    unfold A
    apply expect_congr rfl
    intro t _
    simp only [term,literalTerm,Z,one_mul,Int.cast_pow,Int.cast_mul]
    ring
  have hAZ : ‖A-S‖ ≤ dA := by
    rw [hAt]
    exact literal_A_squarefree_small_loss L p yA h hDA Z hZ (fun t ht =>
      hroughA t (fun hz => ht (by simp [Z,f₀,hz])))
  have hBS : ‖B-S‖ ≤ dA+dJ := by
    rw [show B-S=(B-A)+(A-S) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hBA hAZ).trans_eq (add_comm _ _))
  refine ⟨c*S,?_,?_⟩
  · change ‖c*S‖^N ≤ (q^P.natDegree/q^L.length p)*η + ((N*N-N : ℕ) : ℝ)/q^b
    rw [Complex.norm_mul c S]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg S) hc) N).trans
      (by simpa only [S,Z,f₀,L.row₁_eval,L.row₂_eval,q,N] using hSign)
  · change ‖physicalYMean L p f₀ (fun _ => 1) ξ-c*S‖ ≤ dA+dJ
    rw [physicalY_factored_exact]
    change ‖c*B-c*S‖ ≤ dA+dJ
    rw [← mul_sub,Complex.norm_mul c (B-S)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hBS

open OddTwin.MarkedASmallPeriod (lowPrimes addLowGuard addLowGuard_norm addLowGuard_periodic
  addLowGuard_prod physicalY_addLowGuard_exact)

/-- Incomplete cover with the exact endogenous low A-prime tests,
without assuming any prior support of the supplied periodic weights. -/
theorem physicalY_grouped_incomplete_only_low_A_cover (L : LiteralPair F n u v) (p yA yJ : ℕ)
    [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (hr : v+2*u ≤ n) (h : L.PelletGuards)
    (hDA : Squarefree (L.D*L.aMarks))
    {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬ P ∣ L.D*L.leftMarks) (hPg : L.length p ≤ P.natDegree)
    (M : Fin (r+1) → F[X]) (assign : F[X] → Fin (r+1))
    (hM : ∀ j, ¬ P ∣ M j) (hroom : ∀ j, b ≤ L.length p - (M j).natDegree)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors, Q ≠ P → Q ∣ M (assign Q))
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M (assign Q))
    (hLow : ∀ Q ∈ lowPrimes (L.rowA p h) yA, Q ∣ M (assign Q))
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → yJ ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → yJ ≤ P.natDegree)
    (f : Fin (r+1) → F[X] → ℂ) (hf : ∀ j, PolyPeriodic (M j) (f j))
    (hb : ∀ j, normBoundOne (f j)) (ξ : AddChar (V F (L.length p)) ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (hLocal : ∀ Q : (AdjoinRoot P)[X], Q.Separable → Q.natDegree = 2^(r+1) →
      ∀ ψ : AddChar (AdjoinRoot P) ℂ,
        ‖𝔼 z : AdjoinRoot P, (residueCharLift hPm (Fact.out : Irreducible P) (Q.eval z) : ℂ) * ψ z‖ ≤ η) :
    let N := 2^(r+1)
    let q := (Fintype.card F : ℝ)
    let dA := ((largePrimes (L.rowA p h) yA).card : ℝ)*
      ((Fintype.card F : ℝ)^(min (L.length p) yA))⁻¹
    let dJ := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
      ((Fintype.card F : ℝ)^(min (L.length p) yJ))⁻¹
    ∃ S : ℂ, ‖S‖^N ≤ (q ^ P.natDegree / q ^ L.length p)*η + ((N*N-N : ℕ) : ℝ)/q ^ b ∧
      ‖physicalYMean L p (fun t => ∏ j, f j t) (fun _ => 1) ξ-S‖ ≤ dA+dJ := by
  classical
  let f' := addLowGuard (L.rowA p h) yA assign f
  have hb' := addLowGuard_norm (L.rowA p h) yA assign f hb
  have hf' := addLowGuard_periodic (L.rowA p h) yA assign f M hf hLow
  have hroughA (t : V F (L.length p)) (ht : (∏ j, f' j t.1) ≠ 0) : smallGuard (L.rowA p h) yA t.1 := by
    by_contra hn
    apply ht
    change (∏ j, addLowGuard (L.rowA p h) yA assign f j t.1) = 0
    rw [addLowGuard_prod,ite_eq_right hn,mul_zero]
  have hh := physicalY_grouped_incomplete_without_A_cover L p yA yJ hp2 hr h hDA hPm hP hPg M assign
    hM hroom hodd h₁ h₂ hG₁ hG₂ hrough₁ hrough₂ f' hf' hb' ξ hroughA hη hLocal
  dsimp only [f'] at hh
  rw [physicalY_addLowGuard_exact L p yA h assign f ξ] at hh
  exact hh


end Actual

end
end
end OddTwin.IncompleteActivePrime
