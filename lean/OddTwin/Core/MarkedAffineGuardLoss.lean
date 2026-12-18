module

public import OddTwin.Core.MarkedLiteralTwoPeriod
public import OddTwin.Core.MarkedWronskianSharedBudget

import Mathlib.Tactic

/-!
# High-mark coprimality is a sparse loss on the fixed source line

An affine characteristic-power shift has a single target residue at
any prime not dividing its slope. A short coefficient box is injective
on that residue even when the prime is longer than the whole box.
Removing any finite family of those guards costs at most the sum of
their hit probabilities against arbitrary bounded signed weights.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.SameDLocalCompletion (residueEquiv residueProjection card_residue_fibre)

namespace OddTwin.MarkedAffineGuardLoss

@[expose] public section

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem residueProjection_injective_short {g : ℕ} {P : F[X]} (hPm : P.Monic)
    (hg : g ≤ P.natDegree) : Function.Injective (residueProjection g P) := by
  intro x y he
  have hdvd : P ∣ x.1-y.1 := AdjoinRoot.mk_eq_mk.mp he
  have hdeg : (x.1-y.1).degree < P.degree := by
    rw [degree_eq_natDegree hPm.ne_zero]
    exact (Polynomial.mem_degreeLT.mp ((V F g).sub_mem x.2 y.2)).trans_le (by exact_mod_cast hg)
  refine Subtype.ext (sub_eq_zero.mp ?_)
  by_contra h
  exact hPm.not_dvd_of_degree_lt h hdeg hdvd

theorem affinePower_has_single_residue {p : ℕ} [Fact p.Prime] [CharP F p]
    {P B : F[X]} [Fact (Irreducible P)] (hPm : P.Monic) (hB : ¬ P ∣ B) (A : F[X]) :
    ∃ a : AdjoinRoot P, ∀ t : F[X], P ∣ A+B*t^p ↔ AdjoinRoot.mk P t = a := by
  let _ : Finite (AdjoinRoot P) := Finite.of_equiv (V F P.natDegree) (residueEquiv hPm)
  let _ : CharP (AdjoinRoot P) p :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective p
  let b := AdjoinRoot.mk P B
  let c := AdjoinRoot.mk P A
  have hb : b ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hB
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective (frobenius_inj (AdjoinRoot P) p) (-c/b)
  change r^p = -c/b at hr
  have hz : c+b*r^p=0 := by rw [hr]; field_simp; ring
  refine ⟨r,fun t => ?_⟩
  rw [← AdjoinRoot.mk_eq_zero,map_add,map_mul,map_pow]
  change c+b*(AdjoinRoot.mk P t)^p = 0 ↔ AdjoinRoot.mk P t=r
  constructor
  · intro h
    have he := mul_left_cancel₀ hb (add_left_cancel (h.trans hz.symm))
    exact frobenius_inj (AdjoinRoot P) p he
  · intro h
    rwa [h]

theorem card_affinePower_prime_divides {p g : ℕ} [Fact p.Prime] [CharP F p]
    {P B : F[X]} [Fact (Irreducible P)] (hPm : P.Monic) (hB : ¬ P ∣ B) (A : F[X]) :
    Nat.card {t : V F g // P ∣ A+B*t.1^p} ≤ (Fintype.card F)^(g-P.natDegree) := by
  obtain ⟨a,ha⟩ := affinePower_has_single_residue hPm hB A (p := p)
  let e : {t : V F g // P ∣ A+B*t.1^p} ≃ {t : V F g // AdjoinRoot.mk P t.1=a} :=
    Equiv.subtypeEquivRight (fun t => ha t.1)
  rw [Nat.card_congr e]
  by_cases hg : P.natDegree ≤ g
  · exact (card_residue_fibre hPm hg a).le
  · have hg' : g ≤ P.natDegree := by omega
    rw [Nat.sub_eq_zero_of_le hg',pow_zero,Finite.card_le_one_iff_subsingleton]
    refine ⟨fun x y => Subtype.ext ((residueProjection_injective_short hPm hg') ?_)⟩
    exact x.2.trans y.2.symm

open scoped Classical in
/-- The cardinality loss normalized by all q^g coefficients, including
the regime g below the prime degree. -/
theorem affinePower_hit_probability {p g : ℕ} [Fact p.Prime] [CharP F p]
    {P B : F[X]} [Fact (Irreducible P)] (hPm : P.Monic) (hB : ¬ P ∣ B) (A : F[X]) :
    (𝔼 t : V F g, if P ∣ A+B*t.1^p then (1:ℝ) else 0) ≤
      ((Fintype.card F : ℝ)^(min g P.natDegree))⁻¹ := by
  classical
  have h := card_affinePower_prime_divides (p := p) (g := g) hPm hB A
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,card_V F g]
  push_cast
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card F : ℝ)^(g-P.natDegree)/(Fintype.card F : ℝ)^g :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (pow_nonneg (by positivity) _)
    _ = _ := by
      have he : (Fintype.card F : ℝ)^g =
          (Fintype.card F : ℝ)^(g-P.natDegree)*(Fintype.card F : ℝ)^(min g P.natDegree) := by
        rw [← pow_add]
        congr 1
        omega
      rw [he]
      field_simp

open scoped Classical in
theorem expect_remove_prime_guards {p g y : ℕ} [Fact p.Prime] [CharP F p]
    (S : Finset F[X]) (A B : F[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ ¬ P ∣ B ∧ y ≤ P.natDegree)
    (f : V F g → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(𝔼 t : V F g, if ∀ P ∈ S, ¬ P ∣ A+B*t.1^p then f t else 0) - 𝔼 t, f t‖ ≤
      (S.card : ℝ)*((Fintype.card F : ℝ)^(min g y))⁻¹ := by
  classical
  rw [← expect_sub_distrib]
  calc
    _ ≤ 𝔼 t : V F g, ‖(if ∀ P ∈ S, ¬ P ∣ A+B*t.1^p then f t else 0) - f t‖ :=
      RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 t : V F g, ∑ P ∈ S, if P ∣ A+B*t.1^p then (1:ℝ) else 0 := by
      apply expect_le_expect
      intro t _
      by_cases h : ∀ P ∈ S, ¬ P ∣ A+B*t.1^p
      · rw [ite_eq_left h,sub_self,norm_zero]
        exact sum_nonneg fun P _ => by split_ifs <;> norm_num
      · push Not at h
        obtain ⟨P,hP,hdvd⟩ := h
        have hn : ¬ ∀ Q ∈ S, ¬ Q ∣ A+B*t.1^p := fun hall => hall P hP hdvd
        rw [ite_eq_right hn,zero_sub,norm_neg]
        have hsum : (1:ℝ) ≤ ∑ Q ∈ S, if Q ∣ A+B*t.1^p then (1:ℝ) else 0 := by
          have hs := Finset.single_le_sum
            (f := fun Q => if Q ∣ A+B*t.1^p then (1:ℝ) else 0)
            (fun Q _ => by split_ifs <;> norm_num) hP
          rwa [ite_eq_left hdvd] at hs
        exact (hf t).trans hsum
    _ = ∑ P ∈ S, 𝔼 t : V F g, if P ∣ A+B*t.1^p then (1:ℝ) else 0 :=
      expect_sum_comm _ _ _
    _ ≤ ∑ P ∈ S, ((Fintype.card F : ℝ)^(min g y))⁻¹ := by
      apply sum_le_sum
      intro P hP
      obtain ⟨hPm,hPi,hB,hd⟩ := hS P hP
      let _ : Fact (Irreducible P) := ⟨hPi⟩
      have hp := affinePower_hit_probability (p := p) (g := g) hPm hB A
      refine hp.trans ?_
      have hq : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hq (min_le_min_left g hd))
    _ = _ := by simp [nsmul_eq_mul]


omit [Fintype F] in
open scoped Classical in
theorem coprime_iff_no_normalized_prime_dvd {J U : F[X]} (hJ : J ≠ 0) :
    IsCoprime J U ↔ ∀ P ∈ (normalizedFactors J).toFinset, ¬ P ∣ U := by
  constructor
  · intro h P hP hPU
    have hP' := (Multiset.mem_toFinset.mp hP)
    exact (irreducible_of_normalized_factor P hP').not_isUnit
      (h.isUnit_of_dvd' (dvd_of_mem_normalizedFactors hP') hPU)
  · intro h
    apply isCoprime_of_irreducible_dvd (fun h0 => hJ h0.1)
    intro P hPi hPJ hPU
    obtain ⟨Q,hQ,hAssoc⟩ := exists_mem_normalizedFactors_of_dvd hJ hPi hPJ
    exact h Q (Multiset.mem_toFinset.mpr hQ) (hAssoc.dvd'.trans hPU)

omit [Fintype F] in
open scoped Classical in
theorem normalized_mark_support_degree_bound {J : F[X]} (hJ : J ≠ 0) (y : ℕ)
    (hrough : ∀ P, P.Monic → Irreducible P → P ∣ J → y ≤ P.natDegree) :
    (normalizedFactors J).toFinset.card*y ≤ J.natDegree := by
  let S := (normalizedFactors J).toFinset
  have hS (P : F[X]) (hP : P ∈ S) : P.Monic ∧ Irreducible P ∧ P ∣ J := by
    have hh := (mem_normalizedFactors_iff' hJ).mp (Multiset.mem_toFinset.mp hP)
    exact ⟨(normalize_eq_self_iff_monic hh.1.ne_zero).mp hh.2.1,hh.1,hh.2.2⟩
  have hb := OddTwin.MarkedWronskianSharedBudget.total_distinct_prime_degree_le_of_dvd (S := S) hJ
    (fun P hP => (hS P hP).1) (fun P hP => (hS P hP).2.1) (fun P hP => (hS P hP).2.2)
  have hle : ∑ P ∈ S, y ≤ ∑ P ∈ S, P.natDegree :=
    sum_le_sum fun P hP => hrough P (hS P hP).1 (hS P hP).2.1 (hS P hP).2.2
  change S.card*y ≤ J.natDegree
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using hle.trans hb

open scoped Classical in
/-- Removing own-mark disjointness has an explicit error against any
bounded signed weight, even when the mark is longer than the t-box. -/
theorem expect_remove_coprime_mark {p g y : ℕ} [Fact p.Prime] [CharP F p]
    {J B : F[X]} (hJ : J ≠ 0) (hJB : IsCoprime J B) (A : F[X])
    (hrough : ∀ P, P.Monic → Irreducible P → P ∣ J → y ≤ P.natDegree)
    (f : V F g → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(𝔼 t : V F g, if IsCoprime J (A+B*t.1^p) then f t else 0) - 𝔼 t, f t‖ ≤
      ((normalizedFactors J).toFinset.card : ℝ)*((Fintype.card F : ℝ)^(min g y))⁻¹ := by
  classical
  simp_rw [coprime_iff_no_normalized_prime_dvd hJ]
  apply expect_remove_prime_guards _ A B ?_ f hf
  intro P hP
  have ic := (mem_normalizedFactors_iff' hJ).mp (Multiset.mem_toFinset.mp hP)
  have hm := (normalize_eq_self_iff_monic ic.1.ne_zero).mp ic.2.1
  exact ⟨hm,ic.1,(coprime_iff_no_normalized_prime_dvd hJ).mp hJB P hP,hrough P hm ic.1 ic.2.2⟩

omit [Fintype F] in
open scoped Classical in
/-- The exact guard in the Möbius sign of a marked product. The
multiplicative sign is unchanged on the retained coprime factors. -/
theorem moebius_mul_eq_marked_guard (J U : F[X]) :
    UniqueFactorizationMonoid.moebius (J*U) =
      if IsCoprime J U then UniqueFactorizationMonoid.moebius J * UniqueFactorizationMonoid.moebius U else 0 := by
  by_cases h : IsCoprime J U
  · rw [ite_eq_left h,h.isRelPrime.moebius_mul]
  · rw [ite_eq_right h]
    exact UniqueFactorizationMonoid.moebius_of_not_squarefree
      (fun hs => h (squarefree_mul_iff.mp hs).1.isCoprime)


section SourceOwnMarkGuards

open OddTwin.MarkedLiteralTwoPeriod (LiteralPair)
open OddTwin.MarkedLiteralTwoPeriod.LiteralPair (U₁eval U₂eval)

variable {n u v : ℕ}

omit [Fintype F] in
theorem coprime_const_nonzero (J : F[X]) (a : F) (ha : a ≠ 0) : IsCoprime J (C a) := by
  refine ⟨0,C a⁻¹,?_⟩
  rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ ha,map_one]

open scoped Classical in
theorem remove_literal_left_own_mark (L : LiteralPair F n u v) (p y : ℕ)
    [Fact p.Prime] [CharP F p] (hG : IsCoprime L.J₁.1 (L.D*L.leftMarks))
    (hrough : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → y ≤ P.natDegree)
    (f : V F (L.length p) → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.1) then f t else 0) -
      𝔼 t, f t‖ ≤
      ((normalizedFactors L.J₁.1).toFinset.card : ℝ)*((Fintype.card F : ℝ)^(min (L.length p) y))⁻¹ := by
  exact expect_remove_coprime_mark (p := p) (g := L.length p) L.J₁.2.1.ne_zero
    ((coprime_const_nonzero L.J₁.1 L.lam L.lam_ne_zero).mul_right hG) L.U₁.1 hrough f hf

open scoped Classical in
theorem remove_literal_right_own_mark (L : LiteralPair F n u v) (p y : ℕ)
    [Fact p.Prime] [CharP F p] (hG : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → y ≤ P.natDegree)
    (f : V F (L.length p) → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(𝔼 t : V F (L.length p), if IsCoprime L.J₂.1 (L.U₂eval p t.1) then f t else 0) -
      𝔼 t, f t‖ ≤
      ((normalizedFactors L.J₂.1).toFinset.card : ℝ)*((Fintype.card F : ℝ)^(min (L.length p) y))⁻¹ := by
  exact expect_remove_coprime_mark (p := p) (g := L.length p) L.J₂.2.1.ne_zero
    ((coprime_const_nonzero L.J₂.1 L.lam L.lam_ne_zero).mul_right hG) L.U₂.1 hrough f hf

open scoped Classical in
theorem remove_literal_two_own_marks (L : LiteralPair F n u v) (p y : ℕ)
    [Fact p.Prime] [CharP F p]
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → y ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → y ≤ P.natDegree)
    (f : V F (L.length p) → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.1) ∧
      IsCoprime L.J₂.1 (L.U₂eval p t.1) then f t else 0) - 𝔼 t, f t‖ ≤
      (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
      ((Fintype.card F : ℝ)^(min (L.length p) y))⁻¹ := by
  classical
  let f₂ (t : V F (L.length p)) := if IsCoprime L.J₂.1 (L.U₂eval p t.1) then f t else 0
  have hf₂ (t : V F (L.length p)) : ‖f₂ t‖ ≤ 1 := by
    unfold f₂
    split_ifs
    · exact hf t
    · rw [norm_zero]; norm_num
  have h₁ := remove_literal_left_own_mark L p y hG₁ hrough₁ f₂ hf₂
  have h₂ := remove_literal_right_own_mark L p y hG₂ hrough₂ f hf
  let A : ℂ := 𝔼 t : V F (L.length p),
    if IsCoprime L.J₁.1 (L.U₁eval p t.1) then f₂ t else 0
  let B : ℂ := 𝔼 t : V F (L.length p), f₂ t
  have hA : A =
      (𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.1) ∧
        IsCoprime L.J₂.1 (L.U₂eval p t.1) then f t else 0) := by
    apply expect_congr rfl
    intro t _
    by_cases h₁' : IsCoprime L.J₁.1 (L.U₁eval p t.1) <;>
      by_cases h₂' : IsCoprime L.J₂.1 (L.U₂eval p t.1) <;> simp [f₂,h₁',h₂']
  rw [← hA, Nat.cast_add,add_mul]
  have htri : ‖A-(𝔼 t, f t)‖ ≤ ‖A-B‖+‖B-(𝔼 t, f t)‖ := by
    rw [show A-(𝔼 t, f t) = (A-B)+(B-(𝔼 t, f t)) by abel]
    exact norm_add_le _ _
  exact htri.trans (add_le_add h₁ h₂)

end SourceOwnMarkGuards

section LiteralYSigns

open OddTwin.MarkedLiteralTwoPeriod (LiteralPair)
open OddTwin.MarkedTwoPeriodPellet (normBoundOne norm_mul_bound_one)
open OddTwin.SameDLocalCompletion (PolyPeriodic)
open OddTwin.MarkedRepairedCompletion (ScaledPowerRow)

variable {n u v : ℕ}

omit [Fintype F] in
/-- Normalized Möbius sign with its true squarefree-zero extension. -/
theorem norm_moebius_le_one (U : F[X]) :
    ‖(UniqueFactorizationMonoid.moebius U : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree U
  · rw [h.moebius_eq,Int.cast_pow,Int.cast_neg,Int.cast_one,norm_pow,norm_neg,norm_one,one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h,Int.cast_zero,norm_zero]
    norm_num

def literalTerm (L : LiteralPair F n u v) (p : ℕ) (f₁ f₂ : F[X] → ℂ)
    (ξ : AddChar (V F (L.length p)) ℂ) (t : V F (L.length p)) : ℂ :=
  f₁ t.1 * (f₂ t.1 * (ξ t * (UniqueFactorizationMonoid.moebius (L.Aeval p t.1)^2 *
    (UniqueFactorizationMonoid.moebius (L.U₁eval p t.1) *
      UniqueFactorizationMonoid.moebius (L.U₂eval p t.1)) : ℤ)))

def physicalYMean (L : LiteralPair F n u v) (p : ℕ) (f₁ f₂ : F[X] → ℂ)
    (ξ : AddChar (V F (L.length p)) ℂ) : ℂ :=
  𝔼 t : V F (L.length p), f₁ t.1 * (f₂ t.1 * (ξ t * (UniqueFactorizationMonoid.moebius (L.Aeval p t.1)^2 *
    (UniqueFactorizationMonoid.moebius (L.J₁.1*L.U₁eval p t.1) *
      UniqueFactorizationMonoid.moebius (L.J₂.1*L.U₂eval p t.1)) : ℤ)))

theorem literalTerm_norm (L : LiteralPair F n u v) (p : ℕ) (f₁ f₂ : F[X] → ℂ)
    (h₁ : normBoundOne f₁) (h₂ : normBoundOne f₂) (ξ : AddChar (V F (L.length p)) ℂ)
    (t : V F (L.length p)) : ‖literalTerm L p f₁ f₂ ξ t‖ ≤ 1 := by
  simp only [literalTerm,Int.cast_mul,Int.cast_pow]
  refine norm_mul_bound_one (h₁ t.1) (norm_mul_bound_one (h₂ t.1)
    (norm_mul_bound_one (ξ.norm_apply t).le (norm_mul_bound_one ?_ ?_)))
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_moebius_le_one _)
  · exact norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)

open scoped Classical in
theorem physicalY_factored_exact (L : LiteralPair F n u v) (p : ℕ) (f₁ f₂ : F[X] → ℂ)
    (ξ : AddChar (V F (L.length p)) ℂ) :
    physicalYMean L p f₁ f₂ ξ =
      ((UniqueFactorizationMonoid.moebius L.J₁.1 : ℂ)*(UniqueFactorizationMonoid.moebius L.J₂.1 : ℂ)) *
      (𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.1) ∧
        IsCoprime L.J₂.1 (L.U₂eval p t.1) then literalTerm L p f₁ f₂ ξ t else 0) := by
  unfold physicalYMean
  rw [mul_expect]
  apply expect_congr rfl
  intro t _
  rw [moebius_mul_eq_marked_guard,moebius_mul_eq_marked_guard]
  by_cases h₁ : IsCoprime L.J₁.1 (L.U₁eval p t.1)
  · by_cases h₂ : IsCoprime L.J₂.1 (L.U₂eval p t.1)
    · simp [h₁,h₂,literalTerm,Int.cast_mul]
      ring
    · simp [h₁,h₂]
  · simp [h₁]

open scoped Classical in
/-- The actual two Y signs, rather than only their stripped signs.
The two high-mark disjointness guards account for the additional,
explicitly normalized sparse loss. -/
theorem physicalY_two_period_surrogate (L : LiteralPair F n u v)
    (p y : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hr : v+2*u ≤ n) (h : L.PelletGuards)
    {P M₁ M₂ : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (hP : ¬ P ∣ L.D*L.leftMarks)
    (hM₁ : ¬ P ∣ M₁) (hM₂ : ¬ P ∣ M₂)
    (hg₁ : M₁.natDegree + P.natDegree ≤ L.length p)
    (hg₂ : M₂.natDegree + P.natDegree ≤ L.length p)
    (hodd : Odd ((L.row₁ p hr h).exponent P))
    (h₀ : ∀ Q ∈ (L.rowA p h).factors, Q ≠ P → Q ∣ M₁ ∨ Q ∣ M₂)
    (h₁ : ∀ Q ∈ (L.row₁ p hr h).factors, Q ≠ P → Q ∣ M₁ ∨ Q ∣ M₂)
    (h₂ : ∀ Q ∈ (L.row₂ p hr h).factors, Q ∣ M₁ ∨ Q ∣ M₂)
    (hG₁ : IsCoprime L.J₁.1 (L.D*L.leftMarks)) (hG₂ : IsCoprime L.J₂.1 (L.D*L.rightMarks))
    (hrough₁ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₁.1 → y ≤ P.natDegree)
    (hrough₂ : ∀ P, P.Monic → Irreducible P → P ∣ L.J₂.1 → y ≤ P.natDegree)
    (f₁ f₂ : F[X] → ℂ) (hf₁ : PolyPeriodic M₁ f₁) (hf₂ : PolyPeriodic M₂ f₂)
    (hb₁ : normBoundOne f₁) (hb₂ : normBoundOne f₂) (ξ : AddChar (V F (L.length p)) ℂ) :
    let q := (Fintype.card F : ℝ)^P.natDegree
    let d := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
      ((Fintype.card F : ℝ)^(min (L.length p) y))⁻¹
    ∃ S : ℂ, ‖S‖^4 ≤ (q-1)/q^2 ∧ ‖physicalYMean L p f₁ f₂ ξ-S‖ ≤ q⁻¹+d := by
  classical
  let f := literalTerm L p f₁ f₂ ξ
  let q := (Fintype.card F : ℝ)^P.natDegree
  let d := (((normalizedFactors L.J₁.1).toFinset.card + (normalizedFactors L.J₂.1).toFinset.card : ℕ) : ℝ) *
    ((Fintype.card F : ℝ)^(min (L.length p) y))⁻¹
  let A := 𝔼 t : V F (L.length p), f t
  let B := 𝔼 t : V F (L.length p), if IsCoprime L.J₁.1 (L.U₁eval p t.1) ∧
    IsCoprime L.J₂.1 (L.U₂eval p t.1) then f t else 0
  let c := (UniqueFactorizationMonoid.moebius L.J₁.1 : ℂ)*(UniqueFactorizationMonoid.moebius L.J₂.1 : ℂ)
  have hc : ‖c‖ ≤ 1 := norm_mul_bound_one (norm_moebius_le_one _) (norm_moebius_le_one _)
  let dec : DecidableEq F[X] := LiteralPair.instDecidableEqPolynomial
  have h₀' : ∀ Q ∈ @Finset.erase _ dec (L.rowA p h).factors P, Q ∣ M₁ ∨ Q ∣ M₂ := by
    intro Q hQ
    obtain ⟨hne,hm⟩ := (@Finset.mem_erase _ dec Q P _).mp hQ
    exact h₀ Q hm hne
  have h₁' : ∀ Q ∈ @Finset.erase _ dec (L.row₁ p hr h).factors P, Q ∣ M₁ ∨ Q ∣ M₂ := by
    intro Q hQ
    obtain ⟨hne,hm⟩ := (@Finset.mem_erase _ dec Q P _).mp hQ
    exact h₁ Q hm hne
  obtain ⟨S,hS,hErr⟩ := L.actual_sameD_two_period_surrogate p hp2 hr h hPm hP hM₁ hM₂ hg₁ hg₂
    hodd h₀' h₁' h₂ f₁ f₂ hf₁ hf₂ hb₁ hb₂ ξ
  change ‖S‖^4 ≤ (q-1)/q^2 at hS
  have hA : A = L.actualMean p f₁ f₂ ξ := rfl
  have hBA : ‖B-A‖ ≤ d :=
    remove_literal_two_own_marks L p y hG₁ hG₂ hrough₁ hrough₂ f (literalTerm_norm L p f₁ f₂ hb₁ hb₂ ξ)
  have hBS : ‖B-S‖ ≤ q⁻¹+d := by
    rw [show B-S=(B-A)+(A-S) by abel]
    have he : ‖A-S‖ ≤ q⁻¹ := by simpa only [hA,q] using hErr
    exact (norm_add_le _ _).trans ((add_le_add hBA he).trans_eq (add_comm d q⁻¹))
  refine ⟨c*S,?_,?_⟩
  · change ‖c*S‖^4 ≤ (q-1)/q^2
    rw [Complex.norm_mul c S]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg S) hc) 4).trans hS
  · change ‖physicalYMean L p f₁ f₂ ξ - c*S‖ ≤ q⁻¹+d
    rw [physicalY_factored_exact]
    change ‖c*B - c*S‖ ≤ q⁻¹+d
    rw [← mul_sub,Complex.norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hBS

end LiteralYSigns


end
end
end OddTwin.MarkedAffineGuardLoss
