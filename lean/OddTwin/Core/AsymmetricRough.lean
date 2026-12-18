module

public import OddTwin.Core.Basic
public import OddTwin.Core.MarkScope
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite identities for two independent roughness cutoffs

Only finite source sums, selected supports, and the algebra of exclusion
are asserted here. No bound for the signed affine rows is assumed.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

namespace OddTwin.AsymmetricRough
@[expose] public section
noncomputable section

variable {F : Type*} [Field F]

/-- Distinct normalized prime factors of a nonzero polynomial. -/
def factorSet (f : F[X]) : Finset F[X] := (normalizedFactors f).toFinset

theorem mem_factorSet {f p : F[X]} (hf : f ≠ 0) :
    p ∈ factorSet f ↔ Irreducible p ∧ p.Monic ∧ p ∣ f := by
  exact Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hf)

/-- An actual source degree/roughness condition has this finite prime-factor test. -/
theorem mem_rough_iff_factors {f : F[X]} (n y : ℕ) :
    f ∈ Rough F n y ↔ f ∈ M F n ∧ Squarefree f ∧
      ∀ p ∈ factorSet f, y < p.natDegree := by
  constructor
  · rintro ⟨hm,hs,hr⟩
    refine ⟨hm, hs, fun p hp => ?_⟩
    have h := (mem_factorSet hm.1.ne_zero).mp hp
    exact hr p ⟨h.2.1,h.1⟩ h.2.2
  · rintro ⟨hm,hs,hr⟩
    refine ⟨hm, hs, fun p hp hdiv => ?_⟩
    exact hr p ((mem_factorSet hm.1.ne_zero).mpr ⟨hp.2,hp.1,hdiv⟩)

/-- Complete support of the newly admitted left types when a cutoff is lowered. -/
def hasWindowPrime (lo hi : ℕ) (f : F[X]) : Prop :=
  ∃ p ∈ factorSet f, lo < p.natDegree ∧ p.natDegree ≤ hi

theorem rough_anti {n lo hi : ℕ} (hl : lo ≤ hi) {f : F[X]}
    (h : f ∈ Rough F n hi) : f ∈ Rough F n lo :=
  ⟨h.1,h.2.1,fun p hp hd => hl.trans_lt (h.2.2 p hp hd)⟩

theorem not_rough_iff_window {n lo hi : ℕ} {f : F[X]} (h : f ∈ Rough F n lo) :
    f ∉ Rough F n hi ↔ hasWindowPrime lo hi f := by
  have hh := (mem_rough_iff_factors n lo).mp h
  constructor
  · intro hn
    by_contra hm
    apply hn ((mem_rough_iff_factors n hi).mpr ⟨hh.1,hh.2.1,fun p hp => ?_⟩)
    exact lt_of_not_ge (fun hp' => hm ⟨p,hp,hh.2.2 p hp,hp'⟩)
  · rintro ⟨p,hp,_,hdeg⟩ hhi
    exact (not_lt_of_ge hdeg) (((mem_rough_iff_factors n hi).mp hhi).2.2 p hp)

/-- A newly admitted type has a smallest prime in the deleted degree window. -/
theorem minimum_factor_in_window {n lo hi : ℕ} {f : F[X]}
    (hlo : f ∈ Rough F n lo) (hhi : f ∉ Rough F n hi) :
    ∃ e ∈ factorSet f, (∀ p ∈ factorSet f, e.natDegree ≤ p.natDegree) ∧
      lo < e.natDegree ∧ e.natDegree ≤ hi := by
  obtain ⟨p,hp,_,hp'⟩ := (not_rough_iff_window hlo).mp hhi
  obtain ⟨e,he,hmin⟩ :=
    Finset.exists_min_image (factorSet f) Polynomial.natDegree ⟨p,hp⟩
  exact ⟨e,he,hmin,(mem_rough_iff_factors n lo).mp hlo |>.2.2 e he,
    (hmin p hp).trans hp'⟩

/-- The actual finite pair sum, keeping the squarefree-product condition and
allowing independent left and right cutoffs. Normalization is external. -/
def pairSum [Fintype F] (n yL yR : ℕ) (slope : Fˣ) (h : F[X])
    (w : F[X] → F[X] → ℝ) : ℝ :=
  ∑ A : M F n,
    let X : F[X] := A
    let Y := affine F slope h X
    if X ∈ Rough F n yL ∧ Y ∈ Rough F n yR ∧ Squarefree (X*Y) then w X Y else 0

/-- Lowering only the left cutoff adds exactly the terms supported on the new
prime-degree window; the right roughness indicator does not change. -/
theorem lower_left_cutoff [Fintype F] (n lo hi yR : ℕ) (hl : lo ≤ hi)
    (slope : Fˣ) (h : F[X]) (w : F[X] → F[X] → ℝ) :
    pairSum n lo yR slope h w - pairSum n hi yR slope h w =
      pairSum n lo yR slope h (fun X Y => if hasWindowPrime lo hi X then w X Y else 0) := by
  unfold pairSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  dsimp only
  by_cases hhi : (X : F[X]) ∈ Rough F n hi
  · have hlo := rough_anti hl hhi
    have hw : ¬hasWindowPrime lo hi (X : F[X]) := fun hc =>
      ((not_rough_iff_window hlo).mpr hc) hhi
    simp [hhi,hlo,hw]
  · by_cases hlo : (X : F[X]) ∈ Rough F n lo
    · have hw := (not_rough_iff_window hlo).mp hhi
      simp [hhi,hlo,hw]
    · simp [hhi,hlo]

/-- The elementary absolute-value bound after cutting out the old left rough set.
This is not a cancellation estimate: its right side is an unsigned mass. -/
theorem lower_left_cutoff_abs [Fintype F] (n lo hi yR : ℕ) (hl : lo ≤ hi)
    (slope : Fˣ) (h : F[X]) (w : F[X] → F[X] → ℝ) :
    |pairSum n lo yR slope h w - pairSum n hi yR slope h w| ≤
      pairSum n lo yR slope h (fun X Y => if hasWindowPrime lo hi X then |w X Y| else 0) := by
  rw [lower_left_cutoff n lo hi yR hl]
  unfold pairSum
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => by
      dsimp only
      split
      · split <;> simp_all
      · simp)

/-- A polynomial already dividing the left value divides the affine partner
precisely when it divides the shift. -/
theorem dvd_affine_iff_dvd_shift {X p h : F[X]} (slope : Fˣ) (hp : p ∣ X) :
    p ∣ affine F slope h X ↔ p ∣ h := by
  unfold affine
  have hX := dvd_mul_of_dvd_right hp (C (slope : F))
  constructor
  · intro hY
    simpa only [add_sub_cancel_left] using dvd_sub hY hX
  · intro hh
    exact dvd_add hX hh

/-- A low-degree left prime excluded on the right must be prime to the shift
in the sense that it does not divide the shift. -/
theorem window_prime_not_dvd_shift {n yR : ℕ} {X p h : F[X]} (slope : Fˣ)
    (hX : X ≠ 0) (hp : p ∈ factorSet X) (hd : p.natDegree ≤ yR)
    (hY : affine F slope h X ∈ Rough F n yR) : ¬p ∣ h := by
  intro hh
  have hfac := (mem_factorSet hX).mp hp
  have hdiv := (dvd_affine_iff_dvd_shift slope hfac.2.2).mpr hh
  exact (not_lt_of_ge hd) (hY.2.2 p ⟨hfac.2.1,hfac.1⟩ hdiv)

/-- A real indicator, used only for finite exclusion identities. -/
def bit (P : Prop) : ℝ := if P then 1 else 0

/-- At a prime in the shared part of the sieve the two excluded residues
coincide precisely when that prime divides the shift. -/
theorem shared_event_factor (slope : Fˣ) (h X p : F[X]) :
    (1-bit (p ∣ X))*(1-bit (p ∣ affine F slope h X)) =
      1-bit (p ∣ affine F slope h X)-bit (¬p ∣ h)*bit (p ∣ X) := by
  by_cases hX : p ∣ X
  · have hh := dvd_affine_iff_dvd_shift (h := h) slope hX
    by_cases hp : p ∣ h <;> simp [bit, hX, hp, hh]
  · simp [bit,hX]

/-- An exact one-side exclusion product on a finite set of polynomial moduli. -/
def sieveAvoid (S : Finset F[X]) (X : F[X]) : ℝ :=
  ∏ p ∈ S, (1 - bit (p ∣ X))

/-- Boolean exclusion is exactly its finite inclusion-exclusion expansion. -/
theorem sieve_avoid_inclusion_exclusion (S : Finset F[X]) (X : F[X]) :
    sieveAvoid S X =
      ∑ E ∈ S.powerset, (-1 : ℝ)^E.card * ∏ p ∈ E, bit (p ∣ X) := by
  unfold sieveAvoid
  rw [Finset.prod_sub (fun _ => (1 : ℝ)) (fun p => bit (p ∣ X)) S]
  simp only [prod_const_one, mul_one]

/-- Exact split into a shared two-residue exclusion and a right-only exclusion
for different finite sets of sieve primes. -/
theorem asymmetric_sieve_product {SL SR : Finset F[X]} (hsub : SL ⊆ SR)
    (slope : Fˣ) (h X : F[X]) :
    sieveAvoid SL X * sieveAvoid SR (affine F slope h X) =
      (∏ p ∈ SL, (1-bit (p ∣ affine F slope h X)-bit (¬p ∣ h)*bit (p ∣ X))) *
        ∏ p ∈ SR \ SL, (1-bit (p ∣ affine F slope h X)) := by
  unfold sieveAvoid
  have hy : (∏ p ∈ SR, (1-bit (p ∣ affine F slope h X))) =
      (∏ p ∈ SL, (1-bit (p ∣ affine F slope h X))) *
        ∏ p ∈ SR \ SL, (1-bit (p ∣ affine F slope h X)) := by
    calc
      _ = ∏ p ∈ (SR \ SL) ∪ SL, (1-bit (p ∣ affine F slope h X)) :=
        congrArg (fun S => ∏ p ∈ S, (1-bit (p ∣ affine F slope h X)))
          (Finset.sdiff_union_of_subset hsub).symm
      _ = _ := by rw [Finset.prod_union Finset.sdiff_disjoint, mul_comm]
  rw [hy, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [shared_event_factor]

/-- All the degree-limited monic primes form a finite set, with no
restriction on the degree or derivative of the affine shift. -/
def smallPrimes [Fintype F] (y : ℕ) : Finset F[X] :=
  ((univ : Finset (Σ d : Fin (y+1), M F d.val)).image
    (fun z => z.2.val)).filter Irreducible

theorem mem_smallPrimes [Fintype F] {p : F[X]} {y : ℕ} :
    p ∈ smallPrimes (F := F) y ↔ p.Monic ∧ Irreducible p ∧ p.natDegree ≤ y := by
  constructor
  · intro h
    obtain ⟨hmem, hI⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨d,A⟩,_,rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨A.2.1,hI,by rw [A.2.2]; exact Nat.le_of_lt_succ d.isLt⟩
  · rintro ⟨hM,hI,hD⟩
    let d : Fin (y+1) := ⟨p.natDegree,Nat.lt_succ_of_le hD⟩
    exact Finset.mem_filter.mpr ⟨
      Finset.mem_image.mpr ⟨⟨d,⟨p,hM,rfl⟩⟩,Finset.mem_univ _,rfl⟩,hI⟩

theorem smallPrimes_mono [Fintype F] {lo hi : ℕ} (h : lo ≤ hi) :
    smallPrimes (F := F) lo ⊆ smallPrimes hi := by
  intro p hp
  obtain ⟨hm,hi,hd⟩ := mem_smallPrimes.mp hp
  exact mem_smallPrimes.mpr ⟨hm,hi,hd.trans h⟩

private theorem one_sub_bit_dvd (p X : F[X]) :
    1 - bit (p ∣ X) = if ¬p ∣ X then (1 : ℝ) else 0 := by
  by_cases h : p ∣ X <;> simp [bit,h]

theorem sieve_avoid_indicator (S : Finset F[X]) (f : F[X]) :
    sieveAvoid S f = bit (∀ p ∈ S, ¬p ∣ f) := by
  calc
    _ = ∏ p ∈ S, if ¬p ∣ f then (1 : ℝ) else 0 :=
      Finset.prod_congr rfl (fun p _ => one_sub_bit_dvd p f)
    _ = _ := by
      rw [Finset.prod_ite_zero, prod_const_one]
      unfold bit
      by_cases hp : ∀ p ∈ S, ¬p ∣ f
      · exact (ite_eq_left hp).trans (ite_eq_left hp).symm
      · exact (ite_eq_right hp).trans (ite_eq_right hp).symm

theorem rough_iff_no_smallPrime [Fintype F] (n y : ℕ) (f : F[X]) :
    f ∈ Rough F n y ↔ f ∈ M F n ∧ Squarefree f ∧
      ∀ p ∈ smallPrimes (F := F) y, ¬p ∣ f := by
  constructor
  · rintro ⟨hm,hs,hp⟩
    refine ⟨hm,hs,fun p hm' hdiv => ?_⟩
    have h := mem_smallPrimes.mp hm'
    exact (not_lt_of_ge h.2.2) (hp p ⟨h.1,h.2.1⟩ hdiv)
  · rintro ⟨hm,hs,hp⟩
    refine ⟨hm,hs,fun p hp' hdiv => lt_of_not_ge (fun hdeg => ?_)⟩
    exact hp p (mem_smallPrimes.mpr ⟨hp'.1,hp'.2,hdeg⟩) hdiv

private theorem weighted_if_and (P Q : Prop) (dP dP' : Decidable P)
    (dQ dQ' : Decidable Q) (a : ℝ) :
    @ite ℝ (P ∧ Q) (@instDecidableAnd P Q dP dQ) a 0 =
      a * (@ite ℝ P dP' 1 0 * @ite ℝ Q dQ' 1 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

/-- On the actual squarefree affine-pair sum, the two roughness flags are
exactly the two finite sieve products at their respective cutoff limits. -/
theorem pairSum_eq_sieveProducts [Fintype F] (n yL yR : ℕ) (slope : Fˣ)
    (h : F[X]) (hadm : h ∈ admissibleShift F n slope)
    (w : F[X] → F[X] → ℝ) :
    pairSum n yL yR slope h w =
    ∑ A : M F n,
      let X : F[X] := A
      let Y := affine F slope h X
      (if Squarefree (X*Y) then w X Y else 0) *
        (sieveAvoid (smallPrimes yL) X * sieveAvoid (smallPrimes yR) Y) := by
  unfold pairSum
  refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only
  let X : F[X] := A
  let Y := affine F slope h X
  change (if X ∈ Rough F n yL ∧ Y ∈ Rough F n yR ∧ Squarefree (X*Y) then w X Y else 0) =
    (if Squarefree (X*Y) then w X Y else 0) *
      (sieveAvoid (smallPrimes yL) X * sieveAvoid (smallPrimes yR) Y)
  by_cases hs : Squarefree (X*Y)
  · have hsX : Squarefree X := fun p hp => hs p (dvd_mul_of_dvd_left hp Y)
    have hsY : Squarefree Y := fun p hp => hs p (dvd_mul_of_dvd_right hp X)
    have hmX : X ∈ M F n := A.property
    have hmY : Y ∈ M F n := (affine_mem_M_iff F hadm).mpr hmX
    simp only [rough_iff_no_smallPrime, hsX, hsY, hmX, hmY, hs,
      true_and, and_true, ite_true, sieve_avoid_indicator, bit]
    exact weighted_if_and (∀ p ∈ smallPrimes yL, ¬p ∣ X)
      (∀ p ∈ smallPrimes yR, ¬p ∣ Y) _ _ _ _ (w X Y)
  · simp [hs]

/-- Local fraction surviving a one-sided exclusion. -/
def oneSideFactor [Fintype F] (p : MonicPrime F) : ℝ :=
  1 - (polyNorm F p.val : ℝ)⁻¹

/-- Local fraction for common left/right avoidance: one forbidden class
when the prime divides the shift, two otherwise. -/
def sharedFactor [Fintype F] (h : F[X]) (p : MonicPrime F) : ℝ :=
  1 - (if p.val ∣ h then 1 else 2) * (polyNorm F p.val : ℝ)⁻¹

private theorem norm_gt_one [Fintype F] (p : MonicPrime F) :
    1 < (polyNorm F p.val : ℝ) := by
  have hq : 1 < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rw [polyNorm, ite_eq_right p.property.1.ne_zero, Nat.cast_pow]
  exact hq.trans_le (le_self_pow₀ hq.le p.property.2.natDegree_pos.ne')

theorem sharedFactor_eq_singular [Fintype F] (h : F[X]) (p : MonicPrime F) :
    sharedFactor h p = singularLocalFactor F h p * oneSideFactor p ^ 2 := by
  have hN := norm_gt_one p
  have hN₀ : (polyNorm F p.val : ℝ) ≠ 0 := by linarith
  have hN₁ : (polyNorm F p.val : ℝ) - 1 ≠ 0 := by linarith
  have hv : 1 - (polyNorm F p.val : ℝ)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hN))
  by_cases hp : p.val ∣ h
  · simp only [sharedFactor, singularLocalFactor, oneSideFactor, hp, ite_true, one_mul]
    field_simp
  · simp only [sharedFactor, singularLocalFactor, oneSideFactor, hp, ite_false]
    field_simp; ring

/-- The two-cutoff principal product has the truncated singular product only
over the shared primes, and one separate survival factor per side. This
identity does not by itself estimate any empirical remainder. -/
theorem asymmetric_principal_factorization [Fintype F]
    {L R : Finset (MonicPrime F)} (hsub : L ⊆ R) (h : F[X]) :
    (∏ p ∈ L, sharedFactor h p) * (∏ p ∈ R \ L, oneSideFactor p) =
      (∏ p ∈ L, singularLocalFactor F h p) * (∏ p ∈ L, oneSideFactor p) *
        ∏ p ∈ R, oneSideFactor p := by
  have hR : (∏ p ∈ R, oneSideFactor p) =
      (∏ p ∈ R \ L, oneSideFactor p) * ∏ p ∈ L, oneSideFactor p := by
    calc
      _ = ∏ p ∈ (R \ L) ∪ L, oneSideFactor p :=
        congrArg (fun S => ∏ p ∈ S, oneSideFactor p) (Finset.sdiff_union_of_subset hsub).symm
      _ = _ := Finset.prod_union Finset.sdiff_disjoint
  simp_rw [sharedFactor_eq_singular, Finset.prod_mul_distrib, Finset.prod_pow, hR]
  ring

section Cofactor

/-- Labelled factor degrees, including multiplicities before squarefree restriction. -/
def factorDegreeType (f : F[X]) : Multiset ℕ :=
  (normalizedFactors f).map Polynomial.natDegree

/-- Actual multiplication by a monic prime inserts one degree in the type,
even when another prime of the same degree is already present. -/
theorem factorDegreeType_mul_monicPrime {p A : F[X]} (hp : Irreducible p)
    (hm : p.Monic) (hA : A ≠ 0) :
    factorDegreeType (p*A) = p.natDegree ::ₘ factorDegreeType A := by
  unfold factorDegreeType
  rw [normalizedFactors_mul hp.ne_zero hA, normalizedFactors_irreducible hp,
    (Polynomial.normalize_eq_self_iff_monic hp.ne_zero).mpr hm]
  simp

/-- The signed selected-type remainder with ties, represented by the multiset
powerset (thus repetitions of a degree give distinct subset contributions). -/
def typeRemainder (n : ℕ) (c : ℝ) (t : Multiset ℕ) : ℝ :=
  (t.powerset.map (fun J =>
    let d : ℝ := (J.sum : ℝ)/n
    OddTwin.Mark.lowerWeight d * (-1 : ℝ)^J.card * (1-c-d))).sum

/-- The cofactor weight after splitting equal-minimum ties. In particular it
does not use any coefficient of the actual marked prime p. -/
theorem typeRemainder_cofactor_tie {p A : F[X]} (hp : Irreducible p)
    (hm : p.Monic) (hA : A ≠ 0) (n : ℕ) (c : ℝ) :
    typeRemainder n c (factorDegreeType (p*A)) /
        ((factorDegreeType (p*A)).count p.natDegree : ℝ) =
      typeRemainder n c (p.natDegree ::ₘ factorDegreeType A) /
        ((factorDegreeType A).count p.natDegree + 1 : ℕ) := by
  rw [factorDegreeType_mul_monicPrime hp hm hA, Multiset.count_cons_self]

end Cofactor

section SelectedSieve

open OddTwin.Mark
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem union_complement_reindex (J : Finset α) (g : Finset α → ℝ) :
    (∑ L ∈ (Jᶜ : Finset α).powerset, g L) =
      ∑ W ∈ (univ : Finset (Finset α)).filter (fun W => J ⊆ W), g (W \ J) := by
  apply Finset.sum_nbij' (fun L => J ∪ L) (fun W => W \ J)
  · intro L _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
  · intro W _
    apply Finset.mem_powerset.mpr
    intro a ha
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2
  · intro L hL
    exact Finset.union_sdiff_cancel_left
      (Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hL))
  · intro W hW
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW).2
  · intro L hL
    rw [Finset.union_sdiff_cancel_left
      (Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hL))]

/-- General selected-union reindexing. All sieve labels on the complement
become a selected-subset coefficient on the merged mark. -/
theorem merge_selected_sieve (a : Finset α → Finset α → ℝ) (g : Finset α → ℝ) :
    (∑ J : Finset α, ∑ L ∈ (Jᶜ : Finset α).powerset, a J L * g (J ∪ L)) =
      ∑ W : Finset α, (∑ J ∈ W.powerset, a J (W \ J)) * g W := by
  calc
    _ = ∑ J : Finset α, ∑ W ∈ (univ : Finset (Finset α)).filter (fun W => J ⊆ W),
          a J (W \ J) * g W := by
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [union_complement_reindex J]
      exact Finset.sum_congr rfl (fun W hw => by
        rw [Finset.union_sdiff_of_subset (Finset.mem_filter.mp hw).2])
    _ = ∑ W : Finset α, ∑ J ∈ W.powerset, a J (W \ J) * g W := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun W _ => ?_)
      have hW : W.powerset = (univ : Finset (Finset α)).filter (fun J => J ⊆ W) := by
        ext J
        simp
      rw [hW, Finset.sum_filter]
    _ = _ := by simp_rw [Finset.sum_mul]

private theorem sign_complement_split {J W : Finset α} (h : J ⊆ W) :
    mobiusSign (W \ J) * mobiusSign Wᶜ = mobiusSign Jᶜ := by
  have hcard : (W \ J).card + Wᶜ.card = Jᶜ.card := by
    rw [card_sdiff_of_subset h, card_compl, card_compl]
    have h1 := Finset.card_le_card h
    have h2 := Finset.card_le_univ W
    omega
  simp only [mobiusSign, ← pow_add, hcard]

/-- The exact signed version needed for the extra right-side sieve: after
merging the old mark and the sieve subset, the residual cofactor retains
its Möbius sign, and everything else belongs to the selected union. -/
theorem merge_signed_selected_sieve (a b : Finset α → ℝ) :
    (∑ J : Finset α, ∑ L ∈ (Jᶜ : Finset α).powerset,
      a J * b L * mobiusSign Jᶜ) =
      ∑ W : Finset α, (∑ J ∈ W.powerset, a J * b (W \ J) * mobiusSign (W \ J)) *
        mobiusSign Wᶜ := by
  rw [← merge_selected_sieve (fun J L => a J * b L * mobiusSign L)
    (fun W : Finset α => mobiusSign Wᶜ)]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  refine Finset.sum_congr rfl (fun L hL => ?_)
  have hd := Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hL)
  have hs := sign_complement_split (Finset.subset_union_left : J ⊆ J ∪ L)
  rw [Finset.union_sdiff_cancel_left hd] at hs
  rw [mul_assoc (a J * b L), hs]

/-- Inclusion-exclusion coefficient on a subset of the new degree band.
For a truncated sieve this can instead be any coefficient supported on
short subsets; the merge theorem applies in either case. -/
def exactBandCoeff (B : α → Prop) (L : Finset α) : ℝ :=
  mobiusSign L * ∏ i ∈ L, bit (B i)

theorem exact_band_sieve (B : α → Prop) (S : Finset α) :
    (∑ L ∈ S.powerset, exactBandCoeff B L) = bit (∀ i ∈ S, ¬B i) := by
  calc
    _ = ∏ i ∈ S, (1-bit (B i)) := by
      simpa only [exactBandCoeff, mobiusSign, prod_const_one, mul_one] using
        (Finset.prod_sub (fun _ => (1 : ℝ)) (fun i => bit (B i)) S).symm
    _ = ∏ i ∈ S, if ¬B i then (1 : ℝ) else 0 := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : B i <;> simp [bit,hi]
    _ = _ := by
      rw [Finset.prod_ite_zero, Finset.prod_const_one]
      unfold bit
      by_cases hp : ∀ i ∈ S, ¬B i
      · exact (ite_eq_left hp).trans (ite_eq_left hp).symm
      · exact (ite_eq_right hp).trans (ite_eq_right hp).symm

/-- Exact right reroughing of a signed source mark by a finite band sieve.
The original selected mark has already been tested for that degree band;
the enlargement falls wholly on its complement, with the sign transported
to the complement of the final union. -/
theorem rerough_selected_right (B : α → Prop) (a : Finset α → ℝ)
    (ha : ∀ J, ¬(∀ i ∈ J, ¬B i) → a J = 0) :
    (∑ J : Finset α, a J * mobiusSign Jᶜ) * bit (∀ i, ¬B i) =
      ∑ W : Finset α,
        (∑ J ∈ W.powerset,
          a J * exactBandCoeff B (W \ J) * mobiusSign (W \ J)) * mobiusSign Wᶜ := by
  rw [← merge_signed_selected_sieve a (exactBandCoeff B), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  calc
    _ = a J * mobiusSign Jᶜ * bit (∀ i ∈ Jᶜ, ¬B i) := by
      by_cases hJ : ∀ i ∈ J, ¬B i
      · have hi : (∀ i, ¬B i) ↔ ∀ i ∈ Jᶜ, ¬B i := by
          refine ⟨fun h i _ => h i, fun h i => ?_⟩
          by_cases hj : i ∈ J
          · exact hJ i hj
          · exact h i (Finset.mem_compl.mpr hj)
        simp only [hi]
      · simp only [ha J hJ, zero_mul]
    _ = _ := by
      rw [← exact_band_sieve B Jᶜ, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun L _ => by ring)

def degreeMass (d : α → ℕ) (J : Finset α) : ℕ := ∑ i ∈ J, d i

omit [Fintype α] in
/-- A degree cutoff on the original mark and a degree cap of the sieve
both survive as their sum on the merged mark. The sieve coefficient may
have either sign (including a Bonferroni error expansion). -/
theorem merged_selected_sieve_support (d : α → ℕ) (A B : ℕ)
    (a b : Finset α → ℝ)
    (ha : ∀ J, A < degreeMass d J → a J = 0)
    (hb : ∀ L, B < degreeMass d L → b L = 0)
    (W : Finset α) (hW : A+B < degreeMass d W) :
    (∑ J ∈ W.powerset, a J * b (W \ J) * mobiusSign (W \ J)) = 0 := by
  refine Finset.sum_eq_zero (fun J hJ => ?_)
  have hj := Finset.mem_powerset.mp hJ
  have hdeg : degreeMass d W = degreeMass d J + degreeMass d (W \ J) := by
    unfold degreeMass
    calc
      _ = ∑ i ∈ J ∪ W \ J, d i :=
        congrArg (fun S => ∑ i ∈ S, d i) (Finset.union_sdiff_of_subset hj).symm
      _ = _ := Finset.sum_union Finset.disjoint_sdiff
  by_cases haJ : A < degreeMass d J
  · simp only [ha J haJ, zero_mul]
  · have hbL : B < degreeMass d (W \ J) := by omega
    simp only [hb _ hbL, mul_zero, zero_mul]

end SelectedSieve

end
end
end OddTwin.AsymmetricRough
