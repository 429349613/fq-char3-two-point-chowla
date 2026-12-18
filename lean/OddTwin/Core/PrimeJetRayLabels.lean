module

public import OddTwin.Core.ConditionalSmoothingBox
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

import Mathlib.Tactic

/-! Fixed finite ray labels for monics with simultaneous residue and
top-digit data, before any prime count is used. -/

@[expose] public section

open scoped Polynomial BigOperators Classical
open Polynomial
open OddTwin.ConditionalSmoothingBox

namespace OddTwin.PrimeJetRayLabels

noncomputable section

variable {F : Type*} [Field F]

/-- The polynomial residue ring with its literal modulus. -/
abbrev ResidueRing (I : F[X]) := F[X] ⧸ Ideal.span {I}

def residue (I : F[X]) : F[X] →+* ResidueRing I :=
  Ideal.Quotient.mk (Ideal.span {I})

theorem residue_eq_zero_iff {I x : F[X]} : residue I x=0 ↔ I ∣ x := by
  rw [residue, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem residue_eq_iff {I x y : F[X]} : residue I x=residue I y ↔ I ∣ x-y := by
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]

theorem residue_surjective (I : F[X]) : Function.Surjective (residue I) :=
  Ideal.Quotient.mk_surjective

theorem residue_modByMonic (I x : F[X]) : residue I (x %ₘ I)=residue I x :=
  residue_eq_iff.mpr (dvd_modByMonic_sub x I)

/-- A reduced polynomial residue is a unit exactly in the admissible
bottom classes for prime counting. -/
theorem isUnit_residue_iff {I f : F[X]} : IsUnit (residue I f) ↔ IsCoprime I f := by
  constructor
  · intro hu
    obtain ⟨g,hg⟩ := residue_surjective I (↑hu.unit⁻¹)
    have he : residue I (f*g) = 1 := by
      calc
        _ = (↑hu.unit : ResidueRing I) * ↑(hu.unit⁻¹) := by rw [map_mul,hg,hu.unit_spec]
        _ = _ := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
    have h := (residue_eq_iff (I := I) (x := f*g) (y := 1)).mp (by rw [he,map_one])
    obtain ⟨k,hk⟩ := h
    refine ⟨-k,g,?_⟩
    linear_combination hk
  · rintro ⟨a,b,h⟩
    have hI : residue I I=0 := residue_eq_zero_iff.mpr dvd_rfl
    have he := congrArg (residue I) h
    rw [map_add,map_mul,map_mul,hI,mul_zero,zero_add,map_one,mul_comm] at he
    exact isUnit_iff_exists_inv.mpr ⟨residue I b,he⟩

/-- Constant term descends on the ring at infinity modulo X^(h+1). -/
def topConstant (h : ℕ) : ResidueRing ((X : F[X])^(h+1)) →+* F :=
  Ideal.Quotient.lift _ (evalRingHom 0) fun f hf => by
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hf
    rw [ha]
    change ((X^(h+1)*a : F[X]).eval (0:F)) = 0
    simp

theorem topConstant_residue (h : ℕ) (f : F[X]) :
    topConstant h (residue ((X : F[X])^(h+1)) f) = f.coeff 0 := by
  rw [topConstant,residue,Ideal.Quotient.lift_mk]
  exact (coeff_zero_eq_eval_zero f).symm

/-- The top component is the principal unit subgroup, not the
whole unit group with arbitrary constant term. -/
def TopGroup (F : Type*) [Field F] (h : ℕ) : Subgroup (ResidueRing ((X : F[X])^(h+1)))ˣ :=
  (Units.map (topConstant h).toMonoidHom).ker

abbrev RayGroup (I : F[X]) (h : ℕ) := (ResidueRing I)ˣ × TopGroup F h

def reducedMonics (I : F[X]) : Submonoid F[X] where
  carrier := {f | f.Monic ∧ IsCoprime I f}
  one_mem' := ⟨monic_one,isCoprime_one_right⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1,ha.2.mul_right hb.2⟩

/-- Every monic polynomial has reverse with constant coefficient one,
hence a unit in the finite top quotient. -/
theorem reverse_residue_isUnit {f : F[X]} (hf : f.Monic) (h : ℕ) :
    IsUnit (residue ((X : F[X])^(h+1)) f.reverse) := by
  let T := (X : F[X])^(h+1)
  have hX : X ∣ f.reverse-1 := by
    rw [X_dvd_iff, coeff_sub, coeff_reverse, revAt_zero, coeff_natDegree, hf.leadingCoeff]
    simp
  obtain ⟨a,ha⟩ := hX
  have hnil : IsNilpotent (residue T (f.reverse-1)) := by
    refine ⟨h+1,?_⟩
    rw [← map_pow, ha, mul_pow, residue_eq_zero_iff]
    exact dvd_mul_right _ _
  have h := hnil.isUnit_one_add
  rw [map_sub,map_one,add_sub_cancel] at h
  exact h

def topLabel {f : F[X]} (hf : f.Monic) (h : ℕ) : TopGroup F h :=
  ⟨(reverse_residue_isUnit hf h).unit, by
    change Units.map (topConstant (F := F) h).toMonoidHom (reverse_residue_isUnit hf h).unit = 1
    apply Units.ext
    change topConstant (F := F) h (↑(reverse_residue_isUnit hf h).unit) = 1
    rw [IsUnit.unit_spec,topConstant_residue,coeff_reverse,revAt_zero,coeff_natDegree,hf.leadingCoeff]⟩

@[simp] theorem topLabel_val {f : F[X]} (hf : f.Monic) (h : ℕ) :
    (↑(topLabel hf h).1 : ResidueRing ((X : F[X])^(h+1))) =
      residue ((X : F[X])^(h+1)) f.reverse :=
  IsUnit.unit_spec _

def bottomLabel {I f : F[X]} (h : IsCoprime I f) : (ResidueRing I)ˣ :=
  (isUnit_residue_iff.mpr h).unit

@[simp] theorem bottomLabel_val {I f : F[X]} (h : IsCoprime I f) :
    (↑(bottomLabel h) : ResidueRing I) = residue I f := IsUnit.unit_spec _

/-- Simultaneous multiplicative label for a monic polynomial coprime
to I. The reversed-polynomial truncation is the top component. -/
def rayLabel (I : F[X]) (h : ℕ) : reducedMonics I →* RayGroup I h where
  toFun f := ⟨bottomLabel f.2.2,topLabel f.2.1 h⟩
  map_one' := by
    apply Prod.ext
    · apply Units.ext
      change (↑(bottomLabel (I := I) isCoprime_one_right) : ResidueRing I)=1
      rw [bottomLabel_val,map_one]
    · apply Subtype.ext
      apply Units.ext
      change (↑(topLabel (monic_one : (1 : F[X]).Monic) h).1 :
        ResidueRing ((X : F[X])^(h+1)))=1
      rw [topLabel_val]
      simp [reverse]
  map_mul' f g := by
    apply Prod.ext
    · apply Units.ext
      change (↑(bottomLabel (f.2.2.mul_right g.2.2)) : ResidueRing I) =
        (↑(bottomLabel f.2.2) : ResidueRing I) * ↑(bottomLabel g.2.2)
      rw [bottomLabel_val,bottomLabel_val,bottomLabel_val,map_mul]
    · apply Subtype.ext
      apply Units.ext
      change (↑(topLabel (f.2.1.mul g.2.1) h).1 : ResidueRing ((X : F[X])^(h+1))) =
        (↑(topLabel f.2.1 h).1 : ResidueRing ((X : F[X])^(h+1))) * ↑(topLabel g.2.1 h).1
      rw [topLabel_val,topLabel_val,topLabel_val,reverse_mul_of_domain,map_mul]

/-- Equality in the top quotient exactly fixes the h coefficients
just below the common leading coefficient; there is no extra zero
digit or degree assumption on the bottom residue. -/
theorem reverse_residue_eq_iff_top_box {n h : ℕ} (hhn : h ≤ n) (f g : M F n) :
    residue ((X : F[X])^(h+1)) f.1.reverse = residue ((X : F[X])^(h+1)) g.1.reverse ↔
      f.1-g.1 ∈ V F (n-h) := by
  rw [residue_eq_iff,X_pow_dvd_iff,Polynomial.mem_degreeLT,degree_lt_iff_coeff_zero]
  constructor
  · intro ha i hi
    by_cases hn : i ≤ n
    · have ht : n-i<h+1 := by omega
      have h := ha (n-i) ht
      rwa [coeff_sub,coeff_reverse,coeff_reverse,f.2.2,g.2.2,
        revAt_le (Nat.sub_le n i),Nat.sub_sub_self hn,← coeff_sub] at h
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rw [f.2.2]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [g.2.2]; omega),sub_zero]
  · intro ha i hi
    have hn : i ≤ n := by omega
    rw [coeff_sub,coeff_reverse,coeff_reverse,f.2.2,g.2.2,revAt_le hn,← coeff_sub]
    exact ha (n-i) (by exact_mod_cast (show n-h ≤ n-i by omega))

/-- All combinations of a bottom residue and h top digits occur once
the two prescribed windows fit. -/
theorem exists_monic_with_residues {I b r : F[X]} (hI : I.Monic) {n h : ℕ}
    (hcap : I.natDegree+h ≤ n) (hr : r.natDegree ≤ h) (hr0 : r.coeff 0=1) :
    ∃ f : M F n, residue I f.1=residue I b ∧
      residue ((X : F[X])^(h+1)) f.1.reverse=residue ((X : F[X])^(h+1)) r := by
  have hh : h≤n := by omega
  let A := r.reflect n
  have hAd : A.natDegree ≤ n := (natDegree_reflect_le (p := r)).trans (max_le le_rfl (hr.trans hh))
  have hAc : A.coeff n=1 := by
    change (r.reflect n).coeff n=1
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,hr0]
  have hAd' : A.natDegree=n := le_antisymm hAd (le_natDegree_of_ne_zero (hAc ▸ one_ne_zero))
  have hAm : A.Monic := by rwa [Monic,leadingCoeff,hAd']
  let A₀ : M F n := ⟨A,hAm,hAd'⟩
  let δ := (b-A) %ₘ I
  have hδ : δ ∈ V F (n-h) := Polynomial.mem_degreeLT.mpr
    ((degree_modByMonic_lt _ hI).trans_le (degree_le_natDegree.trans
      (by exact_mod_cast (show I.natDegree ≤ n-h by omega))))
  let B : M F n := ⟨A₀.1+δ, mem_monic_add_box (Nat.sub_le _ _) A₀ hδ⟩
  refine ⟨B,?_,?_⟩
  · apply residue_eq_iff.mpr
    convert dvd_modByMonic_sub (b-A) I using 1
    change A+δ-b=δ-(b-A)
    ring
  · have hV : B.1-A₀.1 ∈ V F (n-h) := by
      change A+δ-A ∈ V F (n-h)
      rwa [add_sub_cancel_left]
    rw [(reverse_residue_eq_iff_top_box hh B A₀).mpr hV]
    change residue _ A.reverse = _
    rw [reverse,hAd',show A = r.reflect n from rfl,reflect_reflect]

/-- Reduced monics of one specified degree. -/
abbrev ReducedAt (I : F[X]) (n : ℕ) := {f : M F n // IsCoprime I f.1}

def labelOfDegree (I : F[X]) (h n : ℕ) (f : ReducedAt I n) : RayGroup I h :=
  rayLabel I h ⟨f.1.1,f.1.2.1,f.2⟩

@[simp] theorem labelOfDegree_bottom (I : F[X]) (h n : ℕ) (f : ReducedAt I n) :
    (↑(labelOfDegree I h n f).1 : ResidueRing I) = residue I f.1.1 :=
  bottomLabel_val f.2

@[simp] theorem labelOfDegree_top (I : F[X]) (h n : ℕ) (f : ReducedAt I n) :
    (↑(labelOfDegree I h n f).2.1 : ResidueRing ((X : F[X])^(h+1))) =
      residue ((X : F[X])^(h+1)) f.1.1.reverse :=
  topLabel_val f.1.2.1 h

theorem labelOfDegree_eq_iff {I : F[X]} {n h : ℕ} (hh : h≤n) (f g : ReducedAt I n) :
    labelOfDegree I h n f=labelOfDegree I h n g ↔
      I ∣ f.1.1-g.1.1 ∧ f.1.1-g.1.1 ∈ V F (n-h) := by
  constructor
  · intro he
    constructor
    · apply residue_eq_iff.mp
      simpa only [labelOfDegree_bottom] using congrArg (fun x : RayGroup I h =>
        (↑x.1 : ResidueRing I)) he
    · apply (reverse_residue_eq_iff_top_box hh f.1 g.1).mp
      simpa only [labelOfDegree_top] using congrArg (fun x : RayGroup I h =>
        (↑x.2.1 : ResidueRing ((X : F[X])^(h+1)))) he
  · rintro ⟨hbot,htop⟩
    apply Prod.ext
    · apply Units.ext
      simpa only [labelOfDegree_bottom] using residue_eq_iff.mpr hbot
    · apply Subtype.ext
      apply Units.ext
      simpa only [labelOfDegree_top] using (reverse_residue_eq_iff_top_box hh f.1 g.1).mpr htop

/-- Every ray label is attained at every degree at which both windows fit. -/
theorem labelOfDegree_surjective {I : F[X]} (hI : I.Monic) {n h : ℕ}
    (hcap : I.natDegree+h≤n) : Function.Surjective (labelOfDegree I h n) := by
  intro a
  let T := (X : F[X])^(h+1)
  have hT : T.Monic := monic_X_pow _
  obtain ⟨b,hb⟩ := residue_surjective I (↑a.1)
  obtain ⟨r',hr'⟩ := residue_surjective T (↑a.2.1)
  let r := r' %ₘ T
  have hr : residue T r=↑a.2.1 := (residue_modByMonic T r').trans hr'
  have hConst : topConstant (F := F) h (↑a.2.1 : ResidueRing T)=1 := by
    have he : Units.map (topConstant (F := F) h).toMonoidHom a.2.1=1 := a.2.2
    exact congrArg Units.val he
  have hrc : r.coeff 0=1 := by rw [← topConstant_residue h r,hr,hConst]
  have hdeg : r.natDegree ≤ h := by
    have hr0 : r≠0 := by intro hz; simp [hz] at hrc
    have hd := degree_modByMonic_lt r' hT
    change r.degree < T.degree at hd
    rw [degree_eq_natDegree hr0, show T.degree = (h+1 : ℕ) from degree_X_pow _] at hd
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hd)
  obtain ⟨f,hfB,hfT⟩ := exists_monic_with_residues hI hcap hdeg hrc
  rw [hb] at hfB
  have hfC : IsCoprime I f.1 := isUnit_residue_iff.mp (hfB ▸ a.1.isUnit)
  refine ⟨⟨f,hfC⟩,?_⟩
  apply Prod.ext
  · apply Units.ext
    simpa only [labelOfDegree_bottom] using hfB
  · apply Subtype.ext
    apply Units.ext
    simpa only [labelOfDegree_top] using hfT.trans hr

/-- The exact cardinality of each simultaneous ray label fibre. -/
theorem card_labelOfDegree_fibre [Fintype F] {I : F[X]} (hI : I.Monic) {n h : ℕ}
    (hcap : I.natDegree+h≤n) (a : RayGroup I h) :
    Nat.card {f : ReducedAt I n // labelOfDegree I h n f=a} =
      (Fintype.card F)^(n-h-I.natDegree) := by
  have hh : h≤n := by omega
  obtain ⟨g,hg⟩ := labelOfDegree_surjective hI hcap a
  let e : {f : ReducedAt I n // labelOfDegree I h n f=a} ≃ Conditioned n g.1 I (n-h) := {
    toFun f := ⟨f.1.1,(labelOfDegree_eq_iff hh f.1 g).mp (f.2.trans hg.symm)⟩
    invFun f := by
      have hEq := residue_eq_iff.mpr f.2.1
      have hc : IsCoprime I f.1.1 := isUnit_residue_iff.mp
        (hEq ▸ (isUnit_residue_iff.mpr g.2))
      let z : ReducedAt I n := ⟨f.1,hc⟩
      exact ⟨z, ((labelOfDegree_eq_iff hh z g).mpr f.2).trans hg⟩
    left_inv f := Subtype.ext (Subtype.ext rfl)
    right_inv f := Subtype.ext rfl }
  rw [Nat.card_congr e, card_conditioned (Nat.sub_le _ _) g.1 I hI.ne_zero]

/-- All quotient elements have a unique bounded monic remainder. -/
def residueEquivBox {I : F[X]} (hI : I.Monic) : V F I.natDegree ≃ ResidueRing I :=
  Equiv.ofBijective (fun f : V F I.natDegree => residue I f.1) ⟨by
    intro x y hxy
    apply Subtype.ext
    have hx : x.1.degree<I.degree := by
      rw [degree_eq_natDegree hI.ne_zero]
      exact Polynomial.mem_degreeLT.mp x.2
    have hy : y.1.degree<I.degree := by
      rw [degree_eq_natDegree hI.ne_zero]
      exact Polynomial.mem_degreeLT.mp y.2
    have h := (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hI).mpr (residue_eq_iff.mp hxy)
    rwa [(modByMonic_eq_self_iff hI).mpr hx,(modByMonic_eq_self_iff hI).mpr hy] at h,
  by
    intro a
    obtain ⟨f,hf⟩ := residue_surjective I a
    refine ⟨⟨f %ₘ I, Polynomial.mem_degreeLT.mpr ?_⟩,(residue_modByMonic I f).trans hf⟩
    rw [← degree_eq_natDegree hI.ne_zero]
    exact degree_modByMonic_lt _ hI⟩

/-- The label group is finite for each fixed pair of cutoffs. -/
@[instance_reducible] def rayGroupFintype [Fintype F] {I : F[X]} (hI : I.Monic) (h : ℕ) :
    Fintype (RayGroup I h) := by
  letI : Fintype (ResidueRing I) := Fintype.ofEquiv _ (residueEquivBox hI)
  letI : Fintype (ResidueRing ((X : F[X])^(h+1))) :=
    Fintype.ofEquiv _ (residueEquivBox (monic_X_pow _))
  letI : Finite ((ResidueRing I)ˣ) :=
    Finite.of_injective (fun u => (↑u : ResidueRing I)) Units.val_injective
  letI : Finite ((ResidueRing ((X : F[X])^(h+1)))ˣ) :=
    Finite.of_injective (fun u => (↑u : ResidueRing ((X : F[X])^(h+1)))) Units.val_injective
  exact Fintype.ofFinite _

/-- Sum of a nontrivial character of a finite group, using only
the permutation by one element on which it is nontrivial. -/
theorem sum_group_character_eq_zero {G A : Type*} [Group G] [Fintype G] [CommRing A] [IsDomain A]
    {χ : G →* A} (hχ : χ≠1) : ∑ a : G, χ a=0 := by
  have h : ∃ a : G, χ a≠1 := by
    by_contra! he
    exact hχ (MonoidHom.ext he)
  obtain ⟨a,ha⟩ := h
  apply eq_zero_of_mul_eq_self_left ha
  rw [Finset.mul_sum]
  simp only [← map_mul]
  change (∑ x, χ ((Equiv.mulLeft a) x)) = ∑ z, χ z
  exact Equiv.sum_comp (Equiv.mulLeft a) (fun z => χ z)

/-- The n-th Euler-series coefficient of a fixed ray character,
summing over all reduced monics of degree n, not only primes. -/
def rayCoefficient [Fintype F] {A : Type*} [CommRing A]
    (I : F[X]) (h : ℕ) (χ : RayGroup I h →* A) (n : ℕ) : A := by
  letI : Fintype (ReducedAt I n) := Fintype.ofFinite _
  exact ∑ f : ReducedAt I n, χ (labelOfDegree I h n f)

/-- Nontrivial ray character coefficients vanish identically once both
CRT and top windows fit. Thus their Euler series is a polynomial;
this is an exact coefficient statement, not prime equidistribution. -/
theorem rayCoefficient_eq_zero [Fintype F] {A : Type*} [CommRing A] [IsDomain A]
    {I : F[X]} (hI : I.Monic) {h n : ℕ} (hcap : I.natDegree+h≤n)
    {χ : RayGroup I h →* A} (hχ : χ≠1) : rayCoefficient I h χ n=0 := by
  let : Fintype (RayGroup I h) := rayGroupFintype hI h
  let : Fintype (ReducedAt I n) := Fintype.ofFinite _
  let e : ReducedAt I n ≃ (Σ a : RayGroup I h, {f : ReducedAt I n // labelOfDegree I h n f=a}) :=
    { toFun := fun f => ⟨labelOfDegree I h n f,f,rfl⟩
      invFun := fun z => z.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨a,f,hf⟩ => by subst a; rfl }
  change (∑ f : ReducedAt I n, χ (labelOfDegree I h n f)) = 0
  calc
    _ = ∑ z : (Σ a : RayGroup I h, {f : ReducedAt I n // labelOfDegree I h n f=a}), χ z.1 :=
      e.sum_comp (fun z => χ z.1)
    _ = ∑ a : RayGroup I h, ∑ _f : {f : ReducedAt I n // labelOfDegree I h n f=a}, χ a := by
      exact Fintype.sum_sigma _
    _ = ∑ a : RayGroup I h, ((Fintype.card F)^(n-h-I.natDegree) : ℕ) • χ a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,card_labelOfDegree_fibre hI hcap a]
    _ = 0 := by rw [← Finset.smul_sum,sum_group_character_eq_zero hχ,smul_zero]

/-- The actual polynomial whose coefficients are the nontrivial ray
Euler-series coefficients. -/
def rayLPolynomial [Fintype F] {A : Type*} [CommRing A] {I : F[X]} {h : ℕ}
    (χ : RayGroup I h →* A) : A[X] :=
  ∑ n ∈ Finset.range (I.natDegree+h), monomial n (rayCoefficient I h χ n)

theorem coeff_rayLPolynomial [Fintype F] {A : Type*} [CommRing A] [IsDomain A]
    {I : F[X]} (hI : I.Monic) {h : ℕ} {χ : RayGroup I h →* A} (hχ : χ≠1) (n : ℕ) :
    (rayLPolynomial χ).coeff n = rayCoefficient I h χ n := by
  classical
  rw [rayLPolynomial,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply]
  by_cases hn : n < I.natDegree+h
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
    · simp
    · intro i _ hi
      exact coeff_monomial_of_ne _ hi.symm
  · rw [rayCoefficient_eq_zero hI (Nat.le_of_not_gt hn) hχ]
    apply Finset.sum_eq_zero
    intro i hi
    have hni : n ≠ i := fun he => hn (he ▸ Finset.mem_range.mp hi)
    exact coeff_monomial_of_ne _ hni

end

end OddTwin.PrimeJetRayLabels
