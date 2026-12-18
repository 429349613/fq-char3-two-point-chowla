module

public import OddTwin.Certs.EmpiricalCrossDSigned
public import OddTwin.Core.DiagonalPrimeSieveMass
public import OddTwin.Core.SameDLocalCompletion
import Mathlib.Tactic

/-! Uniform coefficient-window shift moments for the genuine fixed-shift
coprime-right rows. The signs and shared shift are retained in the
statistic. The proof gives a sieve incidence majorant, not uniform
cancellation for the individual prescribed shift. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PencilWindow

open Polynomial Finset OddTwin MinimalPrimeStrip MarkEnergy PencilMoment PencilCRT CrossDSigned
open OddTwin.OrthogonalPrimeSieve OddTwin.DiagonalPrimeSieveMass
open scoped BigOperators NNRat Classical

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

/-- Coefficient box for a translated polynomial, with all original
one-copy roughness and its degree retained. -/
def windowRoughIndices (m n y : ℕ) (a : F[X]) : Finset (V F m) :=
  Finset.univ.filter (fun v=>a+v.val∈Rough F n y)

/-- Explicit unremoved diagonal sieve mass lower bound. -/
def windowSieveMass (j : ℕ) : ℝ :=
  (j+1 : ℝ)-((j-1 : ℕ) : ℝ)/(Fintype.card F : ℝ)

theorem half_le_window_sieve_mass (j : ℕ) :
    (j+1 : ℝ)/2 ≤ windowSieveMass F j := by
  have hq : (2 : ℝ)≤Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α:=F))
  have hj : (((j-1 : ℕ) : ℝ))≤ (j : ℝ)+1 := by
    exact_mod_cast (by omega : j-1≤j+1)
  have hc : ((j-1 : ℕ) : ℝ)/(Fintype.card F : ℝ) ≤ (j+1 : ℝ)/2 :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hq).trans
      (div_le_div_of_nonneg_right hj (by norm_num))
  unfold windowSieveMass
  linarith

private theorem window_sieve_mass_pos (j : ℕ) : 0<windowSieveMass F j :=
  (by positivity : 0 < (j+1 : ℝ)/2).trans_le (half_le_window_sieve_mass F j)

/-- Ordinary CRT gives exact divisibility frequency in any translate,
including translates dependent on the two original right rows. -/
theorem window_affine_divisibility_expect
    (m : ℕ) (L a : F[X]) (hL : L.Monic) (hm : L.natDegree≤m) :
    (𝔼 v : V F m, if L∣a+v.val then (1:ℝ) else 0) =
      1/(Fintype.card F : ℝ)^L.natDegree := by
  have he (v : V F m) :
      L∣a+v.val ↔ AdjoinRoot.mk L v.val=AdjoinRoot.mk L (-a) := by
    rw [AdjoinRoot.mk_eq_mk,sub_neg_eq_add,add_comm a]
  have hc : Nat.card {v : V F m // L∣a+v.val} =
      (Fintype.card F)^(m-L.natDegree) := by
    rw [← OddTwin.SameDLocalCompletion.card_residue_fibre hL hm (AdjoinRoot.mk L (-a))]
    exact Nat.card_congr (Equiv.subtypeEquivRight he)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
  rw [Fintype.expect_eq_sum_div_card,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    mul_one,hc,OddTwin.card_V,Nat.cast_pow,Nat.cast_pow]
  have hq : (Fintype.card F : ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (Fintype.card F : ℝ)^m =
      (Fintype.card F : ℝ)^(m-L.natDegree)*(Fintype.card F : ℝ)^L.natDegree := by
    rw [←pow_add,Nat.sub_add_cancel hm]
  rw [heq]
  field_simp [hq]

/-- The existing optimal finite sieve applies to the rough event,
not just to prime detection. Only two selected squarefree moduli of
combined degree at most m are completed. This bound is uniform in a. -/
theorem window_rough_expect_le (m n y j : ℕ) (a : F[X]) (hjy : j≤y) (hm : j+j≤m) :
    (𝔼 v : V F m, if a+v.val∈Rough F n y then (1:ℝ) else 0) ≤
      1/windowSieveMass F j := by
  let T := eligibleSubsets j (∅ : Finset F[X])
  let q : ℝ := Fintype.card F
  let p (P : MonicPrime F) := 1/q^P.val.natDegree
  let e (P : MonicPrime F) (x : V F m) : ℝ := if P.val∣a+x.val then 1 else 0
  let s (x : V F m) := a+x.val∈Rough F n y
  have hq : 1<q := by
    dsimp [q]
    exact_mod_cast (Fintype.one_lt_card (α:=F))
  have hq0 : 0<q := zero_lt_one.trans hq
  have hp0 (P : MonicPrime F) : 0<p P := one_div_pos.mpr (pow_pos hq0 _)
  have hp1 (P : MonicPrime F) : p P<1 := by
    apply (div_lt_iff₀ (pow_pos hq0 _)).2
    simpa only [one_mul] using one_lt_pow₀ hq P.2.2.natDegree_pos.ne'
  have hT : ∅∈T := mem_eligibleSubsets.2 ⟨Finset.empty_subset _,by simp⟩
  have hBit (P : MonicPrime F) (x : V F m) : e P x=0 ∨ e P x=1 := by
    by_cases h : P.val∣a+x.val <;> simp [e,h]
  have hon (R : Finset (MonicPrime F)) (hR : R∈T) (P : MonicPrime F) (hP : P∈R)
      (x : V F m) (hx : s x) : e P x=0 := by
    apply ite_eq_right
    intro hp
    have hdeg := (mem_eligiblePrimes.1 ((mem_eligibleSubsets.1 hR).1 hP)).1
    exact (not_lt_of_ge (hdeg.trans hjy)) (hx.2.2 P.val P.2 hp)
  have hhits (R S : Finset (MonicPrime F)) (hR : R∈T) (hS : S∈T)
      (J : Finset (MonicPrime F)) (hJ : J⊆R∪S) :
      (𝔼 x : V F m,∏ P∈J,e P x)=∏ P∈J,p P := by
    let L := ∏ P∈J,P.val
    have hLm : L.Monic := monic_prod_of_monic _ _ (fun P _=>P.2.1)
    have hd : L.natDegree=∑ P∈J,P.val.natDegree :=
      natDegree_prod_of_monic _ _ (fun P _=>P.2.1)
    have hcap : L.natDegree≤m := by
      rw [hd]
      refine (Finset.sum_le_sum_of_subset hJ).trans ?_
      have hu := Finset.sum_union_inter (s₁:=R) (s₂:=S) (f:=fun P=>P.val.natDegree)
      have hr := (mem_eligibleSubsets.1 hR).2
      have hs := (mem_eligibleSubsets.1 hS).2
      omega
    have hI (x : V F m) : (∏ P∈J,e P x) = if L∣a+x.val then (1:ℝ) else 0 := by
      by_cases h : L∣a+x.val
      · rw [ite_eq_left h,prod_eq_one]
        intro P hP
        exact ite_eq_left ((primeSubset_prod_dvd_iff J (a+x.val)).1 h P hP)
      · rw [ite_eq_right h]
        have hP : ¬∀ P∈J,P.val∣a+x.val :=
          fun hx=>h ((primeSubset_prod_dvd_iff J (a+x.val)).2 hx)
        push Not at hP
        obtain ⟨P,hPJ,hP⟩ := hP
        exact Finset.prod_eq_zero hPJ (ite_eq_right hP)
    calc
      _ = 𝔼 x : V F m, if L∣a+x.val then (1:ℝ) else 0 := expect_congr rfl (fun x _=>hI x)
      _ = 1/q^L.natDegree := window_affine_divisibility_expect F m L a hLm hcap
      _ = _ := by simp only [p,Finset.prod_div_distrib,Finset.prod_const_one,
          Finset.prod_pow_eq_pow_sum,hd]
  have h := centered_prime_expect_le T e p s hT hp0 hp1 hBit hon
    (fun R hR S hS J hJ => hhits R S hR hS J hJ)
  have he (P : MonicPrime F) : p P/(1-p P)=1/(q^P.val.natDegree-1) := by
    have hd := (sub_pos.mpr (one_lt_pow₀ hq P.2.2.natDegree_pos.ne')).ne'
    dsimp only [p]
    field_simp [hd,(pow_pos hq0 _).ne']
  have hdiag : windowSieveMass F j≤diagonalMass j (∅ : Finset F[X]) := by
    simpa [windowSieveMass,removalPenalty,removedEligible] using
      (diagonalMass_ge_explicit (F:=F) j (∅ : Finset F[X]))
  have hb : (𝔼 v : V F m, if a+v.val∈Rough F n y then (1:ℝ) else 0) ≤
      1/diagonalMass j (∅ : Finset F[X]) := by
    simpa only [s,he,T,q,diagonalMass] using h
  exact hb.trans (one_div_le_one_div_of_le (window_sieve_mass_pos F j) hdiag)

/-- Exact finite raw-card upper bound on any translated short
coefficient window, with the explicit linear sieve denominator. -/
theorem window_rough_card_le (m n y j : ℕ) (a : F[X]) (hjy : j≤y) (hm : j+j≤m) :
    ((windowRoughIndices F m n y a).card : ℝ) ≤ (Fintype.card F : ℝ)^m/windowSieveMass F j := by
  have h := window_rough_expect_le F m n y j a hjy hm
  rw [Fintype.expect_eq_sum_div_card,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      mul_one,OddTwin.card_V,Nat.cast_pow] at h
  exact ((div_le_iff₀ (pow_pos (Nat.cast_pos.2 Fintype.card_pos) m)).1 h).trans_eq (by ring)

section WindowRows

/-- Actual pairs indexed by the shared shift offset, retaining the
coprime condition and both full supplied source supports. -/
def windowCoprimeRows (m n d₁ d₂ y : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) :
    Finset (V F m × ActualPencilPair F n d₁ d₂ y) :=
  Finset.univ.filter (fun z => z.2∈coprimeAtShift F n d₁ d₂ y slope S₁ S₂ (a+z.1.val))

abbrev RightLabels (n d₁ d₂ y : ℕ) :=
  (Rough F (n-d₁) y × Rough F d₁ y) × (Rough F (n-d₂) y × Rough F d₂ y)

omit [Fintype F] in
private theorem profiled_shift_fields (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (z : ActualPencilPair F n d₁ d₂ y)
    (hz : z∈coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h) :
    z.1∈S₁ ∧ z.2∈S₂ ∧
      rowShift F n d₁ y slope z.1=h ∧ rowShift F n d₂ y slope z.2=h := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hz).1
  exact ⟨(Finset.mem_filter.1 h₁).1,(Finset.mem_filter.1 h₂).1,
    (Finset.mem_filter.1 h₁).2,(Finset.mem_filter.1 h₂).2⟩

omit [Fintype F] in
private theorem left_row_in_translated_window (m n d y : ℕ) (a : F[X]) (slope : Fˣ)
    (v : V F m) (z : PencilRow F n d y) (hz : rowShift F n d y slope z=a+v.val) :
    z.1.val =
      C (↑slope⁻¹ : F)*(z.2.2.val*z.2.1.val-a)+ (-(↑slope⁻¹ : F)) • v.val := by
  let c : F := ↑slope⁻¹
  have hmul : C c*C (slope:F)=1 := by
    rw [←map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,Polynomial.C_1]
  have he : z.2.2.val*z.2.1.val-C (slope:F)*z.1.val=a+v.val := hz
  have hx : z.2.2.val*z.2.1.val-a-v.val=C (slope:F)*z.1.val := by
    linear_combination he
  change z.1.val=C c*(z.2.2.val*z.2.1.val-a)+(-c) • v.val
  rw [Polynomial.smul_eq_C_mul,map_neg]
  calc
    _ = (C c*C (slope:F))*z.1.val := by rw [hmul,one_mul]
    _ = C c*(z.2.2.val*z.2.1.val-a-v.val) := by rw [hx,mul_assoc]
    _ = _ := by ring

/-- At fixed four right labels in a window the first X determines
the shift offset, and the common shift determines the second X.
The exact bound pays one rough-density factor in that very window. -/
theorem window_coprime_right_fibre_card
    (m n d₁ d₂ y j : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (hjy : j≤y) (hm : j+j≤m) (R : RightLabels F n d₁ d₂ y) :
    (((windowCoprimeRows F m n d₁ d₂ y a slope S₁ S₂).filter
      (fun z=>(z.2.1.2,z.2.2.2)=R)).card : ℝ) ≤
      (Fintype.card F : ℝ)^m/windowSieveMass F j := by
  let P := (windowCoprimeRows F m n d₁ d₂ y a slope S₁ S₂).filter
    (fun z=>(z.2.1.2,z.2.2.2)=R)
  let c : F := -(↑slope⁻¹)
  let A := C (↑slope⁻¹ : F)*(R.1.2.val*R.1.1.val-a)
  let T := windowRoughIndices F m n y A
  have hp (z : P) :
      (z.val.2.1.2,z.val.2.2.2)=R ∧
      z.val.2.1∈S₁ ∧ z.val.2.2∈S₂ ∧
        rowShift F n d₁ y slope z.val.2.1=a+z.val.1.val ∧
        rowShift F n d₂ y slope z.val.2.2=a+z.val.1.val := by
    refine ⟨(Finset.mem_filter.1 z.2).2,?_⟩
    exact profiled_shift_fields F n d₁ d₂ y slope S₁ S₂ _ z.val.2
      (Finset.mem_filter.1 (Finset.mem_filter.1 z.2).1).2
  let f (z : P) : ↥T :=
    ⟨c • z.val.1,by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
      have hx := left_row_in_translated_window F m n d₁ y a slope z.val.1 z.val.2.1
        (hp z).2.2.2.1
      have hR : z.val.2.1.2=R.1 := congrArg (fun r : RightLabels F n d₁ d₂ y => r.1) (hp z).1
      rw [hR] at hx
      change z.val.2.1.1.val=A+(c • z.val.1 : V F m).val at hx
      rw [←hx]
      exact z.val.2.1.1.2⟩
  have hinj : Function.Injective f := by
    intro z z' he
    have hs : c • z.val.1.val=c • z'.val.1.val := congrArg (fun w : ↥T=>w.val.val) he
    rw [Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul] at hs
    have hc : c≠0 := neg_ne_zero.mpr (slope⁻¹).ne_zero
    have hv : z.val.1=z'.val.1 := Subtype.ext (mul_left_cancel₀ (C_ne_zero.mpr hc) hs)
    have hR : (z.val.2.1.2,z.val.2.2.2)=(z'.val.2.1.2,z'.val.2.2.2) :=
      (hp z).1.trans (hp z').1.symm
    obtain ⟨hR₁,hR₂⟩ := Prod.mk.inj hR
    have hz'₁ := (hp z').2.2.2.1
    have hz'₂ := (hp z').2.2.2.2
    rw [←hv] at hz'₁ hz'₂
    exact Subtype.ext (Prod.ext hv (Prod.ext
      (fixed_shift_distinct_by_right F n d₁ y slope _ (hp z).2.2.2.1 hz'₁ hR₁)
      (fixed_shift_distinct_by_right F n d₂ y slope _ (hp z).2.2.2.2 hz'₂ hR₂)))
  have hcard := Fintype.card_le_of_injective f hinj
  have he : P.card≤T.card := by simpa only [Fintype.card_coe] using hcard
  exact (Nat.cast_le.mpr he).trans (window_rough_card_le F m n y j A hjy hm)

/-- Exact cardinal majorant for a mixed fixed-degree pair in an
arbitrarily translated short shift window. The saving is present
at window scale, rather than a full-box bound divided by q^m. -/
theorem window_coprime_rows_card
    (m n d₁ d₂ y j : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (hjy : j≤y) (hm : j+j≤m) :
    ((windowCoprimeRows F m n d₁ d₂ y a slope S₁ S₂).card : ℝ) ≤
      (Fintype.card (RightLabels F n d₁ d₂ y) : ℝ) *
        ((Fintype.card F : ℝ)^m/windowSieveMass F j) := by
  let P := windowCoprimeRows F m n d₁ d₂ y a slope S₁ S₂
  let f (z : V F m × ActualPencilPair F n d₁ d₂ y) : RightLabels F n d₁ d₂ y :=
    (z.2.1.2,z.2.2.2)
  have hp : P.card=∑ D : RightLabels F n d₁ d₂ y,(P.filter (fun z=>f z=D)).card :=
    Finset.card_eq_sum_card_fiberwise (fun z _=>Finset.mem_univ (f z))
  rw [show (windowCoprimeRows F m n d₁ d₂ y a slope S₁ S₂).card=P.card from rfl,hp,Nat.cast_sum]
  calc
    _ ≤ ∑ _D : RightLabels F n d₁ d₂ y,(Fintype.card F : ℝ)^m/windowSieveMass F j := by
      exact Finset.sum_le_sum (fun D _=>window_coprime_right_fibre_card F m n d₁ d₂ y j a slope
        S₁ S₂ hjy hm D)
    _ = _ := by simp [nsmul_eq_mul]

/-- The right boxes contribute four rough factors. -/
theorem right_labels_card_rough_bound (n d₁ d₂ y : ℕ)
    (hd₁ : y<d₁) (hd₂ : y<d₂) (hn₁ : y<n-d₁) (hn₂ : y<n-d₂) :
    (Fintype.card (RightLabels F n d₁ d₂ y) : ℝ) ≤
      (Fintype.card F : ℝ)^(2*n)/(y+1 : ℝ)^4 := by
  let q : ℝ := Fintype.card F
  let Y : ℝ := y+1
  have hq : 0<q := Nat.cast_pos.2 Fintype.card_pos
  have hY : 0<Y := by dsimp [Y]; positivity
  have hcount (d : ℕ) (hd : y<d) : (Fintype.card (Rough F d y) : ℝ)≤q^d/Y := by
    have h := (div_le_iff₀ (pow_pos hq d)).1 (RoughBudget.rough_mass_le_inv_cutoff F d y hd)
    simpa only [q,Y,one_div,one_mul,mul_comm,div_eq_mul_inv] using h
  change (Fintype.card (RightLabels F n d₁ d₂ y) : ℝ)≤q^(2*n)/Y^4
  simp only [RightLabels,Fintype.card_prod,Nat.cast_mul]
  calc
    _ ≤ (q^(n-d₁)/Y*(q^d₁/Y))*(q^(n-d₂)/Y*(q^d₂/Y)) := by
      gcongr
      · exact hcount (n-d₁) hn₁
      · exact hcount d₁ hd₁
      · exact hcount (n-d₂) hn₂
      · exact hcount d₂ hd₂
    _ = _ := by
      have he : (q^(n-d₁)*q^d₁)*(q^(n-d₂)*q^d₂)=q^(2*n) := by
        rw [←pow_add,←pow_add,←pow_add]
        congr 1
        omega
      calc
        _ = ((q^(n-d₁)*q^d₁)*(q^(n-d₂)*q^d₂))/Y^4 := by field_simp [hY.ne']
        _ = _ := by rw [he]


/-- Exact finite identity, also for signed and shift-dependent
weights. It does not pass to an independent additive shift. -/
theorem window_coprime_signed_sum_exact {R : Type*} [AddCommMonoid R]
    (m n d₁ d₂ y : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (g : V F m → ActualPencilPair F n d₁ d₂ y→R) :
    ∑ v : V F m, ∑ z ∈ coprimeAtShift F n d₁ d₂ y slope S₁ S₂ (a+v.val),g v z =
      ∑ v ∈ windowCoprimeRows F m n d₁ d₂ y a slope S₁ S₂,g v.1 v.2 := by
  let U : Finset (V F m) := Finset.univ
  let V' : Finset (ActualPencilPair F n d₁ d₂ y) := Finset.univ
  have hUV : U ×ˢ V' = (Finset.univ : Finset (V F m × ActualPencilPair F n d₁ d₂ y)) := by
    ext z
    simp [U,V']
  unfold windowCoprimeRows
  rw [Finset.sum_filter,←hUV,Finset.sum_product]
  refine Finset.sum_congr rfl (fun v _=>?_)
  let A := coprimeAtShift F n d₁ d₂ y slope S₁ S₂ (a+v.val)
  have hA : V'.filter (fun z=>z∈A)=A := by ext z; simp [V']
  change (∑ z∈A,g v z) = ∑ z∈V',if z∈A then g v z else 0
  rw [←Finset.sum_filter,hA]

theorem window_coprime_card_as_sum
    (m n d₁ d₂ y : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) :
    (∑ v : V F m, (coprimeAtShift F n d₁ d₂ y slope S₁ S₂ (a+v.val)).card) =
      (windowCoprimeRows F m n d₁ d₂ y a slope S₁ S₂).card := by
  simp only [Finset.card_eq_sum_ones]
  exact window_coprime_signed_sum_exact F m n d₁ d₂ y a slope S₁ S₂ (fun _ _=>(1:ℕ))

/-- Both empirical normalizations and the actual signed weights in
the coprime-right covariance are retained at a given h. -/
def normalizedWindowCoprime (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (h : F[X]) (g : ActualPencilPair F n d₁ d₂ y→ℝ) : ℝ :=
  ((n : ℝ)^2/((Fintype.card F : ℝ)^n*singularSeries F h))^2 *
    ∑ z ∈ coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h,g z

/-- Window-relative bound for the mean *absolute* normalized signed
covariance, with arbitrary true retained pair coefficients. Only
averaged estimates are asserted: even a translated window containing
the particular shift does not bound that shift uniformly. -/
theorem normalized_window_coprime_average_abs
    (m n d₁ d₂ y j : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (g : ActualPencilPair F n d₁ d₂ y→ℝ) (B : ℝ)
    (hB : 0≤B) (hg : ∀ z, z.1∈S₁ → z.2∈S₂ → |g z|≤B)
    (hS : S₁⊆actualRoughRows F n d₁ y slope) (hq : 2<Fintype.card F)
    (hd₁ : y<d₁) (hd₂ : y<d₂) (hn₁ : y<n-d₁) (hn₂ : y<n-d₂)
    (hjy : j≤y) (hm : j+j≤m) :
    (∑ v : V F m, |normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂ (a+v.val) g|)/
        (Fintype.card F : ℝ)^m ≤
      B*(n : ℝ)^4/((singularSeries F 1)^2*(y+1 : ℝ)^4*windowSieveMass F j) := by
  let q : ℝ := Fintype.card F
  let C := singularSeries F 1
  let A := (n : ℝ)^2/(q^n*C)
  let G := windowSieveMass F j
  let Y : ℝ := y+1
  let T (h : F[X]) := coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h
  let P := windowCoprimeRows F m n d₁ d₂ y a slope S₁ S₂
  have hq₀ : 0<q := Nat.cast_pos.2 Fintype.card_pos
  have hC : 0<C := singularSeries_pos F hq one_ne_zero
  have hG : 0<G := window_sieve_mass_pos F j
  have hY : 0<Y := by dsimp [Y]; positivity
  have hn (h : F[X]) :
      |normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂ h g| ≤ A^2*B*(T h).card := by
    by_cases hh : h=0
    · have he : T h=∅ := Finset.eq_empty_iff_forall_notMem.2 (by
        intro z hz
        have hs := profiled_shift_fields F n d₁ d₂ y slope S₁ S₂ h z hz
        exact (Finset.mem_filter.1 (hS hs.1)).2.1 (hs.2.2.1.trans hh))
      change |((n : ℝ)^2/(q^n*singularSeries F h))^2 * ∑ z∈T h,g z|≤_
      simp [he]
    · have hsc : C≤singularSeries F h := singularSeries_one_le F hq hh
      have hsp : 0<singularSeries F h := singularSeries_pos F hq hh
      have hA : (n : ℝ)^2/(q^n*singularSeries F h) ≤ A :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (pow_pos hq₀ _) hC)
          (mul_le_mul_of_nonneg_left hsc (pow_nonneg hq₀.le _))
      have hs : |∑ z∈T h,g z|≤B*(T h).card := by
        calc
          _ ≤ ∑ z∈T h,|g z| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _z∈T h,B := by
            apply Finset.sum_le_sum
            intro z hz
            have he := profiled_shift_fields F n d₁ d₂ y slope S₁ S₂ h z hz
            exact hg z he.1 he.2.1
          _ = _ := by simp [nsmul_eq_mul,mul_comm]
      change |((n : ℝ)^2/(q^n*singularSeries F h))^2 * ∑ z∈T h,g z|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) hs (abs_nonneg _) (sq_nonneg _)
  have hcard : (P.card : ℝ) ≤ q^(2*n)/Y^4*(q^m/G) := by
    refine (window_coprime_rows_card F m n d₁ d₂ y j a slope S₁ S₂ hjy hm).trans ?_
    exact mul_le_mul_of_nonneg_right
      (right_labels_card_rough_bound F n d₁ d₂ y hd₁ hd₂ hn₁ hn₂)
      (div_nonneg (pow_nonneg hq₀.le _) hG.le)
  have hsum : (∑ v : V F m,(T (a+v.val)).card : ℝ)=P.card := by
    exact_mod_cast window_coprime_card_as_sum F m n d₁ d₂ y a slope S₁ S₂
  change (∑ v : V F m, |normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂ (a+v.val) g|)/q^m ≤
    B*(n : ℝ)^4/(C^2*Y^4*G)
  calc
    _ ≤ (∑ v : V F m,A^2*B*(T (a+v.val)).card)/q^m :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _=>hn (a+v.val))) (pow_nonneg hq₀.le _)
    _ = A^2*B*(P.card : ℝ)/q^m := by rw [←Finset.mul_sum,hsum]
    _ ≤ A^2*B*(q^(2*n)/Y^4*(q^m/G))/q^m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (mul_nonneg (sq_nonneg _) hB))
        (pow_nonneg hq₀.le _)
    _ = _ := by
      have he : q^(2*n)=(q^n)^2 := by rw [←pow_mul,Nat.mul_comm]
      unfold A
      rw [he]
      field_simp [hq₀.ne',hC.ne',hY.ne',hG.ne']

/-- A convenient rate in any window with j of linear size. At fixed
kappa,rho this is O(1/n) for one specified original degree pair.
The corresponding averaging theorem must not be used pointwise. -/
theorem normalized_window_coprime_average_kappa
    (m n d₁ d₂ y j : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (g : ActualPencilPair F n d₁ d₂ y→ℝ) (B κ ρ : ℝ)
    (hB : 0≤B) (hg : ∀ z, z.1∈S₁ → z.2∈S₂ → |g z|≤B)
    (hS : S₁⊆actualRoughRows F n d₁ y slope) (hq : 2<Fintype.card F)
    (hd₁ : y<d₁) (hd₂ : y<d₂) (hn₁ : y<n-d₁) (hn₂ : y<n-d₂)
    (hjy : j≤y) (hm : j+j≤m) (hκ : 0<κ) (hρ : 0<ρ)
    (hy : κ*(n : ℝ)≤y+1) (hj : ρ*(n : ℝ)≤j+1) :
    (∑ v : V F m, |normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂ (a+v.val) g|)/
        (Fintype.card F : ℝ)^m ≤
      2*B/((singularSeries F 1)^2*κ^4*ρ*(n : ℝ)) := by
  let C := singularSeries F 1
  have hC : 0<C := singularSeries_pos F hq one_ne_zero
  have hn : 0<(n : ℝ) := by exact_mod_cast (by omega : 0<n)
  have hj' : ρ*(n : ℝ)/2 ≤ windowSieveMass F j :=
    (div_le_div_of_nonneg_right hj (by norm_num)).trans (half_le_window_sieve_mass F j)
  calc
    _ ≤ B*(n : ℝ)^4/(C^2*(y+1 : ℝ)^4*windowSieveMass F j) :=
      normalized_window_coprime_average_abs F m n d₁ d₂ y j a slope S₁ S₂ g B hB hg hS hq
        hd₁ hd₂ hn₁ hn₂ hjy hm
    _ ≤ B*(n : ℝ)^4/(C^2*(κ*(n : ℝ))^4*(ρ*(n : ℝ)/2)) := by
      have hh : 0 < C^2*(κ*(n : ℝ))^4*(ρ*(n : ℝ)/2) := by positivity
      refine div_le_div_of_nonneg_left (by positivity) hh ?_
      gcongr
    _ = _ := by
      change _ = 2*B/(C^2*κ^4*ρ*(n : ℝ))
      rw [mul_pow]
      field_simp [hC.ne',hκ.ne',hρ.ne',hn.ne']


/-- The strongest uniform single-coordinate consequence of this L¹
average alone has the full q^m loss. This is not a pointwise
cancellation theorem. -/
theorem normalized_window_coprime_individual_loss
    (m n d₁ d₂ y j : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (g : ActualPencilPair F n d₁ d₂ y→ℝ) (B : ℝ)
    (hB : 0≤B) (hg : ∀ z,z.1∈S₁→z.2∈S₂→|g z|≤B)
    (hS : S₁⊆actualRoughRows F n d₁ y slope) (hq : 2<Fintype.card F)
    (hd₁ : y<d₁) (hd₂ : y<d₂) (hn₁ : y<n-d₁) (hn₂ : y<n-d₂)
    (hjy : j≤y) (hm : j+j≤m) (v : V F m) :
    |normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂ (a+v.val) g| ≤
      (Fintype.card F : ℝ)^m *
        (B*(n : ℝ)^4/((singularSeries F 1)^2*(y+1 : ℝ)^4*windowSieveMass F j)) := by
  have h := normalized_window_coprime_average_abs F m n d₁ d₂ y j a slope S₁ S₂ g B
    hB hg hS hq hd₁ hd₂ hn₁ hn₂ hjy hm
  refine (Finset.single_le_sum (fun k _=>abs_nonneg
    (normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂ (a+k.val) g))
      (Finset.mem_univ v)).trans ?_
  have hp : 0<(Fintype.card F : ℝ)^m := pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
  simpa only [mul_comm] using (div_le_iff₀ hp).1 h

/-- Actual squared normalized empirical mass at one mark degree,
averaged over any translate of V_m. The former shared-right
exponential error is restored pointwise before the window average. -/
theorem actual_pencil_window_mean_square
    (m n d y j : ℕ) (a : F[X]) (slope : Fˣ) (S : Finset (PencilRow F n d y))
    (w : PencilRow F n d y→ℝ) (B : ℝ) (hB : 0≤B) (hw : ∀ z∈S,|w z|≤B)
    (hS : S⊆actualRoughRows F n d y slope) (hq : 2<Fintype.card F)
    (hd : y<d) (hn : y<n-d) (hjy : j≤y) (hm : j+j≤m) :
    (∑ v : V F m,(normalizedPencilSigned F n d y slope S w (a+v.val))^2)/
        (Fintype.card F : ℝ)^m ≤
      B^2*(n : ℝ)^4/((singularSeries F 1)^2*(y+1 : ℝ)^4*windowSieveMass F j) +
      B^2*(n : ℝ)^5/((singularSeries F 1)^2*(Fintype.card F : ℝ)^(y+1)) := by
  let g (z : ActualPencilPair F n d d y) := w z.1*w z.2
  let f (v : V F m) := normalizedPencilSigned F n d y slope S w (a+v.val)
  let C (v : V F m) := normalizedWindowCoprime F n d d y slope S S (a+v.val) g
  let q : ℝ := Fintype.card F
  let err : ℝ := B^2*(n : ℝ)^5/((singularSeries F 1)^2*q^(y+1))
  have hqp : 0<q := Nat.cast_pos.2 Fintype.card_pos
  have hgi (z : ActualPencilPair F n d d y) (h₁ : z.1∈S) (h₂ : z.2∈S) :
      |g z|≤B^2 := by
    change |w z.1*w z.2|≤B^2
    rw [abs_mul,pow_two]
    exact mul_le_mul (hw _ h₁) (hw _ h₂) (abs_nonneg _) hB
  have hg := normalized_window_coprime_average_abs F m n d d y j a slope S S g (B^2)
    (sq_nonneg _) hgi hS hq hd hd hn hn hjy hm
  have hp (v : V F m) : (f v)^2≤|C v|+err := by
    let h := a+v.val
    by_cases h0 : h=0
    · have he : S.filter (fun z=>rowShift F n d y slope z=h)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro z hz
        obtain ⟨hz',hh⟩ := Finset.mem_filter.1 hz
        exact (Finset.mem_filter.1 (hS hz')).2.1 (hh.trans h0)
      change (normalizedPencilSigned F n d y slope S w h)^2≤_
      unfold normalizedPencilSigned pencilSignedSum
      rw [he,Finset.sum_empty,mul_zero,zero_pow (by decide : (2:ℕ)≠0)]
      exact add_nonneg (abs_nonneg _) (by dsimp [err]; positivity)
    · have he := normalized_fixed_shift_coprime_reduction F n d d y slope S S h w w B B
        hB hB hw hw hn hn h0 hq
      have h' : |(f v)^2-C v|≤err := by
        simp only [f,C,g,normalizedWindowCoprime,err,pow_two,q,h] at he ⊢
        exact he
      have ht := le_abs_self ((f v)^2-C v)
      have ht₂ := le_abs_self (C v)
      linarith only [h',ht,ht₂]
  change (∑ v : V F m,(f v)^2)/q^m ≤ _
  calc
    _ ≤ (∑ v : V F m, (|C v|+err))/q^m :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _=>hp v)) (pow_nonneg hqp.le _)
    _ = (∑ v : V F m,|C v|)/q^m+err := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,OddTwin.card_V,
        Nat.cast_pow,add_div]
      change (∑ v : V F m,|C v|)/q^m+(q^m*err)/q^m = (∑ v : V F m,|C v|)/q^m+err
      field_simp [hqp.ne']
    _ ≤ _ := add_le_add hg (le_refl err)


end WindowRows

end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PencilWindow
