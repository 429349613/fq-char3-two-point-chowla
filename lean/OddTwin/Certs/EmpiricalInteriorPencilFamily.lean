module

public import OddTwin.Certs.EmpiricalPencilWindowFourier
public import OddTwin.Core.DoubleEmptyUnsharedPrime
import Mathlib.Tactic

/-! Interior degree family of genuine selected positive signed rows.
The collision and Fourier statements concern this exact subfamily
or selected fixed-anchor subblocks, never the whole discrepancy. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorPencilFamily

open Finset Polynomial OddTwin MarkEnergy MinimalPrimeStrip PencilMoment PencilCRT CrossDSigned
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.SignedFourierProjection PencilWindowFourier
open scoped BigOperators NNRat Classical

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

/-- Mark and complement degrees for an interior point of the universal
residual triangle. The four prime-degree slots are pairwise distinct. -/
abbrev N (k : ℕ) := 50*k
abbrev d (k : ℕ) := 19*k
abbrev e (k : ℕ) := 20*k
abbrev dC (k : ℕ) := 31*k
abbrev eC (k : ℕ) := 30*k

abbrev PrimeSlot (a : ℕ) := ↥(primesAtDegree (F:=F) a)
abbrev Inputs (k : ℕ) :=
  (PrimeSlot F (e k) × PrimeSlot F (eC k)) × (PrimeSlot F (d k) × PrimeSlot F (dC k))

omit [Fintype F] in
/-- Exact normalized mark masses, in the interior of the universal
residual triangle and outside the four-row breach. -/
theorem interior_coordinates (k : ℕ) (hk : 0<k) :
    let u := (d k:ℝ)/(N k:ℝ)
    let v := (e k:ℝ)/(N k:ℝ)
    1/3<u ∧ u<v ∧ v<4*u-1 ∧ 5*v+2*u<3 ∧
      14*u+8*v<9 ∧ u+6*v<3 ∧ u<1/2 ∧ v<1/2 := by
  have hk' : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have he₁ : (d k:ℝ)/(N k:ℝ)=19/50 := by
    unfold d N
    push_cast
    field_simp [hk']
  have he₂ : (e k:ℝ)/(N k:ℝ)=2/5 := by
    unfold e N
    push_cast
    field_simp [hk']
    ring
  dsimp only
  rw [he₁,he₂]
  norm_num

private theorem slot_spec {a : ℕ} (p : PrimeSlot F a) :
    p.val.Monic ∧ p.val.natDegree=a ∧ Irreducible p.val :=
  mem_primesAtDegree_iff.1 p.2

omit [Fintype F] in
private theorem unequal_degree_prime_coprime {P Q : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hne : P.natDegree≠Q.natDegree) : IsCoprime P Q := by
  apply hPi.coprime_iff_not_dvd.2
  intro h
  have he := eq_of_monic_of_associated hPm hQm ((hPi.dvd_irreducible_iff_associated hQi).1 h)
  exact hne (congrArg natDegree he)

private theorem slot_coprime {a b : ℕ} (p : PrimeSlot F a) (q : PrimeSlot F b)
    (hab : a≠b) : IsCoprime p.val q.val := by
  have hp := slot_spec F p
  have hq := slot_spec F q
  exact unequal_degree_prime_coprime F hp.1 hp.2.2 hq.1 hq.2.2 (by rw [hp.2.1,hq.2.1]; exact hab)

theorem slot_rough {a y : ℕ} (p : PrimeSlot F a) (ha : y<a) :
    p.val∈Rough F a y := by
  have hp := slot_spec F p
  refine ⟨⟨hp.1,hp.2.1⟩,hp.2.2.squarefree,?_⟩
  intro q hq hdiv
  have he := eq_of_monic_of_associated hq.1 hp.1 ((hq.2.dvd_irreducible_iff_associated hp.2.2).1 hdiv)
  rwa [he,hp.2.1]

private theorem rough_slot_product {a b y : ℕ} (p : PrimeSlot F a) (q : PrimeSlot F b)
    (ha : y<a) (hb : y<b) (hab : a≠b) :
    p.val*q.val∈Rough F (a+b) y := by
  have hp := slot_rough F p ha
  have hq := slot_rough F q hb
  have hic := slot_coprime F p q hab
  refine ⟨⟨hp.1.1.mul hq.1.1,?_⟩,squarefree_mul_iff.2
    ⟨isRelPrime_iff_isCoprime.2 hic,hp.2.1,hq.2.1⟩,?_⟩
  · rw [hp.1.1.natDegree_mul hq.1.1,hp.1.2,hq.1.2]
  · intro l hl hld
    rcases hl.2.prime.dvd_mul.1 hld with h | h
    · exact hp.2.2 l hl h
    · exact hq.2.2 l hl h

def Xpoly (k : ℕ) (z : Inputs F k) := z.1.1.val*z.1.2.val
def Ypoly (k : ℕ) (z : Inputs F k) := z.2.1.val*z.2.2.val

theorem input_X_rough (k y : ℕ) (hk : 0<k) (hy : y<d k) (z : Inputs F k) :
    Xpoly F k z∈Rough F (N k) y := by
  have h := rough_slot_product F z.1.1 z.1.2 (y:=y)
    (by dsimp [e,d] at *; omega) (by dsimp [eC,d] at *; omega)
    (by dsimp [e,eC]; omega)
  simpa only [Xpoly,N,e,eC,←Nat.add_mul] using h

theorem input_Y_rough (k y : ℕ) (hk : 0<k) (hy : y<d k) (z : Inputs F k) :
    Ypoly F k z∈Rough F (N k) y := by
  have h := rough_slot_product F z.2.1 z.2.2 (y:=y)
    hy (by dsimp [d,dC] at *; omega) (by dsimp [d,dC]; omega)
  simpa only [Ypoly,N,d,dC,←Nat.add_mul] using h

theorem input_product_cross_squarefree (k y : ℕ) (hk : 0<k) (hy : y<d k) (z : Inputs F k) :
    Squarefree (Xpoly F k z*Ypoly F k z) := by
  have h₁ := (slot_coprime F z.1.1 z.2.1 (by dsimp [e,d]; omega)).mul_right
    (slot_coprime F z.1.1 z.2.2 (by dsimp [e,dC]; omega))
  have h₂ := (slot_coprime F z.1.2 z.2.1 (by dsimp [eC,d]; omega)).mul_right
    (slot_coprime F z.1.2 z.2.2 (by dsimp [eC,dC]; omega))
  have hc : IsCoprime (Xpoly F k z) (Ypoly F k z) := h₁.mul_left h₂
  exact squarefree_mul_iff.2 ⟨isRelPrime_iff_isCoprime.2 hc,
    (input_X_rough F k y hk hy z).2.1,(input_Y_rough F k y hk hy z).2.1⟩

theorem input_distinct_affine_sides (k : ℕ) (hk : 0<k) (z : Inputs F k) :
    Xpoly F k z≠Ypoly F k z := by
  intro he
  have hP : z.1.1.val ∣ Xpoly F k z := dvd_mul_right _ _
  rw [he] at hP
  have hp := slot_spec F z.1.1
  rcases hp.2.2.prime.dvd_mul.1 hP with hl | hr
  · exact hp.2.2.not_isUnit ((slot_coprime F z.1.1 z.2.1 (by dsimp [e,d]; omega)).isUnit_of_dvd hl)
  · exact hp.2.2.not_isUnit ((slot_coprime F z.1.1 z.2.2 (by dsimp [e,dC]; omega)).isUnit_of_dvd hr)

/-- There is no zero shift: the two degree types are different.
The affine slope used in this family is 1. -/
def inputShift (k : ℕ) (hk : 0<k) (z : Inputs F k) : V F (N k) := by
  have hX := (input_X_rough F k 0 hk (by dsimp [d]; omega) z).1
  have hY := (input_Y_rough F k 0 hk (by dsimp [d]; omega) z).1
  refine ⟨Ypoly F k z-Xpoly F k z,?_⟩
  have hx := (mem_M_iff_sub_X_pow_mem_V F).1 hX
  have hy := (mem_M_iff_sub_X_pow_mem_V F).1 hY
  convert (V F (N k)).sub_mem hy hx using 1; ring

theorem input_shift_nonzero (k : ℕ) (hk : 0<k) (z : Inputs F k) :
    inputShift F k hk z≠0 := by
  intro h
  have he : Ypoly F k z-Xpoly F k z=0 := congrArg (fun a : V F (N k)=>a.val) h
  exact input_distinct_affine_sides F k hk z (sub_eq_zero.1 he).symm

/-- The input tuple is a genuine affine row with the original right
mark, and a genuine squarefree cross-condition. -/
def inputRow (k y : ℕ) (hk : 0<k) (hy : y<d k) (z : Inputs F k) :
    PencilRow F (N k) (d k) y := by
  let D : Rough F (dC k) y :=
    ⟨z.2.2.val,slot_rough F z.2.2 (by dsimp [d,dC] at *; omega)⟩
  have he : dC k=N k-d k := by dsimp [N,d,dC]; omega
  exact (⟨Xpoly F k z,input_X_rough F k y hk hy z⟩,he ▸ D,⟨z.2.1.val,slot_rough F z.2.1 hy⟩)

omit [Fintype F] in
private theorem rough_cast_val {a b y : ℕ} (h : a=b) (x : Rough F a y) :
    (h ▸ x : Rough F b y).val=x.val := by
  subst b
  rfl

private theorem input_row_D (k y : ℕ) (hk : 0<k) (hy : y<d k) (z : Inputs F k) :
    (inputRow F k y hk hy z).2.1.val=z.2.2.val := by
  unfold inputRow
  exact rough_cast_val F _ _


theorem input_row_shift (k y : ℕ) (hk : 0<k) (hy : y<d k) (z : Inputs F k) :
    rowShift F (N k) (d k) y 1 (inputRow F k y hk hy z)=(inputShift F k hk z).val := by
  unfold rowShift pencilShift
  rw [input_row_D,Units.val_one,Polynomial.C_1,one_mul]
  rfl

theorem input_row_actual (k y : ℕ) (hk : 0<k) (hy : y<d k) (z : Inputs F k) :
    inputRow F k y hk hy z∈actualRoughRows F (N k) (d k) y 1 := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_,?_⟩
  · rw [input_row_shift]
    intro h
    exact input_shift_nonzero F k hk z (Subtype.ext h)
  · rw [input_row_D]
    exact input_product_cross_squarefree F k y hk hy z

private theorem left_product_injective {a b : ℕ} (hne : a≠b) :
    Function.Injective (fun z : PrimeSlot F a × PrimeSlot F b=>z.1.val*z.2.val) := by
  intro x z he
  change x.1.val*x.2.val=z.1.val*z.2.val at he
  have hx₁ := slot_spec F x.1
  have hz₁ := slot_spec F z.1
  have hz₂ := slot_spec F z.2
  have hp : x.1.val ∣ z.1.val*z.2.val := by rw [←he]; exact dvd_mul_right _ _
  have hdiv : x.1.val∣z.1.val := by
    rcases hx₁.2.2.prime.dvd_mul.1 hp with h | h
    · exact h
    · exact False.elim (hx₁.2.2.not_isUnit ((slot_coprime F x.1 z.2 hne).isUnit_of_dvd h))
  have hl := eq_of_monic_of_associated hx₁.1 hz₁.1
    ((hx₁.2.2.dvd_irreducible_iff_associated hz₁.2.2).1 hdiv)
  rw [hl] at he
  exact Prod.ext (Subtype.ext hl) (Subtype.ext (mul_left_cancel₀ hz₁.1.ne_zero he))

/-- Inputs do not overcount actual rows: the shorter left prime is
uniquely recovered from the left polynomial, and both right factors
are literally in the row. -/
theorem input_row_injective (k y : ℕ) (hk : 0<k) (hy : y<d k) :
    Function.Injective (inputRow F k y hk hy) := by
  intro z z' he
  have hX : Xpoly F k z=Xpoly F k z' :=
    congrArg (fun a : PencilRow F (N k) (d k) y=>a.1.val) he
  have hD := congrArg (fun a : PencilRow F (N k) (d k) y=>a.2.1.val) he
  rw [input_row_D,input_row_D] at hD
  have hJ : z.2.1.val=z'.2.1.val :=
    congrArg (fun a : PencilRow F (N k) (d k) y=>a.2.2.val) he
  have ha : e k≠eC k := by dsimp [e,eC]; omega
  exact Prod.ext (left_product_injective F ha hX) (Prod.ext (Subtype.ext hJ) (Subtype.ext hD))

omit [Fintype F] in
/-- The two retained original marked factors are the only
degree-e and degree-d monic divisors in these source types.
The resulting joint sign is positive, through two negative
actual complementary Möbius signs. -/
private theorem marked_divisor_two_primes
    (P Q J : F[X]) (hpM : P.Monic) (hpI : Irreducible P)
    (hqM : Q.Monic) (hqI : Irreducible Q) (hdeg : P.natDegree<Q.natDegree)
    (hjM : J.Monic) (hJ : J.natDegree=P.natDegree) (hdiv : J∣P*Q) :
    J=P := by
  have hNu : ¬ IsUnit J := by
    intro hu
    have hz := natDegree_eq_zero_of_isUnit hu
    exact hpI.natDegree_pos.ne' (hJ.symm.trans hz)
  obtain ⟨T,htM,htI,htJ⟩ := J.exists_monic_irreducible_factor hNu
  rcases htI.prime.dvd_mul.1 (htJ.trans hdiv) with hTP | hTQ
  · have hTP' := eq_of_monic_of_associated htM hpM ((htI.dvd_irreducible_iff_associated hpI).1 hTP)
    rw [hTP'] at htJ
    exact eq_of_monic_of_dvd_of_natDegree_le hpM hjM htJ hJ.le
  · have hTQ' := eq_of_monic_of_associated htM hqM ((htI.dvd_irreducible_iff_associated hqI).1 hTQ)
    have hh := natDegree_le_of_dvd htJ hjM.ne_zero
    rw [hTQ',hJ] at hh
    exact False.elim (hdeg.not_ge hh)

/-- Source degree mark, in its divisor form; this family has no
half-degree ties. -/
def familyDegreeMark (n a : ℕ) (P : F[X]) : ℝ :=
  ∑ J : M F a, if J.val∣P then (a:ℝ)/n*(moebius F (P /ₘ J.val):ℝ) else 0

private theorem two_prime_short_mark_value {a b n : ℕ} (h : a<b)
    (P : PrimeSlot F a) (Q : PrimeSlot F b) :
    familyDegreeMark F n a (P.val*Q.val)=-(a:ℝ)/n := by
  have hp := slot_spec F P
  have hq := slot_spec F Q
  let J : M F a := ⟨P.val,hp.1,hp.2.1⟩
  rw [familyDegreeMark,Finset.sum_eq_single_of_mem J (Finset.mem_univ _)]
  · have hd : J.val∣P.val*Q.val := dvd_mul_right _ _
    rw [ite_eq_left hd]
    change (a:ℝ)/n*(moebius F (P.val*Q.val /ₘ P.val):ℝ)=_
    rw [mul_divByMonic_cancel_left _ hp.1]
    have hM : moebius F Q.val=-1 := hq.2.2.moebius_eq
    rw [hM]
    push_cast
    ring
  · intro J' _ hne
    apply ite_eq_right
    intro hdiv
    have he := marked_divisor_two_primes F P.val Q.val J'.val hp.1 hp.2.2 hq.1 hq.2.2
      (by rwa [hp.2.1,hq.2.1]) J'.2.1 (J'.2.2.trans hp.2.1.symm) hdiv
    exact hne (Subtype.ext he)

theorem interior_original_marks_joint_sign (k : ℕ) (hk : 0<k) (z : Inputs F k) :
    familyDegreeMark F (N k) (e k) (Xpoly F k z) *
      familyDegreeMark F (N k) (d k) (Ypoly F k z)=(19/125 : ℝ) := by
  rw [Xpoly,Ypoly,two_prime_short_mark_value F (by dsimp [e,eC]; omega),
    two_prime_short_mark_value F (by dsimp [d,dC]; omega)]
  have hk' : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  unfold d e N
  push_cast
  field_simp [hk']
  ring

section Counting

/-- The total selected number of genuine inputs is exactly the
four-prime product, with no overcount of original rows. -/
theorem interior_input_card (k : ℕ) :
    Fintype.card (Inputs F k) =
      ((primesAtDegree (F:=F) (e k)).card*(primesAtDegree (F:=F) (eC k)).card)*
      ((primesAtDegree (F:=F) (d k)).card*(primesAtDegree (F:=F) (dC k)).card) := by
  simp only [Inputs,PrimeSlot,Fintype.card_prod,Fintype.card_coe]

/-- Elementary prime counts alone force many inputs. In particular
there are more than q^(n+d) of these genuine rows. -/
theorem interior_input_card_ge_twice (k : ℕ) (hk : 0<k) :
    2*(Fintype.card F)^(N k+d k) ≤ Fintype.card (Inputs F k) := by
  let q := Fintype.card F
  let T := Fintype.card (Inputs F k)
  let W := (e k*eC k)*(d k*dC k)
  have hϵ : 3≤e k := by dsimp [e]; omega
  have hϵC : 3≤eC k := by dsimp [eC]; omega
  have hδ : 3≤d k := by dsimp [d]; omega
  have hδC : 3≤dC k := by dsimp [dC]; omega
  have hs : q^(2*N k)≤16*W*T := by
    calc
      _ = (q^(e k)*q^(eC k))*(q^(d k)*q^(dC k)) := by
        rw [←pow_add,←pow_add,←pow_add]
        congr 1
        dsimp [N,e,eC,d,dC]
        omega
      _ ≤ (2*((primesAtDegree (F:=F) (e k)).card*e k)*
          (2*((primesAtDegree (F:=F) (eC k)).card*eC k))) *
          (2*((primesAtDegree (F:=F) (d k)).card*d k)*
          (2*((primesAtDegree (F:=F) (dC k)).card*dC k))) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (prime_count_ge_half_power hϵ) (prime_count_ge_half_power hϵC))
          (Nat.mul_le_mul (prime_count_ge_half_power hδ) (prime_count_ge_half_power hδC))
      _ = _ := by dsimp only [T]; rw [interior_input_card]; unfold W; ring
  have hq : 2≤q := Fintype.one_lt_card
  have hW₀ : 0<W := by
    dsimp [W,e,eC,d,dC]
    positivity
  have hw : 32*W≤q^(dC k) := by
    calc
      _ = (11308800:ℕ)*k^4 := by unfold W; dsimp [e,eC,d,dC]; ring
      _ ≤ 2^24*(2^k)^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left k.lt_two_pow_self.le 4)
      _ = 2^(24+4*k) := by rw [←pow_mul,←pow_add,Nat.mul_comm k 4]
      _ ≤ 2^(dC k) := Nat.pow_le_pow_right (by decide) (by dsimp [dC]; omega)
      _ ≤ q^(dC k) := Nat.pow_le_pow_left hq _
  have hbig : (16*W)*(2*q^(N k+d k))≤(16*W)*T := by
    calc
      _ = (32*W)*q^(N k+d k) := by ring
      _ ≤ q^(dC k)*q^(N k+d k) := Nat.mul_le_mul_right _ hw
      _ = q^(2*N k) := by rw [←pow_add]; congr 1; dsimp [N,d,dC]; omega
      _ ≤ _ := hs
  exact Nat.le_of_mul_le_mul_left hbig (by positivity)

private theorem input_right_reconstruction (k y : ℕ) (hk : 0<k) (hy : y<d k)
    (z z' : Inputs F k) (hh : inputShift F k hk z=inputShift F k hk z')
    (hD : z.2.2.val=z'.2.2.val) (hJ : z.2.1.val=z'.2.1.val) : z=z' := by
  have h₁ := input_row_shift F k y hk hy z
  have h₂ := input_row_shift F k y hk hy z'
  have hsame := h₂.trans ((congrArg (fun v : V F (N k)=>v.val) hh).symm.trans h₁.symm)
  have hXe : (inputRow F k y hk hy z).2=(inputRow F k y hk hy z').2 := by
    apply Prod.ext
    · apply Subtype.ext
      rw [input_row_D,input_row_D,hD]
    · exact Subtype.ext hJ
  exact input_row_injective F k y hk hy (fixed_shift_distinct_by_right F (N k) (d k) y 1
    (rowShift F (N k) (d k) y 1 (inputRow F k y hk hy z)) rfl hsame hXe)

/-- Pigeonhole in h and the original monic right mark: some nonzero
shift comes from two distinct right primes, at every n=50k. -/
theorem interior_collision_distinct_right (k y : ℕ) (hk : 0<k) (hy : y<d k) :
    ∃ z z' : Inputs F k,inputShift F k hk z=inputShift F k hk z' ∧ z.2.2.val≠z'.2.2.val := by
  by_contra h
  let f (z : Inputs F k) : V F (N k) × M F (d k) :=
    (inputShift F k hk z,⟨z.2.1.val,(slot_spec F z.2.1).1,(slot_spec F z.2.1).2.1⟩)
  have hinj : Function.Injective f := by
    intro z z' he
    have hshift : inputShift F k hk z=inputShift F k hk z' :=
      congrArg (fun t : V F (N k) × M F (d k)=>t.1) he
    have hJ : z.2.1.val=z'.2.1.val :=
      congrArg (fun t : V F (N k) × M F (d k)=>t.2.val) he
    have hD : z.2.2.val=z'.2.2.val := by
      by_contra hn
      exact h ⟨z,z',hshift,hn⟩
    exact input_right_reconstruction F k y hk hy z z' hshift hD hJ
  have hcard := Fintype.card_le_of_injective f hinj
  have htarget : Fintype.card (V F (N k) × M F (d k))=(Fintype.card F)^(N k+d k) := by
    rw [Fintype.card_prod,OddTwin.card_V,OddTwin.card_M,←pow_add]
  rw [htarget] at hcard
  have hbig := interior_input_card_ge_twice F k hk
  have hp : 0<(Fintype.card F)^(N k+d k) := pow_pos Fintype.card_pos _
  omega

end Counting

section ExactSource

/-- The family is the finite image of the original four prime slots,
with injectivity already proved. -/
def selectedInteriorRows (k y : ℕ) (hk : 0<k) (hy : y<d k) :
    Finset (PencilRow F (N k) (d k) y) :=
  Finset.univ.image (inputRow F k y hk hy)

def interiorInputFibre (k : ℕ) (hk : 0<k) (h : V F (N k)) : Finset (Inputs F k) :=
  Finset.univ.filter (fun z=>inputShift F k hk z=h)

def interiorDistinctRightPairs (k : ℕ) (hk : 0<k) (h : V F (N k)) :
    Finset (Inputs F k × Inputs F k) :=
  (interiorInputFibre F k hk h ×ˢ interiorInputFibre F k hk h).filter
    (fun z=>z.1.2.2.val≠z.2.2.2.val)

def interiorSameRightPairs (k : ℕ) (hk : 0<k) (h : V F (N k)) :
    Finset (Inputs F k × Inputs F k) :=
  (interiorInputFibre F k hk h ×ˢ interiorInputFibre F k hk h).filter
    (fun z=>z.1.2.2.val=z.2.2.2.val)

def interiorPairEmbedding (k y : ℕ) (hk : 0<k) (hy : y<d k) :
    (Inputs F k × Inputs F k) ↪ ActualPencilPair F (N k) (d k) (d k) y where
  toFun z := (inputRow F k y hk hy z.1,inputRow F k y hk hy z.2)
  inj' := by
    intro z z' h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (input_row_injective F k y hk hy h₁) (input_row_injective F k y hk hy h₂)

/-- The input collision statistic is exactly the coprime-right
covariance support on all selected original affine rows. -/
theorem actual_interior_coprime_fibre_eq
    (k y : ℕ) (hk : 0<k) (hy : y<d k) (h : V F (N k)) :
    (interiorDistinctRightPairs F k hk h).map (interiorPairEmbedding F k y hk hy) =
      coprimeAtShift F (N k) (d k) (d k) y 1
        (selectedInteriorRows F k y hk hy) (selectedInteriorRows F k y hk hy) h.val := by
  let S := selectedInteriorRows F k y hk hy
  let f := inputRow F k y hk hy
  ext u
  constructor
  · intro hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨hb,hne⟩ := Finset.mem_filter.1 hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.1 hb
    have e₁ := (Finset.mem_filter.1 h₁).2
    have e₂ := (Finset.mem_filter.1 h₂).2
    have hs₁ : rowShift F (N k) (d k) y 1 (f z.1)=h.val := by dsimp only [f]; rw [input_row_shift,e₁]
    have hs₂ : rowShift F (N k) (d k) y 1 (f z.2)=h.val := by dsimp only [f]; rw [input_row_shift,e₂]
    have hc : IsCoprime (f z.1).2.1.val (f z.2).2.1.val := by
      dsimp only [f]
      rw [input_row_D,input_row_D]
      let P : MonicPrime F := ⟨z.1.2.2.val,(slot_spec F z.1.2.2).1,(slot_spec F z.1.2.2).2.2⟩
      let Q : MonicPrime F := ⟨z.2.2.2.val,(slot_spec F z.2.2.2).1,(slot_spec F z.2.2.2).2.2⟩
      exact OrthogonalPrimeSieve.monicPrime_coprime_of_ne
        (show P≠Q from fun he=>hne (congrArg (fun p : MonicPrime F=>p.val) he))
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f (Finset.mem_univ _),hs₁⟩,
       Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f (Finset.mem_univ _),hs₂⟩⟩,hc⟩
  · intro hu
    obtain ⟨hs,hcop⟩ := Finset.mem_filter.1 hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.1 hs
    obtain ⟨zs₁,r₁⟩ := Finset.mem_filter.1 h₁
    obtain ⟨zs₂,r₂⟩ := Finset.mem_filter.1 h₂
    obtain ⟨z₁,_,e₁⟩ := Finset.mem_image.1 zs₁
    obtain ⟨z₂,_,e₂⟩ := Finset.mem_image.1 zs₂
    have hshift₁ : inputShift F k hk z₁=h := by
      apply Subtype.ext
      have he := input_row_shift F k y hk hy z₁
      rw [e₁] at he
      exact he.symm.trans r₁
    have hshift₂ : inputShift F k hk z₂=h := by
      apply Subtype.ext
      have he := input_row_shift F k y hk hy z₂
      rw [e₂] at he
      exact he.symm.trans r₂
    have hne : z₁.2.2.val≠z₂.2.2.val := by
      intro he
      rw [←e₁,←e₂,input_row_D,input_row_D,he] at hcop
      exact (slot_spec F z₂.2.2).2.2.not_isUnit (hcop.isUnit_of_dvd (dvd_refl _))
    refine Finset.mem_map.2 ⟨(z₁,z₂),Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,hshift₁⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _,hshift₂⟩⟩,hne⟩,?_⟩
    exact Prod.ext e₁ e₂

/-- Both original signed marks, evaluated on an arbitrary candidate
row. On the selected family this is exactly the positive coefficient. -/
def interiorRowMark (k y : ℕ) (z : PencilRow F (N k) (d k) y) : ℝ :=
  familyDegreeMark F (N k) (e k) z.1.val *
    familyDegreeMark F (N k) (d k) (z.2.2.val*z.2.1.val)

theorem input_row_joint_mark (k y : ℕ) (hk : 0<k) (hy : y<d k) (z : Inputs F k) :
    interiorRowMark F k y (inputRow F k y hk hy z)=(19/125 : ℝ) := by
  unfold interiorRowMark
  rw [input_row_D]
  exact interior_original_marks_joint_sign F k hk z

/-- Unnormalized count of the coprime mixed blocks after summing
over all genuine selected anchors. The actual signed sum multiplies
this by (19/125)^2. -/
def interiorAggregate (k : ℕ) (hk : 0<k) (h : V F (N k)) : ℂ :=
  (interiorDistinctRightPairs F k hk h).card

theorem actual_interior_aggregate_equals_signed_sum
    (k y : ℕ) (hk : 0<k) (hy : y<d k) (h : V F (N k)) :
    (19/125:ℝ)^2*(interiorDistinctRightPairs F k hk h).card =
      ∑ z∈coprimeAtShift F (N k) (d k) (d k) y 1
        (selectedInteriorRows F k y hk hy) (selectedInteriorRows F k y hk hy) h.val,
        interiorRowMark F k y z.1*interiorRowMark F k y z.2 := by
  rw [←actual_interior_coprime_fibre_eq F k y hk hy h,Finset.sum_map]
  calc
    _ = ∑ _z∈interiorDistinctRightPairs F k hk h,(19/125:ℝ)^2 := by simp [nsmul_eq_mul,mul_comm]
    _ = _ := by
      refine Finset.sum_congr rfl (fun z _=>?_ )
      change (19/125:ℝ)^2=interiorRowMark F k y (inputRow F k y hk hy z.1)*
        interiorRowMark F k y (inputRow F k y hk hy z.2)
      rw [input_row_joint_mark,input_row_joint_mark,pow_two]

end ExactSource

section AggregateSpectrum

private theorem same_right_pair_card
    (k y : ℕ) (hk : 0<k) (hy : y<d k) (h : V F (N k)) :
    (interiorSameRightPairs F k hk h).card ≤
      (interiorInputFibre F k hk h).card*(Fintype.card F)^(d k) := by
  let S := interiorInputFibre F k hk h
  let P := interiorSameRightPairs F k hk h
  let f (z : P) : ↥S × M F (d k) :=
    (⟨z.val.1,(Finset.mem_product.1 (Finset.mem_filter.1 z.2).1).1⟩,
      ⟨z.val.2.2.1.val,(slot_spec F z.val.2.2.1).1,(slot_spec F z.val.2.2.1).2.1⟩)
  have hi : Function.Injective f := by
    intro z z' he
    have hL : z.val.1=z'.val.1 := congrArg (fun a : ↥S × M F (d k)=>a.1.val) he
    have hJ : z.val.2.2.1.val=z'.val.2.2.1.val :=
      congrArg (fun a : ↥S × M F (d k)=>a.2.val) he
    have hD :
        z.val.2.2.2.val=z'.val.2.2.2.val :=
      ((Finset.mem_filter.1 z.2).2).symm.trans
        ((congrArg (fun a : Inputs F k=>a.2.2.val) hL).trans (Finset.mem_filter.1 z'.2).2)
    have hshift (z : P) : inputShift F k hk z.val.2=h :=
      (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 z.2).1).2).2
    exact Subtype.ext (Prod.ext hL (input_right_reconstruction F k y hk hy
      z.val.2 z'.val.2 ((hshift z).trans (hshift z').symm) hD hJ))
  have hc := Fintype.card_le_of_injective f hi
  simpa only [P,S,Fintype.card_prod,Fintype.card_coe,OddTwin.card_M] using hc

private theorem partition_input_pairs (k : ℕ) (hk : 0<k) (h : V F (N k)) :
    (interiorDistinctRightPairs F k hk h).card+(interiorSameRightPairs F k hk h).card =
      ((interiorInputFibre F k hk h).card)^2 := by
  have he := Finset.card_filter_add_card_filter_not
    (s:=interiorInputFibre F k hk h ×ˢ interiorInputFibre F k hk h)
      (fun z=>z.1.2.2.val=z.2.2.2.val)
  rw [Finset.card_product,←pow_two] at he
  exact (Nat.add_comm _ _).trans he

private theorem input_fibre_sum_card (k : ℕ) (hk : 0<k) :
    (∑ h : V F (N k),(interiorInputFibre F k hk h).card)=Fintype.card (Inputs F k) := by
  have h : (Finset.univ : Finset (Inputs F k)).card =
      ∑ h : V F (N k),((Finset.univ : Finset (Inputs F k)).filter
        (fun z=>inputShift F k hk z=h)).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _=>Finset.mem_univ _
  simpa only [interiorInputFibre,Finset.card_univ] using h.symm

/-- Aggregate across every genuine selected anchor. The same-D count
is removed with a genuine q^d fibre cap, and Cauchy in the full
shift box gives a nontrivial lower bound on the remaining mass. -/
theorem interior_aggregate_count_lower (k y : ℕ) (hk : 0<k) (hy : y<d k) :
    (Fintype.card (Inputs F k):ℝ)^2/(Fintype.card F:ℝ)^(N k) -
      (Fintype.card (Inputs F k):ℝ)*(Fintype.card F:ℝ)^(d k) ≤
        ∑ h : V F (N k),((interiorDistinctRightPairs F k hk h).card:ℝ) := by
  let q : ℝ := Fintype.card F
  let T : ℝ := Fintype.card (Inputs F k)
  let s (h : V F (N k)) : ℝ := (interiorInputFibre F k hk h).card
  have hq : 0<q := Nat.cast_pos.2 Fintype.card_pos
  have hT : ∑ h : V F (N k),s h=T := by
    dsimp only [s,T]
    exact_mod_cast input_fibre_sum_card F k hk
  have hcs : T^2/q^(N k)≤∑ h : V F (N k),(s h)^2 := by
    have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (r:=s) (f:=fun _ => (1:ℝ)) (g:=fun h => (s h)^2) Finset.univ
      (fun _ _=>zero_le_one) (fun _ _=>sq_nonneg _) (fun _ _=>by simp)
    rw [hT,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,OddTwin.card_V,Nat.cast_pow] at hs
    exact (div_le_iff₀ (pow_pos hq _)).2 (by simpa [q,mul_comm] using hs)
  have hpoint (h : V F (N k)) : (s h)^2-s h*q^(d k)≤
      ((interiorDistinctRightPairs F k hk h).card:ℝ) := by
    have hs : ((interiorSameRightPairs F k hk h).card:ℝ)≤s h*q^(d k) := by
      dsimp only [s,q]
      exact_mod_cast same_right_pair_card F k y hk hy h
    have he : ((interiorDistinctRightPairs F k hk h).card:ℝ)+
        ((interiorSameRightPairs F k hk h).card:ℝ)=(s h)^2 := by
      dsimp only [s]
      exact_mod_cast partition_input_pairs F k hk h
    linarith only [hs,he]
  change T^2/q^(N k)-T*q^(d k) ≤ _
  calc
    _ ≤ (∑ h : V F (N k),(s h)^2)-T*q^(d k) := sub_le_sub_right hcs _
    _ = ∑ h : V F (N k),((s h)^2-s h*q^(d k)) := by
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,hT]
    _ ≤ _ := Finset.sum_le_sum (fun h _=>hpoint h)

theorem interior_aggregate_at_zero (k : ℕ) (hk : 0<k) :
    interiorAggregate F k hk 0=0 := by
  have hF : interiorInputFibre F k hk 0=∅ :=
    Finset.eq_empty_iff_forall_notMem.2
      (fun z hz=>input_shift_nonzero F k hk z (Finset.mem_filter.1 hz).2)
  unfold interiorAggregate interiorDistinctRightPairs
  rw [hF]
  simp

private theorem aggregate_fourier_trivial (k : ℕ) (hk : 0<k) :
    fourier (interiorAggregate F k hk) (1 : AddChar (V F (N k)) ℂ) =
      (((∑ h : V F (N k),((interiorDistinctRightPairs F k hk h).card:ℝ))/
        (Fintype.card F:ℝ)^(N k) : ℝ):ℂ) := by
  simp only [fourier,one_apply,map_one,mul_one,Fintype.expect_eq_sum_div_card,OddTwin.card_V,
    Nat.cast_pow,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,
    interiorAggregate]

/-- After summing across the genuine anchors, the total of all
nontrivial Fourier coefficients is the negative of the positive
mean. This uses the exact absent shift h=0, not an approximation
of any nonzero prescribed shift. -/
theorem interior_aggregate_nontrivial_fourier_total (k : ℕ) (hk : 0<k) :
    ∑ χ∈(Finset.univ.erase (1 : AddChar (V F (N k)) ℂ)),
        fourier (interiorAggregate F k hk) χ =
      -(fourier (interiorAggregate F k hk) 1) := by
  have he := fourier_inversion (interiorAggregate F k hk) (0 : V F (N k))
  simp only [AddChar.map_zero_eq_one,mul_one,interior_aggregate_at_zero] at he
  have ht := Finset.sum_erase_add (Finset.univ : Finset (AddChar (V F (N k)) ℂ))
    (fun χ=>fourier (interiorAggregate F k hk) χ) (Finset.mem_univ 1)
  rw [he] at ht
  exact eq_neg_of_add_eq_zero_left ht

/-- Quantitative lower bound on total nontrivial Fourier L¹ mass
after summing over all authentic selected anchors. The normalization
here is the explicitly displayed additive Fourier normalization;
there is no division by a fixed-shift singular series. -/
theorem interior_aggregate_nontrivial_fourier_mass (k y : ℕ)
    (hk : 0<k) (hy : y<d k) :
    (Fintype.card (Inputs F k):ℝ)^2/(2*(Fintype.card F:ℝ)^(2*N k)) ≤
      ∑ χ∈(Finset.univ.erase (1 : AddChar (V F (N k)) ℂ)),
        ‖fourier (interiorAggregate F k hk) χ‖ := by
  let T : ℝ := Fintype.card (Inputs F k)
  let q : ℝ := Fintype.card F
  let μ : ℝ := (∑ h : V F (N k),((interiorDistinctRightPairs F k hk h).card:ℝ))/q^(N k)
  have hq : 0<q := Nat.cast_pos.2 Fintype.card_pos
  have hT : 0≤T := Nat.cast_nonneg _
  have hbig : 2*q^(N k+d k)≤T := by
    dsimp only [q,T]
    exact_mod_cast interior_input_card_ge_twice F k hk
  have hb : q^(d k)≤T/(2*q^(N k)) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [pow_add] at hbig
    calc
      _ = 2*(q^(N k)*q^(d k)) := by ring
      _ ≤ _ := hbig
  have hn : T^2/(2*q^(2*N k))≤μ := by
    calc
      _ = (T^2/q^(N k)-T*(T/(2*q^(N k))))/q^(N k) := by
        rw [show q^(2*N k)=(q^(N k))^2 by rw [←pow_mul,Nat.mul_comm]]
        field_simp [hq.ne']
        ring
      _ ≤ (T^2/q^(N k)-T*q^(d k))/q^(N k) :=
        div_le_div_of_nonneg_right
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hb hT) _) (pow_nonneg hq.le _)
      _ ≤ _ := div_le_div_of_nonneg_right (interior_aggregate_count_lower F k y hk hy)
        (pow_nonneg hq.le _)
  have hμ : 0≤μ := by dsimp [μ]; positivity
  have he := interior_aggregate_nontrivial_fourier_total F k hk
  rw [aggregate_fourier_trivial] at he
  change T^2/(2*q^(2*N k))≤_
  calc
    _ ≤ μ := hn
    _ = ‖∑ χ∈(Finset.univ.erase (1 : AddChar (V F (N k)) ℂ)),
        fourier (interiorAggregate F k hk) χ‖ := by
      rw [show (∑ χ∈(Finset.univ.erase (1 : AddChar (V F (N k)) ℂ)),
        fourier (interiorAggregate F k hk) χ)=-(μ:ℂ) from he,
        norm_neg,Complex.norm_real,Real.norm_of_nonneg hμ]
    _ ≤ _ := norm_sum_le _ _

end AggregateSpectrum

section AnchoredInterior

/-- The genuinely selected original marks on two left-right fixed
pencils in this family. Only the anchors are fixed, not the shift. -/
def interiorAnchoredCovariance (k y : ℕ) (a : F[X])
    (X₁ X₂ : Rough F (N k) y) (D₁ D₂ : Rough F (N k-d k) y) : V F (N k)→ℂ :=
  genuineCoprimeCovariance F (N k) (d k) (d k) y a 1
    (anchoredPencilRows F (N k) (d k) y 1 X₁ D₁)
    (anchoredPencilRows F (N k) (d k) y 1 X₂ D₂)
    (fun z=>interiorRowMark F k y z.1*interiorRowMark F k y z.2)

/-- The atom obstruction is realized at interior growing degrees,
for every positive k, every cutoff below the minimum prime degree,
and every finite field of order greater than two. This is a pair of
fixed-anchor subblocks, not the whole empirical covariance. The
common nonzero shift is obtained by exact counting, not prescribed
arbitrarily. -/
theorem interior_genuine_anchored_high_atom
    (k y : ℕ) (hk : 0<k) (hy : y<d k) (hq : 2<Fintype.card F) :
    ∃ h : F[X], h∈admissibleShift F (N k) 1 ∧
      ∃ X₁ X₂ : Rough F (N k) y, ∃ D₁ D₂ : Rough F (N k-d k) y,
        IsCoprime D₁.val D₂.val ∧ ∃ c : ℂ, c≠0 ∧
          interiorAnchoredCovariance F k y h X₁ X₂ D₁ D₂=shiftAtom F (N k) 0 c ∧
          ∀ m (hm : m≤N k),
            windowHigh F m (N k) hm
              (interiorAnchoredCovariance F k y h X₁ X₂ D₁ D₂) 0 =
                c*(1-1/(Fintype.card F:ℂ)^m) := by
  obtain ⟨z,z',he,hne⟩ := interior_collision_distinct_right F k y hk hy
  let a := (inputShift F k hk z).val
  let r₁ := inputRow F k y hk hy z
  let r₂ := inputRow F k y hk hy z'
  let g (t : ActualPencilPair F (N k) (d k) (d k) y) :=
    interiorRowMark F k y t.1*interiorRowMark F k y t.2
  let c : ℝ := (((N k : ℕ) : ℝ)^2/((Fintype.card F:ℝ)^(N k)*singularSeries F a))^2 *
    g (r₁,r₂)
  have ha₁ : rowShift F (N k) (d k) y 1 r₁=a := input_row_shift F k y hk hy z
  have ha₂ : rowShift F (N k) (d k) y 1 r₂=a :=
    (input_row_shift F k y hk hy z').trans (congrArg (fun b : V F (N k)=>b.val) he.symm)
  have hd : d k≤N k := by dsimp [N,d]; omega
  have hlen : N k≤(N k-d k)+(N k-d k) := by dsimp [N,d]; omega
  have hactual₁ := input_row_actual F k y hk hy z
  have hactual₂ := input_row_actual F k y hk hy z'
  have hadm : a∈admissibleShift F (N k) 1 :=
    ha₁ ▸ (actual_row_affine F (N k) (d k) y 1 hd r₁ hactual₁).1
  have hcop : IsCoprime r₁.2.1.val r₂.2.1.val := by
    dsimp only [r₁,r₂]
    rw [input_row_D,input_row_D]
    let P : MonicPrime F := ⟨z.2.2.val,(slot_spec F z.2.2).1,(slot_spec F z.2.2).2.2⟩
    let Q : MonicPrime F := ⟨z'.2.2.val,(slot_spec F z'.2.2).1,(slot_spec F z'.2.2).2.2⟩
    exact OrthogonalPrimeSieve.monicPrime_coprime_of_ne
      (show P≠Q from fun he=>hne (congrArg (fun w : MonicPrime F=>w.val) he))
  have hA₁ : r₁∈anchoredPencilRows F (N k) (d k) y 1 r₁.1 r₁.2.1 := by
    exact Finset.mem_filter.2 ⟨hactual₁,rfl,rfl⟩
  have hA₂ : r₂∈anchoredPencilRows F (N k) (d k) y 1 r₂.1 r₂.2.1 := by
    exact Finset.mem_filter.2 ⟨hactual₂,rfl,rfl⟩
  have hs : 0<singularSeries F a := singularSeries_pos F hq hadm.1
  have hnp : 0<(N k:ℝ) := by exact_mod_cast (by dsimp [N]; omega : 0<N k)
  have hc : c≠0 := by
    change ((N k:ℝ)^2/((Fintype.card F:ℝ)^(N k)*singularSeries F a))^2 *
      (interiorRowMark F k y r₁*interiorRowMark F k y r₂)≠0
    dsimp only [r₁,r₂]
    rw [input_row_joint_mark,input_row_joint_mark]
    positivity
  have hf : interiorAnchoredCovariance F k y a r₁.1 r₂.1 r₁.2.1 r₂.2.1=shiftAtom F (N k) 0 (c:ℂ) :=
    genuine_anchored_covariance_atom F (N k) (d k) (d k) y 1 hd hd hlen
      r₁.1 r₂.1 r₁.2.1 r₂.2.1 hcop r₁ r₂ hA₁ hA₂ a ha₁ ha₂ g
  refine ⟨a,hadm,r₁.1,r₂.1,r₁.2.1,r₂.2.1,hcop,(c:ℂ),Complex.ofReal_ne_zero.mpr hc,hf,?_⟩
  intro m hm
  rw [hf,window_high_atom_at_center]

end AnchoredInterior

section OneCopyFrequency

/-- Center a product of two monic prime slots in the corresponding
additive coefficient box; this shift coordinate does not alter any
signed mark. -/
def centeredSlotProduct (a b n : ℕ) (h : a+b=n)
    (z : PrimeSlot F a × PrimeSlot F b) : V F n := by
  have hp := mem_primesAtDegree_iff.1 z.1.2
  have hq := mem_primesAtDegree_iff.1 z.2.2
  have hm : z.1.val*z.2.val∈M F n := by
    refine ⟨hp.1.mul hq.1,?_⟩
    rwa [hp.1.natDegree_mul hq.1,hp.2.1,hq.2.1]
  exact ⟨z.1.val*z.2.val-X^n,(mem_M_iff_sub_X_pow_mem_V F).1 hm⟩

def centeredInteriorLeft (k : ℕ) (z : PrimeSlot F (e k) × PrimeSlot F (eC k)) :=
  centeredSlotProduct F (e k) (eC k) (N k) (by dsimp [e,eC,N]; omega) z

def centeredInteriorRight (k : ℕ) (z : PrimeSlot F (d k) × PrimeSlot F (dC k)) :=
  centeredSlotProduct F (d k) (dC k) (N k) (by dsimp [d,dC,N]; omega) z

theorem interior_shift_additive_split (k : ℕ) (hk : 0<k) (z : Inputs F k) :
    inputShift F k hk z=centeredInteriorRight F k z.2-centeredInteriorLeft F k z.1 := by
  apply Subtype.ext
  change z.2.1.val*z.2.2.val-z.1.1.val*z.1.2.val=
    (z.2.1.val*z.2.2.val-X^(N k))-(z.1.1.val*z.1.2.val-X^(N k))
  ring

/-- The single-copy Fourier transform, after summing all actual
anchors, factors into the two selected semiprime exponential sums.
The true mark weight on this family is a constant factor 19/125. -/
theorem interior_single_fourier_factor
    (k : ℕ) (hk : 0<k) (χ : AddChar (V F (N k)) ℂ) :
    fourier (fun h=>(interiorInputFibre F k hk h).card:V F (N k)→ℂ) χ =
      ((∑ a : PrimeSlot F (e k) × PrimeSlot F (eC k),χ (centeredInteriorLeft F k a)) *
        (∑ b : PrimeSlot F (d k) × PrimeSlot F (dC k),
          (starRingEnd ℂ) (χ (centeredInteriorRight F k b))))/(Fintype.card F:ℂ)^(N k) := by
  have he : ∑ h : V F (N k), ((interiorInputFibre F k hk h).card:ℂ)*(starRingEnd ℂ) (χ h) =
      ∑ z : Inputs F k,(starRingEnd ℂ) (χ (inputShift F k hk z)) := by
    calc
      _ = ∑ h : V F (N k),∑ z∈interiorInputFibre F k hk h,
          (starRingEnd ℂ) (χ (inputShift F k hk z)) := by
        refine Finset.sum_congr rfl (fun h _=>?_ )
        calc
          _ = ∑ _z∈interiorInputFibre F k hk h,(starRingEnd ℂ) (χ h) := by simp [nsmul_eq_mul]
          _ = _ := by
            refine Finset.sum_congr rfl (fun z hz=>?_ )
            rw [(Finset.mem_filter.1 hz).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun z _=>Finset.mem_univ (inputShift F k hk z))
        (fun z=> (starRingEnd ℂ) (χ (inputShift F k hk z)))
  rw [fourier,Fintype.expect_eq_sum_div_card,OddTwin.card_V,Nat.cast_pow,he]
  congr 1
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _=>?_ )
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _=>?_ )
  rw [interior_shift_additive_split,sub_eq_add_neg,χ.map_add_eq_mul,χ.map_neg_eq_inv,
    χ.inv_apply_eq_conj,map_mul]
  simp only [starRingEnd_apply,star_star]
  ring

end OneCopyFrequency

/-- Uniform coefficient upper bound by the actual zero-mode mass
for this nonnegative selected aggregate. -/
theorem interior_each_fourier_le_mean (k : ℕ) (hk : 0<k) (χ : AddChar (V F (N k)) ℂ) :
    ‖fourier (interiorAggregate F k hk) χ‖ ≤
      (∑ h : V F (N k),((interiorDistinctRightPairs F k hk h).card:ℝ))/
        (Fintype.card F:ℝ)^(N k) := by
  unfold fourier
  refine (RCLike.norm_expect_le (K:=ℂ)).trans_eq ?_
  rw [Fintype.expect_eq_sum_div_card,OddTwin.card_V,Nat.cast_pow]
  simp only [interiorAggregate,norm_mul,Complex.norm_natCast,starRingEnd_apply,norm_star,
    AddChar.norm_apply,mul_one]

/-- A corresponding lower bound on nontrivial Fourier energy after
summing all the genuine selected anchors. This is collective spectral
mass, not a uniform large individual Fourier coefficient claim. -/
theorem interior_aggregate_nontrivial_fourier_energy
    (k y : ℕ) (hk : 0<k) (hy : y<d k) :
    (((Fintype.card (Inputs F k):ℝ)^2/(2*(Fintype.card F:ℝ)^(2*N k)))^2)/
        ((Fintype.card F:ℝ)^(N k)-1) ≤
      ∑ χ∈(Finset.univ.erase (1 : AddChar (V F (N k)) ℂ)),
        ‖fourier (interiorAggregate F k hk) χ‖^2 := by
  let S := Finset.univ.erase (1 : AddChar (V F (N k)) ℂ)
  let q : ℝ := Fintype.card F
  let T : ℝ := Fintype.card (Inputs F k)
  let a (χ : AddChar (V F (N k)) ℂ) := ‖fourier (interiorAggregate F k hk) χ‖
  let L := T^2/(2*q^(2*N k))
  have hq : 1<q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α:=F))
  have hn : 0<N k := by dsimp [N]; omega
  have hqN : 1<q^(N k) := one_lt_pow₀ hq hn.ne'
  have hSq : (S.card:ℝ)=q^(N k)-1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,AddChar.card_eq,OddTwin.card_V,
      Nat.cast_sub, Nat.cast_one,Nat.cast_pow]
    exact pow_pos Fintype.card_pos _
  have hmass : L≤∑ χ∈S,a χ := interior_aggregate_nontrivial_fourier_mass F k y hk hy
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r:=a) (f:=fun _=>(1:ℝ)) (g:=fun χ=>(a χ)^2) S
    (fun _ _=>zero_le_one) (fun _ _=>sq_nonneg _) (fun _ _=>by simp)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,hSq] at hs
  have hL : 0≤L := by dsimp only [L]; positivity
  change L^2/(q^(N k)-1)≤∑ χ∈S,(a χ)^2
  exact (div_le_iff₀ (sub_pos.mpr hqN)).2
    ((pow_le_pow_left₀ hL hmass 2).trans (by simpa only [mul_comm] using hs))

end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorPencilFamily
