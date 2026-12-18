module

public import OddTwin.Core.CartierCanonicalLogMaskFourier
public import OddTwin.Core.PrimeJetRayLabels
public import OddTwin.Core.PrimeJetRayMoments
import OddTwin.Core.AnchoredDerivativeJets
import Mathlib.Tactic

/-!
# The canonical logarithmic phase as a genuine ray character

The derivative of a B²-congruence descends modulo B. The actual
canonical logarithmic phase consequently factors through the unit
quotient modulo B². Twisting by any coprime short bottom modulus
and leading label cannot make an active reduced log frequency
principal. A local witness also detects each necessary square
prime factor of the conductor.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.PrimeJetRayLabels
open OddTwin.PrimeJetRayMoments (rayPrimeValue)
open OddTwin.AnchoredDerivativeJets (exists_affine_source_target)
open OddTwin.CartierCanonicalLogMaskFourier
  (residueLogChar residueLogChar_period residueLogChar_orthogonality)
open OddTwin.CartierTwoSlotLogProgressionReduction (logPhase logPhase_eq_of_residue logPhase_mul)
open OddTwin.CartierActiveSlotNoLogCollision (exists_reduced_log_class_of_unit)

noncomputable section

namespace OddTwin.CartierLogRayCharacter

variable {F : Type*} [Field F]

/-- A square-congruence can be differentiated once modulo its base. -/
theorem dvd_derivative_of_sq_dvd {B f : F[X]} (h : B^2 ∣ f) : B ∣ f.derivative := by
  obtain ⟨u,hu⟩ := h
  rw [hu,pow_two,mul_assoc,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right B u) _) (dvd_mul_right _ _)

theorem dvd_base_of_sq_dvd {B f : F[X]} (h : B^2 ∣ f) : B ∣ f :=
  (show B ∣ B^2 by rw [pow_two]; exact dvd_mul_right _ _).trans h

private theorem char_eq_of_dvd_difference {B x y : F[X]} (ψ : AddChar F[X] ℂ)
    (hψ : ∀ t, B ∣ t → ψ t=1) (h : B ∣ x-y) : ψ x=ψ y := by
  rw [show x=y+(x-y) by ring,ψ.map_add_eq_mul,hψ _ h,mul_one]

/-- Equality of unit residues modulo B² gives equality of their
actual canonical logarithmic phases. -/
theorem logPhase_congr_sq {B f g : F[X]} (hB : B.Monic) (φ : AddChar F ℂ) (k : F[X])
    (hf : IsCoprime B f) (hg : IsCoprime B g) (h : B^2 ∣ f-g) :
    logPhase B hB (residueLogChar φ B k) f=logPhase B hB (residueLogChar φ B k) g := by
  obtain ⟨c,hc⟩ := exists_reduced_log_class_of_unit hB hf
  have h₁ := dvd_base_of_sq_dvd h
  have h₂ := dvd_derivative_of_sq_dvd h
  have hz : B ∣ (f-g).derivative-c.val*(f-g) := dvd_sub h₂ (dvd_mul_of_dvd_right h₁ _)
  have hg' : B ∣ g.derivative-c.val*g := by
    convert dvd_sub hc hz using 1
    simp only [derivative_sub]
    ring
  have hp := residueLogChar_period φ hB k
  rw [logPhase_eq_of_residue hB _ hp hf hc,logPhase_eq_of_residue hB _ hp hg hg']

/-- Reduction of a literal polynomial quotient along divisibility. -/
def reduceResidue {N D : F[X]} (hDN : D ∣ N) : ResidueRing N →+* ResidueRing D :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hDN)

@[simp] theorem reduceResidue_apply_residue {N D f : F[X]} (hDN : D ∣ N) :
    reduceResidue hDN (residue N f)=residue D f := rfl

/-- The induced reduction of the true unit groups. -/
def reduceUnits {N D : F[X]} (hDN : D ∣ N) : (ResidueRing N)ˣ →* (ResidueRing D)ˣ :=
  Units.map (reduceResidue hDN).toMonoidHom

@[simp] theorem reduceUnits_bottomLabel {N D f : F[X]} (hDN : D ∣ N) (hf : IsCoprime N f) :
    reduceUnits hDN (bottomLabel hf) = bottomLabel (hf.of_isCoprime_of_dvd_left hDN) := by
  apply Units.ext
  change reduceResidue hDN (↑(bottomLabel hf) : ResidueRing N) =
    (↑(bottomLabel (hf.of_isCoprime_of_dvd_left hDN)) : ResidueRing D)
  rw [bottomLabel_val,reduceResidue_apply_residue,bottomLabel_val]

def representative {J : F[X]} (u : (ResidueRing J)ˣ) : F[X] :=
  Classical.choose (residue_surjective J (↑u : ResidueRing J))

private theorem residue_representative {J : F[X]} (u : (ResidueRing J)ˣ) :
    residue J (representative u)=(↑u : ResidueRing J) :=
  Classical.choose_spec (residue_surjective J (↑u : ResidueRing J))

private theorem isCoprime_representative {J : F[X]} (u : (ResidueRing J)ˣ) :
    IsCoprime J (representative u) := by
  apply isUnit_residue_iff.mp
  rw [residue_representative]
  exact u.isUnit

/-- Genuine bottom character on the quotient modulo B², independent
of the polynomial representative. -/
def logBottomChar {B : F[X]} (hB : B.Monic) (φ : AddChar F ℂ) (k : F[X]) :
    (ResidueRing (B^2))ˣ →* ℂ where
  toFun u := logPhase B hB (residueLogChar φ B k) (representative u)
  map_one' := by
    have hr : B^2 ∣ representative (1 : (ResidueRing (B^2))ˣ)-1 :=
      residue_eq_iff.mp (by rw [residue_representative,Units.val_one,map_one])
    have hu : IsCoprime B (representative (1 : (ResidueRing (B^2))ˣ)) :=
      (isCoprime_representative _).of_isCoprime_of_dvd_left (by rw [pow_two]; exact dvd_mul_right _ _)
    rw [logPhase_congr_sq hB φ k hu isCoprime_one_right hr]
    rw [logPhase_eq_of_residue hB _ (residueLogChar_period φ hB k) isCoprime_one_right
      (c := 0) (by simp)]
    exact AddChar.map_zero_eq_one _
  map_mul' u v := by
    have hu : IsCoprime B (representative u) :=
      (isCoprime_representative u).of_isCoprime_of_dvd_left (by rw [pow_two]; exact dvd_mul_right _ _)
    have hv : IsCoprime B (representative v) :=
      (isCoprime_representative v).of_isCoprime_of_dvd_left (by rw [pow_two]; exact dvd_mul_right _ _)
    have huv : IsCoprime B (representative (u*v)) :=
      (isCoprime_representative (u*v)).of_isCoprime_of_dvd_left (by rw [pow_two]; exact dvd_mul_right _ _)
    have hr : B^2 ∣ representative (u*v)-representative u*representative v :=
      residue_eq_iff.mp (by rw [residue_representative,map_mul,residue_representative,
        residue_representative,Units.val_mul])
    rw [logPhase_congr_sq hB φ k huv (hu.mul_right hv) hr,
      logPhase_mul hB _ (residueLogChar_period φ hB k)]

/-- Evaluate the genuine bottom character on any actual unit
polynomial, with no degree restriction. -/
theorem logBottomChar_bottomLabel {B f : F[X]} (hB : B.Monic) (φ : AddChar F ℂ) (k : F[X])
    (hf : IsCoprime (B^2) f) :
    logBottomChar hB φ k (bottomLabel hf) = logPhase B hB (residueLogChar φ B k) f := by
  have hd : B ∣ B^2 := by rw [pow_two]; exact dvd_mul_right _ _
  have hr : B^2 ∣ representative (bottomLabel hf)-f :=
    residue_eq_iff.mp (by rw [residue_representative,bottomLabel_val])
  exact logPhase_congr_sq hB φ k ((isCoprime_representative _).of_isCoprime_of_dvd_left hd)
    (hf.of_isCoprime_of_dvd_left hd) hr

/-- Coarsen only the finite ray modulus, preserving the actual top
group without losing or changing any leading data. -/
def coarsenRay {N D : F[X]} (hDN : D ∣ N) (top : ℕ) : RayGroup N top →* RayGroup D top where
  toFun a := ⟨reduceUnits hDN a.1,a.2⟩
  map_one' := Prod.ext (map_one _) rfl
  map_mul' a b := by
    apply Prod.ext
    · exact map_mul (reduceUnits hDN) a.1 b.1
    · rfl

@[simp] theorem coarsenRay_label {N D : F[X]} (hDN : D ∣ N) (h : ℕ) (f : reducedMonics N) :
    coarsenRay hDN h (rayLabel N h f) =
      rayLabel D h ⟨f.val,f.property.1,f.property.2.of_isCoprime_of_dvd_left hDN⟩ :=
  Prod.ext (reduceUnits_bottomLabel hDN f.property.2) rfl

/-- Canonical log factor times an arbitrary short finite/top
character. This is a genuine multiplicative ray character. -/
def twistedLogRayChar {B I : F[X]} {h : ℕ} (hB : B.Monic) (φ : AddChar F ℂ)
    (k : F[X]) (η : RayGroup I h →* ℂ) : RayGroup (B^2*I) h →* ℂ :=
  (((logBottomChar hB φ k).comp (reduceUnits (dvd_mul_right (B^2) I))).comp
    (MonoidHom.fst _ _)) * η.comp (coarsenRay (dvd_mul_left I (B^2)) h)

/-- Coarse prime value is exactly the actual finite log phase
times the actual short-ray value, including both unit exclusions. -/
theorem rayPrimeValue_twistedLog {B I : F[X]} {h : ℕ} (hB : B.Monic) (φ : AddChar F ℂ)
    (k f : F[X]) (η : RayGroup I h →* ℂ) :
    rayPrimeValue (B^2*I) (twistedLogRayChar hB φ k η) f =
      logPhase B hB (residueLogChar φ B k) f * rayPrimeValue I η f := by
  have hd : B ∣ B^2 := by rw [pow_two]; exact dvd_mul_right _ _
  by_cases hm : f.Monic
  · by_cases hBf : IsCoprime B f
    · by_cases hIf : IsCoprime I f
      · have hB2 : IsCoprime (B^2) f := hBf.pow_left
        have hJf := hB2.mul_left hIf
        rw [rayPrimeValue,dite_eq_left ⟨hm,hJf⟩,rayPrimeValue,dite_eq_left ⟨hm,hIf⟩]
        change logBottomChar hB φ k (reduceUnits (dvd_mul_right (B^2) I) (bottomLabel hJf)) *
          η (coarsenRay (dvd_mul_left I (B^2)) h (rayLabel (B^2*I) h ⟨f,hm,hJf⟩)) = _
        rw [reduceUnits_bottomLabel,coarsenRay_label,logBottomChar_bottomLabel]
      · have hJf : ¬ IsCoprime (B^2*I) f := fun h =>
          hIf (h.of_isCoprime_of_dvd_left (dvd_mul_left I (B^2)))
        simp [rayPrimeValue,hm,hIf,hJf]
    · have hJf : ¬ IsCoprime (B^2*I) f := fun h =>
        hBf (h.of_isCoprime_of_dvd_left (hd.trans (dvd_mul_right (B^2) I)))
      simp [rayPrimeValue,hm,hJf,logPhase,hBf]
  · simp [rayPrimeValue,hm]

variable [Fintype F]

/-- A truly nonzero finite log frequency is detected by an
actual polynomial test, also after multiplying by an allowed
finite factor. -/
theorem exists_residueLogChar_nontrivial_multiplier (φ : AddChar F ℂ) (hφ : φ ≠ 1)
    {B k A : F[X]} (hB : B.Monic) (hb : 0 < B.natDegree) (hk : ¬ B ∣ k*A) :
    ∃ t : V F B.natDegree, residueLogChar φ B k (A*t.val) ≠ 1 := by
  by_contra! hno
  have hh := residueLogChar_orthogonality φ hφ hB hb (k*A)
  have hT (t : V F B.natDegree) : residueLogChar φ B t.val (k*A)=1 := by
    convert hno t using 1
    change φ (residueCoeff F B (t.val*(k*A)))=φ (residueCoeff F B (k*(A*t.val)))
    congr 2
    ring
  rw [ite_eq_right hk] at hh
  simp only [hT,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,card_V,Nat.cast_pow] at hh
  exact zero_ne_one (hh.trans (inv_mul_cancel₀ (pow_ne_zero _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))))

omit [Fintype F] in
private theorem isCoprime_of_one_mod {D f : F[X]} (h : D ∣ f-1) : IsCoprime D f := by
  obtain ⟨q,hq⟩ := h
  refine ⟨-q,1,?_⟩
  linear_combination hq

omit [Fintype F] in
private theorem log_of_one_add_mul {B A t : F[X]} :
    B ∣ (1+B*(A*t)).derivative-(B.derivative*A*t)*(1+B*(A*t)) := by
  refine ⟨(A*t).derivative-(B.derivative*A*t)*(A*t),?_⟩
  simp only [derivative_add,derivative_one,derivative_mul,zero_add]
  ring

/-- Uniform conductor obstruction on the actual ray units:
an active logarithmic phase is nontrivial even on polynomials
that are one modulo B and one modulo the short modulus. -/
theorem exists_logPhase_nontrivial_one_mod_short (φ : AddChar F ℂ) (hφ : φ ≠ 1)
    {B I k : F[X]} (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hBI : IsCoprime B I) (hk : ¬ B ∣ k) :
    ∃ f : F[X], IsCoprime (B^2*I) f ∧ I ∣ f-1 ∧ B ∣ f-1 ∧
      logPhase B hB (residueLogChar φ B k) f ≠ 1 := by
  let A := B.derivative*I
  have hA : IsCoprime B A := hs.mul_right hBI
  have hkA : ¬ B ∣ k*A := fun h => hk (hA.dvd_of_dvd_mul_left (by simpa [mul_comm] using h))
  obtain ⟨t,ht⟩ := exists_residueLogChar_nontrivial_multiplier φ hφ hB hb hkA
  let f := 1+B*(I*t.val)
  have hBf : B ∣ f-1 := ⟨I*t.val,by dsimp only [f]; ring⟩
  have hIf : I ∣ f-1 := ⟨B*t.val,by dsimp only [f]; ring⟩
  have hu := isCoprime_of_one_mod hBf
  have hB2 : IsCoprime (B^2) f := hu.pow_left
  refine ⟨f,hB2.mul_left (isCoprime_of_one_mod hIf),hIf,hBf,?_⟩
  have hl : B ∣ f.derivative-(A*t.val)*f := log_of_one_add_mul
  rw [logPhase_eq_of_residue hB _ (residueLogChar_period φ hB k) hu hl]
  exact ht

/-- Hence no character imposed by the actual short congruence or
by the first h leading digits can make a nonzero log frequency
principal in the full ray group. -/
theorem twistedLogRayChar_ne_one (φ : AddChar F ℂ) (hφ : φ ≠ 1)
    {B I k : F[X]} {h : ℕ} (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hBI : IsCoprime B I) (hk : ¬ B ∣ k) (η : RayGroup I h →* ℂ) :
    twistedLogRayChar hB φ k η ≠ 1 := by
  obtain ⟨f,hf,hIf,_,hn⟩ := exists_logPhase_nontrivial_one_mod_short φ hφ hB hs hb hBI hk
  let a : RayGroup (B^2*I) h := ⟨bottomLabel hf,1⟩
  have hcoarse : coarsenRay (dvd_mul_left I (B^2)) h a=1 := by
    apply Prod.ext
    · change reduceUnits (dvd_mul_left I (B^2)) (bottomLabel hf)=1
      rw [reduceUnits_bottomLabel]
      apply Units.ext
      rw [bottomLabel_val, Units.val_one, ← map_one (residue I)]
      exact residue_eq_iff.mpr hIf
    · rfl
  have hval : twistedLogRayChar hB φ k η a = logPhase B hB (residueLogChar φ B k) f := by
    change logBottomChar hB φ k (reduceUnits (dvd_mul_right (B^2) I) (bottomLabel hf)) *
      η (coarsenRay (dvd_mul_left I (B^2)) h a) = _
    rw [hcoarse,map_one,mul_one,reduceUnits_bottomLabel,logBottomChar_bottomLabel]
  intro he
  apply hn
  rw [← hval,he]
  rfl

/-- At an active prime of B the square is actually necessary:
dropping one copy of this prime leaves a unit polynomial congruent
to one at the smaller modulus and at the short modulus, but with
nontrivial log phase. No assertion of an upper bound on a prime
progression is involved. -/
theorem exists_active_square_conductor_witness (φ : AddChar F ℂ) (hφ : φ ≠ 1)
    {B I k π C : F[X]} (hB : B.Monic) (hs : B.Separable) (hb : 0 < B.natDegree)
    (hBI : IsCoprime B I) (hπ : Irreducible π) (hfac : B=π*C) (hk : ¬ π ∣ k) :
    ∃ f : F[X], IsCoprime (B^2*I) f ∧ (π*C^2*I) ∣ f-1 ∧
      logPhase B hB (residueLogChar φ B k) f ≠ 1 := by
  have hπB : π ∣ B := ⟨C,hfac⟩
  have hπB' : IsCoprime π B.derivative := hs.of_isCoprime_of_dvd_left hπB
  have hπI : IsCoprime π I := hBI.of_isCoprime_of_dvd_left hπB
  have hπC : IsCoprime π C := hπ.coprime_iff_not_dvd.mpr (fun h => by
    have hD : π ∣ B.derivative := by
      rw [hfac,derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
    exact (hπ.coprime_iff_not_dvd.mp hπB') hD)
  let A := B.derivative*(C*I)
  have hπA : IsCoprime π A := hπB'.mul_right (hπC.mul_right hπI)
  have hFreq : ¬ B ∣ k*A := fun h => by
    rcases hπ.prime.dvd_mul.mp (hπB.trans h) with hK | hA
    · exact hk hK
    · exact (hπ.coprime_iff_not_dvd.mp hπA) hA
  obtain ⟨t,ht⟩ := exists_residueLogChar_nontrivial_multiplier φ hφ hB hb hFreq
  let f := 1+B*((C*I)*t.val)
  have hBf : B ∣ f-1 := ⟨(C*I)*t.val,by dsimp only [f]; ring⟩
  have hIf : I ∣ f-1 := ⟨B*C*t.val,by dsimp only [f]; ring⟩
  have hsmall : π*C^2*I ∣ f-1 := ⟨t.val,by dsimp only [f]; linear_combination (C*I*t.val)*hfac⟩
  have hBu : IsCoprime B f := isCoprime_of_one_mod hBf
  have hf2 : IsCoprime (B^2) f := hBu.pow_left
  refine ⟨f,hf2.mul_left (isCoprime_of_one_mod hIf),hsmall,?_⟩
  have hlog : B ∣ f.derivative-(A*t.val)*f := log_of_one_add_mul
  rw [logPhase_eq_of_residue hB _ (residueLogChar_period φ hB k) hBu hlog]
  exact ht

end OddTwin.CartierLogRayCharacter
