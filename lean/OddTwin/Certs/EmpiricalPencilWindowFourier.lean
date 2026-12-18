module

public import OddTwin.Certs.EmpiricalPencilWindow
public import OddTwin.Certs.EmpiricalCrossDFiveWitness
public import OddTwin.Core.SignedFourierProjection
import Mathlib.Tactic

/-! Fourier dissection of the genuine coprime mixed covariance in
shift space. The small low component is evaluated at the prescribed
shift. The complementary high component is not replaced by its
window average. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PencilWindowFourier

open Polynomial Finset OddTwin MarkEnergy PencilMoment PencilCRT CrossDSigned PencilWindow
open OddTwin.SignedFourierProjection
open scoped BigOperators NNRat Classical

noncomputable section

variable (F : Type*) [Field F]

/-- Inclusion of the actual low-degree coefficient period box. -/
def windowInclusion (m n : ℕ) (hm : m≤n) : V F m →+ V F n where
  toFun v := ⟨v.val,Polynomial.mem_degreeLT.2
    ((Polynomial.mem_degreeLT.1 v.2).trans_le (by exact_mod_cast hm))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem window_inclusion_injective (m n : ℕ) (hm : m≤n) :
    Function.Injective (windowInclusion F m n hm) := by
  intro a b h
  exact Subtype.ext (congrArg (fun v : V F n => v.val) h)

/-- Low is the exact period projection, not an approximate change
of distribution for a fixed h. -/
def windowLow [Fintype F] (m n : ℕ) (hm : m≤n) (f : V F n→ℂ) : V F n→ℂ :=
  projectAlong (windowInclusion F m n hm) f

def windowHigh [Fintype F] (m n : ℕ) (hm : m≤n) (f : V F n→ℂ) : V F n→ℂ :=
  fun x=>f x-windowLow F m n hm f x

variable [Fintype F]

theorem window_low_fourier (m n : ℕ) (hm : m≤n) (f : V F n→ℂ)
    (χ : AddChar (V F n) ℂ) :
    fourier (windowLow F m n hm f) χ =
      if ∀ v, χ (windowInclusion F m n hm v)=1 then fourier f χ else 0 :=
  fourier_projectAlong (windowInclusion F m n hm) f χ

theorem window_high_fourier (m n : ℕ) (hm : m≤n) (f : V F n→ℂ)
    (χ : AddChar (V F n) ℂ) :
    fourier (windowHigh F m n hm f) χ =
      if ∀ v, χ (windowInclusion F m n hm v)=1 then 0 else fourier f χ :=
  fourier_residual_projectAlong (windowInclusion F m n hm) f χ

/-- Exact affine shift function for the actual coprime mixed covariance. -/
def genuineCoprimeCovariance (n d₁ d₂ y : ℕ) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (g : ActualPencilPair F n d₁ d₂ y→ℝ) (x : V F n) : ℂ :=
  (normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂ (a+x.val) g : ℝ)

/-- Nontrivial pointwise control of the *low Fourier component* at
the specified h=a+x. The complementary component must still be
estimated to obtain control of the full covariance at that same h. -/
theorem genuine_coprime_low_at_prescribed_shift
    (m n d₁ d₂ y j : ℕ) (hmn : m≤n) (a : F[X]) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y))
    (g : ActualPencilPair F n d₁ d₂ y→ℝ) (B : ℝ)
    (hB : 0≤B) (hg : ∀ z,z.1∈S₁→z.2∈S₂→|g z|≤B)
    (hS : S₁⊆actualRoughRows F n d₁ y slope) (hq : 2<Fintype.card F)
    (hd₁ : y<d₁) (hd₂ : y<d₂) (hn₁ : y<n-d₁) (hn₂ : y<n-d₂)
    (hjy : j≤y) (hm : j+j≤m) (x : V F n) :
    ‖windowLow F m n hmn (genuineCoprimeCovariance F n d₁ d₂ y a slope S₁ S₂ g) x‖ ≤
      B*(n:ℝ)^4/((singularSeries F 1)^2*(y+1:ℝ)^4*windowSieveMass F j) := by
  let f := genuineCoprimeCovariance F n d₁ d₂ y a slope S₁ S₂ g
  calc
    _ ≤ 𝔼 v : V F m, ‖f (x+windowInclusion F m n hmn v)‖ :=
      RCLike.norm_expect_le (K:=ℂ)
    _ = (∑ v : V F m, |normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂
          (a+x.val+v.val) g|)/(Fintype.card F:ℝ)^m := by
      rw [Fintype.expect_eq_sum_div_card,OddTwin.card_V,Nat.cast_pow]
      congr 1
      refine Finset.sum_congr rfl (fun v _ => ?_)
      change ‖((normalizedWindowCoprime F n d₁ d₂ y slope S₁ S₂
        (a+(x.val+v.val)) g : ℝ) : ℂ)‖ = _
      rw [←add_assoc,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ _ := normalized_window_coprime_average_abs F m n d₁ d₂ y j (a+x.val)
      slope S₁ S₂ g B hB hg hS hq hd₁ hd₂ hn₁ hn₂ hjy hm

/-- Single-shift atom in the affine coefficient coordinates. -/
def shiftAtom (n : ℕ) (b : V F n) (z : ℂ) (x : V F n) : ℂ :=
  if x=b then z else 0

/-- On the period coset the low part of a single-shift atom is one
over the window size, and vanishes on all other cosets. -/
theorem window_low_atom_value (m n : ℕ) (hm : m≤n) (b : V F n) (z : ℂ) (x : V F n) :
    windowLow F m n hm (shiftAtom F n b z) x =
      if ∃ v : V F m, x=b+windowInclusion F m n hm v then
        z/(Fintype.card F:ℂ)^m else 0 := by
  have hc : windowLow F m n hm (shiftAtom F n b z) b = z/(Fintype.card F:ℂ)^m := by
    unfold windowLow projectAlong shiftAtom
    rw [Fintype.expect_eq_sum_div_card,OddTwin.card_V,Nat.cast_pow]
    congr 1
    rw [Finset.sum_eq_single_of_mem (0 : V F m) (Finset.mem_univ _)]
    · simp
    · intro v _ hv
      apply ite_eq_right
      intro he
      apply hv
      apply window_inclusion_injective F m n hm
      exact (add_left_cancel (he.trans (add_zero b).symm)).trans ((windowInclusion F m n hm).map_zero).symm
  by_cases h : ∃ v : V F m,x=b+windowInclusion F m n hm v
  · rw [ite_eq_left h]
    obtain ⟨v,rfl⟩ := h
    exact (projectAlong_period (windowInclusion F m n hm) (shiftAtom F n b z) b v).trans hc
  · rw [ite_eq_right h]
    unfold windowLow projectAlong shiftAtom
    apply Finset.expect_eq_zero
    intro v _
    apply ite_eq_right
    intro he
    apply h
    refine ⟨-v,?_⟩
    rw [map_neg,←he]
    abel

theorem window_high_atom_at_center (m n : ℕ) (hm : m≤n) (b : V F n) (z : ℂ) :
    windowHigh F m n hm (shiftAtom F n b z) b =
      z*(1-1/(Fintype.card F:ℂ)^m) := by
  unfold windowHigh
  rw [window_low_atom_value F m n hm b z b,ite_eq_left ⟨0,by simp⟩]
  simp only [shiftAtom,ite_true,div_eq_mul_inv,one_mul]
  ring

theorem fourier_shift_atom_magnitude (n : ℕ) (b : V F n) (z : ℂ) (χ : AddChar (V F n) ℂ) :
    ‖fourier (shiftAtom F n b z) χ‖ = ‖z‖/(Fintype.card F:ℝ)^n := by
  unfold fourier
  rw [Fintype.expect_eq_sum_div_card,OddTwin.card_V,Nat.cast_pow,
    Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp only [shiftAtom,ite_true,norm_div,norm_mul,starRingEnd_apply,norm_star,
      AddChar.norm_apply,mul_one,norm_pow,Complex.norm_natCast]
  · intro a _ ha
    rw [shiftAtom,ite_eq_right ha,zero_mul]

/-- Every surviving frequency of an atom has maximal, equal
magnitude; no uniform high-frequency decay follows from the
coefficient-window decomposition alone. -/
theorem window_high_atom_magnitude (m n : ℕ) (hm : m≤n) (b : V F n) (z : ℂ)
    (χ : AddChar (V F n) ℂ) (hχ : ¬∀ v,χ (windowInclusion F m n hm v)=1) :
    ‖fourier (windowHigh F m n hm (shiftAtom F n b z)) χ‖ = ‖z‖/(Fintype.card F:ℝ)^n := by
  rw [window_high_fourier,ite_eq_right hχ,fourier_shift_atom_magnitude]

/-- Exact affine coset of the period image in the full shift box. -/
def windowPeriodCoset (m n : ℕ) (hm : m≤n) (b : V F n) : Finset (V F n) :=
  Finset.univ.image (fun v : V F m=>b+windowInclusion F m n hm v)

theorem window_period_coset_card (m n : ℕ) (hm : m≤n) (b : V F n) :
    (windowPeriodCoset F m n hm b).card=(Fintype.card F)^m := by
  rw [windowPeriodCoset,Finset.card_image_of_injective,Finset.card_univ,OddTwin.card_V]
  intro a a' h
  exact window_inclusion_injective F m n hm (add_left_cancel h)

def lowWindowChars (m n : ℕ) (hm : m≤n) : Finset (AddChar (V F n) ℂ) :=
  Finset.univ.filter (fun χ=>∀ v,χ (windowInclusion F m n hm v)=1)

def highWindowChars (m n : ℕ) (hm : m≤n) : Finset (AddChar (V F n) ℂ) :=
  Finset.univ.filter (fun χ=>¬∀ v,χ (windowInclusion F m n hm v)=1)

/-- The low projection has exactly the expected quotient number
of characters. This proof uses the atom and finite Parseval. -/
theorem low_window_character_rank (m n : ℕ) (hm : m≤n) :
    (lowWindowChars F m n hm).card=(Fintype.card F)^(n-m) := by
  let q : ℝ := Fintype.card F
  let b : V F n := 0
  let P := windowLow F m n hm (shiftAtom F n b 1)
  let S := lowWindowChars F m n hm
  let W := windowPeriodCoset F m n hm b
  have hq : 0<q := Nat.cast_pos.2 Fintype.card_pos
  have ha (χ : AddChar (V F n) ℂ) :
      ‖fourier P χ‖^2 = if χ∈S then (1/q^n)^2 else 0 := by
    have htest : χ∈S ↔ ∀ v,χ (windowInclusion F m n hm v)=1 := by simp [S,lowWindowChars]
    change ‖fourier (windowLow F m n hm (shiftAtom F n b 1)) χ‖^2=_
    rw [window_low_fourier]
    by_cases h : ∀ v,χ (windowInclusion F m n hm v)=1
    · rw [ite_eq_left h,ite_eq_left (htest.2 h),fourier_shift_atom_magnitude,norm_one]
    · rw [ite_eq_right h,ite_eq_right (fun he=>h (htest.1 he))]
      simp
  have hb (x : V F n) : ‖P x‖^2 = if x∈W then (1/q^m)^2 else 0 := by
    have htest : x∈W ↔ ∃ v : V F m,x=b+windowInclusion F m n hm v := by
      simp [W,windowPeriodCoset,eq_comm]
    change ‖windowLow F m n hm (shiftAtom F n b 1) x‖^2=_
    rw [window_low_atom_value]
    by_cases h : ∃ v : V F m,x=b+windowInclusion F m n hm v
    · rw [ite_eq_left h,ite_eq_left (htest.2 h)]
      simp [q,norm_pow]
    · rw [ite_eq_right h,ite_eq_right (fun he=>h (htest.1 he))]
      simp
  have hp : (S.card : ℝ)*(1/q^n)^2 = (q^m*(1/q^m)^2)/q^n := by
    calc
      _ = ∑ χ : AddChar (V F n) ℂ,‖fourier P χ‖^2 := by
        simp only [ha,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        simp
      _ = 𝔼 x : V F n,‖P x‖^2 := fourier_parseval P
      _ = _ := by
        rw [Fintype.expect_eq_sum_div_card,OddTwin.card_V,Nat.cast_pow]
        simp only [hb,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        rw [show W.card=(Fintype.card F)^m from window_period_coset_card F m n hm b,Nat.cast_pow]
  have he : q^n=q^(n-m)*q^m := by rw [←pow_add,Nat.sub_add_cancel hm]
  have hc : (S.card:ℝ)=q^(n-m) := by
    calc
      _ = ((q^m*(1/q^m)^2)/q^n)/((1/q^n)^2) :=
        (eq_div_iff (by positivity)).2 hp
      _ = _ := by rw [he]; field_simp [hq.ne']
  change (S.card:ℝ)=(Fintype.card F:ℝ)^(n-m) at hc
  exact_mod_cast hc

theorem high_window_character_rank (m n : ℕ) (hm : m≤n) :
    (highWindowChars F m n hm).card =
      (Fintype.card F)^n-(Fintype.card F)^(n-m) := by
  have h := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (AddChar (V F n) ℂ)))
    (p:=fun χ=>∀ v,χ (windowInclusion F m n hm v)=1)
  change (lowWindowChars F m n hm).card+(highWindowChars F m n hm).card =
    (Finset.univ : Finset (AddChar (V F n) ℂ)).card at h
  rw [low_window_character_rank,Finset.card_univ,AddChar.card_eq,OddTwin.card_V] at h
  omega

/-- Sharp rank upper bound on the complementary Fourier synthesis
operator at a point. The relevant factor is the high rank, close to
q^n for any long window, not the low rank. -/
theorem window_high_rank_evaluation_bound (m n : ℕ) (hm : m≤n)
    (f : V F n→ℂ) (x : V F n) :
    ‖windowHigh F m n hm f x‖^2 ≤
      ((highWindowChars F m n hm).card:ℝ) *
        ∑ χ∈highWindowChars F m n hm, ‖fourier f χ‖^2 := by
  let H := highWindowChars F m n hm
  have he : windowHigh F m n hm f x=∑ χ∈H,fourier f χ*χ x := by
    rw [←fourier_inversion (windowHigh F m n hm f) x]
    simp only [H,highWindowChars,Finset.sum_filter,window_high_fourier]
    refine Finset.sum_congr rfl (fun χ _=>?_)
    by_cases h : ∀ v,χ (windowInclusion F m n hm v)=1
    · rw [ite_eq_left h,ite_eq_right (not_not_intro h),zero_mul]
    · rw [ite_eq_right h,ite_eq_left h]
  have hnorm : ‖windowHigh F m n hm f x‖≤∑ χ∈H,‖fourier f χ‖ := by
    rw [he]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun χ _=>by rw [norm_mul,AddChar.norm_apply,mul_one]))
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
    (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=fun χ=>‖fourier f χ‖)
      (f:=fun _=>(1:ℝ)) (g:=fun χ=>‖fourier f χ‖^2) H
      (fun _ _=>zero_le_one) (fun _ _=>sq_nonneg _) (fun _ _=>by simp))

/-- A single-shift atom exactly attains the high-rank evaluation
bound. This is a sharp statement, not an estimate by counting all
q^n characters including the annihilator. -/
theorem window_high_atom_evaluation_sharp (m n : ℕ) (hm : m≤n)
    (b : V F n) (z : ℂ) :
    ‖windowHigh F m n hm (shiftAtom F n b z) b‖^2 =
      ((highWindowChars F m n hm).card:ℝ) *
        ∑ χ∈highWindowChars F m n hm,‖fourier (shiftAtom F n b z) χ‖^2 := by
  let q : ℝ := Fintype.card F
  have hq : 0<q := Nat.cast_pos.2 Fintype.card_pos
  have hq1 : 1≤q := by
    have h : 1≤Fintype.card F := Fintype.card_pos
    dsimp [q]
    exact_mod_cast h
  have hpos : 0≤1-1/q^m := by
    apply sub_nonneg.2
    apply (div_le_iff₀ (pow_pos hq _)).2
    simpa only [one_mul] using (show (1:ℝ)≤q^m from one_le_pow₀ hq1)
  have hc : (((1:ℝ)-1/q^m:ℝ):ℂ)=1-1/(Fintype.card F:ℂ)^m := by
    simp only [q,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_natCast]
  have hr : ((highWindowChars F m n hm).card:ℝ)=q^n-q^(n-m) := by
    rw [high_window_character_rank,Nat.cast_sub,Nat.cast_pow,Nat.cast_pow]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le _ _)
  have he : ∑ χ∈highWindowChars F m n hm,‖fourier (shiftAtom F n b z) χ‖^2 =
      ((highWindowChars F m n hm).card:ℝ)*(‖z‖/q^n)^2 := by
    simp only [fourier_shift_atom_magnitude,Finset.sum_const,nsmul_eq_mul,q]
  rw [window_high_atom_at_center,←hc,norm_mul,Complex.norm_real,Real.norm_of_nonneg hpos,he,hr]
  have hp : q^n=q^(n-m)*q^m := by rw [←pow_add,Nat.sub_add_cancel hm]
  rw [hp]
  field_simp [hq.ne']

section AnchoredPencils

/-- Genuine source pencil with left polynomial and right complement
fixed, varying only the original mark. Fixing these anchors does
not impose a shift constraint. -/
def anchoredPencilRows (n d y : ℕ) (slope : Fˣ)
    (x : Rough F n y) (D : Rough F (n-d) y) :
    Finset (PencilRow F n d y) :=
  (actualRoughRows F n d y slope).filter (fun z=>z.1=x ∧ z.2.1=D)

private theorem anchored_shift_eq (n d y : ℕ) (slope : Fˣ)
    (x : Rough F n y) (D : Rough F (n-d) y) (z : PencilRow F n d y)
    (hz : z ∈ anchoredPencilRows F n d y slope x D) :
    rowShift F n d y slope z =
      pencilShift F n d y slope ⟨x.val,x.2.1⟩ ⟨D.val,D.2.1⟩ z.2.2 := by
  have h := (Finset.mem_filter.1 hz).2
  change z.2.2.val*z.2.1.val-C (slope:F)*z.1.val =
    z.2.2.val*D.val-C (slope:F)*x.val
  rw [h.1,h.2]

private theorem anchored_rows_fixed_shift_unique (n d y : ℕ) (slope : Fˣ)
    (x : Rough F n y) (D : Rough F (n-d) y) (z z' : PencilRow F n d y)
    (hz : z ∈ anchoredPencilRows F n d y slope x D)
    (hz' : z' ∈ anchoredPencilRows F n d y slope x D)
    (hh : rowShift F n d y slope z=rowShift F n d y slope z') : z=z' := by
  have he := (anchored_shift_eq F n d y slope x D z hz).symm.trans
    (hh.trans (anchored_shift_eq F n d y slope x D z' hz'))
  have hJ := pencil_shift_injective F n d y slope ⟨x.val,x.2.1⟩ ⟨D.val,D.2.1⟩ he
  have h := (Finset.mem_filter.1 hz).2
  have h' := (Finset.mem_filter.1 hz').2
  exact Prod.ext (h.1.trans h'.1.symm) (Prod.ext (h.2.trans h'.2.symm) hJ)

/-- A pair of actual anchored genuine pencils using coprime long right
complements can have a nonempty covariance at only one common shift.
When such a shift is given, its row pair is the exact singleton. -/
theorem anchored_coprime_fibres_single_atom
    (n d₁ d₂ y : ℕ) (slope : Fˣ) (hd₁ : d₁≤n) (hd₂ : d₂≤n)
    (hlen : n≤(n-d₁)+(n-d₂))
    (X₁ X₂ : Rough F n y) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (hcop : IsCoprime D₁.val D₂.val)
    (z₁ : PencilRow F n d₁ y) (z₂ : PencilRow F n d₂ y)
    (hz₁ : z₁∈anchoredPencilRows F n d₁ y slope X₁ D₁)
    (hz₂ : z₂∈anchoredPencilRows F n d₂ y slope X₂ D₂)
    (h' : F[X]) (h₁ : rowShift F n d₁ y slope z₁=h') (h₂ : rowShift F n d₂ y slope z₂=h')
    (h : F[X]) :
    coprimeAtShift F n d₁ d₂ y slope
      (anchoredPencilRows F n d₁ y slope X₁ D₁) (anchoredPencilRows F n d₂ y slope X₂ D₂) h =
        if h=h' then {(z₁,z₂)} else ∅ := by
  let S₁ := anchoredPencilRows F n d₁ y slope X₁ D₁
  let S₂ := anchoredPencilRows F n d₂ y slope X₂ D₂
  have ht : (z₁,z₂)∈coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h' := by
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨hz₁,h₁⟩,Finset.mem_filter.2 ⟨hz₂,h₂⟩⟩,?_⟩
    change IsCoprime z₁.2.1.val z₂.2.1.val
    rw [(Finset.mem_filter.1 hz₁).2.2,(Finset.mem_filter.1 hz₂).2.2]
    exact hcop
  let U₁ := (Finset.univ : Finset (Rough F d₁ y)).image
    (pencilShift F n d₁ y slope ⟨X₁.val,X₁.2.1⟩ ⟨D₁.val,D₁.2.1⟩)
  let U₂ := (Finset.univ : Finset (Rough F d₂ y)).image
    (pencilShift F n d₂ y slope ⟨X₂.val,X₂.2.1⟩ ⟨D₂.val,D₂.2.1⟩)
  have hinter : (U₁∩U₂).card≤1 :=
    coprime_pencils_meet_at_most_once F n d₁ d₂ y slope ⟨X₁.val,X₁.2.1⟩ ⟨X₂.val,X₂.2.1⟩
      ⟨D₁.val,D₁.2.1⟩ ⟨D₂.val,D₂.2.1⟩ Finset.univ Finset.univ hd₁ hd₂ hlen hcop
  have hhmem (h : F[X]) (z : ActualPencilPair F n d₁ d₂ y)
      (hz : z∈coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h) : h∈U₁∩U₂ := by
    obtain ⟨he₁,he₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hz).1
    obtain ⟨hS₁,hh₁⟩ := Finset.mem_filter.1 he₁
    obtain ⟨hS₂,hh₂⟩ := Finset.mem_filter.1 he₂
    exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨z.1.2.2,Finset.mem_univ _,
      (anchored_shift_eq F n d₁ y slope X₁ D₁ z.1 hS₁).symm.trans hh₁⟩,
      Finset.mem_image.2 ⟨z.2.2.2,Finset.mem_univ _,
      (anchored_shift_eq F n d₂ y slope X₂ D₂ z.2 hS₂).symm.trans hh₂⟩⟩
  change coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h=_
  by_cases he : h=h'
  · subst h
    rw [ite_eq_left rfl]
    ext z
    constructor
    · intro hz
      obtain ⟨he₁,he₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hz).1
      obtain ⟨hS₁,hh₁⟩ := Finset.mem_filter.1 he₁
      obtain ⟨hS₂,hh₂⟩ := Finset.mem_filter.1 he₂
      exact Finset.mem_singleton.2 (Prod.ext
        (anchored_rows_fixed_shift_unique F n d₁ y slope X₁ D₁ z.1 z₁ hS₁ hz₁ (hh₁.trans h₁.symm))
        (anchored_rows_fixed_shift_unique F n d₂ y slope X₂ D₂ z.2 z₂ hS₂ hz₂ (hh₂.trans h₂.symm)))
    · intro hz
      exact (Finset.mem_singleton.1 hz).symm ▸ ht
  · rw [ite_eq_right he]
    apply Finset.eq_empty_iff_forall_notMem.2
    intro z hz
    exact he (Finset.card_le_one.1 hinter h (hhmem h z hz) h' (hhmem h' (z₁,z₂) ht))

/-- A genuine cross-D anchored block may have exactly the single-shift
atom shape. This is not a free artificial choice of its h profile. -/
theorem genuine_anchored_covariance_atom
    (n d₁ d₂ y : ℕ) (slope : Fˣ) (hd₁ : d₁≤n) (hd₂ : d₂≤n)
    (hlen : n≤(n-d₁)+(n-d₂))
    (X₁ X₂ : Rough F n y) (D₁ : Rough F (n-d₁) y) (D₂ : Rough F (n-d₂) y)
    (hcop : IsCoprime D₁.val D₂.val)
    (z₁ : PencilRow F n d₁ y) (z₂ : PencilRow F n d₂ y)
    (hz₁ : z₁∈anchoredPencilRows F n d₁ y slope X₁ D₁)
    (hz₂ : z₂∈anchoredPencilRows F n d₂ y slope X₂ D₂)
    (a : F[X]) (h₁ : rowShift F n d₁ y slope z₁=a) (h₂ : rowShift F n d₂ y slope z₂=a)
    (g : ActualPencilPair F n d₁ d₂ y→ℝ) :
    genuineCoprimeCovariance F n d₁ d₂ y a slope
      (anchoredPencilRows F n d₁ y slope X₁ D₁) (anchoredPencilRows F n d₂ y slope X₂ D₂) g =
        shiftAtom F n 0
          (((n : ℝ)^2/((Fintype.card F : ℝ)^n*singularSeries F a))^2*g (z₁,z₂) : ℝ) := by
  funext v
  have h := anchored_coprime_fibres_single_atom F n d₁ d₂ y slope hd₁ hd₂ hlen
    X₁ X₂ D₁ D₂ hcop z₁ z₂ hz₁ hz₂ a h₁ h₂ (a+v.val)
  unfold genuineCoprimeCovariance normalizedWindowCoprime shiftAtom
  rw [h]
  by_cases hv : v=0
  · subst v
    simp
  · have hne : a+v.val≠a := by
      intro he
      apply hv
      exact Subtype.ext (add_left_cancel (he.trans (add_zero a).symm))
    simp [hne,hv]

end AnchoredPencils

section FiveRealAtom

open OddTwin.Certs.Quadrature.OrderedUnion.Empirical.CrossDFiveWitness

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Actual original bilinear mark amplitude of a source row in the
finite F5 example. Both original degree weights are 1/3. -/
def fiveRowWeight (z : WitnessRow) : ℝ :=
  (moebius F5 z.2.1.val : ℝ)*(witnessLeftMarkSign z.1.val : ℝ)/9

/-- The witness fixes only the two left anchors and right complements,
not the shift. The genuine marks vary in the two pencils as in the
original experiment. -/
def fiveAnchoredCovariance (A B : Rough F5 3 0) : V F5 3→ℂ :=
  genuineCoprimeCovariance F5 3 1 1 0 X 1
    (anchoredPencilRows F5 3 1 0 1 A Dfirst)
    (anchoredPencilRows F5 3 1 0 1 B Dsecond)
    (fun z=>fiveRowWeight z.1*fiveRowWeight z.2)

private theorem witness_has_nonzero_left_mark (D : Rough F5 2 0)
    (hm : genuineWitnessMass D≠0) :
    ∃ z∈genuineWitnessRows D,witnessLeftMarkSign z.1.val≠0 := by
  by_contra h
  push Not at h
  have he : ∑ z∈genuineWitnessRows D,(witnessLeftMarkSign z.1.val:ℚ)=0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [h z hz,Int.cast_zero]
  exact hm (by simp [genuineWitnessMass,he])

/-- A genuine nonzero signed fixed-anchor block realizes the
single-shift atom, with the true Möbius weights and no shift chosen
by the selection. This uses the earlier exact F5 proof only. -/
theorem five_actual_anchored_atom :
    ∃ A B : Rough F5 3 0,∃ c : ℂ,c≠0 ∧
      fiveAnchoredCovariance A B=shiftAtom F5 3 0 c := by
  obtain ⟨hm₁,hm₂⟩ := genuine_degree_only_transfer_false
  obtain ⟨z₁,hz₁,hw₁⟩ := witness_has_nonzero_left_mark Dfirst (by rw [hm₁]; norm_num)
  obtain ⟨z₂,hz₂,hw₂⟩ := witness_has_nonzero_left_mark Dsecond (by rw [hm₂]; norm_num)
  have hs₁ : z₁∈actualRoughRows F5 3 1 0 1 ∧ rowShift F5 3 1 0 1 z₁=X ∧ z₁.2.1=Dfirst := by
    simpa only [genuineWitnessRows,Finset.mem_filter] using hz₁
  have hs₂ : z₂∈actualRoughRows F5 3 1 0 1 ∧ rowShift F5 3 1 0 1 z₂=X ∧ z₂.2.1=Dsecond := by
    simpa only [genuineWitnessRows,Finset.mem_filter] using hz₂
  have ha₁ : z₁∈anchoredPencilRows F5 3 1 0 1 z₁.1 Dfirst := by
    simp only [anchoredPencilRows,Finset.mem_filter]
    exact ⟨hs₁.1,trivial,hs₁.2.2⟩
  have ha₂ : z₂∈anchoredPencilRows F5 3 1 0 1 z₂.1 Dsecond := by
    simp only [anchoredPencilRows,Finset.mem_filter]
    exact ⟨hs₂.1,trivial,hs₂.2.2⟩
  have hcop := tested_genuine_shift_and_complements.2.2.2.1
  let g (z : ActualPencilPair F5 3 1 1 0) := fiveRowWeight z.1*fiveRowWeight z.2
  let c : ℝ := ((3:ℝ)^2/((Fintype.card F5:ℝ)^3*singularSeries F5 X))^2*g (z₁,z₂)
  have hq : Fintype.card F5=5 := ZMod.card _
  have hμ₁ : moebius F5 z₁.2.1.val=(-1:ℤ) := by
    rw [hs₁.2.2]
    exact tested_genuine_shift_and_complements.2.1.moebius_eq
  have hμ₂ : moebius F5 z₂.2.1.val=(-1:ℤ) := by
    rw [hs₂.2.2]
    exact tested_genuine_shift_and_complements.2.2.1.moebius_eq
  have hwp₁ : fiveRowWeight z₁≠0 := by
    unfold fiveRowWeight
    rw [hμ₁,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div,neg_ne_zero]
    exact div_ne_zero (Int.cast_ne_zero.mpr hw₁) (by norm_num)
  have hwp₂ : fiveRowWeight z₂≠0 := by
    unfold fiveRowWeight
    rw [hμ₂,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div,neg_ne_zero]
    exact div_ne_zero (Int.cast_ne_zero.mpr hw₂) (by norm_num)
  have hser : 0<singularSeries F5 X := singularSeries_pos F5 (by rw [hq]; decide) X_ne_zero
  have hc : c≠0 := by
    change ((3:ℝ)^2/((Fintype.card F5:ℝ)^3*singularSeries F5 X))^2*
      (fiveRowWeight z₁*fiveRowWeight z₂) ≠ 0
    exact mul_ne_zero (by positivity) (mul_ne_zero hwp₁ hwp₂)
  exact ⟨z₁.1,z₂.1,(c:ℂ),Complex.ofReal_ne_zero.mpr hc,
    genuine_anchored_covariance_atom F5 3 1 1 0 1 (by decide) (by decide) (by decide)
      z₁.1 z₂.1 Dfirst Dsecond hcop z₁ z₂ ha₁ ha₂ X hs₁.2.1 hs₂.2.1 g⟩

/-- A concrete sharp high-frequency counterexample with authentic
nonzero signed source coefficients. In this fixed F5 example a
one-coefficient shift window leaves four fifths of the atom at the
original prescribed h, with 100 equally large high modes. -/
theorem five_actual_high_frequency_obstruction :
    ∃ A B : Rough F5 3 0, ∃ c : ℂ,c≠0 ∧
      let f := fiveAnchoredCovariance A B
      let hm : 1≤3 := by decide
      windowHigh F5 1 3 hm f 0=c*(4/5:ℂ) ∧
        (highWindowChars F5 1 3 hm).card=100 ∧
        ∀ χ∈highWindowChars F5 1 3 hm,
          ‖fourier (windowHigh F5 1 3 hm f) χ‖=‖c‖/125 := by
  obtain ⟨A,B,c,hc,hf⟩ := five_actual_anchored_atom
  refine ⟨A,B,c,hc,?_⟩
  have hq : Fintype.card F5=5 := ZMod.card _
  change windowHigh F5 1 3 (by decide) (fiveAnchoredCovariance A B) 0=c*(4/5:ℂ) ∧
    (highWindowChars F5 1 3 (by decide)).card=100 ∧
      ∀ χ∈highWindowChars F5 1 3 (by decide),
        ‖fourier (windowHigh F5 1 3 (by decide) (fiveAnchoredCovariance A B)) χ‖=‖c‖/125
  rw [hf]
  constructor
  · rw [window_high_atom_at_center,hq]
    norm_num
  · constructor
    · rw [high_window_character_rank,hq]
      decide
    · intro χ hχ
      have he := (Finset.mem_filter.1 hχ).2
      rw [window_high_atom_magnitude F5 1 3 (by decide) 0 c χ he,hq]
      norm_num

end FiveRealAtom

end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PencilWindowFourier
