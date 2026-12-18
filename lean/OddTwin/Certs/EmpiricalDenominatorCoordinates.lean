module

public import OddTwin.Certs.EmpiricalPencilCRT
public import OddTwin.Core.ConditionalSmoothingBox
public import OddTwin.Certs.EmpiricalSelectedBand
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Matching denominator coordinates for a prescribed shift. The overfull
CRT block is a product of two true coefficient fibres over one common top
vector, not independence in the full pair of residue spaces. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.DenominatorCoordinates

open Polynomial Finset OddTwin
open OddTwin.ConditionalSmoothingBox
open scoped BigOperators Classical

noncomputable section
variable (F : Type*) [Field F]

private theorem mem_V_mono {a b : ℕ} {X : F[X]} (hX : X∈V F a) (h : a≤b) :
    X∈V F b := Polynomial.mem_degreeLT.2 ((Polynomial.mem_degreeLT.1 hX).trans_le (by exact_mod_cast h))

private theorem residue_box (D z : F[X]) (hD : D.Monic) :
    z %ₘ D∈V F D.natDegree := by
  rw [Polynomial.mem_degreeLT,← degree_eq_natDegree hD.ne_zero]
  exact degree_modByMonic_lt _ hD

private theorem quot_box (D z : F[X]) (hD : D.Monic) (N : ℕ) (hDN : D.natDegree≤N)
    (hz : z∈V F N) : z /ₘ D∈V F (N-D.natDegree) := by
  apply (mem_box_mul_iff hD.ne_zero).1
  have hsmall := mem_V_mono F (residue_box F D z hD) hDN
  have he : D*(z /ₘ D)=z-z %ₘ D := by
    have hh := modByMonic_add_div z D
    linear_combination hh
  rw [he]
  exact (V F N).sub_mem hz hsmall

private theorem box_quot_zero (z : F[X]) (n : ℕ) (hz : z∈V F n) :
    z /ₘ X^n=0 := by
  apply (divByMonic_eq_zero_iff (monic_X_pow n)).2
  simpa only [degree_X_pow] using (Polynomial.mem_degreeLT.1 hz)

theorem box_of_quot_zero (z : F[X]) (n : ℕ) (hz : z /ₘ X^n=0) :
    z∈V F n := by
  apply Polynomial.mem_degreeLT.2
  simpa only [degree_X_pow] using (divByMonic_eq_zero_iff (monic_X_pow n)).1 hz

/-- A monic denominator has an explicit section for the high coefficient
vector after multiplication: divide the target high monomial by it. -/
def highSection (n k : ℕ) (D : F[X]) (H : V F k) : F[X] :=
  (X^n*H.val) /ₘ D

private theorem high_section_mem (n a b k : ℕ) (D : M F b) (H : V F k)
    (hb : b≤n) (he : a+b=n+k) : highSection F n k D.val H∈V F a := by
  have hX : (X^n*H.val)∈V F (n+k) := by
    apply (mem_box_mul_iff (pow_ne_zero _ (X_ne_zero : (X:F[X])≠0))).2
    simpa only [natDegree_X_pow,Nat.add_sub_cancel_left] using H.2
  have hd : D.val.natDegree≤n+k := by rw [D.2.2]; omega
  have hq := quot_box F D.val (X^n*H.val) D.2.1 (n+k) hd hX
  simpa only [highSection,D.2.2,show n+k-b=a by omega] using hq

private theorem high_section_top (n b k : ℕ) (D : M F b) (H : V F k) (hb : b≤n) :
    (D.val*highSection F n k D.val H) /ₘ X^n=H.val := by
  have hsmall : (X^n*H.val) %ₘ D.val∈V F n :=
    mem_V_mono F (residue_box F D.val _ D.2.1) (by rw [D.2.2]; exact hb)
  have hw := modByMonic_add_div (X^n*H.val) D.val
  have he : D.val*highSection F n k D.val H=(X^n*H.val)-(X^n*H.val)%ₘD.val := by
    unfold highSection
    linear_combination hw
  rw [he,sub_divByMonic,mul_divByMonic_cancel_left _ (monic_X_pow n),
    box_quot_zero F _ _ hsmall,sub_zero]

/-- Residue-domain coordinate above a specified top vector H, with
all lower coefficients, of dimension n−deg D, left free. -/
def sideCoordinate (n b k : ℕ) (D : M F b) (H : V F k)
    (P : V F (n-b)) : F[X] :=
  P.val+highSection F n k D.val H

theorem side_coordinate_mem (n a b k : ℕ) (D : M F b) (H : V F k) (P : V F (n-b))
    (hb : b≤n) (he : a+b=n+k) : sideCoordinate F n b k D H P∈V F a :=
  (V F a).add_mem (mem_V_mono F P.2 (by omega)) (high_section_mem F n a b k D H hb he)

theorem side_coordinate_top (n b k : ℕ) (D : M F b) (H : V F k) (P : V F (n-b))
    (hb : b≤n) : (D.val*sideCoordinate F n b k D H P) /ₘ X^n=H.val := by
  have hlow : D.val*P.val∈V F n := (mem_box_mul_iff D.2.1.ne_zero).2
    (by simpa only [D.2.2] using P.2)
  rw [sideCoordinate,mul_add,add_divByMonic,box_quot_zero F _ _ hlow,zero_add,high_section_top F n b k D H hb]

/-- The top-coordinate parametrization is an actual full fibre, not a lower
bound. This also gives its exact degree denominator. -/
def sideFibreEquiv (n a b k : ℕ) (D : M F b) (H : V F k)
    (hb : b≤n) (he : a+b=n+k) :
    V F (n-b) ≃ {R : V F a // ((D.val*R.val) /ₘ X^n)=H.val} where
  toFun P := ⟨⟨sideCoordinate F n b k D H P,side_coordinate_mem F n a b k D H P hb he⟩,
    side_coordinate_top F n b k D H P hb⟩
  invFun R := ⟨R.val.val-highSection F n k D.val H,by
    have hh : (D.val*(R.val.val-highSection F n k D.val H)) /ₘ X^n=0 := by
      rw [mul_sub,sub_divByMonic,R.2,high_section_top F n b k D H hb,sub_self]
    have hd := (mem_box_mul_iff D.2.1.ne_zero).1 (box_of_quot_zero F _ n hh)
    simpa only [D.2.2] using hd⟩
  left_inv P := Subtype.ext (by simp [sideCoordinate])
  right_inv R := Subtype.ext (Subtype.ext (by simp [sideCoordinate]))

private theorem dvd_box_eq_zero (n : ℕ) (D : M F n) (x : F[X]) (hx : x∈V F n)
    (hd : D.val∣x) : x=0 := by
  have hr : x %ₘ D.val=x := (modByMonic_eq_self_iff D.2.1).2 (by
    rw [degree_eq_natDegree D.2.1.ne_zero,D.2.2]
    exact Polynomial.mem_degreeLT.1 hx)
  exact hr.symm.trans ((modByMonic_eq_zero_iff_dvd D.2.1).2 hd)

abbrev Coordinates (n a b k : ℕ) := V F k × (V F (n-b) × V F (n-a))

def mergeCoordinate (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n) (hb : b≤n) (z : Coordinates F n a b k) : V F n := by
  let r₁ := sideCoordinate F n b k D₂ z.1 z.2.1
  let r₂ := sideCoordinate F n a k D₁ (-z.1) z.2.2
  refine ⟨D₂.val*r₁+D₁.val*r₂,box_of_quot_zero F _ n ?_⟩
  rw [add_divByMonic,side_coordinate_top F n b k D₂ z.1 z.2.1 hb,
    side_coordinate_top F n a k D₁ (-z.1) z.2.2 ha]
  exact add_neg_cancel _

set_option maxHeartbeats 900000 in
theorem merge_coordinate_inj (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n) (hb : b≤n) (he : a+b=n+k) (hc : IsCoprime D₁.val D₂.val) :
    Function.Injective (mergeCoordinate F n a b k D₁ D₂ ha hb) := by
  intro z w hh
  let r (z : Coordinates F n a b k) := sideCoordinate F n b k D₂ z.1 z.2.1
  let s (z : Coordinates F n a b k) := sideCoordinate F n a k D₁ (-z.1) z.2.2
  have hz : D₂.val*r z+D₁.val*s z=D₂.val*r w+D₁.val*s w := congrArg Subtype.val hh
  have hd : D₁.val∣D₂.val*(r z-r w) :=
    ⟨s w-s z,by linear_combination hz⟩
  have hd' : D₁.val∣(r z-r w) := hc.dvd_of_dvd_mul_left hd
  have hsmall (z : Coordinates F n a b k) : r z∈V F a :=
    side_coordinate_mem F n a b k D₂ z.1 z.2.1 hb he
  have hr : r z=r w :=
    sub_eq_zero.1 (dvd_box_eq_zero F a D₁ _ ((V F a).sub_mem (hsmall z) (hsmall w)) hd')
  have hs : s z=s w := mul_left_cancel₀ D₁.2.1.ne_zero
    (add_left_cancel (by rwa [hr] at hz))
  have hT (x : Coordinates F n a b k) : (D₂.val*r x) /ₘ X^n=x.1.val :=
    side_coordinate_top F n b k D₂ x.1 x.2.1 hb
  have hH : z.1=w.1 := Subtype.ext
    ((hT z).symm.trans ((congrArg (fun r=>(D₂.val*r) /ₘ X^n) hr).trans (hT w)))
  have hR : z.2.1=w.2.1 := Subtype.ext (add_right_cancel (by
    simpa only [r,sideCoordinate,hH] using hr))
  have hS : z.2.2=w.2.2 := Subtype.ext (add_right_cancel (by
    simpa only [s,sideCoordinate,hH] using hs))
  exact Prod.ext hH (Prod.ext hR hS)

/-- A common top vector and two independent free coefficient boxes
parametrize the entire actual degree-<n coefficient space once. -/
def mergeCoordinateEquiv [Fintype F] (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n) (hb : b≤n) (he : a+b=n+k) (hc : IsCoprime D₁.val D₂.val) :
    Coordinates F n a b k ≃ V F n := by
  let f := mergeCoordinate F n a b k D₁ D₂ ha hb
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).2
  refine ⟨merge_coordinate_inj F n a b k D₁ D₂ ha hb he hc,?_⟩
  simp only [Coordinates,Fintype.card_prod,card_V,← pow_add]
  congr 1
  omega

variable [Fintype F]

theorem side_fibre_card (n a b k : ℕ) (D : M F b) (H : V F k) (hb : b≤n) (he : a+b=n+k) :
    Nat.card {R : V F a // ((D.val*R.val) /ₘ X^n)=H.val}=(Fintype.card F)^(n-b) := by
  rw [← Nat.card_congr (sideFibreEquiv F n a b k D H hb he),Nat.card_eq_fintype_card,card_V]

def leftTestCoordinate (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b)
    (L : F[X]→ℝ) (H : V F k) (P : V F (n-b)) : ℝ :=
  L ((X^n+D₂.val*sideCoordinate F n b k D₂ H P) %ₘ D₁.val)

def rightTestCoordinate (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b) (slope : Fˣ) (h : F[X])
    (R : F[X]→ℝ) (H : V F k) (P : V F (n-a)) : ℝ :=
  R ((affine F slope h (X^n+D₁.val*sideCoordinate F n a k D₁ (-H) P)) %ₘ D₂.val)

set_option maxHeartbeats 950000 in
/-- Coordinatewise factorization of the actual affine fixed-shift product.
The two source tests may carry arbitrary signs and genuine conditioning
within their own residue spaces. The same H is used in both sums. -/
theorem fixed_shift_coordinate_sum (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n) (hb : b≤n) (he : a+b=n+k) (hc : IsCoprime D₁.val D₂.val)
    (slope : Fˣ) (h : F[X]) (L R : F[X]→ℝ) :
    (∑ z : V F n,L ((X^n+z.val) %ₘ D₁.val)*R ((affine F slope h (X^n+z.val)) %ₘ D₂.val)) =
      ∑ H : V F k,
        (∑ P : V F (n-b),leftTestCoordinate F n a b k D₁ D₂ L H P)*
        (∑ P : V F (n-a),rightTestCoordinate F n a b k D₁ D₂ slope h R H P) := by
  let e := mergeCoordinateEquiv F n a b k D₁ D₂ ha hb he hc
  let f (z : V F n) :=
    L ((X^n+z.val) %ₘ D₁.val)*R ((affine F slope h (X^n+z.val)) %ₘ D₂.val)
  let l H P := leftTestCoordinate F n a b k D₁ D₂ L H P
  let r H P := rightTestCoordinate F n a b k D₁ D₂ slope h R H P
  have hf (z : Coordinates F n a b k) : f (e z)=l z.1 z.2.1*r z.1 z.2.2 := by
    let U := sideCoordinate F n b k D₂ z.1 z.2.1
    let V₀ := sideCoordinate F n a k D₁ (-z.1) z.2.2
    change L ((X^n+(D₂.val*U+D₁.val*V₀)) %ₘ D₁.val)*
      R ((affine F slope h (X^n+(D₂.val*U+D₁.val*V₀))) %ₘ D₂.val)=_
    have h₁ : (X^n+(D₂.val*U+D₁.val*V₀)) %ₘ D₁.val=(X^n+D₂.val*U) %ₘ D₁.val :=
      modByMonic_eq_of_dvd_sub D₁.2.1 ⟨V₀,by ring⟩
    have h₂ : (affine F slope h (X^n+(D₂.val*U+D₁.val*V₀))) %ₘ D₂.val=
        (affine F slope h (X^n+D₁.val*V₀)) %ₘ D₂.val := by
      apply modByMonic_eq_of_dvd_sub D₂.2.1
      exact ⟨C (slope:F)*U,by unfold affine; ring⟩
    rw [h₁,h₂]
    rfl
  change (∑ z : V F n,f z)=∑ H : V F k,(∑ P : V F (n-b),l H P)*(∑ P : V F (n-a),r H P)
  calc
    _ = ∑ z : Coordinates F n a b k,f (e z) := (e.sum_comp f).symm
    _ = ∑ z : Coordinates F n a b k,l z.1 z.2.1*r z.1 z.2.2 :=
      sum_congr rfl (fun z _=>hf z)
    _ = _ := by
      simp_rw [Fintype.sum_prod_type]
      refine sum_congr rfl (fun H _=>?_ )
      rw [sum_mul_sum]


/-- Splitting one denominator coordinate alone yields an actual product
box of top vector and free lower coefficients. -/
def sideCoordinateEquiv (n a b k : ℕ) (D : M F b) (hb : b≤n) (he : a+b=n+k) :
    (V F k × V F (n-b)) ≃ V F a := by
  let f (z : V F k × V F (n-b)) : V F a :=
    ⟨sideCoordinate F n b k D z.1 z.2,side_coordinate_mem F n a b k D z.1 z.2 hb he⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_,?_⟩)
  · intro z w hz
    have hv := congrArg (fun x : V F a=>x.val) hz
    change sideCoordinate F n b k D z.1 z.2=sideCoordinate F n b k D w.1 w.2 at hv
    have hH (z : V F k × V F (n-b)) :
        (D.val*sideCoordinate F n b k D z.1 z.2) /ₘ X^n=z.1.val :=
      side_coordinate_top F n b k D z.1 z.2 hb
    have hh : z.1=w.1 := Subtype.ext
      ((hH z).symm.trans ((congrArg (fun s=>(D.val*s) /ₘ X^n) hv).trans (hH w)))
    have hP : z.2.val+highSection F n k D.val w.1=w.2.val+highSection F n k D.val w.1 := by
      simpa only [sideCoordinate,hh] using hv
    exact Prod.ext hh (Subtype.ext (add_right_cancel hP))
  · rw [Fintype.card_prod,card_V,card_V,card_V,← pow_add]
    congr 1
    omega

theorem side_coordinate_equiv_value (n a b k : ℕ) (D : M F b) (hb : b≤n) (he : a+b=n+k)
    (H : V F k) (P : V F (n-b)) :
    (sideCoordinateEquiv F n a b k D hb he (H,P)).val=sideCoordinate F n b k D H P := rfl

/-- The actual conditional denominators are held separately: q^(n-b)
on the left, q^(n-a) on the right, and q^k for matching top vectors. -/
def leftCoordinateMean (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b) (L : F[X]→ℝ)
    (H : V F k) : ℝ :=
  (∑ P : V F (n-b),leftTestCoordinate F n a b k D₁ D₂ L H P)/(Fintype.card F:ℝ)^(n-b)

def rightCoordinateMean (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b) (slope : Fˣ) (h : F[X])
    (R : F[X]→ℝ) (H : V F k) : ℝ :=
  (∑ P : V F (n-a),rightTestCoordinate F n a b k D₁ D₂ slope h R H P)/(Fintype.card F:ℝ)^(n-a)

theorem fixed_shift_coordinate_mean (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n) (hb : b≤n) (he : a+b=n+k) (hc : IsCoprime D₁.val D₂.val)
    (slope : Fˣ) (h : F[X]) (L R : F[X]→ℝ) :
    (∑ z : V F n,L ((X^n+z.val) %ₘ D₁.val)*R ((affine F slope h (X^n+z.val)) %ₘ D₂.val))/
      (Fintype.card F:ℝ)^n =
      (∑ H : V F k,leftCoordinateMean F n a b k D₁ D₂ L H*
        rightCoordinateMean F n a b k D₁ D₂ slope h R H)/(Fintype.card F:ℝ)^k := by
  let q := (Fintype.card F:ℝ)
  have hq : q≠0 := by dsimp [q]; positivity
  have hpow : q^n=q^(n-b)*q^(n-a)*q^k := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  rw [fixed_shift_coordinate_sum F n a b k D₁ D₂ ha hb he hc slope h L R]
  simp_rw [sum_div]
  apply sum_congr rfl
  intro H _
  dsimp only [leftCoordinateMean,rightCoordinateMean]
  rw [show (Fintype.card F:ℝ)^n=q^(n-b)*q^(n-a)*q^k from hpow]
  change ((_ : ℝ)*(_ : ℝ))/(q^(n-b)*q^(n-a)*q^k)=_
  field_simp [hq]
  rfl

/-- The exact fixed-h upper now needs only the two *actual* conditional
square energies, rather than an assumed gain from the raw CRT test. -/
theorem fixed_shift_coordinate_abs_le_conditional_energy (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n) (hb : b≤n) (he : a+b=n+k) (hc : IsCoprime D₁.val D₂.val)
    (slope : Fˣ) (h : F[X]) (L R : F[X]→ℝ) :
    |(∑ z : V F n,L ((X^n+z.val) %ₘ D₁.val)*R ((affine F slope h (X^n+z.val)) %ₘ D₂.val))/
      (Fintype.card F:ℝ)^n| ≤
      (Real.sqrt (∑ H : V F k,(leftCoordinateMean F n a b k D₁ D₂ L H)^2)*
        Real.sqrt (∑ H : V F k,(rightCoordinateMean F n a b k D₁ D₂ slope h R H)^2))/
      (Fintype.card F:ℝ)^k := by
  let l := leftCoordinateMean F n a b k D₁ D₂ L
  let r := rightCoordinateMean F n a b k D₁ D₂ slope h R
  rw [fixed_shift_coordinate_mean F n a b k D₁ D₂ ha hb he hc slope h L R,abs_div,
    abs_of_nonneg (by positivity : (0:ℝ)≤(Fintype.card F:ℝ)^k)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ H : V F k,|l H*r H| := abs_sum_le_sum_abs _ _
    _ = ∑ H : V F k,|l H| * |r H| := sum_congr rfl (fun H _=>abs_mul _ _)
    _ ≤ _ := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt
        (univ : Finset (V F k)) (fun H=>|l H|) (fun H=>|r H|)

/-- Apply the coordinate identity directly to genuinely periodic signed
weights, including an actual Pellet residue-period representation.
The shift and slope are not changed or averaged. -/
theorem fixed_shift_periodic_coordinate_mean (n a b k : ℕ) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n) (hb : b≤n) (he : a+b=n+k) (hc : IsCoprime D₁.val D₂.val)
    (slope : Fˣ) (h : F[X]) (L R : F[X]→ℝ)
    (hL : ∀ x t : F[X], L (x+D₁.val*t)=L x)
    (hR : ∀ x t : F[X], R (x+D₂.val*t)=R x) :
    (∑ z : V F n,L (X^n+z.val)*R (affine F slope h (X^n+z.val)))/(Fintype.card F:ℝ)^n =
      (∑ H : V F k,leftCoordinateMean F n a b k D₁ D₂ L H*
        rightCoordinateMean F n a b k D₁ D₂ slope h R H)/(Fintype.card F:ℝ)^k := by
  have hL' (x : F[X]) : L x=L (x %ₘ D₁.val) := by
    conv_lhs => rw [← modByMonic_add_div x D₁.val]
    exact hL _ _
  have hR' (x : F[X]) : R x=R (x %ₘ D₂.val) := by
    conv_lhs => rw [← modByMonic_add_div x D₂.val]
    exact hR _ _
  calc
    _ = (∑ z : V F n,L ((X^n+z.val) %ₘ D₁.val)*R ((affine F slope h (X^n+z.val)) %ₘ D₂.val))/
      (Fintype.card F:ℝ)^n := by
        congr 1
        exact sum_congr rfl (fun z _=>congrArg₂ (·*·) (hL' _) (hR' _))
    _ = _ := fixed_shift_coordinate_mean F n a b k D₁ D₂ ha hb he hc slope h L R

section TrueFailedBand

open OddTwin.Mark OddTwin.AsymmetricRough SelectedBand

/-- Exact location of the genuinely hard merged correction, not merely
the full ordered band. In particular the empty selected union cannot
be a failed-row contribution, and close heights cannot support failure. -/
theorem true_ordered_failed_margin {u m ε h j ω : ℝ}
    (hb : orderedBand (1-2*u) ε m h j)
    (hf : 1≤m+2*(u+ω)) (hω : ω≤h+j) :
    2*h+ε/2<ω ∧ h+ε/2<j := by
  have hlt := lt_of_not_ge hb.2
  unfold layerCutoff at hlt
  constructor <;> linarith

/-- An actual nonzero clipped selected allocation on the hard side
with no tiny complement must use a genuine medium factor. This
criterion keeps the literal earlier and later active gates. -/
theorem true_failed_allocation_requires_medium {α : Type*} [DecidableEq α]
    (w : α→ℝ) (hw : ∀ x,0≤w x) (A B : Finset α)
    (u m ε h j Δ η : ℝ) (he : 0<ε) (hh : 0≤h)
    (hb : orderedBand (1-2*u) ε m h j)
    (hf : 1≤m+2*(u+mass w (A∪B)))
    (hA : layerCoeff w h Δ A≠0) (hB : layerCoeff w j Δ B≠0)
    (hη : ∀ p∈A∪B,η≤w p) :
    2*h+ε/2<mass w (A∪B) ∧ h+ε/2<j ∧
      ∃ p∈A∪B,η≤w p ∧ w p<max h j := by
  have hNZ (x : ℝ) (S : Finset α) (hn : layerCoeff w x Δ S≠0) : mass w S<x := by
    by_contra! hbad
    apply hn
    simp [layerCoeff,sieveRamp,max_eq_left (sub_nonpos.2 hbad)]
  have hA' := hNZ h A hA
  have hB' := hNZ j B hB
  have hM := mark_mass_union_le w hw A B
  have hM' : mass w (A∪B)≤h+j := by linarith only [hM,hA',hB']
  have hs := true_ordered_failed_margin hb hf hM'
  have hne : (A∪B).Nonempty := by
    by_contra! hn
    have hz : mass w (A∪B)=0 := by simp [hn,mass]
    linarith only [hs.1,hz,he,hh]
  obtain ⟨p,hp⟩ := hne
  refine ⟨hs.1,hs.2,p,hp,hη p hp,?_⟩
  rcases mem_union.1 hp with hpa|hpb
  · exact ((single_le_sum (fun x _=>hw x) hpa).trans_lt hA').trans_le (le_max_left _ _)
  · exact ((single_le_sum (fun x _=>hw x) hpb).trans_lt hB').trans_le (le_max_right _ _)

end TrueFailedBand

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.DenominatorCoordinates

