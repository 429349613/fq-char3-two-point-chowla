module

public import OddTwin.Core.CartierFactoredAnchors
import all OddTwin.Core.LocalDerivativeJets
import Mathlib.Tactic

/-!
# Short residue/leading-coefficient map on a balanced logarithmic class

The projection is the actual polynomial remainder modulo I and
quotient by the monomial at the top cut. Its kernel on the logarithmic
class is precisely I times the cut-down logarithmic box. Two balanced
box counts consequently imply surjectivity onto every short datum
and an exact common affine fibre size. The needed balanced counts
are premises of the balanced version.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierExactSourceSlice (mem_box_mul_iff)
open OddTwin.CartierFactoredAnchors (ProductAnchoredFactors exists_product_anchored_factor
  product_anchors_iff_factor_anchors log_derivative_on_anchored_difference)

noncomputable section

namespace OddTwin.CartierBalancedLogShort

variable {F : Type*} [Field F]

/-- The actual finite logarithmic-derivative class intersected with
the degree-less-than-n homogeneous box. No unit restriction is made. -/
def logBox (B c : F[X]) (n : ℕ) : AddSubgroup (V F n) where
  carrier := {Y | B ∣ Y.val.derivative-c*Y.val}
  zero_mem' := by simp
  add_mem' {Y Z} hY hZ := by
    change B ∣ (Y.val+Z.val).derivative-c*(Y.val+Z.val)
    rw [derivative_add, show Y.val.derivative+Z.val.derivative-c*(Y.val+Z.val) =
      (Y.val.derivative-c*Y.val)+(Z.val.derivative-c*Z.val) by ring]
    exact dvd_add hY hZ
  neg_mem' {Y} hY := by
    change B ∣ (-Y.val).derivative-c*(-Y.val)
    rw [show (-Y.val).derivative-c*(-Y.val) = -(Y.val.derivative-c*Y.val) by
      simp only [derivative_neg]; ring]
    exact dvd_neg.mpr hY

/-- Ordinary short data consists of the actual residue and the
specified window of leading coefficients, in polynomial form. -/
abbrev ShortData (I : F[X]) (top : ℕ) := V F I.natDegree × V F top

theorem div_X_pow_mem_top {Y : F[X]} {n top : ℕ} (hY : Y ∈ V F n) (ht : top ≤ n) :
    Y /ₘ ((Polynomial.X : F[X])^(n-top)) ∈ V F top := by
  by_cases hz : top=0
  · subst top
    have hq : Y /ₘ X^(n-0) = 0 := (divByMonic_eq_zero_iff (monic_X_pow (n-0))).mpr (by
      rw [degree_X_pow, Nat.sub_zero]
      exact Polynomial.mem_degreeLT.mp hY)
    rw [hq]
    exact (V F 0).zero_mem
  · by_cases h0 : Y=0
    · rw [h0, zero_divByMonic]
      exact (V F top).zero_mem
    · have hd := (natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hY)
      apply Polynomial.mem_degreeLT.mpr
      apply (degree_le_of_natDegree_le le_rfl).trans_lt
      rw [Nat.cast_lt, natDegree_divByMonic _ (monic_X_pow (n-top)), natDegree_X_pow]
      omega

/-- Additive linearity of the two actual finite projections. -/
def shortDataHom (I : F[X]) (hI : I.Monic) (n top : ℕ) (ht : top ≤ n) :
    V F n →+ ShortData I top where
  toFun Y := ⟨⟨Y.val %ₘ I,Polynomial.mem_degreeLT.mpr
    (by rw [← degree_eq_natDegree hI.ne_zero]; exact degree_modByMonic_lt Y.val hI)⟩,
    ⟨Y.val /ₘ X^(n-top),div_X_pow_mem_top Y.property ht⟩⟩
  map_zero' := Prod.ext (Subtype.ext (zero_modByMonic _)) (Subtype.ext (zero_divByMonic _))
  map_add' Y Z := Prod.ext (Subtype.ext (add_modByMonic Y.val Z.val))
    (Subtype.ext (add_divByMonic Y.val Z.val))

/-- The exact kernel condition, before any logarithmic restriction. -/
theorem shortDataHom_eq_zero_iff {I : F[X]} (hI : I.Monic) {n top : ℕ} (ht : top ≤ n) (Y : V F n) :
    shortDataHom I hI n top ht Y = 0 ↔ I ∣ Y.val ∧ Y.val ∈ V F (n-top) := by
  have hq : Y.val /ₘ X^(n-top)=0 ↔ Y.val ∈ V F (n-top) := by
    rw [divByMonic_eq_zero_iff (monic_X_pow (n-top)), degree_X_pow, Polynomial.mem_degreeLT]
  constructor
  · intro hh
    exact ⟨(modByMonic_eq_zero_iff_dvd hI).mp (congrArg
      (fun t : ShortData I top => t.1.val) hh), hq.mp (congrArg
      (fun t : ShortData I top => t.2.val) hh)⟩
  · rintro ⟨hdiv, htop⟩
    exact Prod.ext (Subtype.ext ((modByMonic_eq_zero_iff_dvd hI).mpr hdiv)) (Subtype.ext (hq.mpr htop))

/-- Equality in the actual short projection is exactly agreement
modulo I and in all prescribed high coefficients. -/
theorem shortDataHom_eq_iff_diff {I : F[X]} (hI : I.Monic) {n top : ℕ} (ht : top ≤ n)
    (Y Z : V F n) :
    shortDataHom I hI n top ht Y = shortDataHom I hI n top ht Z ↔
      I ∣ Y.val-Z.val ∧ Y.val-Z.val ∈ V F (n-top) := by
  rw [← sub_eq_zero, ← map_sub, shortDataHom_eq_zero_iff hI ht]
  rfl

/-- Restriction of the short-data map to a fixed logarithmic class
of differences. -/
def logShortDataHom (B c I : F[X]) (hI : I.Monic) (n top : ℕ) (ht : top ≤ n) :
    logBox B c n →+ ShortData I top :=
  (shortDataHom I hI n top ht).comp (logBox B c n).subtype

theorem mem_V_mono {n m : ℕ} {Y : F[X]} (hY : Y ∈ V F n) (hnm : n ≤ m) :
    Y ∈ V F m := Polynomial.mem_degreeLT.mpr
  ((Polynomial.mem_degreeLT.mp hY).trans_le (by exact_mod_cast hnm))

theorem log_mul_zero_derivative_iff {B c I Z : F[X]} (hBI : IsCoprime B I)
    (hI' : I.derivative=0) :
    B ∣ (I*Z).derivative-c*(I*Z) ↔ B ∣ Z.derivative-c*Z := by
  have h0 := log_derivative_on_anchored_difference (c := c) (Z := Z) hBI hI' (Y₀ := 0) (by simp)
  simpa only [zero_add] using h0

/-- Exact kernel parametrization, using the derivative-zero short
modulus and its coprimality to the logarithmic denominator. -/
def logShortKernelEquiv {B c I : F[X]} (hI : I.Monic) (hI' : I.derivative=0) (hBI : IsCoprime B I)
    {n top : ℕ} (hi : I.natDegree+top ≤ n) :
    logBox B c (n-top-I.natDegree) ≃
      (logShortDataHom B c I hI n top (by omega)).ker := by
  let ht : top ≤ n := by omega
  let m := n-top-I.natDegree
  let f := logShortDataHom B c I hI n top ht
  have hcut : I.natDegree+m=n-top := by dsimp [m]; omega
  let e (Z : logBox B c m) : f.ker := by
    have hz : I*Z.val.val ∈ V F (n-top) := by
      have hh := (mem_box_mul_iff hI.ne_zero m).mpr Z.val.property
      rwa [hcut] at hh
    let Y : V F n := ⟨I*Z.val.val,mem_V_mono hz (Nat.sub_le _ _)⟩
    let U : logBox B c n := ⟨Y,(log_mul_zero_derivative_iff hBI hI').mpr Z.property⟩
    exact ⟨U,(shortDataHom_eq_zero_iff hI ht Y).mpr ⟨dvd_mul_right _ _,hz⟩⟩
  refine Equiv.ofBijective e ⟨?_,?_⟩
  · intro Z W hZW
    have hv := congrArg (fun Y : f.ker => Y.val.val.val) hZW
    change I*Z.val.val=I*W.val.val at hv
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hI.ne_zero hv))
  · intro Y
    have hY := (shortDataHom_eq_zero_iff hI ht Y.val.val).mp Y.property
    obtain ⟨Z,hZ⟩ := hY.1
    have hb : I*Z ∈ V F (I.natDegree+m) := by
      rw [hcut, ← hZ]
      exact hY.2
    have hZbox := (mem_box_mul_iff hI.ne_zero m).mp hb
    have hZlog : B ∣ Z.derivative-c*Z :=
      (log_mul_zero_derivative_iff hBI hI').mp
        (Eq.mp (congrArg (fun P : F[X] => B ∣ P.derivative-c*P) hZ) Y.val.property)
    exact ⟨⟨⟨Z,hZbox⟩,hZlog⟩, Subtype.ext (Subtype.ext (Subtype.ext hZ.symm))⟩

/-- Homogeneous logarithmic differences translate bijectively to
the monic logarithmic class about any fixed monic reference. -/
def monicLogBoxEquiv (B c : F[X]) {h : ℕ} (Y₀ : M F h)
    (h₀ : B ∣ Y₀.val.derivative-c*Y₀.val) :
    logBox B c h ≃ {Y : M F h // B ∣ Y.val.derivative-c*Y.val} := by
  let e := (Polynomial.monicEquivDegreeLT (R := F) h).symm
  let z₀ := e.symm Y₀
  have hAz : Y₀.val = (Polynomial.X : F[X])^h+z₀.val :=
    (congrArg Subtype.val (e.apply_symm_apply Y₀)).symm
  let E := (Equiv.addLeft z₀).trans e
  refine E.subtypeEquiv ?_
  intro z
  have hz : (E z).val = Y₀.val+z.val := by
    change (Polynomial.X : F[X])^h+(z₀.val+z.val) = Y₀.val+z.val
    rw [hAz,add_assoc]
  change B ∣ z.val.derivative-c*z.val ↔ B ∣ (E z).val.derivative-c*(E z).val
  rw [hz, show (Y₀.val+z.val).derivative-c*(Y₀.val+z.val) =
    (Y₀.val.derivative-c*Y₀.val)+(z.val.derivative-c*z.val) by
      simp only [derivative_add]; ring]
  exact ⟨dvd_add h₀, fun hh => by simpa only [add_sub_cancel_left] using dvd_sub hh h₀⟩

/-- The above translation changes the polynomial by exactly its
chosen homogeneous direction. -/
theorem monicLogBoxEquiv_apply_val (B c : F[X]) {h : ℕ} (Y₀ : M F h)
    (h₀ : B ∣ Y₀.val.derivative-c*Y₀.val) (Z : logBox B c h) :
    (monicLogBoxEquiv B c Y₀ h₀ Z).val.val = Y₀.val+Z.val.val := by
  let e := (Polynomial.monicEquivDegreeLT (R := F) h).symm
  let z₀ := e.symm Y₀
  have hh : Y₀.val = (Polynomial.X : F[X])^h+z₀.val :=
    (congrArg Subtype.val (e.apply_symm_apply Y₀)).symm
  change (Polynomial.X : F[X])^h+(z₀.val+Z.val.val) = Y₀.val+Z.val.val
  rw [hh,add_assoc]

section Counts

variable [Fintype F]

/-- Balanced dimensions of the full and cut logarithmic boxes
suffice for surjectivity onto all actual finite and leading data,
not just those that happen to meet the class. -/
theorem balanced_logShort_surjective {B c I : F[X]} (hI : I.Monic) (hI' : I.derivative=0)
    (hBI : IsCoprime B I) {n top : ℕ} (hi : I.natDegree+top+B.natDegree ≤ n)
    (hfull : Nat.card (logBox B c n) = (Fintype.card F)^(n-B.natDegree))
    (hcut : Nat.card (logBox B c (n-top-I.natDegree)) =
      (Fintype.card F)^(n-top-I.natDegree-B.natDegree)) :
    Function.Surjective (logShortDataHom B c I hI n top (by omega)) := by
  let f := logShortDataHom B c I hI n top (by omega)
  have hk : Nat.card f.ker = (Fintype.card F)^(n-top-I.natDegree-B.natDegree) :=
    (Nat.card_congr (logShortKernelEquiv (c := c) hI hI' hBI (by omega)).symm).trans hcut
  have ht : Nat.card (ShortData I top) = (Fintype.card F)^(I.natDegree+top) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := V F I.natDegree),
      Nat.card_eq_fintype_card (α := V F top), card_V,card_V, pow_add]
  have hr := AddSubgroup.card_ker_mul_card_range f
  have hh : Nat.card f.ker*Nat.card (ShortData I top) = Nat.card (logBox B c n) := by
    rw [hk,ht,hfull, ← pow_add]
    congr 1
    omega
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.eq_top_of_card_eq
  exact Nat.eq_of_mul_eq_mul_left (by rw [hk]; exact Nat.pow_pos Fintype.card_pos) (hr.trans hh.symm)

/-- Every actual short-data value in a balanced logarithmic class has
the exact common unweighted fibre size. -/
theorem card_balanced_logShort_fibre {B c I : F[X]} (hI : I.Monic) (hI' : I.derivative=0)
    (hBI : IsCoprime B I) {n top : ℕ} (hi : I.natDegree+top+B.natDegree ≤ n)
    (hfull : Nat.card (logBox B c n) = (Fintype.card F)^(n-B.natDegree))
    (hcut : Nat.card (logBox B c (n-top-I.natDegree)) =
      (Fintype.card F)^(n-top-I.natDegree-B.natDegree)) (v : ShortData I top) :
    Nat.card {Y : logBox B c n // logShortDataHom B c I hI n top (by omega) Y = v} =
      (Fintype.card F)^(n-top-I.natDegree-B.natDegree) := by
  let f := logShortDataHom B c I hI n top (by omega)
  obtain ⟨Y,hY⟩ := balanced_logShort_surjective hI hI' hBI hi hfull hcut v
  rw [Nat.card_congr (OddTwin.LocalDerivativeJets.addFiberEquivKer f Y hY),
    ← Nat.card_congr (logShortKernelEquiv hI hI' hBI (by omega)), hcut]

/-- Conditional on balanced counts, every actual pair of ordinary
product anchors has the exact expected logarithmic-class cardinality.
Here the chosen complementary class is c; this result itself does not
discard any Cartier or weighted test. -/
theorem card_actual_anchored_log_class {B c I : F[X]} {l h top : ℕ}
    (X : M F l) (K₀ : M F (l+h)) (Y₀ : M F h)
    (h₀ : B ∣ Y₀.val.derivative-c*Y₀.val)
    (hI : I.Monic) (hI' : I.derivative=0) (hBI : IsCoprime B I) (hIX : IsCoprime I X.val)
    (hi : I.natDegree+top+B.natDegree ≤ h)
    (hfull : Nat.card (logBox B c h) = (Fintype.card F)^(h-B.natDegree))
    (hcut : Nat.card (logBox B c (h-top-I.natDegree)) =
      (Fintype.card F)^(h-top-I.natDegree-B.natDegree)) :
    Nat.card {Y : ProductAnchoredFactors X K₀ I (h-top) //
      B ∣ Y.val.val.derivative-c*Y.val.val} =
    (Fintype.card F)^(h-top-I.natDegree-B.natDegree) := by
  let ht : top ≤ h := by omega
  obtain ⟨Yref⟩ := exists_product_anchored_factor X K₀ hI hIX (m := h-top)
    (by omega) (Nat.sub_le _ _)
  let D : V F h := ⟨Yref.val.val-Y₀.val, by
    have hv := (V F h).sub_mem ((mem_M_iff_sub_X_pow_mem_V F).mp Yref.val.property)
      ((mem_M_iff_sub_X_pow_mem_V F).mp Y₀.property)
    convert hv using 1
    ring⟩
  let d := shortDataHom I hI h top ht D
  let e := monicLogBoxEquiv B c Y₀ h₀
  let P (Y : {Y : M F h // B ∣ Y.val.derivative-c*Y.val}) : Prop :=
    I ∣ X.val*Y.val.val-K₀.val ∧ X.val*Y.val.val-K₀.val ∈ V F (l+(h-top))
  have hh (Z : logBox B c h) :
      logShortDataHom B c I hI h top ht Z = d ↔ P (e Z) := by
    change shortDataHom I hI h top ht Z.val = shortDataHom I hI h top ht D ↔ P (e Z)
    dsimp only [P]
    rw [shortDataHom_eq_iff_diff hI ht, product_anchors_iff_factor_anchors X K₀ Yref hIX]
    rw [monicLogBoxEquiv_apply_val]
    rw [show Y₀.val+Z.val.val-Yref.val.val=Z.val.val-D.val by dsimp only [D]; ring]
  let ee := e.subtypeEquiv hh
  let ed : {Y : {Y : M F h // B ∣ Y.val.derivative-c*Y.val} // P Y} ≃
      {Y : ProductAnchoredFactors X K₀ I (h-top) // B ∣ Y.val.val.derivative-c*Y.val.val} := {
    toFun := fun Y => ⟨⟨Y.val.val,Y.property⟩,Y.val.property⟩
    invFun := fun Y => ⟨⟨Y.val.val,Y.property⟩,Y.val.property⟩
    left_inv := fun Y => by cases Y; rfl
    right_inv := fun Y => by cases Y; rfl }
  rw [← Nat.card_congr (ee.trans ed)]
  exact card_balanced_logShort_fibre hI hI' hBI hi hfull hcut d

end Counts

end OddTwin.CartierBalancedLogShort
