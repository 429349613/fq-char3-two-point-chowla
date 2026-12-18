module

public import OddTwin.Certs.EmpiricalDenominatorCoordinates
import Mathlib.Tactic

/-! A common denominator is conditioned on literally before the remaining
coprime coordinate decomposition. This isolates the shared active residue
without changing the prescribed shift. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.SharedDenominatorCoordinates

open Polynomial Finset OddTwin DenominatorCoordinates
open OddTwin.ConditionalSmoothingBox OddTwin.MinimalPrimeStrip
open scoped BigOperators Classical

noncomputable section
variable (F : Type*) [Field F]

theorem monoBox {r s : ℕ} {z : F[X]} (hz : z∈V F r) (h : r≤s) :
    z∈V F s :=
  Polynomial.mem_degreeLT.2 ((Polynomial.mem_degreeLT.1 hz).trans_le (by exact_mod_cast h))

theorem smallRem (g : ℕ) (G : M F g) (x : F[X]) : x %ₘ G.val∈V F g := by
  apply Polynomial.mem_degreeLT.2
  simpa only [degree_eq_natDegree G.2.1.ne_zero,G.2.2] using degree_modByMonic_lt x G.2.1

theorem divSmall (n g : ℕ) (G : M F g) (hg : g≤n) (x : V F n) :
    x.val /ₘ G.val∈V F (n-g) := by
  have he : G.val*(x.val /ₘ G.val)=x.val-x.val %ₘ G.val := by
    have h := modByMonic_add_div x.val G.val
    linear_combination h
  have hTop : G.val*(x.val /ₘ G.val)∈V F n := by
    rw [he]
    exact (V F n).sub_mem x.2 (monoBox F (smallRem F g G _) hg)
  simpa only [G.2.2] using (mem_box_mul_iff G.2.1.ne_zero).1 hTop

/-- Condition once on the common residue, with the genuine monic
division quotient and exact remaining coefficient box. -/
def sharedBoxEquiv (n g : ℕ) (G : M F g) (hg : g≤n) : (V F g × V F (n-g)) ≃ V F n where
  toFun p := ⟨p.1.val+G.val*p.2.val,(V F n).add_mem (monoBox F p.1.2 hg)
    ((mem_box_mul_iff G.2.1.ne_zero).2 (by simpa only [G.2.2] using p.2.2))⟩
  invFun x := (⟨x.val %ₘ G.val,smallRem F g G x.val⟩,⟨x.val /ₘ G.val,divSmall F n g G hg x⟩)
  left_inv p := by
    have hSmall : p.1.val.degree<G.val.degree := by
      rw [degree_eq_natDegree G.2.1.ne_zero,G.2.2]
      exact Polynomial.mem_degreeLT.1 p.1.2
    apply Prod.ext
    · apply Subtype.ext
      change (p.1.val+G.val*p.2.val) %ₘ G.val=p.1.val
      rw [add_modByMonic,(modByMonic_eq_self_iff G.2.1).2 hSmall,self_mul_modByMonic G.2.1,add_zero]
    · apply Subtype.ext
      change (p.1.val+G.val*p.2.val) /ₘ G.val=p.2.val
      rw [add_divByMonic,(divByMonic_eq_zero_iff G.2.1).2 hSmall,
        mul_divByMonic_cancel_left _ G.2.1,zero_add]
  right_inv z := Subtype.ext (modByMonic_add_div z.val G.val)

theorem shared_box_value (n g : ℕ) (G : M F g) (hg : g≤n) (C : V F g) (z : V F (n-g)) :
    (sharedBoxEquiv F n g G hg (C,z)).val=C.val+G.val*z.val := rfl

def sharedLeftTest (n g a : ℕ) (G : M F g) (D₁ : M F a) (L : F[X]→ℝ)
    (C : V F g) (z : F[X]) : ℝ :=
  L ((X^n+C.val+G.val*z) %ₘ (G.val*D₁.val))

def sharedRightTest (n g b : ℕ) (G : M F g) (D₂ : M F b) (slope : Fˣ) (h : F[X])
    (R : F[X]→ℝ) (C : V F g) (z : F[X]) : ℝ :=
  R ((affine F slope h (X^n+C.val+G.val*z)) %ₘ (G.val*D₂.val))

theorem shared_left_test_residue (n g a : ℕ) (G : M F g) (D₁ : M F a) (L : F[X]→ℝ)
    (C : V F g) (z : F[X]) :
    sharedLeftTest F n g a G D₁ L C z =
      sharedLeftTest F n g a G D₁ L C (z %ₘ D₁.val) := by
  unfold sharedLeftTest
  apply congrArg L
  apply modByMonic_eq_of_dvd_sub (G.2.1.mul D₁.2.1)
  obtain ⟨u,hu⟩ := (dvd_neg.2 (dvd_modByMonic_sub z D₁.val) :
    D₁.val∣-(z %ₘ D₁.val-z))
  refine ⟨u,?_⟩
  linear_combination G.val*hu

theorem shared_right_test_residue (n g b : ℕ) (G : M F g) (D₂ : M F b) (slope : Fˣ) (h : F[X])
    (R : F[X]→ℝ) (C : V F g) (z : F[X]) :
    sharedRightTest F n g b G D₂ slope h R C z =
      sharedRightTest F n g b G D₂ slope h R C (z %ₘ D₂.val) := by
  unfold sharedRightTest
  apply congrArg R
  apply modByMonic_eq_of_dvd_sub (G.2.1.mul D₂.2.1)
  obtain ⟨u,hu⟩ := (dvd_neg.2 (dvd_modByMonic_sub z D₂.val) :
    D₂.val∣-(z %ₘ D₂.val-z))
  refine ⟨Polynomial.C (slope:F)*u,?_⟩
  unfold affine
  linear_combination Polynomial.C (slope:F)*G.val*hu

variable [Fintype F]

/-- Exact actual fixed-h decomposition before any shared-coordinate
estimate. The remaining primes need no longer carry the common factor. -/
theorem shared_fixed_shift_conditioned_sum (n g a b : ℕ) (hg : g≤n)
    (G : M F g) (D₁ : M F a) (D₂ : M F b) (slope : Fˣ) (h : F[X]) (L R : F[X]→ℝ) :
    (∑ X₀ : V F n,L ((X^n+X₀.val) %ₘ (G.val*D₁.val))*
      R ((affine F slope h (X^n+X₀.val)) %ₘ (G.val*D₂.val))) =
      ∑ C : V F g,∑ z : V F (n-g),
        sharedLeftTest F n g a G D₁ L C (z.val %ₘ D₁.val)*
        sharedRightTest F n g b G D₂ slope h R C (z.val %ₘ D₂.val) := by
  let f (X₀ : V F n) := L ((X^n+X₀.val) %ₘ (G.val*D₁.val))*
      R ((affine F slope h (X^n+X₀.val)) %ₘ (G.val*D₂.val))
  calc
    _ = ∑ p : V F g × V F (n-g),f (sharedBoxEquiv F n g G hg p) :=
      ((sharedBoxEquiv F n g G hg).sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl (fun C _=>sum_congr rfl (fun z _=>?_))
      rw [← shared_left_test_residue F n g a G D₁ L C z.val,
        ← shared_right_test_residue F n g b G D₂ slope h R C z.val]
      dsimp only [f,sharedLeftTest,sharedRightTest]
      rw [shared_box_value,add_assoc]

/-- Removing the monic base from the coprime decomposition gives exactly
the two remainders of the common-residue-conditioned row. -/
theorem raw_denominator_coordinate_sum (n a b k : ℕ) (A : M F a) (B : M F b)
    (ha : a≤n) (hb : b≤n) (he : a+b=n+k) (hc : IsCoprime A.val B.val) (L R : F[X]→ℝ) :
    (∑ z : V F n,L (z.val %ₘ A.val)*R (z.val %ₘ B.val)) =
      ∑ H : V F k,
        (∑ U : V F (n-b),L ((B.val*sideCoordinate F n b k B H U) %ₘ A.val))*
        (∑ V₀ : V F (n-a),R ((A.val*sideCoordinate F n a k A (-H) V₀) %ₘ B.val)) := by
  let e := mergeCoordinateEquiv F n a b k A B ha hb he hc
  let f (z : V F n) := L (z.val %ₘ A.val)*R (z.val %ₘ B.val)
  have hh (z : Coordinates F n a b k) :
      f (e z)=L ((B.val*sideCoordinate F n b k B z.1 z.2.1) %ₘ A.val)*
        R ((A.val*sideCoordinate F n a k A (-z.1) z.2.2) %ₘ B.val) := by
    change L ((B.val*sideCoordinate F n b k B z.1 z.2.1+
      A.val*sideCoordinate F n a k A (-z.1) z.2.2) %ₘ A.val)*
      R ((B.val*sideCoordinate F n b k B z.1 z.2.1+
      A.val*sideCoordinate F n a k A (-z.1) z.2.2) %ₘ B.val)=_
    rw [add_modByMonic,add_modByMonic,self_mul_modByMonic A.2.1,self_mul_modByMonic B.2.1,
      add_zero,zero_add]
  calc
    _ = ∑ z : Coordinates F n a b k,f (e z) := (e.sum_comp f).symm
    _ = _ := by
      simp_rw [hh]
      simp_rw [Fintype.sum_prod_type]
      exact sum_congr rfl (fun H _=>by rw [sum_mul_sum])

/-- Shared-factor version of the actual prescribed-shift correlation
identity. Each common residue has independent raw-coordinate lower
boxes over a matched top vector, not independent full denominators. -/
theorem shared_fixed_shift_coordinate_sum (n g a b k : ℕ) (hg : g≤n)
    (G : M F g) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n-g) (hb : b≤n-g) (he : a+b=(n-g)+k) (hc : IsCoprime D₁.val D₂.val)
    (slope : Fˣ) (h : F[X]) (L R : F[X]→ℝ) :
    (∑ X₀ : V F n,L ((X^n+X₀.val) %ₘ (G.val*D₁.val))*
      R ((affine F slope h (X^n+X₀.val)) %ₘ (G.val*D₂.val))) =
      ∑ C : V F g,∑ H : V F k,
        (∑ U : V F ((n-g)-b),sharedLeftTest F n g a G D₁ L C
          ((D₂.val*sideCoordinate F (n-g) b k D₂ H U) %ₘ D₁.val))*
        (∑ V₀ : V F ((n-g)-a),sharedRightTest F n g b G D₂ slope h R C
          ((D₁.val*sideCoordinate F (n-g) a k D₁ (-H) V₀) %ₘ D₂.val)) := by
  rw [shared_fixed_shift_conditioned_sum F n g a b hg G D₁ D₂ slope h L R]
  exact sum_congr rfl (fun C _=>raw_denominator_coordinate_sum F (n-g) a b k D₁ D₂ ha hb he hc
    (sharedLeftTest F n g a G D₁ L C) (sharedRightTest F n g b G D₂ slope h R C))

private theorem divide_double_sum {A B : Type*} [Fintype A] [Fintype B]
    (f : A→B→ℝ) (c : ℝ) :
    (∑ a : A,∑ b : B,f a b)/c=∑ a : A,∑ b : B,f a b/c := by
  rw [sum_div]
  exact sum_congr rfl (fun a _=>sum_div univ (f a) c)

/-- Exact normalized shared quotient: q^g for the actual common
coordinate, q^k for matched top coefficients, and the two lower-box
denominators. No presumed cancellation in the shared coordinate. -/
theorem shared_fixed_shift_coordinate_mean (n g a b k : ℕ) (hg : g≤n)
    (G : M F g) (D₁ : M F a) (D₂ : M F b)
    (ha : a≤n-g) (hb : b≤n-g) (he : a+b=(n-g)+k) (hc : IsCoprime D₁.val D₂.val)
    (slope : Fˣ) (h : F[X]) (L R : F[X]→ℝ) :
    (∑ X₀ : V F n,L ((X^n+X₀.val) %ₘ (G.val*D₁.val))*
      R ((affine F slope h (X^n+X₀.val)) %ₘ (G.val*D₂.val)))/(Fintype.card F:ℝ)^n =
      (∑ C : V F g,∑ H : V F k,
        ((∑ U : V F ((n-g)-b),sharedLeftTest F n g a G D₁ L C
          ((D₂.val*sideCoordinate F (n-g) b k D₂ H U) %ₘ D₁.val))/(Fintype.card F:ℝ)^((n-g)-b))*
        ((∑ V₀ : V F ((n-g)-a),sharedRightTest F n g b G D₂ slope h R C
          ((D₁.val*sideCoordinate F (n-g) a k D₁ (-H) V₀) %ₘ D₂.val))/(Fintype.card F:ℝ)^((n-g)-a)))/
      (Fintype.card F:ℝ)^(g+k) := by
  let q := (Fintype.card F:ℝ)
  have hq : q≠0 := by dsimp [q]; positivity
  have hpow : q^n=q^(n-g-b)*q^(n-g-a)*q^(g+k) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  rw [shared_fixed_shift_coordinate_sum F n g a b k hg G D₁ D₂ ha hb he hc slope h L R]
  simp_rw [divide_double_sum]
  refine sum_congr rfl (fun C _=>sum_congr rfl (fun H _=>?_))
  rw [show (Fintype.card F:ℝ)^n=q^(n-g-b)*q^(n-g-a)*q^(g+k) from hpow]
  dsimp only [q]
  field_simp [hq]

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.SharedDenominatorCoordinates

