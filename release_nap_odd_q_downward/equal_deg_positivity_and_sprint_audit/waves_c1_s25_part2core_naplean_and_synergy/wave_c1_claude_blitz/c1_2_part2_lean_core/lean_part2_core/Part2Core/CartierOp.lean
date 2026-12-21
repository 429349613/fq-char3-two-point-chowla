import Part2Core.CartierDual
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Perfect

/-!
# The Cartier operator on polynomials (Author: nap)

`Part2Core.CartierTheta` and `Part2Core.CartierDual` phrase `lem:row-car-dual`
(`hexagon:2612.01695v1`, L2899-2965) through the `(p-1)`-st derivative, which makes sense
over every commutative ring of characteristic `p`.  This file connects that form with the
operator of the paper, `Car(∑_{i<p} t^i x_i^p) = x_{p-1}`, over a perfect field `K` of
characteristic `p` (for instance a finite field):

* `cartier p f = ∑ m, (f_{mp+p-1})^{1/p} X^m` and `cartier_pow : Car(f)^p = -f^{(p-1)}`;
* `cartier_add`, `cartier_pow_mul : Car(a^p f) = a Car(f)` (L2908-2909) and
  `cartier_derivative : Car(g') = 0` (L2905-2907);
* `dvd_cartier_pairing`: for `X ∈ L(c₀)`, `Y ∈ L(c₀*)` the value
  `Car(X Y / B²) = Car(X Y B^{p-2}) / B` is a polynomial (L2937-2940);
* `mem_cartierLattice_iff_dvd_cartier`: exact duality in `Car` form;
* `cartier_dot`: the dot formula `eq:row-car-dot`, `Car(X Y / B²) = ∑ x_i y_i`, for any pair
  of dual families `U_i, V_i` (the existence of dual monic bases is not formalized).

Since `Car(g / B^p) = Car(g) / B`, the rational function `Car(X Y / B²)` is represented by
the polynomial `Car(X Y B^{p-2})` divided by `B`.
-/

open Polynomial

namespace Part2Core

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- `x ↦ x^p` is injective on `K[X]`. -/
theorem pow_char_injective_poly : Function.Injective fun x : K[X] => x ^ p := by
  intro x y hxy
  have hxy' : x ^ p = y ^ p := hxy
  have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char, hxy', sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp h0)

variable [PerfectRing K p]

/-- The Cartier operator `Car(∑_{i<p} t^i x_i^p) = x_{p-1}` on polynomials over a perfect
field of characteristic `p`: `Car(f) = ∑ m, (f_{mp+p-1})^{1/p} X^m`. -/
noncomputable def cartier (f : K[X]) : K[X] :=
  (contract p (-(derivative^[p - 1] f))).map ((frobeniusEquiv K p).symm : K →+* K)

/-- The defining identity `Car(f)^p = -f^{(p-1)}` (Wilson's theorem). -/
theorem cartier_pow (f : K[X]) : cartier p f ^ p = -(derivative^[p - 1] f) := by
  have hd : derivative (-(derivative^[p - 1] f)) = 0 := by
    have h1 : derivative (derivative^[p - 1] f) = derivative^[p] f := by
      rw [← Function.iterate_succ_apply' (⇑(derivative : K[X] →ₗ[K] K[X])) (p - 1) f,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [derivative_neg, h1, iterate_derivative_char, neg_zero]
  rw [← map_frobenius_expand (p := p), cartier, ← map_expand, Polynomial.map_map,
    frobenius_comp_frobeniusEquiv_symm, Polynomial.map_id,
    expand_contract p hd (Fact.out : p.Prime).ne_zero]

theorem cartier_add (f g : K[X]) : cartier p (f + g) = cartier p f + cartier p g := by
  apply pow_char_injective_poly p
  show cartier p (f + g) ^ p = (cartier p f + cartier p g) ^ p
  rw [add_pow_char, cartier_pow, cartier_pow, cartier_pow, iterate_derivative_add', neg_add]

/-- `p`-linearity: `Car(a^p f) = a Car(f)` (L2908-2909). -/
theorem cartier_pow_mul (a f : K[X]) : cartier p (a ^ p * f) = a * cartier p f := by
  apply pow_char_injective_poly p
  show cartier p (a ^ p * f) ^ p = (a * cartier p f) ^ p
  rw [mul_pow, cartier_pow, cartier_pow, iterate_derivative_pow_char_mul (p := p) a f (p - 1),
    mul_neg]

/-- Derivatives are killed by the Cartier operator (L2905-2907). -/
theorem cartier_derivative (g : K[X]) : cartier p (derivative g) = 0 := by
  apply pow_char_injective_poly p
  show cartier p (derivative g) ^ p = (0 : K[X]) ^ p
  rw [cartier_pow, iterate_derivative_pred_derivative, neg_zero,
    zero_pow (Fact.out : p.Prime).ne_zero]

theorem cartier_zero : cartier p (0 : K[X]) = 0 := by
  have h := cartier_derivative p (0 : K[X])
  rwa [derivative_zero] at h

/-- The Cartier operator as an additive map. -/
noncomputable def cartierHom : K[X] →+ K[X] where
  toFun := cartier p
  map_zero' := cartier_zero p
  map_add' := cartier_add p

theorem cartier_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) :
    cartier p (∑ i ∈ s, f i) = ∑ i ∈ s, cartier p (f i) :=
  map_sum (cartierHom p) f s

/-- **The pairing has polynomial values, `Car` form** (L2937-2940): for `X ∈ L(c₀)` and
`Y ∈ L(c₀*)`, `B ∣ Car(X Y B^{p-2})`, i.e. `Car(X Y / B²) ∈ K[X]`. -/
theorem dvd_cartier_pairing {B c₀ c₁ : K[X]} (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) {X Y : K[X]}
    (hX : X ∈ cartierLattice B c₀) (hY : Y ∈ cartierLattice B c₁) :
    B ∣ cartier p (X * Y * B ^ (p - 2)) := by
  obtain ⟨W₁, G₁, h⟩ := exists_pairing_eq_derivative_add_pow_mul (p := p) hB hc hX hY
  rw [h, cartier_add, cartier_derivative, zero_add, cartier_pow_mul]
  exact dvd_mul_right _ _

/-- Converse: a polynomial pairing integrally with all of `L(c₀)` lies in `L(c₀*)`. -/
theorem mem_cartierLattice_of_dvd_cartier {B c₀ c₁ : K[X]} (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) {Y : K[X]}
    (h : ∀ X ∈ cartierLattice B c₀, B ∣ cartier p (X * Y * B ^ (p - 2))) :
    Y ∈ cartierLattice B c₁ := by
  refine mem_cartierLattice_of_pairing (p := p) hB hc fun X hX => ?_
  have h1 : B ^ p ∣ cartier p (X * Y * B ^ (p - 2)) ^ p := pow_dvd_pow_of_dvd (h X hX) p
  rw [cartier_pow] at h1
  exact dvd_trans (dvd_pow_self B (Fact.out : p.Prime).ne_zero) (dvd_neg.mp h1)

/-- **Exact duality of `L(c₀)` and `L(c₀*)` under `(X, Y) ↦ Car(X Y / B²)`** (L2918-2920),
for `B` coprime to `B'` and `B' (c₀ + c₀*) ≡ B'' (mod B)`. -/
theorem mem_cartierLattice_iff_dvd_cartier {B c₀ c₁ : K[X]}
    (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) (Y : K[X]) :
    Y ∈ cartierLattice B c₁ ↔
      ∀ X ∈ cartierLattice B c₀, B ∣ cartier p (X * Y * B ^ (p - 2)) :=
  ⟨fun hY _ hX => dvd_cartier_pairing p hB hc hX hY, mem_cartierLattice_of_dvd_cartier p hB hc⟩

/-- **The dot formula `eq:row-car-dot`** (L2926-2929): if `U_i`, `V_j` are dual families,
`Car(U_i V_j / B²) = δ_ij`, then for `X = ∑ U_i x_i^p` and `Y = ∑ V_j y_j^p`,
`Car(X Y / B²) = ∑ x_i y_i`.  (Stated after multiplication by `B`.) -/
theorem cartier_dot {ι : Type*} [Fintype ι] {B : K[X]} (U V : ι → K[X])
    (hdiag : ∀ i, cartier p (U i * V i * B ^ (p - 2)) = B)
    (hoff : ∀ i j, i ≠ j → cartier p (U i * V j * B ^ (p - 2)) = 0) (x y : ι → K[X]) :
    cartier p ((∑ i, U i * x i ^ p) * (∑ j, V j * y j ^ p) * B ^ (p - 2)) =
      B * ∑ i, x i * y i := by
  have h1 : (∑ i, U i * x i ^ p) * (∑ j, V j * y j ^ p) * B ^ (p - 2) =
      ∑ i, ∑ j, (x i * y j) ^ p * (U i * V j * B ^ (p - 2)) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, cartier_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cartier_sum, Finset.sum_eq_single i]
  · rw [cartier_pow_mul, hdiag]
    ring
  · intro j _ hji
    rw [cartier_pow_mul, hoff i j (Ne.symm hji), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end Part2Core
