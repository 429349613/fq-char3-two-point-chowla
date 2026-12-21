import Part2Core.Wronskian
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# The `(p-1)`-st derivative and the lattices `L(c₀)` (Author: nap)

Ring-level groundwork for `lem:row-car-dual` of `hexagon:2612.01695v1` (`L2896-2965`).
For `X = ∑_{i<p} t^i x_i^p` the Cartier operator is `Car(X) = x_{p-1}`, and in characteristic
`p` one has `Car(X)^p = -X^{(p-1)}` (Wilson).  So every statement about `Car` can be phrased,
over an arbitrary commutative ring of prime characteristic `p` and without `p`-th roots, in
terms of the operator `f ↦ f^{(p-1)} = derivative^[p - 1] f`:

* `iterate_derivative_char`: `f^{(p)} = 0` ("differentiation never produces the last
  component", i.e. `Car` kills derivatives);
* `iterate_derivative_pow_char_mul`: `(a^p f)^{(n)} = a^p f^{(n)}` (`p`-linearity);
* `dvd_iterate_derivative_pow_pred_mul_add`: `(B^{p-1} G)^{(p-1)} ≡ -(B')^{p-1} G (mod B)`,
  the residue of `G / B` at the roots of `B`;
* `cartierLattice B c₀ = {X : X' ≡ c₀ X (mod B)}` with its closure properties, the
  "independent data" lemma `exists_mem_cartierLattice_sub`, `mul_mem_cartierLattice_iff`
  (together: index `q^b`), and `sq_dvd_of_mem_cartierLattice` (`G = (X, B) ⟹ G² ∣ X`).

No parity assumption on `p`: "this subsection allows every characteristic" (`L2899`).
-/

open Polynomial

namespace Part2Core

variable {R : Type*} [CommRing R]

/-- Additivity of iterated derivatives. -/
theorem iterate_derivative_add' (k : ℕ) (f g : R[X]) :
    derivative^[k] (f + g) = derivative^[k] f + derivative^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      derivative_add, ih]

/-- **Top Leibniz term.** `(B^n G)^{(n)} ≡ n! (B')^n G (mod B)` for every `n` and `G`. -/
theorem dvd_iterate_derivative_pow_mul_sub (B : R[X]) (n : ℕ) (G : R[X]) :
    B ∣ derivative^[n] (B ^ n * G) - (n.factorial : R[X]) * (derivative B ^ n * G) := by
  induction n generalizing G with
  | zero => simp
  | succ n ih =>
    have hder : derivative (B ^ (n + 1) * G) =
        ((n + 1 : ℕ) : R[X]) * (B ^ n * (derivative B * G)) + B ^ n * (B * derivative G) := by
      rw [derivative_mul, derivative_pow, C_eq_natCast, Nat.add_sub_cancel, pow_succ]
      ring
    rw [Function.iterate_succ_apply, hder, iterate_derivative_add',
      iterate_derivative_natCast_mul]
    obtain ⟨c₁, h₁⟩ := ih (derivative B * G)
    obtain ⟨c₂, h₂⟩ := ih (B * derivative G)
    refine ⟨((n + 1 : ℕ) : R[X]) * c₁ + c₂ +
      (n.factorial : R[X]) * (derivative B ^ n * derivative G), ?_⟩
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    linear_combination ((n : R[X]) + 1) * h₁ + h₂

/-- If `x y ≡ 1 (mod B)` then `x` may be cancelled in a divisibility by `B`. -/
theorem dvd_of_dvd_pow_mul {B x y : R[X]} (hxy : B ∣ x * y - 1) (k : ℕ) {M : R[X]}
    (h : B ∣ x ^ k * M) : B ∣ M := by
  have h1 : B ∣ (x * y) ^ k - 1 := dvd_trans hxy (sub_one_dvd_pow_sub_one (x * y) k)
  have h2 : B ∣ (x * y) ^ k * M := by
    rw [mul_pow, mul_comm (x ^ k), mul_assoc]
    exact Dvd.dvd.mul_left h _
  have h3 : M = (x * y) ^ k * M - ((x * y) ^ k - 1) * M := by ring
  rw [h3]
  exact dvd_sub h2 (Dvd.dvd.mul_right h1 M)

section CharP

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- Wilson's theorem in a ring of characteristic `p`: `(p - 1)! = -1`. -/
theorem factorial_pred_cast_char (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    ((p - 1).factorial : R) = -1 := by
  have hdvd : p ∣ (p - 1).factorial + 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    push_cast
    rw [ZMod.wilsons_lemma]
    ring
  have h : (((p - 1).factorial + 1 : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr hdvd
  have h' : ((p - 1).factorial : R) + 1 = 0 := by exact_mod_cast h
  linear_combination h'

/-- In characteristic `p` the `p`-th derivative vanishes identically. -/
theorem iterate_derivative_char (f : R[X]) : derivative^[p] f = 0 := by
  ext m
  have hdvd : p ∣ (m + p).descFactorial p :=
    dvd_trans (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)
      (Nat.factorial_dvd_descFactorial _ _)
  rw [coeff_iterate_derivative, coeff_zero, nsmul_eq_mul,
    (CharP.cast_eq_zero_iff R p _).mpr hdvd, zero_mul]

/-- `Car` kills derivatives: `(g')^{(p-1)} = 0`. -/
theorem iterate_derivative_pred_derivative (g : R[X]) :
    derivative^[p - 1] (derivative g) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp,
    iterate_derivative_char]

omit [Fact p.Prime] in
/-- `p`-linearity of the derivative. -/
theorem derivative_pow_char_mul (a f : R[X]) :
    derivative (a ^ p * f) = a ^ p * derivative f := by
  rw [derivative_mul, derivative_pow_char, zero_mul, zero_add]

omit [Fact p.Prime] in
/-- `p`-linearity of all iterated derivatives: "the scalar action of `a` on the polynomial
being expanded is multiplication by `a^p`" (`L2908`). -/
theorem iterate_derivative_pow_char_mul (a f : R[X]) (n : ℕ) :
    derivative^[n] (a ^ p * f) = a ^ p * derivative^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_pow_char_mul, Function.iterate_succ_apply']

/-- **Residue of `G / B`.** `(B^{p-1} G)^{(p-1)} ≡ -(B')^{p-1} G (mod B)`.  In terms of the
Cartier operator: `Car(B^{p-1} G)^p ≡ (B')^{p-1} G (mod B)`. -/
theorem dvd_iterate_derivative_pow_pred_mul_add (B G : R[X]) :
    B ∣ derivative^[p - 1] (B ^ (p - 1) * G) + derivative B ^ (p - 1) * G := by
  have h := dvd_iterate_derivative_pow_mul_sub B (p - 1) G
  have hw : ((p - 1).factorial : R[X]) = -1 := by
    rw [← C_eq_natCast, factorial_pred_cast_char R p, C_neg, C_1]
  rw [hw] at h
  have e : derivative^[p - 1] (B ^ (p - 1) * G) + derivative B ^ (p - 1) * G =
      derivative^[p - 1] (B ^ (p - 1) * G) - -1 * (derivative B ^ (p - 1) * G) := by ring
  rw [e]
  exact h

end CharP

section Lattice

/-- The lattice `L(c₀) = {X : X' ≡ c₀ X (mod B)}` of `lem:row-car-dual`, as a submodule over
the coefficient ring.  (`c₀` is any polynomial representative of the class modulo `B`.) -/
def cartierLattice (B c₀ : R[X]) : Submodule R R[X] where
  carrier := {X | B ∣ derivative X - c₀ * X}
  zero_mem' := by
    show B ∣ derivative 0 - c₀ * 0
    rw [derivative_zero, mul_zero, sub_zero]
    exact dvd_zero B
  add_mem' := by
    intro X Y hX hY
    show B ∣ derivative (X + Y) - c₀ * (X + Y)
    have h : derivative (X + Y) - c₀ * (X + Y) =
        (derivative X - c₀ * X) + (derivative Y - c₀ * Y) := by rw [derivative_add]; ring
    rw [h]
    exact dvd_add hX hY
  smul_mem' := by
    intro r X hX
    show B ∣ derivative (r • X) - c₀ * (r • X)
    have h : derivative (r • X) - c₀ * (r • X) = C r * (derivative X - c₀ * X) := by
      rw [smul_eq_C_mul, derivative_C_mul]; ring
    rw [h]
    exact Dvd.dvd.mul_left hX _

theorem mem_cartierLattice {B c₀ X : R[X]} :
    X ∈ cartierLattice B c₀ ↔ B ∣ derivative X - c₀ * X := Iff.rfl

/-- The lattice only depends on `c₀` modulo `B`. -/
theorem cartierLattice_congr {B c₀ c₁ : R[X]} (h : B ∣ c₀ - c₁) :
    cartierLattice B c₀ = cartierLattice B c₁ := by
  ext X
  rw [mem_cartierLattice, mem_cartierLattice]
  have e : derivative X - c₁ * X = (derivative X - c₀ * X) + (c₀ - c₁) * X := by ring
  constructor
  · intro hX
    rw [e]
    exact dvd_add hX (Dvd.dvd.mul_right h X)
  · intro hX
    have e' : derivative X - c₀ * X = (derivative X - c₁ * X) - (c₀ - c₁) * X := by ring
    rw [e']
    exact dvd_sub hX (Dvd.dvd.mul_right h X)

/-- `L(c₀)` is stable under multiplication by polynomials with zero derivative. -/
theorem mul_mem_cartierLattice_of_derivative_eq_zero {B c₀ h X : R[X]}
    (hh : derivative h = 0) (hX : X ∈ cartierLattice B c₀) : h * X ∈ cartierLattice B c₀ := by
  rw [mem_cartierLattice] at hX ⊢
  have e : derivative (h * X) - c₀ * (h * X) = h * (derivative X - c₀ * X) := by
    rw [derivative_mul, hh]; ring
  rw [e]
  exact Dvd.dvd.mul_left hX _

/-- `L(c₀)` is a lattice over `R` acting through Frobenius: `a^p X ∈ L(c₀)`. -/
theorem pow_char_mul_mem_cartierLattice {p : ℕ} [CharP R p] {B c₀ X : R[X]} (a : R[X])
    (hX : X ∈ cartierLattice B c₀) : a ^ p * X ∈ cartierLattice B c₀ :=
  mul_mem_cartierLattice_of_derivative_eq_zero (derivative_pow_char a) hX

/-- `B² R ⊆ L(c₀)` (so `L(c₀)` contains `B^p R`, hence elements of every large degree). -/
theorem sq_mul_mem_cartierLattice (B c₀ g : R[X]) : B ^ 2 * g ∈ cartierLattice B c₀ := by
  rw [mem_cartierLattice]
  refine ⟨2 * derivative B * g + B * derivative g - c₀ * B * g, ?_⟩
  rw [derivative_mul, derivative_pow, pow_one]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

/-- "Reduction modulo `B²` gives independent data `X, X' mod B`" (`L2935`): for squarefree
(separable) `B`, every class modulo `B` contains an element of `L(c₀)`. -/
theorem exists_mem_cartierLattice_sub {B : R[X]} (hB : IsCoprime B (derivative B))
    (c₀ x₀ : R[X]) : ∃ X ∈ cartierLattice B c₀, B ∣ X - x₀ := by
  obtain ⟨V, U, hUV⟩ := hB
  refine ⟨x₀ + B * (U * (c₀ * x₀ - derivative x₀)), ?_, ⟨U * (c₀ * x₀ - derivative x₀), by ring⟩⟩
  rw [mem_cartierLattice]
  refine ⟨derivative (U * (c₀ * x₀ - derivative x₀)) - c₀ * (U * (c₀ * x₀ - derivative x₀)) -
    V * (c₀ * x₀ - derivative x₀), ?_⟩
  rw [derivative_add, derivative_mul]
  linear_combination (c₀ * x₀ - derivative x₀) * hUV

/-- For separable `B`, a multiple `B S` lies in `L(c₀)` iff `B ∣ S`, i.e.
`L(c₀) ∩ B R = B² R`.  With `exists_mem_cartierLattice_sub` this says `L(c₀) / B² R ≃ R / B`,
so `L(c₀)` has index `q^b` in `R`. -/
theorem mul_mem_cartierLattice_iff {B : R[X]} (hB : IsCoprime B (derivative B))
    (c₀ S : R[X]) : B * S ∈ cartierLattice B c₀ ↔ B ∣ S := by
  rw [mem_cartierLattice]
  have e : derivative (B * S) - c₀ * (B * S) =
      derivative B * S + B * (derivative S - c₀ * S) := by rw [derivative_mul]; ring
  rw [e]
  constructor
  · intro h
    have h1 : B ∣ derivative B * S := (dvd_add_left (dvd_mul_right B _)).mp h
    exact hB.dvd_of_dvd_mul_left h1
  · intro h
    exact dvd_add (Dvd.dvd.mul_left h _) (dvd_mul_right B _)

/-- `L2959-2961`: if `G` divides both `B` and `X ∈ L(c₀)` (and `G` is separable, e.g. any
divisor of a squarefree `B` over a perfect field), then `G² ∣ X`. -/
theorem sq_dvd_of_mem_cartierLattice {B c₀ G X : R[X]} (hG : IsCoprime G (derivative G))
    (hGB : G ∣ B) (hGX : G ∣ X) (hX : X ∈ cartierLattice B c₀) : G ^ 2 ∣ X := by
  rw [mem_cartierLattice] at hX
  obtain ⟨X₁, rfl⟩ := hGX
  have h1 : G ∣ derivative (G * X₁) - c₀ * (G * X₁) := dvd_trans hGB hX
  have e : derivative G * X₁ =
      (derivative (G * X₁) - c₀ * (G * X₁)) - G * (derivative X₁ - c₀ * X₁) := by
    rw [derivative_mul]; ring
  have h2 : G ∣ derivative G * X₁ := by
    rw [e]
    exact dvd_sub h1 (dvd_mul_right G _)
  obtain ⟨X₂, rfl⟩ := hG.dvd_of_dvd_mul_left h2
  exact ⟨X₂, by ring⟩

end Lattice

end Part2Core
