import Part2Core.CartierTheta

/-!
# Exact Cartier duality of `L(c₀)` and `L(c₀*)` (Author: nap)

The duality/orthogonality core of `lem:row-car-dual` (`hexagon:2612.01695v1`, `L2911-2965`),
proved by exact polynomial identities over an arbitrary commutative ring of prime
characteristic `p` (odd or even), for `B` with `IsCoprime B B'` (i.e. squarefree `B` over a
perfect field).  Recall `Car(f)^p = -f^{(p-1)}`, so `Car(X Y / B²) ∈ R` reads
`B^p ∣ (X Y B^{p-2})^{(p-1)}`.

* `cartier_decomposition`: with `U B' + V B = 1`, every `Z` is
  `Z = -W(B, W₀) + B U² (B' Z' - B'' Z) + B² g₀`, `W₀ = -Z U` (double poles are derivatives,
  the simple poles carry the defect `B' Z' - B'' Z`);
* `dvd_iterate_derivative_mul_pow_add`: the residue formula
  `(Z B^{p-2})^{(p-1)} ≡ -(B')^{p-1} U² (B' Z' - B'' Z) (mod B)`;
* `dvd_iterate_derivative_iff`, `pow_dvd_iterate_derivative`: `Car(Z / B²)` is a polynomial
  iff `B' Z' ≡ B'' Z (mod B)` ("the residue ... vanishes", `L2937-2940`);
* `pow_dvd_pairing`: the pairing `(X, Y) ↦ Car(X Y / B²)` has polynomial values on
  `L(c₀) × L(c₀*)`;
* `mem_cartierLattice_iff_pairing`: **perfect duality** — a polynomial `Y` pairs integrally
  with all of `L(c₀)` iff `Y ∈ L(c₀*)`, where `c₀* = B''/B' - c₀ (mod B)`.
-/

open Polynomial

namespace Part2Core

variable {R : Type*} [CommRing R]

/-- **Exact decomposition.**  If `U B' + V B = 1` then for every `Z`, with `W₀ = -Z U`,
`Z = (W₀' B - W₀ B') + B U² (B' Z' - B'' Z) + B² g₀`. -/
theorem cartier_decomposition {B U V : R[X]} (hUV : U * derivative B + V * B = 1) (Z : R[X]) :
    Z = (derivative (-(Z * U)) * B - -(Z * U) * derivative B) +
        B * U ^ 2 * (derivative B * derivative Z - derivative (derivative B) * Z) +
        B ^ 2 * (U * V * derivative Z + Z * ((derivative U + V) * V - U * derivative V)) := by
  have h' := congrArg derivative hUV
  simp only [derivative_add, derivative_mul, derivative_one] at h'
  simp only [derivative_neg, derivative_mul]
  linear_combination
    -(derivative Z * U * B + Z * (1 + B * (derivative U + V))) * hUV + (Z * B * U) * h'

/-- The defect `B' Z' - B'' Z` of a product, in terms of the defects of the factors. -/
theorem defect_mul_eq (B c₀ c₁ X Y : R[X]) :
    derivative B * derivative (X * Y) - derivative (derivative B) * (X * Y) =
      derivative B * ((derivative X - c₀ * X) * Y + X * (derivative Y - c₁ * Y)) +
        X * Y * (derivative B * (c₀ + c₁) - derivative (derivative B)) := by
  rw [derivative_mul]
  ring

/-- If `c₀ + c₁ ≡ B''/B' (mod B)`, the product of `X ∈ L(c₀)` and `Y ∈ L(c₁)` has vanishing
defect modulo `B`. -/
theorem dvd_defect_mul {B c₀ c₁ X Y : R[X]}
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B))
    (hX : X ∈ cartierLattice B c₀) (hY : Y ∈ cartierLattice B c₁) :
    B ∣ derivative B * derivative (X * Y) - derivative (derivative B) * (X * Y) := by
  rw [mem_cartierLattice] at hX hY
  rw [defect_mul_eq B c₀ c₁]
  exact dvd_add (Dvd.dvd.mul_left (dvd_add (Dvd.dvd.mul_right hX Y) (Dvd.dvd.mul_left hY X)) _)
    (Dvd.dvd.mul_left hc _)

/-- The class `c₀* = B''/B' - c₀ (mod B)` of `lem:row-car-dual`, with `1/B' = U`. -/
theorem dual_param_dvd {B U V : R[X]} (hUV : U * derivative B + V * B = 1) (c₀ : R[X]) :
    B ∣ derivative B * (c₀ + (U * derivative (derivative B) - c₀)) -
      derivative (derivative B) :=
  ⟨-(V * derivative (derivative B)), by linear_combination derivative (derivative B) * hUV⟩

section CharP

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- `(W B^{p-1})' = (W' B - W B') B^{p-2}`: after clearing `B^p`, `(W/B)'` is a derivative. -/
theorem derivative_mul_pow_pred_char (W B : R[X]) :
    derivative (W * B ^ (p - 1)) = (derivative W * B - W * derivative B) * B ^ (p - 2) := by
  have hp2 := (Fact.out : p.Prime).two_le
  have h1 : ((p - 1 : ℕ) : R) = -1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, CharP.cast_eq_zero, zero_sub]
  have h2 : B ^ (p - 1) = B ^ (p - 2) * B := by
    rw [← pow_succ]
    congr 1
    omega
  rw [derivative_mul, derivative_pow, h1, show p - 1 - 1 = p - 2 by omega, h2, C_neg, C_1]
  ring

/-- `Z B^{p-2} = (W₀ B^{p-1})' + B^{p-1} U² (B' Z' - B'' Z) + B^p g₀`. -/
theorem cartier_decomposition_char {B U V : R[X]} (hUV : U * derivative B + V * B = 1)
    (Z : R[X]) :
    Z * B ^ (p - 2) =
      derivative (-(Z * U) * B ^ (p - 1)) +
        B ^ (p - 1) *
          (U ^ 2 * (derivative B * derivative Z - derivative (derivative B) * Z)) +
        B ^ p * (U * V * derivative Z + Z * ((derivative U + V) * V - U * derivative V)) := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hB1 : B ^ (p - 1) = B ^ (p - 2) * B := by
    rw [← pow_succ]
    congr 1
    omega
  have hB2 : B ^ p = B ^ (p - 2) * B ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [derivative_mul_pow_pred_char, hB1, hB2]
  linear_combination B ^ (p - 2) * cartier_decomposition hUV Z

/-- **Residue formula.**
`(Z B^{p-2})^{(p-1)} ≡ -(B')^{p-1} U² (B' Z' - B'' Z) (mod B)`; equivalently
`Car(Z B^{p-2})^p ≡ (B')^{p-3} (B' Z' - B'' Z) (mod B)`. -/
theorem dvd_iterate_derivative_mul_pow_add {B U V : R[X]}
    (hUV : U * derivative B + V * B = 1) (Z : R[X]) :
    B ∣ derivative^[p - 1] (Z * B ^ (p - 2)) +
      derivative B ^ (p - 1) *
        (U ^ 2 * (derivative B * derivative Z - derivative (derivative B) * Z)) := by
  have hp := (Fact.out : p.Prime).pos
  rw [cartier_decomposition_char hUV Z, iterate_derivative_add', iterate_derivative_add',
    iterate_derivative_pred_derivative, zero_add,
    iterate_derivative_pow_char_mul (p := p) B _ (p - 1)]
  have h1 := dvd_iterate_derivative_pow_pred_mul_add (p := p) B
    (U ^ 2 * (derivative B * derivative Z - derivative (derivative B) * Z))
  have h2 : B ∣ B ^ p * derivative^[p - 1]
      (U * V * derivative Z + Z * ((derivative U + V) * V - U * derivative V)) :=
    Dvd.dvd.mul_right (dvd_pow_self B hp.ne') _
  convert dvd_add h1 h2 using 1
  ring

/-- **Residue criterion.**  For `U B' + V B = 1`: `B ∣ (Z B^{p-2})^{(p-1)}` iff
`B' Z' ≡ B'' Z (mod B)`. -/
theorem dvd_iterate_derivative_iff {B U V : R[X]} (hUV : U * derivative B + V * B = 1)
    (Z : R[X]) :
    B ∣ derivative^[p - 1] (Z * B ^ (p - 2)) ↔
      B ∣ derivative B * derivative Z - derivative (derivative B) * Z := by
  have hres := dvd_iterate_derivative_mul_pow_add (p := p) hUV Z
  have hUB : B ∣ U * derivative B - 1 := ⟨-V, by linear_combination hUV⟩
  have hBU : B ∣ derivative B * U - 1 := by
    rw [mul_comm]
    exact hUB
  constructor
  · intro h
    have h1 := (dvd_add_right h).mp hres
    exact dvd_of_dvd_pow_mul hUB 2 (dvd_of_dvd_pow_mul hBU (p - 1) h1)
  · intro h
    exact (dvd_add_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)).mp hres

/-- If `B' Z' ≡ B'' Z (mod B)` then `Z B^{p-2}` is a derivative plus a multiple of `B^p`
(so `Z / B²` is a derivative plus a polynomial: "the remaining double poles are
derivatives", `L2939-2940`). -/
theorem exists_eq_derivative_add_pow_mul {B U V : R[X]} (hUV : U * derivative B + V * B = 1)
    {Z : R[X]} (hD : B ∣ derivative B * derivative Z - derivative (derivative B) * Z) :
    ∃ W₁ G₁ : R[X], Z * B ^ (p - 2) = derivative W₁ + B ^ p * G₁ := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨M, hM⟩ := hD
  have hBp : B ^ p = B ^ (p - 1) * B := by
    rw [← pow_succ]
    congr 1
    omega
  refine ⟨-(Z * U) * B ^ (p - 1), U ^ 2 * M +
    (U * V * derivative Z + Z * ((derivative U + V) * V - U * derivative V)), ?_⟩
  rw [cartier_decomposition_char (p := p) hUV Z, hM, hBp]
  ring

/-- **Integrality.**  If `B' Z' ≡ B'' Z (mod B)` then `B^p ∣ (Z B^{p-2})^{(p-1)}`, i.e.
`Car(Z / B²)` is a polynomial. -/
theorem pow_dvd_iterate_derivative {B U V : R[X]} (hUV : U * derivative B + V * B = 1)
    {Z : R[X]} (hD : B ∣ derivative B * derivative Z - derivative (derivative B) * Z) :
    B ^ p ∣ derivative^[p - 1] (Z * B ^ (p - 2)) := by
  obtain ⟨W₁, G₁, h⟩ := exists_eq_derivative_add_pow_mul (p := p) hUV hD
  rw [h, iterate_derivative_add', iterate_derivative_pred_derivative, zero_add,
    iterate_derivative_pow_char_mul (p := p) B _ (p - 1)]
  exact dvd_mul_right _ _

/-- The three equivalent forms of "`Car(Z / B²)` is a polynomial". -/
theorem pow_dvd_iterate_derivative_iff {B U V : R[X]} (hUV : U * derivative B + V * B = 1)
    (Z : R[X]) :
    B ^ p ∣ derivative^[p - 1] (Z * B ^ (p - 2)) ↔
      B ∣ derivative B * derivative Z - derivative (derivative B) * Z :=
  ⟨fun h => (dvd_iterate_derivative_iff (p := p) hUV Z).mp
      (dvd_trans (dvd_pow_self B (Fact.out : p.Prime).ne_zero) h),
    fun h => pow_dvd_iterate_derivative hUV h⟩

/-- For `X ∈ L(c₀)`, `Y ∈ L(c₀*)`: `X Y B^{p-2}` is a derivative plus a multiple of `B^p`. -/
theorem exists_pairing_eq_derivative_add_pow_mul {B c₀ c₁ : R[X]}
    (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) {X Y : R[X]}
    (hX : X ∈ cartierLattice B c₀) (hY : Y ∈ cartierLattice B c₁) :
    ∃ W₁ G₁ : R[X], X * Y * B ^ (p - 2) = derivative W₁ + B ^ p * G₁ := by
  obtain ⟨V, U, hVU⟩ := hB
  have hUV : U * derivative B + V * B = 1 := by linear_combination hVU
  exact exists_eq_derivative_add_pow_mul hUV (dvd_defect_mul hc hX hY)

/-- **The pairing has polynomial values** (`L2937-2940`): for `X ∈ L(c₀)`, `Y ∈ L(c₀*)`,
`B^p ∣ (X Y B^{p-2})^{(p-1)}`, i.e. `Car(X Y / B²) ∈ R`. -/
theorem pow_dvd_pairing {B c₀ c₁ : R[X]} (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) {X Y : R[X]}
    (hX : X ∈ cartierLattice B c₀) (hY : Y ∈ cartierLattice B c₁) :
    B ^ p ∣ derivative^[p - 1] (X * Y * B ^ (p - 2)) := by
  obtain ⟨V, U, hVU⟩ := hB
  have hUV : U * derivative B + V * B = 1 := by linear_combination hVU
  exact pow_dvd_iterate_derivative hUV (dvd_defect_mul hc hX hY)

/-- **The dual lattice is contained in `L(c₀*)`.**  If a polynomial `Y` pairs with all of
`L(c₀)` into multiples of `B`, then `Y' ≡ c₀* Y (mod B)`. -/
theorem mem_cartierLattice_of_pairing {B c₀ c₁ : R[X]} (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) {Y : R[X]}
    (h : ∀ X ∈ cartierLattice B c₀, B ∣ derivative^[p - 1] (X * Y * B ^ (p - 2))) :
    Y ∈ cartierLattice B c₁ := by
  obtain ⟨V, U, hVU⟩ := hB
  have hUV : U * derivative B + V * B = 1 := by linear_combination hVU
  obtain ⟨X, hX, hX1⟩ := exists_mem_cartierLattice_sub ⟨V, U, hVU⟩ c₀ 1
  have h1 := (dvd_iterate_derivative_iff (p := p) hUV (X * Y)).mp (h X hX)
  rw [defect_mul_eq B c₀ c₁] at h1
  rw [mem_cartierLattice] at hX ⊢
  have h2 : B ∣ derivative B * (X * (derivative Y - c₁ * Y)) := by
    have e : derivative B * (X * (derivative Y - c₁ * Y)) =
        (derivative B * ((derivative X - c₀ * X) * Y + X * (derivative Y - c₁ * Y)) +
          X * Y * (derivative B * (c₀ + c₁) - derivative (derivative B))) -
        derivative B * Y * (derivative X - c₀ * X) -
        X * Y * (derivative B * (c₀ + c₁) - derivative (derivative B)) := by ring
    rw [e]
    exact dvd_sub (dvd_sub h1 (Dvd.dvd.mul_left hX _)) (Dvd.dvd.mul_left hc _)
  have h3 : B ∣ derivative B ^ 1 * (derivative Y - c₁ * Y) := by
    have e : derivative B ^ 1 * (derivative Y - c₁ * Y) =
        derivative B * (X * (derivative Y - c₁ * Y)) -
          (X - 1) * (derivative B * (derivative Y - c₁ * Y)) := by ring
    rw [e]
    exact dvd_sub h2 (Dvd.dvd.mul_right hX1 _)
  have hBU : B ∣ derivative B * U - 1 := ⟨-V, by linear_combination hUV⟩
  exact dvd_of_dvd_pow_mul hBU 1 h3

/-- **Exact Cartier duality (`lem:row-car-dual`).**  Let `B` be separable and
`c₀ + c₁ ≡ B''/B' (mod B)`.  A polynomial `Y` lies in `L(c₁)` iff `Car(X Y / B²)` is a
polynomial for every `X ∈ L(c₀)`. -/
theorem mem_cartierLattice_iff_pairing {B c₀ c₁ : R[X]} (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) (Y : R[X]) :
    Y ∈ cartierLattice B c₁ ↔
      ∀ X ∈ cartierLattice B c₀, B ^ p ∣ derivative^[p - 1] (X * Y * B ^ (p - 2)) :=
  ⟨fun hY _ hX => pow_dvd_pairing hB hc hX hY,
    fun h => mem_cartierLattice_of_pairing hB hc fun X hX =>
      dvd_trans (dvd_pow_self B (Fact.out : p.Prime).ne_zero) (h X hX)⟩

/-- The same duality with the weaker-looking condition `B ∣ (X Y B^{p-2})^{(p-1)}`. -/
theorem mem_cartierLattice_iff_pairing' {B c₀ c₁ : R[X]} (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) (Y : R[X]) :
    Y ∈ cartierLattice B c₁ ↔
      ∀ X ∈ cartierLattice B c₀, B ∣ derivative^[p - 1] (X * Y * B ^ (p - 2)) :=
  ⟨fun hY _ hX => dvd_trans (dvd_pow_self B (Fact.out : p.Prime).ne_zero)
      (pow_dvd_pairing hB hc hX hY),
    fun h => mem_cartierLattice_of_pairing hB hc h⟩

/-- The duality is symmetric: `X ∈ L(c₀)` iff it pairs integrally with all of `L(c₁)`. -/
theorem mem_cartierLattice_iff_pairing_symm {B c₀ c₁ : R[X]} (hB : IsCoprime B (derivative B))
    (hc : B ∣ derivative B * (c₀ + c₁) - derivative (derivative B)) (X : R[X]) :
    X ∈ cartierLattice B c₀ ↔
      ∀ Y ∈ cartierLattice B c₁, B ^ p ∣ derivative^[p - 1] (X * Y * B ^ (p - 2)) := by
  have hc' : B ∣ derivative B * (c₁ + c₀) - derivative (derivative B) := by
    rwa [add_comm c₁ c₀]
  rw [mem_cartierLattice_iff_pairing (p := p) hB hc' X]
  constructor
  · intro h Y hY
    rw [mul_comm X Y]
    exact h Y hY
  · intro h Y hY
    rw [mul_comm Y X]
    exact h Y hY

end CharP

end Part2Core
