-- Build note: the module imports form a linear chain on purpose, so that `lake build`
-- elaborates one Mathlib-importing module at a time (low-memory hosts).
import NapNewTheorems.S22QuotientL1
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic

/-!
# Wave S22-1: exact characteristic-`p` Cartier invariance (Author: nap)

Source: `S22_1_REPORT.md` §3, item 1 ("`Car(h^p g) = h Car(g)` implies
`f_k(h^p g) = f_k(g)` identically").

For a power series `g = ∑ g_n X^n` over a commutative ring `R` of characteristic `p` and a
residue `r < p`, the `r`-th `p`-section is `S_r(g) = ∑ g_{p n + r} X^n` (`pSection`).

* `pSection_pow_mul`: `S_r(h ^ p * g) = h^{(p)} * S_r(g)`, where `h^{(p)} = ∑ h_i^p X^i` is the
  Frobenius twist of `h`. This is the exact `p⁻¹`-linearity of the Cartier operator.
* `X_pow_dvd_pSection_pow_mul_iff`, `cartier_digits_vanish_iff`: for a unit `h`, the first `k`
  digits of `S_r(h ^ p * g)` vanish if and only if the first `k` digits of `S_r(g)` vanish.
  With `r = 1` (the digit class of `Car_∞` in the coordinate `s = 1 / T` when `p ∣ d`) this is
  the `U_L^p`-invariance of the top-`k` Cartier indicator `f_k` on
  `U_L = (1 + s F_q[s]) / (s^{L+1})`, `L = p k - p + 1`.
* `cartier_pow_mul` (perfect fields): with `Car_r(g) = ∑ (g_{p n + r})^{1/p} X^n`,
  `Car_r(h ^ p * g) = h * Car_r(g)`.
-/

namespace NapNewTheorems

open PowerSeries

section Section

variable {R : Type*} [CommRing R] (p : ℕ)

/-- The `r`-th `p`-section `S_r(g) = ∑ g_{p n + r} X^n` of a power series `g = ∑ g_n X^n`. -/
noncomputable def pSection (r : ℕ) (g : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff (p * n + r) g

@[simp]
theorem coeff_pSection (r n : ℕ) (g : R⟦X⟧) :
    coeff n (pSection p r g) = coeff (p * n + r) g :=
  coeff_mk _ _

theorem pSection_add (r : ℕ) (g₁ g₂ : R⟦X⟧) :
    pSection p r (g₁ + g₂) = pSection p r g₁ + pSection p r g₂ := by
  ext n
  simp

/-- `X ^ k ∣ S_r(g)` means that the `k` digits `g_r, g_{p + r}, …, g_{p (k - 1) + r}` vanish. -/
theorem X_pow_dvd_pSection_iff (r k : ℕ) (g : R⟦X⟧) :
    X ^ k ∣ pSection p r g ↔ ∀ n < k, coeff (p * n + r) g = 0 := by
  rw [X_pow_dvd_iff]
  simp only [coeff_pSection]

end Section

section CharP

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Coefficients of a `p`-th power in characteristic `p`: `h ^ p = ∑ h_i ^ p X^{p i}`. -/
theorem coeff_pow_char_powerSeries (h : R⟦X⟧) (n : ℕ) :
    coeff n (h ^ p) = if p ∣ n then coeff (n / p) h ^ p else 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← map_frobenius_expand p hp0, coeff_map, coeff_expand]
  split_ifs
  · rfl
  · exact map_zero _

/-- **Exact characteristic-`p` Cartier invariance**: for `r < p`,
`S_r(h ^ p * g) = h^{(p)} * S_r(g)` with `h^{(p)} = ∑ h_i ^ p X^i`. -/
theorem pSection_pow_mul {r : ℕ} (hr : r < p) (h g : R⟦X⟧) :
    pSection p r (h ^ p * g) = PowerSeries.map (frobenius R p) h * pSection p r g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  ext n
  simp only [coeff_pSection, coeff_mul, coeff_map, coeff_pow_char_powerSeries]
  symm
  refine Finset.sum_of_injOn (fun x : ℕ × ℕ => (p * x.1, p * x.2 + r)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have e1 : i = i' := Nat.eq_of_mul_eq_mul_left hp h1
    have e2 : j = j' := Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h2)
    rw [e1, e2]
  · rintro ⟨i, j⟩ hx
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hx ⊢
    have hx' : i + j = n := hx
    change p * i + (p * j + r) = p * n + r
    rw [← hx']
    ring
  · rintro ⟨a, b⟩ hab hnot
    rw [Finset.mem_antidiagonal] at hab
    have hab' : a + b = p * n + r := hab
    by_cases hd : p ∣ a
    · exfalso
      obtain ⟨i, rfl⟩ := hd
      apply hnot
      have hi : i ≤ n := by
        by_contra hcon
        have h1 : p * (n + 1) ≤ p * i := Nat.mul_le_mul_left p (by omega)
        have h2 : p * (n + 1) = p * n + p := by ring
        omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      refine ⟨(i, j), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_antidiagonal]
      · have h3 : p * (i + j) = p * i + p * j := by ring
        have h4 : b = p * j + r := by omega
        rw [h4]
    · simp only [hd, ite_false, zero_mul]
  · rintro ⟨i, j⟩ -
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp, frobenius_def]

/-- **Cartier invariance of the digit-vanishing condition**: if `h` is a unit, then the first
`k` digits of `S_r(h ^ p * g)` vanish if and only if the first `k` digits of `S_r(g)` vanish. -/
theorem X_pow_dvd_pSection_pow_mul_iff {r : ℕ} (hr : r < p) {h : R⟦X⟧} (hh : IsUnit h)
    (g : R⟦X⟧) (k : ℕ) : X ^ k ∣ pSection p r (h ^ p * g) ↔ X ^ k ∣ pSection p r g := by
  rw [pSection_pow_mul p hr]
  exact (hh.map (PowerSeries.map (frobenius R p))).dvd_mul_left

/-- Coefficient form of the Cartier invariance: for a unit `h`, the digits
`[X^{p n + r}](h ^ p * g)`, `n < k`, all vanish if and only if the digits `[X^{p n + r}] g`,
`n < k`, all vanish. In particular the indicator of `{g : g_{p n + r} = 0 for all n < k}` is
invariant under multiplication by `p`-th powers of units (`f_k(h ^ p g) = f_k(g)`). -/
theorem cartier_digits_vanish_iff {r : ℕ} (hr : r < p) {h : R⟦X⟧} (hh : IsUnit h) (g : R⟦X⟧)
    (k : ℕ) :
    (∀ n < k, coeff (p * n + r) (h ^ p * g) = 0) ↔ ∀ n < k, coeff (p * n + r) g = 0 := by
  rw [← X_pow_dvd_pSection_iff, ← X_pow_dvd_pSection_iff]
  exact X_pow_dvd_pSection_pow_mul_iff p hr hh g k

end CharP

section Perfect

variable {K : Type*} [Field K] [PerfectField K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The Cartier operator `Car_r(g) = ∑ (g_{p n + r})^{1/p} X^n` on power series over a perfect
field of characteristic `p`. -/
noncomputable def cartier (r : ℕ) (g : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.map ((frobeniusEquiv K p).symm : K →+* K) (pSection p r g)

/-- **`p⁻¹`-linearity of the Cartier operator**: `Car_r(h ^ p * g) = h * Car_r(g)` for `r < p`
(`S22_1_REPORT.md` §3: "`Car(h^p g) = h Car(g)`"). -/
theorem cartier_pow_mul {r : ℕ} (hr : r < p) (h g : K⟦X⟧) :
    cartier p r (h ^ p * g) = h * cartier p r g := by
  have hh : PowerSeries.map ((frobeniusEquiv K p).symm : K →+* K)
      (PowerSeries.map (frobenius K p) h) = h := by
    ext n
    rw [coeff_map, coeff_map]
    exact frobeniusEquiv_symm_apply_frobenius K p _
  unfold cartier
  rw [pSection_pow_mul p hr, map_mul, hh]

end Perfect

end NapNewTheorems
