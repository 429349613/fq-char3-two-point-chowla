-- Build note: the module imports form a linear chain on purpose, so that `lake build`
-- elaborates one Mathlib-importing module at a time (low-memory hosts).
import NapNewTheorems.FrobeniusFibre
import NapNewTheorems.S22Cartier
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Wave S24-1: unconditional Frobenius-splitting collision bound (Author: nap)

Source: `S24_1_REPORT.md`, §2.1 (items 2 and 3) and §4.2 ("2-line unconditional `[T]`
Frobenius-splitting bound").

For polynomials `B, M₁, M₂` the *collision polynomial* is
`F_B(M₁, M₂) = M₂ (M₁' B' - M₁ B'')² - M₁ (M₂' B' - M₂ B'')²` (`collisionPoly`), and the
rationalized congruence of §4.2 reads `B ∣ F_B(M₁, M₂)` (`dvd_collisionPoly_iff`).

Main results.

* `collisionPoly_pow_add_char`: in characteristic `p`, `F_{B₀ ^ p + H} = F_H`
  (independence of `B₀`), and `collisionPoly_pFreePart`: `F_B = F_{H(B)}` for the canonical
  `p`-free part `H(B)`.
* `natDegree_collisionPoly_le`: `deg F_H ≤ m + 2 (m + h - 2)` for `deg M_i ≤ m`, `deg H ≤ h`;
  `natDegree_collisionPoly_le_report`: `deg F_H ≤ 8 b - 3 d - 2` in the range of the report.
* `card_le_natDegree_div_of_irreducible_dvd`: at most `⌊deg F / b⌋` distinct monic irreducible
  polynomials of degree `b` divide a nonzero `F`;
  `card_irreducible_dvd_collisionPoly_le_seven`: at most `7` for `F = F_H ≠ 0`.
* `card_proper_hits_le`, `ncard_properHitSet_le`: over a finite field `F` with `q` elements,
  the number of monic irreducible `B` of degree `b` with `F_B(M₁, M₂) ≠ 0` and
  `B ∣ F_B(M₁, M₂)` is at most `7 q ^ (b - ⌈b / p⌉)`; `ncard_properHitSet_le_rpow` gives the
  form `7 q ^ ((1 - 1 / p) b)` of the report.
* `ncard_hitSet_le`: `N_hit(M₁, M₂) ≤ 7 q ^ (b - ⌈b / p⌉) + #{B : F_B(M₁, M₂) = 0}`, the exact
  form of the report's bound once the degenerate fibres `F_H = 0` are accounted for;
  `ncard_hitSet_one_X_le` is a fully unconditional instance (`(M₁, M₂) = (1, X)`).
* `dvd_derivative_add_sub_derivative`: exact derivative invariance
  `(α + r)' ≡ α' (mod B)` whenever `r ≡ z ^ p (mod B ^ 2)`.
* `no_sqf_sqf_overlap`: zero squarefree-squarefree overlap.
-/

namespace NapNewTheorems

open Polynomial

/-! ## 1. The collision polynomial and its independence of `B₀` -/

section Collision

variable {R : Type*} [CommRing R]

/-- The Wave S24-1 collision polynomial
`F_B(M₁, M₂) = M₂ (M₁' B' - M₁ B'')² - M₁ (M₂' B' - M₂ B'')²`. -/
noncomputable def collisionPoly (B M₁ M₂ : R[X]) : R[X] :=
  M₂ * (derivative M₁ * derivative B - M₁ * derivative (derivative B)) ^ 2 -
    M₁ * (derivative M₂ * derivative B - M₂ * derivative (derivative B)) ^ 2

/-- The rationalized congruence
`M₂ (M₁' B' - M₁ B'')² ≡ M₁ (M₂' B' - M₂ B'')² (mod B)` of `S24_1_REPORT.md` §4.2 is exactly
`B ∣ F_B(M₁, M₂)`. -/
theorem dvd_collisionPoly_iff (B M₁ M₂ : R[X]) :
    B ∣ collisionPoly B M₁ M₂ ↔
      Ideal.Quotient.mk (Ideal.span {B})
          (M₂ * (derivative M₁ * derivative B - M₁ * derivative (derivative B)) ^ 2) =
        Ideal.Quotient.mk (Ideal.span {B})
          (M₁ * (derivative M₂ * derivative B - M₂ * derivative (derivative B)) ^ 2) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rfl

theorem collisionPoly_self (B M : R[X]) : collisionPoly B M M = 0 := by
  unfold collisionPoly
  ring

theorem collisionPoly_swap (B M₁ M₂ : R[X]) :
    collisionPoly B M₂ M₁ = -collisionPoly B M₁ M₂ := by
  unfold collisionPoly
  ring

/-- `F_B(M₁, M₂)` depends on `B` only through `B'`. -/
theorem collisionPoly_eq_of_derivative_eq {B H : R[X]} (h : derivative B = derivative H)
    (M₁ M₂ : R[X]) : collisionPoly B M₁ M₂ = collisionPoly H M₁ M₂ := by
  unfold collisionPoly
  rw [h]

/-- **Frobenius splitting** (`S24_1_REPORT.md` §4.2): in characteristic `p`, the collision
polynomial of `B = B₀ ^ p + H` is independent of `B₀`. -/
theorem collisionPoly_pow_add_char (p : ℕ) [CharP R p] (B₀ H M₁ M₂ : R[X]) :
    collisionPoly (B₀ ^ p + H) M₁ M₂ = collisionPoly H M₁ M₂ :=
  collisionPoly_eq_of_derivative_eq (derivative_pow_add_char p B₀ H) M₁ M₂

/-- Canonical form of the Frobenius splitting: `F_B = F_{H(B)}` with `H(B) = pFreePart p B`. -/
theorem collisionPoly_pFreePart (p : ℕ) [CharP R p] (B M₁ M₂ : R[X]) :
    collisionPoly (pFreePart p B) M₁ M₂ = collisionPoly B M₁ M₂ :=
  collisionPoly_eq_of_derivative_eq (derivative_pFreePart p B) M₁ M₂

/-- Degree bound: if `deg M₁, deg M₂ ≤ m` and `deg H ≤ h` then
`deg F_H(M₁, M₂) ≤ m + 2 (m + h - 2)`. -/
theorem natDegree_collisionPoly_le {H M₁ M₂ : R[X]} {m h : ℕ} (hM₁ : M₁.natDegree ≤ m)
    (hM₂ : M₂.natDegree ≤ m) (hH : H.natDegree ≤ h) :
    (collisionPoly H M₁ M₂).natDegree ≤ m + 2 * (m + h - 2) := by
  have key : ∀ M : R[X], M.natDegree ≤ m →
      (derivative M * derivative H - M * derivative (derivative H)).natDegree ≤ m + h - 2 := by
    intro M hM
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rcases Nat.eq_zero_or_pos M.natDegree with h0 | h0
      · simp [derivative_of_natDegree_zero h0]
      rcases Nat.eq_zero_or_pos H.natDegree with h1 | h1
      · simp [derivative_of_natDegree_zero h1]
      have a := natDegree_derivative_le M
      have b := natDegree_derivative_le H
      have c := natDegree_mul_le (p := derivative M) (q := derivative H)
      omega
    · have b := natDegree_derivative_le H
      rcases Nat.lt_or_ge H.natDegree 2 with h1 | h1
      · have h2 : (derivative H).natDegree = 0 := by omega
        simp [derivative_of_natDegree_zero h2]
      have b' := natDegree_derivative_le (derivative H)
      have c := natDegree_mul_le (p := M) (q := derivative (derivative H))
      omega
  have k₁ := key M₁ hM₁
  have k₂ := key M₂ hM₂
  unfold collisionPoly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have e₁ := natDegree_mul_le (p := M₂)
      (q := (derivative M₁ * derivative H - M₁ * derivative (derivative H)) ^ 2)
    have e₂ := natDegree_pow_le
      (p := derivative M₁ * derivative H - M₁ * derivative (derivative H)) (n := 2)
    omega
  · have e₁ := natDegree_mul_le (p := M₁)
      (q := (derivative M₂ * derivative H - M₂ * derivative (derivative H)) ^ 2)
    have e₂ := natDegree_pow_le
      (p := derivative M₂ * derivative H - M₂ * derivative (derivative H)) (n := 2)
    omega

/-- The degree bound in the range of `S24_1_REPORT.md` §4.2: for `deg M_i ≤ 2 b - d - 2` and
`deg H ≤ b`, the fixed polynomial `F_H(M₁, M₂)` has degree at most `8 b - 3 d - 2`
(indeed at most `8 b - 3 d - 10`). -/
theorem natDegree_collisionPoly_le_report {H M₁ M₂ : R[X]} {b d : ℕ}
    (hM₁ : M₁.natDegree + d + 2 ≤ 2 * b) (hM₂ : M₂.natDegree + d + 2 ≤ 2 * b)
    (hH : H.natDegree ≤ b) : (collisionPoly H M₁ M₂).natDegree ≤ 8 * b - 3 * d - 2 := by
  have h := natDegree_collisionPoly_le (m := 2 * b - d - 2) (h := b) (H := H) (M₁ := M₁)
    (M₂ := M₂) (by omega) (by omega) hH
  omega

/-- For `deg M_i < 2 b`, `deg H ≤ b`, `b ≥ 1` one has `deg F_H(M₁, M₂) < 8 b`, i.e.
`⌊deg F_H / b⌋ ≤ 7`. -/
theorem natDegree_collisionPoly_div_le_seven {H M₁ M₂ : R[X]} {b : ℕ} (hb : 0 < b)
    (hM₁ : M₁.natDegree < 2 * b) (hM₂ : M₂.natDegree < 2 * b) (hH : H.natDegree ≤ b) :
    (collisionPoly H M₁ M₂).natDegree / b ≤ 7 := by
  have h := natDegree_collisionPoly_le (m := 2 * b - 1) (h := b) (H := H) (M₁ := M₁)
    (M₂ := M₂) (by omega) (by omega) hH
  have h8 : (collisionPoly H M₁ M₂).natDegree < b * 8 := by omega
  have := Nat.div_lt_of_lt_mul h8
  omega

end Collision

/-! ## 2. Counting irreducible divisors of a fixed polynomial -/

section Field

variable {K : Type*} [Field K]

/-- Distinct monic irreducible polynomials of degree `b` dividing a nonzero `F` have total
degree at most `deg F`. -/
theorem card_mul_le_natDegree_of_irreducible_dvd {F : K[X]} (hF : F ≠ 0) {b : ℕ}
    (S : Finset K[X]) (hS : ∀ B ∈ S, B.Monic ∧ Irreducible B ∧ B.natDegree = b ∧ B ∣ F) :
    S.card * b ≤ F.natDegree := by
  have hcop : (S : Set K[X]).Pairwise (Function.onFun IsCoprime fun B : K[X] => B) := by
    intro B₁ h₁ B₂ h₂ hne
    obtain ⟨m₁, i₁, -, -⟩ := hS B₁ h₁
    obtain ⟨m₂, i₂, -, -⟩ := hS B₂ h₂
    exact i₁.coprime_iff_not_dvd.mpr fun hdvd =>
      hne (eq_of_monic_of_associated m₁ m₂ (i₁.associated_of_dvd i₂ hdvd))
  have hdvd : (∏ B ∈ S, B) ∣ F :=
    Finset.prod_dvd_of_coprime (s := fun B : K[X] => B) hcop fun B hB => (hS B hB).2.2.2
  have hmonic : ∀ B ∈ S, B.Monic := fun B hB => (hS B hB).1
  have hdeg : (∏ B ∈ S, B).natDegree = S.card * b := by
    rw [natDegree_prod_of_monic _ _ hmonic, Finset.sum_congr rfl fun B hB => (hS B hB).2.2.1,
      Finset.sum_const, smul_eq_mul]
  rw [← hdeg]
  exact natDegree_le_of_dvd hdvd hF

/-- At most `⌊deg F / b⌋` distinct monic irreducible polynomials of degree `b ≥ 1` divide a
nonzero polynomial `F`. -/
theorem card_le_natDegree_div_of_irreducible_dvd {F : K[X]} (hF : F ≠ 0) {b : ℕ} (hb : 0 < b)
    (S : Finset K[X]) (hS : ∀ B ∈ S, B.Monic ∧ Irreducible B ∧ B.natDegree = b ∧ B ∣ F) :
    S.card ≤ F.natDegree / b :=
  (Nat.le_div_iff_mul_le hb).mpr (card_mul_le_natDegree_of_irreducible_dvd hF S hS)

/-- **The `7`-root bound** (`S24_1_REPORT.md` §4.2): if `F_H(M₁, M₂) ≠ 0` with `deg H ≤ b`,
`deg M₁, deg M₂ < 2 b`, then at most `7` distinct monic irreducible polynomials of degree `b`
divide `F_H(M₁, M₂)`. -/
theorem card_irreducible_dvd_collisionPoly_le_seven {b : ℕ} (hb : 0 < b) {H M₁ M₂ : K[X]}
    (hH : H.natDegree ≤ b) (hM₁ : M₁.natDegree < 2 * b) (hM₂ : M₂.natDegree < 2 * b)
    (hF : collisionPoly H M₁ M₂ ≠ 0) (S : Finset K[X])
    (hS : ∀ B ∈ S, B.Monic ∧ Irreducible B ∧ B.natDegree = b ∧ B ∣ collisionPoly H M₁ M₂) :
    S.card ≤ 7 :=
  (card_le_natDegree_div_of_irreducible_dvd hF hb S hS).trans
    (natDegree_collisionPoly_div_le_seven hb hM₁ hM₂ hH)

/-- For `(M₁, M₂) = (1, X)`: `F_B(1, X) = X B''² - (B' - X B'')²`. -/
theorem collisionPoly_one_X (B : K[X]) :
    collisionPoly B 1 X =
      X * derivative (derivative B) ^ 2 - (derivative B - X * derivative (derivative B)) ^ 2 := by
  unfold collisionPoly
  simp only [derivative_one, derivative_X]
  ring

/-- `F_B(1, X) ≠ 0` as soon as `B' ≠ 0` (parity of the degree). -/
theorem collisionPoly_one_X_ne_zero {B : K[X]} (hB : derivative B ≠ 0) :
    collisionPoly B 1 X ≠ 0 := by
  rw [collisionPoly_one_X]
  intro h0
  have h : X * derivative (derivative B) ^ 2 =
      (derivative B - X * derivative (derivative B)) ^ 2 := sub_eq_zero.mp h0
  by_cases h2 : derivative (derivative B) = 0
  · rw [h2, mul_zero, sub_zero, zero_pow two_ne_zero, mul_zero] at h
    exact hB ((pow_eq_zero_iff two_ne_zero).mp h.symm)
  · have hd := congrArg natDegree h
    rw [natDegree_X_mul (pow_ne_zero 2 h2), natDegree_pow, natDegree_pow] at hd
    omega

/-- Over a perfect field an irreducible polynomial has nonzero derivative. -/
theorem derivative_ne_zero_of_irreducible [PerfectField K] {B : K[X]} (hB : Irreducible B) :
    derivative B ≠ 0 :=
  (separable_iff_derivative_ne_zero hB).mp (PerfectField.separable_of_irreducible hB)

/-- The proper hit set: monic irreducible `B` of degree `b` with `F_B(M₁, M₂) ≠ 0` and
`B ∣ F_B(M₁, M₂)`. -/
def properHitSet (b : ℕ) (M₁ M₂ : K[X]) : Set K[X] :=
  {B | B.Monic ∧ Irreducible B ∧ B.natDegree = b ∧
    collisionPoly B M₁ M₂ ≠ 0 ∧ B ∣ collisionPoly B M₁ M₂}

/-- The degenerate set: monic irreducible `B` of degree `b` whose collision polynomial
`F_B(M₁, M₂)` vanishes identically (e.g. `M₁ = M₂`, or `B'' = 0` and `M₁' = M₂' = 0` in
characteristic `3`, cf. the spike audit of `S24_1_REPORT.md` §4.3). -/
def degenerateSet (b : ℕ) (M₁ M₂ : K[X]) : Set K[X] :=
  {B | B.Monic ∧ Irreducible B ∧ B.natDegree = b ∧ collisionPoly B M₁ M₂ = 0}

/-- The full hit set of `S24_1_REPORT.md` §4.2: monic irreducible `B` of degree `b` satisfying
the rationalized congruence `B ∣ F_B(M₁, M₂)`; `N_hit(M₁, M₂)` is its cardinality. -/
def hitSet (b : ℕ) (M₁ M₂ : K[X]) : Set K[X] :=
  {B | B.Monic ∧ Irreducible B ∧ B.natDegree = b ∧ B ∣ collisionPoly B M₁ M₂}

theorem hitSet_eq_union (b : ℕ) (M₁ M₂ : K[X]) :
    hitSet b M₁ M₂ = properHitSet b M₁ M₂ ∪ degenerateSet b M₁ M₂ := by
  ext B
  simp only [hitSet, properHitSet, degenerateSet, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨m, i, d, hdvd⟩
    by_cases h0 : collisionPoly B M₁ M₂ = 0
    · exact Or.inr ⟨m, i, d, h0⟩
    · exact Or.inl ⟨m, i, d, h0, hdvd⟩
  · rintro (⟨m, i, d, -, hdvd⟩ | ⟨m, i, d, h0⟩)
    · exact ⟨m, i, d, hdvd⟩
    · exact ⟨m, i, d, by rw [h0]; exact dvd_zero B⟩

/-- Over a perfect field (e.g. a finite field) the pair `(M₁, M₂) = (1, X)` has no degenerate
fibre. -/
theorem degenerateSet_one_X_eq_empty [PerfectField K] (b : ℕ) :
    degenerateSet b (1 : K[X]) X = ∅ := by
  ext B
  simp only [degenerateSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, i, -, h0⟩
  exact collisionPoly_one_X_ne_zero (derivative_ne_zero_of_irreducible i) h0

end Field

/-! ## 3. Counting the Frobenius fibres `H(B)` of monic polynomials of degree `b` -/

section FreeExponents

/-- The exponents `n < b` that are not divisible by `p`: the free coefficients of
`H(B) = pFreePart p B` for monic `B` of degree `b`. -/
def freeExponents (p b : ℕ) : Finset ℕ := (Finset.range b).filter (fun n => ¬ p ∣ n)

theorem card_filter_dvd_range {p : ℕ} (hp : 0 < p) (b : ℕ) :
    ((Finset.range b).filter (fun n => p ∣ n)).card = (b + p - 1) / p := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Nat.div_eq_of_lt (show p - 1 < p by omega)]
  · have hset : (Finset.range b).filter (fun n => p ∣ n) =
        insert 0 ((Finset.Ioc 0 (b - 1)).filter (fun x => p ∣ x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      constructor
      · rintro ⟨hx, hd⟩
        rcases Nat.eq_zero_or_pos x with rfl | hx0
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hx0, by omega⟩, hd⟩
      · rintro (rfl | ⟨⟨hx0, hx⟩, hd⟩)
        · exact ⟨hb, dvd_zero p⟩
        · exact ⟨by omega, hd⟩
    rw [hset, Finset.card_insert_of_notMem (by simp), Nat.Ioc_filter_dvd_card_eq_div]
    have h1 : b + p - 1 = (b - 1) + p := by omega
    rw [h1, Nat.add_div_right _ hp]

/-- `#{n < b : p ∤ n} = b - ⌈b / p⌉`. -/
theorem card_freeExponents {p : ℕ} (hp : 0 < p) (b : ℕ) :
    (freeExponents p b).card = b - (b + p - 1) / p := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range b) (fun n => p ∣ n)
  rw [card_filter_dvd_range hp, Finset.card_range] at h
  unfold freeExponents
  omega

/-- `b - ⌈b / p⌉ ≤ (1 - 1 / p) b`. -/
theorem natCast_sub_ceilDiv_le {p : ℕ} (hp : 0 < p) (b : ℕ) :
    ((b - (b + p - 1) / p : ℕ) : ℝ) ≤ (1 - 1 / (p : ℝ)) * b := by
  have h1 : b ≤ p * ((b + p - 1) / p) := by
    have h2 := Nat.div_add_mod (b + p - 1) p
    have h3 := Nat.mod_lt (b + p - 1) hp
    omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h1R : (b : ℝ) ≤ p * ((b + p - 1) / p : ℕ) := by exact_mod_cast h1
  have h2 : (b : ℝ) / p ≤ ((b + p - 1) / p : ℕ) := by
    rw [div_le_iff₀ hpR]
    linarith
  rcases le_or_gt ((b + p - 1) / p) b with hcb | hcb
  · rw [Nat.cast_sub hcb]
    have h3 : (1 - 1 / (p : ℝ)) * b = b - b / p := by ring
    rw [h3]
    linarith
  · rw [Nat.sub_eq_zero_of_le hcb.le, Nat.cast_zero]
    have h3 : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hpR]
      exact_mod_cast hp
    exact mul_nonneg h3 (Nat.cast_nonneg b)

end FreeExponents

section FibreCount

variable {R : Type*} [CommRing R] (p : ℕ)

/-- Two monic polynomials of degree `b` whose coefficients agree at all exponents `n < b`,
`p ∤ n`, have the same `p`-free part. -/
theorem pFreePart_eq_of_coeff_eq {b : ℕ} {B₁ B₂ : R[X]} (m₁ : B₁.Monic) (d₁ : B₁.natDegree = b)
    (m₂ : B₂.Monic) (d₂ : B₂.natDegree = b)
    (h : ∀ n ∈ freeExponents p b, B₁.coeff n = B₂.coeff n) :
    pFreePart p B₁ = pFreePart p B₂ := by
  ext n
  rw [coeff_pFreePart, coeff_pFreePart]
  split_ifs with hp
  · rfl
  · rcases lt_trichotomy n b with hn | hn | hn
    · exact h n (by simp [freeExponents, hn, hp])
    · have e₁ : B₁.coeff n = 1 := by rw [hn, ← d₁]; exact m₁.coeff_natDegree
      have e₂ : B₂.coeff n = 1 := by rw [hn, ← d₂]; exact m₂.coeff_natDegree
      rw [e₁, e₂]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The monic polynomials of degree `b` over a finite ring with `q` elements have at most
`q ^ #{n < b : p ∤ n}` distinct `p`-free parts. -/
theorem card_image_pFreePart_le [Fintype R] [DecidableEq R[X]] {b : ℕ} (S : Finset R[X])
    (hS : ∀ B ∈ S, B.Monic ∧ B.natDegree = b) :
    (S.image (pFreePart p)).card ≤ Fintype.card R ^ (freeExponents p b).card := by
  classical
  let φ : R[X] → (freeExponents p b → R) := fun H i => H.coeff i
  have hinj : Set.InjOn φ (S.image (pFreePart p) : Set R[X]) := by
    intro H₁ h₁ H₂ h₂ hφ
    rw [Finset.mem_coe, Finset.mem_image] at h₁ h₂
    obtain ⟨B₁, hB₁, rfl⟩ := h₁
    obtain ⟨B₂, hB₂, rfl⟩ := h₂
    apply pFreePart_eq_of_coeff_eq p (hS B₁ hB₁).1 (hS B₁ hB₁).2 (hS B₂ hB₂).1 (hS B₂ hB₂).2
    intro n hn
    have hpn : ¬ p ∣ n := (Finset.mem_filter.mp hn).2
    have hc := congrFun hφ ⟨n, hn⟩
    simpa [φ, coeff_pFreePart, hpn] using hc
  calc (S.image (pFreePart p)).card
      ≤ (Finset.univ : Finset (freeExponents p b → R)).card :=
        Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = Fintype.card R ^ (freeExponents p b).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

end FibreCount

/-! ## 4. The unconditional collision bound `N_hit ≤ 7 q ^ ((1 - 1 / p) b)` -/

section FiniteField

variable {F : Type*} [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- **Wave S24-1 Frobenius-splitting collision bound (finset form).** Let `F` be a finite field
of characteristic `p` with `q` elements, `b ≥ 1` and `deg M₁, deg M₂ < 2 b`. Any family of
distinct monic irreducible `B` of degree `b` with `F_B(M₁, M₂) ≠ 0` and
`B ∣ F_B(M₁, M₂)` has at most `7 q ^ (b - ⌈b / p⌉)` members. -/
theorem card_proper_hits_le {b : ℕ} (hb : 0 < b) {M₁ M₂ : F[X]} (hM₁ : M₁.natDegree < 2 * b)
    (hM₂ : M₂.natDegree < 2 * b) (S : Finset F[X])
    (hS : ∀ B ∈ S, B.Monic ∧ Irreducible B ∧ B.natDegree = b ∧
      collisionPoly B M₁ M₂ ≠ 0 ∧ B ∣ collisionPoly B M₁ M₂) :
    S.card ≤ 7 * Fintype.card F ^ (b - (b + p - 1) / p) := by
  classical
  have hfib : ∀ H ∈ S.image (pFreePart p), (S.filter fun B => pFreePart p B = H).card ≤ 7 := by
    intro H hH
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨-, -, d₁, hne₁, -⟩ := hS B₁ hB₁
    refine card_irreducible_dvd_collisionPoly_le_seven hb (H := pFreePart p B₁) (M₁ := M₁)
      (M₂ := M₂) ((natDegree_pFreePart_le p B₁).trans d₁.le) hM₁ hM₂ ?_ _ ?_
    · rwa [collisionPoly_pFreePart]
    · intro B hB
      obtain ⟨hBS, hBH⟩ := Finset.mem_filter.mp hB
      obtain ⟨m, i, d, -, hdvd⟩ := hS B hBS
      refine ⟨m, i, d, ?_⟩
      rw [← hBH, collisionPoly_pFreePart]
      exact hdvd
  calc S.card ≤ 7 * (S.image (pFreePart p)).card := Finset.card_le_mul_card_image S 7 hfib
    _ ≤ 7 * Fintype.card F ^ (freeExponents p b).card :=
        Nat.mul_le_mul_left 7
          (card_image_pFreePart_le p S fun B hB => ⟨(hS B hB).1, (hS B hB).2.2.1⟩)
    _ = 7 * Fintype.card F ^ (b - (b + p - 1) / p) := by
        rw [card_freeExponents (Fact.out : p.Prime).pos]

end FiniteField

section FiniteFieldSets

variable {F : Type*} [Field F] [Fintype F]

theorem finite_setOf_monic_natDegree_eq (b : ℕ) :
    {B : F[X] | B.Monic ∧ B.natDegree = b}.Finite := by
  have hfin : ((degreeLT F (b + 1) : Submodule F F[X]) : Set F[X]).Finite := by
    have : Finite (degreeLT F (b + 1)) :=
      Finite.of_equiv _ (degreeLTEquiv F (b + 1)).symm.toEquiv
    exact Set.finite_coe_iff.mp this
  refine hfin.subset fun B hB => ?_
  rw [SetLike.mem_coe, mem_degreeLT]
  refine degree_le_natDegree.trans_lt ?_
  rw [hB.2]
  exact_mod_cast Nat.lt_succ_self b

theorem properHitSet_finite (b : ℕ) (M₁ M₂ : F[X]) : (properHitSet b M₁ M₂).Finite :=
  (finite_setOf_monic_natDegree_eq b).subset fun _ hB => ⟨hB.1, hB.2.2.1⟩

theorem degenerateSet_finite (b : ℕ) (M₁ M₂ : F[X]) : (degenerateSet b M₁ M₂).Finite :=
  (finite_setOf_monic_natDegree_eq b).subset fun _ hB => ⟨hB.1, hB.2.2.1⟩

theorem hitSet_finite (b : ℕ) (M₁ M₂ : F[X]) : (hitSet b M₁ M₂).Finite :=
  (finite_setOf_monic_natDegree_eq b).subset fun _ hB => ⟨hB.1, hB.2.2.1⟩

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- **Wave S24-1 Frobenius-splitting collision bound (set form).** The number of monic
irreducible `B` of degree `b` with `F_B(M₁, M₂) ≠ 0` and `B ∣ F_B(M₁, M₂)` is at most
`7 q ^ (b - ⌈b / p⌉)`. -/
theorem ncard_properHitSet_le {b : ℕ} (hb : 0 < b) {M₁ M₂ : F[X]} (hM₁ : M₁.natDegree < 2 * b)
    (hM₂ : M₂.natDegree < 2 * b) :
    (properHitSet b M₁ M₂).ncard ≤ 7 * Fintype.card F ^ (b - (b + p - 1) / p) := by
  classical
  have hfin := properHitSet_finite b M₁ M₂
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_proper_hits_le p hb hM₁ hM₂ _ fun B hB => hfin.mem_toFinset.mp hB

/-- **`N_hit(M₁, M₂) ≤ 7 q ^ (b - ⌈b / p⌉) + N_deg(M₁, M₂)`**: the collision bound of
`S24_1_REPORT.md` §4.2 with the degenerate fibres `F_H(M₁, M₂) = 0` counted explicitly. -/
theorem ncard_hitSet_le {b : ℕ} (hb : 0 < b) {M₁ M₂ : F[X]} (hM₁ : M₁.natDegree < 2 * b)
    (hM₂ : M₂.natDegree < 2 * b) :
    (hitSet b M₁ M₂).ncard ≤
      7 * Fintype.card F ^ (b - (b + p - 1) / p) + (degenerateSet b M₁ M₂).ncard := by
  rw [hitSet_eq_union]
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add_right (ncard_properHitSet_le p hb hM₁ hM₂) _)

/-- If no monic irreducible `B` of degree `b` has `F_B(M₁, M₂) = 0`, then
`N_hit(M₁, M₂) ≤ 7 q ^ (b - ⌈b / p⌉)`. -/
theorem ncard_hitSet_le_of_degenerateSet_eq_empty {b : ℕ} (hb : 0 < b) {M₁ M₂ : F[X]}
    (hM₁ : M₁.natDegree < 2 * b) (hM₂ : M₂.natDegree < 2 * b)
    (hdeg : degenerateSet b M₁ M₂ = ∅) :
    (hitSet b M₁ M₂).ncard ≤ 7 * Fintype.card F ^ (b - (b + p - 1) / p) := by
  have h := ncard_hitSet_le p hb hM₁ hM₂
  rw [hdeg, Set.ncard_empty, add_zero] at h
  exact h

/-- Real-exponent form of the collision bound, exactly as stated in `S24_1_REPORT.md` §4.2:
the number of proper hits is at most `7 q ^ ((1 - 1 / p) b)`. -/
theorem ncard_properHitSet_le_rpow {b : ℕ} (hb : 0 < b) {M₁ M₂ : F[X]}
    (hM₁ : M₁.natDegree < 2 * b) (hM₂ : M₂.natDegree < 2 * b) :
    ((properHitSet b M₁ M₂).ncard : ℝ) ≤
      7 * (Fintype.card F : ℝ) ^ ((1 - 1 / (p : ℝ)) * b) := by
  have h := ncard_properHitSet_le p hb hM₁ hM₂
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  calc ((properHitSet b M₁ M₂).ncard : ℝ)
      ≤ ((7 * Fintype.card F ^ (b - (b + p - 1) / p) : ℕ) : ℝ) := by exact_mod_cast h
    _ = 7 * (Fintype.card F : ℝ) ^ ((b - (b + p - 1) / p : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        push_cast
        rfl
    _ ≤ 7 * (Fintype.card F : ℝ) ^ ((1 - 1 / (p : ℝ)) * b) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq
            (natCast_sub_ceilDiv_le (Fact.out : p.Prime).pos b)) (by norm_num)

/-- `N_hit(M₁, M₂) ≤ 7 q ^ ((1 - 1 / p) b)` whenever there is no degenerate fibre. -/
theorem ncard_hitSet_le_rpow {b : ℕ} (hb : 0 < b) {M₁ M₂ : F[X]} (hM₁ : M₁.natDegree < 2 * b)
    (hM₂ : M₂.natDegree < 2 * b) (hdeg : degenerateSet b M₁ M₂ = ∅) :
    ((hitSet b M₁ M₂).ncard : ℝ) ≤ 7 * (Fintype.card F : ℝ) ^ ((1 - 1 / (p : ℝ)) * b) := by
  have h : hitSet b M₁ M₂ = properHitSet b M₁ M₂ := by
    rw [hitSet_eq_union, hdeg, Set.union_empty]
  rw [h]
  exact ncard_properHitSet_le_rpow p hb hM₁ hM₂

/-- A fully unconditional instance: for `(M₁, M₂) = (1, X)` over a finite field,
`N_hit(1, X) ≤ 7 q ^ (b - ⌈b / p⌉)` for every `b ≥ 1`. -/
theorem ncard_hitSet_one_X_le {b : ℕ} (hb : 0 < b) :
    (hitSet b (1 : F[X]) X).ncard ≤ 7 * Fintype.card F ^ (b - (b + p - 1) / p) :=
  ncard_hitSet_le_of_degenerateSet_eq_empty p hb (by rw [natDegree_one]; omega)
    (by rw [natDegree_X]; omega) (degenerateSet_one_X_eq_empty b)

end FiniteFieldSets

/-! ## 5. Exact derivative invariance `(α + z ^ p)' ≡ α' (mod B)` -/

section DerivativeInvariance

variable {R : Type*} [CommRing R] (p : ℕ) [CharP R p]

/-- If `r ≡ z ^ p (mod B ^ 2)` in characteristic `p`, then `B ∣ r'`
(`r_z' = -q_z' B² - 2 q_z B B'`, `S24_1_REPORT.md` §2.1 item 2). -/
theorem dvd_derivative_of_sq_dvd_pow_sub {B z r : R[X]} (h : B ^ 2 ∣ z ^ p - r) :
    B ∣ derivative r := by
  obtain ⟨c, hc⟩ := h
  have hr : r = z ^ p - B ^ 2 * c := by rw [← hc]; ring
  rw [hr, derivative_sub, derivative_pow_char, derivative_mul, derivative_sq]
  exact ⟨-(C 2 * derivative B * c + B * derivative c), by ring⟩

/-- **Exact derivative invariance** (`S24_1_REPORT.md` §2.1 item 2):
`(α + r)' ≡ α' (mod B)` whenever `r ≡ z ^ p (mod B ^ 2)` in characteristic `p`. -/
theorem dvd_derivative_add_sub_derivative {B z r : R[X]} (h : B ^ 2 ∣ z ^ p - r) (α : R[X]) :
    B ∣ derivative (α + r) - derivative α := by
  rw [derivative_add, add_sub_cancel_left]
  exact dvd_derivative_of_sq_dvd_pow_sub p h

/-- Unreduced form: `(α + z ^ p)' = α'` on the nose in characteristic `p`. -/
theorem derivative_add_pow_char (α z : R[X]) : derivative (α + z ^ p) = derivative α := by
  rw [derivative_add, derivative_pow_char, add_zero]

/-- Membership criterion (necessity): if `α₀ + B α₁ ≡ z ^ p (mod B ^ 2)` then
`α₀' + B' α₁ ≡ 0 (mod B)`. -/
theorem dvd_derivative_add_derivative_mul_of_sq_dvd {B z α₀ α₁ : R[X]}
    (h : B ^ 2 ∣ z ^ p - (α₀ + B * α₁)) : B ∣ derivative α₀ + derivative B * α₁ := by
  have h1 := dvd_derivative_of_sq_dvd_pow_sub p h
  rw [derivative_add, derivative_mul] at h1
  have h2 : B ∣ B * derivative α₁ := dvd_mul_right _ _
  have h3 := dvd_sub h1 h2
  have h4 : derivative α₀ + (derivative B * α₁ + B * derivative α₁) - B * derivative α₁ =
      derivative α₀ + derivative B * α₁ := by ring
  rwa [h4] at h3

end DerivativeInvariance

section DerivativeInvarianceField

variable {K : Type*} [Field K] (p : ℕ) [CharP K p]

/-- Derivative invariance with the literal remainder `z ^ p mod B ^ 2` over a field:
`(α + (z ^ p mod B ^ 2))' ≡ α' (mod B)`. -/
theorem dvd_derivative_add_pow_mod_sub_derivative (B z α : K[X]) :
    B ∣ derivative (α + z ^ p % B ^ 2) - derivative α := by
  refine dvd_derivative_add_sub_derivative p (z := z) ⟨z ^ p / B ^ 2, ?_⟩ α
  have h := EuclideanDomain.div_add_mod (z ^ p) (B ^ 2)
  linear_combination -h

end DerivativeInvarianceField

/-! ## 6. Zero squarefree-squarefree overlap -/

section SquarefreeOverlap

variable {K : Type*} [Field K]

open scoped Classical in
/-- `Q_B(α) = B² / gcd(α, B²)`, the reduced denominator of `α / B²`
(`S24_1_REPORT.md` §2.1 item 3). -/
noncomputable def QB (B α : K[X]) : K[X] := B ^ 2 / EuclideanDomain.gcd α (B ^ 2)

open scoped Classical in
/-- `Q_B(α) ∣ B` if and only if `B ∣ α`. -/
theorem QB_dvd_iff {B : K[X]} (hB : B ≠ 0) (α : K[X]) : QB B α ∣ B ↔ B ∣ α := by
  have hgB : EuclideanDomain.gcd α (B ^ 2) ∣ B ^ 2 := EuclideanDomain.gcd_dvd_right α (B ^ 2)
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
  have hg0 : EuclideanDomain.gcd α (B ^ 2) ≠ 0 := fun h0 => hB2 (by
    rw [h0] at hgB
    exact zero_dvd_iff.mp hgB)
  have hmul : EuclideanDomain.gcd α (B ^ 2) * QB B α = B ^ 2 :=
    EuclideanDomain.mul_div_cancel' hg0 hgB
  have hQ0 : QB B α ≠ 0 := fun h0 => hB2 (by rw [← hmul, h0, mul_zero])
  constructor
  · rintro ⟨s, hs⟩
    have h1 : QB B α * (B * s) = QB B α * EuclideanDomain.gcd α (B ^ 2) := by
      calc QB B α * (B * s) = B * (QB B α * s) := by ring
        _ = B * B := by rw [← hs]
        _ = B ^ 2 := by ring
        _ = QB B α * EuclideanDomain.gcd α (B ^ 2) := hmul.symm.trans (mul_comm _ _)
    have h2 : B * s = EuclideanDomain.gcd α (B ^ 2) := mul_left_cancel₀ hQ0 h1
    exact (Dvd.intro s h2).trans (EuclideanDomain.gcd_dvd_left α (B ^ 2))
  · intro hα
    obtain ⟨t, ht⟩ : B ∣ EuclideanDomain.gcd α (B ^ 2) :=
      EuclideanDomain.dvd_gcd hα (dvd_pow_self B two_ne_zero)
    have h1 : B * (t * QB B α) = B * B := by
      calc B * (t * QB B α) = EuclideanDomain.gcd α (B ^ 2) * QB B α := by rw [ht]; ring
        _ = B ^ 2 := hmul
        _ = B * B := by ring
    have h2 : t * QB B α = B := mul_left_cancel₀ hB h1
    exact Dvd.intro_left t h2

/-- Intrinsic form of the overlap lemma: if `B` is squarefree, `B ∣ α`, `B ∣ α + z ^ p` and
`deg z < deg B`, then `z = 0`. -/
theorem eq_zero_of_dvd_of_dvd_add_pow {B α z : K[X]} {p : ℕ} (hp : p ≠ 0) (hB : Squarefree B)
    (h1 : B ∣ α) (h2 : B ∣ α + z ^ p) (hz : z.degree < B.degree) : z = 0 := by
  have h3 : B ∣ z ^ p := (dvd_add_right h1).mp h2
  have h4 : B ∣ z := (hB.dvd_pow_iff_dvd hp).mp h3
  exact eq_zero_of_dvd_of_degree_lt h4 hz

/-- **Zero squarefree-squarefree overlap** (`S24_1_REPORT.md` §2.1 item 3): for squarefree `B`
and `deg z < deg B`, if both `Q_B(α) ∣ B` and `Q_B(α + z ^ p) ∣ B` then `z = 0`. -/
theorem sqf_sqf_overlap_eq_zero {B α z : K[X]} {p : ℕ} (hp : p ≠ 0) (hB : Squarefree B)
    (h1 : QB B α ∣ B) (h2 : QB B (α + z ^ p) ∣ B) (hz : z.degree < B.degree) : z = 0 :=
  eq_zero_of_dvd_of_dvd_add_pow hp hB ((QB_dvd_iff hB.ne_zero α).mp h1)
    ((QB_dvd_iff hB.ne_zero _).mp h2) hz

/-- For a nonzero shift `z` of degree `< deg B` there is no squarefree-squarefree overlap. -/
theorem no_sqf_sqf_overlap {B α z : K[X]} {p : ℕ} (hp : p ≠ 0) (hB : Squarefree B)
    (hz0 : z ≠ 0) (hz : z.degree < B.degree) :
    ¬ (QB B α ∣ B ∧ QB B (α + z ^ p) ∣ B) :=
  fun h => hz0 (sqf_sqf_overlap_eq_zero hp hB h.1 h.2 hz)

/-- The same statement with the shifted frequency reduced modulo `B ^ 2`, i.e. for the residue
`(α + z ^ p) mod B ^ 2` as in the Farey table of the report. -/
theorem no_sqf_sqf_overlap_mod {B α z : K[X]} {p : ℕ} (hp : p ≠ 0) (hB : Squarefree B)
    (hz0 : z ≠ 0) (hz : z.degree < B.degree) :
    ¬ (QB B α ∣ B ∧ QB B ((α + z ^ p) % B ^ 2) ∣ B) := by
  rintro ⟨h1, h2⟩
  apply no_sqf_sqf_overlap hp hB hz0 hz (α := α)
  refine ⟨h1, (QB_dvd_iff hB.ne_zero _).mpr ?_⟩
  have h3 : B ∣ (α + z ^ p) % B ^ 2 := (QB_dvd_iff hB.ne_zero _).mp h2
  have h4 := EuclideanDomain.div_add_mod (α + z ^ p) (B ^ 2)
  rw [← h4]
  exact dvd_add ((dvd_pow_self B two_ne_zero).mul_right _) h3

end SquarefreeOverlap

end NapNewTheorems
