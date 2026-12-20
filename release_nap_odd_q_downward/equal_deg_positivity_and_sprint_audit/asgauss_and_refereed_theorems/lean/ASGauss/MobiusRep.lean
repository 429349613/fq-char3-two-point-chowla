import ASGauss.LocalGauss

/-!
# Theorem AS-Gauss: Squarefree & Non-Squarefree Möbius Representation (Author: nap)
Proves over ANY odd finite field `K` (`Fintype K`, `CharP K p`, `p ≠ 2`) and
ANY nontrivial additive character `ψ₀ : AddChar K ℂ`:
- `sum_fChar_prod_prime_powers`: CRT + local-ring Gauss sum product formula
- `asGauss_general`: exact formula for ALL monic `C = ∏ π ∈ s, π ^ e π` (sqf & non-sqf, incl. `p ∣ e`)
- `asGauss_sqf`: `(-g)⁻¹ ^ c * ∑ x ∈ V_c, f_x(C) = μ(C)` for ALL squarefree monic `C` (incl. `p ∣ c`)
-/

open scoped BigOperators Polynomial Classical Matrix
open Polynomial Matrix UniqueFactorizationMonoid

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [CharP K p]

private lemma sum_fChar_congr_deg (ψ₀ : AddChar K ℂ) {m n : ℕ} (h : m = n) (F : K[X]) :
    ∑ v : Fin m → K, fChar ψ₀ (polyOfVec v) F = ∑ v : Fin n → K, fChar ψ₀ (polyOfVec v) F := by
  subst h; rfl

/-- Exact sum `∑_{x ∈ V_c} f_x(∏_{π ∈ s} π^{e_π}) = ∏_{π ∈ s} localFactor(deg π, e_π)`. -/
theorem sum_fChar_prod_prime_powers (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    (s : Finset K[X]) (e : K[X] → ℕ)
    (hmon : ∀ π ∈ s, π.Monic) (hirr : ∀ π ∈ s, Irreducible π) (he : ∀ π ∈ s, 1 ≤ e π) :
    ∑ v : Fin (∏ π ∈ s, π ^ e π).natDegree → K, fChar ψ₀ (polyOfVec v) (∏ π ∈ s, π ^ e π) =
      ∏ π ∈ s, localFactor K ψ₀ π.natDegree (e π) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_fChar_congr_deg ψ₀ (by simp : (∏ π ∈ (∅ : Finset K[X]), π ^ e π).natDegree = 0)]
    simp [fChar_one]
  | insert π s hπ ih =>
    have hπm : π.Monic := hmon π (Finset.mem_insert_self π s)
    have hπi : Irreducible π := hirr π (Finset.mem_insert_self π s)
    have hπe : 1 ≤ e π := he π (Finset.mem_insert_self π s)
    have hsm : ∀ q ∈ s, q.Monic := fun q hq => hmon q (Finset.mem_insert_of_mem hq)
    have hsi : ∀ q ∈ s, Irreducible q := fun q hq => hirr q (Finset.mem_insert_of_mem hq)
    have hse : ∀ q ∈ s, 1 ≤ e q := fun q hq => he q (Finset.mem_insert_of_mem hq)
    set B : K[X] := ∏ q ∈ s, q ^ e q
    have hBm : B.Monic := Polynomial.monic_prod_of_monic _ _ fun q hq => (hsm q hq).pow (e q)
    have hcop : IsCoprime (π ^ e π) B := IsCoprime.prod_right fun q hq =>
      ((isCoprime_of_monic_irred_ne hπm (hsm q hq) hπi (hsi q hq) fun heq => hπ (heq ▸ hq)).pow_left).pow_right
    have hdeg : (π ^ e π * B).natDegree = (π ^ e π).natDegree + B.natDegree :=
      (hπm.pow _).natDegree_mul hBm
    rw [Finset.prod_insert hπ, Finset.prod_insert hπ]
    rw [sum_fChar_congr_deg ψ₀ hdeg (π ^ e π * B),
      sum_fChar_mul_coprime ψ₀ (hπm.pow _) hBm hcop, ih hsm hsi hse]
    congr 1
    rw [sum_fChar_congr_deg ψ₀ (by simp : (π ^ e π).natDegree = e π * π.natDegree) (π ^ e π)]
    exact local_ring_gauss_sum hp hψ hπm hπi hπe

/-- **Theorem AS-Gauss (general non-squarefree factorization, incl. `p ∣ e_i` and `p ∣ c`).** -/
theorem asGauss_general (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    (s : Finset K[X]) (e : K[X] → ℕ)
    (hmon : ∀ π ∈ s, π.Monic) (hirr : ∀ π ∈ s, Irreducible π) (he : ∀ π ∈ s, 1 ≤ e π) :
    let C := ∏ π ∈ s, π ^ e π
    ((-quadGauss ψ₀)⁻¹) ^ C.natDegree * ∑ v : Fin C.natDegree → K, fChar ψ₀ (polyOfVec v) C =
      ∏ π ∈ s, ((-quadGauss ψ₀)⁻¹) ^ (e π * π.natDegree) * localFactor K ψ₀ π.natDegree (e π) := by
  intro C
  have hdeg : C.natDegree = ∑ π ∈ s, e π * π.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun π hπ => (hmon π hπ).pow (e π)]
    exact Finset.sum_congr rfl fun π _ => by simp
  rw [sum_fChar_prod_prime_powers hp hψ s e hmon hirr he, hdeg,
    ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]

/-- **Theorem AS-Gauss (squarefree Möbius representation, incl. `p ∣ c`).** -/
theorem asGauss_sqf (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {C : K[X]} (hC : C.Monic) (hsqf : Squarefree C) :
    ((-quadGauss ψ₀)⁻¹) ^ C.natDegree * ∑ v : Fin C.natDegree → K, fChar ψ₀ (polyOfVec v) C =
      polyMu C := by
  have hgne : -quadGauss ψ₀ ≠ 0 := neg_ne_zero.mpr (quadGauss_ne_zero hp hψ)
  let s : Finset K[X] := (normalizedFactors C).toFinset
  have hnd : (normalizedFactors C).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro π; by_contra hgt; push Not at hgt
    have hmem : π ∈ normalizedFactors C := Multiset.count_pos.mp (by omega)
    have hle : ({π, π} : Multiset K[X]) ≤ normalizedFactors C := by
      rw [Multiset.le_iff_count]; intro x; by_cases hx : x = π
      · subst hx; simp; omega
      · simp [hx]
    have hdvd : π * π ∣ C := by
      have hp := Multiset.prod_dvd_prod_of_le hle
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hp
      exact hp.trans (UniqueFactorizationMonoid.prod_normalizedFactors hC.ne_zero).dvd
    exact (irreducible_of_normalized_factor π hmem).not_isUnit (hsqf π hdvd)
  have hmon_nf : ∀ π ∈ normalizedFactors C, π.Monic := fun π hπ => by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor π hπ]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor π hπ).ne_zero
  have hprod : ∏ π ∈ s, π ^ 1 = C := by
    simp only [pow_one, s, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnd, Multiset.map_id']
    have hpm : (normalizedFactors C).prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic (normalizedFactors C) id hmon_nf
    exact Polynomial.eq_of_monic_of_associated hpm hC
      (UniqueFactorizationMonoid.prod_normalizedFactors hC.ne_zero)
  have hmon : ∀ π ∈ s, π.Monic := fun π hπ => hmon_nf π (Multiset.mem_toFinset.mp hπ)
  have hirr : ∀ π ∈ s, Irreducible π := fun π hπ =>
    irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have hgen := asGauss_general hp hψ s (fun _ => 1) hmon hirr (fun _ _ => le_rfl)
  rw [hprod] at hgen; rw [hgen]
  have hfac : ∀ π ∈ s, ((-quadGauss ψ₀)⁻¹) ^ (1 * π.natDegree) *
      localFactor K ψ₀ π.natDegree 1 = -1 := fun π hπ => by
    have hdp : 1 ≤ π.natDegree := Nat.pos_of_ne_zero fun h0 =>
      (hirr π hπ).not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero (hmon π hπ) h0 ▸ isUnit_one)
    have hnotdvd : ¬ ringChar K ∣ 1 := by
      rw [ringChar.eq K p]; exact (CharP.char_is_prime K p).not_dvd_one
    simp only [localFactor, ite_eq_right hnotdvd, one_mul, Nat.sub_self, zero_mul, pow_zero,
      Nat.cast_one, quadChar_one, one_pow]
    have hinv : ((-quadGauss ψ₀)⁻¹) ^ π.natDegree =
        (-1 : ℂ) ^ π.natDegree * (quadGauss ψ₀ ^ π.natDegree)⁻¹ := by
      rw [inv_pow, show (-quadGauss ψ₀) ^ π.natDegree = (-1 : ℂ) ^ π.natDegree * quadGauss ψ₀ ^ π.natDegree by
        rw [← mul_pow]; simp, mul_inv,
        show ((-1 : ℂ) ^ π.natDegree)⁻¹ = (-1 : ℂ) ^ π.natDegree by
          rw [← inv_pow]; simp]
    rw [hinv]
    have hqne : quadGauss ψ₀ ^ π.natDegree ≠ 0 := pow_ne_zero _ (quadGauss_ne_zero hp hψ)
    have hsign : (-1 : ℂ) ^ π.natDegree * (-1 : ℂ) ^ (π.natDegree - 1) = -1 := by
      rw [← pow_add, show π.natDegree + (π.natDegree - 1) = 2 * (π.natDegree - 1) + 1 by omega,
        pow_add, pow_mul]; norm_num
    calc (-1 : ℂ) ^ π.natDegree * (quadGauss ψ₀ ^ π.natDegree)⁻¹ *
          ((-1 : ℂ) ^ (π.natDegree - 1) * quadGauss ψ₀ ^ π.natDegree)
        = ((-1 : ℂ) ^ π.natDegree * (-1 : ℂ) ^ (π.natDegree - 1)) *
          ((quadGauss ψ₀ ^ π.natDegree)⁻¹ * quadGauss ψ₀ ^ π.natDegree) := by ring
      _ = -1 := by rw [hsign, inv_mul_cancel₀ hqne, mul_one]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, polyMu, ite_eq_left hsqf]
  congr 1; exact (Multiset.toFinset_card_of_nodup hnd)

end

end ASGauss
