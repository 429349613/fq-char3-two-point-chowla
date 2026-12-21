-- Build note: the module imports form a linear chain on purpose, so that `lake build`
-- elaborates one Mathlib-importing module at a time (low-memory hosts).
import NapNewTheorems.S20QVdC
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Wave S22-1: the 3-line `U_L^p` quotient theorem (Author: nap)

Source: `S22_1_REPORT.md` §3 ("New Positive Theorem: The 3-Line `U_L^p` Quotient Bound").

Abstract form. Let `G` be a finite abelian group, `H ≤ G` a subgroup and `f : G → ℂ` an
`H`-invariant function. With the normalized Fourier coefficients
`f̂(χ) = |G|⁻¹ ∑_g f(g) conj χ(g)` (`fourierCoeff`):

1. `fourierCoeff_eq_zero_of_invariant`: `f̂(χ) = 0` unless `χ` is trivial on `H`;
2. `card_annihilator`: exactly `[G : H]` characters are trivial on `H`;
3. `parseval`: `∑_χ |f̂(χ)|² = 𝔼 |f|²`;
4. `sum_norm_fourierCoeff_le`: `∑_χ |f̂(χ)| ≤ √([G : H] · 𝔼 |f|²)` (Cauchy–Schwarz);
5. `sum_norm_fourierCoeff_le_sqrt_index_mul_variance`: for zero-mean `f`,
   `∑_χ |f̂(χ)| ≤ √([G : H] · Var f)`, with the sharper constant `[G : H] - 1` in
   `sum_norm_fourierCoeff_le_of_sum_eq_zero`, and the general inequality
   `∑_χ |f̂(χ)| ≤ |𝔼 f| + √(([G : H] - 1) · Var f)` in
   `sum_norm_fourierCoeff_le_norm_mean_add`.

Specializations.

* `sum_norm_fourierCoeff_le_of_nsmul_invariant` / `sum_norm_fourierCoeff_le_of_pow_invariant`:
  for `H = n G` (additive) or `H = U^n` (multiplicative), `[G : H] = #G[n]`.
* `meanSq_indicator`, `sum_indicator_eq_zero`: the centered indicator `f = Q · 1_Z - 1` of a set
  of density `1 / Q` has zero mean and `𝔼 |f|² = Q - 1`.
* `UL_quotient_bound`: the `U_L^p` quotient bound
  `∑_η |f̂_k(η)| ≤ √(q^{L-k+1} (q^k - 1)) < q^{(L+1)/2}` for the centered top-`k` Cartier
  indicator, stated for any finite abelian group `U` with `#U[p] = q^{L-k+1}` and any
  `U^p`-invariant set `Z` of density `q^{-k}`. All three hypotheses are proven for the concrete
  group `U = U_L = (1 + s F_q[s]) / (s^{L+1})`, `L = p k - p + 1`, in `S22ULConcrete.lean`,
  which yields the hypothesis-free `NapNewTheorems.UL_cartier_fourier_l1_bound`.
-/

namespace NapNewTheorems

open Finset

open scoped ComplexConjugate

/-! ## 1. Moments, centered indicators and Fourier coefficients on a finite abelian group -/

section Moments

variable {G : Type*} [Fintype G]

/-- The mean `𝔼 f = |G|⁻¹ ∑_g f(g)`. -/
noncomputable def mean (f : G → ℂ) : ℂ := (∑ g, f g) / (Fintype.card G : ℂ)

/-- The mean square `𝔼 |f|² = |G|⁻¹ ∑_g |f(g)|²`. -/
noncomputable def meanSq (f : G → ℂ) : ℝ := (∑ g, ‖f g‖ ^ 2) / (Fintype.card G : ℝ)

/-- The variance `Var f = 𝔼 |f - 𝔼 f|²`. -/
noncomputable def variance (f : G → ℂ) : ℝ := meanSq fun g => f g - mean f

theorem meanSq_nonneg (f : G → ℂ) : 0 ≤ meanSq f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem variance_nonneg (f : G → ℂ) : 0 ≤ variance f := meanSq_nonneg _

/-- The mean square is invariant under relabelling by a bijection. -/
theorem meanSq_comp_equiv {G' : Type*} [Fintype G'] (e : G ≃ G') (f : G' → ℂ) :
    meanSq (fun g => f (e g)) = meanSq f := by
  unfold meanSq
  rw [Fintype.sum_equiv e (fun g => ‖f (e g)‖ ^ 2) (fun g' => ‖f g'‖ ^ 2) fun _ => rfl,
    Fintype.card_congr e]

/-- For a zero-mean function the variance is the mean square. -/
theorem variance_eq_meanSq_of_sum_eq_zero {f : G → ℂ} (hmean : ∑ g, f g = 0) :
    variance f = meanSq f := by
  unfold variance mean
  rw [hmean, zero_div]
  simp

/-- The centered indicator `Q · 1_Z - 1` of a set `Z` of density `1 / Q` has zero mean. -/
theorem sum_indicator_eq_zero [DecidableEq G] (Z : Finset G) (Q : ℕ)
    (hZ : Q * Z.card = Fintype.card G) :
    ∑ g, ((if g ∈ Z then (Q : ℂ) else 0) - 1) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← hZ]
  push_cast
  ring

/-- The centered indicator `Q · 1_Z - 1` of a set `Z` of density `1 / Q` has mean square
`Q - 1` (`𝔼 |f_k|² = q^k - 1` in `S22_1_REPORT.md` §3). -/
theorem meanSq_indicator [Nonempty G] [DecidableEq G] (Z : Finset G) (Q : ℕ)
    (hZ : Q * Z.card = Fintype.card G) :
    meanSq (fun g => (if g ∈ Z then (Q : ℂ) else 0) - 1) = (Q : ℝ) - 1 := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hQ : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · rw [h0, zero_mul] at hZ
      exact absurd hZ.symm Fintype.card_ne_zero
    · exact h0
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hterm : ∀ g : G, ‖(if g ∈ Z then (Q : ℂ) else 0) - 1‖ ^ 2 =
      if g ∈ Z then ((Q : ℝ) - 1) ^ 2 else 1 := by
    intro g
    split_ifs
    · have h1 : ((Q : ℂ) - 1) = (((Q : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  have hsum : ∑ g, ‖(if g ∈ Z then (Q : ℂ) else 0) - 1‖ ^ 2 =
      (Z.card : ℝ) * ((Q : ℝ) - 1) ^ 2 + ((Fintype.card G : ℝ) - Z.card) := by
    simp only [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hf1 : (Finset.univ.filter fun g => g ∈ Z) = Z := by
      ext g
      simp
    have hf2 : ((Finset.univ.filter fun g => ¬ g ∈ Z).card : ℝ) =
        (Fintype.card G : ℝ) - Z.card := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
        (fun g => g ∈ Z)
      rw [hf1, Finset.card_univ] at h
      have h' : (Z.card : ℝ) + ((Finset.univ.filter fun g => ¬ g ∈ Z).card : ℝ) =
          (Fintype.card G : ℝ) := by exact_mod_cast h
      linarith
    rw [hf1, hf2]
  unfold meanSq
  rw [hsum, div_eq_iff hN.ne']
  have hZR : (Q : ℝ) * (Z.card : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hZ
  rw [← hZR]
  ring

end Moments

section Abstract

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Normalized Fourier coefficient `f̂(χ) = |G|⁻¹ ∑_g f(g) conj χ(g)`. -/
noncomputable def fourierCoeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (∑ g, f g * conj (χ g)) / (Fintype.card G : ℂ)

/-- The Fourier coefficient at the trivial character is the mean. -/
theorem fourierCoeff_zero (f : G → ℂ) : fourierCoeff f 0 = mean f := by
  unfold fourierCoeff mean
  simp

/-- **Parseval**: `∑_χ |f̂(χ)|² = 𝔼 |f|²`. -/
theorem parseval (f : G → ℂ) : ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 2 = meanSq f := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∑ χ : AddChar G ℂ, fourierCoeff f χ * conj (fourierCoeff f χ) =
      (∑ g, f g * conj (f g)) / (Fintype.card G : ℂ) := by
    calc ∑ χ : AddChar G ℂ, fourierCoeff f χ * conj (fourierCoeff f χ)
        = ∑ χ : AddChar G ℂ, (∑ g, ∑ h, f g * conj (f h) * χ (h - g)) /
            ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          unfold fourierCoeff
          rw [map_div₀, map_sum, map_natCast, div_mul_div_comm, Finset.sum_mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
          simp only [map_mul, Complex.conj_conj, AddChar.map_sub_eq_div, div_eq_mul_inv,
            AddChar.inv_apply_eq_conj]
          ring
      _ = (∑ g, ∑ h, f g * conj (f h) * ∑ χ : AddChar G ℂ, χ (h - g)) /
            ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)) := by
          rw [← Finset.sum_div]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
      _ = (∑ g, f g * conj (f g) * (Fintype.card G : ℂ)) /
            ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)) := by
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_eq_single g]
          · rw [sub_self, AddChar.sum_apply_eq_ite, ite_eq_left rfl]
          · intro h _ hne
            rw [AddChar.sum_apply_eq_ite, ite_eq_right (sub_ne_zero.mpr hne), mul_zero]
          · intro hg
            exact absurd (Finset.mem_univ g) hg
      _ = (∑ g, f g * conj (f g)) / (Fintype.card G : ℂ) := by
          rw [← Finset.sum_mul, mul_div_mul_right _ _ hN]
  unfold meanSq
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  exact key

/-- **Support of the Fourier transform**: an `H`-invariant function has `f̂(χ) = 0` for every
character `χ` that is nontrivial on `H`. -/
theorem fourierCoeff_eq_zero_of_invariant {H : AddSubgroup G} {f : G → ℂ}
    (hf : ∀ h ∈ H, ∀ g, f (g + h) = f g) {χ : AddChar G ℂ} (hχ : ∃ h ∈ H, χ h ≠ 1) :
    fourierCoeff f χ = 0 := by
  obtain ⟨h, hh, hne⟩ := hχ
  have hshift : ∑ g, f g * conj (χ g) = ∑ g, f (g + h) * conj (χ (g + h)) :=
    (Fintype.sum_equiv (Equiv.addRight h) (fun g => f (g + h) * conj (χ (g + h)))
      (fun g => f g * conj (χ g)) fun _ => rfl).symm
  have hsum : ∑ g, f g * conj (χ g) = conj (χ h) * ∑ g, f g * conj (χ g) := by
    rw [Finset.mul_sum]
    refine hshift.trans (Finset.sum_congr rfl fun g _ => ?_)
    rw [hf h hh, AddChar.map_add_eq_mul, map_mul]
    ring
  have hne' : conj (χ h) ≠ 1 := by
    intro h1
    apply hne
    have h2 := congrArg conj h1
    rwa [Complex.conj_conj, map_one] at h2
  have hzero : ∑ g, f g * conj (χ g) = 0 := by
    have h2 : (1 - conj (χ h)) * ∑ g, f g * conj (χ g) = 0 := by
      rw [sub_mul, one_mul, ← hsum, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3).symm hne'
    · exact h3
  unfold fourierCoeff
  rw [hzero, zero_div]

/-- **Size of the annihilator**: exactly `[G : H]` characters of `G` are trivial on `H`. -/
theorem card_annihilator (H : AddSubgroup G) :
    Nat.card {χ : AddChar G ℂ // ∀ h ∈ H, χ h = 1} = H.index := by
  classical
  have : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set A := Finset.univ.filter fun χ : AddChar G ℂ => ∀ h ∈ H, χ h = 1 with hA
  have hin : ∀ χ : AddChar G ℂ,
      ∑ h : H, χ (h : G) = if χ ∈ A then (Fintype.card H : ℂ) else 0 := by
    intro χ
    have h1 : ∑ h : H, χ (h : G) =
        if χ.compAddMonoidHom H.subtype = 0 then (Fintype.card H : ℂ) else 0 :=
      AddChar.sum_eq_ite (χ.compAddMonoidHom H.subtype)
    have h2 : χ.compAddMonoidHom H.subtype = 0 ↔ χ ∈ A := by
      rw [hA, Finset.mem_filter, AddChar.eq_zero_iff]
      constructor
      · intro h
        exact ⟨Finset.mem_univ _, fun x hx => h ⟨x, hx⟩⟩
      · rintro ⟨-, h⟩ x
        exact h x x.2
    rw [h1]
    exact if_congr h2 rfl rfl
  have h1 : ∑ χ : AddChar G ℂ, ∑ h : H, χ (h : G) = (Fintype.card H : ℂ) * A.card := by
    simp only [hin]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ χ : AddChar G ℂ, ∑ h : H, χ (h : G) = (Fintype.card G : ℂ) := by
    rw [Finset.sum_comm, Finset.sum_eq_single (0 : H)]
    · rw [ZeroMemClass.coe_zero, AddChar.sum_apply_eq_ite, ite_eq_left rfl]
    · intro h _ hne
      rw [AddChar.sum_apply_eq_ite, ite_eq_right]
      exact fun h0 => hne (Subtype.ext h0)
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  have h3 : Fintype.card H * A.card = Fintype.card G := by
    exact_mod_cast h1.symm.trans h2
  have h4 := H.card_mul_index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h4
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (h3.trans h4.symm)

/-- **The abstract quotient `L¹` bound (Parseval + Cauchy–Schwarz).** If `f : G → ℂ` is
invariant under the subgroup `H ≤ G`, then `∑_χ |f̂(χ)| ≤ √([G : H] · 𝔼 |f|²)`. -/
theorem sum_norm_fourierCoeff_le (H : AddSubgroup G) {f : G → ℂ}
    (hf : ∀ h ∈ H, ∀ g, f (g + h) = f g) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ≤ Real.sqrt (H.index * meanSq f) := by
  classical
  set A := Finset.univ.filter fun χ : AddChar G ℂ => ∀ h ∈ H, χ h = 1 with hA
  have hAcard : A.card = H.index := by
    rw [← card_annihilator H, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsupp : ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ = ∑ χ ∈ A, ‖fourierCoeff f χ‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun χ _ hχ => ?_
    have hex : ∃ h ∈ H, χ h ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact hχ (by rw [hA, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcon⟩)
    rw [fourierCoeff_eq_zero_of_invariant hf hex, norm_zero]
  rw [hsupp]
  apply Real.le_sqrt_of_sq_le
  calc (∑ χ ∈ A, ‖fourierCoeff f χ‖) ^ 2
      ≤ (A.card : ℝ) * ∑ χ ∈ A, ‖fourierCoeff f χ‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (A.card : ℝ) * ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
    _ = H.index * meanSq f := by rw [parseval, hAcard]

/-- Sharper form for zero-mean functions: `∑_χ |f̂(χ)| ≤ √(([G : H] - 1) · 𝔼 |f|²)`, because the
trivial character does not contribute. -/
theorem sum_norm_fourierCoeff_le_of_sum_eq_zero (H : AddSubgroup G) {f : G → ℂ}
    (hf : ∀ h ∈ H, ∀ g, f (g + h) = f g) (hmean : ∑ g, f g = 0) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ≤
      Real.sqrt (((H.index : ℝ) - 1) * meanSq f) := by
  classical
  set A := Finset.univ.filter fun χ : AddChar G ℂ => ∀ h ∈ H, χ h = 1 with hA
  have h0mem : (0 : AddChar G ℂ) ∈ A := by
    rw [hA, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h _ => rfl⟩
  have hAcard : A.card = H.index := by
    rw [← card_annihilator H, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : ((A.erase 0).card : ℝ) = (H.index : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem h0mem, Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0mem⟩), hAcard,
      Nat.cast_one]
  have hsupp : ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ =
      ∑ χ ∈ A.erase 0, ‖fourierCoeff f χ‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun χ _ hχ => ?_
    by_cases h0 : χ = 0
    · rw [h0, fourierCoeff_zero]
      unfold mean
      rw [hmean, zero_div, norm_zero]
    · have hex : ∃ h ∈ H, χ h ≠ 1 := by
        by_contra hcon
        push Not at hcon
        refine hχ (Finset.mem_erase.mpr ⟨h0, ?_⟩)
        rw [hA, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hcon⟩
      rw [fourierCoeff_eq_zero_of_invariant hf hex, norm_zero]
  rw [hsupp]
  apply Real.le_sqrt_of_sq_le
  calc (∑ χ ∈ A.erase 0, ‖fourierCoeff f χ‖) ^ 2
      ≤ ((A.erase 0).card : ℝ) * ∑ χ ∈ A.erase 0, ‖fourierCoeff f χ‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ ((A.erase 0).card : ℝ) * ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
    _ = ((H.index : ℝ) - 1) * meanSq f := by rw [parseval, hcard]

/-- **The abstract quotient theorem in the form of the contract**: if `f : G → ℂ` is invariant
under the subgroup `H ≤ G` and has zero mean, then `∑_χ |f̂(χ)| ≤ √(|G / H| · Var f)`. -/
theorem sum_norm_fourierCoeff_le_sqrt_index_mul_variance (H : AddSubgroup G) {f : G → ℂ}
    (hf : ∀ h ∈ H, ∀ g, f (g + h) = f g) (hmean : ∑ g, f g = 0) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ≤ Real.sqrt (H.index * variance f) := by
  rw [variance_eq_meanSq_of_sum_eq_zero hmean]
  refine (sum_norm_fourierCoeff_le_of_sum_eq_zero H hf hmean).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (meanSq_nonneg f)

/-- Subtracting a constant only changes the Fourier coefficient at the trivial character. -/
theorem fourierCoeff_sub_const (f : G → ℂ) (c : ℂ) (χ : AddChar G ℂ) [Decidable (χ = 0)] :
    fourierCoeff (fun g => f g - c) χ = fourierCoeff f χ - if χ = 0 then c else 0 := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconj : ∑ g, conj (χ g) = if χ = 0 then (Fintype.card G : ℂ) else 0 := by
    rw [← map_sum, AddChar.sum_eq_ite]
    split_ifs <;> simp
  have hsplit : ∑ g, (f g - c) * conj (χ g) =
      ∑ g, f g * conj (χ g) - c * ∑ g, conj (χ g) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  unfold fourierCoeff
  rw [hsplit, hconj]
  split_ifs with h0
  · field_simp
  · simp

/-- General form without the zero-mean hypothesis:
`∑_χ |f̂(χ)| ≤ |𝔼 f| + √(([G : H] - 1) · Var f)` for every `H`-invariant `f`. -/
theorem sum_norm_fourierCoeff_le_norm_mean_add (H : AddSubgroup G) {f : G → ℂ}
    (hf : ∀ h ∈ H, ∀ g, f (g + h) = f g) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ≤
      ‖mean f‖ + Real.sqrt (((H.index : ℝ) - 1) * variance f) := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : ∀ h ∈ H, ∀ g, (fun g => f g - mean f) (g + h) = (fun g => f g - mean f) g :=
    fun h hh g => by simp only [hf h hh g]
  have hmean0 : ∑ g, (f g - mean f) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold mean
    field_simp
    ring
  have hcoef : ∀ χ : AddChar G ℂ,
      fourierCoeff (fun g => f g - mean f) χ = if χ = 0 then 0 else fourierCoeff f χ := by
    intro χ
    rw [fourierCoeff_sub_const]
    split_ifs with h0
    · rw [h0, fourierCoeff_zero, sub_self]
    · rw [sub_zero]
  have hsplit : ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ =
      ‖mean f‖ + ∑ χ : AddChar G ℂ, ‖fourierCoeff (fun g => f g - mean f) χ‖ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AddChar G ℂ)),
      ← Finset.add_sum_erase Finset.univ (fun χ => ‖fourierCoeff (fun g => f g - mean f) χ‖)
        (Finset.mem_univ (0 : AddChar G ℂ)),
      fourierCoeff_zero, hcoef 0, ite_eq_left rfl, norm_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [hcoef χ, ite_eq_right (Finset.ne_of_mem_erase hχ)]
  rw [hsplit]
  exact add_le_add_right (sum_norm_fourierCoeff_le_of_sum_eq_zero H hinv hmean0) _

/-! ## 2. Multiples and powers: `H = n G` -/

/-- `[G : n G] = #G[n]`: the index of the subgroup of `n`-th multiples is the number of
`n`-torsion elements. -/
theorem index_range_nsmul (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index = Nat.card {g : G // n • g = 0} := by
  have h1 := (nsmulAddMonoidHom (α := G) n).ker.card_mul_index
  have h2 := (nsmulAddMonoidHom (α := G) n).range.card_mul_index
  rw [AddSubgroup.index_ker] at h1
  have hpos : 0 < Nat.card (nsmulAddMonoidHom (α := G) n).range := Nat.card_pos
  have h3 : Nat.card (nsmulAddMonoidHom (α := G) n).range *
      (nsmulAddMonoidHom (α := G) n).range.index =
      Nat.card (nsmulAddMonoidHom (α := G) n).range *
        Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
    rw [h2, mul_comm, h1]
  have h4 := Nat.eq_of_mul_eq_mul_left hpos h3
  rw [h4]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply])

/-- **`n`-divisible quotient bound**: if `f(g + n h) = f(g)` for all `g, h`, then
`∑_χ |f̂(χ)| ≤ √(#G[n] · 𝔼 |f|²)`. -/
theorem sum_norm_fourierCoeff_le_of_nsmul_invariant (n : ℕ) {f : G → ℂ}
    (hf : ∀ h g : G, f (g + n • h) = f g) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ≤
      Real.sqrt (Nat.card {g : G // n • g = 0} * meanSq f) := by
  rw [← index_range_nsmul n]
  refine sum_norm_fourierCoeff_le _ fun h hh g => ?_
  obtain ⟨k, rfl⟩ := AddMonoidHom.mem_range.mp hh
  rw [nsmulAddMonoidHom_apply]
  exact hf k g

/-- Zero-mean version of the `n`-divisible quotient bound, with the constant `#G[n] - 1`. -/
theorem sum_norm_fourierCoeff_le_of_nsmul_invariant_of_sum_eq_zero (n : ℕ) {f : G → ℂ}
    (hf : ∀ h g : G, f (g + n • h) = f g) (hmean : ∑ g, f g = 0) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ≤
      Real.sqrt (((Nat.card {g : G // n • g = 0} : ℝ) - 1) * meanSq f) := by
  rw [← index_range_nsmul n]
  refine sum_norm_fourierCoeff_le_of_sum_eq_zero _ (fun h hh g => ?_) hmean
  obtain ⟨k, rfl⟩ := AddMonoidHom.mem_range.mp hh
  rw [nsmulAddMonoidHom_apply]
  exact hf k g

end Abstract

/-! ## 3. Multiplicative form and the `U_L^p` quotient bound -/

section Multiplicative

variable {U : Type*} [CommGroup U] [Fintype U]

/-- **`p`-th power quotient bound** for a finite abelian group `U` written multiplicatively
(characters of `U` are the additive characters of `Additive U`): if `f(u v^n) = f(u)` for all
`u, v`, then `∑_η |f̂(η)| ≤ √(#U[n] · 𝔼 |f|²)`, where `U[n] = {u : u^n = 1}`. -/
theorem sum_norm_fourierCoeff_le_of_pow_invariant (n : ℕ) {f : U → ℂ}
    (hf : ∀ v u : U, f (u * v ^ n) = f u) :
    ∑ η : AddChar (Additive U) ℂ, ‖fourierCoeff (fun a : Additive U => f a.toMul) η‖ ≤
      Real.sqrt (Nat.card {u : U // u ^ n = 1} * meanSq f) := by
  have hcard : Nat.card {a : Additive U // n • a = 0} = Nat.card {u : U // u ^ n = 1} :=
    Nat.card_congr (Additive.toMul.subtypeEquiv fun a => by
      rw [← toMul_nsmul, ← toMul_zero, Additive.toMul.apply_eq_iff_eq])
  rw [← hcard, ← meanSq_comp_equiv Additive.toMul f]
  refine sum_norm_fourierCoeff_le_of_nsmul_invariant n fun h g => ?_
  simp only [toMul_add, toMul_nsmul]
  exact hf h.toMul g.toMul

/-- Zero-mean version of the `p`-th power quotient bound, with the constant `#U[n] - 1`. -/
theorem sum_norm_fourierCoeff_le_of_pow_invariant_of_sum_eq_zero (n : ℕ) {f : U → ℂ}
    (hf : ∀ v u : U, f (u * v ^ n) = f u) (hmean : ∑ u, f u = 0) :
    ∑ η : AddChar (Additive U) ℂ, ‖fourierCoeff (fun a : Additive U => f a.toMul) η‖ ≤
      Real.sqrt (((Nat.card {u : U // u ^ n = 1} : ℝ) - 1) * meanSq f) := by
  have hcard : Nat.card {a : Additive U // n • a = 0} = Nat.card {u : U // u ^ n = 1} :=
    Nat.card_congr (Additive.toMul.subtypeEquiv fun a => by
      rw [← toMul_nsmul, ← toMul_zero, Additive.toMul.apply_eq_iff_eq])
  rw [← hcard, ← meanSq_comp_equiv Additive.toMul f]
  refine sum_norm_fourierCoeff_le_of_nsmul_invariant_of_sum_eq_zero n (fun h g => ?_) ?_
  · simp only [toMul_add, toMul_nsmul]
    exact hf h.toMul g.toMul
  · rw [← hmean]
    exact Fintype.sum_equiv Additive.toMul _ _ fun _ => rfl

/-- The numerical closing step of `S22_1_REPORT.md` §3:
`√(q^{L-k+1} (q^k - 1)) < q^{(L+1)/2}` for `q ≥ 2`, `k ≤ L + 1`. -/
theorem sqrt_quotient_bound_lt {q k L : ℕ} (hq : 2 ≤ q) (hk : k ≤ L + 1) :
    Real.sqrt ((q : ℝ) ^ (L + 1 - k) * ((q : ℝ) ^ k - 1)) <
      (q : ℝ) ^ (((L : ℝ) + 1) / 2) := by
  have hq1 : (1 : ℝ) ≤ q := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hpow : (q : ℝ) ^ (L + 1 - k) * (q : ℝ) ^ k = (q : ℝ) ^ (L + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hpos : (0 : ℝ) < (q : ℝ) ^ (L + 1 - k) := pow_pos hq0 _
  have hlt : (q : ℝ) ^ (L + 1 - k) * ((q : ℝ) ^ k - 1) < (q : ℝ) ^ (L + 1) := by
    rw [mul_sub, mul_one, hpow]
    linarith
  have hsqrt : Real.sqrt ((q : ℝ) ^ (L + 1)) = (q : ℝ) ^ (((L : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 1
    push_cast
    ring
  rw [← hsqrt]
  exact Real.sqrt_lt_sqrt (mul_nonneg hpos.le (sub_nonneg.mpr (one_le_pow₀ hq1))) hlt

/-- **The `U_L^p` quotient bound** (`S22_1_REPORT.md` §3, items 1–2). Let `U` be a finite abelian
group, `p, q, k, L` natural numbers with `q ≥ 2` and `k ≤ L + 1`, and `Z ⊆ U` a subset such that

* `Z` is invariant under multiplication by `p`-th powers (Cartier invariance),
* `Z` has density `q^{-k}`: `q^k · #Z = #U`,
* `U` has `q^{L-k+1}` elements of order dividing `p` (so `[U : U^p] = q^{L-k+1}`).

Then the centered indicator `f_k = q^k · 1_Z - 1` satisfies
`∑_η |f̂_k(η)| ≤ √(q^{L-k+1} (q^k - 1)) < q^{(L+1)/2}`.

For `U = U_L = (1 + s F_q[s]) / (s^{L+1})` with `L = p k - p + 1` and `Z` the vanishing set of
the top `k` Cartier digits, the three hypotheses hold with equality (`#U_L = q^L`,
`#U_L^p = q^{k-1}`, `#Z = q^{L-k}`): see `mul_pow_mem_cartierZeroSet_iff`,
`card_cartierZeroSet`, `card_UL`, `natCard_UL_torsion` and the resulting hypothesis-free
`UL_cartier_fourier_l1_bound` in `S22ULConcrete.lean`. -/
theorem UL_quotient_bound [DecidableEq U] (p q k L : ℕ) (hq : 2 ≤ q) (hk : k ≤ L + 1)
    (Z : Finset U) (hZinv : ∀ v u : U, u * v ^ p ∈ Z ↔ u ∈ Z)
    (hZcard : q ^ k * Z.card = Fintype.card U)
    (htors : Nat.card {u : U // u ^ p = 1} = q ^ (L + 1 - k)) :
    ∑ η : AddChar (Additive U) ℂ,
        ‖fourierCoeff (fun a : Additive U => (if a.toMul ∈ Z then (q : ℂ) ^ k else 0) - 1) η‖ ≤
        Real.sqrt ((q : ℝ) ^ (L + 1 - k) * ((q : ℝ) ^ k - 1)) ∧
      Real.sqrt ((q : ℝ) ^ (L + 1 - k) * ((q : ℝ) ^ k - 1)) < (q : ℝ) ^ (((L : ℝ) + 1) / 2) := by
  refine ⟨?_, sqrt_quotient_bound_lt hq hk⟩
  have hinv : ∀ v u : U, (if u * v ^ p ∈ Z then (q : ℂ) ^ k else 0) - 1 =
      (if u ∈ Z then (q : ℂ) ^ k else 0) - 1 := by
    intro v u
    simp only [hZinv v u]
  have hbound := sum_norm_fourierCoeff_le_of_pow_invariant p
    (f := fun u : U => (if u ∈ Z then (q : ℂ) ^ k else 0) - 1) hinv
  have hms : meanSq (fun u : U => (if u ∈ Z then (q : ℂ) ^ k else 0) - 1) = (q : ℝ) ^ k - 1 := by
    have h := meanSq_indicator Z (q ^ k) hZcard
    simp only [Nat.cast_pow] at h
    exact h
  rw [hms, htors, Nat.cast_pow] at hbound
  exact hbound

end Multiplicative

end NapNewTheorems
