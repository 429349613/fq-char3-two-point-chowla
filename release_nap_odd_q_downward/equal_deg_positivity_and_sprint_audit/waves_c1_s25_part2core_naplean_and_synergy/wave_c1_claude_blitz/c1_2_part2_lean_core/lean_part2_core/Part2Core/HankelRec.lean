import Part2Core.HankelBasic

/-!
# `lem:odd-rec`: the Hankel rank recursion (Author: nap)

Formalization of `lem:odd-rec` of `hexagon:2612.01695v1` (L2845-2889) over an arbitrary
field `k` (no hypothesis on the characteristic is needed).

Dictionary (see `Part2Core.HankelBasic`): `a n = res(t^n λ)` is the coefficient of
`t^{-n-1}`, `hankel a l₁ l₂ = H_λ^{l₁,l₂}`, and for a monic `Q` of degree `e`

* "`λ` agrees with some `P / Q` through `N` places at infinity" is
  `∀ i, i + e < N → resPair a (X ^ i * Q) = 0`, i.e. `∑ j, Q_j a (i + j) = 0`
  (`resPair_X_pow_mul`);
* "`P / Q` is reduced" is `(hankel a e e).det ≠ 0` (Kronecker's criterion; equivalently
  `LeadingNondeg a e`, and equivalently minimality of `deg Q`, `leadingNondeg_of_minimal`).

Main results, in the order of the statement of the lemma:

* `odd_rec_direct`: if `rank H < min l₁ l₂` there is such a `Q` with `e ≤ rank H` and
  agreement through `l₁ + l₂ - 1 - (rank H - e)` places;
* `odd_rec_rank_le`: a recurrence through all but the last `t₁` positions forces
  `rank H ≤ e + t₁`;
* `odd_rec_rank_eq`: if the discrepancy starts at the first of the last `t₁` positions and
  `e + t₁ ≤ min l₁ l₂`, then `rank H = e + t₁`;
* `odd_rec_kernel`: in that case `H c = 0` iff `Q ∣ c(X)` and `deg c(X) < l₂ - t₁`
  (only `e + t₁ ≤ l₁` is needed for this part).
-/

open Polynomial

open scoped Matrix

namespace Part2Core

variable {k : Type*} [Field k]

/-- **Converse bound** (kernel form of `odd_rec_rank_le`). -/
theorem rank_hankel_le (a : ℕ → k) {l₁ l₂ t₁ : ℕ} {Q : k[X]} (hQ : Q.Monic)
    (hrec : ∀ i, i + Q.natDegree + t₁ + 1 < l₁ + l₂ → resPair a (X ^ i * Q) = 0) :
    (hankel a l₁ l₂).rank ≤ Q.natDegree + t₁ := by
  by_cases hl : l₂ ≤ Q.natDegree + t₁
  · exact le_trans (Matrix.rank_le_width _) hl
  · have hs : Q.natDegree + (l₂ - (Q.natDegree + t₁)) ≤ l₂ := by omega
    have hker : ∀ d : Fin (l₂ - (Q.natDegree + t₁)) → k,
        hankel a l₁ l₂ *ᵥ mulBox Q (l₂ - (Q.natDegree + t₁)) l₂ d = 0 := by
      intro d
      rw [hankel_mulVec_eq_zero_iff, toPoly_mulBox hs]
      intro i hi
      refine resPair_X_pow_mul_mul_eq_zero fun j hj => hrec _ ?_
      have hj' : j < l₂ - (Q.natDegree + t₁) :=
        lt_of_coeff_ne_zero_of_degree_lt (degree_toPoly_lt d) hj
      omega
    have key := rank_add_le_of_mulVec_eq_zero (hankel a l₁ l₂)
      (mulBox Q (l₂ - (Q.natDegree + t₁)) l₂) (mulBox_injective hQ hs) hker
    omega

/-- **Kernel description at the level of polynomials.**  Under the hypotheses of the
converse part of `lem:odd-rec` (recurrence outside the last `t₁` positions, discrepancy at
the first of them, `e + t₁ ≤ l₁`), a polynomial `g` of degree `< l₂` is orthogonal to
`1, …, X^{l₁-1}` iff `Q ∣ g` and `deg g < l₂ - t₁`. -/
theorem isHankelKer_iff_dvd {a : ℕ → k} {l₁ l₂ t₁ : ℕ} {Q : k[X]} (hQ : Q.Monic)
    (hnd : LeadingNondeg a Q.natDegree) (h₁ : Q.natDegree + t₁ ≤ l₁)
    (hrec : ∀ i, i + Q.natDegree + t₁ + 1 < l₁ + l₂ → resPair a (X ^ i * Q) = 0)
    (hdisc : 0 < t₁ → resPair a (X ^ (l₁ + l₂ - 1 - t₁ - Q.natDegree) * Q) ≠ 0)
    {g : k[X]} (hgdeg : g.degree < l₂) :
    IsHankelKer a l₁ g ↔ Q ∣ g ∧ g.degree < (l₂ - t₁ : ℕ) := by
  constructor
  · intro hker
    have hdvd : Q ∣ g :=
      dvd_of_isHankelKer hQ hnd (by omega) (fun j hj => hrec j (by omega)) hgdeg hker
    refine ⟨hdvd, ?_⟩
    obtain ⟨s, rfl⟩ := hdvd
    by_cases hs0 : s = 0
    · rw [hs0, mul_zero, degree_zero]
      exact WithBot.bot_lt_coe _
    · have hg0 : Q * s ≠ 0 := mul_ne_zero hQ.ne_zero hs0
      have hnat : (Q * s).natDegree = Q.natDegree + s.natDegree := hQ.natDegree_mul' hs0
      have hlt : (Q * s).natDegree < l₂ := (natDegree_lt_iff_degree_lt hg0).mpr hgdeg
      rw [← natDegree_lt_iff_degree_lt hg0]
      by_cases ht : t₁ = 0
      · omega
      · have hK := natDegree_add_le_of_isHankelKer (a := a) (Q := Q) (s := s) (l₁ := l₁)
          (L := l₁ + l₂ - 1 - t₁ - Q.natDegree) (fun j hj => hrec j (by omega))
          (hdisc (Nat.pos_of_ne_zero ht)) hs0 (by omega) hker
        omega
  · rintro ⟨⟨s, rfl⟩, hdeg⟩ i hi
    refine resPair_X_pow_mul_mul_eq_zero fun j hj => hrec _ ?_
    have hs0 : s ≠ 0 := fun h0 => hj (by rw [h0, coeff_zero])
    have hg0 : Q * s ≠ 0 := mul_ne_zero hQ.ne_zero hs0
    have hnat : (Q * s).natDegree = Q.natDegree + s.natDegree := hQ.natDegree_mul' hs0
    have hlt : (Q * s).natDegree < l₂ - t₁ := (natDegree_lt_iff_degree_lt hg0).mpr hdeg
    have hjle : j ≤ s.natDegree := le_natDegree_of_ne_zero hj
    omega

/-- **Rank equality** (kernel form of `odd_rec_rank_eq`). -/
theorem rank_hankel_eq (a : ℕ → k) {l₁ l₂ t₁ : ℕ} {Q : k[X]} (hQ : Q.Monic)
    (hnd : LeadingNondeg a Q.natDegree) (h₁ : Q.natDegree + t₁ ≤ l₁)
    (h₂ : Q.natDegree + t₁ ≤ l₂)
    (hrec : ∀ i, i + Q.natDegree + t₁ + 1 < l₁ + l₂ → resPair a (X ^ i * Q) = 0)
    (hdisc : 0 < t₁ → resPair a (X ^ (l₁ + l₂ - 1 - t₁ - Q.natDegree) * Q) ≠ 0) :
    (hankel a l₁ l₂).rank = Q.natDegree + t₁ := by
  refine le_antisymm (rank_hankel_le a hQ hrec) ?_
  have hker : ∀ d : Fin l₂ → k, hankel a l₁ l₂ *ᵥ d = 0 →
      ∃ u, mulBox Q (l₂ - t₁ - Q.natDegree) l₂ u = d := by
    intro d hd
    rw [hankel_mulVec_eq_zero_iff] at hd
    obtain ⟨⟨s, hs⟩, hdeg⟩ :=
      (isHankelKer_iff_dvd hQ hnd h₁ hrec hdisc (degree_toPoly_lt d)).mp hd
    have hsdeg : s.degree < (l₂ - t₁ - Q.natDegree : ℕ) := by
      by_cases hs0 : s = 0
      · rw [hs0, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [← natDegree_lt_iff_degree_lt hs0]
        have hg0 : Q * s ≠ 0 := mul_ne_zero hQ.ne_zero hs0
        have hnat : (Q * s).natDegree = Q.natDegree + s.natDegree := hQ.natDegree_mul' hs0
        rw [hs] at hdeg
        have hlt : (Q * s).natDegree < l₂ - t₁ := (natDegree_lt_iff_degree_lt hg0).mpr hdeg
        omega
    refine ⟨coeffVec _ s, ?_⟩
    rw [mulBox_apply, toPoly_coeffVec hsdeg, ← hs, coeffVec_toPoly]
  have key := le_rank_add_of_ker_le (hankel a l₁ l₂) LinearMap.id
    (mulBox Q (l₂ - t₁ - Q.natDegree) l₂) hker
  omega

/-- A Hankel matrix of rank `< l₂` has a nonzero kernel polynomial. -/
theorem exists_ne_zero_isHankelKer_of_rank_lt (a : ℕ → k) {l₁ l₂ : ℕ}
    (h : (hankel a l₁ l₂).rank < l₂) :
    ∃ g : k[X], g ≠ 0 ∧ g.degree < l₂ ∧ IsHankelKer a l₁ g := by
  by_contra hall
  have hker : ∀ d : Fin l₂ → k, hankel a l₁ l₂ *ᵥ d = 0 →
      ∃ u : Fin 0 → k, (0 : (Fin 0 → k) →ₗ[k] (Fin l₂ → k)) u = d := by
    intro d hd
    rw [hankel_mulVec_eq_zero_iff] at hd
    have hd0 : toPoly l₂ d = 0 := by
      by_contra hne
      exact hall ⟨_, hne, degree_toPoly_lt d, hd⟩
    refine ⟨0, ?_⟩
    rw [LinearMap.zero_apply]
    exact (toPoly_injective l₂ (hd0.trans (map_zero (toPoly l₂)).symm)).symm
  have key := le_rank_add_of_ker_le (hankel a l₁ l₂) LinearMap.id 0 hker
  omega

/-- The first dependent column: a monic kernel polynomial of minimal degree. -/
theorem exists_monic_minimal_isHankelKer {a : ℕ → k} {l₁ l₂ : ℕ}
    (hex : ∃ g : k[X], g ≠ 0 ∧ g.degree < l₂ ∧ IsHankelKer a l₁ g) :
    ∃ Q : k[X], Q.Monic ∧ Q.natDegree < l₂ ∧ IsHankelKer a l₁ Q ∧
      ∀ g : k[X], g ≠ 0 → IsHankelKer a l₁ g → Q.natDegree ≤ g.natDegree := by
  classical
  have hex' : ∃ n, ∃ g : k[X], g ≠ 0 ∧ g.degree < l₂ ∧ IsHankelKer a l₁ g ∧
      g.natDegree = n := by
    obtain ⟨g, h1, h2, h3⟩ := hex
    exact ⟨_, g, h1, h2, h3, rfl⟩
  obtain ⟨g, hg0, hgdeg, hgker, hgn⟩ := Nat.find_spec hex'
  have hmin : ∀ g' : k[X], g' ≠ 0 → IsHankelKer a l₁ g' → g.natDegree ≤ g'.natDegree := by
    intro g' hg'0 hg'ker
    by_contra hcon
    have hlt : g'.natDegree < g.natDegree := not_le.mp hcon
    have hg'deg : g'.degree < l₂ := lt_trans (degree_lt_degree hlt) hgdeg
    have hfind := Nat.find_min' hex' ⟨g', hg'0, hg'deg, hg'ker, rfl⟩
    omega
  refine ⟨g * C g.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hg0, ?_, ?_, ?_⟩
  · rw [natDegree_mul_leadingCoeff_inv g hg0]
    exact (natDegree_lt_iff_degree_lt hg0).mpr hgdeg
  · intro i hi
    have h : X ^ i * (g * C g.leadingCoeff⁻¹) = C g.leadingCoeff⁻¹ * (X ^ i * g) := by ring
    rw [h, resPair_C_mul, hgker i hi, mul_zero]
  · intro g' hg'0 hg'ker
    rw [natDegree_mul_leadingCoeff_inv g hg0]
    exact hmin g' hg'0 hg'ker

/-- **Minimality gives reducedness** ("a cancellation in `P / Q` would give an earlier
dependent column", L2865-2866): a monic kernel polynomial of minimal degree has a
nondegenerate leading block. -/
theorem leadingNondeg_of_minimal {a : ℕ → k} {l₁ : ℕ} {Q : k[X]} (hQ : Q.Monic)
    (hQker : IsHankelKer a l₁ Q)
    (hQmin : ∀ g : k[X], g ≠ 0 → IsHankelKer a l₁ g → Q.natDegree ≤ g.natDegree) :
    LeadingNondeg a Q.natDegree := by
  intro ρ hρdeg hρ
  by_contra hρ0
  have hρnat : ρ.natDegree < Q.natDegree := (natDegree_lt_iff_degree_lt hρ0).mpr hρdeg
  have hker : IsHankelKer a l₁ ρ := by
    intro i hi
    by_cases hie : i < Q.natDegree
    · exact hρ i hie
    · have hsplit : X ^ i * ρ = ρ * (X ^ i %ₘ Q) + Q * (X ^ i /ₘ Q * ρ) := by
        have h := modByMonic_add_div (X ^ i : k[X]) Q
        linear_combination (-ρ) * h
      have hmod : (X ^ i %ₘ Q).degree < (Q.natDegree : WithBot ℕ) := by
        rw [← degree_eq_natDegree hQ.ne_zero]
        exact degree_modByMonic_lt _ hQ
      have h1 : resPair a (ρ * (X ^ i %ₘ Q)) = 0 :=
        resPair_mul_eq_zero fun j hj => hρ j (lt_of_coeff_ne_zero_of_degree_lt hmod hj)
      have h2 : resPair a (Q * (X ^ i /ₘ Q * ρ)) = 0 := by
        refine resPair_mul_eq_zero fun j hj => hQker j ?_
        have hjle : j ≤ (X ^ i /ₘ Q * ρ).natDegree := le_natDegree_of_ne_zero hj
        have hmul : (X ^ i /ₘ Q * ρ).natDegree ≤ (X ^ i /ₘ Q).natDegree + ρ.natDegree :=
          natDegree_mul_le
        have hdiv : (X ^ i /ₘ Q).natDegree = i - Q.natDegree := by
          rw [natDegree_divByMonic _ hQ, natDegree_X_pow]
        omega
      rw [hsplit, map_add, h1, h2, add_zero]
  have hmin := hQmin ρ hρ0 hker
  omega

/-- **Reducedness as minimality.**  For a monic `Q` of degree `e ≤ l₁` whose recurrence holds
on `l₁` rows, the leading block is nondegenerate iff no nonzero polynomial of smaller degree
satisfies the same recurrence, i.e. iff the denominator cannot be lowered. -/
theorem leadingNondeg_iff_minimal {a : ℕ → k} {l₁ : ℕ} {Q : k[X]} (hQ : Q.Monic)
    (he : Q.natDegree ≤ l₁) (hQker : IsHankelKer a l₁ Q) :
    LeadingNondeg a Q.natDegree ↔
      ∀ g : k[X], g ≠ 0 → IsHankelKer a l₁ g → Q.natDegree ≤ g.natDegree := by
  refine ⟨fun hnd g hg0 hg => ?_, leadingNondeg_of_minimal hQ hQker⟩
  by_contra hcon
  have hlt : g.natDegree < Q.natDegree := not_le.mp hcon
  exact hg0 (hnd g ((natDegree_lt_iff_degree_lt hg0).mp hlt)
    fun i hi => hg i (lt_of_lt_of_le hi he))

/-- **First claim of `lem:odd-rec`** in kernel form. -/
theorem exists_recurrence_of_rank_lt (a : ℕ → k) {l₁ l₂ : ℕ}
    (h₁ : (hankel a l₁ l₂).rank < l₁) (h₂ : (hankel a l₁ l₂).rank < l₂) :
    ∃ Q : k[X], Q.Monic ∧ Q.natDegree ≤ (hankel a l₁ l₂).rank ∧
      LeadingNondeg a Q.natDegree ∧
      ∀ i, i + (hankel a l₁ l₂).rank + 1 < l₁ + l₂ → resPair a (X ^ i * Q) = 0 := by
  obtain ⟨Q, hQ, hQl, hQker, hQmin⟩ :=
    exists_monic_minimal_isHankelKer (exists_ne_zero_isHankelKer_of_rank_lt a h₂)
  have hnd : LeadingNondeg a Q.natDegree := leadingNondeg_of_minimal hQ hQker hQmin
  -- the columns `0, …, e - 1` are independent
  have he : Q.natDegree ≤ (hankel a l₁ l₂).rank := by
    have hker : ∀ d : Fin Q.natDegree → k, hankel a l₁ l₂ *ᵥ mulBox 1 Q.natDegree l₂ d = 0 →
        ∃ u : Fin 0 → k, (0 : (Fin 0 → k) →ₗ[k] (Fin Q.natDegree → k)) u = d := by
      intro d hd
      rw [hankel_mulVec_eq_zero_iff, toPoly_mulBox_one hQl.le] at hd
      have hd0 : toPoly Q.natDegree d = 0 := by
        by_contra hne
        have hmin := hQmin _ hne hd
        have hlt : (toPoly Q.natDegree d).natDegree < Q.natDegree :=
          (natDegree_lt_iff_degree_lt hne).mpr (degree_toPoly_lt d)
        omega
      refine ⟨0, ?_⟩
      rw [LinearMap.zero_apply]
      exact (toPoly_injective _ (hd0.trans (map_zero (toPoly Q.natDegree)).symm)).symm
    have key := le_rank_add_of_ker_le (hankel a l₁ l₂) (mulBox 1 Q.natDegree l₂) 0 hker
    omega
  refine ⟨Q, hQ, he, hnd, ?_⟩
  -- the first discrepancy `L` cannot occur inside the window
  by_contra hfail
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hfail
  obtain ⟨hi₀lt, hi₀ne⟩ := Classical.not_imp.mp hi₀
  classical
  have hex : ∃ i, resPair a (X ^ i * Q) ≠ 0 := ⟨i₀, hi₀ne⟩
  have hL : resPair a (X ^ Nat.find hex * Q) ≠ 0 := Nat.find_spec hex
  have hLmin : ∀ j < Nat.find hex, resPair a (X ^ j * Q) = 0 :=
    fun j hj => not_not.mp (Nat.find_min hex hj)
  have hLi₀ : Nat.find hex ≤ i₀ := Nat.find_min' hex hi₀ne
  generalize Nat.find hex = L at hL hLmin hLi₀
  have hLl₁ : l₁ ≤ L := by
    by_contra hcon
    exact hL (hQker L (not_le.mp hcon))
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, n ≤ l₂ ∧ n ≤ L + 1 ∧ (n = l₂ ∨ n = L + 1) :=
    ⟨min l₂ (L + 1), min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  have hker : ∀ d : Fin n → k, hankel a l₁ l₂ *ᵥ mulBox 1 n l₂ d = 0 →
      ∃ u : Fin (L + 1 - l₁) → k, mulBox Q (L + 1 - l₁) n u = d := by
    intro d hd
    rw [hankel_mulVec_eq_zero_iff, toPoly_mulBox_one hn1] at hd
    have hddeg := degree_toPoly_lt d
    obtain ⟨s, hs⟩ := dvd_of_isHankelKer hQ hnd (l₁ := l₁) (l₂ := n) (by omega)
      (fun j hj => hLmin j (by omega)) hddeg hd
    have hsdeg : s.degree < (L + 1 - l₁ : ℕ) := by
      by_cases hs0 : s = 0
      · rw [hs0, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [← natDegree_lt_iff_degree_lt hs0]
        have hg0 : Q * s ≠ 0 := mul_ne_zero hQ.ne_zero hs0
        have hnat : (Q * s).natDegree = Q.natDegree + s.natDegree := hQ.natDegree_mul' hs0
        rw [hs] at hddeg hd
        have hlt : (Q * s).natDegree < n := (natDegree_lt_iff_degree_lt hg0).mpr hddeg
        have hK := natDegree_add_le_of_isHankelKer hLmin hL hs0 (by omega) hd
        omega
    refine ⟨coeffVec _ s, ?_⟩
    rw [mulBox_apply, toPoly_coeffVec hsdeg, ← hs, coeffVec_toPoly]
  have key := le_rank_add_of_ker_le (hankel a l₁ l₂) (mulBox 1 n l₂)
    (mulBox Q (L + 1 - l₁) n) hker
  omega

/-! ### `lem:odd-rec` in the form of the paper -/

/-- **`lem:odd-rec`, first claim** (L2846-2849).  If `H = (a (i+j))_{i<l₁, j<l₂}` has rank
`r < min l₁ l₂`, there is a monic `Q` of degree `e ≤ r`, reduced
(`det (a (i+j))_{i,j<e} ≠ 0`), whose recurrence `∑ j, Q_j a (i+j) = 0` holds for all `i`
with `i + e < l₁ + l₂ - 1 - (r - e)`: agreement with `P / Q` through
`l₁ + l₂ - 1 - (r - e)` places. -/
theorem odd_rec_direct (a : ℕ → k) {l₁ l₂ : ℕ}
    (h₁ : (hankel a l₁ l₂).rank < l₁) (h₂ : (hankel a l₁ l₂).rank < l₂) :
    ∃ Q : k[X], Q.Monic ∧ Q.natDegree ≤ (hankel a l₁ l₂).rank ∧
      (hankel a Q.natDegree Q.natDegree).det ≠ 0 ∧
      ∀ i, i + (hankel a l₁ l₂).rank + 1 < l₁ + l₂ → resPair a (X ^ i * Q) = 0 := by
  obtain ⟨Q, hQ, he, hnd, hrec⟩ := exists_recurrence_of_rank_lt a h₁ h₂
  exact ⟨Q, hQ, he, (leadingNondeg_iff_det_ne_zero a _).mp hnd, hrec⟩

/-- **`lem:odd-rec`, converse bound** (L2850-2853).  If the first `l₁ + l₂ - 1 - t₁` terms
of `a` satisfy the recurrence of a monic `Q` of degree `e` (a rational initial sequence
with a possible discrepancy in the last `t₁` positions), then `rank H ≤ e + t₁`. -/
theorem odd_rec_rank_le (a : ℕ → k) {l₁ l₂ t₁ : ℕ} {Q : k[X]} (hQ : Q.Monic)
    (hrec : ∀ i, i + Q.natDegree + t₁ + 1 < l₁ + l₂ → resPair a (X ^ i * Q) = 0) :
    (hankel a l₁ l₂).rank ≤ Q.natDegree + t₁ :=
  rank_hankel_le a hQ hrec

/-- **`lem:odd-rec`, equality** (L2854-2855).  If moreover `Q` is reduced, the discrepancy
starts at the first of the last `t₁` positions (position `l₁ + l₂ - 1 - t₁`) and
`e + t₁ ≤ min l₁ l₂`, then `rank H = e + t₁`.  (The paper assumes `e + t₁ < min l₁ l₂`;
the non-strict inequality suffices.) -/
theorem odd_rec_rank_eq (a : ℕ → k) {l₁ l₂ t₁ : ℕ} {Q : k[X]} (hQ : Q.Monic)
    (hred : (hankel a Q.natDegree Q.natDegree).det ≠ 0) (h₁ : Q.natDegree + t₁ ≤ l₁)
    (h₂ : Q.natDegree + t₁ ≤ l₂)
    (hrec : ∀ i, i + Q.natDegree + t₁ + 1 < l₁ + l₂ → resPair a (X ^ i * Q) = 0)
    (hdisc : 0 < t₁ → resPair a (X ^ (l₁ + l₂ - 1 - t₁ - Q.natDegree) * Q) ≠ 0) :
    (hankel a l₁ l₂).rank = Q.natDegree + t₁ :=
  rank_hankel_eq a hQ ((leadingNondeg_iff_det_ne_zero a _).mpr hred) h₁ h₂ hrec hdisc

/-- **`lem:odd-rec`, kernel** (L2856-2858).  In the situation of `odd_rec_rank_eq` the map
on the second box has kernel consisting of the polynomials divisible by `Q` with the last
`t₁` leading positions zero: `H c = 0 ↔ Q ∣ c(X) ∧ deg c(X) < l₂ - t₁`.  Only
`e + t₁ ≤ l₁` is used. -/
theorem odd_rec_kernel (a : ℕ → k) {l₁ l₂ t₁ : ℕ} {Q : k[X]} (hQ : Q.Monic)
    (hred : (hankel a Q.natDegree Q.natDegree).det ≠ 0) (h₁ : Q.natDegree + t₁ ≤ l₁)
    (hrec : ∀ i, i + Q.natDegree + t₁ + 1 < l₁ + l₂ → resPair a (X ^ i * Q) = 0)
    (hdisc : 0 < t₁ → resPair a (X ^ (l₁ + l₂ - 1 - t₁ - Q.natDegree) * Q) ≠ 0)
    (c : Fin l₂ → k) :
    hankel a l₁ l₂ *ᵥ c = 0 ↔
      Q ∣ toPoly l₂ c ∧ (toPoly l₂ c).degree < (l₂ - t₁ : ℕ) := by
  rw [hankel_mulVec_eq_zero_iff]
  exact isHankelKer_iff_dvd hQ ((leadingNondeg_iff_det_ne_zero a _).mpr hred) h₁ hrec hdisc
    (degree_toPoly_lt c)

end Part2Core
