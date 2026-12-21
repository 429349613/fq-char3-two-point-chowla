import ChenPosV2.EqualDegRow
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators

/-!
# Replacement Lemma for `hexagon:2612.01695v1` `L3808-3812` (Author: nap)
Self-contained pure Lean 4.36.0 proof over ANY finite field `K` of characteristic `p`
(including proper prime powers `F_q ≠ F_p` and arbitrary `lam : Kˣ`, `pi` irreducible `∤ DRF`):
- `l3800_K_identity`: exact polynomial identity
  `W(E(t₁) D, C(t₁) R) = K₀ + K₁ t₁ - λ⁻¹ H t₁² - λ⁻¹ D R F t₁'`.
- `l3810_deriv_shift`: `(t₂ + Y^p + X Z^p)' = t₂' + Z^p` in characteristic `p`.
- `l3810_count_le`:
  `#{ (Y, Z) ∈ V_ℓ² : K(t₂ + Y^p + X Z^p) ≡ 0 (mod π) } ≤ 2 · |K|^(2ℓ - min ℓ deg(π))`,
  covering Case 1 (quadratic), Subcase 2a (linear, incl. `π = X`), and Subcase 2b (`H = 0, K₁ α = λ⁻¹ DRF`).
-/

open Polynomial Finset
open scoped BigOperators

namespace ChenPosV2

open ChenPos

section AlgebraicIdentities

variable {K : Type*} [Field K]

/-- Exact polynomial identity in `K[X]` (corrects `L3800` for arbitrary `lam ≠ 0`). -/
theorem l3800_K_identity {lam : K} (hlam : lam ≠ 0)
    {E₀ J A C₀ D R F t₁ : K[X]} (heq : E₀ * A + C lam * J * C₀ = F) :
    wronsk ((E₀ + J * t₁) * D) ((C₀ - C lam⁻¹ * A * t₁) * R) =
      wronsk (E₀ * D) (C₀ * R) +
      (wronsk (J * D) (C₀ * R) - C lam⁻¹ * wronsk (E₀ * D) (A * R)) * t₁ -
      C lam⁻¹ * wronsk (J * D) (A * R) * t₁ ^ 2 -
      C lam⁻¹ * D * R * F * derivative t₁ := by
  have h1 : C lam * C lam⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
  unfold wronsk
  simp only [add_mul, sub_mul, derivative_add, derivative_sub, derivative_mul, derivative_C,
    zero_mul, zero_add]
  linear_combination -(C lam⁻¹ * D * R * derivative t₁) * heq +
    (J * D * C₀ * R * derivative t₁) * h1

/-- Derivative shift in characteristic `p`: `(t₂ + Y^p + X Z^p)' = t₂' + Z^p`. -/
theorem l3810_deriv_shift {p : ℕ} [CharP K p] (t₂ Y Z : K[X]) :
    derivative (t₂ + Y ^ p + X * Z ^ p) = derivative t₂ + Z ^ p := by
  simp [derivative_add, derivative_mul, derivative_pow, derivative_X]

end AlgebraicIdentities

section BoxAndCount

/-- Coefficient-vector representation of `V_ℓ = { f ∈ K[X] : deg(f) < ℓ }`. -/
noncomputable def toPoly {K : Type*} [CommRing K] {ℓ : ℕ} (c : Fin ℓ → K) : K[X] :=
  ∑ i : Fin ℓ, C (c i) * X ^ (i : ℕ)

private lemma coeff_toPoly {K : Type*} [CommRing K] {ℓ : ℕ} (c : Fin ℓ → K) (k : ℕ) :
    (toPoly c).coeff k = if h : k < ℓ then c ⟨k, h⟩ else 0 := by
  unfold toPoly
  have hsum : ∀ (s : Finset (Fin ℓ)),
      (∑ i ∈ s, C (c i) * X ^ (i : ℕ)).coeff k =
      ∑ i ∈ s, (C (c i) * X ^ (i : ℕ)).coeff k := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  rw [hsum]
  by_cases hk : k < ℓ
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro i _ hne
      simp [coeff_C_mul, coeff_X_pow, show k ≠ (i : ℕ) from fun h => hne (Fin.ext h.symm)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun i _ => by
      simp [coeff_C_mul, coeff_X_pow, show k ≠ (i : ℕ) from fun h => hk (h ▸ i.2)]

private lemma toPoly_zero {K : Type*} [CommRing K] {ℓ : ℕ} :
    toPoly (0 : Fin ℓ → K) = 0 := by
  ext k; simp [coeff_toPoly]

private lemma toPoly_add {K : Type*} [CommRing K] {ℓ : ℕ} (a b : Fin ℓ → K) :
    toPoly (a + b) = toPoly a + toPoly b := by
  ext k; simp [coeff_toPoly]; split_ifs <;> simp

private lemma toPoly_sub {K : Type*} [CommRing K] {ℓ : ℕ} (a b : Fin ℓ → K) :
    toPoly (a - b) = toPoly a - toPoly b := by
  ext k; simp [coeff_toPoly]; split_ifs <;> simp

private lemma toPoly_smul {K : Type*} [CommRing K] {ℓ : ℕ} (r : K) (a : Fin ℓ → K) :
    toPoly (r • a) = C r * toPoly a := by
  ext k; simp [coeff_toPoly, coeff_C_mul]

private lemma toPoly_injective {K : Type*} [CommRing K] {ℓ : ℕ} :
    Function.Injective (@toPoly K _ ℓ) := by
  intro a b h; funext i
  have hc := congrArg (fun f : K[X] => f.coeff i.1) h
  simpa [coeff_toPoly, i.2] using hc

private lemma natDegree_toPoly_lt {K : Type*} [CommRing K] {ℓ : ℕ}
    {c : Fin ℓ → K} (hc : toPoly c ≠ 0) : (toPoly c).natDegree < ℓ := by
  by_contra hge
  have h0 : (toPoly c).coeff (toPoly c).natDegree = 0 := by
    rw [coeff_toPoly, dite_eq_right hge]
  have hlc : (toPoly c).leadingCoeff = 0 := h0
  exact hc (leadingCoeff_eq_zero.mp hlc)

private lemma toPoly_eq_of_natDegree_lt {K : Type*} [CommRing K] {ℓ : ℕ}
    {f : K[X]} (hf : f = 0 ∨ f.natDegree < ℓ) :
    toPoly (fun i : Fin ℓ => f.coeff i.1) = f := by
  ext k; rw [coeff_toPoly]
  split_ifs with hk
  · rfl
  · rcases hf with rfl | hlt
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (Nat.le_of_not_lt hk))).symm

/-- Elementary bound: a quadratic `a v² + b v + c` with `a ≠ 0` over a field has `≤ 2` roots. -/
private lemma card_roots_quad_le_two {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {a : F} (ha : a ≠ 0) (b c : F) :
    (S.filter (fun v => a * v ^ 2 + b * v + c = 0)).card ≤ 2 := by
  set T := S.filter (fun v => a * v ^ 2 + b * v + c = 0)
  by_contra hgt
  have h3 : 2 < T.card := Nat.lt_of_not_ge hgt
  have ⟨x, hx, T₁, hT₁sub, hT₁card⟩ : ∃ x ∈ T, ∃ T₁ ⊆ T.erase x, T₁.card = 2 := by
    have ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hce : 2 ≤ (T.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    exact ⟨x, hx, Finset.exists_subset_card_eq hce⟩
  rcases Finset.card_eq_two.mp hT₁card with ⟨y, z, hyz, rfl⟩
  have hyT : y ∈ T.erase x := hT₁sub (by simp)
  have hzT : z ∈ T.erase x := hT₁sub (by simp)
  have hxy : y ≠ x := (Finset.mem_erase.mp hyT).1
  have hxz : z ≠ x := (Finset.mem_erase.mp hzT).1
  have hfx : a * x ^ 2 + b * x + c = 0 := (Finset.mem_filter.mp hx).2
  have hfy : a * y ^ 2 + b * y + c = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyT)).2
  have hfz : a * z ^ 2 + b * z + c = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzT)).2
  have h1 : (y - x) * (a * (y + x) + b) = 0 := by linear_combination hfy - hfx
  have h2 : (z - x) * (a * (z + x) + b) = 0 := by linear_combination hfz - hfx
  have e1 : a * (y + x) + b = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have e2 : a * (z + x) + b = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
  have h3' : a * (y - z) = 0 := by linear_combination e1 - e2
  exact hyz (sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_left ha))

/-- Elementary bound: a linear equation `a v + b = 0` with `a ≠ 0` over a field has `≤ 1` root. -/
private lemma card_roots_lin_le_one {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {a : F} (ha : a ≠ 0) (b : F) :
    (S.filter (fun v => a * v + b = 0)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hfx : a * x + b = 0 := (Finset.mem_filter.mp hx).2
  have hfy : a * y + b = 0 := (Finset.mem_filter.mp hy).2
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hfx - hfy : a * (x - y) = 0)).resolve_left ha)

private lemma card_prod_filter_eq_sum_fst {F : Type*} [DecidableEq F]
    (S : Finset F) (Q : F → F → Prop) [DecidableRel Q] :
    ((S ×ˢ S).filter (fun uv => Q uv.1 uv.2)).card =
    ∑ u ∈ S, (S.filter (fun v => Q u v)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun uv _ => ⟨uv.1, uv.2⟩) ?_ ?_ ?_
  · intro uv h; simp only [Finset.mem_filter, Finset.mem_product] at h; simp [h]
  · intro uv₁ _ uv₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro ⟨u, v⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
    exact ⟨(u, v), by simp [h], rfl⟩

private lemma card_prod_filter_eq_sum_snd {F : Type*} [DecidableEq F]
    (S : Finset F) (Q : F → F → Prop) [DecidableRel Q] :
    ((S ×ˢ S).filter (fun uv => Q uv.1 uv.2)).card =
    ∑ v ∈ S, (S.filter (fun u => Q u v)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun uv _ => ⟨uv.2, uv.1⟩) ?_ ?_ ?_
  · intro uv h; simp only [Finset.mem_filter, Finset.mem_product] at h; simp [h]
  · intro uv₁ _ uv₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨v, u⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
    exact ⟨(u, v), by simp [h], rfl⟩

/-- Core `S × S` bivariate count for `L3810` (Case 1, Subcase 2a, Subcase 2b). -/
private lemma card_pairs_S_le {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {a k1 c_drf k0 w0 α : F} (hc : c_drf ≠ 0) :
    ((S ×ˢ S).filter (fun uv =>
      -a * (w0 + uv.1 + α * uv.2) ^ 2 + k1 * (w0 + uv.1 + α * uv.2) - c_drf * uv.2 + k0 = 0)).card
      ≤ 2 * S.card := by
  set P : F → F → F := fun u v =>
    -a * (w0 + u + α * v) ^ 2 + k1 * (w0 + u + α * v) - c_drf * v + k0
  by_cases h1 : a ≠ 0 ∧ α ≠ 0
  · -- Case 1: quadratic in `v` with leading coefficient `-a * α^2 ≠ 0`.
    have hlead : -a * α ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h1.1) (pow_ne_zero 2 h1.2)
    rw [card_prod_filter_eq_sum_fst S (fun u v => P u v = 0)]
    calc ∑ u ∈ S, (S.filter (fun v => P u v = 0)).card
        ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum fun u _ => by
          have hcong : S.filter (fun v => P u v = 0) = S.filter (fun v =>
              (-a * α ^ 2) * v ^ 2 + (k1 * α - c_drf - 2 * a * α * (w0 + u)) * v +
              (-a * (w0 + u) ^ 2 + k1 * (w0 + u) + k0) = 0) :=
            Finset.filter_congr fun v _ => by dsimp [P]; constructor <;> intro h <;> linear_combination h
          rw [hcong]; exact card_roots_quad_le_two S hlead _ _
      _ = 2 * S.card := by simp [mul_comm]
  · -- Case 2: `a = 0 ∨ α = 0`.
    by_cases hlin : k1 * α - c_drf ≠ 0
    · -- Subcase 2a (incl. `α = 0`, where `P` is linear in `v` with coeff `-c_drf ≠ 0`).
      rw [card_prod_filter_eq_sum_fst S (fun u v => P u v = 0)]
      calc ∑ u ∈ S, (S.filter (fun v => P u v = 0)).card
          ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u _ => by
            rcases not_and_or.mp h1 with ha0 | hα0
            · have ha : a = 0 := not_not.mp ha0
              have hcong : S.filter (fun v => P u v = 0) = S.filter (fun v =>
                  (k1 * α - c_drf) * v + (k1 * (w0 + u) + k0) = 0) :=
                Finset.filter_congr fun v _ => by
                  dsimp [P]; rw [ha]; constructor <;> intro h <;> linear_combination h
              rw [hcong]; exact card_roots_lin_le_one S hlin _
            · have hα : α = 0 := not_not.mp hα0
              have hcong : S.filter (fun v => P u v = 0) = S.filter (fun v =>
                  (-c_drf) * v + (-a * (w0 + u) ^ 2 + k1 * (w0 + u) + k0) = 0) :=
                Finset.filter_congr fun v _ => by
                  dsimp [P]; rw [hα]; constructor <;> intro h <;> linear_combination h
              rw [hcong]; exact card_roots_lin_le_one S (neg_ne_zero.mpr hc) _
        _ = S.card := by simp
        _ ≤ 2 * S.card := by omega
    · -- Subcase 2b: `a = 0` and `k1 * α = c_drf ≠ 0`, so `k1 ≠ 0` and `P` is linear in `u`.
      have hka : k1 * α = c_drf := sub_eq_zero.mp (not_not.mp hlin)
      have hα : α ≠ 0 := fun h0 => hc (by rw [← hka, h0, mul_zero])
      have ha : a = 0 := by
        rcases not_and_or.mp h1 with ha0 | hα0
        · exact not_not.mp ha0
        · exact absurd hα hα0
      have hk1 : k1 ≠ 0 := fun h0 => hc (by rw [← hka, h0, zero_mul])
      rw [card_prod_filter_eq_sum_snd S (fun u v => P u v = 0)]
      calc ∑ v ∈ S, (S.filter (fun u => P u v = 0)).card
          ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum fun v _ => by
            have hcong : S.filter (fun u => P u v = 0) = S.filter (fun u =>
                k1 * u + (k1 * w0 + k0) = 0) :=
              Finset.filter_congr fun u _ => by
                have hPeq : P u v = k1 * u + (k1 * w0 + k0) := by
                  dsimp [P]; rw [ha]; linear_combination v * hka
                rw [hPeq]
            rw [hcong]; exact card_roots_lin_le_one S hk1 _
        _ = S.card := by simp
        _ ≤ 2 * S.card := by omega

open Classical in
/-- **Replacement Lemma for `hexagon:2612.01695v1` `L3808-3812`**.
Over any finite field `K` of odd prime characteristic `p`, any `lam : Kˣ`, any `ℓ : ℕ`,
any `t₂ : K[X]`, and any irreducible `π : K[X]` with `¬ π ∣ D * R * F`:
`#{ (Y, Z) ∈ V_ℓ² : π ∣ K(t₂ + Y^p + X Z^p) } ≤ 2 * |K|^(2 * ℓ - min ℓ π.natDegree)`. -/
theorem l3810_count_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} [CharP K p] (hp : p.Prime) (_hodd : Odd p)
    (lam : Kˣ) {E₀ J A C₀ D R F t₂ π : K[X]}
    (heq : E₀ * A + C (lam : K) * J * C₀ = F)
    (hπ : Irreducible π) (hndvd : ¬ π ∣ D * R * F)
    (ℓ : ℕ) :
    ((Finset.univ : Finset ((Fin ℓ → K) × (Fin ℓ → K))).filter (fun (yz : (Fin ℓ → K) × (Fin ℓ → K)) =>
      π ∣ wronsk ((E₀ + J * (t₂ + (toPoly yz.1) ^ p + X * (toPoly yz.2) ^ p)) * D)
            ((C₀ - C (lam⁻¹ : K) * A * (t₂ + (toPoly yz.1) ^ p + X * (toPoly yz.2) ^ p)) * R))).card
      ≤ 2 * (Fintype.card K) ^ (2 * ℓ - min ℓ π.natDegree) := by
  have : Fact p.Prime := ⟨hp⟩
  let I : Ideal K[X] := Ideal.span {π}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let : Field (K[X] ⧸ I) := Ideal.Quotient.field I
  classical
  let qmap : K[X] →+* K[X] ⧸ I := Ideal.Quotient.mk I
  have hmem_iff : ∀ f : K[X], qmap f = 0 ↔ π ∣ f := fun f => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hC_inj : Function.Injective (qmap.comp (C : K →+* K[X])) := RingHom.injective _
  have : CharP (K[X] ⧸ I) p :=
    ⟨fun n => by
      rw [← map_natCast (qmap.comp (C : K →+* K[X])), map_eq_zero_iff _ hC_inj,
        CharP.cast_eq_zero_iff K p n]⟩
  -- Frobenius `x ↦ x^p` is injective on the field `K[X] ⧸ I` of char `p`.
  have hfrob_inj : Function.Injective (fun x : K[X] ⧸ I => x ^ p) := fun x y hxy => by
    have hxy' : x ^ p = y ^ p := hxy
    have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char, hxy', sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  -- `K`-linear map `ψ : (Fin ℓ → K) →ₗ[K] (K[X] ⧸ I)`.
  let ψ : (Fin ℓ → K) →ₗ[K] (K[X] ⧸ I) := {
    toFun := fun c => qmap (toPoly c)
    map_add' := fun a b => by rw [toPoly_add, map_add]
    map_smul' := fun r a => by
      simp only [toPoly_smul, map_mul, RingHom.id_apply]
      change qmap (C r) * qmap (toPoly a) = qmap (r • toPoly a)
      rw [Polynomial.smul_eq_C_mul, map_mul]
  }
  -- Fiber cardinality of `ψ` is uniform across its range.
  have hfib_eq : ∀ y ∈ Finset.univ.image ψ,
      (Finset.univ.filter (fun c => ψ c = y)).card =
      (Finset.univ.filter (fun c => ψ c = 0)).card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c₀, _, rfl⟩
    exact Finset.card_bij (fun c _ => c - c₀)
      (fun c hc => by
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨Finset.mem_univ _, by rw [map_sub, hc.2, sub_self]⟩)
      (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun z hz => by
        rw [Finset.mem_filter] at hz
        exact ⟨z + c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, hz.2, zero_add]⟩,
          add_sub_cancel_right z c₀⟩)
  set d := π.natDegree
  set m := min ℓ d
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hπ_ne : π ≠ 0 := hπ.ne_zero
  -- Monic associate `πm` of `π` for division with remainder.
  let πm : K[X] := π * C π.leadingCoeff⁻¹
  have hπm_monic : πm.Monic := by
    rw [Monic, show πm = π * C π.leadingCoeff⁻¹ from rfl, leadingCoeff_mul, leadingCoeff_C,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hπ_ne)]
  have hπm_deg : πm.natDegree = d := by
    rw [show πm = π * C π.leadingCoeff⁻¹ from rfl,
      natDegree_mul hπ_ne (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hπ_ne))),
      natDegree_C, add_zero]
  have hd_pos : 0 < d := by
    by_contra h0
    have hdeg0 : π.natDegree = 0 := by omega
    have hcoeff : π.coeff 0 ≠ 0 := fun hc =>
      hπ_ne (by rw [eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])
    have hu : IsUnit π := by
      rw [eq_C_of_natDegree_eq_zero hdeg0]
      exact (Ne.isUnit hcoeff).map C
    exact hπ.not_isUnit hu
  have hπ_dvd_πm : π ∣ πm := dvd_mul_right π _
  -- Compute `|image ψ| = q^m` and `|ker ψ| = q^(ℓ - m)`.
  have hcard_img_ker : (Finset.univ.image ψ).card = q ^ m ∧
      (Finset.univ.filter (fun c => ψ c = 0)).card = q ^ (ℓ - m) := by
    have hprod : (Finset.univ.image ψ).card * (Finset.univ.filter (fun c => ψ c = 0)).card = q ^ ℓ := by
      have h1 : (Finset.univ : Finset (Fin ℓ → K)).card =
          ∑ y ∈ Finset.univ.image ψ, (Finset.univ.filter (fun c => ψ c = y)).card := by
        rw [← Finset.card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun c h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1; ext c
        exact ⟨fun _ => Finset.mem_biUnion.mpr
          ⟨ψ c, Finset.mem_image_of_mem ψ (Finset.mem_univ c),
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩,
          fun _ => Finset.mem_univ c⟩
      rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul] at h1
      simpa [Fintype.card_pi, q] using h1.symm
    by_cases hle : ℓ ≤ d
    · have hm : m = ℓ := min_eq_left hle
      have hinj : Function.Injective ψ := by
        intro a b hab
        have hdvd : π ∣ toPoly (a - b) :=
          (hmem_iff _).mp (by rw [toPoly_sub, map_sub]; exact sub_eq_zero.mpr hab)
        by_contra hne
        have hnz : toPoly (a - b) ≠ 0 :=
          fun h0 => hne (sub_eq_zero.mp (toPoly_injective (by rwa [toPoly_zero])))
        have hdg1 := natDegree_toPoly_lt hnz
        have hdg2 : d ≤ (toPoly (a - b)).natDegree := Polynomial.natDegree_le_of_dvd hdvd hnz
        omega
      have himg : (Finset.univ.image ψ).card = q ^ ℓ := by
        rw [Finset.card_image_of_injective _ hinj]; simp [q]
      have hker : (Finset.univ.filter (fun c => ψ c = 0)).card = 1 := by
        rw [himg] at hprod
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hq_pos ℓ) (by simpa using hprod)
      exact ⟨by rwa [hm], by rw [hm, Nat.sub_self, pow_zero]; exact hker⟩
    · have hge : d ≤ ℓ := Nat.le_of_not_ge hle
      have hm : m = d := min_eq_right hge
      -- Bijection `(Fin d → K) ≃ (K[X] ⧸ I)` via `toPoly`, so `|K[X] ⧸ I| = q^d`.
      let emb : (Fin d → K) → K[X] ⧸ I := fun c => qmap (toPoly c)
      have hemb_bij : Function.Bijective emb := by
        refine ⟨fun a b hab => ?_, fun x => ?_⟩
        · have hdvd : π ∣ toPoly (a - b) :=
            (hmem_iff _).mp (by rw [toPoly_sub, map_sub]; exact sub_eq_zero.mpr hab)
          by_contra hne
          have hnz : toPoly (a - b) ≠ 0 :=
            fun h0 => hne (sub_eq_zero.mp (toPoly_injective (by rwa [toPoly_zero])))
          exact absurd (Polynomial.natDegree_le_of_dvd hdvd hnz) (not_le_of_gt (natDegree_toPoly_lt hnz))
        · rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
          let r := f %ₘ πm
          have hdeg_r : r = 0 ∨ r.natDegree < d := by
            by_cases hr : r = 0
            · exact Or.inl hr
            · right; rw [← hπm_deg]
              exact natDegree_lt_natDegree hr (degree_modByMonic_lt f hπm_monic)
          refine ⟨fun i => r.coeff i.1, ?_⟩
          change qmap (toPoly (fun i : Fin d => r.coeff i.1)) = qmap f
          rw [toPoly_eq_of_natDegree_lt hdeg_r]
          have hsub : qmap (r - f) = 0 := (hmem_iff _).mpr <| by
            have hdiv : f = πm * (f /ₘ πm) + r := (modByMonic_add_div f πm).symm.trans (add_comm _ _)
            have hr_eq : r - f = -(πm * (f /ₘ πm)) := by linear_combination -hdiv
            rw [hr_eq]; exact dvd_neg.mpr (dvd_mul_of_dvd_left hπ_dvd_πm _)
          exact sub_eq_zero.mp (by rwa [map_sub] at hsub)
      have : Fintype (K[X] ⧸ I) := Fintype.ofBijective emb hemb_bij
      have hcard_kpi : Fintype.card (K[X] ⧸ I) = q ^ d := by
        rw [← Fintype.card_of_bijective hemb_bij]; simp [q]
      have hsurj : Function.Surjective ψ := fun x => by
        rcases hemb_bij.2 x with ⟨c, rfl⟩
        refine ⟨fun i => if h : i.1 < d then c ⟨i.1, h⟩ else 0, ?_⟩
        change qmap _ = qmap (toPoly c)
        congr 1; ext k; simp only [coeff_toPoly]
        split_ifs with h1 h2 h2
        · rfl
        · rfl
        · exact absurd (lt_of_lt_of_le h2 hge) h1
        · rfl
      have himg_eq : Finset.univ.image ψ = Finset.univ := by ext x; simp [hsurj x]
      have himg : (Finset.univ.image ψ).card = q ^ d := by rw [himg_eq, Finset.card_univ, hcard_kpi]
      have hker : (Finset.univ.filter (fun c => ψ c = 0)).card = q ^ (ℓ - d) := by
        rw [himg, show q ^ ℓ = q ^ d * q ^ (ℓ - d) by rw [← pow_add, Nat.add_sub_of_le hge]] at hprod
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hq_pos d) hprod
      exact ⟨by rwa [hm], by rwa [hm]⟩
  -- Set up Frobenius map `φ c = (ψ c)^p` and image `S = univ.image φ`.
  let φ : (Fin ℓ → K) → K[X] ⧸ I := fun c => (ψ c) ^ p
  let S : Finset (K[X] ⧸ I) := Finset.univ.image φ
  have hS_card : S.card = q ^ m := by
    have hSeq : S = (Finset.univ.image ψ).image (fun x => x ^ p) := by ext y; simp [S, φ]
    rw [hSeq, Finset.card_image_of_injective _ hfrob_inj, hcard_img_ker.1]
  have hfib_φ : ∀ u ∈ S, (Finset.univ.filter (fun c => φ c = u)).card = q ^ (ℓ - m) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨c₀, _, rfl⟩
    have heq_set : Finset.univ.filter (fun c => φ c = φ c₀) =
        Finset.univ.filter (fun c => ψ c = ψ c₀) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
      exact ⟨fun h => hfrob_inj h, fun h => by rw [h]⟩
    rw [heq_set, hfib_eq (ψ c₀) (Finset.mem_image_of_mem ψ (Finset.mem_univ c₀)), hcard_img_ker.2]
  -- Reduce congruence mod `π` to bivariate equation `P(φ Y, φ Z) = 0` in `K[X] ⧸ I`.
  let a : K[X] ⧸ I := qmap (C (lam⁻¹ : K) * wronsk (J * D) (A * R))
  let k1 : K[X] ⧸ I := qmap (wronsk (J * D) (C₀ * R) - C (lam⁻¹ : K) * wronsk (E₀ * D) (A * R))
  let c_drf : K[X] ⧸ I := qmap (C (lam⁻¹ : K) * D * R * F)
  let k0 : K[X] ⧸ I := qmap (wronsk (E₀ * D) (C₀ * R) - C (lam⁻¹ : K) * D * R * F * derivative t₂)
  let w0 : K[X] ⧸ I := qmap t₂
  let α : K[X] ⧸ I := qmap X
  have hc_ne : c_drf ≠ 0 := by
    intro h0
    have hdvd : π ∣ C (lam⁻¹ : K) * D * R * F := (hmem_iff _).mp h0
    have hdvd' : π ∣ D * R * F := by
      have : C (lam : K) * (C (lam⁻¹ : K) * D * R * F) = D * R * F := by
        rw [show C (lam : K) * (C (lam⁻¹ : K) * D * R * F) =
              (C (lam : K) * C (lam⁻¹ : K)) * (D * R * F) by ring,
          ← map_mul, mul_inv_cancel₀ lam.ne_zero, map_one, one_mul]
      rw [← this]; exact dvd_mul_of_dvd_right hdvd _
    exact hndvd hdvd'
  let badS : Finset ((K[X] ⧸ I) × (K[X] ⧸ I)) :=
    (S ×ˢ S).filter (fun uv =>
      -a * (w0 + uv.1 + α * uv.2) ^ 2 + k1 * (w0 + uv.1 + α * uv.2) - c_drf * uv.2 + k0 = 0)
  have hbadS_le : badS.card ≤ 2 * q ^ m := by
    rw [← hS_card]; exact card_pairs_S_le S hc_ne
  -- Rewrite the LHS filter using `l3800_K_identity` + `l3810_deriv_shift`, then sum over uniform fibers.
  have hfilter_eq :
      (Finset.univ.filter (fun yz : (Fin ℓ → K) × (Fin ℓ → K) =>
        π ∣ wronsk ((E₀ + J * (t₂ + (toPoly yz.1) ^ p + X * (toPoly yz.2) ^ p)) * D)
              ((C₀ - C (lam⁻¹ : K) * A * (t₂ + (toPoly yz.1) ^ p + X * (toPoly yz.2) ^ p)) * R))) =
      badS.biUnion (fun uv => (Finset.univ.filter (fun c => φ c = uv.1)) ×ˢ
        (Finset.univ.filter (fun c => φ c = uv.2))) := by
    ext ⟨y, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, badS, S]
    rw [l3800_K_identity lam.ne_zero heq, l3810_deriv_shift, ← hmem_iff]
    constructor
    · intro h0
      refine ⟨(φ y, φ z), ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩, ⟨rfl, rfl⟩⟩
      simp only [a, k1, c_drf, k0, w0, α, φ, ψ, LinearMap.coe_mk, AddHom.coe_mk,
        map_sub, map_add, map_mul, map_pow] at h0 ⊢
      linear_combination h0
    · rintro ⟨⟨u, v⟩, ⟨_, hP⟩, ⟨rfl, rfl⟩⟩
      simp only [a, k1, c_drf, k0, w0, α, φ, ψ, LinearMap.coe_mk, AddHom.coe_mk,
        map_sub, map_add, map_mul, map_pow] at hP ⊢
      linear_combination hP
  rw [hfilter_eq]
  have hcard_le := Finset.card_biUnion_le (s := badS)
    (t := fun uv : (K[X] ⧸ I) × (K[X] ⧸ I) =>
      (Finset.univ.filter (fun c => φ c = uv.1)) ×ˢ (Finset.univ.filter (fun c => φ c = uv.2)))
  calc (badS.biUnion _).card
      ≤ ∑ uv ∈ badS, ((Finset.univ.filter (fun c => φ c = uv.1)) ×ˢ
          (Finset.univ.filter (fun c => φ c = uv.2))).card := hcard_le
    _ = ∑ _uv ∈ badS, q ^ (ℓ - m) * q ^ (ℓ - m) := by
        refine Finset.sum_congr rfl fun uv huv => ?_
        have ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp huv).1
        rw [Finset.card_product, hfib_φ uv.1 hu, hfib_φ uv.2 hv]
    _ = badS.card * (q ^ (ℓ - m) * q ^ (ℓ - m)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * q ^ m) * (q ^ (ℓ - m) * q ^ (ℓ - m)) := Nat.mul_le_mul_right _ hbadS_le
    _ = 2 * q ^ (2 * ℓ - m) := by
        have hm_le : m ≤ ℓ := min_le_left ℓ d
        rw [mul_assoc, ← pow_add, ← pow_add, show m + (ℓ - m + (ℓ - m)) = 2 * ℓ - m by omega]

end BoxAndCount

end ChenPosV2
