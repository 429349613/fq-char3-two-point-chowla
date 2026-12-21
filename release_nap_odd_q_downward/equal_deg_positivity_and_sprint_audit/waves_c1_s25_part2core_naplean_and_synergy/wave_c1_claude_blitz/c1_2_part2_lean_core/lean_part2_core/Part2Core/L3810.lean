import Part2Core.Box
import Part2Core.Wronskian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

/-!
# Replacement lemma for `hexagon:2612.01695v1` `L3808-3812` (Author: nap)

In the proof of `th:row-multiple` the common-prime check varies the second parameter by
`Y^p + t Z^p` and needs: for every prime `π ∤ D R F`, the proportion of `(Y, Z) ∈ V_ℓ²` with
`K(t₂ + Y^p + t Z^p) ≡ 0 (mod π)` is at most `2 q^{-min(ℓ, deg π)}`.

We prove this in an abstract, strictly stronger form.  For *any* polynomials `K₀ K₁ H G t₂`
over a finite field `K` of characteristic `p` (odd or even) and any irreducible `π ∤ G`,
put `jetPoly K₀ K₁ H G w = K₀ + K₁ w - H w² - G w'`.  Then

* `card_jet_zeros_le`:
  `#{(Y, Z) ∈ V_ℓ² : π ∣ jetPoly (t₂ + Y^p + X Z^p)} ≤ r · q^(2ℓ - min ℓ (deg π))`
  with `r = 1` if `π ∣ H X²` and `r = 2` otherwise;
* `l3810_card_le`: the Wronskian instance `K(t₁) = W(E(t₁) D, C(t₁) R)` for an arbitrary
  `λ ∈ Kˣ` (Case 1, Subcase 2a and Subcase 2b of the S23-3 replacement lemma);
* `l3810_card_mul_pow_le`: the probability form `count · q^s ≤ 2 q^{2ℓ}` for `s ≤ min ℓ (deg π)`;
* `monic_shift`: the shift stays in `M_Δ` as soon as `p ℓ ≤ Δ`.
-/

open Polynomial

namespace Part2Core

section RootCounts

variable {F : Type*} [Field F]

open Classical in
/-- A polynomial `a v² + b v + c` with `(a, b) ≠ (0, 0)` over a field has at most two roots,
and at most one if `a = 0`. -/
theorem card_le_of_quadratic (S : Finset F) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) (c : F)
    (hS : ∀ v ∈ S, a * v ^ 2 + b * v + c = 0) : S.card ≤ if a = 0 then 1 else 2 := by
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have h1 := hS x hx
    have h2 := hS y hy
    rw [ha] at h1 h2
    have h3 : b * (x - y) = 0 := by linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hb)
  · rw [ite_eq_right ha]
    have hf0 : (C a * X ^ 2 + C b * X + C c : F[X]) ≠ 0 := by
      intro h0
      have h2 := congrArg (fun f : F[X] => f.coeff 2) h0
      simp at h2
      exact ha h2
    have hsub : S ⊆ (C a * X ^ 2 + C b * X + C c : F[X]).roots.toFinset := by
      intro v hv
      rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot.def]
      simpa using hS v hv
    calc S.card ≤ (C a * X ^ 2 + C b * X + C c : F[X]).roots.toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ Multiset.card (C a * X ^ 2 + C b * X + C c : F[X]).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (C a * X ^ 2 + C b * X + C c : F[X]).natDegree := card_roots' _
      _ ≤ 2 := natDegree_quadratic_le

end RootCounts

section Count

variable {K : Type*} [Field K] [Fintype K]

open Classical in
/-- Multiples of `π` inside the box: `#{W ∈ V_ℓ : π ∣ W} ≤ q^(ℓ - deg π)`. -/
theorem card_box_filter_dvd_le {π : K[X]} (hπ : π ≠ 0) (ℓ : ℕ) :
    ((box K ℓ).filter fun W => π ∣ W).card ≤ Fintype.card K ^ (ℓ - π.natDegree) := by
  have hsub : ((box K ℓ).filter fun W => π ∣ W) ⊆
      (box K (ℓ - π.natDegree)).image fun W₁ => π * W₁ := by
    intro W hW
    rw [Finset.mem_filter] at hW
    obtain ⟨hWbox, W₁, rfl⟩ := hW
    refine Finset.mem_image.mpr ⟨W₁, ?_, rfl⟩
    rw [mem_box] at hWbox ⊢
    by_cases hW₁ : W₁ = 0
    · rw [hW₁, degree_zero]
      exact WithBot.bot_lt_coe _
    · have hne : π * W₁ ≠ 0 := mul_ne_zero hπ hW₁
      rw [← natDegree_lt_iff_degree_lt hne, natDegree_mul hπ hW₁] at hWbox
      rw [← natDegree_lt_iff_degree_lt hW₁]
      omega
  calc ((box K ℓ).filter fun W => π ∣ W).card
      ≤ ((box K (ℓ - π.natDegree)).image fun W₁ => π * W₁).card := Finset.card_le_card hsub
    _ ≤ (box K (ℓ - π.natDegree)).card := Finset.card_image_le
    _ = Fintype.card K ^ (ℓ - π.natDegree) := card_box _

open Classical in
/-- A residue class modulo `π` meets the box in at most `q^(ℓ - deg π)` points. -/
theorem card_box_filter_dvd_sub_le {π : K[X]} (hπ : π ≠ 0) (ζ : K[X]) (ℓ : ℕ) :
    ((box K ℓ).filter fun W => π ∣ W - ζ).card ≤ Fintype.card K ^ (ℓ - π.natDegree) := by
  rcases Finset.eq_empty_or_nonempty ((box K ℓ).filter fun W => π ∣ W - ζ) with h | ⟨W₀, hW₀⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · rw [Finset.mem_filter] at hW₀
    refine le_trans (Finset.card_le_card_of_injOn (fun W => W - W₀) ?_ ?_)
      (card_box_filter_dvd_le hπ ℓ)
    · intro W hW
      rw [Finset.mem_coe, Finset.mem_filter] at hW ⊢
      refine ⟨sub_mem_box hW.1 hW₀.1, ?_⟩
      have h : W - W₀ = (W - ζ) - (W₀ - ζ) := by ring
      show π ∣ W - W₀
      rw [h]
      exact dvd_sub hW.2 hW₀.2
    · intro a _ b _ hab
      exact sub_left_inj.mp hab

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fintype K] in
/-- Frobenius `x ↦ x^p` is injective on the residue field `K[X]/(π)`. -/
theorem adjoinRoot_pow_char_injective (π : K[X]) [Fact (Irreducible π)] :
    Function.Injective fun x : AdjoinRoot π => x ^ p := by
  have : CharP (AdjoinRoot π) p :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot π)).injective p
  intro x y hxy
  have hxy' : x ^ p = y ^ p := hxy
  have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char, hxy', sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp h0)

open Classical in
/-- One-variable count: a subset `A ⊆ V_ℓ` is at most `q^(ℓ - deg π)` times larger than the
set of Frobenius residues `(Z mod π)^p`, `Z ∈ A`. -/
theorem card_le_mul_card_frob_image {π : K[X]} [Fact (Irreducible π)] {ℓ : ℕ}
    {A : Finset K[X]} (hA : A ⊆ box K ℓ) :
    A.card ≤ Fintype.card K ^ (ℓ - π.natDegree) *
      (A.image fun Z => AdjoinRoot.mk π Z ^ p).card := by
  refine Finset.card_le_mul_card_image A _ ?_
  intro b hb
  obtain ⟨Z₀, _, rfl⟩ := Finset.mem_image.mp hb
  refine le_trans (Finset.card_le_card ?_)
    (card_box_filter_dvd_sub_le (Fact.out : Irreducible π).ne_zero Z₀ ℓ)
  intro Z hZ
  rw [Finset.mem_filter] at hZ ⊢
  refine ⟨hA hZ.1, ?_⟩
  have h1 : AdjoinRoot.mk π Z = AdjoinRoot.mk π Z₀ :=
    adjoinRoot_pow_char_injective (p := p) π hZ.2
  rw [← AdjoinRoot.mk_eq_zero, map_sub, h1, sub_self]

open Classical in
/-- Two-variable count with an abstract pair of coordinates `(f, g)`: if `f` and `g` take
values in `V_ℓ`, are jointly injective on `s`, and on every fibre of `f` the Frobenius residues
of `g` take at most `r` values, then `#s ≤ r · q^(2ℓ - min ℓ (deg π))`. -/
theorem card_le_of_frob_fibers {π : K[X]} [Fact (Irreducible π)] {γ : Type*} (s : Finset γ)
    (f g : γ → K[X]) {ℓ r : ℕ}
    (hf : ∀ x ∈ s, f x ∈ box K ℓ) (hg : ∀ x ∈ s, g x ∈ box K ℓ)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y → x = y)
    (hr : ∀ Y ∈ box K ℓ,
      ((s.filter fun x => f x = Y).image fun x => AdjoinRoot.mk π (g x) ^ p).card ≤ r) :
    s.card ≤ r * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree) := by
  have hfib : ∀ Y ∈ box K ℓ,
      (s.filter fun x => f x = Y).card ≤ r * Fintype.card K ^ (ℓ - π.natDegree) := by
    intro Y hY
    have hginj : Set.InjOn g (s.filter fun x => f x = Y : Finset γ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact hinj x hx.1 y hy.1 (hx.2.trans hy.2.symm) hxy
    have hsubT : (s.filter fun x => f x = Y).image g ⊆ box K ℓ := by
      intro Z hZ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hZ
      exact hg x (Finset.mem_filter.mp hx).1
    calc (s.filter fun x => f x = Y).card
        = ((s.filter fun x => f x = Y).image g).card := (Finset.card_image_of_injOn hginj).symm
      _ ≤ Fintype.card K ^ (ℓ - π.natDegree) *
            (((s.filter fun x => f x = Y).image g).image
              fun Z => AdjoinRoot.mk π Z ^ p).card := card_le_mul_card_frob_image hsubT
      _ = Fintype.card K ^ (ℓ - π.natDegree) *
            ((s.filter fun x => f x = Y).image fun x => AdjoinRoot.mk π (g x) ^ p).card := by
          rw [Finset.image_image]
          rfl
      _ ≤ Fintype.card K ^ (ℓ - π.natDegree) * r := Nat.mul_le_mul_left _ (hr Y hY)
      _ = r * Fintype.card K ^ (ℓ - π.natDegree) := Nat.mul_comm _ _
  calc s.card ≤ (r * Fintype.card K ^ (ℓ - π.natDegree)) * (box K ℓ).card :=
        Finset.card_le_mul_card_image_of_maps_to hf _ hfib
    _ = r * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree) := by
        rw [card_box, mul_assoc, ← pow_add]
        congr 2
        omega

open Classical in
/-- Residue-field core of the replacement lemma.  The equation
`k₀ + k₁ w - h w² - g (τ' + v) = 0`, `w = τ + u + α v`, in the Frobenius residues
`u = (Y mod π)^p`, `v = (Z mod π)^p`, has at most `r · q^(2ℓ - min ℓ (deg π))` solutions
`(Y, Z) ∈ V_ℓ²` as soon as `g ≠ 0`; here `r = 1` if `h α² = 0` and `r = 2` otherwise. -/
theorem card_pairs_le {π : K[X]} [Fact (Irreducible π)] {ℓ : ℕ}
    (bad : Finset (K[X] × K[X])) (k₀ k₁ h g τ τ' α : AdjoinRoot π) (hg : g ≠ 0)
    (hbox : ∀ x ∈ bad, x.1 ∈ box K ℓ ∧ x.2 ∈ box K ℓ)
    (heq : ∀ x ∈ bad,
      k₀ + k₁ * (τ + AdjoinRoot.mk π x.1 ^ p + α * AdjoinRoot.mk π x.2 ^ p) -
        h * (τ + AdjoinRoot.mk π x.1 ^ p + α * AdjoinRoot.mk π x.2 ^ p) ^ 2 -
        g * (τ' + AdjoinRoot.mk π x.2 ^ p) = 0) :
    bad.card ≤
      (if h * α ^ 2 = 0 then 1 else 2) * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree) := by
  by_cases h2b : h = 0 ∧ k₁ * α = g
  · -- Subcase 2b: `v` drops out; for fixed `Z` the equation is linear in `u` with slope `k₁ ≠ 0`.
    have hk1 : k₁ ≠ 0 := fun hk => hg (by rw [← h2b.2, hk, zero_mul])
    refine card_le_of_frob_fibers (p := p) bad Prod.snd Prod.fst (fun x hx => (hbox x hx).2)
      (fun x hx => (hbox x hx).1) (fun x _ y _ h1 h2 => Prod.ext h2 h1) ?_
    intro Z _
    refine le_trans (card_le_of_quadratic _ (a := 0) (b := k₁) (Or.inr hk1)
      (k₀ + k₁ * τ - g * τ') ?_) ?_
    · intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hx' := heq x (Finset.mem_filter.mp hx).1
      rw [h2b.1] at hx'
      linear_combination hx' - AdjoinRoot.mk π x.2 ^ p * h2b.2
    · simp [h2b.1]
  · -- Cases 1 and 2a: for fixed `Y` the equation in `v` has a nonzero coefficient of `v²` or `v`.
    refine card_le_of_frob_fibers (p := p) bad Prod.fst Prod.snd (fun x hx => (hbox x hx).1)
      (fun x hx => (hbox x hx).2) (fun x _ y _ h1 h2 => Prod.ext h1 h2) ?_
    intro Y _
    have hab : -(h * α ^ 2) ≠ 0 ∨
        k₁ * α - 2 * h * α * (τ + AdjoinRoot.mk π Y ^ p) - g ≠ 0 := by
      by_contra hcon
      simp only [not_or, ne_eq, not_not] at hcon
      obtain ⟨ha, hb⟩ := hcon
      rcases mul_eq_zero.mp (neg_eq_zero.mp ha) with hH | hα
      · refine h2b ⟨hH, ?_⟩
        rw [hH] at hb
        linear_combination hb
      · have hα0 : α = 0 := (pow_eq_zero_iff two_ne_zero).mp hα
        rw [hα0] at hb
        exact hg (by linear_combination -hb)
    refine le_trans (card_le_of_quadratic _ hab
      (k₀ + k₁ * (τ + AdjoinRoot.mk π Y ^ p) - h * (τ + AdjoinRoot.mk π Y ^ p) ^ 2 - g * τ')
      ?_) ?_
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_filter] at hx
      have hx' := heq x hx.1
      rw [hx.2] at hx'
      linear_combination hx'
    · simp

end Count

section Main

variable {K : Type*} [Field K]

/-- The quadratic jet polynomial `K(w) = K₀ + K₁ w - H w² - G w'` of `L3797-3800`. -/
noncomputable def jetPoly (K₀ K₁ H G w : K[X]) : K[X] :=
  K₀ + K₁ * w - H * w ^ 2 - G * derivative w

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
/-- Reduction of the jet polynomial at the shifted point modulo `π`. -/
theorem mk_jetPoly_shift (π K₀ K₁ H G t₂ Y Z : K[X]) :
    AdjoinRoot.mk π (jetPoly K₀ K₁ H G (t₂ + Y ^ p + X * Z ^ p)) =
      AdjoinRoot.mk π K₀ +
        AdjoinRoot.mk π K₁ *
          (AdjoinRoot.mk π t₂ + AdjoinRoot.mk π Y ^ p + AdjoinRoot.root π * AdjoinRoot.mk π Z ^ p) -
        AdjoinRoot.mk π H *
          (AdjoinRoot.mk π t₂ + AdjoinRoot.mk π Y ^ p +
            AdjoinRoot.root π * AdjoinRoot.mk π Z ^ p) ^ 2 -
        AdjoinRoot.mk π G * (AdjoinRoot.mk π (derivative t₂) + AdjoinRoot.mk π Z ^ p) := by
  rw [jetPoly, derivative_shift_char]
  simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X]

variable [Fintype K]

open Classical in
/-- **Replacement lemma for `L3808-3812`, abstract form.**  For every irreducible `π ∤ G`,
`#{(Y, Z) ∈ V_ℓ² : π ∣ K₀ + K₁ w - H w² - G w'} ≤ r · q^(2ℓ - min ℓ (deg π))`,
`w = t₂ + Y^p + X Z^p`, with `r = 1` if `π ∣ H X²` and `r = 2` otherwise. -/
theorem card_jet_zeros_le {π : K[X]} (hπ : Irreducible π) (K₀ K₁ H G t₂ : K[X])
    (hG : ¬π ∣ G) (ℓ : ℕ) :
    ((box K ℓ ×ˢ box K ℓ).filter fun yz : K[X] × K[X] =>
        π ∣ jetPoly K₀ K₁ H G (t₂ + yz.1 ^ p + X * yz.2 ^ p)).card ≤
      (if π ∣ H * X ^ 2 then 1 else 2) * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree) := by
  have : Fact (Irreducible π) := ⟨hπ⟩
  have key := card_pairs_le (p := p) (π := π) (ℓ := ℓ)
    ((box K ℓ ×ˢ box K ℓ).filter fun yz : K[X] × K[X] =>
        π ∣ jetPoly K₀ K₁ H G (t₂ + yz.1 ^ p + X * yz.2 ^ p))
    (AdjoinRoot.mk π K₀) (AdjoinRoot.mk π K₁) (AdjoinRoot.mk π H) (AdjoinRoot.mk π G)
    (AdjoinRoot.mk π t₂) (AdjoinRoot.mk π (derivative t₂)) (AdjoinRoot.root π)
    (fun h => hG (AdjoinRoot.mk_eq_zero.mp h))
    (fun x hx => Finset.mem_product.mp (Finset.mem_filter.mp hx).1)
    (fun x hx => by
      rw [← mk_jetPoly_shift]
      exact AdjoinRoot.mk_eq_zero.mpr (Finset.mem_filter.mp hx).2)
  have hiff : AdjoinRoot.mk π H * AdjoinRoot.root π ^ 2 = 0 ↔ π ∣ H * X ^ 2 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, AdjoinRoot.mk_eq_zero]
  by_cases hdiv : π ∣ H * X ^ 2
  · rw [ite_eq_left hdiv]
    rw [ite_eq_left (hiff.mpr hdiv)] at key
    exact key
  · rw [ite_eq_right hdiv]
    rw [ite_eq_right (mt hiff.mp hdiv)] at key
    exact key

open Classical in
/-- The uniform bound `2 q^(2ℓ - min ℓ (deg π))` (no condition on `H`). -/
theorem card_jet_zeros_le_two_mul {π : K[X]} (hπ : Irreducible π) (K₀ K₁ H G t₂ : K[X])
    (hG : ¬π ∣ G) (ℓ : ℕ) :
    ((box K ℓ ×ˢ box K ℓ).filter fun yz : K[X] × K[X] =>
        π ∣ jetPoly K₀ K₁ H G (t₂ + yz.1 ^ p + X * yz.2 ^ p)).card ≤
      2 * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree) := by
  refine le_trans (card_jet_zeros_le hπ K₀ K₁ H G t₂ hG ℓ) (Nat.mul_le_mul_right _ ?_)
  split_ifs <;> norm_num

open Classical in
/-- The sharper bound `q^(2ℓ - min ℓ (deg π))` in the degenerate cases `π ∣ H` or `π ∣ X`
(the equation is then linear; this is the value attained in Subcase 2b). -/
theorem card_jet_zeros_le_of_dvd {π : K[X]} (hπ : Irreducible π) (K₀ K₁ H G t₂ : K[X])
    (hG : ¬π ∣ G) (hH : π ∣ H ∨ π ∣ X) (ℓ : ℕ) :
    ((box K ℓ ×ˢ box K ℓ).filter fun yz : K[X] × K[X] =>
        π ∣ jetPoly K₀ K₁ H G (t₂ + yz.1 ^ p + X * yz.2 ^ p)).card ≤
      Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree) := by
  have hdiv : π ∣ H * X ^ 2 := by
    rcases hH with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (dvd_pow h two_ne_zero) _
  have key := card_jet_zeros_le (p := p) hπ K₀ K₁ H G t₂ hG ℓ
  rw [ite_eq_left hdiv, one_mul] at key
  exact key

open Classical in
/-- **Replacement lemma for `hexagon:2612.01695v1` `L3808-3812`** (`th:row-multiple`).
Over any finite field `K` of characteristic `p`, any `λ ∈ Kˣ`, any row data with
`E₀ A + λ J C₀ = F`, any irreducible `π ∤ D R F` and any `ℓ`:
`#{(Y, Z) ∈ V_ℓ² : π ∣ W(E(t) D, C(t) R), t = t₂ + Y^p + X Z^p} ≤ 2 q^(2ℓ - min ℓ (deg π))`,
where `E(t) = E₀ + J t` and `C(t) = C₀ - λ⁻¹ A t`.  (`S` plays the role of the multiplier `R`.)
No parity assumption on `p` is needed. -/
theorem l3810_card_le (lam : Kˣ) {E₀ J A C₀ D S F t₂ π : K[X]}
    (heq : E₀ * A + C (lam : K) * J * C₀ = F) (hπ : Irreducible π)
    (hndvd : ¬π ∣ D * S * F) (ℓ : ℕ) :
    ((box K ℓ ×ˢ box K ℓ).filter fun yz : K[X] × K[X] =>
        π ∣ wronsk ((E₀ + J * (t₂ + yz.1 ^ p + X * yz.2 ^ p)) * D)
          ((C₀ - C ((lam⁻¹ : Kˣ) : K) * A * (t₂ + yz.1 ^ p + X * yz.2 ^ p)) * S)).card ≤
      2 * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree) := by
  have hlam : (lam : K) * ((lam⁻¹ : Kˣ) : K) = 1 := Units.mul_inv lam
  have hG : ¬π ∣ C ((lam⁻¹ : Kˣ) : K) * D * S * F := by
    intro hdvd
    apply hndvd
    have h1 : C (lam : K) * (C ((lam⁻¹ : Kˣ) : K) * D * S * F) = D * S * F := by
      have h2 : (C (lam : K) : K[X]) * C ((lam⁻¹ : Kˣ) : K) = 1 := by rw [← C_mul, hlam, C_1]
      linear_combination (D * S * F) * h2
    rw [← h1]
    exact Dvd.dvd.mul_left hdvd _
  have hcongr : ∀ yz : K[X] × K[X],
      wronsk ((E₀ + J * (t₂ + yz.1 ^ p + X * yz.2 ^ p)) * D)
          ((C₀ - C ((lam⁻¹ : Kˣ) : K) * A * (t₂ + yz.1 ^ p + X * yz.2 ^ p)) * S) =
        jetPoly (wronsk (E₀ * D) (C₀ * S))
          (wronsk (J * D) (C₀ * S) - C ((lam⁻¹ : Kˣ) : K) * wronsk (E₀ * D) (A * S))
          (C ((lam⁻¹ : Kˣ) : K) * wronsk (J * D) (A * S))
          (C ((lam⁻¹ : Kˣ) : K) * D * S * F) (t₂ + yz.1 ^ p + X * yz.2 ^ p) := by
    intro yz
    rw [wronsk_row_expansion hlam heq, jetPoly]
  simp only [hcongr]
  exact card_jet_zeros_le_two_mul hπ _ _ _ _ t₂ hG ℓ

open Classical in
/-- Probability form: for every `s ≤ min ℓ (deg π)` the bad pairs have density at most
`2 q^{-s}` in `V_ℓ²`.  With `s = ⌈T/2⌉` this is the cost `2 q^{-T/2}` per prime of `L3812`. -/
theorem l3810_card_mul_pow_le (lam : Kˣ) {E₀ J A C₀ D S F t₂ π : K[X]}
    (heq : E₀ * A + C (lam : K) * J * C₀ = F) (hπ : Irreducible π)
    (hndvd : ¬π ∣ D * S * F) {ℓ s : ℕ} (hsℓ : s ≤ ℓ) (hsπ : s ≤ π.natDegree) :
    ((box K ℓ ×ˢ box K ℓ).filter fun yz : K[X] × K[X] =>
        π ∣ wronsk ((E₀ + J * (t₂ + yz.1 ^ p + X * yz.2 ^ p)) * D)
          ((C₀ - C ((lam⁻¹ : Kˣ) : K) * A * (t₂ + yz.1 ^ p + X * yz.2 ^ p)) * S)).card *
        Fintype.card K ^ s ≤ 2 * Fintype.card K ^ (2 * ℓ) := by
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  calc _ ≤ 2 * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree) * Fintype.card K ^ s :=
        Nat.mul_le_mul_right _ (l3810_card_le (p := p) (t₂ := t₂) lam heq hπ hndvd ℓ)
    _ = 2 * Fintype.card K ^ (2 * ℓ - min ℓ π.natDegree + s) := by rw [mul_assoc, ← pow_add]
    _ ≤ 2 * Fintype.card K ^ (2 * ℓ) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))

end Main

section Shift

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Step 1 of the replacement lemma: if `p ℓ ≤ Δ` (in particular for `ℓ = ⌊Δ/p⌋ - 1` as in
`L3809`, and even for `ℓ = ⌊Δ/p⌋`), the shift `t₂ + Y^p + X Z^p` with `Y, Z ∈ V_ℓ` of a monic
`t₂` of degree `Δ` is again monic of degree `Δ`. -/
theorem monic_shift {p Δ ℓ : ℕ} (hp : 2 ≤ p) (hΔ : p * ℓ ≤ Δ) {t₂ Y Z : R[X]}
    (ht : t₂.Monic) (hdeg : t₂.natDegree = Δ) (hY : Y.degree < ℓ) (hZ : Z.degree < ℓ) :
    (t₂ + Y ^ p + X * Z ^ p).Monic ∧ (t₂ + Y ^ p + X * Z ^ p).natDegree = Δ := by
  have hlt : (Y ^ p + X * Z ^ p).degree < t₂.degree := by
    rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
    · have hY0 : Y = 0 := by
        rw [hℓ] at hY
        exact degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hY)
      have hZ0 : Z = 0 := by
        rw [hℓ] at hZ
        exact degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hZ)
      rw [hY0, hZ0, zero_pow (by omega), mul_zero, add_zero, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (fun h => ht.ne_zero (degree_eq_bot.mp h))
    · have hnat : ∀ {W : R[X]}, W.degree < ℓ → W.natDegree ≤ ℓ - 1 := by
        intro W hW
        by_cases hW0 : W = 0
        · rw [hW0, natDegree_zero]
          exact Nat.zero_le _
        · have := (natDegree_lt_iff_degree_lt hW0).mpr hW
          omega
      have hYp : (Y ^ p).natDegree ≤ p * (ℓ - 1) :=
        le_trans natDegree_pow_le (Nat.mul_le_mul_left _ (hnat hY))
      have hZp : (X * Z ^ p).natDegree ≤ 1 + p * (ℓ - 1) :=
        le_trans natDegree_mul_le (Nat.add_le_add natDegree_X_le
          (le_trans natDegree_pow_le (Nat.mul_le_mul_left _ (hnat hZ))))
      have hsum : (Y ^ p + X * Z ^ p).natDegree ≤ 1 + p * (ℓ - 1) :=
        le_trans (natDegree_add_le _ _) (max_le (by omega) hZp)
      have hpl : 1 + p * (ℓ - 1) < p * ℓ := by
        obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.mul_succ]
        omega
      exact degree_lt_degree (by rw [hdeg]; omega)
  have hassoc : t₂ + Y ^ p + X * Z ^ p = t₂ + (Y ^ p + X * Z ^ p) := by ring
  rw [hassoc]
  exact ⟨ht.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hdeg]⟩

end Shift

end Part2Core
