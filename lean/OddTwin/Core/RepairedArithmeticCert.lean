module

public import OddTwin.Core.ExactIdentities
public import OddTwin.Core.MarkAlgebra
public import OddTwin.Core.DoubleEmptySmoothingTransport

import Mathlib.Tactic

/-!
# Repaired arithmetic certificates bridged onto `OddTwin.Core` types

This module ports the standalone pure-Lean repair certificates from `OddTwinRepairCert`
onto Mathlib `F[X]` and `OddTwin.Core` definitions, bridging directly to
`OddTwin.ExactIdentities`, `OddTwin.Mark`, and `OddTwin.DoubleEmptySmoothingTransport`
without duplicating existing proofs:

1. **Proposition 2.9(2) (Averaging, Irreducible Lower Bound & Uniform `R₀ ≤ a` Formula)**:
   - Explicit geometric cofactor factorization `(X - C c) * frobCofactorPoly c q = X^q - X`
     refining `ExactIdentities.monic_linear_dvd_allLinearFactorModulus`.
   - General averaging pigeonhole bound `∃ w ∈ U, m_a(Q) * m_{R₀-H}(Q) ≤ |U| * N_w(Q)`
     derived directly from `ExactIdentities.ap_sum_hit_count`.
   - Exact paper lower bound `((q - 1) / q)^2 * q^a ≤ ‖q^H * apCentered H Q w (apAdversarialWeight ...)‖`
     (and sharper `(1 - q^(-H)) * q^a` form) derived directly from
     `ExactIdentities.exists_ap_adversarial_response_lower_irreducible`.
   - Exact uniform hit count `apHitCount a H Q w = monicCoprimeCount (R₀ - H) Q * q^(a - R₀)`
     for arbitrary monic `Q` whenever `H ≤ R₀ ≤ a` and `IsCoprime w Q`.

2. **Double-Empty Two-Anchor Bottom Congruence & Top-Digit Obstruction on `F[X]`**:
   - Characteristic-`p` Wronskian transport congruence `M₀ ∣ Z - H` under coprimality of
     `(b_i - b_l)^p` with `M₀`.
   - Bidirectional bottom-congruence equivalence `M₀ ∣ (Z + Dz) - P₀ ↔ M₀ ∣ Dz - (P₀ - H)`,
     completing `DoubleEmptySmoothingTransport.anchor_top_bottom`.
   - Bidirectional top-digit equivalence `TopDigitsEq N h (Z + Dz) P₀ ↔ TopDigitsEq N h Dz P₀`
     and single-anchor impossibility, bridging `DoubleEmptySmoothingTransport.printed_top_anchor_misses`.

3. **Subset-Weight Impossibility on `Finset` / `ℝ` (bridging `OddTwin.Mark`)**:
   - Alongside `OddTwin.Mark.no_mass_only_remainder` (symmetric half-weight ties), we also prove
     impossibility under deterministic tie-breaking (`mass w s = 1/2 ∧ 0 ∈ s`) via the exact
     `{1}`, `{x, 1-x}`, `{1/4}^4`, `{1/5}^5` evaluations on `Fin k → ℝ`.
-/

@[expose] public section

open scoped BigOperators Classical Polynomial
open Polynomial Finset
open OddTwin OddTwin.ExactIdentities OddTwin.Mark OddTwin.DoubleEmptySmoothingTransport

namespace OddTwin.RepairedArithmeticCert

noncomputable section

/-! ## Section 1: Repaired Proposition 2.9(2) on `F[X]` -/

section Prop29Bridge

variable {F : Type*} [Field F]

/-- Explicit Frobenius cofactor `∑_{i=0}^{q-1} c^{q-1-i} X^i - 1` in `F[X]`. -/
def frobCofactorPoly (c : F) (q : ℕ) : F[X] :=
  (∑ i ∈ Finset.range q, C (c ^ (q - 1 - i)) * X ^ i) - 1

/-- Exact polynomial factorization `(X - C c) * frobCofactorPoly c q = X^q - X`
whenever `c^q = c`. -/
theorem X_sub_C_mul_frobCofactorPoly (c : F) {q : ℕ} (hc : c ^ q = c) :
    (X - C c) * frobCofactorPoly c q = X ^ q - X := by
  have hgeom : (X - C c) * (∑ i ∈ Finset.range q, C (c ^ (q - 1 - i)) * X ^ i) =
      X ^ q - C (c ^ q) := by
    have htele := geom_sum₂_mul (X : F[X]) (C c) q
    have hcomm : (∑ i ∈ Finset.range q, C (c ^ (q - 1 - i)) * X ^ i) =
        ∑ i ∈ Finset.range q, X ^ i * C c ^ (q - 1 - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, mul_comm]
    rw [hcomm, mul_comm, htele, map_pow]
  unfold frobCofactorPoly
  rw [mul_sub, hgeom, hc, mul_one]
  ring

/-- Explicit cofactor witness refining `ExactIdentities.monic_linear_dvd_allLinearFactorModulus`. -/
theorem monic_linear_mul_frobCofactor_eq_allLinear [Fintype F] (A : M F 1) :
    A.val * frobCofactorPoly (-A.val.coeff 0) (Fintype.card F) =
      (allLinearFactorModulus F).val := by
  let c : F := -A.val.coeff 0
  have hA : A.val = X - C c := by
    dsimp only [c]
    conv_lhs => rw [A.property.1.eq_X_add_C A.property.2]
    rw [C_neg, sub_neg_eq_add]
  change A.val * frobCofactorPoly c (Fintype.card F) = X ^ Fintype.card F - X
  rw [hA]
  exact X_sub_C_mul_frobCofactorPoly c (FiniteField.pow_card c)

/-- General averaging pigeonhole lower bound for arbitrary monic modulus `Q : M F R₀` (`0 < R₀`),
bridging `ExactIdentities.ap_sum_hit_count` with the pure-Lean averaging certificate. -/
theorem exists_ap_hit_count_averaging_pigeonhole [Fintype F] (a H : ℕ) {R₀ : ℕ} (hR₀ : 0 < R₀)
    (Q : M F R₀) :
    let U := (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
    ∃ w ∈ U,
      monicCoprimeCount a Q.val * monicCoprimeCount (R₀ - H) Q.val ≤
        U.card * apHitCount a H Q w.val := by
  intro U
  have hU : U.Nonempty := by
    let oneRep : V F R₀ := ⟨1, Polynomial.mem_degreeLT.mpr (by rw [degree_one]; exact_mod_cast hR₀)⟩
    exact ⟨oneRep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCoprime_one_left⟩⟩
  by_contra! hlt
  have hsum_lt : (∑ w ∈ U, U.card * apHitCount a H Q w.val) <
      ∑ _w ∈ U, monicCoprimeCount a Q.val * monicCoprimeCount (R₀ - H) Q.val :=
    Finset.sum_lt_sum_of_nonempty hU fun w hw => hlt w hw
  rw [← Finset.mul_sum, ap_sum_hit_count a H Q, Finset.sum_const, smul_eq_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Repaired Proposition 2.9(2) irreducible-modulus lower bound in both the exact `(1 - q^(-H)) q^a`
form and the paper's displayed `(1 - 1/q)^2 q^a` form, derived directly from
`ExactIdentities.exists_ap_adversarial_response_lower_irreducible`. -/
theorem exists_ap_adversarial_response_paper_bound_irreducible [Fintype F] {a H R₀ : ℕ}
    (Q : M F R₀) (hQ : Irreducible Q.val) (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    ∃ w : V F R₀, IsCoprime w.val Q.val ∧
      (1 - ((Fintype.card F : ℝ) ^ H)⁻¹) * (Fintype.card F : ℝ) ^ a ≤
        ‖(Fintype.card F : ℂ) ^ H *
          apCentered H Q w.val (apAdversarialWeight (a := a) H Q w.val)‖ ∧
      (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) ^ 2 * (Fintype.card F : ℝ) ^ a ≤
        ‖(Fintype.card F : ℂ) ^ H *
          apCentered H Q w.val (apAdversarialWeight (a := a) H Q w.val)‖ := by
  obtain ⟨w, hw, hbase⟩ := exists_ap_adversarial_response_lower_irreducible Q hQ hHa hHR hH
  let q : ℝ := Fintype.card F
  have hq2 : (2 : ℝ) ≤ q := by
    dsimp only [q]
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hqpos : 0 < q := by linarith
  have hqHpos : 0 < q ^ H := pow_pos hqpos H
  have hpow_split : q ^ H * q ^ (a - H) = q ^ a := by
    rw [← pow_add, Nat.add_sub_of_le hHa]
  have hEq1 : (1 - (q ^ H)⁻¹) * q ^ a = (q ^ H - 1) * q ^ (a - H) := by
    rw [sub_mul, one_mul, ← hpow_split, inv_mul_cancel_left₀ hqHpos.ne', sub_mul, one_mul]
  have h1 : (1 - (q ^ H)⁻¹) * q ^ a ≤
      ‖(Fintype.card F : ℂ) ^ H *
        apCentered H Q w.val (apAdversarialWeight (a := a) H Q w.val)‖ :=
    hEq1.symm ▸ hbase
  have hqleH : q ≤ q ^ H := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ H := pow_le_pow_right₀ (by linarith) hH
  have hinv_le : (q ^ H)⁻¹ ≤ q⁻¹ := inv_anti₀ hqpos hqleH
  have hfac1 : (q - 1) / q ≤ 1 - (q ^ H)⁻¹ := by
    have hdiv : (q - 1) / q = 1 - q⁻¹ := by field_simp
    rw [hdiv]
    linarith
  have hfac0 : 0 ≤ (q - 1) / q := div_nonneg (by linarith) hqpos.le
  have hfac_le1 : (q - 1) / q ≤ 1 := by
    rw [div_le_one hqpos]
    linarith
  have hsq_le : ((q - 1) / q) ^ 2 ≤ 1 - (q ^ H)⁻¹ := by
    calc ((q - 1) / q) ^ 2 = ((q - 1) / q) * ((q - 1) / q) := sq _
      _ ≤ ((q - 1) / q) * 1 := mul_le_mul_of_nonneg_left hfac_le1 hfac0
      _ = (q - 1) / q := mul_one _
      _ ≤ 1 - (q ^ H)⁻¹ := hfac1
  have h2 : ((q - 1) / q) ^ 2 * q ^ a ≤
      ‖(Fintype.card F : ℂ) ^ H *
        apCentered H Q w.val (apAdversarialWeight (a := a) H Q w.val)‖ :=
    (mul_le_mul_of_nonneg_right hsq_le (pow_nonneg hqpos.le a)).trans h1
  exact ⟨w, hw, h1, h2⟩

/-- Exact Euclidean lift of a residue class modulo `Q ∈ M F R₀` into `M F a` when `R₀ ≤ a`. -/
private def monicResidueLiftEquiv {a R₀ : ℕ} (Q : M F R₀) (hRa : R₀ ≤ a) (r : V F R₀) :
    M F (a - R₀) ≃ {A : M F a // Q.val ∣ A.val - r.val} := by
  have hQm : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  have hrlt : r.val.degree < Q.val.degree := by
    simpa only [degree_eq_natDegree hQm.ne_zero, hQn] using Polynomial.mem_degreeLT.mp r.property
  let toFun (q' : M F (a - R₀)) : {A : M F a // Q.val ∣ A.val - r.val} := by
    have hdeg : (Q.val * q'.val).natDegree = a := by
      rw [hQm.natDegree_mul q'.property.1, hQn, q'.property.2, Nat.add_sub_of_le hRa]
    have hrlt' : r.val.degree < (Q.val * q'.val).degree := by
      rw [degree_eq_natDegree (hQm.mul q'.property.1).ne_zero, hdeg]
      exact (Polynomial.mem_degreeLT.mp r.property).trans_le (by exact_mod_cast hRa)
    refine ⟨⟨Q.val * q'.val + r.val, (hQm.mul q'.property.1).add_of_left hrlt',
      (natDegree_add_eq_left_of_degree_lt hrlt').trans hdeg⟩,
      ⟨q'.val, by ring⟩⟩
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro u v h
    have he := congrArg (fun x : {A : M F a // Q.val ∣ A.val - r.val} => x.1.1) h
    change Q.val * u.val + r.val = Q.val * v.val + r.val at he
    exact Subtype.ext (mul_left_cancel₀ hQm.ne_zero (add_right_cancel he))
  · rintro ⟨A, q', hq'⟩
    have hA : A.val = Q.val * q' + r.val := eq_add_of_sub_eq hq'
    have hlt_A : r.val.degree < A.val.degree := by
      rw [degree_eq_natDegree A.property.1.ne_zero, A.property.2]
      exact (Polynomial.mem_degreeLT.mp r.property).trans_le (by exact_mod_cast hRa)
    have hQq'_eq : Q.val * q' = A.val - r.val := by rw [hA]; ring
    have hQq'_m : (Q.val * q').Monic := hQq'_eq ▸ A.property.1.sub_of_left hlt_A
    have hq'm : q'.Monic := hQm.of_mul_monic_left hQq'_m
    have hq'd : q'.natDegree = a - R₀ := by
      have hd := congrArg natDegree hQq'_eq
      rw [hQm.natDegree_mul hq'm, hQn,
        natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt_A), A.property.2] at hd
      omega
    exact ⟨⟨q', hq'm, hq'd⟩, Subtype.ext (Subtype.ext hA.symm)⟩

/-- Repaired Proposition 2.9(2) — Exact Uniform Hit Count for `R₀ ≤ a`:
for ANY monic modulus `Q ∈ M F R₀` with `R₀ ≤ a` and any `w` coprime to `Q`,
every coprime `k ∈ M F (R₀ - H)` determines a unique residue class `w · k⁻¹ (mod Q)`,
which lifts to exactly `q^(a - R₀)` monics `A ∈ M F a`. Hence
`apHitCount a H Q w = monicCoprimeCount (R₀ - H) Q * q^(a - R₀)` uniformly in `w`. -/
theorem apHitCount_uniform_of_le_degree [Fintype F] {a H R₀ : ℕ}
    (Q : M F R₀) (hRa : R₀ ≤ a) {w : F[X]} (hwQ : IsCoprime w Q.val) :
    apHitCount a H Q w = monicCoprimeCount (R₀ - H) Q.val * (Fintype.card F) ^ (a - R₀) := by
  have hQm : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  unfold apHitCount monicCoprimeCount
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : IsCoprime k.val Q.val
  · rw [ite_eq_left hk, one_mul]
    obtain ⟨u, v, huv⟩ := hk
    let r : V F R₀ := ⟨(w * u) %ₘ Q.val, Polynomial.mem_degreeLT.mpr (by
      simpa only [degree_eq_natDegree hQm.ne_zero, hQn] using degree_modByMonic_lt (w * u) hQm)⟩
    have hiff (A : M F a) : Q.val ∣ A.val * k.val - w ↔ Q.val ∣ A.val - r.val := by
      obtain ⟨c, hc⟩ := dvd_modByMonic_sub (w * u) Q.val
      change r.val - w * u = Q.val * c at hc
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨u * t + v * A.val - c, ?_⟩
        linear_combination u * ht - A.val * huv - hc
      · rintro ⟨t, ht⟩
        refine ⟨k.val * t + k.val * c - w * v, ?_⟩
        linear_combination k.val * ht + k.val * hc + w * huv
    simp_rw [hiff]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Fintype.card_congr (monicResidueLiftEquiv Q hRa r), card_M]
  · rw [ite_eq_right hk, zero_mul]
    refine Finset.sum_eq_zero fun A _ => ite_eq_right fun hdvd => hk ?_
    obtain ⟨i, j, hij⟩ := hwQ
    obtain ⟨t, ht⟩ := hdvd
    exact ⟨i * A.val, j - i * t, by linear_combination hij + i * ht⟩

end Prop29Bridge

/-! ## Section 2: Repaired Double-Empty Two-Anchor Identities on `F[X]` -/

section TwoAnchorBridge

variable {F : Type*} [Field F]

/-- Characteristic-`p` Wronskian transport congruence in `F[X]`:
if `(b_i - b_l)^p · Z = U + b_i^p · H`, `M₀ ∣ U + b_l^p · H`, and `(b_i - b_l)^p` is
coprime to `M₀`, then `M₀ ∣ Z - H`. -/
theorem wronskian_transport_congruence_poly {p : ℕ} [Fact p.Prime] [CharP F p]
    (M₀ b_i b_l U H Z : F[X])
    (hDef : (b_i - b_l) ^ p * Z = U + b_i ^ p * H)
    (hU : M₀ ∣ U + b_l ^ p * H)
    (hCop : IsCoprime ((b_i - b_l) ^ p) M₀) :
    M₀ ∣ Z - H := by
  have hDiff : (b_i - b_l) ^ p * (Z - H) = U + b_l ^ p * H := by
    rw [mul_sub, hDef, sub_pow_char]
    ring
  exact hCop.symm.dvd_of_dvd_mul_left (hDiff.symm ▸ hU)

/-- Two-anchor bottom congruence equivalence on `F[X]`, completing the bidirectional form
of `DoubleEmptySmoothingTransport.anchor_top_bottom`. -/
theorem two_anchor_bottom_congruence_iff (M₀ Z H Dz P₀ : F[X]) (hZH : M₀ ∣ Z - H) :
    M₀ ∣ (Z + Dz) - P₀ ↔ M₀ ∣ Dz - (P₀ - H) := by
  constructor
  · intro hP
    have he : Dz - (P₀ - H) = ((Z + Dz) - P₀) - (Z - H) := by ring
    rw [he]
    exact dvd_sub hP hZH
  · intro hDz
    have he : (Z + Dz) - P₀ = (Z - H) + (Dz - (P₀ - H)) := by ring
    rw [he]
    exact dvd_add hZH hDz

/-- Agreement of the top `h` polynomial coefficients in degree positions `[N - h, N)`. -/
def TopDigitsEq (N h : ℕ) (f g : F[X]) : Prop :=
  ∀ k, N - h ≤ k → k < N → f.coeff k = g.coeff k

/-- Two-anchor top-`h` digits equivalence on `F[X]`: when `deg Z < N - h`,
`Z + Dz` matches `P₀` in the top `h` digits if and only if `Dz` itself matches `P₀`. -/
theorem two_anchor_top_digits_iff (N h : ℕ) (Z Dz P₀ : F[X])
    (hdegZ : Z.degree < ((N - h : ℕ) : WithBot ℕ)) :
    (∀ k, N - h ≤ k → (Z + Dz).coeff k = Dz.coeff k) ∧
    (TopDigitsEq N h (Z + Dz) P₀ ↔ TopDigitsEq N h Dz P₀) := by
  have hcoeff : ∀ k, N - h ≤ k → (Z + Dz).coeff k = Dz.coeff k := by
    intro k hk
    have hZ0 : Z.coeff k = 0 := coeff_eq_zero_of_degree_lt (hdegZ.trans_le (by exact_mod_cast hk))
    rw [coeff_add, hZ0, zero_add]
  refine ⟨hcoeff, ?_⟩
  constructor
  · intro htop k hk1 hk2
    rw [← hcoeff k hk1]
    exact htop k hk1 hk2
  · intro htop k hk1 hk2
    rw [hcoeff k hk1]
    exact htop k hk1 hk2

/-- Single-anchor impossibility on `F[X]`, bridging `DoubleEmptySmoothingTransport.printed_top_anchor_misses`
to `TopDigitsEq`. -/
theorem two_anchor_single_anchor_impossible_poly (N h : ℕ) (Z Dz H P₀ : F[X])
    (hdegZ : Z.degree < ((N - h : ℕ) : WithBot ℕ))
    (hHtop : ∃ k, N - h ≤ k ∧ k < N ∧ H.coeff k ≠ 0) :
    ¬ (TopDigitsEq N h (Z + Dz) P₀ ∧ TopDigitsEq N h Dz (P₀ - H)) := by
  rintro ⟨hP, hDz⟩
  obtain ⟨k, hk1, hk2, hHk⟩ := hHtop
  exact printed_top_anchor_misses Z Dz H P₀ hdegZ hk1 (hDz k hk1 hk2) hHk (hP k hk1 hk2)

end TwoAnchorBridge

/-! ## Section 3: Repaired Subset-Weight Impossibility on `Finset` / `ℝ` -/

section SubsetWeightBridge

/-- Re-export of the symmetric-tie impossibility already proved in `OddTwin.Mark`. -/
theorem no_mass_only_symmetric_tie (c : ℝ) :
    ¬ ∃ f : ℝ → ℝ, ∀ (n : ℕ) (w : Fin n → ℝ),
      (∀ i, 0 < w i) → (∑ i, w i = 1) →
      p1 (Fin n) - Zc w c = OddTwin.Mark.U w (Set.Icc 0 (1 / 2)) f :=
  OddTwin.Mark.no_mass_only_remainder c

/-- Deterministic tie-breaking selection predicate: `Σ(S) < 1/2`, or `Σ(S) = 1/2` with `0 ∈ S`. -/
def detSelected {k : ℕ} (w : Fin (k + 1) → ℝ) (s : Finset (Fin (k + 1))) : Prop :=
  mass w s < 1 / 2 ∨ (mass w s = 1 / 2 ∧ (0 : Fin (k + 1)) ∈ s)

/-- Selected-subset Möbius remainder under deterministic tie-breaking. -/
def detMobiusRemainder {k : ℕ} (w : Fin (k + 1) → ℝ) (c : ℝ) : ℝ :=
  ∑ s : Finset (Fin (k + 1)), if detSelected w s then mobiusSign s * (1 - c - mass w s) else 0

/-- Hypothetical mass-only sum under deterministic tie-breaking. -/
def detMassOnly {k : ℕ} (w : Fin (k + 1) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ s : Finset (Fin (k + 1)), if detSelected w s then f (mass w s) else 0

private def w1R : Fin 1 → ℝ := fun _ => 1
private def w2R (x : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then x else 1 - x
private def w4R : Fin 4 → ℝ := fun _ => 1 / 4
private def w5R : Fin 5 → ℝ := fun _ => 1 / 5

private theorem eval_det_w1 (c : ℝ) (f : ℝ → ℝ) :
    detMobiusRemainder w1R c = 1 - c ∧ detMassOnly w1R f = f 0 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  unfold detMobiusRemainder detMassOnly
  rw [huniv]
  constructor <;>
    norm_num (config := { decide := true }) [detSelected, mass, mobiusSign, w1R, Finset.sum_insert]

private theorem eval_det_w2 (c : ℝ) (f : ℝ → ℝ) {x : ℝ} (_hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    detMobiusRemainder (w2R x) c = x ∧ detMassOnly (w2R x) f = f 0 + f x := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h1mx : ¬ (1 - x < 1 / 2) := by linarith
  have h01 : mass (w2R x) {0, 1} = 1 := by
    norm_num (config := { decide := true }) [mass, w2R, Finset.sum_insert]
  have h0 : mass (w2R x) {0} = x := by simp [mass, w2R]
  have h1 : mass (w2R x) {1} = 1 - x := by simp [mass, w2R]
  have hdet0 : detSelected (w2R x) ∅ := Or.inl (by norm_num [mass])
  have hdet_s0 : detSelected (w2R x) {0} := by
    rcases lt_or_eq_of_le hx1 with hlt | heq
    · exact Or.inl (by rw [h0]; exact hlt)
    · exact Or.inr ⟨by rw [h0]; exact heq, by simp⟩
  have hdet_s1 : ¬ detSelected (w2R x) {1} := by
    unfold detSelected
    rw [h1]
    rintro (h | ⟨_, hmem⟩)
    · exact h1mx h
    · simp at hmem
  have hdet_01 : ¬ detSelected (w2R x) {0, 1} := by
    unfold detSelected
    rw [h01]
    norm_num
  unfold detMobiusRemainder detMassOnly
  rw [huniv]
  constructor
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [ite_eq_left hdet0, ite_eq_left hdet_s0, ite_eq_right hdet_s1, ite_eq_right hdet_01, h0]
    norm_num [mass, mobiusSign]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [ite_eq_left hdet0, ite_eq_left hdet_s0, ite_eq_right hdet_s1, ite_eq_right hdet_01, h0]
    simp [mass]

private theorem mass_const_div {k : ℕ} (d : ℝ) (s : Finset (Fin (k + 1))) :
    mass (fun _ : Fin (k + 1) => d) s = (s.card : ℝ) * d := by
  simp [mass, nsmul_eq_mul]

private theorem eval_det_w4 (c : ℝ) (f : ℝ → ℝ) :
    detMobiusRemainder w4R c = -(1 / 2) ∧
    detMassOnly w4R f = f 0 + 4 * f (1 / 4) + 3 * f (1 / 2) := by
  have hdet (s : Finset (Fin 4)) :
      detSelected w4R s ↔ s.card = 0 ∨ s.card = 1 ∨ (s.card = 2 ∧ (0 : Fin 4) ∈ s) := by
    unfold detSelected
    rw [show w4R = fun _ : Fin 4 => (1 / 4 : ℝ) from rfl, mass_const_div]
    have hle : s.card ≤ 4 := by simpa using Finset.card_le_univ s
    constructor
    · rintro (h | ⟨h, h0⟩)
      · have : s.card < 2 := by
          by_contra hc
          have : (2 : ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
          linarith
        omega
      · have : s.card = 2 := by
          have : (s.card : ℝ) = 2 := by linarith
          exact_mod_cast this
        exact Or.inr (Or.inr ⟨this, h0⟩)
    · rintro (h | h | ⟨h, h0⟩)
      · left; rw [h]; norm_num
      · left; rw [h]; norm_num
      · right; exact ⟨by rw [h]; norm_num, h0⟩
  let S0 : Finset (Finset (Fin 4)) := Finset.univ.filter fun s => s.card = 0
  let S1 : Finset (Finset (Fin 4)) := Finset.univ.filter fun s => s.card = 1
  let S2 : Finset (Finset (Fin 4)) := Finset.univ.filter fun s => s.card = 2 ∧ (0 : Fin 4) ∈ s
  have hpart : Finset.univ.filter (detSelected w4R) = S0 ∪ (S1 ∪ S2) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S0, S1, S2, hdet]
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs12
    have h0 := (Finset.mem_filter.mp hs0).2
    rcases Finset.mem_union.mp hs12 with hs1 | hs2
    · exact absurd h0 (by have := (Finset.mem_filter.mp hs1).2; omega)
    · exact absurd h0 (by have := (Finset.mem_filter.mp hs2).2.1; omega)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have h1 := (Finset.mem_filter.mp hs1).2
    have h2 := (Finset.mem_filter.mp hs2).2.1
    omega
  have hc0 : S0.card = 1 := by decide
  have hc1 : S1.card = 4 := by decide
  have hc2 : S2.card = 3 := by decide
  have hsum_split (g : Finset (Fin 4) → ℝ) :
      (∑ s : Finset (Fin 4), if detSelected w4R s then g s else 0) =
        (∑ s ∈ S0, g s) + (∑ s ∈ S1, g s) + (∑ s ∈ S2, g s) := by
    rw [← Finset.sum_filter, hpart, Finset.sum_union hd0, Finset.sum_union hd12, add_assoc]
  constructor
  · unfold detMobiusRemainder
    rw [hsum_split]
    have h0 : ∑ s ∈ S0, mobiusSign s * (1 - c - mass w4R s) = 1 - c := by
      have : ∀ s ∈ S0, mobiusSign s * (1 - c - mass w4R s) = 1 - c := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w4R = fun _ : Fin 4 => (1 / 4 : ℝ) from rfl, mass_const_div, mobiusSign, hc]
        norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc0]; norm_num
    have h1 : ∑ s ∈ S1, mobiusSign s * (1 - c - mass w4R s) = 4 * (-(1 - c - 1 / 4)) := by
      have : ∀ s ∈ S1, mobiusSign s * (1 - c - mass w4R s) = -(1 - c - 1 / 4) := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w4R = fun _ : Fin 4 => (1 / 4 : ℝ) from rfl, mass_const_div, mobiusSign, hc]
        norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]; norm_num
    have h2 : ∑ s ∈ S2, mobiusSign s * (1 - c - mass w4R s) = 3 * (1 - c - 1 / 2) := by
      have : ∀ s ∈ S2, mobiusSign s * (1 - c - mass w4R s) = 1 - c - 1 / 2 := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2.1
        rw [show w4R = fun _ : Fin 4 => (1 / 4 : ℝ) from rfl, mass_const_div, mobiusSign, hc]
        norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]; norm_num
    rw [h0, h1, h2]; ring
  · unfold detMassOnly
    rw [hsum_split]
    have h0 : ∑ s ∈ S0, f (mass w4R s) = f 0 := by
      have : ∀ s ∈ S0, f (mass w4R s) = f 0 := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w4R = fun _ : Fin 4 => (1 / 4 : ℝ) from rfl, mass_const_div, hc]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc0]; norm_num
    have h1 : ∑ s ∈ S1, f (mass w4R s) = 4 * f (1 / 4) := by
      have : ∀ s ∈ S1, f (mass w4R s) = f (1 / 4) := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w4R = fun _ : Fin 4 => (1 / 4 : ℝ) from rfl, mass_const_div, hc]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]; norm_num
    have h2 : ∑ s ∈ S2, f (mass w4R s) = 3 * f (1 / 2) := by
      have : ∀ s ∈ S2, f (mass w4R s) = f (1 / 2) := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2.1
        rw [show w4R = fun _ : Fin 4 => (1 / 4 : ℝ) from rfl, mass_const_div, hc]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]; norm_num
    rw [h0, h1, h2]

private theorem eval_det_w5 (c : ℝ) (f : ℝ → ℝ) :
    detMobiusRemainder w5R c = 3 - 6 * c ∧
    detMassOnly w5R f = f 0 + 5 * f (1 / 5) + 10 * f (2 / 5) := by
  have hdet (s : Finset (Fin 5)) :
      detSelected w5R s ↔ s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by
    unfold detSelected
    rw [show w5R = fun _ : Fin 5 => (1 / 5 : ℝ) from rfl, mass_const_div]
    constructor
    · rintro (h | ⟨h, _⟩)
      · have : s.card < 3 := by
          by_contra hc
          have : (3 : ℝ) ≤ s.card := by exact_mod_cast (show 3 ≤ s.card by omega)
          linarith
        omega
      · exfalso
        have h2 : (2 * s.card : ℕ) = 5 := by
          have : ((2 * s.card : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    · rintro (h | h | h)
      · left; rw [h]; norm_num
      · left; rw [h]; norm_num
      · left; rw [h]; norm_num
  let S0 : Finset (Finset (Fin 5)) := Finset.univ.filter fun s => s.card = 0
  let S1 : Finset (Finset (Fin 5)) := Finset.univ.filter fun s => s.card = 1
  let S2 : Finset (Finset (Fin 5)) := Finset.univ.filter fun s => s.card = 2
  have hpart : Finset.univ.filter (detSelected w5R) = S0 ∪ (S1 ∪ S2) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S0, S1, S2, hdet]
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs12
    have h0 := (Finset.mem_filter.mp hs0).2
    rcases Finset.mem_union.mp hs12 with hs1 | hs2
    · exact absurd h0 (by have := (Finset.mem_filter.mp hs1).2; omega)
    · exact absurd h0 (by have := (Finset.mem_filter.mp hs2).2; omega)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have h1 := (Finset.mem_filter.mp hs1).2
    have h2 := (Finset.mem_filter.mp hs2).2
    omega
  have hc0 : S0.card = 1 := by decide
  have hc1 : S1.card = 5 := by decide
  have hc2 : S2.card = 10 := by decide
  have hsum_split (g : Finset (Fin 5) → ℝ) :
      (∑ s : Finset (Fin 5), if detSelected w5R s then g s else 0) =
        (∑ s ∈ S0, g s) + (∑ s ∈ S1, g s) + (∑ s ∈ S2, g s) := by
    rw [← Finset.sum_filter, hpart, Finset.sum_union hd0, Finset.sum_union hd12, add_assoc]
  constructor
  · unfold detMobiusRemainder
    rw [hsum_split]
    have h0 : ∑ s ∈ S0, mobiusSign s * (1 - c - mass w5R s) = 1 - c := by
      have : ∀ s ∈ S0, mobiusSign s * (1 - c - mass w5R s) = 1 - c := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w5R = fun _ : Fin 5 => (1 / 5 : ℝ) from rfl, mass_const_div, mobiusSign, hc]
        norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc0]; norm_num
    have h1 : ∑ s ∈ S1, mobiusSign s * (1 - c - mass w5R s) = 5 * (-(1 - c - 1 / 5)) := by
      have : ∀ s ∈ S1, mobiusSign s * (1 - c - mass w5R s) = -(1 - c - 1 / 5) := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w5R = fun _ : Fin 5 => (1 / 5 : ℝ) from rfl, mass_const_div, mobiusSign, hc]
        norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]; norm_num
    have h2 : ∑ s ∈ S2, mobiusSign s * (1 - c - mass w5R s) = 10 * (1 - c - 2 / 5) := by
      have : ∀ s ∈ S2, mobiusSign s * (1 - c - mass w5R s) = 1 - c - 2 / 5 := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w5R = fun _ : Fin 5 => (1 / 5 : ℝ) from rfl, mass_const_div, mobiusSign, hc]
        norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]; norm_num
    rw [h0, h1, h2]; ring
  · unfold detMassOnly
    rw [hsum_split]
    have h0 : ∑ s ∈ S0, f (mass w5R s) = f 0 := by
      have : ∀ s ∈ S0, f (mass w5R s) = f 0 := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w5R = fun _ : Fin 5 => (1 / 5 : ℝ) from rfl, mass_const_div, hc]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc0]; norm_num
    have h1 : ∑ s ∈ S1, f (mass w5R s) = 5 * f (1 / 5) := by
      have : ∀ s ∈ S1, f (mass w5R s) = f (1 / 5) := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w5R = fun _ : Fin 5 => (1 / 5 : ℝ) from rfl, mass_const_div, hc]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]; norm_num
    have h2 : ∑ s ∈ S2, f (mass w5R s) = 10 * f (2 / 5) := by
      have : ∀ s ∈ S2, f (mass w5R s) = f (2 / 5) := fun s hs => by
        have hc := (Finset.mem_filter.mp hs).2
        rw [show w5R = fun _ : Fin 5 => (1 / 5 : ℝ) from rfl, mass_const_div, hc]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]; norm_num
    rw [h0, h1, h2]

/-- Impossibility of a mass-only subset weight under deterministic tie-breaking on `Finset`/`ℝ`:
`{1}` fixes `f(0) = 1 - c`, `{x, 1-x}` fixes `f(x) = x + c - 1`, `{1/4}^4` forces `c = 1/2`,
and `{1/5}^5` forces `c = 3/5`. -/
theorem no_mass_only_det_selection :
    ¬ ∃ (c : ℝ) (f : ℝ → ℝ),
      ∀ (k : ℕ) (w : Fin (k + 1) → ℝ),
        (∀ i, 0 < w i) → (∑ i, w i = 1) →
        detMobiusRemainder w c = detMassOnly w f := by
  rintro ⟨c, f, h⟩
  have h1 := h 0 w1R (fun _ => by norm_num [w1R]) (by simp [w1R])
  have ⟨hl1, hr1⟩ := eval_det_w1 c f
  rw [hl1, hr1] at h1
  have hpair (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) : f x = x + c - 1 := by
    have hp := h 1 (w2R x)
      (fun i => by fin_cases i <;> simp [w2R] <;> linarith)
      (by simp [w2R, Fin.sum_univ_two])
    have ⟨hl2, hr2⟩ := eval_det_w2 c f hx0 hx1
    rw [hl2, hr2] at hp
    linarith
  have h4 := h 3 w4R (fun _ => by norm_num [w4R]) (by norm_num [w4R])
  have ⟨hl4, hr4⟩ := eval_det_w4 c f
  rw [hl4, hr4] at h4
  have h5 := h 4 w5R (fun _ => by norm_num [w5R]) (by norm_num [w5R])
  have ⟨hl5, hr5⟩ := eval_det_w5 c f
  rw [hl5, hr5] at h5
  have hq := hpair (1 / 4) (by norm_num) (by norm_num)
  have hh := hpair (1 / 2) (by norm_num) (by norm_num)
  have h15 := hpair (1 / 5) (by norm_num) (by norm_num)
  have h25 := hpair (2 / 5) (by norm_num) (by norm_num)
  linarith

end SubsetWeightBridge

end
end OddTwin.RepairedArithmeticCert
