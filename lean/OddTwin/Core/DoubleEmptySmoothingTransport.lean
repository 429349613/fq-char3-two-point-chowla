module

public import OddTwin.Core.CartierWronskian
import all OddTwin.Core.CartierWronskian

/-! Exact transport along a common smoothing denominator in the
unmarked two-copy row. The short bottom anchor and the top-digit
anchor are separate constraints. -/

@[expose] public section

open Polynomial OddTwin.CartierWronskian

namespace OddTwin.DoubleEmptySmoothingTransport

variable {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] in
theorem wronskian_mul_pth (D B C : F[X]) :
    wronskian D (B ^ p * C) = B ^ p * wronskian D C := by
  have hderiv : (B ^ p).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F p, C_0, zero_mul, zero_mul]
  simp only [wronskian, derivative_mul, hderiv, zero_mul, zero_add]
  ring

theorem wronskian_add (D B C : F[X]) :
    wronskian D (B + C) = wronskian D B + wronskian D C := by
  simp only [wronskian, derivative_add]
  ring

theorem wronskian_sub (D B C : F[X]) :
    wronskian D (B - C) = wronskian D B - wronskian D C := by
  simp only [wronskian, derivative_sub]
  ring

omit [Fact p.Prime] in
theorem wronskian_D_shift (D C z : F[X]) :
    wronskian D (C + D * z ^ p) = wronskian D C := by
  rw [wronskian_add, mul_comm D, wronskian_mul_pth p]
  simp only [wronskian]
  ring

/-- The normalized polynomial exists and has bottom residue H. -/
theorem rendezvous_exists (U H b_i b_k b_l M : F[X])
    (hU : M * (b_i - b_l) ^ p ∣ U + b_k ^ p * H)
    (hr : M * (b_i - b_l) ∣ b_l - b_k) :
    ∃ S : F[X], (b_i - b_l) ^ p * S = U + b_i ^ p * H ∧ M ∣ S - H := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨r, hr⟩ := hr
  have hb : b_i - b_k = (b_i - b_l) * (1 + M * r) := by
    calc
      b_i - b_k = b_i - b_l + (b_l - b_k) := by ring
      _ = _ := by rw [hr]; ring
  have hpow : (b_i - b_k) ^ p = b_i ^ p - b_k ^ p :=
    sub_pow_char _ _
  have hdif : (1 + M * r) ^ p = 1 + (M * r) ^ p := by rw [add_pow_char, one_pow]
  have hp : M ∣ (M * r) ^ p := dvd_trans (dvd_mul_right M r) (dvd_pow_self _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨k, hk⟩ := hp
  refine ⟨H + M * (u + k * H), ?_, ?_⟩
  · calc
      (b_i - b_l) ^ p * (H + M * (u + k * H)) =
          M * (b_i - b_l) ^ p * u + ((b_i - b_l) ^ p * (1 + M * k)) * H := by ring
      _ = (U + b_k ^ p * H) + (b_i - b_k) ^ p * H := by rw [← hu, hb, mul_pow, hdif, hk]
      _ = _ := by rw [hpow]; ring
  · exact ⟨u + k * H, by ring⟩

/-- Both literal Wronskians result from one choice of denominator and
a common shift, without choosing two independent smoothing denominators. -/
theorem actual_two_copy_transport (U H D S z b_i b_l : F[X])
    (hS : (b_i - b_l) ^ p * S = U + b_i ^ p * H) :
    (b_i - b_l) ^ p * wronskian D (S + D * z ^ p) =
        wronskian D (U + b_i ^ p * H) ∧
    (b_i - b_l) ^ p * wronskian D (H - (S + D * z ^ p)) =
        -wronskian D (U + b_l ^ p * H) := by
  constructor
  · rw [wronskian_D_shift p, ← wronskian_mul_pth p, hS]
  · have he : (b_i - b_l) ^ p * (H - S) = -(U + b_l ^ p * H) := by
      rw [mul_sub, hS, sub_pow_char _ _]
      ring
    rw [wronskian_sub, wronskian_D_shift p, ← wronskian_sub,
      ← wronskian_mul_pth p, he]
    simp only [wronskian, derivative_neg]
    ring

omit [Fact p.Prime] [CharP F p] in
/-- The normalized shift cannot modify any prescribed top digit if the
original numerator lies below the corresponding shifted degree. -/
theorem normalized_degree {N : ℕ} (U H S b_i b_l : F[X]) (hgap : b_i ≠ b_l)
    (hS : (b_i - b_l) ^ p * S = U + b_i ^ p * H)
    (hU : U.degree < (N + p * (b_i - b_l).natDegree : ℕ))
    (hH : (b_i ^ p * H).degree < (N + p * (b_i - b_l).natDegree : ℕ)) :
    S.degree < N := by
  by_cases h : S = 0
  · simp [h]
  have hB : b_i - b_l ≠ 0 := sub_ne_zero.mpr hgap
  have hprod : (b_i - b_l) ^ p * S ≠ 0 := mul_ne_zero (pow_ne_zero p hB) h
  have hsum : (U + b_i ^ p * H).degree < (N + p * (b_i - b_l).natDegree : ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨hU, hH⟩)
  rw [← hS, ← natDegree_lt_iff_degree_lt hprod, natDegree_mul (pow_ne_zero p hB) h,
    natDegree_pow] at hsum
  exact (natDegree_lt_iff_degree_lt h).mp (by omega)

omit [Fact p.Prime] [CharP F p] in
/-- Distinct bottom and top targets: the auxiliary powered denominator
must supply P₀ - H at the bottom but P₀ itself at the top. -/
theorem anchor_top_bottom {N : ℕ} (S D z H P₀ M : F[X]) (hS : S.degree < N)
    (hbot : M ∣ S - H) (hD : M ∣ D * z ^ p - (P₀ - H)) :
    M ∣ S + D * z ^ p - P₀ ∧
      ∀ k ≥ N, (S + D * z ^ p).coeff k = (D * z ^ p).coeff k := by
  constructor
  · have he : S + D * z ^ p - P₀ = (S - H) + (D * z ^ p - (P₀ - H)) := by ring
    rw [he]
    exact dvd_add hbot hD
  · intro k hk
    have hzero : S.coeff k = 0 := coeff_eq_zero_of_degree_lt (hS.trans_le (by exact_mod_cast hk))
    rw [coeff_add, hzero, zero_add]

omit [Fact p.Prime] [CharP F p] in
/-- The pair gap stays fixed in all subsequent increments. The
additional fixed top-window factor therefore persists for the entire
suffix, not just at the next constructed candidate. -/
theorem suffix_gap_dvd (b : ℕ → F[X]) (pref : F[X]) (i l k : ℕ) (hlk : l ≤ k)
    (hstep : ∀ j, l ≤ j → j < k → pref * (b i - b l) ∣ b (j + 1) - b j) :
    pref * (b i - b l) ∣ b k - b l := by
  have h (j : ℕ) (hlj : l ≤ j) :
      j ≤ k → pref * (b i - b l) ∣ b j - b l := by
    induction j, hlj using Nat.le_induction with
    | base => intro _; rw [sub_self]; exact dvd_zero _
    | succ j hlj ih =>
      intro hj
      have heq : b (j + 1) - b l = (b (j + 1) - b j) + (b j - b l) := by ring
      rw [heq]
      exact dvd_add (hstep j hlj (by omega)) (ih (by omega))
  exact h k hlk le_rfl

/-- Formal transport from the paper's one common L power ideal to a
specified pair divisor; the CRT modulus includes the independent bottom
anchor and the fixed top-window factor in the gaps. -/
theorem common_modulus_rendezvous (U H b_i b_k b_l M L T₀ : F[X])
    (hU : M * L ^ p ∣ U + b_k ^ p * H) (hgap : b_i - b_l ∣ L)
    (hr : T₀ * M * (b_i - b_l) ∣ b_l - b_k) :
    ∃ S : F[X], (b_i - b_l) ^ p * S = U + b_i ^ p * H ∧ M ∣ S - H := by
  have hM : M * (b_i - b_l) ^ p ∣ M * L ^ p :=
    mul_dvd_mul_left M (pow_dvd_pow_of_dvd hgap p)
  have hj : M * (b_i - b_l) ∣ T₀ * M * (b_i - b_l) := by
    exact ⟨T₀, by ring⟩
  exact rendezvous_exists p U H b_i b_k b_l M (hM.trans hU) (hj.trans hr)

omit [Fact p.Prime] [CharP F p] in
/-- Matching the source's printed bottom target at a prescribed top digit
actually misses that digit whenever H has a nonzero coefficient there. -/
theorem printed_top_anchor_misses {N k : ℕ} (S Paux H P₀ : F[X]) (hS : S.degree < N)
    (hk : N ≤ k) (haux : Paux.coeff k = (P₀ - H).coeff k) (hH : H.coeff k ≠ 0) :
    (S + Paux).coeff k ≠ P₀.coeff k := by
  intro he
  have hzero : S.coeff k = 0 := coeff_eq_zero_of_degree_lt (hS.trans_le (by exact_mod_cast hk))
  rw [coeff_add, hzero, zero_add, haux, coeff_sub] at he
  exact hH (by linear_combination -he)

section Leading
omit [Fact p.Prime] [CharP F p]

/-- The top Wronskian coefficient, using two declared degree bounds.
This distinguishes the same-degree input from the adjacent-degree
construction when the two integer degree bounds agree in the field. -/
theorem top_wronskian_coeff (D U : F[X]) (d c : ℕ)
    (hd : D.natDegree ≤ d + 1) (hc : U.natDegree ≤ c + 1) :
    (wronskian D U).coeff (d + c + 1) =
      (((c + 1 : ℕ) : F) - ((d + 1 : ℕ) : F)) * D.coeff (d + 1) * U.coeff (c + 1) := by
  have hDd : D.derivative.natDegree ≤ d := (natDegree_derivative_le _).trans (by omega)
  have hUd : U.derivative.natDegree ≤ c := (natDegree_derivative_le _).trans (by omega)
  rw [wronskian, coeff_sub]
  rw [show d + c + 1 = (d + 1) + c by omega, coeff_mul_add_eq_of_natDegree_le hd hUd]
  rw [show (d + 1) + c = d + (c + 1) by omega, coeff_mul_add_eq_of_natDegree_le hDd hc]
  rw [coeff_derivative, coeff_derivative]
  push_cast
  ring

theorem top_wronskian_coeff_zero_same_residue (D U : F[X]) (d c : ℕ)
    (hd : D.natDegree ≤ d + 1) (hc : U.natDegree ≤ c + 1)
    (hdeg : ((c + 1 : ℕ) : F) = ((d + 1 : ℕ) : F)) :
    (wronskian D U).coeff (d + c + 1) = 0 := by
  rw [top_wronskian_coeff D U d c hd hc, hdeg, sub_self, zero_mul, zero_mul]

theorem wronskian_degree_drop_same_residue (D U : F[X]) (d c : ℕ)
    (hd : D.natDegree ≤ d + 1) (hc : U.natDegree ≤ c + 1)
    (hdeg : ((c + 1 : ℕ) : F) = ((d + 1 : ℕ) : F)) :
    (wronskian D U).degree < ↑(d + c + 1 : ℕ) := by
  have hDd : D.derivative.natDegree ≤ d := (natDegree_derivative_le _).trans (by omega)
  have hUd : U.derivative.natDegree ≤ c := (natDegree_derivative_le _).trans (by omega)
  have hD : (D * U.derivative).natDegree ≤ d + c + 1 :=
    natDegree_mul_le.trans (by omega)
  have hU : (D.derivative * U).natDegree ≤ d + c + 1 :=
    natDegree_mul_le.trans (by omega)
  have hW : (wronskian D U).natDegree ≤ d + c + 1 := by
    rw [wronskian]
    exact (natDegree_sub_le _ _).trans (max_le hD hU)
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  have hm' : d + c + 1 ≤ m := by exact_mod_cast hm
  rcases hm'.eq_or_lt with he | hlt
  · rw [← he]
    exact top_wronskian_coeff_zero_same_residue D U d c hd hc hdeg
  · exact coeff_eq_zero_of_natDegree_lt (hW.trans_lt hlt)

end Leading

end OddTwin.DoubleEmptySmoothingTransport
