import ASGauss.GaussSumBasic
import ASGauss.ResInf
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Newton `s₂` Identity & `S_m(f_T) = 0` for `m ≥ 2` (Author: nap)
Proves `powSum F 2 = a₁² - 2 a₂` (even when `p ∣ deg F`!) and
`∑ F ∈ M_m, ψ₀(s₂(F)) = if m = 0 then 1 else if m = 1 then quadGauss ψ₀ else 0`.
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

/-- Newton's identity `s₂(F) = a₁² - 2 a₂` for monic `F` of degree `m ≥ 2` (even when `p ∣ m`). -/
lemma powSum_two_eq {F : K[X]} (hF : F.Monic) (hm : 2 ≤ F.natDegree) :
    powSum F 2 = F.coeff (F.natDegree - 1) ^ 2 - 2 * F.coeff (F.natDegree - 2) := by
  set m := F.natDegree
  set a₁ := F.coeff (m - 1)
  set G : K[X] := X ^ 2 * F.derivative - C (m : K) * X * F + C a₁ * F
  have hmod : (X ^ 2 * F.derivative) %ₘ F = G %ₘ F :=
    Polynomial.modByMonic_eq_of_dvd_sub hF ⟨C (m : K) * X - C a₁, by simp only [G]; ring⟩
  have hXF : ∀ k : ℕ, (X * F).coeff k = if 1 ≤ k then F.coeff (k - 1) else 0 := fun k => by
    simpa [pow_one] using Polynomial.coeff_X_pow_mul' F 1 k
  have htop : ∀ k, m ≤ k → G.coeff k = 0 := by
    intro k hk
    simp only [G, coeff_add, coeff_sub, coeff_C_mul, Polynomial.coeff_X_pow_mul', mul_assoc, hXF]
    have h2k : 2 ≤ k := by omega
    have h1k : 1 ≤ k := by omega
    simp only [h2k, h1k, ↓reduceIte, Polynomial.coeff_derivative]
    by_cases hk0 : k = m
    · subst hk0
      rw [show m - 2 + 1 = m - 1 by omega, hF.coeff_natDegree,
        show ((m - 2 : ℕ) : K) + 1 = (m : K) - 1 by
          rw [← Nat.cast_one, ← Nat.cast_add, show m - 2 + 1 = m - 1 by omega,
            Nat.cast_sub (by omega : 1 ≤ m)]]
      · simp [a₁]; ring
    · by_cases hk1 : k = m + 1
      · subst hk1
        rw [show m + 1 - 2 = m - 1 by omega, show m - 1 + 1 = m by omega,
          show m + 1 - 1 = m by omega, hF.coeff_natDegree,
          coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < m + 1),
          show ((m - 1 : ℕ) : K) + 1 = (m : K) by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k - 2 + 1),
          coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k - 1),
          coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k)]; ring
  have hGlt : G.degree < F.degree := by
    rw [Polynomial.degree_eq_natDegree hF.ne_zero]
    by_cases hG0 : G = 0
    · simp [hG0]
    · rw [Polynomial.degree_eq_natDegree hG0]
      exact_mod_cast lt_of_not_ge fun hge =>
        Polynomial.leadingCoeff_ne_zero.mpr hG0 (htop G.natDegree hge)
  unfold powSum polyTr resInf
  rw [ite_eq_right (by omega : F.natDegree ≠ 0), hmod, (Polynomial.modByMonic_eq_self_iff hF).mpr hGlt]
  change G.coeff (m - 1) = a₁ ^ 2 - 2 * F.coeff (m - 2)
  simp only [G, coeff_add, coeff_sub, coeff_C_mul, Polynomial.coeff_X_pow_mul', mul_assoc, hXF,
    show 1 ≤ m - 1 by omega, ↓reduceIte, show m - 1 - 1 = m - 2 by omega]
  by_cases hm2 : m = 2
  · simp [a₁, hm2]; ring
  · simp only [show 2 ≤ m - 1 by omega, ↓reduceIte, Polynomial.coeff_derivative,
      show m - 1 - 2 + 1 = m - 2 by omega,
      show ((m - 1 - 2 : ℕ) : K) + 1 = (m : K) - 2 by
        rw [Nat.sub_sub, show 1 + 2 = 3 by norm_num, Nat.cast_sub (by omega : 3 ≤ m)]
        push_cast; ring]
    simp only [a₁]; ring

lemma monic_X_pow_add_polyOfVec {m : ℕ} (v : Fin m → K) : (X ^ m + polyOfVec v).Monic := by
  by_cases hm : m = 0; · subst hm; simp [polyOfVec]
  · refine (Polynomial.monic_X_pow m).add_of_left ?_
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow m).ne_zero, natDegree_X_pow]
    by_cases hv : polyOfVec v = 0; · simp [hv]
    · rw [Polynomial.degree_eq_natDegree hv]; exact_mod_cast natDegree_polyOfVec_lt (by omega) v
lemma natDegree_X_pow_add_polyOfVec {m : ℕ} (v : Fin m → K) : (X ^ m + polyOfVec v).natDegree = m := by
  by_cases hm : m = 0; · subst hm; simp [polyOfVec]
  · have hlt : (polyOfVec v).degree < (X ^ m : K[X]).degree := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow m).ne_zero, natDegree_X_pow]
      by_cases hv : polyOfVec v = 0; · simp [hv]
      · rw [Polynomial.degree_eq_natDegree hv]; exact_mod_cast natDegree_polyOfVec_lt (by omega) v
    have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_eq_natDegree (monic_X_pow_add_polyOfVec v).ne_zero,
      Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow m).ne_zero, natDegree_X_pow] at hdeg
    exact_mod_cast hdeg

/-- Finset of all monic polynomials of exact degree `m` over `K`. -/
def monicsFinset [Fintype K] (m : ℕ) : Finset K[X] :=
  Finset.univ.image fun v : Fin m → K => X ^ m + polyOfVec v

lemma mem_monicsFinset [Fintype K] {m : ℕ} {F : K[X]} :
    F ∈ monicsFinset (K := K) m ↔ IsMonicDeg m F := by
  constructor
  · intro h; rcases Finset.mem_image.mp h with ⟨v, _, rfl⟩
    exact ⟨monic_X_pow_add_polyOfVec v, natDegree_X_pow_add_polyOfVec v⟩
  · rintro ⟨hmon, hdeg⟩
    refine Finset.mem_image.mpr ⟨vecOfPoly m (F - X ^ m), Finset.mem_univ _, ?_⟩
    rw [polyOfVec_vecOfPoly]
    · ring
    · intro k hk
      rw [coeff_sub, coeff_X_pow]
      by_cases hkm : k = m
      · subst hkm; simp [hdeg ▸ hmon.coeff_natDegree]
      · simp [hkm, coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k)]

lemma monicVec_injective {m : ℕ} :
    Function.Injective (fun v : Fin m → K => X ^ m + polyOfVec v) := by
  intro u v huv
  ext i
  have := congrArg (fun P : K[X] => P.coeff i.val) huv
  simpa [coeff_add, coeff_X_pow, show i.val ≠ m by omega, coeff_polyOfVec, i.isLt] using this

/-- Sum of `ψ₀(s₂(F))` over all monic polynomials `F` of degree `m`: `1, g, 0, 0, ...`. -/
theorem sum_monic_fT [Fintype K] {p : ℕ} [CharP K p] (hp : p ≠ 2)
    {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) (m : ℕ) :
    ∑ F ∈ monicsFinset (K := K) m, ψ₀ (powSum F 2) =
      if m = 0 then 1 else if m = 1 then quadGauss ψ₀ else 0 := by
  rw [monicsFinset, Finset.sum_image (fun _ _ _ _ h => monicVec_injective h)]
  by_cases hm0 : m = 0
  · subst hm0; simp [polyOfVec, powSum, polyTr_one]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [one_ne_zero, ↓reduceIte]
    have heq : ∀ v : Fin 1 → K, X ^ 1 + polyOfVec v = X - C (-v 0) := fun v => by simp [polyOfVec]
    simp_rw [heq, powSum, polyTr_linear, eval_pow, eval_X, neg_sq]
    exact (Equiv.funUnique (Fin 1) K).sum_comp (fun a => ψ₀ (a ^ 2))
  · have hm2 : 2 ≤ m := by omega
    simp only [hm0, hm1, ↓reduceIte]
    let idx : Fin m := ⟨m - 2, by omega⟩
    let i1 : {i : Fin m // i ≠ idx} :=
      ⟨⟨m - 1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega⟩
    let e : (Fin m → K) ≃ ({i : Fin m // i ≠ idx} → K) × K :=
      { toFun := fun v => (fun i => v i.val, v idx)
        invFun := fun q i => if h : i = idx then q.2 else q.1 ⟨i, h⟩
        left_inv := fun v => by ext i; by_cases h : i = idx <;> simp [h]
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by simp [i.property]) (by simp) }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hterm : ∀ a : K, ψ₀ (powSum (X ^ m + polyOfVec (e.symm (r, a))) 2) =
        ψ₀ (r i1 ^ 2) * ψ₀ ((-2 : K) * a) := fun a => by
      rw [powSum_two_eq (monic_X_pow_add_polyOfVec _) (by rw [natDegree_X_pow_add_polyOfVec]; exact hm2),
        natDegree_X_pow_add_polyOfVec]
      simp [coeff_X_pow, show m - 1 ≠ m by omega, show m - 2 ≠ m by omega,
        coeff_polyOfVec, show m - 1 < m by omega, show m - 2 < m by omega,
        e, idx, i1, show (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨m - 2, by omega⟩ by
          intro h; have := congrArg Fin.val h; dsimp at this; omega,
        sub_eq_add_neg, AddChar.map_add_eq_mul]
    have hsum0 := sum_addChar_mul hψ (-2 : K)
    rw [ite_eq_right (neg_ne_zero.mpr (two_ne_zero_of_odd hp))] at hsum0
    simp_rw [hterm, ← Finset.mul_sum, hsum0, mul_zero]

end

end ASGauss
