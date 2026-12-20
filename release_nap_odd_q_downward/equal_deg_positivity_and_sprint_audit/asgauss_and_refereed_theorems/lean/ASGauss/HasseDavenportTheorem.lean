import ASGauss.HasseDavenportEuler

/-!
# Quadratic Hasse–Davenport Theorem — Completion (Author: nap)
Combines `sum_monic_fT`, `coeff_logDeriv_truncated`, and `trace_sq_eq_powSum` to prove:
  `∑ y : L, ψ₀ (Algebra.trace K L (y ^ 2)) = (-1)^(d - 1) * (quadGauss ψ₀)^d`
for ANY odd finite field `K` and ANY finite extension `L / K` of degree `d`.
-/

open scoped BigOperators Polynomial PowerSeries Classical IntermediateField
open Polynomial

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- Quadratic Hasse–Davenport Theorem over any odd finite field extension `L / K`. -/
theorem hasseDavenport_quad {L : Type*} [Field L] [Fintype L] [Algebra K L]
    {p : ℕ} [CharP K p] (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1) :
    ∑ y : L, ψ₀ (Algebra.trace K L (y ^ 2)) =
      (-1 : ℂ) ^ (Module.finrank K L - 1) * (quadGauss ψ₀) ^ (Module.finrank K L) := by
  set d := Module.finrank K L
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hLD := coeff_logDeriv_truncated (irrLe K d) (fun π => ψ₀ (powSum π 2))
    (fun π => π.natDegree) (fun π hπ => Nat.pos_of_ne_zero fun h0 =>
      (mem_irrLe.mp hπ).2.1.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero (mem_irrLe.mp hπ).1 h0 ▸ isUnit_one))
    (quadGauss ψ₀) d hd_pos (coeff_S_mul_PN hp hψ d)
  rw [← hLD]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : L => minpoly K y)
    (t := (irrLe K d).filter (fun π => π.natDegree ∣ d)) fun y _ => by
      have hi := Algebra.IsIntegral.isIntegral (R := K) y
      have hdvd : (minpoly K y).natDegree ∣ d := by
        have h := Module.finrank_mul_finrank K K⟮y⟯ L
        rw [IntermediateField.adjoin.finrank hi] at h; exact ⟨_, h.symm⟩
      exact Finset.mem_filter.mpr
        ⟨mem_irrLe.mpr ⟨minpoly.monic hi, minpoly.irreducible hi, Nat.le_of_dvd hd_pos hdvd⟩, hdvd⟩]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have ⟨hπin, _⟩ := Finset.mem_filter.mp hπ
  have ⟨hπm, hπirr, _⟩ := mem_irrLe.mp hπin
  have hval : ∀ y ∈ Finset.univ.filter (fun y : L => minpoly K y = π),
      ψ₀ (Algebra.trace K L (y ^ 2)) = ψ₀ (powSum π 2) ^ (d / π.natDegree) := fun y hy => by
    rw [trace_sq_eq_powSum, (Finset.mem_filter.mp hy).2, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  congr 1; exact_mod_cast (by
    have ⟨_, hdeg_dvd⟩ := Finset.mem_filter.mp hπ
    have hsplit : (π.map (algebraMap K L)).Splits := by
      have hcardL : Fintype.card L = Fintype.card K ^ d := Module.card_eq_pow_finrank (K := K) (V := L)
      have hq_dvd : π ∣ X ^ Fintype.card K ^ π.natDegree - X := by
        have : Fact (Irreducible π) := ⟨hπirr⟩
        let pbπ := AdjoinRoot.powerBasis hπm.ne_zero
        let _ : Fintype (AdjoinRoot π) := Fintype.ofEquiv _ pbπ.basis.equivFun.symm.toEquiv
        have hfr : Module.finrank K (AdjoinRoot π) = π.natDegree := pbπ.finrank
        have hcardE : Fintype.card (AdjoinRoot π) = Fintype.card K ^ π.natDegree := by
          rw [← hfr]; exact Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot π)
        have hroot : Polynomial.aeval (AdjoinRoot.root π) (X ^ Fintype.card K ^ π.natDegree - X : K[X]) = 0 := by
          simp [← hcardE, FiniteField.pow_card]
        exact (AdjoinRoot.mk_eq_zero).mp (by simpa [Polynomial.aeval_def, AdjoinRoot.mk_self] using hroot)
      have hd_dvd : (X ^ Fintype.card K ^ π.natDegree - X : K[X]) ∣ X ^ Fintype.card K ^ d - X := by
        rcases hdeg_dvd with ⟨k, hk⟩
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hk; omega
        rw [hk, pow_mul]
        set m := Fintype.card K ^ π.natDegree
        have hstep : ∀ r : ℕ, (X ^ m - X : K[X]) ∣ X ^ m ^ (r + 1) - X := fun r => by
          induction r with
          | zero => simp
          | succ r ih =>
            have h1 : (X ^ m - X : K[X]) ∣ (X ^ m : K[X]) ^ m ^ (r + 1) - X ^ m ^ (r + 1) :=
              sub_dvd_pow_sub_pow (X ^ m : K[X]) X (m ^ (r + 1))
            have hsum := dvd_add h1 ih
            have heq : (X ^ m : K[X]) ^ m ^ (r + 1) - X ^ m ^ (r + 1) + (X ^ m ^ (r + 1) - X) =
                X ^ m ^ (r + 2) - X := by
              rw [← pow_mul, show m * m ^ (r + 1) = m ^ (r + 2) by rw [← pow_succ']]; ring
            rwa [heq] at hsum
        simpa [show k - 1 + 1 = k by omega] using hstep (k - 1)
      have hXsplit : ((X ^ Fintype.card K ^ d - X : K[X]).map (algebraMap K L)).Splits := by
        rw [← hcardL]; simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
        have hlt : (X : L[X]).natDegree < (X ^ Fintype.card L : L[X]).natDegree := by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          exact Fintype.one_lt_card (α := L)
        rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
          Finset.card_val, Finset.card_univ, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_X_pow]
      exact hXsplit.of_dvd (by
        have := Polynomial.map_ne_zero (f := algebraMap K L) (show (X ^ Fintype.card K ^ d - X : K[X]) ≠ 0 by
          intro h0; have := congrArg (fun P : K[X] => P.coeff (Fintype.card K ^ d)) h0
          have hgt : 1 < Fintype.card K ^ d :=
            lt_of_lt_of_le (by have := Fintype.one_lt_card (α := K); exact this) (Nat.le_self_pow (by omega) _)
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, show 1 ≠ Fintype.card K ^ d by omega] at this)
        exact this) (Polynomial.map_dvd _ (hq_dvd.trans hd_dvd))
    have hfib : (Finset.univ.filter fun y : L => minpoly K y = π) = (π.aroots L).toFinset := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
        Polynomial.mem_aroots, hπm.ne_zero, ne_eq, not_false_eq_true]
      exact ⟨fun h => h ▸ minpoly.aeval K y, fun ha =>
        (minpoly.eq_of_irreducible_of_monic hπirr ha hπm).symm⟩
    have hsep : π.Separable := by
      have : Fact (Irreducible π) := ⟨hπirr⟩
      let _ : Fintype (AdjoinRoot π) :=
        Fintype.ofEquiv _ (AdjoinRoot.powerBasis hπm.ne_zero).basis.equivFun.symm.toEquiv
      have hmp : minpoly K (AdjoinRoot.root π) = π :=
        (minpoly.eq_of_irreducible_of_monic hπirr (by
          simp [Polynomial.aeval_def, AdjoinRoot.eval₂_root]) hπm).symm
      exact hmp ▸ Algebra.IsSeparable.isSeparable K (AdjoinRoot.root π)
    rw [hfib, Multiset.toFinset_card_of_nodup
        (Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap K L)).mpr hsep)),
      Polynomial.splits_iff_card_roots.mp hsplit, hπm.natDegree_map])

end

end ASGauss
