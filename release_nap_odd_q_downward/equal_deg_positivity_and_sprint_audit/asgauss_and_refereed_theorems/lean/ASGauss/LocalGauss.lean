import ASGauss.MobiusCRT

/-!
# Local-Ring Gauss Sums over `K[X]/(π^e)` (Author: nap)
Proves exact evaluation of `∑_{x ∈ V_{e d}} f_x(π^e)` for monic irreducible `π` of degree `d`,
covering both `p ∣ e` (characteristic-`p` collapse to `q^{e d}`) and `p ∤ e`.
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace ASGauss

noncomputable section

/-- Exact local Gauss-sum factor at `π^e` (`d = deg π`). -/
def localFactor (K : Type*) [Field K] [Fintype K] (ψ₀ : AddChar K ℂ) (d e : ℕ) : ℂ :=
  if ringChar K ∣ e then (Fintype.card K : ℂ) ^ (e * d)
  else (Fintype.card K : ℂ) ^ ((e - 1) * d) * (quadChar (e : K)) ^ d *
    (-1 : ℂ) ^ (d - 1) * (quadGauss ψ₀) ^ d

variable {K : Type*} [Field K] [Fintype K]

/-- Exact local-ring Gauss sum over `K[X]/(π^e)` for monic irreducible `π` of degree `d`. -/
theorem local_ring_gauss_sum {p : ℕ} [CharP K p] (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    {π : K[X]} (hπm : π.Monic) (hπirr : Irreducible π) {e : ℕ} (he : 1 ≤ e) :
    ∑ v : Fin (e * π.natDegree) → K, fChar ψ₀ (polyOfVec v) (π ^ e) =
      localFactor K ψ₀ π.natDegree e := by
  set d := π.natDegree
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 =>
    hπirr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hπm h0 ▸ isUnit_one)
  unfold localFactor; rw [ringChar.eq K p]
  by_cases hpe : p ∣ e
  · rw [ite_eq_left hpe]; simp_rw [fChar_pow_char_eq_one ψ₀ _ hπm hpe]; simp
  · rw [ite_eq_right hpe]
    have hde : d + (e - 1) * d = e * d := by
      rw [show e = 1 + (e - 1) by omega]; simp [add_mul, one_mul]
    have hne_e : (e : K) ≠ 0 := fun h0 => hpe ((CharP.cast_eq_zero_iff K p e).mp h0)
    have hdeg_s : ∀ rq : (Fin d → K) × (Fin ((e - 1) * d) → K),
        ∀ k ≥ e * d, (polyOfVec rq.1 + π * polyOfVec rq.2).coeff k = 0 := fun rq k hk => by
      rw [coeff_add, coeff_polyOfVec, dite_eq_right (by nlinarith), zero_add]
      by_cases hq0 : polyOfVec rq.2 = 0; · simp [hq0]
      · have hpos2 : 0 < (e - 1) * d := by
          by_contra hz
          have h0 : e - 1 = 0 := (mul_eq_zero.mp (by omega : (e - 1) * d = 0)).resolve_right (by omega)
          exact hq0 (by simp [polyOfVec, h0])
        have hlt : (π * polyOfVec rq.2).natDegree < e * d := by
          calc (π * polyOfVec rq.2).natDegree ≤ d + (polyOfVec rq.2).natDegree :=
                Polynomial.natDegree_mul_le
            _ < d + (e - 1) * d := Nat.add_lt_add_left (natDegree_polyOfVec_lt hpos2 rq.2) d
            _ = e * d := hde
        exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)
    let ψ : (Fin d → K) × (Fin ((e - 1) * d) → K) → (Fin (e * d) → K) :=
      fun rq => vecOfPoly (e * d) (polyOfVec rq.1 + π * polyOfVec rq.2)
    have hinj : Function.Injective ψ := fun ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ heq => by
      have hp_eq : polyOfVec r₁ + π * polyOfVec q₁ = polyOfVec r₂ + π * polyOfVec q₂ := by
        calc polyOfVec r₁ + π * polyOfVec q₁
            = polyOfVec (ψ (r₁, q₁)) := (polyOfVec_vecOfPoly (hdeg_s (r₁, q₁))).symm
          _ = polyOfVec (ψ (r₂, q₂)) := congrArg polyOfVec heq
          _ = polyOfVec r₂ + π * polyOfVec q₂ := polyOfVec_vecOfPoly (hdeg_s (r₂, q₂))
      have hm := congrArg (· %ₘ π) hp_eq
      simp only [Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hπm, add_zero] at hm
      have hlt : ∀ r : Fin d → K, (polyOfVec r).degree < π.degree := fun r => by
        rw [Polynomial.degree_eq_natDegree hπm.ne_zero]
        by_cases h0 : polyOfVec r = 0; · simp [h0]
        · rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast natDegree_polyOfVec_lt hd_pos r
      rw [(Polynomial.modByMonic_eq_self_iff hπm).mpr (hlt r₁),
        (Polynomial.modByMonic_eq_self_iff hπm).mpr (hlt r₂)] at hm
      have hr : r₁ = r₂ := by
        ext i; have := congrArg (fun P : K[X] => P.coeff i.val) hm
        simpa [coeff_polyOfVec, i.isLt] using this
      subst hr
      have hq := mul_left_cancel₀ hπm.ne_zero (add_left_cancel hp_eq)
      exact Prod.ext rfl (by
        ext i; have := congrArg (fun P : K[X] => P.coeff i.val) hq
        simpa [coeff_polyOfVec, i.isLt] using this)
    let eb := Equiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, by
      simp [← pow_add, hde]⟩)
    rw [← eb.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (r : Fin d → K) (q : Fin ((e - 1) * d) → K),
        fChar ψ₀ (polyOfVec (eb (r, q))) (π ^ e) =
          (twistAddChar ψ₀ (e : K)) (polyTr π (polyOfVec r ^ 2)) := fun r q => by
      simp only [fChar, show polyOfVec (eb (r, q)) = polyOfVec r + π * polyOfVec q from
        polyOfVec_vecOfPoly (hdeg_s (r, q)), polyTr_pow hπm e, twistAddChar, AddChar.mulShift_apply]
      congr 2; apply polyTr_eq_polyTr_of_dvd_mod hπm
      rw [show (polyOfVec r + π * polyOfVec q) ^ 2 =
          polyOfVec r ^ 2 + π * (2 * polyOfVec r * polyOfVec q + π * polyOfVec q ^ 2) by ring,
        Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hπm, add_zero]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    rw [mul_assoc, mul_assoc]; congr 1
    have : Fact (Irreducible π) := ⟨hπirr⟩
    let _ : Fintype (AdjoinRoot π) :=
      Fintype.ofEquiv _ (AdjoinRoot.powerBasis hπm.ne_zero).basis.equivFun.symm.toEquiv
    have hfr : Module.finrank K (AdjoinRoot π) = d := (AdjoinRoot.powerBasis hπm.ne_zero).finrank
    have hHD := hasseDavenport_quad (K := K) (L := AdjoinRoot π) hp (twistAddChar_ne_one hψ hne_e)
    rw [hfr, quadGauss_twist hp hψ hne_e, mul_pow] at hHD
    rw [← show ∑ y : AdjoinRoot π, (twistAddChar ψ₀ (e : K)) (Algebra.trace K (AdjoinRoot π) (y ^ 2)) =
        (quadChar (e : K)) ^ d * ((-1 : ℂ) ^ (d - 1) * (quadGauss ψ₀) ^ d) by linear_combination hHD]
    let eR := Equiv.ofBijective (fun r : Fin d → K => AdjoinRoot.mk π (polyOfVec r)) (by
      have hi : Function.Injective (fun r : Fin d → K => AdjoinRoot.mk π (polyOfVec r)) := by
        intro r₁ r₂ h
        have hdvd := AdjoinRoot.mk_eq_zero.mp (by simpa [map_sub, sub_eq_zero] using h)
        have h0 : polyOfVec r₁ - polyOfVec r₂ = 0 := by
          by_contra hne
          have hle := Polynomial.natDegree_le_of_dvd hdvd hne
          rw [polyOfVec_sub] at hle
          exact absurd hle (not_le_of_gt (natDegree_polyOfVec_lt hd_pos (r₁ - r₂)))
        ext i; have := congrArg (fun P : K[X] => P.coeff i.val) (sub_eq_zero.mp h0)
        simpa [coeff_polyOfVec, i.isLt] using this
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, by
        simp [Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot π), hfr]⟩)
    rw [← eR.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (twistAddChar ψ₀ (e : K)) (polyTr π (polyOfVec r ^ 2)) =
      (twistAddChar ψ₀ (e : K)) (Algebra.trace K (AdjoinRoot π) (AdjoinRoot.mk π (polyOfVec r) ^ 2))
    rw [← map_pow, polyTr_eq_trace_adjoinRoot hπm hπirr]

end

end ASGauss
