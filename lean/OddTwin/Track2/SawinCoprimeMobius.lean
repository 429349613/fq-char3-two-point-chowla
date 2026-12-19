module

public import OddTwin.Track2.SawinMobiusDegree
public import OddTwin.Track2.SawinCoprimeMainFactor
public import OddTwin.Track2.SawinGlobalKTally

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open OddTwin.SawinDivisorChart OddTwin.SawinMobiusDegree OddTwin.SawinCoprimeMainFactor
open OddTwin.SawinGlobalKTally
open scoped BigOperators Classical

namespace OddTwin.SawinCoprimeMobius

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private noncomputable def swapDegreeDivisor (T : F[X]) (n : ℕ) :
    (Σ K : GlobalK T n, OddTwin.M F (n - K.1.natDegree)) ≃
      (Σ Y : OddTwin.M F n, RestrictedMonicDivisors (Y : F[X]) T) := by
  let map : (Σ K : GlobalK T n, OddTwin.M F (n - K.1.natDegree)) →
      (Σ Y : OddTwin.M F n, RestrictedMonicDivisors (Y : F[X]) T) :=
    fun KC => by
      obtain ⟨K, C⟩ := KC
      refine ⟨⟨K.1 * C.1, K.2.1.mul C.2.1, ?_⟩,
        ⟨K.1, K.2.1, dvd_mul_right _ _, K.2.2.2⟩⟩
      rw [K.2.1.natDegree_mul C.2.1, C.2.2, Nat.add_sub_of_le K.2.2.1]
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · rintro ⟨K,C⟩ ⟨K',C'⟩ h
    have hK : K = K' := Subtype.ext
      (congrArg (fun u : Σ Y : OddTwin.M F n, RestrictedMonicDivisors (Y : F[X]) T =>
        u.2.1) h)
    subst K'
    have hC : C = C' := Subtype.ext (mul_left_cancel₀ K.2.1.ne_zero
      (congrArg (fun u : Σ Y : OddTwin.M F n, RestrictedMonicDivisors (Y : F[X]) T =>
        u.1.1) h))
    subst C'
    rfl
  · rintro ⟨Y,K⟩
    obtain ⟨C,hYC⟩ := K.2.2.1
    let KK : GlobalK T n := ⟨K.1, K.2.1,
      (natDegree_le_of_dvd K.2.2.1 Y.2.1.ne_zero).trans Y.2.2.le, K.2.2.2⟩
    have hCm : C.Monic := K.2.1.of_mul_monic_left (hYC ▸ Y.2.1)
    have hCd : C.natDegree = n - K.1.natDegree := by
      have hd := congrArg natDegree hYC
      rw [Y.2.2, K.2.1.natDegree_mul hCm] at hd
      omega
    refine ⟨⟨KK, ⟨C, hCm, hCd⟩⟩, ?_⟩
    apply Sigma.ext
    · exact Subtype.ext hYC.symm
    · exact (Subtype.heq_iff_coe_eq (by intro A; rw [hYC])).mpr rfl

/-- Summing the polynomial Euler deconvolution at fixed degree and swapping
the two monic factors. Thus the main term in the Acta reduction is controlled
by the already verified global smooth monic count. -/
theorem coprimeMoebiusSum_eq_global_chart (T : F[X]) (n : ℕ) :
    coprimeMoebiusSum F n T = ∑ K : GlobalK T n, mobiusDegree (F := F) (n - K.1.natDegree) := by
  classical
  let _ (Y : OddTwin.M F n) := restrictedMonicDivisorsFintype Y.2.1 T
  unfold coprimeMoebiusSum
  have hlocal (Y : OddTwin.M F n) :
      (if IsCoprime (Y : F[X]) T then (OddTwin.moebius F Y : ℝ) else 0) =
        ∑ K : RestrictedMonicDivisors (Y : F[X]) T, (UniqueFactorizationMonoid.moebius ((Y : F[X]) / K.1) : ℝ) := by
    have H := congrArg (fun x : ℤ => (x : ℝ)) (monic_euler_deconvolution Y.2.1 T)
    by_cases hc : IsCoprime (Y : F[X]) T
    · simpa [hc, OddTwin.moebius] using H.symm
    · simpa [hc] using H.symm
  simp_rw [hlocal]
  rw [← Fintype.sum_sigma']
  unfold mobiusDegree
  rw [← Fintype.sum_sigma']
  let E := swapDegreeDivisor T n
  symm
  refine Fintype.sum_equiv E _ _ ?_
  intro KC
  obtain ⟨K,C⟩ := KC
  change (OddTwin.moebius F C : ℝ) = (UniqueFactorizationMonoid.moebius ((K.1 * (C : F[X])) / K.1) : ℝ)
  rw [mul_div_cancel_left₀ _ K.2.1.ne_zero]
  rfl

/-- Uniform subexponential coprime Möbius sum. Unlike the short-mark Acta
estimate, this one-variable signed mean needs no new geometric theorem. -/
theorem coprimeMoebiusSum_subexp (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n k : ℕ) (T : F[X]), T.Monic → k ≤ n → T.natDegree ≤ n →
      |coprimeMoebiusSum F k T| ≤ B * (Fintype.card F : ℝ) ^ (ε * (n : ℝ)) := by
  obtain ⟨B, hB, H⟩ := global_K_card_le_subexponential (F := F) ε hε
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  refine ⟨B * q, mul_pos hB hq0, ?_⟩
  intro n k T hT hk hTn
  rw [coprimeMoebiusSum_eq_global_chart T k]
  have hpoint (d : ℕ) : |mobiusDegree (F := F) d| ≤ q := by
    rw [mobiusDegree_eq]
    split_ifs
    · rw [abs_one]
      exact hq.le
    · rw [abs_neg, abs_of_nonneg hq0.le]
    · rw [abs_zero]
      exact hq0.le
  have hinj : Function.Injective (fun J : GlobalK T k =>
    (⟨J.1, J.2.1, J.2.2.1.trans hk, J.2.2.2⟩ : GlobalK T n)) :=
    fun J K h => Subtype.ext (congrArg (fun L : GlobalK T n => L.1) h)
  have hcard : (Fintype.card (GlobalK T k) : ℝ) ≤ Fintype.card (GlobalK T n) := by
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  calc
    _ ≤ ∑ K : GlobalK T k, |mobiusDegree (F := F) (k - K.1.natDegree)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _K : GlobalK T k, q := Finset.sum_le_sum fun K _ => hpoint _
    _ = (Fintype.card (GlobalK T k) : ℝ) * q := by simp [nsmul_eq_mul]
    _ ≤ (Fintype.card (GlobalK T n) : ℝ) * q := mul_le_mul_of_nonneg_right hcard hq0.le
    _ ≤ (B * q ^ (ε * (n : ℝ))) * q := mul_le_mul_of_nonneg_right (H n T hT hTn) hq0.le
    _ = _ := by ring

#print axioms coprimeMoebiusSum_eq_global_chart
#print axioms coprimeMoebiusSum_subexp

end OddTwin.SawinCoprimeMobius
