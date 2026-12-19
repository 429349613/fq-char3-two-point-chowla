module

public import OddTwin.Track2.SawinCoprimeMobius

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open OddTwin.SawinDivisorChart OddTwin.SawinGlobalKTally
open OddTwin.SawinLongMark OddTwin.SawinPackedMarkInput
open scoped BigOperators Classical

namespace OddTwin.SawinSignedConvolution

variable {F : Type*} [Field F] [Fintype F]

-- Same explicit correspondence as the previously checked private
-- swapDegreeDivisor in SawinCoprimeMobius; retain weights this time.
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


/-- Euler deconvolution with the **actual product weight** retained through
the global K exchange. It can depend on residue conditions and need not
be a constant averaging weight. -/
theorem weighted_coprime_chart (T : F[X]) (c : ℕ) (w : F[X] → ℝ) :
    (∑ C₀ : OddTwin.M F c, w C₀ *
        (if IsCoprime (C₀ : F[X]) T then (OddTwin.moebius F C₀ : ℝ) else 0)) =
      ∑ K : GlobalK T c, ∑ C : OddTwin.M F (c-K.1.natDegree),
        w (K.1*C.1) * (OddTwin.moebius F C : ℝ) := by
  classical
  let _ (Y : OddTwin.M F c) := restrictedMonicDivisorsFintype Y.2.1 T
  have hlocal (Y : OddTwin.M F c) :
      (if IsCoprime (Y : F[X]) T then (OddTwin.moebius F Y : ℝ) else 0) =
        ∑ K : RestrictedMonicDivisors (Y : F[X]) T, (UniqueFactorizationMonoid.moebius ((Y : F[X]) / K.1) : ℝ) := by
    have H := congrArg (fun x : ℤ => (x : ℝ)) (monic_euler_deconvolution Y.2.1 T)
    by_cases hc : IsCoprime (Y : F[X]) T
    · simpa [hc, OddTwin.moebius] using H.symm
    · simpa [hc] using H.symm
  simp_rw [hlocal, Finset.mul_sum]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  symm
  refine Fintype.sum_equiv (swapDegreeDivisor T c) _ _ ?_
  rintro ⟨K,C⟩
  change w (K.1*C.1) * (OddTwin.moebius F C : ℝ) =
    w (K.1*C.1) * (UniqueFactorizationMonoid.moebius ((K.1*C.1)/K.1) : ℝ)
  rw [mul_div_cancel_left₀ _ K.2.1.ne_zero]
  rfl

/-- Entire post-split actual Γ row with an arbitrary **product-only** weight.
There is no unit residue hypothesis: it is only needed after this equality
when identifying the specific short progression. -/
theorem weighted_signed_gamma_shell (T : F[X]) (c d : ℕ) (w : F[X] → ℝ) :
    (∑ J : OddTwin.M F d, ∑ C₀ : OddTwin.M F c, w (J.1*C₀.1) *
        (if IsCoprime C₀.1 T then (OddTwin.moebius F C₀ : ℝ) else 0)) =
      ∑ K : GlobalK T c, ∑ Y : OddTwin.M F (d+(c-K.1.natDegree)),
        w (K.1*Y.1) * gamma F d Y.1 := by
  classical
  have he (J : OddTwin.M F d) := weighted_coprime_chart T c (fun U => w (J.1*U))
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  rw [gamma_expand_pairs F _ d (by omega) (fun Y => w (K.1*Y))]
  rw [show d + (c-K.1.natDegree) - d = c-K.1.natDegree by omega, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro C _
  simp only [mul_comm, mul_left_comm]

omit [Fintype F] in
/-- Link W|E to the single polynomial AW-divisibility mask before any
weighted progression estimate. It uses exact slope-unit cancellation and
does not assert that nonunit classes have zero Γ mass. -/
theorem left_mask_as_product_modulus {A W E Y h : F[X]} (s : Fˣ) (hA : A ≠ 0)
    (hY : Polynomial.C (s : F)*A*E+h=Y) :
    W ∣ E ↔ A*W ∣ Y-h := by
  have h := congrArg (fun z : F[X] => z-h) hY
  rw [add_sub_cancel_right] at h
  rw [← h, show Polynomial.C (s : F)*A*E = A*(Polynomial.C (s : F)*E) by ring]
  rw [mul_dvd_mul_iff_left hA, (isUnit_C.mpr s.isUnit).dvd_mul_left]

#print axioms weighted_coprime_chart
#print axioms weighted_signed_gamma_shell
#print axioms left_mask_as_product_modulus

end OddTwin.SawinSignedConvolution
