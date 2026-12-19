module

public import OddTwin.Track2.SawinSignedMaskSplit

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open OddTwin.SawinDivisorChart OddTwin.SawinSignedMaskSplit
open scoped BigOperators Classical

namespace OddTwin.SawinSignedSplitSum

variable {F : Type*} [Field F]

/-- Summing over all monic split factors genuinely recovers the original
signed T-mask. The canonical gcd is selected by proof, not by restricting
the advertised divisor index or assuming squarefreeness of C. -/
theorem signed_sum_over_split_divisors (T J C : F[X]) (hT : T.Monic) (hTs : Squarefree T) :
    letI _ := restrictedMonicDivisorsFintype hT T
    (∑ D : RestrictedMonicDivisors T T,
      if D.1 ∣ C ∧ T/D.1 ∣ J ∧ IsCoprime (C/D.1) T then
        UniqueFactorizationMonoid.moebius D.1 * UniqueFactorizationMonoid.moebius (C/D.1)
      else 0) =
      if T ∣ J*C then UniqueFactorizationMonoid.moebius C else 0 := by
  classical
  let _ := restrictedMonicDivisorsFintype hT T
  let G := gcd C T
  have hGT : G ∣ T := gcd_dvd_right C T
  have hGC : G ∣ C := gcd_dvd_left C T
  have hGm : G.Monic := by
    have h := monic_normalize (gcd_ne_zero_of_right (a := C) hT.ne_zero)
    rwa [normalize_gcd] at h
  let G₀ : RestrictedMonicDivisors T T :=
    ⟨G,hGm,hGT,fun p hp => (dvd_of_mem_normalizedFactors hp).trans hGT⟩
  let f (D : RestrictedMonicDivisors T T) : ℤ :=
    if D.1 ∣ C ∧ T/D.1 ∣ J ∧ IsCoprime (C/D.1) T then
      UniqueFactorizationMonoid.moebius D.1 * UniqueFactorizationMonoid.moebius (C/D.1)
    else 0
  change (∑ D, f D) = _
  have hs : (∑ D, f D) = f G₀ := by
    apply Finset.sum_eq_single G₀
    · intro D _ hne
      unfold f
      apply ite_eq_right
      intro h
      apply hne
      apply Subtype.ext
      have hfac : D.1*(T/D.1) = T := by
        obtain ⟨B,hB⟩ := D.2.2.1
        have hh := congrArg (fun Z : F[X] => Z/D.1) hB
        rw [mul_div_cancel_left₀ B D.2.1.ne_zero] at hh
        exact (congrArg (fun Z : F[X] => D.1*Z) hh).trans hB.symm
      exact split_eq_gcd D.2.1 hfac h.1 h.2.2
    · simp
  rw [hs]
  have hm := mobius_sieve_split T J C hT hTs
  have he : f G₀ = if T/G ∣ J then UniqueFactorizationMonoid.moebius G *
      (if IsCoprime (C/G) T then UniqueFactorizationMonoid.moebius (C/G) else 0)
      else 0 := by
    change (if G ∣ C ∧ T/G ∣ J ∧ IsCoprime (C/G) T then _ else _) = _
    by_cases hJ : T/G ∣ J <;> by_cases hC : IsCoprime (C/G) T <;> simp [hGC,hJ,hC,G₀]
  exact he.trans hm.symm

#print axioms signed_sum_over_split_divisors

end OddTwin.SawinSignedSplitSum
