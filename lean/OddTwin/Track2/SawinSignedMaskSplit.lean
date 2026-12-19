module

public import OddTwin.Track2.SawinCoprimeMobius
public import OddTwin.Track2.SawinCRTResidue

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open OddTwin.SawinDivisorChart OddTwin.SawinGlobalKTally OddTwin.SawinCRTResidue
open scoped BigOperators Classical

namespace OddTwin.SawinSignedMaskSplit

variable {F : Type*} [Field F]

private theorem mul_quotient_of_dvd {D P : F[X]} (hD : D ≠ 0) (h : D ∣ P) :
    D * (P / D) = P := by
  obtain ⟨Q,rfl⟩ := h
  rw [mul_div_cancel_left₀ Q hD]

/-- Canonical signed factor split with no assumption that C is squarefree.
If C/D is not coprime to T, the Möbius-zero case follows from the
squarefreeness implication in the proof, not from deleting a row. -/
theorem mobius_sieve_split (T J C : F[X]) (hT : T.Monic) (hTs : Squarefree T) :
    let D := gcd C T
    let B := T / D
    let C₀ := C / D
    (if T ∣ J*C then UniqueFactorizationMonoid.moebius C else 0) =
      if B ∣ J then UniqueFactorizationMonoid.moebius D * (if IsCoprime C₀ T then UniqueFactorizationMonoid.moebius C₀ else 0) else 0 := by
  classical
  intro D B C₀
  have hDC : D ∣ C := gcd_dvd_left C T
  have hDT : D ∣ T := gcd_dvd_right C T
  have hD := ne_zero_of_dvd_ne_zero hT.ne_zero hDT
  have hB : D*B = T := mul_quotient_of_dvd hD hDT
  have hC : D*C₀ = C := mul_quotient_of_dvd hD hDC
  have hDB : IsCoprime D B :=
    isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (hB.symm ▸ hTs : Squarefree (D*B)))
  have hBD : B ∣ T := hB ▸ dvd_mul_left B D
  have hBC : IsCoprime B C := by
    rw [← isRelPrime_iff_isCoprime]
    intro p hpB hpC
    have hpD : p ∣ D := dvd_gcd hpC (hpB.trans hBD)
    exact hDB.isUnit_of_dvd' hpD hpB
  have hDC₀ : D ∣ C := hDC
  have hC₀C : C₀ ∣ C := hC ▸ dvd_mul_left C₀ D
  have htj : T ∣ J*C ↔ B ∣ J := by
    constructor
    · intro h
      exact hBC.dvd_of_dvd_mul_right (hBD.trans h)
    · intro h
      have hh : D*B ∣ C*J := mul_dvd_mul hDC₀ h
      simpa only [hB,mul_comm C J] using hh
  rw [htj]
  by_cases hJ : B ∣ J
  · rw [ite_eq_left hJ, ite_eq_left hJ]
    by_cases hCT : IsCoprime C₀ T
    · have hDD : IsCoprime D C₀ := (hCT.of_isCoprime_of_dvd_right hDT).symm
      rw [ite_eq_left hCT, ← hC, hDD.isRelPrime.moebius_mul]
    · have hn : ¬Squarefree C := by
        intro hs
        have hCD : IsCoprime C₀ D :=
          (isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (hC.symm ▸ hs : Squarefree (D*C₀)))).symm
        have hCB : IsCoprime C₀ B := (hBC.of_isCoprime_of_dvd_right hC₀C).symm
        exact hCT (hB ▸ hCD.mul_right hCB)
      rw [moebius_of_not_squarefree hn, ite_eq_right hCT, mul_zero]
  · rw [ite_eq_right hJ, ite_eq_right hJ]

/-- A lawful split is forced to use the canonical gcd. This prevents
duplicate counting when one exchanges the original J,C and split D,B sums. -/
theorem split_eq_gcd {T C D B : F[X]} (hDm : D.Monic)
    (hT : D*B=T) (hDC : D ∣ C) (hCT : IsCoprime (C/D) T) :
    D = gcd C T := by
  have hC := mul_quotient_of_dvd hDm.ne_zero hDC
  have hB : B ∣ T := hT ▸ dvd_mul_left B D
  have hCB := hCT.of_isCoprime_of_dvd_right hB
  apply dvd_antisymm_of_normalize_eq hDm.normalize_eq_self (normalize_gcd C T)
  · exact dvd_gcd hDC (hT ▸ dvd_mul_right D B)
  · obtain ⟨u,v,huv⟩ := hCB
    have hg1 := dvd_mul_of_dvd_right (gcd_dvd_left C T) u
    have hg2 := dvd_mul_of_dvd_right (gcd_dvd_right C T) v
    have hg := dvd_add hg1 hg2
    have he : u*C+v*T = D := by
      calc
        _ = D*(u*(C/D)+v*B) := by
          conv_lhs => rw [← hC, ← hT]
          ring
        _ = D := by rw [huv,mul_one]
    rwa [he] at hg

/-- Both original masks and all Möbius factors, with the exact finite K
deconvolution for the surviving canonical C/D. No unit residue or gcd
term is assumed here. -/
theorem original_masks_eq_restricted_K (T W A E J C : F[X])
    (hT : T.Monic) (hTs : Squarefree T) (hC : C.Monic) :
    let D := gcd C T
    let B := T/D
    let C₀ := C/D
    letI _ := restrictedMonicDivisorsFintype
      (show C₀.Monic from by
        have hd : D.Monic := by
          have hg := monic_normalize (gcd_ne_zero_of_left (b := T) hC.ne_zero)
          rwa [normalize_gcd] at hg
        exact hd.of_mul_monic_left ((mul_quotient_of_dvd hd.ne_zero (gcd_dvd_left C T)).symm ▸ hC)) T
    (if W ∣ E ∧ T ∣ J*C then UniqueFactorizationMonoid.moebius A * UniqueFactorizationMonoid.moebius C else 0) =
      if W ∣ E ∧ B ∣ J then
        UniqueFactorizationMonoid.moebius A * UniqueFactorizationMonoid.moebius D *
          ∑ K : RestrictedMonicDivisors C₀ T, UniqueFactorizationMonoid.moebius (C₀/K.1) else 0 := by
  classical
  intro D B C₀
  have hd : D.Monic := by
    have hg := monic_normalize (gcd_ne_zero_of_left (b := T) hC.ne_zero)
    rwa [normalize_gcd] at hg
  have hC₀ : C₀.Monic := hd.of_mul_monic_left
    ((mul_quotient_of_dvd hd.ne_zero (gcd_dvd_left C T)).symm ▸ hC)
  let _ := restrictedMonicDivisorsFintype hC₀ T
  have h := mobius_sieve_split T J C hT hTs
  change (if T ∣ J*C then UniqueFactorizationMonoid.moebius C else 0) =
    if B ∣ J then UniqueFactorizationMonoid.moebius D * (if IsCoprime C₀ T then UniqueFactorizationMonoid.moebius C₀ else 0) else 0 at h
  have hk := monic_euler_deconvolution hC₀ T
  change (∑ K : RestrictedMonicDivisors C₀ T, UniqueFactorizationMonoid.moebius (C₀/K.1)) =
    (if IsCoprime C₀ T then UniqueFactorizationMonoid.moebius C₀ else 0) at hk
  rw [hk]
  by_cases hw : W ∣ E
  · simp only [hw,true_and]
    calc
      _ = UniqueFactorizationMonoid.moebius A * (if T ∣ J*C then UniqueFactorizationMonoid.moebius C else 0) := by split <;> simp_all
      _ = _ := by rw [h]; split_ifs <;> simp [mul_assoc]
  · simp [hw]

/-- On actual realized affine rows the apparently nonunit (A,T) terms
are impossible, but only using the retained coprimality (A,h).
No assumption on whether p divides h is folded into the sieve mask. -/
theorem coprime_T_A_of_realized_row {A E J C T h : F[X]} (s : Fˣ)
    (hAh : IsCoprime A h) (hT : T ∣ J*C)
    (heq : Polynomial.C (s : F) * A * E + h = J*C) :
    IsCoprime T A := by
  rw [← isRelPrime_iff_isCoprime]
  intro p hpT hpA
  have h1 : p ∣ Polynomial.C (s : F) * A * E :=
    (dvd_mul_of_dvd_right hpA _).trans (dvd_mul_right _ _)
  have h2 : p ∣ Polynomial.C (s : F) * A * E + h := by simpa only [heq] using hpT.trans hT
  exact hAh.isUnit_of_dvd' hpA ((dvd_add_right h1).mp h2)

/-- Prime-supported deconvolution does not change the coprimality
of a short multiplier with the CRT modulus. -/
theorem supported_multiplier_coprime {K T g : F[X]} (hK : K.Monic)
    (hsupport : ∀ p ∈ normalizedFactors K, p ∣ T) (hTg : IsCoprime T g) :
    IsCoprime K g := by
  rw [coprime_iff_no_selected hK]
  intro i hi
  have hpK : i.1 ∈ normalizedFactors K := Multiset.mem_toFinset.mp i.2
  have hpg : i.1 ∣ g := (Finset.mem_filter.mp hi).2
  exact False.elim ((prime_of_normalized_factor _ hpK).not_isUnit
    (hTg.isUnit_of_dvd' (hsupport _ hpK) hpg))

/-- The actual polynomial mask is either empty in every inner degree or
defines a lawful unit class. The first alternative retains, and then
proves the emptiness of, the otherwise nonunit outer rows. -/
theorem shell_mask_empty_or_unit {A W T K h : F[X]} (hK : K.Monic)
    (hsupport : ∀ p ∈ normalizedFactors K, p ∣ T)
    (hAh : IsCoprime A h) (hWh : IsCoprime W h) (hTW : IsCoprime T W) :
    (∀ y : F[X], ¬ A*W ∣ (T*K)*y-h) ∨
      ∃ a : F[X], IsCoprime a (A*W) ∧
        ∀ y : F[X], (A*W ∣ (T*K)*y-h ↔ A*W ∣ y-a) := by
  by_cases hTA : IsCoprime T A
  · right
    have hTg := hTA.mul_right hTW
    exact product_modulus_unit_residue hAh.symm hWh.symm hTg
      (supported_multiplier_coprime hK hsupport hTg)
  · left
    intro y hy
    apply hTA
    rw [← isRelPrime_iff_isCoprime]
    intro p hpT hpA
    have h1 : p ∣ (T*K)*y := (dvd_mul_of_dvd_left hpT K).trans (dvd_mul_right _ _)
    have h2 : p ∣ (T*K)*y-h := (hpA.trans (dvd_mul_right A W)).trans hy
    have h3 := dvd_sub h1 h2
    rw [sub_sub_cancel] at h3
    exact hAh.isUnit_of_dvd' hpA h3

/-- The chosen-prime hit has a disjoint allocation: when p|h the
left and right hit coincide, and are recorded only on the right. -/
theorem affine_prime_hit_allocate (p X Y h : F[X]) (s : Fˣ)
    (heq : Polynomial.C (s : F) * X+h=Y) :
    (if p ∣ X ∨ p ∣ Y then (1 : ℤ) else 0) =
      (if ¬ p ∣ h ∧ p ∣ X then 1 else 0) + (if p ∣ Y then 1 else 0) := by
  classical
  by_cases hx : p ∣ X
  · have hx' := dvd_mul_of_dvd_right hx (Polynomial.C (s : F))
    by_cases hh : p ∣ h
    · have hy := heq ▸ dvd_add hx' hh
      simp [hx,hh,hy]
    · have hy : ¬ p ∣ Y := by
        intro hY
        apply hh
        exact (dvd_add_right hx').mp (heq.symm ▸ hY)
      simp [hx,hh,hy]
  · simp [hx]

private theorem product_indicator {ι : Type*} (L : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (∏ p ∈ L, if P p then (1 : ℤ) else 0) =
      if ∀ p ∈ L, P p then 1 else 0 := by
  classical
  by_cases h : ∀ p ∈ L, P p
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun p hp => ite_eq_left (h p hp))
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨p,hp,hp'⟩ := h
    exact Finset.prod_eq_zero hp (ite_eq_right hp')

/-- Expand one finite selected-prime term into the original two masks,
without duplicating primes dividing the shift. The fixed outer
Bonferroni coefficient is unchanged by this equality. -/
theorem affine_hit_masks (S : Finset F[X]) (X Y h : F[X]) (s : Fˣ)
    (heq : Polynomial.C (s : F)*X+h=Y) :
    (if ∀ p ∈ S, p ∣ X ∨ p ∣ Y then (1 : ℤ) else 0) =
      ∑ L ∈ S.powerset,
        (if ∀ p ∈ L, ¬ p ∣ h ∧ p ∣ X then (1 : ℤ) else 0) *
          (if ∀ p ∈ S \ L, p ∣ Y then 1 else 0) := by
  classical
  rw [← product_indicator]
  simp_rw [affine_prime_hit_allocate _ X Y h s heq]
  rw [Finset.prod_add]
  simp_rw [product_indicator]

#print axioms affine_hit_masks
#print axioms mobius_sieve_split
#print axioms split_eq_gcd
#print axioms original_masks_eq_restricted_K
#print axioms coprime_T_A_of_realized_row
#print axioms supported_multiplier_coprime
#print axioms shell_mask_empty_or_unit

end OddTwin.SawinSignedMaskSplit
