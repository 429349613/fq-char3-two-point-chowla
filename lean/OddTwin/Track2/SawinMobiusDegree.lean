module

public import OddTwin.Track2.SawinDivisorChart
public import OddTwin.Track2.SawinLongMark
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open Polynomial UniqueFactorizationMonoid OddTwin.SawinDivisorChart
open OddTwin.SawinPackedMarkInput OddTwin.SawinLongMark
open scoped BigOperators Classical

namespace OddTwin.SawinMobiusDegree

variable {F : Type*} [Field F] [Fintype F]

noncomputable def mobiusDegree (k : ℕ) : ℝ :=
  ∑ Y : OddTwin.M F k, (OddTwin.moebius F (Y : F[X]) : ℝ)

private noncomputable def divisorDegreeEquiv (n : ℕ) (f : OddTwin.M F n) :
    RestrictedMonicDivisors (f : F[X]) (f : F[X]) ≃
      Σ d : Fin (n + 1), {J : OddTwin.M F d.val // (J : F[X]) ∣ (f : F[X])} where
  toFun J :=
    ⟨⟨J.1.natDegree, Nat.lt_succ_of_le (by simpa only [f.2.2] using natDegree_le_of_dvd J.2.2.1 f.2.1.ne_zero)⟩,
      ⟨⟨J.1, J.2.1, rfl⟩, J.2.2.1⟩⟩
  invFun x := ⟨x.2.1.1, x.2.1.2.1, x.2.2,
    fun p hp => (dvd_of_mem_normalizedFactors hp).trans x.2.2⟩
  left_inv J := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨d, hd⟩, ⟨⟨p, hp, hpd⟩, hpf⟩⟩
    change p.natDegree = d at hpd
    dsimp only
    subst d
    rfl

private theorem gamma_eq_divisor_fiber (n d : ℕ) (f : OddTwin.M F n) :
    gamma F d f =
      ∑ J : {J : OddTwin.M F d // (J : F[X]) ∣ (f : F[X])},
        (OddTwin.moebius F ((f : F[X]) / J.1) : ℝ) := by
  unfold gamma
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p := fun J : OddTwin.M F d => (J : F[X]) ∣ (f : F[X]))
    (by simp) (fun J => (OddTwin.moebius F ((f : F[X]) / J) : ℝ))

private theorem gamma_mass_one (n : ℕ) (f : OddTwin.M F n) :
    (∑ d : Fin (n + 1), gamma F d.val (f : F[X])) =
      if (f : F[X]) = 1 then 1 else 0 := by
  let _ := restrictedMonicDivisorsFintype f.2.1 (f : F[X])
  let E := divisorDegreeEquiv n f
  have hEuler := monic_euler_deconvolution f.2.1 (f : F[X])
  have hEuler' : (∑ K : RestrictedMonicDivisors (f : F[X]) (f : F[X]),
      (UniqueFactorizationMonoid.moebius ((f : F[X]) / K.1) : ℝ)) = if (f : F[X]) = 1 then 1 else 0 := by
    by_cases h : (f : F[X]) = 1
    · have hc : IsCoprime (f : F[X]) f := isCoprime_self.mpr (f.2.1.isUnit_iff.mpr h)
      have hsum := congrArg (fun z : ℤ => (z : ℝ)) hEuler
      simpa [h, hc, moebius_one, isCoprime_self] using hsum
    · have hc : ¬ IsCoprime (f : F[X]) f :=
        fun h' => h (f.2.1.eq_one_of_isUnit (isCoprime_self.mp h'))
      have hsum := congrArg (fun z : ℤ => (z : ℝ)) hEuler
      simpa [h, hc] using hsum
  calc
    _ = ∑ d : Fin (n + 1),
      ∑ J : {J : OddTwin.M F d.val // (J : F[X]) ∣ (f : F[X])},
        (OddTwin.moebius F ((f : F[X]) / J.1) : ℝ) :=
      Finset.sum_congr rfl fun d _ => gamma_eq_divisor_fiber n d f
    _ = ∑ Z : Σ d : Fin (n + 1), {J : OddTwin.M F d.val // (J : F[X]) ∣ (f : F[X])},
        (UniqueFactorizationMonoid.moebius ((f : F[X]) / Z.2.1.1) : ℝ) := by
      simp only [Fintype.sum_sigma, OddTwin.moebius]
    _ = ∑ K : RestrictedMonicDivisors (f : F[X]) (f : F[X]),
        (UniqueFactorizationMonoid.moebius ((f : F[X]) / K.1) : ℝ) :=
      (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
    _ = _ := hEuler'

private theorem gamma_average (n d : ℕ) (hd : d ≤ n) :
    (∑ f : OddTwin.M F n, gamma F d (f : F[X])) =
      (Fintype.card F : ℝ) ^ d * mobiusDegree (F := F) (n - d) := by
  have h := gamma_expand_pairs F n d hd (fun _ => (1 : ℝ))
  simp only [one_mul] at h
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, OddTwin.card_M, Nat.cast_pow]
  rw [← Finset.mul_sum]
  rfl

private theorem mobius_convolution_one (n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), (Fintype.card F : ℝ) ^ (n - d) * mobiusDegree (F := F) d) =
      if n = 0 then 1 else 0 := by
  let q : ℝ := Fintype.card F
  let s := ∑ d ∈ Finset.range (n + 1), q ^ d * mobiusDegree (F := F) (n - d)
  have hrev : (∑ d ∈ Finset.range (n + 1), q ^ (n - d) * mobiusDegree (F := F) d) = s := by
    unfold s
    refine Finset.sum_bij (fun d _ => n - d) ?_ ?_ ?_ ?_
    · exact fun d _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · intro i hi j hj h
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      omega
    · intro j hj
      have h := Finset.mem_range.mp hj
      exact ⟨n - j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), by omega⟩
    · intro j hj
      have h := Finset.mem_range.mp hj
      rw [show n - (n - j) = j by omega]
  rw [hrev]
  calc
    s = ∑ d : Fin (n + 1), q ^ d.val * mobiusDegree (F := F) (n - d.val) := by
      unfold s
      exact (Fin.sum_univ_eq_sum_range (fun d : ℕ => q ^ d * mobiusDegree (F := F) (n - d)) (n + 1)).symm
    _ = ∑ d : Fin (n + 1), ∑ f : OddTwin.M F n, gamma F d.val (f : F[X]) := by
      exact Finset.sum_congr rfl fun i _ => (gamma_average n i.val (Nat.le_of_lt_succ i.isLt)).symm
    _ = ∑ f : OddTwin.M F n, ∑ d : Fin (n + 1), gamma F d.val (f : F[X]) := Finset.sum_comm
    _ = ∑ f : OddTwin.M F n, if (f : F[X]) = 1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun f _ => gamma_mass_one n f
    _ = _ := by
      by_cases hn : n = 0
      · subst n
        have hf (f : OddTwin.M F 0) : (f : F[X]) = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero f.2.1 f.2.2
        simp only [hf, ite_true]
        rw [Finset.sum_const, Finset.card_univ, OddTwin.card_M]
        simp
      · rw [ite_eq_right hn]
        refine Finset.sum_eq_zero fun f _ => ite_eq_right ?_
        intro h
        apply hn
        rw [← f.2.2, h, natDegree_one]

/-- Exact degreewise Möbius coefficients, independent of the reflection engine. -/
theorem mobiusDegree_eq (n : ℕ) :
    mobiusDegree (F := F) n =
      if n = 0 then 1 else if n = 1 then -(Fintype.card F : ℝ) else 0 := by
  let q : ℝ := Fintype.card F
  cases n with
  | zero => simpa using (mobius_convolution_one (F := F) 0)
  | succ n =>
    have h := mobius_convolution_one (F := F) (n + 1)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h
    change (∑ d ∈ Finset.range (n + 1), q ^ (n + 1 - d) * mobiusDegree (F := F) d) +
      mobiusDegree (F := F) (n + 1) = _ at h
    have hsum :
        (∑ d ∈ Finset.range (n + 1), q ^ (n + 1 - d) * mobiusDegree (F := F) d) =
          q * ∑ d ∈ Finset.range (n + 1), q ^ (n - d) * mobiusDegree (F := F) d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hh := Finset.mem_range.mp hd
      rw [show n + 1 - d = (n - d) + 1 by omega, pow_succ']
      ring
    rw [hsum, mobius_convolution_one n] at h
    cases n with
    | zero =>
      simp at h
      simpa [q] using (by linarith : mobiusDegree (F := F) 1 = -q)
    | succ j => simpa [q] using h

#print axioms mobiusDegree_eq

end OddTwin.SawinMobiusDegree
