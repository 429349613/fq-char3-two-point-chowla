module

public import OddTwin.Core.DoubleEmptyHankelSpan
public import OddTwin.Core.SignedRoughBand
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Tactic

/-! Exact orthogonality of short long-prime CRT tests to the
off-diagonal terms of a low-Hankel-rank Fourier band on the
actual X-coordinate box. -/

@[expose] public section

open scoped Polynomial BigOperators Classical NNRat
open Finset Polynomial
open OddTwin.DoubleEmptyHankelSpan OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptyHankelBand

noncomputable section

variable {F : Type*} [Field F]

/-- A rank of a matrix of differences is at most the sum of the two
ranks. In particular, the squared energy of a rank ≤ 2T band has
frequency differences of rank ≤ 4T. -/
theorem matrix_rank_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n F) :
    (A-B).rank ≤ A.rank+B.rank := by
  have hadd (C D : Matrix m n F) : (C+D).rank ≤ C.rank+D.rank := by
    have he : (C+D).mulVecLin = C.mulVecLin + D.mulVecLin := by
      apply LinearMap.ext
      intro x
      exact Matrix.add_mulVec C D x
    rw [Matrix.rank, he]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hB : (-B).rank = B.rank := by
    rw [← neg_one_smul F B, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))]
  rw [sub_eq_add_neg, ← hB]
  exact hadd _ _

/-- In the literal source X chart the matrix tests lie within its
degree box, with the stronger margin used to construct the atoms. -/
theorem source_matrix_atom_cap (I : F[X]) {n s c p h : ℕ}
    (hn : n=s+p*c) (hs : I.natDegree+h ≤ s) (hc : I.natDegree+h ≤ c) :
    (I^p).natDegree + (s-(I.natDegree+h)) + p*(c-(I.natDegree+h)) ≤
      n-(I.natDegree+h) := by
  rw [natDegree_pow]
  let ell := I.natDegree+h
  have hs' : (s-ell)+ell = s := Nat.sub_add_cancel hs
  have hc' : (c-ell)+ell = c := Nat.sub_add_cancel hc
  have he : p*I.natDegree+(s-ell)+p*(c-ell)+ell+p*h = n := by
    calc
      _ = ((s-ell)+ell) + p*((c-ell)+ell) := by dsimp [ell]; ring
      _ = _ := by rw [hs',hc',hn]
  change p*I.natDegree+(s-ell)+p*(c-ell) ≤ n-ell
  omega

/-- A matrix coefficient occupies the box because its monomial degree
is strictly below the number of available coefficient slots. -/
def coefficientAtom (B : F[X]) {p N s c : ℕ}
    (hcap : B.natDegree+s+p*c ≤ N) (u : Fin s) (v : Fin c) : degreeLT F N :=
  ⟨B*X^(u.val+p*v.val), Polynomial.mem_degreeLT.mpr (by
    have hdeg : (B*X^(u.val+p*v.val)).natDegree ≤ B.natDegree+u.val+p*v.val := by
      apply natDegree_mul_le.trans
      rw [natDegree_X_pow, add_assoc]
    have hv := Nat.mul_le_mul_left p v.isLt.le
    have hu := u.isLt
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show _ < N by omega)))⟩

/-- The matrix of a boxed frequency; unlike an arbitrary truncation
this only evaluates terms proved to lie within the X coefficient box. -/
def boxHankelMatrix (w : degreeLT F N →ₗ[F] F) (B : F[X]) {p s c : ℕ}
    (hcap : B.natDegree+s+p*c ≤ N) : Matrix (Fin s) (Fin c) F :=
  fun u v => w (coefficientAtom B hcap u v)

theorem boxHankel_rank_sub_le {N p s c : ℕ} (u v : degreeLT F N →ₗ[F] F)
    (B : F[X]) (hcap : B.natDegree+s+p*c ≤ N) :
    (boxHankelMatrix (u-v) B hcap).rank ≤
      (boxHankelMatrix u B hcap).rank+(boxHankelMatrix v B hcap).rank :=
  matrix_rank_sub_le _ _

/-- Extend a residue-periodic boxed frequency through the monic remainder,
rather than truncating coefficients outside the box. -/
def residueExtension {N : ℕ} (w : degreeLT F N →ₗ[F] F) {M : F[X]}
    (hM : M.Monic) (hMN : M.natDegree ≤ N) : F[X] →ₗ[F] F :=
  w.comp ((modByMonicHom M).codRestrict (degreeLT F N) fun x =>
    Polynomial.mem_degreeLT.mpr ((degree_modByMonic_lt x hM).trans_le
      (degree_le_natDegree.trans (by exact_mod_cast hMN))))

theorem residueExtension_period {N : ℕ} (w : degreeLT F N →ₗ[F] F) {M : F[X]}
    (hM : M.Monic) (hMN : M.natDegree ≤ N) (z : F[X]) :
    residueExtension w hM hMN (M*z) = 0 := by
  let r : degreeLT F N := ⟨(M*z) %ₘ M, Polynomial.mem_degreeLT.mpr
    ((degree_modByMonic_lt (M*z) hM).trans_le (degree_le_natDegree.trans (by exact_mod_cast hMN)))⟩
  change w r = 0
  have h : (M*z) %ₘ M = 0 := (modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M z)
  have hr : r = 0 := Subtype.ext h
  rw [hr, map_zero]

theorem residueExtension_agrees {N : ℕ} (w : degreeLT F N →ₗ[F] F) {M : F[X]}
    (hM : M.Monic) (hMN : M.natDegree ≤ N)
    (hperiod : ∀ x : degreeLT F N, M ∣ x.1 → w x = 0) (x : degreeLT F N) :
    residueExtension w hM hMN x.1 = w x := by
  let r : degreeLT F N := ⟨x.1 %ₘ M, Polynomial.mem_degreeLT.mpr
    ((degree_modByMonic_lt x.1 hM).trans_le (degree_le_natDegree.trans (by exact_mod_cast hMN)))⟩
  change w r = w x
  have hd : M ∣ (x-r).1 := by
    refine ⟨x.1 /ₘ M,?_⟩
    change x.1 - x.1 %ₘ M = M*(x.1 /ₘ M)
    linear_combination -(modByMonic_add_div x.1 M)
  have he := hperiod (x-r) hd
  rw [map_sub, sub_eq_zero] at he
  exact he.symm

theorem residueExtension_matrix {N p s c : ℕ} (w : degreeLT F N →ₗ[F] F)
    (B : F[X]) (hcap : B.natDegree+s+p*c ≤ N) {M : F[X]} (hM : M.Monic)
    (hMN : M.natDegree ≤ N) (hperiod : ∀ x : degreeLT F N, M ∣ x.1 → w x = 0) :
    hankelMatrix (residueExtension w hM hMN) B p s c = boxHankelMatrix w B hcap := by
  ext u v
  exact residueExtension_agrees w hM hMN hperiod (coefficientAtom B hcap u v)

/-- Any nonzero short relation polynomial is coprime to a product of
primes with strictly larger degrees. -/
theorem coprime_short_of_prod_long_primes (S : Finset F[X]) {j : ℕ}
    (hS : ∀ P ∈ S, Irreducible P ∧ j<P.natDegree) {Q : F[X]}
    (hQ : Q ≠ 0) (hd : Q.natDegree ≤ j) : IsCoprime (∏ P ∈ S, P) Q := by
  apply IsCoprime.prod_left
  intro P hP
  by_contra hc
  have h := ((hS P hP).1.dvd_iff_not_isCoprime.mpr hc)
  exact (not_le_of_gt (hS P hP).2) ((natDegree_le_of_dvd h hQ).trans hd)

/-- A difference detected by a linear functional can be scaled to
a difference detected by any nontrivial base character. -/
theorem baseCharacter_separates_scaled {U K : Type*} [AddCommGroup U] [Module F U] [Monoid K]
    (ψ : AddChar F K) (hψ : ψ ≠ 0) (w z : U →ₗ[F] F) (a : U) (h : w a ≠ z a) :
    ∃ t : F, ψ (w (t • a)) ≠ ψ (z (t • a)) := by
  by_contra! he
  apply hψ
  apply DFunLike.ext
  intro x
  change ψ x = 1
  let t := x/(w a-z a)
  have ht : t*(w a-z a)=x := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hv : w (t • a)-z (t • a)=x := by
    rwa [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub]
  calc
    _ = ψ (w (t • a)-z (t • a)) := by rw [hv]
    _ = ψ (w (t • a)) * ψ (-(z (t • a))) := by rw [sub_eq_add_neg, ψ.map_add_eq_mul]
    _ = ψ (z (t • a)) * ψ (-(z (t • a))) := by rw [he]
    _ = _ := by rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one]

/-- Every Fourier character of the finite coefficient vector space has a
unique linear representative for any fixed nontrivial base character. -/
theorem linear_dual_comp_bijective {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Function.Bijective (fun f : U →ₗ[F] F => ψ.compAddMonoidHom f.toAddMonoidHom) := by
  let b := Module.finBasis F U
  let equiv : (U →ₗ[F] F) ≃ U := (b.constr F).symm.toEquiv.trans b.equivFun.symm.toEquiv
  let _ : Fintype (U →ₗ[F] F) := Fintype.ofEquiv U equiv.symm
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨?_, Fintype.card_congr equiv⟩
  intro w z hwz
  ext a
  by_contra h
  obtain ⟨t,ht⟩ := baseCharacter_separates_scaled ψ hψ w z a h
  exact ht (DFunLike.congr_fun hwz (t • a))

/-- Both endpoint residues of the actual row are invariant under
adding any M-period in the X-coordinate, for every residue test. -/
theorem two_endpoint_residue_test_periodic {N : ℕ} {K : Type*}
    (Pₐ I H M : F[X]) (hM : M.Monic) (rel : F[X] → F[X] → K)
    (a : degreeLT F N) (ha : M ∣ a.1) (x : degreeLT F N) :
    rel ((Pₐ+I*(x+a).1) %ₘ M) ((H-(Pₐ+I*(x+a).1)) %ₘ M) =
      rel ((Pₐ+I*x.1) %ₘ M) ((H-(Pₐ+I*x.1)) %ₘ M) := by
  have hmod : (I*a.1) %ₘ M = 0 :=
    (modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_of_dvd_right ha I)
  have hP : Pₐ+I*(x+a).1 = Pₐ+I*x.1+I*a.1 := by
    change Pₐ+I*(x.1+a.1)=_
    ring
  rw [hP, show H-(Pₐ+I*x.1+I*a.1)=H-(Pₐ+I*x.1)-I*a.1 by ring,
    add_modByMonic, sub_modByMonic, hmod, add_zero, sub_zero]

section Separation

variable {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- A nonzero low-Hankel-rank frequency must be nontrivial on some
period of a short test that is coprime to all short relations. -/
theorem exists_box_period_of_low_rank {N s c j : ℕ} (w : degreeLT F N →ₗ[F] F)
    (hw : w ≠ 0) (B : F[X]) (hcap : B.natDegree+s+p*c ≤ N) {M : F[X]}
    (hM : M.Monic) (hMs : M.natDegree ≤ s) (hj : j<c) (hMB : IsCoprime M B)
    (hshort : ∀ Q : F[X], Q ≠ 0 → Q.natDegree ≤ j → IsCoprime M Q)
    (hr : (boxHankelMatrix w B hcap).rank ≤ j) :
    ∃ a : degreeLT F N, M ∣ a.1 ∧ w a ≠ 0 := by
  by_contra! hperiod
  have hMN : M.natDegree ≤ N := by omega
  let e := residueExtension w hM hMN
  have hne : e ≠ 0 := by
    intro he
    apply hw
    ext x
    rw [← residueExtension_agrees w hM hMN hperiod x]
    change e x.1 = 0
    rw [he, LinearMap.zero_apply]
  have hr' := hankel_rank_gt_of_short_residue_test e B M hM hMs hj hMB hshort
    (residueExtension_period w hM hMN) hne
  rw [residueExtension_matrix w B hcap hM hMN hperiod] at hr'
  exact (not_lt_of_ge hr) hr'

/-- Two distinct low-rank characters have different values along a
period of a compatible short test. The total cut is the sum of
their rank bounds, so rank 2T bands separate at degree 4T. -/
theorem exists_character_test_period {N s c r : ℕ} (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (w z : degreeLT F N →ₗ[F] F) (hwz : w ≠ z) (B : F[X])
    (hcap : B.natDegree+s+p*c ≤ N) (S : Finset F[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2*r<P.natDegree ∧ IsCoprime P B)
    (hMs : (∏ P ∈ S, P).natDegree ≤ s) (hc : 2*r<c)
    (hw : (boxHankelMatrix w B hcap).rank ≤ r) (hz : (boxHankelMatrix z B hcap).rank ≤ r) :
    ∃ a : degreeLT F N, (∏ P ∈ S, P) ∣ a.1 ∧ ψ (w a) ≠ ψ (z a) := by
  have hrank := boxHankel_rank_sub_le w z B hcap
  have h : (boxHankelMatrix (w-z) B hcap).rank ≤ 2*r := by omega
  have hM := monic_prod_of_monic S id (fun P hP => (hS P hP).1)
  have hMB : IsCoprime (∏ P ∈ S, P) B := IsCoprime.prod_left fun P hP => (hS P hP).2.2.2
  obtain ⟨a,ha,han⟩ := exists_box_period_of_low_rank (w-z) (sub_ne_zero.mpr hwz) B hcap
    hM hMs hc hMB (fun _ hQ hd => coprime_short_of_prod_long_primes S
      (fun P hP => ⟨(hS P hP).2.1,(hS P hP).2.2.1⟩) hQ hd) h
  obtain ⟨t,ht⟩ := baseCharacter_separates_scaled ψ hψ w z a (sub_ne_zero.mp han)
  refine ⟨t • a, ?_, ht⟩
  change (∏ P ∈ S, P) ∣ t • a.1
  rw [Algebra.smul_def, Polynomial.algebraMap_eq]
  exact dvd_mul_of_dvd_right ha _

/-- This is the exact finite orthogonality used by the rough upper
sieve. Test coefficients may be signed; only their periods matter. -/
theorem source_band_test_cross_eq_zero {N s c r : ℕ} [Fintype (degreeLT F N)]
    {J : Type*} (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀ ≠ 0)
    (B : F[X]) (hcap : B.natDegree+s+p*c ≤ N) (hc : 2*r<c)
    (js : Finset J) (S : J → Finset F[X]) (coeff : J → ℝ)
    (test : J → degreeLT F N → ℝ)
    (hS : ∀ j ∈ js, ∀ P ∈ S j, P.Monic ∧ Irreducible P ∧ 2*r<P.natDegree ∧ IsCoprime P B)
    (hshort : ∀ j ∈ js, (∏ P ∈ S j, P).natDegree ≤ s)
    (hper : ∀ j ∈ js, ∀ a : degreeLT F N, (∏ P ∈ S j, P) ∣ a.1 → ∀ x, test j (x+a)=test j x)
    (ψ χ : AddChar (degreeLT F N) ℂ) (hne : ψ ≠ χ) (w z : degreeLT F N →ₗ[F] F)
    (hw : ∀ a, ψ a=ψ₀ (w a)) (hz : ∀ a, χ a=ψ₀ (z a))
    (hwR : (boxHankelMatrix w B hcap).rank ≤ r)
    (hzR : (boxHankelMatrix z B hcap).rank ≤ r) :
    (𝔼 x : degreeLT F N, ((∑ j ∈ js, coeff j*test j x : ℝ) : ℂ)*
      ψ x*(starRingEnd ℂ) (χ x)) = 0 := by
  have hwz : w ≠ z := by
    intro h
    apply hne
    apply DFunLike.ext
    intro a
    rw [hw, hz, h]
  apply test_sum_cross_eq_zero
  intro j hj
  obtain ⟨a,ha,hsep⟩ := exists_character_test_period ψ₀ hψ₀ w z hwz B hcap
    (S j) (hS j hj) (hshort j hj) hc hwR hzR
  exact ⟨a,hper j hj a ha, by rwa [hw,hz]⟩

/-- An actual short off-I test expansion factors the quadratic energy
of a low-Hankel-rank Fourier band exactly. -/
theorem source_band_weighted_energy {N s c r : ℕ} [Fintype (degreeLT F N)]
    {J : Type*} (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀ ≠ 0)
    (B : F[X]) (hcap : B.natDegree+s+p*c ≤ N) (hc : 2*r<c)
    (js : Finset J) (S : J → Finset F[X]) (coeff : J → ℝ)
    (test : J → degreeLT F N → ℝ)
    (hS : ∀ j ∈ js, ∀ P ∈ S j, P.Monic ∧ Irreducible P ∧ 2*r<P.natDegree ∧ IsCoprime P B)
    (hshort : ∀ j ∈ js, (∏ P ∈ S j, P).natDegree ≤ s)
    (hper : ∀ j ∈ js, ∀ a : degreeLT F N, (∏ P ∈ S j, P) ∣ a.1 → ∀ x, test j (x+a)=test j x)
    (band : Finset (AddChar (degreeLT F N) ℂ)) (f : AddChar (degreeLT F N) ℂ → ℂ)
    (hr : ∀ χ ∈ band, ∃ w : degreeLT F N →ₗ[F] F,
      (∀ a, χ a=ψ₀ (w a)) ∧ (boxHankelMatrix w B hcap).rank ≤ r) :
    (𝔼 x : degreeLT F N, (∑ j ∈ js, coeff j*test j x)*‖synthesize band f x‖^2) =
      (𝔼 x : degreeLT F N, ∑ j ∈ js, coeff j*test j x) * ∑ χ ∈ band, ‖f χ‖^2 := by
  apply weighted_band_energy
  intro ψ hp χ hχ hne
  obtain ⟨w,hw,hwR⟩ := hr ψ hp
  obtain ⟨z,hz,hzR⟩ := hr χ hχ
  exact source_band_test_cross_eq_zero ψ₀ hψ₀ B hcap hc js S coeff test
    hS hshort hper ψ χ hne w z hw hz hwR hzR

/-- Relative rough L¹ on the actual coefficient box, from finite
Hankel bands and their upper-sieve expansions. Bands past the
shortness cutoff can use a constant test. This theorem keeps the
arithmetical assumptions as explicit bounds on selector energy, test
means, and the survival density, rather than treating unweighted
Parseval as a rough-conditional estimate. -/
theorem rough_conditional_l1_from_hankel_bands
    {N s c : ℕ} [Fintype (degreeLT F N)] {J K : Type*}
    (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀ ≠ 0) (B : F[X])
    (hcap : B.natDegree+s+p*c ≤ N) (js : Finset J) (cut : J → ℕ)
    (R : Finset (degreeLT F N)) (hR : 0 < (R.dens : ℝ))
    (g gPlus : degreeLT F N → ℂ) (band : J → Finset (AddChar (degreeLT F N) ℂ))
    (f : J → AddChar (degreeLT F N) ℂ → ℂ)
    (testIdx : J → Finset K) (S : J → K → Finset F[X]) (coeff : J → K → ℝ)
    (test : J → K → degreeLT F N → ℝ) (v E : J → ℝ)
    (hdecomp : ∀ x, g x-gPlus x = ∑ j ∈ js, synthesize (band j) (f j) x)
    (hmaj : ∀ j ∈ js, ∀ x, roughMask R x ≤ ∑ k ∈ testIdx j, coeff j k*test j k x)
    (hcut : ∀ j ∈ js, 2*cut j<c ∨ ∀ x y,
      (∑ k ∈ testIdx j, coeff j k*test j k x) = ∑ k ∈ testIdx j, coeff j k*test j k y)
    (hS : ∀ j ∈ js, ∀ k ∈ testIdx j, ∀ P ∈ S j k,
      P.Monic ∧ Irreducible P ∧ 2*cut j<P.natDegree ∧ IsCoprime P B)
    (hshort : ∀ j ∈ js, ∀ k ∈ testIdx j, (∏ P ∈ S j k, P).natDegree ≤ s)
    (hper : ∀ j ∈ js, ∀ k ∈ testIdx j, ∀ a : degreeLT F N,
      (∏ P ∈ S j k, P) ∣ a.1 → ∀ x, test j k (x+a)=test j k x)
    (hrank : ∀ j ∈ js, ∀ χ ∈ band j, ∃ w : degreeLT F N →ₗ[F] F,
      (∀ a, χ a=ψ₀ (w a)) ∧ (boxHankelMatrix w B hcap).rank ≤ cut j)
    (hv0 : ∀ j ∈ js, 0 ≤ v j)
    (hv : ∀ j ∈ js, (𝔼 x, ∑ k ∈ testIdx j, coeff j k*test j k x) ≤ v j)
    (hE : ∀ j ∈ js, ∑ χ ∈ band j, ‖f j χ‖^2 ≤ E j) :
    (𝔼 x ∈ R, ‖g x-gPlus x‖) ≤
      (∑ j ∈ js, Real.sqrt ((R.dens : ℝ)*v j*E j)) / (R.dens : ℝ) := by
  let t (j : J) (x : degreeLT F N) := ∑ k ∈ testIdx j, coeff j k*test j k x
  have hcross : ∀ j ∈ js, ∀ ψ ∈ band j, ∀ χ ∈ band j, ψ ≠ χ →
      (𝔼 x : degreeLT F N, (t j x : ℂ)*ψ x*(starRingEnd ℂ) (χ x))=0 := by
    intro j hj ψ hp χ hχ hne
    rcases hcut j hj with h | h
    · obtain ⟨w,hw,hwR⟩ := hrank j hj ψ hp
      obtain ⟨z,hz,hzR⟩ := hrank j hj χ hχ
      exact source_band_test_cross_eq_zero ψ₀ hψ₀ B hcap h (testIdx j) (S j) (coeff j) (test j)
        (hS j hj) (hshort j hj) (hper j hj) ψ χ hne w z hw hz hwR hzR
    · have hsep : ∃ a : degreeLT F N, ψ a ≠ χ a := by
        by_contra! he
        exact hne (DFunLike.ext _ _ he)
      obtain ⟨a,ha⟩ := hsep
      exact period_cross_eq_zero a (t j) ψ χ (fun x => h (x+a) x) ha
  have h := rough_deweight_from_sieve_bands js R g gPlus band f t v E hdecomp hmaj hcross hv0 hv hE
  rw [expect_roughMask_mul] at h
  exact (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using h)

end Separation

end

end OddTwin.DoubleEmptyHankelBand
