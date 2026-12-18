module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Low-rank overlap of the source coefficient boxes

This starts from literal monic-box differences. The low-rank Hankel
matrix is on the X-coordinate `P = Pₐ + I*X`; the last theorem
transports its entire overlap back to the P-coordinate. No estimate on
the number of prime directions is used.
-/

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial Finset

namespace OddTwin.DoubleEmptyHankelSpan

noncomputable section

variable {F : Type*} [Field F]

/-- A linear functional vanishing on all allowed monomials vanishes on
their full polynomial coefficient box, also after a fixed multiplier. -/
theorem box_linear_annihilates_of_monomials
    (w : F[X] →ₗ[F] F) (A : F[X]) {m : ℕ}
    (hmono : ∀ i < m, w (A * X^i) = 0)
    {f : F[X]} (hf : f.degree < m) : w (A*f) = 0 := by
  nth_rewrite 1 [← sum_monomial_eq f]
  simp only [Polynomial.sum_def, mul_sum, map_sum]
  apply sum_eq_zero
  intro i hi
  have hdeg : (i : WithBot ℕ) ≤ f.degree := le_degree_of_ne_zero (mem_support_iff.mp hi)
  have hi' : i < m := by exact_mod_cast hdeg.trans_lt hf
  rw [← C_mul_X_pow_eq_monomial]
  have he : A * (C (f.coeff i) * X^i) = (f.coeff i) • (A * X^i) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]
    ring
  rw [he, map_smul, hmono i hi', smul_zero]

/-- The boxes starting at positions p*a overlap when their width is at
least p. The entire span then has length L + p*(c−1). -/
theorem overlapping_box_annihilation
    (w : F[X] →ₗ[F] F) (A : F[X]) {p L c : ℕ}
    (hp : 0 < p) (hL : p ≤ L) (hc : 0 < c)
    (h : ∀ a < c, ∀ z : F[X], z.degree < L → w (A * X^(p*a) * z) = 0)
    {f : F[X]} (hf : f.degree < (L+p*(c-1) : ℕ)) : w (A*f) = 0 := by
  apply box_linear_annihilates_of_monomials (w := w) (A := A) _ hf
  intro j hj
  let a := min (j/p) (c-1)
  have ha : a < c := (min_le_right (j/p) (c-1)).trans_lt (by omega)
  have hj₁ : p*a ≤ j :=
    (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le j p)
  have hj₂ : j-p*a < L := by
    by_cases hle : j/p ≤ c-1
    · have hm := Nat.mod_lt j hp
      have he := Nat.mod_add_div j p
      dsimp only [a]
      rw [min_eq_left hle]
      omega
    · dsimp only [a]
      rw [min_eq_right (le_of_not_ge hle)]
      omega
  have hm : (monomial (j-p*a) (1 : F)).degree < L :=
    (degree_monomial_le _ _).trans_lt (by exact_mod_cast hj₂)
  have hw := h a ha (monomial (j-p*a) (1 : F)) hm
  rwa [mul_assoc, X_pow_mul_monomial, Nat.sub_add_cancel hj₁, monomial_one_right_eq_X_pow] at hw

/-- Rank at most j supplies a nonzero relation on every j+1
consecutive columns, including a window not starting at column zero. -/
theorem matrix_consecutive_relation {s c j a : ℕ} (M : Matrix (Fin s) (Fin c) F)
    (hr : M.rank ≤ j) (ha : a+j < c) :
    ∃ u : Fin (j+1) → F, u ≠ 0 ∧
      ∀ i : Fin s, ∑ b : Fin (j+1), M i ⟨a+b.val, by have := b.isLt; omega⟩ * u b = 0 := by
  classical
  let idx (b : Fin (j+1)) : Fin c := ⟨a+b.val, by have := b.isLt; omega⟩
  let A := M.submatrix id idx
  have hA : A.rank ≤ j := (Matrix.rank_submatrix_le M id idx).trans hr
  have hd := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  have hdim : 0 < Module.finrank F A.mulVecLin.ker := by omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  refine ⟨v.val, fun hz => hv (Subtype.ext hz), fun i => ?_⟩
  have hval : A.mulVecLin v.val = 0 := LinearMap.mem_ker.mp v.property
  exact congrFun hval i

/-- Source coefficient matrix: row u tests the coefficient of D′,
column v tests the Frobenius coefficient of Y. -/
def hankelMatrix (w : F[X] →ₗ[F] F) (B : F[X]) (p s c : ℕ) :
    Matrix (Fin s) (Fin c) F :=
  fun u v => w (B * X^(u.val + p*v.val))

/-- On the affine D-chart the period direction is a fixed affine term
plus the variable term with multiplier I^p. The sign is kept explicitly:
the two cofactors use respectively +1 and −1. -/
theorem source_affine_direction (w : F[X] →ₗ[F] F) (I Da D' Y : F[X])
    (sign : F) {p : ℕ} (hp : 0 < p) :
    w (sign • ((Da+I*D') * I^(p-1) * Y^p)) =
      sign * (w (Da * I^(p-1) * Y^p) + w (I^p * D' * Y^p)) := by
  have hpow : I * I^(p-1) = I^p := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [map_smul, smul_eq_mul, add_mul, add_mul, map_add]
  have he : I*D' * I^(p-1) * Y^p = I^p * D' * Y^p := by rw [← hpow]; ring
  rw [he]

private theorem box_monomial_expansion {n : ℕ} (f : F[X])
    (hf : f.degree < n) : f = ∑ i : Fin n, monomial i.val (f.coeff i.val) :=
  ((sum_fin (fun i a => monomial i a) (fun i => monomial_zero_right i) hf).trans
    f.sum_monomial_eq).symm

/-- Evaluating a single source test is exactly the corresponding
Hankel-column linear equation in the free coefficients of D′. -/
theorem hankel_column_evaluation (w : F[X] →ₗ[F] F) (B : F[X])
    {p s c : ℕ} {D' : F[X]} (hD : D'.degree < s) (v : Fin c) :
    w (B * D' * X^(p*v.val)) =
      ∑ u : Fin s, D'.coeff u.val * hankelMatrix w B p s c u v := by
  conv_lhs => rw [box_monomial_expansion D' hD]
  rw [mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro u _
  rw [← C_mul_X_pow_eq_monomial]
  have he : B * (C (D'.coeff u.val)*X^u.val) * X^(p*v.val) =
      D'.coeff u.val • (B * X^(u.val+p*v.val)) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, pow_add]
    ring
  rw [he, map_smul, smul_eq_mul]
  rfl

section FrobeniusRelations

variable {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- A consecutive column relation lifts to a short p-th-power direction
by inverse Frobenius on its coefficients. -/
def relationPolynomial {j : ℕ} (u : Fin (j+1) → F) : F[X] :=
  ∑ b, monomial b.val ((frobeniusEquiv F p).symm (u b))

theorem relationPolynomial_natDegree_le {j : ℕ} (u : Fin (j+1) → F) :
    (relationPolynomial (p := p) u).natDegree ≤ j := by
  unfold relationPolynomial
  apply natDegree_sum_le_of_forall_le
  intro b _
  exact (natDegree_monomial_le _).trans (by have := b.isLt; omega)

private theorem relationPolynomial_coeff {j : ℕ} (u : Fin (j+1) → F) (b : Fin (j+1)) :
    (relationPolynomial (p := p) u).coeff b.val = (frobeniusEquiv F p).symm (u b) := by
  classical
  rw [relationPolynomial, finsetSum_coeff, sum_eq_single b]
  · rw [coeff_monomial, Finsupp.single_eq_same]
  · intro k _ hkb
    have hne : k.val ≠ b.val := fun h => hkb (Fin.ext h)
    rw [coeff_monomial, Finsupp.single_eq_of_ne' hne]
  · simp

theorem relationPolynomial_ne_zero {j : ℕ} {u : Fin (j+1) → F} (hu : u ≠ 0) :
    relationPolynomial (p := p) u ≠ 0 := by
  intro he
  apply hu
  funext b
  have hcoeff := congrArg (fun q : F[X] => q.coeff b.val) he
  rw [relationPolynomial_coeff, coeff_zero] at hcoeff
  exact (frobeniusEquiv F p).symm.injective (by simpa using hcoeff)

theorem relationPolynomial_pow {j : ℕ} (u : Fin (j+1) → F) :
    (relationPolynomial (p := p) u)^p = ∑ b, C (u b) * X^(p*b.val) := by
  rw [← frobenius_def, relationPolynomial, map_sum]
  apply sum_congr rfl
  intro b _
  rw [frobenius_def, ← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow C,
    frobeniusEquiv_symm_pow_p, ← pow_mul, Nat.mul_comm b.val p]

/-- The consecutive-column relation annihilates the entire translated
short box, not just one coordinate tested by that relation. -/
theorem hankel_relation_annihilates_box (w : F[X] →ₗ[F] F) (B : F[X])
    {s c j a : ℕ} (ha : a+j < c) (u : Fin (j+1) → F)
    (hu : ∀ i : Fin s,
      ∑ b : Fin (j+1),
        hankelMatrix w B p s c i ⟨a+b.val, by have := b.isLt; omega⟩ * u b = 0)
    {f : F[X]} (hf : f.degree < s) :
    w (B * X^(p*a) * (relationPolynomial (p := p) u)^p * f) = 0 := by
  apply box_linear_annihilates_of_monomials (w := w) _ _ hf
  intro v hv
  rw [relationPolynomial_pow, mul_sum, sum_mul, map_sum]
  have he (b : Fin (j+1)) :
      w (B * X^(p*a) * (C (u b)*X^(p*b.val)) * X^v) =
        hankelMatrix w B p s c ⟨v,hv⟩ ⟨a+b.val, by have := b.isLt; omega⟩ * u b := by
    have hs : B * X^(p*a) * (C (u b)*X^(p*b.val)) * X^v =
        (u b) • (B * X^(v+p*(a+b.val))) := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
      simp only [Nat.mul_add, pow_add]
      ring
    rw [hs, map_smul, smul_eq_mul, mul_comm]
    rfl
  simpa only [he] using hu ⟨v,hv⟩

omit [PerfectRing F p] in
/-- All nonlinear shift tests in Y are equivalent to the literal
consecutive-column linear tests on D′. The Frobenius powers only change
the unrestricted coefficients of the Y input. -/
theorem hankel_annihilation_iff_columns (w : F[X] →ₗ[F] F) (B : F[X])
    {s c : ℕ} {D' : F[X]} (hD : D'.degree < s) :
    (∀ Y : F[X], Y.degree < c → w (B * D' * Y^p) = 0) ↔
      ∀ v : Fin c, ∑ u : Fin s, D'.coeff u.val * hankelMatrix w B p s c u v = 0 := by
  constructor
  · intro h v
    rw [← hankel_column_evaluation w B hD v]
    have he : (X^v.val : F[X]).degree < c := by
      rw [degree_X_pow]
      exact_mod_cast v.isLt
    simpa only [← pow_mul, Nat.mul_comm v.val p] using h (X^v.val) he
  · intro h Y hY
    have hpow : Y^p = ∑ v : Fin c, C ((Y.coeff v.val)^p) * X^(p*v.val) := by
      rw [← frobenius_def]
      conv_lhs => rw [box_monomial_expansion Y hY]
      rw [map_sum]
      apply sum_congr rfl
      intro v _
      rw [frobenius_def, ← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow C, ← pow_mul,
        Nat.mul_comm v.val p]
    rw [hpow, mul_sum, map_sum]
    apply sum_eq_zero
    intro v _
    have he : B*D'*(C ((Y.coeff v.val)^p)*X^(p*v.val)) =
        (Y.coeff v.val)^p • (B*D'*X^(p*v.val)) := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
      ring
    rw [he, map_smul, hankel_column_evaluation w B hD v, h v, smul_zero]

/-- For a nontrivial base additive character, annihilating the whole
Frobenius box is equivalent to annihilating its linear functional.
Perfectness lets a nonzero value be scaled to any field value. -/
theorem frobenius_box_character_annihilation_iff {K : Type*} [Monoid K]
    (ψ : AddChar F K) (hψ : ψ ≠ 0) (w : F[X] →ₗ[F] F) (B : F[X]) (c : ℕ) :
    (∀ Y : F[X], Y.degree < c → ψ (w (B*Y^p)) = 1) ↔
      ∀ Y : F[X], Y.degree < c → w (B*Y^p) = 0 := by
  constructor
  · intro h Y hY
    by_contra hne
    apply hψ
    apply DFunLike.ext
    intro a
    change ψ a = 1
    let z := w (B*Y^p)
    let t := (frobeniusEquiv F p).symm (a/z)
    have hdeg : (t • Y).degree < c := (degree_smul_le t Y).trans_lt hY
    have hpow : t^p = a/z := frobeniusEquiv_symm_pow_p F p (a/z)
    have he : w (B*(t • Y)^p) = a := by
      have he' : B*(t • Y)^p = t^p • (B*Y^p) := by
        simp only [Algebra.smul_def, Polynomial.algebraMap_eq, mul_pow, map_pow]
        ring
      rw [he', map_smul, smul_eq_mul, hpow]
      exact div_mul_cancel₀ _ hne
    simpa only [he] using h (t • Y) hdeg
  · intro h Y hY
    rw [h Y hY, ψ.map_zero_eq_one]

/-- Character annihilation is exactly the source Hankel column system,
not merely a necessary condition on boxed shifts. -/
theorem hankel_character_annihilation_iff_columns {K : Type*} [Monoid K]
    (ψ : AddChar F K) (hψ : ψ ≠ 0) (w : F[X] →ₗ[F] F) (B : F[X])
    {s c : ℕ} {D' : F[X]} (hD : D'.degree < s) :
    (∀ Y : F[X], Y.degree < c → ψ (w (B*D'*Y^p)) = 1) ↔
      ∀ v : Fin c, ∑ u : Fin s, D'.coeff u.val * hankelMatrix w B p s c u v = 0 :=
  (frobenius_box_character_annihilation_iff ψ hψ w (B*D') c).trans
    (hankel_annihilation_iff_columns w B hD)

/-- In the actual affine chart D=Da+I*D′, testing a frequency on
every signed Wronskian-preserving direction is exactly an affine
Hankel column system. The affine right side comes from Da. -/
theorem source_affine_character_iff_columns {K : Type*} [Monoid K]
    (ψ : AddChar F K) (hψ : ψ ≠ 0) (w : F[X] →ₗ[F] F) (I Da D' : F[X])
    {ε : F} (hε : ε ≠ 0) {s c : ℕ} (hD : D'.degree < s) :
    (∀ Y : F[X], Y.degree < c →
      ψ (w (ε • ((Da+I*D')*I^(p-1)*Y^p))) = 1) ↔
        ∀ v : Fin c, ∑ u : Fin s, D'.coeff u.val * hankelMatrix w (I^p) p s c u v =
          -w (Da*I^(p-1)*X^(p*v.val)) := by
  have hOne : (1 : F[X]).degree < (1 : ℕ) := by simp
  have hcol := hankel_character_annihilation_iff_columns (p := p) (c := c) ψ hψ
    (ε • w) ((Da+I*D')*I^(p-1)) hOne
  simp only [mul_one, Fin.sum_univ_one, Fin.val_zero, AddMonoidAlgebra.coeff_one_zero, Nat.zero_add,
    one_mul, hankelMatrix] at hcol
  have heq (Z : F[X]) : (ε • w) Z = w (ε • Z) := by rw [map_smul]; rfl
  simp only [heq] at hcol
  rw [hcol]
  apply forall_congr'
  intro v
  have h :=
    source_affine_direction w I Da D' (X^v.val) ε (Fact.out : p.Prime).pos
  rw [← pow_mul, Nat.mul_comm v.val p] at h
  rw [h, mul_eq_zero, or_iff_right hε, add_comm, add_eq_zero_iff_eq_neg,
    hankel_column_evaluation w (I^p) hD v]

end FrobeniusRelations

/-- Replacing a short annihilating power by a common multiple costs
at most the degree of that multiple. -/
private theorem transfer_to_common_modulus (w : F[X] →ₗ[F] F)
    {B Q J : F[X]} (hJ : J ≠ 0) (hQJ : Q ∣ J) {a p s : ℕ}
    (hrel : ∀ f : F[X], f.degree < s → w (B * X^(p*a) * Q * f) = 0)
    {f : F[X]} (hf : f.degree < s-J.natDegree) :
    w (B * J * X^(p*a) * f) = 0 := by
  by_cases hf0 : f = 0
  · simp [hf0]
  obtain ⟨L,hL⟩ := hQJ
  have hQ0 : Q ≠ 0 := by intro h; exact hJ (hL.trans (by simp [h]))
  have hL0 : L ≠ 0 := by intro h; exact hJ (hL.trans (by simp [h]))
  have hdegL : L.natDegree ≤ J.natDegree := by
    rw [hL, natDegree_mul hQ0 hL0]
    exact Nat.le_add_left _ _
  have hn : f.natDegree < s-J.natDegree := by
    rw [degree_eq_natDegree hf0] at hf
    exact_mod_cast hf
  have hsm : (L*f).natDegree < s := by
    rw [natDegree_mul hL0 hf0]
    omega
  have hsmall : (L*f).degree < s := degree_le_natDegree.trans_lt (by exact_mod_cast hsm)
  have he : B * J * X^(p*a) * f = B * X^(p*a) * Q * (L*f) := by rw [hL]; ring
  rw [he]
  exact hrel _ hsmall

section SourceRetention

variable {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- After allowing for the degree of the common lcm, low Hankel rank
annihilates the full overlapping coefficient box. The hypothesis on J
is precisely the divisibility supplied by the p-th power of the
short-degree monic lcm in the manuscript. -/
theorem low_hankel_rank_annihilates_box (w : F[X] →ₗ[F] F) (B J : F[X])
    {s c j : ℕ} (hJ : J ≠ 0) (hshort : ∀ Q : F[X], Q ≠ 0 → Q.natDegree ≤ j → Q^p ∣ J)
    (hwidth : p ≤ s-J.natDegree) (hj : j<c)
    (hr : (hankelMatrix w B p s c).rank ≤ j)
    {f : F[X]} (hf : f.degree < ((s-J.natDegree)+p*(c-j-1) : ℕ)) :
    w (B*J*f) = 0 := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have hc : 0 < c-j := by omega
  refine overlapping_box_annihilation w (B*J) hp hwidth hc ?_ hf
  intro a ha z hz
  have hac : a+j<c := by omega
  obtain ⟨u,hu,hrel⟩ := matrix_consecutive_relation (hankelMatrix w B p s c) hr hac
  let Q := relationPolynomial (p := p) u
  have hQ : Q^p ∣ J := hshort Q (relationPolynomial_ne_zero hu) (relationPolynomial_natDegree_le u)
  exact transfer_to_common_modulus w hJ hQ
    (fun result hresult => hankel_relation_annihilates_box w B hac u hrel hresult) hz

/-- Rank separation for a short residue test. If a functional is
nonzero and factors through a monic modulus within the row width, a
short column relation is impossible whenever all short relation factors
and the fixed multiplier are units there. This is the finite
off-diagonal sieve test used in Chen's p. 44 and p. 59 arguments. -/
theorem hankel_rank_gt_of_short_residue_test (w : F[X] →ₗ[F] F) (B M : F[X])
    {s c j : ℕ} (hM : M.Monic) (hdegree : M.natDegree ≤ s) (hj : j<c)
    (hB : IsCoprime M B)
    (hshort : ∀ Q : F[X], Q ≠ 0 → Q.natDegree ≤ j → IsCoprime M Q)
    (hperiod : ∀ z : F[X], w (M*z) = 0) (hnonzero : w ≠ 0) :
    j < (hankelMatrix w B p s c).rank := by
  by_contra! hRank
  have hwindow : 0+j<c := by simpa using hj
  obtain ⟨u,hu,hrel⟩ :=
    matrix_consecutive_relation (hankelMatrix w B p s c) hRank hwindow
  let Q := relationPolynomial (p := p) u
  have hQn : Q ≠ 0 := relationPolynomial_ne_zero hu
  have hQd : Q.natDegree ≤ j := relationPolynomial_natDegree_le u
  have hU : IsCoprime M (B*Q^p) := hB.mul_right (hshort Q hQn hQd).pow_right
  obtain ⟨a,b,hab⟩ := hU.symm
  apply hnonzero
  apply LinearMap.ext
  intro f
  let Y := (a*f) %ₘ M
  have hY : Y.degree < s :=
    (degree_modByMonic_lt _ hM).trans_le (by rw [degree_eq_natDegree hM.ne_zero]; exact_mod_cast hdegree)
  have hzero : w ((B*Q^p)*Y) = 0 := by
    simpa only [Nat.mul_zero, pow_zero, mul_one, Q] using
      hankel_relation_annihilates_box w B hwindow u hrel hY
  have he : Y+M*((a*f) /ₘ M)=a*f := modByMonic_add_div _ _
  have hdiv : f-(B*Q^p)*Y = M*(b*f+(B*Q^p)*((a*f) /ₘ M)) := by
    calc
      _ = (a*(B*Q^p)+b*M)*f-(B*Q^p)*Y := by rw [hab, one_mul]
      _ = (B*Q^p)*(a*f-Y)+M*(b*f) := by ring
      _ = _ := by
        conv_lhs => rw [← he]
        ring
  have hh := hperiod (b*f+(B*Q^p)*((a*f) /ₘ M))
  rw [← hdiv, map_sub, hzero, sub_zero] at hh
  exact hh

end SourceRetention

/-- The p-th power of the normalized lcm of the source's short monics. -/
def shortMonicPower (p : ℕ) (shorts : Finset F[X]) : F[X] := by
  classical
  letI : NormalizedGCDMonoid F[X] := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  exact (shorts.lcm id)^p

/-- The short monic lcm used in the source absorbs powers of nonmonic
relations after taking their monic associates. -/
theorem short_power_dvd_monic_lcm {j p : ℕ} (shorts : Finset F[X])
    (hmem : ∀ Q : F[X], Q.Monic → Q.natDegree ≤ j → Q ∈ shorts)
    {Q : F[X]} (hQ : Q ≠ 0) (hd : Q.natDegree ≤ j) :
    Q^p ∣ shortMonicPower p shorts := by
  classical
  let : NormalizedGCDMonoid F[X] := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have hn : normalize Q ∈ shorts :=
    hmem _ (monic_normalize hQ) (by rw [natDegree_normalize]; exact hd)
  have hp : Q ∣ shorts.lcm id :=
    (associated_normalize Q).dvd.trans (Finset.dvd_lcm (f := id) hn)
  exact pow_dvd_pow_of_dvd hp p

/-- Exact finite directory of short monics over the coefficient field. -/
def shortMonics [Fintype F] (j : ℕ) : Finset F[X] := by
  classical
  exact (Finset.univ.image (fun u : Fin (j+1) → F => ∑ i, monomial i.val (u i))).filter
    (fun Q => Q.Monic ∧ Q.natDegree ≤ j)

@[simp] theorem mem_shortMonics [Fintype F] {j : ℕ} {Q : F[X]} :
    Q ∈ shortMonics j ↔ Q.Monic ∧ Q.natDegree ≤ j := by
  classical
  rw [shortMonics, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨Finset.mem_image.mpr ⟨fun i => Q.coeff i.val, Finset.mem_univ _, ?_⟩, h⟩
    exact (box_monomial_expansion Q
      (degree_le_natDegree.trans_lt (by exact_mod_cast (show Q.natDegree < j+1 by omega)))).symm

/-- Literal short-degree p-th-power lcm used as the period modulus. -/
def sourceShortModulus [Fintype F] (p j : ℕ) : F[X] :=
  shortMonicPower p (shortMonics j)

theorem sourceShortModulus_ne_zero [Fintype F] (p j : ℕ) :
    (sourceShortModulus (F := F) p j) ≠ 0 := by
  classical
  let : NormalizedGCDMonoid F[X] := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have h : (shortMonics (F := F) j).lcm id ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun _ hx => (mem_shortMonics.mp hx).1.ne_zero
  exact pow_ne_zero p h

theorem sourceShortModulus_dvd [Fintype F] (p : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    sourceShortModulus (F := F) p j ∣ sourceShortModulus p k := by
  classical
  let : NormalizedGCDMonoid F[X] := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have h : (shortMonics (F := F) j).lcm id ∣ (shortMonics (F := F) k).lcm id := by
    apply Finset.lcm_dvd
    intro Q hQ
    exact Finset.dvd_lcm (f := id) (mem_shortMonics.mpr
      ⟨(mem_shortMonics.mp hQ).1, (mem_shortMonics.mp hQ).2.trans hjk⟩)
  exact pow_dvd_pow_of_dvd h p

theorem dvd_sourceShortModulus [Fintype F] {p j : ℕ} {Q : F[X]}
    (hQ : Q ≠ 0) (hd : Q.natDegree ≤ j) : Q^p ∣ sourceShortModulus p j :=
  short_power_dvd_monic_lcm _ (fun _ hM hD => mem_shortMonics.mpr ⟨hM,hD⟩) hQ hd

/-- Nonzero scaling, in particular the opposite sign on Q, does not
change the source matrix rank. -/
theorem hankelMatrix_rank_smul (w : F[X] →ₗ[F] F) (B : F[X])
    {ε : F} (hε : ε ≠ 0) (p s c : ℕ) :
    (hankelMatrix (ε • w) B p s c).rank = (hankelMatrix w B p s c).rank := by
  have he : hankelMatrix (ε • w) B p s c = ε • hankelMatrix w B p s c := by
    ext i j
    rfl
  rw [he]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hε)

/-- The source X-coordinate functional obtained from the original
P-coordinate increment `P − Pₐ = I*X`. -/
def sourceXFunctional (wP : F[X] →ₗ[F] F) (I : F[X]) : F[X] →ₗ[F] F where
  toFun f := wP (I*f)
  map_add' f g := by rw [mul_add, map_add]
  map_smul' k f := by
    change wP (I * (k • f)) = k • wP (I*f)
    rw [mul_smul_comm, map_smul]

/-- Exact length conversion in the source, not a rounded comparison:
each of s and c loses ell, and the low-rank window costs p*(j+1). -/
theorem source_overlap_length {n s c p ell j d : ℕ}
    (hn : n = s+p*c) (hs : ell+d ≤ s) (hc : ell+j<c) :
    (s-ell-d)+p*(c-ell-j-1) = n-(p+1)*ell-d-p*(j+1) := by
  have h₁ : (s-ell-d)+ell+d = s := by omega
  have h₂ : (c-ell-j-1)+ell+(j+1) = c := by omega
  have he : ((s-ell-d)+p*(c-ell-j-1)) + (p+1)*ell + d + p*(j+1) = n := by
    calc
      _ = ((s-ell-d)+ell+d) + p*((c-ell-j-1)+ell+(j+1)) := by ring
      _ = _ := by rw [h₁,h₂,hn]
  omega

/-- The literal common refinement in Chen (15.2) contains every
pair-subclass annihilator modulus and has enough leading digits.
Write L = d E, J = M₀ E^p and let J₀ and J₁ be the shorter and larger
p-th-power lcm moduli, with J₀ dividing J₁. -/
theorem common_refinement_conditions (M₀ L d E J₀ J₁ : F[X]) {p j a : ℕ}
    (hL₀ : L ≠ 0) (hL : L = d*E) (hJ : J₀ ∣ J₁) :
    (M₀*E^p)^(p+1)*J₀ ∣ (M₀*L^p)^(p+1)*J₁ ∧
      (p+1)*(p*d.natDegree)+p*(j+1) ≤ (p+1)*(p*L.natDegree)+p*(j+a+1) := by
  have hdiv : M₀*E^p ∣ M₀*L^p := by
    refine ⟨d^p, ?_⟩
    rw [hL, mul_pow]
    ring
  have hd : d.natDegree ≤ L.natDegree := natDegree_le_of_dvd ⟨E,hL⟩ hL₀
  exact ⟨mul_dvd_mul (pow_dvd_pow_of_dvd hdiv _) hJ,
    add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd))
      (Nat.mul_le_mul_left _ (by omega))⟩

section LiteralSource

variable {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- The low-rank frequency in the actual source coordinates (Chen, p. 59)
vanishes on the P-box with multiplier I^(p+1)*J. Here J is the short
p-th-power lcm, `n = s+p*c`, and ell is the finite jet cost. -/
theorem low_rank_annihilates_source_P_box
    (wP : F[X] →ₗ[F] F) (I J : F[X]) {n s c ell j : ℕ}
    (hn : n=s+p*c) (hJ : J ≠ 0)
    (hshort : ∀ Q : F[X], Q ≠ 0 → Q.natDegree ≤ j → Q^p ∣ J)
    (hs : ell+J.natDegree ≤ s) (hc : ell+j<c)
    (hwidth : p ≤ s-ell-J.natDegree)
    (hRank : (hankelMatrix (sourceXFunctional wP I) (I^p) p (s-ell) (c-ell)).rank ≤ j)
    {f : F[X]} (hf : f.degree < (n-(p+1)*ell-J.natDegree-p*(j+1) : ℕ)) :
    wP (I^(p+1)*J*f) = 0 := by
  have hlength := source_overlap_length hn hs hc
  have hsmall : f.degree < (s-ell-J.natDegree+p*((c-ell)-j-1) : ℕ) := by
    rwa [hlength]
  have he :=
    low_hankel_rank_annihilates_box (sourceXFunctional wP I) (I^p) J
      hJ hshort hwidth (by omega : j<c-ell) hRank hsmall
  change wP (I*(I^p*J*f)) = 0 at he
  simpa only [pow_succ', mul_assoc] using he

/-- The common refinement keeps the entire low-rank part when its modulus
contains I^(p+1)*J and its prescribed high digits cover the original jet
cost and p*(j+1) additional places. -/
theorem low_rank_annihilates_source_refinement
    (wP : F[X] →ₗ[F] F) (I J M : F[X]) {n s c h hPlus j : ℕ}
    (hn : n=s+p*c) (hI : I ≠ 0) (hJ : J ≠ 0) (hM : M ≠ 0)
    (hshort : ∀ Q : F[X], Q ≠ 0 → Q.natDegree ≤ j → Q^p ∣ J)
    (hs : I.natDegree+h+J.natDegree ≤ s) (hc : I.natDegree+h+j<c)
    (hwidth : p ≤ s-(I.natDegree+h)-J.natDegree)
    (hRank : (hankelMatrix (sourceXFunctional wP I) (I^p) p
      (s-(I.natDegree+h)) (c-(I.natDegree+h))).rank ≤ j)
    (hMdiv : I^(p+1)*J ∣ M) (hh : (p+1)*h+p*(j+1) ≤ hPlus)
    {f : F[X]} (hf : f.degree < (n-M.natDegree-hPlus : ℕ)) :
    wP (M*f) = 0 := by
  rcases hMdiv with ⟨Z,hZ⟩
  have hZ0 : Z ≠ 0 := by
    intro hz
    exact hM (hZ.trans (by simp [hz]))
  by_cases hf0 : f = 0
  · simp [hf0]
  have hMd : M.natDegree = (p+1)*I.natDegree+J.natDegree+Z.natDegree := by
    rw [hZ, natDegree_mul (mul_ne_zero (pow_ne_zero _ hI) hJ) hZ0,
      natDegree_mul (pow_ne_zero _ hI) hJ, natDegree_pow]
  have hn' : f.natDegree < n-M.natDegree-hPlus := by
    rw [degree_eq_natDegree hf0] at hf
    exact_mod_cast hf
  have hz : (Z*f).natDegree < n-(p+1)*(I.natDegree+h)-J.natDegree-p*(j+1) := by
    rw [natDegree_mul hZ0 hf0]
    rw [Nat.mul_add]
    omega
  have hz' : (Z*f).degree < (n-(p+1)*(I.natDegree+h)-J.natDegree-p*(j+1) : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast hz)
  rw [hZ, mul_assoc]
  exact low_rank_annihilates_source_P_box wP I J hn hJ hshort hs hc hwidth hRank hz'

/-- Literal common refinement with D-subclass modulus I=M₀E^p,
L=dE, short modulus Jⱼ, and the prescribed hPlus digits. Both signs
of the P/Q direction are allowed without a different rank argument. -/
theorem low_rank_annihilates_literal_source_common_refinement [Fintype F]
    (wP : F[X] →ₗ[F] F) (M₀ L d E : F[X]) {n s c j a : ℕ}
    (hn : n=s+p*c) (hM₀ : M₀ ≠ 0) (hL₀ : L ≠ 0) (hL : L=d*E)
    {ε : F} (hε : ε ≠ 0)
    (hs : (M₀*E^p).natDegree+p*d.natDegree+(sourceShortModulus (F := F) p j).natDegree ≤ s)
    (hc : (M₀*E^p).natDegree+p*d.natDegree+j < c)
    (hwidth : p ≤ s-((M₀*E^p).natDegree+p*d.natDegree)-
      (sourceShortModulus (F := F) p j).natDegree)
    (hRank : (hankelMatrix (ε • sourceXFunctional wP (M₀*E^p)) ((M₀*E^p)^p) p
      (s-((M₀*E^p).natDegree+p*d.natDegree))
      (c-((M₀*E^p).natDegree+p*d.natDegree))).rank ≤ j)
    {f : F[X]} (hf : f.degree < (n-((M₀*L^p)^(p+1)*sourceShortModulus p (j+a)).natDegree-
      ((p+1)*(p*L.natDegree)+p*(j+a+1)) : ℕ)) :
    wP (((M₀*L^p)^(p+1)*sourceShortModulus p (j+a))*f) = 0 := by
  have hE : E ≠ 0 := fun h0 => hL₀ (hL.trans (by simp [h0]))
  rw [hankelMatrix_rank_smul _ _ hε] at hRank
  have ha : j ≤ j+a := Nat.le_add_right _ _
  obtain ⟨hdiv,hjet⟩ := common_refinement_conditions M₀ L d E
    (sourceShortModulus p j) (sourceShortModulus p (j+a)) hL₀ hL (sourceShortModulus_dvd p ha)
  exact low_rank_annihilates_source_refinement wP (M₀*E^p) (sourceShortModulus p j) _
    hn (mul_ne_zero hM₀ (pow_ne_zero _ hE)) (sourceShortModulus_ne_zero p j)
    (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hM₀ (pow_ne_zero _ hL₀))) (sourceShortModulus_ne_zero p (j+a)))
    (fun _ hQ hD => dvd_sourceShortModulus hQ hD) hs hc hwidth hRank hdiv hjet hf

end LiteralSource

end

end OddTwin.DoubleEmptyHankelSpan
