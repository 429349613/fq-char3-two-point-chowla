import Part2Core.Box
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Hankel matrices and the residue functional (Author: nap)

Infrastructure for `lem:odd-rec` of `hexagon:2612.01695v1` (L2836-2889).

For a Laurent tail `λ = ∑ a n t^{-n-1}` the paper's matrix is
`H_λ^{l₁,l₂} = (res(t^{i+j} λ))_{i<l₁, j<l₂} = (a (i+j))`.  We work with the sequence
`a : ℕ → R` directly:

* `resPair a : R[X] →ₗ[R] R` is the residue functional `f ↦ res(f λ)`, i.e. `X ^ n ↦ a n`;
  `resPair a (X ^ i * Q) = ∑ j, Q_j a (i+j)` (`resPair_X_pow_mul`) is the linear recurrence
  with characteristic polynomial `Q`, and "`λ` agrees with some `P / Q` through `L + deg Q`
  places at infinity" is exactly `∀ i < L, resPair a (X ^ i * Q) = 0`;
* `hankel a l₁ l₂` is the Hankel matrix and `hankel_mulVec` identifies its action on a
  coefficient vector `c` with `i ↦ resPair a (X ^ i * toPoly l₂ c)`;
* `IsHankelKer a l g` is orthogonality of `g` to `1, X, …, X^{l-1}`;
* `LeadingNondeg a e` is nondegeneracy of the leading `e × e` block (`det ≠ 0`, see
  `leadingNondeg_iff_det_ne_zero`), the sequence form of "the fraction `P / Q` is reduced";
* three kernel lemmas: `dvd_of_isHankelKer` (kernel elements are multiples of `Q`),
  `natDegree_add_le_of_isHankelKer` (a first discrepancy bounds their degree) and
  `resPair_X_pow_mul_mul_eq_zero` (multiples of `Q` of small degree are in the kernel);
* rank bookkeeping: `le_rank_add_of_ker_le` and `rank_add_le_of_mulVec_eq_zero`.
-/

open Polynomial

open scoped Matrix

namespace Part2Core

section CommRing

variable {R : Type*} [CommRing R]

/-- The residue functional `f ↦ res(f λ)` of `λ = ∑ a n t^{-n-1}`: the linear functional on
`R[X]` with `X ^ n ↦ a n`. -/
noncomputable def resPair (a : ℕ → R) : R[X] →ₗ[R] R where
  toFun f := f.sum fun n c => c * a n
  map_add' f g := sum_add_index f g _ (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  map_smul' r f := by
    show (r • f).sum (fun n c => c * a n) = r • f.sum (fun n c => c * a n)
    rw [sum_smul_index f r (fun n c => c * a n) (fun _ => zero_mul _), Polynomial.smul_sum]
    simp only [smul_eq_mul, mul_assoc]

theorem resPair_monomial (a : ℕ → R) (n : ℕ) (c : R) :
    resPair a (monomial n c) = c * a n :=
  sum_monomial_index c (fun n c => c * a n) (zero_mul _)

theorem resPair_X_pow (a : ℕ → R) (n : ℕ) : resPair a (X ^ n) = a n := by
  rw [← monomial_one_right_eq_X_pow, resPair_monomial, one_mul]

theorem resPair_C_mul (a : ℕ → R) (c : R) (f : R[X]) :
    resPair a (C c * f) = c * resPair a f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Expansion of the functional along the first factor. -/
theorem resPair_mul (a : ℕ → R) (h Q : R[X]) :
    resPair a (h * Q) = ∑ i ∈ h.support, h.coeff i * resPair a (X ^ i * Q) := by
  conv_lhs => rw [h.as_sum_support_C_mul_X_pow]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, resPair_C_mul]

/-- The recurrence form: `res(t^i Q λ) = ∑ j, Q_j a (i + j)`. -/
theorem resPair_X_pow_mul (a : ℕ → R) (i : ℕ) (Q : R[X]) :
    resPair a (X ^ i * Q) = ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * a (i + j) := by
  rw [mul_comm, resPair_mul, Finset.sum_subset supp_subset_range_natDegree_succ
    (fun j _ hj => by rw [notMem_support_iff.mp hj, zero_mul])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add, resPair_X_pow, add_comm]

theorem resPair_X_pow_mul_mul (a : ℕ → R) (i : ℕ) (Q s : R[X]) :
    resPair a (X ^ i * (Q * s)) =
      ∑ j ∈ s.support, s.coeff j * resPair a (X ^ (i + j) * Q) := by
  have h : X ^ i * (Q * s) = s * (X ^ i * Q) := by ring
  rw [h, resPair_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h' : X ^ j * (X ^ i * Q) = X ^ (i + j) * Q := by ring
  rw [h']

/-- Multiples `Q s` are annihilated once the recurrence holds at the exponents `j` with
`s_j ≠ 0`. -/
theorem resPair_mul_eq_zero {a : ℕ → R} {Q s : R[X]}
    (h : ∀ j, s.coeff j ≠ 0 → resPair a (X ^ j * Q) = 0) : resPair a (Q * s) = 0 := by
  rw [mul_comm, resPair_mul]
  exact Finset.sum_eq_zero fun j hj => by rw [h j (mem_support_iff.mp hj), mul_zero]

/-- Shifted form of `resPair_mul_eq_zero`. -/
theorem resPair_X_pow_mul_mul_eq_zero {a : ℕ → R} {i : ℕ} {Q s : R[X]}
    (h : ∀ j, s.coeff j ≠ 0 → resPair a (X ^ (i + j) * Q) = 0) :
    resPair a (X ^ i * (Q * s)) = 0 := by
  rw [resPair_X_pow_mul_mul]
  exact Finset.sum_eq_zero fun j hj => by rw [h j (mem_support_iff.mp hj), mul_zero]

/-- If the recurrence holds strictly below the top exponent, only the leading term of `s`
survives. -/
theorem resPair_X_pow_mul_mul_eq_leadingCoeff_mul {a : ℕ → R} {i : ℕ} {Q s : R[X]}
    (h : ∀ j < s.natDegree, resPair a (X ^ (i + j) * Q) = 0) :
    resPair a (X ^ i * (Q * s)) =
      s.leadingCoeff * resPair a (X ^ (i + s.natDegree) * Q) := by
  rw [resPair_X_pow_mul_mul, Finset.sum_eq_single s.natDegree]
  · rfl
  · intro j hj hne
    rw [h j (lt_of_le_of_ne (le_natDegree_of_mem_supp j hj) hne), mul_zero]
  · intro hs
    rw [notMem_support_iff.mp hs, zero_mul]

theorem lt_of_coeff_ne_zero_of_degree_lt {f : R[X]} {n j : ℕ} (hf : f.degree < n)
    (h : f.coeff j ≠ 0) : j < n := by
  by_contra hcon
  exact h (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hf (by exact_mod_cast not_lt.mp hcon)))

theorem degree_mul_lt {Q f : R[X]} {s n : ℕ} (hf : f.degree < s) (h : Q.natDegree + s ≤ n) :
    (Q * f).degree < n := by
  by_cases hf0 : f = 0
  · rw [hf0, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe n
  · have h1 : f.natDegree < s := (natDegree_lt_iff_degree_lt hf0).mpr hf
    have h2 : (Q * f).natDegree < n := lt_of_le_of_lt natDegree_mul_le (by omega)
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h2)

/-- `g` is orthogonal to `1, X, …, X^{l-1}`: `res(t^i g λ) = 0` for `i < l`. -/
def IsHankelKer (a : ℕ → R) (l : ℕ) (g : R[X]) : Prop :=
  ∀ i < l, resPair a (X ^ i * g) = 0

/-- Nondegeneracy of the leading `e × e` Hankel block, in kernel form: no nonzero polynomial
of degree `< e` is orthogonal to `1, X, …, X^{e-1}`. -/
def LeadingNondeg (a : ℕ → R) (e : ℕ) : Prop :=
  ∀ ρ : R[X], ρ.degree < e → IsHankelKer a e ρ → ρ = 0

/-- The `l₁ × l₂` Hankel matrix `(a (i + j))`. -/
def hankel (a : ℕ → R) (l₁ l₂ : ℕ) : Matrix (Fin l₁) (Fin l₂) R :=
  Matrix.of fun i j => a (i + j)

omit [CommRing R] in
theorem hankel_apply (a : ℕ → R) (l₁ l₂ : ℕ) (i : Fin l₁) (j : Fin l₂) :
    hankel a l₁ l₂ i j = a (i + j) := rfl

/-- The Hankel matrix acts on coefficient vectors through the residue functional. -/
theorem hankel_mulVec (a : ℕ → R) (l₁ l₂ : ℕ) (c : Fin l₂ → R) (i : Fin l₁) :
    (hankel a l₁ l₂ *ᵥ c) i = resPair a (X ^ (i : ℕ) * toPoly l₂ c) := by
  show ∑ j, hankel a l₁ l₂ i j * c j = _
  rw [toPoly_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X_pow_mul_monomial, resPair_monomial, hankel_apply, add_comm]
  exact mul_comm _ _

theorem hankel_mulVec_eq_zero_iff (a : ℕ → R) (l₁ l₂ : ℕ) (c : Fin l₂ → R) :
    hankel a l₁ l₂ *ᵥ c = 0 ↔ IsHankelKer a l₁ (toPoly l₂ c) := by
  constructor
  · intro h i hi
    have h' := congrFun h ⟨i, hi⟩
    rw [hankel_mulVec] at h'
    exact h'
  · intro h
    funext i
    rw [hankel_mulVec]
    exact h i i.2

/-- `d ↦ Q * (∑ i, d i X^i)`, read in coordinates of length `n`. -/
noncomputable def mulBox (Q : R[X]) (s n : ℕ) : (Fin s → R) →ₗ[R] (Fin n → R) where
  toFun d := coeffVec n (Q * toPoly s d)
  map_add' x y := by
    show coeffVec n (Q * toPoly s (x + y)) =
      coeffVec n (Q * toPoly s x) + coeffVec n (Q * toPoly s y)
    rw [map_add, mul_add, map_add]
  map_smul' r x := by
    show coeffVec n (Q * toPoly s (r • x)) = r • coeffVec n (Q * toPoly s x)
    rw [map_smul, mul_smul_comm, map_smul]

theorem mulBox_apply (Q : R[X]) (s n : ℕ) (d : Fin s → R) :
    mulBox Q s n d = coeffVec n (Q * toPoly s d) := rfl

theorem toPoly_mulBox {Q : R[X]} {s n : ℕ} (h : Q.natDegree + s ≤ n) (d : Fin s → R) :
    toPoly n (mulBox Q s n d) = Q * toPoly s d :=
  toPoly_coeffVec (degree_mul_lt (degree_toPoly_lt d) h)

theorem toPoly_mulBox_one {s n : ℕ} (h : s ≤ n) (d : Fin s → R) :
    toPoly n (mulBox 1 s n d) = toPoly s d := by
  rw [toPoly_mulBox (by rw [natDegree_one, zero_add]; exact h), one_mul]

theorem mulBox_injective {Q : R[X]} (hQ : Q.Monic) {s n : ℕ} (h : Q.natDegree + s ≤ n) :
    Function.Injective (mulBox Q s n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro d hd
  have h1 : Q * toPoly s d = 0 := by
    rw [← toPoly_mulBox h, hd, map_zero]
  have h2 : toPoly s d = 0 := hQ.mul_right_eq_zero_iff.mp h1
  exact toPoly_injective s (h2.trans (map_zero (toPoly s)).symm)

end CommRing

section Field

variable {k : Type*} [Field k]

/-- Kronecker's criterion in kernel form: `LeadingNondeg a e ↔ det (a (i+j))_{i,j<e} ≠ 0`. -/
theorem leadingNondeg_iff_det_ne_zero (a : ℕ → k) (e : ℕ) :
    LeadingNondeg a e ↔ (hankel a e e).det ≠ 0 := by
  constructor
  · intro hnd hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [hankel_mulVec_eq_zero_iff] at hv
    have h0 := hnd (toPoly e v) (degree_toPoly_lt v) hv
    exact hv0 (toPoly_injective e (h0.trans (map_zero (toPoly e)).symm))
  · intro hdet ρ hρdeg hρ
    by_contra hρ0
    refine hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨coeffVec e ρ, ?_, ?_⟩)
    · intro h0
      apply hρ0
      rw [← toPoly_coeffVec hρdeg, h0, map_zero]
    · rw [hankel_mulVec_eq_zero_iff, toPoly_coeffVec hρdeg]
      exact hρ

/-- **Kernel elements are multiples of `Q`.**  Let `Q` be monic with nondegenerate leading
block, `deg Q ≤ l₁`, and let the recurrence hold at the exponents `j` with `j + 1 < l₂`.
Then every `g` of degree `< l₂` orthogonal to `1, …, X^{l₁-1}` is divisible by `Q`. -/
theorem dvd_of_isHankelKer {a : ℕ → k} {Q : k[X]} (hQ : Q.Monic)
    (hnd : LeadingNondeg a Q.natDegree) {l₁ l₂ : ℕ} (he : Q.natDegree ≤ l₁)
    (hrec : ∀ j, j + 1 < l₂ → resPair a (X ^ j * Q) = 0) {g : k[X]} (hdeg : g.degree < l₂)
    (hg : IsHankelKer a l₁ g) : Q ∣ g := by
  rw [← modByMonic_eq_zero_iff_dvd hQ]
  refine hnd _ ?_ ?_
  · rw [← degree_eq_natDegree hQ.ne_zero]
    exact degree_modByMonic_lt g hQ
  · intro i hi
    have hsplit : X ^ i * (g %ₘ Q) = X ^ i * g - X ^ i * (Q * (g /ₘ Q)) := by
      have h := modByMonic_add_div g Q
      linear_combination (X ^ i) * h
    rw [hsplit, map_sub, hg i (lt_of_lt_of_le hi he), zero_sub, neg_eq_zero]
    refine resPair_X_pow_mul_mul_eq_zero fun j hj => hrec _ ?_
    have hs : g /ₘ Q ≠ 0 := fun h0 => hj (by rw [h0, coeff_zero])
    have hg0 : g ≠ 0 := fun h0 => hs (by rw [h0, zero_divByMonic])
    have h1 : g.natDegree < l₂ := (natDegree_lt_iff_degree_lt hg0).mpr hdeg
    have h2 : j ≤ g.natDegree - Q.natDegree := by
      rw [← natDegree_divByMonic g hQ]
      exact le_natDegree_of_ne_zero hj
    have h3 : Q.natDegree ≤ g.natDegree := by
      by_contra hcon
      exact hs ((divByMonic_eq_zero_iff hQ).mpr (degree_lt_degree (not_le.mp hcon)))
    omega

/-- **A first discrepancy bounds the degree.**  If the recurrence holds below `L` and fails
at `L`, a nonzero multiple `Q s` orthogonal to `1, …, X^{l₁-1}` has `deg s + l₁ ≤ L`. -/
theorem natDegree_add_le_of_isHankelKer {a : ℕ → k} {Q s : k[X]} {l₁ L : ℕ}
    (hrec : ∀ j < L, resPair a (X ^ j * Q) = 0) (hL : resPair a (X ^ L * Q) ≠ 0)
    (hs : s ≠ 0) (hsL : s.natDegree ≤ L) (hg : IsHankelKer a l₁ (Q * s)) :
    s.natDegree + l₁ ≤ L := by
  by_contra hcon
  have hi : L - s.natDegree < l₁ := by omega
  have h1 : resPair a (X ^ (L - s.natDegree) * (Q * s)) = 0 := hg _ hi
  have h3 : resPair a (X ^ (L - s.natDegree) * (Q * s)) =
      s.leadingCoeff * resPair a (X ^ (L - s.natDegree + s.natDegree) * Q) :=
    resPair_X_pow_mul_mul_eq_leadingCoeff_mul fun j hj => hrec _ (by omega)
  have h2 : L - s.natDegree + s.natDegree = L := by omega
  rw [h3, h2] at h1
  exact hL ((mul_eq_zero.mp h1).resolve_left (leadingCoeff_ne_zero.mpr hs))

/-- Rank–nullity for a matrix over a field. -/
theorem rank_add_finrank_ker {l₁ l₂ : ℕ} (A : Matrix (Fin l₁) (Fin l₂) k) :
    A.rank + Module.finrank k (LinearMap.ker A.mulVecLin) = l₂ := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun (R := k)] at h
  exact h

/-- If every solution `d` of `A (ι d) = 0` lies in the range of `ψ : k^s → k^n`, then
`n ≤ rank A + s`. -/
theorem le_rank_add_of_ker_le {l₁ l₂ n s : ℕ} (A : Matrix (Fin l₁) (Fin l₂) k)
    (ι : (Fin n → k) →ₗ[k] (Fin l₂ → k)) (ψ : (Fin s → k) →ₗ[k] (Fin n → k))
    (h : ∀ d, A *ᵥ ι d = 0 → ∃ u, ψ u = d) : n ≤ A.rank + s := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (A.mulVecLin ∘ₗ ι)
  rw [Module.finrank_fin_fun (R := k)] at h1
  have h2 : Module.finrank k (LinearMap.range (A.mulVecLin ∘ₗ ι)) ≤ A.rank :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range ι A.mulVecLin)
  have h3 : Module.finrank k (LinearMap.ker (A.mulVecLin ∘ₗ ι)) ≤ s := by
    have hle : LinearMap.ker (A.mulVecLin ∘ₗ ι) ≤ LinearMap.range ψ := by
      intro d hd
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply] at hd
      exact LinearMap.mem_range.mpr (h d hd)
    calc Module.finrank k (LinearMap.ker (A.mulVecLin ∘ₗ ι))
        ≤ Module.finrank k (LinearMap.range ψ) := Submodule.finrank_mono hle
      _ ≤ Module.finrank k (Fin s → k) := LinearMap.finrank_range_le ψ
      _ = s := Module.finrank_fin_fun (R := k)
  omega

/-- If `ψ : k^s → k^{l₂}` is injective with image in the kernel of `A`, then
`rank A + s ≤ l₂`. -/
theorem rank_add_le_of_mulVec_eq_zero {l₁ l₂ s : ℕ} (A : Matrix (Fin l₁) (Fin l₂) k)
    (ψ : (Fin s → k) →ₗ[k] (Fin l₂ → k)) (hψ : Function.Injective ψ)
    (h : ∀ d, A *ᵥ ψ d = 0) : A.rank + s ≤ l₂ := by
  have h1 := rank_add_finrank_ker A
  have h2 : s ≤ Module.finrank k (LinearMap.ker A.mulVecLin) := by
    have hle : LinearMap.range ψ ≤ LinearMap.ker A.mulVecLin := by
      intro x hx
      obtain ⟨d, rfl⟩ := LinearMap.mem_range.mp hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact h d
    calc s = Module.finrank k (Fin s → k) := (Module.finrank_fin_fun (R := k)).symm
      _ = Module.finrank k (LinearMap.range ψ) := (LinearMap.finrank_range_of_inj hψ).symm
      _ ≤ Module.finrank k (LinearMap.ker A.mulVecLin) := Submodule.finrank_mono hle
  omega

end Field

end Part2Core
