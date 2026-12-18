module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import OddTwin.Core.Basic

/-!
# Exact identities

This file contains the algebraic and finite-sum parts of the reflection, local Euler factor,
spectral obstruction, and short-divisor peeling arguments in the paper.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace OddTwin.ExactIdentities

/-- The closed residual triangle from the introduction. -/
def inResidualTriangle (u v : ℝ) : Prop :=
  1 / 3 ≤ u ∧ u ≤ v ∧ v ≤ min (4 * u - 1) ((3 - 2 * u) / 5)

/-- Proposition 2.9(1), equations (2.24)–(2.25): the six exact linear identities. -/
theorem reflection_sixfold (u v : ℝ) :
    let ρ := 1 - v
    let m := 1 - u
    let t := 1 - u - v
    let β := (u + v) / 3
    let W := 5 * v + 2 * u - 3
    β - ρ / 2 = W / 6 ∧
      m - 4 * t = W + (u - v) ∧
      ρ - 4 * t = W + 2 * (u - v) ∧
      (m - 2 * t) - β = W / 3 ∧
      v - (t + ρ / 2) = W / 2 ∧
      (m - ρ / 2) - 2 * t = W / 2 := by
  dsimp
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- All six left-hand sides in Proposition 2.9(1) are nonpositive on the residual triangle. -/
theorem reflection_thresholds_nonpositive {u v : ℝ} (h : inResidualTriangle u v) :
    let ρ := 1 - v
    let m := 1 - u
    let t := 1 - u - v
    let β := (u + v) / 3
    5 * v + 2 * u - 3 ≤ 0 ∧
      β - ρ / 2 ≤ 0 ∧
      m - 4 * t ≤ 0 ∧
      ρ - 4 * t ≤ 0 ∧
      (m - 2 * t) - β ≤ 0 ∧
      v - (t + ρ / 2) ≤ 0 ∧
      (m - ρ / 2) - 2 * t ≤ 0 := by
  have huv := h.2.1
  have hv := (le_min_iff.mp h.2.2).2
  dsimp
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The witness in Proposition 2.9(1) lies in the breach region and has both negative margins. -/
theorem reflection_breach_witness :
    let u : ℝ := 2 / 5
    let v : ℝ := 109 / 250
    let ρ := 1 - v
    let m := 1 - u
    let t := 1 - u - v
    inResidualTriangle u v ∧
      9 < 14 * u + 8 * v ∧ 3 < u + 6 * v ∧
      m - 4 * t = -(7 / 125) ∧ v - (t + ρ / 2) = -(1 / 100) := by
  norm_num [inResidualTriangle, le_min_iff]

/-- Off the third vertex of the residual triangle the unweighted prefactor is strictly positive. -/
theorem reflection_prefactor_pos {u v : ℝ} (h : inResidualTriangle u v)
    (hV₃ : (u, v) ≠ (3 / 7, 3 / 7)) :
    0 < 4 * (1 - u - v) - (1 - u) := by
  have huv := h.2.1
  have hv := (le_min_iff.mp h.2.2).2
  by_contra! hn
  have heq : u = v := by linarith
  have h₁ : u = 3 / 7 := by linarith
  exact hV₃ (Prod.ext h₁ (heq.symm.trans h₁))

/-- Adding a nonnegative contribution preserves strict positivity in the weak case. -/
theorem reflection_weak_prefactor_pos {u v a : ℝ} (h : inResidualTriangle u v)
    (hV₃ : (u, v) ≠ (3 / 7, 3 / 7)) (ha : 0 ≤ a) :
    0 < a + 4 * (1 - u - v) - (1 - u) := by
  linarith [reflection_prefactor_pos h hV₃]

/-- Equation (4.5), as an identity over any field where its displayed denominators are defined. -/
theorem polydisc_euler_factor {K : Type*} [Field K] (a b Q : K)
    (hQ : Q ≠ 0) (ha : 1 - a / Q ≠ 0) (hb : 1 - b / Q ≠ 0)
    (_hab : 1 - a * b / Q ≠ 0) :
    (1 - (a + b - a * b) / Q) / ((1 - a / Q) * (1 - b / Q) / (1 - a * b / Q)) =
      1 - a * b * (1 - a) * (1 - b) / (Q ^ 2 * (1 - a / Q) * (1 - b / Q)) := by
  have hAB := mul_ne_zero ha hb
  rw [div_div_eq_mul_div]
  apply (div_eq_iff hAB).mpr
  rw [show Q ^ 2 * (1 - a / Q) * (1 - b / Q) = Q ^ 2 * ((1 - a / Q) * (1 - b / Q)) by ring,
    ← div_div, sub_mul, sub_mul, one_mul, one_mul, div_mul_cancel₀ _ hAB]
  field_simp
  ring

/-- When one mark is full, the correction in the local Euler factor is identically zero. -/
theorem polydisc_euler_factor_full_mark {K : Type*} [Field K] (a b Q : K)
    (hQ : Q ≠ 0) (ha : 1 - a / Q ≠ 0) (hb : 1 - b / Q ≠ 0)
    (hab : 1 - a * b / Q ≠ 0) (hm : a = 1 ∨ b = 1) :
    (1 - (a + b - a * b) / Q) / ((1 - a / Q) * (1 - b / Q) / (1 - a * b / Q)) = 1 := by
  rw [polydisc_euler_factor a b Q hQ ha hb hab]
  rcases hm with ha' | hb'
  · simp [ha']
  · simp [hb']

section Spectral

variable {ι : Type*} [Fintype ι]

/-- The coordinate of the matrix with spectral decomposition
`φ diag(λ) φ†`. The basis index and coordinate index have the same cardinality. -/
noncomputable def spectralEntry (φ : ι → ι → ℂ) (ev : ι → ℂ) (x₀ x₁ : ι) : ℂ :=
  ∑ k, ev k * φ k x₁ * conj (φ k x₀)

/-- The Ramanujan eigenvalues chosen to align the phases of the selected matrix entry. -/
noncomputable def alignedEigenvalue (φ : ι → ι → ℂ) (Λ : ℝ) (x₀ x₁ k : ι) : ℂ :=
  let z := φ k x₀ * conj (φ k x₁)
  (Λ : ℂ) * (z / (‖z‖ : ℂ))

private theorem norm_mul_conj_flat (φ : ι → ι → ℂ)
    (hφ : ∀ k x, ‖φ k x‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹) (k x₀ x₁ : ι) :
    ‖φ k x₀ * conj (φ k x₁)‖ = (Fintype.card ι : ℝ)⁻¹ := by
  have hflat : ‖φ k x₀‖ = ‖φ k x₁‖ := by
    apply (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [← pow_two] using (hφ k x₀).trans (hφ k x₁).symm
  rw [norm_mul, Complex.norm_conj, ← hflat, ← pow_two, hφ]

/-- Every aligned eigenvalue has the full allowed Ramanujan modulus. -/
theorem alignedEigenvalue_norm (φ : ι → ι → ℂ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hφ : ∀ k x, ‖φ k x‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹) (k x₀ x₁ : ι) :
    ‖alignedEigenvalue φ Λ x₀ x₁ k‖ = Λ := by
  have : Nonempty ι := ⟨x₀⟩
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  unfold alignedEigenvalue
  rw [norm_mul, Complex.norm_of_nonneg hΛ, norm_div,
    Complex.norm_of_nonneg (norm_nonneg _), norm_mul_conj_flat φ hφ,
    div_self (inv_ne_zero hc.ne'), mul_one]

/-- The signed phase choice makes the selected coordinate equal to the full spectral bound. -/
theorem alignedSpectralEntry_eq (φ : ι → ι → ℂ) (Λ : ℝ)
    (hφ : ∀ k x, ‖φ k x‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹) (x₀ x₁ : ι) :
    spectralEntry φ (alignedEigenvalue φ Λ x₀ x₁) x₀ x₁ = (Λ : ℂ) := by
  have : Nonempty ι := ⟨x₀⟩
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  calc
    _ = ∑ _k : ι, (Λ : ℂ) * ((Fintype.card ι : ℂ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro k _
      let z := φ k x₀ * conj (φ k x₁)
      have hnorm : ‖z‖ = (Fintype.card ι : ℝ)⁻¹ := norm_mul_conj_flat φ hφ k x₀ x₁
      have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (hnorm ▸ inv_ne_zero hc.ne')
      have hcast : (‖z‖ : ℂ) = (Fintype.card ι : ℂ)⁻¹ := by rw [hnorm, Complex.ofReal_inv, Complex.ofReal_natCast]
      have hconj : φ k x₁ * conj (φ k x₀) = conj z := by
        simp [z, map_mul, mul_comm]
      have hphase : z / (‖z‖ : ℂ) * conj z = (‖z‖ : ℂ) := by
        calc
          _ = (z * conj z) / (‖z‖ : ℂ) := by ring
          _ = _ := by rw [Complex.mul_conj']; field_simp
      change (Λ : ℂ) * (z / (‖z‖ : ℂ)) * φ k x₁ * conj (φ k x₀) = _
      rw [mul_assoc ((Λ : ℂ) * (z / (‖z‖ : ℂ))), hconj,
        mul_assoc, hphase, hcast]
    _ = (Λ : ℂ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc' : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      field_simp

/-- Proposition 6.7: the squared Euclidean norm of the singleton-coordinate projection is
the square of the entire Ramanujan bound. -/
theorem walsh_hadamard_spectral_obstruction [DecidableEq ι] (φ : ι → ι → ℂ)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hφ : ∀ k x, ‖φ k x‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹)
    (x₀ x₁ : ι) :
    (∀ k, ‖alignedEigenvalue φ Λ x₀ x₁ k‖ ≤ Λ) ∧
      (∑ x : ι, ‖if x = x₁ then spectralEntry φ (alignedEigenvalue φ Λ x₀ x₁) x₀ x else 0‖ ^ 2) =
        Λ ^ 2 := by
  constructor
  · intro k
    exact (alignedEigenvalue_norm φ Λ hΛ hφ k x₀ x₁).le
  · simp only [apply_ite (fun z : ℂ ↦ ‖z‖ ^ 2), norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, alignedSpectralEntry_eq φ Λ hφ,
      Complex.norm_of_nonneg hΛ]

end Spectral

section ShortDivisors

open Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K] [DecidableEq K]

/-- Product of the elements of a finite set of polynomials. -/
noncomputable def factorProduct (s : Finset K[X]) : K[X] := ∏ p ∈ s, p

omit [DecidableEq K] in
private theorem factorProduct_monic {s : Finset K[X]} (hs : ∀ p ∈ s, Irreducible p ∧ Monic p) :
    (factorProduct s).Monic :=
  monic_prod_of_monic _ _ fun p hp ↦ (hs p hp).2

private theorem normalizedFactors_factorProduct {s : Finset K[X]}
    (hs : ∀ p ∈ s, Irreducible p ∧ Monic p) :
    normalizedFactors (factorProduct s) = s.val := by
  rw [show factorProduct s = s.val.prod by simp [factorProduct, Finset.prod_val],
    normalizedFactors_prod_eq _ (fun p hp ↦ (hs p hp).1)]
  calc
    _ = s.val.map id := Multiset.map_congr rfl fun p hp ↦ (hs p hp).2.normalize_eq_self
    _ = _ := Multiset.map_id _

private theorem factorProduct_injOn {s : Finset K[X]}
    (hs : ∀ p ∈ s, Irreducible p ∧ Monic p) :
    Set.InjOn factorProduct (s.powerset : Set (Finset K[X])) := by
  intro t ht u hu heq
  have ht' := Finset.mem_powerset.mp ht
  have hu' := Finset.mem_powerset.mp hu
  apply Finset.val_injective
  rw [← normalizedFactors_factorProduct (fun p hp ↦ hs p (ht' hp)),
    ← normalizedFactors_factorProduct (fun p hp ↦ hs p (hu' hp)), heq]

private theorem factors_monic_irreducible {f : K[X]} (hf : f ≠ 0)
    {p : K[X]} (hp : p ∈ (normalizedFactors f).toFinset) :
    Irreducible p ∧ Monic p :=
  by
  have h := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hp)
  exact ⟨h.1, h.2.1⟩

/-- Enumerate the monic divisors of a squarefree polynomial by subsets of its monic prime factors. -/
noncomputable def squarefreeMonicDivisors (f : K[X]) : Finset K[X] :=
  (normalizedFactors f).toFinset.powerset.image factorProduct

/-- For a squarefree input, the divisor enumeration contains exactly the monic divisors. -/
theorem mem_squarefreeMonicDivisors {f d : K[X]} (hf : Squarefree f) :
    d ∈ squarefreeMonicDivisors f ↔ d.Monic ∧ d ∣ f := by
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
    have hss := Finset.mem_powerset.mp hs
    have hp (p) (h : p ∈ s) := factors_monic_irreducible hf.ne_zero (hss h)
    refine ⟨factorProduct_monic hp, ?_⟩
    refine (dvd_iff_normalizedFactors_le_normalizedFactors
      (factorProduct_monic hp).ne_zero hf.ne_zero).mpr ?_
    rw [normalizedFactors_factorProduct hp]
    exact (Multiset.le_iff_subset s.nodup).mpr
      fun p hp ↦ Multiset.mem_toFinset.mp (hss hp)
  · rintro ⟨hd, hdf⟩
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hd.ne_zero hf.ne_zero).mp hdf
    have hn := (squarefree_iff_nodup_normalizedFactors hd.ne_zero).mp
      (Squarefree.squarefree_of_dvd hdf hf)
    refine Finset.mem_image.mpr ⟨(normalizedFactors d).toFinset, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
    · rw [show factorProduct (normalizedFactors d).toFinset = (normalizedFactors d).toFinset.val.prod
            by simp [factorProduct, Finset.prod_val],
          Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn,
          prod_normalizedFactors_eq hd.ne_zero, hd.normalize_eq_self]

private theorem moebius_factorProduct {s : Finset K[X]}
    (hs : ∀ p ∈ s, Irreducible p ∧ Monic p) :
    UniqueFactorizationMonoid.moebius (factorProduct s) = (-1) ^ s.card := by
  have hnorm := normalizedFactors_factorProduct hs
  have hsq : Squarefree (factorProduct s) :=
    (squarefree_iff_nodup_normalizedFactors (factorProduct_monic hs).ne_zero).mpr
      (hnorm.symm ▸ s.nodup)
  rw [hsq.moebius_eq]
  congr 1
  change (factors (factorProduct s)).card = s.val.card
  simpa only [normalizedFactors, Multiset.card_map] using congrArg Multiset.card hnorm

private theorem sum_powerset_card_powers {A : Type*} [DecidableEq A]
    (s : Finset A) (w : ℤ) :
    ∑ t ∈ s.powerset, w ^ t.card = (w + 1) ^ s.card := by
  simpa only [Finset.prod_const, one_pow, mul_one] using
    (Finset.prod_add (fun _ : A ↦ w) (fun _ ↦ (1 : ℤ)) s).symm

private theorem factorProduct_div {s t : Finset K[X]}
    (hs : ∀ p ∈ s, Irreducible p ∧ Monic p) (ht : t ⊆ s) :
    factorProduct s / factorProduct t = factorProduct (s \ t) := by
  have hn := (factorProduct_monic (fun p hp ↦ hs p (ht hp))).ne_zero
  have hprod : factorProduct (s \ t) * factorProduct t = factorProduct s :=
    Finset.prod_sdiff ht
  have hd : factorProduct t ∣ factorProduct s := ⟨_, by rw [← hprod, mul_comm]⟩
  apply mul_left_cancel₀ hn
  rw [EuclideanDomain.mul_div_cancel' hn hd, ← hprod, mul_comm]

/-- Polynomial Dirichlet convolution of the Möbius function with itself on squarefree inputs. -/
noncomputable def squarefreeMoebiusConvolution (f : K[X]) : ℤ :=
  ∑ d ∈ squarefreeMonicDivisors f, UniqueFactorizationMonoid.moebius d * UniqueFactorizationMonoid.moebius (f / d)

private theorem squarefreeMoebiusConvolution_factorProduct {s : Finset K[X]}
    (hs : ∀ p ∈ s, Irreducible p ∧ Monic p) :
    squarefreeMoebiusConvolution (factorProduct s) = (-2) ^ s.card := by
  rw [squarefreeMoebiusConvolution, squarefreeMonicDivisors, normalizedFactors_factorProduct hs,
    Finset.val_toFinset, Finset.sum_image (factorProduct_injOn hs)]
  calc
    _ = ∑ _t ∈ s.powerset, (-1 : ℤ) ^ s.card := by
      apply Finset.sum_congr rfl
      intro t ht'
      have ht := Finset.mem_powerset.mp ht'
      rw [factorProduct_div hs ht, moebius_factorProduct (fun p hp ↦ hs p (ht hp)),
        moebius_factorProduct (fun p hp ↦ hs p (Finset.mem_sdiff.mp hp).1), ← pow_add,
        add_comm t.card, Finset.card_sdiff_add_card_eq_card ht]
    _ = (-2) ^ s.card := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num

/-- The identity `(μ * μ) * 1 = μ` on squarefree monic polynomials. -/
theorem sum_squarefreeMoebiusConvolution {f : K[X]} (hm : f.Monic) (hf : Squarefree f) :
    ∑ d ∈ squarefreeMonicDivisors f, squarefreeMoebiusConvolution d = UniqueFactorizationMonoid.moebius f := by
  let s := (normalizedFactors f).toFinset
  have hs : ∀ p ∈ s, Irreducible p ∧ Monic p := fun _ hp ↦ factors_monic_irreducible hf.ne_zero hp
  have hfprod : factorProduct s = f := by
    have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hf
    rw [show factorProduct s = s.val.prod by simp [factorProduct, Finset.prod_val]]
    change (normalizedFactors f).toFinset.val.prod = f
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd, prod_normalizedFactors_eq hm.ne_zero,
      hm.normalize_eq_self]
  rw [squarefreeMonicDivisors, ← hfprod, moebius_factorProduct hs]
  rw [normalizedFactors_factorProduct hs, Finset.val_toFinset]
  rw [Finset.sum_image (factorProduct_injOn hs)]
  calc
    _ = ∑ t ∈ s.powerset, (-2 : ℤ) ^ t.card :=
      Finset.sum_congr rfl fun _ ht ↦
        squarefreeMoebiusConvolution_factorProduct (fun p hp ↦ hs p (Finset.mem_powerset.mp ht hp))
    _ = _ := by rw [sum_powerset_card_powers]; norm_num

/-- The negative truncated divisor-convolution weight of Lemma 6.5.
Here `cut` is the real degree cutoff `t n`. -/
noncomputable def shortDivisorWeight (cut : ℝ) (f : K[X]) : ℤ :=
  -(∑ d ∈ (squarefreeMonicDivisors f).filter (fun d ↦ (d.natDegree : ℝ) ≤ cut),
    squarefreeMoebiusConvolution d)

/-- Lemma 6.5: the long monic irreducible factor is unique and the short-divisor weight equals
the original Möbius weight. Uniqueness is stated in the degree variable `cut = t n`. -/
theorem short_divisor_long_prime_peeling {f B : K[X]} (hm : f.Monic) (hf : Squarefree f)
    (hBm : B.Monic) (hBi : Irreducible B) (hBf : B ∣ f) (cut : ℝ)
    (_hcut : 0 < cut) (hhalf : cut < (f.natDegree : ℝ) / 2)
    (hBdeg : (f.natDegree : ℝ) - cut ≤ B.natDegree) :
    shortDivisorWeight cut f = UniqueFactorizationMonoid.moebius f ∧
      ∀ P : K[X], P.Monic → Irreducible P → P ∣ f →
        (f.natDegree : ℝ) - cut ≤ P.natDegree → P = B := by
  obtain ⟨c, rfl⟩ := hBf
  have hcm := hBm.of_mul_monic_left hm
  have hcsq := hf.of_mul_right
  have hdeg : ((B * c).natDegree : ℝ) = (B.natDegree : ℝ) + c.natDegree := by
    rw [hBm.natDegree_mul hcm, Nat.cast_add]
  have hc_short : (c.natDegree : ℝ) ≤ cut := by linarith
  have hB_long : cut < (B.natDegree : ℝ) := by linarith
  have hfilter : (squarefreeMonicDivisors (B * c)).filter (fun d ↦ (d.natDegree : ℝ) ≤ cut)
      = squarefreeMonicDivisors c := by
    ext d
    rw [Finset.mem_filter, mem_squarefreeMonicDivisors hf, mem_squarefreeMonicDivisors hcsq]
    constructor
    · rintro ⟨⟨hdm, hdd⟩, hshort⟩
      have hn : ¬ B ∣ d := fun hdvd ↦ by
        have : (B.natDegree : ℝ) ≤ d.natDegree := by
          exact_mod_cast natDegree_le_of_dvd hdvd hdm.ne_zero
        linarith
      exact ⟨hdm, (hBi.isRelPrime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hdd⟩
    · rintro ⟨hdm, hdd⟩
      have hle : (d.natDegree : ℝ) ≤ c.natDegree := by
        exact_mod_cast natDegree_le_of_dvd hdd hcm.ne_zero
      exact ⟨⟨hdm, dvd_trans hdd (dvd_mul_left c B)⟩, hle.trans hc_short⟩
  constructor
  · rw [shortDivisorWeight, hfilter, sum_squarefreeMoebiusConvolution hcm hcsq,
      (squarefree_mul_iff.mp hf).1.moebius_mul, hBi.moebius_eq, neg_one_mul]
  · intro P hPm hPi hPd hPlong
    rcases (irreducible_iff_prime.mp hPi).dvd_mul.mp hPd with hpB | hpc
    · exact eq_of_monic_of_associated hPm hBm (hPi.associated_of_dvd hBi hpB)
    · have hle : (P.natDegree : ℝ) ≤ c.natDegree := by
        exact_mod_cast natDegree_le_of_dvd hpc hcm.ne_zero
      linarith

end ShortDivisors

section APMoment

open Polynomial

variable {F : Type*} [Field F]

private theorem normDegree_of_degree_lt {p : F[X]} {d : ℕ}
    (hd : 0 < d) (h : p.degree < (d : WithBot ℕ)) : p.natDegree < d := by
  by_cases hp : p = 0
  · simpa [hp] using hd
  · rwa [degree_eq_natDegree hp, Nat.cast_lt] at h

/-- Polynomial additive reciprocity at infinity, in the degree range in which the numerator over
the product has zero residue. The two inverses are represented by a Bézout pair. -/
theorem residueCoeff_reciprocity {Q A s j i : F[X]} (hQ : Q.Monic) (hA : A.Monic)
    (hQp : 0 < Q.natDegree) (hAp : 0 < A.natDegree)
    (hdeg : s.degree < ((Q.natDegree + A.natDegree - 1 : ℕ) : WithBot ℕ))
    (hBez : i * A + j * Q = 1) :
    residueCoeff F Q (s * i) = residueCoeff F A (-s * j) := by
  let u := (s * i) %ₘ Q
  let v := (s * j) %ₘ A
  have hu : u.degree < Q.degree := degree_modByMonic_lt _ hQ
  have hv : v.degree < A.degree := degree_modByMonic_lt _ hA
  have hs : s.degree < (Q * A).degree := by
    rw [degree_mul, degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree hA.ne_zero, ← Nat.cast_add]
    exact hdeg.trans_le (by exact_mod_cast Nat.sub_le (Q.natDegree + A.natDegree) 1)
  have hleft : (u * A).degree < (Q * A).degree := by
    rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_right (degree_ne_bot.mpr hA.ne_zero) hu
  have hright : (v * Q).degree < (Q * A).degree := by
    rw [mul_comm v Q, degree_mul, degree_mul]
    exact WithBot.add_lt_add_left (degree_ne_bot.mpr hQ.ne_zero) hv
  have hsmall : (u * A + v * Q - s).degree < (Q * A).degree :=
    (degree_sub_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt (max_lt hleft hright)) hs)
  obtain ⟨x, hx⟩ := dvd_modByMonic_sub (s * i) Q
  obtain ⟨y, hy⟩ := dvd_modByMonic_sub (s * j) A
  change u - s * i = Q * x at hx
  change v - s * j = A * y at hy
  have hdvd : Q * A ∣ u * A + v * Q - s := by
    refine ⟨x + y, ?_⟩
    linear_combination A * hx + Q * hy + s * hBez
  have he : u * A + v * Q = s := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hsmall)
  have hun : u.natDegree ≤ Q.natDegree - 1 := by
    have h := normDegree_of_degree_lt hQp (by simpa only [degree_eq_natDegree hQ.ne_zero] using hu)
    omega
  have hvn : v.natDegree ≤ A.natDegree - 1 := by
    have h := normDegree_of_degree_lt hAp (by simpa only [degree_eq_natDegree hA.ne_zero] using hv)
    omega
  have huc : (u * A).coeff (Q.natDegree + A.natDegree - 1) = u.coeff (Q.natDegree - 1) := by
    rw [show Q.natDegree + A.natDegree - 1 = Q.natDegree - 1 + A.natDegree by omega,
      coeff_mul_add_eq_of_natDegree_le hun le_rfl, coeff_natDegree, hA.leadingCoeff, mul_one]
  have hvc : (v * Q).coeff (Q.natDegree + A.natDegree - 1) = v.coeff (A.natDegree - 1) := by
    rw [show Q.natDegree + A.natDegree - 1 = A.natDegree - 1 + Q.natDegree by omega,
      coeff_mul_add_eq_of_natDegree_le hvn le_rfl, coeff_natDegree, hQ.leadingCoeff, mul_one]
  have hsum : u.coeff (Q.natDegree - 1) + v.coeff (A.natDegree - 1) = 0 := by
    rw [← huc, ← hvc, ← coeff_add, he, coeff_eq_zero_of_degree_lt hdeg]
  unfold residueCoeff
  rw [neg_mul, neg_modByMonic, coeff_neg]
  exact eq_neg_of_add_eq_zero_left hsum

private theorem ap_solution_remainder_eq {A Q w k r i j : F[X]} {H : ℕ}
    (hA : A.Monic) (hQ : Q.Monic) (hK : Monic k)
    (hKdeg : k.natDegree = Q.natDegree - H) (hHa : H ≤ A.natDegree)
    (hHQ : H ≤ Q.natDegree) (hH : 0 < H) (hw : w.degree < Q.degree)
    (hBez : i * A + j * Q = 1) (hEq : A * k - w = Q * r) :
    r = (-w * j) %ₘ A ∧ r.Monic ∧ r.natDegree = A.natDegree - H := by
  have hW : w.degree < (A * k).degree := by
    apply hw.trans_le
    rw [degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree (hA.mul hK).ne_zero,
      hA.natDegree_mul hK, hKdeg]
    exact_mod_cast (show Q.natDegree ≤ A.natDegree + (Q.natDegree - H) by omega)
  have hrm : r.Monic := hQ.of_mul_monic_left (hEq ▸ (hA.mul hK).sub_of_left hW)
  have hrdeg : r.natDegree = A.natDegree - H := by
    have hh := congrArg natDegree hEq
    rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hW), hA.natDegree_mul hK, hQ.natDegree_mul hrm, hKdeg] at hh
    omega
  have hdvd : A ∣ r - (-w * j) := by
    refine ⟨k * j + i * r, ?_⟩
    linear_combination -j * hEq - r * hBez
  have hrsmall : r %ₘ A = r := (modByMonic_eq_self_iff hA).2
    (degree_lt_degree (by omega))
  exact ⟨hrsmall.symm.trans (modByMonic_eq_of_dvd_sub hA hdvd), hrm, hrdeg⟩

/-- An admissible monic residue modulo the left factor corresponds to exactly one monic
cofactor in the right arithmetic progression. -/
theorem ap_monic_residue_iff_unique {A Q w i j : F[X]} {H : ℕ}
    (hA : A.Monic) (hQ : Q.Monic) (hHa : H ≤ A.natDegree) (hHQ : H ≤ Q.natDegree)
    (hH : 0 < H) (hw : w.degree < Q.degree) (hBez : i * A + j * Q = 1) :
    (-w * j) %ₘ A ∈ M F (A.natDegree - H) ↔
      ∃! k : M F (Q.natDegree - H), Q ∣ A * k.val - w := by
  let r := (-w * j) %ₘ A
  constructor
  · intro hr
    have hrm : r.Monic := hr.1
    have hrd : r.natDegree = A.natDegree - H := hr.2
    obtain ⟨c, hc⟩ := dvd_modByMonic_sub (-w * j) A
    change r - (-w * j) = A * c at hc
    have hD : A ∣ Q * r + w := by
      refine ⟨Q * c + w * i, ?_⟩
      linear_combination Q * hc - w * hBez
    obtain ⟨k, hk⟩ := hD
    have hW : w.degree < (Q * r).degree := by
      exact hw.trans_le (degree_le_of_dvd (dvd_mul_right _ _) (hQ.mul hrm).ne_zero)
    have hkm : k.Monic := hA.of_mul_monic_left (hk ▸ (hQ.mul hrm).add_of_left hW)
    have hkd : k.natDegree = Q.natDegree - H := by
      have hh := congrArg natDegree hk
      rw [natDegree_add_eq_left_of_degree_lt hW, hQ.natDegree_mul hrm, hA.natDegree_mul hkm, hrd] at hh
      omega
    refine ⟨⟨k, hkm, hkd⟩, ⟨r, ?_⟩, ?_⟩
    · change A * k - w = Q * r
      linear_combination -hk
    · rintro ⟨k', hk'm, hk'd⟩ ⟨r', hEq'⟩
      obtain ⟨hrr, _, _⟩ := ap_solution_remainder_eq hA hQ hk'm hk'd hHa hHQ hH hw hBez hEq'
      change r' = r at hrr
      apply Subtype.ext
      change k' = k
      apply mul_left_cancel₀ hA.ne_zero
      linear_combination hEq' + hk + Q * hrr
  · rintro ⟨k, ⟨r', hEq⟩, _⟩
    obtain ⟨rfl', hm', hd'⟩ :=
      ap_solution_remainder_eq hA hQ k.property.1 k.property.2 hHa hHQ hH hw hBez hEq
    exact ⟨rfl' ▸ hm', rfl' ▸ hd'⟩

open scoped Classical

/-- The coefficient of the first polynomial in a chosen Bézout identity. -/
noncomputable def bezoutLeft {A Q : F[X]} (h : IsCoprime A Q) : F[X] := h.choose

/-- The coefficient of the second polynomial in a chosen Bézout identity. -/
noncomputable def bezoutRight {A Q : F[X]} (h : IsCoprime A Q) : F[X] :=
  h.choose_spec.choose

private theorem bezoutIdentity {A Q : F[X]} (h : IsCoprime A Q) :
    bezoutLeft h * A + bezoutRight h * Q = 1 := h.choose_spec.choose_spec

private theorem coprime_of_ap_solution {A Q w k : F[X]} (hw : IsCoprime w Q)
    (hk : Q ∣ A * k - w) : IsCoprime A Q := by
  obtain ⟨i, j, h⟩ := hw
  obtain ⟨r, hEq⟩ := hk
  refine ⟨i * k, j - i * r, ?_⟩
  linear_combination h + i * hEq

/-- The centered polynomial arithmetic-progression count in equation (2.26). -/
noncomputable def apCentered [Fintype F] {a R₀ : ℕ} (H : ℕ)
    (Q : M F R₀) (w : F[X]) (α : M F a → ℂ) : ℂ :=
  (∑ A : M F a, ∑ k : M F (R₀ - H), if Q.val ∣ A.val * k.val - w then α A else 0) -
    ((Fintype.card F : ℂ) ^ H)⁻¹ * ∑ A : M F a, if IsCoprime A.val Q.val then α A else 0

/-- The unnormalized inner sum of the fourth-moment reflection kernel at zero frequency.
The omitted zero vector contributes exactly one to the character sum before weighting. -/
noncomputable def reflectionInner [Fintype F] {a R₀ : ℕ} (H : ℕ)
    (ψ : AddChar F ℂ) (Q : M F R₀) (w : F[X]) (α : M F a → ℂ) : ℂ :=
  ∑ A : M F a, if h : IsCoprime A.val Q.val then
    α A * ∑ r : V F H, if r = 0 then 0 else
      ψ (-(r.val.coeff (H - 1))) * residueChar F ψ Q.val (w * r.val * bezoutLeft h)
    else 0

private theorem ap_single_column [Fintype F] {a R₀ H : ℕ} (Q : M F R₀) (w : F[X])
    (A : M F a) (z : ℂ) (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H)
    (hw : w.degree < Q.val.degree) (hwQ : IsCoprime w Q.val) :
    (∑ k : M F (R₀ - H), if Q.val ∣ A.val * k.val - w then z else 0) =
      if hc : IsCoprime A.val Q.val then
        if (-w * bezoutRight hc) %ₘ A.val ∈ M F (a - H) then z else 0
        else 0 := by
  have hA : A.val.Monic := A.property.1
  have hAn : A.val.natDegree = a := A.property.2
  have hQ : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  by_cases hc : IsCoprime A.val Q.val
  · rw [dite_eq_left hc]
    have hb := bezoutIdentity hc
    have hh₁ : H ≤ A.val.natDegree := by simpa [hAn]
    have hh₂ : H ≤ Q.val.natDegree := by simpa [hQn]
    by_cases hhit : (-w * bezoutRight hc) %ₘ A.val ∈ M F (a - H)
    · rw [ite_eq_left hhit]
      have hu := ap_monic_residue_iff_unique hA hQ hh₁ hh₂ hH hw hb
      rw [hAn, hQn] at hu
      obtain ⟨k, hk, huniq⟩ := hu.mp hhit
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · exact ite_eq_left hk
      · intro k' _ hn
        exact ite_eq_right fun hh ↦ hn (huniq k' hh)
    · rw [ite_eq_right hhit]
      apply Finset.sum_eq_zero
      rintro k _
      refine ite_eq_right ?_
      rintro ⟨r, hr⟩
      have hk' : k.val.natDegree = Q.val.natDegree - H := by simpa [hQn] using k.property.2
      obtain ⟨he, hm, hd⟩ :=
        ap_solution_remainder_eq hA hQ k.property.1 hk' hh₁ hh₂ hH hw hb hr
      exact hhit ⟨he ▸ hm, by rw [← he, hd, hAn]⟩
  · rw [dite_eq_right hc]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ hc (coprime_of_ap_solution hwQ hk)

private theorem nonzero_monic_character_sum [Fintype F] {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : M F R₀) (w : F[X]) (A : M F a)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H)
    (hw : w.degree < Q.val.degree) (hc : IsCoprime A.val Q.val) :
    (∑ r : V F H, if r = 0 then 0 else
      ψ (-(r.val.coeff (H - 1))) * residueChar F ψ Q.val (w * r.val * bezoutLeft hc)) =
      (Fintype.card F : ℂ) ^ H *
        (if (-w * bezoutRight hc) %ₘ A.val ∈ M F (a - H) then 1 else 0) - 1 := by
  have hA : A.val.Monic := A.property.1
  have hAn : A.val.natDegree = a := A.property.2
  have hQ : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  let g : V F H → ℂ := fun r ↦ ψ (-(r.val.coeff (H - 1))) *
    residueChar F ψ A.val (r.val * (-w * bezoutRight hc))
  have h0 : g 0 = 1 := by
    simp [g, residueChar, residueCoeff, ψ.map_zero_eq_one]
  have hres (r : V F H) :
      residueChar F ψ Q.val (w * r.val * bezoutLeft hc) =
        residueChar F ψ A.val (r.val * (-w * bezoutRight hc)) := by
    have hsdeg : (w * r.val).degree <
        ((Q.val.natDegree + A.val.natDegree - 1 : ℕ) : WithBot ℕ) := by
      rw [hQn, hAn]
      have hwN : w.natDegree < R₀ := normDegree_of_degree_lt (by omega)
        (by simpa only [degree_eq_natDegree hQ.ne_zero, hQn] using hw)
      have hrN : r.val.natDegree < H := normDegree_of_degree_lt hH
        (Polynomial.mem_degreeLT.mp r.property)
      apply lt_of_le_of_lt (degree_mul_le_of_le degree_le_natDegree degree_le_natDegree)
      rw [← Nat.cast_add, Nat.cast_lt]
      omega
    unfold residueChar
    rw [residueCoeff_reciprocity hQ hA (by omega) (by omega) hsdeg (bezoutIdentity hc)]
    congr 2
    ring
  have hcomplete := monic_box_orthogonality_of_nontrivial_char F ψ hψ
    (x := -w * bezoutRight hc) A.property (show a - H < a by omega)
  rw [show a - (a - H) = H by omega] at hcomplete
  have hq : ((Fintype.card F : ℂ) ^ H) ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (Fintype.card_pos (α := F)).ne')
  have hcast := congrArg (fun x : ℂ ↦ (Fintype.card F : ℂ) ^ H * x) hcomplete
  change _ = (Fintype.card F : ℂ) ^ H * (((Fintype.card F : ℂ) ^ H)⁻¹ * ∑ r, g r) at hcast
  rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul] at hcast
  calc
    _ = ∑ r : V F H, (g r - if r = 0 then g 0 else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hres]
      by_cases hr : r = 0 <;> simp [g, hr]
    _ = (∑ r : V F H, g r) - 1 := by
      rw [Finset.sum_sub_distrib]
      simp [h0]
    _ = _ := by rw [← hcast]

/-- Pointwise reciprocity and monic-box orthogonality identify the inner reflection sum
with the centered AP count scaled by `q^H`. -/
theorem reflectionInner_eq_scaled_apCentered [Fintype F] {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : M F R₀) (w : F[X]) (α : M F a → ℂ)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H)
    (hw : w.degree < Q.val.degree) (hwQ : IsCoprime w Q.val) :
    reflectionInner H ψ Q w α = (Fintype.card F : ℂ) ^ H * apCentered H Q w α := by
  have hq : ((Fintype.card F : ℂ) ^ H) ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (Fintype.card_pos (α := F)).ne')
  rw [reflectionInner, apCentered, mul_sub, ← mul_assoc, mul_inv_cancel₀ hq,
    one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  rw [ap_single_column Q w A (α A) hHa hHR hH hw hwQ]
  by_cases hc : IsCoprime A.val Q.val
  · rw [dite_eq_left hc, dite_eq_left hc, ite_eq_left hc,
      nonzero_monic_character_sum ψ hψ Q w A hHa hHR hH hw hc]
    split <;> ring
  · simp [hc]

/-- The normalized fourth-moment reflection kernel at `J = 0`. -/
noncomputable def reflectionKernelAtZero [Fintype F] {a R₀ : ℕ} (H : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) : ℝ :=
  ((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀))⁻¹ *
    ∑ Q : M F R₀, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w ↦ IsCoprime w.val Q.val),
      ‖reflectionInner H ψ Q w.val α‖ ^ 4

private theorem scaled_fourth_moment_eq {q a H R₀ : ℕ} (hq : 0 < q) (z : ℂ) :
    ((q : ℝ) ^ (4 * (a + H) + R₀))⁻¹ * ‖(q : ℂ) ^ H * z‖ ^ 4 =
      ((q : ℝ) ^ (4 * a + R₀))⁻¹ * ‖z‖ ^ 4 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul,
    show 4 * (a + H) + R₀ = 4 * a + R₀ + H * 4 by omega, pow_add]
  field_simp

/-- Proposition 2.9(2), equation (2.26): the exact fourth Barban–Davenport–Halberstam
moment identity at zero auxiliary frequency. The separate extremal-witness claim is not used. -/
theorem ap_fourth_moment_identity [Fintype F] {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    reflectionKernelAtZero (R₀ := R₀) H ψ α =
      ((Fintype.card F : ℝ) ^ (4 * a + R₀))⁻¹ *
        ∑ Q : M F R₀,
          ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w ↦ IsCoprime w.val Q.val),
            ‖apCentered H Q w.val α‖ ^ 4 := by
  simp only [reflectionKernelAtZero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro w hw
  have hwQ := (Finset.mem_filter.mp hw).2
  have hQ : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  have hwlt : w.val.degree < Q.val.degree := by
    simpa only [degree_eq_natDegree hQ.ne_zero, hQn] using Polynomial.mem_degreeLT.mp w.property
  rw [reflectionInner_eq_scaled_apCentered ψ hψ Q w.val α hHa hHR hH hwlt hwQ]
  exact scaled_fourth_moment_eq (Fintype.card_pos (α := F)) _

/-- The adversarial weight is the indicator of a coprime left factor whose Bézout residue
lies in the prescribed degree box. The failed universal lower bound is not part of this definition. -/
noncomputable def apAdversarialWeight {a R₀ : ℕ} (H : ℕ) (Q : M F R₀) (w : F[X])
    (A : M F a) : ℂ :=
  if hc : IsCoprime A.val Q.val then
    if (-w * bezoutRight hc) %ₘ A.val ∈ M F (a - H) then 1 else 0
    else 0

/-- Number of monic pairs in the progression `A k ≡ w (mod Q)`. -/
noncomputable def apHitCount [Fintype F] (a H : ℕ) {R₀ : ℕ} (Q : M F R₀) (w : F[X]) : ℕ :=
  ∑ A : M F a, ∑ k : M F (R₀ - H), if Q.val ∣ A.val * k.val - w then 1 else 0

private theorem apAdversarialWeight_eq_column [Fintype F] {a R₀ H : ℕ} (Q : M F R₀) (w : F[X])
    (A : M F a) (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H)
    (hw : w.degree < Q.val.degree) (hwQ : IsCoprime w Q.val) :
    apAdversarialWeight H Q w A =
      ∑ k : M F (R₀ - H), if Q.val ∣ A.val * k.val - w then 1 else 0 := by
  exact (ap_single_column Q w A 1 hHa hHR hH hw hwQ).symm

/-- The exact adversarial response is `(q^H - 1)` times the actual hit count,
without an assertion that the hit count is nonzero for every modulus. -/
theorem ap_adversarial_response_eq_hits [Fintype F] {a R₀ H : ℕ} (Q : M F R₀) (w : F[X])
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H)
    (hw : w.degree < Q.val.degree) (hwQ : IsCoprime w Q.val) :
    (Fintype.card F : ℂ) ^ H * apCentered H Q w (apAdversarialWeight (a := a) H Q w) =
      ((Fintype.card F : ℂ) ^ H - 1) * (apHitCount a H Q w : ℂ) := by
  have hq : ((Fintype.card F : ℂ) ^ H) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fintype.card_pos (α := F)).ne')
  let weight := apAdversarialWeight (a := a) H Q w
  have hweight (A : M F a) : (if IsCoprime A.val Q.val then weight A else 0) = weight A := by
    by_cases hc : IsCoprime A.val Q.val <;> simp [weight, apAdversarialWeight, hc]
  have hcol (A : M F a) :
      (∑ k : M F (R₀ - H), if Q.val ∣ A.val * k.val - w then weight A else 0) = weight A := by
    rw [ap_single_column Q w A (weight A) hHa hHR hH hw hwQ]
    by_cases hc : IsCoprime A.val Q.val
    · by_cases hm : (-w * bezoutRight hc) %ₘ A.val ∈ M F (a - H) <;>
        simp_all [weight, apAdversarialWeight]
    · simp [weight, apAdversarialWeight, hc]
  have hcast : (apHitCount a H Q w : ℂ) = ∑ A : M F a, weight A := by
    simp only [apHitCount, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_congr rfl (fun A _ ↦ (apAdversarialWeight_eq_column Q w A hHa hHR hH hw hwQ).symm)
  change (Fintype.card F : ℂ) ^ H * apCentered H Q w weight = _
  simp only [apCentered, hcol, hweight]
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hq, one_mul, hcast]
  ring

private theorem ap_coprime_congr {P w Q : F[X]} (h : Q ∣ P - w) :
    IsCoprime P Q ↔ IsCoprime w Q := by
  obtain ⟨c, hc⟩ := h
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨i, j + i * c, by linear_combination h - i * hc⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i, j - i * c, by linear_combination h + i * hc⟩

/-- Number of degree-`d` monic polynomials coprime to the prescribed polynomial. -/
noncomputable def monicCoprimeCount [Fintype F] (d : ℕ) (Q : F[X]) : ℕ :=
  ∑ A : M F d, if IsCoprime A.val Q then 1 else 0

private theorem ap_sum_over_unit_residues [Fintype F] {R₀ : ℕ} (Q : M F R₀) (P : F[X]) :
    (∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w ↦ IsCoprime w.val Q.val),
      if Q.val ∣ P - w.val then (1 : ℕ) else 0) =
      if IsCoprime P Q.val then 1 else 0 := by
  have hQ : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  by_cases hP : IsCoprime P Q.val
  · let w₀ : V F R₀ := ⟨P %ₘ Q.val, Polynomial.mem_degreeLT.mpr (by
      simpa only [degree_eq_natDegree hQ.ne_zero, hQn] using degree_modByMonic_lt P hQ)⟩
    have hd : Q.val ∣ P - w₀.val := by
      obtain ⟨r, hr⟩ := dvd_modByMonic_sub P Q.val
      exact ⟨-r, by change P - P %ₘ Q.val = _; linear_combination -hr⟩
    have hw₀ : w₀ ∈ (Finset.univ : Finset (V F R₀)).filter (fun w ↦ IsCoprime w.val Q.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ap_coprime_congr hd).mp hP⟩
    rw [Finset.sum_eq_single_of_mem w₀ hw₀]
    · simp [hd, hP]
    · intro w _ hne
      refine ite_eq_right ?_
      intro h
      have hm : w.val %ₘ Q.val = w.val := (modByMonic_eq_self_iff hQ).mpr
        (by simpa only [degree_eq_natDegree hQ.ne_zero, hQn] using Polynomial.mem_degreeLT.mp w.property)
      exact hne (Subtype.ext (hm.symm.trans (modByMonic_eq_of_dvd_sub hQ h).symm))
  · rw [ite_eq_right hP]
    apply Finset.sum_eq_zero
    intro w hw
    exact ite_eq_right fun h ↦ hP ((ap_coprime_congr h).mpr (Finset.mem_filter.mp hw).2)

/-- Corrected exact double count: the sum of the hit counts over the unit residues factors
as the product of the two coprime monic counts. -/
theorem ap_sum_hit_count [Fintype F] (a H : ℕ) {R₀ : ℕ} (Q : M F R₀) :
    (∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w ↦ IsCoprime w.val Q.val),
      apHitCount a H Q w.val) =
      monicCoprimeCount a Q.val * monicCoprimeCount (R₀ - H) Q.val := by
  simp only [apHitCount, monicCoprimeCount]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [ap_sum_over_unit_residues, IsCoprime.mul_left_iff]
  by_cases hA : IsCoprime A.val Q.val <;> by_cases hk : IsCoprime k.val Q.val <;> simp [hA, hk]

/-- The modulus `X^q - X` used to disprove the unconditional positive hit count. -/
noncomputable def allLinearFactorModulus (F : Type*) [Field F] [Fintype F] : M F (Fintype.card F) :=
  ⟨X ^ Fintype.card F - X, (monic_X_pow _).sub_of_left
      (by rw [degree_X, degree_X_pow]; exact_mod_cast Fintype.one_lt_card (α := F)),
    natDegree_X_pow_sub_X (Fintype.one_lt_card (α := F))⟩

/-- Every monic linear polynomial divides the modulus in the counterexample. -/
theorem monic_linear_dvd_allLinearFactorModulus [Fintype F] (A : M F 1) :
    A.val ∣ (allLinearFactorModulus F).val := by
  change A.val ∣ (X ^ Fintype.card F - X : F[X])
  rw [A.property.1.eq_X_add_C A.property.2, ← sub_neg_eq_add, ← C_neg, dvd_iff_isRoot]
  simp [Polynomial.IsRoot, FiniteField.pow_card]

/-- For the counterexample modulus and `a = H = 1`, the centered AP count vanishes for every
unit residue, even with a completely arbitrary weight. -/
theorem ap_centered_allLinearFactorModulus_zero [Fintype F] (w : F[X])
    (hw : IsCoprime w (allLinearFactorModulus F).val) (α : M F 1 → ℂ) :
    apCentered 1 (allLinearFactorModulus F) w α = 0 := by
  let Q := allLinearFactorModulus F
  have hn (A : M F 1) : ¬ IsCoprime A.val Q.val := by
    intro hc
    have hu := hc.isUnit_of_dvd (monic_linear_dvd_allLinearFactorModulus A)
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [A.property.2] at hdeg
    exact Nat.one_ne_zero hdeg
  have hz : (∑ A : M F 1, ∑ k : M F (Fintype.card F - 1),
      if Q.val ∣ A.val * k.val - w then α A else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro A _
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right fun hh ↦ hn A (coprime_of_ap_solution hw hh)
  rw [apCentered, hz]
  simp [Q, hn]

end APMoment

section IrreducibleModulus
open scoped Classical

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

/-- The counterexample modulus is itself squarefree, so imposing squarefreeness alone does not
repair the original universal witness claim. -/
theorem allLinearFactorModulus_squarefree : Squarefree (allLinearFactorModulus F).val := by
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def]
  change IsCoprime (X ^ Fintype.card F - X : F[X])
    (derivative (X ^ Fintype.card F - X))
  rw [derivative_sub, derivative_X, derivative_X_pow, Nat.cast_card_eq_zero F, C_0,
    zero_mul, zero_sub]
  exact isCoprime_one_right.neg_right


private theorem monicCoprimeCount_lt_degree {d R₀ : ℕ} (Q : M F R₀)
    (hQ : Irreducible Q.val) (hd : d < R₀) :
    monicCoprimeCount d Q.val = (Fintype.card F) ^ d := by
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  have hc (A : M F d) : IsCoprime A.val Q.val := by
    rw [isCoprime_comm, hQ.coprime_iff_not_dvd]
    intro hdvd
    have hle := natDegree_le_of_dvd hdvd A.property.1.ne_zero
    have hAd : A.val.natDegree = d := A.property.2
    omega
  simp only [monicCoprimeCount, hc, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, mul_one, card_M]

private noncomputable def monicMultiplesEquiv {d R₀ : ℕ} (Q : M F R₀) (hd : R₀ ≤ d) :
    M F (d - R₀) ≃ {A : M F d // Q.val ∣ A.val} := by
  have hQm : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  let f (k : M F (d - R₀)) : {A : M F d // Q.val ∣ A.val} := by
    have hk : k.val.Monic ∧ k.val.natDegree = d - R₀ := k.property
    refine ⟨⟨Q.val * k.val, hQm.mul hk.1, ?_⟩, dvd_mul_right _ _⟩
    rw [hQm.natDegree_mul hk.1, hQn, hk.2]
    omega
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v h
    have heq := congrArg (fun A : {A : M F d // Q.val ∣ A.val} ↦ A.val.val) h
    change Q.val * u.val = Q.val * v.val at heq
    exact Subtype.ext (mul_left_cancel₀ hQm.ne_zero heq)
  · rintro ⟨A, k, hk⟩
    have hAk : A.val.Monic ∧ A.val.natDegree = d := A.property
    have hkm := hQm.of_mul_monic_left (hk ▸ hAk.1)
    have hkd : k.natDegree = d - R₀ := by
      have heq := congrArg natDegree hk
      rw [hAk.2, hQm.natDegree_mul hkm, hQn] at heq
      omega
    exact ⟨⟨k, hkm, hkd⟩, Subtype.ext (Subtype.ext hk.symm)⟩

private theorem monicCoprimeCount_ge_degree {d R₀ : ℕ} (Q : M F R₀)
    (hQ : Irreducible Q.val) (hd : R₀ ≤ d) :
    monicCoprimeCount d Q.val = (Fintype.card F) ^ d - (Fintype.card F) ^ (d - R₀) := by
  have heq (A : M F d) : IsCoprime A.val Q.val ↔ ¬ Q.val ∣ A.val :=
    isCoprime_comm.trans hQ.coprime_iff_not_dvd
  simp only [monicCoprimeCount, heq, ← Finset.sum_filter]
  rw [← Finset.card_eq_sum_ones, ← Fintype.card_subtype, Fintype.card_subtype_compl,
    ← Fintype.card_congr (monicMultiplesEquiv Q hd), card_M, card_M]

private theorem unitResidueCard_irreducible {R₀ : ℕ} (Q : M F R₀) (hQ : Irreducible Q.val) :
    ((Finset.univ : Finset (V F R₀)).filter (fun w ↦ IsCoprime w.val Q.val)).card =
      (Fintype.card F) ^ R₀ - 1 := by
  have hQm : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  have hU : ((Finset.univ : Finset (V F R₀)).filter (fun w ↦ IsCoprime w.val Q.val)) =
      (Finset.univ.erase 0 : Finset (V F R₀)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      isCoprime_comm (x := w.val), hQ.coprime_iff_not_dvd]
    constructor
    · intro hd hw
      subst w
      exact hd (dvd_zero _)
    · intro hw hd
      have hlt : w.val.degree < Q.val.degree := by
        simpa only [degree_eq_natDegree hQm.ne_zero, hQn] using Polynomial.mem_degreeLT.mp w.property
      exact hw (Subtype.ext (eq_zero_of_dvd_of_degree_lt hd hlt))
  rw [hU, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_V]

/-- Corrected existence statement: if the modulus is irreducible, some unit residue has
at least `q^(a-H)` hits. No comparable conclusion is true for every squarefree modulus. -/
theorem exists_ap_hit_count_irreducible {a H R₀ : ℕ} (Q : M F R₀)
    (hQ : Irreducible Q.val) (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    ∃ w : V F R₀, IsCoprime w.val Q.val ∧ (Fintype.card F) ^ (a - H) ≤ apHitCount a H Q w.val := by
  let U := (Finset.univ : Finset (V F R₀)).filter (fun w ↦ IsCoprime w.val Q.val)
  let q := Fintype.card F
  have hcard : U.card = q ^ R₀ - 1 := unitResidueCard_irreducible Q hQ
  have hK : monicCoprimeCount (R₀ - H) Q.val = q ^ (R₀ - H) :=
    monicCoprimeCount_lt_degree Q hQ (by omega)
  have hMean : U.card * q ^ (a - H) ≤ monicCoprimeCount a Q.val * q ^ (R₀ - H) := by
    rw [hcard]
    by_cases ha : a < R₀
    · rw [monicCoprimeCount_lt_degree Q hQ ha, ← pow_add,
        show a + (R₀ - H) = R₀ + (a - H) by omega, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · rw [monicCoprimeCount_ge_degree Q hQ (Nat.le_of_not_gt ha), Nat.sub_mul, Nat.sub_mul, one_mul,
        ← pow_add, ← pow_add, ← pow_add,
        show a + (R₀ - H) = R₀ + (a - H) by omega,
        show a - R₀ + (R₀ - H) = a - H by omega]
  by_contra! hn
  have hPos : 0 < R₀ := by omega
  have hU : U.Nonempty := by
    let oneRep : V F R₀ := ⟨1, Polynomial.mem_degreeLT.mpr (by
      rw [degree_one]; exact_mod_cast hPos)⟩
    exact ⟨oneRep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCoprime_one_left⟩⟩
  have hlt : (∑ w ∈ U, apHitCount a H Q w.val) < ∑ _w ∈ U, q ^ (a - H) :=
    Finset.sum_lt_sum_of_nonempty hU (fun w hw ↦ hn w (Finset.mem_filter.mp hw).2)
  rw [show (∑ w ∈ U, apHitCount a H Q w.val) = _ from ap_sum_hit_count a H Q,
    hK, Finset.sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hMean) hlt

/-- Corrected explicit lower bound for the adversarial weight at an irreducible modulus.
In the source notation the right-hand side is `q^a (1 - q^(-H))`. -/
theorem exists_ap_adversarial_response_lower_irreducible {a H R₀ : ℕ} (Q : M F R₀)
    (hQ : Irreducible Q.val) (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    ∃ w : V F R₀, IsCoprime w.val Q.val ∧
      ((Fintype.card F : ℝ) ^ H - 1) * (Fintype.card F : ℝ) ^ (a - H) ≤
        ‖(Fintype.card F : ℂ) ^ H * apCentered H Q w.val (apAdversarialWeight (a := a) H Q w.val)‖ := by
  obtain ⟨w, hw, hhit⟩ := exists_ap_hit_count_irreducible Q hQ hHa hHR hH
  refine ⟨w, hw, ?_⟩
  have hQm : Q.val.Monic := Q.property.1
  have hQn : Q.val.natDegree = R₀ := Q.property.2
  have hW : w.val.degree < Q.val.degree := by
    simpa only [degree_eq_natDegree hQm.ne_zero, hQn] using Polynomial.mem_degreeLT.mp w.property
  have hq : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Fintype.card_pos (α := F))
  have hq' : 0 ≤ ((Fintype.card F : ℝ) ^ H - 1) := sub_nonneg.mpr (one_le_pow₀ hq)
  rw [ap_adversarial_response_eq_hits Q w.val hHa hHR hH hW hw, norm_mul, Complex.norm_natCast]
  have hcast : (Fintype.card F : ℂ) ^ H - 1 = ((((Fintype.card F : ℝ) ^ H - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [hcast, Complex.norm_of_nonneg hq']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhit) hq'

end IrreducibleModulus

end OddTwin.ExactIdentities
