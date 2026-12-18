module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.AddCharacter.Trace
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial spaces and additive orthogonality

This module sets up the polynomial spaces, the singular series and the uniform error
in equations (1.1) and (1.2). The last section proves the finite character identity
(2.6) over an arbitrary finite field, using the canonical trace character.
-/

open Polynomial
open scoped BigOperators Classical ENNReal LaurentSeries PowerSeries

@[expose] public section

noncomputable section

namespace OddTwin

variable (F : Type*) [Field F]

/-- The additive box of polynomials of degree less than `d`, including zero. -/
abbrev V (d : ℕ) : Submodule F F[X] := Polynomial.degreeLT F d

/-- The set of monic polynomials of degree `d`. -/
def M (d : ℕ) : Set F[X] := {f | f.Monic ∧ f.natDegree = d}

/-- The set of monic irreducible polynomials of degree `d`. -/
def P (d : ℕ) : Set F[X] := {f | f ∈ M F d ∧ Irreducible f}

/-- The squarefree monic polynomials of degree `d` with all prime factors of degree greater
than `y`. -/
def Rough (d y : ℕ) : Set F[X] :=
  {f | f ∈ M F d ∧ Squarefree f ∧ ∀ π ∈ ({π : F[X] | π.Monic ∧ Irreducible π}),
    π ∣ f → y < π.natDegree}

/-- The type of all monic irreducible polynomials over `F`. -/
abbrev MonicPrime := {π : F[X] // π.Monic ∧ Irreducible π}

/-- The degree convention at zero makes the degree-zero additive box a singleton. -/
theorem mem_V_zero_iff {f : F[X]} : f ∈ V F 0 ↔ f = 0 := by
  rw [Polynomial.mem_degreeLT]
  simp

/-- Membership in the monic space is the affine translate of the additive box. -/
theorem mem_M_iff_sub_X_pow_mem_V {f : F[X]} {d : ℕ} :
    f ∈ M F d ↔ f - X ^ d ∈ V F d := by
  let e := Polynomial.monicEquivDegreeLT (R := F) d
  constructor
  · intro hf
    let ff : {p : F[X] // p.Monic ∧ p.natDegree = d} := ⟨f, hf⟩
    have he := congrArg Subtype.val (e.symm_apply_apply ff)
    change X ^ d + (e ff).val = f at he
    have hsub : f - X ^ d = (e ff).val := by
      rw [← he, add_comm, add_sub_cancel_right]
    exact hsub.symm ▸ (e ff).property
  · intro hf
    let ff : V F d := ⟨f - X ^ d, hf⟩
    have he : (e.symm ff).val = f := by
      change X ^ d + (f - X ^ d) = f
      rw [add_comm, sub_add_cancel]
    exact he ▸ (e.symm ff).property

/-- Finiteness of the additive box, using its coefficient vector of length `d`. -/
noncomputable instance fintypeV [Fintype F] (d : ℕ) : Fintype (V F d) :=
  Fintype.ofEquiv (Fin d → F) (Polynomial.degreeLTEquiv F d).symm.toEquiv

/-- The additive box has exactly `q^d` elements. -/
theorem card_V [Fintype F] (d : ℕ) : Fintype.card (V F d) = (Fintype.card F) ^ d := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv F d).toEquiv, Fintype.card_fun,
    Fintype.card_fin]

/-- Finiteness of the degree-`d` monic space. -/
noncomputable instance fintypeM [Fintype F] (d : ℕ) : Fintype (M F d) :=
  Fintype.ofEquiv (V F d) (Polynomial.monicEquivDegreeLT (R := F) d).symm

/-- The monic space has exactly `q^d` elements. -/
theorem card_M [Fintype F] (d : ℕ) : Fintype.card (M F d) = (Fintype.card F) ^ d := by
  calc
    Fintype.card (M F d) = Fintype.card (V F d) :=
      Fintype.card_congr (show (M F d) ≃ (V F d) from Polynomial.monicEquivDegreeLT d)
    _ = _ := card_V F d

/-- The unnormalized arithmetic Möbius function. Mathlib's unique-factorization
definition counts prime factors with signs on squarefree polynomials and vanishes otherwise. -/
noncomputable def moebius (f : F[X]) : ℤ := by
  classical
  exact UniqueFactorizationMonoid.moebius f

/-- Multiplication by a nonzero constant does not change the Möbius value. -/
theorem moebius_C_mul {a : F} (ha : a ≠ 0) (f : F[X]) :
    moebius F (C a * f) = moebius F f := by
  classical
  have haa : Associated f (C a * f) := by
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
    exact ⟨u, by rw [hu, mul_comm]⟩
  exact haa.moebius_eq.symm

/-- The affine map `f ↦ slope * f + h`. -/
def affine (slope : Fˣ) (h f : F[X]) : F[X] := C (slope : F) * f + h

/-- All admissible nonzero shifts, including shifts with a nonzero leading term
when `slope ≠ 1`. -/
def admissibleShift (n : ℕ) (slope : Fˣ) : Set F[X] :=
  {h | h ≠ 0 ∧ h - C (1 - (slope : F)) * X ^ n ∈ V F n}

/-- The affine map preserves the degree-`n` monic space in both directions for
every admissible shift. -/
theorem affine_mem_M_iff {n : ℕ} {slope : Fˣ} {h f : F[X]}
    (hh : h ∈ admissibleShift F n slope) :
    affine F slope h f ∈ M F n ↔ f ∈ M F n := by
  have hEq : affine F slope h f - X ^ n =
      C (slope : F) * (f - X ^ n) + (h - C (1 - (slope : F)) * X ^ n) := by
    simp only [affine, map_sub, map_one]
    ring
  rw [mem_M_iff_sub_X_pow_mem_V, mem_M_iff_sub_X_pow_mem_V, hEq,
    (V F n).add_mem_iff_left hh.2, C_mul']
  exact (V F n).smul_mem_iff_of_isUnit slope.isUnit

/-- An admissible affine map permutes all monic polynomials of degree `n`. -/
noncomputable def affineMonicEquiv {n : ℕ} {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) : (M F n) ≃ (M F n) where
  toFun f := ⟨affine F slope h f.val, (affine_mem_M_iff F hh).mpr f.property⟩
  invFun g := ⟨C ((slope⁻¹ : Fˣ) : F) * (g.val - h), (affine_mem_M_iff F hh).mp (by
    simpa only [affine, ← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      map_one, one_mul, sub_add_cancel] using g.property)⟩
  left_inv f := by
    apply Subtype.ext
    simp [affine, ← mul_assoc, ← map_mul]
  right_inv g := by
    apply Subtype.ext
    simp [affine, ← mul_assoc, ← map_mul]

section Counting

variable [Fintype F]

/-- Norm `q^deg(f)` away from zero, and zero at the zero polynomial. -/
noncomputable def polyNorm (f : F[X]) : ℕ := by
  classical
  exact if f = 0 then 0 else (Fintype.card F) ^ f.natDegree

/-- The real local Euler factor in equation (1.1). -/
noncomputable def singularLocalFactor (h : F[X]) (π : MonicPrime F) : ℝ := by
  classical
  exact if π.val ∣ h then (1 - (polyNorm F π.val : ℝ)⁻¹)⁻¹
    else 1 - ((polyNorm F π.val : ℝ) - 1)⁻¹ ^ 2

/-- The real Euler product in equation (1.1), indexed by all monic irreducibles. -/
noncomputable def singularSeries (h : F[X]) : ℝ :=
  ∏' π : MonicPrime F, singularLocalFactor F h π

/-- The pair counting function from equation (1.2). -/
noncomputable def pairCount (n : ℕ) (slope : Fˣ) (h : F[X]) : ℕ :=
  Nat.card {f : F[X] // f ∈ P F n ∧ affine F slope h f ∈ P F n}

/-- The polynomial pairs counted by `pairCount` form a finite type. -/
theorem finite_prime_pairs (n : ℕ) (slope : Fˣ) (h : F[X]) :
    Finite {f : F[X] // f ∈ P F n ∧ affine F slope h f ∈ P F n} :=
  Finite.of_injective
    (fun f => (⟨f.val, f.property.1.1⟩ : M F n))
    (fun _ _ he => Subtype.ext (congrArg (fun t : M F n => t.val) he))

/-- The normalized absolute relative error in equation (1.2). -/
noncomputable def relativeError (n : ℕ) (slope : Fˣ) (h : F[X]) : ℝ :=
  |(n : ℝ) ^ 2 * (pairCount F n slope h : ℝ) /
    ((Fintype.card F : ℝ) ^ n * singularSeries F h) - 1|

/-- The degree-`n` supremum over every unit slope and every admissible nonzero shift.
The codomain admits infinite limsups and supplies zero for an empty shift range. -/
noncomputable def uniformRelativeError (n : ℕ) : ℝ≥0∞ :=
  ⨆ (slope : Fˣ) (h : admissibleShift F n slope), ENNReal.ofReal (relativeError F n slope h)

/-- The worst-case asymptotic relative error `E(q)` in equation (1.2). -/
noncomputable def E : ℝ≥0∞ :=
  Filter.limsup (uniformRelativeError F) Filter.atTop

private theorem finite_monicPrime_dvd {h : F[X]} (hh : h ≠ 0) :
    {π : MonicPrime F | π.val ∣ h}.Finite := by
  apply Set.finite_coe_iff.mp
  let f : {π : MonicPrime F // π.val ∣ h} → Σ k : Fin (h.natDegree + 1), M F k.val :=
    fun π => ⟨⟨π.val.val.natDegree, Nat.lt_succ_of_le (π.val.property.1.natDegree_le_of_dvd hh π.property)⟩,
      ⟨π.val.val, π.val.property.1, rfl⟩⟩
  refine Finite.of_injective f ?_
  intro π ρ he
  have hval := congrArg (fun z : Σ k : Fin (h.natDegree + 1), M F k.val => z.2.val) he
  exact Subtype.ext (Subtype.ext hval)

private theorem summable_degree_weight :
    Summable (fun π : MonicPrime F => ((Fintype.card F : ℝ)⁻¹) ^ (2 * π.val.natDegree)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  let w : (Σ n : ℕ, M F n) → ℝ := fun x => q⁻¹ ^ (2 * x.1)
  have hsum : Summable w := by
    apply (summable_sigma_of_nonneg (fun x => show 0 ≤ q⁻¹ ^ (2 * x.1) by positivity)).mpr
    refine ⟨fun n => (hasSum_fintype (fun _ : M F n => q⁻¹ ^ (2*n))).summable, ?_⟩
    have hgeometric : Summable fun n : ℕ => q⁻¹ ^ n :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)
    convert hgeometric using 1
    ext n
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_M,
      Nat.cast_pow]
    change q ^ n * q⁻¹ ^ (2 * n) = q⁻¹ ^ n
    rw [show 2 * n = n + n by omega, pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (by positivity : q ≠ 0), one_pow, one_mul]
  let e : MonicPrime F → Σ n : ℕ, M F n :=
    fun π => ⟨π.val.natDegree, ⟨π.val, π.property.1, rfl⟩⟩
  exact hsum.comp_injective (i := e) fun _ _ he =>
    Subtype.ext (congrArg (fun z : Σ n : ℕ, M F n => z.2.val) he)

/-- The local factors differ absolutely summably from one for every nonzero shift. -/
theorem summable_singular_local_sub_one {h : F[X]} (hh : h ≠ 0) :
    Summable (fun π => singularLocalFactor F h π - 1) := by
  refine ((summable_degree_weight F).mul_left 4).of_norm_bounded_eventually ?_
  have hnondvd : ∀ᶠ π : MonicPrime F in Filter.cofinite, ¬ π.val ∣ h := by
    rw [Filter.eventually_cofinite]
    simpa only [not_not] using finite_monicPrime_dvd F hh
  filter_upwards [hnondvd] with π hπ
  let q : ℝ := Fintype.card F
  let d := π.val.natDegree
  have hq : 2 ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hd : d ≠ 0 := π.property.2.natDegree_pos.ne'
  have hqd : 2 ≤ q ^ d := hq.trans (le_self_pow₀ (by linarith) hd)
  have he : 1 / (q ^ d - 1) ≤ 2 / (q ^ d) :=
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  rw [one_div, div_eq_mul_inv] at he
  simp only [Real.norm_eq_abs, singularLocalFactor, hπ, ite_false, polyNorm,
    π.property.1.ne_zero, Nat.cast_pow]
  change |1 - ((q ^ d - 1)⁻¹) ^ 2 - 1| ≤ 4 * q⁻¹ ^ (2*d)
  rw [show 1 - ((q ^ d - 1)⁻¹) ^ 2 - 1 = -((q ^ d - 1)⁻¹) ^ 2 by ring,
    abs_neg, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (2 * (q ^ d)⁻¹)^2 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) he 2
    _ = _ := by rw [mul_pow, ← inv_pow, ← pow_mul, mul_comm d 2]; norm_num

/-- The Euler product in equation (1.1) converges for every nonzero shift. -/
theorem multipliable_singularLocalFactor {h : F[X]} (hh : h ≠ 0) :
    Multipliable (singularLocalFactor F h) := by
  simpa only [add_sub_cancel] using
    Real.multipliable_one_add_of_summable (summable_singular_local_sub_one F hh)

private theorem polyNorm_gt_two (hq : 2 < Fintype.card F) (π : MonicPrime F) :
    2 < (polyNorm F π.val : ℝ) := by
  have hq' : 2 < (Fintype.card F : ℝ) := by exact_mod_cast hq
  rw [polyNorm, ite_eq_right π.property.1.ne_zero, Nat.cast_pow]
  exact hq'.trans_le (le_self_pow₀ (by linarith) π.property.2.natDegree_pos.ne')

/-- Every local factor is positive once the coefficient field has at least three elements. -/
theorem singularLocalFactor_pos (hq : 2 < Fintype.card F) (h : F[X]) (π : MonicPrime F) :
    0 < singularLocalFactor F h π := by
  have ha := polyNorm_gt_two F hq π
  rw [singularLocalFactor]
  by_cases hdiv : π.val ∣ h
  · rw [ite_eq_left hdiv, inv_pos, sub_pos]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  · rw [ite_eq_right hdiv, sub_pos]
    exact pow_lt_one₀ (inv_nonneg.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ (by linarith)) (by decide)

private theorem summable_log_singularLocalFactor {h : F[X]} (hh : h ≠ 0) :
    Summable (fun π => Real.log (singularLocalFactor F h π)) := by
  simpa only [add_sub_cancel] using
    Real.summable_log_one_add_of_summable (summable_singular_local_sub_one F hh)

/-- For at least three field elements, the convergent singular series is strictly positive. -/
theorem singularSeries_pos {h : F[X]} (hq : 2 < Fintype.card F) (hh : h ≠ 0) :
    0 < singularSeries F h := by
  rw [singularSeries, ← Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq h)
    (summable_log_singularLocalFactor F hh)]
  exact Real.exp_pos _

/-- The shift `1` minimizes the singular series among all nonzero shifts when `q ≥ 3`. -/
theorem singularSeries_one_le {h : F[X]} (hq : 2 < Fintype.card F) (hh : h ≠ 0) :
    singularSeries F 1 ≤ singularSeries F h := by
  have hs₁ := summable_log_singularLocalFactor F (one_ne_zero : (1 : F[X]) ≠ 0)
  have hsh := summable_log_singularLocalFactor F hh
  simp only [singularSeries]
  rw [← Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq 1) hs₁,
    ← Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq h) hsh]
  apply Real.exp_monotone
  refine hs₁.tsum_le_tsum ?_ hsh
  intro π
  apply Real.log_le_log (singularLocalFactor_pos F hq 1 π)
  have hnot : ¬ π.val ∣ (1 : F[X]) :=
    fun hd => π.property.2.not_isUnit (isUnit_of_dvd_one hd)
  have ha := polyNorm_gt_two F hq π
  simp only [singularLocalFactor, hnot, ite_false]
  split_ifs with hd
  · have hb := inv_lt_one_of_one_lt₀ (show 1 < (polyNorm F π.val : ℝ) by linarith)
    have hc : 0 ≤ (polyNorm F π.val : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    exact (sub_le_self _ (sq_nonneg _)).trans
      ((one_le_inv₀ (by linarith)).mpr (sub_le_self _ hc))
  · rfl

end Counting

section Orthogonality

/-- The residue at infinity of `A/Q` for monic `Q`: the degree-`deg(Q)-1` coefficient
of the remainder. In positive degree this is exactly the coefficient of `X⁻¹`, since the
polynomial quotient has none and the reciprocal of a monic degree-`D` polynomial starts
with `X⁻ᴰ`. -/
noncomputable def residueCoeff (Q A : F[X]) : F :=
  (A %ₘ Q).coeff (Q.natDegree - 1)

/-- The character `e_Q(A)` of the polynomial argument, written using its residue. -/
noncomputable def residueChar (ψ : AddChar F ℂ) (Q A : F[X]) : ℂ :=
  ψ (residueCoeff F Q A)

private noncomputable def pairing (Q y : F[X]) (L : ℕ) : V F L →+ F where
  toFun ℓ := residueCoeff F Q (ℓ.val * y)
  map_zero' := by simp [residueCoeff]
  map_add' a b := by
    change residueCoeff F Q ((a.val + b.val) * y) =
      residueCoeff F Q (a.val * y) + residueCoeff F Q (b.val * y)
    simp [residueCoeff, add_mul, add_modByMonic]

private theorem degree_lt_nat_of_ne_zero {f : F[X]} (hf : f ≠ 0) {n : ℕ}
    (h : f.degree < (n : WithBot ℕ)) : f.natDegree < n := by
  rwa [degree_eq_natDegree hf, Nat.cast_lt] at h

private theorem char_pairing_is_trivial_iff (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1) (Q y : F[X]) {D d : ℕ} (hQ : Q ∈ M F D)
    (hd : d < D) (hy : y.degree < (D : WithBot ℕ)) :
    ψ.compAddMonoidHom (pairing F Q y (D - d)) = 1 ↔ y ∈ V F d := by
  have hQD : Q.degree = (D : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.1.ne_zero, hQ.2]
  have hQD' : Q.natDegree = D := hQ.2
  rw [AddChar.eq_one_iff]
  constructor
  · intro he
    by_contra hyV
    have hydeg := not_lt.mp (mt Polynomial.mem_degreeLT.mpr hyV)
    have hy0 : y ≠ 0 := by
      intro hz
      subst y
      simp at hyV
    have hyd : d ≤ y.natDegree := by
      rwa [degree_eq_natDegree hy0, Nat.cast_le] at hydeg
    have hyl : y.natDegree < D := degree_lt_nat_of_ne_zero F hy0 hy
    have hix : D - 1 - y.natDegree < D - d := by omega
    obtain ⟨c, hc⟩ := AddChar.ne_one_iff.mp hψ
    let a : F := c / y.leadingCoeff
    let ℓ : V F (D - d) := ⟨monomial (D - 1 - y.natDegree) a,
      Polynomial.monomial_coe_mem_degreeLT ⟨_, hix⟩ a⟩
    have hdeg : (ℓ.val * y).degree < (D : WithBot ℕ) := by
      apply lt_of_le_of_lt (degree_mul_le_of_le (degree_monomial_le _ _) (degree_le_natDegree : y.degree ≤ y.natDegree))
      rw [← Nat.cast_add, Nat.cast_lt]
      omega
    have hp : residueCoeff F Q (ℓ.val * y) = c := by
      rw [residueCoeff, hQD', (modByMonic_eq_self_iff hQ.1).mpr (by rwa [hQD])]
      let j := D - 1 - y.natDegree
      change (monomial j a * y).coeff (D - 1) = c
      calc
        _ = (monomial j a * y).coeff (y.natDegree + j) :=
          congrArg (fun i => (monomial j a * y).coeff i) (by dsimp [j]; omega)
        _ = c := by
          rw [coeff_monomial_mul, coeff_natDegree]
          exact div_mul_cancel₀ c (leadingCoeff_ne_zero.mpr hy0)
    exact hc (by simpa [pairing, hp] using he ℓ)
  · intro hyV ℓ
    have hl := Polynomial.mem_degreeLT.mp ℓ.property
    have hy' := Polynomial.mem_degreeLT.mp hyV
    change ψ (residueCoeff F Q (ℓ.val * y)) = 1
    suffices hz : (ℓ.val * y).degree < ((D - 1 : ℕ) : WithBot ℕ) by
      rw [residueCoeff, hQD']
      have hmod : (ℓ.val * y) %ₘ Q = ℓ.val * y := by
        apply (modByMonic_eq_self_iff hQ.1).mpr
        rw [hQD]
        exact hz.trans_le (by exact_mod_cast Nat.sub_le D 1)
      rw [hmod, coeff_eq_zero_of_degree_lt hz, ψ.map_zero_eq_one]
    by_cases hy0 : y = 0
    · simp [hy0]
    by_cases hl0 : ℓ.val = 0
    · simp [hl0]
    have hnℓ := degree_lt_nat_of_ne_zero F hl0 hl
    have hny := degree_lt_nat_of_ne_zero F hy0 hy'
    apply lt_of_le_of_lt (degree_mul_le_of_le degree_le_natDegree degree_le_natDegree)
    rw [← Nat.cast_add, Nat.cast_lt]
    omega

private theorem residue_mul_X_pow (Q : F[X]) {D d : ℕ}
    (hQ : Q ∈ M F D) (hd : d < D) (ℓ : V F (D - d)) :
    residueCoeff F Q (ℓ.val * X ^ d) = ℓ.val.coeff (D - d - 1) := by
  have hQD : Q.degree = (D : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.1.ne_zero, hQ.2]
  have hdeg : (ℓ.val * X ^ d).degree < Q.degree := by
    rw [hQD, degree_mul_X_pow]
    by_cases hl0 : ℓ.val = 0
    · simp [hl0]
    have hnl := degree_lt_nat_of_ne_zero F hl0 (Polynomial.mem_degreeLT.mp ℓ.property)
    rw [degree_eq_natDegree hl0, ← Nat.cast_add, Nat.cast_lt]
    omega
  rw [residueCoeff, hQ.2, (modByMonic_eq_self_iff hQ.1).mpr hdeg]
  rw [coeff_mul_X_pow', ite_eq_left (by omega), show D - 1 - d = D - d - 1 by omega]

variable [Fintype F]

/-- Monic-box orthogonality (2.6), valid for every nontrivial additive character.
In particular, `monic_box_orthogonality` below instantiates the canonical trace character. -/
theorem monic_box_orthogonality_of_nontrivial_char (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {Q x : F[X]} {D d : ℕ} (hQ : Q ∈ M F D) (hd : d < D) :
    (if x %ₘ Q ∈ M F d then (1 : ℂ) else 0) =
      ((Fintype.card F : ℂ) ^ (D - d))⁻¹ *
        ∑ ℓ : V F (D - d), ψ (-(ℓ.val.coeff (D - d - 1))) *
          residueChar F ψ Q (ℓ.val * x) := by
  classical
  let y : F[X] := x %ₘ Q - X ^ d
  let χ := ψ.compAddMonoidHom (pairing F Q y (D - d))
  have hQD : Q.degree = (D : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.1.ne_zero, hQ.2]
  have hy : y.degree < (D : WithBot ℕ) := by
    apply (degree_sub_le _ _).trans_lt (max_lt _ _)
    · simpa [← hQD] using degree_modByMonic_lt x hQ.1
    · simpa [degree_X_pow] using (show (d : WithBot ℕ) < (D : WithBot ℕ) by exact_mod_cast hd)
  have hχ : χ = 0 ↔ x %ₘ Q ∈ M F d := by
    rw [← AddChar.one_eq_zero, char_pairing_is_trivial_iff F ψ hψ Q y hQ hd hy]
    exact (mem_M_iff_sub_X_pow_mem_V F).symm
  have hrel (ℓ : V F (D - d)) :
      ψ (-(ℓ.val.coeff (D - d - 1))) * residueChar F ψ Q (ℓ.val * x) = χ ℓ := by
    have hrem : (ℓ.val * (x %ₘ Q)) %ₘ Q = (ℓ.val * x) %ₘ Q := by
      rw [mul_modByMonic _ (x %ₘ Q), mul_modByMonic _ x]
      congr 2
      exact (modByMonic_eq_self_iff hQ.1).mpr (degree_modByMonic_lt x hQ.1)
    have hadd : residueCoeff F Q (ℓ.val * y) =
        residueCoeff F Q (ℓ.val * (x %ₘ Q)) - residueCoeff F Q (ℓ.val * X ^ d) := by
      simp [y, residueCoeff, mul_sub, sub_modByMonic]
    have hR : residueCoeff F Q (ℓ.val * (x %ₘ Q)) = residueCoeff F Q (ℓ.val * x) := by
      rw [residueCoeff, residueCoeff, hrem]
    change _ = ψ (residueCoeff F Q (ℓ.val * y))
    rw [hadd, hR, residue_mul_X_pow F Q hQ hd ℓ, sub_eq_add_neg, ψ.map_add_eq_mul,
      residueChar, mul_comm]
  simp_rw [hrel]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [AddChar.sum_eq_ite]
  by_cases hm : x %ₘ Q ∈ M F d <;> simp [hm, hχ, card_V, hq]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The paper's standard additive character, the trace to the prime field followed
by the standard complex character of `ZMod p`. -/
noncomputable def canonicalChar : AddChar F ℂ :=
  AddChar.traceChar F (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero)

/-- Equation (2.6) for the paper's canonical trace character. -/
theorem monic_box_orthogonality {Q x : F[X]} {D d : ℕ} (hQ : Q ∈ M F D) (hd : d < D) :
    (if x %ₘ Q ∈ M F d then (1 : ℂ) else 0) =
      ((Fintype.card F : ℂ) ^ (D - d))⁻¹ *
        ∑ ℓ : V F (D - d), canonicalChar F p (-(ℓ.val.coeff (D - d - 1))) *
          residueChar F (canonicalChar F p) Q (ℓ.val * x) := by
  apply monic_box_orthogonality_of_nontrivial_char F
  · exact AddChar.traceChar_ne_one _
  · exact hQ
  · exact hd

end Orthogonality

section LaurentAtInfinity

/-- Embed polynomials in Laurent series at infinity by sending `T` to the inverse
of the Laurent-series variable. -/
noncomputable def atInfinity : F[X] →+* F⸨X⸩ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : F))

private theorem atInfinity_monomial (n : ℕ) (a : F) :
    atInfinity F (monomial n a) = HahnSeries.single (-(n : ℤ)) a := by
  unfold atInfinity
  rw [coe_eval₂RingHom, eval₂_monomial, HahnSeries.C_apply, HahnSeries.single_pow,
    HahnSeries.single_mul_single, zero_add, one_pow, mul_one]
  congr 1
  simp

/-- Under the embedding at infinity, exponent `i` of a polynomial is exponent `-i`. -/
theorem atInfinity_coeff_neg (A : F[X]) (i : ℕ) :
    (atInfinity F A).coeff (-(i : ℤ)) = A.coeff i := by
  induction A using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp [atInfinity_monomial, HahnSeries.coeff_single, coeff_monomial, Finsupp.single_apply, eq_comm]

/-- Polynomial terms do not contribute to strictly positive exponents of the
local parameter at infinity. -/
theorem atInfinity_coeff_pos (A : F[X]) {j : ℤ} (hj : 0 < j) :
    (atInfinity F A).coeff j = 0 := by
  induction A using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    rw [atInfinity_monomial, HahnSeries.coeff_single_of_ne (by omega : j ≠ -(n : ℤ))]

private theorem atInfinity_ne_zero {A : F[X]} (hA : A ≠ 0) :
    atInfinity F A ≠ 0 := by
  intro hh
  have h := atInfinity_coeff_neg F A A.natDegree
  rw [hh, coeff_natDegree, HahnSeries.coeff_zero] at h
  exact (leadingCoeff_ne_zero.mpr hA) h.symm

private theorem shift_atInfinity (A : F[X]) (D : ℕ) (hA : A.natDegree ≤ D) :
    HahnSeries.single (D : ℤ) (1 : F) * atInfinity F A =
      (((A.reflect D : F[X]) : F⟦X⟧) : F⸨X⸩) := by
  ext i
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  by_cases hi : i < 0
  · rw [ite_eq_left hi]
    have hx : i - (D : ℤ) = -(((D : ℤ) - i).toNat : ℤ) := by omega
    rw [hx, atInfinity_coeff_neg]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [ite_eq_right hi, Polynomial.coeff_coe, coeff_reflect]
    by_cases hiD : i ≤ (D : ℤ)
    · have hx : i - (D : ℤ) = -(((D : ℤ) - i).toNat : ℤ) := by omega
      rw [hx, atInfinity_coeff_neg, revAt_le (by omega : i.natAbs ≤ D)]
      congr 1
      omega
    · have hip : 0 < i - D := by omega
      rw [atInfinity_coeff_pos F A hip, revAt_eq_self_of_lt (by omega : D < i.natAbs)]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem residueCoeff_eq_laurent_atInfinity_of_degree_pos {Q : F[X]} (hQ : Q.Monic)
    (hD : 0 < Q.natDegree) (A : F[X]) :
    residueCoeff F Q A = ((atInfinity F A) / (atInfinity F Q)).coeff 1 := by
  let D := Q.natDegree
  let r := A %ₘ Q
  let a := A /ₘ Q
  let R : F⟦X⟧ := (r.reflect D : F[X])
  let W : F⟦X⟧ := (Q.reflect D : F[X])
  have hr : r.natDegree < D := natDegree_modByMonic_lt A hQ (by
    intro he
    simp [he] at hD)
  have hQ0 := atInfinity_ne_zero F hQ.ne_zero
  have hdcomp : r + Q * a = A := modByMonic_add_div A Q
  have hfun : (atInfinity F A) / (atInfinity F Q) =
      (atInfinity F r) / (atInfinity F Q) + atInfinity F a := by
    conv_lhs => rw [← hdcomp]
    rw [map_add, map_mul, add_div, mul_comm (atInfinity F Q), mul_div_cancel_right₀ _ hQ0]
  have hW : PowerSeries.constantCoeff W = 1 := by
    simp [W, Polynomial.constantCoeff_coe, hQ, D]
  have hWmul : W⁻¹ * W = 1 := by
    rw [mul_comm, PowerSeries.mul_inv_cancel _ (by simp [hW])]
  let s : F⸨X⸩ := HahnSeries.single (D : ℤ) 1
  have hs : s ≠ 0 := by simp [s, HahnSeries.single_eq_zero_iff]
  have hWr : (W : F⸨X⸩) ≠ 0 := by
    rw [← shift_atInfinity F Q D (by rfl : Q.natDegree ≤ D)]
    exact mul_ne_zero hs hQ0
  have hquot : (atInfinity F r) / (atInfinity F Q) = ((R * W⁻¹ : F⟦X⟧) : F⸨X⸩) := by
    rw [← mul_div_mul_left _ _ hs]
    change (HahnSeries.single (D : ℤ) 1 * atInfinity F r) /
      (HahnSeries.single (D : ℤ) 1 * atInfinity F Q) = _
    rw [shift_atInfinity F r D hr.le, shift_atInfinity F Q D le_rfl]
    change (R : F⸨X⸩) / (W : F⸨X⸩) = _
    apply (div_eq_iff hWr).mpr
    rw [← PowerSeries.coe_mul, mul_assoc, hWmul, mul_one]
  have hR : PowerSeries.constantCoeff R = 0 := by
    simp only [R, Polynomial.constantCoeff_coe, coeff_reflect, revAt_zero]
    exact coeff_eq_zero_of_natDegree_lt hr
  rw [hfun, hquot, HahnSeries.coeff_add, atInfinity_coeff_pos F a (by decide), add_zero]
  change residueCoeff F Q A = ((R * W⁻¹ : F⟦X⟧) : F⸨X⸩).coeff ((1 : ℕ) : ℤ)
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_one_mul,
     PowerSeries.constantCoeff_inv, hW, inv_one, mul_one, hR, mul_zero, add_zero]
  rw [show R = ((r.reflect D : F[X]) : F⟦X⟧) by rfl, Polynomial.coeff_coe]
  rw [coeff_reflect, revAt_le (by omega : 1 ≤ D)]
  rfl

/-- The coefficient of `T⁻¹` in the Laurent expansion of `A/Q` at infinity
is the top possible coefficient of the Euclidean remainder. -/
theorem residueCoeff_eq_laurent_atInfinity {Q : F[X]} (hQ : Q.Monic) (A : F[X]) :
    residueCoeff F Q A = ((atInfinity F A) / (atInfinity F Q)).coeff 1 := by
  by_cases hD : Q.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hQ hD
    simp [residueCoeff, atInfinity_coeff_pos F A (show (0 : ℤ) < 1 by decide)]
  · exact residueCoeff_eq_laurent_atInfinity_of_degree_pos F hQ (Nat.pos_of_ne_zero hD) A

variable [Fintype F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

/-- The literal Laurent-expansion version of equation (2.6) for the canonical trace character. -/
theorem monic_box_orthogonality_atInfinity {Q x : F[X]} {D d : ℕ}
    (hQ : Q ∈ M F D) (hd : d < D) :
    (if x %ₘ Q ∈ M F d then (1 : ℂ) else 0) =
      ((Fintype.card F : ℂ) ^ (D - d))⁻¹ *
        ∑ ℓ : V F (D - d), canonicalChar F p (-(ℓ.val.coeff (D - d - 1))) *
          canonicalChar F p (((atInfinity F (ℓ.val * x)) / (atInfinity F Q)).coeff 1) := by
  simpa only [residueChar, residueCoeff_eq_laurent_atInfinity F hQ.1] using
    monic_box_orthogonality F p (x := x) hQ hd

end LaurentAtInfinity

end OddTwin
