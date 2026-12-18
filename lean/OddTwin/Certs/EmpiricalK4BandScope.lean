module

public import OddTwin.Certs.K4BreachAndHyperbolaPolytope
public import OddTwin.Certs.EmpiricalRoughBandBudget
public import OddTwin.Certs.QuadratureUniversalLogAffine
import Mathlib.Tactic

/-! Scope of the actual source K4 exponent on the failed signed band.
All exponents here are normalized degree arithmetic, not a proof
that a weighted source expectation has been reduced to that kernel. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.K4Scope

open OddTwin.Certs.Polytope

/-- The paper's fourth-power prefactor for monic completion. -/
def fourthPrefactor (a H M : ℚ) := a+4*H-M

/-- A positive auxiliary reflection-average parameter cannot help if
one merely bounds a single fixed member by the sum of all members:
that operation spends J units of exponent. -/
theorem tau_aux_budget_no_free_gain (a H R J : ℚ) (hJ : 0 ≤ J) :
    tauFull a H R J ≤ tauFull a H R 0+J := by
  unfold tauFull
  have hs : min (4*H) (min (2*(a+H)-R) (R+H-a+J)) ≤
      min (4*H+J) (min (2*(a+H)-R+J) (R+H-a+J)) :=
    min_le_min (le_add_of_nonneg_right hJ) (min_le_min (le_add_of_nonneg_right hJ) le_rfl)
  have hshift : min (4*H+J) (min (2*(a+H)-R+J) (R+H-a+J)) =
      min (4*H) (min (2*(a+H)-R) (R+H-a))+J := by
    rw [min_add_add_right, min_add_add_right]
  rw [hshift] at hs
  calc
    _ ≤ max (0+J) (min (4*H) (min (2*(a+H)-R) (R+H-a))+J) :=
      max_le_max (by simpa only [zero_add] using hJ) hs
    _ = _ := by rw [max_add_add_right,add_zero]

/-- With the true smallest prime as left mark, the unchanged
Parseval branch rules out K4 saving for every possible denominator
split and every auxiliary J. -/
theorem direct_minimum_k4_gap (e s a J : ℚ) (he : e ≤ 1/3) (hs : s ≤ 1/2)
    (ha : 0 ≤ a) (haM : a ≤ 1-s) :
    tauFull a (1-s-e) (1-e) J ≤ fourthPrefactor a (1-s-e) (1-s)-(1-3*e) := by
  unfold tauFull fourthPrefactor
  refine max_le (by linarith only [he,hs,ha]) ?_
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [haM]))

/-- The actual earlier-layer cutoff forces a strictly positive
deficit, not a tangency of the direct minimum-prime substitution. -/
theorem ordered_band_direct_minimum_k4_deficit (u e s a J ε h : ℚ)
    (hu : 1/3 ≤ u) (hs : s ≤ 1/2)
    (he : e ≤ 1-2*u-ε-4*h) (hε : 0 < ε) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (haM : a ≤ 1-s) :
    tauFull a (1-s-e) (1-e) J+3*(ε+4*h) ≤
      fourthPrefactor a (1-s-e) (1-s) := by
  have hel : e ≤ 1/3 := by linarith only [hu,he,hε,hh]
  have hg := direct_minimum_k4_gap e s a J hel hs ha haM
  linarith only [hg,hu,he]

/-- Exponent obtained before the fourth-moment saving, after a
fourth-power Hölder with modulus degree R and total other outer
degree B. Here the full sample capacity is one.
The kernel normalization supplies 4(a+H)+R, and completion
supplies −4(1+H). -/
def fourthOuterBudget (a H R B : ℚ) : ℚ :=
  3*(R+B)+4*(a+H)+R-4*(1+H)

/-- Completing the original mark while W is fixed gives the original
frequency length H=1−u−v, not the smaller 1−u−ω−v. For any fixed
W the exponent is lower by 3ω; a triangle bound over q^(ωn) W's
spends 4ω in the fourth power. Fusing W into B' instead costs no
extra exponent beyond the original prefactor. -/
theorem fixed_union_vs_fused_budgets (u v ω a : ℚ) :
    let H := 1-u-v
    let R := 1-v
    let M := 1-u-ω
    let F := fourthPrefactor a H (1-u)
    fourthOuterBudget a H R (M-a) = F-3*ω ∧
    fourthOuterBudget a H R (M-a)+4*ω = F+ω ∧
    fourthOuterBudget a H R (ω+M-a) = F := by
  dsimp [fourthOuterBudget,fourthPrefactor]
  exact ⟨by ring,by ring,by ring⟩

/-- Full-K4 numerical criterion after exact outer fusion. In
particular the first two strict endpoints are tested on the
smaller actual residual mass 1−u−ω, but the RHS exponent retains
the original 1−u. -/
theorem fused_denominator_window (u v ω a : ℚ)
    (hv : v < 1/2) (huv : u ≤ v) (hω : 0 ≤ ω)
    (hlo : ω < u+6*v-3) (hhi : 9 < 14*u+8*v+6*ω)
    (ha : (1-u-ω)/2 ≤ a) (ha' : a ≤ 1-u-ω-(u+v)/3) :
    let H := 1-u-v
    let R := 1-v
    let M₀ := 1-u
    let B := M₀-a
    0 < H ∧ H < a ∧ B < R ∧
      fourthPrefactor a H M₀ < tauFull a H R 0 := by
  dsimp only
  have hu : 0 < u := by linarith only [hv,hω,hlo]
  refine ⟨by linarith only [hv,huv],by linarith only [ha,hlo,hv],
    by linarith only [ha,hlo,hv],?_⟩
  unfold fourthPrefactor tauFull
  exact (lt_min (by linarith only [ha',hω,hu,hv,hlo])
    (lt_min (by linarith only [ha,hlo]) (by linarith only [ha',hhi]))).trans_le (le_max_right _ _)

/-- If an actual selected subproduct of mass δ can legitimately be
put into the inner multiplicative denominator, it transfers exactly
δ units between the two endpoint budgets. This is a numerical
statement; it does not assert that an arbitrary real δ occurs as a
divisor degree or that the weighted completion is admissible. -/
theorem distributed_selected_window (u v ω δ a : ℚ)
    (hu : 1/3 ≤ u) (hv : v < 1/2) (huv : u ≤ v) (hδω : δ ≤ ω)
    (hlo : ω-2*δ < u+6*v-3) (hhi : 9 < 14*u+8*v+6*(ω-δ))
    (ha : (1-u-ω)/2 ≤ a) (ha' : a ≤ 1-u-ω-(u+v)/3) :
    let H := 1-u-v
    let R := 1-v
    let M₀ := 1-u
    H < a+δ ∧ M₀-(a+δ) < R ∧
      fourthPrefactor (a+δ) H M₀ < tauFull (a+δ) H R 0 := by
  dsimp only
  refine ⟨by linarith only [ha,hlo,hv],by linarith only [ha,hlo,hv],?_⟩
  unfold fourthPrefactor tauFull
  have huv' : 0 < u+v := by linarith only [hu,huv]
  exact (lt_min (by linarith only [ha',hδω,huv'])
    (lt_min (by linarith only [ha,hlo]) (by linarith only [ha',hhi]))).trans_le (le_max_right _ _)

/-- Even granting the base formula in the full-length R range,
blindly substituting H=R for the extra modes cannot certify saving
via the current prefactor. This does not bound the actual weighted
long-mode error from below. -/
theorem full_range_base_substitution_fails (a R M : ℚ)
    (ha : a < R) (hM : M < 2*R) :
    0 < fourthPrefactor a R M + max (-4*R) (R-3*a-R) := by
  have hle := le_max_right (-4*R) (R-3*a-R)
  unfold fourthPrefactor
  linarith only [ha,hM,hle]

/-- A fixed retained box in which the exact budget of outer fusion fits
with positive margin even though the printed unmodified upper breach
cut fails. The box includes a genuine failed-margin band of fixed
positive width; this certifies only the degree inequalities. -/
theorem fixed_width_fused_window
    (u v ω e : ℚ)
    (hu : 3849/10000 ≤ u ∧ u ≤ 3851/10000)
    (hv : 4409/10000 ≤ v ∧ v ≤ 4411/10000)
    (hω : 199/10000 ≤ ω ∧ ω ≤ 201/10000)
    (he : 1999/10000 ≤ e ∧ e ≤ 2001/10000) :
    let d := 1-2*u
    let Δ := d/50
    let s := u+ω
    let ε : ℚ := 1/200
    let H := 1-u-v
    let R := 1-v
    let M₀ := 1-u
    let M := M₀-ω
    InRem u v ∧ ¬ InBreach u v ∧
    d-ε-2*(Δ+5*Δ) ≤ e ∧ e < d-ε-4*Δ ∧ 1+1/200 < e+2*s ∧
    s < v ∧ u+2*(5*Δ) < 1/2 ∧
    M/2 < M-(u+v)/3 ∧
    (∀ a, M/2 ≤ a → a ≤ M-(u+v)/3 →
      H < a ∧ M₀-a < R ∧
      fourthPrefactor a H M₀+1/200 < tauFull a H R 0) := by
  rcases hu with ⟨huL,huU⟩
  rcases hv with ⟨hvL,hvU⟩
  rcases hω with ⟨hwL,hwU⟩
  rcases he with ⟨heL,heU⟩
  dsimp only
  refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,?_ ,
    by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  · intro hh
    linarith only [hh.2.1,huU,hvU]
  · intro a ha ha'
    refine ⟨by linarith,by linarith,?_⟩
    unfold fourthPrefactor tauFull
    exact (lt_min (by linarith) (lt_min (by linarith) (by linarith))).trans_le (le_max_right _ _)

/-- At the center of the useful degree-budget box the actual source's
logarithmic mark kernel is nonzero. The exact universal target is
not replaced by a numerical certificate value. -/
theorem fused_window_actual_log_kernel :
    UniversalLogGrid.globalKernel (385/1000) (441/1000) = -(549666/10^9 : ℝ) := by
  rw [UniversalLogGrid.globalKernel,
    UniversalLogGrid.globalMark_zero_of_switch_le (by norm_num : (3/8 : ℝ) ≤ 385/1000),
    UniversalLogGrid.globalMark_zero_of_switch_le (by norm_num : (3/8 : ℝ) ≤ 441/1000),
    UniversalLogGrid.model_coefficients.1,UniversalLogGrid.model_coefficients.2]
  norm_num

/-- Ordered high-mass rows have more favorable literal one-prime
degree inequalities than the global pre-breach sufficient cut,
if completion at the merged degree is justified. This records
the numerical test only. -/
theorem ordered_high_merged_degree_candidate (u v s e ε h : ℚ)
    (hu : 3/8 ≤ u) (hu' : u ≤ s) (hsv : s < v) (hv : v < 1/2)
    (hm : 1 ≤ e+2*s)
    (hcut : e ≤ 1-2*u-ε-4*h) (hε : 0 < ε) (hh : 0 ≤ h) :
    let H := 1-s-v
    let R := 1-v
    let M := 1-s
    let β := (s+v)/3
    let i := H+e
    let j := R+e-M
    let r := 2*e
    let dc := R+e
    H < e ∧ e < β ∧ 0 < j ∧ i<r ∧ j<r ∧
      i+j+1 = 2*dc ∧
      (∀ γ, 0 ≤ γ → H-(R+M)/2+3*e/2-γ+max 0 (H-e+γ)/2 ≤ 3*(e-β)/2) := by
  dsimp only
  refine ⟨by linarith only [hm,hsv],by linarith only [hu,hu',hsv,hcut,hε,hh],
    by linarith only [hm,hsv,hv],by linarith only [hm,hsv],by linarith only [hm,hsv,hv],
    by ring,?_⟩
  intro γ hγ
  have hx : max 0 (1-s-v-e+γ) ≤ γ := max_le hγ (by linarith only [hm,hsv])
  linarith only [hx,hγ]

section ProductFusion

open Polynomial OddTwin.AsymmetricRough RoughBudget
open scoped Classical BigOperators

variable {F : Type*} [Field F]

/-- Exact fusion of the selected union and the outside residual
cofactor. The inner kernel depends only on their product. -/
theorem fuse_outer_product_sum
    (T : Finset (F[X] × F[X])) (f : F[X] × F[X] → ℂ) (K : F[X] → ℂ) :
    (∑ z ∈ T, f z*K (z.1*z.2)) =
      ∑ P ∈ T.image (fun z => z.1*z.2),
        (∑ z ∈ T.filter (fun z => z.1*z.2=P), f z)*K P := by
  let p (z : F[X] × F[X]) := z.1*z.2
  change (∑ z ∈ T, f z*K (p z)) =
    ∑ P ∈ T.image p, (∑ z ∈ T.filter (fun z => p z=P), f z)*K P
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem p hz)
    (fun z => f z*K (p z))]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.1 hz).2])

private theorem monic_squarefree_factorSet_reconstruct {f : F[X]}
    (hm : f.Monic) (hs : Squarefree f) : (∏ p ∈ factorSet f, p) = f := by
  classical
  have he := UniqueFactorizationMonoid.normalizedFactors_nodup hs.isRadical
  have hp := Polynomial.leadingCoeff_mul_prod_normalizedFactors f
  rw [hm.leadingCoeff, C_1, one_mul] at hp
  rw [factorSet,Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr he]
  simpa using hp

/-- A squarefree rough product has at most one decomposition for
each choice of its left factor subset. This bounds the cost of
absorbing the selected union W into B'. -/
theorem rough_monic_outer_fibre_card (n y : ℕ) (P : OddTwin.Rough F n y)
    (T : Finset (F[X] × F[X]))
    (hT : ∀ z ∈ T, z.1.Monic ∧ z.1*z.2=P.val) :
    T.card ≤ 2^(factorSet P.val).card := by
  rw [← Finset.card_powerset]
  have hD (z : F[X] × F[X]) (hz : z ∈ T) : z.1 ∣ P.val := ⟨z.2,(hT z hz).2.symm⟩
  have hsq (z : F[X] × F[X]) (hz : z ∈ T) : Squarefree z.1 :=
    P.2.2.1.squarefree_of_dvd (hD z hz)
  apply Finset.card_le_card_of_injOn (fun z => factorSet z.1)
  · intro z hz
    refine Finset.mem_powerset.2 (fun p hp => ?_)
    obtain ⟨hpi,hpm,hpd⟩ := (mem_factorSet (hT z hz).1.ne_zero).1 hp
    exact (mem_factorSet P.2.1.1.ne_zero).2 ⟨hpi,hpm,hpd.trans (hD z hz)⟩
  · intro z hz z' hz' he
    change factorSet z.1 = factorSet z'.1 at he
    have he₁ : z.1=z'.1 := by
      rw [← monic_squarefree_factorSet_reconstruct (hT z hz).1 (hsq z hz),
        ← monic_squarefree_factorSet_reconstruct (hT z' hz').1 (hsq z' hz'),he]
    have hm := (hT z hz).2.trans (hT z' hz').2.symm
    rw [← he₁] at hm
    exact Prod.ext he₁ (mul_left_cancel₀ (hT z hz).1.ne_zero hm)

/-- The fused outer weight has uniformly bounded multiplicity at
fixed roughness. This theorem does not assume that the inner, still
signed and localized arithmetic sum admits K4 completion. -/
theorem fused_outer_weight_budget (n y : ℕ) (P : OddTwin.Rough F n y)
    (T : Finset (F[X] × F[X])) (f : F[X] × F[X] → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ z ∈ T, ‖f z‖ ≤ B)
    (hT : ∀ z ∈ T, z.1.Monic ∧ z.1*z.2=P.val) :
    ‖∑ z ∈ T, f z‖ ≤ (2 : ℝ)^(n/(y+1))*B := by
  have hcard : T.card ≤ 2^(n/(y+1)) :=
    (rough_monic_outer_fibre_card n y P T hT).trans
      (Nat.pow_le_pow_right (by decide) (rough_factor_labels_le F n y P))
  calc
    _ ≤ ∑ _z ∈ T, B := norm_sum_le_of_le _ hf
    _ = (T.card : ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

end ProductFusion

section WeightedCompletion

open Polynomial OddTwin
open scoped Classical BigOperators

variable (F : Type*) [Field F] [Fintype F]

omit [Fintype F] in
private theorem residueChar_add (ψ : AddChar F ℂ) (Q x y : F[X]) :
    residueChar F ψ Q (x+y) = residueChar F ψ Q x * residueChar F ψ Q y := by
  simp [residueChar,residueCoeff,add_modByMonic,ψ.map_add_eq_mul]

private theorem full_residue_orthogonality (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Q x y : F[X]) (R : ℕ) (hR : 0 < R) (hQ : Q ∈ M F R) :
    (if x%ₘQ = y%ₘQ then (1 : ℂ) else 0) =
      ((Fintype.card F : ℂ)^R)⁻¹ *
        ∑ ℓ : V F R, residueChar F ψ Q (ℓ.val*(x-y)) := by
  have hM0 (z : F[X]) : z ∈ M F 0 ↔ z = 1 := by
    constructor
    · intro hz
      exact eq_one_of_monic_natDegree_zero hz.1 hz.2
    · rintro rfl
      exact ⟨monic_one,natDegree_one⟩
  have hQdeg : Q.degree = (R : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.1.ne_zero,hQ.2]
  have hone : ((1 : F[X]) %ₘ Q) = 1 := by
    apply (modByMonic_eq_self_iff hQ.1).2
    rw [degree_one,hQdeg]
    exact_mod_cast hR
  have hleft : (x-y+1)%ₘQ ∈ M F 0 ↔ x%ₘQ=y%ₘQ := by
    rw [hM0,add_modByMonic,sub_modByMonic,hone]
    constructor
    · intro he
      apply sub_eq_zero.1
      exact add_right_cancel (he.trans (zero_add _).symm)
    · intro he
      simp [he]
  have hrel (ℓ : V F R) :
      ψ (-(ℓ.val.coeff (R-1))) * residueChar F ψ Q (ℓ.val*(x-y+1)) =
        residueChar F ψ Q (ℓ.val*(x-y)) := by
    have hl : residueChar F ψ Q ℓ.val = ψ (ℓ.val.coeff (R-1)) := by
      rw [residueChar,residueCoeff,hQ.2,(modByMonic_eq_self_iff hQ.1).2
        (by rw [hQdeg]; exact Polynomial.mem_degreeLT.1 ℓ.2)]
    rw [mul_add,mul_one,residueChar_add,hl,mul_left_comm,← ψ.map_add_eq_mul,neg_add_cancel,
      ψ.map_zero_eq_one,mul_one]
  have hh := monic_box_orthogonality_of_nontrivial_char F ψ hψ (x := x-y+1) (d := 0) hQ hR
  rw [hleft,Nat.sub_zero] at hh
  by_cases he : x%ₘQ = y%ₘQ <;> simpa [he,hrel] using hh

/-- A literal coefficient on the original marked variable requires
its full Fourier transform, not just the unweighted top digit. -/
noncomputable def markedFourier (ψ : AddChar F ℂ) (Q : F[X]) (d : ℕ) (w : M F d → ℂ)
    (t : F[X]) : ℂ :=
  ∑ J : M F d, w J * residueChar F ψ Q (t * J.val)

/-- Exact weighted monic completion for the original mark. Arbitrary
actual factorization support sits inside markedFourier. The finite
formula retains all R frequency coordinates, and does not assert
that this coefficient is of the top-digit kind required by K4. -/
theorem weighted_original_mark_completion (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (Q r : F[X]) (d R : ℕ) (hR : 0 < R) (hQ : Q ∈ M F R) (w : M F d → ℂ) :
    (∑ J : M F d, w J * (if J.val%ₘQ=r%ₘQ then (1 : ℂ) else 0)) =
      ((Fintype.card F : ℂ)^R)⁻¹ *
        ∑ ℓ : V F R, residueChar F ψ Q (-(ℓ.val*r)) * markedFourier F ψ Q d w ℓ.val := by
  classical
  calc
    _ = ((Fintype.card F : ℂ)^R)⁻¹ *
        ∑ J : M F d, ∑ ℓ : V F R, w J*residueChar F ψ Q (ℓ.val*(J.val-r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [full_residue_orthogonality F ψ hψ Q J.val r R hR hQ,← Finset.mul_sum]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [markedFourier,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [mul_sub,sub_eq_add_neg,residueChar_add]
      ring

omit [Fintype F] in
/-- In the short-frequency subspace the character is constant as a
function of a monic polynomial of fixed degree. -/
private theorem short_frequency_constant_on_mark (ψ : AddChar F ℂ)
    {R d : ℕ} {Q t : F[X]} (hQ : Q ∈ M F R) (hd : d < R)
    (ht : t ∈ V F (R-d)) (J J' : M F d) :
    residueChar F ψ Q (t*J.val) = residueChar F ψ Q (t*J'.val) := by
  have hJ := (mem_M_iff_sub_X_pow_mem_V F).1 J.2
  have hJ' := (mem_M_iff_sub_X_pow_mem_V F).1 J'.2
  have hcomp : J.val-J'.val ∈ V F d := by
    convert (V F d).sub_mem hJ hJ' using 1; ring
  have hQdeg : Q.degree = (R : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.1.ne_zero,hQ.2]
  have hz : (t*(J.val-J'.val)).degree < ((R-1 : ℕ) : WithBot ℕ) := by
    by_cases ht0 : t = 0
    · simp [ht0]
    by_cases hc0 : J.val-J'.val = 0
    · simp [hc0]
    have htD := Polynomial.mem_degreeLT.1 ht
    have hcompD := Polynomial.mem_degreeLT.1 hcomp
    rw [degree_eq_natDegree ht0,Nat.cast_lt] at htD
    rw [degree_eq_natDegree hc0,Nat.cast_lt] at hcompD
    apply lt_of_le_of_lt (degree_mul_le_of_le degree_le_natDegree degree_le_natDegree)
    rw [← Nat.cast_add,Nat.cast_lt]
    omega
  have hsmall : residueChar F ψ Q (t*(J.val-J'.val)) = 1 := by
    rw [residueChar,residueCoeff,hQ.2,
      (modByMonic_eq_self_iff hQ.1).2
        (by rw [hQdeg]; exact hz.trans_le (by exact_mod_cast Nat.sub_le R 1)),
      coeff_eq_zero_of_degree_lt hz,ψ.map_zero_eq_one]
  have he : t*J.val = t*J'.val + t*(J.val-J'.val) := by ring
  rw [he,residueChar_add,hsmall,mul_one]

/-- If an actual weight had the same short Fourier support as the
unweighted completion, it would be constant on the entire monic box.
The hard factorization restrictions cannot generally be discarded as
a top-digit factor in the existing K4 kernel. -/
theorem short_frequency_mark_support_forces_constancy
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : F[X])
    (d R : ℕ) (hQ : Q ∈ M F R) (hd : d < R) (w : M F d → ℂ)
    (hshort : ∀ ℓ : V F R, ℓ.val ∉ V F (R-d) → markedFourier F ψ Q d w ℓ.val = 0) :
    ∀ J J' : M F d, w J = w J' := by
  classical
  have hQdeg : Q.degree = (R : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.1.ne_zero,hQ.2]
  have hself (J : M F d) : J.val%ₘQ=J.val := by
    apply (modByMonic_eq_self_iff hQ.1).2
    rw [hQdeg,degree_eq_natDegree J.2.1.ne_zero,J.2.2]
    exact_mod_cast hd
  have hAt (J : M F d) : w J =
      ((Fintype.card F : ℂ)^R)⁻¹ *
        ∑ ℓ : V F R, residueChar F ψ Q (-(ℓ.val*J.val)) *
          markedFourier F ψ Q d w ℓ.val := by
    have ht := weighted_original_mark_completion F ψ hψ Q J.val d R
      (Nat.zero_le d |>.trans_lt hd) hQ w
    have he (K : M F d) : K.val%ₘQ=J.val%ₘQ ↔ K=J := by
      rw [hself K,hself J]
      exact Subtype.val_inj
    simpa only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using ht
  intro J J'
  rw [hAt J,hAt J']
  congr 1
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  by_cases h : ℓ.val ∈ V F (R-d)
  · have hn : -ℓ.val ∈ V F (R-d) := (V F (R-d)).neg_mem h
    have hK := short_frequency_constant_on_mark F ψ hQ hd hn J J'
    simp only [neg_mul] at hK
    rw [hK]
  · rw [hshort ℓ h,mul_zero,mul_zero]

/-- Every nonconstant hard-mark coefficient has a frequency outside
the existing unweighted short range. -/
theorem nonconstant_mark_has_long_mode
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : F[X])
    (d R : ℕ) (hQ : Q ∈ M F R) (hd : d < R) (w : M F d → ℂ)
    (hneq : ∃ J J' : M F d, w J ≠ w J') :
    ∃ ℓ : V F R, ℓ.val ∉ V F (R-d) ∧ markedFourier F ψ Q d w ℓ.val ≠ 0 := by
  classical
  obtain ⟨J,J',hn⟩ := hneq
  by_contra! h
  exact hn (short_frequency_mark_support_forces_constancy F ψ hψ Q d R hQ hd w h J J')

/-- The source's larger least-factor cutoff on a mark is not constant
even after imposing the initial weaker roughness. No constructions
of short primes are assumed: existence in a *full* finite-field
box is enough. -/
theorem hard_rough_mark_nonconstant (d lo hi : ℕ) (hlo : lo < hi)
    (hhi : hi < d) (hd : 2*(lo+1) < d) :
    let w : M F d → ℂ := fun J =>
      if J.val ∈ Rough F d hi then 1 else 0
    ∃ J J' : M F d, J.val ∈ Rough F d lo ∧ J'.val ∈ Rough F d lo ∧ w J ≠ w J' := by
  classical
  let a := lo+1
  let b := d-a
  have ha : 0 < a := by unfold a; omega
  have hab : a < b := by unfold a b; omega
  have hb : 0 < b := ha.trans hab
  have habsum : a+b=d := by unfold a b; omega
  obtain ⟨P,hP⟩ := SelectedBand.finite_field_monic_irreducible_of_degree F a ha
  obtain ⟨C,hC⟩ := SelectedBand.finite_field_monic_irreducible_of_degree F b hb
  obtain ⟨J,hJ⟩ := SelectedBand.finite_field_monic_irreducible_of_degree F d
    (Nat.zero_le hi |>.trans_lt hhi)
  have hPdeg : P.natDegree=a := hP.1.2
  have hCdeg : C.natDegree=b := hC.1.2
  have hJC : (P*C) ∈ M F d := by
    refine ⟨hP.1.1.mul hC.1.1,?_⟩
    rw [hP.1.1.natDegree_mul hC.1.1,hPdeg,hCdeg,habsum]
  have deg_eq_of_irred_dvd {D Q : F[X]} (hD : Irreducible D) (hQ : Irreducible Q)
      (hdiv : D ∣ Q) : D.natDegree=Q.natDegree :=
    Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_eq_degree_of_associated (hD.associated_of_dvd hQ hdiv))
  have hCoprime : IsCoprime P C := hP.2.coprime_iff_not_dvd.2 (fun h =>
    hab.ne (by rw [← hPdeg,← hCdeg]; exact deg_eq_of_irred_dvd hP.2 hC.2 h))
  have hJr : J ∈ Rough F d hi := by
    refine ⟨hJ.1,hJ.2.squarefree,fun π hπ hdiv => ?_⟩
    rw [deg_eq_of_irred_dvd hπ.2 hJ.2 hdiv,hJ.1.2]
    exact hhi
  have hR : P*C ∈ Rough F d lo := by
    refine ⟨hJC,(squarefree_mul_iff.2 ⟨hCoprime.isRelPrime,hP.2.squarefree,hC.2.squarefree⟩),?_⟩
    intro π hπ hdiv
    rcases hπ.2.prime.dvd_mul.1 hdiv with h | h
    · rw [deg_eq_of_irred_dvd hπ.2 hP.2 h,hPdeg]
      exact Nat.lt_succ_self _
    · rw [deg_eq_of_irred_dvd hπ.2 hC.2 h,hCdeg]
      exact (Nat.lt_succ_self lo).trans hab
  have hRf : P*C ∉ Rough F d hi := by
    intro hr
    have hx := hr.2.2 P ⟨hP.1.1,hP.2⟩ (dvd_mul_right P C)
    rw [hPdeg] at hx
    unfold a at hx
    omega
  refine ⟨⟨J,hJ.1⟩,⟨P*C,hJC⟩,OddTwin.AsymmetricRough.rough_anti hlo.le hJr,hR,?_⟩
  simp [hJr,hRf]

/-- The specific cofactor mark support used by the source really
creates longer modes in the completion, even though full boxes
have exact unweighted short-mode orthogonality. -/
theorem hard_rough_mark_has_long_mode
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : F[X])
    (d R lo hi : ℕ) (hQ : Q ∈ M F R) (hd : d < R)
    (hlo : lo < hi) (hhi : hi < d) (hl : 2*(lo+1) < d) :
    let w : M F d → ℂ := fun J =>
      if J.val ∈ Rough F d hi then 1 else 0
    ∃ ℓ : V F R, ℓ.val ∉ V F (R-d) ∧ markedFourier F ψ Q d w ℓ.val ≠ 0 := by
  dsimp only
  obtain ⟨J,J',_,_,hn⟩ := hard_rough_mark_nonconstant F d lo hi hlo hhi hl
  exact nonconstant_mark_has_long_mode F ψ hψ Q d R hQ hd _ ⟨J,J',hn⟩

end WeightedCompletion

section ExactHolder

/-- Twice finite Cauchy–Schwarz, in the exact cardinal budget used
after fusing the outer product in the K4 reflection step. -/
theorem fourth_power_outer_weight_bound {Ω : Type*} (S : Finset Ω) (w K : Ω → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ z ∈ S, ‖w z‖ ≤ B) :
    ‖∑ z ∈ S, w z*K z‖^4 ≤ B^4 * (S.card : ℝ)^3 * ∑ z ∈ S, ‖K z‖^4 := by
  let X (z : Ω) := ‖K z‖
  let C : ℝ := S.card
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have hcs (f : Ω → ℝ) : (∑ z ∈ S, f z)^2 ≤ C * ∑ z ∈ S, (f z)^2 := by
    have ht := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (r := f) (f := fun _ => (1 : ℝ)) (g := fun z => (f z)^2) S
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun z _ => by rw [one_mul])
    simpa [C,nsmul_eq_mul] using ht
  have hn : ‖∑ z ∈ S, w z*K z‖ ≤ B * ∑ z ∈ S, X z := by
    rw [Finset.mul_sum]
    exact norm_sum_le_of_le _ (fun z hz => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw z hz) (norm_nonneg _))
  have hx : 0 ≤ ∑ z ∈ S, X z := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hp : (∑ z ∈ S, X z)^4 ≤ C^3 * ∑ z ∈ S, X z^4 := by
    calc
      _ = ((∑ z ∈ S, X z)^2)^2 := by ring
      _ ≤ (C * ∑ z ∈ S, X z^2)^2 := by gcongr; exact hcs X
      _ = C^2*(∑ z ∈ S, X z^2)^2 := by ring
      _ ≤ C^2*(C*∑ z ∈ S, (X z^2)^2) :=
        mul_le_mul_of_nonneg_left (hcs (fun z => X z^2)) (sq_nonneg C)
      _ = _ := by simp only [← pow_mul]; ring
  calc
    _ ≤ (B*(∑ z ∈ S, X z))^4 := by gcongr
    _ = B^4*(∑ z ∈ S, X z)^4 := by ring
    _ ≤ B^4*(C^3 * ∑ z ∈ S, X z^4) := mul_le_mul_of_nonneg_left hp (pow_nonneg hB _)
    _ = _ := by unfold X C; ring

end ExactHolder

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.K4Scope
