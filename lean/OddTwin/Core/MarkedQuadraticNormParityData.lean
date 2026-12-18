module

public import OddTwin.Core.MarkedQuadraticNormBudget
public import OddTwin.Core.SquarefreeMonicCount
public import OddTwin.Core.GlobalDerivativeJets
public import OddTwin.Core.MarkedQuadraticNormDomains
import Mathlib.Tactic

/-!
# Finite parity data count before the quadratic norm gate

A single common polynomial is supported on the exact fixed numerator.
Two excluded pieces are supported on the fixed exception polynomial.
Only the two remaining monic pieces pay degree R in total.
-/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.LocalDerivativeJets
open OddTwin.GlobalDerivativeJets
open OddTwin.TwoCopySquareSupport (SupportedBox)
open OddTwin.SquareSupportDegreeCount (card_supportedBox_le_elementary)
open OddTwin.MarkedGaussCarrierRarity (supportEnvelope)
open OddTwin.MarkedQuadraticNormDomains (natDegree_le_of_mem_box)

namespace OddTwin.MarkedQuadraticNormParityData
noncomputable section

variable {F : Type*} [Field F]

/-- Ordered monic parity pieces with one combined total degree cap. -/
abbrev MonicPairBudget (F : Type*) [Field F] (R : ℕ) :=
  Σ d : Fin (R+1), Σ e : Fin (R-d.val+1), M F d.val × M F e.val

abbrev ParityCode (F : Type*) [Field F] (K Ω : F[X]) (N R : ℕ) :=
  (F × F) × (SupportedBox F K (N+1) ×
    ((SupportedBox F Ω (N+1) × SupportedBox F Ω (N+1)) × MonicPairBudget F R))

def ParityCode.L {K Ω : F[X]} {N R : ℕ} (z : ParityCode F K Ω N R) : F[X] :=
  z.2.1.val.val

def ParityCode.leftRest {K Ω : F[X]} {N R : ℕ} (z : ParityCode F K Ω N R) : F[X] :=
  z.2.2.1.1.val.val*z.2.2.2.2.2.1.val

def ParityCode.rightRest {K Ω : F[X]} {N R : ℕ} (z : ParityCode F K Ω N R) : F[X] :=
  z.2.2.1.2.val.val*z.2.2.2.2.2.2.val

def ParityCode.left {K Ω : F[X]} {N R : ℕ} (z : ParityCode F K Ω N R) : F[X] :=
  C z.1.1*(z.L*z.leftRest)

def ParityCode.right {K Ω : F[X]} {N R : ℕ} (z : ParityCode F K Ω N R) : F[X] :=
  C z.1.2*(z.L*z.rightRest)

def ParityCode.radicand {K Ω : F[X]} {N R : ℕ} (z : ParityCode F K Ω N R) : F[X] :=
  C (z.1.1*z.1.2)*(z.leftRest*z.rightRest)

theorem ParityCode.square_strip {K Ω : F[X]} {N R : ℕ} (z : ParityCode F K Ω N R) :
    z.left*z.right=z.radicand*z.L^2 := by
  unfold left right radicand
  rw [map_mul]
  ring

variable [Fintype F]

theorem card_monicPairBudget_le (R : ℕ) :
    Fintype.card (MonicPairBudget F R)≤(R+1)^2*(Fintype.card F)^R := by
  let q := Fintype.card F
  have hq : 0<q := Fintype.card_pos
  simp only [MonicPairBudget,Fintype.card_sigma,Fintype.card_prod,card_M,← pow_add]
  change (∑ d : Fin (R+1), ∑ e : Fin (R-d.val+1), q^(d.val+e.val))≤_
  calc
    _ ≤ ∑ d : Fin (R+1), ∑ _e : Fin (R-d.val+1), q^R := by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro e _
      have hd := d.isLt
      have he := e.isLt
      exact Nat.pow_le_pow_right hq (by omega)
    _ ≤ ∑ _d : Fin (R+1), (R+1)*q^R := by
      apply sum_le_sum
      intro d _
      calc
        _ = (R-d.val+1)*q^R := by simp
        _ ≤ _ := Nat.mul_le_mul_right (q^R) (Nat.add_le_add_right (Nat.sub_le R d.val) 1)
    _ = _ := by simp [pow_two,mul_assoc,q]

theorem card_ParityCode_le {K Ω : F[X]} (hK : K≠0) (hΩ : Ω≠0) (N R b : ℕ) :
    Nat.card (ParityCode F K Ω N R) ≤
      (Fintype.card F)^2 *
        (supportEnvelope (Fintype.card F) N K.natDegree b *
          (supportEnvelope (Fintype.card F) N Ω.natDegree b)^2) *
        ((R+1)^2*(Fintype.card F)^R) := by
  have h1 := card_supportedBox_le_elementary hK N b
  have h2 := card_supportedBox_le_elementary hΩ N b
  have h3 : Nat.card (MonicPairBudget F R)≤(R+1)^2*(Fintype.card F)^R := by
    rw [Nat.card_eq_fintype_card]
    exact card_monicPairBudget_le R
  simp only [ParityCode,Nat.card_prod,Nat.card_eq_fintype_card (α := F)]
  simpa only [supportEnvelope,pow_two,mul_assoc] using
    Nat.mul_le_mul (Nat.le_refl ((Fintype.card F)*(Fintype.card F)))
      (Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h3))

omit [Fintype F] in
/-- The parity budget outside the fixed exception polynomial. Common
odd factors have been removed once from each side. -/
def outsideOddDegree (B₁ B₂ Ω : F[X]) : ℕ :=
  (∑ π ∈ ((primeFactorSet B₁) \ (primeFactorSet B₂)).filter (fun π => ¬π∣Ω), π.natDegree)+
    ∑ π ∈ ((primeFactorSet B₂) \ (primeFactorSet B₁)).filter (fun π => ¬π∣Ω), π.natDegree

omit [Fintype F] in
private theorem monic_prod_degree_box {P : F[X]} (hm : P.Monic) (hs : Squarefree P)
    {s : Finset F[X]} (h : s⊆primeFactorSet P) {N : ℕ} (hn : P.natDegree≤N) :
    (∏ π ∈ s, π)∈V F (N+1) := by
  have hdiv : (∏ π ∈ s, π)∣P := (prod_primeFactorSet hm hs) ▸ prod_dvd_prod_of_subset s _ id h
  have hMon : (∏ π ∈ s, π).Monic := monic_prod_of_monic s id
    (fun π hπ => ((mem_primeFactorSet_iff hm.ne_zero).mp (h hπ)).1)
  exact Polynomial.mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt hMon.ne_zero).mp
    (Nat.lt_succ_of_le ((natDegree_le_of_dvd hdiv hm.ne_zero).trans hn)))

omit [Fintype F] in
private def supported_prod {K : F[X]} {N : ℕ} (s : Finset F[X])
    (h : (∏ π ∈ s, π)∈V F (N+1)) (hK : ∀ π ∈ s, π∣K) :
    SupportedBox F K (N+1) :=
  ⟨⟨_,h⟩,fun p hp hd => by
    obtain ⟨a,ha,hpa⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    exact hpa.trans (hK a ha)⟩

omit [Fintype F] in
set_option maxHeartbeats 1500000 in
/-- The actual factor-set partition is encoded in the finite counted
type. There are no independent large-degree allowances for the two
remaining pieces. -/
theorem exists_parityCode_of_outer_condition {K Ω B₁ B₂ : F[X]} {N R : ℕ}
    (hM₁ : B₁.Monic) (hM₂ : B₂.Monic) (hSf₁ : Squarefree B₁) (hSf₂ : Squarefree B₂)
    (hN₁ : B₁.natDegree≤N) (hN₂ : B₂.natDegree≤N)
    (hCommon : ∀ π : F[X], Irreducible π → π∣B₁ → π∣B₂ → π∣K)
    (hR : outsideOddDegree B₁ B₂ Ω≤R) {c₁ c₂ : F} (hc₁ : c₁≠0) (hc₂ : c₂≠0) :
    ∃ z : ParityCode F K Ω N R,
      z.left=C c₁*B₁ ∧ z.right=C c₂*B₂ ∧ z.L.Monic ∧ z.L∣B₁ ∧ Squarefree z.radicand := by
  let F₁ := primeFactorSet B₁
  let F₂ := primeFactorSet B₂
  let A := F₁∩F₂
  let U₁ := F₁\F₂
  let U₂ := F₂\F₁
  let O₁ := U₁.filter (fun π => π∣Ω)
  let O₂ := U₂.filter (fun π => π∣Ω)
  let T₁ := U₁.filter (fun π => ¬π∣Ω)
  let T₂ := U₂.filter (fun π => ¬π∣Ω)
  let L := ∏ π ∈ A, π
  let P₁ := ∏ π ∈ T₁, π
  let P₂ := ∏ π ∈ T₂, π
  have hA₁ : A⊆F₁ := inter_subset_left
  have hA₂ : A⊆F₂ := inter_subset_right
  have hU₁ : U₁⊆F₁ := sdiff_subset
  have hU₂ : U₂⊆F₂ := sdiff_subset
  have hF₁ (π : F[X]) (hπ : π∈F₁) : π.Monic ∧ Irreducible π ∧ π∣B₁ :=
    (mem_primeFactorSet_iff hM₁.ne_zero).mp hπ
  have hF₂ (π : F[X]) (hπ : π∈F₂) : π.Monic ∧ Irreducible π ∧ π∣B₂ :=
    (mem_primeFactorSet_iff hM₂.ne_zero).mp hπ
  have hDer₁ : (∏ π ∈ O₁, π)*(∏ π ∈ T₁, π)=∏ π ∈ U₁, π :=
    prod_filter_mul_prod_filter_not U₁ (fun π => π∣Ω) id
  have hDer₂ : (∏ π ∈ O₂, π)*(∏ π ∈ T₂, π)=∏ π ∈ U₂, π :=
    prod_filter_mul_prod_filter_not U₂ (fun π => π∣Ω) id
  have hSplit₁ : L*((∏ π ∈ O₁, π)*P₁)=B₁ := by
    change (∏ π ∈ A, π)*((∏ π ∈ O₁, π)*(∏ π ∈ T₁, π))=_
    rw [hDer₁]
    exact (prod_inter_mul_prod_sdiff F₁ F₂ id).trans (prod_primeFactorSet hM₁ hSf₁)
  have hSplit₂ : L*((∏ π ∈ O₂, π)*P₂)=B₂ := by
    change (∏ π ∈ A, π)*((∏ π ∈ O₂, π)*(∏ π ∈ T₂, π))=_
    rw [hDer₂]
    rw [show A=F₂∩F₁ from inter_comm ..]
    exact (prod_inter_mul_prod_sdiff F₂ F₁ id).trans (prod_primeFactorSet hM₂ hSf₂)
  have hP₁ : P₁.Monic := monic_prod_of_monic T₁ id (fun π hπ => (hF₁ π (hU₁ (mem_filter.mp hπ).1)).1)
  have hP₂ : P₂.Monic := monic_prod_of_monic T₂ id (fun π hπ => (hF₂ π (hU₂ (mem_filter.mp hπ).1)).1)
  have hQ₁ : P₁.natDegree=∑ π ∈ T₁, π.natDegree :=
    natDegree_prod_of_monic T₁ id (fun π hπ => (hF₁ π (hU₁ (mem_filter.mp hπ).1)).1)
  have hQ₂ : P₂.natDegree=∑ π ∈ T₂, π.natDegree :=
    natDegree_prod_of_monic T₂ id (fun π hπ => (hF₂ π (hU₂ (mem_filter.mp hπ).1)).1)
  have hP : P₁.natDegree+P₂.natDegree≤R := by
    rw [hQ₁,hQ₂]
    exact hR
  let d₀ : Fin (R+1) := ⟨P₁.natDegree,by omega⟩
  let e₀ : Fin (R-d₀.val+1) := ⟨P₂.natDegree,by dsimp [d₀]; omega⟩
  let z₀ : MonicPairBudget F R := ⟨d₀,e₀,⟨⟨P₁,hP₁,rfl⟩,⟨P₂,hP₂,rfl⟩⟩⟩
  let z₁ := supported_prod A (monic_prod_degree_box hM₁ hSf₁ hA₁ hN₁)
    (fun π hπ => hCommon π (hF₁ π (hA₁ hπ)).2.1 (hF₁ π (hA₁ hπ)).2.2 (hF₂ π (hA₂ hπ)).2.2)
  let z₂ := supported_prod O₁ (monic_prod_degree_box hM₁ hSf₁ ((filter_subset ..).trans hU₁) hN₁)
    (fun π hπ => (mem_filter.mp hπ).2)
  let z₃ := supported_prod O₂ (monic_prod_degree_box hM₂ hSf₂ ((filter_subset ..).trans hU₂) hN₂)
    (fun π hπ => (mem_filter.mp hπ).2)
  let z : ParityCode F K Ω N R := ((c₁,c₂),(z₁,((z₂,z₃),z₀)))
  have hUL : Disjoint U₁ U₂ := by
    exact disjoint_left.mpr (fun π hπ hπ' => (mem_sdiff.mp hπ).2 (mem_sdiff.mp hπ').1)
  have hUF (π : F[X]) (hπ : π∈U₁∪U₂) : π.Monic ∧ Irreducible π := by
    rcases mem_union.mp hπ with h | h
    · exact ⟨(hF₁ π (hU₁ h)).1,(hF₁ π (hU₁ h)).2.1⟩
    · exact ⟨(hF₂ π (hU₂ h)).1,(hF₂ π (hU₂ h)).2.1⟩
  have hSq : Squarefree (∏ π ∈ U₁∪U₂, π) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro π hπ Q hQ hne
      exact (isCoprime_of_distinct_monic_irreducibles
        (hUF π hπ).1 (hUF π hπ).2 (hUF Q hQ).1 (hUF Q hQ).2 hne).isRelPrime
    · exact fun π hπ => (hUF π hπ).2.squarefree
  refine ⟨z,congrArg (C c₁*·) hSplit₁,congrArg (C c₂*·) hSplit₂,?_ ,⟨_,hSplit₁.symm⟩,?_⟩
  · exact monic_prod_of_monic A id (fun π hπ => (hF₁ π (hA₁ hπ)).1)
  · change Squarefree (C (c₁*c₂)*(((∏ π ∈ O₁, π)*P₁)*((∏ π ∈ O₂, π)*P₂)))
    rw [show P₁=(∏ π ∈ T₁, π) from rfl,show P₂=(∏ π ∈ T₂, π) from rfl,
      hDer₁,hDer₂,← prod_union hUL]
    have hu := isUnit_C.mpr (mul_ne_zero hc₁ hc₂).isUnit
    exact squarefree_mul_iff.mpr ⟨hu.isRelPrime_left,hu.squarefree,hSq⟩


open OddTwin.SquarefreeMonicCount (SquareDecomp decompose)

omit [Fintype F] in
/-- The canonical monic parity decomposition takes the squarefree
core of the normalized polynomial; the original scalar is retained. -/
def canonicalParityDecomp {W : F[X]} (hW : W≠0) : SquareDecomp (normalize W) :=
  decompose (monic_normalize hW)

omit [Fintype F] in
theorem canonicalParity_factor_eq {W : F[X]} (hW : W≠0) :
    W=(C W.leadingCoeff*(canonicalParityDecomp hW).core)*(canonicalParityDecomp hW).root^2 := by
  calc
    _ = C W.leadingCoeff*normalize W := (leadingCoeff_mul_normalize W).symm
    _ = C W.leadingCoeff*((canonicalParityDecomp hW).core*(canonicalParityDecomp hW).root^2) :=
      congrArg (C W.leadingCoeff*·) (canonicalParityDecomp hW).eq_mul_sq
    _ = _ := (mul_assoc ..).symm

omit [Fintype F] in
theorem canonicalParity_factor_count_mod_two {W π : F[X]} (hW : W≠0) :
    (normalizedFactors (canonicalParityDecomp hW).core).count π=(normalizedFactors W).count π%2 := by
  let d := canonicalParityDecomp hW
  have hh := congrArg (fun P : F[X] => (normalizedFactors P).count π) d.eq_mul_sq
  rw [(normalize_associated W).normalizedFactors_eq,normalizedFactors_mul d.core_monic.ne_zero (pow_ne_zero _ d.root_monic.ne_zero),
    normalizedFactors_pow,Multiset.count_add,Multiset.count_nsmul] at hh
  have hC := Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors d.core_monic.ne_zero).mp d.core_squarefree) π
  change (normalizedFactors d.core).count π=(normalizedFactors W).count π%2
  omega

omit [Fintype F] in
theorem canonicalParity_dvd_iff_odd_count {W π : F[X]} (hW : W≠0)
    (hPm : π.Monic) (hPi : Irreducible π) :
    π∣(canonicalParityDecomp hW).core ↔ (normalizedFactors W).count π%2=1 := by
  let d := canonicalParityDecomp hW
  have hC : π∣d.core ↔ π∈normalizedFactors d.core :=
    ⟨fun h => (Polynomial.mem_normalizedFactors_iff d.core_monic.ne_zero).mpr ⟨hPi,hPm,h⟩,
      fun h => ((Polynomial.mem_normalizedFactors_iff d.core_monic.ne_zero).mp h).2.2⟩
  rw [show (canonicalParityDecomp hW).core=d.core from rfl,hC,← Multiset.count_pos,
    show (normalizedFactors d.core).count π=(normalizedFactors W).count π%2 from
      canonicalParity_factor_count_mod_two hW]
  omega

end
end OddTwin.MarkedQuadraticNormParityData
