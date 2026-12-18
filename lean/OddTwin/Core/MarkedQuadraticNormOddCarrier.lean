module

public import OddTwin.Core.MarkedQuadraticNormParityData
public import OddTwin.Core.MarkedQuadraticNormConstant
import Mathlib.Tactic

/-!
# The actual anchored odd-conductor rare sector

All parity codes, including the constant-radicand ones, are covered
by the explicit elementary degree budgets. The result controls only
the mass of the low odd-conductor sector, not the signed remainder.
-/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset
open OddTwin.LocalDerivativeJets
open OddTwin.TwoCopyCollisionCount (movingWronskian kernelLength)
open OddTwin.TwoCopyWronskian (fixedNumerator dvd_fixedNumerator_of_dvd_wronskians)
open OddTwin.MarkedGaussCarrierRarity (supportEnvelope)
open OddTwin.MarkedQuadraticNormRowCount (fixedParityRows)
open OddTwin.MarkedQuadraticNormBudget (card_fixedParityRows_le_elementary)
open OddTwin.MarkedQuadraticNormConstant (card_fixedParityRows_constant_le)
open OddTwin.MarkedQuadraticNormParityData

namespace OddTwin.MarkedQuadraticNormOddCarrier
noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The canonical odd-factor guard on the actual anchored moving pair. -/
def actualOddCarrierRows {m : ℕ}
    (D G₁ G₂ C₁ C₂ I x₀ Ω : F[X]) (R : ℕ) : Finset (V F m) :=
  univ.filter fun x =>
    ∃ (h₁ : movingWronskian D G₁ C₁ (x₀+I*x.val)≠0)
      (h₂ : movingWronskian D G₂ C₂ (x₀+I*x.val)≠0),
        outsideOddDegree (canonicalParityDecomp h₁).core (canonicalParityDecomp h₂).core Ω≤R

/-- A common explicit majorant of the positive-degree and
constant-radicand bounds, grouped by the original kernel size. -/
def commonParityBudget (q N N₀ b g : ℕ) :=
  (supportEnvelope (q^2) N N₀ b *
    2^((∑ j : Fin (b+1), (q^2)^j.val)+N₀/(b+1))) * ((2+4*(N+1))*q^g)

theorem supportEnvelope_mono_q_degree {q Q N A B b : ℕ} (hq : q≤Q) (hA : A≤B) :
    supportEnvelope q N A b≤supportEnvelope Q N B b := by
  unfold supportEnvelope
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul hq (Nat.pow_le_pow_right (Nat.succ_pos _)
      (sum_le_sum fun j _ => Nat.pow_le_pow_left hq j.val))
  · exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.div_le_div_right hA) _)

set_option maxHeartbeats 2000000 in
/-- Exact finite upper bound for the actual nonzero-Wronskian
low odd-conductor sector over both parity cases. -/
theorem card_actualOddCarrierRows_le_elementary {p m N s R b : ℕ} [CharP F p] (hp : 0<p)
    {D G₁ G₂ C₁ C₂ I x₀ Ω : F[X]}
    (hD : D.Separable) (hG₁ : G₁≠0) (hG₂ : G₂≠0) (hI₀ : I≠0) (hI : I.derivative=0)
    (hG₁D : G₁.natDegree≤s) (hG₂D : G₂.natDegree≤s)
    (hOdd : (2:F)≠0) (hΩ : Ω≠0)
    (hK : fixedNumerator D G₁ G₂ C₁ C₂≠0)
    (hW : ∀ x : V F m,
      (movingWronskian D G₁ C₁ (x₀+I*x.val)).natDegree≤N ∧
      (movingWronskian D G₂ C₂ (x₀+I*x.val)).natDegree≤N) :
    let q := Fintype.card F
    let K := fixedNumerator D G₁ G₂ C₁ C₂
    (actualOddCarrierRows (m := m) D G₁ G₂ C₁ C₂ I x₀ Ω R).card≤
      (q^2*(supportEnvelope q N K.natDegree b*(supportEnvelope q N Ω.natDegree b)^2)*
        ((R+1)^2*q^R)) *
        commonParityBudget q (2*N+s) (K.natDegree+N) b (kernelLength p m D.natDegree) := by
  let q := Fintype.card F
  let K := fixedNumerator D G₁ G₂ C₁ C₂
  let X := ParityCode F K Ω N R
  let _ : Fintype X := Fintype.ofFinite _
  let B := commonParityBudget q (2*N+s) (K.natDegree+N) b (kernelLength p m D.natDegree)
  let S := actualOddCarrierRows (m := m) D G₁ G₂ C₁ C₂ I x₀ Ω R
  let Good (z : X) := z.L≠0 ∧ z.left≠0 ∧ z.right≠0 ∧ z.right.natDegree≤N ∧
    z.radicand≠0 ∧ Squarefree z.radicand
  let Piece (z : X) := if Good z then fixedParityRows (m := m) D G₁ G₂ C₁ C₂ I x₀ z.left z.right z.L (2*N+s)
    else ∅
  have hCover : S⊆(univ : Finset X).biUnion Piece := by
    intro x hx
    obtain ⟨h₁,h₂,hR⟩ := (mem_filter.mp hx).2
    let W₁ := movingWronskian D G₁ C₁ (x₀+I*x.val)
    let W₂ := movingWronskian D G₂ C₂ (x₀+I*x.val)
    let d₁ := canonicalParityDecomp h₁
    let d₂ := canonicalParityDecomp h₂
    have hE₁ : W₁=(C W₁.leadingCoeff*d₁.core)*d₁.root^2 := canonicalParity_factor_eq h₁
    have hE₂ : W₂=(C W₂.leadingCoeff*d₂.core)*d₂.root^2 := canonicalParity_factor_eq h₂
    have hC₁ : d₁.core∣W₁ := by
      rw [hE₁]
      exact dvd_mul_of_dvd_left (dvd_mul_left d₁.core (C W₁.leadingCoeff)) _
    have hC₂ : d₂.core∣W₂ := by
      rw [hE₂]
      exact dvd_mul_of_dvd_left (dvd_mul_left d₂.core (C W₂.leadingCoeff)) _
    obtain ⟨z,hz₁,hz₂,hzL,hzD,hzS⟩ := exists_parityCode_of_outer_condition
      d₁.core_monic d₂.core_monic d₁.core_squarefree d₂.core_squarefree
      ((natDegree_le_of_dvd hC₁ h₁).trans (hW x).1)
      ((natDegree_le_of_dvd hC₂ h₂).trans (hW x).2)
      (fun π _ ha hb => dvd_fixedNumerator_of_dvd_wronskians (ha.trans hC₁) (hb.trans hC₂)) hR
      (leadingCoeff_ne_zero.mpr h₁) (leadingCoeff_ne_zero.mpr h₂)
    rw [← hz₁] at hE₁
    rw [← hz₂] at hE₂
    have hL : z.L.natDegree≤N := (natDegree_le_of_dvd (hzD.trans hC₁) h₁).trans (hW x).1
    have hLZ := hzL.ne_zero
    have hEn₁ : z.left≠0 := fun h => h₁ (by change W₁=0; rw [hE₁,h,zero_mul])
    have hEn₂ : z.right≠0 := fun h => h₂ (by change W₂=0; rw [hE₂,h,zero_mul])
    have hEz₁ : z.left.natDegree≤N :=
      (natDegree_le_of_dvd (show z.left∣W₁ from ⟨_,hE₁⟩) h₁).trans (hW x).1
    have hEz₂ : z.right.natDegree≤N :=
      (natDegree_le_of_dvd (show z.right∣W₂ from ⟨_,hE₂⟩) h₂).trans (hW x).2
    have hH₁ : d₁.root.natDegree≤N := ((natDegree_le_of_dvd
      (show d₁.root∣W₁ from by
        rw [hE₁]; exact (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_left _ _)) h₁)).trans (hW x).1
    have hH₂ : d₂.root.natDegree≤N := ((natDegree_le_of_dvd
      (show d₂.root∣W₂ from by
        rw [hE₂]; exact (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_left _ _)) h₂)).trans (hW x).2
    have hzR : z.radicand≠0 := by
      intro h
      exact mul_ne_zero hEn₁ hEn₂ (by rw [z.square_strip,h,zero_mul])
    have hg : Good z := ⟨hLZ,hEn₁,hEn₂,hEz₂,hzR,hzS⟩
    refine mem_biUnion.mpr ⟨z,mem_univ _,?_⟩
    simp only [Piece,ite_eq_left hg]
    refine mem_filter.mpr ⟨mem_univ _,d₁.root,d₂.root,hE₁,hE₂,
      mul_ne_zero hEn₂ (mul_ne_zero hG₁ d₂.root_monic.ne_zero),
      mul_ne_zero hLZ (mul_ne_zero hG₂ d₁.root_monic.ne_zero),?_,?_⟩
    · exact natDegree_mul_le.trans ((Nat.add_le_add_left natDegree_mul_le _).trans (by omega))
    · exact natDegree_mul_le.trans ((Nat.add_le_add_left natDegree_mul_le _).trans (by omega))
  have hq : q≤q^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (Fintype.card_pos : 1≤q) (by decide : 1≤2)
  have hEach (z : X) : (Piece z).card≤B := by
    by_cases hg : Good z
    · have hhg := hg
      obtain ⟨hL,hE₁,hE₂,hEz,hRa,hSf⟩ := hhg
      have hA : -K*z.right≠0 := mul_ne_zero (neg_ne_zero.mpr hK) hE₂
      have hA₀ : (-K*z.right).natDegree≤K.natDegree+N :=
        natDegree_mul_le.trans (by rw [natDegree_neg]; exact Nat.add_le_add_left hEz _)
      simp only [Piece,ite_eq_left hg]
      have hb₀ : supportEnvelope q (2*N+s) (-K*z.right).natDegree b≤
          supportEnvelope (q^2) (2*N+s) (K.natDegree+N) b :=
        supportEnvelope_mono_q_degree hq hA₀
      have hbq : supportEnvelope (q^2) (2*N+s) (-K*z.right).natDegree b≤
          supportEnvelope (q^2) (2*N+s) (K.natDegree+N) b :=
        supportEnvelope_mono_q_degree le_rfl hA₀
      by_cases hRZ : z.radicand.natDegree=0
      · have hR := eq_C_of_natDegree_eq_zero hRZ
        have hd : z.radicand.coeff 0≠0 := by intro h; exact hRa (by rw [hR,h,C_0])
        have hh := card_fixedParityRows_constant_le (m := m) (N := 2*N+s) (x₀ := x₀) hp b hd hD hG₁ hG₂ hI₀ hI hL hOdd
          (hR ▸ z.square_strip) hA
        refine hh.trans ?_
        unfold B commonParityBudget
        apply Nat.mul_le_mul
        · exact hbq.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
        · exact Nat.le_mul_of_pos_left _ (by omega)
      · have hh := card_fixedParityRows_le_elementary (m := m) (N := 2*N+s) (x₀ := x₀) hp b hD hG₁ hG₂ hI₀ hI hL
          (Nat.pos_of_ne_zero hRZ) hOdd hSf z.square_strip hA
        refine hh.trans ?_
        unfold B commonParityBudget
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul hb₀
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.add_le_add (sum_le_sum (fun j _ => Nat.pow_le_pow_left hq j.val))
          (Nat.div_le_div_right hA₀)
    · simp [Piece,hg]
  have hCode := card_ParityCode_le hK hΩ N R b
  change S.card≤_ * B
  calc
    _ ≤ ((univ : Finset X).biUnion Piece).card := card_le_card hCover
    _ ≤ ∑ z : X, (Piece z).card := card_biUnion_le
    _ ≤ ∑ _z : X, B := sum_le_sum (fun z _ => hEach z)
    _ = Nat.card X*B := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right B hCode

end
end OddTwin.MarkedQuadraticNormOddCarrier
