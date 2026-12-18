module

public import OddTwin.Core.MarkedQuadraticNormOddCarrier
public import OddTwin.Core.MarkedQuadraticNormDomains
import Mathlib.Tactic

/-! Exact specialization of the odd-conductor mass bound to the
verified literal marked-anchor degree domain. -/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset
open OddTwin.LocalDerivativeJets
open OddTwin.TwoCopyCollisionCount (kernelLength)
open OddTwin.TwoCopyWronskian (fixedNumerator)
open OddTwin.MarkedGaussCarrierRarity (supportEnvelope)
open OddTwin.MarkedQuadraticNormDomains
open OddTwin.MarkedQuadraticNormOddCarrier

namespace OddTwin.MarkedQuadraticNormApplication
noncomputable section

variable {F : Type*} [Field F]

/-- The whole anchored affine domain is valid exactly when its
literal original free-coordinate fit holds, for positive width. -/
theorem actual_anchored_domain_iff {n a : ℕ} (A₀ : M F n)
    {J₁ J₂ I x₀ : F[X]} (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hI : I≠0) (ha : 0<a) :
    (∀ t : V F a, A₀.val+(J₁*J₂)*(x₀+I*t.val)∈M F n) ↔
      x₀∈V F (n-(J₁*J₂).natDegree) ∧ a+I.natDegree≤n-(J₁*J₂).natDegree := by
  constructor
  · intro h
    exact (actual_marked_anchored_domain A₀ hJ₁ hJ₂ hI ha h).2
  · rintro ⟨hx,hfit⟩ t
    let M₀ := n-(J₁*J₂).natDegree
    have ht : t.val∈V F (M₀-I.natDegree) := Polynomial.mem_degreeLT.mpr
      ((Polynomial.mem_degreeLT.mp t.property).trans_le (by exact_mod_cast (show a≤M₀-I.natDegree by omega)))
    have hX : x₀+I*t.val∈V F M₀ := (V F M₀).add_mem hx
      ((OddTwin.ConditionalSmoothingBox.mem_box_mul_iff hI).mpr ht)
    exact OddTwin.ConditionalSmoothingBox.mem_monic_add_box (t := n) le_rfl A₀
      ((OddTwin.ConditionalSmoothingBox.mem_box_mul_iff (hJ₁.mul hJ₂).ne_zero).mpr hX)

variable [Fintype F]

/-- On the literal marked chart all required degree bounds follow
from the affine-domain fit, not an ambient coefficient-box penalty.
Nonzero fixed numerator, separability and derivative-zero conditioning
remain explicit independent hypotheses. -/
theorem card_actual_marked_oddCarrierRows_le {p n a R b : ℕ} [CharP F p] (hp : 0<p)
    (A₀ : M F n) {E₁ E₂ J₁ J₂ C₁ C₂ H D I x₀ Ω : F[X]}
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ₁D : J₁.natDegree≤n) (hJ₂D : J₂.natDegree≤n)
    (hE₁n : E₁≠0) (hE₂n : E₂≠0) (hE₁ : E₁.natDegree≤n) (hE₂ : E₂.natDegree≤n)
    (hH : H.natDegree≤n) (hD : D.natDegree≤n) (hSep : D.Separable)
    (hA₁ : E₁*A₀.val+J₁*C₁=H) (hA₂ : E₂*A₀.val+J₂*C₂=H)
    (hI₀ : I≠0) (hI : I.derivative=0) (hOdd : (2:F)≠0) (hΩ : Ω≠0) (ha : 0<a)
    (hK : fixedNumerator D (E₁*J₂) (E₂*J₁) C₁ C₂≠0)
    (hfit : x₀∈V F (n-(J₁*J₂).natDegree) ∧ a+I.natDegree≤n-(J₁*J₂).natDegree) :
    let q := Fintype.card F
    let K := fixedNumerator D (E₁*J₂) (E₂*J₁) C₁ C₂
    (actualOddCarrierRows (m := a) D (E₁*J₂) (E₂*J₁) C₁ C₂ I x₀ Ω R).card≤
      (q^2*(supportEnvelope q (6*n) K.natDegree b*(supportEnvelope q (6*n) Ω.natDegree b)^2)*
        ((R+1)^2*q^R)) *
        commonParityBudget q (14*n) (16*n) b (kernelLength p a D.natDegree) := by
  have hDom := (actual_anchored_domain_iff A₀ hJ₁ hJ₂ hI₀ ha).mpr hfit
  have hcaps := actual_anchored_marked_norm_degree_caps A₀ hJ₁ hJ₂ hJ₁D hJ₂D hE₁ hE₂ hH hD hA₁ hA₂ hDom
  have hG₁ : (E₁*J₂).natDegree≤2*n := natDegree_mul_le.trans (by omega)
  have hG₂ : (E₂*J₁).natDegree≤2*n := natDegree_mul_le.trans (by omega)
  have hB := card_actualOddCarrierRows_le_elementary (N := 6*n) (s := 2*n) (R := R) (b := b)
    hp hSep (mul_ne_zero hE₁n hJ₂.ne_zero) (mul_ne_zero hE₂n hJ₁.ne_zero)
    hI₀ hI hG₁ hG₂ hOdd hΩ hK (fun t => ⟨(hcaps t).1,(hcaps t).2.1⟩)
  dsimp only at hB ⊢
  rw [show 2*(6*n)+2*n=14*n by omega] at hB
  refine hB.trans (Nat.mul_le_mul_left _ ?_)
  unfold commonParityBudget
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul
  · exact supportEnvelope_mono_q_degree le_rfl (by have hh := (hcaps 0).2.2; omega)
  · exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
      (Nat.div_le_div_right (by have hh := (hcaps 0).2.2; omega)) _)

end
end OddTwin.MarkedQuadraticNormApplication
