module

public import OddTwin.Core.MarkedQuadraticNormBudget
public import OddTwin.Core.SameDLocalCompletion
import Mathlib.Tactic

/-! Constant-radicand exact count by ordinary polynomial factor
pairs over an extension of degree at most two. -/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.LocalDerivativeJets
open OddTwin.TwoCopyCollisionCount (movingWronskian kernelLength cofactorDifferential)
open OddTwin.TwoCopyWronskian (fixedNumerator)
open OddTwin.TwoCopySquareSupport (SupportedBox)
open OddTwin.SquareSupportDegreeCount (card_supportedBox_le_elementary)
open OddTwin.MarkedGaussCarrierRarity
open OddTwin.MarkedQuadraticNormRowCount (fixedParityRows)
open OddTwin.MarkedQuadraticNormDeterminant (movingWronskians_squareParts_norm)

namespace OddTwin.MarkedQuadraticNormConstant
noncomputable section

universe u
variable {F : Type u} [Field F] [Fintype F]

/-- A square root over F or its polynomial quadratic residue field. -/
theorem exists_small_square_root_field (d : F) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (f : F →+* K) (c : K),
      Fintype.card K≤(Fintype.card F)^2 ∧ c^2=f d := by
  by_cases h : IsSquare d
  · obtain ⟨c,hc⟩ := h
    refine ⟨F,inferInstance,inferInstance,RingHom.id F,c,?_,?_⟩
    · have hp : 1≤Fintype.card F := Fintype.card_pos
      simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1≤2)
    · simpa only [pow_two,RingHom.id_apply] using hc.symm
  · let P : F[X] := X^2-C d
    have hM : P.Monic := monic_X_pow_sub_C _ (by decide)
    have hDeg : P.natDegree=2 := natDegree_X_pow_sub_C _
    have hI : Irreducible P := by
      by_contra hn
      obtain ⟨a,b,hab,hs⟩ := (hM.not_irreducible_iff_exists_add_mul_eq_coeff hDeg).mp hn
      have hab' : -d=a*b := by simpa [P,coeff_X_pow] using hab
      have hs' : 0=a+b := by simpa [P,coeff_X_pow] using hs
      have hB : b=-a := by linear_combination -hs'
      rw [hB] at hab'
      exact h ⟨a,by linear_combination -hab'⟩
    let _ : Fact (Irreducible P) := ⟨hI⟩
    let _ : Fintype (AdjoinRoot P) :=
      Fintype.ofEquiv (V F P.natDegree) (OddTwin.SameDLocalCompletion.residueEquiv hM)
    refine ⟨AdjoinRoot P,inferInstance,inferInstance,AdjoinRoot.of P,AdjoinRoot.root P,?_,?_⟩
    · rw [(Fintype.card_congr (OddTwin.SameDLocalCompletion.residueEquiv hM).symm).trans
        (card_V F _),hDeg]
    · exact sub_eq_zero.mp (by
        simpa only [P,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] using AdjoinRoot.eval₂_root P)

variable {K : Type u} [Field K] [Fintype K]

def splitNormFactor (f : F →+* K) (c : K) (U V : F[X]) : K[X] :=
  U.map f+C c*V.map f

omit [Fintype F] [Fintype K] in
theorem splitNormFactor_mul {f : F →+* K} {d : F} {c : K} (hc : c^2=f d)
    {U V A : F[X]} (h : U^2-C d*V^2=A) :
    splitNormFactor f c U V * splitNormFactor f (-c) U V=A.map f := by
  have hh := congrArg (Polynomial.map f) h
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_C] at hh
  rw [← hc,map_pow] at hh
  simp only [splitNormFactor,C_neg]
  linear_combination hh

omit [Fintype F] [Fintype K] in
theorem splitNormFactor_same_pair {f : F →+* K} {d : F} {c : K}
    (hOdd : (2 : K)≠0) (hc0 : c≠0) (hc : c^2=f d)
    {U V U' V' A : F[X]} (hA : A≠0)
    (h : U^2-C d*V^2=A) (h' : U'^2-C d*V'^2=A)
    (he : splitNormFactor f c U V=splitNormFactor f c U' V') : U=U' ∧ V=V' := by
  have h1 := splitNormFactor_mul hc h
  have h2 := splitNormFactor_mul hc h'
  have hN : splitNormFactor f c U V≠0 := by
    intro h0
    rw [h0,zero_mul] at h1
    exact hA ((Polynomial.map_injective f f.injective) (by simpa using h1.symm))
  have he' : splitNormFactor f (-c) U V=splitNormFactor f (-c) U' V' :=
    mul_left_cancel₀ hN (h1.trans (he.symm ▸ h2.symm))
  simp only [splitNormFactor,C_neg] at he he'
  have h2' : (2:K[X])≠0 := by simpa only [map_ofNat] using (Polynomial.C_ne_zero.mpr hOdd)
  have hU : U.map f=U'.map f := by
    apply mul_left_cancel₀ h2'
    linear_combination he+he'
  have hV : V.map f=V'.map f := by
    apply mul_left_cancel₀ (mul_ne_zero h2' (C_ne_zero.mpr hc0))
    linear_combination he-he'
  exact ⟨Polynomial.map_injective f f.injective hU,Polynomial.map_injective f f.injective hV⟩

omit [Fintype F] [Fintype K] in
theorem splitNormFactor_degree_le (f : F →+* K) (c : K) {U V : F[X]} {N : ℕ}
    (hU : U.natDegree≤N) (hV : V.natDegree≤N) :
    (splitNormFactor f c U V).natDegree≤N := by
  have h1 : (U.map f).natDegree≤N := natDegree_map_le.trans hU
  have h2 : (C c*(V.map f)).natDegree≤N :=
    natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact natDegree_map_le.trans hV)
  exact (natDegree_add_le _ _).trans (max_le h1 h2)

open OddTwin.MarkedQuadraticNormBudget (card_gcdBox_le_supportEnvelope)

set_option maxHeartbeats 1400000 in
/-- All genuine rows with constant squarefree radicand are controlled
by one supported factor over a small fixed extension, times the
original exact Wronskian fibre. -/
theorem card_fixedParityRows_constant_le {p m N : ℕ} [CharP F p] (hp : 0<p)
    {D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L : F[X]} (b : ℕ) {d : F} (hd : d≠0)
    (hD : D.Separable) (hG₁ : G₁≠0) (hG₂ : G₂≠0) (hI₀ : I≠0)
    (hI : I.derivative=0) (hL : L≠0) (hOdd : (2:F)≠0)
    (hStrip : E₁*E₂=C d*L^2)
    (hA₀ : -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂≠0) :
    let A₀ := -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂
    (fixedParityRows (m := m) D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L N).card≤
      supportEnvelope ((Fintype.card F)^2) N A₀.natDegree b *
        (Fintype.card F)^kernelLength p m D.natDegree := by
  let A₀ := -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂
  let S := fixedParityRows (m := m) D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L N
  obtain ⟨K,hField,hFintype,f,c,hq,hc⟩ := exists_small_square_root_field d
  let _ : Field K := hField
  let _ : Fintype K := hFintype
  have hOddK : (2:K)≠0 := by simpa only [map_ofNat,map_zero] using f.injective.ne hOdd
  have hc0 : c≠0 := by intro hz; rw [hz,zero_pow (by decide : 2≠0)] at hc; exact hd (f.injective (by simpa using hc.symm))
  have hAmap : A₀.map f≠0 := fun h =>
    hA₀ (Polynomial.map_injective f f.injective (by simpa only [Polynomial.map_zero] using h))
  let T := SupportedBox K (A₀.map f) (N+1)
  have hChoice (x : ↥S) :
      ∃ H₁ H₂ : F[X],
        movingWronskian D G₁ C₁ (x₀+I*x.val.val)=E₁*H₁^2 ∧
        movingWronskian D G₂ C₂ (x₀+I*x.val.val)=E₂*H₂^2 ∧
        E₂*(G₁*H₂)≠0 ∧ L*(G₂*H₁)≠0 ∧
        (E₂*(G₁*H₂)).natDegree≤N ∧ (L*(G₂*H₁)).natDegree≤N :=
    (mem_filter.mp x.property).2
  choose H₁ H₂ h1 h2 hu0 hv0 huD hvD using hChoice
  let U (x : ↥S) := E₂*(G₁*H₂ x)
  let V₀ (x : ↥S) := L*(G₂*H₁ x)
  have hn (x : ↥S) : (U x)^2-C d*(V₀ x)^2=A₀ :=
    movingWronskians_squareParts_norm (h1 x) (h2 x) hStrip
  let fac (x : ↥S) := splitNormFactor f c (U x) (V₀ x)
  have hFac (x : ↥S) : fac x ∣ A₀.map f := ⟨_,(splitNormFactor_mul hc (hn x)).symm⟩
  have hFac0 (x : ↥S) : fac x≠0 := by intro h; exact hAmap (zero_dvd_iff.mp (h ▸ hFac x))
  let label (x : ↥S) : T := ⟨⟨fac x, Polynomial.mem_degreeLT.mpr
    ((natDegree_lt_iff_degree_lt (hFac0 x)).mp
      (Nat.lt_succ_of_le (splitNormFactor_degree_le f c (huD x) (hvD x))))⟩,
    fun _ _ h => h.trans (hFac x)⟩
  let W (x : V F m) := movingWronskian D G₁ C₁ (x₀+I*x.val)
  have hsame (x y : ↥S) (he : label x=label y) : W x.val=W y.val := by
    have h := (splitNormFactor_same_pair hOddK hc0 hc hA₀ (hn x) (hn y)
      (congrArg (fun z : T => z.val.val) he)).2
    have hh := mul_left_cancel₀ hG₂ (mul_left_cancel₀ hL h)
    dsimp only [W]
    rw [h1 x,h1 y,hh]
  let Q := Fintype.card F ^ kernelLength p m D.natDegree
  have hFib (t : T) : ((Finset.univ : Finset (↥S)).filter fun x => label x=t).card≤Q := by
    let J := (Finset.univ : Finset (↥S)).filter fun x => label x=t
    by_cases hJ : J.Nonempty
    · obtain ⟨y,hy⟩ := hJ
      let R₀ := {x : V F m // movingWronskian D G₁ C₁ x₀+
        (G₁^2*I)*cofactorDifferential D x.val=W y.val}
      let ff (x : ↥J) : R₀ := ⟨x.val.val,by
        rw [← movingWronskian_anchored hI]
        exact hsame x.val y ((mem_filter.mp x.property).2.trans (mem_filter.mp hy).2.symm)⟩
      have hi : Function.Injective ff := fun _ _ he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : R₀ => z.val) he))
      calc
        J.card = Nat.card (↥J) := by simp [Nat.card_eq_fintype_card]
        _ ≤ Nat.card R₀ := Nat.card_le_card_of_injective ff hi
        _ ≤ Q := card_scaled_differential_fiber_le hp hD (mul_ne_zero (pow_ne_zero 2 hG₁) hI₀)
    · have hh := Finset.not_nonempty_iff_eq_empty.mp hJ
      change J.card≤Q
      simp [hh]
  have hCard : S.card≤Nat.card T*Q := by
    rw [show S.card=(Finset.univ : Finset (↥S)).card by simp]
    rw [card_eq_sum_card_fiberwise (f := label) (t := (Finset.univ : Finset T)) (fun _ _ => mem_univ _)]
    exact (sum_le_sum (fun t _ => hFib t)).trans (by simp [Nat.card_eq_fintype_card])
  have hEnv := card_supportedBox_le_elementary hAmap N b
  have hdeg : (A₀.map f).natDegree=A₀.natDegree := natDegree_map_eq_of_injective f.injective A₀
  rw [hdeg] at hEnv
  refine hCard.trans (Nat.mul_le_mul_right Q (hEnv.trans ?_))
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul hq
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  exact sum_le_sum (fun i _ => Nat.pow_le_pow_left hq i.val)

end
end OddTwin.MarkedQuadraticNormConstant
