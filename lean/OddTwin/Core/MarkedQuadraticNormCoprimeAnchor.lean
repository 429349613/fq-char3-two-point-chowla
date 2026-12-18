module

public import OddTwin.Core.MarkedQuadraticNormApplication

import Mathlib.Tactic

/-!
# Arbitrary coprime anchor for the moving Wronskian fibre bound

A nonzero kernel element is constrained by its leading degree.
There is at most one allowed leading slot per block of p after the
degree of D. No vanishing derivative of the anchor modulus is needed.
-/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset
open OddTwin.LocalDerivativeJets
open OddTwin.TwoCopyCollisionCount

namespace OddTwin.MarkedQuadraticNormCoprimeAnchor
noncomputable section

/-- The coefficient slots in which any nonzero difference of
elements of the anchored kernel may lead. -/
abbrev LeadingSlots (p m d i : ℕ) :=
  {j : Fin m // d≤j.val ∧ p∣i+(j.val-d)}

theorem card_leadingSlots_le_kernelLength {p m d i : ℕ} (hp : 0<p) :
    Fintype.card (LeadingSlots p m d i)≤kernelLength p m d := by
  let f (j : LeadingSlots p m d i) : Fin (kernelLength p m d) := ⟨(j.val.val-d)/p, by
    rw [kernelLength,Nat.lt_div_iff_mul_lt hp,Nat.add_sub_cancel]
    exact (Nat.div_mul_le_self _ _).trans_lt (by
      have hl := j.val.isLt
      have hj := j.property.1
      omega)⟩
  have hf : Function.Injective f := by
    intro x y h
    have hq : (x.val.val-d)/p=(y.val.val-d)/p := congrArg Fin.val h
    have hmx := Nat.mod_eq_zero_of_dvd x.property.2
    have hmy := Nat.mod_eq_zero_of_dvd y.property.2
    have hm : (x.val.val-d)%p=(y.val.val-d)%p :=
      Nat.ModEq.add_left_cancel' i (hmx.trans hmy.symm)
    have he := Nat.mod_add_div (x.val.val-d) p
    rw [hm,hq,Nat.mod_add_div] at he
    have hx := x.property.1
    have hy := y.property.1
    exact Subtype.ext (Fin.ext (by omega))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

variable {F : Type*} [Field F] [Fintype F]

/-- The full actual kernel bound for an arbitrary anchor coprime to D. -/
theorem card_coprime_anchored_kernel_le {p m : ℕ} [CharP F p]
    (hp : 0<p) {D I : F[X]} (hD : D.Separable) (hI : I≠0) (hDI : IsCoprime D I) :
    Nat.card {x : V F m // cofactorDifferential D (I*x.val)=0}≤
      (Fintype.card F)^kernelLength p m D.natDegree := by
  let X := {x : V F m // cofactorDifferential D (I*x.val)=0}
  let J := LeadingSlots p m D.natDegree I.natDegree
  let f (x : X) (j : J) := x.val.val.coeff j.val.val
  have hSlot (x : V F m) (hx : cofactorDifferential D (I*x.val)=0) (hxn : x.val≠0) :
      ∃ j : J, j.val.val=x.val.natDegree := by
    obtain ⟨w,hw,hder⟩ := (kernel_iff_dvd_derivative D (I*x.val) hD).mp hx
    have hDvd : D∣x.val := hDI.dvd_of_dvd_mul_left ⟨w,hw⟩
    have hs := natDegree_le_of_dvd hDvd hxn
    have hm := (natDegree_lt_iff_degree_lt hxn).mpr (Polynomial.mem_degreeLT.mp x.property)
    have hW : w≠0 := fun hz => (mul_ne_zero hI hxn) (by rw [hw,hz,mul_zero])
    have hdeg := congrArg natDegree hw
    rw [natDegree_mul hI hxn,natDegree_mul hD.ne_zero hW] at hdeg
    have he := congrArg natDegree (expand_contract p hder hp.ne')
    rw [natDegree_expand] at he
    refine ⟨⟨⟨x.val.natDegree,hm⟩,hs,?_⟩,rfl⟩
    refine ⟨(contract p w).natDegree,?_⟩
    change I.natDegree + (x.val.natDegree - D.natDegree) = p * (contract p w).natDegree
    have hmul : (contract p w).natDegree * p = p * (contract p w).natDegree := Nat.mul_comm _ _
    omega
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    by_contra hne
    let z := x.val-y.val
    have hz0 : z.val≠0 := sub_ne_zero.mpr hne
    have hz : cofactorDifferential D (I*z.val)=0 := by
      change cofactorDifferential D (I*(x.val.val-y.val.val))=0
      rw [mul_sub,cofactorDifferential_sub,x.property,y.property,sub_self]
    obtain ⟨j,hj⟩ := hSlot z hz hz0
    have he' := congrFun he j
    change x.val.val.coeff j.val.val=y.val.val.coeff j.val.val at he'
    have hz' : z.val.coeff j.val.val=0 := by
      change (x.val.val-y.val.val).coeff j.val.val=0
      rw [coeff_sub,he',sub_self]
    rw [hj] at hz'
    exact (leadingCoeff_ne_zero.mpr hz0) hz'
  calc
    _ ≤ Nat.card (J → F) := Nat.card_le_card_of_injective f hinj
    _ = (Fintype.card F)^Fintype.card J := by
      rw [Nat.card_eq_fintype_card,Fintype.card_fun]
    _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos (card_leadingSlots_le_kernelLength hp)

/-- Actual arbitrary-anchor Wronskian fibres are bounded by the
same free-width kernel as the derivative-zero chart. Coprimality to
the separable smoothing factor is essential to the argument. -/
theorem card_coprime_anchored_movingWronskian_fibre_le {p m : ℕ} [CharP F p]
    (hp : 0<p) {D G C₀ x₀ I : F[X]} (W : F[X])
    (hD : D.Separable) (hG : G≠0) (hI : I≠0) (hDI : IsCoprime D I) :
    Nat.card {x : V F m // movingWronskian D G C₀ (x₀+I*x.val)=W}≤
      (Fintype.card F)^kernelLength p m D.natDegree := by
  let X := {x : V F m // movingWronskian D G C₀ (x₀+I*x.val)=W}
  change Nat.card X≤_
  by_cases hX : Nonempty X
  · let a : X := hX.some
    let k : X → {x : V F m // cofactorDifferential D (I*x.val)=0} := fun x =>
      ⟨x.val-a.val,by
        have hEq := x.property.trans a.property.symm
        simp only [movingWronskian_eq,cofactorDifferential_add] at hEq
        have hcancel := mul_left_cancel₀ (pow_ne_zero 2 hG) (add_left_cancel hEq)
        have hL := add_left_cancel hcancel
        change cofactorDifferential D (I*(x.val.val-a.val.val))=0
        rw [mul_sub,cofactorDifferential_sub,hL,sub_self]⟩
    have hk : Function.Injective k := by
      intro x y h
      exact Subtype.ext ((sub_left_inj).mp (congrArg Subtype.val h))
    exact (Nat.card_le_card_of_injective k hk).trans (card_coprime_anchored_kernel_le hp hD hI hDI)
  · rw [Finite.card_eq_zero_iff.mpr (not_nonempty_iff.mp hX)]
    exact Nat.zero_le _

omit [Fintype F] in
theorem isCoprime_irreducible_of_anchor_degree_lt {D I : F[X]}
    (hD : Irreducible D) (hI : I≠0) (hdeg : I.natDegree<D.natDegree) :
    IsCoprime D I :=
  hD.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hdeg) (natDegree_le_of_dvd h hI))

omit [Fintype F] in
theorem coprime_affine_smoothing_iff {D₀ I t : F[X]} :
    IsCoprime (D₀+I*t) I ↔ IsCoprime D₀ I := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,b+a*t,?_⟩
    linear_combination h
  · rintro ⟨a,b,h⟩
    refine ⟨a,b-a*t,?_⟩
    linear_combination h

end
end OddTwin.MarkedQuadraticNormCoprimeAnchor
