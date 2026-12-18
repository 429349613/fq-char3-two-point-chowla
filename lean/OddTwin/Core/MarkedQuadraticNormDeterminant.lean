module

public import OddTwin.Core.MarkedQuadraticNormResidues
public import OddTwin.Core.TwoCopyWronskian
import Mathlib.Tactic

/-!
# Elementary determinant bound in a fixed primitive norm residue

No valuations, ideals, Laurent series or external character estimates.
Two low-degree solutions, or two high-degree solutions of the same
second-coordinate degree and leading branch, coincide up to a sign.
-/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset
open OddTwin.CartierWronskian (wronskian)
open OddTwin.TwoCopyWronskian (fixedNumerator wronskians_sub_mul_sq_eq_fixedNumerator)
open OddTwin.MarkedQuadraticNormResidues

namespace OddTwin.MarkedQuadraticNormDeterminant
noncomputable section

section Generic
variable {R : Type*} [CommRing R]

theorem norm_determinant_identity {A Δ u v a b : R}
    (h : u^2-Δ*v^2=A) (h' : a^2-Δ*b^2=A) :
    (u*b-a*v)*(u*b+a*v)=A*(b^2-v^2) := by
  linear_combination b^2*h-v^2*h'

theorem norm_det_zero_eq_or_neg [IsDomain R] {A Δ u v a b : R} (hA : A≠0)
    (h : u^2-Δ*v^2=A) (h' : a^2-Δ*b^2=A) (hdet : u*b-a*v=0) :
    (a=u ∧ b=v) ∨ (a=-u ∧ b=-v) := by
  have hid := norm_determinant_identity h h'
  rw [hdet,zero_mul,eq_comm] at hid
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hA)
  have hu : a^2=u^2 := by linear_combination h'-h+Δ*hv
  by_cases hv0 : v=0
  · have hb : b=0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with hV | hV <;> simpa [hv0] using hV
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with hU | hU <;> simp [hU,hv0,hb]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with hV | hV
    · refine Or.inl ⟨?_,hV⟩
      apply mul_right_cancel₀ hv0
      simpa only [hV] using (sub_eq_zero.mp hdet).symm
    · refine Or.inr ⟨?_,hV⟩
      apply mul_right_cancel₀ hv0
      simpa only [hV,mul_neg,neg_mul] using (sub_eq_zero.mp hdet).symm

end Generic

variable {F : Type*} [Field F]

theorem natDegree_norm_low {A Δ u v : F[X]}
    (h : u^2-Δ*v^2=A) (hLow : Δ.natDegree+2*v.natDegree≤A.natDegree) :
    2*u.natDegree≤A.natDegree := by
  rw [← natDegree_pow]
  rw [show u^2=A+Δ*v^2 by linear_combination h]
  exact (natDegree_add_le _ _).trans
    (max_le le_rfl (natDegree_mul_le.trans (by simpa only [natDegree_pow] using hLow)))

/-- Low degree is one cell: the determinant is strictly too small
to be a nonzero multiple of the norm. -/
theorem norm_low_same_residue_eq_or_neg {A Δ r u v a b : F[X]} (hA : A≠0)
    (hD : 0<Δ.natDegree) (h : u^2-Δ*v^2=A) (h' : a^2-Δ*b^2=A)
    (hL : Δ.natDegree+2*v.natDegree≤A.natDegree)
    (hL' : Δ.natDegree+2*b.natDegree≤A.natDegree)
    (hr : A∣r^2-Δ) (hu : A∣u-r*v) (ha : A∣a-r*b) :
    (a=u ∧ b=v) ∨ (a=-u ∧ b=-v) := by
  apply norm_det_zero_eq_or_neg hA h h'
  by_contra hne
  have hu' := natDegree_norm_low h hL
  have ha' := natDegree_norm_low h' hL'
  have hdet := dvd_neg.mpr (norm_same_sqrt_congruence hr hu ha).2
  rw [neg_sub,mul_comm v a] at hdet
  have hd := natDegree_le_of_dvd hdet hne
  have hSmall : (u*b-a*v).natDegree<A.natDegree := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · exact natDegree_mul_le.trans_lt (by omega)
    · exact natDegree_mul_le.trans_lt (by omega)
  omega

/-- On a high degree, the top coordinate has the forced degree and
its leading ratio is one of the two square roots of the radicand's lead. -/
theorem norm_high_forced_top {A Δ u v : F[X]} (hΔ : Δ≠0) (hv : v≠0)
    (h : u^2-Δ*v^2=A) (hHigh : A.natDegree<Δ.natDegree+2*v.natDegree) :
    2*u.natDegree=Δ.natDegree+2*v.natDegree ∧
      (u.leadingCoeff/v.leadingCoeff)^2=Δ.leadingCoeff := by
  have hE : u^2=A+Δ*v^2 := by linear_combination h
  have hM : A.natDegree<(Δ*v^2).natDegree := by
    simpa only [natDegree_mul hΔ (pow_ne_zero 2 hv),natDegree_pow] using hHigh
  have hd : (u^2).natDegree=(Δ*v^2).natDegree := by
    rw [hE,natDegree_add_eq_right_of_natDegree_lt hM]
  have hc : (u^2).leadingCoeff=(Δ*v^2).leadingCoeff := by
    rw [hE,leadingCoeff_add_of_degree_lt (degree_lt_degree hM)]
  constructor
  · simpa only [natDegree_pow,natDegree_mul hΔ (pow_ne_zero 2 hv)] using hd
  · simp only [leadingCoeff_pow,leadingCoeff_mul] at hc
    rw [div_pow,hc,mul_div_cancel_right₀ _ (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hv))]

/-- At a high degree the same leading branch forces the determinant
to vanish. The product identity retains the noncancelled plus branch;
no valuation at infinity is used. -/
theorem norm_high_same_residue_branch_eq_or_neg {A Δ r u v a b : F[X]} {d k : ℕ}
    (hA : A≠0) (hOdd : (2 : F)≠0) (hd : 0<d)
    (hv : v≠0) (hb : b≠0)
    (h : u^2-Δ*v^2=A) (h' : a^2-Δ*b^2=A)
    (huD : u.natDegree=d+k) (haD : a.natDegree=d+k)
    (hvD : v.natDegree=k) (hbD : b.natDegree=k)
    (hBranch : u.leadingCoeff/v.leadingCoeff=a.leadingCoeff/b.leadingCoeff)
    (hr : A∣r^2-Δ) (hu : A∣u-r*v) (ha : A∣a-r*b) :
    (a=u ∧ b=v) ∨ (a=-u ∧ b=-v) := by
  apply norm_det_zero_eq_or_neg hA h h'
  by_contra hne
  have hUn : u≠0 := by intro hz; rw [hz,natDegree_zero] at huD; omega
  have hAn : a≠0 := by intro hz; rw [hz,natDegree_zero] at haD; omega
  have hBranch' : u.leadingCoeff*b.leadingCoeff=a.leadingCoeff*v.leadingCoeff :=
    (div_eq_div_iff (leadingCoeff_ne_zero.mpr hv) (leadingCoeff_ne_zero.mpr hb)).mp hBranch
  have hT : (u*b).natDegree=d+k+k := by rw [natDegree_mul hUn hb,huD,hbD]
  have hT' : (a*v).natDegree=d+k+k := by rw [natDegree_mul hAn hv,haD,hvD]
  have hLC : (u*b).leadingCoeff+(a*v).leadingCoeff≠0 := by
    rw [leadingCoeff_mul,leadingCoeff_mul,hBranch',← two_mul]
    exact mul_ne_zero hOdd (mul_ne_zero (leadingCoeff_ne_zero.mpr hAn) (leadingCoeff_ne_zero.mpr hv))
  have hdeg : (u*b+a*v).degree=(u*b).degree := by
    rw [degree_add_eq_of_leadingCoeff_add_ne_zero hLC]
    have he : (u*b).degree=(a*v).degree := by
      rw [degree_eq_natDegree (mul_ne_zero hUn hb),degree_eq_natDegree (mul_ne_zero hAn hv),hT,hT']
    rw [← he,max_self]
  have hPlus := natDegree_eq_of_degree_eq hdeg
  have hPnz : u*b+a*v≠0 := by intro he; rw [he,natDegree_zero,hT] at hPlus; omega
  have hx := congrArg natDegree (norm_determinant_identity h h')
  rw [natDegree_mul hne hPnz,hPlus,hT] at hx
  have hBound : (A*(b^2-v^2)).natDegree≤A.natDegree+2*k := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add_left
    exact (natDegree_sub_le _ _).trans (by simp only [natDegree_pow,hbD,hvD,max_self,le_refl])
  have hdet := dvd_neg.mpr (norm_same_sqrt_congruence hr hu ha).2
  rw [neg_sub,mul_comm v a] at hdet
  have hBig := natDegree_le_of_dvd hdet hne
  omega

/-- Substitution of both literal moving Wronskians into the elementary
norm equation, including a stripped radicand. Our signed right-hand
side is the negative of the source's `fixedNumerator`. -/
theorem movingWronskians_squareParts_norm
    {D G₁ G₂ C₁ C₂ x E₁ E₂ H₁ H₂ R Δ : F[X]}
    (h₁ : wronskian (D*G₁) (C₁-G₁*x)=E₁*H₁^2)
    (h₂ : wronskian (D*G₂) (C₂-G₂*x)=E₂*H₂^2)
    (hStrip : E₁*E₂=Δ*R^2) :
    (E₂*(G₁*H₂))^2-Δ*(R*(G₂*H₁))^2 =
      -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂ := by
  have h := wronskians_sub_mul_sq_eq_fixedNumerator D G₁ G₂ C₁ C₂ x
  rw [h₁,h₂] at h
  linear_combination -E₂*h+(G₂*H₁)^2*hStrip


open OddTwin.LocalDerivativeJets

variable [Fintype F]

/-- The literal finite box of nonzero coordinate pairs sharing a
specified norm and one square-root residue. -/
def normResidueSet (A Δ r : F[X]) (N : ℕ) :
    Finset (V F (N+1) × V F (N+1)) :=
  univ.filter (fun z => z.1.val≠0 ∧ z.2.val≠0 ∧
    z.1.val^2-Δ*z.2.val^2=A ∧ A∣z.1.val-r*z.2.val)

theorem mem_normResidueSet {A Δ r : F[X]} {N : ℕ} {z : V F (N+1) × V F (N+1)} :
    z∈normResidueSet A Δ r N ↔ z.1.val≠0 ∧ z.2.val≠0 ∧
      z.1.val^2-Δ*z.2.val^2=A ∧ A∣z.1.val-r*z.2.val := by simp [normResidueSet]

/-- Uniform norm count for one residue: one low cell and at most two
leading branches per high degree, with at most two points per cell. -/
theorem card_normResidueSet_le {A Δ r : F[X]} {N : ℕ}
    (hA : A≠0) (hD : 0<Δ.natDegree) (hOdd : (2:F)≠0) (hr : A∣r^2-Δ) :
    (normResidueSet A Δ r N).card≤2+4*(N+1) := by
  let S := normResidueSet A Δ r N
  let X := V F (N+1) × V F (N+1)
  let H (z : X) := A.natDegree<Δ.natDegree+2*z.2.val.natDegree
  let L (z : X) := z.1.val.leadingCoeff/z.2.val.leadingCoeff
  let key (z : X) : Option (ℕ × F) :=
    if H z then some (z.2.val.natDegree,L z) else none
  have hΔ : Δ≠0 := by intro h; rw [h,natDegree_zero] at hD; omega
  have hTop (z : X) (hz : z∈S) (hHigh : H z) :
      2*z.1.val.natDegree=Δ.natDegree+2*z.2.val.natDegree ∧ L z^2=Δ.leadingCoeff :=
    let hh := mem_normResidueSet.mp hz
    norm_high_forced_top hΔ hh.2.1 hh.2.2.1 hHigh
  obtain ⟨c,hc⟩ : ∃ c : F, ∀ z : X, z∈S → H z → L z=c ∨ L z=-c := by
    by_cases he : ∃ z : X, z∈S ∧ H z
    · obtain ⟨a,ha,hah⟩ := he
      exact ⟨L a,fun z hz hzh =>
        sq_eq_sq_iff_eq_or_eq_neg.mp ((hTop z hz hzh).2.trans (hTop a ha hah).2.symm)⟩
    · exact ⟨0,fun z hz hzh => (he ⟨z,hz,hzh⟩).elim⟩
  let T := insert none ((range (N+1) ×ˢ ({c,-c} : Finset F)).image some)
  have hMaps : (↑S : Set X).MapsTo key T := by
    intro z hz
    by_cases hzh : H z
    · simp only [key,ite_eq_left hzh,mem_coe]
      apply mem_insert.mpr
      right
      apply mem_image.mpr
      refine ⟨⟨z.2.val.natDegree,L z⟩,mem_product.mpr ⟨mem_range.mpr ?_,?_⟩,rfl⟩
      · exact (natDegree_lt_iff_degree_lt (mem_normResidueSet.mp hz).2.1).mpr
          (Polynomial.mem_degreeLT.mp z.2.property)
      · exact mem_insert.mpr ((hc z hz hzh).imp id (mem_singleton.mpr))
    · simp [key,hzh,T]
  have hT : T.card≤1+2*(N+1) := calc
    _ ≤ ((range (N+1) ×ˢ ({c,-c} : Finset F)).image some).card+1 := card_insert_le ..
    _ ≤ (N+1)*({c,-c} : Finset F).card+1 := by
      exact Nat.add_le_add_right ((card_image_le).trans (by rw [card_product,card_range])) 1
    _ ≤ 1+2*(N+1) := by
      have h : ({c,-c} : Finset F).card≤2 := (card_insert_le ..).trans (by simp)
      have h' := Nat.mul_le_mul_left (N+1) h
      omega
  have hCell (x z : X) (hx : x∈S) (hz : z∈S) (hk : key x=key z) :
      z=x ∨ z=-x := by
    have hx' := mem_normResidueSet.mp hx
    have hz' := mem_normResidueSet.mp hz
    suffices (z.1.val=x.1.val ∧ z.2.val=x.2.val) ∨
        (z.1.val=-x.1.val ∧ z.2.val=-x.2.val) by
      exact this.imp (fun h => Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
        (fun h => Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    by_cases hxh : H x
    · have hzh : H z := by
        by_contra hn
        simp only [key,ite_eq_left hxh,ite_eq_right hn,reduceCtorEq] at hk
      have hj : (x.2.val.natDegree,L x)=(z.2.val.natDegree,L z) := by
        simpa only [key,ite_eq_left hxh,ite_eq_left hzh,Option.some.injEq] using hk
      have hdeg := congrArg Prod.fst hj
      have hlead := congrArg Prod.snd hj
      have hxD := (hTop x hx hxh).1
      have hzD := (hTop z hz hzh).1
      let d := Δ.natDegree/2
      have hd : 0<d := by dsimp [d]; omega
      have hXD : x.1.val.natDegree=d+x.2.val.natDegree := by dsimp [d]; omega
      have hZD : z.1.val.natDegree=d+x.2.val.natDegree := by dsimp [d]; omega
      exact norm_high_same_residue_branch_eq_or_neg hA hOdd hd hx'.2.1 hz'.2.1
        hx'.2.2.1 hz'.2.2.1 hXD hZD rfl hdeg.symm hlead hr hx'.2.2.2 hz'.2.2.2
    · have hzh : ¬H z := by
        intro hh
        simp only [key,ite_eq_right hxh,ite_eq_left hh,reduceCtorEq] at hk
      exact norm_low_same_residue_eq_or_neg hA hD hx'.2.2.1 hz'.2.2.1
        (Nat.le_of_not_lt hxh) (Nat.le_of_not_lt hzh) hr hx'.2.2.2 hz'.2.2.2
  have hFiber (a : Option (ℕ × F)) : (S.filter (fun z => key z=a)).card≤2 := by
    let U := S.filter (fun z => key z=a)
    by_cases hU : U.Nonempty
    · obtain ⟨x,hx⟩ := hU
      have hx' := mem_filter.mp hx
      have hsub : U⊆{x,-x} := by
        intro z hz
        have hz' := mem_filter.mp hz
        exact mem_insert.mpr ((hCell x z hx'.1 hz'.1 (hx'.2.trans hz'.2.symm)).imp id mem_singleton.mpr)
      exact (card_le_card hsub).trans ((card_insert_le ..).trans (by simp))
    · have he := Finset.not_nonempty_iff_eq_empty.mp hU
      change U.card≤2
      simp [he]
  change S.card≤_
  rw [card_eq_sum_card_fiberwise hMaps]
  calc
    _ ≤ ∑ _a ∈ T, 2 := sum_le_sum (fun a _ => hFiber a)
    _ = 2*T.card := by simp [mul_comm]
    _ ≤ 2+4*(N+1) := by omega

end
end OddTwin.MarkedQuadraticNormDeterminant
