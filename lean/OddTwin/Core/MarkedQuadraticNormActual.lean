module

public import OddTwin.Core.MarkedQuadraticNormDeterminant
public import OddTwin.Core.MarkedGaussCarrierRarity

import Mathlib.Tactic

/-!
# Lifting one elementary norm residue to the actual same-D marked row

A fixed parity and primitive norm residue costs only its explicit
O(N) norm pairs times the true anchored Wronskian kernel. The degree
cap here is on the norm coordinates, not on the ambient input box.
-/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset
open OddTwin.LocalDerivativeJets
open OddTwin.CartierWronskian (wronskian)
open OddTwin.TwoCopyCollisionCount (movingWronskian cofactorDifferential kernelLength)
open OddTwin.TwoCopyWronskian (fixedNumerator)
open OddTwin.MarkedQuadraticNormDeterminant
open OddTwin.MarkedGaussCarrierRarity (movingWronskian_anchored card_scaled_differential_fiber_le)

namespace OddTwin.MarkedQuadraticNormActual
noncomputable section

variable {F : Type*} [Field F]

/-- Witnesses retain both actual Wronskians and the fully scaled norm
coordinates; no unspecified degree-only surrogate is introduced. -/
structure ActualResidueWitness {m : ℕ}
    (D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r : F[X]) (N : ℕ) (x : V F m) where
  H₁ : F[X]
  H₂ : F[X]
  u : V F (N+1)
  v : V F (N+1)
  h₁ : movingWronskian D G₁ C₁ (x₀+I*x.val)=E₁*H₁^2
  h₂ : movingWronskian D G₂ C₂ (x₀+I*x.val)=E₂*H₂^2
  uScale : E₂*(G₁*H₂)=g*u.val
  vScale : L*(G₂*H₁)=g*v.val
  uNe : u.val≠0
  vNe : v.val≠0
  residue : A∣u.val-r*v.val

variable [Fintype F]

theorem actualWitness_mem_normResidueSet {m N : ℕ}
    {D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r Δ : F[X]} {x : V F m}
    (hg : g≠0) (hStrip : E₁*E₂=Δ*L^2)
    (hNorm : -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂=g^2*A)
    (w : ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N x) :
    (w.u,w.v)∈normResidueSet A Δ r N := by
  refine mem_normResidueSet.mpr ⟨w.uNe,w.vNe,?_,w.residue⟩
  have h := movingWronskians_squareParts_norm w.h₁ w.h₂ hStrip
  rw [w.uScale,w.vScale,hNorm] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hg)
  calc
    _ = (g*w.u.val)^2-Δ*(g*w.v.val)^2 := by ring
    _ = _ := h

omit [Fintype F] in
theorem actualWitness_same_v_same_Wronskian
    {m N : ℕ} {D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r : F[X]} {x y : V F m}
    (hL : L≠0) (hG₂ : G₂≠0)
    (w : ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N x)
    (w' : ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N y)
    (he : w.v=w'.v) :
    movingWronskian D G₁ C₁ (x₀+I*x.val)=movingWronskian D G₁ C₁ (x₀+I*y.val) := by
  have hs : L*(G₂*w.H₁)=L*(G₂*w'.H₁) := by rw [w.vScale,w'.vScale,he]
  rw [w.h₁,w'.h₁,mul_left_cancel₀ hG₂ (mul_left_cancel₀ hL hs)]

def actualResidueRows {m : ℕ}
    (D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r : F[X]) (N : ℕ) : Finset (V F m) :=
  univ.filter fun x => Nonempty (ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N x)

set_option maxHeartbeats 1000000 in
/-- The genuine lifted count in one fixed parity/gcd/root chart.
No upper estimate on the rest of the odd support is asserted here. -/
theorem card_actualResidueRows_le {p m N : ℕ} [CharP F p] (hp : 0<p)
    {D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r Δ : F[X]}
    (hD : D.Separable) (hG₁ : G₁≠0) (hG₂ : G₂≠0) (hIn : I≠0)
    (hI : I.derivative=0) (hL : L≠0) (hg : g≠0) (hA : A≠0)
    (hΔ : 0<Δ.natDegree) (hOdd : (2:F)≠0) (hr : A∣r^2-Δ)
    (hStrip : E₁*E₂=Δ*L^2)
    (hNorm : -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂=g^2*A) :
    (actualResidueRows (m := m) D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N).card≤
      (2+4*(N+1))*(Fintype.card F)^kernelLength p m D.natDegree := by
  let X := V F (N+1) × V F (N+1)
  let B := normResidueSet A Δ r N
  let W (x : V F m) := movingWronskian D G₁ C₁ (x₀+I*x.val)
  let Witness (x : V F m) := ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N x
  let S := actualResidueRows (m := m) D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N
  have hS (x : V F m) : x∈S ↔ Nonempty (Witness x) := by simp [S,Witness,actualResidueRows]
  let pick (x : V F m) : X := if hx : x∈S then
    let w := Classical.choice ((hS x).mp hx)
    (w.u,w.v)
    else 0
  have hPick (x : V F m) (hx : x∈S) :
      pick x=((Classical.choice ((hS x).mp hx)).u,(Classical.choice ((hS x).mp hx)).v) := by
    simp only [pick,dite_eq_left hx]
  have hMaps : (↑S : Set (V F m)).MapsTo pick B := by
    intro x hx
    change pick x∈B
    rw [hPick x hx]
    exact actualWitness_mem_normResidueSet hg hStrip hNorm _
  have hSame (x y : V F m) (hx : x∈S) (hy : y∈S) (he : pick x=pick y) : W x=W y := by
    rw [hPick x hx,hPick y hy] at he
    exact actualWitness_same_v_same_Wronskian hL hG₂ _ _ (congrArg Prod.snd he)
  let Q := Fintype.card F ^ kernelLength p m D.natDegree
  have hQ (b : X) : (S.filter fun x => pick x=b).card≤Q := by
    let T := S.filter fun x => pick x=b
    by_cases hT : T.Nonempty
    · obtain ⟨y,hy⟩ := hT
      have hY := mem_filter.mp hy
      let TypeW := {x : V F m //
        movingWronskian D G₁ C₁ x₀+(G₁^2*I)*cofactorDifferential D x.val=W y}
      let f (x : ↥T) : TypeW := ⟨x.val,by
        have hh := mem_filter.mp x.property
        rw [← movingWronskian_anchored hI]
        exact hSame x.val y hh.1 hY.1 (hh.2.trans hY.2.symm)⟩
      have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : TypeW => z.val) h)
      calc
        T.card = Nat.card (↥T) := by simp [Nat.card_eq_fintype_card]
        _ ≤ Nat.card TypeW := Nat.card_le_card_of_injective f hf
        _ ≤ Q := card_scaled_differential_fiber_le hp hD (mul_ne_zero (pow_ne_zero 2 hG₁) hIn)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hT
      change T.card≤Q
      simp [he]
  change S.card≤(2+4*(N+1))*Q
  rw [card_eq_sum_card_fiberwise hMaps]
  calc
    _ ≤ ∑ _b ∈ B, Q := sum_le_sum (fun b _ => hQ b)
    _ = B.card*Q := by simp
    _ ≤ _ := Nat.mul_le_mul_right Q (card_normResidueSet_le hA hΔ hOdd hr)


open OddTwin.MarkedQuadraticNormResidues (primitive_norm_sqrt_congruence)

omit [Fintype F] in
/-- Primitive reduction of an exact polynomial norm, returning the
genuine common divisor and a square-root congruence. -/
theorem exists_primitive_norm_reduction {U V Δ A : F[X]}
    (hU : U≠0) (hV : V≠0) (hA : A≠0) (h : U^2-Δ*V^2=A) :
    ∃ g u v A' r : F[X], g≠0 ∧ u≠0 ∧ v≠0 ∧ A'≠0 ∧
      U=g*u ∧ V=g*v ∧ A=g^2*A' ∧ IsCoprime u v ∧ A'∣r^2-Δ ∧ A'∣u-r*v := by
  let g := EuclideanDomain.gcd U V
  obtain ⟨u,hu⟩ := EuclideanDomain.gcd_dvd_left U V
  obtain ⟨v,hv⟩ := EuclideanDomain.gcd_dvd_right U V
  change U=g*u at hu
  change V=g*v at hv
  have hg : g≠0 := by
    intro hh
    rw [hh,zero_mul] at hu
    exact hU hu
  have hu0 : u≠0 := fun hz => hU (by rw [hu,hz,mul_zero])
  have hv0 : v≠0 := fun hz => hV (by rw [hv,hz,mul_zero])
  have hc : IsCoprime u v := by
    have hb := EuclideanDomain.gcd_eq_gcd_ab U V
    change g=U*EuclideanDomain.gcdA U V+V*EuclideanDomain.gcdB U V at hb
    refine ⟨EuclideanDomain.gcdA U V,EuclideanDomain.gcdB U V,?_⟩
    apply mul_left_cancel₀ hg
    linear_combination -hb-(EuclideanDomain.gcdA U V)*hu-(EuclideanDomain.gcdB U V)*hv
  let A' := u^2-Δ*v^2
  have hAp : A=g^2*A' := by
    dsimp only [A']
    rw [hu,hv] at h
    linear_combination -h
  have hA' : A'≠0 := fun hz => hA (by rw [hAp,hz,mul_zero])
  obtain ⟨r,hr,hr'⟩ := primitive_norm_sqrt_congruence (A := A') rfl hc
  exact ⟨g,u,v,A',r,hg,hu0,hv0,hA',hu,hv,hAp,hc,hr',hr⟩

omit [Fintype F] in
/-- Every source row with the chosen square parts and capped
coordinates lands in a real primitive gcd/root chart. This is not a
prevalence assumption on the charts used by the previous proof. -/
theorem actualWitness_exists_of_squareParts {m N : ℕ}
    {D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L Δ H₁ H₂ : F[X]} {x : V F m}
    (h₁ : movingWronskian D G₁ C₁ (x₀+I*x.val)=E₁*H₁^2)
    (h₂ : movingWronskian D G₂ C₂ (x₀+I*x.val)=E₂*H₂^2)
    (hStrip : E₁*E₂=Δ*L^2)
    (hU : E₂*(G₁*H₂)≠0) (hV : L*(G₂*H₁)≠0)
    (hK : -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂≠0)
    (hNU : (E₂*(G₁*H₂)).natDegree≤N) (hNV : (L*(G₂*H₁)).natDegree≤N) :
    ∃ g A r : F[X], g≠0 ∧ g.natDegree≤N ∧ A≠0 ∧
      -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂=g^2*A ∧ A∣r^2-Δ ∧
      Nonempty (ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N x) := by
  obtain ⟨g,u,v,A,r,hg,hu,hv,hA,hsu,hsv,hAp,_,hr,hr'⟩ :=
    exists_primitive_norm_reduction hU hV hK (movingWronskians_squareParts_norm h₁ h₂ hStrip)
  have hu' : u∈V F (N+1) := by
    rw [hsu,natDegree_mul hg hu] at hNU
    apply Polynomial.mem_degreeLT.mpr
    exact (natDegree_lt_iff_degree_lt hu).mp (by omega)
  have hv' : v∈V F (N+1) := by
    rw [hsv,natDegree_mul hg hv] at hNV
    apply Polynomial.mem_degreeLT.mpr
    exact (natDegree_lt_iff_degree_lt hv).mp (by omega)
  have hgD : g.natDegree≤N := by rw [hsu,natDegree_mul hg hu] at hNU; omega
  exact ⟨g,A,r,hg,hgD,hA,hAp,hr,⟨⟨H₁,H₂,⟨u,hu'⟩,⟨v,hv'⟩,h₁,h₂,hsu,hsv,hu,hv,hr'⟩⟩⟩

end
end OddTwin.MarkedQuadraticNormActual
