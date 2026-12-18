module

public import OddTwin.Core.MarkedQuadraticNormActual

import Mathlib.Tactic

/-!
# Complete finite union over primitive residue charts

For a fixed pair of genuine parity parts and a nonconstant squarefree
radicand, all literal source rows land in the explicit gcd/residue
cover. The remaining divisor and parity support envelopes are ordinary
unsigned combinatorics, not a signed estimate.
-/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin.LocalDerivativeJets
open OddTwin.TwoCopyCollisionCount (movingWronskian kernelLength)
open OddTwin.TwoCopyWronskian (fixedNumerator)
open OddTwin.MarkedQuadraticNormResidues
open OddTwin.MarkedQuadraticNormActual

namespace OddTwin.MarkedQuadraticNormRowCount
noncomputable section

variable {F : Type*} [Field F] [Fintype F]

theorem squareRootBox_monic_card_le {A Δ : F[X]} (hM : A.Monic)
    (hOdd : (2:F)≠0) (hSf : Squarefree Δ) :
    (squareRootBox A Δ 1).card≤2^(normalizedFactors A).toFinset.card := by
  let S := (normalizedFactors A).toFinset
  let e (π : F[X]) := (normalizedFactors A).count π
  have hS (π : F[X]) (hπ : π∈S) : π.Monic ∧ Irreducible π ∧ 0<e π := by
    have hh := Multiset.mem_toFinset.mp hπ
    have hh' := (Polynomial.mem_normalizedFactors_iff hM.ne_zero).mp hh
    exact ⟨hh'.2.1,hh'.1,Multiset.count_pos.mpr hh⟩
  have hA : (∏ π ∈ S, π^e π)=A :=
    (prod_multiset_count (normalizedFactors A)).symm.trans
      ((prod_normalizedFactors_eq hM.ne_zero).trans hM.normalize_eq_self)
  change (squareRootBox A Δ 1).card ≤ 2^S.card
  rw [← hA]
  exact squareRootBox_product_card_le S e Δ hS hOdd hSf

/-- Actual candidate gcds, including their nonzero leading scalars. -/
def gcdBox (A₀ : F[X]) (N : ℕ) : Finset (V F (N+1)) :=
  univ.filter (fun g => g.val≠0 ∧ g.val^2∣A₀)

theorem mem_gcdBox {A₀ : F[X]} {N : ℕ} {g : V F (N+1)} :
    g∈gcdBox A₀ N ↔ g.val≠0 ∧ g.val^2∣A₀ := by simp [gcdBox]

def normQuotient {A₀ : F[X]} {N : ℕ} (g : ↥(gcdBox A₀ N)) : F[X] :=
  Classical.choose (mem_gcdBox.mp g.property).2

theorem normQuotient_spec {A₀ : F[X]} {N : ℕ} (g : ↥(gcdBox A₀ N)) :
    A₀=g.val.val^2*normQuotient g :=
  Classical.choose_spec (mem_gcdBox.mp g.property).2

theorem normQuotient_ne_zero {A₀ : F[X]} {N : ℕ} (hA₀ : A₀≠0)
    (g : ↥(gcdBox A₀ N)) : normQuotient g≠0 :=
  fun h => hA₀ (by rw [normQuotient_spec g,h,mul_zero])

/-- The canonical short representative of a square-root class retains
both the root congruence and the linear coordinate congruence. -/
theorem actualWitness_canonical_root {m N : ℕ}
    {D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r Δ : F[X]} {x : V F m}
    (hA : A≠0) (hr : A∣r^2-Δ)
    (w : ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A r N x) :
    ∃ t ∈ squareRootBox (normalize A) Δ 1,
      Nonempty (ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g A t.val N x) := by
  let P := (normalize A)^1
  let t := residueBox P ((monic_normalize hA).pow 1) r
  have ht : P∣t.val-r := dvd_modByMonic_sub r P
  have ht' : A∣t.val-r := (associated_normalize A).dvd.trans (by simpa only [P,pow_one] using ht)
  have hW : A∣w.u.val-t.val*w.v.val := by
    convert dvd_sub w.residue (dvd_mul_of_dvd_left ht' w.v.val) using 1
    ring
  have hR : P∣r^2-Δ := by
    simpa only [P,pow_one] using (normalize_associated A).dvd.trans hr
  have hR' : P∣t.val^2-Δ := by
    convert dvd_add hR (dvd_mul_of_dvd_left ht (t.val+r)) using 1
    ring
  refine ⟨t,?_,⟨⟨w.H₁,w.H₂,w.u,w.v,w.h₁,w.h₂,w.uScale,w.vScale,w.uNe,w.vNe,hW⟩⟩⟩
  change t∈(Finset.univ.filter (fun z : V F P.natDegree => P∣z.val^2-Δ))
  simp only [mem_filter,mem_univ,true_and,hR']

/-- Actual rows whose two Wronskians possess the fixed parity parts
and whose exact stripped norm coordinates meet the cap. -/
def fixedParityRows {m : ℕ}
    (D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L : F[X]) (N : ℕ) : Finset (V F m) :=
  univ.filter fun x => ∃ H₁ H₂ : F[X],
    movingWronskian D G₁ C₁ (x₀+I*x.val)=E₁*H₁^2 ∧
    movingWronskian D G₂ C₂ (x₀+I*x.val)=E₂*H₂^2 ∧
    E₂*(G₁*H₂)≠0 ∧ L*(G₂*H₁)≠0 ∧
    (E₂*(G₁*H₂)).natDegree≤N ∧ (L*(G₂*H₁)).natDegree≤N

set_option maxHeartbeats 1400000 in
/-- A weighted sum of explicit gcd/root counts bounds the entire
genuine fixed-parity sector with a nonconstant squarefree radicand.
Each exact root chart costs only its polynomial norm count times
one true anchored Wronskian fibre size. -/
theorem card_fixedParityRows_le {p m N : ℕ} [CharP F p] (hp : 0<p)
    {D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L Δ : F[X]}
    (hD : D.Separable) (hG₁ : G₁≠0) (hG₂ : G₂≠0) (hI₀ : I≠0)
    (hI : I.derivative=0) (hL : L≠0) (hΔ : 0<Δ.natDegree)
    (hOdd : (2:F)≠0) (hSf : Squarefree Δ) (hStrip : E₁*E₂=Δ*L^2)
    (hA₀ : -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂≠0) :
    (fixedParityRows (m := m) D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L N).card≤
      (∑ g : ↥(gcdBox (-(fixedNumerator D G₁ G₂ C₁ C₂)*E₂) N),
        2^(normalizedFactors (normalize (normQuotient g))).toFinset.card) *
      ((2+4*(N+1))*(Fintype.card F)^kernelLength p m D.natDegree) := by
  let A₀ := -(fixedNumerator D G₁ G₂ C₁ C₂)*E₂
  let G := gcdBox A₀ N
  let R (g : ↥G) := squareRootBox (normalize (normQuotient g)) Δ 1
  let S := fixedParityRows (m := m) D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L N
  let block (g : ↥G) (r : ↥(R g)) :=
    actualResidueRows (m := m) D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g.val.val (normQuotient g) r.val.val N
  let Cover (g : ↥G) := (R g).attach.biUnion (block g)
  let B := (2+4*(N+1))*(Fintype.card F)^kernelLength p m D.natDegree
  have hCover : S⊆G.attach.biUnion Cover := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    obtain ⟨H₁,H₂,h₁,h₂,hu,hv,huD,hvD⟩ := hx'
    obtain ⟨g,A,r,hg,hd,hA,hEq,hr,⟨w⟩⟩ :=
      actualWitness_exists_of_squareParts h₁ h₂ hStrip hu hv hA₀ huD hvD
    have hgD : g∈V F (N+1) := by
      exact Polynomial.mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt hg).mp (by omega))
    let gg : ↥G := ⟨⟨g,hgD⟩,mem_gcdBox.mpr ⟨hg,⟨A,hEq⟩⟩⟩
    have hE : A=normQuotient gg :=
      mul_left_cancel₀ (pow_ne_zero 2 hg) (hEq.symm.trans (normQuotient_spec gg))
    have hN : normQuotient gg≠0 := normQuotient_ne_zero hA₀ gg
    have hh : normQuotient gg∣r^2-Δ := hE ▸ hr
    have w' : ActualResidueWitness D G₁ G₂ C₁ C₂ I x₀ E₁ E₂ L g (normQuotient gg) r N x :=
      hE ▸ w
    obtain ⟨t,ht,hw⟩ := actualWitness_canonical_root hN hh w'
    apply mem_biUnion.mpr
    refine ⟨gg,mem_attach _ _,mem_biUnion.mpr ⟨⟨t,ht⟩,mem_attach _ _,?_⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,hw⟩
  have hRow (g : ↥G) (r : ↥(R g)) : (block g r).card≤B := by
    have hgn : g.val.val≠0 := (mem_gcdBox.mp g.property).1
    have hAn : normQuotient g≠0 := normQuotient_ne_zero hA₀ g
    have hr : normQuotient g∣r.val.val^2-Δ := (associated_normalize _).dvd.trans (by
      simpa only [R,squareRootBox,mem_filter,mem_univ,true_and,pow_one] using r.property)
    exact card_actualResidueRows_le hp hD hG₁ hG₂ hI₀ hI hL hgn hAn hΔ hOdd
      hr hStrip (normQuotient_spec g)
  have hB (g : ↥G) : (Cover g).card≤2^(normalizedFactors (normalize (normQuotient g))).toFinset.card*B := by
    have hRm := squareRootBox_monic_card_le (monic_normalize (normQuotient_ne_zero hA₀ g)) hOdd hSf
    calc
      _ ≤ ∑ r ∈ (R g).attach, (block g r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ (R g).attach, B := sum_le_sum (fun r _ => hRow g r)
      _ = (R g).card*B := by simp
      _ ≤ _ := Nat.mul_le_mul_right B hRm
  calc
    S.card ≤ (G.attach.biUnion Cover).card := card_le_card hCover
    _ ≤ ∑ g ∈ G.attach, (Cover g).card := card_biUnion_le
    _ ≤ ∑ g ∈ G.attach, 2^(normalizedFactors (normalize (normQuotient g))).toFinset.card*B :=
      sum_le_sum (fun g _ => hB g)
    _ = _ := by rw [← sum_mul]; simp only [attach_eq_univ]; rfl

end
end OddTwin.MarkedQuadraticNormRowCount
