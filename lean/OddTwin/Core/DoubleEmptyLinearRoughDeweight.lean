module

public import OddTwin.Core.DoubleEmptyLongSieveMajorant
public import OddTwin.Core.DoubleEmptySignedSelectedDeweight

import Mathlib.Tactic

/-! The actual rank bands for a linear rough cutoff, with an
unconditional short-product upper sieve on the freely varying P box.
The signed comparison still concerns one fixed-budget selected term. -/

@[expose] public section

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset
open OddTwin.DoubleEmptySelectorTail OddTwin.DoubleEmptyHankelSpan OddTwin.DoubleEmptyHankelBand
open OddTwin.DoubleEmptyRefinementProject OddTwin.DoubleEmptyLiteralRoughDeweight
open OddTwin.DoubleEmptySourceSelectedTerm OddTwin.DoubleEmptySignedSelectedDeweight
open OddTwin.DoubleEmptyBoundedRoughCRT OddTwin.DoubleEmptyLongSieveMajorant
open OddTwin.SignedFourierProjection

namespace OddTwin.DoubleEmptyLinearRoughDeweight

noncomputable section

variable {F : Type*} [Field F] [Fintype F] {p : ℕ}

/-- The unique linear functional representing a Fourier character
relative to the nontrivial base character. -/
def chartRepresentative (C : Chart F p) (ψ : AddChar F ℂ) (hψ : ψ≠0)
    (χ : AddChar C.XBox ℂ) : C.XBox →ₗ[F] F :=
  Classical.choose ((linear_dual_comp_bijective (U := C.XBox) ψ hψ).surjective χ)

theorem chartRepresentative_apply (C : Chart F p) (ψ : AddChar F ℂ) (hψ : ψ≠0)
    (χ : AddChar C.XBox ℂ) (x : C.XBox) : χ x=ψ (chartRepresentative C ψ hψ χ x) :=
  (DFunLike.congr_fun (Classical.choose_spec
    ((linear_dual_comp_bijective (U := C.XBox) ψ hψ).surjective χ)) x).symm

def chartCharacterRank (C : Chart F p) (ψ : AddChar F ℂ) (hψ : ψ≠0)
    (χ : AddChar C.XBox ℂ) : ℕ :=
  (boxHankelMatrix (chartRepresentative C ψ hψ χ) (C.I^p) C.matrix_atom_cap).rank

theorem chartCharacterRank_le (C : Chart F p) (ψ : AddChar F ℂ) (hψ : ψ≠0)
    (χ : AddChar C.XBox ℂ) : chartCharacterRank C ψ hψ χ≤C.cy :=
  Matrix.rank_le_width _

/-- Filter by exact rank, and use the long-prime sieve with
threshold twice that rank. Every selected modulus has degree ≤46*y. -/
def linearSieveBands (C : Chart F p) (y t : ℕ) (ψ : AddChar F ℂ) (hψ : ψ≠0) :
    SieveBands C ℕ (LongChoice F y) where
  idx := Ico (t+1) (C.cy+1)
  band b := univ.filter (fun χ => chartCharacterRank C ψ hψ χ=b)
  lower b := b
  upper b := b
  testIdx b := longChoices C y (2*b)
  primes _ l := longModulusFactors l
  coeff _ l := longCoeff l
  test _ l := longResidueTest l
  meanUpper b := 6*((pairRoughSet C y).dens : ℝ)*(((2*b : ℕ) : ℝ)+1)^12

theorem linearSieveBands_weight (C : Chart F p) (y t : ℕ) (ψ : AddChar F ℂ) (hψ : ψ≠0)
    (b : ℕ) (x : C.XBox) :
    (linearSieveBands C y t ψ hψ).weight b x=longRoughMajorant C y (2*b) x :=
  (longRoughMajorant_expansion C y (2*b) x).symm

/-- The actual block weights discharge every rough-sieve guard.
Only the displayed chart width, column and existing refinement
conditions are needed; no model mean or rank partition is assumed. -/
theorem linearSieveGuards (C : Chart F p) (R : Refinement C)
    (y t : ℕ) (ψ : AddChar F ℂ) (hψ : ψ≠0)
    (hI : C.I.Monic) (hSupp : supportedEndpointResidues C) (hq : 3≤Fintype.card F)
    (hSieveWidth : 46*y≤C.sd) (hYCols : y≤C.cy)
    (hWidth : p≤C.sd-(sourceShortModulus (F := F) p t).natDegree)
    (hCols : t<C.cy) (hRef : C.I^p*sourceShortModulus p t∣R.W)
    (hTop : (p+1)*C.h+p*(t+1)≤R.top) :
    SieveGuards R t y ψ (linearSieveBands C y t ψ hψ) := by
  have hw := hSieveWidth.trans (sd_le_nx C)
  have hρ : 0<((pairRoughSet C y).dens : ℝ) :=
    (by positivity : 0<((1:ℝ)/((y:ℝ)+1)^12)/2).trans_le
      (pairRoughSet_density_poly_lower_linear C y hI hSupp hq hw)
  refine ⟨hρ,hWidth,hCols,hRef,hTop,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro χ ha hb
    exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  · intro χ hχ
    refine ⟨chartRepresentative C ψ hψ χ,chartRepresentative_apply C ψ hψ χ,?_⟩
    change chartCharacterRank C ψ hψ χ≤t
    by_contra! ht
    let b := chartCharacterRank C ψ hψ χ
    have hB : b∈(linearSieveBands C y t ψ hψ).idx :=
      mem_Ico.mpr ⟨by change t+1≤chartCharacterRank C ψ hψ χ; omega,
        Nat.lt_succ_of_le (chartCharacterRank_le C ψ hψ χ)⟩
    exact hχ (mem_biUnion.mpr ⟨b,hB,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  · intro b hb
    have h := (mem_Ico.mp hb).1
    change 1≤b
    omega
  · intro b _ χ hχ
    have hb := (mem_filter.mp hχ).2
    exact ⟨chartRepresentative C ψ hψ χ,chartRepresentative_apply C ψ hψ χ,hb.ge,hb.le⟩
  · intro b _ x
    rw [linearSieveBands_weight]
    exact (longRoughMajorant_bounds C y (2*b) hI hSupp hq hw).1 x
  · intro b _
    change 2*b<C.cy ∨ ∀ x z, _ 
    by_cases hb : 2*b<C.cy
    · exact Or.inl hb
    · refine Or.inr fun x z => ?_
      have hy : y≤2*b := hYCols.trans (by omega)
      rw [linearSieveBands_weight,linearSieveBands_weight,longRoughMajorant_eq_one C y (2*b) hy,
        longRoughMajorant_eq_one C y (2*b) hy]
  · intro b _ l hl π hπ
    exact (longChoice_support C y (2*b) hl).1 π hπ
  · intro b _ l hl
    exact (longChoice_support C y (2*b) hl).2.trans hSieveWidth
  · intro b _
    change 0≤6*((pairRoughSet C y).dens : ℝ)*(((2*b : ℕ) : ℝ)+1)^12
    positivity
  · intro b _
    simp only [linearSieveBands_weight]
    exact (longRoughMajorant_bounds C y (2*b) hI hSupp hq hw).2

/-- The rank cost after cancellation of the actual rough density. -/
def linearRankCost (F : Type*) [Field F] [Fintype F] (b : ℕ) : ℝ :=
  Real.sqrt (6*(((2*b : ℕ) : ℝ)+1)^12*selectorTail F b)

theorem linearSieveBands_bound_eq (C : Chart F p) (y t : ℕ) (ψ : AddChar F ℂ) (hψ : ψ≠0)
    (hρ : 0<((pairRoughSet C y).dens : ℝ)) :
    (linearSieveBands C y t ψ hψ).bound y=∑ b ∈ Ico (t+1) (C.cy+1), linearRankCost F b := by
  let ρ := ((pairRoughSet C y).dens : ℝ)
  unfold SieveBands.bound
  rw [sum_div]
  apply sum_congr rfl
  intro b _
  let X := (((2*b : ℕ) : ℝ)+1)^12
  let T := selectorTail F b
  change Real.sqrt (ρ*(6*ρ*X)*T)/ρ=Real.sqrt (6*X*T)
  rw [show ρ*(6*ρ*X)*T=ρ^2*(6*X*T) by ring,
    Real.sqrt_mul (sq_nonneg ρ),Real.sqrt_sq_eq_abs,abs_of_pos hρ,mul_comm ρ,mul_div_cancel_right₀ _ hρ.ne']

variable [Fact p.Prime] [CharP F p] [PerfectRing F p]

/-- Literal signed replacement at a genuinely linear rough cutoff
in the freely varying actual chart. The prime-D class budget is fixed;
no growing prime-D progression or signed cancellation is asserted. -/
theorem eventually_linear_cutoff_signed_selected_deweights (B : ℕ) (hq : 3≤Fintype.card F) :
    ∃ N : ℕ,
      ∀ (C : Chart F p) (A : CoarseD C), C.I.Monic → C.ell≤B →
      N≤C.s → IsCoprime C.I C.Dₐ.1 → IsCoprime A.I A.D₀.1 →
      supportedEndpointResidues C →
      ∀ j e : ℕ, sourceShortModulus p j∣A.I → C.I.natDegree≤e*Fintype.card F^j →
      4*e≤Fintype.card F*(j+1) →
      ∀ (R : Refinement C) (y t : ℕ), 46*y≤C.sd → y≤C.cy →
        p≤C.sd-(sourceShortModulus (F := F) p t).natDegree → t<C.cy →
        C.I^p*sourceShortModulus p t∣R.W → (p+1)*C.h+p*(t+1)≤R.top →
        ∀ (sm lo hi : ℕ) (ψ : AddChar F ℂ), ψ≠0 →
        ∀ ε : F, ε≠0 → ∀ ξ : AddChar C.XBox ℂ,
        ‖signedRoughMean C y ξ (sourceTerm A sm lo hi)-
          signedRoughMean C y ξ (projectAlong R.period (sourceTerm A sm lo hi))‖≤
            2*(∑ b ∈ Ico (t+1) (C.cy+1), linearRankCost F b) := by
  obtain ⟨N,hN⟩ := eventually_fixed_budget_signed_selected_deweights (p := p) B hq
  refine ⟨N,fun C A hI hB hs hDc hDa hSupp j e hj he hcut R y t hSieveWidth hYCols
    hWidth hCols hRef hTop sm lo hi ψ hψ ε hε ξ => ?_⟩
  have hAell : A.ell≤B :=
    (add_le_add (natDegree_le_of_dvd A.divides C.hI) A.h_le).trans hB
  have hA := linearSieveGuards C R y t ψ hψ hI hSupp hq hSieveWidth hYCols hWidth hCols hRef hTop
  have h := hN C A hI hB hAell hs hDc hDa j e hj he hcut R (linearSieveBands C y t ψ hψ)
    t y sm lo hi ψ hψ ε hε hA ξ
  rwa [linearSieveBands_bound_eq C y t ψ hψ hA.survival] at h

end

end OddTwin.DoubleEmptyLinearRoughDeweight
