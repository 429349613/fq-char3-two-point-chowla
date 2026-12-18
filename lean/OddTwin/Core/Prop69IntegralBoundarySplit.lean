module

public import OddTwin.Core.Prop69HalfDeckSplit
public import OddTwin.Core.Prop69FiniteLevelBoundary
public import OddTwin.Core.Prop69PositiveMarkBoundaryModel

/-! Odd ℓ allows an actual scalar half on the integral pro-étale
boundary kernel, and hence a genuine direct sum of its sign kernels. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69IntegralEllAdicSign OddTwin.Prop69BoundaryDeckKernel

namespace OddTwin.Prop69IntegralBoundarySplit

noncomputable section
universe u
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem two_unit (h₂ : ℓ ≠ 2) : IsUnit (2 : ℤ_[ℓ]) := by
  change IsUnit ((2 : ℕ) : ℤ_[ℓ])
  rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff,(Fact.out : ℓ.Prime).coprime_iff_not_dvd]
  exact fun hd => h₂ ((Nat.prime_two.eq_one_or_self_of_dvd ℓ hd).resolve_left
    (Fact.out : ℓ.Prime).ne_one)

def half (h₂ : ℓ ≠ 2) : ℤ_[ℓ] := (↑((two_unit ℓ h₂).unit⁻¹) : ℤ_[ℓ])

theorem half_add (h₂ : ℓ ≠ 2) : half ℓ h₂ + half ℓ h₂ = 1 := by
  have hu := Units.mul_inv (two_unit ℓ h₂).unit
  change (↑(two_unit ℓ h₂).unit : ℤ_[ℓ]) * half ℓ h₂ = 1 at hu
  rw [IsUnit.unit_spec,two_mul] at hu
  exact hu

def scalarPresheaf (c : ℤ_[ℓ]) :
    (continuousMapPresheafAb (ℤ_[ℓ]) : Scheme.{u}ᵒᵖ ⥤ Ab.{u}) ⟶ continuousMapPresheafAb (ℤ_[ℓ]) where
  app U := AddCommGrpCat.ofHom
    { toFun g := ContinuousMap.const _ c * g
      map_zero' := by ext x; simp
      map_add' := by intro f g; ext x; simp [mul_add] }
  naturality := by
    intro U V e
    rfl

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)
variable (s : Y ⟶ Y) (t : Z ⟶ Z) (hs : s ≫ f = f) (hi : t ≫ i = i ≫ s)

def scalarOnSections (c : ℤ_[ℓ]) : integralDeckSections f ℓ ⟶ integralDeckSections f ℓ :=
  ⟨Functor.whiskerLeft (proCoverTest f).op (scalarPresheaf ℓ c)⟩

theorem scalar_restrict (c : ℤ_[ℓ]) :
    scalarOnSections ℓ f c ≫ restrictBoundary f i ℓ =
      restrictBoundary f i ℓ ≫ scalarOnSections ℓ (i ≫ f) c := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  exact ((scalarPresheaf ℓ c).naturality ((boundaryTest f i).app U.unop).op).symm

theorem scalar_deck (c : ℤ_[ℓ]) :
    scalarOnSections ℓ f c ≫ integralDeckOnSheaf f s hs ℓ =
      integralDeckOnSheaf f s hs ℓ ≫ scalarOnSections ℓ f c := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  exact ((scalarPresheaf ℓ c).naturality ((proTestEndo f s hs).app U.unop).op).symm

theorem scalar_half_add (h₂ : ℓ ≠ 2) :
    scalarOnSections ℓ f (half ℓ h₂) + scalarOnSections ℓ f (half ℓ h₂) = 𝟙 _ := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  ext g
  let g' : C((pullback U.unop.hom f : Scheme),ℤ_[ℓ]) := g
  change ContinuousMap.const _ (half ℓ h₂) * g' +
    ContinuousMap.const _ (half ℓ h₂) * g' = g'
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.const_apply]
  rw [← add_mul,half_add,one_mul]

def scalarOnBoundary (c : ℤ_[ℓ]) : boundaryKernel f i ℓ ⟶ boundaryKernel f i ℓ :=
  kernel.lift _ (kernel.ι _ ≫ scalarOnSections ℓ f c) (by
    rw [Category.assoc,scalar_restrict,← Category.assoc,kernel.condition,zero_comp])

theorem scalar_boundary_deck (c : ℤ_[ℓ]) :
    scalarOnBoundary ℓ f i c ≫ boundaryKernelDeck f i s t hs hi ℓ =
      boundaryKernelDeck f i s t hs hi ℓ ≫ scalarOnBoundary ℓ f i c := by
  apply (cancel_mono (kernel.ι (restrictBoundary f i ℓ))).mp
  simp only [Category.assoc,scalarOnBoundary,boundaryKernelDeck,kernel.lift_ι,kernel.lift_ι_assoc]
  rw [scalar_deck]

theorem half_boundary_add (h₂ : ℓ ≠ 2) :
    scalarOnBoundary ℓ f i (half ℓ h₂) + scalarOnBoundary ℓ f i (half ℓ h₂) = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (restrictBoundary f i ℓ))).mp
  simp only [Preadditive.add_comp,scalarOnBoundary,kernel.lift_ι,Category.id_comp]
  rw [← Preadditive.comp_add,scalar_half_add,Category.comp_id]

instance boundarySheafHasBiproducts (X : Scheme.{u}) :
    HasBinaryBiproducts (Sheaf (Scheme.ProEt.topology X) Ab.{u}) := by
  let : HasLimitsOfShape (Discrete WalkingPair) Ab.{u} := inferInstance
  let : HasBinaryProducts (Sheaf (Scheme.ProEt.topology X) Ab.{u}) :=
    Sheaf.instHasLimitsOfShape (K := Discrete WalkingPair) (D := Ab.{u})
  exact HasBinaryBiproducts.of_hasBinaryProducts

/-- For odd ℓ the actual boundary-vanishing integral coefficient splits
in the pro-étale sheaf category, not only after rationalization. -/
def integralBoundarySplit (h₂ : ℓ ≠ 2) (hss : s ≫ s = 𝟙 Y) :
    boundaryKernel f i ℓ ≅
      OddTwin.Prop69DeckEigensheaf.invariants (boundaryKernelDeck f i s t hs hi ℓ) ⊞
      boundarySignSheaf f i s t hs hi ℓ :=
  OddTwin.Prop69HalfDeckSplit.splitWithHalf
    (boundaryKernelDeck f i s t hs hi ℓ) (scalarOnBoundary ℓ f i (half ℓ h₂))
    (boundaryKernelDeck_sq f i s t hs hi ℓ hss) (half_boundary_add ℓ f i h₂)
    (scalar_boundary_deck ℓ f i s t hs hi _)

open OddTwin.Prop69PositiveMarkCompactification OddTwin.Prop69PositiveMarkBoundaryModel in
/-- Explicit sign summand of the literal proper compactification
when two is invertible in the integral ℓ-adic coefficients. -/
def literalProperIntegralSplit (K : Type u) [CommRing K] (h₂ : ℓ ≠ 2) :
    boundaryKernel (compactToBase K) (compactBoundaryImmersion K) ℓ ≅
      OddTwin.Prop69DeckEigensheaf.invariants
        (boundaryKernelDeck (compactToBase K) (compactBoundaryImmersion K)
          (compactDeck K) (compactBoundaryDeck K) (compactDeck_over_base K)
          (compactBoundaryDeck_commutes K) ℓ) ⊞
        signOnProperModel K ℓ :=
  integralBoundarySplit ℓ (compactToBase K) (compactBoundaryImmersion K)
    (compactDeck K) (compactBoundaryDeck K) (compactDeck_over_base K)
    (compactBoundaryDeck_commutes K) h₂ (compactDeck_square K)

end
end OddTwin.Prop69IntegralBoundarySplit
