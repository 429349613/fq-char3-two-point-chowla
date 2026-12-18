module

public import OddTwin.Core.Prop69DeckSheaf
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.Module

/-! Canonical invariant and sign summands of the actual deck-sections
sheaf, split by the two projectors (1±s)/2. -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open OddTwin.Prop69DeckSheaf OddTwin.Prop69PositiveMarkEtaleSite

namespace OddTwin.Prop69DeckEigensheaf

noncomputable section

section LinearCategory

variable {C : Type*} [Category C] [Preadditive C] [HasKernels C]
variable {M : C} (s : M ⟶ M)

abbrev invariants := kernel (s - 𝟙 M)

abbrev antiInvariants := kernel (s + 𝟙 M)

theorem invariant_ι_comp : kernel.ι (s - 𝟙 M) ≫ s = kernel.ι (s - 𝟙 M) := by
  have h := kernel.condition (s - 𝟙 M)
  rwa [Preadditive.comp_sub,Category.comp_id,sub_eq_zero] at h

theorem antiInvariant_ι_comp : kernel.ι (s + 𝟙 M) ≫ s = -kernel.ι (s + 𝟙 M) := by
  have h := kernel.condition (s + 𝟙 M)
  rw [Preadditive.comp_add,Category.comp_id] at h
  exact eq_neg_of_add_eq_zero_left h

variable [Linear ℚ C]

variable (hs : s ≫ s = 𝟙 M)

def invariantProject : M ⟶ invariants s :=
  kernel.lift _ ((1 / 2 : ℚ) • (𝟙 M + s)) (by
    simp only [Linear.smul_comp,Preadditive.add_comp,Preadditive.comp_sub,Category.id_comp,
      Category.comp_id,hs]
    module)

def antiInvariantProject : M ⟶ antiInvariants s :=
  kernel.lift _ ((1 / 2 : ℚ) • (𝟙 M - s)) (by
    simp only [Linear.smul_comp,Preadditive.sub_comp,Preadditive.comp_add,Category.id_comp,
      Category.comp_id,hs]
    module)

@[simp] theorem invariantProject_ι :
    invariantProject s hs ≫ kernel.ι (s - 𝟙 M) = (1 / 2 : ℚ) • (𝟙 M + s) := kernel.lift_ι _ _ _

@[simp] theorem antiInvariantProject_ι :
    antiInvariantProject s hs ≫ kernel.ι (s + 𝟙 M) = (1 / 2 : ℚ) • (𝟙 M - s) := kernel.lift_ι _ _ _

@[simp] theorem inv_ι_project : kernel.ι (s - 𝟙 M) ≫ invariantProject s hs = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (s - 𝟙 M))).mp
  simp only [Category.assoc,invariantProject_ι,Linear.comp_smul,Preadditive.comp_add,Category.comp_id,
    invariant_ι_comp,Category.id_comp]
  module

@[simp] theorem anti_ι_project :
    kernel.ι (s + 𝟙 M) ≫ antiInvariantProject s hs = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (s + 𝟙 M))).mp
  simp only [Category.assoc,antiInvariantProject_ι,Linear.comp_smul,Preadditive.comp_sub,Category.comp_id,
    antiInvariant_ι_comp,Category.id_comp]
  module

@[simp] theorem inv_ι_antiProject :
    kernel.ι (s - 𝟙 M) ≫ antiInvariantProject s hs = 0 := by
  apply (cancel_mono (kernel.ι (s + 𝟙 M))).mp
  simp [Category.assoc,Preadditive.comp_sub,invariant_ι_comp]

@[simp] theorem anti_ι_invProject :
    kernel.ι (s + 𝟙 M) ≫ invariantProject s hs = 0 := by
  apply (cancel_mono (kernel.ι (s - 𝟙 M))).mp
  simp [Category.assoc,Preadditive.comp_add,antiInvariant_ι_comp]

variable [HasBinaryBiproducts C]

/-- Explicit checked decomposition, with no use of a cohomological
semisimplicity or an Euler characteristic assertion. -/
def deckSplit : M ≅ invariants s ⊞ antiInvariants s where
  hom := biprod.lift (invariantProject s hs) (antiInvariantProject s hs)
  inv := biprod.desc (kernel.ι (s - 𝟙 M)) (kernel.ι (s + 𝟙 M))
  hom_inv_id := by
    simp only [biprod.lift_desc,invariantProject_ι,antiInvariantProject_ι]
    module
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

end LinearCategory

universe u
abbrev ActualSheafCat (K : Type u) [CommRing K] :=
  Sheaf (Scheme.smallEtaleTopology (BaseScheme K)) (ModuleCat.{u} ℚ)

instance actualHasBinaryBiproducts (K : Type u) [CommRing K] :
    HasBinaryBiproducts (ActualSheafCat K) := by
  let : HasLimitsOfShape (Discrete WalkingPair) (ModuleCat.{u} ℚ) := ModuleCat.hasLimitsOfShape
  let : HasBinaryProducts (ActualSheafCat K) :=
    Sheaf.instHasLimitsOfShape (K := Discrete WalkingPair) (D := ModuleCat.{u} ℚ)
  exact HasBinaryBiproducts.of_hasBinaryProducts (C := ActualSheafCat K)

abbrev actualInvariantSheaf (K : Type u) [CommRing K] :=
  invariants (actualDeckOnSheaf K)

abbrev actualSignSheaf (K : Type u) [CommRing K] :=
  antiInvariants (actualDeckOnSheaf K)

/-- Actual decomposition in the small étale sheaf category. The sign
summand is the kernel of deck+identity on the literal section sheaf. -/
def actualSheaf_decomposition (K : Type u) [CommRing K] :
    actualDeckSections K ≅ actualInvariantSheaf K ⊞ actualSignSheaf K :=
  deckSplit (C := ActualSheafCat K) (actualDeckOnSheaf K) (actualDeckOnSheaf_sq K)

theorem actualSignSheaf_ι (K : Type u) [CommRing K] :
    kernel.ι (actualDeckOnSheaf K + 𝟙 _) ≫ actualDeckOnSheaf K =
      -kernel.ι (actualDeckOnSheaf K + 𝟙 _) :=
  antiInvariant_ι_comp (actualDeckOnSheaf K)

end

end OddTwin.Prop69DeckEigensheaf
