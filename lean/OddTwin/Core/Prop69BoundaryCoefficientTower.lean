module

public import OddTwin.Core.Prop69BoundaryFiniteSignSystem

/-! Transition maps for the actual finite coefficient sections and boundary
kernel systems. No derived inverse-limit comparison is assumed here. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69IntegralEllAdicSign OddTwin.Prop69BoundaryDeckKernel
open OddTwin.Prop69BoundaryFiniteSignSystem

namespace OddTwin.Prop69BoundaryCoefficientTower

noncomputable section
universe u

section GenericContinuous

variable {A B C : Type}
variable [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
variable [TopologicalSpace B] [AddCommGroup B] [IsTopologicalAddGroup B]
variable [TopologicalSpace C] [AddCommGroup C] [IsTopologicalAddGroup C]
variable {X Y : Scheme.{u}} (f : Y ⟶ X)

theorem coefficientMap_comp (g : A →+ B) (hg : Continuous g)
    (k : B →+ C) (hk : Continuous k) :
    coefficientMap f g hg ≫ coefficientMap f k hk =
      coefficientMap f (k.comp g) (hk.comp hg) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  rfl

theorem coefficientMap_congr (g k : A →+ B) (hg : Continuous g) (hk : Continuous k)
    (h : g = k) : coefficientMap f g hg = coefficientMap f k hk := by
  subst k
  rfl

end GenericContinuous

variable (ℓ : ℕ) [Fact ℓ.Prime]
local instance (n : ℕ) : TopologicalSpace (ZMod (ℓ ^ n)) := ⊥
local instance (n : ℕ) : DiscreteTopology (ZMod (ℓ ^ n)) := ⟨rfl⟩
local instance (n : ℕ) : IsTopologicalAddGroup (ZMod (ℓ ^ n)) := inferInstance

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)

def modLevelHom {m n : ℕ} (h : m ≤ n) : ZMod (ℓ ^ n) →+* ZMod (ℓ ^ m) :=
  ZMod.castHom (pow_dvd_pow ℓ h) _

def transitionSections {m n : ℕ} (h : m ≤ n) : finiteSections ℓ n f ⟶ finiteSections ℓ m f :=
  coefficientMap f (modLevelHom ℓ h).toAddMonoidHom continuous_of_discreteTopology

set_option backward.isDefEq.respectTransparency false in
theorem section_reduction_comp {m n : ℕ} (h : m ≤ n) :
    reductionOnSections ℓ n f ≫ transitionSections ℓ f h = reductionOnSections ℓ m f := by
  unfold reductionOnSections transitionSections
  rw [coefficientMap_comp]
  apply coefficientMap_congr
  exact congrArg RingHom.toAddMonoidHom (PadicInt.zmod_cast_comp_toZModPow m n h)

set_option backward.isDefEq.respectTransparency false in
omit [Fact ℓ.Prime] in
theorem transitionSections_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    transitionSections ℓ f h' ≫ transitionSections ℓ f h =
      transitionSections ℓ f (h.trans h') := by
  unfold transitionSections
  rw [coefficientMap_comp]
  apply coefficientMap_congr
  exact congrArg RingHom.toAddMonoidHom (ZMod.castHom_comp (pow_dvd_pow ℓ h) (pow_dvd_pow ℓ h'))

omit [Fact ℓ.Prime] in
theorem transitionSections_restrict {m n : ℕ} (h : m ≤ n) :
    finiteRestriction ℓ n f i ≫ transitionSections ℓ (i ≫ f) h =
      transitionSections ℓ f h ≫ finiteRestriction ℓ m f i :=
  coefficientMap_restrict f i _ _

def transitionBoundaryKernel {m n : ℕ} (h : m ≤ n) :
    kernel (finiteRestriction ℓ n f i) ⟶ kernel (finiteRestriction ℓ m f i) :=
  kernel.map _ _ (transitionSections ℓ f h) (transitionSections ℓ (i ≫ f) h)
    (transitionSections_restrict ℓ f i h)

theorem boundary_reduction_comp {m n : ℕ} (h : m ≤ n) :
    reductionOnBoundaryKernel ℓ n f i ≫ transitionBoundaryKernel ℓ f i h =
      reductionOnBoundaryKernel ℓ m f i := by
  apply (cancel_mono (kernel.ι (finiteRestriction ℓ m f i))).mp
  simp only [Category.assoc,reductionOnBoundaryKernel,transitionBoundaryKernel,
    kernel.lift_ι,kernel.lift_ι_assoc]
  rw [section_reduction_comp ℓ f h]

variable (s : Y ⟶ Y) (hs : s ≫ f = f) (t : Z ⟶ Z) (ht : t ≫ i = i ≫ s)

omit [Fact ℓ.Prime] in
theorem transitionSections_deck {m n : ℕ} (h : m ≤ n) :
    finiteDeck ℓ n f s hs ≫ transitionSections ℓ f h =
      transitionSections ℓ f h ≫ finiteDeck ℓ m f s hs :=
  coefficientMap_action f _ _ s hs

omit [Fact ℓ.Prime] in
theorem transitionBoundaryKernel_deck {m n : ℕ} (h : m ≤ n) :
    finiteBoundaryDeck ℓ n f i s hs t ht ≫ transitionBoundaryKernel ℓ f i h =
      transitionBoundaryKernel ℓ f i h ≫ finiteBoundaryDeck ℓ m f i s hs t ht := by
  apply (cancel_mono (kernel.ι (finiteRestriction ℓ m f i))).mp
  simp only [Category.assoc,finiteBoundaryDeck,transitionBoundaryKernel,
    kernel.lift_ι,kernel.lift_ι_assoc]
  rw [transitionSections_deck ℓ f s hs h]

include t ht in
def transitionBoundarySign {m n : ℕ} (h : m ≤ n) :
    finiteBoundarySign ℓ n f i s hs t ht ⟶ finiteBoundarySign ℓ m f i s hs t ht :=
  kernel.map _ _ (transitionBoundaryKernel ℓ f i h) (transitionBoundaryKernel ℓ f i h) (by
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.id_comp,Category.comp_id]
    rw [transitionBoundaryKernel_deck ℓ f i s hs t ht h])

set_option backward.isDefEq.respectTransparency false in

include t ht in
theorem sign_reduction_comp {m n : ℕ} (h : m ≤ n) :
    reductionOnBoundarySign ℓ n f i s hs t ht ≫ transitionBoundarySign ℓ f i s hs t ht h =
      reductionOnBoundarySign ℓ m f i s hs t ht := by
  dsimp only [boundarySignSheaf, finiteBoundarySign]
  apply (cancel_mono (kernel.ι (finiteBoundaryDeck ℓ m f i s hs t ht + 𝟙 _))).mp
  simp only [Category.assoc,reductionOnBoundarySign,transitionBoundarySign,kernel.map,
    kernel.lift_ι,kernel.lift_ι_assoc]
  rw [boundary_reduction_comp ℓ f i h]

end
end OddTwin.Prop69BoundaryCoefficientTower
