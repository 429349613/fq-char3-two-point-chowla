module

public import OddTwin.Core.Prop69BoundaryScalarFrobenius

/-! The actual tower of finite-level boundary-sign coefficients and its
coefficient reduction maps from the integral sign sheaf. This does not
assert commutation of derived cohomology with inverse limits. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OddTwin.Prop69IntegralEllAdicSign OddTwin.Prop69BoundaryDeckKernel
open OddTwin.Prop69FiniteLevelBoundary

namespace OddTwin.Prop69BoundaryFiniteSignSystem

noncomputable section
universe u

section Generic

variable {A B : Type} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
variable [TopologicalSpace B] [AddCommGroup B] [IsTopologicalAddGroup B]

def coefficientPresheafMap (g : A →+ B) (hg : Continuous g) :
    (continuousMapPresheafAb A : Scheme.{u}ᵒᵖ ⥤ Ab.{u}) ⟶ continuousMapPresheafAb B where
  app U := AddCommGrpCat.ofHom
    { toFun a := ⟨g ∘ a,hg.comp a.continuous⟩
      map_zero' := by ext x; exact g.map_zero
      map_add' := by intro a b; ext x; exact g.map_add _ _ }
  naturality := by
    intro U V f
    rfl

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)

def coefficientSections (A : Type) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] :
    Sheaf (Scheme.ProEt.topology X) Ab.{u} :=
  let := proCoverTest_continuous f
  ((proCoverTest f).sheafPushforwardContinuous _ _ _).obj
    ⟨continuousMapPresheafAb A,.of_le Scheme.proetaleTopology_le_fpqcTopology
      (isSheaf_fpqcTopology_continuousMapPresheafAb A)⟩

def coefficientMap (g : A →+ B) (hg : Continuous g) :
    coefficientSections f A ⟶ coefficientSections f B :=
  ⟨Functor.whiskerLeft (proCoverTest f).op (coefficientPresheafMap g hg)⟩

def boundaryRestriction :
    coefficientSections f A ⟶ coefficientSections (i ≫ f) A :=
  ⟨Functor.whiskerRight (NatTrans.op (boundaryTest f i)) (continuousMapPresheafAb A)⟩

def coefficientAction (s : Y ⟶ Y) (hs : s ≫ f = f) :
    coefficientSections f A ⟶ coefficientSections f A :=
  ⟨Functor.whiskerRight (NatTrans.op (proTestEndo f s hs)) (continuousMapPresheafAb A)⟩

theorem coefficientMap_restrict (g : A →+ B) (hg : Continuous g) :
    boundaryRestriction (A := A) f i ≫ coefficientMap (i ≫ f) g hg =
      coefficientMap f g hg ≫ boundaryRestriction (A := B) f i := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  exact (coefficientPresheafMap g hg).naturality ((boundaryTest f i).app U.unop).op

theorem coefficientMap_action (g : A →+ B) (hg : Continuous g) (s : Y ⟶ Y) (hs : s ≫ f = f) :
    coefficientAction (A := A) f s hs ≫ coefficientMap f g hg =
      coefficientMap f g hg ≫ coefficientAction (A := B) f s hs := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  exact (coefficientPresheafMap g hg).naturality ((proTestEndo f s hs).app U.unop).op

end Generic

section Finite

variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
local instance : TopologicalSpace (ZMod (ℓ ^ n)) := ⊥
local instance : DiscreteTopology (ZMod (ℓ ^ n)) := ⟨rfl⟩
local instance : IsTopologicalAddGroup (ZMod (ℓ ^ n)) :=
  inferInstance

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (i : Z ⟶ Y)
variable (s : Y ⟶ Y) (hs : s ≫ f = f)

/-- Actual finite-valued pro-étale coefficient sections at level n. -/
abbrev finiteSections := coefficientSections f (ZMod (ℓ ^ n))

def reductionOnSections : integralDeckSections f ℓ ⟶ finiteSections ℓ n f :=
  coefficientMap f (PadicInt.toZModPow n).toAddMonoidHom (continuous_reduction ℓ n)

def finiteRestriction : finiteSections ℓ n f ⟶ finiteSections ℓ n (i ≫ f) :=
  boundaryRestriction f i

def finiteDeck : finiteSections ℓ n f ⟶ finiteSections ℓ n f :=
  coefficientAction f s hs

theorem reduction_restriction :
    restrictBoundary f i ℓ ≫ reductionOnSections ℓ n (i ≫ f) =
      reductionOnSections ℓ n f ≫ finiteRestriction ℓ n f i :=
  coefficientMap_restrict f i _ _

theorem reduction_deck :
    integralDeckOnSheaf f s hs ℓ ≫ reductionOnSections ℓ n f =
      reductionOnSections ℓ n f ≫ finiteDeck ℓ n f s hs :=
  coefficientMap_action f _ _ s hs

variable (t : Z ⟶ Z) (ht : t ≫ i = i ≫ s)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
omit [Fact ℓ.Prime] in
theorem finiteDeck_restriction :
    finiteDeck ℓ n f s hs ≫ finiteRestriction ℓ n f i =
      finiteRestriction ℓ n f i ≫ finiteDeck ℓ n (i ≫ f) t (boundaryDeck_comp f i s t hs ht) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let P := continuousMapPresheafAb (ZMod (ℓ ^ n))
  change P.map ((proTestEndo f s hs).app U.unop).op ≫
      P.map ((boundaryTest f i).app U.unop).op =
    P.map ((boundaryTest f i).app U.unop).op ≫
      P.map ((proTestEndo (i ≫ f) t (boundaryDeck_comp f i s t hs ht)).app U.unop).op
  rw [← P.map_comp,← P.map_comp,← op_comp,← op_comp]
  exact congrArg (fun m => P.map m.op) (NatTrans.congr_app
    (boundaryTest_deck_commutes f i s t hs ht).symm U.unop)

include t ht in
def finiteBoundaryDeck : kernel (finiteRestriction ℓ n f i) ⟶ kernel (finiteRestriction ℓ n f i) :=
  kernel.lift _ (kernel.ι _ ≫ finiteDeck ℓ n f s hs) (by
    rw [Category.assoc,finiteDeck_restriction ℓ n f i s hs t ht,← Category.assoc,kernel.condition,zero_comp])

def reductionOnBoundaryKernel :
    boundaryKernel f i ℓ ⟶ kernel (finiteRestriction ℓ n f i) :=
  kernel.map _ _ (reductionOnSections ℓ n f) (reductionOnSections ℓ n (i ≫ f))
    (reduction_restriction ℓ n f i)

theorem reduction_boundaryDeck :
    boundaryKernelDeck f i s t hs ht ℓ ≫ reductionOnBoundaryKernel ℓ n f i =
      reductionOnBoundaryKernel ℓ n f i ≫ finiteBoundaryDeck ℓ n f i s hs t ht := by
  apply (cancel_mono (kernel.ι (finiteRestriction ℓ n f i))).mp
  simp only [Category.assoc,reductionOnBoundaryKernel,boundaryKernelDeck,finiteBoundaryDeck,
    kernel.lift_ι,kernel.lift_ι_assoc]
  rw [reduction_deck ℓ n f s hs]

include t ht in
def finiteBoundarySign :=
  kernel (finiteBoundaryDeck ℓ n f i s hs t ht + 𝟙 _)

include t ht in
def reductionOnBoundarySign :
    boundarySignSheaf f i s t hs ht ℓ ⟶ finiteBoundarySign ℓ n f i s hs t ht :=
  kernel.map _ _ (reductionOnBoundaryKernel ℓ n f i) (reductionOnBoundaryKernel ℓ n f i) (by
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.id_comp,Category.comp_id]
    rw [reduction_boundaryDeck ℓ n f i s hs t ht])

end Finite
end
end OddTwin.Prop69BoundaryFiniteSignSystem
