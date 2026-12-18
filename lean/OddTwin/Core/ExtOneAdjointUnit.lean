module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.CategoryTheory.Abelian.Exact

/-! An exact left adjoint detects degree-one classes whose kernel object
has invertible adjunction unit. The right adjoint need not be exact. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OddTwin.ExtOneAdjointUnit

universe w w'
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]

theorem extClass_zero_iff_retraction {S : ShortComplex C} (h : S.ShortExact) :
    h.extClass = 0 ↔ ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 _ := by
  constructor
  · intro hz
    obtain ⟨r,hr⟩ := Ext.contravariant_sequence_exact₁ h S.X₁
      (Ext.mk₀ (𝟙 S.X₁)) (n₀ := 0) (n₁ := 1) rfl (by simp [hz])
    refine ⟨Ext.addEquiv₀ r, ?_⟩
    obtain ⟨t,rfl⟩ := Ext.addEquiv₀.symm.surjective r
    rw [Ext.addEquiv₀.apply_symm_apply]; exact Ext.addEquiv₀.symm.injective (by simpa [Ext.mk₀_comp_mk₀] using hr)
  · rintro ⟨r,hr⟩
    have hcomp : (Ext.mk₀ S.f).comp (Ext.mk₀ r) (zero_add 0) = Ext.mk₀ (𝟙 _) := by
      rw [Ext.mk₀_comp_mk₀, hr]
    calc
      h.extClass = h.extClass.comp (Ext.mk₀ (𝟙 _)) (add_zero 1) := by simp
      _ = 0 := by rw [← hcomp]; exact h.extClass_comp_assoc (Ext.mk₀ r)

theorem mapExtClass_zero_reflects {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {S : ShortComplex C} (h : S.ShortExact) [IsIso (a.unit.app S.X₁)]
    (hz : h.extClass.mapExactFunctor L = 0) : h.extClass = 0 := by
  rw [Ext.mapExactFunctor_extClass] at hz
  obtain ⟨r,hr⟩ := (extClass_zero_iff_retraction (h.map_of_exact L)).mp hz
  apply (extClass_zero_iff_retraction h).mpr
  refine ⟨a.homEquiv _ _ r ≫ inv (a.unit.app S.X₁), ?_⟩
  change L.map S.f ≫ r = 𝟙 _ at hr
  rw [← Category.assoc, ← a.homEquiv_naturality_left, hr]
  simp [Adjunction.homEquiv_unit]

theorem extOne_represented [EnoughInjectives C] {X Y : C} (e : Ext X Y 1) :
    ∃ (S : ShortComplex C) (h : S.ShortExact) (s : S.X₁ = Y) (t : S.X₃ = X),
      e = ((Ext.mk₀ (eqToHom t.symm)).comp h.extClass (zero_add 1)).comp
        (Ext.mk₀ (eqToHom s)) (add_zero 1) := by
  let I : InjectivePresentation Y := Classical.arbitrary _
  let S := ShortComplex.mk I.f (cokernel.π I.f) (cokernel.condition I.f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have hI : Injective S.X₂ := I.injective
  let := Ext.subsingleton_of_injective (X := X) (I := S.X₂) (n := 0)
  obtain ⟨g,hg⟩ := Ext.covariant_sequence_exact₁ X hS e (Subsingleton.elim _ _) (n₀ := 0) rfl
  obtain ⟨f,rfl⟩ := Ext.addEquiv₀.symm.surjective g
  let P := S.pull f
  have hP := hS.pull f
  let p : P ⟶ S := {
    τ₁ := 𝟙 _
    τ₂ := pullback.snd _ _
    τ₃ := f
    comm₁₂ := by simp [P]
    comm₂₃ := by exact (pullback.condition : pullback.fst f S.g ≫ f = _).symm }
  refine ⟨P,hP,rfl,rfl,?_⟩
  have hn := ShortComplex.ShortExact.extClass_naturality hP hS p
  change hP.extClass.comp (Ext.mk₀ (𝟙 _)) (add_zero 1) =
    (Ext.mk₀ f).comp hS.extClass (zero_add 1) at hn
  simpa using hg.symm.trans (by simpa using hn.symm)

theorem mapExtOne_injective_of_isIso_unit [EnoughInjectives C] {L : C ⥤ D} {R : D ⥤ C}
    (a : L ⊣ R) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (X Y : C) [IsIso (a.unit.app Y)] :
    Function.Injective (L.mapExtAddHom X Y 1) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro e he
  obtain ⟨S, hS, hs, ht, heq⟩ := extOne_represented e
  subst Y X
  have heq' : e = hS.extClass := by simpa using heq
  rw [heq'] at he ⊢
  exact mapExtClass_zero_reflects a hS (by
    simpa only [AddMonoidHom.mem_ker, Functor.mapExtAddHom_apply] using he)

end OddTwin.ExtOneAdjointUnit
