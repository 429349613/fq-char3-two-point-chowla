module
public import OddTwin.Core.Prop69BoundaryCanonicalDegreeZero

/-! Naturality of the actual comparison with maps and connecting arrows. -/
@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian
open OddTwin.Prop69BoundaryCohomologyComparisonMap OddTwin.Prop69BoundaryCanonicalDegreeZero

namespace OddTwin.Prop69BoundaryComparisonNaturality

noncomputable section
universe u
variable {X : Scheme.{u}}
variable {F₀ F₁ : Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1}}
variable {G₀ G₁ : Sheaf (Scheme.ProEt.topology X) Ab.{u+1}}

theorem comparison_natural_from_adjoint
    (f : F₀ ⟶ F₁) (g : G₀ ⟶ G₁)
    (a₀ : (inverseAb X).obj F₀ ⟶ G₀) (a₁ : (inverseAb X).obj F₁ ⟶ G₁)
    (h : (inverseAb X).map f ≫ a₁ = a₀ ≫ g) (n : ℕ) (e : F₀.H n) :
    cohomologyComparisonFromAdjoint a₁ n (Sheaf.H.map f n e) =
      Sheaf.H.map g n (cohomologyComparisonFromAdjoint a₀ n e) := by
  let k := Ext.mk₀ (inverseConstantUnitIso X).inv
  change (k.comp ((inverseAb X).mapExtAddHom _ _ n
      (e.comp (Ext.mk₀ f) (add_zero n))) (zero_add n)).comp (Ext.mk₀ a₁) (add_zero n) =
    ((k.comp ((inverseAb X).mapExtAddHom _ _ n e) (zero_add n)).comp
      (Ext.mk₀ a₀) (add_zero n)).comp (Ext.mk₀ g) (add_zero n)
  simp only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]

theorem comparison_natural (f : F₀ ⟶ F₁) (g : G₀ ⟶ G₁)
    (a₀ : F₀ ⟶ (directAb X).obj G₀) (a₁ : F₁ ⟶ (directAb X).obj G₁)
    (h : f ≫ a₁ = a₀ ≫ (directAb X).map g) (n : ℕ) (e : F₀.H n) :
    cohomologyComparison a₁ n (Sheaf.H.map f n e) =
      Sheaf.H.map g n (cohomologyComparison a₀ n e) := by
  apply comparison_natural_from_adjoint
  apply ((inverseAbAdj X).homEquiv _ _).injective
  rwa [(inverseAbAdj X).homEquiv_naturality_left, (inverseAbAdj X).homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable {S : ShortComplex (Sheaf (Scheme.smallEtaleTopology X) Ab.{u+1})}
variable {T : ShortComplex (Sheaf (Scheme.ProEt.topology X) Ab.{u+1})}

theorem comparison_connecting (hS : S.ShortExact) (hT : T.ShortExact)
    (a : S.map (inverseAb X) ⟶ T) (n : ℕ) (e : S.X₃.H n) :
    cohomologyComparisonFromAdjoint a.τ₁ (n+1) (e.comp hS.extClass rfl) =
      (cohomologyComparisonFromAdjoint a.τ₃ n e).comp hT.extClass rfl := by
  have hp := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact (inverseAb X)) hT a
  let k := Ext.mk₀ (inverseConstantUnitIso X).inv
  change (k.comp ((inverseAb X).mapExtAddHom _ _ (n+1)
      (e.comp hS.extClass rfl)) (zero_add (n+1))).comp (Ext.mk₀ a.τ₁) (add_zero (n+1)) =
    ((k.comp ((inverseAb X).mapExtAddHom _ _ n e) (zero_add n)).comp
      (Ext.mk₀ a.τ₃) (add_zero n)).comp hT.extClass rfl
  simp only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  rw [← Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)]
  rw [Ext.comp_assoc_of_third_deg_zero, hp, Ext.comp_assoc_of_second_deg_zero]

end
end OddTwin.Prop69BoundaryComparisonNaturality
