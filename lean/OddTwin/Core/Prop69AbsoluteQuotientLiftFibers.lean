module

public import OddTwin.Core.Prop69BoundaryH1AbsolutePushout

/-!
# The actual absolute quotient lift fibers

For a short exact sequence of actual abelian sheaves, a chosen lift
identifies all lifts over that test with the kernel coefficient group.
This identification commutes with restriction. Applied to the absolute
pushout, the lifts are pro-étale locally nonempty and there the kernel
is the actual absolute discrete coefficient sheaf. This is the local
torsor structure; no representability or étale descent is assumed.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OddTwin.Prop69BoundaryH1AbsolutePushout OddTwin.Prop69ActualH1EtaleCoverCriterion
open OddTwin.Prop69EtaleProetaleBoundaryRestriction

namespace OddTwin.Prop69AbsoluteQuotientLiftFibers

noncomputable section
universe u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Generic

variable {C : Type u} [Category C] {J : GrothendieckTopology C}
variable (S : ShortComplex (Sheaf J Ab.{w}))

abbrev liftFiber {V : Cᵒᵖ} (s : S.X₃.obj.obj V) :=
  {p : S.X₂.obj.obj V // S.g.hom.app V p = s}

def fiberRestrict {V W : Cᵒᵖ} (f : V ⟶ W) {s : S.X₃.obj.obj V}
    (p : liftFiber S s) : liftFiber S (S.X₃.obj.map f s) :=
  ⟨S.X₂.obj.map f p.val, (NatTrans.naturality_apply S.g.hom f p.val).trans
    (congrArg (fun t => S.X₃.obj.map f t) p.property)⟩

def fiberTranslate {V : Cᵒᵖ} {s : S.X₃.obj.obj V} (p : liftFiber S s)
    (a : S.X₁.obj.obj V) : liftFiber S s :=
  ⟨p.val + S.f.hom.app V a, by
    change (S.g.hom.app V).hom (p.val + S.f.hom.app V a) = _
    rw [map_add]
    have hz : S.g.hom.app V (S.f.hom.app V a) = 0 :=
      congrArg (fun g : S.X₁ ⟶ S.X₃ => g.hom.app V a) S.zero
    rw [hz, add_zero]
    exact p.property⟩

theorem fiberRestrict_translate {V W : Cᵒᵖ} (f : V ⟶ W) {s : S.X₃.obj.obj V}
    (p : liftFiber S s) (a : S.X₁.obj.obj V) :
    fiberRestrict S f (fiberTranslate S p a) =
      fiberTranslate S (fiberRestrict S f p) (S.X₁.obj.map f a) := by
  apply Subtype.ext
  change (S.X₂.obj.map f).hom (p.val + S.f.hom.app V a) =
    S.X₂.obj.map f p.val + S.f.hom.app W (S.X₁.obj.map f a)
  rw [map_add]
  exact congrArg (fun t => S.X₂.obj.map f p.val + t)
    (NatTrans.naturality_apply S.f.hom f a).symm

variable [HasSheafify J Ab.{w}]

theorem fiberTranslate_bijective (hS : S.ShortExact) {V : Cᵒᵖ} {s : S.X₃.obj.obj V}
    (p : liftFiber S s) : Function.Bijective (fiberTranslate S p) := by
  let E := sheafToPresheaf J Ab.{w} ⋙ (evaluation _ _).obj V
  have h : (S.map E).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ hS.fIsKernel E)
  have him : Mono (E.map S.f) := by
    let hmono := hS.mono_f
    exact Functor.map_mono _ _
  have hi : Function.Injective (S.f.hom.app V) := (AddCommGrpCat.mono_iff_injective _).1 him
  constructor
  · intro a b hab
    apply hi
    exact add_left_cancel (congrArg Subtype.val hab)
  · intro q
    have hz : S.g.hom.app V (q.val - p.val) = 0 := by
      change (S.g.hom.app V).hom (q.val - p.val) = 0
      rw [map_sub, q.property, p.property, sub_self]
    obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).1 h (q.val - p.val) hz
    refine ⟨a, Subtype.ext ?_⟩
    change p.val + S.f.hom.app V a = q.val
    change S.f.hom.app V a = q.val - p.val at ha
    rw [ha, add_comm, sub_add_cancel]

def fiberTranslateEquiv (hS : S.ShortExact) {V : Cᵒᵖ} {s : S.X₃.obj.obj V}
    (p : liftFiber S s) : S.X₁.obj.obj V ≃ liftFiber S s :=
  Equiv.ofBijective (fiberTranslate S p) (fiberTranslate_bijective S hS p)

end Generic

section Absolute

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable (A : Type u) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

abbrev proFinal := (siteInclusion X).obj (T₀ X)

/-- The actual absolute quotient section has a pro-étale covering
sieve of lifts. The missing comparison asks for an étale covering. -/
theorem absolutePushout_proetale_local_lift
    (s : (Q₀ i A).obj.obj (op (T₀ X))) :
    Presheaf.imageSieve (absolutePushout i A).g.hom
      (U := proFinal (X := X)) s ∈ Scheme.ProEt.topology X proFinal := by
  let he : Epi (absolutePushout i A).g := (absolutePushout_shortExact i A).epi_g
  have hl := (Sheaf.isLocallySurjective_iff_epi' Ab.{u+1} (absolutePushout i A).g).2 he
  exact hl.imageSieve_mem s

/-- Choosing a lift makes its fiber an honest copy of the absolute
coefficient group of sections. -/
def absolutePushout_fiberTranslateEquiv {V : X.ProEtᵒᵖ}
    {s : (absolutePushout i A).X₃.obj.obj V} (p : liftFiber (absolutePushout i A) s) :
    (absolutePushout i A).X₁.obj.obj V ≃ liftFiber (absolutePushout i A) s :=
  fiberTranslateEquiv _ (absolutePushout_shortExact i A) p

end Absolute
end
end OddTwin.Prop69AbsoluteQuotientLiftFibers
