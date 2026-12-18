module

public import OddTwin.Core.Prop69BoundaryCoefficientTower

/-! Compatible continuous maps into the true finite coefficient rings assemble
uniquely to a continuous map into the integral coefficient ring. -/

@[expose] public section

open Filter OddTwin.Prop69BoundaryCoefficientTower

namespace OddTwin.Prop69ContinuousPadicAssembly

noncomputable section

variable (ℓ : ℕ) [Fact ℓ.Prime]

def compatibleResidues : Subring (∀ n : ℕ, ZMod (ℓ ^ n)) where
  carrier := {x | ∀ m n (h : m ≤ n), modLevelHom ℓ h (x n) = x m}
  one_mem' := by intro m n h; exact map_one _
  mul_mem' := by
    intro a b ha hb m n h
    change modLevelHom ℓ h (a n * b n) = a m * b m
    rw [map_mul, ha m n h, hb m n h]
  zero_mem' := by intro m n h; exact map_zero _
  add_mem' := by
    intro a b ha hb m n h
    change modLevelHom ℓ h (a n + b n) = a m + b m
    rw [map_add, ha m n h, hb m n h]
  neg_mem' := by
    intro a ha m n h
    change modLevelHom ℓ h (-a n) = -a m
    rw [map_neg, ha m n h]

def residueProjection (n : ℕ) : compatibleResidues ℓ →+* ZMod (ℓ ^ n) where
  toFun a := a.1 n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fact ℓ.Prime] in
theorem residueProjection_comp (m n : ℕ) (h : m ≤ n) :
    (modLevelHom ℓ h).comp (residueProjection ℓ n) = residueProjection ℓ m := by
  ext a : 1
  exact a.2 m n h

def assembleResidues : compatibleResidues ℓ →+* ℤ_[ℓ] :=
  PadicInt.lift (residueProjection_comp ℓ)

theorem assembleResidues_spec (a : compatibleResidues ℓ) (n : ℕ) :
    PadicInt.toZModPow n (assembleResidues ℓ a) = a.1 n :=
  DFunLike.congr_fun (PadicInt.lift_spec (residueProjection_comp ℓ) n) a

local instance (n : ℕ) : TopologicalSpace (ZMod (ℓ ^ n)) := ⊥
local instance (n : ℕ) : DiscreteTopology (ZMod (ℓ ^ n)) := ⟨rfl⟩

variable {D : Type*} [TopologicalSpace D]
variable (a : ∀ n : ℕ, C(D, ZMod (ℓ ^ n)))
variable (ha : ∀ m n (h : m ≤ n) x, modLevelHom ℓ h (a n x) = a m x)

include ha in
theorem continuous_assembled :
    Continuous (fun x => assembleResidues ℓ ⟨fun n => a n x, fun m n h => ha m n h x⟩) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  have hf : {y | a n y = a n x} ∈ nhds x := by
    exact ((isOpen_discrete ({a n x} : Set (ZMod (ℓ ^ n)))).preimage (a n).continuous).mem_nhds rfl
  filter_upwards [hf] with y hy
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero, assembleResidues_spec, assembleResidues_spec]
  exact hy

include ha in
def assembleContinuous : C(D, ℤ_[ℓ]) :=
  ⟨_, continuous_assembled ℓ a ha⟩

include ha in
theorem assembleContinuous_spec (x : D) (n : ℕ) :
    PadicInt.toZModPow n (assembleContinuous ℓ a ha x) = a n x :=
  assembleResidues_spec ℓ _ n

theorem continuous_eq_of_residues (f g : C(D, ℤ_[ℓ]))
    (h : ∀ n x, PadicInt.toZModPow n (f x) = PadicInt.toZModPow n (g x)) : f = g := by
  apply ContinuousMap.ext
  intro x
  exact PadicInt.ext_of_toZModPow.mp (fun n => h n x)

end
end OddTwin.Prop69ContinuousPadicAssembly
