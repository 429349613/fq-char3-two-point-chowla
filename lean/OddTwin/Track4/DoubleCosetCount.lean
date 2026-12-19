module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End

@[expose] public section

namespace OddTwin.Track4

variable {G : Type*} [Group G]

/-- The left factor subgroup that leaves the right coset g·J fixed. -/
def doubleCosetStab (J : Subgroup G) (g : G) : Subgroup J :=
  J.comap ((MulAut.conj g⁻¹).toMonoidHom.comp J.subtype)

theorem mem_doubleCosetStab {J : Subgroup G} {g : G} {j : J} :
    j ∈ doubleCosetStab J g ↔ g⁻¹ * j.val * g ∈ J := by
  change (MulAut.conj g⁻¹) j.val ∈ J ↔ _
  simp

/-- The right cosets sitting in JgJ, parametrized by their left multiplier. -/
def rightCosetsOfDouble (J : Subgroup G) (g : G) : Set (G ⧸ J) :=
  Set.range fun j : J => ((j.val * g : G) : G ⧸ J)

def quotientDoubleMap (J : Subgroup G) (g : G) :
    (J ⧸ doubleCosetStab J g) → rightCosetsOfDouble J g :=
  Quotient.lift (fun j : J => ⟨((j.val*g : G) : G ⧸ J), j, rfl⟩) (by
    intro a b h
    have hh := QuotientGroup.leftRel_apply.mp h
    apply Subtype.ext
    apply QuotientGroup.eq.mpr
    have hmem := mem_doubleCosetStab.mp hh
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc] using hmem)

/-- The quotient by the conjugate intersection counts the right cosets of
the double coset, in any group, independently of Haar normalization. -/
noncomputable def quotientDoubleEquiv (J : Subgroup G) (g : G) :
    (J ⧸ doubleCosetStab J g) ≃ rightCosetsOfDouble J g := by
  refine Equiv.ofBijective (quotientDoubleMap J g) ⟨?_, ?_⟩
  · intro a b hab
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        have hq : ((a.val*g : G) : G ⧸ J) = b.val*g := congrArg Subtype.val hab
        apply QuotientGroup.eq.mpr
        apply mem_doubleCosetStab.mpr
        have hq' := QuotientGroup.eq.mp hq
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc] using hq'
  · rintro ⟨_,j,rfl⟩
    exact ⟨QuotientGroup.mk j, rfl⟩

end OddTwin.Track4

#print axioms OddTwin.Track4.quotientDoubleEquiv
