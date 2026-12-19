module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

open scoped MatrixGroups

namespace OddTwin.Track4

variable {R S : Type*} [CommRing R] [CommRing S]

private def upper (x : R) : SL(2,R) :=
  ⟨!![1,x;0,1], by rw [Matrix.det_fin_two_of]; ring⟩

private def lower (x : R) : SL(2,R) :=
  ⟨!![1,0;x,1], by rw [Matrix.det_fin_two_of]; ring⟩

private theorem map_upper (f : R →+* S) (u : R) :
    Matrix.SpecialLinearGroup.map f (upper u) = upper (f u) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.SpecialLinearGroup.map, Matrix.map_apply]

private theorem map_lower (f : R →+* S) (u : R) :
    Matrix.SpecialLinearGroup.map f (lower u) = lower (f u) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, Matrix.SpecialLinearGroup.map, Matrix.map_apply]

private theorem diagonal_cell (u v : S) (huv : u*v = 1) :
    ((upper u * lower (-v) * upper u * upper (-1) * lower 1 * upper (-1) : SL(2,S))
      : Matrix (Fin 2) (Fin 2) S) = !![u,0;0,v] := by
  have hvu : v*u = 1 := by simpa [mul_comm] using huv
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two,
      huv, hvu]

/-- Elementary lifting through a surjective ring map into any target with
the indicated rank-one condition. The inverse of a target unit need not
lift to a unit of the source ring: the diagonal matrix itself is a product
of elementary lifts. -/
theorem sl2_lift (f : R →+* S) (hf : Function.Surjective f)
    (pivot : ∀ a c : S, IsCoprime a c → ∃ t, IsUnit (a+t*c)) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) := by
  intro M
  let A : Matrix (Fin 2) (Fin 2) S := M.val
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have had : a*d-b*c = 1 := by
    have hdet : A.det = 1 := M.property
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  have hcop : IsCoprime a c := ⟨d,-b,by linear_combination had⟩
  obtain ⟨t,ht⟩ := pivot a c hcop
  let u := a+t*c
  let w := b+t*d
  let v : S := ↑(ht.unit⁻¹)
  have huv : u*v = 1 := by
    calc
      u*v = (ht.unit : S)*v := congrArg (fun z => z*v) ht.unit_spec.symm
      _ = 1 := by change (↑ht.unit : S)*(↑(ht.unit⁻¹) : S) = 1; simp
  let diag := upper u * lower (-v) * upper u * upper (-1) * lower 1 * upper (-1)
  have hdiag : (diag : Matrix (Fin 2) (Fin 2) S) = !![u,0;0,v] := diagonal_cell u v huv
  have hfact : M = upper (-t) * lower (c*v) * diag * upper (v*w) := by
    apply Subtype.ext
    change A = ((upper (-t) * lower (c*v) * diag * upper (v*w) : SL(2,S)) :
      Matrix (Fin 2) (Fin 2) S)
    simp only [Matrix.SpecialLinearGroup.coe_mul, hdiag]
    have hdet : u*d-w*c=1 := by dsimp [u,w]; linear_combination had
    have hbottom : d=c*v*w+v := by
      calc
        d = (u*v)*d := by rw [huv, one_mul]
        _ = v*(u*d-w*c) + c*v*w := by ring
        _ = _ := by rw [hdet]; ring
    have ha : a = u-t*c := by dsimp [u]; ring
    have hb : b = w-t*d := by dsimp [w]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two]
    · change a = _
      linear_combination ha + (t*c)*huv
    · change b = _
      linear_combination hb - t*hbottom - w*huv + (t*c*v*w)*huv
    · change c = _
      linear_combination -c*huv
    · change d = _
      linear_combination hbottom - c*v*w*huv
  let g := Matrix.SpecialLinearGroup.map (n := Fin 2) f
  have hU (s : S) : upper s ∈ g.range := by
    obtain ⟨r,hr⟩ := hf s
    exact ⟨upper r, (map_upper f r).trans (congrArg upper hr)⟩
  have hL (s : S) : lower s ∈ g.range := by
    obtain ⟨r,hr⟩ := hf s
    exact ⟨lower r, (map_lower f r).trans (congrArg lower hr)⟩
  have hD : diag ∈ g.range :=
    g.range.mul_mem (g.range.mul_mem (g.range.mul_mem (g.range.mul_mem
      (g.range.mul_mem (hU _) (hL _)) (hU _)) (hU _)) (hL _)) (hU _)
  rw [hfact]
  exact g.range.mul_mem (g.range.mul_mem (g.range.mul_mem (hU _) (hL _)) hD) (hU _)

private theorem local_pivot [IsLocalRing S] (a c : S) (h : IsCoprime a c) :
    ∃ t, IsUnit (a+t*c) := by
  obtain ⟨x,y,hxy⟩ := h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hxy with hax | hcy
  · exact ⟨0, by simpa using isUnit_of_mul_isUnit_right hax⟩
  · have hc : IsUnit c := isUnit_of_mul_isUnit_right hcy
    obtain ⟨u,hu⟩ := hc
    use (1-a)*(↑(u⁻¹) : S)
    rw [← hu, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
      add_comm a, sub_add_cancel]
    exact isUnit_one

/-- In a local ring, a unimodular pair admits a unit pivot. Thus any
surjective ring map into a local ring induces a surjection on SL₂. -/
theorem sl2_lift_local [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) :=
  sl2_lift f hf local_pivot

/-- The finite-level CRT target is a product of local factors. The unit
pivot can be chosen in each factor and assembled into a single pivot. -/
theorem sl2_lift_pi_local {ι : Type*} (S' : ι → Type*) [∀ i, CommRing (S' i)]
    [∀ i, IsLocalRing (S' i)] (f : R →+* (∀ i, S' i)) (hf : Function.Surjective f) :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) := by
  apply sl2_lift f hf
  intro a c h
  rcases h with ⟨x,y,hxy⟩
  have hi (i : ι) : IsCoprime (a i) (c i) := ⟨x i,y i, congrFun hxy i⟩
  choose t ht using fun i => local_pivot (a i) (c i) (hi i)
  exact ⟨t, Pi.isUnit_iff.mpr ht⟩

/-- Explicit finite-level CRT surjectivity on SL₂ for pairwise coprime
ideals whose individual quotients are local. No lift of units of the
quotients to source units is needed. -/
theorem sl2_lift_crt {ι : Type*} [Finite ι] (I : ι → Ideal R)
    (hc : Pairwise (Function.onFun IsCoprime I)) [∀ i, IsLocalRing (R ⧸ I i)] :
    Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2)
      (RingHom.pi fun i => Ideal.Quotient.mk (I i))) := by
  apply sl2_lift_pi_local (fun i => R ⧸ I i)
  intro g
  obtain ⟨q,hq⟩ := Ideal.quotientInfToPiQuotient_surj hc g
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨x,hq⟩

/-- Lifting an SL₂ element suffices to lift any primitive first column,
which can be completed to determinant one over the quotient. -/
theorem lift_primitive_column (f : R →+* S)
    (h : Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) f))
    (a c : S) (hc : IsCoprime a c) :
    ∃ M : SL(2,R), f (M 0 0) = a ∧ f (M 1 0) = c := by
  obtain ⟨x,y,hxy⟩ := hc
  let N : SL(2,S) := ⟨!![a,-y;c,x], by rw [Matrix.det_fin_two_of]; linear_combination hxy⟩
  obtain ⟨M,hM⟩ := h N
  exact ⟨M, congrArg (fun Z : SL(2,S) => Z 0 0) hM,
    congrArg (fun Z : SL(2,S) => Z 1 0) hM⟩

end OddTwin.Track4

#print axioms OddTwin.Track4.sl2_lift
#print axioms OddTwin.Track4.sl2_lift_local

#print axioms OddTwin.Track4.sl2_lift_pi_local

#print axioms OddTwin.Track4.sl2_lift_crt
#print axioms OddTwin.Track4.lift_primitive_column
