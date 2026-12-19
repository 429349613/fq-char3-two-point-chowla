module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! The local finite calculation behind the principal-congruence double coset at infinity.
No spectral estimate is asserted here. -/

@[expose] public section

open PowerSeries

namespace OddTwin.Track4

variable {F : Type*} [Field F]

/-- Two power series have the same first `n` coefficients precisely when their
difference is divisible by `X^n`. -/
theorem digits_eq_iff_dvd (n : ℕ) (a b : F⟦X⟧) :
    (∀ k : Fin n, coeff k a = coeff k b) ↔
    (X : F⟦X⟧)^n ∣ a - b := by
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h k hk
    rw [map_sub, h ⟨k, hk⟩, sub_self]
  · intro h k
    exact sub_eq_zero.mp (by simpa only [map_sub] using h (k : ℕ) k.isLt)

def digitSetoid (F : Type*) [Field F] (n : ℕ) : Setoid F⟦X⟧ where
  r a b := ∀ k : Fin n, coeff k a = coeff k b
  iseqv := ⟨fun _ _ => rfl, fun h k => (h k).symm, fun hab hbc k => (hab k).trans (hbc k)⟩

noncomputable def digitsEquiv (n : ℕ) : Quotient (digitSetoid F n) ≃ (Fin n → F) where
  toFun := Quotient.lift (fun a k => coeff k a) (fun _ _ h => funext h)
  invFun d := Quotient.mk _ (PowerSeries.mk fun k => if h : k < n then d ⟨k,h⟩ else 0)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      apply Quotient.sound
      show ∀ k : Fin n, coeff k (PowerSeries.mk _) = coeff k a
      intro k
      rw [coeff_mk, dite_eq_left k.isLt]
      rfl
  right_inv := by
    intro d
    funext k
    change coeff k (PowerSeries.mk _) = d k
    rw [coeff_mk, dite_eq_left k.isLt]

/-- Cardinality of the root-group digit quotient; in the local field over
`F_q` this is the `q^n` factor. -/
theorem count_digits [Fintype F] (n : ℕ) :
    Nat.card (Quotient (digitSetoid F n)) = (Fintype.card F)^n := by
  rw [Nat.card_congr (digitsEquiv (F := F) n), Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

noncomputable def upper (a : F⟦X⟧) : Matrix (Fin 2) (Fin 2) F⟦X⟧ :=
  !![1, a; 0, 1]

/-- Every near-identity matrix has the expected explicit left-unipotent
factorization, since its bottom-right entry is a unit. -/
theorem upper_factorization (a b c d : F⟦X⟧) (hd : constantCoeff d = 1) :
    ∃ x : F⟦X⟧, x * d = b ∧
    !![a, b; c, d] = upper x * !![a - x*c, 0; c, d] := by
  obtain ⟨u, hu⟩ : IsUnit d := isUnit_iff_constantCoeff.mpr (hd ▸ isUnit_one)
  let x := b * ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧)
  have hx : x * d = b := by
    rw [← hu]
    simp [x, mul_assoc]
  refine ⟨x, hx, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two, hx]

/-- Arithmetic part of membership after conjugation by the diagonal
`diag(X^n,1)`: for `x,y` in the principal upper root group, the scaled
upper-right entry is in `X O` exactly when their digit representatives agree.
Here `x,y` are the entries after dividing out the first `X`. -/
theorem root_conjugate_congr (n : ℕ) (x y : F⟦X⟧) :
    (X : F⟦X⟧)^(n+1) ∣ (X : F⟦X⟧)*(x-y) ↔
      ∀ k : Fin n, coeff k x = coeff k y := by
  rw [digits_eq_iff_dvd, pow_succ', mul_dvd_mul_iff_left X_ne_zero]

/-- A principal congruence matrix has an upper factor with upper-right entry
`X*x`. Choosing `x` modulo `X^n` gives the local digit representatives. -/
theorem principal_upper_factorization (a b c d : F⟦X⟧)
    (hb : constantCoeff b = 0) (hd : constantCoeff d = 1) :
    ∃ x : F⟦X⟧, (X*x)*d = b ∧
    !![a, b; c, d] = upper (X*x) * !![a - (X*x)*c, 0; c, d] := by
  obtain ⟨x, hxd, hx⟩ := upper_factorization a b c d hd
  have hxx : (X : F⟦X⟧) ∣ x := by
    apply PowerSeries.X_dvd_iff.mpr
    have hh := congrArg (constantCoeff (R := F)) hxd
    simpa [map_mul, hd, hb] using hh
  obtain ⟨y, rfl⟩ := hxx
  exact ⟨y, hxd, hx⟩

open scoped MatrixGroups LaurentSeries

/-- The integral compact subgroup inside the Laurent-series projective group. -/
noncomputable def compactInfinity (F : Type*) [Field F] : Subgroup (PGL(2, F⸨X⸩)) :=
  ((Matrix.ProjGenLinGroup.mk : GL (Fin 2) F⸨X⸩ →* PGL(2, F⸨X⸩)).comp
    (Matrix.GeneralLinearGroup.map (algebraMap F⟦X⟧ F⸨X⸩))).range

/-- The image in the Laurent-series projective group of matrices congruent
to the identity modulo `X`. This is the projective principal congruence level. -/
noncomputable def principalInfinity (F : Type*) [Field F] : Subgroup (PGL(2, F⸨X⸩)) :=
  (Matrix.GeneralLinearGroup.map (PowerSeries.constantCoeff (R := F))).ker.map
    ((Matrix.ProjGenLinGroup.mk : GL (Fin 2) F⸨X⸩ →* PGL(2, F⸨X⸩)).comp
      (Matrix.GeneralLinearGroup.map (algebraMap F⟦X⟧ F⸨X⸩)))

/-- The vertex type of the Bruhat–Tits tree, before putting on the graph structure. -/
noncomputable def treeVertices (F : Type*) [Field F] : Type _ :=
  PGL(2, F⸨X⸩) ⧸ compactInfinity F

end OddTwin.Track4

#print axioms OddTwin.Track4.digits_eq_iff_dvd
#print axioms OddTwin.Track4.count_digits
#print axioms OddTwin.Track4.upper_factorization

#print axioms OddTwin.Track4.root_conjugate_congr
#print axioms OddTwin.Track4.treeVertices
#print axioms OddTwin.Track4.principalInfinity

#print axioms OddTwin.Track4.principal_upper_factorization
