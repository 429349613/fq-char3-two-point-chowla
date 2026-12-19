module

public import OddTwin.Track4.LocalDoubleCoset
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

@[expose] public section

open PowerSeries
open scoped PowerSeries

namespace OddTwin.Track4

variable (F : Type*) [Field F]

/-- Principal 2×2 matrices written in their upper root coordinate. The
upper-right entry is X*x*d, so d is the invertible lower-right pivot. -/
structure PrincipalChart (F : Type*) [Field F] where
  a : F⟦X⟧
  c : F⟦X⟧
  x : F⟦X⟧
  d : (F⟦X⟧)ˣ
  ha : constantCoeff a = 1
  hc : constantCoeff c = 0
  hd : constantCoeff (d : F⟦X⟧) = 1

noncomputable def PrincipalChart.toMatrix (M : PrincipalChart F) : Matrix (Fin 2) (Fin 2) F⟦X⟧ :=
  !![M.a, X*M.x*(M.d : F⟦X⟧); M.c, (M.d : F⟦X⟧)]

/-- Every literal principal-congruence matrix has such a root coordinate. -/
theorem principal_chart_exists (a b c d : F⟦X⟧)
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 0)
    (hc : constantCoeff c = 0) (hd : constantCoeff d = 1) :
    ∃ M : PrincipalChart F, M.toMatrix F = !![a,b;c,d] := by
  obtain ⟨x,hx,_⟩ := principal_upper_factorization a b c d hb hd
  obtain ⟨u,hu⟩ : IsUnit d := isUnit_iff_constantCoeff.mpr (by rw [hd]; exact isUnit_one)
  refine ⟨⟨a,c,x,u,ha,hc,hu.symm ▸ hd⟩, ?_⟩
  simp [PrincipalChart.toMatrix,hu,hx]

/-- The relative upper entry is tested before dividing by the unit
determinant. Exactly the first n coefficients of the root coordinate
remain when conjugation imposes X^(n+1) divisibility on that entry. -/
theorem principal_relative_root_digits (n : ℕ) (M N : PrincipalChart F) :
    (X : F⟦X⟧)^(n+1) ∣ (Matrix.adjugate (M.toMatrix F) * N.toMatrix F) 0 1 ↔
      ∀ k : Fin n, coeff k N.x = coeff k M.x := by
  rw [show (Matrix.adjugate (M.toMatrix F) * N.toMatrix F) 0 1 =
    (X : F⟦X⟧)*(N.x-M.x)*((M.d : F⟦X⟧)*(N.d : F⟦X⟧)) by
      simp [PrincipalChart.toMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring]
  rw [(M.d.isUnit.mul N.d.isUnit).dvd_mul_right, root_conjugate_congr]

/-- The equivalence induced on principal representatives by the relative
upper-entry congruence. -/
noncomputable def principalRelativeSetoid (n : ℕ) : Setoid (PrincipalChart F) where
  r M N := (X : F⟦X⟧)^(n+1) ∣ (Matrix.adjugate (M.toMatrix F) * N.toMatrix F) 0 1
  iseqv := by
    constructor
    · intro M
      exact (principal_relative_root_digits F n M M).2 (fun _ => rfl)
    · intro M N h
      exact (principal_relative_root_digits F n N M).2 (fun k =>
        ((principal_relative_root_digits F n M N).1 h k).symm)
    · intro M N P h₁ h₂
      exact (principal_relative_root_digits F n M P).2 (fun k =>
        ((principal_relative_root_digits F n N P).1 h₂ k).trans
          ((principal_relative_root_digits F n M N).1 h₁ k))

/-- Exact quotient equivalence for the relative congruence: the residual
coordinates are literally an n-tuple of field elements. -/
noncomputable def principalRelativeDigits (n : ℕ) :
    Quotient (principalRelativeSetoid F n) ≃ (Fin n → F) where
  toFun := Quotient.lift (fun M k => coeff k M.x) (by
    intro M N h
    funext k
    exact ((principal_relative_root_digits F n M N).1 h k).symm)
  invFun D := Quotient.mk _
    ⟨1,0,PowerSeries.mk (fun k => if h : k < n then D ⟨k,h⟩ else 0),1,
      map_one _, map_zero _, by simp⟩
  left_inv := by
    intro j
    induction j using Quotient.inductionOn with
    | h M =>
      apply Quotient.sound
      apply (principal_relative_root_digits F n _ _).2
      intro k
      change coeff k M.x =
        coeff k (PowerSeries.mk (fun x =>
          if h : x < n then coeff x M.x else 0))
      rw [coeff_mk, dite_eq_left k.isLt]
  right_inv := by
    intro D
    funext k
    change coeff k (PowerSeries.mk (fun x =>
      if h : x < n then D ⟨x,h⟩ else 0)) = D k
    rw [coeff_mk, dite_eq_left k.isLt]

theorem card_principalRelativeDigits [Fintype F] (n : ℕ) :
    Nat.card (Quotient (principalRelativeSetoid F n)) = (Fintype.card F)^n := by
  rw [Nat.card_congr (principalRelativeDigits F n), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

end OddTwin.Track4

#print axioms OddTwin.Track4.principal_chart_exists
#print axioms OddTwin.Track4.principal_relative_root_digits
#print axioms OddTwin.Track4.card_principalRelativeDigits
