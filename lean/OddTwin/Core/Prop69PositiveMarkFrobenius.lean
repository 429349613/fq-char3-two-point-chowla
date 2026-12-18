module

public import OddTwin.Core.Prop69PositiveMarkKummerEtale
public import Mathlib.FieldTheory.Finite.Basic

/-! Exact Frobenius on the algebraic discriminant double cover's fibers.
This algebra does not use a cohomological trace formula. -/

@[expose] public section

open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69FiniteFieldMidpoint

namespace OddTwin.Prop69PositiveMarkFrobenius

noncomputable section

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L]

/-- Extension of a rational point to an algebra over the finite field. -/
def extendOpen (x : OpenHom K K) : OpenHom K L :=
  ⟨(algebraMap K L).comp x.val, by
    rw [RingHom.comp_assoc,x.property,Algebra.algebraMap_self,RingHom.comp_id]⟩

theorem extendOpen_discr (x : OpenHom K K) :
    discr (openPointsEquiv (extendOpen (L := L) x)).val.val =
      algebraMap K L (discr (openPointsEquiv x).val.val) := by
  rw [← restrictOpen_discr,← restrictOpen_discr]
  rfl

variable [Fintype K]

/-- The actual arithmetic Frobenius lift is postcomposition by the
power-#K K-algebra endomorphism on the discriminant root. -/
def frobeniusLift (x : OpenHom K K) (f : CoverHom (extendOpen (L := L) x)) :
    CoverHom (extendOpen (L := L) x) :=
  ⟨(FiniteField.frobeniusAlgHom K L).toRingHom.comp f.val, by
    rw [RingHom.comp_assoc,f.property]
    apply RingHom.ext
    intro a
    change FiniteField.frobeniusAlgHom K L (algebraMap K L (x.val a)) =
      algebraMap K L (x.val a)
    exact (FiniteField.frobeniusAlgHom K L).commutes _⟩

variable [DecidableEq K]

/-- Euler's criterion on the actual discriminant square root: the
coordinate transforms by the quadratic character of the original
cofactor discriminant product. -/
theorem frobeniusLift_root (h₂ : ringChar K ≠ 2) (x : OpenHom K K)
    (f : CoverHom (extendOpen (L := L) x)) :
    (coverRootEquiv _ (frobeniusLift x f)).val =
      (quadraticChar K (discr (openPointsEquiv x).val.val) : L) *
        (coverRootEquiv _ f).val := by
  let z := (coverRootEquiv _ f).val
  let d := discr (openPointsEquiv x).val.val
  change z ^ Fintype.card K = (quadraticChar K d : L) * z
  have hz : z ^ 2 = algebraMap K L d :=
    (coverRootEquiv _ f).property.trans (extendOpen_discr x)
  have hq : 2 * (Fintype.card K / 2) + 1 = Fintype.card K := by
    have := FiniteField.odd_card_of_char_ne_two h₂
    omega
  calc
    z ^ Fintype.card K = (z ^ 2) ^ (Fintype.card K / 2) * z := by
      rw [← pow_mul,← pow_succ,hq]
    _ = (quadraticChar K d : L) * z := by
      rw [hz,← map_pow,← quadraticChar_eq_pow_of_char_ne_two' h₂,map_intCast]

theorem frobeniusLift_iterate_root (h₂ : ringChar K ≠ 2) (x : OpenHom K K)
    (f : CoverHom (extendOpen (L := L) x)) (n : ℕ) :
    (coverRootEquiv _ ((frobeniusLift x)^[n] f)).val =
      (quadraticChar K (discr (openPointsEquiv x).val.val) : L) ^ n * (coverRootEquiv _ f).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',frobeniusLift_root h₂,ih,pow_succ',mul_assoc]

/-- The literal action on the two lifts is identity or deck sign,
precisely as the cofactor discriminant product is square or nonsquare.
No assertion about any signed cohomological trace is needed. -/
theorem frobeniusLift_action (h₂ : ringChar K ≠ 2) (x : OpenHom K K)
    (f : CoverHom (extendOpen (L := L) x)) :
    (quadraticChar K (discr (openPointsEquiv x).val.val) = 1 ∧ frobeniusLift x f = f) ∨
    (quadraticChar K (discr (openPointsEquiv x).val.val) = -1 ∧
      frobeniusLift x f = pointSign f) := by
  have hne : discr (openPointsEquiv x).val.val ≠ 0 :=
    (openPointsEquiv x).property.ne_zero
  obtain h | h := quadraticChar_dichotomy hne
  · refine Or.inl ⟨h,(coverRootEquiv _).injective (Subtype.ext ?_)⟩
    rw [frobeniusLift_root h₂,h,Int.cast_one,one_mul]
  · refine Or.inr ⟨h,(coverRootEquiv _).injective (Subtype.ext ?_)⟩
    rw [frobeniusLift_root h₂,h,Int.cast_neg,Int.cast_one,neg_one_mul,pointSign_root]

/-- Each rational fiber has exactly 1+χ(Δ) rational points. -/
theorem rationalFiber_count (h₂ : ringChar K ≠ 2) (x : OpenHom K K) :
    (Nat.card (CoverHom x) : ℤ) = 1 + quadraticChar K (discr (openPointsEquiv x).val.val) := by
  rw [Nat.card_congr (coverRootEquiv x)]
  change (Nat.card (squareRoots K (discr (openPointsEquiv x).val.val)) : ℤ) = _
  rw [Nat.card_coe_set_eq,squareRoots_count h₂,add_comm]

instance fintypeOpenHom : Fintype (OpenHom K K) := by
  let := Fintype.ofFinite (OpenPoints K)
  exact Fintype.ofEquiv (OpenPoints K) openPointsEquiv.symm

instance fintypeCoverHom (x : OpenHom K K) : Fintype (CoverHom x) := by
  let := Fintype.ofFinite {z : K // z ^ 2 = discr (openPointsEquiv x).val.val}
  exact Fintype.ofEquiv _ (coverRootEquiv x).symm

/-- Rational points of the actual double cover minus rational points of
its base equal the sum of the local quadratic signs. This is a point
count identity, not an equality between the two Frobenius traces. -/
theorem rationalTotal_count_sub_base (h₂ : ringChar K ≠ 2) :
    (Fintype.card (Σ x : OpenHom K K, CoverHom x) : ℤ) -
      (Fintype.card (OpenHom K K) : ℤ) =
      ∑ x : OpenHom K K, quadraticChar K (discr (openPointsEquiv x).val.val) := by
  classical
  rw [Fintype.card_sigma, Nat.cast_sum]
  have h (x : OpenHom K K) :
      (Fintype.card (CoverHom x) : ℤ) = 1 + quadraticChar K (discr (openPointsEquiv x).val.val) := by
    rw [← Nat.card_eq_fintype_card,rationalFiber_count h₂]
  simp_rw [h]
  simp [Finset.sum_add_distrib]


end

end OddTwin.Prop69PositiveMarkFrobenius
