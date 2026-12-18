module

public import OddTwin.Core.Prop69QuadraticEtale
public import OddTwin.Core.Prop69FiniteFieldPositiveLiteral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The actual positive-mark affine Kummer cover

The equations compare all three coefficients in
`(T-r)D₁+(T-s)D₂=2T³+T`. The principal open inverts the product of the
*quadratic cofactor* discriminants, not the discriminants of the cubics.
-/

@[expose] public section

open AlgebraicGeometry Polynomial
open OddTwin.Prop69Specialization OddTwin.Prop69FiniteFieldPositiveFactors
open OddTwin.Prop69FiniteFieldPositiveCount OddTwin.Prop69FiniteFieldPositiveLiteral

namespace OddTwin.Prop69PositiveMarkKummerEtale

noncomputable section

variable {A K : Type*} [CommRing A] [CommRing K]

/-- Coordinates, in order: `r,s,a,b,c,d`, with quadratics
`T²+aT+b` and `T²+cT+d`. -/
abbrev Coords (A : Type*) := Fin 6 → A

def rel2 (x : Coords A) : A := x 2 + x 4 - x 0 - x 1

def rel1 (x : Coords A) : A := x 3 + x 5 - x 0 * x 2 - x 1 * x 4 - 1

def rel0 (x : Coords A) : A := -(x 0 * x 3 + x 1 * x 5)

def discr (x : Coords A) : A := (x 2 ^ 2 - 4 * x 3) * (x 4 ^ 2 - 4 * x 5)

abbrev RawPoints (A : Type*) [CommRing A] :=
  {x : Coords A // rel2 x = 0 ∧ rel1 x = 0 ∧ rel0 x = 0}

abbrev OpenPoints (A : Type*) [CommRing A] :=
  {x : RawPoints A // IsUnit (discr x.val)}

/-- The three polynomial equations in the six affine coordinates. -/
def relationIdeal (K : Type*) [CommRing K] : Ideal (MvPolynomial (Fin 6) K) :=
  Ideal.span {rel2 MvPolynomial.X, rel1 MvPolynomial.X, rel0 MvPolynomial.X}

abbrev RawRing (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K ⧸ relationIdeal K

abbrev coord (K : Type*) [CommRing K] (i : Fin 6) : RawRing K :=
  Ideal.Quotient.mk (relationIdeal K) (MvPolynomial.X i)

def discriminantProduct (K : Type*) [CommRing K] : RawRing K := discr (coord K)

abbrev OpenRing (K : Type*) [CommRing K] :=
  Prop69QuadraticEtale.Base (discriminantProduct K)

abbrev CoverRing (K : Type*) [CommRing K] :=
  Prop69QuadraticEtale.OpenKummerAlgebra (discriminantProduct K)

lemma relation_two_mem : rel2 (MvPolynomial.X (R := K)) ∈ relationIdeal K :=
  Ideal.subset_span (by simp)

lemma relation_one_mem : rel1 (MvPolynomial.X (R := K)) ∈ relationIdeal K :=
  Ideal.subset_span (by simp)

lemma relation_zero_mem : rel0 (MvPolynomial.X (R := K)) ∈ relationIdeal K :=
  Ideal.subset_span (by simp)

theorem coord_raw : rel2 (coord K) = 0 ∧ rel1 (coord K) = 0 ∧ rel0 (coord K) = 0 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [rel2, map_add, map_sub] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr (relation_two_mem (K := K)))
  · simpa only [rel1, map_add, map_sub, map_mul, map_one] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr (relation_one_mem (K := K)))
  · simpa only [rel0, map_neg, map_add, map_mul] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr (relation_zero_mem (K := K)))

lemma map_raw_relations {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (x : RawPoints S) : rel2 (fun i => f (x.val i)) = 0 ∧
      rel1 (fun i => f (x.val i)) = 0 ∧ rel0 (fun i => f (x.val i)) = 0 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [rel2, map_add, map_sub, map_zero] using congrArg f x.property.1
  · simpa only [rel1, map_add, map_sub, map_mul, map_one, map_zero] using
      congrArg f x.property.2.1
  · simpa only [rel0, map_neg, map_add, map_mul, map_zero] using congrArg f x.property.2.2

lemma map_discr {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (x : Coords S) : f (discr x) = discr (fun i => f (x i)) := by
  simp only [discr, map_mul, map_pow, map_sub, map_ofNat]

variable [Algebra K A]

/-- Evaluation descends to the polynomial equation ideal. -/
def rawEvaluation (x : RawPoints A) : RawRing K →ₐ[K] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x.val)
    (by
      have h : relationIdeal K ≤ RingHom.ker (MvPolynomial.aeval x.val).toRingHom := by
        apply Ideal.span_le.mpr
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · apply RingHom.mem_ker.mpr
          change MvPolynomial.aeval (R := K) x.val (rel2 MvPolynomial.X) = 0
          simpa only [rel2, map_add, map_sub, MvPolynomial.aeval_X] using x.property.1
        · apply RingHom.mem_ker.mpr
          change MvPolynomial.aeval (R := K) x.val (rel1 MvPolynomial.X) = 0
          simpa only [rel1, map_add, map_sub, map_mul, map_one, MvPolynomial.aeval_X]
            using x.property.2.1
        · apply RingHom.mem_ker.mpr
          change MvPolynomial.aeval (R := K) x.val (rel0 MvPolynomial.X) = 0
          simpa only [rel0, map_neg, map_add, map_mul, MvPolynomial.aeval_X]
            using x.property.2.2
      intro p hp
      exact RingHom.mem_ker.mp (h hp))

@[simp] theorem rawEvaluation_coord (x : RawPoints A) (i : Fin 6) :
    rawEvaluation (K := K) x (coord K i) = x.val i :=
  MvPolynomial.aeval_X x.val i

theorem rawEvaluation_discr (x : RawPoints A) :
    rawEvaluation (K := K) x (discriminantProduct K) = discr x.val := by
  simp only [discriminantProduct, discr, map_mul, map_pow, map_sub, map_ofNat, rawEvaluation_coord]

theorem rawRing_hom_ext {f g : RawRing K →ₐ[K] A}
    (h : ∀ i, f (coord K i) = g (coord K i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  ext i
  exact h i

/-- Literal functor of points before inverting the discriminant product. -/
def rawPointsEquiv : (RawRing K →ₐ[K] A) ≃ RawPoints A where
  toFun f := ⟨fun i => f (coord K i), map_raw_relations f.toRingHom ⟨coord K, coord_raw⟩⟩
  invFun := rawEvaluation
  left_inv f := rawRing_hom_ext (by simp)
  right_inv x := Subtype.ext (by funext i; simp)

def baseMap (K : Type*) [CommRing K] : K →+* OpenRing K :=
  (algebraMap (RawRing K) (OpenRing K)).comp (algebraMap K (RawRing K))

/-- The ring-map version of the affine functor of points over `K`. -/
abbrev OpenHom (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] :=
  {f : OpenRing K →+* A // f.comp (baseMap K) = algebraMap K A}

def restrictOpen (f : OpenHom K A) : RawRing K →ₐ[K] A where
  __ := f.val.comp (algebraMap (RawRing K) (OpenRing K))
  commutes' k := RingHom.congr_fun f.property k

theorem pointInvertible (x : OpenPoints A) :
    IsUnit (rawEvaluation (K := K) x.val (discriminantProduct K)) := by
  rw [rawEvaluation_discr]
  exact x.property

def localizePoint (x : OpenPoints A) : OpenHom K A := by
  refine ⟨Localization.awayLift (rawEvaluation x.val).toRingHom (discriminantProduct K)
    (pointInvertible (K := K) x),?_⟩
  apply RingHom.ext
  intro k
  change Localization.awayLift (rawEvaluation x.val).toRingHom (discriminantProduct K)
    (pointInvertible (K := K) x)
    (algebraMap (RawRing K) (OpenRing K) (algebraMap K (RawRing K) k)) = _
  rw [IsLocalization.Away.lift_eq]
  exact (rawEvaluation x.val).commutes k

theorem restrictOpen_localizePoint (x : OpenPoints A) :
    restrictOpen (localizePoint (K := K) x) = rawEvaluation x.val := by
  apply DFunLike.ext
  intro k
  change Localization.awayLift (rawEvaluation x.val).toRingHom (discriminantProduct K)
    (pointInvertible (K := K) x) (algebraMap (RawRing K) (OpenRing K) k) = _
  exact IsLocalization.Away.lift_eq (discriminantProduct K) (pointInvertible (K := K) x) k

theorem restrictOpen_injective : Function.Injective (restrictOpen (K := K) (A := A)) := by
  intro f g h
  apply Subtype.ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (discriminantProduct K))
  exact congrArg AlgHom.toRingHom h

/-- Literal functor of points of the principal discriminant open. -/
def openPointsEquiv : OpenHom K A ≃ OpenPoints A where
  toFun f := ⟨rawPointsEquiv (restrictOpen f), by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := OpenRing K)
      (discriminantProduct K)).map f.val
    exact (map_discr (restrictOpen f).toRingHom (coord K)) ▸ h⟩
  invFun := localizePoint
  left_inv f := by
    apply restrictOpen_injective
    rw [restrictOpen_localizePoint]
    exact (rawPointsEquiv (K := K) (A := A)).symm_apply_apply (restrictOpen f)
  right_inv x := by
    apply Subtype.ext
    change rawPointsEquiv (restrictOpen (localizePoint (K := K) x)) = x.val
    rw [restrictOpen_localizePoint]
    exact (rawPointsEquiv (K := K) (A := A)).apply_symm_apply x.val

/-- The actual arithmetic covering on this positive-bidegree cubic. -/
abbrev projection (K : Type*) [CommRing K] :
    Spec (CommRingCat.of (CoverRing K)) ⟶ Spec (CommRingCat.of (OpenRing K)) :=
  Prop69QuadraticEtale.projection (discriminantProduct K)

theorem projection_etale (h₂ : IsUnit (2 : K)) : Etale (projection K) :=
  Prop69QuadraticEtale.projection_etale (discriminantProduct K)
    (by simpa only [map_ofNat] using h₂.map (algebraMap K (RawRing K)))

theorem projection_finite : IsFinite (projection K) :=
  Prop69QuadraticEtale.projection_finite (discriminantProduct K)

abbrev openDiscr (K : Type*) [CommRing K] : OpenRing K :=
  Prop69QuadraticEtale.inverted (discriminantProduct K)

abbrev coverRoot (K : Type*) [CommRing K] : CoverRing K :=
  Prop69QuadraticEtale.root (openDiscr K)

theorem restrictOpen_discr (x : OpenHom K A) :
    x.val (openDiscr K) = discr (openPointsEquiv x).val.val :=
  map_discr (restrictOpen x).toRingHom (coord K)

/-- A point of the covering above the designated point. -/
abbrev CoverHom (x : OpenHom K A) :=
  {g : CoverRing K →+* A // g.comp (algebraMap (OpenRing K) (CoverRing K)) = x.val}

theorem coverEval_sq (x : OpenHom K A) (f : CoverHom x) :
    f.val (coverRoot K) ^ 2 = discr (openPointsEquiv x).val.val := by
  rw [← map_pow, Prop69QuadraticEtale.root_sq]
  exact (RingHom.congr_fun f.property _).trans (restrictOpen_discr x)

theorem coverLift_eq_zero (x : OpenHom K A)
    (z : {z : A // z ^ 2 = discr (openPointsEquiv x).val.val}) :
    (Prop69QuadraticEtale.equation (openDiscr K)).eval₂ x.val z.val = 0 := by
  simp only [Prop69QuadraticEtale.equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
    z.property,restrictOpen_discr,sub_self]

/-- The square root is an actual coordinate of the algebraic covering and
evaluates to a root of the cofactor discriminant product. -/
def coverRootEquiv (x : OpenHom K A) :
    CoverHom x ≃ {z : A // z ^ 2 = discr (openPointsEquiv x).val.val} where
  toFun f := ⟨f.val (coverRoot K), coverEval_sq x f⟩
  invFun z := ⟨AdjoinRoot.lift x.val z.val (coverLift_eq_zero x z),
    AdjoinRoot.lift_comp_of (coverLift_eq_zero x z)⟩
  left_inv f := by
    let z : {z : A // z ^ 2 = discr (openPointsEquiv x).val.val} :=
      ⟨f.val (coverRoot K),coverEval_sq x f⟩
    let h := coverLift_eq_zero x z
    apply Subtype.ext
    change AdjoinRoot.lift x.val z.val h = f.val
    apply AdjoinRoot.ringHom_ext
    · exact (AdjoinRoot.lift_comp_of h).trans f.property.symm
    · exact AdjoinRoot.lift_root h
  right_inv z := Subtype.ext (AdjoinRoot.lift_root (coverLift_eq_zero x z))

/-- The deck endomorphism, fixing all six base coordinates and sending
the discriminant root to its negative. -/
def coverSignHom (K : Type*) [CommRing K] : CoverRing K →ₐ[OpenRing K] CoverRing K :=
  AdjoinRoot.liftAlgHom (Prop69QuadraticEtale.equation (openDiscr K))
    (Algebra.ofId _ _) (-coverRoot K)
    (by
      change aeval (-coverRoot K) (Prop69QuadraticEtale.equation (openDiscr K)) = 0
      rw [Prop69QuadraticEtale.equation_aeval, neg_sq, Prop69QuadraticEtale.root_sq, sub_self])

@[simp] theorem coverSignHom_root :
    coverSignHom K (coverRoot K) = -coverRoot K :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem coverSignHom_sq :
    (coverSignHom K).comp (coverSignHom K) = AlgHom.id (OpenRing K) (CoverRing K) := by
  apply AdjoinRoot.algHom_ext
  change coverSignHom K (coverSignHom K (coverRoot K)) = coverRoot K
  rw [coverSignHom_root, map_neg, coverSignHom_root, neg_neg]

/-- Precomposition by the literal algebraic involution on each fiber. -/
def pointSign {x : OpenHom K A} (f : CoverHom x) : CoverHom x :=
  ⟨f.val.comp (coverSignHom K).toRingHom, by
    ext a
    change f.val (coverSignHom K (algebraMap (OpenRing K) (CoverRing K) a)) = _
    rw [AlgHom.commutes]
    exact RingHom.congr_fun f.property a⟩

theorem pointSign_sq {x : OpenHom K A} (f : CoverHom x) : pointSign (pointSign f) = f := by
  apply Subtype.ext
  apply RingHom.ext
  intro a
  change f.val (coverSignHom K (coverSignHom K a)) = f.val a
  exact congrArg f.val (DFunLike.congr_fun (coverSignHom_sq (K := K)) a)

theorem pointSign_root {x : OpenHom K A} (f : CoverHom x) :
    (coverRootEquiv x (pointSign f)).val = -(coverRootEquiv x f).val := by
  change f.val (coverSignHom K (coverRoot K)) = -f.val (coverRoot K)
  rw [coverSignHom_root,map_neg]

/-- There are no fixed geometric points (indeed no fixed points valued
in any nonzero algebra with 2 invertible). -/
theorem pointSign_ne_self [Nontrivial A] (h₂ : IsUnit (2 : A)) {x : OpenHom K A}
    (f : CoverHom x) : pointSign f ≠ f := by
  intro h
  let z := (coverRootEquiv x f).val
  have hz : IsUnit z := by
    exact isUnit_of_dvd_unit
      ⟨z,(coverRootEquiv x f).property.symm.trans (pow_two z)⟩ (openPointsEquiv x).property
  have he : -z = z := (pointSign_root f).symm.trans
    (congrArg (fun f => (coverRootEquiv x f).val) h)
  have hz₀ : (2 : A) * z = 0 := calc
    _ = z + z := two_mul z
    _ = z + (-z) := congrArg (fun t => z + t) he.symm
    _ = 0 := add_neg_cancel z
  exact (h₂.mul hz).ne_zero hz₀

theorem pointSign_ne_self_of_base [Nontrivial A] (h₂ : IsUnit (2 : K))
    {x : OpenHom K A} (f : CoverHom x) : pointSign f ≠ f :=
  pointSign_ne_self (by simpa only [map_ofNat] using h₂.map (algebraMap K A)) f

end

section Fields

variable {L : Type*} [Field L]

/-- Degree-two discriminants agree with the actual polynomial discriminants. -/
theorem monicQuadratic_discr (a b : L) :
    (monicQuadratic (a,b)).discr = a ^ 2 - 4 * b := by
  rw [discr_of_degree_eq_two (by
    rw [degree_eq_natDegree (monicQuadratic_monicOfDegree _).ne_zero,
      (monicQuadratic_monicOfDegree _).natDegree_eq]
    norm_num)]
  simp [monicQuadratic, coeff_X_pow]

lemma monicQuadratic_square (r : L) : monicQuadratic (-2 * r,r ^ 2) = (X - C r) ^ 2 := by
  simp only [monicQuadratic,map_mul,map_neg,map_pow,map_ofNat]
  ring

theorem monicQuadratic_squarefree_iff (h₂ : (2 : L) ≠ 0) (a b : L) :
    Squarefree (monicQuadratic (a,b)) ↔ a ^ 2 - 4 * b ≠ 0 := by
  have h : (¬Squarefree (monicQuadratic (a,b))) ↔ a ^ 2 - 4 * b = 0 := by
    rw [quadratic_not_squarefree_iff (monicQuadratic_monicOfDegree _)]
    constructor
    · rintro ⟨r,hr⟩
      rw [← monicQuadratic_square] at hr
      have he := congrArg quadraticCoeffs hr
      simp only [quadraticCoeffs_monicQuadratic, Prod.mk.injEq] at he
      rw [he.1,he.2]
      ring
    · intro h
      let r := -a / 2
      have ha : a = -2 * r := by dsimp [r]; field_simp
      have hb : b = r ^ 2 := by dsimp [r]; field_simp; linear_combination -h
      exact ⟨r,by rw [← monicQuadratic_square,← ha,← hb]⟩
  simpa using not_congr h

theorem shift_relation_expansion (x : Coords L) :
    (X - C (x 0)) * monicQuadratic (x 2,x 3) +
      (X - C (x 1)) * monicQuadratic (x 4,x 5) - counterexampleShift L =
    C (rel2 x) * X ^ 2 + C (rel1 x) * X + C (rel0 x) := by
  simp only [monicQuadratic, counterexampleShift, rel2, rel1, rel0,
    map_add, map_neg, map_sub, map_mul, map_one]
  ring

theorem shift_relation_iff (x : Coords L) :
    (X - C (x 0)) * monicQuadratic (x 2,x 3) +
      (X - C (x 1)) * monicQuadratic (x 4,x 5) = counterexampleShift L ↔
    rel2 x = 0 ∧ rel1 x = 0 ∧ rel0 x = 0 := by
  rw [← sub_eq_zero, shift_relation_expansion]
  constructor
  · intro h
    have h2 := congrArg (fun p : L[X] => p.coeff 2) h
    have h1 := congrArg (fun p : L[X] => p.coeff 1) h
    have h0 := congrArg (fun p : L[X] => p.coeff 0) h
    exact ⟨by simpa [coeff_C_mul_X_pow] using h2,
      by simpa [coeff_C_mul_X_pow] using h1, by simpa [coeff_C_mul_X_pow] using h0⟩
  · rintro ⟨h2,h1,h0⟩
    simp [h2,h1,h0]

/-- The principal open's field points are exactly the four polynomials
counted in the verified positive-bidegree point count. -/
noncomputable def literalPointEquiv (h₂ : (2 : L) ≠ 0) :
    OpenPoints L ≃ PositivePolynomialLocus L := by
  apply Equiv.trans _ positiveLiteralEquiv
  exact {
    toFun := fun w => ⟨((w.val.val 0,w.val.val 1),
        monicQuadratic (w.val.val 2,w.val.val 3), monicQuadratic (w.val.val 4,w.val.val 5)),by
      obtain ⟨hD₁,hD₂⟩ := mul_ne_zero_iff.mp (isUnit_iff_ne_zero.mp w.property)
      exact ⟨monicQuadratic_monicOfDegree _,monicQuadratic_monicOfDegree _,
        (monicQuadratic_squarefree_iff h₂ _ _).mpr hD₁,
        (monicQuadratic_squarefree_iff h₂ _ _).mpr hD₂,
        (shift_relation_iff _).mpr w.val.property⟩⟩
    invFun := fun w => by
      let x : Coords L := ![w.val.1.1,w.val.1.2,w.val.2.1.coeff 1,w.val.2.1.coeff 0,
        w.val.2.2.coeff 1,w.val.2.2.coeff 0]
      have hq₁ : monicQuadratic (x 2,x 3) = w.val.2.1 :=
        monicQuadratic_quadraticCoeffs w.property.1
      have hq₂ : monicQuadratic (x 4,x 5) = w.val.2.2 :=
        monicQuadratic_quadraticCoeffs w.property.2.1
      refine ⟨⟨x,(shift_relation_iff x).mp ?_⟩,?_⟩
      · rw [hq₁,hq₂]
        exact w.property.2.2.2.2
      · exact isUnit_iff_ne_zero.mpr (mul_ne_zero
          ((monicQuadratic_squarefree_iff h₂ _ _).mp (by rw [hq₁]; exact w.property.2.2.1))
          ((monicQuadratic_squarefree_iff h₂ _ _).mp (by rw [hq₂]; exact w.property.2.2.2.1)))
    left_inv := by intro w; apply Subtype.ext; apply Subtype.ext; funext i
                   fin_cases i <;> simp [monicQuadratic, coeff_X_pow]
    right_inv := by
      intro w
      apply Subtype.ext
      exact Prod.ext rfl (Prod.ext (monicQuadratic_quadraticCoeffs w.property.1)
        (monicQuadratic_quadraticCoeffs w.property.2.1)) }

theorem literalPointEquiv_discr (h₂ : (2 : L) ≠ 0) (x : OpenPoints L) :
    ((literalPointEquiv h₂ x).val.2.1).discr * ((literalPointEquiv h₂ x).val.2.2).discr =
      discr x.val.val := by
  change (monicQuadratic (x.val.val 2,x.val.val 3)).discr *
    (monicQuadratic (x.val.val 4,x.val.val 5)).discr = _
  rw [monicQuadratic_discr,monicQuadratic_discr]
  rfl

variable {K : Type*} [CommRing K] [Algebra K L]

/-- Over an algebraically closed field of odd characteristic the two
geometric points are precisely the two sign-related lifts. -/
theorem geometricFiber_two [IsAlgClosed L] (h₂ : (2 : L) ≠ 0) (x : OpenHom K L) :
    ∃ f : CoverHom x, pointSign f ≠ f ∧ ∀ g : CoverHom x, g = f ∨ g = pointSign f := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (discr (openPointsEquiv x).val.val) (n := 2)
    (by decide)
  let f := (coverRootEquiv x).symm ⟨z,hz⟩
  refine ⟨f,pointSign_ne_self (isUnit_iff_ne_zero.mpr h₂) f,?_⟩
  intro g
  have he : (coverRootEquiv x g).val ^ 2 = (coverRootEquiv x f).val ^ 2 :=
    (coverRootEquiv x g).property.trans (coverRootEquiv x f).property.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact Or.inl ((coverRootEquiv x).injective (Subtype.ext h))
  · exact Or.inr ((coverRootEquiv x).injective (Subtype.ext (h.trans (pointSign_root f).symm)))

end Fields

end OddTwin.Prop69PositiveMarkKummerEtale
