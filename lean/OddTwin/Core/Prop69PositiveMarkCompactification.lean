module

public import OddTwin.Core.Prop69EquivariantProjectiveClosure

/-!
# The actual positive-(1,1) Kummer compactification

The finite filtration is generated in degree one by 1, the six
coefficient coordinates, the inverse discriminant product, and the
Kummer root. The graded algebra is the image homogenization algebra
(rather than an unsaturated list of projective equations). The proof
identifies its standard open with the *original* cover scheme and
extends the actual deck transformation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69PositiveMarkEtaleSite
open OddTwin.Prop69AffineProjectiveClosure

namespace OddTwin.Prop69PositiveMarkCompactification

noncomputable section

universe u

variable (K : Type u) [CommRing K]

/-- The literal scalar map of the cover, through the localization. -/
def coverScalar : K →+* CoverRing K :=
  (algebraMap (OpenRing K) (CoverRing K)).comp (baseMap K)

local instance coverAlgebra : Algebra K (CoverRing K) := (coverScalar K).toAlgebra

def rawToCover : RawRing K →+* CoverRing K :=
  (algebraMap (OpenRing K) (CoverRing K)).comp (algebraMap (RawRing K) (OpenRing K))

/-- The six inherited affine coordinates on the Kummer cover. -/
def liftedCoordinate (i : Fin 6) : CoverRing K := rawToCover K (coord K i)

/-- The inverse of the cofactor discriminant product. -/
def liftedInverse : CoverRing K :=
  algebraMap (OpenRing K) (CoverRing K)
    (IsLocalization.Away.invSelf (S := OpenRing K) (discriminantProduct K))

/-- The original Kummer deck endomorphism viewed over the scalar ring. -/
def signOverBase : CoverRing K →ₐ[K] CoverRing K where
  __ := (coverSignHom K).toRingHom
  commutes' k := (coverSignHom K).commutes (baseMap K k)

theorem signOverBase_involutive : Function.Involutive (signOverBase K) :=
  fun a => DFunLike.congr_fun (coverSignHom_sq (K := K)) a

@[simp] theorem signOverBase_coord (i : Fin 6) :
    signOverBase K (liftedCoordinate K i) = liftedCoordinate K i :=
  (coverSignHom K).commutes _

@[simp] theorem signOverBase_inverse :
    signOverBase K (liftedInverse K) = liftedInverse K :=
  (coverSignHom K).commutes _

@[simp] theorem signOverBase_root : signOverBase K (coverRoot K) = -coverRoot K :=
  coverSignHom_root

/-- Eight nonconstant coordinates, with a literal finite index. -/
def affineVariables : Set (CoverRing K) :=
  insert (coverRoot K) (insert (liftedInverse K) (Set.range (liftedCoordinate K)))

theorem affineVariables_finite : (affineVariables K).Finite :=
  ((Set.finite_range _).insert _).insert _

theorem coordinate_mem_variables (i : Fin 6) : liftedCoordinate K i ∈ affineVariables K :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))

/-- The actual coefficient, inverse, and Kummer-root coordinates generate
the full original cover algebra, not a new covering defined by a point-set condition. -/
theorem adjoin_affineVariables : Algebra.adjoin K (affineVariables K) = ⊤ := by
  let B := Algebra.adjoin K (affineVariables K)
  have hc : ∀ i, liftedCoordinate K i ∈ B :=
    fun i => Algebra.subset_adjoin (coordinate_mem_variables K i)
  have hv : liftedInverse K ∈ B :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hz : coverRoot K ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hraw : ∀ x, rawToCover K x ∈ B := by
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (R := MvPolynomial (Fin 6) K) x
    let f := (rawToCover K).comp (Ideal.Quotient.mk (relationIdeal K))
    change f p ∈ B
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap K (CoverRing K) c ∈ B
      exact B.algebraMap_mem c
    | add p q hp hq =>
      rw [map_add]
      exact B.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact B.mul_mem hp (hc i)
  have hopen : ∀ a : OpenRing K, algebraMap (OpenRing K) (CoverRing K) a ∈ B := by
    intro a
    let δ := discriminantProduct K
    let v := IsLocalization.Away.invSelf (S := OpenRing K) δ
    let d := algebraMap (RawRing K) (OpenRing K) δ
    obtain ⟨n,r,ha⟩ := IsLocalization.Away.surj δ a
    have hmul : d * v = 1 := IsLocalization.Away.mul_invSelf δ
    have he : a = algebraMap (RawRing K) (OpenRing K) r * v ^ n := calc
      a = a * (d * v) ^ n := by rw [hmul, one_pow, mul_one]
      _ = (a * d ^ n) * v ^ n := by rw [mul_pow, mul_assoc]
      _ = _ := by rw [ha]
    rw [he, map_mul, map_pow]
    exact B.mul_mem (hraw r) (B.pow_mem hv n)
  change B = ⊤
  suffices ∀ x : CoverRing K, x ∈ B from eq_top_iff.mpr (fun x _ => this x)
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective (g := Prop69QuadraticEtale.equation (openDiscr K)) x
  rw [← AdjoinRoot.aeval_eq]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact B.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact B.mul_mem (hopen a) (B.pow_mem hz n)

/-- The literal finite generating module for the homogenization, including 1. -/
def window : Submodule K (CoverRing K) := Submodule.span K (insert 1 (affineVariables K))

theorem window_one : (1 : CoverRing K) ∈ window K :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem window_fg : (window K).FG := Submodule.fg_span ((affineVariables_finite K).insert _)

theorem window_adjoin : Algebra.adjoin K (window K : Set (CoverRing K)) = ⊤ := by
  rw [window, Algebra.adjoin_span, Algebra.adjoin_insert_one, adjoin_affineVariables]

theorem window_sign_stable : ∀ a ∈ window K, signOverBase K a ∈ window K := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · rw [map_one]
      exact window_one K
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · rw [signOverBase_root]
      exact (window K).neg_mem (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨i,rfl⟩
    · rw [signOverBase_inverse]
      exact Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [signOverBase_coord]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (coordinate_mem_variables K i))
  | zero =>
    rw [map_zero]
    exact (window K).zero_mem
  | add a b ha hb ia ib =>
    rw [map_add]
    exact (window K).add_mem ia ib
  | smul k a ha ih =>
    change signOverBase K (coverScalar K k * a) ∈ window K
    have hs : signOverBase K (coverScalar K k) = coverScalar K k := (signOverBase K).commutes k
    rw [map_mul, hs]
    exact (window K).smul_mem k ih

/-- The genuine proper projective scheme containing the original affine cover. -/
abbrev CompactModel : Scheme := Model (window K)

def compactToBase : CompactModel K ⟶ Spec (CommRingCat.of K) := modelToBase (window K)

theorem compactToBase_proper : IsProper (compactToBase K) :=
  modelToBase_proper (window K) (window_fg K)

def compactOpenImmersion : CoverScheme K ⟶ CompactModel K :=
  chartImmersion (window K) (window_one K) (window_adjoin K)

theorem compactOpen_isOpenImmersion : IsOpenImmersion (compactOpenImmersion K) :=
  chartImmersion_open (window K) (window_one K) (window_adjoin K)

theorem compactOpen_dense : DenseRange (compactOpenImmersion K) := by
  rw [DenseRange, compactOpenImmersion, chartImmersion_range]
  exact chart_dense (window K) (window_one K)

theorem compactOpen_over_base :
    compactOpenImmersion K ≫ compactToBase K = projection K ≫ structureMap K := by
  rw [compactOpenImmersion, compactToBase, chartImmersion_over_base]
  unfold projection structureMap Prop69QuadraticEtale.projection
  rw [← Spec.map_comp]
  rfl

abbrev CompactBoundary : Scheme := Boundary (window K) (window_one K)

def compactBoundaryImmersion : CompactBoundary K ⟶ CompactModel K :=
  boundaryImmersion (window K) (window_one K)

theorem compactBoundary_isClosedImmersion : IsClosedImmersion (compactBoundaryImmersion K) :=
  boundaryImmersion_closed (window K) (window_one K)

theorem compactBoundary_exact :
    Set.range (compactBoundaryImmersion K) = (Set.range (compactOpenImmersion K))ᶜ :=
  boundaryImmersion_range (window K) (window_one K) (window_adjoin K)

def compactDeck : CompactModel K ⟶ CompactModel K :=
  modelAction (window K) (signOverBase K) (window_sign_stable K) (signOverBase_involutive K)

theorem compactDeck_square : compactDeck K ≫ compactDeck K = 𝟙 _ :=
  modelAction_square (window K) (signOverBase K) (window_sign_stable K) (signOverBase_involutive K)

theorem compactDeck_over_base : compactDeck K ≫ compactToBase K = compactToBase K :=
  modelAction_over_base (window K) (signOverBase K)
    (window_sign_stable K) (signOverBase_involutive K)

theorem compactDeck_restricts :
    compactOpenImmersion K ≫ compactDeck K = deck K ≫ compactOpenImmersion K :=
  chartImmersion_action_commutes (window K) (signOverBase K)
    (window_sign_stable K) (signOverBase_involutive K) (window_one K) (window_adjoin K)

def compactBoundaryDeck : CompactBoundary K ⟶ CompactBoundary K :=
  boundaryAction (window K) (signOverBase K) (window_sign_stable K)
    (signOverBase_involutive K) (window_one K)

theorem compactBoundaryDeck_square : compactBoundaryDeck K ≫ compactBoundaryDeck K = 𝟙 _ :=
  boundaryAction_square (window K) (signOverBase K) (window_sign_stable K)
    (signOverBase_involutive K) (window_one K)

theorem compactBoundaryDeck_commutes :
    compactBoundaryDeck K ≫ compactBoundaryImmersion K =
      compactBoundaryImmersion K ≫ compactDeck K :=
  boundaryAction_commutes (window K) (signOverBase K) (window_sign_stable K)
    (signOverBase_involutive K) (window_one K)

end

end OddTwin.Prop69PositiveMarkCompactification
