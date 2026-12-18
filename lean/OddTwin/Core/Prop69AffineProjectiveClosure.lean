module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# A projective model of a finitely generated affine algebra

For a finite module of generators `W ⊆ A` containing `1`, the
homogenization algebra has degree-`n` piece `W ^ n`. The element given by
`1` in degree one is the homogenizer. This realizes an actual Proj
model and identifies its standard open with Spec A.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped DirectSum

namespace OddTwin.Prop69AffineProjectiveClosure

noncomputable section

universe u

variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
variable (W : Submodule K A)

/-- The graded algebra of the degree filtration determined by `W`. -/
abbrev Homogenized := ⨁ n : ℕ, ↥(W ^ n)

instance homogenizedAddCommGroup : AddCommGroup (Homogenized W) :=
  DirectSum.instAddCommGroup (β := fun n : ℕ => ↥(W ^ n : Submodule K A))

/-- The original coefficient inserted in its homogeneous degree. -/
def homogeneous (n : ℕ) : (W ^ n : Submodule K A) →ₗ[K] Homogenized W :=
  DirectSum.lof K ℕ (fun n => ↥(W ^ n)) n

@[simp] theorem homogeneous_apply (n : ℕ) (x : (W ^ n : Submodule K A)) :
    homogeneous W n x = DirectSum.of _ n x := rfl

/-- The homogeneous pieces as internal submodules of the graded algebra. -/
def piece (n : ℕ) : Submodule K (Homogenized W) := LinearMap.range (homogeneous W n)

theorem homogeneous_mem_piece (n : ℕ) (x : (W ^ n : Submodule K A)) :
    homogeneous W n x ∈ piece W n := ⟨x, rfl⟩

@[simp] theorem of_mem_piece (n : ℕ) (x : (W ^ n : Submodule K A)) :
    DirectSum.of _ n x ∈ piece W n := homogeneous_mem_piece W n x

instance : SetLike.GradedMonoid (piece W) where
  one_mem := ⟨GradedMonoid.GOne.one (A := fun n : ℕ => ↥(W ^ n : Submodule K A)), rfl⟩
  mul_mem i j x y hx hy := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨GradedMonoid.GMul.mul (A := fun n : ℕ => ↥(W ^ n : Submodule K A)) a b,
      (DirectSum.of_mul_of (A := fun n : ℕ => ↥(W ^ n : Submodule K A)) a b).symm⟩

def toPiece (n : ℕ) : (W ^ n : Submodule K A) →+ piece W n :=
  ((homogeneous W n).codRestrict (piece W n) (homogeneous_mem_piece W n)).toAddMonoidHom

def fromPiece (n : ℕ) : piece W n →+ (W ^ n : Submodule K A) :=
  (DFinsupp.evalAddMonoidHom n).comp (AddSubmonoidClass.subtype (piece W n))

@[simp] theorem fromPiece_toPiece (n : ℕ) (x : (W ^ n : Submodule K A)) :
    fromPiece W n (toPiece W n x) = x := by
  change (DirectSum.of (fun i : ℕ => ↥(W ^ i : Submodule K A)) n x) n = x
  exact DirectSum.of_eq_same (β := fun i : ℕ => ↥(W ^ i : Submodule K A)) n x

@[simp] theorem toPiece_fromPiece (n : ℕ) (x : piece W n) :
    toPiece W n (fromPiece W n x) = x := by
  rcases x with ⟨x,⟨a,rfl⟩⟩
  change toPiece W n (fromPiece W n (toPiece W n a)) = toPiece W n a
  rw [fromPiece_toPiece]

instance instPieceGraded : GradedRing (piece W) where
  decompose' := DirectSum.map (toPiece W)
  left_inv := by
    have h : (DirectSum.coeAddMonoidHom (piece W)).comp
        (DirectSum.map (toPiece W)) = AddMonoidHom.id _ := by
      ext n x : 2
      simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.id_apply]
      rfl
    exact DFunLike.congr_fun h
  right_inv := by
    have h : (DirectSum.map (toPiece W)).comp
        (DirectSum.coeAddMonoidHom (piece W)) = AddMonoidHom.id _ := by
      ext n x : 2
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.id_apply]
      rcases x with ⟨a,⟨b,rfl⟩⟩
      simp only [homogeneous_apply, DirectSum.map_of]
      rfl
    exact DFunLike.congr_fun h

/-- Evaluation at the homogenizer value 1, before localizing. -/
def evaluate : Homogenized W →ₐ[K] A := DirectSum.coeAlgHom (fun n => W ^ n)

@[simp] theorem evaluate_of (n : ℕ) (x : (W ^ n : Submodule K A)) :
    evaluate W (DirectSum.of _ n x) = x := DirectSum.coeAlgHom_of _ _ _

theorem evaluate_injOn_piece (n : ℕ) : Set.InjOn (evaluate W) (piece W n : Set (Homogenized W)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  simp only [homogeneous_apply,evaluate_of] at h ⊢
  exact congrArg (DirectSum.of (fun n => ↥(W ^ n)) n) (Subtype.ext h)

variable (oneW : (1 : A) ∈ W)

/-- The degree-one copy of the coefficient 1. -/
def homogenizer : Homogenized W :=
  DirectSum.of _ 1 ⟨1, by simpa only [pow_one] using oneW⟩

theorem homogenizer_mem : homogenizer W oneW ∈ piece W 1 := of_mem_piece _ _ _

@[simp] theorem evaluate_homogenizer : evaluate W (homogenizer W oneW) = 1 := by
  simp only [homogenizer, evaluate_of]

/-- Evaluation on the standard affine chart, taking a degree-zero fraction
`a/tⁿ` to the original coefficient of `a`. -/
def chartEvaluation : Away (piece W) (homogenizer W oneW) →+* A :=
  (Localization.awayLift (evaluate W).toRingHom (homogenizer W oneW)
    (by change IsUnit (evaluate W (homogenizer W oneW)); rw [evaluate_homogenizer]; exact isUnit_one)).comp
    (algebraMap (Away (piece W) (homogenizer W oneW))
      (Localization.Away (homogenizer W oneW)))

@[simp] theorem chartEvaluation_mk (n : ℕ) (x : Homogenized W)
    (hx : x ∈ piece W (n • (1 : ℕ))) :
    chartEvaluation W oneW (Away.mk (piece W) (homogenizer_mem W oneW) n x hx) =
      evaluate W x := by
  have hv : (evaluate W).toRingHom (homogenizer W oneW) * 1 = 1 := by
    change evaluate W (homogenizer W oneW) * 1 = 1
    rw [evaluate_homogenizer, one_mul]
  change Localization.awayLift (evaluate W).toRingHom _
      (isUnit_iff_exists_inv.mpr ⟨(1 : A), hv⟩)
      (Localization.mk x ⟨homogenizer W oneW ^ n, n, rfl⟩) = _
  rw [Localization.awayLift_mk _ _ _ _ hv n, one_pow, mul_one]
  rfl

theorem chartEvaluation_injective :
    Function.Injective (chartEvaluation W oneW) := by
  intro x y h
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (piece W) (homogenizer_mem W oneW) x
  obtain ⟨m,b,hb,rfl⟩ := Away.mk_surjective (piece W) (homogenizer_mem W oneW) y
  simp only [chartEvaluation_mk] at h
  have ht : ∀ k, homogenizer W oneW ^ k ∈ piece W (k • (1 : ℕ)) :=
    fun k => SetLike.pow_mem_graded k (homogenizer_mem W oneW)
  have hn : a * homogenizer W oneW ^ m ∈ piece W (n + m) := by
    simpa only [nsmul_one, Nat.cast_id] using SetLike.mul_mem_graded ha (ht m)
  have hm : b * homogenizer W oneW ^ n ∈ piece W (n + m) := by
    simpa only [nsmul_one, Nat.cast_id, Nat.add_comm m n] using SetLike.mul_mem_graded hb (ht n)
  have heq := evaluate_injOn_piece W (n + m) hn hm (by
    simp only [map_mul, map_pow, evaluate_homogenizer, one_pow, mul_one]
    exact h)
  apply HomogeneousLocalization.val_injective (Submonoid.powers (homogenizer W oneW))
  simp only [Away.val_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simpa only [Submonoid.coe_one, mul_one, mul_comm] using heq⟩

theorem chartEvaluation_surjective (hW : Algebra.adjoin K (W : Set A) = ⊤) :
    Function.Surjective (chartEvaluation W oneW) := by
  let f := chartEvaluation W oneW
  let image : Subalgebra K A := {
    __ := f.range
    algebraMap_mem' := by
      intro k
      let c := algebraMap K (Homogenized W) k
      have hc : c ∈ piece W (0 • (1 : ℕ)) := by
        simpa only [zero_nsmul] using SetLike.algebraMap_mem_graded (piece W) k
      exact ⟨Away.mk (piece W) (homogenizer_mem W oneW) 0 c hc, by
        change chartEvaluation W oneW _ = _
        rw [chartEvaluation_mk, AlgHom.commutes]⟩ }
  have hle : Algebra.adjoin K (W : Set A) ≤ image := by
    apply Algebra.adjoin_le
    intro a ha
    let x : (W ^ 1 : Submodule K A) := ⟨a, by change a ∈ W at ha; simpa only [pow_one] using ha⟩
    exact ⟨Away.mk (piece W) (homogenizer_mem W oneW) 1 (DirectSum.of _ 1 x)
      (of_mem_piece W 1 x), by simp only [f, chartEvaluation_mk, evaluate_of]; rfl⟩
  rw [hW] at hle
  exact fun a => hle (show a ∈ (⊤ : Subalgebra K A) from trivial)


/-- The standard affine chart ring is the actual original algebra. -/
def chartEquiv (hW : Algebra.adjoin K (W : Set A) = ⊤) :
    Away (piece W) (homogenizer W oneW) ≃+* A :=
  RingEquiv.ofBijective (chartEvaluation W oneW)
    ⟨chartEvaluation_injective W oneW, chartEvaluation_surjective W oneW hW⟩

theorem gradeZero_scalar_surjective : Function.Surjective (algebraMap K (piece W 0)) := by
  rintro ⟨a,⟨x,rfl⟩⟩
  have hx : (x : A) ∈ (1 : Submodule K A) := by simpa only [pow_zero] using x.property
  rw [Submodule.one_eq_span] at hx
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hx
  rw [Algebra.smul_def, mul_one] at hk
  refine ⟨k, Subtype.ext ?_⟩
  apply evaluate_injOn_piece W 0
    (algebraMap K (piece W 0) k).property (homogeneous_mem_piece W 0 x)
  rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes, homogeneous_apply, evaluate_of]
  exact hk

theorem adjoin_degree_one : Algebra.adjoin K (piece W 1 : Set (Homogenized W)) = ⊤ := by
  let B := Algebra.adjoin K (piece W 1 : Set (Homogenized W))
  change B = ⊤
  have hmono : ∀ n (a : (W ^ n : Submodule K A)), homogeneous W n a ∈ B := by
    intro n
    induction n with
    | zero =>
      intro a
      obtain ⟨c,hc⟩ := gradeZero_scalar_surjective W
        ⟨homogeneous W 0 a, homogeneous_mem_piece W 0 a⟩
      have he : algebraMap K (Homogenized W) c = homogeneous W 0 a :=
        congrArg Subtype.val hc
      rw [← he]
      exact B.algebraMap_mem c
    | succ n ih =>
      rintro ⟨a,ha⟩
      have ha' : a ∈ W ^ n * W := by rwa [← pow_succ]
      have hh (b : A) (hb : b ∈ W ^ n * W) :
          homogeneous W (n + 1) ⟨b, by rwa [pow_succ]⟩ ∈ B := by
        induction hb using Submodule.mul_induction_on' with
        | mem_mul_mem b hb c hc =>
          let x : (W ^ n : Submodule K A) := ⟨b,hb⟩
          let y : (W ^ 1 : Submodule K A) := ⟨c, by rwa [pow_one]⟩
          have h := B.mul_mem (ih x)
            (Algebra.subset_adjoin (R := K) (homogeneous_mem_piece W 1 y) :
              homogeneous W 1 y ∈ B)
          rw [homogeneous_apply, homogeneous_apply,
            DirectSum.of_mul_of (A := fun i : ℕ => ↥(W ^ i : Submodule K A))] at h
          have he : GradedMonoid.GMul.mul (A := fun i : ℕ => ↥(W ^ i : Submodule K A)) x y =
              (⟨b * c, by rw [pow_succ]; exact Submodule.mul_mem_mul hb hc⟩ :
                (W ^ (n + 1) : Submodule K A)) := Subtype.ext rfl
          rw [he] at h
          exact h
        | add b hb c hc ihb ihc =>
          let x : (W ^ (n + 1) : Submodule K A) := ⟨b, by rwa [pow_succ]⟩
          let y : (W ^ (n + 1) : Submodule K A) := ⟨c, by rwa [pow_succ]⟩
          change (homogeneous W (n + 1)) (x + y) ∈ B
          rw [map_add]
          exact B.add_mem ihb ihc
      exact hh a ha'
  suffices ∀ x : Homogenized W, x ∈ B from eq_top_iff.mpr (fun x _ => this x)
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact B.zero_mem
  | of n a => exact hmono n a
  | add a b ha hb => exact B.add_mem ha hb

theorem homogenized_finiteType (hW : W.FG) : Algebra.FiniteType K (Homogenized W) := by
  have hs : (W ^ 1 : Submodule K A).FG := by rwa [pow_one]
  let _ : Module.Finite K (W ^ 1 : Submodule K A) := Module.Finite.of_fg hs
  obtain ⟨s,hs⟩ : (piece W 1).FG := Submodule.fg_range (homogeneous W 1)
  refine ⟨s,?_⟩
  rw [← Algebra.adjoin_span, hs, adjoin_degree_one]

/-- The actual projective scheme defined by the homogenized algebra. -/
abbrev Model : Scheme := Proj (piece W)

/-- Its structural morphism to the original scalar base. -/
def modelToBase : Model W ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (piece W) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (piece W 0)))

theorem modelToBase_proper (hW : W.FG) : IsProper (modelToBase W) := by
  let _ := homogenized_finiteType W hW
  let _ : IsScalarTower K (piece W 0) (Homogenized W) := by
    constructor
    intro k a b
    change (k • (a : Homogenized W)) * b = k • ((a : Homogenized W) * b)
    exact smul_mul_assoc k (a : Homogenized W) b
  let _ : Algebra.FiniteType (piece W 0) (Homogenized W) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K (piece W 0) (Homogenized W)
  let r : CommRingCat.of K ⟶ CommRingCat.of (piece W 0) :=
    CommRingCat.ofHom (algebraMap K (piece W 0))
  have hr : r.hom.Finite := RingHom.Finite.of_surjective r.hom
    (show Function.Surjective r.hom from gradeZero_scalar_surjective W)
  let _ : IsFinite (Spec.map r) := (IsFinite.SpecMap_iff r).mpr hr
  change IsProper (Proj.toSpecZero (piece W) ≫ Spec.map r)
  infer_instance

/-- The actual affine scheme maps by an isomorphism onto the standard open of the model. -/
def chartImmersion (hW : Algebra.adjoin K (W : Set A) = ⊤) :
    Spec (CommRingCat.of A) ⟶ Model W :=
  Spec.map (CommRingCat.ofHom (chartEquiv W oneW hW).toRingHom) ≫
    Proj.awayι (piece W) (homogenizer W oneW) (homogenizer_mem W oneW) (by decide)

theorem chartImmersion_open (hW : Algebra.adjoin K (W : Set A) = ⊤) :
    IsOpenImmersion (chartImmersion W oneW hW) := by
  change IsOpenImmersion (Spec.map (chartEquiv W oneW hW).toCommRingCatIso.hom ≫ _)
  infer_instance

theorem chartImmersion_range (hW : Algebra.adjoin K (W : Set A) = ⊤) :
    Set.range (chartImmersion W oneW hW) =
      (Proj.basicOpen (piece W) (homogenizer W oneW) : Set (Model W)) := by
  let _ := chartImmersion_open W oneW hW
  rw [← Scheme.Hom.coe_opensRange]
  congr 1
  change (Spec.map (chartEquiv W oneW hW).toCommRingCatIso.hom ≫ _).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

theorem chartImmersion_over_base (hW : Algebra.adjoin K (W : Set A) = ⊤) :
    chartImmersion W oneW hW ≫ modelToBase W =
      Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  unfold chartImmersion modelToBase
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  have hc : algebraMap K (Homogenized W) c ∈ piece W 0 :=
    SetLike.algebraMap_mem_graded (piece W) c
  change chartEvaluation W oneW
    (HomogeneousLocalization.fromZeroRingHom _ _ (algebraMap K (piece W 0) c)) =
    algebraMap K A c
  have he : HomogeneousLocalization.fromZeroRingHom (piece W)
        (Submonoid.powers (homogenizer W oneW)) (algebraMap K (piece W 0) c) =
      Away.mk (piece W) (homogenizer_mem W oneW) 0 (algebraMap K (Homogenized W) c) hc := by
    rfl
  rw [he, chartEvaluation_mk, AlgHom.commutes]


/-- The homogenizer shifts coefficients one degree and is a non-zero-divisor. -/
theorem homogenizer_mul_injective :
    Function.Injective (fun x : Homogenized W => homogenizer W oneW * x) := by
  intro x y h
  apply DirectSum.ext
  intro n
  apply Subtype.ext
  have he := congrArg (fun z : Homogenized W => (z (1 + n) : A)) h
  let e : (W ^ 1 : Submodule K A) := ⟨1, by simpa only [pow_one] using oneW⟩
  change
    ((DirectSum.of _ 1 e * x : Homogenized W) (1 + n) : A) =
    ((DirectSum.of _ 1 e * y : Homogenized W) (1 + n) : A) at he
  rw [DirectSum.coe_of_mul_apply_add, DirectSum.coe_of_mul_apply_add] at he
  exact (one_mul (x n : A)).symm.trans (he.trans (one_mul (y n : A)))

set_option backward.isDefEq.respectTransparency false in
/-- The standard open is dense, even if the original ring has zero divisors. -/
theorem chart_dense :
    Dense (Proj.basicOpen (piece W) (homogenizer W oneW) : Set (Model W)) := by
  classical
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  have hB : TopologicalSpace.Opens.IsBasis
      (Set.range (Proj.basicOpen (piece W))) := Proj.isBasis_basicOpen (piece W)
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,ha,hle⟩ := hB.exists_subset_of_mem_open hx hU
  have ha' : a ∉ x.asHomogeneousIdeal.toIdeal := ha
  have hnil : ¬ IsNilpotent a := fun hn =>
    ha' (nilpotent_iff_mem_prime.mp hn x.asHomogeneousIdeal.toIdeal x.isPrime)
  let t := homogenizer W oneW
  have hmul (n : ℕ) : Function.Injective (fun z : Homogenized W => t ^ n * z) := by
    induction n with
    | zero => intro z w h; simpa only [pow_zero, one_mul] using h
    | succ n hn =>
      simpa only [Function.comp_def, pow_succ, mul_assoc] using hn.comp (homogenizer_mul_injective W oneW)
  have hnt : ¬ IsNilpotent (t * a) := by
    rintro ⟨n,hn⟩
    rw [mul_pow] at hn
    exact hnil ⟨n, hmul n (hn.trans (mul_zero _).symm)⟩
  rw [nilpotent_iff_mem_prime] at hnt
  push Not at hnt
  obtain ⟨P,hP,hnot⟩ := hnt
  let Q := P.homogeneousCore (piece W)
  have hnotQ : t * a ∉ Q := fun hh => hnot (P.toIdeal_homogeneousCore_le _ hh)
  have hnotT : t ∉ Q := fun hh => hnotQ (Q.toIdeal.mul_mem_right _ hh)
  have hnotA : a ∉ Q := fun hh => hnotQ (Q.toIdeal.mul_mem_left _ hh)
  let y : ProjectiveSpectrum (piece W) :=
    ⟨Q, hP.homogeneousCore (𝒜 := piece W), fun hh =>
      hnotT (hh (HomogeneousIdeal.mem_irrelevant_of_mem (piece W)
        (show 0 < (1 : ℕ) by decide) (homogenizer_mem W oneW)))⟩
  exact ⟨y, hle hnotA, hnotT⟩

/-- The reduced closed complement of the standard open. -/
def boundaryClosed : TopologicalSpace.Closeds (Model W) :=
  ⟨(Proj.basicOpen (piece W) (homogenizer W oneW) : Set (Model W))ᶜ,
    (Proj.basicOpen (piece W) (homogenizer W oneW)).isOpen.isClosed_compl⟩

/-- The genuine ideal sheaf cutting out the reduced closed boundary. -/
def boundaryIdeal : (Model W).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (boundaryClosed W oneW)

abbrev Boundary : Scheme := (boundaryIdeal W oneW).subscheme

def boundaryImmersion : Boundary W oneW ⟶ Model W := (boundaryIdeal W oneW).subschemeι

theorem boundaryImmersion_closed : IsClosedImmersion (boundaryImmersion W oneW) := by
  unfold boundaryImmersion
  infer_instance

theorem boundaryImmersion_range (hW : Algebra.adjoin K (W : Set A) = ⊤) :
    Set.range (boundaryImmersion W oneW) = (Set.range (chartImmersion W oneW hW))ᶜ := by
  rw [boundaryImmersion, Scheme.IdealSheafData.range_subschemeι, boundaryIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, chartImmersion_range]
  rfl

end

end OddTwin.Prop69AffineProjectiveClosure
