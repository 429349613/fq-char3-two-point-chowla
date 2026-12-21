import OddTwin.AllFiniteFields
import Mathlib

/-! Compatibility with the frozen first-variable square task.
https://www.goldbach.tech/api/v1/tasks/L-twin-primes-oddtwin-eight-box-first-variable-square
SHA-256 of the statement: 5053e8090de0538c34f170cc4eeadca3937ebef36043a5acfa7a277697577ca9
-/
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
namespace EightBoxInterfaces

def DeskFirstVariable : Prop := (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    ¬ (e ≤ dY ∨ refl) →
    ∀ lam : ℝ → ℕ → ℕ → ℝ, (∀ κ n, lam κ n 0 = 1) →
    (∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let minGe := fun (n : ℕ) (d : ℝ) (f : Multiset ℕ → ℝ) (m : Multiset ℕ) =>
      if ∀ x ∈ m, d * (n:ℝ) < (x:ℝ) then f m else 0
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    let sq := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∑ V : Finset ↥(labels m),
        if Disjoint V U ∧ mass n m V ≤ R/2 then
          (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0)^2
    let T := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card * sq κ n m U else 0
    let X := fun n : ℕ => Zc n c (Set.Ico a b)
    let Y := fun n : ℕ => minGe n dY (Zc n c (Set.Ico l e))
    let raw := fun (n : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m), if mass n m S ∈ Set.Ico a b then
        (mass n m S-c) * (-1:ℝ)^S.card else 0
    let changed := fun (n : ℕ) (m : Multiset ℕ) => X n m - w * raw n m
    let cut := fun n : ℕ => minGe n dX (changed n)
    vanish (fun κ n s h => emp κ n s h (X n) (Y n) - emp κ n s h (cut n) (T κ n))
)

open scoped Classical Polynomial
open Filter Polynomial OddTwin OddTwin.AsymmetricRough OddTwin.Mark OddTwin.Certs
open OddTwin.AllOddExistenceClosure OddTwin.RoughDiscrepancy OddTwin.AllOddExistenceBridge
noncomputable section
variable (F : Type) [Field F] [Fintype F]

private def encode (n : ℕ) (x : Fin n → F) : F[X] :=
  X^n + ∑ i : Fin n, C (x i) * X^(i:ℕ)

private def coords (n : ℕ) : (Fin n → F) ≃ M F n :=
  (degreeLTEquiv F n).symm.toEquiv.trans (monicEquivDegreeLT (R := F) n).symm

omit [Fintype F] in
private theorem coords_val (n : ℕ) (x : Fin n → F) : (coords F n x).val = encode F n x := by
  change X^n + (∑ i : Fin n, monomial (i:ℕ) (x i)) = _
  simp only [encode, C_mul_X_pow_eq_monomial]

private def coefficientPair (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) :=
  let q : ℝ := Fintype.card F
  let sing := ∏' π : {P : F[X] // P.Monic ∧ Irreducible P},
    if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
    else 1 - (q ^ π.val.natDegree - 1)⁻¹ ^ 2
  (n:ℝ)^2 / (q^n * sing) * ∑ x : Fin n → F,
    let A := encode F n x
    let B := affine F s h A
    if B.Monic ∧ B.natDegree = n ∧ Squarefree (A*B) ∧
        (∀ j ∈ factorDegreeType A, roughCutoff κ n < j) ∧
        (∀ j ∈ factorDegreeType B, roughCutoff κ n < j)
    then f (factorDegreeType A) * g (factorDegreeType B) else 0

private theorem pair_eq (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) :
    empiricalPairMeasure F κ n s h f g = coefficientPair F κ n s h f g := by
  have hs : singularSeries F h =
      ∏' π : {P : F[X] // P.Monic ∧ Irreducible P},
        if π.val ∣ h then (1 - ((Fintype.card F : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
        else 1 - ((Fintype.card F : ℝ)^π.val.natDegree - 1)⁻¹ ^ 2 := by
    apply tprod_congr
    intro π
    simp [singularLocalFactor, polyNorm, π.property.2.ne_zero]
  unfold empiricalPairMeasure pairSum coefficientPair
  rw [hs, ← (coords F n).sum_comp]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  dsimp only
  have hm : encode F n x ∈ M F n := (coords_val F n x) ▸ (coords F n x).property
  rw [coords_val]
  apply if_congr _ rfl rfl
  simp only [mem_rough_iff_factors, hm, true_and, factorSet, factorDegreeType,
    Multiset.mem_toFinset, Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  change _ ∧ ((_ ∧ _) ∧ _) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨_,ha⟩,⟨⟨mn,nd⟩,_,hb⟩,sq⟩
    exact ⟨mn,nd,sq,ha,hb⟩
  · rintro ⟨mn,nd,sq,ha,hb⟩
    exact ⟨⟨sq.of_mul_left,ha⟩,⟨⟨mn,nd⟩,sq.of_mul_right,hb⟩,sq⟩

private def coeff (R κ : ℝ) (n k : ℕ) : ℝ :=
  let r := ⌊R / 2 * (n:ℝ)⌋₊
  let y := roughCutoff κ n
  if k ≤ r then roughCumMass y (r-k) / roughCumMass y r else 0

private theorem coeff_zero (R κ : ℝ) (n : ℕ) : coeff R κ n 0 = 1 := by
  simp [coeff, (roughCumMass_pos _ _).ne']

private theorem coeff_range (R κ : ℝ) (n k : ℕ) : 0 ≤ coeff R κ n k ∧ coeff R κ n k ≤ 1 := by
  unfold coeff
  dsimp only
  split
  · exact ⟨div_nonneg (roughCumMass_pos _ _).le (roughCumMass_pos _ _).le,
      (div_le_one (roughCumMass_pos _ _)).mpr (roughCumMass_mono _ (Nat.sub_le _ _))⟩
  · simp

private def deskSquare (κ : ℝ) (n : ℕ) (dY l e R : ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ U : Finset ↥(partLabels m),
    if (∀ x ∈ U, dY < partWeight n m x) ∧ mass (partWeight n m) U ∈ Set.Ico l e then
      (mass (partWeight n m) U - 425/1000) * mobiusSign Uᶜ *
        (∑ V : Finset ↥(partLabels m),
          if Disjoint V U ∧ mass (partWeight n m) V ≤ R/2 then
            mobiusSign V * coeff R κ n (∑ x ∈ V, x.1.1) else 0)^2
    else 0

private theorem square_eq (κ : ℝ) {n : ℕ} (hn : 0 < n) (dY l e R : ℝ) (hr : 0 ≤ R) :
    let r := ⌊R / 2 * (n:ℝ)⌋₊
    signedBoxSquare n r dY l e (425/1000) (roughSelbergLam (roughCutoff κ n) r) =
      deskSquare κ n dY l e R := by
  intro r
  funext m
  have hn' : 0 < (n : ℝ) := by positivity
  apply Finset.sum_congr rfl
  intro u _
  apply if_congr
  · simp only [partWeight, lt_div_iff₀ hn']
  · refine congrArg ((mass (partWeight n m) u - 425/1000) * mobiusSign uᶜ * ·) ?_
    refine congrArg (fun x : ℝ => x^2) ?_
    apply Finset.sum_congr rfl
    intro v _
    apply if_congr _ _ rfl
    · simp only [r, Nat.le_floor_iff (by positivity : 0 ≤ R / 2 * (n:ℝ)),
        mass, partWeight, ← Finset.sum_div, div_le_iff₀ hn', Nat.cast_sum]
    · rfl
  · rfl

private def knot (i : ℕ) : ℝ :=
  ([240/1000,309/1000,400/1000,455/1000,475/1000] : List ℝ)[i]?.getD 0

private theorem knot_eq (i : ℕ) (hi : i ≤ 4) :
    ((eightBoxKnots[i]?.getD 0 : ℚ) : ℝ) = knot i := by
  interval_cases i <;> norm_num [knot, eightBoxKnots]

/-- Use the frozen coefficient-vector theorem at w = 0, with the cumulative
rough-mass ratio. The analytic desk theorem remains a premise. -/
theorem firstVariable_of_desk (h₂ : (2 : F) ≠ 0) (input : DeskFirstVariable) :
    EightBoxFirstVariable F := by
  intro i j hi hj a b l e dY R dX live
  have ha : (a : ℝ) = knot i := knot_eq _ (by omega)
  have hb : (b : ℝ) = knot (i+1) := knot_eq _ (by omega)
  have hl : (l : ℝ) = knot j := knot_eq _ (by omega)
  have he : (e : ℝ) = knot (j+1) := knot_eq _ (by omega)
  have hy : (dY : ℝ) = min (1-2*knot (i+1)) ((1+knot i)/4) - 1/10000 := by
    unfold dY
    push_cast
    rw [ha,hb]
  have hr : (R : ℝ) = min ((1-2*knot (j+1))/6) (199/100*(dY:ℝ)) := by
    unfold R
    push_cast
    rw [he]
  have hx : (dX : ℝ) = min (knot j) (1-2*knot (j+1)-2*(R:ℝ)) - 1/10000 := by
    unfold dX
    push_cast
    rw [hl,he]
  have hnd : ¬ (knot (j+1) ≤ (dY:ℝ) ∨ (17 ≤ 50*knot j ∧
      0 < 2*knot i+3*knot j-2 ∧ 0 < 4*knot i+3*knot j-3 ∧
      0 < 9*knot i+2*knot j-5 ∧ 0 < 1-3*knot (i+1)+2*knot j)) := by
    rw [← ha, ← hb, ← hl, ← he]
    unfold eightBoxDeleted at live
    exact_mod_cast live
  have hr0 : 0 ≤ (R:ℝ) := by
    have h := eight_box_parameters_ok
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact_mod_cast (show 0 ≤ R from ((h i hi j (by omega)).resolve_left live).2.1.le)
  rw [hy] at hnd
  intro ε hε
  obtain ⟨k,hk,H⟩ := input F h₂ i j hi hj hnd (coeff R) (coeff_zero _) (coeff_range _)
    0 le_rfl zero_le_one ε hε
  refine ⟨k,hk,fun κ hκ hκ' => ?_⟩
  filter_upwards [H κ hκ hκ', eventually_gt_atTop 0] with n hh hn s h hadm
  have step := hh s h hadm
  dsimp only at step ⊢
  simp only [zero_mul, sub_zero] at step
  rw [pair_eq, pair_eq, square_eq κ hn _ _ _ _ hr0]
  rw [ha,hb,hl,he,hx,hr,hy]
  rw [hr,hy] at step
  exact step

-- Both discarded corners and a live box, including the problematic (1,0).
example : eightBoxDeleted (240/1000) (309/1000) (240/1000) (309/1000) := by
  norm_num [eightBoxDeleted, min_def]

example : eightBoxDeleted (455/1000) (475/1000) (455/1000) (475/1000) := by
  norm_num [eightBoxDeleted, min_def]

example : ¬ eightBoxDeleted (309/1000) (400/1000) (240/1000) (309/1000) := by
  norm_num [eightBoxDeleted, min_def]

-- Neither adjacent projection requires an estimate outside the grid.
#check fun (h : AllOddBoxEngines F) => h.min_prime_deletion_Y 0 0 (by decide) le_rfl
#check fun (h : AllOddBoxEngines F) => h.reflection_vanish 3 3 (by decide) le_rfl
#check fun (h : AllOddBoxEngines F) => h.first_variable_square 1 0 (by decide) (by decide)

#print axioms firstVariable_of_desk
#print axioms abs_signedBoxSquare_le
#print axioms allOdd_eightBox_E_and_existence_of_box_engines

end
end EightBoxInterfaces
