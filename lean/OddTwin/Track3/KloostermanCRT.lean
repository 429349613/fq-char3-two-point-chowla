module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Exact finite CRT and additive-character normalizations for rank three

The literal weighted sum keeps zero Fourier coefficients: no normalization by a potentially
nonunit frequency is used. These identities do not perform the global centered discrepancy step.
-/

@[expose] public section

open Finset Polynomial
open scoped BigOperators
namespace OddTwin.KloostermanCRT
noncomputable section

/-- Weighted raw rank-three sum over a finite commutative ring, including a composite quotient. -/
def weightedKl₃ {R : Type*} [CommRing R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (a b c : R) : ℂ :=
  ∑ uv : Rˣ × Rˣ,
    ψ (a*(uv.1:R) + b*(uv.2:R) + c*(( (uv.1*uv.2)⁻¹ : Rˣ) : R))

/-- An additive character restricts to a character on each additive summand. -/
def coordinateChar {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    (ψ : AddChar (∀ i, R i) ℂ) (i : ι) : AddChar (R i) ℂ where
  toFun x := ψ (Pi.single i x)
  map_zero_eq_one' := by simp [ψ.map_zero_eq_one]
  map_add_eq_mul' x y := by
    rw [show Pi.single i (x+y) = Pi.single i x + Pi.single i y by
      ext j
      by_cases h : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne h]]
    exact ψ.map_add_eq_mul _ _

private theorem char_sum {R ι : Type*} [AddCommMonoid R] (ψ : AddChar R ℂ)
    (s : Finset ι) (f : ι → R) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ψ.map_zero_eq_one]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, ψ.map_add_eq_mul, ih]

theorem pi_addChar_eq_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, CommRing (R i)] (ψ : AddChar (∀ i, R i) ℂ) (x : ∀ i, R i) :
    ψ x = ∏ i, coordinateChar ψ i (x i) := by
  have hsum : (∑ i : ι, Pi.single i (x i)) = x := by
    ext j
    simp [Finset.sum_apply]
  calc
    ψ x = ψ (∑ i : ι, Pi.single i (x i)) := congrArg ψ hsum.symm
    _ = _ := char_sum ψ univ (fun i => Pi.single i (x i))

private def unitsPairPiEquiv {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] :
    (((∀ i, R i)ˣ) × ((∀ i, R i)ˣ)) ≃ (∀ i, (R i)ˣ × (R i)ˣ) where
  toFun p i := (MulEquiv.piUnits p.1 i, MulEquiv.piUnits p.2 i)
  invFun p := (MulEquiv.piUnits.symm (fun i => (p i).1),
    MulEquiv.piUnits.symm (fun i => (p i).2))
  left_inv p := by simp
  right_inv p := by funext i; simp

/-- Finite product factorization, valid for arbitrary (weighted or zero) coefficients. -/
theorem weightedKl₃_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Fintype (R i)ˣ] [Fintype (∀ i, R i)ˣ]
    (ψ : AddChar (∀ i, R i) ℂ) (a b c : ∀ i, R i) :
    weightedKl₃ ψ a b c = ∏ i, weightedKl₃ (coordinateChar ψ i) (a i) (b i) (c i) := by
  unfold weightedKl₃
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (unitsPairPiEquiv (R := R)) _ _ fun xy => ?_
  rw [pi_addChar_eq_coordinates]
  rfl

/-- Transport the literal sum to an isomorphic ring, preserving its weights and units. -/
theorem weightedKl₃_equiv {R S : Type*} [CommRing R] [CommRing S]
    [Fintype Rˣ] [Fintype Sˣ] (e : R ≃+* S) (ψ : AddChar R ℂ) (a b c : R) :
    weightedKl₃ ψ a b c =
      weightedKl₃ (ψ.compAddMonoidHom e.symm.toAddMonoidHom) (e a) (e b) (e c) := by
  unfold weightedKl₃
  let eu := Units.mapEquiv e.toMulEquiv
  refine Fintype.sum_equiv (eu.toEquiv.prodCongr eu.toEquiv) _ _ fun p => ?_
  change ψ _ = ψ (e.symm _)
  congr 1
  apply e.injective
  rw [e.apply_symm_apply]
  simp only [map_add, map_mul]
  change _ = e a * ((eu p.1 : Sˣ):S) + e b * ((eu p.2 : Sˣ):S) +
    e c * (((eu p.1 * eu p.2)⁻¹ : Sˣ):S)
  rw [← map_mul eu, ← map_inv eu]
  rfl

/-- Ring CRT under abstract coprime ideals, with the actual character restrictions. -/
theorem weightedKl₃_quotientInf {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (I : ι → Ideal R) (hI : Pairwise (Function.onFun IsCoprime I))
    [Fintype (R ⧸ ⨅ i, I i)ˣ] [∀ i, Fintype (R ⧸ I i)ˣ] [Fintype (∀ i, R ⧸ I i)ˣ]
    (ψ : AddChar (R ⧸ ⨅ i, I i) ℂ) (a b c : R ⧸ ⨅ i, I i) :
    weightedKl₃ ψ a b c =
      ∏ i, weightedKl₃
        (coordinateChar (ψ.compAddMonoidHom
          (Ideal.quotientInfRingEquivPiQuotient I hI).symm.toAddMonoidHom) i)
        (Ideal.quotientInfRingEquivPiQuotient I hI a i)
        (Ideal.quotientInfRingEquivPiQuotient I hI b i)
        (Ideal.quotientInfRingEquivPiQuotient I hI c i) := by
  exact (weightedKl₃_equiv (Ideal.quotientInfRingEquivPiQuotient I hI) ψ a b c).trans
    (weightedKl₃_pi _ _ _ _)


/-- An unrestricted complete y-sum splits into its independent local factors; no such
factorization is asserted for y lying in a short or affine coefficient box. -/
theorem weightedKl₃_pi_double_fourier
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Fintype (R i)]
    [∀ i, Fintype (R i)ˣ] [Fintype (∀ i, R i)ˣ]
    (ψ : AddChar (∀ i, R i) ℂ) (a b c A B C k : ∀ i, R i) :
    (∑ y : ∀ i, R i, ψ (k*y) * weightedKl₃ ψ a b (c*y) * weightedKl₃ ψ A B (C*y)) =
      ∏ i, ∑ z : R i,
        coordinateChar ψ i (k i*z) *
          weightedKl₃ (coordinateChar ψ i) (a i) (b i) (c i*z) *
          weightedKl₃ (coordinateChar ψ i) (A i) (B i) (C i*z) := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [pi_addChar_eq_coordinates ψ (k*y), weightedKl₃_pi ψ a b (c*y),
    weightedKl₃_pi ψ A B (C*y), ← prod_mul_distrib, ← prod_mul_distrib]
  rfl


section Fourier
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem orthog
    (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (d : F) :
    (∑ y : F, ψ (y*d)) = if d = 0 then (Fintype.card F : ℂ) else 0 := by
  simpa only [AddChar.mulShift_apply, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift d (AddChar.IsPrimitive.of_ne_one hp)

/-- Exact local Fourier transform, with the two box coefficients allowed to be zero. -/
theorem weightedKl₃_fourier (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (a b c k : F) :
    (∑ y : F, ψ (k*y)*weightedKl₃ ψ a b (c*y)) =
      ∑ u : Fˣ, ∑ v : Fˣ,
        ψ (a*(u:F)+b*(v:F)) *
        (if k+c*(((u*v)⁻¹ : Fˣ):F)=0 then (Fintype.card F : ℂ) else 0) := by
  simp only [weightedKl₃, Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← orthog ψ hp, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_comm, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
  congr 1
  ring

/-- Zero frequency disappears precisely from a nonzero third coefficient, independently of
the first two coefficients. No Weil bound is used. -/
theorem weightedKl₃_zero_frequency_vanish (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    (a b : F) {c : F} (hc : c ≠ 0) :
    (∑ y : F, weightedKl₃ ψ a b (c*y)) = 0 := by
  have h := weightedKl₃_fourier ψ hp a b c 0
  simp only [zero_mul, ψ.map_zero_eq_one, one_mul, zero_add] at h
  rw [h]
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  simp [hc]

private theorem sum_units_character (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (a : F) :
    (∑ u : Fˣ, ψ (a*(u:F))) = if a = 0 then (Fintype.card F : ℂ)-1 else -1 := by
  let g : F → ℂ := fun x => ψ (a*x)
  have hsub : (univ.image fun u : Fˣ => (u : F)) = univ.erase (0:F) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u,hu⟩ => ⟨hu ▸ u.ne_zero,trivial⟩,
      fun ⟨hx,_⟩ => ⟨Units.mk0 x hx,rfl⟩⟩
  have hs : (∑ u : Fˣ, g (u:F)) = (∑ x : F, g x)-g 0 := by
    rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hsub,
      sum_erase_eq_sub (mem_univ (0:F))]
  change (∑ u : Fˣ, g (u:F)) = _
  rw [hs]
  have hn : (∑ x : F, g x) = if a=0 then (Fintype.card F : ℂ) else 0 := by
    simpa [g, mul_comm a] using orthog ψ hp a
  rw [hn]
  simp only [g, mul_zero, ψ.map_zero_eq_one]
  split_ifs <;> ring

/-- Exact diagonal value when the third local coefficient is zero. In particular, this is
never zero, even if one or both of the other local weights is zero. -/
theorem weightedKl₃_zero_frequency_zero_third (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (a b : F) :
    (∑ y : F, weightedKl₃ ψ a b (0*y)) =
      (Fintype.card F : ℂ) *
      ((if a=0 then (Fintype.card F : ℂ)-1 else -1) *
       (if b=0 then (Fintype.card F : ℂ)-1 else -1)) := by
  simp only [zero_mul, sum_const, card_univ, nsmul_eq_mul, weightedKl₃,
    Fintype.sum_prod_type, add_zero]
  simp_rw [ψ.map_add_eq_mul, ← mul_sum, ← sum_mul, sum_units_character ψ hp]

theorem weightedKl₃_zero_frequency_iff (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    (a b c : F) :
    (∑ y : F, weightedKl₃ ψ a b (c*y)) = 0 ↔ c ≠ 0 := by
  constructor
  · intro h hc
    subst c
    rw [weightedKl₃_zero_frequency_zero_third ψ hp] at h
    have hq : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hq1 : (Fintype.card F : ℂ)-1 ≠ 0 := by
      intro h0
      have he : Fintype.card F = 1 := by exact_mod_cast sub_eq_zero.mp h0
      exact Fintype.one_lt_card.ne' he
    have hq1' : 1-(Fintype.card F : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hq1))
    split_ifs at h <;> simp [hq,hq1,hq1'] at h
  · exact weightedKl₃_zero_frequency_vanish ψ hp a b


/-- Exact one-parameter normalization, only when the first two local weights are nonzero. -/
theorem weightedKl₃_normalize (ψ : AddChar F ℂ) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (c : F) :
    weightedKl₃ ψ a b c = weightedKl₃ ψ 1 1 (a*b*c) := by
  unfold weightedKl₃
  let e₁ := Equiv.mulLeft (Units.mk0 a ha)
  let e₂ := Equiv.mulLeft (Units.mk0 b hb)
  refine Fintype.sum_equiv (e₁.prodCongr e₂) _ _ fun uv => ?_
  simp only [e₁, e₂, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_mulLeft, Units.val_inv_eq_inv_val,
    Units.val_mul, Units.val_mk0, one_mul]
  congr 1
  field_simp [ha, hb, uv.1.ne_zero, uv.2.ne_zero]


end Fourier


section Completion
variable {R I J L : Type*} [CommRing R] [Fintype Rˣ]
  [Fintype I] [Fintype J] [Fintype L]

/-- Three exact additive expansions assemble to the *weighted* rank-three sum. Any monic-box
orthogonality expansion fits this identity, retaining zero local frequencies and Fourier phases. -/
theorem triple_additive_completion (ψ : AddChar R ℂ)
    (f₁ f₂ f₃ : R → ℂ)
    (a : I → R) (b : J → R) (c : L → R)
    (g₁ : I → ℂ) (g₂ : J → ℂ) (g₃ : L → ℂ)
    (h₁ : ∀ x, f₁ x = ∑ i, g₁ i * ψ (a i*x))
    (h₂ : ∀ x, f₂ x = ∑ j, g₂ j * ψ (b j*x))
    (h₃ : ∀ x, f₃ x = ∑ l, g₃ l * ψ (c l*x))
    (z : R) :
    (∑ u : Rˣ, ∑ v : Rˣ, f₁ (u:R)*f₂ (v:R)*f₃ (z*(((u*v)⁻¹ : Rˣ):R))) =
      ∑ i : I, ∑ j : J, ∑ l : L,
        (g₁ i*g₂ j*g₃ l)*weightedKl₃ ψ (a i) (b j) (c l*z) := by
  let w (uv : Rˣ × Rˣ) := f₁ (uv.1:R)*f₂ (uv.2:R)*f₃ (z*(((uv.1*uv.2)⁻¹ : Rˣ):R))
  rw [← Fintype.sum_prod_type w]
  have e₀ (uv : Rˣ × Rˣ) :
      w uv =
      ∑ ijs : I × J × L, (g₁ ijs.1*g₂ ijs.2.1*g₃ ijs.2.2) *
        ψ (a ijs.1*(uv.1:R) + b ijs.2.1*(uv.2:R) +
          (c ijs.2.2*z)*(((uv.1*uv.2)⁻¹ : Rˣ):R)) := by
    dsimp only [w]
    rw [h₁, h₂, h₃]
    simp only [Fintype.sum_prod_type]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum univ (fun j => g₂ j * ψ (b j * (uv.2:R))) (g₁ i * ψ (a i * (uv.1:R))), sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [show c l*(z*(((uv.1*uv.2)⁻¹ : Rˣ):R)) =
      (c l*z)*(((uv.1*uv.2)⁻¹ : Rˣ):R) by rw [mul_assoc],
      ψ.map_add_eq_mul, ψ.map_add_eq_mul]
    ring
  simp_rw [e₀]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type, weightedKl₃, mul_sum]

end Completion

section Residue
variable {F : Type*} [Field F]

/-- Same coefficient as the manuscript's standard character definition (before applying ψ). -/
def residueCoeff (Q A : F[X]) : F := (A %ₘ Q).coeff (Q.natDegree - 1)

private theorem residueCoeff_add (Q A B : F[X]) :
    residueCoeff Q (A+B) = residueCoeff Q A + residueCoeff Q B := by
  simp [residueCoeff, add_modByMonic]

/-- Multiplying numerator and denominator by the same monic polynomial leaves the residue at
infinity unchanged. The proof uses actual Euclidean remainders and degree bounds. -/
theorem residueCoeff_mul_cancel {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hdeg : 0 < P.natDegree) (A : F[X]) :
    residueCoeff (P*Q) (A*Q) = residueCoeff P A := by
  let r := A %ₘ P
  have hr : r.degree < P.degree := degree_modByMonic_lt _ hP
  have hrem : (A*Q) %ₘ (P*Q) = r*Q := by
    have hdiv : P*Q ∣ A*Q-r*Q := by
      use A /ₘ P
      change A*Q-(A %ₘ P)*Q = _
      rw [← sub_mul, modByMonic_eq_sub_mul_div]
      ring
    rw [modByMonic_eq_of_dvd_sub (hP.mul hQ) hdiv]
    apply (modByMonic_eq_self_iff (hP.mul hQ)).2
    rw [hQ.degree_mul, hQ.degree_mul]
    exact WithBot.add_lt_add_right (by simp [degree_eq_natDegree hQ.ne_zero]) hr
  have hbound : r.natDegree ≤ P.natDegree-1 := by
    by_cases h : r = 0
    · simp [h]
    · have hlt := natDegree_lt_natDegree h hr
      omega
  have hPQ : (P*Q).natDegree - 1 = (P.natDegree-1)+Q.natDegree := by
    rw [natDegree_mul hP.ne_zero hQ.ne_zero]
    omega
  rw [residueCoeff, hrem, hPQ, coeff_mul_add_eq_of_natDegree_le hbound le_rfl,
    coeff_natDegree, hQ.leadingCoeff, mul_one]
  rfl

/-- Exact Bezout splitting of the named standard character on two monic factors.
The coordinate character on P is twisted by the inverse of Q modulo P, and vice versa. -/
theorem residueChar_bezout {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hdegP : 0 < P.natDegree) (hdegQ : 0 < Q.natDegree)
    (ψ : AddChar F ℂ) {U V : F[X]} (hBez : U*Q+V*P=1) (A : F[X]) :
    ψ (residueCoeff (P*Q) A) = ψ (residueCoeff P (U*A)) * ψ (residueCoeff Q (V*A)) := by
  have hA : A = (U*A)*Q+(V*A)*P := by
    calc
      A = (U*Q+V*P)*A := by rw [hBez, one_mul]
      _ = _ := by ring
  rw [← ψ.map_add_eq_mul]
  congr 1
  calc
    residueCoeff (P*Q) A = residueCoeff (P*Q) ((U*A)*Q+(V*A)*P) := congrArg _ hA
    _ = residueCoeff (P*Q) ((U*A)*Q) + residueCoeff (P*Q) ((V*A)*P) :=
      residueCoeff_add _ _ _
    _ = _ := by
      rw [residueCoeff_mul_cancel hP hQ hdegP, mul_comm P Q,
        residueCoeff_mul_cancel hQ hP hdegQ]

/-- The residue character is genuinely nontrivial on positive-degree monic moduli. -/
theorem exists_residueCoeff_eq {P : F[X]} (hP : P.Monic) (hdeg : 0 < P.natDegree) (x : F) :
    ∃ A : F[X], residueCoeff P A = x := by
  use monomial (P.natDegree-1) x
  have hd : (monomial (P.natDegree-1) x).degree < P.degree := by
    apply (degree_monomial_le _ _).trans_lt
    rw [degree_eq_natDegree hP.ne_zero, Nat.cast_lt]
    omega
  rw [residueCoeff, (modByMonic_eq_self_iff hP).2 hd, coeff_monomial_same]

/-- A cofactor inverse preserves nontriviality of the induced coordinate character. -/
theorem cofactor_character_ne_one {P Q U V : F[X]} (hP : P.Monic)
    (hdeg : 0 < P.natDegree) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hBez : U*Q+V*P=1) : ∃ A : F[X], ψ (residueCoeff P (U*A)) ≠ 1 := by
  by_contra! hh
  apply hψ
  ext x
  obtain ⟨B,hB⟩ := exists_residueCoeff_eq hP hdeg x
  have he : residueCoeff P (U*(Q*B)) = residueCoeff P B := by
    unfold residueCoeff
    apply congrArg (fun X : F[X] => X.coeff (P.natDegree-1))
    apply modByMonic_eq_of_dvd_sub hP
    use -(V*B)
    have hRel : U*Q - 1 = -(V*P) := by linear_combination hBez
    calc
      U*(Q*B)-B = (U*Q-1)*B := by ring
      _ = _ := by rw [hRel]; ring
  rw [← hB, ← he]
  exact hh (Q*B)


end Residue
end
end OddTwin.KloostermanCRT
#print axioms OddTwin.KloostermanCRT.weightedKl₃_quotientInf
#print axioms OddTwin.KloostermanCRT.residueChar_bezout

#print axioms OddTwin.KloostermanCRT.weightedKl₃_zero_frequency_vanish
#print axioms OddTwin.KloostermanCRT.triple_additive_completion
#print axioms OddTwin.KloostermanCRT.cofactor_character_ne_one

#print axioms OddTwin.KloostermanCRT.weightedKl₃_pi_double_fourier

#print axioms OddTwin.KloostermanCRT.weightedKl₃_zero_frequency_iff
#print axioms OddTwin.KloostermanCRT.weightedKl₃_normalize
