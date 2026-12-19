module

public import OddTwin.Track3.KloostermanCRT
public import OddTwin.Core.Basic

/-!
# Specialize weighted Kl₃ completion to the actual OddTwin monic orthogonality lemma
-/
@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
namespace OddTwin.KloostermanCRT
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

abbrev ModQ (Q : F[X]) := F[X] ⧸ Ideal.span ({Q} : Set F[X])
abbrev modQ (Q : F[X]) : F[X] →+* ModQ Q := Ideal.Quotient.mk _

/-- Standard residue coefficient, descended to the actual principal-ideal quotient. -/
def quotientCoeff (Q : F[X]) (hQ : Q.Monic) : ModQ Q →+ F := by
  let r : F[X] →+ F :=
    { toFun := residueCoeff Q, map_zero' := by simp [residueCoeff]
      map_add' := fun A B => by simp [residueCoeff, add_modByMonic] }
  refine QuotientAddGroup.lift (Ideal.span ({Q} : Set F[X])).toAddSubgroup r ?_
  intro A hA
  change residueCoeff Q A = 0
  have hd : Q ∣ A := Ideal.mem_span_singleton.mp hA
  rw [residueCoeff, (modByMonic_eq_zero_iff_dvd hQ).2 hd, coeff_zero]

def quotientChar (ψ : AddChar F ℂ) (Q : F[X]) (hQ : Q.Monic) : AddChar (ModQ Q) ℂ :=
  ψ.compAddMonoidHom (quotientCoeff Q hQ)

omit [Fintype F] in
@[simp] theorem quotientChar_mk (ψ : AddChar F ℂ) (Q : F[X]) (hQ : Q.Monic) (A : F[X]) :
    quotientChar ψ Q hQ (modQ Q A) = OddTwin.residueChar F ψ Q A := rfl

/-- Box masks on quotient classes, defined without selecting noncanonical representatives. -/
def quotientMonicMask (Q : F[X]) (d : ℕ) (x : ModQ Q) : ℂ := by
  classical
  exact if ∃ A : F[X], modQ Q A = x ∧ A %ₘ Q ∈ M F d then 1 else 0

omit [Fintype F] in
theorem quotientMonicMask_mk (Q : F[X]) (hQ : Q.Monic) (d : ℕ) (A : F[X]) :
    quotientMonicMask Q d (modQ Q A) = if A %ₘ Q ∈ M F d then 1 else 0 := by
  classical
  have he : (∃ B : F[X], modQ Q B = modQ Q A ∧ B %ₘ Q ∈ M F d) ↔
      A %ₘ Q ∈ M F d := by
    constructor
    · rintro ⟨B,hB,hm⟩
      have hd : Q ∣ B-A := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hB)
      rwa [← modByMonic_eq_of_dvd_sub hQ hd]
    · exact fun hm => ⟨A,rfl,hm⟩
  simp [quotientMonicMask,he]

/-- Fourier phase and normalizing factor for the genuine monic box. -/
def boxFourierWeight (Q : F[X]) (d : ℕ) (ψ : AddChar F ℂ)
    (ℓ : V F (Q.natDegree-d)) : ℂ :=
  ((Fintype.card F : ℂ) ^ (Q.natDegree-d))⁻¹ *
    ψ (-(ℓ.val.coeff (Q.natDegree-d-1)))

theorem quotientMonicMask_fourier {Q : F[X]} (hQ : Q.Monic) {d : ℕ}
    (hd : d < Q.natDegree) (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (x : ModQ Q) :
    quotientMonicMask Q d x =
      ∑ ℓ : V F (Q.natDegree-d),
        boxFourierWeight Q d ψ ℓ * quotientChar ψ Q hQ (modQ Q ℓ.val * x) := by
  obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientMonicMask_mk Q hQ]
  have h := OddTwin.monic_box_orthogonality_of_nontrivial_char F ψ hp
    (Q := Q) (x := A) (D := Q.natDegree) (d := d) ⟨hQ,rfl⟩ hd
  rw [h, mul_sum]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [← map_mul, quotientChar_mk]
  simp only [boxFourierWeight, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- The literal three monic-box count unfolds to weighted K₃ on the actual quotient ring.
This is the uncentered algebraic completion in the manuscript, not its discrepancy bound. -/
theorem true_monic_triple_completion {Q : F[X]} (hQ : Q.Monic)
    [Fintype (ModQ Q)ˣ] {d₁ d₂ d₃ : ℕ} (h₁ : d₁ < Q.natDegree)
    (h₂ : d₂ < Q.natDegree) (h₃ : d₃ < Q.natDegree)
    (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (z : ModQ Q) :
    (∑ u : (ModQ Q)ˣ, ∑ v : (ModQ Q)ˣ,
      quotientMonicMask Q d₁ (u : ModQ Q) *
      quotientMonicMask Q d₂ (v : ModQ Q) *
      quotientMonicMask Q d₃ (z * (((u*v)⁻¹ : (ModQ Q)ˣ) : ModQ Q))) =
      ∑ i : V F (Q.natDegree-d₁), ∑ j : V F (Q.natDegree-d₂), ∑ l : V F (Q.natDegree-d₃),
        (boxFourierWeight Q d₁ ψ i * boxFourierWeight Q d₂ ψ j * boxFourierWeight Q d₃ ψ l) *
          weightedKl₃ (quotientChar ψ Q hQ) (modQ Q i.val) (modQ Q j.val) (modQ Q l.val*z) := by
  exact triple_additive_completion (I := V F (Q.natDegree-d₁)) (J := V F (Q.natDegree-d₂))
    (L := V F (Q.natDegree-d₃)) (quotientChar ψ Q hQ)
    (quotientMonicMask Q d₁) (quotientMonicMask Q d₂) (quotientMonicMask Q d₃)
    (fun i => modQ Q i.val) (fun j => modQ Q j.val) (fun l => modQ Q l.val)
    (boxFourierWeight Q d₁ ψ) (boxFourierWeight Q d₂ ψ) (boxFourierWeight Q d₃ ψ)
    (quotientMonicMask_fourier hQ h₁ ψ hp) (quotientMonicMask_fourier hQ h₂ ψ hp)
    (quotientMonicMask_fourier hQ h₃ ψ hp) z

/-- Actual CRT ring equivalence for two comaximal principal polynomial moduli. -/
def binaryCRT {P Q : F[X]} (hc : IsCoprime P Q) :
    ModQ (P*Q) ≃+* ModQ P × ModQ Q :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton P Q).symm).trans
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {P}) (Ideal.span {Q})
      ((Ideal.isCoprime_span_singleton_iff P Q).2 hc))

omit [Fintype F] in
@[simp] theorem binaryCRT_mk_fst {P Q : F[X]} (hc : IsCoprime P Q) (A : F[X]) :
    (binaryCRT hc (modQ (P*Q) A)).1 = modQ P A := rfl

omit [Fintype F] in
@[simp] theorem binaryCRT_mk_snd {P Q : F[X]} (hc : IsCoprime P Q) (A : F[X]) :
    (binaryCRT hc (modQ (P*Q) A)).2 = modQ Q A := rfl

omit [Fintype F] in
/-- The CRT summand restrictions of the precise polynomial quotient character carry the
cofactor-inverse twists, expressed on the actual CRT coordinates. -/
theorem quotientChar_binaryCRT {P Q U V : F[X]} (hc : IsCoprime P Q)
    (hP : P.Monic) (hQ : Q.Monic) (hdP : 0 < P.natDegree) (hdQ : 0 < Q.natDegree)
    (hBez : U*Q+V*P=1) (ψ : AddChar F ℂ) (x : ModQ (P*Q)) :
    quotientChar ψ (P*Q) (hP.mul hQ) x =
      (quotientChar ψ P hP) (modQ P U*(binaryCRT hc x).1) *
      (quotientChar ψ Q hQ) (modQ Q V*(binaryCRT hc x).2) := by
  obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [binaryCRT_mk_fst, binaryCRT_mk_snd, ← map_mul, ← map_mul,
    quotientChar_mk, quotientChar_mk, quotientChar_mk]
  exact residueChar_bezout hP hQ hdP hdQ ψ hBez A


omit [Fintype F] in
/-- Degree criterion sufficient to stop reduction modulo a polynomial from killing a nonzero
monic-box frequency. This does not assert that a particular manuscript slice has that length. -/
theorem short_frequency_nonzero_mod {P : F[X]} {L : ℕ} (hL : L ≤ P.natDegree)
    (ℓ : V F L) (hl : ℓ.val ≠ 0) : modQ P ℓ.val ≠ 0 := by
  intro h
  have hdiv : P ∣ ℓ.val := (Ideal.Quotient.eq_zero_iff_dvd P ℓ.val).mp h
  have hlt : ℓ.val.natDegree < L := by
    have hd := Polynomial.mem_degreeLT.mp ℓ.property
    rwa [degree_eq_natDegree hl, Nat.cast_lt] at hd
  exact (not_le_of_gt (hlt.trans_le hL)) (natDegree_le_of_dvd hdiv hl)

omit [Fintype F] in
/-- Multiplication by the intended unit target or CRT cofactor inverse cannot kill that frequency. -/
theorem short_frequency_unit_twist_nonzero {P : F[X]} {L : ℕ} (hL : L ≤ P.natDegree)
    (ℓ : V F L) (hl : ℓ.val ≠ 0) (z : (ModQ P)ˣ) :
    modQ P ℓ.val * (z : ModQ P) ≠ 0 := by
  intro h
  apply short_frequency_nonzero_mod hL ℓ hl
  exact z.mul_left_eq_zero.mp h

/-- A precise proposed centering in the J-axis: subtraction of its additive zero mode leaves
only nonzero frequencies in the literal quotient-box indicator. -/
theorem centered_monic_mask_fourier {Q : F[X]} (hQ : Q.Monic) {d : ℕ}
    (hd : d < Q.natDegree) (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (x : ModQ Q) :
    quotientMonicMask Q d x - boxFourierWeight Q d ψ 0 =
      ∑ ℓ ∈ (univ : Finset (V F (Q.natDegree-d))).erase 0,
        boxFourierWeight Q d ψ ℓ * quotientChar ψ Q hQ (modQ Q ℓ.val * x) := by
  classical
  rw [sum_erase_eq_sub (mem_univ (0 : V F (Q.natDegree-d))),
    quotientMonicMask_fourier hQ hd ψ hp x]
  simp [(quotientChar ψ Q hQ).map_zero_eq_one]

/-- Uniform strict margin for the length of the J₀-axis frequencies below the smaller prime.
The argument is rational because it uses only the polygon inequalities. -/
theorem deltaABC_j_short_margin (u v z : ℚ) (hv : v ≤ 4*u-1)
    (hABC : 12 < 5*u+23*v) (hz : (u+v)/3 ≤ z) :
    1-v-u + 7/97 < z := by
  have hsum : 78/97 < u+v := by linarith
  linarith

/-- Under a perturbation smaller than the explicit margin, the J₀-axis frequency stays below
both prime degrees. This is the length part of a possible diagonal repair. -/
theorem deltaABC_j_short_both_primes (u v z e : ℚ) (hv : v ≤ 4*u-1)
    (hABC : 12 < 5*u+23*v) (hz : (u+v)/3 ≤ z) (hz2 : z ≤ (1-v)/2)
    (he : e < 7/97) :
    1-v-u+e < z ∧ 1-v-u+e < 1-v-z := by
  have hm := deltaABC_j_short_margin u v z hv hABC hz
  constructor <;> linarith

omit [Fintype F] in
/-- The standard character is primitive on any monic polynomial quotient, even composite.
For a nonzero reduced representative, select a multiplier picking its leading term. -/
theorem quotientChar_primitive {Q : F[X]} (hQ : Q.Monic)
    (ψ : AddChar F ℂ) (hp : ψ ≠ 1) : (quotientChar ψ Q hQ).IsPrimitive := by
  intro x hx
  obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective x
  let r := A %ₘ Q
  have hmr : modQ Q r = modQ Q A := by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    use -(A /ₘ Q)
    change A %ₘ Q - A = _
    rw [modByMonic_eq_sub_mul_div]
    ring
  have hr : r ≠ 0 := by
    intro hz
    apply hx
    rw [← hmr, hz, map_zero]
  obtain ⟨c,hc⟩ := AddChar.ne_one_iff.mp hp
  have hd : r.natDegree < Q.natDegree :=
    natDegree_lt_natDegree hr (degree_modByMonic_lt A hQ)
  let j := Q.natDegree-1-r.natDegree
  let B := monomial j (c/r.leadingCoeff)
  refine AddChar.ne_one_iff.mpr ⟨modQ Q B, ?_⟩
  have hBr : (B*r).degree < Q.degree := by
    rw [degree_eq_natDegree hQ.ne_zero]
    apply lt_of_le_of_lt (degree_mul_le_of_le (degree_monomial_le _ _) degree_le_natDegree)
    rw [← Nat.cast_add, Nat.cast_lt]
    dsimp [j]
    omega
  have hcoeff : (B*r).coeff (Q.natDegree-1) = c := by
    rw [show Q.natDegree-1 = r.natDegree+j by dsimp [j]; omega]
    dsimp only [B]
    rw [coeff_monomial_mul, coeff_natDegree]
    exact div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hr)
  rw [AddChar.mulShift_apply, ← hmr, ← map_mul, quotientChar_mk, OddTwin.residueChar,
    OddTwin.residueCoeff, mul_comm r B, (modByMonic_eq_self_iff hQ).2 hBr, hcoeff]
  exact hc

/-- The complete-residue average of the exact monic mask is its zero Fourier weight; this
asserts nothing about a unit-only average. -/
theorem sum_quotientMonicMask {Q : F[X]} (hQ : Q.Monic) [Fintype (ModQ Q)]
    {d : ℕ} (hd : d < Q.natDegree) (ψ : AddChar F ℂ) (hp : ψ ≠ 1) :
    (∑ x : ModQ Q, quotientMonicMask Q d x) =
      (Fintype.card (ModQ Q) : ℂ) * boxFourierWeight Q d ψ 0 := by
  classical
  simp_rw [quotientMonicMask_fourier hQ hd ψ hp]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hc := quotientChar_primitive hQ ψ hp
  have hf (ℓ : V F (Q.natDegree-d)) :
      (∑ x : ModQ Q, quotientChar ψ Q hQ (modQ Q ℓ.val*x)) =
        if ℓ = 0 then (Fintype.card (ModQ Q) : ℂ) else 0 := by
    rw [show (∑ x : ModQ Q, quotientChar ψ Q hQ (modQ Q ℓ.val*x)) =
      ∑ x : ModQ Q, quotientChar ψ Q hQ (x*modQ Q ℓ.val) by
        simp_rw [mul_comm (modQ Q ℓ.val)]]
    rw [AddChar.sum_mulShift _ hc]
    push_cast
    by_cases h : ℓ = 0
    · simp [h]
    · have h' : ℓ.val ≠ 0 := by
        intro hh
        apply h
        exact Subtype.ext hh
      simp [h, short_frequency_nonzero_mod (Nat.sub_le _ _) ℓ h']
  simp_rw [hf]
  rw [sum_eq_single 0]
  · simp [mul_comm]
  · intro ℓ _ h
    simp [h]
  · intro h
    exact (h (mem_univ _)).elim

/-- Averaging the unit-pair times an arbitrary third mask over all targets gives the exact
complete-residue mean, by a permutation in the target coordinate for each fixed unit pair. -/
theorem sum_targets_triple_mask {R : Type*} [CommRing R] [Fintype R] [Fintype Rˣ]
    (f₁ f₂ f₃ : R → ℂ) :
    (∑ z : R, ∑ uv : Rˣ × Rˣ,
      f₁ (uv.1:R)*f₂ (uv.2:R)*f₃ (z*(((uv.1*uv.2)⁻¹ : Rˣ):R))) =
      ∑ uv : Rˣ × Rˣ, f₁ (uv.1:R)*f₂ (uv.2:R)*(∑ z : R, f₃ z) := by
  rw [sum_comm]
  refine sum_congr rfl fun uv _ => ?_
  rw [← mul_sum]
  congr 1
  let s : Rˣ := (uv.1*uv.2)⁻¹
  exact Fintype.sum_equiv s.mulLeft _ _ (fun z => by
    change f₃ (z*(s:R)) = f₃ ((s:R)*z)
    rw [mul_comm])

/-- The subtraction of the third-axis additive zero weight centers the exact monic count
over all target residues, but not necessarily over units. -/
theorem sum_targets_centered_monic_triple {Q : F[X]} (hQ : Q.Monic)
    [Fintype (ModQ Q)] [Fintype (ModQ Q)ˣ] {d₁ d₂ d₃ : ℕ} (hd : d₃ < Q.natDegree)
    (ψ : AddChar F ℂ) (hp : ψ ≠ 1) :
    (∑ z : ModQ Q, ∑ uv : (ModQ Q)ˣ × (ModQ Q)ˣ,
      quotientMonicMask Q d₁ (uv.1:ModQ Q)*quotientMonicMask Q d₂ (uv.2:ModQ Q)*
      (quotientMonicMask Q d₃ (z*(((uv.1*uv.2)⁻¹ : (ModQ Q)ˣ):ModQ Q)) -
        boxFourierWeight Q d₃ ψ 0)) = 0 := by
  rw [sum_targets_triple_mask (quotientMonicMask Q d₁) (quotientMonicMask Q d₂)
    (fun x => quotientMonicMask Q d₃ x - boxFourierWeight Q d₃ ψ 0)]
  simp [sum_sub_distrib, sum_quotientMonicMask hQ hd ψ hp, nsmul_eq_mul]


end
end OddTwin.KloostermanCRT
#print axioms OddTwin.KloostermanCRT.quotientMonicMask_fourier
#print axioms OddTwin.KloostermanCRT.true_monic_triple_completion

#print axioms OddTwin.KloostermanCRT.quotientChar_binaryCRT

#print axioms OddTwin.KloostermanCRT.short_frequency_unit_twist_nonzero

#print axioms OddTwin.KloostermanCRT.centered_monic_mask_fourier
#print axioms OddTwin.KloostermanCRT.deltaABC_j_short_both_primes

#print axioms OddTwin.KloostermanCRT.quotientChar_primitive
#print axioms OddTwin.KloostermanCRT.sum_quotientMonicMask

#print axioms OddTwin.KloostermanCRT.sum_targets_centered_monic_triple
