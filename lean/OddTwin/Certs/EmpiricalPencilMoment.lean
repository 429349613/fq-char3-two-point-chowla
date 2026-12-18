module

public import OddTwin.Certs.EmpiricalMarkEnergy
import Mathlib.Tactic

/-! Exact shift second moments for the genuine centered-mark pencils.
A square enforces equality of the two affine shifts, not independent
choices of shifts. No estimate in this file replaces a fixed shift
by an average in the definition of the discrepancy. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PencilMoment

open Polynomial Finset OddTwin MarkEnergy RoughBudget AsymmetricRough
open scoped BigOperators Classical
noncomputable section

variable (F : Type*) [Field F] [Fintype F]

/-- The original rough X, the outside product D=WC, and original
rough mark J, of their exact degrees. -/
abbrev PencilRow (n d y : ℕ) :=
  Rough F n y × Rough F (n-d) y × Rough F d y

def rowShift (n d y : ℕ) (slope : Fˣ) (z : PencilRow F n d y) : F[X] :=
  pencilShift F n d y slope ⟨z.1.val,z.1.2.1⟩ ⟨z.2.1.val,z.2.1.2.1⟩ z.2.2

/-- Actual allowable sample rows. Weight functions may impose
additional retained geometry and the source mark-slot restrictions. -/
def actualRoughRows (n d y : ℕ) (slope : Fˣ) : Finset (PencilRow F n d y) :=
  Finset.univ.filter (fun z =>
    rowShift F n d y slope z ≠ 0 ∧ Squarefree (z.1.val*(z.2.2.val*z.2.1.val)))

theorem actual_row_affine (n d y : ℕ) (slope : Fˣ) (hd : d ≤ n)
    (z : PencilRow F n d y) (hz : z ∈ actualRoughRows F n d y slope) :
    rowShift F n d y slope z ∈ admissibleShift F n slope ∧
    affine F slope (rowShift F n d y slope z) z.1.val = z.2.2.val*z.2.1.val := by
  have hh := (Finset.mem_filter.1 hz).2.1
  exact ⟨nonzero_pencil_shift_admissible F n d y slope
    ⟨z.1.val,z.1.2.1⟩ ⟨z.2.1.val,z.2.1.2.1⟩ hd z.2.2 hh,
    pencil_affine_recovers_marked_product F n d y slope
      ⟨z.1.val,z.1.2.1⟩ ⟨z.2.1.val,z.2.1.2.1⟩ z.2.2⟩


/-- The right-hand polynomial recovered from a source row is rough
of the original degree, and the original cross-product is squarefree. -/
theorem actual_row_source_sample (n d y : ℕ) (slope : Fˣ) (hd : d≤n)
    (z : PencilRow F n d y) (hz : z ∈ actualRoughRows F n d y slope) :
    affine F slope (rowShift F n d y slope z) z.1.val ∈ Rough F n y ∧
      Squarefree (z.1.val*affine F slope (rowShift F n d y slope z) z.1.val) := by
  rw [(actual_row_affine F n d y slope hd z hz).2]
  have hsq := (Finset.mem_filter.1 hz).2.2
  refine ⟨⟨⟨z.2.2.2.1.1.mul z.2.1.2.1.1,?_⟩,hsq.of_mul_right,?_⟩,hsq⟩
  · rw [z.2.2.2.1.1.natDegree_mul z.2.1.2.1.1,z.2.2.2.1.2,z.2.1.2.1.2,
      Nat.add_sub_of_le hd]
  · intro p hp hdiv
    rcases hp.2.prime.dvd_mul.1 hdiv with he | he
    · exact z.2.2.2.2.2 p hp he
    · exact z.2.1.2.2.2 p hp he

/-- Conversely, an actual rough and squarefree sample with original
monic mark J and monic right complement D gives such a row. -/
theorem source_sample_realizes_pencil_row
    (n d y : ℕ) (slope : Fˣ) (h : F[X]) (h0 : h≠0)
    (x : Rough F n y) (D : M F (n-d)) (J : M F d)
    (hY : affine F slope h x.val ∈ Rough F n y)
    (hJD : affine F slope h x.val = J.val*D.val)
    (hxy : Squarefree (x.val*affine F slope h x.val)) :
    ∃ z ∈ actualRoughRows F n d y slope,
      z.1=x ∧ z.2.1.val=D.val ∧ z.2.2.val=J.val ∧ rowShift F n d y slope z=h := by
  rw [hJD] at hY hxy
  have hy : Squarefree (J.val*D.val) := hY.2.1
  let rD : Rough F (n-d) y := ⟨D.val,D.2,hy.of_mul_right,
    fun p hp hpD => hY.2.2 p hp (hpD.trans (dvd_mul_left D.val J.val))⟩
  let rJ : Rough F d y := ⟨J.val,J.2,hy.of_mul_left,
    fun p hp hpJ => hY.2.2 p hp (hpJ.trans (dvd_mul_right J.val D.val))⟩
  let z : PencilRow F n d y := (x,rD,rJ)
  have he : rowShift F n d y slope z=h := by
    change J.val*D.val-C (slope : F)*x.val=h
    rw [← hJD]
    unfold affine
    ring
  exact ⟨z,Finset.mem_filter.2 ⟨Finset.mem_univ _,he ▸ h0,hxy⟩,rfl,rfl,rfl,he⟩

/-- A finite signed affine shift sum. This may use the genuine
rough rows and any subset of those rows. -/
def pencilSignedSum (n d y : ℕ) (slope : Fˣ)
    (S : Finset (PencilRow F n d y)) (w : PencilRow F n d y → ℝ) (h : F[X]) : ℝ :=
  ∑ z ∈ S.filter (fun z => rowShift F n d y slope z=h), w z

def shiftCollisions (n d y : ℕ) (slope : Fˣ) (S : Finset (PencilRow F n d y)) :=
  (S ×ˢ S).filter (fun z => rowShift F n d y slope z.1 = rowShift F n d y slope z.2)

omit [Fintype F] in
/-- Exact signed second moment, keeping the common affine shift of
both actual rows. The inner sign cannot be discarded when seeking
arithmetic cancellation rather than an incidence majorant. -/
theorem pencil_signed_second_moment_exact (n d y : ℕ) (slope : Fˣ)
    (S : Finset (PencilRow F n d y)) (w : PencilRow F n d y → ℝ) :
    (∑ h ∈ S.image (rowShift F n d y slope),
        (pencilSignedSum F n d y slope S w h)^2) =
      ∑ z ∈ shiftCollisions F n d y slope S, w z.1 * w z.2 := by
  let r := rowShift F n d y slope
  let P := shiftCollisions F n d y slope S
  have hm (z : PencilRow F n d y × PencilRow F n d y) (hz : z ∈ P) :
      r z.1 ∈ S.image r :=
    Finset.mem_image_of_mem r (Finset.mem_product.1 (Finset.mem_filter.1 hz).1).1
  change _ = ∑ z ∈ P, w z.1*w z.2
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun z => w z.1*w z.2)]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have he : P.filter (fun z => r z.1=h) =
      S.filter (fun z => r z=h) ×ˢ S.filter (fun z => r z=h) := by
    have hp (z : PencilRow F n d y × PencilRow F n d y) :
        z ∈ P ↔ (z.1 ∈ S ∧ z.2 ∈ S) ∧ r z.1=r z.2 := by
      simp only [P,shiftCollisions,Finset.mem_filter,Finset.mem_product,r]
    ext z
    simp only [Finset.mem_filter,hp,Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hs₁,hs₂⟩,he⟩,h₁⟩
      exact ⟨⟨hs₁,h₁⟩,⟨hs₂,he.symm.trans h₁⟩⟩
    · rintro ⟨⟨hs₁,h₁⟩,⟨hs₂,h₂⟩⟩
      exact ⟨⟨⟨hs₁,hs₂⟩,h₁.trans h₂.symm⟩,h₁⟩
  rw [he,Finset.sum_product]
  change (∑ z ∈ S.filter (fun z => r z=h), w z)^2 = _
  rw [pow_two,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun z _ => Finset.mul_sum ..)

omit [Fintype F] in
/-- If D,J are fixed, a common affine shift recovers X uniquely. -/
private theorem row_X_eq_of_shift (n d y : ℕ) (slope : Fˣ)
    (x x' : Rough F n y) (D : Rough F (n-d) y) (J : Rough F d y)
    (hh : rowShift F n d y slope (x,D,J) = rowShift F n d y slope (x',D,J)) :
    x=x' := by
  apply Subtype.ext
  change J.val*D.val-C (slope : F)*x.val =
    J.val*D.val-C (slope : F)*x'.val at hh
  have he : C (slope : F)*x.val=C (slope : F)*x'.val := by linear_combination -hh
  exact mul_left_cancel₀ (C_ne_zero.mpr slope.ne_zero) he

/-- Count colliding pairs by retaining X₁,D₁,J₁,D₂,J₂ and
reconstructing X₂. This is one fewer independent rough degree-n
polynomial than a product of two unrelated pencils. -/
theorem shift_collision_card_le (n d y : ℕ) (slope : Fˣ)
    (S : Finset (PencilRow F n d y)) :
    (shiftCollisions F n d y slope S).card ≤
      Fintype.card (Rough F n y) *
        (Fintype.card (Rough F (n-d) y))^2 * (Fintype.card (Rough F d y))^2 := by
  let P := shiftCollisions F n d y slope S
  let A := PencilRow F n d y × (Rough F (n-d) y × Rough F d y)
  let f (z : P) : A := (z.val.1,z.val.2.2)
  have hf : Function.Injective f := by
    intro z z' hh
    change (z.val.1,z.val.2.2) = (z'.val.1,z'.val.2.2) at hh
    obtain ⟨hL,hR⟩ := Prod.mk.inj hh
    apply Subtype.ext
    refine Prod.ext hL (Prod.ext ?_ hR)
    have h₂ := (Finset.mem_filter.1 z.2).2
    have h₂' := (Finset.mem_filter.1 z'.2).2
    have h₃ : rowShift F n d y slope z.val.2 = rowShift F n d y slope z'.val.2 :=
      h₂.symm.trans ((congrArg (rowShift F n d y slope) hL).trans h₂')
    have hnormal : rowShift F n d y slope (z.val.2.1,z.val.2.2) =
        rowShift F n d y slope (z'.val.2.1,z'.val.2.2) := h₃
    rw [hR] at hnormal
    exact row_X_eq_of_shift F n d y slope _ _ _ _ hnormal
  have he := Fintype.card_le_of_injective f hf
  simpa [P,A,PencilRow,Fintype.card_prod,pow_two,mul_assoc,mul_left_comm,mul_comm] using he

/-- Full-box rough upper bounds applied to the actual finite
coupled shift second moment. No signed correlation estimate
for particular h is used. -/
theorem pencil_second_moment_rough_box (n d y : ℕ) (slope : Fˣ)
    (S : Finset (PencilRow F n d y)) (w : PencilRow F n d y → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ z ∈ S, |w z| ≤ B) (hd : y<d) (hnD : y<n-d) :
    ∑ h ∈ S.image (rowShift F n d y slope), (pencilSignedSum F n d y slope S w h)^2 ≤
      B^2*(Fintype.card F : ℝ)^(3*n)/(y+1 : ℝ)^5 := by
  let q : ℝ := Fintype.card F
  let C := shiftCollisions F n d y slope S
  have hq : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hY : (y+1 : ℝ) ≠ 0 := by positivity
  have hcount (d' : ℕ) (hd' : y<d') : (Fintype.card (Rough F d' y) : ℝ) ≤ q^d'/(y+1 : ℝ) := by
    have h₀ := (div_le_iff₀ (pow_pos hq d')).1 (rough_mass_le_inv_cutoff F d' y hd')
    simpa only [one_div,one_mul,mul_comm,div_eq_mul_inv,q] using h₀
  have hcard₁ : (C.card : ℝ) ≤ (Fintype.card (Rough F n y) : ℝ) *
      (Fintype.card (Rough F (n-d) y) : ℝ)^2 * (Fintype.card (Rough F d y) : ℝ)^2 := by
    exact_mod_cast shift_collision_card_le F n d y slope S
  have hcard₂ : (C.card : ℝ) ≤ q^(3*n)/(y+1 : ℝ)^5 := by
    have hd' : d ≤ n := by omega
    have hn : y<n := hd.trans_le hd'
    have hexp : q^n*(q^(n-d))^2*(q^d)^2=q^(3*n) := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      have he : n+(n-d)*2+d*2=3*n := by omega
      rw [he]
    refine hcard₁.trans ?_
    calc
      _ ≤ (q^n/(y+1))*(q^(n-d)/(y+1))^2*(q^d/(y+1))^2 := by
        gcongr
        · exact hcount n hn
        · exact hcount (n-d) hnD
        · exact hcount d hd
      _ = _ := by
        rw [div_pow, div_pow]
        calc
          _ = (q^n*(q^(n-d))^2*(q^d)^2)/(y+1 : ℝ)^5 := by field_simp [hY]
          _ = _ := by rw [hexp]
  rw [pencil_signed_second_moment_exact]
  calc
    _ ≤ ∑ _z ∈ C, B^2 := by
      apply Finset.sum_le_sum
      intro z hz
      have hs := Finset.mem_product.1 (Finset.mem_filter.1 hz).1
      exact (le_abs_self _).trans (by
        rw [abs_mul,pow_two]
        exact mul_le_mul (hw _ hs.1) (hw _ hs.2) (abs_nonneg _) hB)
    _ = (C.card : ℝ)*B^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard₂ (sq_nonneg B)).trans_eq (by ring)

section NormalizedMoment

/-- The exact empirical normalization; rows of interest have
nonzero admissible h. -/
def normalizedPencilSigned (n d y : ℕ) (slope : Fˣ)
    (S : Finset (PencilRow F n d y)) (w : PencilRow F n d y → ℝ) (h : F[X]) : ℝ :=
  (n : ℝ)^2/((Fintype.card F : ℝ)^n*singularSeries F h) *
    pencilSignedSum F n d y slope S w h

/-- Uniform bound for the shift *mean-square* at one original mark
degree, with all other allowed wide-band slots left free. Dividing
by q^n is the full affine box convention, with zero outside support. -/
theorem normalized_pencil_shift_mean_square
    (n d y : ℕ) (slope : Fˣ) (S : Finset (PencilRow F n d y))
    (w : PencilRow F n d y → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ z ∈ S, |w z| ≤ B) (hd : y<d) (hnD : y<n-d)
    (hq : 2 < Fintype.card F) (h0 : ∀ z ∈ S, rowShift F n d y slope z ≠ 0) :
    (∑ h ∈ S.image (rowShift F n d y slope),
        (normalizedPencilSigned F n d y slope S w h)^2)/(Fintype.card F : ℝ)^n ≤
      (n : ℝ)^4 * B^2 / ((singularSeries F 1)^2 * (y+1 : ℝ)^5) := by
  let q : ℝ := Fintype.card F
  let C := singularSeries F 1
  have hqp : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hC : 0 < C := singularSeries_pos F hq one_ne_zero
  have hY : (y+1 : ℝ) ≠ 0 := by positivity
  let U := S.image (rowShift F n d y slope)
  let A := (n : ℝ)^2/(q^n*C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hnorm (h : F[X]) (hh : h ∈ U) :
      (normalizedPencilSigned F n d y slope S w h)^2 ≤
        A^2*(pencilSignedSum F n d y slope S w h)^2 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hh
    have hPos : 0 < singularSeries F (rowShift F n d y slope z) :=
      singularSeries_pos F hq (h0 z hz)
    have hLe : C ≤ singularSeries F (rowShift F n d y slope z) :=
      singularSeries_one_le F hq (h0 z hz)
    have hc : (n : ℝ)^2/(q^n*singularSeries F (rowShift F n d y slope z)) ≤ A :=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (pow_pos hqp _) hC)
        (mul_le_mul_of_nonneg_left hLe (pow_nonneg hqp.le _))
    unfold normalizedPencilSigned
    change ((n : ℝ)^2/(q^n*singularSeries F (rowShift F n d y slope z)) * _)^2 ≤ _
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) hc 2
  change (∑ h ∈ U, (normalizedPencilSigned F n d y slope S w h)^2)/q^n ≤ _
  calc
    _ ≤ (∑ h ∈ U, A^2*(pencilSignedSum F n d y slope S w h)^2)/q^n :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hnorm) (pow_nonneg hqp.le _)
    _ = (A^2*(∑ h ∈ U, (pencilSignedSum F n d y slope S w h)^2))/q^n := by
      rw [Finset.mul_sum]
    _ ≤ (A^2*(B^2*q^(3*n)/(y+1 : ℝ)^5))/q^n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pencil_second_moment_rough_box F n d y slope S w B hB hw hd hnD)
          (sq_nonneg _)) (pow_nonneg hqp.le _)
    _ = _ := by
      change _ = (n : ℝ)^4*B^2/(C^2*(y+1)^5)
      have he : q^(3*n) = (q^n)^3 := by rw [← pow_mul, Nat.mul_comm]
      rw [he]
      unfold A
      field_simp [hC.ne',hqp.ne',hY]

/-- Markov/Chebyshev consequence for the number of bad shifts at
this original degree. It gives no bound for every fixed shift. -/
theorem normalized_pencil_exceptional_fraction
    (n d y : ℕ) (slope : Fˣ) (S : Finset (PencilRow F n d y))
    (w : PencilRow F n d y → ℝ) (B η : ℝ)
    (hB : 0 ≤ B) (hw : ∀ z ∈ S, |w z| ≤ B) (hd : y<d) (hnD : y<n-d)
    (hq : 2 < Fintype.card F) (h0 : ∀ z ∈ S, rowShift F n d y slope z ≠ 0)
    (hη : 0 < η) :
    (((S.image (rowShift F n d y slope)).filter
        (fun h => η ≤ |normalizedPencilSigned F n d y slope S w h|)).card : ℝ)/(Fintype.card F : ℝ)^n ≤
      (n : ℝ)^4 * B^2 / ((singularSeries F 1)^2 * (y+1 : ℝ)^5 * η^2) := by
  let U := S.image (rowShift F n d y slope)
  let V := U.filter (fun h => η ≤ |normalizedPencilSigned F n d y slope S w h|)
  let f (h : F[X]) := (normalizedPencilSigned F n d y slope S w h)^2
  let q : ℝ := Fintype.card F
  have hqp : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hs : (V.card : ℝ)*η^2 ≤ ∑ h ∈ U,f h := by
    calc
      _ = ∑ _h ∈ V,η^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ h ∈ V,f h := by
        apply Finset.sum_le_sum
        intro h hh
        have he := pow_le_pow_left₀ hη.le (Finset.mem_filter.1 hh).2 2
        simpa only [sq_abs,f] using he
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun h _ _ => sq_nonneg _)
  have h := normalized_pencil_shift_mean_square F n d y slope S w B hB hw hd hnD hq h0
  change (V.card : ℝ)/q^n ≤ _
  calc
    _ = ((V.card : ℝ)*η^2/q^n)/η^2 := by
      field_simp [hη.ne',hqp.ne']
    _ ≤ ((∑ h ∈ U,f h)/q^n)/η^2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs (pow_nonneg hqp.le _)) (sq_nonneg _)
    _ ≤ _ := by
      have h' := div_le_div_of_nonneg_right h (sq_nonneg η)
      simpa only [div_div,f,q,U] using h'

/-- The explicit loss when extracting an individual shift from
this second moment is q^n in the squared bound. -/
theorem normalized_pencil_individual_shift_loss
    (n d y : ℕ) (slope : Fˣ) (S : Finset (PencilRow F n d y))
    (w : PencilRow F n d y → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ z ∈ S, |w z| ≤ B) (hd : y<d) (hnD : y<n-d)
    (hq : 2 < Fintype.card F) (h0 : ∀ z ∈ S, rowShift F n d y slope z ≠ 0)
    (h : F[X]) (hh : h ∈ S.image (rowShift F n d y slope)) :
    (normalizedPencilSigned F n d y slope S w h)^2 ≤
      (Fintype.card F : ℝ)^n *
        ((n : ℝ)^4 * B^2 / ((singularSeries F 1)^2 * (y+1 : ℝ)^5)) := by
  have hq' : 0 < (Fintype.card F : ℝ)^n := pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
  have he := (div_le_iff₀ hq').1
    (normalized_pencil_shift_mean_square F n d y slope S w B hB hw hd hnD hq h0)
  exact (Finset.single_le_sum (fun h _ =>
    sq_nonneg (normalizedPencilSigned F n d y slope S w h)) hh).trans
      (by simpa only [mul_comm] using he)


/-- At the source scaling y=floor(κn), the exact one-degree
mean-square bound has a fixed-κ n⁻¹ rate. -/
theorem normalized_pencil_shift_mean_square_kappa
    (n d y : ℕ) (slope : Fˣ) (S : Finset (PencilRow F n d y))
    (w : PencilRow F n d y → ℝ) (B κ : ℝ)
    (hB : 0 ≤ B) (hw : ∀ z ∈ S, |w z| ≤ B) (hd : y<d) (hnD : y<n-d)
    (hq : 2 < Fintype.card F) (h0 : ∀ z ∈ S, rowShift F n d y slope z ≠ 0)
    (hκ : 0 < κ) (hyκ : κ*(n : ℝ) ≤ y+1) :
    (∑ h ∈ S.image (rowShift F n d y slope),
        (normalizedPencilSigned F n d y slope S w h)^2)/(Fintype.card F : ℝ)^n ≤
      B^2/((singularSeries F 1)^2 * κ^5 * (n : ℝ)) := by
  let C := singularSeries F 1
  have hC : 0<C := singularSeries_pos F hq one_ne_zero
  have hn : 0<(n : ℝ) := by exact_mod_cast (by omega : 0<n)
  have hκn : 0<κ*(n : ℝ) := mul_pos hκ hn
  calc
    _ ≤ (n : ℝ)^4*B^2/(C^2*(y+1)^5) :=
      normalized_pencil_shift_mean_square F n d y slope S w B hB hw hd hnD hq h0
    _ ≤ (n : ℝ)^4*B^2/(C^2*(κ*(n : ℝ))^5) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hC _) (pow_pos hκn _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκn.le hyκ 5) (sq_nonneg _))
    _ = _ := by
      change _ = B^2/(C^2*κ^5*(n : ℝ))
      rw [mul_pow]
      field_simp [hC.ne',hκ.ne',hn.ne']

/-- The whole affine degree-n shift box, including zero if it lies
in the box. The support of the actual empirical statistic excludes zero. -/
def fullPencilShiftBox (n : ℕ) (slope : Fˣ) : Finset F[X] :=
  (Finset.univ : Finset (V F n)).image (fun v => C (1-(slope : F))*X^n+v.val)

theorem full_pencil_shift_box_card (n : ℕ) (slope : Fˣ) :
    (fullPencilShiftBox F n slope).card = (Fintype.card F)^n := by
  rw [fullPencilShiftBox,Finset.card_image_of_injective,Finset.card_univ,OddTwin.card_V]
  intro a b he
  exact Subtype.ext (add_left_cancel he)

theorem actual_pencil_support_subset_full
    (n d y : ℕ) (slope : Fˣ) (hd : d≤n)
    (S : Finset (PencilRow F n d y)) (hS : S⊆actualRoughRows F n d y slope) :
    S.image (rowShift F n d y slope) ⊆ fullPencilShiftBox F n slope := by
  intro h hh
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hh
  have hv := (actual_row_affine F n d y slope hd z (hS hz)).1.2
  exact Finset.mem_image.2 ⟨⟨_,hv⟩,Finset.mem_univ _,by
    ring⟩

/-- The sum over the support is exactly the full affine-box sum
with zeros off support, so the denominator is its actual cardinal. -/
theorem actual_pencil_full_box_moment
    (n d y : ℕ) (slope : Fˣ) (hd : d≤n)
    (S : Finset (PencilRow F n d y)) (hS : S⊆actualRoughRows F n d y slope)
    (w : PencilRow F n d y→ℝ) :
    (∑ h ∈ S.image (rowShift F n d y slope), (normalizedPencilSigned F n d y slope S w h)^2) =
    ∑ h ∈ fullPencilShiftBox F n slope, (normalizedPencilSigned F n d y slope S w h)^2 := by
  refine Finset.sum_subset (actual_pencil_support_subset_full F n d y slope hd S hS) ?_
  intro h _ hh
  have he : S.filter (fun z => rowShift F n d y slope z=h) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    exact hh (Finset.mem_image.2 ⟨z,hz'.1,hz'.2⟩)
  simp [normalizedPencilSigned,pencilSignedSum,he]


end NormalizedMoment

section Intersection

omit [Fintype F] in
/-- The difference of two shifts in one pencil is divisible by its
right product D, and lies in the strict degree-n box. This uses the
actual monicity of the original marks. -/
theorem pencil_shift_diff_support (n d y : ℕ) (slope : Fˣ)
    (X : M F n) (D : M F (n-d)) (hd : d ≤ n) (J J' : Rough F d y) :
    D.val ∣ pencilShift F n d y slope X D J-pencilShift F n d y slope X D J' ∧
    (pencilShift F n d y slope X D J-pencilShift F n d y slope X D J').degree < (n : WithBot ℕ) := by
  have he : pencilShift F n d y slope X D J-pencilShift F n d y slope X D J' =
      D.val*(J.val-J'.val) := by unfold pencilShift; ring
  rw [he]
  refine ⟨dvd_mul_right _ _,?_⟩
  by_cases h : J.val-J'.val=0
  · simp [h]
  · have hj := (mem_M_iff_sub_X_pow_mem_V F).1 J.2.1
    have hj' := (mem_M_iff_sub_X_pow_mem_V F).1 J'.2.1
    have hdiff : J.val-J'.val ∈ V F d := by
      convert (V F d).sub_mem hj hj' using 1; ring
    have hh := Polynomial.mem_degreeLT.1 hdiff
    rw [degree_eq_natDegree h,Nat.cast_lt] at hh
    have hD : Monic D.val := D.2.1
    rw [degree_mul,degree_eq_natDegree hD.ne_zero,D.2.2,degree_eq_natDegree h,← Nat.cast_add,Nat.cast_lt]
    omega

omit [Fintype F] in
/-- Transverse coprime pencils of these two degree lengths meet in
at most one genuine affine shift, including after any rough and
squarefree restrictions on their J sets. -/
theorem coprime_pencils_meet_at_most_once (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (X₁ X₂ : M F n) (D₁ : M F (n-d₁)) (D₂ : M F (n-d₂))
    (S₁ : Finset (Rough F d₁ y)) (S₂ : Finset (Rough F d₂ y))
    (hd₁ : d₁≤n) (hd₂ : d₂≤n) (hlen : n ≤ (n-d₁)+(n-d₂))
    (hcop : IsCoprime D₁.val D₂.val) :
    ((S₁.image (pencilShift F n d₁ y slope X₁ D₁)) ∩
     (S₂.image (pencilShift F n d₂ y slope X₂ D₂))).card ≤ 1 := by
  classical
  refine Finset.card_le_one.2 (fun h hh h' hh' => ?_)
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.1 hh
  obtain ⟨h₁',h₂'⟩ := Finset.mem_inter.1 hh'
  obtain ⟨J₁,_,he₁⟩ := Finset.mem_image.1 h₁
  obtain ⟨J₂,_,he₂⟩ := Finset.mem_image.1 h₂
  obtain ⟨J₁',_,he₁'⟩ := Finset.mem_image.1 h₁'
  obtain ⟨J₂',_,he₂'⟩ := Finset.mem_image.1 h₂'
  have hx₁ := pencil_shift_diff_support F n d₁ y slope X₁ D₁ hd₁ J₁ J₁'
  have hx₂ := pencil_shift_diff_support F n d₂ y slope X₂ D₂ hd₂ J₂ J₂'
  rw [he₁,he₁'] at hx₁
  rw [he₂,he₂'] at hx₂
  by_contra hnone
  have hne : h-h' ≠ 0 := sub_ne_zero.mpr hnone
  have hdvd := hcop.mul_dvd hx₁.1 hx₂.1
  have hdeg := natDegree_le_of_dvd hdvd hne
  rw [D₁.2.1.natDegree_mul D₂.2.1,D₁.2.2,D₂.2.2] at hdeg
  have hlt := hx₁.2
  rw [degree_eq_natDegree hne,Nat.cast_lt] at hlt
  omega

end Intersection

section SharedRight

private def sharedDegreePairs (N₁ N₂ y k : ℕ) :
    Finset (Rough F N₁ y × Rough F N₂ y) :=
  Finset.univ.filter (fun z => ∃ P : M F k, P.val ∣ z.1.val ∧ P.val ∣ z.2.val)

omit [Fintype F] in
private theorem monic_factor_quotient {N y k : ℕ} (P : M F k) (D : Rough F N y)
    (h : P.val ∣ D.val) : ∃ A : M F (N-k), D.val=P.val*A.val := by
  obtain ⟨a,ha⟩ := h
  have hP : P.val.Monic := P.2.1
  have hD : D.val.Monic := D.2.1.1
  have ham := hP.of_mul_monic_left (ha ▸ hD)
  have hd := hP.natDegree_mul ham
  rw [← ha,P.2.2,D.2.1.2] at hd
  exact ⟨⟨a,ham,by omega⟩,ha⟩

private theorem shared_degree_pairs_card (N₁ N₂ y k : ℕ) (h₁ : k≤N₁) (h₂ : k≤N₂) :
    (sharedDegreePairs F N₁ N₂ y k).card ≤ (Fintype.card F)^(N₁+N₂-k) := by
  let S := sharedDegreePairs F N₁ N₂ y k
  let A := M F k × (M F (N₁-k) × M F (N₂-k))
  have hchoose (z : S) : ∃ a : A,
      z.val.1.val=a.1.val*a.2.1.val ∧ z.val.2.val=a.1.val*a.2.2.val := by
    obtain ⟨P,hP₁,hP₂⟩ := (Finset.mem_filter.1 z.2).2
    obtain ⟨Q₁,hQ₁⟩ := monic_factor_quotient F P z.val.1 hP₁
    obtain ⟨Q₂,hQ₂⟩ := monic_factor_quotient F P z.val.2 hP₂
    exact ⟨(P,Q₁,Q₂),hQ₁,hQ₂⟩
  let f (z : S) : A := Classical.choose (hchoose z)
  have hf (z : S) := Classical.choose_spec (hchoose z)
  have hinj : Function.Injective f := by
    intro z z' h
    have h₁ := (hf z).1
    have h₂ := (hf z).2
    change z.val.1.val=(f z).1.val*(f z).2.1.val at h₁
    change z.val.2.val=(f z).1.val*(f z).2.2.val at h₂
    rw [h] at h₁ h₂
    exact Subtype.ext (Prod.ext (Subtype.ext (h₁.trans (hf z').1.symm))
      (Subtype.ext (h₂.trans (hf z').2.symm)))
  have hc := Fintype.card_le_of_injective f hinj
  have he : k+((N₁-k)+(N₂-k)) = N₁+N₂-k := by omega
  simpa only [S,A,Fintype.card_coe,Fintype.card_prod,OddTwin.card_M,←pow_add,he] using hc

/-- Ordered rough right products with a shared prime. -/
def noncoprimeRightPairs (N₁ N₂ y : ℕ) : Finset (Rough F N₁ y × Rough F N₂ y) :=
  Finset.univ.filter (fun z => ¬ IsCoprime z.1.val z.2.val)

/-- A shared prime already costs q^(y+1). Bounding it by all monic
polynomials rather than by primes is sufficient, with at most min(N₁,N₂)
possible degrees. Mixed original mark degrees are allowed. -/
theorem noncoprime_right_pairs_card (N₁ N₂ y : ℕ) :
    (noncoprimeRightPairs F N₁ N₂ y).card ≤
      min N₁ N₂*(Fintype.card F)^(N₁+N₂-(y+1)) := by
  let I := Finset.Icc (y+1) (min N₁ N₂)
  have hcov : noncoprimeRightPairs F N₁ N₂ y ⊆ I.biUnion (sharedDegreePairs F N₁ N₂ y) := by
    intro z hz
    have hn := (Finset.mem_filter.1 hz).2
    have hP : ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P ∣ z.1.val ∧ P ∣ z.2.val := by
      by_contra h
      apply hn
      apply isRelPrime_iff_isCoprime.1
      intro a ha hb
      by_contra hunit
      obtain ⟨P,hPm,hPi,hPa⟩ := a.exists_monic_irreducible_factor hunit
      exact h ⟨P,hPm,hPi,hPa.trans ha,hPa.trans hb⟩
    obtain ⟨P,hPm,hPi,hP₁,hP₂⟩ := hP
    have hy := z.1.2.2.2 P ⟨hPm,hPi⟩ hP₁
    have hn₁ : P.natDegree ≤ N₁ :=
      z.1.2.1.2 ▸ natDegree_le_of_dvd hP₁ z.1.2.1.1.ne_zero
    have hn₂ : P.natDegree ≤ N₂ :=
      z.2.2.1.2 ▸ natDegree_le_of_dvd hP₂ z.2.2.1.1.ne_zero
    exact Finset.mem_biUnion.2 ⟨P.natDegree,Finset.mem_Icc.2 ⟨hy,le_min hn₁ hn₂⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _,⟨⟨P,hPm,rfl⟩,hP₁,hP₂⟩⟩⟩
  have hi : I.card ≤ min N₁ N₂ := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ (I.biUnion (sharedDegreePairs F N₁ N₂ y)).card := Finset.card_le_card hcov
    _ ≤ ∑ k ∈ I,(sharedDegreePairs F N₁ N₂ y k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ I,(Fintype.card F)^(N₁+N₂-(y+1)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hklo,hkhi⟩ := Finset.mem_Icc.1 hk
      exact (shared_degree_pairs_card F N₁ N₂ y k
        ((le_min_iff.mp hkhi).1) ((le_min_iff.mp hkhi).2)).trans
        (pow_le_pow_right₀ (by exact Fintype.card_pos) (by omega))
    _ = I.card*(Fintype.card F)^(N₁+N₂-(y+1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hi

/-- The portion of the fixed-shift square (or mixed-degree covariance)
formed by two actual rows whose outside right products share a prime. -/
def sharedAtShift (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) (h : F[X]) :=
  (S₁.filter (fun z => rowShift F n d₁ y slope z=h) ×ˢ
   S₂.filter (fun z => rowShift F n d₂ y slope z=h)).filter
    (fun z => ¬ IsCoprime z.1.2.1.val z.2.2.1.val)

/-- At a fixed h, neither X variable remains free. The shared-factor
part of the signed square is an exponentially small incidence set;
the dominant fixed-shift part can therefore be restricted to coprime
right products. -/
theorem fixed_shift_shared_card (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) (h : F[X])
    (hy₁ : y<n-d₁) (hy₂ : y<n-d₂) :
    (sharedAtShift F n d₁ d₂ y slope S₁ S₂ h).card ≤
      min (n-d₁) (n-d₂)*(Fintype.card F)^(2*n-(y+1)) := by
  let P := sharedAtShift F n d₁ d₂ y slope S₁ S₂ h
  let D := noncoprimeRightPairs F (n-d₁) (n-d₂) y
  let A := (↥D) × (Rough F d₁ y × Rough F d₂ y)
  let f (z : P) : A :=
    (⟨(z.val.1.2.1,z.val.2.2.1),
      Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 z.2).2⟩⟩,
      (z.val.1.2.2,z.val.2.2.2))
  have hz (z : P) : rowShift F n d₁ y slope z.val.1=h ∧ rowShift F n d₂ y slope z.val.2=h := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 z.2).1
    exact ⟨(Finset.mem_filter.1 h₁).2,(Finset.mem_filter.1 h₂).2⟩
  have hinj : Function.Injective f := by
    intro z z' he
    have hD : (z.val.1.2.1,z.val.2.2.1) = (z'.val.1.2.1,z'.val.2.2.1) :=
      congrArg (fun w : A => w.1.val) he
    have hJ : (z.val.1.2.2,z.val.2.2.2) = (z'.val.1.2.2,z'.val.2.2.2) :=
      congrArg (fun w : A => w.2) he
    obtain ⟨hD₁,hD₂⟩ := Prod.mk.inj hD
    obtain ⟨hJ₁,hJ₂⟩ := Prod.mk.inj hJ
    have h₁ : rowShift F n d₁ y slope (z.val.1.1,z.val.1.2.1,z.val.1.2.2) =
        rowShift F n d₁ y slope (z'.val.1.1,z'.val.1.2.1,z'.val.1.2.2) :=
      (hz z).1.trans (hz z').1.symm
    have h₂ : rowShift F n d₂ y slope (z.val.2.1,z.val.2.2.1,z.val.2.2.2) =
        rowShift F n d₂ y slope (z'.val.2.1,z'.val.2.2.1,z'.val.2.2.2) :=
      (hz z).2.trans (hz z').2.symm
    rw [hD₁,hJ₁] at h₁
    rw [hD₂,hJ₂] at h₂
    exact Subtype.ext (Prod.ext
      (Prod.ext (row_X_eq_of_shift F n d₁ y slope _ _ _ _ h₁) (Prod.ext hD₁ hJ₁))
      (Prod.ext (row_X_eq_of_shift F n d₂ y slope _ _ _ _ h₂) (Prod.ext hD₂ hJ₂)))
  have hJ (d : ℕ) : Fintype.card (Rough F d y) ≤ (Fintype.card F)^d := by
    rw [← OddTwin.card_M F d]
    exact Fintype.card_le_of_injective (fun z : Rough F d y => (⟨z.val,z.2.1⟩ : M F d))
      (fun _ _ h' => Subtype.ext (congrArg (fun j : M F d => j.val) h'))
  have he := Fintype.card_le_of_injective f hinj
  have hc : P.card ≤ D.card*(Fintype.card (Rough F d₁ y)*Fintype.card (Rough F d₂ y)) := by
    simpa only [A,Fintype.card_coe,Fintype.card_prod] using he
  refine hc.trans ?_
  calc
    _ ≤ (min (n-d₁) (n-d₂)*(Fintype.card F)^((n-d₁)+(n-d₂)-(y+1))) *
        ((Fintype.card F)^d₁*(Fintype.card F)^d₂) :=
      Nat.mul_le_mul (noncoprime_right_pairs_card F _ _ _) (Nat.mul_le_mul (hJ d₁) (hJ d₂))
    _ = _ := by
      rw [mul_assoc,←pow_add,←pow_add]
      congr 2
      omega

/-- Absolute weighted shared-right contribution to the fixed-shift
square. The signs are arbitrary; the coprime contribution is not
controlled by this estimate. -/
theorem fixed_shift_shared_weighted (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) (h : F[X])
    (w₁ : PencilRow F n d₁ y → ℝ) (w₂ : PencilRow F n d₂ y → ℝ)
    (B₁ B₂ : ℝ) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
    (hw₁ : ∀ z ∈ S₁, |w₁ z|≤B₁) (hw₂ : ∀ z ∈ S₂, |w₂ z|≤B₂)
    (hy₁ : y<n-d₁) (hy₂ : y<n-d₂) :
    |∑ z ∈ sharedAtShift F n d₁ d₂ y slope S₁ S₂ h, w₁ z.1*w₂ z.2| ≤
      B₁*B₂*((min (n-d₁) (n-d₂) : ℕ) : ℝ)*(Fintype.card F : ℝ)^(2*n-(y+1)) := by
  let P := sharedAtShift F n d₁ d₂ y slope S₁ S₂ h
  have hc : (P.card : ℝ) ≤ (min (n-d₁) (n-d₂) : ℕ) *
      (Fintype.card F : ℝ)^(2*n-(y+1)) := by
    exact_mod_cast fixed_shift_shared_card F n d₁ d₂ y slope S₁ S₂ h hy₁ hy₂
  calc
    _ ≤ ∑ z ∈ P, |w₁ z.1*w₂ z.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ P,B₁*B₂ := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hz).1
      rw [abs_mul]
      exact mul_le_mul (hw₁ _ (Finset.mem_filter.1 hz₁).1)
        (hw₂ _ (Finset.mem_filter.1 hz₂).1) (abs_nonneg _) hB₁
    _ = (P.card : ℝ)*(B₁*B₂) := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (mul_nonneg hB₁ hB₂)).trans_eq (by ring)

/-- The shared-right covariance is uniformly negligible at each fixed
nonzero shift, after the exact empirical normalization on each row.
No such bound is asserted for the coprime-right contribution. -/
theorem normalized_fixed_shift_shared_covariance
    (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) (h : F[X])
    (w₁ : PencilRow F n d₁ y → ℝ) (w₂ : PencilRow F n d₂ y → ℝ)
    (B₁ B₂ : ℝ) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
    (hw₁ : ∀ z ∈ S₁, |w₁ z|≤B₁) (hw₂ : ∀ z ∈ S₂, |w₂ z|≤B₂)
    (hy₁ : y<n-d₁) (hy₂ : y<n-d₂) (h0 : h≠0) (hq : 2<Fintype.card F) :
    |((n : ℝ)^2/((Fintype.card F : ℝ)^n*singularSeries F h))^2 *
      ∑ z ∈ sharedAtShift F n d₁ d₂ y slope S₁ S₂ h, w₁ z.1*w₂ z.2| ≤
      B₁*B₂*(n : ℝ)^5/((singularSeries F 1)^2*(Fintype.card F : ℝ)^(y+1)) := by
  let q : ℝ := Fintype.card F
  let C := singularSeries F 1
  let Sh := singularSeries F h
  let Q := ∑ z ∈ sharedAtShift F n d₁ d₂ y slope S₁ S₂ h, w₁ z.1*w₂ z.2
  have hq' : 0<q := Nat.cast_pos.2 Fintype.card_pos
  have hC : 0<C := singularSeries_pos F hq one_ne_zero
  have hSh : 0<Sh := singularSeries_pos F hq h0
  have hSC : C≤Sh := singularSeries_one_le F hq h0
  have hM : (((min (n-d₁) (n-d₂)) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (min_le_left (n-d₁) (n-d₂)).trans (Nat.sub_le _ _)
  have hA : (n : ℝ)^2/(q^n*Sh) ≤ (n : ℝ)^2/(q^n*C) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (pow_pos hq' _) hC)
      (mul_le_mul_of_nonneg_left hSC (pow_nonneg hq'.le _))
  have hQ : |Q| ≤ B₁*B₂*(n : ℝ)*q^(2*n-(y+1)) := by
    refine (fixed_shift_shared_weighted F n d₁ d₂ y slope S₁ S₂ h w₁ w₂ B₁ B₂
      hB₁ hB₂ hw₁ hw₂ hy₁ hy₂).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (mul_nonneg hB₁ hB₂))
      (pow_nonneg hq'.le _)
  change |((n : ℝ)^2/(q^n*Sh))^2 * Q| ≤ B₁*B₂*(n : ℝ)^5/(C^2*q^(y+1))
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ((n : ℝ)^2/(q^n*C))^2 * (B₁*B₂*(n : ℝ)*q^(2*n-(y+1))) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) hQ (abs_nonneg _) (sq_nonneg _)
    _ = _ := by
      have he : (q^n)^2 = q^(2*n-(y+1))*q^(y+1) := by
        rw [←pow_mul,←pow_add]
        congr 1
        omega
      rw [div_pow,mul_pow,he]
      field_simp [hq'.ne',hC.ne']

def coprimeAtShift (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) (h : F[X]) :=
  (S₁.filter (fun z => rowShift F n d₁ y slope z=h) ×ˢ
   S₂.filter (fun z => rowShift F n d₂ y slope z=h)).filter
    (fun z => IsCoprime z.1.2.1.val z.2.2.1.val)

omit [Fintype F] in
/-- Exact signed covariance splitting at a genuine fixed shift.
Both terms retain the same original row restrictions. -/
theorem fixed_shift_covariance_split
    (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) (h : F[X])
    (w₁ : PencilRow F n d₁ y → ℝ) (w₂ : PencilRow F n d₂ y → ℝ) :
    pencilSignedSum F n d₁ y slope S₁ w₁ h*pencilSignedSum F n d₂ y slope S₂ w₂ h =
      (∑ z ∈ coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h, w₁ z.1*w₂ z.2) +
      (∑ z ∈ sharedAtShift F n d₁ d₂ y slope S₁ S₂ h, w₁ z.1*w₂ z.2) := by
  let T := S₁.filter (fun z => rowShift F n d₁ y slope z=h) ×ˢ
           S₂.filter (fun z => rowShift F n d₂ y slope z=h)
  let u (z : PencilRow F n d₁ y × PencilRow F n d₂ y) : ℝ := w₁ z.1*w₂ z.2
  have he : (∑ z ∈ T, u z) =
      pencilSignedSum F n d₁ y slope S₁ w₁ h*pencilSignedSum F n d₂ y slope S₂ w₂ h := by
    dsimp only [T]
    rw [Finset.sum_product]
    unfold u pencilSignedSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    change (∑ t ∈ S₂.filter (fun t => rowShift F n d₂ y slope t=h), w₁ z*w₂ t) = _
    exact (Finset.mul_sum ..).symm
  rw [← he]
  exact (Finset.sum_filter_add_sum_filter_not T
    (fun z => IsCoprime z.1.2.1.val z.2.2.1.val) u).symm

/-- At fixed h the normalized signed covariance may be replaced by its
coprime-right part with an explicit exponentially small error. This
does not make that remaining coprime-right part small. -/
theorem normalized_fixed_shift_coprime_reduction
    (n d₁ d₂ y : ℕ) (slope : Fˣ)
    (S₁ : Finset (PencilRow F n d₁ y)) (S₂ : Finset (PencilRow F n d₂ y)) (h : F[X])
    (w₁ : PencilRow F n d₁ y → ℝ) (w₂ : PencilRow F n d₂ y → ℝ)
    (B₁ B₂ : ℝ) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
    (hw₁ : ∀ z ∈ S₁, |w₁ z|≤B₁) (hw₂ : ∀ z ∈ S₂, |w₂ z|≤B₂)
    (hy₁ : y<n-d₁) (hy₂ : y<n-d₂) (h0 : h≠0) (hq : 2<Fintype.card F) :
    |normalizedPencilSigned F n d₁ y slope S₁ w₁ h *
      normalizedPencilSigned F n d₂ y slope S₂ w₂ h -
      ((n : ℝ)^2/((Fintype.card F : ℝ)^n*singularSeries F h))^2 *
        ∑ z ∈ coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h, w₁ z.1*w₂ z.2| ≤
      B₁*B₂*(n : ℝ)^5/((singularSeries F 1)^2*(Fintype.card F : ℝ)^(y+1)) := by
  let A := (n : ℝ)^2/((Fintype.card F : ℝ)^n*singularSeries F h)
  let C := ∑ z ∈ coprimeAtShift F n d₁ d₂ y slope S₁ S₂ h, w₁ z.1*w₂ z.2
  let Q := ∑ z ∈ sharedAtShift F n d₁ d₂ y slope S₁ S₂ h, w₁ z.1*w₂ z.2
  have hsplit : pencilSignedSum F n d₁ y slope S₁ w₁ h *
      pencilSignedSum F n d₂ y slope S₂ w₂ h = C+Q :=
    fixed_shift_covariance_split F n d₁ d₂ y slope S₁ S₂ h w₁ w₂
  have he : normalizedPencilSigned F n d₁ y slope S₁ w₁ h *
      normalizedPencilSigned F n d₂ y slope S₂ w₂ h - A^2*C = A^2*Q := by
    change (A*pencilSignedSum F n d₁ y slope S₁ w₁ h) *
      (A*pencilSignedSum F n d₂ y slope S₂ w₂ h) - A^2*C = A^2*Q
    linear_combination A^2*hsplit
  change |normalizedPencilSigned F n d₁ y slope S₁ w₁ h *
      normalizedPencilSigned F n d₂ y slope S₂ w₂ h - A^2*C| ≤ _
  rw [he]
  exact normalized_fixed_shift_shared_covariance F n d₁ d₂ y slope S₁ S₂ h w₁ w₂
    B₁ B₂ hB₁ hB₂ hw₁ hw₂ hy₁ hy₂ h0 hq

end SharedRight

end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PencilMoment
