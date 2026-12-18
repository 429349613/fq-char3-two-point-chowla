module

public import OddTwin.Core.CartierFactoredAnchors
import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# A bounded Bézout completion of the Cartier dot product

For a sufficiently asymmetric pair of coordinate boxes, the unweighted
dot-product map is onto by an elementary Bézout argument. Disjoint-slot
counts or this surjectivity do not establish that the completed second
factor is smooth.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical RatFunc
open OddTwin.CartierExactSourceSlice (incl mem_box_mul_iff)
open OddTwin.CartierWronskian (cartier cartierAddHom cartier_mul_pow)

noncomputable section

namespace OddTwin.CartierBoundedDotProduct

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- A coordinate tuple with no nonunit common divisor has a Bézout
combination equal to one. -/
theorem exists_bezout_coeffs (x : ι → F[X])
    (h : ∀ H : F[X], (∀ i, H ∣ x i) → IsUnit H) :
    ∃ v : ι → F[X], ∑ i, x i*v i = 1 := by
  let J : Ideal F[X] := Ideal.span (Set.range x)
  let D := Submodule.IsPrincipal.generator J
  have he : Ideal.span ({D} : Set F[X]) = J := Ideal.span_singleton_generator J
  have hd : IsUnit D := h D fun i =>
    Ideal.mem_span_singleton.mp (he.symm ▸ Ideal.subset_span (Set.mem_range_self i))
  have h1 : (1 : F[X]) ∈ J := he ▸ Ideal.mem_span_singleton.mpr (isUnit_iff_dvd_one.mp hd)
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  exact ⟨v, by simpa only [mul_comm] using hv⟩

/-- Any Frobenius-coordinate representation of a squarefree first
factor has primitive coordinates. -/
theorem coordinate_primitive_of_squarefree_frobenius_sum {p : ℕ} (hp : 2 ≤ p)
    (basis x : ι → F[X]) (hX : Squarefree (∑ i, basis i*(x i)^p)) :
    ∀ H : F[X], (∀ i, H ∣ x i) → IsUnit H := by
  intro H hH
  apply hX
  rw [← pow_two]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
    ((pow_dvd_pow H hp).trans (pow_dvd_pow_of_dvd (hH i) p)) _

private theorem mem_V_mono {A : F[X]} {a b : ℕ} (h : A ∈ V F a) (hab : a ≤ b) :
    A ∈ V F b := by
  rw [Polynomial.mem_degreeLT] at h ⊢
  exact h.trans_le (by exact_mod_cast hab)

/-- Solve a truncated dot product with specified coordinate caps:
reduce the Bézout multipliers modulo the distinguished coordinate,
then put the polynomial quotient in that one coordinate. This only
requires that each other cap reach its degree and that no product
of a reduced multiplier exceeds the output cutoff. -/
theorem exists_bounded_dot_product [DecidableEq ι] (x : ι → F[X]) (j : ι)
    (hj : x j ≠ 0) (hprim : ∀ H : F[X], (∀ i, H ∣ x i) → IsUnit H)
    {a : ℕ} (hdeg : ∀ i, (x i).natDegree+(x j).natDegree ≤ a)
    {Z : F[X]} (hZ : Z ∈ V F a) :
    ∃ y : ι → F[X], y j ∈ V F (a-(x j).natDegree) ∧
      (∀ i, i ≠ j → y i ∈ V F (x j).natDegree) ∧ (∑ i, x i*y i) = Z := by
  obtain ⟨v,hv⟩ := exists_bezout_coeffs x hprim
  let t := (x j).natDegree
  let H := C ((x j).leadingCoeff⁻¹)*(x j)
  have hl : (x j).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hj
  have hH : H.Monic := by
    dsimp only [H]
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl]
  have hHt : H.natDegree = t := natDegree_C_mul (inv_ne_zero hl)
  have hdivH : x j ∣ H := dvd_mul_left _ _
  let r (i : ι) := (Z*v i) %ₘ H
  have hr (i : ι) : r i ∈ V F t := by
    rw [Polynomial.mem_degreeLT, ← hHt, ← degree_eq_natDegree hH.ne_zero]
    exact degree_modByMonic_lt _ hH
  let S := ∑ i, x i*r i
  have hS : S ∈ V F a := by
    apply (V F a).sum_mem
    intro i _
    by_cases h : x i = 0
    · simp [h]
    · exact mem_V_mono ((mem_box_mul_iff h t).mpr (hr i)) (hdeg i)
  have hdvd : x j ∣ Z-S := by
    have hs : (∑ i, x i*(Z*v i-r i)) = Z-S := by
      simp only [mul_sub, Finset.sum_sub_distrib, S]
      have he (i : ι) : x i*(Z*v i) = Z*(x i*v i) := by ring
      simp_rw [he, ← Finset.mul_sum, hv, mul_one]
    rw [← hs]
    refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hdivH.trans (dvd_neg.mp ?_)) _
    convert dvd_modByMonic_sub (Z*v i) H using 1
    rw [neg_sub]
  obtain ⟨w,hw⟩ := hdvd
  have hw' : w ∈ V F (a-t) := by
    have ha : t ≤ a := by have ht := hdeg j; dsimp [t] at *; omega
    have hh : x j*w ∈ V F a := hw ▸ (V F a).sub_mem hZ hS
    rw [show a=t+(a-t) by omega] at hh
    exact (mem_box_mul_iff hj (a-t)).mp hh
  let y (i : ι) := r i + if i=j then w else 0
  refine ⟨y,?_,?_,?_⟩
  · have ht : t ≤ a-t := by have hh := hdeg j; dsimp [t] at *; omega
    simpa only [y, ite_true, t] using (V F (a-t)).add_mem (mem_V_mono (hr j) ht) hw'
  · intro i hi
    simpa only [y, ite_eq_right hi, add_zero] using hr i
  · simp only [y, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    change S+x j*w=Z
    rw [← hw]
    ring

/-- The same unweighted construction for arbitrary caps which contain
the explicit Bézout sub-box. -/
theorem exists_dot_product_in_caps [DecidableEq ι] (x : ι → F[X]) (j : ι)
    (hj : x j ≠ 0) (hprim : ∀ H : F[X], (∀ i, H ∣ x i) → IsUnit H)
    {a : ℕ} (cap : ι → ℕ) (hdeg : ∀ i, (x i).natDegree+(x j).natDegree ≤ a)
    (hjcap : a-(x j).natDegree ≤ cap j)
    (hcap : ∀ i, i ≠ j → (x j).natDegree ≤ cap i)
    {Z : F[X]} (hZ : Z ∈ V F a) :
    ∃ y : (i : ι) → V F (cap i), (∑ i, x i*(y i).val) = Z := by
  obtain ⟨y,hy,hother,he⟩ := exists_bounded_dot_product x j hj hprim hdeg hZ
  refine ⟨fun i => ⟨y i,?_⟩, he⟩
  by_cases hi : i = j
  · subst i
    exact mem_V_mono hy hjcap
  · exact mem_V_mono (hother i hi) (hcap i hi)

section Cartier

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP F p] [PerfectRing F p]

/-- Given the dual basis pairing, Frobenius coordinates turn the
actual product numerator into the dot product under Cartier.
The duality is an explicit algebraic input in this theorem. -/
theorem cartier_factored_sum_eq_dot [DecidableEq ι] (B : F[X]) (U V x y : ι → F[X])
    (hdual : ∀ i j, cartier (p := p) (incl (U i*V j)/(incl B)^2) =
      if i=j then 1 else 0) :
    cartier (p := p) (incl ((∑ i, U i*(x i)^p)*(∑ j, V j*(y j)^p))/(incl B)^2) =
      incl (∑ i, x i*y i) := by
  change (cartierAddHom (p := p)) (incl ((∑ i, U i*(x i)^p)*(∑ j, V j*(y j)^p))/(incl B)^2) = _
  rw [Finset.sum_mul_sum]
  simp only [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : ι) :
      cartier (p := p) (incl (U i*(x i)^p*(V j*(y j)^p))/(incl B)^2) =
        if i=j then incl (x i*y j) else 0 := by
    have hf : incl (U i*(x i)^p*(V j*(y j)^p))/(incl B)^2 =
        (incl (x i*y j))^p*(incl (U i*V j)/(incl B)^2) := by
      simp only [map_mul, map_pow, mul_pow, div_eq_mul_inv]
      ring
    rw [hf, cartier_mul_pow, hdual]
    split <;> simp
  change (∑ j, cartier (p := p) (incl (U i*(x i)^p*(V j*(y j)^p))/(incl B)^2)) = _
  simp_rw [h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Cartier

end OddTwin.CartierBoundedDotProduct
