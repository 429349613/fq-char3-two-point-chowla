module

public import OddTwin.Core.MarkAlgebra

@[expose] public section

open OddTwin.Mark
open scoped BigOperators Classical

namespace OddTwin.SawinFixedDegreeMark

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Integral marked degree of the actual labelled subset. Degrees can
repeat, but distinct labels are never merged. -/
def degree (d : α → ℕ) (L : Finset α) : ℕ := ∑ i ∈ L, d i

/-- The real signed degree-cell coefficient, before tie and mass weights. -/
noncomputable def signedCoeff (d : α → ℕ) (k : ℕ) : ℝ :=
  ∑ L ∈ (Finset.univ : Finset (Finset α)).filter (fun L => degree d L = k),
    mobiusSign Lᶜ

omit [Fintype α] [DecidableEq α] in
theorem mass_eq_integral_degree (n : ℕ) (d : α → ℕ) (L : Finset α) :
    mass (fun i => (d i : ℝ)/n) L = (degree d L : ℝ)/n := by
  simp only [mass, degree, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]

/-- Exact grouping with any scalar function of the marked degree. -/
theorem group_degree (n : ℕ) (d : α → ℕ) (hd : (∑ i, d i) = n) (w : ℕ → ℝ) :
    (∑ L : Finset α, w (degree d L) * mobiusSign Lᶜ) =
      ∑ k ∈ Finset.range (n+1), w k * signedCoeff d k := by
  have hmap (L : Finset α) (_ : L ∈ (Finset.univ : Finset (Finset α))) :
      degree d L ∈ Finset.range (n+1) := by
    have hL : degree d L ≤ ∑ i, d i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [hd] at hL
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hL)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro k _
  unfold signedCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L hL
  rw [(Finset.mem_filter.mp hL).2]

/-- Exact production Mark.Z grouped by the integral degrees. In particular
the central half weight attaches to the *cell* k/n=1/2, not to a factor tag. -/
theorem markZ_as_fixed_degree_cells (n : ℕ) (d : α → ℕ) (hd : (∑ i, d i) = n)
    (I : Set ℝ) (f : ℝ → ℝ) :
    Z (fun i => (d i : ℝ)/n) I f =
      ∑ k ∈ Finset.range (n+1),
        (if (k : ℝ)/n ∈ I then tieWeight ((k : ℝ)/n) * f ((k : ℝ)/n) else 0) *
          signedCoeff d k := by
  classical
  rw [← group_degree n d hd]
  unfold Z
  simp only [mass_eq_integral_degree, ite_mul, zero_mul]

/-- The exact two-mark grouping for every product-independent kernel, even a
nonseparable one. Use the kernel to include both interval/tie weights and the
§5 free coefficient. This is only an algebraic identity, not a bound for
empirical averaging or a proof of the signed-compression replacement. -/
theorem bivariate_group_degree (n : ℕ) (d : α → ℕ) (e : β → ℕ)
    (hd : (∑ i, d i) = n) (he : (∑ i, e i) = n) (K : ℕ → ℕ → ℝ) :
    (∑ L : Finset α, ∑ U : Finset β,
      K (degree d L) (degree e U) * mobiusSign Lᶜ * mobiusSign Uᶜ) =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
        K i j * signedCoeff d i * signedCoeff e j := by
  have hU (L : Finset α) := group_degree n e he (fun j => K (degree d L) j * mobiusSign Lᶜ)
  simp_rw [hU]
  rw [Finset.sum_comm]
  have hi (j : ℕ) := group_degree n d hd (fun i => K i j)
  calc
    _ = ∑ j ∈ Finset.range (n+1),
        (∑ L : Finset α, K (degree d L) j * mobiusSign Lᶜ) * signedCoeff e j := by
      simp only [Finset.sum_mul]
    _ = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1),
        K i j * signedCoeff d i * signedCoeff e j := by
      simp_rw [hi, Finset.sum_mul]
    _ = _ := Finset.sum_comm

/-- Changing the labels without changing their integral degrees cannot
change a signed degree-cell coefficient, even when degrees repeat. -/
theorem signedCoeff_relabel (φ : α ≃ β) (d : α → ℕ) (e : β → ℕ)
    (h : ∀ a, e (φ a) = d a) (k : ℕ) :
    signedCoeff d k = signedCoeff e k := by
  classical
  unfold signedCoeff
  simp only [Finset.sum_filter]
  refine Fintype.sum_equiv φ.finsetCongr _ _ ?_
  intro L
  have hd : degree e (φ.finsetCongr L) = degree d L := by
    simp only [degree, Equiv.finsetCongr_apply, Finset.sum_map, Function.Embedding.coeFn_mk, h]
  have hc : ((φ.finsetCongr L)ᶜ).card = (Lᶜ).card := by
    simpa only [Finset.card_compl, Equiv.finsetCongr_apply, Finset.card_map] using
      congrArg (fun n : ℕ => n - L.card) (Fintype.card_congr φ).symm
  simp only [hd, mobiusSign, hc]

#print axioms signedCoeff_relabel
#print axioms markZ_as_fixed_degree_cells
#print axioms bivariate_group_degree

end OddTwin.SawinFixedDegreeMark
