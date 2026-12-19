module

public import OddTwin.Track3.VerifiedTrack3

/-!
# Conditional terminal boundary refinement and exact elementary Möbius edge cases

The six eigenvalues in the terminal theorem are explicit hypotheses. The cohomological
construction and its trace identity are not declared as axioms here.
-/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanMobiusCorrelation
noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Apply the six-root bound on the quotient by the two boundary inertia invariants
whose Frobenius eigenvalues are 1 and q. No sheaf construction is asserted here. -/
theorem centered_norm_correlation_le_six_of_boundary_trace
    (ψ : AddChar F ℂ) (a b k : F) {d : ℕ} (hd : d ≤ 6) (eig : Fin d → ℂ)
    (hwt : ∀ i, ‖eig i‖ ≤ (Fintype.card F : ℝ)*Real.sqrt (Fintype.card F))
    (htrace : correlation ψ a b k =
      -((Fintype.card F : ℂ)+1) - ∑ i, eig i) :
    ‖correlation ψ a b k + ((Fintype.card F : ℂ)+1)‖ ≤
      6*(Fintype.card F : ℝ)*Real.sqrt (Fintype.card F) := by
  rw [htrace, show (-((Fintype.card F : ℂ)+1) - ∑ i, eig i +
      ((Fintype.card F : ℂ)+1)) = -(∑ i, eig i) by ring, norm_neg]
  have hd' : (d : ℝ) ≤ 6 := by exact_mod_cast hd
  calc
    _ ≤ ∑ i, ‖eig i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, (Fintype.card F : ℝ)*Real.sqrt (Fintype.card F) :=
      sum_le_sum fun i _ => hwt i
    _ = (d : ℝ)*((Fintype.card F : ℝ)*Real.sqrt (Fintype.card F)) := by simp
    _ ≤ 6*((Fintype.card F : ℝ)*Real.sqrt (Fintype.card F)) :=
      mul_le_mul_of_nonneg_right hd' (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

theorem norm_correlation_le_six_plus_boundary
    (ψ : AddChar F ℂ) (a b k : F) {d : ℕ} (hd : d ≤ 6) (eig : Fin d → ℂ)
    (hwt : ∀ i, ‖eig i‖ ≤ (Fintype.card F : ℝ)*Real.sqrt (Fintype.card F))
    (htrace : correlation ψ a b k =
      -((Fintype.card F : ℂ)+1) - ∑ i, eig i) :
    ‖correlation ψ a b k‖ ≤
      6*(Fintype.card F : ℝ)*Real.sqrt (Fintype.card F) + Fintype.card F + 1 := by
  let Q : ℂ := (Fintype.card F : ℂ)+1
  have hQ : ‖Q‖ = (Fintype.card F : ℝ)+1 := by
    simpa [Q, Nat.cast_add, Nat.cast_one] using
      Complex.norm_natCast (Fintype.card F + 1)
  have he := centered_norm_correlation_le_six_of_boundary_trace ψ a b k hd eig hwt htrace
  calc
    _ = ‖(correlation ψ a b k+Q)-Q‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖correlation ψ a b k+Q‖+‖Q‖ := norm_sub_le _ _
    _ ≤ _ := by rw [hQ, add_assoc]; exact add_le_add he le_rfl

private theorem K₂_sum_nonzero_boundary (ψ : AddChar F ℂ) (hp : ψ ≠ 1) :
    (∑ s ∈ (univ : Finset F).erase 0, K₂ ψ s) = 1 := by
  rw [sum_erase_eq_sub (mem_univ (0:F)), sum_K₂ ψ hp, K₂_zero ψ hp]
  norm_num

/-- With α=0 and k≠0 the Möbius map is constant on the summation domain. -/
theorem correlation_zero_first_slope (ψ : AddChar F ℂ) (hp : ψ ≠ 1)
    (b : F) {k : F} (hk : k ≠ 0) :
    correlation ψ 0 b k = K₂ ψ (b/k) := by
  have hD : (univ : Finset F).filter (fun s : F => s ≠ 0 ∧ k*s+0 ≠ 0) =
      univ.erase 0 := by
    ext s
    simp [hk]
  rw [correlation, hD]
  have h (s : F) (hs : s ∈ (univ : Finset F).erase 0) :
      b*s/(k*s+0)=b/k := by
    have hne := (mem_erase.mp hs).1
    rw [add_zero]
    field_simp [hk,hne]
  calc
    _ = ∑ s ∈ (univ : Finset F).erase 0, K₂ ψ s*K₂ ψ (b/k) := by
      refine sum_congr rfl fun s hs => ?_
      rw [h s hs]
      simp only [K₂_eq]
    _ = _ := by rw [← sum_mul, K₂_sum_nonzero_boundary ψ hp, one_mul]

theorem correlation_zero_first_zero_frequency (ψ : AddChar F ℂ) (b : F) :
    correlation ψ 0 b 0 = 0 := by simp [correlation]

private theorem orthog_boundary (ψ : AddChar F ℂ) (hp : ψ ≠ 1) (d : F) :
    (∑ y : F, ψ (y*d)) = if d=0 then (Fintype.card F : ℂ) else 0 := by
  simpa only [AddChar.mulShift_apply, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift d (AddChar.IsPrimitive.of_ne_one hp)

/-- Exact normalized scaling covariance: the equal-wild-point case can be treated by
finite orthogonality, not by a spurious extension of the degree-one Möbius bound. -/
theorem sum_scalar_K₂ (ψ : AddChar F ℂ) (hp : ψ ≠ 1) {lam : F} (hlam : lam ≠ 0) :
    (∑ s : F, K₂ ψ s*K₂ ψ (lam*s)) =
      (Fintype.card F : ℂ)*∑ u : Fˣ, ψ ((1-lam)*(u:F)) := by
  have horder : (∑ s : F, K₂ ψ s*K₂ ψ (lam*s)) =
      ∑ s : F, ∑ u : Fˣ, ∑ v : Fˣ,
      ψ ((u:F)+s*((u⁻¹:Fˣ):F))*ψ ((v:F)+lam*s*((v⁻¹:Fˣ):F)) := by
    simp only [K₂_eq, kloostermanSum, one_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_mul]
    simp_rw [mul_sum]
  rw [horder, sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have hinner (v : Fˣ) :
      (∑ s : F, ψ ((u:F)+s*((u⁻¹:Fˣ):F))*ψ ((v:F)+lam*s*((v⁻¹:Fˣ):F))) =
      ψ ((u:F)+(v:F)) *
        (if ((u⁻¹:Fˣ):F)+lam*((v⁻¹:Fˣ):F)=0 then (Fintype.card F:ℂ) else 0) := by
    rw [← orthog_boundary ψ hp, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hinner]
  let v₀ : Fˣ := Units.mk0 (-lam*(u:F)) (mul_ne_zero (neg_ne_zero.mpr hlam) u.ne_zero)
  have hv (v : Fˣ) : ((u⁻¹:Fˣ):F)+lam*((v⁻¹:Fˣ):F)=0 ↔ v=v₀ := by
    rw [Units.ext_iff, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    change (u:F)⁻¹+lam*(v:F)⁻¹=0 ↔ (v:F)= -lam*(u:F)
    rw [← one_div, ← div_eq_mul_inv, div_add_div _ _ u.ne_zero v.ne_zero,
      div_eq_zero_iff]
    simp only [one_mul, mul_ne_zero u.ne_zero v.ne_zero, or_false]
    constructor <;> intro h <;> linear_combination h
  simp only [hv]
  rw [sum_eq_single v₀]
  · rw [ite_eq_left rfl, mul_comm]
    congr 2
    change (u:F)+(-lam)*(u:F)=(1-lam)*(u:F)
    ring
  · intro v _ hne
    simp [hne]
  · intro hm
    exact (hm (mem_univ _)).elim

private theorem sum_units_sub_zero_boundary (g : F → ℂ) :
    (∑ u : Fˣ, g (u:F)) = (∑ x : F, g x)-g 0 := by
  have hs : (univ.image fun u : Fˣ => (u:F)) = univ.erase (0:F) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u,hu⟩ => ⟨hu ▸ u.ne_zero,trivial⟩,
      fun ⟨hx,_⟩ => ⟨Units.mk0 x hx,rfl⟩⟩
  rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hs,
    sum_erase_eq_sub (mem_univ (0:F))]

/-- At k=0 both wild poles coincide. Precisely at scaling factor 1 the exact
correlation has the q² contribution. -/
theorem correlation_zero_frequency_nonzero_slopes
    (ψ : AddChar F ℂ) (hp : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    correlation ψ a b 0 =
      if b=a then (Fintype.card F : ℂ)*((Fintype.card F : ℂ)-1)-1
      else -(Fintype.card F : ℂ)-1 := by
  let lam := b/a
  have hD : (univ : Finset F).filter (fun s : F => s ≠ 0 ∧ 0*s+a ≠ 0) =
      univ.erase 0 := by
    ext s
    simp [ha]
  have harg (s : F) : b*s/(0*s+a) = lam*s := by
    simp only [zero_mul, zero_add, lam, div_eq_mul_inv]
    ring
  simp only [correlation, hD, harg, ← K₂_eq]
  rw [sum_erase_eq_sub (mem_univ (0:F)), mul_zero, K₂_zero ψ hp,
    sum_scalar_K₂ ψ hp (div_ne_zero hb ha)]
  rw [sum_units_sub_zero_boundary (fun x : F => ψ ((1-lam)*x))]
  have hfull : (∑ x : F, ψ ((1-lam)*x)) =
      if lam=1 then (Fintype.card F : ℂ) else 0 := by
    rw [show (∑ x : F, ψ ((1-lam)*x)) = ∑ x : F, ψ (x*(1-lam)) by
      simp_rw [mul_comm (1-lam)]]
    rw [orthog_boundary ψ hp (1-lam)]
    by_cases hh : lam=1
    · simp [hh]
    · simp [sub_ne_zero.mpr (Ne.symm hh), hh]
  have hlam : lam=1 ↔ b=a := by
    dsimp [lam]
    rw [div_eq_iff ha, one_mul]
  rw [hfull, mul_zero, ψ.map_zero_eq_one]
  by_cases hh : b=a
  · rw [ite_eq_left (hlam.mpr hh), ite_eq_left hh]
    ring
  · rw [ite_eq_right (fun h => hh (hlam.mp h)), ite_eq_right hh]
    ring

theorem correlation_zero_second_zero_frequency
    (ψ : AddChar F ℂ) (hp : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    correlation ψ a 0 0 = -1 := by
  have hD : (univ : Finset F).filter (fun s : F => s ≠ 0 ∧ 0*s+a ≠ 0) =
      univ.erase 0 := by
    ext s
    simp [ha]
  rw [correlation, hD]
  simp only [zero_mul, zero_div, ← K₂_eq, K₂_zero ψ hp]
  rw [← sum_mul, K₂_sum_nonzero_boundary ψ hp, one_mul]


/-- A change of nontrivial additive character rescales the Kl₂ argument by the square
of the character's multiplicative shift. This is relevant when CRT twists on the two
completed copies differ. -/
theorem K₂_mulShift_scale (ψ : AddChar F ℂ) {r : F} (hr : r ≠ 0) (t : F) :
    K₂ (ψ.mulShift r) t = K₂ ψ (r^2*t) := by
  rw [K₂_eq, K₂_eq]
  unfold kloostermanSum
  let e := Equiv.mulLeft (Units.mk0 r hr)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp only [e, Equiv.coe_mulLeft, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val,
    one_mul, AddChar.mulShift_apply]
  congr 1
  field_simp [hr,x.ne_zero]

/-- The general two-character finite correlation reduces to the same-character one with
the scalar-rescaled second numerator. -/
theorem two_characters_correlation_scale (ψ : AddChar F ℂ) {r : F} (hr : r ≠ 0)
    (a b k : F) :
    (∑ x ∈ (univ : Finset F).filter (fun x => x ≠ 0 ∧ k*x+a ≠ 0),
      K₂ ψ x*K₂ (ψ.mulShift r) (b*x/(k*x+a))) = correlation ψ a (r^2*b) k := by
  rw [correlation]
  refine sum_congr rfl fun x _ => ?_
  rw [K₂_mulShift_scale ψ hr, K₂_eq, K₂_eq]
  congr 2
  ring


end
end OddTwin.KloostermanMobiusCorrelation
#print axioms OddTwin.KloostermanMobiusCorrelation.centered_norm_correlation_le_six_of_boundary_trace
#print axioms OddTwin.KloostermanMobiusCorrelation.norm_correlation_le_six_plus_boundary
#print axioms OddTwin.KloostermanMobiusCorrelation.correlation_zero_first_slope
#print axioms OddTwin.KloostermanMobiusCorrelation.sum_scalar_K₂

#print axioms OddTwin.KloostermanMobiusCorrelation.correlation_zero_frequency_nonzero_slopes
#print axioms OddTwin.KloostermanMobiusCorrelation.correlation_zero_second_zero_frequency

#print axioms OddTwin.KloostermanMobiusCorrelation.two_characters_correlation_scale
