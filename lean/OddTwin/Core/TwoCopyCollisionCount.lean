module

public import OddTwin.Core.Basic
public import OddTwin.Core.MinimalPrimeStrip
public import OddTwin.Core.TwoCopyWronskian
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.Perfect
public import Mathlib.SetTheory.Cardinal.NatCard

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Counting exact two-copy Wronskian collisions

A fixed separable smoothing multiplier gives an exact count of the
nonempty equality fibre in a monic-box parameter. Conversely, for fixed
admissible cofactors there is at most one irreducible smoothing multiplier
for which equality occurs. Neither result is a signed character-sum bound.
-/

open Polynomial
open OddTwin.CartierWronskian (wronskian)
open OddTwin.TwoCopyWronskian (wronskian_cofactor_shift)

namespace OddTwin.TwoCopyCollisionCount

@[expose] public section

variable {F : Type*} [Field F]

noncomputable def cofactorDifferential (D x : F[X]) : F[X] :=
  D.derivative * x - D * x.derivative

theorem cofactorDifferential_add (D x z : F[X]) :
    cofactorDifferential D (x + z) = cofactorDifferential D x + cofactorDifferential D z := by
  simp only [cofactorDifferential, derivative_add]
  ring

theorem cofactorDifferential_sub (D x z : F[X]) :
    cofactorDifferential D (x - z) = cofactorDifferential D x - cofactorDifferential D z := by
  simp only [cofactorDifferential, derivative_sub]
  ring

theorem cofactorDifferential_mul_self (D z : F[X]) :
    cofactorDifferential D (D * z) = -(D ^ 2 * z.derivative) := by
  simp only [cofactorDifferential, derivative_mul]
  ring

/-- A separable multiplier forces every kernel polynomial to be divisible
by the multiplier; the quotient is derivative-zero. -/
theorem kernel_iff_dvd_derivative (D x : F[X]) (hD : D.Separable) :
    cofactorDifferential D x = 0 ↔ ∃ z : F[X], x = D * z ∧ z.derivative = 0 := by
  constructor
  · intro hx
    have hc : IsCoprime D D.derivative := (Polynomial.separable_def D).mp hD
    have hdx : D ∣ x := hc.dvd_of_dvd_mul_left (by
      rw [sub_eq_zero.mp hx]
      exact dvd_mul_right _ _)
    obtain ⟨z, rfl⟩ := hdx
    rw [cofactorDifferential_mul_self, neg_eq_zero, mul_eq_zero] at hx
    exact ⟨z, rfl, hx.resolve_left (pow_ne_zero _ hD.ne_zero)⟩
  · rintro ⟨z, rfl, hz⟩
    rw [cofactorDifferential_mul_self, hz, mul_zero, neg_zero]

/-- Number of possible coefficients in the contracted kernel polynomial. -/
def kernelLength (p m d : ℕ) : ℕ := (m - d + (p - 1)) / p

theorem mem_box_mul_expand_iff {D x : F[X]} (hD : D ≠ 0) {p m : ℕ} (hp : 0 < p) :
    D * expand F p x ∈ V F m ↔ x ∈ V F (kernelLength p m D.natDegree) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hE : expand F p x ≠ 0 := fun h =>
      hx (expand_injective hp (h.trans (map_zero _).symm))
    rw [Polynomial.mem_degreeLT, Polynomial.mem_degreeLT,
      ← natDegree_lt_iff_degree_lt (mul_ne_zero hD hE), ← natDegree_lt_iff_degree_lt hx,
      natDegree_mul hD hE, natDegree_expand, kernelLength, Nat.lt_div_iff_mul_lt hp]
    omega

/-- The exact kernel of the polynomial differential map in the additive box. -/
noncomputable def kernelBoxEquiv {p m : ℕ} [CharP F p] (hp : 0 < p) (D : F[X])
    (hD : D.Separable) :
    V F (kernelLength p m D.natDegree) ≃ {x : V F m // cofactorDifferential D x.1 = 0} := by
  let f (x : V F (kernelLength p m D.natDegree)) :
      {x : V F m // cofactorDifferential D x.1 = 0} :=
    ⟨⟨D * expand F p x.1, (mem_box_mul_expand_iff hD.ne_zero hp).mpr x.2⟩,
      (kernel_iff_dvd_derivative _ _ hD).mpr ⟨expand F p x.1, rfl, by
        rw [derivative_expand, CharP.cast_eq_zero F[X] p, zero_mul, mul_zero]⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hv := congrArg (fun z : {x : V F m // cofactorDifferential D x.1 = 0} => z.1.1) h
    change D * expand F p x.1 = D * expand F p y.1 at hv
    exact Subtype.ext (expand_injective hp (mul_left_cancel₀ hD.ne_zero hv))
  · rintro ⟨x, hx⟩
    obtain ⟨z, hsource, hz⟩ := (kernel_iff_dvd_derivative D x.1 hD).mp hx
    have he : expand F p (contract p z) = z := expand_contract p hz hp.ne'
    have hh : contract p z ∈ V F (kernelLength p m D.natDegree) := by
      apply (mem_box_mul_expand_iff hD.ne_zero hp).mp
      rw [he, ← hsource]
      exact x.2
    refine ⟨⟨contract p z, hh⟩, Subtype.ext (Subtype.ext ?_)⟩
    change D * expand F p (contract p z) = x.1
    rw [he, hsource]

theorem card_kernel_box [Fintype F] {p m : ℕ} [CharP F p] (hp : 0 < p) (D : F[X])
    (hD : D.Separable) :
    Nat.card {x : V F m // cofactorDifferential D x.1 = 0} =
      (Fintype.card F) ^ kernelLength p m D.natDegree := by
  rw [← Nat.card_congr (kernelBoxEquiv (m := m) hp D hD), Nat.card_eq_fintype_card, card_V]

/-- Translate any populated fibre to the kernel. -/
noncomputable def fibreEquivKernel (D t : F[X]) {m : ℕ}
    (x₀ : V F m) (h₀ : cofactorDifferential D x₀.1 = t) :
    {x : V F m // cofactorDifferential D x.1 = t} ≃
      {x : V F m // cofactorDifferential D x.1 = 0} where
  toFun x := ⟨x.1 - x₀, by
    change cofactorDifferential D (x.1.1 - x₀.1) = 0
    rw [cofactorDifferential_sub, x.2, h₀, sub_self]⟩
  invFun x := ⟨x.1 + x₀, by
    change cofactorDifferential D (x.1.1 + x₀.1) = t
    rw [cofactorDifferential_add, x.2, h₀, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel ..)
  right_inv x := Subtype.ext (add_sub_cancel_right ..)

noncomputable def movingWronskian (D G C₀ x : F[X]) : F[X] :=
  wronskian (D * G) (C₀ - G * x)

theorem movingWronskian_eq (D G C₀ x : F[X]) :
    movingWronskian D G C₀ x = wronskian (D * G) C₀ + G ^ 2 * cofactorDifferential D x :=
  wronskian_cofactor_shift D G C₀ x

theorem monic_sq_ne_of_ne {G₁ G₂ : F[X]} (h₁ : G₁.Monic) (h₂ : G₂.Monic)
    (hodd : (2 : F) ≠ 0) (h : G₁ ≠ G₂) : G₁ ^ 2 ≠ G₂ ^ 2 := by
  intro he
  have hfact : (G₁ - G₂) * (G₁ + G₂) = 0 := by linear_combination he
  have hs := (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr h)
  have hh : G₁ = -G₂ := (eq_neg_of_add_eq_zero_left hs)
  have hl := congrArg leadingCoeff hh
  rw [leadingCoeff_neg, h₁.leadingCoeff, h₂.leadingCoeff] at hl
  exact hodd (by linear_combination hl)

theorem moving_collision_iff_fibre {D G₁ G₂ C₁ C₂ x z : F[X]}
    (hG : G₁ ^ 2 ≠ G₂ ^ 2)
    (hz : movingWronskian D G₁ C₁ z = movingWronskian D G₂ C₂ z) :
    movingWronskian D G₁ C₁ x = movingWronskian D G₂ C₂ x ↔
      cofactorDifferential D x = cofactorDifferential D z := by
  simp only [movingWronskian_eq] at hz ⊢
  constructor
  · intro hx
    have hh : (G₁ ^ 2 - G₂ ^ 2) * (cofactorDifferential D x - cofactorDifferential D z) = 0 := by
      linear_combination hx - hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hG))
  · intro h
    rw [h]
    exact hz

/-- No (x)-dependent coefficient losses: a populated equality fibre has
exactly the size of the box kernel. -/
theorem card_moving_collision_of_point [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D G₁ G₂ C₁ C₂ : F[X]} (hD : D.Separable)
    (hG : G₁ ^ 2 ≠ G₂ ^ 2) (z : V F m)
    (hz : movingWronskian D G₁ C₁ z.1 = movingWronskian D G₂ C₂ z.1) :
    Nat.card {x : V F m // movingWronskian D G₁ C₁ x.1 = movingWronskian D G₂ C₂ x.1} =
      (Fintype.card F) ^ kernelLength p m D.natDegree := by
  let e := Equiv.subtypeEquivRight (fun x : V F m => moving_collision_iff_fibre (x := x.1) hG hz)
  rw [Nat.card_congr e,
    Nat.card_congr (fibreEquivKernel D (cofactorDifferential D z.1) z rfl), card_kernel_box hp D hD]

theorem card_moving_collision_le [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 0 < p) {D G₁ G₂ C₁ C₂ : F[X]} (hD : D.Separable) (hG : G₁ ^ 2 ≠ G₂ ^ 2) :
    Nat.card {x : V F m // movingWronskian D G₁ C₁ x.1 = movingWronskian D G₂ C₂ x.1} ≤
      (Fintype.card F) ^ kernelLength p m D.natDegree := by
  classical
  by_cases h : Nonempty {x : V F m // movingWronskian D G₁ C₁ x.1 = movingWronskian D G₂ C₂ x.1}
  · exact (card_moving_collision_of_point hp hD hG h.some.1 h.some.2).le
  · exact (Finite.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)).le.trans (Nat.zero_le _)

theorem wronskian_mul_first (D G C₀ : F[X]) :
    wronskian (D * G) C₀ = D * wronskian G C₀ - D.derivative * (G * C₀) := by
  simp only [wronskian, derivative_mul]
  ring

/-- Two coprime actual multiplier factors cannot have both the common
product and the common plain Wronskian. -/
theorem product_and_wronskian_not_both_equal
    {G₁ G₂ C₁ C₂ : F[X]} (hG : IsCoprime G₁ G₂) (hG₁ : G₁.Separable)
    (hd : 0 < G₁.natDegree) (hC : C₁ ≠ 0) (hodd : (2 : F) ≠ 0) :
    ¬ (G₁ * C₁ = G₂ * C₂ ∧ wronskian G₁ C₁ = wronskian G₂ C₂) := by
  rintro ⟨hprod, hw⟩
  have hdp := congrArg derivative hprod
  simp only [derivative_mul] at hdp
  simp only [wronskian] at hw
  have two_ne : (2 : F[X]) ≠ 0 := by
    rw [← Polynomial.C_ofNat]
    exact Polynomial.C_ne_zero.mpr hodd
  have htwo : 2 * (G₁.derivative * C₁ - G₂.derivative * C₂) = 0 := by
    linear_combination hdp - hw
  have he := sub_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left two_ne)
  have hprod' : C₁ * (G₁.derivative * G₂ - G₁ * G₂.derivative) = 0 := by
    linear_combination G₂ * he - G₂.derivative * hprod
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp hprod').resolve_left hC)
  have hdvd : G₁ ∣ G₁.derivative :=
    hG.dvd_of_dvd_mul_right (he'.symm ▸ dvd_mul_right G₁ G₂.derivative)
  have hNZ : G₁.derivative ≠ 0 := by
    intro hn
    have hc := (Polynomial.separable_def G₁).mp hG₁
    rw [hn, isCoprime_zero_right] at hc
    exact hd.ne' (natDegree_eq_zero_of_isUnit hc)
  exact (not_le_of_gt (natDegree_derivative_lt hd.ne')) (natDegree_le_of_dvd hdvd hNZ)

/-- If two distinct monic irreducibles solved the same nontrivial
log-derivative equation, one would divide its own derivative. -/
theorem unique_smoothing_prime [Finite F]
    {G₁ G₂ C₁ C₂ D₁ D₂ : F[X]}
    (hG : IsCoprime G₁ G₂) (hG₁ : G₁.Separable) (hd : 0 < G₁.natDegree)
    (hC : C₁ ≠ 0) (hodd : (2 : F) ≠ 0)
    (hD₁ : D₁.Monic) (hD₂ : D₂.Monic) (hi₁ : Irreducible D₁) (hi₂ : Irreducible D₂)
    (h₁ : wronskian (D₁ * G₁) C₁ = wronskian (D₁ * G₂) C₂)
    (h₂ : wronskian (D₂ * G₁) C₁ = wronskian (D₂ * G₂) C₂) :
    D₁ = D₂ := by
  let U := wronskian G₁ C₁ - wronskian G₂ C₂
  let V₀ := G₁ * C₁ - G₂ * C₂
  have he₁ : D₁ * U = D₁.derivative * V₀ := by
    simp only [wronskian_mul_first] at h₁
    dsimp only [U, V₀]
    linear_combination h₁
  have he₂ : D₂ * U = D₂.derivative * V₀ := by
    simp only [wronskian_mul_first] at h₂
    dsimp only [U, V₀]
    linear_combination h₂
  have hV : V₀ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he₁
    exact product_and_wronskian_not_both_equal hG hG₁ hd hC hodd
      ⟨sub_eq_zero.mp hz, sub_eq_zero.mp ((mul_eq_zero.mp he₁).resolve_left hD₁.ne_zero)⟩
  have hcross : (D₁ * D₂.derivative - D₂ * D₁.derivative) * V₀ = 0 := by
    linear_combination D₂ * he₁ - D₁ * he₂
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_right hV)
  by_contra hn
  have hdvd : ¬ D₁ ∣ D₂ := by
    intro hp
    have ha := hi₁.associated_of_dvd hi₂ hp
    exact hn (eq_of_monic_of_dvd_of_natDegree_le hD₁ hD₂ hp
      (natDegree_le_of_dvd ha.symm.dvd hD₁.ne_zero)).symm
  have hDvd₁ : D₁ ∣ D₁.derivative := by
    refine (hi₁.prime.dvd_mul.mp ?_).resolve_left hdvd
    rw [← hh]
    exact dvd_mul_right _ _
  have hNZ : D₁.derivative ≠ 0 := by
    intro hn'
    have hc := (Polynomial.separable_def D₁).mp (PerfectField.separable_of_irreducible hi₁)
    rw [hn', isCoprime_zero_right] at hc
    exact hi₁.not_isUnit hc
  exact (not_le_of_gt (natDegree_derivative_lt hi₁.natDegree_pos.ne'))
    (natDegree_le_of_dvd hDvd₁ hNZ)

theorem card_smoothing_primes_le_one [Fintype F] {G₁ G₂ C₁ C₂ : F[X]}
    (hG : IsCoprime G₁ G₂) (hG₁ : G₁.Separable) (hd : 0 < G₁.natDegree)
    (hC : C₁ ≠ 0) (hodd : (2 : F) ≠ 0) (s : ℕ) :
    Nat.card {D : M F s // Irreducible D.1 ∧
      wronskian (D.1 * G₁) C₁ = wronskian (D.1 * G₂) C₂} ≤ 1 := by
  apply (Finite.card_le_one_iff_subsingleton).mpr
  refine ⟨fun i j => Subtype.ext (Subtype.ext ?_)⟩
  exact unique_smoothing_prime hG hG₁ hd hC hodd i.1.2.1 j.1.2.1 i.2.1 j.2.1 i.2.2 j.2.2


/-- Exact support of an actual marked two-copy row, expressed as shifts of
one admissible anchor. The cofactor parameter has the full free length. -/
theorem marked_copy_parameter {N : ℕ} {E₁ E₂ J₁ J₂ H C₁₀ C₂₀ C₁ C₂ : F[X]}
    (A₀ A : M F N) (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic)
    (hJ : IsCoprime J₁ J₂) (h₁ : IsCoprime J₁ E₁) (h₂ : IsCoprime J₂ E₂)
    (h₁₀ : E₁ * A₀.1 + J₁ * C₁₀ = H) (h₂₀ : E₂ * A₀.1 + J₂ * C₂₀ = H)
    (h₁A : E₁ * A.1 + J₁ * C₁ = H) (h₂A : E₂ * A.1 + J₂ * C₂ = H) :
    ∃ x : V F (N - (J₁ * J₂).natDegree),
      A.1 = A₀.1 + J₁ * J₂ * x.1 ∧
        C₁ = C₁₀ - (E₁ * J₂) * x.1 ∧ C₂ = C₂₀ - (E₂ * J₁) * x.1 := by
  have d₁ : J₁ ∣ A.1 - A₀.1 := by
    apply h₁.dvd_of_dvd_mul_left
    refine ⟨C₁₀ - C₁, ?_⟩
    linear_combination h₁A - h₁₀
  have d₂ : J₂ ∣ A.1 - A₀.1 := by
    apply h₂.dvd_of_dvd_mul_left
    refine ⟨C₂₀ - C₂, ?_⟩
    linear_combination h₂A - h₂₀
  obtain ⟨x, hx⟩ := hJ.mul_dvd d₁ d₂
  have hNA : A.1.degree = (N : WithBot ℕ) := by
    rw [degree_eq_natDegree A.2.1.ne_zero, A.2.2]
  have hNA₀ : A₀.1.degree = (N : WithBot ℕ) := by
    rw [degree_eq_natDegree A₀.2.1.ne_zero, A₀.2.2]
  have hD : (A.1 - A₀.1).degree < (N : WithBot ℕ) := by
    rw [← hNA]
    exact degree_sub_lt_left (hNA.trans hNA₀.symm) A.2.1.ne_zero
      (A.2.1.leadingCoeff.trans A₀.2.1.leadingCoeff.symm)
  have hX : x ∈ V F (N - (J₁ * J₂).natDegree) := by
    by_cases hn : x = 0
    · simp [hn]
    · have hj := (hJ₁.mul hJ₂).ne_zero
      rw [Polynomial.mem_degreeLT, ← natDegree_lt_iff_degree_lt hn]
      rw [hx, ← natDegree_lt_iff_degree_lt (mul_ne_zero hj hn), natDegree_mul hj hn] at hD
      omega
  have hA : A.1 = A₀.1 + J₁ * J₂ * x := by linear_combination hx
  refine ⟨⟨x, hX⟩, hA, ?_, ?_⟩
  · apply mul_left_cancel₀ hJ₁.ne_zero
    rw [hA] at h₁A
    linear_combination h₁A - h₁₀
  · apply mul_left_cancel₀ hJ₂.ne_zero
    rw [hA] at h₂A
    linear_combination h₂A - h₂₀

/-- The count applies to the actual simultaneous marked equations, not
just to freely postulated affine polynomials. The shift is obtained from
the two congruences for the monic cofactor. -/
theorem card_marked_copies_collision_le [Fintype F] {p N : ℕ} [CharP F p]
    (hp : 0 < p) {E₁ E₂ J₁ J₂ H C₁₀ C₂₀ D : F[X]} (A₀ : M F N)
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic)
    (hJ : IsCoprime J₁ J₂) (h₁ : IsCoprime J₁ E₁) (h₂ : IsCoprime J₂ E₂)
    (h₁₀ : E₁ * A₀.1 + J₁ * C₁₀ = H) (h₂₀ : E₂ * A₀.1 + J₂ * C₂₀ = H)
    (hD : D.Separable) (hG : (E₁ * J₂) ^ 2 ≠ (E₂ * J₁) ^ 2) :
    Nat.card {z : (M F N) × F[X] × F[X] //
      E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      wronskian (D * (E₁ * J₂)) z.2.1 = wronskian (D * (E₂ * J₁)) z.2.2} ≤
      (Fintype.card F) ^ kernelLength p (N - (J₁ * J₂).natDegree) D.natDegree := by
  classical
  let X := {z : (M F N) × F[X] × F[X] //
    E₁ * z.1.1 + J₁ * z.2.1 = H ∧ E₂ * z.1.1 + J₂ * z.2.2 = H ∧
      wronskian (D * (E₁ * J₂)) z.2.1 = wronskian (D * (E₂ * J₁)) z.2.2}
  let Y := {x : V F (N - (J₁ * J₂).natDegree) //
    movingWronskian D (E₁ * J₂) C₁₀ x.1 = movingWronskian D (E₂ * J₁) C₂₀ x.1}
  let e (z : X) := marked_copy_parameter A₀ z.1.1 hJ₁ hJ₂ hJ h₁ h₂ h₁₀ h₂₀ z.2.1 z.2.2.1
  let f (z : X) : Y := ⟨(e z).choose, by
    simp only [movingWronskian]
    rw [← (e z).choose_spec.2.1, ← (e z).choose_spec.2.2]
    exact z.2.2.2⟩
  have hf : Function.Injective f := by
    intro z w he
    have heq := congrArg (fun x : Y => x.1.1) he
    change (e z).choose.1 = (e w).choose.1 at heq
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [(e z).choose_spec.1, (e w).choose_spec.1, heq]
    · apply Prod.ext
      · rw [(e z).choose_spec.2.1, (e w).choose_spec.2.1, heq]
      · rw [(e z).choose_spec.2.2, (e w).choose_spec.2.2, heq]
  exact (Nat.card_le_card_of_injective f hf).trans (card_moving_collision_le hp hD hG)

theorem kernelLength_eq_zero_of_le {p m d : ℕ} (hp : 0 < p) (h : m ≤ d) :
    kernelLength p m d = 0 := by
  unfold kernelLength
  rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.div_eq_of_lt (by omega)]


theorem kernelLength_le_half_rounded {p m d : ℕ} (hp : 2 ≤ p) :
    kernelLength p m d ≤ (m + 1) / 2 := by
  have hp0 : 0 < p := by omega
  rw [kernelLength, Nat.div_le_iff_le_mul_add_pred hp0]
  have hm : m ≤ 2 * ((m + 1) / 2) := by omega
  have hh := hm.trans (Nat.mul_le_mul_right ((m + 1) / 2) hp)
  exact Nat.add_le_add_right ((Nat.sub_le m d).trans hh) _

/-- Integral form of the exponential bound: the collision cardinality is at
most the full row cardinality divided by `q^(m/2)`. -/
theorem card_moving_collision_times_half_le [Fintype F] {p m : ℕ} [CharP F p]
    (hp : 2 ≤ p) {D G₁ G₂ C₁ C₂ : F[X]} (hD : D.Separable) (hG : G₁ ^ 2 ≠ G₂ ^ 2) :
    Nat.card {x : V F m // movingWronskian D G₁ C₁ x.1 = movingWronskian D G₂ C₂ x.1} *
        (Fintype.card F) ^ (m / 2) ≤ (Fintype.card F) ^ m := by
  have hk := kernelLength_le_half_rounded (m := m) (d := D.natDegree) hp
  have hsum : kernelLength p m D.natDegree + m / 2 ≤ m := by omega
  calc
    _ ≤ (Fintype.card F) ^ kernelLength p m D.natDegree * (Fintype.card F) ^ (m / 2) :=
      Nat.mul_le_mul_right _ (card_moving_collision_le (by omega) hD hG)
    _ = (Fintype.card F) ^ (kernelLength p m D.natDegree + m / 2) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos hsum

end
end OddTwin.TwoCopyCollisionCount
