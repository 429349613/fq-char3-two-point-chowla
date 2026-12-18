module

public import OddTwin.Core.GlobalDerivativeJets
public import OddTwin.Core.TwoCopyCollisionCount
import Mathlib.Tactic

/-!
# Affine anchors and square Wronskian jets

When a congruence anchor contains one copy of the jet prime, its first
input digit and the two Wronskian coordinates still determine exactly
one input residue modulo the cube. This gives the overlap degree
without a loss in the conditional square-divisibility proportion.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.LocalDerivativeJets
  (rowWronskian pow_dvd_rowWronskian_sub_of_dvd residueBox residueBox_val)
open OddTwin.GlobalDerivativeJets (localChoices mem_localChoices_iff localChoices_canonical
  card_localChoices mem_localChoices_mod_iff card_monic_anchored_wronskian_jets
  exists_cofactor_row_target)
open OddTwin.CartierWronskian (wronskian)

noncomputable section

namespace OddTwin.AnchoredDerivativeJets

variable {F : Type*} [Field F]

private theorem two_digits_nonzero (h₂ : (2 : F) ≠ 0) (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2) :
    (k : F) ≠ 0 := by
  have h : k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl
  · simp
  · simpa using h₂

/-- Zero first input digit and zero square jet force all three input
digits to vanish. -/
theorem cube_dvd_of_dvd_and_square_jet {π D X : F[X]} (hπ : π.Monic)
    (hs : π.Separable) (hD : IsCoprime π D) (h₂ : (2 : F) ≠ 0)
    (hX : π ∣ X) (hW : π ^ 2 ∣ rowWronskian D X) : π ^ 3 ∣ X := by
  obtain ⟨Y, hY⟩ := hX
  have h₁ : rowWronskian D (π * Y) =
      -(D * π.derivative * Y) + π * rowWronskian D Y := by
    change D.derivative * (π*Y) - D * (π*Y).derivative =
      -(D*π.derivative*Y) + π * (D.derivative*Y - D*Y.derivative)
    rw [derivative_mul]
    ring
  have hπW : π ∣ rowWronskian D X := (dvd_pow_self π (by decide)).trans hW
  have hprod : π ∣ D * π.derivative * Y := by
    have hh := dvd_sub hπW (dvd_mul_right π (rowWronskian D Y))
    rw [hY, h₁, add_sub_cancel_right] at hh
    exact dvd_neg.mp hh
  obtain ⟨Z, hZ⟩ := (hD.mul_right hs).dvd_of_dvd_mul_left hprod
  have hYZ : X = π ^ 2 * Z := by rw [hY, hZ]; ring
  have h₂W : rowWronskian D (π ^ 2 * Z) =
      π * (π * rowWronskian D Z - C 2 * D * π.derivative * Z) := by
    change D.derivative * (π^2*Z) - D * (π^2*Z).derivative =
      π * (π * (D.derivative*Z - D*Z.derivative) - C 2 * D * π.derivative * Z)
    rw [derivative_mul, derivative_sq]
    ring
  rw [hYZ, h₂W, pow_two, mul_dvd_mul_iff_left hπ.ne_zero] at hW
  have hprod' : π ∣ C 2 * D * π.derivative * Z := by
    convert dvd_sub (dvd_mul_right π (rowWronskian D Z)) hW using 1
    ring
  have hC : IsCoprime π (C (2 : F)) := by
    refine ⟨0, C ((2 : F)⁻¹), ?_⟩
    simp only [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ h₂, map_one]
  have hdiv := ((hC.mul_right hD).mul_right hs).dvd_of_dvd_mul_left hprod'
  rw [hYZ, pow_succ]
  exact mul_dvd_mul_left _ hdiv

section FiniteField

variable [Fintype F]

/-- In a fixed square-jet fibre modulo `π³`, reduction modulo `π`
is a bijection. This identifies a shared anchor's one constrained input digit. -/
theorem bijective_input_residue_on_square_jet {π D : F[X]} (hπ : π.Monic)
    (hs : π.Separable) (hD : IsCoprime π D) (h₂ : (2 : F) ≠ 0) (A : F[X]) :
    Function.Bijective (fun a : ↥(localChoices D π A 2) => residueBox π hπ a.val) := by
  let f (a : ↥(localChoices D π A 2)) := residueBox π hπ a.val
  change Function.Bijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨?_, ?_⟩
  · intro a b h
    have hmod : a.val %ₘ π = b.val %ₘ π := by
      simpa only [f, residueBox_val] using congrArg Subtype.val h
    have hfirst := (MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hπ).mp hmod
    have ha := (mem_localChoices_iff.mp a.property).2
    have hb := (mem_localChoices_iff.mp b.property).2
    have hd : π ^ 2 ∣ rowWronskian D (a.val - b.val) := by
      rw [map_sub]
      convert dvd_sub ha hb using 1
      ring
    have hcube := cube_dvd_of_dvd_and_square_jet hπ hs hD h₂ hfirst hd
    apply Subtype.ext
    exact (localChoices_canonical hπ a.property).symm.trans
      ((modByMonic_eq_of_dvd_sub (hπ.pow 3) hcube).trans (localChoices_canonical hπ b.property))
  · rw [Fintype.card_coe, card_localChoices hπ hs hD (two_digits_nonzero h₂), card_V]

/-- A shared first-power input congruence and a square jet jointly specify
one cubed residue class. -/
theorem exists_square_jet_with_shared_residue {π D : F[X]} (hπ : π.Monic)
    (hs : π.Separable) (hD : IsCoprime π D) (h₂ : (2 : F) ≠ 0) (r A : F[X]) :
    ∃ a : F[X], ∀ X : F[X],
      (π ∣ X - r ∧ π ^ 2 ∣ rowWronskian D X - A) ↔ π ^ 3 ∣ X - a := by
  have h := bijective_input_residue_on_square_jet hπ hs hD h₂ A
  obtain ⟨a, ha⟩ := h.surjective (residueBox π hπ r)
  have had : π ∣ a.val - r := by
    apply (MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hπ).mp
    simpa only [residueBox_val] using congrArg Subtype.val ha
  refine ⟨a.val, fun X => ⟨?_, ?_⟩⟩
  · rintro ⟨hX, hW⟩
    let z : ↥(localChoices D π A 2) := ⟨X %ₘ (π ^ 3),
      (mem_localChoices_mod_iff hπ X).mpr hW⟩
    have hfirst : π ∣ z.val - r := by
      have hd := (dvd_pow_self π (by decide : (3 : ℕ) ≠ 0)).trans (dvd_modByMonic_sub X (π ^ 3))
      convert dvd_add hd hX using 1
      change X %ₘ (π^3) - r = X %ₘ (π^3) - X + (X-r)
      ring
    have he : z = a := by
      apply h.injective
      rw [ha]
      apply Subtype.ext
      simpa only [residueBox_val] using (MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub hπ).mpr hfirst
    apply (MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub (hπ.pow 3)).mp
    exact (congrArg Subtype.val he).trans (localChoices_canonical hπ a.property).symm
  · intro hX
    have hXa : π ∣ X - a.val := (dvd_pow_self π (by decide)).trans hX
    have hW := pow_dvd_rowWronskian_sub_of_dvd 2 (D := D) hX
    constructor
    · convert dvd_add hXa had using 1
      ring
    · convert dvd_add hW (mem_localChoices_iff.mp a.property).2 using 1
      ring

/-- Exact square-jet count under an independent affine congruence anchor. -/
theorem card_anchored_square_jet_of_coprime {B π D : F[X]} (hB : B.Monic)
    (hπ : π.Monic) (hs : π.Separable) (hD : IsCoprime π D) (hBπ : IsCoprime B π)
    (h₂ : (2 : F) ≠ 0) {n : ℕ} (hlen : B.natDegree + 3 * π.natDegree ≤ n)
    (r A : F[X]) :
    Nat.card {X : M F n // B ∣ X.val-r ∧ π ^ 2 ∣ rowWronskian D X.val-A} =
      (Fintype.card F) ^ (n - B.natDegree - 2 * π.natDegree) := by
  simpa [Finset.sum_singleton] using
    card_monic_anchored_wronskian_jets ({()} : Finset Unit) (fun _ => π) (fun _ => A)
      (fun _ => 2) D B r (n := n) hB (fun _ _ => hπ) (fun _ _ => hs) (fun _ _ => hD)
      (fun _ _ => hBπ) (fun i _ j _ hij => False.elim (hij (Subsingleton.elim i j)))
      (fun _ _ => two_digits_nonzero h₂) (by simpa only [Finset.sum_singleton] using hlen)

/-- Exact square-jet count with one shared prime in the affine anchor.
The shared input digit is paid for only once. -/
theorem card_anchored_square_jet_of_shared_prime {B₀ π D : F[X]} (hB₀ : B₀.Monic)
    (hπ : π.Monic) (hs : π.Separable) (hD : IsCoprime π D) (hBπ : IsCoprime B₀ π)
    (h₂ : (2 : F) ≠ 0) {n : ℕ} (hlen : B₀.natDegree + 3 * π.natDegree ≤ n)
    (r A : F[X]) :
    Nat.card {X : M F n // (π*B₀) ∣ X.val-r ∧ π ^ 2 ∣ rowWronskian D X.val-A} =
      (Fintype.card F) ^ (n - (π*B₀).natDegree - 2 * π.natDegree) := by
  obtain ⟨a, ha⟩ := exists_square_jet_with_shared_residue hπ hs hD h₂ r A
  obtain ⟨z, hz⟩ := MinimalPrimeStrip.crt_two (hBπ.pow_right (n := 3)) r a
  have heq (X : M F n) :
      ((π*B₀) ∣ X.val-r ∧ π ^ 2 ∣ rowWronskian D X.val-A) ↔
        B₀ * π ^ 3 ∣ X.val-z := by
    rw [← hz X.val, ← ha X.val]
    constructor
    · rintro ⟨hB, hW⟩
      exact ⟨(dvd_mul_left B₀ π).trans hB, (dvd_mul_right π B₀).trans hB, hW⟩
    · rintro ⟨hB, hπr, hW⟩
      exact ⟨hBπ.symm.mul_dvd hπr hB, hW⟩
  have hm : (B₀ * π ^ 3).Monic := hB₀.mul (hπ.pow 3)
  have hd : (B₀ * π ^ 3).natDegree = B₀.natDegree + 3 * π.natDegree := by
    rw [hB₀.natDegree_mul (hπ.pow 3), hπ.natDegree_pow]
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq),
    MinimalPrimeStrip.card_monic_congr n _ _ hm (hd ▸ hlen), hd, hπ.natDegree_mul hB₀]
  congr 1
  omega

/-- Shift the free coefficient box to the monic box, translating both the
input congruence and the Wronskian target. -/
def boxToMonicAnchoredJetEquiv {m : ℕ} (B π D r A : F[X]) :
    {x : V F m // B ∣ x.val-r ∧ π ^ 2 ∣ rowWronskian D x.val-A} ≃
      {X : M F m // B ∣ X.val-(Polynomial.X^m+r) ∧
        π ^ 2 ∣ rowWronskian D X.val-(rowWronskian D (Polynomial.X^m)+A)} := by
  let e : V F m ≃ M F m := (Polynomial.monicEquivDegreeLT (R := F) m).symm
  refine e.subtypeEquiv fun x => ?_
  have hx : (e x).val = (Polynomial.X : F[X]) ^ m + x.val := rfl
  rw [hx, map_add,
    show Polynomial.X ^ m + x.val - (Polynomial.X ^ m + r) = x.val-r by ring,
    show rowWronskian D (Polynomial.X ^ m) + rowWronskian D x.val -
      (rowWronskian D (Polynomial.X ^ m) + A) = rowWronskian D x.val-A by ring]

/-- Independent anchor and square-jet fibres in the actual free
coefficient box, without an anchor-density penalty. -/
theorem card_box_anchored_square_jet_of_coprime {B π D : F[X]} (hB : B.Monic)
    (hπ : π.Monic) (hs : π.Separable) (hD : IsCoprime π D) (hBπ : IsCoprime B π)
    (h₂ : (2 : F) ≠ 0) {m : ℕ} (hlen : B.natDegree + 3 * π.natDegree ≤ m)
    (r A : F[X]) :
    Nat.card {x : V F m // B ∣ x.val-r ∧ π ^ 2 ∣ rowWronskian D x.val-A} =
      (Fintype.card F) ^ (m - B.natDegree - 2 * π.natDegree) := by
  rw [Nat.card_congr (boxToMonicAnchoredJetEquiv B π D r A)]
  exact card_anchored_square_jet_of_coprime hB hπ hs hD hBπ h₂ hlen _ _

/-- A single shared prime in the free-box anchor only needs two additional
input digits, not three. -/
theorem card_box_anchored_square_jet_of_shared_prime {B₀ π D : F[X]} (hB₀ : B₀.Monic)
    (hπ : π.Monic) (hs : π.Separable) (hD : IsCoprime π D) (hBπ : IsCoprime B₀ π)
    (h₂ : (2 : F) ≠ 0) {m : ℕ} (hlen : B₀.natDegree + 3 * π.natDegree ≤ m)
    (r A : F[X]) :
    Nat.card {x : V F m // (π*B₀) ∣ x.val-r ∧ π ^ 2 ∣ rowWronskian D x.val-A} =
      (Fintype.card F) ^ (m - (π*B₀).natDegree - 2 * π.natDegree) := by
  rw [Nat.card_congr (boxToMonicAnchoredJetEquiv (π*B₀) π D r A)]
  exact card_anchored_square_jet_of_shared_prime hB₀ hπ hs hD hBπ h₂ hlen _ _

end FiniteField

/-- Literal source data for the two simultaneous marked rows. -/
structure MarkedAnchorPair (F : Type*) [Field F] (N : ℕ) where
  E₁ : F[X]
  E₂ : F[X]
  J₁ : F[X]
  J₂ : F[X]
  H : F[X]
  A₀ : M F N
  C₁₀ : F[X]
  C₂₀ : F[X]
  monic_J₁ : J₁.Monic
  monic_J₂ : J₂.Monic
  coprime_J : IsCoprime J₁ J₂
  coprime_left : IsCoprime J₁ E₁
  coprime_right : IsCoprime J₂ E₂
  anchor_left : E₁ * A₀.val + J₁ * C₁₀ = H
  anchor_right : E₂ * A₀.val + J₂ * C₂₀ = H

namespace MarkedAnchorPair

variable {N : ℕ} (s : MarkedAnchorPair F N)

/-- The CRT modulus in the genuine marked source equations. -/
def sourceModulus : F[X] := s.J₁ * s.J₂

/-- The parameter is an unrestricted polynomial box of this length. -/
def freeLength : ℕ := N - s.sourceModulus.natDegree

/-- The multiplier by which the free parameter changes the first cofactor. -/
def leftMultiplier : F[X] := s.E₁ * s.J₂

/-- The multiplier by which the free parameter changes the second cofactor. -/
def rightMultiplier : F[X] := s.E₂ * s.J₁

/-- Exactly the genuine simultaneous marked-source equations. -/
abbrev Rows :=
  {z : (M F N) × F[X] × F[X] //
    s.E₁*z.1.val + s.J₁*z.2.1 = s.H ∧ s.E₂*z.1.val + s.J₂*z.2.2 = s.H}

/-- Multiplying a free parameter by the source modulus preserves the
strict lower degree needed to shift the monic source. -/
theorem sourceModulus_mul_degree_lt (x : V F s.freeLength) :
    (s.sourceModulus * x.val).degree < (N : WithBot ℕ) := by
  by_cases hx : x.val = 0
  · rw [hx, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  · have hB := (s.monic_J₁.mul s.monic_J₂).ne_zero
    change s.sourceModulus ≠ 0 at hB
    rw [degree_eq_natDegree (mul_ne_zero hB hx), natDegree_mul hB hx, Nat.cast_lt]
    have hxd : x.val.natDegree < N - s.sourceModulus.natDegree :=
      (natDegree_lt_iff_degree_lt hx).mpr (Polynomial.mem_degreeLT.mp x.property)
    omega

/-- Construct a genuine marked pair from its unrestricted parameter. -/
def rowFromBox (x : V F s.freeLength) : s.Rows := by
  have hlt : (s.sourceModulus*x.val).degree < s.A₀.val.degree := by
    rw [degree_eq_natDegree s.A₀.property.1.ne_zero, s.A₀.property.2]
    exact sourceModulus_mul_degree_lt s x
  let A : M F N := ⟨s.A₀.val + s.sourceModulus*x.val,
    s.A₀.property.1.add_of_left hlt, by
      rw [natDegree_add_eq_left_of_degree_lt hlt, s.A₀.property.2]⟩
  refine ⟨(A, s.C₁₀-s.leftMultiplier*x.val, s.C₂₀-s.rightMultiplier*x.val), ?_, ?_⟩
  · change s.E₁ * (s.A₀.val + s.sourceModulus*x.val) +
      s.J₁ * (s.C₁₀-s.leftMultiplier*x.val) = s.H
    convert s.anchor_left using 1
    simp only [sourceModulus, leftMultiplier]
    ring
  · change s.E₂ * (s.A₀.val + s.sourceModulus*x.val) +
      s.J₂ * (s.C₂₀-s.rightMultiplier*x.val) = s.H
    convert s.anchor_right using 1
    simp only [sourceModulus, rightMultiplier]
    ring

/-- An exact equivalence, in both directions, between the free box and
the actual double row, using the verified marked-copy parameter theorem. -/
def rowsEquivBox : V F s.freeLength ≃ s.Rows := by
  refine Equiv.ofBijective (rowFromBox s) ⟨?_, ?_⟩
  · intro x y he
    have ha := congrArg (fun z : s.Rows => z.val.1.val) he
    change s.A₀.val + s.sourceModulus*x.val = s.A₀.val + s.sourceModulus*y.val at ha
    exact Subtype.ext (mul_left_cancel₀ (s.monic_J₁.mul s.monic_J₂).ne_zero (add_left_cancel ha))
  · intro z
    obtain ⟨x, hA, h₁, h₂⟩ := OddTwin.TwoCopyCollisionCount.marked_copy_parameter
      s.A₀ z.val.1 s.monic_J₁ s.monic_J₂ s.coprime_J s.coprime_left s.coprime_right
      s.anchor_left s.anchor_right z.property.1 z.property.2
    refine ⟨x, Subtype.ext (Prod.ext (Subtype.ext hA.symm) (Prod.ext h₁.symm h₂.symm))⟩

/-- Source projection in the marked-copy parameterization. -/
theorem rowsEquivBox_source (x : V F s.freeLength) :
    (s.rowsEquivBox x).val.1.val = s.A₀.val + s.sourceModulus*x.val := rfl

/-- First cofactor projection in the marked-copy parameterization. -/
theorem rowsEquivBox_left (x : V F s.freeLength) :
    (s.rowsEquivBox x).val.2.1 = s.C₁₀ - s.leftMultiplier*x.val := rfl

/-- Second cofactor projection in the marked-copy parameterization. -/
theorem rowsEquivBox_right (x : V F s.freeLength) :
    (s.rowsEquivBox x).val.2.2 = s.C₂₀ - s.rightMultiplier*x.val := rfl

/-- A modulus dividing the source anchor cannot see the free parameter
through the source coordinate: the added source congruence is
redundant or impossible. -/
theorem source_congr_iff_of_dvd_sourceModulus {Q r : F[X]} (hQ : Q ∣ s.sourceModulus)
    (z : s.Rows) : (Q ∣ z.val.1.val-r) ↔ (Q ∣ s.A₀.val-r) := by
  obtain ⟨x, rfl⟩ := s.rowsEquivBox.surjective z
  rw [rowsEquivBox_source]
  have hd := dvd_mul_of_dvd_left hQ x.val
  constructor
  · intro h
    convert dvd_sub h hd using 1
    ring
  · intro h
    convert dvd_add h hd using 1
    ring

/-- If a coprime split of a third modulus has one part already dividing
the source anchor, its congruence is a fixed compatibility test. Only the
other part has to be imposed on the source coordinate. -/
theorem source_congr_split_of_shared_factor {S Q r : F[X]} (hS : S ∣ s.sourceModulus)
    (hSQ : IsCoprime S Q) (z : s.Rows) :
    (S*Q ∣ z.val.1.val-r) ↔ (S ∣ s.A₀.val-r ∧ Q ∣ z.val.1.val-r) := by
  rw [← s.source_congr_iff_of_dvd_sourceModulus hS z]
  exact ⟨fun h => ⟨(dvd_mul_right S Q).trans h, (dvd_mul_left Q S).trans h⟩,
    fun h => hSQ.mul_dvd h.1 h.2⟩

end MarkedAnchorPair

/-- An independent extra congruence on the affine source fixes one
residue class of the free parameter. -/
theorem exists_affine_source_target {Q B : F[X]} (hQB : IsCoprime Q B) (A₀ r : F[X]) :
    ∃ b : F[X], ∀ x : F[X], (Q ∣ A₀+B*x-r) ↔ (Q ∣ x-b) := by
  obtain ⟨u, v, huv⟩ := hQB
  let b := v * (r-A₀)
  have hb : Q ∣ A₀+B*b-r := by
    refine ⟨u*(A₀-r), ?_⟩
    calc
      _ = (u*Q+v*B)*(A₀-r) + B*b := by rw [huv]; ring
      _ = _ := by dsimp [b]; ring
  refine ⟨b, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    apply (show IsCoprime Q B from ⟨u,v,huv⟩).dvd_of_dvd_mul_left
    convert dvd_sub hx hb using 1
    ring
  · intro hx
    convert dvd_add hb (dvd_mul_of_dvd_right hx B) using 1
    ring

section LiteralCounts

variable [Fintype F] {N : ℕ} (s : MarkedAnchorPair F N)

private def mixedProjectionEquiv {D Q π r u A : F[X]}
    (hsrc : ∀ x, (Q ∣ s.A₀.val + s.sourceModulus*x-r) ↔ (Q ∣ x-u))
    (hjet : ∀ x, (π ^ 2 ∣ wronskian (D*s.leftMultiplier) (s.C₁₀-s.leftMultiplier*x)) ↔
      (π ^ 2 ∣ rowWronskian D x-A)) :
    {x : V F s.freeLength // Q ∣ x.val-u ∧ π ^ 2 ∣ rowWronskian D x.val-A} ≃
      {z : s.Rows // Q ∣ z.val.1.val-r ∧
        π ^ 2 ∣ wronskian (D*s.leftMultiplier) z.val.2.1} := by
  refine s.rowsEquivBox.subtypeEquiv fun x => ?_
  rw [s.rowsEquivBox_source, s.rowsEquivBox_left]
  exact and_congr (hsrc x.val).symm (hjet x.val).symm

/-- Exact size of an independent congruence fibre on the genuine marked rows. -/
theorem card_marked_rows_source_projection_coprime {Q : F[X]} (hQ : Q.Monic)
    (hQJ : IsCoprime Q s.sourceModulus) (hlen : Q.natDegree ≤ s.freeLength) (r : F[X]) :
    Nat.card {z : s.Rows // Q ∣ z.val.1.val-r} =
      (Fintype.card F) ^ (s.freeLength - Q.natDegree) := by
  obtain ⟨u, hu⟩ := exists_affine_source_target hQJ s.A₀.val r
  let e : V F s.freeLength ≃ M F s.freeLength :=
    (Polynomial.monicEquivDegreeLT (R := F) s.freeLength).symm
  have e₁ : {x : V F s.freeLength // Q ∣ x.val-u} ≃
      {z : s.Rows // Q ∣ z.val.1.val-r} :=
    s.rowsEquivBox.subtypeEquiv fun x => by rw [s.rowsEquivBox_source, hu]
  have e₂ : {x : V F s.freeLength // Q ∣ x.val-u} ≃
      {X : M F s.freeLength // Q ∣ X.val-(Polynomial.X^s.freeLength+u)} :=
    e.subtypeEquiv fun x => by
      have hx : (e x).val = (Polynomial.X : F[X])^s.freeLength+x.val := rfl
      rw [hx, show Polynomial.X^s.freeLength+x.val-(Polynomial.X^s.freeLength+u) =
        x.val-u by ring]
  rw [← Nat.card_congr e₁, Nat.card_congr e₂]
  exact MinimalPrimeStrip.card_monic_congr s.freeLength Q _ hQ hlen

/-- Mixed projection in the literal marked-copy equations: an independent
source residue and a coprime square jet on the first cofactor have the
product-sized fibre in the exact available free length. -/
theorem card_marked_rows_mixed_projection_coprime {Q π D : F[X]} (hQ : Q.Monic)
    (hπ : π.Monic) (hs : π.Separable) (hQJ : IsCoprime Q s.sourceModulus)
    (hQπ : IsCoprime Q π) (hπDG : IsCoprime π (D*s.leftMultiplier)) (h₂ : (2 : F) ≠ 0)
    (hlen : Q.natDegree + 3*π.natDegree ≤ s.freeLength) (r : F[X]) :
    Nat.card {z : s.Rows // Q ∣ z.val.1.val-r ∧
      π ^ 2 ∣ wronskian (D*s.leftMultiplier) z.val.2.1} =
        (Fintype.card F) ^ (s.freeLength - Q.natDegree - 2*π.natDegree) := by
  have hπDG' := IsCoprime.mul_right_iff.mp hπDG
  obtain ⟨u, hu⟩ := exists_affine_source_target hQJ s.A₀.val r
  obtain ⟨A, hA⟩ := exists_cofactor_row_target hπDG'.2 D s.C₁₀ 2
  rw [← Nat.card_congr (mixedProjectionEquiv s hu hA)]
  exact card_box_anchored_square_jet_of_coprime hQ hπ hs hπDG'.1 hQπ h₂ hlen u A

/-- When the independent source modulus contains the jet prime once, the
first input digit is shared. The joint fibre count is unchanged relative
to the anchor but its required input degree is smaller by `deg π`. -/
theorem card_marked_rows_mixed_projection_shared_prime {Q₀ π D : F[X]}
    (hQ₀ : Q₀.Monic) (hπ : π.Monic) (hs : π.Separable)
    (hQJ : IsCoprime (π*Q₀) s.sourceModulus)
    (hQπ : IsCoprime Q₀ π) (hπDG : IsCoprime π (D*s.leftMultiplier)) (h₂ : (2 : F) ≠ 0)
    (hlen : Q₀.natDegree + 3*π.natDegree ≤ s.freeLength) (r : F[X]) :
    Nat.card {z : s.Rows // (π*Q₀) ∣ z.val.1.val-r ∧
      π ^ 2 ∣ wronskian (D*s.leftMultiplier) z.val.2.1} =
        (Fintype.card F) ^ (s.freeLength - (π*Q₀).natDegree - 2*π.natDegree) := by
  have hπDG' := IsCoprime.mul_right_iff.mp hπDG
  obtain ⟨u, hu⟩ := exists_affine_source_target hQJ s.A₀.val r
  obtain ⟨A, hA⟩ := exists_cofactor_row_target hπDG'.2 D s.C₁₀ 2
  rw [← Nat.card_congr (mixedProjectionEquiv s hu hA)]
  exact card_box_anchored_square_jet_of_shared_prime hQ₀ hπ hs hπDG'.1 hQπ h₂ hlen u A

private theorem ratio_powers (q : ℚ) (hq : q ≠ 0) {m j : ℕ} (hjm : j ≤ m) :
    q ^ (m-j) / q ^ m = (q ^ j)⁻¹ := by
  have hpow : q ^ m = q ^ (m-j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hjm]
  rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ hq), one_div]

/-- Literal conditional square-divisibility proportion after imposing
an independent source congruence. -/
theorem proportion_marked_rows_mixed_projection_coprime {Q π D : F[X]} (hQ : Q.Monic)
    (hπ : π.Monic) (hs : π.Separable) (hQJ : IsCoprime Q s.sourceModulus)
    (hQπ : IsCoprime Q π) (hπDG : IsCoprime π (D*s.leftMultiplier)) (h₂ : (2 : F) ≠ 0)
    (hlen : Q.natDegree + 3*π.natDegree ≤ s.freeLength) (r : F[X]) :
    (Nat.card {z : s.Rows // Q ∣ z.val.1.val-r ∧
      π ^ 2 ∣ wronskian (D*s.leftMultiplier) z.val.2.1} : ℚ) /
      (Nat.card {z : s.Rows // Q ∣ z.val.1.val-r} : ℚ) =
        ((Fintype.card F : ℚ) ^ (2*π.natDegree))⁻¹ := by
  rw [card_marked_rows_mixed_projection_coprime s hQ hπ hs hQJ hQπ hπDG h₂ hlen r,
    card_marked_rows_source_projection_coprime s hQ hQJ (by omega) r]
  simp only [Nat.cast_pow]
  exact ratio_powers _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by omega)

/-- The same literal conditional proportion when the source modulus and
the square jet share exactly one input digit at the jet prime. -/
theorem proportion_marked_rows_mixed_projection_shared_prime {Q₀ π D : F[X]}
    (hQ₀ : Q₀.Monic) (hπ : π.Monic) (hs : π.Separable)
    (hQJ : IsCoprime (π*Q₀) s.sourceModulus)
    (hQπ : IsCoprime Q₀ π) (hπDG : IsCoprime π (D*s.leftMultiplier)) (h₂ : (2 : F) ≠ 0)
    (hlen : Q₀.natDegree + 3*π.natDegree ≤ s.freeLength) (r : F[X]) :
    (Nat.card {z : s.Rows // (π*Q₀) ∣ z.val.1.val-r ∧
      π ^ 2 ∣ wronskian (D*s.leftMultiplier) z.val.2.1} : ℚ) /
      (Nat.card {z : s.Rows // (π*Q₀) ∣ z.val.1.val-r} : ℚ) =
        ((Fintype.card F : ℚ) ^ (2*π.natDegree))⁻¹ := by
  have hd := hπ.natDegree_mul hQ₀
  rw [card_marked_rows_mixed_projection_shared_prime s hQ₀ hπ hs hQJ hQπ hπDG h₂ hlen r,
    card_marked_rows_source_projection_coprime s (hπ.mul hQ₀) hQJ (by omega) r]
  simp only [Nat.cast_pow]
  exact ratio_powers _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by omega)

end LiteralCounts

end OddTwin.AnchoredDerivativeJets
