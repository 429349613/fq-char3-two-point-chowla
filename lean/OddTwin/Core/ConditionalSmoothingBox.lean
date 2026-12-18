module

public import OddTwin.Core.MinimalPrimeStrip
public import OddTwin.Core.TwoCopyCollisionCount
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic

/-!
# Conditional CRT for a monic coefficient box

Fixing a modulus and top coefficients cuts out an affine additive box.
CRT counts another residue in that box exactly. It does not imply
irreducibility, as the final finite characteristic-three example shows.
-/

open Polynomial
open OddTwin.MinimalPrimeStrip (crt_two)
open OddTwin.TwoCopyCollisionCount (mem_box_mul_expand_iff)

namespace OddTwin.ConditionalSmoothingBox

@[expose] public section

variable {F : Type*} [Field F]

abbrev Conditioned (n : ℕ) (A₀ : M F n) (D : F[X]) (t : ℕ) :=
  {A : M F n // D ∣ A.1 - A₀.1 ∧ A.1 - A₀.1 ∈ V F t}

theorem mem_box_mul_iff {D x : F[X]} (hD : D ≠ 0) {t : ℕ} :
    D * x ∈ V F t ↔ x ∈ V F (t - D.natDegree) := by
  simpa only [expand_one, TwoCopyCollisionCount.kernelLength, Nat.sub_self, Nat.add_zero, Nat.div_one]
    using mem_box_mul_expand_iff (x := x) (m := t) hD (p := 1) Nat.one_pos

theorem mem_monic_add_box {n t : ℕ} (ht : t ≤ n) (A₀ : M F n) {x : F[X]} (hx : x ∈ V F t) :
    A₀.1 + x ∈ M F n := by
  have hd : x.degree < A₀.1.degree := by
    rw [degree_eq_natDegree A₀.2.1.ne_zero, A₀.2.2]
    exact (Polynomial.mem_degreeLT.mp hx).trans_le (by exact_mod_cast ht)
  exact ⟨A₀.2.1.add_of_left hd, (natDegree_add_eq_left_of_degree_lt hd).trans A₀.2.2⟩

/-- The free coefficient space after imposing the modulus and top digits. -/
noncomputable def conditionedEquiv {n t : ℕ} (ht : t ≤ n) (A₀ : M F n)
    (D : F[X]) (hD : D ≠ 0) : V F (t - D.natDegree) ≃ Conditioned n A₀ D t := by
  let f (x : V F (t - D.natDegree)) : Conditioned n A₀ D t := by
    have hx := (mem_box_mul_iff hD).mpr x.2
    have hsub : A₀.1 + D * x.1 - A₀.1 = D * x.1 := by ring
    exact ⟨⟨_, mem_monic_add_box ht A₀ hx⟩, by rw [hsub]; exact ⟨dvd_mul_right _ _, hx⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hh := congrArg (fun A : Conditioned n A₀ D t => A.1.1) h
    change A₀.1 + D * x.1 = A₀.1 + D * y.1 at hh
    exact Subtype.ext (mul_left_cancel₀ hD (add_left_cancel hh))
  · rintro ⟨a, ha, htop⟩
    obtain ⟨x, hx⟩ := ha
    have hv : x ∈ V F (t - D.natDegree) := (mem_box_mul_iff hD).mp (hx ▸ htop)
    refine ⟨⟨x, hv⟩, Subtype.ext (Subtype.ext ?_)⟩
    change A₀.1 + D * x = a.1
    linear_combination -hx

theorem card_conditioned [Fintype F] {n t : ℕ} (ht : t ≤ n) (A₀ : M F n) (D : F[X])
    (hD : D ≠ 0) :
    Nat.card (Conditioned n A₀ D t) = (Fintype.card F) ^ (t - D.natDegree) := by
  rw [← Nat.card_congr (conditionedEquiv ht A₀ D hD), Nat.card_eq_fintype_card, card_V]

/-- Conditional CRT: after imposing the original box, any further
prescribed residue at a coprime short modulus has its exact expected count. -/
theorem card_conditioned_CRT_residue [Fintype F] {n t : ℕ} (ht : t ≤ n) (A₀ : M F n)
    (D S b : F[X]) (hDm : D.Monic) (hSm : S.Monic) (hDS : IsCoprime D S)
    (hcap : (D * S).natDegree ≤ t) :
    Nat.card {A : Conditioned n A₀ D t // S ∣ A.1.1 - b} =
      (Fintype.card F) ^ (t - (D * S).natDegree) := by
  obtain ⟨r, hr⟩ := crt_two hDS A₀.1 b
  let a := (r - A₀.1) %ₘ (D * S)
  have hprod := hDm.mul hSm
  have ha : a ∈ V F t := by
    rw [Polynomial.mem_degreeLT]
    exact (degree_modByMonic_lt _ hprod).trans_le (degree_le_of_natDegree_le hcap)
  let A₁ : M F n := ⟨A₀.1 + a, mem_monic_add_box ht A₀ ha⟩
  have hres : D * S ∣ A₁.1 - r := by
    have hd := dvd_modByMonic_sub (r - A₀.1) (D * S)
    change D * S ∣ A₀.1 + a - r
    convert hd using 1
    ring
  have htop (x : M F n) : x.1 - A₀.1 ∈ V F t ↔ x.1 - A₁.1 ∈ V F t := by
    have he : x.1 - A₁.1 = x.1 - A₀.1 - a := by change _ - (_ + _) = _; ring
    rw [he]
    constructor
    · exact fun h => (V F t).sub_mem h ha
    · intro h
      simpa only [sub_add_cancel] using (V F t).add_mem h ha
  have hdvd (x : M F n) : D ∣ x.1 - A₀.1 ∧ S ∣ x.1 - b ↔ D * S ∣ x.1 - A₁.1 := by
    rw [hr]
    constructor
    · intro h
      convert dvd_sub h hres using 1
      ring
    · intro h
      convert dvd_add h hres using 1
      ring
  let e₁ : {A : Conditioned n A₀ D t // S ∣ A.1.1 - b} ≃
      {A : M F n // (D ∣ A.1 - A₀.1 ∧ S ∣ A.1 - b) ∧ A.1 - A₀.1 ∈ V F t} :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2.1, x.2⟩, x.1.2.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1.1, x.2.2⟩, x.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e₂ := Equiv.subtypeEquivRight (fun x : M F n => and_congr (hdvd x) (htop x))
  rw [Nat.card_congr (e₁.trans e₂), card_conditioned ht A₁ _ hprod.ne_zero]

end

@[expose] public section

section ReducibleClass

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def frobeniusAnchor (k : ℕ) : M (ZMod 3) (3 * k) :=
  ⟨X ^ (3 * k), monic_X_pow _, natDegree_X_pow _⟩

theorem card_frobenius_constant_box (k : ℕ) (hk : 0 < k) :
    Nat.card (Conditioned (3 * k) (frobeniusAnchor k) (1 : (ZMod 3)[X]) 1) = 3 := by
  rw [card_conditioned (n := 3 * k) (t := 1) (by omega) _ _ one_ne_zero, natDegree_one, Nat.sub_zero, pow_one, ZMod.card]

/-- A monic box of three candidates, each a cube. It is an exact finite
warning against confusing monic or CRT counts with irreducible counts. -/
theorem no_prime_in_frobenius_constant_box (k : ℕ)
    (A : Conditioned (3 * k) (frobeniusAnchor k) (1 : (ZMod 3)[X]) 1) :
    ¬ Irreducible A.1.1 := by
  let f := A.1.1 - (X : (ZMod 3)[X]) ^ (3 * k)
  have hV : f ∈ V (ZMod 3) 1 := A.2.2
  have hc : f = C (f.coeff 0) := by
    rw [Polynomial.mem_degreeLT, degree_lt_iff_coeff_zero] at hV
    ext i
    cases i with
    | zero => simp
    | succ i => rw [hV _ (Nat.succ_le_succ (Nat.zero_le _)), coeff_C]; simp
  have hA : A.1.1 = X ^ (3 * k) + C (f.coeff 0) := by
    change A.1.1 - X ^ (3 * k) = C (f.coeff 0) at hc
    linear_combination hc
  have hpow : ((X : (ZMod 3)[X]) ^ k + C (f.coeff 0)) ^ 3 =
      X ^ (3 * k) + C (f.coeff 0) := by
    rw [add_pow_char _ _ 3, ← pow_mul, Nat.mul_comm k 3, ← map_pow, ZMod.pow_card]
  rw [hA, ← hpow]
  exact not_irreducible_pow (by decide)

end ReducibleClass

end

end OddTwin.ConditionalSmoothingBox
