-- Build note: the module imports form a linear chain on purpose, so that `lake build`
-- elaborates one Mathlib-importing module at a time (low-memory hosts).
import NapNewTheorems.S24FrobeniusSplitting
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Wave S22-1: the concrete `U_L / U_L^p` instantiation (Author: nap)

Source: `S22_1_REPORT.md` §3 (the "3-line `U_L^p` quotient theorem").

This file instantiates the abstract quotient bound of `NapNewTheorems.S22QuotientL1` and the
exact Cartier invariance of `NapNewTheorems.S22Cartier` on the concrete group of the report,
with no structural hypothesis left:

* `TruncRing F L = F⟦s⟧ / (s^{L+1})` (canonically `F[s] / (s^{L+1})`: every class has a
  polynomial representative, `truncMk_trunc`), with coefficient functionals `tcoeff j`,
  `j ≤ L`, and the coefficient bijection `coeffVec : TruncRing F L → (Fin (L + 1) → F)`.
* `UL F L = (1 + s F⟦s⟧) / (s^{L+1})`: the units of `TruncRing F L` with constant
  coefficient `1`; `card_UL : |U_L| = q ^ L`.
* `cartierZeroSet F L p k`: the set `Z_k` of `u ∈ U_L` whose digits `u_{p n + 1}`, `n < k`,
  vanish (the top-`k` Cartier-vanishing condition); `card_cartierZeroSet : |Z_k| = q ^ (L - k)`.
* `mul_pow_mem_cartierZeroSet_iff`: `Z_k` is invariant under multiplication by `p`-th powers
  (`U_L^p`-invariance, from `cartier_digits_vanish_iff`).
* `natCard_UL_torsion`, `natCard_UL_pow_range`: for `L = p (k - 1) + 1 = p k - p + 1`, the
  `p`-torsion of `U_L` has `q ^ (L + 1 - k)` elements and `|U_L^p| = q ^ (k - 1)`.
* `UL_cartier_fourier_l1_bound`: for `f_k = q^k 1_{Z_k} - 1` on `U_L`, `L = p k - p + 1`,
  `∑_η |f̂_k(η)| ≤ √(q^{L - k + 1} (q^k - 1)) < q^{(L + 1) / 2}`.
-/

namespace NapNewTheorems

open PowerSeries

section TruncRing

variable (F : Type*) [Field F] (L : ℕ)

/-- The truncated power series ring `A_L = F⟦s⟧ / (s^{L+1})`, canonically isomorphic to
`F[s] / (s^{L+1})` (every class has a polynomial representative, see `truncMk_trunc`). -/
abbrev TruncRing : Type _ := F⟦X⟧ ⧸ Ideal.span {(X : F⟦X⟧) ^ (L + 1)}

variable {F}

/-- The projection `F⟦s⟧ → A_L`. -/
noncomputable def truncMk : F⟦X⟧ →+* TruncRing F L := Ideal.Quotient.mk _

variable {L}

/-- Two power series have the same class in `A_L` iff their coefficients agree up to `L`. -/
theorem truncMk_eq_iff {φ ψ : F⟦X⟧} :
    truncMk L φ = truncMk L ψ ↔ ∀ j ≤ L, coeff j φ = coeff j ψ := by
  unfold truncMk
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · intro h j hj
    have h1 := h j (Nat.lt_succ_of_le hj)
    rwa [map_sub, sub_eq_zero] at h1
  · intro h j hj
    rw [map_sub, sub_eq_zero]
    exact h j (Nat.lt_succ_iff.mp hj)

theorem truncMk_out (a : TruncRing F L) : truncMk L (Quotient.out a) = a :=
  Ideal.Quotient.mk_out a

/-- Every class of `A_L` is represented by a polynomial of degree `≤ L` (the truncation of any
representative), so `A_L` is also `F[s] / (s^{L+1})`. -/
theorem truncMk_trunc (φ : F⟦X⟧) :
    truncMk L ((trunc (L + 1) φ : Polynomial F) : F⟦X⟧) = truncMk L φ := by
  rw [truncMk_eq_iff]
  intro j hj
  rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hj)]

/-- The `j`-th coefficient of an element of `A_L`; it does not depend on the representative
for `j ≤ L` (`tcoeff_truncMk`). -/
noncomputable def tcoeff (j : ℕ) (a : TruncRing F L) : F := coeff j (Quotient.out a)

theorem tcoeff_truncMk {j : ℕ} (hj : j ≤ L) (φ : F⟦X⟧) :
    tcoeff j (truncMk L φ) = coeff j φ :=
  truncMk_eq_iff.mp (truncMk_out (truncMk L φ)) j hj

/-- Elements of `A_L` are determined by their coefficients of index `≤ L`. -/
theorem truncRing_ext {a b : TruncRing F L} (h : ∀ j ≤ L, tcoeff j a = tcoeff j b) : a = b :=
  calc a = truncMk L (Quotient.out a) := (truncMk_out a).symm
    _ = truncMk L (Quotient.out b) := truncMk_eq_iff.mpr h
    _ = b := truncMk_out b

/-- The coefficient vector `(a_0, …, a_L)` of an element of `A_L`. -/
noncomputable def coeffVec (a : TruncRing F L) : Fin (L + 1) → F := fun i => tcoeff (i : ℕ) a

theorem coeffVec_injective :
    Function.Injective (coeffVec : TruncRing F L → Fin (L + 1) → F) := by
  intro a b h
  refine truncRing_ext fun j hj => ?_
  exact congrFun h ⟨j, Nat.lt_succ_of_le hj⟩

theorem coeffVec_surjective :
    Function.Surjective (coeffVec : TruncRing F L → Fin (L + 1) → F) := by
  intro c
  refine ⟨truncMk L (PowerSeries.mk fun n => if h : n < L + 1 then c ⟨n, h⟩ else 0), ?_⟩
  funext i
  change tcoeff (i : ℕ) (truncMk L _) = c i
  rw [tcoeff_truncMk (Nat.lt_succ_iff.mp i.2), coeff_mk, dite_eq_left i.2]

instance instFiniteTruncRing [Finite F] : Finite (TruncRing F L) :=
  Finite.of_injective coeffVec coeffVec_injective

/-- The constant-coefficient ring homomorphism `A_L → F`. -/
noncomputable def truncEps : TruncRing F L →+* F :=
  Ideal.Quotient.lift _ (constantCoeff (R := F)) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero L), zero_mul])

theorem truncEps_truncMk (φ : F⟦X⟧) :
    truncEps (truncMk L φ) = constantCoeff φ := rfl

theorem truncEps_eq_tcoeff (a : TruncRing F L) : truncEps a = tcoeff 0 a := by
  have h := truncEps_truncMk (L := L) (Quotient.out a)
  rw [truncMk_out] at h
  rw [h, tcoeff, coeff_zero_eq_constantCoeff_apply]

theorem isUnit_out_of_tcoeff_zero {a : TruncRing F L} (h : tcoeff 0 a = 1) :
    IsUnit (Quotient.out a : F⟦X⟧) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
  change IsUnit (tcoeff 0 a)
  rw [h]
  exact isUnit_one

/-- An element of `A_L` with constant coefficient `1` is a unit. -/
theorem isUnit_of_tcoeff_zero {a : TruncRing F L} (h : tcoeff 0 a = 1) : IsUnit a := by
  have hu := (isUnit_out_of_tcoeff_zero h).map (truncMk L)
  rwa [truncMk_out] at hu

variable (F L)

/-- `U_L = (1 + s F⟦s⟧) / (s^{L+1})`: the group of units of `A_L` with constant
coefficient `1`. -/
noncomputable def UL : Subgroup (TruncRing F L)ˣ :=
  (Units.map ((truncEps : TruncRing F L →+* F) : TruncRing F L →* F)).ker

variable {F L}

/-- Shortcut instance: it keeps typeclass resolution for the character group
`AddChar (Additive (UL F L)) ℂ` shallow (the generic path through `Subgroup.toCommGroup` and
`Units.instCommGroupUnits` needs nested instance synthesis). -/
noncomputable instance instCommGroupUL : CommGroup (UL F L) := inferInstance

theorem mem_UL {u : (TruncRing F L)ˣ} : u ∈ UL F L ↔ tcoeff 0 (u : TruncRing F L) = 1 := by
  have h : u ∈ UL F L ↔ truncEps (u : TruncRing F L) = 1 := by
    rw [UL, MonoidHom.mem_ker, Units.ext_iff]
    exact Iff.rfl
  rw [h, truncEps_eq_tcoeff]

noncomputable instance instFintypeUL [Fintype F] : Fintype (UL F L) := Fintype.ofFinite _

end TruncRing

section Counting

/-- Functions `ι → K` with prescribed values on a finite set `S` of coordinates:
there are `|K| ^ (|ι| - |S|)` of them. -/
theorem natCard_pi_constraint {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Type*) [Fintype K]
    (S : Finset ι) (a : ι → K) :
    Nat.card {c : ι → K // ∀ i ∈ S, c i = a i} = Fintype.card K ^ (Fintype.card ι - S.card) := by
  classical
  have e : {c : ι → K // ∀ i ∈ S, c i = a i} ≃ ({i : ι // i ∉ S} → K) :=
    { toFun := fun c i => c.1 i.1
      invFun := fun d =>
        ⟨fun i => if h : i ∈ S then a i else d ⟨i, h⟩, fun i hi => dite_eq_left hi⟩
      left_inv := by
        rintro ⟨c, hc⟩
        apply Subtype.ext
        funext i
        by_cases h : i ∈ S
        · simp only [dite_eq_left h]
          exact (hc i h).symm
        · simp only [dite_eq_right h]
      right_inv := by
        intro d
        funext i
        simp only [dite_eq_right i.2, Subtype.coe_eta] }
  have hcompl : (Finset.univ.filter fun i : ι => i ∉ S) = Sᶜ := by
    ext i
    simp
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype, hcompl,
    Finset.card_compl]

variable {F : Type*} [Field F] {L : ℕ}

/-- **Coefficient counting in `U_L`**: the elements of `U_L` whose coefficients vanish on a set
`S ⊆ {1, …, L}` of indices form a set of size `q ^ (L - |S|)`. -/
theorem natCard_UL_constraint [Fintype F] (S : Finset ℕ) (hS0 : 0 ∉ S) (hSL : ∀ j ∈ S, j ≤ L) :
    Nat.card {u : UL F L // ∀ j ∈ S, tcoeff j ((u : (TruncRing F L)ˣ) : TruncRing F L) = 0} =
      Fintype.card F ^ (L - S.card) := by
  classical
  let S' : Finset (Fin (L + 1)) := Finset.univ.filter fun i => (i : ℕ) ∈ S
  have hmemS' : ∀ i : Fin (L + 1), i ∈ S' ↔ (i : ℕ) ∈ S := fun i => by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
  have himage : S'.image Fin.val = S := by
    ext j
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hmemS' i).mp hi
    · intro hj
      exact ⟨⟨j, Nat.lt_succ_of_le (hSL j hj)⟩, (hmemS' _).mpr hj, rfl⟩
  have hcardS' : S'.card = S.card := by
    rw [← himage, Finset.card_image_of_injective _ Fin.val_injective]
  have h0S' : (0 : Fin (L + 1)) ∉ S' := fun h => hS0 ((hmemS' 0).mp h)
  have hcount := natCard_pi_constraint F (insert (0 : Fin (L + 1)) S')
    (fun i => if i = 0 then (1 : F) else 0)
  rw [Fintype.card_fin, Finset.card_insert_of_notMem h0S', hcardS', Nat.add_sub_add_right]
    at hcount
  rw [← hcount]
  refine Nat.card_eq_of_bijective
    (fun u => ⟨coeffVec ((u.1 : (TruncRing F L)ˣ) : TruncRing F L), ?_⟩) ⟨?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [ite_eq_left rfl]
      exact mem_UL.mp u.1.2
    · have hi0 : i ≠ 0 := fun h => h0S' (h ▸ hi)
      rw [ite_eq_right hi0]
      exact u.2 _ ((hmemS' i).mp hi)
  · intro u v h
    have h' : coeffVec ((u.1 : (TruncRing F L)ˣ) : TruncRing F L) =
        coeffVec ((v.1 : (TruncRing F L)ˣ) : TruncRing F L) := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Units.ext (coeffVec_injective h')))
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := coeffVec_surjective c
    have h0 : tcoeff 0 a = 1 := by
      have h1 := hc 0 (Finset.mem_insert_self _ _)
      rwa [ite_eq_left rfl] at h1
    obtain ⟨u, rfl⟩ := isUnit_of_tcoeff_zero h0
    refine ⟨⟨⟨u, mem_UL.mpr h0⟩, fun j hj => ?_⟩, rfl⟩
    have hjL : j < L + 1 := Nat.lt_succ_of_le (hSL j hj)
    have hmem : (⟨j, hjL⟩ : Fin (L + 1)) ∈ insert (0 : Fin (L + 1)) S' :=
      Finset.mem_insert_of_mem ((hmemS' _).mpr hj)
    have hne : (⟨j, hjL⟩ : Fin (L + 1)) ≠ 0 := fun h => by
      have hj0 : j = 0 := by simpa using congrArg Fin.val h
      exact hS0 (hj0 ▸ hj)
    have h1 := hc _ hmem
    rw [ite_eq_right hne] at h1
    exact h1

/-- `|U_L| = q ^ L`. -/
theorem card_UL [Fintype F] : Fintype.card (UL F L) = Fintype.card F ^ L := by
  have h := natCard_UL_constraint (F := F) (L := L) ∅ (Finset.notMem_empty 0)
    (fun j hj => absurd hj (Finset.notMem_empty j))
  rw [Finset.card_empty, Nat.sub_zero] at h
  rw [← h, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    (Equiv.subtypeUnivEquiv fun _ j hj => absurd hj (Finset.notMem_empty j)).symm

end Counting

section Cartier

variable {F : Type*} [Field F] {L : ℕ}

/-- **Cartier invariance in `A_L`**: if `b` has constant coefficient `1` and the digit indices
`p n + 1`, `n < k`, are all `≤ L`, then the digits `[s^{p n + 1}](a b^p)`, `n < k`, all vanish
iff the digits `[s^{p n + 1}] a`, `n < k`, all vanish. -/
theorem tcoeff_digits_mul_pow_iff (p : ℕ) [Fact p.Prime] [CharP F p] {k : ℕ}
    (hkL : ∀ n < k, p * n + 1 ≤ L) {a b : TruncRing F L} (hb : tcoeff 0 b = 1) :
    (∀ n < k, tcoeff (p * n + 1) (a * b ^ p) = 0) ↔ ∀ n < k, tcoeff (p * n + 1) a = 0 := by
  have hp : p.Prime := Fact.out
  have hab : a * b ^ p = truncMk L (Quotient.out b ^ p * Quotient.out a) := by
    rw [map_mul, map_pow, truncMk_out, truncMk_out, mul_comm]
  have h1 : (∀ n < k, tcoeff (p * n + 1) (a * b ^ p) = 0) ↔
      ∀ n < k, coeff (p * n + 1) (Quotient.out b ^ p * Quotient.out a) = 0 := by
    refine forall₂_congr fun n hn => ?_
    rw [hab, tcoeff_truncMk (hkL n hn)]
  rw [h1]
  exact cartier_digits_vanish_iff p hp.one_lt (isUnit_out_of_tcoeff_zero hb) (Quotient.out a) k

/-- **`p`-torsion in `A_L`**: for `a` with constant coefficient `1`, `a ^ p = 1` iff
`a_i = 0` for every `i ≥ 1` with `p i ≤ L`. -/
theorem truncRing_pow_char_eq_one_iff (p : ℕ) [Fact p.Prime] [CharP F p] {a : TruncRing F L}
    (h0 : tcoeff 0 a = 1) :
    a ^ p = 1 ↔ ∀ i, 1 ≤ i → p * i ≤ L → tcoeff i a = 0 := by
  have hp : p.Prime := Fact.out
  have hpow : ∀ j ≤ L, tcoeff j (a ^ p) = if p ∣ j then tcoeff (j / p) a ^ p else 0 := by
    intro j hj
    have h1 : a ^ p = truncMk L (Quotient.out a ^ p) := by rw [map_pow, truncMk_out]
    rw [h1, tcoeff_truncMk hj, coeff_pow_char_powerSeries]
    rfl
  have hone : ∀ j ≤ L, tcoeff j (1 : TruncRing F L) = if j = 0 then 1 else 0 := by
    intro j hj
    have h1 : (1 : TruncRing F L) = truncMk L 1 := (map_one (truncMk L)).symm
    rw [h1, tcoeff_truncMk hj, coeff_one]
  constructor
  · intro h i hi hpi
    have h1 := hpow (p * i) hpi
    have hne : p * i ≠ 0 := Nat.mul_ne_zero hp.ne_zero (Nat.pos_iff_ne_zero.mp hi)
    rw [h, hone _ hpi, ite_eq_right hne, ite_eq_left (dvd_mul_right p i),
      Nat.mul_div_cancel_left i hp.pos] at h1
    exact (pow_eq_zero_iff hp.ne_zero).mp h1.symm
  · intro h
    refine truncRing_ext fun j hj => ?_
    rw [hpow j hj, hone j hj]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left (dvd_zero p), ite_eq_left rfl, Nat.zero_div, h0, one_pow]
    · rw [ite_eq_right hj0]
      by_cases hd : p ∣ j
      · obtain ⟨i, rfl⟩ := hd
        have hi : 1 ≤ i := Nat.pos_of_ne_zero fun hi0 => hj0 (by rw [hi0, mul_zero])
        rw [ite_eq_left (dvd_mul_right p i), Nat.mul_div_cancel_left i hp.pos, h i hi hj,
          zero_pow hp.ne_zero]
      · rw [ite_eq_right hd]

/-- **`p`-torsion in `U_L`**: `u ^ p = 1` iff `u_i = 0` for every `i ≥ 1` with `p i ≤ L`. -/
theorem UL_pow_char_eq_one_iff (p : ℕ) [Fact p.Prime] [CharP F p] (u : UL F L) :
    u ^ p = 1 ↔
      ∀ i, 1 ≤ i → p * i ≤ L → tcoeff i ((u : (TruncRing F L)ˣ) : TruncRing F L) = 0 := by
  rw [← truncRing_pow_char_eq_one_iff p (mem_UL.mp u.2)]
  constructor
  · intro h
    have h1 := congrArg (fun w : UL F L => ((w : (TruncRing F L)ˣ) : TruncRing F L)) h
    simpa using h1
  · intro h
    apply Subtype.ext
    apply Units.ext
    simpa using h

variable (F L) in
open scoped Classical in
/-- The top-`k` Cartier-vanishing set `Z_k ⊆ U_L`: the `u` whose digits `u_{p n + 1}`, `n < k`,
all vanish. -/
noncomputable def cartierZeroSet [Fintype F] (p k : ℕ) : Finset (UL F L) :=
  Finset.univ.filter fun u =>
    ∀ n < k, tcoeff (p * n + 1) ((u : (TruncRing F L)ˣ) : TruncRing F L) = 0

theorem mem_cartierZeroSet [Fintype F] {p k : ℕ} {u : UL F L} :
    u ∈ cartierZeroSet F L p k ↔
      ∀ n < k, tcoeff (p * n + 1) ((u : (TruncRing F L)ˣ) : TruncRing F L) = 0 := by
  classical
  unfold cartierZeroSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- **`U_L^p`-invariance of the Cartier-vanishing set** (`S22_1_REPORT.md` §3, item 1:
`f_k(h^p g) = f_k(g)`). -/
theorem mul_pow_mem_cartierZeroSet_iff [Fintype F] (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hkL : ∀ n < k, p * n + 1 ≤ L) (v u : UL F L) :
    u * v ^ p ∈ cartierZeroSet F L p k ↔ u ∈ cartierZeroSet F L p k := by
  rw [mem_cartierZeroSet, mem_cartierZeroSet]
  have hv : tcoeff 0 ((v : (TruncRing F L)ˣ) : TruncRing F L) = 1 := mem_UL.mp v.2
  have hcoe : (((u * v ^ p : UL F L) : (TruncRing F L)ˣ) : TruncRing F L) =
      ((u : (TruncRing F L)ˣ) : TruncRing F L) *
        ((v : (TruncRing F L)ˣ) : TruncRing F L) ^ p := by
    simp
  rw [hcoe]
  exact tcoeff_digits_mul_pow_iff p hkL hv

/-- `|Z_k| = q ^ (L - k)` as soon as the `k` digit indices `p n + 1`, `n < k`, are `≤ L`. -/
theorem card_cartierZeroSet [Fintype F] {p k : ℕ} (hp : 0 < p)
    (hkL : ∀ n < k, p * n + 1 ≤ L) :
    (cartierZeroSet F L p k).card = Fintype.card F ^ (L - k) := by
  classical
  have hinj : Function.Injective fun n : ℕ => p * n + 1 := fun m n h => by
    have h' : p * m + 1 = p * n + 1 := h
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h')
  have h := natCard_UL_constraint (F := F) (L := L) ((Finset.range k).image fun n => p * n + 1)
    (by
      intro h0
      obtain ⟨n, -, hn⟩ := Finset.mem_image.mp h0
      exact Nat.succ_ne_zero _ hn)
    (by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
      exact hkL n (Finset.mem_range.mp hn))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h
  rw [← h, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
  rw [mem_cartierZeroSet, Finset.forall_mem_image]
  simp only [Finset.mem_range]

/-- **The `p`-torsion of `U_L`** for `L = p (k - 1) + 1 = p k - p + 1`: it has
`q ^ (L + 1 - k)` elements. -/
theorem natCard_UL_torsion [Fintype F] (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hL : L = p * (k - 1) + 1) :
    Nat.card {u : UL F L // u ^ p = 1} = Fintype.card F ^ (L - (k - 1)) := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hkL : k - 1 ≤ L := by
    have h1 := Nat.le_mul_of_pos_left (k - 1) hp.pos
    omega
  have h := natCard_UL_constraint (F := F) (L := L) (Finset.Icc 1 (k - 1))
    (by simp) (fun j hj => le_trans (Finset.mem_Icc.mp hj).2 hkL)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
  rw [UL_pow_char_eq_one_iff p u]
  constructor
  · intro hu j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    refine hu j h1 ?_
    have h3 := Nat.mul_le_mul_left p h2
    omega
  · intro hu i hi hpi
    refine hu i (Finset.mem_Icc.mpr ⟨hi, ?_⟩)
    by_contra hcon
    have h3 : k - 1 + 1 ≤ i := by omega
    have h4 := Nat.mul_le_mul_left p h3
    have h5 : p * (k - 1 + 1) = p * (k - 1) + p := by ring
    omega

/-- **`|U_L^p| = q ^ (k - 1)`** for `L = p (k - 1) + 1` (`S22_1_REPORT.md` §3). -/
theorem natCard_UL_pow_range [Fintype F] (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hL : L = p * (k - 1) + 1) :
    Nat.card (powMonoidHom (α := UL F L) p).range = Fintype.card F ^ (k - 1) := by
  have hp : p.Prime := Fact.out
  have hkL : k - 1 ≤ L := by
    have h1 := Nat.le_mul_of_pos_left (k - 1) hp.pos
    omega
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hker : Nat.card (powMonoidHom (α := UL F L) p).ker =
      Fintype.card F ^ (L - (k - 1)) := by
    rw [← natCard_UL_torsion p k hL]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by
      rw [MonoidHom.mem_ker, powMonoidHom_apply])
  have hmul := Subgroup.card_mul_index (powMonoidHom (α := UL F L) p).ker
  rw [Subgroup.index_ker, hker, Nat.card_eq_fintype_card (α := UL F L), card_UL] at hmul
  have hsplit : Fintype.card F ^ L =
      Fintype.card F ^ (L - (k - 1)) * Fintype.card F ^ (k - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hkL]
  rw [hsplit] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq _) hmul

end Cartier

section Main

variable {F : Type*} [Field F] [Fintype F] {L : ℕ}

/-- **Wave S22-1, the concrete 3-line `U_L^p` quotient theorem** (`S22_1_REPORT.md` §3).

Let `F` be a finite field of characteristic `p` with `q` elements, `k ≥ 1`,
`L = p (k - 1) + 1 = p k - p + 1`, `U_L = (1 + s F⟦s⟧) / (s^{L+1})`, and let `Z_k ⊆ U_L` be the
top-`k` Cartier-vanishing set (`u_{p n + 1} = 0` for `n < k`). For the centred normalised
indicator `f_k = q^k 1_{Z_k} - 1` and the normalised Fourier coefficients
`f̂_k(η) = |U_L|⁻¹ ∑_u f_k(u) conj(η(u))`,

`∑_η |f̂_k(η)| ≤ √(q^{L - k + 1} (q^k - 1)) < q^{(L + 1) / 2}`.

The three lines: `f_k` is `U_L^p`-invariant (exact Cartier invariance), so `f̂_k` is supported
on the `[U_L : U_L^p] = q^{L - k + 1}` characters trivial on `U_L^p`; Cauchy–Schwarz; Parseval
(`E |f_k|^2 = q^k - 1`). -/
theorem UL_cartier_fourier_l1_bound [DecidableEq (UL F L)] (p k : ℕ) [Fact p.Prime] [CharP F p]
    (hk : 1 ≤ k) (hL : L = p * (k - 1) + 1) :
    ∑ η : AddChar (Additive (UL F L)) ℂ,
        ‖fourierCoeff (fun a : Additive (UL F L) =>
          (if a.toMul ∈ cartierZeroSet F L p k then (Fintype.card F : ℂ) ^ k else 0) - 1) η‖ ≤
        Real.sqrt ((Fintype.card F : ℝ) ^ (L + 1 - k) * ((Fintype.card F : ℝ) ^ k - 1)) ∧
      Real.sqrt ((Fintype.card F : ℝ) ^ (L + 1 - k) * ((Fintype.card F : ℝ) ^ k - 1)) <
        (Fintype.card F : ℝ) ^ (((L : ℝ) + 1) / 2) := by
  have hp : p.Prime := Fact.out
  have hkL' : k - 1 ≤ p * (k - 1) := Nat.le_mul_of_pos_left (k - 1) hp.pos
  have hkL : ∀ n < k, p * n + 1 ≤ L := by
    intro n hn
    have h1 : p * n ≤ p * (k - 1) := Nat.mul_le_mul_left p (by omega)
    omega
  have hk1 : k ≤ L := by omega
  have hexp : L - (k - 1) = L + 1 - k := by omega
  have htors := natCard_UL_torsion (F := F) (L := L) p k hL
  rw [hexp] at htors
  refine UL_quotient_bound p (Fintype.card F) k L (Nat.succ_le_of_lt Fintype.one_lt_card)
    (by omega) (cartierZeroSet F L p k) (mul_pow_mem_cartierZeroSet_iff p k hkL) ?_ htors
  rw [card_cartierZeroSet hp.pos hkL, card_UL, ← pow_add, Nat.add_sub_cancel' hk1]

end Main

end NapNewTheorems
