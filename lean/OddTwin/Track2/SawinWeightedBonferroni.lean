module

public import OddTwin.Track2.SawinPackedMarkInput
public import OddTwin.Core.Bonferroni

@[expose] public section

open Polynomial
open OddTwin.Bonferroni
open scoped BigOperators Classical

namespace OddTwin.SawinWeightedBonferroni

variable {F : Type*} [Field F] [Fintype F]

/-- The actual retained factor anchors X=EA, Y=JC in one degree cell. -/
abbrev Anchor (F : Type*) [Field F] (n a d : ℕ) :=
  OddTwin.M F n × OddTwin.M F a × OddTwin.M F d

variable {n a d : ℕ} {ι : Type*} [DecidableEq ι]

abbrev X (z : Anchor F n a d) : F[X] := z.1.1
abbrev A (z : Anchor F n a d) : F[X] := z.2.1.1
abbrev J (z : Anchor F n a d) : F[X] := z.2.2.1

/-- Keep the actual shift, including admissible shifts of degree n. -/
noncomputable def Y (slope : Fˣ) (h : F[X]) (z : Anchor F n a d) : F[X] :=
  C (slope : F) * X z + h

 /-- Source-faithful anchor domain after keeping the outer rough squarefree
factor coprime to the shift. Any additional guards must be removed separately. -/
noncomputable def retainedAnchors (slope : Fˣ) (h : F[X]) (y : ℕ) :
    Finset (Anchor F n a d) :=
  Finset.univ.filter fun z => A z ∣ X z ∧ J z ∣ Y slope h z ∧
    A z ∈ OddTwin.Rough F a y ∧ IsCoprime (A z) h

/-- Each divisibility test is a hit of the rough condition on the actual pair. -/
noncomputable def hits (slope : Fˣ) (h : F[X]) (B : Finset F[X])
    (z : Anchor F n a d) : ℕ :=
  (B.filter fun p => p ∣ X z ∨ p ∣ Y slope h z).card

/-- The signed product of the two marked complementary Möbius weights. -/
noncomputable def signedWeight (slope : Fˣ) (h : F[X]) (z : Anchor F n a d) : ℝ :=
  (OddTwin.moebius F (A z) : ℝ) * (OddTwin.moebius F (Y slope h z / J z) : ℝ)

noncomputable def upperWeight (slope : Fˣ) (h : F[X]) (S : Finset ι)
    (B : ι → Finset F[X]) (k : ι → ℕ) (z : Anchor F n a d) : ℝ :=
  ∏ i ∈ S, upper (hits slope h (B i) z) (k i)

noncomputable def avoidWeight (slope : Fˣ) (h : F[X]) (S : Finset ι)
    (B : ι → Finset F[X]) (z : Anchor F n a d) : ℝ :=
  ∏ i ∈ S, avoid (hits slope h (B i) z)

noncomputable def tailWeight (slope : Fˣ) (h : F[X]) (S : Finset ι)
    (B : ι → Finset F[X]) (k : ι → ℕ) (z : Anchor F n a d) : ℝ :=
  ∑ i ∈ S, (hits slope h (B i) z).choose (2 * k i + 1) *
    ∏ j ∈ S.erase i, upper (hits slope h (B j) z) (k j)

/-- Exact normalized transfer of the Bonferroni difference on the actual
marked factors to the corresponding positive tail, uniformly for every
slope and shift. This statement makes no estimate of that positive sum. -/
theorem normalized_signed_transfer (slope : Fˣ) (h : F[X]) (S : Finset ι)
    (B : ι → Finset F[X]) (k : ι → ℕ) (C₀ : Finset (Anchor F n a d)) (c : ℝ) :
    |(∑ z ∈ C₀, c * signedWeight slope h z * avoidWeight slope h S B z) /
        (Fintype.card F : ℝ) ^ n -
      (∑ z ∈ C₀, c * signedWeight slope h z * upperWeight slope h S B k z) /
        (Fintype.card F : ℝ) ^ n| ≤
    (∑ z ∈ C₀, |c * signedWeight slope h z| * tailWeight slope h S B k z) /
        (Fintype.card F : ℝ) ^ n := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, abs_div, abs_of_nonneg (pow_nonneg hq.le _), ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hq.le _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by
    have hB := block_product_error S (fun i => hits slope h (B i) z) k
    change 0 ≤ upperWeight slope h S B k z - avoidWeight slope h S B z ∧
      upperWeight slope h S B k z - avoidWeight slope h S B z ≤ tailWeight slope h S B k z at hB
    rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg hB.1]
    exact mul_le_mul_of_nonneg_left hB.2 (abs_nonneg _))

#print axioms normalized_signed_transfer

end OddTwin.SawinWeightedBonferroni
