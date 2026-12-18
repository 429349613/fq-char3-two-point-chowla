module

public import OddTwin.Core.MarkedCrossTransport
public import OddTwin.Core.SameDLocalCompletion

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Signed short completion after repairing non-empty cross marks

This finite identity does not enlarge the source on which the ordinary
same-D shift acts. The two transported numerators may share a polynomial
multiplier in their power arguments, and the A-squarefree indicator is
carried as a third Pellet factor. No assertion about the size of a
generic Wronskian conductor or generic marked-row mass is made.
-/

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators
open OddTwin.CartierWronskian (wronskian wronskian_scaled_char_power
  residueQuadraticChar pellet_wronskian_identity)
open OddTwin.SameDLocalCompletion (PolyPeriodic pelletPrefactor odd_power_residueChar
  residueChar_affine_power_periodic sum_periodic_times_residueChar_eq_zero)
open OddTwin.ConditionalSmoothingBox (mem_monic_add_box)

namespace OddTwin.MarkedRepairedCompletion

@[expose] public section

noncomputable section

variable {F : Type*} [Field F]

/-- A monic affine row along an actual scaled characteristic power line. -/
structure ScaledPowerRow (F : Type*) [Field F] (p g : ℕ) where
  denominator : F[X]
  anchor : F[X]
  multiplier : F[X]
  deg : ℕ
  deg_pos : 0 < deg
  denominator_monic : denominator.Monic
  resultant_ne_zero : denominator.resultant anchor ≠ 0
  wronskian_ne_zero : wronskian denominator anchor ≠ 0
  in_monic_box : ∀ t : V F g, anchor + denominator * (multiplier * t.1)^p ∈ M F deg

namespace ScaledPowerRow

variable {p g : ℕ}

def eval (R : ScaledPowerRow F p g) (t : F[X]) : F[X] :=
  R.anchor + R.denominator * (R.multiplier*t)^p

def slope (R : ScaledPowerRow F p g) : F[X] := R.denominator * R.multiplier^p

theorem eval_eq_linearPower (R : ScaledPowerRow F p g) (t : F[X]) :
    R.eval t = R.anchor + R.slope * t^p := by
  simp only [eval, slope, mul_pow, mul_assoc]

def W (R : ScaledPowerRow F p g) : F[X] := wronskian R.denominator R.anchor

noncomputable section

local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq F[X] := Classical.decEq _

def factors (R : ScaledPowerRow F p g) : Finset F[X] := (normalizedFactors R.W).toFinset

def exponent (R : ScaledPowerRow F p g) (Q : F[X]) : ℕ := (normalizedFactors R.W).count Q

def characterTerm [Fintype F] (R : ScaledPowerRow F p g) (Q t : F[X]) : ℤ :=
  residueQuadraticChar Q (R.eval t) ^ R.exponent Q

def characterProd [Fintype F] (R : ScaledPowerRow F p g) (S : Finset F[X]) (t : F[X]) : ℤ :=
  ∏ Q ∈ S, R.characterTerm Q t

def prefactor [Fintype F] (R : ScaledPowerRow F p g) : ℤ :=
  pelletPrefactor R.denominator R.anchor R.W R.deg

theorem characterProd_periodic [Fintype F] (R : ScaledPowerRow F p g) (S : Finset F[X])
    (N : F[X]) (hS : ∀ Q ∈ S, Q ∣ N) :
    PolyPeriodic N (R.characterProd S) := by
  intro t z
  apply prod_congr rfl
  intro Q hQ
  unfold characterTerm
  rw [R.eval_eq_linearPower, R.eval_eq_linearPower]
  exact congrArg (fun a : ℤ => a ^ R.exponent Q)
    (residueChar_affine_power_periodic R.anchor R.slope N Q p (hS Q hQ) t z)

theorem moebius_eq_prefactor_mul_characterProd [Fintype F] [CharP F p]
    (hp : p ≠ 2) (R : ScaledPowerRow F p g) (t : V F g) :
    UniqueFactorizationMonoid.moebius (R.eval t.1) = R.prefactor * R.characterProd R.factors t.1 := by
  have hmem : R.eval t.1 ∈ M F R.deg := R.in_monic_box t
  have hpos : 0 < (R.eval t.1).degree := by
    rw [degree_eq_natDegree hmem.1.ne_zero, hmem.2]
    exact_mod_cast R.deg_pos
  have ho : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp
  have hmonic : (R.anchor + C (1 : F) * R.denominator * (R.multiplier * t.1)^p).Monic := by
    simpa only [C_1, one_mul] using (show (R.anchor + R.denominator * (R.multiplier * t.1)^p).Monic from hmem.1)
  have hpos' : 0 < (R.anchor + C (1 : F) * R.denominator * (R.multiplier * t.1)^p).degree := by
    simpa only [C_1, one_mul] using (show 0 < (R.anchor + R.denominator * (R.multiplier * t.1)^p).degree from hpos)
  have h := pellet_wronskian_identity ho R.denominator R.anchor (R.multiplier*t.1) 1
      R.denominator_monic hmonic hpos' R.resultant_ne_zero R.wronskian_ne_zero
  simp only [C_1, one_mul] at h
  change UniqueFactorizationMonoid.moebius (R.eval t.1) =
    pelletPrefactor R.denominator R.anchor R.W (R.eval t.1).natDegree *
      R.characterProd R.factors t.1 at h
  rw [h, hmem.2]
  rfl

theorem characterProd_erase_eq [Fintype F] (R : ScaledPowerRow F p g)
    {P : F[X]} (hodd : Odd (R.exponent P)) (t : F[X]) :
    R.characterProd R.factors t =
      residueQuadraticChar P (R.eval t) * R.characterProd (R.factors.erase P) t := by
  have hP : P ∈ R.factors := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by
    obtain ⟨a, ha⟩ := hodd
    change (normalizedFactors R.W).count P = 2*a + 1 at ha
    omega))
  unfold characterProd
  rw [← mul_prod_erase R.factors (fun Q => R.characterTerm Q t) hP, characterTerm,
    odd_power_residueChar P _ hodd]

open scoped Classical in
/-- Finite Möbius-square is exactly the squarefree indicator. -/
theorem moebius_sq_eq_squarefree_indicator (A : F[X]) :
    UniqueFactorizationMonoid.moebius A ^ 2 = if Squarefree A then 1 else 0 := by
  by_cases h : Squarefree A
  · rw [ite_eq_left h, h.moebius_eq, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  · rw [ite_eq_right h, moebius_of_not_squarefree h]
    norm_num

open scoped Classical in
/-- True signed zero in the repaired variable, with the A-squarefree
filter retained. P appears to odd order in the first Wronskian and is
excluded from every other local factor and external sieve period. -/
theorem sum_moebius_sq_mul_scaled_eq_zero [Fintype F] [Fact p.Prime] [CharP F p]
    (hp : p ≠ 2) (R₀ R₁ R₂ : ScaledPowerRow F p g)
    {P N : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hSlope : ¬ P ∣ R₁.slope) (hN : ¬ P ∣ N) (hg : N.natDegree + P.natDegree ≤ g)
    (hodd : Odd (R₁.exponent P))
    (h₀ : ∀ Q ∈ R₀.factors, Q ∣ N)
    (h₁ : ∀ Q ∈ R₁.factors.erase P, Q ∣ N)
    (h₂ : ∀ Q ∈ R₂.factors, Q ∣ N)
    (f : F[X] → ℤ) (hf : PolyPeriodic N f) :
    ∑ t : V F g, f t.1 * (UniqueFactorizationMonoid.moebius (R₀.eval t.1)^2 *
      (UniqueFactorizationMonoid.moebius (R₁.eval t.1) * UniqueFactorizationMonoid.moebius (R₂.eval t.1))) = 0 := by
  let L (t : F[X]) : ℤ :=
    f t * (R₀.prefactor * R₀.characterProd R₀.factors t)^2 *
      (R₁.prefactor * R₁.characterProd (R₁.factors.erase P) t) *
      (R₂.prefactor * R₂.characterProd R₂.factors t)
  have hL : PolyPeriodic N L := by
    intro t u
    dsimp only [L]
    rw [hf, R₀.characterProd_periodic R₀.factors N h₀ t u,
      R₁.characterProd_periodic (R₁.factors.erase P) N h₁ t u,
      R₂.characterProd_periodic R₂.factors N h₂ t u]
  calc
    _ = ∑ t : V F g, L t.1 * residueQuadraticChar P (R₁.anchor + R₁.slope * t.1^p) := by
      apply sum_congr rfl
      intro t _
      rw [R₀.moebius_eq_prefactor_mul_characterProd hp t,
        R₁.moebius_eq_prefactor_mul_characterProd hp t,
        R₂.moebius_eq_prefactor_mul_characterProd hp t,
        R₁.characterProd_erase_eq hodd, R₁.eval_eq_linearPower]
      dsimp only [L]
      ring
    _ = 0 := sum_periodic_times_residueChar_eq_zero hp hPm hPi hSlope hN hg R₁.anchor L hL

end

end ScaledPowerRow

/-- Primitive coefficient of the A-step in the repaired source. H = E₁E₂
and J = J₁J₂; the J factors occur to the exact power p. -/
def aStepSlope (p : ℕ) (D H J : F[X]) : F[X] := D * H^(p-1) * J^p

theorem aStepSlope_eq {p : ℕ} (hp : 0 < p) (D H J : F[X]) :
    aStepSlope p D H J = J * (D * (H*J)^(p-1)) := by
  have h : J^(p-1)*J = J^p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  simp only [aStepSlope, mul_pow]
  rw [← h]
  ring

/-- Cross multiplication strips the matched J's exactly, and the residual
difference is only the difference of the source marks times the offset. -/
theorem literal_transported_anchors {E₁ E₂ J₁ J₂ U₁ U₂ A h : F[X]}
    (h₁ : J₁*U₁ = E₁*A + h) (h₂ : J₂*U₂ = E₂*A + h) :
    U₁*(E₂*J₁) = (E₁*E₂)*A + E₂*h ∧
      U₂*(E₁*J₂) = (E₁*E₂)*A + E₁*h := by
  constructor
  · linear_combination E₂ * h₁
  · linear_combination E₁ * h₂

/-- The repaired original A-step becomes exactly a common D times pth
power step for both transported numerators. -/
theorem literal_repaired_step {p : ℕ} (hp : 0 < p) (D H J A E h t : F[X]) :
    H * (A + aStepSlope p D H J * t^p) + E*h =
      (H*A + E*h) + D * ((H*J)*t)^p := by
  rw [aStepSlope_eq hp]
  calc
    _ = (H*A + E*h) + (H*J)*(D*(H*J)^(p-1)*t^p) := by ring
    _ = _ := by rw [OddTwin.MarkedCrossTransport.repaired_step_identity hp]

/-- The only A-Wronskian factors not forced by the marks are the factors
of W(D, H*A), with no long-degree dependence from a characteristic power
term in A. -/
theorem wronskian_aStepSlope {p : ℕ} [Fact p.Prime] [CharP F p] (D H J A : F[X]) :
    wronskian (aStepSlope p D H J) A = (H^(p-2)*J^p) * wronskian D (H*A) := by
  have hJ : (J^p).derivative = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero F p, C_0, zero_mul, zero_mul]
  have hScale : wronskian ((D*H^(p-1))*J^p) A = J^p * wronskian (D*H^(p-1)) A := by
    simp only [wronskian, derivative_mul, hJ, mul_zero, add_zero]
    ring
  rw [aStepSlope, hScale, wronskian_scaled_char_power (p := p) D A H]
  ring

theorem eq_monic_box_of_step {g p n : ℕ} (D G A : F[X]) (hA : A ∈ M F n)
    (hs : ∀ t : V F g, (D*G^p)*t.1^p ∈ V F n) (t : V F g) :
    A + D*(G*t.1)^p ∈ M F n := by
  rw [mul_pow, ← mul_assoc]
  exact mem_monic_add_box le_rfl ⟨A,hA⟩ (hs t)

/-- No enlargement is hidden in the finite row abstraction: a constructor
accepts only an explicit local degree cap in the actual coefficient box. -/
def from_monic_box {g p n : ℕ} (D G A : F[X]) (hA : A ∈ M F n)
    (hn : 0 < n) (hD : D.Monic) (hR : D.resultant A ≠ 0) (hW : wronskian D A ≠ 0)
    (hs : ∀ t : V F g, (D*G^p)*t.1^p ∈ V F n) : ScaledPowerRow F p g where
  denominator := D
  anchor := A
  multiplier := G
  deg := n
  deg_pos := hn
  denominator_monic := hD
  resultant_ne_zero := hR
  wronskian_ne_zero := hW
  in_monic_box := eq_monic_box_of_step D G A hA hs


theorem dvd_affine_power_add_period_iff {p : ℕ} {P N : F[X]} (hPN : P ∣ N)
    (A B t u : F[X]) :
    P ∣ A + B*(t + N*u)^p ↔ P ∣ A + B*t^p := by
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_eq_zero.mpr hPN, zero_mul, add_zero]

open scoped Classical in
/-- A finite prime-avoidance sieve on any family of affine power rows. -/
def avoidanceWeight {ι : Type*} (p : ℕ) (S : Finset F[X])
    (A B : ι → F[X]) (t : F[X]) : ℤ :=
  if ∀ i Q, Q ∈ S → ¬ Q ∣ A i + B i * t^p then 1 else 0

open scoped Classical in
theorem avoidanceWeight_periodic {ι : Type*} (p : ℕ) (S : Finset F[X])
    (A B : ι → F[X]) (N : F[X]) (hN : ∀ Q ∈ S, Q ∣ N) :
    PolyPeriodic N (avoidanceWeight p S A B) := by
  intro t u
  unfold avoidanceWeight
  congr 1
  apply propext
  constructor <;> intro h i Q hQ
  · exact fun hd => h i Q hQ ((dvd_affine_power_add_period_iff (hN Q hQ) (A i) (B i) t u).mpr hd)
  · exact fun hd => h i Q hQ ((dvd_affine_power_add_period_iff (hN Q hQ) (A i) (B i) t u).mp hd)

/-- The opposite-mark coprimality guard is preserved on every legal
repaired step, by an exact Bézout identity, not an independence claim. -/
theorem coprime_of_affine_step_dvd {U G L : F[X]} (hU : IsCoprime U G)
    (hGL : G ∣ L) : IsCoprime (U+L) G := by
  obtain ⟨a,b,hab⟩ := hU
  obtain ⟨k,rfl⟩ := hGL
  exact ⟨a,b-a*k,by linear_combination hab⟩

theorem cross_coprime_on_repaired_line {p : ℕ} (hp : 2 ≤ p)
    {U₁ U₂ G₁ G₂ D : F[X]} (h₁ : IsCoprime U₁ G₂) (h₂ : IsCoprime U₂ G₁) (t : F[X]) :
    IsCoprime (U₁ + G₁*(D*(G₁*G₂)^(p-1)*t^p)) G₂ ∧
      IsCoprime (U₂ + G₂*(D*(G₁*G₂)^(p-1)*t^p)) G₁ := by
  have hp' : p-1 ≠ 0 := by omega
  refine ⟨coprime_of_affine_step_dvd h₁ ?_,coprime_of_affine_step_dvd h₂ ?_⟩
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ((dvd_mul_left G₂ G₁).trans (dvd_pow_self _ hp')) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ((dvd_mul_right G₁ G₂).trans (dvd_pow_self _ hp')) _) _) _

open scoped Classical in
/-- The same repaired line descends to both genuine stripped copies,
whenever their cross-multiplied signs have zero average. -/
theorem stripped_sum_eq_fixedSign_mul_transported {p g : ℕ} [Fintype F]
    (hp : 2 ≤ p) (D G₁ G₂ U₁ U₂ : F[X]) (h₁ : IsCoprime U₁ G₂)
    (h₂ : IsCoprime U₂ G₁) (hG₁ : Squarefree G₁) (hG₂ : Squarefree G₂)
    (f : F[X] → ℤ) :
    let steps (t : F[X]) := D*(G₁*G₂)^(p-1)*t^p
    ∑ t : V F g, f t.1 * (UniqueFactorizationMonoid.moebius (U₁ + G₁*steps t.1) *
      UniqueFactorizationMonoid.moebius (U₂ + G₂*steps t.1)) =
      (∑ t : V F g, f t.1 * (UniqueFactorizationMonoid.moebius ((U₁ + G₁*steps t.1)*G₂) *
      UniqueFactorizationMonoid.moebius ((U₂ + G₂*steps t.1)*G₁))) *
      (UniqueFactorizationMonoid.moebius G₁ * UniqueFactorizationMonoid.moebius G₂) := by
  dsimp only
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro t _
  have h := cross_coprime_on_repaired_line (D := D) hp h₁ h₂ t.1
  rw [OddTwin.MarkedCrossTransport.stripped_moebius_product_eq h.1 h.2 hG₁ hG₂]
  ring


/-- Even unrelated Pellet denominators cannot remove the cross-mark
degree loss if their signed numerators share the same literal movement
and both resultants are nonzero. -/
theorem cross_mark_power_dvd_common_move {p : ℕ} (hp : 0 < p)
    {G₁ G₂ D₁ D₂ U₁ U₂ u z₁ z₂ : F[X]}
    (hG₁ : Squarefree G₁) (hG₂ : Squarefree G₂) (hG : IsCoprime G₁ G₂)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0)
    (hr₁ : D₁.resultant (U₁*G₂) ≠ 0) (hr₂ : D₂.resultant (U₂*G₁) ≠ 0)
    (hu₁ : (G₁*G₂)*u = D₁*z₁^p) (hu₂ : (G₁*G₂)*u = D₂*z₂^p) :
    (G₁*G₂)^(p-1) ∣ u := by
  have hc₁ : IsCoprime D₁ (U₁*G₂) := by
    by_contra h
    exact hr₁ (resultant_eq_zero_iff.mpr ⟨Or.inl hD₁,h⟩)
  have hc₂ : IsCoprime D₂ (U₂*G₁) := by
    by_contra h
    exact hr₂ (resultant_eq_zero_iff.mpr ⟨Or.inl hD₂,h⟩)
  have hd₂ : G₂ ∣ D₁*z₁^p := hu₁ ▸ dvd_mul_of_dvd_left (dvd_mul_left G₂ G₁) u
  have hd₁ : G₁ ∣ D₂*z₂^p := hu₂ ▸ dvd_mul_of_dvd_left (dvd_mul_right G₁ G₂) u
  have hz₁ := (hG₂.dvd_pow_iff_dvd hp.ne').mp (hc₁.of_mul_right_right.symm.dvd_of_dvd_mul_left hd₂)
  have hz₂ := (hG₁.dvd_pow_iff_dvd hp.ne').mp (hc₂.of_mul_right_right.symm.dvd_of_dvd_mul_left hd₁)
  have hd₂' : G₂^p ∣ (G₁*G₂)*u :=
    hu₁.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz₁ p) D₁
  have hd₁' : G₁^p ∣ (G₁*G₂)*u :=
    hu₂.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz₂ p) D₂
  have hPow : (G₁*G₂)^p ∣ (G₁*G₂)*u := by
    rw [mul_pow]
    exact (hG.pow (m := p) (n := p)).mul_dvd hd₁' hd₂'
  obtain ⟨k,hk⟩ := hPow
  have hGp : (G₁*G₂)^p = (G₁*G₂) * (G₁*G₂)^(p-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  rw [hGp] at hk
  exact ⟨k,mul_left_cancel₀ (mul_ne_zero hG₁.ne_zero hG₂.ne_zero)
    (hk.trans (mul_assoc (G₁*G₂) _ _))⟩

theorem cross_mark_common_move_degree_cap {p m : ℕ} (hp : 0 < p)
    {G₁ G₂ D₁ D₂ U₁ U₂ z₁ z₂ : F[X]} (u : V F m)
    (hG₁ : Squarefree G₁) (hG₂ : Squarefree G₂) (hG : IsCoprime G₁ G₂)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0)
    (hr₁ : D₁.resultant (U₁*G₂) ≠ 0) (hr₂ : D₂.resultant (U₂*G₁) ≠ 0)
    (hu₀ : u.1 ≠ 0) (hu₁ : (G₁*G₂)*u.1 = D₁*z₁^p) (hu₂ : (G₁*G₂)*u.1 = D₂*z₂^p) :
    (p-1)*(G₁.natDegree+G₂.natDegree) < m := by
  have h := natDegree_le_of_dvd
    (cross_mark_power_dvd_common_move hp hG₁ hG₂ hG hD₁ hD₂ hr₁ hr₂ hu₁ hu₂) hu₀
  rw [natDegree_pow, natDegree_mul hG₁.ne_zero hG₂.ne_zero] at h
  exact lt_of_le_of_lt h ((natDegree_lt_iff_degree_lt hu₀).mpr (Polynomial.mem_degreeLT.mp u.2))

/-- The exact ordinary common-D room in source degrees: with two marks of
each degree u,v, m = n−v−2u and deg G = 2v+2u. -/
theorem literal_cross_mark_degree_room {p s u v n : ℕ} (hp : 0 < p) :
    s + (p-1)*(2*v+2*u) < n - v - 2*u ↔ s + (2*p-1)*v + 2*p*u < n := by
  have hp₂ : (p-1)*2+1 = 2*p-1 := by omega
  have hp₃ : (p-1)*2+2 = 2*p := by omega
  have h : (p-1)*(2*v+2*u)+v+2*u = (2*p-1)*v + 2*p*u := by
    calc
      _ = ((p-1)*2+1)*v + ((p-1)*2+2)*u := by ring
      _ = _ := by rw [hp₂,hp₃]
  omega

end
end
end OddTwin.MarkedRepairedCompletion
