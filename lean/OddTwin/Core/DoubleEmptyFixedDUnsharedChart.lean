module

public import OddTwin.Core.DoubleEmptyUnsharedPrime
public import OddTwin.Core.DoubleEmptySelectorTail
import all OddTwin.Core.DoubleEmptyUnsharedPrime
import all OddTwin.Core.CartierWronskian

import Mathlib.Tactic

/-! Keep the auxiliary prime D fixed and use the exact polynomial
jets of P. Primes dividing the fixed Wronskian difference can be
excluded at bounded degree cost; no growing D-distribution estimate
is needed for the unshared-prime exclusion. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.CartierWronskian (wronskian)
open OddTwin.DoubleEmptyUnsharedPrime OddTwin.DoubleEmptySelectorTail

namespace OddTwin.DoubleEmptyFixedDUnsharedChart

noncomputable section

variable {F : Type*} [Field F]

/-- The unshared Wronskian prime used by the double-empty selector. -/
def HasUnsharedSimplePrime (S : Finset F[X]) (D G P : F[X]) : Prop :=
  ∃ π ∈ S, π ∣ wronskian D P ∧ ¬π^2 ∣ wronskian D P ∧
    ¬π ∣ wronskian D (G-P) ∧ ¬π ∣ D ∧ ¬π ∣ G

/-- Apart from the CRT modulus, the excluded primes only divide
fixed data for this D, independently of the random P. -/
def fixedDExcludedDivisor (I D G : F[X]) : F[X] :=
  I*D*(G*wronskian D G)

theorem fixedDExcludedDivisor_degree_le (I D G : F[X]) :
    (fixedDExcludedDivisor I D G).natDegree ≤ I.natDegree+2*D.natDegree+2*G.natDegree := by
  have h0 := off_divisor_natDegree_le 1 I D 0 1 G
  simp only [sub_zero,one_pow,one_mul,natDegree_zero,natDegree_one,max_self,mul_zero,add_zero] at h0
  rw [fixedDExcludedDivisor,show I*D*(G*wronskian D G)=(I*D*wronskian D G)*G by ring]
  exact (natDegree_mul_le_of_le h0 (le_refl G.natDegree)).trans_eq (by ring)

variable [Fintype F]

/-- Chebyshev with D fixed, and with arbitrary common affine offset
A. This is obtained from the checked one- and two-prime anchored
identities for P, not from equidistribution of prime D. -/
theorem fixedD_source_failure_le {n U₀ : ℕ} {I D G : F[X]} (A r : F[X])
    (S : Finset F[X]) (hI : I.Monic) (hodd : (2 : F)≠0)
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ π.natDegree≤U₀ ∧
      ¬π ∣ fixedDExcludedDivisor I D G)
    (hLen : I.natDegree+6*U₀≤n) (hμ : 0<simpleMass S) :
    (Nat.card {U : SourceBox n I r // ¬HasUnsharedSimplePrime S D G (U.1.1+A)} : ℚ) /
      (Nat.card (SourceBox n I r) : ℚ) ≤ (simpleMass S)⁻¹ := by
  let P (π : F[X]) (U : SourceBox n I r) := Simple π (wronskian D (U.1.1+A))
  let w (π : F[X]) := ((Fintype.card F : ℚ)^π.natDegree)⁻¹ -
    ((Fintype.card F : ℚ)^(2*π.natDegree))⁻¹
  have hΩ' : Nat.card (SourceBox n I r) = (Fintype.card F)^(n-I.natDegree) :=
    card_sourceBox hI (by omega) r
  have hΩ : (Fintype.card (SourceBox n I r) : ℚ) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card,hΩ',Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have helig (π : F[X]) (hπ : π ∈ S) :
      IsCoprime π D ∧ IsCoprime I π ∧ ¬π ∣ wronskian D G ∧ ¬π ∣ D ∧ ¬π ∣ G := by
    obtain ⟨_,hp,_,hd⟩ := hS π hπ
    have hDi : ¬π ∣ D := fun h => hd ((h.trans (dvd_mul_left _ I)).trans (dvd_mul_right _ _))
    have hIi : ¬π ∣ I := fun h => hd ((h.trans (dvd_mul_right _ D)).trans (dvd_mul_right _ _))
    have hWi : ¬π ∣ wronskian D G := fun h =>
      hd ((h.trans (dvd_mul_left _ G)).trans (dvd_mul_left _ (I*D)))
    have hGi : ¬π ∣ G := fun h =>
      hd ((h.trans (dvd_mul_right _ (wronskian D G))).trans (dvd_mul_left _ (I*D)))
    exact ⟨hp.coprime_iff_not_dvd.mpr hDi,(hp.coprime_iff_not_dvd.mpr hIi).symm,hWi,hDi,hGi⟩
  have havg (π : F[X]) (hπ : π ∈ S) : avg (fun U => ind (P π U)) = w π := by
    obtain ⟨hm,hi,hd,_⟩ := hS π hπ
    exact average_simple _ r hI hm (PerfectField.separable_of_irreducible hi)
      (helig π hπ).1 (helig π hπ).2.1 hodd (by omega)
  have hpair (π : F[X]) (hπ : π ∈ S) (θ : F[X]) (hθ : θ ∈ S) (hne : π≠θ) :
      avg (fun U => ind (P π U)*ind (P θ U)) = w π*w θ := by
    obtain ⟨hmπ,hiπ,hdπ,_⟩ := hS π hπ
    obtain ⟨hmθ,hiθ,hdθ,_⟩ := hS θ hθ
    exact average_simple_pair _ r hI hmπ hmθ (PerfectField.separable_of_irreducible hiπ)
      (PerfectField.separable_of_irreducible hiθ) (helig π hπ).1 (helig θ hθ).1
      (helig π hπ).2.1 (helig θ hθ).2.1
      (OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles hmπ hiπ hmθ hiθ hne)
      hodd (by omega)
  have hprob := pairwise_chebyshev hΩ S P w havg hpair hμ
  rw [avg_ind] at hprob
  have he (U : SourceBox n I r) :
      (¬HasUnsharedSimplePrime S D G (U.1.1+A)) ↔ ¬∃ π ∈ S, P π U := by
    apply not_congr
    constructor
    · rintro ⟨π,hπ,h₁,h₂,_⟩
      exact ⟨π,hπ,h₁,h₂⟩
    · rintro ⟨π,hπ,h₁,h₂⟩
      have hC : ¬π ∣ wronskian D (G-(U.1.1+A)) := by
        intro hh
        have hAdd := dvd_add hh h₁
        have hW : wronskian D (G-(U.1.1+A))+wronskian D (U.1.1+A)=wronskian D G := by
          rw [wronskian,wronskian,wronskian,derivative_sub]
          ring
        rw [hW] at hAdd
        exact (helig π hπ).2.2.1 hAdd
      exact ⟨π,hπ,h₁,h₂,hC,(helig π hπ).2.2.2.1,(helig π hπ).2.2.2.2⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact hprob

omit [Fintype F] in
/-- Realize the coordinates of the actual P chart as its exact
CRT subbox before the fixed affine leading-coefficient offset. -/
def chartXEquivSourceBox {p : ℕ} (C : Chart F p) :
    C.XBox ≃ SourceBox (C.n-C.h) C.I 0 := by
  have hLen : C.n-C.h-C.I.natDegree=C.nx := by dsimp only [Chart.nx,Chart.ell]; omega
  let f (x : C.XBox) : SourceBox (C.n-C.h) C.I 0 := by
    have hxv : x.1 ∈ V F (C.n-C.h-C.I.natDegree) := by rw [hLen]; exact x.2
    have hx := (ConditionalSmoothingBox.mem_box_mul_iff C.hI).mpr hxv
    exact ⟨⟨C.I*x.1,hx⟩,by simpa only [sub_zero] using dvd_mul_right C.I x.1⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y hh
    have hxy := congrArg (fun z : SourceBox (C.n-C.h) C.I 0 => z.1.1) hh
    change C.I*x.1=C.I*y.1 at hxy
    exact Subtype.ext (mul_left_cancel₀ C.hI hxy)
  · rintro ⟨⟨Y,hY⟩,hDiv⟩
    obtain ⟨x,hx⟩ := (show C.I∣Y by simpa only [sub_zero] using hDiv)
    have hMem : C.I*x ∈ V F (C.n-C.h) := hx ▸ hY
    have hv := (ConditionalSmoothingBox.mem_box_mul_iff C.hI).mp hMem
    have hv' : x ∈ V F C.nx := hLen ▸ hv
    exact ⟨⟨x,hv'⟩,Subtype.ext (Subtype.ext hx.symm)⟩

/-- The fixed-D Chebyshev estimate on the literal double-empty
residue and top-coefficient chart. -/
theorem fixedD_chart_failure_le {p : ℕ} (C : Chart F p) (D : F[X]) {L U₀ : ℕ}
    (hI : C.I.Monic) (hodd : (2 : F)≠0) (hL : 3≤L)
    (hLen : C.I.natDegree+C.h+6*U₀≤C.n)
    (hB : fixedDExcludedDivisor C.I D C.target≠0)
    (hμ : 0<bandMassLower L U₀ (fixedDExcludedDivisor C.I D C.target)) :
    (Nat.card {x : C.XBox // ¬HasUnsharedSimplePrime (primeBand L U₀) D C.target (C.P x)} : ℚ) /
      (Nat.card C.XBox : ℚ) ≤ (bandMassLower L U₀ (fixedDExcludedDivisor C.I D C.target))⁻¹ := by
  let B := fixedDExcludedDivisor C.I D C.target
  let S := (primeBand (F := F) L U₀).filter (fun π => ¬π ∣ B)
  have hμ' : bandMassLower L U₀ B≤simpleMass S := eligible_primeBand_simpleMass_ge hL hB
  have hpos : 0<simpleMass S := hμ.trans_le hμ'
  have hS (π : F[X]) (hπ : π ∈ S) :
      π.Monic ∧ Irreducible π ∧ π.natDegree≤U₀ ∧ ¬π ∣ B := by
    obtain ⟨hb,hn⟩ := mem_filter.mp hπ
    obtain ⟨hm,hi,_,hU⟩ := mem_primeBand_iff.mp hb
    exact ⟨hm,hi,hU,hn⟩
  have hf := fixedD_source_failure_le (n := C.n-C.h) C.Pₐ.1 0 S hI hodd hS
    (by omega) hpos
  let e := chartXEquivSourceBox C
  have hA (x : C.XBox) : (e x).1.1+C.Pₐ.1=C.P x := by
    change C.I*x.1+C.Pₐ.1=C.Pₐ.1+C.I*x.1
    exact add_comm _ _
  let j (x : {x : C.XBox // ¬HasUnsharedSimplePrime (primeBand L U₀) D C.target (C.P x)}) :
      {U : SourceBox (C.n-C.h) C.I 0 // ¬HasUnsharedSimplePrime S D C.target (U.1.1+C.Pₐ.1)} :=
    ⟨e x.1,by
      rw [hA]
      rintro ⟨π,hπ,hP⟩
      exact x.2 ⟨π,(mem_filter.mp hπ).1,hP⟩⟩
  have hj : Function.Injective j := by
    intro x y hxy
    exact Subtype.ext (e.injective (congrArg Subtype.val hxy))
  have hc := Nat.card_le_card_of_injective j hj
  rw [Nat.card_congr e]
  exact ((div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)).trans hf).trans
    ((inv_le_inv₀ hpos hμ).mpr hμ')

/-- Uniform bound over every prime D not dividing the nonzero target.
The loss from omitting W(D,F)-divisors is charged by total degree,
including the optional omissions at F itself. -/
theorem fixed_prime_D_chart_failure_le {p : ℕ} (C : Chart F p) (d : C.PrimeD) {L U₀ k : ℕ}
    {b : ℚ} (hb : 0<b) (hI : C.I.Monic) (hodd : (2 : F)≠0)
    (hG : C.target≠0) (hGdeg : C.target.natDegree≤C.n)
    (hDG : IsCoprime (C.D d.1) C.target)
    (hL : 3≤L) (hLen : C.I.natDegree+C.h+6*U₀≤C.n) (hDyad : L*2^k≤U₀+1)
    (hMean : b≤(k : ℚ)/8 -
      ((C.I.natDegree+2*C.s+2*C.n : ℕ) : ℚ)/(L : ℚ)*((Fintype.card F : ℚ)^L)⁻¹) :
    (Nat.card {x : C.XBox // ¬HasUnsharedSimplePrime (primeBand L U₀) (C.D d.1) C.target (C.P x)} : ℚ) /
      (Nat.card C.XBox : ℚ) ≤ b⁻¹ := by
  let D := C.D d.1
  let B := fixedDExcludedDivisor C.I D C.target
  have hD : Irreducible D := d.2
  have hDs := PerfectField.separable_of_irreducible hD
  have hW := wronskian_ne_zero_of_irreducible hD hDs hDG
  have hB : B≠0 := mul_ne_zero (mul_ne_zero hI.ne_zero hD.ne_zero) (mul_ne_zero hG hW)
  have hDegree : B.natDegree≤C.I.natDegree+2*C.s+2*C.n := by
    have h := fixedDExcludedDivisor_degree_le C.I D C.target
    have hd : D.natDegree=C.s := (C.D_monic_degree d.1).2
    dsimp only [B]
    omega
  have hBudget : b≤bandMassLower L U₀ B := by
    have hMass := dyadic_blocks_le_harmonic (show 0<L by omega) hDyad
    have hLoss : (B.natDegree : ℚ)/(L : ℚ)*((Fintype.card F : ℚ)^L)⁻¹ ≤
        ((C.I.natDegree+2*C.s+2*C.n : ℕ) : ℚ)/(L : ℚ)*((Fintype.card F : ℚ)^L)⁻¹ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hDegree) (by positivity))
        (by positivity)
    exact hMean.trans (sub_le_sub hMass hLoss)
  have hμ := hb.trans_le hBudget
  exact (fixedD_chart_failure_le C D hI hodd hL hLen hB hμ).trans
    ((inv_le_inv₀ hμ hb).mpr hBudget)

end

end OddTwin.DoubleEmptyFixedDUnsharedChart
