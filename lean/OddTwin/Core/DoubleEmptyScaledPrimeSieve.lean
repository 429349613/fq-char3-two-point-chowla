module

public import OddTwin.Core.DoubleEmptyHankelFibre
public import OddTwin.Core.DiagonalPrimeSieveMass
import Mathlib.Tactic

/-! Off-I upper sieve for the actual affine chart D=Da+I D′.
The direction subspace is in D′, so its codimension is the Hankel
rank, not the Hankel rank plus all previously fixed digits. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.ShortFrequencyTruncation OddTwin.OrthogonalPrimeSieve OddTwin.DiagonalPrimeSieveMass
open OddTwin.DoubleEmptyHankelSpan OddTwin.DoubleEmptyHankelFibre

namespace OddTwin.DoubleEmptyScaledPrimeSieve

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- Off the fixed multiplier a divisibility test has exactly one
translated residue class in the unscaled direction. -/
theorem exists_divisibility_translate {L I : F[X]} (hLI : IsCoprime L I) (D₀ : F[X]) :
    ∃ a : F[X], ∀ x : F[X], L ∣ D₀+I*x ↔ L ∣ a+x := by
  obtain ⟨u,v,huv⟩ := hLI
  refine ⟨v*D₀,fun x => ?_⟩
  have h1 : v*(D₀+I*x)+L*(u*x)=v*D₀+x := by
    calc
      _ = v*D₀+(u*L+v*I)*x := by ring
      _ = _ := by rw [huv, one_mul]
  have h2 : I*(v*D₀+x)+L*(u*D₀)=D₀+I*x := by
    calc
      _ = (u*L+v*I)*D₀+I*x := by ring
      _ = _ := by rw [huv, one_mul]
  exact ⟨fun h => h1 ▸ dvd_add (dvd_mul_of_dvd_right h v) (dvd_mul_right _ _),
    fun h => h2 ▸ dvd_add (dvd_mul_of_dvd_right h I) (dvd_mul_right _ _)⟩

/-- Exact short squarefree-modulus expectation in the scaled affine
chart. This reduces to the established short-CRT fibre calculation. -/
theorem expect_scaled_affine_divisibility {s : ℕ} (U : Submodule F (V F s)) [Fintype U]
    {L I : F[X]} (hL : L.Monic) (hLI : IsCoprime L I)
    (hsurj : Function.Surjective ((residueLinear s hL).comp U.subtype)) (D₀ : F[X]) :
    (𝔼 x : U, if L ∣ D₀+I*x.1.1 then (1 : ℝ) else 0) =
      1/(Fintype.card F : ℝ)^L.natDegree := by
  obtain ⟨a,ha⟩ := exists_divisibility_translate hLI D₀
  simpa only [ha] using
    (expect_affine_divisibility U hL hsurj a :
      (𝔼 x : U, if L ∣ a+x.1.1 then (1 : ℝ) else 0) = _)

omit [Fintype F] in
/-- The degree-s monic center stays monic in the actual multiplier chart
if the entire scaled free box lies strictly below its leading term. -/
theorem scaled_mem_monic {s d : ℕ} (I : F[X]) (hdeg : I.natDegree+s ≤ d)
    (D₀ : M F d) (x : V F s) : D₀.1+I*x.1 ∈ M F d := by
  apply OddTwin.ConditionalSmoothingBox.mem_monic_add_box le_rfl D₀
  rw [Polynomial.mem_degreeLT]
  by_cases hx : x.1=0
  · simp [hx]
  have hxd := (Polynomial.mem_degreeLT.mp x.2)
  rw [degree_eq_natDegree hx] at hxd
  have hxs : x.1.natDegree < s := by exact_mod_cast hxd
  have h := (natDegree_mul_le (p := I) (q := x.1))
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (I*x.1).natDegree < d by omega))

/-- Mark's centered optimal upper sieve in the actual Da+I D′ chart.
The only modification is the exact translated residue law off I. -/
theorem scaled_affine_orthogonal_prime_upper {s d b j : ℕ} (U : Submodule F (V F s)) [Fintype U]
    (S : Finset F[X]) (hSP : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hCRT : ∀ L : F[X], ∀ hL : L.Monic, L.natDegree ≤ b → (∀ P ∈ S, ¬ P ∣ L) →
      Function.Surjective ((residueLinear s hL).comp U.subtype))
    {I : F[X]} (hI : ∀ P : MonicPrime F, P.1 ∣ I → P.1 ∈ S)
    (D₀ : M F d) (hdeg : I.natDegree+s ≤ d) (hjd : j<d) (hjb : j+j ≤ b) :
    (𝔼 x : U, if Irreducible (D₀.1+I*x.1.1) then (1 : ℝ) else 0) ≤ 1 / diagonalMass j S := by
  let T := eligibleSubsets j S
  let f (x : U) := D₀.1+I*x.1.1
  let e (P : MonicPrime F) (x : U) : ℝ := if P.1 ∣ f x then 1 else 0
  let q := (Fintype.card F : ℝ)
  let a (P : MonicPrime F) : ℝ := 1/q^P.1.natDegree
  have hq : 1<q := by
    dsimp only [q]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0<q := by linarith
  have ha0 (P : MonicPrime F) : 0<a P := one_div_pos.mpr (pow_pos hq0 _)
  have ha1 (P : MonicPrime F) : a P<1 := by
    apply (div_lt_iff₀ (pow_pos hq0 _)).mpr
    simpa only [one_mul] using one_lt_pow₀ hq P.2.2.natDegree_pos.ne'
  have hT : ∅ ∈ T := mem_eligibleSubsets.mpr ⟨empty_subset _, by simp⟩
  have hBit (P : MonicPrime F) (x : U) : e P x = 0 ∨ e P x = 1 := by
    by_cases h : P.1 ∣ f x <;> simp [e,h]
  have hOn (R : Finset (MonicPrime F)) (hR : R ∈ T) (P : MonicPrime F) (hP : P ∈ R)
      (x : U) (hx : Irreducible (f x)) : e P x = 0 := by
    have hPdeg := (mem_eligiblePrimes.mp ((mem_eligibleSubsets.mp hR).1 hP)).1
    have hm : f x ∈ M F d := scaled_mem_monic I hdeg D₀ x.1
    apply ite_eq_right
    intro hd
    have he := eq_of_monic_of_associated P.2.1 hm.1
      ((P.2.2.dvd_irreducible_iff_associated hx).mp hd)
    rw [he, hm.2] at hPdeg
    exact (not_le_of_gt hjd) hPdeg
  have hHits (R : Finset (MonicPrime F)) (hR : R ∈ T) (V : Finset (MonicPrime F)) (hV : V ∈ T)
      (J : Finset (MonicPrime F)) (hJ : J ⊆ R ∪ V) :
      (𝔼 x : U, ∏ P ∈ J, e P x) = ∏ P ∈ J, a P := by
    let L : F[X] := ∏ P ∈ J, P.1
    have hLm : L.Monic := monic_prod_of_monic _ _ fun P _ => P.2.1
    have hLdeg : L.natDegree = ∑ P ∈ J, P.1.natDegree :=
      natDegree_prod_of_monic _ _ fun P _ => P.2.1
    have hLshort : L.natDegree ≤ b := by
      rw [hLdeg]
      refine (sum_le_sum_of_subset hJ).trans ?_
      have hb₀ := sum_union_inter (s₁ := R) (s₂ := V) (f := fun P : MonicPrime F => P.1.natDegree)
      have hR' := (mem_eligibleSubsets.mp hR).2
      have hV' := (mem_eligibleSubsets.mp hV).2
      omega
    have hPoff (P : MonicPrime F) (hP : P ∈ J) : P.1 ∉ S :=
      (mem_eligiblePrimes.mp ((mem_union.mp (hJ hP)).elim
        (fun z => (mem_eligibleSubsets.mp hR).1 z) (fun z => (mem_eligibleSubsets.mp hV).1 z))).2
    have hLS (Q : F[X]) (hQ : Q ∈ S) : ¬ Q ∣ L := by
      have hqP := hSP Q hQ
      apply hqP.2.coprime_iff_not_dvd.mp
      apply IsCoprime.prod_right
      intro P hP
      apply hqP.2.coprime_iff_not_dvd.mpr
      intro h
      have he := eq_of_monic_of_associated hqP.1 P.2.1
        ((hqP.2.dvd_irreducible_iff_associated P.2.2).mp h)
      exact hPoff P hP (he ▸ hQ)
    have hLI : IsCoprime L I := IsCoprime.prod_left fun P hP =>
      P.2.2.coprime_iff_not_dvd.mpr (fun h => hPoff P hP (hI P h))
    have hI' (x : U) : (∏ P ∈ J, e P x) = if L ∣ f x then (1 : ℝ) else 0 := by
      by_cases hx : L ∣ f x
      · rw [ite_eq_left hx]
        apply prod_eq_one
        intro P hP
        exact ite_eq_left ((primeSubset_prod_dvd_iff J (f x)).mp hx P hP)
      · rw [ite_eq_right hx]
        have h : ¬ ∀ P ∈ J, P.1 ∣ f x := fun hz => hx ((primeSubset_prod_dvd_iff J (f x)).mpr hz)
        push Not at h
        obtain ⟨P, hP, hPdiv⟩ := h
        exact prod_eq_zero hP (ite_eq_right hPdiv)
    calc
      _ = 𝔼 x : U, if L ∣ f x then (1 : ℝ) else 0 := expect_congr rfl fun x _ => hI' x
      _ = 1/q^L.natDegree := expect_scaled_affine_divisibility U hLm hLI (hCRT L hLm hLshort hLS) D₀.1
      _ = _ := by simp only [a, prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum, hLdeg]
  have h := centered_prime_expect_le T e a (fun x => Irreducible (f x)) hT ha0 ha1 hBit hOn hHits
  have he (P : MonicPrime F) : a P/(1-a P) = 1/(q^P.1.natDegree-1) := by
    have hqn := (pow_pos hq0 P.1.natDegree).ne'
    have hqd := (sub_pos.mpr (one_lt_pow₀ hq P.2.2.natDegree_pos.ne')).ne'
    dsimp [a]
    field_simp [hqn,hqd]
  simpa only [diagonalMass, he, T, q, f] using h

/-- Separate the finite deletion loss from the fixed progression
modulus. Counting all its prime factors as exceptional would lose
the normalization that is needed in the refinement iteration. -/
theorem removalPenalty_union_le (j : ℕ) (S E : Finset F[X]) :
    removalPenalty j (S ∪ E) ≤ removalPenalty j S * removalPenalty j E := by
  have h : removedEligible j (S ∪ E) = removedEligible j S ∪ removedEligible j E := by
    ext P
    simp only [removedEligible, mem_filter, mem_union]
    tauto
  unfold removalPenalty
  rw [h]
  let f (P : MonicPrime F) := 1+reciprocalPrimeWeight P
  let R := removedEligible j S
  let T := removedEligible j E
  have hnonneg : 0 ≤ ∏ P ∈ R ∪ T, f P :=
    prod_nonneg fun P _ => by dsimp [f]; linarith [reciprocalPrimeWeight_pos P]
  have hge : 1 ≤ ∏ P ∈ R ∩ T, f P :=
    Finset.one_le_prod₀ fun P _ => by dsimp [f]; linarith [reciprocalPrimeWeight_pos P]
  change (∏ P ∈ R ∪ T, f P) ≤ _
  exact (mul_le_mul_of_nonneg_left hge hnonneg).trans_eq
    (prod_union_inter (s₁ := R) (s₂ := T) (f := f)) |>.trans' (by simp)

/-- Inverse local survival product for the fixed progression modulus.
No prime-count estimate is included in this definition. -/
def inverseUnitFactor (I : F[X]) (hI : I ≠ 0) : ℝ :=
  ∏ P ∈ labelledFactors I hI, (1 / (1 - reciprocalPrimeWeight P))

theorem reciprocalPrimeWeight_lt_one (P : MonicPrime F) : reciprocalPrimeWeight P<1 := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hp := one_lt_pow₀ hq P.2.2.natDegree_pos.ne'
  apply (div_lt_iff₀ (zero_lt_one.trans hp)).mpr
  simpa only [one_mul] using hp

theorem inverseUnitFactor_pos (I : F[X]) (hI : I ≠ 0) : 0 < inverseUnitFactor I hI :=
  prod_pos fun P _ => one_div_pos.mpr (sub_pos.mpr (reciprocalPrimeWeight_lt_one P))

theorem fixedFactor_removalPenalty_le_inverseUnitFactor (I : F[X]) (hI : I ≠ 0) (j : ℕ) :
    removalPenalty j ((labelledFactors I hI).image Subtype.val) ≤ inverseUnitFactor I hI := by
  have hsub : removedEligible j ((labelledFactors I hI).image Subtype.val) ⊆ labelledFactors I hI := by
    intro P hP
    obtain ⟨Q,hQ,hQP⟩ := mem_image.mp (mem_filter.mp hP).2
    exact (Subtype.ext hQP : Q=P) ▸ hQ
  unfold removalPenalty inverseUnitFactor
  apply prod_mono_of_subset_of_one_le₀ hsub
  · intro P _
    linarith [reciprocalPrimeWeight_pos P]
  · intro P _
    apply (le_div_iff₀ (sub_pos.mpr (reciprocalPrimeWeight_lt_one P))).mpr
    nlinarith only [sq_nonneg (reciprocalPrimeWeight P)]
  · intro P _ _
    apply (le_div_iff₀ (sub_pos.mpr (reciprocalPrimeWeight_lt_one P))).mpr
    linarith [reciprocalPrimeWeight_pos P]

/-- In the actual multiplier chart the short sieve costs only
codimension plus one, times the one fixed modulus factor that
also occurs in the baseline progression density. -/
theorem scaled_affine_prime_expect_le_explicit {s d b j k : ℕ}
    (U : Submodule F (V F s)) [Fintype U] (hW : Module.finrank F U.dualAnnihilator ≤ k)
    (hcap : (k+1)*b ≤ s) {I : F[X]} (hI : I ≠ 0)
    (D₀ : M F d) (hdeg : I.natDegree+s ≤ d) (hjd : j<d) (hjb : j+j≤b) :
    (𝔼 x : U, if Irreducible (D₀.1+I*x.1.1) then (1 : ℝ) else 0) ≤
      ((k+1 : ℕ) : ℝ)*inverseUnitFactor I hI /
        (((j+1 : ℕ) : ℝ)-((j-1 : ℕ) : ℝ)/(Fintype.card F : ℝ)) := by
  obtain ⟨S,hS,hSP,hCRT⟩ := exists_removedPrimes_restricted_residue_surjective U hW hcap
  let E := (labelledFactors I hI).image Subtype.val
  have hE (P : F[X]) (hP : P ∈ E) : P.Monic ∧ Irreducible P := by
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hP
    exact Q.2
  have hOff (P : MonicPrime F) (hPI : P.1 ∣ I) : P.1 ∈ S ∪ E :=
    mem_union_right S (mem_image.mpr ⟨P, (mem_labelledFactors hI P).mpr
      ((Polynomial.mem_normalizedFactors_iff hI).mpr ⟨P.2.2,P.2.1,hPI⟩), rfl⟩)
  have h := scaled_affine_orthogonal_prime_upper U (S ∪ E)
    (fun P hP => (mem_union.mp hP).elim (hSP P) (hE P))
    (fun L hL hLb hA => hCRT L hL hLb fun P hP => hA P (mem_union_left _ hP))
    hOff D₀ hdeg hjd hjb
  let W := ((j+1 : ℕ) : ℝ)-((j-1 : ℕ) : ℝ)/(Fintype.card F : ℝ)
  let Y := removalPenalty j (S ∪ E)
  have hWpos : 0<W := explicitSquarefreeMass_pos j
  have hYpos : 0<Y := prod_pos fun P _ => by linarith [reciprocalPrimeWeight_pos P]
  have hYS : removalPenalty j S ≤ ((k+1 : ℕ) : ℝ) :=
    (removalPenalty_le_card_add_one j S).trans (by exact_mod_cast Nat.add_le_add_right hS 1)
  have hYE : removalPenalty j E ≤ inverseUnitFactor I hI :=
    fixedFactor_removalPenalty_le_inverseUnitFactor I hI j
  have hPenalty : Y ≤ ((k+1 : ℕ) : ℝ)*inverseUnitFactor I hI := by
    exact (removalPenalty_union_le j S E).trans <| mul_le_mul hYS hYE
      (prod_nonneg fun P _ => by linarith [reciprocalPrimeWeight_pos P]) (by positivity)
  refine h.trans ?_
  calc
    _ ≤ 1/(W/Y) := one_div_le_one_div_of_le (div_pos hWpos hYpos) (diagonalMass_ge_explicit j (S ∪ E))
    _ = Y/W := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hPenalty hWpos.le

omit [Fintype F] in
theorem hankelRowMap_annihilator_finrank (w : F[X] →ₗ[F] F) (B : F[X]) (p s c : ℕ) :
    Module.finrank F (hankelRowMap w B p s c).ker.dualAnnihilator = (hankelMatrix w B p s c).rank := by
  let _ : FiniteDimensional F (V F s) := Module.Finite.of_basis (Polynomial.degreeLT.basis F s)
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (hankelRowMap w B p s c).ker
  rw [hankelRowMap_kernel_finrank, Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F s), Fintype.card_fin] at h
  have hr : (hankelMatrix w B p s c).rank ≤ s := Matrix.rank_le_height _
  omega

omit [Fintype F] in
/-- Primality indicator of the unshifted affine D chart. -/
def primeChartIndicator {s : ℕ} (D₀ I : F[X]) (x : V F s) : ℝ :=
  if Irreducible (D₀+I*x.1) then 1 else 0

section ActualHankel

variable {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p]

omit [Fintype F] in
/-- The actual signed annihilation event at a given D′ coordinate. -/
def annihilatesDirection (ψ : AddChar F ℂ) (w : F[X] →ₗ[F] F) (D₀ I : F[X])
    (ε : F) {s : ℕ} (c : ℕ) (x : V F s) : Prop :=
  ∀ Y : F[X], Y.degree<c → ψ (w (ε • ((D₀+I*x.1)*I^(p-1)*Y^p))) = 1

/-- The normalized prime-weighted annihilation bound after the fixed
modulus factor cancels against a supplied prime density lower bound
in the identical CRT/top-digit subclass. -/
theorem primeChart_annihilation_le_explicit {s c d b j : ℕ}
    (D₀ : M F d) (I : F[X]) (hI : I ≠ 0) (hd : 0<d) (hdeg : I.natDegree+s ≤ d)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (w : F[X] →ₗ[F] F) {ε : F} (hε : ε ≠ 0)
    (hcap : ((hankelMatrix w (I^p) p s c).rank+1)*b ≤ s)
    (hjd : j<d) (hjb : j+j ≤ b)
    (hbase : inverseUnitFactor I hI / (2*(d : ℝ)) ≤ 𝔼 x : V F s, primeChartIndicator D₀.1 I x) :
    (𝔼 x : V F s, if annihilatesDirection (p := p) ψ w D₀.1 I ε c x
      then primeChartIndicator D₀.1 I x else 0) / (𝔼 x : V F s, primeChartIndicator D₀.1 I x) ≤
      (1/(Fintype.card F : ℝ)^(hankelMatrix w (I^p) p s c).rank) *
        (2*(d : ℝ)*(((hankelMatrix w (I^p) p s c).rank+1 : ℕ) : ℝ) /
          (((j+1 : ℕ) : ℝ)-((j-1 : ℕ) : ℝ)/(Fintype.card F : ℝ))) := by
  let g : V F s → ℝ := primeChartIndicator D₀.1 I
  let r := (hankelMatrix w (I^p) p s c).rank
  let W := (((j+1 : ℕ) : ℝ)-((j-1 : ℕ) : ℝ)/(Fintype.card F : ℝ))
  let Φ := inverseUnitFactor I hI
  let C := ((r+1 : ℕ) : ℝ)*Φ/W
  let b₀ := Φ / (2*(d : ℝ))
  have hΦ : 0 < Φ := inverseUnitFactor_pos I hI
  have hW : 0 < W := explicitSquarefreeMass_pos j
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb₀ : 0<b₀ := div_pos hΦ (mul_pos (by norm_num) hd')
  have hC : 0≤C := div_nonneg (mul_nonneg (by positivity) hΦ.le) hW.le
  have hUp (z : V F s) : (𝔼 u : (hankelRowMap w (I^p) p s c).ker, g (z+u.1)) ≤ C := by
    let Z : M F d := ⟨D₀.1+I*z.1,scaled_mem_monic I hdeg D₀ z⟩
    have hu := scaled_affine_prime_expect_le_explicit (hankelRowMap w (I^p) p s c).ker
      (hankelRowMap_annihilator_finrank w (I^p) p s c).le hcap hI Z hdeg hjd hjb
    refine le_trans ?_ hu
    apply le_of_eq
    apply expect_congr rfl
    intro x _
    have he : D₀.1+I*(z+x.1).1 = Z.1+I*x.1.1 := by
      change D₀.1+I*(z.1+x.1.1)=D₀.1+I*z.1+I*x.1.1
      ring
    simp only [g,primeChartIndicator,he]
  have h := conditioned_source_annihilation_le ψ hψ w I D₀.1 hε g hb₀ hbase hC
    (fun z _ => hUp z)
  have hratio : C/b₀ = 2*(d : ℝ)*((r+1 : ℕ) : ℝ)/W := by
    dsimp only [C,b₀]
    field_simp
  rw [hratio] at h
  exact h

/-- With free D′ width at least half the full prime degree, the floor
choice of sieve levels yields a uniform 16(r+1)² q^(−r) bound.
The precise baseline prime density is the only prime-distribution
input in this declaration. -/
theorem primeChart_annihilation_le_rank_square {s c d : ℕ}
    (D₀ : M F d) (I : F[X]) (hI : I ≠ 0) (hd : 0<d) (hdeg : I.natDegree+s ≤ d)
    (hs : d≤2*s)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (w : F[X] →ₗ[F] F) {ε : F} (hε : ε ≠ 0)
    (hbase : inverseUnitFactor I hI / (2*(d : ℝ)) ≤ 𝔼 x : V F s, primeChartIndicator D₀.1 I x) :
    (𝔼 x : V F s, if annihilatesDirection (p := p) ψ w D₀.1 I ε c x
      then primeChartIndicator D₀.1 I x else 0) / (𝔼 x : V F s, primeChartIndicator D₀.1 I x) ≤
      16 * (((hankelMatrix w (I^p) p s c).rank+1 : ℕ) : ℝ)^2 /
        (Fintype.card F : ℝ)^(hankelMatrix w (I^p) p s c).rank := by
  let r := (hankelMatrix w (I^p) p s c).rank
  let b := s/(r+1)
  let j := b/2
  let R := ((r+1 : ℕ) : ℝ)
  let J := ((j+1 : ℕ) : ℝ)
  let W := J-((j-1 : ℕ) : ℝ)/(Fintype.card F : ℝ)
  have hcap : (r+1)*b ≤ s := Nat.mul_div_le _ _
  have hb : b≤s := Nat.div_le_self _ _
  have hjb : j+j≤b := by simpa only [j,two_mul] using (Nat.mul_div_le b 2)
  have hjd : j<d := by omega
  have h := primeChart_annihilation_le_explicit D₀ I hI hd hdeg ψ hψ w hε hcap hjd hjb hbase
  have hb' : b+1 ≤ 2*(j+1) := by
    have h₁ := Nat.mod_add_div b 2
    have h₂ := Nat.mod_lt b (by decide : 0<2)
    dsimp only [j]
    omega
  have hs' : s ≤ (r+1)*(2*(j+1)) :=
    (Nat.lt_mul_div_succ s (Nat.succ_pos r)).le.trans (Nat.mul_le_mul_left _ hb')
  have hd' : (d : ℝ) ≤ 4*R*J := by
    have hD : d ≤ 4*(r+1)*(j+1) := hs.trans <|
      (Nat.mul_le_mul_left 2 hs').trans_eq (by ring)
    dsimp only [R,J]
    exact_mod_cast hD
  have hq : 2 ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hdiv : ((j-1 : ℕ) : ℝ)/(Fintype.card F : ℝ) ≤ J/2 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ)<2) hq).trans ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    dsimp only [J]
    exact_mod_cast (show j-1≤j+1 by omega)
  have hden : J ≤ 2*W := by dsimp only [W]; linarith
  have hdw : (d : ℝ) ≤ 8*R*W := hd'.trans <|
    (mul_le_mul_of_nonneg_left hden (by positivity : 0≤4*R)).trans_eq (by ring)
  have hW : 0<W := explicitSquarefreeMass_pos j
  have hQ : 2*(d : ℝ)*R/W ≤ 16*R^2 := by
    apply (div_le_iff₀ hW).mpr
    calc
      _ = (2*R)*d := by ring
      _ ≤ (2*R)*(8*R*W) := mul_le_mul_of_nonneg_left hdw (by positivity)
      _ = _ := by ring
  refine h.trans ?_
  calc
    _ ≤ (1/(Fintype.card F : ℝ)^r)*(16*R^2) := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by ring

end ActualHankel

end

end OddTwin.DoubleEmptyScaledPrimeSieve
