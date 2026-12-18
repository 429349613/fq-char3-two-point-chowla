module

public import OddTwin.Core.GlobalDerivativeJets
import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-!
# Chebyshev selection of an unshared simple Wronskian prime

This is the double-empty source model: for a single anchored polynomial U
and two fixed choices b₁,b₂, the Wronskians are W(D,U+b_i^p G). Outside
the fixed difference, every simple prime of the first is unshared.
Two-cube CRT gives pairwise independent simple-divisibility events in
the specified degree window. No smoothness weighting is imposed.
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators Classical
open OddTwin.CartierWronskian (wronskian)
open OddTwin.LocalDerivativeJets (rowWronskian)
open OddTwin.GlobalDerivativeJets (card_monic_anchored_wronskian_jets)

noncomputable section

namespace OddTwin.DoubleEmptyUnsharedPrime

section Expectation

variable {Ω : Type*} [Fintype Ω]

private def avg (f : Ω → ℚ) : ℚ := (∑ x, f x)/(Fintype.card Ω : ℚ)

private def ind (P : Prop) : ℚ := if P then 1 else 0

private theorem avg_ind (P : Ω → Prop) :
    avg (fun x => ind (P x)) = (Nat.card {x // P x} : ℚ)/(Nat.card Ω : ℚ) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [avg, ind, Finset.sum_boole]

private theorem avg_mono {f g : Ω → ℚ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem avg_sub (f g : Ω → ℚ) :
    avg (fun x => f x-g x) = avg f - avg g := by
  rw [avg, Finset.sum_sub_distrib, sub_div]
  rfl

private theorem avg_mul_left (c : ℚ) (f : Ω → ℚ) :
    avg (fun x => c*f x) = c*avg f := by rw [avg, ← Finset.mul_sum, mul_div_assoc, avg]

private theorem avg_const (hΩ : (Fintype.card Ω : ℚ) ≠ 0) (c : ℚ) :
    avg (fun _ : Ω => c) = c := by
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc, div_self hΩ, mul_one]

private theorem avg_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Ω → ℚ) :
    avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, avg (f i) := by
  simp only [avg, Finset.sum_div]
  rw [Finset.sum_comm]

omit [Fintype Ω] in
private theorem ind_mul_ind (P R : Prop) : ind P * ind R = ind (P ∧ R) := by
  by_cases hP : P <;> by_cases hR : R <;> simp [ind, hP, hR]

omit [Fintype Ω] in
private theorem ind_and_not (P R : Prop) (h : R → P) : ind (P ∧ ¬R) = ind P - ind R := by
  by_cases hR : R
  · simp [ind, h hR, hR]
  · by_cases hP : P <;> simp [ind, hP, hR]

private theorem avg_centered_product (hΩ : (Fintype.card Ω : ℚ) ≠ 0)
    (f g : Ω → ℚ) {a b : ℚ} (hf : avg f = a) (hg : avg g = b) :
    avg (fun x => (f x-a)*(g x-b)) = avg (fun x => f x*g x) - a*b := by
  have h (x : Ω) : (f x-a)*(g x-b) = f x*g x - (b*f x - (a*b - a*g x)) := by ring
  simp_rw [h, avg_sub, avg_mul_left, avg_const hΩ, hf, hg]
  ring

private theorem pairwise_chebyshev (hΩ : (Fintype.card Ω : ℚ) ≠ 0)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → Ω → Prop) (w : ι → ℚ)
    (havg : ∀ i ∈ S, avg (fun x => ind (P i x)) = w i)
    (hind : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → avg (fun x => ind (P i x)*ind (P j x)) = w i*w j)
    (hμ : 0 < ∑ i ∈ S, w i) :
    avg (fun x => ind (¬∃ i ∈ S, P i x)) ≤ (∑ i ∈ S, w i)⁻¹ := by
  let μ := ∑ i ∈ S, w i
  let Z (x : Ω) := ∑ i ∈ S, ind (P i x)
  have hcov (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      avg (fun x => (ind (P i x)-w i)*(ind (P j x)-w j)) =
        if i = j then w i - (w i)^2 else 0 := by
    rw [avg_centered_product hΩ _ _ (havg i hi) (havg j hj)]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, pow_two]
      congr 1
      simpa only [ind_mul_ind, and_self] using havg i hi
    · rw [ite_eq_right hij, hind i hi j hj hij, sub_self]
  have hv : avg (fun x => (Z x-μ)^2) = ∑ i ∈ S, (w i-(w i)^2) := by
    have h (x : Ω) : (Z x-μ)^2 =
        ∑ i ∈ S, ∑ j ∈ S, (ind (P i x)-w i)*(ind (P j x)-w j) := by
      dsimp only [Z, μ]
      rw [← Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
    simp_rw [h, avg_finset_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_congr rfl (fun j hj => hcov i hi j hj), Finset.sum_ite_eq, ite_eq_left hi]
  have huv : avg (fun x => (Z x-μ)^2) ≤ μ := by
    rw [hv]
    exact Finset.sum_le_sum fun i _ => sub_le_self _ (sq_nonneg _)
  have hl : avg (fun x => μ^2 * ind (¬∃ i ∈ S, P i x)) ≤ avg (fun x => (Z x-μ)^2) := by
    apply avg_mono
    intro x
    by_cases h : ∃ i ∈ S, P i x
    · simp only [ind, h, not_true, ite_false, mul_zero]
      exact sq_nonneg _
    · have hz : Z x = 0 := Finset.sum_eq_zero fun i hi => by
        have hp : ¬P i x := fun hp => h ⟨i,hi,hp⟩
        simp only [ind, hp, ite_false]
      rw [hz, zero_sub, neg_sq]
      simp [ind, h]
  rw [avg_mul_left] at hl
  have hc : (μ^2)*avg (fun x => ind (¬∃ i ∈ S, P i x)) ≤ μ :=
    hl.trans huv
  calc
    _ ≤ μ/(μ^2) := (le_div_iff₀ (sq_pos_of_pos hμ)).mpr (by simpa only [mul_comm] using hc)
    _ = _ := by rw [pow_two, div_mul_eq_div_div, div_self hμ.ne', one_div]

end Expectation

section ActualInput

variable {F : Type*} [Field F]

/-- The literal additive source conditioning, including a fixed
one-copy CRT residue. A top-digit choice can be put in the affine
offset and determines the free input length. -/
abbrev SourceBox (n : ℕ) (Q r : F[X]) :=
  {U : V F n // Q ∣ U.val-r}

/-- The double-empty critical polynomial at the chosen source input. -/
def critical (p : ℕ) (D b G U : F[X]) : F[X] := wronskian D (U+b^p*G)

/-- The entire difference of the two critical polynomials is independent
of the common source input. -/
theorem critical_sub (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (D b₁ b₂ G U : F[X]) :
    critical p D b₂ G U - critical p D b₁ G U = (b₂-b₁)^p * wronskian D G := by
  simp only [critical, OddTwin.CartierWronskian.wronskian, derivative_add, derivative_mul,
    derivative_pow, CharP.cast_eq_zero F p, C_0, zero_mul, zero_add]
  rw [sub_pow_char]
  ring

/-- An ordinary Wronskian with a separable irreducible denominator
coprime to the nonzero shift is nonzero. -/
theorem wronskian_ne_zero_of_irreducible {D G : F[X]} (hD : Irreducible D)
    (hs : D.Separable) (hG : IsCoprime D G) : wronskian D G ≠ 0 := by
  intro h
  have hw : D*G.derivative = D.derivative*G := sub_eq_zero.mp h
  have hd : D ∣ D.derivative*G := hw ▸ dvd_mul_right D G.derivative
  exact hD.not_isUnit ((isCoprime_self.mp ((hs.mul_right hG).of_isCoprime_of_dvd_right hd)))

/-- A prime away from the fixed difference cannot divide both critical
polynomials. The first-copy simple event then supplies an unshared
simple prime. -/
theorem unshared_of_off_difference (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {D b₁ b₂ G U π : F[X]}
    (hΔ : ¬π ∣ (b₂-b₁)^p * wronskian D G)
    (h₁ : π ∣ critical p D b₁ G U) : ¬π ∣ critical p D b₂ G U := by
  intro h₂
  exact hΔ (critical_sub p D b₁ b₂ G U ▸ dvd_sub h₂ h₁)

variable [Fintype F]

private def sourceBoxEquivMonic (n : ℕ) (Q r : F[X]) :
    SourceBox n Q r ≃ {X : M F n // Q ∣ X.val-((Polynomial.X : F[X])^n+r)} := by
  let e : V F n ≃ M F n := (Polynomial.monicEquivDegreeLT (R := F) n).symm
  refine e.subtypeEquiv fun x => ?_
  change (Q ∣ x.val-r) ↔ Q ∣ (Polynomial.X : F[X])^n+x.val-((Polynomial.X : F[X])^n+r)
  rw [show (Polynomial.X : F[X])^n+x.val-((Polynomial.X : F[X])^n+r)=x.val-r by ring]

private theorem card_sourceBox {n : ℕ} {Q : F[X]} (hQ : Q.Monic) (hn : Q.natDegree ≤ n) (r : F[X]) :
    Nat.card (SourceBox n Q r) = (Fintype.card F)^(n-Q.natDegree) := by
  rw [Nat.card_congr (sourceBoxEquivMonic n Q r)]
  exact MinimalPrimeStrip.card_monic_congr n _ _ hQ hn

private instance {n : ℕ} {Q r : F[X]} : Fintype (SourceBox n Q r) := Fintype.ofFinite _

private theorem ratio_powers (q : ℚ) (hq : q ≠ 0) {m j : ℕ} (hjm : j ≤ m) :
    q^(m-j)/q^m = (q^j)⁻¹ := by
  have hpow : q^m = q^(m-j)*q^j := by rw [← pow_add, Nat.sub_add_cancel hjm]
  rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ hq), one_div]

private theorem average_anchored_jets {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (π : ι → F[X]) (e : ι → ℕ) {D Q : F[X]} (A r : F[X]) {n : ℕ}
    (hQ : Q.Monic) (hπ : ∀ i ∈ S, (π i).Monic) (hs : ∀ i ∈ S, (π i).Separable)
    (hD : ∀ i ∈ S, IsCoprime (π i) D) (hQπ : ∀ i ∈ S, IsCoprime Q (π i))
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (π i) (π j))
    (hc : ∀ i ∈ S, ∀ k : ℕ, 0 < k → k ≤ e i → (k : F) ≠ 0)
    (hlen : Q.natDegree+(∑ i ∈ S, (e i+1)*(π i).natDegree) ≤ n) :
    avg (fun U : SourceBox n Q r => ind (∀ i ∈ S, (π i)^(e i) ∣ wronskian D (U.val.val+A))) =
      ((Fintype.card F : ℚ)^(∑ i ∈ S, e i*(π i).natDegree))⁻¹ := by
  let T : F[X] := Polynomial.X^n
  let p (x : V F n) := ∀ i ∈ S, (π i)^(e i) ∣ wronskian D (x.val+A)
  let v : V F n ≃ M F n := (Polynomial.monicEquivDegreeLT (R := F) n).symm
  have e₁ : {U : SourceBox n Q r // p U.val} ≃ {U : V F n // Q ∣ U.val-r ∧ p U} :=
    Equiv.subtypeSubtypeEquivSubtypeInter _ p
  have e₂ : {U : V F n // Q ∣ U.val-r ∧ p U} ≃ {X : M F n // Q ∣ X.val-(T+r) ∧
      ∀ i ∈ S, (π i)^(e i) ∣ rowWronskian D X.val-rowWronskian D (T-A)} :=
    v.subtypeEquiv fun x => by
      have hx : (v x).val = T+x.val := rfl
      rw [hx, show T+x.val-(T+r)=x.val-r by ring]
      have hw : rowWronskian D (T+x.val)-rowWronskian D (T-A) =
          -wronskian D (x.val+A) := by
        rw [map_add, map_sub]
        change rowWronskian D T + rowWronskian D x.val - (rowWronskian D T - rowWronskian D A) = _
        rw [show rowWronskian D T + rowWronskian D x.val - (rowWronskian D T-rowWronskian D A) =
          rowWronskian D (x.val+A) by rw [map_add]; ring]
        change D.derivative*(x.val+A)-D*(x.val+A).derivative =
          -(D*(x.val+A).derivative-D.derivative*(x.val+A))
        ring
      simp only [hw, dvd_neg, p]
  have hcard := card_monic_anchored_wronskian_jets S π (fun _ => rowWronskian D (T-A))
    e D Q (T+r) hQ hπ hs hD hQπ hpair hc hlen
  rw [avg_ind, Nat.card_congr (e₁.trans e₂), hcard, card_sourceBox hQ (by omega) r,
    Nat.cast_pow, Nat.cast_pow]
  exact ratio_powers _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (by simp only [Nat.add_mul, Nat.one_mul, Finset.sum_add_distrib] at hlen; omega)

omit [Fintype F] in
private theorem char_digits {e : ℕ} (hodd : (2 : F) ≠ 0) (he : e ≤ 2)
    (k : ℕ) (h₀ : 0 < k) (hk : k ≤ e) : (k : F) ≠ 0 := by
  have hk' : k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl
  · simp
  · simpa using hodd

private theorem univariate_jet {n e : ℕ} {Q π D : F[X]} (A r : F[X])
    (hQ : Q.Monic) (hπ : π.Monic) (hs : π.Separable) (hD : IsCoprime π D)
    (hQπ : IsCoprime Q π) (hodd : (2 : F) ≠ 0) (he : e ≤ 2)
    (hlen : Q.natDegree+3*π.natDegree ≤ n) :
    avg (fun U : SourceBox n Q r => ind (π^e ∣ wronskian D (U.val.val+A))) =
      ((Fintype.card F : ℚ)^(e*π.natDegree))⁻¹ := by
  have hlen' : Q.natDegree+(e+1)*π.natDegree ≤ n :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hlen
  have ha := average_anchored_jets (D := D) ({()} : Finset Unit) (fun _ => π) (fun _ => e) A r hQ
    (fun _ _ => hπ) (fun _ _ => hs) (fun _ _ => hD) (fun _ _ => hQπ)
    (fun i _ j _ h => False.elim (h (Subsingleton.elim i j))) (fun _ _ => char_digits hodd he)
    (by simpa only [Finset.sum_singleton] using hlen')
  have hi (U : SourceBox n Q r) :
      (∀ _ ∈ ({()} : Finset Unit), π^e ∣ wronskian D (U.val.val+A)) ↔
      (π^e ∣ wronskian D (U.val.val+A)) :=
    ⟨fun h => h () (mem_singleton_self _), fun h _ _ => h⟩
  simpa only [Finset.sum_singleton, hi] using ha

private theorem bivariate_jet {n e f : ℕ} {Q π θ D : F[X]} (A r : F[X])
    (hQ : Q.Monic) (hπ : π.Monic) (hθ : θ.Monic) (hsπ : π.Separable) (hsθ : θ.Separable)
    (hDπ : IsCoprime π D) (hDθ : IsCoprime θ D)
    (hQπ : IsCoprime Q π) (hQθ : IsCoprime Q θ) (hp : IsCoprime π θ)
    (hodd : (2 : F) ≠ 0) (he : e ≤ 2) (hf : f ≤ 2)
    (hlen : Q.natDegree+3*π.natDegree+3*θ.natDegree ≤ n) :
    avg (fun U : SourceBox n Q r => ind
      (π^e ∣ wronskian D (U.val.val+A) ∧ θ^f ∣ wronskian D (U.val.val+A))) =
      ((Fintype.card F : ℚ)^(e*π.natDegree))⁻¹ *
        ((Fintype.card F : ℚ)^(f*θ.natDegree))⁻¹ := by
  let σ (i : Bool) := if i then π else θ
  let g (i : Bool) := if i then e else f
  have hpair (i j : Bool) (h : i ≠ j) : IsCoprime (σ i) (σ j) := by
    cases i <;> cases j <;> simp_all [σ, hp.symm]
  have hlen' : Q.natDegree+(∑ i : Bool, (g i+1)*(σ i).natDegree) ≤ n := by
    rw [Fintype.sum_bool]
    change Q.natDegree+((e+1)*π.natDegree+(f+1)*θ.natDegree) ≤ _
    have hπ' := Nat.mul_le_mul_right π.natDegree (show e+1≤3 by omega)
    have hθ' := Nat.mul_le_mul_right θ.natDegree (show f+1≤3 by omega)
    omega
  have hbound (i : Bool) : g i ≤ 2 := by cases i <;> simp [g, hf, he]
  have ha := average_anchored_jets (D := D) (Finset.univ : Finset Bool) σ g A r hQ
    (fun i _ => by cases i <;> simp [σ, hπ, hθ]) (fun i _ => by cases i <;> simp [σ, hsπ, hsθ])
    (fun i _ => by cases i <;> simp [σ, hDπ, hDθ]) (fun i _ => by cases i <;> simp [σ, hQπ, hQθ])
    (fun i _ j _ h => hpair i j h) (fun i _ => char_digits hodd (hbound i)) hlen'
  rw [Fintype.sum_bool] at ha
  change _ = ((Fintype.card F : ℚ)^(e*π.natDegree+f*θ.natDegree))⁻¹ at ha
  rw [pow_add, mul_inv] at ha
  have hi (U : SourceBox n Q r) :
      (∀ i ∈ (Finset.univ : Finset Bool), (σ i)^(g i) ∣ wronskian D (U.val.val+A)) ↔
      (π^e ∣ wronskian D (U.val.val+A) ∧ θ^f ∣ wronskian D (U.val.val+A)) := by
    refine ⟨fun h => ⟨h true (mem_univ _),h false (mem_univ _)⟩, fun h i _ => ?_⟩
    cases i
    · exact h.2
    · exact h.1
  simpa only [hi] using ha

private def Simple (π H : F[X]) : Prop := π ∣ H ∧ ¬π^2 ∣ H

/-- Expected number of eligible simple factors; each prime contributes
its exact (q^{-d}-q^{-2d}) probability. -/
def simpleMass (S : Finset F[X]) : ℚ :=
  ∑ π ∈ S, (((Fintype.card F : ℚ)^π.natDegree)⁻¹ -
    ((Fintype.card F : ℚ)^(2*π.natDegree))⁻¹)

omit [Fintype F] in
private theorem ind_simple (π H : F[X]) :
    ind (Simple π H) = ind (π^1 ∣ H) - ind (π^2 ∣ H) := by
  rw [pow_one]
  exact ind_and_not _ _ (fun h => (dvd_pow_self π (by decide)).trans h)

private theorem average_simple {n : ℕ} {Q π D : F[X]} (A r : F[X])
    (hQ : Q.Monic) (hπ : π.Monic) (hs : π.Separable) (hD : IsCoprime π D)
    (hQπ : IsCoprime Q π) (hodd : (2 : F) ≠ 0)
    (hlen : Q.natDegree+3*π.natDegree ≤ n) :
    avg (fun U : SourceBox n Q r => ind (Simple π (wronskian D (U.val.val+A)))) =
      (((Fintype.card F : ℚ)^π.natDegree)⁻¹ - ((Fintype.card F : ℚ)^(2*π.natDegree))⁻¹) := by
  simp_rw [ind_simple]
  rw [avg_sub, univariate_jet A r hQ hπ hs hD hQπ hodd (by decide) hlen,
    univariate_jet A r hQ hπ hs hD hQπ hodd (by decide) hlen, one_mul]

private theorem average_simple_pair {n : ℕ} {Q π θ D : F[X]} (A r : F[X])
    (hQ : Q.Monic) (hπ : π.Monic) (hθ : θ.Monic) (hsπ : π.Separable) (hsθ : θ.Separable)
    (hDπ : IsCoprime π D) (hDθ : IsCoprime θ D)
    (hQπ : IsCoprime Q π) (hQθ : IsCoprime Q θ) (hp : IsCoprime π θ)
    (hodd : (2 : F) ≠ 0) (hlen : Q.natDegree+3*π.natDegree+3*θ.natDegree ≤ n) :
    avg (fun U : SourceBox n Q r => ind (Simple π (wronskian D (U.val.val+A))) *
      ind (Simple θ (wronskian D (U.val.val+A)))) =
      (((Fintype.card F : ℚ)^π.natDegree)⁻¹ - ((Fintype.card F : ℚ)^(2*π.natDegree))⁻¹) *
      (((Fintype.card F : ℚ)^θ.natDegree)⁻¹ - ((Fintype.card F : ℚ)^(2*θ.natDegree))⁻¹) := by
  have hc (e f : ℕ) (he : e ≤ 2) (hf : f ≤ 2) := bivariate_jet (e := e) (f := f)
    A r hQ hπ hθ hsπ hsθ hDπ hDθ hQπ hQθ hp hodd he hf hlen
  simp_rw [ind_simple, sub_mul, mul_sub, avg_sub, ind_mul_ind]
  rw [hc 1 1 (by decide) (by decide), hc 1 2 (by decide) (by decide),
    hc 2 1 (by decide) (by decide), hc 2 2 (by decide) (by decide)]
  simp only [one_mul]

/-- Failure probability for the genuine two-copy double-empty source
conditioned on the designated short residue. We only spend two prime
cubes at once, not the product of the whole prime set. -/
theorem proportion_no_unshared_simple_prime_le (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {n U₀ : ℕ} {D Q b₁ b₂ G : F[X]} (r : F[X]) (S : Finset F[X])
    (hQ : Q.Monic) (hodd : (2 : F) ≠ 0)
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ π.natDegree ≤ U₀ ∧
      ¬π ∣ Q*D*((b₂-b₁)^p*wronskian D G))
    (hlen : Q.natDegree+6*U₀ ≤ n) (hμ : 0 < simpleMass S) :
    (Nat.card {U : SourceBox n Q r // ¬∃ π ∈ S,
      π ∣ critical p D b₁ G U.val.val ∧ ¬π^2 ∣ critical p D b₁ G U.val.val ∧
        ¬π ∣ critical p D b₂ G U.val.val} : ℚ) /
      (Nat.card (SourceBox n Q r) : ℚ) ≤ (simpleMass S)⁻¹ := by
  let P (π : F[X]) (U : SourceBox n Q r) := Simple π (critical p D b₁ G U.val.val)
  let w (π : F[X]) := ((Fintype.card F : ℚ)^π.natDegree)⁻¹ -
    ((Fintype.card F : ℚ)^(2*π.natDegree))⁻¹
  have hΩ' : Nat.card (SourceBox n Q r) = (Fintype.card F)^(n-Q.natDegree) :=
    card_sourceBox hQ (by omega) r
  have hΩ : (Fintype.card (SourceBox n Q r) : ℚ) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card, hΩ', Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have helig (π : F[X]) (hπ : π ∈ S) :
      IsCoprime π D ∧ IsCoprime Q π ∧ ¬π ∣ (b₂-b₁)^p*wronskian D G := by
    have hp := (hS π hπ).2.1
    have hd := (hS π hπ).2.2.2
    exact ⟨hp.coprime_iff_not_dvd.mpr
        (fun h => hd ((h.trans (dvd_mul_left _ Q)).trans (dvd_mul_right _ _))),
      (hp.coprime_iff_not_dvd.mpr
        (fun h => hd ((h.trans (dvd_mul_right _ D)).trans (dvd_mul_right _ _)))).symm,
      fun h => hd (h.trans (dvd_mul_left _ _))⟩
  have havg (π : F[X]) (hπ : π ∈ S) : avg (fun U => ind (P π U)) = w π := by
    obtain ⟨hm, hi, hd, _⟩ := hS π hπ
    exact average_simple _ r hQ hm (PerfectField.separable_of_irreducible hi)
      (helig π hπ).1 (helig π hπ).2.1 hodd (by omega)
  have hpair (π : F[X]) (hπ : π ∈ S) (θ : F[X]) (hθ : θ ∈ S) (hne : π ≠ θ) :
      avg (fun U => ind (P π U)*ind (P θ U)) = w π*w θ := by
    obtain ⟨hmπ, hiπ, hdπ, _⟩ := hS π hπ
    obtain ⟨hmθ, hiθ, hdθ, _⟩ := hS θ hθ
    exact average_simple_pair _ r hQ hmπ hmθ (PerfectField.separable_of_irreducible hiπ)
      (PerfectField.separable_of_irreducible hiθ) (helig π hπ).1 (helig θ hθ).1
      (helig π hπ).2.1 (helig θ hθ).2.1
      (GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles hmπ hiπ hmθ hiθ hne)
      hodd (by omega)
  have hprob := pairwise_chebyshev hΩ S P w havg hpair hμ
  rw [avg_ind] at hprob
  have he (U : SourceBox n Q r) :
      (¬∃ π ∈ S, P π U) ↔ ¬∃ π ∈ S, π ∣ critical p D b₁ G U.val.val ∧
        ¬π^2 ∣ critical p D b₁ G U.val.val ∧ ¬π ∣ critical p D b₂ G U.val.val := by
    apply not_congr
    constructor
    · rintro ⟨π, hπ, hi₁, hi₂⟩
      exact ⟨π, hπ, hi₁, hi₂, unshared_of_off_difference p (helig π hπ).2.2 hi₁⟩
    · rintro ⟨π, hπ, hi₁, hi₂, _⟩
      exact ⟨π, hπ, hi₁, hi₂⟩
  rwa [Nat.card_congr (Equiv.subtypeEquivRight he)] at hprob


omit [Fintype F] in
/-- At most degree(B)/L distinct monic prime factors of B can have
degree at least L. This handles anchors and the fixed double-empty
difference without assuming they are squarefree. -/
theorem excluded_prime_count_mul_lower_degree_le (S : Finset F[X]) {B : F[X]}
    (hB : B ≠ 0) {L : ℕ} (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ L ≤ π.natDegree) :
    (S.filter fun π => π ∣ B).card * L ≤ B.natDegree := by
  let T := S.filter fun π => π ∣ B
  have ht (π : F[X]) (hi : π ∈ T) := hS π (Finset.mem_filter.mp hi).1
  have hdvd : (∏ π ∈ T, π) ∣ B := Finset.prod_dvd_of_coprime
    (fun π hπ θ hθ h => GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
      (ht π hπ).1 (ht π hπ).2.1 (ht θ hθ).1 (ht θ hθ).2.1 h)
    (fun π hπ => (Finset.mem_filter.mp hπ).2)
  calc
    _ = ∑ _ ∈ T, L := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ π ∈ T, π.natDegree := Finset.sum_le_sum fun π hπ => (ht π hπ).2.2
    _ = (∏ π ∈ T, π).natDegree :=
      (natDegree_prod_of_monic T id (fun π hπ => (ht π hπ).1)).symm
    _ ≤ _ := natDegree_le_of_dvd hdvd hB

/-- Off a fixed nonzero divisor, the loss in the simple-prime
expectation is at most degree(B) q^{-L}/L. -/
theorem simpleMass_off_divisor_ge (S : Finset F[X]) {B : F[X]} (hB : B ≠ 0) {L : ℕ}
    (hL : 0 < L) (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ L ≤ π.natDegree) :
    simpleMass S - (B.natDegree : ℚ)/(L : ℚ) * ((Fintype.card F : ℚ)^L)⁻¹ ≤
      simpleMass (S.filter fun π => ¬π ∣ B) := by
  let q : ℚ := Fintype.card F
  let w (π : F[X]) := (q^π.natDegree)⁻¹-(q^(2*π.natDegree))⁻¹
  let T := S.filter fun π => π ∣ B
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq₀ : 0 < q := by linarith
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hc : (T.card : ℚ) ≤ (B.natDegree : ℚ)/(L : ℚ) := by
    apply (le_div_iff₀ hL').mpr
    exact_mod_cast excluded_prime_count_mul_lower_degree_le S hB hS
  have hw (π : F[X]) (hπ : π ∈ T) : w π ≤ (q^L)⁻¹ :=
    (sub_le_self _ (inv_nonneg.mpr (pow_nonneg hq₀.le _))).trans
      ((inv_le_inv₀ (pow_pos hq₀ _) (pow_pos hq₀ _)).mpr
        (pow_le_pow_right₀ hq.le (hS π (Finset.mem_filter.mp hπ).1).2.2))
  have ht : (∑ π ∈ T, w π) ≤ (B.natDegree : ℚ)/(L : ℚ)*(q^L)⁻¹ := calc
    _ ≤ ∑ _ ∈ T, (q^L)⁻¹ := Finset.sum_le_sum hw
    _ = (T.card : ℚ)*(q^L)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  have he := Finset.sum_filter_add_sum_filter_not S (fun π => π ∣ B) w
  change (∑ π ∈ T, w π) + simpleMass (S.filter fun π => ¬π ∣ B) = simpleMass S at he
  change simpleMass S - (B.natDegree : ℚ)/(L : ℚ)*(q^L)⁻¹ ≤ _
  linarith

omit [Fintype F] in
/-- The fixed excluded divisor consists of the anchor, the denominator,
and the fixed critical-numerator difference. -/
theorem off_divisor_natDegree_le (p : ℕ) (Q D b₁ b₂ G : F[X]) :
    (Q*D*((b₂-b₁)^p*wronskian D G)).natDegree ≤
      Q.natDegree+2*D.natDegree+p*max b₁.natDegree b₂.natDegree+G.natDegree := by
  have hW : (wronskian D G).natDegree ≤ D.natDegree+G.natDegree := by
    rw [OddTwin.CartierWronskian.wronskian]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le_of_le le_rfl ((natDegree_derivative_le _).trans (Nat.sub_le _ _))
    · exact natDegree_mul_le_of_le ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) le_rfl
  have hB := natDegree_mul_le_of_le (natDegree_mul_le (p := Q) (q := D))
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le p
      ((natDegree_sub_le b₂ b₁).trans (by rw [max_comm]))) hW)
  omega

omit [Fintype F] in
/-- The fixed excluded divisor is nonzero under the literal genericity
conditions used for the double-empty source. -/
theorem off_divisor_ne_zero (p : ℕ) {Q D b₁ b₂ G : F[X]} (hQ : Q.Monic)
    (hD : Irreducible D) (hs : D.Separable) (hDG : IsCoprime D G) (hb : b₂ ≠ b₁) :
    Q*D*((b₂-b₁)^p*wronskian D G) ≠ 0 :=
  mul_ne_zero (mul_ne_zero hQ.ne_zero hD.ne_zero)
    (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hb)) (wronskian_ne_zero_of_irreducible hD hs hDG))


/-- All monic irreducibles of the prescribed degree. -/
def primesAtDegree (a : ℕ) : Finset F[X] :=
  ((Finset.univ : Finset (M F a)).filter (fun π => Irreducible π.val)).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Exact membership in the finite prime polynomial family. -/
theorem mem_primesAtDegree_iff {a : ℕ} {π : F[X]} :
    π ∈ primesAtDegree a ↔ π.Monic ∧ π.natDegree = a ∧ Irreducible π := by
  rw [primesAtDegree, Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.property.1, p.property.2, (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨hm, hd, hi⟩
    exact ⟨⟨π, hm, hd⟩, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

private theorem geom_sum_nat_le_pow {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (∑ i ∈ range m, q^i) ≤ q^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc
      _ ≤ q^m+q^m := Nat.add_le_add_right ih _
      _ = q^m*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hq

/-- Elementary, uniform lower prime count for degrees at least three:
at least half of the degree of T^(q^a)−T is contributed by the
degree-a primes. All smaller factors have degree at most a/2. -/
theorem prime_count_ge_half_power {a : ℕ} (ha : 3 ≤ a) :
    (Fintype.card F)^a ≤ 2*((primesAtDegree (F := F) a).card*a) := by
  classical
  let q := Fintype.card F
  let f : F[X] := Polynomial.X^(q^a)-Polynomial.X
  let T := GlobalDerivativeJets.primeFactorSet f
  let R := T.filter (fun π : F[X] => ¬π.natDegree = a)
  have hq : 1 < q := Fintype.one_lt_card
  have hqa : 1 < q^a := Nat.one_lt_pow (by omega) hq
  have hmonic : f.Monic := monic_X_pow_sub (by
    rw [degree_X]
    exact_mod_cast hqa)
  have hfdeg : f.natDegree = q^a := natDegree_X_pow_sub_X hqa
  have hqc : (q^a : F) = 0 := by
    have hz : (q : F) = 0 := by dsimp [q]; exact Nat.cast_card_eq_zero F
    rw [hz, zero_pow (by omega)]
  have hsep : f.Separable := by
    rw [separable_def]
    convert isCoprime_one_right.neg_right (R := F[X]) using 1
    dsimp only [f]
    rw [derivative_sub, derivative_X_pow, derivative_X, Nat.cast_pow, hqc, C_0, zero_mul, zero_sub]
  have ht (π : F[X]) (hp : π ∈ T) := (GlobalDerivativeJets.mem_primeFactorSet_iff hmonic.ne_zero).mp hp
  have hdiv (π : F[X]) (hp : π ∈ T) : π.natDegree ∣ a := by
    have hw := (ht π hp).2.1.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (n := a)
    apply hw
    simpa only [Nat.card_eq_fintype_card, q, f] using (ht π hp).2.2
  have he : T.filter (fun π => π.natDegree = a) = primesAtDegree (F := F) a := by
    ext π
    rw [Finset.mem_filter, GlobalDerivativeJets.mem_primeFactorSet_iff hmonic.ne_zero,
      mem_primesAtDegree_iff]
    refine ⟨fun h => ⟨h.1.1,h.2,h.1.2.1⟩, ?_⟩
    rintro ⟨hm, hd, hi⟩
    have hd' : π.natDegree ∣ a := hd ▸ dvd_refl a
    have hf : π ∣ f := by
      have := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := a)).mp hd'
      simpa only [f, q, Nat.card_eq_fintype_card] using this
    exact ⟨⟨hm,hi,hf⟩,hd⟩
  have hnR (π : F[X]) (hp : π ∈ R) : π.natDegree < a/2+1 := by
    obtain ⟨ht', hneq⟩ := Finset.mem_filter.mp hp
    obtain ⟨m, hm⟩ := hdiv π ht'
    have hm' : 2 ≤ m := by
      by_contra! hh
      have hm'' : m=0 ∨ m=1 := by omega
      rcases hm'' with rfl | rfl
      · simp only [mul_zero] at hm
        omega
      · exact hneq (by simpa only [mul_one] using hm.symm)
    have hsmall := Nat.mul_le_mul_left π.natDegree hm'
    omega
  have hR : (∑ π ∈ R, π.natDegree) ≤ ∑ i ∈ range (a/2+1), q^i := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun π hp => Finset.mem_range.mpr (hnR π hp))
      (fun π => π.natDegree)]
    apply Finset.sum_le_sum
    intro i hi
    let K := R.filter fun π => π.natDegree = i
    change (∑ π ∈ K, π.natDegree) ≤ q^i
    have hK (π : F[X]) (hp : π ∈ K) : π ∈ P F i := by
      obtain ⟨hR', hd⟩ := Finset.mem_filter.mp hp
      have hπ := ht π (Finset.mem_filter.mp hR').1
      exact ⟨⟨hπ.1,hd⟩,hπ.2.1⟩
    have hsum : (∑ π ∈ K, π.natDegree) = K.card*i := by
      rw [Finset.sum_congr rfl (fun π hp => (hK π hp).1.2), Finset.sum_const,
        nsmul_eq_mul, Nat.cast_id]
    rw [hsum]
    by_cases hz : i = 0
    · simp [hz]
    · exact MinimalPrimeStrip.prime_family_card_mul_degree_le i (Nat.pos_of_ne_zero hz) K hK
  have htotal := (GlobalDerivativeJets.sum_degree_primeFactorSet hmonic hsep.squarefree).trans hfdeg
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun π => π.natDegree=a) natDegree
  rw [he] at hsplit
  change _ + (∑ π ∈ R, π.natDegree) = (∑ π ∈ T, π.natDegree) at hsplit
  have htop : (∑ π ∈ primesAtDegree (F := F) a, π.natDegree) =
      (primesAtDegree (F := F) a).card*a := by
    rw [Finset.sum_congr rfl (fun π hp => (mem_primesAtDegree_iff.mp hp).2.1),
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [htop, htotal] at hsplit
  have ht' : (∑ π ∈ R, π.natDegree) ≤ q^(a-1) :=
    hR.trans ((geom_sum_nat_le_pow hq (a/2+1)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hdbl : 2*q^(a-1) ≤ q^a := by
    conv_rhs => rw [show a=(a-1)+1 by omega, pow_succ]
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ hq
  change q^a ≤ _
  omega

/-- The complete degree band of monic prime polynomials. -/
def primeBand (L U : ℕ) : Finset F[X] :=
  (Ico L (U+1)).biUnion (primesAtDegree (F := F))

theorem mem_primeBand_iff {L U : ℕ} {π : F[X]} :
    π ∈ primeBand (F := F) L U ↔ π.Monic ∧ Irreducible π ∧ L ≤ π.natDegree ∧ π.natDegree ≤ U := by
  rw [primeBand, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨hm,hd,hi⟩ := mem_primesAtDegree_iff.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ha
    exact ⟨hm,hi,by omega,by omega⟩
  · rintro ⟨hm,hi,hl,hu⟩
    exact ⟨π.natDegree, Finset.mem_Ico.mpr ⟨hl,by omega⟩,
      mem_primesAtDegree_iff.mpr ⟨hm,rfl,hi⟩⟩

/-- The mean number of simple factors grows at least as one fourth
of the finite harmonic sum over the full degree band. -/
theorem simpleMass_primeBand_ge_harmonic {L U : ℕ} (hL : 3 ≤ L) :
    (∑ a ∈ Ico L (U+1), (1 : ℚ)/(4*(a : ℚ))) ≤ simpleMass (primeBand (F := F) L U) := by
  let q : ℚ := Fintype.card F
  let w (π : F[X]) := (q^π.natDegree)⁻¹-(q^(2*π.natDegree))⁻¹
  change _ ≤ ∑ π ∈ (Ico L (U+1)).biUnion (primesAtDegree (F := F)), w π
  have hd : ((Ico L (U+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (primesAtDegree (F := F)) := by
    intro a _ b _ h
    exact Finset.disjoint_left.mpr (fun π ha hb => h ((mem_primesAtDegree_iff.mp ha).2.1.symm.trans
      (mem_primesAtDegree_iff.mp hb).2.1))
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_le_sum
  intro a ha
  have haa : 3 ≤ a := hL.trans (Finset.mem_Ico.mp ha).1
  have hqnat : 1 < Fintype.card F := Fintype.one_lt_card
  have hq : 1 < q := by dsimp [q]; exact_mod_cast hqnat
  have hq₂ : (2 : ℚ) ≤ q := by dsimp [q]; exact_mod_cast hqnat
  have hq₀ : 0 < q := by linarith
  have hp : 0 < q^a := pow_pos hq₀ _
  have hi : (q^a)⁻¹ ≤ (1 : ℚ)/2 := by
    rw [one_div]
    exact (inv_le_inv₀ hp (by norm_num)).mpr
      (hq₂.trans (by simpa only [pow_one] using pow_le_pow_right₀ hq.le (show 1 ≤ a by omega)))
  have hcard : q^a ≤ 2*((primesAtDegree (F := F) a).card : ℚ)*(a : ℚ) := by
    have h := prime_count_ge_half_power (F := F) haa
    dsimp [q]
    rw [← mul_assoc] at h
    exact_mod_cast h
  have ha₀ : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hweight (π : F[X]) (hπ : π ∈ primesAtDegree (F := F) a) :
      (q^a)⁻¹/2 ≤ w π := by
    dsimp only [w]
    rw [(mem_primesAtDegree_iff.mp hπ).2.1, show 2*a=a+a by omega, pow_add, mul_inv]
    have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)
    linarith
  calc
    _ ≤ ((primesAtDegree (F := F) a).card : ℚ) * ((q^a)⁻¹/2) := by
      rw [← mul_div_assoc, ← div_eq_mul_inv]
      calc
        _ = ((1 : ℚ)/(2*(a : ℚ)))/2 := by rw [div_div]; congr 1; ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact (div_le_div_iff₀ (by positivity) hp).mpr (by linarith)
    _ = ∑ _π ∈ primesAtDegree (F := F) a, (q^a)⁻¹/2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hweight

/-- The explicit surviving mean, with the loss charged only for prime
factors of the fixed divisor. This input can be used in Chebyshev's
bound without assuming prime-polynomial asymptotics. -/
theorem eligible_primeBand_simpleMass_ge {L U : ℕ} (hL : 3 ≤ L)
    {B : F[X]} (hB : B ≠ 0) :
    (∑ a ∈ Ico L (U+1), (1 : ℚ)/(4*(a : ℚ))) -
      (B.natDegree : ℚ)/(L : ℚ)*((Fintype.card F : ℚ)^L)⁻¹ ≤
      simpleMass ((primeBand (F := F) L U).filter fun π => ¬π ∣ B) :=
  (sub_le_sub_right (simpleMass_primeBand_ge_harmonic (F := F) (U := U) hL) _).trans
    (simpleMass_off_divisor_ge _ hB (show 0<L by omega) fun _ h =>
      ⟨(mem_primeBand_iff.mp h).1, (mem_primeBand_iff.mp h).2.1, (mem_primeBand_iff.mp h).2.2.1⟩)


/-- Explicit surviving lower mean after charging the fixed excluded
divisor. -/
def bandMassLower (L U : ℕ) (B : F[X]) : ℚ :=
  (∑ a ∈ Ico L (U+1), (1 : ℚ)/(4*(a : ℚ))) -
    (B.natDegree : ℚ)/(L : ℚ)*((Fintype.card F : ℚ)^L)⁻¹

/-- Chebyshev failure bound for the complete degree band in the literal
double-empty source. No unshared-prime hypothesis is assumed: the
fixed-divisor exclusion and the prime count are already paid for in
the displayed lower mean. -/
theorem proportion_no_unshared_simple_prime_in_band_le (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {n L U₀ : ℕ} {D Q b₁ b₂ G : F[X]} (r : F[X])
    (hQ : Q.Monic) (hodd : (2 : F) ≠ 0) (hL : 3 ≤ L) (hlen : Q.natDegree+6*U₀ ≤ n)
    (hB : Q*D*((b₂-b₁)^p*wronskian D G) ≠ 0)
    (hμ : 0 < bandMassLower L U₀ (Q*D*((b₂-b₁)^p*wronskian D G))) :
    (Nat.card {U : SourceBox n Q r // ¬∃ π ∈ primeBand L U₀,
      π ∣ critical p D b₁ G U.val.val ∧ ¬π^2 ∣ critical p D b₁ G U.val.val ∧
        ¬π ∣ critical p D b₂ G U.val.val} : ℚ) /
      (Nat.card (SourceBox n Q r) : ℚ) ≤
        (bandMassLower L U₀ (Q*D*((b₂-b₁)^p*wronskian D G)))⁻¹ := by
  let B := Q*D*((b₂-b₁)^p*wronskian D G)
  let S := (primeBand (F := F) L U₀).filter fun π => ¬π ∣ B
  let μ := bandMassLower L U₀ B
  have hμ' : μ ≤ simpleMass S := eligible_primeBand_simpleMass_ge hL hB
  have hpos : 0 < simpleMass S := hμ.trans_le hμ'
  have hs (π : F[X]) (hπ : π ∈ S) :
      π.Monic ∧ Irreducible π ∧ π.natDegree ≤ U₀ ∧ ¬π ∣ B := by
    obtain ⟨hb, hnot⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hm, hi, _, hu⟩ := mem_primeBand_iff.mp hb
    exact ⟨hm,hi,hu,hnot⟩
  have hprob := proportion_no_unshared_simple_prime_le p r S hQ hodd hs hlen hpos
  let P (U : SourceBox n Q r) (π : F[X]) :=
    π ∣ critical p D b₁ G U.val.val ∧ ¬π^2 ∣ critical p D b₁ G U.val.val ∧
      ¬π ∣ critical p D b₂ G U.val.val
  let e : {U : SourceBox n Q r // ¬∃ π ∈ primeBand L U₀, P U π} →
      {U : SourceBox n Q r // ¬∃ π ∈ S, P U π} :=
    fun U => ⟨U.val, fun ⟨π, hπ, hP⟩ => U.property ⟨π, (Finset.mem_filter.mp hπ).1, hP⟩⟩
  have hei : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun t : {U : SourceBox n Q r // ¬∃ π ∈ S, P U π} => t.val) h
  have hc := Nat.card_le_card_of_injective e hei
  calc
    _ ≤ (Nat.card {U : SourceBox n Q r // ¬∃ π ∈ S, P U π} : ℚ) /
        (Nat.card (SourceBox n Q r) : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ (simpleMass S)⁻¹ := hprob
    _ ≤ _ := (inv_le_inv₀ hpos hμ).mpr hμ'

/-- If the explicit surviving lower mean exceeds one, there is a literal
anchored U with a simple, unshared critical prime in the prescribed
band. -/
theorem exists_unshared_simple_prime_in_band (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {n L U₀ : ℕ} {D Q b₁ b₂ G : F[X]} (r : F[X])
    (hQ : Q.Monic) (hodd : (2 : F) ≠ 0) (hL : 3 ≤ L) (hlen : Q.natDegree+6*U₀ ≤ n)
    (hB : Q*D*((b₂-b₁)^p*wronskian D G) ≠ 0)
    (hμ : 1 < bandMassLower L U₀ (Q*D*((b₂-b₁)^p*wronskian D G))) :
    ∃ U : SourceBox n Q r, ∃ π ∈ primeBand L U₀,
      π ∣ critical p D b₁ G U.val.val ∧ ¬π^2 ∣ critical p D b₁ G U.val.val ∧
        ¬π ∣ critical p D b₂ G U.val.val := by
  by_contra h
  have he := Equiv.subtypeUnivEquiv (not_exists.mp h)
  have hprob := proportion_no_unshared_simple_prime_in_band_le p r hQ hodd hL hlen hB (by linarith)
  have hden : (Nat.card (SourceBox n Q r) : ℚ) ≠ 0 := by
    rw [card_sourceBox hQ (by omega), Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [Nat.card_congr he, div_self hden] at hprob
  exact (not_lt_of_ge hprob) (inv_lt_one_of_one_lt₀ hμ)

private theorem harmonic_quarter_dyad {m : ℕ} (hm : 0 < m) :
    (1 : ℚ)/8 ≤ ∑ a ∈ Ico m (m*2), (1 : ℚ)/(4*(a : ℚ)) := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  calc
    _ = ∑ _ ∈ Ico m (m*2), (1 : ℚ)/(8*(m : ℚ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show m*2-m=m by omega]
      field_simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' := (Finset.mem_Ico.mp ha).2.le
      have hcast : (a : ℚ) ≤ m*2 := by exact_mod_cast ha'
      have hpos : 0 < (a : ℚ) := by exact_mod_cast (hm.trans_le (Finset.mem_Ico.mp ha).1)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

omit [Fintype F] in
/-- Each available doubling interval contributes at least one eighth
to the harmonic lower mean before fixed-divisor loss. This makes the
ratio of the endpoints an explicit adjustable parameter. -/
theorem dyadic_blocks_le_harmonic {L U k : ℕ} (hL : 0 < L) (hk : L*2^k ≤ U+1) :
    (k : ℚ)/8 ≤ ∑ a ∈ Ico L (U+1), (1 : ℚ)/(4*(a : ℚ)) := by
  have hstart (j : ℕ) : L ≤ L*2^j := by
    simpa only [mul_one] using Nat.mul_le_mul_left L (Nat.one_le_pow j 2 (by decide))
  have hstep (j : ℕ) : L*2^j ≤ L*2^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    omega
  have hsum (j : ℕ) : (j : ℚ)/8 ≤ ∑ a ∈ Ico L (L*2^j), (1 : ℚ)/(4*(a : ℚ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Finset.sum_Ico_consecutive (fun a : ℕ => (1 : ℚ)/(4*(a : ℚ)))
        (hstart j) (hstep j)]
      have hb := harmonic_quarter_dyad (Nat.mul_pos hL (Nat.pow_pos (by decide : 0 < 2)) :
        0 < L*2^j)
      rw [show L*2^(j+1)=L*2^j*2 by rw [pow_succ, mul_assoc]]
      push_cast
      linarith
  exact (hsum k).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico le_rfl hk) (fun _ _ _ => by positivity))

end ActualInput

end OddTwin.DoubleEmptyUnsharedPrime
