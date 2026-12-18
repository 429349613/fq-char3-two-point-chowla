module

public import OddTwin.Certs.SchurWeylBridge
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card

/-!
# Mixed derivative of the two-block trace

A multiplicity contributes one additional exponent on the exterior letters.
Splitting the differentiated exponent into two nonnegative parts for each
letter proves the mixed-derivative coefficient by stars and bars.
-/

public section
open Function Equiv
open MvPolynomial

namespace OddTwin.Certs.SchurWeyl

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The additional diagonal exponent from the exterior block. -/
def exteriorExponent (s : Finset A) (a : A) : ℕ :=
  if a ∈ s then 1 else 0

theorem sum_exteriorExponent (s : Finset A) :
    ∑ a, exteriorExponent s a = s.card := by
  simp [exteriorExponent]

/-- The natural number obtained by mixing all one-variable derivatives of
the exterior–symmetric weight sum and evaluating at the all-ones point. -/
@[expose] def mixedWeightNumber (A : Type*) [Fintype A] [DecidableEq A] (d k : ℕ) : ℕ :=
  ∑ s : ExteriorIndex A d, ∑ m : WeakContent A k, ∏ a, (m.val a + exteriorExponent s.val a)

/-- A choice of cut position in each positive exponent of a weight. -/
abbrev SplitWeight (s : Finset A) (k : ℕ) :=
  Σ m : WeakContent A k, ∀ a : A, Fin (m.val a + exteriorExponent s a)

omit [DecidableEq A] in
private theorem sum_nat_one : ∑ _ : A, (1 : ℕ) = Fintype.card A := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

private def splitWeightToContent (s : Finset A) (k : ℕ) (u : SplitWeight s k) :
    WeakContent (A ⊕ A) (k + s.card - Fintype.card A) := by
  let x (a : A) := (u.2 a).val
  let y (a : A) := u.1.val a + exteriorExponent s a - 1 - x a
  refine ⟨Sum.elim x y, ?_⟩
  have ha (a : A) : x a + y a + 1 = u.1.val a + exteriorExponent s a := by
    dsimp only [x, y]
    have h := (u.2 a).isLt
    omega
  have hsum := congrArg (fun f : A → ℕ => ∑ a, f a) (funext ha)
  change (∑ a, (x a + y a + 1)) = (∑ a, (u.1.val a + exteriorExponent s a)) at hsum
  simp only [Finset.sum_add_distrib, sum_nat_one, u.1.property, sum_exteriorExponent] at hsum
  rw [Fintype.sum_sum_type]
  change (∑ a, x a) + (∑ a, y a) = _
  omega

private theorem splitWeightToContent_injective (s : Finset A) (k : ℕ) :
    Injective (splitWeightToContent s k) := by
  rintro ⟨u, x⟩ ⟨v, y⟩ h
  have h₁ (a : A) : (x a).val = (y a).val :=
    congrFun (congrArg Subtype.val h) (Sum.inl a)
  have h₂ (a : A) : u.val a + exteriorExponent s a - 1 - (x a).val =
      v.val a + exteriorExponent s a - 1 - (y a).val :=
    congrFun (congrArg Subtype.val h) (Sum.inr a)
  have huv : u = v := by
    apply Subtype.ext
    funext a
    have hx := (x a).isLt
    have hy := (y a).isLt
    have hx' := h₁ a
    have hy' := h₂ a
    omega
  subst v
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact funext fun a => Fin.ext (h₁ a)

private theorem splitWeightToContent_surjective (s : Finset A) (k : ℕ)
    (hsize : Fintype.card A ≤ k + s.card) :
    Surjective (splitWeightToContent s k) := by
  intro z
  let x (a : A) := z.val (Sum.inl a)
  let y (a : A) := z.val (Sum.inr a)
  let m (a : A) := x a + y a + (1 - exteriorExponent s a)
  have haux (a : A) : m a + exteriorExponent s a = x a + y a + 1 := by
    simp only [m, exteriorExponent]
    split_ifs <;> omega
  have hz := z.property
  rw [Fintype.sum_sum_type] at hz
  change (∑ a, x a) + (∑ a, y a) = _ at hz
  have hm : ∑ a, m a = k := by
    have hs := congrArg (fun f : A → ℕ => ∑ a, f a) (funext haux)
    change (∑ a, (m a + exteriorExponent s a)) = (∑ a, (x a + y a + 1)) at hs
    simp only [Finset.sum_add_distrib, sum_exteriorExponent, sum_nat_one] at hs
    omega
  let u : WeakContent A k := ⟨m, hm⟩
  let r (a : A) : Fin (u.val a + exteriorExponent s a) :=
    ⟨x a, by change x a < m a + exteriorExponent s a; rw [haux]; omega⟩
  refine ⟨⟨u, r⟩, Subtype.ext (funext fun a => ?_)⟩
  cases a with
  | inl a => rfl
  | inr a =>
      change m a + exteriorExponent s a - 1 - x a = y a
      rw [haux]
      omega

/-- The stars-and-bars bijection: split each differentiated exponent into
two parts. There are two letters per original letter, and the total new
degree is (k+|s|-|A|). -/
def splitWeightEquiv (s : Finset A) (k : ℕ) (hsize : Fintype.card A ≤ k + s.card) :
    SplitWeight s k ≃ WeakContent (A ⊕ A) (k + s.card - Fintype.card A) :=
  Equiv.ofBijective (splitWeightToContent s k)
    ⟨splitWeightToContent_injective s k, splitWeightToContent_surjective s k hsize⟩

/-- The differentiated trace coefficient of the finite tensor model.
This is the closed (C_2) coefficient with (|A| = m-1) and (d+k=n). -/
theorem mixedWeightNumber_eq_choose (d k : ℕ) (hA : 0 < Fintype.card A)
    (hsize : Fintype.card A ≤ d + k) :
    mixedWeightNumber A d k = Nat.choose (Fintype.card A) d *
      Nat.choose (d + k + Fintype.card A - 1) (2 * Fintype.card A - 1) := by
  classical
  have single (s : ExteriorIndex A d) :
      (∑ m : WeakContent A k, ∏ a, (m.val a + exteriorExponent s.val a)) =
        Nat.choose (d + k + Fintype.card A - 1) (2 * Fintype.card A - 1) := by
    calc
      _ = Fintype.card (SplitWeight s.val k) := by
        rw [Fintype.card_sigma]
        simp [Fintype.card_pi]
      _ = Fintype.card (WeakContent (A ⊕ A) (k + s.val.card - Fintype.card A)) :=
        Fintype.card_congr (splitWeightEquiv s.val k (by rw [s.property, Nat.add_comm]; exact hsize))
      _ = Fintype.card (Sym (A ⊕ A) (k + s.val.card - Fintype.card A)) :=
        Fintype.card_congr (Sym.equivNatSumOfFintype _ _).symm
      _ = _ := by
        rw [Sym.card_sym_eq_choose, Fintype.card_sum, s.property]
        rw [show Fintype.card A + Fintype.card A + (k + d - Fintype.card A) - 1 =
            d + k + Fintype.card A - 1 by omega]
        exact Nat.choose_symm_of_eq_add (by omega)
  simp [mixedWeightNumber, single]

section PolynomialTrace

open scoped TensorProduct

/-- The formal exponents of one term in the product of the diagonal
characters of the alternating and symmetric blocks. -/
def weightExponent {d k : ℕ} (s : ExteriorIndex A d) (m : WeakContent A k) : A →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => m.val a + exteriorExponent s.val a)

theorem weightExponent_apply {d k : ℕ} (s : ExteriorIndex A d) (m : WeakContent A k) (a : A) :
    weightExponent s m a = m.val a + exteriorExponent s.val a := by rfl

/-- The finite-degree diagonal character, as a polynomial over the
naturals with nonnegative integral coefficients. -/
def diagonalWeightPolynomial (A : Type*) [Fintype A] [DecidableEq A] (d k : ℕ) :
    MvPolynomial A ℕ :=
  ∑ s : ExteriorIndex A d, ∑ m : WeakContent A k, monomial (weightExponent s m) 1

/-- Iterate partial derivatives in the indicated order. -/
def iteratedPartial : List A → Module.End ℕ (MvPolynomial A ℕ)
  | [] => LinearMap.id
  | a :: xs => (iteratedPartial xs).comp (pderiv a).toLinearMap

omit [Fintype A] [DecidableEq A] in
private theorem eval_iteratedPartial_monomial (xs : List A) (hxs : xs.Nodup)
    (exponent : A →₀ ℕ) (b : ℕ) :
    eval (fun _ => 1) (iteratedPartial xs (monomial exponent b)) =
      b * (xs.map (fun a => exponent a)).prod := by
  induction xs generalizing exponent b with
  | nil => simp [iteratedPartial, eval_monomial]
  | cons a xs ih =>
      have hx := List.nodup_cons.mp hxs
      change eval (fun _ => 1) (iteratedPartial xs (pderiv a (monomial exponent b))) = _
      rw [pderiv_monomial, ih hx.2, List.map_cons, List.prod_cons, mul_assoc]
      congr 1
      congr 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro i hi
      have hia : i ≠ a := fun h => hx.1 (h ▸ hi)
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hia, Nat.sub_zero]

/-- Differentiating the actual diagonal character polynomial once in
every coefficient and evaluating at all ones gives the exponent product
count. This is independent of the chosen ordering of the coordinates. -/
theorem mixed_partial_trace_eq_weight (xs : List A) (hn : xs.Nodup)
    (hcover : ∀ a : A, a ∈ xs) (d k : ℕ) :
    eval (fun _ => 1) (iteratedPartial xs (diagonalWeightPolynomial A d k)) =
      mixedWeightNumber A d k := by
  have hset : xs.toFinset = Finset.univ := by ext a; simp [hcover a]
  simp only [diagonalWeightPolynomial, mixedWeightNumber, map_sum,
    eval_iteratedPartial_monomial xs hn, one_mul]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro m _
  simp_rw [weightExponent_apply]
  rw [← List.prod_toFinset _ hn, hset]

variable {K : Type*} [Field K] [CharZero K] [LinearOrder A]

/-- Evaluating the polynomial at diagonal entries gives the trace of the
two-block tensor endomorphism proved in the finite permutation model. -/
theorem eval₂_diagonalWeightPolynomial (d k : ℕ) (lam : A → K) :
    eval₂Hom (Nat.castRingHom K) lam (diagonalWeightPolynomial A d k) =
      LinearMap.trace K
        (twistedWords (A := A) (signCharacter K (Fin d)) ⊗[K]
          twistedWords (A := A) (1 : Perm (Fin k) →* Kˣ))
        (TensorProduct.map (twistedDiagonal _ lam) (twistedDiagonal _ lam)) := by
  rw [twoBlock_tensor_trace]
  simp only [diagonalWeightPolynomial, map_sum, eval₂Hom_monomial, map_one, one_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finsupp.prod_fintype _ _ (fun a => pow_zero (lam a))]
  have hExp :
      (∏ a ∈ s.val, lam a) = ∏ a, lam a ^ exteriorExponent s.val a := by
    simp [exteriorExponent]
  rw [hExp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [weightExponent_apply, pow_add, mul_comm]

end PolynomialTrace

/-- The characteristic-zero tensor character's mixed derivative at ones
has precisely the closed coefficient in Lemma 5.1, with (m-1) letters.
This theorem concerns the proved tensor representation, before the
identification with Sawin's induced representation. -/
theorem mixed_partial_trace_C2 (m n d : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ n) :
    eval (fun _ => 1) (iteratedPartial (List.finRange (m - 1))
      (diagonalWeightPolynomial (Fin (m - 1)) d (n - d))) =
        Nat.choose (m - 1) d * Nat.choose (n + m - 2) (2 * m - 3) := by
  rw [mixed_partial_trace_eq_weight _ (List.nodup_finRange _) (fun a => List.mem_finRange a),
    mixedWeightNumber_eq_choose _ _ (by simp; omega) (by simp; omega), Fintype.card_fin]
  congr 2 <;> omega

end
end OddTwin.Certs.SchurWeyl
