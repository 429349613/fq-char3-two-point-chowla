module

public import Mathlib

/-!
# O41-to-O30 Pure Drinfeld Bridge & Elementary Horocycle Multiplicity Bound

Author: nap <249539153+CappuChira@users.noreply.github.com>

Self-contained Lean 4.36.0 module (imports only `Mathlib`) providing:

1. Verbatim frozen target propositions `OddspecCuspIncidenceStmt` (O41) and
   `Fqgl2ExactDoubleCuspKloostermanBoundStmt` (O30).
2. Unconditional formalization of Lemma 3.3 (`horocycle_multiplicity_bound`):
   for every finite field `F` (`q = Fintype.card F`), every monic `Q : F[X]` of
   degree `r`, every `k : ℕ`, and every prefix `l : Fin k → F`, the count of
   valid `(α, β, γ₀, δ, l')` with `Q ∣ γ₀`, `α δ - β γ₀ ∈ Fˣ`, and
   `y_{l'}^{-1} γ y_l ∈ GL₂(O_∞)` satisfies
   `horocycleCount F Q k l ≤ q ^ 5 * q ^ (k - r)`.
3. Pure single-point classical automorphic interface `ClassicalDrinfeldHeckeBound`
   (isolating Drinfeld 1983/1988 + Cowling–Haagerup–Howe 1988 +
   Moeglin–Waldspurger 1995, parameterized by horocycle multiplicity bounds
   `Mi, Mj`), together with `horocycle_implies_temperedHecke`.
4. Unconditional lossless DFT + Möbius un-sieving bridge
   `oddspecCuspIncidence_implies_doubleCuspKloosterman :
   OddspecCuspIncidenceStmt → Fqgl2ExactDoubleCuspKloostermanBoundStmt`.
5. Combined headline theorem
   `classicalDrinfeld_implies_O41_and_O30 :
   ClassicalDrinfeldHeckeBound →
     OddspecCuspIncidenceStmt ∧ Fqgl2ExactDoubleCuspKloostermanBoundStmt`.
-/

@[expose] public section

open scoped Classical BigOperators Polynomial ComplexConjugate

namespace OddTwin.Track4.O41ToO30PureDrinfeldBridge

set_option maxHeartbeats 1800000

section Definitions

variable {F : Type*} [Field F] [Fintype F]

noncomputable def mkV (k : ℕ) (c : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

noncomputable def mkM (k : ℕ) (c : Fin k → F) : Polynomial F :=
  Polynomial.X ^ k + mkV k c

noncomputable def dig (k : ℕ) (c a : Polynomial F) (t : Fin k) : F :=
  ((Polynomial.X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree - 1)

noncomputable def mkDigPoly (k : ℕ) (v : Fin k → F) : Polynomial F :=
  ∑ t : Fin k, Polynomial.C (v t) * Polynomial.X ^ (k - 1 - (t : ℕ))

noncomputable def T (Q H : Polynomial F) (d i j : ℕ) (f : (Fin j → F) → ℂ) (v : Fin i → F) : ℂ :=
  ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
    ∑ a : Fin d → F, ∑ e : Fin d → F,
      if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
      then f (dig j (mkM d c) (mkV d e)) else 0

noncomputable def resChar (ψ : AddChar F ℂ) (c A : Polynomial F) : ℂ :=
  ψ ((A %ₘ c).coeff (c.natDegree - 1))

noncomputable def modInv (x c : Polynomial F) : Polynomial F :=
  if h : IsCoprime x c then h.choose else 0

noncomputable def Kl (ψ : AddChar F ℂ) (c a b : Polynomial F) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
    (fun x => IsCoprime (mkV c.natDegree x) c),
    resChar ψ c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)

/-- Finite set of monic divisors of a polynomial `P` (exact for `P ≠ 0`). -/
noncomputable def monicDivisors (P : Polynomial F) : Finset (Polynomial F) :=
  (Finset.range (P.natDegree + 1)).biUnion fun k =>
    ((Finset.univ : Finset (Fin k → F)).image (mkM k)).filter (fun g => g ∣ P)

/-- Möbius function on polynomials over `F`. -/
noncomputable def muPoly (g : Polynomial F) : ℤ :=
  if g = 0 then 0
  else if (UniqueFactorizationMonoid.normalizedFactors g).Nodup then
    (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors g).card
  else 0

/-- Monic polynomials of degree `d` whose prime factors all divide `Q'`. -/
noncomputable def smoothSet (Q' : Polynomial F) (d : ℕ) : Finset (Fin d → F) :=
  (Finset.univ : Finset (Fin d → F)).filter fun c =>
    ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors (mkM d c), p ∣ Q'

/-- Unfiltered determinant-congruence sum over `c ∈ M_d` with `Q ∣ c`. -/
noncomputable def unfilteredU (ψ : AddChar F ℂ) (d : ℕ) (Q H m l : Polynomial F) : ℂ :=
  ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
    ∑ a : Fin d → F,
      ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
        (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
        resChar ψ (mkM d c) (l * mkV d a + m * mkV d e)

/-- Verbatim copy of the frozen proposition `DeskTargets.OddspecCuspIncidence`. -/
def OddspecCuspIncidenceStmt : Prop := by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let dig := fun (k : ℕ) (c a : Polynomial F) (t : Fin k) =>
        ((Polynomial.X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree-1)
      let T := fun (Q H : Polynomial F) (d i j : ℕ) (f : (Fin j → F) → ℂ) (v : Fin i → F) =>
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
          ∑ a : Fin d → F, ∑ e : Fin d → F,
            if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
            then f (dig j (mkM d c) (mkV d e)) else 0
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            let y := T (mkM r Q) H d i j f
            let mean := (∑ v, y v) / (q : ℂ)^i
            (∑ v, ‖y v - mean‖^2) ≤
              C * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) +
                ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
                  ∑ l : Fin j → F, ‖f l‖ ^ 2

/-- Verbatim copy of the frozen proposition `DeskTargets.Fqgl2ExactDoubleCuspKloostermanBound`. -/
def Fqgl2ExactDoubleCuspKloostermanBoundStmt : Prop := by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              ‖∑ l : Fin j → F,
                (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  Kl (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2) ≤
            C * q ^ (2 * ((d : ℝ) +
              (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
              ∑ l : Fin j → F, ‖f l‖ ^ 2

end Definitions

section BasicPoly

variable {F : Type*} [Field F] [Fintype F]
omit [Fintype F] in
lemma modByMonic_sub_eq_zero_iff {c A : Polynomial F} (hc : c.Monic) :
    A %ₘ c = 0 ↔ c ∣ A := by
  constructor
  · intro h
    refine ⟨A /ₘ c, ?_⟩
    have hd := (Polynomial.modByMonic_add_div A c).symm
    simpa [h] using hd
  · rintro ⟨q, rfl⟩
    have hq : (c * q) %ₘ c = 0 := by
      have h1 := Polynomial.modByMonic_add_div (c * q) c
      have hlt : ((c * q) %ₘ c).degree < c.degree := Polynomial.degree_modByMonic_lt (c * q) hc
      by_contra hne
      have hd : c ∣ (c * q) %ₘ c := ⟨q - (c * q) /ₘ c, by linear_combination h1⟩
      have hle := Polynomial.natDegree_le_of_dvd hd hne
      rw [Polynomial.degree_eq_natDegree hc.ne_zero,
        Polynomial.degree_eq_natDegree hne] at hlt
      exact absurd hle (not_le_of_gt (WithBot.coe_lt_coe.mp hlt))
    exact hq

omit [Fintype F] in
lemma dvd_iff_modEq {c A B : Polynomial F} (hc : c.Monic) :
    c ∣ A - B ↔ A %ₘ c = B %ₘ c := by
  rw [← modByMonic_sub_eq_zero_iff hc, Polynomial.sub_modByMonic, sub_eq_zero]

omit [Fintype F] in
lemma modByMonic_idem {c A : Polynomial F} (hc : c.Monic) :
    (A %ₘ c) %ₘ c = A %ₘ c :=
  (Polynomial.modByMonic_eq_self_iff hc).mpr (Polynomial.degree_modByMonic_lt A hc)

omit [Fintype F] in
lemma modByMonic_eq_of_lt_of_dvd_sub {c A r : Polynomial F} (hc : c.Monic)
    (hlt : r.degree < c.degree) (hd : c ∣ A - r) : A %ₘ c = r := by
  have h1 := (dvd_iff_modEq hc).mp hd
  rwa [(Polynomial.modByMonic_eq_self_iff hc).mpr hlt] at h1

omit [Fintype F] in
lemma dvd_self_sub_modByMonic {c A : Polynomial F} (hc : c.Monic) :
    c ∣ A - A %ₘ c := by
  rw [dvd_iff_modEq hc, modByMonic_idem hc]

omit [Fintype F] in
lemma mul_divByMonic_eq_of_dvd {c A : Polynomial F} (hc : c.Monic) (hd : c ∣ A) :
    c * (A /ₘ c) = A := by
  have h := Polynomial.modByMonic_add_div A c
  have h0 := (modByMonic_sub_eq_zero_iff hc).mpr hd
  simpa [h0] using h

omit [Fintype F] in
lemma mkV_coeff (k : ℕ) (c : Fin k → F) (n : ℕ) :
    (mkV k c).coeff n = if h : n < k then c ⟨n, h⟩ else 0 := by
  unfold mkV
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < k
  · rw [dite_eq_left hn, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro b _ hb
      have : n ≠ (b : ℕ) := fun he => hb (Fin.ext he.symm)
      simp [this]
    · simp
  · rw [dite_eq_right hn]
    apply Finset.sum_eq_zero
    intro b _
    have : n ≠ (b : ℕ) := by omega
    simp [this]

omit [Fintype F] in
lemma mkV_eq_zero_iff (k : ℕ) (c : Fin k → F) : mkV k c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext i
    have := congrArg (fun p : Polynomial F => p.coeff i) h
    simpa [mkV_coeff, i.isLt] using this
  · intro h
    subst h
    ext n
    simp [mkV_coeff]

omit [Fintype F] in
lemma mkV_injective (k : ℕ) : Function.Injective (mkV (F := F) k) := by
  intro a b h
  funext i
  have := congrArg (fun p : Polynomial F => p.coeff i) h
  simpa [mkV_coeff, i.isLt] using this

omit [Fintype F] in
lemma mkV_degree_lt (k : ℕ) (c : Fin k → F) : (mkV k c).degree < k := by
  unfold mkV
  suffices h : ∀ s : Finset (Fin k),
      (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (k : WithBot ℕ) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.degree_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)) ih)

omit [Fintype F] in
lemma mkV_natDegree_lt_of_pos {k : ℕ} (hk : 1 ≤ k) (c : Fin k → F) :
    (mkV k c).natDegree < k := by
  by_cases h0 : mkV k c = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
    exact mkV_degree_lt k c

omit [Fintype F] in
lemma mkV_zero_dim (c : Fin 0 → F) : mkV 0 c = 0 := by
  simp [mkV]

omit [Fintype F] in
lemma mkV_of_degree_lt {k : ℕ} {P : Polynomial F} (hP : P.degree < k) :
    mkV k (fun i => P.coeff i) = P := by
  ext n
  rw [mkV_coeff]
  by_cases hn : n < k
  · simp [hn]
  · rw [dite_eq_right hn]
    have hle : (k : WithBot ℕ) ≤ (n : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)
    exact (Polynomial.coeff_eq_zero_of_degree_lt (hP.trans_le hle)).symm

omit [Fintype F] in
lemma mkV_surj_deg_lt {k : ℕ} {P : Polynomial F} (hP : P.degree < k) :
    ∃ c : Fin k → F, mkV k c = P :=
  ⟨fun i => P.coeff i, mkV_of_degree_lt hP⟩

omit [Fintype F] in
lemma mkV_of_modByMonic {k : ℕ} {P c : Polynomial F} (hc : c.Monic) (hdeg : c.natDegree = k) :
    mkV k (fun i => (P %ₘ c).coeff i) = P %ₘ c := by
  apply mkV_of_degree_lt
  rw [← hdeg, ← Polynomial.degree_eq_natDegree hc.ne_zero]
  exact Polynomial.degree_modByMonic_lt P hc

omit [Fintype F] in
lemma mkV_eq_of_modByMonic {k : ℕ} {P c : Polynomial F} (hc : c.Monic) (hdeg : c.natDegree = k) :
    ∃ u : Fin k → F, P %ₘ c = mkV k u :=
  ⟨fun i => (P %ₘ c).coeff i, (mkV_of_modByMonic hc hdeg).symm⟩

omit [Fintype F] in
lemma mkV_add (k : ℕ) (a b : Fin k → F) : mkV k (a + b) = mkV k a + mkV k b := by
  ext n; simp [mkV_coeff]; split_ifs <;> simp

omit [Fintype F] in
lemma mkV_sub (k : ℕ) (a b : Fin k → F) : mkV k (a - b) = mkV k a - mkV k b := by
  ext n; simp [mkV_coeff]; split_ifs <;> simp

omit [Fintype F] in
lemma mkV_neg (k : ℕ) (a : Fin k → F) : mkV k (-a) = -mkV k a := by
  ext n; simp [mkV_coeff]; split_ifs <;> simp

omit [Fintype F] in
lemma mkV_zero (k : ℕ) : mkV (F := F) k 0 = 0 := (mkV_eq_zero_iff k 0).mpr rfl

omit [Fintype F] in
lemma mkM_monic (k : ℕ) (c : Fin k → F) : (mkM k c).Monic := by
  unfold mkM
  exact Polynomial.monic_X_pow_add (mkV_degree_lt k c)

omit [Fintype F] in
lemma mkM_natDegree (k : ℕ) (c : Fin k → F) : (mkM k c).natDegree = k := by
  unfold mkM
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using mkV_degree_lt k c

omit [Fintype F] in
lemma mkM_ne_zero (k : ℕ) (c : Fin k → F) : mkM k c ≠ 0 := (mkM_monic k c).ne_zero

omit [Fintype F] in
lemma mkM_zero_dim (c : Fin 0 → F) : mkM 0 c = 1 := by
  simp [mkM, mkV]

omit [Fintype F] in
lemma mkM_injective (k : ℕ) : Function.Injective (mkM (F := F) k) := by
  intro a b h
  exact mkV_injective k (add_left_cancel h)

omit [Fintype F] in
lemma mkM_of_monic {k : ℕ} {P : Polynomial F} (hP : P.Monic) (hd : P.natDegree = k) :
    mkM k (fun i => P.coeff i) = P := by
  ext n
  unfold mkM
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, mkV_coeff]
  by_cases hlt : n < k
  · have hne : n ≠ k := by omega
    simp [hlt, hne]
  · by_cases heq : n = k
    · subst heq
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte, add_zero]
      rw [← hd, Polynomial.coeff_natDegree, hP.leadingCoeff]
    · have hgt : P.natDegree < n := by omega
      simp [hlt, heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

omit [Fintype F] in
lemma mkM_surj {k : ℕ} {P : Polynomial F} (hP : P.Monic) (hd : P.natDegree = k) :
    ∃ c : Fin k → F, mkM k c = P :=
  ⟨fun i => P.coeff i, mkM_of_monic hP hd⟩

lemma mem_monicDivisors {P g : Polynomial F} (hP : P ≠ 0) :
    g ∈ monicDivisors P ↔ g.Monic ∧ g ∣ P := by
  unfold monicDivisors
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, _, ⟨c, rfl⟩, hdvd⟩
    exact ⟨mkM_monic k c, hdvd⟩
  · rintro ⟨hg, hdvd⟩
    exact ⟨g.natDegree, Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hdvd hP),
      mkM_surj hg rfl, hdvd⟩

lemma one_mem_monicDivisors {P : Polynomial F} (hP : P ≠ 0) :
    (1 : Polynomial F) ∈ monicDivisors P :=
  (mem_monicDivisors hP).mpr ⟨Polynomial.monic_one, one_dvd P⟩

lemma monicDivisors_subset_of_dvd {P Q : Polynomial F} (hQ : Q ≠ 0) (hdvd : P ∣ Q) :
    monicDivisors P ⊆ monicDivisors Q := by
  have hP : P ≠ 0 := ne_zero_of_dvd_ne_zero hQ hdvd
  intro g hg
  rw [mem_monicDivisors hP] at hg
  rw [mem_monicDivisors hQ]
  exact ⟨hg.1, hg.2.trans hdvd⟩

lemma monicDivisors_card_pos {P : Polynomial F} (hP : P ≠ 0) :
    0 < (monicDivisors P).card :=
  Finset.card_pos.mpr ⟨1, one_mem_monicDivisors hP⟩

omit [Fintype F] in
lemma divByMonic_monic {c g : Polynomial F} (hc : c.Monic) (hg : g.Monic) (hd : g ∣ c) :
    (c /ₘ g).Monic := by
  have hm := mul_divByMonic_eq_of_dvd hg hd
  have hne : c /ₘ g ≠ 0 := by intro h0; simp [h0] at hm; exact hc.ne_zero hm.symm
  have hlc : (c /ₘ g).leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hm
    rw [Polynomial.leadingCoeff_mul, hg.leadingCoeff, one_mul, hc.leadingCoeff] at this
    exact this
  exact hlc

omit [Fintype F] in
lemma divByMonic_natDegree_eq {c g : Polynomial F} (hc : c.Monic) (hg : g.Monic) (hd : g ∣ c) :
    (c /ₘ g).natDegree = c.natDegree - g.natDegree := by
  have hm := mul_divByMonic_eq_of_dvd hg hd
  have hne : c /ₘ g ≠ 0 := by intro h0; simp [h0] at hm; exact hc.ne_zero hm.symm
  have hdeg := congrArg Polynomial.natDegree hm
  rw [Polynomial.natDegree_mul hg.ne_zero hne] at hdeg
  omega

omit [Fintype F] in
lemma divByMonic_degree_lt_of_dvd {i : ℕ} {g P : Polynomial F} (hg : g.Monic)
    (hP : P.degree < i) (hd : g ∣ P) : (P /ₘ g).degree < (i - g.natDegree : ℕ) := by
  by_cases hq0 : P /ₘ g = 0
  · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · have hm := mul_divByMonic_eq_of_dvd hg hd
    have hP0 : P ≠ 0 := by rw [← hm]; exact mul_ne_zero hg.ne_zero hq0
    have hdeg := congrArg Polynomial.natDegree hm
    rw [Polynomial.natDegree_mul hg.ne_zero hq0] at hdeg
    have hPlt : P.natDegree < i := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hP0]; exact hP
    rw [Polynomial.degree_eq_natDegree hq0]
    exact_mod_cast (show (P /ₘ g).natDegree < i - g.natDegree by omega)

lemma card_V_div_le {i : ℕ} {g : Polynomial F} (hg : g.Monic) :
    ((Finset.univ : Finset (Fin i → F)).filter (fun m => g ∣ mkV i m)).card ≤
      (Fintype.card F) ^ (i - g.natDegree) := by
  by_cases hi : i ≤ g.natDegree
  · have hsub : i - g.natDegree = 0 := by omega
    rw [hsub, pow_zero]
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hd : g ∣ mkV i a - mkV i b := dvd_sub ha hb
    have hzero : mkV i a - mkV i b = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hd hne
      have hpos : 1 ≤ i := by
        by_contra hz
        have hi0 : i = 0 := by omega
        subst hi0
        exact hne (by simp [mkV_zero_dim])
      rw [← mkV_sub] at hle
      have hlt := mkV_natDegree_lt_of_pos hpos (a - b)
      omega
    exact mkV_injective i (sub_eq_zero.mp hzero)
  · push Not at hi
    let k := i - g.natDegree
    let f : (Fin i → F) → (Fin k → F) := fun m t => (mkV i m /ₘ g).coeff t
    have hinj : Set.InjOn f ↑((Finset.univ : Finset (Fin i → F)).filter (fun m => g ∣ mkV i m)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hqa : mkV k (f a) = mkV i a /ₘ g :=
        mkV_of_degree_lt (divByMonic_degree_lt_of_dvd hg (mkV_degree_lt i a) ha)
      have hqb : mkV k (f b) = mkV i b /ₘ g :=
        mkV_of_degree_lt (divByMonic_degree_lt_of_dvd hg (mkV_degree_lt i b) hb)
      have hqeq : mkV i a /ₘ g = mkV i b /ₘ g := by rw [← hqa, ← hqb, hab]
      exact mkV_injective i (by
        rw [← mul_divByMonic_eq_of_dvd hg ha, ← mul_divByMonic_eq_of_dvd hg hb, hqeq])
    calc ((Finset.univ : Finset (Fin i → F)).filter (fun m => g ∣ mkV i m)).card
        ≤ (Finset.univ : Finset (Fin k → F)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      _ = (Fintype.card F) ^ k := by simp

lemma card_V_div_nz_eq_zero {i : ℕ} {g : Polynomial F} (hg : i ≤ g.natDegree) :
    ((Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0 ∧ g ∣ mkV i m)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ ⟨hne, hdvd⟩
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  have hi_pos : 1 ≤ i := by
    by_contra hz
    have hi0 : i = 0 := by omega
    subst hi0
    exact hne (mkV_zero_dim m)
  have hlt := mkV_natDegree_lt_of_pos hi_pos m
  omega

lemma card_V_fiber_le {i : ℕ} {g u : Polynomial F} (hg : g.Monic) :
    ((Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m %ₘ g = u)).card ≤
      (Fintype.card F) ^ (i - g.natDegree) := by
  by_cases hempty : ((Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m %ₘ g = u)).Nonempty
  · obtain ⟨m0, hm0⟩ := hempty
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm0
    have hinj : ((Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m %ₘ g = u)).card ≤
        ((Finset.univ : Finset (Fin i → F)).filter (fun m => g ∣ mkV i m)).card := by
      refine Finset.card_le_card_of_injOn (fun m => m - m0) ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        rw [mkV_sub, dvd_iff_modEq hg, hm, hm0]
      · intro a _ b _ hab
        exact sub_left_injective hab
    exact hinj.trans (card_V_div_le hg)
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty]

lemma card_V_div_eq {i : ℕ} {g : Polynomial F} (hg : g.Monic) (hi : g.natDegree ≤ i) :
    ((Finset.univ : Finset (Fin i → F)).filter (fun m => g ∣ mkV i m)).card =
      (Fintype.card F) ^ (i - g.natDegree) := by
  apply le_antisymm (card_V_div_le hg)
  let k := i - g.natDegree
  let emb : (Fin k → F) → (Fin i → F) := fun q t => (g * mkV k q).coeff t
  have hdeg : ∀ q : Fin k → F, (g * mkV k q).degree < i := by
    intro q
    by_cases h0 : g * mkV k q = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe i
    · have hq0 : mkV k q ≠ 0 := right_ne_zero_of_mul h0
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hg.ne_zero hq0]
      have hk1 : 1 ≤ k := by
        by_contra hz
        have hk0 : k = 0 := by omega
        have hz_mk : mkV k q = 0 := by
          unfold mkV; apply Finset.sum_eq_zero; intro t _; exact absurd t.isLt (by omega)
        exact hq0 hz_mk
      have := mkV_natDegree_lt_of_pos hk1 q
      exact_mod_cast (show g.natDegree + (mkV k q).natDegree < i by omega)
  calc (Fintype.card F) ^ k = (Finset.univ : Finset (Fin k → F)).card := by simp
    _ ≤ ((Finset.univ : Finset (Fin i → F)).filter (fun m => g ∣ mkV i m)).card := by
        refine Finset.card_le_card_of_injOn emb ?_ ?_
        · intro q _
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [mkV_of_degree_lt (hdeg q)]
          exact dvd_mul_right g _
        · intro q₁ _ q₂ _ heq
          have hm : g * mkV k q₁ = g * mkV k q₂ := by
            rw [← mkV_of_degree_lt (hdeg q₁), ← mkV_of_degree_lt (hdeg q₂)]
            exact congrArg (mkV i) heq
          exact mkV_injective k (mul_left_cancel₀ hg.ne_zero hm)


lemma mkDigPoly_coeff (k : ℕ) (v : Fin k → F) (t : ℕ) :
    (mkDigPoly k v).coeff t = if h : t < k then v ⟨k - 1 - t, by omega⟩ else 0 := by
  unfold mkDigPoly
  change Polynomial.lcoeff F t (∑ s : Fin k, Polynomial.C (v s) * Polynomial.X ^ (k - 1 - (s : ℕ))) = _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases ht : t < k
  · rw [dif_pos ht]
    rw [Finset.sum_eq_single ⟨k - 1 - t, by omega⟩]
    · dsimp only
      rw [if_pos (by omega : t = k - 1 - (k - 1 - t)), mul_one]
    · intro b _ hb
      have : t ≠ k - 1 - (b : ℕ) := by
        intro h; apply hb; apply Fin.ext; dsimp at h ⊢; omega
      simp [this]
    · simp
  · rw [dif_neg ht]
    apply Finset.sum_eq_zero
    intro b _
    have : t ≠ k - 1 - (b : ℕ) := by omega
    simp [this]

omit [Fintype F] in
lemma mkDigPoly_zero (v : Fin 0 → F) : mkDigPoly 0 v = 0 := by
  simp [mkDigPoly]

lemma mkDigPoly_degree_lt (k : ℕ) (v : Fin k → F) :
    (mkDigPoly k v).degree < (k : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [mkDigPoly_coeff, dif_neg (not_lt.mpr hm)]

lemma mkDigPoly_sub (k : ℕ) (v₁ v₂ : Fin k → F) :
    mkDigPoly k v₁ - mkDigPoly k v₂ = mkDigPoly k (v₁ - v₂) := by
  ext t
  rw [Polynomial.coeff_sub, mkDigPoly_coeff, mkDigPoly_coeff, mkDigPoly_coeff]
  split_ifs <;> simp

lemma mkDigPoly_eq_of_degree_le_zero_and_last {k : ℕ} (hk : 1 ≤ k)
    {v₁ v₂ : Fin k → F}
    (hdeg : (mkDigPoly k v₁ - mkDigPoly k v₂).degree ≤ (0 : WithBot ℕ))
    (hlast : v₁ ⟨k - 1, by omega⟩ = v₂ ⟨k - 1, by omega⟩) :
    v₁ = v₂ := by
  funext t
  by_cases ht : (t : ℕ) = k - 1
  · have : t = ⟨k - 1, by omega⟩ := Fin.ext ht
    rw [this]; exact hlast
  · have hm_pos : 0 < k - 1 - (t : ℕ) := by omega
    have hlt : k - 1 - (t : ℕ) < k := by omega
    have hcoeff : (mkDigPoly k v₁ - mkDigPoly k v₂).coeff (k - 1 - (t : ℕ)) = 0 := by
      rw [mkDigPoly_sub] at hdeg ⊢
      by_cases h0 : mkDigPoly k (v₁ - v₂) = 0
      · simp [h0]
      · have hnd : (mkDigPoly k (v₁ - v₂)).natDegree = 0 := by
          have : ((mkDigPoly k (v₁ - v₂)).natDegree : WithBot ℕ) ≤ 0 := by
            rwa [← Polynomial.degree_eq_natDegree h0]
          have : (mkDigPoly k (v₁ - v₂)).natDegree ≤ 0 := WithBot.coe_le_coe.mp this
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Polynomial.coeff_sub, mkDigPoly_coeff, mkDigPoly_coeff, dif_pos hlt, dif_pos hlt] at hcoeff
    have hidx : (⟨k - 1 - (k - 1 - (t : ℕ)), by omega⟩ : Fin k) = t := by
      apply Fin.ext; dsimp; omega
    rw [hidx] at hcoeff
    exact sub_eq_zero.mp hcoeff

end BasicPoly

section HorocycleMultiplicity

variable {F : Type*} [Field F] [Fintype F]

/-- Polynomial incarnation of the Bruhat–Tits horocycle intersection condition
`γ ∈ Γ₀(Q)` (`Q ∣ γ₀`, `det γ ∈ Fˣ`) and `y_{l'}^{-1} γ y_l ∈ GL₂(O_∞)`,
where `y_l = [[T^{-k}, -l], [0, 1]]` and `l = mkDigPoly k l / X^k`. -/
def HorocyclePred (Q : Polynomial F) (k : ℕ) (l : Fin k → F)
    (x : Polynomial F × Polynomial F × Polynomial F × Polynomial F × (Fin k → F)) : Prop :=
  let (α, β, γ₀, δ, l') := x
  Q ∣ γ₀ ∧
  (∃ lam : Fˣ, α * δ - β * γ₀ = Polynomial.C (lam : F)) ∧
  γ₀.degree ≤ (k : WithBot ℕ) ∧
  (Polynomial.X ^ k * δ - γ₀ * mkDigPoly k l).degree ≤ (k : WithBot ℕ) ∧
  (Polynomial.X ^ k * α + γ₀ * mkDigPoly k l').degree ≤ (k : WithBot ℕ) ∧
  (Polynomial.X ^ (2 * k) * β +
    Polynomial.X ^ k * (δ * mkDigPoly k l' - α * mkDigPoly k l) -
    γ₀ * mkDigPoly k l * mkDigPoly k l').degree ≤ (k : WithBot ℕ)

/-- Exact horocycle collision count `∑_{l'} #{γ ∈ Γ₀(Q) : y_{l'}^{-1} γ y_l ∈ GL₂(O_∞)}`. -/
noncomputable def horocycleCount (F : Type*) [Field F] [Fintype F]
    (Q : Polynomial F) (k : ℕ) (l : Fin k → F) : ℕ :=
  Nat.card { x : Polynomial F × Polynomial F × Polynomial F × Polynomial F × (Fin k → F) //
    HorocyclePred Q k l x }

omit [Fintype F] in
/-- Exact determinant identity connecting the `(1,1)`, `(2,2)`, and `(1,2)` entries
of `y_{l'}^{-1} γ y_l`. -/
lemma horocycle_det_identity (α β γ₀ δ L L' : Polynomial F) (k : ℕ) :
    γ₀ * (Polynomial.X ^ (2 * k) * β +
      Polynomial.X ^ k * (δ * L' - α * L) - γ₀ * L * L') =
    (Polynomial.X ^ k * α + γ₀ * L') * (Polynomial.X ^ k * δ - γ₀ * L) -
      Polynomial.X ^ (2 * k) * (α * δ - β * γ₀) := by
  rw [show 2 * k = k + k by omega, pow_add]
  ring

private lemma degree_le_of_X_pow_mul_degree_le {p : Polynomial F} {m n : ℕ}
    (h : (Polynomial.X ^ m * p).degree ≤ ((m + n : ℕ) : WithBot ℕ)) :
    p.degree ≤ (n : WithBot ℕ) := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.degree_mul, Polynomial.degree_X_pow,
      Polynomial.degree_eq_natDegree hp] at h
    have hnat : m + p.natDegree ≤ m + n := by exact_mod_cast h
    rw [Polynomial.degree_eq_natDegree hp]
    exact_mod_cast (show p.natDegree ≤ n by omega)

private lemma degree_lt_of_X_pow_mul_degree_lt {p : Polynomial F} {m n : ℕ}
    (h : (Polynomial.X ^ m * p).degree < ((m + n : ℕ) : WithBot ℕ)) :
    p.degree < (n : WithBot ℕ) := by
  by_cases hp : p = 0
  · rw [hp, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · rw [Polynomial.degree_mul, Polynomial.degree_X_pow,
      Polynomial.degree_eq_natDegree hp] at h
    have hnat : m + p.natDegree < m + n := by exact_mod_cast h
    rw [Polynomial.degree_eq_natDegree hp]
    exact_mod_cast (show p.natDegree < n by omega)

private lemma mul_degree_le_add {a b : Polynomial F} {m n : ℕ}
    (ha : a.degree ≤ (m : WithBot ℕ)) (hb : b.degree ≤ (n : WithBot ℕ)) :
    (a * b).degree ≤ ((m + n : ℕ) : WithBot ℕ) := by
  by_cases h0 : a = 0 ∨ b = 0
  · rcases h0 with rfl | rfl <;> simp
  · push_neg at h0
    rw [Polynomial.degree_eq_natDegree h0.1] at ha
    rw [Polynomial.degree_eq_natDegree h0.2] at hb
    have hna : a.natDegree ≤ m := WithBot.coe_le_coe.mp ha
    have hnb : b.natDegree ≤ n := WithBot.coe_le_coe.mp hb
    rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0.1,
      Polynomial.degree_eq_natDegree h0.2]
    exact_mod_cast (Nat.add_le_add hna hnb)

private lemma mul_degree_lt_add {a b : Polynomial F} {m n : ℕ}
    (ha : a.degree ≤ (m : WithBot ℕ)) (hb : b.degree < (n : WithBot ℕ)) :
    (a * b).degree < ((m + n : ℕ) : WithBot ℕ) := by
  by_cases h0 : a = 0 ∨ b = 0
  · rcases h0 with rfl | rfl <;> simp [WithBot.bot_lt_coe]
  · push_neg at h0
    rw [Polynomial.degree_eq_natDegree h0.1] at ha
    rw [Polynomial.degree_eq_natDegree h0.2] at hb
    have hna : a.natDegree ≤ m := WithBot.coe_le_coe.mp ha
    have hnb : b.natDegree < n := WithBot.coe_lt_coe.mp hb
    rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0.1,
      Polynomial.degree_eq_natDegree h0.2]
    exact_mod_cast (show a.natDegree + b.natDegree < m + n by omega)

private lemma coeff_mul_two_mul_of_natDegree_le {p q : Polynomial F} {k : ℕ}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p * q).coeff (k + k) = p.coeff k * q.coeff k := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hne
    have hi_le : i ≤ k + k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases h1 : k < i
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1)]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega : k < k + k - i))]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma eq_of_degree_le_zero_of_coeff_zero {p q : Polynomial F}
    (hp : p.degree ≤ (0 : WithBot ℕ)) (hq : q.degree ≤ (0 : WithBot ℕ))
    (hc : p.coeff 0 = q.coeff 0) : p = q := by
  have hd : ∀ r : Polynomial F, r.degree ≤ (0 : WithBot ℕ) → r = Polynomial.C (r.coeff 0) := by
    intro r hr
    by_cases h0 : r = 0
    · simp [h0]
    · have hnd : r.natDegree = 0 := by
        rw [Polynomial.degree_eq_natDegree h0] at hr
        have hle : r.natDegree ≤ 0 := by exact_mod_cast hr
        omega
      exact Polynomial.eq_C_of_natDegree_eq_zero hnd
  rw [hd p hp, hd q hq, hc]

/-- All four matrix entries of a valid horocycle element have degree `≤ k`. -/
lemma horocycle_entry_degree_bounds {Q : Polynomial F} {k : ℕ} {l : Fin k → F}
    {x : Polynomial F × Polynomial F × Polynomial F × Polynomial F × (Fin k → F)}
    (hx : HorocyclePred Q k l x) :
    let (α, β, γ₀, δ, _) := x
    α.degree < ((k + 1 : ℕ) : WithBot ℕ) ∧
    β.degree < ((k + 1 : ℕ) : WithBot ℕ) ∧
    γ₀.degree < ((k + 1 : ℕ) : WithBot ℕ) ∧
    δ.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  rcases x with ⟨α, β, γ₀, δ, l'⟩
  obtain ⟨_, _, hγ, hU, hV, hW⟩ := hx
  have hL : (mkDigPoly k l).degree ≤ (k : WithBot ℕ) := le_of_lt (mkDigPoly_degree_lt k l)
  have hL' : (mkDigPoly k l').degree ≤ (k : WithBot ℕ) := le_of_lt (mkDigPoly_degree_lt k l')
  have hto_lt : ∀ p : Polynomial F, p.degree ≤ (k : WithBot ℕ) →
      p.degree < ((k + 1 : ℕ) : WithBot ℕ) := fun p hp =>
    lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
  have hδ : δ.degree ≤ (k : WithBot ℕ) := by
    apply degree_le_of_X_pow_mul_degree_le (m := k) (n := k)
    have heq : Polynomial.X ^ k * δ =
        (Polynomial.X ^ k * δ - γ₀ * mkDigPoly k l) + γ₀ * mkDigPoly k l := by ring
    rw [heq]
    refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans hU (by exact_mod_cast (show k ≤ k + k by omega))
    · exact mul_degree_le_add hγ hL
  have hα : α.degree ≤ (k : WithBot ℕ) := by
    apply degree_le_of_X_pow_mul_degree_le (m := k) (n := k)
    have heq : Polynomial.X ^ k * α =
        (Polynomial.X ^ k * α + γ₀ * mkDigPoly k l') - γ₀ * mkDigPoly k l' := by ring
    rw [heq]
    refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans hV (by exact_mod_cast (show k ≤ k + k by omega))
    · exact mul_degree_le_add hγ hL'
  have hβ : β.degree ≤ (k : WithBot ℕ) := by
    apply degree_le_of_X_pow_mul_degree_le (m := 2 * k) (n := k)
    have heq : Polynomial.X ^ (2 * k) * β =
        (Polynomial.X ^ (2 * k) * β +
          Polynomial.X ^ k * (δ * mkDigPoly k l' - α * mkDigPoly k l) -
          γ₀ * mkDigPoly k l * mkDigPoly k l') -
        Polynomial.X ^ k * (δ * mkDigPoly k l' - α * mkDigPoly k l) +
        γ₀ * mkDigPoly k l * mkDigPoly k l' := by ring
    rw [heq]
    refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans hW (by exact_mod_cast (show k ≤ 2 * k + k by omega))
      · have hsub : (δ * mkDigPoly k l' - α * mkDigPoly k l).degree ≤ ((k + k : ℕ) : WithBot ℕ) :=
          le_trans (Polynomial.degree_sub_le _ _) (max_le (mul_degree_le_add hδ hL') (mul_degree_le_add hα hL))
        have hmul := mul_degree_le_add (a := Polynomial.X ^ k) (m := k) (by rw [Polynomial.degree_X_pow]) hsub
        simpa [show k + (k + k) = 2 * k + k by omega] using hmul
    · have h1 := mul_degree_le_add hγ hL
      have h2 := mul_degree_le_add h1 hL'
      simpa [show k + k + k = 2 * k + k by omega] using h2
  exact ⟨hto_lt α hα, hto_lt β hβ, hto_lt γ₀ hγ, hto_lt δ hδ⟩

/-- Exact unconditional elementary horocycle multiplicity bound (Lemma 3.3):
for every finite field `F`, every monic `Q : F[X]` of degree `r` (arbitrary
factorization, including prime powers and `Q = 1`), every `k : ℕ`, and every
prefix `l : Fin k → F`, `horocycleCount F Q k l ≤ q ^ 5 * q ^ (k - r)`. -/
theorem horocycle_multiplicity_bound (Q : Polynomial F) (hQm : Q.Monic)
    (k : ℕ) (l : Fin k → F) :
    horocycleCount F Q k l ≤
      (Fintype.card F) ^ 5 * (Fintype.card F) ^ (k - Q.natDegree) := by
  set q : ℕ := Fintype.card F
  set r : ℕ := Q.natDegree
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Finite ambient box covering all valid tuples.
  let box : Finset ((Fin (k + 1) → F) × (Fin (k + 1) → F) × (Fin (k + 1) → F) ×
      (Fin (k + 1) → F) × (Fin k → F)) := Finset.univ
  let embed : (Fin (k + 1) → F) × (Fin (k + 1) → F) × (Fin (k + 1) → F) ×
      (Fin (k + 1) → F) × (Fin k → F) →
      Polynomial F × Polynomial F × Polynomial F × Polynomial F × (Fin k → F) :=
    fun t => (mkV (k + 1) t.1, mkV (k + 1) t.2.1, mkV (k + 1) t.2.2.1, mkV (k + 1) t.2.2.2.1, t.2.2.2.2)
  let S := box.filter (fun t => HorocyclePred Q k l (embed t))
  have hembed_inj : Function.Injective embed := by
    intro a b h
    simp only [embed, Prod.mk.injEq] at h
    exact Prod.ext (mkV_injective _ h.1)
      (Prod.ext (mkV_injective _ h.2.1)
        (Prod.ext (mkV_injective _ h.2.2.1)
          (Prod.ext (mkV_injective _ h.2.2.2.1) h.2.2.2.2)))
  have hcard_eq : horocycleCount F Q k l ≤ S.card := by
    let toS : { x // HorocyclePred Q k l x } → S := fun ⟨⟨α, β, γ₀, δ, l'⟩, hx⟩ =>
      ⟨(fun t => α.coeff t, fun t => β.coeff t, fun t => γ₀.coeff t, fun t => δ.coeff t, l'), by
        obtain ⟨hα, hβ, hγ, hδ⟩ := horocycle_entry_degree_bounds hx
        simp only [S, box, Finset.mem_filter, Finset.mem_univ, true_and, embed]
        rwa [mkV_of_degree_lt hα, mkV_of_degree_lt hβ, mkV_of_degree_lt hγ, mkV_of_degree_lt hδ]⟩
    have htoS_inj : Function.Injective toS := by
      rintro ⟨⟨α₁, β₁, γ₁, δ₁, l₁⟩, h₁⟩ ⟨⟨α₂, β₂, γ₂, δ₂, l₂⟩, h₂⟩ heq
      obtain ⟨hα₁, hβ₁, hγ₁, hδ₁⟩ := horocycle_entry_degree_bounds h₁
      obtain ⟨hα₂, hβ₂, hγ₂, hδ₂⟩ := horocycle_entry_degree_bounds h₂
      have hval := congrArg (fun s : S => embed s.1) heq
      simp only [toS, embed] at hval
      rw [mkV_of_degree_lt hα₁, mkV_of_degree_lt hβ₁, mkV_of_degree_lt hγ₁, mkV_of_degree_lt hδ₁,
          mkV_of_degree_lt hα₂, mkV_of_degree_lt hβ₂, mkV_of_degree_lt hγ₂, mkV_of_degree_lt hδ₂] at hval
      exact Subtype.ext hval
    haveI : Finite { x // HorocyclePred Q k l x } := Finite.of_injective toS htoS_inj
    have hle := Nat.card_le_card_of_injective toS htoS_inj
    simpa [horocycleCount, Nat.card_eq_fintype_card] using hle
  refine hcard_eq.trans ?_
  -- Abbreviate entry accessors on `box`.
  let αOf := fun t : (Fin (k + 1) → F) × (Fin (k + 1) → F) × (Fin (k + 1) → F) ×
      (Fin (k + 1) → F) × (Fin k → F) => mkV (k + 1) t.1
  let βOf := fun t : (Fin (k + 1) → F) × (Fin (k + 1) → F) × (Fin (k + 1) → F) ×
      (Fin (k + 1) → F) × (Fin k → F) => mkV (k + 1) t.2.1
  let γOf := fun t : (Fin (k + 1) → F) × (Fin (k + 1) → F) × (Fin (k + 1) → F) ×
      (Fin (k + 1) → F) × (Fin k → F) => mkV (k + 1) t.2.2.1
  let δOf := fun t : (Fin (k + 1) → F) × (Fin (k + 1) → F) × (Fin (k + 1) → F) ×
      (Fin (k + 1) → F) × (Fin k → F) => mkV (k + 1) t.2.2.2.1
  let lOf := fun t : (Fin (k + 1) → F) × (Fin (k + 1) → F) × (Fin (k + 1) → F) ×
      (Fin (k + 1) → F) × (Fin k → F) => t.2.2.2.2
  -- Case k = 0: all four entries lie in F and l' is unique, so card ≤ q^4 ≤ q^5.
  by_cases hk0 : k = 0
  · subst hk0
    let φ0 := fun t => ((αOf t).coeff 0, (βOf t).coeff 0, (γOf t).coeff 0, (δOf t).coeff 0)
    have hcard0 : S.card ≤ q ^ 4 := by
      calc S.card ≤ (Finset.univ : Finset (F × F × F × F)).card := by
            refine Finset.card_le_card_of_injOn φ0 (fun _ _ => Finset.mem_univ _) ?_
            intro a ha b hb hab
            have hpa := (Finset.mem_filter.mp ha).2
            have hpb := (Finset.mem_filter.mp hb).2
            have hda := horocycle_entry_degree_bounds hpa
            have hdb := horocycle_entry_degree_bounds hpb
            have hle0 : ∀ p : Polynomial F, p.degree < ((0 + 1 : ℕ) : WithBot ℕ) → p.degree ≤ (0 : WithBot ℕ) := by
              intro p hp
              by_cases h0 : p = 0
              · simp [h0]
              · rw [Polynomial.degree_eq_natDegree h0] at hp ⊢
                have := WithBot.coe_lt_coe.mp hp
                exact WithBot.coe_le_coe.mpr (by omega)
            simp only [φ0, Prod.mk.injEq] at hab
            apply hembed_inj
            change (αOf a, βOf a, γOf a, δOf a, lOf a) = (αOf b, βOf b, γOf b, δOf b, lOf b)
            exact Prod.ext (eq_of_degree_le_zero_of_coeff_zero (hle0 _ hda.1) (hle0 _ hdb.1) hab.1)
              (Prod.ext (eq_of_degree_le_zero_of_coeff_zero (hle0 _ hda.2.1) (hle0 _ hdb.2.1) hab.2.1)
                (Prod.ext (eq_of_degree_le_zero_of_coeff_zero (hle0 _ hda.2.2.1) (hle0 _ hdb.2.2.1) hab.2.2.1)
                  (Prod.ext (eq_of_degree_le_zero_of_coeff_zero (hle0 _ hda.2.2.2) (hle0 _ hdb.2.2.2) hab.2.2.2)
                    (funext fun idx => idx.elim0))))
        _ = q ^ 4 := by simp [q, Fintype.card_prod]; ring
    calc S.card ≤ q ^ 4 := hcard0
      _ ≤ q ^ 5 * q ^ (0 - r) := by
          simp only [Nat.zero_sub, pow_zero, mul_one]
          exact Nat.pow_le_pow_right (by omega) (by norm_num)
  -- Case k ≥ 1.
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set L := mkDigPoly k l
  have hL_lt : L.degree < (k : WithBot ℕ) := mkDigPoly_degree_lt k l
  -- Split S into γ₀ = 0 and γ₀ ≠ 0.
  let S0 := S.filter (fun t => γOf t = 0)
  let Snz := S.filter (fun t => γOf t ≠ 0)
  have hS_split : S.card = S0.card + Snz.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun t => γOf t = 0)).symm
  -- Bound S0.card ≤ (q - 1)^2 * q ≤ q^3.
  have hS0_card : S0.card ≤ q ^ 3 := by
    let φ0 := fun t => ((αOf t).coeff 0, (δOf t).coeff 0, lOf t ⟨k - 1, by omega⟩)
    have hβ_zero : ∀ t ∈ S0, βOf t = 0 := by
      intro t ht
      have hpred := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      have hγ0 : γOf t = 0 := (Finset.mem_filter.mp ht).2
      obtain ⟨_, ⟨lam, hdet⟩, _, hU, hV, hW⟩ := hpred
      dsimp only [αOf, βOf, γOf, δOf, lOf] at hγ0 hdet hU hV hW
      rw [hγ0, mul_zero, sub_zero] at hdet
      rw [hγ0, zero_mul, sub_zero] at hU
      rw [hγ0, zero_mul, add_zero] at hV
      rw [hγ0, zero_mul, zero_mul, sub_zero] at hW
      have hα0 : (mkV (k + 1) t.1).degree ≤ (0 : WithBot ℕ) :=
        degree_le_of_X_pow_mul_degree_le (m := k) (n := 0) (by simpa using hV)
      have hδ0 : (mkV (k + 1) t.2.2.2.1).degree ≤ (0 : WithBot ℕ) :=
        degree_le_of_X_pow_mul_degree_le (m := k) (n := 0) (by simpa using hU)
      by_contra hβne
      have hterm_lt : (Polynomial.X ^ k *
          (mkV (k + 1) t.2.2.2.1 * mkDigPoly k t.2.2.2.2 - mkV (k + 1) t.1 * L)).degree <
          ((2 * k : ℕ) : WithBot ℕ) := by
        have hsub : (mkV (k + 1) t.2.2.2.1 * mkDigPoly k t.2.2.2.2 - mkV (k + 1) t.1 * L).degree <
            ((0 + k : ℕ) : WithBot ℕ) :=
          lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
            (max_lt (mul_degree_lt_add hδ0 (mkDigPoly_degree_lt k _))
                    (mul_degree_lt_add hα0 hL_lt))
        have hX := mul_degree_lt_add (a := (Polynomial.X : Polynomial F) ^ k) (m := k) (n := k)
          (by rw [Polynomial.degree_X_pow]) (by simpa using hsub)
        simpa [show k + k = 2 * k by omega] using hX
      have hbig : ((2 * k : ℕ) : WithBot ℕ) ≤
          (Polynomial.X ^ (2 * k) * mkV (k + 1) t.2.1).degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hβne]
        exact_mod_cast Nat.le_add_right (2 * k) _
      have hsum_deg : (Polynomial.X ^ (2 * k) * mkV (k + 1) t.2.1 +
          Polynomial.X ^ k * (mkV (k + 1) t.2.2.2.1 * mkDigPoly k t.2.2.2.2 - mkV (k + 1) t.1 * L)).degree =
          (Polynomial.X ^ (2 * k) * mkV (k + 1) t.2.1).degree :=
        Polynomial.degree_add_eq_left_of_degree_lt (lt_of_lt_of_le hterm_lt hbig)
      rw [hsum_deg] at hW
      have h2k_le : 2 * k ≤ k := by exact_mod_cast (le_trans hbig hW)
      omega
    calc S0.card ≤ (Finset.univ : Finset (F × F × F)).card := by
          refine Finset.card_le_card_of_injOn φ0 (fun _ _ => Finset.mem_univ _) ?_
          intro a ha b hb hab
          have hpa := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have hpb := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          have hγa : γOf a = 0 := (Finset.mem_filter.mp ha).2
          have hγb : γOf b = 0 := (Finset.mem_filter.mp hb).2
          have hβa : βOf a = 0 := hβ_zero a ha
          have hβb : βOf b = 0 := hβ_zero b hb
          obtain ⟨_, ⟨lama, hdeta⟩, _, hUa, hVa, hWa⟩ := hpa
          obtain ⟨_, ⟨lamb, hdetb⟩, _, hUb, hVb, hWb⟩ := hpb
          have hαa0 : (αOf a).degree ≤ (0 : WithBot ℕ) :=
            degree_le_of_X_pow_mul_degree_le (m := k) (n := 0) (by
              dsimp only [αOf, γOf] at hγa hVa ⊢; rw [hγa, zero_mul, add_zero] at hVa; simpa using hVa)
          have hαb0 : (αOf b).degree ≤ (0 : WithBot ℕ) :=
            degree_le_of_X_pow_mul_degree_le (m := k) (n := 0) (by
              dsimp only [αOf, γOf] at hγb hVb ⊢; rw [hγb, zero_mul, add_zero] at hVb; simpa using hVb)
          have hδa0 : (δOf a).degree ≤ (0 : WithBot ℕ) :=
            degree_le_of_X_pow_mul_degree_le (m := k) (n := 0) (by
              dsimp only [δOf, γOf] at hγa hUa ⊢; rw [hγa, zero_mul, sub_zero] at hUa; simpa using hUa)
          have hδb0 : (δOf b).degree ≤ (0 : WithBot ℕ) :=
            degree_le_of_X_pow_mul_degree_le (m := k) (n := 0) (by
              dsimp only [δOf, γOf] at hγb hUb ⊢; rw [hγb, zero_mul, sub_zero] at hUb; simpa using hUb)
          simp only [φ0, Prod.mk.injEq] at hab
          have hαeq : αOf a = αOf b := eq_of_degree_le_zero_of_coeff_zero hαa0 hαb0 hab.1
          have hδeq : δOf a = δOf b := eq_of_degree_le_zero_of_coeff_zero hδa0 hδb0 hab.2.1
          have hδne : δOf a ≠ 0 := by
            intro h0
            dsimp only [γOf, δOf] at hγa hdeta h0
            rw [hγa, mul_zero, sub_zero, h0, mul_zero] at hdeta
            exact Polynomial.C_ne_zero.mpr lama.ne_zero hdeta.symm
          have hWa0 : (δOf a * mkDigPoly k (lOf a) - αOf a * L).degree ≤ (0 : WithBot ℕ) :=
            degree_le_of_X_pow_mul_degree_le (m := k) (n := 0) (by
              dsimp only [αOf, βOf, γOf, δOf, lOf] at hγa hβa hWa ⊢
              rw [hγa, hβa, mul_zero, zero_add, zero_mul, zero_mul, sub_zero] at hWa
              simpa using hWa)
          have hWb0 : (δOf a * mkDigPoly k (lOf b) - αOf a * L).degree ≤ (0 : WithBot ℕ) :=
            degree_le_of_X_pow_mul_degree_le (m := k) (n := 0) (by
              dsimp only [αOf, βOf, γOf, δOf, lOf] at hγb hβb hWb hαeq hδeq ⊢
              rw [hγb, hβb, mul_zero, zero_add, zero_mul, zero_mul, sub_zero, ← hαeq, ← hδeq] at hWb
              simpa using hWb)
          have hdiff0 : (δOf a * (mkDigPoly k (lOf a) - mkDigPoly k (lOf b))).degree ≤ (0 : WithBot ℕ) := by
            have : δOf a * (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)) =
                (δOf a * mkDigPoly k (lOf a) - αOf a * L) -
                (δOf a * mkDigPoly k (lOf b) - αOf a * L) := by ring
            rw [this]
            exact le_trans (Polynomial.degree_sub_le _ _) (max_le hWa0 hWb0)
          have hLdiff0 : (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).degree ≤ (0 : WithBot ℕ) := by
            by_cases h0 : mkDigPoly k (lOf a) - mkDigPoly k (lOf b) = 0
            · simp [h0]
            · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hδne,
                Polynomial.degree_eq_natDegree h0] at hdiff0
              have hnat : (δOf a).natDegree + (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).natDegree ≤ 0 := by
                exact_mod_cast hdiff0
              rw [Polynomial.degree_eq_natDegree h0]
              exact_mod_cast (show (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).natDegree ≤ 0 by omega)
          have hleq : lOf a = lOf b := mkDigPoly_eq_of_degree_le_zero_and_last hk hLdiff0 hab.2.2
          apply hembed_inj
          change (αOf a, βOf a, γOf a, δOf a, lOf a) = (αOf b, βOf b, γOf b, δOf b, lOf b)
          exact Prod.ext hαeq (Prod.ext (hβa.trans hβb.symm) (Prod.ext (hγa.trans hγb.symm) (Prod.ext hδeq hleq)))
      _ = q ^ 3 := by simp [q, Fintype.card_prod]; ring
  -- If k < r then Snz is empty (since Q ∣ γ₀ and γ₀ ≠ 0 implies r ≤ deg γ₀ ≤ k).
  by_cases hkr : k < r
  · have hSnz_empty : Snz = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht hγne
      have hpred := (Finset.mem_filter.mp ht).2
      have hle1 : r ≤ (γOf t).natDegree := Polynomial.natDegree_le_of_dvd hpred.1 hγne
      have hle2 : (γOf t).natDegree ≤ k := by
        have := hpred.2.2.1; rw [Polynomial.degree_eq_natDegree hγne] at this
        exact WithBot.coe_le_coe.mp this
      omega
    rw [hS_split, hSnz_empty, Finset.card_empty, add_zero]
    calc S0.card ≤ q ^ 3 := hS0_card
      _ ≤ q ^ 5 * q ^ (k - r) := by
          rw [show k - r = 0 by omega, pow_zero, mul_one]
          exact Nat.pow_le_pow_right (by omega) (by norm_num)
  -- Case r ≤ k: bound Snz by partitioning over (γ₀, lam).
  push_neg at hkr
  let G : Finset (Fin (k + 1) → F) :=
    (Finset.univ : Finset (Fin (k + 1) → F)).filter
      (fun g => Q ∣ mkV (k + 1) g ∧ mkV (k + 1) g ≠ 0)
  have hG_card : G.card ≤ q ^ (k - r + 1) := by
    let quotMap : (Fin (k + 1) → F) → (Fin (k - r + 1) → F) :=
      fun g i => (mkV (k + 1) g /ₘ Q).coeff i
    have hinj : Set.InjOn quotMap G := by
      intro g₁ hg₁ g₂ hg₂ hqeq
      have hd₁ := (Finset.mem_filter.mp hg₁).2.1
      have hd₂ := (Finset.mem_filter.mp hg₂).2.1
      have hdeg_lt : ∀ g ∈ G, (mkV (k + 1) g /ₘ Q).degree < ((k - r + 1 : ℕ) : WithBot ℕ) := by
        intro g hg
        have hlt := divByMonic_degree_lt_of_dvd hQm (mkV_degree_lt (k + 1) g)
          (Finset.mem_filter.mp hg).2.1
        rw [show k + 1 - Q.natDegree = k - r + 1 by dsimp only [r]; omega] at hlt
        exact_mod_cast hlt
      have hqe : mkV (k + 1) g₁ /ₘ Q = mkV (k + 1) g₂ /ₘ Q := by
        rw [← mkV_of_degree_lt (hdeg_lt g₁ hg₁), ← mkV_of_degree_lt (hdeg_lt g₂ hg₂)]
        exact congrArg (mkV (k - r + 1)) hqeq
      exact mkV_injective _ (by
        rw [← mul_divByMonic_eq_of_dvd hQm hd₁, ← mul_divByMonic_eq_of_dvd hQm hd₂, hqe])
    calc G.card ≤ (Finset.univ : Finset (Fin (k - r + 1) → F)).card :=
          Finset.card_le_card_of_injOn quotMap (fun _ _ => Finset.mem_univ _) hinj
      _ = q ^ (k - r + 1) := by simp [q]
  -- Helper: for fixed (γ₀, lam) with γ₀ ≠ 0, valid tuples have card ≤ q^2.
  have hfiber_card : ∀ (g : Fin (k + 1) → F), g ∈ G → ∀ (lam : Fˣ),
      (Snz.filter (fun t => t.2.2.1 = g ∧ αOf t * δOf t - βOf t * γOf t = Polynomial.C (lam : F))).card ≤
        q * q := by
    intro g hg lam
    set γ₀ := mkV (k + 1) g
    have hγne : γ₀ ≠ 0 := (Finset.mem_filter.mp hg).2.2
    let Ft := Snz.filter (fun t => t.2.2.1 = g ∧ αOf t * δOf t - βOf t * γOf t = Polynomial.C (lam : F))
    -- Shared uniqueness lemmas for fixed (γ₀, lam).
    have hδ_eq_of_coeff0 : ∀ a b, a ∈ Ft → b ∈ Ft → (δOf a).coeff 0 = (δOf b).coeff 0 → δOf a = δOf b := by
      intro a b ha hb hc0
      have hpa := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
      have hpb := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
      have hγa : γOf a = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp ha).2.1
      have hγb : γOf b = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp hb).2.1
      have hUa : (Polynomial.X ^ k * δOf a - γ₀ * L).degree ≤ (k : WithBot ℕ) := by
        dsimp only [δOf, L]; rw [← hγa]; exact hpa.2.2.2.1
      have hUb : (Polynomial.X ^ k * δOf b - γ₀ * L).degree ≤ (k : WithBot ℕ) := by
        dsimp only [δOf, L]; rw [← hγb]; exact hpb.2.2.2.1
      have hdiff : (δOf a - δOf b).degree ≤ (0 : WithBot ℕ) := by
        apply degree_le_of_X_pow_mul_degree_le (m := k) (n := 0)
        have : Polynomial.X ^ k * (δOf a - δOf b) =
            (Polynomial.X ^ k * δOf a - γ₀ * L) - (Polynomial.X ^ k * δOf b - γ₀ * L) := by ring
        rw [this]
        exact le_trans (Polynomial.degree_sub_le _ _) (max_le (by simpa using hUa) (by simpa using hUb))
      exact sub_eq_zero.mp (eq_of_degree_le_zero_of_coeff_zero hdiff (by simp) (by simp [hc0]))
    have hαβ_unique_of_pos : 1 ≤ γ₀.natDegree → ∀ a b, a ∈ Ft → b ∈ Ft → δOf a = δOf b →
        αOf a = αOf b ∧ βOf a = βOf b := by
      intro hd0pos a b ha hb hδeq
      have hpa := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
      have hpb := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
      have hγa : γOf a = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp ha).2.1
      have hγb : γOf b = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp hb).2.1
      have hdeta : αOf a * δOf a - βOf a * γ₀ = Polynomial.C (lam : F) := by
        simpa [hγa] using (Finset.mem_filter.mp ha).2.2
      have hdetb : αOf b * δOf a - βOf b * γ₀ = Polynomial.C (lam : F) := by
        simpa [hγb, hδeq] using (Finset.mem_filter.mp hb).2.2
      have hα_lt : ∀ t, t ∈ Ft → (αOf t).degree < (γ₀.natDegree : WithBot ℕ) := by
        intro t ht
        have hpt := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
        have hγt : γOf t = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp ht).2.1
        have hVt : (Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)).degree ≤ (k : WithBot ℕ) := by
          dsimp only [αOf, lOf]; rw [← hγt]; exact hpt.2.2.2.2.1
        apply degree_lt_of_X_pow_mul_degree_lt (m := k) (n := γ₀.natDegree)
        have : Polynomial.X ^ k * αOf t =
            (Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)) - γ₀ * mkDigPoly k (lOf t) := by ring
        rw [this]
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt hVt (by exact_mod_cast (show k < k + γ₀.natDegree by omega))
        · have := mul_degree_lt_add (a := γ₀) (m := γ₀.natDegree) (n := k)
            (by rw [Polynomial.degree_eq_natDegree hγne]) (mkDigPoly_degree_lt k (lOf t))
          simpa [add_comm] using this
      have hcop : IsCoprime γ₀ (δOf a) := by
        refine ⟨-Polynomial.C ((lam : F)⁻¹) * βOf a, Polynomial.C ((lam : F)⁻¹) * αOf a, ?_⟩
        calc (-Polynomial.C ((lam : F)⁻¹) * βOf a) * γ₀ + (Polynomial.C ((lam : F)⁻¹) * αOf a) * δOf a
            = Polynomial.C ((lam : F)⁻¹) * (αOf a * δOf a - βOf a * γ₀) := by ring
          _ = Polynomial.C ((lam : F)⁻¹) * Polynomial.C (lam : F) := by rw [hdeta]
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ lam.ne_zero, map_one]
      have hdvd : γ₀ ∣ (αOf a - αOf b) * δOf a :=
        ⟨βOf a - βOf b, by linear_combination hdeta - hdetb⟩
      have hγdvd : γ₀ ∣ αOf a - αOf b := hcop.dvd_of_dvd_mul_right hdvd
      have hαeq : αOf a = αOf b := by
        by_contra hne
        have hsubne : αOf a - αOf b ≠ 0 := sub_ne_zero.mpr hne
        have hle := Polynomial.natDegree_le_of_dvd hγdvd hsubne
        have hlt : (αOf a - αOf b).degree < (γ₀.natDegree : WithBot ℕ) :=
          lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (hα_lt a ha) (hα_lt b hb))
        rw [Polynomial.degree_eq_natDegree hsubne] at hlt
        have hlt_n : (αOf a - αOf b).natDegree < γ₀.natDegree := by exact_mod_cast hlt
        omega
      have hβeq : βOf a = βOf b := by
        have hmul : (βOf a - βOf b) * γ₀ = 0 := by linear_combination -(hdeta - hdetb) + δOf a * hαeq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hγne)
      exact ⟨hαeq, hβeq⟩
    -- Split Ft into U.coeff k ≠ 0 (Fa) and U.coeff k = 0 (Fb).
    let Fa := Ft.filter (fun t => (Polynomial.X ^ k * δOf t - γ₀ * L).coeff k ≠ 0)
    let Fb := Ft.filter (fun t => (Polynomial.X ^ k * δOf t - γ₀ * L).coeff k = 0)
    have hFt_split : Ft.card = Fa.card + Fb.card :=
      (Finset.card_filter_add_card_filter_not (s := Ft)
        (p := fun t => (Polynomial.X ^ k * δOf t - γ₀ * L).coeff k ≠ 0)).symm |> fun h => by
          simpa only [Fa, Fb, not_not] using h
    -- Bound Fa.card ≤ (q - 1) * q.
    have hFa_card : Fa.card ≤ (q - 1) * q := by
      let φa := fun t => ((δOf t).coeff 0, lOf t ⟨k - 1, by omega⟩)
      let tgt := (Finset.univ : Finset F).erase ((γ₀ * L).coeff k) ×ˢ (Finset.univ : Finset F)
      have hmaps : ∀ t ∈ Fa, φa t ∈ tgt := by
        intro t ht
        have hne := (Finset.mem_filter.mp ht).2
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at hne
        simp only [le_refl, ↓reduceIte, Nat.sub_self] at hne
        exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mp hne, Finset.mem_univ _⟩,
          Finset.mem_univ _⟩
      have hinj : Set.InjOn φa Fa := by
        intro a ha b hb hab
        have haFt := (Finset.mem_filter.mp ha).1
        have hbFt := (Finset.mem_filter.mp hb).1
        have hpa := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp haFt).1).1).2
        have hpb := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbFt).1).1).2
        have hγa : γOf a = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp haFt).2.1
        have hγb : γOf b = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp hbFt).2.1
        simp only [φa, Prod.mk.injEq] at hab
        have hδeq : δOf a = δOf b := hδ_eq_of_coeff0 a b haFt hbFt hab.1
        set U := Polynomial.X ^ k * δOf a - γ₀ * L
        have hU_le : U.degree ≤ (k : WithBot ℕ) := by
          dsimp only [U, δOf, L]; rw [← hγa]; exact hpa.2.2.2.1
        have hUk_ne : U.coeff k ≠ 0 := (Finset.mem_filter.mp ha).2
        have hUne : U ≠ 0 := fun h0 => hUk_ne (by simp [h0])
        have hU_deg : U.natDegree = k := by
          have h1 : U.natDegree ≤ k := by
            rw [Polynomial.degree_eq_natDegree hUne] at hU_le; exact WithBot.coe_le_coe.mp hU_le
          have h2 : k ≤ U.natDegree := Polynomial.le_natDegree_of_ne_zero hUk_ne
          omega
        -- Uniqueness of (α, β) for both d₀ ≥ 1 and d₀ = 0.
        have hαβ : αOf a = αOf b ∧ βOf a = βOf b := by
          by_cases hd0 : 1 ≤ γ₀.natDegree
          · exact hαβ_unique_of_pos hd0 a b haFt hbFt hδeq
          · have hγd0 : γ₀.natDegree = 0 := by omega
            have hdet_a : αOf a * δOf a - βOf a * γ₀ = Polynomial.C (lam : F) := by
              simpa [hγa] using (Finset.mem_filter.mp haFt).2.2
            have hdet_b : αOf b * δOf a - βOf b * γ₀ = Polynomial.C (lam : F) := by
              simpa [hγb, hδeq] using (Finset.mem_filter.mp hbFt).2.2
            have hα_d0 : ∀ t, t ∈ Ft → (αOf t).degree ≤ (0 : WithBot ℕ) := by
              intro t ht
              have hpt := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
              have hγt : γOf t = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp ht).2.1
              have hVt : (Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)).degree ≤ (k : WithBot ℕ) := by
                dsimp only [αOf, lOf]; rw [← hγt]; exact hpt.2.2.2.2.1
              apply degree_le_of_X_pow_mul_degree_le (m := k) (n := 0)
              have : Polynomial.X ^ k * αOf t =
                  (Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)) - γ₀ * mkDigPoly k (lOf t) := by ring
              rw [this]
              refine le_trans (Polynomial.degree_sub_le _ _) (max_le (by simpa using hVt) ?_)
              have := mul_degree_lt_add (a := γ₀) (m := 0) (n := k)
                (by rw [Polynomial.degree_eq_natDegree hγne, hγd0]) (mkDigPoly_degree_lt k (lOf t))
              exact le_of_lt (by simpa using this)
            have hlead_eq : ∀ t, t ∈ Ft → δOf t = δOf a → (αOf t).coeff 0 * U.coeff k = (lam : F) := by
              intro t ht hδt
              have hpt := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
              have hγt : γOf t = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp ht).2.1
              have hdett : αOf t * δOf t - βOf t * γ₀ = Polynomial.C (lam : F) := by
                simpa [hγt] using (Finset.mem_filter.mp ht).2.2
              have hWt : (Polynomial.X ^ (2 * k) * βOf t +
                  Polynomial.X ^ k * (δOf t * mkDigPoly k (lOf t) - αOf t * L) -
                  γ₀ * L * mkDigPoly k (lOf t)).degree ≤ (k : WithBot ℕ) := by
                dsimp only [βOf, δOf, αOf, lOf, L]; rw [← hγt]; exact hpt.2.2.2.2.2
              have hid := horocycle_det_identity (αOf t) (βOf t) γ₀ (δOf t) L (mkDigPoly k (lOf t)) k
              rw [hdett] at hid
              have hdeg_lhs : (γ₀ * (Polynomial.X ^ (2 * k) * βOf t +
                  Polynomial.X ^ k * (δOf t * mkDigPoly k (lOf t) - αOf t * L) -
                  γ₀ * L * mkDigPoly k (lOf t))).degree ≤ (k : WithBot ℕ) := by
                have := mul_degree_le_add (a := γ₀) (m := 0) (n := k)
                  (by rw [Polynomial.degree_eq_natDegree hγne, hγd0]) hWt
                simpa using this
              rw [hid, hδt] at hdeg_lhs
              have hcoeff2k : ((Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)) * U -
                  Polynomial.X ^ (2 * k) * Polynomial.C (lam : F)).coeff (2 * k) = 0 := by
                by_cases h0 : (Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)) * U -
                    Polynomial.X ^ (2 * k) * Polynomial.C (lam : F) = 0
                · rw [h0, Polynomial.coeff_zero]
                · have hnd : ((Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)) * U -
                      Polynomial.X ^ (2 * k) * Polynomial.C (lam : F)).natDegree ≤ k := by
                    rw [Polynomial.degree_eq_natDegree h0] at hdeg_lhs
                    exact_mod_cast hdeg_lhs
                  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
                if_pos (le_refl (2 * k)), Nat.sub_self, Polynomial.coeff_C_zero] at hcoeff2k
              have hVt_le : (Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)).degree ≤ (k : WithBot ℕ) := by
                dsimp only [αOf, lOf]; rw [← hγt]; exact hpt.2.2.2.2.1
              have hmul_c : ((Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)) * U).coeff (2 * k) =
                  (Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)).coeff k * U.coeff k := by
                set Vt := Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)
                have hA_nd : Vt.natDegree ≤ k := by
                  by_cases h0 : Vt = 0
                  · simp [h0]
                  · rw [Polynomial.degree_eq_natDegree h0] at hVt_le
                    exact_mod_cast hVt_le
                rw [show 2 * k = k + k by omega]
                exact coeff_mul_two_mul_of_natDegree_le hA_nd (by rw [hU_deg])
              have hVt_k : (Polynomial.X ^ k * αOf t + γ₀ * mkDigPoly k (lOf t)).coeff k = (αOf t).coeff 0 := by
                rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
                have hgl_lt : (γ₀ * mkDigPoly k (lOf t)).degree < (k : WithBot ℕ) := by
                  have := mul_degree_lt_add (a := γ₀) (m := 0) (n := k)
                    (by rw [Polynomial.degree_eq_natDegree hγne, hγd0]) (mkDigPoly_degree_lt k (lOf t))
                  simpa using this
                have hzero : (γ₀ * mkDigPoly k (lOf t)).coeff k = 0 :=
                  Polynomial.coeff_eq_zero_of_degree_lt hgl_lt
                rw [hzero, add_zero]
              rw [hmul_c, hVt_k] at hcoeff2k
              exact sub_eq_zero.mp hcoeff2k
            have hc0_eq : (αOf a).coeff 0 = (αOf b).coeff 0 :=
              mul_right_cancel₀ hUk_ne ((hlead_eq a haFt rfl).trans (hlead_eq b hbFt hδeq.symm).symm)
            have hαeq := eq_of_degree_le_zero_of_coeff_zero (hα_d0 a haFt) (hα_d0 b hbFt) hc0_eq
            have hβeq : βOf a = βOf b := by
              have hmul : (βOf a - βOf b) * γ₀ = 0 := by linear_combination -(hdet_a - hdet_b) + δOf a * hαeq
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hγne)
            exact ⟨hαeq, hβeq⟩
        -- Uniqueness of l' via γ₀ * (W_a - W_b) = γ₀ * (L_a' - L_b') * U.
        set Wa := Polynomial.X ^ (2 * k) * βOf a +
          Polynomial.X ^ k * (δOf a * mkDigPoly k (lOf a) - αOf a * L) -
          γ₀ * L * mkDigPoly k (lOf a)
        set Wb := Polynomial.X ^ (2 * k) * βOf b +
          Polynomial.X ^ k * (δOf b * mkDigPoly k (lOf b) - αOf b * L) -
          γ₀ * L * mkDigPoly k (lOf b)
        have hWa : Wa.degree ≤ (k : WithBot ℕ) := by
          dsimp only [Wa, βOf, δOf, αOf, lOf, L]; rw [← hγa]; exact hpa.2.2.2.2.2
        have hWb : Wb.degree ≤ (k : WithBot ℕ) := by
          dsimp only [Wb, βOf, δOf, αOf, lOf, L]; rw [← hγb]; exact hpb.2.2.2.2.2
        have hW_sub : Wa - Wb = (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)) * U := by
          have ha_id := horocycle_det_identity (αOf a) (βOf a) γ₀ (δOf a) L (mkDigPoly k (lOf a)) k
          have hb_id := horocycle_det_identity (αOf b) (βOf b) γ₀ (δOf b) L (mkDigPoly k (lOf b)) k
          have hda : αOf a * δOf a - βOf a * γ₀ = Polynomial.C (lam : F) := by
            simpa [hγa] using (Finset.mem_filter.mp haFt).2.2
          have hdb : αOf b * δOf b - βOf b * γ₀ = Polynomial.C (lam : F) := by
            simpa [hγb] using (Finset.mem_filter.mp hbFt).2.2
          rw [hda] at ha_id; rw [hdb, ← hαβ.1, ← hδeq] at hb_id
          apply mul_left_cancel₀ hγne
          calc γ₀ * (Wa - Wb) = γ₀ * Wa - γ₀ * Wb := by ring
            _ = (Polynomial.X ^ k * αOf a + γ₀ * mkDigPoly k (lOf a)) * U -
                (Polynomial.X ^ k * αOf a + γ₀ * mkDigPoly k (lOf b)) * U := by
                  dsimp only [Wa, Wb, U]; rw [← hαβ.1, ← hδeq, ha_id, hb_id]; ring
            _ = γ₀ * ((mkDigPoly k (lOf a) - mkDigPoly k (lOf b)) * U) := by ring
        have hLdiff_le : (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).degree ≤ (0 : WithBot ℕ) := by
          have hprod_le : ((mkDigPoly k (lOf a) - mkDigPoly k (lOf b)) * U).degree ≤ (k : WithBot ℕ) := by
            rw [← hW_sub]; exact le_trans (Polynomial.degree_sub_le _ _) (max_le hWa hWb)
          by_cases h0 : mkDigPoly k (lOf a) - mkDigPoly k (lOf b) = 0
          · simp [h0]
          · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0,
              Polynomial.degree_eq_natDegree hUne, hU_deg] at hprod_le
            have hnat : (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).natDegree + k ≤ k := by
              exact_mod_cast hprod_le
            rw [Polynomial.degree_eq_natDegree h0]
            exact_mod_cast (show (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).natDegree ≤ 0 by omega)
        have hleq := mkDigPoly_eq_of_degree_le_zero_and_last hk hLdiff_le hab.2
        apply hembed_inj
        change (αOf a, βOf a, γOf a, δOf a, lOf a) = (αOf b, βOf b, γOf b, δOf b, lOf b)
        exact Prod.ext hαβ.1 (Prod.ext hαβ.2 (Prod.ext (hγa.trans hγb.symm) (Prod.ext hδeq hleq)))
      calc Fa.card ≤ tgt.card := Finset.card_le_card_of_injOn φa hmaps hinj
        _ = (q - 1) * q := by
            simp [tgt, Finset.card_product, Finset.card_erase_of_mem, q]
    -- Bound Fb.card ≤ q.
    have hFb_card : Fb.card ≤ q := by
      let φb := fun t => lOf t ⟨k - 1, by omega⟩
      have hinj : Set.InjOn φb Fb := by
        intro a ha b hb hab
        have haFt := (Finset.mem_filter.mp ha).1
        have hbFt := (Finset.mem_filter.mp hb).1
        have hpa := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp haFt).1).1).2
        have hpb := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbFt).1).1).2
        have hγa : γOf a = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp haFt).2.1
        have hγb : γOf b = γ₀ := congrArg (mkV (k + 1)) (Finset.mem_filter.mp hbFt).2.1
        have hca : (δOf a).coeff 0 = (γ₀ * L).coeff k := by
          have h0 := (Finset.mem_filter.mp ha).2
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h0
          exact sub_eq_zero.mp h0
        have hcb : (δOf b).coeff 0 = (γ₀ * L).coeff k := by
          have h0 := (Finset.mem_filter.mp hb).2
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h0
          exact sub_eq_zero.mp h0
        have hδeq : δOf a = δOf b := hδ_eq_of_coeff0 a b haFt hbFt (hca.trans hcb.symm)
        -- Force γ₀.natDegree = k (so ≥ 1) since U.degree < k and V.degree ≤ k.
        have hU_lt : (Polynomial.X ^ k * δOf a - γ₀ * L).degree < (k : WithBot ℕ) := by
          have hU_le : (Polynomial.X ^ k * δOf a - γ₀ * L).degree ≤ (k : WithBot ℕ) := by
            dsimp only [δOf, L]; rw [← hγa]; exact hpa.2.2.2.1
          have hU0 : (Polynomial.X ^ k * δOf a - γ₀ * L).coeff k = 0 := (Finset.mem_filter.mp ha).2
          by_cases hz : Polynomial.X ^ k * δOf a - γ₀ * L = 0
          · rw [hz, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
          · have hnd : (Polynomial.X ^ k * δOf a - γ₀ * L).natDegree ≤ k := by
              rw [Polynomial.degree_eq_natDegree hz] at hU_le; exact_mod_cast hU_le
            have hne_k : (Polynomial.X ^ k * δOf a - γ₀ * L).natDegree ≠ k := by
              intro heq
              have hlc : (Polynomial.X ^ k * δOf a - γ₀ * L).leadingCoeff = 0 := by
                rw [Polynomial.leadingCoeff, heq]; exact hU0
              exact Polynomial.leadingCoeff_ne_zero.mpr hz hlc
            rw [Polynomial.degree_eq_natDegree hz]
            exact_mod_cast (show (Polynomial.X ^ k * δOf a - γ₀ * L).natDegree < k by omega)
        have hVa_le : (Polynomial.X ^ k * αOf a + γ₀ * mkDigPoly k (lOf a)).degree ≤ (k : WithBot ℕ) := by
          dsimp only [αOf, lOf]; rw [← hγa]; exact hpa.2.2.2.2.1
        have hVb_le : (Polynomial.X ^ k * αOf b + γ₀ * mkDigPoly k (lOf b)).degree ≤ (k : WithBot ℕ) := by
          dsimp only [αOf, lOf]; rw [← hγb]; exact hpb.2.2.2.2.1
        have hWa_le : (Polynomial.X ^ (2 * k) * βOf a +
            Polynomial.X ^ k * (δOf a * mkDigPoly k (lOf a) - αOf a * L) -
            γ₀ * L * mkDigPoly k (lOf a)).degree ≤ (k : WithBot ℕ) := by
          dsimp only [βOf, δOf, αOf, lOf, L]; rw [← hγa]; exact hpa.2.2.2.2.2
        have hγd_eq_k : γ₀.natDegree = k := by
          have hle_k : γ₀.natDegree ≤ k := by
            have h := hpa.2.2.1
            change (γOf a).degree ≤ (k : WithBot ℕ) at h
            rw [hγa, Polynomial.degree_eq_natDegree hγne] at h
            exact_mod_cast h
          have hVU_lt : ((Polynomial.X ^ k * αOf a + γ₀ * mkDigPoly k (lOf a)) *
              (Polynomial.X ^ k * δOf a - γ₀ * L)).degree < ((2 * k : ℕ) : WithBot ℕ) := by
            have := mul_degree_lt_add hVa_le hU_lt
            simpa [show k + k = 2 * k by omega] using this
          have hid := horocycle_det_identity (αOf a) (βOf a) γ₀ (δOf a) L (mkDigPoly k (lOf a)) k
          have hda : αOf a * δOf a - βOf a * γ₀ = Polynomial.C (lam : F) := by
            simpa [hγa] using (Finset.mem_filter.mp haFt).2.2
          rw [hda] at hid
          have hdet_deg : (Polynomial.X ^ (2 * k) * Polynomial.C (lam : F)).degree =
              ((2 * k : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_C lam.ne_zero, add_zero]
          have hrhs_deg : ((Polynomial.X ^ k * αOf a + γ₀ * mkDigPoly k (lOf a)) *
              (Polynomial.X ^ k * δOf a - γ₀ * L) -
              Polynomial.X ^ (2 * k) * Polynomial.C (lam : F)).degree = ((2 * k : ℕ) : WithBot ℕ) := by
            rw [sub_eq_add_neg, Polynomial.degree_add_eq_right_of_degree_lt]
            · rwa [Polynomial.degree_neg]
            · rwa [Polynomial.degree_neg, hdet_deg]
          have hge_2k : ((2 * k : ℕ) : WithBot ℕ) ≤
              (γ₀ * (Polynomial.X ^ (2 * k) * βOf a +
                Polynomial.X ^ k * (δOf a * mkDigPoly k (lOf a) - αOf a * L) -
                γ₀ * L * mkDigPoly k (lOf a))).degree := by
            rw [hid, hrhs_deg]
          have hle_dk := mul_degree_le_add (a := γ₀) (m := γ₀.natDegree) (n := k)
            (by rw [Polynomial.degree_eq_natDegree hγne]) hWa_le
          have hnat : 2 * k ≤ γ₀.natDegree + k := by exact_mod_cast (le_trans hge_2k hle_dk)
          omega
        have hαβ := hαβ_unique_of_pos (by omega : 1 ≤ γ₀.natDegree) a b haFt hbFt hδeq
        have hLdiff_le : (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).degree ≤ (0 : WithBot ℕ) := by
          have hprod : (γ₀ * (mkDigPoly k (lOf a) - mkDigPoly k (lOf b))).degree ≤ (k : WithBot ℕ) := by
            have : γ₀ * (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)) =
                (Polynomial.X ^ k * αOf a + γ₀ * mkDigPoly k (lOf a)) -
                (Polynomial.X ^ k * αOf b + γ₀ * mkDigPoly k (lOf b)) := by rw [← hαβ.1]; ring
            rw [this]
            exact le_trans (Polynomial.degree_sub_le _ _) (max_le hVa_le hVb_le)
          by_cases h0 : mkDigPoly k (lOf a) - mkDigPoly k (lOf b) = 0
          · simp [h0]
          · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hγne, hγd_eq_k,
              Polynomial.degree_eq_natDegree h0] at hprod
            have hnat : k + (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).natDegree ≤ k := by
              exact_mod_cast hprod
            rw [Polynomial.degree_eq_natDegree h0]
            exact_mod_cast (show (mkDigPoly k (lOf a) - mkDigPoly k (lOf b)).natDegree ≤ 0 by omega)
        have hleq := mkDigPoly_eq_of_degree_le_zero_and_last hk hLdiff_le hab
        apply hembed_inj
        change (αOf a, βOf a, γOf a, δOf a, lOf a) = (αOf b, βOf b, γOf b, δOf b, lOf b)
        exact Prod.ext hαβ.1 (Prod.ext hαβ.2 (Prod.ext (hγa.trans hγb.symm) (Prod.ext hδeq hleq)))
      calc Fb.card ≤ (Finset.univ : Finset F).card :=
            Finset.card_le_card_of_injOn φb (fun _ _ => Finset.mem_univ _) hinj
        _ = q := rfl
    rw [hFt_split]
    calc Fa.card + Fb.card ≤ (q - 1) * q + q := Nat.add_le_add hFa_card hFb_card
      _ = q * q := by
          have : (q - 1) + 1 = q := by omega
          calc (q - 1) * q + q = ((q - 1) + 1) * q := by ring
            _ = q * q := by rw [this]
  -- Sum hfiber_card over g ∈ G and lam ∈ Fˣ.
  have hSnz_card : Snz.card ≤ G.card * ((q - 1) * (q * q)) := by
    have hcov : Snz ⊆ (G ×ˢ (Finset.univ : Finset Fˣ)).biUnion (fun p =>
        Snz.filter (fun t => t.2.2.1 = p.1 ∧ αOf t * δOf t - βOf t * γOf t = Polynomial.C (p.2 : F))) := by
      intro t ht
      have hpred := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      have hγne := (Finset.mem_filter.mp ht).2
      obtain ⟨lam, hlam⟩ := hpred.2.1
      refine Finset.mem_biUnion.mpr ⟨(t.2.2.1, lam), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred.1, hγne⟩
      · exact Finset.mem_filter.mpr ⟨ht, rfl, hlam⟩
    calc Snz.card
        ≤ ∑ p ∈ G ×ˢ (Finset.univ : Finset Fˣ),
            (Snz.filter (fun t => t.2.2.1 = p.1 ∧ αOf t * δOf t - βOf t * γOf t = Polynomial.C (p.2 : F))).card :=
          le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ G ×ˢ (Finset.univ : Finset Fˣ), q * q :=
          Finset.sum_le_sum fun p hp => hfiber_card p.1 (Finset.mem_product.mp hp).1 p.2
      _ = G.card * ((q - 1) * (q * q)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_univ, Fintype.card_units]
          simp [q, mul_assoc]
  rw [hS_split]
  have hSnz_le : Snz.card ≤ q ^ 4 * q ^ (k - r) := by
    calc Snz.card ≤ G.card * ((q - 1) * (q * q)) := hSnz_card
      _ ≤ q ^ (k - r + 1) * (q * (q * q)) :=
          Nat.mul_le_mul hG_card (Nat.mul_le_mul_right _ (Nat.sub_le q 1))
      _ = q ^ 4 * q ^ (k - r) := by rw [pow_succ]; ring
  have hS0_le : S0.card ≤ q ^ 4 * q ^ (k - r) := by
    calc S0.card ≤ q ^ 3 := hS0_card
      _ ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ = q ^ 4 * 1 := (mul_one _).symm
      _ ≤ q ^ 4 * q ^ (k - r) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  calc S0.card + Snz.card ≤ q ^ 4 * q ^ (k - r) + q ^ 4 * q ^ (k - r) :=
        Nat.add_le_add hS0_le hSnz_le
    _ = 2 * (q ^ 4 * q ^ (k - r)) := by ring
    _ ≤ q * (q ^ 4 * q ^ (k - r)) := Nat.mul_le_mul_right _ hq2
    _ = q ^ 5 * q ^ (k - r) := by ring

end HorocycleMultiplicity

section ResCharAndKl

variable {F : Type*} [Field F] [Fintype F]

lemma addChar_norm_one (ψ : AddChar F ℂ) (x : F) : ‖ψ x‖ = 1 := by
  have hpow : (ψ x) ^ (Fintype.card F) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have hx : Fintype.card F • x = 0 := by
      simp [nsmul_eq_mul]
    rw [hx, AddChar.map_zero_eq_one]
  have hnp : ‖ψ x‖ ^ (Fintype.card F) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnp

lemma addChar_conj (ψ : AddChar F ℂ) (x : F) : conj (ψ x) = ψ (-x) := by
  have hmul : ψ x * ψ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hsq : ψ x * conj (ψ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, addChar_norm_one]
    simp
  have hne : ψ x ≠ 0 := by
    intro h0; have := addChar_norm_one ψ x; simp [h0] at this
  exact mul_left_cancel₀ hne (hsq.trans hmul.symm)

omit [Fintype F] in
lemma resChar_eq_of_dvd_sub (ψ : AddChar F ℂ) {c A B : Polynomial F} (hc : c.Monic)
    (h : c ∣ A - B) : resChar ψ c A = resChar ψ c B := by
  simp [resChar, (dvd_iff_modEq hc).mp h]

omit [Fintype F] in
lemma resChar_modByMonic (ψ : AddChar F ℂ) {c : Polynomial F} (hc : c.Monic) (A : Polynomial F) :
    resChar ψ c (A %ₘ c) = resChar ψ c A := by
  simp [resChar, modByMonic_idem hc]

omit [Fintype F] in
lemma resChar_add (ψ : AddChar F ℂ) (c A B : Polynomial F) :
    resChar ψ c (A + B) = resChar ψ c A * resChar ψ c B := by
  simp [resChar, Polynomial.add_modByMonic, AddChar.map_add_eq_mul]

lemma resChar_neg (ψ : AddChar F ℂ) (c A : Polynomial F) :
    resChar ψ c (-A) = conj (resChar ψ c A) := by
  simp [resChar, Polynomial.neg_modByMonic, addChar_conj]

lemma resChar_sub (ψ : AddChar F ℂ) (c A B : Polynomial F) :
    resChar ψ c (A - B) = resChar ψ c A * conj (resChar ψ c B) := by
  rw [sub_eq_add_neg, resChar_add, resChar_neg]

omit [Fintype F] in
lemma resChar_zero (ψ : AddChar F ℂ) (c : Polynomial F) : resChar ψ c 0 = 1 := by
  simp [resChar, AddChar.map_zero_eq_one]

lemma resChar_norm_one (ψ : AddChar F ℂ) (c A : Polynomial F) : ‖resChar ψ c A‖ = 1 :=
  addChar_norm_one ψ _

omit [Fintype F] in
lemma resChar_mul_cancel (ψ : AddChar F ℂ) {b c : Polynomial F} (hb : b.Monic) (hc : c.Monic)
    (hcd : 1 ≤ c.natDegree) (A : Polynomial F) :
    resChar ψ (b * c) (b * A) = resChar ψ c A := by
  unfold resChar
  have hrem : (b * A) %ₘ (b * c) = b * (A %ₘ c) := by
    apply modByMonic_eq_of_lt_of_dvd_sub (hb.mul hc)
    · by_cases h0 : A %ₘ c = 0
      · rw [h0, mul_zero, Polynomial.degree_zero, Polynomial.degree_eq_natDegree (hb.mul hc).ne_zero]
        exact WithBot.bot_lt_coe _
      · have hlt : (A %ₘ c).natDegree < c.natDegree := by
          rw [Polynomial.natDegree_lt_iff_degree_lt h0]
          exact (Polynomial.degree_modByMonic_lt A hc).trans_eq (Polynomial.degree_eq_natDegree hc.ne_zero)
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hb.ne_zero h0),
          Polynomial.degree_eq_natDegree (hb.mul hc).ne_zero,
          Polynomial.natDegree_mul hb.ne_zero h0,
          Polynomial.natDegree_mul hb.ne_zero hc.ne_zero]
        exact_mod_cast (show b.natDegree + (A %ₘ c).natDegree < b.natDegree + c.natDegree by omega)
    · refine ⟨A /ₘ c, ?_⟩
      have h := Polynomial.modByMonic_add_div A c
      linear_combination b * (-h)
  rw [hrem]
  have hdeg : (b * c).natDegree - 1 = b.natDegree + (c.natDegree - 1) := by
    rw [Polynomial.natDegree_mul hb.ne_zero hc.ne_zero]; omega
  rw [hdeg, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => b.coeff i * (A %ₘ c).coeff j)]
  rw [Finset.sum_eq_single b.natDegree]
  · simp [Polynomial.coeff_natDegree, hb.leadingCoeff]
  · intro i hi hne
    have hile : i ≤ b.natDegree + (c.natDegree - 1) := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases h1 : b.natDegree < i
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt h1]
    · have h2 : c.natDegree ≤ b.natDegree + (c.natDegree - 1) - i := by omega
      have hcz : (A %ₘ c).coeff (b.natDegree + (c.natDegree - 1) - i) = 0 := by
        by_cases h0 : A %ₘ c = 0
        · simp [h0]
        · have hlt : (A %ₘ c).natDegree < c.natDegree := by
            rw [Polynomial.natDegree_lt_iff_degree_lt h0]
            exact (Polynomial.degree_modByMonic_lt A hc).trans_eq
              (Polynomial.degree_eq_natDegree hc.ne_zero)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hcz]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma sum_resChar_eq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {c : Polynomial F} (hc : c.Monic)
    (hcd : 1 ≤ c.natDegree) (d : ℕ) (hd_eq : c.natDegree = d) (A : Polynomial F) :
    ∑ x : Fin d → F, resChar ψ c (A * mkV d x) =
      if c ∣ A then (Fintype.card F : ℂ) ^ d else 0 := by
  by_cases hd : c ∣ A
  · rw [ite_eq_left hd]
    have heq : ∀ x : Fin d → F, resChar ψ c (A * mkV d x) = 1 := fun x => by
      rw [resChar_eq_of_dvd_sub ψ hc (B := 0) (by simpa using dvd_mul_of_dvd_left hd (mkV d x)),
        resChar_zero]
    simp [heq]
  · rw [ite_eq_right hd]
    have hex : ∃ α : F, ψ α ≠ 1 := by
      by_contra hall; push Not at hall; exact hψ (by ext x; exact hall x)
    obtain ⟨α, hα⟩ := hex
    set R := A %ₘ c
    have hR_ne : R ≠ 0 := fun h0 => hd ((modByMonic_sub_eq_zero_iff hc).mp h0)
    have hR_deg : R.natDegree < d := by
      rw [← hd_eq, Polynomial.natDegree_lt_iff_degree_lt hR_ne]
      exact (Polynomial.degree_modByMonic_lt A hc).trans_eq (Polynomial.degree_eq_natDegree hc.ne_zero)
    set t : ℕ := d - 1 - R.natDegree
    have ht_lt : t < d := by omega
    let y : Fin d → F := fun i => if (i : ℕ) = t then α * R.leadingCoeff⁻¹ else 0
    have hy_poly : mkV d y = Polynomial.C (α * R.leadingCoeff⁻¹) * Polynomial.X ^ t := by
      unfold mkV
      rw [Finset.sum_eq_single ⟨t, ht_lt⟩]
      · simp [y]
      · intro b _ hb; simp [y, show (b : ℕ) ≠ t from fun h => hb (Fin.ext h)]
      · simp
    have hχy : resChar ψ c (A * mkV d y) = ψ α := by
      have h1 : resChar ψ c (A * mkV d y) = resChar ψ c (R * mkV d y) := by
        apply resChar_eq_of_dvd_sub ψ hc
        simpa [sub_mul] using dvd_mul_of_dvd_left (dvd_self_sub_modByMonic hc) (mkV d y)
      rw [h1, hy_poly]
      have hre : R * (Polynomial.C (α * R.leadingCoeff⁻¹) * Polynomial.X ^ t) =
          Polynomial.C (α * R.leadingCoeff⁻¹) * (R * Polynomial.X ^ t) := by ring
      have hdeg_lt : (R * (Polynomial.C (α * R.leadingCoeff⁻¹) * Polynomial.X ^ t)).degree < c.degree := by
        rw [Polynomial.degree_eq_natDegree hc.ne_zero, hd_eq]
        by_cases h0 : R * (Polynomial.C (α * R.leadingCoeff⁻¹) * Polynomial.X ^ t) = 0
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
        · rw [← Polynomial.natDegree_lt_iff_degree_lt h0]
          calc (R * (Polynomial.C (α * R.leadingCoeff⁻¹) * Polynomial.X ^ t)).natDegree
              ≤ R.natDegree + (Polynomial.C (α * R.leadingCoeff⁻¹) * Polynomial.X ^ t).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ R.natDegree + t := by gcongr; exact Polynomial.natDegree_C_mul_X_pow_le _ _
            _ < d := by omega
      unfold resChar
      rw [(Polynomial.modByMonic_eq_self_iff hc).mpr hdeg_lt, hre, Polynomial.coeff_C_mul,
        hd_eq, show d - 1 = R.natDegree + t by omega, Polynomial.coeff_mul_X_pow,
        Polynomial.coeff_natDegree]
      congr 1; field_simp [Polynomial.leadingCoeff_ne_zero.mpr hR_ne]
    set S := ∑ x : Fin d → F, resChar ψ c (A * mkV d x)
    have hshift : resChar ψ c (A * mkV d y) * S = S := by
      calc resChar ψ c (A * mkV d y) * S
          = ∑ x : Fin d → F, resChar ψ c (A * mkV d (y + x)) := by
            dsimp only [S]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by rw [mkV_add, mul_add, resChar_add]
        _ = ∑ x : Fin d → F, resChar ψ c (A * mkV d x) :=
            Equiv.sum_comp (Equiv.addLeft y) (fun x => resChar ψ c (A * mkV d x))
    rw [hχy] at hshift
    have : (ψ α - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hα)

lemma parseval_resChar (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {c : Polynomial F} (hc : c.Monic)
    (hcd : 1 ≤ c.natDegree) (d : ℕ) (hd_eq : c.natDegree = d) (j : ℕ) (f : (Fin j → F) → ℂ) :
    ∑ a : Fin d → F, ‖∑ l : Fin j → F, resChar ψ c (mkV d a * mkV j l) * f l‖ ^ 2 =
      (Fintype.card F : ℝ) ^ d *
        ∑ u : Fin d → F,
          ‖∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter
            (fun l => mkV j l %ₘ c = mkV d u), f l‖ ^ 2 := by
  have hcast : ((∑ a : Fin d → F,
      ‖∑ l : Fin j → F, resChar ψ c (mkV d a * mkV j l) * f l‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card F : ℝ) ^ d *
        ∑ u : Fin d → F,
          ‖∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter
            (fun l => mkV j l %ₘ c = mkV d u), f l‖ ^ 2 : ℝ) : ℂ) := by
    have hns : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, hns]
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ l₁ : Fin j → F, ∑ a : Fin d → F, ∑ l₂ : Fin j → F,
            resChar ψ c (mkV d a * mkV j l₁) * f l₁ *
              (conj (resChar ψ c (mkV d a * mkV j l₂)) * conj (f l₂))
        = ∑ l₁ : Fin j → F, ∑ l₂ : Fin j → F,
            (∑ a : Fin d → F, resChar ψ c ((mkV j l₁ - mkV j l₂) * mkV d a)) *
              (f l₁ * conj (f l₂)) := by
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hr : resChar ψ c ((mkV j l₁ - mkV j l₂) * mkV d a) =
              resChar ψ c (mkV d a * mkV j l₁) * conj (resChar ψ c (mkV d a * mkV j l₂)) := by
            rw [← resChar_sub]; congr 1; ring
          rw [hr]; ring
      _ = ∑ l₁ : Fin j → F, ∑ l₂ : Fin j → F,
            (if mkV j l₁ %ₘ c = mkV j l₂ %ₘ c
              then (Fintype.card F : ℂ) ^ d * (f l₁ * conj (f l₂)) else 0) := by
          refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
          rw [sum_resChar_eq ψ hψ hc hcd d hd_eq, dvd_iff_modEq hc]
          split_ifs <;> ring
      _ = ∑ u : Fin d → F,
            ∑ l₁ ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ c = mkV d u),
            ∑ l₂ ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ c = mkV d u),
              (Fintype.card F : ℂ) ^ d * (f l₁ * conj (f l₂)) := by
          symm
          calc ∑ u : Fin d → F,
                ∑ l₁ ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ c = mkV d u),
                ∑ l₂ ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ c = mkV d u),
                  (Fintype.card F : ℂ) ^ d * (f l₁ * conj (f l₂))
              = ∑ u : Fin d → F, ∑ l₁ : Fin j → F, ∑ l₂ : Fin j → F,
                  (if mkV j l₁ %ₘ c = mkV d u ∧ mkV j l₂ %ₘ c = mkV d u
                    then (Fintype.card F : ℂ) ^ d * (f l₁ * conj (f l₂)) else 0) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun l₁ _ => ?_
                by_cases h1 : mkV j l₁ %ₘ c = mkV d u
                · simp [h1, Finset.sum_filter]
                · simp [h1]
            _ = ∑ l₁ : Fin j → F, ∑ l₂ : Fin j → F,
                  (if mkV j l₁ %ₘ c = mkV j l₂ %ₘ c
                    then (Fintype.card F : ℂ) ^ d * (f l₁ * conj (f l₂)) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l₂ _ => ?_
                obtain ⟨u0, hu0⟩ := mkV_eq_of_modByMonic (P := mkV j l₁) hc hd_eq
                rw [Finset.sum_eq_single u0]
                · simp [hu0, eq_comm]
                · intro u _ hne
                  rw [ite_eq_right]; rintro ⟨h1, _⟩
                  exact hne (mkV_injective d (h1.symm.trans hu0))
                · simp
  exact Complex.ofReal_injective hcast

omit [Fintype F] in
lemma modInv_mul_dvd (x c : Polynomial F) (hx : IsCoprime x c) :
    c ∣ x * modInv x c - 1 := by
  unfold modInv
  rw [dite_eq_left hx]
  obtain ⟨b, hb⟩ := hx.choose_spec
  exact ⟨-b, by linear_combination hb⟩

omit [Fintype F] in
lemma modInv_isCoprime (x c : Polynomial F) (hx : IsCoprime x c) :
    IsCoprime (modInv x c) c := by
  unfold modInv
  rw [dite_eq_left hx]
  obtain ⟨b, hb⟩ := hx.choose_spec
  exact ⟨x, b, by linear_combination hb⟩

omit [Fintype F] in
lemma isCoprime_modByMonic_iff {c x : Polynomial F} (hc : c.Monic) :
    IsCoprime (x %ₘ c) c ↔ IsCoprime x c := by
  obtain ⟨q, hq⟩ := dvd_self_sub_modByMonic (A := x) hc
  constructor
  · rintro ⟨s, t, hst⟩
    exact ⟨s, t - s * q, by linear_combination hst + s * hq⟩
  · rintro ⟨s, t, hst⟩
    exact ⟨s, t + s * q, by linear_combination hst - s * hq⟩

omit [Fintype F] in
lemma resChar_modInv_congr (ψ : AddChar F ℂ) {c x y : Polynomial F} (hc : c.Monic)
    (hx : IsCoprime x c) (hy : c ∣ x * y - 1) (b : Polynomial F) :
    resChar ψ c (b * modInv x c) = resChar ψ c (b * y) := by
  apply resChar_eq_of_dvd_sub ψ hc
  have hd : c ∣ x * (modInv x c - y) := by
    have : x * (modInv x c - y) = (x * modInv x c - 1) - (x * y - 1) := by ring
    rw [this]; exact dvd_sub (modInv_mul_dvd x c hx) hy
  simpa [mul_sub] using dvd_mul_of_dvd_right (hx.symm.dvd_of_dvd_mul_left hd) b

lemma Kl_eq_sum_deg (ψ : AddChar F ℂ) {c : Polynomial F} (d : ℕ) (hd_eq : c.natDegree = d)
    (a b : Polynomial F) :
    Kl ψ c a b = ∑ x ∈ (Finset.univ : Finset (Fin d → F)).filter
      (fun x => IsCoprime (mkV d x) c),
      resChar ψ c (a * mkV d x + b * modInv (mkV d x) c) := by
  subst hd_eq; rfl

lemma modInv_rep_inj {c : Polynomial F} (hc : c.Monic) (d : ℕ) (hd_eq : c.natDegree = d) :
    Set.InjOn (fun x : Fin d → F => fun i : Fin d => (modInv (mkV d x) c %ₘ c).coeff i)
      ↑((Finset.univ : Finset (Fin d → F)).filter (fun x => IsCoprime (mkV d x) c)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
  have hmeq : modInv (mkV d x₁) c %ₘ c = modInv (mkV d x₂) c %ₘ c := by
    conv_lhs => rw [← mkV_of_modByMonic hc hd_eq]
    conv_rhs => rw [← mkV_of_modByMonic hc hd_eq]
    exact congrArg (mkV d) heq
  have hdinv : c ∣ modInv (mkV d x₁) c - modInv (mkV d x₂) c := (dvd_iff_modEq hc).mpr hmeq
  have hdx : c ∣ modInv (mkV d x₁) c * (mkV d x₁ - mkV d x₂) := by
    have : modInv (mkV d x₁) c * (mkV d x₁ - mkV d x₂) =
        (mkV d x₁ * modInv (mkV d x₁) c - 1) - (mkV d x₂ * modInv (mkV d x₂) c - 1) -
        mkV d x₂ * (modInv (mkV d x₁) c - modInv (mkV d x₂) c) := by ring
    rw [this]
    exact dvd_sub (dvd_sub (modInv_mul_dvd _ _ hx₁) (modInv_mul_dvd _ _ hx₂))
      (dvd_mul_of_dvd_right hdinv _)
  have hcx := (modInv_isCoprime _ _ hx₁).symm.dvd_of_dvd_mul_left hdx
  have hzero : mkV d x₁ - mkV d x₂ = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hcx hne
    have hd_pos : 1 ≤ d := by
      by_contra hz
      have hd0 : d = 0 := by omega
      subst hd0; exact hne (by simp [mkV_zero_dim])
    rw [← mkV_sub] at hle
    have hlt := mkV_natDegree_lt_of_pos hd_pos (x₁ - x₂)
    omega
  exact mkV_injective d (sub_eq_zero.mp hzero)

lemma Kl_comm (ψ : AddChar F ℂ) {c : Polynomial F} (hc : c.Monic) (a b : Polynomial F) :
    Kl ψ c a b = Kl ψ c b a := by
  unfold Kl
  set d := c.natDegree
  let φ : (Fin d → F) → (Fin d → F) := fun x i => (modInv (mkV d x) c %ₘ c).coeff i
  have hφ_mkV : ∀ x : Fin d → F, mkV d (φ x) = modInv (mkV d x) c %ₘ c :=
    fun x => mkV_of_modByMonic hc rfl
  refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hφ_mkV, isCoprime_modByMonic_iff hc]
    exact modInv_isCoprime _ _ hx
  · intro x₁ hx₁ x₂ hx₂ heq
    exact modInv_rep_inj hc d rfl (by simpa using hx₁) (by simpa using hx₂) (by simpa only [φ] using heq)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hφ_mkV, isCoprime_modByMonic_iff hc]
      exact modInv_isCoprime _ _ hy
    · have hcop_x : IsCoprime (mkV d (φ y)) c := by
        rw [hφ_mkV, isCoprime_modByMonic_iff hc]; exact modInv_isCoprime _ _ hy
      have h4 : c ∣ mkV d (φ y) * (modInv (mkV d (φ y)) c - mkV d y) := by
        have hdiff : c ∣ modInv (mkV d y) c - mkV d (φ y) := by
          rw [hφ_mkV]; exact dvd_self_sub_modByMonic hc
        have : mkV d (φ y) * (modInv (mkV d (φ y)) c - mkV d y) =
            (mkV d (φ y) * modInv (mkV d (φ y)) c - 1) -
            (mkV d y * modInv (mkV d y) c - 1) +
            mkV d y * (modInv (mkV d y) c - mkV d (φ y)) := by ring
        rw [this]
        exact dvd_add (dvd_sub (modInv_mul_dvd _ _ hcop_x) (modInv_mul_dvd _ _ hy))
          (dvd_mul_of_dvd_right hdiff _)
      have hmod_eq : modInv (mkV d (φ y)) c %ₘ c = mkV d y := by
        have hmeq := (dvd_iff_modEq hc).mp (hcop_x.symm.dvd_of_dvd_mul_left h4)
        rw [hmeq, Polynomial.modByMonic_eq_self_iff hc |>.mpr (by
          rw [Polynomial.degree_eq_natDegree hc.ne_zero]; exact mkV_degree_lt d y)]
      funext i
      change (modInv (mkV d (φ y)) c %ₘ c).coeff i = y i
      rw [hmod_eq, mkV_coeff, dite_eq_left i.isLt]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hcop_y : IsCoprime (mkV d (φ x)) c := by
      rw [hφ_mkV, isCoprime_modByMonic_iff hc]; exact modInv_isCoprime _ _ hx
    have h1 : resChar ψ c (b * modInv (mkV d x) c) = resChar ψ c (b * mkV d (φ x)) := by
      apply resChar_eq_of_dvd_sub ψ hc
      rw [hφ_mkV, ← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_self_sub_modByMonic hc) b
    have h2 : resChar ψ c (a * mkV d x) = resChar ψ c (a * modInv (mkV d (φ x)) c) := by
      symm
      apply resChar_modInv_congr ψ hc hcop_y
      have hdiff : c ∣ modInv (mkV d x) c - mkV d (φ x) := by
        rw [hφ_mkV]; exact dvd_self_sub_modByMonic hc
      have : mkV d (φ x) * mkV d x - 1 =
          (mkV d x * modInv (mkV d x) c - 1) -
          mkV d x * (modInv (mkV d x) c - mkV d (φ x)) := by ring
      rw [this]
      exact dvd_sub (modInv_mul_dvd _ _ hx) (dvd_mul_of_dvd_right hdiff _)
    rw [resChar_add, resChar_add, h1, h2, mul_comm]

end ResCharAndKl

section CenteringDualityFourier

variable {F : Type*} [Field F] [Fintype F]

lemma sum_centered_eq_zero {i : ℕ} (y : (Fin i → F) → ℂ) :
    let q : ℝ := (Fintype.card F : ℝ)
    let mean := (∑ v : Fin i → F, y v) / (q : ℂ) ^ i
    ∑ v : Fin i → F, (y v - mean) = 0 := by
  intro q mean
  have hcard : (Fintype.card (Fin i → F) : ℂ) = (q : ℂ) ^ i := by simp [q]
  have hqpos : (q : ℂ) ^ i ≠ 0 := by
    apply pow_ne_zero; dsimp only [q]; exact_mod_cast (Fintype.card_ne_zero (α := F))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  dsimp only [mean]; field_simp [hqpos]; ring

lemma centered_norm_sq_eq {i : ℕ} (y : (Fin i → F) → ℂ) :
    let q : ℝ := (Fintype.card F : ℝ)
    let mean := (∑ v : Fin i → F, y v) / (q : ℂ) ^ i
    ∑ v : Fin i → F, ‖y v - mean‖ ^ 2 =
      (∑ v : Fin i → F, ‖y v‖ ^ 2) - ‖∑ v : Fin i → F, y v‖ ^ 2 / q ^ i := by
  intro q mean
  have hcard_r : (Fintype.card (Fin i → F) : ℝ) = q ^ i := by simp [q]
  have hqpos_base : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hqpos : (0 : ℝ) < q ^ i := pow_pos hqpos_base i
  have hre : ∀ v : Fin i → F,
      ‖y v - mean‖ ^ 2 = ‖y v‖ ^ 2 - 2 * (y v * conj mean).re + ‖mean‖ ^ 2 := by
    intro v
    have h1 := Complex.normSq_sub (y v) mean
    simp only [← Complex.normSq_eq_norm_sq] at *
    have h2 : (y v * conj mean).re = (conj (y v) * mean).re := by
      simpa [mul_comm] using (Complex.conj_re (y v * conj mean)).symm
    linarith [h1, h2]
  simp_rw [hre]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard_r]
  have hsum_re : ∑ v : Fin i → F, 2 * (y v * conj mean).re =
      2 * ((∑ v : Fin i → F, y v) * conj mean).re := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul]
  rw [hsum_re]
  have hmean_norm : ‖mean‖ ^ 2 = ‖∑ v : Fin i → F, y v‖ ^ 2 / (q ^ i) ^ 2 := by
    dsimp only [mean]
    rw [norm_div, norm_pow, div_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hqpos_base)]
  have hcross : ((∑ v : Fin i → F, y v) * conj mean).re =
      ‖∑ v : Fin i → F, y v‖ ^ 2 / q ^ i := by
    dsimp only [mean]
    rw [map_div₀, map_pow, mul_div_assoc', Complex.mul_conj]
    have hc : conj (q : ℂ) = (q : ℂ) := by simp [q]
    rw [hc]
    have hcast : ((q : ℂ) ^ i) = ((q ^ i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_div]
    rw [Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  rw [hcross, hmean_norm]
  field_simp [ne_of_gt hqpos]; ring

lemma centered_norm_sq_le {i : ℕ} (y : (Fin i → F) → ℂ) :
    let q : ℝ := (Fintype.card F : ℝ)
    let mean := (∑ v : Fin i → F, y v) / (q : ℂ) ^ i
    ∑ v : Fin i → F, ‖y v - mean‖ ^ 2 ≤ ∑ v : Fin i → F, ‖y v‖ ^ 2 := by
  intro q mean
  rw [centered_norm_sq_eq]
  have hnn : 0 ≤ ‖∑ v : Fin i → F, y v‖ ^ 2 / q ^ i :=
    div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  linarith

lemma centered_add_const {i : ℕ} (y : (Fin i → F) → ℂ) (κ : ℂ) :
    let q : ℝ := (Fintype.card F : ℝ)
    let y' : (Fin i → F) → ℂ := fun v => y v + κ
    ∀ v : Fin i → F,
      y' v - (∑ w, y' w) / (q : ℂ) ^ i = y v - (∑ w, y w) / (q : ℂ) ^ i := by
  intro q y' v
  have hcard : (Fintype.card (Fin i → F) : ℂ) = (q : ℂ) ^ i := by simp [q]
  have hqne : (q : ℂ) ^ i ≠ 0 :=
    pow_ne_zero i (by dsimp only [q]; exact_mod_cast (Fintype.card_ne_zero (α := F)))
  have hsum : ∑ w : Fin i → F, y' w = (∑ w, y w) + (q : ℂ) ^ i * κ := by
    simp [y', q, Finset.sum_add_distrib, Finset.sum_const]
  rw [hsum, add_div, mul_div_cancel_left₀ _ hqne]
  dsimp only [y']; ring

omit [Fintype F] in
lemma modByMonic_sum_aux {ι : Type*} (s : Finset ι) (g : ι → F[X]) (c : F[X]) :
    (∑ t ∈ s, g t) %ₘ c = ∑ t ∈ s, (g t %ₘ c) := by
  induction s using Finset.cons_induction with
  | empty => simp [Polynomial.zero_modByMonic]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Polynomial.add_modByMonic, ih]

omit [Fintype F] in
lemma modByMonic_C_mul_aux (x : F) (p c : F[X]) (hcm : c.Monic) :
    (Polynomial.C x * p) %ₘ c = Polynomial.C x * (p %ₘ c) := by
  have hdiv : Polynomial.C x * (p %ₘ c) + c * (Polynomial.C x * (p /ₘ c)) =
      Polynomial.C x * p := by
    have := Polynomial.modByMonic_add_div p c
    calc Polynomial.C x * (p %ₘ c) + c * (Polynomial.C x * (p /ₘ c))
        = Polynomial.C x * (p %ₘ c + c * (p /ₘ c)) := by ring
      _ = Polynomial.C x * p := by rw [this]
  have hlt : (Polynomial.C x * (p %ₘ c)).degree < c.degree := by
    by_cases hx : x = 0
    · rw [hx, map_zero, zero_mul, Polynomial.degree_zero]
      exact lt_of_le_of_lt (bot_le : (⊥ : WithBot ℕ) ≤ (p %ₘ c).degree)
        (Polynomial.degree_modByMonic_lt p hcm)
    · rw [Polynomial.degree_mul, Polynomial.degree_C hx, zero_add]
      exact Polynomial.degree_modByMonic_lt p hcm
  exact (Polynomial.div_modByMonic_unique _ _ hcm ⟨hdiv, hlt⟩).2

/-- Linearity of `dig` dot product: `∑ t, u t * dig k c a t = ((mkV k u * a) %ₘ c).coeff (deg c - 1)`. -/
lemma sum_mul_dig (k : ℕ) (c a : F[X]) (hcm : c.Monic) (u : Fin k → F) :
    ∑ t : Fin k, u t * dig k c a t = ((mkV k u * a) %ₘ c).coeff (c.natDegree - 1) := by
  unfold dig mkV
  rw [Finset.sum_mul, modByMonic_sum_aux]
  change _ = Polynomial.lcoeff F (c.natDegree - 1) (∑ t : Fin k, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Polynomial.lcoeff_apply, mul_assoc, modByMonic_C_mul_aux _ _ _ hcm, Polynomial.coeff_C_mul]

/-- Character orthogonality on `Fin k → F` for any nontrivial additive character `ψ`. -/
lemma addChar_sum_eq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {k : ℕ} (u : Fin k → F) :
    ∑ v : Fin k → F, ψ (∑ t : Fin k, u t * v t) =
      if u = 0 then (Fintype.card F : ℂ) ^ k else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp
  · rw [if_neg hu]
    have ⟨t₀, ht₀⟩ : ∃ t₀ : Fin k, u t₀ ≠ 0 := by
      by_contra h; push_neg at h; exact hu (funext h)
    have ⟨x₀, hx₀⟩ : ∃ x₀ : F, ψ x₀ ≠ 1 := by
      by_contra h; push_neg at h; apply hψ; ext x; exact h x
    let shift : Fin k → F := Function.update 0 t₀ ((u t₀)⁻¹ * x₀)
    have hdot_shift : ∀ v : Fin k → F,
        ∑ t : Fin k, u t * (v t + shift t) = (∑ t : Fin k, u t * v t) + x₀ := by
      intro v
      have : ∑ t : Fin k, u t * shift t = x₀ := by
        rw [Finset.sum_eq_single t₀]
        · simp [shift, ht₀]
        · intro b _ hb; simp [shift, hb]
        · simp
      calc ∑ t : Fin k, u t * (v t + shift t)
          = ∑ t : Fin k, (u t * v t + u t * shift t) := by
            apply Finset.sum_congr rfl; intro t _; ring
        _ = (∑ t : Fin k, u t * v t) + ∑ t : Fin k, u t * shift t := Finset.sum_add_distrib
        _ = (∑ t : Fin k, u t * v t) + x₀ := by rw [this]
    have hinv : ψ x₀ * ∑ v : Fin k → F, ψ (∑ t : Fin k, u t * v t) =
        ∑ v : Fin k → F, ψ (∑ t : Fin k, u t * v t) := by
      rw [Finset.mul_sum]
      calc ∑ v : Fin k → F, ψ x₀ * ψ (∑ t : Fin k, u t * v t)
          = ∑ v : Fin k → F, ψ (∑ t : Fin k, u t * (v t + shift t)) := by
            apply Finset.sum_congr rfl
            intro v _
            rw [hdot_shift, AddChar.map_add_eq_mul, mul_comm]
        _ = ∑ v : Fin k → F, ψ (∑ t : Fin k, u t * v t) := by
            exact Fintype.sum_equiv (Equiv.addRight shift) _ _ (fun _ => rfl)
    have hsub : (ψ x₀ - 1) * ∑ v : Fin k → F, ψ (∑ t : Fin k, u t * v t) = 0 := by
      rw [sub_mul, one_mul, hinv, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hx₀)

/-- Fourier transform of a function `g : (Fin k → F) → ℂ` along `ψ`. -/
noncomputable def ft (ψ : AddChar F ℂ) {k : ℕ} (g : (Fin k → F) → ℂ) (u : Fin k → F) : ℂ :=
  ∑ v : Fin k → F, ψ (∑ t : Fin k, u t * v t) * g v

/-- Exact Parseval identity: `∑ u ‖ft ψ g u‖^2 = q^k * ∑ v ‖g v‖^2`. -/
lemma parseval_eq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {k : ℕ} (g : (Fin k → F) → ℂ) :
    ∑ u : Fin k → F, ‖ft ψ g u‖ ^ 2 =
      (Fintype.card F : ℝ) ^ k * ∑ v : Fin k → F, ‖g v‖ ^ 2 := by
  have hC : ((∑ u : Fin k → F, ‖ft ψ g u‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card F : ℝ) ^ k * ∑ v : Fin k → F, ‖g v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ u : Fin k → F, (‖ft ψ g u‖ : ℂ) ^ 2 = ft ψ g u * conj (ft ψ g u) := by
      intro u; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hterm, ft, map_sum, map_mul, addChar_conj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ v₁ : Fin k → F, ∑ v₂ : Fin k → F,
        (∑ u : Fin k → F, ψ (∑ t : Fin k, u t * (v₁ t - v₂ t))) * (g v₁ * conj (g v₂))
    · apply Finset.sum_congr rfl
      intro v₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v₂ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      have harg : (∑ t : Fin k, u t * v₁ t) + -(∑ t : Fin k, u t * v₂ t) =
          ∑ t : Fin k, u t * (v₁ t - v₂ t) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t _; ring
      calc ψ (∑ t, u t * v₁ t) * g v₁ * (ψ (-(∑ t, u t * v₂ t)) * conj (g v₂))
          = (ψ (∑ t, u t * v₁ t) * ψ (-(∑ t, u t * v₂ t))) * (g v₁ * conj (g v₂)) := by ring
        _ = ψ (∑ t, u t * (v₁ t - v₂ t)) * (g v₁ * conj (g v₂)) := by
            rw [← AddChar.map_add_eq_mul, harg]
    · apply Finset.sum_congr rfl
      intro v₁ _
      have hsum_v2 : ∀ v₂ : Fin k → F,
          ∑ u : Fin k → F, ψ (∑ t : Fin k, u t * (v₁ t - v₂ t)) =
            if v₁ - v₂ = 0 then (Fintype.card F : ℂ) ^ k else 0 := by
        intro v₂
        have : ∀ u : Fin k → F,
            ∑ t : Fin k, u t * (v₁ t - v₂ t) = ∑ t : Fin k, (v₁ - v₂) t * u t := by
          intro u; apply Finset.sum_congr rfl; intro t _; simp [mul_comm]
        simp_rw [this]
        exact addChar_sum_eq ψ hψ (v₁ - v₂)
      simp_rw [hsum_v2]
      rw [Finset.sum_eq_single v₁]
      · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro v₂ _ hne
        have : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        simp [this]
      · simp
  exact_mod_cast hC

/-- Exact Fourier centering identity:
`∑ v ‖y v - mean‖^2 = q^(-i) * ∑ u ≠ 0, ‖ft ψ y u‖^2`. -/
lemma centered_norm_sq_eq_fourier (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {i : ℕ}
    (y : (Fin i → F) → ℂ) :
    let q : ℝ := (Fintype.card F : ℝ)
    let mean := (∑ v : Fin i → F, y v) / (q : ℂ) ^ i
    ∑ v : Fin i → F, ‖y v - mean‖ ^ 2 =
      (∑ u ∈ (Finset.univ : Finset (Fin i → F)).erase 0, ‖ft ψ y u‖ ^ 2) / q ^ i := by
  intro q mean
  have hqpos : (0 : ℝ) < q ^ i := pow_pos (by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)) i
  have hp := parseval_eq ψ hψ y
  have hsplit : ∑ u : Fin i → F, ‖ft ψ y u‖ ^ 2 =
      ‖ft ψ y 0‖ ^ 2 + ∑ u ∈ (Finset.univ : Finset (Fin i → F)).erase 0, ‖ft ψ y u‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin i → F))]
  have hft0 : ft ψ y 0 = ∑ v : Fin i → F, y v := by simp [ft]
  rw [centered_norm_sq_eq, eq_div_iff (ne_of_gt hqpos)]
  rw [hsplit, hft0] at hp
  dsimp only [q] at *
  field_simp [ne_of_gt hqpos]
  linarith [hp]

/-- Complete Kloosterman/Ramanujan incidence sum `S(u, w)` appearing in the Fourier matrix. -/
noncomputable def KloostermanIncSum (ψ : AddChar F ℂ) (Q H : F[X]) (d i j : ℕ)
    (u : Fin i → F) (w : Fin j → F) : ℂ :=
  ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
    ∑ a : Fin d → F, ∑ e : Fin d → F,
      if mkM d c ∣ mkV d a * mkV d e - H
      then ψ (((mkV i u * mkV d a + mkV j w * mkV d e) %ₘ mkM d c).coeff (d - 1))
      else 0

/-- Exact Fourier matrix identity:
`ft ψ (T Q H d i j f) u = q^(-j) * ∑ w, KloostermanIncSum ψ Q H d i j u w * ft ψ (neg f) w`. -/
lemma fourier_T_eq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q H : F[X]) (d i j : ℕ)
    (f : (Fin j → F) → ℂ) (u : Fin i → F) :
    ft ψ (T Q H d i j f) u =
      (∑ w : Fin j → F,
        KloostermanIncSum ψ Q H d i j u w * ft ψ f (-w)) / (Fintype.card F : ℂ) ^ j := by
  have hqne : (Fintype.card F : ℂ) ^ j ≠ 0 :=
    pow_ne_zero j (by exact_mod_cast (Fintype.card_ne_zero (α := F)))
  -- First prove Fourier inversion on `f`: `f l = q^(-j) * ∑ w, ψ(-w·l) * ft ψ f w`.
  have hinv : ∀ l : Fin j → F,
      f l = (∑ w : Fin j → F, ψ (∑ t : Fin j, (-w) t * l t) * ft ψ f w) /
        (Fintype.card F : ℂ) ^ j := by
    intro l
    rw [eq_div_iff hqne]
    simp_rw [ft, Finset.mul_sum]
    have hsum_eq : (∑ w : Fin j → F, ∑ l' : Fin j → F,
        ψ (∑ t : Fin j, (-w) t * l t) * (ψ (∑ t : Fin j, w t * l' t) * f l')) =
      ∑ l' : Fin j → F,
        (∑ w : Fin j → F, ψ (∑ t : Fin j, w t * (l' t - l t))) * f l' := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l' _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro w _
      have harg : (∑ t : Fin j, (-w) t * l t) + (∑ t : Fin j, w t * l' t) =
          ∑ t : Fin j, w t * (l' t - l t) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t _; simp; ring
      calc ψ (∑ t, (-w) t * l t) * (ψ (∑ t, w t * l' t) * f l')
          = (ψ (∑ t, (-w) t * l t) * ψ (∑ t, w t * l' t)) * f l' := by ring
        _ = ψ (∑ t, w t * (l' t - l t)) * f l' := by rw [← AddChar.map_add_eq_mul, harg]
    rw [hsum_eq]
    have hsum_l' : ∀ l' : Fin j → F,
        ∑ w : Fin j → F, ψ (∑ t : Fin j, w t * (l' t - l t)) =
          if l' - l = 0 then (Fintype.card F : ℂ) ^ j else 0 := by
      intro l'
      have : ∀ w : Fin j → F,
          ∑ t : Fin j, w t * (l' t - l t) = ∑ t : Fin j, (l' - l) t * w t := by
        intro w; apply Finset.sum_congr rfl; intro t _; simp [mul_comm]
      simp_rw [this]
      exact addChar_sum_eq ψ hψ (l' - l)
    simp_rw [hsum_l']
    rw [Finset.sum_eq_single l]
    · simp [mul_comm]
    · intro l' _ hne; simp [sub_ne_zero.mpr hne]
    · simp
  -- Re-index `w ↦ -w` in `hinv` so `f l = q^(-j) * ∑ w, ψ(w·l) * ft ψ f (-w)`.
  have hinv' : ∀ l : Fin j → F,
      f l = (∑ w : Fin j → F, ψ (∑ t : Fin j, w t * l t) * ft ψ f (-w)) /
        (Fintype.card F : ℂ) ^ j := by
    intro l
    rw [hinv l]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg (Fin j → F)) _ _ (fun w => by simp)
  -- Expand `ft ψ (T Q H d i j f) u` by collapsing the `v`-sum directly onto `dig i c a`.
  have hcollapse : ft ψ (T Q H d i j f) u =
      ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
        ∑ a : Fin d → F, ∑ e : Fin d → F,
          if mkM d c ∣ mkV d a * mkV d e - H
          then ψ (∑ t : Fin i, u t * dig i (mkM d c) (mkV d a) t) *
               f (dig j (mkM d c) (mkV d e))
          else 0 := by
    unfold ft T
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    by_cases hdvd : mkM d c ∣ mkV d a * mkV d e - H
    · rw [Finset.sum_eq_single (dig i (mkM d c) (mkV d a))]
      · simp [hdvd]
      · intro v _ hv; simp [hdvd, hv.symm]
      · simp
    · simp [hdvd]
  rw [hcollapse]
  have hrew : ∀ (c a e : Fin d → F),
      (if mkM d c ∣ mkV d a * mkV d e - H
        then ψ (∑ t : Fin i, u t * dig i (mkM d c) (mkV d a) t) *
             f (dig j (mkM d c) (mkV d e))
        else 0) =
      (if mkM d c ∣ mkV d a * mkV d e - H
        then ψ (∑ t : Fin i, u t * dig i (mkM d c) (mkV d a) t) *
             ∑ w : Fin j → F, ψ (∑ t : Fin j, w t * dig j (mkM d c) (mkV d e) t) * ft ψ f (-w)
        else 0) / (Fintype.card F : ℂ) ^ j := by
    intro c a e
    split_ifs with hdvd
    · rw [hinv' (dig j (mkM d c) (mkV d e)), mul_div_assoc']
    · simp
  simp_rw [hrew, ← Finset.sum_div]
  congr 1
  simp_rw [KloostermanIncSum, Finset.sum_mul]
  -- Swap `w` out to the front of `(c, a, e)`.
  have hswap : ∀ (c a e : Fin d → F),
      (if mkM d c ∣ mkV d a * mkV d e - H
        then ψ (∑ t : Fin i, u t * dig i (mkM d c) (mkV d a) t) *
             ∑ w : Fin j → F, ψ (∑ t : Fin j, w t * dig j (mkM d c) (mkV d e) t) * ft ψ f (-w)
        else 0) =
      ∑ w : Fin j → F,
        (if mkM d c ∣ mkV d a * mkV d e - H
          then ψ (((mkV i u * mkV d a + mkV j w * mkV d e) %ₘ mkM d c).coeff (d - 1))
          else 0) * ft ψ f (-w) := by
    intro c a e
    by_cases hdvd : mkM d c ∣ mkV d a * mkV d e - H
    · simp only [hdvd, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _
      rw [sum_mul_dig i (mkM d c) (mkV d a) (mkM_monic d c) u,
          sum_mul_dig j (mkM d c) (mkV d e) (mkM_monic d c) w,
          mkM_natDegree d c]
      rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← Polynomial.coeff_add, ← Polynomial.add_modByMonic]
    · simp [hdvd]
  simp_rw [hswap]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]

end CenteringDualityFourier

section DivisorBound

variable {F : Type*} [Field F] [Fintype F]

private lemma mem_monicDivisors_iff {H P : Polynomial F} (hH : H ≠ 0) :
    P ∈ monicDivisors H ↔ P.Monic ∧ P ∣ H := mem_monicDivisors hH

private lemma mkM_surj_of_monic (k : ℕ) (p : Polynomial F) (hm : p.Monic) (hd : p.natDegree = k) :
    ∃ c : Fin k → F, mkM k c = p := mkM_surj hm hd

lemma monicDivisors_card_mul (A B : F[X]) (hA : A ≠ 0) (hB : B ≠ 0) :
    (monicDivisors (A * B)).card ≤ (monicDivisors A).card * (monicDivisors B).card := by
  have hsub : monicDivisors (A * B) ⊆
      ((monicDivisors A) ×ˢ (monicDivisors B)).image (fun p => p.1 * p.2) := by
    intro D hD
    rw [mem_monicDivisors_iff (mul_ne_zero hA hB)] at hD
    obtain ⟨hDm, hDdvd⟩ := hD
    let d₁ := EuclideanDomain.gcd D A
    have hd₁_dvd_D : d₁ ∣ D := EuclideanDomain.gcd_dvd_left D A
    have hd₁_dvd_A : d₁ ∣ A := EuclideanDomain.gcd_dvd_right D A
    obtain ⟨d₂, hd₂_eq⟩ := hd₁_dvd_D
    -- Normalize `d₁` to be monic via `leadingCoeff⁻¹`.
    have hd₁_ne : d₁ ≠ 0 := fun h0 => hDm.ne_zero (by rw [hd₂_eq, h0, zero_mul])
    let u := d₁.leadingCoeff
    have hu : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hd₁_ne
    let p₁ := Polynomial.C u⁻¹ * d₁
    let p₂ := Polynomial.C u * d₂
    have hp₁m : p₁.Monic := by
      show (Polynomial.C u⁻¹ * d₁).leadingCoeff = 1
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hu
    have hprod : p₁ * p₂ = D := by
      show (Polynomial.C u⁻¹ * d₁) * (Polynomial.C u * d₂) = D
      rw [show (Polynomial.C u⁻¹ * d₁) * (Polynomial.C u * d₂) =
          Polynomial.C (u⁻¹ * u) * (d₁ * d₂) by rw [map_mul]; ring,
          inv_mul_cancel₀ hu, map_one, one_mul, ← hd₂_eq]
    have hp₂m : p₂.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hprod
      rw [Polynomial.leadingCoeff_mul, hp₁m.leadingCoeff, one_mul, hDm.leadingCoeff] at hlc
      exact hlc
    have hp₁_dvd_A : p₁ ∣ A := by
      obtain ⟨t, ht⟩ := hd₁_dvd_A
      exact ⟨Polynomial.C u * t, by
        show A = (Polynomial.C u⁻¹ * d₁) * (Polynomial.C u * t)
        rw [ht, show (Polynomial.C u⁻¹ * d₁) * (Polynomial.C u * t) =
            Polynomial.C (u⁻¹ * u) * (d₁ * t) by rw [map_mul]; ring,
            inv_mul_cancel₀ hu, map_one, one_mul]⟩
    -- `p₂ ∣ B` since `D = p₁ * p₂ ∣ A * B` and `gcd(p₂, A / p₁) = 1`.
    obtain ⟨A', hA'⟩ := hp₁_dvd_A
    obtain ⟨K, hK⟩ := hDdvd
    have hred : p₂ ∣ A' * B := by
      refine ⟨K, ?_⟩
      have hmul : p₁ * (A' * B) = p₁ * (p₂ * K) := by
        calc p₁ * (A' * B) = (p₁ * A') * B := by ring
          _ = A * B := by rw [← hA']
          _ = D * K := hK
          _ = p₁ * (p₂ * K) := by rw [← hprod]; ring
      exact mul_left_cancel₀ hp₁m.ne_zero hmul
    have hcop : IsCoprime p₂ A' := by
      have hgcd_dvd : ∀ g : F[X], g ∣ p₂ → g ∣ A' → IsUnit g := by
        intro g hgp₂ hgA'
        have hgp₁D : p₁ * g ∣ D := by
          rw [← hprod]; exact mul_dvd_mul_left p₁ hgp₂
        have hgp₁A : p₁ * g ∣ A := by
          rw [hA']; exact mul_dvd_mul_left p₁ hgA'
        have hpg_gcd : p₁ * g ∣ d₁ := EuclideanDomain.dvd_gcd hgp₁D hgp₁A
        have hpg_p₁ : p₁ * g ∣ p₁ := dvd_trans hpg_gcd ⟨Polynomial.C u⁻¹, by
          dsimp only [p₁]; ring⟩
        obtain ⟨s, hs⟩ := hpg_p₁
        have : g * s = 1 := mul_left_cancel₀ hp₁m.ne_zero (by simpa [mul_assoc] using hs.symm)
        exact IsUnit.of_mul_eq_one s this
      exact (EuclideanDomain.gcd_isUnit_iff (x := p₂) (y := A')).mp
        (hgcd_dvd _ (EuclideanDomain.gcd_dvd_left p₂ A') (EuclideanDomain.gcd_dvd_right p₂ A'))
    have hp₂_dvd_B : p₂ ∣ B := hcop.dvd_of_dvd_mul_left hred
    exact Finset.mem_image.mpr ⟨(p₁, p₂),
      Finset.mem_product.mpr ⟨(mem_monicDivisors_iff hA).mpr ⟨hp₁m, ⟨A', hA'⟩⟩,
        (mem_monicDivisors_iff hB).mpr ⟨hp₂m, hp₂_dvd_B⟩⟩, hprod⟩
  calc (monicDivisors (A * B)).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ ((monicDivisors A) ×ˢ (monicDivisors B)).card := Finset.card_image_le
    _ = (monicDivisors A).card * (monicDivisors B).card := Finset.card_product _ _

lemma monicDivisors_prime_pow (P : F[X]) (hP : Irreducible P) (hPm : P.Monic) (a : ℕ) :
    (monicDivisors (P ^ a)).card ≤ a + 1 := by
  have hsub : monicDivisors (P ^ a) ⊆ (Finset.range (a + 1)).image (fun k => P ^ k) := by
    intro D hD
    rw [mem_monicDivisors_iff (pow_ne_zero a hP.ne_zero)] at hD
    obtain ⟨hDm, hDdvd⟩ := hD
    obtain ⟨k, hka, hassoc⟩ := (dvd_prime_pow hP.prime a).mp hDdvd
    obtain ⟨u, hu⟩ := hassoc
    have hD_eq : D = P ^ k := by
      have hdu : (u : F[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hu_eq : (u : F[X]) = Polynomial.C (u : F[X]).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdu]; exact Polynomial.eq_C_of_natDegree_eq_zero hdu
      have hlc : (u : F[X]).leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hu
        rw [Polynomial.leadingCoeff_mul, hDm.leadingCoeff, one_mul, (hPm.pow k).leadingCoeff] at this
        exact this
      rw [← hu, hu_eq, hlc, map_one, mul_one]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hD_eq.symm⟩
  calc (monicDivisors (P ^ a)).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range (a + 1)).card := Finset.card_image_le
    _ = a + 1 := Finset.card_range _

/-- Exact divisor bound over `F[X]`: for every `ε > 0`, there is `C > 0` such that
`|monicDivisors H| ≤ C * q ^ (ε * H.natDegree)` for every nonzero `H ∈ F[X]`. -/
theorem poly_divisor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : F[X], H ≠ 0 →
      ((monicDivisors H).card : ℝ) ≤
        C * ((Fintype.card F : ℝ)) ^ (ε * (H.natDegree : ℝ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    have : 2 ≤ Fintype.card F := Fintype.one_lt_card
    dsimp only [q]; exact_mod_cast this
  have hqpos : 0 < q := by linarith
  have hqlog : 0 < Real.log q := Real.log_pos (by linarith)
  let B : ℕ := Nat.ceil (1 / ε)
  have hone_le_prod : ∀ (s : Finset F[X]) (g : F[X] → ℝ),
      (∀ P ∈ s, 1 ≤ g P) → 1 ≤ ∏ P ∈ s, g P := by
    intro s g hg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le
        (hg a (Finset.mem_cons_self a s))
        (ih (fun P hP => hg P (Finset.mem_cons_of_mem hP)))
  have hprod_sub : ∀ (s t : Finset F[X]) (g : F[X] → ℝ),
      s ⊆ t → (∀ P ∈ t, 1 ≤ g P) → ∏ P ∈ s, g P ≤ ∏ P ∈ t, g P := by
    intro s t g hst hg
    have hsplit : ∏ P ∈ t, g P = (∏ P ∈ s, g P) * (∏ P ∈ t \ s, g P) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hst]
    rw [hsplit]
    have hs_nn : 0 ≤ ∏ P ∈ s, g P :=
      le_trans zero_le_one (hone_le_prod s g (fun P hP => hg P (hst hP)))
    have hd_ge1 : 1 ≤ ∏ P ∈ t \ s, g P :=
      hone_le_prod (t \ s) g (fun P hP => hg P (Finset.mem_sdiff.mp hP).1)
    nlinarith
  let smallPolys : Finset F[X] :=
    (Finset.range B).biUnion (fun k => (Finset.univ : Finset (Fin k → F)).image (mkM k))
  let factorBound : F[X] → ℝ := fun P =>
    if h : P.Monic ∧ 0 < P.natDegree ∧ P.natDegree < B then
      1 + 1 / (ε * (P.natDegree : ℝ) * Real.log q)
    else 1
  have hfactor_ge1 : ∀ P : F[X], 1 ≤ factorBound P := by
    intro P; unfold factorBound
    split_ifs with h
    · have hdp : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast h.2.1
      linarith [div_pos zero_lt_one (mul_pos (mul_pos hε hdp) hqlog)]
    · exact le_rfl
  let C : ℝ := ∏ P ∈ smallPolys, factorBound P
  have hC_ge1 : 1 ≤ C := hone_le_prod smallPolys factorBound (fun P _ => hfactor_ge1 P)
  refine ⟨C, by linarith, ?_⟩
  suffices hsharp : ∀ H : F[X], H ≠ 0 →
      ((monicDivisors H).card : ℝ) ≤
        (∏ P ∈ smallPolys.filter (fun P => P ∣ H), factorBound P) *
          q ^ (ε * (H.natDegree : ℝ)) by
    intro H hH
    calc ((monicDivisors H).card : ℝ)
        ≤ (∏ P ∈ smallPolys.filter (fun P => P ∣ H), factorBound P) *
            q ^ (ε * (H.natDegree : ℝ)) := hsharp H hH
      _ ≤ C * q ^ (ε * (H.natDegree : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hqpos) _)
          exact hprod_sub _ _ factorBound (Finset.filter_subset _ _) (fun P _ => hfactor_ge1 P)
  intro H
  induction hdeg : H.natDegree using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    intro hH
    by_cases h0 : n = 0
    · -- `H` is a nonzero constant, only monic divisor is `1`.
      have hcard1 : (monicDivisors H).card ≤ 1 := by
        have hsub : monicDivisors H ⊆ {1} := by
          intro D hD
          rw [mem_monicDivisors_iff hH] at hD
          have hd0 : D.natDegree = 0 := by
            have := Polynomial.natDegree_le_of_dvd hD.2 hH; omega
          have hDeq : D = Polynomial.C D.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hd0]; exact Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [Finset.mem_singleton, hDeq, hD.1.leadingCoeff, map_one]
        simpa using Finset.card_le_card hsub
      have hp1 : 1 ≤ ∏ P ∈ smallPolys.filter (fun P => P ∣ H), factorBound P :=
        hone_le_prod _ factorBound (fun P _ => hfactor_ge1 P)
      calc ((monicDivisors H).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        _ = 1 * 1 := by ring
        _ ≤ _ * q ^ (ε * (n : ℝ)) := by
            rw [h0]; simpa using hp1
    · -- Extract an irreducible factor `P₀` of `H`, normalize to monic `P`, factor out `P ^ a`.
      have hnotu : ¬ IsUnit H := by
        intro hu
        exact h0 (hdeg.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
      obtain ⟨P₀, hP₀irr, hP₀dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hH
      have hP₀ne : P₀ ≠ 0 := hP₀irr.ne_zero
      let P : F[X] := Polynomial.C P₀.leadingCoeff⁻¹ * P₀
      have hPm : P.Monic := by
        show (Polynomial.C P₀.leadingCoeff⁻¹ * P₀).leadingCoeff = 1
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP₀ne)
      have hPirr : Irreducible P := by
        have hlc_ne : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀ne
        have huC : IsUnit (Polynomial.C P₀.leadingCoeff⁻¹ : F[X]) :=
          (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne)).map Polynomial.C
        obtain ⟨u, hu⟩ := huC
        have hassoc : Associated P₀ P := ⟨u, by dsimp only [P]; rw [hu, mul_comm]⟩
        exact hassoc.irreducible hP₀irr
      have hPpos : 0 < P.natDegree := by
        by_contra hle; push Not at hle
        have hd0 : P.natDegree = 0 := by omega
        have hunit : IsUnit P := by
          have hc0 : P.coeff 0 = 1 := by
            have := hPm.leadingCoeff; rwa [Polynomial.leadingCoeff, hd0] at this
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc0, map_one]
          exact isUnit_one
        exact hPirr.not_isUnit hunit
      have hPdvd : P ∣ H := by
        obtain ⟨t, ht⟩ := hP₀dvd
        refine ⟨Polynomial.C P₀.leadingCoeff * t, ?_⟩
        rw [ht]
        dsimp only [P]
        calc P₀ * t = Polynomial.C (P₀.leadingCoeff⁻¹ * P₀.leadingCoeff) * (P₀ * t) := by
              rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP₀ne), map_one, one_mul]
          _ = Polynomial.C P₀.leadingCoeff⁻¹ * P₀ * (Polynomial.C P₀.leadingCoeff * t) := by
              rw [map_mul]; ring
      -- Find maximal `a ≥ 1` such that `P ^ a ∣ H`.
      let exps := (Finset.range (H.natDegree + 1)).filter (fun k => P ^ k ∣ H)
      have hexps_ne : exps.Nonempty := ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Polynomial.natDegree_le_of_dvd hPdvd hH; omega),
          by simpa using hPdvd⟩⟩
      let a := exps.max' hexps_ne
      have ha_mem : a ∈ exps := Finset.max'_mem exps hexps_ne
      have hPa_dvd : P ^ a ∣ H := (Finset.mem_filter.mp ha_mem).2
      have ha_pos : 1 ≤ a := Finset.le_max' exps 1
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := Polynomial.natDegree_le_of_dvd hPdvd hH; omega), by simpa using hPdvd⟩)
      obtain ⟨H', hH'_eq⟩ := hPa_dvd
      have hH'_ne : H' ≠ 0 := fun hzero => hH (by rw [hH'_eq, hzero, mul_zero])
      have hP_ndvd_H' : ¬ (P ∣ H') := by
        intro hd
        obtain ⟨t, ht⟩ := hd
        have hPa1 : P ^ (a + 1) ∣ H := ⟨t, by rw [hH'_eq, ht, pow_succ]; ring⟩
        have hdeg_le : (a + 1) * P.natDegree ≤ H.natDegree := by
          have := Polynomial.natDegree_le_of_dvd hPa1 hH
          rw [Polynomial.natDegree_pow] at this; exact this
        have ha1_le : a + 1 ≤ H.natDegree := by
          calc a + 1 = (a + 1) * 1 := (mul_one _).symm
            _ ≤ (a + 1) * P.natDegree := Nat.mul_le_mul_left _ hPpos
            _ ≤ H.natDegree := hdeg_le
        have hle := Finset.le_max' exps (a + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPa1⟩)
        omega
      have hdeg_split : H.natDegree = a * P.natDegree + H'.natDegree := by
        rw [hH'_eq, Polynomial.natDegree_mul (pow_ne_zero a hPm.ne_zero) hH'_ne,
            Polynomial.natDegree_pow]
      have hH'_lt : H'.natDegree < n := by
        rw [← hdeg, hdeg_split]
        have : 1 ≤ a * P.natDegree := Nat.mul_pos ha_pos hPpos
        omega
      -- Apply IH to `H'` and prime power bound to `P ^ a`.
      have hih := ih H'.natDegree hH'_lt H' rfl hH'_ne
      have hmul_div : ((monicDivisors H).card : ℝ) ≤
          ((monicDivisors (P ^ a)).card : ℝ) * ((monicDivisors H').card : ℝ) := by
        rw [hH'_eq]; exact_mod_cast monicDivisors_card_mul (P ^ a) H' (pow_ne_zero a hPm.ne_zero) hH'_ne
      have hpa_card : ((monicDivisors (P ^ a)).card : ℝ) ≤ (a + 1 : ℝ) := by
        exact_mod_cast monicDivisors_prime_pow P hPirr hPm a
      -- Bound `(a + 1) ≤ factorBound P * q ^ (ε * a * P.natDegree)`.
      have hpa_bound : (a + 1 : ℝ) ≤
          factorBound P * q ^ (ε * (a : ℝ) * (P.natDegree : ℝ)) := by
        by_cases hltB : P.natDegree < B
        · have hfb : factorBound P = 1 + 1 / (ε * (P.natDegree : ℝ) * Real.log q) := by
            unfold factorBound; rw [dif_pos ⟨hPm, hPpos, hltB⟩]
          rw [hfb]
          let δ : ℝ := ε * (P.natDegree : ℝ) * Real.log q
          have hdp : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast hPpos
          have hδ : 0 < δ := mul_pos (mul_pos hε hdp) hqlog
          have hexp : q ^ (ε * (a : ℝ) * (P.natDegree : ℝ)) = Real.exp ((a : ℝ) * δ) := by
            rw [Real.rpow_def_of_pos hqpos]; congr 1; ring
          rw [hexp]
          have hlin : (a : ℝ) * δ ≤ Real.exp ((a : ℝ) * δ) := by
            linarith [Real.add_one_le_exp ((a : ℝ) * δ)]
          have h1 : (1 : ℝ) ≤ Real.exp ((a : ℝ) * δ) :=
            Real.one_le_exp (mul_nonneg (Nat.cast_nonneg a) (le_of_lt hδ))
          have h2 : (a : ℝ) ≤ (1 / δ) * Real.exp ((a : ℝ) * δ) := by
            calc (a : ℝ) = (1 / δ) * ((a : ℝ) * δ) := by field_simp [ne_of_gt hδ]
              _ ≤ (1 / δ) * Real.exp ((a : ℝ) * δ) :=
                mul_le_mul_of_nonneg_left hlin (le_of_lt (div_pos zero_lt_one hδ))
          linarith
        · have hgeB : (1 / ε : ℝ) ≤ (P.natDegree : ℝ) := by
            have h1 : B ≤ P.natDegree := not_lt.mp hltB
            calc (1 / ε : ℝ) ≤ (B : ℝ) := Nat.le_ceil (1 / ε)
              _ ≤ (P.natDegree : ℝ) := by exact_mod_cast h1
          have h1_le : (1 : ℝ) ≤ ε * (P.natDegree : ℝ) := by
            have := mul_le_mul_of_nonneg_left hgeB (le_of_lt hε)
            rwa [mul_one_div_cancel (ne_of_gt hε)] at this
          have h2_le_pow : (2 : ℝ) ^ a ≤ q ^ (ε * (a : ℝ) * (P.natDegree : ℝ)) := by
            calc (2 : ℝ) ^ a ≤ q ^ a := pow_le_pow_left₀ (by norm_num) hq2 a
              _ = q ^ ((a : ℝ)) := (Real.rpow_natCast q a).symm
              _ ≤ q ^ (ε * (a : ℝ) * (P.natDegree : ℝ)) := by
                  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
                  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
                  nlinarith
          have hap1 : (a + 1 : ℝ) ≤ (2 : ℝ) ^ a := by
            have hnat : a + 1 ≤ 2 ^ a := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := a))
            exact_mod_cast hnat
          have hfb1 : factorBound P = 1 := by
            unfold factorBound; rw [dif_neg (fun h => hltB h.2.2)]
          rw [hfb1, one_mul]
          linarith
      -- Relate the `smallPolys` product for `H'` and `H`.
      have hprod_le : (if P.natDegree < B then factorBound P else 1) *
          ∏ Q ∈ smallPolys.filter (fun Q => Q ∣ H'), factorBound Q ≤
          ∏ Q ∈ smallPolys.filter (fun Q => Q ∣ H), factorBound Q := by
        have hsub : smallPolys.filter (fun Q => Q ∣ H') ⊆ smallPolys.filter (fun Q => Q ∣ H) := by
          intro Q hQ
          rw [Finset.mem_filter] at hQ ⊢
          exact ⟨hQ.1, dvd_trans hQ.2 ⟨P ^ a, by rw [hH'_eq, mul_comm]⟩⟩
        by_cases hltB : P.natDegree < B
        · rw [if_pos hltB]
          have hP_in_H : P ∈ smallPolys.filter (fun Q => Q ∣ H) := by
            refine Finset.mem_filter.mpr ⟨?_, hPdvd⟩
            unfold smallPolys
            refine Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr hltB, ?_⟩
            obtain ⟨c, hc⟩ := mkM_surj_of_monic P.natDegree P hPm rfl
            exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
          have hP_notin_H' : P ∉ smallPolys.filter (fun Q => Q ∣ H') := by
            intro hmem; exact hP_ndvd_H' (Finset.mem_filter.mp hmem).2
          have hsub_erase : smallPolys.filter (fun Q => Q ∣ H') ⊆
              (smallPolys.filter (fun Q => Q ∣ H)).erase P :=
            Finset.subset_erase.mpr ⟨hsub, hP_notin_H'⟩
          rw [← Finset.mul_prod_erase _ _ hP_in_H]
          exact mul_le_mul_of_nonneg_left
            (hprod_sub _ _ factorBound hsub_erase (fun Q _ => hfactor_ge1 Q))
            (by linarith [hfactor_ge1 P])
        · rw [if_neg hltB, one_mul]
          exact hprod_sub _ _ factorBound hsub (fun Q _ => hfactor_ge1 Q)
      have hfb_if : factorBound P = if P.natDegree < B then factorBound P else 1 := by
        by_cases hltB : P.natDegree < B
        · simp [hltB]
        · unfold factorBound; simp [hltB]
      calc ((monicDivisors H).card : ℝ)
          ≤ ((monicDivisors (P ^ a)).card : ℝ) * ((monicDivisors H').card : ℝ) := hmul_div
        _ ≤ (a + 1 : ℝ) * ((monicDivisors H').card : ℝ) :=
            mul_le_mul_of_nonneg_right hpa_card (Nat.cast_nonneg _)
        _ ≤ (factorBound P * q ^ (ε * (a : ℝ) * (P.natDegree : ℝ))) *
            ((∏ Q ∈ smallPolys.filter (fun Q => Q ∣ H'), factorBound Q) *
              q ^ (ε * (H'.natDegree : ℝ))) :=
            mul_le_mul hpa_bound hih (Nat.cast_nonneg _)
              (mul_nonneg (by linarith [hfactor_ge1 P]) (Real.rpow_nonneg (le_of_lt hqpos) _))
        _ = (factorBound P * ∏ Q ∈ smallPolys.filter (fun Q => Q ∣ H'), factorBound Q) *
            (q ^ (ε * (a : ℝ) * (P.natDegree : ℝ)) * q ^ (ε * (H'.natDegree : ℝ))) := by ring
        _ = ((if P.natDegree < B then factorBound P else 1) *
              ∏ Q ∈ smallPolys.filter (fun Q => Q ∣ H'), factorBound Q) *
            q ^ (ε * (H.natDegree : ℝ)) := by
            rw [← hfb_if, ← Real.rpow_add hqpos]
            congr 2
            have : (H.natDegree : ℝ) = (a : ℝ) * (P.natDegree : ℝ) + (H'.natDegree : ℝ) := by
              exact_mod_cast hdeg_split
            rw [this]; ring
        _ ≤ (∏ Q ∈ smallPolys.filter (fun Q => Q ∣ H), factorBound Q) *
            q ^ (ε * (n : ℝ)) := by
            rw [← hdeg]
            exact mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg (le_of_lt hqpos) _)

end DivisorBound

section B0AndTemperedReduction

variable {F : Type*} [Field F] [Fintype F]

/-- Explicit tempered automorphic Hecke operator norm hypothesis (the exact minimal input
supplied by Drinfeld 1983 + Harish-Chandra `Ξ`-function + `K_1(1)` horocycle factorization):
for every odd finite field `F`, there exists `C_spec(F) > 0` such that the centered cusp
incidence operator `M = (I - q^{-i} 1 1*) T` satisfies
`‖M‖_{2→2}^2 ≤ C_spec(F) * (1 + d)^2 * |monicDivisors H|^2 * q^(A + (i-r)_+ - (i-r)_+)`.
Concretely, factoring through `M_i(Q) ≤ q^5 q^{(i-r)_+}`, `M_j(Q) ≤ q^5 q^{(j-r)_+}`, and
`‖H_f(H) ⊗ H_∞(w_m)|_{L^2_0}‖ ≤ C_∞(F) * (m + 1) * τ(H) * q^{(m + deg H)/2}` with `m = 2d - i - j - deg H`
yields the exact exponent `A = 2d - min(i, r) - min(j, r)`. -/
def TemperedHeckeHypothesis : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) →
    ∃ C_inf : ℝ, 0 < C_inf ∧
      ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
        H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
        ∀ f : (Fin j → F) → ℂ,
          let q : ℝ := (Fintype.card F : ℝ)
          let m : ℕ := 2 * d - i - j - H.natDegree
          let y := T (mkM r Q) H d i j f
          let mean := (∑ v, y v) / (q : ℂ) ^ i
          let Mi : ℝ := q ^ 5 * q ^ (i - r)
          let Mj : ℝ := q ^ 5 * q ^ (j - r)
          ∑ v, ‖y v - mean‖ ^ 2 ≤
            Mi * Mj * (C_inf * (m + 1 : ℝ) * ((monicDivisors H).card : ℝ) *
              q ^ (((m + H.natDegree : ℕ) : ℝ) / 2)) ^ 2 * ∑ l : Fin j → F, ‖f l‖ ^ 2

/-- Clean assembly: `TemperedHeckeHypothesis` + unconditional `poly_divisor_bound`
+ unconditional polynomial-absorption imply the exact frozen `OddspecCuspIncidenceStmt`. -/
theorem oddspecCuspIncidence_of_tempered (hTemp : TemperedHeckeHypothesis) :
    OddspecCuspIncidenceStmt := by
  classical
  intro F _ _ hodd q mkV' mkM' dig' T' ε hε
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hqpos : 0 < q := by linarith
  have hqlog : 0 < Real.log q := Real.log_pos (by linarith)
  obtain ⟨C_inf, hC_inf, hSpec⟩ := hTemp F hodd
  obtain ⟨C_div, hC_div, hDiv⟩ := poly_divisor_bound (F := F) (ε / 4) (by linarith)
  let δ : ℝ := (ε / 2) * Real.log q
  have hδ : 0 < δ := mul_pos (by linarith) hqlog
  let C_poly : ℝ := (1 + 2 / δ) ^ 2
  have hpoly : ∀ d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 2 ≤ C_poly * q ^ (ε * (d : ℝ)) := by
    intro d
    have h1 : (1 : ℝ) ≤ Real.exp ((d : ℝ) * δ) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg d) (le_of_lt hδ))
    have h2 : (d : ℝ) ≤ (1 / δ) * Real.exp ((d : ℝ) * δ) := by
      have hlin : (d : ℝ) * δ ≤ Real.exp ((d : ℝ) * δ) := by
        linarith [Real.add_one_le_exp ((d : ℝ) * δ)]
      calc (d : ℝ) = (1 / δ) * ((d : ℝ) * δ) := by field_simp [ne_of_gt hδ]
        _ ≤ (1 / δ) * Real.exp ((d : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hlin (le_of_lt (div_pos zero_lt_one hδ))
    have hlin2 : ((2 * d + 1 : ℕ) : ℝ) ≤ (1 + 2 / δ) * Real.exp ((d : ℝ) * δ) := by
      have h2' : 2 * (d : ℝ) ≤ (2 / δ) * Real.exp ((d : ℝ) * δ) := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
        calc 2 * (d : ℝ) ≤ 2 * ((1 / δ) * Real.exp ((d : ℝ) * δ)) := this
          _ = (2 / δ) * Real.exp ((d : ℝ) * δ) := by ring
      push_cast; linarith
    calc ((2 * d + 1 : ℕ) : ℝ) ^ 2
        ≤ ((1 + 2 / δ) * Real.exp ((d : ℝ) * δ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hlin2 2
      _ = C_poly * Real.exp (2 * ((d : ℝ) * δ)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
      _ = C_poly * q ^ (ε * (d : ℝ)) := by
          congr 1; rw [Real.rpow_def_of_pos hqpos]; congr 1; dsimp only [δ]; ring
  let C : ℝ := q ^ 10 * C_inf ^ 2 * C_poly * C_div ^ 2
  refine ⟨C, by positivity, ?_⟩
  intro r d i j Q H hH hcop hr hi hbound f
  let m : ℕ := 2 * d - i - j - H.natDegree
  have hm_add : m + H.natDegree = 2 * d - i - j := by omega
  have hm_le : m + 1 ≤ 2 * d + 1 := by omega
  have hdegH_le : (H.natDegree : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast (by omega : H.natDegree ≤ 2 * d)
  have hbase := hSpec r d i j Q H hH hcop hr hi hbound f
  have hdivH := hDiv H hH
  have hm1_bound : (m + 1 : ℝ) ^ 2 ≤ C_poly * q ^ (ε * (d : ℝ)) :=
    le_trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le) 2) (hpoly d)
  have hdiv_bound : ((monicDivisors H).card : ℝ) ^ 2 ≤ C_div ^ 2 * q ^ (ε * (d : ℝ)) := by
    calc ((monicDivisors H).card : ℝ) ^ 2
        ≤ (C_div * q ^ ((ε / 4) * (H.natDegree : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdivH 2
      _ = C_div ^ 2 * q ^ ((ε / 2) * (H.natDegree : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul (le_of_lt hqpos)]
          congr 2; ring
      _ ≤ C_div ^ 2 * q ^ (ε * (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hsq_half : (q ^ (((m + H.natDegree : ℕ) : ℝ) / 2)) ^ 2 =
      q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ)) := by
    rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul (le_of_lt hqpos)]
    congr 1
    have hnat : ((m + H.natDegree : ℕ) : ℝ) = 2 * (d : ℝ) - (i : ℝ) - (j : ℝ) := by
      rw [hm_add]
      have hsub1 : (2 * d - i - j : ℕ) + i + j = 2 * d := by omega
      have hR : ((2 * d - i - j : ℕ) : ℝ) + (i : ℝ) + (j : ℝ) = 2 * (d : ℝ) := by
        exact_mod_cast hsub1
      linarith
    linarith
  have hexp_combine :
      q ^ (i - r) * q ^ (j - r) * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ)) *
        q ^ (ε * (d : ℝ)) * q ^ (ε * (d : ℝ)) =
      q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) +
        2 * ε * (d : ℝ)) := by
    rw [← Real.rpow_natCast q (i - r), ← Real.rpow_natCast q (j - r)]
    simp only [← Real.rpow_add hqpos]
    congr 1; ring
  have hcoeff :
      (q ^ 5 * q ^ (i - r)) * (q ^ 5 * q ^ (j - r)) *
        (C_inf * (m + 1 : ℝ) * ((monicDivisors H).card : ℝ) *
          q ^ (((m + H.natDegree : ℕ) : ℝ) / 2)) ^ 2 ≤
      C * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) +
        2 * ε * (d : ℝ)) := by
    have hrearr :
        (q ^ 5 * q ^ (i - r)) * (q ^ 5 * q ^ (j - r)) *
          (C_inf * (m + 1 : ℝ) * ((monicDivisors H).card : ℝ) *
            q ^ (((m + H.natDegree : ℕ) : ℝ) / 2)) ^ 2 =
        q ^ 10 * C_inf ^ 2 * (m + 1 : ℝ) ^ 2 * ((monicDivisors H).card : ℝ) ^ 2 *
          (q ^ (i - r) * q ^ (j - r) * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ))) := by
      rw [mul_pow, mul_pow, mul_pow, hsq_half]; ring
    rw [hrearr]
    calc q ^ 10 * C_inf ^ 2 * (m + 1 : ℝ) ^ 2 * ((monicDivisors H).card : ℝ) ^ 2 *
            (q ^ (i - r) * q ^ (j - r) * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ)))
        ≤ q ^ 10 * C_inf ^ 2 * (C_poly * q ^ (ε * (d : ℝ))) *
            (C_div ^ 2 * q ^ (ε * (d : ℝ))) *
            (q ^ (i - r) * q ^ (j - r) * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul _ hdiv_bound (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hm1_bound (by positivity)
      _ = C * (q ^ (i - r) * q ^ (j - r) * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ)) *
            q ^ (ε * (d : ℝ)) * q ^ (ε * (d : ℝ))) := by dsimp only [C]; ring
      _ = C * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) +
            2 * ε * (d : ℝ)) := by rw [hexp_combine]
  exact le_trans hbase (mul_le_mul_of_nonneg_right hcoeff
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

end B0AndTemperedReduction

section PureDrinfeldInterface

/-- Pure single-point classical automorphic input (Drinfeld 1983/1988 +
Cowling–Haagerup–Howe 1988 + Moeglin–Waldspurger 1995), parameterized explicitly
by any upper bounds `Mi, Mj` on the elementary horocycle collision counts
`horocycleCount`. All elementary pieces (horocycle multiplicity, Laurent prefix
bijection, Parseval, divisor bound, and Möbius un-sieving) are proved unconditionally
in this module. -/
def ClassicalDrinfeldHeckeBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) →
    ∃ C_inf : ℝ, 0 < C_inf ∧
      ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
        H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
        ∀ (Mi Mj : ℝ), 0 ≤ Mi → 0 ≤ Mj →
          (∀ l : Fin i → F, (horocycleCount F (mkM r Q) i l : ℝ) ≤ Mi) →
          (∀ l : Fin j → F, (horocycleCount F (mkM r Q) j l : ℝ) ≤ Mj) →
          ∀ f : (Fin j → F) → ℂ,
            let q : ℝ := (Fintype.card F : ℝ)
            let m : ℕ := 2 * d - i - j - H.natDegree
            let y := T (mkM r Q) H d i j f
            let mean := (∑ v, y v) / (q : ℂ) ^ i
            ∑ v, ‖y v - mean‖ ^ 2 ≤
              Mi * Mj * (C_inf * (m + 1 : ℝ) * ((monicDivisors H).card : ℝ) *
                q ^ (((m + H.natDegree : ℕ) : ℝ) / 2)) ^ 2 * ∑ l : Fin j → F, ‖f l‖ ^ 2

/-- Combining `ClassicalDrinfeldHeckeBound` with the unconditionally proved
`horocycle_multiplicity_bound` directly yields `TemperedHeckeHypothesis`. -/
theorem horocycle_implies_temperedHecke (hDrin : ClassicalDrinfeldHeckeBound) :
    TemperedHeckeHypothesis := by
  intro F _ _ hodd
  obtain ⟨C_inf, hC_inf, hBound⟩ := hDrin F hodd
  refine ⟨C_inf, hC_inf, ?_⟩
  intro r d i j Q H hH hcop hr hi hdeg f
  let q : ℝ := (Fintype.card F : ℝ)
  have hMi_nn : 0 ≤ q ^ 5 * q ^ (i - r) := by positivity
  have hMj_nn : 0 ≤ q ^ 5 * q ^ (j - r) := by positivity
  have hMi : ∀ l : Fin i → F, (horocycleCount F (mkM r Q) i l : ℝ) ≤ q ^ 5 * q ^ (i - r) := by
    intro l
    have h := horocycle_multiplicity_bound (mkM r Q) (mkM_monic r Q) i l
    rw [mkM_natDegree] at h
    dsimp only [q]
    exact_mod_cast h
  have hMj : ∀ l : Fin j → F, (horocycleCount F (mkM r Q) j l : ℝ) ≤ q ^ 5 * q ^ (j - r) := by
    intro l
    have h := horocycle_multiplicity_bound (mkM r Q) (mkM_monic r Q) j l
    rw [mkM_natDegree] at h
    dsimp only [q]
    exact_mod_cast h
  exact hBound r d i j Q H hH hcop hr hi hdeg
    (q ^ 5 * q ^ (i - r)) (q ^ 5 * q ^ (j - r)) hMi_nn hMj_nn hMi hMj f

end PureDrinfeldInterface

section SingleModulus

variable {F : Type*} [Field F] [Fintype F]

/-- Unconditional exact `r = d` single-modulus case of `O30` with constant `C = 1`
and zero `ε`-loss. -/
theorem o30_single_modulus_exact (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (d i j : ℕ) (Q : Fin d → F) (H : Polynomial F)
    (hQH : IsCoprime (mkM d Q) H) (hd : 1 ≤ d) (f : (Fin j → F) → ℂ) :
    (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
      ‖∑ l : Fin j → F,
        (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM d Q ∣ mkM d c),
          Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2) ≤
    (Fintype.card F : ℝ) ^ (2 * d + (i - d) + (j - d)) * ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
  set Qp := mkM d Q with hQp_def
  have hQm : Qp.Monic := mkM_monic d Q
  have hQd : Qp.natDegree = d := mkM_natDegree d Q
  have hmod_eq : ∀ m l,
      (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c),
        Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) = Kl ψ Qp (H * mkV i m) (mkV j l) := by
    intro m l
    rw [Finset.sum_eq_single Q]
    · intro c hc hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨k, hk⟩ := hc
      have hk0 : k ≠ 0 := by intro h0; simp [h0] at hk; exact mkM_ne_zero d c hk
      have hkd : k.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hk
        rw [mkM_natDegree, Polynomial.natDegree_mul hQm.ne_zero hk0, hQd] at this
        omega
      have hk1 : k = 1 := by
        have hlc : k.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hk
          rw [Polynomial.leadingCoeff_mul, hQm.leadingCoeff, one_mul,
            (mkM_monic d c).leadingCoeff] at this
          exact this.symm
        exact Polynomial.eq_one_of_monic_natDegree_zero hlc hkd
      rw [hk1, mul_one] at hk
      exact absurd (mkM_injective d hk) hne
    · intro hnot
      simp [hQp_def] at hnot
  simp_rw [hmod_eq]
  let g : (Fin d → F) → ℂ := fun x =>
    if IsCoprime (mkV d x) Qp then
      ∑ l : Fin j → F, resChar ψ Qp (mkV j l * modInv (mkV d x) Qp) * f l
    else 0
  have hKl_rewrite : ∀ m : Fin i → F,
      ∑ l : Fin j → F, Kl ψ Qp (H * mkV i m) (mkV j l) * f l =
      ∑ x : Fin d → F, resChar ψ Qp (mkV d x * (H * mkV i m)) * g x := by
    intro m
    simp_rw [Kl_eq_sum_deg ψ d hQd, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : IsCoprime (mkV d x) Qp
    · simp only [hx, ↓reduceIte, g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [resChar_add, show H * mkV i m * mkV d x = mkV d x * (H * mkV i m) by ring]
      ring
    · simp [hx, g]
  have hbound_step1 :
      (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
        ‖∑ l : Fin j → F, Kl ψ Qp (H * mkV i m) (mkV j l) * f l‖ ^ 2) ≤
      (Fintype.card F : ℝ) ^ (i - d) *
        ∑ a : Fin d → F, ‖∑ x : Fin d → F, resChar ψ Qp (mkV d x * mkV d a) * g x‖ ^ 2 := by
    calc (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
            ‖∑ l : Fin j → F, Kl ψ Qp (H * mkV i m) (mkV j l) * f l‖ ^ 2)
        ≤ ∑ m : Fin i → F, ‖∑ x : Fin d → F, resChar ψ Qp (mkV d x * (H * mkV i m)) * g x‖ ^ 2 := by
          simp_rw [hKl_rewrite]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ = ∑ a : Fin d → F,
            ∑ m ∈ Finset.univ.filter (fun m : Fin i → F => (H * mkV i m) %ₘ Qp = mkV d a),
              ‖∑ x : Fin d → F, resChar ψ Qp (mkV d x * mkV d a) * g x‖ ^ 2 := by
          have hpart : (Finset.univ : Finset (Fin i → F)) =
              Finset.univ.biUnion (fun a : Fin d → F =>
                Finset.univ.filter (fun m : Fin i → F => (H * mkV i m) %ₘ Qp = mkV d a)) := by
            ext m
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
            exact mkV_eq_of_modByMonic hQm hQd
          have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d → F)))
              (fun a : Fin d → F =>
                Finset.univ.filter (fun m : Fin i → F => (H * mkV i m) %ₘ Qp = mkV d a)) := by
            intro a _ b _ hab
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro m ha hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact hab (mkV_injective d (ha.symm.trans hb))
          conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          congr 2; refine Finset.sum_congr rfl fun x _ => ?_
          congr 1; apply resChar_eq_of_dvd_sub ψ hQm
          rw [← mul_sub]; apply dvd_mul_of_dvd_right
          rw [dvd_iff_modEq hQm, hm, (Polynomial.modByMonic_eq_self_iff hQm).mpr (by
            rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]; exact mkV_degree_lt d a)]
      _ ≤ ∑ a : Fin d → F, (Fintype.card F : ℝ) ^ (i - d) *
            ‖∑ x : Fin d → F, resChar ψ Qp (mkV d x * mkV d a) * g x‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hcard : (Finset.univ.filter (fun m : Fin i → F => (H * mkV i m) %ₘ Qp = mkV d a)).card ≤
              (Fintype.card F) ^ (i - d) := by
            by_cases hne : (Finset.univ.filter (fun m : Fin i → F => (H * mkV i m) %ₘ Qp = mkV d a)).Nonempty
            · obtain ⟨m0, hm0⟩ := hne
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm0
              calc (Finset.univ.filter (fun m : Fin i → F => (H * mkV i m) %ₘ Qp = mkV d a)).card
                  ≤ (Finset.univ.filter (fun m : Fin i → F => Qp ∣ mkV i m)).card := by
                    refine Finset.card_le_card_of_injOn (fun m => m - m0) ?_ ?_
                    · intro m hm
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
                      have hdH : Qp ∣ H * (mkV i m - mkV i m0) := by
                        rw [mul_sub, dvd_iff_modEq hQm, hm, hm0]
                      rw [mkV_sub]
                      exact hQH.dvd_of_dvd_mul_left hdH
                    · intro x _ y _ hxy; exact sub_left_injective hxy
                _ ≤ (Fintype.card F) ^ (i - Qp.natDegree) := card_V_div_le hQm
                _ = (Fintype.card F) ^ (i - d) := by rw [hQd]
            · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
          exact_mod_cast hcard
      _ = (Fintype.card F : ℝ) ^ (i - d) *
            ∑ a : Fin d → F, ‖∑ x : Fin d → F, resChar ψ Qp (mkV d x * mkV d a) * g x‖ ^ 2 := by
          rw [Finset.mul_sum]
  have hparseval_a :
      ∑ a : Fin d → F, ‖∑ x : Fin d → F, resChar ψ Qp (mkV d x * mkV d a) * g x‖ ^ 2 =
      (Fintype.card F : ℝ) ^ d * ∑ x : Fin d → F, ‖g x‖ ^ 2 := by
    have h1 := parseval_resChar ψ hψ hQm (by omega) d hQd d g
    have hcomm : ∑ a : Fin d → F, ‖∑ x : Fin d → F, resChar ψ Qp (mkV d x * mkV d a) * g x‖ ^ 2 =
        ∑ a : Fin d → F, ‖∑ x : Fin d → F, resChar ψ Qp (mkV d a * mkV d x) * g x‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => by
        congr 2; exact Finset.sum_congr rfl fun x _ => by rw [mul_comm (mkV d x) (mkV d a)]
    rw [hcomm, h1]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfilt : Finset.univ.filter (fun x : Fin d → F => mkV d x %ₘ Qp = mkV d u) = {u} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [(Polynomial.modByMonic_eq_self_iff hQm).mpr (by
        rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]; exact mkV_degree_lt d x)]
      exact ⟨fun h => mkV_injective d h, fun h => by rw [h]⟩
    simp [hfilt]
  have hg_bound :
      ∑ x : Fin d → F, ‖g x‖ ^ 2 ≤
        (Fintype.card F : ℝ) ^ (d + (j - d)) * ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
    let G : (Fin d → F) → ℂ := fun y =>
      ∑ l : Fin j → F, resChar ψ Qp (mkV d y * mkV j l) * f l
    let φ : (Fin d → F) → (Fin d → F) := fun x i => (modInv (mkV d x) Qp %ₘ Qp).coeff i
    have hinv_inj : ∑ x : Fin d → F, ‖g x‖ ^ 2 ≤ ∑ y : Fin d → F, ‖G y‖ ^ 2 := by
      have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin d → F => IsCoprime (mkV d x) Qp),
          ‖g x‖ ^ 2 = ‖G (φ x)‖ ^ 2 := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [g, hx, ↓reduceIte, G]
        congr 2; refine Finset.sum_congr rfl fun l _ => ?_
        congr 1; apply resChar_eq_of_dvd_sub ψ hQm
        have hφ : mkV d (φ x) = modInv (mkV d x) Qp %ₘ Qp := mkV_of_modByMonic hQm hQd
        rw [hφ, show mkV j l * modInv (mkV d x) Qp - modInv (mkV d x) Qp %ₘ Qp * mkV j l =
          mkV j l * (modInv (mkV d x) Qp - modInv (mkV d x) Qp %ₘ Qp) by ring]
        exact dvd_mul_of_dvd_right (dvd_self_sub_modByMonic hQm) _
      calc ∑ x : Fin d → F, ‖g x‖ ^ 2
          = ∑ x ∈ Finset.univ.filter (fun x : Fin d → F => IsCoprime (mkV d x) Qp), ‖g x‖ ^ 2 := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro x _ hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [g, hx]
        _ = ∑ x ∈ Finset.univ.filter (fun x : Fin d → F => IsCoprime (mkV d x) Qp), ‖G (φ x)‖ ^ 2 :=
            Finset.sum_congr rfl hterm
        _ = ∑ y ∈ (Finset.univ.filter (fun x : Fin d → F => IsCoprime (mkV d x) Qp)).image φ,
              ‖G y‖ ^ 2 :=
            (Finset.sum_image (f := fun y : Fin d → F => ‖G y‖ ^ 2) (g := φ)
              (fun a ha b hb h => modInv_rep_inj hQm d hQd ha hb h)).symm
        _ ≤ ∑ y : Fin d → F, ‖G y‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have hparseval_y := parseval_resChar ψ hψ hQm (by omega) d hQd j f
    have hcs_fibers :
        ∑ u : Fin d → F,
          ‖∑ l ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u), f l‖ ^ 2 ≤
        (Fintype.card F : ℝ) ^ (j - d) * ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
      calc ∑ u : Fin d → F,
              ‖∑ l ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u), f l‖ ^ 2
          ≤ ∑ u : Fin d → F,
              ((Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u)).card : ℝ) *
                ∑ l ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u), ‖f l‖ ^ 2 := by
            refine Finset.sum_le_sum fun u _ => ?_
            set S := Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u)
            calc ‖∑ l ∈ S, f l‖ ^ 2
                ≤ (∑ l ∈ S, ‖f l‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2
              _ ≤ (S.card : ℝ) * ∑ l ∈ S, ‖f l‖ ^ 2 := by
                  simpa using sq_sum_le_card_mul_sum_sq (s := S) (f := fun l => ‖f l‖)
        _ ≤ ∑ u : Fin d → F, (Fintype.card F : ℝ) ^ (j - d) *
              ∑ l ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u), ‖f l‖ ^ 2 := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hc' := card_V_fiber_le (i := j) (u := mkV d u) hQm
            rw [hQd] at hc'; exact_mod_cast hc'
        _ = (Fintype.card F : ℝ) ^ (j - d) * ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
            rw [← Finset.mul_sum]; congr 1
            have hpart : (Finset.univ : Finset (Fin j → F)) =
                Finset.univ.biUnion (fun u : Fin d → F =>
                  Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u)) := by
              ext l
              simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
              exact mkV_eq_of_modByMonic hQm hQd
            have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d → F)))
                (fun u : Fin d → F =>
                  Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u)) := by
              intro a _ b _ hab
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro l ha hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              exact hab (mkV_injective d (ha.symm.trans hb))
            conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]
    calc ∑ x : Fin d → F, ‖g x‖ ^ 2
        ≤ ∑ y : Fin d → F, ‖G y‖ ^ 2 := hinv_inj
      _ = (Fintype.card F : ℝ) ^ d *
            ∑ u : Fin d → F,
              ‖∑ l ∈ Finset.univ.filter (fun l : Fin j → F => mkV j l %ₘ Qp = mkV d u), f l‖ ^ 2 :=
          hparseval_y
      _ ≤ (Fintype.card F : ℝ) ^ d *
            ((Fintype.card F : ℝ) ^ (j - d) * ∑ l : Fin j → F, ‖f l‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_fibers (by positivity)
      _ = (Fintype.card F : ℝ) ^ (d + (j - d)) * ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
          rw [← mul_assoc, ← pow_add]
  calc (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
          ‖∑ l : Fin j → F, Kl ψ Qp (H * mkV i m) (mkV j l) * f l‖ ^ 2)
      ≤ (Fintype.card F : ℝ) ^ (i - d) *
          ((Fintype.card F : ℝ) ^ d * ∑ x : Fin d → F, ‖g x‖ ^ 2) := by
        rw [← hparseval_a]; exact hbound_step1
    _ ≤ (Fintype.card F : ℝ) ^ (i - d) *
          ((Fintype.card F : ℝ) ^ d *
            ((Fintype.card F : ℝ) ^ (d + (j - d)) * ∑ l : Fin j → F, ‖f l‖ ^ 2)) := by
        gcongr
    _ = (Fintype.card F : ℝ) ^ (2 * d + (i - d) + (j - d)) * ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
        simp only [← mul_assoc, ← pow_add]; congr 2; omega

end SingleModulus

section MobiusAndColumnZero

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
lemma isCoprime_dvd_left {a b c : Polynomial F} (h : IsCoprime a b) (hc : c ∣ a) :
    IsCoprime c b := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, rfl⟩ := hc
  exact ⟨u * k, v, by linear_combination huv⟩

omit [Fintype F] in
lemma isCoprime_dvd_right {a b c : Polynomial F} (h : IsCoprime a b) (hc : c ∣ b) :
    IsCoprime a c :=
  (isCoprime_dvd_left h.symm hc).symm

lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ g a := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha1 ht1 ht0 (ha0.trans ha1)

lemma real_prod_le_prod_of_subset_of_one_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) (hf0 : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hsd : (∏ i ∈ t \ s, f i) * (∏ i ∈ s, f i) = ∏ i ∈ t, f i :=
    Finset.prod_sdiff hst
  rw [← hsd]
  refine le_mul_of_one_le_left (Finset.prod_nonneg hf0) ?_
  have h1 : ∀ u : Finset ι, (∀ i ∈ u, 1 ≤ f i) → 1 ≤ ∏ i ∈ u, f i := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert a u ha ih =>
      intro hu
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le
        (hu a (Finset.mem_insert_self a u))
        (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))
  exact h1 (t \ s) fun i hi => by
    have ⟨hit, hns⟩ := Finset.mem_sdiff.mp hi
    exact hf1 i hit hns

omit [Fintype F] in
lemma monic_of_mem_normalizedFactors {g p : Polynomial F} (_hg : g ≠ 0)
    (hp : p ∈ UniqueFactorizationMonoid.normalizedFactors g) : p.Monic ∧ Irreducible p := by
  have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
  have hnorm : normalize p = p := UniqueFactorizationMonoid.normalize_normalized_factor p hp
  have h1 : (normalize p).Monic := Polynomial.monic_normalize hirr.ne_zero
  exact ⟨by rwa [hnorm] at h1, hirr⟩

omit [Fintype F] in
lemma monic_multiset_prod {s : Multiset (Polynomial F)} (hs : ∀ p ∈ s, p.Monic) :
    s.prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => exact Polynomial.monic_one
  | @cons p m ih =>
    rw [Multiset.prod_cons]
    exact (hs p (Multiset.mem_cons_self p m)).mul
      (ih fun q hq => hs q (Multiset.mem_cons_of_mem hq))

omit [Fintype F] in
lemma prod_normalizedFactors_eq_of_monic {g : Polynomial F} (hg : g.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors g).prod = g := by
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hg.ne_zero
  have hpm : (UniqueFactorizationMonoid.normalizedFactors g).prod.Monic :=
    monic_multiset_prod fun p hp => (monic_of_mem_normalizedFactors hg.ne_zero hp).1
  exact Polynomial.eq_of_monic_of_associated hpm hg hassoc

omit [Fintype F] in
lemma muPoly_one : muPoly (F := F) 1 = 1 := by
  simp [muPoly]

omit [Fintype F] in
lemma abs_muPoly_le_one (g : Polynomial F) : |muPoly g| ≤ 1 := by
  unfold muPoly
  split_ifs <;> simp

omit [Fintype F] in
lemma muPoly_mul_of_coprime {a b : Polynomial F} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : IsCoprime a b) :
    muPoly (a * b) = muPoly a * muPoly b := by
  unfold muPoly
  rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb]
  rw [UniqueFactorizationMonoid.normalizedFactors_mul ha hb]
  have hdisj : Disjoint (UniqueFactorizationMonoid.normalizedFactors a)
      (UniqueFactorizationMonoid.normalizedFactors b) := by
    rw [Multiset.disjoint_left]
    intro p hpa hpb
    have hirr := (monic_of_mem_normalizedFactors ha hpa).2
    have hda : p ∣ a := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpa
    have hdb : p ∣ b := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpb
    exact hirr.not_isUnit (hcop.isUnit_of_dvd' hda hdb)
  by_cases hna : (UniqueFactorizationMonoid.normalizedFactors a).Nodup
  · by_cases hnb : (UniqueFactorizationMonoid.normalizedFactors b).Nodup
    · have hnab : (UniqueFactorizationMonoid.normalizedFactors a +
          UniqueFactorizationMonoid.normalizedFactors b).Nodup :=
        Multiset.nodup_add.mpr ⟨hna, hnb, hdisj⟩
      simp [hna, hnb, hnab, Multiset.card_add, pow_add]
    · have hnab : ¬ (UniqueFactorizationMonoid.normalizedFactors a +
          UniqueFactorizationMonoid.normalizedFactors b).Nodup :=
        fun h => hnb (Multiset.nodup_add.mp h).2.1
      simp [hna, hnb, hnab]
  · have hnab : ¬ (UniqueFactorizationMonoid.normalizedFactors a +
        UniqueFactorizationMonoid.normalizedFactors b).Nodup :=
      fun h => hna (Multiset.nodup_add.mp h).1
    simp [hna, hnab]

omit [Fintype F] in
lemma isCoprime_of_dvd_normalizedFactors {a b : Polynomial F} (ha : a ≠ 0) (_hb : b ≠ 0) :
    IsCoprime a b ↔ ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors a, ¬ p ∣ b := by
  constructor
  · intro hcop p hp hdb
    have hirr := (monic_of_mem_normalizedFactors ha hp).2
    have hda := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
    exact hirr.not_isUnit (hcop.isUnit_of_dvd' hda hdb)
  · intro hnone
    by_contra hnc
    have hgcd_ne : EuclideanDomain.gcd a b ≠ 0 :=
      fun h0 => ha (by simpa [h0] using EuclideanDomain.gcd_dvd_left a b)
    have hu : ¬ IsUnit (EuclideanDomain.gcd a b) := by
      intro hu
      apply hnc
      obtain ⟨u, hu_eq⟩ := hu
      have h1 : u⁻¹.val * EuclideanDomain.gcd a b = 1 := by
        rw [← hu_eq]; exact Units.inv_mul u
      exact ⟨u⁻¹.val * EuclideanDomain.gcdA a b, u⁻¹.val * EuclideanDomain.gcdB a b,
        by linear_combination h1 - u⁻¹.val * EuclideanDomain.gcd_eq_gcd_ab a b⟩
    obtain ⟨p, hirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hgcd_ne
    have hda := hpdvd.trans (EuclideanDomain.gcd_dvd_left a b)
    have hdb := hpdvd.trans (EuclideanDomain.gcd_dvd_right a b)
    obtain ⟨q, hqmem, hqass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd ha hirr hda
    exact hnone q hqmem (hqass.dvd_iff_dvd_left.mp hdb)

omit [Fintype F] in
lemma muPoly_mul_eq_zero_of_not_coprime {a b : Polynomial F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hnc : ¬ IsCoprime a b) : muPoly (a * b) = 0 := by
  unfold muPoly
  rw [ite_eq_right (mul_ne_zero ha hb), UniqueFactorizationMonoid.normalizedFactors_mul ha hb]
  have hnd : ¬ (UniqueFactorizationMonoid.normalizedFactors a +
      UniqueFactorizationMonoid.normalizedFactors b).Nodup := by
    rw [Multiset.nodup_add]
    rintro ⟨_, _, hdisj⟩
    have hnone := (isCoprime_of_dvd_normalizedFactors ha hb).not.mp hnc
    push Not at hnone
    obtain ⟨p, hpa, hpb⟩ := hnone
    have hirr := (monic_of_mem_normalizedFactors ha hpa).2
    obtain ⟨q, hqmem, hqass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hb hirr hpb
    have hpq : p = q := by
      have hpm := (monic_of_mem_normalizedFactors ha hpa).1
      have hqm := (monic_of_mem_normalizedFactors hb hqmem).1
      exact Polynomial.eq_of_monic_of_associated hpm hqm hqass
    subst hpq
    exact absurd hqmem (Multiset.disjoint_left.mp hdisj hpa)
  simp [hnd]

lemma muPoly_sum_divisors {s : Polynomial F} (hs : s.Monic) :
    ∑ g ∈ monicDivisors s, muPoly g = if s = 1 then 1 else 0 := by
  let S : Finset (Polynomial F) := (UniqueFactorizationMonoid.normalizedFactors s).toFinset
  have hkeep : ∑ g ∈ monicDivisors s, muPoly g =
      ∑ g ∈ (monicDivisors s).filter (fun g => (UniqueFactorizationMonoid.normalizedFactors g).Nodup),
        (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors g).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg0 : g ≠ 0 := ((mem_monicDivisors hs.ne_zero).mp hg).1.ne_zero
    simp [muPoly, hg0]
  rw [hkeep]
  have hbij : ∑ g ∈ (monicDivisors s).filter
      (fun g => (UniqueFactorizationMonoid.normalizedFactors g).Nodup),
      (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors g).card =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card := by
    symm
    refine Finset.sum_bij (fun T _ => T.prod id) ?_ ?_ ?_ ?_
    · intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hTm : (T.prod id).Monic := by
        refine Finset.prod_induction _ (fun p : Polynomial F => p.Monic)
          (fun _ _ ha hb => ha.mul hb) Polynomial.monic_one ?_
        intro p hp
        exact (monic_of_mem_normalizedFactors hs.ne_zero (Multiset.mem_toFinset.mp (hTS hp))).1
      have hnf : UniqueFactorizationMonoid.normalizedFactors (T.prod id) = T.val := by
        have h1 : ∀ U : Finset (Polynomial F), U ⊆ S →
            UniqueFactorizationMonoid.normalizedFactors (U.prod id) = U.val := by
          intro U
          induction U using Finset.induction_on with
          | empty => intro _; simp
          | @insert p U hp ih =>
            intro hU
            have hpS : p ∈ S := hU (Finset.mem_insert_self p U)
            have hUS : U ⊆ S := (Finset.subset_insert p U).trans hU
            have ⟨hpm, hpi⟩ := monic_of_mem_normalizedFactors hs.ne_zero (Multiset.mem_toFinset.mp hpS)
            have hUm : (U.prod id).Monic := by
              refine Finset.prod_induction _ (fun q : Polynomial F => q.Monic)
                (fun _ _ ha hb => ha.mul hb) Polynomial.monic_one ?_
              intro q hq
              exact (monic_of_mem_normalizedFactors hs.ne_zero (Multiset.mem_toFinset.mp (hUS hq))).1
            rw [Finset.prod_insert hp, id_eq,
              UniqueFactorizationMonoid.normalizedFactors_mul hpm.ne_zero hUm.ne_zero,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hpi,
              UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hpS),
              ih hUS, Finset.insert_val, Multiset.ndinsert_of_notMem (by simpa using hp)]
            simp
        exact h1 T hTS
      have hdvd : T.prod id ∣ s := by
        rw [← prod_normalizedFactors_eq_of_monic hs]
        refine Multiset.prod_dvd_prod_of_le ?_
        rw [Multiset.le_iff_count]
        intro p
        rw [Multiset.map_id]
        by_cases hp : p ∈ T
        · have hcnt1 : Multiset.count p T.val = 1 := by
            rw [Multiset.count_eq_one_of_mem T.nodup (by simpa using hp)]
          have hmem := Multiset.mem_toFinset.mp (hTS hp)
          have hpos := Multiset.count_pos.mpr hmem
          omega
        · have hcnt0 : Multiset.count p T.val = 0 := Multiset.count_eq_zero.mpr (by simpa using hp)
          omega
      simp only [Finset.mem_filter, mem_monicDivisors hs.ne_zero]
      exact ⟨⟨hTm, hdvd⟩, by rw [hnf]; exact T.nodup⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hnf : ∀ T ∈ S.powerset, UniqueFactorizationMonoid.normalizedFactors (T.prod id) = T.val := by
        intro T hT
        have hTS := Finset.mem_powerset.mp hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p U hp ih =>
          have hpS : p ∈ S := hTS (Finset.mem_insert_self p U)
          have hUS : U ⊆ S := (Finset.subset_insert p U).trans hTS
          have ⟨hpm, hpi⟩ := monic_of_mem_normalizedFactors hs.ne_zero (Multiset.mem_toFinset.mp hpS)
          have hUm : (U.prod id).Monic := by
            refine Finset.prod_induction _ (fun q : Polynomial F => q.Monic)
              (fun _ _ ha hb => ha.mul hb) Polynomial.monic_one ?_
            intro q hq
            exact (monic_of_mem_normalizedFactors hs.ne_zero (Multiset.mem_toFinset.mp (hUS hq))).1
          rw [Finset.prod_insert hp, id_eq,
            UniqueFactorizationMonoid.normalizedFactors_mul hpm.ne_zero hUm.ne_zero,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hpi,
            UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hpS),
            ih (Finset.mem_powerset.mpr hUS) hUS, Finset.insert_val,
            Multiset.ndinsert_of_notMem (by simpa using hp)]
          simp
      have hv : T₁.val = T₂.val := by
        rw [← hnf T₁ hT₁, ← hnf T₂ hT₂, heq]
      exact Finset.val_injective hv
    · intro g hg
      simp only [Finset.mem_filter, mem_monicDivisors hs.ne_zero] at hg
      obtain ⟨⟨hgm, hdvd⟩, hnd⟩ := hg
      let T : Finset (Polynomial F) := (UniqueFactorizationMonoid.normalizedFactors g).toFinset
      refine ⟨T, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro p hp
        rw [Multiset.mem_toFinset] at hp ⊢
        have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hgm.ne_zero hs.ne_zero).mp hdvd
        exact Multiset.mem_of_le hle hp
      · change (UniqueFactorizationMonoid.normalizedFactors g).toFinset.prod id = g
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr hnd]
        simpa using prod_normalizedFactors_eq_of_monic hgm
    · intro T hT
      have hTS := Finset.mem_powerset.mp hT
      have hnf : UniqueFactorizationMonoid.normalizedFactors (T.prod id) = T.val := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p U hp ih =>
          have hpS : p ∈ S := hTS (Finset.mem_insert_self p U)
          have hUS : U ⊆ S := (Finset.subset_insert p U).trans hTS
          have ⟨hpm, hpi⟩ := monic_of_mem_normalizedFactors hs.ne_zero (Multiset.mem_toFinset.mp hpS)
          have hUm : (U.prod id).Monic := by
            refine Finset.prod_induction _ (fun q : Polynomial F => q.Monic)
              (fun _ _ ha hb => ha.mul hb) Polynomial.monic_one ?_
            intro q hq
            exact (monic_of_mem_normalizedFactors hs.ne_zero (Multiset.mem_toFinset.mp (hUS hq))).1
          rw [Finset.prod_insert hp, id_eq,
            UniqueFactorizationMonoid.normalizedFactors_mul hpm.ne_zero hUm.ne_zero,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hpi,
            UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hpS),
            ih (Finset.mem_powerset.mpr hUS) hUS, Finset.insert_val,
            Multiset.ndinsert_of_notMem (by simpa using hp)]
          simp
      rw [hnf, Finset.card_def]
  rw [hbij]
  have hpow : ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = ((-1 : ℤ) + 1) ^ S.card := by
    rw [Finset.sum_powerset_apply_card, add_pow]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  rw [hpow, neg_add_cancel]
  by_cases hS : S = ∅
  · have hs1 : s = 1 := by
      rw [← prod_normalizedFactors_eq_of_monic hs]
      have h0 : UniqueFactorizationMonoid.normalizedFactors s = 0 := by
        by_contra hne
        obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
        have : p ∈ S := Multiset.mem_toFinset.mpr hp
        simp [hS] at this
      simp [h0]
    simp [hS, hs1]
  · have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hsne : s ≠ 1 := by
      intro h1; apply hS; simp [S, h1]
    simp [hsne, zero_pow hpos]

lemma sum_muPoly_monic_deg : ∀ k : ℕ,
    ∑ c : Fin k → F, muPoly (mkM k c) =
      if k = 0 then 1 else if k = 1 then -(Fintype.card F : ℤ) else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hdouble :
        ∑ c : Fin k → F, ∑ g ∈ monicDivisors (mkM k c), muPoly g =
        if k = 0 then 1 else 0 := by
      have h1 : ∀ c : Fin k → F,
          ∑ g ∈ monicDivisors (mkM k c), muPoly g = if mkM k c = 1 then 1 else 0 :=
        fun c => muPoly_sum_divisors (mkM_monic k c)
      simp_rw [h1]
      by_cases hk0 : k = 0
      · subst hk0; simp [mkM_zero_dim]
      · rw [ite_eq_right hk0]
        apply Finset.sum_eq_zero
        intro c _
        rw [ite_eq_right]
        intro h1'
        have := congrArg Polynomial.natDegree h1'
        rw [mkM_natDegree, Polynomial.natDegree_one] at this
        exact hk0 this
    have hswap :
        ∑ c : Fin k → F, ∑ g ∈ monicDivisors (mkM k c), muPoly g =
        ∑ d ∈ Finset.range (k + 1),
          (∑ u : Fin d → F, muPoly (mkM d u)) * (Fintype.card F : ℤ) ^ (k - d) := by
      calc ∑ c : Fin k → F, ∑ g ∈ monicDivisors (mkM k c), muPoly g
          = ∑ c : Fin k → F, ∑ d ∈ Finset.range (k + 1),
              ∑ u : Fin d → F, if mkM d u ∣ mkM k c then muPoly (mkM d u) else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            unfold monicDivisors
            rw [mkM_natDegree, Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ h => mkM_injective d h)]
            · intro d₁ _ d₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro p h1 h2
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
              obtain ⟨⟨u₁, rfl⟩, _⟩ := h1
              obtain ⟨⟨u₂, h2'⟩, _⟩ := h2
              have := congrArg Polynomial.natDegree h2'
              rw [mkM_natDegree, mkM_natDegree] at this
              exact hne this.symm
        _ = ∑ d ∈ Finset.range (k + 1), ∑ u : Fin d → F,
              muPoly (mkM d u) *
                ((Finset.univ : Finset (Fin k → F)).filter (fun c => mkM d u ∣ mkM k c)).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ d ∈ Finset.range (k + 1),
              (∑ u : Fin d → F, muPoly (mkM d u)) * (Fintype.card F : ℤ) ^ (k - d) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            congr 1
            have hdk : d ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
            have hcard : ((Finset.univ : Finset (Fin k → F)).filter (fun c => mkM d u ∣ mkM k c)).card =
                (Fintype.card F) ^ (k - d) := by
              have hbi : ((Finset.univ : Finset (Fin k → F)).filter (fun c => mkM d u ∣ mkM k c)).card =
                  (Finset.univ : Finset (Fin (k - d) → F)).card := by
                symm
                refine Finset.card_bij
                  (fun w _ => fun t : Fin k => (mkM d u * mkM (k - d) w).coeff t) ?_ ?_ ?_
                · intro w _
                  have hm := (mkM_monic d u).mul (mkM_monic (k - d) w)
                  have hd' : (mkM d u * mkM (k - d) w).natDegree = k := by
                    rw [Polynomial.natDegree_mul (mkM_ne_zero d u) (mkM_ne_zero (k - d) w),
                      mkM_natDegree, mkM_natDegree]; omega
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkM_of_monic hm hd']
                  exact dvd_mul_right _ _
                · intro w₁ _ w₂ _ heq
                  have hm₁ := (mkM_monic d u).mul (mkM_monic (k - d) w₁)
                  have hm₂ := (mkM_monic d u).mul (mkM_monic (k - d) w₂)
                  have hd₁ : (mkM d u * mkM (k - d) w₁).natDegree = k := by
                    rw [Polynomial.natDegree_mul (mkM_ne_zero d u) (mkM_ne_zero (k - d) w₁),
                      mkM_natDegree, mkM_natDegree]; omega
                  have hd₂ : (mkM d u * mkM (k - d) w₂).natDegree = k := by
                    rw [Polynomial.natDegree_mul (mkM_ne_zero d u) (mkM_ne_zero (k - d) w₂),
                      mkM_natDegree, mkM_natDegree]; omega
                  have hpeq : mkM d u * mkM (k - d) w₁ = mkM d u * mkM (k - d) w₂ := by
                    rw [← mkM_of_monic hm₁ hd₁, ← mkM_of_monic hm₂ hd₂]
                    exact congrArg (mkM k) heq
                  exact mkM_injective (k - d) (mul_left_cancel₀ (mkM_ne_zero d u) hpeq)
                · intro c hc
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                  have hqm := divByMonic_monic (mkM_monic k c) (mkM_monic d u) hc
                  have hqd : (mkM k c /ₘ mkM d u).natDegree = k - d := by
                    rw [divByMonic_natDegree_eq (mkM_monic k c) (mkM_monic d u) hc,
                      mkM_natDegree, mkM_natDegree]
                  obtain ⟨w, hw⟩ := mkM_surj hqm hqd
                  refine ⟨w, Finset.mem_univ _, ?_⟩
                  funext t
                  rw [hw, mul_divByMonic_eq_of_dvd (mkM_monic d u) hc]
                  simp [mkM, mkV_coeff, t.isLt, Polynomial.coeff_X_pow, show (t : ℕ) ≠ k by omega]
              simpa using hbi
            exact_mod_cast hcard
    rw [hswap, Finset.sum_range_succ] at hdouble
    simp only [Nat.sub_self, pow_zero, mul_one] at hdouble
    by_cases hk0 : k = 0
    · subst hk0; simpa using hdouble
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [Finset.sum_range_one, ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_true] at hdouble ⊢
        rw [ih 0 (by omega)] at hdouble
        simp at hdouble; linarith
      · have hrest : ∑ d ∈ Finset.range k,
            (∑ u : Fin d → F, muPoly (mkM d u)) * (Fintype.card F : ℤ) ^ (k - d) = 0 := by
          have hk2 : 2 ≤ k := by omega
          have hsub : Finset.range k = insert 0 (insert 1 ((Finset.range k).filter (fun d => 2 ≤ d))) := by
            ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
          rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hzero : ∑ d ∈ (Finset.range k).filter (fun d => 2 ≤ d),
              (∑ u : Fin d → F, muPoly (mkM d u)) * (Fintype.card F : ℤ) ^ (k - d) = 0 := by
            apply Finset.sum_eq_zero; intro d hd
            simp only [Finset.mem_filter, Finset.mem_range] at hd
            rw [ih d hd.1, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
          rw [hzero, add_zero, ih 0 (by omega), ih 1 (by omega)]
          simp only [ite_true, ite_eq_right (by omega : (1 : ℕ) ≠ 0), one_mul]
          have hpow : (Fintype.card F : ℤ) ^ (k - 0) =
              (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (k - 1) := by
            rw [Nat.sub_zero, ← pow_succ']
            congr 1; omega
          linarith
        simp only [ite_eq_right hk0, ite_eq_right hk1] at hdouble ⊢
        linarith

end MobiusAndColumnZero

section ColumnZeroAndMobiusReduction

variable {F : Type*} [Field F] [Fintype F]

/-- Normalized (monic) gcd of two polynomials over `F`. -/
noncomputable def monicGcd (a b : Polynomial F) : Polynomial F :=
  normalize (EuclideanDomain.gcd a b)

omit [Fintype F] in
lemma monicGcd_monic {a b : Polynomial F} (h : a ≠ 0 ∨ b ≠ 0) : (monicGcd a b).Monic := by
  have hg : EuclideanDomain.gcd a b ≠ 0 := by
    intro h0
    rcases h with ha | hb
    · exact ha (by simpa [h0] using EuclideanDomain.gcd_dvd_left a b)
    · exact hb (by simpa [h0] using EuclideanDomain.gcd_dvd_right a b)
  exact Polynomial.monic_normalize hg

omit [Fintype F] in
lemma monicGcd_dvd_left (a b : Polynomial F) : monicGcd a b ∣ a :=
  (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left a b)

omit [Fintype F] in
lemma monicGcd_dvd_right (a b : Polynomial F) : monicGcd a b ∣ b :=
  (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right a b)

omit [Fintype F] in
lemma dvd_monicGcd {d a b : Polynomial F} (ha : d ∣ a) (hb : d ∣ b) : d ∣ monicGcd a b := by
  unfold monicGcd
  exact (normalize_associated (EuclideanDomain.gcd a b)).dvd_iff_dvd_right.mpr
    (EuclideanDomain.dvd_gcd ha hb)

omit [Fintype F] in
lemma monicGcd_eq_one_iff {a b : Polynomial F} (h : a ≠ 0 ∨ b ≠ 0) :
    monicGcd a b = 1 ↔ IsCoprime a b := by
  have hm := monicGcd_monic h
  constructor
  · intro h1
    have hu : IsUnit (EuclideanDomain.gcd a b) := by
      have hass : Associated (EuclideanDomain.gcd a b) 1 := by
        rw [← h1]
        exact (normalize_associated (EuclideanDomain.gcd a b)).symm
      exact hass.isUnit_iff.mpr isUnit_one
    obtain ⟨u, hu_eq⟩ := hu
    have hinv : u⁻¹.val * EuclideanDomain.gcd a b = 1 := by
      rw [← hu_eq]; exact Units.inv_mul u
    exact ⟨u⁻¹.val * EuclideanDomain.gcdA a b, u⁻¹.val * EuclideanDomain.gcdB a b,
      by linear_combination hinv - u⁻¹.val * EuclideanDomain.gcd_eq_gcd_ab a b⟩
  · intro hcop
    have hu : IsUnit (monicGcd a b) := hcop.isUnit_of_dvd' (monicGcd_dvd_left a b) (monicGcd_dvd_right a b)
    exact Polynomial.eq_one_of_monic_natDegree_zero hm (Polynomial.natDegree_eq_zero_of_isUnit hu)

omit [Fintype F] in
lemma monicGcd_coprime_div {a b : Polynomial F} (ha : a.Monic) (_hb : b.Monic) :
    IsCoprime (a /ₘ monicGcd a b) (b /ₘ monicGcd a b) := by
  set g := monicGcd a b
  have hgm : g.Monic := monicGcd_monic (Or.inl ha.ne_zero)
  have hga : g * (a /ₘ g) = a := mul_divByMonic_eq_of_dvd hgm (monicGcd_dvd_left a b)
  have hgb : g * (b /ₘ g) = b := mul_divByMonic_eq_of_dvd hgm (monicGcd_dvd_right a b)
  have ha' : (a /ₘ g).Monic := divByMonic_monic ha hgm (monicGcd_dvd_left a b)
  set g1 := monicGcd (a /ₘ g) (b /ₘ g)
  have hg1m : g1.Monic := monicGcd_monic (Or.inl ha'.ne_zero)
  have hdm_a : g * g1 ∣ a := by
    have h1 : g * g1 ∣ g * (a /ₘ g) := mul_dvd_mul_left g (monicGcd_dvd_left (a /ₘ g) (b /ₘ g))
    exact hga ▸ h1
  have hdm_b : g * g1 ∣ b := by
    have h1 : g * g1 ∣ g * (b /ₘ g) := mul_dvd_mul_left g (monicGcd_dvd_right (a /ₘ g) (b /ₘ g))
    exact hgb ▸ h1
  have hdm : g * g1 ∣ g := dvd_monicGcd hdm_a hdm_b
  obtain ⟨k, hk⟩ := hdm
  have hk1 : g1 * k = 1 :=
    mul_left_cancel₀ hgm.ne_zero (by rw [← mul_assoc, ← hk, mul_one])
  have hg1_eq : g1 = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero hg1m
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨k, hk1⟩))
  exact (monicGcd_eq_one_iff (Or.inl ha'.ne_zero)).mp hg1_eq

/-- Exact Ramanujan-sum Mobius identity for `Kl ψ c A 0`. -/
lemma kl_zero_eq_ramanujan (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {c : Polynomial F}
    (hc : c.Monic) (hcd : 1 ≤ c.natDegree) (A : Polynomial F) :
    Kl ψ c A 0 =
      ∑ h ∈ monicDivisors c,
        (muPoly (c /ₘ h) : ℂ) * (if h ∣ A then (Fintype.card F : ℂ) ^ h.natDegree else 0) := by
  set d := c.natDegree
  have hind : ∀ x : Fin d → F,
      (if IsCoprime (mkV d x) c then (1 : ℂ) else 0) =
      ∑ g ∈ (monicDivisors c).filter (fun g => g ∣ mkV d x), (muPoly g : ℂ) := by
    intro x
    set g0 := monicGcd c (mkV d x)
    have hg0m : g0.Monic := monicGcd_monic (Or.inl hc.ne_zero)
    have hfilt : (monicDivisors c).filter (fun g => g ∣ mkV d x) = monicDivisors g0 := by
      ext g
      simp only [Finset.mem_filter, mem_monicDivisors hc.ne_zero, mem_monicDivisors hg0m.ne_zero]
      exact ⟨fun ⟨⟨hm, hdc⟩, hdx⟩ => ⟨hm, dvd_monicGcd hdc hdx⟩,
        fun ⟨hm, hdg⟩ => ⟨⟨hm, hdg.trans (monicGcd_dvd_left c _)⟩, hdg.trans (monicGcd_dvd_right c _)⟩⟩
    rw [hfilt]
    have hms := congrArg (fun z : ℤ => (z : ℂ)) (muPoly_sum_divisors hg0m)
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at hms
    rw [hms]
    have hcop_iff : IsCoprime (mkV d x) c ↔ g0 = 1 := by
      rw [isCoprime_comm]; exact (monicGcd_eq_one_iff (Or.inl hc.ne_zero)).symm
    simp [hcop_iff]
  calc Kl ψ c A 0
      = ∑ x : Fin d → F, (if IsCoprime (mkV d x) c then (1 : ℂ) else 0) *
          resChar ψ c (A * mkV d x) := by
        unfold Kl; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [d]; by_cases hx : IsCoprime (mkV c.natDegree x) c <;> simp [hx]
    _ = ∑ g ∈ monicDivisors c, (muPoly g : ℂ) *
          ∑ x ∈ (Finset.univ : Finset (Fin d → F)).filter (fun x => g ∣ mkV d x),
            resChar ψ c (A * mkV d x) := by
        simp_rw [hind, Finset.sum_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hgx : g ∣ mkV d x <;> simp [hgx]
    _ = ∑ g ∈ monicDivisors c, (muPoly g : ℂ) *
          (if (c /ₘ g) ∣ A then (Fintype.card F : ℂ) ^ (c /ₘ g).natDegree else 0) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        congr 1
        rw [mem_monicDivisors hc.ne_zero] at hg
        obtain ⟨hgm, hgc⟩ := hg
        set h := c /ₘ g
        have hhm : h.Monic := divByMonic_monic hc hgm hgc
        have hhd : h.natDegree = d - g.natDegree := divByMonic_natDegree_eq hc hgm hgc
        have hch : g * h = c := mul_divByMonic_eq_of_dvd hgm hgc
        by_cases hh0 : h.natDegree = 0
        · have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hhm hh0
          have hgeq : g = c := by rw [← hch, hh1, mul_one]
          have hfilt : (Finset.univ : Finset (Fin d → F)).filter (fun x => g ∣ mkV d x) = {0} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hgeq]
            constructor
            · intro hcx
              by_contra hx0
              have hne : mkV d x ≠ 0 := fun h0 => hx0 ((mkV_eq_zero_iff d x).mp h0)
              have hle := Polynomial.natDegree_le_of_dvd hcx hne
              have hlt := mkV_natDegree_lt_of_pos hcd x
              omega
            · rintro rfl; simp [mkV_zero]
          simp [hfilt, hh1, mkV_zero, resChar_zero]
        · have hh_pos : 1 ≤ h.natDegree := by omega
          have hbij : ∑ x ∈ (Finset.univ : Finset (Fin d → F)).filter (fun x => g ∣ mkV d x),
              resChar ψ c (A * mkV d x) =
              ∑ y : Fin h.natDegree → F, resChar ψ h (A * mkV h.natDegree y) := by
            symm
            refine Finset.sum_bij
              (fun y _ => fun t : Fin d => (g * mkV h.natDegree y).coeff t) ?_ ?_ ?_ ?_
            · intro y _
              have hdeg : (g * mkV h.natDegree y).degree < d := by
                by_cases h0 : g * mkV h.natDegree y = 0
                · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                · have hy0 := right_ne_zero_of_mul h0
                  rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hgm.ne_zero hy0]
                  have := mkV_natDegree_lt_of_pos hh_pos y
                  exact_mod_cast (show g.natDegree + (mkV h.natDegree y).natDegree < d by omega)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkV_of_degree_lt hdeg]
              exact dvd_mul_right g _
            · intro y₁ _ y₂ _ heq
              have hdeg : ∀ y : Fin h.natDegree → F, (g * mkV h.natDegree y).degree < d := fun y => by
                by_cases h0 : g * mkV h.natDegree y = 0
                · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                · have hy0 := right_ne_zero_of_mul h0
                  rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hgm.ne_zero hy0]
                  have := mkV_natDegree_lt_of_pos hh_pos y
                  exact_mod_cast (show g.natDegree + (mkV h.natDegree y).natDegree < d by omega)
              have hm : g * mkV h.natDegree y₁ = g * mkV h.natDegree y₂ := by
                rw [← mkV_of_degree_lt (hdeg y₁), ← mkV_of_degree_lt (hdeg y₂)]
                exact congrArg (mkV d) heq
              exact mkV_injective _ (mul_left_cancel₀ hgm.ne_zero hm)
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have hdeg_q : (mkV d x /ₘ g).degree < h.natDegree := by
                rw [hhd]; exact divByMonic_degree_lt_of_dvd hgm (mkV_degree_lt d x) hx
              refine ⟨fun t => (mkV d x /ₘ g).coeff t, Finset.mem_univ _, ?_⟩
              funext t
              rw [mkV_of_degree_lt hdeg_q, mul_divByMonic_eq_of_dvd hgm hx, mkV_coeff,
                dite_eq_left t.isLt]
            · intro y _
              have hdeg : (g * mkV h.natDegree y).degree < d := by
                by_cases h0 : g * mkV h.natDegree y = 0
                · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                · have hy0 := right_ne_zero_of_mul h0
                  rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hgm.ne_zero hy0]
                  have := mkV_natDegree_lt_of_pos hh_pos y
                  exact_mod_cast (show g.natDegree + (mkV h.natDegree y).natDegree < d by omega)
              rw [mkV_of_degree_lt hdeg, ← hch,
                show A * (g * mkV h.natDegree y) = g * (A * mkV h.natDegree y) by ring,
                resChar_mul_cancel ψ hgm hhm hh_pos]
          rw [hbij, sum_resChar_eq ψ hψ hhm hh_pos h.natDegree rfl A]
    _ = ∑ h ∈ monicDivisors c,
          (muPoly (c /ₘ h) : ℂ) * (if h ∣ A then (Fintype.card F : ℂ) ^ h.natDegree else 0) := by
        refine Finset.sum_bij (fun g _ => c /ₘ g) ?_ ?_ ?_ ?_
        · intro g hg
          rw [mem_monicDivisors hc.ne_zero] at hg ⊢
          exact ⟨divByMonic_monic hc hg.1 hg.2,
            ⟨g, by linear_combination (mul_divByMonic_eq_of_dvd hg.1 hg.2).symm⟩⟩
        · intro g₁ hg₁ g₂ hg₂ heq
          rw [mem_monicDivisors hc.ne_zero] at hg₁ hg₂
          have h1 := mul_divByMonic_eq_of_dvd hg₁.1 hg₁.2
          have h2 := mul_divByMonic_eq_of_dvd hg₂.1 hg₂.2
          have hne : c /ₘ g₁ ≠ 0 := (divByMonic_monic hc hg₁.1 hg₁.2).ne_zero
          rw [heq] at h1
          exact mul_right_cancel₀ (by rwa [← heq]) (h1.trans h2.symm)
        · intro h hh
          rw [mem_monicDivisors hc.ne_zero] at hh
          have hgm := divByMonic_monic hc hh.1 hh.2
          have hgc : c /ₘ h ∣ c := ⟨h, by linear_combination (mul_divByMonic_eq_of_dvd hh.1 hh.2).symm⟩
          refine ⟨c /ₘ h, (mem_monicDivisors hc.ne_zero).mpr ⟨hgm, hgc⟩, ?_⟩
          exact mul_left_cancel₀ hgm.ne_zero (by
            rw [mul_divByMonic_eq_of_dvd hgm hgc, mul_comm, mul_divByMonic_eq_of_dvd hh.1 hh.2])
        · intro g hg
          rw [mem_monicDivisors hc.ne_zero] at hg
          have hhm := divByMonic_monic hc hg.1 hg.2
          have hhc : c /ₘ g ∣ c := ⟨g, by linear_combination (mul_divByMonic_eq_of_dvd hg.1 hg.2).symm⟩
          have hinv : c /ₘ (c /ₘ g) = g :=
            mul_left_cancel₀ hhm.ne_zero (by
              rw [mul_divByMonic_eq_of_dvd hhm hhc, mul_comm, mul_divByMonic_eq_of_dvd hg.1 hg.2])
          rw [hinv]

omit [Fintype F] in
/-- Unique splitting of a monic polynomial into its `Q'`-smooth part and `Q'`-coprime part. -/
lemma smooth_coprime_split {Q' P : Polynomial F} (hQ' : Q' ≠ 0) (hP : P.Monic) :
    ∃ s w : Polynomial F, s.Monic ∧ w.Monic ∧ s * w = P ∧
      (∀ p ∈ UniqueFactorizationMonoid.normalizedFactors s, p ∣ Q') ∧
      IsCoprime w Q' := by
  set nf := UniqueFactorizationMonoid.normalizedFactors P
  set ns := nf.filter (fun p => p ∣ Q')
  set nw := nf.filter (fun p => ¬ p ∣ Q')
  have hsum : ns + nw = nf := Multiset.filter_add_not (fun p => p ∣ Q') nf
  have hs_mem : ∀ p ∈ ns, p ∈ nf := fun p hp => (Multiset.mem_filter.mp hp).1
  have hw_mem : ∀ p ∈ nw, p ∈ nf := fun p hp => (Multiset.mem_filter.mp hp).1
  have hsm : ns.prod.Monic :=
    monic_multiset_prod fun p hp => (monic_of_mem_normalizedFactors hP.ne_zero (hs_mem p hp)).1
  have hwm : nw.prod.Monic :=
    monic_multiset_prod fun p hp => (monic_of_mem_normalizedFactors hP.ne_zero (hw_mem p hp)).1
  have hnf_prod : ∀ m : Multiset (Polynomial F),
      (∀ p ∈ m, p ∈ nf) → UniqueFactorizationMonoid.normalizedFactors m.prod = m := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | @cons p m ih =>
      intro hm
      have hp := monic_of_mem_normalizedFactors hP.ne_zero (hm p (Multiset.mem_cons_self p m))
      have hsub : ∀ q ∈ m, q ∈ nf := fun q hq => hm q (Multiset.mem_cons_of_mem hq)
      have hmm : m.prod.Monic :=
        monic_multiset_prod fun q hq => (monic_of_mem_normalizedFactors hP.ne_zero (hsub q hq)).1
      rw [Multiset.prod_cons, UniqueFactorizationMonoid.normalizedFactors_mul hp.1.ne_zero hmm.ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hp.2,
        UniqueFactorizationMonoid.normalize_normalized_factor p (hm p (Multiset.mem_cons_self p m)),
        ih hsub]
      simp
  refine ⟨ns.prod, nw.prod, hsm, hwm, ?_, ?_, ?_⟩
  · rw [← Multiset.prod_add, hsum, prod_normalizedFactors_eq_of_monic hP]
  · intro p hp
    rw [hnf_prod ns hs_mem] at hp
    exact (Multiset.mem_filter.mp hp).2
  · rw [isCoprime_of_dvd_normalizedFactors hwm.ne_zero hQ', hnf_prod nw hw_mem]
    intro p hp; exact (Multiset.mem_filter.mp hp).2

lemma sum_muPoly_split {Q' : Polynomial F} (hQ' : Q'.Monic) (b : ℕ) :
    ∑ u : Fin b → F, muPoly (mkM b u) =
    ∑ d ∈ Finset.range (b + 1),
      (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) *
      (∑ w ∈ (Finset.univ : Finset (Fin (b - d) → F)).filter (fun w => IsCoprime (mkM (b - d) w) Q'),
        muPoly (mkM (b - d) w)) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  symm
  calc ∑ d ∈ Finset.range (b + 1),
          ∑ s ∈ smoothSet Q' d,
          ∑ w ∈ (Finset.univ : Finset (Fin (b - d) → F)).filter (fun w => IsCoprime (mkM (b - d) w) Q'),
            muPoly (mkM d s) * muPoly (mkM (b - d) w)
      = ∑ u : Fin b → F, muPoly (mkM b u) := by
        have hsig_eq :
            ∑ d ∈ Finset.range (b + 1),
              ∑ s ∈ smoothSet Q' d,
              ∑ w ∈ (Finset.univ : Finset (Fin (b - d) → F)).filter (fun w => IsCoprime (mkM (b - d) w) Q'),
                muPoly (mkM d s) * muPoly (mkM (b - d) w) =
            ∑ p ∈ ((Finset.range (b + 1)).sigma (fun d => smoothSet Q' d)).sigma
              (fun p => (Finset.univ : Finset (Fin (b - p.1) → F)).filter (fun w => IsCoprime (mkM (b - p.1) w) Q')),
              muPoly (mkM p.1.1 p.1.2) * muPoly (mkM (b - p.1.1) p.2) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
        rw [hsig_eq]
        refine Finset.sum_bij (fun p _ =>
          fun i : Fin b => (mkM p.1.1 p.1.2 * mkM (b - p.1.1) p.2).coeff i) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_sigma, Finset.mem_range, smoothSet, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp₁ hp₂
          have hd₁ : (mkM p₁.1.1 p₁.1.2 * mkM (b - p₁.1.1) p₁.2).natDegree = b := by
            rw [Polynomial.natDegree_mul (mkM_ne_zero _ _) (mkM_ne_zero _ _),
              mkM_natDegree, mkM_natDegree]; omega
          have hd₂ : (mkM p₂.1.1 p₂.1.2 * mkM (b - p₂.1.1) p₂.2).natDegree = b := by
            rw [Polynomial.natDegree_mul (mkM_ne_zero _ _) (mkM_ne_zero _ _),
              mkM_natDegree, mkM_natDegree]; omega
          have hm₁ := (mkM_monic p₁.1.1 p₁.1.2).mul (mkM_monic (b - p₁.1.1) p₁.2)
          have hm₂ := (mkM_monic p₂.1.1 p₂.1.2).mul (mkM_monic (b - p₂.1.1) p₂.2)
          have hpeq : mkM p₁.1.1 p₁.1.2 * mkM (b - p₁.1.1) p₁.2 =
              mkM p₂.1.1 p₂.1.2 * mkM (b - p₂.1.1) p₂.2 := by
            rw [← mkM_of_monic hm₁ hd₁, ← mkM_of_monic hm₂ hd₂]
            exact congrArg (mkM b) heq
          have hcop12 : IsCoprime (mkM p₁.1.1 p₁.1.2) (mkM (b - p₂.1.1) p₂.2) := by
            rw [isCoprime_of_dvd_normalizedFactors (mkM_ne_zero _ _) (mkM_ne_zero _ _)]
            intro q hq hqw
            have hqQ : q ∣ Q' := hp₁.1.2 q hq
            have hirr := (monic_of_mem_normalizedFactors (mkM_ne_zero _ _) hq).2
            exact hirr.not_isUnit (hp₂.2.isUnit_of_dvd' hqw hqQ)
          have hcop21 : IsCoprime (mkM p₂.1.1 p₂.1.2) (mkM (b - p₁.1.1) p₁.2) := by
            rw [isCoprime_of_dvd_normalizedFactors (mkM_ne_zero _ _) (mkM_ne_zero _ _)]
            intro q hq hqw
            have hqQ : q ∣ Q' := hp₂.1.2 q hq
            have hirr := (monic_of_mem_normalizedFactors (mkM_ne_zero _ _) hq).2
            exact hirr.not_isUnit (hp₁.2.isUnit_of_dvd' hqw hqQ)
          have hs_dvd1 : mkM p₁.1.1 p₁.1.2 ∣ mkM p₂.1.1 p₂.1.2 :=
            hcop12.dvd_of_dvd_mul_right ⟨_, hpeq.symm⟩
          have hs_dvd2 : mkM p₂.1.1 p₂.1.2 ∣ mkM p₁.1.1 p₁.1.2 :=
            hcop21.dvd_of_dvd_mul_right ⟨_, hpeq⟩
          have hseq : mkM p₁.1.1 p₁.1.2 = mkM p₂.1.1 p₂.1.2 :=
            Polynomial.eq_of_monic_of_associated (mkM_monic _ _) (mkM_monic _ _)
              (associated_of_dvd_dvd hs_dvd1 hs_dvd2)
          have hdeq : p₁.1.1 = p₂.1.1 := by
            have := congrArg Polynomial.natDegree hseq
            rwa [mkM_natDegree, mkM_natDegree] at this
          have hweq : mkM (b - p₁.1.1) p₁.2 = mkM (b - p₂.1.1) p₂.2 :=
            mul_left_cancel₀ (mkM_ne_zero _ _) (by rwa [hseq] at hpeq)
          cases p₁ with | mk s₁ w₁ =>
          cases p₂ with | mk s₂ w₂ =>
          cases s₁ with | mk d₁ v₁ =>
          cases s₂ with | mk d₂ v₂ =>
          dsimp at hdeq hseq hweq
          subst hdeq
          have hv : v₁ = v₂ := mkM_injective _ hseq
          have hw : w₁ = w₂ := mkM_injective _ hweq
          subst hv; subst hw; rfl
        · intro u _
          obtain ⟨s, w, hsm, hwm, hsw, hss, hwc⟩ := smooth_coprime_split hQ'.ne_zero (mkM_monic b u)
          have hd_sum : s.natDegree + w.natDegree = b := by
            have := congrArg Polynomial.natDegree hsw
            rwa [Polynomial.natDegree_mul hsm.ne_zero hwm.ne_zero, mkM_natDegree] at this
          obtain ⟨vs, hvs⟩ := mkM_surj hsm rfl
          obtain ⟨vw, hvw⟩ := mkM_surj hwm (show w.natDegree = b - s.natDegree by omega)
          refine ⟨⟨⟨s.natDegree, vs⟩, vw⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, smoothSet, Finset.mem_filter,
              Finset.mem_univ, true_and, hvs, hvw]
            exact ⟨⟨by omega, hss⟩, hwc⟩
          · funext i
            rw [hvs, hvw, hsw]
            simp [mkM, mkV_coeff, i.isLt, Polynomial.coeff_X_pow, show (i : ℕ) ≠ b by omega]
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, smoothSet, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp
          have hd : (mkM p.1.1 p.1.2 * mkM (b - p.1.1) p.2).natDegree = b := by
            rw [Polynomial.natDegree_mul (mkM_ne_zero _ _) (mkM_ne_zero _ _),
              mkM_natDegree, mkM_natDegree]; omega
          have hm := (mkM_monic p.1.1 p.1.2).mul (mkM_monic (b - p.1.1) p.2)
          rw [mkM_of_monic hm hd]
          have hcop : IsCoprime (mkM p.1.1 p.1.2) (mkM (b - p.1.1) p.2) := by
            rw [isCoprime_of_dvd_normalizedFactors (mkM_ne_zero _ _) (mkM_ne_zero _ _)]
            intro q hq hqw
            exact (monic_of_mem_normalizedFactors (mkM_ne_zero _ _) hq).2.not_isUnit
              (hp.2.isUnit_of_dvd' hqw (hp.1.2 q hq))
          exact (muPoly_mul_of_coprime (mkM_ne_zero _ _) (mkM_ne_zero _ _) hcop).symm

/-- Exact `Q'`-smooth Mobius cancellation identity:
`∑_{u ∈ M_k, (u, Q')=1} mu(u) = B(Q', k) - q * B(Q', k - 1)`. -/
lemma sum_muPoly_coprime_eq {Q' : Polynomial F} (hQ' : Q'.Monic) (k : ℕ) :
    ∑ u ∈ (Finset.univ : Finset (Fin k → F)).filter (fun u => IsCoprime (mkM k u) Q'),
      muPoly (mkM k u) =
    (smoothSet Q' k).card -
      if 1 ≤ k then (Fintype.card F : ℤ) * (smoothSet Q' (k - 1)).card else 0 := by
  let S : ℤ := ∑ a ∈ Finset.range (k + 1),
    (smoothSet Q' a).card * ∑ u : Fin (k - a) → F, muPoly (mkM (k - a) u)
  have hS_rhs : S = (smoothSet Q' k).card -
      if 1 ≤ k then (Fintype.card F : ℤ) * (smoothSet Q' (k - 1)).card else 0 := by
    dsimp only [S]
    simp_rw [sum_muPoly_monic_deg]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, ite_true, mul_one]
    by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk]
      have hsum : ∑ a ∈ Finset.range k, ((smoothSet Q' a).card : ℤ) *
          (if k - a = 0 then 1 else if k - a = 1 then -(Fintype.card F : ℤ) else 0) =
          -((Fintype.card F : ℤ) * (smoothSet Q' (k - 1)).card) := by
        rw [Finset.sum_eq_single (k - 1)]
        · have h1 : k - (k - 1) = 1 := by omega
          simp [h1]; ring
        · intro a ha hne
          have hlt := Finset.mem_range.mp ha
          have h0 : k - a ≠ 0 := by omega
          have h1 : k - a ≠ 1 := by omega
          simp [h0, h1]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hsum]; ring
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  have hS_lhs : S = ∑ u ∈ (Finset.univ : Finset (Fin k → F)).filter
      (fun u => IsCoprime (mkM k u) Q'), muPoly (mkM k u) := by
    have hsplit_sum : ∀ b : ℕ,
        ∑ u : Fin b → F, muPoly (mkM b u) =
        ∑ d ∈ Finset.range (b + 1),
          (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) *
          (∑ w ∈ (Finset.univ : Finset (Fin (b - d) → F)).filter (fun w => IsCoprime (mkM (b - d) w) Q'),
            muPoly (mkM (b - d) w)) := sum_muPoly_split hQ'
    -- Re-express using the exact sum over coprime w and smooth t
    have hrewrite :
        ∑ a ∈ Finset.range (k + 1),
          ((smoothSet Q' a).card : ℤ) *
            ∑ d ∈ Finset.range (k - a + 1),
              (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) *
              (∑ w ∈ (Finset.univ : Finset (Fin (k - a - d) → F)).filter
                (fun w => IsCoprime (mkM (k - a - d) w) Q'), muPoly (mkM (k - a - d) w)) =
        ∑ c ∈ Finset.range (k + 1),
          (∑ w ∈ (Finset.univ : Finset (Fin c → F)).filter (fun w => IsCoprime (mkM c w) Q'),
            muPoly (mkM c w)) *
          (∑ t ∈ smoothSet Q' (k - c), ∑ s ∈ monicDivisors (mkM (k - c) t), muPoly s) := by
      -- Map (a, d) to (c = k - a - d, a) and combine (v, s) into (t = v * s, s)
      have hlhs :
          ∑ a ∈ Finset.range (k + 1), ∑ d ∈ Finset.range (k - a + 1),
            ((smoothSet Q' a).card : ℤ) * (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) *
            (∑ w ∈ (Finset.univ : Finset (Fin (k - a - d) → F)).filter
              (fun w => IsCoprime (mkM (k - a - d) w) Q'), muPoly (mkM (k - a - d) w)) =
          ∑ c ∈ Finset.range (k + 1),
            (∑ w ∈ (Finset.univ : Finset (Fin c → F)).filter (fun w => IsCoprime (mkM c w) Q'),
              muPoly (mkM c w)) *
            (∑ d ∈ Finset.range (k - c + 1),
              ((smoothSet Q' (k - c - d)).card : ℤ) * (∑ s ∈ smoothSet Q' d, muPoly (mkM d s))) := by
        conv_rhs => arg 2; ext c; rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨k - p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          have h1 := congrArg Sigma.fst heq
          have h2 := congrArg Sigma.snd heq
          dsimp at h1 h2
          have ha : p₁.1 = p₂.1 := by omega
          cases p₁; cases p₂; dsimp at ha h2; subst ha; subst h2; rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨⟨k - q.1 - q.2, q.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          have ha : k - (k - p.1 - p.2) - p.2 = p.1 := by omega
          rw [show k - (k - p.1 - p.2) - p.2 = p.1 from ha]; ring
      simp_rw [Finset.mul_sum, ← mul_assoc] at hlhs
      rw [show (∑ a ∈ Finset.range (k + 1),
          ((smoothSet Q' a).card : ℤ) *
            ∑ d ∈ Finset.range (k - a + 1),
              (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) *
              (∑ w ∈ (Finset.univ : Finset (Fin (k - a - d) → F)).filter
                (fun w => IsCoprime (mkM (k - a - d) w) Q'), muPoly (mkM (k - a - d) w))) =
          ∑ a ∈ Finset.range (k + 1), ∑ d ∈ Finset.range (k - a + 1),
            ∑ w ∈ (Finset.univ : Finset (Fin (k - a - d) → F)).filter
              (fun w => IsCoprime (mkM (k - a - d) w) Q'),
              (∑ s ∈ smoothSet Q' d, ((smoothSet Q' a).card : ℤ) * muPoly (mkM d s)) *
                muPoly (mkM (k - a - d) w) by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]]
      rw [hlhs]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hconv :
          ∑ d ∈ Finset.range (k - c + 1),
            ((smoothSet Q' (k - c - d)).card : ℤ) * (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) =
          ∑ t ∈ smoothSet Q' (k - c), ∑ s ∈ monicDivisors (mkM (k - c) t), muPoly s := by
        symm
        calc ∑ t ∈ smoothSet Q' (k - c), ∑ s ∈ monicDivisors (mkM (k - c) t), muPoly s
            = ∑ d ∈ Finset.range (k - c + 1), ∑ s ∈ smoothSet Q' d,
                muPoly (mkM d s) *
                  ((smoothSet Q' (k - c)).filter (fun t => mkM d s ∣ mkM (k - c) t)).card := by
              have h1 : ∀ t ∈ smoothSet Q' (k - c),
                  ∑ s ∈ monicDivisors (mkM (k - c) t), muPoly s =
                  ∑ d ∈ Finset.range (k - c + 1), ∑ s ∈ smoothSet Q' d,
                    if mkM d s ∣ mkM (k - c) t then muPoly (mkM d s) else 0 := by
                intro t ht
                simp only [smoothSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
                unfold monicDivisors; rw [mkM_natDegree, Finset.sum_biUnion]
                · refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ h => mkM_injective d h)]
                  symm; unfold smoothSet; rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  by_cases hdvd : mkM d s ∣ mkM (k - c) t
                  · have hsm : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors (mkM d s), p ∣ Q' := by
                      intro p hp
                      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
                        (mkM_ne_zero d s) (mkM_ne_zero _ _)).mp hdvd
                      exact ht p (Multiset.mem_of_le hle hp)
                    simp only [ite_eq_left hdvd, ite_eq_left hsm]
                  · simp [hdvd]
                · intro d₁ _ d₂ _ hne
                  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                  intro p h1 h2
                  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
                  obtain ⟨⟨u₁, rfl⟩, _⟩ := h1; obtain ⟨⟨u₂, h2'⟩, _⟩ := h2
                  have := congrArg Polynomial.natDegree h2'
                  rw [mkM_natDegree, mkM_natDegree] at this; exact hne this.symm
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ = ∑ d ∈ Finset.range (k - c + 1),
                ((smoothSet Q' (k - c - d)).card : ℤ) * (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [mul_comm]; congr 1
              have hdk : d ≤ k - c := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
              simp only [smoothSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
              have hbi : ((smoothSet Q' (k - c)).filter (fun t => mkM d s ∣ mkM (k - c) t)).card =
                  (smoothSet Q' (k - c - d)).card := by
                symm
                refine Finset.card_bij
                  (fun v _ => fun i : Fin (k - c) => (mkM d s * mkM (k - c - d) v).coeff i) ?_ ?_ ?_
                · intro v hv
                  simp only [smoothSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                  have hm := (mkM_monic d s).mul (mkM_monic (k - c - d) v)
                  have hd' : (mkM d s * mkM (k - c - d) v).natDegree = k - c := by
                    rw [Polynomial.natDegree_mul (mkM_ne_zero _ _) (mkM_ne_zero _ _),
                      mkM_natDegree, mkM_natDegree]; omega
                  simp only [Finset.mem_filter, smoothSet, Finset.mem_univ, true_and,
                    mkM_of_monic hm hd']
                  refine ⟨?_, dvd_mul_right _ _⟩
                  intro p hp
                  rw [UniqueFactorizationMonoid.normalizedFactors_mul (mkM_ne_zero _ _) (mkM_ne_zero _ _),
                    Multiset.mem_add] at hp
                  exact hp.elim (hs p) (hv p)
                · intro v₁ _ v₂ _ heq
                  have hm₁ := (mkM_monic d s).mul (mkM_monic (k - c - d) v₁)
                  have hm₂ := (mkM_monic d s).mul (mkM_monic (k - c - d) v₂)
                  have hd₁ : (mkM d s * mkM (k - c - d) v₁).natDegree = k - c := by
                    rw [Polynomial.natDegree_mul (mkM_ne_zero _ _) (mkM_ne_zero _ _),
                      mkM_natDegree, mkM_natDegree]; omega
                  have hd₂ : (mkM d s * mkM (k - c - d) v₂).natDegree = k - c := by
                    rw [Polynomial.natDegree_mul (mkM_ne_zero _ _) (mkM_ne_zero _ _),
                      mkM_natDegree, mkM_natDegree]; omega
                  have hpeq : mkM d s * mkM (k - c - d) v₁ = mkM d s * mkM (k - c - d) v₂ := by
                    rw [← mkM_of_monic hm₁ hd₁, ← mkM_of_monic hm₂ hd₂]
                    exact congrArg (mkM (k - c)) heq
                  exact mkM_injective _ (mul_left_cancel₀ (mkM_ne_zero _ _) hpeq)
                · intro t ht
                  simp only [Finset.mem_filter, smoothSet, Finset.mem_univ, true_and] at ht
                  have hqm := divByMonic_monic (mkM_monic _ _) (mkM_monic _ _) ht.2
                  have hqd : (mkM (k - c) t /ₘ mkM d s).natDegree = k - c - d := by
                    rw [divByMonic_natDegree_eq (mkM_monic _ _) (mkM_monic _ _) ht.2,
                      mkM_natDegree, mkM_natDegree]
                  obtain ⟨v, hv⟩ := mkM_surj hqm hqd
                  refine ⟨v, ?_, ?_⟩
                  · simp only [smoothSet, Finset.mem_filter, Finset.mem_univ, true_and, hv]
                    intro p hp
                    have hmul := mul_divByMonic_eq_of_dvd (mkM_monic d s) ht.2
                    have hle : UniqueFactorizationMonoid.normalizedFactors (mkM (k - c) t /ₘ mkM d s) ≤
                        UniqueFactorizationMonoid.normalizedFactors (mkM (k - c) t) :=
                      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
                        hqm.ne_zero (mkM_ne_zero _ _)).mp ⟨mkM d s, by linear_combination -hmul⟩
                    exact ht.1 p (Multiset.mem_of_le hle hp)
                  · funext i
                    rw [hv, mul_divByMonic_eq_of_dvd (mkM_monic d s) ht.2]
                    simp [mkM, mkV_coeff, i.isLt, Polynomial.coeff_X_pow, show (i : ℕ) ≠ k - c by omega]
              exact_mod_cast hbi
      rw [hconv]
    have hsm_sum : ∀ c ∈ Finset.range (k + 1),
        ∑ t ∈ smoothSet Q' (k - c), ∑ s ∈ monicDivisors (mkM (k - c) t), muPoly s =
        if c = k then 1 else 0 := by
      intro c hc
      have hcle : c ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
      simp_rw [muPoly_sum_divisors (mkM_monic _ _)]
      by_cases hck : c = k
      · rw [ite_eq_left hck]
        have hzero : ∀ n : ℕ, n = 0 →
            ∑ t ∈ smoothSet Q' n, (if mkM n t = 1 then (1 : ℤ) else 0) = 1 := by
          intro n hn; subst hn
          have hsm0 : smoothSet Q' 0 = {0} := by
            ext x
            simp only [smoothSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, mkM_zero_dim, UniqueFactorizationMonoid.normalizedFactors_one,
              Multiset.notMem_zero, false_implies, implies_true, true_iff]
            funext t; exact t.elim0
          simp [hsm0, mkM_zero_dim]
        exact hzero (k - c) (by omega)
      · rw [ite_eq_right hck]
        apply Finset.sum_eq_zero; intro t _
        rw [ite_eq_right]; intro h1
        have := congrArg Polynomial.natDegree h1
        rw [mkM_natDegree, Polynomial.natDegree_one] at this; omega
    have hstep : S = ∑ c ∈ Finset.range (k + 1),
        (∑ w ∈ (Finset.univ : Finset (Fin c → F)).filter (fun w => IsCoprime (mkM c w) Q'),
          muPoly (mkM c w)) *
        (∑ t ∈ smoothSet Q' (k - c), ∑ s ∈ monicDivisors (mkM (k - c) t), muPoly s) := by
      dsimp only [S]
      have hsub_a : ∀ a, ((smoothSet Q' a).card : ℤ) * ∑ u : Fin (k - a) → F, muPoly (mkM (k - a) u) =
          ∑ d ∈ Finset.range (k - a + 1),
            ((smoothSet Q' a).card : ℤ) * (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) *
            (∑ w ∈ (Finset.univ : Finset (Fin (k - a - d) → F)).filter
              (fun w => IsCoprime (mkM (k - a - d) w) Q'), muPoly (mkM (k - a - d) w)) := by
        intro a; rw [hsplit_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsub_a]
      rw [show (∑ a ∈ Finset.range (k + 1), ∑ d ∈ Finset.range (k - a + 1),
          ((smoothSet Q' a).card : ℤ) * (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) *
          (∑ w ∈ (Finset.univ : Finset (Fin (k - a - d) → F)).filter
            (fun w => IsCoprime (mkM (k - a - d) w) Q'), muPoly (mkM (k - a - d) w))) =
          ∑ a ∈ Finset.range (k + 1), ((smoothSet Q' a).card : ℤ) *
            ∑ d ∈ Finset.range (k - a + 1),
              (∑ s ∈ smoothSet Q' d, muPoly (mkM d s)) *
              (∑ w ∈ (Finset.univ : Finset (Fin (k - a - d) → F)).filter
                (fun w => IsCoprime (mkM (k - a - d) w) Q'), muPoly (mkM (k - a - d) w)) by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring]
      exact hrewrite
    rw [hstep, Finset.sum_eq_single k]
    · simp [hsm_sum]
    · intro c hc hne; rw [hsm_sum c hc, ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  exact hS_lhs.symm.trans hS_rhs

/-- Weighted sum of `Q'`-smooth monic counts is bounded by `τ(Q')`. -/
lemma weighted_smooth_sum_le_card_divisors {Q' : Polynomial F} (hQ' : Q'.Monic) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
      (Fintype.card F : ℝ)⁻¹ ^ k * ((smoothSet Q' k).card : ℝ) ≤
    ((monicDivisors Q').card : ℝ) := by
  set S : Finset (Polynomial F) := (UniqueFactorizationMonoid.normalizedFactors Q').toFinset
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (Fintype.one_lt_card (α := F))
  -- Inject each smooth polynomial of degree k ≤ K into exponent tuples e : S → Fin (K + 1)
  have hinj_sum :
      ∑ k ∈ Finset.range (K + 1), q⁻¹ ^ k * ((smoothSet Q' k).card : ℝ) ≤
      ∑ e : S → Fin (K + 1), ∏ p : S, (q⁻¹ ^ (p.1.natDegree)) ^ (e p : ℕ) := by
    let allSmooth := (Finset.range (K + 1)).sigma (fun k => smoothSet Q' k)
    let toExp : (Σ k : ℕ, Fin k → F) → (S → Fin (K + 1)) := fun ⟨k, c⟩ p =>
      ⟨min K ((UniqueFactorizationMonoid.normalizedFactors (mkM k c)).count p.1), by omega⟩
    have hcnt_deg : ∀ k ∈ Finset.range (K + 1), ∀ c ∈ smoothSet Q' k,
        ∀ p : S, (UniqueFactorizationMonoid.normalizedFactors (mkM k c)).count p.1 ≤ K := by
      intro k hk c hc p
      have hk_le : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hpm := monic_of_mem_normalizedFactors hQ'.ne_zero (Multiset.mem_toFinset.mp p.2)
      have hpd_pos : 1 ≤ p.1.natDegree := by
        by_contra hz
        have h0 : p.1.natDegree = 0 := by omega
        exact hpm.2.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hpm.1 h0]; exact isUnit_one)
      have hdeg_le : (UniqueFactorizationMonoid.normalizedFactors (mkM k c)).count p.1 * p.1.natDegree ≤ k := by
        have hdvd : p.1 ^ (UniqueFactorizationMonoid.normalizedFactors (mkM k c)).count p.1 ∣
            (UniqueFactorizationMonoid.normalizedFactors (mkM k c)).prod := by
          rw [← Multiset.prod_replicate]
          exact Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp le_rfl)
        rw [prod_normalizedFactors_eq_of_monic (mkM_monic k c)] at hdvd
        have hle := Polynomial.natDegree_le_of_dvd hdvd (mkM_ne_zero k c)
        rwa [Polynomial.natDegree_pow, mkM_natDegree] at hle
      nlinarith
    have hdeg_eq : ∀ k ∈ Finset.range (K + 1), ∀ c ∈ smoothSet Q' k,
        ∑ p : S, (toExp ⟨k, c⟩ p : ℕ) * p.1.natDegree = k := by
      intro k hk c hc
      simp only [smoothSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hprod_eq : ∏ p : S, p.1 ^ (toExp ⟨k, c⟩ p : ℕ) = mkM k c := by
        rw [← prod_normalizedFactors_eq_of_monic (mkM_monic k c)]
        have hnf_sub : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors (mkM k c), q ∈ S := by
          intro q hq
          have hirr := (monic_of_mem_normalizedFactors (mkM_ne_zero k c) hq).2
          obtain ⟨q', hq'mem, hq'ass⟩ :=
            UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hQ'.ne_zero hirr (hc q hq)
          have hqq' : q = q' := Polynomial.eq_of_monic_of_associated
            (monic_of_mem_normalizedFactors (mkM_ne_zero k c) hq).1
            (monic_of_mem_normalizedFactors hQ'.ne_zero hq'mem).1 hq'ass
          exact Multiset.mem_toFinset.mpr (hqq' ▸ hq'mem)
        have hm_eq : (∑ p : S, Multiset.replicate (toExp ⟨k, c⟩ p : ℕ) p.1) =
            UniqueFactorizationMonoid.normalizedFactors (mkM k c) := by
          ext q
          rw [Multiset.count_sum']
          by_cases hqS : q ∈ S
          · rw [Finset.sum_eq_single ⟨q, hqS⟩]
            · rw [Multiset.count_replicate_self]
              exact min_eq_right (hcnt_deg k hk c (by simp [smoothSet]; exact hc) ⟨q, hqS⟩)
            · intro p _ hne
              rw [Multiset.count_replicate, ite_eq_right (fun h => hne (Subtype.ext h))]
            · simp
          · have h0 : (UniqueFactorizationMonoid.normalizedFactors (mkM k c)).count q = 0 :=
              Multiset.count_eq_zero.mpr (fun h => hqS (hnf_sub q h))
            rw [h0]
            apply Finset.sum_eq_zero; intro p _
            rw [Multiset.count_replicate, ite_eq_right (fun h => by have hp2 := p.2; rw [h] at hp2; exact hqS hp2)]
        rw [← hm_eq, Multiset.prod_sum]
        simp [Multiset.prod_replicate]
      have hdeg := congrArg Polynomial.natDegree hprod_eq
      rw [mkM_natDegree, Polynomial.natDegree_prod] at hdeg
      · simpa [Polynomial.natDegree_pow, mul_comm] using hdeg
      · intro p _; exact pow_ne_zero _ (monic_of_mem_normalizedFactors hQ'.ne_zero (Multiset.mem_toFinset.mp p.2)).1.ne_zero
    have htoExp_inj : Set.InjOn toExp ↑allSmooth := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, allSmooth, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hk : p₁.1 = p₂.1 := by
        rw [← hdeg_eq p₁.1 (Finset.mem_range.mpr hp₁.1) p₁.2 hp₁.2,
          ← hdeg_eq p₂.1 (Finset.mem_range.mpr hp₂.1) p₂.2 hp₂.2, heq]
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (mkM p₁.1 p₁.2) =
          UniqueFactorizationMonoid.normalizedFactors (mkM p₂.1 p₂.2) := by
        ext q
        by_cases hqS : q ∈ S
        · have h := congrArg (fun f : S → Fin (K + 1) => (f ⟨q, hqS⟩ : ℕ)) heq
          dsimp only [toExp] at h
          rwa [min_eq_right (hcnt_deg p₁.1 (Finset.mem_range.mpr hp₁.1) p₁.2 hp₁.2 ⟨q, hqS⟩),
            min_eq_right (hcnt_deg p₂.1 (Finset.mem_range.mpr hp₂.1) p₂.2 hp₂.2 ⟨q, hqS⟩)] at h
        · have hzero : ∀ p ∈ allSmooth,
              (UniqueFactorizationMonoid.normalizedFactors (mkM p.1 p.2)).count q = 0 := by
            intro p hp
            rw [Multiset.count_eq_zero]
            intro hq
            simp only [allSmooth, Finset.mem_sigma, smoothSet, Finset.mem_filter,
              Finset.mem_univ, true_and] at hp
            have hirr := (monic_of_mem_normalizedFactors (mkM_ne_zero p.1 p.2) hq).2
            obtain ⟨q', hq'm, hq'a⟩ :=
              UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hQ'.ne_zero hirr (hp.2 q hq)
            have := Polynomial.eq_of_monic_of_associated
              (monic_of_mem_normalizedFactors (mkM_ne_zero p.1 p.2) hq).1
              (monic_of_mem_normalizedFactors hQ'.ne_zero hq'm).1 hq'a
            exact hqS (Multiset.mem_toFinset.mpr (this ▸ hq'm))
          rw [hzero p₁ (by simp [allSmooth, hp₁]), hzero p₂ (by simp [allSmooth, hp₂])]
      have hpoly : mkM p₁.1 p₁.2 = mkM p₂.1 p₂.2 := by
        rw [← prod_normalizedFactors_eq_of_monic (mkM_monic p₁.1 p₁.2),
          ← prod_normalizedFactors_eq_of_monic (mkM_monic p₂.1 p₂.2), hnf_eq]
      cases p₁; cases p₂; dsimp at hk hpoly; subst hk; exact Sigma.ext rfl (heq_of_eq (mkM_injective _ hpoly))
    calc ∑ k ∈ Finset.range (K + 1), q⁻¹ ^ k * ((smoothSet Q' k).card : ℝ)
        = ∑ p ∈ allSmooth, q⁻¹ ^ p.1 := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
      _ = ∑ p ∈ allSmooth, ∏ r : S, (q⁻¹ ^ r.1.natDegree) ^ (toExp p r : ℕ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [allSmooth, Finset.mem_sigma] at hp
          simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← hdeg_eq p.1 hp.1 p.2 hp.2]
          refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      _ = ∑ e ∈ allSmooth.image toExp, ∏ r : S, (q⁻¹ ^ r.1.natDegree) ^ (e r : ℕ) :=
          (Finset.sum_image (f := fun e : S → Fin (K + 1) =>
            ∏ r : S, (q⁻¹ ^ r.1.natDegree) ^ (e r : ℕ)) htoExp_inj).symm
      _ ≤ ∑ e : S → Fin (K + 1), ∏ r : S, (q⁻¹ ^ r.1.natDegree) ^ (e r : ℕ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  have hprod_bound :
      ∑ e : S → Fin (K + 1), ∏ p : S, (q⁻¹ ^ p.1.natDegree) ^ (e p : ℕ) ≤ (2 : ℝ) ^ S.card := by
    rw [← Fintype.prod_sum (fun (p : S) (j : Fin (K + 1)) => (q⁻¹ ^ p.1.natDegree) ^ (j : ℕ))]
    calc ∏ p : S, ∑ j : Fin (K + 1), (q⁻¹ ^ p.1.natDegree) ^ (j : ℕ)
        ≤ ∏ _p : S, (2 : ℝ) := by
          refine real_prod_le_prod
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
          intro p _
          have hpm := monic_of_mem_normalizedFactors hQ'.ne_zero (Multiset.mem_toFinset.mp p.2)
          have hd_pos : 1 ≤ p.1.natDegree := by
            by_contra hz
            have h0 : p.1.natDegree = 0 := by omega
            exact hpm.2.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hpm.1 h0]; exact isUnit_one)
          set r : ℝ := q⁻¹ ^ p.1.natDegree
          have hr_nn : 0 ≤ r := by positivity
          have hr_le : r ≤ 1 / 2 := by
            calc r = q⁻¹ ^ p.1.natDegree := rfl
              _ ≤ q⁻¹ ^ 1 := pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith))
                  (inv_le_one_of_one_le₀ (by linarith)) hd_pos
              _ = q⁻¹ := pow_one _
              _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
              _ = 1 / 2 := by norm_num
          have hgs : ∑ j : Fin (K + 1), r ^ (j : ℕ) = ∑ j ∈ Finset.range (K + 1), r ^ j := by
            rw [Fin.sum_univ_eq_sum_range]
          rw [hgs, geom_sum_eq (by linarith)]
          rw [show (r ^ (K + 1) - 1) / (r - 1) = (1 - r ^ (K + 1)) / (1 - r) by
            field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring]
          have hden : 0 < 1 - r := by linarith
          have hnum : 1 - r ^ (K + 1) ≤ 1 := by linarith [pow_nonneg hr_nn (K + 1)]
          rw [div_le_iff₀ hden]
          linarith
      _ = (2 : ℝ) ^ S.card := by simp
  have hpow_le_div : (2 : ℝ) ^ S.card ≤ ((monicDivisors Q').card : ℝ) := by
    have hnat : 2 ^ S.card ≤ (monicDivisors Q').card := by
      rw [← Finset.card_powerset]
      refine Finset.card_le_card_of_injOn (fun T : Finset (Polynomial F) => T.prod id) ?_ ?_
      · intro T hT
        have hTS := Finset.mem_powerset.mp hT
        have hTm : (T.prod id).Monic := by
          refine Finset.prod_induction _ (fun p : Polynomial F => p.Monic)
            (fun _ _ ha hb => ha.mul hb) Polynomial.monic_one ?_
          intro p hp; exact (monic_of_mem_normalizedFactors hQ'.ne_zero (Multiset.mem_toFinset.mp (hTS hp))).1
        have hdvd : T.prod id ∣ Q' := by
          rw [← prod_normalizedFactors_eq_of_monic hQ']
          refine Multiset.prod_dvd_prod_of_le (Multiset.le_iff_count.mpr fun p => ?_)
          rw [Multiset.map_id]
          by_cases hp : p ∈ T
          · rw [Multiset.count_eq_one_of_mem T.nodup (by simpa using hp)]
            exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hTS hp))
          · rw [Multiset.count_eq_zero.mpr (by simpa using hp)]; exact Nat.zero_le _
        exact (mem_monicDivisors hQ'.ne_zero).mpr ⟨hTm, hdvd⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have hnf : ∀ T ∈ S.powerset, UniqueFactorizationMonoid.normalizedFactors (T.prod id) = T.val := by
          intro T hT
          have hTS := Finset.mem_powerset.mp hT
          induction T using Finset.induction_on with
          | empty => simp
          | @insert p U hp ih =>
            have hpS := hTS (Finset.mem_insert_self p U)
            have hUS := (Finset.subset_insert p U).trans hTS
            have ⟨hpm, hpi⟩ := monic_of_mem_normalizedFactors hQ'.ne_zero (Multiset.mem_toFinset.mp hpS)
            have hUm : (U.prod id).Monic := by
              refine Finset.prod_induction _ (fun q : Polynomial F => q.Monic)
                (fun _ _ ha hb => ha.mul hb) Polynomial.monic_one ?_
              intro q hq; exact (monic_of_mem_normalizedFactors hQ'.ne_zero (Multiset.mem_toFinset.mp (hUS hq))).1
            rw [Finset.prod_insert hp, id_eq,
              UniqueFactorizationMonoid.normalizedFactors_mul hpm.ne_zero hUm.ne_zero,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hpi,
              UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hpS),
              ih (Finset.mem_powerset.mpr hUS) hUS, Finset.insert_val,
              Multiset.ndinsert_of_notMem (by simpa using hp)]
            simp
        dsimp only at heq
        exact Finset.val_injective (by rw [← hnf T₁ hT₁, ← hnf T₂ hT₂, heq])
    exact_mod_cast hnat
  exact hinj_sum.trans (hprod_bound.trans hpow_le_div)

private lemma exists_divisor_bound_fq {F : Type*} [Field F] [Fintype F] (ε' : ℝ) (hε' : 0 < ε') :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Polynomial F, P ≠ 0 →
      ((monicDivisors P).card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ (ε' * (P.natDegree : ℝ)) :=
  poly_divisor_bound ε' hε'

/-- Unconditional elementary bound on the `l = 0` column of `O30` for ALL `r ≤ d`, `i ≥ 1`, `Q`, `H`. -/
theorem o30_column_zero_bound (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r d i : ℕ) (Q : Fin r → F) (H : Polynomial F),
        H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + H.natDegree ≤ 2 * d →
        (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
          ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
            Kl ψ (mkM d c) (H * mkV i m) 0‖ ^ 2) ≤
        C * (Fintype.card F : ℝ) ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2 + ε * (d : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hdiv⟩ := exists_divisor_bound_fq (F := F) (ε / 4) (by linarith)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Fintype.card_pos (α := F))
  refine ⟨4 * C₁ ^ 6, by positivity, fun r d i Q H hH hQH hrd hi hid => ?_⟩
  set Qp := mkM r Q
  have hQm : Qp.Monic := mkM_monic r Q
  have hQd : Qp.natDegree = r := mkM_natDegree r Q
  have hd_pos : 1 ≤ d := by omega
  -- Pointwise bound on |K(m, 0)|
  have hpt : ∀ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
      ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c),
        Kl ψ (mkM d c) (H * mkV i m) 0‖ ≤
      2 * ((monicDivisors Qp).card : ℝ) * ((monicDivisors (H * mkV i m)).card : ℝ) *
        q ^ (d - r) *
        ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ g0.natDegree := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hHm_ne : H * mkV i m ≠ 0 := mul_ne_zero hH hm
    have hrew :
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c),
          Kl ψ (mkM d c) (H * mkV i m) 0 =
        ∑ g ∈ monicDivisors (H * mkV i m),
          (q : ℂ) ^ g.natDegree *
            ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ g ∣ mkM d c),
              (muPoly (mkM d c /ₘ g) : ℂ) := by
      have hkl_r : ∀ c : Fin d → F,
          Kl ψ (mkM d c) (H * mkV i m) 0 =
            ∑ h ∈ monicDivisors (mkM d c),
              (muPoly (mkM d c /ₘ h) : ℂ) *
                if h ∣ H * mkV i m then (q : ℂ) ^ h.natDegree else 0 := fun c => by
        simpa [q] using kl_zero_eq_ramanujan ψ hψ (mkM_monic d c) (by rw [mkM_natDegree]; omega) (H * mkV i m)
      simp_rw [hkl_r]
      have hswap : ∀ c : Fin d → F,
          ∑ h ∈ monicDivisors (mkM d c),
            (muPoly (mkM d c /ₘ h) : ℂ) * (if h ∣ H * mkV i m then (q : ℂ) ^ h.natDegree else 0) =
          ∑ g ∈ monicDivisors (H * mkV i m),
            if g ∣ mkM d c then (q : ℂ) ^ g.natDegree * (muPoly (mkM d c /ₘ g) : ℂ) else 0 := by
        intro c
        simp_rw [mul_ite, mul_zero]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have heq_set : (monicDivisors (mkM d c)).filter (fun h => h ∣ H * mkV i m) =
            (monicDivisors (H * mkV i m)).filter (fun g => g ∣ mkM d c) := by
          ext g; simp only [Finset.mem_filter, mem_monicDivisors (mkM_ne_zero d c),
            mem_monicDivisors hHm_ne]; tauto
        rw [heq_set]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hdvd := (Finset.mem_filter.mp hg).2
        ring
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h1 : Qp ∣ mkM d c <;> by_cases h2 : g ∣ mkM d c <;> simp [h1, h2]
    rw [hrew]
    -- Group g ∈ monicDivisors (H * m) by g0 = monicGcd Qp g
    have hgrp :
        ∑ g ∈ monicDivisors (H * mkV i m),
          (q : ℂ) ^ g.natDegree *
            ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ g ∣ mkM d c),
              (muPoly (mkM d c /ₘ g) : ℂ) =
        ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m),
          ∑ g ∈ (monicDivisors (H * mkV i m)).filter (fun g => monicGcd Qp g = g0),
            (q : ℂ) ^ g.natDegree *
              ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ g ∣ mkM d c),
                (muPoly (mkM d c /ₘ g) : ℂ) := by
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_filter, mem_monicDivisors hHm_ne,
          mem_monicDivisors hQm.ne_zero]
        constructor
        · rintro ⟨_, _, ⟨hg, _⟩⟩; exact hg
        · intro hg
          refine ⟨monicGcd Qp g, ⟨⟨monicGcd_monic (Or.inl hQm.ne_zero), monicGcd_dvd_left _ _⟩, ?_⟩, hg, rfl⟩
          have hdvd_hm : monicGcd Qp g ∣ H * mkV i m := (monicGcd_dvd_right Qp g).trans hg.2
          have hcop_g0H : IsCoprime (monicGcd Qp g) H := isCoprime_dvd_left hQH (monicGcd_dvd_left Qp g)
          exact hcop_g0H.dvd_of_dvd_mul_left hdvd_hm
      · intro a _ b _ hab
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro g ha hb
        exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    rw [hgrp]
    calc ‖∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m),
            ∑ g ∈ (monicDivisors (H * mkV i m)).filter (fun g => monicGcd Qp g = g0),
              (q : ℂ) ^ g.natDegree *
                ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ g ∣ mkM d c),
                  (muPoly (mkM d c /ₘ g) : ℂ)‖
        ≤ ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m),
            ∑ g ∈ (monicDivisors (H * mkV i m)).filter (fun g => monicGcd Qp g = g0),
              q ^ g.natDegree *
                ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ g ∣ mkM d c),
                  (muPoly (mkM d c /ₘ g) : ℂ)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g0 _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
      _ ≤ ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m),
            ∑ _g ∈ (monicDivisors (H * mkV i m)).filter (fun g => monicGcd Qp g = g0),
              2 * ((monicDivisors Qp).card : ℝ) * q ^ (d - r) * q ^ g0.natDegree := by
          refine Finset.sum_le_sum fun g0 hg0 => Finset.sum_le_sum fun g hg => ?_
          simp only [Finset.mem_filter, mem_monicDivisors hQm.ne_zero] at hg0
          simp only [Finset.mem_filter, mem_monicDivisors hHm_ne] at hg
          set Q' := Qp /ₘ g0
          set g1 := g /ₘ g0
          have hQ'm : Q'.Monic := divByMonic_monic hQm hg0.1.1 hg0.1.2
          have hg1m : g1.Monic := divByMonic_monic hg.1.1 hg0.1.1 (hg.2 ▸ monicGcd_dvd_right Qp g)
          have hcop1 : IsCoprime Q' g1 := by
            dsimp only [Q', g1]; rw [← hg.2]; exact monicGcd_coprime_div hQm hg.1.1
          have hg_eq : g0 * g1 = g := mul_divByMonic_eq_of_dvd hg0.1.1 (hg.2 ▸ monicGcd_dvd_right Qp g)
          have hQ_eq : g0 * Q' = Qp := mul_divByMonic_eq_of_dvd hg0.1.1 hg0.1.2
          have hdeg_g : g.natDegree = g0.natDegree + g1.natDegree := by
            rw [← hg_eq, Polynomial.natDegree_mul hg0.1.1.ne_zero hg1m.ne_zero]
          by_cases hk_le : g1.natDegree ≤ d - r
          · set k := d - r - g1.natDegree
            have hinner :
                ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ g ∣ mkM d c),
                  (muPoly (mkM d c /ₘ g) : ℂ) =
                (muPoly Q' : ℂ) *
                  ∑ u ∈ (Finset.univ : Finset (Fin k → F)).filter (fun u => IsCoprime (mkM k u) Q'),
                    (muPoly (mkM k u) : ℂ) := by
              have hbij :
                  ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ g ∣ mkM d c),
                    (muPoly (mkM d c /ₘ g) : ℂ) =
                  ∑ u : Fin k → F, (muPoly (Q' * mkM k u) : ℂ) := by
                symm
                refine Finset.sum_bij
                  (fun u _ => fun t : Fin d => (Qp * g1 * mkM k u).coeff t) ?_ ?_ ?_ ?_
                · intro u _
                  have hm := (hQm.mul hg1m).mul (mkM_monic k u)
                  have hd' : (Qp * g1 * mkM k u).natDegree = d := by
                    rw [Polynomial.natDegree_mul (mul_ne_zero hQm.ne_zero hg1m.ne_zero) (mkM_ne_zero k u),
                      Polynomial.natDegree_mul hQm.ne_zero hg1m.ne_zero, hQd, mkM_natDegree]; omega
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkM_of_monic hm hd']
                  refine ⟨⟨g1 * mkM k u, by ring⟩, ⟨Q' * mkM k u, by rw [← hQ_eq, ← hg_eq]; ring⟩⟩
                · intro u₁ _ u₂ _ heq
                  have hm₁ := (hQm.mul hg1m).mul (mkM_monic k u₁)
                  have hm₂ := (hQm.mul hg1m).mul (mkM_monic k u₂)
                  have hd₁ : (Qp * g1 * mkM k u₁).natDegree = d := by
                    rw [Polynomial.natDegree_mul (mul_ne_zero hQm.ne_zero hg1m.ne_zero) (mkM_ne_zero k u₁),
                      Polynomial.natDegree_mul hQm.ne_zero hg1m.ne_zero, hQd, mkM_natDegree]; omega
                  have hd₂ : (Qp * g1 * mkM k u₂).natDegree = d := by
                    rw [Polynomial.natDegree_mul (mul_ne_zero hQm.ne_zero hg1m.ne_zero) (mkM_ne_zero k u₂),
                      Polynomial.natDegree_mul hQm.ne_zero hg1m.ne_zero, hQd, mkM_natDegree]; omega
                  have hpeq : Qp * g1 * mkM k u₁ = Qp * g1 * mkM k u₂ := by
                    rw [← mkM_of_monic hm₁ hd₁, ← mkM_of_monic hm₂ hd₂]; exact congrArg (mkM d) heq
                  exact mkM_injective k (mul_left_cancel₀ (mul_ne_zero hQm.ne_zero hg1m.ne_zero) hpeq)
                · intro c hc
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                  have hQg1_dvd : Qp * g1 ∣ mkM d c := by
                    obtain ⟨t1, ht1⟩ := hc.1
                    have hdvd1 : g1 ∣ Q' * t1 := by
                      have : g0 * g1 ∣ g0 * (Q' * t1) := by
                        rw [← mul_assoc, hQ_eq, ← ht1, hg_eq]; exact hc.2
                      exact (mul_dvd_mul_iff_left hg0.1.1.ne_zero).mp this
                    obtain ⟨t2, ht2⟩ := hcop1.symm.dvd_of_dvd_mul_left hdvd1
                    exact ⟨t2, by rw [ht1, ht2]; ring⟩
                  have hqm := divByMonic_monic (mkM_monic d c) (hQm.mul hg1m) hQg1_dvd
                  have hqd : (mkM d c /ₘ (Qp * g1)).natDegree = k := by
                    rw [divByMonic_natDegree_eq (mkM_monic d c) (hQm.mul hg1m) hQg1_dvd,
                      mkM_natDegree, Polynomial.natDegree_mul hQm.ne_zero hg1m.ne_zero, hQd]; omega
                  obtain ⟨u, hu⟩ := mkM_surj hqm hqd
                  refine ⟨u, Finset.mem_univ _, ?_⟩
                  funext t
                  rw [hu, mul_divByMonic_eq_of_dvd (hQm.mul hg1m) hQg1_dvd]
                  simp [mkM, mkV_coeff, t.isLt, Polynomial.coeff_X_pow, show (t : ℕ) ≠ d by omega]
                · intro u _
                  have hm := (hQm.mul hg1m).mul (mkM_monic k u)
                  have hd' : (Qp * g1 * mkM k u).natDegree = d := by
                    rw [Polynomial.natDegree_mul (mul_ne_zero hQm.ne_zero hg1m.ne_zero) (mkM_ne_zero k u),
                      Polynomial.natDegree_mul hQm.ne_zero hg1m.ne_zero, hQd, mkM_natDegree]; omega
                  rw [mkM_of_monic hm hd']
                  have hdiv_eq : (Qp * g1 * mkM k u) /ₘ g = Q' * mkM k u :=
                    mul_left_cancel₀ hg.1.1.ne_zero (by
                      rw [mul_divByMonic_eq_of_dvd hg.1.1 ⟨Q' * mkM k u, by rw [← hQ_eq, ← hg_eq]; ring⟩,
                        ← hQ_eq, ← hg_eq]; ring)
                  rw [hdiv_eq]
              rw [hbij, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hc' : IsCoprime (mkM k u) Q'
              · rw [ite_eq_left hc', muPoly_mul_of_coprime hQ'm.ne_zero (mkM_ne_zero k u) hc'.symm,
                  Int.cast_mul]
              · rw [ite_eq_right hc', muPoly_mul_eq_zero_of_not_coprime hQ'm.ne_zero (mkM_ne_zero k u)
                  (fun h => hc' h.symm)]
                simp
            rw [hinner, norm_mul,
              show ∑ u ∈ (Finset.univ : Finset (Fin k → F)).filter (fun u => IsCoprime (mkM k u) Q'),
                (muPoly (mkM k u) : ℂ) = ((∑ u ∈ (Finset.univ : Finset (Fin k → F)).filter
                  (fun u => IsCoprime (mkM k u) Q'), muPoly (mkM k u) : ℤ) : ℂ) by push_cast; rfl,
              sum_muPoly_coprime_eq hQ'm k]
            have hmu_le : ‖(muPoly Q' : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]; exact_mod_cast abs_muPoly_le_one Q'
            have hsm_le : ∀ t ≤ k, q⁻¹ ^ t * ((smoothSet Q' t).card : ℝ) ≤ ((monicDivisors Qp).card : ℝ) := by
              intro t ht
              have h1 := weighted_smooth_sum_le_card_divisors hQ'm k
              have h2 : q⁻¹ ^ t * ((smoothSet Q' t).card : ℝ) ≤
                  ∑ j ∈ Finset.range (k + 1), q⁻¹ ^ j * ((smoothSet Q' j).card : ℝ) :=
                Finset.single_le_sum (f := fun j => q⁻¹ ^ j * ((smoothSet Q' j).card : ℝ))
                  (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
              have h3 : ((monicDivisors Q').card : ℝ) ≤ ((monicDivisors Qp).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (monicDivisors_subset_of_dvd hQm.ne_zero
                  ⟨g0, by linear_combination -hQ_eq⟩)
              exact h2.trans (h1.trans h3)
            have hnorm_sum_c :
                ‖((((smoothSet Q' k).card : ℤ) -
                    if 1 ≤ k then (Fintype.card F : ℤ) * (smoothSet Q' (k - 1)).card else 0 : ℤ) : ℂ)‖ ≤
                2 * ((monicDivisors Qp).card : ℝ) * q ^ k := by
              have hsub_le :
                  |((smoothSet Q' k).card : ℝ) -
                    if 1 ≤ k then q * ((smoothSet Q' (k - 1)).card : ℝ) else 0| ≤
                  ((smoothSet Q' k).card : ℝ) +
                    if 1 ≤ k then q * ((smoothSet Q' (k - 1)).card : ℝ) else 0 := by
                refine (abs_sub _ _).trans ?_
                rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by split_ifs <;> positivity)]
              have hk_b : ((smoothSet Q' k).card : ℝ) ≤ ((monicDivisors Qp).card : ℝ) * q ^ k := by
                have := hsm_le k le_rfl
                have hmul := mul_le_mul_of_nonneg_right this (pow_nonneg hq_pos.le k)
                rwa [mul_comm (q⁻¹ ^ k), mul_assoc, ← mul_pow, inv_mul_cancel₀ hq_pos.ne', one_pow,
                  mul_one] at hmul
              have hkm_b : (if 1 ≤ k then q * ((smoothSet Q' (k - 1)).card : ℝ) else 0) ≤
                  ((monicDivisors Qp).card : ℝ) * q ^ k := by
                split_ifs with hk1
                · have := hsm_le (k - 1) (by omega)
                  have hmul := mul_le_mul_of_nonneg_right this (pow_nonneg hq_pos.le k)
                  have hpow : q⁻¹ ^ (k - 1) * q ^ k = q := by
                    have hqk : q ^ k = q ^ (k - 1) * q := by
                      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
                    rw [hqk, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq_pos.ne', one_pow, one_mul]
                  calc q * ((smoothSet Q' (k - 1)).card : ℝ)
                      = (q⁻¹ ^ (k - 1) * ((smoothSet Q' (k - 1)).card : ℝ)) * q ^ k := by
                        rw [mul_comm (q⁻¹ ^ (k - 1)), mul_assoc, hpow, mul_comm]
                    _ ≤ ((monicDivisors Qp).card : ℝ) * q ^ k := hmul
                · positivity
              rw [Complex.norm_intCast]
              have hcast_r : (((((smoothSet Q' k).card : ℤ) -
                  if 1 ≤ k then (Fintype.card F : ℤ) * (smoothSet Q' (k - 1)).card else 0 : ℤ) : ℝ)) =
                  ((smoothSet Q' k).card : ℝ) -
                    if 1 ≤ k then q * ((smoothSet Q' (k - 1)).card : ℝ) else 0 := by
                dsimp only [q]; split_ifs <;> push_cast <;> rfl
              rw [hcast_r]; exact hsub_le.trans (by linarith)
            calc q ^ g.natDegree * (‖(muPoly Q' : ℂ)‖ *
                    ‖((((smoothSet Q' k).card : ℤ) -
                      if 1 ≤ k then (Fintype.card F : ℤ) * (smoothSet Q' (k - 1)).card else 0 : ℤ) : ℂ)‖)
                ≤ q ^ g.natDegree * (1 * (2 * ((monicDivisors Qp).card : ℝ) * q ^ k)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hmu_le hnorm_sum_c (norm_nonneg _) zero_le_one) (by positivity)
              _ = 2 * ((monicDivisors Qp).card : ℝ) * q ^ (g1.natDegree + k) * q ^ g0.natDegree := by
                  rw [hdeg_g, pow_add, pow_add]; ring
              _ = 2 * ((monicDivisors Qp).card : ℝ) * q ^ (d - r) * q ^ g0.natDegree := by
                  rw [show g1.natDegree + k = d - r by omega]
          · -- Filter is empty when g1.natDegree > d - r
            have hempty : (Finset.univ : Finset (Fin d → F)).filter
                (fun c => Qp ∣ mkM d c ∧ g ∣ mkM d c) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro c _ ⟨hQc, hgc⟩
              obtain ⟨t1, ht1⟩ := hQc
              have hdvd1 : g1 ∣ Q' * t1 := by
                have : g0 * g1 ∣ g0 * (Q' * t1) := by
                  rw [← mul_assoc, hQ_eq, ← ht1, hg_eq]; exact hgc
                exact (mul_dvd_mul_iff_left hg0.1.1.ne_zero).mp this
              obtain ⟨t2, ht2⟩ := hcop1.symm.dvd_of_dvd_mul_left hdvd1
              have hprod : Qp * g1 * t2 = mkM d c := by rw [ht1, ht2]; ring
              have ht2_ne : t2 ≠ 0 := fun h0 => by simp [h0] at hprod; exact mkM_ne_zero d c hprod.symm
              have hdeg := congrArg Polynomial.natDegree hprod
              rw [Polynomial.natDegree_mul (mul_ne_zero hQm.ne_zero hg1m.ne_zero) ht2_ne,
                Polynomial.natDegree_mul hQm.ne_zero hg1m.ne_zero, hQd, mkM_natDegree] at hdeg
              omega
            rw [hempty, Finset.sum_empty, norm_zero, mul_zero]
            positivity
      _ ≤ ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m),
            ((monicDivisors (H * mkV i m)).card : ℝ) *
              (2 * ((monicDivisors Qp).card : ℝ) * q ^ (d - r) * q ^ g0.natDegree) := by
          refine Finset.sum_le_sum fun g0 _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
            (by positivity)
      _ = 2 * ((monicDivisors Qp).card : ℝ) * ((monicDivisors (H * mkV i m)).card : ℝ) *
            q ^ (d - r) * ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ g0.natDegree := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  -- Square, apply Cauchy-Schwarz over g0 ∣ Qp, swap sums, and apply divisor bounds
  have hdivQ : ((monicDivisors Qp).card : ℝ) ≤ C₁ * q ^ (ε / 4 * (d : ℝ)) := by
    refine (hdiv Qp hQm.ne_zero).trans ?_
    rw [hQd]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq_ge1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hrd) (by linarith)))
      hC₁_pos.le
  have hdivHm : ∀ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
      ((monicDivisors (H * mkV i m)).card : ℝ) ≤ C₁ * q ^ (ε / 2 * (d : ℝ)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine (hdiv (H * mkV i m) (mul_ne_zero hH hm)).trans ?_
    have hdeg_le : (H * mkV i m).natDegree ≤ 2 * d := by
      rw [Polynomial.natDegree_mul hH hm]
      have := mkV_natDegree_lt_of_pos hi m; omega
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_) hC₁_pos.le
    have hdeg_r : ((H * mkV i m).natDegree : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hdeg_le
    nlinarith
  have hswap_g0 :
      ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
        ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ (2 * g0.natDegree) ≤
      ((monicDivisors Qp).card : ℝ) * q ^ (2 * r + (i - r)) := by
    calc ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
            ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ (2 * g0.natDegree)
        = ∑ g0 ∈ monicDivisors Qp,
            (((Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0 ∧ g0 ∣ mkV i m)).card : ℝ) *
              q ^ (2 * g0.natDegree) := by
          trans ∑ m : Fin i → F, ∑ g0 ∈ monicDivisors Qp,
              if (mkV i m ≠ 0 ∧ g0 ∣ mkV i m) then q ^ (2 * g0.natDegree) else 0
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm0 : mkV i m ≠ 0 <;> simp [hm0, Finset.sum_filter]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g0 _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _g0 ∈ monicDivisors Qp, q ^ (2 * r + (i - r)) := by
          refine Finset.sum_le_sum fun g0 hg0 => ?_
          have ⟨hg0m, hg0Q⟩ := (mem_monicDivisors hQm.ne_zero).mp hg0
          have hdg0_r : g0.natDegree ≤ r := by
            rw [← hQd]; exact Polynomial.natDegree_le_of_dvd hg0Q hQm.ne_zero
          by_cases hgi : i ≤ g0.natDegree
          · rw [card_V_div_nz_eq_zero hgi]; simp; positivity
          · push Not at hgi
            have hcnt : ((Finset.univ : Finset (Fin i → F)).filter
                (fun m => mkV i m ≠ 0 ∧ g0 ∣ mkV i m)).card ≤ (Fintype.card F) ^ (i - g0.natDegree) := by
              refine (Finset.card_le_card ?_).trans (card_V_div_le hg0m)
              intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm.2
            calc (((Finset.univ : Finset (Fin i → F)).filter
                    (fun m => mkV i m ≠ 0 ∧ g0 ∣ mkV i m)).card : ℝ) * q ^ (2 * g0.natDegree)
                ≤ q ^ (i - g0.natDegree) * q ^ (2 * g0.natDegree) :=
                  mul_le_mul_of_nonneg_right (by dsimp only [q]; exact_mod_cast hcnt) (by positivity)
              _ = q ^ (i + g0.natDegree) := by rw [← pow_add]; congr 1; omega
              _ ≤ q ^ (2 * r + (i - r)) :=
                  pow_le_pow_right₀ hq_ge1 (by omega)
      _ = ((monicDivisors Qp).card : ℝ) * q ^ (2 * r + (i - r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
          ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c),
            Kl ψ (mkM d c) (H * mkV i m) 0‖ ^ 2
      ≤ ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
          (2 * ((monicDivisors Qp).card : ℝ) * ((monicDivisors (H * mkV i m)).card : ℝ) *
            q ^ (d - r) *
            ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ g0.natDegree) ^ 2 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hpt m hm) 2
    _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
          4 * ((monicDivisors Qp).card : ℝ) ^ 3 * (C₁ * q ^ (ε / 2 * (d : ℝ))) ^ 2 *
            q ^ (2 * (d - r)) *
            ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ (2 * g0.natDegree) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hcs : (∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ g0.natDegree) ^ 2 ≤
            ((monicDivisors Qp).card : ℝ) *
              ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ (2 * g0.natDegree) := by
          calc _ ≤ (((monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m)).card : ℝ) *
                  ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), (q ^ g0.natDegree) ^ 2 :=
                sq_sum_le_card_mul_sum_sq
            _ ≤ ((monicDivisors Qp).card : ℝ) *
                  ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ (2 * g0.natDegree) := by
                refine mul_le_mul (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
                  (Finset.sum_le_sum fun g0 _ => by rw [← pow_mul, mul_comm])
                  (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have hsq_div : ((monicDivisors (H * mkV i m)).card : ℝ) ^ 2 ≤
            (C₁ * q ^ (ε / 2 * (d : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hdivHm m hm) 2
        calc _ = 4 * ((monicDivisors Qp).card : ℝ) ^ 2 *
                ((monicDivisors (H * mkV i m)).card : ℝ) ^ 2 * (q ^ (d - r)) ^ 2 *
                (∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ g0.natDegree) ^ 2 := by
              ring
          _ ≤ 4 * ((monicDivisors Qp).card : ℝ) ^ 2 * (C₁ * q ^ (ε / 2 * (d : ℝ))) ^ 2 *
                q ^ (2 * (d - r)) *
                (((monicDivisors Qp).card : ℝ) *
                  ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ (2 * g0.natDegree)) := by
              rw [show (q ^ (d - r)) ^ 2 = q ^ (2 * (d - r)) by rw [← pow_mul, mul_comm]]
              gcongr
          _ = _ := by ring
    _ = 4 * ((monicDivisors Qp).card : ℝ) ^ 3 * (C₁ * q ^ (ε / 2 * (d : ℝ))) ^ 2 *
          q ^ (2 * (d - r)) *
          ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
            ∑ g0 ∈ (monicDivisors Qp).filter (fun g0 => g0 ∣ mkV i m), q ^ (2 * g0.natDegree) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * ((monicDivisors Qp).card : ℝ) ^ 4 * (C₁ * q ^ (ε / 2 * (d : ℝ))) ^ 2 *
          q ^ (2 * (d - r) + (2 * r + (i - r))) := by
        have := mul_le_mul_of_nonneg_left hswap_g0
          (show 0 ≤ 4 * ((monicDivisors Qp).card : ℝ) ^ 3 * (C₁ * q ^ (ε / 2 * (d : ℝ))) ^ 2 *
            q ^ (2 * (d - r)) by positivity)
        calc _ ≤ _ := this
          _ = _ := by rw [pow_add]; ring
    _ ≤ 4 * (C₁ * q ^ (ε / 4 * (d : ℝ))) ^ 4 * (C₁ * q ^ (ε / 2 * (d : ℝ))) ^ 2 *
          q ^ (2 * d + (i - r)) := by
        rw [show 2 * (d - r) + (2 * r + (i - r)) = 2 * d + (i - r) by omega]
        gcongr
    _ = 4 * C₁ ^ 6 * q ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2 + ε * (d : ℝ))) := by
        have h1 : (q ^ (ε / 4 * (d : ℝ))) ^ 4 = q ^ (ε * (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
        have h2 : (q ^ (ε / 2 * (d : ℝ))) ^ 2 = q ^ (ε * (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
        have h3 : q ^ (2 * d + (i - r)) = q ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        calc 4 * (C₁ * q ^ (ε / 4 * (d : ℝ))) ^ 4 * (C₁ * q ^ (ε / 2 * (d : ℝ))) ^ 2 *
              q ^ (2 * d + (i - r))
            = 4 * C₁ ^ 6 * ((q ^ (ε / 4 * (d : ℝ))) ^ 4 * (q ^ (ε / 2 * (d : ℝ))) ^ 2 *
                q ^ (2 * d + (i - r))) := by ring
          _ = 4 * C₁ ^ 6 * (q ^ (ε * (d : ℝ)) * q ^ (ε * (d : ℝ)) *
                q ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2))) := by rw [h1, h2, h3]
          _ = 4 * C₁ ^ 6 * q ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2 + ε * (d : ℝ))) := by
              rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 2; ring

/-- Unconditional proof of the full `j = 0` slice of `O30`. -/
theorem o30_j_zero (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r d i : ℕ) (Q : Fin r → F) (H : Polynomial F),
        H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + H.natDegree ≤ 2 * d →
        ∀ f : (Fin 0 → F) → ℂ,
          (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
            ‖∑ l : Fin 0 → F,
              (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                Kl ψ (mkM d c) (H * mkV i m) (mkV 0 l)) * f l‖ ^ 2) ≤
          C * (Fintype.card F : ℝ) ^ (2 * ((d : ℝ) +
            (((i - r : ℕ) : ℝ) + ((0 - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
            ∑ l : Fin 0 → F, ‖f l‖ ^ 2 := by
  obtain ⟨C, hC_pos, hbound⟩ := o30_column_zero_bound ψ hψ ε hε
  refine ⟨C, hC_pos, fun r d i Q H hH hQH hrd hi hid f => ?_⟩
  let l0 : Fin 0 → F := Fin.elim0
  have huniv : (Finset.univ : Finset (Fin 0 → F)) = {l0} := by
    ext l; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext x; exact x.elim0
  simp only [huniv, Finset.sum_singleton, mkV_zero_dim, Nat.zero_sub, Nat.cast_zero, add_zero]
  simp_rw [norm_mul, mul_pow]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hbound r d i Q H hH hQH hrd hi hid) (sq_nonneg _)

/-- Exact Mobius un-sieving identity expressing `∑_{c ∈ M_d, Q ∣ c} Kl_c(H * m, l)`
in terms of the unfiltered determinant-congruence sums `unfilteredU`. -/
theorem kl_sum_eq_mobius_unfiltered (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {r d i : ℕ} (Q : Fin r → F) (H : Polynomial F)
    (hH : H ≠ 0) (hQH : IsCoprime (mkM r Q) H) (hrd : r ≤ d) (hi : 1 ≤ i)
    {m : Fin i → F} (hm : mkV i m ≠ 0) (l : Polynomial F) :
    ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
      Kl ψ (mkM d c) (H * mkV i m) l =
    ∑ b0 ∈ (monicDivisors H).filter (fun b0 => b0.natDegree ≤ min (d - r) (i - 1)),
      (muPoly b0 : ℂ) * (Fintype.card F : ℂ) ^ b0.natDegree *
        if b0 ∣ mkV i m then unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) l
        else 0 := by
  set Qp := mkM r Q
  have hQm : Qp.Monic := mkM_monic r Q
  have hQd : Qp.natDegree = r := mkM_natDegree r Q
  -- Clean direct derivation via Kl_comm + Mobius on (a, c)
  have hkl_unfilt : ∀ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c),
      Kl ψ (mkM d c) (H * mkV i m) l =
      ∑ b0 ∈ (monicDivisors H).filter (fun b0 => b0 ∣ mkM d c),
        (muPoly b0 : ℂ) *
          ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
            ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
              (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
              resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) := by
    intro c hc
    have hcm := mkM_monic d c
    have hcd := mkM_natDegree d c
    rw [Kl_comm ψ hcm, Kl_eq_sum_deg ψ d hcd]
    -- Replace unit filter by sum_{b0 | gcd(a, c)} mu(b0), noting b0 | (a, c) & ae ≡ H => b0 | H
    have hdet_eq : ∀ a : Fin d → F, IsCoprime (mkV d a) (mkM d c) →
        ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
          (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
          resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) =
        resChar ψ (mkM d c) (l * mkV d a + (H * mkV i m) * modInv (mkV d a) (mkM d c)) := by
      intro a ha
      set e0 : Fin d → F := fun t => ((H * modInv (mkV d a) (mkM d c)) %ₘ mkM d c).coeff t
      have he0 : mkV d e0 = (H * modInv (mkV d a) (mkM d c)) %ₘ mkM d c := mkV_of_modByMonic hcm hcd
      have hfilt : (Finset.univ : Finset (Fin d → F)).filter
          (fun e => mkM d c ∣ (mkV d a * mkV d e - H)) = {e0} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hde
          have hd1 := modInv_mul_dvd (mkV d a) (mkM d c) ha
          have hsub : mkM d c ∣ mkV d a * (mkV d e - H * modInv (mkV d a) (mkM d c)) := by
            have : mkV d a * (mkV d e - H * modInv (mkV d a) (mkM d c)) =
                (mkV d a * mkV d e - H) - H * (mkV d a * modInv (mkV d a) (mkM d c) - 1) := by ring
            rw [this]; exact dvd_sub hde (dvd_mul_of_dvd_right hd1 H)
          have hce := ha.symm.dvd_of_dvd_mul_left hsub
          have hmeq := (dvd_iff_modEq hcm).mp hce
          rw [← he0, (Polynomial.modByMonic_eq_self_iff hcm).mpr (by
            rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]; exact mkV_degree_lt d e)] at hmeq
          exact mkV_injective d hmeq
        · rintro rfl
          rw [he0]
          have h1 := modInv_mul_dvd (mkV d a) (mkM d c) ha
          have h2 := dvd_self_sub_modByMonic (A := H * modInv (mkV d a) (mkM d c)) hcm
          have : mkV d a * ((H * modInv (mkV d a) (mkM d c)) %ₘ mkM d c) - H =
              H * (mkV d a * modInv (mkV d a) (mkM d c) - 1) -
              mkV d a * (H * modInv (mkV d a) (mkM d c) - (H * modInv (mkV d a) (mkM d c)) %ₘ mkM d c) := by
            ring
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 H) (dvd_mul_of_dvd_right h2 _)
      rw [hfilt, Finset.sum_singleton]
      apply resChar_eq_of_dvd_sub ψ hcm
      rw [he0]
      have : (l * mkV d a + mkV i m * ((H * modInv (mkV d a) (mkM d c)) %ₘ mkM d c)) -
          (l * mkV d a + H * mkV i m * modInv (mkV d a) (mkM d c)) =
          -(mkV i m * (H * modInv (mkV d a) (mkM d c) - (H * modInv (mkV d a) (mkM d c)) %ₘ mkM d c)) := by
        ring
      rw [this]; exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_self_sub_modByMonic hcm) _)
    calc ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => IsCoprime (mkV d a) (mkM d c)),
            resChar ψ (mkM d c) (l * mkV d a + H * mkV i m * modInv (mkV d a) (mkM d c))
        = ∑ a : Fin d → F, (if IsCoprime (mkV d a) (mkM d c) then (1 : ℂ) else 0) *
            ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
              (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
              resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : IsCoprime (mkV d a) (mkM d c)
          · simp [ha, hdet_eq a ha]
          · simp [ha]
      _ = ∑ a : Fin d → F, ∑ b0 ∈ (monicDivisors (mkM d c)).filter (fun b0 => b0 ∣ mkV d a),
            (muPoly b0 : ℂ) *
              ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hind : (if IsCoprime (mkV d a) (mkM d c) then (1 : ℂ) else 0) =
              ∑ b0 ∈ (monicDivisors (mkM d c)).filter (fun b0 => b0 ∣ mkV d a), (muPoly b0 : ℂ) := by
            set g0 := monicGcd (mkM d c) (mkV d a)
            have hg0m : g0.Monic := monicGcd_monic (Or.inl hcm.ne_zero)
            have hfilt : (monicDivisors (mkM d c)).filter (fun b0 => b0 ∣ mkV d a) = monicDivisors g0 := by
              ext b0; simp only [Finset.mem_filter, mem_monicDivisors hcm.ne_zero, mem_monicDivisors hg0m.ne_zero]
              exact ⟨fun ⟨⟨hbm, hbc⟩, hba⟩ => ⟨hbm, dvd_monicGcd hbc hba⟩,
                fun ⟨hbm, hbg⟩ => ⟨⟨hbm, hbg.trans (monicGcd_dvd_left _ _)⟩, hbg.trans (monicGcd_dvd_right _ _)⟩⟩
            rw [hfilt]
            have hms := congrArg (fun z : ℤ => (z : ℂ)) (muPoly_sum_divisors hg0m)
            simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at hms
            rw [hms]
            have : IsCoprime (mkV d a) (mkM d c) ↔ g0 = 1 := by
              rw [isCoprime_comm]; exact (monicGcd_eq_one_iff (Or.inl hcm.ne_zero)).symm
            simp [this]
          rw [hind, Finset.sum_mul]
      _ = ∑ b0 ∈ (monicDivisors H).filter (fun b0 => b0 ∣ mkM d c),
            (muPoly b0 : ℂ) *
              ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                  (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                  resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) := by
          have hpull : ∀ a : Fin d → F,
              ∑ b0 ∈ (monicDivisors (mkM d c)).filter (fun b0 => b0 ∣ mkV d a),
                (muPoly b0 : ℂ) *
                  ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                    (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                    resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) =
              ∑ b0 ∈ ((monicDivisors H).filter (fun b0 => b0 ∣ mkM d c)).filter (fun b0 => b0 ∣ mkV d a),
                (muPoly b0 : ℂ) *
                  ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                    (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                    resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) := by
            intro a
            by_cases hex : ((Finset.univ : Finset (Fin d → F)).filter
                (fun e => mkM d c ∣ (mkV d a * mkV d e - H))).Nonempty
            · obtain ⟨e0, he0⟩ := hex
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he0
              congr 1; ext b0
              simp only [Finset.mem_filter, mem_monicDivisors hcm.ne_zero, mem_monicDivisors hH]
              constructor
              · rintro ⟨⟨hbm, hbc⟩, hba⟩
                have hbH : b0 ∣ H := by
                  have h1 : b0 ∣ mkV d a * mkV d e0 - H := hbc.trans he0
                  have h2 : b0 ∣ mkV d a * mkV d e0 := dvd_mul_of_dvd_left hba _
                  have := dvd_sub h2 h1
                  simpa using this
                exact ⟨⟨⟨hbm, hbH⟩, hbc⟩, hba⟩
              · rintro ⟨⟨⟨hbm, _⟩, hbc⟩, hba⟩; exact ⟨⟨hbm, hbc⟩, hba⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hex; simp [hex]
          simp_rw [hpull, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b0 _ => ?_
          by_cases hbc : b0 ∣ mkM d c <;> simp [hbc, Finset.mul_sum]
  -- Swap sum over c and b0, then evaluate inner e-lift sum giving |b0| * 1_{b0 | m}
  calc ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c),
          Kl ψ (mkM d c) (H * mkV i m) l
      = ∑ b0 ∈ (monicDivisors H).filter (fun b0 => b0.natDegree ≤ d - r),
          (muPoly b0 : ℂ) *
            ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ b0 ∣ mkM d c),
              ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                  (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                  resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) := by
        rw [Finset.sum_congr rfl hkl_unfilt]
        have hswap_cb :
            ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c),
              ∑ b0 ∈ (monicDivisors H).filter (fun b0 => b0 ∣ mkM d c),
                (muPoly b0 : ℂ) *
                  ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                    ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                      (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                      resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) =
            ∑ b0 ∈ monicDivisors H,
              ∑ c : Fin d → F, (if Qp ∣ mkM d c then if b0 ∣ mkM d c then (muPoly b0 : ℂ) *
                ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                  ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                    (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                    resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) else 0 else 0) := by
          rw [Finset.sum_filter]
          trans ∑ c : Fin d → F, ∑ b0 ∈ monicDivisors H,
              if Qp ∣ mkM d c then if b0 ∣ mkM d c then (muPoly b0 : ℂ) *
                ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                  ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                    (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                    resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) else 0 else 0
          · refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hQc : Qp ∣ mkM d c <;> simp [hQc, Finset.sum_filter]
          · exact Finset.sum_comm
        rw [hswap_cb]
        have hsub : ∀ b0 ∈ monicDivisors H, b0.natDegree ≤ d - r ↔
            ∃ c : Fin d → F, Qp ∣ mkM d c ∧ b0 ∣ mkM d c := by
          intro b0 hb0
          have ⟨hbm, hbH⟩ := (mem_monicDivisors hH).mp hb0
          have hcop_bQ : IsCoprime b0 Qp := (isCoprime_dvd_right hQH hbH).symm
          constructor
          · intro hle
            let k := d - r - b0.natDegree
            have hm' := (hQm.mul hbm).mul (mkM_monic k 0)
            have hd' : (Qp * b0 * mkM k 0).natDegree = d := by
              rw [Polynomial.natDegree_mul (mul_ne_zero hQm.ne_zero hbm.ne_zero) (mkM_ne_zero k 0),
                Polynomial.natDegree_mul hQm.ne_zero hbm.ne_zero, hQd, mkM_natDegree]; omega
            obtain ⟨c, hc⟩ := mkM_surj hm' hd'
            exact ⟨c, hc ▸ ⟨b0 * mkM k 0, by ring⟩, hc ▸ ⟨Qp * mkM k 0, by ring⟩⟩
          · rintro ⟨c, hQc, hbc⟩
            obtain ⟨t1, ht1⟩ := hQc
            obtain ⟨t2, ht2⟩ := hcop_bQ.dvd_of_dvd_mul_left (ht1 ▸ hbc)
            have hprod : Qp * b0 * t2 = mkM d c := by rw [ht1, ht2]; ring
            have ht2_ne : t2 ≠ 0 := fun h0 => by simp [h0] at hprod; exact mkM_ne_zero d c hprod.symm
            have hdeg := congrArg Polynomial.natDegree hprod
            rw [Polynomial.natDegree_mul (mul_ne_zero hQm.ne_zero hbm.ne_zero) ht2_ne,
              Polynomial.natDegree_mul hQm.ne_zero hbm.ne_zero, hQd, mkM_natDegree] at hdeg
            omega
        have hkeep :
            ∑ b0 ∈ monicDivisors H,
              ∑ c : Fin d → F, (if Qp ∣ mkM d c then if b0 ∣ mkM d c then (muPoly b0 : ℂ) *
                ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                  ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                    (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                    resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) else 0 else 0) =
            ∑ b0 ∈ (monicDivisors H).filter (fun b0 => b0.natDegree ≤ d - r),
              ∑ c : Fin d → F, (if Qp ∣ mkM d c then if b0 ∣ mkM d c then (muPoly b0 : ℂ) *
                ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                  ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                    (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                    resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) else 0 else 0) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro b0 hb0 hnot
          simp only [Finset.mem_filter, hb0, true_and] at hnot
          apply Finset.sum_eq_zero; intro c _
          by_cases hQc : Qp ∣ mkM d c <;> by_cases hbc : b0 ∣ mkM d c
          · exact absurd ((hsub b0 hb0).mpr ⟨c, hQc, hbc⟩) hnot
          · simp [hQc, hbc]
          · simp [hQc]
          · simp [hQc]
        -- Finish re-arranging filters
        rw [hkeep]
        refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => by by_cases h1 : Qp ∣ mkM d c <;> by_cases h2 : b0 ∣ mkM d c <;> simp [h1, h2]
    _ = ∑ b0 ∈ (monicDivisors H).filter (fun b0 => b0.natDegree ≤ min (d - r) (i - 1)),
          (muPoly b0 : ℂ) * (Fintype.card F : ℂ) ^ b0.natDegree *
            if b0 ∣ mkV i m then unfilteredU ψ (d - b0.natDegree) Qp (H /ₘ b0) (mkV i m /ₘ b0) l
            else 0 := by
        -- For each b0 with b0.natDegree ≤ d - r, inner sum over c, a, e equals |b0| * 1_{b0 | m} * unfilteredU
        have heval : ∀ b0 ∈ (monicDivisors H).filter (fun b0 => b0.natDegree ≤ d - r),
            ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ b0 ∣ mkM d c),
              ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                  (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                  resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) =
            (Fintype.card F : ℂ) ^ b0.natDegree *
              if b0 ∣ mkV i m then unfilteredU ψ (d - b0.natDegree) Qp (H /ₘ b0) (mkV i m /ₘ b0) l
              else 0 := by
          intro b0 hb0
          simp only [Finset.mem_filter, mem_monicDivisors hH] at hb0
          obtain ⟨⟨hbm, hbH⟩, hbd⟩ := hb0
          have hcop_bQ : IsCoprime b0 Qp := (isCoprime_dvd_right hQH hbH).symm
          set d' := d - b0.natDegree
          have hb_eq : b0 * (H /ₘ b0) = H := mul_divByMonic_eq_of_dvd hbm hbH
          have hdb_le_d : b0.natDegree ≤ d := by omega
          by_cases hd'0 : d' = 0
          · -- Degenerate subcase b0.natDegree = d (so r = 0, Qp = 1, single c with mkM d c = b0, a = 0)
            have hdb_eq : b0.natDegree = d := by omega
            have hr0 : r = 0 := by omega
            have hQp1 : Qp = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQm (by omega)
            obtain ⟨cb, hcb⟩ := mkM_surj hbm hdb_eq
            have hc_filt : (Finset.univ : Finset (Fin d → F)).filter
                (fun c => Qp ∣ mkM d c ∧ b0 ∣ mkM d c) = {cb} := by
              ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQp1, one_dvd,
                Finset.mem_singleton]
              constructor
              · intro hbc
                obtain ⟨k, hk⟩ := hbc
                have hk0 : k ≠ 0 := fun h0 => by simp [h0] at hk; exact mkM_ne_zero d c hk
                have hkd : k.natDegree = 0 := by
                  have := congrArg Polynomial.natDegree hk
                  rw [mkM_natDegree, Polynomial.natDegree_mul hbm.ne_zero hk0, hdb_eq] at this; omega
                have hklc : k.leadingCoeff = 1 := by
                  have := congrArg Polynomial.leadingCoeff hk
                  rw [Polynomial.leadingCoeff_mul, hbm.leadingCoeff, one_mul,
                    (mkM_monic d c).leadingCoeff] at this; exact this.symm
                rw [Polynomial.eq_one_of_monic_natDegree_zero hklc hkd, mul_one] at hk
                exact mkM_injective d (hk.trans hcb.symm)
              · rintro rfl; rw [hcb]
            have ha_filt : (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a) = {0} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hba; by_contra ha0
                have hne : mkV d a ≠ 0 := fun h0 => ha0 ((mkV_eq_zero_iff d a).mp h0)
                have hd1 : 1 ≤ d := by
                  by_contra hz
                  have : mkV d a = 0 := by
                    unfold mkV; apply Finset.sum_eq_zero; intro t _; exact absurd t.isLt (by omega)
                  exact hne this
                have hle := Polynomial.natDegree_le_of_dvd hba hne
                have hlt := mkV_natDegree_lt_of_pos hd1 a; omega
              · rintro rfl; simp [mkV_zero]
            have hU0 : unfilteredU ψ d' Qp (H /ₘ b0) (mkV i m /ₘ b0) l = 1 := by
              rw [hd'0]; unfold unfilteredU
              have hu0 : ∀ P : Polynomial F, resChar ψ 1 P = 1 := fun P => by
                simp [resChar, Polynomial.modByMonic_one, AddChar.map_zero_eq_one]
              have hfin0 : (Finset.univ : Finset (Fin 0 → F)) = {0} := by
                ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext t; exact t.elim0
              simp [hQp1, mkM_zero_dim, mkV_zero_dim, hu0]
            rw [hc_filt, ha_filt, Finset.sum_singleton, Finset.sum_singleton, hcb, mkV_zero, hU0]
            have he_univ : (Finset.univ : Finset (Fin d → F)).filter
                (fun e => b0 ∣ (0 * mkV d e - H)) = Finset.univ := by
              ext e; simp [hbH]
            rw [he_univ]
            simp only [mul_zero, zero_add]
            by_cases hd0 : d = 0
            · have hb0_deg0 : b0.natDegree = 0 := by omega
              have hb1 : b0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hbm hb0_deg0
              subst hd0; simp [hb1, resChar, Polynomial.modByMonic_one, AddChar.map_zero_eq_one]
            · have hd_pos : 1 ≤ d := by omega
              rw [sum_resChar_eq ψ hψ hbm (by omega) d hdb_eq (mkV i m)]
              by_cases hbm_dvd : b0 ∣ mkV i m <;> simp [hbm_dvd, hdb_eq]
          · have hd'_pos : 1 ≤ d' := by omega
            -- Reindex c = b0 * c', a = b0 * a', e = e0 + c' * u
            have hstep_c :
                ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Qp ∣ mkM d c ∧ b0 ∣ mkM d c),
                  ∑ a ∈ (Finset.univ : Finset (Fin d → F)).filter (fun a => b0 ∣ mkV d a),
                    ∑ e ∈ (Finset.univ : Finset (Fin d → F)).filter
                      (fun e => mkM d c ∣ (mkV d a * mkV d e - H)),
                      resChar ψ (mkM d c) (l * mkV d a + mkV i m * mkV d e) =
                ∑ c' ∈ (Finset.univ : Finset (Fin d' → F)).filter (fun c' => Qp ∣ mkM d' c'),
                  ∑ a' : Fin d' → F,
                    ∑ e0 ∈ (Finset.univ : Finset (Fin d' → F)).filter
                      (fun e0 => mkM d' c' ∣ (mkV d' a' * mkV d' e0 - H /ₘ b0)),
                      (resChar ψ (mkM d' c') (l * mkV d' a') *
                        resChar ψ (b0 * mkM d' c') (mkV i m * mkV d' e0) *
                        ∑ u : Fin b0.natDegree → F, resChar ψ b0 (mkV i m * mkV b0.natDegree u)) := by
              refine (Finset.sum_bij (fun c' _ => fun t : Fin d => (b0 * mkM d' c').coeff t)
                ?_ ?_ ?_ ?_).symm
              · intro c' hc'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
                have hm' := hbm.mul (mkM_monic d' c')
                have hd'' : (b0 * mkM d' c').natDegree = d := by
                  rw [Polynomial.natDegree_mul hbm.ne_zero (mkM_ne_zero d' c'), mkM_natDegree]; omega
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkM_of_monic hm' hd'']
                exact ⟨dvd_mul_of_dvd_right hc' b0, dvd_mul_right _ _⟩
              · intro c₁ _ c₂ _ heq
                have hm₁ := hbm.mul (mkM_monic d' c₁)
                have hm₂ := hbm.mul (mkM_monic d' c₂)
                have hd₁ : (b0 * mkM d' c₁).natDegree = d := by
                  rw [Polynomial.natDegree_mul hbm.ne_zero (mkM_ne_zero d' c₁), mkM_natDegree]; omega
                have hd₂ : (b0 * mkM d' c₂).natDegree = d := by
                  rw [Polynomial.natDegree_mul hbm.ne_zero (mkM_ne_zero d' c₂), mkM_natDegree]; omega
                have hpeq : b0 * mkM d' c₁ = b0 * mkM d' c₂ := by
                  rw [← mkM_of_monic hm₁ hd₁, ← mkM_of_monic hm₂ hd₂]; exact congrArg (mkM d) heq
                exact mkM_injective d' (mul_left_cancel₀ hbm.ne_zero hpeq)
              · intro c hc
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                have hqm := divByMonic_monic (mkM_monic d c) hbm hc.2
                have hqd : (mkM d c /ₘ b0).natDegree = d' := by
                  rw [divByMonic_natDegree_eq (mkM_monic d c) hbm hc.2, mkM_natDegree]
                obtain ⟨c', hc'⟩ := mkM_surj hqm hqd
                have hQ_dvd : Qp ∣ mkM d' c' := by
                  rw [hc']
                  exact hcop_bQ.symm.dvd_of_dvd_mul_left
                    (by rw [mul_divByMonic_eq_of_dvd hbm hc.2]; exact hc.1)
                refine ⟨c', by simp [hQ_dvd], ?_⟩
                funext t
                rw [hc', mul_divByMonic_eq_of_dvd hbm hc.2]
                simp [mkM, mkV_coeff, t.isLt, Polynomial.coeff_X_pow, show (t : ℕ) ≠ d by omega]
              · intro c' _
                have hmc := hbm.mul (mkM_monic d' c')
                have hdc : (b0 * mkM d' c').natDegree = d := by
                  rw [Polynomial.natDegree_mul hbm.ne_zero (mkM_ne_zero d' c'), mkM_natDegree]; omega
                rw [mkM_of_monic hmc hdc]
                refine Finset.sum_bij (fun a' _ => fun t : Fin d => (b0 * mkV d' a').coeff t)
                  ?_ ?_ ?_ ?_
                · intro a' _
                  have hda : (b0 * mkV d' a').degree < d := by
                    by_cases h0 : b0 * mkV d' a' = 0
                    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                    · have ha0 := right_ne_zero_of_mul h0
                      rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hbm.ne_zero ha0]
                      have := mkV_natDegree_lt_of_pos hd'_pos a'
                      exact_mod_cast (show b0.natDegree + (mkV d' a').natDegree < d by omega)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkV_of_degree_lt hda]
                  exact dvd_mul_right _ _
                · intro a₁ _ a₂ _ heq
                  have hda : ∀ a' : Fin d' → F, (b0 * mkV d' a').degree < d := fun a' => by
                    by_cases h0 : b0 * mkV d' a' = 0
                    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                    · have ha0 := right_ne_zero_of_mul h0
                      rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hbm.ne_zero ha0]
                      have := mkV_natDegree_lt_of_pos hd'_pos a'
                      exact_mod_cast (show b0.natDegree + (mkV d' a').natDegree < d by omega)
                  have hpeq : b0 * mkV d' a₁ = b0 * mkV d' a₂ := by
                    rw [← mkV_of_degree_lt (hda a₁), ← mkV_of_degree_lt (hda a₂)]
                    exact congrArg (mkV d) heq
                  exact mkV_injective d' (mul_left_cancel₀ hbm.ne_zero hpeq)
                · intro a ha
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                  have hda := divByMonic_degree_lt_of_dvd hbm (mkV_degree_lt d a) ha
                  refine ⟨fun t => (mkV d a /ₘ b0).coeff t, Finset.mem_univ _, ?_⟩
                  funext t
                  rw [mkV_of_degree_lt hda, mul_divByMonic_eq_of_dvd hbm ha, mkV_coeff,
                    dite_eq_left t.isLt]
                · intro a' _
                  have hda : (b0 * mkV d' a').degree < d := by
                    by_cases h0 : b0 * mkV d' a' = 0
                    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                    · have ha0 := right_ne_zero_of_mul h0
                      rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hbm.ne_zero ha0]
                      have := mkV_natDegree_lt_of_pos hd'_pos a'
                      exact_mod_cast (show b0.natDegree + (mkV d' a').natDegree < d by omega)
                  rw [mkV_of_degree_lt hda]
                  -- Reindex e = e0 + mkM d' c' * u
                  set cm' := mkM d' c'
                  have hcm'm := mkM_monic d' c'
                  have hcm'd := mkM_natDegree d' c'
                  simp_rw [Finset.mul_sum]
                  rw [← Finset.sum_product']
                  refine Finset.sum_bij
                    (fun p _ => fun t : Fin d => (mkV d' p.1 + cm' * mkV b0.natDegree p.2).coeff t)
                    ?_ ?_ ?_ ?_
                  · intro ⟨e0, u⟩ hp
                    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                    have hde : (mkV d' e0 + cm' * mkV b0.natDegree u).degree < d := by
                      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
                      · exact (mkV_degree_lt d' e0).trans_le (by exact_mod_cast (show d' ≤ d by omega))
                      · by_cases h0 : cm' * mkV b0.natDegree u = 0
                        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                        · have hu0 := right_ne_zero_of_mul h0
                          have hb_pos : 1 ≤ b0.natDegree := by
                            by_contra hz
                            have hu_zero : mkV b0.natDegree u = 0 := by
                              unfold mkV; apply Finset.sum_eq_zero; intro t _; exact absurd t.isLt (by omega)
                            exact hu0 hu_zero
                          rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hcm'm.ne_zero hu0, hcm'd]
                          have := mkV_natDegree_lt_of_pos hb_pos u
                          exact_mod_cast (show d' + (mkV b0.natDegree u).natDegree < d by omega)
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkV_of_degree_lt hde]
                    have heq_sub : b0 * mkV d' a' * (mkV d' e0 + cm' * mkV b0.natDegree u) - H =
                        b0 * (mkV d' a' * mkV d' e0 - H /ₘ b0) +
                        (b0 * cm') * (mkV d' a' * mkV b0.natDegree u) := by
                      linear_combination hb_eq
                    rw [heq_sub]
                    exact dvd_add (mul_dvd_mul_left b0 hp.1) (dvd_mul_right _ _)
                  · intro ⟨e₁, u₁⟩ _ ⟨e₂, u₂⟩ _ heq
                    have hde : ∀ (e0 : Fin d' → F) (u : Fin b0.natDegree → F),
                        (mkV d' e0 + cm' * mkV b0.natDegree u).degree < d := fun e0 u => by
                      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
                      · exact (mkV_degree_lt d' e0).trans_le (by exact_mod_cast (show d' ≤ d by omega))
                      · by_cases h0 : cm' * mkV b0.natDegree u = 0
                        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                        · have hu0 := right_ne_zero_of_mul h0
                          have hb_pos : 1 ≤ b0.natDegree := by
                            by_contra hz
                            have hu_zero : mkV b0.natDegree u = 0 := by
                              unfold mkV; apply Finset.sum_eq_zero; intro t _; exact absurd t.isLt (by omega)
                            exact hu0 hu_zero
                          rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hcm'm.ne_zero hu0, hcm'd]
                          have := mkV_natDegree_lt_of_pos hb_pos u
                          exact_mod_cast (show d' + (mkV b0.natDegree u).natDegree < d by omega)
                    have hpeq : mkV d' e₁ + cm' * mkV b0.natDegree u₁ =
                        mkV d' e₂ + cm' * mkV b0.natDegree u₂ := by
                      rw [← mkV_of_degree_lt (hde e₁ u₁), ← mkV_of_degree_lt (hde e₂ u₂)]
                      exact congrArg (mkV d) heq
                    have hmod : mkV d' e₁ = mkV d' e₂ := by
                      have hd1 : cm' ∣ mkV d' e₁ - mkV d' e₂ :=
                        ⟨mkV b0.natDegree u₂ - mkV b0.natDegree u₁, by linear_combination hpeq⟩
                      have hmeq := (dvd_iff_modEq hcm'm).mp hd1
                      rwa [(Polynomial.modByMonic_eq_self_iff hcm'm).mpr (by
                          rw [Polynomial.degree_eq_natDegree hcm'm.ne_zero, hcm'd]; exact mkV_degree_lt d' e₁),
                        (Polynomial.modByMonic_eq_self_iff hcm'm).mpr (by
                          rw [Polynomial.degree_eq_natDegree hcm'm.ne_zero, hcm'd]; exact mkV_degree_lt d' e₂)] at hmeq
                    have he12 : e₁ = e₂ := mkV_injective d' hmod
                    subst he12
                    have hu12 : mkV b0.natDegree u₁ = mkV b0.natDegree u₂ :=
                      mul_left_cancel₀ hcm'm.ne_zero (add_left_cancel hpeq)
                    exact Prod.ext rfl (mkV_injective _ hu12)
                  · intro e he
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
                    set e0 : Fin d' → F := fun t => (mkV d e %ₘ cm').coeff t
                    set u : Fin b0.natDegree → F := fun t => (mkV d e /ₘ cm').coeff t
                    have he0_eq : mkV d' e0 = mkV d e %ₘ cm' := mkV_of_modByMonic hcm'm hcm'd
                    have hu_deg : (mkV d e /ₘ cm').degree < b0.natDegree := by
                      by_cases h0 : mkV d e /ₘ cm' = 0
                      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
                      · have hdiv_eq := Polynomial.modByMonic_add_div (mkV d e) cm'
                        have hlt_r : (mkV d e %ₘ cm').degree < cm'.degree :=
                          Polynomial.degree_modByMonic_lt _ hcm'm
                        have hlt_sum : (cm' * (mkV d e /ₘ cm')).degree < d := by
                          rw [show cm' * (mkV d e /ₘ cm') = mkV d e - mkV d e %ₘ cm' by linear_combination hdiv_eq]
                          exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt (mkV_degree_lt d e)
                            (hlt_r.trans_le (by rw [Polynomial.degree_eq_natDegree hcm'm.ne_zero, hcm'd]; exact_mod_cast (show d' ≤ d by omega))))
                        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hcm'm.ne_zero h0),
                          Polynomial.natDegree_mul hcm'm.ne_zero h0, hcm'd] at hlt_sum
                        rw [Polynomial.degree_eq_natDegree h0]
                        have hlt_nat : d' + (mkV d e /ₘ cm').natDegree < d := by exact_mod_cast hlt_sum
                        exact_mod_cast (show (mkV d e /ₘ cm').natDegree < b0.natDegree by omega)
                    have hu_eq : mkV b0.natDegree u = mkV d e /ₘ cm' := mkV_of_degree_lt hu_deg
                    have hsum_e : mkV d' e0 + cm' * mkV b0.natDegree u = mkV d e := by
                      rw [he0_eq, hu_eq]; exact Polynomial.modByMonic_add_div (mkV d e) cm'
                    refine ⟨(e0, u), ?_, ?_⟩
                    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [← hsum_e] at he
                      have h1 : b0 * cm' ∣ b0 * (mkV d' a' * mkV d' e0 - H /ₘ b0) := by
                        have : b0 * (mkV d' a' * mkV d' e0 - H /ₘ b0) =
                            (b0 * mkV d' a' * (mkV d' e0 + cm' * mkV b0.natDegree u) - H) -
                            (b0 * cm') * (mkV d' a' * mkV b0.natDegree u) := by linear_combination -hb_eq
                        rw [this]; exact dvd_sub he (dvd_mul_right _ _)
                      exact ⟨(mul_dvd_mul_iff_left hbm.ne_zero).mp h1, trivial⟩
                    · funext t; rw [hsum_e, mkV_coeff, dite_eq_left t.isLt]
                  · intro ⟨e0, u⟩ _
                    have hde : (mkV d' e0 + cm' * mkV b0.natDegree u).degree < d := by
                      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
                      · exact (mkV_degree_lt d' e0).trans_le (by exact_mod_cast (show d' ≤ d by omega))
                      · by_cases h0 : cm' * mkV b0.natDegree u = 0
                        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
                        · have hu0 := right_ne_zero_of_mul h0
                          have hb_pos : 1 ≤ b0.natDegree := by
                            by_contra hz
                            have hu_zero : mkV b0.natDegree u = 0 := by
                              unfold mkV; apply Finset.sum_eq_zero; intro t _; exact absurd t.isLt (by omega)
                            exact hu0 hu_zero
                          rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hcm'm.ne_zero hu0, hcm'd]
                          have := mkV_natDegree_lt_of_pos hb_pos u
                          exact_mod_cast (show d' + (mkV b0.natDegree u).natDegree < d by omega)
                    rw [mkV_of_degree_lt hde]
                    have h1 : resChar ψ (b0 * cm') (l * (b0 * mkV d' a')) = resChar ψ cm' (l * mkV d' a') := by
                      rw [show l * (b0 * mkV d' a') = b0 * (l * mkV d' a') by ring]
                      exact resChar_mul_cancel ψ hbm hcm'm (by rwa [hcm'd]) _
                    have h2 : resChar ψ (b0 * cm') (mkV i m * (cm' * mkV b0.natDegree u)) =
                        resChar ψ b0 (mkV i m * mkV b0.natDegree u) := by
                      by_cases hb0d : b0.natDegree = 0
                      · have hb1 := Polynomial.eq_one_of_monic_natDegree_zero hbm hb0d
                        have hu_zero : mkV b0.natDegree u = 0 := by
                          unfold mkV; apply Finset.sum_eq_zero; intro t _; exact absurd t.isLt (by omega)
                        simp [hb1, hu_zero, resChar]
                      · rw [mul_comm b0 cm', show mkV i m * (cm' * mkV b0.natDegree u) =
                            cm' * (mkV i m * mkV b0.natDegree u) by ring]
                        exact resChar_mul_cancel ψ hcm'm hbm (by omega) _
                    rw [show l * (b0 * mkV d' a') + mkV i m * (mkV d' e0 + cm' * mkV b0.natDegree u) =
                        l * (b0 * mkV d' a') + (mkV i m * mkV d' e0 + mkV i m * (cm' * mkV b0.natDegree u)) by ring,
                      resChar_add, resChar_add, h1, h2]
                    ring
            rw [hstep_c]
            have hsu : ∑ u : Fin b0.natDegree → F, resChar ψ b0 (mkV i m * mkV b0.natDegree u) =
                if b0 ∣ mkV i m then (Fintype.card F : ℂ) ^ b0.natDegree else 0 := by
              by_cases hb0d : b0.natDegree = 0
              · have hb1 := Polynomial.eq_one_of_monic_natDegree_zero hbm hb0d
                have hfin0 : (Finset.univ : Finset (Fin b0.natDegree → F)) = {0} := by
                  ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext t
                  exact absurd t.isLt (by omega)
                rw [hfin0, Finset.sum_singleton, hb1]; simp [resChar, Polynomial.modByMonic_one,
                  AddChar.map_zero_eq_one]
              · exact sum_resChar_eq ψ hψ hbm (by omega) b0.natDegree rfl (mkV i m)
            simp_rw [hsu]
            by_cases hbm_dvd : b0 ∣ mkV i m
            · simp only [hbm_dvd, ↓reduceIte]
              unfold unfilteredU
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c' _ =>
                Finset.sum_congr rfl fun a' _ =>
                  Finset.sum_congr rfl fun e0 _ => ?_
              have hme := mul_divByMonic_eq_of_dvd hbm hbm_dvd
              have hc2 : resChar ψ (b0 * mkM d' c') (mkV i m * mkV d' e0) =
                  resChar ψ (mkM d' c') ((mkV i m /ₘ b0) * mkV d' e0) := by
                rw [show mkV i m * mkV d' e0 = b0 * ((mkV i m /ₘ b0) * mkV d' e0) by
                  linear_combination -hme * mkV d' e0]
                exact resChar_mul_cancel ψ hbm (mkM_monic d' c') (by rw [mkM_natDegree]; omega) _
              rw [hc2, resChar_add]; ring
            · simp [hbm_dvd]
        rw [Finset.sum_congr rfl (fun b0 hb0 => by rw [heval b0 hb0])]
        simp_rw [mul_assoc]
        symm
        apply Finset.sum_subset
        · intro b0 hb0
          simp only [Finset.mem_filter, le_min_iff] at hb0 ⊢
          exact ⟨hb0.1, hb0.2.1⟩
        · intro b0 hb0 hnot
          simp only [Finset.mem_filter, le_min_iff] at hb0 hnot
          have hgt : i - 1 < b0.natDegree := Nat.lt_of_not_ge (fun h => hnot ⟨hb0.1, hb0.2, h⟩)
          have hndvd : ¬ b0 ∣ mkV i m := by
            intro hdvd
            have hle := Polynomial.natDegree_le_of_dvd hdvd hm
            have hlt := mkV_natDegree_lt_of_pos hi m
            omega
          simp [hndvd]

end ColumnZeroAndMobiusReduction

section LosslessO41ToO30Bridge

variable {F : Type*} [Field F] [Fintype F]

/-- Exact `(a, e)`-swap identity matching O41's Fourier kernel `KloostermanIncSum`
with O30's unfiltered determinant-congruence sum `unfilteredU`. -/
lemma KloostermanIncSum_eq_unfilteredU (ψ : AddChar F ℂ) (Q H : Polynomial F)
    (d i j : ℕ) (m : Fin i → F) (l : Fin j → F) :
    KloostermanIncSum ψ Q H d i j m l =
      unfilteredU ψ d Q H (mkV i m) (mkV j l) := by
  unfold KloostermanIncSum unfilteredU resChar
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mkM_natDegree d c]
  have hdvd : (mkM d c ∣ mkV d e * mkV d a - H) ↔ (mkM d c ∣ mkV d a * mkV d e - H) := by
    rw [mul_comm]
  have harg : mkV i m * mkV d e + mkV j l * mkV d a =
      mkV j l * mkV d a + mkV i m * mkV d e := add_comm _ _
  simp only [hdvd, harg]

/-- Exact inverse-DFT + Parseval transfer at a fixed finite field `F` (any universe):
the centered O41 operator bound on `T` implies the unfiltered determinant-congruence
`L²` bound on `unfilteredU` with the exact same constant `C` and zero exponent loss. -/
theorem o41_implies_unfiltered_bound
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {r d i j : ℕ} {Q : Fin r → F} {H : Polynomial F} {C ε : ℝ}
    (hT : ∀ f : (Fin j → F) → ℂ,
      let q : ℝ := (Fintype.card F : ℝ)
      let y := T (mkM r Q) H d i j f
      let mean := (∑ v, y v) / (q : ℂ) ^ i
      ∑ v, ‖y v - mean‖ ^ 2 ≤
        C * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) +
          ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
          ∑ w : Fin j → F, ‖f w‖ ^ 2)
    (g : (Fin j → F) → ℂ) :
    let q : ℝ := (Fintype.card F : ℝ)
    (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
      ‖∑ l : Fin j → F, unfilteredU ψ d (mkM r Q) H (mkV i m) (mkV j l) * g l‖ ^ 2) ≤
    C * q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
      ∑ l : Fin j → F, ‖g l‖ ^ 2 := by
  intro q
  have hqpos : 0 < q := by dsimp only [q]; exact_mod_cast (Fintype.card_pos (α := F))
  have hqi_pos : 0 < q ^ i := pow_pos hqpos i
  have hqj_pos : 0 < q ^ j := pow_pos hqpos j
  have hqj_ne : (q : ℂ) ^ j ≠ 0 := by
    apply pow_ne_zero; dsimp only [q]; exact_mod_cast (Fintype.card_ne_zero (α := F))
  -- Choose f as the inverse DFT of l ↦ g(-l), so ft ψ f (-l) = g l.
  let f : (Fin j → F) → ℂ := fun w =>
    (∑ l : Fin j → F, ψ (∑ t : Fin j, l t * w t) * g l) / (q : ℂ) ^ j
  have hft_f : ∀ l₀ : Fin j → F, ft ψ f (-l₀) = g l₀ := by
    intro l₀
    unfold ft
    dsimp only [f]
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    rw [div_eq_iff hqj_ne]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin j → F,
        ∑ w : Fin j → F, ψ (∑ t : Fin j, (-l₀) t * w t) * (ψ (∑ t : Fin j, l t * w t) * g l) =
          (if l - l₀ = 0 then (Fintype.card F : ℂ) ^ j else 0) * g l := by
      intro l
      rw [← addChar_sum_eq ψ hψ (l - l₀), Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      have harg : (∑ t : Fin j, (-l₀) t * w t) + (∑ t : Fin j, l t * w t) =
          ∑ t : Fin j, (l - l₀) t * w t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp; ring
      calc ψ (∑ t, (-l₀) t * w t) * (ψ (∑ t, l t * w t) * g l)
          = (ψ (∑ t, (-l₀) t * w t) * ψ (∑ t, l t * w t)) * g l := by ring
        _ = ψ (∑ t, (l - l₀) t * w t) * g l := by rw [← AddChar.map_add_eq_mul, harg]
    simp_rw [hinner]
    rw [Finset.sum_eq_single l₀]
    · simp [q, mul_comm]
    · intro l _ hne; simp [sub_ne_zero.mpr hne]
    · simp
  -- Parseval gives ∑ w ‖f w‖^2 = (∑ l ‖g l‖^2) / q^j.
  have hnorm_f : ∑ w : Fin j → F, ‖f w‖ ^ 2 = (∑ l : Fin j → F, ‖g l‖ ^ 2) / q ^ j := by
    have hp := parseval_eq ψ hψ f
    have hsum_g : ∑ u : Fin j → F, ‖ft ψ f u‖ ^ 2 = ∑ l : Fin j → F, ‖g l‖ ^ 2 := by
      calc ∑ u : Fin j → F, ‖ft ψ f u‖ ^ 2
          = ∑ l : Fin j → F, ‖ft ψ f (-l)‖ ^ 2 :=
            (Equiv.sum_comp (Equiv.neg (Fin j → F)) (fun u => ‖ft ψ f u‖ ^ 2)).symm
        _ = ∑ l : Fin j → F, ‖g l‖ ^ 2 := by simp_rw [hft_f]
    rw [hsum_g] at hp
    rw [eq_div_iff (ne_of_gt hqj_pos)]
    dsimp only [q] at hp ⊢
    linarith
  -- Apply centered Parseval and fourier_T_eq to hT f.
  have hbase := hT f
  have hcent := centered_norm_sq_eq_fourier ψ hψ (T (mkM r Q) H d i j f)
  have hfilt_eq : (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0) =
      (Finset.univ : Finset (Fin i → F)).erase 0 := by
    ext m
    simp [mkV_eq_zero_iff]
  have hft_T : ∀ m : Fin i → F,
      ‖ft ψ (T (mkM r Q) H d i j f) m‖ ^ 2 =
        ‖∑ l : Fin j → F, unfilteredU ψ d (mkM r Q) H (mkV i m) (mkV j l) * g l‖ ^ 2 /
          (q ^ j) ^ 2 := by
    intro m
    rw [fourier_T_eq ψ hψ (mkM r Q) H d i j f m]
    simp_rw [KloostermanIncSum_eq_unfilteredU, hft_f]
    rw [norm_div, norm_pow, Complex.norm_natCast, div_pow]
  have hlhs_eq :
      (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
        ‖∑ l : Fin j → F, unfilteredU ψ d (mkM r Q) H (mkV i m) (mkV j l) * g l‖ ^ 2) /
          (q ^ i * (q ^ j) ^ 2) =
      ∑ v : Fin i → F, ‖T (mkM r Q) H d i j f v -
        (∑ w, T (mkM r Q) H d i j f w) / (q : ℂ) ^ i‖ ^ 2 := by
    have hcent' :
        ∑ v : Fin i → F, ‖T (mkM r Q) H d i j f v -
          (∑ w, T (mkM r Q) H d i j f w) / (q : ℂ) ^ i‖ ^ 2 =
        (∑ u ∈ (Finset.univ : Finset (Fin i → F)).erase 0,
          ‖ft ψ (T (mkM r Q) H d i j f) u‖ ^ 2) / q ^ i := hcent
    rw [hcent', hfilt_eq]
    calc (∑ m ∈ (Finset.univ : Finset (Fin i → F)).erase 0,
            ‖∑ l : Fin j → F, unfilteredU ψ d (mkM r Q) H (mkV i m) (mkV j l) * g l‖ ^ 2) /
              (q ^ i * (q ^ j) ^ 2)
        = (∑ m ∈ (Finset.univ : Finset (Fin i → F)).erase 0,
            ‖∑ l : Fin j → F, unfilteredU ψ d (mkM r Q) H (mkV i m) (mkV j l) * g l‖ ^ 2 /
              (q ^ j) ^ 2) / q ^ i := by
          rw [← Finset.sum_div, div_div, mul_comm ((q ^ j) ^ 2) (q ^ i)]
      _ = (∑ m ∈ (Finset.univ : Finset (Fin i → F)).erase 0,
            ‖ft ψ (T (mkM r Q) H d i j f) m‖ ^ 2) / q ^ i := by
          congr 1; exact Finset.sum_congr rfl fun m _ => (hft_T m).symm
  dsimp only at hbase
  rw [← hlhs_eq, hnorm_f] at hbase
  have hscale_pos : 0 < q ^ i * (q ^ j) ^ 2 := mul_pos hqi_pos (pow_pos hqj_pos 2)
  have hmul := (div_le_iff₀ hscale_pos).mp hbase
  refine hmul.trans_eq ?_
  have hexp :
      q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) /
        q ^ j * (q ^ i * (q ^ j) ^ 2) =
      q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) := by
    have h1 : q ^ i * (q ^ j) ^ 2 / q ^ j = q ^ ((i : ℝ) + (j : ℝ)) := by
      have hne : q ^ j ≠ 0 := ne_of_gt hqj_pos
      calc q ^ i * (q ^ j) ^ 2 / q ^ j = q ^ i * q ^ j := by field_simp [hne]
        _ = q ^ ((i : ℝ) + (j : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hqpos]
    calc q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) /
            q ^ j * (q ^ i * (q ^ j) ^ 2)
        = q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
            (q ^ i * (q ^ j) ^ 2 / q ^ j) := by ring
      _ = q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
            q ^ ((i : ℝ) + (j : ℝ)) := by rw [h1]
      _ = q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) := by
          rw [← Real.rpow_add hqpos]; congr 1; ring
  calc C * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
          ((∑ l : Fin j → F, ‖g l‖ ^ 2) / q ^ j) * (q ^ i * (q ^ j) ^ 2)
      = C * (q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) /
          q ^ j * (q ^ i * (q ^ j) ^ 2)) * ∑ l : Fin j → F, ‖g l‖ ^ 2 := by ring
    _ = C * q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
          ∑ l : Fin j → F, ‖g l‖ ^ 2 := by rw [hexp]

/-- Unconditional lossless bridge: O41 (`OddspecCuspIncidenceStmt`) implies
O30 (`Fqgl2ExactDoubleCuspKloostermanBoundStmt`) with zero exponent loss. -/
theorem oddspecCuspIncidence_implies_doubleCuspKloosterman
    (hO41 : OddspecCuspIncidenceStmt) : Fqgl2ExactDoubleCuspKloostermanBoundStmt := by
  classical
  intro F _ _ ψ hodd hψ q mkV' mkM' resChar' modInv' Kl' ε hε
  obtain ⟨C_O41, hC_O41_pos, hO41_bound⟩ := hO41 F hodd (ε / 2) (by linarith)
  obtain ⟨C_col, hC_col_pos, hcol_bound⟩ := o30_column_zero_bound (F := F) ψ hψ ε hε
  obtain ⟨C_div, hC_div_pos, hdiv⟩ := poly_divisor_bound (F := F) (ε / 4) (by linarith)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  have hq_gt1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  let C : ℝ := max 1 (2 * C_col + 2 * C_O41 * C_div ^ 2)
  refine ⟨C, by positivity, fun r d i j Q H hH hQH hrd hi hid f => ?_⟩
  change (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
      ‖∑ l : Fin j → F,
        (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
          Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2) ≤
    C * q ^ (2 * ((d : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
      ∑ l : Fin j → F, ‖f l‖ ^ 2
  have hd_pos : 1 ≤ d := by omega
  by_cases hreq : r = d
  · subst hreq
    have hsm := o30_single_modulus_exact ψ hψ r i j Q H hQH hd_pos f
    refine hsm.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc q ^ (2 * r + (i - r) + (j - r))
        = 1 * q ^ (2 * ((r : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2)) := by
          rw [one_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
      _ ≤ C * q ^ (2 * ((r : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (r : ℝ))) :=
          mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
            (by positivity) (by positivity)
  · by_cases hj0 : j = 0
    · subst hj0
      let l0 : Fin 0 → F := Fin.elim0
      have huniv : (Finset.univ : Finset (Fin 0 → F)) = {l0} := by
        ext l; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext x; exact x.elim0
      simp only [huniv, Finset.sum_singleton, mkV_zero_dim, Nat.zero_sub, Nat.cast_zero, add_zero]
      simp_rw [norm_mul, mul_pow]
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (hcol_bound r d i Q H hH hQH hrd hi (by omega)).trans
        (mul_le_mul_of_nonneg_right
          (by
            have h1 : 0 ≤ C_col := hC_col_pos.le
            have h2 : 0 ≤ C_O41 * C_div ^ 2 := by positivity
            linarith [le_max_right (1 : ℝ) (2 * C_col + 2 * C_O41 * C_div ^ 2)])
          (by positivity))
    · have hj_pos : 1 ≤ j := by omega
      -- Split l = 0 and l ≠ 0.
      have hsplit : ∀ m : Fin i → F,
          ‖∑ l : Fin j → F,
              (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2 ≤
          2 * ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                Kl ψ (mkM d c) (H * mkV i m) 0‖ ^ 2 * ‖f 0‖ ^ 2 +
          2 * ‖∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
                (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2 := by
        intro m
        have hsum_eq : ∑ l : Fin j → F,
              (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l =
            (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
              Kl ψ (mkM d c) (H * mkV i m) 0) * f 0 +
            ∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
              (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin j → F)), mkV_zero]
          congr 1; congr 1; ext l
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
            ne_eq, mkV_eq_zero_iff]
        rw [hsum_eq]
        have htri := norm_add_le
          ((∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
            Kl ψ (mkM d c) (H * mkV i m) 0) * f 0)
          (∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
            (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
              Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l)
        have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
          nlinarith [sq_nonneg (a - b)]
        calc _ ≤ (_ + _) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ 2 * _ ^ 2 + 2 * _ ^ 2 := hsq _ _
          _ = _ := by rw [norm_mul, mul_pow]; ring
      have hterm1 :
          ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
            2 * ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
              Kl ψ (mkM d c) (H * mkV i m) 0‖ ^ 2 * ‖f 0‖ ^ 2 ≤
          2 * C_col * q ^ (2 * ((d : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
            ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
        have h1 := hcol_bound r d i Q H hH hQH hrd hi (by omega)
        have hpow_le : q ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2 + ε * (d : ℝ))) ≤
            q ^ (2 * ((d : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith [Nat.cast_nonneg (α := ℝ) (j - r)])
        have hf0 : ‖f 0‖ ^ 2 ≤ ∑ l : Fin j → F, ‖f l‖ ^ 2 :=
          Finset.single_le_sum (f := fun l : Fin j → F => ‖f l‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin j → F))
        calc _ = 2 * (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
                  ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                    Kl ψ (mkM d c) (H * mkV i m) 0‖ ^ 2) * ‖f 0‖ ^ 2 := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ 2 * (C_col * q ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2 + ε * (d : ℝ)))) *
                ∑ l : Fin j → F, ‖f l‖ ^ 2 := by gcongr
          _ ≤ _ := by
              rw [show 2 * (C_col * q ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2 + ε * (d : ℝ)))) =
                2 * C_col * q ^ (2 * ((d : ℝ) + ((i - r : ℕ) : ℝ) / 2 + ε * (d : ℝ))) by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      -- Term 2 via kl_sum_eq_mobius_unfiltered + CS over b0 + o41_implies_unfiltered_bound.
      set B := (monicDivisors H).filter (fun b0 => b0.natDegree ≤ min (d - r) (i - 1))
      let g : (Fin j → F) → ℂ := fun l => if mkV j l ≠ 0 then f l else 0
      have hsum_g_le : ∑ l : Fin j → F, ‖g l‖ ^ 2 ≤ ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only [g]; split_ifs <;> simp
      have hterm2 :
          ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
            2 * ‖∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
              (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2 ≤
          2 * C_O41 * C_div ^ 2 *
            q ^ (2 * ((d : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
            ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
        have hpt2 : ∀ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
            ‖∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
              (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2 ≤
            (B.card : ℝ) * ∑ b0 ∈ B, q ^ (2 * b0.natDegree) *
              if b0 ∣ mkV i m then
                ‖∑ l : Fin j → F,
                  unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * g l‖ ^ 2
              else 0 := by
          intro m hm
          have hm0 := (Finset.mem_filter.mp hm).2
          have hrw : ∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
              (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l =
            ∑ b0 ∈ B, (muPoly b0 : ℂ) * (q : ℂ) ^ b0.natDegree *
              (if b0 ∣ mkV i m then
                ∑ l : Fin j → F,
                  unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * g l
               else 0) := by
            simp_rw [kl_sum_eq_mobius_unfiltered ψ hψ Q H hH hQH hrd hi hm0, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b0 _ => ?_
            by_cases hbm : b0 ∣ mkV i m
            · simp only [hbm, ↓reduceIte, Finset.mul_sum]
              rw [show ∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
                    (muPoly b0 : ℂ) * (Fintype.card F : ℂ) ^ b0.natDegree *
                      unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * f l =
                  ∑ l : Fin j → F,
                    (muPoly b0 : ℂ) * (q : ℂ) ^ b0.natDegree *
                      (unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * g l) by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun l _ => ?_
                dsimp only [g, q]
                by_cases hl : mkV j l ≠ 0
                · simp [hl]; ring
                · simp [hl]]
            · simp [hbm]
          rw [hrw]
          calc _ ≤ (∑ b0 ∈ B, ‖(muPoly b0 : ℂ) * (q : ℂ) ^ b0.natDegree *
                    (if b0 ∣ mkV i m then
                      ∑ l : Fin j → F,
                        unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * g l
                     else 0)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (B.card : ℝ) * ∑ b0 ∈ B, ‖_‖ ^ 2 := by
                simpa using sq_sum_le_card_mul_sum_sq (s := B)
            _ ≤ (B.card : ℝ) * ∑ b0 ∈ B, q ^ (2 * b0.natDegree) *
                  if b0 ∣ mkV i m then
                    ‖∑ l : Fin j → F,
                      unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * g l‖ ^ 2
                  else 0 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b0 _ => ?_) (Nat.cast_nonneg _)
                by_cases hbm : b0 ∣ mkV i m
                · simp only [hbm, ↓reduceIte]
                  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_intCast, norm_pow,
                    Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
                  have hmu : (|((muPoly b0 : ℤ) : ℝ)|) ^ 2 ≤ 1 := by
                    have h1 : |muPoly b0| ≤ 1 := abs_muPoly_le_one b0
                    have h2 : |((muPoly b0 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h1
                    nlinarith [abs_nonneg ((muPoly b0 : ℤ) : ℝ)]
                  rw [show (q ^ b0.natDegree) ^ 2 = q ^ (2 * b0.natDegree) by rw [← pow_mul, mul_comm]]
                  have hmul_le := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hmu (pow_nonneg hq_pos.le (2 * b0.natDegree)))
                    (sq_nonneg ‖∑ l : Fin j → F,
                      unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * g l‖)
                  simpa only [one_mul, ne_eq] using hmul_le
                · simp [hbm]
        calc _ ≤ 2 * (B.card : ℝ) * ∑ b0 ∈ B, q ^ (2 * b0.natDegree) *
                ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
                  (if b0 ∣ mkV i m then
                    ‖∑ l : Fin j → F,
                      unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * g l‖ ^ 2
                   else 0) := by
              rw [← Finset.mul_sum]
              refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt2) (by norm_num)).trans_eq ?_
              rw [← Finset.mul_sum, Finset.sum_comm]
              simp_rw [← Finset.mul_sum]; ring
          _ ≤ 2 * (B.card : ℝ) * ∑ _b0 ∈ B,
                C_O41 * q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + ε * (d : ℝ)) *
                  ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b0 hb0 => ?_) (by positivity)
              simp only [B, Finset.mem_filter, mem_monicDivisors hH, le_min_iff] at hb0
              obtain ⟨⟨hbm, hbH⟩, hbd, hbi⟩ := hb0
              have hb_eq := mul_divByMonic_eq_of_dvd hbm hbH
              have hH'_ne : H /ₘ b0 ≠ 0 := fun h0 => by simp [h0] at hb_eq; exact hH hb_eq.symm
              have hH'_cop : IsCoprime (mkM r Q) (H /ₘ b0) :=
                isCoprime_dvd_right hQH ⟨b0, by linear_combination -hb_eq⟩
              have hH'_deg : (H /ₘ b0).natDegree = H.natDegree - b0.natDegree := by
                have := congrArg Polynomial.natDegree hb_eq
                rw [Polynomial.natDegree_mul hbm.ne_zero hH'_ne] at this; omega
              have hreindex :
                  ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
                    (if b0 ∣ mkV i m then
                      ‖∑ l : Fin j → F,
                        unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV i m /ₘ b0) (mkV j l) * g l‖ ^ 2
                     else 0) =
                  ∑ m' ∈ (Finset.univ : Finset (Fin (i - b0.natDegree) → F)).filter (fun m' => mkV _ m' ≠ 0),
                    ‖∑ l : Fin j → F,
                      unfilteredU ψ (d - b0.natDegree) (mkM r Q) (H /ₘ b0) (mkV _ m') (mkV j l) * g l‖ ^ 2 := by
                rw [← Finset.sum_filter]
                symm
                refine Finset.sum_bij
                  (fun m' _ => fun t : Fin i => (b0 * mkV (i - b0.natDegree) m').coeff t) ?_ ?_ ?_ ?_
                · intro m' hm'
                  have hm'0 := (Finset.mem_filter.mp hm').2
                  have hdeg : (b0 * mkV (i - b0.natDegree) m').degree < i := by
                    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hbm.ne_zero hm'0),
                      Polynomial.natDegree_mul hbm.ne_zero hm'0]
                    have := mkV_natDegree_lt_of_pos (by omega : 1 ≤ i - b0.natDegree) m'
                    exact_mod_cast (show b0.natDegree + (mkV (i - b0.natDegree) m').natDegree < i by omega)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkV_of_degree_lt hdeg]
                  exact ⟨mul_ne_zero hbm.ne_zero hm'0, dvd_mul_right _ _⟩
                · intro m₁ hm₁ m₂ hm₂ heq
                  have h1 := (Finset.mem_filter.mp hm₁).2
                  have h2 := (Finset.mem_filter.mp hm₂).2
                  have hdeg : ∀ m' : Fin (i - b0.natDegree) → F, mkV _ m' ≠ 0 →
                      (b0 * mkV (i - b0.natDegree) m').degree < i := fun m' hne => by
                    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hbm.ne_zero hne),
                      Polynomial.natDegree_mul hbm.ne_zero hne]
                    have := mkV_natDegree_lt_of_pos (by omega : 1 ≤ i - b0.natDegree) m'
                    exact_mod_cast (show b0.natDegree + (mkV (i - b0.natDegree) m').natDegree < i by omega)
                  have hm : b0 * mkV (i - b0.natDegree) m₁ = b0 * mkV (i - b0.natDegree) m₂ := by
                    rw [← mkV_of_degree_lt (hdeg m₁ h1), ← mkV_of_degree_lt (hdeg m₂ h2)]
                    exact congrArg (mkV i) heq
                  exact mkV_injective _ (mul_left_cancel₀ hbm.ne_zero hm)
                · intro m hm
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                  have hq_ne : mkV i m /ₘ b0 ≠ 0 := by
                    intro h0; have := mul_divByMonic_eq_of_dvd hbm hm.2; simp [h0] at this; exact hm.1 this.symm
                  have hdeg_q := divByMonic_degree_lt_of_dvd hbm (mkV_degree_lt i m) hm.2
                  refine ⟨fun t => (mkV i m /ₘ b0).coeff t, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkV_of_degree_lt hdeg_q]
                    exact hq_ne
                  · funext t
                    rw [mkV_of_degree_lt hdeg_q, mul_divByMonic_eq_of_dvd hbm hm.2, mkV_coeff,
                      dite_eq_left t.isLt]
                · intro m' hm'
                  have hm'0 := (Finset.mem_filter.mp hm').2
                  have hdeg : (b0 * mkV (i - b0.natDegree) m').degree < i := by
                    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hbm.ne_zero hm'0),
                      Polynomial.natDegree_mul hbm.ne_zero hm'0]
                    have := mkV_natDegree_lt_of_pos (by omega : 1 ≤ i - b0.natDegree) m'
                    exact_mod_cast (show b0.natDegree + (mkV (i - b0.natDegree) m').natDegree < i by omega)
                  have hdiv_eq : (b0 * mkV (i - b0.natDegree) m') /ₘ b0 = mkV (i - b0.natDegree) m' :=
                    mul_left_cancel₀ hbm.ne_zero (mul_divByMonic_eq_of_dvd hbm (dvd_mul_right _ _))
                  rw [mkV_of_degree_lt hdeg, hdiv_eq]
              rw [hreindex]
              have hb_deg_H : b0.natDegree ≤ H.natDegree := Polynomial.natDegree_le_of_dvd hbH hH
              have hcrit' : (i - b0.natDegree) + j + (H /ₘ b0).natDegree ≤ 2 * (d - b0.natDegree) := by
                omega
              have hU_app := o41_implies_unfiltered_bound ψ hψ
                (hO41_bound r (d - b0.natDegree) (i - b0.natDegree) j Q (H /ₘ b0)
                  hH'_ne hH'_cop (by omega) (by omega) hcrit') g
              have hpow_le : q ^ (2 * b0.natDegree) *
                  q ^ (2 * ((d - b0.natDegree : ℕ) : ℝ) +
                    ((i - b0.natDegree - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) +
                    2 * (ε / 2) * ((d - b0.natDegree : ℕ) : ℝ)) ≤
                  q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + ε * (d : ℝ)) := by
                rw [← Real.rpow_natCast q (2 * b0.natDegree), ← Real.rpow_add hq_pos]
                refine Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_
                have hbd_le : b0.natDegree ≤ d := by omega
                have hsub_d : ((d - b0.natDegree : ℕ) : ℝ) = (d : ℝ) - (b0.natDegree : ℝ) :=
                  Nat.cast_sub hbd_le
                have hi_le : ((i - b0.natDegree - r : ℕ) : ℝ) ≤ ((i - r : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : i - b0.natDegree - r ≤ i - r)
                have hdn : (b0.natDegree : ℝ) ≥ 0 := Nat.cast_nonneg _
                rw [hsub_d]; push_cast; nlinarith
              calc q ^ (2 * b0.natDegree) * _
                  ≤ q ^ (2 * b0.natDegree) *
                      (C_O41 * q ^ (2 * ((d - b0.natDegree : ℕ) : ℝ) +
                        ((i - b0.natDegree - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) +
                        2 * (ε / 2) * ((d - b0.natDegree : ℕ) : ℝ)) *
                        ∑ l : Fin j → F, ‖g l‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left hU_app (by positivity)
                _ = C_O41 * (q ^ (2 * b0.natDegree) *
                      q ^ (2 * ((d - b0.natDegree : ℕ) : ℝ) +
                        ((i - b0.natDegree - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) +
                        2 * (ε / 2) * ((d - b0.natDegree : ℕ) : ℝ))) *
                      ∑ l : Fin j → F, ‖g l‖ ^ 2 := by ring
                _ ≤ C_O41 * q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + ε * (d : ℝ)) *
                      ∑ l : Fin j → F, ‖f l‖ ^ 2 := by gcongr
          _ = 2 * C_O41 * (B.card : ℝ) ^ 2 *
                q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + ε * (d : ℝ)) *
                ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * C_O41 * (C_div * q ^ (ε / 4 * (2 * (d : ℝ)))) ^ 2 *
                q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + ε * (d : ℝ)) *
                ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
              have hB_le : (B.card : ℝ) ≤ ((monicDivisors H).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
              have hH_b : ((monicDivisors H).card : ℝ) ≤ C_div * q ^ (ε / 4 * (2 * (d : ℝ))) :=
                (hdiv H hH).trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hq_gt1.le
                    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show H.natDegree ≤ 2 * d by omega))
                      (by linarith))) hC_div_pos.le)
              have hsq : (B.card : ℝ) ^ 2 ≤ (C_div * q ^ (ε / 4 * (2 * (d : ℝ)))) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hB_le.trans hH_b) 2
              gcongr
          _ = 2 * C_O41 * C_div ^ 2 *
                q ^ (2 * ((d : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
                ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
              have h2 : (q ^ (ε / 4 * (2 * (d : ℝ)))) ^ 2 = q ^ (ε * (d : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
              calc 2 * C_O41 * (C_div * q ^ (ε / 4 * (2 * (d : ℝ)))) ^ 2 *
                      q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + ε * (d : ℝ)) *
                      ∑ l : Fin j → F, ‖f l‖ ^ 2
                  = 2 * C_O41 * C_div ^ 2 *
                      ((q ^ (ε / 4 * (2 * (d : ℝ)))) ^ 2 *
                        q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + ε * (d : ℝ))) *
                      ∑ l : Fin j → F, ‖f l‖ ^ 2 := by ring
                _ = 2 * C_O41 * C_div ^ 2 *
                      (q ^ (ε * (d : ℝ)) *
                        q ^ (2 * (d : ℝ) + ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + ε * (d : ℝ))) *
                      ∑ l : Fin j → F, ‖f l‖ ^ 2 := by rw [h2]
                _ = _ := by rw [← Real.rpow_add hq_pos]; congr 3; ring
      calc _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              (2 * ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  Kl ψ (mkM d c) (H * mkV i m) 0‖ ^ 2 * ‖f 0‖ ^ 2 +
               2 * ‖∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
                  (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                    Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2) :=
            Finset.sum_le_sum fun m _ => hsplit m
        _ = (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              2 * ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  Kl ψ (mkM d c) (H * mkV i m) 0‖ ^ 2 * ‖f 0‖ ^ 2) +
            (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              2 * ‖∑ l ∈ (Finset.univ : Finset (Fin j → F)).filter (fun l => mkV j l ≠ 0),
                  (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                    Kl ψ (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2) := Finset.sum_add_distrib
        _ ≤ (2 * C_col + 2 * C_O41 * C_div ^ 2) *
              q ^ (2 * ((d : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
              ∑ l : Fin j → F, ‖f l‖ ^ 2 := by linarith
        _ ≤ C * q ^ (2 * ((d : ℝ) + (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
              ∑ l : Fin j → F, ‖f l‖ ^ 2 := by
            gcongr; exact le_max_right _ _

/-- Combined headline theorem: the single pure classical automorphic interface
`ClassicalDrinfeldHeckeBound` together with the unconditionally formalized horocycle
multiplicity bound, divisor bound, DFT transfer, and Möbius un-sieving proves both
frozen targets `OddspecCuspIncidenceStmt` (O41) and
`Fqgl2ExactDoubleCuspKloostermanBoundStmt` (O30). -/
theorem classicalDrinfeld_implies_O41_and_O30 (hDrin : ClassicalDrinfeldHeckeBound) :
    OddspecCuspIncidenceStmt ∧ Fqgl2ExactDoubleCuspKloostermanBoundStmt := by
  have hO41 : OddspecCuspIncidenceStmt :=
    oddspecCuspIncidence_of_tempered (horocycle_implies_temperedHecke hDrin)
  exact ⟨hO41, oddspecCuspIncidence_implies_doubleCuspKloosterman hO41⟩

end LosslessO41ToO30Bridge

end OddTwin.Track4.O41ToO30PureDrinfeldBridge

#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.horocycle_multiplicity_bound
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.horocycle_implies_temperedHecke
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.oddspecCuspIncidence_of_tempered
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.KloostermanIncSum_eq_unfilteredU
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.o41_implies_unfiltered_bound
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.o30_single_modulus_exact
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.o30_column_zero_bound
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.kl_sum_eq_mobius_unfiltered
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.oddspecCuspIncidence_implies_doubleCuspKloosterman
#print axioms OddTwin.Track4.O41ToO30PureDrinfeldBridge.classicalDrinfeld_implies_O41_and_O30
