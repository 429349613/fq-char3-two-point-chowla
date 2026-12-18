/-
Generalized primary `P^e` and full residue-unit Frobenius-norm surjectivity
over an arbitrary finite base field `K` of cardinality `p ^ a`.
-/
module

public import HayesCharacters.WildQuotientNormSurj

@[expose] public section

open Polynomial UniqueFactorizationMonoid HayesCharacters.MomentBounds
  HayesCharacters.LangFiberCorrespondence
open scoped BigOperators

namespace HayesCharacters.LangFiberCorrespondence

noncomputable section
open Classical

private theorem map_frobPowHom_map_eq_general {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (hqK : Fintype.card K = p ^ a) (M : K[X]) (i : ℕ) :
    (M.map ι).map (frobPowHom F p a i) = M.map ι := by
  rw [Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro c
  simp only [RingHom.comp_apply, frobPowHom_apply]
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, pow_mul, ih, ← hqK, ← map_pow, FiniteField.pow_card c]

private theorem dvd_of_map_dvd_general {K F : Type*} [Field K] [Field F] (ι : K →+* F)
    (M Q : K[X]) (h : M.map ι ∣ Q.map ι) : M ∣ Q := by
  by_cases hM : M = 0
  · subst hM
    rw [Polynomial.map_zero, zero_dvd_iff] at h
    exact ⟨0, by rw [mul_zero]; exact Polynomial.map_injective ι ι.injective (by simpa using h)⟩
  · have hmod := Polynomial.modByMonic_add_div Q (C M.leadingCoeff⁻¹ * M)
    have hMmon : (C M.leadingCoeff⁻¹ * M).Monic := by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hM)]
    have hmap_dvd : (C M.leadingCoeff⁻¹ * M).map ι ∣ (Q %ₘ (C M.leadingCoeff⁻¹ * M)).map ι := by
      have hd1 : (C M.leadingCoeff⁻¹ * M).map ι ∣ Q.map ι := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        obtain ⟨W, hW⟩ := h
        exact ⟨C (ι M.leadingCoeff) * W, by
          rw [← mul_assoc, mul_comm (C (ι M.leadingCoeff⁻¹)) (M.map ι), mul_assoc (M.map ι),
            ← map_mul, ← map_mul,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hM), map_one, map_one, mul_one, hW]⟩
      have hd2 : (C M.leadingCoeff⁻¹ * M).map ι ∣
          ((C M.leadingCoeff⁻¹ * M) * (Q /ₘ (C M.leadingCoeff⁻¹ * M))).map ι := by
        rw [show ((C M.leadingCoeff⁻¹ * M) * (Q /ₘ (C M.leadingCoeff⁻¹ * M))).map ι = _ from Polynomial.map_mul ι]
        exact dvd_mul_right _ _
      have hsub : (Q %ₘ (C M.leadingCoeff⁻¹ * M)).map ι =
          Q.map ι - ((C M.leadingCoeff⁻¹ * M) * (Q /ₘ (C M.leadingCoeff⁻¹ * M))).map ι := by
        rw [← Polynomial.map_sub]; congr 1; linear_combination hmod
      rw [hsub]
      exact dvd_sub hd1 hd2
    have hrem0 : Q %ₘ (C M.leadingCoeff⁻¹ * M) = 0 := by
      by_contra hne
      have hmap_ne : (Q %ₘ (C M.leadingCoeff⁻¹ * M)).map ι ≠ 0 := fun h0 =>
        hne (Polynomial.map_injective ι ι.injective (by simpa using h0))
      have hle := Polynomial.natDegree_le_of_dvd hmap_dvd hmap_ne
      rw [hMmon.natDegree_map ι] at hle
      have hlt_deg := Polynomial.degree_modByMonic_lt Q hMmon
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hMmon.ne_zero] at hlt_deg
      have hlt_nat : (Q %ₘ (C M.leadingCoeff⁻¹ * M)).natDegree < (C M.leadingCoeff⁻¹ * M).natDegree :=
        WithBot.coe_lt_coe.mp hlt_deg
      have hle_map := Polynomial.natDegree_map_le (f := ι) (p := Q %ₘ (C M.leadingCoeff⁻¹ * M))
      omega
    rw [hrem0, zero_add] at hmod
    exact ⟨C M.leadingCoeff⁻¹ * (Q /ₘ (C M.leadingCoeff⁻¹ * M)), by
      linear_combination -hmod⟩

private theorem isUnit_residue_mk_iff_isCoprime_general {K : Type*} [Field K] (M P : Poly K) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P) ↔ IsCoprime M P := by
  constructor
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (Residue K M)ˣ).val
    have hmul : Ideal.Quotient.mk (Ideal.span {M}) (P * Q - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu_eq, hQ, Units.mul_inv, sub_self]
    obtain ⟨A, hA⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul)
    refine ⟨-A, Q, ?_⟩
    linear_combination hA
  · rintro ⟨A, B, hAB⟩
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {M}) B, ?_⟩
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {M})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨-A, by linear_combination hAB⟩

/-- Any monic irreducible `P : Poly K` whose degree divides `s` has a root in any finite field `F`
of cardinality `(|K|) ^ s` over `ι : K →+* F`. -/
theorem exists_root_of_dvd_s_general {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (ι : K →+* F) (s : ℕ) (hs : 0 < s) (hF_card : Fintype.card F = (Fintype.card K) ^ s)
    (P : Poly K) (hP_mon : P.Monic) (hP_irr : Irreducible P) (hdvd : P.natDegree ∣ s) :
    ∃ γ₀ : F, (P.map ι).eval γ₀ = 0 := by
  let q := Fintype.card K
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  haveI : Fact (Irreducible P) := ⟨hP_irr⟩
  letI : Fintype (AdjoinRoot P) :=
    Fintype.ofEquiv (Fin P.natDegree → K)
      (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv.symm
  have hKP_card : Fintype.card (AdjoinRoot P) = q ^ P.natDegree := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card, q]
  let α : AdjoinRoot P := AdjoinRoot.root P
  have hα_d : α ^ (q ^ P.natDegree) = α := by
    rw [← hKP_card]; exact FiniteField.pow_card α
  obtain ⟨k, hk⟩ := hdvd
  have hα_mul : ∀ t : ℕ, α ^ (q ^ (P.natDegree * t)) = α := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hα_d]
  have hα_s : α ^ (q ^ s) = α := by rw [hk]; exact hα_mul k
  have hPdvd : P ∣ (X ^ (q ^ s) - X : Poly K) := by
    have hmk0 : AdjoinRoot.mk P (X ^ (q ^ s) - X : Poly K) = 0 := by
      rw [map_sub, map_pow]
      change α ^ (q ^ s) - α = 0
      exact sub_eq_zero.mpr hα_s
    exact Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk (Ideal.span {P}) _ = 0 from hmk0))
  obtain ⟨Q, hPQ⟩ := hPdvd
  have hmap_eq : (X ^ (q ^ s) - X : F[X]) = P.map ι * Q.map ι := by
    have h1 := congrArg (Polynomial.map ι) hPQ
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul] using h1
  have hqs_gt1 : 1 < q ^ s := lt_of_lt_of_le (by simpa using hq_gt1 : 1 < q ^ 1)
    (Nat.pow_le_pow_right (by omega) hs)
  have hX_ne : (X ^ (q ^ s) - X : F[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : F[X] => p.coeff (q ^ s)) h0
    rw [coeff_sub, coeff_X_pow_self, coeff_X, ite_eq_right (show 1 ≠ q ^ s by omega),
      sub_zero, coeff_zero] at h1
    exact one_ne_zero h1
  have hX_deg : (X ^ (q ^ s) - X : F[X]).natDegree = q ^ s := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow (q ^ s)
    · rw [natDegree_X, natDegree_X_pow]; omega
  have hPm_ne : P.map ι ≠ 0 := fun h0 => hX_ne (by rw [h0, zero_mul] at hmap_eq; exact hmap_eq)
  have hQm_ne : Q.map ι ≠ 0 := fun h0 => hX_ne (by rw [h0, mul_zero] at hmap_eq; exact hmap_eq)
  have hP_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    exact hP_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hP_mon hd0]; exact isUnit_one)
  have hQm_deg : (Q.map ι).natDegree < q ^ s := by
    have hsum : (P.map ι).natDegree + (Q.map ι).natDegree = q ^ s := by
      rw [← Polynomial.natDegree_mul hPm_ne hQm_ne, ← hmap_eq, hX_deg]
    rw [hP_mon.natDegree_map ι] at hsum
    omega
  by_contra hno
  have hall_Q : ∀ y : F, y ∈ (Q.map ι).roots.toFinset := by
    intro y
    rw [Multiset.mem_toFinset, mem_roots hQm_ne, Polynomial.IsRoot.def]
    have h0 : (X ^ (q ^ s) - X : F[X]).eval y = 0 := by
      rw [eval_sub, eval_pow, eval_X, show q ^ s = Fintype.card F from hF_card.symm,
        FiniteField.pow_card y, sub_self]
    rw [hmap_eq, eval_mul] at h0
    rcases mul_eq_zero.mp h0 with hPy | hQy
    · exact absurd ⟨y, hPy⟩ hno
    · exact hQy
  have hle1 : Fintype.card F ≤ (Q.map ι).roots.toFinset.card := by
    rw [← Finset.card_univ]; exact Finset.card_le_card fun y _ => hall_Q y
  have hle2 : (Q.map ι).roots.toFinset.card ≤ (Q.map ι).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (Q.map ι))
  rw [hF_card] at hle1
  change q ^ s ≤ _ at hle1
  omega

/-- **Generalized primary `P^e` Frobenius-norm surjectivity**: for any finite field `K` of cardinality
`p ^ a`, any finite field `F` of characteristic `p` and cardinality `(p ^ a) ^ s`, any monic
irreducible `P : Poly K` with `P.natDegree ∣ s`, and any `Q : Poly K` coprime to `P`, for every
`e : ℕ` there exists `A : F[X]` coprime to `P.map ι` with
`P ^ (e + 1) ∣ polyFrobNormF p a s ι hqK hcardF A - Q`. -/
theorem primary_polyFrobNorm_surjective_general {K F : Type*}
    [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hcardF : Fintype.card F = (p ^ a) ^ s)
    (P : Poly K) (hP_mon : P.Monic) (hP_irr : Irreducible P) (hdvd : P.natDegree ∣ s)
    (Q : Poly K) (hcop : IsCoprime P Q) :
    ∀ e : ℕ, ∃ A : F[X],
      IsCoprime (P.map ι) A ∧
      P ^ (e + 1) ∣ polyFrobNormF p a s ι hqK hcardF A - Q := by
  haveI : Fact (Irreducible P) := ⟨hP_irr⟩
  let q := p ^ a
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq_gt1 : 1 < q := by
    have : 1 < p ^ 1 := by simpa using (Fact.out : p.Prime).one_lt
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) ha)
  have hq_pos : 0 < q := by omega
  have hF_card_K : Fintype.card F = (Fintype.card K) ^ s := by rw [hqK]; exact hcardF
  let d := P.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    exact hP_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hP_mon hd0]; exact isUnit_one)
  obtain ⟨r, hr_eq⟩ := hdvd
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hr_eq
    omega
  obtain ⟨γ₀, hγ₀_root⟩ := exists_root_of_dvd_s_general ι s hs hF_card_K P hP_mon hP_irr ⟨r, hr_eq⟩
  letI : Fintype (AdjoinRoot P) :=
    Fintype.ofEquiv (Fin d → K)
      (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv.symm
  have hKP_card_q : Fintype.card (AdjoinRoot P) = q ^ d := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card, hqK, q, d]
  have hKP_card : Fintype.card (AdjoinRoot P) = p ^ (a * d) := by
    rw [hKP_card_q, ← pow_mul]
  have hF_card_KP : Fintype.card F = (p ^ (a * d)) ^ r := by
    rw [hcardF, hr_eq, pow_mul, ← pow_mul p a d]
  let emb : AdjoinRoot P →+* F := AdjoinRoot.lift ι γ₀ (by rwa [← Polynomial.eval_map])
  have hemb_mk : ∀ R : Poly K, emb (AdjoinRoot.mk P R) = (R.map ι).eval γ₀ := by
    intro R
    change AdjoinRoot.lift ι γ₀ _ (AdjoinRoot.mk P R) = _
    rw [AdjoinRoot.lift_mk, ← Polynomial.eval_map]
  have hγ₀_d : γ₀ ^ (q ^ d) = γ₀ := by
    have h1 : emb (AdjoinRoot.root P) = γ₀ := AdjoinRoot.lift_root _
    rw [← h1, ← map_pow, ← hKP_card_q, FiniteField.pow_card]
  have hγ₀_s : γ₀ ^ (q ^ s) = γ₀ := by
    rw [← hcardF]; exact FiniteField.pow_card γ₀
  have hγ₀_mod : ∀ k : ℕ, γ₀ ^ (q ^ k) = γ₀ ^ (q ^ (k % d)) := by
    intro k
    have hdiv := Nat.div_add_mod k d
    have hpow_mul : ∀ t : ℕ, γ₀ ^ (q ^ (d * t)) = γ₀ := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hγ₀_d]
    calc
      γ₀ ^ (q ^ k) = γ₀ ^ (q ^ (d * (k / d) + k % d)) := by rw [hdiv]
      _ = (γ₀ ^ (q ^ (d * (k / d)))) ^ (q ^ (k % d)) := by rw [pow_add, pow_mul]
      _ = γ₀ ^ (q ^ (k % d)) := by rw [hpow_mul]
  let γ : Fin d → F := fun b => γ₀ ^ (q ^ b.val)
  have hγ_ne : ∀ b : Fin d, b.val ≠ 0 → γ₀ ≠ γ b := by
    intro b hb heq
    have hfix : ∀ x : AdjoinRoot P, (emb x) ^ (q ^ b.val) = emb x := by
      intro x
      obtain ⟨R, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [hemb_mk]
      have h2 := Polynomial.eval_map_apply (f := frobPowHom F p a b.val) (p := R.map ι) (x := γ₀)
      simp only [map_frobPowHom_map_eq_general p a ι hqK R b.val, frobPowHom_apply] at h2
      rw [← h2]
      exact congrArg (fun z => (R.map ι).eval z) heq.symm
    let polyFix : F[X] := X ^ (q ^ b.val) - X
    have hgt1 : 1 < q ^ b.val := lt_of_lt_of_le (by simpa using hq_gt1 : 1 < q ^ 1)
      (Nat.pow_le_pow_right hq_pos (by omega))
    have hne0 : polyFix ≠ 0 := by
      intro h0
      have h1 := congrArg (fun g : F[X] => g.coeff (q ^ b.val)) h0
      dsimp only [polyFix] at h1
      rw [coeff_sub, coeff_X_pow_self, coeff_X, ite_eq_right (show 1 ≠ q ^ b.val by omega),
        sub_zero, coeff_zero] at h1
      exact one_ne_zero h1
    have hdeg_fix : polyFix.natDegree = q ^ b.val := by
      dsimp only [polyFix]
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow _
      · rw [natDegree_X, natDegree_X_pow]; omega
    let img : Finset F := Finset.univ.image emb
    have himg_card : img.card = q ^ d := by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, hKP_card_q]
    have hsub : img ⊆ polyFix.roots.toFinset := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hne0, Polynomial.IsRoot.def]
      dsimp only [polyFix]
      rw [eval_sub, eval_pow, eval_X, hfix x, sub_self]
    have hle : q ^ d ≤ q ^ b.val := by
      calc
        q ^ d = img.card := himg_card.symm
        _ ≤ polyFix.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ polyFix.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
        _ = q ^ b.val := hdeg_fix
    have hlt : q ^ b.val < q ^ d := Nat.pow_lt_pow_right hq_gt1 b.isLt
    omega
  -- Explicit Lagrange polynomial L₀ with L₀(γ₀) = 1 and L₀(γ b) = 0 for b ≠ 0
  let nonzeroFin : Finset (Fin d) := Finset.univ.filter (fun b : Fin d => b.val ≠ 0)
  let L₀ : F[X] := ∏ b ∈ nonzeroFin, C (γ₀ - γ b)⁻¹ * (X - C (γ b))
  have hL₀_zero : L₀.eval γ₀ = 1 := by
    dsimp only [L₀]
    rw [eval_prod]
    apply Finset.prod_eq_one
    intro b hb
    have hne : γ₀ - γ b ≠ 0 := sub_ne_zero.mpr (hγ_ne b (Finset.mem_filter.mp hb).2)
    rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_mul_cancel₀ hne]
  have hL₀_other : ∀ b : Fin d, b.val ≠ 0 → L₀.eval (γ b) = 0 := by
    intro b hb
    dsimp only [L₀]
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
    simp
  have heval_frob : ∀ (H : F[X]) (j : ℕ), j ≤ s →
      (H.map (frobPowHom F p a j)).eval γ₀ = (H.eval (γ₀ ^ (q ^ (s - j)))) ^ (q ^ j) := by
    intro H j hj
    have hγj : (γ₀ ^ (q ^ (s - j))) ^ (q ^ j) = γ₀ := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hj, hγ₀_s]
    have h2 := Polynomial.eval_map_apply (f := frobPowHom F p a j) (p := H)
      (x := γ₀ ^ (q ^ (s - j)))
    simp only [frobPowHom_apply] at h2
    change (H.map (frobPowHom F p a j)).eval ((γ₀ ^ (q ^ (s - j))) ^ (q ^ j)) =
      (H.eval (γ₀ ^ (q ^ (s - j)))) ^ (q ^ j) at h2
    rwa [hγj] at h2
  have hdvd_of_eval_γ₀ : ∀ R : Poly K, (R.map ι).eval γ₀ = 0 → P ∣ R := by
    intro R hR0
    have hmk0 : AdjoinRoot.mk P R = 0 := emb.injective (by rw [hemb_mk, hR0, map_zero])
    exact Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk (Ideal.span {P}) R = 0 from hmk0))
  have hcop_P_of_eval : ∀ H : F[X], (∀ b : Fin d, H.eval (γ b) ≠ 0) → IsCoprime (P.map ι) H := by
    intro H hH
    have hPsplit : P.map ι = ∏ b : Fin d, (X - C (γ b)) := by
      have hdvd_prod : (∏ b : Fin d, (X - C (γ b))) ∣ P.map ι := by
        apply Finset.prod_dvd_of_coprime
        · intro b₁ _ b₂ _ hne
          have hγ_diff : γ b₁ ≠ γ b₂ := by
            intro heq
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · have hdiff : (γ b₁) ^ (q ^ (d - b₁.val)) = (γ b₂) ^ (q ^ (d - b₁.val)) :=
                congrArg (fun z => z ^ (q ^ (d - b₁.val))) heq
              dsimp only [γ] at hdiff
              rw [← pow_mul, ← pow_add, Nat.add_sub_of_le b₁.isLt.le, hγ₀_d,
                ← pow_mul, ← pow_add, hγ₀_mod] at hdiff
              have hmod_eq : (b₂.val + (d - b₁.val)) % d = b₂.val - b₁.val := by
                have : b₂.val + (d - b₁.val) = d + (b₂.val - b₁.val) := by omega
                rw [this, Nat.add_mod_left]
                exact Nat.mod_eq_of_lt (by have := b₁.isLt; have := b₂.isLt; omega)
              rw [hmod_eq] at hdiff
              exact hγ_ne ⟨b₂.val - b₁.val, by apply lt_of_le_of_lt (Nat.sub_le _ _) <;> exact Fin.isLt _⟩
                (by exact Nat.sub_ne_zero_of_lt hlt) hdiff
            · have hdiff : (γ b₂) ^ (q ^ (d - b₂.val)) = (γ b₁) ^ (q ^ (d - b₂.val)) :=
                congrArg (fun z => z ^ (q ^ (d - b₂.val))) heq.symm
              dsimp only [γ] at hdiff
              rw [← pow_mul, ← pow_add, Nat.add_sub_of_le b₂.isLt.le, hγ₀_d,
                ← pow_mul, ← pow_add, hγ₀_mod] at hdiff
              have hmod_eq : (b₁.val + (d - b₂.val)) % d = b₁.val - b₂.val := by
                have : b₁.val + (d - b₂.val) = d + (b₁.val - b₂.val) := by omega
                rw [this, Nat.add_mod_left]
                exact Nat.mod_eq_of_lt (by have := b₁.isLt; have := b₂.isLt; omega)
              rw [hmod_eq] at hdiff
              exact hγ_ne ⟨b₁.val - b₂.val, by apply lt_of_le_of_lt (Nat.sub_le _ _) <;> exact Fin.isLt _⟩
                (by exact Nat.sub_ne_zero_of_lt hgt) hdiff
          refine ⟨C (γ b₂ - γ b₁)⁻¹, -C (γ b₂ - γ b₁)⁻¹, ?_⟩
          have hne' : γ b₂ - γ b₁ ≠ 0 := sub_ne_zero.mpr hγ_diff.symm
          calc
            C (γ b₂ - γ b₁)⁻¹ * (X - C (γ b₁)) + -C (γ b₂ - γ b₁)⁻¹ * (X - C (γ b₂))
              = C ((γ b₂ - γ b₁)⁻¹ * (γ b₂ - γ b₁)) := by rw [map_mul, map_sub]; ring
            _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
        · intro b _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          have h2 := Polynomial.eval_map_apply (f := frobPowHom F p a b.val) (p := P.map ι) (x := γ₀)
          rw [map_frobPowHom_map_eq_general p a ι hqK P b.val, hγ₀_root, map_zero,
            frobPowHom_apply] at h2
          exact h2
      have hmon_prod : (∏ b : Fin d, (X - C (γ b))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C _
      have hmon_P : (P.map ι).Monic := hP_mon.map ι
      obtain ⟨W, hW⟩ := hdvd_prod
      have hW_ne : W ≠ 0 := fun h0 => hmon_P.ne_zero (by rw [hW, h0, mul_zero])
      have hdeg_prod : (∏ b : Fin d, (X - C (γ b))).natDegree = d := by
        have h1 : ∀ s' : Finset (Fin d), (∏ b ∈ s', (X - C (γ b))).natDegree = s'.card := by
          intro s'
          induction s' using Finset.induction_on with
          | empty => simp
          | insert x t hx ih =>
              rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
              have hmt : (∏ b ∈ t, (X - C (γ b))).Monic :=
                Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C _
              rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmt.ne_zero,
                Polynomial.natDegree_X_sub_C, ih, add_comm]
        simpa using h1 Finset.univ
      have hW_deg : W.natDegree = 0 := by
        have hdeg_eq : (P.map ι).natDegree = d + W.natDegree := by
          rw [hW, Polynomial.natDegree_mul hmon_prod.ne_zero hW_ne, hdeg_prod]
        rw [hP_mon.natDegree_map ι] at hdeg_eq
        omega
      have hW_mon : W.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hW
        rw [hmon_P.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_prod.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      rw [hW, Polynomial.eq_one_of_monic_natDegree_zero hW_mon hW_deg, mul_one]
    rw [hPsplit]
    apply IsCoprime.prod_left
    intro b _
    have hroot_sub : (H - C (H.eval (γ b))).IsRoot (γ b) := by simp [Polynomial.IsRoot]
    obtain ⟨q₀, hq_sub⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_sub
    refine ⟨-C (H.eval (γ b))⁻¹ * q₀, C (H.eval (γ b))⁻¹, ?_⟩
    calc
      (-C (H.eval (γ b))⁻¹ * q₀) * (X - C (γ b)) + C (H.eval (γ b))⁻¹ * H
        = C (H.eval (γ b))⁻¹ * (H - (X - C (γ b)) * q₀) := by ring
      _ = C (H.eval (γ b))⁻¹ * C (H.eval (γ b)) := by rw [← hq_sub, sub_sub_cancel]
      _ = C ((H.eval (γ b))⁻¹ * H.eval (γ b)) := (map_mul C _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ (hH b), map_one]
  -- Induction on e
  intro e
  induction e with
  | zero =>
      have hQ_ne : AdjoinRoot.mk P Q ≠ 0 := by
        intro h0
        have hdvdP : P ∣ Q := Ideal.mem_span_singleton.mp
          (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk (Ideal.span {P}) Q = 0 from h0))
        exact hP_irr.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hdvdP)
      obtain ⟨u₀, hu₀_ne, hu₀_norm⟩ :=
        finiteField_unit_norm_surjective p (a * d) r emb hKP_card hF_card_KP hr_pos
          (AdjoinRoot.mk P Q) hQ_ne
      let A : F[X] := 1 + C (u₀ - 1) * L₀
      have hA_0 : A.eval γ₀ = u₀ := by
        dsimp only [A]; rw [eval_add, eval_one, eval_mul, eval_C, hL₀_zero]; ring
      have hA_other : ∀ b : Fin d, b.val ≠ 0 → A.eval (γ b) = 1 := by
        intro b hb
        dsimp only [A]; rw [eval_add, eval_one, eval_mul, eval_C, hL₀_other b hb, mul_zero, add_zero]
      have hA_cop : IsCoprime (P.map ι) A := hcop_P_of_eval A fun b => by
        by_cases hb : b.val = 0
        · have hγb : γ b = γ₀ := by dsimp only [γ]; rw [hb, pow_zero, pow_one]
          rw [hγb, hA_0]; exact hu₀_ne
        · rw [hA_other b hb]; exact one_ne_zero
      refine ⟨A, hA_cop, ?_⟩
      rw [pow_one]
      apply hdvd_of_eval_γ₀
      rw [Polynomial.map_sub, polyFrobNormF_map, eval_sub, sub_eq_zero]
      unfold polyFrobNorm
      rw [eval_prod]
      have hterm : ∀ j ∈ Finset.range s,
          (A.map (frobPowHom F p a j)).eval γ₀ =
            if d ∣ j then u₀ ^ (q ^ j) else 1 := by
        intro j hj
        have hjlt : j < s := Finset.mem_range.mp hj
        rw [heval_frob A j hjlt.le, hγ₀_mod (s - j)]
        by_cases hdj : d ∣ j
        · have hmod0 : (s - j) % d = 0 := by
            obtain ⟨t, ht⟩ := hdj
            have hsub : s - j = d * (r - t) := by rw [hr_eq, ht, ← Nat.mul_sub]
            rw [hsub, Nat.mul_mod_right]
          rw [ite_eq_left hdj, hmod0, pow_zero, pow_one, hA_0]
        · have hmod_ne : (s - j) % d ≠ 0 := by
            intro h0
            have hdsub : d ∣ s - j := Nat.dvd_of_mod_eq_zero h0
            have hadd : s - j + j = s := Nat.sub_add_cancel hjlt.le
            exact hdj ((Nat.dvd_add_right hdsub).mp (by rw [hadd]; exact ⟨r, hr_eq⟩))
          have hmod_lt : (s - j) % d < d := Nat.mod_lt _ hd_pos
          rw [ite_eq_right hdj]
          change (A.eval (γ ⟨(s - j) % d, hmod_lt⟩)) ^ (q ^ j) = 1
          rw [hA_other ⟨(s - j) % d, hmod_lt⟩ hmod_ne, one_pow]
      rw [Finset.prod_congr rfl hterm]
      have hprod_filt :
          (∏ j ∈ Finset.range s, if d ∣ j then u₀ ^ (q ^ j) else 1) =
            ∏ i ∈ Finset.range r, u₀ ^ ((p ^ (a * d)) ^ i) := by
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun j _ => j / d) ?_ ?_ ?_ ?_
        · intro j hj
          have hjlt : j < s := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_range, ht, Nat.mul_div_cancel_left t hd_pos]
          nlinarith
        · intro j₁ hj₁ j₂ hj₂ hEq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hj₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hj₂).2, hEq]
        · intro i hi
          have hilt : i < r := Finset.mem_range.mp hi
          refine ⟨d * i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d i⟩,
            Nat.mul_div_cancel_left i hd_pos⟩
          rw [hr_eq]; exact Nat.mul_lt_mul_of_pos_left hilt hd_pos
        · intro j hj
          have hmul_eq : (p ^ (a * d)) ^ (j / d) = q ^ j := by
            dsimp only [q]
            rw [pow_mul p a d, ← pow_mul (p ^ a) d (j / d),
              Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2]
          rw [hmul_eq]
      rw [hprod_filt, hu₀_norm, hemb_mk]
  | succ e ih =>
      obtain ⟨A₀, hA₀_cop, hA₀_dvd⟩ := ih
      let R₀ := polyFrobNormF p a s ι hqK hcardF A₀
      obtain ⟨D, hD⟩ := hA₀_dvd
      have hR₀_cop : IsCoprime P R₀ := by
        have h1 := isUnit_polyFrobNormF_of_isUnit p a s ι hqK hcardF P A₀
          ((isUnit_residue_mk_iff_isCoprime_general (P.map ι) A₀).mpr hA₀_cop)
        exact (isUnit_residue_mk_iff_isCoprime_general P R₀).mp h1
      obtain ⟨uP, uR, huPR⟩ := hR₀_cop
      let B : Poly K := -D * uR
      have hR₀B_mod : P ∣ R₀ * B + D := by
        refine ⟨D * uP, ?_⟩
        dsimp only [B]
        linear_combination -D * huPR
      obtain ⟨c, hc⟩ := frobTrace_surjective p (a * d) r emb hKP_card hF_card_KP hr_pos (AdjoinRoot.mk P B)
      let C₁ : F[X] := C c * L₀
      have hC₁_0 : C₁.eval γ₀ = c := by dsimp only [C₁]; rw [eval_mul, eval_C, hL₀_zero, mul_one]
      have hC₁_other : ∀ b : Fin d, b.val ≠ 0 → C₁.eval (γ b) = 0 := fun b hb => by
        dsimp only [C₁]; rw [eval_mul, eval_C, hL₀_other b hb, mul_zero]
      let trC₁ : F[X] := ∑ j ∈ Finset.range s, C₁.map (frobPowHom F p a j)
      have htr_eval : trC₁.eval γ₀ = (B.map ι).eval γ₀ := by
        dsimp only [trC₁]
        rw [eval_finsetSum]
        have hterm : ∀ j ∈ Finset.range s,
            (C₁.map (frobPowHom F p a j)).eval γ₀ =
              if d ∣ j then c ^ (q ^ j) else 0 := by
          intro j hj
          have hjlt : j < s := Finset.mem_range.mp hj
          rw [heval_frob C₁ j hjlt.le, hγ₀_mod (s - j)]
          by_cases hdj : d ∣ j
          · have hmod0 : (s - j) % d = 0 := by
              obtain ⟨t, ht⟩ := hdj
              have hsub : s - j = d * (r - t) := by rw [hr_eq, ht, ← Nat.mul_sub]
              rw [hsub, Nat.mul_mod_right]
            rw [ite_eq_left hdj, hmod0, pow_zero, pow_one, hC₁_0]
          · have hmod_ne : (s - j) % d ≠ 0 := by
              intro h0
              have hdsub : d ∣ s - j := Nat.dvd_of_mod_eq_zero h0
              have hadd : s - j + j = s := Nat.sub_add_cancel hjlt.le
              exact hdj ((Nat.dvd_add_right hdsub).mp (by rw [hadd]; exact ⟨r, hr_eq⟩))
            have hmod_lt : (s - j) % d < d := Nat.mod_lt _ hd_pos
            rw [ite_eq_right hdj]
            change (C₁.eval (γ ⟨(s - j) % d, hmod_lt⟩)) ^ (q ^ j) = 0
            rw [hC₁_other ⟨(s - j) % d, hmod_lt⟩ hmod_ne, zero_pow (pow_ne_zero _ (by omega))]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        have hsum_filt :
            (∑ j ∈ (Finset.range s).filter (fun j => d ∣ j), c ^ (q ^ j)) =
              ∑ i ∈ Finset.range r, c ^ ((p ^ (a * d)) ^ i) := by
          refine Finset.sum_bij (fun j _ => j / d) ?_ ?_ ?_ ?_
          · intro j hj
            have hjlt : j < s := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
            rw [Finset.mem_range, ht, Nat.mul_div_cancel_left t hd_pos]
            nlinarith
          · intro j₁ hj₁ j₂ hj₂ hEq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hj₁).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hj₂).2, hEq]
          · intro i hi
            have hilt : i < r := Finset.mem_range.mp hi
            refine ⟨d * i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d i⟩,
              Nat.mul_div_cancel_left i hd_pos⟩
            rw [hr_eq]; exact Nat.mul_lt_mul_of_pos_left hilt hd_pos
          · intro j hj
            have hmul_eq : (p ^ (a * d)) ^ (j / d) = q ^ j := by
              dsimp only [q]
              rw [pow_mul p a d, ← pow_mul (p ^ a) d (j / d),
                Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2]
            rw [hmul_eq]
        rw [hsum_filt]
        change frobTrace (p ^ (a * d)) r c = (B.map ι).eval γ₀
        rw [hc, hemb_mk]
      have htr_mem : ∃ trF : Poly K, trF.map ι = trC₁ := by
        let φ₁ := frobPowHom F p a 1
        have hφ₁ : ∀ z : F, φ₁ z = z ^ q := fun z => by
          simpa [q] using frobPowHom_apply F p a 1 z
        have htr_fix : trC₁.map φ₁ = trC₁ := by
          dsimp only [trC₁]
          rw [Polynomial.map_sum]
          have hcomp : ∀ j : ℕ, (C₁.map (frobPowHom F p a j)).map φ₁ =
              C₁.map (frobPowHom F p a (j + 1)) := fun j => by
            rw [Polynomial.map_map]
            congr 1; apply RingHom.ext; intro z
            rw [RingHom.comp_apply, hφ₁, frobPowHom_apply, frobPowHom_apply, ← pow_mul]
            congr 1
          rw [Finset.sum_congr rfl fun j _ => hcomp j]
          have hs_id : C₁.map (frobPowHom F p a s) = C₁.map (frobPowHom F p a 0) := by
            congr 1; apply RingHom.ext; intro z
            simp only [frobPowHom_apply, pow_zero, pow_one, ← hcardF, FiniteField.pow_card]
          have h1 := Finset.sum_range_succ' (fun j => C₁.map (frobPowHom F p a j)) s
          have h2 := Finset.sum_range_succ (fun j => C₁.map (frobPowHom F p a j)) s
          have h3 : (∑ j ∈ Finset.range s, C₁.map (frobPowHom F p a (j + 1))) +
                C₁.map (frobPowHom F p a 0) =
              (∑ j ∈ Finset.range s, C₁.map (frobPowHom F p a j)) +
                C₁.map (frobPowHom F p a s) := by rw [← h1, h2]
          rw [hs_id] at h3
          exact add_right_cancel h3
        have hcmem : ∀ n : ℕ, trC₁.coeff n ∈ Set.range ι := fun n => by
          rw [range_ringHom_eq_fixed ι, Set.mem_ofPred_eq, hqK]
          change (trC₁.coeff n) ^ q = trC₁.coeff n
          rw [← hφ₁]
          have hn := congrArg (fun g : F[X] => g.coeff n) htr_fix
          rwa [Polynomial.coeff_map] at hn
        refine ⟨∑ n ∈ Finset.range (trC₁.natDegree + 1), C (Classical.choose (hcmem n)) * X ^ n, ?_⟩
        ext n
        rw [Polynomial.map_sum, Polynomial.finsetSum_coeff]
        have hterm : ∀ k : ℕ, ((C (Classical.choose (hcmem k)) * X ^ k).map ι).coeff n =
            if k = n then trC₁.coeff k else 0 := fun k => by
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hkn : k = n
          · subst hkn; simp [Classical.choose_spec (hcmem k)]
          · simp [hkn, Ne.symm hkn]
        rw [Finset.sum_congr rfl fun k _ => hterm k]
        change (∑ k ∈ Finset.range (trC₁.natDegree + 1), (if k = n then trC₁.coeff k else 0)) =
          trC₁.coeff n
        by_cases hn : n < trC₁.natDegree + 1
        · rw [Finset.sum_eq_single n]
          · simp
          · intro k _ hkn; simp [hkn]
          · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · intro k hk
            have hklt : k < trC₁.natDegree + 1 := Finset.mem_range.mp hk
            simp [show k ≠ n by omega]
      obtain ⟨trF, htrF⟩ := htr_mem
      have hP_dvd_tr : P ∣ trF - B := by
        apply hdvd_of_eval_γ₀
        rw [Polynomial.map_sub, htrF, eval_sub, htr_eval, sub_self]
      let A : F[X] := A₀ * (1 + C₁ * (P.map ι) ^ (e + 1))
      have hA_cop : IsCoprime (P.map ι) A := by
        apply hA₀_cop.mul_right
        refine ⟨-C₁ * (P.map ι) ^ e, 1, ?_⟩
        rw [pow_succ']
        ring
      refine ⟨A, hA_cop, ?_⟩
      apply dvd_of_map_dvd_general ι
      rw [Polynomial.map_sub, Polynomial.map_pow, polyFrobNormF_map]
      have hmod_step : ∀ k : ℕ,
          (P.map ι) ^ (e + 2) ∣
            (∏ j ∈ Finset.range k, (1 + C₁.map (frobPowHom F p a j) * (P.map ι) ^ (e + 1))) -
              (1 + (∑ j ∈ Finset.range k, C₁.map (frobPowHom F p a j)) * (P.map ι) ^ (e + 1)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [Finset.prod_range_succ, Finset.sum_range_succ]
            set P_k := ∏ j ∈ Finset.range k, (1 + C₁.map (frobPowHom F p a j) * (P.map ι) ^ (e + 1))
            set s_k := ∑ j ∈ Finset.range k, C₁.map (frobPowHom F p a j)
            set a_k := C₁.map (frobPowHom F p a k)
            have h1 : (P.map ι) ^ (e + 2) ∣
                (P_k - (1 + s_k * (P.map ι) ^ (e + 1))) * (1 + a_k * (P.map ι) ^ (e + 1)) :=
              dvd_mul_of_dvd_left ihk _
            have h2 : (P.map ι) ^ (e + 2) ∣
                (s_k * a_k) * (P.map ι) ^ ((e + 1) + (e + 1)) :=
              dvd_mul_of_dvd_right (pow_dvd_pow (P.map ι) (by omega)) _
            have halg :
                P_k * (1 + a_k * (P.map ι) ^ (e + 1)) - (1 + (s_k + a_k) * (P.map ι) ^ (e + 1)) =
                  (P_k - (1 + s_k * (P.map ι) ^ (e + 1))) * (1 + a_k * (P.map ι) ^ (e + 1)) +
                    (s_k * a_k) * (P.map ι) ^ ((e + 1) + (e + 1)) := by
              rw [pow_add]; ring
            rw [halg]
            exact dvd_add h1 h2
      have hnorm_fac : polyFrobNorm p a s (1 + C₁ * (P.map ι) ^ (e + 1)) =
          ∏ j ∈ Finset.range s, (1 + C₁.map (frobPowHom F p a j) * (P.map ι) ^ (e + 1)) := by
        unfold polyFrobNorm
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_pow,
          map_frobPowHom_map_eq_general p a ι hqK P j]
      have h1 : (P.map ι) ^ (e + 2) ∣
          polyFrobNorm p a s A - R₀.map ι * (1 + trC₁ * (P.map ι) ^ (e + 1)) := by
        dsimp only [A, R₀]
        rw [polyFrobNorm_mul, polyFrobNormF_map, ← mul_sub, hnorm_fac]
        exact dvd_mul_of_dvd_right (hmod_step s) _
      have h2 : (P.map ι) ^ (e + 2) ∣
          R₀.map ι * (1 + trC₁ * (P.map ι) ^ (e + 1)) - Q.map ι := by
        have htr_map : P.map ι ∣ trC₁ - B.map ι := by
          rw [← htrF, ← Polynomial.map_sub]; exact Polynomial.map_dvd ι hP_dvd_tr
        have hR₀B_map : P.map ι ∣ R₀.map ι * B.map ι + D.map ι := by
          rw [← Polynomial.map_mul, ← Polynomial.map_add]; exact Polynomial.map_dvd ι hR₀B_mod
        have hD_map : R₀.map ι - Q.map ι = (P.map ι) ^ (e + 1) * D.map ι := by
          rw [← Polynomial.map_sub, ← Polynomial.map_pow, ← Polynomial.map_mul]; exact congrArg _ hD
        have h3 : P.map ι ∣ R₀.map ι * trC₁ + D.map ι := by
          have halg : R₀.map ι * trC₁ + D.map ι =
              R₀.map ι * (trC₁ - B.map ι) + (R₀.map ι * B.map ι + D.map ι) := by ring
          rw [halg]
          exact dvd_add (dvd_mul_of_dvd_right htr_map _) hR₀B_map
        have h4 : R₀.map ι * (1 + trC₁ * (P.map ι) ^ (e + 1)) - Q.map ι =
            (P.map ι) ^ (e + 1) * (R₀.map ι * trC₁ + D.map ι) := by
          linear_combination hD_map
        rw [h4, pow_succ]
        exact mul_dvd_mul_left _ h3
      have hsum : polyFrobNorm p a s A - Q.map ι =
          (polyFrobNorm p a s A - R₀.map ι * (1 + trC₁ * (P.map ι) ^ (e + 1))) +
            (R₀.map ι * (1 + trC₁ * (P.map ι) ^ (e + 1)) - Q.map ι) := by ring
      rw [hsum]
      exact dvd_add h1 h2

/-- **Generalized full residue-unit norm surjectivity**: for ANY finite field `K` of cardinality
`p ^ a`, any finite field `F` of characteristic `p` and cardinality `(p ^ a) ^ s` (`0 < s`), and
any monic `M : Poly K` whose irreducible factors all have degree dividing `s`,
`residueNormHom : (Residue F (M.map ι))ˣ →* (Residue K M)ˣ` is surjective. -/
theorem residueNormHom_surjective_of_dvd_s_general {K F : Type*}
    [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hcardF : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    Function.Surjective (residueNormHom p a s ι hqK hcardF M) := by
  intro v
  obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective v.val
  have hcopMQ : IsCoprime M Q :=
    (isUnit_residue_mk_iff_isCoprime_general M Q).mp (by rw [hQ]; exact v.isUnit)
  let factors : Finset (Poly K) := (normalizedFactors M).toFinset
  let mult : Poly K → ℕ := fun P => (normalizedFactors M).count P
  have hfac_mem : ∀ P ∈ factors, P ∈ normalizedFactors M := fun P hP => Multiset.mem_toFinset.mp hP
  have hfac_irr : ∀ P ∈ factors, Irreducible P := fun P hP =>
    irreducible_of_normalized_factor P (hfac_mem P hP)
  have hfac_mon : ∀ P ∈ factors, P.Monic := fun P hP =>
    ((Polynomial.mem_normalizedFactors_iff hM.ne_zero).mp (hfac_mem P hP)).2.1
  have hfac_pos : ∀ P ∈ factors, 1 ≤ mult P := fun P hP =>
    Multiset.count_pos.mpr (hfac_mem P hP)
  have hM_prod : (∏ P ∈ factors, P ^ mult P) = M := by
    have h1 : (∏ P ∈ factors, P ^ mult P) = (normalizedFactors M).prod :=
      (Finset.prod_multiset_count (normalizedFactors M)).symm
    rw [h1]
    simpa [hM.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors M
  have hprim : ∀ P ∈ factors, ∃ A_P : F[X],
      IsCoprime (P.map ι) A_P ∧ P ^ mult P ∣ polyFrobNormF p a s ι hqK hcardF A_P - Q := by
    intro P hP
    have hPm_dvd_M : P ^ mult P ∣ M := by
      rw [← hM_prod]; exact Finset.dvd_prod_of_mem _ hP
    have hP_dvd_M : P ∣ M :=
      (dvd_pow_self P (by have := hfac_pos P hP; omega)).trans hPm_dvd_M
    have hcopPQ : IsCoprime P Q := by
      obtain ⟨S, hS⟩ := hP_dvd_M
      obtain ⟨U, V, hUV⟩ := hcopMQ
      exact ⟨U * S, V, by rw [hS] at hUV; simpa [mul_comm, mul_left_comm, mul_assoc] using hUV⟩
    obtain ⟨A_P, hcop_A, hdvd_A⟩ :=
      primary_polyFrobNorm_surjective_general p a ι s ha hs hqK hcardF P (hfac_mon P hP) (hfac_irr P hP)
        (hdvd P (hfac_mem P hP)) Q hcopPQ (mult P - 1)
    have hmult_eq : mult P - 1 + 1 = mult P := Nat.sub_add_cancel (hfac_pos P hP)
    rw [hmult_eq] at hdvd_A
    exact ⟨A_P, hcop_A, hdvd_A⟩
  let I : factors → Ideal F[X] := fun P => Ideal.span {(P.1.map ι) ^ mult P.1}
  have hI_cop : Pairwise (Function.onFun IsCoprime I) := by
    intro P₁ P₂ hne
    have hP_ne : P₁.1 ≠ P₂.1 := fun h => hne (Subtype.ext h)
    have hnot_assoc : ¬ Associated P₁.1 P₂.1 := fun hass =>
      hP_ne (normalizedFactors_eq_of_dvd M P₁.1 (hfac_mem P₁.1 P₁.2)
        P₂.1 (hfac_mem P₂.1 P₂.2) hass.dvd)
    have hcop_base : IsCoprime P₁.1 P₂.1 :=
      ((hfac_irr P₁.1 P₁.2).isCoprime_or_dvd P₂.1).resolve_right
        (fun hd => hnot_assoc ((hfac_irr P₁.1 P₁.2).associated_of_dvd
          (hfac_irr P₂.1 P₂.2) hd))
    have hcop_pow : IsCoprime (P₁.1 ^ mult P₁.1) (P₂.1 ^ mult P₂.1) :=
      hcop_base.pow_left.pow_right
    obtain ⟨U, V, hUV⟩ := hcop_pow
    change IsCoprime (I P₁) (I P₂)
    rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
    have h1 : (P₁.1.map ι) ^ mult P₁.1 * U.map ι ∈ I P₁ :=
      Ideal.mem_span_singleton.mpr ⟨U.map ι, rfl⟩
    have h2 : (P₂.1.map ι) ^ mult P₂.1 * V.map ι ∈ I P₂ :=
      Ideal.mem_span_singleton.mpr ⟨V.map ι, rfl⟩
    have hsum := Submodule.add_mem_sup h1 h2
    have hmap1 : (P₁.1.map ι) ^ mult P₁.1 * U.map ι + (P₂.1.map ι) ^ mult P₂.1 * V.map ι = 1 := by
      have hm := congrArg (Polynomial.map ι) hUV
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_one] at hm
      linear_combination hm
    simpa only [Ideal.add_eq_sup, hmap1] using hsum
  let eCRT := Ideal.quotientInfRingEquivPiQuotient I hI_cop
  let target : ∀ P : factors, F[X] ⧸ I P :=
    fun P => Ideal.Quotient.mk (I P) (Classical.choose (hprim P.1 P.2))
  obtain ⟨A, hA_eq⟩ := Ideal.Quotient.mk_surjective (eCRT.symm target)
  have hA_mod : ∀ P : factors,
      (P.1.map ι) ^ mult P.1 ∣ A - Classical.choose (hprim P.1 P.2) := by
    intro P
    have h1 : eCRT (Ideal.Quotient.mk (⨅ Q : factors, I Q) A) P = target P := by
      rw [hA_eq, eCRT.apply_symm_apply]
    change Ideal.Quotient.mk (I P) A = Ideal.Quotient.mk (I P) (Classical.choose (hprim P.1 P.2)) at h1
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, h1, sub_self]))
  have hA_copM : IsCoprime (M.map ι) A := by
    rw [← hM_prod, Polynomial.map_prod]
    apply IsCoprime.prod_left
    intro P hP
    rw [Polynomial.map_pow]
    apply IsCoprime.pow_left
    have hAP := (Classical.choose_spec (hprim P hP)).1
    obtain ⟨U, V, hUV⟩ := hAP
    obtain ⟨W, hW⟩ := hA_mod ⟨P, hP⟩
    have hPm : P.map ι ∣ (P.map ι) ^ mult P := dvd_pow_self _ (by have := hfac_pos P hP; omega)
    obtain ⟨T, hT⟩ := hPm
    refine ⟨U - V * T * W, V, ?_⟩
    linear_combination hUV + V * hW + V * W * hT
  have hA_norm_dvd : M ∣ polyFrobNormF p a s ι hqK hcardF A - Q := by
    rw [← hM_prod]
    apply Finset.prod_dvd_of_coprime
    · intro P₁ hP₁ P₂ hP₂ hne
      have hnot_assoc : ¬ Associated P₁ P₂ := fun hass =>
        hne (normalizedFactors_eq_of_dvd M P₁ (hfac_mem P₁ hP₁) P₂ (hfac_mem P₂ hP₂) hass.dvd)
      exact (((hfac_irr P₁ hP₁).isCoprime_or_dvd P₂).resolve_right
        (fun hd => hnot_assoc ((hfac_irr P₁ hP₁).associated_of_dvd
          (hfac_irr P₂ hP₂) hd))).pow_left.pow_right
    · intro P hP
      have h1 : P ^ mult P ∣
          polyFrobNormF p a s ι hqK hcardF A -
            polyFrobNormF p a s ι hqK hcardF (Classical.choose (hprim P hP)) := by
        apply polyFrobNormF_mod_dvd p a s ι hqK hcardF (P ^ mult P)
        rw [Polynomial.map_pow]
        exact hA_mod ⟨P, hP⟩
      have h2 := (Classical.choose_spec (hprim P hP)).2
      have hsum : polyFrobNormF p a s ι hqK hcardF A - Q =
          (polyFrobNormF p a s ι hqK hcardF A -
            polyFrobNormF p a s ι hqK hcardF (Classical.choose (hprim P hP))) +
          (polyFrobNormF p a s ι hqK hcardF (Classical.choose (hprim P hP)) - Q) := by ring
      rw [hsum]
      exact dvd_add h1 h2
  have hAu : IsUnit (Ideal.Quotient.mk (Ideal.span {M.map ι}) A) :=
    (isUnit_residue_mk_iff_isCoprime_general (M.map ι) A).mpr hA_copM
  refine ⟨hAu.unit, ?_⟩
  apply Units.ext
  rw [residueNormHom_mk p a s ι hqK hcardF M A hAu.unit (IsUnit.unit_spec hAu), ← hQ]
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hA_norm_dvd))

end
end HayesCharacters.LangFiberCorrespondence
