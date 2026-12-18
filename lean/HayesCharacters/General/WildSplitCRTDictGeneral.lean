/-
Generalized split-CRT isomorphism, Lang-torsor fibre identity, and moment reduction
over an arbitrary finite field `K` of cardinality `p ^ a`.
-/
module

public import HayesCharacters.General.MomentBoundsGeneral
public import HayesCharacters.General.WildQuotientNormSurjGeneral
public import HayesCharacters.WildSplitCRTDict

@[expose] public section

open Polynomial UniqueFactorizationMonoid HayesCharacters.MomentBounds
  HayesCharacters.LangFiberCorrespondence
open scoped BigOperators

namespace HayesCharacters.LangFiberCorrespondence

noncomputable section
open Classical

private theorem charP_of_zmod_algG (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Algebra (ZMod p) E] :
    CharP E p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p

private theorem galoisField_card_eq_wildG (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    [Fintype (GaloisField p n)] :
    Fintype.card (GaloisField p n) = p ^ n :=
  Nat.card_eq_fintype_card.symm.trans (GaloisField.card p n hn.ne')

private theorem dvd_of_map_dvd_wildG {F E : Type*} [Field F] [Field E] (ι : F →+* E)
    (M Q : F[X]) (h : M.map ι ∣ Q.map ι) : M ∣ Q := by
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
        rw [show ((C M.leadingCoeff⁻¹ * M) * (Q /ₘ (C M.leadingCoeff⁻¹ * M))).map ι = _ from
          Polynomial.map_mul ι]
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
    exact ⟨C M.leadingCoeff⁻¹ * (Q /ₘ (C M.leadingCoeff⁻¹ * M)), by linear_combination -hmod⟩

private theorem isUnit_residue_mk_iffG {K : Type*} [Field K] (M P : Poly K) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {M}) P) ↔ IsCoprime M P := by
  constructor
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (Residue K M)ˣ).val
    have hmul : Ideal.Quotient.mk (Ideal.span {M}) (P * Q - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu_eq, hQ, Units.mul_inv, sub_self]
    obtain ⟨A, hA⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul)
    exact ⟨-A, Q, by linear_combination hA⟩
  · rintro ⟨A, B, hAB⟩
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {M}) B, ?_⟩
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {M})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨-A, by linear_combination hAB⟩

private theorem group_card_eq_range_mul_kerG {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    Fintype.card G = Fintype.card f.range * Fintype.card f.ker := by
  let g : G → f.range := fun x => ⟨f x, ⟨x, rfl⟩⟩
  have hpart : Fintype.card G = ∑ y : f.range, (Finset.univ.filter (fun x : G => g x = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
      (t := (Finset.univ : Finset f.range)) (f := g) (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  have hfib : ∀ y : f.range, (Finset.univ.filter (fun x : G => g x = y)).card = Fintype.card f.ker := by
    intro y
    obtain ⟨x₀, hx₀⟩ := y.property
    have hset : Finset.univ.filter (fun x : G => g x = y) =
        (Finset.univ : Finset f.ker).image (fun k => x₀ * k.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hgx
        have hfx : f x = f x₀ := (congrArg Subtype.val hgx).trans hx₀.symm
        have hmem : x₀⁻¹ * x ∈ f.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hfx, inv_mul_cancel]
        exact ⟨⟨x₀⁻¹ * x, hmem⟩, mul_inv_cancel_left x₀ x⟩
      · rintro ⟨k, rfl⟩
        apply Subtype.ext
        change f (x₀ * k.val) = y.val
        rw [map_mul, MonoidHom.mem_ker.mp k.property, mul_one, hx₀]
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (mul_left_cancel hab)),
      Finset.card_univ]
  rw [Finset.sum_congr rfl fun y _ => hfib y, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem natCard_eq_range_mul_kerG {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact group_card_eq_range_mul_kerG f

private theorem subgroup_eq_of_le_of_natCard_eqG {G : Type*} [Group G] [Fintype G]
    {A B : Subgroup G} (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  apply le_antisymm hle
  intro x hx
  by_contra hxA
  have hlt : Nat.card A < Nat.card B := by
    let f : A ↪ B := ⟨fun y => ⟨y.1, hle y.2⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : B → G) h)⟩
    have hnot : (⟨x, hx⟩ : B) ∉ Set.range f := by
      rintro ⟨y, hy⟩
      have hy' : y.1 = x := congrArg (Subtype.val : B → G) hy
      exact hxA (hy' ▸ y.2)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsub : (Finset.univ : Finset A).image f ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => hnot ?_⟩
      have hmem : (⟨x, hx⟩ : B) ∈ (Finset.univ : Finset A).image f := heq ▸ Finset.mem_univ _
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
      exact ⟨y, hy⟩
    have hlt_fin := Finset.card_lt_card hsub
    rwa [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ] at hlt_fin
  omega

/-! ### 1. Splitting monic `M : Poly K` over `F` and Split-CRT isomorphism -/

/-- Even splitting stride `s = 2 * ∏ P ∈ (normalizedFactors M).toFinset, P.natDegree`. -/
def splitStrideG {K : Type*} [Field K] (M : Poly K) : ℕ :=
  2 * ∏ P ∈ (normalizedFactors M).toFinset, P.natDegree

theorem splitStrideG_pos {K : Type*} [Field K] [Fintype K] (M : Poly K) : 0 < splitStrideG M := by
  unfold splitStrideG
  apply Nat.mul_pos (by norm_num)
  apply Finset.prod_pos
  intro P hP
  exact ArithmeticEuler.irreducible_natDegree_pos
    (irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP))

theorem splitStrideG_even {K : Type*} [Field K] (M : Poly K) : Even (splitStrideG M) :=
  ⟨∏ P ∈ (normalizedFactors M).toFinset, P.natDegree, by unfold splitStrideG; ring⟩

theorem dvd_splitStrideG_of_mem_normalizedFactors {K : Type*} [Field K] (M P : Poly K)
    (hP : P ∈ normalizedFactors M) : P.natDegree ∣ splitStrideG M := by
  unfold splitStrideG
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.mpr hP)) 2

private theorem irred_map_splits_multisetG {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hF_card : Fintype.card F = (p ^ a) ^ s)
    (P : Poly K) (hP_mon : P.Monic) (hP_irr : Irreducible P) (hdvd : P.natDegree ∣ s) :
    ∃ L : Multiset F, P.map ι = (L.map (fun b => X - C b)).prod := by
  let q := p ^ a
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq_gt1 : 1 < q := by
    have : 1 < p ^ 1 := by simpa using (Fact.out : p.Prime).one_lt
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) ha)
  have hq_pos : 0 < q := by omega
  have hF_card_K : Fintype.card F = (Fintype.card K) ^ s := by rw [hqK]; exact hF_card
  haveI : Fact (Irreducible P) := ⟨hP_irr⟩
  let d := P.natDegree
  have hd_pos : 0 < d := ArithmeticEuler.irreducible_natDegree_pos hP_irr
  obtain ⟨γ₀, hγ₀_root⟩ := exists_root_of_dvd_s_general ι s hs hF_card_K P hP_mon hP_irr hdvd
  letI : Fintype (AdjoinRoot P) :=
    Fintype.ofEquiv (Fin d → K)
      (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv.symm
  have hKP_card : Fintype.card (AdjoinRoot P) = q ^ d := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (AdjoinRoot.powerBasisAux hP_irr.ne_zero).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card, hqK, q, d]
  have hγ₀_eval₂ : Polynomial.eval₂ ι γ₀ P = 0 := by rwa [← Polynomial.eval_map]
  let emb : AdjoinRoot P →+* F := AdjoinRoot.lift ι γ₀ hγ₀_eval₂
  have hemb_mk : ∀ R : Poly K, emb (AdjoinRoot.mk P R) = (R.map ι).eval γ₀ := fun R => by
    simp only [emb, AdjoinRoot.lift_mk, Polynomial.eval_map]
  have hγ₀_d : γ₀ ^ (q ^ d) = γ₀ := by
    have h1 : emb (AdjoinRoot.root P) = γ₀ := AdjoinRoot.lift_root hγ₀_eval₂
    rw [← h1, ← map_pow, ← hKP_card, FiniteField.pow_card]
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
  have hmap_frob : ∀ (R : Poly K) (j : ℕ),
      (R.map ι).map (frobPowHom F p a j) = R.map ι := fun R j => by
    rw [Polynomial.map_map]; congr 1; apply RingHom.ext; intro c
    simp only [RingHom.comp_apply, frobPowHom_apply]
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ, pow_mul, ih, ← map_pow, ← hqK, FiniteField.pow_card c]
  have hγ_ne : ∀ b : Fin d, b.val ≠ 0 → γ₀ ≠ γ b := by
    intro b hb heq
    have hfix : ∀ x : AdjoinRoot P, (emb x) ^ (q ^ b.val) = emb x := by
      intro x
      obtain ⟨R, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [hemb_mk]
      have h2 := Polynomial.eval_map_apply (f := frobPowHom F p a b.val) (p := R.map ι) (x := γ₀)
      simp only [hmap_frob R b.val, frobPowHom_apply] at h2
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
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, hKP_card]
    have hsub : img ⊆ polyFix.roots.toFinset := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hne0, Polynomial.IsRoot.def]
      dsimp only [polyFix]; rw [eval_sub, eval_pow, eval_X, hfix x, sub_self]
    have hle : q ^ d ≤ q ^ b.val := calc
      q ^ d = img.card := himg_card.symm
      _ ≤ polyFix.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ polyFix.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      _ = q ^ b.val := hdeg_fix
    have hlt : q ^ b.val < q ^ d := Nat.pow_lt_pow_right hq_gt1 b.isLt
    omega
  have hPsplit : P.map ι = ∏ b : Fin d, (X - C (γ b)) := by
    have hdvd_prod : (∏ b : Fin d, (X - C (γ b))) ∣ P.map ι := by
      apply Finset.prod_dvd_of_coprime
      · intro b₁ _ b₂ _ hne
        have hγ_diff : γ b₁ ≠ γ b₂ := by
          intro heq
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · have hdiff := congrArg (fun z => z ^ (q ^ (d - b₁.val))) heq
            dsimp only [γ] at hdiff
            rw [← pow_mul, ← pow_add, Nat.add_sub_of_le b₁.isLt.le, hγ₀_d,
              ← pow_mul, ← pow_add, hγ₀_mod] at hdiff
            have hmod_eq : (b₂.val + (d - b₁.val)) % d = b₂.val - b₁.val := by
              have : b₂.val + (d - b₁.val) = d + (b₂.val - b₁.val) := by omega
              rw [this, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by have := b₁.isLt; have := b₂.isLt; omega)
            rw [hmod_eq] at hdiff
            exact hγ_ne ⟨b₂.val - b₁.val, by apply lt_of_le_of_lt (Nat.sub_le _ _) <;> exact Fin.isLt _⟩
              (Nat.sub_ne_zero_of_lt hlt) hdiff
          · have hdiff := congrArg (fun z => z ^ (q ^ (d - b₂.val))) heq.symm
            dsimp only [γ] at hdiff
            rw [← pow_mul, ← pow_add, Nat.add_sub_of_le b₂.isLt.le, hγ₀_d,
              ← pow_mul, ← pow_add, hγ₀_mod] at hdiff
            have hmod_eq : (b₁.val + (d - b₂.val)) % d = b₁.val - b₂.val := by
              have : b₁.val + (d - b₂.val) = d + (b₁.val - b₂.val) := by omega
              rw [this, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by have := b₁.isLt; have := b₂.isLt; omega)
            rw [hmod_eq] at hdiff
            exact hγ_ne ⟨b₁.val - b₂.val, by apply lt_of_le_of_lt (Nat.sub_le _ _) <;> exact Fin.isLt _⟩
              (Nat.sub_ne_zero_of_lt hgt) hdiff
        refine ⟨C (γ b₂ - γ b₁)⁻¹, -C (γ b₂ - γ b₁)⁻¹, ?_⟩
        have hne' : γ b₂ - γ b₁ ≠ 0 := sub_ne_zero.mpr hγ_diff.symm
        calc
          C (γ b₂ - γ b₁)⁻¹ * (X - C (γ b₁)) + -C (γ b₂ - γ b₁)⁻¹ * (X - C (γ b₂))
            = C ((γ b₂ - γ b₁)⁻¹ * (γ b₂ - γ b₁)) := by rw [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
      · intro b _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        have h2 := Polynomial.eval_map_apply (f := frobPowHom F p a b.val) (p := P.map ι) (x := γ₀)
        rw [hmap_frob P b.val, hγ₀_root, map_zero, frobPowHom_apply] at h2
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
  refine ⟨(Finset.univ : Finset (Fin d)).val.map γ, ?_⟩
  rw [hPsplit, Multiset.map_map]
  rfl

private theorem roots_prod_linear_multisetG {F : Type*} [Field F] (L : Multiset F) :
    ((L.map (fun b => (X - C b : F[X]))).prod).roots = L := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      have hmon_t : ((t.map (fun c => (X - C c : F[X]))).prod).Monic := by
        clear ih b
        induction t using Multiset.induction_on with
        | empty => simp
        | cons c u ihu =>
            rw [Multiset.map_cons, Multiset.prod_cons]
            exact (Polynomial.monic_X_sub_C c).mul ihu
      have hmul_ne : (X - C b) * (t.map (fun c => (X - C c : F[X]))).prod ≠ 0 :=
        ((Polynomial.monic_X_sub_C b).mul hmon_t).ne_zero
      rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

private theorem multiset_prod_nsmul_singletonG {R : Type*} [CommMonoid R] (x : R) (n : ℕ) :
    ((n • ({x} : Multiset R)).prod) = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Multiset.prod_add, Multiset.prod_singleton, ih, pow_succ]

/-- Complete linear factorization of `M.map ι` over any splitting field `F` of cardinality `(p ^ a) ^ s`. -/
theorem monic_map_splits_prodG {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hF_card : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    M.map ι =
      ∏ γ ∈ (M.map ι).roots.toFinset, (X - C γ) ^ ((M.map ι).roots.count γ) ∧
    (M.map ι).roots.toFinset.card ≤ M.natDegree := by
  have hM_prod : (normalizedFactors M).prod = M := by
    simpa [hM.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors M
  have hexists_L : ∃ L : Multiset F, M.map ι = (L.map (fun b => X - C b)).prod := by
    have haux : ∀ S : Multiset (Poly K),
        (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree ∣ s) →
        ∃ L : Multiset F, S.prod.map ι = (L.map (fun b => X - C b)).prod := by
      intro S hS
      induction S using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons P t ih =>
          have hP := hS P (Multiset.mem_cons_self P t)
          obtain ⟨LP, hLP⟩ := irred_map_splits_multisetG p a ι s ha hs hqK hF_card P hP.1 hP.2.1 hP.2.2
          obtain ⟨Lt, hLt⟩ := ih fun Q hQ => hS Q (Multiset.mem_cons_of_mem hQ)
          refine ⟨LP + Lt, ?_⟩
          rw [Multiset.prod_cons, Polynomial.map_mul, hLP, hLt, Multiset.map_add, Multiset.prod_add]
    rw [← hM_prod]
    exact haux (normalizedFactors M) fun P hP =>
      ⟨((Polynomial.mem_normalizedFactors_iff hM.ne_zero).mp hP).2.1,
       irreducible_of_normalized_factor P hP, hdvd P hP⟩
  obtain ⟨L, hL⟩ := hexists_L
  have hroots_eq : (M.map ι).roots = L := by rw [hL, roots_prod_linear_multisetG L]
  refine ⟨?_, ?_⟩
  · have hcount : (∏ γ ∈ L.toFinset, (X - C γ) ^ (L.count γ)) =
        (L.map (fun b => (X - C b : F[X]))).prod := by
      conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq L]
      have hgen : ∀ (S : Finset F),
          (∏ γ ∈ S, (X - C γ : F[X]) ^ (L.count γ)) =
            ((∑ γ ∈ S, L.count γ • ({γ} : Multiset F)).map (fun b => (X - C b : F[X]))).prod := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert b t hb ih =>
            rw [Finset.prod_insert hb, Finset.sum_insert hb, Multiset.map_add, Multiset.prod_add,
              Multiset.map_nsmul, Multiset.map_singleton, multiset_prod_nsmul_singletonG, ih]
      exact hgen L.toFinset
    rw [hroots_eq, hL, hcount]
  · calc
      (M.map ι).roots.toFinset.card ≤ (M.map ι).roots.card := Multiset.toFinset_card_le _
      _ ≤ (M.map ι).natDegree := Polynomial.card_roots' (M.map ι)
      _ = M.natDegree := hM.natDegree_map ι

abbrev SplitRootsG {K F : Type*} [Field K] [Field F] (ι : K →+* F) (M : Poly K) :=
  ↥((M.map ι).roots.toFinset)

def splitRootMultG {K F : Type*} [Field K] [Field F] (ι : K →+* F) (M : Poly K)
    (γ : SplitRootsG ι M) : ℕ :=
  (M.map ι).roots.count γ.val

theorem splitRootMultG_pos {K F : Type*} [Field K] [Field F] (ι : K →+* F) (M : Poly K)
    (γ : SplitRootsG ι M) : 1 ≤ splitRootMultG ι M γ :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp γ.property)

def splitRootTruncG {K F : Type*} [Field K] [Field F] (ι : K →+* F) (M : Poly K)
    (γ : SplitRootsG ι M) : ℕ :=
  splitRootMultG ι M γ - 1

theorem splitRootTruncG_succ {K F : Type*} [Field K] [Field F] (ι : K →+* F) (M : Poly K)
    (γ : SplitRootsG ι M) : splitRootTruncG ι M γ + 1 = splitRootMultG ι M γ :=
  Nat.sub_add_cancel (splitRootMultG_pos ι M γ)

abbrev splitRootIdealG {K F : Type*} [Field K] [Field F] (ι : K →+* F) (M : Poly K)
    (γ : SplitRootsG ι M) : Ideal F[X] :=
  Ideal.span {(X - C γ.val) ^ (splitRootTruncG ι M γ + 1)}

theorem splitRootIdealG_coprime {K F : Type*} [Field K] [Field F] (ι : K →+* F) (M : Poly K) :
    Pairwise (Function.onFun IsCoprime (splitRootIdealG ι M)) := by
  intro γ₁ γ₂ hne
  have hne_val : γ₁.val ≠ γ₂.val := fun h => hne (Subtype.ext h)
  have hcop_lin : IsCoprime (X - C γ₁.val) (X - C γ₂.val) := by
    refine ⟨C (γ₂.val - γ₁.val)⁻¹, -C (γ₂.val - γ₁.val)⁻¹, ?_⟩
    have hsub_ne : γ₂.val - γ₁.val ≠ 0 := sub_ne_zero.mpr hne_val.symm
    calc
      C (γ₂.val - γ₁.val)⁻¹ * (X - C γ₁.val) + -C (γ₂.val - γ₁.val)⁻¹ * (X - C γ₂.val)
        = C ((γ₂.val - γ₁.val)⁻¹ * (γ₂.val - γ₁.val)) := by rw [map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hsub_ne, map_one]
  have hcop_pow :
      IsCoprime ((X - C γ₁.val) ^ (splitRootTruncG ι M γ₁ + 1))
        ((X - C γ₂.val) ^ (splitRootTruncG ι M γ₂ + 1)) :=
    hcop_lin.pow_left.pow_right
  obtain ⟨U, V, hUV⟩ := hcop_pow
  change IsCoprime (splitRootIdealG ι M γ₁) (splitRootIdealG ι M γ₂)
  rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
  have h1 : (X - C γ₁.val) ^ (splitRootTruncG ι M γ₁ + 1) * U ∈ splitRootIdealG ι M γ₁ :=
    Ideal.mem_span_singleton.mpr ⟨U, rfl⟩
  have h2 : (X - C γ₂.val) ^ (splitRootTruncG ι M γ₂ + 1) * V ∈ splitRootIdealG ι M γ₂ :=
    Ideal.mem_span_singleton.mpr ⟨V, rfl⟩
  have hsum := Submodule.add_mem_sup h1 h2
  have hsum1 : (X - C γ₁.val) ^ (splitRootTruncG ι M γ₁ + 1) * U +
      (X - C γ₂.val) ^ (splitRootTruncG ι M γ₂ + 1) * V = 1 := by linear_combination hUV
  simpa only [Ideal.add_eq_sup, hsum1] using hsum

theorem splitRootIdealG_iInf {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hF_card : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    (⨅ γ : SplitRootsG ι M, splitRootIdealG ι M γ) = Ideal.span {M.map ι} := by
  have hp : (∏ γ : SplitRootsG ι M, splitRootIdealG ι M γ) =
      ⨅ γ : SplitRootsG ι M, splitRootIdealG ι M γ := by
    have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := (Finset.univ : Finset (SplitRootsG ι M))) (J := splitRootIdealG ι M)
      (fun _ _ _ _ hne => splitRootIdealG_coprime ι M hne)
    simpa only [Finset.mem_univ, iInf_pos] using h
  rw [← hp]
  simp_rw [splitRootIdealG]
  rw [Ideal.prod_span_singleton]
  have hprod_eq : (∏ γ : SplitRootsG ι M, (X - C γ.val) ^ (splitRootTruncG ι M γ + 1)) = M.map ι := by
    have hsplit := (monic_map_splits_prodG p a ι s ha hs hqK hF_card M hM hdvd).1
    have h1 : (∏ γ : SplitRootsG ι M, (X - C γ.val) ^ (splitRootTruncG ι M γ + 1)) =
        ∏ γ : SplitRootsG ι M, (X - C γ.val) ^ ((M.map ι).roots.count γ.val) :=
      Finset.prod_congr rfl fun γ _ => by rw [splitRootTruncG_succ]; rfl
    exact (h1.trans (Finset.prod_coe_sort (M.map ι).roots.toFinset
      (fun γ => (X - C γ) ^ ((M.map ι).roots.count γ)))).trans hsplit.symm
  rw [hprod_eq]

def splitCRTPiShiftEquivG {K F : Type*} [Field K] [Field F] [Fintype F]
    (ι : K →+* F) (M : Poly K) :
    (∀ γ : SplitRootsG ι M, F[X] ⧸ splitRootIdealG ι M γ) ≃+*
      (∀ γ : SplitRootsG ι M, Truncated F (splitRootTruncG ι M γ)) :=
  piRingEquiv fun γ => shiftTruncEquiv γ.val (splitRootTruncG ι M γ)

def splitCRTRingEquivG {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hF_card : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    Residue F (M.map ι) ≃+*
      (∀ γ : SplitRootsG ι M, Truncated F (splitRootTruncG ι M γ)) :=
  ((Ideal.quotEquivOfEq (splitRootIdealG_iInf p a ι s ha hs hqK hF_card M hM hdvd).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient (splitRootIdealG ι M) (splitRootIdealG_coprime ι M))).trans
    (splitCRTPiShiftEquivG ι M)

theorem splitCRTRingEquivG_mk {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hF_card : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s)
    (Q : F[X]) (γ : SplitRootsG ι M) :
    splitCRTRingEquivG p a ι s ha hs hqK hF_card M hM hdvd
        (Ideal.Quotient.mk (Ideal.span {M.map ι}) Q) γ =
      truncMk F (splitRootTruncG ι M γ) (shiftPolyEquiv γ.val Q) :=
  shiftTruncEquiv_mk γ.val (splitRootTruncG ι M γ) Q

def splitCRTUnitEquivG {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hF_card : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    (Residue F (M.map ι))ˣ ≃*
      (∀ γ : SplitRootsG ι M, (Truncated F (splitRootTruncG ι M γ))ˣ) :=
  (Units.mapEquiv (splitCRTRingEquivG p a ι s ha hs hqK hF_card M hM hdvd).toMulEquiv).trans
    MulEquiv.piUnits

/-! ### 2. Split product group `SplitBoxGroupG`, pullback character, and Lang torsor exactness -/

abbrev SplitBoxGroupG (K F : Type*) [Field K] [Field F] [Fintype F]
    (ι : K →+* F) (M : Poly K) (ell : ℕ) :=
  (∀ γ : SplitRootsG ι M, (Truncated F (splitRootTruncG ι M γ))ˣ) × Top F ell

abbrev SplitBoxGroupEG (K F E : Type*) [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (ι : K →+* F) (M : Poly K) (ell : ℕ) :=
  (∀ γ : SplitRootsG ι M, (Truncated E (splitRootTruncG ι M γ))ˣ) × Top E ell

def fullBoxNormHomG {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hcardF : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    SplitBoxGroupG K F ι M ell →* (Residue K M)ˣ × Top K ell :=
  let eU := splitCRTUnitEquivG p a ι s ha hs hqK hcardF M hM hdvd
  { toFun := fun g => (residueNormHom p a s ι hqK hcardF M (eU.symm g.1),
      topNormHom p a s ι hqK hcardF ell g.2)
    map_one' := Prod.ext
      (by change residueNormHom p a s ι hqK hcardF M (eU.symm 1) = 1; rw [map_one, map_one])
      (map_one _)
    map_mul' := fun x y => Prod.ext
      (by change residueNormHom p a s ι hqK hcardF M (eU.symm (x.1 * y.1)) = _; rw [map_mul, map_mul]; rfl)
      (map_mul _ _ _) }

theorem fullBoxNormHomG_surjective {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hcardF : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s) :
    Function.Surjective (fullBoxNormHomG p a ι s ha hs hqK hcardF M hM ell hdvd) := by
  intro ⟨u, t⟩
  obtain ⟨uF, huF⟩ := residueNormHom_surjective_of_dvd_s_general p a ι s ha hs hqK hcardF M hM hdvd u
  obtain ⟨tF, htF⟩ := topNormHom_surjective p a s ι hqK hcardF hs ell t
  let eU := splitCRTUnitEquivG p a ι s ha hs hqK hcardF M hM hdvd
  refine ⟨(eU uF, tF), Prod.ext ?_ htF⟩
  change residueNormHom p a s ι hqK hcardF M (eU.symm (eU uF)) = u
  rw [eU.symm_apply_apply, huF]

def pullbackWeightG {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hcardF : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s)
    (χ : FullBoxChar K M ell) :
    SplitBoxGroupG K F ι M ell →* ℂ where
  toFun h := χ (Additive.ofMul (fullBoxNormHomG p a ι s ha hs hqK hcardF M hM ell hdvd h))
  map_one' := by
    rw [map_one]
    exact AddChar.map_zero_eq_one χ
  map_mul' x y := by
    rw [map_mul]
    exact AddChar.map_add_eq_mul χ _ _

theorem pullbackWeightG_sum_eq_zero {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hcardF : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s)
    (χ : FullBoxChar K M ell) (hχ : χ ≠ 1)
    [Fintype (SplitBoxGroupG K F ι M ell)] :
    (∑ h : SplitBoxGroupG K F ι M ell,
      pullbackWeightG p a ι s ha hs hqK hcardF M hM ell hdvd χ h) = 0 := by
  let w := pullbackWeightG p a ι s ha hs hqK hcardF M hM ell hdvd χ
  have hex : ∃ h₀ : SplitBoxGroupG K F ι M ell, w h₀ ≠ 1 := by
    by_contra hall
    apply hχ
    ext x
    obtain ⟨g, rfl⟩ : ∃ g : (Residue K M)ˣ × Top K ell, Additive.ofMul g = x :=
      ⟨Additive.toMul x, rfl⟩
    obtain ⟨h₀, hh₀⟩ := fullBoxNormHomG_surjective p a ι s ha hs hqK hcardF M hM ell hdvd g
    have h1 : w h₀ = 1 := by
      by_contra hne
      exact hall ⟨h₀, hne⟩
    change χ (Additive.ofMul g) = 1
    rw [← hh₀]
    exact h1
  obtain ⟨h₀, hh₀⟩ := hex
  have hmul : w h₀ * (∑ h : SplitBoxGroupG K F ι M ell, w h) =
      ∑ h : SplitBoxGroupG K F ι M ell, w h := by
    rw [Finset.mul_sum]
    calc
      (∑ h, w h₀ * w h) = ∑ h, w (h₀ * h) :=
        Finset.sum_congr rfl fun h _ => (map_mul w h₀ h).symm
      _ = ∑ h, w h := Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ (fun _ => rfl)
  have hfac : (w h₀ - 1) * (∑ h : SplitBoxGroupG K F ι M ell, w h) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hh₀)

theorem pullbackWeightG_norm_le_one {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (p a : ℕ) [Fact p.Prime] [CharP F p]
    (ι : K →+* F) (s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hqK : Fintype.card K = p ^ a) (hcardF : Fintype.card F = (p ^ a) ^ s)
    (M : Poly K) (hM : M.Monic) (ell : ℕ)
    (hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s)
    (χ : FullBoxChar K M ell) [Fintype (SplitBoxGroupG K F ι M ell)]
    (h : SplitBoxGroupG K F ι M ell) :
    ‖pullbackWeightG p a ι s ha hs hqK hcardF M hM ell hdvd χ h‖ ≤ 1 := by
  let w := pullbackWeightG p a ι s ha hs hqK hcardF M hM ell hdvd χ
  let n := Fintype.card (SplitBoxGroupG K F ι M ell)
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have hpow1 : w h ^ n = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hnorm_pow : ‖w h‖ ^ n = 1 := by
    rw [← norm_pow, hpow1, norm_one]
  have hnorm_eq : ‖w h‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖w h‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (norm_nonneg _) hn_pos.ne'
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl 1 this
    · have : 1 ^ n < ‖w h‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one hn_pos.ne'
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl 1 this
  exact hnorm_eq.le

def relNormHomG {K F E : Type*} [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_F : K →+* F) (ι_FE : F →+* E)
    (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (M : Poly K) (ell : ℕ) :
    SplitBoxGroupEG K F E ι_F M ell →* SplitBoxGroupG K F ι_F M ell where
  toFun g :=
    (fun γ => truncNormHom p f r ι_FE hq hcard (splitRootTruncG ι_F M γ) (g.1 γ),
     topNormHom p f r ι_FE hq hcard ell g.2)
  map_one' := Prod.ext (funext fun _ => map_one _) (map_one _)
  map_mul' x y := Prod.ext (funext fun _ => map_mul _ _ _) (map_mul _ _ _)

theorem relNormHomG_surjective {K F E : Type*} [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_F : K →+* F) (ι_FE : F →+* E)
    (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (hr : 0 < r) (M : Poly K) (ell : ℕ) :
    Function.Surjective (relNormHomG p f r ι_F ι_FE hq hcard M ell) := by
  intro ⟨u, t⟩
  have hu : ∀ γ : SplitRootsG ι_F M,
      ∃ v, truncNormHom p f r ι_FE hq hcard (splitRootTruncG ι_F M γ) v = u γ :=
    fun γ => truncNormHom_surj p f r ι_FE hq hcard hr (splitRootTruncG ι_F M γ) (u γ)
  obtain ⟨tE, htE⟩ := topNormHom_surjective p f r ι_FE hq hcard hr ell t
  refine ⟨(fun γ => Classical.choose (hu γ), tE), Prod.ext ?_ htE⟩
  funext γ
  exact Classical.choose_spec (hu γ)

def frobGroupEndoG {K F E : Type*} [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι_F : K →+* F) (M : Poly K) (ell : ℕ) :
    SplitBoxGroupEG K F E ι_F M ell →* SplitBoxGroupEG K F E ι_F M ell where
  toFun g := (fun γ => frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (g.1 γ),
    frobTopHom E p f ell g.2)
  map_one' := Prod.ext (funext fun _ => map_one _) (map_one _)
  map_mul' x y := Prod.ext (funext fun _ => map_mul _ _ _) (map_mul _ _ _)

def langGroupHomG {K F E : Type*} [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι_F : K →+* F) (M : Poly K) (ell : ℕ) :
    SplitBoxGroupEG K F E ι_F M ell →* SplitBoxGroupEG K F E ι_F M ell where
  toFun Y := frobGroupEndoG p f ι_F M ell Y * Y⁻¹
  map_one' := by simp
  map_mul' x y := by
    apply Prod.ext
    · funext γ
      change frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (x.1 γ * y.1 γ) * (x.1 γ * y.1 γ)⁻¹ =
        (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (x.1 γ) * (x.1 γ)⁻¹) *
        (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (y.1 γ) * (y.1 γ)⁻¹)
      rw [map_mul, mul_inv_rev]
      calc
        frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (x.1 γ) *
            frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (y.1 γ) *
            ((y.1 γ)⁻¹ * (x.1 γ)⁻¹)
          = frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (x.1 γ) *
              (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (y.1 γ) *
                ((x.1 γ)⁻¹ * (y.1 γ)⁻¹)) := by rw [mul_assoc, mul_comm (y.1 γ)⁻¹]
        _ = frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (x.1 γ) *
              ((x.1 γ)⁻¹ * (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (y.1 γ) *
                (y.1 γ)⁻¹)) := by
          rw [mul_left_comm (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (y.1 γ))]
        _ = (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (x.1 γ) * (x.1 γ)⁻¹) *
              (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (y.1 γ) * (y.1 γ)⁻¹) := by
          rw [← mul_assoc]
    · apply Subtype.ext
      change (frobTopHom E p f ell (x.2 * y.2) * (x.2 * y.2)⁻¹).val =
        ((frobTopHom E p f ell x.2 * x.2⁻¹) * (frobTopHom E p f ell y.2 * y.2⁻¹)).val
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, mul_inv_rev]
      calc
        (frobTopHom E p f ell x.2).val * (frobTopHom E p f ell y.2).val *
            (y.2.val⁻¹ * x.2.val⁻¹)
          = (frobTopHom E p f ell x.2).val *
              ((frobTopHom E p f ell y.2).val * (x.2.val⁻¹ * y.2.val⁻¹)) := by
            rw [mul_assoc, mul_comm y.2.val⁻¹]
        _ = (frobTopHom E p f ell x.2).val *
              (x.2.val⁻¹ * ((frobTopHom E p f ell y.2).val * y.2.val⁻¹)) := by
          rw [mul_left_comm (frobTopHom E p f ell y.2).val]
        _ = ((frobTopHom E p f ell x.2).val * x.2.val⁻¹) *
              ((frobTopHom E p f ell y.2).val * y.2.val⁻¹) := by rw [← mul_assoc]

private theorem embTruncRingHom_injectiveG {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_FE : F →+* E) (m : ℕ) : Function.Injective (embTruncRingHom ι_FE m) := by
  intro a b hab
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h0 : truncMk E m ((P - Q).map ι_FE) = 0 := by
    rw [Polynomial.map_sub, map_sub]
    exact sub_eq_zero.mpr hab
  have hdvdE : ((X : F[X]) ^ (m + 1)).map ι_FE ∣ (P - Q).map ι_FE := by
    rw [Polynomial.map_pow, Polynomial.map_X]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hdvdF : (X : F[X]) ^ (m + 1) ∣ P - Q := dvd_of_map_dvd_wildG ι_FE _ _ hdvdE
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvdF))

def embSplitGroupG {K F E : Type*} [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_F : K →+* F) (ι_FE : F →+* E) (M : Poly K) (ell : ℕ) :
    SplitBoxGroupG K F ι_F M ell →* SplitBoxGroupEG K F E ι_F M ell where
  toFun g :=
    (fun γ => Units.map (embTruncRingHom ι_FE (splitRootTruncG ι_F M γ)).toMonoidHom (g.1 γ),
     ⟨Units.map (embTruncRingHom ι_FE ell).toMonoidHom g.2.val, by
       show Units.map (constant E ell).toMonoidHom _ = 1
       apply Units.ext
       obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective g.2.val.val
       have hP0 : P.coeff 0 = 1 := by
         have h1 : constant F ell (truncMk F ell P) = 1 := by
           rw [hP]; exact congrArg Units.val g.2.property
         rwa [constant_mk] at h1
       change constant E ell (embTruncRingHom ι_FE ell g.2.val.val) = 1
       rw [← hP]
       change constant E ell (truncMk E ell (P.map ι_FE)) = 1
       rw [constant_mk, Polynomial.coeff_map, hP0, map_one]⟩)
  map_one' := Prod.ext (funext fun _ => map_one _) (Subtype.ext (map_one _))
  map_mul' x y := Prod.ext (funext fun _ => map_mul _ _ _) (Subtype.ext (map_mul _ _ _))

private theorem embSplitGroupG_injective {K F E : Type*} [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_F : K →+* F) (ι_FE : F →+* E) (M : Poly K) (ell : ℕ) :
    Function.Injective (embSplitGroupG ι_F ι_FE M ell) := by
  intro x y hab
  apply Prod.ext
  · funext γ
    apply Units.ext
    have hγ := congrArg (fun g : SplitBoxGroupEG K F E ι_F M ell => (g.1 γ).val) hab
    exact embTruncRingHom_injectiveG ι_FE _ hγ
  · apply Subtype.ext; apply Units.ext
    have ht := congrArg (fun g : SplitBoxGroupEG K F E ι_F M ell => (g.2.val : Truncated E ell)) hab
    exact embTruncRingHom_injectiveG ι_FE ell ht

private theorem trunc_fixed_iff_mem_rangeG {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p]
    (ι_FE : F →+* E) (hq : Fintype.card F = p ^ f) (m : ℕ) (u : (Truncated E m)ˣ) :
    frobTruncUnitsHom E p f m u = u ↔
      ∃ v : (Truncated F m)ˣ, Units.map (embTruncRingHom ι_FE m).toMonoidHom v = u := by
  constructor
  · intro hfix
    obtain ⟨P₀, hP₀⟩ := Ideal.Quotient.mk_surjective u.val
    let P : E[X] := ∑ k ∈ Finset.range (m + 1), C (P₀.coeff k) * X ^ k
    have hP_coeff : ∀ k < m + 1, P.coeff k = P₀.coeff k := fun k hk => by
      dsimp only [P]
      rw [finsetSum_coeff]
      have hterm : ∀ j : ℕ, (C (P₀.coeff j) * X ^ j).coeff k = if j = k then P₀.coeff j else 0 :=
        fun j => by
          rw [coeff_C_mul, coeff_X_pow]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk, Ne.symm hjk]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      change (∑ j ∈ Finset.range (m + 1), if j = k then P₀.coeff j else 0) = P₀.coeff k
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
    have hP_mk : truncMk E m P = u.val := by
      rw [← hP₀]
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [coeff_sub, hP_coeff k hk, sub_self]
    have hfix_val : truncMk E m (P.map (frobPowHom E p f 1)) = truncMk E m P := by
      have h1 := congrArg Units.val hfix
      change frobTruncRingHom E p f m u.val = u.val at h1
      rw [← hP_mk] at h1
      exact h1
    have hdiv : (X : E[X]) ^ (m + 1) ∣ P.map (frobPowHom E p f 1) - P :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_sub, hfix_val, sub_self]))
    have hcmem : ∀ k < m + 1, P.coeff k ∈ Set.range ι_FE := fun k hk => by
      rw [range_ringHom_eq_fixed ι_FE, Set.mem_ofPred_eq, hq]
      have h0 := Polynomial.X_pow_dvd_iff.mp hdiv k hk
      rw [coeff_sub, Polynomial.coeff_map, frobPowHom_apply, pow_one, sub_eq_zero] at h0
      exact h0
    let Q : F[X] := ∑ k ∈ Finset.range (m + 1),
      if hk : k < m + 1 then C (Classical.choose (hcmem k hk)) * X ^ k else 0
    have hQ_map : Q.map ι_FE = P := by
      dsimp only [Q, P]
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < m + 1 := Finset.mem_range.mp hk
      rw [dite_eq_left hklt, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Classical.choose_spec (hcmem k hklt), hP_coeff k hklt]
    have hQ0_ne : Q.coeff 0 ≠ 0 := by
      intro h0
      have hP0_zero : P.coeff 0 = 0 := by
        rw [← hQ_map, Polynomial.coeff_map, h0, map_zero]
      exact (isUnit_truncMk_iff_ne m P).mp (by rw [hP_mk]; exact u.isUnit) hP0_zero
    have hQu : IsUnit (truncMk F m Q) := (isUnit_truncMk_iff_ne m Q).mpr hQ0_ne
    refine ⟨hQu.unit, Units.ext ?_⟩
    change embTruncRingHom ι_FE m (truncMk F m Q) = u.val
    change truncMk E m (Q.map ι_FE) = u.val
    rw [hQ_map, hP_mk]
  · rintro ⟨v, rfl⟩
    apply Units.ext
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective v.val
    change frobTruncRingHom E p f m (embTruncRingHom ι_FE m v.val) = embTruncRingHom ι_FE m v.val
    rw [← hQ]
    change truncMk E m ((Q.map ι_FE).map (frobPowHom E p f 1)) = truncMk E m (Q.map ι_FE)
    congr 1
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro c
    simp only [RingHom.comp_apply, frobPowHom_apply, pow_one, ← hq, ← map_pow, FiniteField.pow_card]

private theorem polyFrobNormF_frob_invarG {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_FE : F →+* E) (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r)
    (P : E[X]) :
    polyFrobNormF p f r ι_FE hq hcard (P.map (frobPowHom E p f 1)) =
      polyFrobNormF p f r ι_FE hq hcard P := by
  apply Polynomial.map_injective ι_FE ι_FE.injective
  rw [polyFrobNormF_map, polyFrobNormF_map]
  unfold polyFrobNorm
  have hcomp : ∀ i : ℕ, (P.map (frobPowHom E p f 1)).map (frobPowHom E p f i) =
      P.map (frobPowHom E p f (i + 1)) := fun i => by
    rw [Polynomial.map_map]
    congr 1; apply RingHom.ext; intro z
    rw [RingHom.comp_apply, frobPowHom_apply, frobPowHom_apply, frobPowHom_apply, pow_one,
      ← pow_mul z (p ^ f), ← pow_succ']
  rw [Finset.prod_congr rfl fun i _ => hcomp i]
  have hr_id : P.map (frobPowHom E p f r) = P.map (frobPowHom E p f 0) := by
    congr 1; apply RingHom.ext; intro z
    simp only [frobPowHom_apply, pow_zero, pow_one, ← hcard, FiniteField.pow_card]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have h1 := Finset.prod_range_succ' (fun i => P.map (frobPowHom E p f i)) r
    have h2 := Finset.prod_range_succ (fun i => P.map (frobPowHom E p f i)) r
    have h3 : (∏ i ∈ Finset.range r, P.map (frobPowHom E p f (i + 1))) *
          P.map (frobPowHom E p f 0) =
        (∏ i ∈ Finset.range r, P.map (frobPowHom E p f i)) *
          P.map (frobPowHom E p f r) := by rw [← h1, h2]
    rw [hr_id] at h3
    by_cases hP0 : P = 0
    · subst hP0
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr hrpos) (by simp),
        Finset.prod_eq_zero (Finset.mem_range.mpr hrpos) (by simp)]
    · have hP0_ne : P.map (frobPowHom E p f 0) ≠ 0 := by
        intro h0; apply hP0; ext n
        have hn := congrArg (fun g : E[X] => g.coeff n) h0
        rw [Polynomial.coeff_map, frobPowHom_apply, pow_zero, pow_one, coeff_zero] at hn
        exact hn
      exact mul_right_cancel₀ hP0_ne h3

theorem range_langGroupHomG_eq_ker_relNormHomG {K F E : Type*} [Field K] [Field F] [Fintype F]
    [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_F : K →+* F) (ι_FE : F →+* E)
    (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r) (hr : 0 < r)
    (M : Poly K) (ell : ℕ) :
    (langGroupHomG p f ι_F M ell).range =
      (relNormHomG p f r ι_F ι_FE hq hcard M ell).ker := by
  letI : ∀ γ : SplitRootsG ι_F M, Fintype (Truncated F (splitRootTruncG ι_F M γ))ˣ :=
    fun γ => truncUnitsFintype F (splitRootTruncG ι_F M γ)
  letI : ∀ γ : SplitRootsG ι_F M, Fintype (Truncated E (splitRootTruncG ι_F M γ))ˣ :=
    fun γ => truncUnitsFintype E (splitRootTruncG ι_F M γ)
  letI : Fintype (Top F ell) := topFintype F ell
  letI : Fintype (Top E ell) := topFintype E ell
  let N := relNormHomG p f r ι_F ι_FE hq hcard M ell
  let L := langGroupHomG (E := E) p f ι_F M ell
  let E_emb := embSplitGroupG ι_F ι_FE M ell
  have hle : L.range ≤ N.ker := by
    rintro _ ⟨Y, rfl⟩
    rw [MonoidHom.mem_ker]
    change N (frobGroupEndoG p f ι_F M ell Y * Y⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
    apply Prod.ext
    · funext γ
      apply Units.ext
      change ((truncNormHom p f r ι_FE hq hcard (splitRootTruncG ι_F M γ)
          (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (Y.1 γ)) :
          (Truncated F (splitRootTruncG ι_F M γ))ˣ) : Truncated F (splitRootTruncG ι_F M γ)) =
        ((truncNormHom p f r ι_FE hq hcard (splitRootTruncG ι_F M γ) (Y.1 γ) :
          (Truncated F (splitRootTruncG ι_F M γ))ˣ) : Truncated F (splitRootTruncG ι_F M γ))
      obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (Y.1 γ).val
      have hPfrob : truncMk E (splitRootTruncG ι_F M γ) (P.map (frobPowHom E p f 1)) =
          (frobTruncUnitsHom E p f (splitRootTruncG ι_F M γ) (Y.1 γ)).val := by
        change _ = frobTruncRingHom E p f _ (Y.1 γ).val
        rw [← hP]; rfl
      rw [truncNormHom_mk p f r ι_FE hq hcard _ (P.map (frobPowHom E p f 1)) _ hPfrob,
        truncNormHom_mk p f r ι_FE hq hcard _ P (Y.1 γ) hP,
        polyFrobNormF_frob_invarG p f r ι_FE hq hcard P]
    · apply Subtype.ext; apply Units.ext
      change ((topNormHom p f r ι_FE hq hcard ell (frobTopHom E p f ell Y.2)).val : Truncated F ell) =
        ((topNormHom p f r ι_FE hq hcard ell Y.2).val : Truncated F ell)
      obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective Y.2.val.val
      have hPfrob : truncMk E ell (P.map (frobPowHom E p f 1)) = (frobTopHom E p f ell Y.2).val.val := by
        change _ = frobTruncRingHom E p f ell Y.2.val.val
        rw [← hP]; rfl
      rw [topNormHom_mk p f r ι_FE hq hcard ell (P.map (frobPowHom E p f 1)) _ hPfrob,
        topNormHom_mk p f r ι_FE hq hcard ell P Y.2 hP,
        polyFrobNormF_frob_invarG p f r ι_FE hq hcard P]
  have hkerL : L.ker = E_emb.range := by
    ext Y
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
    change frobGroupEndoG p f ι_F M ell Y * Y⁻¹ = 1 ↔ ∃ v, E_emb v = Y
    rw [mul_inv_eq_one]
    constructor
    · intro hfix
      have h1 : ∀ γ : SplitRootsG ι_F M,
          ∃ v : (Truncated F (splitRootTruncG ι_F M γ))ˣ,
            Units.map (embTruncRingHom ι_FE (splitRootTruncG ι_F M γ)).toMonoidHom v = Y.1 γ :=
        fun γ => (trunc_fixed_iff_mem_rangeG p f ι_FE hq _ (Y.1 γ)).mp
          (congrArg (fun g : SplitBoxGroupEG K F E ι_F M ell => g.1 γ) hfix)
      have h2_unit : ∃ v : (Truncated F ell)ˣ,
          Units.map (embTruncRingHom ι_FE ell).toMonoidHom v = Y.2.val :=
        (trunc_fixed_iff_mem_rangeG p f ι_FE hq ell Y.2.val).mp
          (congrArg (fun g : SplitBoxGroupEG K F E ι_F M ell => g.2.val) hfix)
      obtain ⟨vTop, hvTop⟩ := h2_unit
      have hvTop_one : vTop ∈ TopGroup F ell := by
        show Units.map (constant F ell).toMonoidHom vTop = 1
        apply Units.ext
        obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective vTop.val
        change constant F ell vTop.val = 1
        rw [← hQ, constant_mk]
        apply ι_FE.injective
        rw [← Polynomial.coeff_map, map_one]
        have hY2 : constant E ell Y.2.val.val = 1 := congrArg Units.val Y.2.property
        have hY2' : truncMk E ell (Q.map ι_FE) = Y.2.val.val := by
          have := congrArg Units.val hvTop
          change embTruncRingHom ι_FE ell vTop.val = Y.2.val.val at this
          rw [← hQ] at this; exact this
        rw [← hY2', constant_mk] at hY2
        exact hY2
      refine ⟨(fun γ => Classical.choose (h1 γ), ⟨vTop, hvTop_one⟩), Prod.ext ?_ (Subtype.ext hvTop)⟩
      funext γ
      exact Classical.choose_spec (h1 γ)
    · rintro ⟨v, rfl⟩
      apply Prod.ext
      · funext γ
        exact (trunc_fixed_iff_mem_rangeG p f ι_FE hq _ _).mpr ⟨v.1 γ, rfl⟩
      · apply Subtype.ext
        exact (trunc_fixed_iff_mem_rangeG p f ι_FE hq ell _).mpr ⟨v.2.val, rfl⟩
  have hcard_E_L : Nat.card (SplitBoxGroupEG K F E ι_F M ell) = Nat.card L.range * Nat.card L.ker :=
    natCard_eq_range_mul_kerG L
  have hcard_E_N : Nat.card (SplitBoxGroupEG K F E ι_F M ell) = Nat.card N.range * Nat.card N.ker :=
    natCard_eq_range_mul_kerG N
  have hcard_Lker : Nat.card L.ker = Nat.card (SplitBoxGroupG K F ι_F M ell) :=
    Nat.card_congr
      (Equiv.ofBijective (fun v : SplitBoxGroupG K F ι_F M ell =>
          (⟨E_emb v, (SetLike.ext_iff.mp hkerL (E_emb v)).mpr ⟨v, rfl⟩⟩ : L.ker))
        ⟨fun a b h => embSplitGroupG_injective ι_F ι_FE M ell (congrArg Subtype.val h),
         fun ⟨y, hy⟩ => by
           obtain ⟨v, hv⟩ := (SetLike.ext_iff.mp hkerL y).mp hy
           exact ⟨v, Subtype.ext hv⟩⟩).symm
  have hcard_Nrange : Nat.card N.range = Nat.card (SplitBoxGroupG K F ι_F M ell) := by
    have hsurj := relNormHomG_surjective p f r ι_F ι_FE hq hcard hr M ell
    exact Nat.card_congr
      (Equiv.ofBijective (fun y : N.range => y.val)
        ⟨fun a b h => Subtype.ext h, fun z => let ⟨x, hx⟩ := hsurj z; ⟨⟨z, x, hx⟩, rfl⟩⟩)
  have hH_pos : 0 < Nat.card (SplitBoxGroupG K F ι_F M ell) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_eq : Nat.card L.range = Nat.card N.ker := by
    rw [hcard_Lker] at hcard_E_L
    rw [hcard_Nrange] at hcard_E_N
    exact Nat.eq_of_mul_eq_mul_right hH_pos (by linarith)
  exact subgroup_eq_of_le_of_natCard_eqG hle hcard_eq

theorem card_lang_fibre_eqG {K F E : Type*} [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f r : ℕ) [Fact p.Prime] [CharP E p]
    (ι_F : K →+* F) (ι_FE : F →+* E)
    (hq : Fintype.card F = p ^ f) (hcard : Fintype.card E = (p ^ f) ^ r) (hr : 0 < r)
    (M : Poly K) (ell : ℕ)
    [Fintype (SplitBoxGroupG K F ι_F M ell)] [Fintype (SplitBoxGroupEG K F E ι_F M ell)]
    (h : SplitBoxGroupG K F ι_F M ell) (c_h : SplitBoxGroupEG K F E ι_F M ell)
    (hc_h : relNormHomG p f r ι_F ι_FE hq hcard M ell c_h = h)
    (B : SplitBoxGroupEG K F E ι_F M ell) :
    ((Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell)).filter
      (fun Y => langGroupHomG p f ι_F M ell Y = B * c_h⁻¹)).card =
      if relNormHomG p f r ι_F ι_FE hq hcard M ell B = h
      then Fintype.card (SplitBoxGroupG K F ι_F M ell) else 0 := by
  let N := relNormHomG p f r ι_F ι_FE hq hcard M ell
  let L := langGroupHomG (E := E) p f ι_F M ell
  let E_emb := embSplitGroupG ι_F ι_FE M ell
  have hrange := range_langGroupHomG_eq_ker_relNormHomG p f r ι_F ι_FE hq hcard hr M ell
  by_cases hBh : N B = h
  · rw [ite_eq_left hBh]
    have hmem_ker : B * c_h⁻¹ ∈ N.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hBh, hc_h, mul_inv_cancel]
    have hmem_range : B * c_h⁻¹ ∈ L.range := by rwa [hrange]
    obtain ⟨Y₀, hY₀⟩ := hmem_range
    have hker_eq : ∀ Y : SplitBoxGroupEG K F E ι_F M ell,
        L Y = B * c_h⁻¹ ↔ ∃ v : SplitBoxGroupG K F ι_F M ell, Y = Y₀ * E_emb v := by
      intro Y
      rw [← hY₀]
      constructor
      · intro hLY
        have hker : Y * Y₀⁻¹ ∈ L.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hLY, mul_inv_cancel]
        have hfix : frobGroupEndoG p f ι_F M ell (Y * Y₀⁻¹) = Y * Y₀⁻¹ :=
          mul_inv_eq_one.mp hker
        have h1 : ∀ γ : SplitRootsG ι_F M,
            ∃ v : (Truncated F (splitRootTruncG ι_F M γ))ˣ,
              Units.map (embTruncRingHom ι_FE (splitRootTruncG ι_F M γ)).toMonoidHom v =
                (Y * Y₀⁻¹).1 γ :=
          fun γ => (trunc_fixed_iff_mem_rangeG p f ι_FE hq _ ((Y * Y₀⁻¹).1 γ)).mp
            (congrArg (fun g : SplitBoxGroupEG K F E ι_F M ell => g.1 γ) hfix)
        obtain ⟨vTop, hvTop⟩ :=
          (trunc_fixed_iff_mem_rangeG p f ι_FE hq ell (Y * Y₀⁻¹).2.val).mp
            (congrArg (fun g : SplitBoxGroupEG K F E ι_F M ell => g.2.val) hfix)
        have hvTop_one : vTop ∈ TopGroup F ell := by
          show Units.map (constant F ell).toMonoidHom vTop = 1
          apply Units.ext
          obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective vTop.val
          change constant F ell vTop.val = 1
          rw [← hQ, constant_mk]
          apply ι_FE.injective
          rw [← Polynomial.coeff_map, map_one]
          have hY2 : constant E ell (Y * Y₀⁻¹).2.val.val = 1 :=
            congrArg Units.val (Y * Y₀⁻¹).2.property
          have hY2' : truncMk E ell (Q.map ι_FE) = (Y * Y₀⁻¹).2.val.val := by
            have := congrArg Units.val hvTop
            change embTruncRingHom ι_FE ell vTop.val = (Y * Y₀⁻¹).2.val.val at this
            rw [← hQ] at this; exact this
          rw [← hY2', constant_mk] at hY2
          exact hY2
        let v : SplitBoxGroupG K F ι_F M ell := (fun γ => Classical.choose (h1 γ), ⟨vTop, hvTop_one⟩)
        have hv : E_emb v = Y * Y₀⁻¹ := Prod.ext (funext fun γ => Classical.choose_spec (h1 γ))
          (Subtype.ext hvTop)
        refine ⟨v, ?_⟩
        rw [hv]
        apply Prod.ext
        · funext γ
          change Y.1 γ = Y₀.1 γ * (Y.1 γ * (Y₀.1 γ)⁻¹)
          rw [mul_comm (Y.1 γ), mul_inv_cancel_left]
        · apply Subtype.ext
          change Y.2.val = Y₀.2.val * (Y.2.val * (Y₀.2.val)⁻¹)
          rw [mul_comm Y.2.val, mul_inv_cancel_left]
      · rintro ⟨v, rfl⟩
        rw [map_mul]
        have hEv_ker : L (E_emb v) = 1 := by
          change frobGroupEndoG p f ι_F M ell (E_emb v) * (E_emb v)⁻¹ = 1
          rw [mul_inv_eq_one]
          apply Prod.ext
          · funext γ
            exact (trunc_fixed_iff_mem_rangeG p f ι_FE hq _ _).mpr ⟨v.1 γ, rfl⟩
          · apply Subtype.ext
            exact (trunc_fixed_iff_mem_rangeG p f ι_FE hq ell _).mpr ⟨v.2.val, rfl⟩
        rw [hEv_ker, mul_one]
    have hset : (Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell)).filter
        (fun Y => L Y = B * c_h⁻¹) =
        (Finset.univ : Finset (SplitBoxGroupG K F ι_F M ell)).image (fun v => Y₀ * E_emb v) := by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hLY
        obtain ⟨v, rfl⟩ := (hker_eq Y).mp hLY
        exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact (hker_eq _).mpr ⟨v, rfl⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b hab =>
      embSplitGroupG_injective ι_F ι_FE M ell (mul_left_cancel hab)), Finset.card_univ]
  · rw [ite_eq_right hBh, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Y _ hLY
    have hmem_range : B * c_h⁻¹ ∈ L.range := ⟨Y, hLY⟩
    have hmem_ker : B * c_h⁻¹ ∈ N.ker := by rwa [← hrange]
    rw [MonoidHom.mem_ker, map_mul, map_inv, hc_h, mul_inv_eq_one] at hmem_ker
    exact hBh hmem_ker

/-! ### 3. Generalized norm transitivity, `localTupleG`, and `FullBoxMomentsGeneral` assembly -/

private theorem map_normLinear_eq_frobenius_prodG {K E : Type*}
    [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (p a : ℕ) [Fact p.Prime] [CharP E p]
    (hqK : Fintype.card K = p ^ a)
    (n : ℕ) (hE_finrank : Module.finrank K E = n)
    (hE_card : Fintype.card E = (p ^ a) ^ n) (x : E) :
    (ArithmeticEuler.normLinear (K := K) x).map (algebraMap K E) =
      ∏ i ∈ Finset.range n, (X - C (x ^ ((p ^ a) ^ i))) := by
  let ι_E : K →+* E := algebraMap K E
  let q := p ^ a
  let Q : Poly K := polyFrobNormF p a n ι_E hqK hE_card (X - C x)
  have hQ_map : Q.map ι_E = ∏ i ∈ Finset.range n, (X - C (x ^ (q ^ i))) := by
    dsimp only [Q]
    rw [polyFrobNormF_map]
    unfold polyFrobNorm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, frobPowHom_apply]
  have hQ_mon : Q.Monic := polyFrobNormF_monic p a n ι_E hqK hE_card (monic_X_sub_C x)
  have hQ_deg : Q.natDegree = n := by
    rw [← hQ_mon.natDegree_map ι_E, hQ_map]
    have hdeg_s : ∀ s : Finset ℕ, (∏ i ∈ s, (X - C (x ^ (q ^ i)))).natDegree = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb ih =>
          rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb]
          have hmt : (∏ i ∈ t, (X - C (x ^ (q ^ i)))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
          rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmt.ne_zero,
            Polynomial.natDegree_X_sub_C, ih, add_comm]
    rw [hdeg_s (Finset.range n), Finset.card_range]
  let P : Poly K := minpoly K x
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hP_mon : P.Monic := minpoly.monic hx_int
  have hP_irr : Irreducible P := minpoly.irreducible hx_int
  have hP_deg_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    exact hP_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hP_mon hd0]; exact isUnit_one)
  have hmap_frob : ∀ (R : Poly K) (k : ℕ),
      (R.map ι_E).map (frobPowHom E p a k) = R.map ι_E := fun R k => by
    rw [Polynomial.map_map]
    congr 1; apply RingHom.ext; intro c
    rw [RingHom.comp_apply, frobPowHom_apply, ← map_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_mul, ih, ← hqK, FiniteField.pow_card c]
  have hall_eq : ∀ R ∈ normalizedFactors Q, R = P := by
    intro R hR
    have hR_mem := (Polynomial.mem_normalizedFactors_iff hQ_mon.ne_zero).mp hR
    have hR_mon : R.Monic := hR_mem.2.1
    have hR_dvd : R ∣ Q := hR_mem.2.2
    have hR_irr : Irreducible R := irreducible_of_normalized_factor R hR
    have hR_deg_pos : 0 < R.natDegree := by
      by_contra h0
      have hd0 : R.natDegree = 0 := by omega
      exact hR_irr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hR_mon hd0]; exact isUnit_one)
    have hR_root : ∃ i ∈ Finset.range n, (R.map ι_E).eval (x ^ (q ^ i)) = 0 := by
      by_contra hno
      have hcop : ∀ i ∈ Finset.range n, IsCoprime (X - C (x ^ (q ^ i))) (R.map ι_E) := by
        intro i hi
        have hne : (R.map ι_E).eval (x ^ (q ^ i)) ≠ 0 := fun hz => hno ⟨i, hi, hz⟩
        have hdiv : (X - C (x ^ (q ^ i))) ∣ (R.map ι_E - C ((R.map ι_E).eval (x ^ (q ^ i)))) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_C, sub_self]
        obtain ⟨G, hG⟩ := hdiv
        refine ⟨-C ((R.map ι_E).eval (x ^ (q ^ i)))⁻¹ * G,
          C ((R.map ι_E).eval (x ^ (q ^ i)))⁻¹, ?_⟩
        have h1 : C ((R.map ι_E).eval (x ^ (q ^ i)))⁻¹ *
            (R.map ι_E - (X - C (x ^ (q ^ i))) * G) = 1 := by
          have hsub : R.map ι_E - (X - C (x ^ (q ^ i))) * G =
              C ((R.map ι_E).eval (x ^ (q ^ i))) := by linear_combination hG
          rw [hsub, ← map_mul, inv_mul_cancel₀ hne, map_one]
        linear_combination h1
      have hcop_prod : IsCoprime (Q.map ι_E) (R.map ι_E) := by
        rw [hQ_map]
        exact IsCoprime.prod_left hcop
      obtain ⟨U, V, hUV⟩ := hcop_prod
      obtain ⟨W, hW⟩ := Polynomial.map_dvd ι_E hR_dvd
      have hinv : R.map ι_E * (U * W + V) = 1 := by linear_combination hUV - U * hW
      have hdeg0 : (R.map ι_E).natDegree = 0 := by
        have hmul_ne : U * W + V ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hinv; exact zero_ne_one hinv
        have hd := congrArg Polynomial.natDegree hinv
        rw [Polynomial.natDegree_mul (hR_mon.map ι_E).ne_zero hmul_ne, Polynomial.natDegree_one] at hd
        omega
      rw [hR_mon.natDegree_map ι_E] at hdeg0
      omega
    obtain ⟨i, hi, hev⟩ := hR_root
    have hilt : i < n := Finset.mem_range.mp hi
    have hR_aeval : Polynomial.aeval x R = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      have h1 := Polynomial.eval_map_apply (f := frobPowHom E p a (n - i)) (p := R.map ι_E) (x := x ^ (q ^ i))
      rw [hmap_frob R (n - i), hev, map_zero, frobPowHom_apply, ← pow_mul, ← pow_add,
        Nat.add_sub_of_le hilt.le] at h1
      have hxn : x ^ (q ^ n) = x := by
        have hxcard := FiniteField.pow_card x
        rw [hE_card] at hxcard
        exact hxcard
      rw [hxn] at h1
      exact h1
    obtain ⟨U, hU⟩ := minpoly.dvd K x hR_aeval
    rcases hR_irr.isUnit_or_isUnit hU with hP_u | hU_u
    · exact absurd hP_u hP_irr.not_isUnit
    · obtain ⟨V, hUV⟩ := hU_u.exists_right_inv
      have hU_ne : U ≠ 0 := fun h0 => by rw [h0, zero_mul] at hUV; exact zero_ne_one hUV
      have hV_ne : V ≠ 0 := fun h0 => by rw [h0, mul_zero] at hUV; exact zero_ne_one hUV
      have hU_deg : U.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hUV
        rw [Polynomial.natDegree_mul hU_ne hV_ne, Polynomial.natDegree_one] at hd
        omega
      have hU_mon : U.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hU
        rw [hR_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      rw [hU, Polynomial.eq_one_of_monic_natDegree_zero hU_mon hU_deg, mul_one]
  have hQ_prod : (normalizedFactors Q).prod = Q := by
    simpa [hQ_mon.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors Q
  have hQ_pow : Q = P ^ (normalizedFactors Q).card := by
    have hrep : normalizedFactors Q = Multiset.replicate (normalizedFactors Q).card P :=
      Multiset.eq_replicate.mpr ⟨rfl, hall_eq⟩
    calc
      Q = (normalizedFactors Q).prod := hQ_prod.symm
      _ = (Multiset.replicate (normalizedFactors Q).card P).prod := congrArg Multiset.prod hrep
      _ = P ^ (normalizedFactors Q).card := Multiset.prod_replicate _ _
  have hpow_deg : ∀ k : ℕ, (P ^ k).natDegree = k * P.natDegree := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Polynomial.natDegree_mul (hP_mon.pow k).ne_zero hP_mon.ne_zero, ih]
        ring
  have hcard_eq : (normalizedFactors Q).card = n / P.natDegree := by
    have hd : n = (normalizedFactors Q).card * P.natDegree := by
      calc
        n = Q.natDegree := hQ_deg.symm
        _ = (P ^ (normalizedFactors Q).card).natDegree := congrArg Polynomial.natDegree hQ_pow
        _ = (normalizedFactors Q).card * P.natDegree := hpow_deg _
    rw [hd, Nat.mul_div_cancel _ hP_deg_pos]
  have hQ_nl : ArithmeticEuler.normLinear (K := K) x = Q := by
    unfold ArithmeticEuler.normLinear
    rw [hE_finrank]
    change P ^ (n / P.natDegree) = Q
    rw [← hcard_eq, ← hQ_pow]
  rw [hQ_nl, hQ_map]

/-- Generalized exact norm transitivity:
`ArithmeticEuler.normLinear (K := K) x = polyFrobNormF_{F/K} (polyFrobNormF_{E/F} (X - C x))`. -/
theorem normLinear_eq_polyFrobNormF_relNormG {K F E : Type*}
    [Field K] [Fintype K] [Field F] [Fintype F] [Field E] [Fintype E] [Algebra K E]
    (p a s r : ℕ) [Fact p.Prime] [CharP F p] [CharP E p]
    (hs : 0 < s) (hr : 0 < r)
    (ι_F : K →+* F) (ι_FE : F →+* E) (hcomp : ι_FE.comp ι_F = algebraMap K E)
    (hqK : Fintype.card K = p ^ a)
    (hcardF : Fintype.card F = (p ^ a) ^ s)
    (hcardF' : Fintype.card F = p ^ (a * s))
    (hcardE : Fintype.card E = (p ^ (a * s)) ^ r)
    (hE_finrank : Module.finrank K E = s * r)
    (x : E) :
    ArithmeticEuler.normLinear (K := K) x =
      polyFrobNormF p a s ι_F hqK hcardF
        (polyFrobNormF p (a * s) r ι_FE hcardF' hcardE (X - C x)) := by
  let ι_E : K →+* E := algebraMap K E
  let q := p ^ a
  apply Polynomial.map_injective ι_E ι_E.injective
  have hcardE_q : Fintype.card E = (p ^ a) ^ (s * r) := by
    rw [hcardE, pow_mul p a s, ← pow_mul (p ^ a) s r]
  rw [map_normLinear_eq_frobenius_prodG p a hqK (s * r) hE_finrank hcardE_q x]
  dsimp only [ι_E]
  rw [← hcomp, ← Polynomial.map_map, polyFrobNormF_map]
  unfold polyFrobNorm
  rw [Polynomial.map_prod]
  have hcomm : ∀ b : ℕ,
      ((polyFrobNormF p (a * s) r ι_FE hcardF' hcardE (X - C x)).map (frobPowHom F p a b)).map ι_FE =
        ((polyFrobNormF p (a * s) r ι_FE hcardF' hcardE (X - C x)).map ι_FE).map (frobPowHom E p a b) :=
    fun b => by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; apply RingHom.ext; intro z
      simp only [RingHom.comp_apply, frobPowHom_apply, map_pow]
  rw [Finset.prod_congr rfl fun b _ => hcomm b]
  simp_rw [polyFrobNormF_map]
  unfold polyFrobNorm
  have hinner : ∀ b : ℕ,
      (∏ j ∈ Finset.range r, (X - C x).map (frobPowHom E p (a * s) j)).map (frobPowHom E p a b) =
        ∏ j ∈ Finset.range r, (X - C (x ^ (q ^ (b + s * j)))) := fun b => by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      frobPowHom_apply, frobPowHom_apply, ← pow_mul x]
    have hexp : (p ^ (a * s)) ^ j * (p ^ a) ^ b = q ^ (b + s * j) := by
      dsimp only [q]
      rw [pow_mul p a s, ← pow_mul (p ^ a) s j, ← pow_add (p ^ a), Nat.add_comm (s * j) b]
    rw [hexp]
  rw [Finset.prod_congr rfl fun b _ => hinner b]
  rw [← Fin.prod_univ_eq_prod_range
    (fun b : ℕ => ∏ j ∈ Finset.range r, (X - C (x ^ (q ^ (b + s * j))))) s]
  have hinner_fin : ∀ b : Fin s,
      (∏ j ∈ Finset.range r, (X - C (x ^ (q ^ (b.val + s * j))))) =
        ∏ j : Fin r, (X - C (x ^ (q ^ (b.val + s * j.val)))) := fun b =>
    (Fin.prod_univ_eq_prod_range (fun j : ℕ => (X - C (x ^ (q ^ (b.val + s * j))))) r).symm
  rw [Finset.prod_congr rfl fun b _ => hinner_fin b,
    ← Fintype.prod_prod_type (f := fun bj : Fin s × Fin r => (X - C (x ^ (q ^ (bj.1.val + s * bj.2.val)))))]
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => (X - C (x ^ (q ^ i)))) (s * r)]
  let eIdx : Fin s × Fin r ≃ Fin (s * r) :=
    { toFun := fun bj => ⟨bj.1.val + s * bj.2.val, by
        have h1 := bj.1.isLt
        have h2 := bj.2.isLt
        have h3 : s * bj.2.val + s ≤ s * r := by
          rw [← mul_add_one]; exact Nat.mul_le_mul_left s h2
        omega⟩
      invFun := fun k =>
        ⟨⟨k.val % s, Nat.mod_lt k.val hs⟩,
         ⟨k.val / s, by
           have hk := k.isLt
           exact (Nat.div_lt_iff_lt_mul hs).mpr (Nat.lt_of_lt_of_eq hk (mul_comm s r))⟩⟩
      left_inv := fun ⟨b, j⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (b.val + s * j.val) % s = b.val
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        · change (b.val + s * j.val) / s = j.val
          rw [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt b.isLt, zero_add]
      right_inv := fun k => Fin.ext (by
        change k.val % s + s * (k.val / s) = k.val
        rw [Nat.add_comm]; exact Nat.div_add_mod k.val s) }
  exact (Fintype.prod_equiv eIdx _ _ (fun _ => rfl)).symm

def localTupleG {K F E : Type*} [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_F : K →+* F) (ι_FE : F →+* E) (M : Poly K) (ell : ℕ) (x : E) :
    SplitBoxGroupEG K F E ι_F M ell :=
  (fun γ =>
    if hx : x ≠ ι_FE γ.val then
      ((isUnit_truncMk_iff_ne (splitRootTruncG ι_F M γ) (X + C (ι_FE γ.val - x))).mpr (by
        rw [coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
        exact sub_ne_zero.mpr hx.symm)).unit
    else 1,
   topClass E ell (X - C x) (monic_X_sub_C x))

def splitBoxGroupGFintype (K F : Type*) [Field K] [Field F] [Fintype F]
    (ι_F : K →+* F) (M : Poly K) (ell : ℕ) :
    Fintype (SplitBoxGroupG K F ι_F M ell) :=
  letI : ∀ γ : SplitRootsG ι_F M, Fintype (Truncated F (splitRootTruncG ι_F M γ))ˣ :=
    fun γ => truncUnitsFintype F (splitRootTruncG ι_F M γ)
  letI : Fintype (Top F ell) := topFintype F ell
  inferInstance

def splitBoxGroupEGFintype (K F E : Type*) [Field K] [Field F] [Fintype F] [Field E] [Fintype E]
    (ι_F : K →+* F) (M : Poly K) (ell : ℕ) :
    Fintype (SplitBoxGroupEG K F E ι_F M ell) :=
  letI : ∀ γ : SplitRootsG ι_F M, Fintype (Truncated E (splitRootTruncG ι_F M γ))ˣ :=
    fun γ => truncUnitsFintype E (splitRootTruncG ι_F M γ)
  letI : Fintype (Top E ell) := topFintype E ell
  inferInstance

/-- Helper: every finite field `K` has `Fintype.card K = p ^ a` with `p.Prime`, `0 < a`, `CharP K p`. -/
theorem exists_prime_pow_card_general (K : Type*) [Field K] [Fintype K] :
    ∃ (p a : ℕ), p.Prime ∧ 0 < a ∧ CharP K p ∧ Fintype.card K = p ^ a := by
  have hne : ringChar K ≠ 0 := by
    intro h0
    haveI : CharP K 0 := h0 ▸ ringChar.charP K
    haveI : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  haveI : NeZero (ringChar K) := ⟨hne⟩
  haveI : Fact (ringChar K).Prime := CharP.char_is_prime_of_pos K (ringChar K)
  have hp : (ringChar K).Prime := Fact.out
  obtain ⟨n, _, hcard⟩ := FiniteField.card K (ringChar K)
  exact ⟨ringChar K, n.val, hp, n.pos, ringChar.charP K, hcard⟩

/-- Helper: ring embedding `K →+* GaloisField p (a * m)` whenever `Fintype.card K = p ^ a`. -/
theorem exists_ringHom_galoisField (K : Type) [Field K] [Fintype K]
    (p a : ℕ) [Fact p.Prime] [CharP K p] (ha : 0 < a) (hqK : Fintype.card K = p ^ a)
    (m : ℕ) (hm : 0 < m) :
    Nonempty (K →+* GaloisField p (a * m)) := by
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  have hK_finrank : Module.finrank (ZMod p) K = a := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hqK] at hcard
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard).symm
  have hF_finrank : Module.finrank (ZMod p) (GaloisField p (a * m)) = a * m :=
    GaloisField.finrank p (Nat.mul_pos ha hm).ne'
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
    (K := K) (L := GaloisField p (a * m)) (by rw [hK_finrank, hF_finrank]; exact dvd_mul_right a m)
  exact ⟨f.toRingHom⟩

/-- **Generalized Split-CRT + Lang-Torsor Dictionary Theorem (`wild_split_crt_dictionaryG`)**
for an arbitrary finite field `K` of cardinality `p ^ a`. -/
theorem wild_split_crt_dictionaryG
    (K : Type) [Field K] [Fintype K] (p a : ℕ) [Fact p.Prime] [CharP K p]
    (ha : 0 < a) (hqK : Fintype.card K = p ^ a)
    (M : Poly K) (hM : M.Monic) (ell : ℕ)
    (χ : FullBoxChar K M ell) (hχ : χ ≠ 1)
    [Fintype (GaloisField p (a * splitStrideG M))]
    (ι_F : K →+* GaloisField p (a * splitStrideG M)) :
    let s := splitStrideG M
    let F := GaloisField p (a * s)
    ∃ (weight : SplitBoxGroupG K F ι_F M ell → ℂ),
      0 < s ∧ Even s ∧
      0 < @Fintype.card (SplitBoxGroupG K F ι_F M ell) (splitBoxGroupGFintype K F ι_F M ell) ∧
      (@Finset.univ (SplitBoxGroupG K F ι_F M ell) (splitBoxGroupGFintype K F ι_F M ell)).sum weight = 0 ∧
      (∀ h, ‖weight h‖ ≤ 1) ∧
      ∀ (r : ℕ) (hr : 0 < r)
        [Fintype (GaloisField p (a * s * r))] [CharP (GaloisField p (a * s * r)) p],
        let E := GaloisField p (a * s * r)
        ∃ (ι_FE : F →+* E),
          letI : Algebra K E := (ι_FE.comp ι_F).toAlgebra
          ∃ (label : E → SplitBoxGroupG K F ι_F M ell),
            let bad : Finset E := (M.map ι_F).roots.toFinset.image ι_FE
            Module.finrank K E = s * r ∧
            bad.card ≤ M.natDegree ∧
            (∀ x ∈ bad, fullBoxValue K χ (ArithmeticEuler.normLinear (K := K) x) = 0) ∧
            (∀ x ∉ bad, fullBoxValue K χ (ArithmeticEuler.normLinear (K := K) x) =
              weight (label x)) ∧
            (∀ h : SplitBoxGroupG K F ι_F M ell,
              ∃ c_h : SplitBoxGroupEG K F E ι_F M ell,
                @Fintype.card (SplitBoxGroupG K F ι_F M ell) (splitBoxGroupGFintype K F ι_F M ell) *
                  ((Finset.univ \ bad).filter (fun x => label x = h)).card =
                  (((Finset.univ \ bad) ×ˢ
                      (@Finset.univ (SplitBoxGroupEG K F E ι_F M ell)
                        (splitBoxGroupEGFintype K F E ι_F M ell))).filter
                    (fun g => langGroupHomG p (a * s) ι_F M ell g.2 =
                      localTupleG ι_F ι_FE M ell g.1 * c_h⁻¹)).card) := by
  intro s F
  have hs : 0 < s := splitStrideG_pos M
  have hs_even : Even s := splitStrideG_even M
  have has_pos : 0 < a * s := Nat.mul_pos ha hs
  haveI : CharP F p := charP_of_zmod_algG p F
  have hcardF' : Fintype.card F = p ^ (a * s) := galoisField_card_eq_wildG p (a * s) has_pos
  have hcardF : Fintype.card F = (p ^ a) ^ s := by rw [hcardF', pow_mul]
  have hdvd : ∀ P ∈ normalizedFactors M, P.natDegree ∣ s :=
    fun P hP => dvd_splitStrideG_of_mem_normalizedFactors M P hP
  letI : Fintype (SplitBoxGroupG K F ι_F M ell) := splitBoxGroupGFintype K F ι_F M ell
  let weight : SplitBoxGroupG K F ι_F M ell → ℂ :=
    fun h => pullbackWeightG p a ι_F s ha hs hqK hcardF M hM ell hdvd χ h
  refine ⟨weight, hs, hs_even, Fintype.card_pos_iff.mpr ⟨1⟩,
    pullbackWeightG_sum_eq_zero p a ι_F s ha hs hqK hcardF M hM ell hdvd χ hχ,
    pullbackWeightG_norm_le_one p a ι_F s ha hs hqK hcardF M hM ell hdvd χ, ?_⟩
  intro r hr instE instCharE E
  letI : Fintype E := instE
  letI : CharP E p := instCharE
  have hasr_pos : 0 < a * s * r := Nat.mul_pos has_pos hr
  have hF_finrank : Module.finrank (ZMod p) F = a * s := GaloisField.finrank p has_pos.ne'
  have hE_finrank_zmod : Module.finrank (ZMod p) E = a * s * r := GaloisField.finrank p hasr_pos.ne'
  have hcardE : Fintype.card E = (p ^ (a * s)) ^ r := by
    rw [galoisField_card_eq_wildG p (a * s * r) hasr_pos, pow_mul]
  have hFE_nonempty : Nonempty (F →ₐ[ZMod p] E) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [hF_finrank, hE_finrank_zmod]
    exact dvd_mul_right (a * s) r
  let ι_FE_alg : F →ₐ[ZMod p] E := Classical.choice hFE_nonempty
  let ι_FE : F →+* E := ι_FE_alg.toRingHom
  letI : Algebra K E := (ι_FE.comp ι_F).toAlgebra
  have hcomp_ι : ι_FE.comp ι_F = algebraMap K E := rfl
  have hE_finrank : Module.finrank K E = s * r := by
    have hcard := Module.card_eq_pow_finrank (K := K) (V := E)
    rw [hqK, galoisField_card_eq_wildG p (a * s * r) hasr_pos, ← pow_mul] at hcard
    have heq : a * s * r = a * Module.finrank K E :=
      Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard
    have heq' : a * (s * r) = a * Module.finrank K E := by
      rw [← Nat.mul_assoc]; exact heq
    exact (Nat.mul_left_cancel ha heq').symm
  letI : Fintype (SplitBoxGroupEG K F E ι_F M ell) := splitBoxGroupEGFintype K F E ι_F M ell
  let bad : Finset E := (M.map ι_F).roots.toFinset.image ι_FE
  let relN := relNormHomG p (a * s) r ι_F ι_FE hcardF' hcardE M ell
  let label : E → SplitBoxGroupG K F ι_F M ell := fun x => relN (localTupleG ι_F ι_FE M ell x)
  have hsplit := monic_map_splits_prodG p a ι_F s ha hs hqK hcardF M hM hdvd
  have hbad_card : bad.card ≤ M.natDegree := (Finset.card_image_le).trans hsplit.2
  refine ⟨ι_FE, label, hE_finrank, hbad_card, ?_, ?_, ?_⟩
  · -- Vanishing on x ∈ bad
    intro x hx
    obtain ⟨γ, hγ_mem, rfl⟩ := Finset.mem_image.mp hx
    have hM_ne : M.map ι_F ≠ 0 := (hM.map ι_F).ne_zero
    have hM_rootF : (M.map ι_F).eval γ = 0 :=
      (Polynomial.mem_roots hM_ne).mp (Multiset.mem_toFinset.mp hγ_mem)
    have hM_rootE : (M.map (algebraMap K E)).eval (ι_FE γ) = 0 := by
      rw [← hcomp_ι, ← Polynomial.map_map, Polynomial.eval_map_apply, hM_rootF, map_zero]
    have hNL_rootE :
        ((ArithmeticEuler.normLinear (K := K) (ι_FE γ)).map (algebraMap K E)).eval (ι_FE γ) = 0 := by
      have hcardE_q : Fintype.card E = (p ^ a) ^ (s * r) := by
        rw [hcardE, pow_mul p a s, ← pow_mul (p ^ a) s r]
      rw [map_normLinear_eq_frobenius_prodG p a hqK (s * r) hE_finrank hcardE_q (ι_FE γ),
        Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.mul_pos hs hr))
      simp
    have hnot_unit : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {M})
        (ArithmeticEuler.normLinear (K := K) (ι_FE γ))) := by
      intro hu
      obtain ⟨A, B, hAB⟩ := (isUnit_residue_mk_iffG M _).mp hu
      have hmap1 := congrArg (fun g : Poly K => (g.map (algebraMap K E)).eval (ι_FE γ)) hAB
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        eval_add, eval_mul, eval_one, hM_rootE, hNL_rootE, mul_zero, add_zero] at hmap1
      exact zero_ne_one hmap1
    unfold fullBoxValue
    dsimp only
    by_cases hm : (ArithmeticEuler.normLinear (K := K) (ι_FE γ)).Monic
    · rw [dite_eq_left hm, dite_eq_right hnot_unit]
    · rw [dite_eq_right hm]
  · -- Exact evaluation on x ∉ bad
    intro x hx
    have hx_ne : ∀ γ : SplitRootsG ι_F M, x ≠ ι_FE γ.val := fun γ heq =>
      hx (Finset.mem_image.mpr ⟨γ.val, γ.property, heq.symm⟩)
    let Q_F : F[X] := polyFrobNormF p (a * s) r ι_FE hcardF' hcardE (X - C x)
    have hQF_mon : Q_F.Monic := polyFrobNormF_monic p (a * s) r ι_FE hcardF' hcardE (monic_X_sub_C x)
    have hNL_eq : ArithmeticEuler.normLinear (K := K) x =
        polyFrobNormF p a s ι_F hqK hcardF Q_F :=
      normLinear_eq_polyFrobNormF_relNormG p a s r hs hr ι_F ι_FE hcomp_ι hqK hcardF hcardF' hcardE
        hE_finrank x
    have hNL_mon : (ArithmeticEuler.normLinear (K := K) x).Monic := by
      rw [hNL_eq]; exact polyFrobNormF_monic p a s ι_F hqK hcardF hQF_mon
    let eR := splitCRTRingEquivG p a ι_F s ha hs hqK hcardF M hM hdvd
    let eU := splitCRTUnitEquivG p a ι_F s ha hs hqK hcardF M hM hdvd
    have hcoord : ∀ γ : SplitRootsG ι_F M,
        eR (Ideal.Quotient.mk (Ideal.span {M.map ι_F}) Q_F) γ = ((label x).1 γ : Truncated F _) := by
      intro γ
      rw [splitCRTRingEquivG_mk]
      dsimp only [Q_F]
      rw [shiftPolyEquiv_polyFrobNormF p (a * s) r ι_FE hcardF' hcardE γ.val (X - C x)]
      have hshift_lin : shiftPolyEquiv (ι_FE γ.val) (X - C x) = X + C (ι_FE γ.val - x) := by
        rw [map_sub, shiftPolyEquiv_X, shiftPolyEquiv_C, map_sub]
        ring
      rw [hshift_lin]
      have hmk_loc : truncMk E (splitRootTruncG ι_F M γ) (X + C (ι_FE γ.val - x)) =
          ((localTupleG ι_F ι_FE M ell x).1 γ : Truncated E _) := by
        dsimp only [localTupleG]
        rw [dite_eq_left (hx_ne γ)]
        rfl
      exact (truncNormHom_mk p (a * s) r ι_FE hcardF' hcardE (splitRootTruncG ι_F M γ)
        (X + C (ι_FE γ.val - x)) ((localTupleG ι_F ι_FE M ell x).1 γ) hmk_loc).symm
    have hQF_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {M.map ι_F}) Q_F) := by
      have hpi_unit : IsUnit (eR (Ideal.Quotient.mk (Ideal.span {M.map ι_F}) Q_F)) := by
        refine ⟨⟨eR (Ideal.Quotient.mk (Ideal.span {M.map ι_F}) Q_F),
          fun γ => (((label x).1 γ)⁻¹ : (Truncated F _)ˣ).val, ?_, ?_⟩, rfl⟩
        · funext γ; change eR _ γ * _ = 1; rw [hcoord γ]; exact Units.mul_inv _
        · funext γ; change _ * eR _ γ = 1; rw [hcoord γ]; exact Units.inv_mul _
      simpa using hpi_unit.map eR.symm.toRingHom
    have hQF_eU : eU hQF_unit.unit = (label x).1 := by
      funext γ; apply Units.ext
      change eR hQF_unit.unit.val γ = ((label x).1 γ : Truncated F _)
      rw [IsUnit.unit_spec hQF_unit]
      exact hcoord γ
    have hNL_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {M})
        (ArithmeticEuler.normLinear (K := K) x)) := by
      rw [hNL_eq]
      exact isUnit_polyFrobNormF_of_isUnit p a s ι_F hqK hcardF M Q_F hQF_unit
    have hres_eq :
        residueNormHom p a s ι_F hqK hcardF M (eU.symm (label x).1) = hNL_unit.unit := by
      rw [← hQF_eU, eU.symm_apply_apply]
      apply Units.ext
      rw [residueNormHom_mk p a s ι_F hqK hcardF M Q_F hQF_unit.unit (IsUnit.unit_spec hQF_unit),
        IsUnit.unit_spec hNL_unit, hNL_eq]
    have htop_eq :
        topNormHom p a s ι_F hqK hcardF ell (label x).2 =
          topClass K ell (ArithmeticEuler.normLinear (K := K) x) hNL_mon := by
      change topNormHom p a s ι_F hqK hcardF ell
        (topNormHom p (a * s) r ι_FE hcardF' hcardE ell (topClass E ell (X - C x) (monic_X_sub_C x))) = _
      rw [topNormHom_topClass p (a * s) r ι_FE hcardF' hcardE ell (X - C x) (monic_X_sub_C x)]
      rw [topNormHom_topClass p a s ι_F hqK hcardF ell Q_F hQF_mon]
      rw [topClass_eq_iff]
      intro i _
      rw [hNL_eq]
    unfold fullBoxValue
    dsimp only
    rw [dite_eq_left hNL_mon, dite_eq_left hNL_unit]
    change χ (Additive.ofMul (hNL_unit.unit, topClass K ell _ hNL_mon)) =
      χ (Additive.ofMul (fullBoxNormHomG p a ι_F s ha hs hqK hcardF M hM ell hdvd (label x)))
    congr 2
    exact Prod.ext hres_eq.symm htop_eq.symm
  · -- Exact Lang torsor point-count identity for every label h
    intro h
    obtain ⟨c_h, hc_h⟩ := relNormHomG_surjective p (a * s) r ι_F ι_FE hcardF' hcardE hr M ell h
    refine ⟨c_h, ?_⟩
    let U : Finset E := Finset.univ \ bad
    have hsum_card :
        ((U ×ˢ (Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell))).filter
          (fun g => langGroupHomG p (a * s) ι_F M ell g.2 =
            localTupleG ι_F ι_FE M ell g.1 * c_h⁻¹)).card =
        ∑ x ∈ U, ((Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell)).filter
          (fun Y => langGroupHomG p (a * s) ι_F M ell Y =
            localTupleG ι_F ι_FE M ell x * c_h⁻¹)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsum_card]
    have hterm : ∀ x ∈ U,
        ((Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell)).filter
          (fun Y => langGroupHomG p (a * s) ι_F M ell Y =
            localTupleG ι_F ι_FE M ell x * c_h⁻¹)).card =
        if label x = h then Fintype.card (SplitBoxGroupG K F ι_F M ell) else 0 :=
      fun x _ => card_lang_fibre_eqG p (a * s) r ι_F ι_FE hcardF' hcardE hr M ell h c_h hc_h
        (localTupleG ι_F ι_FE M ell x)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Direct reduction of `FullBoxMomentsGeneral K` to uniform square-root upper bounds on
the Lang-system point counts over `E = GaloisField p (a * s * r)`. -/
theorem fullBoxMomentsGeneral_of_split_lang_counts
    (K : Type) [Field K] [Fintype K] (p a : ℕ) [Fact p.Prime] [CharP K p]
    (ha : 0 < a) (hqK : Fintype.card K = p ^ a)
    (hlang : ∀ (M : Poly K), M.Monic → ∀ (ell : ℕ),
      let s := splitStrideG M
      let F := GaloisField p (a * s)
      ∀ [Fintype F] (ι_F : K →+* F),
      ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
        ∀ (r : ℕ), N ≤ r → 0 < r →
          ∀ [Fintype (GaloisField p (a * s * r))] [CharP (GaloisField p (a * s * r)) p],
            let E := GaloisField p (a * s * r)
            ∀ (ι_FE : F →+* E)
              [Fintype (SplitBoxGroupEG K F E ι_F M ell)]
              (c_h : SplitBoxGroupEG K F E ι_F M ell),
              let bad : Finset E := (M.map ι_F).roots.toFinset.image ι_FE
              ((((Finset.univ \ bad) ×ˢ
                  (Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell))).filter
                (fun g => langGroupHomG p (a * s) ι_F M ell g.2 =
                  localTupleG ι_F ι_FE M ell g.1 * c_h⁻¹)).card : ℝ) ≤
                (Fintype.card E : ℝ) + A * (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r)) :
    FullBoxMomentsGeneral K := by
  apply fullBoxMomentsGeneral_of_label_counts
  intro M hM ell χ hχ
  let s := splitStrideG M
  let F := GaloisField p (a * s)
  letI : Fintype F := Fintype.ofFinite _
  have hs : 0 < s := splitStrideG_pos M
  obtain ⟨ι_F⟩ := exists_ringHom_galoisField K p a ha hqK s hs
  obtain ⟨weight, _, _, hH_pos, hw_sum, hw_norm, hdict⟩ :=
    wild_split_crt_dictionaryG K p a ha hqK M hM ell χ hχ ι_F
  obtain ⟨N, A, hA, hbound⟩ := hlang M hM ell ι_F
  refine ⟨s, max N 1, M.natDegree, A, hs, hA, ?_⟩
  intro r hr
  have hrN : N ≤ r := le_trans (le_max_left N 1) hr
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hr)
  let E := GaloisField p (a * s * r)
  letI : Fintype E := Fintype.ofFinite _
  haveI : CharP E p := charP_of_zmod_algG p E
  obtain ⟨ι_FE, label, hE_finrank, hbad_card, hbad_zero, hgood_eq, hfibre_eq⟩ :=
    hdict r hr_pos
  letI : Algebra K E := (ι_FE.comp ι_F).toAlgebra
  letI : Fintype (SplitBoxGroupG K F ι_F M ell) := splitBoxGroupGFintype K F ι_F M ell
  letI : Fintype (SplitBoxGroupEG K F E ι_F M ell) := splitBoxGroupEGFintype K F E ι_F M ell
  let bad : Finset E := (M.map ι_F).roots.toFinset.image ι_FE
  refine ⟨E, inferInstance, inferInstance, (ι_FE.comp ι_F).toAlgebra,
    SplitBoxGroupG K F ι_F M ell, splitBoxGroupGFintype K F ι_F M ell,
    bad, label, weight, hE_finrank, hH_pos, hw_sum, hw_norm,
    hbad_card, hbad_zero, hgood_eq, ?_⟩
  intro h
  obtain ⟨c_h, hcard_lang⟩ := hfibre_eq h
  have hcast :
      (Fintype.card (SplitBoxGroupG K F ι_F M ell) : ℝ) *
      (((Finset.univ \ bad).filter (fun x => label x = h)).card : ℝ) =
      ((((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell))).filter
        (fun g => langGroupHomG p (a * s) ι_F M ell g.2 =
          localTupleG ι_F ι_FE M ell g.1 * c_h⁻¹)).card : ℝ) := by
    exact_mod_cast hcard_lang
  have hgoal_ours :
      (Fintype.card (SplitBoxGroupG K F ι_F M ell) : ℝ) *
      (((Finset.univ \ bad).filter (fun x => label x = h)).card : ℝ) ≤
      (Fintype.card E : ℝ) + A * (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r) := by
    rw [hcast]
    exact hbound r hrN hr_pos ι_FE c_h
  have hle_of_eq : ∀ {x y z w : ℝ}, x = z → y = w → z ≤ w → x ≤ y := fun hxz hyw hzw => by
    rwa [hxz, hyw]
  refine hle_of_eq
    (congrArg (fun k : ℕ => (Fintype.card (SplitBoxGroupG K F ι_F M ell) : ℝ) * (k : ℝ))
      (congrArg Finset.card (by ext x; simp)))
    (congrArg (fun k : ℕ => (k : ℝ) + A * (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r))
      (Fintype.card_congr (Equiv.refl E)))
    hgoal_ours

end
end HayesCharacters.LangFiberCorrespondence
