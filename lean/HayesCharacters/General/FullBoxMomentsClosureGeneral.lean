/-
Unconditional generalized Weil–Hayes square-root moment closure (`FullBoxHayesWeilLe K`)
for EVERY finite field `K` of arbitrary prime-power cardinality `p ^ a`.
-/
module

public import HayesCharacters.General.WildSplitCRTDictGeneral
public import HayesCharacters.MomentClosure

@[expose] public section

open Polynomial HayesCharacters HayesCharacters.MomentBounds
  HayesCharacters.LangFiberCorrespondence HayesCharacters.TowerPoints HayesCharacters.MovedPointBound
  HayesCharacters.TowerDomainDescent HayesCharacters.MomentProof
open scoped BigOperators

namespace HayesCharacters.MomentAssembly

noncomputable section
open Classical

private theorem galoisField_card_eq_gen (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    [Fintype (GaloisField p n)] :
    Fintype.card (GaloisField p n) = p ^ n :=
  Nat.card_eq_fintype_card.symm.trans (GaloisField.card p n hn.ne')

private theorem frobTruncUnitsHom_eq_frobTruncUnits_gen (E : Type*) [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (m : ℕ) (u : (Truncated E m)ˣ) :
    frobTruncUnitsHom E p f m u = frobTruncUnits E p f m u := by
  apply Units.ext
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective u.val
  change frobTruncRingHom E p f m u.val = frobTruncRing E p f m u.val
  rw [← hP]; rfl

private theorem frobTopHom_eq_frobTopEndo_gen (E : Type*) [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ell : ℕ) (t : Top E ell) :
    frobTopHom E p f ell t = frobTopEndo E p f ell t :=
  Subtype.ext (frobTruncUnitsHom_eq_frobTruncUnits_gen E p f ell t.val)

private theorem nat_le_pow_of_two_le (p : ℕ) (hp : 2 ≤ p) (k : ℕ) : k ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      nlinarith

/-- **Generalized Moment-Closure Theorem**:
derives `FullBoxMomentsGeneral K` from `GenericClosureDomainHyp` for ANY finite field `K : Type`. -/
theorem fullBoxMomentsGeneral_of_genericClosureDomain (K : Type) [Field K] [Fintype K]
    (hDomAll : GenericClosureDomainHyp) :
    FullBoxMomentsGeneral K := by
  obtain ⟨p, a, hp, ha, hcharK, hqK⟩ := exists_prime_pow_card_general K
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := hcharK
  apply fullBoxMomentsGeneral_of_split_lang_counts K p a ha hqK
  intro M hM ell s F instF ι_F
  letI : Fintype F := instF
  have hs_pos : 0 < s := splitStrideG_pos M
  have hs_even : Even s := splitStrideG_even M
  obtain ⟨s₀, hs₀_eq⟩ := hs_even
  have hs_eq2 : s = 2 * s₀ := by omega
  have hs₀_pos : 1 ≤ s₀ := by omega
  have has_pos : 0 < a * s := Nat.mul_pos ha hs_pos
  have hF_card : Fintype.card F = p ^ (a * s) := galoisField_card_eq_gen p (a * s) has_pos
  have hq : 2 ≤ p ^ (a * s) := by
    have h1 : p ^ 1 ≤ p ^ (a * s) := Nat.pow_le_pow_right hp.pos has_pos
    rw [pow_one] at h1
    exact hp.two_le.trans h1
  let qF : ℕ := p ^ (a * s)
  -- Uniform PointBound constants depending ONLY on `(K, M, ell)` (independent of `r`, `E`, `ι_FE`, `c_h`)
  let I_M := { γ : F // γ ∈ (M.map ι_F).roots.toFinset }
  let n : ℕ := Fintype.card I_M
  let eI : I_M ≃ Fin n := Fintype.equivFin I_M
  let m_fin : Fin n → ℕ := fun i => splitRootTruncG ι_F M (eI.symm i)
  let mTot_M : ℕ := qF ^ ell * ∏ i : Fin n, (qF - 1) * qF ^ (m_fin i)
  let clearMax_M : ℕ := (n + 1) * (qF * ell * ell +
    ∑ i : Fin n, (qF + qF * m_fin i * m_fin i))
  let D_M : ℕ := mTot_M * clearMax_M + 1
  let N : ℕ := D_M ^ 2 + 6 * D_M + 5
  let A : ℝ := (2 * D_M + 4 + 2 * mTot_M : ℕ)
  refine ⟨N, A, Nat.cast_nonneg _, ?_⟩
  intro r hrN hr_pos instE instCharE E ι_FE instGE c_h bad
  letI : Fintype E := instE
  letI : CharP E p := instCharE
  letI : Fintype (SplitBoxGroupEG K F E ι_F M ell) := instGE
  let γ_fin : Fin n → E := fun i => ι_FE (eI.symm i).val
  -- Match the uniform parameters with `affineTowerDeg` and `uniformPointBound_D`
  let eGroup : SplitBoxGroupEG K F E ι_F M ell ≃
      ((∀ i : Fin n, (Truncated E (m_fin i))ˣ) × Top E ell) :=
    Equiv.prodCongr
      (Equiv.piCongrLeft' (fun γ : I_M => (Truncated E (splitRootTruncG ι_F M γ))ˣ) eI)
      (Equiv.refl (Top E ell))
  let cTwist : (∀ i : Fin n, (Truncated E (m_fin i))ˣ) × Top E ell := eGroup c_h
  let places := placeSpecOfTwists γ_fin m_fin cTwist.1
  have hm_eq : affineTowerDeg qF ell places n = mTot_M := by
    unfold affineTowerDeg mTot_M
    refine congrArg (qF ^ ell * ·) (Finset.prod_congr rfl fun i _ => ?_)
    have hd : (places i.val).depth = m_fin i := by
      dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
    rw [hd]
  have hD_eq : uniformPointBound_D qF ell places n = D_M := by
    unfold uniformPointBound_D uniformClearMax D_M clearMax_M
    have hsum :
        (∑ i : Fin n, (qF + qF * (places i.val).depth * (places i.val).depth)) =
          ∑ i : Fin n, (qF + qF * m_fin i * m_fin i) :=
      Finset.sum_congr rfl fun i _ => by
        have hd : (places i.val).depth = m_fin i := by
          dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
        rw [hd]
    rw [hm_eq, hsum]
  -- Check field-size and `S = p ^ (a * s₀ * r)` arithmetic
  let S : ℕ := p ^ (a * s₀ * r)
  have hE_card : Fintype.card E = S ^ 2 := by
    rw [galoisField_card_eq_gen p (a * s * r) (Nat.mul_pos has_pos hr_pos)]
    dsimp only [S]
    rw [← pow_mul, hs_eq2]
    exact congrArg (p ^ ·) (by ring)
  have hringChar : ringChar E = p := ringChar.eq_iff.mpr instCharE
  have hS_pow : ∃ e, S = ringChar E ^ e := ⟨a * s₀ * r, by rw [hringChar]⟩
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ p hp.pos
  have has₀_pos : 1 ≤ a * s₀ := Nat.mul_pos ha hs₀_pos
  have hSD : (uniformPointBound_D qF ell places n) ^ 2 + 6 * uniformPointBound_D qF ell places n + 5 ≤ S := by
    rw [hD_eq]
    calc
      D_M ^ 2 + 6 * D_M + 5 = N := rfl
      _ ≤ r := hrN
      _ = 1 * r := (one_mul r).symm
      _ ≤ (a * s₀) * r := Nat.mul_le_mul_right r has₀_pos
      _ ≤ p ^ (a * s₀ * r) := nat_le_pow_of_two_le p hp.two_le (a * s₀ * r)
  have hfix : ∀ x : F, (ι_FE x) ^ qF = ι_FE x := fun x => by
    dsimp only [qF]
    rw [← map_pow, ← hF_card, FiniteField.pow_card]
  have hdist : ∀ i j : Fin n, (places i.val).center = (places j.val).center → i = j := by
    intro i j hij
    have hi : (places i.val).center = γ_fin i := by
      dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
    have hj : (places j.val).center = γ_fin j := by
      dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left j.isLt]
    rw [hi, hj] at hij
    exact eI.symm.injective (Subtype.ext (ι_FE.injective hij))
  have hDomClosure :
      let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
      let β_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val (k + 1)
      IsDomain (genericClosureStage E qF hq ell α_inf β_inf places n).Ring :=
    hDomAll E p (a * s) hp.two_le has_pos hq ell _ _ places n hdist
  -- Match the exact filtered product cardinality with `∑ x, splitLangCount ...`
  letI : ∀ i : Fin n, Fintype (Truncated E (m_fin i))ˣ := fun i => truncUnitsFintype E (m_fin i)
  letI : Fintype (Top E ell) := topFintype E ell
  have hbad_iff : ∀ x : E, x ∈ (Finset.univ \ bad) ↔ ∀ i : Fin n, x ≠ γ_fin i := fun x => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, bad, Finset.mem_image]
    constructor
    · intro hnot i heq
      exact hnot ⟨(eI.symm i).val, (eI.symm i).property, heq.symm⟩
    · rintro hall ⟨γ, hγ, hγx⟩
      exact hall (eI ⟨γ, hγ⟩) (by
        dsimp only [γ_fin]
        rw [eI.symm_apply_apply]
        exact hγx.symm)
  have hcount_eq :
      (((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell))).filter
        (fun g => langGroupHomG p (a * s) ι_F M ell g.2 =
          localTupleG ι_F ι_FE M ell g.1 * c_h⁻¹)).card =
      ∑ x : { x : E // ∀ i : Fin n, x ≠ γ_fin i },
        splitLangCount p (a * s) γ_fin m_fin ell cTwist x.val x.property := by
    rw [Finset.card_filter, Finset.sum_product]
    have hsum_x :
        (∑ x ∈ Finset.univ \ bad, ∑ Y : SplitBoxGroupEG K F E ι_F M ell,
            if langGroupHomG p (a * s) ι_F M ell Y = localTupleG ι_F ι_FE M ell x * c_h⁻¹
            then 1 else 0) =
        ∑ x ∈ Finset.univ \ bad,
          ((Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell)).filter
            (fun Y => langGroupHomG p (a * s) ι_F M ell Y =
              localTupleG ι_F ι_FE M ell x * c_h⁻¹)).card :=
      Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsum_x, ← Finset.sum_coe_sort (Finset.univ \ bad)]
    let eX : { x : E // x ∈ Finset.univ \ bad } ≃ { x : E // ∀ i : Fin n, x ≠ γ_fin i } :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, (hbad_iff x).mp hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (hbad_iff x).mpr hx⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    refine Fintype.sum_equiv eX _ _ fun ⟨x, hx⟩ => ?_
    have hx' : ∀ i : Fin n, x ≠ γ_fin i := (hbad_iff x).mp hx
    change ((Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell)).filter
        (fun Y => langGroupHomG p (a * s) ι_F M ell Y =
          localTupleG ι_F ι_FE M ell x * c_h⁻¹)).card =
      splitLangCount p (a * s) γ_fin m_fin ell cTwist x hx'
    unfold splitLangCount
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have heq_pred : ∀ Y : SplitBoxGroupEG K F E ι_F M ell,
        (langGroupHomG p (a * s) ι_F M ell Y = localTupleG ι_F ι_FE M ell x * c_h⁻¹) ↔
          ((∀ i : Fin n, frobTruncUnits E p (a * s) (m_fin i) ((eGroup Y).1 i) * ((eGroup Y).1 i)⁻¹ =
            truncLinUnit (m_fin i) (hx' i) * (cTwist.1 i)⁻¹) ∧
           frobTopEndo E p (a * s) ell (eGroup Y).2 * (eGroup Y).2⁻¹ =
            topClass E ell (X - C x) (monic_X_sub_C x) * cTwist.2⁻¹) := fun Y => by
      constructor
      · intro hY
        have h1 := congrArg Prod.fst hY
        have h2 := congrArg Prod.snd hY
        refine ⟨fun i => ?_, ?_⟩
        · have hi := congrFun h1 (eI.symm i)
          change frobTruncUnitsHom E p (a * s) (m_fin i) (Y.1 (eI.symm i)) * (Y.1 (eI.symm i))⁻¹ =
            (localTupleG ι_F ι_FE M ell x).1 (eI.symm i) * (c_h.1 (eI.symm i))⁻¹ at hi
          rw [frobTruncUnitsHom_eq_frobTruncUnits_gen] at hi
          have hloc : (localTupleG ι_F ι_FE M ell x).1 (eI.symm i) =
              truncLinUnit (m_fin i) (hx' i) := by
            have hg : x ≠ ι_FE (eI.symm i).val := hx' i
            simp only [localTupleG, truncLinUnit, dite_eq_left hg]
          rw [hloc] at hi
          exact hi
        · change frobTopHom E p (a * s) ell Y.2 * Y.2⁻¹ =
            topClass E ell (X - C x) (monic_X_sub_C x) * c_h.2⁻¹ at h2
          rwa [frobTopHom_eq_frobTopEndo_gen] at h2
      · rintro ⟨h1, h2⟩
        apply Prod.ext
        · funext γ
          have hi := h1 (eI γ)
          have hsym : eI.symm (eI γ) = γ := eI.symm_apply_apply γ
          change frobTruncUnitsHom E p (a * s) (splitRootTruncG ι_F M γ) (Y.1 γ) * (Y.1 γ)⁻¹ =
            (localTupleG ι_F ι_FE M ell x).1 γ * (c_h.1 γ)⁻¹
          rw [frobTruncUnitsHom_eq_frobTruncUnits_gen]
          have hcast : ∀ (γ' : I_M) (hEq : γ' = γ) (hxγ' : x ≠ ι_FE γ'.val),
              frobTruncUnits E p (a * s) (splitRootTruncG ι_F M γ') (Y.1 γ') * (Y.1 γ')⁻¹ =
                truncLinUnit (splitRootTruncG ι_F M γ') hxγ' * (c_h.1 γ')⁻¹ →
              frobTruncUnits E p (a * s) (splitRootTruncG ι_F M γ) (Y.1 γ) * (Y.1 γ)⁻¹ =
                (localTupleG ι_F ι_FE M ell x).1 γ * (c_h.1 γ)⁻¹ := by
            intro γ' hEq hxγ' hEq'
            subst hEq
            have hloc : (localTupleG ι_F ι_FE M ell x).1 γ' =
                truncLinUnit (splitRootTruncG ι_F M γ') hxγ' := by
              have hg : x ≠ ι_FE γ'.val := hxγ'
              simp only [localTupleG, truncLinUnit, dite_eq_left hg]
            rwa [hloc]
          exact hcast (eI.symm (eI γ)) hsym (hx' (eI γ)) hi
        · change frobTopHom E p (a * s) ell Y.2 * Y.2⁻¹ =
            topClass E ell (X - C x) (monic_X_sub_C x) * c_h.2⁻¹
          rw [frobTopHom_eq_frobTopEndo_gen]
          exact h2
    exact Fintype.card_congr (Equiv.subtypeEquiv eGroup heq_pred)
  -- Apply the uniform PointBound bound!
  have hnat_bound :=
    sum_splitLang_le_of_closureGeneric p (a * s) hq ι_FE hF_card hfix γ_fin m_fin ell
      cTwist S hE_card hS_pow hSD hDomClosure
  change _ ≤ S ^ 2 + (2 * uniformPointBound_D qF ell places n + 4) * S +
    2 * affineTowerDeg qF ell places n at hnat_bound
  rw [hm_eq, hD_eq] at hnat_bound
  have hnat_total :
      (((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell))).filter
        (fun g => langGroupHomG p (a * s) ι_F M ell g.2 =
          localTupleG ι_F ι_FE M ell g.1 * c_h⁻¹)).card ≤
      Fintype.card E + (2 * D_M + 4 + 2 * mTot_M) * S := by
    rw [hcount_eq, hE_card]
    have h2m : 2 * mTot_M ≤ 2 * mTot_M * S := by
      calc
        2 * mTot_M = 2 * mTot_M * 1 := (mul_one _).symm
        _ ≤ 2 * mTot_M * S := Nat.mul_le_mul_left _ hS_pos
    calc
      (∑ x : { x : E // ∀ i : Fin n, x ≠ γ_fin i },
          splitLangCount p (a * s) γ_fin m_fin ell cTwist x.val x.property)
        ≤ S ^ 2 + (2 * D_M + 4) * S + 2 * mTot_M := hnat_bound
      _ ≤ S ^ 2 + (2 * D_M + 4) * S + 2 * mTot_M * S := Nat.add_le_add_left h2m _
      _ = S ^ 2 + (2 * D_M + 4 + 2 * mTot_M) * S := by ring
  have hsqrt : (Real.sqrt (Fintype.card K : ℝ)) ^ (s * r) = (S : ℝ) := by
    have hmul : s * r = 2 * (s₀ * r) := by rw [hs_eq2]; ring
    rw [hqK, hmul, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    dsimp only [S]
    rw [show a * s₀ * r = a * (s₀ * r) by ring]
    push_cast
    rw [← pow_mul]
  rw [hsqrt]
  have hreal : ((((Finset.univ \ bad) ×ˢ (Finset.univ : Finset (SplitBoxGroupEG K F E ι_F M ell))).filter
      (fun g => langGroupHomG p (a * s) ι_F M ell g.2 =
        localTupleG ι_F ι_FE M ell g.1 * c_h⁻¹)).card : ℝ) ≤
      ((Fintype.card E + (2 * D_M + 4 + 2 * mTot_M) * S : ℕ) : ℝ) := by
    exact_mod_cast hnat_total
  simpa only [Nat.cast_add, Nat.cast_mul, A] using hreal

/-- **Unconditional `FullBoxMomentsGeneral K`** for every finite field `K : Type`. -/
theorem unconditional_fullBoxMomentsGeneral (K : Type) [Field K] [Fintype K] :
    FullBoxMomentsGeneral K :=
  fullBoxMomentsGeneral_of_genericClosureDomain K genericClosureDomainHyp_proved

/-- **Unconditional `FullBoxHayesWeilLe K`** for every finite field `K : Type`. -/
theorem fullBoxHayesWeilLe_type (K : Type) [Field K] [Fintype K] : FullBoxHayesWeilLe K :=
  fullBoxHayesWeilLe_of_allMoments_general (unconditional_fullBoxMomentsGeneral K)

end
end HayesCharacters.MomentAssembly

namespace HayesCharacters

private structure SmallFieldCopy (K : Type*) [Fintype K] : Type where
  idx : Fin (Fintype.card K)

/-- **Unconditional Weil–Hayes square-root bound for EVERY finite field `K` (arbitrary prime power
cardinality `q = p^a`, arbitrary universe `Type*`)**. -/
theorem weilHayes_moment_bound_general (K : Type*) [Field K] [Fintype K] :
    MomentBounds.FullBoxHayesWeilLe K := by
  classical
  let e : K ≃ SmallFieldCopy K :=
    (Fintype.equivFin K).trans
      { toFun := SmallFieldCopy.mk
        invFun := SmallFieldCopy.idx
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  letI : Field (SmallFieldCopy K) := e.symm.field
  letI : Fintype (SmallFieldCopy K) := Fintype.ofEquiv K e
  let eRing : K ≃+* SmallFieldCopy K := e.symm.ringEquiv.symm
  exact MomentBounds.fullBoxHayesWeilLe_of_ringEquiv eRing
    (MomentAssembly.fullBoxHayesWeilLe_type (SmallFieldCopy K))

end HayesCharacters

#print axioms HayesCharacters.weilHayes_moment_bound_general
