module
public import OddTwin.Core.Prop69PositiveMarkKummerEtale
public import OddTwin.Core.Prop69FiniteFieldPositiveCount

@[expose] public section
open Set Polynomial
open OddTwin.Prop69PositiveMarkKummerEtale OddTwin.Prop69FiniteFieldPositiveCount
open OddTwin.Prop69FiniteFieldPositiveFactors OddTwin.Prop69FiniteFieldCubicCount
open OddTwin.Prop69Specialization OddTwin.Prop69Incidence OddTwin.Prop69FiniteFieldMidpoint

namespace OddTwin.Prop69FiniteFieldCoordinateScissor

variable {K : Type*} [Field K]

noncomputable def leftPoly (x : RawPoints K) : K[X] :=
  (X - C (x.val 0)) * monicQuadratic (x.val 2,x.val 3)

noncomputable def rightPoly (x : RawPoints K) : K[X] :=
  (X - C (x.val 1)) * monicQuadratic (x.val 4,x.val 5)

theorem leftPoly_monic (x : RawPoints K) : IsMonicOfDegree (leftPoly x) 3 :=
  linearQuadratic_monic _ (monicQuadratic_monicOfDegree _)

theorem raw_shift_sub (x : RawPoints K) : counterexampleShift K - leftPoly x = rightPoly x := by
  have h := (shift_relation_iff x.val).2 x.property
  change leftPoly x + rightPoly x = counterexampleShift K at h
  rw [← h,add_sub_cancel_left]

noncomputable def coordToRawMark (x : RawPoints K) : rawMarks K := by
  refine ⟨(coeffs K (leftPoly x),x.val 0,x.val 1),?_⟩
  change (monicPoly K (coeffs K (leftPoly x))).eval (x.val 0) = 0 ∧
    (counterexampleShift K - monicPoly K (coeffs K (leftPoly x))).eval (x.val 1) = 0
  rw [monicPoly_coeffs (leftPoly_monic x),raw_shift_sub]
  constructor
  · simp [leftPoly,eval_mul]
  · simp [rightPoly,eval_mul]

noncomputable def rawCoordMarkEquiv : RawPoints K ≃ rawMarks K := by
  apply Equiv.ofBijective coordToRawMark
  constructor
  · intro x y h
    have hv := congrArg Subtype.val h
    have hr : x.val 0 = y.val 0 := congrArg (fun z : MarkedCoeff K => z.2.1) hv
    have hs : x.val 1 = y.val 1 := congrArg (fun z : MarkedCoeff K => z.2.2) hv
    have hc : coeffs K (leftPoly x) = coeffs K (leftPoly y) :=
      congrArg (@Prod.fst (Coeff K) (K × K)) hv
    have hl := congrArg (monicPoly K) hc
    rw [monicPoly_coeffs (leftPoly_monic x),monicPoly_coeffs (leftPoly_monic y)] at hl
    have hg : rightPoly x = rightPoly y := by rw [← raw_shift_sub,← raw_shift_sub,hl]
    have hll : monicQuadratic (x.val 2,x.val 3) = monicQuadratic (y.val 2,y.val 3) := by
      unfold leftPoly at hl
      rw [hr] at hl
      exact mul_left_cancel₀ (X_sub_C_ne_zero _) hl
    have hrr : monicQuadratic (x.val 4,x.val 5) = monicQuadratic (y.val 4,y.val 5) := by
      unfold rightPoly at hg
      rw [hs] at hg
      exact mul_left_cancel₀ (X_sub_C_ne_zero _) hg
    have h23 := congrArg quadraticCoeffs hll
    have h45 := congrArg quadraticCoeffs hrr
    simp only [quadraticCoeffs_monicQuadratic,Prod.mk.injEq] at h23 h45
    exact Subtype.ext (funext fun i => by fin_cases i <;>
      first | exact hr | exact hs | exact h23.1 | exact h23.2 | exact h45.1 | exact h45.2)
  · intro m
    let F := monicPoly K m.val.1
    let G := counterexampleShift K - F
    have hmF : IsMonicOfDegree F 3 := monicPoly_monicOfDegree _
    have hmG : IsMonicOfDegree G 3 :=
      cubicShift_sub_isMonicOfDegree counterexampleShift_isCubicShift hmF
    obtain ⟨Q,hQ,hF⟩ := cubic_root_cofactor hmF m.property.1
    obtain ⟨R,hR,hG⟩ := cubic_root_cofactor hmG m.property.2
    let v : Coords K := ![m.val.2.1,m.val.2.2,Q.coeff 1,Q.coeff 0,R.coeff 1,R.coeff 0]
    have hQ' : monicQuadratic (v 2,v 3) = Q := monicQuadratic_quadraticCoeffs hQ
    have hR' : monicQuadratic (v 4,v 5) = R := monicQuadratic_quadraticCoeffs hR
    let x : RawPoints K := ⟨v,(shift_relation_iff v).mp (by
      rw [hQ',hR']
      change (X - C m.val.2.1) * Q + (X - C m.val.2.2) * R = _
      rw [← hF,← hG]
      dsimp [G]
      abel)⟩
    refine ⟨x,Subtype.ext ?_⟩
    change (coeffs K ((X - C m.val.2.1) * monicQuadratic (v 2,v 3)),m.val.2) = m.val
    rw [hQ',← hF]
    exact Prod.ext (coeffs_monicPoly _) rfl

def leftCoordinateDefect (K : Type*) [Field K] : Set (RawPoints K) :=
  {x | x.val 2 ^ 2 - 4*x.val 3 = 0}

def rightCoordinateDefect (K : Type*) [Field K] : Set (RawPoints K) :=
  {x | x.val 4 ^ 2 - 4*x.val 5 = 0}

theorem rawCoordMark_left_iff (h₂ : (2:K) ≠ 0) (x : RawPoints K) :
    x ∈ leftCoordinateDefect K ↔ (rawCoordMarkEquiv x).val ∈ badLeftMarks K := by
  have hF := monicPoly_coeffs (leftPoly_monic x)
  change x.val 2^2-4*x.val 3=0 ↔
    (coordToRawMark x).val ∈ rawMarks K ∧
      badRoot (monicPoly K (coeffs K (leftPoly x))) (x.val 0)
  rw [hF]
  have hBad : badRoot (leftPoly x) (x.val 0) ↔
      ¬Squarefree (monicQuadratic (x.val 2,x.val 3)) :=
    badRoot_iff_rejected (monicQuadratic_monicOfDegree _) rfl
  rw [and_iff_right (coordToRawMark x).property,hBad,
    monicQuadratic_squarefree_iff h₂ (x.val 2) (x.val 3)]
  exact not_not.symm

theorem rawCoordMark_right_iff (h₂ : (2:K) ≠ 0) (x : RawPoints K) :
    x ∈ rightCoordinateDefect K ↔ (rawCoordMarkEquiv x).val ∈ badRightMarks K := by
  have hF := monicPoly_coeffs (leftPoly_monic x)
  change x.val 4^2-4*x.val 5=0 ↔
    (coordToRawMark x).val ∈ rawMarks K ∧
      badRoot (counterexampleShift K - monicPoly K (coeffs K (leftPoly x))) (x.val 1)
  rw [hF,raw_shift_sub]
  have hBad : badRoot (rightPoly x) (x.val 1) ↔
      ¬Squarefree (monicQuadratic (x.val 4,x.val 5)) :=
    badRoot_iff_rejected (monicQuadratic_monicOfDegree _) rfl
  rw [and_iff_right (coordToRawMark x).property,hBad,
    monicQuadratic_squarefree_iff h₂ (x.val 4) (x.val 5)]
  exact not_not.symm

def subtypeUnder {T : Type*} {A B : Set T} (h : B ⊆ A) :
    (Subtype.val ⁻¹' B : Set A) ≃ B where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def leftCoordinateMarks (h₂ : (2:K) ≠ 0) :
    leftCoordinateDefect K ≃ badLeftMarks K :=
  ((rawCoordMarkEquiv (K := K)).subtypeEquiv
    (q := fun z : rawMarks K => z.val ∈ badLeftMarks K) (rawCoordMark_left_iff h₂)).trans
    (subtypeUnder (A := rawMarks K) (B := badLeftMarks K) (fun _ h => h.1))

noncomputable def rightCoordinateMarks (h₂ : (2:K) ≠ 0) :
    rightCoordinateDefect K ≃ badRightMarks K :=
  ((rawCoordMarkEquiv (K := K)).subtypeEquiv
    (q := fun z : rawMarks K => z.val ∈ badRightMarks K) (rawCoordMark_right_iff h₂)).trans
    (subtypeUnder (A := rawMarks K) (B := badRightMarks K) (fun _ h => h.1))

noncomputable def bothCoordinateMarks (h₂ : (2:K) ≠ 0) :
    (leftCoordinateDefect K ∩ rightCoordinateDefect K : Set (RawPoints K)) ≃
      (badLeftMarks K ∩ badRightMarks K : Set (MarkedCoeff K)) :=
  ((rawCoordMarkEquiv (K := K)).subtypeEquiv
    (q := fun z : rawMarks K => z.val ∈ badLeftMarks K ∩ badRightMarks K) (fun x =>
    (rawCoordMark_left_iff h₂ x).and (rawCoordMark_right_iff h₂ x))).trans
      (subtypeUnder (A := rawMarks K) (B := badLeftMarks K ∩ badRightMarks K) (fun _ h => h.1.1))

section
variable [Fintype K] [DecidableEq K]

theorem rawCoordinate_count (h₂ : ringChar K ≠ 2) :
    (Nat.card (RawPoints K) : ℤ) =
      (Fintype.card K : ℤ)^2*((Fintype.card K : ℤ)+1+quadraticChar K (-2)) := by
  rw [Nat.card_congr (rawCoordMarkEquiv (K := K)), Nat.card_coe_set_eq, rawMarks_count h₂]

theorem leftCoordinate_count (h₂ : ringChar K ≠ 2) :
    ((leftCoordinateDefect K).ncard : ℤ) =
      (Fintype.card K : ℤ)*((Fintype.card K : ℤ)+1+quadraticChar K (-2)) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (leftCoordinateMarks (Ring.two_ne_zero h₂)),
    Nat.card_coe_set_eq, badLeftMarks_count h₂]

theorem rightCoordinate_count (h₂ : ringChar K ≠ 2) :
    ((rightCoordinateDefect K).ncard : ℤ) =
      (Fintype.card K : ℤ)*((Fintype.card K : ℤ)+1+quadraticChar K (-2)) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (rightCoordinateMarks (Ring.two_ne_zero h₂)),
    Nat.card_coe_set_eq, badRightMarks_count h₂]

theorem bothCoordinate_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (((leftCoordinateDefect K ∩ rightCoordinateDefect K).ncard : ℕ) : ℤ) =
      2*(Fintype.card K : ℤ)-3-quadraticChar K 3-quadraticChar K (-2)-quadraticChar K 6 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (bothCoordinateMarks (Ring.two_ne_zero h₂)),
    Nat.card_coe_set_eq, bothBadMarks_count h₂ h₃]

theorem unionCoordinate_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (((leftCoordinateDefect K ∪ rightCoordinateDefect K).ncard : ℕ) : ℤ) =
      2*(Fintype.card K : ℤ)^2+2*quadraticChar K (-2)*(Fintype.card K : ℤ)
        +3+quadraticChar K 3+quadraticChar K (-2)+quadraticChar K 6 := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (Set.ncard_union_add_ncard_inter
    (leftCoordinateDefect K) (rightCoordinateDefect K))
  rw [Nat.cast_add,Nat.cast_add,leftCoordinate_count h₂,rightCoordinate_count h₂,
    bothCoordinate_count h₂ h₃] at h
  linear_combination h

/-- Scissor identity for the literal six-coordinate principal open. It retains
all finite-field quadratic-character terms, without interpreting them as trace data. -/
theorem openCoordinate_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (Nat.card (OpenPoints K) : ℤ) =
      (Fintype.card K : ℤ)^3+(quadraticChar K (-2)-1)*(Fintype.card K : ℤ)^2
        -2*quadraticChar K (-2)*(Fintype.card K : ℤ)
        -3-quadraticChar K 3-quadraticChar K (-2)-quadraticChar K 6 := by
  let B := leftCoordinateDefect K ∪ rightCoordinateDefect K
  let e : OpenPoints K ≃ (Bᶜ : Set (RawPoints K)) :=
    Equiv.subtypeEquivRight (fun x => by
      rw [isUnit_iff_ne_zero,OddTwin.Prop69PositiveMarkKummerEtale.discr,mul_ne_zero_iff]
      exact not_or.symm)
  have h : (((Bᶜ : Set (RawPoints K)).ncard : ℕ) : ℤ) + (B.ncard : ℤ) =
      (Nat.card (RawPoints K) : ℤ) := by
    have h' := congrArg (fun n : ℕ => (n : ℤ)) (Set.ncard_compl_add_ncard B)
    simpa [Nat.card_eq_fintype_card] using h'
  rw [Nat.card_congr e,Nat.card_coe_set_eq]
  change _ + (((leftCoordinateDefect K ∪ rightCoordinateDefect K).ncard : ℕ) : ℤ) = _ at h
  rw [unionCoordinate_count h₂ h₃,rawCoordinate_count h₂] at h
  linear_combination h

/-- The same polynomial point count for maps out of the localized
coordinate ring, not just its six-coordinate presentation. -/
theorem openAlgebraHom_count (h₂ : ringChar K ≠ 2) (h₃ : ringChar K ≠ 3) :
    (Nat.card (OpenHom K K) : ℤ) =
      (Fintype.card K : ℤ)^3+(quadraticChar K (-2)-1)*(Fintype.card K : ℤ)^2
        -2*quadraticChar K (-2)*(Fintype.card K : ℤ)
        -3-quadraticChar K 3-quadraticChar K (-2)-quadraticChar K 6 := by
  rw [Nat.card_congr (openPointsEquiv (K := K) (A := K))]
  exact openCoordinate_count h₂ h₃

end

end OddTwin.Prop69FiniteFieldCoordinateScissor
