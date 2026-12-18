module

public import OddTwin.Certs.EmpiricalTiltedTwoResidue
import Mathlib.Tactic

/-! Exact degree-fitting signed cylinder expansions of the actual anchored
fixed-shift box. The auxiliary tilt may be used only after this identity,
not as a blanket independence assumption about the empirical sample. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.AnchoredTiltedCylinder

open Finset Polynomial OddTwin MinimalPrimeStrip OrthogonalPrimeSieve TiltedTwoResidue
open scoped BigOperators Classical

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem two_residue_total (x : ℝ) :
    ∑ z : Bool×Bool,twoResidue x z.1 z.2=1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,twoResidue]
  ring

/-- The exact marginal of the *auxiliary* product law on a finite
support. Unused prime coordinates integrate to one. -/
theorem virtual_cylinder_marginal (x : ι→ℝ) (T : Finset ι) (a : ι→Bool×Bool) :
    (∑ z : ι→Bool×Bool,if ∀ i∈T,z i=a i then ∏ i,twoResidue (x i) (z i).1 (z i).2 else 0) =
      ∏ i∈T,twoResidue (x i) (a i).1 (a i).2 := by
  let k (i : ι) (z : Bool×Bool) :=
    if i∈T then (if z=a i then twoResidue (x i) z.1 z.2 else 0) else twoResidue (x i) z.1 z.2
  have hk (z : ι→Bool×Bool) :
      (if ∀ i∈T,z i=a i then ∏ i,twoResidue (x i) (z i).1 (z i).2 else 0) =
        ∏ i,k i (z i) := by
    by_cases hz : ∀ i∈T,z i=a i
    · rw [ite_eq_left hz]
      apply prod_congr rfl
      intro i _
      by_cases hi : i∈T
      · simp [k,hi,hz i hi]
      · simp [k,hi]
    · rw [ite_eq_right hz]
      push Not at hz
      obtain ⟨i,hi,hi'⟩ := hz
      exact (prod_eq_zero (mem_univ i) (by simp [k,hi,hi'])).symm
  have hs (i : ι) :
      (∑ z : Bool×Bool,k i z)=if i∈T then twoResidue (x i) (a i).1 (a i).2 else 1 := by
    by_cases hi : i∈T
    · simp [k,hi]
    · simp [k,hi,two_residue_total]
  simp_rw [hk]
  rw [← Fintype.prod_sum]
  simp_rw [hs]
  calc
    _ = ∏ i∈T,if i∈T then twoResidue (x i) (a i).1 (a i).2 else 1 :=
      (prod_subset (subset_univ T) (fun i _ hi=>ite_eq_right hi)).symm
    _ = _ := prod_congr rfl (fun i hi=>ite_eq_left hi)

theorem virtual_cylinder_pair (x : ι→ℝ) (T : Finset ι) (a b : ι→Bool) :
    (∑ l : ι→Bool,∑ r : ι→Bool,if ∀ i∈T,l i=a i ∧ r i=b i then coupledWeight x l r else 0) =
      ∏ i∈T,twoResidue (x i) (a i) (b i) := by
  let e := Equiv.arrowProdEquivProdArrow ι (fun _=>Bool) (fun _=>Bool)
  calc
    _ = ∑ z : (ι→Bool)×(ι→Bool),
        if ∀ i∈T,z.1 i=a i ∧ z.2 i=b i then coupledWeight x z.1 z.2 else 0 :=
      (Fintype.sum_prod_type (fun z : (ι→Bool)×(ι→Bool)=>
        if ∀ i∈T,z.1 i=a i ∧ z.2 i=b i then coupledWeight x z.1 z.2 else 0)).symm
    _ = ∑ z : ι→Bool×Bool, if ∀ i∈T,z i=(a i,b i) then ∏ i,twoResidue (x i) (z i).1 (z i).2 else 0 := by
      refine Fintype.sum_equiv e.symm _ _ (fun z=>?_ )
      simp only [e,Equiv.arrowProdEquivProdArrow_symm_apply,Prod.mk.injEq,coupledWeight]
    _ = _ := virtual_cylinder_marginal x T (fun i=>(a i,b i))

variable (F : Type*) [Field F] [Fintype F]

abbrev ActualBox (n : ℕ) (slope : Fˣ) (h E J : F[X]) :=
  {X : M F n // E∣X.val ∧ J∣affine F slope h X.val}

def leftBits {n : ℕ} {slope : Fˣ} {h E J : F[X]} (S : Finset (MonicPrime F))
    (X : ActualBox F n slope h E J) (p : ↥S) : Bool :=
  (genuineState F slope h p.val X.val.val).1

def rightBits {n : ℕ} {slope : Fˣ} {h E J : F[X]} (S : Finset (MonicPrime F))
    (X : ActualBox F n slope h E J) (p : ↥S) : Bool :=
  (genuineState F slope h p.val X.val.val).2

set_option maxHeartbeats 800000 in
/-- Exact prescribed-shift marginal of an actual left/right bit
cylinder: only T, not the whole indexing set S, must fit the CRT. -/
theorem actual_anchored_cylinder (n : ℕ) (slope : Fˣ) (h E J : F[X])
    (hE : E.Monic) (hJ : J.Monic) (hEJ : IsCoprime E J)
    (S : Finset (MonicPrime F)) (T : Finset ↥S) (a b : ↥S→Bool)
    (hS : ∀ p∈S,IsCoprime (E*J) p.val)
    (hₕ : ∀ p∈S,¬p.val∣h)
    (hn : (E*J).natDegree+(∑ p∈T,p.val.val.natDegree)≤n) :
    (∑ X : ActualBox F n slope h E J,
        if ∀ p∈T,leftBits F S X p=a p ∧ rightBits F S X p=b p then (1:ℝ) else 0) =
      (Fintype.card F:ℝ)^(n-(E*J).natDegree)*
        ∏ p∈T,twoResidue (reciprocalPrimeWeight p.val) (a p) (b p) := by
  let v : ↥S ↪ MonicPrime F := ⟨Subtype.val,Subtype.val_injective⟩
  let U := T.map v
  let a₀ (p : MonicPrime F) := if hp : p∈S then a ⟨p,hp⟩ else false
  let b₀ (p : MonicPrime F) := if hp : p∈S then b ⟨p,hp⟩ else false
  have hEq (X : M F n) :
      (∀ p∈T,(genuineState F slope h p.val X.val).1=a p ∧
        (genuineState F slope h p.val X.val).2=b p) ↔
      ∀ p∈U,genuineState F slope h p X.val=(a₀ p,b₀ p) := by
    constructor
    · intro hx p hp
      obtain ⟨z,hz,rfl⟩ := mem_map.1 hp
      simpa only [v,Function.Embedding.coeFn_mk,a₀,b₀,dite_eq_left z.2] using Prod.ext (hx z hz).1 (hx z hz).2
    · intro hx p hp
      have he := hx _ (mem_map.2 ⟨p,hp,rfl⟩)
      have hL := congrArg (fun z : Bool×Bool=>z.1) he
      have hR := congrArg (fun z : Bool×Bool=>z.2) he
      exact ⟨by simpa only [v,Function.Embedding.coeFn_mk,a₀,dite_eq_left p.2] using hL,
        by simpa only [v,Function.Embedding.coeFn_mk,b₀,dite_eq_left p.2] using hR⟩
  have hU : U⊆S := fun p hp=>by
    obtain ⟨z,_,rfl⟩ := mem_map.1 hp
    exact z.2
  let Q (X : ActualBox F n slope h E J) :=
    ∀ p∈T,leftBits F S X p=a p ∧ rightBits F S X p=b p
  let e : {X : ActualBox F n slope h E J // Q X} ≃
      {X : M F n // E∣X.val ∧ J∣affine F slope h X.val ∧
        ∀ p∈U,genuineState F slope h p X.val=(a₀ p,b₀ p)} :=
    { toFun := fun X=>⟨X.val.val,X.val.2.1,X.val.2.2,(hEq X.val.val).1 X.2⟩
      invFun := fun X=>⟨⟨X.val,X.2.1,X.2.2.1⟩,(hEq X.val).2 X.2.2.2⟩
      left_inv := fun X=>rfl
      right_inv := fun X=>rfl }
  have hu : (E*J).natDegree+(∑ p∈U,p.val.natDegree)≤n := by
    simpa only [U,sum_map,v,Function.Embedding.coeFn_mk] using hn
  change (∑ X : ActualBox F n slope h E J,if Q X then (1:ℝ) else 0)=_
  rw [Finset.sum_boole,← Fintype.card_subtype,← Nat.card_eq_fintype_card,Nat.card_congr e,
    anchored_two_residue_states F n slope h E J hE hJ hEJ U a₀ b₀
      (fun p hp=>hS p (hU hp)) (fun p hp=>hₕ p (hU hp)) hu]
  congr 1
  rw [show U=T.map v from rfl,prod_map]
  apply prod_congr rfl
  intro i _
  simp only [v,Function.Embedding.coeFn_mk,a₀,b₀,dite_eq_left i.2]

variable {τ : Type*}

private theorem sum_three_swap {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (g : α→β→γ→ℝ) :
    (∑ i∈A,∑ j∈B,∑ k∈C,g i j k)=(∑ k∈C,∑ i∈A,∑ j∈B,g i j k) := by
  calc
    _ = ∑ i∈A,∑ k∈C,∑ j∈B,g i j k := sum_congr rfl (fun i _=>sum_comm)
    _ = _ := sum_comm

set_option maxHeartbeats 1800000 in
/-- Actual-to-auxiliary equality for a signed finite expansion whose
individual cylinder supports fit the fixed marked box. The full
virtual prime population can be arbitrarily larger than the box. -/
theorem anchored_signed_cylinder_exact (n : ℕ) (slope : Fˣ) (h E J : F[X])
    (hE : E.Monic) (hJ : J.Monic) (hEJ : IsCoprime E J)
    (S : Finset (MonicPrime F)) (hS : ∀ p∈S,IsCoprime (E*J) p.val)
    (hₕ : ∀ p∈S,¬p.val∣h)
    (W : Finset τ) (T : τ→Finset ↥S) (a b : τ→↥S→Bool) (c : τ→ℝ)
    (hdeg : ∀ t∈W,(E*J).natDegree+(∑ p∈T t,p.val.val.natDegree)≤n) :
    (∑ X : ActualBox F n slope h E J,
       ∑ t∈W,c t*(if ∀ p∈T t,leftBits F S X p=a t p ∧ rightBits F S X p=b t p then 1 else 0)) =
      (Fintype.card F:ℝ)^(n-(E*J).natDegree)*
        ∑ l : ↥S→Bool,∑ r : ↥S→Bool,
          ((∑ t∈W,c t*(if ∀ p∈T t,l p=a t p ∧ r p=b t p then 1 else 0))*
            coupledWeight (fun p : ↥S=>reciprocalPrimeWeight p.val) l r) := by
  let qn := (Fintype.card F:ℝ)^(n-(E*J).natDegree)
  let x (p : ↥S) := reciprocalPrimeWeight p.val
  let f (t : τ) (l r : ↥S→Bool) : ℝ :=
    if ∀ p∈T t,l p=a t p ∧ r p=b t p then 1 else 0
  let g (t : τ) := ∏ p∈T t,twoResidue (x p) (a t p) (b t p)
  have hActual (t : τ) (ht : t∈W) :
      ∑ X : ActualBox F n slope h E J,f t (leftBits F S X) (rightBits F S X)=qn*g t :=
    actual_anchored_cylinder F n slope h E J hE hJ hEJ S (T t) (a t) (b t) hS hₕ (hdeg t ht)
  have hVirtual (t : τ) :
      ∑ l : ↥S→Bool,∑ r : ↥S→Bool,f t l r*coupledWeight x l r=g t := by
    have hh (l r : ↥S→Bool) :
        f t l r*coupledWeight x l r =
          if ∀ p∈T t,l p=a t p ∧ r p=b t p then coupledWeight x l r else 0 := by
      dsimp only [f]
      split <;> simp
    calc
      _ = ∑ l : ↥S→Bool,∑ r : ↥S→Bool,
          if ∀ p∈T t,l p=a t p ∧ r p=b t p then coupledWeight x l r else 0 :=
        sum_congr rfl (fun l _=>sum_congr rfl (fun r _=>hh l r))
      _ = _ := by
        dsimp only [g]
        rw [← virtual_cylinder_pair x (T t) (a t) (b t)]
        refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun l _ =>
          sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun r _ => ?_))
        split_ifs <;> rfl
  change (∑ X : ActualBox F n slope h E J,∑ t∈W,c t*f t (leftBits F S X) (rightBits F S X)) =
    qn*∑ l : ↥S→Bool,∑ r : ↥S→Bool,(∑ t∈W,c t*f t l r)*coupledWeight x l r
  calc
    _ = qn*∑ t∈W,c t*g t := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [← mul_sum,hActual t ht]
      ring
    _ = _ := by
      congr 1
      symm
      calc
        _ = ∑ l : ↥S→Bool,∑ r : ↥S→Bool,∑ t∈W,c t*(f t l r*coupledWeight x l r) := by
          refine sum_congr rfl (fun l _=>sum_congr rfl (fun r _=>?_))
          rw [sum_mul]
          exact sum_congr rfl (fun t _=>mul_assoc ..)
        _ = ∑ t∈W,∑ l : ↥S→Bool,∑ r : ↥S→Bool,c t*(f t l r*coupledWeight x l r) :=
          sum_three_swap univ univ W _
        _ = _ := by
          refine sum_congr rfl (fun t _=>?_ )
          simp_rw [← mul_sum]
          rw [hVirtual t]

set_option maxHeartbeats 2200000 in
/-- Actual nonnegative tests with a degree-fitting signed certificate
decouple into two independent tilted expectations. This is directly
applicable to squared tests, provided their expansion is supplied;
no assumption of empirical independence is introduced. -/
theorem anchored_positive_tests_tilted (n : ℕ) (slope : Fˣ) (h E J : F[X])
    (hE : E.Monic) (hJ : J.Monic) (hEJ : IsCoprime E J)
    (y : ℕ) (S : Finset (MonicPrime F)) (hS : ∀ p∈S,IsCoprime (E*J) p.val)
    (hₕ : ∀ p∈S,¬p.val∣h) (hy : ∀ p∈S,y<p.val.natDegree)
    (W : Finset τ) (T : τ→Finset ↥S) (a b : τ→↥S→Bool) (c : τ→ℝ)
    (hdeg : ∀ t∈W,(E*J).natDegree+(∑ p∈T t,p.val.val.natDegree)≤n)
    (L R : (↥S→Bool)→ℝ) (hL : ∀ l,0≤L l) (hR : ∀ r,0≤R r)
    (hex : ∀ l r,L l*R r =
      ∑ t∈W,c t*(if ∀ p∈T t,l p=a t p ∧ r p=b t p then 1 else 0)) :
    (∑ X : ActualBox F n slope h E J,L (leftBits F S X)*R (rightBits F S X)) ≤
      (Fintype.card F:ℝ)^(n-(E*J).natDegree) *
      Real.exp (4/((Fintype.card F:ℝ)^y*((Fintype.card F:ℝ)-1))) *
      (∑ l : ↥S→Bool,L l*tiltedWeight (fun p : ↥S=>reciprocalPrimeWeight p.val) l) *
      (∑ r : ↥S→Bool,R r*tiltedWeight (fun p : ↥S=>reciprocalPrimeWeight p.val) r) := by
  let x (p : ↥S) := reciprocalPrimeWeight p.val
  let E₀ := Real.exp (4/((Fintype.card F:ℝ)^y*((Fintype.card F:ℝ)-1)))
  let qn := (Fintype.card F:ℝ)^(n-(E*J).natDegree)
  let L₀ := ∑ l : ↥S→Bool,L l*tiltedWeight x l
  let R₀ := ∑ r : ↥S→Bool,R r*tiltedWeight x r
  have hx₀ (p : ↥S) : 0≤x p := (reciprocalPrimeWeight_pos p.val).le
  have hx₁ (p : ↥S) : x p≤1/2 := by
    have hq : (2:ℝ)≤(Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
    have hb : (2:ℝ)≤(Fintype.card F:ℝ)^p.val.val.natDegree := hq.trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : (1:ℝ)≤Fintype.card F)
        p.val.2.2.natDegree_pos :
        (Fintype.card F:ℝ)^1≤(Fintype.card F:ℝ)^p.val.val.natDegree))
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hb
  have hB₀ (v : ↥S→Bool) : 0≤tiltedWeight x v := by
    unfold tiltedWeight
    apply prod_nonneg
    intro p _
    obtain ⟨hp,hp',_,_⟩ := tilt_probability_properties (x p) (hx₀ p) (by linarith [hx₁ p])
    cases v p <;> simp [bernoulli] <;> linarith [hx₀ p]
  have hL₀ : 0≤L₀ := sum_nonneg fun l _=>mul_nonneg (hL l) (hB₀ l)
  have hR₀ : 0≤R₀ := sum_nonneg fun r _=>mul_nonneg (hR r) (hB₀ r)
  have hs :
      (∑ X : ActualBox F n slope h E J,L (leftBits F S X)*R (rightBits F S X)) =
        qn*(∑ l : ↥S→Bool,∑ r : ↥S→Bool,L l*R r*coupledWeight x l r) := by
    calc
      _ = ∑ X : ActualBox F n slope h E J,
            ∑ t∈W,c t*(if ∀ p∈T t,leftBits F S X p=a t p ∧ rightBits F S X p=b t p then 1 else 0) :=
        sum_congr rfl (fun X _ => hex (leftBits F S X) (rightBits F S X))
      _ = qn * ∑ l : ↥S→Bool,∑ r : ↥S→Bool,
            ((∑ t∈W,c t*(if ∀ p∈T t,l p=a t p ∧ r p=b t p then 1 else 0))*coupledWeight x l r) :=
        anchored_signed_cylinder_exact F n slope h E J hE hJ hEJ S hS hₕ W T a b c hdeg
      _ = _ := by
        congr 1
        refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun l _ =>
          sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun r _ => ?_))
        rw [← hex l r]
  rw [hs]
  have htilt :
      (∑ l : ↥S→Bool,∑ r : ↥S→Bool,L l*R r*coupledWeight x l r) ≤ totalTilt x * L₀ * R₀ := by
    have h := tensor_tilt_nonnegative_tests x hx₀ hx₁ L R hL hR
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · exact sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ =>
        sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl))
    · exact congrArg₂ (· * ·)
        (congrArg (totalTilt x * ·)
          (sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)))
        (sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl))
  calc
    _ ≤ qn*(totalTilt x*L₀*R₀) := mul_le_mul_of_nonneg_left htilt (by dsimp [qn]; positivity)
    _ ≤ qn*((E₀*L₀)*R₀) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (actual_high_prime_tilt_upper F y S hy) hL₀) hR₀)
      (by dsimp [qn]; positivity)
    _ = _ := by change _=qn*E₀*L₀*R₀; ring

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.AnchoredTiltedCylinder

