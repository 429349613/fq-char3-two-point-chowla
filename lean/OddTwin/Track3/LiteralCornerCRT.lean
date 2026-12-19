module

public import OddTwin.Track3.KloostermanCRT
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

open Polynomial
namespace OddTwin.LiteralCornerCRT

variable {F : Type*} [Field F]

abbrev MonicBox (F : Type*) [Field F] (n : ℕ) :=
  {Y : F[X] // Y.Monic ∧ Y.natDegree = n}

theorem cardMonicBox [Fintype F] (n : ℕ) :
    Nat.card (MonicBox F n) = Fintype.card F ^ n := by
  let e := (monicEquivDegreeLT (R := F) n).trans (degreeLTEquiv F n).toEquiv
  exact (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card])

/-- Long monic window: exactly q^(n−deg M) solutions in any given residue. -/
theorem literalMonicFibre [Fintype F] (n : ℕ) (M r : F[X]) (hM : M.Monic)
    (hr : r.degree < M.degree) (hn : M.natDegree ≤ n) :
    Nat.card {Y : MonicBox F n // Y.val %ₘ M = r} =
      Fintype.card F ^ (n-M.natDegree) := by
  classical
  let f (D : MonicBox F (n-M.natDegree)) :
      {Y : MonicBox F n // Y.val %ₘ M = r} := by
    have hmd : (M*D.val).natDegree = n := by
      rw [natDegree_mul hM.ne_zero D.prop.1.ne_zero, D.prop.2]
      omega
    have hmdeg : M.degree ≤ (M*D.val).degree := by
      rw [degree_eq_natDegree hM.ne_zero, degree_eq_natDegree
        (mul_ne_zero hM.ne_zero D.prop.1.ne_zero), hmd]
      exact_mod_cast hn
    have hdeg := hr.trans_le hmdeg
    refine ⟨⟨M*D.val+r, ⟨?_, ?_⟩⟩, ?_⟩
    · unfold Monic
      rw [leadingCoeff_add_of_degree_lt' hdeg]
      exact (hM.mul D.prop.1).leadingCoeff
    · exact (natDegree_add_eq_left_of_degree_lt hdeg).trans hmd
    · exact (div_modByMonic_unique D.val r hM ⟨by ring, hr⟩).2
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have hh : M*a.val+r = M*b.val+r := congrArg (fun x => x.val.val) hab
      exact Subtype.ext (mul_left_cancel₀ hM.ne_zero (add_right_cancel hh))
    · intro Y
      have hy : M.degree ≤ Y.val.val.degree := by
        rw [degree_eq_natDegree hM.ne_zero, degree_eq_natDegree Y.val.prop.1.ne_zero,
          Y.val.prop.2]
        exact_mod_cast hn
      let D : MonicBox F (n-M.natDegree) :=
        ⟨Y.val.val /ₘ M, by
          unfold Monic
          rw [leadingCoeff_divByMonic_of_monic hM hy]
          exact Y.val.prop.1.leadingCoeff,
         by rw [natDegree_divByMonic _ hM, Y.val.prop.2]⟩
      refine ⟨D, Subtype.ext (Subtype.ext ?_)⟩
      change M*(Y.val.val /ₘ M)+r = Y.val.val
      calc
        M*(Y.val.val /ₘ M)+r = Y.val.val %ₘ M + M*(Y.val.val /ₘ M) :=
          (add_comm _ _).trans (congrArg (fun v => v + M*(Y.val.val /ₘ M)) Y.prop.symm)
        _ = _ := modByMonic_add_div _ _
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (cardMonicBox _)

/-- For a fixed shift the fourfold event is impossible at the 11m/3m corner,
once the joint divisibility statement has been assembled by coprime CRT. -/
theorem literalCorner_fourfold_noHit (m : ℕ) (hm : 0 < m)
    (τ h P Q S T : F[X]) (hτ : τ.Monic) (Y : MonicBox F (11*m-τ.natDegree))
    (hτd : τ.natDegree ≤ 11*m) (hshift : h.natDegree < 11*m)
    (hP : P.Monic) (hQ : Q.Monic) (hS : S.Monic) (hT : T.Monic)
    (dP : P.natDegree = 3*m) (dQ : Q.natDegree = 3*m)
    (dS : S.natDegree = 3*m) (dT : T.natDegree = 3*m) :
    ¬ (P*Q*S*T ∣ τ*Y.val-h) := by
  have htd : (τ*Y.val).natDegree = 11*m := by
    rw [natDegree_mul hτ.ne_zero Y.prop.1.ne_zero, Y.prop.2]
    omega
  have hs : h.degree < (τ*Y.val).degree := by
    apply degree_lt_degree
    rwa [htd]
  have hdeg : (τ*Y.val-h).natDegree = 11*m := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), htd]
  have hn : τ*Y.val-h ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  intro hd
  have hl := natDegree_le_of_dvd hd hn
  rw [hdeg, ((hP.mul hQ).mul hS).natDegree_mul hT, (hP.mul hQ).natDegree_mul hS,
    hP.natDegree_mul hQ, dP,dQ,dS,dT] at hl
  omega

/-- A fixed shifted-divisibility hit is the single inverse-twist residue,
provided the modulus is coprime to the fixed multiplier. -/
theorem literalShiftedResidue (M τ h r Y : F[X]) (hM : M.Monic)
    (hc : IsCoprime M τ) (hr : r.degree < M.degree) (hsol : M ∣ τ*r-h) :
    (M ∣ τ*Y-h) ↔ Y %ₘ M = r := by
  constructor
  · intro hh
    have hd := dvd_sub hh hsol
    rw [show (τ*Y-h)-(τ*r-h) = τ*(Y-r) by ring] at hd
    exact (modByMonic_eq_of_dvd_sub hM (hc.dvd_of_dvd_mul_left hd)).trans
      ((modByMonic_eq_self_iff hM).2 hr)
  · intro hh
    have hd : M ∣ r-Y := by
      rw [← hh]
      exact dvd_modByMonic_sub Y M
    have he := dvd_sub hsol (hd.mul_left τ)
    rwa [show (τ*r-h)-τ*(r-Y) = τ*Y-h by ring] at he

/-- At the balanced corner three primes fit even with a fixed multiplier of
degree ≤2m. In particular the degree-nine modulus is not a short box. -/
theorem literalCorner_threefold_count [Fintype F] (m : ℕ)
    (τ h P Q S r : F[X]) (dτ : τ.natDegree ≤ 2*m)
    (hP : P.Monic) (hQ : Q.Monic) (hS : S.Monic)
    (dP : P.natDegree = 3*m) (dQ : Q.natDegree = 3*m) (dS : S.natDegree = 3*m)
    (hc : IsCoprime (P*Q*S) τ) (hr : r.degree < (P*Q*S).degree)
    (hsol : P*Q*S ∣ τ*r-h) :
    Nat.card {Y : MonicBox F (11*m-τ.natDegree) // P*Q*S ∣ τ*Y.val-h} =
      Fintype.card F ^ (2*m-τ.natDegree) := by
  let e : {Y : MonicBox F (11*m-τ.natDegree) // P*Q*S ∣ τ*Y.val-h} ≃
      {Y : MonicBox F (11*m-τ.natDegree) // Y.val %ₘ (P*Q*S) = r} :=
    Equiv.subtypeEquivRight (fun Y => literalShiftedResidue _ _ _ _ _
      ((hP.mul hQ).mul hS) hc hr hsol)
  have hd : (P*Q*S).natDegree = 9*m := by
    rw [(hP.mul hQ).natDegree_mul hS, hP.natDegree_mul hQ, dP,dQ,dS]
    omega
  rw [Nat.card_congr e, literalMonicFibre _ _ _ ((hP.mul hQ).mul hS) hr (by omega)]
  rw [hd, show 11*m-τ.natDegree-9*m = 2*m-τ.natDegree by omega]

/-- Bezout produces the required fixed-shift inverse residue. -/
theorem existsLiteralShiftedResidue (M τ h : F[X]) (hM : M.Monic)
    (hc : IsCoprime M τ) : ∃ r, r.degree < M.degree ∧ M ∣ τ*r-h := by
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨(b*h) %ₘ M, degree_modByMonic_lt _ hM, ?_⟩
  have hd : M ∣ τ*(b*h)-h := by
    refine ⟨-(a*h), ?_⟩
    calc
      τ*(b*h)-h = τ*(b*h)-(a*M+b*τ)*h := by rw [hab, one_mul]
      _ = M * -(a*h) := by ring
  have he := dvd_add ((dvd_modByMonic_sub (b*h) M).mul_left τ) hd
  rwa [show τ*((b*h) %ₘ M-b*h)+(τ*(b*h)-h) = τ*((b*h) %ₘ M)-h by ring] at he

/-- The single-modulus formula also handles the one- and two-prime CRT products. -/
theorem literalShifted_divisibility_count [Fintype F] (n : ℕ)
    (M τ h : F[X]) (hM : M.Monic) (hc : IsCoprime M τ)
    (hn : M.natDegree ≤ n) :
    Nat.card {Y : MonicBox F n // M ∣ τ*Y.val-h} =
      Fintype.card F ^ (n-M.natDegree) := by
  obtain ⟨r, hr, hs⟩ := existsLiteralShiftedResidue M τ h hM hc
  let e := Equiv.subtypeEquivRight (fun Y : MonicBox F n =>
    literalShiftedResidue M τ h r Y.val hM hc hr hs)
  exact (Nat.card_congr e).trans (literalMonicFibre n M r hM hr hn)

/-- Exact intersection of three distinct coprime-prime events. -/
theorem literalCorner_three_prime_events [Fintype F] (m : ℕ)
    (τ h P Q S : F[X]) (dτ : τ.natDegree ≤ 2*m)
    (hP : P.Monic) (hQ : Q.Monic) (hS : S.Monic)
    (dP : P.natDegree = 3*m) (dQ : Q.natDegree = 3*m) (dS : S.natDegree = 3*m)
    (cPQ : IsCoprime P Q) (cPS : IsCoprime P S) (cQS : IsCoprime Q S)
    (hc : IsCoprime (P*Q*S) τ) :
    Nat.card {Y : MonicBox F (11*m-τ.natDegree) //
       (P ∣ τ*Y.val-h) ∧ (Q ∣ τ*Y.val-h) ∧ (S ∣ τ*Y.val-h)} =
      Fintype.card F ^ (2*m-τ.natDegree) := by
  let e := Equiv.subtypeEquivRight (fun Y : MonicBox F (11*m-τ.natDegree) =>
      show ((P ∣ τ*Y.val-h) ∧ (Q ∣ τ*Y.val-h) ∧ (S ∣ τ*Y.val-h)) ↔
        (P*Q*S ∣ τ*Y.val-h) from
        ⟨fun v => (cPS.mul_left cQS).mul_dvd (cPQ.mul_dvd v.1 v.2.1) v.2.2,
         fun v => ⟨(dvd_mul_right P Q).trans ((dvd_mul_right (P*Q) S).trans v),
           (dvd_mul_left Q P).trans ((dvd_mul_right (P*Q) S).trans v),
           (dvd_mul_left S (P*Q)).trans v⟩⟩)
  obtain ⟨r, hr, hs⟩ := existsLiteralShiftedResidue _ _ _ ((hP.mul hQ).mul hS) hc
  exact (Nat.card_congr e).trans
    (literalCorner_threefold_count m τ h P Q S r dτ hP hQ hS dP dQ dS hc hr hs)

/-- Four distinct pairwise coprime labels cannot all hit the same fixed
degree-11m shifted polynomial. -/
theorem literalCorner_four_prime_events (m : ℕ) (hm : 0 < m)
    (τ h P Q S T : F[X]) (hτ : τ.Monic) (Y : MonicBox F (11*m-τ.natDegree))
    (hτd : τ.natDegree ≤ 11*m) (hshift : h.natDegree < 11*m)
    (hP : P.Monic) (hQ : Q.Monic) (hS : S.Monic) (hT : T.Monic)
    (dP : P.natDegree = 3*m) (dQ : Q.natDegree = 3*m)
    (dS : S.natDegree = 3*m) (dT : T.natDegree = 3*m)
    (cPQ : IsCoprime P Q) (cPS : IsCoprime P S) (cPT : IsCoprime P T)
    (cQS : IsCoprime Q S) (cQT : IsCoprime Q T) (cST : IsCoprime S T) :
    ¬ ((P ∣ τ*Y.val-h) ∧ (Q ∣ τ*Y.val-h) ∧
       (S ∣ τ*Y.val-h) ∧ (T ∣ τ*Y.val-h)) := by
  rintro ⟨p,q,s,t⟩
  exact literalCorner_fourfold_noHit m hm τ h P Q S T hτ Y hτd hshift hP hQ hS hT
    dP dQ dS dT (((cPT.mul_left cQT).mul_left cST).mul_dvd
      ((cPS.mul_left cQS).mul_dvd (cPQ.mul_dvd p q) s) t)

#print axioms literalShifted_divisibility_count
#print axioms literalCorner_four_prime_events
#print axioms literalCorner_three_prime_events
#print axioms literalMonicFibre
#print axioms literalCorner_fourfold_noHit
#print axioms literalShiftedResidue
#print axioms literalCorner_threefold_count
end OddTwin.LiteralCornerCRT
