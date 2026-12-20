import ASGauss.HasseDavenportTheorem
import ASGauss.Companions
import ASGauss.SchurComp
import Mathlib.RingTheory.Trace.Basic

/-!
# CRT Splitting & AdjoinRoot Trace Bridge (Author: nap)
Proves `sum_fChar_mul_coprime` (CRT product splitting across coprime monic factors)
and `polyTr_eq_trace_adjoinRoot` (`Tr_π(P) = Algebra.trace K (AdjoinRoot π) (mk π P)`).
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

lemma polyOfVec_modByMonic {M : K[X]} (hM : M.Monic) (P : K[X]) :
    polyOfVec (vecOfPoly M.natDegree (P %ₘ M)) = P %ₘ M :=
  polyOfVec_vecOfPoly fun k hk => by
    by_cases h0 : P %ₘ M = 0; · simp [h0]
    · by_cases hM1 : M = 1
      · rw [hM1, Polynomial.modByMonic_one, coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt
          (lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt P hM hM1) hk)

lemma polyOfVec_sub {c : ℕ} (u v : Fin c → K) :
    polyOfVec u - polyOfVec v = polyOfVec (u - v) := by
  ext k; simp [coeff_polyOfVec]; split_ifs <;> simp

variable [Fintype K]

/-- CRT splitting of the Artin–Schreier sum across coprime monic factors. -/
theorem sum_fChar_mul_coprime (ψ₀ : AddChar K ℂ) {A B : K[X]}
    (hA : A.Monic) (hB : B.Monic) (hcop : IsCoprime A B) :
    ∑ v : Fin (A.natDegree + B.natDegree) → K, fChar ψ₀ (polyOfVec v) (A * B) =
      (∑ u : Fin A.natDegree → K, fChar ψ₀ (polyOfVec u) A) *
      (∑ w : Fin B.natDegree → K, fChar ψ₀ (polyOfVec w) B) := by
  set a := A.natDegree; set b := B.natDegree
  let φ : (Fin (a + b) → K) → (Fin a → K) × (Fin b → K) := fun v =>
    (vecOfPoly a (polyOfVec v %ₘ A), vecOfPoly b (polyOfVec v %ₘ B))
  have hinj : Function.Injective φ := fun u v huv => by
    have hrem : ∀ (M : K[X]) (hM : M.Monic),
        vecOfPoly M.natDegree (polyOfVec u %ₘ M) = vecOfPoly M.natDegree (polyOfVec v %ₘ M) →
        M ∣ (polyOfVec u - polyOfVec v) := fun M hM hxy => by
      have hm : polyOfVec u %ₘ M = polyOfVec v %ₘ M := by
        rw [← polyOfVec_modByMonic hM (polyOfVec u), ← polyOfVec_modByMonic hM (polyOfVec v), hxy]
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hM, Polynomial.sub_modByMonic, hm, sub_self]
    have hdvd : A * B ∣ (polyOfVec u - polyOfVec v) :=
      hcop.mul_dvd (hrem A hA (congrArg Prod.fst huv)) (hrem B hB (congrArg Prod.snd huv))
    have hsub0 : polyOfVec u - polyOfVec v = 0 := by
      by_contra hne
      have hpos : 0 < a + b := by
        by_contra hz; exact hne (by
          rw [polyOfVec_sub]; have : u - v = 0 := funext fun i => (by have := i.isLt; omega : False).elim
          simp [this, polyOfVec_zero])
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [hA.natDegree_mul hB] at hle
      have hlt : (polyOfVec u - polyOfVec v).natDegree < a + b := by
        rw [polyOfVec_sub]; exact natDegree_polyOfVec_lt hpos (u - v)
      omega
    ext i
    have := congrArg (fun P : K[X] => P.coeff i.val) (sub_eq_zero.mp hsub0)
    simpa [coeff_polyOfVec, i.isLt] using this
  let e := Equiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [pow_add]⟩)
  calc ∑ v : Fin (a + b) → K, fChar ψ₀ (polyOfVec v) (A * B)
      = ∑ v : Fin (a + b) → K,
          fChar ψ₀ (polyOfVec (e v).1) A * fChar ψ₀ (polyOfVec (e v).2) B :=
        Finset.sum_congr rfl fun v _ => by
          rw [fChar_mul ψ₀ _ hA hB]
          change fChar ψ₀ (polyOfVec v) A * fChar ψ₀ (polyOfVec v) B =
            fChar ψ₀ (polyOfVec (vecOfPoly a (polyOfVec v %ₘ A))) A *
            fChar ψ₀ (polyOfVec (vecOfPoly b (polyOfVec v %ₘ B))) B
          rw [polyOfVec_modByMonic hA, polyOfVec_modByMonic hB,
            fChar_modByMonic ψ₀ _ hA, fChar_modByMonic ψ₀ _ hB]
    _ = ∑ q : (Fin a → K) × (Fin b → K), fChar ψ₀ (polyOfVec q.1) A * fChar ψ₀ (polyOfVec q.2) B :=
          e.sum_comp (fun q => fChar ψ₀ (polyOfVec q.1) A * fChar ψ₀ (polyOfVec q.2) B)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Trace of `mk π P` in `AdjoinRoot π` equals `polyTr π P` for monic irreducible `π`. -/
lemma polyTr_eq_trace_adjoinRoot {π : K[X]} (hπm : π.Monic) (hπirr : Irreducible π) (P : K[X]) :
    letI : Fact (Irreducible π) := ⟨hπirr⟩
    Algebra.trace K (AdjoinRoot π) (AdjoinRoot.mk π P) = polyTr π P := by
  have : Fact (Irreducible π) := ⟨hπirr⟩
  let _ : Fintype (AdjoinRoot π) :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasis hπm.ne_zero).basis.equivFun.symm.toEquiv
  let L := AdjoinRoot π
  apply (algebraMap K L).injective
  have hmp : minpoly K (AdjoinRoot.root π) = π :=
    (minpoly.eq_of_irreducible_of_monic hπirr (by
      simp [Polynomial.aeval_def, AdjoinRoot.eval₂_root]) hπm).symm
  have hsplit : (π.map (algebraMap K L)).Splits := by
    have : Normal K L := inferInstance
    have hs := Normal.splits ‹Normal K L› (AdjoinRoot.root π)
    rwa [hmp] at hs
  rw [trace_eq_sum_automorphisms (AdjoinRoot.mk π P),
    polyTr_eq_sum_aroots (algebraMap K L) hπm hsplit]
  have hnodup : (π.aroots L).Nodup :=
    Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap K L)).mpr
      (hmp ▸ Algebra.IsSeparable.isSeparable K (AdjoinRoot.root π)))
  let pb := AdjoinRoot.powerBasis hπm.ne_zero
  have hpb : pb.gen = AdjoinRoot.root π := AdjoinRoot.powerBasis_gen hπm.ne_zero
  let liftAut : ∀ a : {a : L // a ∈ π.aroots L}, L ≃ₐ[K] L := fun a =>
    let ha : Polynomial.aeval a.val (minpoly K pb.gen) = 0 := by
      rw [hpb, hmp]; exact (Polynomial.mem_aroots.mp a.property).2
    let φ := pb.lift a.val ha
    AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective,
      Finite.injective_iff_surjective.mp φ.toRingHom.injective⟩
  have hlift_gen : ∀ a, (liftAut a) pb.gen = a.val := fun a =>
    pb.lift_gen a.val (by rw [hpb, hmp]; exact (Polynomial.mem_aroots.mp a.property).2)
  let e : (L ≃ₐ[K] L) ≃ {a : L // a ∈ π.aroots L} :=
    { toFun := fun σ => ⟨σ (AdjoinRoot.root π), Polynomial.mem_aroots.mpr ⟨hπm.ne_zero, by
        change Polynomial.aeval (σ.toAlgHom (AdjoinRoot.root π)) π = 0
        rw [Polynomial.aeval_algHom_apply σ.toAlgHom _ π,
          show Polynomial.aeval (AdjoinRoot.root π) π = 0 by
            simp [Polynomial.aeval_def, AdjoinRoot.eval₂_root], map_zero]⟩⟩
      invFun := liftAut
      left_inv := fun σ => AlgEquiv.coe_toAlgHom_injective <| pb.algHom_ext
        ((hlift_gen _).trans (congrArg σ hpb.symm))
      right_inv := fun a => Subtype.ext ((congrArg (liftAut a) hpb.symm).trans (hlift_gen a)) }
  calc ∑ σ : L ≃ₐ[K] L, σ (AdjoinRoot.mk π P)
      = ∑ a : {a : L // a ∈ π.aroots L}, (P.map (algebraMap K L)).eval a.val := by
          rw [← e.sum_comp]; refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [e, Equiv.coe_fn_mk, Polynomial.eval_map, ← Polynomial.aeval_def]
          rw [show AdjoinRoot.mk π P = Polynomial.aeval (AdjoinRoot.root π) P by
            induction P using Polynomial.induction_on' with
            | add p q hp hq => rw [map_add, map_add, hp, hq]
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
                AdjoinRoot.mk_C, AdjoinRoot.mk_X, Polynomial.aeval_C, Polynomial.aeval_X]; rfl]
          exact (Polynomial.aeval_algHom_apply σ.toAlgHom (AdjoinRoot.root π) P).symm
    _ = ∑ a ∈ (π.aroots L).toFinset, (P.map (algebraMap K L)).eval a := by
          rw [← Finset.sum_coe_sort (π.aroots L).toFinset]
          exact (Equiv.subtypeEquivRight fun _ => Multiset.mem_toFinset.symm).sum_comp
            (fun a => (P.map (algebraMap K L)).eval a.val)
    _ = ((π.aroots L).map fun a => (P.map (algebraMap K L)).eval a).sum := by
          rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr hnodup]

end

end ASGauss
